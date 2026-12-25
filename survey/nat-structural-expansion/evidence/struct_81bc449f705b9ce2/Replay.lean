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
= 0 1
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
v n1
* 5 9
s 10
= 8 11
imp 12 3
all 13
imp 14 3
* 7 11
+ 16 5
= 0 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 15 22
imp 23 3
s 0
+ 25 7
v n9
= 26 27
imp 28 3
all 29
imp 30 3
s 9
+ 32 7
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 7 36
+ 42 9
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n8
* 9 51
s 52
+ 53 7
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 7 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
s 41
+ 75 7
v n7
s 77
* 78 9
s 79
= 76 80
imp 81 3
all 82
imp 83 3
* 7 80
+ 85 41
= 0 86
imp 87 3
all 88
imp 89 3
imp 90 3
imp 84 91
imp 92 3
imp 93 3
imp 74 94
imp 95 3
imp 96 3
imp 24 97
imp 98 3
imp 99 3
all 100
imp 101 3
imp 102 3
all 103
imp 104 3
* 9 77
s 106
+ 107 7
= 108 57
imp 109 3
all 110
imp 111 3
+ 62 106
= 41 113
imp 114 3
all 115
imp 116 3
imp 117 3
imp 112 118
imp 119 3
imp 50 120
imp 31 121
all 122
all 123
s 34
+ 125 7
= 126 80
imp 127 3
all 128
imp 129 3
+ 85 34
= 0 131
imp 132 3
all 133
imp 134 3
imp 135 3
imp 130 136
imp 137 3
imp 138 3
imp 124 139
imp 140 3
imp 141 3
imp 24 142
imp 143 3
imp 144 3
all 145
imp 146 3
imp 147 3
all 148
imp 149 3
= 9 7
imp 150 151
imp 105 152
all 153
all 154
imp 155 151
imp 4 156
all 157
all 158
all 159"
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
imp 186 89
imp 894 204
all 895
all 896
= 722 859
imp 898 89
all 899
imp 900 89
+ 864 112
= 17 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 901 907
imp 908 89
imp 909 89
imp 853 910
imp 911 89
imp 912 89
imp 232 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
= 169 576
imp 922 89
all 923
imp 924 89
* 5 747
s 926
+ 927 1
= 928 258
imp 929 89
all 930
imp 931 89
+ 263 926
= 127 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 932 938
imp 939 89
imp 251 940
imp 925 941
all 942
all 943
* 620 5
s 945
= 722 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 112
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
imp 959 89
imp 944 960
imp 961 89
imp 962 89
imp 232 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
* 1 112
= 5 972
imp 973 89
imp 971 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 921 979
all 980
all 981
all 982
* 5 569
s 984
+ 985 1
= 986 258
imp 987 89
all 988
imp 989 89
+ 263 984
= 127 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 251 998
imp 236 999
all 1000
all 1001
= 722 219
imp 1003 89
all 1004
imp 1005 89
+ 224 112
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1006 1012
imp 1013 89
imp 1014 89
imp 1002 1015
imp 1016 89
imp 1017 89
imp 232 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
= 1 51
imp 1026 1027
all 1028
all 1029
* 5 780
s 1031
+ 1032 1
= 1033 258
imp 1034 89
all 1035
imp 1036 89
+ 263 1031
= 127 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1037 1043
imp 1044 89
imp 251 1045
imp 925 1046
all 1047
all 1048
= 619 946
imp 1050 89
all 1051
imp 1052 89
+ 951 127
= 17 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
imp 1061 89
imp 1049 1062
imp 1063 89
imp 1064 89
imp 232 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 971 108
imp 1073 1074
all 1075
all 1076
all 1077
imp 108 1078
all 1079
all 1080
= 619 112
imp 1082 89
all 1083
imp 1084 89
s 146
+ 1086 1
= 1087 148
imp 1088 89
all 1089
imp 1090 89
imp 108 1091
imp 298 1092
imp 1085 1093
all 1094
all 1095
all 1096
all 1097
imp 845 302
all 1099
all 1100
imp 302 1101
all 1102
+ 620 1
= 1104 127
imp 1105 89
all 1106
imp 1107 89
= 17 0
imp 1109 89
imp 971 186
imp 1073 1111
imp 1110 1112
imp 1108 1113
all 1114
all 1115
all 1116
all 1117
all 1118
= 127 112
imp 104 1120
imp 971 1121
imp 1073 1122
imp 1110 1123
all 1124
all 1125
all 1126
all 1127
all 1128
= 169 747
imp 1130 89
all 1131
imp 1132 89
imp 1133 830
all 1134
all 1135
* 846 5
s 1137
= 722 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 112
= 17 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
imp 1151 89
imp 1136 1152
imp 1153 89
imp 1154 89
imp 232 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 740 941
all 1166
all 1167
imp 1168 834
imp 1169 89
imp 1170 89
imp 232 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
hyp
spec 892 5 1183
spec 1182 17 1184
= 169 780
imp 1186 89
all 1187
imp 1188 89
imp 1189 830
all 1190
all 1191
s 576
* 1193 5
s 1194
= 722 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 112
= 17 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1208 89
imp 1192 1209
imp 1210 89
imp 1211 89
imp 232 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
spec 1182 112 1184
= 112 17
imp 1189 941
all 1225
all 1226
= 619 1195
imp 1228 89
all 1229
imp 1230 89
+ 1200 127
= 17 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1231 1237
imp 1238 89
imp 1239 89
imp 1227 1240
imp 1241 89
imp 1242 89
imp 232 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
= 127 0
imp 1252 89
= 252 0
imp 1254 89
v n10
= 169 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 1046
all 1261
all 1262
s 747
* 1264 5
s 1265
= 1104 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 252
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1263 1280
imp 1281 89
imp 1282 89
imp 232 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1260 941
all 1292
all 1293
= 722 1266
imp 1295 89
all 1296
imp 1297 89
+ 1271 112
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1298 1304
imp 1305 89
imp 1306 89
imp 1294 1307
imp 1308 89
imp 1309 89
imp 232 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
= 17 1
imp 1319 1120
imp 1318 1320
imp 1291 1321
imp 1255 1322
= 569 0
imp 1324 89
v n11
= 169 1326
imp 1327 89
all 1328
imp 1329 89
* 5 1256
s 1331
+ 1332 1
= 1333 258
imp 1334 89
all 1335
imp 1336 89
+ 263 1331
= 127 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 251 1345
imp 1330 1346
all 1347
all 1348
s 780
* 1350 5
s 1351
= 619 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 127
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
imp 1365 89
imp 1349 1366
imp 1367 89
imp 1368 89
imp 232 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1330 1046
all 1378
all 1379
= 722 1352
imp 1381 89
all 1382
imp 1383 89
+ 1357 112
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1384 1390
imp 1391 89
imp 1392 89
imp 1380 1393
imp 1394 89
imp 1395 89
imp 232 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
= 252 127
imp 104 1405
imp 1404 1406
imp 1377 1407
imp 1325 1408
all 1409
* 5 1326
s 1411
+ 1412 1
= 1413 258
imp 1414 89
all 1415
imp 1416 89
+ 263 1411
= 127 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 251 1425
imp 925 1426
all 1427
all 1428
imp 1429 1062
imp 1430 89
imp 1431 89
imp 232 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 925 1346
all 1441
all 1442
imp 1443 960
imp 1444 89
imp 1445 89
imp 232 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
= 569 252
imp 104 1455
imp 1454 1456
imp 1440 1457
imp 1110 1458
all 1459
all 1460
v n12
* 5 1462
s 1463
+ 1464 1
= 1465 258
imp 1466 89
all 1467
imp 1468 89
+ 263 1463
= 127 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1469 1475
imp 1476 89
imp 251 1477
imp 925 1478
all 1479
all 1480
imp 1481 1062
imp 1482 89
imp 1483 89
imp 232 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
= 576 112
imp 104 1493
imp 971 1494
imp 1492 1495
imp 1110 1496
all 1497
all 1498
all 1499
spec 1128 112 1183
spec 1500 17 1501
spec 1461 127 1502
spec 1410 5 1503
spec 1323 1 1504
mp 1253 1505 1183
mp 1251 1506 1183
mp 1220 1507 1183
imp 1318 1319
imp 1291 1509
imp 1404 104
imp 1377 1511
all 1512
spec 1513 5 1183
spec 1510 1 1514
mp 1251 1515 1183
mp 1220 1516 1183
mp 104 1508 1517
mp 1224 1183 1518
intro 1519
gen 1520
mp 1222 1223 1521
intro 1522
dne 1523
mp 37 1183 1524
intro 1525
gen 1526
mp 1165 1185 1527
intro 1528
dne 1529
intro 1530
intro 1531
gen 1532
gen 1533
gen 1534
intro 1535
= 128 252
imp 1537 89
all 1538
imp 1539 89
+ 252 1
= 1541 127
imp 1542 89
all 1543
imp 1544 89
+ 569 1
= 1546 5
imp 1547 89
all 1548
imp 1549 89
= 8 569
imp 1551 89
all 1552
imp 1553 89
= 252 1
imp 1554 1555
imp 1550 1556
spec 214 127 1183
spec 1557 112 1558
= 619 252
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
= 1104 5
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
= 8 252
imp 1570 89
all 1571
imp 1572 89
imp 1569 1573
spec 896 112 1183
spec 1574 127 1575
spec 181 1 1183
imp 121 186
imp 797 1578
= 722 17
imp 1580 89
all 1581
imp 1582 89
= 722 5
imp 1584 89
all 1585
imp 1586 89
imp 108 1587
imp 1583 1588
all 1589
spec 125 193 1183
spec 1590 5 1591
spec 1579 1 1592
= 1104 569
imp 1594 89
all 1595
imp 1596 89
= 112 0
imp 1598 89
imp 1133 1046
all 1600
all 1601
= 619 1138
imp 1603 89
all 1604
imp 1605 89
+ 1143 127
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1602 1615
imp 1616 89
imp 1617 89
imp 232 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1133 1346
all 1627
all 1628
imp 1629 1152
imp 1630 89
imp 1631 89
imp 232 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 186
imp 1626 1641
imp 1599 1642
imp 1597 1643
+ 846 1
= 1645 576
imp 1646 89
all 1647
imp 1648 89
imp 1189 1346
all 1650
all 1651
imp 1652 1240
imp 1653 89
imp 1654 89
imp 232 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1189 1426
all 1664
all 1665
imp 1666 1209
imp 1667 89
imp 1668 89
imp 232 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 186
imp 1663 1678
imp 1253 1679
imp 1649 1680
all 1681
+ 1193 1
= 1683 747
imp 1684 89
all 1685
imp 1686 89
imp 1481 960
imp 1688 89
imp 1689 89
imp 232 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 186
imp 1440 1699
imp 1110 1700
imp 1687 1701
all 1702
all 1703
+ 1264 1
= 1705 127
imp 1706 89
all 1707
imp 1708 89
imp 1492 1111
imp 1110 1710
imp 1709 1711
all 1712
all 1713
all 1714
spec 1118 112 1183
spec 1715 127 1716
spec 1704 17 1717
spec 1682 1 1718
spec 1644 5 1719
mp 1563 1720 1183
mp 1110 1721 1183
mp 971 1722 1183
mp 1073 1723 1183
mp 436 1593 1724
imp 1319 121
spec 110 5 1183
spec 1726 1 1727
mp 104 1728 1183
mp 108 1725 1729
mp 180 1577 1730
intro 1731
mp 1564 1576 1732
mp 1545 1559 1733
imp 1108 89
= 1645 5
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1740 1554
spec 896 127 1183
spec 1741 112 1742
= 169 17
imp 1744 89
all 1745
imp 1746 89
spec 181 5 1183
= 619 17
imp 1749 89
all 1750
imp 1751 89
= 619 5
imp 1753 89
all 1754
imp 1755 89
imp 108 1756
imp 1752 1757
all 1758
spec 125 6 1183
spec 1759 1 1760
spec 1589 5 1761
= 1645 252
imp 1763 89
all 1764
imp 1765 89
= 1104 1138
imp 1767 89
all 1768
imp 1769 89
+ 1143 252
= 17 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1770 1776
imp 1777 89
imp 1778 89
imp 1629 1779
imp 1780 89
imp 1781 89
imp 232 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1602 1152
imp 1791 89
imp 1792 89
imp 232 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 1587
imp 1790 1802
imp 1599 1803
imp 1766 1804
= 1683 569
imp 1806 89
all 1807
imp 1808 89
imp 1666 1240
imp 1810 89
imp 1811 89
imp 232 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1652 1209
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
imp 1831 186
imp 1820 1832
imp 1253 1833
imp 1809 1834
all 1835
= 1705 576
imp 1837 89
all 1838
imp 1839 89
imp 1429 960
imp 1841 89
imp 1842 89
imp 232 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 186
imp 1492 1852
imp 1110 1853
imp 1840 1854
all 1855
all 1856
+ 1350 1
= 1858 127
imp 1859 89
all 1860
imp 1861 89
v n13
* 5 1863
s 1864
+ 1865 1
= 1866 258
imp 1867 89
all 1868
imp 1869 89
+ 263 1864
= 127 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
imp 251 1878
imp 925 1879
all 1880
all 1881
imp 1882 1062
imp 1883 89
imp 1884 89
imp 232 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 1111
imp 1110 1894
imp 1862 1895
all 1896
all 1897
all 1898
spec 1118 127 1183
spec 1899 112 1900
spec 1857 17 1901
spec 1836 5 1902
spec 1805 1 1903
mp 1108 1904 1183
mp 1110 1905 1183
mp 1073 1906 1183
mp 971 1907 1183
mp 186 1762 1908
= 1 5
spec 110 1 1183
spec 109 5 1911
= 1 17
refl 5
law 1914
subst 1913 5 1 1183 1915
mp 1910 1912 1916
mp 204 1909 1917
mp 1747 1748 1918
intro 1919
mp 1735 1743 1920
mp 1540 1734 1921
intro 1922
intro 1923
intro 1924
intro 1925
gen 1926
gen 1927
gen 1928
gen 1929
gen 1930
mp 1129 1536 1931
intro 1932
= 112 193
imp 1934 89
all 1935
spec 395 17 1183
= 0 17
imp 1938 89
= 2 112
imp 1940 89
all 1941
imp 1942 89
= 0 1
imp 1944 89
imp 1945 302
imp 97 1946
spec 210 0 1183
spec 1947 17 1948
spec 97 17 1183
mp 1943 1949 1950
refl 0
law 1952
subst 191 0 17 1183 1953
mp 1109 1183 1954
intro 1955
mp 1939 1951 1956
mp 550 1937 1957
imp 740 1426
all 1959
all 1960
imp 1961 834
imp 1962 89
imp 1963 89
imp 232 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
* 1 569
= 112 1973
imp 1974 89
imp 1972 1975
imp 1976 89
imp 1977 89
all 1978
= 169 620
imp 1980 89
all 1981
imp 1982 89
imp 1983 1346
all 1984
all 1985
s 356
* 1987 5
s 1988
= 1104 1989
imp 1990 89
all 1991
imp 1992 89
* 1 1989
+ 1994 252
= 17 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1993 2000
imp 2001 89
imp 2002 89
imp 1986 2003
imp 2004 89
imp 2005 89
imp 232 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 850 1426
all 2015
all 2016
imp 2017 910
imp 2018 89
imp 2019 89
imp 232 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
* 1 576
= 5 2029
imp 2030 89
imp 1698 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2028 2036
imp 850 1478
all 2038
all 2039
imp 2040 910
imp 2041 89
imp 2042 89
imp 232 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 1882 960
imp 2052 89
imp 2053 89
imp 232 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
* 1 747
= 5 2063
imp 2064 89
imp 2062 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2051 2070
all 2071
spec 982 252 1183
spec 2072 1 2073
spec 2037 17 2074
imp 568 1426
all 2076
all 2077
* 356 5
s 2079
= 1645 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 569
= 17 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
imp 2093 89
imp 2078 2094
imp 2095 89
imp 2096 89
imp 232 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
subst 2105 112 193 1183 1183
mp 2014 2075 2106
imp 1851 1975
imp 2108 89
imp 2109 89
all 2110
imp 850 1346
all 2112
all 2113
= 1104 859
imp 2115 89
all 2116
imp 2117 89
+ 864 252
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2118 2124
imp 2125 89
imp 2126 89
imp 2114 2127
imp 2128 89
imp 2129 89
imp 232 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
= 169 1193
imp 2139 89
all 2140
imp 2141 89
imp 2142 1426
all 2143
all 2144
s 620
* 2146 5
s 2147
= 722 2148
imp 2149 89
all 2150
imp 2151 89
* 1 2148
+ 2153 112
= 17 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2152 2159
imp 2160 89
imp 2161 89
imp 2145 2162
imp 2163 89
imp 2164 89
imp 232 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 1133 1478
all 2174
all 2175
imp 2176 1152
imp 2177 89
imp 2178 89
imp 232 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 2031
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2173 2192
spec 2072 5 2073
spec 2193 17 2194
subst 2105 127 6 1183 1183
mp 2138 2195 2196
= 7 252
imp 2198 89
all 2199
imp 2200 89
= 1 252
refl 127
law 2203
subst 2202 127 815 1183 2204
* 112 780
s 2206
+ 2207 1
= 2208 5
imp 2209 89
all 2210
imp 2211 89
= 1 127
refl 112
law 2214
subst 2213 112 1973 1183 2215
= 928 815
imp 2217 89
all 2218
imp 2219 89
* 17 747
s 2221
+ 2222 1
= 2223 927
imp 2224 89
all 2225
imp 2226 89
* 17 780
s 2228
= 2208 2229
imp 2230 89
all 2231
imp 2232 89
+ 2229 1
= 2234 5
imp 2235 89
all 2236
imp 2237 89
imp 2238 2212
imp 2233 2239
* 127 1256
s 2241
+ 2242 1
= 2243 17
imp 2244 89
all 2245
imp 2246 89
= 2243 5
imp 2248 89
all 2249
imp 2250 89
imp 108 2251
imp 2247 2252
all 2253
s 2029
spec 125 816 1183
spec 2254 2255 2256
spec 2240 1973 2257
+ 2221 1
= 2259 926
imp 2260 89
all 2261
imp 2262 89
+ 2206 1
= 2264 5
imp 2265 89
all 2266
imp 2267 89
= 2208 6
imp 2269 89
all 2270
imp 2271 89
imp 2268 2272
spec 175 815 1183
spec 2273 2029 2274
+ 747 1
= 2276 747
imp 2277 89
all 2278
imp 2279 89
+ 780 1
= 2281 5
imp 2282 89
all 2283
imp 2284 89
= 2264 69
imp 2286 89
all 2287
imp 2288 89
imp 2285 2289
imp 117 2290
= 1541 112
imp 2292 89
all 2293
imp 2294 89
* 252 17
+ 2296 1
= 2297 148
imp 2298 89
all 2299
imp 2300 89
imp 108 2301
imp 2295 2302
all 2303
all 2304
spec 157 5 1183
spec 2305 1 2306
spec 155 576 2307
spec 2291 576 2308
imp 1133 1879
all 2310
all 2311
imp 2312 1779
imp 2313 89
imp 2314 89
imp 232 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2187 121
imp 2323 2324
v n14
* 5 2326
s 2327
+ 2328 1
= 2329 258
imp 2330 89
all 2331
imp 2332 89
+ 263 2327
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 251 2341
imp 1189 2342
all 2343
all 2344
imp 2345 1240
imp 2346 89
imp 2347 89
imp 232 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 1189 1879
all 2357
all 2358
imp 2359 1209
imp 2360 89
imp 2361 89
imp 232 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 108
imp 2356 2371
all 2372
v n15
* 5 2374
s 2375
+ 2376 1
= 2377 258
imp 2378 89
all 2379
imp 2380 89
+ 263 2375
= 127 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
imp 251 2389
imp 925 2390
all 2391
all 2392
imp 2393 1062
imp 2394 89
imp 2395 89
imp 232 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 925 2342
all 2405
all 2406
imp 2407 960
imp 2408 89
imp 2409 89
imp 232 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 108
imp 2404 2419
all 2420
all 2421
= 2276 576
imp 2423 89
all 2424
imp 2425 89
v n16
* 5 2427
s 2428
+ 2429 1
= 2430 258
imp 2431 89
all 2432
imp 2433 89
+ 263 2428
= 127 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2434 2440
imp 2441 89
imp 251 2442
imp 925 2443
all 2444
all 2445
imp 2446 1062
imp 2447 89
imp 2448 89
imp 232 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 1074
all 2458
all 2459
all 2460
imp 2285 2461
spec 1080 576 1183
spec 2462 569 2463
= 2276 1264
imp 2465 89
all 2466
imp 2467 89
= 2281 1350
imp 2469 89
all 2470
imp 2471 89
= 1858 5
imp 2473 89
all 2474
imp 2475 89
imp 2476 2285
imp 2472 2477
+ 1256 1
= 2479 17
imp 2480 89
all 2481
imp 2482 89
= 2479 5
imp 2484 89
all 2485
imp 2486 89
imp 108 2487
imp 2483 2488
all 2489
spec 125 576 1183
spec 2490 1193 2491
spec 2478 569 2492
spec 102 576 1183
mp 2468 2493 2494
mp 1840 2495 1183
mp 2426 2464 2496
spec 2422 17 2497
spec 2373 5 2498
spec 2325 1 2499
mp 1492 2500 1183
mp 1851 2501 1183
mp 108 2309 2502
spec 92 576 1183
mp 2280 2503 2504
mp 2263 2275 2505
mp 2227 2258 2506
= 7 2221
imp 2508 89
all 2509
imp 2510 89
* 576 1
= 1 926
* 747 5
= 1 2514
* 747 1
= 2516 2063
spec 66 576 1183
spec 2517 1 2518
refl 2512
law 2520
subst 2515 2512 2029 2519 2521
refl 2029
law 2523
subst 2513 2029 2512 2522 2524
* 780 17
s 2526
+ 2527 1
= 2528 5
imp 2529 89
all 2530
imp 2531 89
* 569 1
= 1 815
* 576 5
= 1 2535
= 2512 2029
spec 66 569 1183
spec 2537 1 2538
refl 2533
law 2540
subst 2536 2533 1973 2539 2541
refl 1973
law 2543
subst 2534 1973 2533 2542 2544
= 1858 747
imp 2546 89
all 2547
imp 2548 89
= 2528 2514
imp 2550 89
all 2551
imp 2552 89
imp 108 2553
imp 298 2554
imp 2549 2555
s 1256
+ 2557 1
= 2558 780
imp 2559 89
all 2560
imp 2561 89
* 1256 17
s 2563
+ 2564 1
* 780 5
= 2565 2566
imp 2567 89
all 2568
imp 2569 89
imp 108 2570
imp 298 2571
imp 2562 2572
all 2573
s 1326
+ 2575 1
= 2576 112
imp 2577 89
all 2578
imp 2579 89
* 1326 17
s 2581
+ 2582 1
= 2583 148
imp 2584 89
all 2585
imp 2586 89
imp 108 2587
imp 298 2588
imp 2580 2589
all 2590
all 2591
spec 1097 576 1183
spec 2592 569 2593
spec 2574 1 2594
spec 2556 1 2595
mp 1840 2596 1183
imp 2187 302
imp 740 1879
all 2599
all 2600
imp 2601 834
imp 2602 89
imp 2603 89
imp 232 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 302
all 2613
= 289 576
imp 2615 89
all 2616
imp 2617 89
spec 1102 569 1183
= 289 1264
imp 2620 89
all 2621
imp 2622 89
= 289 1350
imp 2624 89
all 2625
imp 2626 89
imp 2476 302
imp 2627 2628
imp 108 302
imp 298 2630
all 2631
spec 125 51 1183
spec 2632 1193 2633
spec 2629 569 2634
= 2 747
imp 2636 89
all 2637
imp 2638 89
imp 97 293
spec 175 0 1183
spec 2640 576 2641
spec 97 576 1183
mp 2639 2642 2643
mp 2623 2635 2644
mp 1840 2645 1183
mp 2618 2619 2646
spec 2614 17 2647
spec 2598 1 2648
mp 1851 2649 1183
mp 302 2597 2650
spec 92 1 1183
mp 92 2651 2652
subst 2532 2533 1973 2545 2653
subst 2511 2512 2029 2525 2654
mp 2220 2507 2655
subst 2212 1973 112 2216 2656
subst 2201 815 127 2205 2657
intro 2658
mp 1974 1183 1183
intro 2660
intro 2661
mp 2108 1183 2662
intro 2663
dne 2664
mp 1974 2659 2665
intro 2666
mp 1851 1183 1183
intro 2668
intro 2669
mp 2108 1183 2670
intro 2671
dne 2672
mp 1851 2667 2673
intro 2674
mp 2109 2675 1183
mp 1108 1183 2676
intro 2677
gen 2678
mp 2111 2197 2679
intro 2680
dne 2681
intro 2682
mp 1976 1183 2662
intro 2684
dne 2685
mp 1974 2683 2686
intro 2687
mp 1972 1183 1183
intro 2689
intro 2690
mp 1976 1183 2691
intro 2692
dne 2693
mp 1972 2688 2694
intro 2695
mp 1977 2696 1183
mp 1085 1183 2697
intro 2698
gen 2699
mp 1979 2107 2700
intro 2701
dne 2702
mp 1583 1183 2703
intro 2704
gen 2705
mp 1936 1958 2706
intro 2707
dne 2708
intro 2709
intro 2710
intro 2711
intro 2712
gen 2713
gen 2714
gen 2715
gen 2716
gen 2717
mp 1119 1933 2718
intro 2719
imp 921 302
all 2721
imp 1100 2722
all 2723
imp 1026 302
all 2725
ind 1100
imp 236 830
all 2728
all 2729
imp 2730 1015
imp 2731 89
imp 2732 89
imp 232 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 1027
spec 1029 5 1183
spec 2742 1 2743
mp 1026 2744 1183
refl 1
law 2746
subst 1910 1 51 2745 2747
spec 92 51 1183
subst 302 51 1 2748 2749
intro 2750
gen 2751
mp 2726 2727 2752
imp 2142 941
all 2754
all 2755
imp 2756 2162
imp 2757 89
imp 2758 89
imp 232 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
* 1 127
= 5 2768
imp 2769 89
imp 1801 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2767 2775
imp 850 1046
all 2777
all 2778
imp 2779 910
imp 2780 89
imp 2781 89
imp 232 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
* 1 252
= 5 2791
imp 2792 89
imp 1454 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2790 2798
all 2799
spec 982 17 1183
spec 2800 5 2801
spec 2776 1 2802
mp 921 2803 1183
mp 973 1183 1183
intro 2805
intro 2806
mp 975 1183 2807
intro 2808
dne 2809
subst 1913 5 972 2810 1915
spec 309 1 1183
spec 308 112 2812
imp 1801 302
spec 2814 1 1183
mp 971 1183 1183
intro 2816
intro 2817
mp 975 1183 2818
intro 2819
dne 2820
mp 971 2815 2821
mp 302 2813 2822
mp 417 2823 1183
subst 302 972 5 2811 2824
mp 298 1183 2825
intro 2826
gen 2827
mp 978 2804 2828
intro 2829
dne 2830
intro 2831
gen 2832
intro 2833
gen 2834
mp 2724 2753 2835
intro 2836
gen 2837
mp 1103 2720 2838
intro 2839
* 618 17
+ 2841 1
= 2842 148
imp 2843 89
all 2844
imp 2845 89
= 1087 2841
imp 2847 89
all 2848
imp 2849 89
* 252 112
s 2851
+ 2852 1
* 620 112
= 2853 2854
imp 2855 89
all 2856
imp 2857 89
+ 2854 1
= 2859 5
imp 2860 89
all 2861
imp 2862 89
= 2853 5
imp 2864 89
all 2865
imp 2866 89
imp 2863 2867
imp 2858 2868
* 569 127
s 2870
+ 2871 1
= 2872 17
imp 2873 89
all 2874
imp 2875 89
= 2872 5
imp 2877 89
all 2878
imp 2879 89
imp 108 2880
imp 2876 2881
all 2882
s 148
spec 125 2884 1183
spec 2883 2079 2885
spec 2869 70 2886
+ 146 51
+ 2888 1
= 2889 2841
imp 2890 89
all 2891
imp 2892 89
= 1087 2888
imp 2894 89
all 2895
imp 2896 89
+ 2851 51
= 2853 2898
imp 2899 89
all 2900
imp 2901 89
+ 2898 1
= 2903 5
imp 2904 89
all 2905
imp 2906 89
imp 2907 2867
imp 2902 2908
+ 148 51
spec 2883 2910 2885
spec 2909 2079 2911
= 2884 2910
= 1086 1
imp 2914 2867
spec 110 2884 1183
spec 2915 2910 2916
* 5 112
+ 51 2918
= 1 2888
= 2888 1
+ 2918 51
* 17 127
+ 2923 1
+ 1 2923
= 2924 2925
spec 15 2918 1183
spec 2926 51 2927
+ 1 51
= 2888 2929
* 127 1
= 2931 2768
spec 66 112 1183
spec 2932 5 2933
refl 2910
law 2935
subst 2930 148 2918 2934 2936
subst 2921 2922 2919 2928 2937
subst 2920 2910 2919 2938 2936
s 2918
+ 2923 51
= 1 2941
= 2941 1
+ 2918 0
s 2944
+ 2923 0
s 2946
= 2947 193
add0 2918
law 2949
refl 2945
law 2951
subst 2948 2944 2918 2950 2952
addS 2918 0
law 2954
subst 2943 2945 2940 2953 2955
refl 2922
law 2957
subst 2942 2922 2940 2956 2958
= 1086 193
refl 2884
law 2961
subst 2960 148 2918 2934 2962
subst 2914 2940 2922 2959 2963
subst 2914 2922 2919 2928 2964
subst 2914 2919 2910 2939 2965
mp 2913 2917 2966
mp 2897 2912 2967
+ 146 17
+ 2969 1
= 2970 2841
imp 2971 89
all 2972
imp 2973 89
= 2889 2969
imp 2975 89
all 2976
imp 2977 89
+ 2851 112
= 2903 2979
imp 2980 89
all 2981
imp 2982 89
+ 2979 1
= 2984 5
imp 2985 89
all 2986
imp 2987 89
imp 2988 2907
imp 2983 2989
+ 2870 51
+ 2991 1
= 2992 17
imp 2993 89
all 2994
imp 2995 89
= 2992 5
imp 2997 89
all 2998
imp 2999 89
imp 108 3000
imp 2996 3001
all 3002
+ 148 5
spec 125 2910 1183
spec 3003 3004 3005
spec 2990 2079 3006
= 147 146
imp 3008 89
all 3009
imp 3010 89
+ 2851 1
= 3012 2851
imp 3013 89
all 3014
imp 3015 89
+ 2851 5
= 2903 3017
imp 3018 89
all 3019
imp 3020 89
imp 302 3021
imp 3016 3022
+ 2870 1
= 3024 2870
imp 3025 89
all 3026
imp 3027 89
+ 2870 17
+ 3029 1
+ 2870 5
= 3030 3031
imp 3032 89
all 3033
imp 3034 89
imp 108 3035
imp 3028 3036
all 3037
* 576 252
+ 3039 1
= 3040 112
imp 3041 89
all 3042
imp 3043 89
+ 3039 17
+ 3045 1
= 3046 135
imp 3047 89
all 3048
imp 3049 89
imp 108 3050
imp 3044 3051
all 3052
all 3053
spec 144 148 1183
spec 3054 148 3055
spec 3038 51 3056
spec 3023 5 3057
spec 92 148 1183
mp 3011 3058 3059
mp 298 3060 1183
mp 2978 3007 3061
= 3004 2079
= 2969 1
imp 3064 2988
spec 110 3004 1183
spec 3065 2079 3066
+ 5 2918
= 1 2841
= 2841 1
+ 51 112
* 3071 5
+ 51 127
* 3073 17
= 3074 1
+ 218 148
* 51 17
+ 3077 146
= 3078 1
+ 5 148
+ 17 146
= 3081 25
refl 3080
law 3083
subst 3082 148 2918 2934 3084
+ 1 146
= 3078 3086
spec 56 5 1183
refl 3076
law 3089
subst 3087 218 5 3088 3090
subst 3079 3080 3068 3085 3091
* 3073 1
+ 55 2931
= 3093 3094
+ 51 5
* 3096 1
+ 55 59
= 3097 3098
all 3099
spec 80 51 1183
spec 3100 112 3101
spec 3095 5 3102
subst 3075 3076 3068 3092 3103
* 1 17
= 2841 3105
= 618 1
+ 112 51
+ 1 127
= 128 3109
spec 15 112 1183
spec 3110 51 3111
+ 127 51
= 1 3113
= 3113 1
+ 112 0
s 3116
+ 127 0
s 3118
= 3119 193
add0 112
law 3121
refl 3117
law 3123
subst 3120 3116 112 3122 3124
addS 112 0
law 3126
subst 3115 3117 356 3125 3127
refl 3108
law 3129
subst 3114 3108 356 3128 3130
subst 3107 3108 3071 3112 3131
refl 2079
law 3133
subst 3106 356 3071 3132 3134
subst 3070 3072 3068 3104 3135
subst 3069 2079 3068 3136 3134
+ 2918 5
spec 2926 5 2927
= 2969 42
refl 3004
law 3141
subst 3140 148 2918 2934 3142
subst 3064 3138 3068 3139 3143
subst 3064 3068 2079 3137 3144
mp 3063 3067 3145
mp 2974 3062 3146
mp 2893 2968 3147
mp 2850 2887 3148
* 127 5
= 2859 3150
imp 3151 89
all 3152
imp 3153 89
imp 121 3154
imp 1108 3155
* 846 17
+ 3157 1
* 252 5
= 3158 3159
imp 3160 89
all 3161
imp 3162 89
imp 108 3163
imp 1766 3164
all 3165
= 1683 112
imp 3167 89
all 3168
imp 3169 89
* 1193 17
+ 3171 1
= 3172 148
imp 3173 89
all 3174
imp 3175 89
imp 108 3176
imp 3170 3177
all 3178
all 3179
spec 157 356 1183
spec 3180 17 3181
spec 3166 5 3182
spec 3156 1 3183
mp 1085 3184 1183
mp 108 3185 1183
mp 2846 3149 3186
intro 3187
intro 3188
intro 3189
gen 3190
gen 3191
gen 3192
gen 3193
mp 1098 2840 3194
intro 3195
imp 2142 1046
all 3197
all 3198
= 619 2148
imp 3200 89
all 3201
imp 3202 89
+ 2153 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
imp 3199 3212
imp 3213 89
imp 3214 89
imp 232 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 2767 108
imp 3223 3224
all 3225
all 3226
imp 1077 3227
all 3228
imp 236 941
all 3230
all 3231
= 619 219
imp 3233 89
all 3234
imp 3235 89
+ 224 127
= 17 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3236 3242
imp 3243 89
imp 3244 89
imp 3232 3245
imp 3246 89
imp 3247 89
imp 232 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 2741 108
imp 3256 3257
all 3258
all 3259
ind 1077
imp 236 1046
all 3262
all 3263
imp 3264 1015
imp 3265 89
imp 3266 89
imp 232 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 1027
spec 1029 112 1183
spec 3276 5 3277
mp 3256 3278 1183
subst 1913 5 51 3279 1915
= 51 1
imp 3232 1015
imp 3282 89
imp 3283 89
imp 232 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 1027
spec 1029 17 1183
spec 3293 1 3294
mp 2741 3295 1183
subst 1910 1 51 3296 2747
refl 51
law 3298
subst 3281 51 1 3297 3299
subst 1910 51 5 3280 3300
mp 104 1728 3301
intro 3302
intro 3303
gen 3304
gen 3305
mp 3260 3261 3306
= 17 2791
imp 3308 89
imp 1640 3309
imp 3310 89
imp 3311 89
all 3312
= 169 1264
imp 3314 89
all 3315
imp 3316 89
imp 3317 1346
all 3318
all 3319
s 846
* 3321 5
s 3322
= 722 3323
imp 3324 89
all 3325
imp 3326 89
* 1 3323
+ 3328 112
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
imp 3336 89
imp 3320 3337
imp 3338 89
imp 3339 89
imp 232 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
= 5 1973
imp 3349 89
imp 1677 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3348 3355
all 2037
spec 982 127 1183
spec 3357 17 3358
spec 3356 5 3359
mp 3223 3360 1183
imp 1831 3309
imp 3362 89
imp 3363 89
all 3364
imp 3317 1046
all 3366
all 3367
= 619 3323
imp 3369 89
all 3370
imp 3371 89
+ 3328 127
= 17 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 3380 89
imp 3368 3381
imp 3382 89
imp 3383 89
imp 232 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
= 169 1350
imp 3393 89
all 3394
imp 3395 89
imp 3396 1346
all 3397
all 3398
s 1193
* 3400 5
s 3401
= 722 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 112
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3399 3416
imp 3417 89
imp 3418 89
imp 232 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 1260 1426
all 3428
all 3429
imp 3430 1307
imp 3431 89
imp 3432 89
imp 232 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 3350
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3427 3446
spec 3357 112 3358
spec 3447 5 3448
mp 3392 3449 1183
* 17 576
+ 3451 1
= 3452 112
imp 3453 89
all 3454
imp 3455 89
= 128 3451
imp 3457 89
all 3458
imp 3459 89
* 112 747
= 1541 3461
imp 3462 89
all 3463
imp 3464 89
+ 3461 1
= 3466 5
imp 3467 89
all 3468
imp 3469 89
= 1541 5
imp 3471 89
all 3472
imp 3473 89
imp 3470 3474
imp 3465 3475
= 1546 17
imp 3477 89
all 3478
imp 3479 89
imp 108 1550
imp 3480 3481
all 3482
spec 125 112 1183
spec 3483 984 3484
spec 3476 17 3485
= 112 984
= 127 1
imp 3488 3474
spec 110 112 1183
spec 3489 984 3490
mp 3487 3491 1183
mp 3460 3486 3492
+ 984 1
= 3494 112
imp 3495 89
all 3496
imp 3497 89
= 3452 984
imp 3499 89
all 3500
imp 3501 89
= 3466 3451
imp 3503 89
all 3504
imp 3505 89
= 3452 5
imp 3507 89
all 3508
imp 3509 89
imp 3510 3470
imp 3506 3511
* 127 780
+ 3513 1
= 3514 17
imp 3515 89
all 3516
imp 3517 89
= 3514 5
imp 3519 89
all 3520
imp 3521 89
imp 108 3522
imp 3518 3523
all 3524
spec 125 984 1183
spec 3525 2791 3526
spec 3512 17 3527
+ 576 1
= 3529 569
imp 3530 89
all 3531
imp 3532 89
= 2276 5
imp 3534 89
all 3535
imp 3536 89
= 3466 69
imp 3538 89
all 3539
imp 3540 89
imp 3537 3541
imp 117 3542
spec 155 569 2307
spec 3543 252 3544
imp 1260 1478
all 3546
all 3547
imp 3548 1280
imp 3549 89
imp 3550 89
imp 232 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3441 121
imp 3559 3560
imp 1330 1879
all 3562
all 3563
imp 3564 1366
imp 3565 89
imp 3566 89
imp 232 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 1330 1478
all 3576
all 3577
imp 3578 1393
imp 3579 89
imp 3580 89
imp 232 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 108
imp 3575 3590
all 3591
spec 3592 5 1183
spec 3561 1 3593
mp 1820 3594 1183
mp 1831 3595 1183
mp 108 3545 3596
mp 3533 3597 1183
mp 3502 3528 3598
= 2791 17
= 984 1
imp 3601 3510
spec 110 2791 1183
spec 3602 17 3603
= 1 112
refl 17
law 3606
subst 3605 17 2791 1183 3607
mp 3600 3604 3608
mp 3498 3599 3609
mp 3456 3493 3610
intro 3611
mp 3308 1183 1183
intro 3613
intro 3614
mp 3362 1183 3615
intro 3616
dne 3617
mp 3308 3612 3618
intro 3619
mp 1831 1183 1183
intro 3621
intro 3622
mp 3362 1183 3623
intro 3624
dne 3625
mp 1831 3620 3626
intro 3627
mp 3363 3628 1183
mp 132 1183 3629
intro 3630
gen 3631
mp 3365 3450 3632
intro 3633
dne 3634
intro 3635
mp 3310 1183 3615
intro 3637
dne 3638
mp 3308 3636 3639
intro 3640
mp 1640 1183 1183
intro 3642
intro 3643
mp 3310 1183 3644
intro 3645
dne 3646
mp 1640 3641 3647
intro 3648
mp 3311 3649 1183
mp 117 1183 3650
intro 3651
gen 3652
mp 3313 3361 3653
intro 3654
dne 3655
intro 3656
intro 3657
gen 3658
gen 3659
intro 3660
gen 3661
mp 3229 3307 3662
intro 3663
gen 3664
gen 3665
mp 1081 3196 3666
intro 3667
= 5 51
= 17 51
s 3077
= 619 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 127
= 112 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
= 7 3671
imp 3685 89
all 3686
imp 3687 89
+ 3676 5
= 112 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
= 112 1
imp 3696 3697
imp 3684 3698
* 51 112
s 3700
= 169 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 17
= 127 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
= 7 3701
imp 3715 89
all 3716
imp 3717 89
+ 3706 5
= 127 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 104
imp 3714 3727
all 3728
= 569 519
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 517 3734
imp 3735 89
= 569 674
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 673 3741
imp 3742 89
imp 3743 104
imp 3736 3744
all 3745
all 3746
all 3747
spec 687 5 1183
spec 3748 1 3749
spec 685 0 3750
spec 3729 17 3751
spec 3699 51 3752
mp 1014 3753 1183
mp 232 3754 1183
intro 3755
mp 1014 1183 1183
intro 3757
intro 3758
mp 1016 1183 3759
intro 3760
dne 3761
mp 1014 3756 3762
intro 3763
mp 1002 1183 1183
intro 3765
intro 3766
mp 1016 1183 3767
intro 3768
dne 3769
mp 1002 3764 3770
intro 3771
mp 1017 1183 1183
intro 3773
intro 3774
mp 1019 1183 3775
intro 3776
dne 3777
mp 1017 3772 3778
intro 3779
mp 232 1183 1183
intro 3781
intro 3782
mp 1019 1183 3783
intro 3784
dne 3785
mp 232 3780 3786
intro 3787
mp 1020 3788 1183
mp 3670 1183 3789
intro 3790
gen 3791
mp 1022 1183 3792
intro 3793
dne 3794
mp 3669 1183 3795
intro 3796
gen 3797
mp 1025 1183 3798
intro 3799
dne 3800
intro 3801
gen 3802
gen 3803
mp 1030 3668 3804
intro 3805
= 17 2768
imp 3807 89
imp 1801 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
= 112 2791
imp 3814 89
imp 1831 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
* 620 17
s 3821
= 7 3822
imp 3823 89
all 3824
imp 3825 89
* 1 3822
+ 3827 5
= 112 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3826 3833
imp 3834 89
imp 3835 89
all 3836
= 252 244
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 242 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
all 3847
spec 393 5 1183
spec 3848 1 3849
spec 391 112 3850
= 127 1973
imp 3852 89
imp 3441 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
spec 3856 1 1183
= 127 225
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 223 3864
imp 3865 89
= 569 244
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 242 3871
imp 3872 89
= 569 1038
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 1037 3878
imp 3879 89
imp 3873 3880
imp 1133 3881
all 3882
all 3883
= 169 1138
imp 3885 89
all 3886
imp 3887 89
+ 1143 17
= 127 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
imp 3896 89
imp 3884 3897
imp 3898 89
imp 3899 89
imp 3866 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
spec 1829 17 1183
= 217 3671
imp 3907 89
all 3908
imp 3909 89
+ 3676 51
= 112 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
* 256 127
s 3919
= 928 3920
imp 3921 89
all 3922
imp 3923 89
* 1 3920
+ 3925 926
= 252 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3924 3931
imp 3932 89
imp 804 3933
imp 925 3934
all 3935
all 3936
imp 3937 3836
imp 3938 89
imp 3939 89
imp 3918 3940
imp 3941 89
spec 3903 5 1183
mp 3918 1183 1183
= 722 1264
imp 3945 89
all 3946
imp 3947 89
= 7 441
imp 3949 89
all 3950
imp 3951 89
* 1 441
+ 3953 5
= 569 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
* 1987 252
s 3962
= 1033 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 1031
= 569 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
imp 3961 3976
imp 3948 3977
* 256 569
s 3979
= 1333 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 1331
= 576 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
imp 585 3993
imp 3396 3994
all 3995
spec 3996 5 1183
spec 3978 1 3997
= 3529 1193
imp 3999 89
all 4000
imp 4001 89
= 722 747
imp 4003 89
all 4004
imp 4005 89
imp 3537 1587
imp 4006 4007
spec 1759 569 1760
spec 4008 846 4009
mp 925 4010 1183
spec 102 569 1183
mp 4002 4011 4012
mp 2142 3998 4013
mp 804 4014 1183
intro 4015
intro 4016
gen 4017
gen 4018
mp 3937 1183 4019
mp 3835 4020 1183
intro 4021
mp 3939 3944 4022
intro 4023
mp 3942 3943 4024
intro 4025
mp 3905 3906 4026
intro 4027
mp 1831 1183 4028
* 2146 17
s 4030
= 986 4031
imp 4032 89
all 4033
imp 4034 89
* 1 4031
+ 4036 984
= 112 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4035 4042
imp 4043 89
= 619 4031
imp 4045 89
all 4046
imp 4047 89
+ 4036 127
= 112 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4048 4054
imp 4055 89
* 3321 112
s 4057
= 1104 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 252
= 127 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
= 7 4058
imp 4072 89
all 4073
imp 4074 89
+ 4063 5
= 127 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 3488
imp 4071 4084
* 3400 127
s 4086
= 169 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 17
= 252 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
= 7 4087
imp 4101 89
all 4102
imp 4103 89
+ 4092 5
= 252 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 104
imp 4100 4113
all 4114
= 169 441
imp 4116 89
all 4117
imp 4118 89
+ 3953 17
= 569 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 3961 104
imp 4127 4128
all 4129
all 4130
= 576 519
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 517 4136
imp 4137 89
= 576 674
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 673 4143
imp 4144 89
imp 4145 104
imp 4138 4146
all 4147
all 4148
all 4149
spec 687 17 1183
spec 4150 5 4151
spec 4131 618 4152
spec 4115 112 4153
spec 4085 2791 4154
mp 4056 4155 1183
= 1104 620
imp 4157 89
all 4158
imp 4159 89
= 1645 846
imp 4161 89
all 4162
imp 4163 89
* 846 112
s 4165
= 7 4166
imp 4167 89
all 4168
imp 4169 89
* 1 4166
+ 4171 5
= 127 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4170 4177
imp 4178 89
= 817 4058
imp 4180 89
all 4181
imp 4182 89
+ 4063 815
= 127 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4183 4189
imp 4190 89
imp 4179 4191
imp 4164 4192
imp 2142 3934
all 4194
spec 4195 127 1183
spec 4193 1 4196
spec 92 618 1183
mp 4160 4197 4198
mp 3835 4199 1183
mp 4044 4156 4200
mp 3814 4029 4201
intro 4202
mp 3817 3859 4203
intro 4204
mp 3858 1183 4205
intro 4206
gen 4207
mp 3837 3851 4208
intro 4209
dne 4210
intro 4211
mp 909 1183 1183
intro 4213
intro 4214
mp 911 1183 4215
intro 4216
dne 4217
mp 909 4212 4218
intro 4219
mp 853 1183 1183
intro 4221
intro 4222
mp 911 1183 4223
intro 4224
dne 4225
mp 853 4220 4226
intro 4227
mp 912 1183 1183
intro 4229
intro 4230
mp 914 1183 4231
intro 4232
dne 4233
mp 912 4228 4234
intro 4235
mp 914 1183 3783
intro 4237
dne 4238
mp 232 4236 4239
intro 4240
mp 915 4241 1183
mp 3820 1183 4242
intro 4243
gen 4244
mp 917 1183 4245
intro 4246
dne 4247
mp 3813 1183 4248
intro 4249
gen 4250
mp 920 1183 4251
intro 4252
dne 4253
intro 4254
gen 4255
gen 4256
gen 4257
mp 983 3806 4258
intro 4259
imp 204 89
spec 616 1 1183
spec 615 5 4262
mp 4261 4263 1183
mp 186 1183 4264
intro 4265
dne 4266
intro 4267
gen 4268
gen 4269
mp 897 4260 4270
intro 4271
imp 921 89
all 4273
imp 4274 89
imp 891 4275
all 4276
imp 1026 89
all 4278
imp 4279 89
ind 891
spec 4278 51 1183
spec 287 1 1183
mp 287 4282 4283
intro 4284
mp 4280 4281 4285
imp 2767 89
all 4287
imp 4288 89
spec 4287 3105 1183
* 112 569
s 4291
+ 4292 1
= 4293 2148
imp 4294 89
all 4295
imp 4296 89
+ 2153 4291
= 17 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4297 4303
imp 4304 89
imp 4305 89
imp 2756 4306
imp 4307 89
imp 4308 89
imp 232 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 971 4317
imp 740 1046
all 4319
all 4320
imp 4321 834
imp 4322 89
imp 4323 89
imp 232 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
* 112 576
s 4333
+ 4334 1
= 4335 859
imp 4336 89
all 4337
imp 4338 89
+ 864 4333
= 17 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4339 4345
imp 4346 89
imp 4347 89
imp 2779 4348
imp 4349 89
imp 4350 89
imp 232 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4332 4359
all 4360
spec 887 17 1183
spec 4361 5 4362
spec 4318 1 4363
mp 845 4364 1183
mp 884 4290 4365
intro 4366
mp 4289 1183 4367
intro 4368
gen 4369
mp 890 1183 4370
intro 4371
dne 4372
intro 4373
gen 4374
mp 4277 4286 4375
gen 4376
mp 893 4272 4377
intro 4378
* 127 569
s 4380
+ 4381 1
= 4382 2148
imp 4383 89
all 4384
imp 4385 89
+ 2153 4380
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
imp 4394 89
imp 2756 4395
imp 4396 89
imp 4397 89
imp 232 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
* 252 576
s 4407
+ 4408 1
= 4409 3323
imp 4410 89
all 4411
imp 4412 89
+ 3328 4407
= 17 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 4421 89
imp 3368 4422
imp 4423 89
imp 4424 89
imp 232 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
= 7 438
imp 4434 89
all 4435
imp 4436 89
* 1 438
+ 4438 5
= 569 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
imp 4446 251
imp 3317 4447
all 4448
all 4449
imp 4450 89
imp 4421 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 585 251
imp 3396 4459
all 4460
all 4461
imp 4462 89
imp 3415 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 780 749
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 746 4476
imp 4477 89
imp 4478 251
imp 740 4479
all 4480
all 4481
imp 4482 89
imp 736 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
all 4491
all 4492
spec 772 5 1183
spec 4493 1 4494
spec 770 356 4495
spec 4471 2923 4496
* 569 747
s 4498
+ 4499 1
= 4500 3402
imp 4501 89
all 4502
imp 4503 89
+ 3407 4498
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4504 4510
imp 4511 89
imp 4512 89
imp 3399 4513
imp 4514 89
imp 4515 89
imp 232 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
= 169 2557
imp 4525 89
all 4526
imp 4527 89
imp 4528 1426
all 4529
all 4530
* 576 780
s 4532
+ 4533 1
s 1264
* 4535 5
s 4536
= 4534 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 4532
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 89
imp 4531 4551
imp 4552 89
imp 4553 89
imp 232 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
= 112 225
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 223 4567
imp 4568 89
= 252 1338
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 1337 4574
imp 4575 89
imp 3844 4576
imp 3396 4577
all 4578
all 4579
= 112 4505
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4504 4585
imp 4586 89
imp 4587 89
imp 4580 4588
imp 4589 89
imp 4590 89
imp 4569 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
spec 4560 5 1183
spec 4594 1 1183
= 217 3701
imp 4599 89
all 4600
imp 4601 89
+ 3706 51
= 127 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
= 289 846
imp 4611 89
all 4612
imp 4613 89
= 289 1193
imp 4615 89
all 4616
imp 4617 89
* 51 127
s 4619
= 7 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 5
= 252 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
imp 4633 3696
imp 4618 4634
spec 4449 0 1183
spec 4635 51 4636
spec 293 252 1183
mp 4614 4637 4638
mp 4610 4639 1183
mp 232 1183 4640
= 5 576
imp 4642 89
* 256 252
s 4644
= 1033 4645
imp 4646 89
all 4647
imp 4648 89
* 1 4645
+ 4650 1031
= 569 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4649 4656
imp 4657 89
+ 256 1
= 4659 1264
imp 4660 89
all 4661
imp 4662 89
+ 1987 1
= 4664 1350
imp 4665 89
all 4666
imp 4667 89
* 1987 569
s 4669
= 7 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 5
= 576 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
* 1987 127
s 4684
= 7 4685
imp 4686 89
all 4687
imp 4688 89
* 1 4685
+ 4690 5
= 252 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4689 4696
imp 4697 89
imp 4683 4698
imp 4668 4699
imp 756 4446
imp 4528 4701
all 4702
spec 4703 6 1183
spec 4700 2063 4704
= 4664 6
imp 4706 89
all 4707
imp 4708 89
imp 1587 4709
spec 175 6 1183
spec 4710 576 4711
mp 1133 4712 1183
mp 4663 4705 4713
= 722 780
imp 4715 89
all 4716
imp 4717 89
* 356 569
s 4719
= 7 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 5
= 576 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
= 1333 4670
imp 4734 89
all 4735
imp 4736 89
+ 4675 1331
= 576 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 4733 4745
imp 4718 4746
* 256 576
s 4748
= 1413 4749
imp 4750 89
all 4751
imp 4752 89
* 1 4749
+ 4754 1411
= 747 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4753 4760
imp 4761 89
imp 756 4762
imp 1260 4763
all 4764
spec 4765 5 1183
spec 4747 1 4766
mp 1133 4767 1183
all 4703
= 169 2575
imp 4770 89
all 4771
imp 4772 89
imp 4773 790
all 4774
all 4775
= 722 1350
imp 4777 89
all 4778
imp 4779 89
imp 681 4733
imp 4780 4781
imp 4776 4782
s 1462
= 169 4784
imp 4785 89
all 4786
imp 4787 89
* 168 780
s 4789
= 7 4790
imp 4791 89
all 4792
imp 4793 89
* 1 4790
+ 4795 5
= 1256 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4794 4801
imp 4802 89
imp 4803 756
imp 4788 4804
all 4805
all 4806
imp 4446 756
imp 4528 4808
imp 4807 4809
all 4810
* 168 1256
s 4812
= 7 4813
imp 4814 89
all 4815
imp 4816 89
* 1 4813
+ 4818 5
= 1326 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
imp 4826 789
imp 568 4827
all 4828
all 4829
imp 585 789
imp 797 4831
imp 4830 4832
all 4833
all 4834
* 168 1326
s 4836
= 7 4837
imp 4838 89
all 4839
imp 4840 89
* 1 4837
+ 4842 5
= 1462 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4841 4848
imp 4849 89
= 1256 578
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 575 4855
imp 4856 89
imp 4850 4857
imp 568 4858
all 4859
all 4860
= 747 700
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 698 4866
imp 4867 89
imp 4868 4803
imp 797 4869
imp 4861 4870
all 4871
all 4872
all 4873
* 168 1462
s 4875
= 7 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 5
= 1863 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 4889 585
imp 568 4890
all 4891
all 4892
imp 804 4826
imp 797 4894
imp 4893 4895
all 4896
all 4897
all 4898
all 4899
= 2326 782
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 779 4905
imp 4906 89
imp 4907 585
imp 568 4908
all 4909
all 4910
= 1462 578
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 575 4916
imp 4917 89
imp 804 4918
imp 797 4919
imp 4911 4920
all 4921
all 4922
all 4923
all 4924
all 4925
spec 813 252 1183
spec 4926 127 4927
spec 4900 112 4928
spec 4874 17 4929
spec 4835 1193 4930
spec 4811 5 4931
spec 4783 1 4932
mp 4769 4933 1183
mp 3317 4934 1183
mp 251 4935 1183
mp 4446 4768 4936
mp 4658 4714 4937
intro 4938
= 25 747
imp 4940 89
all 4941
imp 4942 89
imp 1319 89
imp 4944 1587
imp 121 4945
spec 210 5 1183
spec 4946 576 4947
= 722 6
imp 4949 89
all 4950
imp 4951 89
imp 4952 121
spec 325 5 1183
spec 4953 576 4954
mp 3317 4955 1183
mp 4943 4948 4956
mp 4643 4957 1183
mp 1133 4939 4958
mp 1045 1183 4959
intro 4960
* 17 1256
s 4962
+ 4963 1
s 6
* 4965 127
s 4966
= 4964 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 4962
= 252 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
subst 1913 5 576 1183 1915
s 1350
* 4982 127
s 4983
= 1333 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 1331
= 252 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
* 1264 112
s 4998
= 7 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 5
= 127 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
= 1683 4999
imp 5013 89
all 5014
imp 5015 89
+ 5004 576
= 127 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
* 1350 127
s 5025
= 1705 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 747
= 252 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
= 7 5026
imp 5040 89
all 5041
imp 5042 89
+ 5031 5
= 252 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5043 5049
imp 5050 89
= 576 1
imp 5051 5052
imp 5039 5053
* 2557 252
s 5055
= 169 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 17
= 569 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
= 7 5056
imp 5070 89
all 5071
imp 5072 89
+ 5061 5
= 569 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 104
imp 5069 5082
all 5083
= 169 4720
imp 5085 89
all 5086
imp 5087 89
+ 4725 17
= 576 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
imp 4733 104
imp 5096 5097
all 5098
all 5099
= 747 519
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 517 5105
imp 5106 89
= 747 674
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 673 5112
imp 5113 89
imp 5114 104
imp 5107 5115
all 5116
all 5117
all 5118
spec 687 112 1183
spec 5119 17 5120
spec 5100 576 5121
spec 5084 569 5122
spec 5054 1 5123
* 1264 252
s 5125
= 1683 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 576
= 569 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
= 1705 1264
imp 5140 89
all 5141
imp 5142 89
= 1858 1350
imp 5144 89
all 5145
imp 5146 89
* 1350 569
s 5148
= 7 5149
imp 5150 89
all 5151
imp 5152 89
* 1 5149
+ 5154 5
= 576 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
imp 5162 5051
imp 5147 5163
spec 4703 576 1183
spec 5164 569 5165
spec 92 1193 1183
mp 5143 5166 5167
mp 5139 5168 1183
mp 5024 5124 5169
= 169 482
imp 5171 89
all 5172
imp 5173 89
* 1 482
+ 5175 17
= 252 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
subst 5183 5 576 1183 1183
mp 5012 5170 5184
subst 4997 569 1 5185 1183
subst 4980 576 5 4981 5186
mp 1045 1183 5187
intro 5188
mp 4643 4961 5189
intro 5190
dne 5191
intro 5192
intro 5193
gen 5194
gen 5195
mp 3368 1183 5196
mp 4421 5197 1183
intro 5198
mp 4424 4641 5199
intro 5200
mp 4427 4598 5201
intro 5202
mp 4596 4597 5203
intro 5204
intro 5205
mp 4450 1183 1183
intro 5207
intro 5208
mp 4452 1183 5209
intro 5210
dne 5211
mp 4450 5206 5212
intro 5213
mp 4421 1183 1183
intro 5215
intro 5216
mp 4452 1183 5217
intro 5218
dne 5219
mp 4421 5214 5220
intro 5221
mp 4453 5222 1183
mp 4562 1183 5223
intro 5224
gen 5225
mp 4455 1183 5226
intro 5227
dne 5228
mp 4524 1183 5229
intro 5230
gen 5231
mp 4458 4497 5232
intro 5233
dne 5234
intro 5235
mp 736 1183 1183
intro 5237
intro 5238
mp 835 1183 5239
intro 5240
dne 5241
mp 736 5236 5242
intro 5243
mp 833 1183 1183
intro 5245
intro 5246
mp 835 1183 5247
intro 5248
dne 5249
mp 833 5244 5250
intro 5251
mp 836 1183 1183
intro 5253
intro 5254
mp 838 1183 5255
intro 5256
dne 5257
mp 836 5252 5258
intro 5259
mp 838 1183 3783
intro 5261
dne 5262
mp 232 5260 5263
intro 5264
mp 839 5265 1183
mp 4433 1183 5266
intro 5267
gen 5268
mp 841 1183 5269
intro 5270
dne 5271
mp 4406 1183 5272
intro 5273
gen 5274
mp 844 1183 5275
intro 5276
dne 5277
intro 5278
gen 5279
gen 5280
gen 5281
mp 888 4379 5282
intro 5283
* 356 576
s 5285
= 7 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 5
= 747 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 5299 89
all 5300
imp 789 89
all 5302
imp 5303 89
= 1256 244
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 242 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
all 5314
spec 393 569 1183
spec 5315 252 5316
spec 5304 5 5317
= 169 5286
imp 5319 89
all 5320
imp 5321 89
+ 5291 17
= 747 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
* 618 747
s 5331
= 7 5332
imp 5333 89
all 5334
imp 5335 89
* 1 5332
+ 5337 5
= 780 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5336 5343
imp 5344 89
* 618 569
s 5346
= 169 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 17
= 576 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
= 7 5347
imp 5361 89
all 5362
imp 5363 89
+ 5352 5
= 576 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 104
imp 5360 5373
* 620 576
s 5375
= 169 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 17
= 747 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
= 7 5376
imp 5390 89
all 5391
imp 5392 89
+ 5381 5
= 747 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 104
imp 5389 5402
all 5403
* 356 747
s 5405
= 169 5406
imp 5407 89
all 5408
imp 5409 89
* 1 5406
+ 5411 17
= 780 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5410 5417
imp 5418 89
= 7 5406
imp 5420 89
all 5421
imp 5422 89
+ 5411 5
= 780 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 104
imp 5419 5432
all 5433
all 5434
= 1256 519
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 517 5440
imp 5441 89
= 1256 674
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 673 5447
imp 5448 89
imp 5449 104
imp 5442 5450
all 5451
all 5452
all 5453
spec 687 252 1183
spec 5454 127 5455
spec 5435 17 5456
spec 5404 1 5457
spec 5374 5 5458
= 722 127
imp 5460 89
all 5461
imp 5462 89
imp 5345 5372
imp 1563 5464
imp 740 4804
all 5466
spec 5467 17 1183
spec 5465 1 5468
mp 5463 5469 1183
mp 5299 5470 1183
mp 3961 5459 5471
mp 4127 5472 1183
subst 5345 1 5 5473 1183
mp 5330 1183 5474
intro 5475
gen 5476
mp 5301 5318 5477
intro 5478
dne 5479
intro 5480
intro 5481
intro 5482
gen 5483
gen 5484
gen 5485
gen 5486
gen 5487
gen 5488
gen 5489
mp 814 5284 5490
intro 5491
imp 421 341
imp 302 5493
all 5494
+ 252 17
+ 5496 1
= 5497 5
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
imp 5504 89
imp 302 5505
imp 5506 89
imp 5507 89
all 5508
+ 569 112
+ 5510 1
= 5511 5
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 344 5516
imp 5517 89
imp 5518 89
imp 302 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
spec 354 113 1183
spec 5524 5 5525
imp 789 251
imp 925 5527
all 5528
all 5529
imp 5530 89
imp 1061 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 756 707
imp 740 5540
all 5541
all 5542
imp 5543 89
all 5544
imp 1573 341
imp 302 5546
all 5547
imp 789 707
imp 925 5549
all 5550
all 5551
imp 5552 89
all 5553
imp 5554 89
imp 1550 5555
imp 5548 5556
imp 302 5557
= 3529 5
imp 5559 89
all 5560
imp 5561 89
imp 4803 707
imp 568 5563
all 5564
all 5565
imp 5566 89
all 5567
imp 5568 89
imp 5562 5569
imp 344 5570
imp 302 5571
all 5572
= 1326 578
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 575 5578
imp 5579 89
imp 5580 707
imp 568 5581
all 5582
all 5583
imp 5584 89
all 5585
imp 5586 89
imp 3537 5587
imp 344 5588
imp 302 5589
all 5590
all 5591
spec 720 127 1183
spec 5592 112 5593
spec 5573 17 5594
spec 5558 1 5595
mp 302 5596 1183
mp 5495 5597 1183
= 1541 5496
imp 5599 89
all 5600
imp 5601 89
= 1546 5510
imp 5603 89
all 5604
imp 5605 89
imp 5515 1550
imp 5606 5607
= 3529 17
imp 5609 89
all 5610
imp 5611 89
imp 108 5562
imp 5612 5613
all 5614
+ 127 5
spec 125 127 1183
spec 5615 5616 5617
spec 5608 1 5618
= 5616 5616
spec 5600 5 1183
refl 5616
law 5622
mp 5620 5621 5623
intro 5624
mp 5602 5619 5625
mp 5501 5626 1183
mp 3474 5598 5627
imp 4803 251
imp 1133 5629
all 5630
all 5631
imp 5632 89
imp 1778 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
s 2854
= 619 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 127
= 5 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
= 127 4439
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 4437 5660
imp 5661 89
= 112 4439
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 4437 5667
imp 5668 89
imp 5662 5669
imp 925 5670
all 5671
all 5672
imp 5673 89
imp 5655 5674
imp 5675 89
imp 5676 89
all 5677
imp 1573 473
imp 302 5679
all 5680
imp 1554 554
imp 302 5682
all 5683
* 846 127
s 5685
= 169 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 17
= 5 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
= 252 578
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 575 5704
imp 5705 89
imp 5706 592
imp 1133 5707
all 5708
all 5709
imp 5710 89
imp 5699 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 337 5716
imp 5684 5717
imp 550 5718
imp 337 425
imp 302 5720
all 5721
= 5 4120
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 4119 5727
imp 5728 89
= 569 749
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 746 5734
imp 5735 89
= 112 749
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 746 5741
imp 5742 89
imp 5736 5743
imp 568 5744
all 5745
all 5746
imp 5747 89
imp 5729 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 421 5753
imp 5722 5754
imp 417 5755
all 5756
spec 608 1 1183
spec 607 5 5758
spec 5757 112 5759
spec 5719 17 5760
mp 298 5761 1183
mp 5681 5762 1183
= 5511 17
imp 5764 89
all 5765
imp 5766 89
= 113 5510
imp 5768 89
all 5769
imp 5770 89
+ 576 127
= 128 5772
imp 5773 89
all 5774
imp 5775 89
+ 5772 1
= 5777 5
imp 5778 89
all 5779
imp 5780 89
imp 5781 692
imp 5776 5782
= 1541 17
imp 5784 89
all 5785
imp 5786 89
imp 108 3474
imp 5787 5788
all 5789
spec 125 17 1183
spec 5790 5496 5791
spec 5783 5 5792
+ 17 252
= 5794 5496
spec 5769 252 1183
+ 1 112
= 113 5797
spec 15 17 1183
spec 5798 252 5799
mp 5795 5796 5800
intro 5801
mp 5771 5793 5802
mp 5767 5803 1183
mp 117 5763 5804
= 1645 1195
imp 5806 89
all 5807
imp 5808 89
+ 1200 569
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 4826 251
imp 1189 5818
all 5819
all 5820
imp 5821 89
imp 5817 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
spec 5828 1 1183
imp 789 5669
imp 925 5832
all 5833
all 5834
imp 5835 89
imp 5655 5836
imp 5837 89
spec 5636 17 1183
mp 5655 1183 1183
= 252 4726
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 4724 5845
imp 5846 89
= 127 4726
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 4724 5852
imp 5853 89
imp 5847 5854
imp 4006 5855
= 252 749
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 746 5861
imp 5862 89
imp 5736 5863
imp 1189 5864
all 5865
spec 5866 5 1183
spec 5856 1 5867
mp 925 5868 1183
* 356 780
s 5870
= 7 5871
imp 5872 89
all 5873
imp 5874 89
* 1 5871
+ 5876 5
= 1256 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5875 5882
imp 5883 89
imp 5884 5847
imp 4006 5885
imp 4826 5736
imp 1189 5887
all 5888
spec 5889 5 1183
spec 5886 1 5890
mp 925 5891 1183
mp 789 5892 1183
mp 5662 5869 5893
intro 5894
intro 5895
gen 5896
gen 5897
mp 5835 5840 5898
intro 5899
mp 5838 5839 5900
intro 5901
mp 5638 5831 5902
intro 5903
intro 5904
mp 5673 1183 1183
intro 5906
intro 5907
mp 5675 1183 5908
intro 5909
dne 5910
mp 5673 5905 5911
intro 5912
intro 5840
intro 5914
mp 5675 1183 5915
intro 5916
dne 5917
mp 5655 5913 5918
intro 5919
mp 5676 5920 1183
mp 5830 1183 5921
intro 5922
gen 5923
mp 5678 5805 5924
intro 5925
dne 5926
mp 5641 1183 5927
intro 5928
gen 5929
mp 5545 5628 5930
intro 5931
dne 5932
intro 5933
mp 5501 1183 1183
intro 5935
intro 5936
mp 5503 1183 5937
intro 5938
dne 5939
mp 5501 5934 5940
intro 5941
mp 5495 1183 1183
intro 5943
intro 5944
mp 5503 1183 5945
intro 5946
dne 5947
mp 5495 5942 5948
intro 5949
mp 5504 1183 1183
intro 5951
intro 5952
mp 5506 1183 5953
intro 5954
dne 5955
mp 5504 5950 5956
intro 5957
mp 302 1183 1183
intro 5959
intro 5960
mp 5506 1183 5961
intro 5962
dne 5963
mp 302 5958 5964
intro 5965
mp 5507 5966 1183
mp 5539 1183 5967
intro 5968
gen 5969
mp 5509 5526 5970
intro 5971
dne 5972
gen 5973
gen 5974
gen 5975
gen 5976
mp 773 5492 5977
intro 5978
= 169 127
imp 5980 89
all 5981
imp 5982 89
imp 756 5669
imp 5983 5984
all 5985
all 5986
imp 5987 89
all 5988
imp 5989 89
imp 337 5990
all 5991
= 25 17
imp 5993 89
all 5994
imp 5995 89
spec 5991 5 1183
spec 92 5 1183
mp 5996 5997 5998
intro 5999
= 169 618
imp 6001 89
all 6002
imp 6003 89
imp 6004 5984
all 6005
all 6006
imp 6007 89
all 6008
imp 6009 89
imp 480 6010
imp 5991 6011
all 6012
= 2 17
imp 6014 89
all 6015
imp 6016 89
imp 236 708
all 6018
all 6019
imp 6020 89
all 6021
imp 6022 89
imp 6017 6023
ind 5991
= 0 244
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 242 6030
imp 6031 89
imp 4446 6032
imp 236 6033
all 6034
all 6035
spec 6021 0 1183
= 722 0
imp 6038 89
all 6039
imp 6040 89
imp 97 1587
imp 6041 6042
spec 1759 0 1760
spec 6043 5 6044
mp 236 6045 1183
spec 97 5 1183
mp 6017 6046 6047
mp 1747 1748 6048
intro 6049
dne 6050
intro 6051
intro 6052
gen 6053
gen 6054
mp 6036 6037 6055
intro 6056
intro 6057
mp 6024 6025 6058
mp 337 1183 1183
imp 789 592
imp 1983 6061
all 6062
all 6063
imp 6064 89
all 6065
imp 6066 89
imp 4733 89
all 6068
imp 756 89
all 6070
imp 6071 89
= 780 244
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 242 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
all 6082
spec 393 252 1183
spec 6083 127 6084
spec 6072 5 6085
imp 4803 5743
imp 850 6087
all 6088
all 6089
imp 6090 89
all 6091
imp 6092 89
* 618 252
s 6094
= 169 6095
imp 6096 89
all 6097
imp 6098 89
* 1 6095
+ 6100 17
= 5 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
imp 5863 5743
imp 740 6109
all 6110
all 6111
imp 6112 89
imp 6108 6113
imp 6114 89
imp 6115 89
all 6116
= 289 252
imp 6118 89
all 6119
imp 6120 89
= 59 569
imp 6122 89
all 6123
imp 6124 89
imp 1573 6125
imp 302 6126
all 6127
* 620 569
s 6129
= 169 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 17
= 5 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
= 569 782
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 779 6148
imp 6149 89
= 112 782
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 779 6155
imp 6156 89
imp 6150 6157
imp 925 6158
all 6159
all 6160
imp 6161 89
imp 6143 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 1573 6167
imp 6128 6168
imp 6121 6169
= 289 569
imp 6171 89
all 6172
imp 6173 89
= 59 576
imp 6175 89
all 6176
imp 6177 89
imp 337 6178
imp 302 6179
all 6180
= 5 5323
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 5322 6186
imp 6187 89
= 576 4796
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 4794 6193
imp 6194 89
= 112 4796
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 4794 6200
imp 6201 89
imp 6195 6202
imp 568 6203
all 6204
all 6205
imp 6206 89
imp 6188 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 1554 6212
imp 6181 6213
imp 6174 6214
all 6215
= 747 578
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 575 6221
imp 6222 89
imp 6223 592
imp 568 6224
all 6225
all 6226
imp 6227 89
imp 564 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 337 6233
imp 557 6234
imp 550 6235
all 6236
all 6237
spec 608 5 1183
spec 6238 112 6239
spec 6216 17 6240
spec 6170 1 6241
mp 417 6242 1183
= 8 576
imp 6244 89
all 6245
imp 6246 89
imp 6247 6125
imp 302 6248
spec 6249 1 1183
mp 302 6250 1183
= 128 569
imp 6252 89
all 6253
imp 6254 89
= 25 252
imp 6256 89
all 6257
imp 6258 89
imp 3474 108
imp 6259 6260
spec 125 1 1183
spec 124 112 6262
spec 6261 252 6263
mp 421 6264 1183
mp 6255 6265 1183
mp 1554 6251 6266
intro 6267
intro 6268
gen 6269
mp 428 6243 6270
= 3529 127
imp 6272 89
all 6273
imp 6274 89
imp 3537 108
imp 4943 6276
spec 124 569 6262
spec 6277 112 6278
* 618 576
s 6280
= 7 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 5
= 747 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
= 8 747
imp 6295 89
all 6296
imp 6297 89
imp 6294 6298
= 8 780
imp 6300 89
all 6301
imp 6302 89
imp 789 6303
all 6304
= 8 1256
imp 6306 89
all 6307
imp 6308 89
imp 5311 6309
all 6310
all 6311
spec 613 569 1183
spec 6312 252 6313
spec 6305 17 6314
spec 6299 1 6315
mp 4733 6316 1183
mp 6247 6279 6317
mp 6275 6318 1183
mp 421 6271 6319
imp 4826 6157
imp 2142 6321
all 6322
all 6323
imp 6324 89
all 6325
imp 6326 89
spec 6325 1 1183
= 5 252
imp 6329 89
= 722 576
imp 6331 89
all 6332
imp 6333 89
= 569 5424
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 5423 6339
imp 6340 89
= 127 5424
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 5423 6346
imp 6347 89
imp 6341 6348
imp 6334 6349
= 252 4796
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 4794 6355
imp 6356 89
imp 6195 6357
imp 1133 6358
all 6359
spec 6360 5 1183
spec 6350 1 6361
mp 740 6362 1183
* 356 1256
s 6364
= 7 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 5
= 1326 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
imp 6378 6341
imp 6334 6379
imp 4850 6195
imp 1133 6381
all 6382
spec 6383 5 1183
spec 6380 1 6384
mp 740 6385 1183
mp 4803 6386 1183
mp 5863 6363 6387
intro 6388
= 25 569
imp 6390 89
all 6391
imp 6392 89
spec 4946 252 4947
spec 4953 252 4954
mp 850 6395 1183
mp 6393 6394 6396
mp 6330 6397 1183
mp 740 6389 6398
mp 5743 1183 6399
intro 6400
* 6 747
s 6402
= 169 6403
imp 6404 89
all 6405
imp 6406 89
* 1 6403
+ 6408 17
= 127 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6407 6414
imp 6415 89
subst 1913 5 252 1183 1915
* 846 780
s 6418
= 7 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 5
= 1256 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
* 1193 747
s 6433
= 7 6434
imp 6435 89
all 6436
imp 6437 89
* 1 6434
+ 6439 5
= 127 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6438 6445
imp 6446 89
= 619 6419
imp 6448 89
all 6449
imp 6450 89
+ 6424 127
= 1256 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6451 6457
imp 6458 89
* 1193 1256
s 6460
= 1104 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 252
= 1326 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
= 7 6461
imp 6475 89
all 6476
imp 6477 89
+ 6466 5
= 1326 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 3488
imp 6474 6487
* 1264 1326
s 6489
= 169 6490
imp 6491 89
all 6492
imp 6493 89
* 1 6490
+ 6495 17
= 1462 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6494 6501
imp 6502 89
= 7 6490
imp 6504 89
all 6505
imp 6506 89
+ 6495 5
= 1462 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6507 6513
imp 6514 89
imp 6515 104
imp 6503 6516
all 6517
* 356 1462
s 6519
= 169 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 17
= 1863 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
= 7 6520
imp 6534 89
all 6535
imp 6536 89
+ 6525 5
= 1863 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6537 6543
imp 6544 89
imp 6545 104
imp 6533 6546
all 6547
all 6548
= 2326 519
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 517 6554
imp 6555 89
= 2326 674
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 673 6561
imp 6562 89
imp 6563 104
imp 6556 6564
all 6565
all 6566
all 6567
spec 687 780 1183
spec 6568 747 6569
spec 6549 252 6570
spec 6518 112 6571
spec 6488 1 6572
mp 6459 6573 1183
mp 6432 6574 1183
subst 6447 112 1 6575 1183
intro 6576
* 6 1256
s 6578
= 169 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 17
= 1326 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
= 1 569
refl 252
law 6594
subst 6593 252 5 6417 6595
subst 6592 5 252 6596 1183
mp 6432 6577 6597
subst 6416 252 5 6417 6598
mp 5743 1183 6599
intro 6600
mp 6330 6401 6601
intro 6602
dne 6603
intro 6604
intro 6605
gen 6606
gen 6607
mp 6090 6328 6608
intro 6609
intro 6610
mp 6112 1183 1183
intro 6612
intro 6613
mp 6114 1183 6614
intro 6615
dne 6616
mp 6112 6611 6617
intro 6618
mp 6108 1183 1183
intro 6620
intro 6621
mp 6114 1183 6622
intro 6623
dne 6624
mp 6108 6619 6625
intro 6626
mp 6115 6627 1183
mp 6327 1183 6628
intro 6629
gen 6630
mp 6117 6320 6631
intro 6632
dne 6633
mp 6093 1183 6634
intro 6635
gen 6636
mp 6069 6086 6637
intro 6638
dne 6639
mp 6067 1183 6640
intro 6641
gen 6642
mp 5989 6060 6643
intro 6644
dne 6645
intro 6646
= 25 168
imp 6648 89
all 6649
imp 6650 89
imp 186 108
imp 6651 6652
spec 124 193 6262
spec 6653 17 6654
spec 102 1 1183
mp 102 6655 6656
mp 480 6657 1183
mp 337 6647 6658
intro 6659
intro 6660
gen 6661
mp 6013 6059 6662
mp 5992 6000 6663
intro 6664
intro 6665
intro 6666
gen 6667
gen 6668
gen 6669
gen 6670
mp 721 5979 6671
intro 6672
+ 527 5
= 6674 252
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 673 6679
imp 6680 89
+ 527 17
= 6682 252
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 517 6687
imp 6688 89
= 722 6095
imp 6690 89
all 6691
imp 6692 89
* 6095 1
+ 6694 112
= 6695 569
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
= 7 6095
imp 6703 89
all 6704
imp 6705 89
+ 6694 5
= 6707 569
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 1319
imp 6702 6715
* 6130 1
+ 6717 17
= 6718 576
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6134 6723
imp 6724 89
= 7 6130
imp 6726 89
all 6727
imp 6728 89
+ 6717 5
= 6730 576
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6737 104
imp 6725 6738
all 6739
= 644 747
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 643 6745
imp 6746 89
= 362 747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 360 6752
imp 6753 89
imp 6754 104
imp 6747 6755
all 6756
all 6757
spec 663 127 1183
spec 6758 237 6759
spec 6740 5 6760
spec 6716 1 6761
+ 6100 5
= 569 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6706 6768
imp 6769 89
imp 6770 6714
* 571 1
+ 6772 5
= 6773 576
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 575 6778
imp 6779 89
imp 585 6780
all 6781
= 747 244
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 242 6787
imp 6788 89
= 376 747
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 242 6794
imp 6795 89
imp 6789 6796
all 6797
all 6798
spec 668 127 1183
spec 6799 112 6800
spec 6782 17 6801
spec 6771 5 6802
mp 526 6803 1183
mp 6689 6762 6804
spec 6771 1 6802
mp 681 6806 1183
mp 6681 6805 6807
intro 6808
intro 6809
gen 6810
gen 6811
gen 6812
gen 6813
gen 6814
mp 688 6673 6815
intro 6816
mp 242 1183 1183
intro 6818
intro 6819
mp 250 1183 6820
intro 6821
dne 6822
mp 242 1183 6823
mp 248 1183 1183
intro 6825
intro 6826
mp 250 1183 6827
intro 6828
dne 6829
spec 6684 1 1183
* 485 5
+ 6832 17
= 6833 1
subst 2202 127 244 1183 2204
= 6833 42
= 527 518
spec 66 238 1183
spec 6837 1 6838
refl 376
law 6840
subst 6836 375 243 6839 6841
subst 6834 244 127 6835 6842
mp 377 6831 6843
intro 6844
mp 6686 1183 6845
intro 6846
gen 6847
mp 247 6830 6848
intro 6849
dne 6850
mp 380 6824 6851
intro 6852
intro 6853
gen 6854
gen 6855
gen 6856
gen 6857
mp 669 6817 6858
intro 6859
imp 630 89
all 6861
+ 625 17
= 626 6863
= 3109 5797
imp 6865 1120
+ 1 252
= 6867 13
= 252 5
imp 6868 6869
all 6870
spec 46 112 1183
spec 6871 17 6872
spec 6866 625 6873
+ 3821 127
= 6875 1
= 569 1
* 620 1
+ 6878 112
+ 3821 112
= 6879 6880
imp 337 1319
imp 121 6882
spec 214 5 1183
spec 6883 1 6884
= 722 620
imp 6886 89
all 6887
imp 6888 89
= 619 846
imp 6890 89
all 6891
imp 6892 89
+ 945 112
= 6894 569
+ 6878 127
= 6896 569
imp 6897 204
imp 6895 6898
imp 6893 6899
= 1104 1193
imp 6901 89
all 6902
imp 6903 89
+ 1137 127
= 6905 576
* 846 1
+ 6907 252
= 6908 576
imp 6909 204
imp 6906 6910
imp 6904 6911
all 6912
= 1645 1264
imp 6914 89
all 6915
imp 6916 89
+ 1194 252
= 6918 747
* 1193 1
+ 6920 17
= 6921 747
imp 6922 204
imp 6919 6923
imp 6917 6924
all 6925
all 6926
= 619 1350
imp 6928 89
all 6929
imp 6930 89
+ 1265 112
= 6932 780
* 1264 1
+ 6934 17
= 6935 780
imp 6936 204
imp 6933 6937
imp 6931 6938
all 6939
all 6940
all 6941
= 626 1256
= 629 1256
imp 6944 204
imp 6943 6945
imp 624 6946
all 6947
all 6948
all 6949
all 6950
spec 638 252 1183
spec 6951 127 6952
spec 6942 17 6953
spec 6927 112 6954
spec 6913 1 6955
spec 6900 5 6956
mp 6889 6957 1183
mp 630 6958 1183
mp 627 6959 1183
mp 108 6885 6960
= 1104 846
imp 6962 89
all 6963
imp 6964 89
= 6875 569
= 6879 569
imp 6967 337
imp 6966 6968
imp 6965 6969
= 1645 1193
imp 6971 89
all 6972
imp 6973 89
+ 1137 252
= 6975 576
+ 6907 127
= 6977 576
imp 6978 204
imp 6976 6979
imp 6974 6980
all 6981
= 1683 1264
imp 6983 89
all 6984
imp 6985 89
+ 1194 569
= 6987 747
imp 6988 6923
imp 6986 6989
all 6990
all 6991
spec 6942 112 6953
spec 6992 17 6993
spec 6982 5 6994
spec 6970 1 6995
mp 624 6996 1183
mp 627 6997 1183
mp 630 6998 1183
mp 204 6961 6999
subst 1913 5 1 7000 1915
subst 1910 1 5 7001 2747
refl 6863
law 7003
subst 6881 5 1 7002 7004
= 1 6894
refl 629
law 7007
subst 7006 629 252 1183 7008
subst 6877 629 6863 7005 7009
subst 6876 252 6863 7010 1183
mp 6864 6874 7011
mp 1224 1183 7012
intro 7013
gen 7014
mp 6862 1183 7015
intro 7016
dne 7017
mp 37 1183 7018
intro 7019
gen 7020
mp 647 1183 7021
intro 7022
dne 7023
intro 7024
mp 655 1183 1183
intro 7026
intro 7027
mp 657 1183 7028
intro 7029
dne 7030
mp 655 7025 7031
intro 7032
mp 360 1183 1183
intro 7034
intro 7035
mp 657 1183 7036
intro 7037
dne 7038
mp 360 7033 7039
intro 7040
mp 658 7041 1183
intro 7042
mp 648 1183 1183
intro 7044
intro 7045
mp 650 1183 7046
intro 7047
dne 7048
mp 648 7043 7049
intro 7050
mp 643 1183 1183
intro 7052
intro 7053
mp 650 1183 7054
intro 7055
dne 7056
mp 643 7051 7057
intro 7058
mp 651 7059 1183
intro 7060
intro 7061
gen 7062
gen 7063
gen 7064
gen 7065
mp 664 6860 7066
intro 7067
s 6875
+ 7069 1
= 7070 6875
imp 7071 89
all 7072
imp 7073 89
spec 181 626 1183
+ 6894 1
= 7076 6875
imp 7077 89
all 7078
imp 7079 89
= 7070 6894
imp 7081 89
all 7082
imp 7083 89
+ 4165 252
s 7085
+ 7086 1
+ 3157 127
= 7087 7088
imp 7089 89
all 7090
imp 7091 89
+ 7088 1
= 7093 5
imp 7094 89
all 7095
imp 7096 89
= 7087 5
imp 7098 89
all 7099
imp 7100 89
imp 7097 7101
imp 7092 7102
* 1193 127
+ 7104 569
s 7105
+ 7106 1
= 7107 17
imp 7108 89
all 7109
imp 7110 89
= 7107 5
imp 7112 89
all 7113
imp 7114 89
imp 108 7115
imp 7111 7116
all 7117
s 626
spec 125 7119 1183
spec 7118 629 7120
spec 7103 626 7121
+ 3821 620
+ 7123 1
= 7124 6894
imp 7125 89
all 7126
imp 7127 89
= 7070 7123
imp 7129 89
all 7130
imp 7131 89
+ 4165 846
= 7087 7133
imp 7134 89
all 7135
imp 7136 89
+ 7133 1
= 7138 5
imp 7139 89
all 7140
imp 7141 89
imp 7142 7101
imp 7137 7143
+ 625 618
spec 7118 7145 7120
spec 7144 629 7146
+ 3821 618
+ 7148 1
= 7149 7123
imp 7150 89
all 7151
imp 7152 89
= 7070 7148
imp 7154 89
all 7155
imp 7156 89
+ 4165 620
= 7087 7158
imp 7159 89
all 7160
imp 7161 89
+ 7158 1
= 7163 5
imp 7164 89
all 7165
imp 7166 89
imp 7167 7101
imp 7162 7168
+ 625 356
spec 7118 7170 7120
spec 7169 7145 7171
= 7119 7170
= 7069 1
imp 7174 7101
spec 110 7119 1183
spec 7175 7170 7176
= 1 7148
addS 625 112
law 7179
refl 7170
law 7181
subst 7178 7170 7119 7180 7182
mp 7173 7177 7183
mp 7157 7172 7184
+ 3821 1
= 7186 3821
imp 7187 89
all 7188
imp 7189 89
+ 4165 1
= 7191 4165
imp 7192 89
all 7193
imp 7194 89
+ 4165 5
= 7163 7196
imp 7197 89
all 7198
imp 7199 89
imp 1568 7200
imp 7195 7201
+ 7104 1
= 7203 7104
imp 7204 89
all 7205
imp 7206 89
+ 7104 17
+ 7208 1
+ 7104 5
= 7209 7210
imp 7211 89
all 7212
imp 7213 89
imp 108 7214
imp 7207 7215
all 7216
+ 5125 1
= 7218 112
imp 7219 89
all 7220
imp 7221 89
+ 5125 17
+ 7223 1
= 7224 135
imp 7225 89
all 7226
imp 7227 89
imp 108 7228
imp 7222 7229
all 7230
all 7231
spec 144 625 1183
spec 7232 625 7233
spec 7217 356 7234
spec 7202 618 7235
spec 92 625 1183
mp 7190 7236 7237
mp 624 7238 1183
mp 7153 7185 7239
mp 7132 7147 7240
+ 945 1
= 7242 6894
imp 7243 89
all 7244
imp 7245 89
= 7124 945
imp 7247 89
all 7248
imp 7249 89
= 7138 3157
imp 7251 89
all 7252
imp 7253 89
= 3158 5
imp 7255 89
all 7256
imp 7257 89
imp 7258 7142
imp 7254 7259
+ 7104 1193
+ 7261 1
= 7262 17
imp 7263 89
all 7264
imp 7265 89
= 7262 5
imp 7267 89
all 7268
imp 7269 89
imp 108 7270
imp 7266 7271
all 7272
spec 125 7145 1183
spec 7273 628 7274
spec 7260 629 7275
* 620 168
+ 7277 1
= 7278 945
imp 7279 89
all 7280
imp 7281 89
= 7124 7277
imp 7283 89
all 7284
imp 7285 89
* 846 356
= 7138 7287
imp 7288 89
all 7289
imp 7290 89
+ 7287 1
= 7292 5
imp 7293 89
all 7294
imp 7295 89
imp 7296 7142
imp 7291 7297
* 618 6
spec 7273 7299 7274
spec 7298 628 7300
= 7145 7299
= 7123 1
imp 7303 7142
spec 110 7145 1183
spec 7304 7299 7305
= 1 7277
mulS 618 5
law 7308
refl 7299
law 7310
subst 7307 7299 7145 7309 7311
mp 7302 7306 7312
mp 7286 7301 7313
= 7292 1137
imp 7315 89
all 7316
imp 7317 89
imp 1587 7318
imp 4164 7319
= 1683 1193
imp 7321 89
all 7322
imp 7323 89
= 3172 1194
imp 7325 89
all 7326
imp 7327 89
imp 108 7328
imp 7324 7329
all 7330
= 1705 112
imp 7332 89
all 7333
imp 7334 89
* 1264 17
+ 7336 1
= 7337 148
imp 7338 89
all 7339
imp 7340 89
imp 108 7341
imp 7335 7342
all 7343
all 7344
spec 157 618 1183
spec 7345 618 7346
spec 7331 6 7347
spec 7320 1 7348
mp 4160 7349 4198
mp 186 7350 1183
mp 7282 7314 7351
mp 7250 7276 7352
= 629 629
spec 7244 17 1183
mp 7354 7355 7008
intro 7356
mp 7246 7353 7357
mp 7128 7241 7358
mp 7084 7122 7359
= 629 626
= 6894 1
imp 7362 7097
spec 110 629 1183
spec 7363 626 7364
= 1 6875
refl 626
law 7367
subst 7366 626 252 1183 7368
subst 7362 252 626 7369 1183
mp 7361 7365 7370
mp 7080 7360 7371
mp 7074 7075 7372
intro 7373
mp 186 7374 4264
intro 7375
dne 7376
intro 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
gen 7384
gen 7385
mp 639 7068 7386
intro 7387
imp 1910 89
spec 210 1 1183
spec 209 5 7390
imp 345 337
spec 206 5 1183
spec 7392 1 7393
mp 200 7394 1183
mp 204 7391 7395
subst 1910 1 5 1183 2747
mp 104 1728 7397
mp 108 1183 7398
intro 7399
mp 7389 7396 7400
intro 7401
gen 7402
gen 7403
mp 617 7388 7404
intro 7405
+ 5 243
= 7407 127
spec 6257 243 1183
* 5 485
+ 17 7410
= 7411 1
= 25 42
spec 15 5 1183
spec 7413 243 7414
subst 7412 244 127 6835 7415
mp 7408 7409 7416
intro 7417
mp 6259 1183 7418
intro 7419
gen 7420
mp 247 6830 7421
intro 7422
dne 7423
intro 7424
gen 7425
gen 7426
gen 7427
gen 7428
mp 614 7406 7429
intro 7430
= 7 127
imp 7432 89
all 7433
imp 7434 89
* 6 252
s 7436
* 7437 1
* 6095 17
s 7439
= 7438 7440
imp 7441 89
all 7442
imp 7443 89
imp 7435 7444
all 7445
imp 7446 89
all 7447
imp 204 425
imp 302 7449
all 7450
* 6 569
s 7452
* 7453 1
* 4720 17
s 7455
= 7454 7456
imp 7457 89
all 7458
imp 7459 89
imp 480 7460
all 7461
imp 7462 89
all 7463
imp 7464 89
imp 7451 7465
imp 417 7466
spec 499 17 1183
spec 7467 5 7468
mp 550 7469 1183
mp 557 7470 1183
+ 6100 112
= 5 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 6693 7477
imp 7478 89
imp 756 5743
imp 740 7480
all 7481
all 7482
imp 7483 89
imp 7479 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
s 6832
* 484 252
+ 7491 17
* 7490 7492
+ 252 7493
= 7494 519
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 517 7499
imp 7500 89
* 6130 112
s 7502
* 6129 576
+ 7504 127
* 7503 7505
+ 576 7506
= 7507 578
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 575 7512
imp 7513 89
imp 585 7514
imp 568 7515
all 7516
all 7517
imp 7518 89
imp 7501 7519
imp 7520 89
s 375
* 237 127
+ 7523 5
* 7522 7524
+ 127 7525
spec 7487 7526 1183
= 25 484
imp 7528 89
all 7529
imp 7530 89
imp 121 4952
spec 175 5 1183
spec 7532 237 7533
= 128 484
imp 7535 89
all 7536
imp 7537 89
= 25 127
imp 7539 89
all 7540
imp 7541 89
= 113 252
imp 7543 89
all 7544
imp 7545 89
imp 3474 121
imp 7546 7547
= 128 17
imp 7549 89
all 7550
imp 7551 89
imp 108 692
imp 7552 7553
all 7554
spec 125 5 1183
spec 7555 112 7556
spec 7548 237 7557
mp 7542 7558 1183
+ 4619 1
= 7560 484
imp 7561 89
all 7562
imp 7563 89
= 128 4619
imp 7565 89
all 7566
imp 7567 89
* 51 252
= 1541 7569
imp 7570 89
all 7571
imp 7572 89
+ 7569 1
= 7574 5
imp 7575 89
all 7576
imp 7577 89
imp 7578 3474
imp 7573 7579
spec 3483 3700 3484
spec 7580 237 7581
= 112 3700
spec 3489 3700 3490
= 1 4619
spec 56 112 1183
refl 3700
law 7587
subst 7585 3700 112 7586 7588
mp 7583 7584 7589
mp 7568 7582 7590
= 128 127
imp 7592 89
all 7593
imp 7594 89
= 289 356
imp 7596 89
all 7597
imp 7598 89
= 289 618
imp 7600 89
all 7601
imp 7602 89
= 7574 625
imp 7604 89
all 7605
imp 7606 89
imp 3474 7607
imp 7603 7608
= 289 620
imp 7610 89
all 7611
imp 7612 89
+ 3077 1
= 7614 945
imp 7615 89
all 7616
imp 7617 89
imp 108 7618
imp 7613 7619
all 7620
= 7614 148
imp 7622 89
all 7623
imp 7624 89
imp 108 7625
imp 550 7626
all 7627
all 7628
spec 157 51 1183
spec 7629 168 7630
spec 7621 112 7631
spec 7609 112 7632
spec 293 17 1183
mp 7599 7633 7634
spec 92 112 1183
mp 7595 7635 7636
mp 7564 7591 7637
mp 7538 7559 7638
mp 7531 7534 7639
mp 517 1183 7640
* 1 7524
+ 7642 127
* 7643 238
+ 7644 5
= 7526 7645
spec 7496 7643 1183
s 527
* 7648 7492
+ 252 7649
* 1 7492
+ 7651 252
* 7652 485
+ 7653 17
= 7650 7654
s 6694
* 6094 569
+ 7657 5
* 7656 7658
+ 569 7659
* 1 7658
+ 7661 569
* 7662 6095
+ 7663 5
= 7660 7664
all 7665
s 6717
* 6129 17
+ 7668 5
* 7667 7669
+ 17 7670
* 1 7669
+ 7672 17
* 7673 6130
+ 7674 5
= 7671 7675
all 7676
all 7677
spec 512 237 1183
spec 7678 127 7679
spec 7666 5 7680
spec 7655 1 7681
mp 7646 7647 7682
intro 7683
mp 7498 7641 7684
intro 7685
mp 7501 1183 7686
= 6772 7506
imp 7688 89
all 7689
imp 7690 89
* 5286 1
= 7692 5
imp 7693 89
all 7694
imp 7695 89
+ 747 5
= 7697 5323
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 5322 7702
imp 7703 89
imp 7696 7704
imp 5330 7705
+ 7657 112
* 7440 7707
= 169 5332
imp 7709 89
all 7710
imp 7711 89
+ 5337 17
= 780 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7712 7718
imp 7719 89
* 5332 1
= 7721 5
imp 7722 89
all 7723
imp 7724 89
+ 780 5
= 7726 7713
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7712 7731
imp 7732 89
imp 7725 7733
imp 7720 7734
all 7735
= 169 5871
imp 7737 89
all 7738
imp 7739 89
+ 5876 17
= 1256 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7740 7746
imp 7747 89
* 5871 1
= 7749 5
imp 7750 89
all 7751
imp 7752 89
+ 1256 5
= 7754 7741
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7740 7759
imp 7760 89
imp 7753 7761
imp 7748 7762
all 7763
all 7764
= 1326 519
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 517 7770
imp 7771 89
+ 1326 5
= 7773 519
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 517 7778
imp 7779 89
imp 531 7780
imp 7772 7781
all 7782
all 7783
all 7784
spec 545 569 1183
spec 7785 252 7786
spec 7765 5 7787
spec 7736 1 7788
spec 7706 7708 7789
mp 585 7790 1183
= 6772 7503
imp 7792 89
all 7793
imp 7794 89
* 846 576
s 7796
* 7797 127
s 7798
= 7692 7799
imp 7800 89
all 7801
imp 7802 89
* 7799 5
= 7692 7804
imp 7805 89
all 7806
imp 7807 89
imp 7803 7808
= 7721 17
imp 7810 89
all 7811
imp 7812 89
= 7721 69
imp 7814 89
all 7815
imp 7816 89
imp 7813 7817
all 7818
spec 322 7437 1183
spec 7819 7440 7820
spec 7809 7707 7821
= 7 569
imp 7823 89
all 7824
imp 7825 89
* 6 576
s 7827
* 7828 1
= 7829 7799
imp 7830 89
all 7831
imp 7832 89
imp 7826 7833
spec 7834 5 1183
mp 568 7835 1183
mp 7795 7822 7836
mp 7691 7791 7837
intro 7838
intro 7839
gen 7840
gen 7841
mp 7518 7687 7842
intro 7843
mp 7521 7527 7844
intro 7845
mp 7489 1183 7846
intro 7847
gen 7848
mp 7448 7471 7849
intro 7850
dne 7851
intro 7852
intro 7853
intro 7854
gen 7855
gen 7856
gen 7857
gen 7858
mp 609 7431 7859
intro 7860
mp 517 1183 1183
intro 7862
intro 7863
mp 525 1183 7864
intro 7865
dne 7866
mp 517 1183 7867
mp 523 1183 1183
intro 7869
intro 7870
mp 525 1183 7871
intro 7872
dne 7873
+ 569 17
= 7875 7472
imp 7876 89
all 7877
imp 7878 89
= 6694 17
imp 7880 89
all 7881
+ 576 112
+ 6135 127
= 7883 7884
imp 7885 89
all 7886
imp 7887 89
* 8 6095
+ 7889 112
= 7875 7890
spec 7886 8 1183
* 18 6130
+ 7893 127
= 5797 7894
* 5 6095
+ 7896 112
= 1 576
refl 569
law 7899
subst 7898 569 7897 1183 7900
* 17 6130
+ 7902 127
+ 7903 1
= 7904 7894
* 6130 5
= 1 7906
refl 6694
law 7908
subst 7907 6694 17 1183 7909
subst 3605 17 6694 7910 3607
+ 7903 7906
= 7912 1
* 127 252
* 1 7914
* 5 7914
+ 253 112
+ 7916 7917
+ 5 7918
+ 2791 7919
+ 7915 7920
+ 1 7921
= 1 7894
= 7894 1
+ 7916 253
+ 5 7925
+ 2791 7926
+ 7915 7927
+ 1 7928
+ 7929 112
* 252 569
* 5 7931
* 17 7931
* 17 569
+ 7933 7934
+ 17 7935
+ 984 7936
+ 7932 7937
+ 5 7938
+ 7939 127
= 7940 1
+ 7928 112
+ 1 7942
+ 7938 127
+ 5 7944
= 7945 8
= 7944 1
+ 7927 112
+ 7915 7948
+ 7937 127
+ 7932 7950
+ 7932 1
= 7951 7952
= 7950 1
+ 7926 112
+ 2791 7955
+ 7936 127
+ 984 7957
= 7958 3494
= 7957 1
+ 7925 112
+ 5 7961
+ 7935 127
+ 17 7963
= 7964 25
+ 7935 1
+ 7934 1
+ 7933 7967
= 7966 7968
* 569 576
* 112 7970
+ 7971 5
+ 7972 1
+ 7971 8
= 7973 7974
all 7975
spec 23 7916 1183
spec 7976 253 7977
spec 7969 112 7978
refl 7962
law 7980
subst 7965 7961 7918 7979 7981
+ 7936 1
+ 17 7966
= 7983 7984
+ 112 8
= 159 7986
all 7987
spec 23 5 1183
spec 7988 7925 7989
spec 7985 112 7990
subst 7960 7962 7919 7982 7991
refl 7956
law 7993
subst 7959 7955 7919 7992 7994
+ 7937 1
+ 984 7983
= 7996 7997
+ 3451 5
+ 7999 1
+ 3451 8
= 8000 8001
all 8002
spec 23 2791 1183
spec 8003 7926 8004
spec 7998 112 8005
subst 7954 7956 7920 7995 8006
refl 7949
law 8008
subst 7953 7948 7920 8007 8009
+ 7938 1
+ 7932 7996
= 8011 8012
* 17 7970
+ 8014 5
+ 8015 1
+ 8014 8
= 8016 8017
all 8018
spec 23 7915 1183
spec 8019 7927 8020
spec 8013 112 8021
subst 7947 7949 7921 8010 8022
refl 7943
law 8024
subst 7946 7942 7921 8023 8025
+ 7939 1
+ 5 8011
= 8027 8028
spec 23 1 1183
spec 22 7928 8030
spec 8029 112 8031
subst 7941 7943 7922 8026 8032
= 7894 3109
= 7893 1
+ 7914 252
+ 51 8036
* 13 8037
+ 5 17
+ 7931 569
+ 51 8040
* 8039 8041
= 8042 1
+ 7915 2791
+ 1 8044
+ 8045 7926
+ 7932 984
+ 5 8047
+ 8048 7936
= 8049 1
+ 8044 7926
+ 1 8051
+ 8047 7936
+ 5 8053
= 8054 8
+ 8047 1
+ 7932 3494
= 8056 8057
spec 8019 2791 8020
spec 8058 7926 8059
refl 8052
law 8061
subst 8055 8051 7928 8060 8062
+ 8048 1
+ 5 8056
= 8064 8065
spec 22 8044 8030
spec 8066 7926 8067
subst 8050 8052 7929 8063 8068
* 1 8037
* 5 8037
+ 8070 8071
* 5 8041
* 17 8041
+ 8073 8074
= 8075 1
+ 8045 8071
+ 8048 8074
= 8078 8064
= 8074 1
* 5 51
* 5 8036
+ 8081 8082
* 17 51
* 17 8040
+ 8084 8085
= 8086 1
+ 5 8082
+ 17 8085
= 8089 25
+ 7931 1
* 17 8091
+ 7933 70
= 8092 8093
* 112 8
+ 148 311
= 8095 8096
all 8097
spec 74 5 1183
spec 8098 7914 8099
spec 8094 252 8100
refl 8088
law 8102
subst 8090 8082 7925 8101 8103
+ 1 8085
= 8086 8105
spec 53 5 1183
refl 8083
law 8108
subst 8106 8081 5 8107 8109
subst 8087 8088 7926 8104 8110
* 17 289
+ 8084 70
= 8112 8113
spec 8098 51 8099
spec 8114 8036 8115
subst 8080 8083 7926 8111 8116
refl 8077
law 8118
subst 8079 8071 7926 8117 8119
+ 1 8074
= 8075 8121
= 8073 1
* 1 8036
+ 52 8124
* 5 8040
+ 8081 8126
= 8127 1
+ 1 8124
+ 5 8126
= 8130 8
* 5 8091
+ 7932 59
= 8132 8133
spec 74 1 1183
spec 73 7914 8135
spec 8134 252 8136
refl 8129
law 8138
subst 8131 8124 8044 8137 8139
+ 1 8126
= 8127 8141
spec 53 1 1183
refl 8125
law 8144
subst 8142 52 1 8143 8145
subst 8128 8129 8045 8140 8146
* 5 289
+ 8081 59
= 8148 8149
spec 73 51 8135
spec 8150 8036 8151
subst 8123 8125 8045 8147 8152
refl 8072
law 8154
subst 8122 8070 8045 8153 8155
subst 8076 8077 8046 8120 8156
* 8039 1
+ 59 70
= 8158 8159
spec 80 1 1183
spec 79 5 8161
spec 8160 8037 8162
subst 8043 8072 8046 8157 8163
subst 8043 8046 7929 8069 8164
* 13 6095
* 8039 6130
= 8167 8158
= 6130 1
+ 8036 51
+ 8040 51
= 8171 1
+ 51 252
+ 7914 8173
+ 7931 289
+ 51 8091
= 8175 8176
+ 7970 8
+ 7970 1
+ 5 8179
= 8178 8180
all 8181
spec 34 7914 1183
spec 8182 51 8183
spec 8177 252 8184
+ 252 51
+ 7914 8186
+ 569 51
+ 7931 8188
= 8189 8091
+ 1 569
= 1546 8191
spec 15 252 1183
spec 8192 51 8193
refl 8187
law 8195
subst 8190 8186 8173 8194 8196
+ 8040 1
+ 7931 1546
= 8198 8199
+ 7970 5
+ 8201 1
= 8202 8178
all 8203
spec 23 7914 1183
spec 8204 252 8205
spec 8200 51 8206
subst 8172 8187 8174 8197 8207
subst 8172 8174 8037 8185 8208
s 8036
= 1 8171
+ 8036 0
s 8212
+ 8040 0
s 8214
= 8215 193
add0 8036
law 8217
refl 8213
law 8219
subst 8216 8212 8036 8218 8220
addS 8036 0
law 8222
subst 8172 8213 8210 8221 8223
refl 8170
law 8225
subst 8211 8170 8210 8224 8226
= 6130 193
= 6129 1
* 3073 252
* 8173 569
= 8231 1
+ 252 7914
spec 8192 7914 8193
+ 7569 7914
* 51 569
+ 8236 7931
+ 1 7931
= 8237 8238
spec 56 252 1183
refl 8235
law 8241
subst 8239 7569 252 8240 8242
* 8173 1
* 252 1
+ 55 8245
= 8244 8246
spec 3100 127 3101
spec 8247 252 8248
subst 8232 8235 8233 8243 8249
subst 8232 8233 8036 8234 8250
= 6129 1973
= 620 1
= 1541 6867
spec 15 127 1183
spec 8254 51 8255
= 1 8186
= 8186 1
+ 252 0
s 8259
= 8260 193
add0 127
law 8262
refl 3119
law 8264
subst 8261 3118 127 8263 8265
addS 127 0
law 8267
subst 8258 3119 618 8266 8268
refl 3113
law 8270
subst 8257 3113 618 8269 8271
subst 8253 3113 3073 8256 8272
refl 6094
law 8274
subst 8252 618 3073 8273 8275
subst 8229 8230 8036 8251 8276
refl 6095
law 8278
subst 8228 6094 8036 8277 8279
subst 8169 8210 8170 8227 8280
subst 8169 8170 8037 8209 8281
refl 8166
law 8283
subst 8168 6095 8037 8282 8284
= 7893 6135
spec 7413 1 7414
refl 7889
law 8288
subst 8286 8 13 8287 8289
subst 8035 8166 8038 8285 8290
subst 8035 8038 7929 8165 8291
refl 7890
law 8293
subst 8034 7889 7929 8292 8294
subst 7924 7930 7922 8033 8295
subst 7923 7890 7922 8296 8294
+ 7919 8045
+ 7934 127
+ 7933 8299
+ 17 8300
+ 8301 8048
= 8302 1
+ 2791 7918
+ 7915 8304
+ 1 8305
+ 5 8306
+ 984 8300
+ 7932 8308
+ 5 8309
+ 17 8310
= 8311 1
+ 5 8305
+ 1 8313
+ 17 8309
+ 5 8315
= 8316 8
= 8315 1
+ 5 8304
+ 7915 8319
+ 17 8308
+ 7932 8321
= 8322 7952
+ 17 3494
+ 984 25
= 8324 8325
+ 5 113
= 7986 8327
all 8328
spec 34 5 1183
spec 8329 2791 8330
spec 8326 7918 8331
refl 8320
law 8333
subst 8323 8319 7920 8332 8334
+ 17 7952
+ 7932 25
= 8336 8337
spec 8329 7915 8330
spec 8338 8304 8339
subst 8318 8320 7921 8335 8340
refl 8314
law 8342
subst 8317 8313 7921 8341 8343
spec 8329 1 8330
spec 32 8305 8345
subst 8312 8314 7922 8344 8346
+ 7918 8045
+ 5 8348
+ 8300 8048
+ 17 8350
= 8351 25
= 8350 1
+ 2791 7917
+ 7915 8354
+ 1 8355
+ 7916 8356
+ 984 8299
+ 7932 8358
+ 5 8359
+ 7933 8360
= 8361 1
+ 7916 8355
+ 1 8363
+ 7933 8359
+ 5 8365
= 8366 8
= 8365 1
+ 7916 8354
+ 7915 8369
+ 7933 8358
+ 7932 8371
= 8372 7952
+ 7933 3494
+ 7933 1
+ 984 8375
= 8374 8376
+ 7971 1
+ 5 8378
= 7974 8379
all 8380
spec 34 7916 1183
spec 8381 2791 8382
spec 8377 7917 8383
refl 8370
law 8385
subst 8373 8369 8304 8384 8386
+ 7933 7952
+ 7932 8375
= 8388 8389
spec 8381 7915 8382
spec 8390 8354 8391
subst 8368 8370 8305 8387 8392
refl 8364
law 8394
subst 8367 8363 8305 8393 8395
+ 7933 8
+ 5 8375
= 8397 8398
spec 8381 1 8382
spec 8399 8355 8400
subst 8362 8364 8306 8396 8401
+ 7917 8045
+ 7916 8403
+ 8299 8048
+ 7933 8405
= 8406 8375
= 8405 1
+ 2791 112
+ 7915 8409
+ 1 8410
+ 253 8411
+ 984 127
+ 7932 8413
+ 5 8414
+ 7934 8415
= 8416 1
+ 253 8410
+ 1 8418
+ 7934 8414
+ 5 8420
= 8421 8
= 8420 1
+ 253 8409
+ 7915 8424
+ 7934 8413
+ 7932 8426
= 8427 7952
+ 7934 3494
+ 984 7967
= 8429 8430
+ 4333 8
+ 4333 1
+ 5 8433
= 8432 8434
all 8435
spec 34 253 1183
spec 8436 2791 8437
spec 8431 112 8438
refl 8425
law 8440
subst 8428 8424 8354 8439 8441
+ 7934 7952
+ 7932 7967
= 8443 8444
spec 8436 7915 8437
spec 8445 8409 8446
subst 8423 8425 8355 8442 8447
refl 8419
law 8449
subst 8422 8418 8355 8448 8450
+ 7934 8
+ 5 7967
= 8452 8453
spec 8436 1 8437
spec 8454 8410 8455
subst 8417 8419 8356 8451 8456
+ 112 8045
+ 253 8458
+ 127 8048
+ 7934 8460
= 8461 7967
= 8460 1
+ 112 8044
+ 1 8464
+ 127 8047
+ 5 8466
= 8467 8
= 8466 1
+ 112 2791
+ 7915 8470
+ 127 984
+ 7932 8472
= 8473 7952
spec 3110 2791 3111
refl 8471
law 8476
subst 8474 8470 8409 8475 8477
+ 127 7952
+ 7932 128
= 8479 8480
+ 252 8
+ 5 1541
= 8482 8483
all 8484
spec 34 112 1183
spec 8485 7915 8486
spec 8481 2791 8487
subst 8469 8471 8410 8478 8488
refl 8465
law 8490
subst 8468 8464 8410 8489 8491
+ 127 8
+ 5 128
= 8493 8494
spec 8485 1 8486
spec 8495 8044 8496
subst 8463 8465 8411 8492 8497
refl 8459
law 8499
subst 8462 8458 8411 8498 8500
+ 8299 1
+ 7934 128
= 8502 8503
+ 4333 5
+ 8505 1
= 8506 8432
all 8507
spec 23 253 1183
spec 8508 112 8509
spec 8504 8045 8510
subst 8408 8459 8412 8501 8511
subst 8408 8412 8356 8457 8512
refl 8404
law 8514
subst 8407 8403 8356 8513 8515
+ 8300 1
+ 7933 8502
= 8517 8518
spec 7976 7917 7977
spec 8519 8045 8520
subst 8353 8404 8357 8516 8521
subst 8353 8357 8306 8402 8522
refl 8349
law 8524
subst 8352 8348 8306 8523 8525
+ 8301 1
+ 17 8517
= 8527 8528
spec 7988 7918 7989
spec 8529 8045 8530
subst 8303 8349 8307 8526 8531
subst 8303 8307 7922 8347 8532
+ 7919 6694
+ 8301 7906
= 8535 8527
= 7906 1
* 8037 1
* 8041 5
= 8539 1
* 8036 1
+ 55 8541
* 8040 5
+ 218 8543
= 8544 1
+ 1 8541
+ 5 8543
= 8547 8
= 8543 1
* 7914 1
+ 8550 8245
* 7931 5
* 569 5
+ 8552 8553
= 8554 1
+ 7915 8245
+ 7932 8553
= 8557 7952
= 2533 1973
spec 66 252 1183
spec 8559 1 8560
refl 8556
law 8562
subst 8558 8245 2791 8561 8563
+ 1 8553
= 8554 8565
= 8552 1
* 127 2791
* 252 984
= 8569 1
* 2768 252
* 253 1
* 5 8245
= 8572 8573
spec 86 1 1183
spec 85 127 8575
spec 8574 252 8576
* 2931 252
* 3159 569
= 8579 1973
= 8245 2791
spec 66 127 1183
spec 8581 1 8582
refl 8578
law 8584
subst 8580 2931 2768 8583 8585
= 1 8579
* 3159 1
* 252 59
= 8588 8589
* 8553 1
* 569 59
= 8591 8592
all 8593
spec 86 127 1183
spec 8594 1 8595
spec 8590 252 8596
subst 8587 8578 8568 8597 8585
subst 8570 8578 8571 8586 8598
subst 8570 8571 7915 8577 8599
* 127 8245
* 252 8553
= 8602 8245
refl 8601
law 8604
subst 8603 8245 2791 8561 8605
* 7931 1
* 252 2533
= 8607 8608
spec 8594 252 8595
spec 8609 1 8610
subst 8567 8601 8568 8606 8611
subst 8567 8568 7915 8600 8612
refl 8551
law 8614
subst 8566 8550 7915 8613 8615
subst 8555 8556 8044 8564 8616
* 8040 1
+ 8607 2533
= 8618 8619
* 8201 1
* 7970 1
+ 8622 59
= 8621 8623
all 8624
spec 80 7914 1183
spec 8625 252 8626
spec 8620 1 8627
subst 8549 8551 8044 8617 8628
refl 8546
law 8630
subst 8548 8541 8044 8629 8631
+ 1 8543
= 8544 8633
spec 56 1 1183
refl 8542
law 8636
subst 8634 55 1 8635 8637
subst 8545 8546 8045 8632 8638
* 8041 1
+ 55 8618
= 8640 8641
spec 3100 8036 3101
spec 8642 1 8643
subst 8540 8542 8045 8639 8644
= 7906 64
subst 8646 6095 8037 8282 7909
subst 8537 8538 8045 8645 8647
refl 8534
law 8649
subst 8536 6694 8045 8648 8650
+ 1 7906
= 7912 8652
= 7903 1
= 7903 3109
= 7902 1
= 7902 70
refl 7896
law 8658
subst 8657 6095 8037 8282 8659
subst 8656 8071 7926 8117 8660
refl 7897
law 8662
subst 8655 7896 7926 8661 8663
subst 8654 7955 7919 7992 8664
+ 7897 6694
refl 8666
law 8667
subst 8653 7897 7919 8665 8668
subst 7913 8534 8298 8651 8669
subst 7913 8298 7922 8533 8670
subst 7913 7922 7890 8297 8671
subst 7905 6694 17 7911 8672
subst 7895 7897 569 7901 8673
mp 7891 7892 8674
intro 8675
mp 7888 1183 8676
intro 8677
gen 8678
mp 7882 1183 8679
intro 8680
dne 8681
mp 7879 1183 8682
intro 8683
gen 8684
mp 522 7874 8685
intro 8686
dne 8687
mp 536 7868 8688
intro 8689
intro 8690
intro 8691
gen 8692
gen 8693
gen 8694
gen 8695
gen 8696
mp 546 7861 8697
intro 8698
* 127 112
+ 8700 17
* 723 8701
+ 112 8702
= 8703 1
* 1 2918
* 17 112
* 1 8706
* 112 112
* 17 8708
* 1 8709
+ 17 8706
+ 5 8711
+ 8710 8712
+ 8707 8713
+ 8705 8714
+ 64 8715
* 5 8701
+ 8717 112
* 8718 618
+ 8719 17
= 1 8720
= 8720 1
+ 8710 8711
+ 8707 8723
+ 8705 8724
+ 64 8725
+ 8726 5
* 5 17
* 5 2923
* 112 127
* 5 8730
* 127 127
* 112 8732
* 5 8733
+ 112 8730
+ 8734 8735
+ 8731 8736
+ 8729 8737
+ 8728 8738
+ 8739 17
= 8740 1
+ 8725 5
+ 64 8742
+ 8738 17
+ 8728 8744
+ 8728 1
= 8745 8746
= 8744 1
+ 8724 5
+ 8705 8749
+ 8737 17
+ 8729 8751
+ 8729 1
= 8752 8753
= 8751 1
+ 8723 5
+ 8707 8756
+ 8736 17
+ 8731 8758
+ 8731 1
= 8759 8760
= 8758 1
+ 8711 5
+ 8710 8763
+ 8735 17
+ 8734 8765
+ 8734 1
= 8766 8767
= 8765 1
+ 5 8706
+ 17 8770
+ 112 25
+ 17 113
= 8772 8773
all 8495
spec 34 17 1183
spec 8775 5 8776
spec 8774 8706 8777
+ 8706 5
+ 17 8779
+ 8730 17
+ 112 8781
= 8782 113
+ 8730 1
+ 1 8730
= 8784 8785
spec 15 8706 1183
spec 8786 5 8787
refl 8780
law 8789
subst 8783 8779 8770 8788 8790
+ 8735 1
+ 112 8784
= 8792 8793
+ 5616 1
= 8795 8493
all 8796
spec 23 17 1183
spec 8797 8706 8798
spec 8794 5 8799
subst 8769 8780 8771 8791 8800
subst 8769 8771 8712 8778 8801
refl 8764
law 8803
subst 8768 8763 8712 8802 8804
+ 8736 1
+ 8734 8792
= 8806 8807
* 252 252
* 127 8809
* 17 8810
+ 8811 5
+ 8812 1
+ 8811 8
= 8813 8814
all 8815
spec 23 8710 1183
spec 8816 8711 8817
spec 8808 5 8818
subst 8762 8764 8713 8805 8819
refl 8757
law 8821
subst 8761 8756 8713 8820 8822
+ 8737 1
+ 8731 8806
= 8824 8825
* 17 7914
+ 8827 5
+ 8828 1
+ 8827 8
= 8829 8830
all 8831
spec 23 8707 1183
spec 8832 8723 8833
spec 8826 5 8834
subst 8755 8757 8714 8823 8835
refl 8750
law 8837
subst 8754 8749 8714 8836 8838
+ 8738 1
+ 8729 8824
= 8840 8841
* 17 854
+ 8843 5
+ 8844 1
+ 8843 8
= 8845 8846
all 8847
spec 23 8705 1183
spec 8848 8724 8849
spec 8842 5 8850
subst 8748 8750 8715 8839 8851
refl 8743
law 8853
subst 8747 8742 8715 8852 8854
+ 8739 1
+ 8728 8840
= 8856 8857
+ 8779 1
+ 8706 8
= 8859 8860
all 8861
spec 23 64 1183
spec 8862 8725 8863
spec 8858 5 8864
subst 8741 8743 8716 8855 8865
= 8720 42
= 8719 1
+ 8707 17
+ 64 8869
* 8870 3071
+ 8731 112
+ 8728 8872
* 8873 3073
= 8874 1
+ 64 8705
+ 8876 8724
+ 8728 8729
+ 8878 1
+ 8728 8753
= 8879 8880
spec 8862 8705 8863
spec 8881 8724 8882
* 64 3071
* 8869 3071
+ 8884 8885
* 8728 3073
* 8872 3073
+ 8887 8888
= 8889 1
+ 8876 8885
+ 8878 8888
= 8892 8879
= 8888 1
+ 8707 8710
+ 8895 8711
+ 8731 8734
+ 8897 1
+ 8731 8767
= 8898 8899
spec 8832 8710 8833
spec 8900 8711 8901
* 8707 3071
* 17 3071
+ 8903 8904
* 8731 3073
* 112 3073
+ 8906 8907
= 8908 1
+ 8895 8904
+ 8897 8907
= 8911 8898
= 8907 1
+ 8084 8706
* 112 51
+ 8915 8730
= 8916 8785
spec 53 17 1183
refl 8914
law 8919
subst 8917 8084 17 8918 8920
* 112 289
+ 8915 311
= 8922 8923
* 127 8
+ 3150 2931
= 8925 8926
all 8927
spec 74 17 1183
spec 8928 51 8929
spec 8924 112 8930
subst 8913 8914 8711 8921 8931
refl 8910
law 8933
subst 8912 8904 8711 8932 8934
+ 1 8907
= 8908 8936
= 8906 1
* 8707 51
* 8707 112
+ 8939 8940
* 8731 51
* 8731 127
+ 8942 8943
= 8944 1
+ 8707 8940
+ 8731 8943
= 8947 8760
= 8943 1
* 8706 112
* 1 8950
* 8730 127
* 5 8952
= 8953 59
* 8730 1
* 112 2931
= 8955 8956
* 3150 1
* 127 59
= 8958 8959
all 8960
spec 86 17 1183
spec 8961 112 8962
spec 8957 112 8963
refl 8951
law 8965
subst 8954 8950 8709 8964 8966
* 8731 1
* 5 8955
= 8968 8969
spec 85 8706 8575
spec 8970 112 8971
subst 8949 8951 8710 8967 8972
refl 8946
law 8974
subst 8948 8940 8710 8973 8975
+ 1 8943
= 8944 8977
spec 53 8707 1183
refl 8941
law 8980
subst 8978 8939 8707 8979 8981
subst 8945 8946 8895 8976 8982
* 8731 289
+ 8942 8968
= 8984 8985
* 8827 8
* 8827 5
* 8827 1
+ 8988 8989
= 8987 8990
all 8991
spec 74 8707 1183
spec 8992 51 8993
spec 8986 112 8994
subst 8938 8941 8895 8983 8995
refl 8905
law 8997
subst 8937 8903 8895 8996 8998
subst 8909 8910 8896 8935 8999
* 8872 1
+ 8968 311
= 9001 9002
* 8828 1
+ 8989 59
= 9004 9005
all 9006
spec 80 8707 1183
spec 9007 17 9008
spec 9003 3071 9009
subst 8894 8905 8896 9000 9010
subst 8894 8896 8724 8902 9011
refl 8891
law 9013
subst 8893 8885 8724 9012 9014
+ 1 8888
= 8889 9016
= 8887 1
* 64 51
* 64 112
+ 9019 9020
* 8728 51
* 8728 127
+ 9022 9023
= 9024 1
+ 64 9020
+ 8728 9023
= 9027 8746
* 8728 1
* 5 70
= 9029 9030
spec 85 5 8575
spec 9031 112 9032
refl 9026
law 9034
subst 9028 9020 8705 9033 9035
+ 1 9023
= 9024 9037
spec 53 64 1183
refl 9021
law 9040
subst 9038 9019 64 9039 9041
subst 9025 9026 8876 9036 9042
* 8728 289
+ 9022 9029
= 9044 9045
* 8706 8
* 8706 5
* 8706 1
+ 9048 9049
= 9047 9050
all 9051
spec 74 64 1183
spec 9052 51 9053
spec 9046 112 9054
subst 9018 9021 8876 9043 9055
refl 8886
law 9057
subst 9017 8884 8876 9056 9058
subst 8890 8891 8877 9015 9059
* 8873 1
+ 9029 9001
= 9061 9062
* 8779 1
+ 9049 59
= 9064 9065
all 9066
spec 80 64 1183
spec 9067 8869 9068
spec 9063 3071 9069
subst 8875 8886 8877 9060 9070
subst 8875 8877 8726 8883 9071
* 8870 356
* 8873 618
= 9074 9061
refl 9073
law 9076
subst 9075 356 3071 3132 9077
* 1 618
= 8719 9079
= 8718 1
+ 64 8707
+ 9082 17
+ 8728 8731
+ 9084 1
+ 8728 8760
= 9085 9086
spec 8862 8707 8863
spec 9087 17 9088
= 8718 5797
= 8717 1
* 1 8770
* 5 25
+ 8728 59
= 9093 9094
spec 73 5 8135
spec 9095 8706 9096
= 8717 59
= 8701 1
= 8701 42
spec 2932 17 2933
refl 502
law 9102
subst 9100 406 8706 9101 9103
subst 9099 8779 8770 8788 9104
refl 505
law 9106
subst 9098 502 8770 9105 9107
subst 9091 9092 9082 9097 9108
refl 506
law 9110
subst 9090 505 9082 9109 9111
subst 9081 9083 8870 9089 9112
refl 507
law 9114
subst 9080 506 8870 9113 9115
subst 8868 9073 8871 9078 9116
subst 8868 8871 8726 9072 9117
refl 508
law 9119
subst 8867 507 8726 9118 9120
subst 8722 8727 8716 8866 9121
subst 8721 508 8716 9122 9120
+ 8710 8770
+ 8707 9124
+ 8705 9125
+ 64 9126
+ 17 9127
+ 17 8730
+ 8734 9129
+ 8731 9130
+ 8729 9131
+ 8728 9132
+ 112 9133
= 9134 1
+ 17 9126
+ 64 9136
+ 112 9132
+ 8728 9138
= 9139 8746
= 9138 1
+ 17 9125
+ 8705 9142
+ 112 9131
+ 8729 9144
= 9145 8753
= 9144 1
+ 17 9124
+ 8707 9148
+ 112 9130
+ 8731 9150
= 9151 8760
= 9150 1
+ 8710 8771
+ 112 9129
+ 8734 9155
= 9156 8767
refl 9154
law 9158
subst 9157 8771 8712 8778 9159
+ 112 8767
+ 8734 113
= 9161 9162
spec 8775 8710 8776
spec 9163 8770 9164
subst 9153 9154 8713 9160 9165
refl 9149
law 9167
subst 9152 9148 8713 9166 9168
+ 112 8760
+ 8731 113
= 9170 9171
spec 8775 8707 8776
spec 9172 9124 9173
subst 9147 9149 8714 9169 9174
refl 9143
law 9176
subst 9146 9142 8714 9175 9177
+ 112 8753
+ 8729 113
= 9179 9180
spec 8775 8705 8776
spec 9181 9125 9182
subst 9141 9143 8715 9178 9183
refl 9137
law 9185
subst 9140 9136 8715 9184 9186
+ 112 8746
+ 8728 113
= 9188 9189
spec 8775 64 8776
spec 9190 9126 9191
subst 9135 9137 8716 9187 9192
= 8703 113
= 8702 1
+ 1 972
+ 51 9196
* 9197 8770
* 5 127
+ 5 9199
+ 51 9200
* 9201 9129
= 9202 1
+ 8705 8895
+ 64 9204
+ 8770 9205
+ 8729 8897
+ 8728 9207
+ 9129 9208
= 9209 1
+ 8710 8706
+ 8707 9211
+ 8705 9212
+ 64 9213
+ 5 9214
+ 8734 8730
+ 8731 9216
+ 8729 9217
+ 8728 9218
+ 17 9219
= 9220 1
+ 5 9213
+ 64 9222
+ 17 9218
+ 8728 9224
= 9225 8746
= 9224 1
+ 5 9212
+ 8705 9228
+ 17 9217
+ 8729 9230
= 9231 8753
= 9230 1
+ 5 9211
+ 8707 9234
+ 17 9216
+ 8731 9236
= 9237 8760
+ 17 8767
+ 8734 25
= 9239 9240
spec 8329 8710 8330
spec 9241 8706 9242
refl 9235
law 9244
subst 9238 9234 9124 9243 9245
+ 17 8760
+ 8731 25
= 9247 9248
spec 8329 8707 8330
spec 9249 9211 9250
subst 9233 9235 9125 9246 9251
refl 9229
law 9253
subst 9232 9228 9125 9252 9254
+ 17 8753
+ 8729 25
= 9256 9257
spec 8329 8705 8330
spec 9258 9212 9259
subst 9227 9229 9126 9255 9260
refl 9223
law 9262
subst 9226 9222 9126 9261 9263
+ 17 8746
+ 8728 25
= 9265 9266
spec 8329 64 8330
spec 9267 9213 9268
subst 9221 9223 9127 9264 9269
+ 8706 9205
+ 5 9271
+ 8730 9208
+ 17 9273
= 9274 25
= 9273 1
+ 8706 9204
+ 64 9277
+ 8730 9207
+ 8728 9279
= 9280 8746
= 9279 1
+ 8706 8895
+ 8705 9283
+ 8730 8897
+ 8729 9285
= 9286 8753
= 9285 1
+ 8706 8710
+ 8707 9289
+ 8730 8734
+ 8731 9291
= 9292 8760
spec 8786 8710 8787
refl 9290
law 9295
subst 9293 9289 9211 9294 9296
+ 8730 8760
+ 8731 8784
= 9298 9299
+ 7914 8
+ 7914 1
+ 5 9302
= 9301 9303
all 9304
spec 34 8706 1183
spec 9305 8707 9306
spec 9300 8710 9307
subst 9288 9290 9212 9297 9308
refl 9284
law 9310
subst 9287 9283 9212 9309 9311
+ 8730 8753
+ 8729 8784
= 9313 9314
spec 9305 8705 9306
spec 9315 8895 9316
subst 9282 9284 9213 9312 9317
refl 9278
law 9319
subst 9281 9277 9213 9318 9320
+ 8730 8746
+ 8728 8784
= 9322 9323
spec 9305 64 9306
spec 9324 9204 9325
subst 9276 9278 9214 9321 9326
refl 9272
law 9328
subst 9275 9271 9214 9327 9329
+ 9129 1
+ 17 8784
= 9331 9332
spec 7988 8706 7989
spec 9333 9205 9334
subst 9210 9272 9215 9330 9335
subst 9210 9215 9127 9270 9336
* 51 8770
* 9196 8770
+ 9338 9339
* 51 9129
* 9200 9129
+ 9341 9342
= 9343 1
+ 8770 9339
+ 9129 9342
= 9346 9331
= 9342 1
+ 8705 8710
+ 9082 9349
+ 8729 8734
+ 9084 9351
= 9352 1
+ 8707 9349
+ 64 9354
+ 8731 9351
+ 8728 9356
= 9357 8746
+ 8731 8753
+ 8729 8760
= 9359 9360
+ 8827 1
+ 5 9362
= 8830 9363
all 9364
spec 34 8707 1183
spec 9365 8705 9366
spec 9361 8710 9367
refl 9355
law 9369
subst 9358 9354 9204 9368 9370
spec 9087 9349 9088
subst 9353 9355 9205 9371 9372
* 972 8770
+ 9092 9374
* 5 9129
* 9199 9129
+ 9376 9377
= 9378 1
+ 9082 9374
+ 9084 9377
= 9381 9085
= 9377 1
* 972 5
* 972 8706
+ 9384 9385
* 9199 17
* 9199 8730
+ 9387 9388
= 9389 1
+ 8705 9385
+ 8729 9388
= 9392 8753
= 9388 1
* 112 8706
* 1 9395
* 127 8730
* 5 9397
= 9398 59
= 9397 1
* 406 112
* 8700 127
= 9402 2768
refl 9401
law 9404
subst 9403 406 8706 9101 9405
= 1 9402
* 8700 1
* 127 311
= 9408 9409
all 8590
spec 86 112 1183
spec 9411 17 9412
spec 9410 112 9413
subst 9407 9401 9395 9414 9405
subst 9400 9401 8950 9406 9415
subst 9400 8950 8709 8964 9416
refl 9396
law 9418
subst 9399 9395 8709 9417 9419
* 9199 1
* 5 2931
= 9421 9422
spec 85 112 8575
spec 9423 8706 9424
subst 9394 9396 8710 9420 9425
refl 9391
law 9427
subst 9393 9385 8710 9426 9428
+ 1 9388
= 9389 9430
= 9387 1
* 1 148
* 5 146
= 9434 59
refl 9433
law 9436
subst 9435 148 2918 2934 9437
spec 9423 5 9424
subst 9432 9433 8705 9438 9439
refl 9386
law 9441
subst 9431 9384 8705 9440 9442
subst 9390 9391 9349 9429 9443
* 9199 25
+ 9387 9421
= 9445 9446
* 17 252
* 9448 8
* 9448 5
* 9448 1
+ 9450 9451
= 9449 9452
all 9453
spec 74 972 1183
spec 9454 5 9455
spec 9447 8706 9456
subst 9383 9386 9349 9444 9457
refl 9380
law 9459
subst 9382 9374 9349 9458 9460
+ 1 9377
= 9378 9462
refl 9375
law 9464
subst 9463 9092 9082 9097 9465
subst 9379 9380 9350 9461 9466
* 9200 1
+ 59 9421
= 9468 9469
spec 79 972 8161
spec 9470 8770 9471
subst 9348 9375 9350 9467 9472
subst 9348 9350 9205 9373 9473
refl 9345
law 9475
subst 9347 9339 9205 9474 9476
+ 1 9342
= 9343 9478
= 9341 1
* 51 8706
+ 218 9481
* 51 8730
+ 3077 9483
= 9484 1
+ 5 9481
+ 17 9483
= 9487 25
spec 56 8706 1183
refl 9486
law 9490
subst 9488 9481 8706 9489 9491
+ 1 9483
= 9484 9493
refl 9482
law 9495
subst 9494 218 5 3088 9496
subst 9485 9486 8770 9492 9497
* 51 25
+ 3077 55
= 9499 9500
* 51 8
+ 218 55
= 9502 9503
all 9504
spec 74 51 1183
spec 9505 5 9506
spec 9501 8706 9507
subst 9480 9482 8770 9498 9508
refl 9340
law 9510
subst 9479 9338 8770 9509 9511
subst 9344 9345 9206 9477 9512
* 9201 1
+ 55 9468
= 9514 9515
spec 3100 9196 3101
spec 9516 8770 9517
subst 9203 9340 9206 9513 9518
subst 9203 9206 9127 9337 9519
* 9197 502
* 9201 8701
= 9522 9514
refl 9521
law 9524
subst 9523 502 8770 9105 9525
* 1 8701
= 8702 9527
= 723 1
+ 9196 51
+ 9200 51
= 9531 1
+ 51 972
+ 1 9533
+ 5 289
+ 51 8
= 9535 9536
spec 34 1 1183
spec 33 51 9538
spec 9537 972 9539
+ 972 51
+ 1 9541
+ 9199 51
+ 5 9543
= 9544 8
+ 9199 1
+ 1 9199
= 9546 9547
spec 15 972 1183
spec 9548 51 9549
refl 9542
law 9551
subst 9545 9541 9533 9550 9552
+ 9200 1
+ 5 9546
= 9554 9555
spec 22 972 8030
spec 9556 51 9557
subst 9532 9542 9534 9553 9558
subst 9532 9534 9197 9540 9559
s 9196
= 1 9531
+ 9196 0
s 9563
+ 9200 0
s 9565
= 9566 193
add0 9196
law 9568
refl 9564
law 9570
subst 9567 9563 9196 9569 9571
addS 9196 0
law 9573
subst 9532 9564 9561 9572 9574
refl 9530
law 9576
subst 9562 9530 9561 9575 9577
= 723 193
= 625 1
* 3071 1
* 3073 5
= 9582 1
+ 55 311
+ 218 3150
= 9585 1
+ 1 311
+ 5 3150
= 9588 8
spec 2932 1 2933
refl 9587
law 9591
subst 9589 311 972 9590 9592
+ 1 3150
= 9585 9594
refl 9584
law 9596
subst 9595 55 1 8635 9597
subst 9586 9587 9196 9593 9598
spec 3095 1 3102
subst 9583 9584 9196 9599 9600
= 625 64
refl 361
law 9603
subst 9602 356 3071 3132 9604
subst 9580 9581 9196 9601 9605
refl 501
law 9607
subst 9579 361 9196 9606 9608
subst 9529 9561 9530 9578 9609
subst 9529 9530 9197 9560 9610
refl 503
law 9612
subst 9528 501 9197 9611 9613
subst 9195 9521 9198 9526 9614
subst 9195 9198 9127 9520 9615
refl 504
law 9617
subst 9194 503 9127 9616 9618
subst 8704 9128 8716 9193 9619
subst 8704 8716 508 9123 9620
gen 9621
gen 9622
gen 9623
gen 9624
mp 513 8699 9625
intro 9626
imp 480 7444
all 9628
imp 9629 89
all 9630
imp 9631 89
imp 204 9632
all 9633
spec 9633 1 1183
mp 92 9635 2652
intro 9636
imp 360 7444
all 9638
imp 9639 89
all 9640
imp 9641 89
imp 436 9642
imp 9633 9643
all 9644
= 7 0
imp 9646 89
all 9647
imp 9648 89
imp 9649 491
all 9650
imp 9651 89
all 9652
imp 9653 89
imp 97 9654
ind 9633
* 6 112
s 9657
* 9658 1
* 238 0
s 9660
= 9659 9661
imp 9662 89
all 9663
imp 9664 89
imp 9649 9665
all 9666
spec 9652 0 1183
imp 97 186
imp 236 9669
spec 1590 0 1591
spec 9670 1 9671
mp 9649 9672 1183
spec 97 1 1183
mp 97 9673 9674
mp 180 1577 9675
intro 9676
dne 9677
intro 9678
gen 9679
mp 9667 9668 9680
intro 9681
intro 9682
mp 9655 9656 9683
spec 6653 5 6654
mp 102 9685 6656
mp 436 9686 1183
mp 204 1183 9687
= 7 618
imp 9689 89
all 9690
imp 9691 89
* 6130 17
s 9693
= 7454 9694
imp 9695 89
all 9696
imp 9697 89
imp 9692 9698
all 9699
imp 9700 89
all 9701
imp 9702 89
* 441 5
= 9704 7656
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
= 113 112
imp 9711 89
all 9712
imp 9713 89
* 571 5
= 9715 7667
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 7435 9722
imp 7595 9723
imp 6128 9724
imp 6121 9725
imp 1554 6178
imp 302 9727
all 9728
* 742 5
s 7692
= 9730 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 436 9738
imp 6259 9739
imp 9729 9740
imp 6174 9741
all 9742
= 59 747
imp 9744 89
all 9745
imp 9746 89
imp 421 9747
imp 302 9748
all 9749
* 775 5
* 5406 1
s 9752
= 9751 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 436 9760
imp 432 9761
imp 9750 9762
imp 2618 9763
all 9764
all 9765
spec 457 112 1183
spec 9766 17 9767
spec 9743 17 9768
spec 9726 5 9769
mp 417 9770 1183
mp 428 9771 1183
spec 92 17 1183
mp 9714 9772 9773
mp 797 9774 1183
= 7 620
imp 9776 89
all 9777
imp 9778 89
* 7797 17
s 9780
= 7829 9781
imp 9782 89
all 9783
imp 9784 89
imp 9779 9785
all 9786
imp 9787 89
all 9788
imp 9789 89
= 7 846
imp 9791 89
all 9792
imp 9793 89
* 6403 1
* 6434 17
s 9796
= 9795 9797
imp 9798 89
all 9799
imp 9800 89
imp 9794 9801
all 9802
imp 9803 89
all 9804
imp 9805 89
* 127 9781
+ 9807 17
* 7797 9808
s 9809
= 7829 9810
imp 9811 89
all 9812
imp 9813 89
imp 9779 9814
all 9815
* 17 7656
+ 9817 1
spec 9804 9818 1183
* 775 1
= 9820 5
imp 9821 89
all 9822
imp 9823 89
s 7906
* 7503 9825
* 112 9825
+ 9827 5
* 6130 9828
s 9829
= 1 9810
* 7797 1
s 9832
* 127 9833
+ 9834 1
* 7797 9835
s 9836
* 7799 9833
= 9837 9838
* 6434 1
s 9840
* 5 9841
+ 9842 1
* 6434 9843
s 9844
* 6434 5
s 9846
* 9847 9841
= 9845 9848
all 9849
spec 468 6130 1183
spec 9850 112 9851
spec 9839 5 9852
refl 9830
law 9854
subst 9831 9830 9826 9853 9855
imp 2213 89
* 7799 9781
= 7829 9858
imp 9859 89
all 9860
imp 9861 89
* 6434 252
s 9863
= 9820 9864
imp 9865 89
all 9866
imp 9867 89
* 9864 5
= 9820 9869
imp 9870 89
all 9871
imp 9872 89
imp 9868 9873
= 7749 17
imp 9875 89
all 9876
imp 9877 89
= 7749 69
imp 9879 89
all 9880
imp 9881 89
imp 9878 9882
all 9883
* 193 569
s 9885
spec 322 9886 1183
spec 9884 7503 9887
spec 9874 9825 9888
= 9795 9864
imp 9890 89
all 9891
imp 9892 89
imp 7826 9893
spec 9894 1 1183
spec 209 127 7390
spec 325 1 1183
spec 324 127 9897
mp 9779 9898 1183
mp 1573 9896 9899
mp 9857 9900 1183
mp 2201 9895 9901
mp 7833 9889 9902
mp 9862 1183 9903
intro 9904
* 6434 112
s 9906
* 9864 9907
= 9795 9908
imp 9909 89
all 9910
imp 9911 89
subst 1910 1 127 1183 2747
* 846 747
s 9914
* 9915 1
= 9916 5
imp 9917 89
all 9918
imp 9919 89
* 9825 7503
= 1 9858
* 7799 1
* 1 7799
= 9923 9924
spec 66 7503 1183
spec 9925 9825 9926
refl 9826
law 9928
subst 9922 9826 9921 9927 9929
* 5376 1
= 9931 9781
imp 9932 89
all 9933
imp 9934 89
= 9916 9907
imp 9936 89
all 9937
imp 9938 89
* 9907 5
= 9916 9940
imp 9941 89
all 9942
imp 9943 89
imp 9939 9944
* 1193 780
s 9946
* 9947 1
= 9948 17
imp 9949 89
all 9950
imp 9951 89
= 9948 69
imp 9953 89
all 9954
imp 9955 89
imp 9952 9956
all 9957
spec 322 5347 1183
spec 9958 9825 9959
spec 9945 7503 9960
* 5347 17
= 9962 9825
spec 9933 17 1183
mp 9963 9964 1183
intro 9965
mp 9935 9961 9966
subst 9920 9921 9826 9930 9967
subst 9912 127 1 9913 9968
mp 9862 1183 9969
intro 9970
mp 9857 9905 9971
intro 9972
dne 9973
subst 9824 9826 9830 9856 9974
intro 9975
gen 9976
mp 9816 9819 9977
intro 9978
mp 9806 1183 9979
intro 9980
gen 9981
mp 9707 1183 9982
intro 9983
dne 9984
mp 9790 1183 9985
intro 9986
gen 9987
mp 9710 9775 9988
intro 9989
dne 9990
mp 9703 1183 9991
intro 9992
gen 9993
mp 9631 9688 9994
intro 9995
dne 9996
intro 9997
intro 9998
gen 9999
mp 9645 9684 10000
mp 9634 9637 10001
intro 10002
intro 10003
gen 10004
gen 10005
mp 500 9627 10006
intro 10007
* 17 2884
+ 10009 5
* 112 10010
s 10011
= 10012 1
* 17 17
* 5 10014
* 1 10015
+ 3105 8728
+ 10016 10017
+ 51 10018
s 406
* 10020 2884
= 1 10021
= 10021 1
+ 51 8728
+ 51 3105
* 10024 10025
+ 51 8706
* 10027 2919
= 10028 1
+ 10016 8728
+ 10025 10030
* 5 8709
+ 10032 8706
+ 2919 10033
= 10034 1
+ 3105 10030
+ 51 10036
+ 2918 10033
+ 51 10038
= 10039 289
+ 10032 1
+ 2918 10041
+ 2918 1
+ 10032 10043
= 10042 10044
+ 2923 8
+ 5 2924
= 10046 10047
all 10048
spec 34 3105 1183
spec 10049 10016 10050
spec 10045 8728 10051
refl 10037
law 10053
subst 10040 10036 10018 10052 10054
+ 2919 1
+ 51 10043
= 10056 10057
+ 3096 1
= 10059 9536
all 10060
spec 23 51 1183
spec 10061 3105 10062
spec 10058 10030 10063
subst 10035 10037 10019 10055 10064
* 51 10025
* 8728 10025
+ 10066 10067
* 51 2919
* 8706 2919
+ 10069 10070
= 10071 1
+ 10025 10067
+ 2919 10070
= 10074 10056
= 10070 1
+ 8728 10016
+ 8706 1
+ 1 8706
= 10078 10079
spec 15 8728 1183
spec 10080 10016 10081
* 8728 3105
+ 9022 10083
* 8706 51
* 8706 2918
+ 10085 10086
= 10087 1
+ 8728 10083
+ 8706 10086
= 10090 10078
= 10086 1
* 1 10014
* 5 10093
* 5 8708
* 17 10095
= 10096 1
* 64 10014
spec 9031 10014 9032
* 59 10014
* 69 8708
* 1 8708
= 10101 10102
= 70 3105
spec 66 5 1183
spec 10104 1 10105
refl 10100
law 10107
subst 10103 59 64 10106 10108
= 1 10101
* 148 1
* 112 59
= 10111 10112
all 10113
spec 86 5 1183
spec 10114 1 10115
spec 84 10014 10116
subst 10110 10100 10094 10117 10108
subst 10097 10100 10098 10109 10118
subst 10097 10098 10016 10099 10119
* 17 3105
* 5 10121
* 112 2918
* 17 10123
= 10124 70
= 10123 1
* 3105 17
* 2918 1
* 5 311
= 10128 10129
spec 85 17 8575
spec 10130 17 10131
* 70 17
* 148 112
= 10134 972
= 311 972
spec 66 17 1183
spec 10136 1 10137
refl 10133
law 10139
subst 10135 70 3105 10138 10140
= 1 10134
spec 8961 1 8962
spec 10113 17 10143
subst 10142 10133 10121 10144 10140
subst 10126 10133 10127 10141 10145
subst 10126 10127 10093 10132 10146
refl 10122
law 10148
subst 10125 10121 10093 10147 10149
* 17 311
= 9049 10151
spec 10114 17 10115
spec 10152 3105 10153
subst 10092 10122 10094 10150 10154
subst 10092 10094 10016 10120 10155
refl 10089
law 10157
subst 10091 10083 10016 10156 10158
+ 1 10086
= 10087 10160
spec 53 8728 1183
refl 10084
law 10163
subst 10161 9022 8728 10162 10164
subst 10088 10089 10077 10159 10165
* 8706 289
+ 10085 9049
= 10167 10168
* 8730 8
* 8730 5
+ 10171 8955
= 10170 10172
all 10173
spec 74 8728 1183
spec 10174 51 10175
spec 10169 3105 10176
subst 10076 10084 10077 10166 10177
subst 10076 10077 10030 10082 10178
refl 10073
law 10180
subst 10075 10067 10030 10179 10181
+ 1 10070
= 10071 10183
= 10069 1
* 51 51
* 51 3105
+ 10186 10187
* 51 2918
+ 10186 10189
= 10190 1
+ 51 10187
+ 51 10189
= 10193 289
spec 56 3105 1183
refl 10192
law 10196
subst 10194 10187 3105 10195 10197
+ 1 10189
= 10190 10199
spec 56 51 1183
refl 10188
law 10202
subst 10200 10186 51 10201 10203
subst 10191 10192 10025 10198 10204
* 51 289
+ 10186 55
= 10206 10207
spec 9505 51 9506
spec 10208 3105 10209
subst 10185 10188 10025 10205 10210
refl 10068
law 10212
subst 10184 10066 10025 10211 10213
subst 10072 10073 10031 10182 10214
* 10027 1
+ 55 9049
= 10216 10217
spec 3100 8728 3101
spec 10218 10025 10219
subst 10029 10068 10031 10215 10220
subst 10029 10031 10019 10065 10221
* 10024 459
* 10027 2884
= 10224 10216
= 2884 1
+ 3105 51
+ 1 2918
= 10043 10228
spec 15 3105 1183
spec 10229 51 10230
s 3105
= 1 2922
= 2922 1
+ 3105 0
s 10235
= 2945 193
add0 3105
law 10238
refl 10236
law 10240
subst 10237 10235 3105 10239 10241
addS 3105 0
law 10243
subst 10234 10236 10232 10242 10244
refl 10227
law 10246
subst 10233 10227 10232 10245 10247
= 2884 193
refl 459
law 10250
subst 10249 70 3105 10138 10251
subst 10226 10232 10227 10248 10252
subst 10226 10227 10025 10231 10253
refl 10223
law 10255
subst 10225 459 10025 10254 10256
* 1 2884
= 10021 10258
= 10020 1
+ 8728 51
spec 10080 51 10081
s 8728
+ 8706 51
= 1 10264
= 10264 1
+ 8728 0
s 10267
+ 8706 0
s 10269
= 10270 193
add0 8728
law 10272
refl 10268
law 10274
subst 10271 10267 8728 10273 10275
addS 8728 0
law 10277
subst 10266 10268 10263 10276 10278
refl 10261
law 10280
subst 10265 10261 10263 10279 10281
= 10020 193
spec 10136 5 10137
refl 464
law 10285
subst 10283 69 8728 10284 10286
subst 10260 10263 10261 10282 10287
subst 10260 10261 10024 10262 10288
refl 465
law 10290
subst 10259 464 10024 10289 10291
subst 10023 10223 10026 10257 10292
subst 10023 10026 10019 10222 10293
subst 10022 465 10019 10294 10291
+ 10018 51
+ 2918 8706
+ 10032 10297
+ 10298 51
= 10299 1
+ 51 10017
+ 10016 10301
+ 10032 289
+ 51 10041
= 10303 10304
* 17 8733
+ 10306 8
+ 10306 1
+ 5 10308
= 10307 10309
all 10310
spec 34 10016 1183
spec 10311 51 10312
spec 10305 10017 10313
+ 10017 51
+ 10016 10315
+ 10297 51
+ 10032 10317
= 10318 10041
= 10317 1
+ 3105 10024
+ 2918 289
= 10322 10057
spec 10049 51 10050
spec 10323 8728 10324
+ 3105 10261
+ 2918 10264
= 10327 10043
refl 10326
law 10329
subst 10328 10261 10024 10262 10330
+ 10297 1
+ 2918 10078
= 10332 10333
+ 2923 5
+ 10335 1
= 10336 10046
all 10337
spec 23 3105 1183
spec 10338 8728 10339
spec 10334 51 10340
subst 10320 10326 10321 10331 10341
subst 10320 10321 10301 10325 10342
refl 10316
law 10344
subst 10319 10315 10301 10343 10345
+ 10298 1
+ 10032 10332
= 10347 10348
+ 10306 5
+ 10350 1
= 10351 10307
all 10352
spec 23 10016 1183
spec 10353 10017 10354
spec 10349 51 10355
subst 10300 10316 10302 10346 10356
subst 10300 10302 10019 10314 10357
s 10018
= 1 10299
+ 10018 0
s 10361
+ 10298 0
s 10363
= 10364 193
add0 10018
law 10366
refl 10362
law 10368
subst 10365 10361 10018 10367 10369
addS 10018 0
law 10371
subst 10300 10362 10359 10370 10372
refl 10296
law 10374
subst 10360 10296 10359 10373 10375
= 10012 193
= 10011 1
* 1 8728
+ 10379 5
+ 1 10380
* 17 10381
* 5 8706
+ 10383 17
+ 5 10384
* 112 10385
= 10386 1
* 17 10380
+ 70 10388
* 112 10384
+ 148 10390
= 10391 1
+ 3105 10388
+ 2918 10390
= 10394 10043
= 10390 1
* 17 10379
+ 10397 69
* 112 10383
+ 10399 406
= 10400 1
+ 10016 69
+ 10032 406
= 10403 10041
refl 10402
law 10405
subst 10404 69 8728 10284 10406
+ 1 406
= 10400 10408
= 10399 1
* 17 8728
* 1 10411
* 5 9395
= 10413 59
= 9395 1
* 8728 17
spec 10152 17 10153
* 69 17
= 9401 972
refl 10418
law 10420
subst 10419 69 8728 10284 10421
= 1 9401
* 406 1
* 112 70
= 10424 10425
spec 8961 5 8962
spec 10426 17 10427
subst 10423 10418 10411 10428 10421
subst 10415 10418 10416 10422 10429
subst 10415 10416 10015 10417 10430
refl 10412
law 10432
subst 10414 10411 10015 10431 10433
* 3105 8728
spec 10130 8728 10131
* 70 8728
* 148 8706
= 10438 8707
refl 10437
law 10440
subst 10439 70 3105 10138 10441
= 1 10438
spec 10113 8728 10143
subst 10443 10437 10397 10444 10441
subst 10410 10437 10435 10442 10445
subst 10410 10435 10412 10436 10446
subst 10410 10412 10016 10434 10447
refl 10398
law 10449
subst 10409 10397 10016 10448 10450
subst 10401 10402 10030 10407 10451
+ 10383 1
* 112 10453
+ 10399 311
= 10454 10455
spec 8928 10379 8929
spec 10456 5 10457
subst 10396 10398 10030 10452 10458
refl 10393
law 10460
subst 10395 10388 10030 10459 10461
+ 1 10390
= 10391 10463
refl 10389
law 10465
subst 10464 70 3105 10138 10466
subst 10392 10393 10036 10462 10467
spec 8928 1 8929
spec 8097 10380 10469
subst 10387 10389 10036 10468 10470
subst 10387 10036 10018 10052 10471
= 10011 311
= 10010 1
+ 10380 1
+ 10384 5
= 10476 1
+ 10379 13
+ 10383 8
+ 5 10453
= 10479 10480
* 17 8730
+ 10482 8
+ 10482 1
+ 5 10484
= 10483 10485
all 10486
spec 34 10379 1183
spec 10487 1 10488
spec 10481 5 10489
+ 10379 8
+ 10383 18
= 10492 10453
refl 10491
law 10494
subst 10493 8 13 8287 10495
+ 10384 1
+ 10383 25
= 10497 10498
+ 10482 5
+ 10500 1
= 10501 10483
all 10502
spec 23 10379 1183
spec 10503 5 10504
spec 10499 1 10505
subst 10477 10491 10478 10496 10506
subst 10477 10478 10381 10490 10507
= 10010 13
= 10009 1
* 5 10025
* 17 2919
= 10512 1
+ 5 10379
spec 7413 10379 7414
* 5 3105
+ 8081 10516
* 17 2918
+ 8084 10518
= 10519 1
+ 5 10516
+ 17 10518
= 10522 25
= 10518 1
* 64 17
spec 9031 17 9032
* 59 17
* 69 112
= 10528 972
refl 10527
law 10530
subst 10529 59 64 10106 10531
= 1 10528
spec 84 17 10116
subst 10533 10527 10516 10534 10531
subst 10524 10527 10525 10532 10535
subst 10524 10525 10379 10526 10536
refl 10521
law 10538
subst 10523 10516 10379 10537 10539
+ 1 10518
= 10519 10541
refl 10517
law 10543
subst 10542 8081 5 8107 10544
subst 10520 10521 10514 10540 10545
spec 8114 3105 8115
subst 10513 10517 10514 10546 10547
subst 10513 10514 10380 10515 10548
= 10009 70
refl 460
law 10551
subst 10550 459 10025 10254 10552
subst 10510 10511 10380 10549 10553
refl 461
law 10555
subst 10509 460 10380 10554 10556
subst 10474 10475 10381 10508 10557
refl 462
law 10559
subst 10473 461 10381 10558 10560
subst 10378 10382 10018 10472 10561
refl 463
law 10563
subst 10377 462 10018 10562 10564
subst 10013 10359 10296 10376 10565
subst 10013 10296 10019 10358 10566
subst 10013 10019 465 10295 10567
gen 10568
gen 10569
gen 10570
mp 469 10008 10571
intro 10572
* 4720 5
* 5347 1
s 10575
= 10574 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
= 58 252
imp 10584 89
all 10585
spec 6127 193 1183
spec 293 1 1183
mp 293 10587 10588
= 113 127
imp 10590 89
all 10591
imp 10592 89
imp 692 186
imp 5983 10594
spec 1590 17 1591
spec 10595 112 10596
+ 193 5
= 10598 17
spec 478 5 1183
+ 6 17
= 10601 1
+ 51 13
+ 168 5
= 1 10604
= 10604 1
+ 51 17
+ 10607 5
= 10608 1
+ 51 18
= 10610 289
refl 9536
law 10612
subst 10611 8 13 8287 10613
+ 10607 1
+ 51 25
= 10615 10616
spec 10061 5 10062
spec 10617 1 10618
subst 10609 9536 10603 10614 10619
= 10604 13
= 168 1
+ 5 51
spec 7413 51 7414
+ 17 51
= 1 10625
= 10625 1
+ 5 0
s 10628
+ 17 0
s 10630
= 10631 193
add0 5
law 10633
refl 10629
law 10635
subst 10632 10628 5 10634 10636
addS 5 0
law 10638
subst 10627 10629 6 10637 10639
refl 10623
law 10641
subst 10626 10623 6 10640 10642
subst 10622 10623 3096 10624 10643
refl 7
law 10645
subst 10621 6 3096 10644 10646
subst 10606 10059 10603 10620 10647
subst 10605 7 10603 10648 10646
+ 289 5
spec 10061 1 10062
spec 10060 5 10651
= 10601 42
= 6 1
spec 15 1 1183
spec 14 51 10655
= 1 10623
= 10623 1
+ 1 0
s 10659
= 10629 193
add0 1
law 10662
refl 10660
law 10664
subst 10661 10659 1 10663 10665
addS 1 0
law 10667
subst 10658 10660 193 10666 10668
refl 2929
law 10670
subst 10657 2929 193 10669 10671
subst 10654 2929 289 10656 10672
refl 10598
law 10674
subst 10653 193 289 10673 10675
subst 10602 10650 10603 10652 10676
subst 10602 10603 7 10649 10677
subst 10602 7 17 1183 10678
mp 10599 10600 10679
intro 10680
mp 480 10597 10681
mp 10593 10682 1183
mp 7435 10589 10683
* 6281 5
s 9931
= 10685 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
* 4720 1
* 4719 4719
* 4719 10695
s 10696
= 10694 10697
imp 10698 89
all 10699
= 289 4719
imp 10701 89
all 10702
imp 10703 89
spec 404 437 1183
= 289 625
imp 10706 89
all 10707
imp 10708 89
imp 302 10709
imp 7603 10710
spec 309 168 1183
spec 10711 252 10712
mp 7599 10713 7634
mp 6174 10714 1183
mp 10704 10705 10715
* 620 747
s 10717
* 10718 5
s 9916
= 10719 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
* 618 6280
* 2841 10728
+ 10729 5
* 6281 10730
= 10731 10686
imp 10732 89
all 10733
imp 10734 89
* 356 4719
* 2079 10736
+ 10737 1
spec 10725 10738 1183
* 4720 10738
* 5347 10737
s 10741
= 10740 10742
spec 10733 10737 1183
= 10731 1
* 4720 10737
+ 10746 10694
* 6281 10729
+ 10748 10685
= 10749 1
+ 10746 10697
* 6280 6280
* 6280 10752
s 10753
+ 10748 10754
= 10755 1
* 570 10737
s 10757
+ 10746 10758
* 5285 10729
s 10760
+ 10748 10761
= 10762 1
+ 4720 570
* 10764 10737
s 10765
+ 6281 5285
* 10767 10729
s 10768
* 1 10729
s 10770
= 10769 10771
= 1 5376
= 5376 1
+ 356 168
* 10775 569
s 10776
+ 618 356
* 10778 576
s 10779
= 10780 1
+ 4719 570
s 10782
= 1 10767
+ 6281 1
+ 6280 1
s 10786
= 10785 10787
spec 11 4719 1183
spec 10788 570 10789
refl 10764
law 10791
subst 10784 10764 10783 10790 10792
= 10780 193
* 10778 1
+ 628 361
= 10795 10796
+ 620 5
* 10798 1
+ 6878 59
= 10799 10800
all 10801
spec 80 356 1183
spec 10802 168 10803
spec 10797 569 10804
refl 10777
law 10806
subst 10794 10776 10782 10805 10807
subst 10781 10783 10764 10793 10808
= 5376 2255
+ 356 17
s 10811
= 1 10778
addS 356 17
law 10814
refl 10775
law 10816
subst 10813 10775 10812 10815 10817
= 620 193
+ 618 112
= 1 10820
refl 10811
law 10822
subst 10821 10811 127 1183 10823
refl 618
law 10825
subst 10819 127 10811 10824 10826
subst 8253 10812 10775 10818 10827
refl 5347
law 10829
subst 10810 618 10775 10828 10830
subst 10774 10777 10764 10809 10831
subst 10773 5347 10764 10832 10830
refl 10766
law 10834
subst 10772 10764 5347 10833 10835
+ 10746 10757
s 10837
+ 10748 10760
s 10839
= 10840 193
= 1 10768
* 10767 1
* 6281 1
* 5285 1
+ 10844 10845
= 10843 10846
+ 10718 5
* 10848 1
* 10718 1
+ 10850 59
= 10849 10851
all 10852
spec 80 4720 1183
spec 10853 570 10854
spec 10847 10737 10855
refl 10765
law 10857
subst 10842 10765 10837 10856 10858
refl 10838
law 10860
subst 10841 10837 10765 10859 10861
addS 10746 10757
law 10863
subst 10763 10838 10766 10862 10864
subst 10763 10766 10742 10836 10865
+ 10748 193
= 10755 10867
= 1 10760
= 10760 1
* 168 2079
* 569 10736
* 10871 10872
* 576 10728
* 1 10874
= 10875 10753
* 356 2841
= 1 10877
= 10877 1
* 168 5
* 356 10880
* 356 17
* 618 10882
= 10883 628
refl 10881
law 10885
subst 10884 10880 569 1183 10886
+ 10383 2918
+ 8728 10888
+ 5 10889
= 1 10883
= 10883 1
+ 5 8728
* 3071 10893
* 3073 8711
= 10895 1
+ 10893 10888
+ 8711 1
+ 17 10078
= 10898 10899
spec 7988 8728 7989
spec 10900 10888 10901
* 51 10893
* 112 10893
+ 10903 10904
* 51 8711
* 127 8711
+ 10906 10907
= 10908 1
+ 10893 10904
+ 8711 10907
= 10911 10898
= 10907 1
+ 2918 10383
spec 2926 10383 2927
* 112 8728
+ 148 10916
* 127 8706
+ 146 10918
= 10919 1
+ 2918 10916
+ 2923 10918
= 10922 2924
= 10918 1
* 5 406
* 17 8700
= 10926 70
refl 10925
law 10928
subst 10927 406 8706 9101 10929
* 2918 17
* 2923 1
* 17 2931
= 10932 10933
spec 10114 112 10115
spec 10934 17 10935
* 148 17
* 146 112
= 10938 972
refl 10937
law 10940
subst 10939 148 2918 2934 10941
= 1 10938
* 146 1
* 127 70
= 10944 10945
spec 9411 5 9412
spec 10946 17 10947
subst 10943 10937 10916 10948 10941
subst 10924 10937 10931 10942 10949
subst 10924 10931 10925 10936 10950
subst 10924 10925 10383 10930 10951
refl 10921
law 10953
subst 10923 10916 10383 10952 10954
+ 1 10918
= 10919 10956
refl 10917
law 10958
subst 10957 148 2918 2934 10959
subst 10920 10921 10914 10955 10960
* 127 25
+ 146 2931
= 10962 10963
* 252 8
+ 3159 8245
= 10965 10966
all 10967
spec 74 112 1183
spec 10968 5 10969
spec 10964 8728 10970
subst 10913 10917 10914 10961 10971
subst 10913 10914 10888 10915 10972
refl 10910
law 10974
subst 10912 10904 10888 10973 10975
+ 1 10907
= 10908 10977
= 10906 1
* 51 8728
+ 218 10980
+ 3077 9481
= 10982 1
+ 5 10980
+ 17 9481
= 10985 25
spec 56 8728 1183
refl 10984
law 10988
subst 10986 10980 8728 10987 10989
+ 1 9481
= 10982 10991
refl 10981
law 10993
subst 10992 218 5 3088 10994
subst 10983 10984 10893 10990 10995
spec 9501 8728 9507
subst 10979 10981 10893 10996 10997
refl 10905
law 10999
subst 10978 10903 10893 10998 11000
subst 10909 10910 10897 10976 11001
spec 3095 10893 3102
subst 10896 10905 10897 11002 11003
subst 10896 10897 10890 10902 11004
* 3071 10880
* 3073 10882
= 11007 3093
= 10882 1
* 10607 5
* 3071 17
= 11011 1
+ 218 69
+ 3077 406
= 11014 1
+ 5 69
+ 17 406
= 11017 25
refl 11016
law 11019
subst 11018 69 8728 10284 11020
= 11014 10408
refl 11013
law 11023
subst 11022 218 5 3088 11024
subst 11015 11016 10893 11021 11025
= 9581 9584
spec 3100 17 3101
spec 11027 5 11028
subst 11012 11013 10893 11026 11029
= 10882 3105
= 356 1
spec 5798 51 5799
= 1 3108
= 3108 1
= 3117 193
add0 17
law 11037
refl 10631
law 11039
subst 11036 10630 17 11038 11040
addS 17 0
law 11042
subst 11035 10631 168 11041 11043
refl 10625
law 11045
subst 11034 10625 168 11044 11046
subst 11032 10625 10607 11033 11047
refl 10880
law 11049
subst 11031 168 10607 11048 11050
subst 11009 11010 10893 11030 11051
refl 11006
law 11053
subst 11008 10880 10893 11052 11054
* 1 10882
= 10883 11056
subst 11057 356 3071 3132 10886
subst 10892 11006 10894 11055 11058
subst 10892 10894 10890 11005 11059
subst 10891 10881 10890 11060 10886
* 10607 3068
+ 17 2923
* 3071 11063
= 11064 1
+ 8728 10383
+ 3068 11066
+ 8706 10482
+ 11063 11068
= 11069 1
+ 2918 11066
+ 5 11071
+ 2923 11068
+ 17 11073
= 11074 25
= 11073 1
+ 8728 10914
+ 2923 10482
+ 8706 11078
= 11079 10078
refl 11077
law 11081
subst 11080 10914 10888 10915 11082
+ 2923 10078
+ 8706 2924
= 11084 11085
+ 854 8
+ 854 1
+ 5 11088
= 11087 11089
all 11090
spec 34 2918 1183
spec 11091 8728 11092
spec 11086 10383 11093
subst 11076 11077 10889 11083 11094
refl 11072
law 11096
subst 11075 11071 10889 11095 11097
+ 11063 1
+ 17 2924
= 11099 11100
spec 7988 2918 7989
spec 11101 11066 11102
subst 11070 11072 10890 11098 11103
* 51 3068
* 17 3068
+ 11105 11106
* 51 11063
* 112 11063
+ 11108 11109
= 11110 1
+ 3068 11106
+ 11063 11109
= 11113 11099
= 11109 1
+ 69 10518
* 112 2923
+ 406 11117
= 11118 1
+ 8728 10518
+ 8706 11117
= 11121 10078
= 11117 1
* 8728 112
spec 10152 112 10153
* 406 127
= 11126 2768
refl 10528
law 11128
subst 11127 69 8728 10284 11129
= 1 11126
spec 10426 112 10427
subst 11131 10528 10518 11132 11129
subst 11123 10528 11124 11130 11133
subst 11123 11124 10383 11125 11134
refl 11120
law 11136
subst 11122 10518 10383 11135 11137
+ 1 11117
= 11118 11139
refl 11116
law 11141
subst 11140 69 8728 10284 11142
subst 11119 11120 11066 11138 11143
* 112 25
+ 406 311
= 11145 11146
spec 8928 5 8929
spec 11147 2918 11148
subst 11115 11116 11066 11144 11149
refl 11112
law 11151
subst 11114 11106 11066 11150 11152
+ 1 11109
= 11110 11154
= 11108 1
+ 218 10189
* 51 2923
+ 3077 11158
= 11159 1
+ 5 10189
+ 17 11158
= 11162 25
spec 56 2918 1183
refl 11161
law 11165
subst 11163 10189 2918 11164 11166
+ 1 11158
= 11159 11168
refl 11157
law 11170
subst 11169 218 5 3088 11171
subst 11160 11161 3068 11167 11172
spec 9501 2918 9507
subst 11156 11157 3068 11173 11174
refl 11107
law 11176
subst 11155 11105 3068 11175 11177
subst 11111 11112 11067 11153 11178
spec 11027 3068 11028
subst 11065 11107 11067 11179 11180
subst 11065 11067 10890 11104 11181
* 10607 2079
* 3071 2841
= 11184 9581
refl 11183
law 11186
subst 11185 2079 3068 3136 11187
* 1 2841
= 10877 11189
refl 10871
law 11191
subst 11190 168 10607 11048 11192
subst 10879 11183 11062 11188 11193
subst 10879 11062 10890 11182 11194
subst 10879 10890 10881 11061 11195
subst 10879 10881 4719 10887 11196
subst 10878 10871 4719 11197 11192
* 6280 1
= 11199 10753
= 1 10874
= 10874 1
* 569 356
* 11203 4719
* 576 618
* 11205 6280
* 1 6280
= 11206 11207
spec 2537 356 2538
refl 11204
law 11210
subst 11208 11203 4719 11209 11211
= 1 11206
* 11205 1
* 576 628
= 11214 11215
* 2514 1
* 747 59
= 11217 11218
all 11219
spec 86 569 1183
spec 11220 356 11221
spec 11216 4719 11222
subst 11213 11204 10872 11223 11211
subst 11202 11204 10695 11212 11224
refl 10872
law 11226
subst 11201 10872 10695 11225 11227
refl 10696
law 11229
subst 11200 10695 10872 11228 11230
subst 10876 4719 10871 11198 11231
* 2841 1
* 5285 11233
* 10877 2512
= 11234 11235
* 5331 59
* 625 2516
= 11237 11238
all 11239
* 3821 59
* 945 70
= 11241 11242
all 11243
all 11244
spec 412 168 1183
spec 11245 569 11246
spec 11240 2079 11247
spec 11236 10736 11248
subst 10870 10873 10696 11232 11249
refl 10757
law 11251
subst 10869 10757 10696 11250 11252
refl 10751
law 11254
subst 10868 10696 10757 11253 11255
subst 10756 10759 10742 10866 11256
+ 10748 1
= 10749 11258
refl 10747
law 11260
subst 11259 10694 10697 1183 11261
subst 10750 10751 10742 11257 11262
+ 10729 1
* 6281 11264
+ 10748 10844
= 11265 11266
* 10718 8
+ 10719 10850
= 11268 11269
all 11270
spec 74 4720 1183
spec 11271 10737 11272
spec 11267 1 11273
subst 10745 10747 10742 11263 11274
mp 10743 10744 11275
intro 11276
mp 10735 10739 11277
intro 11278
mp 10727 1183 11279
intro 11280
gen 11281
mp 10700 10716 11282
intro 11283
dne 11284
mp 10693 1183 11285
intro 11286
gen 11287
mp 10586 10684 11288
intro 11289
dne 11290
mp 10583 1183 11291
intro 11292
gen 11293
mp 435 1183 11294
intro 11295
dne 11296
intro 11297
intro 11298
intro 11299
intro 11300
gen 11301
gen 11302
gen 11303
gen 11304
mp 458 10573 11305
intro 11306
* 8700 69
= 11308 1
* 112 83
* 112 69
* 127 11311
= 11312 1
* 112 9030
* 146 148
= 1 11315
spec 10946 70 10947
refl 408
law 11318
subst 11316 408 11314 11317 11319
= 11312 2931
= 11311 1
* 17 148
= 1 11323
= 11323 1
= 11323 70
refl 9030
law 11327
subst 11326 70 3105 10138 11328
subst 11325 10516 10379 10537 11329
subst 11324 9030 10379 11330 11328
* 17 64
= 10916 1
* 1 69
= 10925 59
refl 11334
law 11336
subst 11335 69 8728 10284 11337
* 3105 5
spec 10130 5 10131
* 70 5
= 10937 3105
refl 11341
law 11343
subst 11342 70 3105 10138 11344
= 1 10937
spec 10113 5 10143
subst 11346 11341 11332 11347 11344
subst 11333 11341 11339 11345 11348
subst 11333 11339 11334 11340 11349
subst 11333 11334 10379 11338 11350
= 11311 311
refl 83
law 11353
subst 11352 59 64 10106 11354
subst 11322 11332 10379 11351 11355
subst 11322 10379 9030 11331 11356
refl 11310
law 11358
subst 11321 83 9030 11357 11359
subst 11313 11314 408 11320 11360
spec 9410 59 9413
subst 11309 11310 408 11361 11362
gen 11363
gen 11364
gen 11365
gen 11366
mp 413 11307 11367
intro 11368
spec 395 1 1183
mp 302 11370 1183
* 168 1
* 17 10014
s 11373
= 11372 11374
imp 11375 89
all 11376
imp 11377 89
s 59
* 6 11379
= 11380 399
spec 11376 11379 1183
s 64
* 193 11383
* 1 1
* 1 11385
s 11386
= 11384 11387
subst 1913 5 193 1183 1915
* 6 5
s 11390
* 4965 11391
= 11392 1
+ 11385 11386
+ 11385 11394
+ 11385 11395
+ 1 11396
+ 1 11397
+ 1 11398
+ 51 11399
+ 51 11400
* 193 193
* 193 11402
s 11403
* 6 6
* 6 11405
s 11406
= 1 11407
= 11407 1
+ 11400 51
+ 397 398
+ 397 11411
+ 397 11412
+ 5 11413
+ 5 11414
+ 5 11415
+ 51 11416
+ 11417 51
= 11418 1
+ 11399 51
+ 51 11420
+ 11416 51
+ 51 11422
= 11423 289
= 11422 1
+ 51 11398
+ 1 11426
spec 9537 11398 9539
+ 11398 51
+ 1 11429
+ 11415 51
+ 5 11431
= 11432 8
= 11431 1
+ 51 11397
+ 1 11435
spec 9537 11397 9539
+ 11397 51
+ 1 11438
+ 11414 51
+ 5 11440
= 11441 8
= 11440 1
+ 51 11396
+ 1 11444
spec 9537 11396 9539
+ 11396 51
+ 1 11447
+ 11413 51
+ 5 11449
= 11450 8
= 11449 1
+ 51 11395
+ 11385 11453
+ 397 289
+ 397 1
+ 51 11456
= 11455 11457
+ 10014 8
+ 10014 1
+ 5 11460
= 11459 11461
all 11462
spec 34 11385 1183
spec 11463 51 11464
spec 11458 11395 11465
+ 11395 51
+ 11385 11467
+ 11412 51
+ 397 11469
= 11470 11456
= 11469 1
+ 51 11394
+ 11385 11473
spec 11458 11394 11465
+ 11394 51
+ 11385 11476
+ 11411 51
+ 397 11478
= 11479 11456
= 11478 1
+ 51 11386
+ 11385 11482
spec 11458 11386 11465
+ 11386 51
+ 11385 11485
+ 398 51
+ 397 11487
= 11488 11456
+ 398 1
+ 1 398
= 11490 11491
spec 15 11386 1183
spec 11492 51 11493
refl 11486
law 11495
subst 11489 11485 11482 11494 11496
+ 11411 1
+ 397 11490
= 11498 11499
+ 10014 5
+ 11501 1
= 11502 11459
all 11503
spec 23 11385 1183
spec 11504 11386 11505
spec 11500 51 11506
subst 11481 11486 11483 11497 11507
subst 11481 11483 11473 11484 11508
refl 11477
law 11510
subst 11480 11476 11473 11509 11511
+ 11412 1
+ 397 11498
= 11513 11514
spec 11504 11394 11505
spec 11515 51 11516
subst 11472 11477 11474 11512 11517
subst 11472 11474 11453 11475 11518
refl 11468
law 11520
subst 11471 11467 11453 11519 11521
+ 11413 1
+ 397 11513
= 11523 11524
spec 11504 11395 11505
spec 11525 51 11526
subst 11452 11468 11454 11522 11527
subst 11452 11454 11444 11466 11528
refl 11448
law 11530
subst 11451 11447 11444 11529 11531
+ 11414 1
+ 5 11523
= 11533 11534
spec 22 11396 8030
spec 11535 51 11536
subst 11443 11448 11445 11532 11537
subst 11443 11445 11435 11446 11538
refl 11439
law 11540
subst 11442 11438 11435 11539 11541
+ 11415 1
+ 5 11533
= 11543 11544
spec 22 11397 8030
spec 11545 51 11546
subst 11434 11439 11436 11542 11547
subst 11434 11436 11426 11437 11548
refl 11430
law 11550
subst 11433 11429 11426 11549 11551
+ 11416 1
+ 5 11543
= 11553 11554
spec 22 11398 8030
spec 11555 51 11556
subst 11425 11430 11427 11552 11557
subst 11425 11427 11400 11428 11558
refl 11421
law 11560
subst 11424 11420 11400 11559 11561
+ 11417 1
+ 51 11553
= 11563 11564
spec 10061 11399 10062
spec 11565 51 11566
subst 11419 11421 11401 11562 11567
s 11400
= 1 11418
+ 11400 0
s 11571
+ 11417 0
s 11573
= 11574 193
add0 11400
law 11576
refl 11572
law 11578
subst 11575 11571 11400 11577 11579
addS 11400 0
law 11581
subst 11419 11572 11569 11580 11582
refl 11410
law 11584
subst 11570 11410 11569 11583 11585
= 11407 193
= 11406 1
+ 1 11385
+ 1 11589
+ 51 11590
* 289 11591
+ 5 397
+ 5 11593
+ 51 11594
* 3096 11595
= 11596 1
+ 1 11395
+ 11591 11598
+ 5 11412
+ 11595 11600
= 11601 1
+ 11590 11598
+ 51 11603
+ 11594 11600
+ 51 11605
= 11606 289
= 11605 1
+ 11589 11598
+ 1 11609
+ 11593 11600
+ 5 11611
= 11612 8
= 11611 1
+ 11385 11598
+ 1 11615
+ 397 11600
+ 5 11617
= 11618 8
+ 397 8
+ 5 11456
= 11620 11621
spec 11463 1 11464
spec 11622 11395 11623
refl 11616
law 11625
subst 11619 11615 11397 11624 11626
+ 11593 1
= 11628 11621
spec 22 11385 8030
spec 11629 11598 11630
subst 11614 11616 11398 11627 11631
refl 11610
law 11633
subst 11613 11609 11398 11632 11634
+ 11594 1
+ 5 11628
= 11636 11637
spec 22 11589 8030
spec 11638 11598 11639
subst 11608 11610 11399 11635 11640
refl 11604
law 11642
subst 11607 11603 11399 11641 11643
+ 11595 1
+ 51 11636
= 11645 11646
spec 10061 11590 10062
spec 11647 11598 11648
subst 11602 11604 11400 11644 11649
* 51 11591
* 1 11591
+ 11651 11652
* 51 11595
* 5 11595
+ 11654 11655
= 11656 1
+ 11591 11652
+ 11595 11655
= 11659 11645
= 11655 1
* 1 11590
+ 52 11662
* 5 11594
+ 8081 11664
= 11665 1
+ 1 11662
+ 5 11664
= 11668 8
= 11664 1
* 1 11589
+ 11385 11671
* 5 11593
+ 397 11673
= 11674 11456
* 5 8
+ 397 59
= 11676 11677
spec 73 1 8135
spec 11678 11385 11679
refl 11672
law 11681
subst 11675 11671 11394 11680 11682
spec 11678 11589 11679
subst 11670 11672 11395 11683 11684
refl 11667
law 11686
subst 11669 11662 11395 11685 11687
+ 1 11664
= 11665 11689
refl 11663
law 11691
subst 11690 52 1 8143 11692
subst 11666 11667 11598 11688 11693
spec 8150 11590 8151
subst 11661 11663 11598 11694 11695
refl 11658
law 11697
subst 11660 11652 11598 11696 11698
+ 1 11655
= 11656 11700
= 11654 1
* 51 11590
+ 10186 11703
* 51 11594
+ 10186 11705
= 11706 1
+ 51 11703
+ 51 11705
= 11709 289
= 11705 1
* 51 11589
+ 55 11712
* 51 11593
+ 218 11714
= 11715 1
+ 1 11712
+ 5 11714
= 11718 8
= 11714 1
* 51 11385
+ 55 11721
* 51 397
+ 218 11723
= 11724 1
+ 1 11721
+ 5 11723
= 11727 8
spec 56 11385 1183
refl 11726
law 11730
subst 11728 11721 11385 11729 11731
+ 1 11723
= 11724 11733
refl 11722
law 11735
subst 11734 55 1 8635 11736
subst 11725 11726 11589 11732 11737
spec 9505 1 9506
spec 9504 11385 11739
subst 11720 11722 11589 11738 11740
refl 11717
law 11742
subst 11719 11712 11589 11741 11743
+ 1 11714
= 11715 11745
refl 11713
law 11747
subst 11746 55 1 8635 11748
subst 11716 11717 11590 11744 11749
spec 9504 11589 11739
subst 11711 11713 11590 11750 11751
refl 11708
law 11753
subst 11710 11703 11590 11752 11754
+ 1 11705
= 11706 11756
refl 11704
law 11758
subst 11757 10186 51 10201 11759
subst 11707 11708 11591 11755 11760
spec 10208 11590 10209
subst 11702 11704 11591 11761 11762
refl 11653
law 11764
subst 11701 11651 11591 11763 11765
subst 11657 11658 11599 11699 11766
spec 3100 1 3101
spec 3099 11591 11768
subst 11597 11653 11599 11767 11769
subst 11597 11599 11400 11650 11770
* 289 11402
* 3096 11405
= 11773 3097
= 11405 1
* 289 289
* 3096 3096
= 11777 1
+ 289 11589
spec 10060 11589 10651
* 1 289
+ 10206 11781
* 51 3096
* 5 3096
+ 11783 11784
= 11785 1
+ 289 11781
+ 3096 11784
= 11788 10059
= 11784 1
+ 52 11385
+ 8081 397
+ 1 397
= 11792 11793
refl 11791
law 11795
subst 11794 52 1 8143 11796
spec 8150 1 8151
subst 11790 11791 11589 11797 11798
refl 11787
law 11800
subst 11789 11781 11589 11799 11801
+ 1 11784
= 11785 11803
= 11783 1
+ 10186 218
= 11806 1
+ 51 55
+ 51 218
= 11809 289
refl 11808
law 11811
subst 11810 55 1 8635 11812
+ 1 218
= 11806 11814
refl 10207
law 11816
subst 11815 10186 51 10201 11817
subst 11807 11808 289 11813 11818
spec 10208 1 10209
subst 11805 10207 289 11819 11820
refl 11782
law 11822
subst 11804 10206 289 11821 11823
subst 11786 11787 11779 11802 11824
spec 3099 289 11768
subst 11778 11782 11779 11825 11826
subst 11778 11779 11591 11780 11827
* 289 193
* 3096 6
= 11830 3097
refl 11829
law 11832
subst 11831 193 289 10673 11833
* 1 6
= 11405 11835
refl 11402
law 11837
subst 11836 193 289 10673 11838
subst 11775 11829 11776 11834 11839
subst 11775 11776 11591 11828 11840
refl 11772
law 11842
subst 11774 11402 11591 11841 11843
* 1 11405
= 11406 11845
refl 11403
law 11847
subst 11846 193 289 10673 11848
subst 11588 11772 11592 11844 11849
subst 11588 11592 11400 11771 11850
refl 11404
law 11852
subst 11587 11403 11400 11851 11853
subst 11409 11569 11410 11586 11854
subst 11409 11410 11401 11568 11855
subst 11408 11404 11401 11856 11853
+ 51 289
+ 51 11589
* 11858 11859
+ 51 3096
+ 51 11593
* 11861 11862
= 11863 1
+ 1 11598
+ 51 11865
+ 11859 11866
+ 5 11600
+ 51 11868
+ 11862 11869
= 11870 1
+ 11589 11866
+ 51 11872
+ 11593 11869
+ 51 11874
= 11875 289
= 11874 1
+ 11385 11866
+ 1 11878
+ 397 11869
+ 5 11880
= 11881 8
= 11880 1
+ 11385 11865
+ 51 11884
+ 397 11868
+ 51 11886
= 11887 289
= 11886 1
spec 11622 11598 11623
subst 11889 11616 11398 11627 11890
refl 11885
law 11892
subst 11888 11884 11398 11891 11893
spec 11458 11865 11465
subst 11883 11885 11426 11894 11895
refl 11879
law 11897
subst 11882 11878 11426 11896 11898
spec 11629 11866 11630
subst 11877 11879 11427 11899 11900
subst 11877 11427 11400 11428 11901
refl 11873
law 11903
subst 11876 11872 11400 11902 11904
+ 11862 1
+ 51 11628
= 11906 11907
spec 10061 11589 10062
spec 11908 11866 11909
subst 11871 11873 11401 11905 11910
* 51 11859
* 289 11859
+ 11912 11913
* 51 11862
* 3096 11862
+ 11915 11916
= 11917 1
+ 11859 11913
+ 11862 11916
= 11920 11906
= 11916 1
+ 1 11394
+ 11859 11923
+ 5 11411
+ 11862 11925
= 11926 1
+ 11589 11923
+ 51 11928
+ 11593 11925
+ 51 11930
= 11931 289
= 11930 1
+ 11385 11923
+ 1 11934
+ 397 11925
+ 5 11936
= 11937 8
spec 11622 11394 11623
refl 11935
law 11940
subst 11938 11934 11598 11939 11941
spec 11629 11923 11630
subst 11933 11935 11865 11942 11943
refl 11929
law 11945
subst 11932 11928 11865 11944 11946
spec 11908 11923 11909
subst 11927 11929 11866 11947 11948
* 1 11859
+ 11912 11950
* 5 11862
+ 11915 11952
= 11953 1
+ 11859 11950
+ 11862 11952
= 11956 11906
= 11952 1
+ 52 11671
+ 8081 11673
= 11960 1
+ 1 11671
+ 5 11673
= 11963 8
refl 11962
law 11965
subst 11964 11671 11394 11680 11966
+ 1 11673
= 11960 11968
refl 11959
law 11970
subst 11969 52 1 8143 11971
subst 11961 11962 11923 11967 11972
spec 8150 11589 8151
subst 11958 11959 11923 11973 11974
refl 11955
law 11976
subst 11957 11950 11923 11975 11977
+ 1 11952
= 11953 11979
= 11915 1
+ 10186 11712
+ 10186 11714
= 11983 1
+ 51 11712
+ 51 11714
= 11986 289
refl 11985
law 11988
subst 11987 11712 11589 11741 11989
= 11983 11745
refl 11982
law 11992
subst 11991 10186 51 10201 11993
subst 11984 11985 11859 11990 11994
spec 10208 11589 10209
subst 11981 11982 11859 11995 11996
refl 11951
law 11998
subst 11980 11912 11859 11997 11999
subst 11954 11955 11924 11978 12000
spec 3099 11859 11768
subst 11922 11951 11924 12001 12002
subst 11922 11924 11866 11949 12003
refl 11919
law 12005
subst 11921 11913 11866 12004 12006
+ 1 11916
= 11917 12008
refl 11914
law 12010
subst 12009 11912 11859 11997 12011
subst 11918 11919 11867 12007 12012
* 11861 1
+ 55 3097
= 12014 12015
spec 3100 289 3101
spec 12016 11859 12017
subst 11864 11914 11867 12013 12018
subst 11864 11867 11401 11911 12019
* 193 1
s 12021
* 11858 12022
* 11861 11391
= 12024 12014
= 11391 1
+ 11589 51
+ 11593 51
= 12028 1
+ 51 11385
+ 1 12030
spec 9537 11385 9539
+ 11385 51
+ 1 12033
+ 397 51
+ 5 12035
= 12036 8
= 11456 11793
spec 15 11385 1183
spec 12038 51 12039
refl 12034
law 12041
subst 12037 12033 12030 12040 12042
spec 11629 51 11630
subst 12029 12034 12031 12043 12044
subst 12029 12031 11859 12032 12045
s 11589
= 1 12028
+ 11589 0
s 12049
+ 11593 0
s 12051
= 12052 193
add0 11589
law 12054
refl 12050
law 12056
subst 12053 12049 11589 12055 12057
addS 11589 0
law 12059
subst 12029 12050 12047 12058 12060
refl 12027
law 12062
subst 12048 12027 12047 12061 12063
= 11391 193
= 11390 1
* 289 1
* 3096 5
= 12068 1
+ 55 11385
+ 218 397
= 12071 11793
refl 12070
law 12073
subst 12072 55 1 8635 12074
spec 3099 1 11768
subst 12069 12070 11589 12075 12076
= 11390 64
refl 12021
law 12079
subst 12078 193 289 10673 12080
subst 12066 12067 11589 12077 12081
refl 12022
law 12083
subst 12065 12021 11589 12082 12084
subst 12026 12047 12027 12064 12085
subst 12026 12027 11859 12046 12086
refl 12023
law 12088
subst 12025 12022 11859 12087 12089
* 1 11391
= 11392 12091
s 193
= 4965 1
+ 289 51
+ 3096 51
= 12096 1
+ 51 2929
+ 51 10623
= 12099 289
refl 12098
law 12101
subst 12100 2929 289 10656 12102
spec 10060 51 10651
subst 12097 12098 11858 12103 12104
s 289
= 1 12096
+ 289 0
s 12108
+ 3096 0
s 12110
= 12111 193
add0 289
law 12113
refl 12109
law 12115
subst 12112 12108 289 12114 12116
addS 289 0
law 12118
subst 12097 12109 12106 12117 12119
refl 12095
law 12121
subst 12107 12095 12106 12120 12122
= 4965 193
refl 12093
law 12125
subst 12124 193 289 10673 12126
subst 12094 12106 12095 12123 12127
subst 12094 12095 11858 12105 12128
* 12093 12022
refl 12130
law 12131
subst 12092 12093 11858 12129 12132
subst 11393 12023 11860 12090 12133
subst 11393 11860 11401 12020 12134
subst 11393 11401 11404 11857 12135
subst 11388 193 5 11389 12136
mp 11381 11382 12137
intro 12138
mp 11378 1183 12139
intro 12140
gen 12141
mp 196 11371 12142
intro 12143
dne 12144
intro 12145
gen 12146
mp 405 11369 12147
intro 12148
spec 198 1 1183
imp 302 1945
spec 189 0 1183
spec 12151 1 12152
mp 302 12153 1183
subst 1910 1 0 1183 2747
mp 1944 12154 12155
intro 12156
mp 192 12150 12157
intro 12158
gen 12159
mp 396 12149 12160
intro 12161
imp 383 89
all 12163
= 6674 17
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 673 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
* 193 5
spec 373 12175 1183
spec 12174 17 12176
imp 681 89
all 12178
imp 12179 89
spec 12178 1 1183
imp 6681 681
* 438 1
+ 12183 5
= 12184 569
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 4437 12189
imp 12190 89
imp 12191 4446
all 12192
= 376 576
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 242 12198
imp 12199 89
= 576 244
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 242 12205
imp 12206 89
imp 12200 12207
all 12208
all 12209
spec 387 112 1183
spec 12210 17 12211
spec 12193 5 12212
spec 12182 1 12213
mp 383 12214 1183
mp 251 12181 12215
intro 12216
mp 12180 1183 12217
intro 12218
gen 12219
mp 12164 12177 12220
intro 12221
dne 12222
gen 12223
gen 12224
gen 12225
mp 394 12162 12226
intro 12227
mp 382 1183 6820
intro 12229
dne 12230
mp 242 1183 12231
mp 380 1183 1183
intro 12233
intro 12234
mp 382 1183 12235
intro 12236
dne 12237
spec 521 1 1183
= 1 6833
subst 12240 376 127 1183 6841
subst 1555 376 244 6842 12241
mp 245 12239 12242
intro 12243
mp 523 1183 12244
intro 12245
gen 12246
mp 379 12238 12247
intro 12248
dne 12249
mp 248 12232 12250
intro 12251
intro 12252
gen 12253
gen 12254
gen 12255
gen 12256
mp 388 12228 12257
intro 12258
= 362 168
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 360 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 372 12269
all 12270
= 7 168
imp 12272 89
all 12273
imp 12274 89
+ 11372 5
= 12276 0
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 12275 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
ind 372
+ 58 0
= 12288 0
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 293 12293
imp 12294 89
spec 12284 0 1183
mp 293 1183 10588
* 193 0
+ 12298 0
= 12299 0
spec 12290 0 1183
* 6 0
+ 12302 0
= 12303 1
mul0 193
law 12305
add0 12298
law 12307
subst 12304 12298 0 12306 12308
mp 12300 12301 12309
intro 12310
mp 12292 12297 12311
intro 12312
mp 12295 12296 12313
intro 12314
mp 12286 12287 12315
+ 628 5
= 12317 356
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 9692 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
mp 366 1183 1183
intro 12328
intro 12329
mp 368 1183 12330
intro 12331
dne 12332
+ 6878 5
= 12334 618
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 9779 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
= 6 356
imp 12345 89
= 4659 618
imp 12347 89
all 12348
imp 12349 89
+ 628 168
= 12351 356
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 12350 12356
imp 12357 89
spec 12342 6 1183
imp 10622 89
= 4664 5
imp 12361 89
all 12362
imp 12363 89
imp 12360 12364
imp 1587 12365
spec 210 6 1183
spec 12366 356 12367
mp 6004 12368 1183
mp 12346 12369 1183
mp 12350 1183 12370
+ 361 6
= 12372 168
spec 12353 1 1183
+ 625 168
= 12375 1
s 362
s 6863
= 12378 193
refl 12377
law 12380
subst 12379 362 17 1183 12381
addS 361 5
law 12383
subst 12376 12377 168 12382 12384
mp 12373 12374 12385
intro 12386
mp 12355 12371 12387
intro 12388
mp 12358 12359 12389
intro 12390
mp 12344 1183 12391
intro 12392
+ 628 0
= 12394 356
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 7603 12399
imp 12400 89
spec 12342 0 1183
spec 293 112 1183
mp 7603 1183 12403
* 356 193
+ 12405 0
= 12406 168
spec 12396 193 1183
+ 7299 0
= 12409 1
+ 361 356
= 7145 1
+ 64 1
+ 64 168
= 12413 12414
= 1 618
= 1 168
refl 6
law 12418
subst 12417 6 356 1183 12419
refl 356
law 12421
subst 12416 356 6 12420 12422
+ 58 6
refl 12424
law 12425
subst 12415 6 356 12423 12426
subst 12412 12372 168 12385 12427
mulS 356 1
law 12429
add0 12405
law 12431
subst 12410 12405 12411 12430 12432
subst 12410 12411 168 12428 12433
mp 12407 12408 12434
intro 12435
mp 12398 12404 12436
intro 12437
mp 12401 12402 12438
intro 12439
mp 12344 1183 12440
intro 12441
mp 12346 12393 12442
intro 12443
dne 12444
mp 12344 1183 12445
intro 12446
gen 12447
mp 365 12333 12448
intro 12449
dne 12450
intro 12451
mp 368 1183 7036
intro 12453
dne 12454
mp 360 12452 12455
mp 12327 1183 12456
intro 12457
gen 12458
mp 371 1183 12459
intro 12460
dne 12461
intro 12462
gen 12463
mp 12271 12316 12464
gen 12465
mp 374 12259 12466
intro 12467
= 8 356
imp 12469 89
all 12470
imp 12471 89
imp 12472 341
imp 302 12473
all 12474
imp 12475 345
imp 12476 89
imp 12477 89
imp 302 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 353 12483
all 12484
= 8 0
imp 12486 89
all 12487
imp 12488 89
imp 12489 341
imp 302 12490
all 12491
imp 12492 200
imp 12493 89
imp 12494 89
imp 302 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
ind 353
= 59 168
imp 12502 89
all 12503
imp 12504 89
imp 12489 12505
imp 302 12506
all 12507
imp 102 89
imp 12508 12509
imp 12510 89
imp 12511 89
imp 293 12512
imp 12513 89
spec 12498 193 1183
= 289 0
imp 12516 89
all 12517
imp 12518 89
spec 181 0 1183
spec 2632 1 2633
spec 2631 0 12521
mp 302 12522 1183
mp 12489 12523 1183
mp 12519 12520 12524
intro 12525
dne 12526
intro 12527
intro 12528
gen 12529
mp 12508 1183 12530
mp 102 12531 6656
intro 12532
mp 12511 12297 12533
intro 12534
mp 12514 12515 12535
intro 12536
mp 12500 12501 12537
= 8 618
imp 12539 89
all 12540
imp 12541 89
imp 12542 341
imp 302 12543
all 12544
imp 692 89
imp 12545 12546
imp 12547 89
imp 12548 89
imp 302 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
* 5 168
= 289 12555
imp 12556 89
all 12557
imp 12558 89
* 17 356
= 59 12560
imp 12561 89
all 12562
imp 12563 89
imp 12472 12564
imp 302 12565
all 12566
= 113 12555
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 12567 12572
imp 12573 89
imp 12574 89
imp 12559 12575
imp 12576 89
spec 12552 11835 1183
= 289 168
imp 12579 89
all 12580
imp 12581 89
spec 308 6 2812
mp 302 12583 1183
spec 293 5 1183
mp 12582 12584 12585
mp 12559 1183 12586
imp 12417 89
= 70 112
imp 12589 89
all 12590
imp 12591 89
= 70 148
imp 12593 89
all 12594
imp 12595 89
imp 12592 12596
spec 322 1 1183
spec 321 5 12598
spec 12597 168 12599
imp 421 473
imp 302 12601
spec 12602 1 1183
mp 302 12603 1183
spec 324 17 9897
spec 209 168 7390
mp 12472 12606 1183
mp 12588 12607 1183
mp 360 12605 12608
mp 337 12604 12609
mp 341 12600 12610
mp 12564 1183 12611
intro 12612
= 64 12555
spec 12562 5 1183
= 3105 12560
subst 1910 1 168 1183 2747
* 1 356
= 361 12618
spec 66 168 1183
spec 12619 5 12620
subst 12616 168 1 12617 12621
mp 12614 12615 12622
intro 12623
mp 12564 1183 12624
intro 12625
mp 12588 12613 12626
intro 12627
dne 12628
intro 12629
intro 12630
gen 12631
mp 12567 1183 12632
= 8 12555
imp 12634 89
all 12635
imp 12636 89
spec 5790 1 5791
spec 7554 11835 12638
mp 121 12639 1183
spec 332 1 1183
spec 331 6 12641
mp 12582 12642 12585
mp 12637 12640 12643
mp 12571 12633 12644
intro 12645
mp 12574 12587 12646
intro 12647
mp 12577 12578 12648
intro 12649
intro 12650
mp 121 1183 1183
intro 12652
intro 12653
mp 346 1183 12654
intro 12655
dne 12656
mp 121 12651 12657
intro 12658
mp 344 1183 1183
intro 12660
intro 12661
mp 346 1183 12662
intro 12663
dne 12664
mp 344 12659 12665
intro 12666
mp 347 1183 1183
intro 12668
intro 12669
mp 349 1183 12670
intro 12671
dne 12672
mp 347 12667 12673
intro 12674
mp 349 1183 5961
intro 12676
dne 12677
mp 302 12675 12678
intro 12679
mp 350 12680 1183
mp 12554 1183 12681
intro 12682
gen 12683
mp 352 1183 12684
intro 12685
dne 12686
intro 12687
gen 12688
mp 12485 12538 12689
gen 12690
mp 355 12468 12691
intro 12692
+ 8084 1
= 12694 69
imp 12695 89
all 12696
imp 12697 89
= 25 8084
imp 12699 89
all 12700
imp 12701 89
= 113 8915
imp 12703 89
all 12704
imp 12705 89
+ 8915 1
= 12707 5
imp 12708 89
all 12709
imp 12710 89
imp 12711 121
imp 12706 12712
spec 7555 8081 7556
spec 12713 59 12714
= 5 8081
spec 1726 8081 1727
= 1 8084
refl 8081
law 12719
subst 12718 8081 5 8107 12720
mp 12716 12717 12721
mp 12702 12715 12722
= 12707 148
imp 12724 89
all 12725
imp 12726 89
imp 302 12727
imp 9714 12728
= 147 3150
imp 12730 89
all 12731
imp 12732 89
imp 108 12733
imp 7595 12734
all 12735
spec 2305 5 2306
spec 12736 51 12737
spec 12729 1 12738
mp 5996 12739 5998
mp 302 12740 1183
mp 12698 12723 12741
intro 12742
gen 12743
gen 12744
mp 333 12693 12745
intro 12746
+ 10625 1
= 12748 10623
imp 12749 89
all 12750
imp 12751 89
= 8795 18
imp 12753 89
all 12754
imp 12755 89
imp 12756 7552
all 12757
spec 166 5 1183
spec 12758 1 12759
spec 164 51 12760
= 169 10623
imp 12762 89
all 12763
imp 12764 89
= 12748 168
imp 12766 89
all 12767
imp 12768 89
+ 3108 1
= 12770 356
imp 12771 89
all 12772
imp 12773 89
= 12770 5
imp 12775 89
all 12776
imp 12777 89
imp 1587 12778
imp 12774 12779
+ 3113 1
= 12781 17
imp 12782 89
all 12783
imp 12784 89
= 12781 5
imp 12786 89
all 12787
imp 12788 89
imp 108 12789
imp 12785 12790
all 12791
spec 125 10623 1183
spec 12792 6 12793
spec 12780 2929 12794
= 10623 6
imp 10627 12778
spec 110 10623 1183
spec 12797 6 12798
subst 12417 6 3096 10644 12419
subst 10627 3096 6 12800 10624
mp 12796 12799 12801
mp 12769 12795 12802
= 7 10623
imp 12804 89
all 12805
imp 12806 89
= 722 168
imp 12808 89
all 12809
imp 12810 89
imp 186 1587
imp 12811 12812
spec 1759 193 1760
spec 12813 2929 12814
mp 173 12815 1183
= 193 2929
imp 10654 186
spec 110 193 1183
spec 12818 2929 12819
subst 10657 2929 289 10656 10671
subst 10654 289 2929 12821 10673
mp 12817 12820 12822
mp 12807 12816 12823
mp 12765 12803 12824
mp 12752 12761 12825
intro 12826
gen 12827
gen 12828
mp 326 12747 12829
intro 12830
= 2931 406
imp 12832 89
all 12833
imp 12834 89
* 112 64
= 12836 69
spec 12833 64 1183
* 127 8728
= 12839 1
* 311 5
* 3150 17
= 12842 3105
refl 12841
law 12844
subst 12843 311 17 1183 12845
= 1 12842
spec 9411 1 9412
spec 8960 5 12848
subst 12847 12841 12836 12849 12845
subst 12840 12841 69 12846 12850
mp 12837 12838 12851
intro 12852
mp 12835 1183 12853
intro 12854
gen 12855
mp 314 1183 12856
intro 12857
dne 12858
intro 12859
gen 12860
gen 12861
gen 12862
mp 323 12831 12863
intro 12864
+ 10186 1
= 12866 69
imp 12867 89
all 12868
imp 12869 89
= 289 10186
imp 12871 89
all 12872
imp 12873 89
= 12866 5
imp 12875 89
all 12876
imp 12877 89
imp 12878 302
imp 12874 12879
spec 2632 10186 2633
spec 12880 59 12881
= 51 10186
imp 3281 302
spec 110 51 1183
spec 12884 10186 12885
= 1 10186
refl 10186
law 12888
subst 12887 10186 51 10201 12889
mp 12883 12886 12890
mp 12874 12882 12891
= 12866 148
imp 12893 89
all 12894
imp 12895 89
imp 302 12896
imp 550 12897
= 7614 3150
imp 12899 89
all 12900
imp 12901 89
imp 108 12902
imp 417 12903
all 12904
spec 7629 5 7630
spec 12905 51 12906
spec 12898 1 12907
mp 298 12908 1183
mp 302 12909 1183
mp 12870 12892 12910
intro 12911
intro 12912
gen 12913
gen 12914
mp 310 12865 12915
intro 12916
spec 2640 1 2641
mp 97 12918 9674
gen 12919
mp 294 12917 12920
intro 12921
= 51 225
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 223 12927
imp 12928 89
= 51 244
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 242 12934
imp 12935 89
s 9199
+ 12937 1
= 12938 258
imp 12939 89
all 12940
imp 12941 89
+ 263 9199
= 51 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12942 12948
imp 12949 89
imp 12936 12950
imp 236 12951
all 12952
all 12953
imp 12929 89
imp 12954 12955
imp 12956 89
imp 12957 89
imp 12929 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
spec 285 51 1183
s 10186
= 217 12965
imp 12966 89
all 12967
imp 12968 89
* 1 12965
+ 12970 51
= 51 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 12969 12976
imp 12977 89
* 168 51
s 12979
= 7 12980
imp 12981 89
all 12982
imp 12983 89
* 1 12980
+ 12985 5
= 51 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12984 12991
imp 12992 89
+ 2940 1
* 256 51
s 12995
= 12994 12996
imp 12997 89
all 12998
imp 12999 89
* 1 12996
+ 13001 2918
= 51 13002
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 13000 13007
imp 13008 89
imp 12993 13009
imp 236 13010
all 13011
all 13012
imp 12978 89
imp 13013 13014
imp 13015 89
imp 13016 89
imp 12978 13017
imp 13018 89
spec 12961 51 1183
+ 216 0
= 13021 12965
spec 12967 0 1183
= 13021 1
+ 51 51
= 1 12965
= 12965 1
= 1 13025
= 13025 1
+ 51 0
s 13030
= 13031 193
add0 51
law 13033
refl 13031
law 13035
subst 13032 13030 51 13034 13036
addS 51 0
law 13038
subst 13029 13031 216 13037 13039
refl 13025
law 13041
subst 13028 13025 216 13040 13042
= 12965 193
refl 12965
law 13045
subst 13044 10186 51 10201 13046
subst 13027 216 13025 13043 13047
subst 13026 12965 13025 13048 13046
+ 13025 0
add0 13025
law 13051
= 13021 10659
refl 13021
law 13054
subst 13053 216 13025 13043 13055
subst 13024 13050 13025 13052 13056
subst 13024 13025 12965 13049 13057
mp 13022 13023 13058
intro 13059
mp 12969 1183 13060
* 0 12965
+ 13062 51
= 51 13063
spec 12973 0 1183
= 1 13063
= 13063 1
+ 0 51
spec 3 51 1183
= 13063 2929
= 13062 1
* 0 13025
spec 49 13025 1183
= 13062 48
refl 13062
law 13075
subst 13074 12965 13025 13048 13076
subst 13071 13072 0 13073 13077
refl 13063
law 13079
subst 13070 13062 0 13078 13080
subst 13067 13068 51 13069 13081
subst 13066 13063 51 13082 13080
mp 13064 13065 13083
intro 13084
mp 12975 13061 13085
intro 13086
mp 12978 1183 13087
mp 13013 1183 6055
mp 12978 13089 13087
intro 13090
mp 13016 13088 13091
intro 13092
mp 13019 13020 13093
intro 13094
mp 12963 12964 13095
intro 13096
gen 13097
mp 288 12922 13098
intro 13099
spec 4946 1 4947
mp 108 13101 1183
mp 187 13102 1183
mp 186 1762 13103
mp 204 13104 1183
mp 1747 1748 13105
intro 13106
dne 13107
intro 13108
intro 13109
gen 13110
gen 13111
mp 215 13100 13112
intro 13113
mp 192 12150 1183
spec 1083 1 1183
+ 618 5
= 13117 1
= 1 133
refl 135
law 13120
subst 13119 135 17 1183 13121
subst 3605 17 135 13122 3607
= 13117 128
+ 51 5797
+ 112 193
+ 127 6
= 1 13127
= 13127 1
+ 112 289
+ 127 3096
= 13131 1
+ 51 113
+ 51 5616
= 13134 289
spec 3110 1 3111
refl 13133
law 13137
subst 13135 113 5797 13136 13138
+ 127 289
+ 51 128
= 13140 13141
spec 8485 51 8486
spec 13142 1 13143
subst 13132 13133 13125 13139 13144
= 13127 128
refl 13126
law 13147
subst 13146 193 289 10673 13148
subst 13129 13130 13125 13145 13149
subst 13128 13126 13125 13150 13148
+ 3071 1
+ 3073 5
= 13153 1
+ 3073 1
= 13155 13141
spec 10061 112 10062
spec 13156 1 13157
subst 13154 13133 13125 13139 13158
= 13117 13
refl 722
law 13161
subst 13160 356 3071 3132 13162
subst 13118 13152 13125 13159 13163
subst 13118 13125 13126 13151 13164
subst 13124 193 5 11389 13165
subst 13118 135 17 13123 13166
mp 1580 13116 13167
intro 13168
mp 1085 1183 13169
intro 13170
gen 13171
mp 196 13115 13172
intro 13173
dne 13174
mp 1583 1183 13175
intro 13176
= 112 113
= 1 3116
refl 10630
law 13180
subst 13179 10630 17 11038 13181
subst 13178 0 1 12155 13182
subst 3697 25 5 1183 13183
mp 37 1183 13184
intro 13185
dne 13186
mp 1583 1183 13187
intro 13188
mp 192 13177 13189
intro 13190
dne 13191
mp 1583 1183 13192
intro 13193
gen 13194
mp 107 1183 13195
intro 13196
dne 13197
intro 13198
intro 13199
gen 13200
gen 13201
mp 211 13114 13202
intro 13203
= 8 168
imp 13205 89
all 13206
imp 13207 89
imp 894 13208
all 13209
imp 206 13210
all 13211
imp 97 89
imp 13213 12489
all 13214
ind 206
mp 97 1183 9674
intro 13217
dne 13218
intro 13219
gen 13220
mp 13215 13216 13221
= 25 356
imp 13223 89
all 13224
imp 13225 89
spec 175 1 1183
spec 174 17 13227
imp 12546 421
spec 13229 1 1183
= 619 6
imp 13231 89
all 13232
imp 13233 89
imp 692 13234
spec 175 17 1183
spec 13235 1 13236
mp 121 13237 1183
subst 1756 193 5 11389 13238
mp 1583 1183 13239
intro 13240
mp 345 13230 13241
mp 337 13228 13242
subst 12542 193 5 11389 13243
mp 13226 1183 13244
intro 13245
gen 13246
mp 196 13115 13247
intro 13248
dne 13249
mp 13208 1183 13250
intro 13251
spec 97 6 1183
subst 12472 0 1 12155 13253
mp 13208 1183 13254
intro 13255
mp 192 13252 13256
intro 13257
dne 13258
intro 13259
gen 13260
intro 13261
gen 13262
mp 13212 13222 13263
mp 207 13204 13264
intro 13265
= 193 0
imp 13267 89
= 6 193
imp 13269 89
all 13270
imp 13271 89
imp 13268 13272
imp 198 13273
all 13274
= 0 0
imp 13276 89
= 0 193
imp 13278 89
all 13279
imp 13280 89
imp 13277 13281
ind 198
mp 13276 1183 1953
intro 13284
dne 13285
intro 13286
mp 13282 13283 13287
= 193 193
spec 13270 1 1183
refl 193
law 13291
mp 13289 13290 13292
intro 13293
intro 13294
intro 13295
gen 13296
mp 13275 13288 13297
mp 199 13266 13298
intro 13299
mp 186 1762 1183
mp 204 13301 1917
mp 1747 1748 13302
intro 13303
intro 13304
gen 13305
gen 13306
mp 190 13300 13307
intro 13308
nz 1
law 13310
+ 5 193
= 13312 10628
+ 1 6
= 13314 10659
= 6 0
imp 13315 13316
+ 1 168
= 13318 13
= 168 5
imp 13319 13320
all 13321
spec 46 193 1183
spec 13322 0 13323
spec 13317 5 13324
+ 17 6
= 13326 1
= 1 10630
refl 10628
law 13329
subst 13328 10628 5 10634 13330
subst 10606 5 10628 13331 1183
+ 17 3096
= 13333 1
+ 17 289
= 13335 10616
spec 8329 51 8330
spec 13336 1 13337
subst 13334 9536 10603 10614 13338
= 13326 25
refl 13312
law 13341
subst 13340 193 289 10673 13342
subst 13327 9535 10603 13339 13343
subst 13327 10603 7 10649 13344
subst 13327 7 10628 13332 13345
mp 13313 13325 13346
mp 13267 13311 13347
mp 89 1183 13348
intro 13349
gen 13350
mp 179 1183 13351
intro 13352
dne 13353
intro 13354
gen 13355
mp 182 13309 13356
intro 13357
spec 12809 1 1183
+ 356 5
= 13360 193
= 1 135
refl 25
law 13363
subst 13362 25 5 1183 13364
subst 1913 5 25 13365 1915
= 13360 1
+ 51 42
s 25
s 135
= 1 13370
= 13370 1
+ 42 51
+ 5 112
+ 13374 51
= 13375 1
+ 1 10607
spec 9537 17 9539
+ 1 10625
+ 5 3108
= 13380 8
refl 13379
law 13382
subst 13381 10625 10607 11033 13383
+ 13374 1
= 13385 8327
spec 22 17 8030
spec 13386 51 13387
subst 13376 13379 13377 13384 13388
subst 13376 13377 13368 13378 13389
s 42
= 1 13375
+ 42 0
s 13393
+ 13374 0
s 13395
= 13396 193
add0 42
law 13398
refl 13394
law 13400
subst 13397 13393 42 13399 13401
addS 42 0
law 13403
subst 13376 13394 13391 13402 13404
refl 13373
law 13406
subst 13392 13373 13391 13405 13407
= 13370 193
spec 5798 1 5799
refl 13369
law 13411
subst 13409 25 42 13410 13412
subst 13372 13391 13373 13408 13413
subst 13372 13373 13368 13390 13414
subst 13371 13369 13368 13415 13412
+ 3071 5
= 13417 1
+ 51 135
= 13419 289
refl 10616
law 13421
subst 13420 25 42 13410 13422
= 13152 13133
spec 10061 17 10062
spec 13424 1 13425
subst 13418 10616 13368 13423 13426
= 13360 13
refl 169
law 13429
subst 13428 168 10607 11048 13430
subst 13367 10615 13368 13427 13431
subst 13367 13368 13369 13416 13432
subst 13361 25 5 13366 13433
mp 170 13359 13434
intro 13435
mp 12811 1183 13436
intro 13437
gen 13438
mp 107 1183 13439
intro 13440
dne 13441
intro 13442
gen 13443
gen 13444
mp 176 13358 13445
intro 13446
spec 130 1 1183
+ 113 5
= 13449 18
= 8795 113
= 5616 112
imp 13451 13452
= 5497 8
= 5496 5
imp 13454 13455
all 13456
spec 40 113 1183
spec 13457 17 13458
spec 13453 5 13459
+ 5616 17
= 13461 1
+ 1 13374
+ 133 5
= 1 13464
= 13464 1
+ 17 127
+ 13467 5
= 13468 1
+ 5 5797
spec 32 112 8345
+ 17 5616
= 13472 25
refl 8327
law 13474
subst 13473 113 5797 13136 13475
+ 13467 1
+ 17 128
= 13477 13478
spec 7988 112 7989
spec 13479 1 13480
subst 13469 8327 13470 13476 13481
subst 13469 13470 13463 13471 13482
= 13464 13
spec 3110 5 3111
refl 159
law 13486
subst 13484 135 13374 13485 13487
subst 13466 13385 13463 13483 13488
subst 13465 159 13463 13489 13487
+ 5797 5
+ 5 127
+ 13492 17
= 13493 1
+ 1 135
+ 5 133
= 13496 8
refl 13495
law 13498
subst 13497 135 13374 13485 13499
+ 13492 1
= 13501 8494
spec 22 112 8030
spec 13502 5 13503
subst 13494 13495 13463 13500 13504
= 13461 42
refl 13449
law 13507
subst 13506 113 5797 13136 13508
subst 13462 13491 13463 13505 13509
subst 13462 13463 159 13490 13510
subst 13462 159 18 1183 13511
mp 13450 13460 13512
mp 114 13448 13513
intro 13514
mp 132 1183 13515
intro 13516
gen 13517
mp 162 1183 13518
intro 13519
dne 13520
intro 13521
gen 13522
gen 13523
gen 13524
mp 167 13447 13525
intro 13526
= 3012 146
imp 13528 89
all 13529
imp 13530 89
= 3024 2851
imp 13532 89
all 13533
imp 13534 89
+ 2918 2931
+ 2851 13536
= 13537 146
spec 13533 13536 1183
+ 2923 64
+ 2870 13540
= 13541 972
= 1 7875
refl 532
law 13544
subst 13543 532 127 1183 13545
subst 2202 127 532 13546 2204
* 7875 5
+ 2923 13548
+ 2870 13549
* 7875 1
= 13550 13551
= 1 5616
refl 113
law 13554
subst 13553 113 17 1183 13555
subst 3605 17 113 13556 3607
= 13550 1
+ 2918 854
+ 2791 13559
+ 64 13560
* 532 113
* 7875 5616
= 1 13563
= 13563 1
+ 5 252
* 13566 5797
+ 17 569
* 13568 13492
= 13569 1
+ 64 2918
+ 2791 854
+ 13571 13572
+ 8728 2923
+ 984 4380
+ 13574 13575
= 13576 1
+ 2918 13572
+ 64 13578
+ 2923 13575
+ 8728 13580
= 13581 8746
+ 2923 3494
+ 984 2924
= 13583 13584
spec 11091 2791 11092
spec 13585 854 13586
refl 13579
law 13588
subst 13582 13578 13560 13587 13589
+ 13574 1
+ 8728 2924
= 13591 13592
spec 8862 2918 8863
spec 13593 13572 13594
subst 13577 13579 13561 13590 13595
* 5 5797
* 252 5797
+ 13597 13598
* 17 13492
* 569 13492
+ 13600 13601
= 13602 1
+ 13571 13598
+ 13574 13601
= 13605 13591
= 13601 1
+ 8245 2851
+ 8553 2870
= 13609 1
+ 2791 2851
+ 984 2870
= 13612 3494
spec 8559 112 8560
refl 13611
law 13615
subst 13613 2851 854 13614 13616
+ 1 2870
= 13609 13618
refl 13608
law 13620
subst 13619 8245 2791 8561 13621
subst 13610 13611 13572 13617 13622
* 569 8
+ 8553 2533
= 13624 13625
* 576 8
+ 2535 2512
= 13627 13628
all 13629
spec 74 252 1183
spec 13630 1 13631
spec 13626 112 13632
subst 13607 13608 13572 13623 13633
refl 13604
law 13635
subst 13606 13598 13572 13634 13636
+ 1 13601
= 13602 13638
= 13600 1
+ 59 2918
+ 69 2923
= 13642 2925
refl 13641
law 13644
subst 13643 59 64 10106 13645
spec 8098 1 8099
spec 72 112 13647
subst 13640 13641 13571 13646 13648
refl 13599
law 13650
subst 13639 13597 13571 13649 13651
subst 13603 13604 13573 13637 13652
* 13568 1
+ 70 2533
= 13654 13655
* 135 1
+ 311 59
= 13657 13658
all 13659
spec 80 5 1183
spec 13660 252 13661
spec 13656 5797 13662
subst 13570 13599 13573 13653 13663
subst 13570 13573 13561 13596 13664
* 13566 113
* 13568 5616
= 13667 13654
refl 13666
law 13669
subst 13668 113 5797 13136 13670
* 1 5616
= 13563 13672
spec 8192 5 8193
refl 13562
law 13675
subst 13673 532 13566 13674 13676
subst 13565 13666 13567 13671 13677
subst 13565 13567 13561 13665 13678
subst 13564 13562 13561 13679 13676
+ 2791 2918
+ 64 13681
+ 854 13682
+ 984 2923
+ 8728 13684
+ 4380 13685
= 13686 1
+ 854 13681
+ 64 13688
+ 4380 13684
+ 8728 13690
= 13691 8746
= 13690 1
+ 854 2918
+ 2791 13694
+ 4380 2923
+ 984 13696
= 13697 3494
+ 4380 1
+ 1 4380
= 13699 13700
spec 15 854 1183
spec 13701 2918 13702
refl 13695
law 13704
subst 13698 13694 13559 13703 13705
+ 4380 3494
+ 984 13699
= 13707 13708
+ 4407 8
+ 4407 1
+ 5 13711
= 13710 13712
all 13713
spec 34 854 1183
spec 13714 2791 13715
spec 13709 2918 13716
subst 13693 13695 13560 13706 13717
refl 13689
law 13719
subst 13692 13688 13560 13718 13720
+ 4380 8746
+ 8728 13699
= 13722 13723
spec 13714 64 13715
spec 13724 13681 13725
subst 13687 13689 13561 13721 13726
* 532 1
+ 2918 13728
+ 854 13729
+ 4380 13549
= 13731 13699
= 13549 1
+ 64 2791
+ 2918 13734
+ 8728 984
+ 2923 13736
= 13737 1
+ 2918 2791
+ 64 13739
+ 2923 984
+ 8728 13741
= 13742 8746
spec 2926 2791 2927
refl 13740
law 13745
subst 13743 13739 13681 13744 13746
+ 2923 8746
= 13748 13592
spec 11091 64 11092
spec 13749 2791 13750
subst 13738 13740 13682 13747 13751
= 13549 2924
= 13548 1
* 13566 1
* 13568 5
= 13756 1
+ 59 8245
+ 69 8553
= 13759 1
+ 64 8245
+ 8728 8553
= 13762 8746
refl 13761
law 13764
subst 13763 8245 2791 8561 13765
= 13759 8565
refl 13758
law 13768
subst 13767 59 64 10106 13769
subst 13760 13761 13734 13766 13770
spec 13656 1 13662
subst 13757 13758 13734 13771 13772
= 13548 64
refl 13728
law 13775
subst 13774 532 13566 13674 13776
subst 13754 13755 13734 13773 13777
refl 13729
law 13779
subst 13753 13728 13734 13778 13780
subst 13733 13735 13682 13752 13781
refl 13730
law 13783
subst 13732 13729 13682 13782 13784
+ 1 13549
= 13550 13786
+ 2851 13729
refl 13788
law 13789
subst 13787 2851 854 13614 13790
subst 13558 13730 13683 13785 13791
subst 13558 13683 13561 13727 13792
subst 13558 13561 13562 13680 13793
subst 13552 113 17 13557 13794
subst 13542 532 127 13547 13795
mp 13538 13539 13796
intro 13797
mp 13535 1183 13798
intro 13799
gen 13800
mp 116 1183 13801
intro 13802
dne 13803
mp 13531 1183 13804
intro 13805
gen 13806
mp 131 1183 13807
intro 13808
dne 13809
intro 13810
intro 13811
gen 13812
gen 13813
gen 13814
gen 13815
mp 158 13527 13816
intro 13817
+ 252 112
+ 13819 1
= 13820 133
imp 13821 89
all 13822
imp 13823 89
+ 569 127
+ 13825 1
= 13826 13819
imp 13827 89
all 13828
imp 13829 89
+ 13819 8
= 13831 133
spec 13828 8 1183
+ 13825 18
= 13834 5797
+ 7875 1
= 13834 13836
= 13834 1
+ 112 252
+ 5 13839
+ 1 13840
+ 532 113
+ 7875 5616
= 1 13843
= 13843 1
+ 13566 5797
+ 13568 13492
= 13847 1
+ 1 13839
+ 5 13849
spec 32 13839 8345
+ 252 5797
+ 5 13852
+ 569 13492
+ 17 13854
= 13855 25
= 13854 1
+ 1 13819
+ 5 13825
= 13859 8
spec 8192 112 8193
refl 13858
law 13862
subst 13860 13819 13839 13861 13863
+ 569 8
+ 5 1546
= 13865 13866
+ 576 8
+ 5 3529
= 13868 13869
all 13870
spec 34 252 1183
spec 13871 1 13872
spec 13867 112 13873
subst 13857 13858 13849 13864 13874
refl 13853
law 13876
subst 13856 13852 13849 13875 13877
+ 13568 1
+ 17 1546
= 13879 13880
spec 7988 252 7989
spec 13881 5797 13882
subst 13848 13853 13850 13878 13883
subst 13848 13850 13841 13851 13884
+ 13566 113
+ 13568 5616
= 13887 13879
refl 13886
law 13889
subst 13888 113 5797 13136 13890
+ 1 5616
= 13843 13892
refl 13842
law 13894
subst 13893 532 13566 13674 13895
subst 13845 13886 13846 13891 13896
subst 13845 13846 13841 13885 13897
subst 13844 13842 13841 13898 13895
+ 13839 13
+ 127 569
+ 13901 8039
= 13902 1
+ 1 13566
+ 112 13904
+ 5 13568
+ 127 13906
= 13907 1
+ 112 13566
+ 1 13909
+ 127 13568
+ 5 13911
= 13912 8
+ 127 25
= 13914 13478
spec 8485 5 8486
spec 13915 252 13916
refl 13910
law 13918
subst 13913 13909 13840 13917 13919
spec 8495 13566 8496
subst 13908 13910 13841 13920 13921
+ 252 13
+ 112 13923
+ 569 8039
+ 127 13925
= 13926 128
= 13925 1
+ 1 532
+ 5 7875
= 13930 8
refl 13929
law 13932
subst 13931 532 13566 13674 13933
spec 13867 5 13873
subst 13928 13929 13904 13934 13935
refl 13924
law 13937
subst 13927 13923 13904 13936 13938
+ 13901 1
+ 127 1546
= 13940 13941
+ 532 1
= 13943 8482
all 13944
spec 23 112 1183
spec 13945 252 13946
spec 13942 13 13947
subst 13903 13924 13905 13939 13948
subst 13903 13905 13841 13922 13949
+ 13839 8
+ 13901 18
= 13952 13940
refl 13951
law 13954
subst 13953 8 13 8287 13955
+ 1 18
= 13834 13957
refl 13831
law 13959
subst 13958 13819 13839 13861 13960
subst 13838 13951 13900 13956 13961
subst 13838 13900 13841 13950 13962
subst 13838 13841 13842 13899 13963
subst 13837 113 17 13557 13964
subst 13835 532 127 13547 13965
mp 13832 13833 13966
intro 13967
mp 13830 1183 13968
intro 13969
gen 13970
mp 116 1183 13971
intro 13972
dne 13973
mp 13824 1183 13974
intro 13975
gen 13976
mp 131 1183 13977
intro 13978
dne 13979
intro 13980
intro 13981
gen 13982
gen 13983
gen 13984
gen 13985
mp 145 13818 13986
intro 13987
= 8493 17
spec 2293 8 1183
+ 252 18
= 13991 1
= 13991 13
= 1 5496
subst 13994 5616 112 1183 5623
subst 2213 112 5616 13995 2215
+ 1 13492
+ 5496 5
= 1 13998
= 13998 1
+ 5794 5
= 14001 1
+ 5 3109
spec 32 127 8345
+ 17 532
= 14005 25
spec 8254 1 8255
refl 8494
law 14008
subst 14006 128 3109 14007 14009
+ 5794 1
+ 17 1541
= 14011 14012
spec 7988 127 7989
spec 14013 1 14014
subst 14002 8494 14003 14010 14015
subst 14002 14003 13997 14004 14016
= 13998 13
spec 8254 5 8255
refl 8795
law 14020
subst 14018 5616 13492 14019 14021
subst 14000 13501 13997 14017 14022
subst 13999 8795 13997 14023 14021
+ 127 13
+ 252 8039
= 14026 1
+ 5 5496
= 14028 8
refl 13892
law 14030
subst 14029 5616 13492 14019 14031
all 13867
spec 34 127 1183
spec 14033 1 14034
spec 8484 5 14035
subst 14027 13892 13997 14032 14036
= 13991 1541
refl 8493
law 14039
subst 14038 8 13 8287 14040
subst 13992 14025 13997 14037 14041
subst 13992 13997 8795 14024 14042
subst 13993 5616 112 13996 14043
subst 13992 113 17 13557 14044
mp 13989 13990 14045
intro 14046
mp 2295 1183 14047
intro 14048
gen 14049
mp 116 1183 14050
intro 14051
dne 14052
mp 7552 1183 14053
intro 14054
gen 14055
mp 116 1183 14056
intro 14057
dne 14058
intro 14059
intro 14060
gen 14061
gen 14062
gen 14063
mp 126 13988 14064
intro 14065
= 10628 1
spec 106 0 1183
= 10630 1
subst 14069 5 1 1183 10634
mp 14067 14068 14070
intro 14071
intro 14072
gen 14073
gen 14074
mp 111 14066 14075
intro 14076
= 2929 193
spec 100 51 1183
= 1 6
subst 14080 193 289 10673 13292
subst 10658 289 193 14081 10656
mp 14078 14079 14082
intro 14083
gen 14084
mp 103 14077 14085
intro 14086
spec 95 1 1183
spec 3 1 1183
mp 3 14088 14089
intro 14090
gen 14091
mp 98 14087 14092
intro 14093
= 10659 1
spec 90 0 1183
mp 14095 14096 10663
intro 14097
gen 14098
mp 93 14094 14099
intro 14100
* 69 193
* 5 193
* 17 14103
= 14102 14104
imp 84 14105
all 14106
* 59 0
* 1 0
* 5 14109
= 14108 14110
ind 84
* 69 0
= 14113 1
* 5 0
* 17 0
= 14116 70
= 1 14115
mul0 1
law 14119
refl 14109
law 14121
subst 14118 14109 0 14120 14122
refl 14115
law 14124
subst 14117 0 14109 14123 14125
= 1 14116
mul0 5
law 14128
subst 14127 14115 0 14129 14125
subst 1944 14115 14110 14126 14130
mul0 59
law 14132
subst 14114 0 14110 14131 14133
mp 14111 14112 14134
* 406 6
= 14136 1
+ 82 69
* 406 5
+ 14139 406
= 14140 1
+ 83 69
+ 11311 406
= 14143 1
+ 59 5
* 17 14145
+ 69 17
* 112 14147
= 14148 311
* 17 6
= 1 14150
mulS 5 1
law 14152
refl 14103
law 14154
subst 14151 14103 14145 14153 14155
refl 14146
law 14157
subst 14149 14145 14103 14156 14158
= 1 14148
+ 69 1
* 112 14161
+ 11311 311
= 14162 14163
spec 8928 59 8929
spec 14164 5 14165
subst 14160 14146 14142 14166 14158
subst 14144 14146 14104 14159 14167
= 14140 10408
refl 14138
law 14170
subst 14169 82 83 1183 14171
subst 14141 14142 14104 14168 14172
mulS 69 1
law 14174
subst 14137 14138 14104 14173 14175
intro 14176
gen 14177
mp 14107 14135 14178
gen 14179
gen 14180
mp 87 14101 14181
intro 14182
+ 112 17
* 14184 5
= 14185 1
* 1 18
* 5 14184
= 14188 1
+ 3105 64
+ 2918 8728
= 14191 1
+ 70 64
+ 148 8728
+ 148 1
= 14194 14195
spec 66 1 1183
spec 65 5 14197
refl 14193
law 14199
subst 14196 64 59 14198 14200
+ 1 8728
= 14191 14202
spec 65 17 14197
refl 14190
law 14205
subst 14203 3105 70 14204 14206
subst 14192 14193 77 14201 14207
* 5 113
+ 2918 59
= 14209 14210
spec 73 17 8135
spec 14211 5 14212
subst 14189 14190 77 14208 14213
* 14184 1
* 1 14184
= 14215 14216
spec 66 18 1183
spec 14217 1 14218
subst 14186 14187 77 14214 14219
gen 14220
gen 14221
gen 14222
mp 81 14183 14223
intro 14224
* 17 13312
* 17 193
+ 69 14227
= 14226 14228
imp 72 14229
all 14230
* 5 10659
+ 59 14115
= 14232 14233
ind 72
* 17 10628
= 14236 1
= 69 1
+ 59 0
+ 69 0
= 14240 14161
refl 14239
law 14242
subst 14241 0 14115 14130 14243
= 1 14240
add0 59
law 14246
subst 14245 14239 59 14247 14243
subst 14238 14239 14233 14244 14248
= 14236 70
refl 14232
law 14251
subst 14250 10659 1 10663 14252
subst 14237 59 14233 14249 14253
mp 14234 14235 14254
* 112 13326
= 14256 1
* 17 9
s 18
* 112 14259
= 14260 1
+ 68 17
* 112 18
+ 14263 112
= 14264 1
+ 71 17
+ 406 148
+ 14267 112
= 14268 1
+ 70 17
+ 69 14270
+ 148 112
+ 406 14272
+ 406 1
= 14273 14274
* 112 6
= 1 14276
mulS 17 1
law 14278
refl 14227
law 14280
subst 14277 14227 14270 14279 14281
refl 14271
law 14283
subst 14275 14270 14227 14282 14284
+ 14267 1
+ 406 14195
= 14286 14287
+ 8700 5
+ 14289 1
+ 8700 8
= 14290 14291
all 14292
spec 23 69 1183
spec 14293 70 14294
spec 14288 17 14295
subst 14269 14271 14228 14285 14296
= 14264 5797
refl 14262
law 14299
subst 14298 68 71 1183 14300
subst 14265 14266 14228 14297 14301
mulS 17 8
law 14303
subst 14261 14262 14228 14302 14304
= 14256 311
addS 5 1
law 14307
refl 14226
law 14309
subst 14306 13312 9 14308 14310
subst 14257 14258 14228 14305 14311
intro 14312
gen 14313
mp 14231 14255 14314
gen 14315
gen 14316
mp 75 14225 14317
intro 14318
= 14103 12175
imp 65 14320
all 14321
= 14109 48
ind 65
= 14115 1
* 0 5
= 1 14326
spec 49 1 1183
refl 48
law 14329
subst 14327 48 0 14328 14330
subst 14325 0 48 14331 14120
mp 14323 14324 14332
= 14150 1
= 14147 1
+ 64 5
* 6 17
= 1 14337
spec 62 1 1183
spec 61 5 14339
refl 12175
law 14341
subst 14338 12175 14336 14340 14342
= 14147 42
refl 14145
law 14345
subst 14344 59 64 1183 14346
subst 14335 14336 12175 14343 14347
subst 14334 14145 12175 14348 14153
intro 14349
gen 14350
mp 14322 14333 14351
gen 14352
mp 67 14319 14353
intro 14354
* 6 193
+ 14103 193
= 14356 14357
imp 61 14358
all 14359
+ 14109 0
= 12298 14361
ind 61
= 12302 1
+ 14115 0
= 1 14365
add0 14109
law 14367
refl 14361
law 14369
subst 14366 14361 14109 14368 14370
subst 1944 14109 14361 14371 14123
subst 14364 0 14361 14372 12306
mp 14362 14363 14373
* 168 6
= 14375 1
+ 10880 168
= 14377 1
+ 60 6
+ 69 5
+ 14380 168
= 14381 1
+ 60 5
s 14383
+ 14380 17
s 14385
= 14386 1
+ 14145 1
s 14388
+ 14147 5
s 14390
= 14391 1
+ 14145 193
+ 14147 6
= 14394 13314
refl 14393
law 14396
subst 14395 14145 14103 14156 14397
= 1 14394
addS 14145 1
law 14400
subst 14399 14393 14389 14401 14397
subst 14392 14393 14357 14398 14402
= 14386 193
+ 14380 1
+ 14161 5
= 14405 14406
+ 502 1
+ 14274 5
= 14408 14409
all 14410
spec 29 59 1183
spec 14411 1 14412
spec 14407 5 14413
refl 14384
law 14415
subst 14404 14383 14388 14414 14416
subst 14387 14389 14357 14403 14417
addS 60 5
law 14419
subst 14382 14384 14357 14418 14420
= 14377 13318
subst 14422 58 60 1183 12426
subst 14378 14379 14357 14421 14423
mulS 6 1
law 14425
subst 14376 12424 14357 14424 14426
intro 14427
gen 14428
mp 14360 14374 14429
gen 14430
mp 63 14355 14431
intro 14432
* 51 193
= 14434 193
imp 56 14435
all 14436
* 51 0
= 14438 0
ind 56
mul0 51
law 14441
mp 14439 14440 14442
* 51 6
= 14444 1
+ 55 51
+ 218 51
= 14447 1
+ 55 0
s 14449
+ 218 0
s 14451
= 14452 1
s 55
= 219 193
refl 14454
law 14456
subst 14455 55 1 1183 14457
= 14452 193
add0 55
law 14460
refl 14450
law 14462
subst 14459 14449 55 14461 14463
subst 14453 14454 193 14458 14464
addS 55 0
law 14466
subst 14448 14450 193 14465 14467
mulS 51 1
law 14469
subst 14445 14446 193 14468 14470
intro 14471
gen 14472
mp 14437 14443 14473
mp 57 14433 14474
intro 14475
= 8081 1
+ 14109 1
+ 14115 5
= 14479 1
= 14479 13
refl 14478
law 14482
subst 14481 14109 0 14120 14483
subst 14480 2 1 14089 14484
mulS 1 0
law 14486
subst 14477 14478 1 14485 14487
gen 14488
mp 54 14476 14489
intro 14490
* 0 193
= 14492 0
imp 49 14493
all 14494
* 0 0
= 14496 0
ind 49
mul0 0
law 14499
mp 14497 14498 14500
* 0 6
= 14502 1
+ 48 0
+ 14326 0
= 14505 1
add0 48
law 14507
subst 14506 48 0 1183 14508
mulS 0 1
law 14510
subst 14503 14504 0 14509 14511
intro 14512
gen 14513
mp 14495 14501 14514
mp 50 14491 14515
intro 14516
= 113 25
imp 14518 1224
= 128 8
= 127 5
imp 14520 14521
all 14522
spec 40 17 1183
spec 14523 5 14524
spec 14519 1 14525
= 135 1
= 13374 1
spec 14 5 10655
subst 14528 13 8 14529 1183
subst 14527 42 8 14530 13410
mp 36 14526 14531
intro 14532
gen 14533
gen 14534
gen 14535
mp 47 14517 14536
intro 14537
+ 17 193
= 14539 13312
imp 14540 37
imp 38 14541
all 14542
= 10628 10659
imp 14544 104
ind 38
subst 14069 10659 1 10663 1183
subst 1319 10628 1 14547 13331
intro 14548
mp 14545 14546 14549
= 13369 9
inj 25 8
law 14552
+ 112 6
= 14554 1
subst 14555 13312 9 14308 1183
= 1 14554
addS 17 1
law 14558
refl 14539
law 14560
subst 14557 14539 13369 14559 14561
subst 13372 14539 9 14556 14562
mp 14551 14553 14563
mp 36 1183 14564
intro 14565
intro 14566
gen 14567
mp 14543 14550 14568
gen 14569
gen 14570
mp 41 14538 14571
intro 14572
+ 112 18
= 14574 1
+ 14184 5
= 14576 1
+ 8039 1
+ 17 112
+ 14579 1
= 14580 8773
spec 7988 17 7989
spec 14581 1 14582
= 14576 13
spec 5798 5 5799
refl 19
law 14586
subst 14584 18 8039 14585 14587
subst 14577 14578 31 14583 14588
= 1 14576
+ 14184 1
= 14591 8772
spec 8797 5 8798
spec 14592 1 14593
subst 14590 19 20 14594 14587
subst 14575 19 31 14589 14595
gen 14596
gen 14597
gen 14598
mp 35 14573 14599
intro 14600
+ 17 13
+ 135 17
= 1 14603
spec 8797 1 8798
spec 7987 5 14605
refl 26
law 14607
subst 14604 26 14602 14606 14608
= 14574 113
refl 20
law 14611
subst 14610 8 13 8287 14612
subst 14575 14602 26 14609 14613
subst 14577 20 26 14614 14594
gen 14615
gen 14616
gen 14617
mp 30 14601 14618
intro 14619
+ 18 193
+ 17 13312
= 14621 14622
imp 21 14623
all 14624
+ 8 0
+ 5 10659
= 14626 14627
ind 21
+ 18 0
= 14630 1
= 18 25
= 1 10628
refl 10659
law 14634
subst 14633 10659 1 10663 14635
refl 8
law 14637
subst 14632 1 10659 14636 14638
add0 8
law 14640
subst 14631 8 14627 14639 14641
mp 14628 14629 14642
+ 14184 6
= 14644 1
s 19
s 14576
= 14647 1
s 20
s 14574
= 14650 1
+ 17 9
+ 112 14259
= 14653 113
= 1 13326
subst 14655 13312 9 14308 13342
refl 14652
law 14657
subst 14654 9 13312 14656 14658
= 1 14653
addS 17 8
law 14661
subst 14660 14652 14649 14662 14658
subst 14651 14652 14622 14659 14663
= 14647 193
refl 14646
law 14666
subst 14665 19 20 1183 14667
subst 14648 14649 14622 14664 14668
addS 18 1
law 14670
subst 14645 14646 14622 14669 14671
intro 14672
gen 14673
mp 14625 14643 14674
gen 14675
gen 14676
mp 24 14620 14677
intro 14678
= 13312 10598
imp 14 14680
all 14681
= 10659 2
ind 14
+ 0 5
= 1 14685
refl 2
law 14687
subst 14686 2 1 14089 14688
subst 14067 1 2 14689 10663
mp 14683 14684 14690
= 14259 1
s 13
= 1 10601
spec 11 1 1183
spec 10 5 14695
subst 14694 10598 14693 14696 10675
= 14259 193
refl 9
law 14699
subst 14698 8 13 1183 14700
subst 14692 14693 10598 14697 14701
subst 13327 9 10598 14702 14308
intro 14703
gen 14704
mp 14682 14691 14705
gen 14706
mp 16 14679 14707
intro 14708
+ 6 193
s 13312
= 14710 14711
imp 10 14712
all 14713
+ 193 0
= 14715 10660
ind 10
+ 6 0
= 14718 1
subst 13269 1 10659 14636 13292
add0 193
law 14721
subst 14719 193 10660 14720 14722
mp 14716 14717 14723
+ 168 6
= 14725 1
s 7
s 10604
= 14728 1
s 9
s 14259
= 14731 193
refl 14730
law 14733
subst 14732 9 13312 14656 14734
= 14728 193
refl 14727
law 14737
subst 14736 7 9 1183 14738
subst 14729 14730 14711 14735 14739
addS 6 1
law 14741
subst 14726 14727 14711 14740 14742
intro 14743
gen 14744
mp 14714 14724 14745
gen 14746
mp 12 14709 14747
intro 14748
+ 0 193
= 14750 193
imp 3 14751
all 14752
+ 0 0
= 14754 0
ind 3
add0 0
law 14757
mp 14755 14756 14758
+ 0 6
= 14760 1
s 2
s 14685
= 14763 193
refl 14762
law 14765
subst 14764 2 1 1183 14766
addS 0 1
law 14768
subst 14761 14762 193 14767 14769
intro 14770
gen 14771
mp 14753 14759 14772
mp 4 14749 14773"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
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
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4))))) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)))))))) → (n3 = n4))))) → (n1 = n2)))))) :=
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
