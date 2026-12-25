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
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
v n2
* 3 13
+ 19 1
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
s 18
+ 28 3
v n8
= 29 30
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
* 28 5
s 37
= 36 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 11
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n9
* 11 53
s 54
+ 55 3
s 28
* 57 5
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 34 73
all 74
all 75
s 43
+ 77 3
v n6
s 79
* 80 11
s 81
= 78 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 43
= 18 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 95 7
imp 76 96
imp 97 7
imp 98 7
imp 27 99
imp 100 7
imp 101 7
all 102
imp 103 7
imp 104 7
all 105
imp 106 7
v n7
= 29 108
imp 109 7
all 110
imp 111 7
imp 112 73
all 113
all 114
s 5
+ 116 3
v n5
s 118
* 119 11
s 120
= 117 121
imp 122 7
all 123
imp 124 7
* 3 121
+ 126 5
= 18 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 134 7
imp 115 135
imp 136 7
imp 137 7
imp 27 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
= 11 3
imp 146 147
imp 107 148
all 149
all 150
imp 151 147
imp 10 152
all 153
all 154
all 155"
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
= 619 112
imp 898 89
all 899
imp 900 89
s 146
+ 902 1
= 903 148
imp 904 89
all 905
imp 906 89
imp 108 907
imp 298 908
imp 901 909
all 910
all 911
all 912
all 913
* 5 569
s 915
+ 916 1
= 917 258
imp 918 89
all 919
imp 920 89
+ 263 915
= 127 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 251 929
imp 236 930
all 931
all 932
= 722 219
imp 934 89
all 935
imp 936 89
+ 224 112
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 945 89
imp 933 946
imp 947 89
imp 948 89
imp 232 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
= 1 51
imp 957 958
all 959
all 960
= 722 859
imp 962 89
all 963
imp 964 89
+ 864 112
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 973 89
imp 853 974
imp 975 89
imp 976 89
imp 232 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
= 169 576
imp 986 89
all 987
imp 988 89
* 5 747
s 990
+ 991 1
= 992 258
imp 993 89
all 994
imp 995 89
+ 263 990
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 251 1004
imp 989 1005
all 1006
all 1007
* 620 5
s 1009
= 722 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 112
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1008 1024
imp 1025 89
imp 1026 89
imp 232 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
* 1 112
= 5 1036
imp 1037 89
imp 1035 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 985 1043
all 1044
all 1045
all 1046
imp 845 302
all 1048
all 1049
imp 302 1050
all 1051
= 70 5
imp 1053 89
all 1054
imp 1055 89
imp 192 108
imp 1056 1057
all 1058
all 1059
= 619 1010
imp 1061 89
all 1062
imp 1063 89
+ 1015 127
= 17 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1064 1070
imp 1071 89
imp 1072 89
imp 1008 1073
imp 1074 89
imp 1075 89
imp 232 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1035 104
imp 1084 1085
all 1086
all 1087
all 1088
all 1089
* 5 780
s 1091
+ 1092 1
= 1093 258
imp 1094 89
all 1095
imp 1096 89
+ 263 1091
= 127 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 251 1105
imp 740 1106
all 1107
all 1108
imp 1109 834
imp 1110 89
imp 1111 89
imp 232 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
+ 747 569
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 1106
all 1126
all 1127
* 252 112
s 1129
+ 1130 1
+ 569 127
s 1132
* 1133 5
s 1134
= 1131 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 1129
= 17 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1148 89
imp 1128 1149
imp 1150 89
imp 1151 89
imp 232 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1120 1160
all 1161
all 1162
imp 845 1163
all 1164
all 1165
all 1166
= 169 747
imp 1168 89
all 1169
imp 1170 89
imp 1171 1106
all 1172
all 1173
* 846 5
s 1175
= 619 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 127
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1174 1190
imp 1191 89
imp 1192 89
imp 232 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 989 1106
all 1202
all 1203
imp 1204 1024
imp 1205 89
imp 1206 89
imp 232 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 1056
imp 1201 1216
imp 132 1217
all 1218
all 1219
all 1220
all 1221
all 1222
= 289 252
imp 1224 89
all 1225
imp 1226 89
imp 1215 108
imp 1201 1228
imp 132 1229
imp 1227 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 217 252
imp 1237 89
all 1238
imp 1239 89
imp 1215 186
imp 1201 1241
imp 901 1242
imp 1240 1243
all 1244
all 1245
all 1246
all 1247
all 1248
= 112 17
imp 104 1250
imp 1215 1251
imp 1201 1252
imp 1240 1253
all 1254
all 1255
all 1256
all 1257
all 1258
imp 1035 89
all 1260
imp 1120 89
all 1262
imp 1263 89
hyp
spec 892 17 1265
spec 1264 5 1266
imp 1215 89
all 1268
v n10
* 5 1270
s 1271
+ 1272 1
= 1273 258
imp 1274 89
all 1275
imp 1276 89
+ 263 1271
= 127 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 251 1285
imp 740 1286
all 1287
all 1288
imp 1289 834
imp 1290 89
imp 1291 89
imp 232 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
spec 892 112 1265
spec 1303 5 1304
= 217 569
imp 1306 89
all 1307
imp 1308 89
= 169 780
imp 1310 89
all 1311
imp 1312 89
imp 1313 1286
all 1314
all 1315
+ 620 1
s 576
* 1318 5
s 1319
= 1317 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 252
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1316 1334
imp 1335 89
imp 1336 89
imp 232 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1171 1286
all 1346
all 1347
= 722 1176
imp 1349 89
all 1350
imp 1351 89
+ 1181 112
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1348 1361
imp 1362 89
imp 1363 89
imp 232 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
= 17 1
= 127 112
imp 1373 1374
imp 1372 1375
imp 1345 1376
imp 1309 1377
= 217 576
imp 1379 89
all 1380
imp 1381 89
= 169 1270
imp 1383 89
all 1384
imp 1385 89
v n11
* 5 1387
s 1388
+ 1389 1
= 1390 258
imp 1391 89
all 1392
imp 1393 89
+ 263 1388
= 127 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 251 1402
imp 1386 1403
all 1404
all 1405
s 747
* 1407 5
s 1408
= 619 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 127
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1406 1423
imp 1424 89
imp 1425 89
imp 232 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1313 1403
all 1435
all 1436
= 722 1320
imp 1438 89
all 1439
imp 1440 89
+ 1325 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 89
imp 1437 1450
imp 1451 89
imp 1452 89
imp 232 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 252 127
imp 104 1462
imp 1461 1463
imp 1434 1464
imp 1382 1465
all 1466
= 217 747
imp 1468 89
all 1469
imp 1470 89
= 169 1387
imp 1472 89
all 1473
imp 1474 89
v n12
* 5 1476
s 1477
+ 1478 1
= 1479 258
imp 1480 89
all 1481
imp 1482 89
+ 263 1477
= 127 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1483 1489
imp 1490 89
imp 251 1491
imp 1475 1492
all 1493
all 1494
s 780
* 1496 5
s 1497
= 619 1498
imp 1499 89
all 1500
imp 1501 89
* 1 1498
+ 1503 127
= 17 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1502 1509
imp 1510 89
imp 1511 89
imp 1495 1512
imp 1513 89
imp 1514 89
imp 232 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 989 1492
all 1524
all 1525
imp 1526 1024
imp 1527 89
imp 1528 89
imp 232 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
= 569 17
imp 104 1538
imp 1537 1539
imp 1523 1540
imp 1471 1541
all 1542
all 1543
= 217 780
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
imp 1171 1565
all 1566
all 1567
imp 1568 1190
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
imp 989 1565
all 1580
all 1581
imp 1582 1024
imp 1583 89
imp 1584 89
imp 232 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 1251
imp 1579 1594
imp 1548 1595
all 1596
all 1597
all 1598
spec 1258 127 1265
spec 1599 112 1600
spec 1544 17 1601
spec 1467 5 1602
spec 1378 1 1603
mp 1240 1604 1265
mp 1201 1605 1265
mp 1215 1606 1265
imp 1372 1373
imp 1345 1608
imp 1461 104
imp 1434 1610
all 1611
spec 1612 5 1265
spec 1609 1 1613
mp 1201 1614 1265
mp 1215 1615 1265
mp 104 1607 1616
mp 1250 1265 1617
intro 1618
gen 1619
mp 1269 1305 1620
intro 1621
dne 1622
mp 37 1265 1623
intro 1624
gen 1625
mp 1261 1267 1626
intro 1627
dne 1628
intro 1629
intro 1630
gen 1631
gen 1632
gen 1633
intro 1634
= 113 127
imp 1636 89
all 1637
imp 1638 89
+ 252 1
= 1640 5
imp 1641 89
all 1642
imp 1643 89
= 8 252
imp 1645 89
all 1646
imp 1647 89
= 127 1
imp 1648 1649
imp 1644 1650
spec 214 112 1265
spec 1651 17 1652
= 722 127
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
= 619 5
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1663 421
spec 896 17 1265
spec 1664 112 1665
spec 181 1 1265
imp 121 186
imp 797 1668
= 722 17
imp 1670 89
all 1671
imp 1672 89
= 722 5
imp 1674 89
all 1675
imp 1676 89
imp 108 1677
imp 1673 1678
all 1679
spec 125 193 1265
spec 1680 5 1681
spec 1669 1 1682
= 619 252
imp 1684 89
all 1685
imp 1686 89
imp 1348 1190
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
imp 1316 1450
imp 1699 89
imp 1700 89
imp 232 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 186
imp 1698 1710
imp 1687 1711
imp 1309 1712
= 1317 569
imp 1714 89
all 1715
imp 1716 89
= 619 1320
imp 1718 89
all 1719
imp 1720 89
+ 1325 127
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1721 1727
imp 1728 89
imp 1729 89
imp 1437 1730
imp 1731 89
imp 1732 89
imp 232 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
= 722 1409
imp 1742 89
all 1743
imp 1744 89
+ 1414 112
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 1753 89
imp 1406 1754
imp 1755 89
imp 1756 89
imp 232 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 186
imp 1741 1766
imp 1717 1767
imp 1382 1768
all 1769
+ 846 1
= 1771 112
imp 1772 89
all 1773
imp 1774 89
imp 1386 1492
all 1776
all 1777
imp 1778 1423
imp 1779 89
imp 1780 89
imp 232 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1537 186
imp 1789 1790
imp 1775 1791
imp 1471 1792
all 1793
all 1794
imp 1593 186
imp 1579 1796
imp 901 1797
imp 1548 1798
all 1799
all 1800
all 1801
spec 1248 127 1265
spec 1802 17 1803
spec 1795 112 1804
spec 1770 1 1805
spec 1713 5 1806
mp 1240 1807 1265
mp 1657 1808 1265
mp 1215 1809 1265
mp 1201 1810 1265
mp 436 1683 1811
imp 1373 121
spec 110 5 1265
spec 1813 1 1814
mp 104 1815 1265
mp 108 1812 1816
mp 180 1667 1817
intro 1818
mp 1658 1666 1819
mp 132 1653 1820
imp 901 89
= 1317 5
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1827 1648
spec 896 112 1265
spec 1828 17 1829
= 169 17
imp 1831 89
all 1832
imp 1833 89
spec 181 5 1265
= 619 17
imp 1836 89
all 1837
imp 1838 89
imp 108 1662
imp 1839 1840
all 1841
spec 125 6 1265
spec 1842 1 1843
spec 1679 5 1844
= 1317 127
imp 1846 89
all 1847
imp 1848 89
imp 1372 1677
imp 1345 1850
imp 1849 1851
imp 1309 1852
= 1771 252
imp 1854 89
all 1855
imp 1856 89
imp 1461 186
imp 1434 1858
imp 1857 1859
imp 1382 1860
all 1861
+ 1318 1
= 1863 112
imp 1864 89
all 1865
imp 1866 89
imp 1523 1790
imp 1867 1868
imp 1471 1869
all 1870
all 1871
spec 1802 112 1803
spec 1872 17 1873
spec 1862 5 1874
spec 1853 1 1875
mp 1240 1876 1265
mp 901 1877 1265
mp 1201 1878 1265
mp 1215 1879 1265
mp 186 1845 1880
= 1 5
spec 110 1 1265
spec 109 5 1883
= 1 17
refl 5
law 1886
subst 1885 5 1 1265 1887
mp 1882 1884 1888
mp 204 1881 1889
mp 1834 1835 1890
intro 1891
mp 1822 1830 1892
mp 1639 1821 1893
intro 1894
intro 1895
intro 1896
intro 1897
gen 1898
gen 1899
gen 1900
gen 1901
gen 1902
mp 1259 1635 1903
intro 1904
* 17 252
+ 1906 1
= 1907 5
imp 1908 89
all 1909
imp 1910 89
= 169 1906
imp 1912 89
all 1913
imp 1914 89
* 112 569
= 722 1916
imp 1917 89
all 1918
imp 1919 89
+ 1916 1
= 1921 5
imp 1922 89
all 1923
imp 1924 89
imp 1925 1677
imp 1920 1926
* 5 127
spec 1842 1928 1843
spec 1927 1 1929
* 51 17
s 1931
+ 1932 1
= 1933 1906
imp 1934 89
all 1935
imp 1936 89
= 169 1932
imp 1938 89
all 1939
imp 1940 89
* 51 112
s 1942
= 722 1943
imp 1944 89
all 1945
imp 1946 89
+ 1943 1
= 1948 5
imp 1949 89
all 1950
imp 1951 89
imp 1952 1677
imp 1947 1953
spec 1842 219 1843
spec 1954 1928 1955
= 6 219
= 168 1
imp 1958 1677
spec 110 6 1265
spec 1959 219 1960
+ 51 5
= 1 1932
= 1932 1
+ 5 51
= 25 42
spec 15 5 1265
spec 1966 51 1967
+ 17 51
= 1 1969
= 1969 1
+ 5 0
s 1972
+ 17 0
s 1974
= 1975 193
add0 5
law 1977
refl 1973
law 1979
subst 1976 1972 5 1978 1980
addS 5 0
law 1982
subst 1971 1973 6 1981 1983
refl 1965
law 1985
subst 1970 1965 6 1984 1986
= 1932 193
spec 56 5 1265
refl 219
law 1990
subst 1988 218 5 1989 1991
subst 1964 6 1965 1987 1992
subst 1964 1965 1962 1968 1993
subst 1963 219 1962 1994 1991
subst 1958 1965 1962 1968 1987
subst 1958 1962 219 1995 1996
mp 1957 1961 1997
mp 1941 1956 1998
* 252 17
+ 2000 1
= 2001 1906
imp 2002 89
all 2003
imp 2004 89
= 1933 2000
imp 2006 89
all 2007
imp 2008 89
* 569 112
= 1948 2010
imp 2011 89
all 2012
imp 2013 89
+ 2010 1
= 2015 5
imp 2016 89
all 2017
imp 2018 89
imp 2019 1952
imp 2014 2020
* 51 127
s 2022
+ 2023 1
= 2024 17
imp 2025 89
all 2026
imp 2027 89
= 2024 5
imp 2029 89
all 2030
imp 2031 89
imp 108 2032
imp 2028 2033
all 2034
* 127 5
spec 125 219 1265
spec 2035 2036 2037
spec 2021 1928 2038
= 25 17
imp 2040 89
all 2041
imp 2042 89
* 569 5
= 1948 2044
imp 2045 89
all 2046
imp 2047 89
imp 121 2048
imp 550 2049
imp 1309 2050
* 576 5
= 1933 2052
imp 2053 89
all 2054
imp 2055 89
imp 108 2056
imp 298 2057
imp 1382 2058
all 2059
= 217 112
imp 2061 89
all 2062
imp 2063 89
= 1933 148
imp 2065 89
all 2066
imp 2067 89
imp 108 2068
imp 298 2069
imp 2064 2070
all 2071
all 2072
spec 913 51 1265
spec 2073 127 2074
spec 2060 5 2075
spec 2051 5 2076
mp 1240 2077 1265
imp 1709 302
imp 740 1403
all 2080
all 2081
imp 2082 834
imp 2083 89
imp 2084 89
imp 232 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 302
all 2094
spec 1051 127 1265
= 289 216
imp 2097 89
all 2098
imp 2099 89
= 217 5
imp 2101 89
all 2102
imp 2103 89
imp 2104 302
imp 2100 2105
imp 108 302
imp 298 2107
all 2108
spec 125 51 1265
spec 2109 216 2110
spec 2106 127 2111
spec 102 51 1265
mp 2100 2112 2113
mp 1240 2114 1265
mp 1227 2096 2115
spec 2095 112 2116
spec 2079 5 2117
mp 1201 2118 1265
mp 298 2078 2119
spec 92 5 1265
mp 2043 2120 2121
mp 2009 2039 2122
= 2036 1928
= 2000 1
imp 2125 2019
spec 110 2036 1265
spec 2126 1928 2127
* 252 1
* 1 252
= 2129 2130
spec 66 127 1265
spec 2131 5 2132
mp 2124 2128 2133
mp 2005 2123 2134
mp 1937 1999 2135
mp 1915 1930 2136
= 169 1407
imp 2138 89
all 2139
imp 2140 89
imp 2141 1106
all 2142
all 2143
* 127 576
s 2145
+ 2146 1
s 846
* 2148 5
s 2149
= 2147 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 2145
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 2144 2164
imp 2165 89
imp 2166 89
imp 232 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
= 289 569
imp 2176 89
all 2177
imp 2178 89
= 169 1496
imp 2180 89
all 2181
imp 2182 89
imp 2183 1286
all 2184
all 2185
* 252 747
s 2187
+ 2188 1
s 1318
* 2190 5
s 2191
= 2189 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 2187
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
imp 2205 89
imp 2186 2206
imp 2207 89
imp 2208 89
imp 232 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 1372 1925
imp 2217 2218
imp 1849 2219
imp 2179 2220
= 289 576
imp 2222 89
all 2223
imp 2224 89
s 1270
= 169 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 1403
all 2231
all 2232
s 1407
* 2234 5
s 2235
= 619 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 127
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
imp 2249 89
imp 2233 2250
imp 2251 89
imp 2252 89
imp 232 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 1461 108
imp 2261 2262
imp 1857 2263
imp 2225 2264
all 2265
= 289 747
imp 2267 89
all 2268
imp 2269 89
s 1387
= 169 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 1492
all 2276
all 2277
s 1496
* 2279 5
s 2280
= 619 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 127
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2278 2295
imp 2296 89
imp 2297 89
imp 232 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 1537 108
imp 2306 2307
imp 1867 2308
imp 2270 2309
all 2310
all 2311
= 289 780
imp 2313 89
all 2314
imp 2315 89
imp 1593 108
imp 1579 2317
imp 132 2318
imp 2316 2319
all 2320
all 2321
all 2322
spec 1235 127 1265
spec 2323 356 2324
spec 2312 17 2325
spec 2266 1928 2326
spec 2221 1 2327
mp 1227 2328 2115
mp 901 2329 1265
* 112 747
s 2331
+ 2332 1
= 2333 2192
imp 2334 89
all 2335
imp 2336 89
+ 2197 2331
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
imp 2345 89
imp 2186 2346
imp 2347 89
imp 2348 89
imp 232 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 1709 2357
imp 850 1403
all 2359
all 2360
* 112 780
s 2362
+ 2363 1
= 2364 859
imp 2365 89
all 2366
imp 2367 89
+ 864 2362
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 89
imp 2361 2377
imp 2378 89
imp 2379 89
imp 232 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2093 2388
all 2389
spec 887 127 1265
spec 2390 112 2391
spec 2358 5 2392
mp 1201 2393 1265
mp 2175 2330 2394
mp 1215 2395 1265
mp 1911 2137 2396
intro 2397
intro 2398
intro 2399
intro 2400
gen 2401
gen 2402
gen 2403
gen 2404
gen 2405
mp 1249 1905 2406
intro 2407
= 311 5
imp 2409 89
all 2410
imp 2411 89
imp 192 121
imp 2412 2413
spec 1059 5 1265
spec 2414 1 2415
= 1640 127
imp 2417 89
all 2418
imp 2419 89
imp 1372 2412
imp 1345 2421
imp 2420 2422
+ 569 1
= 2424 252
imp 2425 89
all 2426
imp 2427 89
imp 1461 1056
imp 1434 2429
imp 2428 2430
all 2431
+ 576 1
= 2433 112
imp 2434 89
all 2435
imp 2436 89
imp 1537 1056
imp 1523 2438
imp 2437 2439
all 2440
all 2441
imp 1593 1056
imp 1579 2443
imp 132 2444
all 2445
all 2446
all 2447
spec 1222 127 1265
spec 2448 112 2449
spec 2442 17 2450
spec 2432 5 2451
spec 2423 1 2452
mp 132 2453 1265
mp 1201 2454 1265
mp 1215 2455 1265
mp 1056 2416 2456
= 0 1
imp 2458 89
imp 302 2459
spec 189 0 1265
spec 2460 1 2461
imp 1372 302
mp 1227 2096 1265
spec 2095 17 2464
spec 2463 1 2465
mp 1215 2466 1265
mp 302 2462 2467
refl 1
law 2469
subst 1882 1 0 1265 2470
mp 2458 2468 2471
intro 2472
mp 192 2457 2473
intro 2474
intro 2475
intro 2476
intro 2477
gen 2478
gen 2479
gen 2480
gen 2481
gen 2482
mp 1236 2408 2483
intro 2484
imp 2093 89
all 2486
imp 740 1492
all 2488
all 2489
imp 2490 834
imp 2491 89
imp 2492 89
imp 232 2493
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
spec 892 252 1265
spec 2504 1 2505
* 127 1
= 2507 112
imp 2508 89
all 2509
imp 2510 89
= 2129 5
imp 2512 89
all 2513
imp 2514 89
imp 1437 1334
imp 2516 89
imp 2517 89
imp 232 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
s 2010
+ 2527 1
= 2528 1320
imp 2529 89
all 2530
imp 2531 89
+ 1325 2010
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2532 2538
imp 2539 89
imp 2540 89
imp 1437 2541
imp 2542 89
imp 2543 89
imp 232 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
* 576 127
s 2553
+ 2554 1
= 2555 1409
imp 2556 89
all 2557
imp 2558 89
+ 1414 2553
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 2567 89
imp 1778 2568
imp 2569 89
imp 2570 89
imp 232 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 1778 1754
imp 2580 89
imp 2581 89
imp 232 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
= 2036 1
imp 2590 2591
imp 2579 2592
imp 1475 1565
all 2594
all 2595
imp 2596 1512
imp 2597 89
imp 2598 89
imp 232 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
= 722 1498
imp 2608 89
all 2609
imp 2610 89
+ 1503 112
= 17 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2611 2617
imp 2618 89
imp 2619 89
imp 2596 2620
imp 2621 89
imp 2622 89
imp 232 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 104
imp 2607 2632
all 2633
v n14
* 5 2635
s 2636
+ 2637 1
= 2638 258
imp 2639 89
all 2640
imp 2641 89
+ 263 2636
= 127 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 251 2650
imp 989 2651
all 2652
all 2653
imp 2654 1073
imp 2655 89
imp 2656 89
imp 232 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2654 1024
imp 2666 89
imp 2667 89
imp 232 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 104
imp 2665 2677
all 2678
all 2679
spec 1089 569 1265
spec 2680 127 2681
spec 2634 311 2682
spec 2593 17 2683
imp 568 1492
all 2685
all 2686
* 356 5
s 2688
= 2555 2689
imp 2690 89
all 2691
imp 2692 89
* 1 2689
+ 2694 2553
= 17 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2693 2700
imp 2701 89
imp 2702 89
imp 2687 2703
imp 2704 89
imp 2705 89
imp 232 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
+ 1387 576
= 169 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 1492
all 2720
all 2721
* 576 112
s 2723
+ 2724 1
+ 780 252
s 2726
* 2727 5
s 2728
= 2725 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 2723
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
imp 2742 89
imp 2722 2743
imp 2744 89
imp 2745 89
imp 232 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 1537 2754
imp 740 1565
all 2756
all 2757
imp 2758 834
imp 2759 89
imp 2760 89
imp 232 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
+ 1476 569
= 169 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 1565
all 2775
all 2776
* 747 112
s 2778
+ 2779 1
+ 1270 127
s 2781
* 2782 5
s 2783
= 2780 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 2778
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2797 89
imp 2777 2798
imp 2799 89
imp 2800 89
imp 232 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2769 2809
all 2810
= 1771 1409
imp 2812 89
all 2813
imp 2814 89
+ 1414 569
= 17 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2815 2821
imp 2822 89
imp 2823 89
imp 1406 2824
imp 2825 89
imp 2826 89
imp 232 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 1495 2620
imp 2836 89
imp 2837 89
imp 232 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 740 2651
all 2847
all 2848
imp 2849 834
imp 2850 89
imp 2851 89
imp 232 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
+ 1549 569
= 169 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 2651
all 2866
all 2867
+ 1387 127
s 2869
* 2870 5
s 2871
= 1131 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 1129
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
imp 2868 2886
imp 2887 89
imp 2888 89
imp 232 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2860 2897
all 2898
all 2899
imp 2846 2900
v n15
* 5 2902
s 2903
+ 2904 1
= 2905 258
imp 2906 89
all 2907
imp 2908 89
+ 263 2903
= 127 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 251 2917
imp 740 2918
all 2919
all 2920
imp 2921 834
imp 2922 89
imp 2923 89
imp 232 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 1125 2918
all 2933
all 2934
imp 2935 1149
imp 2936 89
imp 2937 89
imp 232 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2932 2946
all 2947
all 2948
imp 2769 2949
all 2950
spec 1166 569 1265
spec 2951 252 2952
spec 2901 112 2953
mp 2835 2954 1265
spec 2811 5 2955
spec 2755 1 2956
mp 2093 2957 1265
subst 2714 532 127 1265 2958
mp 2552 2684 2959
mp 2526 2960 1265
= 311 311
= 2507 2036
imp 2963 89
spec 2964 1 1265
refl 311
law 2966
mp 2962 2965 2967
intro 2968
subst 2515 311 17 2961 2969
mp 2511 1265 2970
intro 2971
gen 2972
mp 2487 2506 2973
intro 2974
dne 2975
mp 315 1265 2976
intro 2977
gen 2978
mp 131 1265 2979
intro 2980
dne 2981
intro 2982
intro 2983
intro 2984
gen 2985
gen 2986
gen 2987
gen 2988
gen 2989
mp 1223 2485 2990
intro 2991
imp 850 1106
all 2993
all 2994
imp 2995 974
imp 2996 89
imp 2997 89
imp 232 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
+ 747 846
= 169 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 1106
all 3012
all 3013
+ 569 618
s 3015
* 3016 5
s 3017
= 1131 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 1129
= 17 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3031 89
imp 3014 3032
imp 3033 89
imp 3034 89
imp 232 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3006 3043
all 3044
imp 1162 3045
all 3046
imp 236 1005
all 3048
all 3049
imp 3050 946
imp 3051 89
imp 3052 89
imp 232 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
+ 576 0
= 169 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 1005
all 3067
all 3068
* 127 112
s 3070
+ 3071 1
+ 252 0
s 3073
* 3074 5
s 3075
= 3072 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 3070
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
imp 3089 89
imp 3069 3090
imp 3091 89
imp 3092 89
imp 232 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3061 3101
all 3102
ind 1162
+ 747 0
= 169 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 1106
all 3110
all 3111
+ 569 0
s 3113
* 3114 5
s 3115
= 722 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 112
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
imp 3129 89
imp 3112 3130
imp 3131 89
imp 3132 89
imp 232 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
= 1 69
= 70 17
imp 236 1106
all 3144
all 3145
imp 3146 946
imp 3147 89
imp 3148 89
imp 232 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 958
spec 960 112 1265
spec 3158 1 3159
mp 3061 3160 1265
subst 1882 1 51 3161 2470
spec 53 5 1265
subst 3143 51 1 3162 3163
refl 59
law 3165
subst 3142 59 5 3164 3166
imp 568 1106
all 3168
all 3169
= 1317 2689
imp 3171 89
all 3172
imp 3173 89
+ 2694 252
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3170 3183
imp 3184 89
imp 3185 89
imp 232 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
+ 112 0
= 1 3195
add0 17
law 3197
refl 1974
law 3199
subst 3196 1974 17 3198 3200
subst 3194 17 1974 3201 1265
subst 3141 5 59 3167 3202
intro 3203
gen 3204
mp 3103 3104 3205
imp 989 1286
all 3207
all 3208
imp 3209 1024
imp 3210 89
imp 3211 89
imp 232 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
= 5 2130
imp 3221 89
imp 3220 3222
imp 3223 89
imp 3224 89
all 3225
= 169 1318
imp 3227 89
all 3228
imp 3229 89
imp 3230 1286
all 3231
all 3232
s 620
* 3234 5
s 3235
= 722 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 112
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 89
imp 3233 3250
imp 3251 89
imp 3252 89
imp 232 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 1171 1403
all 3262
all 3263
imp 3264 1361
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
* 1 569
= 5 3276
imp 3277 89
imp 3275 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3261 3283
imp 2361 974
imp 3285 89
imp 3286 89
imp 232 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
* 1 576
= 5 3296
imp 3297 89
imp 1537 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3295 3303
all 3304
spec 1046 127 1265
spec 3305 5 3306
spec 3284 1 3307
mp 3006 3308 1265
+ 780 1318
= 169 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 1286
all 3315
all 3316
* 569 127
s 3318
+ 3319 1
+ 576 620
s 3321
* 3322 5
s 3323
= 3320 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 3318
= 17 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3337 89
imp 3317 3338
imp 3339 89
imp 3340 89
imp 232 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
+ 1270 1407
= 169 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 1403
all 3355
all 3356
s 3007
* 3358 5
s 3359
= 722 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 112
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
imp 3373 89
imp 3357 3374
imp 3375 89
imp 3376 89
imp 232 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
* 311 252
* 2036 569
= 3387 1
* 112 2130
* 127 915
= 3390 2507
subst 1885 5 2130 1265 1887
refl 3389
law 3393
subst 3391 2130 5 3392 3394
* 1 854
= 1 3390
= 3390 1
* 1036 252
* 1928 1
* 5 2507
= 3400 3401
spec 86 1 1265
spec 85 112 3403
spec 3402 252 3404
= 3387 3276
* 1 127
= 2507 3407
spec 66 112 1265
spec 3408 1 3409
refl 3386
law 3411
subst 3406 311 1036 3410 3412
= 1 3387
* 2036 1
* 127 59
= 3415 3416
* 252 5
* 3418 1
* 252 59
= 3419 3420
all 3421
spec 86 112 1265
spec 3422 1 3423
spec 3417 252 3424
subst 3414 3386 3389 3425 3412
subst 3398 3386 3399 3413 3426
subst 3398 3399 3396 3405 3427
subst 3397 3389 3396 3428 3394
subst 3388 3399 3396 3405 3413
subst 3388 3396 3389 3429 3430
subst 3388 3389 148 3395 3431
imp 568 1403
all 3433
all 3434
* 2553 780
s 3436
+ 3437 1
= 3438 2689
imp 3439 89
all 3440
imp 3441 89
+ 2694 3436
= 17 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3442 3448
imp 3449 89
imp 3450 89
imp 3435 3451
imp 3452 89
imp 3453 89
imp 232 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
s 133
+ 127 168
+ 252 112
s 3465
= 3466 1
+ 17 127
+ 51 3468
+ 252 356
= 1 3470
= 3470 1
+ 51 17
+ 127 3473
+ 51 112
+ 252 3475
= 3476 1
+ 51 133
+ 51 3465
= 3479 289
+ 1 252
= 1640 3481
spec 15 127 1265
spec 3482 17 3483
refl 3478
law 3485
subst 3480 133 3468 3484 3486
+ 252 289
+ 51 1640
= 3488 3489
+ 569 8
+ 5 2424
= 3491 3492
all 3493
spec 34 127 1265
spec 3494 51 3495
spec 3490 17 3496
subst 3477 3478 3469 3487 3497
= 3470 1640
= 356 1
+ 1 112
= 113 3501
spec 15 17 1265
spec 3502 51 3503
+ 112 51
= 1 3505
= 3505 1
s 3195
= 3508 193
refl 1975
law 3510
subst 3509 1974 17 3198 3511
addS 17 0
law 3513
subst 3507 1975 168 3512 3514
refl 1969
law 3516
subst 3506 1969 168 3515 3517
subst 3500 1969 3473 3504 3518
refl 3464
law 3520
subst 3499 168 3473 3519 3521
subst 3472 3474 3469 3498 3522
subst 3471 3464 3469 3523 3521
+ 3468 51
+ 112 252
+ 3526 51
= 3527 1
+ 51 127
+ 17 3529
+ 112 289
+ 51 113
= 3531 3532
+ 127 8
+ 5 128
= 3534 3535
all 3536
spec 34 17 1265
spec 3537 51 3538
spec 3533 127 3539
+ 127 51
+ 17 3541
+ 252 51
+ 112 3543
= 3544 113
spec 3482 51 3483
refl 3542
law 3547
subst 3545 3541 3529 3546 3548
+ 3526 1
+ 112 1640
= 3550 3551
+ 127 5
+ 3553 1
= 3554 3534
all 3555
spec 23 17 1265
spec 3556 127 3557
spec 3552 51 3558
subst 3528 3542 3530 3549 3559
subst 3528 3530 3469 3540 3560
s 3468
= 1 3527
+ 3468 0
s 3564
+ 3526 0
s 3566
= 3567 193
add0 3468
law 3569
refl 3565
law 3571
subst 3568 3564 3468 3570 3572
addS 3468 0
law 3574
subst 3528 3565 3562 3573 3575
refl 3525
law 3577
subst 3563 3525 3562 3576 3578
= 3466 193
refl 3463
law 3581
subst 3580 133 3468 3484 3582
subst 3467 3562 3525 3579 3583
subst 3467 3525 3469 3561 3584
subst 3467 3469 3464 3524 3585
+ 780 576
= 169 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 1286
all 3592
all 3593
+ 576 252
s 3595
* 3596 5
s 3597
= 2528 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 2010
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3594 3612
imp 3613 89
imp 3614 89
imp 232 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
+ 1270 747
= 169 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 1403
all 3629
all 3630
s 1121
* 3632 5
s 3633
= 722 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 112
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
imp 3647 89
imp 3631 3648
imp 3649 89
imp 3650 89
imp 232 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
s 3624
= 169 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 1403
all 3665
all 3666
s 3632
* 3668 5
s 3669
= 2364 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 2362
= 17 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
imp 3683 89
imp 3667 3684
imp 3685 89
imp 3686 89
imp 232 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3659 3695
imp 850 1492
all 3697
all 3698
* 112 1270
s 3700
+ 3701 1
= 3702 859
imp 3703 89
all 3704
imp 3705 89
+ 864 3700
= 17 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3706 3712
imp 3713 89
imp 3714 89
imp 3699 3715
imp 3716 89
imp 3717 89
imp 232 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 2501 3726
all 3727
spec 887 252 1265
spec 3728 133 3729
spec 3696 311 3730
= 2725 3634
imp 3732 89
all 3733
imp 3734 89
+ 3639 2723
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 3743 89
imp 3631 3744
imp 3745 89
imp 3746 89
imp 232 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3275 3755
spec 3756 1 1265
mp 3220 3757 1265
mp 3623 3731 3758
subst 3462 3463 3464 3586 3759
subst 3385 3386 148 3432 3760
intro 3761
mp 3221 1265 1265
intro 3763
intro 3764
mp 3223 1265 3765
intro 3766
dne 3767
mp 3221 3762 3768
intro 3769
mp 3220 1265 1265
intro 3771
intro 3772
mp 3223 1265 3773
intro 3774
dne 3775
mp 3220 3770 3776
intro 3777
mp 3224 3778 1265
mp 3349 1265 3779
intro 3780
gen 3781
mp 3226 3309 3782
intro 3783
dne 3784
intro 3785
gen 3786
intro 3787
gen 3788
mp 3047 3206 3789
intro 3790
gen 3791
gen 3792
gen 3793
mp 1167 2992 3794
intro 3795
imp 3230 1005
all 3797
all 3798
= 619 3236
imp 3800 89
all 3801
imp 3802 89
+ 3241 127
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
imp 3811 89
imp 3799 3812
imp 3813 89
imp 3814 89
imp 232 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3799 3250
imp 3824 89
imp 3825 89
imp 232 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 104
imp 3823 3835
all 3836
all 3837
imp 1088 3838
all 3839
imp 236 830
all 3841
all 3842
= 619 219
imp 3844 89
all 3845
imp 3846 89
+ 224 127
= 17 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3847 3853
imp 3854 89
imp 3855 89
imp 3843 3856
imp 3857 89
imp 3858 89
imp 232 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3843 946
imp 3868 89
imp 3869 89
imp 232 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 104
imp 3867 3879
all 3880
all 3881
ind 1088
imp 3061 958
spec 960 17 1265
spec 3884 1 3885
mp 3878 3886 1265
subst 1882 1 51 3887 2470
spec 3884 5 3885
mp 3867 3889 1265
subst 1373 51 1 3888 3890
intro 3891
intro 3892
gen 3893
gen 3894
mp 3882 3883 3895
imp 1174 1361
imp 3897 89
imp 3898 89
imp 232 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
= 17 3407
imp 3908 89
imp 3907 3909
imp 3910 89
imp 3911 89
all 3912
= 722 2150
imp 3914 89
all 3915
imp 3916 89
+ 2155 112
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
imp 3925 89
imp 2144 3926
imp 3927 89
imp 3928 89
imp 232 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 1709 3222
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3937 3942
imp 850 1286
all 3944
all 3945
imp 3946 974
imp 3947 89
imp 3948 89
imp 232 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 989 1403
all 3958
all 3959
imp 3960 1024
imp 3961 89
imp 3962 89
imp 232 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 3278
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3957 3976
all 3977
spec 1046 112 1265
spec 3978 17 3979
spec 3943 5 3980
mp 3823 3981 1265
= 17 2130
imp 3983 89
imp 1709 3984
imp 3985 89
imp 3986 89
all 3987
= 619 2150
imp 3989 89
all 3990
imp 3991 89
+ 2155 127
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 4000 89
imp 2144 4001
imp 4002 89
imp 4003 89
imp 232 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
= 722 2192
imp 4013 89
all 4014
imp 4015 89
+ 2197 112
= 17 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4016 4022
imp 4023 89
imp 4024 89
imp 2186 4025
imp 4026 89
imp 4027 89
imp 232 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 1765 3278
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4036 4041
spec 3305 112 3306
spec 4042 5 4043
mp 4012 4044 1265
* 17 569
= 4046 1
= 1 112
mp 3983 1265 1265
intro 4049
intro 4050
mp 3985 1265 4051
intro 4052
dne 4053
refl 17
law 4055
subst 4048 17 2130 4054 4056
= 4046 3276
imp 1316 1730
imp 4059 89
imp 4060 89
imp 232 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
= 1317 1409
imp 4070 89
all 4071
imp 4072 89
+ 1414 252
= 17 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
imp 4081 89
imp 1406 4082
imp 4083 89
imp 4084 89
imp 232 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 1765 1373
imp 4093 4094
imp 2846 104
imp 1523 4096
all 4097
spec 4098 5 1265
spec 4095 1 4099
= 112 253
imp 4101 89
imp 4069 4102
mp 4069 1265 1265
intro 4104
intro 4105
mp 4103 1265 4106
intro 4107
dne 4108
mp 4069 4100 4109
mp 1709 1265 1265
intro 4111
intro 4112
mp 3985 1265 4113
intro 4114
dne 4115
mp 1709 4110 4116
refl 253
law 4118
subst 4058 5 1 4117 4119
subst 4047 2130 17 4057 4120
mp 4101 1265 1265
intro 4122
intro 4123
mp 4103 1265 4124
intro 4125
dne 4126
subst 1649 253 17 4121 4127
mp 1250 1265 4128
intro 4129
gen 4130
mp 3988 4045 4131
intro 4132
dne 4133
mp 37 1265 4134
intro 4135
gen 4136
mp 3913 3982 4137
intro 4138
dne 4139
intro 4140
intro 4141
gen 4142
gen 4143
intro 4144
gen 4145
mp 3840 3896 4146
gen 4147
mp 1090 3796 4148
intro 4149
+ 148 1
= 4151 17
imp 4152 89
all 4153
imp 4154 89
= 113 148
imp 4156 89
all 4157
imp 4158 89
= 128 146
imp 4160 89
all 4161
imp 4162 89
= 147 5
imp 4164 89
all 4165
imp 4166 89
imp 4167 692
imp 4163 4168
= 1640 17
imp 4170 89
all 4171
imp 4172 89
imp 108 1644
imp 4173 4174
all 4175
spec 125 17 1265
spec 4176 70 4177
spec 4169 5 4178
= 128 2036
imp 4180 89
all 4181
imp 4182 89
imp 302 4183
spec 332 17 1265
spec 4184 1 4185
imp 2459 302
imp 97 4187
spec 210 0 1265
spec 4188 1 4189
spec 97 1 1265
mp 97 4190 4191
refl 0
law 4193
subst 191 0 1 1265 4194
mp 191 1265 4195
intro 4196
mp 2459 4192 4197
mp 302 4186 4198
mp 4159 4179 4199
= 148 1
imp 4201 4167
spec 110 70 1265
spec 4202 5 4203
mp 1053 4204 1265
mp 4155 4200 4205
intro 4206
= 5 0
* 17 0
mul0 17
law 4210
= 148 311
refl 70
law 4213
subst 4212 1 0 1265 4214
subst 4201 4209 0 4211 4215
= 1 148
subst 4217 70 5 1265 4214
subst 1373 70 0 4216 4218
mp 4208 1265 4219
intro 4220
mp 192 4207 4221
mp 117 1265 4222
intro 4223
gen 4224
mp 1055 1265 4225
intro 4226
dne 4227
intro 4228
intro 4229
gen 4230
gen 4231
mp 1060 4150 4232
intro 4233
imp 985 302
all 4235
imp 1049 4236
all 4237
imp 957 302
all 4239
ind 1049
imp 3878 958
spec 960 5 1265
spec 4242 1 4243
mp 957 4244 1265
subst 1882 1 51 4245 2470
spec 92 51 1265
subst 302 51 1 4246 4247
intro 4248
gen 4249
mp 4240 4241 4250
= 5 3407
imp 4252 89
imp 3907 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 3834 4258
imp 3226 89
imp 3006 4260
all 4261
spec 1046 17 1265
spec 4262 5 4263
spec 4259 1 4264
mp 985 4265 1265
mp 1037 1265 1265
intro 4267
intro 4268
mp 1039 1265 4269
intro 4270
dne 4271
subst 1885 5 1036 4272 1887
spec 309 1 1265
spec 308 112 4274
imp 3907 302
spec 4276 1 1265
mp 1035 1265 1265
intro 4278
intro 4279
mp 1039 1265 4280
intro 4281
dne 4282
mp 1035 4277 4283
mp 302 4275 4284
mp 417 4285 1265
subst 302 1036 5 4273 4286
mp 298 1265 4287
intro 4288
gen 4289
mp 1042 4266 4290
intro 4291
dne 4292
intro 4293
gen 4294
intro 4295
gen 4296
mp 4238 4251 4297
intro 4298
gen 4299
mp 1052 4234 4300
intro 4301
imp 3913 89
= 112 2130
imp 4304 89
imp 1709 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
* 620 17
s 4311
= 7 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 5
= 112 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 89
all 4326
= 252 244
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 242 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
all 4337
spec 393 5 1265
spec 4338 1 4339
spec 391 112 4340
= 127 3276
imp 4342 89
imp 1765 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
spec 4346 1 1265
= 127 225
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 223 4354
imp 4355 89
= 569 244
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 242 4361
imp 4362 89
= 569 1098
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 1097 4368
imp 4369 89
imp 4363 4370
imp 1171 4371
all 4372
all 4373
= 169 1176
imp 4375 89
all 4376
imp 4377 89
+ 1181 17
= 127 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
imp 4386 89
imp 4374 4387
imp 4388 89
imp 4389 89
imp 4356 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
spec 1707 17 1265
= 217 1932
imp 4397 89
all 4398
imp 4399 89
* 1 1932
+ 4401 51
= 112 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
* 256 127
s 4410
= 992 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 990
= 252 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 804 4424
imp 989 4425
all 4426
all 4427
imp 4428 4326
imp 4429 89
imp 4430 89
imp 4409 4431
imp 4432 89
spec 4393 5 1265
mp 4409 1265 1265
= 722 1407
imp 4436 89
all 4437
imp 4438 89
= 7 441
imp 4440 89
all 4441
imp 4442 89
* 1 441
+ 4444 5
= 569 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
s 356
* 4453 252
s 4454
= 1093 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 1091
= 569 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
imp 4452 4468
imp 4439 4469
* 256 569
s 4471
= 1273 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 1271
= 576 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
imp 585 4485
imp 2183 4486
all 4487
spec 4488 5 1265
spec 4470 1 4489
= 2433 1318
imp 4491 89
all 4492
imp 4493 89
= 722 747
imp 4495 89
all 4496
imp 4497 89
+ 747 1
= 4499 5
imp 4500 89
all 4501
imp 4502 89
imp 4503 1677
imp 4498 4504
spec 1842 569 1843
spec 4505 846 4506
mp 989 4507 1265
spec 102 569 1265
mp 4494 4508 4509
mp 3230 4490 4510
mp 804 4511 1265
intro 4512
intro 4513
gen 4514
gen 4515
mp 4428 1265 4516
mp 4325 4517 1265
intro 4518
mp 4430 4435 4519
intro 4520
mp 4433 4434 4521
intro 4522
mp 4395 4396 4523
intro 4524
mp 1709 1265 4525
* 3234 17
s 4527
= 917 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 915
= 112 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
= 619 4528
imp 4542 89
all 4543
imp 4544 89
+ 4533 127
= 112 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
* 2148 112
s 4554
= 1317 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 252
= 127 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
= 7 4555
imp 4569 89
all 4570
imp 4571 89
+ 4560 5
= 127 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 1649
imp 4568 4581
* 2190 127
s 4583
= 169 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 17
= 252 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
= 7 4584
imp 4598 89
all 4599
imp 4600 89
+ 4589 5
= 252 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4601 4607
imp 4608 89
imp 4609 104
imp 4597 4610
all 4611
= 169 441
imp 4613 89
all 4614
imp 4615 89
+ 4444 17
= 569 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4452 104
imp 4624 4625
all 4626
all 4627
= 576 519
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 517 4633
imp 4634 89
= 576 674
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 673 4640
imp 4641 89
imp 4642 104
imp 4635 4643
all 4644
all 4645
all 4646
spec 687 17 1265
spec 4647 5 4648
spec 4628 618 4649
spec 4612 112 4650
spec 4582 2130 4651
mp 4553 4652 1265
= 1317 620
imp 4654 89
all 4655
imp 4656 89
= 1771 846
imp 4658 89
all 4659
imp 4660 89
* 846 112
s 4662
= 7 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 5
= 127 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
= 817 4555
imp 4677 89
all 4678
imp 4679 89
+ 4560 815
= 127 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4676 4688
imp 4661 4689
imp 3230 4425
all 4691
spec 4692 127 1265
spec 4690 1 4693
spec 92 618 1265
mp 4657 4694 4695
mp 4325 4696 1265
mp 4541 4653 4697
mp 4304 4526 4698
intro 4699
mp 4307 4349 4700
intro 4701
mp 4348 1265 4702
intro 4703
gen 4704
mp 4327 4341 4705
intro 4706
dne 4707
intro 4708
mp 973 1265 1265
intro 4710
intro 4711
mp 975 1265 4712
intro 4713
dne 4714
mp 973 4709 4715
intro 4716
mp 853 1265 1265
intro 4718
intro 4719
mp 975 1265 4720
intro 4721
dne 4722
mp 853 4717 4723
intro 4724
mp 976 1265 1265
intro 4726
intro 4727
mp 978 1265 4728
intro 4729
dne 4730
mp 976 4725 4731
intro 4732
mp 232 1265 1265
intro 4734
intro 4735
mp 978 1265 4736
intro 4737
dne 4738
mp 232 4733 4739
intro 4740
mp 979 4741 1265
mp 4310 1265 4742
intro 4743
gen 4744
mp 981 1265 4745
intro 4746
dne 4747
mp 4303 1265 4748
intro 4749
gen 4750
mp 984 1265 4751
intro 4752
dne 4753
intro 4754
gen 4755
gen 4756
gen 4757
mp 1047 4302 4758
intro 4759
= 5 51
= 17 51
= 619 1932
imp 4763 89
all 4764
imp 4765 89
+ 4401 127
= 112 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
= 7 1932
imp 4775 89
all 4776
imp 4777 89
+ 4401 5
= 112 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
= 112 1
imp 4786 4787
imp 4774 4788
= 169 1943
imp 4790 89
all 4791
imp 4792 89
* 1 1943
+ 4794 17
= 127 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
= 7 1943
imp 4803 89
all 4804
imp 4805 89
+ 4794 5
= 127 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 4814 104
imp 4802 4815
all 4816
= 569 519
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 517 4822
imp 4823 89
= 569 674
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 673 4829
imp 4830 89
imp 4831 104
imp 4824 4832
all 4833
all 4834
all 4835
spec 687 5 1265
spec 4836 1 4837
spec 685 0 4838
spec 4817 17 4839
spec 4789 51 4840
mp 945 4841 1265
mp 232 4842 1265
intro 4843
mp 945 1265 1265
intro 4845
intro 4846
mp 947 1265 4847
intro 4848
dne 4849
mp 945 4844 4850
intro 4851
mp 933 1265 1265
intro 4853
intro 4854
mp 947 1265 4855
intro 4856
dne 4857
mp 933 4852 4858
intro 4859
mp 948 1265 1265
intro 4861
intro 4862
mp 950 1265 4863
intro 4864
dne 4865
mp 948 4860 4866
intro 4867
mp 950 1265 4736
intro 4869
dne 4870
mp 232 4868 4871
intro 4872
mp 951 4873 1265
mp 4762 1265 4874
intro 4875
gen 4876
mp 953 1265 4877
intro 4878
dne 4879
mp 4761 1265 4880
intro 4881
gen 4882
mp 956 1265 4883
intro 4884
dne 4885
intro 4886
gen 4887
gen 4888
mp 961 4760 4889
intro 4890
* 618 17
+ 4892 1
= 4893 148
imp 4894 89
all 4895
imp 4896 89
= 903 4892
imp 4898 89
all 4899
imp 4900 89
* 620 112
= 1131 4902
imp 4903 89
all 4904
imp 4905 89
+ 4902 1
= 4907 5
imp 4908 89
all 4909
imp 4910 89
= 1131 5
imp 4912 89
all 4913
imp 4914 89
imp 4911 4915
imp 4906 4916
= 3320 17
imp 4918 89
all 4919
imp 4920 89
= 3320 5
imp 4922 89
all 4923
imp 4924 89
imp 108 4925
imp 4921 4926
all 4927
s 148
spec 125 4929 1265
spec 4928 2688 4930
spec 4917 70 4931
+ 146 51
+ 4933 1
= 4934 4892
imp 4935 89
all 4936
imp 4937 89
= 903 4933
imp 4939 89
all 4940
imp 4941 89
+ 1129 51
= 1131 4943
imp 4944 89
all 4945
imp 4946 89
+ 4943 1
= 4948 5
imp 4949 89
all 4950
imp 4951 89
imp 4952 4915
imp 4947 4953
+ 148 51
spec 4928 4955 4930
spec 4954 2688 4956
= 4929 4955
= 902 1
imp 4959 4915
spec 110 4929 1265
spec 4960 4955 4961
* 5 112
+ 51 4963
= 1 4933
= 4933 1
+ 4963 51
* 17 127
+ 4968 1
+ 1 4968
= 4969 4970
spec 15 4963 1265
spec 4971 51 4972
+ 1 51
= 4933 4974
spec 3408 5 3409
refl 4955
law 4977
subst 4975 148 4963 4976 4978
subst 4966 4967 4964 4973 4979
subst 4965 4955 4964 4980 4978
s 4963
+ 4968 51
= 1 4983
= 4983 1
+ 4963 0
s 4986
+ 4968 0
s 4988
= 4989 193
add0 4963
law 4991
refl 4987
law 4993
subst 4990 4986 4963 4992 4994
addS 4963 0
law 4996
subst 4985 4987 4982 4995 4997
refl 4967
law 4999
subst 4984 4967 4982 4998 5000
= 902 193
refl 4929
law 5003
subst 5002 148 4963 4976 5004
subst 4959 4982 4967 5001 5005
subst 4959 4967 4964 4973 5006
subst 4959 4964 4955 4981 5007
mp 4958 4962 5008
mp 4942 4957 5009
+ 146 17
+ 5011 1
= 5012 4892
imp 5013 89
all 5014
imp 5015 89
= 4934 5011
imp 5017 89
all 5018
imp 5019 89
+ 1129 112
= 4948 5021
imp 5022 89
all 5023
imp 5024 89
+ 5021 1
= 5026 5
imp 5027 89
all 5028
imp 5029 89
imp 5030 4952
imp 5025 5031
+ 3318 51
+ 5033 1
= 5034 17
imp 5035 89
all 5036
imp 5037 89
= 5034 5
imp 5039 89
all 5040
imp 5041 89
imp 108 5042
imp 5038 5043
all 5044
+ 148 5
spec 125 4955 1265
spec 5045 5046 5047
spec 5032 2688 5048
= 147 146
imp 5050 89
all 5051
imp 5052 89
+ 1129 1
= 5054 1129
imp 5055 89
all 5056
imp 5057 89
+ 1129 5
= 4948 5059
imp 5060 89
all 5061
imp 5062 89
imp 302 5063
imp 5058 5064
+ 3318 1
= 5066 3318
imp 5067 89
all 5068
imp 5069 89
+ 3318 17
+ 5071 1
+ 3318 5
= 5072 5073
imp 5074 89
all 5075
imp 5076 89
imp 108 5077
imp 5070 5078
all 5079
* 576 252
+ 5081 1
= 5082 112
imp 5083 89
all 5084
imp 5085 89
+ 5081 17
+ 5087 1
= 5088 135
imp 5089 89
all 5090
imp 5091 89
imp 108 5092
imp 5086 5093
all 5094
all 5095
spec 144 148 1265
spec 5096 148 5097
spec 5080 51 5098
spec 5065 5 5099
spec 92 148 1265
mp 5053 5100 5101
mp 298 5102 1265
mp 5020 5049 5103
= 5046 2688
= 5011 1
imp 5106 5030
spec 110 5046 1265
spec 5107 2688 5108
+ 5 4963
= 1 4892
= 4892 1
* 3475 5
* 3529 17
= 5114 1
+ 218 148
+ 1931 146
= 5117 1
+ 5 148
+ 17 146
= 5120 25
refl 5119
law 5122
subst 5121 148 4963 4976 5123
+ 1 146
= 5117 5125
refl 5116
law 5127
subst 5126 218 5 1989 5128
subst 5118 5119 5110 5124 5129
* 3529 1
+ 55 2507
= 5131 5132
* 1962 1
+ 55 59
= 5134 5135
all 5136
spec 80 51 1265
spec 5137 112 5138
spec 5133 5 5139
subst 5115 5116 5110 5130 5140
* 1 17
= 4892 5142
= 618 1
+ 1 127
= 128 5145
spec 15 112 1265
spec 5146 51 5147
= 1 3541
= 3541 1
+ 127 0
s 5151
= 5152 193
add0 112
law 5154
refl 3508
law 5156
subst 5153 3195 112 5155 5157
addS 112 0
law 5159
subst 5150 3508 356 5158 5160
refl 3505
law 5162
subst 5149 3505 356 5161 5163
subst 5144 3505 3475 5148 5164
refl 2688
law 5166
subst 5143 356 3475 5165 5167
subst 5112 5113 5110 5141 5168
subst 5111 2688 5110 5169 5167
+ 4963 5
spec 4971 5 4972
= 5011 42
refl 5046
law 5174
subst 5173 148 4963 4976 5175
subst 5106 5171 5110 5172 5176
subst 5106 5110 2688 5170 5177
mp 5105 5109 5178
mp 5016 5104 5179
mp 4938 5010 5180
mp 4901 4932 5181
= 4907 2036
imp 5183 89
all 5184
imp 5185 89
imp 121 5186
imp 1849 5187
* 846 17
+ 5189 1
= 5190 3418
imp 5191 89
all 5192
imp 5193 89
imp 108 5194
imp 1857 5195
all 5196
* 1318 17
+ 5198 1
= 5199 148
imp 5200 89
all 5201
imp 5202 89
imp 108 5203
imp 1867 5204
all 5205
all 5206
spec 157 356 1265
spec 5207 17 5208
spec 5197 5 5209
spec 5188 1 5210
mp 901 5211 1265
mp 108 5212 1265
mp 4897 5182 5213
intro 5214
intro 5215
intro 5216
gen 5217
gen 5218
gen 5219
gen 5220
mp 914 4891 5221
intro 5222
imp 204 89
spec 616 1 1265
spec 615 5 5225
mp 5224 5226 1265
mp 186 1265 5227
intro 5228
dne 5229
intro 5230
gen 5231
gen 5232
mp 897 5223 5233
intro 5234
imp 985 89
all 5236
imp 5237 89
imp 891 5238
all 5239
imp 957 89
all 5241
imp 5242 89
ind 891
spec 5241 51 1265
spec 287 1 1265
mp 287 5245 5246
intro 5247
mp 5243 5244 5248
imp 3834 89
all 5250
imp 5251 89
spec 5250 5142 1265
s 1916
+ 5254 1
= 5255 3236
imp 5256 89
all 5257
imp 5258 89
+ 3241 1916
= 17 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
imp 5267 89
imp 3799 5268
imp 5269 89
imp 5270 89
imp 232 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 1035 5279
* 112 576
s 5281
+ 5282 1
= 5283 859
imp 5284 89
all 5285
imp 5286 89
+ 864 5281
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5287 5293
imp 5294 89
imp 5295 89
imp 2995 5296
imp 5297 89
imp 5298 89
imp 232 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 1120 5307
all 5308
spec 887 17 1265
spec 5309 5 5310
spec 5280 1 5311
mp 845 5312 1265
mp 884 5253 5313
intro 5314
mp 5252 1265 5315
intro 5316
gen 5317
mp 890 1265 5318
intro 5319
dne 5320
intro 5321
gen 5322
mp 5240 5249 5323
gen 5324
mp 893 5235 5325
intro 5326
* 127 569
s 5328
+ 5329 1
= 5330 3236
imp 5331 89
all 5332
imp 5333 89
+ 3241 5328
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 5342 89
imp 3799 5343
imp 5344 89
imp 5345 89
imp 232 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
* 252 576
s 5355
+ 5356 1
= 5357 2150
imp 5358 89
all 5359
imp 5360 89
+ 2155 5355
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 5369 89
imp 2144 5370
imp 5371 89
imp 5372 89
imp 232 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
= 7 438
imp 5382 89
all 5383
imp 5384 89
* 1 438
+ 5386 5
= 569 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5385 5392
imp 5393 89
imp 5394 251
imp 2141 5395
all 5396
all 5397
imp 5398 89
imp 5369 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 585 251
imp 2183 5407
all 5408
all 5409
imp 5410 89
imp 4024 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
= 780 749
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 746 5424
imp 5425 89
imp 5426 251
imp 740 5427
all 5428
all 5429
imp 5430 89
imp 736 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
all 5439
all 5440
spec 772 5 1265
spec 5441 1 5442
spec 770 356 5443
spec 5419 4968 5444
* 569 747
s 5446
+ 5447 1
= 5448 2192
imp 5449 89
all 5450
imp 5451 89
+ 2197 5446
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 5460 89
imp 2186 5461
imp 5462 89
imp 5463 89
imp 232 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
* 576 780
s 5473
+ 5474 1
= 5475 2236
imp 5476 89
all 5477
imp 5478 89
+ 2241 5473
= 17 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5479 5485
imp 5486 89
imp 5487 89
imp 2233 5488
imp 5489 89
imp 5490 89
imp 232 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
= 112 225
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 223 5504
imp 5505 89
= 252 1278
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 1277 5511
imp 5512 89
imp 4334 5513
imp 2183 5514
all 5515
all 5516
= 112 5453
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 5452 5522
imp 5523 89
imp 5524 89
imp 5517 5525
imp 5526 89
imp 5527 89
imp 5506 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
spec 5497 5 1265
spec 5531 1 1265
= 217 1943
imp 5536 89
all 5537
imp 5538 89
+ 4794 51
= 127 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5546 89
= 289 846
imp 5548 89
all 5549
imp 5550 89
= 289 1318
imp 5552 89
all 5553
imp 5554 89
= 7 2023
imp 5556 89
all 5557
imp 5558 89
* 1 2023
+ 5560 5
= 252 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5559 5566
imp 5567 89
imp 5568 4786
imp 5555 5569
spec 5397 0 1265
spec 5570 51 5571
spec 293 252 1265
mp 5551 5572 5573
mp 5547 5574 1265
mp 232 1265 5575
= 5 576
imp 5577 89
* 256 252
s 5579
= 1093 5580
imp 5581 89
all 5582
imp 5583 89
* 1 5580
+ 5585 1091
= 569 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5584 5591
imp 5592 89
+ 256 1
= 5594 1407
imp 5595 89
all 5596
imp 5597 89
+ 4453 1
= 5599 1496
imp 5600 89
all 5601
imp 5602 89
* 4453 569
s 5604
= 7 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 5
= 576 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
* 4453 127
s 5619
= 7 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 5
= 252 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
imp 5618 5633
imp 5603 5634
* 1 747
imp 756 5394
imp 2230 5637
all 5638
spec 5639 6 1265
spec 5635 5636 5640
= 5599 6
imp 5642 89
all 5643
imp 5644 89
imp 1677 5645
spec 175 6 1265
spec 5646 576 5647
mp 1171 5648 1265
mp 5598 5641 5649
= 722 780
imp 5651 89
all 5652
imp 5653 89
* 356 569
s 5655
= 7 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 5
= 576 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
= 1273 5605
imp 5670 89
all 5671
imp 5672 89
+ 5610 1271
= 576 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5669 5681
imp 5654 5682
* 256 576
s 5684
= 1390 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 1388
= 747 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 756 5698
imp 1386 5699
all 5700
spec 5701 5 1265
spec 5683 1 5702
mp 1171 5703 1265
all 5639
imp 2275 790
all 5706
all 5707
= 722 1496
imp 5709 89
all 5710
imp 5711 89
imp 681 5669
imp 5712 5713
imp 5708 5714
s 1476
= 169 5716
imp 5717 89
all 5718
imp 5719 89
* 168 780
s 5721
= 7 5722
imp 5723 89
all 5724
imp 5725 89
* 1 5722
+ 5727 5
= 1270 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5726 5733
imp 5734 89
imp 5735 756
imp 5720 5736
all 5737
all 5738
imp 5394 756
imp 2230 5740
imp 5739 5741
all 5742
* 168 1270
s 5744
= 7 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 5
= 1387 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
imp 5758 789
imp 568 5759
all 5760
all 5761
imp 585 789
imp 797 5763
imp 5762 5764
all 5765
all 5766
* 168 1387
s 5768
= 7 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 5
= 1476 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
= 1270 578
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 575 5787
imp 5788 89
imp 5782 5789
imp 568 5790
all 5791
all 5792
= 747 700
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 698 5798
imp 5799 89
imp 5800 5735
imp 797 5801
imp 5793 5802
all 5803
all 5804
all 5805
* 168 1476
s 5807
= 7 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 5
= 1549 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
imp 5821 585
imp 568 5822
all 5823
all 5824
imp 804 5758
imp 797 5826
imp 5825 5827
all 5828
all 5829
all 5830
all 5831
= 2635 782
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 779 5837
imp 5838 89
imp 5839 585
imp 568 5840
all 5841
all 5842
= 1476 578
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 575 5848
imp 5849 89
imp 804 5850
imp 797 5851
imp 5843 5852
all 5853
all 5854
all 5855
all 5856
all 5857
spec 813 252 1265
spec 5858 127 5859
spec 5832 112 5860
spec 5806 17 5861
spec 5767 1318 5862
spec 5743 5 5863
spec 5715 1 5864
mp 5705 5865 1265
mp 2141 5866 1265
mp 251 5867 1265
mp 5394 5704 5868
mp 5593 5650 5869
intro 5870
= 25 747
imp 5872 89
all 5873
imp 5874 89
imp 1373 89
imp 5876 1677
imp 121 5877
spec 210 5 1265
spec 5878 576 5879
= 722 6
imp 5881 89
all 5882
imp 5883 89
imp 5884 121
spec 325 5 1265
spec 5885 576 5886
mp 2141 5887 1265
mp 5875 5880 5888
mp 5578 5889 1265
mp 1171 5871 5890
mp 1105 1265 5891
intro 5892
* 17 1270
s 5894
+ 5895 1
s 6
* 5897 127
s 5898
= 5896 5899
imp 5900 89
all 5901
imp 5902 89
* 1 5899
+ 5904 5894
= 252 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5903 5910
imp 5911 89
subst 1885 5 576 1265 1887
* 2279 127
s 5914
= 1273 5915
imp 5916 89
all 5917
imp 5918 89
* 1 5915
+ 5920 1271
= 252 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
* 1407 112
s 5929
= 7 5930
imp 5931 89
all 5932
imp 5933 89
* 1 5930
+ 5935 5
= 127 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5934 5941
imp 5942 89
= 1863 5930
imp 5944 89
all 5945
imp 5946 89
+ 5935 576
= 127 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5947 5953
imp 5954 89
+ 1407 1
* 1496 127
s 5957
= 5956 5958
imp 5959 89
all 5960
imp 5961 89
* 1 5958
+ 5963 747
= 252 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5962 5969
imp 5970 89
= 7 5958
imp 5972 89
all 5973
imp 5974 89
+ 5963 5
= 252 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5975 5981
imp 5982 89
= 576 1
imp 5983 5984
imp 5971 5985
* 2226 252
s 5987
= 169 5988
imp 5989 89
all 5990
imp 5991 89
* 1 5988
+ 5993 17
= 569 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5992 5999
imp 6000 89
= 7 5988
imp 6002 89
all 6003
imp 6004 89
+ 5993 5
= 569 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
imp 6013 104
imp 6001 6014
all 6015
= 169 5656
imp 6017 89
all 6018
imp 6019 89
+ 5661 17
= 576 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6020 6026
imp 6027 89
imp 5669 104
imp 6028 6029
all 6030
all 6031
= 747 519
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 517 6037
imp 6038 89
= 747 674
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 673 6044
imp 6045 89
imp 6046 104
imp 6039 6047
all 6048
all 6049
all 6050
spec 687 112 1265
spec 6051 17 6052
spec 6032 576 6053
spec 6016 569 6054
spec 5986 1 6055
* 1407 252
s 6057
= 1863 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 576
= 569 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
= 5956 1407
imp 6072 89
all 6073
imp 6074 89
+ 1496 1
= 6076 1496
imp 6077 89
all 6078
imp 6079 89
* 1496 569
s 6081
= 7 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 5
= 576 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
imp 6095 5983
imp 6080 6096
spec 5639 576 1265
spec 6097 569 6098
spec 92 1318 1265
mp 6075 6099 6100
mp 6071 6101 1265
mp 5955 6056 6102
= 169 482
imp 6104 89
all 6105
imp 6106 89
* 1 482
+ 6108 17
= 252 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
subst 6116 5 576 1265 1265
mp 5943 6103 6117
subst 5928 569 1 6118 1265
subst 5912 576 5 5913 6119
mp 1105 1265 6120
intro 6121
mp 5578 5893 6122
intro 6123
dne 6124
intro 6125
intro 6126
gen 6127
gen 6128
mp 2144 1265 6129
mp 5369 6130 1265
intro 6131
mp 5372 5576 6132
intro 6133
mp 5375 5535 6134
intro 6135
mp 5533 5534 6136
intro 6137
intro 6138
mp 5398 1265 1265
intro 6140
intro 6141
mp 5400 1265 6142
intro 6143
dne 6144
mp 5398 6139 6145
intro 6146
mp 5369 1265 1265
intro 6148
intro 6149
mp 5400 1265 6150
intro 6151
dne 6152
mp 5369 6147 6153
intro 6154
mp 5401 6155 1265
mp 5499 1265 6156
intro 6157
gen 6158
mp 5403 1265 6159
intro 6160
dne 6161
mp 5472 1265 6162
intro 6163
gen 6164
mp 5406 5445 6165
intro 6166
dne 6167
intro 6168
mp 736 1265 1265
intro 6170
intro 6171
mp 835 1265 6172
intro 6173
dne 6174
mp 736 6169 6175
intro 6176
mp 833 1265 1265
intro 6178
intro 6179
mp 835 1265 6180
intro 6181
dne 6182
mp 833 6177 6183
intro 6184
mp 836 1265 1265
intro 6186
intro 6187
mp 838 1265 6188
intro 6189
dne 6190
mp 836 6185 6191
intro 6192
mp 838 1265 4736
intro 6194
dne 6195
mp 232 6193 6196
intro 6197
mp 839 6198 1265
mp 5381 1265 6199
intro 6200
gen 6201
mp 841 1265 6202
intro 6203
dne 6204
mp 5354 1265 6205
intro 6206
gen 6207
mp 844 1265 6208
intro 6209
dne 6210
intro 6211
gen 6212
gen 6213
gen 6214
mp 888 5327 6215
intro 6216
* 356 576
s 6218
= 7 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 5
= 747 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
imp 6232 89
all 6233
imp 789 89
all 6235
imp 6236 89
= 1270 244
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 242 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
all 6247
spec 393 569 1265
spec 6248 252 6249
spec 6237 5 6250
= 169 6219
imp 6252 89
all 6253
imp 6254 89
+ 6224 17
= 747 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6255 6261
imp 6262 89
* 618 747
s 6264
= 7 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 5
= 780 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
* 618 569
s 6279
= 169 6280
imp 6281 89
all 6282
imp 6283 89
* 1 6280
+ 6285 17
= 576 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6284 6291
imp 6292 89
= 7 6280
imp 6294 89
all 6295
imp 6296 89
+ 6285 5
= 576 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
imp 6305 104
imp 6293 6306
* 620 576
s 6308
= 169 6309
imp 6310 89
all 6311
imp 6312 89
* 1 6309
+ 6314 17
= 747 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6313 6320
imp 6321 89
= 7 6309
imp 6323 89
all 6324
imp 6325 89
+ 6314 5
= 747 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6326 6332
imp 6333 89
imp 6334 104
imp 6322 6335
all 6336
* 356 747
s 6338
= 169 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 17
= 780 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
= 7 6339
imp 6353 89
all 6354
imp 6355 89
+ 6344 5
= 780 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 104
imp 6352 6365
all 6366
all 6367
= 1270 519
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 517 6373
imp 6374 89
= 1270 674
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 673 6380
imp 6381 89
imp 6382 104
imp 6375 6383
all 6384
all 6385
all 6386
spec 687 252 1265
spec 6387 127 6388
spec 6368 17 6389
spec 6337 1 6390
spec 6307 5 6391
imp 6278 6305
imp 1687 6393
imp 740 5736
all 6395
spec 6396 17 1265
spec 6394 1 6397
mp 1657 6398 1265
mp 6232 6399 1265
mp 4452 6392 6400
mp 4624 6401 1265
subst 6278 1 5 6402 1265
mp 6263 1265 6403
intro 6404
gen 6405
mp 6234 6251 6406
intro 6407
dne 6408
intro 6409
intro 6410
intro 6411
gen 6412
gen 6413
gen 6414
gen 6415
gen 6416
gen 6417
gen 6418
mp 814 6217 6419
intro 6420
imp 421 341
imp 302 6422
all 6423
+ 252 17
+ 6425 1
= 6426 5
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
imp 6433 89
imp 302 6434
imp 6435 89
imp 6436 89
all 6437
+ 569 112
+ 6439 1
= 6440 5
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 344 6445
imp 6446 89
imp 6447 89
imp 302 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
spec 354 113 1265
spec 6453 5 6454
imp 789 251
imp 989 6456
all 6457
all 6458
imp 6459 89
imp 1072 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 756 707
imp 740 6469
all 6470
all 6471
imp 6472 89
all 6473
imp 1648 341
imp 302 6475
all 6476
= 2424 5
imp 6478 89
all 6479
imp 6480 89
imp 789 707
imp 989 6482
all 6483
all 6484
imp 6485 89
all 6486
imp 6487 89
imp 6481 6488
imp 6477 6489
imp 302 6490
= 2433 5
imp 6492 89
all 6493
imp 6494 89
imp 5735 707
imp 568 6496
all 6497
all 6498
imp 6499 89
all 6500
imp 6501 89
imp 6495 6502
imp 344 6503
imp 302 6504
all 6505
= 1387 578
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 575 6511
imp 6512 89
imp 6513 707
imp 568 6514
all 6515
all 6516
imp 6517 89
all 6518
imp 6519 89
imp 4503 6520
imp 344 6521
imp 302 6522
all 6523
all 6524
spec 720 127 1265
spec 6525 112 6526
spec 6506 17 6527
spec 6491 1 6528
mp 302 6529 1265
mp 6424 6530 1265
= 1640 6425
imp 6532 89
all 6533
imp 6534 89
= 2424 6439
imp 6536 89
all 6537
imp 6538 89
imp 6444 6481
imp 6539 6540
= 2433 17
imp 6542 89
all 6543
imp 6544 89
imp 108 6495
imp 6545 6546
all 6547
spec 125 127 1265
spec 6548 3553 6549
spec 6541 1 6550
= 3553 3553
spec 6533 5 1265
refl 3553
law 6554
mp 6552 6553 6555
intro 6556
mp 6535 6551 6557
mp 6430 6558 1265
mp 1644 6531 6559
= 1317 1176
imp 6561 89
all 6562
imp 6563 89
+ 1181 252
= 17 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6564 6570
imp 6571 89
imp 5735 251
imp 1171 6573
all 6574
all 6575
imp 6576 89
imp 6572 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
s 4902
= 619 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 127
= 5 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
= 127 5387
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 5385 6604
imp 6605 89
= 112 5387
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 5385 6611
imp 6612 89
imp 6606 6613
imp 989 6614
all 6615
all 6616
imp 6617 89
imp 6599 6618
imp 6619 89
imp 6620 89
all 6621
imp 1648 473
imp 302 6623
all 6624
= 8 569
imp 6626 89
all 6627
imp 6628 89
imp 6629 554
imp 302 6630
all 6631
* 846 127
s 6633
= 169 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 17
= 5 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
= 252 578
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 575 6652
imp 6653 89
imp 6654 592
imp 1171 6655
all 6656
all 6657
imp 6658 89
imp 6647 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 337 6664
imp 6632 6665
imp 550 6666
imp 337 425
imp 302 6668
all 6669
= 5 4617
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 4616 6675
imp 6676 89
= 569 749
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 746 6682
imp 6683 89
= 112 749
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 746 6689
imp 6690 89
imp 6684 6691
imp 568 6692
all 6693
all 6694
imp 6695 89
imp 6677 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 421 6701
imp 6670 6702
imp 417 6703
all 6704
spec 608 1 1265
spec 607 5 6706
spec 6705 112 6707
spec 6667 17 6708
mp 298 6709 1265
mp 6625 6710 1265
= 6440 17
imp 6712 89
all 6713
imp 6714 89
= 113 6439
imp 6716 89
all 6717
imp 6718 89
+ 576 127
= 128 6720
imp 6721 89
all 6722
imp 6723 89
+ 6720 1
= 6725 5
imp 6726 89
all 6727
imp 6728 89
imp 6729 692
imp 6724 6730
spec 4176 6425 4177
spec 6731 5 6732
+ 17 252
= 6734 6425
spec 6717 252 1265
spec 3502 252 3503
mp 6735 6736 6737
intro 6738
mp 6719 6733 6739
mp 6715 6740 1265
mp 117 6711 6741
= 1771 1320
imp 6743 89
all 6744
imp 6745 89
+ 1325 569
= 17 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
imp 5758 251
imp 1313 6755
all 6756
all 6757
imp 6758 89
imp 6754 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
spec 6765 1 1265
imp 789 6613
imp 989 6769
all 6770
all 6771
imp 6772 89
imp 6599 6773
imp 6774 89
spec 6580 17 1265
mp 6599 1265 1265
= 252 5662
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 5660 6782
imp 6783 89
= 127 5662
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 5660 6789
imp 6790 89
imp 6784 6791
imp 4498 6792
= 252 749
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 746 6798
imp 6799 89
imp 6684 6800
imp 1313 6801
all 6802
spec 6803 5 1265
spec 6793 1 6804
mp 989 6805 1265
* 356 780
s 6807
= 7 6808
imp 6809 89
all 6810
imp 6811 89
* 1 6808
+ 6813 5
= 1270 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6812 6819
imp 6820 89
imp 6821 6784
imp 4498 6822
imp 5758 6684
imp 1313 6824
all 6825
spec 6826 5 1265
spec 6823 1 6827
mp 989 6828 1265
mp 789 6829 1265
mp 6606 6806 6830
intro 6831
intro 6832
gen 6833
gen 6834
mp 6772 6777 6835
intro 6836
mp 6775 6776 6837
intro 6838
mp 6582 6768 6839
intro 6840
intro 6841
mp 6617 1265 1265
intro 6843
intro 6844
mp 6619 1265 6845
intro 6846
dne 6847
mp 6617 6842 6848
intro 6849
intro 6777
intro 6851
mp 6619 1265 6852
intro 6853
dne 6854
mp 6599 6850 6855
intro 6856
mp 6620 6857 1265
mp 6767 1265 6858
intro 6859
gen 6860
mp 6622 6742 6861
intro 6862
dne 6863
mp 6585 1265 6864
intro 6865
gen 6866
mp 6474 6560 6867
intro 6868
dne 6869
intro 6870
mp 6430 1265 1265
intro 6872
intro 6873
mp 6432 1265 6874
intro 6875
dne 6876
mp 6430 6871 6877
intro 6878
mp 6424 1265 1265
intro 6880
intro 6881
mp 6432 1265 6882
intro 6883
dne 6884
mp 6424 6879 6885
intro 6886
mp 6433 1265 1265
intro 6888
intro 6889
mp 6435 1265 6890
intro 6891
dne 6892
mp 6433 6887 6893
intro 6894
mp 302 1265 1265
intro 6896
intro 6897
mp 6435 1265 6898
intro 6899
dne 6900
mp 302 6895 6901
intro 6902
mp 6436 6903 1265
mp 6468 1265 6904
intro 6905
gen 6906
mp 6438 6455 6907
intro 6908
dne 6909
gen 6910
gen 6911
gen 6912
gen 6913
mp 773 6421 6914
intro 6915
= 169 127
imp 6917 89
all 6918
imp 6919 89
imp 756 6613
imp 6920 6921
all 6922
all 6923
imp 6924 89
all 6925
imp 6926 89
imp 337 6927
all 6928
spec 6928 5 1265
mp 2043 6930 2121
intro 6931
= 169 618
imp 6933 89
all 6934
imp 6935 89
imp 6936 6921
all 6937
all 6938
imp 6939 89
all 6940
imp 6941 89
imp 480 6942
imp 6928 6943
all 6944
= 2 17
imp 6946 89
all 6947
imp 6948 89
imp 236 708
all 6950
all 6951
imp 6952 89
all 6953
imp 6954 89
imp 6949 6955
ind 6928
= 0 244
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 242 6962
imp 6963 89
imp 5394 6964
imp 236 6965
all 6966
all 6967
spec 6953 0 1265
= 722 0
imp 6970 89
all 6971
imp 6972 89
imp 97 1677
imp 6973 6974
spec 1842 0 1843
spec 6975 5 6976
mp 236 6977 1265
spec 97 5 1265
mp 6949 6978 6979
mp 1834 1835 6980
intro 6981
dne 6982
intro 6983
intro 6984
gen 6985
gen 6986
mp 6968 6969 6987
intro 6988
intro 6989
mp 6956 6957 6990
mp 337 1265 1265
= 169 620
imp 6993 89
all 6994
imp 6995 89
imp 789 592
imp 6996 6997
all 6998
all 6999
imp 7000 89
all 7001
imp 7002 89
imp 5669 89
all 7004
imp 756 89
all 7006
imp 7007 89
= 780 244
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 242 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
all 7018
spec 393 252 1265
spec 7019 127 7020
spec 7008 5 7021
imp 5735 6691
imp 850 7023
all 7024
all 7025
imp 7026 89
all 7027
imp 7028 89
* 618 252
s 7030
= 169 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 17
= 5 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
imp 6800 6691
imp 740 7045
all 7046
all 7047
imp 7048 89
imp 7044 7049
imp 7050 89
imp 7051 89
all 7052
= 59 569
imp 7054 89
all 7055
imp 7056 89
imp 1648 7057
imp 302 7058
all 7059
* 620 569
s 7061
= 169 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 17
= 5 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
= 569 782
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 779 7080
imp 7081 89
= 112 782
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 779 7087
imp 7088 89
imp 7082 7089
imp 989 7090
all 7091
all 7092
imp 7093 89
imp 7075 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 1648 7099
imp 7060 7100
imp 1227 7101
= 59 576
imp 7103 89
all 7104
imp 7105 89
imp 337 7106
imp 302 7107
all 7108
= 5 6256
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 6255 7114
imp 7115 89
= 576 5728
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 5726 7121
imp 7122 89
= 112 5728
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 5726 7128
imp 7129 89
imp 7123 7130
imp 568 7131
all 7132
all 7133
imp 7134 89
imp 7116 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 6629 7140
imp 7109 7141
imp 2179 7142
all 7143
= 747 578
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 575 7149
imp 7150 89
imp 7151 592
imp 568 7152
all 7153
all 7154
imp 7155 89
imp 564 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 337 7161
imp 557 7162
imp 550 7163
all 7164
all 7165
spec 608 5 1265
spec 7166 112 7167
spec 7144 17 7168
spec 7102 1 7169
mp 417 7170 1265
= 8 576
imp 7172 89
all 7173
imp 7174 89
imp 7175 7057
imp 302 7176
spec 7177 1 1265
mp 302 7178 1265
= 128 569
imp 7180 89
all 7181
imp 7182 89
= 25 252
imp 7184 89
all 7185
imp 7186 89
imp 1644 108
imp 7187 7188
spec 125 1 1265
spec 124 112 7190
spec 7189 252 7191
mp 421 7192 1265
mp 7183 7193 1265
mp 6629 7179 7194
intro 7195
intro 7196
gen 7197
mp 428 7171 7198
= 2433 127
imp 7200 89
all 7201
imp 7202 89
imp 4503 108
imp 5875 7204
spec 124 569 7190
spec 7205 112 7206
* 618 576
s 7208
= 7 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 5
= 747 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
= 8 747
imp 7223 89
all 7224
imp 7225 89
imp 7222 7226
= 8 780
imp 7228 89
all 7229
imp 7230 89
imp 789 7231
all 7232
= 8 1270
imp 7234 89
all 7235
imp 7236 89
imp 6244 7237
all 7238
all 7239
spec 613 569 1265
spec 7240 252 7241
spec 7233 17 7242
spec 7227 1 7243
mp 5669 7244 1265
mp 7175 7207 7245
mp 7203 7246 1265
mp 421 7199 7247
imp 5758 7089
imp 3230 7249
all 7250
all 7251
imp 7252 89
all 7253
imp 7254 89
spec 7253 1 1265
= 5 252
imp 7257 89
= 722 576
imp 7259 89
all 7260
imp 7261 89
= 569 6357
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 6356 7267
imp 7268 89
= 127 6357
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 6356 7274
imp 7275 89
imp 7269 7276
imp 7262 7277
= 252 5728
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 5726 7283
imp 7284 89
imp 7123 7285
imp 1171 7286
all 7287
spec 7288 5 1265
spec 7278 1 7289
mp 740 7290 1265
* 356 1270
s 7292
= 7 7293
imp 7294 89
all 7295
imp 7296 89
* 1 7293
+ 7298 5
= 1387 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
imp 7306 7269
imp 7262 7307
imp 5782 7123
imp 1171 7309
all 7310
spec 7311 5 1265
spec 7308 1 7312
mp 740 7313 1265
mp 5735 7314 1265
mp 6800 7291 7315
intro 7316
= 25 569
imp 7318 89
all 7319
imp 7320 89
spec 5878 252 5879
spec 5885 252 5886
mp 850 7323 1265
mp 7321 7322 7324
mp 7258 7325 1265
mp 740 7317 7326
mp 6691 1265 7327
intro 7328
* 6 747
s 7330
= 169 7331
imp 7332 89
all 7333
imp 7334 89
* 1 7331
+ 7336 17
= 127 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7335 7342
imp 7343 89
subst 1885 5 252 1265 1887
* 846 780
s 7346
= 7 7347
imp 7348 89
all 7349
imp 7350 89
* 1 7347
+ 7352 5
= 1270 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
* 1318 747
s 7361
= 7 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 5
= 127 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
= 619 7347
imp 7376 89
all 7377
imp 7378 89
+ 7352 127
= 1270 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7379 7385
imp 7386 89
* 1318 1270
s 7388
= 1317 7389
imp 7390 89
all 7391
imp 7392 89
* 1 7389
+ 7394 252
= 1387 7395
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 7393 7400
imp 7401 89
= 7 7389
imp 7403 89
all 7404
imp 7405 89
+ 7394 5
= 1387 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7406 7412
imp 7413 89
imp 7414 1649
imp 7402 7415
* 1407 1387
s 7417
= 169 7418
imp 7419 89
all 7420
imp 7421 89
* 1 7418
+ 7423 17
= 1476 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
= 7 7418
imp 7432 89
all 7433
imp 7434 89
+ 7423 5
= 1476 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
imp 7443 104
imp 7431 7444
all 7445
* 356 1476
s 7447
= 169 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 17
= 1549 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
= 7 7448
imp 7462 89
all 7463
imp 7464 89
+ 7453 5
= 1549 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7465 7471
imp 7472 89
imp 7473 104
imp 7461 7474
all 7475
all 7476
= 2635 519
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 517 7482
imp 7483 89
= 2635 674
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 673 7489
imp 7490 89
imp 7491 104
imp 7484 7492
all 7493
all 7494
all 7495
spec 687 780 1265
spec 7496 747 7497
spec 7477 252 7498
spec 7446 112 7499
spec 7416 1 7500
mp 7387 7501 1265
mp 7360 7502 1265
subst 7375 112 1 7503 1265
intro 7504
* 6 1270
s 7506
= 169 7507
imp 7508 89
all 7509
imp 7510 89
* 1 7507
+ 7512 17
= 1387 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7511 7518
imp 7519 89
= 1 569
refl 252
law 7522
subst 7521 252 5 7345 7523
subst 7520 5 252 7524 1265
mp 7360 7505 7525
subst 7344 252 5 7345 7526
mp 6691 1265 7527
intro 7528
mp 7258 7329 7529
intro 7530
dne 7531
intro 7532
intro 7533
gen 7534
gen 7535
mp 7026 7256 7536
intro 7537
intro 7538
mp 7048 1265 1265
intro 7540
intro 7541
mp 7050 1265 7542
intro 7543
dne 7544
mp 7048 7539 7545
intro 7546
mp 7044 1265 1265
intro 7548
intro 7549
mp 7050 1265 7550
intro 7551
dne 7552
mp 7044 7547 7553
intro 7554
mp 7051 7555 1265
mp 7255 1265 7556
intro 7557
gen 7558
mp 7053 7248 7559
intro 7560
dne 7561
mp 7029 1265 7562
intro 7563
gen 7564
mp 7005 7022 7565
intro 7566
dne 7567
mp 7003 1265 7568
intro 7569
gen 7570
mp 6926 6992 7571
intro 7572
dne 7573
intro 7574
= 25 168
imp 7576 89
all 7577
imp 7578 89
imp 186 108
imp 7579 7580
spec 124 193 7190
spec 7581 17 7582
spec 102 1 1265
mp 102 7583 7584
mp 480 7585 1265
mp 337 7575 7586
intro 7587
intro 7588
gen 7589
mp 6945 6991 7590
mp 6929 6932 7591
intro 7592
intro 7593
intro 7594
gen 7595
gen 7596
gen 7597
gen 7598
mp 721 6916 7599
intro 7600
+ 527 5
= 7602 252
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 673 7607
imp 7608 89
+ 527 17
= 7610 252
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 517 7615
imp 7616 89
= 722 7031
imp 7618 89
all 7619
imp 7620 89
* 7031 1
+ 7622 112
= 7623 569
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7621 7628
imp 7629 89
= 7 7031
imp 7631 89
all 7632
imp 7633 89
+ 7622 5
= 7635 569
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7634 7640
imp 7641 89
imp 7642 1373
imp 7630 7643
* 7062 1
+ 7645 17
= 7646 576
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7066 7651
imp 7652 89
= 7 7062
imp 7654 89
all 7655
imp 7656 89
+ 7645 5
= 7658 576
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7657 7663
imp 7664 89
imp 7665 104
imp 7653 7666
all 7667
= 644 747
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 643 7673
imp 7674 89
= 362 747
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 360 7680
imp 7681 89
imp 7682 104
imp 7675 7683
all 7684
all 7685
spec 663 127 1265
spec 7686 237 7687
spec 7668 5 7688
spec 7644 1 7689
+ 7036 5
= 569 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7634 7696
imp 7697 89
imp 7698 7642
* 571 1
+ 7700 5
= 7701 576
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 575 7706
imp 7707 89
imp 585 7708
all 7709
= 747 244
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 242 7715
imp 7716 89
= 376 747
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 242 7722
imp 7723 89
imp 7717 7724
all 7725
all 7726
spec 668 127 1265
spec 7727 112 7728
spec 7710 17 7729
spec 7699 5 7730
mp 526 7731 1265
mp 7617 7690 7732
spec 7699 1 7730
mp 681 7734 1265
mp 7609 7733 7735
intro 7736
intro 7737
gen 7738
gen 7739
gen 7740
gen 7741
gen 7742
mp 688 7601 7743
intro 7744
mp 242 1265 1265
intro 7746
intro 7747
mp 250 1265 7748
intro 7749
dne 7750
mp 242 1265 7751
mp 248 1265 1265
intro 7753
intro 7754
mp 250 1265 7755
intro 7756
dne 7757
spec 7612 1 1265
* 485 5
+ 7760 17
= 7761 1
= 1 252
refl 127
law 7764
subst 7763 127 244 1265 7765
= 7761 42
= 527 518
spec 66 238 1265
spec 7768 1 7769
refl 376
law 7771
subst 7767 375 243 7770 7772
subst 7762 244 127 7766 7773
mp 377 7759 7774
intro 7775
mp 7614 1265 7776
intro 7777
gen 7778
mp 247 7758 7779
intro 7780
dne 7781
mp 380 7752 7782
intro 7783
intro 7784
gen 7785
gen 7786
gen 7787
gen 7788
mp 669 7745 7789
intro 7790
imp 630 89
all 7792
+ 625 17
= 626 7794
= 5145 3501
imp 7796 1374
= 3481 13
= 252 5
imp 7798 7799
all 7800
spec 46 112 1265
spec 7801 17 7802
spec 7797 625 7803
+ 4311 127
= 7805 1
= 569 1
* 620 1
+ 7808 112
+ 4311 112
= 7809 7810
imp 337 1373
imp 121 7812
spec 214 5 1265
spec 7813 1 7814
= 722 620
imp 7816 89
all 7817
imp 7818 89
= 619 846
imp 7820 89
all 7821
imp 7822 89
+ 1009 112
= 7824 569
+ 7808 127
= 7826 569
imp 7827 204
imp 7825 7828
imp 7823 7829
= 1317 1318
imp 7831 89
all 7832
imp 7833 89
+ 1175 127
= 7835 576
* 846 1
+ 7837 252
= 7838 576
imp 7839 204
imp 7836 7840
imp 7834 7841
all 7842
= 1771 1407
imp 7844 89
all 7845
imp 7846 89
+ 1319 252
= 7848 747
* 1318 1
+ 7850 17
= 7851 747
imp 7852 204
imp 7849 7853
imp 7847 7854
all 7855
all 7856
= 619 1496
imp 7858 89
all 7859
imp 7860 89
+ 1408 112
= 7862 780
* 1407 1
+ 7864 17
= 7865 780
imp 7866 204
imp 7863 7867
imp 7861 7868
all 7869
all 7870
all 7871
= 626 1270
= 629 1270
imp 7874 204
imp 7873 7875
imp 624 7876
all 7877
all 7878
all 7879
all 7880
spec 638 252 1265
spec 7881 127 7882
spec 7872 17 7883
spec 7857 112 7884
spec 7843 1 7885
spec 7830 5 7886
mp 7819 7887 1265
mp 630 7888 1265
mp 627 7889 1265
mp 108 7815 7890
= 1317 846
imp 7892 89
all 7893
imp 7894 89
= 7805 569
= 7809 569
imp 7897 337
imp 7896 7898
imp 7895 7899
= 1771 1318
imp 7901 89
all 7902
imp 7903 89
+ 1175 252
= 7905 576
+ 7837 127
= 7907 576
imp 7908 204
imp 7906 7909
imp 7904 7910
all 7911
= 1863 1407
imp 7913 89
all 7914
imp 7915 89
+ 1319 569
= 7917 747
imp 7918 7853
imp 7916 7919
all 7920
all 7921
spec 7872 112 7883
spec 7922 17 7923
spec 7912 5 7924
spec 7900 1 7925
mp 624 7926 1265
mp 627 7927 1265
mp 630 7928 1265
mp 204 7891 7929
subst 1885 5 1 7930 1887
subst 1882 1 5 7931 2470
refl 7794
law 7933
subst 7811 5 1 7932 7934
= 1 7824
refl 629
law 7937
subst 7936 629 252 1265 7938
subst 7807 629 7794 7935 7939
subst 7806 252 7794 7940 1265
mp 7795 7804 7941
mp 1250 1265 7942
intro 7943
gen 7944
mp 7793 1265 7945
intro 7946
dne 7947
mp 37 1265 7948
intro 7949
gen 7950
mp 647 1265 7951
intro 7952
dne 7953
intro 7954
mp 655 1265 1265
intro 7956
intro 7957
mp 657 1265 7958
intro 7959
dne 7960
mp 655 7955 7961
intro 7962
mp 360 1265 1265
intro 7964
intro 7965
mp 657 1265 7966
intro 7967
dne 7968
mp 360 7963 7969
intro 7970
mp 658 7971 1265
intro 7972
mp 648 1265 1265
intro 7974
intro 7975
mp 650 1265 7976
intro 7977
dne 7978
mp 648 7973 7979
intro 7980
mp 643 1265 1265
intro 7982
intro 7983
mp 650 1265 7984
intro 7985
dne 7986
mp 643 7981 7987
intro 7988
mp 651 7989 1265
intro 7990
intro 7991
gen 7992
gen 7993
gen 7994
gen 7995
mp 664 7791 7996
intro 7997
s 7805
+ 7999 1
= 8000 7805
imp 8001 89
all 8002
imp 8003 89
spec 181 626 1265
+ 7824 1
= 8006 7805
imp 8007 89
all 8008
imp 8009 89
= 8000 7824
imp 8011 89
all 8012
imp 8013 89
+ 4662 252
s 8015
+ 8016 1
+ 5189 127
= 8017 8018
imp 8019 89
all 8020
imp 8021 89
+ 8018 1
= 8023 5
imp 8024 89
all 8025
imp 8026 89
= 8017 5
imp 8028 89
all 8029
imp 8030 89
imp 8027 8031
imp 8022 8032
* 1318 127
+ 8034 569
s 8035
+ 8036 1
= 8037 17
imp 8038 89
all 8039
imp 8040 89
= 8037 5
imp 8042 89
all 8043
imp 8044 89
imp 108 8045
imp 8041 8046
all 8047
s 626
spec 125 8049 1265
spec 8048 629 8050
spec 8033 626 8051
+ 4311 620
+ 8053 1
= 8054 7824
imp 8055 89
all 8056
imp 8057 89
= 8000 8053
imp 8059 89
all 8060
imp 8061 89
+ 4662 846
= 8017 8063
imp 8064 89
all 8065
imp 8066 89
+ 8063 1
= 8068 5
imp 8069 89
all 8070
imp 8071 89
imp 8072 8031
imp 8067 8073
+ 625 618
spec 8048 8075 8050
spec 8074 629 8076
+ 4311 618
+ 8078 1
= 8079 8053
imp 8080 89
all 8081
imp 8082 89
= 8000 8078
imp 8084 89
all 8085
imp 8086 89
+ 4662 620
= 8017 8088
imp 8089 89
all 8090
imp 8091 89
+ 8088 1
= 8093 5
imp 8094 89
all 8095
imp 8096 89
imp 8097 8031
imp 8092 8098
+ 625 356
spec 8048 8100 8050
spec 8099 8075 8101
= 8049 8100
= 7999 1
imp 8104 8031
spec 110 8049 1265
spec 8105 8100 8106
= 1 8078
addS 625 112
law 8109
refl 8100
law 8111
subst 8108 8100 8049 8110 8112
mp 8103 8107 8113
mp 8087 8102 8114
+ 4311 1
= 8116 4311
imp 8117 89
all 8118
imp 8119 89
+ 4662 1
= 8121 4662
imp 8122 89
all 8123
imp 8124 89
+ 4662 5
= 8093 8126
imp 8127 89
all 8128
imp 8129 89
imp 1826 8130
imp 8125 8131
+ 8034 1
= 8133 8034
imp 8134 89
all 8135
imp 8136 89
+ 8034 17
+ 8138 1
+ 8034 5
= 8139 8140
imp 8141 89
all 8142
imp 8143 89
imp 108 8144
imp 8137 8145
all 8146
+ 6057 1
= 8148 112
imp 8149 89
all 8150
imp 8151 89
+ 6057 17
+ 8153 1
= 8154 135
imp 8155 89
all 8156
imp 8157 89
imp 108 8158
imp 8152 8159
all 8160
all 8161
spec 144 625 1265
spec 8162 625 8163
spec 8147 356 8164
spec 8132 618 8165
spec 92 625 1265
mp 8120 8166 8167
mp 624 8168 1265
mp 8083 8115 8169
mp 8062 8077 8170
+ 1009 1
= 8172 7824
imp 8173 89
all 8174
imp 8175 89
= 8054 1009
imp 8177 89
all 8178
imp 8179 89
= 8068 5189
imp 8181 89
all 8182
imp 8183 89
= 5190 5
imp 8185 89
all 8186
imp 8187 89
imp 8188 8072
imp 8184 8189
+ 8034 1318
+ 8191 1
= 8192 17
imp 8193 89
all 8194
imp 8195 89
= 8192 5
imp 8197 89
all 8198
imp 8199 89
imp 108 8200
imp 8196 8201
all 8202
spec 125 8075 1265
spec 8203 628 8204
spec 8190 629 8205
* 620 168
+ 8207 1
= 8208 1009
imp 8209 89
all 8210
imp 8211 89
= 8054 8207
imp 8213 89
all 8214
imp 8215 89
* 846 356
= 8068 8217
imp 8218 89
all 8219
imp 8220 89
+ 8217 1
= 8222 5
imp 8223 89
all 8224
imp 8225 89
imp 8226 8072
imp 8221 8227
* 618 6
spec 8203 8229 8204
spec 8228 628 8230
= 8075 8229
= 8053 1
imp 8233 8072
spec 110 8075 1265
spec 8234 8229 8235
= 1 8207
mulS 618 5
law 8238
refl 8229
law 8240
subst 8237 8229 8075 8239 8241
mp 8232 8236 8242
mp 8216 8231 8243
= 8222 1175
imp 8245 89
all 8246
imp 8247 89
imp 1677 8248
imp 4661 8249
= 1863 1318
imp 8251 89
all 8252
imp 8253 89
= 5199 1319
imp 8255 89
all 8256
imp 8257 89
imp 108 8258
imp 8254 8259
all 8260
= 5956 112
imp 8262 89
all 8263
imp 8264 89
* 1407 17
+ 8266 1
= 8267 148
imp 8268 89
all 8269
imp 8270 89
imp 108 8271
imp 8265 8272
all 8273
all 8274
spec 157 618 1265
spec 8275 618 8276
spec 8261 6 8277
spec 8250 1 8278
mp 4657 8279 4695
mp 186 8280 1265
mp 8212 8244 8281
mp 8180 8206 8282
= 629 629
spec 8174 17 1265
mp 8284 8285 7938
intro 8286
mp 8176 8283 8287
mp 8058 8171 8288
mp 8014 8052 8289
= 629 626
= 7824 1
imp 8292 8027
spec 110 629 1265
spec 8293 626 8294
= 1 7805
refl 626
law 8297
subst 8296 626 252 1265 8298
subst 8292 252 626 8299 1265
mp 8291 8295 8300
mp 8010 8290 8301
mp 8004 8005 8302
intro 8303
mp 186 8304 5227
intro 8305
dne 8306
intro 8307
intro 8308
intro 8309
gen 8310
gen 8311
gen 8312
gen 8313
gen 8314
gen 8315
mp 639 7998 8316
intro 8317
imp 1882 89
spec 210 1 1265
spec 209 5 8320
imp 345 337
spec 206 5 1265
spec 8322 1 8323
mp 200 8324 1265
mp 204 8321 8325
subst 1882 1 5 1265 2470
mp 104 1815 8327
mp 108 1265 8328
intro 8329
mp 8319 8326 8330
intro 8331
gen 8332
gen 8333
mp 617 8318 8334
intro 8335
+ 5 243
= 8337 127
spec 7185 243 1265
* 5 485
+ 17 8340
= 8341 1
spec 1966 243 1967
subst 8342 244 127 7766 8343
mp 8338 8339 8344
intro 8345
mp 7187 1265 8346
intro 8347
gen 8348
mp 247 7758 8349
intro 8350
dne 8351
intro 8352
gen 8353
gen 8354
gen 8355
gen 8356
mp 614 8336 8357
intro 8358
= 7 127
imp 8360 89
all 8361
imp 8362 89
* 6 252
s 8364
* 8365 1
* 7031 17
s 8367
= 8366 8368
imp 8369 89
all 8370
imp 8371 89
imp 8363 8372
all 8373
imp 8374 89
all 8375
imp 204 425
imp 302 8377
all 8378
* 6 569
s 8380
* 8381 1
* 5656 17
s 8383
= 8382 8384
imp 8385 89
all 8386
imp 8387 89
imp 480 8388
all 8389
imp 8390 89
all 8391
imp 8392 89
imp 8379 8393
imp 417 8394
spec 499 17 1265
spec 8395 5 8396
mp 550 8397 1265
mp 557 8398 1265
+ 7036 112
= 5 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 7621 8405
imp 8406 89
imp 756 6691
imp 740 8408
all 8409
all 8410
imp 8411 89
imp 8407 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
s 7760
* 484 252
+ 8419 17
* 8418 8420
+ 252 8421
= 8422 519
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 517 8427
imp 8428 89
* 7062 112
s 8430
* 7061 576
+ 8432 127
* 8431 8433
+ 576 8434
= 8435 578
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 575 8440
imp 8441 89
imp 585 8442
imp 568 8443
all 8444
all 8445
imp 8446 89
imp 8429 8447
imp 8448 89
s 375
* 237 127
+ 8451 5
* 8450 8452
+ 127 8453
spec 8415 8454 1265
= 25 484
imp 8456 89
all 8457
imp 8458 89
imp 121 5884
spec 175 5 1265
spec 8460 237 8461
= 128 484
imp 8463 89
all 8464
imp 8465 89
= 25 127
imp 8467 89
all 8468
imp 8469 89
= 113 252
imp 8471 89
all 8472
imp 8473 89
imp 1644 121
imp 8474 8475
= 128 17
imp 8477 89
all 8478
imp 8479 89
imp 108 692
imp 8480 8481
all 8482
spec 125 5 1265
spec 8483 112 8484
spec 8476 237 8485
mp 8470 8486 1265
+ 2022 1
= 8488 484
imp 8489 89
all 8490
imp 8491 89
= 128 2022
imp 8493 89
all 8494
imp 8495 89
* 51 252
= 1640 8497
imp 8498 89
all 8499
imp 8500 89
+ 8497 1
= 8502 5
imp 8503 89
all 8504
imp 8505 89
imp 8506 1644
imp 8501 8507
= 2424 17
imp 8509 89
all 8510
imp 8511 89
imp 108 6481
imp 8512 8513
all 8514
spec 125 112 1265
spec 8515 1942 8516
spec 8508 237 8517
= 112 1942
imp 1649 1644
spec 110 112 1265
spec 8520 1942 8521
= 1 2022
spec 56 112 1265
refl 1942
law 8525
subst 8523 1942 112 8524 8526
mp 8519 8522 8527
mp 8496 8518 8528
= 128 127
imp 8530 89
all 8531
imp 8532 89
= 289 356
imp 8534 89
all 8535
imp 8536 89
= 289 618
imp 8538 89
all 8539
imp 8540 89
= 8502 625
imp 8542 89
all 8543
imp 8544 89
imp 1644 8545
imp 8541 8546
= 289 620
imp 8548 89
all 8549
imp 8550 89
+ 1931 1
= 8552 1009
imp 8553 89
all 8554
imp 8555 89
imp 108 8556
imp 8551 8557
all 8558
= 8552 148
imp 8560 89
all 8561
imp 8562 89
imp 108 8563
imp 550 8564
all 8565
all 8566
spec 157 51 1265
spec 8567 168 8568
spec 8559 112 8569
spec 8547 112 8570
spec 293 17 1265
mp 8537 8571 8572
spec 92 112 1265
mp 8533 8573 8574
mp 8492 8529 8575
mp 8466 8487 8576
mp 8459 8462 8577
mp 517 1265 8578
* 1 8452
+ 8580 127
* 8581 238
+ 8582 5
= 8454 8583
spec 8424 8581 1265
s 527
* 8586 8420
+ 252 8587
* 1 8420
+ 8589 252
* 8590 485
+ 8591 17
= 8588 8592
s 7622
* 7030 569
+ 8595 5
* 8594 8596
+ 569 8597
* 1 8596
+ 8599 569
* 8600 7031
+ 8601 5
= 8598 8602
all 8603
s 7645
* 7061 17
+ 8606 5
* 8605 8607
+ 17 8608
* 1 8607
+ 8610 17
* 8611 7062
+ 8612 5
= 8609 8613
all 8614
all 8615
spec 512 237 1265
spec 8616 127 8617
spec 8604 5 8618
spec 8593 1 8619
mp 8584 8585 8620
intro 8621
mp 8426 8579 8622
intro 8623
mp 8429 1265 8624
= 7700 8434
imp 8626 89
all 8627
imp 8628 89
* 6219 1
= 8630 5
imp 8631 89
all 8632
imp 8633 89
+ 747 5
= 8635 6256
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 6255 8640
imp 8641 89
imp 8634 8642
imp 6263 8643
+ 8595 112
* 8368 8645
= 169 6265
imp 8647 89
all 8648
imp 8649 89
+ 6270 17
= 780 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
* 6265 1
= 8659 5
imp 8660 89
all 8661
imp 8662 89
+ 780 5
= 8664 8651
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8650 8669
imp 8670 89
imp 8663 8671
imp 8658 8672
all 8673
= 169 6808
imp 8675 89
all 8676
imp 8677 89
+ 6813 17
= 1270 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8678 8684
imp 8685 89
* 6808 1
= 8687 5
imp 8688 89
all 8689
imp 8690 89
+ 1270 5
= 8692 8679
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8678 8697
imp 8698 89
imp 8691 8699
imp 8686 8700
all 8701
all 8702
= 1387 519
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 517 8708
imp 8709 89
+ 1387 5
= 8711 519
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 517 8716
imp 8717 89
imp 531 8718
imp 8710 8719
all 8720
all 8721
all 8722
spec 545 569 1265
spec 8723 252 8724
spec 8703 5 8725
spec 8674 1 8726
spec 8644 8646 8727
mp 585 8728 1265
= 7700 8431
imp 8730 89
all 8731
imp 8732 89
* 846 576
s 8734
* 8735 127
s 8736
= 8630 8737
imp 8738 89
all 8739
imp 8740 89
* 8737 5
= 8630 8742
imp 8743 89
all 8744
imp 8745 89
imp 8741 8746
= 8659 17
imp 8748 89
all 8749
imp 8750 89
= 8659 69
imp 8752 89
all 8753
imp 8754 89
imp 8751 8755
all 8756
spec 322 8365 1265
spec 8757 8368 8758
spec 8747 8645 8759
= 7 569
imp 8761 89
all 8762
imp 8763 89
* 6 576
s 8765
* 8766 1
= 8767 8737
imp 8768 89
all 8769
imp 8770 89
imp 8764 8771
spec 8772 5 1265
mp 568 8773 1265
mp 8733 8760 8774
mp 8629 8729 8775
intro 8776
intro 8777
gen 8778
gen 8779
mp 8446 8625 8780
intro 8781
mp 8449 8455 8782
intro 8783
mp 8417 1265 8784
intro 8785
gen 8786
mp 8376 8399 8787
intro 8788
dne 8789
intro 8790
intro 8791
intro 8792
gen 8793
gen 8794
gen 8795
gen 8796
mp 609 8359 8797
intro 8798
mp 517 1265 1265
intro 8800
intro 8801
mp 525 1265 8802
intro 8803
dne 8804
mp 517 1265 8805
mp 523 1265 1265
intro 8807
intro 8808
mp 525 1265 8809
intro 8810
dne 8811
+ 569 17
= 8813 8400
imp 8814 89
all 8815
imp 8816 89
= 7622 17
imp 8818 89
all 8819
+ 576 112
+ 7067 127
= 8821 8822
imp 8823 89
all 8824
imp 8825 89
* 8 7031
+ 8827 112
= 8813 8828
spec 8824 8 1265
* 18 7062
+ 8831 127
= 3501 8832
* 5 7031
+ 8834 112
= 1 576
refl 569
law 8837
subst 8836 569 8835 1265 8838
* 17 7062
+ 8840 127
+ 8841 1
= 8842 8832
* 7062 5
= 1 8844
refl 7622
law 8846
subst 8845 7622 17 1265 8847
subst 4048 17 7622 8848 4056
+ 8841 8844
= 8850 1
* 127 252
* 1 8852
* 5 8852
+ 253 112
+ 8854 8855
+ 5 8856
+ 2130 8857
+ 8853 8858
+ 1 8859
= 1 8832
= 8832 1
+ 8854 253
+ 5 8863
+ 2130 8864
+ 8853 8865
+ 1 8866
+ 8867 112
* 252 569
* 5 8869
* 17 8869
+ 8871 4046
+ 17 8872
+ 915 8873
+ 8870 8874
+ 5 8875
+ 8876 127
= 8877 1
+ 8866 112
+ 1 8879
+ 8875 127
+ 5 8881
= 8882 8
= 8881 1
+ 8865 112
+ 8853 8885
+ 8874 127
+ 8870 8887
+ 8870 1
= 8888 8889
= 8887 1
+ 8864 112
+ 2130 8892
+ 8873 127
+ 915 8894
+ 915 1
= 8895 8896
= 8894 1
+ 8863 112
+ 5 8899
+ 8872 127
+ 17 8901
= 8902 25
+ 8872 1
+ 4046 1
+ 8871 8905
= 8904 8906
* 569 576
* 112 8908
+ 8909 5
+ 8910 1
+ 8909 8
= 8911 8912
all 8913
spec 23 8854 1265
spec 8914 253 8915
spec 8907 112 8916
refl 8900
law 8918
subst 8903 8899 8856 8917 8919
+ 8873 1
+ 17 8904
= 8921 8922
+ 112 8
= 159 8924
all 8925
spec 23 5 1265
spec 8926 8863 8927
spec 8923 112 8928
subst 8898 8900 8857 8920 8929
refl 8893
law 8931
subst 8897 8892 8857 8930 8932
+ 8874 1
+ 915 8921
= 8934 8935
* 17 576
+ 8937 5
+ 8938 1
+ 8937 8
= 8939 8940
all 8941
spec 23 2130 1265
spec 8942 8864 8943
spec 8936 112 8944
subst 8891 8893 8858 8933 8945
refl 8886
law 8947
subst 8890 8885 8858 8946 8948
+ 8875 1
+ 8870 8934
= 8950 8951
* 17 8908
+ 8953 5
+ 8954 1
+ 8953 8
= 8955 8956
all 8957
spec 23 8853 1265
spec 8958 8865 8959
spec 8952 112 8960
subst 8884 8886 8859 8949 8961
refl 8880
law 8963
subst 8883 8879 8859 8962 8964
+ 8876 1
+ 5 8950
= 8966 8967
spec 23 1 1265
spec 22 8866 8969
spec 8968 112 8970
subst 8878 8880 8860 8965 8971
= 8832 5145
= 8831 1
+ 8852 252
+ 51 8975
* 13 8976
+ 5 17
+ 8869 569
+ 51 8979
* 8978 8980
= 8981 1
+ 8853 2130
+ 1 8983
+ 8984 8864
+ 8870 915
+ 5 8986
+ 8987 8873
= 8988 1
+ 8983 8864
+ 1 8990
+ 8986 8873
+ 5 8992
= 8993 8
+ 8986 1
+ 8870 8896
= 8995 8996
spec 8958 2130 8959
spec 8997 8864 8998
refl 8991
law 9000
subst 8994 8990 8866 8999 9001
+ 8987 1
+ 5 8995
= 9003 9004
spec 22 8983 8969
spec 9005 8864 9006
subst 8989 8991 8867 9002 9007
* 1 8976
* 5 8976
+ 9009 9010
* 5 8980
* 17 8980
+ 9012 9013
= 9014 1
+ 8984 9010
+ 8987 9013
= 9017 9003
= 9013 1
* 5 51
* 5 8975
+ 9020 9021
* 17 51
* 17 8979
+ 9023 9024
= 9025 1
+ 5 9021
+ 17 9024
= 9028 25
+ 8869 1
* 17 9030
+ 8871 70
= 9031 9032
* 112 8
+ 148 311
= 9034 9035
all 9036
spec 74 5 1265
spec 9037 8852 9038
spec 9033 252 9039
refl 9027
law 9041
subst 9029 9021 8863 9040 9042
+ 1 9024
= 9025 9044
refl 9022
law 9046
subst 9045 9020 5 3163 9047
subst 9026 9027 8864 9043 9048
* 17 289
+ 9023 70
= 9050 9051
spec 9037 51 9038
spec 9052 8975 9053
subst 9019 9022 8864 9049 9054
refl 9016
law 9056
subst 9018 9010 8864 9055 9057
+ 1 9013
= 9014 9059
= 9012 1
* 1 8975
+ 52 9062
* 5 8979
+ 9020 9064
= 9065 1
+ 1 9062
+ 5 9064
= 9068 8
* 5 9030
+ 8870 59
= 9070 9071
spec 74 1 1265
spec 73 8852 9073
spec 9072 252 9074
refl 9067
law 9076
subst 9069 9062 8983 9075 9077
+ 1 9064
= 9065 9079
spec 53 1 1265
refl 9063
law 9082
subst 9080 52 1 9081 9083
subst 9066 9067 8984 9078 9084
* 5 289
+ 9020 59
= 9086 9087
spec 73 51 9073
spec 9088 8975 9089
subst 9061 9063 8984 9085 9090
refl 9011
law 9092
subst 9060 9009 8984 9091 9093
subst 9015 9016 8985 9058 9094
* 8978 1
+ 59 70
= 9096 9097
spec 80 1 1265
spec 79 5 9099
spec 9098 8976 9100
subst 8982 9011 8985 9095 9101
subst 8982 8985 8867 9008 9102
* 13 7031
* 8978 7062
= 9105 9096
= 7062 1
+ 8975 51
+ 8979 51
= 9109 1
+ 51 252
+ 8852 9111
+ 8869 289
+ 51 9030
= 9113 9114
+ 8908 8
+ 8908 1
+ 5 9117
= 9116 9118
all 9119
spec 34 8852 1265
spec 9120 51 9121
spec 9115 252 9122
+ 8852 3543
+ 569 51
+ 8869 9125
= 9126 9030
+ 1 569
= 2424 9128
spec 15 252 1265
spec 9129 51 9130
refl 9124
law 9132
subst 9127 3543 9111 9131 9133
+ 8979 1
+ 8869 2424
= 9135 9136
+ 8908 5
+ 9138 1
= 9139 9116
all 9140
spec 23 8852 1265
spec 9141 252 9142
spec 9137 51 9143
subst 9110 9124 9112 9134 9144
subst 9110 9112 8976 9123 9145
s 8975
= 1 9109
+ 8975 0
s 9149
+ 8979 0
s 9151
= 9152 193
add0 8975
law 9154
refl 9150
law 9156
subst 9153 9149 8975 9155 9157
addS 8975 0
law 9159
subst 9110 9150 9147 9158 9160
refl 9108
law 9162
subst 9148 9108 9147 9161 9163
= 7062 193
= 7061 1
* 3529 252
* 9111 569
= 9168 1
+ 252 8852
spec 9129 8852 9130
+ 8497 8852
* 51 569
+ 9173 8869
+ 1 8869
= 9174 9175
spec 56 252 1265
refl 9172
law 9178
subst 9176 8497 252 9177 9179
* 9111 1
+ 55 2129
= 9181 9182
spec 5137 127 5138
spec 9183 252 9184
subst 9169 9172 9170 9180 9185
subst 9169 9170 8975 9171 9186
= 7061 3276
= 620 1
= 1 3543
= 3543 1
= 3074 193
add0 127
law 9193
refl 5152
law 9195
subst 9192 5151 127 9194 9196
addS 127 0
law 9198
subst 9191 5152 618 9197 9199
refl 3541
law 9201
subst 9190 3541 618 9200 9202
subst 9189 3541 3529 3546 9203
refl 7030
law 9205
subst 9188 618 3529 9204 9206
subst 9166 9167 8975 9187 9207
refl 7031
law 9209
subst 9165 7030 8975 9208 9210
subst 9107 9147 9108 9164 9211
subst 9107 9108 8976 9146 9212
refl 9104
law 9214
subst 9106 7031 8976 9213 9215
= 8831 7067
spec 1966 1 1967
refl 8827
law 9219
subst 9217 8 13 9218 9220
subst 8974 9104 8977 9216 9221
subst 8974 8977 8867 9103 9222
refl 8828
law 9224
subst 8973 8827 8867 9223 9225
subst 8862 8868 8860 8972 9226
subst 8861 8828 8860 9227 9225
+ 8857 8984
+ 4046 127
+ 8871 9230
+ 17 9231
+ 9232 8987
= 9233 1
+ 2130 8856
+ 8853 9235
+ 1 9236
+ 5 9237
+ 915 9231
+ 8870 9239
+ 5 9240
+ 17 9241
= 9242 1
+ 5 9236
+ 1 9244
+ 17 9240
+ 5 9246
= 9247 8
= 9246 1
+ 5 9235
+ 8853 9250
+ 17 9239
+ 8870 9252
= 9253 8889
+ 17 8896
+ 915 25
= 9255 9256
+ 5 113
= 8924 9258
all 9259
spec 34 5 1265
spec 9260 2130 9261
spec 9257 8856 9262
refl 9251
law 9264
subst 9254 9250 8858 9263 9265
+ 17 8889
+ 8870 25
= 9267 9268
spec 9260 8853 9261
spec 9269 9235 9270
subst 9249 9251 8859 9266 9271
refl 9245
law 9273
subst 9248 9244 8859 9272 9274
spec 9260 1 9261
spec 32 9236 9276
subst 9243 9245 8860 9275 9277
+ 8856 8984
+ 5 9279
+ 9231 8987
+ 17 9281
= 9282 25
= 9281 1
+ 2130 8855
+ 8853 9285
+ 1 9286
+ 8854 9287
+ 915 9230
+ 8870 9289
+ 5 9290
+ 8871 9291
= 9292 1
+ 8854 9286
+ 1 9294
+ 8871 9290
+ 5 9296
= 9297 8
= 9296 1
+ 8854 9285
+ 8853 9300
+ 8871 9289
+ 8870 9302
= 9303 8889
+ 8871 8896
+ 8871 1
+ 915 9306
= 9305 9307
+ 8909 1
+ 5 9309
= 8912 9310
all 9311
spec 34 8854 1265
spec 9312 2130 9313
spec 9308 8855 9314
refl 9301
law 9316
subst 9304 9300 9235 9315 9317
+ 8871 8889
+ 8870 9306
= 9319 9320
spec 9312 8853 9313
spec 9321 9285 9322
subst 9299 9301 9236 9318 9323
refl 9295
law 9325
subst 9298 9294 9236 9324 9326
+ 8871 8
+ 5 9306
= 9328 9329
spec 9312 1 9313
spec 9330 9286 9331
subst 9293 9295 9237 9327 9332
+ 8855 8984
+ 8854 9334
+ 9230 8987
+ 8871 9336
= 9337 9306
= 9336 1
+ 2130 112
+ 8853 9340
+ 1 9341
+ 253 9342
+ 915 127
+ 8870 9344
+ 5 9345
+ 4046 9346
= 9347 1
+ 253 9341
+ 1 9349
+ 4046 9345
+ 5 9351
= 9352 8
= 9351 1
+ 253 9340
+ 8853 9355
+ 4046 9344
+ 8870 9357
= 9358 8889
+ 4046 8896
+ 915 8905
= 9360 9361
+ 5281 8
+ 5281 1
+ 5 9364
= 9363 9365
all 9366
spec 34 253 1265
spec 9367 2130 9368
spec 9362 112 9369
refl 9356
law 9371
subst 9359 9355 9285 9370 9372
+ 4046 8889
+ 8870 8905
= 9374 9375
spec 9367 8853 9368
spec 9376 9340 9377
subst 9354 9356 9286 9373 9378
refl 9350
law 9380
subst 9353 9349 9286 9379 9381
+ 4046 8
+ 5 8905
= 9383 9384
spec 9367 1 9368
spec 9385 9341 9386
subst 9348 9350 9287 9382 9387
+ 112 8984
+ 253 9389
+ 127 8987
+ 4046 9391
= 9392 8905
= 9391 1
+ 112 8983
+ 1 9395
+ 127 8986
+ 5 9397
= 9398 8
= 9397 1
+ 112 2130
+ 8853 9401
+ 127 915
+ 8870 9403
= 9404 8889
spec 5146 2130 5147
refl 9402
law 9407
subst 9405 9401 9340 9406 9408
+ 127 8889
+ 8870 128
= 9410 9411
+ 252 8
+ 5 1640
= 9413 9414
all 9415
spec 34 112 1265
spec 9416 8853 9417
spec 9412 2130 9418
subst 9400 9402 9341 9409 9419
refl 9396
law 9421
subst 9399 9395 9341 9420 9422
spec 9416 1 9417
spec 3536 8983 9424
subst 9394 9396 9342 9423 9425
refl 9390
law 9427
subst 9393 9389 9342 9426 9428
+ 9230 1
+ 4046 128
= 9430 9431
+ 5281 5
+ 9433 1
= 9434 9363
all 9435
spec 23 253 1265
spec 9436 112 9437
spec 9432 8984 9438
subst 9339 9390 9343 9429 9439
subst 9339 9343 9287 9388 9440
refl 9335
law 9442
subst 9338 9334 9287 9441 9443
+ 9231 1
+ 8871 9430
= 9445 9446
spec 8914 8855 8915
spec 9447 8984 9448
subst 9284 9335 9288 9444 9449
subst 9284 9288 9237 9333 9450
refl 9280
law 9452
subst 9283 9279 9237 9451 9453
+ 9232 1
+ 17 9445
= 9455 9456
spec 8926 8856 8927
spec 9457 8984 9458
subst 9234 9280 9238 9454 9459
subst 9234 9238 8860 9278 9460
+ 8857 7622
+ 9232 8844
= 9463 9455
= 8844 1
* 8976 1
* 8980 5
= 9467 1
* 8975 1
+ 55 9469
* 8979 5
+ 218 9471
= 9472 1
+ 1 9469
+ 5 9471
= 9475 8
= 9471 1
* 8852 1
+ 9478 2129
* 8869 5
+ 9480 2044
= 9481 1
+ 8853 2129
+ 8870 2044
= 9484 8889
* 569 1
= 9486 3276
spec 66 252 1265
spec 9487 1 9488
refl 9483
law 9490
subst 9485 2129 2130 9489 9491
+ 1 2044
= 9481 9493
= 9480 1
* 127 2130
* 252 915
= 9497 1
* 3407 252
* 253 1
* 5 2129
= 9500 9501
spec 85 127 3403
spec 9502 252 9503
* 2507 252
* 3418 569
= 9506 3276
spec 2131 1 2132
refl 9505
law 9509
subst 9507 2507 3407 9508 9510
= 1 9506
* 2044 1
* 569 59
= 9513 9514
all 9515
spec 86 127 1265
spec 9516 1 9517
spec 3421 252 9518
subst 9512 9505 9496 9519 9510
subst 9498 9505 9499 9511 9520
subst 9498 9499 8853 9504 9521
* 127 2129
* 252 2044
= 9524 2129
refl 9523
law 9526
subst 9525 2129 2130 9489 9527
* 8869 1
* 252 9486
= 9529 9530
spec 9516 252 9517
spec 9531 1 9532
subst 9495 9523 9496 9528 9533
subst 9495 9496 8853 9522 9534
refl 9479
law 9536
subst 9494 9478 8853 9535 9537
subst 9482 9483 8983 9492 9538
* 8979 1
+ 9529 9486
= 9540 9541
* 9138 1
* 8908 1
+ 9544 59
= 9543 9545
all 9546
spec 80 8852 1265
spec 9547 252 9548
spec 9542 1 9549
subst 9477 9479 8983 9539 9550
refl 9474
law 9552
subst 9476 9469 8983 9551 9553
+ 1 9471
= 9472 9555
spec 56 1 1265
refl 9470
law 9558
subst 9556 55 1 9557 9559
subst 9473 9474 8984 9554 9560
* 8980 1
+ 55 9540
= 9562 9563
spec 5137 8975 5138
spec 9564 1 9565
subst 9468 9470 8984 9561 9566
= 8844 64
subst 9568 7031 8976 9213 8847
subst 9465 9466 8984 9567 9569
refl 9462
law 9571
subst 9464 7622 8984 9570 9572
+ 1 8844
= 8850 9574
= 8841 1
= 8841 5145
= 8840 1
= 8840 70
refl 8834
law 9580
subst 9579 7031 8976 9213 9581
subst 9578 9010 8864 9055 9582
refl 8835
law 9584
subst 9577 8834 8864 9583 9585
subst 9576 8892 8857 8930 9586
+ 8835 7622
refl 9588
law 9589
subst 9575 8835 8857 9587 9590
subst 8851 9462 9229 9573 9591
subst 8851 9229 8860 9461 9592
subst 8851 8860 8828 9228 9593
subst 8843 7622 17 8849 9594
subst 8833 8835 569 8839 9595
mp 8829 8830 9596
intro 9597
mp 8826 1265 9598
intro 9599
gen 9600
mp 8820 1265 9601
intro 9602
dne 9603
mp 8817 1265 9604
intro 9605
gen 9606
mp 522 8812 9607
intro 9608
dne 9609
mp 536 8806 9610
intro 9611
intro 9612
intro 9613
gen 9614
gen 9615
gen 9616
gen 9617
gen 9618
mp 546 8799 9619
intro 9620
+ 3070 17
* 723 9622
+ 112 9623
= 9624 1
* 1 4963
* 17 112
* 1 9627
* 112 112
* 17 9629
* 1 9630
+ 17 9627
+ 5 9632
+ 9631 9633
+ 9628 9634
+ 9626 9635
+ 64 9636
* 5 9622
+ 9638 112
* 9639 618
+ 9640 17
= 1 9641
= 9641 1
+ 9631 9632
+ 9628 9644
+ 9626 9645
+ 64 9646
+ 9647 5
* 5 17
* 5 4968
* 112 127
* 5 9651
* 127 127
* 112 9653
* 5 9654
+ 112 9651
+ 9655 9656
+ 9652 9657
+ 9650 9658
+ 9649 9659
+ 9660 17
= 9661 1
+ 9646 5
+ 64 9663
+ 9659 17
+ 9649 9665
+ 9649 1
= 9666 9667
= 9665 1
+ 9645 5
+ 9626 9670
+ 9658 17
+ 9650 9672
+ 9650 1
= 9673 9674
= 9672 1
+ 9644 5
+ 9628 9677
+ 9657 17
+ 9652 9679
+ 9652 1
= 9680 9681
= 9679 1
+ 9632 5
+ 9631 9684
+ 9656 17
+ 9655 9686
+ 9655 1
= 9687 9688
= 9686 1
+ 5 9627
+ 17 9691
+ 112 25
+ 17 113
= 9693 9694
spec 3537 5 3538
spec 9695 9627 9696
+ 9627 5
+ 17 9698
+ 9651 17
+ 112 9700
= 9701 113
+ 9651 1
+ 1 9651
= 9703 9704
spec 15 9627 1265
spec 9705 5 9706
refl 9699
law 9708
subst 9702 9698 9691 9707 9709
+ 9656 1
+ 112 9703
= 9711 9712
spec 3556 9627 3557
spec 9713 5 9714
subst 9690 9699 9692 9710 9715
subst 9690 9692 9633 9697 9716
refl 9685
law 9718
subst 9689 9684 9633 9717 9719
+ 9657 1
+ 9655 9711
= 9721 9722
* 252 252
* 127 9724
* 17 9725
+ 9726 5
+ 9727 1
+ 9726 8
= 9728 9729
all 9730
spec 23 9631 1265
spec 9731 9632 9732
spec 9723 5 9733
subst 9683 9685 9634 9720 9734
refl 9678
law 9736
subst 9682 9677 9634 9735 9737
+ 9658 1
+ 9652 9721
= 9739 9740
* 17 8852
+ 9742 5
+ 9743 1
+ 9742 8
= 9744 9745
all 9746
spec 23 9628 1265
spec 9747 9644 9748
spec 9741 5 9749
subst 9676 9678 9635 9738 9750
refl 9671
law 9752
subst 9675 9670 9635 9751 9753
+ 9659 1
+ 9650 9739
= 9755 9756
* 17 854
+ 9758 5
+ 9759 1
+ 9758 8
= 9760 9761
all 9762
spec 23 9626 1265
spec 9763 9645 9764
spec 9757 5 9765
subst 9669 9671 9636 9754 9766
refl 9664
law 9768
subst 9668 9663 9636 9767 9769
+ 9660 1
+ 9649 9755
= 9771 9772
+ 9698 1
+ 9627 8
= 9774 9775
all 9776
spec 23 64 1265
spec 9777 9646 9778
spec 9773 5 9779
subst 9662 9664 9637 9770 9780
= 9641 42
= 9640 1
+ 9628 17
+ 64 9784
* 9785 3475
+ 9652 112
+ 9649 9787
* 9788 3529
= 9789 1
+ 64 9626
+ 9791 9645
+ 9649 9650
+ 9793 1
+ 9649 9674
= 9794 9795
spec 9777 9626 9778
spec 9796 9645 9797
* 64 3475
* 9784 3475
+ 9799 9800
* 9649 3529
* 9787 3529
+ 9802 9803
= 9804 1
+ 9791 9800
+ 9793 9803
= 9807 9794
= 9803 1
+ 9628 9631
+ 9810 9632
+ 9652 9655
+ 9812 1
+ 9652 9688
= 9813 9814
spec 9747 9631 9748
spec 9815 9632 9816
* 9628 3475
* 17 3475
+ 9818 9819
* 9652 3529
* 112 3529
+ 9821 9822
= 9823 1
+ 9810 9819
+ 9812 9822
= 9826 9813
= 9822 1
+ 9023 9627
* 112 51
+ 9830 9651
= 9831 9704
spec 53 17 1265
refl 9829
law 9834
subst 9832 9023 17 9833 9835
* 112 289
+ 9830 311
= 9837 9838
* 127 8
+ 2036 2507
= 9840 9841
all 9842
spec 74 17 1265
spec 9843 51 9844
spec 9839 112 9845
subst 9828 9829 9632 9836 9846
refl 9825
law 9848
subst 9827 9819 9632 9847 9849
+ 1 9822
= 9823 9851
= 9821 1
* 9628 51
* 9628 112
+ 9854 9855
* 9652 51
* 9652 127
+ 9857 9858
= 9859 1
+ 9628 9855
+ 9652 9858
= 9862 9681
= 9858 1
* 9627 112
* 1 9865
* 9651 127
* 5 9867
= 9868 59
* 9651 1
* 112 2507
= 9870 9871
all 3417
spec 86 17 1265
spec 9873 112 9874
spec 9872 112 9875
refl 9866
law 9877
subst 9869 9865 9630 9876 9878
* 9652 1
* 5 9870
= 9880 9881
spec 85 9627 3403
spec 9882 112 9883
subst 9864 9866 9631 9879 9884
refl 9861
law 9886
subst 9863 9855 9631 9885 9887
+ 1 9858
= 9859 9889
spec 53 9628 1265
refl 9856
law 9892
subst 9890 9854 9628 9891 9893
subst 9860 9861 9810 9888 9894
* 9652 289
+ 9857 9880
= 9896 9897
* 9742 8
* 9742 5
* 9742 1
+ 9900 9901
= 9899 9902
all 9903
spec 74 9628 1265
spec 9904 51 9905
spec 9898 112 9906
subst 9853 9856 9810 9895 9907
refl 9820
law 9909
subst 9852 9818 9810 9908 9910
subst 9824 9825 9811 9850 9911
* 9787 1
+ 9880 311
= 9913 9914
* 9743 1
+ 9901 59
= 9916 9917
all 9918
spec 80 9628 1265
spec 9919 17 9920
spec 9915 3475 9921
subst 9809 9820 9811 9912 9922
subst 9809 9811 9645 9817 9923
refl 9806
law 9925
subst 9808 9800 9645 9924 9926
+ 1 9803
= 9804 9928
= 9802 1
* 64 51
* 64 112
+ 9931 9932
* 9649 51
* 9649 127
+ 9934 9935
= 9936 1
+ 64 9932
+ 9649 9935
= 9939 9667
* 9649 1
* 5 70
= 9941 9942
spec 85 5 3403
spec 9943 112 9944
refl 9938
law 9946
subst 9940 9932 9626 9945 9947
+ 1 9935
= 9936 9949
spec 53 64 1265
refl 9933
law 9952
subst 9950 9931 64 9951 9953
subst 9937 9938 9791 9948 9954
* 9649 289
+ 9934 9941
= 9956 9957
* 9627 8
* 9627 5
* 9627 1
+ 9960 9961
= 9959 9962
all 9963
spec 74 64 1265
spec 9964 51 9965
spec 9958 112 9966
subst 9930 9933 9791 9955 9967
refl 9801
law 9969
subst 9929 9799 9791 9968 9970
subst 9805 9806 9792 9927 9971
* 9788 1
+ 9941 9913
= 9973 9974
* 9698 1
+ 9961 59
= 9976 9977
all 9978
spec 80 64 1265
spec 9979 9784 9980
spec 9975 3475 9981
subst 9790 9801 9792 9972 9982
subst 9790 9792 9647 9798 9983
* 9785 356
* 9788 618
= 9986 9973
refl 9985
law 9988
subst 9987 356 3475 5165 9989
* 1 618
= 9640 9991
= 9639 1
+ 64 9628
+ 9994 17
+ 9649 9652
+ 9996 1
+ 9649 9681
= 9997 9998
spec 9777 9628 9778
spec 9999 17 10000
= 9639 3501
= 9638 1
* 1 9691
* 5 25
+ 9649 59
= 10005 10006
spec 73 5 9073
spec 10007 9627 10008
= 9638 59
= 9622 1
= 9622 42
spec 3408 17 3409
refl 502
law 10014
subst 10012 406 9627 10013 10015
subst 10011 9698 9691 9707 10016
refl 505
law 10018
subst 10010 502 9691 10017 10019
subst 10003 10004 9994 10009 10020
refl 506
law 10022
subst 10002 505 9994 10021 10023
subst 9993 9995 9785 10001 10024
refl 507
law 10026
subst 9992 506 9785 10025 10027
subst 9783 9985 9786 9990 10028
subst 9783 9786 9647 9984 10029
refl 508
law 10031
subst 9782 507 9647 10030 10032
subst 9643 9648 9637 9781 10033
subst 9642 508 9637 10034 10032
+ 9631 9691
+ 9628 10036
+ 9626 10037
+ 64 10038
+ 17 10039
+ 17 9651
+ 9655 10041
+ 9652 10042
+ 9650 10043
+ 9649 10044
+ 112 10045
= 10046 1
+ 17 10038
+ 64 10048
+ 112 10044
+ 9649 10050
= 10051 9667
= 10050 1
+ 17 10037
+ 9626 10054
+ 112 10043
+ 9650 10056
= 10057 9674
= 10056 1
+ 17 10036
+ 9628 10060
+ 112 10042
+ 9652 10062
= 10063 9681
= 10062 1
+ 9631 9692
+ 112 10041
+ 9655 10067
= 10068 9688
refl 10066
law 10070
subst 10069 9692 9633 9697 10071
+ 112 9688
+ 9655 113
= 10073 10074
spec 3537 9631 3538
spec 10075 9691 10076
subst 10065 10066 9634 10072 10077
refl 10061
law 10079
subst 10064 10060 9634 10078 10080
+ 112 9681
+ 9652 113
= 10082 10083
spec 3537 9628 3538
spec 10084 10036 10085
subst 10059 10061 9635 10081 10086
refl 10055
law 10088
subst 10058 10054 9635 10087 10089
+ 112 9674
+ 9650 113
= 10091 10092
spec 3537 9626 3538
spec 10093 10037 10094
subst 10053 10055 9636 10090 10095
refl 10049
law 10097
subst 10052 10048 9636 10096 10098
+ 112 9667
+ 9649 113
= 10100 10101
spec 3537 64 3538
spec 10102 10038 10103
subst 10047 10049 9637 10099 10104
= 9624 113
= 9623 1
+ 1 1036
+ 51 10108
* 10109 9691
+ 5 1928
+ 51 10111
* 10112 10041
= 10113 1
+ 9626 9810
+ 64 10115
+ 9691 10116
+ 9650 9812
+ 9649 10118
+ 10041 10119
= 10120 1
+ 9631 9627
+ 9628 10122
+ 9626 10123
+ 64 10124
+ 5 10125
+ 9655 9651
+ 9652 10127
+ 9650 10128
+ 9649 10129
+ 17 10130
= 10131 1
+ 5 10124
+ 64 10133
+ 17 10129
+ 9649 10135
= 10136 9667
= 10135 1
+ 5 10123
+ 9626 10139
+ 17 10128
+ 9650 10141
= 10142 9674
= 10141 1
+ 5 10122
+ 9628 10145
+ 17 10127
+ 9652 10147
= 10148 9681
+ 17 9688
+ 9655 25
= 10150 10151
spec 9260 9631 9261
spec 10152 9627 10153
refl 10146
law 10155
subst 10149 10145 10036 10154 10156
+ 17 9681
+ 9652 25
= 10158 10159
spec 9260 9628 9261
spec 10160 10122 10161
subst 10144 10146 10037 10157 10162
refl 10140
law 10164
subst 10143 10139 10037 10163 10165
+ 17 9674
+ 9650 25
= 10167 10168
spec 9260 9626 9261
spec 10169 10123 10170
subst 10138 10140 10038 10166 10171
refl 10134
law 10173
subst 10137 10133 10038 10172 10174
+ 17 9667
+ 9649 25
= 10176 10177
spec 9260 64 9261
spec 10178 10124 10179
subst 10132 10134 10039 10175 10180
+ 9627 10116
+ 5 10182
+ 9651 10119
+ 17 10184
= 10185 25
= 10184 1
+ 9627 10115
+ 64 10188
+ 9651 10118
+ 9649 10190
= 10191 9667
= 10190 1
+ 9627 9810
+ 9626 10194
+ 9651 9812
+ 9650 10196
= 10197 9674
= 10196 1
+ 9627 9631
+ 9628 10200
+ 9651 9655
+ 9652 10202
= 10203 9681
spec 9705 9631 9706
refl 10201
law 10206
subst 10204 10200 10122 10205 10207
+ 9651 9681
+ 9652 9703
= 10209 10210
+ 8852 8
+ 8852 1
+ 5 10213
= 10212 10214
all 10215
spec 34 9627 1265
spec 10216 9628 10217
spec 10211 9631 10218
subst 10199 10201 10123 10208 10219
refl 10195
law 10221
subst 10198 10194 10123 10220 10222
+ 9651 9674
+ 9650 9703
= 10224 10225
spec 10216 9626 10217
spec 10226 9810 10227
subst 10193 10195 10124 10223 10228
refl 10189
law 10230
subst 10192 10188 10124 10229 10231
+ 9651 9667
+ 9649 9703
= 10233 10234
spec 10216 64 10217
spec 10235 10115 10236
subst 10187 10189 10125 10232 10237
refl 10183
law 10239
subst 10186 10182 10125 10238 10240
+ 10041 1
+ 17 9703
= 10242 10243
spec 8926 9627 8927
spec 10244 10116 10245
subst 10121 10183 10126 10241 10246
subst 10121 10126 10039 10181 10247
* 51 9691
* 10108 9691
+ 10249 10250
* 51 10041
* 10111 10041
+ 10252 10253
= 10254 1
+ 9691 10250
+ 10041 10253
= 10257 10242
= 10253 1
+ 9626 9631
+ 9994 10260
+ 9650 9655
+ 9996 10262
= 10263 1
+ 9628 10260
+ 64 10265
+ 9652 10262
+ 9649 10267
= 10268 9667
+ 9652 9674
+ 9650 9681
= 10270 10271
+ 9742 1
+ 5 10273
= 9745 10274
all 10275
spec 34 9628 1265
spec 10276 9626 10277
spec 10272 9631 10278
refl 10266
law 10280
subst 10269 10265 10115 10279 10281
spec 9999 10260 10000
subst 10264 10266 10116 10282 10283
* 1036 9691
+ 10004 10285
* 5 10041
* 1928 10041
+ 10287 10288
= 10289 1
+ 9994 10285
+ 9996 10288
= 10292 9997
= 10288 1
* 1036 5
* 1036 9627
+ 10295 10296
* 1928 17
* 1928 9651
+ 10298 10299
= 10300 1
+ 9626 10296
+ 9650 10299
= 10303 9674
= 10299 1
* 112 9627
* 1 10306
* 127 9651
* 5 10308
= 10309 59
= 10308 1
* 406 112
* 3070 127
= 10313 3407
refl 10312
law 10315
subst 10314 406 9627 10013 10316
= 1 10313
* 3070 1
* 127 311
= 10319 10320
spec 3422 17 3423
spec 10321 112 10322
subst 10318 10312 10306 10323 10316
subst 10311 10312 9865 10317 10324
subst 10311 9865 9630 9876 10325
refl 10307
law 10327
subst 10310 10306 9630 10326 10328
spec 3402 9627 3404
subst 10305 10307 9631 10329 10330
refl 10302
law 10332
subst 10304 10296 9631 10331 10333
+ 1 10299
= 10300 10335
= 10298 1
* 1 148
* 5 146
= 10339 59
refl 10338
law 10341
subst 10340 148 4963 4976 10342
spec 3402 5 3404
subst 10337 10338 9626 10343 10344
refl 10297
law 10346
subst 10336 10295 9626 10345 10347
subst 10301 10302 10260 10334 10348
* 1928 25
+ 10298 3400
= 10350 10351
* 1906 8
* 1906 5
* 1906 1
+ 10354 10355
= 10353 10356
all 10357
spec 74 1036 1265
spec 10358 5 10359
spec 10352 9627 10360
subst 10294 10297 10260 10349 10361
refl 10291
law 10363
subst 10293 10285 10260 10362 10364
+ 1 10288
= 10289 10366
refl 10286
law 10368
subst 10367 10004 9994 10009 10369
subst 10290 10291 10261 10365 10370
* 10111 1
+ 59 3400
= 10372 10373
spec 79 1036 9099
spec 10374 9691 10375
subst 10259 10286 10261 10371 10376
subst 10259 10261 10116 10284 10377
refl 10256
law 10379
subst 10258 10250 10116 10378 10380
+ 1 10253
= 10254 10382
= 10252 1
* 51 9627
+ 218 10385
* 51 9651
+ 1931 10387
= 10388 1
+ 5 10385
+ 17 10387
= 10391 25
spec 56 9627 1265
refl 10390
law 10394
subst 10392 10385 9627 10393 10395
+ 1 10387
= 10388 10397
refl 10386
law 10399
subst 10398 218 5 1989 10400
subst 10389 10390 9691 10396 10401
* 51 25
+ 1931 55
= 10403 10404
* 51 8
+ 218 55
= 10406 10407
all 10408
spec 74 51 1265
spec 10409 5 10410
spec 10405 9627 10411
subst 10384 10386 9691 10402 10412
refl 10251
law 10414
subst 10383 10249 9691 10413 10415
subst 10255 10256 10117 10381 10416
* 10112 1
+ 55 10372
= 10418 10419
spec 5137 10108 5138
spec 10420 9691 10421
subst 10114 10251 10117 10417 10422
subst 10114 10117 10039 10248 10423
* 10109 502
* 10112 9622
= 10426 10418
refl 10425
law 10428
subst 10427 502 9691 10017 10429
* 1 9622
= 9623 10431
= 723 1
+ 10108 51
+ 10111 51
= 10435 1
+ 51 1036
+ 1 10437
+ 5 289
+ 51 8
= 10439 10440
spec 34 1 1265
spec 33 51 10442
spec 10441 1036 10443
+ 1036 51
+ 1 10445
+ 1928 51
+ 5 10447
= 10448 8
+ 1928 1
+ 1 1928
= 10450 10451
spec 15 1036 1265
spec 10452 51 10453
refl 10446
law 10455
subst 10449 10445 10437 10454 10456
+ 10111 1
+ 5 10450
= 10458 10459
spec 22 1036 8969
spec 10460 51 10461
subst 10436 10446 10438 10457 10462
subst 10436 10438 10109 10444 10463
s 10108
= 1 10435
+ 10108 0
s 10467
+ 10111 0
s 10469
= 10470 193
add0 10108
law 10472
refl 10468
law 10474
subst 10471 10467 10108 10473 10475
addS 10108 0
law 10477
subst 10436 10468 10465 10476 10478
refl 10434
law 10480
subst 10466 10434 10465 10479 10481
= 723 193
= 625 1
* 3475 1
* 3529 5
= 10486 1
+ 55 311
+ 218 2036
= 10489 1
+ 1 311
+ 5 2036
= 10492 8
refl 10491
law 10494
subst 10493 311 1036 3410 10495
+ 1 2036
= 10489 10497
refl 10488
law 10499
subst 10498 55 1 9557 10500
subst 10490 10491 10108 10496 10501
spec 5133 1 5139
subst 10487 10488 10108 10502 10503
= 625 64
refl 361
law 10506
subst 10505 356 3475 5165 10507
subst 10484 10485 10108 10504 10508
refl 501
law 10510
subst 10483 361 10108 10509 10511
subst 10433 10465 10434 10482 10512
subst 10433 10434 10109 10464 10513
refl 503
law 10515
subst 10432 501 10109 10514 10516
subst 10107 10425 10110 10430 10517
subst 10107 10110 10039 10424 10518
refl 504
law 10520
subst 10106 503 10039 10519 10521
subst 9625 10040 9637 10105 10522
subst 9625 9637 508 10035 10523
gen 10524
gen 10525
gen 10526
gen 10527
mp 513 9621 10528
intro 10529
imp 480 8372
all 10531
imp 10532 89
all 10533
imp 10534 89
imp 204 10535
all 10536
spec 10536 1 1265
spec 92 1 1265
mp 92 10538 10539
intro 10540
imp 360 8372
all 10542
imp 10543 89
all 10544
imp 10545 89
imp 436 10546
imp 10536 10547
all 10548
= 7 0
imp 10550 89
all 10551
imp 10552 89
imp 10553 491
all 10554
imp 10555 89
all 10556
imp 10557 89
imp 97 10558
ind 10536
* 6 112
s 10561
* 10562 1
* 238 0
s 10564
= 10563 10565
imp 10566 89
all 10567
imp 10568 89
imp 10553 10569
all 10570
spec 10556 0 1265
imp 97 186
imp 236 10573
spec 1680 0 1681
spec 10574 1 10575
mp 10553 10576 1265
mp 97 10577 4191
mp 180 1667 10578
intro 10579
dne 10580
intro 10581
gen 10582
mp 10571 10572 10583
intro 10584
intro 10585
mp 10559 10560 10586
spec 7581 5 7582
mp 102 10588 7584
mp 436 10589 1265
mp 204 1265 10590
= 7 618
imp 10592 89
all 10593
imp 10594 89
* 7062 17
s 10596
= 8382 10597
imp 10598 89
all 10599
imp 10600 89
imp 10595 10601
all 10602
imp 10603 89
all 10604
imp 10605 89
* 441 5
= 10607 8594
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
= 113 112
imp 10614 89
all 10615
imp 10616 89
* 571 5
= 10618 8605
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 8363 10625
imp 8533 10626
imp 7060 10627
imp 1227 10628
imp 6629 7106
imp 302 10630
all 10631
* 742 5
s 8630
= 10633 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 436 10641
imp 7187 10642
imp 10632 10643
imp 2179 10644
all 10645
= 59 747
imp 10647 89
all 10648
imp 10649 89
imp 421 10650
imp 302 10651
all 10652
* 775 5
* 6339 1
s 10655
= 10654 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 436 10663
imp 432 10664
imp 10653 10665
imp 2225 10666
all 10667
all 10668
spec 457 112 1265
spec 10669 17 10670
spec 10646 17 10671
spec 10629 5 10672
mp 417 10673 1265
mp 428 10674 1265
spec 92 17 1265
mp 10617 10675 10676
mp 797 10677 1265
= 7 620
imp 10679 89
all 10680
imp 10681 89
* 8735 17
s 10683
= 8767 10684
imp 10685 89
all 10686
imp 10687 89
imp 10682 10688
all 10689
imp 10690 89
all 10691
imp 10692 89
= 7 846
imp 10694 89
all 10695
imp 10696 89
* 7331 1
* 7362 17
s 10699
= 10698 10700
imp 10701 89
all 10702
imp 10703 89
imp 10697 10704
all 10705
imp 10706 89
all 10707
imp 10708 89
* 127 10684
+ 10710 17
* 8735 10711
s 10712
= 8767 10713
imp 10714 89
all 10715
imp 10716 89
imp 10682 10717
all 10718
* 17 8594
+ 10720 1
spec 10707 10721 1265
* 775 1
= 10723 5
imp 10724 89
all 10725
imp 10726 89
s 8844
* 8431 10728
* 112 10728
+ 10730 5
* 7062 10731
s 10732
= 1 10713
* 8735 1
s 10735
* 127 10736
+ 10737 1
* 8735 10738
s 10739
* 8737 10736
= 10740 10741
* 7362 1
s 10743
* 5 10744
+ 10745 1
* 7362 10746
s 10747
* 7362 5
s 10749
* 10750 10744
= 10748 10751
all 10752
spec 468 7062 1265
spec 10753 112 10754
spec 10742 5 10755
refl 10733
law 10757
subst 10734 10733 10729 10756 10758
= 1 127
imp 10760 89
* 8737 10684
= 8767 10762
imp 10763 89
all 10764
imp 10765 89
* 7362 252
s 10767
= 10723 10768
imp 10769 89
all 10770
imp 10771 89
* 10768 5
= 10723 10773
imp 10774 89
all 10775
imp 10776 89
imp 10772 10777
= 8687 17
imp 10779 89
all 10780
imp 10781 89
= 8687 69
imp 10783 89
all 10784
imp 10785 89
imp 10782 10786
all 10787
* 193 569
s 10789
spec 322 10790 1265
spec 10788 8431 10791
spec 10778 10728 10792
= 7 252
imp 10794 89
all 10795
imp 10796 89
= 10698 10768
imp 10798 89
all 10799
imp 10800 89
imp 8764 10801
spec 10802 1 1265
spec 209 127 8320
spec 325 1 1265
spec 324 127 10805
mp 10682 10806 1265
mp 1648 10804 10807
mp 10761 10808 1265
mp 10797 10803 10809
mp 8771 10793 10810
mp 10766 1265 10811
intro 10812
* 7362 112
s 10814
* 10768 10815
= 10698 10816
imp 10817 89
all 10818
imp 10819 89
subst 1882 1 127 1265 2470
* 846 747
s 10822
* 10823 1
= 10824 5
imp 10825 89
all 10826
imp 10827 89
* 10728 8431
= 1 10762
* 8737 1
* 1 8737
= 10831 10832
spec 66 8431 1265
spec 10833 10728 10834
refl 10729
law 10836
subst 10830 10729 10829 10835 10837
* 6309 1
= 10839 10684
imp 10840 89
all 10841
imp 10842 89
= 10824 10815
imp 10844 89
all 10845
imp 10846 89
* 10815 5
= 10824 10848
imp 10849 89
all 10850
imp 10851 89
imp 10847 10852
* 1318 780
s 10854
* 10855 1
= 10856 17
imp 10857 89
all 10858
imp 10859 89
= 10856 69
imp 10861 89
all 10862
imp 10863 89
imp 10860 10864
all 10865
spec 322 6280 1265
spec 10866 10728 10867
spec 10853 8431 10868
* 6280 17
= 10870 10728
spec 10841 17 1265
mp 10871 10872 1265
intro 10873
mp 10843 10869 10874
subst 10828 10829 10729 10838 10875
subst 10820 127 1 10821 10876
mp 10766 1265 10877
intro 10878
mp 10761 10813 10879
intro 10880
dne 10881
subst 10727 10729 10733 10759 10882
intro 10883
gen 10884
mp 10719 10722 10885
intro 10886
mp 10709 1265 10887
intro 10888
gen 10889
mp 10610 1265 10890
intro 10891
dne 10892
mp 10693 1265 10893
intro 10894
gen 10895
mp 10613 10678 10896
intro 10897
dne 10898
mp 10606 1265 10899
intro 10900
gen 10901
mp 10534 10591 10902
intro 10903
dne 10904
intro 10905
intro 10906
gen 10907
mp 10549 10587 10908
mp 10537 10541 10909
intro 10910
intro 10911
gen 10912
gen 10913
mp 500 10530 10914
intro 10915
* 17 4929
+ 10917 5
* 112 10918
s 10919
= 10920 1
* 17 17
* 5 10922
* 1 10923
+ 5142 9649
+ 10924 10925
+ 51 10926
s 406
* 10928 4929
= 1 10929
= 10929 1
+ 51 9649
+ 51 5142
* 10932 10933
+ 51 9627
* 10935 4964
= 10936 1
+ 10924 9649
+ 10933 10938
* 5 9630
+ 10940 9627
+ 4964 10941
= 10942 1
+ 5142 10938
+ 51 10944
+ 4963 10941
+ 51 10946
= 10947 289
+ 10940 1
+ 4963 10949
+ 4963 1
+ 10940 10951
= 10950 10952
+ 4968 8
+ 5 4969
= 10954 10955
all 10956
spec 34 5142 1265
spec 10957 10924 10958
spec 10953 9649 10959
refl 10945
law 10961
subst 10948 10944 10926 10960 10962
+ 4964 1
+ 51 10951
= 10964 10965
+ 1962 1
= 10967 10440
all 10968
spec 23 51 1265
spec 10969 5142 10970
spec 10966 10938 10971
subst 10943 10945 10927 10963 10972
* 51 10933
* 9649 10933
+ 10974 10975
* 51 4964
* 9627 4964
+ 10977 10978
= 10979 1
+ 10933 10975
+ 4964 10978
= 10982 10964
= 10978 1
+ 9649 10924
+ 9627 1
+ 1 9627
= 10986 10987
spec 15 9649 1265
spec 10988 10924 10989
* 9649 5142
+ 9934 10991
* 9627 51
* 9627 4963
+ 10993 10994
= 10995 1
+ 9649 10991
+ 9627 10994
= 10998 10986
= 10994 1
* 1 10922
* 5 11001
* 5 9629
* 17 11003
= 11004 1
* 64 10922
spec 9943 10922 9944
* 59 10922
* 69 9629
* 1 9629
= 11009 11010
= 70 5142
spec 66 5 1265
spec 11012 1 11013
refl 11008
law 11015
subst 11011 59 64 11014 11016
= 1 11009
* 148 1
* 112 59
= 11019 11020
all 11021
spec 86 5 1265
spec 11022 1 11023
spec 84 10922 11024
subst 11018 11008 11002 11025 11016
subst 11005 11008 11006 11017 11026
subst 11005 11006 10924 11007 11027
* 17 5142
* 5 11029
* 112 4963
* 17 11031
= 11032 70
= 11031 1
* 5142 17
* 4963 1
* 5 311
= 11036 11037
spec 85 17 3403
spec 11038 17 11039
* 70 17
* 148 112
= 11042 1036
= 311 1036
spec 66 17 1265
spec 11044 1 11045
refl 11041
law 11047
subst 11043 70 5142 11046 11048
= 1 11042
spec 9873 1 9874
spec 11021 17 11051
subst 11050 11041 11029 11052 11048
subst 11034 11041 11035 11049 11053
subst 11034 11035 11001 11040 11054
refl 11030
law 11056
subst 11033 11029 11001 11055 11057
* 17 311
= 9961 11059
spec 11022 17 11023
spec 11060 5142 11061
subst 11000 11030 11002 11058 11062
subst 11000 11002 10924 11028 11063
refl 10997
law 11065
subst 10999 10991 10924 11064 11066
+ 1 10994
= 10995 11068
spec 53 9649 1265
refl 10992
law 11071
subst 11069 9934 9649 11070 11072
subst 10996 10997 10985 11067 11073
* 9627 289
+ 10993 9961
= 11075 11076
* 9651 8
* 9651 5
+ 11079 9870
= 11078 11080
all 11081
spec 74 9649 1265
spec 11082 51 11083
spec 11077 5142 11084
subst 10984 10992 10985 11074 11085
subst 10984 10985 10938 10990 11086
refl 10981
law 11088
subst 10983 10975 10938 11087 11089
+ 1 10978
= 10979 11091
= 10977 1
* 51 51
* 51 5142
+ 11094 11095
* 51 4963
+ 11094 11097
= 11098 1
+ 51 11095
+ 51 11097
= 11101 289
spec 56 5142 1265
refl 11100
law 11104
subst 11102 11095 5142 11103 11105
+ 1 11097
= 11098 11107
spec 56 51 1265
refl 11096
law 11110
subst 11108 11094 51 11109 11111
subst 11099 11100 10933 11106 11112
* 51 289
+ 11094 55
= 11114 11115
spec 10409 51 10410
spec 11116 5142 11117
subst 11093 11096 10933 11113 11118
refl 10976
law 11120
subst 11092 10974 10933 11119 11121
subst 10980 10981 10939 11090 11122
* 10935 1
+ 55 9961
= 11124 11125
spec 5137 9649 5138
spec 11126 10933 11127
subst 10937 10976 10939 11123 11128
subst 10937 10939 10927 10973 11129
* 10932 459
* 10935 4929
= 11132 11124
= 4929 1
+ 5142 51
+ 1 4963
= 10951 11136
spec 15 5142 1265
spec 11137 51 11138
s 5142
= 1 4967
= 4967 1
+ 5142 0
s 11143
= 4987 193
add0 5142
law 11146
refl 11144
law 11148
subst 11145 11143 5142 11147 11149
addS 5142 0
law 11151
subst 11142 11144 11140 11150 11152
refl 11135
law 11154
subst 11141 11135 11140 11153 11155
= 4929 193
refl 459
law 11158
subst 11157 70 5142 11046 11159
subst 11134 11140 11135 11156 11160
subst 11134 11135 10933 11139 11161
refl 11131
law 11163
subst 11133 459 10933 11162 11164
* 1 4929
= 10929 11166
= 10928 1
+ 9649 51
spec 10988 51 10989
s 9649
+ 9627 51
= 1 11172
= 11172 1
+ 9649 0
s 11175
+ 9627 0
s 11177
= 11178 193
add0 9649
law 11180
refl 11176
law 11182
subst 11179 11175 9649 11181 11183
addS 9649 0
law 11185
subst 11174 11176 11171 11184 11186
refl 11169
law 11188
subst 11173 11169 11171 11187 11189
= 10928 193
spec 11044 5 11045
refl 464
law 11193
subst 11191 69 9649 11192 11194
subst 11168 11171 11169 11190 11195
subst 11168 11169 10932 11170 11196
refl 465
law 11198
subst 11167 464 10932 11197 11199
subst 10931 11131 10934 11165 11200
subst 10931 10934 10927 11130 11201
subst 10930 465 10927 11202 11199
+ 10926 51
+ 4963 9627
+ 10940 11205
+ 11206 51
= 11207 1
+ 51 10925
+ 10924 11209
+ 10940 289
+ 51 10949
= 11211 11212
* 17 9654
+ 11214 8
+ 11214 1
+ 5 11216
= 11215 11217
all 11218
spec 34 10924 1265
spec 11219 51 11220
spec 11213 10925 11221
+ 10925 51
+ 10924 11223
+ 11205 51
+ 10940 11225
= 11226 10949
= 11225 1
+ 5142 10932
+ 4963 289
= 11230 10965
spec 10957 51 10958
spec 11231 9649 11232
+ 5142 11169
+ 4963 11172
= 11235 10951
refl 11234
law 11237
subst 11236 11169 10932 11170 11238
+ 11205 1
+ 4963 10986
= 11240 11241
+ 4968 5
+ 11243 1
= 11244 10954
all 11245
spec 23 5142 1265
spec 11246 9649 11247
spec 11242 51 11248
subst 11228 11234 11229 11239 11249
subst 11228 11229 11209 11233 11250
refl 11224
law 11252
subst 11227 11223 11209 11251 11253
+ 11206 1
+ 10940 11240
= 11255 11256
+ 11214 5
+ 11258 1
= 11259 11215
all 11260
spec 23 10924 1265
spec 11261 10925 11262
spec 11257 51 11263
subst 11208 11224 11210 11254 11264
subst 11208 11210 10927 11222 11265
s 10926
= 1 11207
+ 10926 0
s 11269
+ 11206 0
s 11271
= 11272 193
add0 10926
law 11274
refl 11270
law 11276
subst 11273 11269 10926 11275 11277
addS 10926 0
law 11279
subst 11208 11270 11267 11278 11280
refl 11204
law 11282
subst 11268 11204 11267 11281 11283
= 10920 193
= 10919 1
* 1 9649
+ 11287 5
+ 1 11288
* 17 11289
* 5 9627
+ 11291 17
+ 5 11292
* 112 11293
= 11294 1
* 17 11288
+ 70 11296
* 112 11292
+ 148 11298
= 11299 1
+ 5142 11296
+ 4963 11298
= 11302 10951
= 11298 1
* 17 11287
+ 11305 69
* 112 11291
+ 11307 406
= 11308 1
+ 10924 69
+ 10940 406
= 11311 10949
refl 11310
law 11313
subst 11312 69 9649 11192 11314
+ 1 406
= 11308 11316
= 11307 1
* 17 9649
* 1 11319
* 5 10306
= 11321 59
= 10306 1
* 9649 17
spec 11060 17 11061
* 69 17
= 10312 1036
refl 11326
law 11328
subst 11327 69 9649 11192 11329
= 1 10312
* 406 1
* 112 70
= 11332 11333
spec 9873 5 9874
spec 11334 17 11335
subst 11331 11326 11319 11336 11329
subst 11323 11326 11324 11330 11337
subst 11323 11324 10923 11325 11338
refl 11320
law 11340
subst 11322 11319 10923 11339 11341
* 5142 9649
spec 11038 9649 11039
* 70 9649
* 148 9627
= 11346 9628
refl 11345
law 11348
subst 11347 70 5142 11046 11349
= 1 11346
spec 11021 9649 11051
subst 11351 11345 11305 11352 11349
subst 11318 11345 11343 11350 11353
subst 11318 11343 11320 11344 11354
subst 11318 11320 10924 11342 11355
refl 11306
law 11357
subst 11317 11305 10924 11356 11358
subst 11309 11310 10938 11315 11359
+ 11291 1
* 112 11361
+ 11307 311
= 11362 11363
spec 9843 11287 9844
spec 11364 5 11365
subst 11304 11306 10938 11360 11366
refl 11301
law 11368
subst 11303 11296 10938 11367 11369
+ 1 11298
= 11299 11371
refl 11297
law 11373
subst 11372 70 5142 11046 11374
subst 11300 11301 10944 11370 11375
spec 9843 1 9844
spec 9036 11288 11377
subst 11295 11297 10944 11376 11378
subst 11295 10944 10926 10960 11379
= 10919 311
= 10918 1
+ 11288 1
+ 11292 5
= 11384 1
+ 11287 13
+ 11291 8
+ 5 11361
= 11387 11388
* 17 9651
+ 11390 8
+ 11390 1
+ 5 11392
= 11391 11393
all 11394
spec 34 11287 1265
spec 11395 1 11396
spec 11389 5 11397
+ 11287 8
+ 11291 18
= 11400 11361
refl 11399
law 11402
subst 11401 8 13 9218 11403
+ 11292 1
+ 11291 25
= 11405 11406
+ 11390 5
+ 11408 1
= 11409 11391
all 11410
spec 23 11287 1265
spec 11411 5 11412
spec 11407 1 11413
subst 11385 11399 11386 11404 11414
subst 11385 11386 11289 11398 11415
= 10918 13
= 10917 1
* 5 10933
* 17 4964
= 11420 1
+ 5 11287
spec 1966 11287 1967
* 5 5142
+ 9020 11424
* 17 4963
+ 9023 11426
= 11427 1
+ 5 11424
+ 17 11426
= 11430 25
= 11426 1
* 64 17
spec 9943 17 9944
* 59 17
* 69 112
= 11436 1036
refl 11435
law 11438
subst 11437 59 64 11014 11439
= 1 11436
spec 84 17 11024
subst 11441 11435 11424 11442 11439
subst 11432 11435 11433 11440 11443
subst 11432 11433 11287 11434 11444
refl 11429
law 11446
subst 11431 11424 11287 11445 11447
+ 1 11426
= 11427 11449
refl 11425
law 11451
subst 11450 9020 5 3163 11452
subst 11428 11429 11422 11448 11453
spec 9052 5142 9053
subst 11421 11425 11422 11454 11455
subst 11421 11422 11288 11423 11456
= 10917 70
refl 460
law 11459
subst 11458 459 10933 11162 11460
subst 11418 11419 11288 11457 11461
refl 461
law 11463
subst 11417 460 11288 11462 11464
subst 11382 11383 11289 11416 11465
refl 462
law 11467
subst 11381 461 11289 11466 11468
subst 11286 11290 10926 11380 11469
refl 463
law 11471
subst 11285 462 10926 11470 11472
subst 10921 11267 11204 11284 11473
subst 10921 11204 10927 11266 11474
subst 10921 10927 465 11203 11475
gen 11476
gen 11477
gen 11478
mp 469 10916 11479
intro 11480
* 5656 5
* 6280 1
s 11483
= 11482 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
= 58 252
imp 11492 89
all 11493
spec 7059 193 1265
spec 293 1 1265
mp 293 11495 11496
imp 692 186
imp 6920 11498
spec 1680 17 1681
spec 11499 112 11500
+ 193 5
= 11502 17
spec 478 5 1265
+ 6 17
= 11505 1
+ 51 13
+ 168 5
= 1 11508
= 11508 1
+ 3473 5
= 11511 1
+ 51 18
= 11513 289
refl 10440
law 11515
subst 11514 8 13 9218 11516
+ 3473 1
+ 51 25
= 11518 11519
spec 10969 5 10970
spec 11520 1 11521
subst 11512 10440 11507 11517 11522
= 11508 13
refl 7
law 11525
subst 11524 6 1962 1996 11526
subst 11510 10967 11507 11523 11527
subst 11509 7 11507 11528 11526
+ 289 5
spec 10969 1 10970
spec 10968 5 11531
= 11505 42
= 6 1
spec 15 1 1265
spec 14 51 11535
= 1 1965
= 1965 1
+ 1 0
s 11539
= 1973 193
add0 1
law 11542
refl 11540
law 11544
subst 11541 11539 1 11543 11545
addS 1 0
law 11547
subst 11538 11540 193 11546 11548
refl 4974
law 11550
subst 11537 4974 193 11549 11551
subst 11534 4974 289 11536 11552
refl 11502
law 11554
subst 11533 193 289 11553 11555
subst 11506 11530 11507 11532 11556
subst 11506 11507 7 11529 11557
subst 11506 7 17 1265 11558
mp 11503 11504 11559
intro 11560
mp 480 11501 11561
mp 1639 11562 1265
mp 8363 11497 11563
* 7209 5
s 10839
= 11565 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
* 5656 1
* 5655 5655
* 5655 11575
s 11576
= 11574 11577
imp 11578 89
all 11579
= 289 5655
imp 11581 89
all 11582
imp 11583 89
spec 404 437 1265
= 289 625
imp 11586 89
all 11587
imp 11588 89
imp 302 11589
imp 8541 11590
spec 309 168 1265
spec 11591 252 11592
mp 8537 11593 8572
mp 2179 11594 1265
mp 11584 11585 11595
* 620 747
s 11597
* 11598 5
s 10824
= 11599 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
* 618 7208
* 4892 11608
+ 11609 5
* 7209 11610
= 11611 11566
imp 11612 89
all 11613
imp 11614 89
* 356 5655
* 2688 11616
+ 11617 1
spec 11605 11618 1265
* 5656 11618
* 6280 11617
s 11621
= 11620 11622
spec 11613 11617 1265
= 11611 1
* 5656 11617
+ 11626 11574
* 7209 11609
+ 11628 11565
= 11629 1
+ 11626 11577
* 7208 7208
* 7208 11632
s 11633
+ 11628 11634
= 11635 1
* 570 11617
s 11637
+ 11626 11638
* 6218 11609
s 11640
+ 11628 11641
= 11642 1
+ 5656 570
* 11644 11617
s 11645
+ 7209 6218
* 11647 11609
s 11648
* 1 11609
s 11650
= 11649 11651
= 1 6309
= 6309 1
+ 356 168
* 11655 569
s 11656
+ 618 356
* 11658 576
s 11659
= 11660 1
+ 5655 570
s 11662
= 1 11647
+ 7209 1
+ 7208 1
s 11666
= 11665 11667
spec 11 5655 1265
spec 11668 570 11669
refl 11644
law 11671
subst 11664 11644 11663 11670 11672
= 11660 193
* 11658 1
+ 628 361
= 11675 11676
+ 620 5
* 11678 1
+ 7808 59
= 11679 11680
all 11681
spec 80 356 1265
spec 11682 168 11683
spec 11677 569 11684
refl 11657
law 11686
subst 11674 11656 11662 11685 11687
subst 11661 11663 11644 11673 11688
s 3296
= 6309 11690
+ 356 17
s 11692
= 1 11658
addS 356 17
law 11695
refl 11655
law 11697
subst 11694 11655 11693 11696 11698
= 620 193
+ 618 112
= 1 11701
refl 11692
law 11703
subst 11702 11692 127 1265 11704
refl 618
law 11706
subst 11700 127 11692 11705 11707
subst 9189 11693 11655 11699 11708
refl 6280
law 11710
subst 11691 618 11655 11709 11711
subst 11654 11657 11644 11689 11712
subst 11653 6280 11644 11713 11711
refl 11646
law 11715
subst 11652 11644 6280 11714 11716
+ 11626 11637
s 11718
+ 11628 11640
s 11720
= 11721 193
= 1 11648
* 11647 1
* 7209 1
* 6218 1
+ 11725 11726
= 11724 11727
+ 11598 5
* 11729 1
* 11598 1
+ 11731 59
= 11730 11732
all 11733
spec 80 5656 1265
spec 11734 570 11735
spec 11728 11617 11736
refl 11645
law 11738
subst 11723 11645 11718 11737 11739
refl 11719
law 11741
subst 11722 11718 11645 11740 11742
addS 11626 11637
law 11744
subst 11643 11719 11646 11743 11745
subst 11643 11646 11622 11717 11746
+ 11628 193
= 11635 11748
= 1 11640
= 11640 1
* 168 2688
* 569 11616
* 11752 11753
* 576 11608
* 1 11755
= 11756 11633
* 356 4892
= 1 11758
= 11758 1
* 168 5
* 356 11761
* 356 17
* 618 11763
= 11764 628
refl 11762
law 11766
subst 11765 11761 569 1265 11767
+ 11291 4963
+ 9649 11769
+ 5 11770
= 1 11764
= 11764 1
+ 5 9649
* 3475 11774
* 3529 9632
= 11776 1
+ 11774 11769
+ 9632 1
+ 17 10986
= 11779 11780
spec 8926 9649 8927
spec 11781 11769 11782
* 51 11774
* 112 11774
+ 11784 11785
* 51 9632
* 127 9632
+ 11787 11788
= 11789 1
+ 11774 11785
+ 9632 11788
= 11792 11779
= 11788 1
+ 4963 11291
spec 4971 11291 4972
* 112 9649
+ 148 11797
* 127 9627
+ 146 11799
= 11800 1
+ 4963 11797
+ 4968 11799
= 11803 4969
= 11799 1
* 5 406
* 17 3070
= 11807 70
refl 11806
law 11809
subst 11808 406 9627 10013 11810
* 4963 17
* 4968 1
* 17 2507
= 11813 11814
spec 11022 112 11023
spec 11815 17 11816
* 148 17
* 146 112
= 11819 1036
refl 11818
law 11821
subst 11820 148 4963 4976 11822
= 1 11819
* 146 1
* 127 70
= 11825 11826
spec 3422 5 3423
spec 11827 17 11828
subst 11824 11818 11797 11829 11822
subst 11805 11818 11812 11823 11830
subst 11805 11812 11806 11817 11831
subst 11805 11806 11291 11811 11832
refl 11802
law 11834
subst 11804 11797 11291 11833 11835
+ 1 11799
= 11800 11837
refl 11798
law 11839
subst 11838 148 4963 4976 11840
subst 11801 11802 11795 11836 11841
* 127 25
+ 146 2507
= 11843 11844
* 252 8
+ 3418 2129
= 11846 11847
all 11848
spec 74 112 1265
spec 11849 5 11850
spec 11845 9649 11851
subst 11794 11798 11795 11842 11852
subst 11794 11795 11769 11796 11853
refl 11791
law 11855
subst 11793 11785 11769 11854 11856
+ 1 11788
= 11789 11858
= 11787 1
* 51 9649
+ 218 11861
+ 1931 10385
= 11863 1
+ 5 11861
+ 17 10385
= 11866 25
spec 56 9649 1265
refl 11865
law 11869
subst 11867 11861 9649 11868 11870
+ 1 10385
= 11863 11872
refl 11862
law 11874
subst 11873 218 5 1989 11875
subst 11864 11865 11774 11871 11876
spec 10405 9649 10411
subst 11860 11862 11774 11877 11878
refl 11786
law 11880
subst 11859 11784 11774 11879 11881
subst 11790 11791 11778 11857 11882
spec 5133 11774 5139
subst 11777 11786 11778 11883 11884
subst 11777 11778 11771 11783 11885
* 3475 11761
* 3529 11763
= 11888 5131
= 11763 1
* 3473 5
* 3475 17
= 11892 1
+ 218 69
+ 1931 406
= 11895 1
+ 5 69
+ 17 406
= 11898 25
refl 11897
law 11900
subst 11899 69 9649 11192 11901
= 11895 11316
refl 11894
law 11904
subst 11903 218 5 1989 11905
subst 11896 11897 11774 11902 11906
= 10485 10488
spec 5137 17 5138
spec 11908 5 11909
subst 11893 11894 11774 11907 11910
= 11763 5142
refl 11761
law 11913
subst 11912 168 3473 3519 11914
subst 11890 11891 11774 11911 11915
refl 11887
law 11917
subst 11889 11761 11774 11916 11918
* 1 11763
= 11764 11920
subst 11921 356 3475 5165 11767
subst 11773 11887 11775 11919 11922
subst 11773 11775 11771 11886 11923
subst 11772 11762 11771 11924 11767
* 3473 5110
+ 17 4968
* 3475 11927
= 11928 1
+ 9649 11291
+ 5110 11930
+ 9627 11390
+ 11927 11932
= 11933 1
+ 4963 11930
+ 5 11935
+ 4968 11932
+ 17 11937
= 11938 25
= 11937 1
+ 9649 11795
+ 4968 11390
+ 9627 11942
= 11943 10986
refl 11941
law 11945
subst 11944 11795 11769 11796 11946
+ 4968 10986
+ 9627 4969
= 11948 11949
+ 854 8
+ 854 1
+ 5 11952
= 11951 11953
all 11954
spec 34 4963 1265
spec 11955 9649 11956
spec 11950 11291 11957
subst 11940 11941 11770 11947 11958
refl 11936
law 11960
subst 11939 11935 11770 11959 11961
+ 11927 1
+ 17 4969
= 11963 11964
spec 8926 4963 8927
spec 11965 11930 11966
subst 11934 11936 11771 11962 11967
* 51 5110
* 17 5110
+ 11969 11970
* 51 11927
* 112 11927
+ 11972 11973
= 11974 1
+ 5110 11970
+ 11927 11973
= 11977 11963
= 11973 1
+ 69 11426
* 112 4968
+ 406 11981
= 11982 1
+ 9649 11426
+ 9627 11981
= 11985 10986
= 11981 1
* 9649 112
spec 11060 112 11061
* 406 127
= 11990 3407
refl 11436
law 11992
subst 11991 69 9649 11192 11993
= 1 11990
spec 11334 112 11335
subst 11995 11436 11426 11996 11993
subst 11987 11436 11988 11994 11997
subst 11987 11988 11291 11989 11998
refl 11984
law 12000
subst 11986 11426 11291 11999 12001
+ 1 11981
= 11982 12003
refl 11980
law 12005
subst 12004 69 9649 11192 12006
subst 11983 11984 11930 12002 12007
* 112 25
+ 406 311
= 12009 12010
spec 9843 5 9844
spec 12011 4963 12012
subst 11979 11980 11930 12008 12013
refl 11976
law 12015
subst 11978 11970 11930 12014 12016
+ 1 11973
= 11974 12018
= 11972 1
+ 218 11097
* 51 4968
+ 1931 12022
= 12023 1
+ 5 11097
+ 17 12022
= 12026 25
spec 56 4963 1265
refl 12025
law 12029
subst 12027 11097 4963 12028 12030
+ 1 12022
= 12023 12032
refl 12021
law 12034
subst 12033 218 5 1989 12035
subst 12024 12025 5110 12031 12036
spec 10405 4963 10411
subst 12020 12021 5110 12037 12038
refl 11971
law 12040
subst 12019 11969 5110 12039 12041
subst 11975 11976 11931 12017 12042
spec 11908 5110 11909
subst 11929 11971 11931 12043 12044
subst 11929 11931 11771 11968 12045
* 3473 2688
* 3475 4892
= 12048 10485
refl 12047
law 12050
subst 12049 2688 5110 5169 12051
* 1 4892
= 11758 12053
refl 11752
law 12055
subst 12054 168 3473 3519 12056
subst 11760 12047 11926 12052 12057
subst 11760 11926 11771 12046 12058
subst 11760 11771 11762 11925 12059
subst 11760 11762 5655 11768 12060
subst 11759 11752 5655 12061 12056
* 7208 1
= 12063 11633
= 1 11755
= 11755 1
* 569 356
* 12067 5655
* 576 618
* 12069 7208
* 1 7208
= 12070 12071
* 576 1
= 12073 3296
spec 66 569 1265
spec 12074 356 12075
refl 12068
law 12077
subst 12072 12067 5655 12076 12078
= 1 12070
* 12069 1
* 576 628
= 12081 12082
* 747 5
* 12084 1
* 747 59
= 12085 12086
all 12087
spec 86 569 1265
spec 12088 356 12089
spec 12083 5655 12090
subst 12080 12068 11753 12091 12078
subst 12066 12068 11575 12079 12092
refl 11753
law 12094
subst 12065 11753 11575 12093 12095
refl 11576
law 12097
subst 12064 11575 11753 12096 12098
subst 11757 5655 11752 12062 12099
* 4892 1
* 6218 12101
* 11758 12073
= 12102 12103
* 6264 59
* 747 1
* 625 12106
= 12105 12107
all 12108
* 4311 59
* 1009 70
= 12110 12111
all 12112
all 12113
spec 412 168 1265
spec 12114 569 12115
spec 12109 2688 12116
spec 12104 11616 12117
subst 11751 11754 11576 12100 12118
refl 11637
law 12120
subst 11750 11637 11576 12119 12121
refl 11631
law 12123
subst 11749 11576 11637 12122 12124
subst 11636 11639 11622 11747 12125
+ 11628 1
= 11629 12127
refl 11627
law 12129
subst 12128 11574 11577 1265 12130
subst 11630 11631 11622 12126 12131
+ 11609 1
* 7209 12133
+ 11628 11725
= 12134 12135
* 11598 8
+ 11599 11731
= 12137 12138
all 12139
spec 74 5656 1265
spec 12140 11617 12141
spec 12136 1 12142
subst 11625 11627 11622 12132 12143
mp 11623 11624 12144
intro 12145
mp 11615 11619 12146
intro 12147
mp 11607 1265 12148
intro 12149
gen 12150
mp 11580 11596 12151
intro 12152
dne 12153
mp 11573 1265 12154
intro 12155
gen 12156
mp 11494 11564 12157
intro 12158
dne 12159
mp 11491 1265 12160
intro 12161
gen 12162
mp 435 1265 12163
intro 12164
dne 12165
intro 12166
intro 12167
intro 12168
intro 12169
gen 12170
gen 12171
gen 12172
gen 12173
mp 458 11481 12174
intro 12175
* 3070 69
= 12177 1
* 112 83
* 112 69
* 127 12180
= 12181 1
* 112 9942
* 146 148
= 1 12184
spec 11827 70 11828
refl 408
law 12187
subst 12185 408 12183 12186 12188
= 12181 2507
= 12180 1
* 17 148
= 1 12192
= 12192 1
= 12192 70
refl 9942
law 12196
subst 12195 70 5142 11046 12197
subst 12194 11424 11287 11445 12198
subst 12193 9942 11287 12199 12197
* 17 64
= 11797 1
* 1 69
= 11806 59
refl 12203
law 12205
subst 12204 69 9649 11192 12206
* 5142 5
spec 11038 5 11039
* 70 5
= 11818 5142
refl 12210
law 12212
subst 12211 70 5142 11046 12213
= 1 11818
spec 11021 5 11051
subst 12215 12210 12201 12216 12213
subst 12202 12210 12208 12214 12217
subst 12202 12208 12203 12209 12218
subst 12202 12203 11287 12207 12219
= 12180 311
refl 83
law 12222
subst 12221 59 64 11014 12223
subst 12191 12201 11287 12220 12224
subst 12191 11287 9942 12200 12225
refl 12179
law 12227
subst 12190 83 9942 12226 12228
subst 12182 12183 408 12189 12229
spec 10321 59 10322
subst 12178 12179 408 12230 12231
gen 12232
gen 12233
gen 12234
gen 12235
mp 413 12176 12236
intro 12237
spec 395 1 1265
mp 302 12239 1265
* 168 1
* 17 10922
s 12242
= 12241 12243
imp 12244 89
all 12245
imp 12246 89
s 59
* 6 12248
= 12249 399
spec 12245 12248 1265
s 64
* 193 12252
* 1 1
* 1 12254
s 12255
= 12253 12256
subst 1885 5 193 1265 1887
* 6 5
s 12259
* 5897 12260
= 12261 1
+ 12254 12255
+ 12254 12263
+ 12254 12264
+ 1 12265
+ 1 12266
+ 1 12267
+ 51 12268
+ 51 12269
* 193 193
* 193 12271
s 12272
* 6 6
* 6 12274
s 12275
= 1 12276
= 12276 1
+ 12269 51
+ 397 398
+ 397 12280
+ 397 12281
+ 5 12282
+ 5 12283
+ 5 12284
+ 51 12285
+ 12286 51
= 12287 1
+ 12268 51
+ 51 12289
+ 12285 51
+ 51 12291
= 12292 289
= 12291 1
+ 51 12267
+ 1 12295
spec 10441 12267 10443
+ 12267 51
+ 1 12298
+ 12284 51
+ 5 12300
= 12301 8
= 12300 1
+ 51 12266
+ 1 12304
spec 10441 12266 10443
+ 12266 51
+ 1 12307
+ 12283 51
+ 5 12309
= 12310 8
= 12309 1
+ 51 12265
+ 1 12313
spec 10441 12265 10443
+ 12265 51
+ 1 12316
+ 12282 51
+ 5 12318
= 12319 8
= 12318 1
+ 51 12264
+ 12254 12322
+ 397 289
+ 397 1
+ 51 12325
= 12324 12326
+ 10922 8
+ 10922 1
+ 5 12329
= 12328 12330
all 12331
spec 34 12254 1265
spec 12332 51 12333
spec 12327 12264 12334
+ 12264 51
+ 12254 12336
+ 12281 51
+ 397 12338
= 12339 12325
= 12338 1
+ 51 12263
+ 12254 12342
spec 12327 12263 12334
+ 12263 51
+ 12254 12345
+ 12280 51
+ 397 12347
= 12348 12325
= 12347 1
+ 51 12255
+ 12254 12351
spec 12327 12255 12334
+ 12255 51
+ 12254 12354
+ 398 51
+ 397 12356
= 12357 12325
+ 398 1
+ 1 398
= 12359 12360
spec 15 12255 1265
spec 12361 51 12362
refl 12355
law 12364
subst 12358 12354 12351 12363 12365
+ 12280 1
+ 397 12359
= 12367 12368
+ 10922 5
+ 12370 1
= 12371 12328
all 12372
spec 23 12254 1265
spec 12373 12255 12374
spec 12369 51 12375
subst 12350 12355 12352 12366 12376
subst 12350 12352 12342 12353 12377
refl 12346
law 12379
subst 12349 12345 12342 12378 12380
+ 12281 1
+ 397 12367
= 12382 12383
spec 12373 12263 12374
spec 12384 51 12385
subst 12341 12346 12343 12381 12386
subst 12341 12343 12322 12344 12387
refl 12337
law 12389
subst 12340 12336 12322 12388 12390
+ 12282 1
+ 397 12382
= 12392 12393
spec 12373 12264 12374
spec 12394 51 12395
subst 12321 12337 12323 12391 12396
subst 12321 12323 12313 12335 12397
refl 12317
law 12399
subst 12320 12316 12313 12398 12400
+ 12283 1
+ 5 12392
= 12402 12403
spec 22 12265 8969
spec 12404 51 12405
subst 12312 12317 12314 12401 12406
subst 12312 12314 12304 12315 12407
refl 12308
law 12409
subst 12311 12307 12304 12408 12410
+ 12284 1
+ 5 12402
= 12412 12413
spec 22 12266 8969
spec 12414 51 12415
subst 12303 12308 12305 12411 12416
subst 12303 12305 12295 12306 12417
refl 12299
law 12419
subst 12302 12298 12295 12418 12420
+ 12285 1
+ 5 12412
= 12422 12423
spec 22 12267 8969
spec 12424 51 12425
subst 12294 12299 12296 12421 12426
subst 12294 12296 12269 12297 12427
refl 12290
law 12429
subst 12293 12289 12269 12428 12430
+ 12286 1
+ 51 12422
= 12432 12433
spec 10969 12268 10970
spec 12434 51 12435
subst 12288 12290 12270 12431 12436
s 12269
= 1 12287
+ 12269 0
s 12440
+ 12286 0
s 12442
= 12443 193
add0 12269
law 12445
refl 12441
law 12447
subst 12444 12440 12269 12446 12448
addS 12269 0
law 12450
subst 12288 12441 12438 12449 12451
refl 12279
law 12453
subst 12439 12279 12438 12452 12454
= 12276 193
= 12275 1
+ 1 12254
+ 1 12458
+ 51 12459
* 289 12460
+ 5 397
+ 5 12462
+ 51 12463
* 1962 12464
= 12465 1
+ 1 12264
+ 12460 12467
+ 5 12281
+ 12464 12469
= 12470 1
+ 12459 12467
+ 51 12472
+ 12463 12469
+ 51 12474
= 12475 289
= 12474 1
+ 12458 12467
+ 1 12478
+ 12462 12469
+ 5 12480
= 12481 8
= 12480 1
+ 12254 12467
+ 1 12484
+ 397 12469
+ 5 12486
= 12487 8
+ 397 8
+ 5 12325
= 12489 12490
spec 12332 1 12333
spec 12491 12264 12492
refl 12485
law 12494
subst 12488 12484 12266 12493 12495
+ 12462 1
= 12497 12490
spec 22 12254 8969
spec 12498 12467 12499
subst 12483 12485 12267 12496 12500
refl 12479
law 12502
subst 12482 12478 12267 12501 12503
+ 12463 1
+ 5 12497
= 12505 12506
spec 22 12458 8969
spec 12507 12467 12508
subst 12477 12479 12268 12504 12509
refl 12473
law 12511
subst 12476 12472 12268 12510 12512
+ 12464 1
+ 51 12505
= 12514 12515
spec 10969 12459 10970
spec 12516 12467 12517
subst 12471 12473 12269 12513 12518
* 51 12460
* 1 12460
+ 12520 12521
* 51 12464
* 5 12464
+ 12523 12524
= 12525 1
+ 12460 12521
+ 12464 12524
= 12528 12514
= 12524 1
* 1 12459
+ 52 12531
* 5 12463
+ 9020 12533
= 12534 1
+ 1 12531
+ 5 12533
= 12537 8
= 12533 1
* 1 12458
+ 12254 12540
* 5 12462
+ 397 12542
= 12543 12325
* 5 8
+ 397 59
= 12545 12546
spec 73 1 9073
spec 12547 12254 12548
refl 12541
law 12550
subst 12544 12540 12263 12549 12551
spec 12547 12458 12548
subst 12539 12541 12264 12552 12553
refl 12536
law 12555
subst 12538 12531 12264 12554 12556
+ 1 12533
= 12534 12558
refl 12532
law 12560
subst 12559 52 1 9081 12561
subst 12535 12536 12467 12557 12562
spec 9088 12459 9089
subst 12530 12532 12467 12563 12564
refl 12527
law 12566
subst 12529 12521 12467 12565 12567
+ 1 12524
= 12525 12569
= 12523 1
* 51 12459
+ 11094 12572
* 51 12463
+ 11094 12574
= 12575 1
+ 51 12572
+ 51 12574
= 12578 289
= 12574 1
* 51 12458
+ 55 12581
* 51 12462
+ 218 12583
= 12584 1
+ 1 12581
+ 5 12583
= 12587 8
= 12583 1
* 51 12254
+ 55 12590
* 51 397
+ 218 12592
= 12593 1
+ 1 12590
+ 5 12592
= 12596 8
spec 56 12254 1265
refl 12595
law 12599
subst 12597 12590 12254 12598 12600
+ 1 12592
= 12593 12602
refl 12591
law 12604
subst 12603 55 1 9557 12605
subst 12594 12595 12458 12601 12606
spec 10409 1 10410
spec 10408 12254 12608
subst 12589 12591 12458 12607 12609
refl 12586
law 12611
subst 12588 12581 12458 12610 12612
+ 1 12583
= 12584 12614
refl 12582
law 12616
subst 12615 55 1 9557 12617
subst 12585 12586 12459 12613 12618
spec 10408 12458 12608
subst 12580 12582 12459 12619 12620
refl 12577
law 12622
subst 12579 12572 12459 12621 12623
+ 1 12574
= 12575 12625
refl 12573
law 12627
subst 12626 11094 51 11109 12628
subst 12576 12577 12460 12624 12629
spec 11116 12459 11117
subst 12571 12573 12460 12630 12631
refl 12522
law 12633
subst 12570 12520 12460 12632 12634
subst 12526 12527 12468 12568 12635
spec 5137 1 5138
spec 5136 12460 12637
subst 12466 12522 12468 12636 12638
subst 12466 12468 12269 12519 12639
* 289 12271
* 1962 12274
= 12642 5134
= 12274 1
* 289 289
* 1962 1962
= 12646 1
+ 289 12458
spec 10968 12458 11531
* 1 289
+ 11114 12650
* 51 1962
* 5 1962
+ 12652 12653
= 12654 1
+ 289 12650
+ 1962 12653
= 12657 10967
= 12653 1
+ 52 12254
+ 9020 397
+ 1 397
= 12661 12662
refl 12660
law 12664
subst 12663 52 1 9081 12665
spec 9088 1 9089
subst 12659 12660 12458 12666 12667
refl 12656
law 12669
subst 12658 12650 12458 12668 12670
+ 1 12653
= 12654 12672
= 12652 1
+ 11094 218
= 12675 1
+ 51 55
+ 51 218
= 12678 289
refl 12677
law 12680
subst 12679 55 1 9557 12681
+ 1 218
= 12675 12683
refl 11115
law 12685
subst 12684 11094 51 11109 12686
subst 12676 12677 289 12682 12687
spec 11116 1 11117
subst 12674 11115 289 12688 12689
refl 12651
law 12691
subst 12673 11114 289 12690 12692
subst 12655 12656 12648 12671 12693
spec 5136 289 12637
subst 12647 12651 12648 12694 12695
subst 12647 12648 12460 12649 12696
* 289 193
* 1962 6
= 12699 5134
refl 12698
law 12701
subst 12700 193 289 11553 12702
* 1 6
= 12274 12704
refl 12271
law 12706
subst 12705 193 289 11553 12707
subst 12644 12698 12645 12703 12708
subst 12644 12645 12460 12697 12709
refl 12641
law 12711
subst 12643 12271 12460 12710 12712
* 1 12274
= 12275 12714
refl 12272
law 12716
subst 12715 193 289 11553 12717
subst 12457 12641 12461 12713 12718
subst 12457 12461 12269 12640 12719
refl 12273
law 12721
subst 12456 12272 12269 12720 12722
subst 12278 12438 12279 12455 12723
subst 12278 12279 12270 12437 12724
subst 12277 12273 12270 12725 12722
+ 51 289
+ 51 12458
* 12727 12728
+ 51 1962
+ 51 12462
* 12730 12731
= 12732 1
+ 1 12467
+ 51 12734
+ 12728 12735
+ 5 12469
+ 51 12737
+ 12731 12738
= 12739 1
+ 12458 12735
+ 51 12741
+ 12462 12738
+ 51 12743
= 12744 289
= 12743 1
+ 12254 12735
+ 1 12747
+ 397 12738
+ 5 12749
= 12750 8
= 12749 1
+ 12254 12734
+ 51 12753
+ 397 12737
+ 51 12755
= 12756 289
= 12755 1
spec 12491 12467 12492
subst 12758 12485 12267 12496 12759
refl 12754
law 12761
subst 12757 12753 12267 12760 12762
spec 12327 12734 12334
subst 12752 12754 12295 12763 12764
refl 12748
law 12766
subst 12751 12747 12295 12765 12767
spec 12498 12735 12499
subst 12746 12748 12296 12768 12769
subst 12746 12296 12269 12297 12770
refl 12742
law 12772
subst 12745 12741 12269 12771 12773
+ 12731 1
+ 51 12497
= 12775 12776
spec 10969 12458 10970
spec 12777 12735 12778
subst 12740 12742 12270 12774 12779
* 51 12728
* 289 12728
+ 12781 12782
* 51 12731
* 1962 12731
+ 12784 12785
= 12786 1
+ 12728 12782
+ 12731 12785
= 12789 12775
= 12785 1
+ 1 12263
+ 12728 12792
+ 5 12280
+ 12731 12794
= 12795 1
+ 12458 12792
+ 51 12797
+ 12462 12794
+ 51 12799
= 12800 289
= 12799 1
+ 12254 12792
+ 1 12803
+ 397 12794
+ 5 12805
= 12806 8
spec 12491 12263 12492
refl 12804
law 12809
subst 12807 12803 12467 12808 12810
spec 12498 12792 12499
subst 12802 12804 12734 12811 12812
refl 12798
law 12814
subst 12801 12797 12734 12813 12815
spec 12777 12792 12778
subst 12796 12798 12735 12816 12817
* 1 12728
+ 12781 12819
* 5 12731
+ 12784 12821
= 12822 1
+ 12728 12819
+ 12731 12821
= 12825 12775
= 12821 1
+ 52 12540
+ 9020 12542
= 12829 1
+ 1 12540
+ 5 12542
= 12832 8
refl 12831
law 12834
subst 12833 12540 12263 12549 12835
+ 1 12542
= 12829 12837
refl 12828
law 12839
subst 12838 52 1 9081 12840
subst 12830 12831 12792 12836 12841
spec 9088 12458 9089
subst 12827 12828 12792 12842 12843
refl 12824
law 12845
subst 12826 12819 12792 12844 12846
+ 1 12821
= 12822 12848
= 12784 1
+ 11094 12581
+ 11094 12583
= 12852 1
+ 51 12581
+ 51 12583
= 12855 289
refl 12854
law 12857
subst 12856 12581 12458 12610 12858
= 12852 12614
refl 12851
law 12861
subst 12860 11094 51 11109 12862
subst 12853 12854 12728 12859 12863
spec 11116 12458 11117
subst 12850 12851 12728 12864 12865
refl 12820
law 12867
subst 12849 12781 12728 12866 12868
subst 12823 12824 12793 12847 12869
spec 5136 12728 12637
subst 12791 12820 12793 12870 12871
subst 12791 12793 12735 12818 12872
refl 12788
law 12874
subst 12790 12782 12735 12873 12875
+ 1 12785
= 12786 12877
refl 12783
law 12879
subst 12878 12781 12728 12866 12880
subst 12787 12788 12736 12876 12881
* 12730 1
+ 55 5134
= 12883 12884
spec 5137 289 5138
spec 12885 12728 12886
subst 12733 12783 12736 12882 12887
subst 12733 12736 12270 12780 12888
* 193 1
s 12890
* 12727 12891
* 12730 12260
= 12893 12883
= 12260 1
+ 12458 51
+ 12462 51
= 12897 1
+ 51 12254
+ 1 12899
spec 10441 12254 10443
+ 12254 51
+ 1 12902
+ 397 51
+ 5 12904
= 12905 8
= 12325 12662
spec 15 12254 1265
spec 12907 51 12908
refl 12903
law 12910
subst 12906 12902 12899 12909 12911
spec 12498 51 12499
subst 12898 12903 12900 12912 12913
subst 12898 12900 12728 12901 12914
s 12458
= 1 12897
+ 12458 0
s 12918
+ 12462 0
s 12920
= 12921 193
add0 12458
law 12923
refl 12919
law 12925
subst 12922 12918 12458 12924 12926
addS 12458 0
law 12928
subst 12898 12919 12916 12927 12929
refl 12896
law 12931
subst 12917 12896 12916 12930 12932
= 12260 193
= 12259 1
* 289 1
* 1962 5
= 12937 1
+ 55 12254
+ 218 397
= 12940 12662
refl 12939
law 12942
subst 12941 55 1 9557 12943
spec 5136 1 12637
subst 12938 12939 12458 12944 12945
= 12259 64
refl 12890
law 12948
subst 12947 193 289 11553 12949
subst 12935 12936 12458 12946 12950
refl 12891
law 12952
subst 12934 12890 12458 12951 12953
subst 12895 12916 12896 12933 12954
subst 12895 12896 12728 12915 12955
refl 12892
law 12957
subst 12894 12891 12728 12956 12958
* 1 12260
= 12261 12960
s 193
= 5897 1
+ 289 51
+ 1962 51
= 12965 1
+ 51 4974
+ 51 1965
= 12968 289
refl 12967
law 12970
subst 12969 4974 289 11536 12971
spec 10968 51 11531
subst 12966 12967 12727 12972 12973
s 289
= 1 12965
+ 289 0
s 12977
+ 1962 0
s 12979
= 12980 193
add0 289
law 12982
refl 12978
law 12984
subst 12981 12977 289 12983 12985
addS 289 0
law 12987
subst 12966 12978 12975 12986 12988
refl 12964
law 12990
subst 12976 12964 12975 12989 12991
= 5897 193
refl 12962
law 12994
subst 12993 193 289 11553 12995
subst 12963 12975 12964 12992 12996
subst 12963 12964 12727 12974 12997
* 12962 12891
refl 12999
law 13000
subst 12961 12962 12727 12998 13001
subst 12262 12892 12729 12959 13002
subst 12262 12729 12270 12889 13003
subst 12262 12270 12273 12726 13004
subst 12257 193 5 12258 13005
mp 12250 12251 13006
intro 13007
mp 12247 1265 13008
intro 13009
gen 13010
mp 196 12240 13011
intro 13012
dne 13013
intro 13014
gen 13015
mp 405 12238 13016
intro 13017
spec 198 1 1265
mp 302 2462 1265
mp 2458 13020 2471
intro 13021
mp 192 13019 13022
intro 13023
gen 13024
mp 396 13018 13025
intro 13026
imp 383 89
all 13028
= 7602 17
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 673 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
* 193 5
spec 373 13040 1265
spec 13039 17 13041
imp 681 89
all 13043
imp 13044 89
spec 13043 1 1265
imp 7609 681
* 438 1
+ 13048 5
= 13049 569
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 5385 13054
imp 13055 89
imp 13056 5394
all 13057
= 376 576
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 242 13063
imp 13064 89
= 576 244
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 242 13070
imp 13071 89
imp 13065 13072
all 13073
all 13074
spec 387 112 1265
spec 13075 17 13076
spec 13058 5 13077
spec 13047 1 13078
mp 383 13079 1265
mp 251 13046 13080
intro 13081
mp 13045 1265 13082
intro 13083
gen 13084
mp 13029 13042 13085
intro 13086
dne 13087
gen 13088
gen 13089
gen 13090
mp 394 13027 13091
intro 13092
mp 382 1265 7748
intro 13094
dne 13095
mp 242 1265 13096
mp 380 1265 1265
intro 13098
intro 13099
mp 382 1265 13100
intro 13101
dne 13102
spec 521 1 1265
= 252 1
= 1 7761
subst 13106 376 127 1265 7772
subst 13105 376 244 7773 13107
mp 245 13104 13108
intro 13109
mp 523 1265 13110
intro 13111
gen 13112
mp 379 13103 13113
intro 13114
dne 13115
mp 248 13097 13116
intro 13117
intro 13118
gen 13119
gen 13120
gen 13121
gen 13122
mp 388 13093 13123
intro 13124
= 362 168
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 360 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 372 13135
all 13136
= 7 168
imp 13138 89
all 13139
imp 13140 89
+ 12241 5
= 13142 0
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13141 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
ind 372
+ 58 0
= 13154 0
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 293 13159
imp 13160 89
spec 13150 0 1265
mp 293 1265 11496
* 193 0
+ 13164 0
= 13165 0
spec 13156 0 1265
* 6 0
+ 13168 0
= 13169 1
mul0 193
law 13171
add0 13164
law 13173
subst 13170 13164 0 13172 13174
mp 13166 13167 13175
intro 13176
mp 13158 13163 13177
intro 13178
mp 13161 13162 13179
intro 13180
mp 13152 13153 13181
+ 628 5
= 13183 356
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 10595 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
mp 366 1265 1265
intro 13194
intro 13195
mp 368 1265 13196
intro 13197
dne 13198
+ 7808 5
= 13200 618
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 10682 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
= 6 356
imp 13211 89
= 5594 618
imp 13213 89
all 13214
imp 13215 89
+ 628 168
= 13217 356
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13216 13222
imp 13223 89
spec 13208 6 1265
imp 1958 89
= 5599 5
imp 13227 89
all 13228
imp 13229 89
imp 13226 13230
imp 1677 13231
spec 210 6 1265
spec 13232 356 13233
mp 6936 13234 1265
mp 13212 13235 1265
mp 13216 1265 13236
+ 361 6
= 13238 168
spec 13219 1 1265
+ 625 168
= 13241 1
s 362
s 7794
= 13244 193
refl 13243
law 13246
subst 13245 362 17 1265 13247
addS 361 5
law 13249
subst 13242 13243 168 13248 13250
mp 13239 13240 13251
intro 13252
mp 13221 13237 13253
intro 13254
mp 13224 13225 13255
intro 13256
mp 13210 1265 13257
intro 13258
+ 628 0
= 13260 356
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 8541 13265
imp 13266 89
spec 13208 0 1265
spec 293 112 1265
mp 8541 1265 13269
* 356 193
+ 13271 0
= 13272 168
spec 13262 193 1265
+ 8229 0
= 13275 1
+ 361 356
= 8075 1
+ 64 1
+ 64 168
= 13279 13280
= 1 618
= 1 168
refl 6
law 13284
subst 13283 6 356 1265 13285
refl 356
law 13287
subst 13282 356 6 13286 13288
+ 58 6
refl 13290
law 13291
subst 13281 6 356 13289 13292
subst 13278 13238 168 13251 13293
mulS 356 1
law 13295
add0 13271
law 13297
subst 13276 13271 13277 13296 13298
subst 13276 13277 168 13294 13299
mp 13273 13274 13300
intro 13301
mp 13264 13270 13302
intro 13303
mp 13267 13268 13304
intro 13305
mp 13210 1265 13306
intro 13307
mp 13212 13259 13308
intro 13309
dne 13310
mp 13210 1265 13311
intro 13312
gen 13313
mp 365 13199 13314
intro 13315
dne 13316
intro 13317
mp 368 1265 7966
intro 13319
dne 13320
mp 360 13318 13321
mp 13193 1265 13322
intro 13323
gen 13324
mp 371 1265 13325
intro 13326
dne 13327
intro 13328
gen 13329
mp 13137 13182 13330
gen 13331
mp 374 13125 13332
intro 13333
= 8 356
imp 13335 89
all 13336
imp 13337 89
imp 13338 341
imp 302 13339
all 13340
imp 13341 345
imp 13342 89
imp 13343 89
imp 302 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 353 13349
all 13350
= 8 0
imp 13352 89
all 13353
imp 13354 89
imp 13355 341
imp 302 13356
all 13357
imp 13358 200
imp 13359 89
imp 13360 89
imp 302 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
ind 353
= 59 168
imp 13368 89
all 13369
imp 13370 89
imp 13355 13371
imp 302 13372
all 13373
imp 102 89
imp 13374 13375
imp 13376 89
imp 13377 89
imp 293 13378
imp 13379 89
spec 13364 193 1265
= 289 0
imp 13382 89
all 13383
imp 13384 89
spec 181 0 1265
spec 2109 1 2110
spec 2108 0 13387
mp 302 13388 1265
mp 13355 13389 1265
mp 13385 13386 13390
intro 13391
dne 13392
intro 13393
intro 13394
gen 13395
mp 13374 1265 13396
mp 102 13397 7584
intro 13398
mp 13377 13163 13399
intro 13400
mp 13380 13381 13401
intro 13402
mp 13366 13367 13403
= 8 618
imp 13405 89
all 13406
imp 13407 89
imp 13408 341
imp 302 13409
all 13410
imp 692 89
imp 13411 13412
imp 13413 89
imp 13414 89
imp 302 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
* 5 168
= 289 13421
imp 13422 89
all 13423
imp 13424 89
* 17 356
= 59 13426
imp 13427 89
all 13428
imp 13429 89
imp 13338 13430
imp 302 13431
all 13432
= 113 13421
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 13433 13438
imp 13439 89
imp 13440 89
imp 13425 13441
imp 13442 89
spec 13418 12704 1265
= 289 168
imp 13445 89
all 13446
imp 13447 89
spec 308 6 4274
mp 302 13449 1265
spec 293 5 1265
mp 13448 13450 13451
mp 13425 1265 13452
imp 13283 89
= 70 112
imp 13455 89
all 13456
imp 13457 89
= 70 148
imp 13459 89
all 13460
imp 13461 89
imp 13458 13462
spec 322 1 1265
spec 321 5 13464
spec 13463 168 13465
imp 421 473
imp 302 13467
spec 13468 1 1265
mp 302 13469 1265
spec 324 17 10805
spec 209 168 8320
mp 13338 13472 1265
mp 13454 13473 1265
mp 360 13471 13474
mp 337 13470 13475
mp 341 13466 13476
mp 13430 1265 13477
intro 13478
= 64 13421
spec 13428 5 1265
= 5142 13426
subst 1882 1 168 1265 2470
* 1 356
= 361 13484
spec 66 168 1265
spec 13485 5 13486
subst 13482 168 1 13483 13487
mp 13480 13481 13488
intro 13489
mp 13430 1265 13490
intro 13491
mp 13454 13479 13492
intro 13493
dne 13494
intro 13495
intro 13496
gen 13497
mp 13433 1265 13498
= 8 13421
imp 13500 89
all 13501
imp 13502 89
spec 4176 1 4177
spec 8482 12704 13504
mp 121 13505 1265
spec 332 1 1265
spec 331 6 13507
mp 13448 13508 13451
mp 13503 13506 13509
mp 13437 13499 13510
intro 13511
mp 13440 13453 13512
intro 13513
mp 13443 13444 13514
intro 13515
intro 13516
mp 121 1265 1265
intro 13518
intro 13519
mp 346 1265 13520
intro 13521
dne 13522
mp 121 13517 13523
intro 13524
mp 344 1265 1265
intro 13526
intro 13527
mp 346 1265 13528
intro 13529
dne 13530
mp 344 13525 13531
intro 13532
mp 347 1265 1265
intro 13534
intro 13535
mp 349 1265 13536
intro 13537
dne 13538
mp 347 13533 13539
intro 13540
mp 349 1265 6898
intro 13542
dne 13543
mp 302 13541 13544
intro 13545
mp 350 13546 1265
mp 13420 1265 13547
intro 13548
gen 13549
mp 352 1265 13550
intro 13551
dne 13552
intro 13553
gen 13554
mp 13351 13404 13555
gen 13556
mp 355 13334 13557
intro 13558
+ 9023 1
= 13560 69
imp 13561 89
all 13562
imp 13563 89
= 25 9023
imp 13565 89
all 13566
imp 13567 89
= 113 9830
imp 13569 89
all 13570
imp 13571 89
+ 9830 1
= 13573 5
imp 13574 89
all 13575
imp 13576 89
imp 13577 121
imp 13572 13578
spec 8483 9020 8484
spec 13579 59 13580
= 5 9020
spec 1813 9020 1814
= 1 9023
refl 9020
law 13585
subst 13584 9020 5 3163 13586
mp 13582 13583 13587
mp 13568 13581 13588
= 13573 148
imp 13590 89
all 13591
imp 13592 89
imp 302 13593
imp 10617 13594
= 147 2036
imp 13596 89
all 13597
imp 13598 89
imp 108 13599
imp 8533 13600
all 13601
= 1640 112
imp 13603 89
all 13604
imp 13605 89
= 2001 148
imp 13607 89
all 13608
imp 13609 89
imp 108 13610
imp 13606 13611
all 13612
all 13613
spec 157 5 1265
spec 13614 5 13615
spec 13602 51 13616
spec 13595 1 13617
mp 2043 13618 2121
mp 302 13619 1265
mp 13564 13589 13620
intro 13621
gen 13622
gen 13623
mp 333 13559 13624
intro 13625
+ 1969 1
= 13627 1965
imp 13628 89
all 13629
imp 13630 89
= 3554 18
imp 13632 89
all 13633
imp 13634 89
imp 13635 8480
all 13636
spec 166 5 1265
spec 13637 1 13638
spec 164 51 13639
= 169 1965
imp 13641 89
all 13642
imp 13643 89
= 13627 168
imp 13645 89
all 13646
imp 13647 89
+ 3505 1
= 13649 356
imp 13650 89
all 13651
imp 13652 89
= 13649 5
imp 13654 89
all 13655
imp 13656 89
imp 1677 13657
imp 13653 13658
+ 3541 1
= 13660 17
imp 13661 89
all 13662
imp 13663 89
= 13660 5
imp 13665 89
all 13666
imp 13667 89
imp 108 13668
imp 13664 13669
all 13670
spec 125 1965 1265
spec 13671 6 13672
spec 13659 4974 13673
= 1965 6
imp 1971 13657
spec 110 1965 1265
spec 13676 6 13677
subst 13283 6 1962 1996 13285
subst 1971 1962 6 13679 1968
mp 13675 13678 13680
mp 13648 13674 13681
= 7 1965
imp 13683 89
all 13684
imp 13685 89
= 722 168
imp 13687 89
all 13688
imp 13689 89
imp 186 1677
imp 13690 13691
spec 1842 193 1843
spec 13692 4974 13693
mp 173 13694 1265
= 193 4974
imp 11534 186
spec 110 193 1265
spec 13697 4974 13698
subst 11537 4974 289 11536 11551
subst 11534 289 4974 13700 11553
mp 13696 13699 13701
mp 13686 13695 13702
mp 13644 13682 13703
mp 13631 13640 13704
intro 13705
gen 13706
gen 13707
mp 326 13626 13708
intro 13709
= 2507 406
imp 13711 89
all 13712
imp 13713 89
* 112 64
= 13715 69
spec 13712 64 1265
* 127 9649
= 13718 1
* 311 5
* 2036 17
= 13721 5142
refl 13720
law 13723
subst 13722 311 17 1265 13724
= 1 13721
spec 3417 5 3424
subst 13726 13720 13715 13727 13724
subst 13719 13720 69 13725 13728
mp 13716 13717 13729
intro 13730
mp 13714 1265 13731
intro 13732
gen 13733
mp 314 1265 13734
intro 13735
dne 13736
intro 13737
gen 13738
gen 13739
gen 13740
mp 323 13710 13741
intro 13742
+ 11094 1
= 13744 69
imp 13745 89
all 13746
imp 13747 89
= 289 11094
imp 13749 89
all 13750
imp 13751 89
= 13744 5
imp 13753 89
all 13754
imp 13755 89
imp 13756 302
imp 13752 13757
spec 2109 11094 2110
spec 13758 59 13759
= 51 11094
= 51 1
imp 13762 302
spec 110 51 1265
spec 13763 11094 13764
= 1 11094
refl 11094
law 13767
subst 13766 11094 51 11109 13768
mp 13761 13765 13769
mp 13752 13760 13770
= 13744 148
imp 13772 89
all 13773
imp 13774 89
imp 302 13775
imp 550 13776
= 8552 2036
imp 13778 89
all 13779
imp 13780 89
imp 108 13781
imp 417 13782
all 13783
spec 8567 5 8568
spec 13784 51 13785
spec 13777 1 13786
mp 298 13787 1265
mp 302 13788 1265
mp 13748 13771 13789
intro 13790
intro 13791
gen 13792
gen 13793
mp 310 13743 13794
intro 13795
imp 97 293
spec 175 0 1265
spec 13797 1 13798
mp 97 13799 4191
gen 13800
mp 294 13796 13801
intro 13802
= 51 225
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 223 13808
imp 13809 89
= 51 244
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 242 13815
imp 13816 89
s 1928
+ 13818 1
= 13819 258
imp 13820 89
all 13821
imp 13822 89
+ 263 1928
= 51 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13823 13829
imp 13830 89
imp 13817 13831
imp 236 13832
all 13833
all 13834
imp 13810 89
imp 13835 13836
imp 13837 89
imp 13838 89
imp 13810 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
spec 285 51 1265
s 11094
= 217 13846
imp 13847 89
all 13848
imp 13849 89
* 1 13846
+ 13851 51
= 51 13852
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 13850 13857
imp 13858 89
* 168 51
s 13860
= 7 13861
imp 13862 89
all 13863
imp 13864 89
* 1 13861
+ 13866 5
= 51 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 13865 13872
imp 13873 89
+ 4982 1
* 256 51
s 13876
= 13875 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 4963
= 51 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
imp 13874 13890
imp 236 13891
all 13892
all 13893
imp 13859 89
imp 13894 13895
imp 13896 89
imp 13897 89
imp 13859 13898
imp 13899 89
spec 13842 51 1265
+ 216 0
= 13902 13846
spec 13848 0 1265
= 13902 1
+ 51 51
= 1 13846
= 13846 1
= 1 13906
= 13906 1
+ 51 0
s 13911
= 13912 193
add0 51
law 13914
refl 13912
law 13916
subst 13913 13911 51 13915 13917
addS 51 0
law 13919
subst 13910 13912 216 13918 13920
refl 13906
law 13922
subst 13909 13906 216 13921 13923
= 13846 193
refl 13846
law 13926
subst 13925 11094 51 11109 13927
subst 13908 216 13906 13924 13928
subst 13907 13846 13906 13929 13927
+ 13906 0
add0 13906
law 13932
= 13902 11539
refl 13902
law 13935
subst 13934 216 13906 13924 13936
subst 13905 13931 13906 13933 13937
subst 13905 13906 13846 13930 13938
mp 13903 13904 13939
intro 13940
mp 13850 1265 13941
* 0 13846
+ 13943 51
= 51 13944
spec 13854 0 1265
= 1 13944
= 13944 1
+ 0 51
spec 3 51 1265
= 13944 4974
= 13943 1
* 0 13906
spec 49 13906 1265
= 13943 48
refl 13943
law 13956
subst 13955 13846 13906 13929 13957
subst 13952 13953 0 13954 13958
refl 13944
law 13960
subst 13951 13943 0 13959 13961
subst 13948 13949 51 13950 13962
subst 13947 13944 51 13963 13961
mp 13945 13946 13964
intro 13965
mp 13856 13942 13966
intro 13967
mp 13859 1265 13968
mp 13894 1265 6987
mp 13859 13970 13968
intro 13971
mp 13897 13969 13972
intro 13973
mp 13900 13901 13974
intro 13975
mp 13844 13845 13976
intro 13977
gen 13978
mp 288 13803 13979
intro 13980
spec 5878 1 5879
mp 108 13982 1265
mp 187 13983 1265
mp 186 1845 13984
mp 204 13985 1265
mp 1834 1835 13986
intro 13987
dne 13988
intro 13989
intro 13990
gen 13991
gen 13992
mp 215 13981 13993
intro 13994
mp 192 13019 1265
spec 899 1 1265
+ 618 5
= 13998 1
= 1 133
refl 135
law 14001
subst 14000 135 17 1265 14002
subst 4048 17 135 14003 4056
= 13998 128
+ 51 3501
+ 112 193
+ 127 6
= 1 14008
= 14008 1
+ 127 1962
= 14011 1
+ 51 3553
= 14013 289
spec 5146 1 5147
refl 3532
law 14016
subst 14014 113 3501 14015 14017
+ 127 289
+ 51 128
= 14019 14020
spec 9416 51 9417
spec 14021 1 14022
subst 14012 3532 14006 14018 14023
= 14008 128
refl 14007
law 14026
subst 14025 193 289 11553 14027
subst 14010 3531 14006 14024 14028
subst 14009 14007 14006 14029 14027
+ 3475 1
+ 3529 5
= 14032 1
+ 3529 1
= 14034 14020
spec 10969 112 10970
spec 14035 1 14036
subst 14033 3532 14006 14018 14037
= 13998 13
refl 722
law 14040
subst 14039 356 3475 5165 14041
subst 13999 14031 14006 14038 14042
subst 13999 14006 14007 14030 14043
subst 14005 193 5 12258 14044
subst 13999 135 17 14004 14045
mp 1670 13997 14046
intro 14047
mp 901 1265 14048
intro 14049
gen 14050
mp 196 13996 14051
intro 14052
dne 14053
mp 1673 1265 14054
intro 14055
= 112 113
subst 14057 0 1 2471 3201
subst 4787 25 5 1265 14058
mp 37 1265 14059
intro 14060
dne 14061
mp 1673 1265 14062
intro 14063
mp 192 14056 14064
intro 14065
dne 14066
mp 1673 1265 14067
intro 14068
gen 14069
mp 107 1265 14070
intro 14071
dne 14072
intro 14073
intro 14074
gen 14075
gen 14076
mp 211 13995 14077
intro 14078
= 8 168
imp 14080 89
all 14081
imp 14082 89
imp 894 14083
all 14084
imp 206 14085
all 14086
imp 97 89
imp 14088 13355
all 14089
ind 206
mp 97 1265 4191
intro 14092
dne 14093
intro 14094
gen 14095
mp 14090 14091 14096
= 25 356
imp 14098 89
all 14099
imp 14100 89
spec 175 1 1265
spec 174 17 14102
imp 13412 421
spec 14104 1 1265
= 619 6
imp 14106 89
all 14107
imp 14108 89
imp 692 14109
spec 175 17 1265
spec 14110 1 14111
mp 121 14112 1265
subst 1662 193 5 12258 14113
mp 1673 1265 14114
intro 14115
mp 345 14105 14116
mp 337 14103 14117
subst 13408 193 5 12258 14118
mp 14101 1265 14119
intro 14120
gen 14121
mp 196 13996 14122
intro 14123
dne 14124
mp 14083 1265 14125
intro 14126
spec 97 6 1265
subst 13338 0 1 2471 14128
mp 14083 1265 14129
intro 14130
mp 192 14127 14131
intro 14132
dne 14133
intro 14134
gen 14135
intro 14136
gen 14137
mp 14087 14097 14138
mp 207 14079 14139
intro 14140
= 193 0
imp 14142 89
= 6 193
imp 14144 89
all 14145
imp 14146 89
imp 14143 14147
imp 198 14148
all 14149
= 0 0
imp 14151 89
= 0 193
imp 14153 89
all 14154
imp 14155 89
imp 14152 14156
ind 198
mp 14151 1265 4194
intro 14159
dne 14160
intro 14161
mp 14157 14158 14162
= 193 193
spec 14145 1 1265
refl 193
law 14166
mp 14164 14165 14167
intro 14168
intro 14169
intro 14170
gen 14171
mp 14150 14163 14172
mp 199 14141 14173
intro 14174
mp 186 1845 1265
mp 204 14176 1889
mp 1834 1835 14177
intro 14178
intro 14179
gen 14180
gen 14181
mp 190 14175 14182
intro 14183
nz 1
law 14185
+ 5 193
= 14187 1972
+ 1 6
= 14189 11539
= 6 0
imp 14190 14191
+ 1 168
= 14193 13
= 168 5
imp 14194 14195
all 14196
spec 46 193 1265
spec 14197 0 14198
spec 14192 5 14199
+ 17 6
= 14201 1
= 1 1974
refl 1972
law 14204
subst 14203 1972 5 1978 14205
subst 11510 5 1972 14206 1265
+ 17 1962
= 14208 1
+ 17 289
= 14210 11519
spec 9260 51 9261
spec 14211 1 14212
subst 14209 10440 11507 11517 14213
= 14201 25
refl 14187
law 14216
subst 14215 193 289 11553 14217
subst 14202 10439 11507 14214 14218
subst 14202 11507 7 11529 14219
subst 14202 7 1972 14207 14220
mp 14188 14200 14221
mp 14142 14186 14222
mp 89 1265 14223
intro 14224
gen 14225
mp 179 1265 14226
intro 14227
dne 14228
intro 14229
gen 14230
mp 182 14184 14231
intro 14232
spec 13688 1 1265
+ 356 5
= 14235 193
= 1 135
refl 25
law 14238
subst 14237 25 5 1265 14239
subst 1885 5 25 14240 1887
= 14235 1
+ 51 42
s 25
s 135
= 1 14245
= 14245 1
+ 42 51
+ 5 112
+ 14249 51
= 14250 1
+ 1 3473
spec 10441 17 10443
+ 1 1969
+ 5 3505
= 14255 8
refl 14254
law 14257
subst 14256 1969 3473 3504 14258
+ 14249 1
= 14260 9258
spec 22 17 8969
spec 14261 51 14262
subst 14251 14254 14252 14259 14263
subst 14251 14252 14243 14253 14264
s 42
= 1 14250
+ 42 0
s 14268
+ 14249 0
s 14270
= 14271 193
add0 42
law 14273
refl 14269
law 14275
subst 14272 14268 42 14274 14276
addS 42 0
law 14278
subst 14251 14269 14266 14277 14279
refl 14248
law 14281
subst 14267 14248 14266 14280 14282
= 14245 193
spec 3502 1 3503
refl 14244
law 14286
subst 14284 25 42 14285 14287
subst 14247 14266 14248 14283 14288
subst 14247 14248 14243 14265 14289
subst 14246 14244 14243 14290 14287
+ 3475 5
= 14292 1
+ 51 135
= 14294 289
refl 11519
law 14296
subst 14295 25 42 14285 14297
= 14031 3532
spec 10969 17 10970
spec 14299 1 14300
subst 14293 11519 14243 14298 14301
= 14235 13
refl 169
law 14304
subst 14303 168 3473 3519 14305
subst 14242 11518 14243 14302 14306
subst 14242 14243 14244 14291 14307
subst 14236 25 5 14241 14308
mp 170 14234 14309
intro 14310
mp 13690 1265 14311
intro 14312
gen 14313
mp 107 1265 14314
intro 14315
dne 14316
intro 14317
gen 14318
gen 14319
mp 176 14233 14320
intro 14321
spec 130 1 1265
+ 113 5
= 14324 18
= 3554 113
= 3553 112
imp 14326 14327
= 6426 8
= 6425 5
imp 14329 14330
all 14331
spec 40 113 1265
spec 14332 17 14333
spec 14328 5 14334
+ 3553 17
= 14336 1
+ 1 14249
+ 133 5
= 1 14339
= 14339 1
+ 3468 5
= 14342 1
+ 5 3501
spec 32 112 9276
+ 17 3553
= 14346 25
refl 9258
law 14348
subst 14347 113 3501 14015 14349
+ 3468 1
+ 17 128
= 14351 14352
spec 8926 112 8927
spec 14353 1 14354
subst 14343 9258 14344 14350 14355
subst 14343 14344 14338 14345 14356
= 14339 13
spec 5146 5 5147
refl 159
law 14360
subst 14358 135 14249 14359 14361
subst 14341 14260 14338 14357 14362
subst 14340 159 14338 14363 14361
+ 3501 5
+ 5 127
+ 14366 17
= 14367 1
+ 1 135
+ 5 133
= 14370 8
refl 14369
law 14372
subst 14371 135 14249 14359 14373
+ 14366 1
= 14375 3535
spec 22 112 8969
spec 14376 5 14377
subst 14368 14369 14338 14374 14378
= 14336 42
refl 14324
law 14381
subst 14380 113 3501 14015 14382
subst 14337 14365 14338 14379 14383
subst 14337 14338 159 14364 14384
subst 14337 159 18 1265 14385
mp 14325 14335 14386
mp 114 14323 14387
intro 14388
mp 132 1265 14389
intro 14390
gen 14391
mp 162 1265 14392
intro 14393
dne 14394
intro 14395
gen 14396
gen 14397
gen 14398
mp 167 14322 14399
intro 14400
= 5054 146
imp 14402 89
all 14403
imp 14404 89
= 5066 1129
imp 14406 89
all 14407
imp 14408 89
+ 4963 2507
+ 1129 14410
= 14411 146
spec 14407 14410 1265
+ 4968 64
+ 3318 14414
= 14415 1036
= 1 8813
refl 532
law 14418
subst 14417 532 127 1265 14419
subst 7763 127 532 14420 7765
* 8813 5
+ 4968 14422
+ 3318 14423
* 8813 1
= 14424 14425
= 1 3553
refl 113
law 14428
subst 14427 113 17 1265 14429
subst 4048 17 113 14430 4056
= 14424 1
+ 4963 854
+ 2130 14433
+ 64 14434
* 532 113
* 8813 3553
= 1 14437
= 14437 1
+ 5 252
* 14440 3501
+ 17 569
* 14442 14366
= 14443 1
+ 64 4963
+ 2130 854
+ 14445 14446
+ 9649 4968
+ 915 5328
+ 14448 14449
= 14450 1
+ 4963 14446
+ 64 14452
+ 4968 14449
+ 9649 14454
= 14455 9667
+ 4968 8896
+ 915 4969
= 14457 14458
spec 11955 2130 11956
spec 14459 854 14460
refl 14453
law 14462
subst 14456 14452 14434 14461 14463
+ 14448 1
+ 9649 4969
= 14465 14466
spec 9777 4963 9778
spec 14467 14446 14468
subst 14451 14453 14435 14464 14469
* 5 3501
* 252 3501
+ 14471 14472
* 17 14366
* 569 14366
+ 14474 14475
= 14476 1
+ 14445 14472
+ 14448 14475
= 14479 14465
= 14475 1
+ 2129 1129
+ 2044 3318
= 14483 1
+ 2130 1129
+ 915 3318
= 14486 8896
spec 9487 112 9488
refl 14485
law 14489
subst 14487 1129 854 14488 14490
+ 1 3318
= 14483 14492
refl 14482
law 14494
subst 14493 2129 2130 9489 14495
subst 14484 14485 14446 14491 14496
* 569 8
+ 2044 9486
= 14498 14499
* 576 8
+ 2052 12073
= 14501 14502
all 14503
spec 74 252 1265
spec 14504 1 14505
spec 14500 112 14506
subst 14481 14482 14446 14497 14507
refl 14478
law 14509
subst 14480 14472 14446 14508 14510
+ 1 14475
= 14476 14512
= 14474 1
+ 59 4963
+ 69 4968
= 14516 4970
refl 14515
law 14518
subst 14517 59 64 11014 14519
spec 9037 1 9038
spec 72 112 14521
subst 14514 14515 14445 14520 14522
refl 14473
law 14524
subst 14513 14471 14445 14523 14525
subst 14477 14478 14447 14511 14526
* 14442 1
+ 70 9486
= 14528 14529
* 135 1
+ 311 59
= 14531 14532
all 14533
spec 80 5 1265
spec 14534 252 14535
spec 14530 3501 14536
subst 14444 14473 14447 14527 14537
subst 14444 14447 14435 14470 14538
* 14440 113
* 14442 3553
= 14541 14528
refl 14540
law 14543
subst 14542 113 3501 14015 14544
* 1 3553
= 14437 14546
spec 9129 5 9130
refl 14436
law 14549
subst 14547 532 14440 14548 14550
subst 14439 14540 14441 14545 14551
subst 14439 14441 14435 14539 14552
subst 14438 14436 14435 14553 14550
+ 2130 4963
+ 64 14555
+ 854 14556
+ 915 4968
+ 9649 14558
+ 5328 14559
= 14560 1
+ 854 14555
+ 64 14562
+ 5328 14558
+ 9649 14564
= 14565 9667
= 14564 1
+ 854 4963
+ 2130 14568
+ 5328 4968
+ 915 14570
= 14571 8896
+ 5328 1
+ 1 5328
= 14573 14574
spec 15 854 1265
spec 14575 4963 14576
refl 14569
law 14578
subst 14572 14568 14433 14577 14579
+ 5328 8896
+ 915 14573
= 14581 14582
+ 5355 8
+ 5355 1
+ 5 14585
= 14584 14586
all 14587
spec 34 854 1265
spec 14588 2130 14589
spec 14583 4963 14590
subst 14567 14569 14434 14580 14591
refl 14563
law 14593
subst 14566 14562 14434 14592 14594
+ 5328 9667
+ 9649 14573
= 14596 14597
spec 14588 64 14589
spec 14598 14555 14599
subst 14561 14563 14435 14595 14600
* 532 1
+ 4963 14602
+ 854 14603
+ 5328 14423
= 14605 14573
= 14423 1
+ 64 2130
+ 4963 14608
+ 9649 915
+ 4968 14610
= 14611 1
+ 4963 2130
+ 64 14613
+ 4968 915
+ 9649 14615
= 14616 9667
spec 4971 2130 4972
refl 14614
law 14619
subst 14617 14613 14555 14618 14620
+ 4968 9667
= 14622 14466
spec 11955 64 11956
spec 14623 2130 14624
subst 14612 14614 14556 14621 14625
= 14423 4969
= 14422 1
* 14440 1
* 14442 5
= 14630 1
+ 59 2129
+ 69 2044
= 14633 1
+ 64 2129
+ 9649 2044
= 14636 9667
refl 14635
law 14638
subst 14637 2129 2130 9489 14639
= 14633 9493
refl 14632
law 14642
subst 14641 59 64 11014 14643
subst 14634 14635 14608 14640 14644
spec 14530 1 14536
subst 14631 14632 14608 14645 14646
= 14422 64
refl 14602
law 14649
subst 14648 532 14440 14548 14650
subst 14628 14629 14608 14647 14651
refl 14603
law 14653
subst 14627 14602 14608 14652 14654
subst 14607 14609 14556 14626 14655
refl 14604
law 14657
subst 14606 14603 14556 14656 14658
+ 1 14423
= 14424 14660
+ 1129 14603
refl 14662
law 14663
subst 14661 1129 854 14488 14664
subst 14432 14604 14557 14659 14665
subst 14432 14557 14435 14601 14666
subst 14432 14435 14436 14554 14667
subst 14426 113 17 14431 14668
subst 14416 532 127 14421 14669
mp 14412 14413 14670
intro 14671
mp 14409 1265 14672
intro 14673
gen 14674
mp 116 1265 14675
intro 14676
dne 14677
mp 14405 1265 14678
intro 14679
gen 14680
mp 131 1265 14681
intro 14682
dne 14683
intro 14684
intro 14685
gen 14686
gen 14687
gen 14688
gen 14689
mp 158 14401 14690
intro 14691
+ 3465 1
= 14693 133
imp 14694 89
all 14695
imp 14696 89
+ 1132 1
= 14698 3465
imp 14699 89
all 14700
imp 14701 89
+ 3465 8
= 14703 133
spec 14700 8 1265
+ 1132 18
= 14706 3501
+ 8813 1
= 14706 14708
= 14706 1
+ 5 3526
+ 1 14711
+ 532 113
+ 8813 3553
= 1 14714
= 14714 1
+ 14440 3501
+ 14442 14366
= 14718 1
+ 1 3526
+ 5 14720
spec 32 3526 9276
+ 252 3501
+ 5 14723
+ 569 14366
+ 17 14725
= 14726 25
= 14725 1
+ 1 3465
+ 5 1132
= 14730 8
spec 9129 112 9130
refl 14729
law 14733
subst 14731 3465 3526 14732 14734
+ 576 8
+ 5 2433
= 14736 14737
all 14738
spec 34 252 1265
spec 14739 1 14740
spec 3493 112 14741
subst 14728 14729 14720 14735 14742
refl 14724
law 14744
subst 14727 14723 14720 14743 14745
+ 14442 1
+ 17 2424
= 14747 14748
spec 8926 252 8927
spec 14749 3501 14750
subst 14719 14724 14721 14746 14751
subst 14719 14721 14712 14722 14752
+ 14440 113
+ 14442 3553
= 14755 14747
refl 14754
law 14757
subst 14756 113 3501 14015 14758
+ 1 3553
= 14714 14760
refl 14713
law 14762
subst 14761 532 14440 14548 14763
subst 14716 14754 14717 14759 14764
subst 14716 14717 14712 14753 14765
subst 14715 14713 14712 14766 14763
+ 3526 13
+ 127 569
+ 14769 8978
= 14770 1
+ 1 14440
+ 112 14772
+ 5 14442
+ 127 14774
= 14775 1
+ 112 14440
+ 1 14777
+ 127 14442
+ 5 14779
= 14780 8
+ 127 25
= 14782 14352
spec 9416 5 9417
spec 14783 252 14784
refl 14778
law 14786
subst 14781 14777 14711 14785 14787
spec 3536 14440 9424
subst 14776 14778 14712 14788 14789
+ 252 13
+ 112 14791
+ 569 8978
+ 127 14793
= 14794 128
= 14793 1
+ 1 532
+ 5 8813
= 14798 8
refl 14797
law 14800
subst 14799 532 14440 14548 14801
spec 3493 5 14741
subst 14796 14797 14772 14802 14803
refl 14792
law 14805
subst 14795 14791 14772 14804 14806
+ 14769 1
+ 127 2424
= 14808 14809
+ 532 1
= 14811 9413
all 14812
spec 23 112 1265
spec 14813 252 14814
spec 14810 13 14815
subst 14771 14792 14773 14807 14816
subst 14771 14773 14712 14790 14817
+ 3526 8
+ 14769 18
= 14820 14808
refl 14819
law 14822
subst 14821 8 13 9218 14823
+ 1 18
= 14706 14825
refl 14703
law 14827
subst 14826 3465 3526 14732 14828
subst 14710 14819 14768 14824 14829
subst 14710 14768 14712 14818 14830
subst 14710 14712 14713 14767 14831
subst 14709 113 17 14431 14832
subst 14707 532 127 14421 14833
mp 14704 14705 14834
intro 14835
mp 14702 1265 14836
intro 14837
gen 14838
mp 116 1265 14839
intro 14840
dne 14841
mp 14697 1265 14842
intro 14843
gen 14844
mp 131 1265 14845
intro 14846
dne 14847
intro 14848
intro 14849
gen 14850
gen 14851
gen 14852
gen 14853
mp 145 14692 14854
intro 14855
= 3534 17
spec 13604 8 1265
+ 252 18
= 14859 1
= 14859 13
= 1 6425
subst 14862 3553 112 1265 6555
refl 112
law 14864
subst 10760 112 3553 14863 14865
+ 1 14366
+ 6425 5
= 1 14868
= 14868 1
+ 6734 5
= 14871 1
+ 5 5145
spec 32 127 9276
+ 17 532
= 14875 25
spec 3482 1 3483
refl 3535
law 14878
subst 14876 128 5145 14877 14879
+ 6734 1
+ 17 1640
= 14881 14882
spec 8926 127 8927
spec 14883 1 14884
subst 14872 3535 14873 14880 14885
subst 14872 14873 14867 14874 14886
= 14868 13
spec 3482 5 3483
refl 3554
law 14890
subst 14888 3553 14366 14889 14891
subst 14870 14375 14867 14887 14892
subst 14869 3554 14867 14893 14891
+ 127 13
+ 252 8978
= 14896 1
+ 5 6425
= 14898 8
refl 14760
law 14900
subst 14899 3553 14366 14889 14901
spec 3494 1 3495
spec 9415 5 14903
subst 14897 14760 14867 14902 14904
= 14859 1640
refl 3534
law 14907
subst 14906 8 13 9218 14908
subst 14860 14895 14867 14905 14909
subst 14860 14867 3554 14894 14910
subst 14861 3553 112 14866 14911
subst 14860 113 17 14431 14912
mp 14857 14858 14913
intro 14914
mp 13606 1265 14915
intro 14916
gen 14917
mp 116 1265 14918
intro 14919
dne 14920
mp 8480 1265 14921
intro 14922
gen 14923
mp 116 1265 14924
intro 14925
dne 14926
intro 14927
intro 14928
gen 14929
gen 14930
gen 14931
mp 126 14856 14932
intro 14933
= 1972 1
spec 106 0 1265
= 1974 1
subst 14937 5 1 1265 1978
mp 14935 14936 14938
intro 14939
intro 14940
gen 14941
gen 14942
mp 111 14934 14943
intro 14944
= 4974 193
spec 100 51 1265
= 1 6
subst 14948 193 289 11553 14167
subst 11538 289 193 14949 11536
mp 14946 14947 14950
intro 14951
gen 14952
mp 103 14945 14953
intro 14954
spec 95 1 1265
spec 3 1 1265
mp 3 14956 14957
intro 14958
gen 14959
mp 98 14955 14960
intro 14961
= 11539 1
spec 90 0 1265
mp 14963 14964 11543
intro 14965
gen 14966
mp 93 14962 14967
intro 14968
* 69 193
* 5 193
* 17 14971
= 14970 14972
imp 84 14973
all 14974
* 59 0
* 1 0
* 5 14977
= 14976 14978
ind 84
* 69 0
= 14981 1
* 5 0
= 4209 70
= 1 14983
mul0 1
law 14986
refl 14977
law 14988
subst 14985 14977 0 14987 14989
refl 14983
law 14991
subst 14984 0 14977 14990 14992
= 1 4209
mul0 5
law 14995
subst 14994 14983 0 14996 14992
subst 2458 14983 14978 14993 14997
mul0 59
law 14999
subst 14982 0 14978 14998 15000
mp 14979 14980 15001
* 406 6
= 15003 1
+ 82 69
* 406 5
+ 15006 406
= 15007 1
+ 83 69
+ 12180 406
= 15010 1
+ 59 5
* 17 15012
+ 69 17
* 112 15014
= 15015 311
* 17 6
= 1 15017
mulS 5 1
law 15019
refl 14971
law 15021
subst 15018 14971 15012 15020 15022
refl 15013
law 15024
subst 15016 15012 14971 15023 15025
= 1 15015
+ 69 1
* 112 15028
+ 12180 311
= 15029 15030
spec 9843 59 9844
spec 15031 5 15032
subst 15027 15013 15009 15033 15025
subst 15011 15013 14972 15026 15034
= 15007 11316
refl 15005
law 15037
subst 15036 82 83 1265 15038
subst 15008 15009 14972 15035 15039
mulS 69 1
law 15041
subst 15004 15005 14972 15040 15042
intro 15043
gen 15044
mp 14975 15002 15045
gen 15046
gen 15047
mp 87 14969 15048
intro 15049
+ 112 17
* 15051 5
= 15052 1
* 1 18
* 5 15051
= 15055 1
+ 5142 64
+ 4963 9649
= 15058 1
+ 70 64
+ 148 9649
= 15061 4151
spec 66 1 1265
spec 65 5 15063
refl 15060
law 15065
subst 15062 64 59 15064 15066
+ 1 9649
= 15058 15068
spec 65 17 15063
refl 15057
law 15071
subst 15069 5142 70 15070 15072
subst 15059 15060 77 15067 15073
* 5 113
+ 4963 59
= 15075 15076
spec 73 17 9073
spec 15077 5 15078
subst 15056 15057 77 15074 15079
* 15051 1
* 1 15051
= 15081 15082
spec 66 18 1265
spec 15083 1 15084
subst 15053 15054 77 15080 15085
gen 15086
gen 15087
gen 15088
mp 81 15050 15089
intro 15090
* 17 14187
* 17 193
+ 69 15093
= 15092 15094
imp 72 15095
all 15096
* 5 11539
+ 59 14983
= 15098 15099
ind 72
* 17 1972
= 15102 1
= 69 1
+ 59 0
+ 69 0
= 15106 15028
refl 15105
law 15108
subst 15107 0 14983 14997 15109
= 1 15106
add0 59
law 15112
subst 15111 15105 59 15113 15109
subst 15104 15105 15099 15110 15114
= 15102 70
refl 15098
law 15117
subst 15116 11539 1 11543 15118
subst 15103 59 15099 15115 15119
mp 15100 15101 15120
* 112 14201
= 15122 1
* 17 9
s 18
* 112 15125
= 15126 1
+ 68 17
* 112 18
+ 15129 112
= 15130 1
+ 71 17
+ 406 148
+ 15133 112
= 15134 1
+ 70 17
+ 69 15136
+ 148 112
+ 406 15138
+ 406 1
= 15139 15140
* 112 6
= 1 15142
mulS 17 1
law 15144
refl 15093
law 15146
subst 15143 15093 15136 15145 15147
refl 15137
law 15149
subst 15141 15136 15093 15148 15150
+ 15133 1
+ 406 4151
= 15152 15153
+ 3070 5
+ 15155 1
+ 3070 8
= 15156 15157
all 15158
spec 23 69 1265
spec 15159 70 15160
spec 15154 17 15161
subst 15135 15137 15094 15151 15162
= 15130 3501
refl 15128
law 15165
subst 15164 68 71 1265 15166
subst 15131 15132 15094 15163 15167
mulS 17 8
law 15169
subst 15127 15128 15094 15168 15170
= 15122 311
addS 5 1
law 15173
refl 15092
law 15175
subst 15172 14187 9 15174 15176
subst 15123 15124 15094 15171 15177
intro 15178
gen 15179
mp 15097 15121 15180
gen 15181
gen 15182
mp 75 15091 15183
intro 15184
= 14971 13040
imp 65 15186
all 15187
= 14977 48
ind 65
= 14983 1
* 0 5
= 1 15192
spec 49 1 1265
refl 48
law 15195
subst 15193 48 0 15194 15196
subst 15191 0 48 15197 14987
mp 15189 15190 15198
= 15017 1
= 15014 1
+ 64 5
* 6 17
= 1 15203
spec 62 1 1265
spec 61 5 15205
refl 13040
law 15207
subst 15204 13040 15202 15206 15208
= 15014 42
refl 15012
law 15211
subst 15210 59 64 1265 15212
subst 15201 15202 13040 15209 15213
subst 15200 15012 13040 15214 15020
intro 15215
gen 15216
mp 15188 15199 15217
gen 15218
mp 67 15185 15219
intro 15220
* 6 193
+ 14971 193
= 15222 15223
imp 61 15224
all 15225
+ 14977 0
= 13164 15227
ind 61
= 13168 1
+ 14983 0
= 1 15231
add0 14977
law 15233
refl 15227
law 15235
subst 15232 15227 14977 15234 15236
subst 2458 14977 15227 15237 14990
subst 15230 0 15227 15238 13172
mp 15228 15229 15239
* 168 6
= 15241 1
+ 11761 168
= 15243 1
+ 60 6
+ 69 5
+ 15246 168
= 15247 1
+ 60 5
s 15249
+ 15246 17
s 15251
= 15252 1
+ 15012 1
s 15254
+ 15014 5
s 15256
= 15257 1
+ 15012 193
+ 15014 6
= 15260 14189
refl 15259
law 15262
subst 15261 15012 14971 15023 15263
= 1 15260
addS 15012 1
law 15266
subst 15265 15259 15255 15267 15263
subst 15258 15259 15223 15264 15268
= 15252 193
+ 15246 1
+ 15028 5
= 15271 15272
+ 502 1
+ 15140 5
= 15274 15275
all 15276
spec 29 59 1265
spec 15277 1 15278
spec 15273 5 15279
refl 15250
law 15281
subst 15270 15249 15254 15280 15282
subst 15253 15255 15223 15269 15283
addS 60 5
law 15285
subst 15248 15250 15223 15284 15286
= 15243 14193
subst 15288 58 60 1265 13292
subst 15244 15245 15223 15287 15289
mulS 6 1
law 15291
subst 15242 13290 15223 15290 15292
intro 15293
gen 15294
mp 15226 15240 15295
gen 15296
mp 63 15221 15297
intro 15298
* 51 193
= 15300 193
imp 56 15301
all 15302
* 51 0
= 15304 0
ind 56
mul0 51
law 15307
mp 15305 15306 15308
* 51 6
= 15310 1
+ 55 51
+ 218 51
= 15313 1
+ 55 0
s 15315
+ 218 0
s 15317
= 15318 1
s 55
= 219 193
refl 15320
law 15322
subst 15321 55 1 1265 15323
= 15318 193
add0 55
law 15326
refl 15316
law 15328
subst 15325 15315 55 15327 15329
subst 15319 15320 193 15324 15330
addS 55 0
law 15332
subst 15314 15316 193 15331 15333
mulS 51 1
law 15335
subst 15311 15312 193 15334 15336
intro 15337
gen 15338
mp 15303 15309 15339
mp 57 15299 15340
intro 15341
= 9020 1
+ 14977 1
+ 14983 5
= 15345 1
= 15345 13
refl 15344
law 15348
subst 15347 14977 0 14987 15349
subst 15346 2 1 14957 15350
mulS 1 0
law 15352
subst 15343 15344 1 15351 15353
gen 15354
mp 54 15342 15355
intro 15356
* 0 193
= 15358 0
imp 49 15359
all 15360
* 0 0
= 15362 0
ind 49
mul0 0
law 15365
mp 15363 15364 15366
* 0 6
= 15368 1
+ 48 0
+ 15192 0
= 15371 1
add0 48
law 15373
subst 15372 48 0 1265 15374
mulS 0 1
law 15376
subst 15369 15370 0 15375 15377
intro 15378
gen 15379
mp 15361 15367 15380
mp 50 15357 15381
intro 15382
= 113 25
imp 15384 1250
= 128 8
= 127 5
imp 15386 15387
all 15388
spec 40 17 1265
spec 15389 5 15390
spec 15385 1 15391
= 135 1
= 14249 1
spec 14 5 11535
subst 15394 13 8 15395 1265
subst 15393 42 8 15396 14285
mp 36 15392 15397
intro 15398
gen 15399
gen 15400
gen 15401
mp 47 15383 15402
intro 15403
+ 17 193
= 15405 14187
imp 15406 37
imp 38 15407
all 15408
= 1972 11539
imp 15410 104
ind 38
subst 14937 11539 1 11543 1265
subst 1373 1972 1 15413 14206
intro 15414
mp 15411 15412 15415
= 14244 9
inj 25 8
law 15418
+ 112 6
= 15420 1
subst 15421 14187 9 15174 1265
= 1 15420
addS 17 1
law 15424
refl 15405
law 15426
subst 15423 15405 14244 15425 15427
subst 14247 15405 9 15422 15428
mp 15417 15419 15429
mp 36 1265 15430
intro 15431
intro 15432
gen 15433
mp 15409 15416 15434
gen 15435
gen 15436
mp 41 15404 15437
intro 15438
+ 112 18
= 15440 1
+ 15051 5
= 15442 1
+ 8978 1
+ 17 112
+ 15445 1
= 15446 9694
spec 8926 17 8927
spec 15447 1 15448
= 15442 13
spec 3502 5 3503
refl 19
law 15452
subst 15450 18 8978 15451 15453
subst 15443 15444 31 15449 15454
= 1 15442
+ 15051 1
= 15457 9693
spec 3556 5 3557
spec 15458 1 15459
subst 15456 19 20 15460 15453
subst 15441 19 31 15455 15461
gen 15462
gen 15463
gen 15464
mp 35 15439 15465
intro 15466
+ 17 13
+ 135 17
= 1 15469
spec 3556 1 3557
spec 8925 5 15471
refl 26
law 15473
subst 15470 26 15468 15472 15474
= 15440 113
refl 20
law 15477
subst 15476 8 13 9218 15478
subst 15441 15468 26 15475 15479
subst 15443 20 26 15480 15460
gen 15481
gen 15482
gen 15483
mp 30 15467 15484
intro 15485
+ 18 193
+ 17 14187
= 15487 15488
imp 21 15489
all 15490
+ 8 0
+ 5 11539
= 15492 15493
ind 21
+ 18 0
= 15496 1
= 18 25
= 1 1972
refl 11539
law 15500
subst 15499 11539 1 11543 15501
refl 8
law 15503
subst 15498 1 11539 15502 15504
add0 8
law 15506
subst 15497 8 15493 15505 15507
mp 15494 15495 15508
+ 15051 6
= 15510 1
s 19
s 15442
= 15513 1
s 20
s 15440
= 15516 1
+ 17 9
+ 112 15125
= 15519 113
= 1 14201
subst 15521 14187 9 15174 14217
refl 15518
law 15523
subst 15520 9 14187 15522 15524
= 1 15519
addS 17 8
law 15527
subst 15526 15518 15515 15528 15524
subst 15517 15518 15488 15525 15529
= 15513 193
refl 15512
law 15532
subst 15531 19 20 1265 15533
subst 15514 15515 15488 15530 15534
addS 18 1
law 15536
subst 15511 15512 15488 15535 15537
intro 15538
gen 15539
mp 15491 15509 15540
gen 15541
gen 15542
mp 24 15486 15543
intro 15544
= 14187 11502
imp 14 15546
all 15547
= 11539 2
ind 14
+ 0 5
= 1 15551
refl 2
law 15553
subst 15552 2 1 14957 15554
subst 14935 1 2 15555 11543
mp 15549 15550 15556
= 15125 1
s 13
= 1 11505
spec 11 1 1265
spec 10 5 15561
subst 15560 11502 15559 15562 11555
= 15125 193
refl 9
law 15565
subst 15564 8 13 1265 15566
subst 15558 15559 11502 15563 15567
subst 14202 9 11502 15568 15174
intro 15569
gen 15570
mp 15548 15557 15571
gen 15572
mp 16 15545 15573
intro 15574
+ 6 193
s 14187
= 15576 15577
imp 10 15578
all 15579
+ 193 0
= 15581 11540
ind 10
+ 6 0
= 15584 1
subst 14144 1 11539 15502 14167
add0 193
law 15587
subst 15585 193 11540 15586 15588
mp 15582 15583 15589
+ 168 6
= 15591 1
s 7
s 11508
= 15594 1
s 9
s 15125
= 15597 193
refl 15596
law 15599
subst 15598 9 14187 15522 15600
= 15594 193
refl 15593
law 15603
subst 15602 7 9 1265 15604
subst 15595 15596 15577 15601 15605
addS 6 1
law 15607
subst 15592 15593 15577 15606 15608
intro 15609
gen 15610
mp 15580 15590 15611
gen 15612
mp 12 15575 15613
intro 15614
+ 0 193
= 15616 193
imp 3 15617
all 15618
+ 0 0
= 15620 0
ind 3
add0 0
law 15623
mp 15621 15622 15624
+ 0 6
= 15626 1
s 2
s 15551
= 15629 193
refl 15628
law 15631
subst 15630 2 1 1265 15632
addS 0 1
law 15634
subst 15627 15628 193 15633 15635
intro 15636
gen 15637
mp 15619 15625 15638
mp 4 15615 15639"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4))))) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (n3 = n4))))) → (n1 = n2)))))) :=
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
