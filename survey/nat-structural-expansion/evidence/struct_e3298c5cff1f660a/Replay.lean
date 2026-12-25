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
s 0
v n0
+ 5 6
v n1
= 7 8
imp 9 3
all 10
imp 11 3
s 1
s 13
+ 14 6
* 13 8
s 16
= 15 17
imp 18 3
all 19
imp 20 3
* 6 17
+ 22 13
= 0 23
imp 24 3
all 25
imp 26 3
imp 27 3
imp 21 28
imp 29 3
v n9
= 7 31
imp 32 3
all 33
imp 34 3
s 8
+ 36 6
v n3
* 5 38
s 39
= 37 40
imp 41 3
all 42
imp 43 3
v n4
* 6 40
+ 46 8
= 45 47
imp 48 3
all 49
imp 50 3
imp 51 3
imp 44 52
imp 53 3
v n8
* 8 55
s 56
+ 57 6
s 5
* 59 38
s 60
= 58 61
imp 62 3
all 63
imp 64 3
* 6 61
+ 66 56
= 45 67
imp 68 3
all 69
imp 70 3
imp 71 3
imp 65 72
imp 73 3
imp 54 74
imp 35 75
all 76
all 77
s 45
+ 79 6
v n7
s 81
* 82 8
s 83
= 80 84
imp 85 3
all 86
imp 87 3
* 6 84
+ 89 45
= 0 90
imp 91 3
all 92
imp 93 3
imp 94 3
imp 88 95
imp 96 3
imp 97 3
imp 78 98
imp 99 3
imp 100 3
imp 30 101
imp 102 3
imp 103 3
all 104
imp 105 3
imp 106 3
all 107
imp 108 3
* 8 81
s 110
+ 111 6
= 112 61
imp 113 3
all 114
imp 115 3
+ 66 110
= 45 117
imp 118 3
all 119
imp 120 3
imp 121 3
imp 116 122
imp 123 3
imp 54 124
imp 35 125
all 126
all 127
s 38
+ 129 6
= 130 84
imp 131 3
all 132
imp 133 3
+ 89 38
= 0 135
imp 136 3
all 137
imp 138 3
imp 139 3
imp 134 140
imp 141 3
imp 142 3
imp 128 143
imp 144 3
imp 145 3
imp 30 146
imp 147 3
imp 148 3
all 149
imp 150 3
imp 151 3
all 152
imp 153 3
imp 154 12
imp 109 155
all 156
all 157
imp 12 158
imp 4 159
all 160
all 161
all 162"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 151 5
imp 165 80
all 166
imp 167 80
imp 95 80
imp 168 169
all 170
all 171
= 1 0
imp 173 80
s 1
= 5 175
imp 176 80
all 177
imp 178 80
imp 174 179
all 180
imp 99 80
= 8 17
imp 183 80
all 184
imp 185 80
imp 182 186
all 187
all 188
imp 169 168
imp 99 190
all 191
all 192
imp 186 95
imp 99 194
all 195
all 196
+ 51 1
= 198 5
imp 199 80
all 200
imp 201 80
imp 202 179
all 203
= 198 6
imp 205 80
all 206
imp 207 80
all 208
s 103
= 7 210
imp 211 80
all 212
imp 213 80
* 210 1
+ 215 5
= 216 17
imp 217 80
all 218
imp 219 80
imp 220 80
imp 214 221
imp 222 80
imp 223 80
all 224
imp 225 80
all 226
all 227
* 150 103
s 229
= 7 230
imp 231 80
all 232
imp 233 80
* 230 1
+ 235 5
= 236 118
imp 237 80
all 238
imp 239 80
imp 240 80
imp 234 241
imp 242 80
* 1 230
+ 244 5
= 118 245
imp 246 80
all 247
imp 248 80
imp 249 80
imp 234 250
imp 251 80
imp 243 252
all 253
all 254
all 255
all 256
imp 252 80
all 258
imp 259 80
all 260
all 261
all 262
= 7 17
imp 264 80
all 265
imp 266 80
imp 182 267
all 268
all 269
s 118
+ 271 1
v n5
s 273
= 272 274
imp 275 80
all 276
imp 277 80
* 271 5
+ 279 103
= 280 273
* 271 1
+ 282 17
= 283 273
imp 284 186
imp 281 285
imp 278 286
all 287
all 288
all 289
all 290
all 291
all 292
= 151 210
imp 294 80
all 295
imp 296 80
+ 215 17
= 298 118
imp 299 80
all 300
imp 301 80
imp 302 80
imp 297 303
imp 304 80
= 216 118
imp 306 80
all 307
imp 308 80
imp 309 80
imp 214 310
imp 311 80
imp 312 95
imp 305 313
all 314
all 315
all 316
all 317
imp 252 243
all 319
all 320
all 321
all 322
* 210 118
s 324
= 151 325
imp 326 80
all 327
imp 328 80
* 1 325
+ 330 17
= 273 331
imp 332 80
all 333
imp 334 80
imp 335 80
imp 329 336
imp 337 80
= 7 325
imp 339 80
all 340
imp 341 80
+ 330 5
= 273 343
imp 344 80
all 345
imp 346 80
imp 347 80
imp 342 348
imp 349 80
imp 350 95
imp 338 351
all 352
all 353
all 354
all 355
all 356
s 51
+ 358 1
* 51 5
s 360
= 359 361
imp 362 80
all 363
imp 364 80
* 1 361
+ 366 51
= 17 367
imp 368 80
all 369
imp 370 80
imp 371 80
imp 365 372
imp 373 80
v n6
s 375
= 151 376
imp 377 80
all 378
imp 379 80
v n7
* 5 381
s 382
+ 383 1
s 150
* 385 103
s 386
= 384 387
imp 388 80
all 389
imp 390 80
* 1 387
+ 392 382
= 118 393
imp 394 80
all 395
imp 396 80
imp 397 80
imp 391 398
imp 399 80
imp 252 400
imp 380 401
all 402
all 403
+ 210 1
s 271
* 406 5
s 407
= 405 408
imp 409 80
all 410
imp 411 80
* 1 408
+ 413 103
= 17 414
imp 415 80
all 416
imp 417 80
imp 418 80
imp 412 419
imp 420 80
imp 421 80
imp 404 422
imp 423 80
imp 424 80
imp 374 425
imp 426 80
imp 427 80
all 428
imp 429 80
imp 430 80
all 431
imp 432 80
= 151 381
imp 434 80
all 435
imp 436 80
v n8
* 5 438
s 439
+ 440 1
= 441 387
imp 442 80
all 443
imp 444 80
+ 392 439
= 118 446
imp 447 80
all 448
imp 449 80
imp 450 80
imp 445 451
imp 452 80
imp 252 453
imp 437 454
all 455
all 456
* 274 5
s 458
= 405 459
imp 460 80
all 461
imp 462 80
* 1 459
+ 464 103
= 17 465
imp 466 80
all 467
imp 468 80
imp 469 80
imp 463 470
imp 471 80
imp 472 80
imp 457 473
imp 474 80
imp 475 80
imp 374 476
imp 477 80
imp 478 80
all 479
imp 480 80
imp 481 80
all 482
imp 483 80
* 1 103
= 5 485
imp 486 80
imp 484 487
imp 488 80
imp 489 80
all 490
imp 491 80
imp 433 492
all 493
all 494
all 495
= 151 0
imp 497 80
all 498
imp 499 80
* 5 375
s 501
+ 502 1
= 503 387
imp 504 80
all 505
imp 506 80
+ 392 501
= 118 508
imp 509 80
all 510
imp 511 80
imp 512 80
imp 507 513
imp 514 80
imp 252 515
imp 500 516
all 517
all 518
= 405 361
imp 520 80
all 521
imp 522 80
+ 366 103
= 17 524
imp 525 80
all 526
imp 527 80
imp 528 80
imp 523 529
imp 530 80
imp 531 80
imp 519 532
imp 533 80
imp 534 80
imp 374 535
imp 536 80
imp 537 80
all 538
imp 539 80
imp 540 80
all 541
imp 542 80
= 1 51
imp 543 544
all 545
all 546
v n9
* 5 548
s 549
+ 550 1
= 551 387
imp 552 80
all 553
imp 554 80
+ 392 549
= 118 556
imp 557 80
all 558
imp 559 80
imp 560 80
imp 555 561
imp 562 80
imp 252 563
imp 437 564
all 565
all 566
= 272 459
imp 568 80
all 569
imp 570 80
+ 464 118
= 17 572
imp 573 80
all 574
imp 575 80
imp 576 80
imp 571 577
imp 578 80
imp 579 80
imp 567 580
imp 581 80
imp 582 80
imp 374 583
imp 584 80
imp 585 80
all 586
imp 587 80
imp 588 80
all 589
imp 590 80
imp 484 99
imp 591 592
all 593
all 594
all 595
imp 99 596
all 597
all 598
= 272 103
imp 600 80
all 601
imp 602 80
= 198 17
imp 604 80
all 605
imp 606 80
s 137
+ 608 1
= 609 139
imp 610 80
all 611
imp 612 80
imp 99 613
imp 607 614
imp 603 615
all 616
all 617
all 618
all 619
= 198 66
imp 621 80
all 622
imp 623 80
imp 202 624
imp 607 625
all 626
all 627
= 151 375
imp 629 80
all 630
imp 631 80
imp 632 401
all 633
all 634
s 279
= 405 636
imp 637 80
all 638
imp 639 80
* 1 636
+ 641 103
= 17 642
imp 643 80
all 644
imp 645 80
imp 646 80
imp 640 647
imp 648 80
imp 649 80
imp 635 650
imp 651 80
imp 652 80
imp 374 653
imp 654 80
imp 655 80
all 656
imp 657 80
imp 658 80
all 659
imp 660 80
imp 661 202
all 662
all 663
imp 202 664
all 665
+ 274 1
= 667 118
imp 668 80
all 669
imp 670 80
= 17 0
imp 672 80
imp 484 168
imp 591 674
imp 673 675
imp 671 676
all 677
all 678
all 679
all 680
all 681
= 151 548
imp 683 80
all 684
imp 685 80
imp 686 401
all 687
all 688
s 381
* 690 5
s 691
= 405 692
imp 693 80
all 694
imp 695 80
* 1 692
+ 697 103
= 17 698
imp 699 80
all 700
imp 701 80
imp 702 80
imp 696 703
imp 704 80
imp 705 80
imp 689 706
imp 707 80
imp 708 80
imp 374 709
imp 710 80
imp 711 80
all 712
imp 713 80
imp 714 80
all 715
imp 716 80
imp 686 454
all 718
all 719
= 272 692
imp 721 80
all 722
imp 723 80
+ 697 118
= 17 725
imp 726 80
all 727
imp 728 80
imp 729 80
imp 724 730
imp 731 80
imp 732 80
imp 720 733
imp 734 80
imp 735 80
imp 374 736
imp 737 80
imp 738 80
all 739
imp 740 80
imp 741 80
all 742
imp 743 80
= 118 0
imp 745 80
= 273 0
imp 747 80
v n10
= 151 749
imp 750 80
all 751
imp 752 80
imp 753 564
all 754
all 755
s 438
* 757 5
s 758
= 667 759
imp 760 80
all 761
imp 762 80
* 1 759
+ 764 273
= 17 765
imp 766 80
all 767
imp 768 80
imp 769 80
imp 763 770
imp 771 80
imp 772 80
imp 756 773
imp 774 80
imp 775 80
imp 374 776
imp 777 80
imp 778 80
all 779
imp 780 80
imp 781 80
all 782
imp 783 80
imp 753 454
all 785
all 786
= 405 759
imp 788 80
all 789
imp 790 80
+ 764 103
= 17 792
imp 793 80
all 794
imp 795 80
imp 796 80
imp 791 797
imp 798 80
imp 799 80
imp 787 800
imp 801 80
imp 802 80
imp 374 803
imp 804 80
imp 805 80
all 806
imp 807 80
imp 808 80
all 809
imp 810 80
= 405 5
imp 812 80
all 813
imp 814 80
imp 811 815
imp 784 816
imp 748 817
imp 671 818
+ 376 1
= 820 273
imp 821 80
all 822
imp 823 80
= 375 0
imp 825 80
v n11
= 151 827
imp 828 80
all 829
imp 830 80
* 5 749
s 832
+ 833 1
= 834 387
imp 835 80
all 836
imp 837 80
+ 392 832
= 118 839
imp 840 80
all 841
imp 842 80
imp 843 80
imp 838 844
imp 845 80
imp 252 846
imp 831 847
all 848
all 849
s 548
* 851 5
s 852
= 272 853
imp 854 80
all 855
imp 856 80
* 1 853
+ 858 118
= 17 859
imp 860 80
all 861
imp 862 80
imp 863 80
imp 857 864
imp 865 80
imp 866 80
imp 850 867
imp 868 80
imp 869 80
imp 374 870
imp 871 80
imp 872 80
all 873
imp 874 80
imp 875 80
all 876
imp 877 80
imp 831 564
all 879
all 880
= 405 853
imp 882 80
all 883
imp 884 80
+ 858 103
= 17 886
imp 887 80
all 888
imp 889 80
imp 890 80
imp 885 891
imp 892 80
imp 893 80
imp 881 894
imp 895 80
imp 896 80
imp 374 897
imp 898 80
imp 899 80
all 900
imp 901 80
imp 902 80
all 903
imp 904 80
imp 905 168
imp 878 906
imp 826 907
imp 824 908
all 909
+ 690 1
= 911 375
imp 912 80
all 913
imp 914 80
* 5 827
s 916
+ 917 1
= 918 387
imp 919 80
all 920
imp 921 80
+ 392 916
= 118 923
imp 924 80
all 925
imp 926 80
imp 927 80
imp 922 928
imp 929 80
imp 252 930
imp 437 931
all 932
all 933
imp 934 580
imp 935 80
imp 936 80
imp 374 937
imp 938 80
imp 939 80
all 940
imp 941 80
imp 942 80
all 943
imp 944 80
imp 437 847
all 946
all 947
imp 948 473
imp 949 80
imp 950 80
imp 374 951
imp 952 80
imp 953 80
all 954
imp 955 80
imp 956 80
all 957
imp 958 80
imp 959 168
imp 945 960
imp 673 961
imp 915 962
all 963
all 964
+ 757 1
= 966 118
imp 967 80
all 968
imp 969 80
v n12
* 5 971
s 972
+ 973 1
= 974 387
imp 975 80
all 976
imp 977 80
+ 392 972
= 118 979
imp 980 80
all 981
imp 982 80
imp 983 80
imp 978 984
imp 985 80
imp 252 986
imp 437 987
all 988
all 989
imp 990 580
imp 991 80
imp 992 80
imp 374 993
imp 994 80
imp 995 80
all 996
imp 997 80
imp 998 80
all 999
imp 1000 80
imp 1001 674
imp 673 1002
imp 970 1003
all 1004
all 1005
all 1006
hyp
spec 681 103 1008
spec 1007 17 1009
spec 965 118 1010
spec 910 5 1011
spec 819 1 1012
mp 603 1013 1008
mp 746 1014 1008
mp 744 1015 1008
mp 717 1016 1008
intro 1017
intro 1018
gen 1019
gen 1020
intro 1021
intro 1022
gen 1023
gen 1024
gen 1025
intro 1026
= 103 175
imp 1028 80
all 1029
= 198 103
imp 1031 80
all 1032
imp 1033 80
spec 203 17 1008
= 0 17
imp 1036 80
= 2 103
imp 1038 80
all 1039
imp 1040 80
= 0 1
imp 1042 80
imp 1043 202
imp 88 1044
spec 192 0 1008
spec 1045 17 1046
spec 88 17 1008
mp 1041 1047 1048
refl 0
law 1050
subst 173 0 17 1008 1051
mp 672 1008 1052
intro 1053
mp 1037 1049 1054
mp 1034 1035 1055
= 405 17
imp 1057 80
all 1058
imp 1059 80
imp 632 931
all 1061
all 1062
imp 1063 650
imp 1064 80
imp 1065 80
imp 374 1066
imp 1067 80
imp 1068 80
all 1069
imp 1070 80
imp 1071 80
all 1072
imp 1073 80
* 1 375
= 103 1075
imp 1076 80
imp 1074 1077
imp 1078 80
imp 1079 80
all 1080
= 151 274
imp 1082 80
all 1083
imp 1084 80
imp 1085 847
all 1086
all 1087
s 210
* 1089 5
s 1090
= 667 1091
imp 1092 80
all 1093
imp 1094 80
* 1 1091
+ 1096 273
= 17 1097
imp 1098 80
all 1099
imp 1100 80
imp 1101 80
imp 1095 1102
imp 1103 80
imp 1104 80
imp 1088 1105
imp 1106 80
imp 1107 80
imp 374 1108
imp 1109 80
imp 1110 80
all 1111
imp 1112 80
imp 1113 80
all 1114
imp 1115 80
imp 380 931
all 1117
all 1118
imp 1119 422
imp 1120 80
imp 1121 80
imp 374 1122
imp 1123 80
imp 1124 80
all 1125
imp 1126 80
imp 1127 80
all 1128
imp 1129 80
imp 990 473
imp 1131 80
imp 1132 80
imp 374 1133
imp 1134 80
imp 1135 80
all 1136
imp 1137 80
imp 1138 80
all 1139
imp 1140 80
* 1 381
= 5 1142
imp 1143 80
imp 1141 1144
imp 1145 80
imp 1146 80
all 1147
imp 1148 80
imp 1130 1149
imp 380 987
all 1151
all 1152
imp 1153 422
imp 1154 80
imp 1155 80
imp 374 1156
imp 1157 80
imp 1158 80
all 1159
imp 1160 80
imp 1161 80
all 1162
imp 1163 80
v n13
* 5 1165
s 1166
+ 1167 1
= 1168 387
imp 1169 80
all 1170
imp 1171 80
+ 392 1166
= 118 1173
imp 1174 80
all 1175
imp 1176 80
imp 1177 80
imp 1172 1178
imp 1179 80
imp 252 1180
imp 437 1181
all 1182
all 1183
imp 1184 473
imp 1185 80
imp 1186 80
imp 374 1187
imp 1188 80
imp 1189 80
all 1190
imp 1191 80
imp 1192 80
all 1193
imp 1194 80
* 1 438
= 5 1196
imp 1197 80
imp 1195 1198
imp 1199 80
imp 1200 80
all 1201
imp 1202 80
imp 1164 1203
all 1204
spec 495 273 1008
spec 1205 1 1206
spec 1150 17 1207
= 151 273
imp 1209 80
all 1210
imp 1211 80
imp 1212 931
all 1213
all 1214
* 210 5
s 1216
= 820 1217
imp 1218 80
all 1219
imp 1220 80
* 1 1217
+ 1222 375
= 17 1223
imp 1224 80
all 1225
imp 1226 80
imp 1227 80
imp 1221 1228
imp 1229 80
imp 1230 80
imp 1215 1231
imp 1232 80
imp 1233 80
imp 374 1234
imp 1235 80
imp 1236 80
all 1237
imp 1238 80
imp 1239 80
all 1240
imp 1241 80
subst 1242 103 175 1008 1008
mp 1116 1208 1243
imp 934 473
imp 1245 80
imp 1246 80
imp 374 1247
imp 1248 80
imp 1249 80
all 1250
imp 1251 80
imp 1252 80
all 1253
imp 1254 80
imp 1255 1077
imp 1256 80
imp 1257 80
all 1258
imp 380 847
all 1260
all 1261
= 667 408
imp 1263 80
all 1264
imp 1265 80
+ 413 273
= 17 1267
imp 1268 80
all 1269
imp 1270 80
imp 1271 80
imp 1266 1272
imp 1273 80
imp 1274 80
imp 1262 1275
imp 1276 80
imp 1277 80
imp 374 1278
imp 1279 80
imp 1280 80
all 1281
imp 1282 80
imp 1283 80
all 1284
imp 1285 80
= 151 690
imp 1287 80
all 1288
imp 1289 80
imp 1290 931
all 1291
all 1292
s 274
* 1294 5
s 1295
= 405 1296
imp 1297 80
all 1298
imp 1299 80
* 1 1296
+ 1301 103
= 17 1302
imp 1303 80
all 1304
imp 1305 80
imp 1306 80
imp 1300 1307
imp 1308 80
imp 1309 80
imp 1293 1310
imp 1311 80
imp 1312 80
imp 374 1313
imp 1314 80
imp 1315 80
all 1316
imp 1317 80
imp 1318 80
all 1319
imp 1320 80
= 151 438
imp 1322 80
all 1323
imp 1324 80
imp 1325 987
all 1326
all 1327
* 376 5
s 1329
= 405 1330
imp 1331 80
all 1332
imp 1333 80
* 1 1330
+ 1335 103
= 17 1336
imp 1337 80
all 1338
imp 1339 80
imp 1340 80
imp 1334 1341
imp 1342 80
imp 1343 80
imp 1328 1344
imp 1345 80
imp 1346 80
imp 374 1347
imp 1348 80
imp 1349 80
all 1350
imp 1351 80
imp 1352 80
all 1353
imp 1354 80
imp 1355 1144
imp 1356 80
imp 1357 80
all 1358
imp 1359 80
imp 1321 1360
spec 1205 5 1206
spec 1361 17 1362
subst 1242 118 6 1008 1008
mp 1286 1363 1364
= 7 273
imp 1366 80
all 1367
imp 1368 80
= 1 273
refl 118
law 1371
subst 1370 118 382 1008 1372
* 103 548
s 1374
+ 1375 1
= 1376 5
imp 1377 80
all 1378
imp 1379 80
= 1 118
refl 103
law 1382
subst 1381 103 1075 1008 1383
= 441 382
imp 1385 80
all 1386
imp 1387 80
* 17 438
s 1389
+ 1390 1
= 1391 440
imp 1392 80
all 1393
imp 1394 80
* 17 548
s 1396
= 1376 1397
imp 1398 80
all 1399
imp 1400 80
+ 1397 1
= 1402 5
imp 1403 80
all 1404
imp 1405 80
imp 1406 1380
imp 1401 1407
* 118 749
s 1409
+ 1410 1
= 1411 17
imp 1412 80
all 1413
imp 1414 80
= 1411 5
imp 1416 80
all 1417
imp 1418 80
imp 99 1419
imp 1415 1420
all 1421
s 1142
spec 116 383 1008
spec 1422 1423 1424
spec 1408 1075 1425
+ 1389 1
= 1427 439
imp 1428 80
all 1429
imp 1430 80
+ 1374 1
= 1432 5
imp 1433 80
all 1434
imp 1435 80
= 1376 6
imp 1437 80
all 1438
imp 1439 80
imp 1436 1440
spec 157 382 1008
spec 1441 1142 1442
+ 438 1
= 1444 438
imp 1445 80
all 1446
imp 1447 80
+ 548 1
= 1449 5
imp 1450 80
all 1451
imp 1452 80
= 1432 66
imp 1454 80
all 1455
imp 1456 80
imp 1453 1457
imp 108 1458
+ 273 1
= 1460 103
imp 1461 80
all 1462
imp 1463 80
* 273 17
+ 1465 1
= 1466 139
imp 1467 80
all 1468
imp 1469 80
imp 99 1470
imp 1464 1471
all 1472
all 1473
spec 148 5 1008
spec 1474 1 1475
spec 146 381 1476
spec 1459 381 1477
imp 1325 1181
all 1479
all 1480
= 667 1330
imp 1482 80
all 1483
imp 1484 80
+ 1335 273
= 17 1486
imp 1487 80
all 1488
imp 1489 80
imp 1490 80
imp 1485 1491
imp 1492 80
imp 1493 80
imp 1481 1494
imp 1495 80
imp 1496 80
imp 374 1497
imp 1498 80
imp 1499 80
all 1500
imp 1501 80
imp 1502 80
all 1503
imp 1504 80
imp 1355 112
imp 1505 1506
v n14
* 5 1508
s 1509
+ 1510 1
= 1511 387
imp 1512 80
all 1513
imp 1514 80
+ 392 1509
= 118 1516
imp 1517 80
all 1518
imp 1519 80
imp 1520 80
imp 1515 1521
imp 1522 80
imp 252 1523
imp 686 1524
all 1525
all 1526
imp 1527 733
imp 1528 80
imp 1529 80
imp 374 1530
imp 1531 80
imp 1532 80
all 1533
imp 1534 80
imp 1535 80
all 1536
imp 1537 80
imp 686 1181
all 1539
all 1540
imp 1541 706
imp 1542 80
imp 1543 80
imp 374 1544
imp 1545 80
imp 1546 80
all 1547
imp 1548 80
imp 1549 80
all 1550
imp 1551 80
imp 1552 99
imp 1538 1553
all 1554
v n15
* 5 1556
s 1557
+ 1558 1
= 1559 387
imp 1560 80
all 1561
imp 1562 80
+ 392 1557
= 118 1564
imp 1565 80
all 1566
imp 1567 80
imp 1568 80
imp 1563 1569
imp 1570 80
imp 252 1571
imp 437 1572
all 1573
all 1574
imp 1575 580
imp 1576 80
imp 1577 80
imp 374 1578
imp 1579 80
imp 1580 80
all 1581
imp 1582 80
imp 1583 80
all 1584
imp 1585 80
imp 437 1524
all 1587
all 1588
imp 1589 473
imp 1590 80
imp 1591 80
imp 374 1592
imp 1593 80
imp 1594 80
all 1595
imp 1596 80
imp 1597 80
all 1598
imp 1599 80
imp 1600 99
imp 1586 1601
all 1602
all 1603
= 1444 381
imp 1605 80
all 1606
imp 1607 80
v n16
* 5 1609
s 1610
+ 1611 1
= 1612 387
imp 1613 80
all 1614
imp 1615 80
+ 392 1610
= 118 1617
imp 1618 80
all 1619
imp 1620 80
imp 1621 80
imp 1616 1622
imp 1623 80
imp 252 1624
imp 437 1625
all 1626
all 1627
imp 1628 580
imp 1629 80
imp 1630 80
imp 374 1631
imp 1632 80
imp 1633 80
all 1634
imp 1635 80
imp 1636 80
all 1637
imp 1638 80
imp 1639 592
all 1640
all 1641
all 1642
imp 1453 1643
spec 598 381 1008
spec 1644 375 1645
= 966 381
imp 1647 80
all 1648
imp 1649 80
= 1444 757
imp 1651 80
all 1652
imp 1653 80
= 1449 851
imp 1655 80
all 1656
imp 1657 80
+ 851 1
= 1659 5
imp 1660 80
all 1661
imp 1662 80
imp 1663 1453
imp 1658 1664
+ 749 1
= 1666 17
imp 1667 80
all 1668
imp 1669 80
= 1666 5
imp 1671 80
all 1672
imp 1673 80
imp 99 1674
imp 1670 1675
all 1676
spec 116 381 1008
spec 1677 690 1678
spec 1665 375 1679
spec 93 381 1008
mp 1654 1680 1681
mp 1650 1682 1008
mp 1608 1646 1683
spec 1604 17 1684
spec 1555 5 1685
spec 1507 1 1686
mp 1001 1687 1008
mp 1255 1688 1008
mp 99 1478 1689
spec 83 381 1008
mp 1448 1690 1691
mp 1431 1443 1692
mp 1395 1426 1693
= 7 1389
imp 1695 80
all 1696
imp 1697 80
* 381 1
= 1 439
* 438 5
= 1 1701
* 438 1
= 1703 1196
spec 63 381 1008
spec 1704 1 1705
refl 1699
law 1707
subst 1702 1699 1142 1706 1708
refl 1142
law 1710
subst 1700 1142 1699 1709 1711
* 548 17
s 1713
+ 1714 1
= 1715 5
imp 1716 80
all 1717
imp 1718 80
* 375 1
= 1 382
* 381 5
= 1 1722
= 1699 1142
spec 63 375 1008
spec 1724 1 1725
refl 1720
law 1727
subst 1723 1720 1075 1726 1728
refl 1075
law 1730
subst 1721 1075 1720 1729 1731
= 1659 438
imp 1733 80
all 1734
imp 1735 80
= 1715 1701
imp 1737 80
all 1738
imp 1739 80
imp 99 1740
imp 607 1741
imp 1736 1742
s 749
+ 1744 1
= 1745 548
imp 1746 80
all 1747
imp 1748 80
* 749 17
s 1750
+ 1751 1
* 548 5
= 1752 1753
imp 1754 80
all 1755
imp 1756 80
imp 99 1757
imp 607 1758
imp 1749 1759
all 1760
s 827
+ 1762 1
= 1763 103
imp 1764 80
all 1765
imp 1766 80
* 827 17
s 1768
+ 1769 1
= 1770 139
imp 1771 80
all 1772
imp 1773 80
imp 99 1774
imp 607 1775
imp 1767 1776
all 1777
all 1778
spec 619 381 1008
spec 1779 375 1780
spec 1761 1 1781
spec 1743 1 1782
mp 1650 1783 1008
imp 1355 202
imp 632 1181
all 1786
all 1787
imp 1788 650
imp 1789 80
imp 1790 80
imp 374 1791
imp 1792 80
imp 1793 80
all 1794
imp 1795 80
imp 1796 80
all 1797
imp 1798 80
imp 1799 202
all 1800
= 198 381
imp 1802 80
all 1803
imp 1804 80
spec 665 375 1008
= 198 757
imp 1807 80
all 1808
imp 1809 80
= 198 851
imp 1811 80
all 1812
imp 1813 80
imp 1663 202
imp 1814 1815
imp 99 202
imp 607 1817
all 1818
spec 116 51 1008
spec 1819 690 1820
spec 1816 375 1821
= 2 438
imp 1823 80
all 1824
imp 1825 80
imp 88 208
spec 157 0 1008
spec 1827 381 1828
spec 88 381 1008
mp 1826 1829 1830
mp 1810 1822 1831
mp 1650 1832 1008
mp 1805 1806 1833
spec 1801 17 1834
spec 1785 1 1835
mp 1255 1836 1008
mp 202 1784 1837
spec 83 1 1008
mp 83 1838 1839
subst 1719 1720 1075 1732 1840
subst 1698 1699 1142 1712 1841
mp 1388 1694 1842
subst 1380 1075 103 1384 1843
subst 1369 382 118 1373 1844
intro 1845
mp 1076 1008 1008
intro 1847
intro 1848
mp 1256 1008 1849
intro 1850
dne 1851
mp 1076 1846 1852
intro 1853
mp 1255 1008 1008
intro 1855
intro 1856
mp 1256 1008 1857
intro 1858
dne 1859
mp 1255 1854 1860
intro 1861
mp 1257 1862 1008
mp 671 1008 1863
intro 1864
gen 1865
mp 1259 1365 1866
intro 1867
dne 1868
intro 1869
mp 1078 1008 1849
intro 1871
dne 1872
mp 1076 1870 1873
intro 1874
mp 1074 1008 1008
intro 1876
intro 1877
mp 1078 1008 1878
intro 1879
dne 1880
mp 1074 1875 1881
intro 1882
mp 1079 1883 1008
mp 603 1008 1884
intro 1885
gen 1886
mp 1081 1244 1887
intro 1888
dne 1889
mp 1060 1008 1890
intro 1891
gen 1892
mp 1030 1056 1893
intro 1894
dne 1895
intro 1896
intro 1897
intro 1898
intro 1899
gen 1900
gen 1901
gen 1902
gen 1903
gen 1904
mp 682 1027 1905
intro 1906
imp 433 202
all 1908
imp 663 1909
all 1910
imp 543 202
all 1912
ind 663
= 1 5
imp 500 401
all 1916
all 1917
imp 1918 532
imp 1919 80
imp 1920 80
imp 374 1921
imp 1922 80
imp 1923 80
all 1924
imp 1925 80
imp 1926 80
all 1927
imp 1928 80
imp 1929 544
spec 546 5 1008
spec 1930 1 1931
mp 543 1932 1008
refl 1
law 1934
subst 1915 1 51 1933 1935
spec 83 51 1008
subst 202 51 1 1936 1937
intro 1938
gen 1939
mp 1913 1914 1940
imp 1290 454
all 1942
all 1943
imp 1944 1310
imp 1945 80
imp 1946 80
imp 374 1947
imp 1948 80
imp 1949 80
all 1950
imp 1951 80
imp 1952 80
all 1953
imp 1954 80
imp 1325 564
all 1956
all 1957
imp 1958 1344
imp 1959 80
imp 1960 80
imp 374 1961
imp 1962 80
imp 1963 80
all 1964
imp 1965 80
imp 1966 80
all 1967
imp 1968 80
* 1 118
= 5 1970
imp 1971 80
imp 1969 1972
imp 1973 80
imp 1974 80
all 1975
imp 1976 80
imp 1955 1977
imp 380 564
all 1979
all 1980
imp 1981 422
imp 1982 80
imp 1983 80
imp 374 1984
imp 1985 80
imp 1986 80
all 1987
imp 1988 80
imp 1989 80
all 1990
imp 1991 80
* 1 273
= 5 1993
imp 1994 80
imp 959 1995
imp 1996 80
imp 1997 80
all 1998
imp 1999 80
imp 1992 2000
all 2001
spec 495 17 1008
spec 2002 5 2003
spec 1978 1 2004
mp 433 2005 1008
= 1 17
mp 486 1008 1008
intro 2008
intro 2009
mp 488 1008 2010
intro 2011
dne 2012
refl 5
law 2014
subst 2007 5 485 2013 2015
= 198 118
imp 2017 80
all 2018
imp 2019 80
spec 627 1 1008
spec 626 103 2021
imp 1969 202
spec 2023 1 1008
mp 484 1008 1008
intro 2025
intro 2026
mp 488 1008 2027
intro 2028
dne 2029
mp 484 2024 2030
mp 202 2022 2031
mp 2020 2032 1008
subst 202 485 5 2016 2033
mp 607 1008 2034
intro 2035
gen 2036
mp 491 2006 2037
intro 2038
dne 2039
intro 2040
gen 2041
intro 2042
gen 2043
mp 1911 1941 2044
intro 2045
gen 2046
mp 666 1907 2047
intro 2048
* 51 51
+ 2050 1
= 2051 66
imp 2052 80
all 2053
imp 2054 80
= 198 2050
imp 2056 80
all 2057
imp 2058 80
= 2051 5
imp 2060 80
all 2061
imp 2062 80
imp 2063 202
imp 2059 2064
spec 1819 2050 1820
spec 2065 56 2066
= 51 2050
= 51 1
imp 2069 202
spec 101 51 1008
spec 2070 2050 2071
= 1 2050
spec 53 51 1008
refl 2050
law 2075
subst 2073 2050 51 2074 2076
mp 2068 2072 2077
mp 2059 2067 2078
= 2051 139
imp 2080 80
all 2081
imp 2082 80
imp 202 2083
imp 1034 2084
* 51 17
+ 2086 1
* 118 5
= 2087 2088
imp 2089 80
all 2090
imp 2091 80
imp 99 2092
imp 2020 2093
all 2094
= 2087 139
imp 2096 80
all 2097
imp 2098 80
imp 99 2099
imp 1034 2100
all 2101
all 2102
spec 148 51 1008
spec 2103 5 2104
spec 2095 51 2105
spec 2085 1 2106
mp 607 2107 1008
mp 202 2108 1008
mp 2055 2079 2109
intro 2110
intro 2111
gen 2112
gen 2113
mp 628 2049 2114
intro 2115
* 271 17
+ 2117 1
= 2118 139
imp 2119 80
all 2120
imp 2121 80
= 609 2117
imp 2123 80
all 2124
imp 2125 80
* 273 103
s 2127
+ 2128 1
* 274 103
= 2129 2130
imp 2131 80
all 2132
imp 2133 80
+ 2130 1
= 2135 5
imp 2136 80
all 2137
imp 2138 80
= 2129 5
imp 2140 80
all 2141
imp 2142 80
imp 2139 2143
imp 2134 2144
* 375 118
s 2146
+ 2147 1
= 2148 17
imp 2149 80
all 2150
imp 2151 80
= 2148 5
imp 2153 80
all 2154
imp 2155 80
imp 99 2156
imp 2152 2157
all 2158
s 139
spec 116 2160 1008
spec 2159 1216 2161
spec 2145 67 2162
+ 137 51
+ 2164 1
= 2165 2117
imp 2166 80
all 2167
imp 2168 80
= 609 2164
imp 2170 80
all 2171
imp 2172 80
+ 2127 51
= 2129 2174
imp 2175 80
all 2176
imp 2177 80
+ 2174 1
= 2179 5
imp 2180 80
all 2181
imp 2182 80
imp 2183 2143
imp 2178 2184
+ 139 51
spec 2159 2186 2161
spec 2185 1216 2187
= 2160 2186
= 608 1
imp 2190 2143
spec 101 2160 1008
spec 2191 2186 2192
* 5 103
+ 51 2194
= 1 2164
= 2164 1
+ 2194 51
* 17 118
+ 2199 1
+ 1 2199
= 2200 2201
spec 15 2194 1008
spec 2202 51 2203
+ 1 51
= 2164 2205
* 118 1
= 2207 1970
spec 63 103 1008
spec 2208 5 2209
refl 2186
law 2211
subst 2206 139 2194 2210 2212
subst 2197 2198 2195 2204 2213
subst 2196 2186 2195 2214 2212
s 2194
+ 2199 51
= 1 2217
= 2217 1
+ 2194 0
s 2220
+ 2199 0
s 2222
= 2223 175
add0 2194
law 2225
refl 2221
law 2227
subst 2224 2220 2194 2226 2228
addS 2194 0
law 2230
subst 2219 2221 2216 2229 2231
refl 2198
law 2233
subst 2218 2198 2216 2232 2234
= 608 175
refl 2160
law 2237
subst 2236 139 2194 2210 2238
subst 2190 2216 2198 2235 2239
subst 2190 2198 2195 2204 2240
subst 2190 2195 2186 2215 2241
mp 2189 2193 2242
mp 2173 2188 2243
+ 137 17
+ 2245 1
= 2246 2117
imp 2247 80
all 2248
imp 2249 80
= 2165 2245
imp 2251 80
all 2252
imp 2253 80
+ 2127 103
= 2179 2255
imp 2256 80
all 2257
imp 2258 80
+ 2255 1
= 2260 5
imp 2261 80
all 2262
imp 2263 80
imp 2264 2183
imp 2259 2265
+ 2146 51
+ 2267 1
= 2268 17
imp 2269 80
all 2270
imp 2271 80
= 2268 5
imp 2273 80
all 2274
imp 2275 80
imp 99 2276
imp 2272 2277
all 2278
+ 139 5
spec 116 2186 1008
spec 2279 2280 2281
spec 2266 1216 2282
= 138 137
imp 2284 80
all 2285
imp 2286 80
+ 2127 1
= 2288 2127
imp 2289 80
all 2290
imp 2291 80
+ 2127 5
= 2179 2293
imp 2294 80
all 2295
imp 2296 80
imp 202 2297
imp 2292 2298
+ 2146 1
= 2300 2146
imp 2301 80
all 2302
imp 2303 80
+ 2146 17
+ 2305 1
+ 2146 5
= 2306 2307
imp 2308 80
all 2309
imp 2310 80
imp 99 2311
imp 2304 2312
all 2313
* 381 273
+ 2315 1
= 2316 103
imp 2317 80
all 2318
imp 2319 80
+ 2315 17
+ 2321 1
= 2322 126
imp 2323 80
all 2324
imp 2325 80
imp 99 2326
imp 2320 2327
all 2328
all 2329
spec 135 139 1008
spec 2330 139 2331
spec 2314 51 2332
spec 2299 5 2333
spec 83 139 1008
mp 2287 2334 2335
mp 607 2336 1008
mp 2254 2283 2337
= 2280 1216
= 2245 1
imp 2340 2264
spec 101 2280 1008
spec 2341 1216 2342
+ 5 2194
= 1 2117
= 2117 1
+ 51 103
* 2347 5
+ 51 118
* 2349 17
= 2350 1
+ 360 139
+ 2086 137
= 2353 1
+ 5 139
+ 17 137
= 2356 25
refl 2355
law 2358
subst 2357 139 2194 2210 2359
+ 1 137
= 2353 2361
spec 53 5 1008
refl 2352
law 2364
subst 2362 360 5 2363 2365
subst 2354 2355 2344 2360 2366
* 2349 1
+ 52 2207
= 2368 2369
+ 51 5
* 2371 1
+ 52 56
= 2372 2373
all 2374
spec 77 51 1008
spec 2375 103 2376
spec 2370 5 2377
subst 2351 2352 2344 2367 2378
* 1 17
= 2117 2380
= 271 1
+ 103 51
+ 1 118
= 119 2384
spec 15 103 1008
spec 2385 51 2386
+ 118 51
= 1 2388
= 2388 1
+ 103 0
s 2391
+ 118 0
s 2393
= 2394 175
add0 103
law 2396
refl 2392
law 2398
subst 2395 2391 103 2397 2399
addS 103 0
law 2401
subst 2390 2392 210 2400 2402
refl 2383
law 2404
subst 2389 2383 210 2403 2405
subst 2382 2383 2347 2387 2406
refl 1216
law 2408
subst 2381 210 2347 2407 2409
subst 2346 2348 2344 2379 2410
subst 2345 1216 2344 2411 2409
+ 2194 5
spec 2202 5 2203
= 2245 42
refl 2280
law 2416
subst 2415 139 2194 2210 2417
subst 2340 2413 2344 2414 2418
subst 2340 2344 1216 2412 2419
mp 2339 2343 2420
mp 2250 2338 2421
mp 2169 2244 2422
mp 2126 2163 2423
= 2135 2088
imp 2425 80
all 2426
imp 2427 80
imp 112 2428
imp 671 2429
* 376 17
+ 2431 1
* 273 5
= 2432 2433
imp 2434 80
all 2435
imp 2436 80
imp 99 2437
imp 824 2438
all 2439
= 911 103
imp 2441 80
all 2442
imp 2443 80
* 690 17
+ 2445 1
= 2446 139
imp 2447 80
all 2448
imp 2449 80
imp 99 2450
imp 2444 2451
all 2452
all 2453
spec 148 210 1008
spec 2454 17 2455
spec 2440 5 2456
spec 2430 1 2457
mp 603 2458 1008
mp 99 2459 1008
mp 2122 2424 2460
intro 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
gen 2467
mp 620 2116 2468
intro 2469
imp 1290 564
all 2471
all 2472
= 272 1296
imp 2474 80
all 2475
imp 2476 80
+ 1301 118
= 17 2478
imp 2479 80
all 2480
imp 2481 80
imp 2482 80
imp 2477 2483
imp 2484 80
imp 2485 80
imp 2473 2486
imp 2487 80
imp 2488 80
imp 374 2489
imp 2490 80
imp 2491 80
all 2492
imp 2493 80
imp 2494 80
all 2495
imp 2496 80
imp 1955 99
imp 2497 2498
all 2499
all 2500
imp 595 2501
all 2502
imp 500 454
all 2504
all 2505
= 272 361
imp 2507 80
all 2508
imp 2509 80
+ 366 118
= 17 2511
imp 2512 80
all 2513
imp 2514 80
imp 2515 80
imp 2510 2516
imp 2517 80
imp 2518 80
imp 2506 2519
imp 2520 80
imp 2521 80
imp 374 2522
imp 2523 80
imp 2524 80
all 2525
imp 2526 80
imp 2527 80
all 2528
imp 2529 80
imp 1929 99
imp 2530 2531
all 2532
all 2533
ind 595
= 17 1
imp 2536 112
spec 101 5 1008
spec 2537 1 2538
imp 500 564
all 2540
all 2541
imp 2542 532
imp 2543 80
imp 2544 80
imp 374 2545
imp 2546 80
imp 2547 80
all 2548
imp 2549 80
imp 2550 80
all 2551
imp 2552 80
imp 2553 544
spec 546 103 1008
spec 2554 5 2555
mp 2530 2556 1008
subst 2007 5 51 2557 2015
imp 2506 532
imp 2559 80
imp 2560 80
imp 374 2561
imp 2562 80
imp 2563 80
all 2564
imp 2565 80
imp 2566 80
all 2567
imp 2568 80
imp 2569 544
spec 546 17 1008
spec 2570 1 2571
mp 1929 2572 1008
subst 1915 1 51 2573 1935
refl 51
law 2575
subst 2069 51 1 2574 2576
subst 1915 51 5 2558 2577
mp 95 2539 2578
intro 2579
intro 2580
gen 2581
gen 2582
mp 2534 2535 2583
imp 1325 847
all 2585
all 2586
imp 2587 1344
imp 2588 80
imp 2589 80
imp 374 2590
imp 2591 80
imp 2592 80
all 2593
imp 2594 80
imp 2595 80
all 2596
imp 2597 80
= 17 1993
imp 2599 80
imp 2598 2600
imp 2601 80
imp 2602 80
all 2603
= 151 757
imp 2605 80
all 2606
imp 2607 80
imp 2608 847
all 2609
all 2610
s 376
* 2612 5
s 2613
= 405 2614
imp 2615 80
all 2616
imp 2617 80
* 1 2614
+ 2619 103
= 17 2620
imp 2621 80
all 2622
imp 2623 80
imp 2624 80
imp 2618 2625
imp 2626 80
imp 2627 80
imp 2611 2628
imp 2629 80
imp 2630 80
imp 374 2631
imp 2632 80
imp 2633 80
all 2634
imp 2635 80
imp 2636 80
all 2637
imp 2638 80
imp 686 931
all 2640
all 2641
imp 2642 706
imp 2643 80
imp 2644 80
imp 374 2645
imp 2646 80
imp 2647 80
all 2648
imp 2649 80
imp 2650 80
all 2651
imp 2652 80
= 5 1075
imp 2654 80
imp 2653 2655
imp 2656 80
imp 2657 80
all 2658
imp 2659 80
imp 2639 2660
all 1150
spec 495 118 1008
spec 2662 17 2663
spec 2661 5 2664
mp 2497 2665 1008
imp 686 847
all 2667
all 2668
imp 2669 706
imp 2670 80
imp 2671 80
imp 374 2672
imp 2673 80
imp 2674 80
all 2675
imp 2676 80
imp 2677 80
all 2678
imp 2679 80
imp 2680 2600
imp 2681 80
imp 2682 80
all 2683
imp 2608 564
all 2685
all 2686
= 272 2614
imp 2688 80
all 2689
imp 2690 80
+ 2619 118
= 17 2692
imp 2693 80
all 2694
imp 2695 80
imp 2696 80
imp 2691 2697
imp 2698 80
imp 2699 80
imp 2687 2700
imp 2701 80
imp 2702 80
imp 374 2703
imp 2704 80
imp 2705 80
all 2706
imp 2707 80
imp 2708 80
all 2709
imp 2710 80
= 151 851
imp 2712 80
all 2713
imp 2714 80
imp 2715 847
all 2716
all 2717
s 690
* 2719 5
s 2720
= 405 2721
imp 2722 80
all 2723
imp 2724 80
* 1 2721
+ 2726 103
= 17 2727
imp 2728 80
all 2729
imp 2730 80
imp 2731 80
imp 2725 2732
imp 2733 80
imp 2734 80
imp 2718 2735
imp 2736 80
imp 2737 80
imp 374 2738
imp 2739 80
imp 2740 80
all 2741
imp 2742 80
imp 2743 80
all 2744
imp 2745 80
imp 753 931
all 2747
all 2748
imp 2749 800
imp 2750 80
imp 2751 80
imp 374 2752
imp 2753 80
imp 2754 80
all 2755
imp 2756 80
imp 2757 80
all 2758
imp 2759 80
imp 2760 2655
imp 2761 80
imp 2762 80
all 2763
imp 2764 80
imp 2746 2765
spec 2662 103 2663
spec 2766 5 2767
mp 2711 2768 1008
* 17 381
+ 2770 1
= 2771 103
imp 2772 80
all 2773
imp 2774 80
= 119 2770
imp 2776 80
all 2777
imp 2778 80
* 103 438
= 1460 2780
imp 2781 80
all 2782
imp 2783 80
+ 2780 1
= 2785 5
imp 2786 80
all 2787
imp 2788 80
= 1460 5
imp 2790 80
all 2791
imp 2792 80
imp 2789 2793
imp 2784 2794
+ 375 1
= 2796 17
imp 2797 80
all 2798
imp 2799 80
= 2796 5
imp 2801 80
all 2802
imp 2803 80
imp 99 2804
imp 2800 2805
all 2806
spec 116 103 1008
spec 2807 501 2808
spec 2795 17 2809
= 103 501
= 118 1
imp 2812 2793
spec 101 103 1008
spec 2813 501 2814
mp 2811 2815 1008
mp 2779 2810 2816
+ 501 1
= 2818 103
imp 2819 80
all 2820
imp 2821 80
= 2771 501
imp 2823 80
all 2824
imp 2825 80
= 2785 2770
imp 2827 80
all 2828
imp 2829 80
= 2771 5
imp 2831 80
all 2832
imp 2833 80
imp 2834 2789
imp 2830 2835
* 118 548
+ 2837 1
= 2838 17
imp 2839 80
all 2840
imp 2841 80
= 2838 5
imp 2843 80
all 2844
imp 2845 80
imp 99 2846
imp 2842 2847
all 2848
spec 116 501 1008
spec 2849 1993 2850
spec 2836 17 2851
+ 381 1
= 2853 375
imp 2854 80
all 2855
imp 2856 80
= 1444 5
imp 2858 80
all 2859
imp 2860 80
= 2785 66
imp 2862 80
all 2863
imp 2864 80
imp 2861 2865
imp 108 2866
spec 146 375 1476
spec 2867 273 2868
imp 2642 733
imp 2870 80
imp 2871 80
imp 374 2872
imp 2873 80
imp 2874 80
all 2875
imp 2876 80
imp 2877 80
all 2878
imp 2879 80
imp 753 987
all 2881
all 2882
imp 2883 773
imp 2884 80
imp 2885 80
imp 374 2886
imp 2887 80
imp 2888 80
all 2889
imp 2890 80
imp 2891 80
all 2892
imp 2893 80
imp 2760 112
imp 2894 2895
imp 831 1181
all 2897
all 2898
imp 2899 867
imp 2900 80
imp 2901 80
imp 374 2902
imp 2903 80
imp 2904 80
all 2905
imp 2906 80
imp 2907 80
all 2908
imp 2909 80
imp 831 987
all 2911
all 2912
imp 2913 894
imp 2914 80
imp 2915 80
imp 374 2916
imp 2917 80
imp 2918 80
all 2919
imp 2920 80
imp 2921 80
all 2922
imp 2923 80
imp 2924 99
imp 2910 2925
all 2926
spec 2927 5 1008
spec 2896 1 2928
mp 2880 2929 1008
mp 2680 2930 1008
mp 99 2869 2931
mp 2857 2932 1008
mp 2826 2852 2933
= 1993 17
= 501 1
imp 2936 2834
spec 101 1993 1008
spec 2937 17 2938
= 1 103
refl 17
law 2941
subst 2940 17 1993 1008 2942
mp 2935 2939 2943
mp 2822 2934 2944
mp 2775 2817 2945
intro 2946
mp 2599 1008 1008
intro 2948
intro 2949
mp 2681 1008 2950
intro 2951
dne 2952
mp 2599 2947 2953
intro 2954
mp 2680 1008 1008
intro 2956
intro 2957
mp 2681 1008 2958
intro 2959
dne 2960
mp 2680 2955 2961
intro 2962
mp 2682 2963 1008
mp 123 1008 2964
intro 2965
gen 2966
mp 2684 2769 2967
intro 2968
dne 2969
intro 2970
mp 2601 1008 2950
intro 2972
dne 2973
mp 2599 2971 2974
intro 2975
mp 2598 1008 1008
intro 2977
intro 2978
mp 2601 1008 2979
intro 2980
dne 2981
mp 2598 2976 2982
intro 2983
mp 2602 2984 1008
mp 108 1008 2985
intro 2986
gen 2987
mp 2604 2666 2988
intro 2989
dne 2990
intro 2991
intro 2992
gen 2993
gen 2994
intro 2995
gen 2996
mp 2503 2584 2997
intro 2998
gen 2999
gen 3000
mp 599 2470 3001
intro 3002
= 5 51
= 17 51
s 2086
= 272 3006
imp 3007 80
all 3008
imp 3009 80
* 1 3006
+ 3011 118
= 103 3012
imp 3013 80
all 3014
imp 3015 80
imp 3016 80
imp 3010 3017
imp 3018 80
= 7 3006
imp 3020 80
all 3021
imp 3022 80
+ 3011 5
= 103 3024
imp 3025 80
all 3026
imp 3027 80
imp 3028 80
imp 3023 3029
imp 3030 80
= 103 1
imp 3031 3032
imp 3019 3033
* 51 103
s 3035
= 151 3036
imp 3037 80
all 3038
imp 3039 80
* 1 3036
+ 3041 17
= 118 3042
imp 3043 80
all 3044
imp 3045 80
imp 3046 80
imp 3040 3047
imp 3048 80
= 7 3036
imp 3050 80
all 3051
imp 3052 80
+ 3041 5
= 118 3054
imp 3055 80
all 3056
imp 3057 80
imp 3058 80
imp 3053 3059
imp 3060 80
imp 3061 95
imp 3049 3062
all 3063
= 375 331
imp 3065 80
all 3066
imp 3067 80
imp 3068 80
imp 329 3069
imp 3070 80
= 375 343
imp 3072 80
all 3073
imp 3074 80
imp 3075 80
imp 342 3076
imp 3077 80
imp 3078 95
imp 3071 3079
all 3080
all 3081
all 3082
spec 356 5 1008
spec 3083 1 3084
spec 354 0 3085
spec 3064 17 3086
spec 3034 51 3087
mp 531 3088 1008
mp 374 3089 1008
intro 3090
mp 531 1008 1008
intro 3092
intro 3093
mp 533 1008 3094
intro 3095
dne 3096
mp 531 3091 3097
intro 3098
mp 519 1008 1008
intro 3100
intro 3101
mp 533 1008 3102
intro 3103
dne 3104
mp 519 3099 3105
intro 3106
mp 534 1008 1008
intro 3108
intro 3109
mp 536 1008 3110
intro 3111
dne 3112
mp 534 3107 3113
intro 3114
mp 374 1008 1008
intro 3116
intro 3117
mp 536 1008 3118
intro 3119
dne 3120
mp 374 3115 3121
intro 3122
mp 537 3123 1008
mp 3005 1008 3124
intro 3125
gen 3126
mp 539 1008 3127
intro 3128
dne 3129
mp 3004 1008 3130
intro 3131
gen 3132
mp 542 1008 3133
intro 3134
dne 3135
intro 3136
gen 3137
gen 3138
mp 547 3003 3139
intro 3140
= 17 1970
imp 3142 80
imp 1969 3143
imp 3144 80
imp 3145 80
all 3146
imp 3147 80
= 103 1993
imp 3149 80
imp 2680 3150
imp 3151 80
imp 3152 80
all 3153
imp 3154 80
* 274 17
s 3156
= 7 3157
imp 3158 80
all 3159
imp 3160 80
* 1 3157
+ 3162 5
= 103 3163
imp 3164 80
all 3165
imp 3166 80
imp 3167 80
imp 3161 3168
imp 3169 80
imp 3170 80
all 3171
= 273 245
imp 3173 80
all 3174
imp 3175 80
imp 3176 80
imp 234 3177
imp 3178 80
imp 3179 80
all 3180
imp 3181 80
all 3182
spec 262 5 1008
spec 3183 1 3184
spec 260 103 3185
= 118 1075
imp 3187 80
imp 2760 3188
imp 3189 80
imp 3190 80
all 3191
imp 3192 80
spec 3191 1 1008
= 118 367
imp 3195 80
all 3196
imp 3197 80
imp 3198 80
imp 365 3199
imp 3200 80
= 375 245
imp 3202 80
all 3203
imp 3204 80
imp 3205 80
imp 234 3206
imp 3207 80
= 375 556
imp 3209 80
all 3210
imp 3211 80
imp 3212 80
imp 555 3213
imp 3214 80
imp 3208 3215
imp 1325 3216
all 3217
all 3218
= 151 1330
imp 3220 80
all 3221
imp 3222 80
+ 1335 17
= 118 3224
imp 3225 80
all 3226
imp 3227 80
imp 3228 80
imp 3223 3229
imp 3230 80
imp 3231 80
imp 3219 3232
imp 3233 80
imp 3234 80
imp 3201 3235
imp 3236 80
imp 3237 80
all 3238
imp 3239 80
spec 2678 17 1008
= 359 3006
imp 3242 80
all 3243
imp 3244 80
+ 3011 51
= 103 3246
imp 3247 80
all 3248
imp 3249 80
imp 3250 80
imp 3245 3251
imp 3252 80
* 150 118
s 3254
= 7 3255
imp 3256 80
all 3257
imp 3258 80
* 1 3255
+ 3260 5
= 273 3261
imp 3262 80
all 3263
imp 3264 80
imp 3265 80
imp 3259 3266
imp 3267 80
* 385 118
s 3269
= 441 3270
imp 3271 80
all 3272
imp 3273 80
* 1 3270
+ 3275 439
= 273 3276
imp 3277 80
all 3278
imp 3279 80
imp 3280 80
imp 3274 3281
imp 3282 80
imp 3268 3283
imp 437 3284
all 3285
all 3286
imp 3287 3171
imp 3288 80
imp 3289 80
imp 3253 3290
imp 3291 80
spec 3238 5 1008
mp 3253 1008 1008
= 405 757
imp 3295 80
all 3296
imp 3297 80
* 210 273
s 3299
= 7 3300
imp 3301 80
all 3302
imp 3303 80
* 1 3300
+ 3305 5
= 375 3306
imp 3307 80
all 3308
imp 3309 80
imp 3310 80
imp 3304 3311
imp 3312 80
* 1089 273
s 3314
= 551 3315
imp 3316 80
all 3317
imp 3318 80
* 1 3315
+ 3320 549
= 375 3321
imp 3322 80
all 3323
imp 3324 80
imp 3325 80
imp 3319 3326
imp 3327 80
imp 3313 3328
imp 3298 3329
* 150 375
s 3331
= 7 3332
imp 3333 80
all 3334
imp 3335 80
* 1 3332
+ 3337 5
= 381 3338
imp 3339 80
all 3340
imp 3341 80
imp 3342 80
imp 3336 3343
imp 3344 80
* 385 375
s 3346
= 834 3347
imp 3348 80
all 3349
imp 3350 80
* 1 3347
+ 3352 832
= 381 3353
imp 3354 80
all 3355
imp 3356 80
imp 3357 80
imp 3351 3358
imp 3359 80
imp 3345 3360
imp 2715 3361
all 3362
spec 3363 5 1008
spec 3330 1 3364
= 2853 690
imp 3366 80
all 3367
imp 3368 80
= 405 438
imp 3370 80
all 3371
imp 3372 80
imp 2861 815
imp 3373 3374
= 272 17
imp 3376 80
all 3377
imp 3378 80
= 272 5
imp 3380 80
all 3381
imp 3382 80
imp 99 3383
imp 3379 3384
all 3385
spec 116 6 1008
spec 3386 375 3387
spec 3375 376 3388
mp 437 3389 1008
spec 93 375 1008
mp 3369 3390 3391
mp 1290 3365 3392
mp 3268 3393 1008
intro 3394
intro 3395
gen 3396
gen 3397
mp 3287 1008 3398
mp 3170 3399 1008
intro 3400
mp 3289 3294 3401
intro 3402
mp 3292 3293 3403
intro 3404
mp 3240 3241 3405
intro 3406
mp 2680 1008 3407
* 1294 17
s 3409
= 503 3410
imp 3411 80
all 3412
imp 3413 80
* 1 3410
+ 3415 501
= 103 3416
imp 3417 80
all 3418
imp 3419 80
imp 3420 80
imp 3414 3421
imp 3422 80
= 272 3410
imp 3424 80
all 3425
imp 3426 80
+ 3415 118
= 103 3428
imp 3429 80
all 3430
imp 3431 80
imp 3432 80
imp 3427 3433
imp 3434 80
* 2612 103
s 3436
= 667 3437
imp 3438 80
all 3439
imp 3440 80
* 1 3437
+ 3442 273
= 118 3443
imp 3444 80
all 3445
imp 3446 80
imp 3447 80
imp 3441 3448
imp 3449 80
= 7 3437
imp 3451 80
all 3452
imp 3453 80
+ 3442 5
= 118 3455
imp 3456 80
all 3457
imp 3458 80
imp 3459 80
imp 3454 3460
imp 3461 80
imp 3462 2812
imp 3450 3463
* 2719 118
s 3465
= 151 3466
imp 3467 80
all 3468
imp 3469 80
* 1 3466
+ 3471 17
= 273 3472
imp 3473 80
all 3474
imp 3475 80
imp 3476 80
imp 3470 3477
imp 3478 80
= 7 3466
imp 3480 80
all 3481
imp 3482 80
+ 3471 5
= 273 3484
imp 3485 80
all 3486
imp 3487 80
imp 3488 80
imp 3483 3489
imp 3490 80
imp 3491 95
imp 3479 3492
all 3493
= 151 3300
imp 3495 80
all 3496
imp 3497 80
+ 3305 17
= 375 3499
imp 3500 80
all 3501
imp 3502 80
imp 3503 80
imp 3498 3504
imp 3505 80
imp 3313 95
imp 3506 3507
all 3508
all 3509
= 381 331
imp 3511 80
all 3512
imp 3513 80
imp 3514 80
imp 329 3515
imp 3516 80
= 381 343
imp 3518 80
all 3519
imp 3520 80
imp 3521 80
imp 342 3522
imp 3523 80
imp 3524 95
imp 3517 3525
all 3526
all 3527
all 3528
spec 356 17 1008
spec 3529 5 3530
spec 3510 271 3531
spec 3494 103 3532
spec 3464 1993 3533
mp 3435 3534 1008
= 667 274
imp 3536 80
all 3537
imp 3538 80
= 820 376
imp 3540 80
all 3541
imp 3542 80
* 376 103
s 3544
= 7 3545
imp 3546 80
all 3547
imp 3548 80
* 1 3545
+ 3550 5
= 118 3551
imp 3552 80
all 3553
imp 3554 80
imp 3555 80
imp 3549 3556
imp 3557 80
= 384 3437
imp 3559 80
all 3560
imp 3561 80
+ 3442 382
= 118 3563
imp 3564 80
all 3565
imp 3566 80
imp 3567 80
imp 3562 3568
imp 3569 80
imp 3558 3570
imp 3543 3571
imp 1290 3284
all 3573
spec 3574 118 1008
spec 3572 1 3575
spec 83 271 1008
mp 3539 3576 3577
mp 3170 3578 1008
mp 3423 3535 3579
mp 3149 3408 3580
intro 3581
mp 3152 3194 3582
intro 3583
mp 3193 1008 3584
intro 3585
gen 3586
mp 3172 3186 3587
intro 3588
dne 3589
intro 3590
mp 421 1008 1008
intro 3592
intro 3593
mp 423 1008 3594
intro 3595
dne 3596
mp 421 3591 3597
intro 3598
mp 404 1008 1008
intro 3600
intro 3601
mp 423 1008 3602
intro 3603
dne 3604
mp 404 3599 3605
intro 3606
mp 424 1008 1008
intro 3608
intro 3609
mp 426 1008 3610
intro 3611
dne 3612
mp 424 3607 3613
intro 3614
mp 426 1008 3118
intro 3616
dne 3617
mp 374 3615 3618
intro 3619
mp 427 3620 1008
mp 3155 1008 3621
intro 3622
gen 3623
mp 429 1008 3624
intro 3625
dne 3626
mp 3148 1008 3627
intro 3628
gen 3629
mp 432 1008 3630
intro 3631
dne 3632
intro 3633
gen 3634
gen 3635
gen 3636
mp 496 3141 3637
intro 3638
* 325 1
+ 3640 5
= 3641 273
imp 3642 80
all 3643
imp 3644 80
imp 3645 80
imp 342 3646
imp 3647 80
+ 3640 17
= 3649 273
imp 3650 80
all 3651
imp 3652 80
imp 3653 80
imp 329 3654
imp 3655 80
* 271 273
s 3657
= 405 3658
imp 3659 80
all 3660
imp 3661 80
* 3658 1
+ 3663 103
= 3664 375
imp 3665 80
all 3666
imp 3667 80
imp 3668 80
imp 3662 3669
imp 3670 80
= 7 3658
imp 3672 80
all 3673
imp 3674 80
+ 3663 5
= 3676 375
imp 3677 80
all 3678
imp 3679 80
imp 3680 80
imp 3675 3681
imp 3682 80
imp 3683 2536
imp 3671 3684
* 274 375
s 3686
= 151 3687
imp 3688 80
all 3689
imp 3690 80
* 3687 1
+ 3692 17
= 3693 381
imp 3694 80
all 3695
imp 3696 80
imp 3697 80
imp 3691 3698
imp 3699 80
= 7 3687
imp 3701 80
all 3702
imp 3703 80
+ 3692 5
= 3705 381
imp 3706 80
all 3707
imp 3708 80
imp 3709 80
imp 3704 3710
imp 3711 80
imp 3712 95
imp 3700 3713
all 3714
= 298 438
imp 3716 80
all 3717
imp 3718 80
imp 3719 80
imp 297 3720
imp 3721 80
= 216 438
imp 3723 80
all 3724
imp 3725 80
imp 3726 80
imp 214 3727
imp 3728 80
imp 3729 95
imp 3722 3730
all 3731
all 3732
spec 317 118 1008
spec 3733 229 3734
spec 3715 5 3735
spec 3685 1 3736
* 1 3658
+ 3738 5
= 375 3739
imp 3740 80
all 3741
imp 3742 80
imp 3743 80
imp 3675 3744
imp 3745 80
imp 3746 3683
* 3332 1
+ 3748 5
= 3749 381
imp 3750 80
all 3751
imp 3752 80
imp 3753 80
imp 3336 3754
imp 3755 80
imp 3345 3756
all 3757
= 438 245
imp 3759 80
all 3760
imp 3761 80
imp 3762 80
imp 234 3763
imp 3764 80
= 236 438
imp 3766 80
all 3767
imp 3768 80
imp 3769 80
imp 234 3770
imp 3771 80
imp 3765 3772
all 3773
all 3774
spec 322 118 1008
spec 3775 103 3776
spec 3758 17 3777
spec 3747 5 3778
mp 338 3779 1008
mp 3656 3737 3780
spec 3747 1 3778
mp 350 3782 1008
mp 3648 3781 3783
intro 3784
intro 3785
gen 3786
gen 3787
gen 3788
gen 3789
gen 3790
mp 357 3639 3791
intro 3792
mp 234 1008 1008
intro 3794
intro 3795
mp 251 1008 3796
intro 3797
dne 3798
mp 234 1008 3799
mp 249 1008 1008
intro 3801
intro 3802
mp 251 1008 3803
intro 3804
dne 3805
spec 3651 1 1008
* 325 5
+ 3808 17
= 3809 1
subst 1370 118 245 1008 1372
= 3809 42
= 3640 330
spec 63 230 1008
spec 3813 1 3814
refl 236
law 3816
subst 3812 235 244 3815 3817
subst 3810 245 118 3811 3818
mp 237 3807 3819
intro 3820
mp 3653 1008 3821
intro 3822
gen 3823
mp 248 3806 3824
intro 3825
dne 3826
mp 240 3800 3827
intro 3828
intro 3829
gen 3830
gen 3831
gen 3832
gen 3833
mp 323 3793 3834
intro 3835
imp 284 80
all 3837
= 103 17
+ 279 17
= 280 3840
+ 1 103
= 2384 3842
= 118 103
imp 3843 3844
+ 1 273
= 3846 13
= 273 5
imp 3847 3848
all 3849
spec 46 103 1008
spec 3850 17 3851
spec 3845 279 3852
+ 3156 118
= 3854 1
= 375 1
* 274 1
+ 3857 103
+ 3156 103
= 3858 3859
= 8 103
imp 3861 80
all 3862
imp 3863 80
imp 3864 2536
imp 112 3865
spec 196 5 1008
spec 3866 1 3867
= 405 274
imp 3869 80
all 3870
imp 3871 80
= 272 376
imp 3873 80
all 3874
imp 3875 80
+ 458 103
= 3877 375
+ 3857 118
= 3879 375
imp 3880 186
imp 3878 3881
imp 3876 3882
= 667 690
imp 3884 80
all 3885
imp 3886 80
+ 1329 118
= 3888 381
* 376 1
+ 3890 273
= 3891 381
imp 3892 186
imp 3889 3893
imp 3887 3894
all 3895
= 820 757
imp 3897 80
all 3898
imp 3899 80
+ 691 273
= 3901 438
* 690 1
+ 3903 17
= 3904 438
imp 3905 186
imp 3902 3906
imp 3900 3907
all 3908
all 3909
= 272 851
imp 3911 80
all 3912
imp 3913 80
+ 758 103
= 3915 548
* 757 1
+ 3917 17
= 3918 548
imp 3919 186
imp 3916 3920
imp 3914 3921
all 3922
all 3923
all 3924
= 280 749
= 283 749
imp 3927 186
imp 3926 3928
imp 278 3929
all 3930
all 3931
all 3932
all 3933
spec 292 273 1008
spec 3934 118 3935
spec 3925 17 3936
spec 3910 103 3937
spec 3896 1 3938
spec 3883 5 3939
mp 3872 3940 1008
mp 284 3941 1008
mp 281 3942 1008
mp 99 3868 3943
= 667 376
imp 3945 80
all 3946
imp 3947 80
= 3854 375
= 3858 375
imp 3950 3864
imp 3949 3951
imp 3948 3952
= 820 690
imp 3954 80
all 3955
imp 3956 80
+ 1329 273
= 3958 381
+ 3890 118
= 3960 381
imp 3961 186
imp 3959 3962
imp 3957 3963
all 3964
= 911 757
imp 3966 80
all 3967
imp 3968 80
+ 691 375
= 3970 438
imp 3971 3906
imp 3969 3972
all 3973
all 3974
spec 3925 103 3936
spec 3975 17 3976
spec 3965 5 3977
spec 3953 1 3978
mp 278 3979 1008
mp 281 3980 1008
mp 284 3981 1008
mp 186 3944 3982
subst 2007 5 1 3983 2015
subst 1915 1 5 3984 1935
refl 3840
law 3986
subst 3860 5 1 3985 3987
= 1 3877
refl 283
law 3990
subst 3989 283 273 1008 3991
subst 3856 283 3840 3988 3992
subst 3855 273 3840 3993 1008
mp 3841 3853 3994
mp 3839 1008 3995
intro 3996
gen 3997
mp 3838 1008 3998
intro 3999
dne 4000
mp 37 1008 4001
intro 4002
gen 4003
mp 301 1008 4004
intro 4005
dne 4006
intro 4007
mp 309 1008 1008
intro 4009
intro 4010
mp 311 1008 4011
intro 4012
dne 4013
mp 309 4008 4014
intro 4015
mp 214 1008 1008
intro 4017
intro 4018
mp 311 1008 4019
intro 4020
dne 4021
mp 214 4016 4022
intro 4023
mp 312 4024 1008
intro 4025
mp 302 1008 1008
intro 4027
intro 4028
mp 304 1008 4029
intro 4030
dne 4031
mp 302 4026 4032
intro 4033
mp 297 1008 1008
intro 4035
intro 4036
mp 304 1008 4037
intro 4038
dne 4039
mp 297 4034 4040
intro 4041
mp 305 4042 1008
intro 4043
intro 4044
gen 4045
gen 4046
gen 4047
gen 4048
mp 318 3836 4049
intro 4050
s 3854
+ 4052 1
= 4053 3854
imp 4054 80
all 4055
imp 4056 80
spec 163 280 1008
+ 3877 1
= 4059 3854
imp 4060 80
all 4061
imp 4062 80
= 4053 3877
imp 4064 80
all 4065
imp 4066 80
+ 3544 273
s 4068
+ 4069 1
+ 2431 118
= 4070 4071
imp 4072 80
all 4073
imp 4074 80
+ 4071 1
= 4076 5
imp 4077 80
all 4078
imp 4079 80
= 4070 5
imp 4081 80
all 4082
imp 4083 80
imp 4080 4084
imp 4075 4085
* 690 118
+ 4087 375
s 4088
+ 4089 1
= 4090 17
imp 4091 80
all 4092
imp 4093 80
= 4090 5
imp 4095 80
all 4096
imp 4097 80
imp 99 4098
imp 4094 4099
all 4100
s 280
spec 116 4102 1008
spec 4101 283 4103
spec 4086 280 4104
+ 3156 274
+ 4106 1
= 4107 3877
imp 4108 80
all 4109
imp 4110 80
= 4053 4106
imp 4112 80
all 4113
imp 4114 80
+ 3544 376
= 4070 4116
imp 4117 80
all 4118
imp 4119 80
+ 4116 1
= 4121 5
imp 4122 80
all 4123
imp 4124 80
imp 4125 4084
imp 4120 4126
+ 279 271
spec 4101 4128 4103
spec 4127 283 4129
+ 3156 271
+ 4131 1
= 4132 4106
imp 4133 80
all 4134
imp 4135 80
= 4053 4131
imp 4137 80
all 4138
imp 4139 80
+ 3544 274
= 4070 4141
imp 4142 80
all 4143
imp 4144 80
+ 4141 1
= 4146 5
imp 4147 80
all 4148
imp 4149 80
imp 4150 4084
imp 4145 4151
+ 279 210
spec 4101 4153 4103
spec 4152 4128 4154
= 4102 4153
= 4052 1
imp 4157 4084
spec 101 4102 1008
spec 4158 4153 4159
= 1 4131
addS 279 103
law 4162
refl 4153
law 4164
subst 4161 4153 4102 4163 4165
mp 4156 4160 4166
mp 4140 4155 4167
+ 3156 1
= 4169 3156
imp 4170 80
all 4171
imp 4172 80
+ 3544 1
= 4174 3544
imp 4175 80
all 4176
imp 4177 80
= 667 5
imp 4179 80
all 4180
imp 4181 80
+ 3544 5
= 4146 4183
imp 4184 80
all 4185
imp 4186 80
imp 4182 4187
imp 4178 4188
+ 4087 1
= 4190 4087
imp 4191 80
all 4192
imp 4193 80
+ 4087 17
+ 4195 1
+ 4087 5
= 4196 4197
imp 4198 80
all 4199
imp 4200 80
imp 99 4201
imp 4194 4202
all 4203
* 757 273
+ 4205 1
= 4206 103
imp 4207 80
all 4208
imp 4209 80
+ 4205 17
+ 4211 1
= 4212 126
imp 4213 80
all 4214
imp 4215 80
imp 99 4216
imp 4210 4217
all 4218
all 4219
spec 135 279 1008
spec 4220 279 4221
spec 4204 210 4222
spec 4189 271 4223
spec 83 279 1008
mp 4173 4224 4225
mp 278 4226 1008
mp 4136 4168 4227
mp 4115 4130 4228
+ 458 1
= 4230 3877
imp 4231 80
all 4232
imp 4233 80
= 4107 458
imp 4235 80
all 4236
imp 4237 80
= 4121 2431
imp 4239 80
all 4240
imp 4241 80
= 2432 5
imp 4243 80
all 4244
imp 4245 80
imp 4246 4125
imp 4242 4247
+ 4087 690
+ 4249 1
= 4250 17
imp 4251 80
all 4252
imp 4253 80
= 4250 5
imp 4255 80
all 4256
imp 4257 80
imp 99 4258
imp 4254 4259
all 4260
spec 116 4128 1008
spec 4261 282 4262
spec 4248 283 4263
* 274 150
+ 4265 1
= 4266 458
imp 4267 80
all 4268
imp 4269 80
= 4107 4265
imp 4271 80
all 4272
imp 4273 80
* 376 210
= 4121 4275
imp 4276 80
all 4277
imp 4278 80
+ 4275 1
= 4280 5
imp 4281 80
all 4282
imp 4283 80
imp 4284 4125
imp 4279 4285
* 271 6
spec 4261 4287 4262
spec 4286 282 4288
= 4128 4287
= 4106 1
imp 4291 4125
spec 101 4128 1008
spec 4292 4287 4293
= 1 4265
mulS 271 5
law 4296
refl 4287
law 4298
subst 4295 4287 4128 4297 4299
mp 4290 4294 4300
mp 4274 4289 4301
= 4280 1329
imp 4303 80
all 4304
imp 4305 80
imp 815 4306
imp 3543 4307
= 911 690
imp 4309 80
all 4310
imp 4311 80
= 2446 691
imp 4313 80
all 4314
imp 4315 80
imp 99 4316
imp 4312 4317
all 4318
= 966 103
imp 4320 80
all 4321
imp 4322 80
* 757 17
+ 4324 1
= 4325 139
imp 4326 80
all 4327
imp 4328 80
imp 99 4329
imp 4323 4330
all 4331
all 4332
spec 148 271 1008
spec 4333 271 4334
spec 4319 6 4335
spec 4308 1 4336
mp 3539 4337 3577
mp 168 4338 1008
mp 4270 4302 4339
mp 4238 4264 4340
= 283 283
spec 4232 17 1008
mp 4342 4343 3991
intro 4344
mp 4234 4341 4345
mp 4111 4229 4346
mp 4067 4105 4347
= 283 280
= 3877 1
imp 4350 4080
spec 101 283 1008
spec 4351 280 4352
= 1 3854
refl 280
law 4355
subst 4354 280 273 1008 4356
subst 4350 273 280 4357 1008
mp 4349 4353 4358
mp 4063 4348 4359
mp 4057 4058 4360
intro 4361
imp 186 80
spec 269 1 1008
spec 268 5 4364
mp 4363 4365 1008
mp 168 4362 4366
intro 4367
dne 4368
intro 4369
intro 4370
intro 4371
gen 4372
gen 4373
gen 4374
gen 4375
gen 4376
gen 4377
mp 293 4051 4378
intro 4379
imp 1915 80
spec 192 1 1008
spec 191 5 4382
imp 112 80
imp 4384 3864
spec 188 5 1008
spec 4385 1 4386
mp 182 4387 1008
mp 186 4383 4388
subst 1915 1 5 1008 1935
mp 95 2539 4390
mp 99 1008 4391
intro 4392
mp 4381 4389 4393
intro 4394
gen 4395
gen 4396
mp 270 4380 4397
intro 4398
imp 243 80
all 4400
= 3641 17
imp 4402 80
all 4403
imp 4404 80
imp 4405 80
imp 342 4406
imp 4407 80
imp 4408 80
all 4409
imp 4410 80
* 175 5
spec 227 4412 1008
spec 4411 17 4413
imp 350 80
all 4415
imp 4416 80
spec 4415 1 1008
imp 3648 350
* 150 273
s 4420
= 7 4421
imp 4422 80
all 4423
imp 4424 80
* 4421 1
+ 4426 5
= 4427 375
imp 4428 80
all 4429
imp 4430 80
imp 4431 80
imp 4425 4432
imp 4433 80
* 1 4421
+ 4435 5
= 375 4436
imp 4437 80
all 4438
imp 4439 80
imp 4440 80
imp 4425 4441
imp 4442 80
imp 4434 4443
all 4444
= 236 381
imp 4446 80
all 4447
imp 4448 80
imp 4449 80
imp 234 4450
imp 4451 80
= 381 245
imp 4453 80
all 4454
imp 4455 80
imp 4456 80
imp 234 4457
imp 4458 80
imp 4452 4459
all 4460
all 4461
spec 256 103 1008
spec 4462 17 4463
spec 4445 5 4464
spec 4419 1 4465
mp 243 4466 1008
mp 252 4418 4467
intro 4468
mp 4417 1008 4469
intro 4470
gen 4471
mp 4401 4414 4472
intro 4473
dne 4474
gen 4475
gen 4476
gen 4477
mp 263 4399 4478
intro 4479
mp 242 1008 3796
intro 4481
dne 4482
mp 234 1008 4483
mp 240 1008 1008
intro 4485
intro 4486
mp 242 1008 4487
intro 4488
dne 4489
spec 333 1 1008
= 273 1
= 1 3809
subst 4493 236 118 1008 3817
subst 4492 236 245 3818 4494
mp 246 4491 4495
intro 4496
mp 335 1008 4497
intro 4498
gen 4499
mp 239 4490 4500
intro 4501
dne 4502
mp 249 4484 4503
intro 4504
intro 4505
gen 4506
gen 4507
gen 4508
gen 4509
mp 257 4480 4510
intro 4511
= 216 150
imp 4513 80
all 4514
imp 4515 80
imp 4516 80
imp 214 4517
imp 4518 80
imp 4519 80
all 4520
imp 4521 80
imp 226 4522
all 4523
= 7 150
imp 4525 80
all 4526
imp 4527 80
* 150 1
+ 4529 5
= 4530 0
imp 4531 80
all 4532
imp 4533 80
imp 4534 80
imp 4528 4535
imp 4536 80
imp 4537 80
all 4538
imp 4539 80
ind 226
+ 55 0
= 4542 0
imp 4543 80
all 4544
imp 4545 80
imp 4546 80
imp 208 4547
imp 4548 80
spec 4538 0 1008
spec 208 1 1008
mp 208 1008 4551
* 175 0
+ 4553 0
= 4554 0
spec 4544 0 1008
* 6 0
+ 4557 0
= 4558 1
mul0 175
law 4560
add0 4553
law 4562
subst 4559 4553 0 4561 4563
mp 4555 4556 4564
intro 4565
mp 4546 4552 4566
intro 4567
mp 4549 4550 4568
intro 4569
mp 4540 4541 4570
= 7 271
imp 4572 80
all 4573
imp 4574 80
+ 282 5
= 4576 210
imp 4577 80
all 4578
imp 4579 80
imp 4580 80
imp 4575 4581
imp 4582 80
imp 4583 80
all 4584
imp 4585 80
mp 220 1008 1008
intro 4587
intro 4588
mp 222 1008 4589
intro 4590
dne 4591
= 7 274
imp 4593 80
all 4594
imp 4595 80
+ 3857 5
= 4597 271
imp 4598 80
all 4599
imp 4600 80
imp 4601 80
imp 4596 4602
imp 4603 80
imp 4604 80
all 4605
imp 4606 80
= 6 210
imp 4608 80
+ 385 1
= 4610 271
imp 4611 80
all 4612
imp 4613 80
+ 282 150
= 4615 210
imp 4616 80
all 4617
imp 4618 80
imp 4619 80
imp 4614 4620
imp 4621 80
spec 4605 6 1008
= 151 271
imp 4624 80
all 4625
imp 4626 80
= 150 1
imp 4628 80
+ 1089 1
= 4630 5
imp 4631 80
all 4632
imp 4633 80
imp 4629 4634
imp 815 4635
spec 192 6 1008
spec 4636 210 4637
mp 4627 4638 1008
mp 4609 4639 1008
mp 4614 1008 4640
+ 215 6
= 4642 150
spec 4617 1 1008
+ 279 150
= 4645 1
s 216
s 3840
= 4648 175
refl 4647
law 4650
subst 4649 216 17 1008 4651
addS 215 5
law 4653
subst 4646 4647 150 4652 4654
mp 4643 4644 4655
intro 4656
mp 4619 4641 4657
intro 4658
mp 4622 4623 4659
intro 4660
mp 4607 1008 4661
intro 4662
= 198 271
imp 4664 80
all 4665
imp 4666 80
+ 282 0
= 4668 210
imp 4669 80
all 4670
imp 4671 80
imp 4672 80
imp 4667 4673
imp 4674 80
spec 4605 0 1008
spec 208 103 1008
mp 4667 1008 4677
* 210 175
+ 4679 0
= 4680 150
spec 4670 175 1008
+ 4287 0
= 4683 1
+ 215 210
= 4128 1
+ 61 1
+ 61 150
= 4687 4688
= 1 271
= 1 150
refl 6
law 4692
subst 4691 6 210 1008 4693
refl 210
law 4695
subst 4690 210 6 4694 4696
+ 55 6
refl 4698
law 4699
subst 4689 6 210 4697 4700
subst 4686 4642 150 4655 4701
mulS 210 1
law 4703
add0 4679
law 4705
subst 4684 4679 4685 4704 4706
subst 4684 4685 150 4702 4707
mp 4681 4682 4708
intro 4709
mp 4672 4678 4710
intro 4711
mp 4675 4676 4712
intro 4713
mp 4607 1008 4714
intro 4715
mp 4609 4663 4716
intro 4717
dne 4718
mp 4607 1008 4719
intro 4720
gen 4721
mp 219 4592 4722
intro 4723
dne 4724
intro 4725
mp 222 1008 4019
intro 4727
dne 4728
mp 214 4726 4729
mp 4586 1008 4730
intro 4731
gen 4732
mp 225 1008 4733
intro 4734
dne 4735
intro 4736
gen 4737
mp 4524 4571 4738
gen 4739
mp 228 4512 4740
intro 4741
spec 1827 1 1828
spec 88 1 1008
mp 88 4743 4744
gen 4745
mp 209 4742 4746
intro 4747
spec 180 1 1008
imp 202 1043
spec 171 0 1008
spec 4750 1 4751
mp 202 4752 1008
subst 1915 1 0 1008 1935
mp 1042 4753 4754
intro 4755
mp 174 4749 4756
intro 4757
gen 4758
mp 204 4748 4759
intro 4760
= 151 17
imp 4762 80
all 4763
imp 4764 80
spec 163 5 1008
imp 99 815
imp 1060 4767
spec 3386 1 3387
spec 4768 5 4769
imp 2536 80
imp 4771 815
imp 112 4772
spec 192 5 1008
spec 4773 1 4774
mp 99 4775 1008
mp 169 4776 1008
mp 168 4770 4777
mp 186 4778 1008
mp 4765 4766 4779
intro 4780
dne 4781
intro 4782
intro 4783
gen 4784
gen 4785
mp 197 4761 4786
intro 4787
mp 174 4749 1008
spec 601 1 1008
+ 271 5
= 4791 1
= 1 124
refl 126
law 4794
subst 4793 126 17 1008 4795
subst 2940 17 126 4796 2942
= 4791 119
subst 2007 5 175 1008 2015
+ 51 3842
+ 103 175
+ 118 6
= 1 4802
= 4802 1
+ 103 198
+ 118 2371
= 4806 1
+ 51 104
+ 118 5
+ 51 4809
= 4810 198
spec 2385 1 2386
refl 4808
law 4813
subst 4811 104 3842 4812 4814
+ 118 198
+ 51 119
= 4816 4817
+ 273 8
+ 5 1460
= 4819 4820
all 4821
spec 34 103 1008
spec 4822 51 4823
spec 4818 1 4824
subst 4807 4808 4800 4815 4825
= 4802 119
= 6 1
spec 15 1 1008
spec 14 51 4829
+ 5 51
= 1 4831
= 4831 1
+ 1 0
s 4834
+ 5 0
s 4836
= 4837 175
add0 1
law 4839
refl 4835
law 4841
subst 4838 4834 1 4840 4842
addS 1 0
law 4844
subst 4833 4835 175 4843 4845
refl 2205
law 4847
subst 4832 2205 175 4846 4848
subst 4828 2205 198 4830 4849
refl 4801
law 4851
subst 4827 175 198 4850 4852
subst 4804 4805 4800 4826 4853
subst 4803 4801 4800 4854 4852
+ 2347 1
+ 2349 5
= 4857 1
+ 2349 1
= 4859 4817
+ 2371 1
+ 51 8
= 4861 4862
all 4863
spec 23 51 1008
spec 4864 103 4865
spec 4860 1 4866
subst 4858 4808 4800 4815 4867
= 4791 13
refl 405
law 4870
subst 4869 210 2347 2407 4871
subst 4792 4856 4800 4868 4872
subst 4792 4800 4801 4855 4873
subst 4798 175 5 4799 4874
subst 4792 126 17 4797 4875
mp 1057 4790 4876
intro 4877
mp 603 1008 4878
intro 4879
gen 4880
mp 178 4789 4881
intro 4882
dne 4883
mp 1060 1008 4884
intro 4885
= 103 104
= 1 2391
+ 17 0
add0 17
law 4890
refl 4889
law 4892
subst 4888 4889 17 4891 4893
subst 4887 0 1 4754 4894
subst 3032 25 5 1008 4895
mp 37 1008 4896
intro 4897
dne 4898
mp 1060 1008 4899
intro 4900
mp 174 4886 4901
intro 4902
dne 4903
mp 1060 1008 4904
intro 4905
gen 4906
mp 98 1008 4907
intro 4908
dne 4909
intro 4910
intro 4911
gen 4912
gen 4913
mp 193 4788 4914
intro 4915
imp 168 80
= 8 150
imp 4918 80
all 4919
imp 4920 80
imp 4917 4921
all 4922
imp 188 4923
all 4924
imp 88 80
= 8 0
imp 4927 80
all 4928
imp 4929 80
imp 4926 4930
all 4931
ind 188
mp 88 1008 4744
intro 4934
dne 4935
intro 4936
gen 4937
mp 4932 4933 4938
= 25 210
imp 4940 80
all 4941
imp 4942 80
= 8 271
imp 4944 80
all 4945
imp 4946 80
spec 157 1 1008
spec 156 17 4948
= 119 5
imp 4950 80
all 4951
imp 4952 80
imp 4953 80
= 8 118
imp 4955 80
all 4956
imp 4957 80
imp 4954 4958
spec 4959 1 1008
= 272 6
imp 4961 80
all 4962
imp 4963 80
imp 4953 4964
spec 157 17 1008
spec 4965 1 4966
mp 112 4967 1008
subst 3383 175 5 4799 4968
mp 1060 1008 4969
intro 4970
mp 4384 4960 4971
mp 3864 4949 4972
subst 4947 175 5 4799 4973
mp 4943 1008 4974
intro 4975
gen 4976
mp 178 4789 4977
intro 4978
dne 4979
mp 4921 1008 4980
intro 4981
= 8 210
imp 4983 80
all 4984
imp 4985 80
spec 88 6 1008
subst 4986 0 1 4754 4987
mp 4921 1008 4988
intro 4989
mp 174 4982 4990
intro 4991
dne 4992
intro 4993
gen 4994
intro 4995
gen 4996
mp 4925 4939 4997
mp 189 4916 4998
intro 4999
= 175 0
imp 5001 80
= 6 175
imp 5003 80
all 5004
imp 5005 80
imp 5002 5006
imp 180 5007
all 5008
= 0 0
imp 5010 80
= 0 175
imp 5012 80
all 5013
imp 5014 80
imp 5011 5015
ind 180
mp 5010 1008 1051
intro 5018
dne 5019
intro 5020
mp 5016 5017 5021
= 175 175
spec 5004 1 1008
refl 175
law 5025
mp 5023 5024 5026
intro 5027
intro 5028
intro 5029
gen 5030
mp 5009 5022 5031
mp 181 5000 5032
intro 5033
mp 168 4770 1008
spec 101 1 1008
spec 100 5 5036
subst 2007 5 1 1008 2015
mp 1915 5037 5038
mp 186 5035 5039
mp 4765 4766 5040
intro 5041
intro 5042
gen 5043
gen 5044
mp 172 5034 5045
intro 5046
nz 1
law 5048
+ 5 175
= 5050 4836
+ 1 6
= 5052 4834
= 6 0
imp 5053 5054
+ 1 150
= 5056 13
= 150 5
imp 5057 5058
all 5059
spec 46 175 1008
spec 5060 0 5061
spec 5055 5 5062
+ 17 6
= 5064 1
+ 150 5
= 5066 1
= 1 4889
add0 5
law 5069
refl 4836
law 5071
subst 5068 4836 5 5070 5072
subst 5067 5 4836 5073 1008
+ 51 13
= 1 5066
+ 51 17
+ 5077 5
= 5078 1
+ 51 18
= 5080 198
= 25 42
spec 15 5 1008
spec 5082 1 5083
refl 4862
law 5085
subst 5081 8 13 5084 5086
+ 5077 1
+ 51 25
= 5088 5089
spec 4864 5 4865
spec 5090 1 5091
subst 5079 4862 5075 5087 5092
= 5066 13
spec 5082 51 5083
+ 17 51
= 1 5096
= 5096 1
s 4889
= 5099 175
refl 4837
law 5101
subst 5100 4836 5 5070 5102
addS 5 0
law 5104
subst 5098 4837 6 5103 5105
refl 4831
law 5107
subst 5097 4831 6 5106 5108
subst 4628 4831 2371 5095 5109
refl 7
law 5111
subst 5094 6 2371 5110 5112
subst 5067 4861 5075 5093 5113
subst 5076 7 5075 5114 5112
+ 5 198
+ 17 2371
= 5117 1
+ 17 198
= 5119 5089
+ 103 8
+ 5 104
= 5121 5122
all 5123
spec 34 5 1008
spec 5124 51 5125
spec 5120 1 5126
subst 5118 4862 5075 5087 5127
= 5064 25
refl 5050
law 5130
subst 5129 175 198 4850 5131
subst 5065 5116 5075 5128 5132
subst 5065 5075 7 5115 5133
subst 5065 7 4836 5074 5134
mp 5051 5063 5135
mp 5001 5049 5136
mp 80 1008 5137
intro 5138
gen 5139
mp 161 1008 5140
intro 5141
dne 5142
intro 5143
gen 5144
mp 164 5047 5145
intro 5146
= 405 150
imp 5148 80
all 5149
imp 5150 80
spec 5149 1 1008
+ 210 5
= 5153 175
= 1 126
refl 25
law 5156
subst 5155 25 5 1008 5157
subst 2007 5 25 5158 2015
= 5153 1
+ 51 42
s 25
s 126
= 1 5163
= 5163 1
+ 42 51
+ 5 103
+ 5167 51
= 5168 1
+ 1 5077
= 5116 4862
spec 34 1 1008
spec 33 51 5172
spec 5171 17 5173
+ 1 5096
+ 5 2383
= 5176 8
= 104 3842
spec 15 17 1008
spec 5178 51 5179
refl 5175
law 5181
subst 5177 5096 5077 5180 5182
+ 5167 1
= 5184 5122
spec 23 1 1008
spec 22 17 5186
spec 5185 51 5187
subst 5169 5175 5170 5183 5188
subst 5169 5170 5161 5174 5189
s 42
= 1 5168
+ 42 0
s 5193
+ 5167 0
s 5195
= 5196 175
add0 42
law 5198
refl 5194
law 5200
subst 5197 5193 42 5199 5201
addS 42 0
law 5203
subst 5169 5194 5191 5202 5204
refl 5166
law 5206
subst 5192 5166 5191 5205 5207
= 5163 175
spec 5178 1 5179
refl 5162
law 5211
subst 5209 25 42 5210 5212
subst 5165 5191 5166 5208 5213
subst 5165 5166 5161 5190 5214
subst 5164 5162 5161 5215 5212
+ 2347 5
= 5217 1
+ 51 126
= 5219 198
refl 5089
law 5221
subst 5220 25 42 5210 5222
= 4856 4808
spec 4864 17 4865
spec 5224 1 5225
subst 5218 5089 5161 5223 5226
= 5153 13
= 210 1
= 1 2383
= 2383 1
= 2392 175
refl 5099
law 5233
subst 5232 4889 17 4891 5234
addS 17 0
law 5236
subst 5231 5099 150 5235 5237
refl 5096
law 5239
subst 5230 5096 150 5238 5240
subst 5229 5096 5077 5180 5241
refl 151
law 5243
subst 5228 150 5077 5242 5244
subst 5160 5088 5161 5227 5245
subst 5160 5161 5162 5216 5246
subst 5154 25 5 5159 5247
mp 152 5152 5248
intro 5249
mp 5151 1008 5250
intro 5251
gen 5252
mp 98 1008 5253
intro 5254
dne 5255
intro 5256
gen 5257
gen 5258
mp 158 5147 5259
intro 5260
= 2288 137
imp 5262 80
all 5263
imp 5264 80
= 2300 2127
imp 5266 80
all 5267
imp 5268 80
+ 2194 2207
+ 2127 5270
= 5271 137
spec 5267 5270 1008
+ 2199 61
+ 2146 5274
= 5275 485
+ 273 5
+ 375 17
= 1 5278
refl 5277
law 5280
subst 5279 5277 118 1008 5281
subst 1370 118 5277 5282 1372
* 5278 5
+ 2199 5284
+ 2146 5285
* 5278 1
= 5286 5287
= 1 4809
refl 104
law 5290
subst 5289 104 17 1008 5291
subst 2940 17 104 5292 2942
= 5286 1
* 103 273
+ 2194 5295
+ 1993 5296
+ 61 5297
* 5277 104
* 5278 4809
= 1 5300
= 5300 1
+ 5 273
* 5303 3842
+ 17 375
+ 5 118
* 5305 5306
= 5307 1
+ 61 2194
+ 1993 5295
+ 5309 5310
* 5 17
+ 5312 2199
* 118 375
+ 501 5314
+ 5313 5315
= 5316 1
+ 2194 5310
+ 61 5318
+ 2199 5315
+ 5312 5320
+ 5312 1
= 5321 5322
+ 2199 2818
+ 501 2200
= 5324 5325
+ 5295 8
+ 5295 1
+ 5 5328
= 5327 5329
all 5330
spec 34 2194 1008
spec 5331 1993 5332
spec 5326 5295 5333
refl 5319
law 5335
subst 5323 5318 5297 5334 5336
+ 5313 1
+ 5312 2200
= 5338 5339
* 17 103
+ 5341 5
+ 5342 1
+ 5341 8
= 5343 5344
all 5345
spec 23 61 1008
spec 5346 2194 5347
spec 5340 5310 5348
subst 5317 5319 5298 5337 5349
* 5 3842
* 273 3842
+ 5351 5352
* 17 5306
* 375 5306
+ 5354 5355
= 5356 1
+ 5309 5352
+ 5313 5355
= 5359 5338
= 5355 1
* 273 1
+ 5362 2127
* 375 5
+ 5364 2146
= 5365 1
+ 1993 2127
+ 501 2146
= 5368 2818
= 1720 1075
spec 63 273 1008
spec 5370 103 5371
refl 5367
law 5373
subst 5369 2127 5295 5372 5374
+ 1 2146
= 5365 5376
spec 5370 1 5371
refl 5363
law 5379
subst 5377 5362 1993 5378 5380
subst 5366 5367 5310 5375 5381
* 375 8
+ 5364 1720
= 5383 5384
* 381 8
+ 1722 1699
= 5386 5387
all 5388
spec 71 273 1008
spec 5389 1 5390
spec 5385 103 5391
subst 5361 5363 5310 5382 5392
refl 5358
law 5394
subst 5360 5352 5310 5393 5395
+ 1 5355
= 5356 5397
= 5354 1
+ 56 2194
+ 66 2199
= 5401 2201
= 67 2380
spec 63 5 1008
spec 5403 1 5404
refl 5400
law 5406
subst 5402 56 61 5405 5407
* 103 8
* 103 1
+ 139 5410
= 5409 5411
all 5412
spec 71 5 1008
spec 5413 1 5414
spec 69 103 5415
subst 5399 5400 5309 5408 5416
refl 5353
law 5418
subst 5398 5351 5309 5417 5419
subst 5357 5358 5311 5396 5420
* 5305 1
+ 67 1720
= 5422 5423
* 126 1
+ 5410 56
= 5425 5426
all 5427
spec 77 5 1008
spec 5428 273 5429
spec 5424 3842 5430
subst 5308 5353 5311 5421 5431
subst 5308 5311 5298 5350 5432
* 5303 104
* 5305 4809
= 5435 5422
refl 5434
law 5437
subst 5436 104 3842 4812 5438
* 1 4809
= 5300 5440
+ 1 375
= 2796 5442
spec 15 273 1008
spec 5443 5 5444
refl 5299
law 5446
subst 5441 5277 5303 5445 5447
subst 5302 5434 5304 5439 5448
subst 5302 5304 5298 5433 5449
subst 5301 5299 5298 5450 5447
+ 1993 2194
+ 61 5452
+ 5295 5453
+ 501 2199
+ 5312 5455
+ 5314 5456
= 5457 1
+ 5295 5452
+ 61 5459
+ 5314 5455
+ 5312 5461
= 5462 5322
= 5461 1
+ 5295 2194
+ 1993 5465
+ 5314 2199
+ 501 5467
= 5468 2818
+ 5314 1
+ 1 5314
= 5470 5471
spec 15 5295 1008
spec 5472 2194 5473
refl 5466
law 5475
subst 5469 5465 5296 5474 5476
+ 5314 2818
+ 501 5470
= 5478 5479
* 273 381
+ 5481 8
+ 5481 1
+ 5 5483
= 5482 5484
all 5485
spec 34 5295 1008
spec 5486 1993 5487
spec 5480 2194 5488
subst 5464 5466 5297 5477 5489
refl 5460
law 5491
subst 5463 5459 5297 5490 5492
+ 5314 5322
+ 5312 5470
= 5494 5495
spec 5486 61 5487
spec 5496 5452 5497
subst 5458 5460 5298 5493 5498
* 5277 1
+ 2194 5500
+ 5295 5501
+ 5314 5285
= 5503 5470
= 5285 1
+ 61 1993
+ 2194 5506
+ 5312 501
+ 2199 5508
= 5509 1
+ 2194 1993
+ 61 5511
+ 2199 501
+ 5312 5513
= 5514 5322
spec 2202 1993 2203
refl 5512
law 5517
subst 5515 5511 5452 5516 5518
+ 2199 5322
= 5520 5339
spec 5331 61 5332
spec 5521 1993 5522
subst 5510 5512 5453 5519 5523
= 5285 2200
= 5284 1
* 5303 1
* 5305 5
= 5528 1
+ 56 5362
+ 66 5364
= 5531 1
+ 61 5362
+ 5312 5364
= 5534 5322
refl 5533
law 5536
subst 5535 5362 1993 5378 5537
+ 1 5364
= 5531 5539
refl 5530
law 5541
subst 5540 56 61 5405 5542
subst 5532 5533 5506 5538 5543
spec 5424 1 5430
subst 5529 5530 5506 5544 5545
= 5284 61
refl 5500
law 5548
subst 5547 5277 5303 5445 5549
subst 5526 5527 5506 5546 5550
refl 5501
law 5552
subst 5525 5500 5506 5551 5553
subst 5505 5507 5453 5524 5554
refl 5502
law 5556
subst 5504 5501 5453 5555 5557
+ 1 5285
= 5286 5559
+ 2127 5501
refl 5561
law 5562
subst 5560 2127 5295 5372 5563
subst 5294 5502 5454 5558 5564
subst 5294 5454 5298 5499 5565
subst 5294 5298 5299 5451 5566
subst 5288 104 17 5293 5567
subst 5276 5277 118 5283 5568
mp 5272 5273 5569
intro 5570
mp 5269 1008 5571
intro 5572
gen 5573
mp 107 1008 5574
intro 5575
dne 5576
mp 5265 1008 5577
intro 5578
gen 5579
mp 122 1008 5580
intro 5581
dne 5582
intro 5583
intro 5584
gen 5585
gen 5586
gen 5587
gen 5588
mp 149 5261 5589
intro 5590
+ 273 103
+ 5592 1
= 5593 124
imp 5594 80
all 5595
imp 5596 80
+ 375 118
+ 5598 1
= 5599 5592
imp 5600 80
all 5601
imp 5602 80
+ 5592 8
= 5604 124
spec 5601 8 1008
+ 5598 18
= 5607 3842
+ 5278 1
= 5607 5609
= 5607 1
+ 103 273
+ 5 5612
+ 1 5613
+ 5277 104
+ 5278 4809
= 1 5616
= 5616 1
+ 5303 3842
+ 5305 5306
= 5620 1
+ 1 5612
+ 5 5622
spec 5124 1 5125
spec 32 5612 5624
+ 273 3842
+ 5 5626
+ 375 5306
+ 17 5628
= 5629 25
= 5628 1
+ 1 5592
+ 5 5598
= 5633 8
spec 5443 103 5444
refl 5632
law 5636
subst 5634 5592 5612 5635 5637
+ 375 8
+ 5 2796
= 5639 5640
+ 381 8
+ 5 2853
= 5642 5643
all 5644
spec 34 273 1008
spec 5645 1 5646
spec 5641 103 5647
subst 5631 5632 5622 5638 5648
refl 5627
law 5650
subst 5630 5626 5622 5649 5651
+ 5305 1
+ 17 2796
= 5653 5654
+ 126 1
= 5656 5121
all 5657
spec 23 5 1008
spec 5658 273 5659
spec 5655 3842 5660
subst 5621 5627 5623 5652 5661
subst 5621 5623 5614 5625 5662
+ 5303 104
+ 5305 4809
= 5665 5653
refl 5664
law 5667
subst 5666 104 3842 4812 5668
+ 1 4809
= 5616 5670
refl 5615
law 5672
subst 5671 5277 5303 5445 5673
subst 5618 5664 5619 5669 5674
subst 5618 5619 5614 5663 5675
subst 5617 5615 5614 5676 5673
+ 5612 13
+ 118 375
+ 5 17
+ 5679 5680
= 5681 1
+ 1 5303
+ 103 5683
+ 5 5305
+ 118 5685
= 5686 1
+ 103 5303
+ 1 5688
+ 118 5305
+ 5 5690
= 5691 8
+ 118 25
+ 17 119
= 5693 5694
spec 4822 5 4823
spec 5695 273 5696
refl 5689
law 5698
subst 5692 5688 5613 5697 5699
+ 118 8
+ 5 119
= 5701 5702
spec 4822 1 4823
spec 5703 5303 5704
subst 5687 5689 5614 5700 5705
+ 273 13
+ 103 5707
+ 375 5680
+ 118 5709
= 5710 119
= 5709 1
+ 1 5277
+ 5 5278
= 5714 8
refl 5713
law 5716
subst 5715 5277 5303 5445 5717
spec 5641 5 5647
subst 5712 5713 5683 5718 5719
refl 5708
law 5721
subst 5711 5707 5683 5720 5722
+ 5679 1
+ 118 2796
= 5724 5725
+ 5277 1
= 5727 4819
all 5728
spec 23 103 1008
spec 5729 273 5730
spec 5726 13 5731
subst 5682 5708 5684 5723 5732
subst 5682 5684 5614 5706 5733
+ 5612 8
+ 5679 18
= 5736 5724
refl 5735
law 5738
subst 5737 8 13 5084 5739
+ 1 18
= 5607 5741
refl 5604
law 5743
subst 5742 5592 5612 5635 5744
subst 5611 5735 5678 5740 5745
subst 5611 5678 5614 5734 5746
subst 5611 5614 5615 5677 5747
subst 5610 104 17 5293 5748
subst 5608 5277 118 5283 5749
mp 5605 5606 5750
intro 5751
mp 5603 1008 5752
intro 5753
gen 5754
mp 107 1008 5755
intro 5756
dne 5757
mp 5597 1008 5758
intro 5759
gen 5760
mp 122 1008 5761
intro 5762
dne 5763
intro 5764
intro 5765
gen 5766
gen 5767
gen 5768
gen 5769
mp 136 5591 5770
intro 5771
= 119 17
imp 5773 80
all 5774
imp 5775 80
= 5701 17
spec 1462 8 1008
+ 273 18
= 5779 1
= 5779 13
+ 273 17
= 1 5782
refl 4809
law 5784
subst 5783 4809 103 1008 5785
subst 1381 103 4809 5786 1383
+ 1 5306
+ 4809 1
+ 5782 5
= 1 5790
= 5790 1
+ 5306 1
+ 17 273
+ 5794 5
= 5795 1
+ 5 2384
spec 32 118 5624
+ 17 5277
= 5799 25
= 1460 3846
spec 15 118 1008
spec 5801 1 5802
refl 5702
law 5804
subst 5800 119 2384 5803 5805
+ 5794 1
+ 17 1460
= 5807 5808
spec 5658 118 5659
spec 5809 1 5810
subst 5796 5702 5797 5806 5811
subst 5796 5797 5788 5798 5812
= 5790 13
spec 5801 5 5802
refl 5789
law 5816
subst 5814 4809 5306 5815 5817
subst 5792 5793 5788 5813 5818
subst 5791 5789 5788 5819 5817
+ 118 13
+ 273 5680
= 5822 1
+ 5 5782
= 5824 8
refl 5670
law 5826
subst 5825 4809 5306 5815 5827
all 5641
spec 34 118 1008
spec 5829 1 5830
spec 4821 5 5831
subst 5823 5670 5788 5828 5832
= 5779 1460
refl 5701
law 5835
subst 5834 8 13 5084 5836
subst 5780 5821 5788 5833 5837
subst 5780 5788 5789 5820 5838
subst 5781 4809 103 5787 5839
subst 5780 104 17 5293 5840
mp 5777 5778 5841
intro 5842
mp 1464 1008 5843
intro 5844
gen 5845
mp 107 1008 5846
intro 5847
dne 5848
mp 5776 1008 5849
intro 5850
gen 5851
mp 107 1008 5852
intro 5853
dne 5854
intro 5855
intro 5856
gen 5857
gen 5858
gen 5859
mp 117 5772 5860
intro 5861
= 4836 1
spec 97 0 1008
= 4889 1
subst 5865 5 1 1008 5070
mp 5863 5864 5866
intro 5867
intro 5868
gen 5869
gen 5870
mp 102 5862 5871
intro 5872
= 2205 175
spec 91 51 1008
= 1 6
subst 5876 175 198 4850 5026
subst 4833 198 175 5877 4830
mp 5874 5875 5878
intro 5879
gen 5880
mp 94 5873 5881
intro 5882
spec 86 1 1008
spec 3 1 1008
mp 3 5884 5885
intro 5886
gen 5887
mp 89 5883 5888
intro 5889
= 4834 1
spec 81 0 1008
mp 5891 5892 4840
intro 5893
gen 5894
mp 84 5890 5895
intro 5896
+ 103 17
* 5898 5
= 5899 1
* 1 18
* 5 5898
= 5902 1
+ 2380 61
+ 2194 5312
= 5905 1
+ 67 61
+ 139 5312
+ 139 1
= 5908 5909
spec 63 1 1008
spec 62 5 5911
refl 5907
law 5913
subst 5910 61 56 5912 5914
+ 1 5312
= 5905 5916
spec 62 17 5911
refl 5904
law 5919
subst 5917 2380 67 5918 5920
subst 5906 5907 74 5915 5921
* 5 104
+ 2194 56
= 5923 5924
spec 71 1 1008
spec 70 17 5926
spec 5925 5 5927
subst 5903 5904 74 5922 5928
* 5898 1
* 1 5898
= 5930 5931
spec 63 18 1008
spec 5932 1 5933
subst 5900 5901 74 5929 5934
gen 5935
gen 5936
gen 5937
mp 78 5897 5938
intro 5939
* 17 5050
* 17 175
+ 66 5942
= 5941 5943
imp 69 5944
all 5945
* 5 4834
* 5 0
+ 56 5948
= 5947 5949
ind 69
* 17 4836
= 5952 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5956 5957
* 17 0
= 1 5959
mul0 5
law 5961
refl 5948
law 5963
subst 5960 5948 0 5962 5964
refl 5955
law 5966
subst 5958 0 5948 5965 5967
= 1 5956
add0 56
law 5970
subst 5969 5955 56 5971 5967
subst 5954 5955 5949 5968 5972
= 5952 67
refl 5947
law 5975
subst 5974 4834 1 4840 5976
subst 5953 56 5949 5973 5977
mp 5950 5951 5978
* 103 5064
= 5980 1
* 17 9
s 18
* 103 5983
= 5984 1
+ 65 17
* 103 18
+ 5987 103
= 5988 1
+ 68 17
* 103 17
+ 5991 139
+ 5992 103
= 5993 1
+ 67 17
+ 66 5995
+ 139 103
+ 5991 5997
+ 5991 1
= 5998 5999
* 103 6
= 1 6001
mulS 17 1
law 6003
refl 5942
law 6005
subst 6002 5942 5995 6004 6006
refl 5996
law 6008
subst 6000 5995 5942 6007 6009
+ 5992 1
+ 5991 5909
= 6011 6012
* 118 103
+ 6014 5
+ 6015 1
+ 6014 8
= 6016 6017
all 6018
spec 23 66 1008
spec 6019 67 6020
spec 6013 17 6021
subst 5994 5996 5943 6010 6022
= 5988 3842
refl 5986
law 6025
subst 6024 65 68 1008 6026
subst 5989 5990 5943 6023 6027
mulS 17 8
law 6029
subst 5985 5986 5943 6028 6030
= 5980 5410
addS 5 1
law 6033
refl 5941
law 6035
subst 6032 5050 9 6034 6036
subst 5981 5982 5943 6031 6037
intro 6038
gen 6039
mp 5946 5979 6040
gen 6041
gen 6042
mp 72 5940 6043
intro 6044
* 5 175
= 6046 4412
imp 62 6047
all 6048
* 1 0
= 6050 48
ind 62
= 5948 1
* 0 5
= 1 6054
spec 49 1 1008
refl 48
law 6057
subst 6055 48 0 6056 6058
mul0 1
law 6060
subst 6053 0 48 6059 6061
mp 6051 6052 6062
* 17 6
= 6064 1
+ 56 5
+ 66 17
= 6067 1
+ 61 5
* 6 17
= 1 6070
spec 59 1 1008
spec 58 5 6072
refl 4412
law 6074
subst 6071 4412 6069 6073 6075
= 6067 42
refl 6066
law 6078
subst 6077 56 61 1008 6079
subst 6068 6069 4412 6076 6080
mulS 5 1
law 6082
subst 6065 6066 4412 6081 6083
intro 6084
gen 6085
mp 6049 6063 6086
gen 6087
mp 64 6045 6088
intro 6089
* 6 175
+ 6046 175
= 6091 6092
imp 58 6093
all 6094
+ 6050 0
= 4553 6096
ind 58
= 4557 1
+ 5948 0
= 1 6100
add0 6050
law 6102
refl 6096
law 6104
subst 6101 6096 6050 6103 6105
= 1 5948
refl 6050
law 6108
subst 6107 6050 0 6061 6109
subst 1042 6050 6096 6106 6110
subst 6099 0 6096 6111 4561
mp 6097 6098 6112
* 150 6
= 6114 1
* 150 5
+ 6116 150
= 6117 1
+ 57 6
+ 66 5
+ 6120 150
= 6121 1
+ 57 5
s 6123
+ 6120 17
s 6125
= 6126 1
+ 6066 1
s 6128
+ 6067 5
s 6130
= 6131 1
+ 6066 175
+ 6067 6
= 6134 5052
= 1 6064
refl 6046
law 6137
subst 6136 6046 6066 6083 6138
refl 6133
law 6140
subst 6135 6066 6046 6139 6141
= 1 6134
addS 6066 1
law 6144
subst 6143 6133 6129 6145 6141
subst 6132 6133 6092 6142 6146
= 6126 175
+ 6120 1
+ 5957 5
= 6149 6150
+ 5991 5
+ 6152 1
+ 5999 5
= 6153 6154
all 6155
spec 29 56 1008
spec 6156 1 6157
spec 6151 5 6158
refl 6124
law 6160
subst 6148 6123 6128 6159 6161
subst 6127 6129 6092 6147 6162
addS 57 5
law 6164
subst 6122 6124 6092 6163 6165
= 6117 5056
subst 6167 55 57 1008 4700
subst 6118 6119 6092 6166 6168
mulS 6 1
law 6170
subst 6115 4698 6092 6169 6171
intro 6172
gen 6173
mp 6095 6113 6174
gen 6175
mp 60 6090 6176
intro 6177
* 51 175
= 6179 175
imp 53 6180
all 6181
* 51 0
= 6183 0
ind 53
mul0 51
law 6186
mp 6184 6185 6187
* 51 6
= 6189 1
+ 52 51
+ 360 51
= 6192 1
+ 52 0
s 6194
+ 360 0
s 6196
= 6197 1
s 52
= 361 175
refl 6199
law 6201
subst 6200 52 1 1008 6202
= 6197 175
add0 52
law 6205
refl 6195
law 6207
subst 6204 6194 52 6206 6208
subst 6198 6199 175 6203 6209
addS 52 0
law 6211
subst 6193 6195 175 6210 6212
mulS 51 1
law 6214
subst 6190 6191 175 6213 6215
intro 6216
gen 6217
mp 6182 6188 6218
mp 54 6178 6219
intro 6220
* 0 175
= 6222 0
imp 49 6223
all 6224
* 0 0
= 6226 0
ind 49
mul0 0
law 6229
mp 6227 6228 6230
* 0 6
= 6232 1
+ 48 0
+ 6054 0
= 6235 1
add0 48
law 6237
subst 6236 48 0 1008 6238
mulS 0 1
law 6240
subst 6233 6234 0 6239 6241
intro 6242
gen 6243
mp 6225 6231 6244
mp 50 6221 6245
intro 6246
= 104 25
imp 6248 3839
= 119 8
= 118 5
imp 6250 6251
all 6252
spec 40 17 1008
spec 6253 5 6254
spec 6249 1 6255
= 126 1
= 5167 1
spec 14 5 4829
subst 6258 13 8 6259 1008
subst 6257 42 8 6260 5210
mp 36 6256 6261
intro 6262
gen 6263
gen 6264
gen 6265
mp 47 6247 6266
intro 6267
+ 17 175
= 6269 5050
imp 6270 37
imp 38 6271
all 6272
= 4836 4834
imp 6274 95
ind 38
subst 5865 4834 1 4840 1008
subst 2536 4836 1 6277 5073
intro 6278
mp 6275 6276 6279
= 5162 9
inj 25 8
law 6282
+ 103 6
= 6284 1
subst 6285 5050 9 6034 1008
= 1 6284
addS 17 1
law 6288
refl 6269
law 6290
subst 6287 6269 5162 6289 6291
subst 5165 6269 9 6286 6292
mp 6281 6283 6293
mp 36 1008 6294
intro 6295
intro 6296
gen 6297
mp 6273 6280 6298
gen 6299
gen 6300
mp 41 6268 6301
intro 6302
+ 103 18
= 6304 1
+ 5898 5
= 6306 1
+ 5680 1
+ 17 103
+ 6309 1
+ 17 104
= 6310 6311
spec 5658 17 5659
spec 6312 1 6313
= 6306 13
spec 5178 5 5179
refl 19
law 6317
subst 6315 18 5680 6316 6318
subst 6307 6308 31 6314 6319
= 1 6306
+ 5898 1
+ 103 25
= 6322 6323
= 5789 5701
all 6325
spec 23 17 1008
spec 6326 5 6327
spec 6324 1 6328
subst 6321 19 20 6329 6318
subst 6305 19 31 6320 6330
gen 6331
gen 6332
gen 6333
mp 35 6303 6334
intro 6335
+ 17 13
+ 126 17
= 1 6338
spec 6326 1 6327
spec 5657 5 6340
refl 26
law 6342
subst 6339 26 6337 6341 6343
= 6304 104
refl 20
law 6346
subst 6345 8 13 5084 6347
subst 6305 6337 26 6344 6348
subst 6307 20 26 6349 6329
gen 6350
gen 6351
gen 6352
mp 30 6336 6353
intro 6354
+ 18 175
+ 17 5050
= 6356 6357
imp 21 6358
all 6359
+ 8 0
+ 5 4834
= 6361 6362
ind 21
+ 18 0
= 6365 1
= 18 25
= 1 4836
refl 4834
law 6369
subst 6368 4834 1 4840 6370
refl 8
law 6372
subst 6367 1 4834 6371 6373
add0 8
law 6375
subst 6366 8 6362 6374 6376
mp 6363 6364 6377
+ 5898 6
= 6379 1
s 19
s 6306
= 6382 1
s 20
s 6304
= 6385 1
+ 17 9
+ 103 5983
= 6388 104
= 1 5064
subst 6390 5050 9 6034 5131
refl 6387
law 6392
subst 6389 9 5050 6391 6393
= 1 6388
addS 17 8
law 6396
subst 6395 6387 6384 6397 6393
subst 6386 6387 6357 6394 6398
= 6382 175
refl 6381
law 6401
subst 6400 19 20 1008 6402
subst 6383 6384 6357 6399 6403
addS 18 1
law 6405
subst 6380 6381 6357 6404 6406
intro 6407
gen 6408
mp 6360 6378 6409
gen 6410
gen 6411
mp 24 6355 6412
intro 6413
+ 175 5
= 5050 6415
imp 14 6416
all 6417
= 4834 2
ind 14
+ 0 5
= 1 6421
refl 2
law 6423
subst 6422 2 1 5885 6424
subst 5863 1 2 6425 4840
mp 6419 6420 6426
= 5983 1
s 13
+ 6 17
= 1 6430
spec 11 1 1008
spec 10 5 6432
refl 6415
law 6434
subst 6431 6415 6429 6433 6435
= 5983 175
refl 9
law 6438
subst 6437 8 13 1008 6439
subst 6428 6429 6415 6436 6440
subst 5065 9 6415 6441 6034
intro 6442
gen 6443
mp 6418 6427 6444
gen 6445
mp 16 6414 6446
intro 6447
+ 6 175
s 5050
= 6449 6450
imp 10 6451
all 6452
+ 175 0
= 6454 4835
ind 10
+ 6 0
= 6457 1
subst 5003 1 4834 6371 5026
add0 175
law 6460
subst 6458 175 4835 6459 6461
mp 6455 6456 6462
+ 150 6
= 6464 1
s 7
s 5066
= 6467 1
s 9
s 5983
= 6470 175
refl 6469
law 6472
subst 6471 9 5050 6391 6473
= 6467 175
refl 6466
law 6476
subst 6475 7 9 1008 6477
subst 6468 6469 6450 6474 6478
addS 6 1
law 6480
subst 6465 6466 6450 6479 6481
intro 6482
gen 6483
mp 6453 6463 6484
gen 6485
mp 12 6448 6486
intro 6487
+ 0 175
= 6489 175
imp 3 6490
all 6491
+ 0 0
= 6493 0
ind 3
add0 0
law 6496
mp 6494 6495 6497
+ 0 6
= 6499 1
s 2
s 6421
= 6502 175
refl 6501
law 6504
subst 6503 2 1 1008 6505
addS 0 1
law 6507
subst 6500 6501 175 6506 6508
intro 6509
gen 6510
mp 6492 6498 6511
mp 4 6488 6512"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) :=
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
