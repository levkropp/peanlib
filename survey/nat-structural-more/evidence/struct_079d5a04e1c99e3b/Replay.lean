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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n7
v n3
+ 19 20
v n8
= 21 22
s 11
s 24
+ 25 2
v n1
* 24 27
s 28
= 26 29
imp 30 6
all 31
imp 32 6
* 2 29
+ 34 24
= 10 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 10
+ 43 2
v n13
= 44 45
imp 46 6
all 47
imp 48 6
s 27
+ 50 2
* 43 20
s 52
= 51 53
imp 54 6
all 55
imp 56 6
* 2 53
+ 58 27
= 4 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 57 64
imp 65 6
* 43 27
s 67
+ 68 2
s 43
* 70 20
s 71
= 69 72
imp 73 6
all 74
imp 75 6
* 2 72
+ 77 67
= 4 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
imp 66 85
imp 49 86
all 87
all 88
v n11
s 90
* 91 27
s 92
= 3 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 0
= 10 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 89 107
imp 108 6
imp 109 6
imp 42 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
v n12
= 44 119
imp 120 6
all 121
imp 122 6
imp 123 86
all 124
all 125
s 4
+ 127 2
v n10
s 129
* 130 27
s 131
= 128 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 4
= 10 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 126 146
imp 147 6
imp 148 6
imp 42 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
= 44 22
imp 158 6
all 159
imp 160 6
imp 161 86
all 162
all 163
s 20
+ 165 2
v n6
s 167
* 168 27
s 169
= 166 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 20
= 10 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 164 184
imp 185 6
imp 186 6
imp 42 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 27 2
* 196 167
= 197 10
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 118 205
imp 206 6
imp 207 6
imp 23 208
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
+ 0 24
= 14 227
imp 228 6
all 229
imp 230 6
+ 20 27
+ 4 24
= 232 233
imp 231 234
+ 227 2
= 236 4
imp 237 6
all 238
imp 239 6
= 27 11
imp 240 241
imp 242 6
imp 235 243
imp 244 6
* 27 167
s 246
+ 247 2
= 248 72
imp 249 6
all 250
imp 251 6
+ 77 246
= 4 253
imp 254 6
all 255
imp 256 6
imp 257 6
imp 252 258
imp 259 6
imp 66 260
imp 161 261
all 262
all 263
imp 264 184
imp 265 6
imp 266 6
imp 42 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
+ 20 2
= 276 27
imp 277 6
all 278
imp 279 6
imp 275 280
imp 245 281
imp 226 282
all 283
all 284
all 285
all 286
all 287"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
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
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 7 0
imp 1446 89
all 1447
imp 1448 89
= 51 0
imp 1449 1450
+ 0 112
= 1452 127
= 169 798
imp 1454 89
all 1455
imp 1456 89
imp 1457 297
all 1458
all 1459
* 1022 5
s 1461
= 1046 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 446
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 258 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 637 245
imp 1488 89
all 1489
imp 1490 89
+ 250 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 300 1500
imp 1501 89
imp 1502 89
imp 258 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
* 59 51
= 1512 17
imp 1513 89
imp 1146 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1487 1520
imp 1521 89
imp 1522 89
imp 1453 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 97 1537
imp 1538 89
imp 1451 1539
imp 1540 89
all 1541
* 5 590
s 1543
+ 1544 1
= 1545 283
imp 1546 89
all 1547
imp 1548 89
+ 288 1543
= 127 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 277 1557
imp 262 1558
all 1559
all 1560
imp 1561 906
imp 1562 89
imp 1563 89
imp 258 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 918
all 1573
all 1574
* 5 597
s 1576
+ 1577 1
= 1578 283
imp 1579 89
all 1580
imp 1581 89
+ 288 1576
= 127 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1582 1588
imp 1589 89
imp 277 1590
imp 852 1591
all 1592
all 1593
imp 1594 933
imp 1595 89
imp 1596 89
imp 258 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
* 5 765
s 1606
+ 1607 1
= 1608 283
imp 1609 89
all 1610
imp 1611 89
+ 288 1606
= 127 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 277 1620
imp 948 1621
all 1622
all 1623
imp 1624 967
imp 1625 89
imp 1626 89
imp 258 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
* 1 112
= 5 1636
imp 1637 89
imp 1635 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1605 1643
all 1644
all 1645
all 1646
= 0 0
imp 186 1648
+ 127 112
= 1650 446
= 1046 1224
imp 1652 89
all 1653
imp 1654 89
+ 1229 446
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1655 1661
imp 1662 89
imp 1663 89
imp 1221 1664
imp 1665 89
imp 1666 89
imp 258 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 637 1462
imp 1676 89
all 1677
imp 1678 89
+ 1467 127
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1687 89
imp 1460 1688
imp 1689 89
imp 1690 89
imp 258 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
* 59 0
= 1700 17
imp 1701 89
imp 1146 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 1707 89
imp 1675 1708
imp 1709 89
imp 1710 89
imp 1651 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 204 1725
imp 1726 89
imp 1649 1727
imp 1728 89
imp 186 1729
all 1730
all 1731
+ 380 17
= 1733 127
= 1046 127
imp 1735 89
all 1736
imp 1737 89
imp 1738 1306
= 128 446
imp 1740 89
all 1741
imp 1742 89
+ 597 112
= 1744 765
= 169 1047
imp 1746 89
all 1747
imp 1748 89
imp 1749 297
all 1750
all 1751
s 1179
* 1753 5
s 1754
= 1046 1755
imp 1756 89
all 1757
imp 1758 89
* 1 1755
+ 1760 446
= 17 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1759 1766
imp 1767 89
imp 1768 89
imp 1752 1769
imp 1770 89
imp 1771 89
imp 258 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
= 637 1323
imp 1781 89
all 1782
imp 1783 89
+ 1328 127
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1792 89
imp 1320 1793
imp 1794 89
imp 1795 89
imp 258 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 1378
imp 1805 89
imp 1806 89
imp 1780 1807
imp 1808 89
imp 1809 89
imp 1745 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1743 1824
imp 1825 89
imp 1739 1826
imp 1827 89
= 1046 636
imp 1829 89
all 1830
imp 1831 89
imp 1832 191
= 637 446
imp 1834 89
all 1835
imp 1836 89
+ 1022 112
= 1838 765
= 169 1085
imp 1840 89
all 1841
imp 1842 89
imp 1843 297
all 1844
all 1845
s 1321
* 1847 5
s 1848
= 637 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 127
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1846 1863
imp 1864 89
imp 1865 89
imp 258 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 1272
imp 1875 89
imp 1876 89
imp 1780 1877
imp 1878 89
imp 1879 89
imp 1839 1880
imp 1881 89
imp 1882 89
all 1883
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
imp 1837 1894
imp 1895 89
imp 1833 1896
imp 1897 89
s 638
+ 1899 1
= 1900 636
imp 1901 89
all 1902
imp 1903 89
imp 1904 216
= 1838 1222
= 169 1048
imp 1907 89
all 1908
imp 1909 89
imp 1910 297
all 1911
all 1912
s 1753
* 1914 5
s 1915
= 1046 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 446
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
imp 1913 1930
imp 1931 89
imp 1932 89
imp 258 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
+ 446 127
* 59 1942
= 1943 17
imp 1944 89
imp 1146 1945
imp 1946 89
imp 1947 89
imp 1874 1948
imp 1949 89
imp 1950 89
imp 1941 1951
imp 1952 89
imp 1953 89
imp 1906 1954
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
imp 642 1968
imp 1969 89
imp 1905 1970
imp 1971 89
imp 1898 1972
imp 1828 1973
imp 1734 1974
all 1975
all 1976
all 1977
all 1978
all 1979
imp 180 1450
= 1650 127
imp 1699 1517
imp 1983 89
imp 1984 89
imp 1487 1985
imp 1986 89
imp 1987 89
imp 1982 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 92 2002
imp 2003 89
imp 1981 2004
imp 2005 89
all 2006
= 637 380
imp 2008 89
all 2009
imp 2010 89
imp 2011 191
= 740 127
imp 2013 89
all 2014
imp 2015 89
+ 848 112
= 2017 597
= 169 1753
imp 2019 89
all 2020
imp 2021 89
imp 2022 297
all 2023
all 2024
s 1187
* 2026 5
s 2027
= 637 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 127
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
imp 2041 89
imp 2025 2042
imp 2043 89
imp 2044 89
imp 258 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 1272
imp 2054 89
imp 2055 89
imp 1348 2056
imp 2057 89
imp 2058 89
imp 2018 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 2073
imp 2074 89
imp 2012 2075
imp 2076 89
+ 859 1
= 2078 380
imp 2079 89
all 2080
imp 2081 89
imp 2082 216
= 740 636
imp 2084 89
all 2085
imp 2086 89
= 2017 1022
= 1046 1849
imp 2089 89
all 2090
imp 2091 89
+ 1854 446
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 89
imp 1846 2101
imp 2102 89
imp 2103 89
imp 258 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2053 1948
imp 2113 89
imp 2114 89
imp 2112 2115
imp 2116 89
imp 2117 89
imp 2088 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2087 2132
imp 2133 89
imp 2083 2134
imp 2135 89
imp 2077 2136
imp 1402 2137
all 2138
all 2139
all 2140
all 2141
imp 1296 89
all 2143
imp 2144 89
all 2145
all 2146
s 146
+ 2148 1
= 2149 148
imp 2150 89
all 2151
imp 2152 89
imp 108 2153
imp 322 2154
imp 1305 2155
all 2156
all 2157
all 2158
all 2159
imp 2082 191
imp 2112 2056
imp 2162 89
imp 2163 89
imp 2088 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2087 2178
imp 2179 89
imp 2161 2180
imp 2181 89
* 380 5
* 1 168
= 2183 2184
imp 2182 2185
imp 1402 2186
all 2187
all 2188
all 2189
all 2190
s 1650
+ 2192 1
= 2193 112
imp 2194 89
all 2195
imp 2196 89
imp 2197 1306
= 113 1650
imp 2199 89
all 2200
imp 2201 89
+ 597 590
= 1312 2203
+ 1084 1179
= 169 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 297
all 2210
all 2211
+ 1036 798
s 2213
* 2214 5
s 2215
= 1046 2216
imp 2217 89
all 2218
imp 2219 89
* 1 2216
+ 2221 446
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2220 2227
imp 2228 89
imp 2229 89
imp 2212 2230
imp 2231 89
imp 2232 89
imp 258 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 1381
imp 2242 89
imp 2243 89
imp 2204 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2202 2258
imp 2259 89
imp 2198 2260
imp 2261 89
+ 765 51
* 5 2263
s 2264
+ 2265 1
= 2266 283
imp 2267 89
all 2268
imp 2269 89
+ 288 2264
= 127 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 277 2278
imp 948 2279
all 2280
all 2281
imp 2282 967
imp 2283 89
imp 2284 89
imp 258 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 108
imp 2262 2294
all 2295
all 2296
all 2297
all 2298
= 18 112
imp 1311 2300
imp 132 1306
imp 2302 89
imp 2301 2303
imp 2304 89
imp 1311 454
imp 132 191
imp 2307 89
imp 2306 2308
imp 2309 89
imp 2310 104
imp 2305 2311
all 2312
all 2313
all 2314
all 2315
imp 457 201
imp 117 191
imp 2318 89
imp 2317 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
imp 201 2321
all 2327
all 2328
all 2329
imp 1738 89
hyp
+ 848 1
= 2333 5
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
= 8 590
imp 2339 89
all 2340
imp 2341 89
imp 2338 2342
spec 240 127 2332
spec 2343 112 2344
mp 2331 2345 2332
= 128 17
imp 2347 89
all 2348
imp 2349 89
+ 446 51
* 5 2351
s 2352
+ 2353 1
= 2354 283
imp 2355 89
all 2356
imp 2357 89
+ 288 2352
= 127 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 277 2366
imp 1457 2367
all 2368
all 2369
imp 2370 1688
imp 2371 89
imp 2372 89
imp 258 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
+ 5 446
s 2382
+ 2383 1
= 2384 446
imp 2385 89
all 2386
imp 2387 89
= 112 0
imp 2388 2389
+ 446 1
= 2391 2382
imp 2392 89
all 2393
imp 2394 89
+ 765 112
+ 127 765
= 2396 2397
+ 798 1047
= 169 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 297
all 2404
all 2405
+ 597 1179
s 2407
* 2408 5
s 2409
= 1046 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 446
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
imp 2423 89
imp 2406 2424
imp 2425 89
imp 2426 89
imp 258 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 637 1755
imp 2436 89
all 2437
imp 2438 89
+ 1760 127
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 89
imp 1752 2448
imp 2449 89
imp 2450 89
imp 258 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
* 59 597
= 2460 17
imp 2461 89
imp 1146 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 2467 89
imp 2435 2468
imp 2469 89
imp 2470 89
imp 2398 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2395 2485
imp 2486 89
imp 2390 2487
imp 2488 89
+ 17 590
s 2490
+ 2491 1
= 2492 590
imp 2493 89
all 2494
imp 2495 89
imp 2496 1028
= 1030 2490
imp 2498 89
all 2499
imp 2500 89
+ 446 798
= 1035 2502
+ 1036 1076
= 169 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 297
all 2509
all 2510
+ 765 1084
s 2512
* 2513 5
s 2514
= 1046 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 446
= 17 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
imp 2528 89
imp 2511 2529
imp 2530 89
imp 2531 89
imp 258 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 1155
imp 2541 89
imp 2542 89
imp 2503 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2501 2557
imp 2558 89
imp 2497 2559
imp 2560 89
+ 590 51
* 5 2562
s 2563
+ 2564 1
= 2565 283
imp 2566 89
all 2567
imp 2568 89
+ 288 2563
= 127 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 277 2577
imp 1218 2578
all 2579
all 2580
= 740 1224
imp 2582 89
all 2583
imp 2584 89
+ 1229 112
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 89
imp 2581 2594
imp 2595 89
imp 2596 89
imp 258 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
= 2391 5
imp 2606 89
all 2607
imp 2608 89
imp 2605 2609
imp 2561 2610
+ 112 597
s 2612
+ 2613 1
= 2614 597
imp 2615 89
all 2616
imp 2617 89
imp 2618 1306
+ 597 1
= 2620 2612
imp 2621 89
all 2622
imp 2623 89
+ 1036 112
+ 590 1036
= 2625 2626
+ 1179 1038
= 169 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 297
all 2633
all 2634
s 2399
* 2636 5
s 2637
= 1046 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 446
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
imp 2651 89
imp 2635 2652
imp 2653 89
imp 2654 89
imp 258 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
= 637 1050
imp 2664 89
all 2665
imp 2666 89
+ 1055 127
= 17 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 2675 89
imp 1045 2676
imp 2677 89
imp 2678 89
imp 258 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 1378
imp 2688 89
imp 2689 89
imp 2663 2690
imp 2691 89
imp 2692 89
imp 2627 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2624 2707
imp 2708 89
imp 2619 2709
imp 2710 89
+ 597 51
* 5 2712
s 2713
+ 2714 1
= 2715 283
imp 2716 89
all 2717
imp 2718 89
+ 288 2713
= 127 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2719 2725
imp 2726 89
imp 277 2727
imp 1183 2728
all 2729
all 2730
= 740 1189
imp 2732 89
all 2733
imp 2734 89
+ 1194 112
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 2743 89
imp 2731 2744
imp 2745 89
imp 2746 89
imp 258 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 108
imp 2711 2756
all 2757
spec 2298 1 2332
spec 2297 127 2759
spec 2758 112 2760
spec 2611 5 2761
= 7 590
imp 2763 89
all 2764
imp 2765 89
imp 2766 1028
= 1030 5
imp 2768 89
all 2769
imp 2770 89
= 1035 127
imp 1487 1155
imp 2773 89
imp 2774 89
imp 2772 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2771 2789
imp 2790 89
imp 2767 2791
imp 2792 89
+ 1 127
= 590 1
+ 1 446
= 2391 2796
spec 15 127 2332
spec 2797 1 2798
= 1 553
refl 128
law 2801
subst 2800 128 446 2332 2802
subst 2795 128 2794 2799 2803
subst 2793 446 2794 2804 2332
mp 2489 2762 2805
* 5 446
s 2807
+ 2808 1
= 2809 283
imp 2810 89
all 2811
imp 2812 89
+ 288 2807
= 127 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
imp 277 2821
imp 1218 2822
all 2823
all 2824
imp 2825 1664
imp 2826 89
imp 2827 89
imp 258 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
+ 1 51
= 2391 2562
imp 2838 89
all 2839
imp 2840 89
+ 127 2837
= 2842 2351
imp 2841 2843
+ 2562 1
= 2845 446
imp 2846 89
all 2847
imp 2848 89
= 2837 0
imp 2849 2850
imp 2851 89
imp 2844 2852
imp 2853 89
= 133 2351
imp 2841 2855
= 17 0
imp 2849 2857
imp 2858 89
imp 2856 2859
imp 2860 89
= 1030 2712
imp 2862 89
all 2863
imp 2864 89
= 1177 2562
imp 2865 2866
+ 2712 1
= 2868 590
imp 2869 89
all 2870
imp 2871 89
imp 2872 2389
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2865 2838
imp 2872 191
imp 2878 89
imp 2877 2879
imp 2880 89
= 112 1
imp 2881 2882
imp 2876 2883
= 2620 2263
imp 2885 89
all 2886
imp 2887 89
+ 590 5
= 2889 2712
imp 2888 2890
+ 2263 1
= 2892 597
imp 2893 89
all 2894
imp 2895 89
imp 2896 1306
imp 2897 89
imp 2891 2898
imp 2899 89
imp 2888 2862
imp 2896 191
imp 2902 89
imp 2901 2903
imp 2904 89
imp 2905 104
imp 2900 2906
all 2907
+ 798 51
= 113 2909
imp 2910 89
all 2911
imp 2912 89
= 18 2263
imp 2913 2914
+ 2909 1
= 2916 112
imp 2917 89
all 2918
imp 2919 89
imp 2920 1306
imp 2921 89
imp 2915 2922
imp 2923 89
= 25 2263
imp 2913 2925
imp 2920 191
imp 2927 89
imp 2926 2928
imp 2929 89
imp 2930 104
imp 2924 2931
all 2932
all 2933
spec 2315 2351 2332
spec 2934 127 2935
spec 2908 17 2936
spec 2884 2837 2937
mp 2861 2938 2332
imp 2838 2881
= 8 2712
imp 2925 89
all 2942
imp 2943 89
imp 2944 2941
= 2892 17
imp 2946 89
all 2947
imp 2948 89
imp 2949 191
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2941 2953
all 2954
spec 2329 2351 2332
spec 2955 127 2956
spec 2940 2837 2957
+ 5 51
+ 446 2959
= 2960 2837
= 1 590
refl 446
law 2963
subst 2962 446 128 2803 2964
= 2960 1
+ 51 2794
+ 128 51
+ 553 51
= 1 2969
= 2969 1
+ 2794 51
+ 2382 51
= 2973 1
+ 51 127
+ 1 2975
+ 5 313
+ 51 8
= 2977 2978
spec 34 1 2332
spec 33 51 2980
spec 2979 127 2981
+ 127 51
+ 1 2983
+ 5 2351
= 2985 8
spec 2797 51 2798
refl 2984
law 2988
subst 2986 2983 2975 2987 2989
+ 2382 1
+ 5 2391
= 2991 2992
spec 23 1 2332
spec 22 127 2994
spec 2993 51 2995
subst 2974 2984 2976 2990 2996
subst 2974 2976 2967 2982 2997
= 2969 2837
refl 2968
law 3000
subst 2999 128 2794 2799 3001
subst 2971 2972 2967 2998 3002
subst 2970 2968 2967 3003 3001
+ 127 313
+ 51 5
+ 446 3006
= 3007 1
+ 51 128
+ 51 553
= 3010 313
refl 3009
law 3012
subst 3011 128 2794 2799 3013
+ 446 313
+ 51 2391
= 3015 3016
+ 590 8
+ 5 1030
= 3018 3019
all 3020
spec 34 127 2332
spec 3021 51 3022
spec 3017 1 3023
subst 3008 3009 2967 3014 3024
= 2960 2391
spec 15 1 2332
spec 14 51 3027
refl 2842
law 3029
subst 3026 2837 313 3028 3030
subst 2966 3005 2967 3025 3031
subst 2966 2967 2968 3004 3032
subst 2961 128 446 2965 3033
mp 2843 2958 3034
mp 2854 2939 3035
subst 2836 17 2837 3036 2332
mp 2381 2806 3037
mp 2350 2332 3038
intro 3039
gen 3040
mp 1742 2346 3041
intro 3042
dne 3043
mp 121 2332 3044
intro 3045
= 1 112
imp 1738 2857
* 59 590
= 3049 17
imp 3050 89
imp 1146 3051
imp 3052 89
imp 3053 89
imp 1804 3054
imp 3055 89
imp 3056 89
imp 1780 3057
imp 3058 89
imp 3059 89
imp 1745 3060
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
imp 3071 89
all 3072
imp 3073 89
imp 1743 3074
imp 3075 89
imp 3048 3076
imp 3077 89
= 2333 446
imp 3079 89
all 3080
imp 3081 89
imp 3082 191
= 2391 590
imp 3084 89
all 3085
imp 3086 89
= 2396 798
= 1046 1087
imp 3089 89
all 3090
imp 3091 89
+ 1092 446
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 1083 3101
imp 3102 89
imp 3103 89
imp 258 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 2459 1272
imp 3113 89
imp 3114 89
imp 3112 3115
imp 3116 89
imp 3117 89
imp 3088 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3087 3132
imp 3133 89
imp 3083 3134
imp 3135 89
imp 3136 191
imp 3082 3137
= 1023 17
imp 3139 89
all 3140
imp 3141 89
imp 3142 191
= 25 597
imp 3144 89
all 3145
imp 3146 89
= 1177 1036
imp 1075 1275
imp 3149 89
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
all 3154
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
imp 3147 3165
imp 3166 89
imp 3143 3167
imp 3168 89
imp 3169 191
imp 3142 3170
all 3171
spec 1300 127 2332
spec 3172 112 3173
spec 3138 17 3174
mp 1738 3175 2332
mp 3078 3176 2332
refl 17
law 3178
subst 3047 17 0 3177 3179
spec 97 1 2332
subst 204 0 17 3180 3181
mp 121 2332 3182
intro 3183
mp 2331 3046 3184
intro 3185
dne 3186
intro 3187
intro 3188
intro 3189
gen 3190
gen 3191
gen 3192
gen 3193
gen 3194
intro 3195
imp 2310 89
all 3197
= 25 446
imp 3199 89
all 3200
imp 3201 89
imp 3202 442
= 2391 17
imp 3204 89
all 3205
imp 3206 89
imp 3207 191
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
spec 2325 17 2332
spec 3214 5 3215
imp 1743 1308
= 2391 127
imp 3218 89
all 3219
imp 3220 89
imp 3221 191
imp 3222 89
imp 3217 3223
imp 3224 89
= 25 18
= 13 42
= 5 17
imp 3227 3228
spec 46 1 2332
spec 45 5 3230
spec 3229 17 3231
= 135 1
+ 112 17
= 1 3234
refl 18
law 3236
subst 3235 18 112 2332 3237
mp 2306 2332 2332
intro 3239
intro 3240
mp 2309 2332 3241
intro 3242
dne 3243
spec 1309 5 2332
mp 2300 3245 2332
intro 3246
mp 1311 3244 3247
subst 3233 112 18 3238 3248
mp 3226 3232 3249
subst 3225 1 5 3250 2332
mp 2305 2332 3251
intro 3252
gen 3253
mp 3198 3216 3254
intro 3255
dne 3256
intro 3257
gen 3258
gen 3259
gen 3260
mp 2330 3196 3261
intro 3262
imp 369 361
spec 206 5 2332
spec 3264 1 3265
mp 200 3266 2332
imp 3198 89
spec 3197 1 2332
intro 2332
mp 2317 2332 3270
mp 117 2332 2332
intro 3272
dne 3273
intro 3274
mp 2318 3271 3275
intro 3276
mp 2321 3269 3277
intro 3278
mp 3268 2332 3279
intro 3280
gen 3281
mp 203 3267 3282
intro 3283
dne 3284
mp 2324 2332 3285
intro 3286
+ 1 0
= 3288 5
imp 204 3289
imp 108 1648
imp 3291 89
imp 3290 3292
imp 3293 89
spec 2322 0 2332
+ 5 0
= 3296 1
spec 214 1 2332
spec 213 5 3298
mp 204 3299 2332
mp 108 3300 2332
add0 1
law 3302
subst 3297 1 5 3301 3303
intro 3304
mp 3290 2332 3305
refl 0
law 3307
intro 3308
mp 3291 3306 3309
intro 3310
mp 3294 3295 3311
intro 3312
mp 2324 2332 3313
intro 3314
mp 200 3287 3315
intro 3316
dne 3317
gen 3318
gen 3319
mp 2326 3263 3320
intro 3321
imp 132 89
= 18 25
+ 1 112
= 3325 13
= 112 5
imp 3326 3327
all 3328
spec 46 5 2332
spec 3329 1 3330
spec 44 17 3331
= 3234 1
= 1 135
imp 2609 89
= 8 446
imp 3336 89
all 3337
imp 3338 89
imp 3335 3339
spec 206 112 2332
spec 3340 17 3341
mp 3323 3342 2332
mp 1311 3244 3343
refl 25
law 3345
subst 3334 25 112 3344 3346
mp 2301 2332 2332
intro 3348
intro 3349
mp 2304 2332 3350
intro 3351
dne 3352
mp 1311 3353 3343
subst 3333 112 25 3347 3354
mp 3324 3332 3355
mp 104 2332 3356
intro 3357
= 17 1
= 1 5
mp 2307 2332 2332
intro 3361
intro 3362
mp 2309 2332 3363
intro 3364
dne 3365
mp 132 3366 2332
refl 1
law 3368
subst 3360 1 0 3367 3369
mp 2302 2332 2332
intro 3371
intro 3372
mp 2304 2332 3373
intro 3374
dne 3375
mp 132 3376 2332
subst 3359 0 1 3370 3377
mp 104 2332 3378
intro 3379
mp 3323 3358 3380
intro 3381
dne 3382
intro 3383
intro 3384
gen 3385
gen 3386
gen 3387
gen 3388
mp 2316 3322 3389
intro 3390
s 1942
+ 3392 1
= 3393 127
imp 3394 89
all 3395
imp 3396 89
imp 3397 2857
= 128 1942
imp 3399 89
all 3400
imp 3401 89
+ 765 597
= 1744 3403
+ 1047 1084
= 169 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 297
all 3410
all 3411
+ 1179 1036
s 3413
* 3414 5
s 3415
= 1046 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 446
= 17 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
imp 3429 89
imp 3412 3430
imp 3431 89
imp 3432 89
imp 258 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 3057
imp 3442 89
imp 3443 89
imp 3404 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3402 3458
imp 3459 89
imp 3398 3460
imp 3461 89
* 5 2909
s 3463
+ 3464 1
= 3465 283
imp 3466 89
all 3467
imp 3468 89
+ 288 3463
= 127 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 277 3477
imp 1116 3478
all 3479
all 3480
imp 3481 1135
imp 3482 89
imp 3483 89
imp 258 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 121
imp 3462 3493
+ 590 446
s 3495
+ 3496 1
= 3497 446
imp 3498 89
all 3499
imp 3500 89
imp 3501 1306
= 2391 3495
imp 3503 89
all 3504
imp 3505 89
+ 798 765
= 2396 3507
+ 1076 1047
= 169 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 297
all 3514
all 3515
s 2205
* 3517 5
s 3518
= 1046 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 446
= 17 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
imp 3532 89
imp 3516 3533
imp 3534 89
imp 3535 89
imp 258 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 2459 1378
imp 3545 89
imp 3546 89
imp 3544 3547
imp 3548 89
imp 3549 89
imp 3508 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3506 3564
imp 3565 89
imp 3502 3566
imp 3567 89
+ 1036 51
* 5 3569
s 3570
+ 3571 1
= 3572 283
imp 3573 89
all 3574
imp 3575 89
+ 288 3570
= 127 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 277 3584
imp 1457 3585
all 3586
all 3587
= 740 1462
imp 3589 89
all 3590
imp 3591 89
+ 1467 112
= 17 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3592 3598
imp 3599 89
imp 3600 89
imp 3588 3601
imp 3602 89
imp 3603 89
imp 258 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 108
imp 3568 3613
all 3614
s 1744
+ 3616 1
= 3617 112
imp 3618 89
all 3619
imp 3620 89
imp 3621 1306
= 113 1744
imp 3623 89
all 3624
imp 3625 89
+ 1036 590
= 1312 3627
+ 1038 1179
= 169 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 297
all 3634
all 3635
+ 1047 798
s 3637
* 3638 5
s 3639
= 1046 3640
imp 3641 89
all 3642
imp 3643 89
* 1 3640
+ 3645 446
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3644 3651
imp 3652 89
imp 3653 89
imp 3636 3654
imp 3655 89
imp 3656 89
imp 258 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 1381
imp 3666 89
imp 3667 89
imp 3628 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3626 3682
imp 3683 89
imp 3622 3684
imp 3685 89
+ 1179 51
* 5 3687
s 3688
+ 3689 1
= 3690 283
imp 3691 89
all 3692
imp 3693 89
+ 288 3688
= 127 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 277 3702
imp 948 3703
all 3704
all 3705
imp 3706 967
imp 3707 89
imp 3708 89
imp 258 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 108
imp 3686 3718
all 3719
all 3720
spec 2298 112 2332
spec 3721 17 3722
spec 3615 5 3723
spec 3494 1 3724
mp 2262 3725 2332
mp 2293 3726 2332
intro 3727
intro 3728
gen 3729
gen 3730
gen 3731
gen 3732
mp 2299 3391 3733
intro 3734
+ 127 380
s 3736
+ 3737 1
= 3738 380
imp 3739 89
all 3740
imp 3741 89
imp 3742 1306
= 740 3736
imp 3744 89
all 3745
imp 3746 89
+ 597 848
= 2017 3748
+ 1084 1753
= 169 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 297
all 3755
all 3756
+ 1036 1187
s 3758
* 3759 5
s 3760
= 1046 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 446
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
imp 3774 89
imp 3757 3775
imp 3776 89
imp 3777 89
imp 258 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 2053 1378
imp 3787 89
imp 3788 89
imp 3786 3789
imp 3790 89
imp 3791 89
imp 3749 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3747 3806
imp 3807 89
imp 3743 3808
imp 3809 89
= 169 1022
imp 3811 89
all 3812
imp 3813 89
imp 3814 2279
all 3815
all 3816
* 1899 5
s 3818
= 740 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 112
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
imp 3832 89
imp 3817 3833
imp 3834 89
imp 3835 89
imp 258 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 108
imp 3810 3845
all 3846
all 3847
imp 2297 3848
all 3849
+ 112 0
s 3851
+ 3852 1
= 3853 0
imp 3854 89
all 3855
imp 3856 89
imp 3857 1306
= 2 3851
imp 3859 89
all 3860
imp 3861 89
+ 590 0
= 1452 3863
+ 1179 0
= 169 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 297
all 3870
all 3871
+ 798 0
s 3873
* 3874 5
s 3875
= 1046 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 446
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3872 3890
imp 3891 89
imp 3892 89
imp 258 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 1511 1378
imp 3902 89
imp 3903 89
imp 3901 3904
imp 3905 89
imp 3906 89
imp 3864 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3862 3921
imp 3922 89
imp 3858 3923
imp 3924 89
imp 262 2728
all 3926
all 3927
imp 3928 906
imp 3929 89
imp 3930 89
imp 258 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 108
imp 3925 3940
all 3941
all 3942
ind 2297
= 1 17
imp 3857 1450
imp 3901 1520
imp 3947 89
imp 3948 89
imp 3864 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3862 3963
imp 3964 89
imp 3946 3965
imp 3966 89
+ 127 0
s 3968
+ 3969 1
= 3970 0
imp 3971 89
all 3972
imp 3973 89
imp 3974 2857
= 2 3968
imp 3976 89
all 3977
imp 3978 89
+ 597 0
= 1452 3980
+ 1084 0
= 169 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 297
all 3987
all 3988
+ 1036 0
s 3990
* 3991 5
s 3992
= 1046 3993
imp 3994 89
all 3995
imp 3996 89
* 1 3993
+ 3998 446
= 17 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3997 4004
imp 4005 89
imp 4006 89
imp 3989 4007
imp 4008 89
imp 4009 89
imp 258 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 1511 3054
imp 4019 89
imp 4020 89
imp 4018 4021
imp 4022 89
imp 4023 89
imp 3981 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 3979 4038
imp 4039 89
imp 3975 4040
imp 4041 89
imp 3974 191
imp 1511 1272
imp 4044 89
imp 4045 89
imp 4018 4046
imp 4047 89
imp 4048 89
imp 3981 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 3979 4063
imp 4064 89
imp 4043 4065
imp 4066 89
imp 4067 3359
imp 4042 4068
+ 446 0
s 4070
+ 4071 1
= 4072 0
imp 4073 89
all 4074
imp 4075 89
imp 4076 1306
= 2 4070
imp 4078 89
all 4079
imp 4080 89
+ 765 0
= 1452 4082
+ 1047 0
= 169 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 297
all 4089
all 4090
s 3865
* 4092 5
s 4093
= 1046 4094
imp 4095 89
all 4096
imp 4097 89
* 1 4094
+ 4099 446
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
imp 4107 89
imp 4091 4108
imp 4109 89
imp 4110 89
imp 258 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 3904
imp 4120 89
imp 4121 89
imp 4083 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4081 4136
imp 4137 89
imp 4077 4138
imp 4139 89
imp 4076 191
imp 4119 4046
imp 4142 89
imp 4143 89
imp 4083 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4081 4158
imp 4159 89
imp 4141 4160
imp 4161 89
imp 4162 104
imp 4140 4163
all 4164
s 3863
+ 4166 1
= 4167 112
imp 4168 89
all 4169
imp 4170 89
imp 4171 1306
= 113 3863
imp 4173 89
all 4174
imp 4175 89
= 1312 3873
+ 1076 0
= 169 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 297
all 4183
all 4184
s 3982
* 4186 5
s 4187
= 1046 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 446
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
imp 4201 89
imp 4185 4202
imp 4203 89
imp 4204 89
imp 258 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 1381
imp 4214 89
imp 4215 89
imp 4177 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4176 4230
imp 4231 89
imp 4172 4232
imp 4233 89
imp 4171 191
imp 4213 1406
imp 4236 89
imp 4237 89
imp 4177 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4176 4252
imp 4253 89
imp 4235 4254
imp 4255 89
imp 4256 104
imp 4234 4257
all 4258
all 4259
+ 17 0
spec 1432 4261 2332
spec 4260 0 4262
spec 4165 5 4263
spec 4069 51 4264
mp 3925 4265 2332
spec 1541 4261 2332
mp 3967 4266 4267
refl 5
law 4269
subst 3945 5 51 4268 4270
= 51 1
imp 4272 326
spec 110 51 2332
spec 4273 1 4274
imp 262 2279
all 4276
all 4277
imp 4278 906
imp 4279 89
imp 4280 89
imp 258 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 918
+ 17 51
spec 1574 4291 2332
spec 4290 1 4292
mp 3939 4293 2332
subst 3360 1 51 4294 3369
mp 4272 4275 4295
subst 204 51 5 4271 4296
intro 4297
intro 4298
gen 4299
gen 4300
mp 3943 3944 4301
* 1 2983
= 5 4303
imp 4304 89
imp 3492 4305
imp 4306 89
imp 4307 89
all 4308
= 169 1222
imp 4310 89
all 4311
imp 4312 89
imp 4313 3478
all 4314
all 4315
s 848
* 4317 5
s 4318
= 740 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 112
= 17 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4332 89
imp 4316 4333
imp 4334 89
imp 4335 89
imp 258 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
* 1 2351
= 5 4345
imp 4346 89
imp 3612 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4344 4352
imp 852 3585
all 4354
all 4355
imp 4356 933
imp 4357 89
imp 4358 89
imp 258 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
* 1 2562
= 5 4368
imp 4369 89
imp 3717 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4367 4375
all 4376
+ 112 51
spec 1646 4378 2332
spec 4377 17 4379
spec 4353 1 4380
mp 3844 4381 2332
imp 3501 191
imp 3544 3115
imp 4384 89
imp 4385 89
imp 3508 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 3506 4400
imp 4401 89
imp 4383 4402
imp 4403 89
imp 4404 89
all 4405
s 2203
+ 4407 1
= 4408 17
imp 4409 89
all 4410
imp 4411 89
imp 4412 191
= 25 2203
imp 4414 89
all 4415
imp 4416 89
= 1177 2213
+ 1038 1076
= 169 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 297
all 4424
all 4425
s 3405
* 4427 5
s 4428
= 1046 4429
imp 4430 89
all 4431
imp 4432 89
* 1 4429
+ 4434 446
= 17 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4433 4440
imp 4441 89
imp 4442 89
imp 4426 4443
imp 4444 89
imp 4445 89
imp 258 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 1275
imp 4455 89
imp 4456 89
imp 4418 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4417 4471
imp 4472 89
imp 4413 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
spec 2146 1650 2332
spec 4478 112 4479
* 2562 5
+ 4481 1
= 4482 112
imp 4483 89
all 4484
imp 4485 89
= 128 4481
imp 4487 89
all 4488
imp 4489 89
* 2712 17
= 2391 4491
imp 4492 89
all 4493
imp 4494 89
+ 4491 1
= 4496 5
imp 4497 89
all 4498
imp 4499 89
imp 4500 2609
imp 4495 4501
= 1030 17
imp 4503 89
all 4504
imp 4505 89
imp 108 2771
imp 4506 4507
all 4508
* 2351 1
spec 125 112 2332
spec 4509 4510 4511
spec 4502 17 4512
s 4481
+ 4514 1
= 4515 127
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
s 4491
+ 4521 1
= 4522 5
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
= 8 4491
imp 4528 89
all 4529
imp 4530 89
imp 4527 4531
spec 240 4510 2332
spec 4532 112 4533
* 4481 638
s 4535
+ 4536 1
= 4537 4535
imp 4538 89
all 4539
imp 4540 89
* 4510 636
spec 181 4542 2332
* 127 638
+ 4544 1
= 4545 4535
imp 4546 89
all 4547
imp 4548 89
= 4537 4544
imp 4550 89
all 4551
imp 4552 89
* 4491 848
s 4554
+ 4555 1
* 446 848
= 4556 4557
imp 4558 89
all 4559
imp 4560 89
+ 4557 1
= 4562 5
imp 4563 89
all 4564
imp 4565 89
= 4556 5
imp 4567 89
all 4568
imp 4569 89
imp 4566 4570
imp 4561 4571
* 2263 112
* 4573 1022
s 4574
+ 4575 1
= 4576 17
imp 4577 89
all 4578
imp 4579 89
= 4576 5
imp 4581 89
all 4582
imp 4583 89
imp 108 4584
imp 4580 4585
all 4586
* 112 636
s 4542
spec 125 4589 2332
spec 4587 4588 4590
spec 4572 4542 4591
= 1046 638
imp 4593 89
all 4594
imp 4595 89
= 313 638
imp 4597 89
all 4598
imp 4599 89
= 4522 446
imp 4601 89
all 4602
imp 4603 89
= 313 848
imp 4605 89
all 4606
imp 4607 89
* 446 5
= 4556 4609
imp 4610 89
all 4611
imp 4612 89
imp 2337 4613
imp 4608 4614
imp 4604 4615
s 4573
+ 4617 1
= 4618 590
imp 4619 89
all 4620
imp 4621 89
* 4573 17
s 4623
+ 4624 1
* 590 5
= 4625 4626
imp 4627 89
all 4628
imp 4629 89
imp 108 4630
imp 322 4631
imp 4622 4632
all 4633
* 2909 127
s 4635
+ 4636 1
= 4637 112
imp 4638 89
all 4639
imp 4640 89
* 4635 17
s 4642
+ 4643 1
= 4644 148
imp 4645 89
all 4646
imp 4647 89
imp 108 4648
imp 322 4649
imp 4641 4650
all 4651
all 4652
spec 2159 4510 2332
spec 4653 112 4654
spec 4634 636 4655
spec 4616 636 4656
mp 4519 4657 2332
spec 317 127 2332
mp 4600 4658 4659
spec 92 636 2332
mp 4596 4660 4661
mp 4553 4592 4662
* 3496 5
+ 4664 1
= 4665 4535
imp 4666 89
all 4667
imp 4668 89
= 4545 4664
imp 4670 89
all 4671
imp 4672 89
* 4407 17
= 4562 4674
imp 4675 89
all 4676
imp 4677 89
+ 4674 1
= 4679 5
imp 4680 89
all 4681
imp 4682 89
imp 4683 4566
imp 4678 4684
* 590 1022
+ 4686 1
= 4687 17
imp 4688 89
all 4689
imp 4690 89
= 4687 5
imp 4692 89
all 4693
imp 4694 89
imp 108 4695
imp 4691 4696
all 4697
* 3392 1
spec 125 4588 2332
spec 4698 4699 4700
spec 4685 4542 4701
= 4588 4699
= 4544 1
imp 4704 4566
spec 110 4588 2332
spec 4705 4699 4706
= 1 4664
s 3496
+ 4709 1
= 4710 638
imp 4711 89
all 4712
imp 4713 89
imp 4714 2389
= 1046 3496
imp 4716 89
all 4717
imp 4718 89
+ 1222 112
s 3507
= 4720 4721
s 3509
= 169 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 297
all 4728
all 4729
s 3517
* 4731 5
s 4732
= 1046 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 446
= 17 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
imp 4746 89
imp 4730 4747
imp 4748 89
imp 4749 89
imp 258 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
= 637 1916
imp 4759 89
all 4760
imp 4761 89
+ 1921 127
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4762 4768
imp 4769 89
imp 4770 89
imp 1913 4771
imp 4772 89
imp 4773 89
imp 258 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 2465
imp 4783 89
imp 4784 89
imp 4758 4785
imp 4786 89
imp 4787 89
imp 4722 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4719 4802
imp 4803 89
imp 4715 4804
imp 4805 89
= 4408 590
imp 4807 89
all 4808
imp 4809 89
imp 4810 1306
= 1030 2203
imp 4812 89
all 4813
imp 4814 89
= 1035 2213
imp 1112 1378
imp 4817 89
imp 4818 89
imp 4454 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4815 4836
imp 4837 89
imp 4811 4838
imp 4839 89
s 4407
+ 4841 1
= 4842 848
imp 4843 89
all 4844
imp 4845 89
imp 4846 191
= 2333 4407
imp 4848 89
all 4849
imp 4850 89
+ 1187 112
= 4852 2214
s 4419
= 169 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 297
all 4859
all 4860
s 4427
* 4862 5
s 4863
= 1046 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 446
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
imp 4877 89
imp 4861 4878
imp 4879 89
imp 4880 89
imp 258 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
s 1076
= 169 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 297
all 4895
all 4896
s 1085
* 4898 5
s 4899
= 637 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 127
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
imp 4913 89
imp 4897 4914
imp 4915 89
imp 4916 89
imp 258 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 1272
imp 4926 89
imp 4927 89
imp 4889 4928
imp 4929 89
imp 4930 89
imp 4853 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4851 4945
imp 4946 89
imp 4847 4947
imp 4948 89
* 1 638
= 4664 4950
imp 4949 4951
imp 4840 4952
s 3403
+ 4954 1
= 4955 597
imp 4956 89
all 4957
imp 4958 89
imp 4959 1306
= 2620 3403
imp 4961 89
all 4962
imp 4963 89
= 2625 3413
v n16
+ 4966 1038
= 169 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 297
all 4972
all 4973
* 4723 5
s 4975
= 1046 4976
imp 4977 89
all 4978
imp 4979 89
* 1 4976
+ 4981 446
= 17 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4980 4987
imp 4988 89
imp 4989 89
imp 4974 4990
imp 4991 89
imp 4992 89
imp 258 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 2690
imp 5002 89
imp 5003 89
imp 4965 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 4964 5018
imp 5019 89
imp 4960 5020
imp 5021 89
s 4954
+ 5023 1
= 5024 1022
imp 5025 89
all 5026
imp 5027 89
imp 5028 191
= 1023 4954
imp 5030 89
all 5031
imp 5032 89
+ 1321 112
= 5034 3414
s 4967
= 169 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 297
all 5041
all 5042
s 4723
* 5044 5
s 5045
= 1046 5046
imp 5047 89
all 5048
imp 5049 89
* 1 5046
+ 5051 446
= 17 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5050 5057
imp 5058 89
imp 5059 89
imp 5043 5060
imp 5061 89
imp 5062 89
imp 258 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
s 1038
= 169 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 297
all 5077
all 5078
s 1048
* 5080 5
s 5081
= 637 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 127
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
imp 5095 89
imp 5079 5096
imp 5097 89
imp 5098 89
imp 258 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 1272
imp 5108 89
imp 5109 89
imp 5071 5110
imp 5111 89
imp 5112 89
imp 5035 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5033 5127
imp 5128 89
imp 5029 5129
imp 5130 89
* 4407 5
* 1 848
= 5132 5133
imp 5131 5134
imp 5022 5135
all 5136
+ 4721 1
= 5138 112
imp 5139 89
all 5140
imp 5141 89
imp 5142 1306
= 113 3507
imp 5144 89
all 5145
imp 5146 89
= 1312 2205
v n17
+ 5149 4966
= 169 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 297
all 5155
all 5156
* 4854 5
s 5158
= 1046 5159
imp 5160 89
all 5161
imp 5162 89
* 1 5159
+ 5164 446
= 17 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5163 5170
imp 5171 89
imp 5172 89
imp 5157 5173
imp 5174 89
imp 5175 89
imp 258 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 1381
imp 5185 89
imp 5186 89
imp 5148 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5147 5201
imp 5202 89
imp 5143 5203
imp 5204 89
s 4721
+ 5206 1
= 5207 380
imp 5208 89
all 5209
imp 5210 89
imp 5211 191
= 740 4721
imp 5213 89
all 5214
imp 5215 89
= 2017 3517
s 5150
= 169 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 297
all 5223
all 5224
s 4854
* 5226 5
s 5227
= 1046 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 446
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 89
imp 5225 5242
imp 5243 89
imp 5244 89
imp 258 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 2056
imp 5254 89
imp 5255 89
imp 5217 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5216 5270
imp 5271 89
imp 5212 5272
imp 5273 89
* 4954 5
= 5275 2184
imp 5274 5276
imp 5205 5277
all 5278
all 5279
spec 2190 1942 2332
spec 5280 127 5281
spec 5137 1 5282
spec 4953 112 5283
mp 4404 5284 2332
= 7 848
imp 5286 89
all 5287
imp 5288 89
imp 5289 1028
= 4852 127
imp 4925 1152
imp 5292 89
imp 5293 89
imp 1487 5294
imp 5295 89
imp 5296 89
imp 5291 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 2337 5311
imp 5312 89
imp 5290 5313
imp 5314 89
+ 446 636
+ 590 638
= 5317 1
+ 127 446
+ 51 5319
= 1 3496
= 3496 1
+ 5319 51
+ 446 590
+ 5324 51
= 5325 1
+ 51 446
+ 127 5327
spec 3017 446 3023
+ 127 2351
+ 446 2562
= 5331 2391
+ 1 590
= 1030 5333
spec 15 446 2332
spec 5334 51 5335
refl 5330
law 5337
subst 5332 2351 5327 5336 5338
+ 5324 1
+ 446 1030
= 5340 5341
+ 2889 1
= 5343 3018
all 5344
spec 23 127 2332
spec 5345 446 5346
spec 5342 51 5347
subst 5326 5330 5328 5339 5348
subst 5326 5328 5320 5329 5349
s 5319
= 1 5325
+ 5319 0
s 5353
+ 5324 0
s 5355
= 5356 193
add0 5319
law 5358
refl 5354
law 5360
subst 5357 5353 5319 5359 5361
addS 5319 0
law 5363
subst 5326 5354 5351 5362 5364
refl 5323
law 5366
subst 5352 5323 5351 5365 5367
= 3496 193
spec 5334 127 5335
refl 3392
law 5371
subst 5369 1942 5319 5370 5372
subst 5322 5351 5323 5368 5373
subst 5322 5323 5320 5350 5374
subst 5321 3392 5320 5375 5372
+ 446 2975
+ 590 5327
= 5378 1
+ 51 1942
+ 51 3495
= 5381 313
refl 5380
law 5383
subst 5382 1942 5319 5370 5384
+ 590 313
+ 51 1030
= 5386 5387
+ 597 8
+ 5 2620
= 5389 5390
all 5391
spec 34 446 2332
spec 5392 51 5393
spec 5388 127 5394
subst 5379 5380 5320 5385 5395
= 5317 1030
= 638 1
= 1 2351
= 2351 1
= 4071 193
add0 127
law 5402
refl 3969
law 5404
subst 5401 3968 127 5403 5405
addS 127 0
law 5407
subst 5400 3969 636 5406 5408
refl 2983
law 5410
subst 5399 2983 636 5409 5411
subst 5398 2983 2975 2987 5412
refl 5316
law 5414
subst 5397 636 2975 5413 5415
subst 5318 5377 5320 5396 5416
subst 5318 5320 3392 5376 5417
subst 5315 5316 3392 5418 2332
mp 4806 5285 5419
refl 4699
law 5421
subst 4708 4699 4588 5420 5422
mp 4703 4707 5423
mp 4673 4702 5424
* 2562 638
* 5426 5
+ 5427 1
= 5428 4535
imp 5429 89
all 5430
imp 5431 89
= 4665 5427
imp 5433 89
all 5434
imp 5435 89
* 2712 848
* 5437 17
= 4679 5438
imp 5439 89
all 5440
imp 5441 89
+ 5438 1
= 5443 5
imp 5444 89
all 5445
imp 5446 89
imp 5447 4683
imp 5442 5448
* 4954 112
+ 5450 1
= 5451 17
imp 5452 89
all 5453
imp 5454 89
= 5451 5
imp 5456 89
all 5457
imp 5458 89
imp 108 5459
imp 5455 5460
all 5461
* 2351 636
* 5463 1
spec 125 4699 2332
spec 5462 5464 5465
spec 5449 4542 5466
= 3497 5426
imp 5468 89
all 5469
imp 5470 89
= 4408 5437
imp 5472 89
all 5473
imp 5474 89
* 5437 5
= 4679 5476
imp 5477 89
all 5478
imp 5479 89
imp 108 5480
imp 5475 5481
* 2263 1022
= 4955 5483
imp 5484 89
all 5485
imp 5486 89
* 4954 17
+ 5488 1
* 5483 5
= 5489 5490
imp 5491 89
all 5492
imp 5493 89
imp 108 5494
imp 5487 5495
all 5496
* 4721 17
+ 5498 1
= 5499 148
imp 5500 89
all 5501
imp 5502 89
imp 108 5503
imp 5142 5504
all 5505
all 5506
spec 157 3392 2332
spec 5507 5463 5508
spec 5497 1 5509
spec 5482 1 5510
= 3497 3496
imp 5512 89
all 5513
imp 5514 89
= 4408 4407
imp 5516 89
all 5517
imp 5518 89
= 4408 5
imp 5520 89
all 5521
imp 5522 89
imp 5523 5523
imp 5519 5524
= 4955 17
imp 5526 89
all 5527
imp 5528 89
= 4955 5
imp 5530 89
all 5531
imp 5532 89
imp 108 5533
imp 5529 5534
all 5535
spec 125 3392 2332
spec 5536 3392 5537
spec 5525 5463 5538
= 3392 3392
imp 5322 5523
spec 110 3392 2332
spec 5541 3392 5542
mp 5540 5543 5372
mp 5515 5539 5544
* 590 446
+ 3496 5546
+ 5547 1
= 5548 5426
imp 5549 89
all 5550
imp 5551 89
= 3497 5547
imp 5553 89
all 5554
imp 5555 89
* 597 590
+ 4407 5557
= 4408 5558
imp 5559 89
all 5560
imp 5561 89
+ 5558 1
= 5563 5
imp 5564 89
all 5565
imp 5566 89
imp 5567 5523
imp 5562 5568
* 446 127
+ 3392 5570
spec 5536 5571 5537
spec 5569 5463 5572
= 5571 5571
spec 5554 5570 2332
refl 5571
law 5576
mp 5574 5575 5577
intro 5578
mp 5556 5573 5579
= 5571 5463
= 5547 1
imp 5582 5567
spec 110 5571 2332
spec 5583 5463 5584
* 127 446
+ 5586 446
+ 127 5587
+ 51 5588
= 1 5426
= 5426 1
* 5327 2975
+ 51 590
* 5593 5327
= 5594 1
+ 2975 5587
+ 5327 1
= 5597 3016
+ 3006 1
= 5599 2978
all 5600
spec 23 51 2332
spec 5601 127 5602
spec 5598 5587 5603
* 51 2975
* 446 2975
+ 5605 5606
* 51 5327
* 590 5327
+ 5608 5609
= 5610 1
+ 2975 5606
+ 5327 5609
= 5613 5597
= 5609 1
+ 446 5586
spec 5334 5586 5335
* 446 51
+ 5618 5570
* 590 51
+ 5620 5546
= 5621 1
+ 446 5570
+ 590 5546
= 5624 1030
* 590 1
* 1 590
= 5626 5627
spec 66 446 2332
spec 5628 127 5629
refl 5623
law 5631
subst 5625 5570 5586 5630 5632
+ 1 5546
= 5621 5634
spec 53 446 2332
refl 5619
law 5637
subst 5635 5618 446 5636 5638
subst 5622 5623 5616 5633 5639
* 590 313
+ 5620 5626
= 5641 5642
* 597 8
* 597 5
* 597 1
+ 5645 5646
= 5644 5647
all 5648
spec 74 446 2332
spec 5649 51 5650
spec 5643 127 5651
subst 5615 5619 5616 5640 5652
subst 5615 5616 5587 5617 5653
refl 5612
law 5655
subst 5614 5606 5587 5654 5656
+ 1 5609
= 5610 5658
= 5608 1
* 51 51
* 51 127
+ 5661 5662
* 51 446
+ 5661 5664
= 5665 1
+ 51 5662
+ 51 5664
= 5668 313
spec 56 127 2332
refl 5667
law 5671
subst 5669 5662 127 5670 5672
+ 1 5664
= 5665 5674
spec 56 51 2332
refl 5663
law 5677
subst 5675 5661 51 5676 5678
subst 5666 5667 2975 5673 5679
* 51 313
+ 5661 55
= 5681 5682
* 51 8
+ 244 55
= 5684 5685
all 5686
spec 74 51 2332
spec 5687 51 5688
spec 5683 127 5689
subst 5660 5663 2975 5680 5690
refl 5607
law 5692
subst 5659 5605 2975 5691 5693
subst 5611 5612 5596 5657 5694
* 5593 1
+ 55 5626
= 5696 5697
* 3006 1
+ 55 59
= 5699 5700
all 5701
spec 80 51 2332
spec 5702 446 5703
spec 5698 2975 5704
subst 5595 5607 5596 5695 5705
subst 5595 5596 5589 5604 5706
* 5327 636
* 5593 638
= 5709 5696
refl 5708
law 5711
subst 5710 636 2975 5413 5712
= 5426 4950
refl 5463
law 5715
subst 5714 2351 5327 5336 5716
subst 5591 5708 5592 5713 5717
subst 5591 5592 5589 5707 5718
subst 5590 5463 5589 5719 5716
+ 5320 5586
+ 51 5324
* 446 590
+ 5722 5723
= 5724 1
+ 5319 5586
+ 51 5726
+ 5324 5723
+ 51 5728
= 5729 313
= 5728 1
+ 127 5616
+ 590 5723
+ 446 5733
= 5734 2391
refl 5732
law 5736
subst 5735 5616 5587 5617 5737
spec 5342 5586 5347
subst 5731 5732 5588 5738 5739
refl 5727
law 5741
subst 5730 5726 5588 5740 5742
+ 5722 1
+ 51 5340
= 5744 5745
spec 5601 5319 5602
spec 5746 5586 5747
subst 5725 5727 5589 5743 5748
+ 5320 5570
+ 5722 5546
= 5751 5744
refl 5750
law 5753
subst 5752 5570 5586 5630 5754
= 5547 5634
subst 5756 3392 5320 5375 5577
subst 5582 5750 5721 5755 5757
subst 5582 5721 5589 5749 5758
subst 5582 5589 5463 5720 5759
mp 5581 5585 5760
mp 5552 5580 5761
mp 5471 5545 5762
mp 5471 5511 5763
spec 92 1 2332
mp 92 5764 5765
mp 5436 5467 5766
= 5464 4542
= 5427 1
imp 5769 5447
spec 110 5464 2332
spec 5770 4542 5771
* 1 127
* 1 5586
* 1 446
+ 5774 5775
+ 5773 5776
+ 1 5777
= 1 4535
= 4535 1
+ 1 5775
* 5781 2975
+ 5 1543
* 5783 5327
= 5784 1
+ 1 5773
+ 5786 5776
+ 5 2807
+ 5788 1
+ 2807 1
+ 5 5790
= 5789 5791
spec 22 5773 2994
spec 5792 5776 5793
* 1 2975
* 5775 2975
+ 5795 5796
* 5 5327
* 1543 5327
+ 5798 5799
= 5800 1
+ 5786 5796
+ 5788 5799
= 5803 5789
= 5799 1
+ 5775 5774
+ 1543 1
+ 1 1543
= 5807 5808
spec 15 5775 2332
spec 5809 5774 5810
* 5775 51
* 5775 127
+ 5812 5813
* 1543 51
* 1543 446
+ 5815 5816
= 5817 1
+ 5775 5813
+ 1543 5816
= 5820 5807
= 5816 1
* 1 5570
* 5 5546
= 5824 59
refl 5823
law 5826
subst 5825 5570 5586 5630 5827
* 1543 1
* 5 5626
= 5829 5830
spec 86 1 2332
spec 85 446 5832
spec 5831 127 5833
subst 5822 5823 5774 5828 5834
refl 5819
law 5836
subst 5821 5813 5774 5835 5837
+ 1 5816
= 5817 5839
spec 53 5775 2332
refl 5814
law 5842
subst 5840 5812 5775 5841 5843
subst 5818 5819 5806 5838 5844
* 1543 313
+ 5815 5829
= 5846 5847
* 17 597
* 5849 8
* 5849 5
* 5849 1
+ 5851 5852
= 5850 5853
all 5854
spec 74 5775 2332
spec 5855 51 5856
spec 5848 127 5857
subst 5805 5814 5806 5845 5858
subst 5805 5806 5776 5811 5859
refl 5802
law 5861
subst 5804 5796 5776 5860 5862
+ 1 5799
= 5800 5864
= 5798 1
+ 52 5773
* 5 51
+ 5868 2807
+ 1 2807
= 5869 5870
spec 53 1 2332
refl 5867
law 5873
subst 5871 52 1 5872 5874
* 5 313
+ 5868 59
= 5876 5877
spec 74 1 2332
spec 73 51 5879
spec 5878 127 5880
subst 5866 5867 5786 5875 5881
refl 5797
law 5883
subst 5865 5795 5786 5882 5884
subst 5801 5802 5787 5863 5885
* 5783 1
+ 59 5829
= 5887 5888
spec 80 1 2332
spec 79 5775 5890
spec 5889 2975 5891
subst 5785 5797 5787 5886 5892
subst 5785 5787 5778 5794 5893
* 5781 636
* 5783 638
= 5896 5887
refl 5895
law 5898
subst 5897 636 2975 5413 5899
= 4535 4950
= 4481 1
* 5327 1
* 5593 5
= 5904 1
* 446 1
+ 55 5906
+ 244 4626
= 5908 1
+ 1 5906
+ 5 4626
= 5911 8
spec 5628 1 5629
refl 5910
law 5914
subst 5912 5906 5775 5913 5915
+ 1 4626
= 5908 5917
spec 56 1 2332
refl 5907
law 5920
subst 5918 55 1 5919 5921
subst 5909 5910 5781 5916 5922
spec 5698 1 5704
subst 5905 5907 5781 5923 5924
= 4481 64
refl 4510
law 5927
subst 5926 2351 5327 5336 5928
subst 5902 5903 5781 5925 5929
refl 4542
law 5931
subst 5901 4510 5781 5930 5932
subst 5780 5895 5782 5900 5933
subst 5780 5782 5778 5894 5934
subst 5779 4542 5778 5935 5932
* 5589 1
+ 5723 590
+ 446 5938
+ 51 5939
* 5940 5
= 5941 1
* 5588 1
+ 55 5943
* 5939 5
+ 244 5945
= 5946 1
+ 1 5943
+ 5 5945
= 5949 8
= 5945 1
* 127 1
* 5587 1
+ 5952 5953
* 5938 5
+ 4609 5955
= 5956 1
+ 5773 5953
+ 2807 5955
= 5959 5790
= 5955 1
* 5586 1
+ 5962 5906
* 5723 5
+ 5964 4626
= 5965 1
+ 5774 5906
* 5 5723
+ 5968 4626
+ 5968 1
= 5969 5970
refl 5967
law 5972
subst 5971 5906 5775 5913 5973
= 5965 5917
= 5964 1
* 127 5775
* 446 1543
= 5978 1
* 5773 446
* 2807 1
* 5 5906
= 5981 5982
spec 85 127 5832
spec 5983 446 5984
* 5952 446
* 4609 590
= 5987 5627
= 5906 5775
spec 66 127 2332
spec 5989 1 5990
refl 5986
law 5992
subst 5988 5952 5773 5991 5993
= 1 5987
* 4609 1
* 446 59
= 5996 5997
* 4626 1
* 590 59
= 5999 6000
all 6001
spec 86 127 2332
spec 6002 1 6003
spec 5998 446 6004
subst 5995 5986 5977 6005 5993
subst 5979 5986 5980 5994 6006
subst 5979 5980 5774 5985 6007
* 127 5906
* 446 4626
= 6010 5906
refl 6009
law 6012
subst 6011 5906 5775 5913 6013
* 5723 1
* 446 5626
= 6015 6016
spec 6002 446 6003
spec 6017 1 6018
subst 5976 6009 5977 6014 6019
subst 5976 5977 5774 6008 6020
refl 5963
law 6022
subst 5975 5962 5774 6021 6023
subst 5966 5967 5776 5974 6024
* 5938 1
+ 6015 5626
= 6026 6027
* 590 597
+ 6029 5
* 6030 1
* 6029 1
+ 6032 59
= 6031 6033
all 6034
spec 80 5586 2332
spec 6035 446 6036
spec 6028 1 6037
subst 5961 5963 5776 6025 6038
refl 5958
law 6040
subst 5960 5953 5776 6039 6041
+ 1 5955
= 5956 6043
refl 5954
law 6045
subst 6044 5952 5773 5991 6046
subst 5957 5958 5777 6042 6047
* 5939 1
+ 5906 6026
= 6049 6050
* 2889 1
+ 5626 59
= 6052 6053
all 6054
spec 80 127 2332
spec 6055 5587 6056
spec 6051 1 6057
subst 5951 5954 5777 6048 6058
refl 5948
law 6060
subst 5950 5943 5777 6059 6061
+ 1 5945
= 5946 6063
refl 5944
law 6065
subst 6064 55 1 5919 6066
subst 5947 5948 5778 6062 6067
* 5940 1
+ 55 6049
= 6069 6070
spec 5702 5588 5703
spec 6071 1 6072
subst 5942 5944 5778 6068 6073
= 5427 64
refl 5464
law 6076
subst 6075 5463 5589 5719 6077
subst 5769 5937 5778 6074 6078
subst 5769 5778 4542 5936 6079
mp 5768 5772 6080
mp 5432 5767 6081
mp 4669 5425 6082
mp 4549 4663 6083
mp 4541 4543 6084
intro 6085
mp 4520 4534 6086
mp 4490 4513 6087
+ 2563 1
= 6089 112
imp 6090 89
all 6091
imp 6092 89
= 4482 2563
imp 6094 89
all 6095
imp 6096 89
* 17 2712
= 4496 6098
imp 6099 89
all 6100
imp 6101 89
+ 6098 1
= 6103 5
imp 6104 89
all 6105
imp 6106 89
imp 6107 4500
imp 6102 6108
+ 4573 1
= 6110 17
imp 6111 89
all 6112
imp 6113 89
= 6110 5
imp 6115 89
all 6116
imp 6117 89
imp 108 6118
imp 6114 6119
all 6120
spec 125 4510 2332
spec 6121 4345 6122
spec 6109 17 6123
= 4510 4345
imp 5902 4500
spec 110 4510 2332
spec 6126 4345 6127
= 1 2563
= 2563 1
* 1 5327
* 5 5593
= 6132 1
+ 52 5775
+ 5868 1543
= 6135 5808
refl 6134
law 6137
subst 6136 52 1 5872 6138
spec 5878 446 5880
subst 6133 6134 5781 6139 6140
= 2563 59
refl 4345
law 6143
subst 6142 2351 5327 5336 6144
subst 6130 6131 5781 6141 6145
subst 6129 4345 5781 6146 6144
subst 5902 5781 4345 6147 5930
mp 6125 6128 6148
mp 6097 6124 6149
* 17 2562
+ 6151 1
= 6152 112
imp 6153 89
all 6154
imp 6155 89
= 6089 6151
imp 6157 89
all 6158
imp 6159 89
* 112 2712
= 6103 6161
imp 6162 89
all 6163
imp 6164 89
+ 6161 1
= 6166 5
imp 6167 89
all 6168
imp 6169 89
imp 6170 6107
imp 6165 6171
* 112 2263
+ 6173 1
= 6174 17
imp 6175 89
all 6176
imp 6177 89
= 6174 5
imp 6179 89
all 6180
imp 6181 89
imp 108 6182
imp 6178 6183
all 6184
spec 125 4345 2332
spec 6185 2352 6186
spec 6172 17 6187
= 2845 2562
imp 6189 89
all 6190
imp 6191 89
= 2868 5
imp 6193 89
all 6194
imp 6195 89
= 6103 148
imp 6197 89
all 6198
imp 6199 89
imp 6196 6200
imp 457 6201
+ 430 1
* 127 5
= 6203 6204
imp 6205 89
all 6206
imp 6207 89
imp 108 6208
imp 1311 6209
all 6210
spec 157 1 2332
spec 156 5 6212
spec 6211 2351 6213
spec 6202 2351 6214
imp 3588 1688
imp 6216 89
imp 6217 89
imp 258 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 1218 3703
all 6227
all 6228
imp 6229 2594
imp 6230 89
imp 6231 89
imp 258 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 108
imp 4840 6241
+ 1084 51
* 5 6243
s 6244
+ 6245 1
= 6246 283
imp 6247 89
all 6248
imp 6249 89
+ 288 6244
= 127 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6250 6256
imp 6257 89
imp 277 6258
imp 1183 6259
all 6260
all 6261
imp 6262 2744
imp 6263 89
imp 6264 89
imp 258 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 108
imp 5022 6274
all 6275
spec 6276 1 2332
spec 6242 5 6277
mp 4404 6278 2332
mp 6226 6279 2332
mp 204 6215 6280
spec 92 2351 2332
mp 6192 6281 6282
mp 6160 6188 6283
= 2352 17
= 6151 1
imp 6286 6170
spec 110 2352 2332
spec 6287 17 6288
subst 3047 17 2352 2332 3179
mp 6285 6289 6290
mp 6156 6284 6291
mp 6093 6150 6292
mp 4486 6088 6293
mp 132 2332 6294
intro 6295
gen 6296
mp 4406 4480 6297
intro 6298
dne 6299
intro 6300
mp 4304 2332 2332
intro 6302
intro 6303
mp 4306 2332 6304
intro 6305
dne 6306
mp 4304 6301 6307
intro 6308
mp 3492 2332 2332
intro 6310
intro 6311
mp 4306 2332 6312
intro 6313
dne 6314
mp 3492 6309 6315
intro 6316
mp 4307 6317 2332
mp 117 2332 6318
intro 6319
gen 6320
mp 4309 4382 6321
intro 6322
dne 6323
intro 6324
intro 6325
gen 6326
gen 6327
intro 6328
gen 6329
mp 3850 4302 6330
gen 6331
mp 2299 3735 6332
intro 6333
imp 1305 89
= 1046 5
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6340 3339
spec 240 112 2332
spec 6341 17 6342
mp 6335 6343 2332
* 636 17
* 5 380
= 6345 6346
imp 1221 2594
imp 6348 89
imp 6349 89
imp 258 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
spec 892 127 2332
* 638 112
* 17 636
= 6362 6363
* 848 127
* 112 638
= 6365 6366
imp 1146 89
all 6368
spec 892 17 2332
* 1022 446
* 127 848
= 6371 6372
= 69 193
imp 6374 89
all 6375
= 59 0
imp 6377 89
spec 198 59 2332
= 0 59
= 0 1
imp 6381 89
imp 326 6382
spec 189 0 2332
spec 6383 59 6384
= 313 148
imp 6386 89
all 6387
imp 6388 89
imp 326 6389
imp 571 6390
spec 333 5 2332
spec 6391 1 6392
= 740 1323
imp 6394 89
all 6395
imp 6396 89
+ 1328 112
= 17 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6397 6403
imp 6404 89
imp 6405 89
imp 1320 6406
imp 6407 89
imp 6408 89
imp 258 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 326
spec 991 590 2332
spec 6418 5 6419
mp 1372 6420 2332
mp 322 6393 6421
imp 1460 3601
imp 6423 89
imp 6424 89
imp 258 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 326
spec 991 112 2332
spec 6434 1 6435
mp 1146 6436 2332
mp 326 6422 6437
mp 330 6385 6438
= 1 69
refl 59
law 6441
subst 6440 59 0 2332 6442
mp 6380 6439 6443
intro 6444
mp 6378 6379 6445
* 1222 590
* 446 1022
= 6447 6448
* 6447 193
* 6448 193
= 6450 6451
* 1187 597
* 6453 193
* 590 1222
* 6455 193
= 6454 6456
= 6453 6455
imp 6457 6458
* 1321 765
* 6460 193
= 6461 221
= 6460 5
imp 6462 6463
all 6464
spec 229 6447 2332
spec 6465 6448 6466
spec 6459 1 6467
* 6453 1
* 6455 1
= 6469 6470
* 6453 430
= 6472 1
* 69 590
* 1222 6474
* 6448 69
* 430 597
* 1187 6477
= 6478 1
* 1222 112
* 1187 127
= 6481 1
* 1022 17
* 6483 5
* 6484 446
* 6480 17
* 6486 590
= 6487 1
* 17 446
* 5 6489
* 446 597
* 17 6491
* 5 6492
+ 6490 6493
* 6455 430
= 1 6495
= 6495 1
+ 446 6491
* 5 17
* 6498 6499
* 590 765
+ 590 6501
* 17 112
* 6502 6503
= 6504 1
* 446 6499
* 6491 6499
+ 6506 6507
* 590 6503
* 6501 6503
+ 6509 6510
= 6511 1
+ 6490 6507
* 112 590
* 17 6514
+ 6515 6510
+ 6515 1
= 6516 6517
= 6510 1
* 5 5849
* 446 6520
* 112 765
* 17 6522
* 590 6523
= 6524 1
* 446 5849
* 5 6526
* 590 6522
* 17 6528
= 6529 70
= 6528 1
* 6489 597
* 6514 1
* 112 5626
= 6533 6534
* 6204 1
* 127 59
= 6536 6537
all 6538
spec 86 17 2332
spec 6539 446 6540
spec 6535 597 6541
* 446 17
* 6543 597
* 590 112
* 6545 765
* 1 765
= 6546 6547
spec 5628 17 5629
refl 6544
law 6550
subst 6548 6543 6489 6549 6551
= 1 6546
* 6545 1
* 590 335
= 6554 6555
* 5645 1
* 597 59
= 6557 6558
all 6559
spec 86 446 2332
spec 6560 17 6561
spec 6556 597 6562
subst 6553 6544 6526 6563 6551
subst 6531 6544 6532 6552 6564
subst 6531 6532 6492 6542 6565
refl 6527
law 6567
subst 6530 6526 6492 6566 6568
* 2807 5849
* 17 590
* 6571 1
* 17 5626
= 6572 6573
* 148 1
* 112 59
= 6575 6576
all 6577
spec 86 5 2332
spec 6578 446 6579
spec 6574 5849 6580
* 4609 5849
* 590 17
* 6583 6522
* 1 6522
= 6584 6585
spec 5628 5 5629
refl 6582
law 6588
subst 6586 4609 2807 6587 6589
= 1 6584
* 6583 1
* 590 70
= 6592 6593
spec 6560 5 6561
spec 6594 5849 6595
subst 6591 6582 6521 6596 6589
subst 6525 6582 6570 6590 6597
subst 6525 6570 6527 6581 6598
subst 6525 6527 6493 6569 6599
* 597 6499
* 446 6601
* 765 6503
* 590 6603
= 6604 5626
= 6603 1
* 597 17
* 5 6607
* 765 112
* 17 6609
= 6610 70
* 765 1
= 6612 6547
spec 66 597 2332
spec 6613 17 6614
refl 6608
law 6616
subst 6611 6607 5849 6615 6617
* 1576 17
* 17 765
* 6620 1
* 17 6612
= 6621 6622
spec 6578 597 6579
spec 6623 17 6624
* 5645 17
* 765 17
* 6627 112
= 6628 1636
spec 6613 5 6614
refl 6626
law 6631
subst 6629 5645 1576 6630 6632
= 1 6628
* 6627 1
* 765 70
= 6635 6636
* 798 5
* 6638 1
* 798 59
= 6639 6640
all 6641
spec 86 597 2332
spec 6642 5 6643
spec 6637 17 6644
subst 6634 6626 6601 6645 6632
subst 6606 6626 6619 6633 6646
subst 6606 6619 6608 6625 6647
subst 6606 6608 6520 6618 6648
refl 6602
law 6650
subst 6605 6601 6520 6649 6651
* 6501 1
* 590 6612
= 6653 6654
spec 6560 597 6561
spec 6655 6499 6656
subst 6519 6602 6521 6652 6657
subst 6519 6521 6493 6600 6658
refl 6513
law 6660
subst 6518 6507 6493 6659 6661
+ 1 6510
= 6511 6663
= 6509 1
* 5 6543
* 17 6545
= 6667 70
refl 6666
law 6669
subst 6668 6543 6489 6549 6670
* 2807 17
spec 6574 17 6580
* 4609 17
* 6583 112
= 6675 1636
refl 6674
law 6677
subst 6676 4609 2807 6587 6678
= 1 6675
spec 6594 17 6595
subst 6680 6674 6506 6681 6678
subst 6665 6674 6672 6679 6682
subst 6665 6672 6666 6673 6683
subst 6665 6666 6490 6671 6684
refl 6508
law 6686
subst 6664 6506 6490 6685 6687
subst 6512 6513 6494 6662 6688
* 6502 1
+ 5626 6653
= 6690 6691
+ 597 5
* 6693 1
+ 5646 59
= 6694 6695
all 6696
spec 80 446 2332
spec 6697 6491 6698
spec 6692 6499 6699
subst 6505 6508 6494 6689 6700
* 6498 69
* 6502 430
= 6703 6690
= 335 1636
spec 66 17 2332
spec 6705 5 6706
refl 6702
law 6708
subst 6704 69 6499 6707 6709
* 1 430
= 6495 6711
= 6455 1
+ 51 597
* 446 6714
+ 51 765
* 590 6716
= 6717 1
+ 5618 6491
+ 5620 6501
+ 1 6501
= 6720 6721
refl 6719
law 6723
subst 6722 5618 446 5636 6724
spec 5643 597 5651
subst 6718 6719 6498 6725 6726
= 6455 5626
= 1222 1
+ 765 1
+ 1 765
= 6730 6731
spec 15 597 2332
spec 6732 51 6733
= 1 2263
= 2263 1
s 3980
s 4082
= 6738 193
add0 597
law 6740
refl 6737
law 6742
subst 6739 3980 597 6741 6743
addS 597 0
law 6745
subst 6736 6737 1022 6744 6746
refl 2712
law 6748
subst 6735 2712 1022 6747 6749
subst 6729 2712 6714 6734 6750
refl 6448
law 6752
subst 6728 1022 6714 6751 6753
subst 6713 6715 6498 6727 6754
refl 6476
law 6756
subst 6712 6448 6498 6755 6757
subst 6497 6702 6500 6710 6758
subst 6497 6500 6494 6701 6759
subst 6496 6476 6494 6760 6757
+ 6499 6520
* 6762 446
+ 6503 6523
* 6764 590
= 6765 1
* 6499 446
* 6520 446
+ 6767 6768
* 6503 590
* 6523 590
+ 6770 6771
= 6772 1
+ 6490 6768
+ 6515 6771
= 6775 6517
= 6771 1
* 5849 446
* 5 6778
* 6522 590
* 17 6780
= 6781 70
= 6780 1
* 597 446
* 17 6784
* 765 590
* 112 6786
= 6787 335
spec 6613 446 6614
refl 6785
law 6790
subst 6788 6784 6491 6789 6791
* 6522 1
* 112 6612
= 6793 6794
spec 6539 597 6540
spec 6795 446 6796
subst 6783 6785 6492 6792 6797
refl 6779
law 6799
subst 6782 6778 6492 6798 6800
* 6523 1
* 17 6793
= 6802 6803
spec 6578 5849 6579
spec 6804 446 6805
subst 6777 6779 6493 6801 6806
refl 6774
law 6808
subst 6776 6768 6493 6807 6809
+ 1 6771
= 6772 6811
* 6503 1
* 17 335
= 6813 6814
spec 6578 17 6579
spec 6815 446 6816
refl 6769
law 6818
subst 6812 6767 6490 6817 6819
subst 6773 6774 6494 6810 6820
* 6764 1
+ 6813 6802
= 6822 6823
* 112 127
+ 6825 5
* 6826 1
* 6825 1
+ 6828 59
= 6827 6829
all 6830
spec 80 6499 2332
spec 6831 6520 6832
spec 6824 446 6833
subst 6766 6769 6494 6821 6834
= 6487 5627
= 6486 1
+ 17 5849
* 6838 5
+ 112 6522
* 6840 17
= 6841 1
+ 69 5851
* 6522 17
+ 430 6844
= 6845 1
+ 6499 5851
+ 6503 6844
+ 6503 1
= 6848 6849
= 6844 1
* 17 1576
* 112 6620
= 6853 1
* 6499 597
spec 6815 597 6816
* 69 597
* 430 765
= 6858 6547
refl 6857
law 6860
subst 6859 69 6499 6707 6861
= 1 6858
* 430 1
* 112 70
= 6864 6865
spec 6539 5 6540
spec 6866 597 6867
subst 6863 6857 6852 6868 6861
subst 6854 6857 6855 6862 6869
subst 6854 6855 6520 6856 6870
* 17 5645
* 112 6627
= 6873 335
refl 6872
law 6875
subst 6874 5645 1576 6630 6876
spec 6795 5 6796
subst 6851 6872 6852 6877 6878
subst 6851 6852 6520 6871 6879
refl 6847
law 6881
subst 6850 5851 6520 6880 6882
+ 1 6844
= 6845 6884
refl 6843
law 6886
subst 6885 69 6499 6707 6887
subst 6846 6847 6762 6883 6888
* 6840 1
+ 335 6793
= 6890 6891
+ 127 5
* 6893 1
+ 5952 59
= 6894 6895
all 6896
spec 80 17 2332
spec 6897 5849 6898
spec 6892 5 6899
subst 6842 6843 6762 6889 6900
* 1 17
= 6486 6902
= 6480 1
* 6714 17
* 6716 112
= 6906 1
* 51 17
+ 6908 6607
* 51 112
+ 6910 6609
= 6911 1
+ 17 6607
+ 112 6609
= 6914 113
refl 6913
law 6916
subst 6915 6607 5849 6615 6917
+ 1 6609
= 6911 6919
spec 56 17 2332
refl 6909
law 6922
subst 6920 6908 17 6921 6923
subst 6912 6913 6838 6918 6924
* 6716 1
+ 55 6612
= 6926 6927
spec 5702 597 5703
spec 6928 17 6929
subst 6907 6909 6838 6925 6930
= 6480 1636
refl 6483
law 6933
subst 6932 1022 6714 6751 6934
subst 6904 6905 6838 6931 6935
refl 6484
law 6937
subst 6903 6483 6838 6936 6938
subst 6837 6839 6762 6901 6939
refl 6485
law 6941
subst 6836 6484 6762 6940 6942
subst 6488 6763 6494 6835 6943
subst 6488 6494 6476 6761 6944
= 1 6487
* 1321 446
s 6947
+ 6948 1
= 6949 1849
imp 6950 89
all 6951
imp 6952 89
+ 1854 6947
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6961 89
imp 1846 6962
imp 6963 89
imp 6964 89
imp 258 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
* 1753 590
s 6974
+ 6975 1
= 6976 1916
imp 6977 89
all 6978
imp 6979 89
+ 1921 6974
= 17 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 6988 89
imp 1913 6989
imp 6990 89
imp 6991 89
imp 258 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
+ 1022 127
= 7001 1222
+ 2026 1
= 7003 1222
imp 7004 89
all 7005
imp 7006 89
= 446 0
imp 7007 7008
+ 1222 1
= 7010 1187
imp 7011 89
all 7012
imp 7013 89
+ 1753 112
= 7015 1085
s 5149
= 169 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 297
all 7022
all 7023
s 5072
* 7025 5
s 7026
= 1046 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 446
= 17 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
imp 7040 89
imp 7024 7041
imp 7042 89
imp 7043 89
imp 258 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
s 4966
= 169 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 297
all 7058
all 7059
s 4890
* 7061 5
s 7062
= 637 7063
imp 7064 89
all 7065
imp 7066 89
* 1 7063
+ 7068 127
= 17 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7067 7074
imp 7075 89
imp 7076 89
imp 7060 7077
imp 7078 89
imp 7079 89
imp 258 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
* 59 798
= 7089 17
imp 7090 89
imp 1146 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 7096 89
imp 7052 7097
imp 7098 89
imp 7099 89
imp 7016 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7014 7114
imp 7115 89
imp 7009 7116
imp 7117 89
+ 1847 1
= 7119 1187
imp 7120 89
all 7121
imp 7122 89
= 590 0
imp 7123 7124
+ 1187 1
= 7126 1321
imp 7127 89
all 7128
imp 7129 89
+ 1085 112
= 7131 1048
v n18
s 7133
= 169 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 297
all 7139
all 7140
s 7053
* 7142 5
s 7143
= 1046 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 446
= 17 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
imp 7157 89
imp 7141 7158
imp 7159 89
imp 7160 89
imp 258 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
= 637 7027
imp 7170 89
all 7171
imp 7172 89
+ 7032 127
= 17 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7173 7179
imp 7180 89
imp 7181 89
imp 7024 7182
imp 7183 89
imp 7184 89
imp 258 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
* 59 1036
= 7194 17
imp 7195 89
imp 1146 7196
imp 7197 89
imp 7198 89
imp 7193 7199
imp 7200 89
imp 7201 89
imp 7169 7202
imp 7203 89
imp 7204 89
imp 7132 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7130 7219
imp 7220 89
imp 7125 7221
imp 7222 89
+ 1222 446
= 7224 1187
* 1085 597
s 7226
+ 7227 1
= 7228 4900
imp 7229 89
all 7230
imp 7231 89
+ 4905 7226
= 17 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7232 7238
imp 7239 89
imp 7240 89
imp 4897 7241
imp 7242 89
imp 7243 89
imp 258 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
* 6480 1
* 7253 590
= 7254 6481
imp 6358 7255
imp 7000 7256
imp 7252 7257
imp 7225 7258
imp 7223 7259
+ 1914 1
= 7261 1321
imp 7262 89
all 7263
imp 7264 89
= 597 0
imp 7265 7266
+ 1321 1
= 7268 1753
imp 7269 89
all 7270
imp 7271 89
+ 1048 112
= 7273 4890
v n19
s 7275
= 169 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 297
all 7281
all 7282
s 7017
* 7284 5
s 7285
= 1046 7286
imp 7287 89
all 7288
imp 7289 89
* 1 7286
+ 7291 446
= 17 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7290 7297
imp 7298 89
imp 7299 89
imp 7283 7300
imp 7301 89
imp 7302 89
imp 258 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
= 637 7144
imp 7312 89
all 7313
imp 7314 89
+ 7149 127
= 17 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 89
imp 7141 7324
imp 7325 89
imp 7326 89
imp 258 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
* 59 1179
= 7336 17
imp 7337 89
imp 1146 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7343 89
imp 7311 7344
imp 7345 89
imp 7346 89
imp 7274 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7272 7361
imp 7362 89
imp 7267 7363
imp 7364 89
+ 1187 590
= 7366 1321
* 1048 765
s 7368
+ 7369 1
= 7370 5082
imp 7371 89
all 7372
imp 7373 89
+ 5087 7368
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
imp 7382 89
imp 5079 7383
imp 7384 89
imp 7385 89
imp 258 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 1186 2744
imp 7395 89
imp 7396 89
imp 258 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
= 2460 6947
imp 7405 7406
imp 4925 7407
imp 7394 7408
imp 7367 7409
imp 7365 7410
all 7411
+ 4898 1
= 7413 1753
imp 7414 89
all 7415
imp 7416 89
= 765 0
imp 7417 7418
+ 1753 1
= 7420 1085
imp 7421 89
all 7422
imp 7423 89
+ 4890 112
= 7425 5072
v n20
s 7427
= 169 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 297
all 7433
all 7434
s 7134
* 7436 5
s 7437
= 1046 7438
imp 7439 89
all 7440
imp 7441 89
* 1 7438
+ 7443 446
= 17 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
imp 7451 89
imp 7435 7452
imp 7453 89
imp 7454 89
imp 258 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
= 637 7286
imp 7464 89
all 7465
imp 7466 89
+ 7291 127
= 17 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7467 7473
imp 7474 89
imp 7475 89
imp 7283 7476
imp 7477 89
imp 7478 89
imp 258 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
* 59 1084
= 7488 17
imp 7489 89
imp 1146 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 89
imp 7463 7496
imp 7497 89
imp 7498 89
imp 7426 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7424 7513
imp 7514 89
imp 7419 7515
imp 7516 89
+ 1321 597
= 7518 1753
= 1046 7063
imp 7520 89
all 7521
imp 7522 89
+ 7068 446
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 89
imp 7060 7532
imp 7533 89
imp 7534 89
imp 258 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 6417 1148
imp 5107 7544
imp 7543 7545
imp 7519 7546
imp 7517 7547
all 7548
all 7549
+ 5080 1
= 7551 1085
imp 7552 89
all 7553
imp 7554 89
= 798 0
imp 7555 7556
+ 1085 1
= 7558 1048
imp 7559 89
all 7560
imp 7561 89
+ 5072 112
= 7563 7053
v n21
s 7565
= 169 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 297
all 7571
all 7572
s 7276
* 7574 5
s 7575
= 1046 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 446
= 17 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
imp 7589 89
imp 7573 7590
imp 7591 89
imp 7592 89
imp 258 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
= 637 7438
imp 7602 89
all 7603
imp 7604 89
+ 7443 127
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
imp 7613 89
imp 7435 7614
imp 7615 89
imp 7616 89
imp 258 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
* 59 1047
= 7626 17
imp 7627 89
imp 1146 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
imp 7633 89
imp 7601 7634
imp 7635 89
imp 7636 89
imp 7564 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7562 7651
imp 7652 89
imp 7557 7653
imp 7654 89
imp 1146 7090
imp 7088 7656
imp 7052 7657
imp 7016 7658
imp 7655 7659
all 7660
all 7661
all 7662
+ 7061 1
= 7664 1048
imp 7665 89
all 7666
imp 7667 89
imp 7668 1028
+ 1048 1
= 7670 4890
imp 7671 89
all 7672
imp 7673 89
+ 7053 112
= 7675 7017
v n22
s 7677
= 169 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 297
all 7683
all 7684
s 7428
* 7686 5
s 7687
= 1046 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 446
= 17 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
imp 7701 89
imp 7685 7702
imp 7703 89
imp 7704 89
imp 258 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
= 637 7576
imp 7714 89
all 7715
imp 7716 89
+ 7581 127
= 17 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7717 7723
imp 7724 89
imp 7725 89
imp 7573 7726
imp 7727 89
imp 7728 89
imp 258 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 1152
imp 7738 89
imp 7739 89
imp 7713 7740
imp 7741 89
imp 7742 89
imp 7676 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7674 7757
imp 7758 89
imp 7669 7759
imp 7760 89
imp 7193 1252
imp 7169 7762
imp 7132 7763
imp 7761 7764
all 7765
all 7766
all 7767
all 7768
+ 7025 1
= 7770 590
imp 7771 89
all 7772
imp 7773 89
imp 7774 1028
= 1030 5072
imp 7776 89
all 7777
imp 7778 89
= 1035 7134
v n23
s 7781
= 169 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 297
all 7787
all 7788
s 7566
* 7790 5
s 7791
= 1046 7792
imp 7793 89
all 7794
imp 7795 89
* 1 7792
+ 7797 446
= 17 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7796 7803
imp 7804 89
imp 7805 89
imp 7789 7806
imp 7807 89
imp 7808 89
imp 258 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 1155
imp 7818 89
imp 7819 89
imp 7780 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7779 7834
imp 7835 89
imp 7775 7836
imp 7837 89
= 1177 4890
imp 7311 1253
imp 7839 7840
imp 7838 7841
all 7842
all 7843
all 7844
all 7845
all 7846
spec 1262 1222 2332
spec 7847 1022 7848
spec 7769 446 7849
spec 7663 127 7850
spec 7550 6480 7851
spec 7412 6483 7852
spec 7260 5 7853
mp 7118 7854 2332
= 7224 1
+ 597 127
s 7857
+ 765 446
s 7859
= 7860 193
refl 7858
law 7862
subst 7861 7857 765 2332 7863
+ 127 597
+ 51 7865
= 1 7860
= 7860 1
+ 7865 51
+ 446 765
+ 7870 51
= 7871 1
+ 127 6714
spec 3017 597 3023
+ 127 2712
+ 446 2263
= 7876 2391
refl 7875
law 7878
subst 7877 2712 6714 6734 7879
+ 7870 1
+ 446 6730
= 7881 7882
spec 5345 597 5346
spec 7883 51 7884
subst 7872 7875 7873 7880 7885
subst 7872 7873 7866 7874 7886
s 7865
= 1 7871
+ 7865 0
s 7890
+ 7870 0
s 7892
= 7893 193
add0 7865
law 7895
refl 7891
law 7897
subst 7894 7890 7865 7896 7898
addS 7865 0
law 7900
subst 7872 7891 7888 7899 7901
refl 7869
law 7903
subst 7889 7869 7888 7902 7904
spec 6732 127 6733
subst 7861 7857 7865 7906 7863
subst 7868 7888 7869 7905 7907
subst 7868 7869 7866 7887 7908
subst 7867 7858 7866 7909 7863
+ 6714 127
+ 6716 446
= 7912 1
+ 51 7857
+ 51 7859
= 7915 313
refl 7914
law 7917
subst 7916 7857 7865 7906 7918
+ 6716 1
+ 51 6730
= 7920 7921
spec 5601 597 5602
spec 7922 127 7923
subst 7913 7914 7866 7919 7924
= 7224 2796
refl 7001
law 7927
subst 7926 1022 6714 6751 7928
subst 7856 7911 7866 7925 7929
subst 7856 7866 7858 7910 7930
subst 7856 7858 1222 7864 7931
mp 7002 7855 7932
= 2333 1755
imp 7934 89
all 7935
imp 7936 89
+ 1760 590
= 17 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7937 7943
imp 7944 89
imp 7945 89
imp 1752 7946
imp 7947 89
imp 7948 89
imp 258 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
= 740 1087
imp 7958 89
all 7959
imp 7960 89
+ 1092 112
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
imp 1083 7970
imp 7971 89
imp 7972 89
imp 258 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
* 1085 112
s 7982
+ 7983 1
= 7984 4900
imp 7985 89
all 7986
imp 7987 89
+ 4905 7982
= 17 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7988 7994
imp 7995 89
imp 7996 89
imp 4897 7997
imp 7998 89
imp 7999 89
imp 258 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 7981 8008
spec 888 765 2332
spec 8009 112 8010
mp 7957 8011 2332
mp 7000 7933 8012
= 740 1755
imp 8014 89
all 8015
imp 8016 89
+ 1760 112
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 1752 8026
imp 8027 89
imp 8028 89
imp 258 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
* 1753 112
s 8038
+ 8039 1
= 8040 1916
imp 8041 89
all 8042
imp 8043 89
+ 1921 8038
= 17 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8044 8050
imp 8051 89
imp 8052 89
imp 1913 8053
imp 8054 89
imp 8055 89
imp 258 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8037 8064
spec 888 597 2332
spec 8065 17 8066
mp 1348 8067 2332
mp 6973 8013 8068
mp 1699 8069 2332
subst 6946 6485 6480 8070 6942
subst 6482 6485 6476 6945 8071
* 1187 1
= 6478 8073
= 7857 765
= 7126 765
imp 8076 89
all 8077
imp 8078 89
imp 8079 7124
= 6730 798
imp 8081 89
all 8082
imp 8083 89
+ 1179 112
= 8085 1084
= 169 5149
imp 8087 89
all 8088
imp 8089 89
imp 8090 297
all 8091
all 8092
* 5072 5
s 8094
= 1046 8095
imp 8096 89
all 8097
imp 8098 89
* 1 8095
+ 8100 446
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8099 8106
imp 8107 89
imp 8108 89
imp 8093 8109
imp 8110 89
imp 8111 89
imp 258 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
= 169 4966
imp 8121 89
all 8122
imp 8123 89
imp 8124 297
all 8125
all 8126
* 4890 5
s 8128
= 637 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 127
= 17 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
imp 8142 89
imp 8127 8143
imp 8144 89
imp 8145 89
imp 258 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 7199
imp 8155 89
imp 8156 89
imp 8120 8157
imp 8158 89
imp 8159 89
imp 8086 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8084 8174
imp 8175 89
imp 8080 8176
imp 8177 89
= 7268 798
imp 8179 89
all 8180
imp 8181 89
imp 8182 7266
+ 798 1
= 8184 1036
imp 8185 89
all 8186
imp 8187 89
+ 1084 112
= 8189 1047
= 169 7133
imp 8191 89
all 8192
imp 8193 89
imp 8194 297
all 8195
all 8196
* 7053 5
s 8198
= 1046 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 446
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
imp 8212 89
imp 8197 8213
imp 8214 89
imp 8215 89
imp 258 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 637 8095
imp 8225 89
all 8226
imp 8227 89
+ 8100 127
= 17 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8228 8234
imp 8235 89
imp 8236 89
imp 8093 8237
imp 8238 89
imp 8239 89
imp 258 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 7341
imp 8249 89
imp 8250 89
imp 8224 8251
imp 8252 89
imp 8253 89
imp 8190 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8188 8268
imp 8269 89
imp 8183 8270
imp 8271 89
= 7859 798
= 1023 1087
imp 8274 89
all 8275
imp 8276 89
+ 1092 597
= 17 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
imp 8285 89
imp 1083 8286
imp 8287 89
imp 8288 89
imp 258 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
* 335 597
= 8298 127
imp 6358 8299
imp 7957 8300
imp 8297 8301
imp 8273 8302
imp 8272 8303
= 7420 1036
imp 8305 89
all 8306
imp 8307 89
imp 8308 7418
+ 1036 1
= 8310 1179
imp 8311 89
all 8312
imp 8313 89
+ 1047 112
= 8315 1076
= 169 7275
imp 8317 89
all 8318
imp 8319 89
imp 8320 297
all 8321
all 8322
* 7017 5
s 8324
= 1046 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 446
= 17 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
imp 8338 89
imp 8323 8339
imp 8340 89
imp 8341 89
imp 258 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
= 637 8199
imp 8351 89
all 8352
imp 8353 89
+ 8204 127
= 17 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8354 8360
imp 8361 89
imp 8362 89
imp 8197 8363
imp 8364 89
imp 8365 89
imp 258 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 7493
imp 8375 89
imp 8376 89
imp 8350 8377
imp 8378 89
imp 8379 89
imp 8316 8380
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
imp 8391 89
all 8392
imp 8393 89
imp 8314 8394
imp 8395 89
imp 8309 8396
imp 8397 89
+ 798 590
= 8399 1036
= 7010 1050
imp 8401 89
all 8402
imp 8403 89
+ 1055 765
= 17 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8404 8410
imp 8411 89
imp 8412 89
imp 1045 8413
imp 8414 89
imp 8415 89
imp 258 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
= 1147 446
imp 7405 8425
imp 1112 8426
imp 8424 8427
imp 8400 8428
imp 8398 8429
all 8430
= 7558 1179
imp 8432 89
all 8433
imp 8434 89
imp 8435 7556
+ 1179 1
= 8437 1084
imp 8438 89
all 8439
imp 8440 89
+ 1076 112
= 8442 1038
= 169 7427
imp 8444 89
all 8445
imp 8446 89
imp 8447 297
all 8448
all 8449
* 7134 5
s 8451
= 1046 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 446
= 17 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
imp 8465 89
imp 8450 8466
imp 8467 89
imp 8468 89
imp 258 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
= 637 8325
imp 8478 89
all 8479
imp 8480 89
+ 8330 127
= 17 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8481 8487
imp 8488 89
imp 8489 89
imp 8323 8490
imp 8491 89
imp 8492 89
imp 258 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 7631
imp 8502 89
imp 8503 89
imp 8477 8504
imp 8505 89
imp 8506 89
imp 8443 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8441 8521
imp 8522 89
imp 8436 8523
imp 8524 89
+ 1036 597
= 8526 1179
= 1046 8129
imp 8528 89
all 8529
imp 8530 89
+ 8134 446
= 17 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8531 8537
imp 8538 89
imp 8539 89
imp 8127 8540
imp 8541 89
imp 8542 89
imp 258 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 6417 7090
imp 2687 8552
imp 8551 8553
imp 8527 8554
imp 8525 8555
all 8556
all 8557
= 7670 1084
imp 8559 89
all 8560
imp 8561 89
= 1036 0
imp 8562 8563
+ 1084 1
= 8565 1047
imp 8566 89
all 8567
imp 8568 89
+ 1038 112
= 8570 4966
= 169 7565
imp 8572 89
all 8573
imp 8574 89
imp 8575 297
all 8576
all 8577
* 7276 5
s 8579
= 1046 8580
imp 8581 89
all 8582
imp 8583 89
* 1 8580
+ 8585 446
= 17 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8584 8591
imp 8592 89
imp 8593 89
imp 8578 8594
imp 8595 89
imp 8596 89
imp 258 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
= 637 8452
imp 8606 89
all 8607
imp 8608 89
+ 8457 127
= 17 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 89
imp 8450 8618
imp 8619 89
imp 8620 89
imp 258 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
* 59 1076
= 8630 17
imp 8631 89
imp 1146 8632
imp 8633 89
imp 8634 89
imp 8629 8635
imp 8636 89
imp 8637 89
imp 8605 8638
imp 8639 89
imp 8640 89
imp 8571 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8569 8655
imp 8656 89
imp 8564 8657
imp 8658 89
imp 1146 7195
imp 8154 8660
imp 8120 8661
imp 8086 8662
imp 8659 8663
all 8664
all 8665
all 8666
+ 4890 1
= 8668 1047
imp 8669 89
all 8670
imp 8671 89
imp 8672 1028
+ 1047 1
= 8674 1076
imp 8675 89
all 8676
imp 8677 89
+ 4966 112
= 8679 5149
= 169 7677
imp 8681 89
all 8682
imp 8683 89
imp 8684 297
all 8685
all 8686
* 7428 5
s 8688
= 1046 8689
imp 8690 89
all 8691
imp 8692 89
* 1 8689
+ 8694 446
= 17 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8693 8700
imp 8701 89
imp 8702 89
imp 8687 8703
imp 8704 89
imp 8705 89
imp 258 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
= 637 8580
imp 8715 89
all 8716
imp 8717 89
+ 8585 127
= 17 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
imp 8726 89
imp 8578 8727
imp 8728 89
imp 8729 89
imp 258 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 1152
imp 8739 89
imp 8740 89
imp 8714 8741
imp 8742 89
imp 8743 89
imp 8680 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8678 8758
imp 8759 89
imp 8673 8760
imp 8761 89
imp 8248 1252
imp 8224 8763
imp 8190 8764
imp 8762 8765
all 8766
all 8767
all 8768
all 8769
+ 5072 1
= 8771 590
imp 8772 89
all 8773
imp 8774 89
imp 8775 1028
= 1030 1038
imp 8777 89
all 8778
imp 8779 89
= 1035 7133
= 169 7781
imp 8782 89
all 8783
imp 8784 89
imp 8785 297
all 8786
all 8787
* 7566 5
s 8789
= 1046 8790
imp 8791 89
all 8792
imp 8793 89
* 1 8790
+ 8795 446
= 17 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 8794 8801
imp 8802 89
imp 8803 89
imp 8788 8804
imp 8805 89
imp 8806 89
imp 258 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 1155
imp 8816 89
imp 8817 89
imp 8781 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8780 8832
imp 8833 89
imp 8776 8834
imp 8835 89
= 1177 1076
imp 8350 1253
imp 8837 8838
imp 8836 8839
all 8840
all 8841
all 8842
all 8843
all 8844
spec 1262 765 2332
spec 8845 597 8846
spec 8770 590 8847
spec 8667 127 8848
spec 8558 112 8849
spec 8431 17 8850
spec 8304 5 8851
mp 8178 8852 2332
mp 8075 8853 2332
mp 7957 8854 2332
mp 1348 8855 2332
mp 1699 8856 2332
refl 6475
law 8858
subst 8074 6474 112 8857 8859
subst 6479 6480 6476 8072 8860
* 5 6571
* 17 6501
* 5 8863
+ 8862 8864
= 1 6478
* 6716 8862
+ 51 798
* 112 597
* 17 8869
* 8868 8870
= 8871 1
* 51 8862
* 765 8862
+ 8873 8874
* 51 8870
* 798 8870
+ 8876 8877
= 8878 1
+ 8862 8874
+ 8870 8877
+ 8870 1
= 8881 8882
= 8877 1
* 765 6571
* 5 8885
* 798 8869
* 17 8887
= 8888 70
= 8887 1
* 17 6786
* 798 597
* 112 8892
= 8893 335
* 798 1
* 1 798
= 8895 8896
spec 66 765 2332
spec 8897 590 8898
refl 8891
law 8900
subst 8894 6786 6501 8899 8901
* 6620 590
* 112 798
* 8904 1
* 112 8895
= 8905 8906
spec 6539 765 6540
spec 8907 590 8908
* 6627 590
* 798 112
* 8911 597
* 1 597
= 8912 8913
spec 8897 17 8898
refl 8910
law 8916
subst 8914 6627 6620 8915 8917
= 1 8912
* 8911 1
* 798 335
= 8920 8921
* 1036 5
* 8923 1
* 1036 59
= 8924 8925
all 8926
spec 86 765 2332
spec 8927 17 8928
spec 8922 590 8929
subst 8919 8910 8885 8930 8917
subst 8890 8910 8903 8918 8931
subst 8890 8903 8891 8909 8932
subst 8890 8891 8863 8902 8933
refl 8886
law 8935
subst 8889 8885 8863 8934 8936
* 1606 6571
* 17 798
* 8939 1
* 17 8895
= 8940 8941
spec 6578 765 6579
spec 8942 6571 8943
* 765 5
* 8945 6571
* 798 17
* 8947 8869
* 1 8869
= 8948 8949
spec 8897 5 8898
refl 8946
law 8952
subst 8950 8945 1606 8951 8953
= 1 8948
* 8947 1
* 798 70
= 8956 8957
spec 8927 5 8928
spec 8958 6571 8959
subst 8955 8946 8874 8960 8953
subst 8884 8946 8938 8954 8961
subst 8884 8938 8886 8944 8962
subst 8884 8886 8864 8937 8963
refl 8880
law 8965
subst 8883 8874 8864 8964 8966
+ 1 8877
= 8878 8968
spec 56 8862 2332
refl 8875
law 8971
subst 8969 8873 8862 8970 8972
subst 8879 8880 8865 8967 8973
* 8868 1
+ 55 8895
= 8975 8976
spec 5702 765 5703
spec 8977 8862 8978
subst 8872 8875 8865 8974 8979
* 6716 6474
* 8868 6477
= 8982 8975
= 6477 1
* 6499 590
spec 6815 590 6816
= 6477 8913
refl 6474
law 8988
subst 8987 69 6499 6707 8989
subst 8984 8985 8862 8986 8990
refl 8981
law 8992
subst 8983 6474 8862 8991 8993
* 1 6477
= 6478 8995
= 1187 1
+ 1 798
= 8184 8998
spec 15 765 2332
spec 8999 51 9000
= 1 2909
= 2909 1
= 3874 193
add0 765
law 9005
refl 6738
law 9007
subst 9004 4082 765 9006 9008
addS 765 0
law 9010
subst 9003 6738 1222 9009 9011
refl 2263
law 9013
subst 9002 2263 1222 9012 9014
subst 8997 2263 6716 9001 9015
subst 8996 1222 6716 9016 8859
subst 6479 8981 8867 8994 9017
subst 6479 8867 8865 8980 9018
subst 8866 6475 8865 9019 8859
* 6502 6499
* 597 798
+ 597 9022
* 9023 6503
= 9024 1
* 590 6499
* 6501 6499
+ 9026 9027
* 597 6503
* 9022 6503
+ 9029 9030
= 9031 1
+ 8862 9027
+ 8870 9030
= 9034 8882
= 9030 1
* 5 6620
* 590 9037
* 17 8904
* 597 9039
= 9040 1
* 590 6620
* 5 9042
* 597 8904
* 17 9044
= 9045 70
= 9044 1
* 6571 765
* 8869 1
* 112 5646
= 9049 9050
spec 6539 590 6540
spec 9051 765 9052
* 6583 765
* 597 112
* 9055 798
= 9056 8896
= 5646 8913
spec 66 590 2332
spec 9058 17 9059
refl 9054
law 9061
subst 9057 6583 6571 9060 9062
= 1 9056
* 9055 1
* 597 335
= 9065 9066
* 8945 1
* 765 59
= 9068 9069
all 9070
spec 86 590 2332
spec 9071 17 9072
spec 9067 765 9073
subst 9064 9054 9042 9074 9062
subst 9047 9054 9048 9063 9075
subst 9047 9048 8863 9053 9076
refl 9043
law 9078
subst 9046 9042 8863 9077 9079
* 1543 6620
* 17 5646
= 5852 9082
spec 6578 590 6579
spec 9083 6620 9084
* 4626 6620
* 6607 8904
* 1 8904
= 9087 9088
spec 9058 5 9059
refl 9086
law 9091
subst 9089 4626 1543 9090 9092
= 1 9087
* 6607 1
* 597 70
= 9095 9096
spec 9071 5 9072
spec 9097 6620 9098
subst 9094 9086 9038 9099 9092
subst 9041 9086 9081 9093 9100
subst 9041 9081 9043 9085 9101
subst 9041 9043 8864 9080 9102
* 765 6499
* 590 9104
* 798 6503
* 597 9106
= 9107 5646
= 9106 1
* 5 6627
* 17 8911
= 9111 70
refl 9110
law 9113
subst 9112 6627 6620 8915 9114
* 1606 17
spec 8942 17 8943
* 8945 17
* 8947 112
= 9119 1636
refl 9118
law 9121
subst 9120 8945 1606 8951 9122
= 1 9119
spec 8958 17 8959
subst 9124 9118 9104 9125 9122
subst 9109 9118 9116 9123 9126
subst 9109 9116 9110 9117 9127
subst 9109 9110 9037 9115 9128
refl 9105
law 9130
subst 9108 9104 9037 9129 9131
* 9022 1
* 597 8895
= 9133 9134
spec 9071 765 9072
spec 9135 6499 9136
subst 9036 9105 9038 9132 9137
subst 9036 9038 8864 9103 9138
refl 9033
law 9140
subst 9035 9027 8864 9139 9141
+ 1 9030
= 9031 9143
= 9029 1
* 5 6583
* 17 9055
= 9147 70
refl 9146
law 9149
subst 9148 6583 6571 9060 9150
* 1543 17
spec 9083 17 9084
* 4626 17
* 6607 112
= 9155 1636
refl 9154
law 9157
subst 9156 4626 1543 9090 9158
= 1 9155
spec 9097 17 9098
subst 9160 9154 9026 9161 9158
subst 9145 9154 9152 9159 9162
subst 9145 9152 9146 9153 9163
subst 9145 9146 8862 9151 9164
refl 9028
law 9166
subst 9144 9026 8862 9165 9167
subst 9032 9033 8865 9142 9168
* 9023 1
+ 5646 9133
= 9170 9171
+ 765 5
* 9173 1
+ 6612 59
= 9174 9175
all 9176
spec 80 590 2332
spec 9177 6501 9178
spec 9172 6499 9179
subst 9025 9028 8865 9169 9180
* 6502 69
* 9023 430
= 9183 9170
refl 9182
law 9185
subst 9184 69 6499 6707 9186
= 6472 6711
= 6453 1
* 6716 590
* 8868 597
= 9191 1
* 51 590
+ 9193 6786
* 51 597
+ 9195 8892
= 9196 1
+ 590 6786
+ 597 8892
= 9199 2620
refl 9198
law 9201
subst 9200 6786 6501 8899 9202
+ 1 8892
= 9196 9204
spec 56 590 2332
refl 9194
law 9207
subst 9205 9193 590 9206 9208
subst 9197 9198 6502 9203 9209
spec 8977 590 8978
subst 9192 9194 6502 9210 9211
= 6453 8913
refl 6447
law 9214
subst 9213 1222 6716 9016 9215
subst 9189 9190 6502 9212 9216
* 6447 69
refl 9218
law 9219
subst 9188 6447 6502 9217 9220
subst 6473 9182 9021 9187 9221
subst 6473 9021 8865 9181 9222
subst 6473 8865 6475 9020 9223
subst 6473 6475 6476 8861 9224
subst 6471 69 193 2332 9225
mp 6452 6468 9226
mp 6449 2332 9227
intro 9228
gen 9229
mp 6376 6446 9230
intro 9231
dne 9232
mp 6373 2332 9233
intro 9234
gen 9235
mp 6369 6370 9236
intro 9237
dne 9238
mp 6367 2332 9239
intro 9240
gen 9241
mp 6360 6361 9242
intro 9243
dne 9244
mp 6364 2332 9245
intro 9246
gen 9247
mp 6360 6361 9248
intro 9249
dne 9250
mp 6347 2332 9251
intro 9252
gen 9253
mp 1310 6344 9254
intro 9255
dne 9256
mp 2185 2332 9257
intro 9258
= 646 6346
imp 1738 191
imp 1804 1272
imp 9262 89
imp 9263 89
imp 1780 9264
imp 9265 89
imp 9266 89
imp 1745 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 1743 9281
imp 9282 89
imp 9261 9283
imp 9284 89
imp 9285 191
imp 1738 9286
= 2333 17
imp 9288 89
all 9289
imp 9290 89
imp 9291 191
= 25 590
imp 9293 89
all 9294
imp 9295 89
= 1177 798
imp 3112 1275
imp 9298 89
imp 9299 89
imp 9297 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9296 9314
imp 9315 89
imp 9292 9316
imp 9317 89
imp 9318 191
imp 9291 9319
all 9320
spec 1300 112 2332
spec 9321 17 9322
spec 9287 5 9323
mp 1305 9324 2332
mp 1402 9325 2332
subst 3945 5 0 9326 4270
* 636 0
* 1 380
= 9328 9329
imp 1904 191
imp 1941 1877
imp 9332 89
imp 9333 89
imp 1906 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 642 9348
imp 9349 89
imp 9331 9350
imp 9351 89
imp 9352 191
imp 1904 9353
+ 4317 1
= 9355 17
imp 9356 89
all 9357
imp 9358 89
imp 9359 191
= 25 848
imp 9361 89
all 9362
imp 9363 89
= 1177 1187
= 1046 4900
imp 9366 89
all 9367
imp 9368 89
+ 4905 446
= 17 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 9369 9375
imp 9376 89
imp 9377 89
imp 4897 9378
imp 9379 89
imp 9380 89
imp 258 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 1275
imp 9390 89
imp 9391 89
imp 9365 9392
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
imp 9364 9406
imp 9407 89
imp 9360 9408
imp 9409 89
imp 9410 191
imp 9359 9411
all 9412
spec 1300 380 2332
spec 9413 168 9414
spec 9354 1 9415
= 1900 6
imp 9417 89
all 9418
imp 9419 89
imp 6339 9420
spec 175 380 2332
spec 9421 17 9422
mp 1305 9423 2332
mp 2082 9416 9424
mp 2182 9425 2332
subst 3360 1 0 9426 3369
= 9328 1
* 0 168
* 0 380
= 1 9430
= 9430 1
+ 51 17
* 0 9433
spec 49 9433 2332
= 9430 48
= 380 1
= 113 3325
spec 15 17 2332
spec 9438 51 9439
= 1 4378
= 4378 1
s 4261
= 3852 193
add0 17
law 9445
refl 9443
law 9447
subst 9444 4261 17 9446 9448
addS 17 0
law 9450
subst 9442 9443 168 9449 9451
refl 4291
law 9453
subst 9441 4291 168 9452 9454
subst 9437 4291 9433 9440 9455
refl 9429
law 9457
subst 9436 168 9433 9456 9458
subst 9432 9434 0 9435 9459
subst 9431 9429 0 9460 9458
+ 51 112
* 9462 0
mul0 9462
law 9464
* 1 0
= 9328 9466
= 636 1
= 128 2794
spec 15 112 2332
spec 9469 51 9470
= 1 2983
= 2983 1
= 3969 193
add0 112
law 9475
refl 3852
law 9477
subst 9474 3851 112 9476 9478
addS 112 0
law 9480
subst 9473 3852 380 9479 9481
refl 4378
law 9483
subst 9472 4378 380 9482 9484
subst 9468 4378 9462 9471 9485
* 380 0
refl 9487
law 9488
subst 9467 380 9462 9486 9489
subst 9428 9463 0 9465 9490
subst 9428 0 9429 9461 9491
subst 9330 0 1 9427 9492
subst 9260 0 5 9327 9493
mp 2185 2332 9494
intro 9495
mp 6335 9259 9496
intro 9497
dne 9498
intro 9499
intro 9500
gen 9501
gen 9502
gen 9503
gen 9504
mp 2191 6334 9505
intro 9506
+ 6345 1
= 9508 148
imp 9509 89
all 9510
imp 9511 89
= 2149 6345
imp 9513 89
all 9514
imp 9515 89
* 446 112
s 9517
+ 9518 1
= 9519 6362
imp 9520 89
all 9521
imp 9522 89
+ 6362 1
= 9524 5
imp 9525 89
all 9526
imp 9527 89
= 9519 5
imp 9529 89
all 9530
imp 9531 89
imp 9528 9532
imp 9523 9533
* 590 127
s 9535
+ 9536 1
= 9537 17
imp 9538 89
all 9539
imp 9540 89
= 9537 5
imp 9542 89
all 9543
imp 9544 89
imp 108 9545
imp 9541 9546
all 9547
s 148
spec 125 9549 2332
spec 9548 2183 9550
spec 9534 70 9551
+ 146 51
+ 9553 1
= 9554 6345
imp 9555 89
all 9556
imp 9557 89
= 2149 9553
imp 9559 89
all 9560
imp 9561 89
+ 9517 51
= 9519 9563
imp 9564 89
all 9565
imp 9566 89
+ 9563 1
= 9568 5
imp 9569 89
all 9570
imp 9571 89
imp 9572 9532
imp 9567 9573
+ 148 51
spec 9548 9575 9550
spec 9574 2183 9576
= 9549 9575
= 2148 1
imp 9579 9532
spec 110 9549 2332
spec 9580 9575 9581
* 5 112
+ 51 9583
= 1 9553
= 9553 1
+ 9583 51
* 17 127
+ 9588 1
+ 1 9588
= 9589 9590
spec 15 9583 2332
spec 9591 51 9592
= 9553 2837
= 5952 5773
spec 66 112 2332
spec 9595 5 9596
refl 9575
law 9598
subst 9594 148 9583 9597 9599
subst 9586 9587 9584 9593 9600
subst 9585 9575 9584 9601 9599
s 9583
+ 9588 51
= 1 9604
= 9604 1
+ 9583 0
s 9607
+ 9588 0
s 9609
= 9610 193
add0 9583
law 9612
refl 9608
law 9614
subst 9611 9607 9583 9613 9615
addS 9583 0
law 9617
subst 9606 9608 9603 9616 9618
refl 9587
law 9620
subst 9605 9587 9603 9619 9621
= 2148 193
refl 9549
law 9624
subst 9623 148 9583 9597 9625
subst 9579 9603 9587 9622 9626
subst 9579 9587 9584 9593 9627
subst 9579 9584 9575 9602 9628
mp 9578 9582 9629
mp 9562 9577 9630
+ 146 17
+ 9632 1
= 9633 6345
imp 9634 89
all 9635
imp 9636 89
= 9554 9632
imp 9638 89
all 9639
imp 9640 89
+ 9517 112
= 9568 9642
imp 9643 89
all 9644
imp 9645 89
+ 9642 1
= 9647 5
imp 9648 89
all 9649
imp 9650 89
imp 9651 9572
imp 9646 9652
+ 9535 51
+ 9654 1
= 9655 17
imp 9656 89
all 9657
imp 9658 89
= 9655 5
imp 9660 89
all 9661
imp 9662 89
imp 108 9663
imp 9659 9664
all 9665
+ 148 5
spec 125 9575 2332
spec 9666 9667 9668
spec 9653 2183 9669
= 147 146
imp 9671 89
all 9672
imp 9673 89
+ 9517 1
= 9675 9517
imp 9676 89
all 9677
imp 9678 89
+ 9517 5
= 9568 9680
imp 9681 89
all 9682
imp 9683 89
imp 326 9684
imp 9679 9685
+ 9535 1
= 9687 9535
imp 9688 89
all 9689
imp 9690 89
+ 9535 17
+ 9692 1
+ 9535 5
= 9693 9694
imp 9695 89
all 9696
imp 9697 89
imp 108 9698
imp 9691 9699
all 9700
+ 6784 1
= 9702 112
imp 9703 89
all 9704
imp 9705 89
+ 6784 17
+ 9707 1
= 9708 135
imp 9709 89
all 9710
imp 9711 89
imp 108 9712
imp 9706 9713
all 9714
all 9715
spec 144 148 2332
spec 9716 148 9717
spec 9701 51 9718
spec 9686 5 9719
spec 92 148 2332
mp 9674 9720 9721
mp 322 9722 2332
mp 9641 9670 9723
= 9667 2183
= 9632 1
imp 9726 9651
spec 110 9667 2332
spec 9727 2183 9728
+ 5 9583
= 1 6345
= 6345 1
* 9462 5
* 2975 17
= 9734 1
+ 244 148
+ 6908 146
= 9737 1
+ 5 148
+ 17 146
= 9740 25
refl 9739
law 9742
subst 9741 148 9583 9597 9743
+ 1 146
= 9737 9745
spec 56 5 2332
refl 9736
law 9748
subst 9746 244 5 9747 9749
subst 9738 9739 9730 9744 9750
* 2975 1
+ 55 5952
= 9752 9753
spec 5702 112 5703
spec 9754 5 9755
subst 9735 9736 9730 9751 9756
= 6345 6902
refl 2183
law 9759
subst 9758 380 9462 9486 9760
subst 9732 9733 9730 9757 9761
subst 9731 2183 9730 9762 9760
+ 9583 5
spec 9591 5 9592
= 9632 42
refl 9667
law 9767
subst 9766 148 9583 9597 9768
subst 9726 9764 9730 9765 9769
subst 9726 9730 2183 9763 9770
mp 9725 9729 9771
mp 9637 9724 9772
mp 9558 9631 9773
mp 9516 9552 9774
= 9524 6204
imp 9776 89
all 9777
imp 9778 89
imp 121 9779
imp 1738 9780
* 848 17
+ 9782 1
= 9783 4609
imp 9784 89
all 9785
imp 9786 89
imp 108 9787
imp 3082 9788
all 9789
= 1023 112
imp 9791 89
all 9792
imp 9793 89
+ 6483 1
= 9795 148
imp 9796 89
all 9797
imp 9798 89
imp 108 9799
imp 9794 9800
all 9801
all 9802
spec 157 380 2332
spec 9803 17 9804
spec 9790 5 9805
spec 9781 1 9806
mp 1305 9807 2332
mp 108 9808 2332
mp 9512 9775 9809
intro 9810
intro 9811
intro 9812
gen 9813
gen 9814
gen 9815
gen 9816
mp 2160 9507 9817
intro 9818
s 380
+ 9820 1
= 9821 17
imp 9822 89
all 9823
imp 9824 89
imp 9825 191
= 25 380
imp 9827 89
all 9828
imp 9829 89
= 1177 848
= 1046 2028
imp 9832 89
all 9833
imp 9834 89
+ 2033 446
= 17 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9835 9841
imp 9842 89
imp 9843 89
imp 2025 9844
imp 9845 89
imp 9846 89
imp 258 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 1275
imp 9856 89
imp 9857 89
imp 9831 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9830 9872
imp 9873 89
imp 9826 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
all 9879
imp 2146 9880
all 9881
imp 322 191
= 25 0
imp 9884 89
all 9885
imp 9886 89
= 1177 0
= 1046 245
imp 9889 89
all 9890
imp 9891 89
+ 250 446
= 17 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9892 9898
imp 9899 89
imp 9900 89
imp 300 9901
imp 9902 89
imp 9903 89
imp 258 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 1275
imp 9913 89
imp 9914 89
imp 9888 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9887 9929
imp 9930 89
imp 9883 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
all 9936
ind 2146
imp 326 1648
imp 216 89
all 9940
imp 9941 89
= 1650 0
imp 9912 1708
imp 9944 89
imp 9945 89
imp 9943 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9942 9960
imp 9961 89
imp 9939 9962
imp 9963 89
spec 9934 0 2332
imp 326 9964
spec 1731 0 2332
spec 9966 1 9967
imp 6382 326
imp 97 9969
spec 210 0 2332
spec 9970 1 9971
mp 97 9972 3181
subst 191 0 1 2332 3308
mp 191 2332 9974
intro 9975
mp 6382 9973 9976
mp 326 9968 9977
mp 9964 9965 9978
intro 9979
mp 9936 2332 9980
intro 9981
imp 326 1450
imp 9912 1985
imp 9984 89
imp 9985 89
imp 9943 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 9942 10000
imp 10001 89
imp 9983 10002
imp 10003 89
spec 9934 51 2332
subst 3360 1 0 2332 3369
spec 1541 0 2332
subst 10004 0 1 10006 10007
mp 10004 10005 10008
intro 10009
mp 9936 2332 10010
intro 10011
mp 192 9982 10012
intro 10013
dne 10014
gen 10015
mp 9937 9938 10016
spec 198 1 2332
mp 192 10018 2332
= 2078 112
imp 10020 89
all 10021
imp 10022 89
imp 10023 191
= 113 636
imp 10025 89
all 10026
imp 10027 89
= 1312 1022
imp 2112 1406
imp 10030 89
imp 10031 89
imp 10029 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10028 10046
imp 10047 89
imp 10024 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
= 637 17
imp 10054 89
all 10055
imp 10056 89
imp 10057 191
= 25 127
imp 10059 89
all 10060
imp 10061 89
= 1177 597
imp 1348 1275
imp 10064 89
imp 10065 89
imp 10063 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10062 10080
imp 10081 89
imp 10058 10082
imp 10083 89
imp 10084 89
all 10085
= 1046 17
imp 10087 89
all 10088
imp 10089 89
imp 10090 191
= 1177 765
imp 1780 1275
imp 10093 89
imp 10094 89
imp 10092 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 3202 10109
imp 10110 89
imp 10091 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
spec 10116 1 2332
= 1900 127
imp 10118 89
all 10119
imp 10120 89
imp 10121 191
= 128 638
imp 10123 89
all 10124
imp 10125 89
= 1744 1222
imp 1941 9264
imp 10128 89
imp 10129 89
imp 10127 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10126 10144
imp 10145 89
imp 10122 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
= 1046 380
imp 10152 89
all 10153
imp 10154 89
imp 10155 191
= 740 446
imp 10157 89
all 10158
imp 10159 89
= 2017 765
imp 1780 2056
imp 10162 89
imp 10163 89
imp 10161 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10160 10178
imp 10179 89
imp 10156 10180
imp 10181 89
imp 10182 89
all 10183
imp 9318 89
all 10185
imp 10186 89
spec 10187 6 2332
= 9355 446
imp 10189 89
all 10190
imp 10191 89
imp 10192 191
= 2391 848
imp 10194 89
all 10195
imp 10196 89
= 2396 1187
imp 9389 3115
imp 10199 89
imp 10200 89
imp 10198 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10197 10215
imp 10216 89
imp 10193 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10121 216
imp 1804 1948
imp 10224 89
imp 10225 89
imp 1941 10226
imp 10227 89
imp 10228 89
imp 10127 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10126 10243
imp 10244 89
imp 10223 10245
imp 10246 89
spec 10220 8 2332
= 9355 5
imp 10249 89
all 10250
imp 10251 89
= 18 0
imp 10252 10253
= 8 848
imp 10255 89
all 10256
imp 10257 89
= 1650 1187
* 59 3495
= 10260 17
imp 10261 89
imp 1146 10262
imp 10263 89
imp 10264 89
imp 1699 10265
imp 10266 89
imp 10267 89
imp 9389 10268
imp 10269 89
imp 10270 89
imp 10259 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10258 10285
imp 10286 89
imp 10254 10287
imp 10288 89
= 1 127
refl 112
law 10291
subst 10290 112 168 2332 10292
= 1046 112
imp 10294 89
all 10295
imp 10296 89
imp 10297 1306
= 113 446
imp 10299 89
all 10300
imp 10301 89
= 1312 765
imp 1780 1381
imp 10304 89
imp 10305 89
imp 10303 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10302 10320
imp 10321 89
imp 10298 10322
imp 10323 89
= 2333 127
imp 10325 89
all 10326
imp 10327 89
imp 10328 2857
= 128 590
imp 10330 89
all 10331
imp 10332 89
= 1744 798
imp 3112 3057
imp 10335 89
imp 10336 89
imp 10334 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10333 10351
imp 10352 89
imp 10329 10353
imp 10354 89
= 2333 636
imp 10356 89
all 10357
imp 10358 89
imp 10359 191
= 637 590
imp 10361 89
all 10362
imp 10363 89
= 1838 798
imp 3112 1877
imp 10366 89
imp 10367 89
imp 10365 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10364 10382
imp 10383 89
imp 10360 10384
imp 10385 89
= 9355 636
imp 10387 89
all 10388
imp 10389 89
imp 10390 9884
= 637 848
imp 10392 89
all 10393
imp 10394 89
= 1838 1187
+ 590 127
* 59 10397
= 10398 17
imp 10399 89
imp 1146 10400
imp 10401 89
imp 10402 89
imp 1874 10403
imp 10404 89
imp 10405 89
imp 9389 10406
imp 10407 89
imp 10408 89
imp 10396 10409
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
imp 10395 10423
imp 10424 89
imp 10391 10425
imp 10426 89
imp 10386 10427
imp 10355 10428
= 1023 446
imp 10430 89
all 10431
imp 10432 89
imp 10433 1306
= 2391 597
imp 10435 89
all 10436
imp 10437 89
= 2396 1036
imp 1075 3547
imp 10440 89
imp 10441 89
imp 10439 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10438 10456
imp 10457 89
imp 10434 10458
imp 10459 89
= 1023 638
imp 10461 89
all 10462
imp 10463 89
imp 10464 191
= 1046 597
imp 10466 89
all 10467
imp 10468 89
= 4720 1036
imp 4782 1272
imp 10471 89
imp 10472 89
imp 1075 10473
imp 10474 89
imp 10475 89
imp 10470 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10469 10490
imp 10491 89
imp 10465 10492
imp 10493 89
s 1022
+ 10495 1
= 10496 638
imp 10497 89
all 10498
imp 10499 89
imp 10500 216
= 1046 1022
imp 10502 89
all 10503
imp 10504 89
= 4720 1321
= 1046 5082
imp 10507 89
all 10508
imp 10509 89
+ 5087 446
= 17 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10510 10516
imp 10517 89
imp 10518 89
imp 5079 10519
imp 10520 89
imp 10521 89
imp 258 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 4782 1948
imp 10531 89
imp 10532 89
imp 10530 10533
imp 10534 89
imp 10535 89
imp 10506 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10505 10550
imp 10551 89
imp 10501 10552
imp 10553 89
imp 10494 10554
imp 10460 10555
all 10556
= 7010 112
imp 10558 89
all 10559
imp 10560 89
imp 10561 1306
= 113 765
imp 10563 89
all 10564
imp 10565 89
= 1312 1179
imp 8551 1381
imp 10568 89
imp 10569 89
imp 10567 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10566 10584
imp 10585 89
imp 10562 10586
imp 10587 89
= 7010 380
imp 10589 89
all 10590
imp 10591 89
imp 10592 191
= 740 765
imp 10594 89
all 10595
imp 10596 89
= 2017 1179
imp 8551 2056
imp 10599 89
imp 10600 89
imp 10598 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10597 10615
imp 10616 89
imp 10593 10617
imp 10618 89
s 1222
+ 10620 1
= 10621 380
imp 10622 89
all 10623
imp 10624 89
imp 10625 216
= 740 1222
imp 10627 89
all 10628
imp 10629 89
= 2017 1753
imp 7543 2115
imp 10632 89
imp 10633 89
imp 10631 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10630 10648
imp 10649 89
imp 10626 10650
imp 10651 89
imp 10619 10652
imp 10588 10653
all 10654
all 10655
spec 2141 127 2332
spec 10656 17 10657
spec 10557 5 10658
spec 10429 1 10659
mp 10324 10660 2332
mp 10182 10661 2332
subst 10289 168 112 10293 10662
mp 10247 10248 10663
intro 10664
mp 10222 2332 10665
intro 10666
gen 10667
mp 10184 10188 10668
intro 10669
dne 10670
mp 10151 2332 10671
intro 10672
gen 10673
mp 10086 10117 10674
intro 10675
dne 10676
mp 10053 2332 10677
intro 10678
gen 10679
mp 196 10019 10680
intro 10681
dne 10682
mp 9879 2332 10683
intro 10684
+ 281 1
= 10686 5
imp 10687 89
all 10688
imp 10689 89
imp 10690 1450
= 8 168
imp 10692 89
all 10693
imp 10694 89
= 1650 638
= 169 1321
imp 10697 89
all 10698
imp 10699 89
imp 10700 297
all 10701
all 10702
* 10620 5
s 10704
= 1046 10705
imp 10706 89
all 10707
imp 10708 89
* 1 10705
+ 10710 446
= 17 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10709 10716
imp 10717 89
imp 10718 89
imp 10703 10719
imp 10720 89
imp 10721 89
imp 258 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 1985
imp 10731 89
imp 10732 89
imp 10696 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10695 10747
imp 10748 89
imp 10691 10749
imp 10750 89
spec 9877 51 2332
= 9821 5
imp 10753 89
all 10754
imp 10755 89
imp 10756 1450
= 8 380
imp 10758 89
all 10759
imp 10760 89
= 1650 848
imp 9855 1985
imp 10763 89
imp 10764 89
imp 10762 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10761 10779
imp 10780 89
imp 10757 10781
imp 10782 89
spec 1541 6 2332
subst 10783 0 1 10006 10784
mp 10751 10752 10785
intro 10786
mp 9879 2332 10787
intro 10788
mp 192 10685 10789
intro 10790
dne 10791
gen 10792
intro 10793
gen 10794
mp 9882 10017 10795
mp 2147 9819 10796
intro 10797
= 112 17
imp 10799 89
= 17 112
imp 10801 89
imp 2882 89
= 637 5
imp 10804 89
all 10805
imp 10806 89
imp 10803 10807
imp 710 10808
spec 210 17 2332
spec 10809 112 10810
mp 1311 10811 6344
subst 3047 17 112 2332 3179
mp 10799 2332 10813
intro 10814
mp 10802 10812 10815
imp 1904 10253
imp 1874 10265
imp 10818 89
imp 10819 89
imp 1941 10820
imp 10821 89
imp 10822 89
imp 1906 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 642 10837
imp 10838 89
imp 10817 10839
imp 10840 89
imp 1832 1306
imp 1874 1378
imp 10843 89
imp 10844 89
imp 1780 10845
imp 10846 89
imp 10847 89
imp 1839 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 1837 10862
imp 10863 89
imp 10842 10864
imp 10865 89
+ 636 5
= 10867 446
imp 3082 2389
imp 3112 2468
imp 10870 89
imp 10871 89
imp 3088 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 3087 10886
imp 10887 89
imp 10869 10888
imp 10889 89
= 2333 638
imp 10891 89
all 10892
imp 10893 89
imp 10894 191
= 1046 590
imp 10896 89
all 10897
imp 10898 89
= 4720 798
imp 3112 10473
imp 10901 89
imp 10902 89
imp 10900 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10899 10917
imp 10918 89
imp 10895 10919
imp 10920 89
= 9355 638
imp 10922 89
all 10923
imp 10924 89
= 113 0
imp 10925 10926
= 1046 848
imp 10928 89
all 10929
imp 10930 89
= 4720 1187
* 59 7857
= 10933 17
imp 10934 89
imp 1146 10935
imp 10936 89
imp 10937 89
imp 4782 10938
imp 10939 89
imp 10940 89
imp 9389 10941
imp 10942 89
imp 10943 89
imp 10932 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10931 10958
imp 10959 89
imp 10927 10960
imp 10961 89
imp 10921 10962
imp 10890 10963
imp 10868 10964
+ 638 17
= 10966 590
imp 1027 1306
imp 1075 4819
imp 10969 89
imp 10970 89
imp 1037 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 1034 10985
imp 10986 89
imp 10968 10987
imp 10988 89
= 1023 848
imp 10990 89
all 10991
imp 10992 89
imp 10993 191
= 2333 597
imp 10995 89
all 10996
imp 10997 89
= 4852 1036
imp 1075 4928
imp 11000 89
imp 11001 89
imp 10999 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 10998 11016
imp 11017 89
imp 10994 11018
imp 11019 89
= 10496 848
imp 11021 89
all 11022
imp 11023 89
imp 11024 216
= 2333 1022
imp 11026 89
all 11027
imp 11028 89
= 4852 1321
imp 4925 1948
imp 11031 89
imp 11032 89
imp 10530 11033
imp 11034 89
imp 11035 89
imp 11030 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11029 11050
imp 11051 89
imp 11025 11052
imp 11053 89
imp 11020 11054
imp 10989 11055
imp 10967 11056
all 11057
+ 848 17
= 11059 597
= 7010 597
imp 11061 89
all 11062
imp 11063 89
imp 11064 1306
= 2620 765
imp 11066 89
all 11067
imp 11068 89
= 2625 1179
imp 8551 2690
imp 11071 89
imp 11072 89
imp 11070 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11069 11087
imp 11088 89
imp 11065 11089
imp 11090 89
= 7010 1022
imp 11092 89
all 11093
imp 11094 89
imp 11095 191
= 1023 765
imp 11097 89
all 11098
imp 11099 89
= 5034 1179
imp 8551 5110
imp 11102 89
imp 11103 89
imp 11101 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11100 11118
imp 11119 89
imp 11096 11120
imp 11121 89
= 10621 1022
imp 11123 89
all 11124
imp 11125 89
imp 11126 216
= 1023 1222
imp 11128 89
all 11129
imp 11130 89
= 5034 1753
imp 5107 1948
imp 11133 89
imp 11134 89
imp 7543 11135
imp 11136 89
imp 11137 89
imp 11132 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11131 11152
imp 11153 89
imp 11127 11154
imp 11155 89
imp 11122 11156
imp 11091 11157
imp 11060 11158
all 11159
all 11160
= 1733 765
= 7126 127
imp 11163 89
all 11164
imp 11165 89
imp 11166 1306
= 128 798
imp 11168 89
all 11169
imp 11170 89
= 1744 1084
imp 8120 1807
imp 11173 89
imp 11174 89
imp 11172 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11171 11189
imp 11190 89
imp 11167 11191
imp 11192 89
= 7126 636
imp 11194 89
all 11195
imp 11196 89
imp 11197 191
= 637 798
imp 11199 89
all 11200
imp 11201 89
= 1838 1084
imp 8120 1877
imp 11204 89
imp 11205 89
imp 11203 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11202 11220
imp 11221 89
imp 11198 11222
imp 11223 89
= 7003 636
imp 11225 89
all 11226
imp 11227 89
imp 11228 216
= 637 1187
imp 11230 89
all 11231
imp 11232 89
= 1838 1085
imp 7052 1951
imp 11235 89
imp 11236 89
imp 11234 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11233 11251
imp 11252 89
imp 11229 11253
imp 11254 89
imp 11224 11255
imp 11193 11256
imp 11162 11257
all 11258
all 11259
all 11260
spec 1979 127 2332
spec 11261 112 11262
spec 11161 1 11263
spec 11058 17 11264
spec 10965 5 11265
mp 2013 11266 2332
mp 3078 11267 2332
mp 10866 11268 2332
mp 10841 2332 11269
intro 11270
gen 11271
mp 2015 10816 11272
intro 11273
dne 11274
mp 2136 2332 11275
intro 11276
= 1 18
= 13 51
= 740 112
imp 11280 89
all 11281
imp 11282 89
imp 11283 1450
= 113 112
imp 11285 89
all 11286
imp 11287 89
= 1312 590
imp 1372 1517
imp 11290 89
imp 11291 89
imp 1214 11292
imp 11293 89
imp 11294 89
imp 11289 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11288 11309
imp 11310 89
imp 11284 11311
imp 11312 89
imp 11283 1306
imp 1214 1381
imp 11315 89
imp 11316 89
imp 11289 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11288 11331
imp 11332 89
imp 11314 11333
imp 11334 89
= 637 127
imp 11336 89
all 11337
imp 11338 89
imp 11339 2857
= 128 127
imp 11341 89
all 11342
imp 11343 89
= 1744 597
imp 1348 3057
imp 11346 89
imp 11347 89
imp 11345 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11344 11362
imp 11363 89
imp 11340 11364
imp 11365 89
imp 11339 191
imp 1348 9264
imp 11368 89
imp 11369 89
imp 11345 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11344 11384
imp 11385 89
imp 11367 11386
imp 11387 89
imp 11388 3359
imp 11366 11389
= 1046 446
imp 11391 89
all 11392
imp 11393 89
imp 11394 1306
= 2391 446
imp 11396 89
all 11397
imp 11398 89
= 2396 765
imp 1780 3547
imp 11401 89
imp 11402 89
imp 11400 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11399 11417
imp 11418 89
imp 11395 11419
imp 11420 89
imp 11394 191
imp 1780 3115
imp 11423 89
imp 11424 89
imp 11400 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11399 11439
imp 11440 89
imp 11422 11441
imp 11442 89
imp 11443 104
imp 11421 11444
all 11445
= 2333 112
imp 11447 89
all 11448
imp 11449 89
imp 11450 1306
= 113 590
imp 11452 89
all 11453
imp 11454 89
= 1312 798
imp 3112 1381
imp 11457 89
imp 11458 89
imp 11456 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11455 11473
imp 11474 89
imp 11451 11475
imp 11476 89
imp 11450 191
imp 3112 1406
imp 11479 89
imp 11480 89
imp 11456 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11455 11495
imp 11496 89
imp 11478 11497
imp 11498 89
imp 11499 104
imp 11477 11500
all 11501
all 11502
spec 1432 17 2332
spec 11503 17 11504
spec 11446 5 11505
spec 11390 51 11506
= 7 127
imp 11508 89
all 11509
imp 11510 89
imp 11511 2857
= 1744 127
imp 1487 3057
imp 11514 89
imp 11515 89
imp 11513 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 710 11530
imp 11531 89
imp 11512 11532
imp 11533 89
subst 11534 112 17 2332 2332
mp 11335 11507 11535
spec 2006 17 2332
mp 11313 11536 11537
subst 3945 5 51 11538 4270
= 313 51
imp 1898 191
imp 1832 11541
spec 9321 168 9322
spec 11542 1 11543
= 7 636
imp 11545 89
all 11546
imp 11547 89
subst 10290 112 17 2332 10292
spec 92 168 2332
subst 11548 17 112 11549 11550
mp 2011 11544 11551
mp 2077 11552 2332
subst 3360 1 0 11553 3369
add0 51
law 11555
subst 11540 0 1 11554 11556
subst 11279 51 5 11539 11557
refl 8
law 11559
subst 11278 8 51 11558 11560
imp 11548 1450
= 1838 127
imp 1874 1517
imp 11564 89
imp 11565 89
imp 1487 11566
imp 11567 89
imp 11568 89
imp 11563 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 10807 11583
imp 11584 89
imp 11562 11585
imp 11586 89
= 380 193
refl 168
law 11589
subst 11588 17 112 11549 11590
spec 2006 168 2332
subst 11587 168 380 11591 11592
subst 9352 51 8 11561 11593
mp 2136 2332 11594
intro 11595
mp 10800 11277 11596
intro 11597
dne 11598
mp 2136 2332 11599
intro 11600
= 13 0
= 2 0
= 113 380
imp 11604 89
all 11605
imp 11606 89
imp 710 6339
imp 1738 11608
imp 108 2337
imp 9291 11610
all 11611
spec 125 380 2332
spec 11612 17 11613
spec 11609 168 11614
mp 1305 11615 2332
spec 102 17 2332
mp 11607 11616 11617
mp 2011 11544 11618
mp 2077 11619 2332
subst 3360 1 0 11620 3369
add0 0
law 11622
subst 11603 0 1 11621 11623
subst 11602 0 5 9327 11624
subst 11278 8 0 11625 11560
= 1900 5
imp 11627 89
all 11628
imp 11629 89
imp 11630 1648
= 8 638
imp 11632 89
all 11633
imp 11634 89
= 1650 1222
imp 1941 1708
imp 11637 89
imp 11638 89
imp 11636 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11635 11653
imp 11654 89
imp 11631 11655
imp 11656 89
imp 11630 11657
spec 1731 380 2332
spec 11658 168 11659
mp 2082 11660 9424
subst 9352 0 8 11626 11661
mp 2136 2332 11662
intro 11663
mp 6335 11601 11664
intro 11665
dne 11666
intro 11667
intro 11668
gen 11669
gen 11670
gen 11671
gen 11672
mp 2142 10798 11673
intro 11674
spec 892 1 2332
= 169 17
imp 11677 89
all 11678
imp 11679 89
imp 11680 1450
= 25 17
imp 11682 89
all 11683
imp 11684 89
= 1177 446
imp 1249 1517
imp 11687 89
imp 11688 89
imp 1675 11689
imp 11690 89
imp 11691 89
imp 11686 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11685 11706
imp 11707 89
imp 11681 11708
imp 11709 89
* 52 51
= 11711 1
= 3296 5
= 4261 17
= 1512 5
imp 11715 11313
imp 917 11716
imp 1016 11717
imp 1016 11718
imp 11714 11719
= 3851 112
= 1046 1121
imp 11722 89
all 11723
imp 11724 89
+ 1126 446
= 17 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11725 11731
imp 11732 89
imp 11733 89
imp 1119 11734
imp 11735 89
imp 11736 89
imp 258 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
= 637 1121
imp 11746 89
all 11747
imp 11748 89
+ 1126 127
= 17 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
imp 11757 89
imp 1119 11758
imp 11759 89
imp 11760 89
imp 258 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11339 1450
imp 1804 1517
imp 11771 89
imp 11772 89
imp 1348 11773
imp 11774 89
imp 11775 89
imp 11345 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11344 11790
imp 11791 89
imp 11770 11792
imp 11793 89
imp 1513 11794
imp 917 11795
imp 11769 11796
imp 11745 11797
imp 11721 11798
all 11799
= 3968 127
imp 11394 1450
imp 2459 1517
imp 11803 89
imp 11804 89
imp 1780 11805
imp 11806 89
imp 11807 89
imp 11400 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11399 11822
imp 11823 89
imp 11802 11824
imp 11825 89
imp 1513 11826
imp 917 11827
imp 1699 11828
imp 1487 11829
imp 11801 11830
all 11831
all 11832
= 2333 590
imp 11834 89
all 11835
imp 11836 89
imp 11837 1450
= 1030 590
imp 11839 89
all 11840
imp 11841 89
= 1035 798
imp 1112 1517
imp 11844 89
imp 11845 89
imp 3112 11846
imp 11847 89
imp 11848 89
imp 11843 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11842 11863
imp 11864 89
imp 11838 11865
imp 11866 89
imp 1513 11867
imp 1146 11868
imp 1249 11869
imp 1675 11870
imp 11686 11871
all 11872
all 11873
all 11874
= 1023 597
imp 11876 89
all 11877
imp 11878 89
imp 11879 1028
= 2620 597
imp 11881 89
all 11882
imp 11883 89
= 2625 1036
imp 2687 1152
imp 11886 89
imp 11887 89
imp 1075 11888
imp 11889 89
imp 11890 89
imp 11885 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11884 11905
imp 11906 89
imp 11880 11907
imp 11908 89
imp 1251 11909
imp 1146 11910
imp 1372 11911
imp 1214 11912
imp 11289 11913
all 11914
all 11915
all 11916
all 11917
= 7010 590
imp 11919 89
all 11920
imp 11921 89
imp 11922 1028
= 1030 765
imp 11924 89
all 11925
imp 11926 89
= 1035 1179
imp 8551 1155
imp 11929 89
imp 11930 89
imp 11928 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11927 11945
imp 11946 89
imp 11923 11947
imp 11948 89
imp 1251 11949
imp 1146 11950
imp 1249 11951
imp 1348 11952
imp 10063 11953
all 11954
all 11955
all 11956
all 11957
all 11958
spec 1444 5 2332
spec 11959 5 11960
spec 11918 51 11961
spec 11875 0 11962
spec 11833 1 11963
spec 11800 1 11964
spec 11720 51 11965
add0 5
law 11967
mp 11713 11966 11968
mp 847 11969 2332
mp 847 11970 2332
mp 312 11971 2332
* 5868 51
= 11973 1
= 11973 52
refl 11711
law 11976
subst 11975 52 1 5872 11977
subst 11974 52 1 5872 11978
mp 11712 11972 11979
mp 11710 2332 11980
intro 11981
gen 11982
mp 891 11676 11983
intro 11984
dne 11985
gen 11986
mp 2007 11675 11987
intro 11988
imp 10925 10253
imp 4782 10265
imp 11991 89
imp 11992 89
imp 9389 11993
imp 11994 89
imp 11995 89
imp 10932 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 10931 12010
imp 12011 89
imp 11990 12012
imp 12013 89
= 3234 0
imp 11024 12015
* 59 2203
= 12017 17
imp 12018 89
imp 1146 12019
imp 12020 89
imp 12021 89
imp 4925 12022
imp 12023 89
imp 12024 89
imp 10530 12025
imp 12026 89
imp 12027 89
imp 11030 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 11029 12042
imp 12043 89
imp 12016 12044
imp 12045 89
imp 11126 9943
* 59 3403
= 12048 17
imp 12049 89
imp 1146 12050
imp 12051 89
imp 12052 89
imp 5107 12053
imp 12054 89
imp 12055 89
imp 7543 12056
imp 12057 89
imp 12058 89
imp 11132 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 11131 12073
imp 12074 89
imp 12047 12075
imp 12076 89
* 638 1
* 1120 12078
* 12079 1650
= 12080 6483
s 6480
+ 12082 1
= 12083 10705
imp 12084 89
all 12085
imp 12086 89
+ 10710 6480
= 17 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 12087 12093
imp 12094 89
imp 12095 89
imp 10703 12096
imp 12097 89
imp 12098 89
imp 258 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
s 6481
+ 12108 1
= 12109 2028
imp 12110 89
all 12111
imp 12112 89
+ 2033 6481
= 17 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 12113 12119
imp 12120 89
imp 12121 89
imp 2025 12122
imp 12123 89
imp 12124 89
imp 258 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
+ 848 638
= 12134 1022
+ 1022 848
= 12136 1222
= 740 2028
imp 12138 89
all 12139
imp 12140 89
+ 2033 112
= 17 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 12141 12147
imp 12148 89
imp 12149 89
imp 2025 12150
imp 12151 89
imp 12152 89
imp 258 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
* 6483 1
* 12162 1942
= 12163 6480
= 1942 0
imp 7007 12165
* 59 3507
= 12167 17
imp 12168 89
imp 1146 12169
imp 12170 89
imp 12171 89
imp 7088 12172
imp 12173 89
imp 12174 89
imp 7052 12175
imp 12176 89
imp 12177 89
imp 7016 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 7014 12192
imp 12193 89
imp 12166 12194
imp 12195 89
imp 12164 12196
imp 12161 12197
imp 6973 12198
imp 7000 12199
imp 12137 12200
+ 1222 1022
= 12202 1187
= 740 1849
imp 12204 89
all 12205
imp 12206 89
+ 1854 112
= 17 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12207 12213
imp 12214 89
imp 12215 89
imp 1846 12216
imp 12217 89
imp 12218 89
imp 258 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
= 10260 6481
= 3495 0
imp 7123 12229
* 59 2213
= 12231 17
imp 12232 89
imp 1146 12233
imp 12234 89
imp 12235 89
imp 7193 12236
imp 12237 89
imp 12238 89
imp 7169 12239
imp 12240 89
imp 12241 89
imp 7132 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 7130 12256
imp 12257 89
imp 12230 12258
imp 12259 89
imp 12228 12260
imp 12227 12261
imp 4782 12262
imp 7252 12263
imp 12203 12264
all 12265
+ 1187 1222
= 12267 1321
= 740 1916
imp 12269 89
all 12270
imp 12271 89
+ 1921 112
= 17 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12272 12278
imp 12279 89
imp 12280 89
imp 1913 12281
imp 12282 89
imp 12283 89
imp 258 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
= 2203 0
imp 7265 12293
* 59 3413
= 12295 17
imp 12296 89
imp 1146 12297
imp 12298 89
imp 12299 89
imp 7335 12300
imp 12301 89
imp 12302 89
imp 7311 12303
imp 12304 89
imp 12305 89
imp 7274 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 7272 12320
imp 12321 89
imp 12294 12322
imp 12323 89
imp 12018 12324
imp 12292 12325
imp 4925 12326
imp 10530 12327
imp 12268 12328
all 12329
all 12330
= 3403 0
imp 7417 12332
* 59 2205
= 12334 17
imp 12335 89
imp 1146 12336
imp 12337 89
imp 12338 89
imp 7487 12339
imp 12340 89
imp 12341 89
imp 7463 12342
imp 12343 89
imp 12344 89
imp 7426 12345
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
imp 12356 89
all 12357
imp 12358 89
imp 7424 12359
imp 12360 89
imp 12333 12361
imp 12362 89
imp 12049 12363
imp 1146 12364
imp 5107 12365
imp 7543 12366
imp 11132 12367
all 12368
all 12369
all 12370
imp 7555 1028
imp 7625 1152
imp 12373 89
imp 12374 89
imp 7601 12375
imp 12376 89
imp 12377 89
imp 7564 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 7562 12392
imp 12393 89
imp 12372 12394
imp 12395 89
imp 1251 12396
imp 1146 12397
imp 7088 12398
imp 7052 12399
imp 7016 12400
all 12401
all 12402
all 12403
all 12404
= 1177 1048
= 7664 590
imp 12407 89
all 12408
imp 12409 89
imp 12410 1028
= 1030 4890
imp 12412 89
all 12413
imp 12414 89
= 1035 7017
imp 7713 1155
imp 12417 89
imp 12418 89
imp 12416 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12415 12433
imp 12434 89
imp 12411 12435
imp 12436 89
imp 1251 12437
imp 1146 12438
imp 1249 12439
imp 7169 12440
imp 12406 12441
all 12442
all 12443
all 12444
all 12445
all 12446
spec 1444 1022 2332
spec 12447 848 12448
spec 12405 1650 12449
spec 12371 638 12450
spec 12331 6483 12451
spec 12266 1120 12452
spec 12201 12078 12453
= 12136 1
+ 848 446
s 12456
+ 1022 590
s 12458
= 12459 193
refl 12457
law 12461
subst 12460 12456 597 2332 12462
+ 51 5722
= 1 12459
= 12459 1
+ 5722 51
+ 590 597
+ 51 12468
+ 12469 51
= 12470 1
+ 51 5325
+ 12468 51
+ 51 12473
= 12474 313
= 12473 1
+ 446 5593
spec 5388 590 5394
+ 590 2712
= 12479 1030
+ 1 597
= 2620 12481
spec 15 590 2332
spec 12482 51 12483
refl 5331
law 12485
subst 12480 2562 5593 12484 12486
+ 12468 1
+ 590 2620
= 12488 12489
+ 6693 1
= 12491 5389
all 12492
spec 23 446 2332
spec 12493 590 12494
spec 12490 51 12495
subst 12476 5331 12477 12487 12496
subst 12476 12477 5722 12478 12497
refl 12472
law 12499
subst 12475 5325 5722 12498 12500
+ 12469 1
+ 51 12488
= 12502 12503
spec 5601 5324 5602
spec 12504 51 12505
subst 12471 12472 12464 12501 12506
s 5722
= 1 12470
+ 5722 0
s 12510
+ 12469 0
s 12512
= 12513 193
add0 5722
law 12515
refl 12511
law 12517
subst 12514 12510 5722 12516 12518
addS 5722 0
law 12520
subst 12471 12511 12508 12519 12521
refl 12467
law 12523
subst 12509 12467 12508 12522 12524
= 12458 1
+ 5593 446
+ 6714 590
= 12528 1
+ 51 2203
= 12530 313
spec 12482 446 12483
refl 5381
law 12533
subst 12531 3495 5324 12532 12534
+ 6714 1
+ 51 2620
= 12536 12537
spec 5601 590 5602
spec 12538 446 12539
subst 12529 5381 5722 12535 12540
= 12458 5333
= 1022 1
= 1 2712
= 2712 1
= 6737 193
add0 590
law 12547
refl 4166
law 12549
subst 12546 3863 590 12548 12550
addS 590 0
law 12552
subst 12545 4166 848 12551 12553
refl 2562
law 12555
subst 12544 2562 848 12554 12556
subst 12543 2562 5593 12484 12557
refl 12456
law 12559
subst 12542 848 5593 12558 12560
subst 12526 12527 5722 12541 12561
subst 12460 12456 5722 12562 12462
subst 12466 12508 12467 12525 12563
subst 12466 12467 12464 12507 12564
subst 12465 12457 12464 12565 12462
+ 5593 5327
+ 6714 5593
= 12568 1
+ 51 5378
+ 597 5593
+ 51 12571
= 12572 313
= 12571 1
+ 597 313
= 12575 12537
+ 765 8
+ 5 6730
= 12577 12578
all 12579
spec 34 590 2332
spec 12580 51 12581
spec 12576 446 12582
subst 12574 5381 5722 12535 12583
refl 12570
law 12585
subst 12573 5378 5722 12584 12586
spec 12538 5327 12539
subst 12569 12570 12464 12587 12588
+ 5593 638
+ 6714 848
= 12591 12536
= 848 1
= 1 2562
= 2562 1
= 4166 193
add0 446
law 12597
refl 4071
law 12599
subst 12596 4070 446 12598 12600
addS 446 0
law 12602
subst 12595 4071 638 12601 12603
refl 2351
law 12605
subst 12594 2351 638 12604 12606
subst 12593 2351 5327 5336 12607
refl 12590
law 12609
subst 12592 638 5327 12608 12610
+ 1 848
= 12136 12612
refl 12134
law 12614
subst 12613 848 5593 12558 12615
subst 12455 12590 12567 12611 12616
subst 12455 12567 12464 12589 12617
subst 12455 12464 12457 12566 12618
subst 12455 12457 1022 12463 12619
mp 12135 12454 12620
mp 6973 12621 8068
* 1321 112
s 12623
+ 12624 1
= 12625 1849
imp 12626 89
all 12627
imp 12628 89
+ 1854 12623
= 17 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12629 12635
imp 12636 89
imp 12637 89
imp 1846 12638
imp 12639 89
imp 12640 89
imp 258 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 6417 12649
spec 888 590 2332
spec 12650 5 12651
mp 1372 12652 2332
mp 12133 12622 12653
* 1187 112
s 12655
+ 12656 1
= 12657 2028
imp 12658 89
all 12659
imp 12660 89
+ 2033 12655
= 17 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12661 12667
imp 12668 89
imp 12669 89
imp 2025 12670
imp 12671 89
imp 12672 89
imp 258 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 7405 12681
spec 888 446 2332
spec 12682 1 12683
mp 6358 12684 2332
mp 12107 12654 12685
* 6483 1120
* 12687 1942
= 12688 1
* 5 12078
* 12690 127
* 848 12691
* 1120 1
* 12693 112
* 638 12694
+ 12692 12695
* 17 1120
* 12697 446
* 1022 12698
* 6484 127
* 848 12700
+ 12699 12701
= 12702 1
* 638 17
+ 9782 12704
* 1022 112
* 848 112
+ 12706 12707
* 193 112
= 12708 12709
= 1 765
= 1 12458
subst 12712 12456 597 2332 12560
refl 597
law 12714
subst 12711 597 12456 12713 12715
= 12708 1
+ 6489 6571
+ 17 12718
+ 17 12719
* 12457 17
* 12459 112
= 1 12722
= 12722 1
* 12464 17
+ 51 12469
* 12726 112
= 12727 1
* 5722 17
+ 6908 12729
* 12469 112
+ 6910 12731
= 12732 1
+ 17 12729
+ 112 12731
= 12735 113
= 12731 1
* 5324 17
+ 6908 12738
* 12468 112
+ 6910 12740
= 12741 1
+ 17 12738
+ 112 12740
= 12744 113
= 12740 1
+ 6543 6583
+ 6545 9055
= 12748 1
+ 6489 6583
+ 6514 9055
+ 6514 1
= 12751 12752
refl 12750
law 12754
subst 12753 6583 6571 9060 12755
+ 1 9055
= 12748 12757
refl 12747
law 12759
subst 12758 6543 6489 6549 12760
subst 12749 12750 12718 12756 12761
* 12468 1
+ 5626 5646
= 12763 12764
spec 6697 590 6698
spec 12765 17 12766
subst 12746 12747 12718 12762 12767
refl 12743
law 12769
subst 12745 12738 12718 12768 12770
+ 1 12740
= 12741 12772
refl 12739
law 12774
subst 12773 6908 17 6921 12775
subst 12742 12743 12719 12771 12776
* 12469 1
+ 55 12763
= 12778 12779
spec 5702 5324 5703
spec 12780 17 12781
subst 12737 12739 12719 12777 12782
refl 12734
law 12784
subst 12736 12729 12719 12783 12785
+ 1 12731
= 12732 12787
refl 12730
law 12789
subst 12788 6908 17 6921 12790
subst 12733 12734 12720 12786 12791
* 12726 1
+ 55 12778
= 12793 12794
spec 5702 5722 5703
spec 12795 17 12796
subst 12728 12730 12720 12792 12797
= 12722 1636
refl 12721
law 12800
subst 12799 12457 12464 12565 12801
subst 12724 12725 12720 12798 12802
subst 12723 12721 12720 12803 12801
+ 17 6571
+ 17 6489
+ 12805 12806
+ 112 8869
+ 112 6514
+ 12808 12809
= 12810 1
+ 6571 12806
+ 17 12812
+ 8869 12809
+ 112 12814
= 12815 113
= 12814 1
+ 6571 6489
+ 17 12818
+ 8869 6514
+ 112 12820
= 12821 113
+ 8869 1
+ 1 8869
= 12823 12824
spec 15 6571 2332
spec 12825 6489 12826
refl 12819
law 12828
subst 12822 12818 12718 12827 12829
+ 8869 113
+ 112 12823
= 12831 12832
* 127 765
+ 12834 8
+ 12834 1
+ 5 12836
= 12835 12837
all 12838
spec 34 6571 2332
spec 12839 17 12840
spec 12833 6489 12841
subst 12817 12819 12719 12830 12842
refl 12813
law 12844
subst 12816 12812 12719 12843 12845
+ 12808 1
= 12847 12832
+ 6893 1
+ 127 8
= 12849 12850
all 12851
spec 23 17 2332
spec 12852 6571 12853
spec 12848 12806 12854
subst 12811 12813 12720 12846 12855
+ 12805 12704
+ 12808 12707
= 12858 12847
= 12707 1
* 5327 17
* 5593 112
= 12862 1
+ 6908 6543
+ 6910 6545
= 12865 1
+ 17 6543
+ 112 6545
= 12868 113
refl 12867
law 12870
subst 12869 6543 6489 6549 12871
+ 1 6545
= 12865 12873
refl 12864
law 12875
subst 12874 6908 17 6921 12876
subst 12866 12867 12806 12872 12877
spec 5698 17 5704
subst 12863 12864 12806 12878 12879
= 12707 1636
refl 12704
law 12882
subst 12881 638 5327 12608 12883
subst 12860 12861 12806 12880 12884
refl 12857
law 12886
subst 12859 12704 12806 12885 12887
+ 1 12707
= 12708 12889
= 12706 1
* 5593 17
* 6714 112
= 12893 1
+ 6908 6583
+ 6910 9055
= 12896 1
+ 17 6583
+ 112 9055
= 12899 113
refl 12898
law 12901
subst 12900 6583 6571 9060 12902
= 12896 12757
refl 12895
law 12905
subst 12904 6908 17 6921 12906
subst 12897 12898 12805 12903 12907
* 6714 1
+ 55 5646
= 12909 12910
spec 5702 590 5703
spec 12911 17 12912
subst 12894 12895 12805 12908 12913
= 12706 1636
refl 9782
law 12916
subst 12915 848 5593 12558 12917
subst 12891 12892 12805 12914 12918
refl 12705
law 12920
subst 12890 9782 12805 12919 12921
subst 12717 12857 12807 12888 12922
subst 12717 12807 12720 12856 12923
subst 12717 12720 12721 12804 12924
subst 12710 12456 597 12716 12925
* 1022 1
+ 12927 12701
= 12928 12708
= 1 12698
= 5317 597
imp 11064 1028
imp 8551 11888
imp 12933 89
imp 12934 89
imp 11070 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 11069 12949
imp 12950 89
imp 12932 12951
imp 12952 89
imp 8079 7008
imp 8154 7094
imp 12955 89
imp 12956 89
imp 8120 12957
imp 12958 89
imp 12959 89
imp 8086 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 8084 12974
imp 12975 89
imp 12954 12976
imp 12977 89
= 3748 765
* 70 446
= 12980 112
imp 12161 12981
imp 1348 12982
imp 7957 12983
imp 12979 12984
imp 12978 12985
imp 8182 7124
imp 8248 7199
imp 12988 89
imp 12989 89
imp 8224 12990
imp 12991 89
imp 12992 89
imp 8190 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 8188 13007
imp 13008 89
imp 12987 13009
imp 13010 89
+ 765 1022
= 13012 798
= 3049 127
imp 12227 13014
imp 2459 13015
imp 8297 13016
imp 13013 13017
imp 13011 13018
all 13019
imp 8308 7266
imp 8374 7341
imp 13022 89
imp 13023 89
imp 8350 13024
imp 13025 89
imp 13026 89
imp 8316 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 8314 13041
imp 13042 89
imp 13021 13043
imp 13044 89
+ 798 1222
= 13046 1036
imp 12292 2461
imp 1112 13048
imp 1075 13049
imp 13047 13050
imp 13045 13051
all 13052
all 13053
imp 8435 7418
imp 8501 7493
imp 13056 89
imp 13057 89
imp 8477 13058
imp 13059 89
imp 13060 89
imp 8443 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 8441 13075
imp 13076 89
imp 13055 13077
imp 13078 89
imp 1146 1148
imp 2687 13080
imp 8551 13081
imp 11070 13082
imp 13079 13083
all 13084
all 13085
all 13086
imp 8562 1028
imp 8629 1152
imp 13089 89
imp 13090 89
imp 8605 13091
imp 13092 89
imp 13093 89
imp 8571 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 8569 13108
imp 13109 89
imp 13088 13110
imp 13111 89
imp 8154 1252
imp 8120 13113
imp 8086 13114
imp 13112 13115
all 13116
all 13117
all 13118
all 13119
= 8668 590
imp 13121 89
all 13122
imp 13123 89
imp 13124 1028
= 1030 1076
imp 13126 89
all 13127
imp 13128 89
= 1035 5149
imp 8714 1155
imp 13131 89
imp 13132 89
imp 13130 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13129 13147
imp 13148 89
imp 13125 13149
imp 13150 89
= 1177 1047
imp 8224 1253
imp 13152 13153
imp 13151 13154
all 13155
all 13156
all 13157
all 13158
all 13159
spec 1262 597 2332
spec 13160 590 13161
spec 13120 127 13162
spec 13087 638 13163
spec 13054 17 13164
spec 13020 5 13165
spec 12986 12078 13166
mp 12953 13167 2332
= 3748 1
subst 12712 12456 5722 12562 12560
= 3748 2620
refl 5317
law 13172
subst 13171 638 5327 12608 13173
subst 13169 5378 5722 12584 13174
subst 13169 5722 12456 13170 13175
subst 13169 12456 597 2332 13176
mp 12931 13168 13177
mp 1348 13178 2332
mp 1372 13179 2332
mp 12107 13180 12685
refl 12691
law 13182
subst 12930 12691 17 13181 13183
* 848 1
+ 12706 13185
= 13186 12708
= 1 12700
= 12456 597
imp 11095 2389
imp 5107 2465
imp 13191 89
imp 13192 89
imp 8551 13193
imp 13194 89
imp 13195 89
imp 11101 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 11100 13210
imp 13211 89
imp 13190 13212
imp 13213 89
= 7126 1222
imp 13215 89
all 13216
imp 13217 89
imp 13218 1028
= 7010 798
imp 13220 89
all 13221
imp 13222 89
= 7015 1084
imp 7088 1152
imp 13225 89
imp 13226 89
imp 8120 13227
imp 13228 89
imp 13229 89
imp 13224 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13223 13244
imp 13245 89
imp 13219 13246
imp 13247 89
= 12458 765
* 12162 127
= 13250 112
imp 7405 13251
imp 6973 13252
imp 7957 13253
imp 13249 13254
imp 13248 13255
= 7268 1187
imp 13257 89
all 13258
imp 13259 89
imp 13260 7008
= 7126 1036
imp 13262 89
all 13263
imp 13264 89
= 7131 1047
imp 7193 7094
imp 13267 89
imp 13268 89
imp 8224 13269
imp 13270 89
imp 13271 89
imp 13266 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13265 13286
imp 13287 89
imp 13261 13288
imp 13289 89
+ 1222 597
= 13291 798
= 1373 127
imp 6417 13293
imp 4782 13294
imp 8297 13295
imp 13292 13296
imp 13290 13297
all 13298
= 7420 1321
imp 13300 89
all 13301
imp 13302 89
imp 13303 7124
= 7268 1179
imp 13305 89
all 13306
imp 13307 89
= 7273 1076
imp 7335 7199
imp 13310 89
imp 13311 89
imp 8350 13312
imp 13313 89
imp 13314 89
imp 13309 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13308 13329
imp 13330 89
imp 13304 13331
imp 13332 89
+ 1187 765
= 13334 1036
imp 8037 3050
imp 4925 13336
imp 1075 13337
imp 13335 13338
imp 13333 13339
all 13340
all 13341
= 7558 1753
imp 13343 89
all 13344
imp 13345 89
imp 13346 7266
= 7420 1084
imp 13348 89
all 13349
imp 13350 89
= 7425 1038
imp 7487 7341
imp 13353 89
imp 13354 89
imp 8477 13355
imp 13356 89
imp 13357 89
imp 13352 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13351 13372
imp 13373 89
imp 13347 13374
imp 13375 89
imp 1146 2461
imp 5107 13377
imp 8551 13378
imp 11101 13379
imp 13376 13380
all 13381
all 13382
all 13383
= 7670 1085
imp 13385 89
all 13386
imp 13387 89
imp 13388 1028
= 7558 1047
imp 13390 89
all 13391
imp 13392 89
= 7563 4966
imp 8605 12375
imp 13395 89
imp 13396 89
imp 13394 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13393 13411
imp 13412 89
imp 13389 13413
imp 13414 89
imp 7088 1252
imp 8120 13416
imp 13224 13417
imp 13415 13418
all 13419
all 13420
all 13421
all 13422
spec 13160 848 13161
spec 13423 112 13424
spec 13384 446 13425
spec 13342 17 13426
spec 13299 1120 13427
spec 13256 1 13428
mp 13214 13429 2332
mp 13189 13430 2332
mp 1348 13431 2332
mp 12133 13432 12653
mp 6358 13433 2332
refl 12694
law 13435
subst 13188 12694 17 13434 13436
subst 13187 17 12694 13437 12921
subst 12929 17 12691 13184 13438
subst 12703 12705 6483 12926 13439
* 1 9583
* 112 446
* 5 13442
* 1 13443
* 112 5723
* 5 13445
* 1 13446
* 5 6514
* 1 13448
* 5 127
* 1 13450
* 5 5586
* 1 13452
* 127 5723
* 5 13454
* 1 13455
* 127 590
* 5 13457
* 1 13458
+ 13456 13459
+ 13453 13460
+ 13451 13461
+ 13449 13462
+ 13447 13463
+ 13444 13464
+ 13441 13465
= 1 12702
+ 13447 13449
+ 13444 13468
+ 13441 13469
+ 13462 13470
* 17 5723
* 5 13472
* 446 6029
* 17 13474
* 5 13475
+ 13476 6493
+ 13473 13477
+ 6490 13478
* 5 9588
* 17 13457
* 5 13481
* 127 6029
* 17 13483
* 5 13484
* 127 597
* 17 13486
* 5 13487
+ 13485 13488
+ 13482 13489
+ 13480 13490
+ 13479 13491
= 13492 1
+ 13449 13461
+ 13447 13494
+ 13444 13495
+ 13441 13496
+ 13451 13497
+ 13488 13478
+ 13485 13499
+ 13482 13500
+ 13480 13501
+ 6490 13502
= 13503 1
+ 13451 13496
+ 13441 13505
+ 6490 13501
+ 13480 13507
+ 13480 1
= 13508 13509
= 13507 1
+ 13451 13495
+ 13444 13512
+ 6490 13500
+ 13482 13514
+ 13482 1
= 13515 13516
= 13514 1
+ 13451 13494
+ 13447 13519
+ 6490 13499
+ 13485 13521
+ 13485 1
= 13522 13523
+ 13488 1
+ 6490 13525
+ 6490 1
+ 13488 13527
= 13526 13528
+ 6515 8
+ 5 6517
= 13530 13531
all 13532
spec 34 13451 2332
spec 13533 13449 13534
spec 13529 13461 13535
refl 13520
law 13537
subst 13524 13519 13463 13536 13538
+ 6490 13523
+ 13485 13527
= 13540 13541
spec 13533 13447 13534
spec 13542 13494 13543
subst 13518 13520 13464 13539 13544
refl 13513
law 13546
subst 13517 13512 13464 13545 13547
+ 6490 13516
+ 13482 13527
= 13549 13550
spec 13533 13444 13534
spec 13551 13495 13552
subst 13511 13513 13465 13548 13553
refl 13506
law 13555
subst 13510 13505 13465 13554 13556
+ 6490 13509
+ 13480 13527
= 13558 13559
spec 13533 13441 13534
spec 13560 13496 13561
subst 13504 13506 13466 13557 13562
+ 13461 13470
+ 13451 13564
+ 13478 13491
+ 6490 13566
= 13567 13527
= 13566 1
+ 13449 13460
+ 13447 13570
+ 13444 13571
+ 13441 13572
+ 13453 13573
+ 13488 13477
+ 13485 13575
+ 13482 13576
+ 13480 13577
+ 13473 13578
= 13579 1
+ 13453 13572
+ 13441 13581
+ 13473 13577
+ 13480 13583
= 13584 13509
= 13583 1
+ 13453 13571
+ 13444 13587
+ 13473 13576
+ 13482 13589
= 13590 13516
= 13589 1
+ 13453 13570
+ 13447 13593
+ 13473 13575
+ 13485 13595
= 13596 13523
+ 13473 13525
+ 13473 1
+ 13488 13599
= 13598 13600
* 112 6029
* 17 13602
+ 13603 8
+ 13603 1
+ 5 13605
= 13604 13606
all 13607
spec 34 13453 2332
spec 13608 13449 13609
spec 13601 13460 13610
refl 13594
law 13612
subst 13597 13593 13494 13611 13613
+ 13473 13523
+ 13485 13599
= 13615 13616
spec 13608 13447 13609
spec 13617 13570 13618
subst 13592 13594 13495 13614 13619
refl 13588
law 13621
subst 13591 13587 13495 13620 13622
+ 13473 13516
+ 13482 13599
= 13624 13625
spec 13608 13444 13609
spec 13626 13571 13627
subst 13586 13588 13496 13623 13628
refl 13582
law 13630
subst 13585 13581 13496 13629 13631
+ 13473 13509
+ 13480 13599
= 13633 13634
spec 13608 13441 13609
spec 13635 13572 13636
subst 13580 13582 13497 13632 13637
+ 13460 13470
+ 13453 13639
+ 13477 13491
+ 13473 13641
= 13642 13599
= 13641 1
+ 13449 13459
+ 13447 13645
+ 13444 13646
+ 13441 13647
+ 13456 13648
+ 13488 6493
+ 13485 13650
+ 13482 13651
+ 13480 13652
+ 13476 13653
= 13654 1
+ 13456 13647
+ 13441 13656
+ 13476 13652
+ 13480 13658
= 13659 13509
= 13658 1
+ 13456 13646
+ 13444 13662
+ 13476 13651
+ 13482 13664
= 13665 13516
= 13664 1
+ 13456 13645
+ 13447 13668
+ 13476 13650
+ 13485 13670
= 13671 13523
+ 13476 13525
+ 13476 1
+ 13488 13674
= 13673 13675
* 597 765
* 590 13677
* 112 13678
* 17 13679
+ 13680 8
+ 13680 1
+ 5 13682
= 13681 13683
all 13684
spec 34 13456 2332
spec 13685 13449 13686
spec 13676 13459 13687
refl 13669
law 13689
subst 13672 13668 13570 13688 13690
+ 13476 13523
+ 13485 13674
= 13692 13693
spec 13685 13447 13686
spec 13694 13645 13695
subst 13667 13669 13571 13691 13696
refl 13663
law 13698
subst 13666 13662 13571 13697 13699
+ 13476 13516
+ 13482 13674
= 13701 13702
spec 13685 13444 13686
spec 13703 13646 13704
subst 13661 13663 13572 13700 13705
refl 13657
law 13707
subst 13660 13656 13572 13706 13708
+ 13476 13509
+ 13480 13674
= 13710 13711
spec 13685 13441 13686
spec 13712 13647 13713
subst 13655 13657 13573 13709 13714
+ 13459 13470
+ 13456 13716
+ 6493 13491
+ 13476 13718
= 13719 13674
= 13718 1
+ 13459 13469
+ 13441 13722
+ 6493 13490
+ 13480 13724
= 13725 13509
= 13724 1
+ 13459 13468
+ 13444 13728
+ 6493 13489
+ 13482 13730
= 13731 13516
= 13730 1
+ 13459 13449
+ 13447 13734
+ 6493 13488
+ 13485 13736
= 13737 13523
+ 6493 1
+ 1 6493
= 13739 13740
spec 15 13459 2332
spec 13741 13449 13742
refl 13735
law 13744
subst 13738 13734 13645 13743 13745
+ 6493 13523
+ 13485 13739
= 13747 13748
* 112 6501
* 17 13750
+ 13751 8
+ 13751 1
+ 5 13753
= 13752 13754
all 13755
spec 34 13459 2332
spec 13756 13447 13757
spec 13749 13449 13758
subst 13733 13735 13646 13746 13759
refl 13729
law 13761
subst 13732 13728 13646 13760 13762
+ 6493 13516
+ 13482 13739
= 13764 13765
spec 13756 13444 13757
spec 13766 13468 13767
subst 13727 13729 13647 13763 13768
refl 13723
law 13770
subst 13726 13722 13647 13769 13771
+ 6493 13509
+ 13480 13739
= 13773 13774
spec 13756 13441 13757
spec 13775 13469 13776
subst 13721 13723 13648 13772 13777
refl 13717
law 13779
subst 13720 13716 13648 13778 13780
+ 13477 1
+ 13476 13739
= 13782 13783
+ 13680 5
+ 13785 1
= 13786 13681
all 13787
spec 23 13456 2332
spec 13788 13459 13789
spec 13784 13470 13790
subst 13644 13717 13649 13781 13791
subst 13644 13649 13573 13715 13792
refl 13640
law 13794
subst 13643 13639 13573 13793 13795
+ 13478 1
+ 13473 13782
= 13797 13798
+ 13603 5
+ 13800 1
= 13801 13604
all 13802
spec 23 13453 2332
spec 13803 13460 13804
spec 13799 13470 13805
subst 13569 13640 13574 13796 13806
subst 13569 13574 13497 13638 13807
refl 13565
law 13809
subst 13568 13564 13497 13808 13810
+ 13479 1
+ 6490 13797
= 13812 13813
+ 6515 5
+ 13815 1
= 13816 13530
all 13817
spec 23 13451 2332
spec 13818 13461 13819
spec 13814 13470 13820
subst 13493 13565 13498 13811 13821
subst 13493 13498 13466 13563 13822
+ 13462 12695
+ 13479 12701
= 13825 13812
= 12701 1
+ 13441 13449
* 5327 13828
+ 13480 13488
* 5593 13830
= 13831 1
+ 13444 13447
+ 13828 13833
+ 13482 13485
+ 13830 13835
= 13836 1
+ 13449 13833
+ 13441 13838
+ 13488 13835
+ 13480 13840
= 13841 13509
= 13840 1
+ 13449 13447
+ 13444 13844
+ 13488 13485
+ 13482 13846
= 13847 13516
+ 1 13488
= 13525 13849
spec 15 13449 2332
spec 13850 13447 13851
refl 13845
law 13853
subst 13848 13844 13468 13852 13854
+ 13488 13516
+ 13482 13525
= 13856 13857
* 446 765
* 112 13859
* 17 13860
+ 13861 8
+ 13861 1
+ 5 13863
= 13862 13864
all 13865
spec 34 13449 2332
spec 13866 13444 13867
spec 13858 13447 13868
subst 13843 13845 13469 13855 13869
refl 13839
law 13871
subst 13842 13838 13469 13870 13872
+ 13830 1
+ 13480 13525
= 13874 13875
* 17 13442
+ 13877 5
+ 13878 1
+ 13877 8
= 13879 13880
all 13881
spec 23 13441 2332
spec 13882 13449 13883
spec 13876 13833 13884
subst 13837 13839 13470 13873 13885
* 51 13828
* 446 13828
+ 13887 13888
* 51 13830
* 590 13830
+ 13890 13891
= 13892 1
+ 13828 13888
+ 13830 13891
= 13895 13874
= 13891 1
* 446 13441
* 446 13449
+ 13898 13899
* 590 13480
* 590 13488
+ 13901 13902
= 13903 1
+ 13444 13899
+ 13482 13902
= 13906 13516
= 13902 1
* 446 13448
* 1 13909
* 590 13487
* 5 13911
= 13912 59
= 13911 1
* 446 6514
* 5 13915
* 590 13486
* 17 13917
= 13918 70
= 13917 1
* 13442 590
* 13457 1
* 127 5626
= 13922 13923
all 5998
spec 86 112 2332
spec 13925 446 13926
spec 13924 590 13927
* 9517 590
* 9535 597
= 13930 8913
spec 5628 112 5629
refl 13929
law 13933
subst 13931 9517 13442 13932 13934
= 1 13930
* 9535 1
* 590 5952
= 13937 13938
spec 6560 112 6561
spec 13939 590 13940
subst 13936 13929 13915 13941 13934
subst 13920 13929 13921 13935 13942
subst 13920 13921 13445 13928 13943
refl 13916
law 13945
subst 13919 13915 13445 13944 13946
* 2807 6514
spec 6574 6514 6580
* 4609 6514
* 6583 13486
* 1 13486
= 13951 13952
refl 13950
law 13954
subst 13953 4609 2807 6587 13955
= 1 13951
spec 6594 6514 6595
subst 13957 13950 13909 13958 13955
subst 13914 13950 13948 13956 13959
subst 13914 13948 13916 13949 13960
subst 13914 13916 13446 13947 13961
refl 13910
law 13963
subst 13913 13909 13446 13962 13964
* 5775 13448
spec 5831 13448 5833
* 5906 13448
* 4626 13487
* 1 13487
= 13969 13970
refl 13968
law 13972
subst 13971 5906 5775 5913 13973
= 1 13969
spec 6560 1 6561
spec 6001 13448 13976
subst 13975 13968 13899 13977 13973
subst 13908 13968 13966 13974 13978
subst 13908 13966 13910 13967 13979
subst 13908 13910 13447 13965 13980
refl 13905
law 13982
subst 13907 13899 13447 13981 13983
+ 1 13902
= 13903 13985
= 13901 1
* 446 9583
* 1 13988
* 590 9588
* 5 13990
= 13991 59
= 13990 1
* 5 9517
* 17 9535
= 13995 70
refl 13994
law 13997
subst 13996 9517 13442 13932 13998
* 2807 112
spec 6574 112 6580
* 4609 112
* 6583 127
= 14003 5773
refl 14002
law 14005
subst 14004 4609 2807 6587 14006
= 1 14003
spec 6594 112 6595
subst 14008 14002 13988 14009 14006
subst 13993 14002 14000 14007 14010
subst 13993 14000 13994 14001 14011
subst 13993 13994 13443 13999 14012
refl 13989
law 14014
subst 13992 13988 13443 14013 14015
* 5775 9583
spec 5831 9583 5833
* 5906 9583
* 4626 9588
* 1 9588
= 14020 14021
refl 14019
law 14023
subst 14022 5906 5775 5913 14024
= 1 14020
spec 6001 9583 13976
subst 14026 14019 13898 14027 14024
subst 13987 14019 14017 14025 14028
subst 13987 14017 13989 14018 14029
subst 13987 13989 13444 14016 14030
refl 13900
law 14032
subst 13986 13898 13444 14031 14033
subst 13904 13905 13833 13984 14034
* 590 13509
+ 13901 5626
= 14036 14037
spec 5649 13441 5650
spec 14038 13449 14039
subst 13897 13900 13833 14035 14040
refl 13894
law 14042
subst 13896 13888 13833 14041 14043
+ 1 13891
= 13892 14045
= 13890 1
* 51 13441
* 51 13449
+ 14048 14049
* 51 13480
* 51 13488
+ 14051 14052
= 14053 1
+ 13441 14049
+ 13480 14052
= 14056 13509
spec 56 13449 2332
refl 14055
law 14059
subst 14057 14049 13449 14058 14060
+ 1 14052
= 14053 14062
spec 56 13441 2332
refl 14050
law 14065
subst 14063 14048 13441 14064 14066
subst 14054 14055 13828 14061 14067
* 51 13509
+ 14051 55
= 14069 14070
spec 5687 13441 5688
spec 14071 13449 14072
subst 14047 14050 13828 14068 14073
refl 13889
law 14075
subst 14046 13887 13828 14074 14076
subst 13893 13894 13834 14044 14077
spec 5698 13828 5704
subst 13832 13889 13834 14078 14079
subst 13832 13834 13470 13886 14080
* 5327 12694
* 5593 12700
= 14083 5696
= 12700 1
* 1 1543
+ 64 14086
* 14087 112
* 6762 127
= 14089 1
* 64 112
* 14086 112
+ 14091 14092
* 6499 127
* 6520 127
+ 14094 14095
= 14096 1
+ 13441 14092
+ 13480 14095
= 14099 13509
= 14095 1
* 1543 112
* 1 14102
* 5849 127
* 5 14104
= 14105 59
= 14104 1
* 5 6545
* 597 127
* 17 14109
= 14110 70
spec 9058 112 9059
refl 14108
law 14113
subst 14111 6545 6514 14112 14114
spec 9083 112 9084
subst 14107 14108 13448 14115 14116
refl 14103
law 14118
subst 14106 14102 13448 14117 14119
* 6520 1
* 5 5852
= 14121 14122
spec 85 1543 5832
spec 14123 112 14124
subst 14101 14103 13449 14120 14125
refl 14098
law 14127
subst 14100 14092 13449 14126 14128
+ 1 14095
= 14096 14130
* 6499 1
* 5 70
= 14132 14133
spec 85 5 5832
spec 14134 112 14135
refl 14093
law 14137
subst 14131 14091 13441 14136 14138
subst 14097 14098 13828 14129 14139
* 6762 1
+ 14132 14121
= 14141 14142
+ 6503 5
* 14144 1
+ 6813 59
= 14145 14146
all 14147
spec 80 64 2332
spec 14148 14086 14149
spec 14143 112 14150
subst 14090 14093 13828 14140 14151
= 12700 5773
= 6484 1
= 6839 1
= 6843 1
+ 64 5829
+ 6499 1
= 6847 14158
= 5851 1
* 5 5627
= 6852 1
* 64 590
spec 14134 590 14135
= 6857 8913
= 70 6902
spec 66 5 2332
spec 14166 1 14167
refl 3049
law 14169
subst 14165 59 64 14168 14170
= 1 6857
spec 6578 1 6579
spec 84 590 14173
subst 14172 3049 14161 14174 14170
subst 14162 3049 14163 14171 14175
subst 14162 14163 14086 14164 14176
= 6872 70
spec 9058 1 9059
refl 5830
law 14180
subst 14178 5626 5627 14179 14181
spec 9083 1 9084
subst 14160 5830 14161 14182 14183
subst 14160 14161 14086 14177 14184
refl 14157
law 14186
subst 14159 5829 14086 14185 14187
+ 1 5851
= 6843 14189
refl 5888
law 14191
subst 14190 59 64 14168 14192
subst 14156 14157 14087 14188 14193
* 6838 1
+ 70 5852
= 14195 14196
* 135 1
+ 335 59
= 14198 14199
all 14200
spec 80 5 2332
spec 14201 1543 14202
spec 14197 1 14203
subst 14155 5888 14087 14194 14204
= 6484 64
= 6483 1
= 6905 1
= 6909 1
= 6913 25
refl 5911
law 14211
subst 14210 4626 1543 9090 14212
+ 1 6607
= 6909 14214
refl 5908
law 14216
subst 14215 244 5 9747 14217
subst 14209 5911 5783 14213 14218
spec 12911 5 12912
subst 14208 5908 5783 14219 14220
= 6483 6902
refl 1120
law 14223
subst 14222 848 5593 12558 14224
subst 14207 5904 5783 14221 14225
refl 12693
law 14227
subst 14206 1120 5783 14226 14228
subst 14154 5887 14087 14205 14229
subst 14153 12693 14087 14230 13436
subst 14085 14088 13828 14152 14231
refl 14082
law 14233
subst 14084 12694 13828 14232 14234
* 1 12700
= 12701 14236
refl 12695
law 14238
subst 14237 638 5327 12608 14239
subst 13827 14082 13829 14235 14240
subst 13827 13829 13470 14081 14241
refl 13824
law 14243
subst 13826 12695 13470 14242 14244
+ 1 12701
= 12702 14246
= 12699 1
+ 13451 13453
* 5593 14249
+ 6490 13473
* 6714 14251
= 14252 1
+ 14249 13460
+ 14251 1
+ 6490 13599
= 14255 14256
spec 13818 13453 13819
spec 14257 13460 14258
* 51 14249
* 590 14249
+ 14260 14261
* 51 14251
* 597 14251
+ 14263 14264
= 14265 1
+ 14249 14261
+ 14251 14264
= 14268 14255
= 14264 1
+ 13459 13456
spec 13741 13456 13742
* 590 13451
* 590 13453
+ 14273 14274
* 597 6490
* 597 13473
+ 14276 14277
= 14278 1
+ 13459 14274
+ 6493 14277
= 14281 13739
= 14277 1
* 590 13452
* 1 14284
* 597 13472
* 5 14286
= 14287 59
= 14286 1
* 590 5586
* 5 14290
* 597 5723
* 17 14292
= 14293 70
= 14292 1
* 127 5546
* 446 5557
= 14297 5906
spec 9058 446 9059
refl 14296
law 14300
subst 14298 5546 5723 14299 14301
* 13457 446
* 6491 1
* 446 5646
= 14304 14305
spec 6002 590 6003
spec 14306 446 14307
* 9535 446
* 6784 590
= 14310 5627
spec 9058 127 9059
refl 14309
law 14313
subst 14311 9535 13457 14312 14314
= 1 14310
* 6784 1
* 597 5906
= 14317 14318
spec 9071 127 9072
spec 14319 446 14320
subst 14316 14309 14290 14321 14314
subst 14295 14309 14303 14315 14322
subst 14295 14303 14296 14308 14323
subst 14295 14296 13454 14302 14324
refl 14291
law 14326
subst 14294 14290 13454 14325 14327
* 1543 5586
spec 9083 5586 9084
* 4626 5586
* 6607 5723
* 1 5723
= 14332 14333
refl 14331
law 14335
subst 14334 4626 1543 9090 14336
= 1 14332
spec 9097 5586 9098
subst 14338 14331 14284 14339 14336
subst 14289 14331 14329 14337 14340
subst 14289 14329 14291 14330 14341
subst 14289 14291 13455 14328 14342
refl 14285
law 14344
subst 14288 14284 13455 14343 14345
* 5627 13452
* 1576 1
* 5 5646
= 14348 14349
spec 85 590 5832
spec 14350 13452 14351
* 5626 13452
* 5645 13472
* 1 13472
= 14354 14355
refl 14353
law 14357
subst 14356 5626 5627 14179 14358
= 1 14354
spec 9071 1 9072
spec 6559 13452 14361
subst 14360 14353 14274 14362 14358
subst 14283 14353 14347 14359 14363
subst 14283 14347 14285 14352 14364
subst 14283 14285 13456 14346 14365
refl 14280
law 14367
subst 14282 14274 13456 14366 14368
+ 1 14277
= 14278 14370
= 14276 1
* 590 13450
* 1 14373
* 597 6489
* 5 14375
= 14376 59
= 14375 1
* 5 9535
= 6785 70
refl 14379
law 14381
subst 14380 9535 13457 14312 14382
* 1543 127
spec 9083 127 9084
* 4626 127
* 6607 446
= 14387 5775
refl 14386
law 14389
subst 14388 4626 1543 9090 14390
= 1 14387
spec 9097 127 9098
subst 14392 14386 14373 14393 14390
subst 14378 14386 14384 14391 14394
subst 14378 14384 14379 14385 14395
subst 14378 14379 13458 14383 14396
refl 14374
law 14398
subst 14377 14373 13458 14397 14399
* 5627 13450
spec 14350 13450 14351
* 5626 13450
* 5645 6489
* 1 6489
= 14404 14405
refl 14403
law 14407
subst 14406 5626 5627 14179 14408
= 1 14404
spec 6559 13450 14361
subst 14410 14403 14273 14411 14408
subst 14372 14403 14401 14409 14412
subst 14372 14401 14374 14402 14413
subst 14372 14374 13459 14400 14414
refl 14275
law 14416
subst 14371 14273 13459 14415 14417
subst 14279 14280 14271 14369 14418
* 597 13527
+ 14276 5646
= 14420 14421
* 765 8
+ 8945 6612
= 14423 14424
all 14425
spec 74 590 2332
spec 14426 13451 14427
spec 14422 13453 14428
subst 14270 14275 14271 14419 14429
subst 14270 14271 13460 14272 14430
refl 14267
law 14432
subst 14269 14261 13460 14431 14433
+ 1 14264
= 14265 14435
= 14263 1
* 51 13451
* 51 13453
+ 14438 14439
* 51 6490
* 51 13473
+ 14441 14442
= 14443 1
+ 13451 14439
+ 6490 14442
= 14446 13527
spec 56 13453 2332
refl 14445
law 14449
subst 14447 14439 13453 14448 14450
+ 1 14442
= 14443 14452
spec 56 13451 2332
refl 14440
law 14455
subst 14453 14438 13451 14454 14456
subst 14444 14445 14249 14451 14457
* 51 13527
+ 14441 55
= 14459 14460
spec 5687 13451 5688
spec 14461 13453 14462
subst 14437 14440 14249 14458 14463
refl 14262
law 14465
subst 14436 14260 14249 14464 14466
subst 14266 14267 14254 14434 14467
spec 12911 14249 12912
subst 14253 14262 14254 14468 14469
subst 14253 14254 13462 14259 14470
* 5593 12691
* 6714 12698
= 14473 12909
= 12698 1
* 1 2807
+ 64 14476
* 14477 127
+ 6499 8862
* 14479 446
= 14480 1
* 64 127
* 14476 127
+ 14482 14483
* 8862 446
+ 6767 14485
= 14486 1
+ 13451 14483
+ 6490 14485
= 14489 13527
= 14485 1
* 2807 127
* 1 14492
* 6571 446
* 5 14494
= 14495 59
= 14494 1
* 5 5570
* 17 5546
= 14499 70
refl 14498
law 14501
subst 14500 5570 5586 5630 14502
spec 6574 127 6580
subst 14497 14498 13452 14503 14504
refl 14493
law 14506
subst 14496 14492 13452 14505 14507
* 8862 1
* 5 6572
= 14509 14510
spec 85 2807 5832
spec 14511 127 14512
subst 14491 14493 13453 14508 14513
refl 14488
law 14515
subst 14490 14483 13453 14514 14516
+ 1 14485
= 14486 14518
spec 14134 127 14135
refl 14484
law 14521
subst 14519 14482 13451 14520 14522
subst 14487 14488 14249 14517 14523
* 14479 1
+ 14132 14509
= 14525 14526
spec 14148 14476 14149
spec 14527 127 14528
subst 14481 14484 14249 14524 14529
= 12698 5775
= 12697 1
* 5 5781
* 17 5783
= 14534 1
* 5 5775
+ 59 14536
* 17 1543
+ 69 14538
= 14539 1
+ 64 14536
+ 6499 14538
= 14542 14158
= 14538 1
* 64 446
spec 14134 446 14135
= 6474 5627
refl 1373
law 14548
subst 14547 59 64 14168 14549
= 1 6474
spec 84 446 14173
subst 14551 1373 14536 14552 14549
subst 14544 1373 14545 14550 14553
subst 14544 14545 14476 14546 14554
refl 14541
law 14556
subst 14543 14536 14476 14555 14557
+ 1 14538
= 14539 14559
refl 14537
law 14561
subst 14560 59 64 14168 14562
subst 14540 14541 14477 14558 14563
* 112 8
+ 148 335
= 14565 14566
all 14567
spec 74 5 2332
spec 14568 1 14569
spec 72 5775 14570
subst 14535 14537 14477 14564 14571
= 12697 70
= 1120 1
= 1120 64
refl 12078
law 14576
subst 14575 638 5327 12608 14577
subst 14574 5903 5781 5925 14578
refl 12690
law 14580
subst 14573 12078 5781 14579 14581
subst 14532 14533 14477 14572 14582
subst 14531 12690 14477 14583 13183
subst 14475 14478 14249 14530 14584
refl 14472
law 14586
subst 14474 12691 14249 14585 14587
* 1 12698
= 12699 14589
refl 12692
law 14591
subst 14590 848 5593 12558 14592
subst 14248 14472 14250 14588 14593
subst 14248 14250 13462 14471 14594
refl 12696
law 14596
subst 14247 12692 13462 14595 14597
subst 12703 13824 13471 14245 14598
subst 12703 13471 13466 13823 14599
subst 13467 12696 13466 14600 14597
* 1 5968
+ 14602 14086
+ 14476 14603
+ 64 14604
+ 112 127
* 14605 14606
* 17 6029
* 5 14608
+ 14609 6520
+ 8862 14610
+ 6499 14611
* 14612 5319
= 14613 1
+ 13441 13451
+ 14615 13496
+ 13480 6490
+ 14617 13501
= 14618 1
+ 14617 1
= 14620 13559
spec 13882 13451 13883
spec 14621 13496 14622
subst 14619 13506 13466 13557 14623
* 64 14606
* 14604 14606
+ 14625 14626
* 6499 5319
* 14611 5319
+ 14628 14629
= 14630 1
+ 14615 14626
+ 14617 14629
= 14633 14620
= 14629 1
+ 13444 13453
+ 14636 13571
+ 13482 13473
+ 14638 13576
= 14639 1
+ 14638 1
= 14641 13625
* 112 6491
* 17 14643
+ 14644 5
+ 14645 1
+ 14644 8
= 14646 14647
all 14648
spec 23 13444 2332
spec 14649 13453 14650
spec 14642 13571 14651
subst 14640 13588 13496 13623 14652
* 14476 14606
* 14603 14606
+ 14654 14655
* 8862 5319
* 14610 5319
+ 14657 14658
= 14659 1
+ 14636 14655
+ 14638 14658
= 14662 14641
= 14658 1
+ 13447 13456
+ 14665 13645
+ 13485 13476
+ 14667 13650
= 14668 1
+ 14667 1
= 14670 13693
* 446 13677
* 112 14672
* 17 14673
+ 14674 5
+ 14675 1
+ 14674 8
= 14676 14677
all 14678
spec 23 13447 2332
spec 14679 13456 14680
spec 14671 13645 14681
subst 14669 13669 13571 13691 14682
* 14602 14606
* 14086 14606
+ 14684 14685
* 14609 5319
* 6520 5319
+ 14687 14688
= 14689 1
+ 14665 14685
+ 14667 14688
= 14692 14670
= 14688 1
* 14086 127
+ 14092 14695
+ 14095 6768
= 14697 1
+ 13449 14695
+ 13488 6768
= 14700 13525
= 6768 1
* 1 14384
= 6779 59
= 6778 1
subst 14705 14379 13458 14383 14385
refl 14703
law 14707
subst 14704 14384 13458 14706 14708
spec 14123 127 14124
subst 14702 14703 13459 14709 14710
refl 14699
law 14712
subst 14701 14695 13459 14711 14713
+ 1 6768
= 14697 14715
refl 14696
law 14717
subst 14716 14092 13449 14126 14718
subst 14698 14699 13645 14714 14719
* 6520 128
+ 14095 14121
= 14721 14722
* 6523 8
* 6523 5
+ 14725 6802
= 14724 14726
all 14727
spec 74 14086 2332
spec 14728 112 14729
spec 14723 127 14730
subst 14694 14696 13645 14720 14731
refl 14691
law 14733
subst 14693 14685 13645 14732 14734
+ 1 14688
= 14689 14736
= 14687 1
* 14602 112
* 14602 127
+ 14739 14740
* 14609 127
* 14609 446
+ 14742 14743
= 14744 1
+ 13447 14740
+ 13485 14743
= 14747 13523
= 14743 1
* 5968 127
* 1 14750
* 14608 446
* 5 14752
= 14753 59
= 14752 1
* 5723 127
* 5 14756
* 6029 446
* 17 14758
= 14759 70
= 14758 1
* 446 13457
* 590 6491
= 14763 1
* 5586 590
spec 6017 590 6018
* 5570 590
* 5546 597
= 14768 8913
refl 14767
law 14770
subst 14769 5570 5586 5630 14771
= 1 14768
* 5546 1
* 590 5906
= 14774 14775
spec 6560 127 6561
spec 14776 590 14777
subst 14773 14767 14762 14778 14771
subst 14764 14767 14765 14772 14779
subst 14764 14765 13454 14766 14780
* 446 9535
* 590 6784
= 14783 5626
refl 14782
law 14785
subst 14784 9535 13457 14312 14786
* 590 5646
= 6032 14788
spec 6560 590 6561
spec 14789 127 14790
subst 14761 14782 14762 14787 14791
subst 14761 14762 13454 14781 14792
refl 14757
law 14794
subst 14760 14756 13454 14793 14795
* 14608 1
* 17 6032
= 14797 14798
spec 6578 5723 6579
spec 14799 127 14800
subst 14755 14757 13455 14796 14801
refl 14751
law 14803
subst 14754 14750 13455 14802 14804
* 14609 1
* 5 14797
= 14806 14807
spec 85 5968 5832
spec 14808 127 14809
subst 14749 14751 13456 14805 14810
refl 14746
law 14812
subst 14748 14740 13456 14811 14813
+ 1 14743
= 14744 14815
= 14742 1
* 5968 112
* 1 14818
* 14608 127
* 5 14820
= 14821 59
= 14820 1
* 5723 112
* 5 14824
* 6029 127
* 17 14826
= 14827 70
= 14826 1
* 446 6545
* 590 14109
= 14831 5626
refl 14830
law 14833
subst 14832 6545 6514 14112 14834
spec 14789 112 14790
subst 14829 14830 13915 14835 14836
subst 14829 13915 13445 13944 14837
refl 14825
law 14839
subst 14828 14824 13445 14838 14840
spec 14799 112 14800
subst 14823 14825 13446 14841 14842
refl 14819
law 14844
subst 14822 14818 13446 14843 14845
spec 14808 112 14809
subst 14817 14819 13447 14846 14847
refl 14741
law 14849
subst 14816 14739 13447 14848 14850
subst 14745 14746 14665 14814 14851
* 14609 128
+ 14742 14806
= 14853 14854
* 112 13677
* 17 14856
* 14857 8
* 14857 5
* 14857 1
+ 14859 14860
= 14858 14861
all 14862
spec 74 14602 2332
spec 14863 112 14864
spec 14855 127 14865
subst 14738 14741 14665 14852 14866
refl 14686
law 14868
subst 14737 14684 14665 14867 14869
subst 14690 14691 14666 14735 14870
* 14610 1
+ 14806 14121
= 14872 14873
+ 14857 5
* 14875 1
+ 14860 59
= 14876 14877
all 14878
spec 80 14602 2332
spec 14879 14086 14880
spec 14874 14606 14881
subst 14664 14686 14666 14871 14882
subst 14664 14666 13571 14683 14883
refl 14661
law 14885
subst 14663 14655 13571 14884 14886
+ 1 14658
= 14659 14888
= 14657 1
* 14476 112
+ 14891 14483
* 8862 127
+ 14893 14485
= 14894 1
+ 13444 14483
+ 13482 14485
= 14897 13516
refl 14896
law 14899
subst 14898 14483 13453 14514 14900
= 14894 14518
= 14893 1
* 1 14000
* 6571 127
* 5 14905
= 14906 59
= 14905 1
subst 14908 13994 13443 13999 14001
refl 14904
law 14910
subst 14907 14000 13443 14909 14911
spec 14511 112 14512
subst 14903 14904 13444 14912 14913
refl 14892
law 14915
subst 14902 14891 13444 14914 14916
subst 14895 14896 14636 14901 14917
* 8862 128
+ 14893 14509
= 14919 14920
* 8870 8
* 8870 5
* 8870 1
+ 14923 14924
= 14922 14925
all 14926
spec 74 14476 2332
spec 14927 112 14928
spec 14921 127 14929
subst 14890 14892 14636 14918 14930
refl 14656
law 14932
subst 14889 14654 14636 14931 14933
subst 14660 14661 14637 14887 14934
* 14611 1
+ 14509 14872
= 14936 14937
+ 8870 5
* 14939 1
+ 14924 59
= 14940 14941
all 14942
spec 80 14476 2332
spec 14943 14603 14944
spec 14938 14606 14945
subst 14635 14656 14637 14935 14946
subst 14635 14637 13496 14653 14947
refl 14632
law 14949
subst 14634 14626 13496 14948 14950
+ 1 14629
= 14630 14952
= 14628 1
+ 14091 14482
+ 14094 6767
= 14956 1
+ 13441 14482
+ 13480 6767
= 14959 13509
refl 14958
law 14961
subst 14960 14482 13451 14520 14962
+ 1 6767
= 14956 14964
refl 14955
law 14966
subst 14965 14091 13441 14136 14967
subst 14957 14958 14615 14963 14968
* 6499 128
+ 14094 14132
= 14970 14971
* 6503 8
* 6503 5
+ 14974 6813
= 14973 14975
all 14976
spec 74 64 2332
spec 14977 112 14978
spec 14972 127 14979
subst 14954 14955 14615 14969 14980
refl 14627
law 14982
subst 14953 14625 14615 14981 14983
subst 14631 14632 14616 14951 14984
* 14612 1
+ 14132 14936
= 14986 14987
spec 14148 14604 14149
spec 14988 14606 14989
subst 14614 14627 14616 14985 14990
subst 14614 14616 13466 14624 14991
* 14605 1650
* 14612 1942
= 14994 14986
spec 2797 112 2798
refl 14993
law 14997
subst 14995 1650 14606 14996 14998
* 1 1942
= 12688 15000
= 12687 1
* 5783 5781
* 6838 5783
= 15004 1
+ 14477 14603
+ 14479 1
+ 8862 1
+ 6499 15008
= 15007 15009
+ 14144 1
+ 6503 8
= 15011 15012
all 15013
spec 23 64 2332
spec 15014 14476 15015
spec 15010 14603 15016
* 1543 5781
+ 14533 15018
* 5849 5783
+ 14534 15020
= 15021 1
+ 14477 15018
+ 14479 15020
= 15024 15007
= 15020 1
+ 14086 14602
+ 6520 1
+ 1 6520
= 15028 15029
spec 15 14086 2332
spec 15030 14602 15031
* 1543 5775
+ 5829 15033
* 5849 1543
+ 5851 15035
= 15036 1
+ 14086 15033
+ 6520 15035
= 15039 15028
= 15035 1
* 5 14333
* 5 6029
* 17 15043
= 15044 1
* 64 5723
spec 14134 5723 14135
* 59 5723
* 69 6029
* 1 6029
= 15049 15050
refl 15048
law 15052
subst 15051 59 64 14168 15053
= 1 15049
spec 84 5723 14173
subst 15055 15048 15042 15056 15053
subst 15045 15048 15046 15054 15057
subst 15045 15046 14602 15047 15058
* 590 5775
* 5 15060
* 597 1543
* 17 15062
= 15063 70
= 15062 1
* 1 5546
* 5 5557
= 15067 59
refl 15066
law 15069
subst 15068 5546 5723 14299 15070
* 5627 446
spec 14350 446 14351
* 5626 446
* 5645 590
= 15075 5627
refl 15074
law 15077
subst 15076 5626 5627 14179 15078
= 1 15075
spec 6559 446 14361
subst 15080 15074 15060 15081 15078
subst 15065 15074 15072 15079 15082
subst 15065 15072 15066 15073 15083
subst 15065 15066 14333 15071 15084
refl 15061
law 15086
subst 15064 15060 14333 15085 15087
spec 9083 5775 9084
subst 15041 15061 15042 15088 15089
subst 15041 15042 14602 15059 15090
refl 15038
law 15092
subst 15040 15033 14602 15091 15093
+ 1 15035
= 15036 15095
refl 15034
law 15097
subst 15096 5829 14086 14185 15098
subst 15037 15038 15027 15094 15099
* 6522 8
* 6522 5
+ 15102 6793
= 15101 15103
all 15104
spec 74 1543 2332
spec 15105 1 15106
spec 5854 5775 15107
subst 15026 15034 15027 15100 15108
subst 15026 15027 14603 15032 15109
refl 15023
law 15111
subst 15025 15018 14603 15110 15112
+ 1 15020
= 15021 15114
refl 15019
law 15116
subst 15115 14533 14477 14572 15117
subst 15022 15023 15006 15113 15118
spec 14197 5781 14203
subst 15005 15019 15006 15119 15120
subst 15005 15006 14605 15017 15121
* 5783 12078
* 6838 1120
= 15124 14195
refl 15123
law 15126
subst 15125 12078 5781 14579 15127
* 1 1120
= 12687 15129
refl 12079
law 15131
subst 15130 1120 5783 14226 15132
subst 15002 15123 15003 15128 15133
subst 15002 15003 14605 15122 15134
refl 12080
law 15136
subst 15001 12079 14605 15135 15137
subst 12689 14993 14607 14999 15138
subst 12689 14607 13466 14992 15139
subst 12689 13466 12696 14601 15140
subst 12689 12696 6483 13440 15141
mp 12081 12686 15142
mp 12077 2332 15143
intro 15144
gen 15145
mp 6360 6361 15146
intro 15147
dne 15148
mp 12046 2332 15149
intro 15150
gen 15151
mp 6360 6361 15152
intro 15153
dne 15154
mp 12014 2332 15155
intro 15156
gen 15157
mp 6360 6361 15158
intro 15159
dne 15160
intro 15161
intro 15162
intro 15163
gen 15164
gen 15165
gen 15166
gen 15167
gen 15168
mp 1980 11989 15169
intro 15170
mp 1649 2332 3309
spec 181 5 2332
= 740 5
imp 15174 89
all 15175
imp 15176 89
imp 108 15177
imp 1267 15178
imp 108 10807
imp 10057 15180
all 15181
spec 125 6 2332
spec 15182 1 15183
spec 15179 5 15184
mp 186 15185 2332
mp 204 15186 2332
mp 11680 15173 15187
intro 15188
dne 15189
intro 15190
mp 1726 15172 15191
intro 15192
intro 15193
gen 15194
gen 15195
mp 1732 15171 15196
intro 15197
* 5 798
s 15199
+ 15200 1
= 15201 283
imp 15202 89
all 15203
imp 15204 89
+ 288 15199
= 127 15206
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 15205 15211
imp 15212 89
imp 277 15213
imp 1116 15214
all 15215
all 15216
imp 15217 1135
imp 15218 89
imp 15219 89
imp 258 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
= 17 5773
imp 15229 89
imp 15228 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
* 5 1036
s 15236
+ 15237 1
= 15238 283
imp 15239 89
all 15240
imp 15241 89
+ 288 15236
= 127 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15242 15248
imp 15249 89
imp 277 15250
imp 1457 15251
all 15252
all 15253
imp 15254 3601
imp 15255 89
imp 15256 89
imp 258 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
= 112 5775
imp 15266 89
imp 15265 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
s 12704
= 7 15273
imp 15274 89
all 15275
imp 15276 89
* 1 15273
+ 15278 5
= 112 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 15277 15284
imp 15285 89
imp 15286 89
all 15287
= 446 270
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 268 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
all 15298
spec 417 5 2332
spec 15299 1 15300
spec 415 112 15301
* 5 1179
s 15303
+ 15304 1
= 15305 283
imp 15306 89
all 15307
imp 15308 89
+ 288 15303
= 127 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15309 15315
imp 15316 89
imp 277 15317
imp 1218 15318
all 15319
all 15320
imp 15321 2594
imp 15322 89
imp 15323 89
imp 258 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
= 127 5627
imp 15333 89
imp 15332 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
spec 15337 1 2332
= 127 251
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
imp 249 15345
imp 15346 89
= 590 270
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 268 15352
imp 15353 89
= 590 15206
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 15205 15359
imp 15360 89
imp 15354 15361
imp 1116 15362
all 15363
all 15364
= 169 1121
imp 15366 89
all 15367
imp 15368 89
+ 1126 17
= 127 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15369 15375
imp 15376 89
imp 15377 89
imp 15365 15378
imp 15379 89
imp 15380 89
imp 15347 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
spec 15263 17 2332
s 6908
= 243 15388
imp 15389 89
all 15390
imp 15391 89
* 1 15388
+ 15393 51
= 112 15394
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 15392 15399
imp 15400 89
* 281 127
s 15402
= 1608 15403
imp 15404 89
all 15405
imp 15406 89
* 1 15403
+ 15408 1606
= 446 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15407 15414
imp 15415 89
imp 822 15416
imp 948 15417
all 15418
all 15419
imp 15420 15287
imp 15421 89
imp 15422 89
imp 15401 15423
imp 15424 89
spec 15384 5 2332
mp 15401 2332 2332
= 7 462
imp 15428 89
all 15429
imp 15430 89
* 1 462
+ 15432 5
= 590 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15431 15438
imp 15439 89
* 9820 446
s 15441
= 15201 15442
imp 15443 89
all 15444
imp 15445 89
* 1 15442
+ 15447 15199
= 590 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15446 15453
imp 15454 89
imp 15440 15455
imp 10630 15456
= 169 1187
imp 15458 89
all 15459
imp 15460 89
* 281 590
s 15462
= 15238 15463
imp 15464 89
all 15465
imp 15466 89
* 1 15463
+ 15468 15236
= 597 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 15467 15474
imp 15475 89
imp 606 15476
imp 15461 15477
all 15478
spec 15479 5 2332
spec 15457 1 15480
= 2620 1022
imp 15482 89
all 15483
imp 15484 89
= 6730 5
imp 15486 89
all 15487
imp 15488 89
imp 15489 15177
imp 10597 15490
spec 15182 590 15183
spec 15491 848 15492
mp 948 15493 2332
spec 102 590 2332
mp 15485 15494 15495
mp 3814 15481 15496
mp 822 15497 2332
intro 15498
intro 15499
gen 15500
gen 15501
mp 15420 2332 15502
mp 15286 15503 2332
intro 15504
mp 15422 15427 15505
intro 15506
mp 15425 15426 15507
intro 15508
mp 15386 15387 15509
intro 15510
mp 15265 2332 15511
* 1899 17
s 15513
= 1545 15514
imp 15515 89
all 15516
imp 15517 89
* 1 15514
+ 15519 1543
= 112 15520
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 15518 15525
imp 15526 89
= 637 15514
imp 15528 89
all 15529
imp 15530 89
+ 15519 127
= 112 15532
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 15531 15537
imp 15538 89
* 4317 112
s 15540
= 1046 15541
imp 15542 89
all 15543
imp 15544 89
* 1 15541
+ 15546 446
= 127 15547
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15545 15552
imp 15553 89
= 7 15541
imp 15555 89
all 15556
imp 15557 89
+ 15546 5
= 127 15559
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 15558 15564
imp 15565 89
= 127 1
imp 15566 15567
imp 15554 15568
* 10495 127
s 15570
= 169 15571
imp 15572 89
all 15573
imp 15574 89
* 1 15571
+ 15576 17
= 446 15577
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
imp 15575 15582
imp 15583 89
= 7 15571
imp 15585 89
all 15586
imp 15587 89
+ 15576 5
= 446 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
imp 15596 104
imp 15584 15597
all 15598
= 169 462
imp 15600 89
all 15601
imp 15602 89
+ 15432 17
= 590 15604
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 15603 15609
imp 15610 89
imp 15440 104
imp 15611 15612
all 15613
all 15614
= 597 540
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 538 15620
imp 15621 89
= 597 692
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
imp 691 15627
imp 15628 89
imp 15629 104
imp 15622 15630
all 15631
all 15632
all 15633
spec 705 17 2332
spec 15634 5 15635
spec 15615 636 15636
spec 15599 112 15637
spec 15569 5775 15638
mp 15539 15639 2332
= 2333 848
imp 15641 89
all 15642
imp 15643 89
s 12707
= 7 15645
imp 15646 89
all 15647
imp 15648 89
* 1 15645
+ 15650 5
= 127 15651
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
imp 15649 15656
imp 15657 89
= 1578 15541
imp 15659 89
all 15660
imp 15661 89
+ 15546 1576
= 127 15663
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15662 15668
imp 15669 89
imp 15658 15670
imp 15644 15671
imp 3814 15417
all 15673
spec 15674 127 2332
spec 15672 1 15675
mp 4596 15676 4661
mp 15286 15677 2332
mp 15527 15640 15678
mp 15266 15512 15679
intro 15680
mp 15269 15340 15681
intro 15682
mp 15339 2332 15683
intro 15684
gen 15685
mp 15288 15302 15686
intro 15687
dne 15688
intro 15689
mp 932 2332 2332
intro 15691
intro 15692
mp 1595 2332 15693
intro 15694
dne 15695
mp 932 15690 15696
intro 15697
mp 1594 2332 2332
intro 15699
intro 15700
mp 1595 2332 15701
intro 15702
dne 15703
mp 1594 15698 15704
intro 15705
mp 1596 2332 2332
intro 15707
intro 15708
mp 1598 2332 15709
intro 15710
dne 15711
mp 1596 15706 15712
intro 15713
mp 258 2332 2332
intro 15715
intro 15716
mp 1598 2332 15717
intro 15718
dne 15719
mp 258 15714 15720
intro 15721
mp 1599 15722 2332
mp 15272 2332 15723
intro 15724
gen 15725
mp 1601 2332 15726
intro 15727
dne 15728
mp 15235 2332 15729
intro 15730
gen 15731
mp 1604 2332 15732
intro 15733
dne 15734
intro 15735
gen 15736
gen 15737
gen 15738
mp 1647 15198 15739
intro 15740
= 5 51
= 17 51
= 637 15388
imp 15744 89
all 15745
imp 15746 89
+ 15393 127
= 112 15748
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 15747 15753
imp 15754 89
= 7 15388
imp 15756 89
all 15757
imp 15758 89
+ 15393 5
= 112 15760
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
imp 15759 15765
imp 15766 89
imp 15767 2882
imp 15755 15768
s 6910
= 169 15770
imp 15771 89
all 15772
imp 15773 89
* 1 15770
+ 15775 17
= 127 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15774 15781
imp 15782 89
= 7 15770
imp 15784 89
all 15785
imp 15786 89
+ 15775 5
= 127 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15787 15793
imp 15794 89
imp 15795 104
imp 15783 15796
all 15797
= 590 540
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 538 15803
imp 15804 89
= 590 692
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 691 15810
imp 15811 89
imp 15812 104
imp 15805 15813
all 15814
all 15815
all 15816
spec 705 5 2332
spec 15817 1 15818
spec 703 0 15819
spec 15798 17 15820
spec 15769 51 15821
mp 905 15822 2332
mp 258 15823 2332
intro 15824
mp 905 2332 2332
intro 15826
intro 15827
mp 1562 2332 15828
intro 15829
dne 15830
mp 905 15825 15831
intro 15832
mp 1561 2332 2332
intro 15834
intro 15835
mp 1562 2332 15836
intro 15837
dne 15838
mp 1561 15833 15839
intro 15840
mp 1563 2332 2332
intro 15842
intro 15843
mp 1565 2332 15844
intro 15845
dne 15846
mp 1563 15841 15847
intro 15848
mp 1565 2332 15717
intro 15850
dne 15851
mp 258 15849 15852
intro 15853
mp 1566 15854 2332
mp 15743 2332 15855
intro 15856
gen 15857
mp 1568 2332 15858
intro 15859
dne 15860
mp 15742 2332 15861
intro 15862
gen 15863
mp 1571 2332 15864
intro 15865
dne 15866
intro 15867
gen 15868
gen 15869
mp 1575 15741 15870
intro 15871
imp 262 1450
= 2 17
imp 15874 89
all 15875
imp 15876 89
= 1452 446
imp 1675 1520
imp 15879 89
imp 15880 89
imp 15878 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15877 15895
imp 15896 89
imp 15873 15897
imp 15898 89
* 55 51
= 15900 1
+ 0 5
= 15902 5
+ 0 17
= 15904 17
= 15900 5
= 740 0
imp 15907 89
all 15908
imp 15909 89
imp 15910 1450
= 2 112
imp 15912 89
all 15913
imp 15914 89
= 1452 590
imp 1214 1520
imp 15917 89
imp 15918 89
imp 15916 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 15915 15933
imp 15934 89
imp 15911 15935
imp 15936 89
imp 15906 15937
imp 978 15938
imp 312 15939
imp 1016 15940
imp 15905 15941
= 1452 112
= 637 0
imp 15944 89
all 15945
imp 15946 89
imp 15947 1450
= 2 127
imp 15949 89
all 15950
imp 15951 89
= 1452 597
imp 1348 1520
imp 15954 89
imp 15955 89
imp 15953 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15952 15970
imp 15971 89
imp 15948 15972
imp 15973 89
imp 1513 15974
imp 1146 15975
imp 1511 15976
imp 11745 15977
imp 15943 15978
all 15979
+ 0 127
= 15981 127
= 1046 0
imp 15983 89
all 15984
imp 15985 89
imp 15986 1450
= 2 446
imp 15988 89
all 15989
imp 15990 89
= 1452 765
imp 1780 1520
imp 15993 89
imp 15994 89
imp 15992 15995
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
imp 16006 89
all 16007
imp 16008 89
imp 15991 16009
imp 16010 89
imp 15987 16011
imp 16012 89
imp 1513 16013
imp 6433 16014
imp 1511 16015
imp 1487 16016
imp 15982 16017
all 16018
all 16019
= 2333 0
imp 16021 89
all 16022
imp 16023 89
imp 16024 1450
= 2 590
imp 16026 89
all 16027
imp 16028 89
= 1452 798
imp 3112 1520
imp 16031 89
imp 16032 89
imp 16030 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16029 16047
imp 16048 89
imp 16025 16049
imp 16050 89
imp 1513 16051
imp 1146 16052
imp 1511 16053
imp 1675 16054
imp 15878 16055
all 16056
all 16057
all 16058
= 1023 0
imp 16060 89
all 16061
imp 16062 89
imp 16063 1028
= 2 597
imp 16065 89
all 16066
imp 16067 89
= 1452 1036
imp 1511 1152
imp 16070 89
imp 16071 89
imp 1075 16072
imp 16073 89
imp 16074 89
imp 16069 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
all 16087
imp 16088 89
imp 16068 16089
imp 16090 89
imp 16064 16091
imp 16092 89
imp 1251 16093
imp 1146 16094
imp 1511 16095
imp 1214 16096
imp 15916 16097
all 16098
all 16099
all 16100
all 16101
spec 11959 0 11960
spec 16102 51 16103
spec 16059 5 16104
spec 16020 1 16105
spec 15980 51 16106
spec 15942 1 16107
spec 3 5 2332
mp 15903 16108 16109
mp 847 16110 2332
mp 312 16111 2332
mp 847 16112 2332
* 244 51
= 16114 1
= 16114 52
refl 15900
law 16117
subst 16116 55 1 5919 16118
subst 16115 52 1 5872 16119
mp 15901 16113 16120
mp 15899 2332 16121
intro 16122
gen 16123
mp 891 11676 16124
intro 16125
dne 16126
gen 16127
mp 1542 15872 16128
intro 16129
spec 181 590 2332
= 2620 5
imp 16132 89
all 16133
imp 16134 89
= 7010 5
imp 16136 89
all 16137
imp 16138 89
imp 16135 16139
imp 11064 16140
= 7126 17
imp 16142 89
all 16143
imp 16144 89
= 7126 5
imp 16146 89
all 16147
imp 16148 89
imp 108 16149
imp 16145 16150
all 16151
spec 125 848 2332
spec 16152 446 16153
spec 16141 590 16154
mp 1027 16155 2332
spec 1032 112 2332
mp 1178 16157 2332
intro 16158
mp 1034 16156 16159
mp 11879 16131 16160
intro 16161
dne 16162
intro 16163
mp 1029 2332 16164
+ 765 590
= 16166 798
imp 7405 2462
imp 16168 89
imp 16169 89
imp 2459 16170
imp 16171 89
imp 16172 89
imp 3112 16173
imp 16174 89
imp 16175 89
imp 16167 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
spec 1170 112 2332
+ 597 446
= 16189 765
= 1023 1755
imp 16191 89
all 16192
imp 16193 89
+ 1760 597
= 17 16195
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 16194 16200
imp 16201 89
imp 16202 89
imp 1752 16203
imp 16204 89
imp 16205 89
imp 258 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 13014 89
imp 6358 16215
imp 16216 89
imp 16217 89
imp 1804 16218
imp 16219 89
imp 16220 89
imp 16214 16221
imp 16222 89
imp 16223 89
imp 16190 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
spec 16185 17 2332
= 10397 597
= 2333 1323
imp 16235 89
all 16236
imp 16237 89
+ 1328 590
= 17 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16238 16244
imp 16245 89
imp 16246 89
imp 1320 16247
imp 16248 89
imp 16249 89
imp 258 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 12981 89
imp 6433 16259
imp 16260 89
imp 16261 89
imp 1214 16262
imp 16263 89
imp 16264 89
imp 16258 16265
imp 16266 89
imp 16267 89
imp 16234 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
spec 16230 5 2332
spec 16271 1 2332
mp 1178 2332 2332
mp 1214 2332 2332
mp 1249 2332 2332
mp 1146 2332 2332
mp 1251 16279 2332
intro 16280
mp 1271 16278 16281
intro 16282
mp 1274 16277 16283
intro 16284
mp 1277 16276 16285
intro 16286
mp 1280 16275 16287
intro 16288
mp 16273 16274 16289
intro 16290
mp 16232 16233 16291
intro 16292
mp 16187 16188 16293
intro 16294
intro 16295
mp 1173 16165 16296
intro 16297
intro 16298
intro 16299
intro 16300
intro 16301
intro 16302
gen 16303
gen 16304
gen 16305
gen 16306
gen 16307
gen 16308
gen 16309
mp 1445 16130 16310
intro 16311
= 127 112
= 446 127
= 590 446
* 590 193
* 446 193
= 16316 16317
* 597 193
= 16319 16316
= 597 590
imp 16320 16321
* 765 193
= 16323 221
= 765 5
imp 16324 16325
all 16326
spec 229 590 2332
spec 16327 446 16328
spec 16322 1 16329
= 5646 5626
* 597 430
= 16332 1
* 446 69
* 69 446
* 430 590
= 16336 1
* 590 430
= 1 16338
= 16338 1
= 16338 5626
refl 16334
law 16342
subst 16341 69 6499 6707 16343
subst 16340 6506 6490 6685 16344
subst 16339 16334 6490 16345 16343
= 16336 5627
refl 16335
law 16348
subst 16347 69 6499 6707 16349
subst 16337 6767 6490 6817 16350
subst 16337 6490 16334 16346 16351
= 1 16336
* 335 590
= 16354 127
imp 6358 16355
imp 7957 16356
imp 8297 16357
imp 8273 16358
imp 13011 16359
= 2460 446
imp 7405 16361
imp 1112 16362
imp 8424 16363
imp 8400 16364
imp 13045 16365
all 16366
imp 2687 7544
imp 8551 16368
imp 8527 16369
imp 13079 16370
all 16371
all 16372
imp 8562 7556
imp 8629 7631
imp 16375 89
imp 16376 89
imp 8605 16377
imp 16378 89
imp 16379 89
imp 8571 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 8569 16394
imp 16395 89
imp 16374 16396
imp 16397 89
imp 8154 7656
imp 8120 16399
imp 8086 16400
imp 16398 16401
all 16402
all 16403
all 16404
spec 8770 446 8847
spec 16405 127 16406
spec 16373 112 16407
spec 16367 17 16408
spec 16360 5 16409
mp 12978 16410 2332
mp 8075 16411 2332
mp 7957 16412 2332
mp 1348 16413 2332
mp 1699 16414 2332
subst 16353 16335 112 16415 16349
subst 15567 16335 16334 16352 16416
subst 8984 112 16334 16417 8857
= 1 6477
subst 16419 6474 8862 8991 8989
= 16332 5646
* 590 69
refl 16422
law 16423
subst 16421 69 6499 6707 16424
subst 16333 9026 8862 9165 16425
subst 16333 8862 6474 16420 16426
subst 16333 6474 16334 16418 16427
subst 16331 69 193 2332 16428
mp 16318 16330 16429
mp 16315 2332 16430
intro 16431
gen 16432
mp 6376 6446 16433
intro 16434
dne 16435
mp 16314 2332 16436
intro 16437
gen 16438
mp 6369 6370 16439
intro 16440
dne 16441
mp 16313 2332 16442
intro 16443
gen 16444
mp 6360 6361 16445
intro 16446
dne 16447
mp 10799 2332 16448
intro 16449
gen 16450
mp 6360 6361 16451
intro 16452
dne 16453
mp 37 2332 16454
intro 16455
gen 16456
mp 1310 6344 16457
intro 16458
dne 16459
mp 104 2332 16460
intro 16461
spec 9287 1 9323
mp 1305 16463 2332
mp 1427 16464 2332
subst 3360 1 0 16465 3369
subst 3359 0 1 16466 9326
mp 104 2332 16467
intro 16468
mp 6335 16462 16469
intro 16470
dne 16471
intro 16472
intro 16473
gen 16474
gen 16475
gen 16476
gen 16477
mp 1433 16312 16478
intro 16479
mp 1268 2332 2332
intro 16481
intro 16482
mp 1295 2332 16483
intro 16484
dne 16485
mp 1267 16486 2332
intro 16487
intro 16488
gen 16489
gen 16490
gen 16491
mp 1301 16480 16492
intro 16493
mp 1173 2332 2332
intro 16495
intro 16496
mp 1175 2332 16497
intro 16498
dne 16499
mp 1034 16500 16159
= 16335 112
= 16336 127
* 127 112
* 16504 597
= 16505 446
* 5570 765
= 16507 590
* 5546 798
= 16509 1
= 1 597
= 7126 1050
imp 16512 89
all 16513
imp 16514 89
+ 1055 798
= 17 16516
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16515 16521
imp 16522 89
imp 16523 89
imp 1045 16524
imp 16525 89
imp 16526 89
imp 258 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
= 7268 8129
imp 16536 89
all 16537
imp 16538 89
+ 8134 1036
= 17 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16539 16545
imp 16546 89
imp 16547 89
imp 8127 16548
imp 16549 89
imp 16550 89
imp 258 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
= 740 8129
imp 16560 89
all 16561
imp 16562 89
+ 8134 112
= 17 16564
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
imp 16563 16569
imp 16570 89
imp 16571 89
imp 8127 16572
imp 16573 89
imp 16574 89
imp 258 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
= 597 1
imp 16583 16584
imp 16559 16585
= 740 8095
imp 16587 89
all 16588
imp 16589 89
+ 8100 112
= 17 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 16590 16596
imp 16597 89
imp 16598 89
imp 8093 16599
imp 16600 89
imp 16601 89
imp 258 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
imp 16610 104
imp 8248 16611
all 16612
spec 1020 1036 2332
spec 16613 590 16614
spec 16586 17 16615
mp 16535 16616 2332
mp 1075 16617 2332
refl 590
law 16619
subst 16511 590 17 16618 16620
* 5775 798
= 16622 112
= 7010 1087
imp 16624 89
all 16625
imp 16626 89
+ 1092 765
= 17 16628
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16627 16633
imp 16634 89
imp 16635 89
imp 1083 16636
imp 16637 89
imp 16638 89
imp 258 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
= 740 1050
imp 16648 89
all 16649
imp 16650 89
+ 1055 112
= 17 16652
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 16651 16657
imp 16658 89
imp 16659 89
imp 1045 16660
imp 16661 89
imp 16662 89
imp 258 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 2795
imp 16535 16672
imp 16583 104
imp 8154 16674
all 16675
spec 1020 798 2332
spec 16676 446 16677
spec 16673 5 16678
mp 16647 16679 2332
mp 1112 16680 2332
subst 2962 446 5 16681 2964
* 70 798
= 16683 112
= 1 446
= 1023 1323
imp 16686 89
all 16687
imp 16688 89
+ 1328 597
= 17 16690
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
imp 16689 16695
imp 16696 89
imp 16697 89
imp 1320 16698
imp 16699 89
imp 16700 89
imp 258 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
= 7010 1755
imp 16710 89
all 16711
imp 16712 89
+ 1760 765
= 17 16714
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 16713 16719
imp 16720 89
imp 16721 89
imp 1752 16722
imp 16723 89
imp 16724 89
imp 258 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
= 446 1
imp 8037 16734
imp 16733 16735
imp 7981 104
imp 1112 16737
all 16738
spec 1020 597 2332
spec 16739 127 16740
spec 16736 1 16741
mp 16709 16742 2332
imp 589 297
all 16744
all 16745
s 2183
= 637 16747
imp 16748 89
all 16749
imp 16750 89
* 1 16747
+ 16752 127
= 17 16753
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 16751 16758
imp 16759 89
imp 16760 89
imp 16746 16761
imp 16762 89
imp 16763 89
imp 258 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
+ 798 597
= 1035 16773
= 2794 6731
= 127 765
imp 16775 16776
= 2796 13
= 446 5
imp 16778 16779
all 16780
spec 46 112 2332
spec 16781 597 16782
spec 16777 798 16783
+ 1036 127
= 16785 1
+ 1036 765
= 1 16787
refl 16773
law 16789
subst 16788 16773 1036 2332 16790
subst 16786 1036 16773 16791 2332
mp 16774 16784 16792
subst 16772 112 597 16793 2332
mp 6417 16743 16794
refl 127
law 16796
subst 16685 127 1 16795 16797
subst 16684 1 127 16798 2332
subst 16623 5 446 16682 16799
subst 16510 17 590 16621 16800
intro 16801
mp 1148 2332 2332
intro 16803
intro 16804
mp 1150 2332 16805
intro 16806
dne 16807
mp 1148 16802 16808
intro 16809
intro 16279
intro 16811
mp 1150 2332 16812
intro 16813
dne 16814
mp 1146 16810 16815
intro 16816
mp 1151 2332 2332
intro 16818
intro 16819
mp 1153 2332 16820
intro 16821
dne 16822
mp 1151 16817 16823
intro 16824
mp 1112 2332 2332
intro 16826
intro 16827
mp 1153 2332 16828
intro 16829
dne 16830
mp 1112 16825 16831
intro 16832
mp 1154 2332 2332
intro 16834
intro 16835
mp 1156 2332 16836
intro 16837
dne 16838
mp 1154 16833 16839
intro 16840
mp 1075 2332 2332
intro 16842
intro 16843
mp 1156 2332 16844
intro 16845
dne 16846
mp 1075 16841 16847
intro 16848
mp 1157 2332 2332
intro 16850
intro 16851
mp 1159 2332 16852
intro 16853
dne 16854
mp 1157 16849 16855
intro 16856
mp 1037 2332 2332
intro 16858
intro 16859
mp 1159 2332 16860
intro 16861
dne 16862
mp 1037 16857 16863
intro 16864
mp 1160 16865 2332
mp 16508 2332 16866
intro 16867
gen 16868
mp 1162 2332 16869
intro 16870
dne 16871
mp 16506 2332 16872
intro 16873
gen 16874
mp 1165 2332 16875
intro 16876
dne 16877
mp 16503 2332 16878
intro 16879
gen 16880
mp 1168 2332 16881
intro 16882
dne 16883
mp 16502 2332 16884
intro 16885
gen 16886
mp 1171 16501 16887
intro 16888
dne 16889
intro 16890
intro 16891
intro 16892
intro 16893
intro 16894
gen 16895
gen 16896
gen 16897
gen 16898
gen 16899
gen 16900
gen 16901
mp 1263 16494 16902
intro 16903
imp 3814 297
all 16905
all 16906
= 637 3819
imp 16908 89
all 16909
imp 16910 89
+ 3824 127
= 17 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 16911 16917
imp 16918 89
imp 16919 89
imp 16907 16920
imp 16921 89
imp 16922 89
imp 258 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16907 3833
imp 16932 89
imp 16933 89
imp 258 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 104
imp 16931 16943
all 16944
all 16945
imp 1020 16946
all 16947
imp 917 104
imp 1511 16949
all 16950
all 16951
ind 1020
spec 919 1 2332
mp 917 16954 2332
subst 3360 1 51 16955 3369
spec 919 5 2332
mp 1511 16957 2332
subst 3359 51 1 16956 16958
intro 16959
intro 16960
gen 16961
gen 16962
mp 16952 16953 16963
= 17 385
imp 16965 89
imp 1146 16966
imp 16967 89
imp 16968 89
all 16969
imp 4313 297
all 16971
all 16972
imp 16973 4333
imp 16974 89
imp 16975 89
imp 258 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
= 5 646
imp 16985 89
imp 6433 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16984 16991
spec 988 17 2332
spec 16992 5 16993
mp 16931 16994 2332
= 17 646
imp 16996 89
imp 6433 16997
imp 16998 89
imp 16999 89
all 17000
= 637 4319
imp 17002 89
all 17003
imp 17004 89
+ 4324 127
= 17 17006
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 17005 17011
imp 17012 89
imp 17013 89
imp 16973 17014
imp 17015 89
imp 17016 89
imp 258 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 15461 297
all 17026
all 17027
* 10495 5
s 17029
= 740 17030
imp 17031 89
all 17032
imp 17033 89
* 1 17030
+ 17035 112
= 17 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 17034 17041
imp 17042 89
imp 17043 89
imp 17028 17044
imp 17045 89
imp 17046 89
imp 258 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
= 5 12078
imp 17056 89
imp 6358 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 17055 17062
spec 988 112 2332
spec 17063 5 17064
mp 17025 17065 2332
= 12704 1
mp 16996 2332 2332
intro 17068
intro 17069
mp 16998 2332 17070
intro 17071
dne 17072
subst 3047 17 646 17073 3179
= 12704 12078
imp 6358 3359
imp 1675 17076
imp 7405 104
imp 1372 17078
all 17079
spec 17080 5 2332
spec 17077 1 17081
= 112 643
imp 17083 89
imp 1699 17084
mp 1699 2332 2332
intro 17086
intro 17087
mp 17085 2332 17088
intro 17089
dne 17090
mp 1699 17082 17091
mp 6433 2332 2332
intro 17093
intro 17094
mp 16998 2332 17095
intro 17096
dne 17097
mp 6433 17092 17098
refl 643
law 17100
subst 17075 5 1 17099 17101
subst 17067 646 17 17074 17102
mp 17083 2332 2332
intro 17104
intro 17105
mp 17085 2332 17106
intro 17107
dne 17108
subst 15567 643 17 17103 17109
mp 10799 2332 17110
intro 17111
gen 17112
mp 17001 17066 17113
intro 17114
dne 17115
mp 37 2332 17116
intro 17117
gen 17118
mp 16970 16995 17119
intro 17120
dne 17121
intro 17122
intro 17123
gen 17124
gen 17125
intro 17126
gen 17127
mp 16948 16964 17128
mp 1021 16904 17129
intro 17130
imp 944 326
all 17132
imp 991 17133
all 17134
imp 917 326
all 17136
ind 991
spec 317 0 2332
subst 326 51 1 16956 17139
intro 17140
gen 17141
mp 17137 17138 17142
= 5 385
imp 17144 89
imp 1146 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 16942 17150
spec 988 5 2332
spec 17151 1 17152
mp 944 17153 2332
subst 3945 5 979 2332 4270
= 313 380
imp 17156 89
all 17157
imp 17158 89
= 313 636
imp 17160 89
all 17161
imp 17162 89
= 313 643
imp 17164 89
all 17165
imp 17166 89
imp 326 17167
imp 17163 17168
spec 333 168 2332
spec 17169 1 17170
spec 317 17 2332
mp 17159 17171 17172
imp 1146 326
spec 17174 1 2332
mp 978 17175 2332
mp 326 17173 17176
subst 326 979 5 17155 17177
intro 17178
mp 980 2332 2332
intro 17180
intro 17181
mp 982 2332 17182
intro 17183
dne 17184
mp 980 17179 17185
intro 17186
mp 978 2332 2332
intro 17188
intro 17189
mp 982 2332 17190
intro 17191
dne 17192
mp 978 17187 17193
intro 17194
mp 983 17195 2332
mp 322 2332 17196
intro 17197
gen 17198
mp 985 17154 17199
intro 17200
dne 17201
intro 17202
gen 17203
intro 17204
gen 17205
mp 17135 17143 17206
mp 992 17131 17207
intro 17208
imp 16970 89
= 112 646
imp 17211 89
imp 6433 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
= 127 12078
imp 17218 89
imp 6358 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
spec 17222 1 2332
= 590 289
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
imp 287 17230
imp 17231 89
imp 15354 17232
imp 1116 17233
all 17234
all 17235
imp 17236 15378
imp 17237 89
imp 17238 89
imp 15347 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
spec 6431 17 2332
= 280 15403
imp 17246 89
all 17247
imp 17248 89
+ 15408 278
= 446 17250
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 17249 17255
imp 17256 89
imp 822 17257
imp 948 17258
all 17259
all 17260
imp 17261 15287
imp 17262 89
imp 17263 89
imp 15401 17264
imp 17265 89
spec 17242 5 2332
+ 16747 1
= 17268 15442
imp 17269 89
all 17270
imp 17271 89
+ 15447 2183
= 590 17273
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 17272 17278
imp 17279 89
imp 15440 17280
imp 10630 17281
= 280 15463
imp 17283 89
all 17284
imp 17285 89
+ 15468 278
= 597 17287
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
imp 17286 17292
imp 17293 89
imp 606 17294
imp 15461 17295
all 17296
spec 17297 5 2332
spec 17282 1 17298
mp 3814 17299 15496
mp 822 17300 2332
intro 17301
intro 17302
gen 17303
gen 17304
mp 17261 2332 17305
mp 15286 17306 2332
intro 17307
mp 17263 15427 17308
intro 17309
mp 17266 17267 17310
intro 17311
mp 17244 17245 17312
intro 17313
mp 6433 2332 17314
+ 953 1
= 17316 15514
imp 17317 89
all 17318
imp 17319 89
+ 15519 952
= 112 17321
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 17320 17326
imp 17327 89
spec 15569 646 15638
mp 15539 17329 2332
+ 1121 1
= 17331 15541
imp 17332 89
all 17333
imp 17334 89
+ 15546 1120
= 127 17336
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
imp 17335 17341
imp 17342 89
imp 15658 17343
imp 15644 17344
imp 3814 17258
all 17346
spec 17347 127 2332
spec 17345 1 17348
mp 4596 17349 4661
mp 15286 17350 2332
mp 17328 17330 17351
mp 17211 17315 17352
intro 17353
mp 17214 17225 17354
intro 17355
mp 17224 2332 17356
intro 17357
gen 17358
mp 15288 15302 17359
intro 17360
dne 17361
intro 17362
mp 934 2332 15693
intro 17364
dne 17365
mp 932 17363 17366
intro 17367
mp 855 2332 2332
intro 17369
intro 17370
mp 934 2332 17371
intro 17372
dne 17373
mp 855 17368 17374
intro 17375
mp 935 2332 2332
intro 17377
intro 17378
mp 937 2332 17379
intro 17380
dne 17381
mp 935 17376 17382
intro 17383
mp 937 2332 15717
intro 17385
dne 17386
mp 258 17384 17387
intro 17388
mp 938 17389 2332
mp 17217 2332 17390
intro 17391
gen 17392
mp 940 2332 17393
intro 17394
dne 17395
mp 17210 2332 17396
intro 17397
gen 17398
mp 943 2332 17399
intro 17400
dne 17401
intro 17402
gen 17403
gen 17404
mp 989 17209 17405
intro 17406
mp 907 2332 15828
intro 17408
dne 17409
mp 905 15825 17410
intro 17411
mp 300 2332 2332
intro 17413
intro 17414
mp 907 2332 17415
intro 17416
dne 17417
mp 300 17412 17418
intro 17419
mp 908 2332 2332
intro 17421
intro 17422
mp 910 2332 17423
intro 17424
dne 17425
mp 908 17420 17426
intro 17427
mp 910 2332 15717
intro 17429
dne 17430
mp 258 17428 17431
intro 17432
mp 911 17433 2332
mp 15743 2332 17434
intro 17435
gen 17436
mp 913 2332 17437
intro 17438
dne 17439
mp 15742 2332 17440
intro 17441
gen 17442
mp 916 2332 17443
intro 17444
dne 17445
intro 17446
gen 17447
mp 920 17407 17448
intro 17449
imp 944 89
all 17451
imp 17452 89
imp 892 17453
all 17454
imp 917 89
all 17456
imp 17457 89
ind 892
spec 17456 51 2332
mp 312 17460 2332
intro 17461
mp 17458 17459 17462
imp 16942 89
all 17464
imp 17465 89
spec 17464 58 2332
s 6362
+ 17468 1
= 17469 3819
imp 17470 89
all 17471
imp 17472 89
+ 3824 6362
= 17 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17473 17479
imp 17480 89
imp 17481 89
imp 16907 17482
imp 17483 89
imp 17484 89
imp 258 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 978 17493
spec 888 5 2332
spec 17494 1 17495
mp 847 17496 2332
mp 886 17467 17497
intro 17498
mp 17466 2332 17499
intro 17500
gen 17501
mp 891 2332 17502
intro 17503
dne 17504
intro 17505
gen 17506
mp 17455 17463 17507
mp 893 17450 17508
intro 17509
* 638 127
s 17511
+ 17512 1
= 17513 3819
imp 17514 89
all 17515
imp 17516 89
+ 3824 17511
= 17 17518
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 17517 17523
imp 17524 89
imp 17525 89
imp 16907 17526
imp 17527 89
imp 17528 89
imp 258 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
* 848 446
s 17538
+ 17539 1
= 17540 4319
imp 17541 89
all 17542
imp 17543 89
+ 4324 17538
= 17 17545
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
imp 17544 17550
imp 17551 89
imp 17552 89
imp 16973 17553
imp 17554 89
imp 17555 89
imp 258 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
= 7 459
imp 17565 89
all 17566
imp 17567 89
* 1 459
+ 17569 5
= 590 17570
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
imp 17568 17575
imp 17576 89
imp 17577 277
imp 4313 17578
all 17579
all 17580
imp 17581 89
imp 17552 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
all 17588
imp 606 277
imp 15461 17590
all 17591
all 17592
imp 17593 89
imp 17043 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
* 380 17
= 798 767
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 764 17608
imp 17609 89
imp 17610 277
imp 758 17611
all 17612
all 17613
imp 17614 89
imp 754 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
all 17623
all 17624
spec 790 5 2332
spec 17625 1 17626
spec 788 380 17627
spec 17602 17603 17628
* 1022 590
s 17630
+ 17631 1
= 17632 17030
imp 17633 89
all 17634
imp 17635 89
+ 17035 17630
= 17 17637
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 17636 17642
imp 17643 89
imp 17644 89
imp 17028 17645
imp 17646 89
imp 17647 89
imp 258 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
* 1222 597
s 17657
+ 17658 1
= 17659 10705
imp 17660 89
all 17661
imp 17662 89
+ 10710 17657
= 17 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17663 17669
imp 17670 89
imp 17671 89
imp 10703 17672
imp 17673 89
imp 17674 89
imp 258 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
= 112 251
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 249 17688
imp 17689 89
= 446 289
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
imp 287 17695
imp 17696 89
imp 15295 17697
imp 15461 17698
all 17699
all 17700
= 112 17637
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 17636 17706
imp 17707 89
imp 17708 89
imp 17701 17709
imp 17710 89
imp 17711 89
imp 17690 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
spec 17681 5 2332
spec 17715 1 2332
= 243 15770
imp 17720 89
all 17721
imp 17722 89
+ 15775 51
= 127 17724
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 17723 17729
imp 17730 89
= 313 1022
imp 17732 89
all 17733
imp 17734 89
s 5662
= 7 17736
imp 17737 89
all 17738
imp 17739 89
* 1 17736
+ 17741 5
= 446 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17740 17747
imp 17748 89
imp 17749 15767
imp 17735 17750
spec 17580 0 2332
spec 17751 51 17752
spec 317 446 2332
mp 4608 17753 17754
mp 17731 17755 2332
mp 258 2332 17756
= 5 597
imp 17758 89
* 281 446
s 17760
= 280 17761
imp 17762 89
all 17763
imp 17764 89
* 1 17761
+ 17766 278
= 590 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 17765 17772
imp 17773 89
= 10686 1222
imp 17775 89
all 17776
imp 17777 89
= 9821 1187
imp 17779 89
all 17780
imp 17781 89
* 9820 590
s 17783
= 7 17784
imp 17785 89
all 17786
imp 17787 89
* 1 17784
+ 17789 5
= 597 17790
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
imp 17788 17795
imp 17796 89
* 9820 127
s 17798
= 7 17799
imp 17800 89
all 17801
imp 17802 89
* 1 17799
+ 17804 5
= 446 17805
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 17803 17810
imp 17811 89
imp 17797 17812
imp 17782 17813
imp 774 17577
imp 10700 17815
all 17816
spec 17817 6 2332
spec 17814 58 17818
= 9821 6
imp 17820 89
all 17821
imp 17822 89
imp 15177 17823
spec 175 6 2332
spec 17824 597 17825
mp 1116 17826 2332
mp 17778 17819 17827
= 740 798
imp 17829 89
all 17830
imp 17831 89
* 380 590
s 17833
= 7 17834
imp 17835 89
all 17836
imp 17837 89
* 1 17834
+ 17839 5
= 597 17840
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 17838 17845
imp 17846 89
= 17268 17784
imp 17848 89
all 17849
imp 17850 89
+ 17789 2183
= 597 17852
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 17851 17857
imp 17858 89
imp 17847 17859
imp 17832 17860
* 281 597
s 17862
= 280 17863
imp 17864 89
all 17865
imp 17866 89
* 1 17863
+ 17868 278
= 765 17869
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
imp 17867 17874
imp 17875 89
imp 774 17876
imp 1218 17877
all 17878
spec 17879 5 2332
spec 17861 1 17880
mp 1116 17881 2332
all 17817
imp 2022 808
all 17884
all 17885
= 740 1187
imp 17887 89
all 17888
imp 17889 89
imp 699 17847
imp 17890 17891
imp 17886 17892
* 168 798
s 17894
= 7 17895
imp 17896 89
all 17897
imp 17898 89
* 1 17895
+ 17900 5
= 1036 17901
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 17899 17906
imp 17907 89
imp 17908 774
imp 1843 17909
all 17910
all 17911
imp 17577 774
imp 10700 17913
imp 17912 17914
all 17915
* 168 1036
s 17917
= 7 17918
imp 17919 89
all 17920
imp 17921 89
* 1 17918
+ 17923 5
= 1179 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
imp 17922 17929
imp 17930 89
imp 17931 807
imp 589 17932
all 17933
all 17934
imp 606 807
imp 815 17936
imp 17935 17937
all 17938
all 17939
* 168 1179
s 17941
= 7 17942
imp 17943 89
all 17944
imp 17945 89
* 1 17942
+ 17947 5
= 1084 17948
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
imp 17946 17953
imp 17954 89
= 1036 599
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
imp 596 17960
imp 17961 89
imp 17955 17962
imp 589 17963
all 17964
all 17965
= 765 718
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 716 17971
imp 17972 89
imp 17973 17908
imp 815 17974
imp 17966 17975
all 17976
all 17977
all 17978
* 168 1084
s 17980
= 7 17981
imp 17982 89
all 17983
imp 17984 89
* 1 17981
+ 17986 5
= 1047 17987
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
imp 17985 17992
imp 17993 89
imp 17994 606
imp 589 17995
all 17996
all 17997
imp 822 17931
imp 815 17999
imp 17998 18000
all 18001
all 18002
all 18003
all 18004
= 1076 800
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 797 18010
imp 18011 89
imp 18012 606
imp 589 18013
all 18014
all 18015
= 1084 599
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 596 18021
imp 18022 89
imp 822 18023
imp 815 18024
imp 18016 18025
all 18026
all 18027
all 18028
all 18029
all 18030
spec 831 446 2332
spec 18031 127 18032
spec 18005 112 18033
spec 17979 17 18034
spec 17940 1022 18035
spec 17916 5 18036
spec 17893 1 18037
mp 17883 18038 2332
mp 4313 18039 2332
mp 277 18040 2332
mp 17577 17882 18041
mp 17774 17828 18042
intro 18043
= 25 765
imp 18045 89
all 18046
imp 18047 89
imp 3359 89
imp 18049 15177
imp 121 18050
spec 210 5 2332
spec 18051 597 18052
= 740 6
imp 18054 89
all 18055
imp 18056 89
imp 18057 121
spec 349 5 2332
spec 18058 597 18059
mp 4313 18060 2332
mp 18048 18053 18061
mp 17759 18062 2332
mp 1116 18044 18063
mp 296 2332 18064
intro 18065
* 6 17
s 18067
+ 18068 1
s 6
* 18070 127
s 18071
= 18069 18072
imp 18073 89
all 18074
imp 18075 89
* 1 18072
+ 18077 18067
= 446 18078
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
imp 18076 18083
imp 18084 89
subst 3945 5 597 2332 4270
+ 1189 1
* 2026 127
s 18088
= 18087 18089
imp 18090 89
all 18091
imp 18092 89
* 1 18089
+ 18094 1188
= 446 18095
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
imp 18093 18100
imp 18101 89
= 7 12082
imp 18103 89
all 18104
imp 18105 89
* 1 12082
+ 18107 5
= 127 18108
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
imp 18106 18113
imp 18114 89
= 1023 12082
imp 18116 89
all 18117
imp 18118 89
+ 18107 597
= 127 18120
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
imp 18119 18125
imp 18126 89
= 7010 12108
imp 18128 89
all 18129
imp 18130 89
* 1 12108
+ 18132 765
= 446 18133
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 18131 18138
imp 18139 89
= 7 12108
imp 18141 89
all 18142
imp 18143 89
+ 18132 5
= 446 18145
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
imp 18144 18150
imp 18151 89
imp 18152 16584
imp 18140 18153
= 169 6948
imp 18155 89
all 18156
imp 18157 89
* 1 6948
+ 18159 17
= 590 18160
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
imp 18158 18165
imp 18166 89
= 7 6948
imp 18168 89
all 18169
imp 18170 89
+ 18159 5
= 590 18172
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 18171 18177
imp 18178 89
imp 18179 104
imp 18167 18180
all 18181
= 169 17834
imp 18183 89
all 18184
imp 18185 89
+ 17839 17
= 597 18187
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18186 18192
imp 18193 89
imp 17847 104
imp 18194 18195
all 18196
all 18197
= 765 540
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
imp 538 18203
imp 18204 89
= 765 692
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 691 18210
imp 18211 89
imp 18212 104
imp 18205 18213
all 18214
all 18215
all 18216
spec 705 112 2332
spec 18217 17 18218
spec 18198 597 18219
spec 18182 590 18220
spec 18154 1 18221
* 1222 446
s 18223
= 1023 18224
imp 18225 89
all 18226
imp 18227 89
* 1 18224
+ 18229 597
= 590 18230
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 18228 18235
imp 18236 89
= 7010 1222
imp 18238 89
all 18239
imp 18240 89
= 7126 1187
imp 18242 89
all 18243
imp 18244 89
* 1187 590
s 18246
= 7 18247
imp 18248 89
all 18249
imp 18250 89
* 1 18247
+ 18252 5
= 597 18253
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 18251 18258
imp 18259 89
imp 18260 18152
imp 18245 18261
spec 17817 597 2332
spec 18262 590 18263
spec 92 1022 2332
mp 18241 18264 18265
mp 18237 18266 2332
mp 18127 18222 18267
= 169 503
imp 18269 89
all 18270
imp 18271 89
* 1 503
+ 18273 17
= 446 18274
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 18272 18279
imp 18280 89
subst 18281 5 597 2332 2332
mp 18115 18268 18282
subst 18102 590 1 18283 2332
subst 18085 597 5 18086 18284
mp 296 2332 18285
intro 18286
mp 17759 18066 18287
intro 18288
dne 18289
intro 18290
intro 18291
gen 18292
gen 18293
mp 16973 2332 18294
mp 17552 18295 2332
intro 18296
mp 17555 17757 18297
intro 18298
mp 17558 17719 18299
intro 18300
mp 17717 17718 18301
intro 18302
intro 18303
mp 17581 2332 2332
intro 18305
intro 18306
mp 17583 2332 18307
intro 18308
dne 18309
mp 17581 18304 18310
intro 18311
mp 17552 2332 2332
intro 18313
intro 18314
mp 17583 2332 18315
intro 18316
dne 18317
mp 17552 18312 18318
intro 18319
mp 17584 18320 2332
mp 17683 2332 18321
intro 18322
gen 18323
mp 17586 2332 18324
intro 18325
dne 18326
mp 17656 2332 18327
intro 18328
gen 18329
mp 17589 17629 18330
intro 18331
dne 18332
intro 18333
mp 754 2332 2332
intro 18335
intro 18336
mp 837 2332 18337
intro 18338
dne 18339
mp 754 18334 18340
intro 18341
mp 835 2332 2332
intro 18343
intro 18344
mp 837 2332 18345
intro 18346
dne 18347
mp 835 18342 18348
intro 18349
mp 838 2332 2332
intro 18351
intro 18352
mp 840 2332 18353
intro 18354
dne 18355
mp 838 18350 18356
intro 18357
mp 840 2332 15717
intro 18359
dne 18360
mp 258 18358 18361
intro 18362
mp 841 18363 2332
mp 17564 2332 18364
intro 18365
gen 18366
mp 843 2332 18367
intro 18368
dne 18369
mp 17537 2332 18370
intro 18371
gen 18372
mp 846 2332 18373
intro 18374
dne 18375
intro 18376
gen 18377
gen 18378
mp 889 17510 18379
intro 18380
* 380 597
s 18382
= 7 18383
imp 18384 89
all 18385
imp 18386 89
* 1 18383
+ 18388 5
= 765 18389
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
imp 18387 18394
imp 18395 89
imp 18396 89
all 18397
imp 807 89
all 18399
imp 18400 89
= 1036 270
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 268 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
all 18411
spec 417 590 2332
spec 18412 446 18413
spec 18401 5 18414
= 169 18383
imp 18416 89
all 18417
imp 18418 89
+ 18388 17
= 765 18420
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
imp 18419 18425
imp 18426 89
* 636 765
s 18428
= 7 18429
imp 18430 89
all 18431
imp 18432 89
* 1 18429
+ 18434 5
= 798 18435
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 18433 18440
imp 18441 89
* 636 590
s 18443
= 169 18444
imp 18445 89
all 18446
imp 18447 89
* 1 18444
+ 18449 17
= 597 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18448 18455
imp 18456 89
= 7 18444
imp 18458 89
all 18459
imp 18460 89
+ 18449 5
= 597 18462
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
imp 18461 18467
imp 18468 89
imp 18469 104
imp 18457 18470
* 638 597
s 18472
= 169 18473
imp 18474 89
all 18475
imp 18476 89
* 1 18473
+ 18478 17
= 765 18479
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
imp 18477 18484
imp 18485 89
= 7 18473
imp 18487 89
all 18488
imp 18489 89
+ 18478 5
= 765 18491
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 18490 18496
imp 18497 89
imp 18498 104
imp 18486 18499
all 18500
* 380 765
s 18502
= 169 18503
imp 18504 89
all 18505
imp 18506 89
* 1 18503
+ 18508 17
= 798 18509
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
imp 18507 18514
imp 18515 89
= 7 18503
imp 18517 89
all 18518
imp 18519 89
+ 18508 5
= 798 18521
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
imp 18520 18526
imp 18527 89
imp 18528 104
imp 18516 18529
all 18530
all 18531
= 1036 540
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
imp 538 18537
imp 18538 89
= 1036 692
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
imp 691 18544
imp 18545 89
imp 18546 104
imp 18539 18547
all 18548
all 18549
all 18550
spec 705 446 2332
spec 18551 127 18552
spec 18532 17 18553
spec 18501 1 18554
spec 18471 5 18555
imp 18442 18469
imp 1837 18557
imp 758 17909
all 18559
spec 18560 17 2332
spec 18558 1 18561
mp 2016 18562 2332
mp 18396 18563 2332
mp 15440 18556 18564
mp 15611 18565 2332
subst 18442 1 5 18566 2332
mp 18427 2332 18567
intro 18568
gen 18569
mp 18398 18415 18570
intro 18571
dne 18572
intro 18573
intro 18574
intro 18575
gen 18576
gen 18577
gen 18578
gen 18579
gen 18580
gen 18581
gen 18582
mp 832 18381 18583
intro 18584
imp 445 365
imp 326 18586
all 18587
+ 446 17
+ 18589 1
= 18590 5
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
imp 18588 18595
imp 18596 89
imp 18597 89
imp 326 18598
imp 18599 89
imp 18600 89
all 18601
+ 1312 1
= 18603 5
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 368 18608
imp 18609 89
imp 18610 89
imp 326 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
spec 378 113 2332
spec 18616 5 18617
imp 807 277
imp 948 18619
all 18620
all 18621
imp 18622 89
imp 1004 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 774 725
imp 758 18632
all 18633
all 18634
imp 18635 89
all 18636
imp 3339 365
imp 326 18638
all 18639
imp 807 725
imp 948 18641
all 18642
all 18643
imp 18644 89
all 18645
imp 18646 89
imp 2771 18647
imp 18640 18648
imp 326 18649
imp 17908 725
imp 589 18651
all 18652
all 18653
imp 18654 89
all 18655
imp 18656 89
imp 16135 18657
imp 368 18658
imp 326 18659
all 18660
= 1179 599
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 596 18666
imp 18667 89
imp 18668 725
imp 589 18669
all 18670
all 18671
imp 18672 89
all 18673
imp 18674 89
imp 15489 18675
imp 368 18676
imp 326 18677
all 18678
all 18679
spec 738 127 2332
spec 18680 112 18681
spec 18661 17 18682
spec 18650 1 18683
mp 326 18684 2332
mp 18588 18685 2332
= 2391 18589
imp 18687 89
all 18688
imp 18689 89
= 1030 1312
imp 18691 89
all 18692
imp 18693 89
imp 18607 2771
imp 18694 18695
= 2620 17
imp 18697 89
all 18698
imp 18699 89
imp 108 16135
imp 18700 18701
all 18702
spec 125 127 2332
spec 18703 6893 18704
spec 18696 1 18705
= 6893 6893
spec 18688 5 2332
refl 6893
law 18709
mp 18707 18708 18710
intro 18711
mp 18690 18706 18712
mp 18594 18713 2332
mp 2609 18686 18714
imp 17908 277
imp 1116 18716
all 18717
all 18718
imp 18719 89
imp 11733 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 18725 89
all 18726
imp 18727 89
= 637 17468
imp 18729 89
all 18730
imp 18731 89
* 1 17468
+ 18733 127
= 5 18734
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 18732 18739
imp 18740 89
= 127 17570
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 17568 18746
imp 18747 89
= 112 17570
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 17568 18753
imp 18754 89
imp 18748 18755
imp 948 18756
all 18757
all 18758
imp 18759 89
imp 18741 18760
imp 18761 89
imp 18762 89
all 18763
imp 3339 494
imp 326 18765
all 18766
imp 2342 575
imp 326 18768
all 18769
s 6365
= 169 18771
imp 18772 89
all 18773
imp 18774 89
* 1 18771
+ 18776 17
= 5 18777
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 18775 18782
imp 18783 89
= 446 599
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
imp 596 18789
imp 18790 89
imp 18791 613
imp 1116 18792
all 18793
all 18794
imp 18795 89
imp 18784 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 361 18801
imp 18770 18802
imp 571 18803
imp 361 450
imp 326 18805
all 18806
= 5 15604
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
imp 15603 18812
imp 18813 89
= 590 767
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
imp 764 18819
imp 18820 89
= 112 767
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
imp 764 18826
imp 18827 89
imp 18821 18828
imp 589 18829
all 18830
all 18831
imp 18832 89
imp 18814 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 445 18838
imp 18807 18839
imp 441 18840
all 18841
spec 629 1 2332
spec 628 5 18843
spec 18842 112 18844
spec 18804 17 18845
mp 322 18846 2332
mp 18767 18847 2332
= 18603 17
imp 18849 89
all 18850
imp 18851 89
= 113 1312
imp 18853 89
all 18854
imp 18855 89
= 128 7857
imp 18857 89
all 18858
imp 18859 89
+ 7857 1
= 18861 5
imp 18862 89
all 18863
imp 18864 89
imp 18865 710
imp 18860 18866
imp 108 2609
imp 3207 18868
all 18869
spec 125 17 2332
spec 18870 18589 18871
spec 18867 5 18872
+ 17 446
= 18874 18589
spec 18854 446 2332
spec 9438 446 9439
mp 18875 18876 18877
intro 18878
mp 18856 18873 18879
mp 18852 18880 2332
mp 117 18848 18881
= 2333 1462
imp 18883 89
all 18884
imp 18885 89
+ 1467 590
= 17 18887
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
imp 18886 18892
imp 18893 89
imp 17931 277
imp 1457 18895
all 18896
all 18897
imp 18898 89
imp 18894 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
spec 18905 1 2332
imp 807 18755
imp 948 18909
all 18910
all 18911
imp 18912 89
imp 18741 18913
imp 18914 89
spec 18723 17 2332
mp 18741 2332 2332
= 446 17840
imp 18918 89
all 18919
imp 18920 89
imp 18921 89
imp 17838 18922
imp 18923 89
= 127 17840
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
imp 17838 18929
imp 18930 89
imp 18924 18931
imp 10597 18932
= 446 767
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 764 18938
imp 18939 89
imp 18821 18940
imp 1457 18941
all 18942
spec 18943 5 2332
spec 18933 1 18944
mp 948 18945 2332
* 380 798
s 18947
= 7 18948
imp 18949 89
all 18950
imp 18951 89
* 1 18948
+ 18953 5
= 1036 18954
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18952 18959
imp 18960 89
imp 18961 18924
imp 10597 18962
imp 17931 18821
imp 1457 18964
all 18965
spec 18966 5 2332
spec 18963 1 18967
mp 948 18968 2332
mp 807 18969 2332
mp 18748 18946 18970
intro 18971
intro 18972
gen 18973
gen 18974
mp 18912 18917 18975
intro 18976
mp 18915 18916 18977
intro 18978
mp 18725 18908 18979
intro 18980
intro 18981
mp 18759 2332 2332
intro 18983
intro 18984
mp 18761 2332 18985
intro 18986
dne 18987
mp 18759 18982 18988
intro 18989
intro 18917
intro 18991
mp 18761 2332 18992
intro 18993
dne 18994
mp 18741 18990 18995
intro 18996
mp 18762 18997 2332
mp 18907 2332 18998
intro 18999
gen 19000
mp 18764 18882 19001
intro 19002
dne 19003
mp 18728 2332 19004
intro 19005
gen 19006
mp 18637 18715 19007
intro 19008
dne 19009
intro 19010
mp 18594 2332 2332
intro 19012
intro 19013
mp 18596 2332 19014
intro 19015
dne 19016
mp 18594 19011 19017
intro 19018
mp 18588 2332 2332
intro 19020
intro 19021
mp 18596 2332 19022
intro 19023
dne 19024
mp 18588 19019 19025
intro 19026
mp 18597 2332 2332
intro 19028
intro 19029
mp 18599 2332 19030
intro 19031
dne 19032
mp 18597 19027 19033
intro 19034
mp 326 2332 2332
intro 19036
intro 19037
mp 18599 2332 19038
intro 19039
dne 19040
mp 326 19035 19041
intro 19042
mp 18600 19043 2332
mp 18631 2332 19044
intro 19045
gen 19046
mp 18602 18618 19047
intro 19048
dne 19049
gen 19050
gen 19051
gen 19052
gen 19053
mp 791 18585 19054
intro 19055
= 169 127
imp 19057 89
all 19058
imp 19059 89
imp 774 18755
imp 19060 19061
all 19062
all 19063
imp 19064 89
all 19065
imp 19066 89
imp 361 19067
all 19068
spec 19068 5 2332
spec 92 5 2332
mp 11685 19070 19071
intro 19072
= 169 636
imp 19074 89
all 19075
imp 19076 89
imp 19077 19061
all 19078
all 19079
imp 19080 89
all 19081
imp 19082 89
imp 501 19083
imp 19068 19084
all 19085
imp 262 726
all 19087
all 19088
imp 19089 89
all 19090
imp 19091 89
imp 15877 19092
ind 19068
= 0 270
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
imp 268 19099
imp 19100 89
imp 17577 19101
imp 262 19102
all 19103
all 19104
spec 19090 0 2332
imp 97 15177
imp 15910 19107
spec 15182 0 15183
spec 19108 5 19109
mp 262 19110 2332
spec 97 5 2332
mp 15877 19111 19112
mp 11680 15173 19113
intro 19114
dne 19115
intro 19116
intro 19117
gen 19118
gen 19119
mp 19105 19106 19120
intro 19121
intro 19122
mp 19093 19094 19123
mp 361 2332 2332
= 169 638
imp 19126 89
all 19127
imp 19128 89
imp 807 613
imp 19129 19130
all 19131
all 19132
imp 19133 89
all 19134
imp 19135 89
imp 17847 89
all 19137
imp 774 89
all 19139
imp 19140 89
= 798 270
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
imp 268 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
all 19151
spec 417 446 2332
spec 19152 127 19153
spec 19141 5 19154
imp 17908 18828
imp 852 19156
all 19157
all 19158
imp 19159 89
all 19160
imp 19161 89
* 636 446
s 19163
= 169 19164
imp 19165 89
all 19166
imp 19167 89
* 1 19164
+ 19169 17
= 5 19170
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
imp 19168 19175
imp 19176 89
imp 18940 18828
imp 758 19178
all 19179
all 19180
imp 19181 89
imp 19177 19182
imp 19183 89
imp 19184 89
all 19185
= 313 446
imp 19187 89
all 19188
imp 19189 89
= 59 590
imp 19191 89
all 19192
imp 19193 89
imp 3339 19194
imp 326 19195
all 19196
* 638 590
s 19198
= 169 19199
imp 19200 89
all 19201
imp 19202 89
* 1 19199
+ 19204 17
= 5 19205
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
imp 19203 19210
imp 19211 89
= 590 800
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 797 19217
imp 19218 89
= 112 800
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
imp 797 19224
imp 19225 89
imp 19219 19226
imp 948 19227
all 19228
all 19229
imp 19230 89
imp 19212 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 3339 19236
imp 19197 19237
imp 19190 19238
= 313 590
imp 19240 89
all 19241
imp 19242 89
= 59 597
imp 19244 89
all 19245
imp 19246 89
imp 361 19247
imp 326 19248
all 19249
= 5 18420
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
imp 18419 19255
imp 19256 89
= 597 17901
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 17899 19262
imp 19263 89
= 112 17901
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
imp 17899 19269
imp 19270 89
imp 19264 19271
imp 589 19272
all 19273
all 19274
imp 19275 89
imp 19257 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 2342 19281
imp 19250 19282
imp 19243 19283
all 19284
= 765 599
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
imp 596 19290
imp 19291 89
imp 19292 613
imp 589 19293
all 19294
all 19295
imp 19296 89
imp 585 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 361 19302
imp 578 19303
imp 571 19304
all 19305
all 19306
spec 629 5 2332
spec 19307 112 19308
spec 19285 17 19309
spec 19239 1 19310
mp 441 19311 2332
= 8 597
imp 19313 89
all 19314
imp 19315 89
imp 19316 19194
imp 326 19317
spec 19318 1 2332
mp 326 19319 2332
imp 2609 108
imp 3202 19321
spec 125 1 2332
spec 124 112 19323
spec 19322 446 19324
mp 445 19325 2332
mp 10333 19326 2332
mp 2342 19320 19327
intro 19328
intro 19329
gen 19330
mp 453 19312 19331
= 2620 127
imp 19333 89
all 19334
imp 19335 89
imp 15489 108
imp 18048 19337
spec 124 590 19323
spec 19338 112 19339
* 636 597
s 19341
= 7 19342
imp 19343 89
all 19344
imp 19345 89
* 1 19342
+ 19347 5
= 765 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 19346 19353
imp 19354 89
= 8 765
imp 19356 89
all 19357
imp 19358 89
imp 19355 19359
= 8 798
imp 19361 89
all 19362
imp 19363 89
imp 807 19364
all 19365
= 8 1036
imp 19367 89
all 19368
imp 19369 89
imp 18408 19370
all 19371
all 19372
spec 634 590 2332
spec 19373 446 19374
spec 19366 17 19375
spec 19360 1 19376
mp 17847 19377 2332
mp 19316 19340 19378
mp 19336 19379 2332
mp 445 19332 19380
imp 17931 19226
imp 3814 19382
all 19383
all 19384
imp 19385 89
all 19386
imp 19387 89
spec 19386 1 2332
= 5 446
imp 19390 89
= 740 597
imp 19392 89
all 19393
imp 19394 89
= 590 18521
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 18520 19400
imp 19401 89
= 127 18521
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
imp 18520 19407
imp 19408 89
imp 19402 19409
imp 19395 19410
= 446 17901
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 17899 19416
imp 19417 89
imp 19264 19418
imp 1116 19419
all 19420
spec 19421 5 2332
spec 19411 1 19422
mp 758 19423 2332
* 380 1036
s 19425
= 7 19426
imp 19427 89
all 19428
imp 19429 89
* 1 19426
+ 19431 5
= 1179 19432
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
imp 19430 19437
imp 19438 89
imp 19439 19402
imp 19395 19440
imp 17955 19264
imp 1116 19442
all 19443
spec 19444 5 2332
spec 19441 1 19445
mp 758 19446 2332
mp 17908 19447 2332
mp 18940 19424 19448
intro 19449
spec 18051 446 18052
spec 18058 446 18059
mp 852 19452 2332
mp 9296 19451 19453
mp 19391 19454 2332
mp 758 19450 19455
mp 18828 2332 19456
intro 19457
* 6 765
s 19459
= 169 19460
imp 19461 89
all 19462
imp 19463 89
* 1 19460
+ 19465 17
= 127 19466
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
imp 19464 19471
imp 19472 89
subst 3945 5 446 2332 4270
* 848 798
s 19475
= 7 19476
imp 19477 89
all 19478
imp 19479 89
* 1 19476
+ 19481 5
= 1036 19482
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19480 19487
imp 19488 89
* 1022 765
s 19490
= 7 19491
imp 19492 89
all 19493
imp 19494 89
* 1 19491
+ 19496 5
= 127 19497
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 19495 19502
imp 19503 89
= 637 19476
imp 19505 89
all 19506
imp 19507 89
+ 19481 127
= 1036 19509
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
imp 19508 19514
imp 19515 89
* 1022 1036
s 19517
= 1046 19518
imp 19519 89
all 19520
imp 19521 89
* 1 19518
+ 19523 446
= 1179 19524
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
imp 19522 19529
imp 19530 89
= 7 19518
imp 19532 89
all 19533
imp 19534 89
+ 19523 5
= 1179 19536
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
imp 19535 19541
imp 19542 89
imp 19543 15567
imp 19531 19544
* 1222 1179
s 19546
= 169 19547
imp 19548 89
all 19549
imp 19550 89
* 1 19547
+ 19552 17
= 1084 19553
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
= 1084 19565
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 19564 19570
imp 19571 89
imp 19572 104
imp 19560 19573
all 19574
* 380 1084
s 19576
= 169 19577
imp 19578 89
all 19579
imp 19580 89
* 1 19577
+ 19582 17
= 1047 19583
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
imp 19581 19588
imp 19589 89
= 7 19577
imp 19591 89
all 19592
imp 19593 89
+ 19582 5
= 1047 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19594 19600
imp 19601 89
imp 19602 104
imp 19590 19603
all 19604
all 19605
= 1076 540
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
imp 538 19611
imp 19612 89
= 1076 692
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
imp 691 19618
imp 19619 89
imp 19620 104
imp 19613 19621
all 19622
all 19623
all 19624
spec 705 798 2332
spec 19625 765 19626
spec 19606 446 19627
spec 19575 112 19628
spec 19545 1 19629
mp 19516 19630 2332
mp 19489 19631 2332
subst 19504 112 1 19632 2332
intro 19633
* 6 1036
s 19635
= 169 19636
imp 19637 89
all 19638
imp 19639 89
* 1 19636
+ 19641 17
= 1179 19642
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
imp 19640 19647
imp 19648 89
subst 2962 446 5 19474 2964
subst 19649 5 446 19650 2332
mp 19489 19634 19651
subst 19473 446 5 19474 19652
mp 18828 2332 19653
intro 19654
mp 19391 19458 19655
intro 19656
dne 19657
intro 19658
intro 19659
gen 19660
gen 19661
mp 19159 19389 19662
intro 19663
intro 19664
mp 19181 2332 2332
intro 19666
intro 19667
mp 19183 2332 19668
intro 19669
dne 19670
mp 19181 19665 19671
intro 19672
mp 19177 2332 2332
intro 19674
intro 19675
mp 19183 2332 19676
intro 19677
dne 19678
mp 19177 19673 19679
intro 19680
mp 19184 19681 2332
mp 19388 2332 19682
intro 19683
gen 19684
mp 19186 19381 19685
intro 19686
dne 19687
mp 19162 2332 19688
intro 19689
gen 19690
mp 19138 19155 19691
intro 19692
dne 19693
mp 19136 2332 19694
intro 19695
gen 19696
mp 19066 19125 19697
intro 19698
dne 19699
intro 19700
= 25 168
imp 19702 89
all 19703
imp 19704 89
imp 186 108
imp 19705 19706
spec 124 193 19323
spec 19707 17 19708
spec 102 1 2332
mp 102 19709 19710
mp 501 19711 2332
mp 361 19701 19712
intro 19713
intro 19714
gen 19715
mp 19086 19124 19716
mp 19069 19073 19717
intro 19718
intro 19719
intro 19720
gen 19721
gen 19722
gen 19723
gen 19724
mp 739 19056 19725
intro 19726
+ 548 5
= 19728 446
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
imp 691 19733
imp 19734 89
+ 548 17
= 19736 446
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 538 19741
imp 19742 89
= 740 19164
imp 19744 89
all 19745
imp 19746 89
* 19164 1
+ 19748 112
= 19749 590
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
imp 19747 19754
imp 19755 89
= 7 19164
imp 19757 89
all 19758
imp 19759 89
+ 19748 5
= 19761 590
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
imp 19760 19766
imp 19767 89
imp 19768 3359
imp 19756 19769
* 19199 1
+ 19771 17
= 19772 597
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19203 19777
imp 19778 89
= 7 19199
imp 19780 89
all 19781
imp 19782 89
+ 19771 5
= 19784 597
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
imp 19783 19789
imp 19790 89
imp 19791 104
imp 19779 19792
all 19793
= 662 765
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 661 19799
imp 19800 89
= 386 765
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 384 19806
imp 19807 89
imp 19808 104
imp 19801 19809
all 19810
all 19811
spec 681 127 2332
spec 19812 263 19813
spec 19794 5 19814
spec 19770 1 19815
+ 19169 5
= 590 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19760 19822
imp 19823 89
imp 19824 19768
* 592 1
+ 19826 5
= 19827 597
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
imp 596 19832
imp 19833 89
imp 606 19834
all 19835
= 765 270
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 268 19841
imp 19842 89
= 400 765
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
imp 268 19848
imp 19849 89
imp 19843 19850
all 19851
all 19852
spec 686 127 2332
spec 19853 112 19854
spec 19836 17 19855
spec 19825 5 19856
mp 547 19857 2332
mp 19743 19816 19858
spec 19825 1 19856
mp 699 19860 2332
mp 19735 19859 19861
intro 19862
intro 19863
gen 19864
gen 19865
gen 19866
gen 19867
gen 19868
mp 706 19727 19869
intro 19870
mp 268 2332 2332
intro 19872
intro 19873
mp 276 2332 19874
intro 19875
dne 19876
mp 268 2332 19877
mp 274 2332 2332
intro 19879
intro 19880
mp 276 2332 19881
intro 19882
dne 19883
spec 19738 1 2332
* 506 5
+ 19886 17
= 19887 1
subst 16685 127 270 2332 16797
= 19887 42
= 548 539
spec 66 264 2332
spec 19891 1 19892
refl 400
law 19894
subst 19890 399 269 19893 19895
subst 19888 270 127 19889 19896
mp 401 19885 19897
intro 19898
mp 19740 2332 19899
intro 19900
gen 19901
mp 273 19884 19902
intro 19903
dne 19904
mp 404 19878 19905
intro 19906
intro 19907
gen 19908
gen 19909
gen 19910
gen 19911
mp 687 19871 19912
intro 19913
imp 648 89
all 19915
+ 643 17
= 644 19917
= 2794 3325
imp 19919 16313
spec 16781 17 16782
spec 19920 643 19921
+ 12704 127
= 19923 1
+ 12078 112
+ 12704 112
= 19925 19926
imp 361 3359
imp 121 19928
spec 214 5 2332
spec 19929 1 19930
= 740 638
imp 19932 89
all 19933
imp 19934 89
+ 952 112
= 19936 590
+ 12078 127
= 19938 590
imp 19939 204
imp 19937 19940
imp 10395 19941
+ 1120 127
= 19943 597
+ 13185 446
= 19945 597
imp 19946 204
imp 19944 19947
imp 10505 19948
all 19949
= 2333 1222
imp 19951 89
all 19952
imp 19953 89
+ 1461 446
= 19955 765
+ 12927 17
= 19957 765
imp 19958 204
imp 19956 19959
imp 19954 19960
all 19961
all 19962
+ 1223 112
= 19964 798
* 1222 1
+ 19966 17
= 19967 798
imp 19968 204
imp 19965 19969
imp 11233 19970
all 19971
all 19972
all 19973
= 644 1036
= 647 1036
imp 19976 204
imp 19975 19977
imp 642 19978
all 19979
all 19980
all 19981
all 19982
spec 656 446 2332
spec 19983 127 19984
spec 19974 17 19985
spec 19963 112 19986
spec 19950 1 19987
spec 19942 5 19988
mp 19935 19989 2332
mp 648 19990 2332
mp 645 19991 2332
mp 108 19931 19992
= 19923 590
= 19925 590
imp 19995 361
imp 19994 19996
imp 10931 19997
+ 1120 446
= 19999 597
+ 13185 127
= 20001 597
imp 20002 204
imp 20000 20003
imp 11029 20004
all 20005
+ 1461 590
= 20007 765
imp 20008 19959
imp 11131 20009
all 20010
all 20011
spec 19974 112 19985
spec 20012 17 20013
spec 20006 5 20014
spec 19998 1 20015
mp 642 20016 2332
mp 645 20017 2332
mp 648 20018 2332
mp 204 19993 20019
subst 3945 5 1 20020 4270
subst 3360 1 5 20021 3369
refl 19917
law 20023
subst 19927 5 1 20022 20024
= 1 19936
refl 647
law 20027
subst 20026 647 446 2332 20028
subst 2795 647 19917 20025 20029
subst 19924 446 19917 20030 2332
mp 19918 19922 20031
mp 10799 2332 20032
intro 20033
gen 20034
mp 19916 2332 20035
intro 20036
dne 20037
mp 37 2332 20038
intro 20039
gen 20040
mp 665 2332 20041
intro 20042
dne 20043
intro 20044
mp 673 2332 2332
intro 20046
intro 20047
mp 675 2332 20048
intro 20049
dne 20050
mp 673 20045 20051
intro 20052
mp 384 2332 2332
intro 20054
intro 20055
mp 675 2332 20056
intro 20057
dne 20058
mp 384 20053 20059
intro 20060
mp 676 20061 2332
intro 20062
mp 666 2332 2332
intro 20064
intro 20065
mp 668 2332 20066
intro 20067
dne 20068
mp 666 20063 20069
intro 20070
mp 661 2332 2332
intro 20072
intro 20073
mp 668 2332 20074
intro 20075
dne 20076
mp 661 20071 20077
intro 20078
mp 669 20079 2332
intro 20080
intro 20081
gen 20082
gen 20083
gen 20084
gen 20085
mp 682 19914 20086
intro 20087
s 19923
+ 20089 1
= 20090 19923
imp 20091 89
all 20092
imp 20093 89
spec 181 644 2332
+ 19936 1
= 20096 19923
imp 20097 89
all 20098
imp 20099 89
= 20090 19936
imp 20101 89
all 20102
imp 20103 89
+ 12707 446
s 20105
+ 20106 1
+ 9782 127
= 20107 20108
imp 20109 89
all 20110
imp 20111 89
+ 20108 1
= 20113 5
imp 20114 89
all 20115
imp 20116 89
= 20107 5
imp 20118 89
all 20119
imp 20120 89
imp 20117 20121
imp 20112 20122
* 1022 127
+ 20124 590
s 20125
+ 20126 1
= 20127 17
imp 20128 89
all 20129
imp 20130 89
= 20127 5
imp 20132 89
all 20133
imp 20134 89
imp 108 20135
imp 20131 20136
all 20137
s 644
spec 125 20139 2332
spec 20138 647 20140
spec 20123 644 20141
+ 12704 638
+ 20143 1
= 20144 19936
imp 20145 89
all 20146
imp 20147 89
= 20090 20143
imp 20149 89
all 20150
imp 20151 89
+ 12707 848
= 20107 20153
imp 20154 89
all 20155
imp 20156 89
+ 20153 1
= 20158 5
imp 20159 89
all 20160
imp 20161 89
imp 20162 20121
imp 20157 20163
+ 643 636
spec 20138 20165 20140
spec 20164 647 20166
+ 12704 636
+ 20168 1
= 20169 20143
imp 20170 89
all 20171
imp 20172 89
= 20090 20168
imp 20174 89
all 20175
imp 20176 89
+ 12707 638
= 20107 20178
imp 20179 89
all 20180
imp 20181 89
+ 20178 1
= 20183 5
imp 20184 89
all 20185
imp 20186 89
imp 20187 20121
imp 20182 20188
+ 643 380
spec 20138 20190 20140
spec 20189 20165 20191
= 20139 20190
= 20089 1
imp 20194 20121
spec 110 20139 2332
spec 20195 20190 20196
= 1 20168
addS 643 112
law 20199
refl 20190
law 20201
subst 20198 20190 20139 20200 20202
mp 20193 20197 20203
mp 20177 20192 20204
+ 12704 1
= 20206 12704
imp 20207 89
all 20208
imp 20209 89
+ 12707 1
= 20211 12707
imp 20212 89
all 20213
imp 20214 89
+ 12707 5
= 20183 20216
imp 20217 89
all 20218
imp 20219 89
imp 6339 20220
imp 20215 20221
+ 20124 1
= 20223 20124
imp 20224 89
all 20225
imp 20226 89
+ 20124 17
+ 20228 1
+ 20124 5
= 20229 20230
imp 20231 89
all 20232
imp 20233 89
imp 108 20234
imp 20227 20235
all 20236
+ 18223 1
= 20238 112
imp 20239 89
all 20240
imp 20241 89
+ 18223 17
+ 20243 1
= 20244 135
imp 20245 89
all 20246
imp 20247 89
imp 108 20248
imp 20242 20249
all 20250
all 20251
spec 144 643 2332
spec 20252 643 20253
spec 20237 380 20254
spec 20222 636 20255
spec 92 643 2332
mp 20210 20256 20257
mp 642 20258 2332
mp 20173 20205 20259
mp 20152 20167 20260
+ 952 1
= 20262 19936
imp 20263 89
all 20264
imp 20265 89
= 20144 952
imp 20267 89
all 20268
imp 20269 89
= 20158 9782
imp 20271 89
all 20272
imp 20273 89
= 9783 5
imp 20275 89
all 20276
imp 20277 89
imp 20278 20162
imp 20274 20279
+ 20124 1022
+ 20281 1
= 20282 17
imp 20283 89
all 20284
imp 20285 89
= 20282 5
imp 20287 89
all 20288
imp 20289 89
imp 108 20290
imp 20286 20291
all 20292
spec 125 20165 2332
spec 20293 646 20294
spec 20280 647 20295
* 638 168
+ 20297 1
= 20298 952
imp 20299 89
all 20300
imp 20301 89
= 20144 20297
imp 20303 89
all 20304
imp 20305 89
* 848 380
= 20158 20307
imp 20308 89
all 20309
imp 20310 89
+ 20307 1
= 20312 5
imp 20313 89
all 20314
imp 20315 89
imp 20316 20162
imp 20311 20317
* 636 6
spec 20293 20319 20294
spec 20318 646 20320
= 20165 20319
= 20143 1
imp 20323 20162
spec 110 20165 2332
spec 20324 20319 20325
= 1 20297
mulS 636 5
law 20328
refl 20319
law 20330
subst 20327 20319 20165 20329 20331
mp 20322 20326 20332
mp 20306 20321 20333
= 20312 1120
imp 20335 89
all 20336
imp 20337 89
imp 15177 20338
imp 15644 20339
= 1023 1022
imp 20341 89
all 20342
imp 20343 89
= 9795 1461
imp 20345 89
all 20346
imp 20347 89
imp 108 20348
imp 20344 20349
all 20350
* 1222 17
+ 20352 1
= 20353 148
imp 20354 89
all 20355
imp 20356 89
imp 108 20357
imp 10561 20358
all 20359
all 20360
spec 157 636 2332
spec 20361 636 20362
spec 20351 6 20363
spec 20340 1 20364
mp 4596 20365 4661
mp 186 20366 2332
mp 20302 20334 20367
mp 20270 20296 20368
= 647 647
spec 20264 17 2332
mp 20370 20371 20028
intro 20372
mp 20266 20369 20373
mp 20148 20261 20374
mp 20104 20142 20375
= 647 644
= 19936 1
imp 20378 20117
spec 110 647 2332
spec 20379 644 20380
= 1 19923
refl 644
law 20383
subst 20382 644 446 2332 20384
subst 20378 446 644 20385 2332
mp 20377 20381 20386
mp 20100 20376 20387
mp 20094 20095 20388
intro 20389
imp 204 89
spec 236 1 2332
spec 235 5 20392
mp 20391 20393 2332
mp 186 20390 20394
intro 20395
dne 20396
intro 20397
intro 20398
intro 20399
gen 20400
gen 20401
gen 20402
gen 20403
gen 20404
gen 20405
mp 657 20088 20406
intro 20407
+ 5 269
= 20409 127
spec 3200 269 2332
* 5 506
+ 17 20412
= 20413 1
= 25 42
spec 15 5 2332
spec 20415 269 20416
subst 20414 270 127 19889 20417
mp 20410 20411 20418
intro 20419
mp 3202 2332 20420
intro 20421
gen 20422
mp 273 19884 20423
intro 20424
dne 20425
intro 20426
gen 20427
gen 20428
gen 20429
gen 20430
mp 635 20408 20431
intro 20432
* 6 446
s 20434
* 20435 1
* 19164 17
s 20437
= 20436 20438
imp 20439 89
all 20440
imp 20441 89
imp 11511 20442
all 20443
imp 20444 89
all 20445
imp 204 450
imp 326 20447
all 20448
* 6 590
s 20450
* 20451 1
* 17834 17
s 20453
= 20452 20454
imp 20455 89
all 20456
imp 20457 89
imp 501 20458
all 20459
imp 20460 89
all 20461
imp 20462 89
imp 20449 20463
imp 441 20464
spec 520 17 2332
spec 20465 5 20466
mp 571 20467 2332
mp 578 20468 2332
+ 19169 112
= 5 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 19747 20475
imp 20476 89
imp 774 18828
imp 758 20478
all 20479
all 20480
imp 20481 89
imp 20477 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
s 19886
* 505 446
+ 20489 17
* 20488 20490
+ 446 20491
= 20492 540
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
imp 538 20497
imp 20498 89
* 19199 112
s 20500
* 19198 597
+ 20502 127
* 20501 20503
+ 597 20504
= 20505 599
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
imp 596 20510
imp 20511 89
imp 606 20512
imp 589 20513
all 20514
all 20515
imp 20516 89
imp 20499 20517
imp 20518 89
s 399
* 263 127
+ 20521 5
* 20520 20522
+ 127 20523
spec 20485 20524 2332
= 25 505
imp 20526 89
all 20527
imp 20528 89
imp 121 18057
spec 175 5 2332
spec 20530 263 20531
= 128 505
imp 20533 89
all 20534
imp 20535 89
imp 2609 121
imp 10302 20537
imp 108 710
imp 2350 20539
all 20540
spec 125 5 2332
spec 20541 112 20542
spec 20538 263 20543
mp 10062 20544 2332
+ 5662 1
= 20546 505
imp 20547 89
all 20548
imp 20549 89
= 128 5662
imp 20551 89
all 20552
imp 20553 89
= 2391 5664
imp 20555 89
all 20556
imp 20557 89
+ 5664 1
= 20559 5
imp 20560 89
all 20561
imp 20562 89
imp 20563 2609
imp 20558 20564
spec 4509 6910 4511
spec 20565 263 20566
= 112 6910
imp 15567 2609
spec 110 112 2332
spec 20569 6910 20570
= 1 5662
spec 56 112 2332
refl 6910
law 20574
subst 20572 6910 112 20573 20575
mp 20568 20571 20576
mp 20554 20567 20577
= 20559 643
imp 20579 89
all 20580
imp 20581 89
imp 2609 20582
imp 17163 20583
+ 6908 1
= 20585 952
imp 20586 89
all 20587
imp 20588 89
imp 108 20589
imp 4600 20590
all 20591
= 20585 148
imp 20593 89
all 20594
imp 20595 89
imp 108 20596
imp 571 20597
all 20598
all 20599
spec 157 51 2332
spec 20600 168 20601
spec 20592 112 20602
spec 20584 112 20603
mp 17159 20604 17172
spec 92 112 2332
mp 11344 20605 20606
mp 20550 20578 20607
mp 20536 20545 20608
mp 20529 20532 20609
mp 538 2332 20610
* 1 20522
+ 20612 127
* 20613 264
+ 20614 5
= 20524 20615
spec 20494 20613 2332
s 548
* 20618 20490
+ 446 20619
* 1 20490
+ 20621 446
* 20622 506
+ 20623 17
= 20620 20624
s 19748
* 19163 590
+ 20627 5
* 20626 20628
+ 590 20629
* 1 20628
+ 20631 590
* 20632 19164
+ 20633 5
= 20630 20634
all 20635
s 19771
* 19198 17
+ 20638 5
* 20637 20639
+ 17 20640
* 1 20639
+ 20642 17
* 20643 19199
+ 20644 5
= 20641 20645
all 20646
all 20647
spec 533 263 2332
spec 20648 127 20649
spec 20636 5 20650
spec 20625 1 20651
mp 20616 20617 20652
intro 20653
mp 20496 20611 20654
intro 20655
mp 20499 2332 20656
= 19826 20504
imp 20658 89
all 20659
imp 20660 89
* 18383 1
= 20662 5
imp 20663 89
all 20664
imp 20665 89
= 9173 18420
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 18419 20671
imp 20672 89
imp 20666 20673
imp 18427 20674
+ 20627 112
* 20438 20676
= 169 18429
imp 20678 89
all 20679
imp 20680 89
+ 18434 17
= 798 20682
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
imp 20681 20687
imp 20688 89
* 18429 1
= 20690 5
imp 20691 89
all 20692
imp 20693 89
+ 798 5
= 20695 20682
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
imp 20681 20700
imp 20701 89
imp 20694 20702
imp 20689 20703
all 20704
= 169 18948
imp 20706 89
all 20707
imp 20708 89
+ 18953 17
= 1036 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
imp 20709 20715
imp 20716 89
* 18948 1
= 20718 5
imp 20719 89
all 20720
imp 20721 89
+ 1036 5
= 20723 20710
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
imp 20709 20728
imp 20729 89
imp 20722 20730
imp 20717 20731
all 20732
all 20733
= 1179 540
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
imp 538 20739
imp 20740 89
+ 1179 5
= 20742 540
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
imp 538 20747
imp 20748 89
imp 552 20749
imp 20741 20750
all 20751
all 20752
all 20753
spec 566 590 2332
spec 20754 446 20755
spec 20734 5 20756
spec 20705 1 20757
spec 20675 20677 20758
mp 606 20759 2332
= 19826 20501
imp 20761 89
all 20762
imp 20763 89
* 848 597
s 20765
* 20766 127
s 20767
= 20662 20768
imp 20769 89
all 20770
imp 20771 89
* 20768 5
= 20662 20773
imp 20774 89
all 20775
imp 20776 89
imp 20772 20777
= 20690 17
imp 20779 89
all 20780
imp 20781 89
= 20690 69
imp 20783 89
all 20784
imp 20785 89
imp 20782 20786
all 20787
spec 346 20435 2332
spec 20788 20438 20789
spec 20778 20676 20790
* 6 597
s 20792
* 20793 1
= 20794 20768
imp 20795 89
all 20796
imp 20797 89
imp 2766 20798
spec 20799 5 2332
mp 589 20800 2332
mp 20764 20791 20801
mp 20661 20760 20802
intro 20803
intro 20804
gen 20805
gen 20806
mp 20516 20657 20807
intro 20808
mp 20519 20525 20809
intro 20810
mp 20487 2332 20811
intro 20812
gen 20813
mp 20446 20469 20814
intro 20815
dne 20816
intro 20817
intro 20818
intro 20819
gen 20820
gen 20821
gen 20822
gen 20823
mp 630 20433 20824
intro 20825
mp 538 2332 2332
intro 20827
intro 20828
mp 546 2332 20829
intro 20830
dne 20831
mp 538 2332 20832
mp 544 2332 2332
intro 20834
intro 20835
mp 546 2332 20836
intro 20837
dne 20838
+ 590 17
= 20840 20470
imp 20841 89
all 20842
imp 20843 89
= 19748 17
imp 20845 89
all 20846
+ 19204 127
= 1744 20848
imp 20849 89
all 20850
imp 20851 89
* 8 19164
+ 20853 112
= 20840 20854
spec 20850 8 2332
* 18 19199
+ 20857 127
= 3325 20858
* 5 19164
+ 20860 112
subst 16511 590 20861 2332 16620
* 17 19199
+ 20863 127
+ 20864 1
= 20865 20858
* 19199 5
= 1 20867
refl 19748
law 20869
subst 20868 19748 17 2332 20870
subst 3047 17 19748 20871 3179
+ 20864 20867
= 20873 1
+ 2807 112
+ 13452 20875
+ 5 20876
+ 5775 20877
+ 5774 20878
+ 1 20879
= 1 20858
= 20858 1
+ 13452 2807
+ 5 20883
+ 5775 20884
+ 5774 20885
+ 1 20886
+ 20887 112
+ 13472 6571
+ 17 20889
+ 1543 20890
+ 5968 20891
+ 5 20892
+ 20893 127
= 20894 1
+ 20886 112
+ 1 20896
+ 20892 127
+ 5 20898
= 20899 8
= 20898 1
+ 20885 112
+ 5774 20902
+ 20891 127
+ 5968 20904
= 20905 5970
= 20904 1
+ 20884 112
+ 5775 20908
+ 20890 127
+ 1543 20910
= 20911 5807
= 20910 1
+ 20883 112
+ 5 20914
+ 20889 127
+ 17 20916
= 20917 25
+ 20889 1
+ 6571 1
+ 13472 20920
= 20919 20921
+ 13602 5
+ 20923 1
+ 13602 8
= 20924 20925
all 20926
spec 23 13452 2332
spec 20927 2807 20928
spec 20922 112 20929
refl 20915
law 20931
subst 20918 20914 20876 20930 20932
+ 20890 1
+ 17 20919
= 20934 20935
+ 112 8
= 159 20937
all 20938
spec 23 5 2332
spec 20939 20883 20940
spec 20936 112 20941
subst 20913 20915 20877 20933 20942
refl 20909
law 20944
subst 20912 20908 20877 20943 20945
+ 20891 1
+ 1543 20934
= 20947 20948
+ 5849 5
+ 20950 1
+ 5849 8
= 20951 20952
all 20953
spec 23 5775 2332
spec 20954 20884 20955
spec 20949 112 20956
subst 20907 20909 20878 20946 20957
refl 20903
law 20959
subst 20906 20902 20878 20958 20960
+ 20892 1
+ 5968 20947
= 20962 20963
+ 14608 5
+ 20965 1
+ 14608 8
= 20966 20967
all 20968
spec 23 5774 2332
spec 20969 20885 20970
spec 20964 112 20971
subst 20901 20903 20879 20961 20972
refl 20897
law 20974
subst 20900 20896 20879 20973 20975
+ 20893 1
+ 5 20962
= 20977 20978
spec 22 20886 2994
spec 20979 112 20980
subst 20895 20897 20880 20976 20981
= 20858 2794
= 20857 1
+ 51 5587
* 13 20985
+ 5 17
+ 51 5938
* 20987 20988
= 20989 1
+ 1 5776
+ 20991 20884
+ 5968 1543
+ 5 20993
+ 20994 20890
= 20995 1
+ 5776 20884
+ 1 20997
+ 20993 20890
+ 5 20999
= 21000 8
+ 20993 1
+ 5968 5807
= 21002 21003
spec 20969 5775 20970
spec 21004 20884 21005
refl 20998
law 21007
subst 21001 20997 20886 21006 21008
+ 20994 1
+ 5 21002
= 21010 21011
spec 22 5776 2994
spec 21012 20884 21013
subst 20996 20998 20887 21009 21014
* 1 20985
* 5 20985
+ 21016 21017
* 5 20988
* 17 20988
+ 21019 21020
= 21021 1
+ 20991 21017
+ 20994 21020
= 21024 21010
= 21020 1
* 5 5587
+ 5868 21027
* 17 51
* 17 5938
+ 21029 21030
= 21031 1
+ 5 21027
+ 17 21030
= 21034 25
+ 5723 1
* 17 21036
+ 13472 70
= 21037 21038
spec 14568 5586 14569
spec 21039 446 21040
refl 21033
law 21042
subst 21035 21027 20883 21041 21043
+ 1 21030
= 21031 21045
spec 53 5 2332
refl 21028
law 21048
subst 21046 5868 5 21047 21049
subst 21032 21033 20884 21044 21050
* 17 313
+ 21029 70
= 21052 21053
spec 14568 51 14569
spec 21054 5587 21055
subst 21026 21028 20884 21051 21056
refl 21023
law 21058
subst 21025 21017 20884 21057 21059
+ 1 21020
= 21021 21061
= 21019 1
* 1 5587
+ 52 21064
* 5 5938
+ 5868 21066
= 21067 1
+ 1 21064
+ 5 21066
= 21070 8
* 5 21036
+ 5968 59
= 21072 21073
spec 73 5586 5879
spec 21074 446 21075
refl 21069
law 21077
subst 21071 21064 5776 21076 21078
+ 1 21066
= 21067 21080
refl 21065
law 21082
subst 21081 52 1 5872 21083
subst 21068 21069 20991 21079 21084
spec 5878 5587 5880
subst 21063 21065 20991 21085 21086
refl 21018
law 21088
subst 21062 21016 20991 21087 21089
subst 21022 21023 20992 21060 21090
* 20987 1
+ 59 70
= 21092 21093
spec 79 5 5890
spec 21094 20985 21095
subst 20990 21018 20992 21091 21096
subst 20990 20992 20887 21015 21097
* 13 19164
* 20987 19199
= 21100 21092
= 19199 1
+ 5587 51
+ 5938 51
= 21104 1
+ 5586 5327
+ 5723 313
+ 51 21036
= 21107 21108
+ 6029 8
+ 6029 1
+ 5 21111
= 21110 21112
all 21113
spec 34 5586 2332
spec 21114 51 21115
spec 21109 446 21116
+ 5586 2351
+ 5723 2562
= 21119 21036
refl 21118
law 21121
subst 21120 2351 5327 5336 21122
+ 5938 1
+ 5723 1030
= 21124 21125
+ 6030 1
= 21127 21110
all 21128
spec 23 5586 2332
spec 21129 446 21130
spec 21126 51 21131
subst 21105 21118 21106 21123 21132
subst 21105 21106 20985 21117 21133
s 5587
= 1 21104
+ 5587 0
s 21137
+ 5938 0
s 21139
= 21140 193
add0 5587
law 21142
refl 21138
law 21144
subst 21141 21137 5587 21143 21145
addS 5587 0
law 21147
subst 21105 21138 21135 21146 21148
refl 21103
law 21150
subst 21136 21103 21135 21149 21151
= 19199 193
= 19198 1
* 2975 446
* 5327 590
= 21156 1
+ 5664 5586
+ 9193 5723
+ 1 5723
= 21159 21160
spec 56 446 2332
refl 21158
law 21163
subst 21161 5664 446 21162 21164
= 5903 5907
spec 5702 127 5703
spec 21166 446 21167
subst 21157 21158 5616 21165 21168
subst 21157 5616 5587 5617 21169
= 19198 5627
refl 19163
law 21172
subst 21171 636 2975 5413 21173
subst 21154 21155 5587 21170 21174
refl 19164
law 21176
subst 21153 19163 5587 21175 21177
subst 21102 21135 21103 21152 21178
subst 21102 21103 20985 21134 21179
refl 21099
law 21181
subst 21101 19164 20985 21180 21182
= 20857 19204
spec 20415 1 20416
refl 20853
law 21186
subst 21184 8 13 21185 21187
subst 20984 21099 20986 21183 21188
subst 20984 20986 20887 21098 21189
refl 20854
law 21191
subst 20983 20853 20887 21190 21192
subst 20882 20888 20880 20982 21193
subst 20881 20854 20880 21194 21192
+ 20877 20991
+ 6571 127
+ 13472 21197
+ 17 21198
+ 21199 20994
= 21200 1
+ 5775 20876
+ 5774 21202
+ 1 21203
+ 5 21204
+ 1543 21198
+ 5968 21206
+ 5 21207
+ 17 21208
= 21209 1
+ 5 21203
+ 1 21211
+ 17 21207
+ 5 21213
= 21214 8
= 21213 1
+ 5 21202
+ 5774 21217
+ 17 21206
+ 5968 21219
= 21220 5970
+ 17 5807
+ 1543 25
= 21222 21223
+ 5 113
= 20937 21225
all 21226
spec 34 5 2332
spec 21227 5775 21228
spec 21224 20876 21229
refl 21218
law 21231
subst 21221 21217 20878 21230 21232
+ 17 5970
+ 5968 25
= 21234 21235
spec 21227 5774 21228
spec 21236 21202 21237
subst 21216 21218 20879 21233 21238
refl 21212
law 21240
subst 21215 21211 20879 21239 21241
spec 21227 1 21228
spec 32 21203 21243
subst 21210 21212 20880 21242 21244
+ 20876 20991
+ 5 21246
+ 21198 20994
+ 17 21248
= 21249 25
= 21248 1
+ 5775 20875
+ 5774 21252
+ 1 21253
+ 13452 21254
+ 1543 21197
+ 5968 21256
+ 5 21257
+ 13472 21258
= 21259 1
+ 13452 21253
+ 1 21261
+ 13472 21257
+ 5 21263
= 21264 8
= 21263 1
+ 13452 21252
+ 5774 21267
+ 13472 21256
+ 5968 21269
= 21270 5970
+ 13472 5807
+ 13472 1
+ 1543 21273
= 21272 21274
+ 13602 1
+ 5 21276
= 20925 21277
all 21278
spec 34 13452 2332
spec 21279 5775 21280
spec 21275 20875 21281
refl 21268
law 21283
subst 21271 21267 21202 21282 21284
+ 13472 5970
+ 5968 21273
= 21286 21287
spec 21279 5774 21280
spec 21288 21252 21289
subst 21266 21268 21203 21285 21290
refl 21262
law 21292
subst 21265 21261 21203 21291 21293
+ 13472 8
+ 5 21273
= 21295 21296
spec 21279 1 21280
spec 21297 21253 21298
subst 21260 21262 21204 21294 21299
+ 20875 20991
+ 13452 21301
+ 21197 20994
+ 13472 21303
= 21304 21273
= 21303 1
+ 5775 112
+ 5774 21307
+ 1 21308
+ 2807 21309
+ 1543 127
+ 5968 21311
+ 5 21312
+ 6571 21313
= 21314 1
+ 2807 21308
+ 1 21316
+ 6571 21312
+ 5 21318
= 21319 8
= 21318 1
+ 2807 21307
+ 5774 21322
+ 6571 21311
+ 5968 21324
= 21325 5970
+ 6571 5807
+ 1543 20920
= 21327 21328
+ 8869 8
+ 5 12823
= 21330 21331
all 21332
spec 34 2807 2332
spec 21333 5775 21334
spec 21329 112 21335
refl 21323
law 21337
subst 21326 21322 21252 21336 21338
+ 6571 5970
+ 5968 20920
= 21340 21341
spec 21333 5774 21334
spec 21342 21307 21343
subst 21321 21323 21253 21339 21344
refl 21317
law 21346
subst 21320 21316 21253 21345 21347
+ 6571 8
+ 5 20920
= 21349 21350
spec 21333 1 21334
spec 21351 21308 21352
subst 21315 21317 21254 21348 21353
+ 112 20991
+ 2807 21355
+ 127 20994
+ 6571 21357
= 21358 20920
= 21357 1
+ 112 5776
+ 1 21361
+ 127 20993
+ 5 21363
= 21364 8
= 21363 1
+ 112 5775
+ 5774 21367
+ 127 1543
+ 5968 21369
= 21370 5970
spec 9469 5775 9470
refl 21368
law 21373
subst 21371 21367 21307 21372 21374
+ 127 5970
+ 5968 128
= 21376 21377
+ 446 8
= 21379 2992
all 21380
spec 34 112 2332
spec 21381 5774 21382
spec 21378 5775 21383
subst 21366 21368 21308 21375 21384
refl 21362
law 21386
subst 21365 21361 21308 21385 21387
+ 5 128
= 12850 21389
spec 21381 1 21382
spec 21390 5776 21391
subst 21360 21362 21309 21388 21392
refl 21356
law 21394
subst 21359 21355 21309 21393 21395
+ 21197 1
+ 6571 128
= 21397 21398
+ 8869 5
+ 21400 1
= 21401 21330
all 21402
spec 23 2807 2332
spec 21403 112 21404
spec 21399 20991 21405
subst 21306 21356 21310 21396 21406
subst 21306 21310 21254 21354 21407
refl 21302
law 21409
subst 21305 21301 21254 21408 21410
+ 21198 1
+ 13472 21397
= 21412 21413
spec 20927 20875 20928
spec 21414 20991 21415
subst 21251 21302 21255 21411 21416
subst 21251 21255 21204 21300 21417
refl 21247
law 21419
subst 21250 21246 21204 21418 21420
+ 21199 1
+ 17 21412
= 21422 21423
spec 20939 20876 20940
spec 21424 20991 21425
subst 21201 21247 21205 21421 21426
subst 21201 21205 20880 21245 21427
+ 20877 19748
+ 21199 20867
= 21430 21422
= 20867 1
* 20985 1
* 20988 5
= 21434 1
+ 55 5953
+ 244 5955
= 21437 1
+ 1 5953
+ 5 5955
= 21440 8
refl 21439
law 21442
subst 21441 5953 5776 6039 21443
= 21437 6043
refl 21436
law 21446
subst 21445 55 1 5919 21447
subst 21438 21439 20991 21444 21448
* 20988 1
+ 55 6026
= 21450 21451
spec 5702 5587 5703
spec 21452 1 21453
subst 21435 21436 20991 21449 21454
= 20867 64
subst 21456 19164 20985 21180 20870
subst 21432 21433 20991 21455 21457
refl 21429
law 21459
subst 21431 19748 20991 21458 21460
+ 1 20867
= 20873 21462
= 20864 1
= 20864 2794
= 20863 1
= 20863 70
refl 20860
law 21468
subst 21467 19164 20985 21180 21469
subst 21466 21017 20884 21057 21470
refl 20861
law 21472
subst 21465 20860 20884 21471 21473
subst 21464 20908 20877 20943 21474
+ 20861 19748
refl 21476
law 21477
subst 21463 20861 20877 21475 21478
subst 20874 21429 21196 21461 21479
subst 20874 21196 20880 21428 21480
subst 20874 20880 20854 21195 21481
subst 20866 19748 17 20872 21482
subst 20859 20861 590 20862 21483
mp 20855 20856 21484
intro 21485
mp 20852 2332 21486
intro 21487
gen 21488
mp 20847 2332 21489
intro 21490
dne 21491
mp 20844 2332 21492
intro 21493
gen 21494
mp 543 20839 21495
intro 21496
dne 21497
mp 557 20833 21498
intro 21499
intro 21500
intro 21501
gen 21502
gen 21503
gen 21504
gen 21505
gen 21506
mp 567 20826 21507
intro 21508
+ 16504 17
* 741 21510
+ 112 21511
= 21512 1
* 1 6503
* 112 112
* 17 21515
* 1 21516
+ 17 6503
+ 5 21518
+ 21517 21519
+ 21514 21520
+ 13441 21521
+ 64 21522
* 5 21510
+ 21524 112
* 21525 636
+ 21526 17
= 1 21527
= 21527 1
+ 21517 21518
+ 21514 21530
+ 13441 21531
+ 64 21532
+ 21533 5
* 5 6825
* 127 127
* 112 21536
* 5 21537
+ 112 6825
+ 21538 21539
+ 21535 21540
+ 13480 21541
+ 6499 21542
+ 21543 17
= 21544 1
+ 21532 5
+ 64 21546
+ 21542 17
+ 6499 21548
= 21549 14158
= 21548 1
+ 21531 5
+ 13441 21552
+ 21541 17
+ 13480 21554
= 21555 13509
= 21554 1
+ 21530 5
+ 21514 21558
+ 21540 17
+ 21535 21560
+ 21535 1
= 21561 21562
= 21560 1
+ 21518 5
+ 21517 21565
+ 21539 17
+ 21538 21567
+ 21538 1
= 21568 21569
= 21567 1
+ 5 6503
+ 17 21572
+ 112 25
+ 17 113
= 21574 21575
all 21390
spec 34 17 2332
spec 21577 5 21578
spec 21576 6503 21579
+ 17 14144
+ 6825 17
+ 112 21582
= 21583 113
+ 6825 1
+ 1 6825
= 21585 21586
spec 15 6503 2332
spec 21587 5 21588
refl 21581
law 21590
subst 21584 14144 21572 21589 21591
+ 21539 1
+ 112 21585
= 21593 21594
spec 12852 6503 12853
spec 21595 5 21596
subst 21571 21581 21573 21592 21597
subst 21571 21573 21519 21580 21598
refl 21566
law 21600
subst 21570 21565 21519 21599 21601
+ 21540 1
+ 21538 21593
= 21603 21604
* 446 446
* 127 21606
* 17 21607
+ 21608 5
+ 21609 1
+ 21608 8
= 21610 21611
all 21612
spec 23 21517 2332
spec 21613 21518 21614
spec 21605 5 21615
subst 21564 21566 21520 21602 21616
refl 21559
law 21618
subst 21563 21558 21520 21617 21619
+ 21541 1
+ 21535 21603
= 21621 21622
* 17 5586
+ 21624 5
+ 21625 1
+ 21624 8
= 21626 21627
all 21628
spec 23 21514 2332
spec 21629 21530 21630
spec 21623 5 21631
subst 21557 21559 21521 21620 21632
refl 21553
law 21634
subst 21556 21552 21521 21633 21635
+ 21542 1
+ 13480 21621
= 21637 21638
spec 13882 21531 13883
spec 21639 5 21640
subst 21551 21553 21522 21636 21641
refl 21547
law 21643
subst 21550 21546 21522 21642 21644
+ 21543 1
+ 6499 21637
= 21646 21647
spec 15014 21532 15015
spec 21648 5 21649
subst 21545 21547 21523 21645 21650
= 21527 42
= 21526 1
+ 21514 17
+ 64 21654
* 21655 9462
+ 21535 112
+ 6499 21657
* 21658 2975
= 21659 1
+ 64 13441
+ 21661 21531
+ 6499 13480
+ 21663 1
+ 6499 13509
= 21664 21665
spec 15014 13441 15015
spec 21666 21531 21667
* 64 9462
* 21654 9462
+ 21669 21670
* 6499 2975
* 21657 2975
+ 21672 21673
= 21674 1
+ 21661 21670
+ 21663 21673
= 21677 21664
= 21673 1
+ 21514 21517
+ 21680 21518
+ 21535 21538
+ 21682 1
+ 21535 21569
= 21683 21684
spec 21629 21517 21630
spec 21685 21518 21686
* 21514 9462
* 17 9462
+ 21688 21689
* 21535 2975
* 112 2975
+ 21691 21692
= 21693 1
+ 21680 21689
+ 21682 21692
= 21696 21683
= 21692 1
+ 21029 6503
* 112 51
+ 21700 6825
= 21701 21586
spec 53 17 2332
refl 21699
law 21704
subst 21702 21029 17 21703 21705
* 112 313
+ 21700 335
= 21707 21708
* 127 8
+ 6204 5952
= 21710 21711
all 21712
spec 74 17 2332
spec 21713 51 21714
spec 21709 112 21715
subst 21698 21699 21518 21706 21716
refl 21695
law 21718
subst 21697 21689 21518 21717 21719
+ 1 21692
= 21693 21721
= 21691 1
* 21514 51
* 21514 112
+ 21724 21725
* 21535 51
* 21535 127
+ 21727 21728
= 21729 1
+ 21514 21725
+ 21535 21728
= 21732 21562
= 21728 1
* 6503 112
* 1 21735
* 6825 127
* 5 21737
= 21738 59
* 112 5952
= 6828 21740
spec 6539 112 6540
spec 21741 112 21742
refl 21736
law 21744
subst 21739 21735 21516 21743 21745
* 21535 1
* 5 6828
= 21747 21748
spec 85 6503 5832
spec 21749 112 21750
subst 21734 21736 21517 21746 21751
refl 21731
law 21753
subst 21733 21725 21517 21752 21754
+ 1 21728
= 21729 21756
spec 53 21514 2332
refl 21726
law 21759
subst 21757 21724 21514 21758 21760
subst 21730 21731 21680 21755 21761
* 21535 313
+ 21727 21747
= 21763 21764
* 21624 8
* 21624 5
* 21624 1
+ 21767 21768
= 21766 21769
all 21770
spec 74 21514 2332
spec 21771 51 21772
spec 21765 112 21773
subst 21723 21726 21680 21762 21774
refl 21690
law 21776
subst 21722 21688 21680 21775 21777
subst 21694 21695 21681 21720 21778
* 21657 1
+ 21747 335
= 21780 21781
* 21625 1
+ 21768 59
= 21783 21784
all 21785
spec 80 21514 2332
spec 21786 17 21787
spec 21782 9462 21788
subst 21679 21690 21681 21779 21789
subst 21679 21681 21531 21687 21790
refl 21676
law 21792
subst 21678 21670 21531 21791 21793
+ 1 21673
= 21674 21795
= 21672 1
* 64 51
+ 21798 14091
* 6499 51
+ 21800 14094
= 21801 1
+ 64 14091
+ 6499 14094
= 21804 14158
refl 21803
law 21806
subst 21805 14091 13441 14136 21807
+ 1 14094
= 21801 21809
spec 53 64 2332
refl 21799
law 21812
subst 21810 21798 64 21811 21813
subst 21802 21803 21661 21808 21814
* 6499 313
+ 21800 14132
= 21816 21817
spec 14977 51 14978
spec 21818 112 21819
subst 21797 21799 21661 21815 21820
refl 21671
law 21822
subst 21796 21669 21661 21821 21823
subst 21675 21676 21662 21794 21824
* 21658 1
+ 14132 21780
= 21826 21827
spec 14148 21654 14149
spec 21828 9462 21829
subst 21660 21671 21662 21825 21830
subst 21660 21662 21533 21668 21831
* 21655 380
* 21658 636
= 21834 21826
refl 21833
law 21836
subst 21835 380 9462 9486 21837
* 1 636
= 21526 21839
= 21525 1
+ 64 21514
+ 21842 17
+ 6499 21535
+ 21844 1
+ 6499 21562
= 21845 21846
spec 15014 21514 15015
spec 21847 17 21848
= 21525 3325
= 21524 1
* 1 21572
* 5 25
+ 6499 59
= 21853 21854
spec 73 5 5879
spec 21855 6503 21856
= 21524 59
= 21510 1
= 21510 42
spec 9595 17 9596
refl 523
law 21862
subst 21860 430 6503 21861 21863
subst 21859 14144 21572 21589 21864
refl 526
law 21866
subst 21858 523 21572 21865 21867
subst 21851 21852 21842 21857 21868
refl 527
law 21870
subst 21850 526 21842 21869 21871
subst 21841 21843 21655 21849 21872
refl 528
law 21874
subst 21840 527 21655 21873 21875
subst 21653 21833 21656 21838 21876
subst 21653 21656 21533 21832 21877
refl 529
law 21879
subst 21652 528 21533 21878 21880
subst 21529 21534 21523 21651 21881
subst 21528 529 21523 21882 21880
+ 21517 21572
+ 21514 21884
+ 13441 21885
+ 64 21886
+ 17 21887
+ 17 6825
+ 21538 21889
+ 21535 21890
+ 13480 21891
+ 6499 21892
+ 112 21893
= 21894 1
+ 17 21886
+ 64 21896
+ 112 21892
+ 6499 21898
= 21899 14158
= 21898 1
+ 17 21885
+ 13441 21902
+ 112 21891
+ 13480 21904
= 21905 13509
= 21904 1
+ 17 21884
+ 21514 21908
+ 112 21890
+ 21535 21910
= 21911 21562
= 21910 1
+ 21517 21573
+ 112 21889
+ 21538 21915
= 21916 21569
refl 21914
law 21918
subst 21917 21573 21519 21580 21919
+ 112 21569
+ 21538 113
= 21921 21922
spec 21577 21517 21578
spec 21923 21572 21924
subst 21913 21914 21520 21920 21925
refl 21909
law 21927
subst 21912 21908 21520 21926 21928
+ 112 21562
+ 21535 113
= 21930 21931
spec 21577 21514 21578
spec 21932 21884 21933
subst 21907 21909 21521 21929 21934
refl 21903
law 21936
subst 21906 21902 21521 21935 21937
+ 112 13509
+ 13480 113
= 21939 21940
spec 21577 13441 21578
spec 21941 21885 21942
subst 21901 21903 21522 21938 21943
refl 21897
law 21945
subst 21900 21896 21522 21944 21946
+ 112 14158
+ 6499 113
= 21948 21949
spec 21577 64 21578
spec 21950 21886 21951
subst 21895 21897 21523 21947 21952
= 21512 113
= 21511 1
+ 1 1636
+ 51 21956
* 21957 21572
+ 5 13450
+ 51 21959
* 21960 21889
= 21961 1
+ 13441 21680
+ 64 21963
+ 21572 21964
+ 13480 21682
+ 6499 21966
+ 21889 21967
= 21968 1
+ 21517 6503
+ 21514 21970
+ 13441 21971
+ 64 21972
+ 5 21973
+ 21538 6825
+ 21535 21975
+ 13480 21976
+ 6499 21977
+ 17 21978
= 21979 1
+ 5 21972
+ 64 21981
+ 17 21977
+ 6499 21983
= 21984 14158
= 21983 1
+ 5 21971
+ 13441 21987
+ 17 21976
+ 13480 21989
= 21990 13509
= 21989 1
+ 5 21970
+ 21514 21993
+ 17 21975
+ 21535 21995
= 21996 21562
+ 17 21569
+ 21538 25
= 21998 21999
spec 21227 21517 21228
spec 22000 6503 22001
refl 21994
law 22003
subst 21997 21993 21884 22002 22004
+ 17 21562
+ 21535 25
= 22006 22007
spec 21227 21514 21228
spec 22008 21970 22009
subst 21992 21994 21885 22005 22010
refl 21988
law 22012
subst 21991 21987 21885 22011 22013
+ 17 13509
+ 13480 25
= 22015 22016
spec 21227 13441 21228
spec 22017 21971 22018
subst 21986 21988 21886 22014 22019
refl 21982
law 22021
subst 21985 21981 21886 22020 22022
+ 17 14158
+ 6499 25
= 22024 22025
spec 21227 64 21228
spec 22026 21972 22027
subst 21980 21982 21887 22023 22028
+ 6503 21964
+ 5 22030
+ 6825 21967
+ 17 22032
= 22033 25
= 22032 1
+ 6503 21963
+ 64 22036
+ 6825 21966
+ 6499 22038
= 22039 14158
= 22038 1
+ 6503 21680
+ 13441 22042
+ 6825 21682
+ 13480 22044
= 22045 13509
= 22044 1
+ 6503 21517
+ 21514 22048
+ 6825 21538
+ 21535 22050
= 22051 21562
spec 21587 21517 21588
refl 22049
law 22054
subst 22052 22048 21970 22053 22055
+ 6825 21562
+ 21535 21585
= 22057 22058
+ 5586 8
+ 5586 1
+ 5 22061
= 22060 22062
all 22063
spec 34 6503 2332
spec 22064 21514 22065
spec 22059 21517 22066
subst 22047 22049 21971 22056 22067
refl 22043
law 22069
subst 22046 22042 21971 22068 22070
+ 6825 13509
+ 13480 21585
= 22072 22073
spec 22064 13441 22065
spec 22074 21680 22075
subst 22041 22043 21972 22071 22076
refl 22037
law 22078
subst 22040 22036 21972 22077 22079
+ 6825 14158
+ 6499 21585
= 22081 22082
spec 22064 64 22065
spec 22083 21963 22084
subst 22035 22037 21973 22080 22085
refl 22031
law 22087
subst 22034 22030 21973 22086 22088
+ 21889 1
+ 17 21585
= 22090 22091
spec 20939 6503 20940
spec 22092 21964 22093
subst 21969 22031 21974 22089 22094
subst 21969 21974 21887 22029 22095
* 51 21572
* 21956 21572
+ 22097 22098
* 51 21889
* 21959 21889
+ 22100 22101
= 22102 1
+ 21572 22098
+ 21889 22101
= 22105 22090
= 22101 1
+ 13441 21517
+ 21842 22108
+ 13480 21538
+ 21844 22110
= 22111 1
+ 21514 22108
+ 64 22113
+ 21535 22110
+ 6499 22115
= 22116 14158
+ 21535 13509
+ 13480 21562
= 22118 22119
+ 21624 1
+ 5 22121
= 21627 22122
all 22123
spec 34 21514 2332
spec 22124 13441 22125
spec 22120 21517 22126
refl 22114
law 22128
subst 22117 22113 21963 22127 22129
spec 21847 22108 21848
subst 22112 22114 21964 22130 22131
* 1636 21572
+ 21852 22133
* 5 21889
* 13450 21889
+ 22135 22136
= 22137 1
+ 21842 22133
+ 21844 22136
= 22140 21845
= 22136 1
* 1636 5
* 1636 6503
+ 22143 22144
* 13450 17
* 13450 6825
+ 22146 22147
= 22148 1
+ 13441 22144
+ 13480 22147
= 22151 13509
= 22147 1
* 112 6503
* 1 22154
* 127 6825
* 5 22156
= 22157 59
= 22156 1
* 430 112
* 16504 127
= 22161 5773
refl 22160
law 22163
subst 22162 430 6503 21861 22164
= 1 22161
* 16504 1
* 127 335
= 22167 22168
spec 13925 17 13926
spec 22169 112 22170
subst 22166 22160 22154 22171 22164
subst 22159 22160 21735 22165 22172
subst 22159 21735 21516 21743 22173
refl 22155
law 22175
subst 22158 22154 21516 22174 22176
* 13450 1
* 5 5952
= 22178 22179
spec 85 112 5832
spec 22180 6503 22181
subst 22153 22155 21517 22177 22182
refl 22150
law 22184
subst 22152 22144 21517 22183 22185
+ 1 22147
= 22148 22187
= 22146 1
* 1 148
* 5 146
= 22191 59
refl 22190
law 22193
subst 22192 148 9583 9597 22194
spec 22180 5 22181
subst 22189 22190 13441 22195 22196
refl 22145
law 22198
subst 22188 22143 13441 22197 22199
subst 22149 22150 22108 22186 22200
* 13450 25
+ 22146 22178
= 22202 22203
* 6489 8
* 6489 5
* 6489 1
+ 22206 22207
= 22205 22208
all 22209
spec 74 1636 2332
spec 22210 5 22211
spec 22204 6503 22212
subst 22142 22145 22108 22201 22213
refl 22139
law 22215
subst 22141 22133 22108 22214 22216
+ 1 22136
= 22137 22218
refl 22134
law 22220
subst 22219 21852 21842 21857 22221
subst 22138 22139 22109 22217 22222
* 21959 1
+ 59 22178
= 22224 22225
spec 79 1636 5890
spec 22226 21572 22227
subst 22107 22134 22109 22223 22228
subst 22107 22109 21964 22132 22229
refl 22104
law 22231
subst 22106 22098 21964 22230 22232
+ 1 22101
= 22102 22234
= 22100 1
* 51 6503
+ 244 22237
* 51 6825
+ 6908 22239
= 22240 1
+ 5 22237
+ 17 22239
= 22243 25
spec 56 6503 2332
refl 22242
law 22246
subst 22244 22237 6503 22245 22247
+ 1 22239
= 22240 22249
refl 22238
law 22251
subst 22250 244 5 9747 22252
subst 22241 22242 21572 22248 22253
* 51 25
+ 6908 55
= 22255 22256
spec 5687 5 5688
spec 22257 6503 22258
subst 22236 22238 21572 22254 22259
refl 22099
law 22261
subst 22235 22097 21572 22260 22262
subst 22103 22104 21965 22233 22263
* 21960 1
+ 55 22224
= 22265 22266
spec 5702 21956 5703
spec 22267 21572 22268
subst 21962 22099 21965 22264 22269
subst 21962 21965 21887 22096 22270
* 21957 523
* 21960 21510
= 22273 22265
refl 22272
law 22275
subst 22274 523 21572 21865 22276
* 1 21510
= 21511 22278
= 741 1
+ 21956 51
+ 21959 51
= 22282 1
+ 51 1636
+ 1 22284
spec 2979 1636 2981
+ 1636 51
+ 1 22287
+ 13450 51
+ 5 22289
= 22290 8
+ 13450 1
+ 1 13450
= 22292 22293
spec 15 1636 2332
spec 22294 51 22295
refl 22288
law 22297
subst 22291 22287 22284 22296 22298
+ 21959 1
+ 5 22292
= 22300 22301
spec 22 1636 2994
spec 22302 51 22303
subst 22283 22288 22285 22299 22304
subst 22283 22285 21957 22286 22305
s 21956
= 1 22282
+ 21956 0
s 22309
+ 21959 0
s 22311
= 22312 193
add0 21956
law 22314
refl 22310
law 22316
subst 22313 22309 21956 22315 22317
addS 21956 0
law 22319
subst 22283 22310 22307 22318 22320
refl 22281
law 22322
subst 22308 22281 22307 22321 22323
= 741 193
= 643 1
* 9462 1
* 2975 5
= 22328 1
+ 55 335
+ 244 6204
= 22331 1
+ 1 335
+ 5 6204
= 22334 8
spec 9595 1 9596
refl 22333
law 22337
subst 22335 335 1636 22336 22338
+ 1 6204
= 22331 22340
refl 22330
law 22342
subst 22341 55 1 5919 22343
subst 22332 22333 21956 22339 22344
spec 9754 1 9755
subst 22329 22330 21956 22345 22346
= 643 64
refl 385
law 22349
subst 22348 380 9462 9486 22350
subst 22326 22327 21956 22347 22351
refl 522
law 22353
subst 22325 385 21956 22352 22354
subst 22280 22307 22281 22324 22355
subst 22280 22281 21957 22306 22356
refl 524
law 22358
subst 22279 522 21957 22357 22359
subst 21955 22272 21958 22277 22360
subst 21955 21958 21887 22271 22361
refl 525
law 22363
subst 21954 524 21887 22362 22364
subst 21513 21888 21523 21953 22365
subst 21513 21523 529 21883 22366
gen 22367
gen 22368
gen 22369
gen 22370
mp 534 21509 22371
intro 22372
imp 501 20442
all 22374
imp 22375 89
all 22376
imp 22377 89
imp 204 22378
all 22379
spec 22379 1 2332
mp 92 22381 5765
intro 22382
imp 384 20442
all 22384
imp 22385 89
all 22386
imp 22387 89
imp 234 22388
imp 22379 22389
all 22390
imp 1449 512
all 22392
imp 22393 89
all 22394
imp 22395 89
imp 97 22396
ind 22379
* 6 112
s 22399
* 22400 1
* 264 0
s 22402
= 22401 22403
imp 22404 89
all 22405
imp 22406 89
imp 1449 22407
all 22408
spec 22394 0 2332
spec 181 1 2332
imp 97 186
imp 262 22412
all 15179
spec 125 193 2332
spec 22414 0 22415
spec 22413 1 22416
mp 1449 22417 2332
mp 97 22418 3181
mp 180 22411 22419
intro 22420
dne 22421
intro 22422
gen 22423
mp 22409 22410 22424
intro 22425
intro 22426
mp 22397 22398 22427
spec 19707 5 19708
mp 102 22429 19710
mp 234 22430 2332
mp 204 2332 22431
* 19199 17
s 22433
= 20452 22434
imp 22435 89
all 22436
imp 22437 89
imp 11548 22438
all 22439
imp 22440 89
all 22441
imp 22442 89
* 462 5
= 22444 20626
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
all 22449
* 592 5
= 22451 20637
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
all 22456
imp 22457 89
imp 11511 22458
imp 11344 22459
imp 19197 22460
imp 19190 22461
imp 2342 19247
imp 326 22463
all 22464
* 760 5
s 20662
= 22466 22467
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
all 22472
imp 22473 89
imp 234 22474
imp 3202 22475
imp 22465 22476
imp 19243 22477
all 22478
= 313 597
imp 22480 89
all 22481
imp 22482 89
= 59 765
imp 22484 89
all 22485
imp 22486 89
imp 445 22487
imp 326 22488
all 22489
* 793 5
* 18503 1
s 22492
= 22491 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 234 22500
imp 457 22501
imp 22490 22502
imp 22483 22503
all 22504
all 22505
spec 478 112 2332
spec 22506 17 22507
spec 22479 17 22508
spec 22462 5 22509
mp 441 22510 2332
mp 453 22511 2332
spec 92 17 2332
mp 11288 22512 22513
mp 815 22514 2332
= 7 638
imp 22516 89
all 22517
imp 22518 89
* 20766 17
s 22520
= 20794 22521
imp 22522 89
all 22523
imp 22524 89
imp 22519 22525
all 22526
imp 22527 89
all 22528
imp 22529 89
* 19460 1
* 19491 17
s 22532
= 22531 22533
imp 22534 89
all 22535
imp 22536 89
imp 5289 22537
all 22538
imp 22539 89
all 22540
imp 22541 89
* 127 22521
+ 22543 17
* 20766 22544
s 22545
= 20794 22546
imp 22547 89
all 22548
imp 22549 89
imp 22519 22550
all 22551
* 17 20626
+ 22553 1
spec 22540 22554 2332
* 793 1
= 22556 5
imp 22557 89
all 22558
imp 22559 89
s 20867
* 20501 22561
* 112 22561
+ 22563 5
* 19199 22564
s 22565
= 1 22546
* 20766 1
s 22568
* 127 22569
+ 22570 1
* 20766 22571
s 22572
* 20768 22569
= 22573 22574
* 19491 1
s 22576
* 5 22577
+ 22578 1
* 19491 22579
s 22580
* 19491 5
s 22582
* 22583 22577
= 22581 22584
all 22585
spec 489 19199 2332
spec 22586 112 22587
spec 22575 5 22588
refl 22566
law 22590
subst 22567 22566 22562 22589 22591
imp 10290 89
* 20768 22521
= 20794 22594
imp 22595 89
all 22596
imp 22597 89
* 19491 446
s 22599
= 22556 22600
imp 22601 89
all 22602
imp 22603 89
* 22600 5
= 22556 22605
imp 22606 89
all 22607
imp 22608 89
imp 22604 22609
= 20718 17
imp 22611 89
all 22612
imp 22613 89
= 20718 69
imp 22615 89
all 22616
imp 22617 89
imp 22614 22618
all 22619
* 193 590
s 22621
spec 346 22622 2332
spec 22620 20501 22623
spec 22610 22561 22624
= 7 446
imp 22626 89
all 22627
imp 22628 89
= 22531 22600
imp 22630 89
all 22631
imp 22632 89
imp 2766 22633
spec 22634 1 2332
spec 210 1 2332
spec 209 127 22636
spec 349 1 2332
spec 348 127 22638
mp 22519 22639 2332
mp 3339 22637 22640
mp 22593 22641 2332
mp 22629 22635 22642
mp 20798 22625 22643
mp 22598 2332 22644
intro 22645
* 19491 112
s 22647
* 22600 22648
= 22531 22649
imp 22650 89
all 22651
imp 22652 89
subst 3360 1 127 2332 3369
* 848 765
s 22655
* 22656 1
= 22657 5
imp 22658 89
all 22659
imp 22660 89
* 22561 20501
= 1 22594
* 20768 1
* 1 20768
= 22664 22665
spec 66 20501 2332
spec 22666 22561 22667
refl 22562
law 22669
subst 22663 22562 22662 22668 22670
* 18473 1
= 22672 22521
imp 22673 89
all 22674
imp 22675 89
= 22657 22648
imp 22677 89
all 22678
imp 22679 89
* 22648 5
= 22657 22681
imp 22682 89
all 22683
imp 22684 89
imp 22680 22685
* 1022 798
s 22687
* 22688 1
= 22689 17
imp 22690 89
all 22691
imp 22692 89
= 22689 69
imp 22694 89
all 22695
imp 22696 89
imp 22693 22697
all 22698
spec 346 18444 2332
spec 22699 22561 22700
spec 22686 20501 22701
* 18444 17
= 22703 22561
spec 22674 17 2332
mp 22704 22705 2332
intro 22706
mp 22676 22702 22707
subst 22661 22662 22562 22671 22708
subst 22653 127 1 22654 22709
mp 22598 2332 22710
intro 22711
mp 22593 22646 22712
intro 22713
dne 22714
subst 22560 22562 22566 22592 22715
intro 22716
gen 22717
mp 22552 22555 22718
intro 22719
mp 22542 2332 22720
intro 22721
gen 22722
mp 22447 2332 22723
intro 22724
dne 22725
mp 22530 2332 22726
intro 22727
gen 22728
mp 22450 22515 22729
intro 22730
dne 22731
mp 22443 2332 22732
intro 22733
gen 22734
mp 22377 22432 22735
intro 22736
dne 22737
intro 22738
intro 22739
gen 22740
mp 22391 22428 22741
mp 22380 22383 22742
intro 22743
intro 22744
gen 22745
gen 22746
mp 521 22373 22747
intro 22748
* 17 9549
+ 22750 5
* 112 22751
s 22752
= 22753 1
* 17 17
* 5 22755
* 1 22756
+ 6902 6499
+ 22757 22758
+ 51 22759
s 430
* 22761 9549
= 1 22762
= 22762 1
+ 51 6499
+ 51 6902
* 22765 22766
+ 51 6503
* 22768 9584
= 22769 1
+ 22757 6499
+ 22766 22771
* 5 21516
+ 22773 6503
+ 9584 22774
= 22775 1
+ 6902 22771
+ 51 22777
+ 9583 22774
+ 51 22779
= 22780 313
+ 22773 1
+ 9583 22782
+ 9583 1
+ 22773 22784
= 22783 22785
+ 9588 8
+ 5 9589
= 22787 22788
all 22789
spec 34 6902 2332
spec 22790 22757 22791
spec 22786 6499 22792
refl 22778
law 22794
subst 22781 22777 22759 22793 22795
+ 9584 1
+ 51 22784
= 22797 22798
spec 5601 6902 5602
spec 22799 22771 22800
subst 22776 22778 22760 22796 22801
* 51 22766
* 6499 22766
+ 22803 22804
* 51 9584
* 6503 9584
+ 22806 22807
= 22808 1
+ 22766 22804
+ 9584 22807
= 22811 22797
= 22807 1
+ 6499 22757
+ 1 6503
= 6849 22815
spec 15 6499 2332
spec 22816 22757 22817
* 6499 6902
+ 21800 22819
* 6503 51
* 6503 9583
+ 22821 22822
= 22823 1
+ 6499 22819
+ 6503 22822
= 22826 6849
= 22822 1
* 1 22755
* 5 22829
* 5 21515
* 17 22831
= 22832 1
* 64 22755
spec 14134 22755 14135
* 59 22755
* 69 21515
* 1 21515
= 22837 22838
refl 22836
law 22840
subst 22839 59 64 14168 22841
= 1 22837
spec 84 22755 14173
subst 22843 22836 22830 22844 22841
subst 22833 22836 22834 22842 22845
subst 22833 22834 22757 22835 22846
* 17 6902
* 5 22848
* 112 9583
* 17 22850
= 22851 70
= 22850 1
* 6902 17
* 9583 1
* 5 335
= 22855 22856
spec 85 17 5832
spec 22857 17 22858
* 70 17
* 148 112
= 22861 1636
spec 6705 1 6706
refl 22860
law 22864
subst 22862 70 6902 22863 22865
= 1 22861
spec 6539 1 6540
spec 6577 17 22868
subst 22867 22860 22848 22869 22865
subst 22853 22860 22854 22866 22870
subst 22853 22854 22829 22859 22871
refl 22849
law 22873
subst 22852 22848 22829 22872 22874
spec 6815 6902 6816
subst 22828 22849 22830 22875 22876
subst 22828 22830 22757 22847 22877
refl 22825
law 22879
subst 22827 22819 22757 22878 22880
+ 1 22822
= 22823 22882
spec 53 6499 2332
refl 22820
law 22885
subst 22883 21800 6499 22884 22886
subst 22824 22825 22814 22881 22887
* 6503 313
+ 22821 6813
= 22889 22890
* 6825 8
* 6825 5
+ 22893 6828
= 22892 22894
all 22895
spec 74 6499 2332
spec 22896 51 22897
spec 22891 6902 22898
subst 22813 22820 22814 22888 22899
subst 22813 22814 22771 22818 22900
refl 22810
law 22902
subst 22812 22804 22771 22901 22903
+ 1 22807
= 22808 22905
= 22806 1
* 51 6902
+ 5661 22908
* 51 9583
+ 5661 22910
= 22911 1
+ 51 22908
+ 51 22910
= 22914 313
spec 56 6902 2332
refl 22913
law 22917
subst 22915 22908 6902 22916 22918
+ 1 22910
= 22911 22920
refl 22909
law 22922
subst 22921 5661 51 5676 22923
subst 22912 22913 22766 22919 22924
spec 5683 6902 5689
subst 22907 22909 22766 22925 22926
refl 22805
law 22928
subst 22906 22803 22766 22927 22929
subst 22809 22810 22772 22904 22930
* 22768 1
+ 55 6813
= 22932 22933
spec 5702 6499 5703
spec 22934 22766 22935
subst 22770 22805 22772 22931 22936
subst 22770 22772 22760 22802 22937
* 22765 480
* 22768 9549
= 22940 22932
= 9549 1
+ 6902 51
+ 1 9583
= 22784 22944
spec 15 6902 2332
spec 22945 51 22946
s 6902
= 1 9587
= 9587 1
+ 6902 0
s 22951
= 9608 193
add0 6902
law 22954
refl 22952
law 22956
subst 22953 22951 6902 22955 22957
addS 6902 0
law 22959
subst 22950 22952 22948 22958 22960
refl 22943
law 22962
subst 22949 22943 22948 22961 22963
= 9549 193
refl 480
law 22966
subst 22965 70 6902 22863 22967
subst 22942 22948 22943 22964 22968
subst 22942 22943 22766 22947 22969
refl 22939
law 22971
subst 22941 480 22766 22970 22972
* 1 9549
= 22762 22974
= 22761 1
+ 6499 51
spec 22816 51 22817
s 6499
+ 6503 51
= 1 22980
= 22980 1
+ 6499 0
s 22983
+ 6503 0
s 22985
= 22986 193
add0 6499
law 22988
refl 22984
law 22990
subst 22987 22983 6499 22989 22991
addS 6499 0
law 22993
subst 22982 22984 22979 22992 22994
refl 22977
law 22996
subst 22981 22977 22979 22995 22997
= 22761 193
refl 485
law 23000
subst 22999 69 6499 6707 23001
subst 22976 22979 22977 22998 23002
subst 22976 22977 22765 22978 23003
refl 486
law 23005
subst 22975 485 22765 23004 23006
subst 22764 22939 22767 22973 23007
subst 22764 22767 22760 22938 23008
subst 22763 486 22760 23009 23006
+ 22759 51
+ 9583 6503
+ 22773 23012
+ 23013 51
= 23014 1
+ 51 22758
+ 22757 23016
+ 22773 313
+ 51 22782
= 23018 23019
* 17 21537
+ 23021 8
+ 23021 1
+ 5 23023
= 23022 23024
all 23025
spec 34 22757 2332
spec 23026 51 23027
spec 23020 22758 23028
+ 22758 51
+ 22757 23030
+ 23012 51
+ 22773 23032
= 23033 22782
= 23032 1
+ 6902 22765
+ 9583 313
= 23037 22798
spec 22790 51 22791
spec 23038 6499 23039
+ 6902 22977
+ 9583 22980
= 23042 22784
refl 23041
law 23044
subst 23043 22977 22765 22978 23045
+ 23012 1
+ 9583 6849
= 23047 23048
+ 9588 5
+ 23050 1
= 23051 22787
all 23052
spec 23 6902 2332
spec 23053 6499 23054
spec 23049 51 23055
subst 23035 23041 23036 23046 23056
subst 23035 23036 23016 23040 23057
refl 23031
law 23059
subst 23034 23030 23016 23058 23060
+ 23013 1
+ 22773 23047
= 23062 23063
+ 23021 5
+ 23065 1
= 23066 23022
all 23067
spec 23 22757 2332
spec 23068 22758 23069
spec 23064 51 23070
subst 23015 23031 23017 23061 23071
subst 23015 23017 22760 23029 23072
s 22759
= 1 23014
+ 22759 0
s 23076
+ 23013 0
s 23078
= 23079 193
add0 22759
law 23081
refl 23077
law 23083
subst 23080 23076 22759 23082 23084
addS 22759 0
law 23086
subst 23015 23077 23074 23085 23087
refl 23011
law 23089
subst 23075 23011 23074 23088 23090
= 22753 193
= 22752 1
* 1 6499
+ 23094 5
+ 1 23095
* 17 23096
* 5 6503
+ 23098 17
+ 5 23099
* 112 23100
= 23101 1
* 17 23095
+ 70 23103
* 112 23099
+ 148 23105
= 23106 1
+ 6902 23103
+ 9583 23105
= 23109 22784
= 23105 1
* 17 23094
+ 23112 69
* 112 23098
+ 23114 430
= 23115 1
+ 22757 69
+ 22773 430
= 23118 22782
refl 23117
law 23120
subst 23119 69 6499 6707 23121
+ 1 430
= 23115 23123
= 23114 1
* 17 6499
* 1 23126
* 5 22154
= 23128 59
= 22154 1
* 6499 17
spec 6815 17 6816
* 69 17
= 22160 1636
refl 23133
law 23135
subst 23134 69 6499 6707 23136
= 1 22160
spec 6866 17 6867
subst 23138 23133 23126 23139 23136
subst 23130 23133 23131 23137 23140
subst 23130 23131 22756 23132 23141
refl 23127
law 23143
subst 23129 23126 22756 23142 23144
* 6902 6499
spec 22857 6499 22858
* 70 6499
* 148 6503
= 23149 21514
refl 23148
law 23151
subst 23150 70 6902 22863 23152
= 1 23149
spec 6577 6499 22868
subst 23154 23148 23112 23155 23152
subst 23125 23148 23146 23153 23156
subst 23125 23146 23127 23147 23157
subst 23125 23127 22757 23145 23158
refl 23113
law 23160
subst 23124 23112 22757 23159 23161
subst 23116 23117 22771 23122 23162
+ 23098 1
* 112 23164
+ 23114 335
= 23165 23166
spec 21713 23094 21714
spec 23167 5 23168
subst 23111 23113 22771 23163 23169
refl 23108
law 23171
subst 23110 23103 22771 23170 23172
+ 1 23105
= 23106 23174
refl 23104
law 23176
subst 23175 70 6902 22863 23177
subst 23107 23108 22777 23173 23178
spec 21713 1 21714
spec 14567 23095 23180
subst 23102 23104 22777 23179 23181
subst 23102 22777 22759 22793 23182
= 22752 335
= 22751 1
+ 23095 1
+ 23099 5
= 23187 1
+ 23094 13
+ 23098 8
+ 5 23164
= 23190 23191
* 17 6825
+ 23193 8
+ 23193 1
+ 5 23195
= 23194 23196
all 23197
spec 34 23094 2332
spec 23198 1 23199
spec 23192 5 23200
+ 23094 8
+ 23098 18
= 23203 23164
refl 23202
law 23205
subst 23204 8 13 21185 23206
+ 23099 1
+ 23098 25
= 23208 23209
+ 23193 5
+ 23211 1
= 23212 23194
all 23213
spec 23 23094 2332
spec 23214 5 23215
spec 23210 1 23216
subst 23188 23202 23189 23207 23217
subst 23188 23189 23096 23201 23218
= 22751 13
= 22750 1
* 5 22766
* 17 9584
= 23223 1
+ 5 23094
spec 20415 23094 20416
* 5 6902
+ 5868 23227
* 17 9583
+ 21029 23229
= 23230 1
+ 5 23227
+ 17 23229
= 23233 25
= 23229 1
* 64 17
spec 14134 17 14135
* 59 17
* 69 112
= 23239 1636
refl 23238
law 23241
subst 23240 59 64 14168 23242
= 1 23239
spec 84 17 14173
subst 23244 23238 23227 23245 23242
subst 23235 23238 23236 23243 23246
subst 23235 23236 23094 23237 23247
refl 23232
law 23249
subst 23234 23227 23094 23248 23250
+ 1 23229
= 23230 23252
refl 23228
law 23254
subst 23253 5868 5 21047 23255
subst 23231 23232 23225 23251 23256
spec 21054 6902 21055
subst 23224 23228 23225 23257 23258
subst 23224 23225 23095 23226 23259
= 22750 70
refl 481
law 23262
subst 23261 480 22766 22970 23263
subst 23221 23222 23095 23260 23264
refl 482
law 23266
subst 23220 481 23095 23265 23267
subst 23185 23186 23096 23219 23268
refl 483
law 23270
subst 23184 482 23096 23269 23271
subst 23093 23097 22759 23183 23272
refl 484
law 23274
subst 23092 483 22759 23273 23275
subst 22754 23074 23011 23091 23276
subst 22754 23011 22760 23073 23277
subst 22754 22760 486 23010 23278
gen 23279
gen 23280
gen 23281
mp 490 22749 23282
intro 23283
* 17834 5
* 18444 1
s 23286
= 23285 23287
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
= 58 446
imp 23295 89
all 23296
spec 19196 193 2332
spec 317 1 2332
mp 317 23298 23299
imp 710 186
imp 19060 23301
spec 22414 17 22415
spec 23302 112 23303
+ 193 5
= 23305 17
spec 499 5 2332
+ 6 17
= 23308 1
+ 51 13
+ 168 5
= 1 23311
= 23311 1
+ 9433 5
= 23314 1
+ 51 18
= 23316 313
refl 2978
law 23318
subst 23317 8 13 21185 23319
+ 9433 1
+ 51 25
= 23321 23322
spec 5601 5 5602
spec 23323 1 23324
subst 23315 2978 23310 23320 23325
= 23311 13
= 168 1
spec 20415 51 20416
= 1 4291
= 4291 1
s 3296
= 9443 193
refl 23332
law 23334
subst 23333 3296 5 11968 23335
addS 5 0
law 23337
subst 23331 23332 6 23336 23338
refl 2959
law 23340
subst 23330 2959 6 23339 23341
subst 23328 2959 3006 23329 23342
refl 7
law 23344
subst 23327 6 3006 23343 23345
subst 23313 5599 23310 23326 23346
subst 23312 7 23310 23347 23345
+ 313 5
spec 5601 1 5602
spec 5600 5 23350
= 23308 42
= 6 1
= 1 2959
= 2959 1
s 3288
= 23332 193
refl 23356
law 23358
subst 23357 3288 1 3303 23359
addS 1 0
law 23361
subst 23355 23356 193 23360 23362
refl 2837
law 23364
subst 23354 2837 193 23363 23365
subst 23353 2837 313 3028 23366
refl 23305
law 23368
subst 23352 193 313 23367 23369
subst 23309 23349 23310 23351 23370
subst 23309 23310 7 23348 23371
subst 23309 7 17 2332 23372
mp 23306 23307 23373
intro 23374
mp 501 23304 23375
mp 1311 23376 2332
mp 11511 23300 23377
* 19342 5
s 22672
= 23379 23380
imp 23381 89
all 23382
imp 23383 89
imp 23384 89
all 23385
imp 23386 89
* 17834 1
* 17833 17833
* 17833 23389
s 23390
= 23388 23391
imp 23392 89
all 23393
= 313 17833
imp 23395 89
all 23396
imp 23397 89
spec 428 458 2332
spec 17169 446 17170
mp 17159 23400 17172
mp 19243 23401 2332
mp 23398 23399 23402
* 638 765
s 23404
* 23405 5
s 22657
= 23406 23407
imp 23408 89
all 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
* 636 19341
* 6345 23415
+ 23416 5
* 19342 23417
= 23418 23380
imp 23419 89
all 23420
imp 23421 89
* 380 17833
* 2183 23423
+ 23424 1
spec 23412 23425 2332
* 17834 23425
* 18444 23424
s 23428
= 23427 23429
spec 23420 23424 2332
= 23418 1
* 17834 23424
+ 23433 23388
* 19342 23416
+ 23435 23379
= 23436 1
+ 23433 23391
* 19341 19341
* 19341 23439
s 23440
+ 23435 23441
= 23442 1
* 591 23424
s 23444
+ 23433 23445
* 18382 23416
s 23447
+ 23435 23448
= 23449 1
+ 17834 591
* 23451 23424
s 23452
+ 19342 18382
* 23454 23416
s 23455
* 1 23416
s 23457
= 23456 23458
= 1 18473
= 18473 1
+ 380 168
* 23462 590
s 23463
+ 636 380
* 23465 597
s 23466
= 23467 1
+ 17833 591
s 23469
= 1 23454
+ 19342 1
+ 19341 1
s 23473
= 23472 23474
spec 11 17833 2332
spec 23475 591 23476
refl 23451
law 23478
subst 23471 23451 23470 23477 23479
= 23467 193
* 23465 1
+ 646 385
= 23482 23483
+ 638 5
* 23485 1
+ 12078 59
= 23486 23487
all 23488
spec 80 380 2332
spec 23489 168 23490
spec 23484 590 23491
refl 23464
law 23493
subst 23481 23463 23469 23492 23494
subst 23468 23470 23451 23480 23495
s 8913
= 18473 23497
s 1733
= 1 23465
addS 380 17
law 23501
refl 23462
law 23503
subst 23500 23462 23499 23502 23504
= 638 193
+ 636 112
= 1 23507
refl 1733
law 23509
subst 23508 1733 127 2332 23510
refl 636
law 23512
subst 23506 127 1733 23511 23513
subst 5398 23499 23462 23505 23514
refl 18444
law 23516
subst 23498 636 23462 23515 23517
subst 23461 23464 23451 23496 23518
subst 23460 18444 23451 23519 23517
refl 23453
law 23521
subst 23459 23451 18444 23520 23522
+ 23433 23444
s 23524
+ 23435 23447
s 23526
= 23527 193
= 1 23455
* 23454 1
* 19342 1
* 18382 1
+ 23531 23532
= 23530 23533
+ 23405 5
* 23535 1
* 23405 1
+ 23537 59
= 23536 23538
all 23539
spec 80 17834 2332
spec 23540 591 23541
spec 23534 23424 23542
refl 23452
law 23544
subst 23529 23452 23524 23543 23545
refl 23525
law 23547
subst 23528 23524 23452 23546 23548
addS 23433 23444
law 23550
subst 23450 23525 23453 23549 23551
subst 23450 23453 23429 23523 23552
+ 23435 193
= 23442 23554
= 1 23447
= 23447 1
* 168 2183
* 590 23423
* 23558 23559
* 597 23415
* 1 23561
= 23562 23440
* 380 6345
= 1 23564
= 23564 1
* 380 278
* 636 17603
= 23568 646
refl 23567
law 23570
subst 23569 278 590 2332 23571
+ 23098 9583
+ 6499 23573
+ 5 23574
= 1 23568
= 23568 1
+ 5 6499
* 9462 23578
* 2975 21518
= 23580 1
+ 23578 23573
+ 21518 1
+ 17 6849
= 23583 23584
spec 20939 6499 20940
spec 23585 23573 23586
* 51 23578
* 112 23578
+ 23588 23589
* 51 21518
* 127 21518
+ 23591 23592
= 23593 1
+ 23578 23589
+ 21518 23592
= 23596 23583
= 23592 1
+ 9583 23098
spec 9591 23098 9592
* 112 6499
+ 148 23601
* 127 6503
+ 146 23603
= 23604 1
+ 9583 23601
+ 9588 23603
= 23607 9589
= 23603 1
* 5 430
* 17 16504
= 23611 70
refl 23610
law 23613
subst 23612 430 6503 21861 23614
* 9583 17
* 9588 1
* 17 5952
= 23617 23618
spec 6578 112 6579
spec 23619 17 23620
* 148 17
* 146 112
= 23623 1636
refl 23622
law 23625
subst 23624 148 9583 9597 23626
= 1 23623
* 146 1
* 127 70
= 23629 23630
spec 13925 5 13926
spec 23631 17 23632
subst 23628 23622 23601 23633 23626
subst 23609 23622 23616 23627 23634
subst 23609 23616 23610 23621 23635
subst 23609 23610 23098 23615 23636
refl 23606
law 23638
subst 23608 23601 23098 23637 23639
+ 1 23603
= 23604 23641
refl 23602
law 23643
subst 23642 148 9583 9597 23644
subst 23605 23606 23599 23640 23645
* 127 25
+ 146 5952
= 23647 23648
* 446 8
+ 4609 5906
= 23650 23651
all 23652
spec 74 112 2332
spec 23653 5 23654
spec 23649 6499 23655
subst 23598 23602 23599 23646 23656
subst 23598 23599 23573 23600 23657
refl 23595
law 23659
subst 23597 23589 23573 23658 23660
+ 1 23592
= 23593 23662
= 23591 1
* 51 6499
+ 244 23665
+ 6908 22237
= 23667 1
+ 5 23665
+ 17 22237
= 23670 25
spec 56 6499 2332
refl 23669
law 23673
subst 23671 23665 6499 23672 23674
+ 1 22237
= 23667 23676
refl 23666
law 23678
subst 23677 244 5 9747 23679
subst 23668 23669 23578 23675 23680
spec 22257 6499 22258
subst 23664 23666 23578 23681 23682
refl 23590
law 23684
subst 23663 23588 23578 23683 23685
subst 23594 23595 23582 23661 23686
spec 9754 23578 9755
subst 23581 23590 23582 23687 23688
subst 23581 23582 23575 23587 23689
* 9462 278
* 2975 17603
= 23692 9752
= 17603 1
* 9433 5
* 9462 17
= 23696 1
+ 244 69
+ 6908 430
= 23699 1
+ 5 69
+ 17 430
= 23702 25
refl 23701
law 23704
subst 23703 69 6499 6707 23705
= 23699 23123
refl 23698
law 23708
subst 23707 244 5 9747 23709
subst 23700 23701 23578 23706 23710
= 22327 22330
spec 5702 17 5703
spec 23712 5 23713
subst 23697 23698 23578 23711 23714
= 17603 6902
refl 278
law 23717
subst 23716 168 9433 9456 23718
subst 23694 23695 23578 23715 23719
refl 23691
law 23721
subst 23693 278 23578 23720 23722
* 1 17603
= 23568 23724
subst 23725 380 9462 9486 23571
subst 23577 23691 23579 23723 23726
subst 23577 23579 23575 23690 23727
subst 23576 23567 23575 23728 23571
* 9433 9730
+ 17 9588
* 9462 23731
= 23732 1
+ 6499 23098
+ 9730 23734
+ 6503 23193
+ 23731 23736
= 23737 1
+ 9583 23734
+ 5 23739
+ 9588 23736
+ 17 23741
= 23742 25
= 23741 1
+ 6499 23599
+ 9588 23193
+ 6503 23746
= 23747 6849
refl 23745
law 23749
subst 23748 23599 23573 23600 23750
+ 9588 6849
+ 6503 9589
= 23752 23753
+ 13442 8
+ 13442 1
+ 5 23756
= 23755 23757
all 23758
spec 34 9583 2332
spec 23759 6499 23760
spec 23754 23098 23761
subst 23744 23745 23574 23751 23762
refl 23740
law 23764
subst 23743 23739 23574 23763 23765
+ 23731 1
+ 17 9589
= 23767 23768
spec 20939 9583 20940
spec 23769 23734 23770
subst 23738 23740 23575 23766 23771
* 51 9730
* 17 9730
+ 23773 23774
* 51 23731
* 112 23731
+ 23776 23777
= 23778 1
+ 9730 23774
+ 23731 23777
= 23781 23767
= 23777 1
+ 69 23229
* 112 9588
+ 430 23785
= 23786 1
+ 6499 23229
+ 6503 23785
= 23789 6849
= 23785 1
* 6499 112
spec 6815 112 6816
* 430 127
= 23794 5773
refl 23239
law 23796
subst 23795 69 6499 6707 23797
= 1 23794
spec 6866 112 6867
subst 23799 23239 23229 23800 23797
subst 23791 23239 23792 23798 23801
subst 23791 23792 23098 23793 23802
refl 23788
law 23804
subst 23790 23229 23098 23803 23805
+ 1 23785
= 23786 23807
refl 23784
law 23809
subst 23808 69 6499 6707 23810
subst 23787 23788 23734 23806 23811
* 112 25
+ 430 335
= 23813 23814
spec 21713 5 21714
spec 23815 9583 23816
subst 23783 23784 23734 23812 23817
refl 23780
law 23819
subst 23782 23774 23734 23818 23820
+ 1 23777
= 23778 23822
= 23776 1
+ 244 22910
* 51 9588
+ 6908 23826
= 23827 1
+ 5 22910
+ 17 23826
= 23830 25
spec 56 9583 2332
refl 23829
law 23833
subst 23831 22910 9583 23832 23834
+ 1 23826
= 23827 23836
refl 23825
law 23838
subst 23837 244 5 9747 23839
subst 23828 23829 9730 23835 23840
spec 22257 9583 22258
subst 23824 23825 9730 23841 23842
refl 23775
law 23844
subst 23823 23773 9730 23843 23845
subst 23779 23780 23735 23821 23846
spec 23712 9730 23713
subst 23733 23775 23735 23847 23848
subst 23733 23735 23575 23772 23849
* 9433 2183
* 9462 6345
= 23852 22327
refl 23851
law 23854
subst 23853 2183 9730 9762 23855
* 1 6345
= 23564 23857
refl 23558
law 23859
subst 23858 168 9433 9456 23860
subst 23566 23851 23730 23856 23861
subst 23566 23730 23575 23850 23862
subst 23566 23575 23567 23729 23863
subst 23566 23567 17833 23572 23864
subst 23565 23558 17833 23865 23860
* 19341 1
= 23867 23440
= 1 23561
= 23561 1
* 590 380
* 23871 17833
* 597 636
* 23873 19341
* 1 19341
= 23874 23875
spec 9058 380 9059
refl 23872
law 23878
subst 23876 23871 17833 23877 23879
= 1 23874
* 23873 1
* 597 646
= 23882 23883
spec 9071 380 9072
spec 23884 17833 23885
subst 23881 23872 23559 23886 23879
subst 23870 23872 23389 23880 23887
refl 23559
law 23889
subst 23869 23559 23389 23888 23890
refl 23390
law 23892
subst 23868 23389 23559 23891 23893
subst 23563 17833 23558 23866 23894
* 6345 1
* 18382 23896
* 23564 5646
= 23897 23898
* 18428 59
* 643 6612
= 23900 23901
all 23902
* 12704 59
* 952 70
= 23904 23905
all 23906
all 23907
spec 436 168 2332
spec 23908 590 23909
spec 23903 2183 23910
spec 23899 23423 23911
subst 23557 23560 23390 23895 23912
refl 23444
law 23914
subst 23556 23444 23390 23913 23915
refl 23438
law 23917
subst 23555 23390 23444 23916 23918
subst 23443 23446 23429 23553 23919
+ 23435 1
= 23436 23921
refl 23434
law 23923
subst 23922 23388 23391 2332 23924
subst 23437 23438 23429 23920 23925
+ 23416 1
* 19342 23927
+ 23435 23531
= 23928 23929
* 23405 8
+ 23406 23537
= 23931 23932
all 23933
spec 74 17834 2332
spec 23934 23424 23935
spec 23930 1 23936
subst 23432 23434 23429 23926 23937
mp 23430 23431 23938
intro 23939
mp 23422 23426 23940
intro 23941
mp 23414 2332 23942
intro 23943
gen 23944
mp 23394 23403 23945
intro 23946
dne 23947
mp 23387 2332 23948
intro 23949
gen 23950
mp 23297 23378 23951
intro 23952
dne 23953
mp 23294 2332 23954
intro 23955
gen 23956
mp 233 2332 23957
intro 23958
dne 23959
intro 23960
intro 23961
intro 23962
intro 23963
gen 23964
gen 23965
gen 23966
gen 23967
mp 479 23284 23968
intro 23969
* 16504 69
= 23971 1
* 112 83
* 112 69
* 127 23974
= 23975 1
* 112 14133
* 146 148
= 1 23978
spec 23631 70 23632
refl 432
law 23981
subst 23979 432 23977 23980 23982
= 23975 5952
= 23974 1
* 17 148
= 1 23986
= 23986 1
= 23986 70
refl 14133
law 23990
subst 23989 70 6902 22863 23991
subst 23988 23227 23094 23248 23992
subst 23987 14133 23094 23993 23991
* 17 64
= 23601 1
* 1 69
= 23610 59
refl 23997
law 23999
subst 23998 69 6499 6707 24000
* 6902 5
spec 22857 5 22858
* 70 5
= 23622 6902
refl 24004
law 24006
subst 24005 70 6902 22863 24007
= 1 23622
spec 6577 5 22868
subst 24009 24004 23995 24010 24007
subst 23996 24004 24002 24008 24011
subst 23996 24002 23997 24003 24012
subst 23996 23997 23094 24001 24013
= 23974 335
refl 83
law 24016
subst 24015 59 64 14168 24017
subst 23985 23995 23094 24014 24018
subst 23985 23094 14133 23994 24019
refl 23973
law 24021
subst 23984 83 14133 24020 24022
subst 23976 23977 432 23983 24023
spec 22169 59 22170
subst 23972 23973 432 24024 24025
gen 24026
gen 24027
gen 24028
gen 24029
mp 437 23970 24030
intro 24031
spec 419 1 2332
mp 326 24033 2332
* 17 22755
s 24035
= 979 24036
imp 24037 89
all 24038
imp 24039 89
s 59
* 6 24041
= 24042 423
spec 24038 24041 2332
s 64
* 193 24045
* 1 1
* 1 24047
s 24048
= 24046 24049
subst 3945 5 193 2332 4270
* 6 5
s 24052
* 18070 24053
= 24054 1
+ 24047 24048
+ 24047 24056
+ 24047 24057
+ 1 24058
+ 1 24059
+ 1 24060
+ 51 24061
+ 51 24062
* 193 193
* 193 24064
s 24065
* 6 6
* 6 24067
s 24068
= 1 24069
= 24069 1
+ 24062 51
+ 421 422
+ 421 24073
+ 421 24074
+ 5 24075
+ 5 24076
+ 5 24077
+ 51 24078
+ 24079 51
= 24080 1
+ 24061 51
+ 51 24082
+ 24078 51
+ 51 24084
= 24085 313
= 24084 1
+ 51 24060
+ 1 24088
spec 2979 24060 2981
+ 24060 51
+ 1 24091
+ 24077 51
+ 5 24093
= 24094 8
= 24093 1
+ 51 24059
+ 1 24097
spec 2979 24059 2981
+ 24059 51
+ 1 24100
+ 24076 51
+ 5 24102
= 24103 8
= 24102 1
+ 51 24058
+ 1 24106
spec 2979 24058 2981
+ 24058 51
+ 1 24109
+ 24075 51
+ 5 24111
= 24112 8
= 24111 1
+ 51 24057
+ 24047 24115
+ 421 313
+ 421 1
+ 51 24118
= 24117 24119
+ 22755 8
+ 22755 1
+ 5 24122
= 24121 24123
all 24124
spec 34 24047 2332
spec 24125 51 24126
spec 24120 24057 24127
+ 24057 51
+ 24047 24129
+ 24074 51
+ 421 24131
= 24132 24118
= 24131 1
+ 51 24056
+ 24047 24135
spec 24120 24056 24127
+ 24056 51
+ 24047 24138
+ 24073 51
+ 421 24140
= 24141 24118
= 24140 1
+ 51 24048
+ 24047 24144
spec 24120 24048 24127
+ 24048 51
+ 24047 24147
+ 422 51
+ 421 24149
= 24150 24118
+ 422 1
+ 1 422
= 24152 24153
spec 15 24048 2332
spec 24154 51 24155
refl 24148
law 24157
subst 24151 24147 24144 24156 24158
+ 24073 1
+ 421 24152
= 24160 24161
+ 22755 5
+ 24163 1
= 24164 24121
all 24165
spec 23 24047 2332
spec 24166 24048 24167
spec 24162 51 24168
subst 24143 24148 24145 24159 24169
subst 24143 24145 24135 24146 24170
refl 24139
law 24172
subst 24142 24138 24135 24171 24173
+ 24074 1
+ 421 24160
= 24175 24176
spec 24166 24056 24167
spec 24177 51 24178
subst 24134 24139 24136 24174 24179
subst 24134 24136 24115 24137 24180
refl 24130
law 24182
subst 24133 24129 24115 24181 24183
+ 24075 1
+ 421 24175
= 24185 24186
spec 24166 24057 24167
spec 24187 51 24188
subst 24114 24130 24116 24184 24189
subst 24114 24116 24106 24128 24190
refl 24110
law 24192
subst 24113 24109 24106 24191 24193
+ 24076 1
+ 5 24185
= 24195 24196
spec 22 24058 2994
spec 24197 51 24198
subst 24105 24110 24107 24194 24199
subst 24105 24107 24097 24108 24200
refl 24101
law 24202
subst 24104 24100 24097 24201 24203
+ 24077 1
+ 5 24195
= 24205 24206
spec 22 24059 2994
spec 24207 51 24208
subst 24096 24101 24098 24204 24209
subst 24096 24098 24088 24099 24210
refl 24092
law 24212
subst 24095 24091 24088 24211 24213
+ 24078 1
+ 5 24205
= 24215 24216
spec 22 24060 2994
spec 24217 51 24218
subst 24087 24092 24089 24214 24219
subst 24087 24089 24062 24090 24220
refl 24083
law 24222
subst 24086 24082 24062 24221 24223
+ 24079 1
+ 51 24215
= 24225 24226
spec 5601 24061 5602
spec 24227 51 24228
subst 24081 24083 24063 24224 24229
s 24062
= 1 24080
+ 24062 0
s 24233
+ 24079 0
s 24235
= 24236 193
add0 24062
law 24238
refl 24234
law 24240
subst 24237 24233 24062 24239 24241
addS 24062 0
law 24243
subst 24081 24234 24231 24242 24244
refl 24072
law 24246
subst 24232 24072 24231 24245 24247
= 24069 193
= 24068 1
+ 1 24047
+ 1 24251
+ 51 24252
* 313 24253
+ 5 421
+ 5 24255
+ 51 24256
* 3006 24257
= 24258 1
+ 1 24057
+ 24253 24260
+ 5 24074
+ 24257 24262
= 24263 1
+ 24252 24260
+ 51 24265
+ 24256 24262
+ 51 24267
= 24268 313
= 24267 1
+ 24251 24260
+ 1 24271
+ 24255 24262
+ 5 24273
= 24274 8
= 24273 1
+ 24047 24260
+ 1 24277
+ 421 24262
+ 5 24279
= 24280 8
+ 421 8
+ 5 24118
= 24282 24283
spec 24125 1 24126
spec 24284 24057 24285
refl 24278
law 24287
subst 24281 24277 24059 24286 24288
+ 24255 1
= 24290 24283
spec 22 24047 2994
spec 24291 24260 24292
subst 24276 24278 24060 24289 24293
refl 24272
law 24295
subst 24275 24271 24060 24294 24296
+ 24256 1
+ 5 24290
= 24298 24299
spec 22 24251 2994
spec 24300 24260 24301
subst 24270 24272 24061 24297 24302
refl 24266
law 24304
subst 24269 24265 24061 24303 24305
+ 24257 1
+ 51 24298
= 24307 24308
spec 5601 24252 5602
spec 24309 24260 24310
subst 24264 24266 24062 24306 24311
* 51 24253
* 1 24253
+ 24313 24314
* 51 24257
* 5 24257
+ 24316 24317
= 24318 1
+ 24253 24314
+ 24257 24317
= 24321 24307
= 24317 1
* 1 24252
+ 52 24324
* 5 24256
+ 5868 24326
= 24327 1
+ 1 24324
+ 5 24326
= 24330 8
= 24326 1
* 1 24251
+ 24047 24333
* 5 24255
+ 421 24335
= 24336 24118
* 5 8
+ 421 59
= 24338 24339
spec 73 1 5879
spec 24340 24047 24341
refl 24334
law 24343
subst 24337 24333 24056 24342 24344
spec 24340 24251 24341
subst 24332 24334 24057 24345 24346
refl 24329
law 24348
subst 24331 24324 24057 24347 24349
+ 1 24326
= 24327 24351
refl 24325
law 24353
subst 24352 52 1 5872 24354
subst 24328 24329 24260 24350 24355
spec 5878 24252 5880
subst 24323 24325 24260 24356 24357
refl 24320
law 24359
subst 24322 24314 24260 24358 24360
+ 1 24317
= 24318 24362
= 24316 1
* 51 24252
+ 5661 24365
* 51 24256
+ 5661 24367
= 24368 1
+ 51 24365
+ 51 24367
= 24371 313
= 24367 1
* 51 24251
+ 55 24374
* 51 24255
+ 244 24376
= 24377 1
+ 1 24374
+ 5 24376
= 24380 8
= 24376 1
* 51 24047
+ 55 24383
* 51 421
+ 244 24385
= 24386 1
+ 1 24383
+ 5 24385
= 24389 8
spec 56 24047 2332
refl 24388
law 24392
subst 24390 24383 24047 24391 24393
+ 1 24385
= 24386 24395
refl 24384
law 24397
subst 24396 55 1 5919 24398
subst 24387 24388 24251 24394 24399
spec 5687 1 5688
spec 5686 24047 24401
subst 24382 24384 24251 24400 24402
refl 24379
law 24404
subst 24381 24374 24251 24403 24405
+ 1 24376
= 24377 24407
refl 24375
law 24409
subst 24408 55 1 5919 24410
subst 24378 24379 24252 24406 24411
spec 5686 24251 24401
subst 24373 24375 24252 24412 24413
refl 24370
law 24415
subst 24372 24365 24252 24414 24416
+ 1 24367
= 24368 24418
refl 24366
law 24420
subst 24419 5661 51 5676 24421
subst 24369 24370 24253 24417 24422
spec 5683 24252 5689
subst 24364 24366 24253 24423 24424
refl 24315
law 24426
subst 24363 24313 24253 24425 24427
subst 24319 24320 24261 24361 24428
spec 5702 1 5703
spec 5701 24253 24430
subst 24259 24315 24261 24429 24431
subst 24259 24261 24062 24312 24432
* 313 24064
* 3006 24067
= 24435 5699
= 24067 1
* 313 313
* 3006 3006
= 24439 1
+ 313 24251
spec 5600 24251 23350
* 1 313
+ 5681 24443
* 51 3006
* 5 3006
+ 24445 24446
= 24447 1
+ 313 24443
+ 3006 24446
= 24450 5599
= 24446 1
+ 52 24047
+ 5868 421
+ 1 421
= 24454 24455
refl 24453
law 24457
subst 24456 52 1 5872 24458
spec 5878 1 5880
subst 24452 24453 24251 24459 24460
refl 24449
law 24462
subst 24451 24443 24251 24461 24463
+ 1 24446
= 24447 24465
= 24445 1
+ 5661 244
= 24468 1
+ 51 55
+ 51 244
= 24471 313
refl 24470
law 24473
subst 24472 55 1 5919 24474
+ 1 244
= 24468 24476
refl 5682
law 24478
subst 24477 5661 51 5676 24479
subst 24469 24470 313 24475 24480
spec 5683 1 5689
subst 24467 5682 313 24481 24482
refl 24444
law 24484
subst 24466 5681 313 24483 24485
subst 24448 24449 24441 24464 24486
spec 5701 313 24430
subst 24440 24444 24441 24487 24488
subst 24440 24441 24253 24442 24489
* 313 193
* 3006 6
= 24492 5699
refl 24491
law 24494
subst 24493 193 313 23367 24495
* 1 6
= 24067 24497
refl 24064
law 24499
subst 24498 193 313 23367 24500
subst 24437 24491 24438 24496 24501
subst 24437 24438 24253 24490 24502
refl 24434
law 24504
subst 24436 24064 24253 24503 24505
* 1 24067
= 24068 24507
refl 24065
law 24509
subst 24508 193 313 23367 24510
subst 24250 24434 24254 24506 24511
subst 24250 24254 24062 24433 24512
refl 24066
law 24514
subst 24249 24065 24062 24513 24515
subst 24071 24231 24072 24248 24516
subst 24071 24072 24063 24230 24517
subst 24070 24066 24063 24518 24515
+ 51 313
+ 51 24251
* 24520 24521
+ 51 3006
+ 51 24255
* 24523 24524
= 24525 1
+ 1 24260
+ 51 24527
+ 24521 24528
+ 5 24262
+ 51 24530
+ 24524 24531
= 24532 1
+ 24251 24528
+ 51 24534
+ 24255 24531
+ 51 24536
= 24537 313
= 24536 1
+ 24047 24528
+ 1 24540
+ 421 24531
+ 5 24542
= 24543 8
= 24542 1
+ 24047 24527
+ 51 24546
+ 421 24530
+ 51 24548
= 24549 313
= 24548 1
spec 24284 24260 24285
subst 24551 24278 24060 24289 24552
refl 24547
law 24554
subst 24550 24546 24060 24553 24555
spec 24120 24527 24127
subst 24545 24547 24088 24556 24557
refl 24541
law 24559
subst 24544 24540 24088 24558 24560
spec 24291 24528 24292
subst 24539 24541 24089 24561 24562
subst 24539 24089 24062 24090 24563
refl 24535
law 24565
subst 24538 24534 24062 24564 24566
+ 24524 1
+ 51 24290
= 24568 24569
spec 5601 24251 5602
spec 24570 24528 24571
subst 24533 24535 24063 24567 24572
* 51 24521
* 313 24521
+ 24574 24575
* 51 24524
* 3006 24524
+ 24577 24578
= 24579 1
+ 24521 24575
+ 24524 24578
= 24582 24568
= 24578 1
+ 1 24056
+ 24521 24585
+ 5 24073
+ 24524 24587
= 24588 1
+ 24251 24585
+ 51 24590
+ 24255 24587
+ 51 24592
= 24593 313
= 24592 1
+ 24047 24585
+ 1 24596
+ 421 24587
+ 5 24598
= 24599 8
spec 24284 24056 24285
refl 24597
law 24602
subst 24600 24596 24260 24601 24603
spec 24291 24585 24292
subst 24595 24597 24527 24604 24605
refl 24591
law 24607
subst 24594 24590 24527 24606 24608
spec 24570 24585 24571
subst 24589 24591 24528 24609 24610
* 1 24521
+ 24574 24612
* 5 24524
+ 24577 24614
= 24615 1
+ 24521 24612
+ 24524 24614
= 24618 24568
= 24614 1
+ 52 24333
+ 5868 24335
= 24622 1
+ 1 24333
+ 5 24335
= 24625 8
refl 24624
law 24627
subst 24626 24333 24056 24342 24628
+ 1 24335
= 24622 24630
refl 24621
law 24632
subst 24631 52 1 5872 24633
subst 24623 24624 24585 24629 24634
spec 5878 24251 5880
subst 24620 24621 24585 24635 24636
refl 24617
law 24638
subst 24619 24612 24585 24637 24639
+ 1 24614
= 24615 24641
= 24577 1
+ 5661 24374
+ 5661 24376
= 24645 1
+ 51 24374
+ 51 24376
= 24648 313
refl 24647
law 24650
subst 24649 24374 24251 24403 24651
= 24645 24407
refl 24644
law 24654
subst 24653 5661 51 5676 24655
subst 24646 24647 24521 24652 24656
spec 5683 24251 5689
subst 24643 24644 24521 24657 24658
refl 24613
law 24660
subst 24642 24574 24521 24659 24661
subst 24616 24617 24586 24640 24662
spec 5701 24521 24430
subst 24584 24613 24586 24663 24664
subst 24584 24586 24528 24611 24665
refl 24581
law 24667
subst 24583 24575 24528 24666 24668
+ 1 24578
= 24579 24670
refl 24576
law 24672
subst 24671 24574 24521 24659 24673
subst 24580 24581 24529 24669 24674
* 24523 1
+ 55 5699
= 24676 24677
spec 5702 313 5703
spec 24678 24521 24679
subst 24526 24576 24529 24675 24680
subst 24526 24529 24063 24573 24681
* 193 1
s 24683
* 24520 24684
* 24523 24053
= 24686 24676
= 24053 1
+ 24251 51
+ 24255 51
= 24690 1
+ 51 24047
+ 1 24692
spec 2979 24047 2981
+ 24047 51
+ 1 24695
+ 421 51
+ 5 24697
= 24698 8
= 24118 24455
spec 15 24047 2332
spec 24700 51 24701
refl 24696
law 24703
subst 24699 24695 24692 24702 24704
spec 24291 51 24292
subst 24691 24696 24693 24705 24706
subst 24691 24693 24521 24694 24707
s 24251
= 1 24690
+ 24251 0
s 24711
+ 24255 0
s 24713
= 24714 193
add0 24251
law 24716
refl 24712
law 24718
subst 24715 24711 24251 24717 24719
addS 24251 0
law 24721
subst 24691 24712 24709 24720 24722
refl 24689
law 24724
subst 24710 24689 24709 24723 24725
= 24053 193
= 24052 1
* 313 1
* 3006 5
= 24730 1
+ 55 24047
+ 244 421
= 24733 24455
refl 24732
law 24735
subst 24734 55 1 5919 24736
spec 5701 1 24430
subst 24731 24732 24251 24737 24738
= 24052 64
refl 24683
law 24741
subst 24740 193 313 23367 24742
subst 24728 24729 24251 24739 24743
refl 24684
law 24745
subst 24727 24683 24251 24744 24746
subst 24688 24709 24689 24726 24747
subst 24688 24689 24521 24708 24748
refl 24685
law 24750
subst 24687 24684 24521 24749 24751
* 1 24053
= 24054 24753
s 193
= 18070 1
+ 313 51
+ 3006 51
= 24758 1
+ 51 2837
+ 51 2959
= 24761 313
refl 24760
law 24763
subst 24762 2837 313 3028 24764
spec 5600 51 23350
subst 24759 24760 24520 24765 24766
s 313
= 1 24758
+ 313 0
s 24770
+ 3006 0
s 24772
= 24773 193
add0 313
law 24775
refl 24771
law 24777
subst 24774 24770 313 24776 24778
addS 313 0
law 24780
subst 24759 24771 24768 24779 24781
refl 24757
law 24783
subst 24769 24757 24768 24782 24784
= 18070 193
refl 24755
law 24787
subst 24786 193 313 23367 24788
subst 24756 24768 24757 24785 24789
subst 24756 24757 24520 24767 24790
* 24755 24684
refl 24792
law 24793
subst 24754 24755 24520 24791 24794
subst 24055 24685 24522 24752 24795
subst 24055 24522 24063 24682 24796
subst 24055 24063 24066 24519 24797
subst 24050 193 5 24051 24798
mp 24043 24044 24799
intro 24800
mp 24040 2332 24801
intro 24802
gen 24803
mp 196 24034 24804
intro 24805
dne 24806
intro 24807
gen 24808
mp 429 24032 24809
intro 24810
spec 6383 1 6384
mp 326 24812 2332
mp 6381 24813 10006
intro 24814
mp 192 10018 24815
intro 24816
gen 24817
mp 420 24811 24818
intro 24819
imp 407 89
all 24821
= 19728 17
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
imp 691 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
* 193 5
spec 397 24833 2332
spec 24832 17 24834
imp 699 89
all 24836
imp 24837 89
spec 24836 1 2332
imp 19735 699
* 459 1
+ 24841 5
= 24842 590
imp 24843 89
all 24844
imp 24845 89
imp 24846 89
imp 17568 24847
imp 24848 89
imp 24849 17577
all 24850
= 400 597
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
imp 268 24856
imp 24857 89
= 597 270
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
imp 268 24863
imp 24864 89
imp 24858 24865
all 24866
all 24867
spec 411 112 2332
spec 24868 17 24869
spec 24851 5 24870
spec 24840 1 24871
mp 407 24872 2332
mp 277 24839 24873
intro 24874
mp 24838 2332 24875
intro 24876
gen 24877
mp 24822 24835 24878
intro 24879
dne 24880
gen 24881
gen 24882
gen 24883
mp 418 24820 24884
intro 24885
mp 406 2332 19874
intro 24887
dne 24888
mp 268 2332 24889
mp 404 2332 2332
intro 24891
intro 24892
mp 406 2332 24893
intro 24894
dne 24895
spec 542 1 2332
= 1 19887
subst 24898 400 127 2332 19895
subst 16734 400 270 19896 24899
mp 271 24897 24900
intro 24901
mp 544 2332 24902
intro 24903
gen 24904
mp 403 24896 24905
intro 24906
dne 24907
mp 274 24890 24908
intro 24909
intro 24910
gen 24911
gen 24912
gen 24913
gen 24914
mp 412 24886 24915
intro 24916
= 386 168
imp 24918 89
all 24919
imp 24920 89
imp 24921 89
imp 384 24922
imp 24923 89
imp 24924 89
all 24925
imp 24926 89
imp 396 24927
all 24928
= 7 168
imp 24930 89
all 24931
imp 24932 89
+ 979 5
= 24934 0
imp 24935 89
all 24936
imp 24937 89
imp 24938 89
imp 24933 24939
imp 24940 89
imp 24941 89
all 24942
imp 24943 89
ind 396
+ 58 0
= 24946 0
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
imp 317 24951
imp 24952 89
spec 24942 0 2332
mp 317 2332 23299
* 193 0
+ 24956 0
= 24957 0
spec 24948 0 2332
* 6 0
+ 24960 0
= 24961 1
mul0 193
law 24963
add0 24956
law 24965
subst 24962 24956 0 24964 24966
mp 24958 24959 24967
intro 24968
mp 24950 24955 24969
intro 24970
mp 24953 24954 24971
intro 24972
mp 24944 24945 24973
+ 646 5
= 24975 380
imp 24976 89
all 24977
imp 24978 89
imp 24979 89
imp 11548 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
mp 390 2332 2332
intro 24986
intro 24987
mp 392 2332 24988
intro 24989
dne 24990
+ 12078 5
= 24992 636
imp 24993 89
all 24994
imp 24995 89
imp 24996 89
imp 22519 24997
imp 24998 89
imp 24999 89
all 25000
imp 25001 89
= 6 380
imp 25003 89
= 10686 636
imp 25005 89
all 25006
imp 25007 89
+ 646 168
= 25009 380
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
imp 25008 25014
imp 25015 89
spec 25000 6 2332
imp 23328 89
imp 25018 10756
imp 15177 25019
spec 210 6 2332
spec 25020 380 25021
mp 19077 25022 2332
mp 25004 25023 2332
mp 25008 2332 25024
+ 385 6
= 25026 168
spec 25011 1 2332
+ 643 168
= 25029 1
s 386
s 19917
= 25032 193
refl 25031
law 25034
subst 25033 386 17 2332 25035
addS 385 5
law 25037
subst 25030 25031 168 25036 25038
mp 25027 25028 25039
intro 25040
mp 25013 25025 25041
intro 25042
mp 25016 25017 25043
intro 25044
mp 25002 2332 25045
intro 25046
+ 646 0
= 25048 380
imp 25049 89
all 25050
imp 25051 89
imp 25052 89
imp 17163 25053
imp 25054 89
spec 25000 0 2332
spec 317 112 2332
mp 17163 2332 25057
* 380 193
+ 25059 0
= 25060 168
spec 25050 193 2332
+ 20319 0
= 25063 1
+ 385 380
= 20165 1
+ 64 1
+ 64 168
= 25067 25068
= 1 636
= 1 168
refl 6
law 25072
subst 25071 6 380 2332 25073
refl 380
law 25075
subst 25070 380 6 25074 25076
+ 58 6
refl 25078
law 25079
subst 25069 6 380 25077 25080
subst 25066 25026 168 25039 25081
mulS 380 1
law 25083
add0 25059
law 25085
subst 25064 25059 25065 25084 25086
subst 25064 25065 168 25082 25087
mp 25061 25062 25088
intro 25089
mp 25052 25058 25090
intro 25091
mp 25055 25056 25092
intro 25093
mp 25002 2332 25094
intro 25095
mp 25004 25047 25096
intro 25097
dne 25098
mp 25002 2332 25099
intro 25100
gen 25101
mp 389 24991 25102
intro 25103
dne 25104
intro 25105
mp 392 2332 20056
intro 25107
dne 25108
mp 384 25106 25109
mp 24985 2332 25110
intro 25111
gen 25112
mp 395 2332 25113
intro 25114
dne 25115
intro 25116
gen 25117
mp 24929 24974 25118
gen 25119
mp 398 24917 25120
intro 25121
imp 10761 365
imp 326 25123
all 25124
imp 25125 369
imp 25126 89
imp 25127 89
imp 326 25128
imp 25129 89
imp 25130 89
all 25131
imp 25132 89
imp 377 25133
all 25134
imp 9942 365
imp 326 25136
all 25137
imp 25138 200
imp 25139 89
imp 25140 89
imp 326 25141
imp 25142 89
imp 25143 89
all 25144
imp 25145 89
ind 377
= 59 168
imp 25148 89
all 25149
imp 25150 89
imp 9942 25151
imp 326 25152
all 25153
imp 102 89
imp 25154 25155
imp 25156 89
imp 25157 89
imp 317 25158
imp 25159 89
spec 25144 193 2332
= 313 0
imp 25162 89
all 25163
imp 25164 89
spec 181 0 2332
imp 108 326
imp 322 25167
all 25168
spec 125 51 2332
spec 25169 1 25170
spec 25168 0 25171
mp 326 25172 2332
mp 9942 25173 2332
mp 25165 25166 25174
intro 25175
dne 25176
intro 25177
intro 25178
gen 25179
mp 25154 2332 25180
mp 102 25181 19710
intro 25182
mp 25157 24955 25183
intro 25184
mp 25160 25161 25185
intro 25186
mp 25146 25147 25187
= 8 636
imp 25189 89
all 25190
imp 25191 89
imp 25192 365
imp 326 25193
all 25194
imp 710 89
imp 25195 25196
imp 25197 89
imp 25198 89
imp 326 25199
imp 25200 89
imp 25201 89
all 25202
imp 25203 89
* 5 168
= 313 25205
imp 25206 89
all 25207
imp 25208 89
* 17 380
= 59 25210
imp 25211 89
all 25212
imp 25213 89
imp 10761 25214
imp 326 25215
all 25216
= 113 25205
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
imp 25217 25222
imp 25223 89
imp 25224 89
imp 25209 25225
imp 25226 89
spec 25202 24497 2332
= 313 168
imp 25229 89
all 25230
imp 25231 89
spec 333 1 2332
spec 332 6 25233
mp 326 25234 2332
spec 317 5 2332
mp 25232 25235 25236
mp 25209 2332 25237
imp 25071 89
= 70 112
imp 25240 89
all 25241
imp 25242 89
= 70 148
imp 25244 89
all 25245
imp 25246 89
imp 25243 25247
spec 346 1 2332
spec 345 5 25249
spec 25248 168 25250
imp 445 494
imp 326 25252
spec 25253 1 2332
mp 326 25254 2332
spec 348 17 22638
spec 209 168 22636
mp 10761 25257 2332
mp 25239 25258 2332
mp 384 25256 25259
mp 361 25255 25260
mp 365 25251 25261
mp 25214 2332 25262
intro 25263
= 64 25205
spec 25212 5 2332
= 6902 25210
subst 3360 1 168 2332 3369
= 385 9329
spec 66 168 2332
spec 25269 5 25270
subst 25267 168 1 25268 25271
mp 25265 25266 25272
intro 25273
mp 25214 2332 25274
intro 25275
mp 25239 25264 25276
intro 25277
dne 25278
intro 25279
intro 25280
gen 25281
mp 25217 2332 25282
= 8 25205
imp 25284 89
all 25285
imp 25286 89
spec 18870 1 18871
spec 20540 24497 25288
mp 121 25289 2332
spec 356 1 2332
spec 355 6 25291
mp 25232 25292 25236
mp 25287 25290 25293
mp 25221 25283 25294
intro 25295
mp 25224 25238 25296
intro 25297
mp 25227 25228 25298
intro 25299
intro 25300
mp 121 2332 2332
intro 25302
intro 25303
mp 370 2332 25304
intro 25305
dne 25306
mp 121 25301 25307
intro 25308
mp 368 2332 2332
intro 25310
intro 25311
mp 370 2332 25312
intro 25313
dne 25314
mp 368 25309 25315
intro 25316
mp 371 2332 2332
intro 25318
intro 25319
mp 373 2332 25320
intro 25321
dne 25322
mp 371 25317 25323
intro 25324
mp 373 2332 19038
intro 25326
dne 25327
mp 326 25325 25328
intro 25329
mp 374 25330 2332
mp 25204 2332 25331
intro 25332
gen 25333
mp 376 2332 25334
intro 25335
dne 25336
intro 25337
gen 25338
mp 25135 25188 25339
gen 25340
mp 379 25122 25341
intro 25342
+ 21029 1
= 25344 69
imp 25345 89
all 25346
imp 25347 89
= 25 21029
imp 25349 89
all 25350
imp 25351 89
= 113 21700
imp 25353 89
all 25354
imp 25355 89
+ 21700 1
= 25357 5
imp 25358 89
all 25359
imp 25360 89
imp 25361 121
imp 25356 25362
spec 20541 5868 20542
spec 25363 59 25364
= 5 5868
imp 3359 121
spec 110 5 2332
spec 25367 5868 25368
= 1 21029
refl 5868
law 25371
subst 25370 5868 5 21047 25372
mp 25366 25369 25373
mp 25352 25365 25374
= 25357 148
imp 25376 89
all 25377
imp 25378 89
imp 326 25379
imp 11288 25380
= 147 6204
imp 25382 89
all 25383
imp 25384 89
imp 108 25385
imp 11344 25386
all 25387
= 2391 112
imp 25389 89
all 25390
imp 25391 89
+ 6543 1
= 25393 148
imp 25394 89
all 25395
imp 25396 89
imp 108 25397
imp 25392 25398
all 25399
all 25400
spec 157 5 2332
spec 25401 5 25402
spec 25388 51 25403
spec 25381 1 25404
mp 11685 25405 19071
mp 326 25406 2332
mp 25348 25375 25407
intro 25408
gen 25409
gen 25410
mp 357 25343 25411
intro 25412
+ 4291 1
= 25414 2959
imp 25415 89
all 25416
imp 25417 89
= 12849 18
imp 25419 89
all 25420
imp 25421 89
imp 25422 2350
all 25423
spec 166 5 2332
spec 25424 1 25425
spec 164 51 25426
= 169 2959
imp 25428 89
all 25429
imp 25430 89
= 25414 168
imp 25432 89
all 25433
imp 25434 89
+ 4378 1
= 25436 380
imp 25437 89
all 25438
imp 25439 89
= 25436 5
imp 25441 89
all 25442
imp 25443 89
imp 15177 25444
imp 25440 25445
+ 2983 1
= 25447 17
imp 25448 89
all 25449
imp 25450 89
= 25447 5
imp 25452 89
all 25453
imp 25454 89
imp 108 25455
imp 25451 25456
all 25457
spec 125 2959 2332
spec 25458 6 25459
spec 25446 2837 25460
= 2959 6
imp 23331 25444
spec 110 2959 2332
spec 25463 6 25464
subst 25071 6 3006 23343 25073
subst 23331 3006 6 25466 23329
mp 25462 25465 25467
mp 25435 25461 25468
= 7 2959
imp 25470 89
all 25471
imp 25472 89
= 740 168
imp 25474 89
all 25475
imp 25476 89
imp 186 15177
imp 25477 25478
spec 15182 193 15183
spec 25479 2837 25480
mp 173 25481 2332
= 193 2837
imp 23353 186
spec 110 193 2332
spec 25484 2837 25485
subst 23354 2837 313 3028 23365
subst 23353 313 2837 25487 23367
mp 25483 25486 25488
mp 25473 25482 25489
mp 25431 25469 25490
mp 25418 25427 25491
intro 25492
gen 25493
gen 25494
mp 350 25413 25495
intro 25496
= 5952 430
imp 25498 89
all 25499
imp 25500 89
* 112 64
= 25502 69
spec 25499 64 2332
* 127 6499
= 25505 1
* 335 5
* 6204 17
= 25508 6902
refl 25507
law 25510
subst 25509 335 17 2332 25511
= 1 25508
spec 13925 1 13926
spec 6538 5 25514
subst 25513 25507 25502 25515 25511
subst 25506 25507 69 25512 25516
mp 25503 25504 25517
intro 25518
mp 25501 2332 25519
intro 25520
gen 25521
mp 338 2332 25522
intro 25523
dne 25524
intro 25525
gen 25526
gen 25527
gen 25528
mp 347 25497 25529
intro 25530
+ 5661 1
= 25532 69
imp 25533 89
all 25534
imp 25535 89
= 313 5661
imp 25537 89
all 25538
imp 25539 89
= 25532 5
imp 25541 89
all 25542
imp 25543 89
imp 25544 326
imp 25540 25545
spec 25169 5661 25170
spec 25546 59 25547
= 51 5661
spec 4273 5661 4274
= 1 5661
refl 5661
law 25552
subst 25551 5661 51 5676 25553
mp 25549 25550 25554
mp 25540 25548 25555
= 25532 148
imp 25557 89
all 25558
imp 25559 89
imp 326 25560
imp 571 25561
= 20585 6204
imp 25563 89
all 25564
imp 25565 89
imp 108 25566
imp 441 25567
all 25568
spec 20600 5 20601
spec 25569 51 25570
spec 25562 1 25571
mp 322 25572 2332
mp 326 25573 2332
mp 25536 25556 25574
intro 25575
intro 25576
gen 25577
gen 25578
mp 334 25531 25579
intro 25580
imp 97 317
spec 175 0 2332
spec 25582 1 25583
mp 97 25584 3181
gen 25585
mp 318 25581 25586
intro 25587
= 51 251
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
imp 249 25593
imp 25594 89
= 51 270
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
imp 268 25600
imp 25601 89
= 51 289
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 287 25607
imp 25608 89
imp 25602 25609
imp 262 25610
all 25611
all 25612
imp 25595 89
imp 25613 25614
imp 25615 89
imp 25616 89
imp 25595 25617
imp 25618 89
imp 25619 89
all 25620
imp 25621 89
spec 310 51 2332
s 5661
= 243 25624
imp 25625 89
all 25626
imp 25627 89
* 1 25624
+ 25629 51
= 51 25630
imp 25631 89
all 25632
imp 25633 89
imp 25634 89
imp 25628 25635
imp 25636 89
* 168 51
s 25638
= 7 25639
imp 25640 89
all 25641
imp 25642 89
* 1 25639
+ 25644 5
= 51 25645
imp 25646 89
all 25647
imp 25648 89
imp 25649 89
imp 25643 25650
imp 25651 89
* 281 51
s 25653
= 280 25654
imp 25655 89
all 25656
imp 25657 89
* 1 25654
+ 25659 278
= 51 25660
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
imp 25658 25665
imp 25666 89
imp 25652 25667
imp 262 25668
all 25669
all 25670
imp 25637 89
imp 25671 25672
imp 25673 89
imp 25674 89
imp 25637 25675
imp 25676 89
spec 25620 51 2332
+ 242 0
= 25679 25624
spec 25626 0 2332
= 25679 1
+ 51 51
= 1 25624
= 25624 1
= 1 25683
= 25683 1
+ 51 0
s 25688
= 25689 193
refl 25689
law 25691
subst 25690 25688 51 11556 25692
addS 51 0
law 25694
subst 25687 25689 242 25693 25695
refl 25683
law 25697
subst 25686 25683 242 25696 25698
= 25624 193
refl 25624
law 25701
subst 25700 5661 51 5676 25702
subst 25685 242 25683 25699 25703
subst 25684 25624 25683 25704 25702
+ 25683 0
add0 25683
law 25707
= 25679 3288
refl 25679
law 25710
subst 25709 242 25683 25699 25711
subst 25682 25706 25683 25708 25712
subst 25682 25683 25624 25705 25713
mp 25680 25681 25714
intro 25715
mp 25628 2332 25716
* 0 25624
+ 25718 51
= 51 25719
spec 25632 0 2332
= 1 25719
= 25719 1
+ 0 51
spec 3 51 2332
= 25719 2837
= 25718 1
* 0 25683
spec 49 25683 2332
= 25718 48
refl 25718
law 25731
subst 25730 25624 25683 25704 25732
subst 25727 25728 0 25729 25733
refl 25719
law 25735
subst 25726 25718 0 25734 25736
subst 25723 25724 51 25725 25737
subst 25722 25719 51 25738 25736
mp 25720 25721 25739
intro 25740
mp 25634 25717 25741
intro 25742
mp 25637 2332 25743
mp 25671 2332 19120
mp 25637 25745 25743
intro 25746
mp 25674 25744 25747
intro 25748
mp 25677 25678 25749
intro 25750
mp 25622 25623 25751
intro 25752
mp 312 25588 25753
intro 25754
mp 186 2332 20394
intro 25756
dne 25757
intro 25758
gen 25759
gen 25760
mp 241 25755 25761
intro 25762
imp 3360 89
spec 209 5 22636
mp 204 25765 3267
spec 25367 1 25368
subst 3360 1 5 2332 3369
mp 104 25767 25768
mp 108 2332 25769
intro 25770
mp 25764 25766 25771
intro 25772
gen 25773
gen 25774
mp 237 25763 25775
intro 25776
imp 117 89
= 221 220
* 112 193
= 220 25780
imp 25781 10801
imp 1311 25782
= 25780 221
imp 25784 3327
imp 2350 25785
all 25786
spec 226 5 2332
spec 25787 17 25788
spec 25783 1 25789
imp 25196 445
spec 206 17 2332
spec 25791 5 25792
mp 25778 25793 2332
mp 457 25790 25794
* 112 6
= 1 25796
refl 220
law 25798
subst 25797 220 221 2332 25799
mp 25779 25795 25800
subst 3945 5 17 25801 4270
mp 37 2332 25802
intro 25803
= 25780 220
imp 25805 10799
imp 132 25806
* 127 193
= 25808 221
= 127 5
imp 25809 25810
imp 3207 25811
all 25812
spec 226 17 2332
spec 25813 5 25814
spec 25807 1 25815
mp 117 25816 2332
mp 222 25817 2332
mp 37 2332 25818
intro 25819
mp 25778 25804 25820
intro 25821
dne 25822
intro 25823
gen 25824
gen 25825
gen 25826
mp 230 25777 25827
intro 25828
= 24497 0
= 127 128
= 1 3968
refl 3851
law 25833
subst 25832 3851 112 9476 25834
subst 25831 0 1 10006 25835
subst 15567 113 17 2332 25836
intro 25837
= 25067 0
= 14158 0
imp 25840 191
spec 218 64 2332
spec 25841 1 25842
+ 6499 5
= 25844 1
= 1 25205
mulS 1 5
law 25847
refl 24497
law 25849
subst 25846 24497 25067 25848 25850
subst 25845 24497 0 2332 25851
mp 25839 25843 25852
mp 191 25838 25853
intro 25854
+ 25796 24497
+ 25796 0
= 25856 25857
+ 1 25205
= 25859 3288
= 25205 0
imp 25860 25861
+ 1 25210
= 25863 13
= 25210 5
imp 25864 25865
all 25866
spec 46 24497 2332
spec 25867 0 25868
spec 25862 25796 25869
* 127 168
+ 25871 25205
= 25872 1
* 113 6
* 6893 168
= 25875 1
* 17 6
* 112 168
= 25878 1
+ 25871 0
= 1 25880
add0 25796
law 25882
refl 25857
law 25884
subst 25881 25857 25796 25883 25885
= 1 25871
refl 25796
law 25888
subst 25887 25796 25877 2332 25889
subst 25879 25796 25857 25886 25890
= 25875 2184
refl 25874
law 25893
subst 25892 113 17 2332 25894
subst 25876 25877 25857 25891 25895
+ 9583 112
+ 64 25897
+ 1 25898
= 1 25875
* 3325 3006
+ 5 127
* 25902 9433
= 25903 1
+ 1 64
+ 25905 25897
+ 23578 1
+ 5 14158
= 25907 25908
spec 22 64 2994
spec 25909 25897 25910
* 1 3006
* 112 3006
+ 25912 25913
* 5 9433
* 127 9433
+ 25915 25916
= 25917 1
+ 25905 25913
+ 23578 25916
= 25920 25907
= 25916 1
+ 112 9583
spec 9469 9583 9470
+ 21700 148
* 127 51
+ 25926 146
= 25927 1
+ 112 148
+ 127 146
= 25930 128
refl 25929
law 25932
subst 25931 148 9583 9597 25933
= 25927 9745
spec 53 112 2332
refl 25925
law 25937
subst 25935 21700 112 25936 25938
subst 25928 25929 25923 25934 25939
* 127 313
+ 25926 5952
= 25941 25942
spec 23653 51 23654
spec 25943 5 25944
subst 25922 25925 25923 25940 25945
subst 25922 25923 25897 25924 25946
refl 25919
law 25948
subst 25921 25913 25897 25947 25949
+ 1 25916
= 25917 25951
= 25915 1
+ 52 64
+ 5868 6499
+ 1 6499
= 25955 25956
refl 25954
law 25958
subst 25957 52 1 5872 25959
spec 5878 5 5880
subst 25953 25954 25905 25960 25961
refl 25914
law 25963
subst 25952 25912 25905 25962 25964
subst 25918 25919 25906 25950 25965
* 25902 1
+ 59 5952
= 25967 25968
spec 79 112 5890
spec 25969 3006 25970
subst 25904 25914 25906 25966 25971
subst 25904 25906 25899 25911 25972
* 3325 6
* 25902 168
= 25975 25967
refl 25974
law 25977
subst 25976 6 3006 23343 25978
spec 9469 1 9470
subst 25892 113 3325 25980 25894
subst 25876 25974 25901 25979 25981
subst 25876 25901 25899 25973 25982
subst 25900 25874 25899 25983 25894
+ 25897 25905
+ 9588 127
+ 25986 23578
= 25987 1
+ 64 112
+ 1 25989
+ 9583 25990
+ 6499 127
+ 5 25992
+ 9588 25993
= 25994 1
+ 9583 25989
+ 1 25996
+ 9588 25992
+ 5 25998
= 25999 8
+ 9588 14158
+ 6499 9589
= 26001 26002
spec 23759 64 23760
spec 26003 112 26004
refl 25997
law 26006
subst 26000 25996 25898 26005 26007
spec 23759 1 23760
spec 22789 25989 26009
subst 25995 25997 25899 26008 26010
+ 112 25905
+ 9583 26012
+ 127 23578
+ 9588 26014
= 26015 9589
= 26014 1
+ 112 64
+ 1 26018
+ 127 6499
+ 5 26020
= 26021 8
spec 9469 64 9470
refl 26019
law 26024
subst 26022 26018 25989 26023 26025
spec 21390 64 21391
subst 26017 26019 25990 26026 26027
refl 26013
law 26029
subst 26016 26012 25990 26028 26030
+ 25986 1
+ 9588 128
= 26032 26033
+ 13442 5
+ 26035 1
= 26036 23755
all 26037
spec 23 9583 2332
spec 26038 112 26039
spec 26034 25905 26040
subst 25988 26013 25991 26031 26041
subst 25988 25991 25899 26011 26042
+ 25897 24497
+ 25986 25205
= 26045 26032
= 25205 1
= 25205 59
subst 26048 6 3006 23343 25850
subst 26047 25912 25905 25962 26049
refl 26044
law 26051
subst 26046 24497 25905 26050 26052
= 25872 25859
= 25871 1
= 25871 5952
subst 26056 6 3006 23343 25889
subst 26055 25913 25897 25947 26057
refl 25856
law 26059
subst 26054 25796 25897 26058 26060
subst 25873 26044 25985 26053 26061
subst 25873 25985 25899 26043 26062
subst 25873 25899 25874 25984 26063
subst 25873 25874 25857 25896 26064
mp 25858 25870 26065
mp 25830 25855 26066
mp 10799 2332 26067
intro 26068
gen 26069
mp 116 2332 26070
intro 26071
dne 26072
intro 26073
intro 26074
gen 26075
gen 26076
gen 26077
mp 227 25829 26078
intro 26079
+ 5 193
= 26081 0
= 193 0
imp 26082 26083
imp 217 26084
all 26085
= 3288 0
imp 26087 1648
ind 217
mp 26088 26089 3309
= 9 0
nz 8
law 26092
s 18
= 26094 1
+ 17 6
= 1 26096
addS 5 1
law 26098
refl 26081
law 26100
subst 26097 26081 9 26099 26101
subst 26095 26081 0 2332 26102
mp 26091 26093 26103
intro 26104
dne 26105
intro 26106
intro 26107
gen 26108
mp 26086 26090 26109
gen 26110
mp 219 26080 26111
intro 26112
spec 18051 1 18052
mp 108 26114 2332
mp 187 26115 2332
mp 186 15185 26116
mp 204 26117 2332
mp 11680 15173 26118
intro 26119
dne 26120
intro 26121
intro 26122
gen 26123
gen 26124
mp 215 26113 26125
intro 26126
spec 1303 1 2332
= 10867 1
= 1 133
refl 135
law 26131
subst 26130 135 17 2332 26132
subst 3047 17 135 26133 3179
= 10867 128
+ 51 3325
+ 112 193
+ 127 6
= 1 26138
= 26138 1
+ 112 313
+ 127 3006
= 26142 1
+ 51 113
+ 51 6893
= 26145 313
refl 26144
law 26147
subst 26146 113 3325 25980 26148
= 3005 3009
spec 21381 51 21382
spec 26150 1 26151
subst 26143 26144 26136 26149 26152
= 26138 128
refl 26137
law 26155
subst 26154 193 313 23367 26156
subst 26140 26141 26136 26153 26157
subst 26139 26137 26136 26158 26156
+ 9462 1
+ 2975 5
= 26161 1
+ 2975 1
= 26163 3009
spec 5601 112 5602
spec 26164 1 26165
subst 26162 26144 26136 26149 26166
= 10867 13
refl 740
law 26169
subst 26168 380 9462 9486 26170
subst 26129 26160 26136 26167 26171
subst 26129 26136 26137 26159 26172
subst 26135 193 5 24051 26173
subst 26129 135 17 26134 26174
mp 1264 26128 26175
intro 26176
mp 1305 2332 26177
intro 26178
gen 26179
mp 196 10019 26180
intro 26181
dne 26182
mp 1267 2332 26183
intro 26184
= 112 113
= 1 3851
refl 4261
law 26188
subst 26187 4261 17 9446 26189
subst 26186 0 1 10006 26190
subst 2882 25 5 2332 26191
mp 37 2332 26192
intro 26193
dne 26194
mp 1267 2332 26195
intro 26196
mp 192 26185 26197
intro 26198
dne 26199
mp 1267 2332 26200
intro 26201
gen 26202
mp 107 2332 26203
intro 26204
dne 26205
intro 26206
intro 26207
gen 26208
gen 26209
mp 211 26127 26210
intro 26211
imp 238 10695
all 26213
imp 206 26214
all 26215
imp 97 89
imp 26217 9942
all 26218
ind 206
mp 97 2332 3181
intro 26221
dne 26222
intro 26223
gen 26224
mp 26219 26220 26225
spec 175 1 2332
spec 174 17 26227
spec 25791 1 2332
= 637 6
imp 26230 89
all 26231
imp 26232 89
imp 710 26233
spec 175 17 2332
spec 26234 1 26235
mp 121 26236 2332
subst 10807 193 5 24051 26237
mp 1267 2332 26238
intro 26239
mp 369 26229 26240
mp 361 26228 26241
subst 25192 193 5 24051 26242
mp 9830 2332 26243
intro 26244
gen 26245
mp 196 10019 26246
intro 26247
dne 26248
mp 10695 2332 26249
intro 26250
spec 97 6 2332
subst 10761 0 1 10006 26252
mp 10695 2332 26253
intro 26254
mp 192 26251 26255
intro 26256
dne 26257
intro 26258
gen 26259
intro 26260
gen 26261
mp 26216 26226 26262
mp 207 26212 26263
intro 26264
imp 26083 89
= 6 193
imp 26267 89
all 26268
imp 26269 89
imp 26266 26270
imp 198 26271
all 26272
imp 1648 89
= 0 193
imp 26275 89
all 26276
imp 26277 89
imp 26274 26278
ind 198
mp 1648 2332 3308
intro 26281
dne 26282
intro 26283
mp 26279 26280 26284
= 193 193
spec 26268 1 2332
refl 193
law 26288
mp 26286 26287 26289
intro 26290
intro 26291
intro 26292
gen 26293
mp 26273 26285 26294
mp 199 26265 26295
intro 26296
spec 110 1 2332
spec 109 5 26298
subst 3945 5 1 2332 4270
mp 3360 26299 26300
mp 204 15186 26301
mp 11680 15173 26302
intro 26303
intro 26304
gen 26305
gen 26306
mp 190 26297 26307
intro 26308
nz 1
law 26310
= 26081 3296
+ 1 6
= 26313 3288
= 6 0
imp 26314 26315
+ 1 168
= 26317 13
= 168 5
imp 26318 26319
all 26320
spec 46 193 2332
spec 26321 0 26322
spec 26316 5 26323
= 26096 1
= 1 4261
refl 3296
law 26327
subst 26326 3296 5 11968 26328
subst 23313 5 3296 26329 2332
+ 17 3006
= 26331 1
+ 17 313
= 26333 23322
spec 21227 51 21228
spec 26334 1 26335
subst 26332 2978 23310 23320 26336
= 26096 25
subst 26338 193 313 23367 26101
subst 26325 2977 23310 26337 26339
subst 26325 23310 7 23348 26340
subst 26325 7 3296 26330 26341
mp 26312 26324 26342
mp 26083 26311 26343
mp 89 2332 26344
intro 26345
gen 26346
mp 179 2332 26347
intro 26348
dne 26349
intro 26350
gen 26351
mp 182 26309 26352
intro 26353
spec 25475 1 2332
+ 380 5
= 26356 193
subst 3334 25 5 2332 3346
subst 3945 5 25 26358 4270
= 26356 1
+ 51 42
s 25
s 135
= 1 26363
= 26363 1
+ 42 51
+ 5 112
+ 26367 51
= 26368 1
+ 1 9433
spec 2979 17 2981
+ 1 4291
+ 5 4378
= 26373 8
refl 26372
law 26375
subst 26374 4291 9433 9440 26376
+ 26367 1
= 26378 21225
spec 22 17 2994
spec 26379 51 26380
subst 26369 26372 26370 26377 26381
subst 26369 26370 26361 26371 26382
s 42
= 1 26368
+ 42 0
s 26386
+ 26367 0
s 26388
= 26389 193
add0 42
law 26391
refl 26387
law 26393
subst 26390 26386 42 26392 26394
addS 42 0
law 26396
subst 26369 26387 26384 26395 26397
refl 26366
law 26399
subst 26385 26366 26384 26398 26400
= 26363 193
spec 9438 1 9439
refl 26362
law 26404
subst 26402 25 42 26403 26405
subst 26365 26384 26366 26401 26406
subst 26365 26366 26361 26383 26407
subst 26364 26362 26361 26408 26405
+ 9462 5
= 26410 1
+ 51 135
= 26412 313
refl 23322
law 26414
subst 26413 25 42 26403 26415
= 26160 26144
spec 5601 17 5602
spec 26417 1 26418
subst 26411 23322 26361 26416 26419
= 26356 13
refl 169
law 26422
subst 26421 168 9433 9456 26423
subst 26360 23321 26361 26420 26424
subst 26360 26361 26362 26409 26425
subst 26357 25 5 26359 26426
mp 170 26355 26427
intro 26428
mp 25477 2332 26429
intro 26430
gen 26431
mp 107 2332 26432
intro 26433
dne 26434
intro 26435
gen 26436
gen 26437
mp 176 26354 26438
intro 26439
spec 130 1 2332
+ 113 5
= 26442 18
= 12849 113
= 6893 112
imp 26444 26445
= 18590 8
= 18589 5
imp 26447 26448
all 26449
spec 40 113 2332
spec 26450 17 26451
spec 26446 5 26452
+ 6893 17
= 26454 1
+ 1 26367
+ 133 5
= 1 26457
= 26457 1
+ 17 127
+ 26460 5
= 26461 1
+ 5 3325
spec 32 112 21243
+ 17 6893
= 26465 25
refl 21225
law 26467
subst 26466 113 3325 25980 26468
+ 26460 1
+ 17 128
= 26470 26471
spec 20939 112 20940
spec 26472 1 26473
subst 26462 21225 26463 26469 26474
subst 26462 26463 26456 26464 26475
= 26457 13
spec 9469 5 9470
refl 159
law 26479
subst 26477 135 26367 26478 26480
subst 26459 26378 26456 26476 26481
subst 26458 159 26456 26482 26480
+ 3325 5
+ 25902 17
= 26485 1
+ 1 135
+ 5 133
= 26488 8
refl 26487
law 26490
subst 26489 135 26367 26478 26491
+ 25902 1
= 26493 21389
spec 22 112 2994
spec 26494 5 26495
subst 26486 26487 26456 26492 26496
= 26454 42
refl 26442
law 26499
subst 26498 113 3325 25980 26500
subst 26455 26484 26456 26497 26501
subst 26455 26456 159 26483 26502
subst 26455 159 18 2332 26503
mp 26443 26453 26504
mp 114 26441 26505
intro 26506
mp 132 2332 26507
intro 26508
gen 26509
mp 162 2332 26510
intro 26511
dne 26512
intro 26513
gen 26514
gen 26515
gen 26516
mp 167 26440 26517
intro 26518
= 9675 146
imp 26520 89
all 26521
imp 26522 89
= 9687 9517
imp 26524 89
all 26525
imp 26526 89
+ 9583 5952
+ 9517 26528
= 26529 146
spec 26525 26528 2332
+ 9588 64
+ 9535 26532
= 26533 1636
= 1 20840
refl 553
law 26536
subst 26535 553 127 2332 26537
subst 16685 127 553 26538 16797
* 20840 5
+ 9588 26540
+ 9535 26541
* 20840 1
= 26542 26543
= 1 6893
refl 113
law 26546
subst 26545 113 17 2332 26547
subst 3047 17 113 26548 3179
= 26542 1
+ 9583 13442
+ 5775 26551
+ 64 26552
* 553 113
* 20840 6893
= 1 26555
= 26555 1
* 2382 3325
* 2490 25902
= 26559 1
+ 64 9583
+ 5775 13442
+ 26561 26562
+ 6499 9588
+ 1543 13457
+ 26564 26565
= 26566 1
+ 9583 26562
+ 64 26568
+ 9588 26565
+ 6499 26570
= 26571 14158
+ 9588 5807
+ 1543 9589
= 26573 26574
spec 23759 5775 23760
spec 26575 13442 26576
refl 26569
law 26578
subst 26572 26568 26552 26577 26579
+ 26564 1
= 26581 26002
spec 15014 9583 15015
spec 26582 26562 26583
subst 26567 26569 26553 26580 26584
* 5 3325
* 446 3325
+ 26586 26587
* 17 25902
* 590 25902
+ 26589 26590
= 26591 1
+ 26561 26587
+ 26564 26590
= 26594 26581
= 26590 1
+ 5906 9517
+ 4626 9535
= 26598 1
+ 5775 9517
+ 1543 9535
= 26601 5807
refl 26600
law 26603
subst 26602 9517 13442 13932 26604
+ 1 9535
= 26598 26606
refl 26597
law 26608
subst 26607 5906 5775 5913 26609
subst 26599 26600 26562 26605 26610
* 590 8
+ 4626 5626
= 26612 26613
spec 5649 1 5650
spec 26614 112 26615
subst 26596 26597 26562 26611 26616
refl 26593
law 26618
subst 26595 26587 26562 26617 26619
+ 1 26590
= 26591 26621
= 26589 1
+ 59 9583
+ 69 9588
= 26625 9590
refl 26624
law 26627
subst 26626 59 64 14168 26628
spec 72 112 14570
subst 26623 26624 26561 26629 26630
refl 26588
law 26632
subst 26622 26586 26561 26631 26633
subst 26592 26593 26563 26620 26634
* 2490 1
+ 70 5626
= 26636 26637
spec 14201 446 14202
spec 26638 3325 26639
subst 26560 26588 26563 26635 26640
subst 26560 26563 26553 26585 26641
* 2382 113
* 2490 6893
= 26644 26636
refl 26643
law 26646
subst 26645 113 3325 25980 26647
* 1 6893
= 26555 26649
spec 5334 5 5335
refl 26554
law 26652
subst 26650 553 2382 26651 26653
subst 26557 26643 26558 26648 26654
subst 26557 26558 26553 26642 26655
subst 26556 26554 26553 26656 26653
+ 5775 9583
+ 64 26658
+ 13442 26659
+ 1543 9588
+ 6499 26661
+ 13457 26662
= 26663 1
+ 13442 26658
+ 64 26665
+ 13457 26661
+ 6499 26667
= 26668 14158
= 26667 1
+ 13442 9583
+ 5775 26671
+ 13457 9588
+ 1543 26673
= 26674 5807
+ 13457 1
+ 1 13457
= 26676 26677
spec 15 13442 2332
spec 26678 9583 26679
refl 26672
law 26681
subst 26675 26671 26551 26680 26682
+ 13457 5807
+ 1543 26676
= 26684 26685
+ 6491 8
+ 6491 1
+ 5 26688
= 26687 26689
all 26690
spec 34 13442 2332
spec 26691 5775 26692
spec 26686 9583 26693
subst 26670 26672 26552 26683 26694
refl 26666
law 26696
subst 26669 26665 26552 26695 26697
+ 13457 14158
+ 6499 26676
= 26699 26700
spec 26691 64 26692
spec 26701 26658 26702
subst 26664 26666 26553 26698 26703
* 553 1
+ 9583 26705
+ 13442 26706
+ 13457 26541
= 26708 26676
= 26541 1
+ 64 5775
+ 9583 26711
+ 6499 1543
+ 9588 26713
= 26714 1
+ 9583 5775
+ 64 26716
+ 9588 1543
+ 6499 26718
= 26719 14158
spec 9591 5775 9592
refl 26717
law 26722
subst 26720 26716 26658 26721 26723
spec 26003 5775 26004
subst 26715 26717 26659 26724 26725
= 26541 9589
= 26540 1
* 2382 1
* 2490 5
= 26730 1
+ 59 5906
+ 69 4626
= 26733 1
+ 64 5906
+ 6499 4626
= 26736 14158
refl 26735
law 26738
subst 26737 5906 5775 5913 26739
= 26733 5917
refl 26732
law 26742
subst 26741 59 64 14168 26743
subst 26734 26735 26711 26740 26744
spec 26638 1 26639
subst 26731 26732 26711 26745 26746
= 26540 64
refl 26705
law 26749
subst 26748 553 2382 26651 26750
subst 26728 26729 26711 26747 26751
refl 26706
law 26753
subst 26727 26705 26711 26752 26754
subst 26710 26712 26659 26726 26755
refl 26707
law 26757
subst 26709 26706 26659 26756 26758
+ 1 26541
= 26542 26760
+ 9517 26706
refl 26762
law 26763
subst 26761 9517 13442 13932 26764
subst 26550 26707 26660 26759 26765
subst 26550 26660 26553 26704 26766
subst 26550 26553 26554 26657 26767
subst 26544 113 17 26549 26768
subst 26534 553 127 26539 26769
mp 26530 26531 26770
intro 26771
mp 26527 2332 26772
intro 26773
gen 26774
mp 116 2332 26775
intro 26776
dne 26777
mp 26523 2332 26778
intro 26779
gen 26780
mp 131 2332 26781
intro 26782
dne 26783
intro 26784
intro 26785
gen 26786
gen 26787
gen 26788
gen 26789
mp 158 26519 26790
intro 26791
+ 1177 1
= 26793 133
imp 26794 89
all 26795
imp 26796 89
+ 10397 1
= 26798 1177
imp 26799 89
all 26800
imp 26801 89
+ 1177 8
= 26803 133
spec 26800 8 2332
+ 10397 18
= 26806 3325
+ 20840 1
= 26806 26808
= 26806 1
+ 112 446
+ 5 26811
+ 1 26812
+ 553 113
+ 20840 6893
= 1 26815
= 26815 1
+ 2382 3325
+ 2490 25902
= 26819 1
+ 1 26811
+ 5 26821
spec 32 26811 21243
+ 446 3325
+ 5 26824
+ 590 25902
+ 17 26826
= 26827 25
= 26826 1
+ 1 1177
+ 5 10397
= 26831 8
spec 5334 112 5335
refl 26830
law 26834
subst 26832 1177 26811 26833 26835
spec 5392 1 5393
spec 3020 112 26837
subst 26829 26830 26821 26836 26838
refl 26825
law 26840
subst 26828 26824 26821 26839 26841
+ 2490 1
+ 17 1030
= 26843 26844
spec 20939 446 20940
spec 26845 3325 26846
subst 26820 26825 26822 26842 26847
subst 26820 26822 26813 26823 26848
+ 2382 113
+ 2490 6893
= 26851 26843
refl 26850
law 26853
subst 26852 113 3325 25980 26854
+ 1 6893
= 26815 26856
refl 26814
law 26858
subst 26857 553 2382 26651 26859
subst 26817 26850 26818 26855 26860
subst 26817 26818 26813 26849 26861
subst 26816 26814 26813 26862 26859
+ 26811 13
+ 127 590
+ 26865 20987
= 26866 1
+ 1 2382
+ 112 26868
+ 5 2490
+ 127 26870
= 26871 1
+ 112 2382
+ 1 26873
+ 127 2490
+ 5 26875
= 26876 8
+ 127 25
= 26878 26471
spec 21381 5 21382
spec 26879 446 26880
refl 26874
law 26882
subst 26877 26873 26812 26881 26883
spec 21390 2382 21391
subst 26872 26874 26813 26884 26885
+ 446 13
+ 112 26887
+ 590 20987
+ 127 26889
= 26890 128
= 26889 1
+ 1 553
+ 5 20840
= 26894 8
refl 26893
law 26896
subst 26895 553 2382 26651 26897
spec 3020 5 26837
subst 26892 26893 26868 26898 26899
refl 26888
law 26901
subst 26891 26887 26868 26900 26902
+ 26865 1
+ 127 1030
= 26904 26905
+ 553 1
= 26907 21379
all 26908
spec 23 112 2332
spec 26909 446 26910
spec 26906 13 26911
subst 26867 26888 26869 26903 26912
subst 26867 26869 26813 26886 26913
+ 26811 8
+ 26865 18
= 26916 26904
refl 26915
law 26918
subst 26917 8 13 21185 26919
+ 1 18
= 26806 26921
refl 26803
law 26923
subst 26922 1177 26811 26833 26924
subst 26810 26915 26864 26920 26925
subst 26810 26864 26813 26914 26926
subst 26810 26813 26814 26863 26927
subst 26809 113 17 26549 26928
subst 26807 553 127 26539 26929
mp 26804 26805 26930
intro 26931
mp 26802 2332 26932
intro 26933
gen 26934
mp 116 2332 26935
intro 26936
dne 26937
mp 26797 2332 26938
intro 26939
gen 26940
mp 131 2332 26941
intro 26942
dne 26943
intro 26944
intro 26945
gen 26946
gen 26947
gen 26948
gen 26949
mp 145 26792 26950
intro 26951
= 12850 17
spec 25390 8 2332
+ 446 18
= 26955 1
= 26955 13
= 1 18589
subst 26958 6893 112 2332 18710
subst 10290 112 6893 26959 10292
+ 1 25902
+ 18589 5
= 1 26962
= 26962 1
+ 18874 5
= 26965 1
+ 5 2794
spec 32 127 21243
+ 17 553
= 26969 25
refl 21389
law 26971
subst 26970 128 2794 2799 26972
+ 18874 1
+ 17 2391
= 26974 26975
spec 20939 127 20940
spec 26976 1 26977
subst 26966 21389 26967 26973 26978
subst 26966 26967 26961 26968 26979
= 26962 13
spec 2797 5 2798
refl 12849
law 26983
subst 26981 6893 25902 26982 26984
subst 26964 26493 26961 26980 26985
subst 26963 12849 26961 26986 26984
+ 127 13
+ 446 20987
= 26989 1
+ 5 18589
= 26991 8
refl 26856
law 26993
subst 26992 6893 25902 26982 26994
spec 3021 1 3022
spec 21380 5 26996
subst 26990 26856 26961 26995 26997
= 26955 2391
refl 12850
law 27000
subst 26999 8 13 21185 27001
subst 26956 26988 26961 26998 27002
subst 26956 26961 12849 26987 27003
subst 26957 6893 112 26960 27004
subst 26956 113 17 26549 27005
mp 26953 26954 27006
intro 27007
mp 25392 2332 27008
intro 27009
gen 27010
mp 116 2332 27011
intro 27012
dne 27013
mp 2350 2332 27014
intro 27015
gen 27016
mp 116 2332 27017
intro 27018
dne 27019
intro 27020
intro 27021
gen 27022
gen 27023
gen 27024
mp 126 26952 27025
intro 27026
spec 106 0 2332
= 4261 1
subst 27029 5 1 2332 11968
mp 3297 27028 27030
intro 27031
intro 27032
gen 27033
gen 27034
mp 111 27027 27035
intro 27036
= 2837 193
spec 100 51 2332
= 1 6
subst 27040 193 313 23367 26289
subst 23355 313 193 27041 3028
mp 27038 27039 27042
intro 27043
gen 27044
mp 103 27037 27045
intro 27046
spec 95 1 2332
spec 3 1 2332
mp 3 27048 27049
intro 27050
gen 27051
mp 98 27047 27052
intro 27053
= 3288 1
spec 90 0 2332
mp 27055 27056 3303
intro 27057
gen 27058
mp 93 27054 27059
intro 27060
* 69 193
* 17 221
= 27062 27063
imp 84 27064
all 27065
* 5 9466
= 1700 27067
ind 84
* 69 0
= 27070 1
* 5 0
* 17 0
= 27073 70
= 1 27072
mul0 1
law 27076
refl 9466
law 27078
subst 27075 9466 0 27077 27079
refl 27072
law 27081
subst 27074 0 9466 27080 27082
= 1 27073
mul0 5
law 27085
subst 27084 27072 0 27086 27082
subst 6381 27072 27067 27083 27087
mul0 59
law 27089
subst 27071 0 27067 27088 27090
mp 27068 27069 27091
* 430 6
= 27093 1
+ 82 69
* 430 5
+ 27096 430
= 27097 1
+ 83 69
+ 23974 430
= 27100 1
+ 59 5
* 17 27102
+ 69 17
* 112 27104
= 27105 335
= 1 25877
mulS 5 1
law 27108
refl 221
law 27110
subst 27107 221 27102 27109 27111
refl 27103
law 27113
subst 27106 27102 221 27112 27114
= 1 27105
+ 69 1
* 112 27117
+ 23974 335
= 27118 27119
spec 21713 59 21714
spec 27120 5 27121
subst 27116 27103 27099 27122 27114
subst 27101 27103 27063 27115 27123
= 27097 23123
refl 27095
law 27126
subst 27125 82 83 2332 27127
subst 27098 27099 27063 27124 27128
mulS 69 1
law 27130
subst 27094 27095 27063 27129 27131
intro 27132
gen 27133
mp 27066 27092 27134
gen 27135
gen 27136
mp 87 27061 27137
intro 27138
* 3234 5
= 27140 1
* 1 18
* 5 3234
= 27143 1
+ 6902 64
+ 9583 6499
= 27146 1
+ 70 64
+ 148 6499
+ 148 1
= 27149 27150
spec 66 1 2332
spec 65 5 27152
refl 27148
law 27154
subst 27151 64 59 27153 27155
= 27146 25956
spec 65 17 27152
refl 27145
law 27159
subst 27157 6902 70 27158 27160
subst 27147 27148 77 27156 27161
* 5 113
+ 9583 59
= 27163 27164
spec 73 17 5879
spec 27165 5 27166
subst 27144 27145 77 27162 27167
* 3234 1
* 1 3234
= 27169 27170
spec 66 18 2332
spec 27171 1 27172
subst 27141 27142 77 27168 27173
gen 27174
gen 27175
gen 27176
mp 81 27139 27177
intro 27178
* 17 26081
+ 69 220
= 27180 27181
imp 72 27182
all 27183
* 5 3288
+ 59 27072
= 27185 27186
ind 72
* 17 3296
= 27189 1
= 69 1
+ 59 0
+ 69 0
= 27193 27117
refl 27192
law 27195
subst 27194 0 27072 27087 27196
= 1 27193
add0 59
law 27199
subst 27198 27192 59 27200 27196
subst 27191 27192 27186 27197 27201
= 27189 70
refl 27185
law 27204
subst 27203 3288 1 3303 27205
subst 27190 59 27186 27202 27206
mp 27187 27188 27207
* 112 26096
= 27209 1
* 17 9
* 112 26094
= 27212 1
+ 68 17
* 112 18
+ 27215 112
= 27216 1
+ 71 17
+ 430 148
+ 27219 112
= 27220 1
+ 70 17
+ 69 27222
+ 148 112
+ 430 27224
= 27225 6203
mulS 17 1
law 27227
subst 25797 220 27222 27228 25799
refl 27223
law 27230
subst 27226 27222 220 27229 27231
+ 27219 1
+ 430 27150
= 27233 27234
+ 16504 5
+ 27236 1
+ 16504 8
= 27237 27238
all 27239
spec 23 69 2332
spec 27240 70 27241
spec 27235 17 27242
subst 27221 27223 27181 27232 27243
= 27216 3325
refl 27214
law 27246
subst 27245 68 71 2332 27247
subst 27217 27218 27181 27244 27248
mulS 17 8
law 27250
subst 27213 27214 27181 27249 27251
= 27209 335
refl 27180
law 27254
subst 27253 26081 9 26099 27255
subst 27210 27211 27181 27252 27256
intro 27257
gen 27258
mp 27184 27208 27259
gen 27260
gen 27261
mp 75 27179 27262
intro 27263
= 221 24833
imp 65 27265
all 27266
= 9466 48
ind 65
= 27072 1
* 0 5
= 1 27271
spec 49 1 2332
refl 48
law 27274
subst 27272 48 0 27273 27275
subst 27270 0 48 27276 27077
mp 27268 27269 27277
= 25877 1
= 27104 1
+ 64 5
= 1 18067
spec 62 1 2332
spec 61 5 27283
refl 24833
law 27285
subst 27282 24833 27281 27284 27286
= 27104 42
refl 27102
law 27289
subst 27288 59 64 2332 27290
subst 27280 27281 24833 27287 27291
subst 27279 27102 24833 27292 27109
intro 27293
gen 27294
mp 27267 27278 27295
gen 27296
mp 67 27264 27297
intro 27298
* 6 193
+ 221 193
= 27300 27301
imp 61 27302
all 27303
+ 9466 0
= 24956 27305
ind 61
= 24960 1
+ 27072 0
= 1 27309
add0 9466
law 27311
refl 27305
law 27313
subst 27310 27305 9466 27312 27314
subst 6381 9466 27305 27315 27080
subst 27308 0 27305 27316 24964
mp 27306 27307 27317
* 168 6
= 27319 1
+ 278 168
= 27321 1
+ 60 6
+ 69 5
+ 27324 168
= 27325 1
+ 60 5
s 27327
+ 27324 17
s 27329
= 27330 1
+ 27102 1
s 27332
+ 27104 5
s 27334
= 27335 1
+ 27102 193
+ 27104 6
= 27338 26313
refl 27337
law 27340
subst 27339 27102 221 27112 27341
= 1 27338
addS 27102 1
law 27344
subst 27343 27337 27333 27345 27341
subst 27336 27337 27301 27342 27346
= 27330 193
+ 27324 1
+ 27117 5
= 27349 27350
+ 523 1
+ 6203 5
= 27352 27353
all 27354
spec 29 59 2332
spec 27355 1 27356
spec 27351 5 27357
refl 27328
law 27359
subst 27348 27327 27332 27358 27360
subst 27331 27333 27301 27347 27361
addS 60 5
law 27363
subst 27326 27328 27301 27362 27364
= 27321 26317
subst 27366 58 60 2332 25080
subst 27322 27323 27301 27365 27367
mulS 6 1
law 27369
subst 27320 25078 27301 27368 27370
intro 27371
gen 27372
mp 27304 27318 27373
gen 27374
mp 63 27299 27375
intro 27376
* 51 193
= 27378 193
imp 56 27379
all 27380
* 51 0
= 27382 0
ind 56
mul0 51
law 27385
mp 27383 27384 27386
* 51 6
= 27388 1
+ 55 51
+ 244 51
= 27391 1
+ 55 0
s 27393
+ 244 0
s 27395
= 27396 1
s 55
= 245 193
refl 27398
law 27400
subst 27399 55 1 2332 27401
= 27396 193
add0 55
law 27404
refl 27394
law 27406
subst 27403 27393 55 27405 27407
subst 27397 27398 193 27402 27408
addS 55 0
law 27410
subst 27392 27394 193 27409 27411
mulS 51 1
law 27413
subst 27389 27390 193 27412 27414
intro 27415
gen 27416
mp 27381 27387 27417
mp 57 27377 27418
intro 27419
= 5868 1
+ 9466 1
+ 27072 5
= 27423 1
= 27423 13
refl 27422
law 27426
subst 27425 9466 0 27077 27427
subst 27424 2 1 27049 27428
mulS 1 0
law 27430
subst 27421 27422 1 27429 27431
gen 27432
mp 54 27420 27433
intro 27434
* 0 193
= 27436 0
imp 49 27437
all 27438
* 0 0
= 27440 0
ind 49
mul0 0
law 27443
mp 27441 27442 27444
* 0 6
= 27446 1
+ 48 0
+ 27271 0
= 27449 1
add0 48
law 27451
subst 27450 48 0 2332 27452
mulS 0 1
law 27454
subst 27447 27448 0 27453 27455
intro 27456
gen 27457
mp 27439 27445 27458
mp 50 27435 27459
intro 27460
= 113 25
imp 27462 10799
= 128 8
imp 27464 25810
all 27465
spec 40 17 2332
spec 27466 5 27467
spec 27463 1 27468
= 26367 1
spec 14 5 3027
subst 27470 13 8 27471 2332
subst 3233 42 8 27472 26403
mp 36 27469 27473
intro 27474
gen 27475
gen 27476
gen 27477
mp 47 27461 27478
intro 27479
+ 17 193
= 27481 26081
imp 27482 37
imp 38 27483
all 27484
= 3296 3288
imp 27486 104
ind 38
subst 27029 3288 1 3303 2332
subst 3359 3296 1 27489 26329
intro 27490
mp 27487 27488 27491
= 26362 9
inj 25 8
law 27494
+ 112 6
= 27496 1
subst 27497 26081 9 26099 2332
= 1 27496
addS 17 1
law 27500
refl 27481
law 27502
subst 27499 27481 26362 27501 27503
subst 26365 27481 9 27498 27504
mp 27493 27495 27505
mp 36 2332 27506
intro 27507
intro 27508
gen 27509
mp 27485 27492 27510
gen 27511
gen 27512
mp 41 27480 27513
intro 27514
+ 112 18
= 27516 1
+ 3234 5
= 27518 1
+ 20987 1
+ 17 112
+ 27521 1
= 27522 21575
spec 20939 17 20940
spec 27523 1 27524
= 27518 13
spec 9438 5 9439
refl 19
law 27528
subst 27526 18 20987 27527 27529
subst 27519 27520 31 27525 27530
= 1 27518
+ 3234 1
= 27533 21574
spec 12852 5 12853
spec 27534 1 27535
subst 27532 19 20 27536 27529
subst 27517 19 31 27531 27537
gen 27538
gen 27539
gen 27540
mp 35 27515 27541
intro 27542
+ 17 13
+ 135 17
= 1 27545
spec 12852 1 12853
spec 20938 5 27547
refl 26
law 27549
subst 27546 26 27544 27548 27550
= 27516 113
refl 20
law 27553
subst 27552 8 13 21185 27554
subst 27517 27544 26 27551 27555
subst 27519 20 26 27556 27536
gen 27557
gen 27558
gen 27559
mp 30 27543 27560
intro 27561
+ 18 193
+ 17 26081
= 27563 27564
imp 21 27565
all 27566
+ 8 0
+ 5 3288
= 27568 27569
ind 21
+ 18 0
= 27572 1
= 1 3296
refl 3288
law 27575
subst 27574 3288 1 3303 27576
subst 3324 1 3288 27577 11560
add0 8
law 27579
subst 27573 8 27569 27578 27580
mp 27570 27571 27581
+ 3234 6
= 27583 1
s 19
s 27518
= 27586 1
s 20
s 27516
= 27589 1
+ 17 9
+ 112 26094
= 27592 113
refl 27591
law 27594
subst 27593 9 26081 26102 27595
= 1 27592
addS 17 8
law 27598
subst 27597 27591 27588 27599 27595
subst 27590 27591 27564 27596 27600
= 27586 193
refl 27585
law 27603
subst 27602 19 20 2332 27604
subst 27587 27588 27564 27601 27605
addS 18 1
law 27607
subst 27584 27585 27564 27606 27608
intro 27609
gen 27610
mp 27567 27582 27611
gen 27612
gen 27613
mp 24 27562 27614
intro 27615
= 26081 23305
imp 14 27617
all 27618
= 3288 2
ind 14
= 1 15902
refl 2
law 27623
subst 27622 2 1 27049 27624
subst 3297 1 2 27625 3303
mp 27620 27621 27626
s 13
= 1 23308
spec 11 1 2332
spec 10 5 27630
subst 27629 23305 27628 27631 23369
= 26094 193
refl 9
law 27634
subst 27633 8 13 2332 27635
subst 26095 27628 23305 27632 27636
subst 26325 9 23305 27637 26099
intro 27638
gen 27639
mp 27619 27627 27640
gen 27641
mp 16 27616 27642
intro 27643
+ 6 193
s 26081
= 27645 27646
imp 10 27647
all 27648
+ 193 0
= 27650 23356
ind 10
+ 6 0
= 27653 1
subst 26267 1 3288 27577 26289
add0 193
law 27656
subst 27654 193 23356 27655 27657
mp 27651 27652 27658
+ 168 6
= 27660 1
s 7
s 23311
= 27663 1
s 9
s 26094
= 27666 193
refl 27665
law 27668
subst 27667 9 26081 26102 27669
= 27663 193
refl 27662
law 27672
subst 27671 7 9 2332 27673
subst 27664 27665 27646 27670 27674
addS 6 1
law 27676
subst 27661 27662 27646 27675 27677
intro 27678
gen 27679
mp 27649 27659 27680
gen 27681
mp 12 27644 27682
intro 27683
+ 0 193
= 27685 193
imp 3 27686
all 27687
+ 0 0
= 27689 0
ind 3
mp 27690 27691 11623
+ 0 6
= 27693 1
s 2
s 15902
= 27696 193
refl 27695
law 27698
subst 27697 2 1 2332 27699
addS 0 1
law 27701
subst 27694 27695 193 27700 27702
intro 27703
gen 27704
mp 27688 27692 27705
mp 4 27684 27706"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 2 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n3) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n3) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n2 + n5) = n4)))))))))) :=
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
