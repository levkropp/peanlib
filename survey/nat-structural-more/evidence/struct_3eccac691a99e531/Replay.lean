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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n11
* 22 43
+ 44 1
= 42 45
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n4
* 40 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n5
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
s 4
+ 69 2
* 41 52
s 71
= 70 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 4
= 59 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
+ 12 4
s 86
+ 87 2
s 41
* 89 52
s 90
= 88 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 86
= 59 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
imp 85 104
imp 68 105
imp 49 106
all 107
all 108
all 109
v n7
s 111
+ 112 2
v n8
* 22 114
+ 115 1
s 116
* 117 4
s 118
= 113 119
imp 120 8
all 121
imp 122 8
* 2 119
+ 124 111
= 12 125
imp 126 8
all 127
imp 128 8
imp 129 8
imp 123 130
imp 131 8
imp 132 8
imp 110 133
imp 134 8
imp 135 8
imp 38 136
imp 137 8
imp 138 8
imp 21 139
imp 140 8
imp 141 8
all 142
imp 143 8
imp 144 8
all 145
imp 146 8
+ 43 1
= 42 148
imp 149 8
all 150
imp 151 8
imp 152 106
all 153
all 154
all 155
v n6
s 157
+ 158 2
+ 114 1
s 160
* 161 4
s 162
= 159 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 157
= 12 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 156 177
imp 178 8
imp 179 8
imp 38 180
imp 181 8
imp 182 8
imp 21 183
imp 184 8
imp 185 8
all 186
imp 187 8
imp 188 8
all 189
imp 190 8
= 23 6
imp 192 8
all 193
imp 194 8
+ 13 1
= 12 196
imp 197 8
all 198
imp 199 8
imp 200 8
imp 195 201
imp 202 8
= 51 22
imp 204 8
all 205
imp 206 8
* 50 39
s 208
= 70 209
imp 210 8
all 211
imp 212 8
* 2 209
+ 214 4
= 52 215
imp 216 8
all 217
imp 218 8
imp 219 8
imp 213 220
imp 221 8
* 4 114
s 223
+ 224 2
s 50
* 226 39
s 227
= 225 228
imp 229 8
all 230
imp 231 8
* 2 228
+ 233 223
= 52 234
imp 235 8
all 236
imp 237 8
imp 238 8
imp 232 239
imp 240 8
imp 222 241
imp 207 242
all 243
all 244
s 59
+ 246 2
s 22
* 248 4
s 249
= 247 250
imp 251 8
all 252
imp 253 8
* 2 250
+ 255 59
= 12 256
imp 257 8
all 258
imp 259 8
imp 260 8
imp 254 261
imp 262 8
imp 263 8
imp 245 264
imp 265 8
imp 266 8
imp 203 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 272 8
all 273
imp 274 8
= 42 43
imp 276 8
all 277
imp 278 8
imp 279 106
all 280
all 281
all 282
s 52
+ 284 2
s 114
* 286 4
s 287
= 285 288
imp 289 8
all 290
imp 291 8
* 2 288
+ 293 52
= 12 294
imp 295 8
all 296
imp 297 8
imp 298 8
imp 292 299
imp 300 8
imp 301 8
imp 283 302
imp 303 8
imp 304 8
imp 38 305
imp 306 8
imp 307 8
imp 21 308
imp 309 8
imp 310 8
all 311
imp 312 8
imp 313 8
all 314
imp 315 8
* 4 157
s 317
+ 318 2
= 319 228
imp 320 8
all 321
imp 322 8
+ 233 317
= 52 324
imp 325 8
all 326
imp 327 8
imp 328 8
imp 323 329
imp 330 8
imp 222 331
imp 207 332
all 333
all 334
+ 40 2
= 336 250
imp 337 8
all 338
imp 339 8
+ 255 39
= 12 341
imp 342 8
all 343
imp 344 8
imp 345 8
imp 340 346
imp 347 8
imp 348 8
imp 335 349
imp 350 8
imp 351 8
imp 203 352
imp 353 8
imp 354 8
all 355
imp 356 8
imp 357 8
all 358
imp 359 8
+ 12 2
= 52 361
imp 360 362
imp 316 363
imp 275 364
imp 191 365
imp 147 366
all 367
all 368
all 369
all 370
all 371
all 372"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 51
+ 357 1
* 357 5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 51
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
s 246
+ 374 1
= 375 0
imp 376 89
all 377
imp 378 89
* 374 127
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 225 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
s 18
+ 395 1
s 374
* 397 127
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 18
= 225 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 394 412
imp 321 413
imp 379 414
all 415
all 416
all 417
+ 246 1
= 419 343
imp 420 89
all 421
imp 422 89
+ 348 112
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 373 435
imp 436 89
imp 437 89
imp 356 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 191
all 447
= 375 51
imp 449 89
all 450
imp 451 89
imp 452 414
all 453
all 454
all 455
= 419 360
imp 457 89
all 458
imp 459 89
+ 365 112
= 17 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 460 466
imp 467 89
imp 468 89
imp 456 469
imp 470 89
imp 471 89
imp 373 472
imp 473 89
imp 474 89
imp 356 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
= 1 51
imp 483 484
all 485
= 341 6
imp 487 89
all 488
imp 489 89
all 490
= 264 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 263 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
imp 301 292
all 504
all 505
all 506
all 507
imp 292 89
all 509
imp 510 89
all 511
all 512
all 513
v n7
s 515
s 516
= 375 517
imp 518 89
all 519
imp 520 89
imp 521 414
all 522
all 523
all 524
s 223
s 526
* 527 5
s 528
= 419 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 112
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 525 543
imp 544 89
imp 545 89
imp 373 546
imp 547 89
imp 548 89
imp 356 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
v n9
= 375 558
imp 559 89
all 560
imp 561 89
imp 562 414
all 563
all 564
all 565
v n6
s 567
* 568 5
s 569
= 224 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 127
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 566 584
imp 585 89
imp 586 89
imp 373 587
imp 588 89
imp 589 89
imp 356 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
s 558
= 375 599
imp 600 89
all 601
imp 602 89
imp 603 414
all 604
all 605
all 606
s 568
* 608 5
s 609
= 419 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 112
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 607 624
imp 625 89
imp 626 89
imp 373 627
imp 628 89
imp 629 89
imp 356 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 17 8
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 598 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 557 651
all 652
all 653
v n8
= 375 655
imp 656 89
all 657
imp 658 89
imp 659 414
all 660
all 661
all 662
* 226 5
s 664
= 224 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 127
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 663 679
imp 680 89
imp 681 89
imp 373 682
imp 683 89
imp 684 89
imp 356 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 419 665
imp 694 89
all 695
imp 696 89
+ 670 112
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 89
imp 663 706
imp 707 89
imp 708 89
imp 373 709
imp 710 89
imp 711 89
imp 356 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 104
imp 693 721
all 722
all 723
s 655
= 375 725
imp 726 89
all 727
imp 728 89
imp 729 414
all 730
all 731
all 732
s 226
* 734 5
s 735
= 224 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 127
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
imp 749 89
imp 733 750
imp 751 89
imp 752 89
imp 373 753
imp 754 89
imp 755 89
imp 356 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
= 419 736
imp 765 89
all 766
imp 767 89
+ 741 112
= 17 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
imp 776 89
imp 733 777
imp 778 89
imp 779 89
imp 373 780
imp 781 89
imp 782 89
imp 356 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 104
imp 764 792
all 793
all 794
imp 795 89
imp 724 796
imp 797 89
all 798
all 724
= 341 17
imp 801 89
all 802
imp 803 89
= 341 5
imp 805 89
all 806
imp 807 89
= 341 69
imp 809 89
all 810
imp 811 89
imp 808 812
imp 804 813
all 814
all 815
* 112 1
= 817 17
imp 818 89
all 819
imp 820 89
= 817 69
imp 822 89
all 823
imp 824 89
imp 821 825
all 826
all 827
all 828
imp 173 108
all 830
all 831
= 25 69
imp 833 89
all 834
imp 835 89
imp 808 836
all 837
all 838
= 8 112
imp 840 89
all 841
imp 842 89
= 59 17
imp 844 89
all 845
imp 846 89
imp 843 847
imp 808 848
all 849
imp 121 89
imp 850 851
imp 852 89
imp 853 89
imp 808 854
imp 855 89
imp 856 89
all 857
imp 858 89
all 859
all 860
imp 808 197
all 862
* 5 5
* 5 864
s 865
= 58 866
imp 867 89
all 868
imp 869 89
imp 808 870
all 871
* 112 17
* 873 59
* 148 70
= 874 875
all 876
all 877
all 878
all 879
= 341 127
imp 881 89
all 882
imp 883 89
= 8 127
imp 885 89
all 886
imp 887 89
= 59 225
imp 889 89
all 890
imp 891 89
imp 888 892
imp 808 893
all 894
= 25 112
imp 896 89
all 897
imp 898 89
* 168 225
s 900
* 901 5
* 246 225
s 903
* 904 1
s 905
= 902 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 219 913
imp 899 914
imp 895 915
imp 884 916
all 917
all 918
all 919
all 920
s 70
* 5 922
+ 923 1
* 17 924
s 925
s 69
* 927 922
= 926 928
all 929
all 930
all 931
= 59 112
imp 933 89
all 934
imp 935 89
imp 204 936
imp 808 937
all 938
= 7 112
imp 940 89
all 941
imp 942 89
* 6 127
s 944
* 945 1
* 308 17
s 947
= 946 948
imp 949 89
all 950
imp 951 89
imp 943 952
all 953
imp 954 89
all 955
imp 956 89
imp 939 957
imp 804 958
all 959
all 960
s 251
+ 873 5
* 962 963
+ 17 964
* 1 963
+ 966 17
* 967 246
+ 968 5
= 965 969
all 970
all 971
all 972
all 973
* 308 1
= 975 5
imp 976 89
all 977
imp 978 89
+ 225 5
= 980 314
imp 981 89
all 982
imp 983 89
imp 984 89
imp 312 985
imp 986 89
imp 979 987
imp 321 988
all 989
all 990
all 991
all 992
all 993
= 341 112
imp 995 89
all 996
imp 997 89
= 59 127
imp 999 89
all 1000
imp 1001 89
imp 843 1002
imp 808 1003
all 1004
= 5 314
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 312 1010
imp 1011 89
= 169 225
imp 1013 89
all 1014
imp 1015 89
* 168 567
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 515 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 112 1024
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1022 1036
imp 1037 89
imp 1031 1038
imp 1016 1039
all 1040
all 1041
imp 1042 89
imp 1012 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 843 1048
imp 1005 1049
imp 998 1050
all 1051
all 1052
all 1053
all 1054
imp 292 888
all 1056
all 1057
all 1058
all 1059
= 128 5
imp 1061 89
all 1062
imp 1063 89
* 168 127
s 1065
= 7 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 5
= 112 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1031 1079
imp 1016 1080
all 1081
all 1082
imp 1083 89
all 1084
imp 1085 89
imp 1064 1086
imp 850 1087
imp 808 1088
all 1089
all 1090
all 1091
all 1092
s 231
= 419 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 112
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
= 169 567
imp 1108 89
all 1109
imp 1110 89
* 168 515
s 1112
= 7 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 5
= 655 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 292
imp 1111 1127
all 1128
all 1129
imp 1130 89
imp 1107 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
all 1140
all 1141
all 1142
* 168 655
s 1144
= 7 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 5
= 558 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 1031
imp 1016 1159
all 1160
all 1161
= 169 112
imp 1163 89
all 1164
imp 1165 89
= 225 1072
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1070 1171
imp 1172 89
imp 1173 1031
imp 1166 1174
imp 1162 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
= 375 516
imp 1184 89
all 1185
imp 1186 89
imp 1187 414
all 1188
all 1189
all 1190
* 526 5
s 1192
= 419 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1191 1207
imp 1208 89
imp 1209 89
imp 373 1210
imp 1211 89
imp 1212 89
imp 356 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
s 725
= 375 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 414
all 1227
all 1228
all 1229
+ 112 127
s 1231
+ 1232 1
s 734
* 1234 5
s 1235
= 1233 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 1231
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1230 1250
imp 1251 89
imp 1252 89
imp 373 1253
imp 1254 89
imp 1255 89
imp 356 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 720 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1221 1270
all 1271
all 1272
+ 127 112
s 1274
+ 1275 1
= 1276 1236
imp 1277 89
all 1278
imp 1279 89
+ 1241 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1230 1289
imp 1290 89
imp 1291 89
imp 373 1292
imp 1293 89
imp 1294 89
imp 356 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 791 1303
imp 693 1304
all 1305
all 1306
all 1307
imp 356 89
imp 418 1309
imp 1310 89
imp 1311 89
imp 373 1312
imp 1313 89
imp 1314 89
imp 356 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 373 89
imp 456 1324
imp 1325 89
imp 1326 89
imp 373 1327
imp 1328 89
imp 1329 89
imp 356 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1221 89
all 1339
imp 1340 89
all 1341
= 375 515
imp 1343 89
all 1344
imp 1345 89
imp 1346 414
all 1347
all 1348
all 1349
imp 1107 89
imp 1350 1351
imp 1352 89
imp 1353 89
imp 373 1354
imp 1355 89
imp 1356 89
imp 356 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
all 1368
+ 226 1
= 1370 570
imp 1371 89
all 1372
imp 1373 89
+ 575 225
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 566 1383
imp 1384 89
imp 1385 89
imp 373 1386
imp 1387 89
imp 1388 89
imp 356 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 224 610
imp 1398 89
all 1399
imp 1400 89
+ 615 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 607 1410
imp 1411 89
imp 1412 89
imp 373 1413
imp 1414 89
imp 1415 89
imp 356 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 599
= 375 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 414
all 1430
all 1431
all 1432
s 608
* 1434 5
s 1435
= 419 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 373 1453
imp 1454 89
imp 1455 89
imp 356 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 1 18
imp 1464 1465
imp 1424 1466
imp 1397 1467
all 1468
all 1469
all 1470
all 1471
v n11
+ 1473 655
s 1474
= 375 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 414
all 1480
all 1481
all 1482
* 515 127
* 567 112
+ 1484 1485
s 1486
+ 1487 1
+ 655 225
s 1489
s 1490
* 1491 5
s 1492
= 1488 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 1486
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1483 1507
imp 1508 89
imp 1509 89
imp 373 1510
imp 1511 89
imp 1512 89
imp 356 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
s 1475
= 375 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 414
all 1527
all 1528
all 1529
* 515 112
* 567 1274
+ 1531 1532
s 1533
+ 1534 1
s 1491
* 1536 5
s 1537
= 1535 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1533
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1530 1552
imp 1553 89
imp 1554 89
imp 373 1555
imp 1556 89
imp 1557 89
imp 356 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1521 1567
imp 1568 89
imp 791 1569
imp 693 1570
all 1571
all 1572
all 1573
imp 791 1574
imp 693 1575
all 1576
all 1577
all 1578
* 357 655
s 1580
= 375 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 414
all 1586
all 1587
all 1588
* 127 127
* 112 112
+ 1590 1591
s 1592
+ 1593 1
* 357 225
s 1595
s 1596
* 1597 5
s 1598
= 1594 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 1592
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1589 1613
imp 1614 89
imp 1615 89
imp 373 1616
imp 1617 89
imp 1618 89
imp 356 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
s 1581
= 375 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 414
all 1633
all 1634
all 1635
* 127 112
* 112 1274
+ 1637 1638
s 1639
+ 1640 1
s 1597
* 1642 5
s 1643
= 1641 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 1639
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1636 1658
imp 1659 89
imp 1660 89
imp 373 1661
imp 1662 89
imp 1663 89
imp 356 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1627 1673
imp 1674 89
imp 791 1675
imp 693 1676
all 1677
all 1678
all 1679
= 358 343
imp 1681 89
all 1682
imp 1683 89
+ 348 51
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1684 1690
imp 1691 89
= 169 0
imp 1693 89
all 1694
imp 1695 89
* 5 567
s 1697
+ 1698 1
s 168
* 1700 112
s 1701
= 1699 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 1697
= 127 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 292 1715
imp 1696 1716
all 1717
all 1718
imp 1719 432
imp 1720 89
imp 1721 89
imp 1692 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 484
all 1731
all 1732
= 169 568
imp 1734 89
all 1735
imp 1736 89
* 5 515
s 1738
+ 1739 1
= 1740 1702
imp 1741 89
all 1742
imp 1743 89
+ 1707 1738
= 127 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
imp 292 1752
imp 1737 1753
all 1754
all 1755
imp 1756 1207
imp 1757 89
imp 1758 89
imp 1692 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
= 169 515
imp 1768 89
all 1769
imp 1770 89
* 5 655
s 1772
+ 1773 1
= 1774 1702
imp 1775 89
all 1776
imp 1777 89
+ 1707 1772
= 127 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1778 1784
imp 1785 89
imp 292 1786
imp 1771 1787
all 1788
all 1789
imp 1790 706
imp 1791 89
imp 1792 89
imp 1692 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
* 1 112
= 5 1802
imp 1803 89
imp 1801 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1767 1809
all 1810
all 1811
all 1812
imp 1790 679
imp 1814 89
imp 1815 89
imp 1692 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1801 104
imp 1824 1825
all 1826
all 1827
all 1828
all 1829
imp 1111 1753
all 1831
all 1832
imp 1833 1351
imp 1834 89
imp 1835 89
imp 1692 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
* 112 225
s 1845
+ 1846 1
= 1847 1193
imp 1848 89
all 1849
imp 1850 89
+ 1198 1845
= 17 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1851 1857
imp 1858 89
imp 1859 89
imp 1756 1860
imp 1861 89
imp 1862 89
imp 1692 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1844 1871
all 1872
all 1873
all 1874
* 5 225
s 1876
+ 1877 1
= 1878 1702
imp 1879 89
all 1880
imp 1881 89
+ 1707 1876
= 127 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 292 1890
imp 1696 1891
all 1892
all 1893
imp 1692 89
imp 1894 1895
imp 1896 89
imp 1897 89
imp 1692 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
all 1906
= 169 51
imp 1908 89
all 1909
imp 1910 89
imp 1911 1891
all 1912
all 1913
imp 1914 469
imp 1915 89
imp 1916 89
imp 1692 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
all 1925
= 169 357
imp 1927 89
all 1928
imp 1929 89
imp 1930 1891
all 1931
all 1932
s 1591
+ 1934 1
s 357
* 1936 5
s 1937
= 1935 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 1591
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1933 1952
imp 1953 89
imp 1954 89
imp 1692 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
all 1963
= 225 1
+ 864 1591
* 17 17
+ 1967 1590
= 1968 113
= 1 5
imp 1930 1716
all 1971
all 1972
s 1590
+ 1974 1
= 1975 1938
imp 1976 89
all 1977
imp 1978 89
+ 1943 1590
= 17 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
imp 1987 89
imp 1973 1988
imp 1989 89
imp 1990 89
imp 1692 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 419 1938
imp 2000 89
all 2001
imp 2002 89
+ 1943 112
= 17 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
imp 2011 89
imp 1973 2012
imp 2013 89
imp 2014 89
imp 1692 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 1930 1753
all 2024
all 2025
= 224 1938
imp 2027 89
all 2028
imp 2029 89
+ 1943 127
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 2026 2039
imp 2040 89
imp 2041 89
imp 1692 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2026 2012
imp 2051 89
imp 2052 89
imp 1692 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 104
imp 2050 2062
imp 1930 1787
all 2064
all 2065
imp 2066 2039
imp 2067 89
imp 2068 89
imp 1692 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2066 2012
imp 2078 89
imp 2079 89
imp 1692 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 104
imp 2077 2089
all 2090
* 5 558
s 2092
+ 2093 1
= 2094 1702
imp 2095 89
all 2096
imp 2097 89
+ 1707 2092
= 127 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2098 2104
imp 2105 89
imp 292 2106
imp 1771 2107
all 2108
all 2109
imp 2110 679
imp 2111 89
imp 2112 89
imp 1692 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2110 706
imp 2122 89
imp 2123 89
imp 1692 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 104
imp 2121 2133
all 2134
all 2135
hyp
spec 1829 5 2137
spec 2136 357 2138
spec 2091 1 2139
spec 2063 864 2140
mp 2023 2141 2137
spec 1963 5 2137
mp 1999 2142 2143
refl 1
law 2145
subst 1970 1 864 2144 2146
+ 1 1967
= 1968 2148
= 1 112
* 567 567
s 2151
+ 2152 1
= 2153 1938
imp 2154 89
all 2155
imp 2156 89
+ 1943 2151
= 17 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
imp 2165 89
imp 2066 2166
imp 2167 89
imp 2168 89
imp 1692 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
= 1370 1938
imp 2178 89
all 2179
imp 2180 89
+ 1943 225
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 2189 89
imp 2066 2190
imp 2191 89
imp 2192 89
imp 1692 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 1930 2107
all 2202
all 2203
+ 568 1
= 2205 1938
imp 2206 89
all 2207
imp 2208 89
+ 1943 567
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 2217 89
imp 2204 2218
imp 2219 89
imp 2220 89
imp 1692 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2204 2012
imp 2230 89
imp 2231 89
imp 1692 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
= 112 1
imp 2240 2241
imp 2229 2242
v n10
* 5 2244
s 2245
+ 2246 1
= 2247 1702
imp 2248 89
all 2249
imp 2250 89
+ 1707 2245
= 127 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 292 2259
imp 1930 2260
all 2261
all 2262
imp 2263 2039
imp 2264 89
imp 2265 89
imp 1692 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2263 2012
imp 2275 89
imp 2276 89
imp 1692 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 104
imp 2274 2286
all 2287
* 5 1473
s 2289
+ 2290 1
= 2291 1702
imp 2292 89
all 2293
imp 2294 89
+ 1707 2289
= 127 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
imp 292 2303
imp 1771 2304
all 2305
all 2306
imp 2307 679
imp 2308 89
imp 2309 89
imp 1692 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2307 706
imp 2319 89
imp 2320 89
imp 1692 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 104
imp 2318 2330
all 2331
all 2332
spec 1829 112 2137
spec 2333 357 2334
spec 2288 17 2335
spec 2243 1591 2336
mp 2201 2337 2137
spec 1963 112 2137
mp 2177 2338 2339
refl 17
law 2341
subst 2150 17 1591 2340 2342
+ 1590 1967
= 1 2344
+ 1591 864
+ 1590 1
+ 1 1590
= 2347 2348
spec 15 1591 2137
spec 2349 864 2350
refl 2346
law 2352
subst 2345 2346 1966 2351 2353
subst 2149 1591 17 2343 2354
subst 1969 864 1 2147 2355
* 357 1473
s 2357
= 375 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 414
all 2363
all 2364
all 2365
+ 1590 2151
s 2367
+ 2368 1
* 1628 5
s 2370
= 2369 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 2367
= 17 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
imp 2384 89
imp 2366 2385
imp 2386 89
imp 2387 89
imp 373 2388
imp 2389 89
imp 2390 89
imp 356 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
+ 516 1
= 2400 2371
imp 2401 89
all 2402
imp 2403 89
+ 2376 515
= 17 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2404 2410
imp 2411 89
imp 2412 89
imp 2366 2413
imp 2414 89
imp 2415 89
imp 373 2416
imp 2417 89
imp 2418 89
imp 356 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
v n12
* 357 2428
s 2429
= 375 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 414
all 2435
all 2436
all 2437
+ 725 1
* 357 558
s 2440
s 2441
* 2442 5
s 2443
= 2439 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 655
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
imp 2457 89
imp 2438 2458
imp 2459 89
imp 2460 89
imp 373 2461
imp 2462 89
imp 2463 89
imp 356 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
= 419 2444
imp 2473 89
all 2474
imp 2475 89
+ 2449 112
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 2484 89
imp 2438 2485
imp 2486 89
imp 2487 89
imp 373 2488
imp 2489 89
imp 2490 89
imp 356 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 1965
imp 2472 2500
v n13
* 357 2502
s 2503
= 375 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 414
all 2509
all 2510
all 2511
* 357 2244
s 2513
s 2514
* 2515 5
s 2516
= 224 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 127
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2512 2531
imp 2532 89
imp 2533 89
imp 373 2534
imp 2535 89
imp 2536 89
imp 356 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
= 419 2517
imp 2546 89
all 2547
imp 2548 89
+ 2522 112
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 2557 89
imp 2512 2558
imp 2559 89
imp 2560 89
imp 373 2561
imp 2562 89
imp 2563 89
imp 356 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 104
imp 2545 2573
all 2574
spec 724 1596 2137
spec 2575 127 2576
spec 2501 1966 2577
= 375 567
imp 2579 89
all 2580
imp 2581 89
imp 2582 414
all 2583
all 2584
all 2585
* 246 5
s 2587
= 2439 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 655
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 2586 2602
imp 2603 89
imp 2604 89
imp 373 2605
imp 2606 89
imp 2607 89
imp 356 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
+ 1595 51
* 357 567
+ 2618 51
= 2619 1
+ 225 225
+ 51 2621
s 2618
= 1 2623
= 2623 1
+ 2621 51
+ 567 567
+ 2627 51
= 2628 1
+ 51 225
+ 225 2630
+ 567 341
+ 567 1
+ 51 2633
= 2632 2634
+ 515 8
+ 515 1
+ 5 2637
= 2636 2638
all 2639
spec 34 225 2137
spec 2640 51 2641
spec 2635 225 2642
+ 225 51
+ 225 2644
+ 567 51
+ 567 2646
= 2647 2633
+ 1 567
= 2633 2649
spec 15 225 2137
spec 2650 51 2651
refl 2645
law 2653
subst 2648 2644 2630 2652 2654
+ 2627 1
+ 567 2633
= 2656 2657
+ 515 5
+ 2659 1
= 2660 2636
all 2661
spec 23 225 2137
spec 2662 225 2663
spec 2658 51 2664
subst 2629 2645 2631 2655 2665
subst 2629 2631 2622 2643 2666
s 2621
= 1 2628
+ 2621 0
s 2670
+ 2627 0
s 2672
= 2673 193
add0 2621
law 2675
refl 2671
law 2677
subst 2674 2670 2621 2676 2678
addS 2621 0
law 2680
subst 2629 2671 2668 2679 2681
refl 2626
law 2683
subst 2669 2626 2668 2682 2684
= 2623 193
= 2618 1
+ 51 51
* 2688 225
* 2688 567
= 2690 1
* 51 225
+ 2692 2692
* 51 567
+ 2694 2694
= 2695 1
+ 225 2692
+ 567 2694
= 2698 2633
spec 56 225 2137
refl 2697
law 2701
subst 2699 2692 225 2700 2702
+ 1 2694
= 2695 2704
refl 2693
law 2706
subst 2705 2692 225 2700 2707
subst 2696 2697 2621 2703 2708
* 2688 1
+ 55 55
= 2710 2711
+ 51 5
* 2713 1
+ 55 59
= 2714 2715
all 2716
spec 80 51 2137
spec 2717 51 2718
spec 2712 225 2719
subst 2691 2693 2621 2709 2720
* 1 567
= 2618 2722
= 1 2688
= 2688 1
+ 51 0
s 2726
= 2727 193
add0 51
law 2729
refl 2727
law 2731
subst 2728 2726 51 2730 2732
addS 51 0
law 2734
subst 2725 2727 357 2733 2735
refl 2688
law 2737
subst 2724 2688 357 2736 2738
refl 1595
law 2740
subst 2723 357 2688 2739 2741
subst 2687 2689 2621 2721 2742
refl 1596
law 2744
subst 2686 1595 2621 2743 2745
subst 2625 2668 2626 2685 2746
subst 2625 2626 2622 2667 2747
subst 2624 1596 2622 2748 2745
+ 1 51
= 2619 2750
refl 2617
law 2752
subst 2751 1595 2621 2743 2753
subst 2620 2626 2622 2667 2754
subst 2620 2622 1596 2749 2755
subst 2616 2617 1596 2756 2137
mp 2427 2578 2757
s 2358
= 375 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 414
all 2764
all 2765
all 2766
* 127 567
+ 127 567
* 567 2769
+ 2768 2770
s 2771
+ 2772 1
s 1628
* 2774 5
s 2775
= 2773 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 2771
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2789 89
imp 2767 2790
imp 2791 89
imp 2792 89
imp 373 2793
imp 2794 89
imp 2795 89
imp 356 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2399 2805
s 1473
= 375 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 414
all 2812
all 2813
all 2814
* 1222 5
s 2816
= 2205 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 567
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2815 2831
imp 2832 89
imp 2833 89
imp 373 2834
imp 2835 89
imp 2836 89
imp 356 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
= 375 1473
imp 2846 89
all 2847
imp 2848 89
imp 2849 414
all 2850
all 2851
all 2852
* 725 5
s 2854
= 224 2855
imp 2856 89
all 2857
imp 2858 89
* 1 2855
+ 2860 127
= 17 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2859 2866
imp 2867 89
imp 2868 89
imp 2853 2869
imp 2870 89
imp 2871 89
imp 373 2872
imp 2873 89
imp 2874 89
imp 356 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
= 375 2428
imp 2884 89
all 2885
imp 2886 89
imp 2887 414
all 2888
all 2889
all 2890
* 599 5
s 2892
= 1370 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 225
= 17 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
imp 2906 89
imp 2891 2907
imp 2908 89
imp 2909 89
imp 373 2910
imp 2911 89
imp 2912 89
imp 356 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
s 2428
= 375 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 414
all 2927
all 2928
all 2929
* 1425 5
s 2931
= 419 2932
imp 2933 89
all 2934
imp 2935 89
* 1 2932
+ 2937 112
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
imp 2945 89
imp 2930 2946
imp 2947 89
imp 2948 89
imp 373 2949
imp 2950 89
imp 2951 89
imp 356 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
* 225 225
+ 2961 1591
s 2962
+ 2963 1
= 2964 2444
imp 2965 89
all 2966
imp 2967 89
+ 2449 2962
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
imp 2438 2977
imp 2978 89
imp 2979 89
imp 373 2980
imp 2981 89
imp 2982 89
imp 356 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
s 2430
= 375 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 414
all 2997
all 2998
all 2999
* 225 112
+ 225 112
* 112 3002
+ 3001 3003
s 3004
+ 3005 1
s 2442
* 3007 5
s 3008
= 3006 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 3004
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
imp 3022 89
imp 3000 3023
imp 3024 89
imp 3025 89
imp 373 3026
imp 3027 89
imp 3028 89
imp 356 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 2991 3038
imp 3039 89
imp 2960 3040
imp 2921 3041
= 375 2502
imp 3043 89
all 3044
imp 3045 89
imp 3046 414
all 3047
all 3048
all 3049
s 2244
* 3051 5
s 3052
= 224 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 127
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
imp 3066 89
imp 3050 3067
imp 3068 89
imp 3069 89
imp 373 3070
imp 3071 89
imp 3072 89
imp 356 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
s 2502
= 375 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 414
all 3087
all 3088
all 3089
s 3051
* 3091 5
s 3092
= 419 3093
imp 3094 89
all 3095
imp 3096 89
* 1 3093
+ 3098 112
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3097 3104
imp 3105 89
imp 3106 89
imp 3090 3107
imp 3108 89
imp 3109 89
imp 373 3110
imp 3111 89
imp 3112 89
imp 356 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 1594 2517
imp 3122 89
all 3123
imp 3124 89
+ 2522 1592
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 2512 3134
imp 3135 89
imp 3136 89
imp 373 3137
imp 3138 89
imp 3139 89
imp 356 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
s 2504
= 375 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 414
all 3154
all 3155
all 3156
s 2515
* 3158 5
s 3159
= 1641 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 1639
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
imp 3173 89
imp 3157 3174
imp 3175 89
imp 3176 89
imp 373 3177
imp 3178 89
imp 3179 89
imp 356 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3148 3189
imp 3190 89
imp 3121 3191
imp 3081 3192
all 3193
spec 1679 225 2137
spec 3194 5 3195
spec 3042 112 3196
mp 2883 3197 2137
= 2400 2588
imp 3199 89
all 3200
imp 3201 89
+ 2593 515
= 17 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3202 3208
imp 3209 89
imp 3210 89
imp 2586 3211
imp 3212 89
imp 3213 89
imp 373 3214
imp 3215 89
imp 3216 89
imp 356 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
= 2646 1
= 1 568
= 568 1
= 1 2646
+ 225 0
s 3230
+ 567 0
s 3232
= 3233 193
add0 225
law 3235
refl 3231
law 3237
subst 3234 3230 225 3236 3238
addS 225 0
law 3240
subst 3226 3231 226 3239 3241
refl 2644
law 3243
subst 3229 2644 226 3242 3244
subst 3228 2644 2630 2652 3245
refl 226
law 3247
subst 3227 226 2630 3246 3248
subst 3226 2630 226 3249 2652
subst 3225 2644 226 3250 2137
mp 2845 3198 3251
mp 2399 2137 2137
intro 3253
intro 3254
mp 2806 3252 3255
intro 3256
dne 3257
mp 2399 2758 3258
subst 1965 1966 25 2356 3259
intro 3260
intro 3261
intro 3262
intro 3263
intro 3264
gen 3265
gen 3266
gen 3267
gen 3268
gen 3269
gen 3270
intro 3271
imp 1911 1716
all 3273
all 3274
imp 3275 469
imp 3276 89
imp 3277 89
imp 1692 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
* 112 127
s 3287
+ 3288 1
= 3289 1938
imp 3290 89
all 3291
imp 3292 89
+ 1943 3287
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 1973 3302
imp 3303 89
imp 3304 89
imp 1692 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3286 3313
spec 1874 1 2137
spec 1873 51 3315
spec 3314 1 3316
spec 1925 1 2137
mp 1925 3317 3318
gen 3319
mp 1964 3272 3320
intro 3321
spec 56 1 2137
= 3289 360
imp 3324 89
all 3325
imp 3326 89
+ 365 3287
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 3335 89
imp 3275 3336
imp 3337 89
imp 3338 89
imp 1692 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 1730 3347
spec 1873 0 3315
spec 3348 51 3349
spec 1906 1 2137
mp 1906 3350 3351
subst 3286 55 1 3323 3352
gen 3353
mp 1926 3322 3354
intro 3355
= 51 1685
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 1684 3361
imp 3362 89
= 51 285
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 283 3368
imp 3369 89
* 5 127
s 3371
+ 3372 1
= 3373 1702
imp 3374 89
all 3375
imp 3376 89
+ 1707 3371
= 51 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3370 3385
imp 1696 3386
all 3387
all 3388
imp 3363 89
imp 3389 3390
imp 3391 89
imp 3392 89
imp 3363 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
spec 1904 51 2137
* 51 51
s 3400
= 358 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 51
= 51 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
* 168 51
s 3415
= 7 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 5
= 51 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
* 5 112
s 3430
+ 3431 1
* 1700 51
s 3433
= 3432 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 3430
= 51 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3429 3447
imp 1696 3448
all 3449
all 3450
imp 3414 89
imp 3451 3452
imp 3453 89
imp 3454 89
imp 3414 3455
imp 3456 89
spec 3396 51 2137
+ 357 0
= 3459 3401
spec 3403 0 2137
= 3459 1
= 1 3401
= 3401 1
= 3401 193
spec 56 51 2137
refl 3401
law 3467
subst 3465 3400 51 3466 3468
subst 3464 357 2688 2739 3469
subst 3463 3401 2688 3470 3468
+ 2688 0
add0 2688
law 3473
+ 1 0
= 3459 3475
refl 3459
law 3477
subst 3476 357 2688 2739 3478
subst 3462 3472 2688 3474 3479
subst 3462 2688 3401 3471 3480
mp 3460 3461 3481
intro 3482
mp 3405 2137 3483
* 0 3401
+ 3485 51
= 51 3486
spec 3409 0 2137
= 1 3486
= 3486 1
+ 0 51
spec 3 51 2137
= 3486 2750
= 3485 1
* 0 2688
spec 49 2688 2137
= 3485 48
refl 3485
law 3498
subst 3497 3401 2688 3470 3499
subst 3494 3495 0 3496 3500
refl 3486
law 3502
subst 3493 3485 0 3501 3503
subst 3490 3491 51 3492 3504
subst 3489 3486 51 3505 3503
mp 3487 3488 3506
intro 3507
mp 3411 3484 3508
intro 3509
mp 3414 2137 3510
= 169 17
imp 3512 89
all 3513
imp 3514 89
spec 181 5 2137
= 2 17
imp 3517 89
all 3518
imp 3519 89
= 419 0
imp 3521 89
all 3522
imp 3523 89
= 419 5
imp 3525 89
all 3526
imp 3527 89
imp 97 3528
imp 3524 3529
= 224 17
imp 3531 89
all 3532
imp 3533 89
= 224 5
imp 3535 89
all 3536
imp 3537 89
imp 108 3538
imp 3534 3539
all 3540
spec 125 6 2137
spec 3541 0 3542
spec 3530 5 3543
mp 1696 3544 2137
spec 97 5 2137
mp 3520 3545 3546
mp 3515 3516 3547
intro 3548
dne 3549
intro 3550
intro 3551
gen 3552
gen 3553
mp 3451 2137 3554
mp 3414 3555 3510
intro 3556
mp 3454 3511 3557
intro 3558
mp 3457 3458 3559
intro 3560
mp 3398 3399 3561
intro 3562
gen 3563
mp 1907 3356 3564
intro 3565
= 169 516
imp 3567 89
all 3568
imp 3569 89
imp 3570 1787
all 3571
all 3572
s 2768
+ 3574 1
= 3575 736
imp 3576 89
all 3577
imp 3578 89
+ 741 2768
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3587 89
imp 3573 3588
imp 3589 89
imp 3590 89
imp 1692 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
= 169 725
imp 3600 89
all 3601
imp 3602 89
imp 3603 2107
all 3604
all 3605
* 225 515
s 3607
+ 3608 1
= 3609 610
imp 3610 89
all 3611
imp 3612 89
+ 615 3607
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 3606 3622
imp 3623 89
imp 3624 89
imp 1692 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
= 7 901
imp 3634 89
all 3635
imp 3636 89
* 1 901
+ 3638 5
= 567 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3637 3644
imp 3645 89
imp 3646 292
imp 3603 3647
all 3648
all 3649
imp 3650 89
imp 3621 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
* 517 5
s 3659
= 419 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 112
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
= 169 599
imp 3674 89
all 3675
imp 3676 89
imp 1031 292
imp 3677 3678
all 3679
all 3680
imp 3681 89
imp 3673 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
* 17 127
= 558 1119
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 1117 3696
imp 3697 89
imp 3698 292
imp 1111 3699
all 3700
all 3701
imp 3702 89
imp 1107 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
all 3711
all 3712
spec 1142 5 2137
spec 3713 1 3714
spec 1140 246 3715
spec 3690 3691 3716
imp 3677 2260
all 3718
all 3719
* 567 655
s 3721
+ 3722 1
= 3723 3660
imp 3724 89
all 3725
imp 3726 89
+ 3665 3721
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3735 89
imp 3720 3736
imp 3737 89
imp 3738 89
imp 1692 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
= 169 3051
imp 3748 89
all 3749
imp 3750 89
imp 3751 2304
all 3752
all 3753
* 515 558
s 3755
+ 3756 1
= 3757 2817
imp 3758 89
all 3759
imp 3760 89
+ 2822 3755
= 17 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3761 3767
imp 3768 89
imp 3769 89
imp 3754 3770
imp 3771 89
imp 3772 89
imp 1692 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
= 112 1685
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 1684 3786
imp 3787 89
= 225 285
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 283 3793
imp 3794 89
= 225 2252
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 2251 3800
imp 3801 89
imp 3795 3802
imp 3677 3803
all 3804
all 3805
= 112 3728
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3727 3811
imp 3812 89
imp 3813 89
imp 3806 3814
imp 3815 89
imp 3816 89
imp 3788 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
spec 3779 5 2137
spec 3820 1 2137
* 51 112
s 3825
= 358 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 51
= 127 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
= 341 568
imp 3840 89
all 3841
imp 3842 89
= 341 516
imp 3844 89
all 3845
imp 3846 89
* 51 127
s 3848
= 7 3849
imp 3850 89
all 3851
imp 3852 89
* 1 3849
+ 3854 5
= 225 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3853 3860
imp 3861 89
* 51 17
s 3863
= 7 3864
imp 3865 89
all 3866
imp 3867 89
* 1 3864
+ 3869 5
= 112 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3868 3875
imp 3876 89
imp 3862 3877
imp 3847 3878
spec 3649 0 2137
spec 3879 51 3880
spec 490 225 2137
mp 3843 3881 3882
mp 3839 3883 2137
mp 1692 2137 3884
= 5 515
imp 3886 89
= 169 655
imp 3888 89
all 3889
imp 3890 89
* 1700 225
s 3892
= 2094 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 2092
= 567 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
+ 1700 1
= 3907 725
imp 3908 89
all 3909
imp 3910 89
* 374 567
s 3912
= 7 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 5
= 515 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3926 394
imp 603 3927
* 1 655
imp 1126 3646
imp 3751 3930
all 3931
spec 3932 6 2137
spec 3928 3929 3933
= 375 6
imp 3935 89
all 3936
imp 3937 89
imp 3528 3938
spec 175 6 2137
spec 3939 515 3940
mp 3891 3941 2137
mp 3911 3934 3942
= 419 558
imp 3944 89
all 3945
imp 3946 89
* 246 567
s 3948
= 7 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 5
= 515 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
= 2247 3913
imp 3963 89
all 3964
imp 3965 89
+ 3918 2245
= 515 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 3962 3974
imp 3947 3975
= 169 2244
imp 3977 89
all 3978
imp 3979 89
* 1700 515
s 3981
= 2291 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 2289
= 655 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
imp 1126 3995
imp 3980 3996
all 3997
spec 3998 5 2137
spec 3976 1 3999
mp 3891 4000 2137
all 3932
= 169 2807
imp 4003 89
all 4004
imp 4005 89
imp 4006 1159
all 4007
all 4008
= 419 599
imp 4010 89
all 4011
imp 4012 89
imp 333 3962
imp 4013 4014
imp 4009 4015
= 169 2922
imp 4017 89
all 4018
imp 4019 89
* 168 558
s 4021
= 7 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 5
= 2244 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 1126
imp 4020 4036
all 4037
all 4038
imp 3646 1126
imp 3751 4040
imp 4039 4041
all 4042
* 168 2244
s 4044
= 7 4045
imp 4046 89
all 4047
imp 4048 89
* 1 4045
+ 4050 5
= 1473 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4049 4056
imp 4057 89
imp 4058 1158
imp 1016 4059
all 4060
all 4061
imp 1031 1158
imp 1166 4063
imp 4062 4064
all 4065
all 4066
* 168 1473
s 4068
= 7 4069
imp 4070 89
all 4071
imp 4072 89
* 1 4069
+ 4074 5
= 2428 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4073 4080
imp 4081 89
= 2244 1024
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 1022 4087
imp 4088 89
imp 4082 4089
imp 1016 4090
all 4091
all 4092
= 655 1072
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 1070 4098
imp 4099 89
imp 4100 4035
imp 1166 4101
imp 4093 4102
all 4103
all 4104
all 4105
* 168 2428
s 4107
= 7 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 5
= 2502 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
imp 4121 1031
imp 1016 4122
all 4123
all 4124
imp 1173 4058
imp 1166 4126
imp 4125 4127
all 4128
all 4129
all 4130
all 4131
v n14
= 4133 1151
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 1149 4138
imp 4139 89
imp 4140 1031
imp 1016 4141
all 4142
all 4143
= 2428 1024
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 1022 4149
imp 4150 89
imp 1173 4151
imp 1166 4152
imp 4144 4153
all 4154
all 4155
all 4156
all 4157
all 4158
spec 1182 225 2137
spec 4159 127 4160
spec 4132 112 4161
spec 4106 17 4162
spec 4067 516 4163
spec 4043 5 4164
spec 4016 1 4165
mp 4002 4166 2137
mp 3603 4167 2137
mp 292 4168 2137
mp 3646 4001 4169
mp 3906 3943 4170
intro 4171
= 25 655
imp 4173 89
all 4174
imp 4175 89
= 17 1
imp 4177 89
imp 4178 3528
imp 121 4179
spec 210 5 2137
spec 4180 515 4181
= 419 6
imp 4183 89
all 4184
imp 4185 89
imp 4186 121
spec 831 5 2137
spec 4187 515 4188
mp 3603 4189 2137
mp 4176 4182 4190
mp 3887 4191 2137
mp 3891 4172 4192
mp 2106 2137 4193
intro 4194
* 17 2244
s 4196
+ 4197 1
s 6
* 4199 127
s 4200
= 4198 4201
imp 4202 89
all 4203
imp 4204 89
* 1 4201
+ 4206 4196
= 225 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4205 4212
imp 4213 89
= 1 17
refl 5
law 4216
subst 4215 5 515 2137 4217
* 1425 127
s 4219
= 2247 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 2245
= 225 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
* 725 112
s 4234
= 7 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 5
= 127 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
= 2400 4235
imp 4249 89
all 4250
imp 4251 89
+ 4240 515
= 127 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
* 599 127
s 4261
= 2439 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 655
= 225 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
= 7 4262
imp 4276 89
all 4277
imp 4278 89
+ 4267 5
= 225 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4279 4285
imp 4286 89
= 515 1
imp 4287 4288
imp 4275 4289
* 3051 225
s 4291
= 169 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 17
= 567 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
= 7 4292
imp 4306 89
all 4307
imp 4308 89
+ 4297 5
= 567 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
imp 4317 104
imp 4305 4318
all 4319
= 169 3949
imp 4321 89
all 4322
imp 4323 89
+ 3954 17
= 515 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4324 4330
imp 4331 89
imp 3962 104
imp 4332 4333
all 4334
all 4335
= 655 314
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 312 4341
imp 4342 89
= 655 326
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 325 4348
imp 4349 89
imp 4350 104
imp 4343 4351
all 4352
all 4353
all 4354
spec 339 112 2137
spec 4355 17 4356
spec 4336 515 4357
spec 4320 567 4358
spec 4290 1 4359
* 725 225
s 4361
= 2400 4362
imp 4363 89
all 4364
imp 4365 89
* 1 4362
+ 4367 515
= 567 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4366 4373
imp 4374 89
= 2439 725
imp 4376 89
all 4377
imp 4378 89
+ 599 1
= 4380 599
imp 4381 89
all 4382
imp 4383 89
* 599 567
s 4385
= 7 4386
imp 4387 89
all 4388
imp 4389 89
* 1 4386
+ 4391 5
= 515 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4390 4397
imp 4398 89
imp 4399 4287
imp 4384 4400
spec 3932 515 2137
spec 4401 567 4402
spec 92 516 2137
mp 4379 4403 4404
mp 4375 4405 2137
mp 4260 4360 4406
= 169 945
imp 4408 89
all 4409
imp 4410 89
* 1 945
+ 4412 17
= 225 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
subst 4420 5 515 2137 2137
mp 4248 4407 4421
subst 4233 567 1 4422 2137
subst 4214 515 5 4218 4423
mp 2106 2137 4424
intro 4425
mp 3887 4195 4426
intro 4427
dne 4428
intro 4429
intro 4430
gen 4431
gen 4432
mp 3606 2137 4433
mp 3621 4434 2137
intro 4435
mp 3624 3885 4436
intro 4437
mp 3627 3824 4438
intro 4439
mp 3822 3823 4440
intro 4441
intro 4442
mp 3650 2137 2137
intro 4444
intro 4445
mp 3652 2137 4446
intro 4447
dne 4448
mp 3650 4443 4449
intro 4450
mp 3621 2137 2137
intro 4452
intro 4453
mp 3652 2137 4454
intro 4455
dne 4456
mp 3621 4451 4457
intro 4458
mp 3653 4459 2137
mp 3781 2137 4460
intro 4461
gen 4462
mp 3655 2137 4463
intro 4464
dne 4465
mp 3747 2137 4466
intro 4467
gen 4468
mp 3658 3717 4469
intro 4470
dne 4471
intro 4472
mp 1107 2137 2137
intro 4474
intro 4475
mp 1834 2137 4476
intro 4477
dne 4478
mp 1107 4473 4479
intro 4480
mp 1833 2137 2137
intro 4482
intro 4483
mp 1834 2137 4484
intro 4485
dne 4486
mp 1833 4481 4487
intro 4488
mp 1835 2137 2137
intro 4490
intro 4491
mp 1837 2137 4492
intro 4493
dne 4494
mp 1835 4489 4495
intro 4496
mp 1692 2137 2137
intro 4498
intro 4499
mp 1837 2137 4500
intro 4501
dne 4502
mp 1692 4497 4503
intro 4504
mp 1838 4505 2137
mp 3633 2137 4506
intro 4507
gen 4508
mp 1840 2137 4509
intro 4510
dne 4511
mp 3599 2137 4512
intro 4513
gen 4514
mp 1843 2137 4515
intro 4516
dne 4517
intro 4518
gen 4519
gen 4520
gen 4521
mp 1875 3566 4522
intro 4523
imp 3573 750
imp 4525 89
imp 4526 89
imp 1692 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 3573 777
imp 4536 89
imp 4537 89
imp 1692 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 104
imp 4535 4547
all 4548
all 4549
imp 1828 4550
all 4551
imp 1696 1753
all 4553
all 4554
= 224 343
imp 4556 89
all 4557
imp 4558 89
+ 348 127
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4559 4565
imp 4566 89
imp 4567 89
imp 4555 4568
imp 4569 89
imp 4570 89
imp 1692 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4555 432
imp 4580 89
imp 4581 89
imp 1692 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 104
imp 4579 4591
all 4592
all 4593
ind 1828
imp 1696 1787
all 4596
all 4597
imp 4598 432
imp 4599 89
imp 4600 89
imp 1692 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 484
spec 1732 17 2137
spec 4610 1 4611
mp 4590 4612 2137
subst 1970 1 51 4613 2146
spec 4610 5 4611
mp 4579 4615 2137
subst 4177 51 1 4614 4616
intro 4617
intro 4618
gen 4619
gen 4620
mp 4594 4595 4621
imp 3891 2107
all 4623
all 4624
= 419 570
imp 4626 89
all 4627
imp 4628 89
+ 575 112
= 17 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 89
imp 4625 4638
imp 4639 89
imp 4640 89
imp 1692 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
* 1 127
= 17 4650
imp 4651 89
imp 4649 4652
imp 4653 89
imp 4654 89
all 4655
imp 3606 624
imp 4657 89
imp 4658 89
imp 1692 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
= 169 558
imp 4668 89
all 4669
imp 4670 89
imp 4671 2260
all 4672
all 4673
* 516 5
s 4675
= 419 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 112
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
imp 4689 89
imp 4674 4690
imp 4691 89
imp 4692 89
imp 1692 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
* 1 225
= 5 4702
imp 4703 89
imp 4701 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4667 4709
imp 1737 2260
all 4711
all 4712
imp 4713 1207
imp 4714 89
imp 4715 89
imp 1692 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
= 5 2722
imp 4725 89
imp 2329 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4724 4731
all 4732
spec 1812 112 2137
spec 4733 17 4734
spec 4710 5 4735
mp 4535 4736 2137
= 17 4702
imp 4738 89
imp 4701 4739
imp 4740 89
imp 4741 89
all 4742
imp 3606 1410
imp 4744 89
imp 4745 89
imp 1692 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 3673 89
imp 3720 4755
imp 4756 89
imp 4757 89
imp 1692 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 3980 2304
all 4767
all 4768
= 419 2855
imp 4770 89
all 4771
imp 4772 89
+ 2860 112
= 17 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
imp 4781 89
imp 4769 4782
imp 4783 89
imp 4784 89
imp 1692 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 4726
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4766 4798
imp 1737 2304
all 4800
all 4801
imp 4802 1207
imp 4803 89
imp 4804 89
imp 1692 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
* 5 2428
s 4814
+ 4815 1
= 4816 1702
imp 4817 89
all 4818
imp 4819 89
+ 1707 4814
= 127 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4820 4826
imp 4827 89
imp 292 4828
imp 1771 4829
all 4830
all 4831
imp 4832 706
imp 4833 89
imp 4834 89
imp 1692 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
* 1 515
= 5 4844
imp 4845 89
imp 4843 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4813 4851
all 4852
spec 1812 127 2137
spec 4853 112 4854
spec 4799 5 4855
mp 4754 4856 2137
= 112 17
= 127 1
* 17 567
= 4860 1
mp 4738 2137 2137
intro 4862
intro 4863
mp 4740 2137 4864
intro 4865
dne 4866
subst 2150 17 4702 4867 2342
= 4860 2722
= 224 4676
imp 4870 89
all 4871
imp 4872 89
+ 4681 127
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
imp 4881 89
imp 4674 4882
imp 4883 89
imp 4884 89
imp 1692 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
= 1370 2855
imp 4894 89
all 4895
imp 4896 89
+ 2860 225
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 4769 4906
imp 4907 89
imp 4908 89
imp 1692 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4793 4177
imp 4917 4918
= 169 1473
imp 4920 89
all 4921
imp 4922 89
imp 4923 4829
all 4924
all 4925
= 224 2893
imp 4927 89
all 4928
imp 4929 89
+ 2898 127
= 17 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4930 4936
imp 4937 89
imp 4938 89
imp 4926 4939
imp 4940 89
imp 4941 89
imp 1692 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
= 419 2893
imp 4951 89
all 4952
imp 4953 89
+ 2898 112
= 17 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4954 4960
imp 4961 89
imp 4962 89
imp 4926 4963
imp 4964 89
imp 4965 89
imp 1692 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 104
imp 4950 4975
all 4976
spec 4977 5 2137
spec 4919 1 4978
= 112 1876
imp 4980 89
imp 4893 4981
mp 4893 2137 2137
intro 4983
intro 4984
mp 4982 2137 4985
intro 4986
dne 4987
mp 4893 4979 4988
mp 4701 2137 2137
intro 4990
intro 4991
mp 4740 2137 4992
intro 4993
dne 4994
mp 4701 4989 4995
refl 1876
law 4997
subst 4869 5 1 4996 4998
subst 4861 4702 17 4868 4999
mp 4980 2137 2137
intro 5001
intro 5002
mp 4982 2137 5003
intro 5004
dne 5005
subst 4859 1876 17 5000 5006
mp 4858 2137 5007
intro 5008
gen 5009
mp 4743 4857 5010
intro 5011
dne 5012
mp 37 2137 5013
intro 5014
gen 5015
mp 4656 4737 5016
intro 5017
dne 5018
intro 5019
intro 5020
gen 5021
gen 5022
intro 5023
gen 5024
mp 4552 4622 5025
gen 5026
mp 1830 4524 5027
intro 5028
imp 4656 89
= 112 4702
imp 5031 89
imp 4701 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
* 226 17
s 5038
= 7 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 5
= 112 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
imp 5052 89
all 5053
imp 3795 89
all 5055
imp 5056 89
all 5057
spec 513 5 2137
spec 5058 1 5059
spec 511 112 5060
= 127 2722
imp 5062 89
imp 4793 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
spec 5066 1 2137
= 127 1685
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 1684 5074
imp 5075 89
= 567 285
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 283 5081
imp 5082 89
= 567 2099
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 2098 5088
imp 5089 89
imp 5083 5090
imp 3891 5091
all 5092
all 5093
= 169 570
imp 5095 89
all 5096
imp 5097 89
+ 575 17
= 127 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 89
imp 5094 5107
imp 5108 89
imp 5109 89
imp 5076 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
spec 4699 17 2137
= 358 3864
imp 5117 89
all 5118
imp 5119 89
+ 3869 51
= 112 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5120 5126
imp 5127 89
* 1700 127
s 5129
= 1774 5130
imp 5131 89
all 5132
imp 5133 89
* 1 5130
+ 5135 1772
= 225 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5134 5141
imp 5142 89
imp 1173 5143
imp 1771 5144
all 5145
all 5146
imp 5147 5053
imp 5148 89
imp 5149 89
imp 5128 5150
imp 5151 89
spec 5113 5 2137
mp 5128 2137 2137
= 419 725
imp 5155 89
all 5156
imp 5157 89
= 7 904
imp 5159 89
all 5160
imp 5161 89
* 1 904
+ 5163 5
= 567 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
* 374 225
s 5172
= 2094 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 2092
= 567 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 5171 5186
imp 5158 5187
* 1700 567
s 5189
= 2247 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 2245
= 515 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
imp 1031 5203
imp 3677 5204
all 5205
spec 5206 5 2137
spec 5188 1 5207
= 2637 516
imp 5209 89
all 5210
imp 5211 89
= 419 655
imp 5213 89
all 5214
imp 5215 89
+ 655 1
= 5217 5
imp 5218 89
all 5219
imp 5220 89
imp 5221 3528
imp 5216 5222
spec 3541 567 3542
spec 5223 568 5224
mp 1771 5225 2137
spec 102 567 2137
mp 5212 5226 5227
mp 3570 5208 5228
mp 1173 5229 2137
intro 5230
intro 5231
gen 5232
gen 5233
mp 5147 2137 5234
mp 5052 5235 2137
intro 5236
mp 5149 5154 5237
intro 5238
mp 5152 5153 5239
intro 5240
mp 5115 5116 5241
intro 5242
mp 4701 2137 5243
* 734 17
s 5245
= 1699 5246
imp 5247 89
all 5248
imp 5249 89
* 1 5246
+ 5251 1697
= 112 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5250 5257
imp 5258 89
= 224 5246
imp 5260 89
all 5261
imp 5262 89
+ 5251 127
= 112 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
* 608 112
s 5272
= 1370 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 225
= 127 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
= 7 5273
imp 5287 89
all 5288
imp 5289 89
+ 5278 5
= 127 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 4859
imp 5286 5299
* 517 127
s 5301
= 169 5302
imp 5303 89
all 5304
imp 5305 89
* 1 5302
+ 5307 17
= 225 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5306 5313
imp 5314 89
= 7 5302
imp 5316 89
all 5317
imp 5318 89
+ 5307 5
= 225 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 5327 104
imp 5315 5328
all 5329
= 169 904
imp 5331 89
all 5332
imp 5333 89
+ 5163 17
= 567 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 5171 104
imp 5342 5343
all 5344
all 5345
= 515 314
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 312 5351
imp 5352 89
= 515 326
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 325 5358
imp 5359 89
imp 5360 104
imp 5353 5361
all 5362
all 5363
all 5364
spec 339 17 2137
spec 5365 5 5366
spec 5346 223 5367
spec 5330 112 5368
spec 5300 4702 5369
mp 5271 5370 2137
= 1370 226
imp 5372 89
all 5373
imp 5374 89
= 2205 568
imp 5376 89
all 5377
imp 5378 89
* 568 112
s 5380
= 7 5381
imp 5382 89
all 5383
imp 5384 89
* 1 5381
+ 5386 5
= 127 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5385 5392
imp 5393 89
= 1740 5273
imp 5395 89
all 5396
imp 5397 89
+ 5278 1738
= 127 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5398 5404
imp 5405 89
imp 5394 5406
imp 5379 5407
imp 3570 5144
all 5409
spec 5410 127 2137
spec 5408 1 5411
spec 92 223 2137
mp 5375 5412 5413
mp 5052 5414 2137
mp 5259 5371 5415
mp 5031 5244 5416
intro 5417
mp 5034 5069 5418
intro 5419
mp 5068 2137 5420
intro 5421
gen 5422
mp 5054 5061 5423
intro 5424
dne 5425
intro 5426
mp 1206 2137 2137
intro 5428
intro 5429
mp 1757 2137 5430
intro 5431
dne 5432
mp 1206 5427 5433
intro 5434
mp 1756 2137 2137
intro 5436
intro 5437
mp 1757 2137 5438
intro 5439
dne 5440
mp 1756 5435 5441
intro 5442
mp 1758 2137 2137
intro 5444
intro 5445
mp 1760 2137 5446
intro 5447
dne 5448
mp 1758 5443 5449
intro 5450
mp 1760 2137 4500
intro 5452
dne 5453
mp 1692 5451 5454
intro 5455
mp 1761 5456 2137
mp 5037 2137 5457
intro 5458
gen 5459
mp 1763 2137 5460
intro 5461
dne 5462
mp 5030 2137 5463
intro 5464
gen 5465
mp 1766 2137 5466
intro 5467
dne 5468
intro 5469
gen 5470
gen 5471
gen 5472
mp 1813 5029 5473
intro 5474
= 5 51
= 17 51
= 224 3864
imp 5478 89
all 5479
imp 5480 89
+ 3869 127
= 112 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5481 5487
imp 5488 89
imp 3877 2241
imp 5489 5490
= 169 3826
imp 5492 89
all 5493
imp 5494 89
+ 3831 17
= 127 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
= 7 3826
imp 5504 89
all 5505
imp 5506 89
+ 3831 5
= 127 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5507 5513
imp 5514 89
imp 5515 104
imp 5503 5516
all 5517
= 567 314
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 312 5523
imp 5524 89
= 567 326
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 325 5530
imp 5531 89
imp 5532 104
imp 5525 5533
all 5534
all 5535
all 5536
spec 339 5 2137
spec 5537 1 5538
spec 337 0 5539
spec 5518 17 5540
spec 5491 51 5541
mp 431 5542 2137
mp 1692 5543 2137
intro 5544
mp 431 2137 2137
intro 5546
intro 5547
mp 1720 2137 5548
intro 5549
dne 5550
mp 431 5545 5551
intro 5552
mp 1719 2137 2137
intro 5554
intro 5555
mp 1720 2137 5556
intro 5557
dne 5558
mp 1719 5553 5559
intro 5560
mp 1721 2137 2137
intro 5562
intro 5563
mp 1723 2137 5564
intro 5565
dne 5566
mp 1721 5561 5567
intro 5568
mp 1723 2137 4500
intro 5570
dne 5571
mp 1692 5569 5572
intro 5573
mp 1724 5574 2137
mp 5477 2137 5575
intro 5576
gen 5577
mp 1726 2137 5578
intro 5579
dne 5580
mp 5476 2137 5581
intro 5582
gen 5583
mp 1729 2137 5584
intro 5585
dne 5586
intro 5587
gen 5588
gen 5589
mp 1733 5475 5590
intro 5591
+ 2961 1590
s 5593
+ 5594 1
= 5595 2588
imp 5596 89
all 5597
imp 5598 89
+ 2593 5593
= 17 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5607 89
imp 2586 5608
imp 5609 89
imp 5610 89
imp 373 5611
imp 5612 89
imp 5613 89
imp 356 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
+ 17 17
s 5623
* 357 17
s 5625
+ 112 112
s 5627
= 5628 1
+ 51 5623
* 357 112
s 5631
= 1 5632
= 5632 1
+ 5623 51
+ 5627 51
= 5636 1
+ 51 17
+ 17 5638
+ 112 341
+ 51 113
= 5640 5641
+ 127 8
+ 5 128
= 5643 5644
all 5645
spec 34 17 2137
spec 5646 51 5647
spec 5642 17 5648
+ 17 51
+ 17 5650
+ 112 51
+ 112 5652
= 5653 113
+ 1 112
= 113 5655
spec 15 17 2137
spec 5656 51 5657
refl 5651
law 5659
subst 5654 5650 5638 5658 5660
+ 5627 1
+ 112 113
= 5662 5663
+ 127 5
+ 5665 1
= 5666 5643
all 5667
spec 23 17 2137
spec 5668 17 5669
spec 5664 51 5670
subst 5637 5651 5639 5661 5671
subst 5637 5639 5630 5649 5672
= 1 5636
+ 5623 0
s 5675
+ 5627 0
s 5677
= 5678 193
add0 5623
law 5680
refl 5676
law 5682
subst 5679 5675 5623 5681 5683
addS 5623 0
law 5685
subst 5637 5676 5624 5684 5686
refl 5635
law 5688
subst 5674 5635 5624 5687 5689
= 5632 193
= 5631 1
* 2688 17
* 2688 112
= 5694 1
+ 3863 3863
+ 3825 3825
= 5697 1
+ 17 3863
+ 112 3825
= 5700 113
spec 56 17 2137
refl 5699
law 5703
subst 5701 3863 17 5702 5704
+ 1 3825
= 5697 5706
refl 5696
law 5708
subst 5707 3863 17 5702 5709
subst 5698 5699 5623 5705 5710
spec 2712 17 2719
subst 5695 5696 5623 5711 5712
= 5631 1802
refl 5625
law 5715
subst 5714 357 2688 2739 5716
subst 5692 5693 5623 5713 5717
refl 5626
law 5719
subst 5691 5625 5623 5718 5720
subst 5634 5624 5635 5690 5721
subst 5634 5635 5630 5673 5722
subst 5633 5626 5630 5723 5720
subst 5629 5635 5630 5673 5690
subst 5629 5630 5626 5724 5725
+ 655 655
s 5727
= 375 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 414
all 5733
all 5734
all 5735
s 2668
* 5737 5
s 5738
= 1594 5739
imp 5740 89
all 5741
imp 5742 89
* 1 5739
+ 5744 1592
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5743 5750
imp 5751 89
imp 5752 89
imp 5736 5753
imp 5754 89
imp 5755 89
imp 373 5756
imp 5757 89
imp 5758 89
imp 356 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
s 5728
= 375 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 414
all 5773
all 5774
all 5775
s 5737
* 5777 5
s 5778
= 1641 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 1639
= 17 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
imp 5792 89
imp 5776 5793
imp 5794 89
imp 5795 89
imp 373 5796
imp 5797 89
imp 5798 89
imp 356 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5767 5808
+ 558 558
s 5810
= 375 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 414
all 5816
all 5817
all 5818
+ 2961 1637
s 5820
+ 5821 1
s 2627
s 5823
* 5824 5
s 5825
= 5822 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 5820
= 17 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 5839 89
imp 5819 5840
imp 5841 89
imp 5842 89
imp 373 5843
imp 5844 89
imp 5845 89
imp 356 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
s 5811
= 375 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 414
all 5860
all 5861
all 5862
* 127 3002
+ 3001 5864
s 5865
+ 5866 1
s 5824
* 5868 5
s 5869
= 5867 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 5865
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 5883 89
imp 5863 5884
imp 5885 89
imp 5886 89
imp 373 5887
imp 5888 89
imp 5889 89
imp 356 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5854 5899
imp 5900 89
imp 638 5901
imp 1397 5902
= 375 2244
imp 5904 89
all 5905
imp 5906 89
imp 5907 414
all 5908
all 5909
all 5910
imp 5911 4882
imp 5912 89
imp 5913 89
imp 373 5914
imp 5915 89
imp 5916 89
imp 356 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
= 375 3051
imp 5926 89
all 5927
imp 5928 89
imp 5929 414
all 5930
all 5931
all 5932
imp 5933 4755
imp 5934 89
imp 5935 89
imp 373 5936
imp 5937 89
imp 5938 89
imp 356 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
+ 2244 2244
s 5948
= 375 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 414
all 5954
all 5955
all 5956
* 567 127
+ 5958 3001
s 5959
+ 5960 1
+ 515 515
s 5962
s 5963
* 5964 5
s 5965
= 5961 5966
imp 5967 89
all 5968
imp 5969 89
* 1 5966
+ 5971 5959
= 17 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5970 5977
imp 5978 89
imp 5979 89
imp 5957 5980
imp 5981 89
imp 5982 89
imp 373 5983
imp 5984 89
imp 5985 89
imp 356 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
s 5949
= 375 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 414
all 6000
all 6001
all 6002
* 225 1274
+ 1485 6004
s 6005
+ 6006 1
s 5964
* 6008 5
s 6009
= 6007 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 6005
= 17 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
imp 6023 89
imp 6003 6024
imp 6025 89
imp 6026 89
imp 373 6027
imp 6028 89
imp 6029 89
imp 356 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 5994 6039
imp 6040 89
imp 5947 6041
imp 5925 6042
all 6043
+ 2428 655
s 6045
= 375 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 414
all 6051
all 6052
all 6053
* 655 127
+ 6055 1485
s 6056
+ 6057 1
+ 558 225
s 6059
s 6060
* 6061 5
s 6062
= 6058 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 6056
= 17 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6076 89
imp 6054 6077
imp 6078 89
imp 6079 89
imp 373 6080
imp 6081 89
imp 6082 89
imp 356 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
s 6046
= 375 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 414
all 6097
all 6098
all 6099
* 655 112
+ 6101 1532
s 6102
+ 6103 1
s 6061
* 6105 5
s 6106
= 6104 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 6102
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
imp 6120 89
imp 6100 6121
imp 6122 89
imp 6123 89
imp 373 6124
imp 6125 89
imp 6126 89
imp 356 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6091 6136
imp 6137 89
imp 791 6138
imp 693 6139
all 6140
all 6141
all 6142
imp 638 6143
imp 1397 6144
+ 2502 655
s 6146
= 375 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 414
all 6152
all 6153
all 6154
+ 2244 225
s 6156
s 6157
* 6158 5
s 6159
= 1488 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 1486
= 17 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
imp 6173 89
imp 6155 6174
imp 6175 89
imp 6176 89
imp 373 6177
imp 6178 89
imp 6179 89
imp 356 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
s 6147
= 375 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 414
all 6194
all 6195
all 6196
s 6158
* 6198 5
s 6199
= 1535 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 1533
= 17 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
imp 6213 89
imp 6197 6214
imp 6215 89
imp 6216 89
imp 373 6217
imp 6218 89
imp 6219 89
imp 356 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6188 6229
imp 6230 89
imp 791 6231
imp 693 6232
all 6233
all 6234
all 6235
imp 5947 6236
imp 5925 6237
all 6238
spec 1578 17 2137
spec 6239 5 6240
spec 6145 1 6241
mp 693 6242 2137
mp 791 6243 2137
spec 1573 17 6244
spec 6044 5 6245
spec 5903 1 6246
mp 693 6247 2137
mp 791 6248 2137
mp 5767 2137 2137
intro 6250
intro 6251
mp 5809 6249 6252
intro 6253
dne 6254
subst 5622 5624 5626 5726 6255
mp 1627 2137 6256
* 225 127
+ 225 127
* 127 6259
+ 6258 6260
s 6261
+ 6262 1
= 6263 2588
imp 6264 89
all 6265
imp 6266 89
+ 2593 6261
= 17 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6267 6273
imp 6274 89
imp 6275 89
imp 2586 6276
imp 6277 89
imp 6278 89
imp 373 6279
imp 6280 89
imp 6281 89
imp 356 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
s 5624
s 5626
s 5628
= 6293 1
+ 51 5630
s 5632
= 1 6296
= 6296 1
+ 5630 51
+ 51 5627
+ 6300 51
= 6301 1
+ 51 5635
+ 51 5636
= 6304 341
refl 6303
law 6306
subst 6305 5635 5630 5673 6307
+ 6300 1
+ 51 5662
= 6309 6310
+ 2713 1
+ 51 8
= 6312 6313
all 6314
spec 23 51 2137
spec 6315 5623 6316
spec 6311 51 6317
subst 6302 6303 6295 6308 6318
s 5630
= 1 6301
+ 5630 0
s 6322
+ 6300 0
s 6324
= 6325 193
add0 5630
law 6327
refl 6323
law 6329
subst 6326 6322 5630 6328 6330
addS 5630 0
law 6332
subst 6302 6323 6320 6331 6333
refl 6299
law 6335
subst 6321 6299 6320 6334 6336
= 6296 193
refl 6292
law 6339
subst 6338 5626 5630 5723 6340
subst 6298 6320 6299 6337 6341
subst 6298 6299 6295 6319 6342
subst 6297 6292 6295 6343 6340
= 6293 193
refl 6291
law 6346
subst 6345 5624 5630 5725 6347
subst 6294 6320 6299 6337 6348
subst 6294 6299 6295 6319 6349
subst 6294 6295 6292 6344 6350
mp 5807 2137 2137
intro 6352
intro 6353
mp 5809 6249 6354
intro 6355
dne 6356
subst 6290 6291 6292 6351 6357
mp 1672 6257 6358
intro 6359
intro 6360
intro 6361
gen 6362
gen 6363
gen 6364
mp 1680 5592 6365
intro 6366
= 419 1236
imp 6368 89
all 6369
imp 6370 89
+ 1241 112
= 17 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6371 6377
imp 6378 89
imp 6379 89
imp 1230 6380
imp 6381 89
imp 6382 89
imp 373 6383
imp 6384 89
imp 6385 89
imp 356 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
+ 1473 725
s 6395
= 375 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 414
all 6401
all 6402
all 6403
+ 655 226
s 6405
s 6406
* 6407 5
s 6408
= 1488 6409
imp 6410 89
all 6411
imp 6412 89
* 1 6409
+ 6414 1486
= 17 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6413 6420
imp 6421 89
imp 6422 89
imp 6404 6423
imp 6424 89
imp 6425 89
imp 373 6426
imp 6427 89
imp 6428 89
imp 356 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
s 6396
= 375 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 414
all 6443
all 6444
all 6445
s 6407
* 6447 5
s 6448
= 1535 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 1533
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 6462 89
imp 6446 6463
imp 6464 89
imp 6465 89
imp 373 6466
imp 6467 89
imp 6468 89
imp 356 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6437 6478
imp 6479 89
imp 6394 6480
imp 764 6481
all 6482
all 6483
imp 1573 6484
all 6485
imp 418 4568
imp 6487 89
imp 6488 89
imp 373 6489
imp 6490 89
imp 6491 89
imp 356 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
+ 2244 0
s 6501
= 375 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 414
all 6507
all 6508
all 6509
+ 515 0
s 6511
s 6512
* 6513 5
s 6514
= 5961 6515
imp 6516 89
all 6517
imp 6518 89
* 1 6515
+ 6520 5959
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6519 6526
imp 6527 89
imp 6528 89
imp 6510 6529
imp 6530 89
imp 6531 89
imp 373 6532
imp 6533 89
imp 6534 89
imp 356 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
s 6502
= 375 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 414
all 6549
all 6550
all 6551
s 6513
* 6553 5
s 6554
= 6007 6555
imp 6556 89
all 6557
imp 6558 89
* 1 6555
+ 6560 6005
= 17 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6559 6566
imp 6567 89
imp 6568 89
imp 6552 6569
imp 6570 89
imp 6571 89
imp 373 6572
imp 6573 89
imp 6574 89
imp 356 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6543 6584
imp 6585 89
imp 483 6586
imp 6500 6587
all 6588
all 6589
ind 1573
+ 1473 0
s 6592
= 375 6593
imp 6594 89
all 6595
imp 6596 89
imp 6597 414
all 6598
all 6599
all 6600
+ 655 0
s 6602
s 6603
* 6604 5
s 6605
= 419 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 112
= 17 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
imp 6619 89
imp 6601 6620
imp 6621 89
imp 6622 89
imp 373 6623
imp 6624 89
imp 6625 89
imp 356 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
+ 148 70
+ 146 148
= 1 6636
* 127 1
+ 6638 148
= 6639 112
spec 447 5 2137
mp 6500 6641 2137
subst 4215 5 0 6642 4217
* 127 0
+ 6644 817
= 6645 112
spec 485 1 2137
mp 483 6647 2137
subst 1970 1 51 6648 2146
* 112 51
+ 6644 6650
= 6651 1
+ 0 17
spec 3 17 2137
* 17 51
+ 0 6655
+ 0 6650
= 6657 2
spec 53 17 2137
refl 6656
law 6660
subst 6658 6655 17 6659 6661
+ 1 6650
= 6651 6663
* 112 0
mul0 112
law 6666
+ 6665 6655
refl 6668
law 6669
subst 6664 6665 0 6667 6670
subst 6652 6656 6653 6662 6671
subst 6652 6653 17 6654 6672
subst 6646 51 1 6649 6673
subst 6640 0 5 6643 6674
refl 6635
law 6676
subst 6637 6635 17 6675 6677
= 2205 2588
imp 6679 89
all 6680
imp 6681 89
+ 2593 567
= 17 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 2586 6691
imp 6692 89
imp 6693 89
imp 373 6694
imp 6695 89
imp 6696 89
imp 356 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
+ 127 0
s 6706
= 226 1
+ 51 127
= 1 3231
= 3231 1
+ 127 51
+ 225 1
+ 1 225
= 6713 6714
spec 15 127 2137
spec 6715 51 6716
= 1 2644
= 2644 1
= 3231 193
add0 127
law 6721
refl 6707
law 6723
subst 6720 6706 127 6722 6724
addS 127 0
law 6726
subst 6719 6707 223 6725 6727
refl 6712
law 6729
subst 6718 6712 223 6728 6730
subst 6711 223 6712 6731 6725
subst 6711 6712 6709 6717 6732
subst 6710 6707 6709 6733 6724
subst 6708 6712 6709 6717 6731
subst 6708 6709 6707 6734 6735
subst 6705 223 6707 6736 2137
subst 6634 17 6635 6678 6737
mp 6543 2137 6738
s 6593
= 375 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 414
all 6745
all 6746
all 6747
s 6604
* 6749 5
s 6750
= 419 6751
imp 6752 89
all 6753
imp 6754 89
* 1 6751
+ 6756 112
= 17 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6755 6762
imp 6763 89
imp 6764 89
imp 6748 6765
imp 6766 89
imp 6767 89
imp 373 6768
imp 6769 89
imp 6770 89
imp 356 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
+ 112 17
+ 817 68
* 127 5
* 112 18
+ 6782 6783
= 1 6784
* 112 13
+ 6782 6786
= 6787 1274
* 112 2
+ 6638 6789
= 6790 1274
* 127 51
* 112 3491
+ 6792 6793
= 6794 1
+ 17 112
= 1 1274
+ 1 127
= 128 6798
spec 15 112 2137
spec 6799 17 6800
refl 6780
law 6802
subst 6797 6780 6796 6801 6803
* 17 3491
+ 112 6805
+ 127 6793
= 6807 128
= 6793 1
= 6793 817
refl 6805
law 6811
subst 6810 3491 51 3492 6812
subst 6809 6655 17 6659 6813
refl 6806
law 6815
subst 6808 6805 17 6814 6816
+ 1 6793
= 6794 6818
spec 53 112 2137
+ 6650 6805
refl 6821
law 6822
subst 6819 6650 112 6820 6823
subst 6795 6806 6780 6817 6824
subst 6795 6780 6796 6801 6825
subst 6795 6796 6780 6804 6826
subst 6791 51 1 6649 6827
subst 6788 0 5 6643 6828
refl 6781
law 6830
subst 6785 6781 6780 6829 6831
+ 515 567
s 6833
+ 6834 1
= 6835 2588
imp 6836 89
all 6837
imp 6838 89
+ 2593 6833
= 17 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
imp 6847 89
imp 2586 6848
imp 6849 89
imp 6850 89
imp 373 6851
imp 6852 89
imp 6853 89
imp 356 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
s 6707
= 734 1
+ 51 6709
s 3231
= 1 6866
= 6866 1
+ 6709 51
+ 2630 51
= 6870 1
+ 51 6712
+ 51 2644
= 6873 341
refl 6872
law 6875
subst 6874 6712 6709 6717 6876
+ 2630 1
+ 51 6713
= 6878 6879
spec 6315 127 6316
spec 6880 51 6881
subst 6871 6872 6865 6877 6882
s 6709
= 1 6870
+ 6709 0
s 6886
+ 2630 0
s 6888
= 6889 193
add0 6709
law 6891
refl 6887
law 6893
subst 6890 6886 6709 6892 6894
addS 6709 0
law 6896
subst 6871 6887 6884 6895 6897
refl 6869
law 6899
subst 6885 6869 6884 6898 6900
= 6866 193
refl 6863
law 6903
subst 6902 6707 6709 6733 6904
subst 6868 6884 6869 6901 6905
subst 6868 6869 6865 6883 6906
subst 6867 6863 6865 6907 6904
= 734 193
refl 526
law 6910
subst 6909 223 6709 6735 6911
subst 6864 6884 6869 6901 6912
subst 6864 6869 6865 6883 6913
subst 6864 6865 6863 6908 6914
= 1370 3660
imp 6916 89
all 6917
imp 6918 89
+ 3665 225
= 17 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6919 6925
imp 6926 89
imp 6927 89
imp 5933 6928
imp 6929 89
imp 6930 89
imp 373 6931
imp 6932 89
imp 6933 89
imp 356 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
= 2205 4676
imp 6943 89
all 6944
imp 6945 89
+ 4681 567
= 17 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 6954 89
imp 5911 6955
imp 6956 89
imp 6957 89
imp 373 6958
imp 6959 89
imp 6960 89
imp 356 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
= 2400 2855
imp 6970 89
all 6971
imp 6972 89
+ 2860 515
= 17 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 89
imp 2853 6982
imp 6983 89
imp 6984 89
imp 373 6985
imp 6986 89
imp 6987 89
imp 356 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
= 419 2817
imp 6997 89
all 6998
imp 6999 89
+ 2822 112
= 17 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 7000 7006
imp 7007 89
imp 7008 89
imp 2815 7009
imp 7010 89
imp 7011 89
imp 373 7012
imp 7013 89
imp 7014 89
imp 356 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
s 2807
= 375 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 414
all 7029
all 7030
all 7031
+ 515 112
s 7033
+ 7034 1
s 1222
* 7036 5
s 7037
= 7035 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 7033
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
imp 7051 89
imp 7032 7052
imp 7053 89
imp 7054 89
imp 373 7055
imp 7056 89
imp 7057 89
imp 356 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7023 7066
imp 6996 7067
imp 2891 4939
imp 7069 89
imp 7070 89
imp 373 7071
imp 7072 89
imp 7073 89
imp 356 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
s 2922
= 375 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 414
all 7088
all 7089
all 7090
s 1425
* 7092 5
s 7093
= 1276 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 1274
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 7107 89
imp 7091 7108
imp 7109 89
imp 7110 89
imp 373 7111
imp 7112 89
imp 7113 89
imp 356 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 2960 7122
imp 7082 7123
all 7124
spec 1307 127 2137
spec 7125 112 7126
spec 7068 17 7127
mp 6969 7128 2137
mp 6942 7129 2137
subst 6862 526 6863 6915 7130
subst 6779 6780 6781 6832 7131
mp 6583 6739 7132
intro 7133
intro 7134
intro 7135
gen 7136
gen 7137
mp 6590 6591 7138
imp 566 4638
imp 7140 89
imp 7141 89
imp 373 7142
imp 7143 89
imp 7144 89
imp 356 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
spec 1368 17 2137
+ 2428 599
s 7157
= 375 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 414
all 7163
all 7164
all 7165
* 655 225
+ 7167 1484
s 7168
+ 7169 1
+ 558 568
s 7171
s 7172
* 7173 5
s 7174
= 7170 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 7168
= 17 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
imp 7188 89
imp 7166 7189
imp 7190 89
imp 7191 89
imp 373 7192
imp 7193 89
imp 7194 89
imp 356 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
s 7158
= 375 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 414
all 7209
all 7210
all 7211
* 515 6259
+ 6055 7213
s 7214
+ 7215 1
s 7173
* 7217 5
s 7218
= 7216 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 7214
= 17 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
imp 7232 89
imp 7212 7233
imp 7234 89
imp 7235 89
imp 373 7236
imp 7237 89
imp 7238 89
imp 356 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7203 7248
imp 7249 89
+ 2428 558
s 7251
= 375 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 414
all 7257
all 7258
all 7259
* 515 225
+ 6101 7261
s 7262
+ 7263 1
+ 558 567
s 7265
s 7266
* 7267 5
s 7268
= 7264 7269
imp 7270 89
all 7271
imp 7272 89
* 1 7269
+ 7274 7262
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
imp 7282 89
imp 7260 7283
imp 7284 89
imp 7285 89
imp 373 7286
imp 7287 89
imp 7288 89
imp 356 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
s 7252
= 375 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 414
all 7303
all 7304
all 7305
+ 112 225
* 515 7307
+ 7167 7308
s 7309
+ 7310 1
s 7267
* 7312 5
s 7313
= 7311 7314
imp 7315 89
all 7316
imp 7317 89
* 1 7314
+ 7319 7309
= 17 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
imp 7327 89
imp 7306 7328
imp 7329 89
imp 7330 89
imp 373 7331
imp 7332 89
imp 7333 89
imp 356 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7297 7343
imp 7344 89
+ 2502 3051
s 7346
= 375 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 414
all 7352
all 7353
all 7354
+ 2244 516
s 7356
s 7357
* 7358 5
s 7359
= 419 7360
imp 7361 89
all 7362
imp 7363 89
* 1 7360
+ 7365 112
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7364 7371
imp 7372 89
imp 7373 89
imp 7355 7374
imp 7375 89
imp 7376 89
imp 373 7377
imp 7378 89
imp 7379 89
imp 356 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
* 225 17
* 127 42
+ 7389 7390
+ 7389 6782
+ 1485 7389
= 1 7393
* 225 1
+ 1485 7395
+ 5 112
* 225 7397
+ 1485 7398
= 7396 7399
= 224 1436
imp 7401 89
all 7402
imp 7403 89
+ 1441 127
= 17 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
imp 7412 89
imp 1433 7413
imp 7414 89
imp 7415 89
imp 373 7416
imp 7417 89
imp 7418 89
imp 356 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
= 1370 610
imp 7428 89
all 7429
imp 7430 89
+ 615 225
= 17 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7431 7437
imp 7438 89
imp 7439 89
imp 607 7440
imp 7441 89
imp 7442 89
imp 373 7443
imp 7444 89
imp 7445 89
imp 356 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
= 2205 3660
imp 7455 89
all 7456
imp 7457 89
+ 3665 567
= 17 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 89
imp 5933 7467
imp 7468 89
imp 7469 89
imp 373 7470
imp 7471 89
imp 7472 89
imp 356 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
= 375 3091
imp 7482 89
all 7483
imp 7484 89
imp 7485 414
all 7486
all 7487
all 7488
s 517
* 7490 5
s 7491
= 419 7492
imp 7493 89
all 7494
imp 7495 89
* 1 7492
+ 7497 112
= 17 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7496 7503
imp 7504 89
imp 7505 89
imp 7489 7506
imp 7507 89
imp 7508 89
imp 373 7509
imp 7510 89
imp 7511 89
imp 356 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
= 1 7397
imp 7520 7521
imp 7481 7522
imp 5925 7523
imp 2853 4906
imp 7525 89
imp 7526 89
imp 373 7527
imp 7528 89
imp 7529 89
imp 356 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
= 224 2817
imp 7539 89
all 7540
imp 7541 89
+ 2822 127
= 17 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7542 7548
imp 7549 89
imp 7550 89
imp 2815 7551
imp 7552 89
imp 7553 89
imp 373 7554
imp 7555 89
imp 7556 89
imp 356 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
= 419 7038
imp 7566 89
all 7567
imp 7568 89
+ 7043 112
= 17 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7569 7575
imp 7576 89
imp 7577 89
imp 7032 7578
imp 7579 89
imp 7580 89
imp 373 7581
imp 7582 89
imp 7583 89
imp 356 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 1465
imp 7565 7593
imp 7538 7594
all 7595
= 224 2932
imp 7597 89
all 7598
imp 7599 89
+ 2937 127
= 17 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7600 7606
imp 7607 89
imp 7608 89
imp 2930 7609
imp 7610 89
imp 7611 89
imp 373 7612
imp 7613 89
imp 7614 89
imp 356 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
= 419 7094
imp 7624 89
all 7625
imp 7626 89
+ 7099 112
= 17 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7627 7633
imp 7634 89
imp 7635 89
imp 7091 7636
imp 7637 89
imp 7638 89
imp 373 7639
imp 7640 89
imp 7641 89
imp 356 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 1465
imp 7623 7651
imp 2921 7652
all 7653
all 7654
spec 1471 112 2137
spec 7655 1 7656
spec 7596 17 7657
spec 7524 5 7658
mp 7153 7659 2137
mp 7454 7660 2137
mp 7427 7661 2137
subst 4215 5 42 7662 4217
refl 7391
law 7664
subst 7400 42 5 7663 7665
refl 7392
law 7667
subst 7394 7392 7391 7666 7668
* 558 567
* 655 2769
+ 7670 7671
s 7672
+ 7673 1
= 7674 2588
imp 7675 89
all 7676
imp 7677 89
+ 2593 7672
= 17 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
imp 7686 89
imp 2586 7687
imp 7688 89
imp 7689 89
imp 373 7690
imp 7691 89
imp 7692 89
imp 356 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
+ 567 112
s 7702
s 7703
+ 567 246
s 7705
+ 515 127
s 7707
s 7708
= 7709 1
+ 112 567
+ 51 7711
+ 51 7712
+ 515 223
s 7714
= 1 7715
= 7715 1
+ 7712 51
+ 127 515
+ 51 7719
+ 7720 51
= 7721 1
+ 7711 51
+ 51 7723
+ 7719 51
+ 51 7725
= 7726 341
= 7725 1
+ 51 567
+ 112 7729
+ 127 341
+ 51 128
= 7731 7732
+ 225 8
+ 5 6713
= 7734 7735
all 7736
spec 34 112 2137
spec 7737 51 7738
spec 7733 567 7739
+ 112 2646
+ 515 51
+ 127 7742
= 7743 128
+ 1 515
= 2637 7745
spec 15 567 2137
spec 7746 51 7747
refl 7741
law 7749
subst 7744 2646 7729 7748 7750
+ 7719 1
+ 127 2637
= 7752 7753
+ 980 1
= 7755 7734
all 7756
spec 23 112 2137
spec 7757 567 7758
spec 7754 51 7759
subst 7728 7741 7730 7751 7760
subst 7728 7730 7712 7740 7761
refl 7724
law 7763
subst 7727 7723 7712 7762 7764
+ 7720 1
+ 51 7752
= 7766 7767
spec 6315 7711 6316
spec 7768 51 7769
subst 7722 7724 7713 7765 7770
s 7712
= 1 7721
+ 7712 0
s 7774
+ 7720 0
s 7776
= 7777 193
add0 7712
law 7779
refl 7775
law 7781
subst 7778 7774 7712 7780 7782
addS 7712 0
law 7784
subst 7722 7775 7772 7783 7785
refl 7718
law 7787
subst 7773 7718 7772 7786 7788
= 7715 193
= 7714 1
+ 51 112
+ 567 7792
+ 515 6709
= 7794 1
+ 51 7702
+ 51 7707
= 7797 341
spec 7746 112 7747
refl 7796
law 7800
subst 7798 7702 7711 7799 7801
+ 515 341
+ 51 2637
= 7803 7804
+ 655 8
+ 5 5217
= 7806 7807
all 7808
spec 34 567 2137
spec 7809 51 7810
spec 7805 112 7811
subst 7795 7796 7712 7802 7812
= 7714 2637
= 223 1
spec 6799 51 6800
= 1 6712
= 6712 1
+ 112 0
s 7819
= 6707 193
add0 112
law 7822
refl 7820
law 7824
subst 7821 7819 112 7823 7825
addS 112 0
law 7827
subst 7818 7820 246 7826 7828
refl 5652
law 7830
subst 7817 5652 246 7829 7831
subst 7815 5652 7792 7816 7832
refl 7705
law 7834
subst 7814 246 7792 7833 7835
subst 7791 7793 7712 7813 7836
refl 7706
law 7838
subst 7790 7705 7712 7837 7839
subst 7717 7772 7718 7789 7840
subst 7717 7718 7713 7771 7841
subst 7716 7706 7713 7842 7839
= 7709 193
= 7708 1
s 7711
= 1 7725
+ 7711 0
s 7848
+ 7719 0
s 7850
= 7851 193
add0 7711
law 7853
refl 7849
law 7855
subst 7852 7848 7711 7854 7856
addS 7711 0
law 7858
subst 7728 7849 7846 7857 7859
refl 7723
law 7861
subst 7847 7723 7846 7860 7862
= 7708 193
refl 7703
law 7865
subst 7864 7702 7711 7799 7866
subst 7845 7846 7723 7863 7867
subst 7845 7723 7712 7762 7868
refl 7704
law 7870
subst 7844 7703 7712 7869 7871
subst 7710 7772 7718 7789 7872
subst 7710 7718 7713 7771 7873
subst 7710 7713 7706 7843 7874
mp 7342 2137 2137
intro 7876
intro 7877
mp 7344 2137 7878
intro 7879
dne 7880
subst 7701 7704 7706 7875 7881
subst 7388 7391 7392 7669 7882
mp 7203 2137 7883
s 7347
= 375 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 414
all 7890
all 7891
all 7892
s 7358
* 7894 5
s 7895
= 419 7896
imp 7897 89
all 7898
imp 7899 89
* 1 7896
+ 7901 112
= 17 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7900 7907
imp 7908 89
imp 7909 89
imp 7893 7910
imp 7911 89
imp 7912 89
imp 373 7913
imp 7914 89
imp 7915 89
imp 356 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
+ 7395 146
+ 7925 7391
* 225 5
* 127 18
+ 7927 7928
* 567 17
* 225 6780
+ 7930 7931
= 1 7932
* 567 1
* 225 113
+ 7934 7935
* 567 5
+ 7937 3001
+ 7938 7399
= 7936 7939
* 567 7397
+ 112 7397
* 225 7942
+ 7941 7943
= 7944 1
* 17 225
+ 3691 7946
+ 3691 7947
+ 4702 7948
+ 4650 7949
= 1 7939
= 7939 1
+ 4702 3691
+ 4650 7947
+ 7953 7954
+ 1697 1845
* 112 567
+ 1845 7957
+ 1876 7958
+ 7956 7959
= 7960 1
+ 4650 7948
+ 4702 7962
+ 1876 1
+ 1697 7964
+ 1697 1
+ 1876 7966
= 7965 7967
* 17 515
+ 7969 8
+ 7969 1
+ 5 7971
= 7970 7972
all 7973
spec 34 4702 2137
spec 7974 4650 7975
spec 7968 7948 7976
+ 3691 7954
+ 4702 7978
+ 1845 7959
+ 1697 7980
= 7981 7966
+ 1845 7964
+ 1845 1
+ 1876 7984
= 7983 7985
+ 2768 8
+ 2768 1
+ 5 7988
= 7987 7989
all 7990
spec 34 3691 2137
spec 7991 4650 7992
spec 7986 7947 7993
refl 7979
law 7995
subst 7982 7978 7962 7994 7996
+ 7956 1
+ 1697 7984
= 7998 7999
+ 7969 5
+ 8001 1
= 8002 7970
all 8003
spec 23 4702 2137
spec 8004 3691 8005
spec 8000 7954 8006
subst 7961 7979 7963 7997 8007
subst 7961 7963 7950 7977 8008
+ 7953 7391
+ 7956 7399
= 8011 7998
= 7399 1
+ 4650 3691
+ 7946 8014
+ 1876 1845
+ 7957 8016
= 8017 1
+ 7946 3691
+ 4650 8019
+ 7957 1845
+ 1876 8021
= 8022 7964
+ 7957 1
+ 1 7957
= 8024 8025
spec 15 7946 2137
spec 8026 3691 8027
refl 8020
law 8029
subst 8023 8019 7947 8028 8030
+ 7957 7964
+ 1876 8024
= 8032 8033
* 127 515
+ 8035 8
+ 8035 1
+ 5 8037
= 8036 8038
all 8039
spec 34 7946 2137
spec 8040 4650 8041
spec 8034 3691 8042
subst 8018 8020 7954 8031 8043
+ 7946 7390
+ 7957 7398
= 8046 8024
= 7398 1
+ 6638 146
+ 7927 3001
= 8050 1
+ 4650 146
+ 1876 3001
= 8053 7964
= 7395 4702
spec 66 127 2137
spec 8055 17 8056
refl 8052
law 8058
subst 8054 146 3691 8057 8059
+ 1 3001
= 8050 8061
spec 8055 1 8056
refl 8049
law 8064
subst 8062 6638 4650 8063 8065
subst 8051 8052 8014 8060 8066
* 225 8
+ 7927 7395
= 8068 8069
* 567 8
+ 7937 7934
= 8071 8072
all 8073
spec 74 127 2137
spec 8074 1 8075
spec 8070 17 8076
subst 8048 8049 8014 8067 8077
refl 8045
law 8079
subst 8047 7390 8014 8078 8080
+ 1 7398
= 7399 8082
= 7934 2722
spec 66 225 2137
spec 8084 17 8085
subst 8083 7389 7946 8086 7665
subst 8013 8045 8015 8081 8087
subst 8013 8015 7954 8044 8088
refl 8010
law 8090
subst 8012 7391 7954 8089 8091
+ 1 7399
= 7939 8093
= 7938 1
+ 4702 146
+ 1697 3001
= 8097 7966
refl 8096
law 8099
subst 8098 146 3691 8057 8100
= 7938 8061
spec 8084 1 8085
refl 7925
law 8104
subst 8102 7395 4702 8103 8105
subst 8095 8096 7953 8101 8106
refl 7926
law 8108
subst 8094 7925 7953 8107 8109
subst 7952 8010 7955 8092 8110
subst 7952 7955 7950 8009 8111
subst 7951 7926 7950 8112 8109
+ 4702 7946
+ 3691 3691
+ 4650 8115
+ 8114 8116
+ 1697 7957
+ 1845 1845
+ 1876 8119
+ 8118 8120
= 8121 1
+ 7946 8116
+ 4702 8123
+ 7957 8120
+ 1697 8125
= 8126 7966
= 8125 1
+ 7946 8115
+ 4650 8129
+ 7957 8119
+ 1876 8131
= 8132 7964
= 8131 1
+ 3691 8019
+ 1845 8021
= 8136 7984
refl 8135
law 8138
subst 8137 8019 7947 8028 8139
+ 7957 7984
+ 1845 8024
= 8141 8142
spec 8040 3691 8041
spec 8143 3691 8144
subst 8134 8135 7948 8140 8145
refl 8130
law 8147
subst 8133 8129 7948 8146 8148
spec 8034 8115 8042
subst 8128 8130 7962 8149 8150
refl 8124
law 8152
subst 8127 8123 7962 8151 8153
+ 8118 1
+ 1697 8024
= 8155 8156
spec 8004 7946 8005
spec 8157 8116 8158
subst 8122 8124 7963 8154 8159
subst 8122 7963 7950 7977 8160
+ 17 42
* 127 8162
+ 8114 8163
+ 8118 7943
= 8165 8155
= 7943 1
+ 1 5623
* 127 8168
+ 5 5627
* 225 8170
= 8171 1
* 127 5623
+ 6638 8173
* 225 5627
+ 7927 8175
= 8176 1
+ 4650 8173
+ 1876 8175
= 8179 7964
= 8175 1
+ 146 146
+ 3001 3001
= 8183 1
+ 3691 146
+ 1845 3001
= 8186 7984
refl 8185
law 8188
subst 8187 146 3691 8057 8189
= 8183 8061
refl 8182
law 8192
subst 8191 146 3691 8057 8193
subst 8184 8185 8115 8190 8194
+ 3001 7395
= 7935 8196
spec 8074 17 8075
spec 8197 17 8198
subst 8181 8182 8115 8195 8199
refl 8178
law 8201
subst 8180 8173 8115 8200 8202
+ 1 8175
= 8176 8204
refl 8174
law 8206
subst 8205 6638 4650 8063 8207
subst 8177 8178 8116 8203 8208
spec 8070 5623 8076
subst 8172 8174 8116 8209 8210
= 7943 7395
+ 112 8
+ 5 113
= 8213 8214
spec 5646 1 5647
spec 8215 17 8216
refl 8163
law 8218
subst 8212 8162 8168 8217 8219
subst 8167 8169 8116 8211 8220
refl 8164
law 8222
subst 8166 8163 8116 8221 8223
+ 1 7943
= 7944 8225
* 225 42
= 7941 1
+ 7395 7389
+ 7937 1485
= 8230 1
+ 4702 7389
+ 1697 1485
= 8233 7966
refl 8232
law 8235
subst 8234 7389 7946 8086 8236
+ 1 1485
= 8230 8238
refl 8229
law 8240
subst 8239 7395 4702 8103 8241
subst 8231 8232 8114 8237 8242
* 515 8
* 515 5
* 515 1
+ 8245 8246
= 8244 8247
all 8248
spec 74 225 2137
spec 8249 1 8250
spec 8073 17 8251
subst 8228 8229 8114 8243 8252
+ 8227 8163
refl 8254
law 8255
subst 8226 8227 8114 8253 8256
subst 7945 8164 8117 8224 8257
subst 7945 8117 7950 8161 8258
subst 7945 7950 7926 8113 8259
subst 7940 42 5 7663 8260
refl 7929
law 8262
subst 7933 7929 7926 8261 8263
* 558 127
* 655 567
+ 8265 8266
+ 8267 7672
s 8268
+ 8269 1
= 8270 2588
imp 8271 89
all 8272
imp 8273 89
+ 2593 8268
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
imp 2586 8283
imp 8284 89
imp 8285 89
imp 373 8286
imp 8287 89
imp 8288 89
imp 356 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
s 7704
s 7706
s 7709
= 8300 1
+ 51 7713
s 7715
= 1 8303
= 8303 1
+ 7713 51
+ 51 7720
+ 8307 51
= 8308 1
+ 51 7718
+ 51 7721
= 8311 341
refl 8310
law 8313
subst 8312 7718 7713 7771 8314
+ 8307 1
+ 51 7766
= 8316 8317
spec 6315 7712 6316
spec 8318 51 8319
subst 8309 8310 8302 8315 8320
s 7713
= 1 8308
+ 7713 0
s 8324
+ 8307 0
s 8326
= 8327 193
add0 7713
law 8329
refl 8325
law 8331
subst 8328 8324 7713 8330 8332
addS 7713 0
law 8334
subst 8309 8325 8322 8333 8335
refl 8306
law 8337
subst 8323 8306 8322 8336 8338
= 8303 193
refl 8299
law 8341
subst 8340 7706 7713 7842 8342
subst 8305 8322 8306 8339 8343
subst 8305 8306 8302 8321 8344
subst 8304 8299 8302 8345 8342
= 8300 193
refl 8298
law 8348
subst 8347 7704 7713 7874 8349
subst 8301 8322 8306 8339 8350
subst 8301 8306 8302 8321 8351
subst 8301 8302 8299 8346 8352
+ 2502 2244
s 8354
= 375 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 414
all 8360
all 8361
all 8362
s 8267
+ 8364 1
+ 2244 515
s 8366
s 8367
* 8368 5
s 8369
= 8365 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 8267
= 17 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
imp 8383 89
imp 8363 8384
imp 8385 89
imp 8386 89
imp 373 8387
imp 8388 89
imp 8389 89
imp 356 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
s 8355
= 375 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 414
all 8404
all 8405
all 8406
s 8368
* 8408 5
s 8409
= 419 8410
imp 8411 89
all 8412
imp 8413 89
* 1 8410
+ 8415 112
= 17 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8414 8421
imp 8422 89
imp 8423 89
imp 8407 8424
imp 8425 89
imp 8426 89
imp 373 8427
imp 8428 89
imp 8429 89
imp 356 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
s 8399
= 375 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 414
all 8444
all 8445
all 8446
+ 8267 112
s 8448
+ 8449 1
s 8408
* 8451 5
s 8452
= 8450 8453
imp 8454 89
all 8455
imp 8456 89
* 1 8453
+ 8458 8448
= 17 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8457 8464
imp 8465 89
imp 8466 89
imp 8447 8467
imp 8468 89
imp 8469 89
imp 373 8470
imp 8471 89
imp 8472 89
imp 356 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8438 8481
imp 8398 8482
+ 4133 1473
s 8484
= 375 8485
imp 8486 89
all 8487
imp 8488 89
imp 8489 414
all 8490
all 8491
all 8492
* 1522 5
s 8494
= 224 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 127
= 17 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
imp 8508 89
imp 8493 8509
imp 8510 89
imp 8511 89
imp 373 8512
imp 8513 89
imp 8514 89
imp 356 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
s 8485
= 375 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 414
all 8529
all 8530
all 8531
s 1522
* 8533 5
s 8534
= 419 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 112
= 17 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
imp 8548 89
imp 8532 8549
imp 8550 89
imp 8551 89
imp 373 8552
imp 8553 89
imp 8554 89
imp 356 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
s 8524
= 375 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 414
all 8569
all 8570
all 8571
s 8533
* 8573 5
s 8574
= 1276 8575
imp 8576 89
all 8577
imp 8578 89
* 1 8575
+ 8580 1274
= 17 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8579 8586
imp 8587 89
imp 8588 89
imp 8572 8589
imp 8590 89
imp 8591 89
imp 373 8592
imp 8593 89
imp 8594 89
imp 356 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8563 8603
imp 8523 8604
all 8605
spec 1307 7703 2137
spec 8606 7925 8607
spec 8483 7391 8608
mp 7297 2137 2137
intro 8610
intro 8611
mp 7344 2137 8612
intro 8613
dne 8614
mp 7297 8609 8615
mp 7342 8616 7881
subst 8297 8298 8299 8353 8617
subst 7924 7926 7929 8264 8618
mp 7247 7884 8619
intro 8620
intro 8621
+ 8265 6101
s 8623
+ 8624 1
= 8625 8370
imp 8626 89
all 8627
imp 8628 89
+ 8375 8623
= 17 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8629 8635
imp 8636 89
imp 8637 89
imp 8363 8638
imp 8639 89
imp 8640 89
imp 373 8641
imp 8642 89
imp 8643 89
imp 356 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
* 558 112
* 655 1274
+ 8653 8654
s 8655
+ 8656 1
= 8657 8410
imp 8658 89
all 8659
imp 8660 89
+ 8415 8655
= 17 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8661 8667
imp 8668 89
imp 8669 89
imp 8407 8670
imp 8671 89
imp 8672 89
imp 373 8673
imp 8674 89
imp 8675 89
imp 356 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 8652 8685
imp 8686 89
imp 5947 8687
imp 5925 8688
* 2244 127
+ 8690 8653
s 8691
+ 8692 1
= 8693 8495
imp 8694 89
all 8695
imp 8696 89
+ 8500 8691
= 17 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8697 8703
imp 8704 89
imp 8705 89
imp 8493 8706
imp 8707 89
imp 8708 89
imp 373 8709
imp 8710 89
imp 8711 89
imp 356 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
* 2244 112
* 558 1274
+ 8721 8722
s 8723
+ 8724 1
= 8725 8535
imp 8726 89
all 8727
imp 8728 89
+ 8540 8723
= 17 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 8737 89
imp 8532 8738
imp 8739 89
imp 8740 89
imp 373 8741
imp 8742 89
imp 8743 89
imp 356 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8720 8753
imp 8754 89
imp 7023 8755
imp 2883 8756
all 8757
spec 8758 1 2137
spec 8689 17 8759
mp 7153 8760 2137
mp 7454 8761 2137
mp 7345 8622 8762
mp 7250 2137 8763
intro 8764
gen 8765
mp 7155 7156 8766
intro 8767
dne 8768
intro 8769
intro 8770
gen 8771
gen 8772
intro 8773
gen 8774
mp 6486 7139 8775
intro 8776
intro 8777
gen 8778
gen 8779
gen 8780
mp 1579 6367 8781
intro 8782
s 6259
+ 8784 1
= 8785 1436
imp 8786 89
all 8787
imp 8788 89
+ 1441 6259
= 17 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8789 8795
imp 8796 89
imp 8797 89
imp 1433 8798
imp 8799 89
imp 8800 89
imp 373 8801
imp 8802 89
imp 8803 89
imp 356 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
= 224 7492
imp 8813 89
all 8814
imp 8815 89
+ 7497 127
= 17 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8816 8822
imp 8823 89
imp 8824 89
imp 7489 8825
imp 8826 89
imp 8827 89
imp 373 8828
imp 8829 89
imp 8830 89
imp 356 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 7520 104
imp 8839 8840
= 224 7038
imp 8842 89
all 8843
imp 8844 89
+ 7043 127
= 17 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 8853 89
imp 7032 8854
imp 8855 89
imp 8856 89
imp 373 8857
imp 8858 89
imp 8859 89
imp 356 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 7592 104
imp 8868 8869
all 8870
spec 724 374 2137
spec 8871 1 8872
spec 8841 18 8873
mp 1464 8874 2137
+ 7703 1
= 8876 7492
imp 8877 89
all 8878
imp 8879 89
+ 7497 7702
= 17 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8880 8886
imp 8887 89
imp 8888 89
imp 7489 8889
imp 8890 89
imp 8891 89
imp 373 8892
imp 8893 89
imp 8894 89
imp 356 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 5947 8903
imp 6969 8904
= 1276 7038
imp 8906 89
all 8907
imp 8908 89
+ 7043 1274
= 17 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8909 8915
imp 8916 89
imp 8917 89
imp 7032 8918
imp 8919 89
imp 8920 89
imp 373 8921
imp 8922 89
imp 8923 89
imp 356 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 7023 8932
imp 2883 8933
all 8934
spec 1307 112 2137
spec 8935 17 8936
spec 8905 5 8937
mp 1397 8938 2137
mp 1424 8939 2137
mp 8812 8875 8940
intro 8941
intro 8942
intro 8943
gen 8944
gen 8945
gen 8946
gen 8947
mp 1472 8783 8948
intro 8949
imp 1368 1341
all 8951
imp 446 89
all 8953
imp 8954 89
ind 1368
spec 8953 0 2137
mp 1323 8957 2137
intro 8958
mp 8955 8956 8959
spec 1341 1 2137
intro 8961
gen 8962
mp 8952 8960 8963
mp 1369 8950 8964
intro 8965
imp 557 89
all 8967
imp 8968 89
imp 1341 8969
all 8970
imp 483 89
all 8972
imp 8973 89
ind 1341
spec 8972 51 2137
mp 1338 8976 2137
intro 8977
mp 8974 8975 8978
imp 6394 89
all 8980
imp 8981 89
= 1233 1436
imp 8983 89
all 8984
imp 8985 89
+ 1441 1231
= 17 8987
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 8986 8992
imp 8993 89
imp 8994 89
imp 1433 8995
imp 8996 89
imp 8997 89
imp 373 8998
imp 8999 89
imp 9000 89
imp 356 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 7153 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 791 9015
spec 1272 5 2137
spec 9016 1 9017
mp 1221 9018 2137
imp 1464 89
all 9020
imp 9021 89
spec 9020 13 2137
mp 1264 2137 2137
intro 9024
intro 9025
mp 1266 2137 9026
intro 9027
dne 9028
mp 1264 9023 9029
intro 9030
mp 9022 2137 9031
intro 9032
gen 9033
mp 1269 9019 9034
intro 9035
dne 9036
mp 8982 2137 9037
intro 9038
gen 9039
mp 1340 2137 9040
intro 9041
dne 9042
intro 9043
gen 9044
mp 8971 8979 9045
mp 1342 8966 9046
intro 9047
s 1936
= 9049 349
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
imp 347 9054
imp 9055 89
= 9049 366
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 364 9061
imp 9062 89
= 9049 314
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 312 9068
imp 9069 89
= 9049 387
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 385 9075
imp 9076 89
= 9049 405
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 403 9082
imp 9083 89
imp 9077 9084
imp 9070 9085
imp 452 9086
all 9087
all 9088
all 9089
imp 9063 89
imp 9090 9091
imp 9092 89
imp 9093 89
imp 9063 9094
imp 9095 89
imp 9096 89
imp 9056 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
spec 1336 9049 2137
= 341 3401
imp 9104 89
all 9105
imp 9106 89
+ 3406 0
= 9049 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 9107 9113
imp 9114 89
* 357 51
s 9116
= 358 9117
imp 9118 89
all 9119
imp 9120 89
* 1 9117
+ 9122 51
= 9049 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
* 246 51
s 9131
= 169 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 17
= 9049 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
* 374 51
s 9146
= 7 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 5
= 9049 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
* 397 51
s 9161
= 396 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 18
= 9049 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
imp 9160 9175
imp 9145 9176
imp 452 9177
all 9178
all 9179
all 9180
imp 9130 89
imp 9181 9182
imp 9183 89
imp 9184 89
imp 9130 9185
imp 9186 89
imp 9187 89
imp 9115 9188
imp 9189 89
spec 9100 51 2137
= 2688 3401
spec 9105 51 2137
mp 9192 9193 3471
intro 9194
mp 9107 2137 9195
* 357 3401
+ 9197 0
= 9049 9198
spec 9110 357 2137
= 9049 1
+ 51 2688
+ 51 9202
= 1 9198
= 9198 1
+ 9203 0
add0 9203
law 9207
= 9198 3475
= 9197 1
* 2688 2688
= 9211 1
+ 2688 2688
+ 2688 1
+ 51 341
= 9214 9215
spec 6315 51 6316
spec 9216 2688 9217
* 51 2688
+ 9219 9219
= 9220 1
+ 2688 9219
= 9222 9214
= 9219 1
+ 3400 3400
= 9225 1
+ 51 3400
= 9227 341
refl 9227
law 9229
subst 9228 3400 51 3466 9230
+ 1 3400
= 9225 9232
refl 9225
law 9234
subst 9233 3400 51 3466 9235
subst 9226 9227 2688 9231 9236
* 51 341
+ 3400 55
= 9238 9239
* 51 8
+ 342 55
= 9241 9242
all 9243
spec 74 51 2137
spec 9244 51 9245
spec 9240 51 9246
subst 9224 9225 2688 9237 9247
refl 9222
law 9249
subst 9223 9219 2688 9248 9250
+ 1 9219
= 9220 9252
refl 9220
law 9254
subst 9253 9219 2688 9248 9255
subst 9221 9222 9213 9251 9256
spec 2712 2688 2719
subst 9212 9220 9213 9257 9258
subst 9212 9213 9203 9218 9259
* 2688 3401
= 9261 2710
refl 9261
law 9263
subst 9262 3401 2688 3470 9264
= 9197 3406
refl 9197
law 9267
subst 9266 357 2688 2739 9268
subst 9210 9261 9211 9265 9269
subst 9210 9211 9203 9260 9270
refl 9198
law 9272
subst 9209 9197 9203 9271 9273
subst 9205 9206 9203 9208 9274
subst 9204 9198 9203 9275 9273
+ 9202 51
= 9277 1
+ 2688 51
+ 51 9279
= 9280 341
spec 9216 51 9217
refl 9280
law 9283
subst 9281 9279 9202 9282 9284
+ 9202 1
+ 51 9214
= 9286 9287
spec 6315 2688 6316
spec 9288 51 9289
subst 9278 9280 9203 9285 9290
s 9202
= 1 9277
+ 9202 0
s 9294
= 9295 193
add0 9202
law 9297
refl 9295
law 9299
subst 9296 9294 9202 9298 9300
addS 9202 0
law 9302
subst 9278 9295 9292 9301 9303
refl 9277
law 9305
subst 9293 9277 9292 9304 9306
= 9049 193
= 1936 1
s 2688
= 1 9279
= 9279 1
s 3472
= 9313 193
refl 9313
law 9315
subst 9314 3472 2688 3474 9316
addS 2688 0
law 9318
subst 9312 9313 9310 9317 9319
refl 9279
law 9321
subst 9311 9279 9310 9320 9322
= 1936 193
refl 1936
law 9325
subst 9324 357 2688 2739 9326
subst 9309 9310 9279 9323 9327
subst 9309 9279 9202 9282 9328
refl 9049
law 9330
subst 9308 1936 9202 9329 9331
subst 9201 9292 9277 9307 9332
subst 9201 9277 9203 9291 9333
subst 9201 9203 9198 9276 9334
mp 9199 9200 9335
intro 9336
mp 9112 9196 9337
intro 9338
mp 9115 2137 9339
+ 357 51
= 9341 9117
spec 9119 51 2137
= 9341 1
= 1 9117
= 9117 1
= 9117 193
= 9116 1
* 2688 51
= 9349 1
spec 2712 51 2719
subst 9350 9225 2688 9237 9351
= 9116 52
refl 9116
law 9354
subst 9353 357 2688 2739 9355
subst 9348 9349 2688 9352 9356
refl 9117
law 9358
subst 9347 9116 2688 9357 9359
subst 9346 9310 9279 9323 9360
subst 9346 9279 9202 9282 9361
subst 9345 9117 9202 9362 9359
= 9341 2750
refl 9341
law 9365
subst 9364 357 2688 2739 9366
subst 9344 9279 9202 9282 9367
subst 9344 9202 9117 9363 9368
mp 9342 9343 9369
intro 9370
mp 9121 2137 9371
* 51 9117
+ 9373 51
= 9049 9374
spec 9125 51 2137
= 1 9374
= 9374 1
= 9374 2750
= 9373 1
* 51 9202
= 9381 1
+ 3400 9219
= 9383 1
+ 51 9219
= 9385 341
refl 9385
law 9387
subst 9386 9219 2688 9248 9388
= 9383 9252
refl 9383
law 9391
subst 9390 3400 51 3466 9392
subst 9384 9385 9202 9389 9393
spec 9240 2688 9246
subst 9382 9383 9202 9394 9395
= 9373 55
refl 9373
law 9398
subst 9397 9117 9202 9362 9399
subst 9380 9381 9202 9396 9400
refl 9374
law 9402
subst 9379 9373 9202 9401 9403
subst 9378 9277 9203 9291 9404
subst 9377 9374 9203 9405 9403
subst 9201 9203 9374 9406 9334
mp 9375 9376 9407
intro 9408
mp 9127 9372 9409
intro 9410
mp 9130 2137 9411
= 375 246
imp 9413 89
all 9414
imp 9415 89
spec 181 168 2137
= 341 246
imp 9418 89
all 9419
imp 9420 89
+ 526 1
= 9422 51
imp 9423 89
all 9424
imp 9425 89
= 9422 5
imp 9427 89
all 9428
imp 9429 89
imp 808 9430
imp 9426 9431
+ 734 1
= 9433 17
imp 9434 89
all 9435
imp 9436 89
= 9433 5
imp 9438 89
all 9439
imp 9440 89
imp 108 9441
imp 9437 9442
all 9443
spec 125 1700 2137
spec 9444 51 9445
spec 9432 168 9446
mp 452 9447 2137
spec 490 17 2137
mp 9421 9448 9449
mp 9416 9417 9450
intro 9451
dne 9452
intro 9453
intro 9454
intro 9455
gen 9456
gen 9457
gen 9458
mp 9181 2137 9459
mp 9130 9460 9411
intro 9461
mp 9184 9412 9462
intro 9463
mp 9187 9340 9464
intro 9465
mp 9190 9191 9466
intro 9467
mp 9102 9103 9468
intro 9469
mp 1338 9048 9470
intro 9471
imp 379 9086
all 9473
all 9474
all 9475
imp 9056 89
imp 9476 9477
imp 9478 89
imp 9479 89
imp 9063 9480
imp 9481 89
imp 9482 89
imp 9056 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
spec 1321 9049 2137
imp 379 9177
all 9490
all 9491
all 9492
imp 9115 89
imp 9493 9494
imp 9495 89
imp 9496 89
imp 9130 9497
imp 9498 89
imp 9499 89
imp 9115 9500
imp 9501 89
spec 9486 51 2137
= 2 246
imp 9504 89
all 9505
imp 9506 89
= 9422 0
imp 9508 89
all 9509
imp 9510 89
imp 97 9430
imp 9511 9512
spec 9444 0 9445
spec 9513 168 9514
mp 379 9515 2137
spec 97 168 2137
mp 9507 9516 9517
mp 9416 9417 9518
intro 9519
dne 9520
intro 9521
intro 9522
intro 9523
gen 9524
gen 9525
gen 9526
mp 9493 2137 9527
mp 9115 9528 9339
intro 9529
mp 9496 9412 9530
intro 9531
mp 9499 9340 9532
intro 9533
mp 9502 9503 9534
intro 9535
mp 9488 9489 9536
intro 9537
mp 1323 9472 9538
intro 9539
imp 5911 4690
imp 9541 89
imp 9542 89
imp 373 9543
imp 9544 89
imp 9545 89
imp 356 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
= 1233 7492
imp 9555 89
all 9556
imp 9557 89
+ 7497 1231
= 17 9559
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 9558 9564
imp 9565 89
imp 9566 89
imp 7489 9567
imp 9568 89
imp 9569 89
imp 373 9570
imp 9571 89
imp 9572 89
imp 356 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
imp 9554 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 638 9587
spec 1272 17 2137
spec 9588 1 9589
mp 791 9590 2137
s 7307
+ 9592 1
= 9593 7492
imp 9594 89
all 9595
imp 9596 89
+ 7497 7307
= 17 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9597 9603
imp 9604 89
imp 9605 89
imp 7489 9606
imp 9607 89
imp 9608 89
imp 373 9609
imp 9610 89
imp 9611 89
imp 356 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9554 104
imp 5925 9621
imp 2853 4782
imp 9623 89
imp 9624 89
imp 373 9625
imp 9626 89
imp 9627 89
imp 356 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 104
imp 2883 9637
all 9638
spec 724 112 2137
spec 9639 1 9640
spec 9622 17 9641
mp 7153 2137 2137
intro 9643
intro 9644
mp 9011 2137 9645
intro 9646
dne 9647
mp 7153 9642 9648
mp 1397 9649 2137
mp 9009 2137 2137
intro 9651
intro 9652
mp 9011 2137 9653
intro 9654
dne 9655
subst 9620 1 17 9650 9656
mp 8812 2137 9657
intro 9658
gen 9659
mp 9014 9591 9660
intro 9661
dne 9662
intro 9663
intro 9664
gen 9665
gen 9666
gen 9667
mp 1308 9540 9668
intro 9669
= 9593 1436
imp 9671 89
all 9672
imp 9673 89
+ 1441 7307
= 17 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9674 9680
imp 9681 89
imp 9682 89
imp 1433 9683
imp 9684 89
imp 9685 89
imp 373 9686
imp 9687 89
imp 9688 89
imp 356 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 7153 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
+ 7846 1
= 9704 7492
imp 9705 89
all 9706
imp 9707 89
+ 7497 7711
= 17 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
imp 9716 89
imp 7489 9717
imp 9718 89
imp 9719 89
imp 373 9720
imp 9721 89
imp 9722 89
imp 356 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9554 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
+ 112 515
s 9738
+ 9739 1
= 9740 7038
imp 9741 89
all 9742
imp 9743 89
+ 7043 9738
= 17 9745
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 9744 9750
imp 9751 89
imp 9752 89
imp 7032 9753
imp 9754 89
imp 9755 89
imp 373 9756
imp 9757 89
imp 9758 89
imp 356 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 9636 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
spec 9771 1 2137
= 127 349
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 347 9779
imp 9780 89
= 127 366
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 364 9786
imp 9787 89
= 515 387
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 385 9793
imp 9794 89
= 515 405
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 403 9800
imp 9801 89
imp 9795 9802
imp 5353 9803
imp 562 9804
all 9805
all 9806
all 9807
imp 9808 5107
imp 9809 89
imp 9810 89
imp 9788 9811
imp 9812 89
imp 9813 89
imp 9781 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
spec 9552 17 2137
= 341 3864
imp 9821 89
all 9822
imp 9823 89
+ 3869 0
= 112 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 9824 9830
imp 9831 89
= 358 5626
imp 9833 89
all 9834
imp 9835 89
* 1 5626
+ 9837 51
= 112 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9836 9843
imp 9844 89
= 7 5173
imp 9846 89
all 9847
imp 9848 89
+ 5178 5
= 567 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9849 9855
imp 9856 89
* 397 225
s 9858
= 396 9859
imp 9860 89
all 9861
imp 9862 89
* 1 9859
+ 9864 18
= 567 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9863 9870
imp 9871 89
imp 9857 9872
imp 5342 9873
imp 659 9874
all 9875
all 9876
all 9877
imp 9878 5053
imp 9879 89
imp 9880 89
imp 9845 9881
imp 9882 89
imp 9883 89
imp 9832 9884
imp 9885 89
spec 9817 5 2137
mp 9832 2137 2137
mp 9845 2137 2137
= 9422 599
imp 9890 89
all 9891
imp 9892 89
* 223 567
s 9894
= 419 9895
imp 9896 89
all 9897
imp 9898 89
* 1 9895
+ 9900 112
= 515 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9899 9906
imp 9907 89
* 526 567
s 9909
= 7 9910
imp 9911 89
all 9912
imp 9913 89
* 1 9910
+ 9915 5
= 515 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9914 9921
imp 9922 89
s 135
+ 9924 1
* 527 567
s 9926
= 9925 9927
imp 9928 89
all 9929
imp 9930 89
* 1 9927
+ 9932 135
= 515 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9931 9938
imp 9939 89
imp 9923 9940
imp 9908 9941
imp 9893 9942
= 9433 3051
imp 9944 89
all 9945
imp 9946 89
* 226 515
s 9948
= 169 9949
imp 9950 89
all 9951
imp 9952 89
* 1 9949
+ 9954 17
= 655 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9953 9960
imp 9961 89
* 734 515
s 9963
= 7 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 5
= 655 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
* 1234 515
s 9978
= 396 9979
imp 9980 89
all 9981
imp 9982 89
* 1 9979
+ 9984 18
= 655 9985
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9983 9990
imp 9991 89
imp 9977 9992
imp 9962 9993
imp 9947 9994
all 9995
* 246 655
s 9997
= 169 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 17
= 558 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
* 374 655
s 10012
= 7 10013
imp 10014 89
all 10015
imp 10016 89
* 1 10013
+ 10018 5
= 558 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10017 10024
imp 10025 89
* 397 655
s 10027
= 396 10028
imp 10029 89
all 10030
imp 10031 89
* 1 10028
+ 10033 18
= 558 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10032 10039
imp 10040 89
imp 10026 10041
imp 10011 10042
imp 2811 10043
all 10044
all 10045
spec 10046 17 2137
spec 9996 5 10047
spec 9943 1 10048
= 5217 725
imp 10050 89
all 10051
imp 10052 89
= 9422 558
imp 10054 89
all 10055
imp 10056 89
+ 558 1
= 10058 5
imp 10059 89
all 10060
imp 10061 89
imp 10062 9430
imp 10057 10063
spec 9444 515 9445
spec 10064 516 10065
mp 659 10066 2137
spec 102 515 2137
mp 10053 10067 10068
mp 729 10049 10069
mp 5342 10070 2137
mp 9857 10071 2137
intro 10072
intro 10073
intro 10074
gen 10075
gen 10076
gen 10077
mp 9878 2137 10078
mp 5052 10079 2137
intro 10080
mp 9880 9889 10081
intro 10082
mp 9883 9888 10083
intro 10084
mp 9886 9887 10085
intro 10086
mp 9819 9820 10087
intro 10088
mp 9554 2137 10089
= 169 1425
imp 10091 89
all 10092
imp 10093 89
imp 10094 3678
all 10095
all 10096
imp 10097 89
imp 9716 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
= 169 3091
imp 10106 89
all 10107
imp 10108 89
imp 10109 1127
all 10110
all 10111
imp 10112 89
imp 7577 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 1158 292
imp 1111 10122
all 10123
all 10124
imp 10125 89
imp 1107 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
all 10134
= 2244 1119
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 1117 10140
imp 10141 89
imp 10142 292
imp 1111 10143
all 10144
all 10145
imp 10146 89
imp 1107 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
all 10155
all 10156
spec 1142 17 2137
spec 10157 5 10158
spec 10135 526 10159
spec 10121 5655 10160
s 7719
+ 10162 1
= 10163 7038
imp 10164 89
all 10165
imp 10166 89
+ 7043 7719
= 17 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 89
imp 7032 10176
imp 10177 89
imp 10178 89
imp 373 10179
imp 10180 89
imp 10181 89
imp 356 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
+ 225 655
s 10191
+ 10192 1
= 10193 7094
imp 10194 89
all 10195
imp 10196 89
+ 7099 10191
= 17 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10197 10203
imp 10204 89
imp 10205 89
imp 7091 10206
imp 10207 89
imp 10208 89
imp 373 10209
imp 10210 89
imp 10211 89
imp 356 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
= 112 349
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 347 10225
imp 10226 89
= 112 366
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 364 10232
imp 10233 89
= 567 387
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 385 10239
imp 10240 89
= 567 405
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 403 10246
imp 10247 89
imp 10241 10248
imp 5525 10249
imp 7028 10250
all 10251
all 10252
all 10253
= 112 10168
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10167 10259
imp 10260 89
imp 10261 89
imp 10254 10262
imp 10263 89
imp 10264 89
imp 10234 10265
imp 10266 89
imp 10267 89
imp 10227 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
spec 10218 5 2137
spec 10271 1 2137
= 341 3849
imp 10276 89
all 10277
imp 10278 89
+ 3854 0
= 225 10280
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 10279 10285
imp 10286 89
= 341 517
imp 10288 89
all 10289
imp 10290 89
= 341 1222
imp 10292 89
all 10293
imp 10294 89
s 2692
= 7 10296
imp 10297 89
all 10298
imp 10299 89
* 1 10296
+ 10301 5
= 567 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10300 10307
imp 10308 89
imp 10309 3877
imp 10295 10310
spec 10096 0 2137
spec 10311 0 10312
spec 490 568 2137
mp 10291 10313 10314
mp 10287 10315 2137
mp 356 2137 10316
* 357 127
s 10318
= 358 10319
imp 10320 89
all 10321
imp 10322 89
* 1 10319
+ 10324 51
= 225 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 10323 10330
imp 10331 89
= 358 517
imp 10333 89
all 10334
imp 10335 89
= 358 1222
imp 10337 89
all 10338
imp 10339 89
= 7 1596
imp 10341 89
all 10342
imp 10343 89
* 1 1596
+ 10345 5
= 567 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10344 10351
imp 10352 89
= 7 5626
imp 10354 89
all 10355
imp 10356 89
+ 9837 5
= 112 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10357 10363
imp 10364 89
imp 10353 10365
imp 10340 10366
spec 10096 51 2137
spec 10367 51 10368
= 358 6
imp 10370 89
all 10371
imp 10372 89
imp 808 10373
spec 175 51 2137
spec 10374 568 10375
spec 490 567 2137
mp 3847 10376 10377
mp 10336 10369 10378
mp 10332 10379 2137
mp 373 2137 10380
= 17 558
imp 10382 89
* 397 515
s 10384
= 396 10385
imp 10386 89
all 10387
imp 10388 89
* 1 10385
+ 10390 18
= 655 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10389 10396
imp 10397 89
+ 397 1
= 10399 3091
imp 10400 89
all 10401
imp 10402 89
+ 527 1
= 10404 7024
imp 10405 89
all 10406
imp 10407 89
* 527 655
s 10409
= 7 10410
imp 10411 89
all 10412
imp 10413 89
* 1 10410
+ 10415 5
= 558 10416
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 10414 10421
imp 10422 89
* 527 225
s 10424
= 7 10425
imp 10426 89
all 10427
imp 10428 89
* 1 10425
+ 10430 5
= 567 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10429 10436
imp 10437 89
imp 10423 10438
imp 10408 10439
= 169 7083
imp 10441 89
all 10442
imp 10443 89
imp 4035 1031
imp 10444 10445
all 10446
spec 10447 1700 2137
spec 10440 8 10448
= 10404 6
imp 10450 89
all 10451
imp 10452 89
imp 9430 10453
spec 175 1700 2137
spec 10454 599 10455
mp 5929 10456 2137
mp 10403 10449 10457
* 374 515
s 10459
= 7 10460
imp 10461 89
all 10462
imp 10463 89
* 1 10460
+ 10465 5
= 655 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10464 10471
imp 10472 89
* 246 515
s 10474
= 169 10475
imp 10476 89
all 10477
imp 10478 89
* 1 10475
+ 10480 17
= 655 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10479 10486
imp 10487 89
= 9422 2807
imp 10489 89
all 10490
imp 10491 89
* 223 655
s 10493
= 419 10494
imp 10495 89
all 10496
imp 10497 89
* 1 10494
+ 10499 112
= 558 10500
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 10498 10505
imp 10506 89
* 526 655
s 10508
= 7 10509
imp 10510 89
all 10511
imp 10512 89
* 1 10509
+ 10514 5
= 558 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10513 10520
imp 10521 89
= 9925 10410
imp 10523 89
all 10524
imp 10525 89
+ 10415 135
= 558 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10526 10532
imp 10533 89
imp 10522 10534
imp 10507 10535
imp 10492 10536
= 9433 2922
imp 10538 89
all 10539
imp 10540 89
* 226 558
s 10542
= 169 10543
imp 10544 89
all 10545
imp 10546 89
* 1 10543
+ 10548 17
= 2244 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10547 10554
imp 10555 89
* 734 558
s 10557
= 7 10558
imp 10559 89
all 10560
imp 10561 89
* 1 10558
+ 10563 5
= 2244 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10562 10569
imp 10570 89
* 1234 558
s 10572
= 396 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 18
= 2244 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
imp 10571 10586
imp 10556 10587
imp 10541 10588
all 10589
* 246 2244
s 10591
= 169 10592
imp 10593 89
all 10594
imp 10595 89
* 1 10592
+ 10597 17
= 1473 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10596 10603
imp 10604 89
* 374 2244
s 10606
= 7 10607
imp 10608 89
all 10609
imp 10610 89
* 1 10607
+ 10612 5
= 1473 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10611 10618
imp 10619 89
* 397 2244
s 10621
= 396 10622
imp 10623 89
all 10624
imp 10625 89
* 1 10622
+ 10627 18
= 1473 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 10626 10633
imp 10634 89
imp 10620 10635
imp 10605 10636
imp 3086 10637
all 10638
all 10639
spec 10640 17 2137
spec 10590 5 10641
spec 10537 1 10642
mp 5929 10643 2137
= 419 3091
imp 10645 89
all 10646
imp 10647 89
all 10447
s 3082
= 169 10650
imp 10651 89
all 10652
imp 10653 89
imp 4058 1126
imp 10654 10655
all 10656
all 10657
= 224 7024
imp 10659 89
all 10660
imp 10661 89
* 223 225
s 10663
= 7 10664
imp 10665 89
all 10666
imp 10667 89
* 1 10664
+ 10669 5
= 567 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10668 10675
imp 10676 89
= 7 10494
imp 10678 89
all 10679
imp 10680 89
+ 10499 5
= 558 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10681 10687
imp 10688 89
imp 10677 10689
imp 10662 10690
imp 10658 10691
s 4133
s 10693
= 169 10694
imp 10695 89
all 10696
imp 10697 89
imp 4082 1158
imp 10698 10699
all 10700
all 10701
imp 1031 4035
imp 10444 10703
imp 10702 10704
all 10705
imp 4121 4035
imp 1016 10707
all 10708
all 10709
imp 1126 4058
imp 1166 10711
imp 10710 10712
all 10713
all 10714
* 168 2502
s 10716
= 7 10717
imp 10718 89
all 10719
imp 10720 89
* 1 10717
+ 10722 5
= 4133 10723
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 10721 10728
imp 10729 89
= 1473 1024
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 1022 10735
imp 10736 89
imp 10730 10737
imp 1016 10738
all 10739
all 10740
= 558 1072
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 1070 10746
imp 10747 89
imp 10748 4082
imp 1166 10749
imp 10741 10750
all 10751
all 10752
all 10753
* 168 4133
s 10755
= 7 10756
imp 10757 89
all 10758
imp 10759 89
v n15
* 1 10756
+ 10762 5
= 10761 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10760 10768
imp 10769 89
imp 10770 1031
imp 1016 10771
all 10772
all 10773
imp 1173 4121
imp 1166 10775
imp 10774 10776
all 10777
all 10778
all 10779
all 10780
v n16
= 10782 1151
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 1149 10787
imp 10788 89
imp 10789 1031
imp 1016 10790
all 10791
all 10792
= 4133 1024
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 1022 10798
imp 10799 89
imp 1173 10800
imp 1166 10801
imp 10793 10802
all 10803
all 10804
all 10805
all 10806
all 10807
spec 1182 515 2137
spec 10808 567 10809
spec 10781 127 10810
spec 10754 112 10811
spec 10715 1425 10812
spec 10706 17 10813
spec 10692 5 10814
mp 10649 10815 2137
= 419 374
imp 10817 89
all 10818
imp 10819 89
= 224 526
imp 10821 89
all 10822
imp 10823 89
imp 9430 3538
imp 10824 10825
= 1370 17
imp 10827 89
all 10828
imp 10829 89
= 1370 5
imp 10831 89
all 10832
imp 10833 89
imp 108 10834
imp 10830 10835
all 10836
spec 125 168 2137
spec 10837 1700 10838
spec 10826 1425 10839
spec 102 168 2137
mp 10820 10840 10841
mp 7485 10842 2137
mp 10648 10816 10843
mp 321 10844 2137
mp 10488 10644 10845
= 9422 7024
imp 10847 89
all 10848
imp 10849 89
* 526 225
s 10851
= 7 10852
imp 10853 89
all 10854
imp 10855 89
* 1 10852
+ 10857 5
= 567 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10856 10863
imp 10864 89
imp 10865 10522
imp 10850 10866
imp 10658 10867
spec 10706 168 10813
spec 10868 1 10869
mp 10649 10870 2137
mp 7485 10871 2137
mp 394 10872 2137
mp 10473 10846 10873
mp 10398 10458 10874
intro 10875
= 419 2244
imp 10877 89
all 10878
imp 10879 89
= 9422 6
imp 10881 89
all 10882
imp 10883 89
imp 3538 10884
spec 175 168 2137
spec 10885 558 10886
= 113 2244
imp 10888 89
all 10889
imp 10890 89
imp 2241 89
imp 10892 3538
imp 1064 10893
spec 210 17 2137
spec 10894 558 10895
= 419 3051
imp 10897 89
all 10898
imp 10899 89
= 224 6
imp 10901 89
all 10902
imp 10903 89
imp 10904 1064
spec 831 17 2137
spec 10905 558 10906
imp 10884 3538
spec 831 168 2137
spec 10908 599 10909
mp 7485 10910 2137
mp 10900 10907 10911
mp 10891 10896 10912
mp 10383 10913 2137
mp 10880 10887 10914
mp 5929 10876 10915
mp 412 2137 10916
intro 10917
s 6780
+ 10919 1
s 4199
* 10921 225
s 10922
= 10920 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 6780
= 567 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
subst 2150 17 558 2137 2342
+ 5 17
s 10938
+ 10939 1
s 7024
* 10941 225
s 10942
= 10940 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 10938
= 567 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
* 3051 127
s 10957
= 169 10958
imp 10959 89
all 10960
imp 10961 89
* 1 10958
+ 10963 17
= 225 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10962 10969
imp 10970 89
= 2205 10958
imp 10972 89
all 10973
imp 10974 89
+ 10963 567
= 225 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
* 2807 225
s 10984
= 2400 10985
imp 10986 89
all 10987
imp 10988 89
* 1 10985
+ 10990 515
= 567 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10989 10996
imp 10997 89
= 7 10985
imp 10999 89
all 11000
imp 11001 89
+ 10990 5
= 567 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11002 11008
imp 11009 89
= 567 1
imp 11010 11011
imp 10998 11012
* 2922 567
s 11014
= 169 11015
imp 11016 89
all 11017
imp 11018 89
* 1 11015
+ 11020 17
= 515 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11019 11026
imp 11027 89
= 7 11015
imp 11029 89
all 11030
imp 11031 89
+ 11020 5
= 515 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11032 11038
imp 11039 89
imp 11040 104
imp 11028 11041
all 11042
= 7 10475
imp 11044 89
all 11045
imp 11046 89
+ 10480 5
= 655 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 11055 104
imp 10488 11056
all 11057
all 11058
= 558 314
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 312 11064
imp 11065 89
= 558 326
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 325 11071
imp 11072 89
imp 11073 104
imp 11066 11074
all 11075
all 11076
all 11077
spec 339 127 2137
spec 11078 112 11079
spec 11059 558 11080
spec 11043 225 11081
spec 11013 5 11082
* 3051 515
s 11084
= 2205 11085
imp 11086 89
all 11087
imp 11088 89
* 1 11085
+ 11090 567
= 655 11091
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11089 11096
imp 11097 89
+ 3051 1
= 11099 3091
imp 11100 89
all 11101
imp 11102 89
+ 2807 1
= 11104 7024
imp 11105 89
all 11106
imp 11107 89
* 2807 655
s 11109
= 7 11110
imp 11111 89
all 11112
imp 11113 89
* 1 11110
+ 11115 5
= 558 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
imp 11123 11010
imp 11108 11124
spec 10447 558 2137
spec 11125 225 11126
= 11099 3051
imp 11128 89
all 11129
imp 11130 89
= 11104 2807
imp 11132 89
all 11133
imp 11134 89
= 11104 5
imp 11136 89
all 11137
imp 11138 89
imp 11139 11139
imp 11135 11140
+ 2922 1
= 11142 17
imp 11143 89
all 11144
imp 11145 89
= 11142 5
imp 11147 89
all 11148
imp 11149 89
imp 108 11150
imp 11146 11151
all 11152
spec 125 599 2137
spec 11153 599 11154
spec 11141 1425 11155
spec 92 599 2137
mp 11131 11156 11157
spec 102 599 2137
mp 11103 11158 11159
mp 11103 11127 11160
mp 11098 11161 2137
mp 10983 11083 11162
* 6 225
s 11164
= 419 11165
imp 11166 89
all 11167
imp 11168 89
* 1 11165
+ 11170 112
= 567 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 11169 11176
imp 11177 89
subst 11178 17 558 2137 2137
mp 10971 11163 11179
s 2659
+ 11181 1
= 11182 10943
imp 11183 89
all 11184
imp 11185 89
+ 10948 2659
= 567 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
* 3091 127
s 11195
= 7 11196
imp 11197 89
all 11198
imp 11199 89
* 1 11196
+ 11201 5
= 225 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11200 11207
imp 11208 89
= 4380 11196
imp 11210 89
all 11211
imp 11212 89
+ 11201 558
= 225 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 11213 11219
imp 11220 89
* 7024 225
s 11222
= 11099 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 2244
= 567 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
= 7 11223
imp 11237 89
all 11238
imp 11239 89
+ 11228 5
= 567 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11240 11246
imp 11247 89
= 558 1
imp 11248 11249
imp 11236 11250
* 7083 567
s 11252
= 169 11253
imp 11254 89
all 11255
imp 11256 89
* 1 11253
+ 11258 17
= 515 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11257 11264
imp 11265 89
= 7 11253
imp 11267 89
all 11268
imp 11269 89
+ 11258 5
= 515 11271
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11270 11276
imp 11277 89
imp 11278 104
imp 11266 11279
all 11280
spec 11059 599 11080
spec 11281 655 11282
spec 11251 1 11283
* 3091 515
s 11285
= 4380 11286
imp 11287 89
all 11288
imp 11289 89
* 1 11286
+ 11291 558
= 655 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11290 11297
imp 11298 89
+ 3091 1
= 11300 3091
imp 11301 89
all 11302
imp 11303 89
+ 7024 1
= 11305 7024
imp 11306 89
all 11307
imp 11308 89
* 7024 655
s 11310
= 7 11311
imp 11312 89
all 11313
imp 11314 89
* 1 11311
+ 11316 5
= 558 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11315 11322
imp 11323 89
imp 11324 11248
imp 11309 11325
spec 10447 599 2137
spec 11326 655 11327
spec 92 1425 2137
mp 11304 11328 11329
mp 11299 11330 2137
mp 11221 11284 11331
* 4199 225
s 11333
= 169 11334
imp 11335 89
all 11336
imp 11337 89
* 1 11334
+ 11339 17
= 567 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11338 11345
imp 11346 89
subst 11347 17 558 2137 2137
mp 11209 11332 11348
subst 11194 655 1 11349 2137
subst 10956 225 5 11180 11350
subst 10936 558 17 10937 11351
mp 412 2137 11352
intro 11353
mp 10383 10918 11354
intro 11355
dne 11356
intro 11357
intro 11358
intro 11359
gen 11360
gen 11361
gen 11362
mp 7489 2137 11363
mp 9716 11364 2137
intro 11365
mp 9719 10381 11366
intro 11367
mp 9722 10317 11368
intro 11369
mp 9725 10275 11370
intro 11371
mp 10273 10274 11372
intro 11373
intro 11374
mp 10097 2137 2137
intro 11376
intro 11377
mp 10099 2137 11378
intro 11379
dne 11380
mp 10097 11375 11381
intro 11382
mp 9716 2137 2137
intro 11384
intro 11385
mp 10099 2137 11386
intro 11387
dne 11388
mp 9716 11383 11389
intro 11390
mp 10100 11391 2137
mp 10220 2137 11392
intro 11393
gen 11394
mp 10102 2137 11395
intro 11396
dne 11397
mp 10190 2137 11398
intro 11399
gen 11400
mp 10105 10161 11401
intro 11402
dne 11403
mp 9731 10090 11404
intro 11405
mp 9734 9774 11406
intro 11407
mp 9773 2137 11408
intro 11409
gen 11410
mp 5054 5061 11411
intro 11412
dne 11413
intro 11414
mp 1208 2137 5430
intro 11416
dne 11417
mp 1206 11415 11418
intro 11419
mp 1191 2137 2137
intro 11421
intro 11422
mp 1208 2137 11423
intro 11424
dne 11425
mp 1191 11420 11426
intro 11427
mp 1209 2137 2137
intro 11429
intro 11430
mp 1211 2137 11431
intro 11432
dne 11433
mp 1209 11428 11434
intro 11435
mp 373 2137 2137
intro 11437
intro 11438
mp 1211 2137 11439
intro 11440
dne 11441
mp 373 11436 11442
intro 11443
mp 1212 2137 2137
intro 11445
intro 11446
mp 1214 2137 11447
intro 11448
dne 11449
mp 1212 11444 11450
intro 11451
mp 356 2137 2137
intro 11453
intro 11454
mp 1214 2137 11455
intro 11456
dne 11457
mp 356 11452 11458
intro 11459
mp 1215 11460 2137
mp 9737 2137 11461
intro 11462
gen 11463
mp 1217 2137 11464
intro 11465
dne 11466
mp 9703 2137 11467
intro 11468
gen 11469
mp 1220 2137 11470
intro 11471
dne 11472
intro 11473
gen 11474
gen 11475
mp 1273 9670 11476
intro 11477
imp 11055 89
all 11479
imp 1158 89
all 11481
imp 11482 89
= 2244 285
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 283 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
all 11493
spec 513 567 2137
spec 11494 225 11495
spec 11483 5 11496
= 169 9895
imp 11498 89
all 11499
imp 11500 89
+ 9900 17
= 515 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11501 11507
imp 11508 89
= 7 9895
imp 11510 89
all 11511
imp 11512 89
+ 9900 5
= 515 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 11513 11519
imp 11520 89
imp 11521 104
imp 11509 11522
= 7 9949
imp 11524 89
all 11525
imp 11526 89
+ 9954 5
= 655 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11527 11533
imp 11534 89
imp 11535 104
imp 9962 11536
all 11537
= 7 9998
imp 11539 89
all 11540
imp 11541 89
+ 10003 5
= 558 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11542 11548
imp 11549 89
imp 11550 104
imp 10011 11551
all 11552
all 11553
= 2244 314
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
imp 312 11559
imp 11560 89
= 2244 326
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 325 11566
imp 11567 89
imp 11568 104
imp 11561 11569
all 11570
all 11571
all 11572
spec 339 225 2137
spec 11573 127 11574
spec 11554 17 11575
spec 11538 1 11576
spec 11523 5 11577
= 419 127
imp 11579 89
all 11580
imp 11581 89
= 224 225
imp 11583 89
all 11584
imp 11585 89
imp 10689 11521
imp 11586 11587
imp 1111 4036
all 11589
spec 11590 17 2137
spec 11588 1 11591
mp 11582 11592 2137
mp 11055 11593 2137
mp 5171 11578 11594
mp 5342 11595 2137
subst 10689 1 5 11596 2137
mp 10488 2137 11597
intro 11598
gen 11599
mp 11480 11497 11600
intro 11601
dne 11602
intro 11603
intro 11604
intro 11605
gen 11606
gen 11607
gen 11608
gen 11609
gen 11610
gen 11611
gen 11612
mp 1183 11478 11613
intro 11614
imp 888 847
imp 808 11616
all 11617
+ 225 17
+ 11619 1
= 11620 5
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 11618 11625
imp 11626 89
imp 11627 89
imp 808 11628
imp 11629 89
imp 11630 89
all 11631
+ 7702 1
= 11633 5
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 850 11638
imp 11639 89
imp 11640 89
imp 808 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
spec 860 113 2137
spec 11646 5 11647
imp 1771 10122
all 11649
all 11650
imp 11651 89
imp 678 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 1126 1079
imp 1111 11661
all 11662
all 11663
imp 11664 89
all 11665
= 6713 5
imp 11667 89
all 11668
imp 11669 89
= 8 225
imp 11671 89
all 11672
imp 11673 89
imp 11674 847
imp 808 11675
all 11676
= 2633 5
imp 11678 89
all 11679
imp 11680 89
imp 1158 1079
imp 1771 11682
all 11683
all 11684
imp 11685 89
all 11686
imp 11687 89
imp 11681 11688
imp 11677 11689
imp 808 11690
= 2637 5
imp 11692 89
all 11693
imp 11694 89
imp 4035 1079
imp 1016 11696
all 11697
all 11698
imp 11699 89
all 11700
imp 11701 89
imp 11695 11702
imp 850 11703
imp 808 11704
all 11705
imp 10737 1079
imp 1016 11707
all 11708
all 11709
imp 11710 89
all 11711
imp 11712 89
imp 5221 11713
imp 850 11714
imp 808 11715
all 11716
all 11717
spec 1092 127 2137
spec 11718 112 11719
spec 11706 17 11720
spec 11691 1 11721
mp 808 11722 2137
mp 11618 11723 2137
= 6713 11619
imp 11725 89
all 11726
imp 11727 89
= 2633 7702
imp 11729 89
all 11730
imp 11731 89
imp 11637 11681
imp 11732 11733
= 2637 17
imp 11735 89
all 11736
imp 11737 89
imp 108 11695
imp 11738 11739
all 11740
spec 125 127 2137
spec 11741 5665 11742
spec 11734 1 11743
= 5665 5665
spec 11726 5 2137
refl 5665
law 11747
mp 11745 11746 11748
intro 11749
mp 11728 11744 11750
mp 11624 11751 2137
mp 11670 11724 11752
imp 4035 292
imp 3891 11754
all 11755
all 11756
imp 11757 89
imp 1382 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
* 226 112
s 11767
= 224 11768
imp 11769 89
all 11770
imp 11771 89
* 1 11768
+ 11773 127
= 5 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11772 11779
imp 11780 89
= 127 3639
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 3637 11786
imp 11787 89
= 112 3639
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 3637 11793
imp 11794 89
imp 11788 11795
imp 1771 11796
all 11797
all 11798
imp 11799 89
imp 11781 11800
imp 11801 89
imp 11802 89
all 11803
imp 11674 936
imp 808 11805
all 11806
= 8 567
imp 11808 89
all 11809
imp 11810 89
imp 11811 1002
imp 808 11812
all 11813
* 568 127
s 11815
= 169 11816
imp 11817 89
all 11818
imp 11819 89
* 1 11816
+ 11821 17
= 5 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 11820 11827
imp 11828 89
= 225 1024
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 1022 11834
imp 11835 89
imp 11836 1038
imp 3891 11837
all 11838
all 11839
imp 11840 89
imp 11829 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 843 11846
imp 11814 11847
imp 998 11848
imp 843 892
imp 808 11850
all 11851
= 5 5335
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 5334 11857
imp 11858 89
= 567 1119
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 1117 11864
imp 11865 89
= 112 1119
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 1117 11871
imp 11872 89
imp 11866 11873
imp 1016 11874
all 11875
all 11876
imp 11877 89
imp 11859 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 888 11883
imp 11852 11884
imp 884 11885
all 11886
spec 1054 1 2137
spec 1053 5 11888
spec 11887 112 11889
spec 11849 17 11890
mp 804 11891 2137
mp 11807 11892 2137
= 11633 17
imp 11894 89
all 11895
imp 11896 89
= 113 7702
imp 11898 89
all 11899
imp 11900 89
= 128 7707
imp 11902 89
all 11903
imp 11904 89
+ 7707 1
= 11906 5
imp 11907 89
all 11908
imp 11909 89
imp 11910 1064
imp 11905 11911
= 6713 17
imp 11913 89
all 11914
imp 11915 89
imp 108 11670
imp 11916 11917
all 11918
spec 125 17 2137
spec 11919 11619 11920
spec 11912 5 11921
+ 17 225
= 11923 11619
spec 11899 225 2137
spec 5656 225 5657
mp 11924 11925 11926
intro 11927
mp 11901 11922 11928
mp 11897 11929 2137
mp 117 11893 11930
imp 4058 292
imp 4671 11932
all 11933
all 11934
imp 11935 89
imp 6954 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
spec 11942 1 2137
imp 1158 11795
imp 1771 11946
all 11947
all 11948
imp 11949 89
imp 11781 11950
imp 11951 89
spec 11761 17 2137
mp 11781 2137 2137
= 225 3955
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 3953 11959
imp 11960 89
= 127 3955
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 3953 11966
imp 11967 89
imp 11961 11968
imp 5216 11969
= 225 1119
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 1117 11975
imp 11976 89
imp 11866 11977
imp 4671 11978
all 11979
spec 11980 5 2137
spec 11970 1 11981
mp 1771 11982 2137
* 246 558
s 11984
= 7 11985
imp 11986 89
all 11987
imp 11988 89
* 1 11985
+ 11990 5
= 2244 11991
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 11989 11996
imp 11997 89
imp 11998 11961
imp 5216 11999
imp 4058 11866
imp 4671 12001
all 12002
spec 12003 5 2137
spec 12000 1 12004
mp 1771 12005 2137
mp 1158 12006 2137
mp 11788 11983 12007
intro 12008
intro 12009
gen 12010
gen 12011
mp 11949 11954 12012
intro 12013
mp 11952 11953 12014
intro 12015
mp 11763 11945 12016
intro 12017
intro 12018
mp 11799 2137 2137
intro 12020
intro 12021
mp 11801 2137 12022
intro 12023
dne 12024
mp 11799 12019 12025
intro 12026
intro 11954
intro 12028
mp 11801 2137 12029
intro 12030
dne 12031
mp 11781 12027 12032
intro 12033
mp 11802 12034 2137
mp 11944 2137 12035
intro 12036
gen 12037
mp 11804 11931 12038
intro 12039
dne 12040
mp 11766 2137 12041
intro 12042
gen 12043
mp 11666 11753 12044
intro 12045
dne 12046
intro 12047
mp 11624 2137 2137
intro 12049
intro 12050
mp 11626 2137 12051
intro 12052
dne 12053
mp 11624 12048 12054
intro 12055
mp 11618 2137 2137
intro 12057
intro 12058
mp 11626 2137 12059
intro 12060
dne 12061
mp 11618 12056 12062
intro 12063
mp 11627 2137 2137
intro 12065
intro 12066
mp 11629 2137 12067
intro 12068
dne 12069
mp 11627 12064 12070
intro 12071
mp 808 2137 2137
intro 12073
intro 12074
mp 11629 2137 12075
intro 12076
dne 12077
mp 808 12072 12078
intro 12079
mp 11630 12080 2137
mp 11660 2137 12081
intro 12082
gen 12083
mp 11632 11648 12084
intro 12085
dne 12086
gen 12087
gen 12088
gen 12089
gen 12090
mp 1143 11615 12091
intro 12092
= 169 127
imp 12094 89
all 12095
imp 12096 89
imp 1126 11795
imp 12097 12098
all 12099
all 12100
imp 12101 89
all 12102
imp 12103 89
imp 843 12104
all 12105
= 25 17
imp 12107 89
all 12108
imp 12109 89
spec 12105 5 2137
spec 92 5 2137
mp 12110 12111 12112
intro 12113
= 169 223
imp 12115 89
all 12116
imp 12117 89
imp 12118 12098
all 12119
all 12120
imp 12121 89
all 12122
imp 12123 89
imp 943 12124
imp 12105 12125
all 12126
imp 1696 1080
all 12128
all 12129
imp 12130 89
all 12131
imp 12132 89
imp 3520 12133
ind 12105
= 0 285
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 283 12140
imp 12141 89
imp 3646 12142
imp 1696 12143
all 12144
all 12145
spec 12131 0 2137
mp 12146 12147 3554
intro 12148
intro 12149
mp 12134 12135 12150
mp 843 2137 2137
= 169 226
imp 12153 89
all 12154
imp 12155 89
imp 1158 1038
imp 12156 12157
all 12158
all 12159
imp 12160 89
all 12161
imp 12162 89
imp 3962 89
all 12164
imp 1126 89
all 12166
imp 12167 89
= 558 285
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 283 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
all 12178
spec 513 225 2137
spec 12179 127 12180
spec 12168 5 12181
imp 4035 11873
imp 1737 12183
all 12184
all 12185
imp 12186 89
all 12187
imp 12188 89
= 169 10664
imp 12190 89
all 12191
imp 12192 89
+ 10669 17
= 5 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12193 12199
imp 12200 89
imp 11977 11873
imp 1111 12202
all 12203
all 12204
imp 12205 89
imp 12201 12206
imp 12207 89
imp 12208 89
all 12209
= 341 225
imp 12211 89
all 12212
imp 12213 89
= 59 567
imp 12215 89
all 12216
imp 12217 89
imp 11674 12218
imp 808 12219
all 12220
* 226 567
s 12222
= 169 12223
imp 12224 89
all 12225
imp 12226 89
* 1 12223
+ 12228 17
= 5 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12227 12234
imp 12235 89
= 567 1151
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 1149 12241
imp 12242 89
= 112 1151
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 1149 12248
imp 12249 89
imp 12243 12250
imp 1771 12251
all 12252
all 12253
imp 12254 89
imp 12236 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 11674 12260
imp 12221 12261
imp 12214 12262
= 341 567
imp 12264 89
all 12265
imp 12266 89
= 59 515
imp 12268 89
all 12269
imp 12270 89
imp 843 12271
imp 808 12272
all 12273
= 5 10481
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 10479 12279
imp 12280 89
= 515 4028
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 4026 12286
imp 12287 89
= 112 4028
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 4026 12293
imp 12294 89
imp 12288 12295
imp 1016 12296
all 12297
all 12298
imp 12299 89
imp 12281 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 11811 12305
imp 12274 12306
imp 12267 12307
all 12308
= 655 1024
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 1022 12314
imp 12315 89
imp 12316 1038
imp 1016 12317
all 12318
all 12319
imp 12320 89
imp 1012 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 843 12326
imp 1005 12327
imp 998 12328
all 12329
all 12330
spec 1054 5 2137
spec 12331 112 12332
spec 12309 17 12333
spec 12263 1 12334
mp 884 12335 2137
= 8 515
imp 12337 89
all 12338
imp 12339 89
imp 12340 12218
imp 808 12341
spec 12342 1 2137
mp 808 12343 2137
= 128 567
imp 12345 89
all 12346
imp 12347 89
= 25 225
imp 12349 89
all 12350
imp 12351 89
imp 11670 108
imp 12352 12353
spec 125 1 2137
spec 124 112 12355
spec 12354 225 12356
mp 888 12357 2137
mp 12348 12358 2137
mp 11811 12344 12359
intro 12360
intro 12361
gen 12362
mp 895 12336 12363
= 2637 127
imp 12365 89
all 12366
imp 12367 89
imp 5221 108
imp 4176 12369
spec 124 567 12355
spec 12370 112 12371
* 223 515
s 12373
= 7 12374
imp 12375 89
all 12376
imp 12377 89
* 1 12374
+ 12379 5
= 655 12380
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
imp 12378 12385
imp 12386 89
= 8 655
imp 12388 89
all 12389
imp 12390 89
imp 12387 12391
= 8 558
imp 12393 89
all 12394
imp 12395 89
imp 1158 12396
all 12397
= 8 2244
imp 12399 89
all 12400
imp 12401 89
imp 11490 12402
all 12403
all 12404
spec 1059 567 2137
spec 12405 225 12406
spec 12398 17 12407
spec 12392 1 12408
mp 3962 12409 2137
mp 12340 12372 12410
mp 12368 12411 2137
mp 888 12364 12412
imp 4058 12250
imp 3570 12414
all 12415
all 12416
imp 12417 89
all 12418
imp 12419 89
spec 12418 1 2137
= 5 225
imp 12422 89
= 419 515
imp 12424 89
all 12425
imp 12426 89
= 567 11543
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 11542 12432
imp 12433 89
= 127 11543
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 11542 12439
imp 12440 89
imp 12434 12441
imp 12427 12442
= 225 4028
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 4026 12448
imp 12449 89
imp 12288 12450
imp 3891 12451
all 12452
spec 12453 5 2137
spec 12443 1 12454
mp 1111 12455 2137
= 7 10592
imp 12457 89
all 12458
imp 12459 89
+ 10597 5
= 1473 12461
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12460 12466
imp 12467 89
imp 12468 12434
imp 12427 12469
imp 4082 12288
imp 3891 12471
all 12472
spec 12473 5 2137
spec 12470 1 12474
mp 1111 12475 2137
mp 4035 12476 2137
mp 11977 12456 12477
intro 12478
= 25 567
imp 12480 89
all 12481
imp 12482 89
spec 4180 225 4181
spec 4187 225 4188
mp 1737 12485 2137
mp 12483 12484 12486
mp 12423 12487 2137
mp 1111 12479 12488
mp 11873 2137 12489
intro 12490
* 6 655
s 12492
= 169 12493
imp 12494 89
all 12495
imp 12496 89
* 1 12493
+ 12498 17
= 127 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12497 12504
imp 12505 89
subst 4215 5 225 2137 4217
* 568 558
s 12508
= 7 12509
imp 12510 89
all 12511
imp 12512 89
* 1 12509
+ 12514 5
= 2244 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12513 12520
imp 12521 89
* 516 655
s 12523
= 7 12524
imp 12525 89
all 12526
imp 12527 89
* 1 12524
+ 12529 5
= 127 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 12528 12535
imp 12536 89
= 224 12509
imp 12538 89
all 12539
imp 12540 89
+ 12514 127
= 2244 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12541 12547
imp 12548 89
* 516 2244
s 12550
= 1370 12551
imp 12552 89
all 12553
imp 12554 89
* 1 12551
+ 12556 225
= 1473 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12555 12562
imp 12563 89
= 7 12551
imp 12565 89
all 12566
imp 12567 89
+ 12556 5
= 1473 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12568 12574
imp 12575 89
imp 12576 4859
imp 12564 12577
* 725 1473
s 12579
= 169 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 17
= 2428 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
= 7 12580
imp 12594 89
all 12595
imp 12596 89
+ 12585 5
= 2428 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12597 12603
imp 12604 89
imp 12605 104
imp 12593 12606
all 12607
* 246 2428
s 12609
= 169 12610
imp 12611 89
all 12612
imp 12613 89
* 1 12610
+ 12615 17
= 2502 12616
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 12614 12621
imp 12622 89
= 7 12610
imp 12624 89
all 12625
imp 12626 89
+ 12615 5
= 2502 12628
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
imp 12627 12633
imp 12634 89
imp 12635 104
imp 12623 12636
all 12637
all 12638
= 4133 314
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 312 12644
imp 12645 89
= 4133 326
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 325 12651
imp 12652 89
imp 12653 104
imp 12646 12654
all 12655
all 12656
all 12657
spec 339 558 2137
spec 12658 655 12659
spec 12639 225 12660
spec 12608 112 12661
spec 12578 1 12662
mp 12549 12663 2137
mp 12522 12664 2137
subst 12537 112 1 12665 2137
intro 12666
* 6 2244
s 12668
= 169 12669
imp 12670 89
all 12671
imp 12672 89
* 1 12669
+ 12674 17
= 1473 12675
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 12673 12680
imp 12681 89
= 1 567
refl 225
law 12684
subst 12683 225 5 12507 12685
subst 12682 5 225 12686 2137
mp 12522 12667 12687
subst 12506 225 5 12507 12688
mp 11873 2137 12689
intro 12690
mp 12423 12491 12691
intro 12692
dne 12693
intro 12694
intro 12695
gen 12696
gen 12697
mp 12186 12421 12698
intro 12699
intro 12700
mp 12205 2137 2137
intro 12702
intro 12703
mp 12207 2137 12704
intro 12705
dne 12706
mp 12205 12701 12707
intro 12708
mp 12201 2137 2137
intro 12710
intro 12711
mp 12207 2137 12712
intro 12713
dne 12714
mp 12201 12709 12715
intro 12716
mp 12208 12717 2137
mp 12420 2137 12718
intro 12719
gen 12720
mp 12210 12413 12721
intro 12722
dne 12723
mp 12189 2137 12724
intro 12725
gen 12726
mp 12165 12182 12727
intro 12728
dne 12729
mp 12163 2137 12730
intro 12731
gen 12732
mp 12103 12152 12733
intro 12734
dne 12735
intro 12736
= 25 168
imp 12738 89
all 12739
imp 12740 89
imp 186 108
imp 12741 12742
spec 124 193 12355
spec 12743 17 12744
spec 102 1 2137
mp 102 12745 12746
mp 943 12747 2137
mp 843 12737 12748
intro 12749
intro 12750
gen 12751
mp 12127 12151 12752
mp 12106 12114 12753
intro 12754
intro 12755
intro 12756
gen 12757
gen 12758
gen 12759
gen 12760
mp 1093 12093 12761
intro 12762
mp 289 2137 2137
intro 12764
intro 12765
mp 291 2137 12766
intro 12767
dne 12768
+ 5 284
= 12770 127
spec 12350 284 2137
* 5 308
+ 17 12773
= 12774 1
= 1 225
refl 127
law 12777
subst 12776 127 285 2137 12778
= 25 42
spec 15 5 2137
spec 12780 284 12781
subst 12775 285 127 12779 12782
mp 12771 12772 12783
intro 12784
mp 12352 2137 12785
intro 12786
gen 12787
mp 288 12769 12788
intro 12789
dne 12790
intro 12791
gen 12792
gen 12793
gen 12794
gen 12795
mp 1060 12763 12796
intro 12797
= 7 127
imp 12799 89
all 12800
imp 12801 89
* 11165 1
* 10664 17
s 12804
= 12803 12805
imp 12806 89
all 12807
imp 12808 89
imp 12802 12809
all 12810
imp 12811 89
all 12812
imp 204 892
imp 808 12814
all 12815
* 6 567
s 12817
* 12818 1
* 3949 17
s 12820
= 12819 12821
imp 12822 89
all 12823
imp 12824 89
imp 943 12825
all 12826
imp 12827 89
all 12828
imp 12829 89
imp 12816 12830
imp 884 12831
spec 960 17 2137
spec 12832 5 12833
mp 998 12834 2137
mp 1005 12835 2137
= 419 10664
imp 12837 89
all 12838
imp 12839 89
+ 10669 112
= 5 12841
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 12840 12846
imp 12847 89
imp 1126 11873
imp 1111 12849
all 12850
all 12851
imp 12852 89
imp 12848 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
* 308 5
s 12859
* 307 225
+ 12861 17
* 12860 12862
+ 225 12863
= 12864 314
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 312 12869
imp 12870 89
* 12223 112
s 12872
* 12222 515
+ 12874 127
* 12873 12875
+ 515 12876
= 12877 1024
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 1022 12882
imp 12883 89
imp 1031 12884
imp 1016 12885
all 12886
all 12887
imp 12888 89
imp 12871 12889
imp 12890 89
s 293
* 278 127
+ 12893 5
* 12892 12894
+ 127 12895
spec 12856 12896 2137
= 25 307
imp 12898 89
all 12899
imp 12900 89
imp 121 4186
spec 175 5 2137
spec 12902 278 12903
= 128 307
imp 12905 89
all 12906
imp 12907 89
= 25 127
imp 12909 89
all 12910
imp 12911 89
= 113 225
imp 12913 89
all 12914
imp 12915 89
imp 11670 121
imp 12916 12917
= 128 17
imp 12919 89
all 12920
imp 12921 89
imp 108 1064
imp 12922 12923
all 12924
spec 125 5 2137
spec 12925 112 12926
spec 12918 278 12927
mp 12912 12928 2137
+ 3848 1
= 12930 307
imp 12931 89
all 12932
imp 12933 89
= 128 3848
imp 12935 89
all 12936
imp 12937 89
= 6713 2692
imp 12939 89
all 12940
imp 12941 89
+ 2692 1
= 12943 5
imp 12944 89
all 12945
imp 12946 89
imp 12947 11670
imp 12942 12948
= 2633 17
imp 12950 89
all 12951
imp 12952 89
imp 108 11681
imp 12953 12954
all 12955
spec 125 112 2137
spec 12956 3825 12957
spec 12949 278 12958
= 112 3825
imp 4859 11670
spec 110 112 2137
spec 12961 3825 12962
= 1 3848
spec 56 112 2137
refl 3825
law 12966
subst 12964 3825 112 12965 12967
mp 12960 12963 12968
mp 12938 12959 12969
= 128 127
imp 12971 89
all 12972
imp 12973 89
= 341 223
imp 12975 89
all 12976
imp 12977 89
= 12943 231
imp 12979 89
all 12980
imp 12981 89
imp 11670 12982
imp 12978 12983
= 341 226
imp 12985 89
all 12986
imp 12987 89
+ 3863 1
= 12989 664
imp 12990 89
all 12991
imp 12992 89
imp 108 12993
imp 12988 12994
all 12995
= 12989 148
imp 12997 89
all 12998
imp 12999 89
imp 108 13000
imp 998 13001
all 13002
all 13003
spec 157 51 2137
spec 13004 168 13005
spec 12996 112 13006
spec 12984 112 13007
mp 9421 13008 9449
spec 92 112 2137
mp 12974 13009 13010
mp 12934 12970 13011
mp 12908 12929 13012
mp 12901 12904 13013
mp 312 2137 13014
* 1 12894
+ 13016 127
* 13017 279
+ 13018 5
= 12896 13019
spec 12866 13017 2137
s 975
* 13022 12862
+ 225 13023
* 1 12862
+ 13025 225
* 13026 308
+ 13027 17
= 13024 13028
* 10664 1
s 13030
* 10663 567
+ 13032 5
* 13031 13033
+ 567 13034
* 1 13033
+ 13036 567
* 13037 10664
+ 13038 5
= 13035 13039
all 13040
* 12223 1
s 13042
* 12222 17
+ 13044 5
* 13043 13045
+ 17 13046
* 1 13045
+ 13048 17
* 13049 12223
+ 13050 5
= 13047 13051
all 13052
all 13053
spec 973 278 2137
spec 13054 127 13055
spec 13041 5 13056
spec 13029 1 13057
mp 13020 13021 13058
intro 13059
mp 12868 13015 13060
intro 13061
mp 12871 2137 13062
* 1018 1
= 13064 12876
imp 13065 89
all 13066
imp 13067 89
* 10475 1
= 13069 5
imp 13070 89
all 13071
imp 13072 89
+ 655 5
= 13074 10481
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 10479 13079
imp 13080 89
imp 13073 13081
imp 10488 13082
+ 13032 112
* 12805 13084
= 169 10494
imp 13086 89
all 13087
imp 13088 89
+ 10499 17
= 558 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13089 13095
imp 13096 89
* 10494 1
= 13098 5
imp 13099 89
all 13100
imp 13101 89
+ 558 5
= 13103 13090
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13089 13108
imp 13109 89
imp 13102 13110
imp 13097 13111
all 13112
= 169 11985
imp 13114 89
all 13115
imp 13116 89
+ 11990 17
= 2244 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13117 13123
imp 13124 89
* 11985 1
= 13126 5
imp 13127 89
all 13128
imp 13129 89
+ 2244 5
= 13131 13118
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
imp 13117 13136
imp 13137 89
imp 13130 13138
imp 13125 13139
all 13140
all 13141
= 1473 314
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 312 13147
imp 13148 89
+ 1473 5
= 13150 314
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 312 13155
imp 13156 89
imp 979 13157
imp 13149 13158
all 13159
all 13160
all 13161
spec 993 567 2137
spec 13162 225 13163
spec 13142 5 13164
spec 13113 1 13165
spec 13083 13085 13166
mp 1031 13167 2137
= 13064 12873
imp 13169 89
all 13170
imp 13171 89
* 568 515
s 13173
* 13174 127
s 13175
= 13069 13176
imp 13177 89
all 13178
imp 13179 89
* 13176 5
= 13069 13181
imp 13182 89
all 13183
imp 13184 89
imp 13180 13185
= 13098 17
imp 13187 89
all 13188
imp 13189 89
= 13098 69
imp 13191 89
all 13192
imp 13193 89
imp 13190 13194
all 13195
spec 828 11165 2137
spec 13196 12805 13197
spec 13186 13084 13198
= 7 567
imp 13200 89
all 13201
imp 13202 89
* 6 515
s 13204
* 13205 1
= 13206 13176
imp 13207 89
all 13208
imp 13209 89
imp 13203 13210
spec 13211 5 2137
mp 1016 13212 2137
mp 13172 13199 13213
mp 13068 13168 13214
intro 13215
intro 13216
gen 13217
gen 13218
mp 12888 13063 13219
intro 13220
mp 12891 12897 13221
intro 13222
mp 12858 2137 13223
intro 13224
gen 13225
mp 12813 12836 13226
intro 13227
dne 13228
intro 13229
intro 13230
intro 13231
gen 13232
gen 13233
gen 13234
gen 13235
mp 1055 12798 13236
intro 13237
mp 312 2137 2137
intro 13239
intro 13240
mp 320 2137 13241
intro 13242
dne 13243
mp 312 2137 13244
mp 318 2137 2137
intro 13246
intro 13247
mp 320 2137 13248
intro 13249
dne 13250
+ 567 17
= 13252 12841
imp 13253 89
all 13254
imp 13255 89
= 13030 17
imp 13257 89
all 13258
+ 12228 127
= 7033 13260
imp 13261 89
all 13262
imp 13263 89
* 8 10664
+ 13265 112
= 13252 13266
spec 13262 8 2137
* 18 12223
+ 13269 127
= 5655 13270
* 5 10664
+ 13272 112
= 1 515
refl 567
law 13275
subst 13274 567 13273 2137 13276
* 17 12223
+ 13278 127
+ 13279 1
= 13280 13270
* 12223 5
= 1 13282
refl 13030
law 13284
subst 13283 13030 17 2137 13285
subst 2150 17 13030 13286 2342
+ 13279 13282
= 13288 1
* 127 225
* 1 13290
* 5 13290
+ 1876 112
+ 13292 13293
+ 5 13294
+ 4702 13295
+ 13291 13296
+ 1 13297
= 1 13270
= 13270 1
+ 13292 1876
+ 5 13301
+ 4702 13302
+ 13291 13303
+ 1 13304
+ 13305 112
* 225 567
* 5 13307
* 17 13307
+ 13309 4860
+ 17 13310
+ 1697 13311
+ 13308 13312
+ 5 13313
+ 13314 127
= 13315 1
+ 13304 112
+ 1 13317
+ 13313 127
+ 5 13319
= 13320 8
= 13319 1
+ 13303 112
+ 13291 13323
+ 13312 127
+ 13308 13325
+ 13308 1
= 13326 13327
= 13325 1
+ 13302 112
+ 4702 13330
+ 13311 127
+ 1697 13332
= 13333 7966
= 13332 1
+ 13301 112
+ 5 13336
+ 13310 127
+ 17 13338
= 13339 25
+ 13310 1
+ 4860 1
+ 13309 13342
= 13341 13343
* 567 515
* 112 13345
+ 13346 5
+ 13347 1
+ 13346 8
= 13348 13349
all 13350
spec 23 13292 2137
spec 13351 1876 13352
spec 13344 112 13353
refl 13337
law 13355
subst 13340 13336 13294 13354 13356
+ 13311 1
+ 17 13341
= 13358 13359
= 159 8213
all 13361
spec 23 5 2137
spec 13362 13301 13363
spec 13360 112 13364
subst 13335 13337 13295 13357 13365
refl 13331
law 13367
subst 13334 13330 13295 13366 13368
+ 13312 1
+ 1697 13358
= 13370 13371
spec 8004 13302 8005
spec 13372 112 13373
subst 13329 13331 13296 13369 13374
refl 13324
law 13376
subst 13328 13323 13296 13375 13377
+ 13313 1
+ 13308 13370
= 13379 13380
* 17 13345
+ 13382 5
+ 13383 1
+ 13382 8
= 13384 13385
all 13386
spec 23 13291 2137
spec 13387 13303 13388
spec 13381 112 13389
subst 13322 13324 13297 13378 13390
refl 13318
law 13392
subst 13321 13317 13297 13391 13393
+ 13314 1
+ 5 13379
= 13395 13396
spec 23 1 2137
spec 22 13304 13398
spec 13397 112 13399
subst 13316 13318 13298 13394 13400
= 13270 6798
= 13269 1
+ 13290 225
+ 51 13404
* 13 13405
+ 13307 567
+ 51 13407
* 10938 13408
= 13409 1
+ 13291 4702
+ 1 13411
+ 13412 13302
+ 13308 1697
+ 5 13414
+ 13415 13311
= 13416 1
+ 13411 13302
+ 1 13418
+ 13414 13311
+ 5 13420
= 13421 8
+ 13414 1
+ 13308 7966
= 13423 13424
spec 13387 4702 13388
spec 13425 13302 13426
refl 13419
law 13428
subst 13422 13418 13304 13427 13429
+ 13415 1
+ 5 13423
= 13431 13432
spec 22 13411 13398
spec 13433 13302 13434
subst 13417 13419 13305 13430 13435
* 1 13405
* 5 13405
+ 13437 13438
* 5 13408
* 17 13408
+ 13440 13441
= 13442 1
+ 13412 13438
+ 13415 13441
= 13445 13431
= 13441 1
* 5 51
* 5 13404
+ 13448 13449
* 17 13407
+ 6655 13451
= 13452 1
+ 5 13449
+ 17 13451
= 13455 25
+ 13307 1
* 17 13457
+ 13309 70
= 13458 13459
* 112 8
+ 148 817
= 13461 13462
all 13463
spec 74 5 2137
spec 13464 13290 13465
spec 13460 225 13466
refl 13454
law 13468
subst 13456 13449 13301 13467 13469
+ 1 13451
= 13452 13471
spec 53 5 2137
refl 13450
law 13474
subst 13472 13448 5 13473 13475
subst 13453 13454 13302 13470 13476
* 17 341
+ 6655 70
= 13478 13479
spec 13464 51 13465
spec 13480 13404 13481
subst 13447 13450 13302 13477 13482
refl 13444
law 13484
subst 13446 13438 13302 13483 13485
+ 1 13441
= 13442 13487
= 13440 1
* 1 13404
+ 52 13490
* 5 13407
+ 13448 13492
= 13493 1
+ 1 13490
+ 5 13492
= 13496 8
* 5 13457
+ 13308 59
= 13498 13499
spec 74 1 2137
spec 73 13290 13501
spec 13500 225 13502
refl 13495
law 13504
subst 13497 13490 13411 13503 13505
+ 1 13492
= 13493 13507
spec 53 1 2137
refl 13491
law 13510
subst 13508 52 1 13509 13511
subst 13494 13495 13412 13506 13512
* 5 341
+ 13448 59
= 13514 13515
spec 73 51 13501
spec 13516 13404 13517
subst 13489 13491 13412 13513 13518
refl 13439
law 13520
subst 13488 13437 13412 13519 13521
subst 13443 13444 13413 13486 13522
* 10938 1
+ 59 70
= 13524 13525
spec 80 1 2137
spec 79 5 13527
spec 13526 13405 13528
subst 13410 13439 13413 13523 13529
subst 13410 13413 13305 13436 13530
* 13 10664
* 10938 12223
= 13533 13524
= 12223 1
+ 13404 51
+ 13407 51
= 13537 1
+ 13290 2630
+ 13307 341
+ 51 13457
= 13540 13541
+ 13345 8
+ 13345 1
+ 5 13544
= 13543 13545
all 13546
spec 34 13290 2137
spec 13547 51 13548
spec 13542 225 13549
+ 13290 2644
+ 13307 2646
= 13552 13457
refl 13551
law 13554
subst 13553 2644 2630 2652 13555
+ 13407 1
+ 13307 2633
= 13557 13558
+ 13345 5
+ 13560 1
= 13561 13543
all 13562
spec 23 13290 2137
spec 13563 225 13564
spec 13559 51 13565
subst 13538 13551 13539 13556 13566
subst 13538 13539 13405 13550 13567
s 13404
= 1 13537
+ 13404 0
s 13571
+ 13407 0
s 13573
= 13574 193
add0 13404
law 13576
refl 13572
law 13578
subst 13575 13571 13404 13577 13579
addS 13404 0
law 13581
subst 13538 13572 13569 13580 13582
refl 13536
law 13584
subst 13570 13536 13569 13583 13585
= 12223 193
= 12222 1
* 6709 225
* 2630 567
= 13590 1
+ 225 13290
spec 2650 13290 2651
+ 2692 13290
+ 2694 13307
+ 1 13307
= 13595 13596
refl 13594
law 13598
subst 13597 2692 225 2700 13599
* 2630 1
+ 55 7395
= 13601 13602
spec 2717 127 2718
spec 13603 225 13604
subst 13591 13594 13592 13600 13605
subst 13591 13592 13404 13593 13606
= 12222 2722
refl 10663
law 13609
subst 13608 223 6709 6735 13610
subst 13588 13589 13404 13607 13611
refl 10664
law 13613
subst 13587 10663 13404 13612 13614
subst 13535 13569 13536 13586 13615
subst 13535 13536 13405 13568 13616
refl 13532
law 13618
subst 13534 10664 13405 13617 13619
= 13269 12228
spec 12780 1 12781
refl 13265
law 13623
subst 13621 8 13 13622 13624
subst 13403 13532 13406 13620 13625
subst 13403 13406 13305 13531 13626
refl 13266
law 13628
subst 13402 13265 13305 13627 13629
subst 13300 13306 13298 13401 13630
subst 13299 13266 13298 13631 13629
+ 13295 13412
+ 4860 127
+ 13309 13634
+ 17 13635
+ 13636 13415
= 13637 1
+ 4702 13294
+ 13291 13639
+ 1 13640
+ 5 13641
+ 1697 13635
+ 13308 13643
+ 5 13644
+ 17 13645
= 13646 1
+ 5 13640
+ 1 13648
+ 17 13644
+ 5 13650
= 13651 8
= 13650 1
+ 5 13639
+ 13291 13654
+ 17 13643
+ 13308 13656
= 13657 13327
+ 17 7966
+ 1697 25
= 13659 13660
all 8215
spec 34 5 2137
spec 13662 4702 13663
spec 13661 13294 13664
refl 13655
law 13666
subst 13658 13654 13296 13665 13667
+ 17 13327
+ 13308 25
= 13669 13670
spec 13662 13291 13663
spec 13671 13639 13672
subst 13653 13655 13297 13668 13673
refl 13649
law 13675
subst 13652 13648 13297 13674 13676
spec 13662 1 13663
spec 32 13640 13678
subst 13647 13649 13298 13677 13679
+ 13294 13412
+ 5 13681
+ 13635 13415
+ 17 13683
= 13684 25
= 13683 1
+ 4702 13293
+ 13291 13687
+ 1 13688
+ 13292 13689
+ 1697 13634
+ 13308 13691
+ 5 13692
+ 13309 13693
= 13694 1
+ 13292 13688
+ 1 13696
+ 13309 13692
+ 5 13698
= 13699 8
= 13698 1
+ 13292 13687
+ 13291 13702
+ 13309 13691
+ 13308 13704
= 13705 13327
+ 13309 7966
+ 13309 1
+ 1697 13708
= 13707 13709
+ 13346 1
+ 5 13711
= 13349 13712
all 13713
spec 34 13292 2137
spec 13714 4702 13715
spec 13710 13293 13716
refl 13703
law 13718
subst 13706 13702 13639 13717 13719
+ 13309 13327
+ 13308 13708
= 13721 13722
spec 13714 13291 13715
spec 13723 13687 13724
subst 13701 13703 13640 13720 13725
refl 13697
law 13727
subst 13700 13696 13640 13726 13728
+ 13309 8
+ 5 13708
= 13730 13731
spec 13714 1 13715
spec 13732 13688 13733
subst 13695 13697 13641 13729 13734
+ 13293 13412
+ 13292 13736
+ 13634 13415
+ 13309 13738
= 13739 13708
= 13738 1
+ 4702 112
+ 13291 13742
+ 1 13743
+ 1876 13744
+ 1697 127
+ 13308 13746
+ 5 13747
+ 4860 13748
= 13749 1
+ 1876 13743
+ 1 13751
+ 4860 13747
+ 5 13753
= 13754 8
= 13753 1
+ 1876 13742
+ 13291 13757
+ 4860 13746
+ 13308 13759
= 13760 13327
+ 4860 7966
+ 1697 13342
= 13762 13763
* 112 515
+ 13765 8
+ 13765 1
+ 5 13767
= 13766 13768
all 13769
spec 34 1876 2137
spec 13770 4702 13771
spec 13764 112 13772
refl 13758
law 13774
subst 13761 13757 13687 13773 13775
+ 4860 13327
+ 13308 13342
= 13777 13778
spec 13770 13291 13771
spec 13779 13742 13780
subst 13756 13758 13688 13776 13781
refl 13752
law 13783
subst 13755 13751 13688 13782 13784
+ 4860 8
+ 5 13342
= 13786 13787
spec 13770 1 13771
spec 13788 13743 13789
subst 13750 13752 13689 13785 13790
+ 112 13412
+ 1876 13792
+ 127 13415
+ 4860 13794
= 13795 13342
= 13794 1
+ 112 13411
+ 1 13798
+ 127 13414
+ 5 13800
= 13801 8
= 13800 1
+ 112 4702
+ 13291 13804
+ 127 1697
+ 13308 13806
= 13807 13327
spec 6799 4702 6800
refl 13805
law 13810
subst 13808 13804 13742 13809 13811
+ 127 13327
+ 13308 128
= 13813 13814
spec 7737 13291 7738
spec 13815 4702 13816
subst 13803 13805 13743 13812 13817
refl 13799
law 13819
subst 13802 13798 13743 13818 13820
spec 7737 1 7738
spec 5645 13411 13822
subst 13797 13799 13744 13821 13823
refl 13793
law 13825
subst 13796 13792 13744 13824 13826
+ 13634 1
+ 4860 128
= 13828 13829
+ 13765 5
+ 13831 1
= 13832 13766
all 13833
spec 23 1876 2137
spec 13834 112 13835
spec 13830 13412 13836
subst 13741 13793 13745 13827 13837
subst 13741 13745 13689 13791 13838
refl 13737
law 13840
subst 13740 13736 13689 13839 13841
+ 13635 1
+ 13309 13828
= 13843 13844
spec 13351 13293 13352
spec 13845 13412 13846
subst 13686 13737 13690 13842 13847
subst 13686 13690 13641 13735 13848
refl 13682
law 13850
subst 13685 13681 13641 13849 13851
+ 13636 1
+ 17 13843
= 13853 13854
spec 13362 13294 13363
spec 13855 13412 13856
subst 13638 13682 13642 13852 13857
subst 13638 13642 13298 13680 13858
+ 13295 13030
+ 13636 13282
= 13861 13853
= 13282 1
* 13405 1
* 13408 5
= 13865 1
* 13404 1
+ 55 13867
* 13407 5
+ 342 13869
= 13870 1
+ 1 13867
+ 5 13869
= 13873 8
= 13869 1
* 13290 1
+ 13876 7395
* 13307 5
+ 13878 7937
= 13879 1
+ 13291 7395
+ 13308 7937
= 13882 13327
refl 13881
law 13884
subst 13883 7395 4702 8103 13885
+ 1 7937
= 13879 13887
= 13878 1
* 127 4702
* 225 1697
= 13891 1
* 4650 225
* 1876 1
* 5 7395
= 13894 13895
spec 86 1 2137
spec 85 127 13897
spec 13896 225 13898
* 6638 225
* 7927 567
= 13901 2722
refl 13900
law 13903
subst 13902 6638 4650 8063 13904
= 1 13901
* 7927 1
* 225 59
= 13907 13908
* 7937 1
* 567 59
= 13910 13911
all 13912
spec 86 127 2137
spec 13913 1 13914
spec 13909 225 13915
subst 13906 13900 13890 13916 13904
subst 13892 13900 13893 13905 13917
subst 13892 13893 13291 13899 13918
* 127 7395
* 225 7937
= 13921 7395
refl 13920
law 13923
subst 13922 7395 4702 8103 13924
* 13307 1
* 225 7934
= 13926 13927
spec 13913 225 13914
spec 13928 1 13929
subst 13889 13920 13890 13925 13930
subst 13889 13890 13291 13919 13931
refl 13877
law 13933
subst 13888 13876 13291 13932 13934
subst 13880 13881 13411 13886 13935
* 13407 1
+ 13926 7934
= 13937 13938
* 13560 1
* 13345 1
+ 13941 59
= 13940 13942
all 13943
spec 80 13290 2137
spec 13944 225 13945
spec 13939 1 13946
subst 13875 13877 13411 13936 13947
refl 13872
law 13949
subst 13874 13867 13411 13948 13950
+ 1 13869
= 13870 13952
refl 13868
law 13954
subst 13953 55 1 3323 13955
subst 13871 13872 13412 13951 13956
* 13408 1
+ 55 13937
= 13958 13959
spec 2717 13404 2718
spec 13960 1 13961
subst 13866 13868 13412 13957 13962
= 13282 64
subst 13964 10664 13405 13617 13285
subst 13863 13864 13412 13963 13965
refl 13860
law 13967
subst 13862 13030 13412 13966 13968
+ 1 13282
= 13288 13970
= 13279 1
= 13279 6798
= 13278 1
= 13278 70
refl 13272
law 13976
subst 13975 10664 13405 13617 13977
subst 13974 13438 13302 13483 13978
refl 13273
law 13980
subst 13973 13272 13302 13979 13981
subst 13972 13330 13295 13366 13982
+ 13273 13030
refl 13984
law 13985
subst 13971 13273 13295 13983 13986
subst 13289 13860 13633 13969 13987
subst 13289 13633 13298 13859 13988
subst 13289 13298 13266 13632 13989
subst 13281 13030 17 13287 13990
subst 13271 13273 567 13277 13991
mp 13267 13268 13992
intro 13993
mp 13264 2137 13994
intro 13995
gen 13996
mp 13259 2137 13997
intro 13998
dne 13999
mp 13256 2137 14000
intro 14001
gen 14002
mp 317 13251 14003
intro 14004
dne 14005
mp 984 13245 14006
intro 14007
intro 14008
intro 14009
gen 14010
gen 14011
gen 14012
gen 14013
gen 14014
mp 994 13238 14015
intro 14016
+ 1637 17
* 1094 14018
+ 112 14019
= 14020 1
* 1 3430
* 17 112
* 1 14023
* 17 1591
* 1 14025
+ 17 14023
+ 5 14027
+ 14026 14028
+ 14024 14029
+ 14022 14030
+ 64 14031
* 5 14018
+ 14033 112
* 14034 223
+ 14035 17
= 1 14036
= 14036 1
+ 14026 14027
+ 14024 14039
+ 14022 14040
+ 64 14041
+ 14042 5
* 5 17
* 5 3691
* 5 3287
* 112 1590
* 5 14047
+ 112 3287
+ 14048 14049
+ 14046 14050
+ 14045 14051
+ 14044 14052
+ 14053 17
= 14054 1
+ 14041 5
+ 64 14056
+ 14052 17
+ 14044 14058
+ 14044 1
= 14059 14060
= 14058 1
+ 14040 5
+ 14022 14063
+ 14051 17
+ 14045 14065
+ 14045 1
= 14066 14067
= 14065 1
+ 14039 5
+ 14024 14070
+ 14050 17
+ 14046 14072
+ 14046 1
= 14073 14074
= 14072 1
+ 14027 5
+ 14026 14077
+ 14049 17
+ 14048 14079
+ 14048 1
= 14080 14081
= 14079 1
+ 5 14023
+ 17 14084
+ 112 25
+ 17 113
= 14086 14087
spec 5646 5 5647
spec 14088 14023 14089
+ 14023 5
+ 17 14091
+ 3287 17
+ 112 14093
= 14094 113
+ 3287 1
+ 1 3287
= 14096 14097
spec 15 14023 2137
spec 14098 5 14099
refl 14092
law 14101
subst 14095 14091 14084 14100 14102
+ 14049 1
+ 112 14096
= 14104 14105
spec 5668 14023 5669
spec 14106 5 14107
subst 14083 14092 14085 14103 14108
subst 14083 14085 14028 14090 14109
refl 14078
law 14111
subst 14082 14077 14028 14110 14112
+ 14050 1
+ 14048 14104
= 14114 14115
* 127 2961
* 17 14117
+ 14118 5
+ 14119 1
+ 14118 8
= 14120 14121
all 14122
spec 23 14026 2137
spec 14123 14027 14124
spec 14116 5 14125
subst 14076 14078 14029 14113 14126
refl 14071
law 14128
subst 14075 14070 14029 14127 14129
+ 14051 1
+ 14046 14114
= 14131 14132
* 17 13290
+ 14134 5
+ 14135 1
+ 14134 8
= 14136 14137
all 14138
spec 23 14024 2137
spec 14139 14039 14140
spec 14133 5 14141
subst 14069 14071 14030 14130 14142
refl 14064
law 14144
subst 14068 14063 14030 14143 14145
+ 14052 1
+ 14045 14131
= 14147 14148
* 17 1845
+ 14150 5
+ 14151 1
+ 14150 8
= 14152 14153
all 14154
spec 23 14022 2137
spec 14155 14040 14156
spec 14149 5 14157
subst 14062 14064 14031 14146 14158
refl 14057
law 14160
subst 14061 14056 14031 14159 14161
+ 14053 1
+ 14044 14147
= 14163 14164
+ 14091 1
+ 14023 8
= 14166 14167
all 14168
spec 23 64 2137
spec 14169 14041 14170
spec 14165 5 14171
subst 14055 14057 14032 14162 14172
= 14036 42
= 14035 1
+ 14024 17
+ 64 14176
* 14177 7792
+ 14046 112
+ 14044 14179
* 14180 6709
= 14181 1
+ 64 14022
+ 14183 14040
+ 14044 14045
+ 14185 1
+ 14044 14067
= 14186 14187
spec 14169 14022 14170
spec 14188 14040 14189
* 64 7792
* 14176 7792
+ 14191 14192
* 14044 6709
* 14179 6709
+ 14194 14195
= 14196 1
+ 14183 14192
+ 14185 14195
= 14199 14186
= 14195 1
+ 14024 14026
+ 14202 14027
+ 14046 14048
+ 14204 1
+ 14046 14081
= 14205 14206
spec 14139 14026 14140
spec 14207 14027 14208
* 14024 7792
* 17 7792
+ 14210 14211
* 14046 6709
* 112 6709
+ 14213 14214
= 14215 1
+ 14202 14211
+ 14204 14214
= 14218 14205
= 14214 1
+ 6655 14023
+ 6650 3287
= 14222 14097
refl 14221
law 14224
subst 14223 6655 17 6659 14225
* 112 341
+ 6650 817
= 14227 14228
* 127 8
+ 6782 6638
= 14230 14231
all 14232
spec 74 17 2137
spec 14233 51 14234
spec 14229 112 14235
subst 14220 14221 14027 14226 14236
refl 14217
law 14238
subst 14219 14211 14027 14237 14239
+ 1 14214
= 14215 14241
= 14213 1
* 14024 51
* 14024 112
+ 14244 14245
* 14046 51
* 14046 127
+ 14247 14248
= 14249 1
+ 14024 14245
+ 14046 14248
= 14252 14074
= 14248 1
* 14023 112
* 1 14255
* 3287 127
* 5 14257
= 14258 59
* 3287 1
* 112 6638
= 14260 14261
* 6782 1
* 127 59
= 14263 14264
all 14265
spec 86 17 2137
spec 14266 112 14267
spec 14262 112 14268
refl 14256
law 14270
subst 14259 14255 14025 14269 14271
* 14046 1
* 5 14260
= 14273 14274
spec 85 14023 13897
spec 14275 112 14276
subst 14254 14256 14026 14272 14277
refl 14251
law 14279
subst 14253 14245 14026 14278 14280
+ 1 14248
= 14249 14282
spec 53 14024 2137
refl 14246
law 14285
subst 14283 14244 14024 14284 14286
subst 14250 14251 14202 14281 14287
* 14046 341
+ 14247 14273
= 14289 14290
* 14134 8
* 14134 5
* 14134 1
+ 14293 14294
= 14292 14295
all 14296
spec 74 14024 2137
spec 14297 51 14298
spec 14291 112 14299
subst 14243 14246 14202 14288 14300
refl 14212
law 14302
subst 14242 14210 14202 14301 14303
subst 14216 14217 14203 14240 14304
* 14179 1
+ 14273 817
= 14306 14307
* 14135 1
+ 14294 59
= 14309 14310
all 14311
spec 80 14024 2137
spec 14312 17 14313
spec 14308 7792 14314
subst 14201 14212 14203 14305 14315
subst 14201 14203 14040 14209 14316
refl 14198
law 14318
subst 14200 14192 14040 14317 14319
+ 1 14195
= 14196 14321
= 14194 1
* 64 51
* 64 112
+ 14324 14325
* 14044 51
* 14044 127
+ 14327 14328
= 14329 1
+ 64 14325
+ 14044 14328
= 14332 14060
* 14044 1
* 5 70
= 14334 14335
spec 85 5 13897
spec 14336 112 14337
refl 14331
law 14339
subst 14333 14325 14022 14338 14340
+ 1 14328
= 14329 14342
spec 53 64 2137
refl 14326
law 14345
subst 14343 14324 64 14344 14346
subst 14330 14331 14183 14341 14347
* 14044 341
+ 14327 14334
= 14349 14350
* 14023 8
* 14023 5
* 14023 1
+ 14353 14354
= 14352 14355
all 14356
spec 74 64 2137
spec 14357 51 14358
spec 14351 112 14359
subst 14323 14326 14183 14348 14360
refl 14193
law 14362
subst 14322 14191 14183 14361 14363
subst 14197 14198 14184 14320 14364
* 14180 1
+ 14334 14306
= 14366 14367
* 14091 1
+ 14354 59
= 14369 14370
all 14371
spec 80 64 2137
spec 14372 14176 14373
spec 14368 7792 14374
subst 14182 14193 14184 14365 14375
subst 14182 14184 14042 14190 14376
* 14177 246
* 14180 223
= 14379 14366
refl 14378
law 14381
subst 14380 246 7792 7833 14382
* 1 223
= 14035 14384
= 14034 1
+ 64 14024
+ 14387 17
+ 14044 14046
+ 14389 1
+ 14044 14074
= 14390 14391
spec 14169 14024 14170
spec 14392 17 14393
= 14034 5655
= 14033 1
* 1 14084
* 5 25
+ 14044 59
= 14398 14399
spec 73 5 13501
spec 14400 14023 14401
= 14033 59
= 14018 1
= 14018 42
= 6638 4650
spec 66 112 2137
spec 14406 17 14407
refl 963
law 14409
subst 14405 873 14023 14408 14410
subst 14404 14091 14084 14100 14411
refl 966
law 14413
subst 14403 963 14084 14412 14414
subst 14396 14397 14387 14402 14415
refl 967
law 14417
subst 14395 966 14387 14416 14418
subst 14386 14388 14177 14394 14419
refl 968
law 14421
subst 14385 967 14177 14420 14422
subst 14175 14378 14178 14383 14423
subst 14175 14178 14042 14377 14424
refl 969
law 14426
subst 14174 968 14042 14425 14427
subst 14038 14043 14032 14173 14428
subst 14037 969 14032 14429 14427
+ 14026 14084
+ 14024 14431
+ 14022 14432
+ 64 14433
+ 17 14434
+ 17 3287
+ 14048 14436
+ 14046 14437
+ 14045 14438
+ 14044 14439
+ 112 14440
= 14441 1
+ 17 14433
+ 64 14443
+ 112 14439
+ 14044 14445
= 14446 14060
= 14445 1
+ 17 14432
+ 14022 14449
+ 112 14438
+ 14045 14451
= 14452 14067
= 14451 1
+ 17 14431
+ 14024 14455
+ 112 14437
+ 14046 14457
= 14458 14074
= 14457 1
+ 14026 14085
+ 112 14436
+ 14048 14462
= 14463 14081
refl 14461
law 14465
subst 14464 14085 14028 14090 14466
+ 112 14081
+ 14048 113
= 14468 14469
spec 5646 14026 5647
spec 14470 14084 14471
subst 14460 14461 14029 14467 14472
refl 14456
law 14474
subst 14459 14455 14029 14473 14475
+ 112 14074
+ 14046 113
= 14477 14478
spec 5646 14024 5647
spec 14479 14431 14480
subst 14454 14456 14030 14476 14481
refl 14450
law 14483
subst 14453 14449 14030 14482 14484
+ 112 14067
+ 14045 113
= 14486 14487
spec 5646 14022 5647
spec 14488 14432 14489
subst 14448 14450 14031 14485 14490
refl 14444
law 14492
subst 14447 14443 14031 14491 14493
+ 112 14060
+ 14044 113
= 14495 14496
spec 5646 64 5647
spec 14497 14433 14498
subst 14442 14444 14032 14494 14499
= 14020 113
= 14019 1
+ 1 1802
+ 51 14503
* 14504 14084
+ 5 3371
+ 51 14506
* 14507 14436
= 14508 1
+ 14022 14202
+ 64 14510
+ 14084 14511
+ 14045 14204
+ 14044 14513
+ 14436 14514
= 14515 1
+ 14026 14023
+ 14024 14517
+ 14022 14518
+ 64 14519
+ 5 14520
+ 14048 3287
+ 14046 14522
+ 14045 14523
+ 14044 14524
+ 17 14525
= 14526 1
+ 5 14519
+ 64 14528
+ 17 14524
+ 14044 14530
= 14531 14060
= 14530 1
+ 5 14518
+ 14022 14534
+ 17 14523
+ 14045 14536
= 14537 14067
= 14536 1
+ 5 14517
+ 14024 14540
+ 17 14522
+ 14046 14542
= 14543 14074
+ 17 14081
+ 14048 25
= 14545 14546
spec 13662 14026 13663
spec 14547 14023 14548
refl 14541
law 14550
subst 14544 14540 14431 14549 14551
+ 17 14074
+ 14046 25
= 14553 14554
spec 13662 14024 13663
spec 14555 14517 14556
subst 14539 14541 14432 14552 14557
refl 14535
law 14559
subst 14538 14534 14432 14558 14560
+ 17 14067
+ 14045 25
= 14562 14563
spec 13662 14022 13663
spec 14564 14518 14565
subst 14533 14535 14433 14561 14566
refl 14529
law 14568
subst 14532 14528 14433 14567 14569
+ 17 14060
+ 14044 25
= 14571 14572
spec 13662 64 13663
spec 14573 14519 14574
subst 14527 14529 14434 14570 14575
+ 14023 14511
+ 5 14577
+ 3287 14514
+ 17 14579
= 14580 25
= 14579 1
+ 14023 14510
+ 64 14583
+ 3287 14513
+ 14044 14585
= 14586 14060
= 14585 1
+ 14023 14202
+ 14022 14589
+ 3287 14204
+ 14045 14591
= 14592 14067
= 14591 1
+ 14023 14026
+ 14024 14595
+ 3287 14048
+ 14046 14597
= 14598 14074
spec 14098 14026 14099
refl 14596
law 14601
subst 14599 14595 14517 14600 14602
+ 3287 14074
+ 14046 14096
= 14604 14605
+ 13290 8
+ 13290 1
+ 5 14608
= 14607 14609
all 14610
spec 34 14023 2137
spec 14611 14024 14612
spec 14606 14026 14613
subst 14594 14596 14518 14603 14614
refl 14590
law 14616
subst 14593 14589 14518 14615 14617
+ 3287 14067
+ 14045 14096
= 14619 14620
spec 14611 14022 14612
spec 14621 14202 14622
subst 14588 14590 14519 14618 14623
refl 14584
law 14625
subst 14587 14583 14519 14624 14626
+ 3287 14060
+ 14044 14096
= 14628 14629
spec 14611 64 14612
spec 14630 14510 14631
subst 14582 14584 14520 14627 14632
refl 14578
law 14634
subst 14581 14577 14520 14633 14635
+ 14436 1
+ 17 14096
= 14637 14638
spec 13362 14023 13363
spec 14639 14511 14640
subst 14516 14578 14521 14636 14641
subst 14516 14521 14434 14576 14642
* 51 14084
* 14503 14084
+ 14644 14645
* 51 14436
* 14506 14436
+ 14647 14648
= 14649 1
+ 14084 14645
+ 14436 14648
= 14652 14637
= 14648 1
+ 14022 14026
+ 14387 14655
+ 14045 14048
+ 14389 14657
= 14658 1
+ 14024 14655
+ 64 14660
+ 14046 14657
+ 14044 14662
= 14663 14060
+ 14046 14067
+ 14045 14074
= 14665 14666
+ 14134 1
+ 5 14668
= 14137 14669
all 14670
spec 34 14024 2137
spec 14671 14022 14672
spec 14667 14026 14673
refl 14661
law 14675
subst 14664 14660 14510 14674 14676
spec 14392 14655 14393
subst 14659 14661 14511 14677 14678
* 1802 14084
+ 14397 14680
* 5 14436
* 3371 14436
+ 14682 14683
= 14684 1
+ 14387 14680
+ 14389 14683
= 14687 14390
= 14683 1
* 1802 5
* 1802 14023
+ 14690 14691
* 3371 17
* 3371 3287
+ 14693 14694
= 14695 1
+ 14022 14691
+ 14045 14694
= 14698 14067
= 14694 1
* 112 14023
* 1 14701
* 127 3287
* 5 14703
= 14704 59
= 14703 1
* 873 112
* 1637 127
= 14708 4650
refl 14707
law 14710
subst 14709 873 14023 14408 14711
= 1 14708
* 1637 1
* 127 817
= 14714 14715
all 13909
spec 86 112 2137
spec 14717 17 14718
spec 14716 112 14719
subst 14713 14707 14701 14720 14711
subst 14706 14707 14255 14712 14721
subst 14706 14255 14025 14269 14722
refl 14702
law 14724
subst 14705 14701 14025 14723 14725
* 3371 1
* 5 6638
= 14727 14728
spec 85 112 13897
spec 14729 14023 14730
subst 14700 14702 14026 14726 14731
refl 14697
law 14733
subst 14699 14691 14026 14732 14734
+ 1 14694
= 14695 14736
= 14693 1
* 1 148
* 5 146
= 14740 59
spec 14406 5 14407
refl 14739
law 14743
subst 14741 148 3430 14742 14744
spec 14729 5 14730
subst 14738 14739 14022 14745 14746
refl 14692
law 14748
subst 14737 14690 14022 14747 14749
subst 14696 14697 14655 14735 14750
* 3371 25
+ 14693 14727
= 14752 14753
* 7946 8
* 7946 5
* 7946 1
+ 14756 14757
= 14755 14758
all 14759
spec 74 1802 2137
spec 14760 5 14761
spec 14754 14023 14762
subst 14689 14692 14655 14751 14763
refl 14686
law 14765
subst 14688 14680 14655 14764 14766
+ 1 14683
= 14684 14768
refl 14681
law 14770
subst 14769 14397 14387 14402 14771
subst 14685 14686 14656 14767 14772
* 14506 1
+ 59 14727
= 14774 14775
spec 79 1802 13527
spec 14776 14084 14777
subst 14654 14681 14656 14773 14778
subst 14654 14656 14511 14679 14779
refl 14651
law 14781
subst 14653 14645 14511 14780 14782
+ 1 14648
= 14649 14784
= 14647 1
* 51 14023
+ 342 14787
* 51 3287
+ 3863 14789
= 14790 1
+ 5 14787
+ 17 14789
= 14793 25
spec 56 14023 2137
refl 14792
law 14796
subst 14794 14787 14023 14795 14797
+ 1 14789
= 14790 14799
spec 56 5 2137
refl 14788
law 14802
subst 14800 342 5 14801 14803
subst 14791 14792 14084 14798 14804
* 51 25
+ 3863 55
= 14806 14807
spec 9244 5 9245
spec 14808 14023 14809
subst 14786 14788 14084 14805 14810
refl 14646
law 14812
subst 14785 14644 14084 14811 14813
subst 14650 14651 14512 14783 14814
* 14507 1
+ 55 14774
= 14816 14817
spec 2717 14503 2718
spec 14818 14084 14819
subst 14509 14646 14512 14815 14820
subst 14509 14512 14434 14643 14821
* 14504 963
* 14507 14018
= 14824 14816
refl 14823
law 14826
subst 14825 963 14084 14412 14827
* 1 14018
= 14019 14829
= 1094 1
+ 14503 51
+ 14506 51
= 14833 1
+ 51 1802
+ 1 14835
+ 5 341
= 14837 6313
spec 34 1 2137
spec 33 51 14839
spec 14838 1802 14840
+ 1802 51
+ 1 14842
+ 3371 51
+ 5 14844
= 14845 8
+ 3371 1
+ 1 3371
= 14847 14848
spec 15 1802 2137
spec 14849 51 14850
refl 14843
law 14852
subst 14846 14842 14835 14851 14853
+ 14506 1
+ 5 14847
= 14855 14856
spec 22 1802 13398
spec 14857 51 14858
subst 14834 14843 14836 14854 14859
subst 14834 14836 14504 14841 14860
s 14503
= 1 14833
+ 14503 0
s 14864
+ 14506 0
s 14866
= 14867 193
add0 14503
law 14869
refl 14865
law 14871
subst 14868 14864 14503 14870 14872
addS 14503 0
law 14874
subst 14834 14865 14862 14873 14875
refl 14832
law 14877
subst 14863 14832 14862 14876 14878
= 1094 193
= 231 1
* 7792 1
* 6709 5
= 14883 1
+ 55 817
+ 342 6782
= 14886 1
+ 1 817
+ 5 6782
= 14889 8
spec 14406 1 14407
refl 14888
law 14892
subst 14890 817 1802 14891 14893
+ 1 6782
= 14886 14895
refl 14885
law 14897
subst 14896 55 1 3323 14898
subst 14887 14888 14503 14894 14899
* 6709 1
+ 55 6638
= 14901 14902
spec 2717 112 2718
spec 14903 1 14904
subst 14884 14885 14503 14900 14905
= 231 64
refl 251
law 14908
subst 14907 246 7792 7833 14909
subst 14881 14882 14503 14906 14910
refl 962
law 14912
subst 14880 251 14503 14911 14913
subst 14831 14862 14832 14879 14914
subst 14831 14832 14504 14861 14915
refl 964
law 14917
subst 14830 962 14504 14916 14918
subst 14502 14823 14505 14828 14919
subst 14502 14505 14434 14822 14920
refl 965
law 14922
subst 14501 964 14434 14921 14923
subst 14021 14435 14032 14500 14924
subst 14021 14032 969 14430 14925
gen 14926
gen 14927
gen 14928
gen 14929
mp 974 14017 14930
intro 14931
imp 943 12809
all 14933
imp 14934 89
all 14935
imp 14936 89
imp 204 14937
all 14938
spec 14938 1 2137
spec 92 1 2137
mp 92 14940 14941
intro 14942
imp 263 12809
all 14944
imp 14945 89
all 14946
imp 14947 89
imp 219 14948
imp 14938 14949
all 14950
= 7 0
imp 14952 89
all 14953
imp 14954 89
imp 14955 952
all 14956
imp 14957 89
all 14958
imp 14959 89
imp 97 14960
ind 14938
* 6 112
s 14963
* 14964 1
* 279 0
s 14966
= 14965 14967
imp 14968 89
all 14969
imp 14970 89
imp 14955 14971
all 14972
spec 14958 0 2137
spec 181 1 2137
imp 97 186
imp 1696 14976
= 419 17
imp 14978 89
all 14979
imp 14980 89
imp 108 3528
imp 14981 14982
all 14983
spec 125 193 2137
spec 14984 0 14985
spec 14977 1 14986
mp 14955 14987 2137
spec 97 1 2137
mp 97 14988 14989
mp 180 14975 14990
intro 14991
dne 14992
intro 14993
gen 14994
mp 14973 14974 14995
intro 14996
intro 14997
mp 14961 14962 14998
spec 12743 5 12744
mp 102 15000 12746
mp 219 15001 2137
mp 204 2137 15002
= 7 223
imp 15004 89
all 15005
imp 15006 89
* 12223 17
s 15008
= 12819 15009
imp 15010 89
all 15011
imp 15012 89
imp 15007 15013
all 15014
imp 15015 89
all 15016
imp 15017 89
* 904 5
= 15019 13031
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
= 113 112
imp 15026 89
all 15027
imp 15028 89
* 1018 5
= 15030 13043
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 12802 15037
imp 12974 15038
imp 12221 15039
imp 12214 15040
imp 11811 12271
imp 808 15042
all 15043
* 1113 5
s 13069
= 15045 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 219 15053
imp 12352 15054
imp 15044 15055
imp 12267 15056
all 15057
= 341 515
imp 15059 89
all 15060
imp 15061 89
= 59 655
imp 15063 89
all 15064
imp 15065 89
imp 888 15066
imp 808 15067
all 15068
* 1145 5
* 9998 1
s 15071
= 15070 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 219 15079
imp 899 15080
imp 15069 15081
imp 15062 15082
all 15083
all 15084
spec 920 112 2137
spec 15085 17 15086
spec 15058 17 15087
spec 15041 5 15088
mp 884 15089 2137
mp 895 15090 2137
spec 92 17 2137
mp 15029 15091 15092
mp 1166 15093 2137
= 7 226
imp 15095 89
all 15096
imp 15097 89
* 13174 17
s 15099
= 13206 15100
imp 15101 89
all 15102
imp 15103 89
imp 15098 15104
all 15105
imp 15106 89
all 15107
imp 15108 89
= 7 568
imp 15110 89
all 15111
imp 15112 89
* 12493 1
* 12524 17
s 15115
= 15114 15116
imp 15117 89
all 15118
imp 15119 89
imp 15113 15120
all 15121
imp 15122 89
all 15123
imp 15124 89
* 127 15100
+ 15126 17
* 13174 15127
s 15128
= 13206 15129
imp 15130 89
all 15131
imp 15132 89
imp 15098 15133
all 15134
* 17 13031
+ 15136 1
spec 15123 15137 2137
* 1145 1
= 15139 5
imp 15140 89
all 15141
imp 15142 89
s 13282
* 12873 15144
* 112 15144
+ 15146 5
* 12223 15147
s 15148
= 1 15129
* 13174 1
s 15151
* 127 15152
+ 15153 1
* 13174 15154
s 15155
* 13176 15152
= 15156 15157
* 12524 1
s 15159
* 5 15160
+ 15161 1
* 12524 15162
s 15163
* 12524 5
s 15165
* 15166 15160
= 15164 15167
all 15168
spec 931 12223 2137
spec 15169 112 15170
spec 15158 5 15171
refl 15149
law 15173
subst 15150 15149 15145 15172 15174
= 1 127
imp 15176 89
* 13176 15100
= 13206 15178
imp 15179 89
all 15180
imp 15181 89
* 12524 225
s 15183
= 15139 15184
imp 15185 89
all 15186
imp 15187 89
* 15184 5
= 15139 15189
imp 15190 89
all 15191
imp 15192 89
imp 15188 15193
= 13126 17
imp 15195 89
all 15196
imp 15197 89
= 13126 69
imp 15199 89
all 15200
imp 15201 89
imp 15198 15202
all 15203
* 193 567
s 15205
spec 828 15206 2137
spec 15204 12873 15207
spec 15194 15144 15208
= 7 225
imp 15210 89
all 15211
imp 15212 89
= 15114 15184
imp 15214 89
all 15215
imp 15216 89
imp 13203 15217
spec 15218 1 2137
spec 210 1 2137
spec 209 127 15220
spec 831 1 2137
spec 830 127 15222
mp 15098 15223 2137
mp 11674 15221 15224
mp 15177 15225 2137
mp 15213 15219 15226
mp 13210 15209 15227
mp 15182 2137 15228
intro 15229
* 12524 112
s 15231
* 15184 15232
= 15114 15233
imp 15234 89
all 15235
imp 15236 89
subst 1970 1 127 2137 2146
* 568 655
s 15239
* 15240 1
= 15241 5
imp 15242 89
all 15243
imp 15244 89
* 15144 12873
= 1 15178
* 13176 1
* 1 13176
= 15248 15249
spec 66 12873 2137
spec 15250 15144 15251
refl 15145
law 15253
subst 15247 15145 15246 15252 15254
* 9949 1
= 15256 15100
imp 15257 89
all 15258
imp 15259 89
= 15241 15232
imp 15261 89
all 15262
imp 15263 89
* 15232 5
= 15241 15265
imp 15266 89
all 15267
imp 15268 89
imp 15264 15269
* 516 558
s 15271
* 15272 1
= 15273 17
imp 15274 89
all 15275
imp 15276 89
= 15273 69
imp 15278 89
all 15279
imp 15280 89
imp 15277 15281
all 15282
spec 828 9895 2137
spec 15283 15144 15284
spec 15270 12873 15285
* 9895 17
= 15287 15144
spec 15258 17 2137
mp 15288 15289 2137
intro 15290
mp 15260 15286 15291
subst 15245 15246 15145 15255 15292
subst 15237 127 1 15238 15293
mp 15182 2137 15294
intro 15295
mp 15177 15230 15296
intro 15297
dne 15298
subst 15143 15145 15149 15175 15299
intro 15300
gen 15301
mp 15135 15138 15302
intro 15303
mp 15125 2137 15304
intro 15305
gen 15306
mp 15022 2137 15307
intro 15308
dne 15309
mp 15109 2137 15310
intro 15311
gen 15312
mp 15025 15094 15313
intro 15314
dne 15315
mp 15018 2137 15316
intro 15317
gen 15318
mp 14936 15003 15319
intro 15320
dne 15321
intro 15322
intro 15323
gen 15324
mp 14951 14999 15325
mp 14939 14943 15326
intro 15327
intro 15328
gen 15329
gen 15330
mp 961 14932 15331
intro 15332
s 148
* 17 15334
+ 15335 5
* 112 15336
s 15337
= 15338 1
* 5 1967
* 1 15340
* 1 17
+ 15342 14044
+ 15341 15343
+ 51 15344
s 873
* 15346 15334
= 1 15347
= 15347 1
+ 51 14044
+ 51 15342
* 15350 15351
+ 51 14023
+ 51 3430
* 15353 15354
= 15355 1
+ 15341 14044
+ 15351 15357
* 5 14025
+ 15359 14023
+ 15354 15360
= 15361 1
+ 15342 15357
+ 51 15363
+ 3430 15360
+ 51 15365
= 15366 341
+ 15359 1
+ 3430 15368
+ 3430 1
+ 15359 15370
= 15369 15371
+ 3691 8
+ 3691 1
+ 5 15374
= 15373 15375
all 15376
spec 34 15342 2137
spec 15377 15341 15378
spec 15372 14044 15379
refl 15364
law 15381
subst 15367 15363 15344 15380 15382
+ 15354 1
+ 51 15370
= 15384 15385
spec 6315 15342 6316
spec 15386 15357 15387
subst 15362 15364 15345 15383 15388
* 51 15351
* 14044 15351
+ 15390 15391
* 51 15354
* 14023 15354
+ 15393 15394
= 15395 1
+ 15351 15391
+ 15354 15394
= 15398 15384
= 15394 1
+ 14044 15341
+ 14023 1
+ 1 14023
= 15402 15403
spec 15 14044 2137
spec 15404 15341 15405
* 14044 15342
+ 14327 15407
* 14023 51
* 14023 3430
+ 15409 15410
= 15411 1
+ 14044 15407
+ 14023 15410
= 15414 15402
= 15410 1
* 1 1967
* 5 15417
* 5 1591
* 17 15419
= 15420 1
* 64 1967
spec 14336 1967 14337
* 59 1967
* 69 1591
* 1 1591
= 15425 15426
= 70 15342
spec 66 5 2137
spec 15428 1 15429
refl 15424
law 15431
subst 15427 59 64 15430 15432
= 1 15425
* 148 1
* 112 59
= 15435 15436
all 15437
spec 86 5 2137
spec 15438 1 15439
spec 84 1967 15440
subst 15434 15424 15418 15441 15432
subst 15421 15424 15422 15433 15442
subst 15421 15422 15341 15423 15443
* 17 15342
* 5 15445
* 112 3430
* 17 15447
= 15448 70
= 15447 1
* 15342 17
* 3430 1
* 5 817
= 15452 15453
spec 85 17 13897
spec 15454 17 15455
* 70 17
* 148 112
= 15458 1802
= 817 1802
spec 66 17 2137
spec 15460 1 15461
refl 15457
law 15463
subst 15459 70 15342 15462 15464
= 1 15458
spec 14266 1 14267
spec 15437 17 15467
subst 15466 15457 15445 15468 15464
subst 15450 15457 15451 15465 15469
subst 15450 15451 15417 15456 15470
refl 15446
law 15472
subst 15449 15445 15417 15471 15473
* 17 817
= 14354 15475
spec 15438 17 15439
spec 15476 15342 15477
subst 15416 15446 15418 15474 15478
subst 15416 15418 15341 15444 15479
refl 15413
law 15481
subst 15415 15407 15341 15480 15482
+ 1 15410
= 15411 15484
spec 53 14044 2137
refl 15408
law 15487
subst 15485 14327 14044 15486 15488
subst 15412 15413 15401 15483 15489
* 14023 341
+ 15409 14354
= 15491 15492
* 3287 8
* 3287 5
+ 15495 14260
= 15494 15496
all 15497
spec 74 14044 2137
spec 15498 51 15499
spec 15493 15342 15500
subst 15400 15408 15401 15490 15501
subst 15400 15401 15357 15406 15502
refl 15397
law 15504
subst 15399 15391 15357 15503 15505
+ 1 15394
= 15395 15507
= 15393 1
* 51 15342
+ 3400 15510
* 51 3430
+ 3400 15512
= 15513 1
+ 51 15510
+ 51 15512
= 15516 341
spec 56 15342 2137
refl 15515
law 15519
subst 15517 15510 15342 15518 15520
+ 1 15512
= 15513 15522
refl 15511
law 15524
subst 15523 3400 51 3466 15525
subst 15514 15515 15351 15521 15526
spec 9240 15342 9246
subst 15509 15511 15351 15527 15528
refl 15392
law 15530
subst 15508 15390 15351 15529 15531
subst 15396 15397 15358 15506 15532
* 15353 1
+ 55 14354
= 15534 15535
spec 2717 14044 2718
spec 15536 15351 15537
subst 15356 15392 15358 15533 15538
subst 15356 15358 15345 15389 15539
* 15350 922
* 15353 15334
= 15542 15534
= 15334 1
+ 15342 51
+ 1 3430
= 15370 15546
spec 15 15342 2137
spec 15547 51 15548
s 15342
+ 3430 51
= 1 15551
= 15551 1
+ 15342 0
s 15554
+ 3430 0
s 15556
= 15557 193
add0 15342
law 15559
refl 15555
law 15561
subst 15558 15554 15342 15560 15562
addS 15342 0
law 15564
subst 15553 15555 15550 15563 15565
refl 15545
law 15567
subst 15552 15545 15550 15566 15568
= 15334 193
refl 922
law 15571
subst 15570 70 15342 15462 15572
subst 15544 15550 15545 15569 15573
subst 15544 15545 15351 15549 15574
refl 15541
law 15576
subst 15543 922 15351 15575 15577
* 1 15334
= 15347 15579
= 15346 1
+ 14044 51
spec 15404 51 15405
s 14044
+ 14023 51
= 1 15585
= 15585 1
+ 14044 0
s 15588
+ 14023 0
s 15590
= 15591 193
add0 14044
law 15593
refl 15589
law 15595
subst 15592 15588 14044 15594 15596
addS 14044 0
law 15598
subst 15587 15589 15584 15597 15599
refl 15582
law 15601
subst 15586 15582 15584 15600 15602
= 15346 193
spec 15460 5 15461
refl 927
law 15606
subst 15604 69 14044 15605 15607
subst 15581 15584 15582 15603 15608
subst 15581 15582 15350 15583 15609
refl 928
law 15611
subst 15580 927 15350 15610 15612
subst 15349 15541 15352 15578 15613
subst 15349 15352 15345 15540 15614
subst 15348 928 15345 15615 15612
+ 15344 51
+ 3430 14023
+ 15359 15618
+ 15619 51
= 15620 1
+ 51 15343
+ 15341 15622
+ 15359 341
+ 51 15368
= 15624 15625
* 17 14047
+ 15627 8
+ 15627 1
+ 5 15629
= 15628 15630
all 15631
spec 34 15341 2137
spec 15632 51 15633
spec 15626 15343 15634
+ 15343 51
+ 15341 15636
+ 15618 51
+ 15359 15638
= 15639 15368
= 15638 1
+ 15342 15350
+ 3430 341
= 15643 15385
spec 15377 51 15378
spec 15644 14044 15645
+ 15342 15582
+ 3430 15585
= 15648 15370
refl 15647
law 15650
subst 15649 15582 15350 15583 15651
+ 15618 1
+ 3430 15402
= 15653 15654
+ 3691 5
+ 15656 1
= 15657 15373
all 15658
spec 23 15342 2137
spec 15659 14044 15660
spec 15655 51 15661
subst 15641 15647 15642 15652 15662
subst 15641 15642 15622 15646 15663
refl 15637
law 15665
subst 15640 15636 15622 15664 15666
+ 15619 1
+ 15359 15653
= 15668 15669
+ 15627 5
+ 15671 1
= 15672 15628
all 15673
spec 23 15341 2137
spec 15674 15343 15675
spec 15670 51 15676
subst 15621 15637 15623 15667 15677
subst 15621 15623 15345 15635 15678
s 15344
= 1 15620
+ 15344 0
s 15682
+ 15619 0
s 15684
= 15685 193
add0 15344
law 15687
refl 15683
law 15689
subst 15686 15682 15344 15688 15690
addS 15344 0
law 15692
subst 15621 15683 15680 15691 15693
refl 15617
law 15695
subst 15681 15617 15680 15694 15696
= 15338 193
= 15337 1
* 1 14044
+ 15700 5
+ 1 15701
* 17 15702
* 5 14023
+ 15704 17
+ 5 15705
* 112 15706
= 15707 1
* 17 15701
+ 70 15709
* 112 15705
+ 148 15711
= 15712 1
+ 15342 15709
+ 3430 15711
= 15715 15370
= 15711 1
* 17 15700
+ 15718 69
* 112 15704
+ 15720 873
= 15721 1
+ 15341 69
+ 15359 873
= 15724 15368
refl 15723
law 15726
subst 15725 69 14044 15605 15727
+ 1 873
= 15721 15729
= 15720 1
* 17 14044
* 1 15732
* 5 14701
= 15734 59
= 14701 1
* 14044 17
spec 15476 17 15477
* 69 17
= 14707 1802
refl 15739
law 15741
subst 15740 69 14044 15605 15742
= 1 14707
* 873 1
* 112 70
= 15745 15746
spec 14266 5 14267
spec 15747 17 15748
subst 15744 15739 15732 15749 15742
subst 15736 15739 15737 15743 15750
subst 15736 15737 15340 15738 15751
refl 15733
law 15753
subst 15735 15732 15340 15752 15754
* 15342 14044
spec 15454 14044 15455
* 70 14044
* 148 14023
= 15759 14024
refl 15758
law 15761
subst 15760 70 15342 15462 15762
= 1 15759
spec 15437 14044 15467
subst 15764 15758 15718 15765 15762
subst 15731 15758 15756 15763 15766
subst 15731 15756 15733 15757 15767
subst 15731 15733 15341 15755 15768
refl 15719
law 15770
subst 15730 15718 15341 15769 15771
subst 15722 15723 15357 15728 15772
+ 15704 1
* 112 15774
+ 15720 817
= 15775 15776
spec 14233 15700 14234
spec 15777 5 15778
subst 15717 15719 15357 15773 15779
refl 15714
law 15781
subst 15716 15709 15357 15780 15782
+ 1 15711
= 15712 15784
refl 15710
law 15786
subst 15785 70 15342 15462 15787
subst 15713 15714 15363 15783 15788
spec 14233 1 14234
spec 13463 15701 15790
subst 15708 15710 15363 15789 15791
subst 15708 15363 15344 15380 15792
= 15337 817
= 15336 1
+ 15701 1
+ 15705 5
= 15797 1
+ 15700 13
+ 15704 8
+ 5 15774
= 15800 15801
* 17 3287
+ 15803 8
+ 15803 1
+ 5 15805
= 15804 15806
all 15807
spec 34 15700 2137
spec 15808 1 15809
spec 15802 5 15810
+ 15700 8
+ 15704 18
= 15813 15774
refl 15812
law 15815
subst 15814 8 13 13622 15816
+ 15705 1
+ 15704 25
= 15818 15819
+ 15803 5
+ 15821 1
= 15822 15804
all 15823
spec 23 15700 2137
spec 15824 5 15825
spec 15820 1 15826
subst 15798 15812 15799 15817 15827
subst 15798 15799 15702 15811 15828
= 15336 13
= 15335 1
* 5 15351
* 17 15354
= 15833 1
+ 5 15700
spec 12780 15700 12781
* 5 15342
+ 13448 15837
* 17 3430
+ 6655 15839
= 15840 1
+ 5 15837
+ 17 15839
= 15843 25
= 15839 1
* 64 17
spec 14336 17 14337
* 59 17
* 69 112
= 15849 1802
refl 15848
law 15851
subst 15850 59 64 15430 15852
= 1 15849
spec 84 17 15440
subst 15854 15848 15837 15855 15852
subst 15845 15848 15846 15853 15856
subst 15845 15846 15700 15847 15857
refl 15842
law 15859
subst 15844 15837 15700 15858 15860
+ 1 15839
= 15840 15862
refl 15838
law 15864
subst 15863 13448 5 13473 15865
subst 15841 15842 15835 15861 15866
spec 13480 15342 13481
subst 15834 15838 15835 15867 15868
subst 15834 15835 15701 15836 15869
= 15335 70
refl 923
law 15872
subst 15871 922 15351 15575 15873
subst 15831 15832 15701 15870 15874
refl 924
law 15876
subst 15830 923 15701 15875 15877
subst 15795 15796 15702 15829 15878
refl 925
law 15880
subst 15794 924 15702 15879 15881
subst 15699 15703 15344 15793 15882
refl 926
law 15884
subst 15698 925 15344 15883 15885
subst 15339 15680 15617 15697 15886
subst 15339 15617 15345 15679 15887
subst 15339 15345 928 15616 15888
gen 15889
gen 15890
gen 15891
mp 932 15333 15892
intro 15893
* 3949 5
* 9895 1
s 15896
= 15895 15897
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
= 58 225
imp 15905 89
all 15906
spec 12220 193 2137
spec 490 1 2137
mp 490 15908 15909
= 113 127
imp 15911 89
all 15912
imp 15913 89
imp 1064 186
imp 12097 15915
spec 14984 17 14985
spec 15916 112 15917
+ 193 5
= 15919 17
spec 941 5 2137
+ 6 17
= 15922 1
+ 51 13
+ 168 5
= 1 15925
= 15925 1
+ 5638 5
= 15928 1
+ 51 18
= 15930 341
refl 6313
law 15932
subst 15931 8 13 13622 15933
+ 5638 1
+ 51 25
= 15935 15936
spec 6315 5 6316
spec 15937 1 15938
subst 15929 6313 15924 15934 15939
= 15925 13
= 168 1
+ 5 51
spec 12780 51 12781
= 1 5650
= 5650 1
+ 5 0
s 15947
+ 17 0
s 15949
= 15950 193
add0 5
law 15952
refl 15948
law 15954
subst 15951 15947 5 15953 15955
addS 5 0
law 15957
subst 15946 15948 6 15956 15958
refl 15943
law 15960
subst 15945 15943 6 15959 15961
subst 15942 15943 2713 15944 15962
refl 7
law 15964
subst 15941 6 2713 15963 15965
subst 15927 6312 15924 15940 15966
subst 15926 7 15924 15967 15965
+ 341 5
spec 6315 1 6316
spec 6314 5 15970
= 15922 42
= 6 1
spec 15 1 2137
spec 14 51 15974
= 1 15943
= 15943 1
s 3475
= 15948 193
add0 1
law 15980
refl 15978
law 15982
subst 15979 3475 1 15981 15983
addS 1 0
law 15985
subst 15977 15978 193 15984 15986
refl 2750
law 15988
subst 15976 2750 193 15987 15989
subst 15973 2750 341 15975 15990
refl 15919
law 15992
subst 15972 193 341 15991 15993
subst 15923 15969 15924 15971 15994
subst 15923 15924 7 15968 15995
subst 15923 7 17 2137 15996
mp 15920 15921 15997
intro 15998
mp 943 15918 15999
mp 15914 16000 2137
mp 12802 15910 16001
* 12374 5
s 15256
= 16003 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
* 3949 1
* 3948 3948
* 3948 16013
s 16014
= 16012 16015
imp 16016 89
all 16017
= 341 3948
imp 16019 89
all 16020
imp 16021 89
spec 871 900 2137
= 341 231
imp 16024 89
all 16025
imp 16026 89
imp 808 16027
imp 12978 16028
spec 815 168 2137
spec 16029 225 16030
mp 9421 16031 9449
mp 12267 16032 2137
mp 16022 16023 16033
* 226 655
s 16035
* 16036 5
s 15241
= 16037 16038
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
* 223 17
* 223 12373
* 16046 16047
+ 16048 5
* 12374 16049
= 16050 16004
imp 16051 89
all 16052
imp 16053 89
* 246 3948
* 2587 16055
+ 16056 1
spec 16043 16057 2137
* 3949 16057
* 9895 16056
s 16060
= 16059 16061
spec 16052 16056 2137
= 16050 1
* 3949 16056
+ 16065 16012
* 12374 16048
+ 16067 16003
= 16068 1
+ 16065 16015
* 12373 12373
* 12373 16071
s 16072
+ 16067 16073
= 16074 1
* 1017 16056
s 16076
+ 16065 16077
* 10474 16048
s 16079
+ 16067 16080
= 16081 1
+ 3949 1017
* 16083 16056
s 16084
+ 12374 10474
* 16086 16048
s 16087
* 1 16048
s 16089
= 16088 16090
= 1 9949
= 9949 1
+ 246 168
* 16094 567
s 16095
+ 223 246
* 16097 515
s 16098
= 16099 1
+ 3948 1017
s 16101
= 1 16086
+ 12374 1
+ 12373 1
s 16105
= 16104 16106
spec 11 3948 2137
spec 16107 1017 16108
refl 16083
law 16110
subst 16103 16083 16102 16109 16111
= 16099 193
* 16097 1
+ 234 251
= 16114 16115
+ 226 5
* 16117 1
* 226 1
+ 16119 59
= 16118 16120
all 16121
spec 80 246 2137
spec 16122 168 16123
spec 16116 567 16124
refl 16096
law 16126
subst 16113 16095 16101 16125 16127
subst 16100 16102 16083 16112 16128
s 4844
= 9949 16130
+ 246 17
s 16132
= 1 16097
addS 246 17
law 16135
refl 16094
law 16137
subst 16134 16094 16133 16136 16138
= 226 193
+ 223 112
= 1 16141
refl 16132
law 16143
subst 16142 16132 127 2137 16144
refl 223
law 16146
subst 16140 127 16132 16145 16147
subst 6708 16133 16094 16139 16148
refl 9895
law 16150
subst 16131 223 16094 16149 16151
subst 16093 16096 16083 16129 16152
subst 16092 9895 16083 16153 16151
refl 16085
law 16155
subst 16091 16083 9895 16154 16156
+ 16065 16076
s 16158
+ 16067 16079
s 16160
= 16161 193
= 1 16087
* 16086 1
* 12374 1
* 10474 1
+ 16165 16166
= 16164 16167
+ 16036 5
* 16169 1
* 16036 1
+ 16171 59
= 16170 16172
all 16173
spec 80 3949 2137
spec 16174 1017 16175
spec 16168 16056 16176
refl 16084
law 16178
subst 16163 16084 16158 16177 16179
refl 16159
law 16181
subst 16162 16158 16084 16180 16182
addS 16065 16076
law 16184
subst 16082 16159 16085 16183 16185
subst 16082 16085 16061 16157 16186
+ 16067 193
= 16074 16188
= 1 16079
= 16079 1
* 168 2587
* 567 16055
* 16192 16193
* 515 16047
* 1 16195
= 16196 16072
* 246 16046
= 1 16198
= 16198 1
* 168 5
* 246 16201
* 246 17
* 223 16203
= 16204 234
refl 16202
law 16206
subst 16205 16201 567 2137 16207
+ 15704 3430
+ 14044 16209
+ 5 16210
= 1 16204
= 16204 1
+ 5 14044
* 7792 16214
* 6709 14027
= 16216 1
+ 16214 16209
+ 14027 1
+ 17 15402
= 16219 16220
spec 13362 14044 13363
spec 16221 16209 16222
* 51 16214
* 112 16214
+ 16224 16225
* 51 14027
* 127 14027
+ 16227 16228
= 16229 1
+ 16214 16225
+ 14027 16228
= 16232 16219
= 16228 1
+ 3430 15704
+ 1 3691
= 15374 16236
spec 15 3430 2137
spec 16237 15704 16238
* 112 14044
+ 148 16240
* 127 14023
+ 146 16242
= 16243 1
+ 3430 16240
+ 3691 16242
= 16246 15374
= 16242 1
* 5 873
* 17 1637
= 16250 70
refl 16249
law 16252
subst 16251 873 14023 14408 16253
* 3430 17
* 3691 1
* 17 6638
= 16256 16257
spec 15438 112 15439
spec 16258 17 16259
* 148 17
* 146 112
= 16262 1802
refl 16261
law 16264
subst 16263 148 3430 14742 16265
= 1 16262
* 146 1
* 127 70
= 16268 16269
spec 14717 5 14718
spec 16270 17 16271
subst 16267 16261 16240 16272 16265
subst 16248 16261 16255 16266 16273
subst 16248 16255 16249 16260 16274
subst 16248 16249 15704 16254 16275
refl 16245
law 16277
subst 16247 16240 15704 16276 16278
+ 1 16242
= 16243 16280
refl 16241
law 16282
subst 16281 148 3430 14742 16283
subst 16244 16245 16235 16279 16284
* 127 25
+ 146 6638
= 16286 16287
all 8070
spec 74 112 2137
spec 16289 5 16290
spec 16288 14044 16291
subst 16234 16241 16235 16285 16292
subst 16234 16235 16209 16239 16293
refl 16231
law 16295
subst 16233 16225 16209 16294 16296
+ 1 16228
= 16229 16298
= 16227 1
* 51 14044
+ 342 16301
+ 3863 14787
= 16303 1
+ 5 16301
+ 17 14787
= 16306 25
spec 56 14044 2137
refl 16305
law 16309
subst 16307 16301 14044 16308 16310
+ 1 14787
= 16303 16312
refl 16302
law 16314
subst 16313 342 5 14801 16315
subst 16304 16305 16214 16311 16316
spec 14808 14044 14809
subst 16300 16302 16214 16317 16318
refl 16226
law 16320
subst 16299 16224 16214 16319 16321
subst 16230 16231 16218 16297 16322
spec 14903 16214 14904
subst 16217 16226 16218 16323 16324
subst 16217 16218 16211 16223 16325
* 7792 16201
* 6709 16203
= 16328 14901
= 16203 1
* 5638 5
* 7792 17
= 16332 1
+ 342 69
+ 3863 873
= 16335 1
+ 5 69
+ 17 873
= 16338 25
refl 16337
law 16340
subst 16339 69 14044 15605 16341
= 16335 15729
refl 16334
law 16344
subst 16343 342 5 14801 16345
subst 16336 16337 16214 16342 16346
= 14882 14885
spec 2717 17 2718
spec 16348 5 16349
subst 16333 16334 16214 16347 16350
= 16203 15342
= 246 1
= 1 5652
= 5652 1
= 7820 193
add0 17
law 16357
refl 15950
law 16359
subst 16356 15949 17 16358 16360
addS 17 0
law 16362
subst 16355 15950 168 16361 16363
refl 5650
law 16365
subst 16354 5650 168 16364 16366
subst 16353 5650 5638 5658 16367
refl 16201
law 16369
subst 16352 168 5638 16368 16370
subst 16330 16331 16214 16351 16371
refl 16327
law 16373
subst 16329 16201 16214 16372 16374
* 1 16203
= 16204 16376
subst 16377 246 7792 7833 16207
subst 16213 16327 16215 16375 16378
subst 16213 16215 16211 16326 16379
subst 16212 16202 16211 16380 16207
+ 5 3430
* 5638 16382
+ 17 3691
* 7792 16384
= 16385 1
+ 14044 15704
+ 16382 16387
+ 14023 15803
+ 16384 16389
= 16390 1
+ 3430 16387
+ 5 16392
+ 3691 16389
+ 17 16394
= 16395 25
= 16394 1
+ 14044 16235
+ 3691 15803
+ 14023 16399
= 16400 15402
refl 16398
law 16402
subst 16401 16235 16209 16239 16403
+ 3691 15402
+ 14023 15374
= 16405 16406
+ 1845 8
+ 5 7984
= 16408 16409
all 16410
spec 34 3430 2137
spec 16411 14044 16412
spec 16407 15704 16413
subst 16397 16398 16210 16404 16414
refl 16393
law 16416
subst 16396 16392 16210 16415 16417
+ 16384 1
+ 17 15374
= 16419 16420
spec 13362 3430 13363
spec 16421 16387 16422
subst 16391 16393 16211 16418 16423
* 51 16382
* 17 16382
+ 16425 16426
* 51 16384
* 112 16384
+ 16428 16429
= 16430 1
+ 16382 16426
+ 16384 16429
= 16433 16419
= 16429 1
+ 69 15839
* 112 3691
+ 873 16437
= 16438 1
+ 14044 15839
+ 14023 16437
= 16441 15402
= 16437 1
* 14044 112
spec 15476 112 15477
* 873 127
= 16446 4650
refl 15849
law 16448
subst 16447 69 14044 15605 16449
= 1 16446
spec 15747 112 15748
subst 16451 15849 15839 16452 16449
subst 16443 15849 16444 16450 16453
subst 16443 16444 15704 16445 16454
refl 16440
law 16456
subst 16442 15839 15704 16455 16457
+ 1 16437
= 16438 16459
refl 16436
law 16461
subst 16460 69 14044 15605 16462
subst 16439 16440 16387 16458 16463
* 112 25
+ 873 817
= 16465 16466
spec 14233 5 14234
spec 16467 3430 16468
subst 16435 16436 16387 16464 16469
refl 16432
law 16471
subst 16434 16426 16387 16470 16472
+ 1 16429
= 16430 16474
= 16428 1
+ 342 15512
* 51 3691
+ 3863 16478
= 16479 1
+ 5 15512
+ 17 16478
= 16482 25
spec 56 3430 2137
refl 16481
law 16485
subst 16483 15512 3430 16484 16486
+ 1 16478
= 16479 16488
refl 16477
law 16490
subst 16489 342 5 14801 16491
subst 16480 16481 16382 16487 16492
spec 14808 3430 14809
subst 16476 16477 16382 16493 16494
refl 16427
law 16496
subst 16475 16425 16382 16495 16497
subst 16431 16432 16388 16473 16498
spec 16348 16382 16349
subst 16386 16427 16388 16499 16500
subst 16386 16388 16211 16424 16501
* 5638 2587
* 7792 16046
= 16504 14882
= 16046 1
* 7792 5
* 6709 17
= 16508 1
+ 342 148
+ 3863 146
= 16511 1
+ 5 148
+ 17 146
= 16514 25
refl 16513
law 16516
subst 16515 148 3430 14742 16517
+ 1 146
= 16511 16519
refl 16510
law 16521
subst 16520 342 5 14801 16522
subst 16512 16513 16382 16518 16523
spec 14903 5 14904
subst 16509 16510 16382 16524 16525
= 16046 15342
refl 2587
law 16528
subst 16527 246 7792 7833 16529
subst 16506 16507 16382 16526 16530
refl 16503
law 16532
subst 16505 2587 16382 16531 16533
* 1 16046
= 16198 16535
refl 16192
law 16537
subst 16536 168 5638 16368 16538
subst 16200 16503 16383 16534 16539
subst 16200 16383 16211 16502 16540
subst 16200 16211 16202 16381 16541
subst 16200 16202 3948 16208 16542
subst 16199 16192 3948 16543 16538
* 12373 1
= 16545 16072
= 1 16195
= 16195 1
* 567 246
* 16549 3948
* 515 223
* 16551 12373
* 1 12373
= 16552 16553
= 8246 4844
spec 66 567 2137
spec 16555 246 16556
refl 16550
law 16558
subst 16554 16549 3948 16557 16559
= 1 16552
* 16551 1
* 515 234
= 16562 16563
* 655 5
* 16565 1
* 655 59
= 16566 16567
all 16568
spec 86 567 2137
spec 16569 246 16570
spec 16564 3948 16571
subst 16561 16550 16193 16572 16559
subst 16548 16550 16013 16560 16573
refl 16193
law 16575
subst 16547 16193 16013 16574 16576
refl 16014
law 16578
subst 16546 16013 16193 16577 16579
subst 16197 3948 16192 16544 16580
* 16046 1
* 10474 16582
* 16198 8246
= 16583 16584
* 10493 59
* 655 1
* 231 16587
= 16586 16588
all 16589
* 5038 59
* 664 70
= 16591 16592
all 16593
all 16594
spec 879 168 2137
spec 16595 567 16596
spec 16590 2587 16597
spec 16585 16055 16598
subst 16191 16194 16014 16581 16599
refl 16076
law 16601
subst 16190 16076 16014 16600 16602
refl 16070
law 16604
subst 16189 16014 16076 16603 16605
subst 16075 16078 16061 16187 16606
+ 16067 1
= 16068 16608
refl 16066
law 16610
subst 16609 16012 16015 2137 16611
subst 16069 16070 16061 16607 16612
+ 16048 1
* 12374 16614
+ 16067 16165
= 16615 16616
* 16036 8
+ 16037 16171
= 16618 16619
all 16620
spec 74 3949 2137
spec 16621 16056 16622
spec 16617 1 16623
subst 16064 16066 16061 16613 16624
mp 16062 16063 16625
intro 16626
mp 16054 16058 16627
intro 16628
mp 16045 2137 16629
intro 16630
gen 16631
mp 16018 16034 16632
intro 16633
dne 16634
mp 16011 2137 16635
intro 16636
gen 16637
mp 15907 16002 16638
intro 16639
dne 16640
mp 15904 2137 16641
intro 16642
gen 16643
mp 218 2137 16644
intro 16645
dne 16646
intro 16647
intro 16648
intro 16649
intro 16650
gen 16651
gen 16652
gen 16653
gen 16654
mp 921 15894 16655
intro 16656
* 1637 69
= 16658 1
* 112 83
* 112 69
* 127 16661
= 16662 1
* 112 14335
* 146 148
= 1 16665
spec 16270 70 16271
refl 875
law 16668
subst 16666 875 16664 16667 16669
= 16662 6638
= 16661 1
* 17 148
= 1 16673
= 16673 1
= 16673 70
refl 14335
law 16677
subst 16676 70 15342 15462 16678
subst 16675 15837 15700 15858 16679
subst 16674 14335 15700 16680 16678
* 17 64
= 16240 1
* 1 69
= 16249 59
refl 16684
law 16686
subst 16685 69 14044 15605 16687
* 15342 5
spec 15454 5 15455
* 70 5
= 16261 15342
refl 16691
law 16693
subst 16692 70 15342 15462 16694
= 1 16261
spec 15437 5 15467
subst 16696 16691 16682 16697 16694
subst 16683 16691 16689 16695 16698
subst 16683 16689 16684 16690 16699
subst 16683 16684 15700 16688 16700
= 16661 817
refl 83
law 16703
subst 16702 59 64 15430 16704
subst 16672 16682 15700 16701 16705
subst 16672 15700 14335 16681 16706
refl 16660
law 16708
subst 16671 83 14335 16707 16709
subst 16663 16664 875 16670 16710
spec 14716 59 14719
subst 16659 16660 875 16711 16712
gen 16713
gen 16714
gen 16715
gen 16716
mp 880 16657 16717
intro 16718
spec 862 1 2137
mp 808 16720 2137
* 168 1
* 17 1967
s 16723
= 16722 16724
imp 16725 89
all 16726
imp 16727 89
s 59
* 6 16729
= 16730 866
spec 16726 16729 2137
s 64
* 193 16733
* 1 1
* 1 16735
s 16736
= 16734 16737
subst 4215 5 193 2137 4217
* 6 5
s 16740
* 4199 16741
= 16742 1
+ 16735 16736
+ 16735 16744
+ 16735 16745
+ 1 16746
+ 1 16747
+ 1 16748
+ 51 16749
+ 51 16750
* 193 193
* 193 16752
s 16753
* 6 6
* 6 16755
s 16756
= 1 16757
= 16757 1
+ 16750 51
+ 864 865
+ 864 16761
+ 864 16762
+ 5 16763
+ 5 16764
+ 5 16765
+ 51 16766
+ 16767 51
= 16768 1
+ 16749 51
+ 51 16770
+ 16766 51
+ 51 16772
= 16773 341
= 16772 1
+ 51 16748
+ 1 16776
spec 14838 16748 14840
+ 16748 51
+ 1 16779
+ 16765 51
+ 5 16781
= 16782 8
= 16781 1
+ 51 16747
+ 1 16785
spec 14838 16747 14840
+ 16747 51
+ 1 16788
+ 16764 51
+ 5 16790
= 16791 8
= 16790 1
+ 51 16746
+ 1 16794
spec 14838 16746 14840
+ 16746 51
+ 1 16797
+ 16763 51
+ 5 16799
= 16800 8
= 16799 1
+ 51 16745
+ 16735 16803
+ 864 341
+ 864 1
+ 51 16806
= 16805 16807
+ 1967 8
+ 1967 1
+ 5 16810
= 16809 16811
all 16812
spec 34 16735 2137
spec 16813 51 16814
spec 16808 16745 16815
+ 16745 51
+ 16735 16817
+ 16762 51
+ 864 16819
= 16820 16806
= 16819 1
+ 51 16744
+ 16735 16823
spec 16808 16744 16815
+ 16744 51
+ 16735 16826
+ 16761 51
+ 864 16828
= 16829 16806
= 16828 1
+ 51 16736
+ 16735 16832
spec 16808 16736 16815
+ 16736 51
+ 16735 16835
+ 865 51
+ 864 16837
= 16838 16806
+ 865 1
+ 1 865
= 16840 16841
spec 15 16736 2137
spec 16842 51 16843
refl 16836
law 16845
subst 16839 16835 16832 16844 16846
+ 16761 1
+ 864 16840
= 16848 16849
+ 1967 5
+ 16851 1
= 16852 16809
all 16853
spec 23 16735 2137
spec 16854 16736 16855
spec 16850 51 16856
subst 16831 16836 16833 16847 16857
subst 16831 16833 16823 16834 16858
refl 16827
law 16860
subst 16830 16826 16823 16859 16861
+ 16762 1
+ 864 16848
= 16863 16864
spec 16854 16744 16855
spec 16865 51 16866
subst 16822 16827 16824 16862 16867
subst 16822 16824 16803 16825 16868
refl 16818
law 16870
subst 16821 16817 16803 16869 16871
+ 16763 1
+ 864 16863
= 16873 16874
spec 16854 16745 16855
spec 16875 51 16876
subst 16802 16818 16804 16872 16877
subst 16802 16804 16794 16816 16878
refl 16798
law 16880
subst 16801 16797 16794 16879 16881
+ 16764 1
+ 5 16873
= 16883 16884
spec 22 16746 13398
spec 16885 51 16886
subst 16793 16798 16795 16882 16887
subst 16793 16795 16785 16796 16888
refl 16789
law 16890
subst 16792 16788 16785 16889 16891
+ 16765 1
+ 5 16883
= 16893 16894
spec 22 16747 13398
spec 16895 51 16896
subst 16784 16789 16786 16892 16897
subst 16784 16786 16776 16787 16898
refl 16780
law 16900
subst 16783 16779 16776 16899 16901
+ 16766 1
+ 5 16893
= 16903 16904
spec 22 16748 13398
spec 16905 51 16906
subst 16775 16780 16777 16902 16907
subst 16775 16777 16750 16778 16908
refl 16771
law 16910
subst 16774 16770 16750 16909 16911
+ 16767 1
+ 51 16903
= 16913 16914
spec 6315 16749 6316
spec 16915 51 16916
subst 16769 16771 16751 16912 16917
s 16750
= 1 16768
+ 16750 0
s 16921
+ 16767 0
s 16923
= 16924 193
add0 16750
law 16926
refl 16922
law 16928
subst 16925 16921 16750 16927 16929
addS 16750 0
law 16931
subst 16769 16922 16919 16930 16932
refl 16760
law 16934
subst 16920 16760 16919 16933 16935
= 16757 193
= 16756 1
+ 1 16735
+ 1 16939
+ 51 16940
* 341 16941
+ 5 864
+ 5 16943
+ 51 16944
* 2713 16945
= 16946 1
+ 1 16745
+ 16941 16948
+ 5 16762
+ 16945 16950
= 16951 1
+ 16940 16948
+ 51 16953
+ 16944 16950
+ 51 16955
= 16956 341
= 16955 1
+ 16939 16948
+ 1 16959
+ 16943 16950
+ 5 16961
= 16962 8
= 16961 1
+ 16735 16948
+ 1 16965
+ 864 16950
+ 5 16967
= 16968 8
+ 864 8
+ 5 16806
= 16970 16971
spec 16813 1 16814
spec 16972 16745 16973
refl 16966
law 16975
subst 16969 16965 16747 16974 16976
+ 16943 1
= 16978 16971
spec 22 16735 13398
spec 16979 16948 16980
subst 16964 16966 16748 16977 16981
refl 16960
law 16983
subst 16963 16959 16748 16982 16984
+ 16944 1
+ 5 16978
= 16986 16987
spec 22 16939 13398
spec 16988 16948 16989
subst 16958 16960 16749 16985 16990
refl 16954
law 16992
subst 16957 16953 16749 16991 16993
+ 16945 1
+ 51 16986
= 16995 16996
spec 6315 16940 6316
spec 16997 16948 16998
subst 16952 16954 16750 16994 16999
* 51 16941
* 1 16941
+ 17001 17002
* 51 16945
* 5 16945
+ 17004 17005
= 17006 1
+ 16941 17002
+ 16945 17005
= 17009 16995
= 17005 1
* 1 16940
+ 52 17012
* 5 16944
+ 13448 17014
= 17015 1
+ 1 17012
+ 5 17014
= 17018 8
= 17014 1
* 1 16939
+ 16735 17021
* 5 16943
+ 864 17023
= 17024 16806
* 5 8
+ 864 59
= 17026 17027
spec 73 1 13501
spec 17028 16735 17029
refl 17022
law 17031
subst 17025 17021 16744 17030 17032
spec 17028 16939 17029
subst 17020 17022 16745 17033 17034
refl 17017
law 17036
subst 17019 17012 16745 17035 17037
+ 1 17014
= 17015 17039
refl 17013
law 17041
subst 17040 52 1 13509 17042
subst 17016 17017 16948 17038 17043
spec 13516 16940 13517
subst 17011 17013 16948 17044 17045
refl 17008
law 17047
subst 17010 17002 16948 17046 17048
+ 1 17005
= 17006 17050
= 17004 1
* 51 16940
+ 3400 17053
* 51 16944
+ 3400 17055
= 17056 1
+ 51 17053
+ 51 17055
= 17059 341
= 17055 1
* 51 16939
+ 55 17062
* 51 16943
+ 342 17064
= 17065 1
+ 1 17062
+ 5 17064
= 17068 8
= 17064 1
* 51 16735
+ 55 17071
* 51 864
+ 342 17073
= 17074 1
+ 1 17071
+ 5 17073
= 17077 8
spec 56 16735 2137
refl 17076
law 17080
subst 17078 17071 16735 17079 17081
+ 1 17073
= 17074 17083
refl 17072
law 17085
subst 17084 55 1 3323 17086
subst 17075 17076 16939 17082 17087
spec 9244 1 9245
spec 9243 16735 17089
subst 17070 17072 16939 17088 17090
refl 17067
law 17092
subst 17069 17062 16939 17091 17093
+ 1 17064
= 17065 17095
refl 17063
law 17097
subst 17096 55 1 3323 17098
subst 17066 17067 16940 17094 17099
spec 9243 16939 17089
subst 17061 17063 16940 17100 17101
refl 17058
law 17103
subst 17060 17053 16940 17102 17104
+ 1 17055
= 17056 17106
refl 17054
law 17108
subst 17107 3400 51 3466 17109
subst 17057 17058 16941 17105 17110
spec 9240 16940 9246
subst 17052 17054 16941 17111 17112
refl 17003
law 17114
subst 17051 17001 16941 17113 17115
subst 17007 17008 16949 17049 17116
spec 2717 1 2718
spec 2716 16941 17118
subst 16947 17003 16949 17117 17119
subst 16947 16949 16750 17000 17120
* 341 16752
* 2713 16755
= 17123 2714
= 16755 1
* 341 341
* 2713 2713
= 17127 1
+ 341 16939
spec 6314 16939 15970
* 1 341
+ 9238 17131
* 51 2713
* 5 2713
+ 17133 17134
= 17135 1
+ 341 17131
+ 2713 17134
= 17138 6312
= 17134 1
+ 52 16735
+ 13448 864
+ 1 864
= 17142 17143
refl 17141
law 17145
subst 17144 52 1 13509 17146
spec 13516 1 13517
subst 17140 17141 16939 17147 17148
refl 17137
law 17150
subst 17139 17131 16939 17149 17151
+ 1 17134
= 17135 17153
= 17133 1
+ 3400 342
= 17156 1
+ 51 55
+ 51 342
= 17159 341
refl 17158
law 17161
subst 17160 55 1 3323 17162
+ 1 342
= 17156 17164
refl 9239
law 17166
subst 17165 3400 51 3466 17167
subst 17157 17158 341 17163 17168
spec 9240 1 9246
subst 17155 9239 341 17169 17170
refl 17132
law 17172
subst 17154 9238 341 17171 17173
subst 17136 17137 17129 17152 17174
spec 2716 341 17118
subst 17128 17132 17129 17175 17176
subst 17128 17129 16941 17130 17177
* 341 193
* 2713 6
= 17180 2714
refl 17179
law 17182
subst 17181 193 341 15991 17183
* 1 6
= 16755 17185
refl 16752
law 17187
subst 17186 193 341 15991 17188
subst 17125 17179 17126 17184 17189
subst 17125 17126 16941 17178 17190
refl 17122
law 17192
subst 17124 16752 16941 17191 17193
* 1 16755
= 16756 17195
refl 16753
law 17197
subst 17196 193 341 15991 17198
subst 16938 17122 16942 17194 17199
subst 16938 16942 16750 17121 17200
refl 16754
law 17202
subst 16937 16753 16750 17201 17203
subst 16759 16919 16760 16936 17204
subst 16759 16760 16751 16918 17205
subst 16758 16754 16751 17206 17203
+ 51 16939
* 9215 17208
+ 51 2713
+ 51 16943
* 17210 17211
= 17212 1
+ 1 16948
+ 51 17214
+ 17208 17215
+ 5 16950
+ 51 17217
+ 17211 17218
= 17219 1
+ 16939 17215
+ 51 17221
+ 16943 17218
+ 51 17223
= 17224 341
= 17223 1
+ 16735 17215
+ 1 17227
+ 864 17218
+ 5 17229
= 17230 8
= 17229 1
+ 16735 17214
+ 51 17233
+ 864 17217
+ 51 17235
= 17236 341
= 17235 1
spec 16972 16948 16973
subst 17238 16966 16748 16977 17239
refl 17234
law 17241
subst 17237 17233 16748 17240 17242
spec 16808 17214 16815
subst 17232 17234 16776 17243 17244
refl 17228
law 17246
subst 17231 17227 16776 17245 17247
spec 16979 17215 16980
subst 17226 17228 16777 17248 17249
subst 17226 16777 16750 16778 17250
refl 17222
law 17252
subst 17225 17221 16750 17251 17253
+ 17211 1
+ 51 16978
= 17255 17256
spec 6315 16939 6316
spec 17257 17215 17258
subst 17220 17222 16751 17254 17259
* 51 17208
* 341 17208
+ 17261 17262
* 51 17211
* 2713 17211
+ 17264 17265
= 17266 1
+ 17208 17262
+ 17211 17265
= 17269 17255
= 17265 1
+ 1 16744
+ 17208 17272
+ 5 16761
+ 17211 17274
= 17275 1
+ 16939 17272
+ 51 17277
+ 16943 17274
+ 51 17279
= 17280 341
= 17279 1
+ 16735 17272
+ 1 17283
+ 864 17274
+ 5 17285
= 17286 8
spec 16972 16744 16973
refl 17284
law 17289
subst 17287 17283 16948 17288 17290
spec 16979 17272 16980
subst 17282 17284 17214 17291 17292
refl 17278
law 17294
subst 17281 17277 17214 17293 17295
spec 17257 17272 17258
subst 17276 17278 17215 17296 17297
* 1 17208
+ 17261 17299
* 5 17211
+ 17264 17301
= 17302 1
+ 17208 17299
+ 17211 17301
= 17305 17255
= 17301 1
+ 52 17021
+ 13448 17023
= 17309 1
+ 1 17021
+ 5 17023
= 17312 8
refl 17311
law 17314
subst 17313 17021 16744 17030 17315
+ 1 17023
= 17309 17317
refl 17308
law 17319
subst 17318 52 1 13509 17320
subst 17310 17311 17272 17316 17321
spec 13516 16939 13517
subst 17307 17308 17272 17322 17323
refl 17304
law 17325
subst 17306 17299 17272 17324 17326
+ 1 17301
= 17302 17328
= 17264 1
+ 3400 17062
+ 3400 17064
= 17332 1
+ 51 17062
+ 51 17064
= 17335 341
refl 17334
law 17337
subst 17336 17062 16939 17091 17338
= 17332 17095
refl 17331
law 17341
subst 17340 3400 51 3466 17342
subst 17333 17334 17208 17339 17343
spec 9240 16939 9246
subst 17330 17331 17208 17344 17345
refl 17300
law 17347
subst 17329 17261 17208 17346 17348
subst 17303 17304 17273 17327 17349
spec 2716 17208 17118
subst 17271 17300 17273 17350 17351
subst 17271 17273 17215 17298 17352
refl 17268
law 17354
subst 17270 17262 17215 17353 17355
+ 1 17265
= 17266 17357
refl 17263
law 17359
subst 17358 17261 17208 17346 17360
subst 17267 17268 17216 17356 17361
* 17210 1
+ 55 2714
= 17363 17364
spec 2717 341 2718
spec 17365 17208 17366
subst 17213 17263 17216 17362 17367
subst 17213 17216 16751 17260 17368
* 193 1
s 17370
* 9215 17371
* 17210 16741
= 17373 17363
= 16741 1
+ 16939 51
+ 16943 51
= 17377 1
+ 51 16735
+ 1 17379
spec 14838 16735 14840
+ 16735 51
+ 1 17382
+ 864 51
+ 5 17384
= 17385 8
= 16806 17143
spec 15 16735 2137
spec 17387 51 17388
refl 17383
law 17390
subst 17386 17382 17379 17389 17391
spec 16979 51 16980
subst 17378 17383 17380 17392 17393
subst 17378 17380 17208 17381 17394
s 16939
= 1 17377
+ 16939 0
s 17398
+ 16943 0
s 17400
= 17401 193
add0 16939
law 17403
refl 17399
law 17405
subst 17402 17398 16939 17404 17406
addS 16939 0
law 17408
subst 17378 17399 17396 17407 17409
refl 17376
law 17411
subst 17397 17376 17396 17410 17412
= 16741 193
= 16740 1
* 341 1
* 2713 5
= 17417 1
+ 55 16735
+ 342 864
= 17420 17143
refl 17419
law 17422
subst 17421 55 1 3323 17423
spec 2716 1 17118
subst 17418 17419 16939 17424 17425
= 16740 64
refl 17370
law 17428
subst 17427 193 341 15991 17429
subst 17415 17416 16939 17426 17430
refl 17371
law 17432
subst 17414 17370 16939 17431 17433
subst 17375 17396 17376 17413 17434
subst 17375 17376 17208 17395 17435
refl 17372
law 17437
subst 17374 17371 17208 17436 17438
* 1 16741
= 16742 17440
s 193
= 4199 1
+ 341 51
+ 2713 51
= 17445 1
+ 51 2750
+ 51 15943
= 17448 341
refl 17447
law 17450
subst 17449 2750 341 15975 17451
spec 6314 51 15970
subst 17446 17447 9215 17452 17453
s 341
= 1 17445
+ 341 0
s 17457
+ 2713 0
s 17459
= 17460 193
add0 341
law 17462
refl 17458
law 17464
subst 17461 17457 341 17463 17465
addS 341 0
law 17467
subst 17446 17458 17455 17466 17468
refl 17444
law 17470
subst 17456 17444 17455 17469 17471
= 4199 193
refl 17442
law 17474
subst 17473 193 341 15991 17475
subst 17443 17455 17444 17472 17476
subst 17443 17444 9215 17454 17477
* 17442 17371
refl 17479
law 17480
subst 17441 17442 9215 17478 17481
subst 16743 17372 17209 17439 17482
subst 16743 17209 16751 17369 17483
subst 16743 16751 16754 17207 17484
subst 16738 193 5 16739 17485
mp 16731 16732 17486
intro 17487
mp 16728 2137 17488
intro 17489
gen 17490
mp 196 16721 17491
intro 17492
dne 17493
intro 17494
gen 17495
mp 872 16719 17496
intro 17497
spec 198 1 2137
= 0 1
imp 17500 89
imp 808 17501
spec 189 0 2137
spec 17502 1 17503
mp 808 17504 2137
subst 1970 1 0 2137 2146
mp 17500 17505 17506
intro 17507
mp 192 17499 17508
intro 17509
gen 17510
mp 863 17498 17511
intro 17512
= 8 246
imp 17514 89
all 17515
imp 17516 89
imp 17517 847
imp 808 17518
all 17519
imp 17520 851
imp 17521 89
imp 17522 89
imp 808 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 859 17528
all 17529
= 8 0
imp 17531 89
all 17532
imp 17533 89
imp 17534 847
imp 808 17535
all 17536
imp 17537 200
imp 17538 89
imp 17539 89
imp 808 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
ind 859
= 59 168
imp 17547 89
all 17548
imp 17549 89
imp 17534 17550
imp 808 17551
all 17552
imp 102 89
imp 17553 17554
imp 17555 89
imp 17556 89
imp 490 17557
imp 17558 89
spec 17543 193 2137
mp 490 2137 15909
= 341 0
imp 17562 89
all 17563
imp 17564 89
spec 181 0 2137
imp 108 808
imp 804 17567
all 17568
spec 125 51 2137
spec 17569 1 17570
spec 17568 0 17571
mp 808 17572 2137
mp 17534 17573 2137
mp 17565 17566 17574
intro 17575
dne 17576
intro 17577
intro 17578
gen 17579
mp 17553 2137 17580
mp 102 17581 12746
intro 17582
mp 17556 17561 17583
intro 17584
mp 17559 17560 17585
intro 17586
mp 17545 17546 17587
= 8 223
imp 17589 89
all 17590
imp 17591 89
imp 17592 847
imp 808 17593
all 17594
imp 1064 89
imp 17595 17596
imp 17597 89
imp 17598 89
imp 808 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
* 5 168
= 341 17605
imp 17606 89
all 17607
imp 17608 89
* 17 246
= 59 17610
imp 17611 89
all 17612
imp 17613 89
imp 17517 17614
imp 808 17615
all 17616
= 113 17605
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17617 17622
imp 17623 89
imp 17624 89
imp 17609 17625
imp 17626 89
spec 17602 17185 2137
= 341 168
imp 17629 89
all 17630
imp 17631 89
spec 815 1 2137
spec 814 6 17633
mp 808 17634 2137
spec 490 5 2137
mp 17632 17635 17636
mp 17609 2137 17637
= 1 168
imp 17639 89
= 70 112
imp 17641 89
all 17642
imp 17643 89
= 70 148
imp 17645 89
all 17646
imp 17647 89
imp 17644 17648
spec 828 1 2137
spec 827 5 17650
spec 17649 168 17651
imp 888 936
imp 808 17653
spec 17654 1 2137
mp 808 17655 2137
spec 830 17 15222
spec 209 168 15220
mp 17517 17658 2137
mp 17640 17659 2137
mp 263 17657 17660
mp 843 17656 17661
mp 847 17652 17662
mp 17614 2137 17663
intro 17664
= 64 17605
spec 17612 5 2137
= 15342 17610
subst 1970 1 168 2137 2146
* 1 246
= 251 17670
spec 66 168 2137
spec 17671 5 17672
subst 17668 168 1 17669 17673
mp 17666 17667 17674
intro 17675
mp 17614 2137 17676
intro 17677
mp 17640 17665 17678
intro 17679
dne 17680
intro 17681
intro 17682
gen 17683
mp 17617 2137 17684
= 8 17605
imp 17686 89
all 17687
imp 17688 89
spec 11919 1 11920
spec 12924 17185 17690
mp 121 17691 2137
spec 838 1 2137
spec 837 6 17693
mp 17632 17694 17636
mp 17689 17692 17695
mp 17621 17685 17696
intro 17697
mp 17624 17638 17698
intro 17699
mp 17627 17628 17700
intro 17701
intro 17702
mp 121 2137 2137
intro 17704
intro 17705
mp 852 2137 17706
intro 17707
dne 17708
mp 121 17703 17709
intro 17710
mp 850 2137 2137
intro 17712
intro 17713
mp 852 2137 17714
intro 17715
dne 17716
mp 850 17711 17717
intro 17718
mp 853 2137 2137
intro 17720
intro 17721
mp 855 2137 17722
intro 17723
dne 17724
mp 853 17719 17725
intro 17726
mp 855 2137 12075
intro 17728
dne 17729
mp 808 17727 17730
intro 17731
mp 856 17732 2137
mp 17604 2137 17733
intro 17734
gen 17735
mp 858 2137 17736
intro 17737
dne 17738
intro 17739
gen 17740
mp 17530 17588 17741
gen 17742
mp 861 17513 17743
intro 17744
+ 6655 1
= 17746 69
imp 17747 89
all 17748
imp 17749 89
= 25 6655
imp 17751 89
all 17752
imp 17753 89
= 113 6650
imp 17755 89
all 17756
imp 17757 89
+ 6650 1
= 17759 5
imp 17760 89
all 17761
imp 17762 89
imp 17763 121
imp 17758 17764
spec 12925 13448 12926
spec 17765 59 17766
= 5 13448
imp 4177 121
spec 110 5 2137
spec 17769 13448 17770
= 1 6655
refl 13448
law 17773
subst 17772 13448 5 13473 17774
mp 17768 17771 17775
mp 17754 17767 17776
= 17759 148
imp 17778 89
all 17779
imp 17780 89
imp 808 17781
imp 15029 17782
= 147 6782
imp 17784 89
all 17785
imp 17786 89
imp 108 17787
imp 12974 17788
all 17789
= 6713 112
imp 17791 89
all 17792
imp 17793 89
+ 7389 1
= 17795 148
imp 17796 89
all 17797
imp 17798 89
imp 108 17799
imp 17794 17800
all 17801
all 17802
spec 157 5 2137
spec 17803 5 17804
spec 17790 51 17805
spec 17783 1 17806
mp 12110 17807 12112
mp 808 17808 2137
mp 17750 17777 17809
intro 17810
gen 17811
gen 17812
mp 839 17745 17813
intro 17814
+ 5650 1
= 17816 15943
imp 17817 89
all 17818
imp 17819 89
= 5666 18
imp 17821 89
all 17822
imp 17823 89
imp 17824 12922
all 17825
spec 166 5 2137
spec 17826 1 17827
spec 164 51 17828
= 169 15943
imp 17830 89
all 17831
imp 17832 89
= 17816 168
imp 17834 89
all 17835
imp 17836 89
+ 5652 1
= 17838 246
imp 17839 89
all 17840
imp 17841 89
= 17838 5
imp 17843 89
all 17844
imp 17845 89
imp 3528 17846
imp 17842 17847
+ 6712 1
= 17849 17
imp 17850 89
all 17851
imp 17852 89
= 17849 5
imp 17854 89
all 17855
imp 17856 89
imp 108 17857
imp 17853 17858
all 17859
spec 125 15943 2137
spec 17860 6 17861
spec 17848 2750 17862
= 15943 6
imp 15946 17846
spec 110 15943 2137
spec 17865 6 17866
refl 6
law 17868
subst 17639 6 2713 15963 17869
subst 15946 2713 6 17870 15944
mp 17864 17867 17871
mp 17837 17863 17872
= 7 15943
imp 17874 89
all 17875
imp 17876 89
= 419 168
imp 17878 89
all 17879
imp 17880 89
imp 186 3528
imp 17881 17882
spec 3541 193 3542
spec 17883 2750 17884
mp 173 17885 2137
= 193 2750
imp 15973 186
spec 110 193 2137
spec 17888 2750 17889
subst 15976 2750 341 15975 15989
subst 15973 341 2750 17891 15991
mp 17887 17890 17892
mp 17877 17886 17893
mp 17833 17873 17894
mp 17820 17829 17895
intro 17896
gen 17897
gen 17898
mp 832 17815 17899
intro 17900
= 6638 873
imp 17902 89
all 17903
imp 17904 89
* 112 64
= 17906 69
spec 17903 64 2137
* 127 14044
= 17909 1
* 817 5
* 6782 17
= 17912 15342
refl 17911
law 17914
subst 17913 817 17 2137 17915
= 1 17912
spec 14717 1 14718
spec 14265 5 17918
subst 17917 17911 17906 17919 17915
subst 17910 17911 69 17916 17920
mp 17907 17908 17921
intro 17922
mp 17905 2137 17923
intro 17924
gen 17925
mp 820 2137 17926
intro 17927
dne 17928
intro 17929
gen 17930
gen 17931
gen 17932
mp 829 17901 17933
intro 17934
+ 3400 1
= 17936 69
imp 17937 89
all 17938
imp 17939 89
= 341 3400
imp 17941 89
all 17942
imp 17943 89
= 17936 5
imp 17945 89
all 17946
imp 17947 89
imp 17948 808
imp 17944 17949
spec 17569 3400 17570
spec 17950 59 17951
= 51 3400
= 51 1
imp 17954 808
spec 110 51 2137
spec 17955 3400 17956
= 1 3400
refl 3400
law 17959
subst 17958 3400 51 3466 17960
mp 17953 17957 17961
mp 17944 17952 17962
= 17936 148
imp 17964 89
all 17965
imp 17966 89
imp 808 17967
imp 998 17968
= 12989 6782
imp 17970 89
all 17971
imp 17972 89
imp 108 17973
imp 884 17974
all 17975
spec 13004 5 13005
spec 17976 51 17977
spec 17969 1 17978
mp 804 17979 2137
mp 808 17980 2137
mp 17940 17963 17981
intro 17982
intro 17983
gen 17984
gen 17985
mp 816 17935 17986
intro 17987
spec 798 1 2137
mp 724 2137 2137
intro 17990
intro 17991
mp 797 17989 17992
intro 17993
dne 17994
gen 17995
mp 800 17988 17996
intro 17997
= 224 1236
imp 17999 89
all 18000
imp 18001 89
+ 1241 127
= 17 18003
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
imp 18002 18008
imp 18009 89
imp 18010 89
imp 1230 18011
imp 18012 89
imp 18013 89
imp 373 18014
imp 18015 89
imp 18016 89
imp 356 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 6394 104
imp 18025 18026
all 18027
all 18028
imp 18029 89
imp 795 18030
imp 18031 89
imp 798 18032
all 18033
imp 446 104
imp 6500 18035
all 18036
all 18037
= 224 360
imp 18039 89
all 18040
imp 18041 89
+ 365 127
= 17 18043
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
imp 18042 18048
imp 18049 89
imp 18050 89
imp 456 18051
imp 18052 89
imp 18053 89
imp 373 18054
imp 18055 89
imp 18056 89
imp 356 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 483 104
imp 18065 18066
all 18067
all 18068
imp 18069 89
imp 18038 18070
imp 18071 89
ind 798
spec 447 1 2137
mp 446 18074 2137
subst 1970 1 0 18075 2146
subst 4177 0 1 18076 6642
intro 18077
intro 18078
gen 18079
gen 18080
mp 18038 2137 18081
spec 485 5 2137
mp 18065 18083 2137
subst 4177 51 1 6649 18084
intro 18085
intro 18086
gen 18087
gen 18088
mp 18069 18082 18089
intro 18090
mp 18072 18073 18091
mp 795 2137 2137
intro 18093
intro 18094
mp 797 2137 18095
intro 18096
dne 18097
mp 795 2137 18098
= 112 8
imp 18100 89
imp 5947 18101
imp 18102 89
imp 18103 89
imp 5925 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 7023 640
imp 18112 89
imp 18113 89
imp 2883 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 1464 18122
spec 653 17 2137
spec 18123 5 18124
mp 18025 18125 2137
= 127 8
imp 18127 89
imp 2960 18128
imp 18129 89
imp 18130 89
imp 7082 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
= 1370 7492
imp 18139 89
all 18140
imp 18141 89
+ 7497 225
= 17 18143
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
imp 18142 18148
imp 18149 89
imp 18150 89
imp 7489 18151
imp 18152 89
imp 18153 89
imp 373 18154
imp 18155 89
imp 18156 89
imp 356 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
imp 3121 640
imp 18166 89
imp 18167 89
imp 3081 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
all 18174
imp 18175 89
imp 7592 18176
spec 653 127 2137
spec 18177 17 18178
mp 18165 18179 2137
= 127 112
= 225 127
= 1274 1
subst 12776 127 8 2137 12778
= 5655 18
= 2205 2893
imp 18186 89
all 18187
imp 18188 89
+ 2898 567
= 17 18190
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
imp 18189 18195
imp 18196 89
imp 18197 89
imp 2891 18198
imp 18199 89
imp 18200 89
imp 373 18201
imp 18202 89
imp 18203 89
imp 356 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
= 2400 3053
imp 18213 89
all 18214
imp 18215 89
+ 3058 515
= 17 18217
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 18216 18222
imp 18223 89
imp 18224 89
imp 3050 18225
imp 18226 89
imp 18227 89
imp 373 18228
imp 18229 89
imp 18230 89
imp 356 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
= 419 3053
imp 18240 89
all 18241
imp 18242 89
+ 3058 112
= 17 18244
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
imp 18243 18249
imp 18250 89
imp 18251 89
imp 3050 18252
imp 18253 89
imp 18254 89
imp 373 18255
imp 18256 89
imp 18257 89
imp 356 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
all 18264
imp 18265 89
imp 18266 4859
imp 18239 18267
= 375 4133
imp 18269 89
all 18270
imp 18271 89
imp 18272 414
all 18273
all 18274
all 18275
* 2807 5
s 18277
= 224 18278
imp 18279 89
all 18280
imp 18281 89
* 1 18278
+ 18283 127
= 17 18284
imp 18285 89
all 18286
imp 18287 89
imp 18288 89
imp 18282 18289
imp 18290 89
imp 18291 89
imp 18276 18292
imp 18293 89
imp 18294 89
imp 373 18295
imp 18296 89
imp 18297 89
imp 356 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
= 419 18278
imp 18307 89
all 18308
imp 18309 89
+ 18283 112
= 17 18311
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
imp 18310 18316
imp 18317 89
imp 18318 89
imp 18276 18319
imp 18320 89
imp 18321 89
imp 373 18322
imp 18323 89
imp 18324 89
imp 356 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18333 104
imp 18306 18334
all 18335
all 18336
= 375 10693
imp 18338 89
all 18339
imp 18340 89
imp 18341 414
all 18342
all 18343
all 18344
* 7024 5
s 18346
= 224 18347
imp 18348 89
all 18349
imp 18350 89
* 1 18347
+ 18352 127
= 17 18353
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
imp 18351 18358
imp 18359 89
imp 18360 89
imp 18345 18361
imp 18362 89
imp 18363 89
imp 373 18364
imp 18365 89
imp 18366 89
imp 356 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
= 419 18347
imp 18376 89
all 18377
imp 18378 89
+ 18352 112
= 17 18380
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 18379 18385
imp 18386 89
imp 18387 89
imp 18345 18388
imp 18389 89
imp 18390 89
imp 373 18391
imp 18392 89
imp 18393 89
imp 356 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
imp 18402 104
imp 18375 18403
all 18404
all 18405
imp 18406 89
imp 18337 18407
mp 18337 2137 2137
intro 18409
intro 18410
mp 18408 2137 18411
intro 18412
dne 18413
spec 18336 112 18414
spec 18268 5 18415
mp 18212 18416 2137
mp 7082 18417 2137
refl 112
law 18419
subst 15176 112 5 18418 18420
= 25 18
= 1370 2932
imp 18423 89
all 18424
imp 18425 89
+ 2937 225
= 17 18427
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 18426 18432
imp 18433 89
imp 18434 89
imp 2930 18435
imp 18436 89
imp 18437 89
imp 373 18438
imp 18439 89
imp 18440 89
imp 356 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
= 2205 3093
imp 18450 89
all 18451
imp 18452 89
+ 3098 567
= 17 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 18453 18459
imp 18460 89
imp 18461 89
imp 3090 18462
imp 18463 89
imp 18464 89
imp 373 18465
imp 18466 89
imp 18467 89
imp 356 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 3121 2241
imp 18476 18477
mp 18406 2137 2137
intro 18479
intro 18480
mp 18408 2137 18481
intro 18482
dne 18483
spec 18405 17 18484
spec 18478 1 18485
mp 18449 18486 2137
mp 2960 18487 2137
subst 2150 17 1 18488 2342
refl 8
law 18490
subst 18422 1 17 18489 18491
subst 18185 5 112 18421 18492
subst 18183 8 127 18184 18493
subst 11011 6780 127 18494 2137
intro 18495
mp 18127 2137 2137
intro 18497
intro 18498
mp 18129 2137 18499
intro 18500
dne 18501
mp 18127 18496 18502
intro 18503
mp 2960 2137 2137
intro 18505
intro 18506
mp 18129 2137 18507
intro 18508
dne 18509
mp 2960 18504 18510
intro 18511
mp 18130 2137 2137
intro 18513
intro 18514
mp 18132 2137 18515
intro 18516
dne 18517
mp 18130 18512 18518
intro 18519
mp 7082 2137 2137
intro 18521
intro 18522
mp 18132 2137 18523
intro 18524
dne 18525
mp 7082 18520 18526
intro 18527
mp 18133 18528 2137
mp 18182 2137 18529
intro 18530
gen 18531
mp 18135 2137 18532
intro 18533
dne 18534
mp 18181 2137 18535
intro 18536
gen 18537
mp 18138 18180 18538
intro 18539
dne 18540
intro 18541
mp 18100 2137 2137
intro 18543
intro 18544
mp 18102 2137 18545
intro 18546
dne 18547
mp 18100 18542 18548
intro 18549
mp 5947 2137 2137
intro 18551
intro 18552
mp 18102 2137 18553
intro 18554
dne 18555
mp 5947 18550 18556
intro 18557
mp 18103 2137 2137
intro 18559
intro 18560
mp 18105 2137 18561
intro 18562
dne 18563
mp 18103 18558 18564
intro 18565
mp 5925 2137 2137
intro 18567
intro 18568
mp 18105 2137 18569
intro 18570
dne 18571
mp 5925 18566 18572
intro 18573
mp 18106 18574 2137
mp 4858 2137 18575
intro 18576
gen 18577
mp 18108 2137 18578
intro 18579
dne 18580
mp 37 2137 18581
intro 18582
gen 18583
mp 18111 18126 18584
intro 18585
dne 18586
intro 18587
intro 18588
gen 18589
gen 18590
mp 18029 18099 18591
intro 18592
intro 18593
gen 18594
mp 18034 18092 18595
mp 799 17998 18596
intro 18597
imp 18111 89
imp 7023 18128
imp 18600 89
imp 18601 89
imp 2883 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
= 225 8
imp 18611 89
imp 2960 18612
imp 18613 89
imp 18614 89
imp 7082 18615
imp 18616 89
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 5298 89
all 18624
imp 1173 89
all 18626
imp 18627 89
imp 5083 89
all 18629
imp 18630 89
all 18631
spec 513 17 2137
spec 18632 5 18633
spec 18628 223 18634
= 567 8
imp 18636 89
imp 3121 18637
imp 18638 89
imp 18639 89
imp 3081 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
= 225 25
imp 18649 89
imp 2960 18650
imp 18651 89
imp 18652 89
imp 2921 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
spec 18646 5 2137
spec 18656 1 2137
= 225 349
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
imp 347 18665
imp 18666 89
= 225 366
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 364 18672
imp 18673 89
= 655 387
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 385 18679
imp 18680 89
= 655 405
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
imp 403 18686
imp 18687 89
imp 18681 18688
imp 4343 18689
imp 5907 18690
all 18691
all 18692
all 18693
= 225 4682
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
imp 4680 18699
imp 18700 89
imp 18701 89
imp 18694 18702
imp 18703 89
imp 18704 89
imp 18674 18705
imp 18706 89
imp 18707 89
imp 18667 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
spec 2881 112 2137
= 341 3826
imp 18715 89
all 18716
imp 18717 89
+ 3831 0
= 127 18719
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
imp 18718 18724
imp 18725 89
= 358 5632
imp 18727 89
all 18728
imp 18729 89
* 1 5632
+ 18731 51
= 127 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18730 18737
imp 18738 89
* 397 567
s 18740
= 396 18741
imp 18742 89
all 18743
imp 18744 89
* 1 18741
+ 18746 18
= 515 18747
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
imp 18745 18752
imp 18753 89
imp 3926 18754
imp 4332 18755
imp 562 18756
all 18757
all 18758
all 18759
= 169 5381
imp 18761 89
all 18762
imp 18763 89
+ 5386 17
= 127 18765
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 18764 18770
imp 18771 89
imp 18772 89
imp 18760 18773
imp 18774 89
imp 18775 89
imp 18739 18776
imp 18777 89
imp 18778 89
imp 18726 18779
imp 18780 89
spec 18711 17 2137
mp 18726 2137 2137
mp 18739 2137 2137
= 9422 3091
imp 18785 89
all 18786
imp 18787 89
= 419 12374
imp 18789 89
all 18790
imp 18791 89
+ 12379 112
= 655 18793
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 18792 18798
imp 18799 89
* 526 515
s 18801
= 7 18802
imp 18803 89
all 18804
imp 18805 89
* 1 18802
+ 18807 5
= 655 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 18806 18813
imp 18814 89
* 527 515
s 18816
= 9925 18817
imp 18818 89
all 18819
imp 18820 89
* 1 18817
+ 18822 135
= 655 18823
imp 18824 89
all 18825
imp 18826 89
imp 18827 89
imp 18821 18828
imp 18829 89
imp 18815 18830
imp 18800 18831
imp 18788 18832
= 9433 7024
imp 18834 89
all 18835
imp 18836 89
= 169 16036
imp 18838 89
all 18839
imp 18840 89
* 1 16036
+ 18842 17
= 558 18843
imp 18844 89
all 18845
imp 18846 89
imp 18847 89
imp 18841 18848
imp 18849 89
* 734 655
s 18851
= 7 18852
imp 18853 89
all 18854
imp 18855 89
* 1 18852
+ 18857 5
= 558 18858
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 18856 18863
imp 18864 89
* 1234 655
s 18866
= 396 18867
imp 18868 89
all 18869
imp 18870 89
* 1 18867
+ 18872 18
= 558 18873
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
imp 18871 18878
imp 18879 89
imp 18865 18880
imp 18850 18881
imp 18837 18882
all 18883
* 374 558
s 18885
= 7 18886
imp 18887 89
all 18888
imp 18889 89
* 1 18886
+ 18891 5
= 2244 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
imp 18890 18897
imp 18898 89
* 397 558
s 18900
= 396 18901
imp 18902 89
all 18903
imp 18904 89
* 1 18901
+ 18906 18
= 2244 18907
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 18905 18912
imp 18913 89
imp 18899 18914
imp 13125 18915
imp 7087 18916
all 18917
all 18918
spec 18919 17 2137
spec 18884 5 18920
spec 18833 1 18921
= 10058 1425
imp 18923 89
all 18924
imp 18925 89
= 9422 2244
imp 18927 89
all 18928
imp 18929 89
+ 2244 1
= 18931 5
imp 18932 89
all 18933
imp 18934 89
imp 18935 9430
imp 18930 18936
spec 9444 655 9445
spec 18937 1222 18938
mp 562 18939 2137
= 4380 1425
imp 18941 89
all 18942
imp 18943 89
= 10058 599
imp 18945 89
all 18946
imp 18947 89
= 18931 3051
imp 18949 89
all 18950
imp 18951 89
= 11099 5
imp 18953 89
all 18954
imp 18955 89
imp 18956 18935
imp 18952 18957
+ 1473 1
= 18959 17
imp 18960 89
all 18961
imp 18962 89
= 18959 5
imp 18964 89
all 18965
imp 18966 89
imp 108 18967
imp 18963 18968
all 18969
spec 125 655 2137
spec 18970 725 18971
spec 18958 1222 18972
spec 102 655 2137
mp 18948 18973 18974
imp 18956 18956
imp 11131 18976
= 11104 17
imp 18978 89
all 18979
imp 18980 89
imp 108 11139
imp 18981 18982
all 18983
spec 125 725 2137
spec 18984 725 18985
spec 18977 1222 18986
spec 92 725 2137
mp 4384 18987 18988
spec 102 725 2137
mp 18944 18989 18990
mp 18944 18975 18991
mp 18926 18940 18992
mp 1429 18922 18993
mp 4332 18994 2137
mp 3926 18995 2137
intro 18996
intro 18997
intro 18998
gen 18999
gen 19000
gen 19001
mp 18760 2137 19002
mp 18772 19003 2137
intro 19004
mp 18775 18784 19005
intro 19006
mp 18778 18783 19007
intro 19008
mp 18781 18782 19009
intro 19010
mp 18713 18714 19011
intro 19012
mp 2883 2137 19013
imp 5929 18690
all 19015
all 19016
all 19017
= 169 3660
imp 19019 89
all 19020
imp 19021 89
+ 3665 17
= 225 19023
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
imp 19022 19028
imp 19029 89
imp 19030 89
imp 19018 19031
imp 19032 89
imp 19033 89
imp 18674 19034
imp 19035 89
imp 19036 89
imp 18667 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
spec 7021 112 2137
imp 603 18756
all 19044
all 19045
all 19046
imp 19047 18624
imp 19048 89
imp 19049 89
imp 18739 19050
imp 19051 89
imp 19052 89
imp 18726 19053
imp 19054 89
spec 19040 17 2137
= 9422 3051
imp 19057 89
all 19058
imp 19059 89
imp 18956 9430
imp 19060 19061
spec 9444 725 9445
spec 19062 1222 19063
mp 603 19064 2137
mp 18944 19065 18990
mp 1429 18922 19066
mp 4332 19067 2137
mp 3926 19068 2137
intro 19069
intro 19070
intro 19071
gen 19072
gen 19073
gen 19074
mp 19047 2137 19075
mp 5298 19076 2137
intro 19077
mp 19049 18784 19078
intro 19079
mp 19052 18783 19080
intro 19081
mp 19055 19056 19082
intro 19083
mp 19042 19043 19084
intro 19085
mp 7023 2137 19086
* 1434 112
s 19088
= 396 19089
imp 19090 89
all 19091
imp 19092 89
* 1 19089
+ 19094 18
= 127 19095
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
imp 19093 19100
imp 19101 89
= 1370 19089
imp 19103 89
all 19104
imp 19105 89
+ 19094 225
= 127 19107
imp 19108 89
all 19109
imp 19110 89
imp 19111 89
imp 19106 19112
imp 19113 89
* 7490 127
s 19115
= 2205 19116
imp 19117 89
all 19118
imp 19119 89
* 1 19116
+ 19121 567
= 225 19122
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
imp 19120 19127
imp 19128 89
= 7 19116
imp 19130 89
all 19131
imp 19132 89
+ 19121 5
= 225 19134
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
imp 19133 19139
imp 19140 89
imp 19141 1965
imp 19129 19142
* 7036 225
s 19144
= 169 19145
imp 19146 89
all 19147
imp 19148 89
* 1 19145
+ 19150 17
= 567 19151
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
imp 19149 19156
imp 19157 89
= 7 19145
imp 19159 89
all 19160
imp 19161 89
+ 19150 5
= 567 19163
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19162 19168
imp 19169 89
imp 19170 104
imp 19158 19171
all 19172
spec 4336 734 4357
spec 19173 127 19174
spec 19143 8 19175
mp 19114 19176 2137
+ 608 1
= 19178 608
imp 19179 89
all 19180
imp 19181 89
+ 517 1
= 19183 517
imp 19184 89
all 19185
imp 19186 89
* 516 127
s 19188
= 419 19189
imp 19190 89
all 19191
imp 19192 89
* 1 19189
+ 19194 112
= 225 19195
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
imp 19193 19200
imp 19201 89
= 9925 19116
imp 19203 89
all 19204
imp 19205 89
+ 19121 135
= 225 19207
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
imp 19206 19212
imp 19213 89
imp 5327 19214
imp 19202 19215
imp 19187 19216
+ 1222 1
= 19218 1222
imp 19219 89
all 19220
imp 19221 89
= 169 4362
imp 19223 89
all 19224
imp 19225 89
+ 4367 17
= 567 19227
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
imp 19226 19232
imp 19233 89
* 1222 225
s 19235
= 7 19236
imp 19237 89
all 19238
imp 19239 89
* 1 19236
+ 19241 5
= 567 19242
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
imp 19240 19247
imp 19248 89
= 396 19145
imp 19250 89
all 19251
imp 19252 89
+ 19150 18
= 567 19254
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
imp 19253 19259
imp 19260 89
imp 19249 19261
imp 19234 19262
imp 19222 19263
all 19264
imp 1429 18756
all 19266
all 19267
spec 19268 225 2137
spec 19265 5 19269
spec 19217 1 19270
spec 92 734 2137
mp 19182 19271 19272
mp 18772 19273 2137
mp 5298 19274 2137
mp 19102 19177 19275
mp 18127 19087 19276
intro 19277
mp 18601 19014 19278
intro 19279
mp 18604 18660 19280
intro 19281
mp 18658 18659 19282
intro 19283
mp 18648 2137 19284
intro 19285
gen 19286
mp 18625 18635 19287
intro 19288
dne 19289
mp 18623 2137 19290
intro 19291
gen 19292
mp 5054 5061 19293
intro 19294
dne 19295
intro 19296
mp 542 2137 2137
intro 19298
intro 19299
mp 544 2137 19300
intro 19301
dne 19302
mp 542 19297 19303
intro 19304
mp 525 2137 2137
intro 19306
intro 19307
mp 544 2137 19308
intro 19309
dne 19310
mp 525 19305 19311
intro 19312
mp 545 2137 2137
intro 19314
intro 19315
mp 547 2137 19316
intro 19317
dne 19318
mp 545 19313 19319
intro 19320
mp 547 2137 11439
intro 19322
dne 19323
mp 373 19321 19324
intro 19325
mp 548 2137 2137
intro 19327
intro 19328
mp 550 2137 19329
intro 19330
dne 19331
mp 548 19326 19332
intro 19333
mp 550 2137 11455
intro 19335
dne 19336
mp 356 19334 19337
intro 19338
mp 551 19339 2137
mp 18610 2137 19340
intro 19341
gen 19342
mp 553 2137 19343
intro 19344
dne 19345
mp 18599 2137 19346
intro 19347
gen 19348
mp 556 2137 19349
intro 19350
dne 19351
intro 19352
gen 19353
gen 19354
mp 654 18598 19355
intro 19356
imp 301 89
all 19358
+ 975 5
= 19360 17
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
imp 325 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
* 193 5
spec 502 19371 2137
spec 19370 17 19372
imp 333 89
all 19374
imp 19375 89
spec 19374 1 2137
= 19360 225
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
imp 325 19382
imp 19383 89
imp 19384 333
* 901 1
+ 19386 5
= 19387 567
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 3637 19392
imp 19393 89
imp 19394 3646
all 19395
= 294 515
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
imp 283 19401
imp 19402 89
= 515 285
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
imp 283 19408
imp 19409 89
imp 19403 19410
all 19411
all 19412
spec 507 112 2137
spec 19413 17 19414
spec 19396 5 19415
spec 19385 1 19416
mp 301 19417 2137
mp 292 19377 19418
intro 19419
mp 19376 2137 19420
intro 19421
gen 19422
mp 19359 19373 19423
intro 19424
dne 19425
gen 19426
gen 19427
gen 19428
mp 514 19357 19429
intro 19430
mp 283 2137 2137
intro 19432
intro 19433
mp 300 2137 19434
intro 19435
dne 19436
mp 283 2137 19437
mp 298 2137 2137
intro 19439
intro 19440
mp 300 2137 19441
intro 19442
dne 19443
spec 316 1 2137
+ 12859 17
= 19446 42
= 975 313
spec 66 279 2137
spec 19448 1 19449
refl 294
law 19451
subst 19447 293 284 19450 19452
= 1 19446
subst 19454 294 127 2137 19452
subst 1965 294 285 19453 19455
mp 286 19445 19456
intro 19457
mp 318 2137 19458
intro 19459
gen 19460
mp 297 19444 19461
intro 19462
dne 19463
mp 289 19438 19464
intro 19465
intro 19466
gen 19467
gen 19468
gen 19469
gen 19470
mp 508 19431 19471
intro 19472
= 264 168
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
imp 263 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 501 19483
all 19484
= 7 168
imp 19486 89
all 19487
imp 19488 89
+ 16722 5
= 19490 0
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 19489 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
ind 501
+ 58 0
= 19502 0
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
imp 490 19507
imp 19508 89
spec 19498 0 2137
* 193 0
+ 19511 0
= 19512 0
spec 19504 0 2137
* 6 0
+ 19515 0
= 19516 1
mul0 193
law 19518
add0 19511
law 19520
subst 19517 19511 0 19519 19521
mp 19513 19514 19522
intro 19523
mp 19506 17561 19524
intro 19525
mp 19509 19510 19526
intro 19527
mp 19500 19501 19528
+ 234 5
= 19530 246
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
imp 15007 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
mp 495 2137 2137
intro 19541
intro 19542
mp 497 2137 19543
intro 19544
dne 19545
+ 16119 5
= 19547 223
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
imp 15098 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
= 6 246
imp 19558 89
= 3907 223
imp 19560 89
all 19561
imp 19562 89
+ 234 168
= 19564 246
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 19563 19569
imp 19570 89
spec 19555 6 2137
imp 15942 89
= 375 5
imp 19574 89
all 19575
imp 19576 89
imp 19573 19577
imp 3528 19578
spec 210 6 2137
spec 19579 246 19580
mp 12118 19581 2137
mp 19559 19582 2137
mp 19563 2137 19583
+ 251 6
= 19585 168
spec 19566 1 2137
+ 231 168
= 19588 1
s 264
+ 231 17
s 19591
= 19592 193
refl 19590
law 19594
subst 19593 264 17 2137 19595
addS 251 5
law 19597
subst 19589 19590 168 19596 19598
mp 19586 19587 19599
intro 19600
mp 19568 19584 19601
intro 19602
mp 19571 19572 19603
intro 19604
mp 19557 2137 19605
intro 19606
+ 234 0
= 19608 246
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 12978 19613
imp 19614 89
spec 19555 0 2137
spec 490 112 2137
mp 12978 2137 19617
* 246 193
+ 19619 0
= 19620 168
spec 19610 193 2137
* 223 6
+ 19623 0
= 19624 1
+ 251 246
+ 231 223
= 19627 1
+ 64 1
+ 64 168
= 19629 19630
= 1 223
subst 17639 6 246 2137 17869
refl 246
law 19634
subst 19632 246 6 19633 19635
+ 58 6
refl 19637
law 19638
subst 19631 6 246 19636 19639
subst 19628 19585 168 19599 19640
mulS 246 1
law 19642
add0 19619
law 19644
subst 19625 19619 19626 19643 19645
subst 19625 19626 168 19641 19646
mp 19621 19622 19647
intro 19648
mp 19612 19618 19649
intro 19650
mp 19615 19616 19651
intro 19652
mp 19557 2137 19653
intro 19654
mp 19559 19607 19655
intro 19656
dne 19657
mp 19557 2137 19658
intro 19659
gen 19660
mp 494 19546 19661
intro 19662
dne 19663
intro 19664
mp 263 2137 2137
intro 19666
intro 19667
mp 497 2137 19668
intro 19669
dne 19670
mp 263 19665 19671
mp 19540 2137 19672
intro 19673
gen 19674
mp 500 2137 19675
intro 19676
dne 19677
intro 19678
gen 19679
mp 19485 19529 19680
gen 19681
mp 503 19473 19682
intro 19683
imp 97 490
spec 175 0 2137
spec 19685 1 19686
mp 97 19687 14989
gen 19688
mp 491 19684 19689
intro 19690
= 224 5626
imp 19692 89
all 19693
imp 19694 89
+ 9837 127
= 112 19696
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
imp 19695 19701
imp 19702 89
imp 10365 2241
imp 19703 19704
= 169 5632
imp 19706 89
all 19707
imp 19708 89
+ 18731 17
= 127 19710
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
imp 19709 19715
imp 19716 89
= 7 5632
imp 19718 89
all 19719
imp 19720 89
+ 18731 5
= 127 19722
imp 19723 89
all 19724
imp 19725 89
imp 19726 89
imp 19721 19727
imp 19728 89
imp 19729 104
imp 19717 19730
all 19731
spec 337 51 5539
spec 19732 17 19733
spec 19705 51 19734
mp 468 19735 2137
mp 373 19736 2137
intro 19737
mp 468 2137 2137
intro 19739
intro 19740
mp 470 2137 19741
intro 19742
dne 19743
mp 468 19738 19744
intro 19745
mp 456 2137 2137
intro 19747
intro 19748
mp 470 2137 19749
intro 19750
dne 19751
mp 456 19746 19752
intro 19753
mp 471 2137 2137
intro 19755
intro 19756
mp 473 2137 19757
intro 19758
dne 19759
mp 471 19754 19760
intro 19761
mp 473 2137 11439
intro 19763
dne 19764
mp 373 19762 19765
intro 19766
mp 474 2137 2137
intro 19768
intro 19769
mp 476 2137 19770
intro 19771
dne 19772
mp 474 19767 19773
intro 19774
mp 476 2137 11455
intro 19776
dne 19777
mp 356 19775 19778
intro 19779
mp 477 19780 2137
mp 5477 2137 19781
intro 19782
gen 19783
mp 479 2137 19784
intro 19785
dne 19786
mp 5476 2137 19787
intro 19788
gen 19789
mp 482 2137 19790
intro 19791
dne 19792
intro 19793
gen 19794
mp 486 19691 19795
intro 19796
= 5 0
= 17 0
spec 5491 0 5541
mp 431 19800 2137
mp 356 19801 2137
intro 19802
mp 433 2137 5548
intro 19804
dne 19805
mp 431 19803 19806
intro 19807
mp 418 2137 2137
intro 19809
intro 19810
mp 433 2137 19811
intro 19812
dne 19813
mp 418 19808 19814
intro 19815
mp 434 2137 2137
intro 19817
intro 19818
mp 436 2137 19819
intro 19820
dne 19821
mp 434 19816 19822
intro 19823
mp 436 2137 11439
intro 19825
dne 19826
mp 373 19824 19827
intro 19828
mp 437 2137 2137
intro 19830
intro 19831
mp 439 2137 19832
intro 19833
dne 19834
mp 437 19829 19835
intro 19836
mp 439 2137 11455
intro 19838
dne 19839
mp 356 19837 19840
intro 19841
mp 440 19842 2137
mp 19799 2137 19843
intro 19844
gen 19845
mp 442 2137 19846
intro 19847
dne 19848
mp 19798 2137 19849
intro 19850
gen 19851
mp 445 2137 19852
intro 19853
dne 19854
intro 19855
gen 19856
mp 448 19797 19857
intro 19858
+ 975 17
= 19860 225
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
imp 312 19865
imp 19866 89
+ 13030 112
= 19868 567
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
imp 12840 19873
imp 19874 89
+ 13030 5
= 19876 567
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
imp 10668 19881
imp 19882 89
imp 19883 4177
imp 19875 19884
+ 13042 17
= 19886 515
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 12227 19891
imp 19892 89
= 7 12223
imp 19894 89
all 19895
imp 19896 89
+ 13042 5
= 19898 515
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
imp 19897 19903
imp 19904 89
imp 19905 104
imp 19893 19906
all 19907
= 252 655
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
imp 250 19913
imp 19914 89
= 264 655
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
imp 263 19920
imp 19921 89
imp 19922 104
imp 19915 19923
all 19924
all 19925
spec 276 127 2137
spec 19926 278 19927
spec 19908 5 19928
spec 19885 1 19929
imp 10677 19883
+ 13064 5
= 19932 515
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
imp 1022 19937
imp 19938 89
imp 1031 19939
all 19940
= 655 285
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
imp 283 19946
imp 19947 89
= 294 655
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
imp 283 19953
imp 19954 89
imp 19948 19955
all 19956
all 19957
spec 305 127 2137
spec 19958 112 19959
spec 19941 17 19960
spec 19931 5 19961
mp 321 19962 2137
mp 19867 19930 19963
spec 19931 1 19961
mp 333 19965 2137
mp 19384 19964 19966
intro 19967
intro 19968
gen 19969
gen 19970
gen 19971
gen 19972
gen 19973
mp 340 19859 19974
intro 19975
mp 291 2137 19434
intro 19977
dne 19978
mp 283 2137 19979
spec 19862 1 2137
= 19446 1
subst 19982 285 127 12779 19453
mp 295 19981 19983
intro 19984
mp 19864 2137 19985
intro 19986
gen 19987
mp 288 12769 19988
intro 19989
dne 19990
mp 298 19980 19991
intro 19992
intro 19993
gen 19994
gen 19995
gen 19996
gen 19997
mp 306 19976 19998
intro 19999
imp 236 89
all 20001
= 232 19591
= 6798 5655
imp 20004 18181
= 6714 13
= 225 5
imp 20006 20007
all 20008
spec 46 112 2137
spec 20009 17 20010
spec 20005 231 20011
+ 5038 127
= 20013 1
+ 16119 112
+ 5038 112
= 20015 20016
imp 843 4177
imp 121 20018
spec 214 5 2137
spec 20019 1 20020
= 419 226
imp 20022 89
all 20023
imp 20024 89
= 224 568
imp 20026 89
all 20027
imp 20028 89
+ 664 112
= 20030 567
+ 16119 127
= 20032 567
imp 20033 204
imp 20031 20034
imp 20029 20035
= 1370 516
imp 20037 89
all 20038
imp 20039 89
+ 569 127
= 20041 515
* 568 1
+ 20043 225
= 20044 515
imp 20045 204
imp 20042 20046
imp 20040 20047
all 20048
= 2205 725
imp 20050 89
all 20051
imp 20052 89
+ 4675 225
= 20054 655
* 516 1
+ 20056 17
= 20057 655
imp 20058 204
imp 20055 20059
imp 20053 20060
all 20061
all 20062
= 224 599
imp 20064 89
all 20065
imp 20066 89
+ 2854 112
= 20068 558
* 725 1
+ 20070 17
= 20071 558
imp 20072 204
imp 20069 20073
imp 20067 20074
all 20075
all 20076
all 20077
= 232 2244
= 235 2244
imp 20080 204
imp 20079 20081
imp 230 20082
all 20083
all 20084
all 20085
all 20086
spec 244 225 2137
spec 20087 127 20088
spec 20078 17 20089
spec 20063 112 20090
spec 20049 1 20091
spec 20036 5 20092
mp 20025 20093 2137
mp 236 20094 2137
mp 233 20095 2137
mp 108 20021 20096
= 1370 568
imp 20098 89
all 20099
imp 20100 89
= 20013 567
= 20015 567
imp 20103 843
imp 20102 20104
imp 20101 20105
= 2205 516
imp 20107 89
all 20108
imp 20109 89
+ 569 225
= 20111 515
+ 20043 127
= 20113 515
imp 20114 204
imp 20112 20115
imp 20110 20116
all 20117
= 2400 725
imp 20119 89
all 20120
imp 20121 89
+ 4675 567
= 20123 655
imp 20124 20059
imp 20122 20125
all 20126
all 20127
spec 20078 112 20089
spec 20128 17 20129
spec 20118 5 20130
spec 20106 1 20131
mp 230 20132 2137
mp 233 20133 2137
mp 236 20134 2137
mp 204 20097 20135
subst 4215 5 1 20136 4217
subst 1970 1 5 20137 2146
refl 19591
law 20139
subst 20017 5 1 20138 20140
= 1 20030
refl 235
law 20143
subst 20142 235 225 2137 20144
subst 11011 235 19591 20141 20145
subst 20014 225 19591 20146 2137
mp 20003 20012 20147
mp 4858 2137 20148
intro 20149
gen 20150
mp 20002 2137 20151
intro 20152
dne 20153
mp 37 2137 20154
intro 20155
gen 20156
mp 255 2137 20157
intro 20158
dne 20159
intro 20160
mp 268 2137 2137
intro 20162
intro 20163
mp 270 2137 20164
intro 20165
dne 20166
mp 268 20161 20167
intro 20168
mp 270 2137 19668
intro 20170
dne 20171
mp 263 20169 20172
intro 20173
mp 271 20174 2137
intro 20175
mp 256 2137 2137
intro 20177
intro 20178
mp 258 2137 20179
intro 20180
dne 20181
mp 256 20176 20182
intro 20183
mp 250 2137 2137
intro 20185
intro 20186
mp 258 2137 20187
intro 20188
dne 20189
mp 250 20184 20190
intro 20191
mp 259 20192 2137
intro 20193
intro 20194
gen 20195
gen 20196
gen 20197
gen 20198
mp 277 20000 20199
intro 20200
s 20013
+ 20202 1
= 20203 20013
imp 20204 89
all 20205
imp 20206 89
spec 181 232 2137
+ 20030 1
= 20209 20013
imp 20210 89
all 20211
imp 20212 89
= 20203 20030
imp 20214 89
all 20215
imp 20216 89
+ 5380 225
s 20218
+ 20219 1
* 568 17
+ 20221 127
= 20220 20222
imp 20223 89
all 20224
imp 20225 89
+ 20222 1
= 20227 5
imp 20228 89
all 20229
imp 20230 89
= 20220 5
imp 20232 89
all 20233
imp 20234 89
imp 20231 20235
imp 20226 20236
+ 19188 567
s 20238
+ 20239 1
= 20240 17
imp 20241 89
all 20242
imp 20243 89
= 20240 5
imp 20245 89
all 20246
imp 20247 89
imp 108 20248
imp 20244 20249
all 20250
s 232
spec 125 20252 2137
spec 20251 235 20253
spec 20237 232 20254
+ 5038 226
+ 20256 1
= 20257 20030
imp 20258 89
all 20259
imp 20260 89
= 20203 20256
imp 20262 89
all 20263
imp 20264 89
+ 5380 568
= 20220 20266
imp 20267 89
all 20268
imp 20269 89
+ 20266 1
= 20271 5
imp 20272 89
all 20273
imp 20274 89
imp 20275 20235
imp 20270 20276
spec 20251 19627 20253
spec 20277 235 20278
+ 5038 223
+ 20280 1
= 20281 20256
imp 20282 89
all 20283
imp 20284 89
= 20203 20280
imp 20286 89
all 20287
imp 20288 89
+ 5380 226
= 20220 20290
imp 20291 89
all 20292
imp 20293 89
+ 20290 1
= 20295 5
imp 20296 89
all 20297
imp 20298 89
imp 20299 20235
imp 20294 20300
+ 231 246
spec 20251 20302 20253
spec 20301 19627 20303
= 20252 20302
= 20202 1
imp 20306 20235
spec 110 20252 2137
spec 20307 20302 20308
= 1 20280
addS 231 112
law 20311
refl 20302
law 20313
subst 20310 20302 20252 20312 20314
mp 20305 20309 20315
mp 20289 20304 20316
+ 5038 1
= 20318 5038
imp 20319 89
all 20320
imp 20321 89
+ 5380 1
= 20323 5380
imp 20324 89
all 20325
imp 20326 89
+ 5380 5
= 20295 20328
imp 20329 89
all 20330
imp 20331 89
imp 10834 20332
imp 20327 20333
+ 19188 1
= 20335 19188
imp 20336 89
all 20337
imp 20338 89
+ 19188 17
+ 20340 1
+ 19188 5
= 20341 20342
imp 20343 89
all 20344
imp 20345 89
imp 108 20346
imp 20339 20347
all 20348
+ 4361 1
= 20350 112
imp 20351 89
all 20352
imp 20353 89
+ 4361 17
+ 20355 1
= 20356 135
imp 20357 89
all 20358
imp 20359 89
imp 108 20360
imp 20354 20361
all 20362
all 20363
spec 144 231 2137
spec 20364 231 20365
spec 20349 246 20366
spec 20334 223 20367
spec 92 231 2137
mp 20322 20368 20369
mp 230 20370 2137
mp 20285 20317 20371
mp 20265 20279 20372
+ 664 1
= 20374 20030
imp 20375 89
all 20376
imp 20377 89
= 20257 664
imp 20379 89
all 20380
imp 20381 89
= 20271 20221
imp 20383 89
all 20384
imp 20385 89
+ 20221 1
= 20387 5
imp 20388 89
all 20389
imp 20390 89
imp 20391 20275
imp 20386 20392
+ 19188 516
+ 20394 1
= 20395 17
imp 20396 89
all 20397
imp 20398 89
= 20395 5
imp 20400 89
all 20401
imp 20402 89
imp 108 20403
imp 20399 20404
all 20405
spec 125 19627 2137
spec 20406 234 20407
spec 20393 235 20408
* 226 168
+ 20410 1
= 20411 664
imp 20412 89
all 20413
imp 20414 89
= 20257 20410
imp 20416 89
all 20417
imp 20418 89
* 568 246
= 20271 20420
imp 20421 89
all 20422
imp 20423 89
+ 20420 1
= 20425 5
imp 20426 89
all 20427
imp 20428 89
imp 20429 20275
imp 20424 20430
spec 20406 19623 20407
spec 20431 234 20432
= 19627 19623
= 20256 1
imp 20435 20275
spec 110 19627 2137
spec 20436 19623 20437
= 1 20410
mulS 223 5
law 20440
refl 19623
law 20442
subst 20439 19623 19627 20441 20443
mp 20434 20438 20444
mp 20419 20433 20445
= 20425 569
imp 20447 89
all 20448
imp 20449 89
imp 3528 20450
imp 5379 20451
= 2400 516
imp 20453 89
all 20454
imp 20455 89
* 516 17
+ 20457 1
= 20458 4675
imp 20459 89
all 20460
imp 20461 89
imp 108 20462
imp 20456 20463
all 20464
= 2439 112
imp 20466 89
all 20467
imp 20468 89
* 725 17
+ 20470 1
= 20471 148
imp 20472 89
all 20473
imp 20474 89
imp 108 20475
imp 20469 20476
all 20477
all 20478
spec 157 223 2137
spec 20479 223 20480
spec 20465 6 20481
spec 20452 1 20482
mp 5375 20483 5413
mp 186 20484 2137
mp 20415 20446 20485
mp 20382 20409 20486
= 235 235
spec 20376 17 2137
mp 20488 20489 20144
intro 20490
mp 20378 20487 20491
mp 20261 20373 20492
mp 20217 20255 20493
= 235 232
= 20030 1
imp 20496 20231
spec 110 235 2137
spec 20497 232 20498
= 1 20013
refl 232
law 20501
subst 20500 232 225 2137 20502
subst 20496 225 232 20503 2137
mp 20495 20499 20504
mp 20213 20494 20505
mp 20207 20208 20506
intro 20507
imp 204 89
spec 221 1 2137
spec 220 5 20510
mp 20509 20511 2137
mp 186 20508 20512
intro 20513
dne 20514
intro 20515
intro 20516
intro 20517
gen 20518
gen 20519
gen 20520
gen 20521
gen 20522
gen 20523
mp 245 20201 20524
intro 20525
imp 1970 89
spec 209 5 15220
imp 851 843
spec 206 5 2137
spec 20529 1 20530
mp 200 20531 2137
mp 204 20528 20532
spec 17769 1 17770
subst 1970 1 5 2137 2146
mp 104 20534 20535
mp 108 2137 20536
intro 20537
mp 20527 20533 20538
intro 20539
gen 20540
gen 20541
mp 222 20526 20542
intro 20543
spec 3541 1 3542
spec 14983 5 20545
spec 4180 1 4181
mp 108 20547 2137
mp 187 20548 2137
mp 186 20546 20549
mp 204 20550 2137
mp 3515 3516 20551
intro 20552
dne 20553
intro 20554
intro 20555
gen 20556
gen 20557
mp 215 20544 20558
intro 20559
mp 192 17499 2137
= 224 112
imp 20562 89
all 20563
imp 20564 89
spec 20563 1 2137
+ 223 5
= 20567 1
= 1 133
refl 135
law 20570
subst 20569 135 17 2137 20571
subst 2150 17 135 20572 2342
= 20567 128
+ 51 5655
+ 112 193
+ 127 6
= 1 20577
= 20577 1
+ 127 2713
= 20580 1
+ 51 5665
= 20582 341
spec 6799 1 6800
refl 5641
law 20585
subst 20583 113 5655 20584 20586
spec 7733 1 7739
subst 20581 5641 20575 20587 20588
= 20577 128
refl 20576
law 20591
subst 20590 193 341 15991 20592
subst 20579 5640 20575 20589 20593
subst 20578 20576 20575 20594 20592
+ 7792 1
+ 6709 5
= 20597 1
+ 6709 1
= 20599 7732
spec 6315 112 6316
spec 20600 1 20601
subst 20598 5641 20575 20587 20602
= 20567 13
refl 419
law 20605
subst 20604 246 7792 7833 20606
subst 20568 20596 20575 20603 20607
subst 20568 20575 20576 20595 20608
subst 20574 193 5 16739 20609
subst 20568 135 17 20573 20610
mp 14978 20566 20611
intro 20612
mp 20565 2137 20613
intro 20614
gen 20615
mp 196 20561 20616
intro 20617
dne 20618
mp 14981 2137 20619
intro 20620
= 112 113
= 1 7819
refl 15949
law 20624
subst 20623 15949 17 16358 20625
subst 20622 0 1 17506 20626
subst 2241 25 5 2137 20627
mp 37 2137 20628
intro 20629
dne 20630
mp 14981 2137 20631
intro 20632
mp 192 20621 20633
intro 20634
dne 20635
mp 14981 2137 20636
intro 20637
gen 20638
mp 107 2137 20639
intro 20640
dne 20641
intro 20642
intro 20643
gen 20644
gen 20645
mp 211 20560 20646
intro 20647
imp 186 89
= 8 168
imp 20650 89
all 20651
imp 20652 89
imp 20649 20653
all 20654
imp 206 20655
all 20656
imp 97 89
imp 20658 17534
all 20659
ind 206
mp 97 2137 14989
intro 20662
dne 20663
intro 20664
gen 20665
mp 20660 20661 20666
= 25 246
imp 20668 89
all 20669
imp 20670 89
spec 175 1 2137
spec 174 17 20672
imp 17596 888
spec 20674 1 2137
imp 1064 10904
spec 175 17 2137
spec 20676 1 20677
mp 121 20678 2137
subst 3538 193 5 16739 20679
mp 14981 2137 20680
intro 20681
mp 851 20675 20682
mp 843 20673 20683
subst 17592 193 5 16739 20684
mp 20671 2137 20685
intro 20686
gen 20687
mp 196 20561 20688
intro 20689
dne 20690
mp 20653 2137 20691
intro 20692
spec 97 6 2137
subst 17517 0 1 17506 20694
mp 20653 2137 20695
intro 20696
mp 192 20693 20697
intro 20698
dne 20699
intro 20700
gen 20701
intro 20702
gen 20703
mp 20657 20667 20704
mp 207 20648 20705
intro 20706
= 193 0
imp 20708 89
= 6 193
imp 20710 89
all 20711
imp 20712 89
imp 20709 20713
imp 198 20714
all 20715
= 0 0
imp 20717 89
= 0 193
imp 20719 89
all 20720
imp 20721 89
imp 20718 20722
ind 198
refl 0
law 20725
mp 20717 2137 20726
intro 20727
dne 20728
intro 20729
mp 20723 20724 20730
= 193 193
spec 20711 1 2137
refl 193
law 20734
mp 20732 20733 20735
intro 20736
intro 20737
intro 20738
gen 20739
mp 20716 20731 20740
mp 199 20707 20741
intro 20742
mp 186 20546 2137
spec 110 1 2137
spec 109 5 20745
subst 4215 5 1 2137 4217
mp 1970 20746 20747
mp 204 20744 20748
mp 3515 3516 20749
intro 20750
intro 20751
gen 20752
gen 20753
mp 190 20743 20754
intro 20755
nz 1
law 20757
+ 5 193
= 20759 15947
+ 1 6
= 20761 3475
= 6 0
imp 20762 20763
+ 1 168
= 20765 13
= 168 5
imp 20766 20767
all 20768
spec 46 193 2137
spec 20769 0 20770
spec 20764 5 20771
+ 17 6
= 20773 1
= 1 15949
refl 15947
law 20776
subst 20775 15947 5 15953 20777
subst 15927 5 15947 20778 2137
+ 17 2713
= 20780 1
+ 17 341
= 20782 15936
spec 13662 51 13663
spec 20783 1 20784
subst 20781 6313 15924 15934 20785
= 20773 25
refl 20759
law 20788
subst 20787 193 341 15991 20789
subst 20774 14837 15924 20786 20790
subst 20774 15924 7 15968 20791
subst 20774 7 15947 20779 20792
mp 20760 20772 20793
mp 20708 20758 20794
mp 89 2137 20795
intro 20796
gen 20797
mp 179 2137 20798
intro 20799
dne 20800
intro 20801
gen 20802
mp 182 20756 20803
intro 20804
spec 17879 1 2137
+ 246 5
= 20807 193
= 1 135
refl 25
law 20810
subst 20809 25 5 2137 20811
subst 4215 5 25 20812 4217
= 20807 1
+ 51 42
s 25
= 1 9924
= 9924 1
+ 42 51
+ 7397 51
= 20820 1
+ 1 5638
spec 14838 17 14840
+ 1 5650
+ 5 5652
= 20825 8
refl 20824
law 20827
subst 20826 5650 5638 5658 20828
+ 7397 1
= 20830 8214
spec 22 17 13398
spec 20831 51 20832
subst 20821 20824 20822 20829 20833
subst 20821 20822 20815 20823 20834
s 42
= 1 20820
+ 42 0
s 20838
+ 7397 0
s 20840
= 20841 193
add0 42
law 20843
refl 20839
law 20845
subst 20842 20838 42 20844 20846
addS 42 0
law 20848
subst 20821 20839 20836 20847 20849
refl 20819
law 20851
subst 20837 20819 20836 20850 20852
= 9924 193
spec 5656 1 5657
refl 20816
law 20856
subst 20854 25 42 20855 20857
subst 20818 20836 20819 20853 20858
subst 20818 20819 20815 20835 20859
subst 20817 20816 20815 20860 20857
+ 7792 5
= 20862 1
+ 51 135
= 20864 341
refl 15936
law 20866
subst 20865 25 42 20855 20867
= 20596 5641
spec 6315 17 6316
spec 20869 1 20870
subst 20863 15936 20815 20868 20871
= 20807 13
refl 169
law 20874
subst 20873 168 5638 16368 20875
subst 20814 15935 20815 20872 20876
subst 20814 20815 20816 20861 20877
subst 20808 25 5 20813 20878
mp 170 20806 20879
intro 20880
mp 17881 2137 20881
intro 20882
gen 20883
mp 107 2137 20884
intro 20885
dne 20886
intro 20887
gen 20888
gen 20889
mp 176 20805 20890
intro 20891
spec 130 1 2137
+ 113 5
= 20894 18
= 5666 113
= 5665 112
imp 20896 20897
= 11620 8
= 11619 5
imp 20899 20900
all 20901
spec 40 113 2137
spec 20902 17 20903
spec 20898 5 20904
+ 5665 17
= 20906 1
+ 1 7397
+ 133 5
= 1 20909
= 20909 1
+ 17 127
+ 20912 5
= 20913 1
+ 5 5655
spec 32 112 13678
+ 17 5665
= 20917 25
refl 8214
law 20919
subst 20918 113 5655 20584 20920
+ 20912 1
+ 17 128
= 20922 20923
spec 13362 112 13363
spec 20924 1 20925
subst 20914 8214 20915 20921 20926
subst 20914 20915 20908 20916 20927
= 20909 13
spec 6799 5 6800
refl 159
law 20931
subst 20929 135 7397 20930 20932
subst 20911 20830 20908 20928 20933
subst 20910 159 20908 20934 20932
+ 5655 5
+ 5 127
+ 20937 17
= 20938 1
+ 1 135
+ 5 133
= 20941 8
refl 20940
law 20943
subst 20942 135 7397 20930 20944
+ 20937 1
= 20946 5644
spec 22 112 13398
spec 20947 5 20948
subst 20939 20940 20908 20945 20949
= 20906 42
refl 20894
law 20952
subst 20951 113 5655 20584 20953
subst 20907 20936 20908 20950 20954
subst 20907 20908 159 20935 20955
subst 20907 159 18 2137 20956
mp 20895 20905 20957
mp 114 20893 20958
intro 20959
mp 132 2137 20960
intro 20961
gen 20962
mp 162 2137 20963
intro 20964
dne 20965
intro 20966
gen 20967
gen 20968
gen 20969
mp 167 20892 20970
intro 20971
+ 3001 1
= 20973 146
imp 20974 89
all 20975
imp 20976 89
+ 5958 1
= 20978 3001
imp 20979 89
all 20980
imp 20981 89
+ 3430 6638
+ 3001 20983
= 20984 146
spec 20980 20983 2137
+ 3691 64
+ 5958 20987
= 20988 1802
= 1 13252
refl 980
law 20991
subst 20990 980 127 2137 20992
subst 12776 127 980 20993 12778
* 13252 5
+ 3691 20995
+ 5958 20996
* 13252 1
= 20997 20998
= 1 5665
refl 113
law 21001
subst 21000 113 17 2137 21002
subst 2150 17 113 21003 2342
= 20997 1
+ 3430 1845
+ 4702 21006
+ 64 21007
* 980 113
* 13252 5665
= 1 21010
= 21010 1
+ 5 225
* 21013 5655
+ 17 567
* 21015 20937
= 21016 1
+ 64 3430
+ 4702 1845
+ 21018 21019
+ 14044 3691
+ 1697 2768
+ 21021 21022
= 21023 1
+ 3430 21019
+ 64 21025
+ 3691 21022
+ 14044 21027
= 21028 14060
+ 3691 7966
+ 1697 15374
= 21030 21031
spec 16411 4702 16412
spec 21032 1845 21033
refl 21026
law 21035
subst 21029 21025 21007 21034 21036
+ 21021 1
+ 14044 15374
= 21038 21039
spec 14169 3430 14170
spec 21040 21019 21041
subst 21024 21026 21008 21037 21042
* 5 5655
* 225 5655
+ 21044 21045
* 17 20937
* 567 20937
+ 21047 21048
= 21049 1
+ 21018 21045
+ 21021 21048
= 21052 21038
= 21048 1
+ 7395 3001
+ 7937 5958
= 21056 1
+ 4702 3001
+ 1697 5958
= 21059 7966
spec 8084 112 8085
refl 21058
law 21062
subst 21060 3001 1845 21061 21063
+ 1 5958
= 21056 21065
refl 21055
law 21067
subst 21066 7395 4702 8103 21068
subst 21057 21058 21019 21064 21069
spec 8073 112 8251
subst 21054 21055 21019 21070 21071
refl 21051
law 21073
subst 21053 21045 21019 21072 21074
+ 1 21048
= 21049 21076
= 21047 1
+ 59 3430
+ 69 3691
= 21080 16236
refl 21079
law 21082
subst 21081 59 64 15430 21083
spec 13464 1 13465
spec 72 112 21085
subst 21078 21079 21018 21084 21086
refl 21046
law 21088
subst 21077 21044 21018 21087 21089
subst 21050 21051 21020 21075 21090
* 21015 1
+ 70 7934
= 21092 21093
* 135 1
+ 817 59
= 21095 21096
all 21097
spec 80 5 2137
spec 21098 225 21099
spec 21094 5655 21100
subst 21017 21046 21020 21091 21101
subst 21017 21020 21008 21043 21102
* 21013 113
* 21015 5665
= 21105 21092
refl 21104
law 21107
subst 21106 113 5655 20584 21108
* 1 5665
= 21010 21110
spec 2650 5 2651
refl 21009
law 21113
subst 21111 980 21013 21112 21114
subst 21012 21104 21014 21109 21115
subst 21012 21014 21008 21103 21116
subst 21011 21009 21008 21117 21114
+ 4702 3430
+ 64 21119
+ 1845 21120
+ 1697 3691
+ 14044 21122
+ 2768 21123
= 21124 1
+ 1845 21119
+ 64 21126
+ 2768 21122
+ 14044 21128
= 21129 14060
= 21128 1
+ 1845 3430
+ 4702 21132
+ 2768 3691
+ 1697 21134
= 21135 7966
+ 1 2768
= 7988 21137
spec 15 1845 2137
spec 21138 3430 21139
refl 21133
law 21141
subst 21136 21132 21006 21140 21142
+ 2768 7966
+ 1697 7988
= 21144 21145
+ 3607 8
+ 3607 1
+ 5 21148
= 21147 21149
all 21150
spec 34 1845 2137
spec 21151 4702 21152
spec 21146 3430 21153
subst 21131 21133 21007 21143 21154
refl 21127
law 21156
subst 21130 21126 21007 21155 21157
+ 2768 14060
+ 14044 7988
= 21159 21160
spec 21151 64 21152
spec 21161 21119 21162
subst 21125 21127 21008 21158 21163
* 980 1
+ 3430 21165
+ 1845 21166
+ 2768 20996
= 21168 7988
= 20996 1
+ 64 4702
+ 3430 21171
+ 14044 1697
+ 3691 21173
= 21174 1
+ 3430 4702
+ 64 21176
+ 3691 1697
+ 14044 21178
= 21179 14060
spec 16237 4702 16238
refl 21177
law 21182
subst 21180 21176 21119 21181 21183
+ 3691 14060
= 21185 21039
spec 16411 64 16412
spec 21186 4702 21187
subst 21175 21177 21120 21184 21188
= 20996 15374
= 20995 1
* 21013 1
* 21015 5
= 21193 1
+ 59 7395
+ 69 7937
= 21196 1
+ 64 7395
+ 14044 7937
= 21199 14060
refl 21198
law 21201
subst 21200 7395 4702 8103 21202
= 21196 13887
refl 21195
law 21205
subst 21204 59 64 15430 21206
subst 21197 21198 21171 21203 21207
spec 21094 1 21100
subst 21194 21195 21171 21208 21209
= 20995 64
refl 21165
law 21212
subst 21211 980 21013 21112 21213
subst 21191 21192 21171 21210 21214
refl 21166
law 21216
subst 21190 21165 21171 21215 21217
subst 21170 21172 21120 21189 21218
refl 21167
law 21220
subst 21169 21166 21120 21219 21221
+ 1 20996
= 20997 21223
+ 3001 21166
refl 21225
law 21226
subst 21224 3001 1845 21061 21227
subst 21005 21167 21121 21222 21228
subst 21005 21121 21008 21164 21229
subst 21005 21008 21009 21118 21230
subst 20999 113 17 21004 21231
subst 20989 980 127 20994 21232
mp 20985 20986 21233
intro 21234
mp 20982 2137 21235
intro 21236
gen 21237
mp 116 2137 21238
intro 21239
dne 21240
mp 20977 2137 21241
intro 21242
gen 21243
mp 131 2137 21244
intro 21245
dne 21246
intro 21247
intro 21248
gen 21249
gen 21250
gen 21251
gen 21252
mp 158 20972 21253
intro 21254
+ 3002 1
= 21256 133
imp 21257 89
all 21258
imp 21259 89
+ 567 127
+ 21261 1
= 21262 3002
imp 21263 89
all 21264
imp 21265 89
+ 3002 8
= 21267 133
spec 21264 8 2137
+ 21261 18
= 21270 5655
+ 13252 1
= 21270 21272
= 21270 1
+ 5 7307
+ 1 21275
+ 980 113
+ 13252 5665
= 1 21278
= 21278 1
+ 21013 5655
+ 21015 20937
= 21282 1
+ 1 7307
+ 5 21284
spec 32 7307 13678
+ 225 5655
+ 5 21287
+ 567 20937
+ 17 21289
= 21290 25
= 21289 1
+ 1 3002
+ 5 21261
= 21294 8
spec 2650 112 2651
refl 21293
law 21297
subst 21295 3002 7307 21296 21298
+ 567 8
+ 5 2633
= 21300 21301
spec 2640 1 2641
spec 21302 112 21303
subst 21292 21293 21284 21299 21304
refl 21288
law 21306
subst 21291 21287 21284 21305 21307
+ 21015 1
+ 17 2633
= 21309 21310
spec 13362 225 13363
spec 21311 5655 21312
subst 21283 21288 21285 21308 21313
subst 21283 21285 21276 21286 21314
+ 21013 113
+ 21015 5665
= 21317 21309
refl 21316
law 21319
subst 21318 113 5655 20584 21320
+ 1 5665
= 21278 21322
refl 21277
law 21324
subst 21323 980 21013 21112 21325
subst 21280 21316 21281 21321 21326
subst 21280 21281 21276 21315 21327
subst 21279 21277 21276 21328 21325
+ 7307 13
+ 2769 10938
= 21331 1
+ 1 21013
+ 112 21333
+ 5 21015
+ 127 21335
= 21336 1
+ 112 21013
+ 1 21338
+ 127 21015
+ 5 21340
= 21341 8
+ 127 25
= 21343 20923
spec 7737 5 7738
spec 21344 225 21345
refl 21339
law 21347
subst 21342 21338 21275 21346 21348
spec 5645 21013 13822
subst 21337 21339 21276 21349 21350
+ 225 13
+ 112 21352
+ 567 10938
+ 127 21354
= 21355 128
= 21354 1
+ 1 980
+ 5 13252
= 21359 8
refl 21358
law 21361
subst 21360 980 21013 21112 21362
spec 21302 5 21303
subst 21357 21358 21333 21363 21364
refl 21353
law 21366
subst 21356 21352 21333 21365 21367
+ 2769 1
+ 127 2633
= 21369 21370
spec 7757 225 7758
spec 21371 13 21372
subst 21332 21353 21334 21368 21373
subst 21332 21334 21276 21351 21374
+ 7307 8
+ 2769 18
= 21377 21369
refl 21376
law 21379
subst 21378 8 13 13622 21380
+ 1 18
= 21270 21382
refl 21267
law 21384
subst 21383 3002 7307 21296 21385
subst 21274 21376 21330 21381 21386
subst 21274 21330 21276 21375 21387
subst 21274 21276 21277 21329 21388
subst 21273 113 17 21004 21389
subst 21271 980 127 20994 21390
mp 21268 21269 21391
intro 21392
mp 21266 2137 21393
intro 21394
gen 21395
mp 116 2137 21396
intro 21397
dne 21398
mp 21260 2137 21399
intro 21400
gen 21401
mp 131 2137 21402
intro 21403
dne 21404
intro 21405
intro 21406
gen 21407
gen 21408
gen 21409
gen 21410
mp 145 21255 21411
intro 21412
= 5643 17
spec 17792 8 2137
+ 225 18
= 21416 1
= 21416 13
= 1 11619
subst 21419 5665 112 2137 11748
subst 15176 112 5665 21420 18420
+ 1 20937
+ 11619 5
= 1 21423
= 21423 1
+ 11923 5
= 21426 1
+ 5 6798
spec 32 127 13678
+ 17 980
= 21430 25
spec 6715 1 6716
refl 5644
law 21433
subst 21431 128 6798 21432 21434
+ 11923 1
+ 17 6713
= 21436 21437
spec 13362 127 13363
spec 21438 1 21439
subst 21427 5644 21428 21435 21440
subst 21427 21428 21422 21429 21441
= 21423 13
spec 6715 5 6716
refl 5666
law 21445
subst 21443 5665 20937 21444 21446
subst 21425 20946 21422 21442 21447
subst 21424 5666 21422 21448 21446
+ 127 13
+ 225 10938
= 21451 1
+ 5 11619
= 21453 8
refl 21322
law 21455
subst 21454 5665 20937 21444 21456
all 21302
spec 34 127 2137
spec 21458 1 21459
spec 7736 5 21460
subst 21452 21322 21422 21457 21461
= 21416 6713
refl 5643
law 21464
subst 21463 8 13 13622 21465
subst 21417 21450 21422 21462 21466
subst 21417 21422 5666 21449 21467
subst 21418 5665 112 21421 21468
subst 21417 113 17 21004 21469
mp 21414 21415 21470
intro 21471
mp 17794 2137 21472
intro 21473
gen 21474
mp 116 2137 21475
intro 21476
dne 21477
mp 12922 2137 21478
intro 21479
gen 21480
mp 116 2137 21481
intro 21482
dne 21483
intro 21484
intro 21485
gen 21486
gen 21487
gen 21488
mp 126 21413 21489
intro 21490
= 15947 1
spec 106 0 2137
= 15949 1
subst 21494 5 1 2137 15953
mp 21492 21493 21495
intro 21496
intro 21497
gen 21498
gen 21499
mp 111 21491 21500
intro 21501
= 2750 193
spec 100 51 2137
= 1 6
subst 21505 193 341 15991 20735
subst 15977 341 193 21506 15975
mp 21503 21504 21507
intro 21508
gen 21509
mp 103 21502 21510
intro 21511
spec 95 1 2137
spec 3 1 2137
mp 3 21513 21514
intro 21515
gen 21516
mp 98 21512 21517
intro 21518
= 3475 1
spec 90 0 2137
mp 21520 21521 15981
intro 21522
gen 21523
mp 93 21519 21524
intro 21525
* 69 193
* 5 193
* 17 21528
= 21527 21529
imp 84 21530
all 21531
* 59 0
* 1 0
* 5 21534
= 21533 21535
ind 84
* 69 0
= 21538 1
* 5 0
* 17 0
= 21541 70
= 1 21540
mul0 1
law 21544
refl 21534
law 21546
subst 21543 21534 0 21545 21547
refl 21540
law 21549
subst 21542 0 21534 21548 21550
= 1 21541
mul0 5
law 21553
subst 21552 21540 0 21554 21550
subst 17500 21540 21535 21551 21555
mul0 59
law 21557
subst 21539 0 21535 21556 21558
mp 21536 21537 21559
* 873 6
= 21561 1
+ 82 69
* 873 5
+ 21564 873
= 21565 1
+ 83 69
+ 16661 873
= 21568 1
+ 59 5
* 17 21570
+ 69 17
* 112 21572
= 21573 817
* 17 6
= 1 21575
mulS 5 1
law 21577
refl 21528
law 21579
subst 21576 21528 21570 21578 21580
refl 21571
law 21582
subst 21574 21570 21528 21581 21583
= 1 21573
+ 69 1
* 112 21586
+ 16661 817
= 21587 21588
spec 14233 59 14234
spec 21589 5 21590
subst 21585 21571 21567 21591 21583
subst 21569 21571 21529 21584 21592
= 21565 15729
refl 21563
law 21595
subst 21594 82 83 2137 21596
subst 21566 21567 21529 21593 21597
mulS 69 1
law 21599
subst 21562 21563 21529 21598 21600
intro 21601
gen 21602
mp 21532 21560 21603
gen 21604
gen 21605
mp 87 21526 21606
intro 21607
* 6780 5
= 21609 1
* 1 18
* 5 6780
= 21612 1
+ 15342 64
+ 3430 14044
= 21615 1
+ 70 64
+ 148 14044
+ 148 1
= 21618 21619
spec 66 1 2137
spec 65 5 21621
refl 21617
law 21623
subst 21620 64 59 21622 21624
+ 1 14044
= 21615 21626
spec 65 17 21621
refl 21614
law 21629
subst 21627 15342 70 21628 21630
subst 21616 21617 77 21625 21631
* 5 113
+ 3430 59
= 21633 21634
spec 73 17 13501
spec 21635 5 21636
subst 21613 21614 77 21632 21637
* 6780 1
* 1 6780
= 21639 21640
spec 66 18 2137
spec 21641 1 21642
subst 21610 21611 77 21638 21643
gen 21644
gen 21645
gen 21646
mp 81 21608 21647
intro 21648
* 17 20759
* 17 193
+ 69 21651
= 21650 21652
imp 72 21653
all 21654
* 5 3475
+ 59 21540
= 21656 21657
ind 72
* 17 15947
= 21660 1
= 69 1
+ 59 0
+ 69 0
= 21664 21586
refl 21663
law 21666
subst 21665 0 21540 21555 21667
= 1 21664
add0 59
law 21670
subst 21669 21663 59 21671 21667
subst 21662 21663 21657 21668 21672
= 21660 70
refl 21656
law 21675
subst 21674 3475 1 15981 21676
subst 21661 59 21657 21673 21677
mp 21658 21659 21678
* 112 20773
= 21680 1
* 17 9
* 112 395
= 21683 1
+ 68 17
+ 6783 112
= 21686 1
+ 71 17
+ 873 148
+ 21689 112
= 21690 1
+ 70 17
+ 69 21692
+ 148 112
+ 873 21694
+ 873 1
= 21695 21696
* 112 6
= 1 21698
mulS 17 1
law 21700
refl 21651
law 21702
subst 21699 21651 21692 21701 21703
refl 21693
law 21705
subst 21697 21692 21651 21704 21706
+ 21689 1
+ 873 21619
= 21708 21709
+ 1637 5
+ 21711 1
+ 1637 8
= 21712 21713
all 21714
spec 23 69 2137
spec 21715 70 21716
spec 21710 17 21717
subst 21691 21693 21652 21707 21718
= 21686 5655
refl 21685
law 21721
subst 21720 68 71 2137 21722
subst 21687 21688 21652 21719 21723
mulS 17 8
law 21725
subst 21684 21685 21652 21724 21726
= 21680 817
addS 5 1
law 21729
refl 21650
law 21731
subst 21728 20759 9 21730 21732
subst 21681 21682 21652 21727 21733
intro 21734
gen 21735
mp 21655 21679 21736
gen 21737
gen 21738
mp 75 21649 21739
intro 21740
= 21528 19371
imp 65 21742
all 21743
= 21534 48
ind 65
= 21540 1
* 0 5
= 1 21748
spec 49 1 2137
refl 48
law 21751
subst 21749 48 0 21750 21752
subst 21747 0 48 21753 21545
mp 21745 21746 21754
= 21575 1
= 21572 1
+ 64 5
* 6 17
= 1 21759
spec 62 1 2137
spec 61 5 21761
refl 19371
law 21763
subst 21760 19371 21758 21762 21764
= 21572 42
refl 21570
law 21767
subst 21766 59 64 2137 21768
subst 21757 21758 19371 21765 21769
subst 21756 21570 19371 21770 21578
intro 21771
gen 21772
mp 21744 21755 21773
gen 21774
mp 67 21741 21775
intro 21776
* 6 193
+ 21528 193
= 21778 21779
imp 61 21780
all 21781
+ 21534 0
= 19511 21783
ind 61
= 19515 1
+ 21540 0
= 1 21787
add0 21534
law 21789
refl 21783
law 21791
subst 21788 21783 21534 21790 21792
subst 17500 21534 21783 21793 21548
subst 21786 0 21783 21794 19519
mp 21784 21785 21795
* 168 6
= 21797 1
+ 16201 168
= 21799 1
+ 60 6
+ 69 5
+ 21802 168
= 21803 1
+ 60 5
s 21805
+ 21802 17
s 21807
= 21808 1
+ 21570 1
s 21810
+ 21572 5
s 21812
= 21813 1
+ 21570 193
+ 21572 6
= 21816 20761
refl 21815
law 21818
subst 21817 21570 21528 21581 21819
= 1 21816
addS 21570 1
law 21822
subst 21821 21815 21811 21823 21819
subst 21814 21815 21779 21820 21824
= 21808 193
+ 21802 1
+ 21586 5
= 21827 21828
+ 963 1
+ 21696 5
= 21830 21831
all 21832
spec 29 59 2137
spec 21833 1 21834
spec 21829 5 21835
refl 21806
law 21837
subst 21826 21805 21810 21836 21838
subst 21809 21811 21779 21825 21839
addS 60 5
law 21841
subst 21804 21806 21779 21840 21842
= 21799 20765
subst 21844 58 60 2137 19639
subst 21800 21801 21779 21843 21845
mulS 6 1
law 21847
subst 21798 19637 21779 21846 21848
intro 21849
gen 21850
mp 21782 21796 21851
gen 21852
mp 63 21777 21853
intro 21854
* 51 193
= 21856 193
imp 56 21857
all 21858
* 51 0
= 21860 0
ind 56
mul0 51
law 21863
mp 21861 21862 21864
* 51 6
= 21866 1
+ 55 51
+ 342 51
= 21869 1
+ 55 0
s 21871
+ 342 0
s 21873
= 21874 1
s 55
= 343 193
refl 21876
law 21878
subst 21877 55 1 2137 21879
= 21874 193
add0 55
law 21882
refl 21872
law 21884
subst 21881 21871 55 21883 21885
subst 21875 21876 193 21880 21886
addS 55 0
law 21888
subst 21870 21872 193 21887 21889
mulS 51 1
law 21891
subst 21867 21868 193 21890 21892
intro 21893
gen 21894
mp 21859 21865 21895
mp 57 21855 21896
intro 21897
= 13448 1
+ 21534 1
+ 21540 5
= 21901 1
= 21901 13
refl 21900
law 21904
subst 21903 21534 0 21545 21905
subst 21902 2 1 21514 21906
mulS 1 0
law 21908
subst 21899 21900 1 21907 21909
gen 21910
mp 54 21898 21911
intro 21912
* 0 193
= 21914 0
imp 49 21915
all 21916
* 0 0
= 21918 0
ind 49
mul0 0
law 21921
mp 21919 21920 21922
* 0 6
= 21924 1
+ 48 0
+ 21748 0
= 21927 1
add0 48
law 21929
subst 21928 48 0 2137 21930
mulS 0 1
law 21932
subst 21925 21926 0 21931 21933
intro 21934
gen 21935
mp 21917 21923 21936
mp 50 21913 21937
intro 21938
= 113 25
imp 21940 4858
= 128 8
= 127 5
imp 21942 21943
all 21944
spec 40 17 2137
spec 21945 5 21946
spec 21941 1 21947
= 135 1
= 7397 1
spec 14 5 15974
subst 21950 13 8 21951 2137
subst 21949 42 8 21952 20855
mp 36 21948 21953
intro 21954
gen 21955
gen 21956
gen 21957
mp 47 21939 21958
intro 21959
+ 17 193
= 21961 20759
imp 21962 37
imp 38 21963
all 21964
= 15947 3475
imp 21966 104
ind 38
subst 21494 3475 1 15981 2137
subst 4177 15947 1 21969 20778
intro 21970
mp 21967 21968 21971
= 20816 9
inj 25 8
law 21974
+ 112 6
= 21976 1
subst 21977 20759 9 21730 2137
= 1 21976
addS 17 1
law 21980
refl 21961
law 21982
subst 21979 21961 20816 21981 21983
subst 20818 21961 9 21978 21984
mp 21973 21975 21985
mp 36 2137 21986
intro 21987
intro 21988
gen 21989
mp 21965 21972 21990
gen 21991
gen 21992
mp 41 21960 21993
intro 21994
+ 112 18
= 21996 1
+ 6780 5
= 21998 1
+ 10938 1
+ 6796 1
= 22001 14087
spec 13362 17 13363
spec 22002 1 22003
= 21998 13
spec 5656 5 5657
refl 19
law 22007
subst 22005 18 10938 22006 22008
subst 21999 22000 31 22004 22009
= 1 21998
+ 6780 1
= 22012 14086
spec 5668 5 5669
spec 22013 1 22014
subst 22011 19 20 22015 22008
subst 21997 19 31 22010 22016
gen 22017
gen 22018
gen 22019
mp 35 21995 22020
intro 22021
+ 17 13
+ 135 17
= 1 22024
spec 5668 1 5669
spec 13361 5 22026
refl 26
law 22028
subst 22025 26 22023 22027 22029
= 21996 113
refl 20
law 22032
subst 22031 8 13 13622 22033
subst 21997 22023 26 22030 22034
subst 21999 20 26 22035 22015
gen 22036
gen 22037
gen 22038
mp 30 22022 22039
intro 22040
+ 18 193
+ 17 20759
= 22042 22043
imp 21 22044
all 22045
+ 8 0
+ 5 3475
= 22047 22048
ind 21
+ 18 0
= 22051 1
= 18 25
= 1 15947
refl 3475
law 22055
subst 22054 3475 1 15981 22056
subst 22053 1 3475 22057 18491
add0 8
law 22059
subst 22052 8 22048 22058 22060
mp 22049 22050 22061
+ 6780 6
= 22063 1
s 19
s 21998
= 22066 1
s 20
s 21996
= 22069 1
+ 17 9
+ 112 395
= 22072 113
= 1 20773
subst 22074 20759 9 21730 20789
refl 22071
law 22076
subst 22073 9 20759 22075 22077
= 1 22072
addS 17 8
law 22080
subst 22079 22071 22068 22081 22077
subst 22070 22071 22043 22078 22082
= 22066 193
refl 22065
law 22085
subst 22084 19 20 2137 22086
subst 22067 22068 22043 22083 22087
addS 18 1
law 22089
subst 22064 22065 22043 22088 22090
intro 22091
gen 22092
mp 22046 22062 22093
gen 22094
gen 22095
mp 24 22041 22096
intro 22097
= 20759 15919
imp 14 22099
all 22100
= 3475 2
ind 14
+ 0 5
= 1 22104
refl 2
law 22106
subst 22105 2 1 21514 22107
subst 21492 1 2 22108 15981
mp 22102 22103 22109
= 395 1
s 13
= 1 15922
spec 11 1 2137
spec 10 5 22114
subst 22113 15919 22112 22115 15993
= 395 193
refl 9
law 22118
subst 22117 8 13 2137 22119
subst 22111 22112 15919 22116 22120
subst 20774 9 15919 22121 21730
intro 22122
gen 22123
mp 22101 22110 22124
gen 22125
mp 16 22098 22126
intro 22127
+ 6 193
s 20759
= 22129 22130
imp 10 22131
all 22132
+ 193 0
= 22134 15978
ind 10
+ 6 0
= 22137 1
subst 20710 1 3475 22057 20735
add0 193
law 22140
subst 22138 193 15978 22139 22141
mp 22135 22136 22142
+ 168 6
= 22144 1
s 7
s 15925
= 22147 1
s 9
s 395
= 22150 193
refl 22149
law 22152
subst 22151 9 20759 22075 22153
= 22147 193
refl 22146
law 22156
subst 22155 7 9 2137 22157
subst 22148 22149 22130 22154 22158
addS 6 1
law 22160
subst 22145 22146 22130 22159 22161
intro 22162
gen 22163
mp 22133 22143 22164
gen 22165
mp 12 22128 22166
intro 22167
+ 0 193
= 22169 193
imp 3 22170
all 22171
+ 0 0
= 22173 0
ind 3
add0 0
law 22176
mp 22174 22175 22177
+ 0 6
= 22179 1
s 2
s 22104
= 22182 193
refl 22181
law 22184
subst 22183 2 1 2137 22185
addS 0 1
law 22187
subst 22180 22181 193 22186 22188
intro 22189
gen 22190
mp 22172 22178 22191
mp 4 22168 22192"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 4 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n7))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n3 + n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n7))) + n1))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = (n0 + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n2))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n5)))))))) → (n1 = (n3 + n5))))))))))))) :=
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
