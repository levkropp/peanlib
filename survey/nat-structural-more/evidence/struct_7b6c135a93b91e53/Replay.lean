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
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
v n4
* 12 13
s 14
+ 15 2
= 16 13
imp 17 6
all 18
imp 19 6
= 4 10
imp 20 21
+ 13 2
= 23 14
imp 24 6
all 25
imp 26 6
v n7
v n3
+ 28 29
* 12 28
= 30 31
+ 12 2
* 11 4
s 34
= 33 35
imp 36 6
all 37
imp 38 6
* 2 35
+ 40 11
= 0 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 39 46
imp 47 6
v n12
* 12 49
= 3 50
imp 51 6
all 52
imp 53 6
s 4
+ 55 2
* 1 29
s 57
= 56 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 4
= 13 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
* 1 4
s 72
+ 73 2
s 1
* 75 29
s 76
= 74 77
imp 78 6
all 79
imp 80 6
* 2 77
+ 82 72
= 13 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 71 90
imp 54 91
all 92
all 93
v n5
s 95
+ 96 2
v n10
* 12 98
s 99
* 100 4
s 101
= 97 102
imp 103 6
all 104
imp 105 6
* 2 102
+ 107 95
= 0 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 106 113
imp 114 6
imp 115 6
imp 94 116
imp 117 6
imp 118 6
imp 48 119
imp 120 6
imp 121 6
all 122
imp 123 6
imp 124 6
all 125
imp 126 6
= 3 49
imp 128 6
all 129
imp 130 6
imp 131 91
all 132
all 133
s 13
+ 135 2
s 98
* 137 4
s 138
= 136 139
imp 140 6
all 141
imp 142 6
* 2 139
+ 144 13
= 0 145
imp 146 6
all 147
imp 148 6
imp 149 6
imp 143 150
imp 151 6
imp 152 6
imp 134 153
imp 154 6
imp 155 6
imp 48 156
imp 157 6
imp 158 6
all 159
imp 160 6
imp 161 6
all 162
imp 163 6
v n8
= 3 165
imp 166 6
all 167
imp 168 6
imp 169 91
all 170
all 171
s 29
+ 173 2
v n6
s 175
* 176 4
s 177
= 174 178
imp 179 6
all 180
imp 181 6
* 2 178
+ 183 29
= 0 184
imp 185 6
all 186
imp 187 6
imp 188 6
imp 182 189
imp 190 6
imp 191 6
imp 172 192
imp 193 6
imp 194 6
imp 48 195
imp 196 6
imp 197 6
all 198
imp 199 6
imp 200 6
all 201
imp 202 6
* 4 2
* 204 95
= 205 0
imp 206 6
imp 203 207
imp 208 6
imp 209 6
imp 164 210
imp 211 6
imp 212 6
imp 127 213
imp 214 6
imp 215 6
imp 32 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 224 6
all 225
imp 226 6
imp 227 6
all 228
imp 229 6
imp 27 230
imp 231 6
imp 22 232
imp 233 6
* 12 29
s 235
+ 236 2
= 237 29
imp 238 6
all 239
imp 240 6
= 2 10
imp 241 242
+ 29 2
= 244 235
imp 245 6
all 246
imp 247 6
+ 175 29
* 12 175
= 249 250
v n11
* 12 252
= 3 253
imp 254 6
all 255
imp 256 6
imp 257 91
all 258
all 259
v n9
* 12 261
s 262
* 263 4
s 264
= 97 265
imp 266 6
all 267
imp 268 6
* 2 265
+ 270 95
= 0 271
imp 272 6
all 273
imp 274 6
imp 275 6
imp 269 276
imp 277 6
imp 278 6
imp 260 279
imp 280 6
imp 281 6
imp 48 282
imp 283 6
imp 284 6
all 285
imp 286 6
imp 287 6
all 288
imp 289 6
= 3 252
imp 291 6
all 292
imp 293 6
imp 294 91
all 295
all 296
s 261
* 298 4
s 299
= 136 300
imp 301 6
all 302
imp 303 6
* 2 300
+ 305 13
= 0 306
imp 307 6
all 308
imp 309 6
imp 310 6
imp 304 311
imp 312 6
imp 313 6
imp 297 314
imp 315 6
imp 316 6
imp 48 317
imp 318 6
imp 319 6
all 320
imp 321 6
imp 322 6
all 323
imp 324 6
* 204 13
= 326 0
imp 327 6
imp 203 328
imp 329 6
imp 330 6
imp 325 331
imp 332 6
imp 333 6
imp 290 334
imp 335 6
imp 336 6
imp 251 337
imp 338 6
imp 339 6
all 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 6
all 346
imp 347 6
imp 348 6
all 349
imp 350 6
imp 248 351
imp 352 6
imp 243 353
imp 354 6
imp 355 9
imp 234 356
all 357
all 358
imp 9 359
all 360
all 361"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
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
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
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
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 785 1712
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
imp 987 469
all 1725
all 1726
= 374 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
s 133
+ 2043 1
= 2044 135
imp 2045 89
all 2046
imp 2047 89
imp 108 2048
imp 1765 2049
all 2050
all 2051
all 2052
all 2053
imp 1756 469
imp 598 2055
all 2056
all 2057
all 2058
= 17 0
imp 1648 2060
* 59 375
= 2062 17
imp 2063 89
imp 403 2064
imp 2065 89
imp 2066 89
imp 1614 2067
imp 2068 89
imp 2069 89
imp 1685 2070
imp 2071 89
imp 2072 89
imp 1650 2073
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
imp 785 2087
imp 2088 89
imp 2061 2089
imp 2090 89
= 17 8
imp 1642 2092
imp 1568 2093
imp 2091 2094
all 2095
all 2096
all 2097
all 2098
all 2099
= 113 335
imp 2101 89
all 2102
imp 2103 89
= 1973 112
imp 2105 89
all 2106
imp 2107 89
imp 2108 191
= 1771 338
imp 2007 1848
imp 2111 89
imp 2112 89
imp 2110 2113
imp 2114 89
imp 2115 89
all 2116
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
imp 2104 2127
imp 2128 89
imp 2109 2129
imp 2130 89
imp 2131 186
imp 1844 2132
imp 2104 2133
imp 716 2134
all 2135
all 2136
all 2137
all 2138
imp 2131 108
imp 1844 2140
all 2141
all 2142
all 2143
all 2144
+ 234 17
s 2146
+ 2147 1
= 2148 127
imp 2149 89
all 2150
imp 2151 89
imp 2152 191
= 128 2146
imp 2154 89
all 2155
imp 2156 89
+ 298 234
= 1467 2158
+ 1119 253
= 169 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 292
all 2165
all 2166
+ 1035 298
s 2168
* 2169 5
s 2170
= 297 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 234
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2184 89
imp 2167 2185
imp 2186 89
imp 2187 89
imp 252 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 1538 1618
imp 2197 89
imp 2198 89
imp 2196 2199
imp 2200 89
imp 2201 89
imp 2159 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2157 2216
imp 2217 89
imp 2153 2218
imp 2219 89
imp 2220 121
all 2221
all 2222
imp 1756 2223
all 2224
all 2225
all 2226
= 297 112
imp 2228 89
all 2229
imp 2230 89
imp 2231 1461
= 113 234
imp 2233 89
all 2234
imp 2235 89
= 1771 298
imp 1503 1823
imp 2238 89
imp 2239 89
imp 2237 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2236 2254
imp 2255 89
imp 2232 2256
imp 2257 89
imp 1869 108
imp 2258 2259
all 2260
all 2261
imp 117 2262
all 2263
all 2264
all 2265
imp 598 201
imp 117 191
imp 2268 89
imp 2267 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
all 2274
all 2275
s 146
+ 2277 1
= 2278 148
imp 2279 89
all 2280
imp 2281 89
imp 108 2282
imp 465 2283
imp 1765 2284
all 2285
all 2286
all 2287
all 2288
imp 1977 191
imp 2007 1951
imp 2291 89
imp 2292 89
imp 1983 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 1982 2307
imp 2308 89
imp 2290 2309
imp 2310 89
* 373 5
* 1 168
= 2312 2313
imp 2311 2314
imp 1844 2315
all 2316
all 2317
all 2318
all 2319
imp 1460 2060
imp 1538 2067
imp 2322 89
imp 2323 89
imp 1503 2324
imp 2325 89
imp 2326 89
imp 1468 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1466 2341
imp 2342 89
imp 2321 2343
imp 2344 89
imp 1572 1461
imp 1614 1544
imp 2347 89
imp 2348 89
imp 1503 2349
imp 2350 89
imp 2351 89
imp 1579 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 1577 2366
imp 2367 89
imp 2346 2368
imp 2369 89
imp 1466 1767
+ 234 1
= 2372 127
imp 2373 89
all 2374
imp 2375 89
imp 2376 191
imp 2377 89
imp 2371 2378
imp 2379 89
* 5 373
= 2381 70
imp 2380 2382
imp 2370 2383
imp 2345 2384
all 2385
all 2386
all 2387
all 2388
all 2389
+ 69 1
= 2391 112
imp 2392 89
imp 646 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 469 2401
all 2402
all 2403
= 1 112
imp 2060 2405
+ 478 5
= 2407 127
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 646 2412
imp 2413 89
imp 716 2414
imp 2415 89
imp 2406 2416
imp 2417 89
imp 2395 2418
all 2419
all 2420
all 2421
all 2422
= 1 17
imp 1461 2424
+ 70 5
= 2426 112
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 602 2431
imp 2432 89
imp 465 2433
imp 2434 89
imp 2425 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
all 2440
all 2441
= 374 234
imp 2443 89
all 2444
imp 2445 89
* 127 112
+ 2447 17
= 2448 234
imp 2449 89
imp 2446 2450
imp 2451 89
= 7 234
imp 2453 89
all 2454
imp 2455 89
* 127 5
+ 2457 1
= 2458 234
imp 2459 89
imp 2456 2460
imp 2461 89
= 112 5
= 17 1
imp 2464 89
imp 2463 2465
imp 2466 89
imp 2462 2467
imp 2452 2468
all 2469
all 2470
all 2471
all 2472
all 2473
all 2474
imp 2060 1461
= 7 127
imp 2477 89
all 2478
imp 2479 89
+ 572 1
= 2481 127
imp 2482 89
imp 2480 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 716 2488
imp 2489 89
imp 2476 2490
imp 2491 89
imp 2418 2395
imp 2492 2493
imp 716 2494
all 2495
all 2496
all 2497
all 2498
imp 2418 2392
imp 2492 2500
all 2501
all 2502
all 2503
all 2504
imp 1461 191
imp 465 2398
imp 2507 89
imp 2506 2508
imp 2509 89
all 2393
imp 2511 89
imp 2510 2512
all 2513
all 2514
all 2515
= 236 0
imp 2517 2060
= 456 236
imp 2519 89
all 2520
imp 2521 89
= 7 236
imp 2523 89
all 2524
imp 2525 89
* 236 112
+ 2527 1
= 2528 234
imp 2529 89
imp 2526 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2522 2535
imp 2536 89
imp 2518 2537
imp 2538 89
imp 1642 108
imp 1568 2540
imp 1765 2541
imp 2539 2542
all 2543
all 2544
all 2545
all 2546
all 2547
imp 2517 1461
* 236 17
+ 2550 1
= 2551 127
imp 2552 89
imp 2526 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2522 2558
imp 2559 89
imp 2549 2560
imp 2561 89
+ 2146 1
= 2563 127
imp 2564 89
all 2565
imp 2566 89
+ 376 1
= 2568 2146
imp 2569 89
all 2570
imp 2571 89
imp 2572 191
= 2563 375
imp 2574 89
all 2575
imp 2576 89
+ 2158 112
= 2578 327
= 297 1159
imp 2580 89
all 2581
imp 2582 89
+ 1164 234
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 1155 2592
imp 2593 89
imp 2594 89
imp 252 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
= 336 2171
imp 2604 89
all 2605
imp 2606 89
+ 2176 127
= 17 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2607 2613
imp 2614 89
imp 2615 89
imp 2167 2616
imp 2617 89
imp 2618 89
imp 252 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 1618
imp 2628 89
imp 2629 89
imp 2603 2630
imp 2631 89
imp 2632 89
imp 2579 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2577 2647
imp 2648 89
imp 2573 2649
imp 2650 89
imp 2651 121
imp 2567 2652
all 2653
all 2654
imp 1869 2655
imp 2562 2656
all 2657
all 2658
all 2659
all 2660
imp 2231 191
imp 1503 1848
imp 2663 89
imp 2664 89
imp 2237 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2236 2679
imp 2680 89
imp 2662 2681
imp 2682 89
imp 2683 108
imp 1568 2684
imp 132 2685
imp 2539 2686
all 2687
all 2688
all 2689
all 2690
all 2691
* 17 6
= 374 2693
imp 2694 89
all 2695
imp 2696 89
imp 2510 2697
imp 465 2698
all 2699
all 2700
all 2701
= 18 112
= 336 17
imp 2704 89
all 2705
imp 2706 89
imp 2707 191
= 25 127
imp 2709 89
all 2710
imp 2711 89
= 1033 337
imp 1796 1735
imp 2714 89
imp 2715 89
imp 2713 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2712 2730
imp 2731 89
imp 2708 2732
imp 2733 89
imp 1869 2734
imp 2703 2735
all 2736
all 2737
all 2738
all 2739
imp 1577 2060
+ 298 112
= 2742 337
= 336 1478
imp 2744 89
all 2745
imp 2746 89
+ 1483 127
= 17 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2747 2753
imp 2754 89
imp 2755 89
imp 1475 2756
imp 2757 89
imp 2758 89
imp 252 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 2067
imp 2768 89
imp 2769 89
imp 1796 2770
imp 2771 89
imp 2772 89
imp 2743 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2376 2787
imp 2788 89
imp 2741 2789
imp 2790 89
imp 2734 121
imp 2562 2792
imp 2791 2793
all 2794
all 2795
all 2796
all 2797
all 2798
s 2527
+ 2800 1
= 2801 127
imp 2802 89
all 2803
imp 2804 89
imp 2805 1461
= 128 2527
imp 2807 89
all 2808
imp 2809 89
* 236 375
= 1467 2811
* 236 1035
= 169 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 292
all 2818
all 2819
* 236 327
s 2821
* 2822 5
s 2823
= 297 2824
imp 2825 89
all 2826
imp 2827 89
* 1 2824
+ 2829 234
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2828 2835
imp 2836 89
imp 2837 89
imp 2820 2838
imp 2839 89
imp 2840 89
imp 252 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 1547
imp 2850 89
imp 2851 89
imp 2812 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2810 2866
imp 2867 89
imp 2806 2868
imp 2869 89
= 2801 112
imp 2871 89
all 2872
imp 2873 89
imp 2874 191
= 113 2527
imp 2876 89
all 2877
imp 2878 89
= 1771 2811
imp 2849 1848
imp 2881 89
imp 2882 89
imp 2880 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2879 2897
imp 2898 89
imp 2875 2899
imp 2900 89
imp 2901 108
imp 2870 2902
all 2903
all 2904
all 2905
all 2906
* 236 0
s 2908
+ 2909 1
= 2910 0
imp 2911 89
all 2912
imp 2913 89
imp 2914 191
= 2 2908
imp 2916 89
all 2917
imp 2918 89
= 1233 2908
= 169 2908
imp 2921 89
all 2922
imp 2923 89
imp 2924 292
all 2925
all 2926
* 2909 5
s 2928
= 297 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 234
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 89
imp 2927 2943
imp 2944 89
imp 2945 89
imp 252 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 1282 1618
imp 2955 89
imp 2956 89
imp 2954 2957
imp 2958 89
imp 2959 89
imp 2920 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2919 2974
imp 2975 89
imp 2915 2976
imp 2977 89
imp 2978 1342
all 2979
= 237 5
imp 2981 89
all 2982
imp 2983 89
imp 1756 2984
imp 955 2985
imp 465 2986
all 2987
all 2988
all 2989
s 2550
+ 2991 1
= 2992 17
imp 2993 89
all 2994
imp 2995 89
imp 2996 191
= 25 2550
imp 2998 89
all 2999
imp 3000 89
* 236 234
= 1033 3002
* 236 253
= 169 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 292
all 3009
all 3010
* 236 298
s 3012
* 3013 5
s 3014
= 297 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 234
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3011 3029
imp 3030 89
imp 3031 89
imp 252 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 1735
imp 3041 89
imp 3042 89
imp 3003 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3001 3057
imp 3058 89
imp 2997 3059
imp 3060 89
imp 3061 2984
all 3062
imp 469 3063
all 3064
= 112 0
imp 3066 89
hyp
s 3002
s 3069
+ 3070 1
= 3071 234
imp 3072 89
all 3073
imp 3074 89
imp 3075 191
= 2372 3069
imp 3077 89
all 3078
imp 3079 89
= 2742 3013
* 236 1119
s 3082
= 169 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 292
all 3088
all 3089
s 2813
s 3091
* 3092 5
s 3093
= 297 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 234
= 17 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
imp 3107 89
imp 3090 3108
imp 3109 89
imp 3110 89
imp 252 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 2767 1618
imp 3120 89
imp 3121 89
imp 3119 3122
imp 3123 89
imp 3124 89
imp 3081 3125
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
imp 3136 89
all 3137
imp 3138 89
imp 3080 3139
imp 3140 89
imp 3076 3141
imp 3142 89
imp 3143 89
all 3144
s 2811
s 3146
+ 3147 1
= 3148 17
imp 3149 89
all 3150
imp 3151 89
imp 3152 191
= 25 3146
imp 3154 89
all 3155
imp 3156 89
= 1033 2822
* 236 1148
s 3159
= 169 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 292
all 3165
all 3166
* 236 1156
s 3168
s 3169
* 3170 5
s 3171
= 297 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 234
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3167 3186
imp 3187 89
imp 3188 89
imp 252 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 1735
imp 3198 89
imp 3199 89
imp 3158 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3157 3214
imp 3215 89
imp 3153 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
spec 2041 2800 3068
spec 3221 112 3222
+ 3069 1
= 3224 375
imp 3225 89
all 3226
imp 3227 89
imp 3228 191
= 1104 3002
imp 3230 89
all 3231
imp 3232 89
= 1109 3012
= 169 3082
imp 3235 89
all 3236
imp 3237 89
imp 3238 292
all 3239
all 3240
* 3091 5
s 3242
= 297 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 234
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
imp 3256 89
imp 3241 3257
imp 3258 89
imp 3259 89
imp 252 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 1184 1618
imp 3269 89
imp 3270 89
imp 3268 3271
imp 3272 89
imp 3273 89
imp 3234 3274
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
imp 3285 89
all 3286
imp 3287 89
imp 3233 3288
imp 3289 89
imp 3229 3290
imp 3291 89
imp 3292 89
all 3293
+ 3146 1
= 3295 17
imp 3296 89
all 3297
imp 3298 89
imp 3299 191
= 25 2811
imp 3301 89
all 3302
imp 3303 89
= 1033 2821
= 169 3159
imp 3306 89
all 3307
imp 3308 89
imp 3309 292
all 3310
all 3311
* 3169 5
s 3313
= 297 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 234
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
imp 3327 89
imp 3312 3328
imp 3329 89
imp 3330 89
imp 252 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 1735
imp 3340 89
imp 3341 89
imp 3305 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3304 3356
imp 3357 89
imp 3300 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
spec 2041 2527 3068
spec 3363 127 3364
= 297 5
imp 3366 89
all 3367
imp 3368 89
imp 121 3369
imp 2231 3370
= 2568 17
imp 3372 89
all 3373
imp 3374 89
= 2568 5
imp 3376 89
all 3377
imp 3378 89
imp 108 3379
imp 3375 3380
all 3381
spec 125 373 3068
spec 3382 5 3383
spec 3371 17 3384
= 3148 375
imp 3386 89
all 3387
imp 3388 89
imp 3389 1461
= 1104 3146
imp 3391 89
all 3392
imp 3393 89
= 1109 2822
imp 1184 1544
imp 3396 89
imp 3397 89
imp 3197 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3394 3415
imp 3416 89
imp 3390 3417
imp 3418 89
= 3295 375
imp 3420 89
all 3421
imp 3422 89
imp 3423 3066
= 1104 2811
imp 3425 89
all 3426
imp 3427 89
= 1109 2821
* 59 337
= 3430 17
imp 3431 89
imp 403 3432
imp 3433 89
imp 3434 89
imp 1184 3435
imp 3436 89
imp 3437 89
imp 3339 3438
imp 3439 89
imp 3440 89
imp 3429 3441
imp 3442 89
imp 3443 89
all 3444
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
imp 3428 3455
imp 3456 89
imp 3424 3457
imp 3458 89
= 456 375
imp 3460 89
all 3461
imp 3462 89
= 456 337
imp 3464 89
all 3465
imp 3466 89
+ 337 1
* 236 337
s 3469
= 3468 3470
imp 3471 89
all 3472
imp 3473 89
+ 3470 1
= 3475 337
imp 3476 89
all 3477
imp 3478 89
imp 3479 1102
= 3468 3469
imp 3481 89
all 3482
imp 3483 89
+ 253 112
= 3485 3004
* 236 1111
= 169 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 292
all 3492
all 3493
* 3083 5
s 3495
= 297 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 234
= 17 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
imp 3509 89
imp 3494 3510
imp 3511 89
imp 3512 89
imp 252 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
= 336 1122
imp 3522 89
all 3523
imp 3524 89
+ 1127 127
= 17 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
imp 3533 89
imp 1118 3534
imp 3535 89
imp 3536 89
imp 252 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 1190
imp 3546 89
imp 3547 89
imp 3521 3548
imp 3549 89
imp 3550 89
imp 3486 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3484 3565
imp 3566 89
imp 3480 3567
imp 3568 89
s 3470
+ 3570 1
= 3571 337
imp 3572 89
all 3573
imp 3574 89
imp 3575 191
s 3004
= 3485 3577
s 3487
= 169 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 292
all 3584
all 3585
s 3083
* 3587 5
s 3588
= 297 3589
imp 3590 89
all 3591
imp 3592 89
* 1 3589
+ 3594 234
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3593 3600
imp 3601 89
imp 3602 89
imp 3586 3603
imp 3604 89
imp 3605 89
imp 252 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3545 1618
imp 3615 89
imp 3616 89
imp 3614 3617
imp 3618 89
imp 3619 89
imp 3578 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3474 3634
imp 3635 89
imp 3576 3636
imp 3637 89
imp 3638 3369
imp 3569 3639
imp 3474 3640
imp 3467 3641
= 456 298
imp 3643 89
all 3644
imp 3645 89
+ 298 1
= 3647 3013
imp 3648 89
all 3649
imp 3650 89
+ 3013 1
= 3652 298
imp 3653 89
all 3654
imp 3655 89
imp 3656 1461
= 3647 3012
imp 3658 89
all 3659
imp 3660 89
+ 1035 112
= 3662 2813
v n16
* 236 3664
= 169 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 292
all 3670
all 3671
* 3160 5
s 3673
= 297 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 234
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
imp 3687 89
imp 3672 3688
imp 3689 89
imp 3690 89
imp 252 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 169 3664
imp 3700 89
all 3701
imp 3702 89
imp 3703 292
all 3704
all 3705
s 1148
* 3707 5
s 3708
= 336 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 127
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 89
imp 3706 3723
imp 3724 89
imp 3725 89
imp 252 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 1544
imp 3735 89
imp 3736 89
imp 3699 3737
imp 3738 89
imp 3739 89
imp 3663 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3661 3754
imp 3755 89
imp 3657 3756
imp 3757 89
s 3013
+ 3759 1
= 3760 298
imp 3761 89
all 3762
imp 3763 89
imp 3764 191
= 3662 3091
s 3665
= 169 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 292
all 3772
all 3773
s 3160
* 3775 5
s 3776
= 297 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 234
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 89
imp 3774 3791
imp 3792 89
imp 3793 89
imp 252 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3734 1618
imp 3803 89
imp 3804 89
imp 3802 3805
imp 3806 89
imp 3807 89
imp 3766 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3651 3822
imp 3823 89
imp 3765 3824
imp 3825 89
imp 3826 186
imp 3758 3827
imp 3651 3828
imp 3646 3829
all 3830
= 113 2822
imp 3832 89
all 3833
imp 3834 89
+ 2822 1
= 3836 112
imp 3837 89
all 3838
imp 3839 89
imp 3840 1461
= 113 2821
imp 3842 89
all 3843
imp 3844 89
= 1771 3168
v n17
* 236 3847
= 169 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 292
all 3853
all 3854
* 3579 5
s 3856
= 297 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 234
= 17 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
imp 3870 89
imp 3855 3871
imp 3872 89
imp 3873 89
imp 252 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 1823
imp 3883 89
imp 3884 89
imp 3846 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3845 3899
imp 3900 89
imp 3841 3901
imp 3902 89
s 2822
+ 3904 1
= 3905 112
imp 3906 89
all 3907
imp 3908 89
imp 3909 191
= 1771 3169
s 3848
= 169 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 292
all 3917
all 3918
s 3579
* 3920 5
s 3921
= 297 3922
imp 3923 89
all 3924
imp 3925 89
* 1 3922
+ 3927 234
= 17 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3926 3933
imp 3934 89
imp 3935 89
imp 3919 3936
imp 3937 89
imp 3938 89
imp 252 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 1848
imp 3948 89
imp 3949 89
imp 3911 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3835 3964
imp 3965 89
imp 3910 3966
imp 3967 89
imp 3968 186
imp 3903 3969
imp 3835 3970
imp 716 3971
all 3972
all 3973
spec 2138 3002 3068
spec 3974 234 3975
spec 3831 112 3976
spec 3642 5 3977
= 0 234
imp 3979 89
= 2 375
imp 3981 89
all 3982
imp 3983 89
= 0 1
imp 3985 89
imp 3986 469
imp 97 3987
spec 210 0 3068
spec 3988 234 3989
spec 97 234 3068
mp 3984 3990 3991
= 234 0
refl 0
law 3994
subst 191 0 234 3068 3995
mp 3993 3068 3996
intro 3997
mp 3980 3992 3998
mp 3463 3978 3999
= 1104 375
imp 4001 89
all 4002
imp 4003 89
= 3468 337
imp 4005 89
all 4006
imp 4007 89
= 3468 5
imp 4009 89
all 4010
imp 4011 89
imp 4012 4012
imp 4008 4013
= 3647 17
imp 4015 89
all 4016
imp 4017 89
= 3647 5
imp 4019 89
all 4020
imp 4021 89
imp 108 4022
imp 4018 4023
all 4024
spec 125 234 3068
spec 4025 234 4026
spec 4014 3069 4027
= 234 234
= 375 1
imp 4030 4012
spec 110 234 3068
spec 4031 234 4032
refl 234
law 4034
mp 4029 4033 4035
mp 4004 4028 4036
+ 375 376
+ 4038 1
= 4039 3146
imp 4040 89
all 4041
imp 4042 89
= 1104 4038
imp 4044 89
all 4045
imp 4046 89
+ 337 338
= 3468 4048
imp 4049 89
all 4050
imp 4051 89
+ 4048 1
= 4053 5
imp 4054 89
all 4055
imp 4056 89
imp 4057 4012
imp 4052 4058
+ 234 296
spec 4025 4060 4026
spec 4059 3069 4061
= 4060 4060
spec 4045 296 3068
refl 4060
law 4065
mp 4063 4064 4066
intro 4067
mp 4047 4062 4068
= 4060 3069
= 4038 1
imp 4071 4057
spec 110 4060 3068
spec 4072 3069 4073
+ 234 234
+ 51 4075
= 1 3146
= 3146 1
+ 4075 51
+ 375 375
+ 4080 51
= 4081 1
+ 51 234
+ 234 4083
+ 375 456
+ 51 1104
= 4085 4086
+ 337 8
+ 5 3468
= 4088 4089
all 4090
spec 34 234 3068
spec 4091 51 4092
spec 4087 234 4093
+ 234 51
+ 234 4095
+ 375 51
+ 375 4097
= 4098 1104
+ 1 375
= 1104 4100
spec 15 234 3068
spec 4101 51 4102
refl 4096
law 4104
subst 4099 4095 4083 4103 4105
+ 4080 1
+ 375 1104
= 4107 4108
+ 337 5
+ 4110 1
= 4111 4088
all 4112
spec 23 234 3068
spec 4113 234 4114
spec 4109 51 4115
subst 4082 4096 4084 4106 4116
subst 4082 4084 4076 4094 4117
s 4075
= 1 4081
+ 4075 0
s 4121
+ 4080 0
s 4123
= 4124 193
add0 4075
law 4126
refl 4122
law 4128
subst 4125 4121 4075 4127 4129
addS 4075 0
law 4131
subst 4082 4122 4119 4130 4132
refl 4079
law 4134
subst 4120 4079 4119 4133 4135
= 3146 193
= 2811 1
+ 51 51
* 4139 234
* 4139 375
= 4141 1
* 51 234
+ 4143 4143
* 51 375
+ 4145 4145
= 4146 1
+ 234 4143
+ 375 4145
= 4149 1104
spec 56 234 3068
refl 4148
law 4152
subst 4150 4143 234 4151 4153
+ 1 4145
= 4146 4155
refl 4144
law 4157
subst 4156 4143 234 4151 4158
subst 4147 4148 4075 4154 4159
* 4139 1
+ 55 55
= 4161 4162
+ 51 5
* 4164 1
+ 55 59
= 4165 4166
all 4167
spec 80 51 3068
spec 4168 51 4169
spec 4163 234 4170
subst 4142 4144 4075 4160 4171
* 1 375
= 2811 4173
= 1 4139
= 4139 1
+ 51 0
s 4177
= 4178 193
add0 51
law 4180
refl 4178
law 4182
subst 4179 4177 51 4181 4183
addS 51 0
law 4185
subst 4176 4178 236 4184 4186
refl 4139
law 4188
subst 4175 4139 236 4187 4189
refl 3002
law 4191
subst 4174 236 4139 4190 4192
subst 4138 4140 4075 4172 4193
refl 3069
law 4195
subst 4137 3002 4075 4194 4196
subst 4078 4119 4079 4136 4197
subst 4078 4079 4076 4118 4198
subst 4077 3069 4076 4199 4196
= 4038 1104
= 376 1
= 1 4097
= 4097 1
+ 234 0
s 4205
+ 375 0
s 4207
= 4208 193
add0 234
law 4210
refl 4206
law 4212
subst 4209 4205 234 4211 4213
addS 234 0
law 4215
subst 4204 4206 296 4214 4216
refl 4095
law 4218
subst 4203 4095 296 4217 4219
subst 4202 4095 4083 4103 4220
subst 4201 296 4083 4221 4066
subst 4071 4084 4076 4094 4222
subst 4071 4076 3069 4200 4223
mp 4070 4074 4224
mp 4043 4069 4225
mp 3394 4037 4226
mp 3394 4000 4227
mp 3459 4228 3068
mp 3419 4229 3068
mp 2707 3385 4230
= 128 17
imp 4232 89
all 4233
imp 4234 89
imp 108 853
imp 4235 4236
all 4237
spec 125 5 3068
spec 4238 1 4239
spec 123 17 4240
imp 3575 2060
imp 3545 2067
imp 4243 89
imp 4244 89
imp 3614 4245
imp 4246 89
imp 4247 89
imp 3578 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 3474 4262
imp 4263 89
imp 4242 4264
imp 4265 89
= 3295 337
imp 4267 89
all 4268
imp 4269 89
imp 4270 191
= 3468 2811
imp 4272 89
all 4273
imp 4274 89
= 3485 2821
imp 3339 3617
imp 4277 89
imp 4278 89
imp 4276 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4275 4293
imp 4294 89
imp 4271 4295
imp 4296 89
imp 4297 121
imp 4266 4298
imp 3764 1461
imp 3802 3737
imp 4301 89
imp 4302 89
imp 3766 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 3651 4317
imp 4318 89
imp 4300 4319
imp 4320 89
= 3475 298
imp 4322 89
all 4323
imp 4324 89
imp 4325 191
= 3647 3469
imp 4327 89
all 4328
imp 4329 89
= 3662 3004
imp 3521 3805
imp 4332 89
imp 4333 89
imp 4331 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4330 4348
imp 4349 89
imp 4326 4350
imp 4351 89
imp 4352 108
imp 4321 4353
all 4354
= 3295 3002
imp 4356 89
all 4357
imp 4358 89
= 3475 2811
imp 4360 89
all 4361
imp 4362 89
imp 3909 1461
imp 3947 1823
imp 4365 89
imp 4366 89
imp 3911 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 3835 4381
imp 4382 89
imp 4364 4383
imp 4384 89
= 3652 112
imp 4386 89
all 4387
imp 4388 89
imp 4389 191
= 113 3012
imp 4391 89
all 4392
imp 4393 89
= 1771 2813
imp 3699 1848
imp 4396 89
imp 4397 89
imp 4395 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4394 4412
imp 4413 89
imp 4390 4414
imp 4415 89
imp 4416 108
imp 4385 4417
all 4418
all 4419
imp 4363 4420
= 3652 17
imp 4422 89
all 4423
imp 4424 89
s 3577
+ 4426 1
= 4427 112
imp 4428 89
all 4429
imp 4430 89
imp 4431 1461
= 113 3577
imp 4433 89
all 4434
imp 4435 89
= 1771 3083
v n18
* 236 4438
s 4439
= 169 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 292
all 4445
all 4446
s 3767
* 4448 5
s 4449
= 297 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 234
= 17 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 89
imp 4447 4464
imp 4465 89
imp 4466 89
imp 252 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 1823
imp 4476 89
imp 4477 89
imp 4437 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4436 4492
imp 4493 89
imp 4432 4494
imp 4495 89
imp 4496 2259
all 4497
all 4498
imp 4425 4499
all 4500
* 236 127
spec 2265 3069 3068
spec 4501 4502 4503
spec 4421 234 4504
* 236 376
+ 4506 1
= 4507 3002
imp 4508 89
all 4509
imp 4510 89
= 3295 4506
imp 4512 89
all 4513
imp 4514 89
* 236 338
= 3475 4516
imp 4517 89
all 4518
imp 4519 89
+ 4516 1
= 4521 5
imp 4522 89
all 4523
imp 4524 89
= 3475 5
imp 4526 89
all 4527
imp 4528 89
imp 4525 4529
imp 4520 4530
= 3652 5
imp 4532 89
all 4533
imp 4534 89
imp 108 4535
imp 4425 4536
all 4537
* 236 296
spec 125 3069 3068
spec 4538 4539 4540
spec 4531 4502 4541
= 3295 3146
imp 4543 89
all 4544
imp 4545 89
= 3475 3470
imp 4547 89
all 4548
imp 4549 89
imp 4529 4529
imp 4550 4551
spec 4538 3069 4540
spec 4552 4539 4553
= 3069 3069
imp 4078 4529
spec 110 3069 3068
spec 4556 3069 4557
mp 4555 4558 4196
mp 4546 4554 4559
+ 3146 51
+ 4561 1
= 4562 4506
imp 4563 89
all 4564
imp 4565 89
= 3295 4561
imp 4567 89
all 4568
imp 4569 89
+ 3470 51
= 3475 4571
imp 4572 89
all 4573
imp 4574 89
+ 4571 1
= 4576 5
imp 4577 89
all 4578
imp 4579 89
imp 4580 4529
imp 4575 4581
+ 3069 51
spec 4538 4583 4540
spec 4582 4539 4584
= 4583 4583
spec 4568 51 3068
refl 4583
law 4588
mp 4586 4587 4589
intro 4590
mp 4570 4585 4591
= 4583 4539
= 4561 1
imp 4594 4580
spec 110 4583 3068
spec 4595 4539 4596
+ 51 4076
= 1 4506
= 4506 1
* 4139 4083
+ 51 375
* 4139 4602
= 4603 1
+ 4083 4083
+ 4602 4602
= 4606 1
+ 51 4084
+ 375 4602
+ 51 4609
= 4610 456
refl 4608
law 4612
subst 4611 4084 4076 4094 4613
+ 4602 1
= 4615 4086
+ 4164 1
+ 51 8
= 4617 4618
all 4619
spec 23 51 3068
spec 4620 234 4621
spec 4616 4083 4622
subst 4607 4608 4598 4614 4623
* 51 4083
+ 4625 4625
* 51 4602
+ 4627 4627
= 4628 1
+ 4083 4625
+ 4602 4627
= 4631 4615
= 4627 1
* 51 51
+ 4634 4143
+ 4634 4145
= 4636 1
+ 51 4143
+ 51 4145
= 4639 456
refl 4638
law 4641
subst 4640 4143 234 4151 4642
= 4636 4155
spec 56 51 3068
refl 4635
law 4646
subst 4644 4634 51 4645 4647
subst 4637 4638 4083 4643 4648
* 51 456
+ 4634 55
= 4650 4651
* 51 8
+ 238 55
= 4653 4654
all 4655
spec 74 51 3068
spec 4656 51 4657
spec 4652 234 4658
subst 4633 4635 4083 4649 4659
refl 4630
law 4661
subst 4632 4625 4083 4660 4662
+ 1 4627
= 4628 4664
refl 4626
law 4666
subst 4665 4625 4083 4660 4667
subst 4629 4630 4605 4663 4668
spec 4163 4083 4170
subst 4604 4626 4605 4669 4670
subst 4604 4605 4598 4624 4671
* 4139 296
* 4139 376
= 4674 4161
refl 4673
law 4676
subst 4675 296 4083 4221 4677
* 1 376
= 4506 4679
refl 4539
law 4681
subst 4680 236 4139 4190 4682
subst 4600 4673 4601 4678 4683
subst 4600 4601 4598 4672 4684
subst 4599 4539 4598 4685 4682
+ 4076 51
+ 51 4080
+ 4688 51
= 4689 1
+ 51 4079
+ 51 4081
= 4692 456
refl 4691
law 4694
subst 4693 4079 4076 4118 4695
+ 4688 1
+ 51 4107
= 4697 4698
spec 4620 4075 4621
spec 4699 51 4700
subst 4690 4691 4598 4696 4701
+ 1 51
= 4561 4703
subst 4704 3069 4076 4199 4589
subst 4594 4687 4598 4702 4705
subst 4594 4598 4539 4686 4706
mp 4593 4597 4707
mp 4566 4592 4708
mp 4515 4560 4709
mp 4515 4542 4710
= 2568 234
imp 4712 89
all 4713
imp 4714 89
= 237 236
imp 4716 89
all 4717
imp 4718 89
= 1097 5
imp 4720 89
all 4721
imp 4722 89
* 236 5
= 4521 4724
imp 4725 89
all 4726
imp 4727 89
imp 4723 4728
imp 4719 4729
= 2551 4724
imp 4731 89
all 4732
imp 4733 89
imp 108 4734
imp 4719 4735
all 4736
= 237 112
imp 4738 89
all 4739
imp 4740 89
= 2551 148
imp 4742 89
all 4743
imp 4744 89
imp 108 4745
imp 4741 4746
all 4747
all 4748
spec 157 236 3068
spec 4749 236 4750
spec 4737 296 4751
spec 4730 127 4752
spec 92 236 3068
mp 4719 4753 4754
mp 4715 4755 3068
mp 4511 4711 4756
mp 4359 4505 4757
spec 4355 5 4758
spec 4299 1 4759
mp 3419 4760 3068
mp 3292 4761 3068
mp 108 4241 4762
= 3224 234
imp 4764 89
all 4765
imp 4766 89
imp 4767 2060
= 2372 3002
imp 4769 89
all 4770
imp 4771 89
= 2742 3012
imp 3268 2770
imp 4774 89
imp 4775 89
imp 4773 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4772 4790
imp 4791 89
imp 4768 4792
imp 4793 89
imp 4270 1461
imp 3545 1544
imp 4796 89
imp 4797 89
imp 3339 4798
imp 4799 89
imp 4800 89
imp 4276 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4275 4815
imp 4816 89
imp 4795 4817
imp 4818 89
imp 3423 191
imp 3339 3271
imp 4821 89
imp 4822 89
imp 3429 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 3428 4837
imp 4838 89
imp 4820 4839
imp 4840 89
imp 4841 108
imp 4819 4842
imp 4325 1461
imp 3521 3737
imp 4845 89
imp 4846 89
imp 4331 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4330 4861
imp 4862 89
imp 4844 4863
imp 4864 89
imp 3479 191
imp 3521 3617
imp 4867 89
imp 4868 89
imp 3486 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 3484 4883
imp 4884 89
imp 4866 4885
imp 4886 89
imp 4887 108
imp 4865 4888
all 4889
= 2801 327
imp 4891 89
all 4892
imp 4893 89
imp 4894 1461
+ 327 1
= 4896 2527
imp 4897 89
all 4898
imp 4899 89
+ 1156 112
= 4901 2811
= 169 3847
imp 4903 89
all 4904
imp 4905 89
imp 4906 292
all 4907
all 4908
s 1111
* 4910 5
s 4911
= 336 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 127
= 17 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
imp 4925 89
imp 4909 4926
imp 4927 89
imp 4928 89
imp 252 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 1544
imp 4938 89
imp 4939 89
imp 2849 4940
imp 4941 89
imp 4942 89
imp 4902 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4900 4957
imp 4958 89
imp 4895 4959
imp 4960 89
imp 4961 2902
all 4962
all 4963
spec 2906 234 3068
spec 4964 127 4965
spec 4890 1 4966
spec 4843 17 4967
mp 3292 4968 3068
mp 4794 4969 3068
mp 504 4763 4970
mp 598 4231 4971
mp 1765 3068 4972
intro 4973
gen 4974
mp 3294 3365 4975
intro 4976
dne 4977
mp 1731 3068 4978
intro 4979
gen 4980
mp 3145 3223 4981
intro 4982
dne 4983
mp 186 3068 4984
intro 4985
imp 2914 1461
imp 1282 1544
imp 4988 89
imp 4989 89
imp 2954 4990
imp 4991 89
imp 4992 89
imp 2920 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 2919 5007
imp 5008 89
imp 4987 5009
imp 5010 89
spec 2979 5 3068
s 4724
+ 5013 1
= 5014 5
imp 5015 89
all 5016
imp 5017 89
imp 5018 2060
= 8 4724
imp 5020 89
all 5021
imp 5022 89
= 233 4502
= 169 2821
imp 5025 89
all 5026
imp 5027 89
imp 5028 292
all 5029
all 5030
* 3470 5
s 5032
= 297 5033
imp 5034 89
all 5035
imp 5036 89
* 1 5033
+ 5038 234
= 17 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5037 5044
imp 5045 89
imp 5046 89
imp 5031 5047
imp 5048 89
imp 5049 89
imp 252 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 365 2067
imp 5059 89
imp 5060 89
imp 5058 5061
imp 5062 89
imp 5063 89
imp 5024 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5023 5078
imp 5079 89
imp 5019 5080
imp 5081 89
subst 5082 112 0 3068 3068
mp 5011 5012 5083
refl 5
law 5085
subst 2424 5 51 5084 5086
s 4502
+ 5088 1
= 5089 127
imp 5090 89
all 5091
imp 5092 89
imp 5093 191
= 128 4502
imp 5095 89
all 5096
imp 5097 89
= 1467 3469
= 169 3168
imp 5100 89
all 5101
imp 5102 89
imp 5103 292
all 5104
all 5105
* 3577 5
s 5107
= 297 5108
imp 5109 89
all 5110
imp 5111 89
* 1 5108
+ 5113 234
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5112 5119
imp 5120 89
imp 5121 89
imp 5106 5122
imp 5123 89
imp 5124 89
imp 252 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 2199
imp 5134 89
imp 5135 89
imp 5099 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5098 5150
imp 5151 89
imp 5094 5152
imp 5153 89
imp 5154 2984
spec 3064 17 3068
subst 2480 112 0 3068 3068
mp 716 5156 5157
spec 5155 1 5158
mp 2901 5159 3068
subst 602 51 5 5087 5160
mp 186 3068 5161
intro 5162
mp 3067 4986 5163
intro 5164
dne 5165
intro 5166
intro 5167
gen 5168
gen 5169
intro 5170
gen 5171
gen 5172
intro 5173
= 169 2550
imp 5175 89
all 5176
imp 5177 89
= 374 2527
imp 5179 89
all 5180
imp 5181 89
imp 2901 2984
imp 5182 5183
imp 716 5184
= 169 4502
imp 5186 89
all 5187
imp 5188 89
= 5089 17
imp 5190 89
all 5191
imp 5192 89
imp 5193 191
= 25 4502
imp 5195 89
all 5196
imp 5197 89
= 1033 3469
imp 5133 1735
imp 5200 89
imp 5201 89
imp 5199 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5198 5216
imp 5217 89
imp 5194 5218
imp 5219 89
imp 5220 2984
imp 5189 5221
imp 465 5222
all 5223
spec 2989 4724 3068
spec 5224 5 5225
spec 5185 1 5226
mp 465 5227 3068
+ 0 17
s 5229
+ 5230 1
= 5231 2550
imp 5232 89
all 5233
imp 5234 89
= 169 5230
imp 5236 89
all 5237
imp 5238 89
s 1233
= 374 5240
imp 5241 89
all 5242
imp 5243 89
+ 5240 1
= 5245 5
imp 5246 89
all 5247
imp 5248 89
= 374 5
imp 5250 89
all 5251
imp 5252 89
imp 5249 5253
imp 5244 5254
= 336 5
imp 5256 89
all 5257
imp 5258 89
imp 108 5259
imp 2707 5260
all 5261
+ 0 5
s 5263
spec 125 6 3068
spec 5262 5264 5265
spec 5255 4724 5266
= 6 5264
= 168 1
imp 5269 5253
spec 110 6 3068
spec 5270 5264 5271
= 1 5230
= 5230 1
+ 5 51
= 25 42
spec 15 5 3068
spec 5276 51 5277
+ 17 51
= 1 5279
= 5279 1
+ 5 0
s 5282
+ 17 0
s 5284
= 5285 193
add0 5
law 5287
refl 5283
law 5289
subst 5286 5282 5 5288 5290
addS 5 0
law 5292
subst 5281 5283 6 5291 5293
refl 5275
law 5295
subst 5280 5275 6 5294 5296
= 5230 193
spec 3 5 3068
refl 5264
law 5300
subst 5298 5263 5 5299 5301
subst 5274 6 5275 5297 5302
subst 5274 5275 4164 5278 5303
subst 5273 5264 4164 5304 5301
subst 5269 5275 4164 5278 5297
subst 5269 4164 5264 5305 5306
mp 5268 5272 5307
mp 5239 5267 5308
+ 17 17
+ 5310 1
= 5311 2550
imp 5312 89
all 5313
imp 5314 89
= 5231 5310
imp 5316 89
all 5317
imp 5318 89
+ 112 112
= 5245 5320
imp 5321 89
all 5322
imp 5323 89
+ 5320 1
= 5325 5
imp 5326 89
all 5327
imp 5328 89
imp 5329 5249
imp 5324 5330
+ 0 127
s 5332
+ 5333 1
= 5334 17
imp 5335 89
all 5336
imp 5337 89
= 5334 5
imp 5339 89
all 5340
imp 5341 89
imp 108 5342
imp 5338 5343
all 5344
+ 5 5
spec 125 5264 3068
spec 5345 5346 5347
spec 5331 4724 5348
= 25 17
imp 5350 89
all 5351
imp 5352 89
= 5245 135
imp 5354 89
all 5355
imp 5356 89
imp 121 5357
imp 716 5358
+ 127 5
= 5231 5360
imp 5361 89
all 5362
imp 5363 89
imp 108 5364
imp 583 5365
all 5366
= 5231 135
imp 5368 89
all 5369
imp 5370 89
imp 108 5371
imp 716 5372
all 5373
all 5374
spec 2053 0 3068
spec 5375 5 5376
spec 5367 5 5377
spec 5359 5 5378
mp 465 5379 3068
spec 92 5 3068
mp 5353 5380 5381
mp 5319 5349 5382
= 5346 4724
= 5310 1
imp 5385 5329
spec 110 5346 3068
spec 5386 4724 5387
= 1 2550
= 2550 1
* 4139 5
* 4139 17
= 5392 1
+ 238 238
* 51 17
+ 5395 5395
= 5396 1
+ 5 238
+ 17 5395
= 5399 25
spec 56 5 3068
refl 5398
law 5402
subst 5400 238 5 5401 5403
+ 1 5395
= 5396 5405
refl 5394
law 5407
subst 5406 238 5 5401 5408
subst 5397 5398 5346 5404 5409
spec 4163 5 4170
subst 5393 5394 5346 5410 5411
* 1 17
= 2550 5413
refl 4724
law 5415
subst 5414 236 4139 4190 5416
subst 5390 5391 5346 5412 5417
subst 5389 4724 5346 5418 5416
mp 5384 5388 5419
mp 5315 5383 5420
mp 5235 5309 5421
mp 5178 5228 5422
mp 3061 5423 3068
intro 5424
gen 5425
intro 5426
gen 5427
mp 3065 5174 5428
intro 5429
= 112 193
imp 5431 89
all 5432
spec 561 17 3068
imp 121 469
imp 716 5435
imp 108 469
imp 465 5437
all 5438
spec 125 51 3068
spec 5439 5 5440
spec 5436 17 5441
mp 465 5442 3068
= 25 168
imp 5444 89
all 5445
imp 5446 89
= 113 373
imp 5448 89
all 5449
imp 5450 89
imp 5253 121
imp 5451 5452
spec 4238 6 4239
spec 5453 17 5454
spec 102 5 3068
mp 5447 5455 5456
mp 955 5457 3068
mp 598 5443 5458
mp 716 5434 5459
= 237 17
imp 5461 89
all 5462
imp 5463 89
= 169 127
imp 5465 89
all 5466
imp 5467 89
imp 5468 191
= 1467 234
imp 326 2199
imp 5471 89
imp 5472 89
imp 5470 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 4235 5487
imp 5488 89
imp 5469 5489
imp 5490 89
imp 5491 89
all 5492
spec 2041 1 3068
spec 2040 17 5494
= 237 6
imp 5496 89
all 5497
imp 5498 89
= 237 168
imp 5500 89
all 5501
imp 5502 89
imp 186 2984
imp 5503 5504
imp 108 2984
imp 5464 5506
all 5507
spec 125 236 3068
spec 5508 193 5509
spec 5505 17 5510
imp 469 5499
spec 175 51 3068
spec 5512 1 5513
= 2372 112
imp 5515 89
all 5516
imp 5517 89
imp 2446 191
= 2742 375
imp 1070 3122
imp 5521 89
imp 5522 89
imp 5520 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5518 5537
imp 5538 89
imp 5519 5539
imp 5540 89
imp 5541 469
imp 5518 5542
imp 2734 469
imp 2712 5544
all 5545
spec 2058 5 3068
spec 5546 112 5547
spec 5543 1 5548
= 336 168
imp 5550 89
all 5551
imp 5552 89
= 297 6
imp 5554 89
all 5555
imp 5556 89
= 2372 5
imp 5558 89
all 5559
imp 5560 89
imp 5557 5561
spec 492 112 3068
spec 5562 5 5563
subst 3369 127 6 3068 3068
mp 5553 5564 5565
mp 4235 5549 5566
mp 5491 5567 3068
mp 469 5514 5568
mp 5499 5511 5569
+ 276 1
= 5571 127
imp 5572 89
all 5573
imp 5574 89
imp 5575 2060
= 128 168
imp 5577 89
all 5578
imp 5579 89
= 1467 296
= 169 1511
imp 5582 89
all 5583
imp 5584 89
imp 5585 292
all 5586
all 5587
s 299
* 5589 5
s 5590
= 297 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 234
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
imp 5604 89
imp 5588 5605
imp 5606 89
imp 5607 89
imp 252 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 2324
imp 5617 89
imp 5618 89
imp 5581 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5580 5633
imp 5634 89
imp 5576 5635
imp 5636 89
= 456 234
imp 5638 89
all 5639
imp 5640 89
= 2372 373
imp 5642 89
all 5643
imp 5644 89
imp 2446 1461
imp 2767 1544
imp 5647 89
imp 5648 89
imp 1070 5649
imp 5650 89
imp 5651 89
imp 5520 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5518 5666
imp 5667 89
imp 5646 5668
imp 5669 89
s 373
+ 5671 1
= 5672 234
imp 5673 89
all 5674
imp 5675 89
imp 5676 191
= 2742 376
= 297 1923
imp 5679 89
all 5680
imp 5681 89
+ 1928 234
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 1920 5691
imp 5692 89
imp 5693 89
imp 252 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 3122
imp 5703 89
imp 5704 89
imp 5678 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5645 5719
imp 5720 89
imp 5677 5721
imp 5722 89
imp 5723 186
imp 5670 5724
imp 5645 5725
imp 5641 5726
= 1104 335
imp 5728 89
all 5729
imp 5730 89
= 336 375
imp 5732 89
all 5733
imp 5734 89
imp 5735 1461
= 1104 127
imp 5737 89
all 5738
imp 5739 89
= 1109 337
imp 1796 3398
imp 5742 89
imp 5743 89
imp 5741 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5740 5758
imp 5759 89
imp 5736 5760
imp 5761 89
= 1973 375
imp 5763 89
all 5764
imp 5765 89
imp 5766 191
= 1109 338
imp 2007 3271
imp 5769 89
imp 5770 89
imp 5768 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5731 5785
imp 5786 89
imp 5767 5787
imp 5788 89
imp 5789 186
imp 5762 5790
imp 5731 5791
imp 3463 5792
all 5793
= 113 296
imp 5795 89
all 5796
imp 5797 89
= 1644 112
imp 5799 89
all 5800
imp 5801 89
imp 5802 191
= 1771 299
imp 1685 1848
imp 5805 89
imp 5806 89
imp 5804 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5798 5821
imp 5822 89
imp 5803 5823
imp 5824 89
imp 5825 186
imp 2258 5826
imp 5798 5827
imp 716 5828
all 5829
all 5830
spec 2138 5 3068
spec 5831 112 5832
spec 5794 1 5833
spec 5727 17 5834
mp 583 5835 3068
= 128 335
imp 5837 89
all 5838
imp 5839 89
= 2372 296
imp 5841 89
all 5842
imp 5843 89
imp 3369 5561
imp 5844 5845
= 1104 17
imp 5847 89
all 5848
imp 5849 89
= 1104 5
imp 5851 89
all 5852
imp 5853 89
imp 108 5854
imp 5850 5855
all 5856
spec 125 112 3068
spec 5857 373 5858
spec 5846 6 5859
spec 102 112 3068
mp 5840 5860 5861
mp 5553 5862 5565
mp 5580 5836 5863
mp 5491 5864 3068
imp 2456 3066
= 2742 127
imp 2767 3435
imp 5868 89
imp 5869 89
imp 1258 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5561 5887
imp 5888 89
imp 5866 5889
imp 5890 89
subst 5891 127 6 3068 3068
mp 5637 5865 5892
mp 646 5570 5893
mp 4741 3068 5894
intro 5895
gen 5896
mp 5493 5495 5897
intro 5898
dne 5899
mp 5464 3068 5900
intro 5901
gen 5902
mp 5433 5460 5903
intro 5904
dne 5905
intro 5906
intro 5907
intro 5908
gen 5909
gen 5910
gen 5911
mp 2990 5430 5912
intro 5913
imp 2914 1231
imp 2954 1291
imp 5916 89
imp 5917 89
imp 2920 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 2919 5932
imp 5933 89
imp 5915 5934
imp 5935 89
imp 2978 104
imp 5011 5937
all 5938
= 2910 112
imp 5940 89
all 5941
imp 5942 89
imp 5943 1461
= 113 2908
imp 5945 89
all 5946
imp 5947 89
= 1771 2908
imp 2954 1823
imp 5950 89
imp 5951 89
imp 5949 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5948 5966
imp 5967 89
imp 5944 5968
imp 5969 89
imp 5943 191
imp 2954 1848
imp 5972 89
imp 5973 89
imp 5949 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5948 5988
imp 5989 89
imp 5971 5990
imp 5991 89
imp 5992 104
imp 5970 5993
all 5994
all 5995
spec 1874 2908 3068
spec 5996 0 5997
spec 5939 1 5998
spec 5938 51 5999
mp 2978 6000 3068
spec 1312 2908 3068
mp 5936 6001 6002
intro 6003
gen 6004
mp 2980 5914 6005
intro 6006
= 2528 2527
imp 6008 89
imp 2526 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 2522 6014
imp 6015 89
imp 2518 6016
imp 6017 89
= 5089 234
imp 6019 89
all 6020
imp 6021 89
imp 6022 2060
= 2372 4502
imp 6024 89
all 6025
imp 6026 89
= 2742 3469
imp 5133 2770
imp 6029 89
imp 6030 89
imp 6028 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6027 6045
imp 6046 89
imp 6023 6047
imp 6048 89
imp 2517 3066
+ 4502 1
= 6051 4502
imp 6052 89
imp 2526 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 2522 6058
imp 6059 89
imp 6050 6060
imp 6061 89
imp 5154 121
imp 6062 6063
imp 6049 6064
imp 3228 3066
imp 3268 3438
imp 6067 89
imp 6068 89
imp 3234 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 3233 6083
imp 6084 89
imp 6066 6085
imp 6086 89
= 2551 3002
imp 6088 89
imp 2526 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 2522 6094
imp 6095 89
imp 2549 6096
imp 6097 89
= 3224 17
imp 6099 89
all 6100
imp 6101 89
imp 6102 191
= 25 3002
imp 6104 89
all 6105
imp 6106 89
= 1033 3012
imp 3268 1735
imp 6109 89
imp 6110 89
imp 6108 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6107 6125
imp 6126 89
imp 6103 6127
imp 6128 89
imp 6129 853
imp 6098 6130
imp 6087 6131
all 6132
imp 4270 2060
imp 3339 4245
imp 6135 89
imp 6136 89
imp 4276 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 4275 6151
imp 6152 89
imp 6134 6153
imp 6154 89
= 2551 2811
imp 6156 89
imp 2526 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 2522 6162
imp 6163 89
imp 2549 6164
imp 6165 89
imp 3360 121
imp 6166 6167
imp 6155 6168
all 6169
all 6170
= 336 298
imp 6172 89
all 6173
imp 6174 89
imp 6175 2060
= 3647 127
imp 6177 89
all 6178
imp 6179 89
= 3662 337
imp 3734 2067
imp 6182 89
imp 6183 89
imp 1796 6184
imp 6185 89
imp 6186 89
imp 6181 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6180 6201
imp 6202 89
imp 6176 6203
imp 6204 89
imp 6205 2793
all 6206
all 6207
all 6208
spec 2798 112 3068
spec 6209 2550 6210
spec 6171 5 6211
spec 6133 17 6212
spec 6065 1 6213
mp 2870 6214 3068
nz 51
law 6216
mp 2517 6217 3068
intro 6218
dne 6219
intro 6220
mp 2518 3068 6221
+ 2550 0
= 6223 2550
imp 6224 89
imp 2522 6225
imp 6226 89
spec 6012 0 3068
spec 460 51 3068
mp 2522 3068 6229
+ 2527 0
= 6231 1
= 1 2527
= 2527 1
* 4139 112
= 6235 1
* 51 112
+ 6237 6237
= 6238 1
+ 112 6237
= 6240 113
spec 56 17 3068
refl 5399
law 6243
subst 6241 5395 17 6242 6244
+ 1 6237
= 6238 6246
refl 5396
law 6248
subst 6247 5395 17 6242 6249
subst 6239 5399 5310 6245 6250
spec 4163 17 4170
subst 6236 5396 5310 6251 6252
* 1 112
= 2527 6254
refl 2550
law 6256
subst 6255 236 4139 4190 6257
subst 6234 5392 5310 6253 6258
subst 6233 2550 5310 6259 6257
+ 5310 0
add0 5310
law 6262
+ 1 0
= 6231 6264
refl 6223
law 6266
subst 6265 2550 5310 6259 6267
subst 6232 6261 5310 6263 6268
subst 6232 5310 2550 6260 6269
mp 6224 6230 6270
intro 6271
mp 6227 6228 6272
intro 6273
intro 6274
mp 6015 6222 6275
intro 6276
mp 6018 6215 6277
mp 2901 6278 3068
intro 6279
intro 6280
gen 6281
gen 6282
gen 6283
gen 6284
mp 2907 6007 6285
intro 6286
= 2372 17
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 1577 89
imp 3369 89
= 8 234
imp 6295 89
all 6296
imp 6297 89
imp 6294 6298
spec 1316 112 3068
spec 6299 127 6300
mp 6293 6301 3068
imp 3369 3066
= 233 298
imp 365 3435
imp 6305 89
imp 6306 89
imp 1503 6307
imp 6308 89
imp 6309 89
imp 6304 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6298 6324
imp 6325 89
imp 6303 6326
imp 6327 89
= 6051 375
imp 6329 89
imp 2526 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 2522 6335
imp 6336 89
imp 6050 6337
imp 6338 89
imp 3375 1102
= 25 375
imp 6341 89
all 6342
imp 6343 89
= 1033 327
imp 1094 1190
imp 6346 89
imp 6347 89
imp 2603 6348
imp 6349 89
imp 6350 89
imp 6345 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6344 6365
imp 6366 89
imp 6340 6367
imp 6368 89
= 2568 127
imp 6370 89
all 6371
imp 6372 89
imp 6373 191
= 128 375
imp 6375 89
all 6376
imp 6377 89
= 1467 327
imp 2603 2199
imp 6380 89
imp 6381 89
imp 6379 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6378 6396
imp 6397 89
imp 6374 6398
imp 6399 89
imp 6400 5561
imp 6369 6401
imp 2712 6402
imp 6339 6403
imp 2517 1102
+ 3002 1
= 6406 337
imp 6407 89
imp 2526 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 2522 6413
imp 6414 89
imp 6405 6415
imp 6416 89
= 1097 112
imp 6418 89
all 6419
imp 6420 89
imp 6421 1461
= 113 337
imp 6423 89
all 6424
imp 6425 89
= 1771 253
imp 1147 1823
imp 6428 89
imp 6429 89
imp 6427 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6426 6444
imp 6445 89
imp 6422 6446
imp 6447 89
= 1097 234
imp 6449 89
all 6450
imp 6451 89
imp 6452 191
= 2372 337
imp 6454 89
all 6455
imp 6456 89
= 2742 253
imp 1147 3122
imp 6459 89
imp 6460 89
imp 6458 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6457 6475
imp 6476 89
imp 6453 6477
imp 6478 89
imp 6479 108
imp 6448 6480
imp 2236 6481
imp 6417 6482
all 6483
= 2528 298
imp 6485 89
imp 2526 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 2522 6491
imp 6492 89
imp 2518 6493
imp 6494 89
+ 299 1
= 6496 127
imp 6497 89
all 6498
imp 6499 89
imp 6500 1461
= 128 298
imp 6502 89
all 6503
imp 6504 89
= 1467 1035
= 297 3709
imp 6507 89
all 6508
imp 6509 89
+ 3714 234
= 17 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6510 6516
imp 6517 89
imp 6518 89
imp 3706 6519
imp 6520 89
imp 6521 89
imp 252 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 1547
imp 6531 89
imp 6532 89
imp 6506 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6505 6547
imp 6548 89
imp 6501 6549
imp 6550 89
= 6496 112
imp 6552 89
all 6553
imp 6554 89
imp 6555 191
= 113 298
imp 6557 89
all 6558
imp 6559 89
= 1771 1035
imp 6530 1848
imp 6562 89
imp 6563 89
imp 6561 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6560 6578
imp 6579 89
imp 6556 6580
imp 6581 89
imp 6582 108
imp 6551 6583
imp 132 6584
imp 6495 6585
all 6586
all 6587
= 2528 327
imp 6589 89
imp 2526 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 2522 6595
imp 6596 89
imp 2518 6597
imp 6598 89
+ 1043 1
= 6600 127
imp 6601 89
all 6602
imp 6603 89
imp 6604 1461
= 128 327
imp 6606 89
all 6607
imp 6608 89
= 1467 1156
= 297 4912
imp 6611 89
all 6612
imp 6613 89
+ 4917 234
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6622 89
imp 4909 6623
imp 6624 89
imp 6625 89
imp 252 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 1547
imp 6635 89
imp 6636 89
imp 6610 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6609 6651
imp 6652 89
imp 6605 6653
imp 6654 89
= 6600 112
imp 6656 89
all 6657
imp 6658 89
imp 6659 191
= 113 327
imp 6661 89
all 6662
imp 6663 89
= 1771 1156
imp 6634 1848
imp 6666 89
imp 6667 89
imp 6665 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6664 6682
imp 6683 89
imp 6660 6684
imp 6685 89
imp 6686 108
imp 6655 6687
imp 132 6688
imp 6599 6689
all 6690
all 6691
all 6692
spec 2691 127 3068
spec 6693 1 6694
spec 6588 17 6695
spec 6484 112 6696
spec 6404 5 6697
mp 2539 6698 3068
imp 5253 89
imp 5259 89
imp 6701 587
spec 1316 17 3068
spec 6702 1 6703
= 297 234
imp 6705 89
all 6706
imp 6707 89
spec 181 127 3068
* 236 373
+ 6710 1
= 6711 234
imp 6712 89
all 6713
imp 6714 89
= 297 6710
imp 6716 89
all 6717
imp 6718 89
* 236 335
= 2568 6720
imp 6721 89
all 6722
imp 6723 89
+ 6720 1
= 6725 5
imp 6726 89
all 6727
imp 6728 89
imp 6729 3379
imp 6724 6730
= 1097 17
imp 6732 89
all 6733
imp 6734 89
imp 108 4723
imp 6735 6736
all 6737
* 236 168
spec 125 335 3068
spec 6738 6739 6740
spec 6731 127 6741
imp 2517 191
+ 4724 1
= 6744 375
imp 6745 89
imp 2526 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 2522 6751
imp 6752 89
imp 6743 6753
imp 6754 89
* 236 6
= 2568 6756
imp 6757 89
all 6758
imp 6759 89
imp 6755 6760
imp 2522 6761
= 2391 337
imp 6763 89
imp 646 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 465 6769
imp 6770 89
imp 2506 6771
imp 6772 89
= 1097 2693
imp 6774 89
all 6775
imp 6776 89
imp 6773 6777
imp 465 6778
all 6779
spec 2701 127 3068
spec 6780 236 6781
spec 6762 17 6782
mp 2522 6783 6229
mp 2539 6784 3068
mp 6719 6742 6785
+ 373 373
+ 6787 1
= 6788 234
imp 6789 89
all 6790
imp 6791 89
= 6711 6787
imp 6793 89
all 6794
imp 6795 89
+ 335 335
= 6725 6797
imp 6798 89
all 6799
imp 6800 89
+ 6797 1
= 6802 5
imp 6803 89
all 6804
imp 6805 89
imp 6806 6729
imp 6801 6807
+ 4539 1
= 6809 17
imp 6810 89
all 6811
imp 6812 89
= 6809 5
imp 6814 89
all 6815
imp 6816 89
imp 108 6817
imp 6813 6818
all 6819
+ 168 168
spec 125 6739 3068
spec 6820 6821 6822
spec 6808 127 6823
= 6739 6821
= 6710 1
imp 6826 6729
spec 110 6739 3068
spec 6827 6821 6828
+ 51 5310
+ 51 6830
= 1 6787
= 6787 1
+ 51 17
+ 6834 6834
+ 51 112
+ 6836 6836
= 6837 1
+ 17 6834
+ 51 6839
+ 112 6836
+ 51 6841
= 6842 456
+ 112 456
+ 51 113
= 6844 6845
+ 127 8
+ 5 128
= 6847 6848
all 6849
spec 34 17 3068
spec 6850 51 6851
spec 6846 17 6852
refl 6840
law 6854
subst 6843 6839 6830 6853 6855
+ 6836 1
= 6857 6845
spec 4620 17 4621
spec 6858 6834 6859
subst 6838 6840 6831 6856 6860
+ 6834 168
+ 6836 373
= 6863 6857
= 373 1
+ 1 112
= 113 6866
spec 15 17 3068
spec 6867 51 6868
+ 112 51
= 1 6870
= 6870 1
+ 112 0
s 6873
= 6874 193
add0 17
law 6876
refl 5285
law 6878
subst 6875 5284 17 6877 6879
addS 17 0
law 6881
subst 6872 5285 168 6880 6882
refl 5279
law 6884
subst 6871 5279 168 6883 6885
subst 6865 5279 6834 6869 6886
refl 6862
law 6888
subst 6864 168 6834 6887 6889
+ 1 373
= 6787 6891
refl 6821
law 6893
subst 6892 168 6834 6887 6894
subst 6833 6862 6835 6890 6895
subst 6833 6835 6831 6861 6896
subst 6832 6821 6831 6897 6894
* 4139 6834
* 4139 6836
= 6900 1
* 51 6834
+ 6902 6902
* 51 6836
+ 6904 6904
= 6905 1
+ 6834 6902
+ 6836 6904
= 6908 6857
= 6904 1
+ 4634 5395
+ 4634 6237
= 6912 1
+ 51 5395
+ 51 6237
= 6915 456
refl 6914
law 6917
subst 6916 5395 17 6242 6918
= 6912 6246
refl 6911
law 6921
subst 6920 4634 51 4645 6922
subst 6913 6914 6834 6919 6923
spec 4652 17 4658
subst 6910 6911 6834 6924 6925
refl 6907
law 6927
subst 6909 6902 6834 6926 6928
+ 1 6904
= 6905 6930
refl 6903
law 6932
subst 6931 6902 6834 6926 6933
subst 6906 6907 6835 6929 6934
spec 4163 6834 4170
subst 6901 6903 6835 6935 6936
subst 6901 6835 6831 6861 6937
* 4139 168
* 4139 373
= 6940 4161
refl 6939
law 6942
subst 6941 168 6834 6887 6943
* 1 373
= 6710 6945
refl 6739
law 6947
subst 6946 236 4139 4190 6948
subst 6826 6939 6899 6944 6949
subst 6826 6899 6831 6938 6950
subst 6826 6831 6821 6898 6951
mp 6825 6829 6952
mp 6796 6824 6953
+ 375 5
+ 6955 1
= 6956 234
imp 6957 89
all 6958
imp 6959 89
= 6788 6955
imp 6961 89
all 6962
imp 6963 89
+ 337 17
= 6802 6965
imp 6966 89
all 6967
imp 6968 89
+ 6965 1
= 6970 5
imp 6971 89
all 6972
imp 6973 89
imp 6974 6806
imp 6969 6975
+ 296 296
+ 6977 1
= 6978 17
imp 6979 89
all 6980
imp 6981 89
= 6978 5
imp 6983 89
all 6984
imp 6985 89
imp 108 6986
imp 6982 6987
all 6988
spec 125 6821 3068
spec 6989 2372 6990
spec 6976 127 6991
= 374 375
imp 6993 89
all 6994
imp 6995 89
= 336 337
imp 6997 89
all 6998
imp 6999 89
= 6802 4110
imp 7001 89
all 7002
imp 7003 89
imp 5259 7004
imp 7000 7005
= 297 298
imp 7007 89
all 7008
imp 7009 89
+ 296 17
+ 7011 1
+ 298 5
= 7012 7013
imp 7014 89
all 7015
imp 7016 89
imp 108 7017
imp 7010 7018
all 7019
= 2568 112
imp 7021 89
all 7022
imp 7023 89
+ 376 17
+ 7025 1
= 7026 135
imp 7027 89
all 7028
imp 7029 89
imp 108 7030
imp 7024 7031
all 7032
all 7033
spec 144 168 3068
spec 7034 234 7035
spec 7020 168 7036
spec 7006 1 7037
= 1104 112
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 4012 89
= 7 337
imp 7045 89
all 7046
imp 7047 89
imp 7044 7048
spec 780 234 3068
spec 7049 17 7050
mp 7043 7051 3068
mp 6996 7038 7052
mp 5253 7053 3068
mp 6964 6992 7054
= 6955 1
imp 7056 6974
spec 110 2372 3068
spec 7057 127 7058
mp 2373 7059 3068
mp 6960 7055 7060
mp 6792 6954 7061
mp 6715 6786 7062
mp 6708 6709 7063
intro 7064
mp 6700 6704 7065
mp 504 6699 7066
= 297 375
imp 7068 89
all 7069
imp 7070 89
imp 7071 3066
= 1104 234
imp 7073 89
all 7074
imp 7075 89
= 1109 298
imp 1503 3438
imp 7078 89
imp 7079 89
imp 7077 7080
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
imp 7076 7094
imp 7095 89
imp 7072 7096
imp 7097 89
= 6955 234
= 2568 337
imp 7100 89
all 7101
imp 7102 89
imp 7103 191
= 3468 375
imp 7105 89
all 7106
imp 7107 89
= 3485 327
imp 2603 3617
imp 7110 89
imp 7111 89
imp 7109 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7108 7126
imp 7127 89
imp 7104 7128
imp 7129 89
imp 3375 191
imp 2603 1735
imp 7132 89
imp 7133 89
imp 6345 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 6344 7148
imp 7149 89
imp 7131 7150
imp 7151 89
imp 7130 7152
imp 7099 7153
= 4110 375
= 1097 298
imp 7156 89
all 7157
imp 7158 89
imp 7159 191
= 3647 337
imp 7161 89
all 7162
imp 7163 89
= 3662 253
imp 1147 3805
imp 7166 89
imp 7167 89
imp 7165 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7164 7182
imp 7183 89
imp 7160 7184
imp 7185 89
imp 6735 191
= 25 337
imp 7188 89
all 7189
imp 7190 89
= 1033 253
imp 1147 1735
imp 7193 89
imp 7194 89
imp 7192 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7191 7209
imp 7210 89
imp 7187 7211
imp 7212 89
imp 7186 7213
imp 7155 7214
all 7215
= 18 337
= 6496 17
imp 7218 89
all 7219
imp 7220 89
imp 7221 191
= 25 298
imp 7223 89
all 7224
imp 7225 89
= 1033 1035
imp 6530 1735
imp 7228 89
imp 7229 89
imp 7227 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7226 7244
imp 7245 89
imp 7222 7246
imp 7247 89
imp 6582 7248
imp 7217 7249
all 7250
all 7251
spec 2739 127 3068
spec 7252 234 7253
spec 7216 1 7254
spec 7154 112 7255
mp 2373 7256 3068
mp 7098 7257 3068
mp 6328 7067 7258
mp 2258 7259 3068
mp 4235 3068 7260
intro 7261
gen 7262
mp 2375 6302 7263
intro 7264
dne 7265
mp 121 3068 7266
intro 7267
imp 7071 191
imp 1503 3271
imp 7270 89
imp 7271 89
imp 7077 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7076 7286
imp 7287 89
imp 7269 7288
imp 7289 89
imp 7290 191
imp 7071 7291
imp 7152 191
imp 3375 7293
all 7294
spec 1760 112 3068
spec 7295 127 7296
spec 7292 17 7297
mp 1577 7298 3068
mp 2791 7299 3068
refl 17
law 7301
subst 2405 17 0 7300 7302
spec 97 1 3068
subst 204 0 17 7303 7304
mp 121 3068 7305
intro 7306
mp 6293 7268 7307
intro 7308
dne 7309
mp 121 3068 7310
intro 7311
imp 2683 853
imp 7098 7313
imp 7042 7314
imp 2539 7315
= 3468 127
imp 7317 89
all 7318
imp 7319 89
imp 7103 1461
imp 2603 4798
imp 7322 89
imp 7323 89
imp 7109 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7108 7338
imp 7339 89
imp 7321 7340
imp 7341 89
imp 6400 108
imp 7342 7343
imp 7320 7344
imp 6339 7345
all 7346
= 2528 337
imp 7348 89
imp 2526 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 2522 7354
imp 7355 89
imp 2518 7356
imp 7357 89
= 3647 112
imp 7359 89
all 7360
imp 7361 89
imp 7159 1461
imp 1147 3737
imp 7364 89
imp 7365 89
imp 7165 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7164 7380
imp 7381 89
imp 7363 7382
imp 7383 89
imp 6421 191
imp 1147 1848
imp 7386 89
imp 7387 89
imp 6427 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 6426 7402
imp 7403 89
imp 7385 7404
imp 7405 89
imp 7406 108
imp 7384 7407
imp 7362 7408
imp 7358 7409
all 7410
all 7411
all 6588
spec 2691 112 3068
spec 7413 127 7414
spec 7412 5 7415
spec 7347 17 7416
spec 7316 1 7417
mp 2562 7418 3068
mp 6291 7419 3068
mp 2791 7420 3068
mp 2734 7421 3068
mp 121 3068 7422
intro 7423
mp 6292 7312 7424
intro 7425
dne 7426
intro 7427
intro 7428
intro 7429
gen 7430
gen 7431
gen 7432
gen 7433
gen 7434
mp 2799 6287 7435
intro 7436
= 374 340
imp 7438 89
all 7439
imp 7440 89
+ 345 112
= 17 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 89
imp 334 7450
imp 7451 89
imp 7452 89
imp 252 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
spec 1031 112 3068
imp 6373 2060
imp 2603 2324
imp 7466 89
imp 7467 89
imp 6379 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 6378 7482
imp 7483 89
imp 7465 7484
imp 7485 89
imp 6452 3066
imp 1147 5870
imp 7488 89
imp 7489 89
imp 6458 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 6457 7504
imp 7505 89
imp 7487 7506
imp 7507 89
* 64 112
= 7509 17
+ 127 234
= 7511 375
+ 234 375
= 7513 337
= 2568 1513
imp 7515 89
all 7516
imp 7517 89
+ 1518 375
= 17 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7518 7524
imp 7525 89
imp 7526 89
imp 1510 7527
imp 7528 89
imp 7529 89
imp 252 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
= 374 1045
imp 7539 89
all 7540
imp 7541 89
+ 1050 112
= 17 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7542 7548
imp 7549 89
imp 7550 89
imp 1042 7551
imp 7552 89
imp 7553 89
imp 252 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
= 1095 112
= 6496 375
imp 7564 89
all 7565
imp 7566 89
imp 7567 1102
= 1104 298
imp 7569 89
all 7570
imp 7571 89
= 1109 1035
imp 6530 1193
imp 7574 89
imp 7575 89
imp 7573 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7572 7590
imp 7591 89
imp 7568 7592
imp 7593 89
imp 7563 7594
imp 7562 7595
imp 1094 7596
imp 7538 7597
imp 7514 7598
+ 375 337
= 7600 298
= 1097 1478
imp 7602 89
all 7603
imp 7604 89
+ 1483 337
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
imp 7613 89
imp 1475 7614
imp 7615 89
imp 7616 89
imp 252 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
= 374 1513
imp 7626 89
all 7627
imp 7628 89
+ 1518 112
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7629 7635
imp 7636 89
imp 7637 89
imp 1510 7638
imp 7639 89
imp 7640 89
imp 252 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
= 1539 127
= 6600 337
imp 7651 89
all 7652
imp 7653 89
imp 7654 3993
= 3468 327
imp 7656 89
all 7657
imp 7658 89
= 3485 1156
* 59 327
= 7661 17
imp 7662 89
imp 403 7663
imp 7664 89
imp 7665 89
imp 3545 7666
imp 7667 89
imp 7668 89
imp 6634 7669
imp 7670 89
imp 7671 89
imp 7660 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7659 7686
imp 7687 89
imp 7655 7688
imp 7689 89
imp 7650 7690
imp 7649 7691
imp 1820 7692
imp 7625 7693
imp 7601 7694
all 7695
+ 337 298
= 7697 327
= 374 1478
imp 7699 89
all 7700
imp 7701 89
+ 1483 112
= 17 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 7710 89
imp 1475 7711
imp 7712 89
imp 7713 89
imp 252 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
+ 1511 1
= 7723 298
imp 7724 89
all 7725
imp 7726 89
= 375 0
imp 7727 7728
= 3647 253
imp 7730 89
all 7731
imp 7732 89
= 3662 1119
= 169 4438
imp 7735 89
all 7736
imp 7737 89
imp 7738 292
all 7739
all 7740
s 3664
* 7742 5
s 7743
= 297 7744
imp 7745 89
all 7746
imp 7747 89
* 1 7744
+ 7749 234
= 17 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7748 7755
imp 7756 89
imp 7757 89
imp 7741 7758
imp 7759 89
imp 7760 89
imp 252 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
* 59 253
= 7770 17
imp 7771 89
imp 403 7772
imp 7773 89
imp 7774 89
imp 3734 7775
imp 7776 89
imp 7777 89
imp 7769 7778
imp 7779 89
imp 7780 89
imp 7734 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7733 7795
imp 7796 89
imp 7729 7797
imp 7798 89
imp 2063 7799
imp 7722 7800
imp 1538 7801
imp 2603 7802
imp 7698 7803
all 7804
all 7805
+ 1476 1
= 7807 327
imp 7808 89
all 7809
imp 7810 89
= 337 0
imp 7811 7812
= 4896 1035
imp 7814 89
all 7815
imp 7816 89
= 4901 1148
v n19
= 169 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 292
all 7824
all 7825
s 3847
* 7827 5
s 7828
= 297 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 234
= 17 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
imp 7842 89
imp 7826 7843
imp 7844 89
imp 7845 89
imp 252 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
* 59 1035
= 7855 17
imp 7856 89
imp 403 7857
imp 7858 89
imp 7859 89
imp 4937 7860
imp 7861 89
imp 7862 89
imp 7854 7863
imp 7864 89
imp 7865 89
imp 7818 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7817 7880
imp 7881 89
imp 7813 7882
imp 7883 89
imp 3431 7884
imp 403 7885
imp 2767 7886
imp 1147 7887
imp 6458 7888
all 7889
all 7890
all 7891
+ 1157 1
= 7893 253
imp 7894 89
all 7895
imp 7896 89
imp 7897 1102
+ 253 1
= 7899 1156
imp 7900 89
all 7901
imp 7902 89
+ 1119 112
= 7904 1111
v n20
= 169 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 292
all 7911
all 7912
s 4438
* 7914 5
s 7915
= 297 7916
imp 7917 89
all 7918
imp 7919 89
* 1 7916
+ 7921 234
= 17 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7920 7927
imp 7928 89
imp 7929 89
imp 7913 7930
imp 7931 89
imp 7932 89
imp 252 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
= 336 7744
imp 7942 89
all 7943
imp 7944 89
+ 7749 127
= 17 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7945 7951
imp 7952 89
imp 7953 89
imp 7741 7954
imp 7955 89
imp 7956 89
imp 252 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 1190
imp 7966 89
imp 7967 89
imp 7941 7968
imp 7969 89
imp 7970 89
imp 7905 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7903 7985
imp 7986 89
imp 7898 7987
imp 7988 89
imp 1096 7989
imp 403 7990
imp 1184 7991
imp 6530 7992
imp 7573 7993
all 7994
all 7995
all 7996
all 7997
= 1033 1156
+ 1120 1
= 8000 375
imp 8001 89
all 8002
imp 8003 89
imp 8004 1102
= 1104 1119
imp 8006 89
all 8007
imp 8008 89
= 1109 3664
v n21
= 169 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 292
all 8016
all 8017
s 7819
* 8019 5
s 8020
= 297 8021
imp 8022 89
all 8023
imp 8024 89
* 1 8021
+ 8026 234
= 17 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8025 8032
imp 8033 89
imp 8034 89
imp 8018 8035
imp 8036 89
imp 8037 89
imp 252 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 1193
imp 8047 89
imp 8048 89
imp 8010 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8009 8063
imp 8064 89
imp 8005 8065
imp 8066 89
imp 1096 8067
imp 403 8068
imp 1094 8069
imp 6634 8070
imp 7999 8071
all 8072
all 8073
all 8074
all 8075
all 8076
spec 1225 375 3068
spec 8077 127 8078
spec 7998 112 8079
spec 7892 234 8080
spec 7806 17 8081
spec 7696 1 8082
spec 7599 5 8083
= 7513 1
+ 375 234
= 1 8086
spec 4101 127 4102
refl 1686
law 8089
subst 8087 1686 7511 8088 8090
subst 8085 1686 375 3068 8091
mp 7512 8084 8092
mp 1070 8093 3068
mp 7461 8094 3068
mp 1094 8095 3068
* 5 17
* 8097 127
= 8098 1
* 59 112
= 1686 375
imp 1101 3066
imp 1147 3438
imp 8103 89
imp 8104 89
imp 1110 8105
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
imp 1108 8119
imp 8120 89
imp 8102 8121
imp 8122 89
= 6496 337
imp 8124 89
all 8125
imp 8126 89
imp 8127 1102
= 3468 298
imp 8129 89
all 8130
imp 8131 89
= 3485 1035
imp 6530 3548
imp 8134 89
imp 8135 89
imp 8133 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8132 8150
imp 8151 89
imp 8128 8152
imp 8153 89
= 8086 337
= 374 301
imp 8156 89
all 8157
imp 8158 89
+ 306 112
= 17 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8159 8165
imp 8166 89
imp 8167 89
imp 295 8168
imp 8169 89
imp 8170 89
imp 252 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
* 70 127
= 8180 112
imp 8179 8181
imp 1070 8182
imp 7538 8183
imp 8155 8184
imp 8154 8185
= 6600 298
imp 8187 89
all 8188
imp 8189 89
imp 8190 3993
= 3647 327
imp 8192 89
all 8193
imp 8194 89
= 3662 1156
imp 3734 7666
imp 8197 89
imp 8198 89
imp 6634 8199
imp 8200 89
imp 8201 89
imp 8196 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8195 8216
imp 8217 89
imp 8191 8218
imp 8219 89
+ 337 375
= 8221 298
imp 7562 7650
imp 1538 8223
imp 7625 8224
imp 8222 8225
imp 8220 8226
all 8227
= 7723 327
imp 8229 89
all 8230
imp 8231 89
imp 8232 7728
= 4896 253
imp 8234 89
all 8235
imp 8236 89
= 4901 1119
imp 4937 7775
imp 8239 89
imp 8240 89
imp 7769 8241
imp 8242 89
imp 8243 89
imp 8238 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8237 8258
imp 8259 89
imp 8233 8260
imp 8261 89
+ 298 337
= 8263 327
imp 7649 2063
imp 2767 8265
imp 2603 8266
imp 8264 8267
imp 8262 8268
all 8269
all 8270
= 7807 253
imp 8272 89
all 8273
imp 8274 89
imp 8275 7812
= 7899 1035
imp 8277 89
all 8278
imp 8279 89
= 7904 1148
imp 7965 7860
imp 8282 89
imp 8283 89
imp 7854 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8280 8301
imp 8302 89
imp 8276 8303
imp 8304 89
imp 403 3431
imp 1184 8306
imp 1147 8307
imp 1110 8308
imp 8305 8309
all 8310
all 8311
all 8312
= 7893 1035
imp 8314 89
all 8315
imp 8316 89
imp 8317 1102
+ 1035 1
= 8319 1156
imp 8320 89
all 8321
imp 8322 89
+ 1148 112
= 8324 1111
= 336 7829
imp 8326 89
all 8327
imp 8328 89
+ 7834 127
= 17 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8329 8335
imp 8336 89
imp 8337 89
imp 7826 8338
imp 8339 89
imp 8340 89
imp 252 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 1190
imp 8350 89
imp 8351 89
imp 7941 8352
imp 8353 89
imp 8354 89
imp 8325 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8323 8369
imp 8370 89
imp 8318 8371
imp 8372 89
imp 3545 1443
imp 6530 8374
imp 8133 8375
imp 8373 8376
all 8377
all 8378
all 8379
all 8380
imp 6634 1444
imp 7999 8382
imp 8067 8383
all 8384
all 8385
all 8386
all 8387
all 8388
spec 1453 375 3068
spec 8389 234 8390
spec 8381 112 8391
spec 8313 127 8392
spec 8271 17 8393
spec 8228 5 8394
spec 8186 1 8395
mp 8123 8396 3068
mp 8101 8397 3068
mp 1070 8398 3068
mp 1094 8399 3068
mp 7461 8400 3068
* 5 112
* 1 8402
* 69 127
= 1 8404
= 8404 1
* 8097 1
* 5 70
= 8407 8408
spec 86 1 3068
spec 85 5 8410
spec 8409 112 8411
* 1 127
= 8404 8413
= 70 5413
spec 66 5 3068
spec 8415 1 8416
refl 8100
law 8418
subst 8414 59 64 8417 8419
subst 8406 7509 8403 8412 8420
subst 8405 8100 8403 8421 8419
subst 8099 8403 8100 8422 8412
subst 8099 8100 17 8401 8423
mp 7510 8096 8424
mp 7508 3068 8425
intro 8426
gen 8427
mp 7463 7464 8428
intro 8429
dne 8430
mp 7486 3068 8431
intro 8432
gen 8433
mp 7463 7464 8434
intro 8435
dne 8436
mp 2258 3068 8437
intro 8438
gen 8439
mp 7463 7464 8440
intro 8441
dne 8442
intro 8443
intro 8444
gen 8445
gen 8446
gen 8447
gen 8448
mp 2740 7437 8449
intro 8450
mp 2507 3068 3068
intro 8452
intro 8453
mp 2509 3068 8454
intro 8455
dne 8456
mp 465 8457 3068
* 112 168
= 336 8459
imp 8460 89
all 8461
imp 8462 89
+ 5 572
s 8464
+ 8465 1
= 8466 8459
imp 8467 89
all 8468
imp 8469 89
= 336 8465
imp 8471 89
all 8472
imp 8473 89
+ 17 2447
s 8475
= 297 8476
imp 8477 89
all 8478
imp 8479 89
+ 8476 1
= 8481 5
imp 8482 89
all 8483
imp 8484 89
imp 8485 3369
imp 8480 8486
+ 1 69
s 8488
spec 3382 8489 3383
spec 8487 2693 8490
= 373 8489
= 335 1
imp 8493 3369
spec 110 373 3068
spec 8494 8489 8495
= 335 193
= 127 1
= 668 1
+ 1 8097
= 1 8464
= 8464 8
= 478 6254
spec 66 17 3068
spec 8503 5 8504
refl 8488
law 8506
subst 8502 69 8097 8505 8507
subst 8501 8488 8500 8508 8507
+ 8097 1
* 17 112
+ 8511 1
+ 1 8511
= 8512 8513
spec 15 8097 3068
spec 8514 1 8515
= 668 13
refl 2391
law 8518
subst 8517 69 8097 8505 8519
subst 8499 8510 8500 8516 8520
subst 8499 8500 8488 8509 8521
= 1 668
subst 8523 2391 112 3068 8519
subst 8498 2391 8488 8522 8524
refl 373
law 8526
subst 8497 112 8488 8525 8527
mp 8492 8496 8528
mp 8474 8491 8529
+ 112 572
+ 8531 1
= 8532 8459
imp 8533 89
all 8534
imp 8535 89
= 8466 8531
imp 8537 89
all 8538
imp 8539 89
+ 127 2447
= 8481 8541
imp 8542 89
all 8543
imp 8544 89
+ 8541 1
= 8546 5
imp 8547 89
all 8548
imp 8549 89
imp 8550 8485
imp 8545 8551
* 234 127
+ 112 8553
s 8554
+ 8555 1
= 8556 17
imp 8557 89
all 8558
imp 8559 89
= 8556 5
imp 8561 89
all 8562
imp 8563 89
imp 108 8564
imp 8560 8565
all 8566
+ 17 69
spec 125 8489 3068
spec 8567 8568 8569
spec 8552 2693 8570
= 2481 572
imp 8572 89
all 8573
imp 8574 89
+ 2447 1
= 8576 5
imp 8577 89
all 8578
imp 8579 89
= 8481 5360
imp 8581 89
all 8582
imp 8583 89
imp 8580 8584
imp 5468 8585
+ 112 17
s 8587
+ 8588 1
= 8589 698
imp 8590 89
all 8591
imp 8592 89
imp 108 8593
imp 2446 8594
all 8595
spec 2053 1 3068
spec 2052 17 8597
spec 8596 69 8598
spec 8586 69 8599
mp 646 8600 3068
spec 92 69 3068
mp 8575 8601 8602
mp 8540 8571 8603
= 8568 2693
= 8531 1
imp 8606 8550
spec 110 8568 3068
spec 8607 2693 8608
+ 8097 17
= 1 8459
= 8459 1
* 17 4164
* 112 6834
= 8614 1
+ 17 8097
spec 6867 8097 6868
* 17 51
+ 8618 69
* 112 51
+ 8620 572
= 8621 1
= 8531 113
refl 8568
law 8624
subst 8623 69 8097 8505 8625
+ 1 572
= 8621 8627
spec 53 17 3068
refl 8619
law 8630
subst 8628 8618 17 8629 8631
subst 8622 8568 8616 8626 8632
* 112 456
+ 8620 478
= 8634 8635
* 127 8
* 127 1
+ 2457 8638
= 8637 8639
all 8640
spec 74 17 3068
spec 8641 51 8642
spec 8636 5 8643
subst 8615 8619 8616 8633 8644
subst 8615 8616 8610 8617 8645
= 8459 478
refl 2693
law 8648
subst 8647 6 4164 5306 8649
subst 8612 8613 8610 8646 8650
subst 8611 2693 8610 8651 8649
subst 8606 8616 8610 8617 8626
subst 8606 8610 2693 8652 8653
mp 8605 8609 8654
mp 8536 8604 8655
mp 8470 8530 8656
intro 8657
mp 2392 3068 3068
intro 8659
intro 8660
mp 2394 3068 8661
intro 8662
dne 8663
mp 2392 8658 8664
intro 8665
mp 646 3068 3068
intro 8667
intro 8668
mp 2394 3068 8669
intro 8670
dne 8671
mp 646 8666 8672
intro 8673
mp 2395 8674 3068
mp 8463 3068 8675
intro 8676
gen 8677
mp 2397 8458 8678
intro 8679
dne 8680
intro 8681
intro 8682
gen 8683
gen 8684
gen 8685
mp 2702 8451 8686
intro 8687
= 2568 698
imp 8689 89
all 8690
imp 8691 89
imp 8692 1461
+ 698 1
= 8694 375
imp 8695 89
all 8696
imp 8697 89
+ 298 127
+ 8699 112
= 8700 327
+ 1119 327
= 169 8702
imp 8703 89
all 8704
imp 8705 89
imp 8706 292
all 8707
all 8708
+ 1035 337
s 8710
* 8711 5
s 8712
= 336 8713
imp 8714 89
all 8715
imp 8716 89
* 1 8713
+ 8718 127
= 17 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8717 8724
imp 8725 89
imp 8726 89
imp 8709 8727
imp 8728 89
imp 8729 89
imp 252 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 1544
imp 8739 89
imp 8740 89
imp 2603 8741
imp 8742 89
imp 8743 89
imp 8701 8744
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
imp 8698 8758
imp 8759 89
imp 8693 8760
imp 8761 89
= 8694 127
imp 8763 89
all 8764
imp 8765 89
+ 375 17
+ 8767 1
= 8768 234
imp 8769 89
all 8770
imp 8771 89
= 1097 8767
imp 8773 89
all 8774
imp 8775 89
imp 8776 191
= 8768 337
imp 8778 89
all 8779
imp 8780 89
+ 327 234
+ 8782 112
= 8783 253
+ 1148 253
= 169 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 292
all 8790
all 8791
+ 1156 298
s 8793
* 8794 5
s 8795
= 336 8796
imp 8797 89
all 8798
imp 8799 89
* 1 8796
+ 8801 127
= 17 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8800 8807
imp 8808 89
imp 8809 89
imp 8792 8810
imp 8811 89
imp 8812 89
imp 252 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 1618
imp 8822 89
imp 8823 89
imp 1147 8824
imp 8825 89
imp 8826 89
imp 8784 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8781 8841
imp 8842 89
imp 8777 8843
imp 8844 89
imp 8845 853
imp 8772 8846
= 6970 375
imp 8848 89
all 8849
imp 8850 89
= 6496 6965
imp 8852 89
all 8853
imp 8854 89
imp 8855 191
= 6970 298
imp 8857 89
all 8858
imp 8859 89
+ 253 234
+ 8861 112
= 8862 1035
+ 1111 253
= 169 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 292
all 8869
all 8870
+ 1119 298
s 8872
* 8873 5
s 8874
= 336 8875
imp 8876 89
all 8877
imp 8878 89
* 1 8875
+ 8880 127
= 17 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8879 8886
imp 8887 89
imp 8888 89
imp 8871 8889
imp 8890 89
imp 8891 89
imp 252 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 1618
imp 8901 89
imp 8902 89
imp 6530 8903
imp 8904 89
imp 8905 89
imp 8863 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8860 8920
imp 8921 89
imp 8856 8922
imp 8923 89
imp 8924 5561
imp 8851 8925
all 8926
imp 4715 2060
= 2372 375
imp 8929 89
all 8930
imp 8931 89
= 2742 327
imp 2603 2770
imp 8934 89
imp 8935 89
imp 8933 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8932 8950
imp 8951 89
imp 8928 8952
imp 8953 89
imp 1101 191
imp 1147 3271
imp 8956 89
imp 8957 89
imp 1110 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 1108 8972
imp 8973 89
imp 8955 8974
imp 8975 89
+ 298 17
+ 8977 1
= 8978 337
imp 8979 89
all 8980
imp 8981 89
= 6600 8977
imp 8983 89
all 8984
imp 8985 89
imp 8986 191
= 8978 327
imp 8988 89
all 8989
imp 8990 89
+ 1035 234
+ 8992 112
= 8993 1156
+ 3664 253
= 169 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 292
all 9000
all 9001
+ 1148 298
s 9003
* 9004 5
s 9005
= 336 9006
imp 9007 89
all 9008
imp 9009 89
* 1 9006
+ 9011 127
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9010 9017
imp 9018 89
imp 9019 89
imp 9002 9020
imp 9021 89
imp 9022 89
imp 252 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 1618
imp 9032 89
imp 9033 89
imp 6634 9034
imp 9035 89
imp 9036 89
imp 8994 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 8991 9051
imp 9052 89
imp 8987 9053
imp 9054 89
imp 9055 121
imp 8982 9056
all 9057
all 9058
imp 8976 9059
imp 6417 9060
= 2551 298
imp 9062 89
imp 2526 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 2522 9068
imp 9069 89
imp 2549 9070
imp 9071 89
imp 8127 191
imp 6530 3617
imp 9074 89
imp 9075 89
imp 8133 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 8132 9090
imp 9091 89
imp 9073 9092
imp 9093 89
+ 327 17
+ 9095 1
= 9096 127
imp 9097 89
all 9098
imp 9099 89
= 7723 9095
imp 9101 89
all 9102
imp 9103 89
imp 9104 191
= 9096 253
imp 9106 89
all 9107
imp 9108 89
+ 1156 234
+ 9110 112
= 9111 1119
+ 3847 253
= 169 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 292
all 9118
all 9119
+ 1111 298
s 9121
* 9122 5
s 9123
= 336 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 127
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
imp 9137 89
imp 9120 9138
imp 9139 89
imp 9140 89
imp 252 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 1618
imp 9150 89
imp 9151 89
imp 7769 9152
imp 9153 89
imp 9154 89
imp 9112 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9109 9169
imp 9170 89
imp 9105 9171
imp 9172 89
imp 9173 121
imp 9100 9174
all 9175
all 9176
imp 9094 9177
imp 9072 9178
all 9179
= 2551 327
imp 9181 89
imp 2526 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 2522 9187
imp 9188 89
imp 2549 9189
imp 9190 89
= 7807 2146
imp 9192 89
all 9193
imp 9194 89
imp 9195 191
= 2563 1035
imp 9197 89
all 9198
imp 9199 89
= 2578 1148
imp 7854 2630
imp 9202 89
imp 9203 89
imp 9201 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9200 9218
imp 9219 89
imp 9196 9220
imp 9221 89
imp 9222 121
imp 2567 9223
all 9224
all 9225
imp 6686 9226
imp 9191 9227
all 9228
all 9229
spec 2660 234 3068
spec 9230 127 9231
spec 9180 112 9232
spec 9061 17 9233
mp 6339 9234 3068
mp 8954 9235 3068
spec 8927 1 9236
spec 8847 5 9237
= 698 1
= 8768 5
imp 9240 89
all 9241
imp 9242 89
imp 9239 9243
spec 110 128 3068
spec 9244 112 9245
mp 129 9246 3068
mp 8766 9238 9247
imp 4723 2060
= 8 337
imp 9250 89
all 9251
imp 9252 89
= 233 253
imp 1147 5061
imp 9255 89
imp 9256 89
imp 9254 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9253 9271
imp 9272 89
imp 9249 9273
imp 9274 89
= 1 698
refl 128
law 9277
subst 9276 128 112 3068 9278
subst 9275 112 128 9279 3068
mp 8762 9248 9280
mp 117 3068 9281
intro 9282
gen 9283
mp 131 3068 9284
intro 9285
dne 9286
intro 9287
intro 9288
intro 9289
intro 9290
gen 9291
gen 9292
gen 9293
gen 9294
gen 9295
mp 2692 8688 9296
intro 9297
+ 234 168
+ 9299 1
= 9300 127
imp 9301 89
all 9302
imp 9303 89
= 2568 9299
imp 9305 89
all 9306
imp 9307 89
imp 9308 191
= 9300 375
imp 9310 89
all 9311
imp 9312 89
+ 298 296
+ 9314 112
= 9315 327
+ 1119 1511
= 169 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 292
all 9322
all 9323
+ 1035 299
s 9325
* 9326 5
s 9327
= 336 9328
imp 9329 89
all 9330
imp 9331 89
* 1 9328
+ 9333 127
= 17 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9332 9339
imp 9340 89
imp 9341 89
imp 9324 9342
imp 9343 89
imp 9344 89
imp 252 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 1618
imp 9354 89
imp 9355 89
imp 2603 9356
imp 9357 89
imp 9358 89
imp 9316 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9313 9373
imp 9374 89
imp 9309 9375
imp 9376 89
imp 9377 121
imp 9304 9378
all 9379
imp 2654 9380
all 9381
+ 127 0
+ 9383 1
= 9384 112
imp 9385 89
all 9386
imp 9387 89
= 297 9383
imp 9389 89
all 9390
imp 9391 89
imp 9392 191
= 9384 234
imp 9394 89
all 9395
imp 9396 89
+ 337 0
+ 9398 112
= 9399 298
+ 1156 0
= 169 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 292
all 9406
all 9407
+ 253 0
s 9409
* 9410 5
s 9411
= 336 9412
imp 9413 89
all 9414
imp 9415 89
* 1 9412
+ 9417 127
= 17 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9416 9423
imp 9424 89
imp 9425 89
imp 9408 9426
imp 9427 89
imp 9428 89
imp 252 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 1618
imp 9438 89
imp 9439 89
imp 1503 9440
imp 9441 89
imp 9442 89
imp 9400 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9397 9457
imp 9458 89
imp 9393 9459
imp 9460 89
imp 9461 108
imp 9388 9462
all 9463
ind 2654
imp 2464 121
spec 110 5 3068
spec 9466 1 9467
imp 1460 191
imp 1503 2199
imp 9470 89
imp 9471 89
imp 1468 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 1466 9486
imp 9487 89
imp 9469 9488
imp 9489 89
imp 4715 191
imp 2603 3122
imp 9492 89
imp 9493 89
imp 8933 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 8932 9508
imp 9509 89
imp 9491 9510
imp 9511 89
imp 9512 2464
imp 8954 9513
imp 1101 1461
imp 1147 3398
imp 9516 89
imp 9517 89
imp 1110 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 1108 9532
imp 9533 89
imp 9515 9534
imp 9535 89
imp 8976 104
imp 9536 9537
all 9538
imp 6555 1461
imp 6530 1823
imp 9541 89
imp 9542 89
imp 6561 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 6560 9557
imp 9558 89
imp 9540 9559
imp 9560 89
imp 6582 104
imp 9561 9562
all 9563
all 9564
spec 1874 127 3068
spec 9565 112 9566
spec 9539 5 9567
spec 9514 1 9568
mp 1568 9569 3068
imp 3379 1461
= 8 375
imp 9572 89
all 9573
imp 9574 89
= 233 327
imp 365 1544
imp 9577 89
imp 9578 89
imp 2603 9579
imp 9580 89
imp 9581 89
imp 9576 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9575 9596
imp 9597 89
imp 9571 9598
imp 9599 89
add0 112
law 9601
subst 9600 6873 112 9602 3068
mp 9490 9570 9603
mp 104 9468 9604
intro 9605
intro 9606
gen 9607
mp 9464 9465 9608
= 1097 1771
imp 9610 89
all 9611
imp 9612 89
imp 9613 191
+ 1771 1
= 9615 337
imp 9616 89
all 9617
imp 9618 89
+ 327 375
+ 9620 112
= 9621 253
+ 1148 1035
= 169 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 292
all 9628
all 9629
+ 1156 327
s 9631
* 9632 5
s 9633
= 336 9634
imp 9635 89
all 9636
imp 9637 89
* 1 9634
+ 9639 127
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9638 9645
imp 9646 89
imp 9647 89
imp 9630 9648
imp 9649 89
imp 9650 89
imp 252 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 1618
imp 9660 89
imp 9661 89
imp 1147 9662
imp 9663 89
imp 9664 89
imp 9622 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9619 9679
imp 9680 89
imp 9614 9681
imp 9682 89
imp 9683 89
all 9684
imp 7248 89
all 9686
imp 9687 89
spec 2041 234 3068
spec 9688 5360 9689
imp 108 5561
imp 6291 9691
spec 5857 1 5858
spec 9692 5 9693
= 9615 234
imp 9695 89
all 9696
imp 9697 89
+ 337 127
+ 9699 1
= 9700 375
imp 9701 89
all 9702
imp 9703 89
= 6496 9699
imp 9705 89
all 9706
imp 9707 89
imp 9708 191
= 9700 298
imp 9710 89
all 9711
imp 9712 89
+ 253 337
+ 9714 112
= 9715 1035
+ 1111 1156
= 169 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 292
all 9722
all 9723
s 2160
* 9725 5
s 9726
= 336 9727
imp 9728 89
all 9729
imp 9730 89
* 1 9727
+ 9732 127
= 17 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9731 9738
imp 9739 89
imp 9740 89
imp 9724 9741
imp 9742 89
imp 9743 89
imp 252 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 1618
imp 9753 89
imp 9754 89
imp 6530 9755
imp 9756 89
imp 9757 89
imp 9716 9758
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
imp 9769 89
all 9770
imp 9771 89
imp 9713 9772
imp 9773 89
imp 9709 9774
imp 9775 89
imp 9776 5561
imp 9704 9777
spec 9778 1 3068
s 1771
+ 9780 1
= 9781 234
imp 9782 89
all 9783
imp 9784 89
= 9615 9780
imp 9786 89
all 9787
imp 9788 89
s 9699
= 9700 9790
imp 9791 89
all 9792
imp 9793 89
+ 9790 1
= 9795 5
imp 9796 89
all 9797
imp 9798 89
= 9700 5
imp 9800 89
all 9801
imp 9802 89
imp 9799 9803
imp 9794 9804
+ 2158 1
= 9806 17
imp 9807 89
all 9808
imp 9809 89
= 9806 5
imp 9811 89
all 9812
imp 9813 89
imp 108 9814
imp 9810 9815
all 9816
spec 125 2146 3068
spec 9817 2147 9818
spec 9805 127 9819
spec 102 2146 3068
mp 9789 9820 9821
+ 375 373
= 9823 1
+ 17 234
+ 51 9825
= 1 9780
= 9780 1
+ 9825 51
+ 112 375
+ 9830 51
= 9831 1
+ 17 4083
spec 6846 234 6852
+ 17 4095
+ 112 4097
= 9836 113
refl 9835
law 9838
subst 9837 4095 4083 4103 9839
+ 9830 1
+ 112 1104
= 9841 9842
+ 5360 1
= 9844 6847
all 9845
spec 23 17 3068
spec 9846 234 9847
spec 9843 51 9848
subst 9832 9835 9833 9840 9849
subst 9832 9833 9826 9834 9850
s 9825
= 1 9831
+ 9825 0
s 9854
+ 9830 0
s 9856
= 9857 193
add0 9825
law 9859
refl 9855
law 9861
subst 9858 9854 9825 9860 9862
addS 9825 0
law 9864
subst 9832 9855 9852 9863 9865
refl 9829
law 9867
subst 9853 9829 9852 9866 9868
= 9780 193
spec 4101 17 4102
refl 2147
law 9872
subst 9870 2146 9825 9871 9873
subst 9828 9852 9829 9869 9874
subst 9828 9829 9826 9851 9875
subst 9827 2147 9826 9876 9873
+ 234 6834
+ 375 6836
= 9879 1
+ 51 2146
+ 51 1771
= 9882 456
refl 9881
law 9884
subst 9883 2146 9825 9871 9885
spec 4087 17 4093
subst 9880 9881 9826 9886 9887
= 9823 1104
refl 9299
law 9890
subst 9889 168 6834 6887 9891
subst 9824 9878 9826 9888 9892
subst 9824 9826 2147 9877 9893
subst 9575 9299 2147 9894 3068
mp 9785 9822 9895
mp 9698 9779 9896
mp 9683 9897 3068
mp 853 9694 9898
= 1097 9780
imp 9900 89
all 9901
imp 9902 89
imp 9903 1461
= 9781 337
imp 9905 89
all 9906
imp 9907 89
s 9620
+ 9909 112
= 9910 253
s 9623
= 169 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 292
all 9917
all 9918
s 9632
* 9920 5
s 9921
= 336 9922
imp 9923 89
all 9924
imp 9925 89
* 1 9922
+ 9927 127
= 17 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9926 9933
imp 9934 89
imp 9935 89
imp 9919 9936
imp 9937 89
imp 9938 89
imp 252 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 1544
imp 9948 89
imp 9949 89
imp 1147 9950
imp 9951 89
imp 9952 89
imp 9911 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9908 9967
imp 9968 89
imp 9904 9969
imp 9970 89
imp 2517 3993
+ 2811 1
= 9973 298
imp 9974 89
imp 2526 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 2522 9980
imp 9981 89
imp 9972 9982
imp 9983 89
= 9795 375
imp 9985 89
all 9986
imp 9987 89
imp 9708 1461
imp 9752 1544
imp 9990 89
imp 9991 89
imp 6530 9992
imp 9993 89
imp 9994 89
imp 9716 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 9713 10009
imp 10010 89
imp 9989 10011
imp 10012 89
= 6496 9790
imp 10014 89
all 10015
imp 10016 89
imp 10017 191
= 9795 298
imp 10019 89
all 10020
imp 10021 89
s 9714
+ 10023 112
= 10024 1035
s 9717
= 169 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 292
all 10031
all 10032
s 9725
* 10034 5
s 10035
= 336 10036
imp 10037 89
all 10038
imp 10039 89
* 1 10036
+ 10041 127
= 17 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 10040 10047
imp 10048 89
imp 10049 89
imp 10033 10050
imp 10051 89
imp 10052 89
imp 252 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 1618
imp 10062 89
imp 10063 89
imp 6530 10064
imp 10065 89
imp 10066 89
imp 10025 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10022 10081
imp 10082 89
imp 10018 10083
imp 10084 89
imp 10085 108
imp 10013 10086
imp 9988 10087
imp 9984 10088
imp 2517 7728
+ 3469 1
= 10091 327
imp 10092 89
imp 2526 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 2522 10098
imp 10099 89
imp 10090 10100
imp 10101 89
s 2158
+ 10103 1
= 10104 337
imp 10105 89
all 10106
imp 10107 89
= 6600 2158
imp 10109 89
all 10110
imp 10111 89
imp 10112 1461
= 9806 327
imp 10114 89
all 10115
imp 10116 89
+ 2168 112
= 10118 1156
+ 3664 1119
= 169 10120
imp 10121 89
all 10122
imp 10123 89
imp 10124 292
all 10125
all 10126
* 9912 5
s 10128
= 336 10129
imp 10130 89
all 10131
imp 10132 89
* 1 10129
+ 10134 127
= 17 10135
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 10133 10140
imp 10141 89
imp 10142 89
imp 10127 10143
imp 10144 89
imp 10145 89
imp 252 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 1544
imp 10155 89
imp 10156 89
imp 6634 10157
imp 10158 89
imp 10159 89
imp 10119 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10117 10174
imp 10175 89
imp 10113 10176
imp 10177 89
= 6600 10103
imp 10179 89
all 10180
imp 10181 89
imp 10182 191
= 10104 327
imp 10184 89
all 10185
imp 10186 89
+ 2169 112
= 10188 1156
s 10120
= 169 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 292
all 10195
all 10196
s 9912
* 10198 5
s 10199
= 336 10200
imp 10201 89
all 10202
imp 10203 89
* 1 10200
+ 10205 127
= 17 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10204 10211
imp 10212 89
imp 10213 89
imp 10197 10214
imp 10215 89
imp 10216 89
imp 252 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 1618
imp 10226 89
imp 10227 89
imp 6634 10228
imp 10229 89
imp 10230 89
imp 10189 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10187 10245
imp 10246 89
imp 10183 10247
imp 10248 89
imp 10249 108
imp 10178 10250
imp 10108 10251
imp 10102 10252
all 10253
= 2528 253
imp 10255 89
imp 2526 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 2522 10261
imp 10262 89
imp 2518 10263
imp 10264 89
+ 9909 1
= 10266 112
imp 10267 89
all 10268
imp 10269 89
= 7723 9620
imp 10271 89
all 10272
imp 10273 89
imp 10274 1461
+ 9620 1
= 10276 253
imp 10277 89
all 10278
imp 10279 89
+ 9631 112
= 10281 1119
+ 3847 1148
= 169 10283
imp 10284 89
all 10285
imp 10286 89
imp 10287 292
all 10288
all 10289
* 10026 5
s 10291
= 336 10292
imp 10293 89
all 10294
imp 10295 89
* 1 10292
+ 10297 127
= 17 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10296 10303
imp 10304 89
imp 10305 89
imp 10290 10306
imp 10307 89
imp 10308 89
imp 252 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 1544
imp 10318 89
imp 10319 89
imp 7769 10320
imp 10321 89
imp 10322 89
imp 10282 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10280 10337
imp 10338 89
imp 10275 10339
imp 10340 89
= 7723 9909
imp 10342 89
all 10343
imp 10344 89
imp 10345 191
= 10266 253
imp 10347 89
all 10348
imp 10349 89
+ 9632 112
= 10351 1119
s 10283
= 169 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 292
all 10358
all 10359
s 10026
* 10361 5
s 10362
= 336 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 127
= 17 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
imp 10376 89
imp 10360 10377
imp 10378 89
imp 10379 89
imp 252 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 1618
imp 10389 89
imp 10390 89
imp 7769 10391
imp 10392 89
imp 10393 89
imp 10352 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10350 10408
imp 10409 89
imp 10346 10410
imp 10411 89
imp 10412 108
imp 10341 10413
imp 10270 10414
imp 10265 10415
all 10416
all 10417
= 2528 1035
imp 10419 89
imp 2526 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 2522 10425
imp 10426 89
imp 2518 10427
imp 10428 89
= 7807 127
imp 10430 89
all 10431
imp 10432 89
imp 10433 1461
= 128 1035
imp 10435 89
all 10436
imp 10437 89
= 1467 1148
imp 7854 1547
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
= 7807 335
imp 10461 89
all 10462
imp 10463 89
imp 10464 191
= 336 1035
imp 10466 89
all 10467
imp 10468 89
= 1578 1148
imp 7854 1621
imp 10471 89
imp 10472 89
imp 10470 10473
imp 10474 89
imp 10475 89
all 10476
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
imp 10469 10487
imp 10488 89
imp 10465 10489
imp 10490 89
imp 10491 108
imp 10460 10492
imp 1765 10493
imp 10429 10494
all 10495
all 10496
all 10497
spec 2547 375 3068
spec 10498 2146 10499
spec 10418 127 10500
spec 10254 1 10501
spec 10089 5 10502
mp 6417 10503 3068
mp 9785 10504 9895
mp 9683 10505 3068
= 6496 5
imp 10507 89
all 10508
imp 10509 89
imp 10510 2060
= 8 298
imp 10512 89
all 10513
imp 10514 89
= 233 1035
imp 6530 5061
imp 10517 89
imp 10518 89
imp 10516 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10515 10533
imp 10534 89
imp 10511 10535
imp 10536 89
subst 10537 9299 2147 9894 3068
mp 9971 10506 10538
mp 204 9899 10539
mp 4235 3068 10540
intro 10541
gen 10542
mp 9685 9690 10543
intro 10544
dne 10545
intro 10546
intro 10547
gen 10548
intro 10549
gen 10550
mp 9382 9609 10551
intro 10552
intro 10553
gen 10554
gen 10555
gen 10556
gen 10557
mp 2661 9298 10558
intro 10559
imp 8932 1463
imp 7076 191
imp 10562 89
imp 10561 10563
imp 10564 89
imp 10565 89
all 10566
imp 7191 9572
= 3468 17
imp 10569 89
all 10570
imp 10571 89
imp 10572 191
imp 10573 89
imp 10568 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
spec 2275 127 3068
spec 10579 112 10580
imp 955 89
imp 6700 504
spec 1316 5 3068
spec 10583 17 10584
* 17 296
s 10586
+ 10587 1
= 10588 10586
imp 10589 89
all 10590
imp 10591 89
* 5 335
spec 181 10593 3068
* 112 296
+ 10595 1
= 10596 10586
imp 10597 89
all 10598
imp 10599 89
= 10588 10595
imp 10601 89
all 10602
imp 10603 89
* 112 376
s 10605
+ 10606 1
* 127 376
= 10607 10608
imp 10609 89
all 10610
imp 10611 89
+ 10608 1
= 10613 5
imp 10614 89
all 10615
imp 10616 89
= 10607 5
imp 10618 89
all 10619
imp 10620 89
imp 10617 10621
imp 10612 10622
* 127 338
s 10624
+ 10625 1
= 10626 17
imp 10627 89
all 10628
imp 10629 89
= 10626 5
imp 10631 89
all 10632
imp 10633 89
imp 108 10634
imp 10630 10635
all 10636
* 17 335
s 10593
spec 125 10639 3068
spec 10637 10638 10640
spec 10623 10593 10641
= 297 296
imp 10643 89
all 10644
imp 10645 89
= 456 296
imp 10647 89
all 10648
imp 10649 89
= 456 376
imp 10651 89
all 10652
imp 10653 89
= 10607 2457
imp 10655 89
all 10656
imp 10657 89
imp 3379 10658
imp 10654 10659
imp 1911 10660
* 234 5
= 2278 10662
imp 10663 89
all 10664
imp 10665 89
imp 108 10666
imp 465 10667
imp 1577 10668
all 10669
* 234 17
s 10671
+ 10672 1
= 10673 148
imp 10674 89
all 10675
imp 10676 89
imp 108 10677
imp 465 10678
imp 2231 10679
all 10680
all 10681
spec 2288 5 3068
spec 10682 17 10683
spec 10670 335 10684
spec 10661 335 10685
mp 955 10686 3068
spec 460 127 3068
mp 10650 10687 10688
spec 92 335 3068
mp 10646 10689 10690
mp 10604 10642 10691
= 1 10586
= 2568 296
imp 10694 89
all 10695
imp 10696 89
imp 10697 1461
+ 299 112
= 10699 327
= 336 1660
imp 10701 89
all 10702
imp 10703 89
+ 1665 127
= 17 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10704 10710
imp 10711 89
imp 10712 89
imp 1657 10713
imp 10714 89
imp 10715 89
imp 252 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 1544
imp 10725 89
imp 10726 89
imp 2603 10727
imp 10728 89
imp 10729 89
imp 10700 10730
imp 10731 89
imp 10732 89
all 10733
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
imp 7071 10744
imp 10745 89
imp 10698 10746
imp 10747 89
= 1097 376
imp 10749 89
all 10750
imp 10751 89
imp 10752 2060
+ 1043 112
= 10754 253
= 169 3707
imp 10756 89
all 10757
imp 10758 89
imp 10759 292
all 10760
all 10761
s 1157
* 10763 5
s 10764
= 336 10765
imp 10766 89
all 10767
imp 10768 89
* 1 10765
+ 10770 127
= 17 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10769 10776
imp 10777 89
imp 10778 89
imp 10762 10779
imp 10780 89
imp 10781 89
imp 252 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 2067
imp 10791 89
imp 10792 89
imp 1147 10793
imp 10794 89
imp 10795 89
imp 10755 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 7103 10810
imp 10811 89
imp 10753 10812
imp 10813 89
imp 1108 8929
imp 7108 191
imp 10816 89
imp 10815 10817
imp 10818 89
= 10586 478
imp 10819 10820
imp 10814 10821
imp 8123 10822
= 6496 338
imp 10824 89
all 10825
imp 10826 89
imp 10827 1461
+ 1511 112
= 10829 1035
= 169 4910
imp 10831 89
all 10832
imp 10833 89
imp 10834 292
all 10835
all 10836
s 1120
* 10838 5
s 10839
= 336 10840
imp 10841 89
all 10842
imp 10843 89
* 1 10840
+ 10845 127
= 17 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10844 10851
imp 10852 89
imp 10853 89
imp 10837 10854
imp 10855 89
imp 10856 89
imp 252 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 1544
imp 10866 89
imp 10867 89
imp 6530 10868
imp 10869 89
imp 10870 89
imp 10830 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 7159 10885
imp 10886 89
imp 10828 10887
imp 10888 89
imp 8132 1105
imp 7164 191
imp 10891 89
imp 10890 10892
imp 10893 89
* 5 376
= 10895 8638
imp 10894 10896
imp 10889 10897
imp 8154 10898
all 10899
imp 8190 2060
imp 6634 6184
imp 10902 89
imp 10903 89
imp 8196 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 8195 10918
imp 10919 89
imp 10901 10920
imp 10921 89
= 6600 299
imp 10923 89
all 10924
imp 10925 89
imp 10926 1461
= 6496 327
imp 10928 89
all 10929
imp 10930 89
+ 1476 112
= 10932 1156
= 169 7742
imp 10934 89
all 10935
imp 10936 89
imp 10937 292
all 10938
all 10939
s 3707
* 10941 5
s 10942
= 336 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 127
= 17 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
imp 10956 89
imp 10940 10957
imp 10958 89
imp 10959 89
imp 252 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 1544
imp 10969 89
imp 10970 89
imp 6634 10971
imp 10972 89
imp 10973 89
imp 10933 10974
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
imp 10985 89
all 10986
imp 10987 89
imp 10931 10988
imp 10989 89
imp 10927 10990
imp 10991 89
imp 8195 8129
= 4896 298
imp 10994 89
all 10995
imp 10996 89
imp 10997 191
imp 10998 89
imp 10993 10999
imp 11000 89
* 5 338
= 11002 70
imp 11001 11003
imp 10992 11004
imp 10922 11005
all 11006
all 11007
= 7723 127
imp 11009 89
all 11010
imp 11011 89
imp 11012 2060
= 128 253
imp 11014 89
all 11015
imp 11016 89
= 1467 1119
imp 7769 2324
imp 11019 89
imp 11020 89
imp 11018 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11017 11035
imp 11036 89
imp 11013 11037
imp 11038 89
= 7723 335
imp 11040 89
all 11041
imp 11042 89
imp 11043 1461
= 336 253
imp 11045 89
all 11046
imp 11047 89
= 1578 1119
imp 7769 2349
imp 11050 89
imp 11051 89
imp 11049 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11048 11066
imp 11067 89
imp 11044 11068
imp 11069 89
imp 11017 6661
= 7899 127
imp 11072 89
all 11073
imp 11074 89
imp 11075 191
imp 11076 89
imp 11071 11077
imp 11078 89
imp 11079 2382
imp 11070 11080
imp 11039 11081
all 11082
all 11083
all 11084
spec 2389 234 3068
spec 11085 127 11086
spec 11008 17 11087
spec 10900 5 11088
spec 10823 1 11089
mp 8954 11090 3068
mp 10748 11091 3068
mp 10565 11092 3068
refl 10593
law 11094
subst 10693 10593 70 11093 11095
= 113 112
imp 11097 89
all 11098
imp 11099 89
= 128 127
imp 11101 89
all 11102
imp 11103 89
= 10613 2457
imp 11105 89
all 11106
imp 11107 89
imp 3379 11108
imp 11104 11109
= 2372 234
imp 11111 89
all 11112
imp 11113 89
+ 10671 1
= 11115 10662
imp 11116 89
all 11117
imp 11118 89
imp 108 11119
imp 11114 11120
all 11121
* 375 17
+ 11123 1
= 11124 148
imp 11125 89
all 11126
imp 11127 89
imp 108 11128
imp 7042 11129
all 11130
all 11131
spec 157 17 3068
spec 11132 17 11133
spec 11122 335 11134
spec 11110 1 11135
spec 92 17 3068
mp 11100 11136 11137
+ 296 234
+ 11139 1
+ 5 234
= 11140 11141
imp 11142 89
all 11143
imp 11144 89
+ 376 5
+ 11146 1
= 11147 18
imp 11148 89
all 11149
imp 11150 89
imp 11151 3375
+ 338 5
+ 11153 1
= 11154 18
imp 11155 89
all 11156
imp 11157 89
imp 11158 6735
all 11159
spec 166 335 3068
spec 11160 1 11161
spec 11152 127 11162
+ 376 375
+ 11164 1
= 11165 5
imp 11166 89
all 11167
imp 11168 89
+ 1 127
+ 1 234
= 2372 11171
spec 15 127 3068
spec 11172 1 11173
mp 10561 3068 3068
intro 11175
intro 11176
mp 10564 3068 11177
intro 11178
dne 11179
= 11140 375
imp 11181 89
all 11182
imp 11183 89
= 2372 11139
imp 11185 89
all 11186
imp 11187 89
= 1104 11164
imp 11189 89
all 11190
imp 11191 89
imp 11169 5854
imp 11192 11193
imp 108 4012
imp 10572 11195
all 11196
+ 335 127
spec 125 127 3068
spec 11197 11198 11199
spec 11194 234 11200
+ 127 335
= 11202 11198
spec 11186 335 3068
= 4060 1
+ 127 127
+ 51 11206
= 1 11139
= 11139 1
+ 51 127
+ 11210 127
+ 4083 1
+ 51 2372
= 11212 11213
spec 4620 127 4621
spec 11214 127 11215
= 11139 11171
= 296 1
+ 127 51
spec 11172 51 11173
= 1 4095
= 4095 1
s 9383
= 4206 193
add0 127
law 11225
refl 11223
law 11227
subst 11224 9383 127 11226 11228
addS 127 0
law 11230
subst 11222 11223 335 11229 11231
refl 11219
law 11233
subst 11221 11219 335 11232 11234
subst 11218 11219 11210 11220 11235
refl 11198
law 11237
subst 11217 335 11210 11236 11238
subst 11209 11211 11207 11216 11239
subst 11208 11198 11207 11240 11238
+ 127 11210
+ 234 456
= 11243 11213
+ 375 8
+ 5 1104
= 11245 11246
all 11247
spec 34 127 3068
spec 11248 51 11249
spec 11244 127 11250
= 4060 2372
refl 11202
law 11253
subst 11252 335 11210 11236 11254
subst 11205 11242 11207 11251 11255
subst 11205 11207 11198 11241 11256
mp 11203 11204 11257
intro 11258
mp 11188 11201 11259
all 6330
imp 11261 89
= 11140 4502
imp 11263 89
all 11264
imp 11265 89
= 11165 3002
imp 11267 89
all 11268
imp 11269 89
= 6406 5
imp 11271 89
all 11272
imp 11273 89
imp 11274 11169
imp 11270 11275
+ 338 337
+ 11277 1
= 11278 17
imp 11279 89
all 11280
imp 11281 89
= 11278 5
imp 11283 89
all 11284
imp 11285 89
imp 108 11286
imp 11282 11287
all 11288
spec 125 11198 3068
spec 11289 2527 11290
spec 11276 234 11291
= 11140 11139
imp 11293 89
all 11294
imp 11295 89
= 11165 11164
imp 11297 89
all 11298
imp 11299 89
imp 11169 11169
imp 11300 11301
spec 11289 11198 11290
spec 11302 2527 11303
= 11198 11198
imp 11209 11169
spec 110 11198 3068
spec 11306 11198 11307
mp 11305 11308 11238
mp 11296 11304 11309
+ 11206 1
= 11311 4502
imp 11312 89
all 11313
imp 11314 89
= 11140 11206
imp 11316 89
all 11317
imp 11318 89
= 11165 4075
imp 11320 89
all 11321
imp 11322 89
+ 4075 1
= 11324 5
imp 11325 89
all 11326
imp 11327 89
imp 11328 11169
imp 11323 11329
spec 11289 5320 11290
spec 11330 2527 11331
= 11165 698
imp 11333 89
all 11334
imp 11335 89
imp 5854 11336
imp 4715 11337
+ 338 17
+ 11339 1
= 11340 6955
imp 11341 89
all 11342
imp 11343 89
imp 108 11344
imp 1101 11345
all 11346
+ 299 17
+ 11348 1
= 11349 135
imp 11350 89
all 11351
imp 11352 89
imp 108 11353
imp 6555 11354
all 11355
all 11356
spec 144 335 3068
spec 11357 112 11358
spec 11347 127 11359
spec 11338 112 11360
mp 1460 11361 3068
= 1104 376
imp 11363 89
all 11364
imp 11365 89
imp 3379 5854
imp 11366 11367
spec 11197 335 11199
spec 11368 112 11369
spec 102 127 3068
mp 5844 11370 11371
mp 1460 11372 3068
mp 2376 11362 11373
mp 11319 11332 11374
= 5320 2527
= 11206 1
imp 11377 11328
spec 110 5320 3068
spec 11378 2527 11379
= 1 4502
= 4502 1
* 4139 127
= 11383 1
* 51 127
+ 11385 11385
= 11386 1
+ 127 11385
= 11388 128
spec 56 112 3068
refl 6240
law 11391
subst 11389 6237 112 11390 11392
+ 1 11385
= 11386 11394
refl 6238
law 11396
subst 11395 6237 112 11390 11397
subst 11387 6240 5320 11393 11398
spec 4163 112 4170
subst 11384 6238 5320 11399 11400
= 4502 8413
refl 2527
law 11403
subst 11402 236 4139 4190 11404
subst 11382 6235 5320 11401 11405
subst 11381 2527 5320 11406 11404
mp 11376 11380 11407
mp 11315 11375 11408
mp 11266 11310 11409
mp 11266 11292 11410
= 6744 337
imp 11412 89
imp 2526 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 2522 11418
imp 11419 89
imp 6743 11420
imp 11421 89
all 11413
imp 11423 89
imp 11422 11424
= 2391 298
imp 11426 89
imp 646 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 465 11432
imp 11433 89
imp 2506 11434
imp 11435 89
all 11427
imp 11437 89
imp 11436 11438
all 11439
spec 2515 234 3068
spec 11440 236 11441
spec 11425 112 11442
mp 6339 11443 3068
mp 11262 11411 11444
mp 11184 11260 11445
mp 8932 11180 11446
subst 9276 128 234 11447 9278
subst 4030 128 11170 11174 11448
subst 11169 234 11170 11449 11445
mp 11145 11163 11450
mp 3369 11138 11451
subst 10617 70 10593 11096 11452
mp 10600 10692 11453
mp 10592 10594 11454
intro 11455
mp 10582 10585 11456
mp 117 3068 11457
intro 11458
gen 11459
mp 10567 10581 11460
intro 11461
dne 11462
intro 11463
intro 11464
intro 11465
intro 11466
gen 11467
gen 11468
gen 11469
gen 11470
gen 11471
mp 2548 10560 11472
intro 11473
imp 2418 89
all 11475
= 1 127
imp 1461 11477
= 2426 234
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 602 11483
imp 11484 89
imp 465 11485
imp 11486 89
imp 11478 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
spec 2441 17 3068
spec 11492 5 11493
all 2483
imp 11495 89
spec 2483 1 3068
imp 3066 2060
= 8576 234
imp 11499 89
imp 2456 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 583 11505
imp 11506 89
imp 11498 11507
imp 11508 89
imp 3066 11477
+ 8638 5
= 11511 234
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 2480 11516
imp 11517 89
imp 583 11518
imp 11519 89
imp 11510 11520
imp 11521 89
imp 11522 2482
imp 11509 11523
imp 1102 1461
= 7 375
imp 11526 89
all 11527
imp 11528 89
= 11115 375
imp 11530 89
imp 11529 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 5641 11536
imp 11537 89
imp 11525 11538
imp 11539 89
= 1 234
imp 1102 11541
* 234 1
+ 11543 5
= 11544 375
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 2456 11549
imp 11550 89
imp 5641 11551
imp 11552 89
imp 11542 11553
imp 11554 89
imp 11555 2459
imp 11540 11556
all 11557
= 2481 337
imp 11559 89
imp 2480 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 716 11565
imp 11566 89
imp 2476 11567
imp 11568 89
= 1 375
imp 2060 11570
= 2407 337
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 646 11576
imp 11577 89
imp 716 11578
imp 11579 89
imp 11571 11580
imp 11581 89
= 2391 375
imp 11582 11583
imp 11569 11584
all 11585
all 11586
spec 2504 112 3068
spec 11587 17 11588
spec 11558 5 11589
spec 11524 1 11590
mp 2492 11591 3068
mp 2418 11592 3068
mp 2392 11497 11593
intro 11594
mp 11496 3068 11595
intro 11596
gen 11597
mp 11476 11494 11598
intro 11599
dne 11600
intro 11601
gen 11602
gen 11603
gen 11604
mp 2516 11474 11605
intro 11606
imp 2060 89
imp 11522 2485
imp 11509 11609
imp 583 11610
imp 11555 2462
imp 11540 11612
imp 5641 11613
all 11614
imp 11583 89
imp 646 11616
imp 11617 89
imp 11582 11618
imp 11569 11619
imp 716 11620
all 11621
all 11622
spec 2498 112 3068
spec 11623 17 11624
spec 11615 5 11625
spec 11611 1 11626
= 0 17
imp 11628 89
= 2 112
imp 11630 89
all 11631
imp 11632 89
spec 3988 17 3989
spec 97 17 3068
mp 11633 11634 11635
subst 191 0 17 3068 3995
mp 2060 3068 11637
intro 11638
mp 11629 11636 11639
mp 716 11627 11640
mp 2492 11641 3068
mp 2418 11642 3068
mp 2394 11643 8661
intro 11644
dne 11645
mp 2392 3068 11646
intro 11647
mp 2406 3068 3068
intro 11649
intro 11650
mp 2417 3068 11651
intro 11652
dne 11653
mp 2060 11654 3068
spec 3 1 3068
= 572 1
* 0 5
spec 49 5 3068
= 572 5413
refl 69
law 11661
subst 11660 17 0 3068 11662
subst 11657 11658 0 11659 11663
subst 8517 69 0 11664 8519
subst 8499 2 1 11656 11665
subst 8499 1 112 11655 11666
mp 2392 3068 11667
intro 11668
mp 11608 11648 11669
intro 11670
dne 11671
intro 11672
intro 11673
gen 11674
gen 11675
gen 11676
gen 11677
mp 2505 11607 11678
intro 11679
mp 2489 3068 3068
intro 11681
intro 11682
mp 2491 3068 11683
intro 11684
dne 11685
mp 716 11686 3068
= 668 127
imp 11688 89
imp 5468 11689
imp 11690 89
+ 8638 17
= 11692 234
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 5468 11697
imp 11698 89
imp 2446 11694
imp 11700 89
+ 8553 1
= 11702 375
imp 11703 89
imp 11529 11704
imp 11705 89
= 112 1
= 5 17
imp 11708 89
imp 11707 11709
+ 2447 5
= 11711 234
imp 11712 89
imp 734 11713
imp 11714 89
+ 8553 17
= 11716 375
imp 11717 89
imp 6996 11718
imp 11719 89
+ 10662 1
= 11721 375
imp 11722 89
imp 11529 11723
imp 11724 89
= 127 5
imp 11726 2465
imp 11727 89
imp 11725 11728
imp 11720 11729
* 375 234
+ 11731 112
= 11732 337
imp 11733 89
imp 7000 11734
imp 11735 89
* 375 5
+ 11737 1
= 11738 337
imp 11739 89
imp 7048 11740
imp 11741 89
= 234 5
imp 11707 89
imp 11743 11744
imp 11745 89
imp 11742 11746
imp 11736 11747
all 11748
= 374 298
imp 11750 89
all 11751
imp 11752 89
* 337 375
+ 11754 17
= 11755 298
imp 11756 89
imp 11753 11757
imp 11758 89
= 7 298
imp 11760 89
all 11761
imp 11762 89
* 337 5
+ 11764 1
= 11765 298
imp 11766 89
imp 11763 11767
imp 11768 89
= 375 5
imp 11770 2465
imp 11771 89
imp 11769 11772
imp 11759 11773
all 11774
all 11775
= 374 327
imp 11777 89
all 11778
imp 11779 89
* 298 112
+ 11781 17
= 11782 327
imp 11783 89
imp 11780 11784
imp 11785 89
= 7 327
imp 11787 89
all 11788
imp 11789 89
* 298 5
+ 11791 1
= 11792 327
imp 11793 89
imp 11790 11794
imp 11795 89
imp 11796 2467
imp 11786 11797
all 11798
all 11799
all 11800
= 2448 253
imp 11802 89
imp 2446 11803
imp 11804 89
= 2458 253
imp 11806 89
imp 2456 11807
imp 11808 89
imp 11809 2467
imp 11805 11810
all 11811
all 11812
all 11813
all 11814
spec 2474 234 3068
spec 11815 127 11816
spec 11801 112 11817
spec 11776 5 11818
spec 11749 1 11819
spec 11730 17 11820
mp 11715 11821 3068
mp 11701 11822 3068
mp 11708 3068 3068
intro 11824
intro 11825
mp 11710 11823 11826
intro 11827
dne 11828
subst 11706 5 17 11829 3068
intro 11830
mp 2446 3068 3068
mp 11693 11832 3068
intro 11833
mp 11701 11831 11834
mp 2452 3068 11835
intro 11836
gen 11837
mp 11695 3068 11838
intro 11839
dne 11840
intro 11841
mp 11696 3068 3068
intro 11843
intro 11844
mp 11698 3068 11845
intro 11846
dne 11847
mp 11696 11842 11848
intro 11849
mp 5468 3068 3068
intro 11851
intro 11852
mp 11698 3068 11853
intro 11854
dne 11855
mp 5468 11850 11856
intro 11857
= 5 127
imp 3066 11859
imp 583 11699
imp 11861 89
imp 11860 11862
mp 11861 3068 3068
intro 11864
intro 11865
mp 11863 3068 11866
intro 11867
dne 11868
mp 583 11869 3068
mp 11699 11858 11870
intro 11871
mp 2482 3068 3068
intro 11873
intro 11874
mp 2484 3068 11875
intro 11876
dne 11877
mp 2482 11872 11878
intro 11879
mp 2480 3068 3068
intro 11881
intro 11882
mp 2484 3068 11883
intro 11884
dne 11885
mp 2480 11880 11886
intro 11887
mp 2485 11888 3068
mp 11691 3068 11889
intro 11890
gen 11891
mp 2487 11687 11892
intro 11893
dne 11894
intro 11895
intro 11896
intro 11897
gen 11898
gen 11899
gen 11900
gen 11901
mp 2499 11680 11902
intro 11903
= 234 193
imp 11905 89
all 11906
spec 561 127 3068
= 456 373
imp 11909 89
all 11910
imp 11911 89
= 456 335
imp 11913 89
all 11914
imp 11915 89
imp 5259 469
imp 11916 11917
spec 5439 168 5440
spec 11918 127 11919
imp 97 460
spec 175 0 3068
spec 11921 17 11922
mp 11633 11923 11635
mp 11912 11920 11924
intro 11832
intro 11926
mp 2451 3068 11927
intro 11928
dne 11929
mp 2446 11925 11930
mp 5641 11908 11931
= 127 17
imp 2463 89
imp 11933 11934
imp 11935 89
= 336 6
imp 11937 89
all 11938
imp 11939 89
* 193 127
+ 11941 112
= 11942 375
imp 11943 89
imp 11940 11944
imp 11945 89
* 193 17
+ 11947 5
= 11948 375
imp 11949 89
imp 173 11950
imp 11951 89
= 234 1
imp 9575 11953
imp 5854 11954
spec 214 127 3068
spec 11955 17 11956
= 374 168
imp 11958 89
all 11959
imp 11960 89
* 6 112
+ 11962 17
= 11963 337
+ 58 127
= 11965 337
imp 11966 587
imp 11964 11967
imp 11961 11968
+ 273 112
= 11970 298
+ 1403 234
= 11972 298
imp 11973 204
imp 11971 11974
imp 1906 11975
all 11976
+ 2312 127
= 11978 327
= 805 327
imp 11980 204
imp 11979 11981
imp 1572 11982
all 11983
all 11984
= 787 253
= 790 253
imp 11987 204
imp 11986 11988
imp 785 11989
all 11990
all 11991
all 11992
= 787 1035
= 790 1035
imp 11995 204
imp 11994 11996
imp 785 11997
all 11998
all 11999
all 12000
all 12001
spec 799 375 3068
spec 12002 1 12003
spec 11993 5 12004
spec 11985 112 12005
spec 11977 17 12006
spec 11969 127 12007
mp 173 12008 3068
mp 11949 12009 3068
mp 11943 12010 3068
mp 5518 11957 12011
= 297 168
imp 12013 89
all 12014
imp 12015 89
* 6 234
+ 12017 127
= 12018 337
+ 58 17
= 12020 337
imp 12021 9575
imp 12019 12022
imp 12016 12023
= 2568 373
imp 12025 89
all 12026
imp 12027 89
+ 273 234
= 12029 298
+ 1403 112
= 12031 298
imp 12032 204
imp 12030 12033
imp 12028 12034
all 12035
= 1097 335
imp 12037 89
all 12038
imp 12039 89
+ 2312 375
= 12041 327
imp 12042 11981
imp 12040 12043
all 12044
all 12045
spec 11993 112 12004
spec 12046 5 12047
spec 12036 127 12048
spec 12024 17 12049
mp 11940 12050 3068
mp 11943 12051 3068
mp 11949 12052 3068
mp 2236 12012 12053
mp 11933 3068 12054
+ 11941 5
= 11942 12056
= 11170 42
imp 12058 11933
= 11171 13
imp 12060 11743
all 12061
spec 46 112 3068
spec 12062 5 12063
spec 12059 11941 12064
= 12018 1
= 337 1
= 11963 12020
refl 127
law 12069
subst 11541 127 17 12054 12070
refl 11948
law 12072
subst 12068 17 127 12071 12073
= 1 11963
subst 12075 11948 375 3068 12073
subst 12067 11948 12056 12074 12076
subst 12066 375 12056 12077 3068
mp 12057 12065 12078
mp 2463 12055 12079
intro 12080
intro 12081
mp 11949 3068 3068
intro 12083
intro 12084
mp 11951 3068 12085
intro 12086
dne 12087
mp 11949 12082 12088
intro 12089
mp 173 3068 3068
intro 12091
intro 12092
mp 11951 3068 12093
intro 12094
dne 12095
mp 173 12090 12096
intro 12097
+ 6254 17
= 12099 337
imp 12100 89
imp 5253 12101
imp 12102 89
subst 12103 234 193 3068 3068
mp 11952 12098 12104
intro 12105
mp 11943 3068 3068
intro 12107
intro 12108
mp 11945 3068 12109
intro 12110
dne 12111
mp 11943 12106 12112
intro 12113
mp 11940 3068 3068
intro 12115
intro 12116
mp 11945 3068 12117
intro 12118
dne 12119
mp 11940 12114 12120
intro 12121
* 1 234
+ 12123 127
= 12124 337
imp 12125 89
imp 3369 12126
imp 12127 89
subst 12128 234 193 3068 3068
mp 11946 12122 12129
mp 11936 3068 12130
intro 12131
gen 12132
mp 11907 11932 12133
intro 12134
dne 12135
intro 12136
intro 12137
gen 12138
gen 12139
gen 12140
gen 12141
gen 12142
gen 12143
mp 2475 11904 12144
intro 12145
= 2391 127
imp 12147 89
imp 646 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 469 12156
spec 2403 5 3068
spec 12157 1 12158
spec 3988 1 3989
mp 97 12160 7304
subst 191 0 1 3068 3995
mp 191 3068 12162
intro 12163
mp 3986 12161 12164
mp 469 12159 12165
imp 11476 89
imp 11522 89
all 12168
imp 12169 89
spec 12168 1 3068
imp 2485 11522
imp 2462 11555
all 12173
imp 11618 11582
all 12175
all 12176
spec 2422 112 3068
spec 12177 17 12178
spec 12174 5 12179
spec 12172 1 12180
mp 2395 12181 3068
mp 2418 12171 12182
intro 12183
mp 12170 3068 12184
intro 12185
gen 12186
mp 2397 3068 12187
intro 12188
dne 12189
mp 12167 3068 12190
intro 12191
gen 12192
mp 2400 12166 12193
intro 12194
dne 12195
mp 2440 3068 12196
intro 12197
= 5 5
imp 191 12199
+ 59 17
= 12201 17
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 186 12206
imp 12207 89
imp 469 12208
imp 12209 89
imp 12200 12210
imp 12211 89
spec 2438 5 3068
intro 5086
mp 12200 3068 12214
imp 469 3986
spec 189 0 3068
spec 12216 1 12217
mp 469 12218 3068
= 1 5
refl 1
law 12221
subst 12220 1 0 3068 12222
mp 3985 12219 12223
intro 12224
dne 12225
intro 12226
mp 12209 12215 12227
intro 12228
mp 12212 12213 12229
intro 12230
mp 2440 3068 12231
intro 12232
mp 192 12198 12233
intro 12234
dne 12235
gen 12236
gen 12237
mp 2442 12146 12238
intro 12239
spec 12216 17 12217
= 456 168
imp 12242 89
all 12243
imp 12244 89
imp 186 469
imp 12245 12246
spec 5439 193 5440
spec 12247 17 12248
spec 11921 1 11922
mp 97 12250 7304
mp 460 12249 12251
mp 646 12252 8672
mp 716 12241 12253
subst 2405 17 0 3068 7302
mp 11628 12254 12255
intro 12256
dne 12257
intro 12258
mp 2406 3068 12259
mp 646 3068 8672
spec 2409 5 3068
mp 2392 12262 8664
intro 12263
mp 2411 12261 12264
intro 12265
intro 12266
mp 2415 12260 12267
intro 12268
intro 12269
gen 12270
gen 12271
gen 12272
gen 12273
mp 2423 12240 12274
intro 12275
spec 561 1 3068
mp 469 12277 3068
+ 148 1
= 12279 127
imp 12280 89
imp 2480 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
= 2391 234
imp 12290 89
imp 646 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
subst 2424 5 193 3068 5086
= 7 168
imp 12301 89
all 12302
imp 12303 89
+ 1403 5
= 12305 127
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 12304 12310
imp 12311 89
imp 12312 89
all 12313
spec 539 1 3068
spec 538 17 12315
= 7 335
imp 12317 89
all 12318
imp 12319 89
+ 2312 1
= 12321 234
imp 12322 89
imp 12320 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
= 7 296
imp 12332 89
all 12333
imp 12334 89
+ 786 1
= 12336 375
imp 12337 89
imp 12335 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
spec 12344 1 3068
imp 804 12307
imp 12348 89
spec 12326 5 3068
mp 804 3068 3068
mp 12306 12351 3068
intro 12352
mp 12349 12350 12353
intro 12354
mp 12328 12347 12355
intro 12356
mp 12346 3068 12357
intro 12358
gen 12359
mp 12308 3068 12360
intro 12361
dne 12362
intro 12363
mp 12309 3068 3068
intro 12365
intro 12366
mp 12311 3068 12367
intro 12368
dne 12369
mp 12309 12364 12370
intro 12371
mp 12304 3068 3068
intro 12373
intro 12374
mp 12311 3068 12375
intro 12376
dne 12377
mp 12304 12372 12378
intro 12379
mp 12312 12380 3068
mp 12331 3068 12381
intro 12382
gen 12383
mp 12314 12316 12384
intro 12385
dne 12386
subst 12299 193 5 12300 12387
mp 12289 3068 12388
intro 12389
gen 12390
mp 196 12278 12391
intro 12392
dne 12393
intro 12394
gen 12395
gen 12396
mp 2404 12276 12397
intro 12398
imp 1460 89
* 17 373
+ 2381 12401
+ 70 12401
= 12402 12403
+ 10638 1
= 12405 12279
= 10638 148
imp 12406 12407
= 10596 8
= 10595 5
imp 12409 12410
all 12411
spec 40 2381 3068
spec 12412 70 12413
spec 12408 12401 12414
* 112 335
+ 10638 12416
= 12417 1
* 18 373
* 8587 335
= 12420 1
* 335 17
* 193 112
+ 148 12416
= 12423 12424
= 1 5360
mp 2371 3068 3068
intro 12427
intro 12428
mp 2379 3068 12429
intro 12430
dne 12431
imp 3379 89
imp 12433 9575
spec 1316 127 3068
spec 12434 112 12435
mp 12400 12436 3068
mp 1466 12432 12437
refl 113
law 12439
subst 12426 113 127 12438 12440
subst 11541 127 113 12441 12070
s 5360
* 12443 112
= 12444 1
+ 17 8511
+ 5413 12446
= 1 12424
= 12424 1
+ 5413 12401
+ 8402 12416
+ 8402 1
= 12451 12452
= 12416 1
* 17 6836
* 112 11210
= 12456 1
+ 8618 8511
* 112 127
+ 8620 12459
+ 1 12459
= 12460 12461
refl 12458
law 12463
subst 12462 8618 17 8629 12464
spec 8636 112 8643
subst 12457 12458 12446 12465 12466
= 12416 478
= 128 11170
spec 15 112 3068
spec 12469 51 12470
= 1 11219
= 11219 1
= 11223 193
refl 6874
law 12475
subst 12474 6873 112 9602 12476
addS 112 0
law 12478
subst 12473 6874 373 12477 12479
refl 6870
law 12481
subst 12472 6870 373 12480 12482
subst 8493 6870 6836 12471 12483
refl 12401
law 12485
subst 12468 373 6836 12484 12486
subst 12454 12455 12446 12467 12487
refl 12450
law 12489
subst 12453 12401 12446 12488 12490
+ 1 12416
= 12424 12492
spec 8503 1 8504
refl 12403
law 12495
subst 12493 70 5413 12494 12496
subst 12449 12450 12447 12491 12497
subst 12448 12403 12447 12498 12496
+ 51 6866
* 12500 17
+ 5 127
+ 51 12502
* 12503 112
= 12504 1
+ 5413 8511
+ 17 12506
+ 112 12452
+ 8402 113
= 12508 12509
spec 6850 5413 6851
spec 12510 8511 12511
* 6866 17
+ 5395 12513
* 12502 112
+ 6237 12515
= 12516 1
+ 17 12513
+ 112 12515
= 12519 113
= 12515 1
+ 5413 572
+ 8402 2447
= 12523 12452
= 8638 8413
spec 66 112 3068
spec 12525 17 12526
refl 12522
law 12528
subst 12524 572 8511 12527 12529
* 12502 1
+ 59 8638
= 12531 12532
spec 80 1 3068
spec 79 112 12534
spec 12533 17 12535
subst 12521 12522 12506 12530 12536
refl 12518
law 12538
subst 12520 12513 12506 12537 12539
+ 1 12515
= 12516 12541
refl 12514
law 12543
subst 12542 5395 17 6242 12544
subst 12517 12518 12507 12540 12545
* 12503 1
+ 55 12531
= 12547 12548
spec 4168 6866 4169
spec 12549 17 12550
subst 12505 12514 12507 12546 12551
subst 12505 12507 12447 12512 12552
= 12444 6254
s 113
= 12443 1
+ 6866 51
+ 12502 51
= 12558 1
+ 1 6836
+ 5 456
= 12561 4618
spec 34 1 3068
spec 33 51 12563
spec 12562 112 12564
+ 1 6870
+ 5 11219
= 12567 8
refl 12566
law 12569
subst 12568 6870 6836 12471 12570
+ 12502 1
= 12572 6848
spec 23 1 3068
spec 22 112 12574
spec 12573 51 12575
subst 12559 12566 12560 12571 12576
subst 12559 12560 12500 12565 12577
s 6866
= 1 12558
+ 6866 0
s 12581
+ 12502 0
s 12583
= 12584 193
add0 6866
law 12586
refl 12582
law 12588
subst 12585 12581 6866 12587 12589
addS 6866 0
law 12591
subst 12559 12582 12579 12590 12592
refl 12557
law 12594
subst 12580 12557 12579 12593 12595
= 12443 193
spec 12469 1 12470
refl 12555
law 12599
subst 12597 113 6866 12598 12600
subst 12556 12579 12557 12596 12601
subst 12556 12557 12500 12578 12602
* 12555 17
refl 12604
law 12605
subst 12554 12555 12500 12603 12606
subst 12445 12501 12447 12553 12607
subst 12445 12447 12403 12499 12608
subst 12425 113 127 12442 12609
* 296 112
= 1 12611
= 18 0
imp 1648 12613
* 59 8086
= 12615 17
imp 12616 89
imp 403 12617
imp 12618 89
imp 12619 89
imp 1614 12620
imp 12621 89
imp 12622 89
imp 1685 12623
imp 12624 89
imp 12625 89
imp 1650 12626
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
imp 12637 89
all 12638
imp 12639 89
imp 785 12640
imp 12641 89
imp 12614 12642
imp 12643 89
imp 4715 3066
imp 2603 5870
imp 12646 89
imp 12647 89
imp 8933 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 8932 12662
imp 12663 89
imp 12645 12664
imp 12665 89
s 376
+ 12667 1
= 12668 296
imp 12669 89
all 12670
imp 12671 89
imp 12672 191
= 297 376
imp 12674 89
all 12675
imp 12676 89
= 10699 1043
= 297 10765
imp 12679 89
all 12680
imp 12681 89
+ 10770 234
= 17 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12682 12688
imp 12689 89
imp 12690 89
imp 10762 12691
imp 12692 89
imp 12693 89
imp 252 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 10724 1618
imp 12703 89
imp 12704 89
imp 12702 12705
imp 12706 89
imp 12707 89
imp 12678 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12677 12722
imp 12723 89
imp 12673 12724
imp 12725 89
* 1 335
= 12611 12727
imp 12726 12728
imp 12666 12729
s 338
+ 12731 1
= 12732 376
imp 12733 89
all 12734
imp 12735 89
imp 12736 191
= 2568 338
imp 12738 89
all 12739
imp 12740 89
= 10754 1511
= 297 10840
imp 12743 89
all 12744
imp 12745 89
+ 10845 234
= 17 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12746 12752
imp 12753 89
imp 12754 89
imp 10837 12755
imp 12756 89
imp 12757 89
imp 252 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 10790 1618
imp 12767 89
imp 12768 89
imp 12766 12769
imp 12770 89
imp 12771 89
imp 12742 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12741 12786
imp 12787 89
imp 12737 12788
imp 12789 89
* 1 296
= 377 12791
imp 12790 12792
imp 9536 12793
all 12794
+ 5589 1
= 12796 373
imp 12797 89
all 12798
imp 12799 89
imp 12800 191
= 374 299
imp 12802 89
all 12803
imp 12804 89
= 1912 1476
= 297 10943
imp 12807 89
all 12808
imp 12809 89
+ 10948 234
= 17 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 12810 12816
imp 12817 89
imp 12818 89
imp 10940 12819
imp 12820 89
imp 12821 89
imp 252 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12830 1951
imp 12831 89
imp 12832 89
imp 12806 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12805 12847
imp 12848 89
imp 12801 12849
imp 12850 89
= 339 2313
imp 12851 12852
imp 9561 12853
all 12854
all 12855
spec 2319 127 3068
spec 12856 112 12857
spec 12795 17 12858
spec 12730 18 12859
mp 2345 12860 3068
imp 10697 191
imp 2603 12705
imp 12863 89
imp 12864 89
imp 10700 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 7071 12879
imp 12880 89
imp 12862 12881
imp 12882 89
= 113 0
imp 12672 12884
* 59 9699
= 12886 17
imp 12887 89
imp 403 12888
imp 12889 89
imp 12890 89
imp 10724 12891
imp 12892 89
imp 12893 89
imp 12702 12894
imp 12895 89
imp 12896 89
imp 12678 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12677 12911
imp 12912 89
imp 12885 12913
imp 12914 89
imp 12883 12915
imp 12666 12916
imp 10752 191
imp 1147 12769
imp 12919 89
imp 12920 89
imp 10755 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 7103 12935
imp 12936 89
imp 12918 12937
imp 12938 89
imp 12736 216
imp 10790 1692
imp 12941 89
imp 12942 89
imp 12766 12943
imp 12944 89
imp 12945 89
imp 12742 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12741 12960
imp 12961 89
imp 12940 12962
imp 12963 89
imp 12939 12964
imp 9536 12965
all 12966
= 6496 373
imp 12968 89
all 12969
imp 12970 89
imp 12971 191
= 1912 1035
imp 6530 1951
imp 12974 89
imp 12975 89
imp 12973 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 11753 12990
imp 12991 89
imp 12972 12992
imp 12993 89
imp 12800 216
imp 12830 2010
imp 12996 89
imp 12997 89
imp 12806 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 12805 13012
imp 13013 89
imp 12995 13014
imp 13015 89
imp 12994 13016
imp 9561 13017
all 13018
all 13019
spec 2036 127 3068
spec 13020 112 13021
spec 12967 17 13022
spec 12917 5 13023
mp 2345 13024 3068
mp 2370 13025 3068
mp 12644 12861 13026
refl 12422
law 13028
subst 12612 12422 12419 13027 13029
subst 12421 12422 12403 12610 13030
+ 8402 12446
+ 5 13032
= 1 12420
+ 5 17
* 13035 6836
+ 17 112
* 13037 11210
= 13038 1
+ 5 8402
+ 13040 12446
* 17 127
+ 17 13042
+ 13043 1
+ 13042 1
+ 17 13045
= 13044 13046
+ 112 8
= 159 13048
all 13049
spec 23 5 3068
spec 13050 8402 13051
spec 13047 12446 13052
* 5 6836
+ 13054 12455
* 17 11210
+ 13056 12456
= 13057 1
+ 13040 12455
+ 13043 12456
= 13060 13044
refl 13059
law 13062
subst 13061 12455 12446 12467 13063
+ 1 12456
= 13057 13065
= 13056 1
* 5 51
+ 13068 8402
+ 8618 13042
+ 1 13042
= 13070 13071
spec 53 5 3068
refl 13069
law 13074
subst 13072 13068 5 13073 13075
* 17 456
+ 8618 70
= 13077 13078
* 112 8
+ 148 478
= 13080 13081
all 13082
spec 74 5 3068
spec 13083 51 13084
spec 13079 112 13085
subst 13067 13069 13040 13076 13086
refl 13055
law 13088
subst 13066 13054 13040 13087 13089
subst 13058 13059 13041 13064 13090
* 13037 1
+ 70 478
= 13092 13093
* 135 1
+ 478 59
= 13095 13096
all 13097
spec 80 5 3068
spec 13098 17 13099
spec 13094 6836 13100
subst 13039 13055 13041 13091 13101
subst 13039 13041 13033 13053 13102
* 13035 373
* 13037 335
= 13105 13092
refl 13104
law 13107
subst 13106 373 6836 12484 13108
= 12420 12727
spec 6867 5 6868
refl 12419
law 13112
subst 13110 18 13035 13111 13113
subst 12421 13104 13036 13109 13114
subst 12421 13036 13033 13103 13115
subst 13034 12419 13033 13116 13113
+ 13040 12401
+ 13043 12416
= 13119 13044
refl 13118
law 13121
subst 13120 12401 12446 12488 13122
= 12417 12492
= 10638 1
= 10638 70
refl 2381
law 13127
subst 13126 373 6836 12484 13128
subst 13125 13054 13040 13087 13129
refl 12402
law 13131
subst 13124 2381 13040 13130 13132
subst 12418 13118 13041 13123 13133
subst 12418 13041 13033 13053 13134
subst 12418 13033 12419 13117 13135
subst 12418 12419 12403 13031 13136
mp 12404 12415 13137
mp 2382 3068 13138
intro 13139
= 10638 64
imp 9512 191
imp 4715 13142
imp 7213 191
imp 6735 13144
all 13145
spec 1760 127 3068
spec 13146 112 13147
spec 13143 17 13148
mp 1460 13149 3068
mp 2345 13150 3068
subst 2405 17 0 13151 7302
= 12727 11658
imp 12883 191
imp 10697 13154
spec 13146 373 13147
spec 13155 5 13156
imp 5561 3379
imp 4715 13158
spec 6738 112 6740
spec 13159 373 13160
mp 1460 13161 3068
mp 5840 13162 5861
mp 1572 13157 13163
mp 2370 13164 3068
subst 2424 5 0 13165 5086
* 0 335
= 13167 1
= 1 11658
spec 49 1 3068
refl 48
law 13171
subst 13169 48 0 13170 13172
* 0 6836
spec 49 6836 3068
= 13167 48
* 0 373
refl 13177
law 13178
subst 13176 373 6836 12484 13179
subst 13168 13174 0 13175 13180
subst 13168 0 48 13173 13181
subst 13153 0 5 13166 13182
subst 13141 0 17 13152 13183
mp 2382 3068 13184
intro 13185
mp 12400 13140 13186
intro 13187
dne 13188
intro 13189
intro 13190
intro 13191
gen 13192
gen 13193
gen 13194
gen 13195
gen 13196
mp 2390 12399 13197
intro 13198
imp 1765 89
spec 6299 17 6300
mp 13200 13201 3068
= 12422 2381
imp 8179 89
all 13204
spec 1031 127 3068
= 12611 10638
* 376 127
= 13208 10595
imp 403 89
all 13210
spec 1031 17 3068
* 338 234
= 13213 10608
= 69 193
imp 13215 89
all 13216
= 59 0
imp 13218 89
spec 198 59 3068
= 0 59
spec 12216 59 12217
= 456 148
imp 13223 89
all 13224
imp 13225 89
imp 469 13226
imp 716 13227
spec 476 5 3068
spec 13228 1 13229
imp 7649 469
spec 1726 375 3068
spec 13231 5 13232
mp 1820 13233 3068
mp 465 13230 13234
imp 7461 469
spec 1726 112 3068
spec 13236 1 13237
mp 403 13238 3068
mp 469 13235 13239
mp 473 13222 13240
= 1 69
refl 59
law 13243
subst 13242 59 0 3068 13244
mp 13221 13241 13245
intro 13246
mp 13219 13220 13247
* 299 375
* 234 338
= 13249 13250
* 13249 193
* 13250 193
= 13252 13253
* 1043 337
* 13255 193
* 375 299
* 13257 193
= 13256 13258
= 13255 13257
imp 13259 13260
* 1511 298
* 13262 193
= 13263 221
= 13262 5
imp 13264 13265
all 13266
spec 229 13249 3068
spec 13267 13250 13268
spec 13261 1 13269
* 13255 1
* 13257 1
= 13271 13272
* 13255 572
= 13274 1
* 69 375
* 299 13276
* 13250 69
* 572 337
* 1043 13279
= 13280 1
* 299 112
* 1043 127
= 13283 1
* 338 17
* 13285 5
* 13286 234
* 13282 17
* 13288 375
= 13289 1
* 17 234
* 5 13291
* 234 337
* 17 13293
* 5 13294
+ 13292 13295
* 13257 572
= 1 13297
= 13297 1
+ 234 13293
* 13300 8097
* 375 298
+ 375 13302
* 13303 8511
= 13304 1
* 234 8097
* 13293 8097
+ 13306 13307
* 375 8511
* 13302 8511
+ 13309 13310
= 13311 1
+ 13292 13307
* 112 375
* 17 13314
+ 13315 13310
+ 13315 1
= 13316 13317
= 13310 1
* 17 337
* 5 13320
* 234 13321
* 112 298
* 17 13323
* 375 13324
= 13325 1
* 234 13320
* 5 13327
* 375 13323
* 17 13329
= 13330 70
= 13329 1
* 13291 337
* 13314 1
* 375 1
* 112 13335
= 13334 13336
* 2457 1
* 127 59
= 13338 13339
all 13340
spec 86 17 3068
spec 13341 234 13342
spec 13337 337 13343
* 10671 337
* 375 112
* 13346 298
* 1 298
= 13347 13348
= 13335 4173
spec 66 234 3068
spec 13350 17 13351
refl 13345
law 13353
subst 13349 10671 13291 13352 13354
= 1 13347
* 13346 1
* 375 478
= 13357 13358
* 11764 1
* 337 59
= 13360 13361
all 13362
spec 86 234 3068
spec 13363 17 13364
spec 13359 337 13365
subst 13356 13345 13327 13366 13354
subst 13332 13345 13333 13355 13367
subst 13332 13333 13294 13344 13368
refl 13328
law 13370
subst 13331 13327 13294 13369 13371
* 5 234
* 13373 13320
* 17 375
* 13375 1
* 17 13335
= 13376 13377
* 148 1
* 112 59
= 13379 13380
all 13381
spec 86 5 3068
spec 13382 234 13383
spec 13378 13320 13384
* 10662 13320
* 11123 13323
* 1 13323
= 13387 13388
spec 13350 5 13351
refl 13386
law 13391
subst 13389 10662 13373 13390 13392
= 1 13387
* 11123 1
* 375 70
= 13395 13396
spec 13363 5 13364
spec 13397 13320 13398
subst 13394 13386 13322 13399 13392
subst 13326 13386 13374 13393 13400
subst 13326 13374 13328 13385 13401
subst 13326 13328 13295 13372 13402
* 337 8097
* 234 13404
* 298 8511
* 375 13406
= 13407 13335
= 13406 1
* 337 17
* 5 13410
* 17 11781
= 13412 70
* 298 1
= 13414 13348
spec 66 337 3068
spec 13415 17 13416
refl 13411
law 13418
subst 13413 13410 13320 13417 13419
* 5 337
* 13421 17
* 17 298
* 13423 1
* 17 13414
= 13424 13425
spec 13382 337 13383
spec 13426 17 13427
* 11764 17
* 298 17
* 13430 112
= 13431 6254
spec 13415 5 13416
refl 13429
law 13434
subst 13432 11764 13421 13433 13435
= 1 13431
* 13430 1
* 298 70
= 13438 13439
* 327 5
* 13441 1
* 327 59
= 13442 13443
all 13444
spec 86 337 3068
spec 13445 5 13446
spec 13440 17 13447
subst 13437 13429 13404 13448 13435
subst 13409 13429 13422 13436 13449
subst 13409 13422 13411 13428 13450
subst 13409 13411 13321 13420 13451
refl 13405
law 13453
subst 13408 13404 13321 13452 13454
* 13302 1
* 375 13414
= 13456 13457
spec 13363 337 13364
spec 13458 8097 13459
subst 13319 13405 13322 13455 13460
subst 13319 13322 13295 13403 13461
refl 13313
law 13463
subst 13318 13307 13295 13462 13464
+ 1 13310
= 13311 13466
= 13309 1
* 5 10671
* 17 13346
= 13470 70
refl 13469
law 13472
subst 13471 10671 13291 13352 13473
* 13373 17
spec 13378 17 13384
* 10662 17
* 11123 112
= 13478 6254
refl 13477
law 13480
subst 13479 10662 13373 13390 13481
= 1 13478
spec 13397 17 13398
subst 13483 13477 13306 13484 13481
subst 13468 13477 13475 13482 13485
subst 13468 13475 13469 13476 13486
subst 13468 13469 13292 13474 13487
refl 13308
law 13489
subst 13467 13306 13292 13488 13490
subst 13312 13313 13296 13465 13491
* 13303 1
+ 13335 13456
= 13493 13494
* 4110 1
* 337 1
+ 13497 59
= 13496 13498
all 13499
spec 80 234 3068
spec 13500 13293 13501
spec 13495 8097 13502
subst 13305 13308 13296 13492 13503
* 13300 69
* 13303 572
= 13506 13493
refl 13505
law 13508
subst 13507 69 8097 8505 13509
* 1 572
= 13297 13511
= 13257 1
+ 51 337
* 234 13514
+ 51 298
* 375 13516
= 13517 1
* 234 51
+ 13519 13293
* 375 51
+ 13521 13302
+ 1 13302
= 13522 13523
spec 53 234 3068
refl 13520
law 13526
subst 13524 13519 234 13525 13527
* 375 456
+ 13521 13335
= 13529 13530
* 337 8
+ 11764 13497
= 13532 13533
all 13534
spec 74 234 3068
spec 13535 51 13536
spec 13531 337 13537
subst 13518 13520 13300 13528 13538
= 13257 13335
= 299 1
+ 337 51
+ 1 298
= 3647 13543
spec 15 337 3068
spec 13544 51 13545
+ 298 51
= 1 13547
= 13547 1
s 9398
+ 298 0
s 13551
= 13552 193
add0 337
law 13554
refl 13550
law 13556
subst 13553 9398 337 13555 13557
addS 337 0
law 13559
subst 13549 13550 338 13558 13560
refl 13542
law 13562
subst 13548 13542 338 13561 13563
subst 13541 13542 13514 13546 13564
refl 13250
law 13566
subst 13540 338 13514 13565 13567
subst 13513 13515 13300 13539 13568
refl 13278
law 13570
subst 13512 13250 13300 13569 13571
subst 13299 13505 13301 13510 13572
subst 13299 13301 13296 13504 13573
subst 13298 13278 13296 13574 13571
+ 8097 13321
* 13576 234
+ 8511 13324
* 13578 375
= 13579 1
* 8097 234
* 13321 234
+ 13581 13582
* 8511 375
* 13324 375
+ 13584 13585
= 13586 1
+ 13292 13582
+ 13315 13585
= 13589 13317
= 13585 1
* 13320 234
* 5 13592
* 13323 375
* 17 13594
= 13595 70
= 13594 1
* 337 234
* 17 13598
* 298 375
* 112 13600
= 13601 478
spec 13415 234 13416
refl 13599
law 13604
subst 13602 13598 13293 13603 13605
* 13323 1
* 112 13414
= 13607 13608
spec 13341 337 13342
spec 13609 234 13610
subst 13597 13599 13294 13606 13611
refl 13593
law 13613
subst 13596 13592 13294 13612 13614
* 13324 1
* 17 13607
= 13616 13617
spec 13382 13320 13383
spec 13618 234 13619
subst 13591 13593 13295 13615 13620
refl 13588
law 13622
subst 13590 13582 13295 13621 13623
+ 1 13585
= 13586 13625
* 8511 1
* 17 478
= 13627 13628
spec 13382 17 13383
spec 13629 234 13630
refl 13583
law 13632
subst 13626 13581 13292 13631 13633
subst 13587 13588 13296 13624 13634
* 13578 1
+ 13627 13616
= 13636 13637
+ 12459 5
* 13639 1
* 12459 1
+ 13641 59
= 13640 13642
all 13643
spec 80 8097 3068
spec 13644 13321 13645
spec 13638 234 13646
subst 13580 13583 13296 13635 13647
= 13289 4173
= 13288 1
+ 17 13320
* 13651 5
+ 112 13323
* 13653 17
= 13654 1
* 13320 5
+ 69 13656
* 13323 17
+ 572 13658
= 13659 1
+ 8097 13656
+ 8511 13658
= 13662 8512
= 13658 1
* 17 13421
* 112 13423
= 13666 1
* 8097 337
spec 13629 337 13630
* 69 337
* 572 298
= 13671 13348
refl 13670
law 13673
subst 13672 69 8097 8505 13674
= 1 13671
* 572 1
* 112 70
= 13677 13678
spec 13341 5 13342
spec 13679 337 13680
subst 13676 13670 13665 13681 13674
subst 13667 13670 13668 13675 13682
subst 13667 13668 13321 13669 13683
* 17 11764
* 112 13430
= 13686 478
refl 13685
law 13688
subst 13687 11764 13421 13433 13689
spec 13609 5 13610
subst 13664 13685 13665 13690 13691
subst 13664 13665 13321 13684 13692
refl 13661
law 13694
subst 13663 13656 13321 13693 13695
+ 1 13658
= 13659 13697
refl 13657
law 13699
subst 13698 69 8097 8505 13700
subst 13660 13661 13576 13696 13701
* 13653 1
+ 478 13607
= 13703 13704
* 5360 1
+ 8638 59
= 13706 13707
all 13708
spec 80 17 3068
spec 13709 13320 13710
spec 13705 5 13711
subst 13655 13657 13576 13702 13712
= 13288 5413
= 13282 1
* 13514 17
* 13516 112
= 13717 1
+ 5395 13410
+ 6237 11781
= 13720 1
+ 17 13410
+ 112 11781
= 13723 113
refl 13722
law 13725
subst 13724 13410 13320 13417 13726
+ 1 11781
= 13720 13728
refl 13719
law 13730
subst 13729 5395 17 6242 13731
subst 13721 13722 13651 13727 13732
* 13516 1
+ 55 13414
= 13734 13735
spec 4168 337 4169
spec 13736 17 13737
subst 13718 13719 13651 13733 13738
= 13282 6254
refl 13285
law 13741
subst 13740 338 13514 13565 13742
subst 13715 13716 13651 13739 13743
refl 13286
law 13745
subst 13714 13285 13651 13744 13746
subst 13650 13652 13576 13713 13747
refl 13287
law 13749
subst 13649 13286 13576 13748 13750
subst 13290 13577 13296 13648 13751
subst 13290 13296 13278 13575 13752
= 1 13289
* 1511 234
s 13755
+ 13756 1
= 13757 1589
imp 13758 89
all 13759
imp 13760 89
+ 1594 13755
= 17 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13761 13767
imp 13768 89
imp 13769 89
imp 1586 13770
imp 13771 89
imp 13772 89
imp 252 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
* 1476 375
s 13782
+ 13783 1
= 13784 1660
imp 13785 89
all 13786
imp 13787 89
+ 1665 13782
= 17 13789
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 13788 13794
imp 13795 89
imp 13796 89
imp 1657 13797
imp 13798 89
imp 13799 89
imp 252 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
+ 338 127
= 13809 299
+ 1921 1
= 13811 299
imp 13812 89
all 13813
imp 13814 89
imp 13815 3993
= 6496 1043
imp 13817 89
all 13818
imp 13819 89
= 10932 1157
= 169 7827
imp 13822 89
all 13823
imp 13824 89
imp 13825 292
all 13826
all 13827
s 4910
* 13829 5
s 13830
= 297 13831
imp 13832 89
all 13833
imp 13834 89
* 1 13831
+ 13836 234
= 17 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13835 13842
imp 13843 89
imp 13844 89
imp 13828 13845
imp 13846 89
imp 13847 89
imp 252 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 10968 7666
imp 13857 89
imp 13858 89
imp 13856 13859
imp 13860 89
imp 13861 89
imp 13821 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13820 13876
imp 13877 89
imp 13816 13878
imp 13879 89
+ 1587 1
= 13881 1043
imp 13882 89
all 13883
imp 13884 89
imp 13885 7728
= 6600 1511
imp 13887 89
all 13888
imp 13889 89
+ 1157 112
= 13891 1120
= 169 7914
imp 13893 89
all 13894
imp 13895 89
imp 13896 292
all 13897
all 13898
s 7742
* 13900 5
s 13901
= 297 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 234
= 17 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
imp 13915 89
imp 13899 13916
imp 13917 89
imp 13918 89
imp 252 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
= 336 13831
imp 13928 89
all 13929
imp 13930 89
+ 13836 127
= 17 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13931 13937
imp 13938 89
imp 13939 89
imp 13828 13940
imp 13941 89
imp 13942 89
imp 252 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 13951 7775
imp 13952 89
imp 13953 89
imp 13927 13954
imp 13955 89
imp 13956 89
imp 13892 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13890 13971
imp 13972 89
imp 13886 13973
imp 13974 89
+ 299 234
= 13976 1043
* 1157 337
s 13978
+ 13979 1
= 13980 10765
imp 13981 89
all 13982
imp 13983 89
+ 10770 13978
= 17 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13984 13990
imp 13991 89
imp 13992 89
imp 10762 13993
imp 13994 89
imp 13995 89
imp 252 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
* 13282 1
* 14005 375
= 14006 13283
imp 8179 14007
imp 13808 14008
imp 14004 14009
imp 13977 14010
imp 13975 14011
+ 1658 1
= 14013 1511
imp 14014 89
all 14015
imp 14016 89
imp 14017 7812
= 7723 1476
imp 14019 89
all 14020
imp 14021 89
+ 1120 112
= 14023 3707
= 169 8019
imp 14025 89
all 14026
imp 14027 89
imp 14028 292
all 14029
all 14030
s 7827
* 14032 5
s 14033
= 297 14034
imp 14035 89
all 14036
imp 14037 89
* 1 14034
+ 14039 234
= 17 14040
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 14038 14045
imp 14046 89
imp 14047 89
imp 14031 14048
imp 14049 89
imp 14050 89
imp 252 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
= 336 13902
imp 14060 89
all 14061
imp 14062 89
+ 13907 127
= 17 14064
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 14063 14069
imp 14070 89
imp 14071 89
imp 13899 14072
imp 14073 89
imp 14074 89
imp 252 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 7860
imp 14084 89
imp 14085 89
imp 14059 14086
imp 14087 89
imp 14088 89
imp 14024 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14022 14103
imp 14104 89
imp 14018 14105
imp 14106 89
+ 1043 375
= 14108 1511
* 1120 298
s 14110
+ 14111 1
= 14112 10840
imp 14113 89
all 14114
imp 14115 89
+ 10845 14110
= 17 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
imp 14124 89
imp 10837 14125
imp 14126 89
imp 14127 89
imp 252 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
= 3430 13755
imp 7562 14137
imp 10790 14138
imp 14136 14139
imp 14109 14140
imp 14107 14141
all 14142
+ 10763 1
= 14144 1476
imp 14145 89
all 14146
imp 14147 89
= 298 0
imp 14148 14149
= 7807 1157
imp 14151 89
all 14152
imp 14153 89
+ 3707 112
= 14155 4910
s 7906
= 169 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 292
all 14162
all 14163
s 7914
* 14165 5
s 14166
= 297 14167
imp 14168 89
all 14169
imp 14170 89
* 1 14167
+ 14172 234
= 17 14173
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 14171 14178
imp 14179 89
imp 14180 89
imp 14164 14181
imp 14182 89
imp 14183 89
imp 252 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
= 336 14034
imp 14193 89
all 14194
imp 14195 89
+ 14039 127
= 17 14197
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 14196 14202
imp 14203 89
imp 14204 89
imp 14031 14205
imp 14206 89
imp 14207 89
imp 252 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
* 59 1156
= 14217 17
imp 14218 89
imp 403 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
imp 14224 89
imp 14192 14225
imp 14226 89
imp 14227 89
imp 14156 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14154 14242
imp 14243 89
imp 14150 14244
imp 14245 89
+ 1511 337
= 14247 1476
imp 7649 1186
imp 10865 14249
imp 12830 14250
imp 14248 14251
imp 14246 14252
all 14253
all 14254
+ 10838 1
= 14256 1157
imp 14257 89
all 14258
imp 14259 89
= 327 0
imp 14260 14261
= 7893 1120
imp 14263 89
all 14264
imp 14265 89
+ 4910 112
= 14267 7742
s 8011
= 169 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 292
all 14274
all 14275
s 8019
* 14277 5
s 14278
= 297 14279
imp 14280 89
all 14281
imp 14282 89
* 1 14279
+ 14284 234
= 17 14285
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 14283 14290
imp 14291 89
imp 14292 89
imp 14276 14293
imp 14294 89
imp 14295 89
imp 252 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
= 336 14167
imp 14305 89
all 14306
imp 14307 89
+ 14172 127
= 17 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14308 14314
imp 14315 89
imp 14316 89
imp 14164 14317
imp 14318 89
imp 14319 89
imp 252 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
* 59 1119
= 14329 17
imp 14330 89
imp 403 14331
imp 14332 89
imp 14333 89
imp 14328 14334
imp 14335 89
imp 14336 89
imp 14304 14337
imp 14338 89
imp 14339 89
imp 14268 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14266 14354
imp 14355 89
imp 14262 14356
imp 14357 89
imp 403 7662
imp 10968 14359
imp 13856 14360
imp 13821 14361
imp 14358 14362
all 14363
all 14364
all 14365
+ 10941 1
= 14367 1120
imp 14368 89
all 14369
imp 14370 89
imp 14371 1102
= 8000 3707
imp 14373 89
all 14374
imp 14375 89
+ 7742 112
= 14377 7827
v n22
s 14379
= 169 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 292
all 14385
all 14386
s 14157
* 14388 5
s 14389
= 297 14390
imp 14391 89
all 14392
imp 14393 89
* 1 14390
+ 14395 234
= 17 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14394 14401
imp 14402 89
imp 14403 89
imp 14387 14404
imp 14405 89
imp 14406 89
imp 252 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
= 336 14279
imp 14416 89
all 14417
imp 14418 89
+ 14284 127
= 17 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14419 14425
imp 14426 89
imp 14427 89
imp 14276 14428
imp 14429 89
imp 14430 89
imp 252 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 1190
imp 14440 89
imp 14441 89
imp 14415 14442
imp 14443 89
imp 14444 89
imp 14378 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14376 14459
imp 14460 89
imp 14372 14461
imp 14462 89
imp 13951 1443
imp 13927 14464
imp 13892 14465
imp 14463 14466
all 14467
all 14468
all 14469
all 14470
+ 13829 1
= 14472 375
imp 14473 89
all 14474
imp 14475 89
imp 14476 1102
= 1104 4910
imp 14478 89
all 14479
imp 14480 89
= 1109 7914
v n23
s 14483
= 169 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 292
all 14489
all 14490
s 14269
* 14492 5
s 14493
= 297 14494
imp 14495 89
all 14496
imp 14497 89
* 1 14494
+ 14499 234
= 17 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14498 14505
imp 14506 89
imp 14507 89
imp 14491 14508
imp 14509 89
imp 14510 89
imp 252 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 1193
imp 14520 89
imp 14521 89
imp 14482 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14481 14536
imp 14537 89
imp 14477 14538
imp 14539 89
= 1033 3707
imp 14059 1444
imp 14541 14542
imp 14540 14543
all 14544
all 14545
all 14546
all 14547
all 14548
spec 1453 299 3068
spec 14549 338 14550
spec 14471 234 14551
spec 14366 127 14552
spec 14255 13282 14553
spec 14143 13285 14554
spec 14012 5 14555
mp 13880 14556 3068
= 13976 1
= 10103 193
refl 9790
law 14560
subst 14559 9699 298 3068 14561
+ 127 337
+ 51 14563
= 1 10103
= 10103 1
+ 14563 51
+ 234 298
+ 14568 51
= 14569 1
+ 127 13514
spec 11244 337 11250
+ 127 13542
+ 234 13547
= 14574 2372
refl 14573
law 14576
subst 14575 13542 13514 13546 14577
+ 14568 1
+ 234 3647
= 14579 14580
= 6956 11245
all 14582
spec 23 127 3068
spec 14583 337 14584
spec 14581 51 14585
subst 14570 14573 14571 14578 14586
subst 14570 14571 14564 14572 14587
s 14563
= 1 14569
+ 14563 0
s 14591
+ 14568 0
s 14593
= 14594 193
add0 14563
law 14596
refl 14592
law 14598
subst 14595 14591 14563 14597 14599
addS 14563 0
law 14601
subst 14570 14592 14589 14600 14602
refl 14567
law 14604
subst 14590 14567 14589 14603 14605
spec 13544 127 13545
subst 14559 9699 14563 14607 14561
subst 14566 14589 14567 14606 14608
subst 14566 14567 14564 14588 14609
subst 14565 9790 14564 14610 14561
+ 13514 127
+ 13516 234
= 14613 1
+ 51 9699
+ 51 2158
= 14616 456
refl 14615
law 14618
subst 14617 9699 14563 14607 14619
+ 13516 1
+ 51 3647
= 14621 14622
spec 4620 337 4621
spec 14623 127 14624
subst 14614 14615 14564 14620 14625
= 13976 11171
refl 13809
law 14628
subst 14627 338 13514 13565 14629
subst 14558 14612 14564 14626 14630
subst 14558 14564 9790 14611 14631
subst 14558 9790 299 14562 14632
mp 13810 14557 14633
= 2568 1478
imp 14635 89
all 14636
imp 14637 89
+ 1483 375
= 17 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14638 14644
imp 14645 89
imp 14646 89
imp 1475 14647
imp 14648 89
imp 14649 89
imp 252 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
all 14656
imp 14657 89
= 374 1159
imp 14659 89
all 14660
imp 14661 89
+ 1164 112
= 17 14663
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
imp 14662 14668
imp 14669 89
imp 14670 89
imp 1155 14671
imp 14672 89
imp 14673 89
imp 252 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
* 1157 112
s 14683
+ 14684 1
= 14685 10765
imp 14686 89
all 14687
imp 14688 89
+ 10770 14683
= 17 14690
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 14689 14695
imp 14696 89
imp 14697 89
imp 10762 14698
imp 14699 89
imp 14700 89
imp 252 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14682 14709
spec 1027 298 3068
spec 14710 112 14711
mp 14658 14712 3068
mp 13808 14634 14713
* 1476 112
s 14715
+ 14716 1
= 14717 1660
imp 14718 89
all 14719
imp 14720 89
+ 1665 14715
= 17 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14721 14727
imp 14728 89
imp 14729 89
imp 1657 14730
imp 14731 89
imp 14732 89
imp 252 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 7722 14741
spec 1027 337 3068
spec 14742 17 14743
mp 1796 14744 3068
mp 13781 14714 14745
mp 365 14746 3068
subst 13754 13287 13282 14747 13750
subst 13284 13287 13278 13753 14748
* 1043 1
= 13280 14750
= 9699 298
imp 8190 7728
imp 6634 7778
imp 14754 89
imp 14755 89
imp 8196 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 8195 14770
imp 14771 89
imp 14753 14772
imp 14773 89
imp 8232 7812
imp 7769 7863
imp 14776 89
imp 14777 89
imp 8238 14778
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
imp 14789 89
all 14790
imp 14791 89
imp 8237 14792
imp 14793 89
imp 14775 14794
imp 14795 89
= 2158 327
= 1097 1159
imp 14798 89
all 14799
imp 14800 89
+ 1164 337
= 17 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14801 14807
imp 14808 89
imp 14809 89
imp 1155 14810
imp 14811 89
imp 14812 89
imp 252 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
* 478 337
= 14822 127
imp 8179 14823
imp 14658 14824
imp 14821 14825
imp 14797 14826
imp 14796 14827
imp 8275 14149
imp 7965 14222
imp 14830 89
imp 14831 89
imp 7854 14832
imp 14833 89
imp 14834 89
imp 8281 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 8280 14849
imp 14850 89
imp 14829 14851
imp 14852 89
= 9620 253
= 6496 1122
imp 14855 89
all 14856
imp 14857 89
+ 1127 298
= 17 14859
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 14858 14864
imp 14865 89
imp 14866 89
imp 1118 14867
imp 14868 89
imp 14869 89
imp 252 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
= 1185 234
imp 7562 14879
imp 1184 14880
imp 14878 14881
imp 14854 14882
imp 14853 14883
all 14884
imp 8317 14261
imp 8349 14334
imp 14887 89
imp 14888 89
imp 7941 14889
imp 14890 89
imp 14891 89
imp 8325 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 8323 14906
imp 14907 89
imp 14886 14908
imp 14909 89
= 9714 1035
imp 7649 7662
imp 3545 14912
imp 6530 14913
imp 14911 14914
imp 14910 14915
all 14916
all 14917
= 8000 1156
imp 14919 89
all 14920
imp 14921 89
= 253 0
imp 14922 14923
+ 1156 1
= 14925 1119
imp 14926 89
all 14927
imp 14928 89
+ 1111 112
= 14930 3664
= 336 7916
imp 14932 89
all 14933
imp 14934 89
+ 7921 127
= 17 14936
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
imp 14935 14941
imp 14942 89
imp 14943 89
imp 7913 14944
imp 14945 89
imp 14946 89
imp 252 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
* 59 1148
= 14956 17
imp 14957 89
imp 403 14958
imp 14959 89
imp 14960 89
imp 14955 14961
imp 14962 89
imp 14963 89
imp 8046 14964
imp 14965 89
imp 14966 89
imp 14931 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
imp 14929 14981
imp 14982 89
imp 14924 14983
imp 14984 89
imp 403 7771
imp 3734 14986
imp 6634 14987
imp 8196 14988
imp 14985 14989
all 14990
all 14991
all 14992
+ 3707 1
= 14994 1119
imp 14995 89
all 14996
imp 14997 89
imp 14998 1102
+ 1119 1
= 15000 1148
imp 15001 89
all 15002
imp 15003 89
+ 3664 112
= 15005 3847
= 169 14379
imp 15007 89
all 15008
imp 15009 89
imp 15010 292
all 15011
all 15012
* 14157 5
s 15014
= 297 15015
imp 15016 89
all 15017
imp 15018 89
* 1 15015
+ 15020 234
= 17 15021
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 15019 15026
imp 15027 89
imp 15028 89
imp 15013 15029
imp 15030 89
imp 15031 89
imp 252 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
= 336 8021
imp 15041 89
all 15042
imp 15043 89
+ 8026 127
= 17 15045
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 15044 15050
imp 15051 89
imp 15052 89
imp 8018 15053
imp 15054 89
imp 15055 89
imp 252 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 1190
imp 15065 89
imp 15066 89
imp 15040 15067
imp 15068 89
imp 15069 89
imp 15006 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15004 15084
imp 15085 89
imp 14999 15086
imp 15087 89
imp 4937 1443
imp 7769 15089
imp 8238 15090
imp 15088 15091
all 15092
all 15093
all 15094
all 15095
+ 4910 1
= 15097 375
imp 15098 89
all 15099
imp 15100 89
imp 15101 1102
= 1104 1111
imp 15103 89
all 15104
imp 15105 89
= 1109 4438
= 169 14483
imp 15108 89
all 15109
imp 15110 89
imp 15111 292
all 15112
all 15113
* 14269 5
s 15115
= 297 15116
imp 15117 89
all 15118
imp 15119 89
* 1 15116
+ 15121 234
= 17 15122
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
imp 15120 15127
imp 15128 89
imp 15129 89
imp 15114 15130
imp 15131 89
imp 15132 89
imp 252 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 1193
imp 15142 89
imp 15143 89
imp 15107 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15106 15158
imp 15159 89
imp 15102 15160
imp 15161 89
= 1033 1148
imp 7854 1444
imp 15163 15164
imp 15162 15165
all 15166
all 15167
all 15168
all 15169
all 15170
spec 1453 298 3068
spec 15171 337 15172
spec 15096 375 15173
spec 14993 127 15174
spec 14918 112 15175
spec 14885 17 15176
spec 14828 5 15177
mp 14774 15178 3068
mp 14752 15179 3068
mp 14658 15180 3068
mp 1796 15181 3068
mp 365 15182 3068
refl 13277
law 15184
subst 14751 13276 112 15183 15185
subst 13281 13282 13278 14749 15186
* 5 13375
* 17 13302
* 5 15189
+ 15188 15190
= 1 13280
* 13516 15188
+ 51 327
* 112 337
* 17 15195
* 15194 15196
= 15197 1
* 51 15188
* 298 15188
+ 15199 15200
* 51 15196
* 327 15196
+ 15202 15203
= 15204 1
+ 15188 15200
+ 15196 15203
+ 15196 1
= 15207 15208
= 15203 1
* 298 13375
* 5 15211
* 327 15195
* 17 15213
= 15214 70
= 15213 1
* 17 13600
* 327 337
* 112 15218
= 15219 478
* 327 1
* 1 327
= 15221 15222
spec 66 298 3068
spec 15223 375 15224
refl 15217
law 15226
subst 15220 13600 13302 15225 15227
* 13423 375
* 112 327
* 15230 1
* 112 15221
= 15231 15232
spec 13341 298 13342
spec 15233 375 15234
* 13430 375
* 327 112
* 15237 337
* 1 337
= 15238 15239
spec 15223 17 15224
refl 15236
law 15242
subst 15240 13430 13423 15241 15243
= 1 15238
* 15237 1
* 327 478
= 15246 15247
* 253 5
* 15249 1
* 253 59
= 15250 15251
all 15252
spec 86 298 3068
spec 15253 17 15254
spec 15248 375 15255
subst 15245 15236 15211 15256 15243
subst 15216 15236 15229 15244 15257
subst 15216 15229 15217 15235 15258
subst 15216 15217 15189 15228 15259
refl 15212
law 15261
subst 15215 15211 15189 15260 15262
* 5 298
* 15264 13375
* 17 327
* 15266 1
* 17 15221
= 15267 15268
spec 13382 298 13383
spec 15269 13375 15270
* 11791 13375
* 327 17
* 15273 15195
* 1 15195
= 15274 15275
spec 15223 5 15224
refl 15272
law 15278
subst 15276 11791 15264 15277 15279
= 1 15274
* 15273 1
* 327 70
= 15282 15283
spec 15253 5 15254
spec 15284 13375 15285
subst 15281 15272 15200 15286 15279
subst 15210 15272 15265 15280 15287
subst 15210 15265 15212 15271 15288
subst 15210 15212 15190 15263 15289
refl 15206
law 15291
subst 15209 15200 15190 15290 15292
+ 1 15203
= 15204 15294
spec 56 15188 3068
refl 15201
law 15297
subst 15295 15199 15188 15296 15298
subst 15205 15206 15191 15293 15299
* 15194 1
+ 55 15221
= 15301 15302
spec 4168 298 4169
spec 15303 15188 15304
subst 15198 15201 15191 15300 15305
* 13516 13276
* 15194 13279
= 15308 15301
= 13279 1
* 8097 375
spec 13629 375 13630
= 13279 15239
refl 13276
law 15314
subst 15313 69 8097 8505 15315
subst 15310 15311 15188 15312 15316
refl 15307
law 15318
subst 15309 13276 15188 15317 15319
* 1 13279
= 13280 15321
= 1043 1
+ 1 327
= 4896 15324
spec 15 298 3068
spec 15325 51 15326
+ 327 51
= 1 15328
= 15328 1
+ 327 0
s 15331
= 15332 193
add0 298
law 15334
refl 13552
law 15336
subst 15333 13551 298 15335 15337
addS 298 0
law 15339
subst 15330 13552 299 15338 15340
refl 13547
law 15342
subst 15329 13547 299 15341 15343
subst 15323 13547 13516 15327 15344
subst 15322 299 13516 15345 15185
subst 13281 15307 15193 15320 15346
subst 13281 15193 15191 15306 15347
subst 15192 13277 15191 15348 15185
* 13303 8097
* 337 327
+ 337 15351
* 15352 8511
= 15353 1
* 375 8097
* 13302 8097
+ 15355 15356
* 337 8511
* 15351 8511
+ 15358 15359
= 15360 1
+ 15188 15356
+ 15196 15359
= 15363 15208
= 15359 1
* 5 13423
* 375 15366
* 17 15230
* 337 15368
= 15369 1
* 375 13423
* 5 15371
* 337 15230
* 17 15373
= 15374 70
= 15373 1
* 13375 298
* 15195 1
* 112 13497
= 15378 15379
spec 13341 375 13342
spec 15380 298 15381
* 11123 298
* 337 112
* 15384 327
= 15385 15222
= 13497 15239
spec 66 375 3068
spec 15387 17 15388
refl 15383
law 15390
subst 15386 11123 13375 15389 15391
= 1 15385
* 15384 1
* 337 478
= 15394 15395
* 11791 1
* 298 59
= 15397 15398
all 15399
spec 86 375 3068
spec 15400 17 15401
spec 15396 298 15402
subst 15393 15383 15371 15403 15391
subst 15376 15383 15377 15392 15404
subst 15376 15377 15189 15382 15405
refl 15372
law 15407
subst 15375 15371 15189 15406 15408
* 5 375
* 15410 13423
* 13320 1
* 17 13497
= 15412 15413
spec 13382 375 13383
spec 15414 13423 15415
* 11737 13423
* 13410 15230
* 1 15230
= 15418 15419
spec 15387 5 15388
refl 15417
law 15422
subst 15420 11737 15410 15421 15423
= 1 15418
* 13410 1
* 337 70
= 15426 15427
spec 15400 5 15401
spec 15428 13423 15429
subst 15425 15417 15367 15430 15423
subst 15370 15417 15411 15424 15431
subst 15370 15411 15372 15416 15432
subst 15370 15372 15190 15409 15433
* 298 8097
* 375 15435
* 327 8511
* 337 15437
= 15438 13497
= 15437 1
* 5 13430
* 17 15237
= 15442 70
refl 15441
law 15444
subst 15443 13430 13423 15241 15445
* 15264 17
spec 15269 17 15270
* 11791 17
* 15273 112
= 15450 6254
refl 15449
law 15452
subst 15451 11791 15264 15277 15453
= 1 15450
spec 15284 17 15285
subst 15455 15449 15435 15456 15453
subst 15440 15449 15447 15454 15457
subst 15440 15447 15441 15448 15458
subst 15440 15441 15366 15446 15459
refl 15436
law 15461
subst 15439 15435 15366 15460 15462
* 15351 1
* 337 15221
= 15464 15465
spec 15400 298 15401
spec 15466 8097 15467
subst 15365 15436 15367 15463 15468
subst 15365 15367 15190 15434 15469
refl 15362
law 15471
subst 15364 15356 15190 15470 15472
+ 1 15359
= 15360 15474
= 15358 1
* 5 11123
* 17 15384
= 15478 70
refl 15477
law 15480
subst 15479 11123 13375 15389 15481
* 15410 17
spec 15414 17 15415
* 11737 17
* 13410 112
= 15486 6254
refl 15485
law 15488
subst 15487 11737 15410 15421 15489
= 1 15486
spec 15428 17 15429
subst 15491 15485 15355 15492 15489
subst 15476 15485 15483 15490 15493
subst 15476 15483 15477 15484 15494
subst 15476 15477 15188 15482 15495
refl 15357
law 15497
subst 15475 15355 15188 15496 15498
subst 15361 15362 15191 15473 15499
* 15352 1
+ 13497 15464
= 15501 15502
* 7013 1
+ 13414 59
= 15504 15505
all 15506
spec 80 375 3068
spec 15507 13302 15508
spec 15503 8097 15509
subst 15354 15357 15191 15500 15510
* 13303 69
* 15352 572
= 15513 15501
refl 15512
law 15515
subst 15514 69 8097 8505 15516
= 13274 13511
= 13255 1
* 13516 375
* 15194 337
= 15521 1
+ 4145 13600
* 51 337
+ 15524 15218
= 15525 1
+ 375 13600
+ 337 15218
= 15528 3468
refl 15527
law 15530
subst 15529 13600 13302 15225 15531
+ 1 15218
= 15525 15533
spec 56 375 3068
refl 15523
law 15536
subst 15534 4145 375 15535 15537
subst 15526 15527 13303 15532 15538
spec 15303 375 15304
subst 15522 15523 13303 15539 15540
= 13255 15239
refl 13249
law 15543
subst 15542 299 13516 15345 15544
subst 15519 15520 13303 15541 15545
* 13249 69
refl 15547
law 15548
subst 15518 13249 13303 15546 15549
subst 13275 15512 15350 15517 15550
subst 13275 15350 15191 15511 15551
subst 13275 15191 13277 15349 15552
subst 13275 13277 13278 15187 15553
subst 13273 69 193 3068 15554
mp 13254 13270 15555
mp 13251 3068 15556
intro 15557
gen 15558
mp 13217 13248 15559
intro 15560
dne 15561
mp 13214 3068 15562
intro 15563
gen 15564
mp 13211 13212 15565
intro 15566
dne 15567
mp 13209 3068 15568
intro 15569
gen 15570
mp 13205 13206 15571
intro 15572
dne 15573
mp 13207 3068 15574
intro 15575
gen 15576
mp 13205 13206 15577
intro 15578
dne 15579
mp 13203 3068 15580
intro 15581
gen 15582
mp 1769 13202 15583
intro 15584
dne 15585
mp 2314 3068 15586
intro 15587
= 789 2381
imp 9490 191
imp 1460 15590
spec 7295 17 7296
spec 15591 5 15592
mp 1765 15593 3068
mp 1844 15594 3068
subst 2424 5 0 15595 5086
* 335 0
= 15597 6945
imp 1648 191
imp 1685 1621
imp 15600 89
imp 15601 89
imp 1650 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 785 15616
imp 15617 89
imp 15599 15618
imp 15619 89
imp 15620 191
imp 1648 15621
= 12668 17
imp 15623 89
all 15624
imp 15625 89
imp 15626 191
= 25 376
imp 15628 89
all 15629
imp 15630 89
= 1033 1043
imp 12702 1735
imp 15633 89
imp 15634 89
imp 15632 15635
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
imp 15646 89
all 15647
imp 15648 89
imp 15631 15649
imp 15650 89
imp 15627 15651
imp 15652 89
imp 15653 191
imp 15626 15654
all 15655
spec 1760 373 3068
spec 15656 168 15657
spec 15622 1 15658
= 1644 6
imp 15660 89
all 15661
imp 15662 89
imp 3369 15663
spec 175 373 3068
spec 15664 17 15665
mp 1765 15666 3068
mp 1977 15659 15667
mp 2311 15668 3068
subst 12220 1 0 15669 12222
= 15597 1
* 0 168
= 1 13177
= 13177 1
* 0 6834
spec 49 6834 3068
= 13177 48
refl 15672
law 15678
subst 15677 168 6834 6887 15679
subst 15674 15675 0 15676 15680
subst 15673 15672 0 15681 15679
* 6836 0
mul0 6836
law 15684
* 1 0
= 15597 15686
* 373 0
refl 15688
law 15689
subst 15687 373 6836 12484 15690
subst 15671 15683 0 15685 15691
subst 15671 0 15672 15682 15692
subst 15598 0 1 15670 15693
subst 15589 0 5 15596 15694
mp 2314 3068 15695
intro 15696
mp 13200 15588 15697
intro 15698
dne 15699
intro 15700
intro 15701
gen 15702
gen 15703
gen 15704
gen 15705
mp 2320 13199 15706
intro 15707
+ 12422 1
= 15709 148
imp 15710 89
all 15711
imp 15712 89
= 2278 12422
imp 15714 89
all 15715
imp 15716 89
* 234 112
s 15718
+ 15719 1
= 15720 12611
imp 15721 89
all 15722
imp 15723 89
+ 12611 1
= 15725 5
imp 15726 89
all 15727
imp 15728 89
= 15720 5
imp 15730 89
all 15731
imp 15732 89
imp 15729 15733
imp 15724 15734
* 375 127
s 15736
+ 15737 1
= 15738 17
imp 15739 89
all 15740
imp 15741 89
= 15738 5
imp 15743 89
all 15744
imp 15745 89
imp 108 15746
imp 15742 15747
all 15748
s 148
spec 125 15750 3068
spec 15749 2312 15751
spec 15735 70 15752
+ 146 51
+ 15754 1
= 15755 12422
imp 15756 89
all 15757
imp 15758 89
= 2278 15754
imp 15760 89
all 15761
imp 15762 89
+ 15718 51
= 15720 15764
imp 15765 89
all 15766
imp 15767 89
+ 15764 1
= 15769 5
imp 15770 89
all 15771
imp 15772 89
imp 15773 15733
imp 15768 15774
+ 148 51
spec 15749 15776 15751
spec 15775 2312 15777
= 15750 15776
= 2277 1
imp 15780 15733
spec 110 15750 3068
spec 15781 15776 15782
+ 51 8402
= 1 15754
= 15754 1
+ 8402 51
= 13045 13071
spec 15 8402 3068
spec 15788 51 15789
= 15754 4703
spec 12525 5 12526
refl 15776
law 15793
subst 15791 148 8402 15792 15794
subst 15786 15787 15784 15790 15795
subst 15785 15776 15784 15796 15794
s 8402
+ 13042 51
= 1 15799
= 15799 1
+ 8402 0
s 15802
+ 13042 0
s 15804
= 15805 193
add0 8402
law 15807
refl 15803
law 15809
subst 15806 15802 8402 15808 15810
addS 8402 0
law 15812
subst 15801 15803 15798 15811 15813
refl 15787
law 15815
subst 15800 15787 15798 15814 15816
= 2277 193
refl 15750
law 15819
subst 15818 148 8402 15792 15820
subst 15780 15798 15787 15817 15821
subst 15780 15787 15784 15790 15822
subst 15780 15784 15776 15797 15823
mp 15779 15783 15824
mp 15763 15778 15825
+ 146 17
+ 15827 1
= 15828 12422
imp 15829 89
all 15830
imp 15831 89
= 15755 15827
imp 15833 89
all 15834
imp 15835 89
+ 15718 112
= 15769 15837
imp 15838 89
all 15839
imp 15840 89
+ 15837 1
= 15842 5
imp 15843 89
all 15844
imp 15845 89
imp 15846 15773
imp 15841 15847
+ 15736 51
+ 15849 1
= 15850 17
imp 15851 89
all 15852
imp 15853 89
= 15850 5
imp 15855 89
all 15856
imp 15857 89
imp 108 15858
imp 15854 15859
all 15860
+ 148 5
spec 125 15776 3068
spec 15861 15862 15863
spec 15848 2312 15864
= 147 146
imp 15866 89
all 15867
imp 15868 89
+ 15718 1
= 15870 15718
imp 15871 89
all 15872
imp 15873 89
+ 15718 5
= 15769 15875
imp 15876 89
all 15877
imp 15878 89
imp 469 15879
imp 15874 15880
+ 15736 1
= 15882 15736
imp 15883 89
all 15884
imp 15885 89
+ 15736 17
+ 15887 1
+ 15736 5
= 15888 15889
imp 15890 89
all 15891
imp 15892 89
imp 108 15893
imp 15886 15894
all 15895
+ 13598 1
= 15897 112
imp 15898 89
all 15899
imp 15900 89
+ 13598 17
+ 15902 1
= 15903 135
imp 15904 89
all 15905
imp 15906 89
imp 108 15907
imp 15901 15908
all 15909
all 15910
spec 144 148 3068
spec 15911 148 15912
spec 15896 51 15913
spec 15881 5 15914
spec 92 148 3068
mp 15869 15915 15916
mp 465 15917 3068
mp 15836 15865 15918
= 15862 2312
= 15827 1
imp 15921 15846
spec 110 15862 3068
spec 15922 2312 15923
= 1 12422
= 12422 1
* 6836 5
* 11210 17
= 15928 1
+ 238 148
+ 5395 146
= 15931 1
+ 5 148
+ 17 146
= 15934 25
refl 15933
law 15936
subst 15935 148 8402 15792 15937
+ 1 146
= 15931 15939
refl 15930
law 15941
subst 15940 238 5 5401 15942
subst 15932 15933 13040 15938 15943
* 11210 1
+ 55 8638
= 15945 15946
spec 4168 112 4169
spec 15947 5 15948
subst 15929 15930 13040 15944 15949
= 12422 5413
refl 2312
law 15952
subst 15951 373 6836 12484 15953
subst 15926 15927 13040 15950 15954
subst 15925 2312 13040 15955 15953
+ 8402 5
spec 15788 5 15789
= 15827 42
refl 15862
law 15960
subst 15959 148 8402 15792 15961
subst 15921 15957 13040 15958 15962
subst 15921 13040 2312 15956 15963
mp 15920 15924 15964
mp 15832 15919 15965
mp 15759 15826 15966
mp 15717 15753 15967
= 15725 2457
imp 15969 89
all 15970
imp 15971 89
imp 121 15972
imp 1460 15973
* 376 17
+ 15975 1
= 15976 10662
imp 15977 89
all 15978
imp 15979 89
imp 108 15980
imp 4715 15981
all 15982
+ 13285 1
= 15984 148
imp 15985 89
all 15986
imp 15987 89
imp 108 15988
imp 6421 15989
all 15990
all 15991
spec 157 373 3068
spec 15992 17 15993
spec 15983 5 15994
spec 15974 1 15995
mp 1765 15996 3068
mp 108 15997 3068
mp 15713 15968 15998
intro 15999
intro 16000
intro 16001
gen 16002
gen 16003
gen 16004
gen 16005
mp 2289 15708 16006
intro 16007
imp 512 504
spec 206 5 3068
spec 16009 1 16010
mp 200 16011 3068
imp 1770 595
imp 132 191
imp 16014 89
imp 16013 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
spec 16018 1 3068
intro 3068
mp 2267 3068 16022
mp 117 3068 3068
intro 16024
dne 16025
intro 16026
mp 2268 16023 16027
intro 16028
mp 2271 16021 16029
intro 16030
mp 16020 3068 16031
intro 16032
gen 16033
mp 203 16012 16034
intro 16035
dne 16036
mp 2274 3068 16037
intro 16038
= 6264 5
imp 204 16040
imp 108 231
imp 16042 89
imp 16041 16043
imp 16044 89
spec 2272 0 3068
= 5282 1
spec 214 1 3068
spec 213 5 16048
mp 204 16049 3068
mp 108 16050 3068
add0 1
law 16052
subst 16047 1 5 16051 16053
intro 16054
mp 16041 3068 16055
intro 3995
mp 16042 16056 16057
intro 16058
mp 16045 16046 16059
intro 16060
mp 2274 3068 16061
intro 16062
mp 200 16039 16063
intro 16064
dne 16065
gen 16066
gen 16067
mp 2276 16008 16068
intro 16069
s 6955
+ 16071 1
= 16072 127
imp 16073 89
all 16074
imp 16075 89
imp 16076 1461
= 128 6955
imp 16078 89
all 16079
imp 16080 89
+ 327 127
= 1467 16082
+ 1148 327
= 169 16084
imp 16085 89
all 16086
imp 16087 89
imp 16088 292
all 16089
all 16090
+ 1156 337
s 16092
* 16093 5
s 16094
= 297 16095
imp 16096 89
all 16097
imp 16098 89
* 1 16095
+ 16100 234
= 17 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16099 16106
imp 16107 89
imp 16108 89
imp 16091 16109
imp 16110 89
imp 16111 89
imp 252 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 16120 1547
imp 16121 89
imp 16122 89
imp 16083 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16081 16137
imp 16138 89
imp 16077 16139
imp 16140 89
s 6965
+ 16142 1
= 16143 234
imp 16144 89
all 16145
imp 16146 89
imp 16147 191
= 2372 6965
imp 16149 89
all 16150
imp 16151 89
= 2742 8861
= 297 8875
imp 16154 89
all 16155
imp 16156 89
+ 8880 234
= 17 16158
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 16157 16163
imp 16164 89
imp 16165 89
imp 8871 16166
imp 16167 89
imp 16168 89
imp 252 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 16177 3122
imp 16178 89
imp 16179 89
imp 16153 16180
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
imp 16152 16194
imp 16195 89
imp 16148 16196
imp 16197 89
imp 16198 853
s 8977
+ 16200 1
= 16201 375
imp 16202 89
all 16203
imp 16204 89
imp 16205 191
= 1104 8977
imp 16207 89
all 16208
imp 16209 89
= 1109 8992
= 297 9006
imp 16212 89
all 16213
imp 16214 89
+ 9011 234
= 17 16216
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 16215 16221
imp 16222 89
imp 16223 89
imp 9002 16224
imp 16225 89
imp 16226 89
imp 252 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 3271
imp 16236 89
imp 16237 89
imp 16211 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16210 16252
imp 16253 89
imp 16206 16254
imp 16255 89
imp 16256 5561
all 16257
s 9095
+ 16259 1
= 16260 337
imp 16261 89
all 16262
imp 16263 89
imp 16264 191
= 3468 9095
imp 16266 89
all 16267
imp 16268 89
= 3485 9110
= 297 9124
imp 16271 89
all 16272
imp 16273 89
+ 9129 234
= 17 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16274 16280
imp 16281 89
imp 16282 89
imp 9120 16283
imp 16284 89
imp 16285 89
imp 252 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 3617
imp 16295 89
imp 16296 89
imp 16270 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16269 16311
imp 16312 89
imp 16265 16313
imp 16314 89
imp 16315 121
all 16316
all 16317
imp 6479 16318
+ 253 17
s 16320
+ 16321 1
= 16322 127
imp 16323 89
all 16324
imp 16325 89
imp 16326 191
= 128 16320
imp 16328 89
all 16329
imp 16330 89
+ 1119 234
= 1467 16332
+ 4438 253
= 169 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 292
all 16339
all 16340
+ 3664 298
s 16342
* 16343 5
s 16344
= 297 16345
imp 16346 89
all 16347
imp 16348 89
* 1 16345
+ 16350 234
= 17 16351
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
imp 16349 16356
imp 16357 89
imp 16358 89
imp 16341 16359
imp 16360 89
imp 16361 89
imp 252 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 16370 2199
imp 16371 89
imp 16372 89
imp 16333 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16331 16387
imp 16388 89
imp 16327 16389
imp 16390 89
imp 16391 121
all 16392
all 16393
imp 7248 16394
all 16395
spec 2226 234 3068
spec 16396 112 16397
spec 16319 17 16398
mp 7486 16399 3068
spec 16258 1 16400
spec 16199 5 16401
imp 2456 2060
imp 1258 2770
imp 16404 89
imp 16405 89
imp 5867 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 5561 16420
imp 16421 89
imp 16403 16422
imp 16423 89
= 1 6955
refl 2372
law 16426
subst 16425 2372 127 3068 16427
subst 16424 127 2372 16428 3068
mp 16141 16402 16429
mp 117 3068 16430
intro 16431
gen 16432
mp 2375 3068 16433
intro 16434
dne 16435
intro 16436
intro 16437
gen 16438
gen 16439
intro 16440
gen 16441
gen 16442
gen 16443
mp 2266 16070 16444
intro 16445
s 9299
+ 16447 1
= 16448 127
imp 16449 89
all 16450
imp 16451 89
imp 16452 191
= 128 9299
imp 16454 89
all 16455
imp 16456 89
= 1467 9314
= 297 9328
imp 16459 89
all 16460
imp 16461 89
+ 9333 234
= 17 16463
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 16462 16468
imp 16469 89
imp 16470 89
imp 9324 16471
imp 16472 89
imp 16473 89
imp 252 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 2199
imp 16483 89
imp 16484 89
imp 16458 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16457 16499
imp 16500 89
imp 16453 16501
imp 16502 89
imp 16503 121
all 16504
imp 2222 16505
all 16506
+ 11223 1
= 16508 112
imp 16509 89
all 16510
imp 16511 89
imp 16512 191
= 113 9383
imp 16514 89
all 16515
imp 16516 89
= 1771 9398
= 297 9412
imp 16519 89
all 16520
imp 16521 89
+ 9417 234
= 17 16523
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 16522 16528
imp 16529 89
imp 16530 89
imp 9408 16531
imp 16532 89
imp 16533 89
imp 252 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 1848
imp 16543 89
imp 16544 89
imp 16518 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 16517 16559
imp 16560 89
imp 16513 16561
imp 16562 89
imp 16563 108
all 16564
ind 2222
imp 9490 2464
imp 2345 16567
imp 4715 1461
imp 2603 5649
imp 16570 89
imp 16571 89
imp 8933 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 8932 16586
imp 16587 89
imp 16569 16588
imp 16589 89
imp 9512 104
imp 16590 16591
all 16592
imp 7406 104
imp 6448 16594
all 16595
all 16596
spec 1874 112 3068
spec 16597 17 16598
spec 16593 5 16599
spec 16568 1 16600
mp 1844 16601 3068
imp 2480 1461
= 1467 127
imp 1258 1547
imp 16605 89
imp 16606 89
imp 16604 16607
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
imp 853 16621
imp 16622 89
imp 16603 16623
imp 16624 89
subst 16625 6873 112 9602 3068
mp 1869 16602 16626
mp 104 9468 16627
intro 16628
gen 16629
mp 16565 16566 16630
imp 9785 191
= 2372 1771
imp 16633 89
all 16634
imp 16635 89
= 2742 9620
= 297 9634
imp 16638 89
all 16639
imp 16640 89
+ 9639 234
= 17 16642
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 16641 16647
imp 16648 89
imp 16649 89
imp 9630 16650
imp 16651 89
imp 16652 89
imp 252 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
imp 16661 3122
imp 16662 89
imp 16663 89
imp 16637 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16636 16678
imp 16679 89
imp 16632 16680
imp 16681 89
imp 16682 89
all 16683
= 9795 17
imp 16685 89
all 16686
imp 16687 89
imp 16688 191
= 25 9699
imp 16690 89
all 16691
imp 16692 89
= 1033 9714
= 297 9727
imp 16695 89
all 16696
imp 16697 89
+ 9732 234
= 17 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16698 16704
imp 16705 89
imp 16706 89
imp 9724 16707
imp 16708 89
imp 16709 89
imp 252 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 1735
imp 16719 89
imp 16720 89
imp 16694 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
imp 16693 16735
imp 16736 89
imp 16689 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
spec 2041 5360 3068
spec 16742 112 16743
imp 9988 191
= 1104 9699
imp 16746 89
all 16747
imp 16748 89
= 1109 9714
imp 16718 3271
imp 16751 89
imp 16752 89
imp 16750 16753
imp 16754 89
imp 16755 89
all 16756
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
imp 16749 16767
imp 16768 89
imp 16745 16769
imp 16770 89
imp 16771 5561
spec 16772 1 3068
mp 16682 16773 3068
mp 853 9694 16774
s 9780
+ 16776 1
= 16777 234
imp 16778 89
all 16779
imp 16780 89
imp 16781 1461
= 2372 9780
imp 16783 89
all 16784
imp 16785 89
= 2742 9909
= 297 9922
imp 16788 89
all 16789
imp 16790 89
+ 9927 234
= 17 16792
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 16791 16797
imp 16798 89
imp 16799 89
imp 9919 16800
imp 16801 89
imp 16802 89
imp 252 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 5649
imp 16812 89
imp 16813 89
imp 16787 16814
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
imp 16786 16828
imp 16829 89
imp 16782 16830
imp 16831 89
imp 9988 1461
imp 16718 3398
imp 16834 89
imp 16835 89
imp 16750 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16749 16850
imp 16851 89
imp 16833 16852
imp 16853 89
s 9790
+ 16855 1
= 16856 375
imp 16857 89
all 16858
imp 16859 89
imp 16860 191
= 1104 9790
imp 16862 89
all 16863
imp 16864 89
= 1109 10023
= 297 10036
imp 16867 89
all 16868
imp 16869 89
+ 10041 234
= 17 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16870 16876
imp 16877 89
imp 16878 89
imp 10033 16879
imp 16880 89
imp 16881 89
imp 252 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 3271
imp 16891 89
imp 16892 89
imp 16866 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16865 16907
imp 16908 89
imp 16861 16909
imp 16910 89
imp 16911 108
imp 16854 16912
imp 10108 1461
= 3468 2158
imp 16915 89
all 16916
imp 16917 89
= 3485 2168
= 297 10129
imp 16920 89
all 16921
imp 16922 89
+ 10134 234
= 17 16924
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
imp 16923 16929
imp 16930 89
imp 16931 89
imp 10127 16932
imp 16933 89
imp 16934 89
imp 252 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16943 4798
imp 16944 89
imp 16945 89
imp 16919 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16918 16960
imp 16961 89
imp 16914 16962
imp 16963 89
s 10103
+ 16965 1
= 16966 337
imp 16967 89
all 16968
imp 16969 89
imp 16970 191
= 3468 10103
imp 16972 89
all 16973
imp 16974 89
= 3485 2169
= 297 10200
imp 16977 89
all 16978
imp 16979 89
+ 10205 234
= 17 16981
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16980 16986
imp 16987 89
imp 16988 89
imp 10197 16989
imp 16990 89
imp 16991 89
imp 252 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 17000 3617
imp 17001 89
imp 17002 89
imp 16976 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 16975 17017
imp 17018 89
imp 16971 17019
imp 17020 89
imp 17021 108
imp 16964 17022
all 17023
imp 10270 1461
= 113 9620
imp 17026 89
all 17027
imp 17028 89
= 1771 9631
= 297 10292
imp 17031 89
all 17032
imp 17033 89
+ 10297 234
= 17 17035
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
imp 17034 17040
imp 17041 89
imp 17042 89
imp 10290 17043
imp 17044 89
imp 17045 89
imp 252 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17054 1823
imp 17055 89
imp 17056 89
imp 17030 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 17029 17071
imp 17072 89
imp 17025 17073
imp 17074 89
s 9909
+ 17076 1
= 17077 112
imp 17078 89
all 17079
imp 17080 89
imp 17081 191
= 113 9909
imp 17083 89
all 17084
imp 17085 89
= 1771 9632
= 297 10363
imp 17088 89
all 17089
imp 17090 89
+ 10368 234
= 17 17092
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
imp 17091 17097
imp 17098 89
imp 17099 89
imp 10360 17100
imp 17101 89
imp 17102 89
imp 252 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 17111 1848
imp 17112 89
imp 17113 89
imp 17087 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17086 17128
imp 17129 89
imp 17082 17130
imp 17131 89
imp 17132 108
imp 17075 17133
all 17134
all 17135
spec 2144 2146 3068
spec 17136 127 17137
spec 17024 1 17138
spec 16913 5 17139
mp 16682 17140 3068
imp 11529 2060
= 1109 127
imp 1184 2067
imp 17144 89
imp 17145 89
imp 1258 17146
imp 17147 89
imp 17148 89
imp 17143 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 5854 17163
imp 17164 89
imp 17142 17165
imp 17166 89
subst 17167 9299 2147 9894 3068
mp 16832 17141 17168
mp 204 16775 17169
mp 4235 3068 17170
intro 17171
gen 17172
mp 16684 16744 17173
intro 17174
dne 17175
intro 17176
gen 17177
intro 17178
gen 17179
mp 16507 16631 17180
intro 17181
gen 17182
gen 17183
gen 17184
mp 2227 16446 17185
intro 17186
spec 198 17 3068
mp 11608 17188 3068
imp 7152 89
all 17190
imp 7213 89
all 17192
imp 17193 89
spec 2041 127 3068
spec 17194 1 17195
spec 130 1 3068
= 5360 1
= 2568 168
imp 17199 89
all 17200
imp 17201 89
imp 17202 3066
+ 296 112
= 17204 327
= 336 5591
imp 17206 89
all 17207
imp 17208 89
+ 5596 127
= 17 17210
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 17209 17215
imp 17216 89
imp 17217 89
imp 5588 17218
imp 17219 89
imp 17220 89
imp 252 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
imp 17229 3435
imp 17230 89
imp 17231 89
imp 2603 17232
imp 17233 89
imp 17234 89
imp 17205 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 900 17249
imp 17250 89
imp 17203 17251
imp 17252 89
= 12668 168
imp 17254 89
all 17255
imp 17256 89
imp 17257 2060
= 17204 1043
imp 17229 2067
imp 17260 89
imp 17261 89
imp 12702 17262
imp 17263 89
imp 17264 89
imp 17259 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 991 17279
imp 17280 89
imp 17258 17281
imp 17282 89
= 12732 373
imp 17284 89
all 17285
imp 17286 89
imp 17287 3066
= 374 338
imp 17289 89
all 17290
imp 17291 89
= 1912 1511
imp 1948 3435
imp 17294 89
imp 17295 89
imp 12766 17296
imp 17297 89
imp 17298 89
imp 17293 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17292 17313
imp 17314 89
imp 17288 17315
imp 17316 89
= 1097 373
imp 17318 89
all 17319
imp 17320 89
imp 17321 191
= 374 337
imp 17323 89
all 17324
imp 17325 89
= 1912 253
imp 1147 1951
imp 17328 89
imp 17329 89
imp 17327 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17326 17344
imp 17345 89
imp 17322 17346
imp 17347 89
= 112 8
imp 17348 17349
imp 6448 17350
imp 17317 17351
= 12796 335
imp 17353 89
all 17354
imp 17355 89
imp 17356 1102
= 336 299
imp 17358 89
all 17359
imp 17360 89
= 1578 1476
imp 1614 1190
imp 17363 89
imp 17364 89
imp 12830 17365
imp 17366 89
imp 17367 89
imp 17362 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17361 17382
imp 17383 89
imp 17357 17384
imp 17385 89
= 6496 335
imp 17387 89
all 17388
imp 17389 89
imp 17390 191
= 1578 1035
imp 6530 1621
imp 17393 89
imp 17394 89
imp 17392 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 6175 17409
imp 17410 89
imp 17391 17411
imp 17412 89
= 127 8
imp 17413 17414
imp 6551 17415
imp 17386 17416
all 17417
= 13811 296
imp 17419 89
all 17420
imp 17421 89
imp 17422 2060
= 297 1043
imp 17424 89
all 17425
imp 17426 89
= 10699 1157
imp 10724 2067
imp 17429 89
imp 17430 89
imp 13856 17431
imp 17432 89
imp 17433 89
imp 17428 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17427 17448
imp 17449 89
imp 17423 17450
imp 17451 89
= 6600 234
imp 17453 89
all 17454
imp 17455 89
imp 17456 1461
= 2372 327
imp 17458 89
all 17459
imp 17460 89
= 2742 1156
imp 6634 5649
imp 17463 89
imp 17464 89
imp 17462 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 17461 17479
imp 17480 89
imp 17457 17481
imp 17482 89
= 6600 296
imp 17484 89
all 17485
imp 17486 89
imp 17487 191
= 297 327
imp 17489 89
all 17490
imp 17491 89
= 10699 1156
imp 6634 12705
imp 17494 89
imp 17495 89
imp 17493 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17492 17510
imp 17511 89
imp 17488 17512
imp 17513 89
imp 17514 2092
imp 17483 17515
imp 17452 17516
all 17517
all 17518
= 13881 335
imp 17520 89
all 17521
imp 17522 89
imp 17523 2060
= 336 1511
imp 17525 89
all 17526
imp 17527 89
= 1578 1120
imp 13927 2070
imp 17530 89
imp 17531 89
imp 17529 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17528 17546
imp 17547 89
imp 17524 17548
imp 17549 89
imp 11012 1461
imp 7769 1547
imp 17552 89
imp 17553 89
imp 11018 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 11017 17568
imp 17569 89
imp 17551 17570
imp 17571 89
imp 11043 191
imp 7769 1621
imp 17574 89
imp 17575 89
imp 11049 17576
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
imp 11048 17590
imp 17591 89
imp 17573 17592
imp 17593 89
imp 17594 2092
imp 17572 17595
imp 17550 17596
all 17597
all 17598
all 17599
spec 2099 234 3068
spec 17600 5 17601
spec 17519 17 17602
spec 17418 1 17603
spec 17352 112 17604
= 12732 5
imp 17606 89
all 17607
imp 17608 89
imp 17609 3066
= 8 338
imp 17611 89
all 17612
imp 17613 89
= 233 1511
imp 12766 6307
imp 17616 89
imp 17617 89
imp 17615 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17614 17632
imp 17633 89
imp 17610 17634
imp 17635 89
subst 17636 127 6 3068 3068
mp 17283 17605 17637
mp 7152 17638 3068
imp 4723 1102
imp 365 1190
imp 17641 89
imp 17642 89
imp 1147 17643
imp 17644 89
imp 17645 89
imp 9254 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 9253 17660
imp 17661 89
imp 17640 17662
imp 17663 89
subst 17664 127 6 3068 3068
mp 17253 17639 17665
subst 2405 17 6866 17666 7302
subst 17198 6866 17 17667 12598
mp 114 17197 17668
intro 17669
mp 132 3068 17670
intro 17671
gen 17672
mp 17191 17196 17673
intro 17674
dne 17675
mp 117 3068 17676
intro 17677
gen 17678
mp 5433 17189 17679
intro 17680
dne 17681
mp 108 3068 17682
intro 17683
= 1973 0
imp 17685 89
all 17686
imp 17687 89
imp 17688 1231
= 2 335
imp 17690 89
all 17691
imp 17692 89
= 1233 338
imp 2007 1291
imp 17695 89
imp 17696 89
imp 17694 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17693 17711
imp 17712 89
imp 17689 17713
imp 17714 89
imp 17688 191
imp 2007 2957
imp 17717 89
imp 17718 89
imp 17694 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17693 17733
imp 17734 89
imp 17716 17735
imp 17736 89
= 1644 0
imp 17738 89
all 17739
imp 17740 89
imp 17741 1461
= 2 296
imp 17743 89
all 17744
imp 17745 89
= 1233 299
imp 1685 4990
imp 17748 89
imp 17749 89
imp 17747 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17746 17764
imp 17765 89
imp 17742 17766
imp 17767 89
imp 17741 191
imp 1685 2957
imp 17770 89
imp 17771 89
imp 17747 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17746 17786
imp 17787 89
imp 17769 17788
imp 17789 89
imp 17790 104
imp 17768 17791
= 12668 0
imp 17793 89
all 17794
imp 17795 89
imp 17796 1461
= 2 376
imp 17798 89
all 17799
imp 17800 89
= 1233 1043
imp 12702 4990
imp 17803 89
imp 17804 89
imp 17802 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17801 17819
imp 17820 89
imp 17797 17821
imp 17822 89
imp 17796 191
imp 12702 2957
imp 17825 89
imp 17826 89
imp 17802 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17801 17841
imp 17842 89
imp 17824 17843
imp 17844 89
imp 17845 104
imp 17823 17846
all 17847
= 12732 112
imp 17849 89
all 17850
imp 17851 89
imp 17852 1461
= 113 338
imp 17854 89
all 17855
imp 17856 89
= 1771 1511
imp 12766 1823
imp 17859 89
imp 17860 89
imp 17858 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17857 17875
imp 17876 89
imp 17853 17877
imp 17878 89
imp 17852 191
imp 12766 1848
imp 17881 89
imp 17882 89
imp 17858 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17857 17897
imp 17898 89
imp 17880 17899
imp 17900 89
imp 17901 104
imp 17879 17902
all 17903
all 17904
spec 1874 373 3068
spec 17905 0 17906
spec 17848 1 17907
spec 17792 51 17908
= 1644 5
imp 17910 89
all 17911
imp 17912 89
imp 17913 1461
= 8 296
imp 17915 89
all 17916
imp 17917 89
= 233 299
imp 1685 9579
imp 17920 89
imp 17921 89
imp 17919 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
imp 17918 17936
imp 17937 89
imp 17914 17938
imp 17939 89
subst 17940 17 0 3068 3068
mp 17737 17909 17941
spec 1312 373 3068
mp 17715 17942 17943
subst 12220 1 51 17944 12222
= 336 0
imp 17946 89
all 17947
imp 17948 89
imp 17949 1231
= 2 127
imp 17951 89
all 17952
imp 17953 89
= 1233 337
imp 1796 1291
imp 17956 89
imp 17957 89
imp 17955 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17954 17972
imp 17973 89
imp 17950 17974
imp 17975 89
imp 17949 1461
imp 1796 4990
imp 17978 89
imp 17979 89
imp 17955 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 17954 17994
imp 17995 89
imp 17977 17996
imp 17997 89
= 297 0
imp 17999 89
all 18000
imp 18001 89
imp 18002 2060
= 2 234
imp 18004 89
all 18005
imp 18006 89
= 1233 298
imp 1282 2067
imp 18009 89
imp 18010 89
imp 1503 18011
imp 18012 89
imp 18013 89
imp 18008 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18007 18028
imp 18029 89
imp 18003 18030
imp 18031 89
imp 18002 191
imp 1503 2957
imp 18034 89
imp 18035 89
imp 18008 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18007 18050
imp 18051 89
imp 18033 18052
imp 18053 89
imp 18054 2464
imp 18032 18055
= 2568 0
imp 18057 89
all 18058
imp 18059 89
imp 18060 1461
= 1233 327
imp 2603 4990
imp 18063 89
imp 18064 89
imp 18062 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 3984 18079
imp 18080 89
imp 18061 18081
imp 18082 89
imp 18060 191
imp 2603 2957
imp 18085 89
imp 18086 89
imp 18062 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 3984 18101
imp 18102 89
imp 18084 18103
imp 18104 89
imp 18105 104
imp 18083 18106
all 18107
spec 16597 0 16598
spec 18108 5 18109
spec 18056 51 18110
imp 3369 2060
imp 1503 5061
imp 18113 89
imp 18114 89
imp 6304 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 6298 18129
imp 18130 89
imp 18112 18131
imp 18132 89
subst 18133 17 0 3068 3068
mp 17998 18111 18134
spec 1312 112 3068
mp 17976 18135 18136
subst 2464 51 1 17945 18137
mp 104 9468 18138
mp 108 3068 18139
intro 18140
mp 11608 17684 18141
intro 18142
dne 18143
intro 18144
intro 18145
gen 18146
gen 18147
gen 18148
gen 18149
mp 2145 17187 18150
intro 18151
mp 716 5434 3068
= 5334 112
imp 18154 89
all 18155
imp 18156 89
= 336 5333
imp 18158 89
all 18159
imp 18160 89
+ 0 234
s 18162
= 297 18163
imp 18164 89
all 18165
imp 18166 89
+ 18163 1
= 18168 5
imp 18169 89
all 18170
imp 18171 89
imp 18172 3369
imp 18167 18173
spec 3382 5240 3383
spec 18174 17 18175
= 373 5240
spec 8494 5240 8495
= 1 5333
= 5333 1
= 5333 193
spec 3 112 3068
refl 5240
law 18183
subst 18181 1233 112 18182 18184
subst 18180 373 6870 12483 18185
subst 18180 6870 6836 12471 18186
subst 18179 5240 6836 18187 18184
subst 8493 6836 5240 18188 12484
mp 18177 18178 18189
mp 18161 18176 18190
= 12572 112
imp 18192 89
all 18193
imp 18194 89
= 5334 12502
imp 18196 89
all 18197
imp 18198 89
= 18168 9825
imp 18200 89
all 18201
imp 18202 89
+ 9825 1
= 18204 5
imp 18205 89
all 18206
imp 18207 89
imp 18208 18172
imp 18203 18209
+ 0 375
s 18211
+ 18212 1
= 18213 17
imp 18214 89
all 18215
imp 18216 89
= 18213 5
imp 18218 89
all 18219
imp 18220 89
imp 108 18221
imp 18217 18222
all 18223
spec 125 5240 3068
spec 18224 6866 18225
spec 18210 17 18226
= 18168 18
imp 18228 89
all 18229
imp 18230 89
imp 5561 18231
imp 465 18232
spec 5375 1 5376
spec 5374 112 18234
spec 18233 112 18235
imp 7406 469
imp 6426 18237
imp 7248 469
imp 7226 18239
all 18240
spec 2058 234 3068
spec 18241 5 18242
spec 18238 1 18243
= 374 6
imp 18245 89
all 18246
imp 18247 89
imp 18248 121
spec 492 5 3068
spec 18249 234 18250
subst 17614 127 6 3068 3068
mp 991 18251 18252
mp 6344 18244 18253
mp 7152 18254 3068
mp 469 18236 18255
spec 92 112 3068
mp 11104 18256 18257
mp 18199 18227 18258
= 6866 17
= 12502 1
imp 18261 18208
spec 110 6866 3068
spec 18262 17 18263
mp 18260 18264 17667
mp 18195 18259 18265
mp 18157 18191 18266
mp 1765 3068 18267
intro 18268
gen 18269
mp 17191 17196 18270
intro 18271
dne 18272
mp 1731 3068 18273
intro 18274
gen 18275
mp 5433 18153 18276
intro 18277
dne 18278
intro 18279
intro 18280
intro 18281
intro 18282
gen 18283
gen 18284
gen 18285
gen 18286
mp 2139 18152 18287
intro 18288
imp 12672 3066
imp 10724 3435
imp 18291 89
imp 18292 89
imp 12702 18293
imp 18294 89
imp 18295 89
imp 12678 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 12677 18310
imp 18311 89
imp 18290 18312
imp 18313 89
imp 12726 11707
imp 18314 18315
imp 12736 1461
imp 10790 1544
imp 18318 89
imp 18319 89
imp 12766 18320
imp 18321 89
imp 18322 89
imp 12742 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 12741 18337
imp 18338 89
imp 18317 18339
imp 18340 89
imp 12790 104
imp 18341 18342
all 18343
= 12796 112
imp 18345 89
all 18346
imp 18347 89
imp 18348 1461
= 113 299
imp 18350 89
all 18351
imp 18352 89
= 1771 1476
imp 12830 1823
imp 18355 89
imp 18356 89
imp 18354 18357
imp 18358 89
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18353 18371
imp 18372 89
imp 18349 18373
imp 18374 89
imp 18348 191
imp 12830 1848
imp 18377 89
imp 18378 89
imp 18354 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 18353 18393
imp 18394 89
imp 18376 18395
imp 18396 89
imp 18397 104
imp 18375 18398
all 18399
all 18400
spec 1874 335 3068
spec 18401 373 18402
spec 18344 17 18403
spec 18316 8 18404
mp 2091 18405 3068
= 25 0
imp 12672 18407
+ 375 127
* 59 18409
= 18410 17
imp 18411 89
imp 403 18412
imp 18413 89
imp 18414 89
imp 10724 18415
imp 18416 89
imp 18417 89
imp 12702 18418
imp 18419 89
imp 18420 89
imp 12678 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 12677 18435
imp 18436 89
imp 18408 18437
imp 18438 89
imp 12883 18439
imp 8954 18440
spec 12967 5 13022
spec 18441 1 18442
mp 1568 18443 3068
mp 1642 18444 3068
mp 1716 18406 18445
intro 18446
intro 18447
intro 18448
gen 18449
gen 18450
gen 18451
gen 18452
gen 18453
mp 2100 18289 18454
intro 18455
= 0 127
imp 18457 89
spec 3988 127 3989
spec 97 127 3068
mp 18007 18459 18460
spec 13231 17 13232
mp 1070 18462 3068
mp 716 12241 18463
mp 11628 18464 12255
intro 18465
= 82 0
subst 11541 127 0 3068 12070
* 69 0
= 18469 1
* 64 0
mul0 64
law 18472
= 18469 15686
refl 404
law 18475
subst 18474 59 64 8417 18476
subst 18470 18471 0 18473 18477
subst 18467 0 127 18468 18478
* 69 234
= 1 18480
imp 8127 3993
imp 6530 7669
imp 18483 89
imp 18484 89
imp 8133 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 8132 18499
imp 18500 89
imp 18482 18501
imp 18502 89
= 18409 337
* 70 234
= 18505 112
imp 7461 18506
imp 1070 18507
imp 7538 18508
imp 18504 18509
imp 18503 18510
+ 337 234
= 18512 298
= 2062 127
imp 8179 18514
imp 1538 18515
imp 7625 18516
imp 18513 18517
imp 14774 18518
all 18519
+ 298 375
= 18521 327
imp 7562 3431
imp 2767 18523
imp 2603 18524
imp 18522 18525
imp 14796 18526
all 18527
all 18528
imp 403 1186
imp 1184 18530
imp 1147 18531
imp 1110 18532
imp 14853 18533
all 18534
all 18535
all 18536
spec 8381 127 8391
spec 18537 112 18538
spec 18529 17 18539
spec 18520 5 18540
spec 18511 1 18541
mp 1214 18542 3068
mp 1034 18543 3068
mp 1070 18544 3068
mp 1094 18545 3068
mp 403 18546 3068
refl 1095
law 18548
subst 18481 1095 17 18547 18549
subst 11707 1095 0 18479 18550
mp 2060 18466 18551
intro 18552
subst 191 0 127 3068 3995
mp 1102 18553 18554
intro 18555
mp 18458 18461 18556
mp 5641 3068 18557
intro 18558
gen 18559
mp 13211 13212 18560
intro 18561
dne 18562
mp 583 3068 18563
intro 18564
gen 18565
mp 7463 7464 18566
intro 18567
dne 18568
mp 716 3068 18569
intro 18570
gen 18571
mp 7463 7464 18572
intro 18573
dne 18574
mp 465 3068 18575
intro 18576
gen 18577
mp 597 3068 18578
intro 18579
dne 18580
intro 18581
intro 18582
gen 18583
gen 18584
gen 18585
mp 2059 18456 18586
intro 18587
+ 335 17
+ 18589 1
= 18590 135
imp 18591 89
all 18592
imp 18593 89
= 2044 18589
imp 18595 89
all 18596
imp 18597 89
s 1033
+ 18599 1
= 18600 17204
imp 18601 89
all 18602
imp 18603 89
+ 17204 1
= 18605 5
imp 18606 89
all 18607
imp 18608 89
= 18600 5
imp 18610 89
all 18611
imp 18612 89
imp 18609 18613
imp 18604 18614
s 18409
+ 18616 1
= 18617 17
imp 18618 89
all 18619
imp 18620 89
= 18617 5
imp 18622 89
all 18623
imp 18624 89
imp 108 18625
imp 18621 18626
all 18627
+ 373 5
s 135
spec 125 18630 3068
spec 18628 18629 18631
spec 18615 25 18632
= 18630 18629
= 2043 1
imp 18635 18613
spec 110 18630 3068
spec 18636 18629 18637
= 1 18589
s 128
= 336 18640
spec 11 112 3068
spec 18641 5 18642
refl 18629
law 18644
subst 18639 18629 18630 18643 18645
mp 18634 18638 18646
mp 18598 18633 18647
= 18605 5360
imp 18649 89
all 18650
imp 18651 89
imp 121 18652
imp 1460 18653
= 7026 698
imp 18655 89
all 18656
imp 18657 89
imp 108 18658
imp 4715 18659
all 18660
= 11340 135
imp 18662 89
all 18663
imp 18664 89
imp 108 18665
imp 6421 18666
all 18667
all 18668
spec 144 373 3068
spec 18669 17 18670
spec 18661 5 18671
spec 18654 1 18672
mp 1765 18673 3068
mp 108 18674 3068
mp 18594 18648 18675
intro 18676
intro 18677
gen 18678
gen 18679
gen 18680
gen 18681
mp 2054 18588 18682
intro 18683
= 5672 17
imp 18685 89
all 18686
imp 18687 89
imp 18688 191
= 25 373
imp 18690 89
all 18691
imp 18692 89
= 1033 376
imp 5702 1735
imp 18695 89
imp 18696 89
imp 18694 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 18693 18711
imp 18712 89
imp 18689 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
all 18718
imp 2041 18719
all 18720
imp 465 191
imp 18407 89
all 18723
imp 18724 89
= 1033 0
= 297 239
imp 18727 89
all 18728
imp 18729 89
+ 244 234
= 17 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 18730 18736
imp 18737 89
imp 18738 89
imp 443 18739
imp 18740 89
imp 18741 89
imp 252 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
imp 18750 1735
imp 18751 89
imp 18752 89
imp 18726 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18725 18767
imp 18768 89
imp 18722 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
all 18774
ind 2041
imp 469 231
imp 216 89
all 18778
imp 18779 89
= 233 0
imp 18750 412
imp 18782 89
imp 18783 89
imp 18781 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18780 18798
imp 18799 89
imp 18777 18800
imp 18801 89
spec 18772 0 3068
imp 469 18802
spec 435 0 3068
spec 18804 1 18805
mp 469 18806 12165
mp 18802 18803 18807
intro 18808
mp 18774 3068 18809
intro 18810
imp 469 1231
imp 18750 1880
imp 18813 89
imp 18814 89
imp 18781 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 18780 18829
imp 18830 89
imp 18812 18831
imp 18832 89
spec 18772 51 3068
spec 1312 0 3068
subst 18833 0 1 12223 18835
mp 18833 18834 18836
intro 18837
mp 18774 3068 18838
intro 18839
mp 192 18811 18840
intro 18841
dne 18842
gen 18843
mp 18775 18776 18844
spec 198 1 3068
mp 192 18846 3068
imp 2131 89
all 18848
imp 18849 89
imp 2734 89
all 18851
= 297 17
imp 18853 89
all 18854
imp 18855 89
imp 18856 191
= 25 234
imp 18858 89
all 18859
imp 18860 89
= 1033 298
imp 1503 1735
imp 18863 89
imp 18864 89
imp 18862 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18861 18879
imp 18880 89
imp 18857 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
spec 18886 1 3068
= 1644 127
imp 18888 89
all 18889
imp 18890 89
imp 18891 191
= 128 296
imp 18893 89
all 18894
imp 18895 89
= 1467 299
imp 1685 2199
imp 18898 89
imp 18899 89
imp 18897 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18896 18914
imp 18915 89
imp 18892 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
= 297 373
imp 18922 89
all 18923
imp 18924 89
imp 18925 191
= 1912 298
imp 1503 1951
imp 18928 89
imp 18929 89
imp 18927 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 2446 18944
imp 18945 89
imp 18926 18946
imp 18947 89
imp 18948 89
all 18949
imp 17191 89
spec 18951 6 3068
= 12668 234
imp 18953 89
all 18954
imp 18955 89
imp 18956 191
= 2372 376
imp 18958 89
all 18959
imp 18960 89
= 2742 1043
imp 12702 3122
imp 18963 89
imp 18964 89
imp 18962 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18961 18979
imp 18980 89
imp 18957 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18891 216
imp 1538 1692
imp 18988 89
imp 18989 89
imp 1685 18990
imp 18991 89
imp 18992 89
imp 18897 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 18896 19007
imp 19008 89
imp 18987 19009
imp 19010 89
spec 18984 8 3068
= 12668 5
imp 19013 89
all 19014
imp 19015 89
imp 19016 12613
= 8 376
imp 19018 89
all 19019
imp 19020 89
= 233 1043
imp 365 12620
imp 19023 89
imp 19024 89
imp 12702 19025
imp 19026 89
imp 19027 89
imp 19022 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19021 19042
imp 19043 89
imp 19017 19044
imp 19045 89
refl 112
law 19047
subst 11477 112 168 3068 19048
= 2568 335
imp 19050 89
all 19051
imp 19052 89
imp 19053 191
= 1578 327
imp 2603 1621
imp 19056 89
imp 19057 89
imp 19055 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 5735 19072
imp 19073 89
imp 19054 19074
imp 19075 89
= 12668 335
imp 19077 89
all 19078
imp 19079 89
imp 19080 18407
= 336 376
imp 19082 89
all 19083
imp 19084 89
= 1578 1043
imp 1614 18415
imp 19087 89
imp 19088 89
imp 12702 19089
imp 19090 89
imp 19091 89
imp 19086 19092
imp 19093 89
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 19085 19106
imp 19107 89
imp 19081 19108
imp 19109 89
imp 19076 19110
imp 7486 19111
imp 6452 1461
imp 1147 5649
imp 19114 89
imp 19115 89
imp 6458 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 6457 19130
imp 19131 89
imp 19113 19132
imp 19133 89
= 1097 296
imp 19135 89
all 19136
imp 19137 89
imp 19138 191
= 297 337
imp 19140 89
all 19141
imp 19142 89
= 10699 253
imp 1147 12705
imp 19145 89
imp 19146 89
imp 19144 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19143 19161
imp 19162 89
imp 19139 19163
imp 19164 89
= 12732 296
imp 19166 89
all 19167
imp 19168 89
imp 19169 216
= 297 338
imp 19171 89
all 19172
imp 19173 89
= 10699 1511
imp 10724 1692
imp 19176 89
imp 19177 89
imp 12766 19178
imp 19179 89
imp 19180 89
imp 19175 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 19174 19195
imp 19196 89
imp 19170 19197
imp 19198 89
imp 19165 19199
imp 19134 19200
all 19201
spec 13020 17 13021
spec 19202 5 19203
spec 19112 1 19204
mp 2258 19205 3068
mp 18948 19206 3068
subst 19046 168 112 19049 19207
mp 19011 19012 19208
intro 19209
mp 18986 3068 19210
intro 19211
gen 19212
mp 18950 18952 19213
intro 19214
dne 19215
mp 18921 3068 19216
intro 19217
gen 19218
mp 18852 18887 19219
intro 19220
dne 19221
mp 18850 3068 19222
intro 19223
gen 19224
mp 196 18847 19225
intro 19226
dne 19227
mp 18718 3068 19228
intro 19229
= 5571 5
imp 19231 89
all 19232
imp 19233 89
imp 19234 1231
= 8 168
imp 19236 89
all 19237
imp 19238 89
= 233 296
imp 5616 1880
imp 19241 89
imp 19242 89
imp 19240 19243
imp 19244 89
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19239 19257
imp 19258 89
imp 19235 19259
imp 19260 89
spec 18716 51 3068
= 5672 5
imp 19263 89
all 19264
imp 19265 89
imp 19266 1231
= 8 373
imp 19268 89
all 19269
imp 19270 89
= 233 376
imp 5702 1880
imp 19273 89
imp 19274 89
imp 19272 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19271 19289
imp 19290 89
imp 19267 19291
imp 19292 89
spec 1312 6 3068
subst 19293 0 1 12223 19294
mp 19261 19262 19295
intro 19296
mp 18718 3068 19297
intro 19298
mp 192 19230 19299
intro 19300
dne 19301
gen 19302
intro 19303
gen 19304
mp 18721 18845 19305
mp 2042 18684 19306
intro 19307
= 112 17
imp 19309 89
= 17 112
imp 19311 89
imp 11744 5259
imp 853 19313
spec 210 17 3068
spec 19314 112 19315
mp 1770 19316 13202
subst 2405 17 112 3068 7302
mp 19309 3068 19318
intro 19319
mp 19312 19317 19320
+ 335 5
= 19322 234
imp 19323 12917
= 7011 375
imp 19325 12966
all 19326
= 7025 337
imp 8127 1461
imp 6530 4798
imp 19330 89
imp 19331 89
imp 8133 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
imp 8132 19346
imp 19347 89
imp 19329 19348
imp 19349 89
imp 10827 191
imp 10865 1618
imp 19352 89
imp 19353 89
imp 6530 19354
imp 19355 89
imp 19356 89
imp 10830 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 7159 19371
imp 19372 89
imp 19351 19373
imp 19374 89
= 12796 338
imp 19376 89
all 19377
imp 19378 89
imp 19379 216
= 1097 299
imp 19381 89
all 19382
imp 19383 89
= 10829 1476
imp 10865 1692
imp 19386 89
imp 19387 89
imp 12830 19388
imp 19389 89
imp 19390 89
imp 19385 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
imp 19384 19405
imp 19406 89
imp 19380 19407
imp 19408 89
imp 19375 19409
imp 19350 19410
imp 19328 19411
all 19412
all 19413
= 1455 298
= 6600 335
imp 19416 89
all 19417
imp 19418 89
imp 19419 191
= 336 327
imp 19421 89
all 19422
imp 19423 89
= 1578 1156
imp 6634 1621
imp 19426 89
imp 19427 89
imp 19425 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19424 19442
imp 19443 89
imp 19420 19444
imp 19445 89
= 13811 335
imp 19447 89
all 19448
imp 19449 89
imp 19450 216
= 336 1043
imp 19452 89
all 19453
imp 19454 89
= 1578 1157
imp 13856 1695
imp 19457 89
imp 19458 89
imp 19456 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19455 19473
imp 19474 89
imp 19451 19475
imp 19476 89
imp 19446 19477
imp 6655 19478
imp 19415 19479
all 19480
all 19481
all 19482
spec 1723 127 3068
spec 19483 112 19484
spec 19414 1 19485
spec 19327 17 19486
spec 19324 5 19487
mp 1908 19488 3068
mp 2345 19489 3068
mp 2370 19490 3068
mp 12644 3068 19491
intro 19492
gen 19493
mp 1910 19321 19494
intro 19495
dne 19496
mp 2031 3068 19497
intro 19498
= 1 18
= 13 51
= 374 112
imp 19502 89
all 19503
imp 19504 89
imp 19505 1231
= 1771 375
imp 1820 1288
imp 19508 89
imp 19509 89
imp 1070 19510
imp 19511 89
imp 19512 89
imp 19507 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 11100 19527
imp 19528 89
imp 19506 19529
imp 19530 89
imp 19505 1461
imp 1070 1823
imp 19533 89
imp 19534 89
imp 19507 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 11100 19549
imp 19550 89
imp 19532 19551
imp 19552 89
= 336 127
imp 19554 89
all 19555
imp 19556 89
imp 19557 2060
= 1467 337
imp 1796 2324
imp 19560 89
imp 19561 89
imp 19559 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 11104 19576
imp 19577 89
imp 19558 19578
imp 19579 89
imp 19557 191
imp 1796 2199
imp 19582 89
imp 19583 89
imp 19559 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 11104 19598
imp 19599 89
imp 19581 19600
imp 19601 89
imp 19602 2464
imp 19580 19603
imp 6708 1461
= 2742 298
imp 1503 5649
imp 19607 89
imp 19608 89
imp 19606 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
all 19621
imp 19622 89
imp 11114 19623
imp 19624 89
imp 19605 19625
imp 19626 89
imp 6708 191
imp 1503 3122
imp 19629 89
imp 19630 89
imp 19606 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
all 19643
imp 19644 89
imp 11114 19645
imp 19646 89
imp 19628 19647
imp 19648 89
imp 19649 104
imp 19627 19650
all 19651
imp 7024 1461
= 113 375
imp 19654 89
all 19655
imp 19656 89
= 1771 327
imp 2603 1823
imp 19659 89
imp 19660 89
imp 19658 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 19657 19675
imp 19676 89
imp 19653 19677
imp 19678 89
imp 7024 191
imp 2603 1848
imp 19681 89
imp 19682 89
imp 19658 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 19657 19697
imp 19698 89
imp 19680 19699
imp 19700 89
imp 19701 104
imp 19679 19702
all 19703
all 19704
spec 1874 17 3068
spec 19705 17 19706
spec 19652 5 19707
spec 19604 51 19708
imp 2480 2060
imp 1258 2324
imp 19711 89
imp 19712 89
imp 16604 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
imp 853 19727
imp 19728 89
imp 19710 19729
imp 19730 89
subst 19731 112 17 3068 3068
mp 19553 19709 19732
spec 1901 17 3068
mp 19531 19733 19734
subst 2424 5 51 19735 5086
= 456 51
imp 1642 191
imp 1572 19738
spec 7295 168 7296
spec 19739 1 19740
subst 11477 112 17 3068 19048
spec 92 168 3068
subst 12320 17 112 19742 19743
mp 1906 19741 19744
mp 1972 19745 3068
subst 12220 1 0 19746 12222
subst 19737 0 1 19747 4181
subst 19501 51 5 19736 19748
refl 8
law 19750
subst 19500 8 51 19749 19751
imp 12320 1231
= 1578 127
imp 1614 1288
imp 19755 89
imp 19756 89
imp 1258 19757
imp 19758 89
imp 19759 89
imp 19754 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 5259 19774
imp 19775 89
imp 19753 19776
imp 19777 89
= 373 193
refl 168
law 19780
subst 19779 17 112 19742 19781
spec 1901 168 3068
subst 19778 168 373 19782 19783
subst 15620 51 8 19752 19784
mp 2031 3068 19785
intro 19786
mp 19310 19499 19787
intro 19788
dne 19789
mp 2031 3068 19790
intro 19791
= 13 0
= 2 0
imp 853 3369
imp 1460 19795
spec 3382 17 3383
spec 19796 168 19797
mp 1765 19798 3068
spec 102 17 3068
mp 5451 19799 19800
mp 1906 19741 19801
mp 1972 19802 3068
subst 12220 1 0 19803 12222
add0 0
law 19805
subst 19794 0 1 19804 19806
subst 19793 0 5 15596 19807
subst 19500 8 0 19808 19751
imp 17913 231
imp 1685 412
imp 19811 89
imp 19812 89
imp 17919 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
imp 17918 19827
imp 19828 89
imp 19810 19829
imp 19830 89
imp 17913 19831
spec 435 373 3068
spec 19832 168 19833
mp 1977 19834 15667
subst 15620 0 8 19809 19835
mp 2031 3068 19836
intro 19837
mp 13200 19792 19838
intro 19839
dne 19840
intro 19841
intro 19842
gen 19843
gen 19844
gen 19845
gen 19846
mp 2037 19308 19847
intro 19848
spec 1031 1 3068
= 169 17
imp 19851 89
all 19852
imp 19853 89
imp 19854 1231
= 1033 234
imp 1094 1288
imp 19857 89
imp 19858 89
imp 326 19859
imp 19860 89
imp 19861 89
imp 19856 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 5353 19876
imp 19877 89
imp 19855 19878
imp 19879 89
* 52 51
= 19881 1
= 5282 5
= 5284 17
= 1283 5
imp 19885 19531
imp 1341 19886
imp 1437 19887
imp 1437 19888
imp 19884 19889
= 6873 112
= 297 378
imp 19892 89
all 19893
imp 19894 89
+ 383 234
= 17 19896
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
imp 19895 19901
imp 19902 89
imp 19903 89
imp 372 19904
imp 19905 89
imp 19906 89
imp 252 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
= 336 378
imp 19916 89
all 19917
imp 19918 89
+ 383 127
= 17 19920
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
imp 19919 19925
imp 19926 89
imp 19927 89
imp 372 19928
imp 19929 89
imp 19930 89
imp 252 19931
imp 19932 89
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19557 1231
imp 1538 1288
imp 19941 89
imp 19942 89
imp 1796 19943
imp 19944 89
imp 19945 89
imp 19559 19946
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 11104 19960
imp 19961 89
imp 19940 19962
imp 19963 89
imp 1284 19964
imp 1341 19965
imp 19939 19966
imp 19915 19967
imp 19891 19968
all 19969
= 9383 127
imp 6708 1231
imp 2767 1288
imp 19973 89
imp 19974 89
imp 1503 19975
imp 19976 89
imp 19977 89
imp 19606 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 11114 19992
imp 19993 89
imp 19972 19994
imp 19995 89
imp 1284 19996
imp 1341 19997
imp 365 19998
imp 1258 19999
imp 19971 20000
all 20001
all 20002
= 2568 375
imp 20004 89
all 20005
imp 20006 89
imp 20007 1231
= 1109 327
imp 1184 1288
imp 20010 89
imp 20011 89
imp 2603 20012
imp 20013 89
imp 20014 89
imp 20009 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 4004 20029
imp 20030 89
imp 20008 20031
imp 20032 89
imp 1284 20033
imp 403 20034
imp 1094 20035
imp 326 20036
imp 19856 20037
all 20038
all 20039
all 20040
= 1097 337
imp 20042 89
all 20043
imp 20044 89
imp 20045 1102
= 3485 253
imp 1147 3548
imp 20048 89
imp 20049 89
imp 20047 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 4008 20064
imp 20065 89
imp 20046 20066
imp 20067 89
imp 1096 20068
imp 403 20069
imp 1820 20070
imp 1070 20071
imp 19507 20072
all 20073
all 20074
all 20075
all 20076
imp 1096 7594
imp 403 20078
imp 1094 20079
imp 1796 20080
imp 2713 20081
all 20082
all 20083
all 20084
all 20085
all 20086
spec 1225 5 3068
spec 20087 5 20088
spec 20077 51 20089
spec 20041 0 20090
spec 20003 1 20091
spec 19970 1 20092
spec 19890 51 20093
mp 19883 20094 5288
mp 987 20095 3068
mp 987 20096 3068
mp 455 20097 3068
* 13068 51
= 20099 1
spec 53 1 3068
= 20099 52
refl 19881
law 20103
subst 20102 52 1 20101 20104
subst 20100 52 1 20101 20105
mp 19882 20098 20106
mp 19880 3068 20107
intro 20108
gen 20109
mp 1030 19850 20110
intro 20111
dne 20112
gen 20113
mp 1902 19849 20114
intro 20115
= 127 112
= 234 127
= 375 234
* 375 193
* 234 193
= 20120 20121
* 337 193
= 20123 20120
= 337 375
imp 20124 20125
* 298 193
= 20127 221
= 298 5
imp 20128 20129
all 20130
spec 229 375 3068
spec 20131 234 20132
spec 20126 1 20133
= 13497 13335
* 337 572
= 20136 1
* 234 69
* 572 375
= 20139 1
* 375 572
= 1 20141
= 20141 1
= 20141 13335
refl 20138
law 20145
subst 20144 69 8097 8505 20146
subst 20143 13306 13292 13488 20147
subst 20142 20138 13292 20148 20146
= 20139 4173
refl 18480
law 20151
subst 20150 69 8097 8505 20152
subst 20140 13581 13292 13631 20153
subst 20140 13292 20138 20149 20154
= 1 20139
* 478 375
= 20157 127
imp 8179 20158
imp 14658 20159
imp 14821 20160
imp 14797 20161
imp 8262 20162
= 3430 234
imp 7562 20164
imp 1184 20165
imp 14878 20166
imp 14854 20167
imp 8305 20168
all 20169
imp 8317 14149
imp 8349 14222
imp 20172 89
imp 20173 89
imp 7941 20174
imp 20175 89
imp 20176 89
imp 8325 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 8323 20191
imp 20192 89
imp 20171 20193
imp 20194 89
imp 3545 14249
imp 6530 20196
imp 14911 20197
imp 20195 20198
all 20199
all 20200
imp 14922 14261
imp 14955 14334
imp 20203 89
imp 20204 89
imp 8046 20205
imp 20206 89
imp 20207 89
imp 14931 20208
imp 20209 89
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
all 20220
imp 20221 89
imp 14929 20222
imp 20223 89
imp 20202 20224
imp 20225 89
imp 3734 14359
imp 6634 20227
imp 8196 20228
imp 20226 20229
all 20230
all 20231
all 20232
spec 15096 234 15173
spec 20233 127 20234
spec 20201 112 20235
spec 20170 17 20236
spec 20163 5 20237
mp 8220 20238 3068
mp 14752 20239 3068
mp 14658 20240 3068
mp 1796 20241 3068
mp 365 20242 3068
subst 20156 18480 112 20243 20152
subst 8498 18480 20138 20155 20244
subst 15310 112 20138 20245 15183
= 1 13279
subst 20247 13276 15188 15317 15315
= 20136 13497
* 375 69
refl 20250
law 20251
subst 20249 69 8097 8505 20252
subst 20137 15355 15188 15496 20253
subst 20137 15188 13276 20248 20254
subst 20137 13276 20138 20246 20255
subst 20135 69 193 3068 20256
mp 20122 20134 20257
mp 20119 3068 20258
intro 20259
gen 20260
mp 13217 13248 20261
intro 20262
dne 20263
mp 20118 3068 20264
intro 20265
gen 20266
mp 13211 13212 20267
intro 20268
dne 20269
mp 20117 3068 20270
intro 20271
gen 20272
mp 13205 13206 20273
intro 20274
dne 20275
mp 19309 3068 20276
intro 20277
gen 20278
mp 13205 13206 20279
intro 20280
dne 20281
mp 37 3068 20282
intro 20283
gen 20284
mp 1769 13202 20285
intro 20286
dne 20287
mp 104 3068 20288
intro 20289
spec 15591 1 15592
mp 1765 20291 3068
mp 1869 20292 3068
subst 12220 1 0 20293 12222
subst 2464 0 1 20294 15595
mp 104 3068 20295
intro 20296
mp 13200 20290 20297
intro 20298
dne 20299
intro 20300
intro 20301
gen 20302
gen 20303
gen 20304
gen 20305
mp 1875 20116 20306
intro 20307
mp 1732 3068 3068
intro 20309
intro 20310
mp 1755 3068 20311
intro 20312
dne 20313
mp 1731 20314 3068
intro 20315
intro 20316
gen 20317
gen 20318
gen 20319
mp 1761 20308 20320
intro 20321
imp 1368 469
all 20323
imp 1726 20324
all 20325
imp 1341 469
all 20327
ind 1726
spec 1343 1 3068
mp 1341 20330 3068
subst 12220 1 51 20331 12222
spec 460 0 3068
subst 469 51 1 20332 20333
intro 20334
gen 20335
mp 20328 20329 20336
= 169 338
imp 20338 89
all 20339
imp 20340 89
imp 20341 292
all 20342
all 20343
* 1643 5
s 20345
= 374 20346
imp 20347 89
all 20348
imp 20349 89
* 1 20346
+ 20351 112
= 17 20352
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
imp 20350 20357
imp 20358 89
imp 20359 89
imp 20344 20360
imp 20361 89
imp 20362 89
imp 252 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
all 20369
imp 20370 89
= 5 527
imp 20372 89
imp 403 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
imp 20371 20378
spec 1412 5 3068
spec 20379 1 20380
mp 1368 20381 3068
subst 2424 5 1403 3068 5086
= 456 786
imp 20384 89
all 20385
imp 20386 89
imp 469 20387
imp 11916 20388
spec 476 168 3068
spec 20389 1 20390
spec 460 17 3068
mp 11912 20391 20392
imp 403 469
spec 20394 1 3068
mp 1402 20395 3068
mp 469 20393 20396
subst 469 1403 5 20383 20397
intro 20398
mp 1404 3068 3068
intro 20400
intro 20401
mp 1406 3068 20402
intro 20403
dne 20404
mp 1404 20399 20405
intro 20406
mp 1402 3068 3068
intro 20408
intro 20409
mp 1406 3068 20410
intro 20411
dne 20412
mp 1402 20407 20413
intro 20414
mp 1407 20415 3068
mp 465 3068 20416
intro 20417
gen 20418
mp 1409 20382 20419
intro 20420
dne 20421
intro 20422
gen 20423
intro 20424
gen 20425
mp 20326 20337 20426
mp 1727 20322 20427
intro 20428
imp 12672 12613
imp 10724 12620
imp 20431 89
imp 20432 89
imp 12702 20433
imp 20434 89
imp 20435 89
imp 12678 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
all 20448
imp 20449 89
imp 12677 20450
imp 20451 89
imp 20430 20452
imp 20453 89
= 8587 0
imp 12736 20455
* 59 8221
= 20457 17
imp 20458 89
imp 403 20459
imp 20460 89
imp 20461 89
imp 10790 20462
imp 20463 89
imp 20464 89
imp 12766 20465
imp 20466 89
imp 20467 89
imp 12742 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
all 20480
imp 20481 89
imp 12741 20482
imp 20483 89
imp 20456 20484
imp 20485 89
imp 19379 18781
* 59 8263
= 20488 17
imp 20489 89
imp 403 20490
imp 20491 89
imp 20492 89
imp 10865 20493
imp 20494 89
imp 20495 89
imp 12830 20496
imp 20497 89
imp 20498 89
imp 19385 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
imp 19384 20513
imp 20514 89
imp 20487 20515
imp 20516 89
* 296 1
* 377 20518
* 20519 233
= 20520 13285
s 13282
+ 20522 1
= 20523 5591
imp 20524 89
all 20525
imp 20526 89
+ 5596 13282
= 17 20528
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
imp 20527 20533
imp 20534 89
imp 20535 89
imp 5588 20536
imp 20537 89
imp 20538 89
imp 252 20539
imp 20540 89
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
s 13283
+ 20548 1
= 20549 1923
imp 20550 89
all 20551
imp 20552 89
+ 1928 13283
= 17 20554
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
imp 20553 20559
imp 20560 89
imp 20561 89
imp 1920 20562
imp 20563 89
imp 20564 89
imp 252 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
+ 376 296
= 20574 338
+ 338 376
= 20576 299
= 374 1923
imp 20578 89
all 20579
imp 20580 89
+ 1928 112
= 17 20582
imp 20583 89
all 20584
imp 20585 89
imp 20586 89
imp 20581 20587
imp 20588 89
imp 20589 89
imp 1920 20590
imp 20591 89
imp 20592 89
imp 252 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
* 13285 1
* 20602 1686
= 20603 13282
= 1686 0
imp 13815 20605
+ 327 298
* 59 20607
= 20608 17
imp 20609 89
imp 403 20610
imp 20611 89
imp 20612 89
imp 10968 20613
imp 20614 89
imp 20615 89
imp 13856 20616
imp 20617 89
imp 20618 89
imp 13821 20619
imp 20620 89
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 13820 20633
imp 20634 89
imp 20606 20635
imp 20636 89
imp 20604 20637
imp 20601 20638
imp 13781 20639
imp 13808 20640
imp 20577 20641
+ 299 338
= 20643 1043
= 374 1589
imp 20645 89
all 20646
imp 20647 89
+ 1594 112
= 17 20649
imp 20650 89
all 20651
imp 20652 89
imp 20653 89
imp 20648 20654
imp 20655 89
imp 20656 89
imp 1586 20657
imp 20658 89
imp 20659 89
imp 252 20660
imp 20661 89
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
= 12615 13283
= 8086 0
imp 13885 20670
+ 253 327
* 59 20672
= 20673 17
imp 20674 89
imp 403 20675
imp 20676 89
imp 20677 89
imp 13951 20678
imp 20679 89
imp 20680 89
imp 13927 20681
imp 20682 89
imp 20683 89
imp 13892 20684
imp 20685 89
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
imp 13890 20698
imp 20699 89
imp 20671 20700
imp 20701 89
imp 20669 20702
imp 20668 20703
imp 10724 20704
imp 14004 20705
imp 20644 20706
all 20707
+ 1043 299
= 20709 1511
= 374 1660
imp 20711 89
all 20712
imp 20713 89
+ 1665 112
= 17 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
imp 20722 89
imp 1657 20723
imp 20724 89
imp 20725 89
imp 252 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
= 8221 0
imp 14017 20735
+ 1035 253
* 59 20737
= 20738 17
imp 20739 89
imp 403 20740
imp 20741 89
imp 20742 89
imp 14083 20743
imp 20744 89
imp 20745 89
imp 14059 20746
imp 20747 89
imp 20748 89
imp 14024 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 14022 20763
imp 20764 89
imp 20736 20765
imp 20766 89
imp 20458 20767
imp 20734 20768
imp 10790 20769
imp 12766 20770
imp 20710 20771
all 20772
all 20773
= 8263 0
imp 14148 20775
+ 1156 1035
* 59 20777
= 20778 17
imp 20779 89
imp 403 20780
imp 20781 89
imp 20782 89
imp 14216 20783
imp 20784 89
imp 20785 89
imp 14192 20786
imp 20787 89
imp 20788 89
imp 14156 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 14154 20803
imp 20804 89
imp 20776 20805
imp 20806 89
imp 20489 20807
imp 403 20808
imp 10865 20809
imp 12830 20810
imp 19385 20811
all 20812
all 20813
all 20814
imp 14260 1102
imp 14328 1190
imp 20817 89
imp 20818 89
imp 14304 20819
imp 20820 89
imp 20821 89
imp 14268 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 14266 20836
imp 20837 89
imp 20816 20838
imp 20839 89
imp 1096 20840
imp 403 20841
imp 10968 20842
imp 13856 20843
imp 13821 20844
all 20845
all 20846
all 20847
all 20848
= 1033 1120
= 14367 375
imp 20851 89
all 20852
imp 20853 89
imp 20854 1102
= 1104 3707
imp 20856 89
all 20857
imp 20858 89
= 1109 7827
imp 14415 1193
imp 20861 89
imp 20862 89
imp 20860 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
imp 20859 20877
imp 20878 89
imp 20855 20879
imp 20880 89
imp 1096 20881
imp 403 20882
imp 1094 20883
imp 13927 20884
imp 20850 20885
all 20886
all 20887
all 20888
all 20889
all 20890
spec 1225 338 3068
spec 20891 376 20892
spec 20849 233 20893
spec 20815 296 20894
spec 20774 13285 20895
spec 20708 377 20896
spec 20642 20518 20897
= 20576 1
+ 376 234
s 20900
+ 338 375
s 20902
= 20903 193
refl 20901
law 20905
subst 20904 20900 337 3068 20906
+ 51 7513
+ 51 20908
= 1 20903
= 20903 1
+ 20908 51
+ 51 7600
+ 20913 51
= 20914 1
+ 7513 51
+ 51 20916
+ 7600 51
+ 51 20918
= 20919 456
= 20918 1
+ 234 4602
spec 4087 375 4093
+ 234 4097
+ 375 13542
= 20925 1104
+ 1 337
= 3468 20927
spec 15 375 3068
spec 20928 51 20929
refl 20924
law 20931
subst 20926 4097 4602 20930 20932
+ 7600 1
+ 375 3468
= 20934 20935
spec 4113 375 4114
spec 20936 51 20937
subst 20921 20924 20922 20933 20938
subst 20921 20922 20908 20923 20939
refl 20917
law 20941
subst 20920 20916 20908 20940 20942
+ 20913 1
+ 51 20934
= 20944 20945
spec 4620 7513 4621
spec 20946 51 20947
subst 20915 20917 20909 20943 20948
s 20908
= 1 20914
+ 20908 0
s 20952
+ 20913 0
s 20954
= 20955 193
add0 20908
law 20957
refl 20953
law 20959
subst 20956 20952 20908 20958 20960
addS 20908 0
law 20962
subst 20915 20953 20950 20961 20963
refl 20912
law 20965
subst 20951 20912 20950 20964 20966
= 20902 1
+ 4602 234
+ 13514 375
= 20970 1
+ 51 8086
+ 51 8221
= 20973 456
spec 20928 234 20929
refl 20972
law 20976
subst 20974 8086 7513 20975 20977
+ 13514 1
+ 51 3468
= 20979 20980
spec 4620 375 4621
spec 20981 234 20982
subst 20971 20972 20908 20978 20983
= 20902 4100
= 338 1
= 1 13542
= 13542 1
= 13550 193
add0 375
law 20990
refl 4208
law 20992
subst 20989 4207 375 20991 20993
addS 375 0
law 20995
subst 20988 4208 376 20994 20996
refl 4097
law 20998
subst 20987 4097 376 20997 20999
subst 20986 4097 4602 20930 21000
refl 20900
law 21002
subst 20985 376 4602 21001 21003
subst 20968 20969 20908 20984 21004
subst 20904 20900 20908 21005 20906
subst 20911 20950 20912 20967 21006
subst 20911 20912 20909 20949 21007
subst 20910 20901 20909 21008 20906
+ 4602 4083
+ 13514 4602
= 21011 1
+ 375 4083
+ 51 21013
+ 337 4602
+ 51 21015
= 21016 456
= 21015 1
+ 337 456
= 21019 20980
+ 298 8
+ 5 3647
= 21021 21022
all 21023
spec 34 375 3068
spec 21024 51 21025
spec 21020 234 21026
subst 21018 20972 20908 20978 21027
refl 21014
law 21029
subst 21017 21013 20908 21028 21030
spec 20981 4083 20982
subst 21012 21014 20909 21031 21032
+ 4602 296
+ 13514 376
= 21035 20979
refl 21034
law 21037
subst 21036 296 4083 4221 21038
+ 1 376
= 20576 21040
refl 20574
law 21042
subst 21041 376 4602 21001 21043
subst 20899 21034 21010 21039 21044
subst 20899 21010 20909 21033 21045
subst 20899 20909 20901 21009 21046
subst 20899 20901 338 20907 21047
mp 20575 20898 21048
mp 13781 21049 14745
* 1511 112
s 21051
+ 21052 1
= 21053 1589
imp 21054 89
all 21055
imp 21056 89
+ 1594 21051
= 17 21058
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
imp 21057 21063
imp 21064 89
imp 21065 89
imp 1586 21066
imp 21067 89
imp 21068 89
imp 252 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
all 21075
imp 21076 89
imp 7649 21077
spec 1027 375 3068
spec 21078 5 21079
mp 1820 21080 3068
mp 20573 21050 21081
* 1043 112
s 21083
+ 21084 1
= 21085 1923
imp 21086 89
all 21087
imp 21088 89
+ 1928 21083
= 17 21090
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
imp 21089 21095
imp 21096 89
imp 21097 89
imp 1920 21098
imp 21099 89
imp 21100 89
imp 252 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
imp 7562 21109
spec 1027 234 3068
spec 21110 1 21111
mp 8179 21112 3068
mp 20547 21082 21113
* 13285 377
* 21115 1686
= 21116 1
* 5 20518
* 21118 127
* 376 21119
* 377 1
* 21121 112
* 296 21122
+ 21120 21123
* 17 377
* 21125 234
* 338 21126
* 13286 127
* 376 21128
+ 21127 21129
= 21130 1
* 296 17
+ 15975 21132
* 338 112
* 376 112
+ 21134 21135
= 21136 12423
= 1 298
= 1 20902
subst 21139 20900 337 3068 21003
refl 337
law 21141
subst 21138 337 20900 21140 21142
= 21136 1
+ 13291 13375
+ 17 21145
+ 17 21146
* 20901 17
* 20903 112
= 1 21149
= 21149 1
* 20909 17
+ 51 20913
* 21153 112
= 21154 1
* 20908 17
+ 5395 21156
* 20913 112
+ 6237 21158
= 21159 1
+ 17 21156
+ 112 21158
= 21162 113
= 21158 1
* 7513 17
+ 5395 21165
* 7600 112
+ 6237 21167
= 21168 1
+ 17 21165
+ 112 21167
= 21171 113
= 21167 1
+ 10671 11123
+ 13346 15384
= 21175 1
+ 13291 11123
+ 13314 15384
+ 13314 1
= 21178 21179
refl 21177
law 21181
subst 21180 11123 13375 15389 21182
+ 1 15384
= 21175 21184
refl 21174
law 21186
subst 21185 10671 13291 13352 21187
subst 21176 21177 21145 21183 21188
* 7600 1
+ 13335 13497
= 21190 21191
spec 13500 375 13501
spec 21192 17 21193
subst 21173 21174 21145 21189 21194
refl 21170
law 21196
subst 21172 21165 21145 21195 21197
+ 1 21167
= 21168 21199
refl 21166
law 21201
subst 21200 5395 17 6242 21202
subst 21169 21170 21146 21198 21203
* 20913 1
+ 55 21190
= 21205 21206
spec 4168 7513 4169
spec 21207 17 21208
subst 21164 21166 21146 21204 21209
refl 21161
law 21211
subst 21163 21156 21146 21210 21212
+ 1 21158
= 21159 21214
refl 21157
law 21216
subst 21215 5395 17 6242 21217
subst 21160 21161 21147 21213 21218
* 21153 1
+ 55 21205
= 21220 21221
spec 4168 20908 4169
spec 21222 17 21223
subst 21155 21157 21147 21219 21224
= 21149 6254
refl 21148
law 21227
subst 21226 20901 20909 21008 21228
subst 21151 21152 21147 21225 21229
subst 21150 21148 21147 21230 21228
+ 17 13375
+ 17 13291
+ 21232 21233
+ 112 15195
+ 112 13314
+ 21235 21236
= 21237 1
+ 13375 21233
+ 17 21239
+ 15195 21236
+ 112 21241
= 21242 113
= 21241 1
+ 13375 13291
+ 17 21245
+ 15195 13314
+ 112 21247
= 21248 113
+ 15195 1
+ 1 15195
= 21250 21251
spec 15 13375 3068
spec 21252 13291 21253
refl 21246
law 21255
subst 21249 21245 21145 21254 21256
+ 15195 113
+ 112 21250
= 21258 21259
* 127 298
+ 21261 8
+ 21261 1
+ 5 21263
= 21262 21264
all 21265
spec 34 13375 3068
spec 21266 17 21267
spec 21260 13291 21268
subst 21244 21246 21146 21257 21269
refl 21240
law 21271
subst 21243 21239 21146 21270 21272
+ 21235 1
= 21274 21259
spec 9846 13375 9847
spec 21275 21233 21276
subst 21238 21240 21147 21273 21277
+ 21232 21132
+ 21235 21135
= 21280 21274
= 21135 1
* 4083 17
* 4602 112
= 21284 1
+ 5395 10671
+ 6237 13346
= 21287 1
+ 17 10671
+ 112 13346
= 21290 113
refl 21289
law 21292
subst 21291 10671 13291 13352 21293
+ 1 13346
= 21287 21295
refl 21286
law 21297
subst 21296 5395 17 6242 21298
subst 21288 21289 21233 21294 21299
* 4602 1
+ 55 13335
= 21301 21302
spec 4168 234 4169
spec 21303 17 21304
subst 21285 21286 21233 21300 21305
= 21135 6254
refl 21132
law 21308
subst 21307 296 4083 4221 21309
subst 21282 21283 21233 21306 21310
refl 21279
law 21312
subst 21281 21132 21233 21311 21313
+ 1 21135
= 21136 21315
= 21134 1
* 4602 17
* 13514 112
= 21319 1
+ 5395 11123
+ 6237 15384
= 21322 1
+ 17 11123
+ 112 15384
= 21325 113
refl 21324
law 21327
subst 21326 11123 13375 15389 21328
= 21322 21184
refl 21321
law 21331
subst 21330 5395 17 6242 21332
subst 21323 21324 21232 21329 21333
* 13514 1
+ 55 13497
= 21335 21336
spec 4168 375 4169
spec 21337 17 21338
subst 21320 21321 21232 21334 21339
= 21134 6254
refl 15975
law 21342
subst 21341 376 4602 21001 21343
subst 21317 21318 21232 21340 21344
refl 21133
law 21346
subst 21316 15975 21232 21345 21347
subst 21144 21279 21234 21314 21348
subst 21144 21234 21147 21278 21349
subst 21144 21147 21148 21231 21350
subst 21137 20900 337 21143 21351
* 338 1
+ 21353 21129
= 21354 21136
= 1 21126
+ 375 296
= 21357 337
+ 337 376
= 21359 298
imp 20601 18506
imp 1796 21361
imp 14658 21362
imp 21360 21363
imp 8220 21364
+ 298 338
= 21366 327
imp 20668 18514
imp 2767 21368
imp 14821 21369
imp 21367 21370
imp 8262 21371
all 21372
+ 327 299
= 21374 253
imp 20734 3431
imp 1184 21376
imp 1147 21377
imp 21375 21378
imp 8305 21379
all 21380
all 21381
imp 3545 18530
imp 6530 21383
imp 8133 21384
imp 20195 21385
all 21386
all 21387
all 21388
imp 14922 1102
imp 14955 1190
imp 21391 89
imp 21392 89
imp 8046 21393
imp 21394 89
imp 21395 89
imp 14931 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
imp 14929 21410
imp 21411 89
imp 21390 21412
imp 21413 89
imp 3734 1443
imp 6634 21415
imp 8196 21416
imp 21414 21417
all 21418
all 21419
all 21420
all 21421
= 14994 375
imp 21423 89
all 21424
imp 21425 89
imp 21426 1102
= 1104 1148
imp 21428 89
all 21429
imp 21430 89
= 1109 3847
imp 15040 1193
imp 21433 89
imp 21434 89
imp 21432 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 21440 89
all 21441
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21431 21449
imp 21450 89
imp 21427 21451
imp 21452 89
= 1033 1119
imp 7769 1444
imp 21454 21455
imp 21453 21456
all 21457
all 21458
all 21459
all 21460
all 21461
spec 1453 337 3068
spec 21462 375 21463
spec 21422 127 21464
spec 21389 296 21465
spec 21382 17 21466
spec 21373 5 21467
spec 21365 20518 21468
mp 8154 21469 3068
= 21359 1
subst 21139 20900 20908 21005 21003
= 21359 3468
refl 21357
law 21474
subst 21473 296 4083 4221 21475
subst 21471 21013 20908 21028 21476
subst 21471 20908 20900 21472 21477
subst 21471 20900 337 3068 21478
mp 21358 21470 21479
mp 1796 21480 3068
mp 1820 21481 3068
mp 20547 21482 21113
refl 21119
law 21484
subst 21356 21119 17 21483 21485
* 376 1
+ 21134 21487
= 21488 21136
= 1 21128
= 20900 337
imp 10827 3066
imp 10865 3435
imp 21493 89
imp 21494 89
imp 6530 21495
imp 21496 89
imp 21497 89
imp 10830 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
all 21510
imp 21511 89
imp 7159 21512
imp 21513 89
imp 21492 21514
imp 21515 89
imp 10926 1102
imp 10968 1190
imp 21518 89
imp 21519 89
imp 6634 21520
imp 21521 89
imp 21522 89
imp 10933 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
imp 10931 21537
imp 21538 89
imp 21517 21539
imp 21540 89
= 20902 298
* 20602 127
= 21543 112
imp 7562 21544
imp 13781 21545
imp 14658 21546
imp 21542 21547
imp 21541 21548
= 7723 1043
imp 21550 89
all 21551
imp 21552 89
imp 21553 3993
= 6600 253
imp 21555 89
all 21556
imp 21557 89
= 13891 1119
imp 13951 7666
imp 21560 89
imp 21561 89
imp 7769 21562
imp 21563 89
imp 21564 89
imp 21559 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21558 21579
imp 21580 89
imp 21554 21581
imp 21582 89
+ 299 337
= 21584 327
imp 7649 7650
imp 10724 21586
imp 14821 21587
imp 21585 21588
imp 21583 21589
all 21590
= 7807 1511
imp 21592 89
all 21593
imp 21594 89
imp 21595 7728
= 7723 1035
imp 21597 89
all 21598
imp 21599 89
= 14023 1148
imp 14083 7775
imp 21602 89
imp 21603 89
imp 7854 21604
imp 21605 89
imp 21606 89
imp 21601 21607
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
imp 21600 21621
imp 21622 89
imp 21596 21623
imp 21624 89
+ 1043 298
= 21626 253
imp 7722 2063
imp 10790 21628
imp 1147 21629
imp 21627 21630
imp 21625 21631
all 21632
all 21633
= 7893 1476
imp 21635 89
all 21636
imp 21637 89
imp 21638 7812
= 7807 1156
imp 21640 89
all 21641
imp 21642 89
= 14155 1111
imp 14216 7860
imp 21645 89
imp 21646 89
imp 7941 21647
imp 21648 89
imp 21649 89
imp 21644 21650
imp 21651 89
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 21643 21664
imp 21665 89
imp 21639 21666
imp 21667 89
imp 10865 8306
imp 6530 21669
imp 10830 21670
imp 21668 21671
all 21672
all 21673
all 21674
= 8000 1157
imp 21676 89
all 21677
imp 21678 89
imp 21679 1102
= 7893 1119
imp 21681 89
all 21682
imp 21683 89
= 14267 3664
imp 8046 20819
imp 21686 89
imp 21687 89
imp 21685 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21684 21702
imp 21703 89
imp 21680 21704
imp 21705 89
imp 10968 1443
imp 6634 21707
imp 10933 21708
imp 21706 21709
all 21710
all 21711
all 21712
all 21713
spec 21462 376 21463
spec 21714 112 21715
spec 21675 234 21716
spec 21634 17 21717
spec 21591 377 21718
spec 21549 1 21719
mp 21516 21720 3068
mp 21491 21721 3068
mp 1796 21722 3068
mp 20573 21723 21081
mp 8179 21724 3068
refl 21122
law 21726
subst 21490 21122 17 21725 21727
subst 21489 17 21122 21728 21347
subst 21355 17 21119 21486 21729
subst 21131 21133 13285 21352 21730
* 112 234
* 5 21732
* 1 21733
* 234 375
* 112 21735
* 5 21736
* 1 21737
* 5 13314
* 1 21739
* 5 127
* 1 21741
* 127 234
* 5 21743
* 1 21744
* 127 21735
* 5 21746
* 1 21747
* 127 375
* 5 21749
* 1 21750
+ 21748 21751
+ 21745 21752
+ 21742 21753
+ 21740 21754
+ 21738 21755
+ 21734 21756
+ 8403 21757
= 1 21130
+ 21738 21740
+ 21734 21760
+ 8403 21761
+ 21754 21762
* 17 21735
* 5 21764
* 375 337
* 234 21766
* 17 21767
* 5 21768
+ 21769 13295
+ 21765 21770
+ 13292 21771
* 5 13042
* 17 21749
* 5 21774
* 127 21766
* 17 21776
* 5 21777
* 127 337
* 17 21779
* 5 21780
+ 21778 21781
+ 21775 21782
+ 21773 21783
+ 21772 21784
= 21785 1
+ 21740 21753
+ 21738 21787
+ 21734 21788
+ 8403 21789
+ 21742 21790
+ 21781 21771
+ 21778 21792
+ 21775 21793
+ 21773 21794
+ 13292 21795
= 21796 1
+ 21742 21789
+ 8403 21798
+ 13292 21794
+ 21773 21800
+ 21773 1
= 21801 21802
= 21800 1
+ 21742 21788
+ 21734 21805
+ 13292 21793
+ 21775 21807
+ 21775 1
= 21808 21809
= 21807 1
+ 21742 21787
+ 21738 21812
+ 13292 21792
+ 21778 21814
+ 21778 1
= 21815 21816
+ 21781 1
+ 13292 21818
+ 13292 1
+ 21781 21820
= 21819 21821
+ 13315 8
+ 5 13317
= 21823 21824
all 21825
spec 34 21742 3068
spec 21826 21740 21827
spec 21822 21753 21828
refl 21813
law 21830
subst 21817 21812 21755 21829 21831
+ 13292 21816
+ 21778 21820
= 21833 21834
spec 21826 21738 21827
spec 21835 21787 21836
subst 21811 21813 21756 21832 21837
refl 21806
law 21839
subst 21810 21805 21756 21838 21840
+ 13292 21809
+ 21775 21820
= 21842 21843
spec 21826 21734 21827
spec 21844 21788 21845
subst 21804 21806 21757 21841 21846
refl 21799
law 21848
subst 21803 21798 21757 21847 21849
+ 13292 21802
+ 21773 21820
= 21851 21852
spec 21826 8403 21827
spec 21853 21789 21854
subst 21797 21799 21758 21850 21855
+ 21753 21762
+ 21742 21857
+ 21771 21784
+ 13292 21859
= 21860 21820
= 21859 1
+ 21740 21752
+ 21738 21863
+ 21734 21864
+ 8403 21865
+ 21745 21866
+ 21781 21770
+ 21778 21868
+ 21775 21869
+ 21773 21870
+ 21765 21871
= 21872 1
+ 21745 21865
+ 8403 21874
+ 21765 21870
+ 21773 21876
= 21877 21802
= 21876 1
+ 21745 21864
+ 21734 21880
+ 21765 21869
+ 21775 21882
= 21883 21809
= 21882 1
+ 21745 21863
+ 21738 21886
+ 21765 21868
+ 21778 21888
= 21889 21816
+ 21765 21818
+ 21765 1
+ 21781 21892
= 21891 21893
* 112 21766
* 17 21895
+ 21896 8
+ 21896 1
+ 5 21898
= 21897 21899
all 21900
spec 34 21745 3068
spec 21901 21740 21902
spec 21894 21752 21903
refl 21887
law 21905
subst 21890 21886 21787 21904 21906
+ 21765 21816
+ 21778 21892
= 21908 21909
spec 21901 21738 21902
spec 21910 21863 21911
subst 21885 21887 21788 21907 21912
refl 21881
law 21914
subst 21884 21880 21788 21913 21915
+ 21765 21809
+ 21775 21892
= 21917 21918
spec 21901 21734 21902
spec 21919 21864 21920
subst 21879 21881 21789 21916 21921
refl 21875
law 21923
subst 21878 21874 21789 21922 21924
+ 21765 21802
+ 21773 21892
= 21926 21927
spec 21901 8403 21902
spec 21928 21865 21929
subst 21873 21875 21790 21925 21930
+ 21752 21762
+ 21745 21932
+ 21770 21784
+ 21765 21934
= 21935 21892
= 21934 1
+ 21740 21751
+ 21738 21938
+ 21734 21939
+ 8403 21940
+ 21748 21941
+ 21781 13295
+ 21778 21943
+ 21775 21944
+ 21773 21945
+ 21769 21946
= 21947 1
+ 21748 21940
+ 8403 21949
+ 21769 21945
+ 21773 21951
= 21952 21802
= 21951 1
+ 21748 21939
+ 21734 21955
+ 21769 21944
+ 21775 21957
= 21958 21809
= 21957 1
+ 21748 21938
+ 21738 21961
+ 21769 21943
+ 21778 21963
= 21964 21816
+ 21769 21818
+ 21769 1
+ 21781 21967
= 21966 21968
* 337 298
* 375 21970
* 112 21971
* 17 21972
+ 21973 8
+ 21973 1
+ 5 21975
= 21974 21976
all 21977
spec 34 21748 3068
spec 21978 21740 21979
spec 21969 21751 21980
refl 21962
law 21982
subst 21965 21961 21863 21981 21983
+ 21769 21816
+ 21778 21967
= 21985 21986
spec 21978 21738 21979
spec 21987 21938 21988
subst 21960 21962 21864 21984 21989
refl 21956
law 21991
subst 21959 21955 21864 21990 21992
+ 21769 21809
+ 21775 21967
= 21994 21995
spec 21978 21734 21979
spec 21996 21939 21997
subst 21954 21956 21865 21993 21998
refl 21950
law 22000
subst 21953 21949 21865 21999 22001
+ 21769 21802
+ 21773 21967
= 22003 22004
spec 21978 8403 21979
spec 22005 21940 22006
subst 21948 21950 21866 22002 22007
+ 21751 21762
+ 21748 22009
+ 13295 21784
+ 21769 22011
= 22012 21967
= 22011 1
+ 21751 21761
+ 8403 22015
+ 13295 21783
+ 21773 22017
= 22018 21802
= 22017 1
+ 21751 21760
+ 21734 22021
+ 13295 21782
+ 21775 22023
= 22024 21809
= 22023 1
+ 21751 21740
+ 21738 22027
+ 13295 21781
+ 21778 22029
= 22030 21816
+ 13295 1
+ 1 13295
= 22032 22033
spec 15 21751 3068
spec 22034 21740 22035
refl 22028
law 22037
subst 22031 22027 21938 22036 22038
+ 13295 21816
+ 21778 22032
= 22040 22041
* 112 13302
* 17 22043
+ 22044 8
+ 22044 1
+ 5 22046
= 22045 22047
all 22048
spec 34 21751 3068
spec 22049 21738 22050
spec 22042 21740 22051
subst 22026 22028 21939 22039 22052
refl 22022
law 22054
subst 22025 22021 21939 22053 22055
+ 13295 21809
+ 21775 22032
= 22057 22058
spec 22049 21734 22050
spec 22059 21760 22060
subst 22020 22022 21940 22056 22061
refl 22016
law 22063
subst 22019 22015 21940 22062 22064
+ 13295 21802
+ 21773 22032
= 22066 22067
spec 22049 8403 22050
spec 22068 21761 22069
subst 22014 22016 21941 22065 22070
refl 22010
law 22072
subst 22013 22009 21941 22071 22073
+ 21770 1
+ 21769 22032
= 22075 22076
+ 21973 5
+ 22078 1
= 22079 21974
all 22080
spec 23 21748 3068
spec 22081 21751 22082
spec 22077 21762 22083
subst 21937 22010 21942 22074 22084
subst 21937 21942 21866 22008 22085
refl 21933
law 22087
subst 21936 21932 21866 22086 22088
+ 21771 1
+ 21765 22075
= 22090 22091
+ 21896 5
+ 22093 1
= 22094 21897
all 22095
spec 23 21745 3068
spec 22096 21752 22097
spec 22092 21762 22098
subst 21862 21933 21867 22089 22099
subst 21862 21867 21790 21931 22100
refl 21858
law 22102
subst 21861 21857 21790 22101 22103
+ 21772 1
+ 13292 22090
= 22105 22106
+ 13315 5
+ 22108 1
= 22109 21823
all 22110
spec 23 21742 3068
spec 22111 21753 22112
spec 22107 21762 22113
subst 21786 21858 21791 22104 22114
subst 21786 21791 21758 21856 22115
+ 21754 21123
+ 21772 21129
= 22118 22105
= 21129 1
+ 8403 21740
* 4083 22121
+ 21773 21781
* 4602 22123
= 22124 1
+ 21734 21738
+ 22121 22126
+ 21775 21778
+ 22123 22128
= 22129 1
+ 21740 22126
+ 8403 22131
+ 21781 22128
+ 21773 22133
= 22134 21802
= 22133 1
+ 21740 21738
+ 21734 22137
+ 21781 21778
+ 21775 22139
= 22140 21809
+ 1 21781
= 21818 22142
spec 15 21740 3068
spec 22143 21738 22144
refl 22138
law 22146
subst 22141 22137 21760 22145 22147
+ 21781 21809
+ 21775 21818
= 22149 22150
* 234 298
* 112 22152
* 17 22153
+ 22154 8
+ 22154 1
+ 5 22156
= 22155 22157
all 22158
spec 34 21740 3068
spec 22159 21734 22160
spec 22151 21738 22161
subst 22136 22138 21761 22148 22162
refl 22132
law 22164
subst 22135 22131 21761 22163 22165
+ 22123 1
+ 21773 21818
= 22167 22168
* 17 21732
+ 22170 5
+ 22171 1
+ 22170 8
= 22172 22173
all 22174
spec 23 8403 3068
spec 22175 21740 22176
spec 22169 22126 22177
subst 22130 22132 21762 22166 22178
* 51 22121
* 234 22121
+ 22180 22181
* 51 22123
* 375 22123
+ 22183 22184
= 22185 1
+ 22121 22181
+ 22123 22184
= 22188 22167
= 22184 1
* 234 8403
* 234 21740
+ 22191 22192
* 375 21773
* 375 21781
+ 22194 22195
= 22196 1
+ 21734 22192
+ 21775 22195
= 22199 21809
= 22195 1
* 234 21739
* 1 22202
* 375 21780
* 5 22204
= 22205 59
= 22204 1
* 234 13314
* 5 22208
* 375 21779
* 17 22210
= 22211 70
= 22210 1
* 21732 375
* 21749 1
* 127 13335
= 22215 22216
* 10662 1
* 234 59
= 22218 22219
all 22220
spec 86 112 3068
spec 22221 234 22222
spec 22217 375 22223
* 15718 375
* 15736 337
= 22226 15239
spec 13350 112 13351
refl 22225
law 22229
subst 22227 15718 21732 22228 22230
= 1 22226
* 15736 1
* 375 8638
= 22233 22234
spec 13363 112 13364
spec 22235 375 22236
subst 22232 22225 22208 22237 22230
subst 22213 22225 22214 22231 22238
subst 22213 22214 21736 22224 22239
refl 22209
law 22241
subst 22212 22208 21736 22240 22242
* 13373 13314
spec 13378 13314 13384
* 10662 13314
* 11123 21779
* 1 21779
= 22247 22248
refl 22246
law 22250
subst 22249 10662 13373 13390 22251
= 1 22247
spec 13397 13314 13398
subst 22253 22246 22202 22254 22251
subst 22207 22246 22244 22252 22255
subst 22207 22244 22209 22245 22256
subst 22207 22209 21737 22243 22257
refl 22203
law 22259
subst 22206 22202 21737 22258 22260
* 12123 21739
* 15410 1
* 5 13335
= 22263 22264
spec 85 234 8410
spec 22265 21739 22266
* 11543 21739
* 11737 21780
* 1 21780
= 22269 22270
spec 13350 1 13351
refl 22268
law 22273
subst 22271 11543 12123 22272 22274
= 1 22269
* 11737 1
* 375 59
= 22277 22278
spec 13363 1 13364
spec 22279 21739 22280
subst 22276 22268 22192 22281 22274
subst 22201 22268 22262 22275 22282
subst 22201 22262 22203 22267 22283
subst 22201 22203 21738 22261 22284
refl 22198
law 22286
subst 22200 22192 21738 22285 22287
+ 1 22195
= 22196 22289
= 22194 1
* 234 8402
* 1 22292
* 375 13042
* 5 22294
= 22295 59
= 22294 1
* 5 15718
* 17 15736
= 22299 70
refl 22298
law 22301
subst 22300 15718 21732 22228 22302
* 13373 112
spec 13378 112 13384
* 10662 112
* 11123 127
= 22307 8413
refl 22306
law 22309
subst 22308 10662 13373 13390 22310
= 1 22307
spec 13397 112 13398
subst 22312 22306 22292 22313 22310
subst 22297 22306 22304 22311 22314
subst 22297 22304 22298 22305 22315
subst 22297 22298 21733 22303 22316
refl 22293
law 22318
subst 22296 22292 21733 22317 22319
* 12123 8402
spec 22265 8402 22266
* 11543 8402
* 11737 13042
* 1 13042
= 22324 22325
refl 22323
law 22327
subst 22326 11543 12123 22272 22328
= 1 22324
spec 22279 8402 22280
subst 22330 22323 22191 22331 22328
subst 22291 22323 22321 22329 22332
subst 22291 22321 22293 22322 22333
subst 22291 22293 21734 22320 22334
refl 22193
law 22336
subst 22290 22191 21734 22335 22337
subst 22197 22198 22126 22288 22338
* 375 21802
+ 22194 13335
= 22340 22341
spec 13535 8403 13536
spec 22342 21740 22343
subst 22190 22193 22126 22339 22344
refl 22187
law 22346
subst 22189 22181 22126 22345 22347
+ 1 22184
= 22185 22349
= 22183 1
* 51 8403
* 51 21740
+ 22352 22353
* 51 21773
* 51 21781
+ 22355 22356
= 22357 1
+ 8403 22353
+ 21773 22356
= 22360 21802
spec 56 21740 3068
refl 22359
law 22363
subst 22361 22353 21740 22362 22364
+ 1 22356
= 22357 22366
spec 56 8403 3068
refl 22354
law 22369
subst 22367 22352 8403 22368 22370
subst 22358 22359 22121 22365 22371
* 51 21802
+ 22355 55
= 22373 22374
spec 4656 8403 4657
spec 22375 21740 22376
subst 22351 22354 22121 22372 22377
refl 22182
law 22379
subst 22350 22180 22121 22378 22380
subst 22186 22187 22127 22348 22381
spec 21303 22121 21304
subst 22125 22182 22127 22382 22383
subst 22125 22127 21762 22179 22384
* 4083 21122
* 4602 21128
= 22387 21301
= 21128 1
* 1 15410
+ 64 22390
* 22391 112
* 13576 127
= 22393 1
* 22390 112
+ 7509 22395
* 13321 127
+ 8098 22397
= 22398 1
+ 8403 22395
+ 21773 22397
= 22401 21802
= 22397 1
* 15410 112
* 1 22404
* 13320 127
* 5 22406
= 22407 59
= 22406 1
* 5 13346
* 337 127
* 17 22411
= 22412 70
spec 15387 112 15388
refl 22410
law 22415
subst 22413 13346 13314 22414 22416
spec 15414 112 15415
subst 22409 22410 21739 22417 22418
refl 22405
law 22420
subst 22408 22404 21739 22419 22421
* 13321 1
* 5 15412
= 22423 22424
spec 85 15410 8410
spec 22425 112 22426
subst 22403 22405 21740 22422 22427
refl 22400
law 22429
subst 22402 22395 21740 22428 22430
+ 1 22397
= 22398 22432
refl 22396
law 22434
subst 22433 7509 8403 8412 22435
subst 22399 22400 22121 22431 22436
* 13576 1
+ 8407 22423
= 22438 22439
+ 8511 5
* 22441 1
+ 13627 59
= 22442 22443
all 22444
spec 80 64 3068
spec 22445 22390 22446
spec 22440 112 22447
subst 22394 22396 22121 22437 22448
= 21128 8413
= 13286 1
+ 5 15410
* 22452 1
= 13652 1
+ 59 22263
= 13657 1
+ 64 22263
= 13661 8510
= 13656 1
* 5 4173
= 13665 1
* 64 375
spec 8409 375 8411
= 13670 15239
refl 2062
law 22465
subst 22464 59 64 8417 22466
= 1 13670
spec 13382 1 13383
spec 84 375 22469
subst 22468 2062 22460 22470 22466
subst 22461 2062 22462 22467 22471
subst 22461 22462 22390 22463 22472
= 13685 70
spec 15387 1 15388
refl 22264
law 22476
subst 22474 13335 4173 22475 22477
spec 15414 1 15415
subst 22459 22264 22460 22478 22479
subst 22459 22460 22390 22473 22480
refl 22457
law 22482
subst 22458 22263 22390 22481 22483
+ 1 13656
= 13657 22485
refl 22455
law 22487
subst 22486 59 64 8417 22488
subst 22456 22457 22391 22484 22489
* 13651 1
+ 70 15412
= 22491 22492
spec 13098 15410 13099
spec 22493 1 22494
subst 22454 22455 22391 22490 22495
= 13286 64
= 13285 1
* 4602 5
= 13716 1
+ 238 11737
= 13719 1
+ 5 11737
= 13722 25
refl 22503
law 22505
subst 22504 11737 15410 15421 22506
+ 1 13410
= 13719 22508
refl 22501
law 22510
subst 22509 238 5 5401 22511
subst 22502 22503 22452 22507 22512
spec 21337 5 21338
subst 22500 22501 22452 22513 22514
= 13285 5413
refl 377
law 22517
subst 22516 376 4602 21001 22518
subst 22498 22499 22452 22515 22519
refl 21121
law 22521
subst 22497 377 22452 22520 22522
subst 22451 22453 22391 22496 22523
subst 22450 21121 22391 22524 21727
subst 22389 22392 22121 22449 22525
refl 22386
law 22527
subst 22388 21122 22121 22526 22528
* 1 21128
= 21129 22530
refl 21123
law 22532
subst 22531 296 4083 4221 22533
subst 22120 22386 22122 22529 22534
subst 22120 22122 21762 22385 22535
refl 22117
law 22537
subst 22119 21123 21762 22536 22538
+ 1 21129
= 21130 22540
= 21127 1
+ 21742 21745
* 4602 22543
+ 13292 21765
* 13514 22545
= 22546 1
+ 22543 21752
+ 22545 1
+ 13292 21892
= 22549 22550
spec 22111 21745 22112
spec 22551 21752 22552
* 51 22543
* 375 22543
+ 22554 22555
* 51 22545
* 337 22545
+ 22557 22558
= 22559 1
+ 22543 22555
+ 22545 22558
= 22562 22549
= 22558 1
+ 21751 21748
spec 22034 21748 22035
* 375 21742
* 375 21745
+ 22567 22568
* 337 13292
* 337 21765
+ 22570 22571
= 22572 1
+ 21751 22568
+ 13295 22571
= 22575 22032
= 22571 1
* 375 21744
* 1 22578
* 337 21764
* 5 22580
= 22581 59
= 22580 1
* 375 21743
* 5 22584
* 337 21735
* 17 22586
= 22587 70
= 22586 1
* 127 11731
* 234 11754
= 22591 11543
spec 15387 234 15388
refl 22590
law 22594
subst 22592 11731 21735 22593 22595
* 21749 234
* 13293 1
* 234 13497
= 22598 22599
all 22279
spec 86 127 3068
spec 22601 375 22602
spec 22600 234 22603
* 15736 234
* 13598 375
= 22606 4173
spec 15387 127 15388
refl 22605
law 22609
subst 22607 15736 21749 22608 22610
= 1 22606
* 13598 1
* 337 11543
= 22613 22614
spec 15400 127 15401
spec 22615 234 22616
subst 22612 22605 22584 22617 22610
subst 22589 22605 22597 22611 22618
subst 22589 22597 22590 22604 22619
subst 22589 22590 21746 22596 22620
refl 22585
law 22622
subst 22588 22584 21746 22621 22623
* 15410 21743
spec 15414 21743 15415
* 11737 21743
* 13410 21735
* 1 21735
= 22628 22629
refl 22627
law 22631
subst 22630 11737 15410 15421 22632
= 1 22628
spec 15428 21743 15429
subst 22634 22627 22578 22635 22632
subst 22583 22627 22625 22633 22636
subst 22583 22625 22585 22626 22637
subst 22583 22585 21747 22624 22638
refl 22579
law 22640
subst 22582 22578 21747 22639 22641
* 4173 21744
* 13421 1
* 5 13497
= 22644 22645
spec 85 375 8410
spec 22646 21744 22647
* 13335 21744
* 11764 21764
* 1 21764
= 22650 22651
refl 22649
law 22653
subst 22652 13335 4173 22475 22654
= 1 22650
spec 15400 1 15401
spec 13362 21744 22657
subst 22656 22649 22568 22658 22654
subst 22577 22649 22643 22655 22659
subst 22577 22643 22579 22648 22660
subst 22577 22579 21748 22642 22661
refl 22574
law 22663
subst 22576 22568 21748 22662 22664
+ 1 22571
= 22572 22666
= 22570 1
* 375 21741
* 1 22669
* 337 13291
* 5 22671
= 22672 59
= 22671 1
* 5 15736
= 13599 70
refl 22675
law 22677
subst 22676 15736 21749 22608 22678
* 15410 127
spec 15414 127 15415
* 11737 127
* 13410 234
= 22683 12123
refl 22682
law 22685
subst 22684 11737 15410 15421 22686
= 1 22683
spec 15428 127 15429
subst 22688 22682 22669 22689 22686
subst 22674 22682 22680 22687 22690
subst 22674 22680 22675 22681 22691
subst 22674 22675 21750 22679 22692
refl 22670
law 22694
subst 22673 22669 21750 22693 22695
* 4173 21741
spec 22646 21741 22647
* 13335 21741
* 11764 13291
* 1 13291
= 22700 22701
refl 22699
law 22703
subst 22702 13335 4173 22475 22704
= 1 22700
spec 13362 21741 22657
subst 22706 22699 22567 22707 22704
subst 22668 22699 22697 22705 22708
subst 22668 22697 22670 22698 22709
subst 22668 22670 21751 22696 22710
refl 22569
law 22712
subst 22667 22567 21751 22711 22713
subst 22573 22574 22565 22665 22714
* 337 21820
+ 22570 13497
= 22716 22717
* 298 8
+ 11791 13414
= 22719 22720
all 22721
spec 74 375 3068
spec 22722 21742 22723
spec 22718 21745 22724
subst 22564 22569 22565 22715 22725
subst 22564 22565 21752 22566 22726
refl 22561
law 22728
subst 22563 22555 21752 22727 22729
+ 1 22558
= 22559 22731
= 22557 1
* 51 21742
* 51 21745
+ 22734 22735
* 51 13292
* 51 21765
+ 22737 22738
= 22739 1
+ 21742 22735
+ 13292 22738
= 22742 21820
spec 56 21745 3068
refl 22741
law 22745
subst 22743 22735 21745 22744 22746
+ 1 22738
= 22739 22748
spec 56 21742 3068
refl 22736
law 22751
subst 22749 22734 21742 22750 22752
subst 22740 22741 22543 22747 22753
* 51 21820
+ 22737 55
= 22755 22756
spec 4656 21742 4657
spec 22757 21745 22758
subst 22733 22736 22543 22754 22759
refl 22556
law 22761
subst 22732 22554 22543 22760 22762
subst 22560 22561 22548 22730 22763
spec 21337 22543 21338
subst 22547 22556 22548 22764 22765
subst 22547 22548 21754 22553 22766
* 4602 21119
* 13514 21126
= 22769 21335
= 21126 1
* 1 13373
+ 64 22772
* 22773 127
+ 8097 15188
* 22775 234
= 22776 1
* 64 127
* 22772 127
+ 22778 22779
* 15188 234
+ 13581 22781
= 22782 1
+ 21742 22779
+ 13292 22781
= 22785 21820
= 22781 1
* 13373 127
* 1 22788
* 13375 234
* 5 22790
= 22791 59
= 22790 1
* 5 8553
* 17 11731
= 22795 70
spec 13350 127 13351
refl 22794
law 22798
subst 22796 8553 21743 22797 22799
spec 13378 127 13384
subst 22793 22794 21744 22800 22801
refl 22789
law 22803
subst 22792 22788 21744 22802 22804
* 15188 1
* 5 13376
= 22806 22807
spec 85 13373 8410
spec 22808 127 22809
subst 22787 22789 21745 22805 22810
refl 22784
law 22812
subst 22786 22779 21745 22811 22813
+ 1 22781
= 22782 22815
spec 8409 127 8411
refl 22780
law 22818
subst 22816 22778 21742 22817 22819
subst 22783 22784 22543 22814 22820
* 22775 1
+ 8407 22806
= 22822 22823
spec 22445 22772 22446
spec 22824 127 22825
subst 22777 22780 22543 22821 22826
= 21126 12123
= 21125 1
+ 1 12123
* 5 22830
* 17 22452
= 22832 1
* 5 12123
+ 59 22834
* 17 15410
+ 69 22836
= 22837 1
+ 64 22834
+ 8097 22836
= 22840 8510
= 22836 1
* 64 234
spec 8409 234 8411
= 13276 4173
refl 1539
law 22846
subst 22845 59 64 8417 22847
= 1 13276
spec 84 234 22469
subst 22849 1539 22834 22850 22847
subst 22842 1539 22843 22848 22851
subst 22842 22843 22772 22844 22852
refl 22839
law 22854
subst 22841 22834 22772 22853 22855
+ 1 22836
= 22837 22857
refl 22835
law 22859
subst 22858 59 64 8417 22860
subst 22838 22839 22773 22856 22861
spec 13083 1 13084
spec 72 12123 22863
subst 22833 22835 22773 22862 22864
= 21125 70
= 377 1
* 4083 1
= 22499 1
+ 55 11543
= 22501 1
+ 1 11543
= 22503 8
refl 22872
law 22874
subst 22873 11543 12123 22272 22875
+ 1 11737
= 22501 22877
spec 56 1 3068
refl 22870
law 22880
subst 22878 55 1 22879 22881
subst 22871 22872 22830 22876 22882
spec 21303 1 21304
subst 22869 22870 22830 22883 22884
= 377 64
refl 20518
law 22887
subst 22886 296 4083 4221 22888
subst 22867 22868 22830 22885 22889
refl 21118
law 22891
subst 22866 20518 22830 22890 22892
subst 22829 22831 22773 22865 22893
subst 22828 21118 22773 22894 21485
subst 22771 22774 22543 22827 22895
refl 22768
law 22897
subst 22770 21119 22543 22896 22898
* 1 21126
= 21127 22900
refl 21120
law 22902
subst 22901 376 4602 21001 22903
subst 22542 22768 22544 22899 22904
subst 22542 22544 21754 22767 22905
refl 21124
law 22907
subst 22541 21120 21754 22906 22908
subst 21131 22117 21763 22539 22909
subst 21131 21763 21758 22116 22910
subst 21759 21124 21758 22911 22908
* 5 21735
* 1 22913
+ 22914 22390
+ 22772 22915
+ 64 22916
+ 112 127
* 22917 22918
* 17 21766
* 5 22920
+ 22921 13321
+ 15188 22922
+ 8097 22923
* 22924 7511
= 22925 1
+ 8403 21742
+ 22927 21789
+ 21773 13292
+ 22929 21794
= 22930 1
+ 22929 1
= 22932 21852
spec 22175 21742 22176
spec 22933 21789 22934
subst 22931 21799 21758 21850 22935
* 64 22918
* 22916 22918
+ 22937 22938
* 8097 7511
* 22923 7511
+ 22940 22941
= 22942 1
+ 22927 22938
+ 22929 22941
= 22945 22932
= 22941 1
+ 21734 21745
+ 22948 21864
+ 21775 21765
+ 22950 21869
= 22951 1
+ 22950 1
= 22953 21918
* 112 13293
* 17 22955
+ 22956 5
+ 22957 1
+ 22956 8
= 22958 22959
all 22960
spec 23 21734 3068
spec 22961 21745 22962
spec 22954 21864 22963
subst 22952 21881 21789 21916 22964
* 22772 22918
* 22915 22918
+ 22966 22967
* 15188 7511
* 22922 7511
+ 22969 22970
= 22971 1
+ 22948 22967
+ 22950 22970
= 22974 22953
= 22970 1
+ 21738 21748
+ 22977 21938
+ 21778 21769
+ 22979 21943
= 22980 1
+ 22979 1
= 22982 21986
* 234 21970
* 112 22984
* 17 22985
+ 22986 5
+ 22987 1
+ 22986 8
= 22988 22989
all 22990
spec 23 21738 3068
spec 22991 21748 22992
spec 22983 21938 22993
subst 22981 21962 21864 21984 22994
* 22914 22918
* 22390 22918
+ 22996 22997
* 22921 7511
* 13321 7511
+ 22999 23000
= 23001 1
+ 22977 22997
+ 22979 23000
= 23004 22982
= 23000 1
* 22390 127
+ 22395 23007
+ 22397 13582
= 23009 1
+ 21740 23007
+ 21781 13582
= 23012 21818
= 13582 1
* 1 22680
= 13593 59
= 13592 1
subst 23017 22675 21750 22679 22681
refl 23015
law 23019
subst 23016 22680 21750 23018 23020
spec 22425 127 22426
subst 23014 23015 21751 23021 23022
refl 23011
law 23024
subst 23013 23007 21751 23023 23025
+ 1 13582
= 23009 23027
refl 23008
law 23029
subst 23028 22395 21740 22428 23030
subst 23010 23011 21938 23026 23031
* 13321 128
+ 22397 22423
= 23033 23034
* 13324 8
* 13324 5
+ 23037 13616
= 23036 23038
all 23039
spec 74 22390 3068
spec 23040 112 23041
spec 23035 127 23042
subst 23006 23008 21938 23032 23043
refl 23003
law 23045
subst 23005 22997 21938 23044 23046
+ 1 23000
= 23001 23048
= 22999 1
* 22914 112
* 22914 127
+ 23051 23052
* 22921 127
* 22921 234
+ 23054 23055
= 23056 1
+ 21738 23052
+ 21778 23055
= 23059 21816
= 23055 1
* 22913 127
* 1 23062
* 22920 234
* 5 23064
= 23065 59
= 23064 1
* 21735 127
* 5 23068
* 21766 234
* 17 23070
= 23071 70
= 23070 1
* 234 21749
* 375 13293
= 23075 1
* 21743 375
* 21735 1
* 234 13335
= 23078 23079
spec 22601 234 22602
spec 23080 375 23081
* 8553 375
* 11731 337
= 23084 15239
refl 23083
law 23086
subst 23085 8553 21743 22797 23087
= 1 23084
* 11731 1
* 375 11543
= 23090 23091
spec 13363 127 13364
spec 23092 375 23093
subst 23089 23083 23074 23094 23087
subst 23076 23083 23077 23088 23095
subst 23076 23077 21746 23082 23096
* 234 15736
* 375 13598
= 23099 13335
refl 23098
law 23101
subst 23100 15736 21749 22608 23102
* 21766 1
* 375 13497
= 23104 23105
spec 13363 375 13364
spec 23106 127 23107
subst 23073 23098 23074 23103 23108
subst 23073 23074 21746 23097 23109
refl 23069
law 23111
subst 23072 23068 21746 23110 23112
* 22920 1
* 17 23104
= 23114 23115
spec 13382 21735 13383
spec 23116 127 23117
subst 23067 23069 21747 23113 23118
refl 23063
law 23120
subst 23066 23062 21747 23119 23121
* 22921 1
* 5 23114
= 23123 23124
spec 85 22913 8410
spec 23125 127 23126
subst 23061 23063 21748 23122 23127
refl 23058
law 23129
subst 23060 23052 21748 23128 23130
+ 1 23055
= 23056 23132
= 23054 1
* 22913 112
* 1 23135
* 22920 127
* 5 23137
= 23138 59
= 23137 1
* 21735 112
* 5 23141
* 21766 127
* 17 23143
= 23144 70
= 23143 1
* 234 13346
* 375 22411
= 23148 13335
refl 23147
law 23150
subst 23149 13346 13314 22414 23151
spec 23106 112 23107
subst 23146 23147 22208 23152 23153
subst 23146 22208 21736 22240 23154
refl 23142
law 23156
subst 23145 23141 21736 23155 23157
spec 23116 112 23117
subst 23140 23142 21737 23158 23159
refl 23136
law 23161
subst 23139 23135 21737 23160 23162
spec 23125 112 23126
subst 23134 23136 21738 23163 23164
refl 23053
law 23166
subst 23133 23051 21738 23165 23167
subst 23057 23058 22977 23131 23168
* 22921 128
+ 23054 23123
= 23170 23171
* 112 21970
* 17 23173
* 23174 8
* 23174 5
* 23174 1
+ 23176 23177
= 23175 23178
all 23179
spec 74 22914 3068
spec 23180 112 23181
spec 23172 127 23182
subst 23050 23053 22977 23169 23183
refl 22998
law 23185
subst 23049 22996 22977 23184 23186
subst 23002 23003 22978 23047 23187
* 22922 1
+ 23123 22423
= 23189 23190
+ 23174 5
* 23192 1
+ 23177 59
= 23193 23194
all 23195
spec 80 22914 3068
spec 23196 22390 23197
spec 23191 22918 23198
subst 22976 22998 22978 23188 23199
subst 22976 22978 21864 22995 23200
refl 22973
law 23202
subst 22975 22967 21864 23201 23203
+ 1 22970
= 22971 23205
= 22969 1
* 22772 112
+ 23208 22779
* 15188 127
+ 23210 22781
= 23211 1
+ 21734 22779
+ 21775 22781
= 23214 21809
refl 23213
law 23216
subst 23215 22779 21745 22811 23217
= 23211 22815
= 23210 1
* 1 22304
* 13375 127
* 5 23222
= 23223 59
= 23222 1
subst 23225 22298 21733 22303 22305
refl 23221
law 23227
subst 23224 22304 21733 23226 23228
spec 22808 112 22809
subst 23220 23221 21734 23229 23230
refl 23209
law 23232
subst 23219 23208 21734 23231 23233
subst 23212 23213 22948 23218 23234
* 15188 128
+ 23210 22806
= 23236 23237
* 15196 8
* 15196 5
* 15196 1
+ 23240 23241
= 23239 23242
all 23243
spec 74 22772 3068
spec 23244 112 23245
spec 23238 127 23246
subst 23207 23209 22948 23235 23247
refl 22968
law 23249
subst 23206 22966 22948 23248 23250
subst 22972 22973 22949 23204 23251
* 22923 1
+ 22806 23189
= 23253 23254
+ 15196 5
* 23256 1
+ 23241 59
= 23257 23258
all 23259
spec 80 22772 3068
spec 23260 22915 23261
spec 23255 22918 23262
subst 22947 22968 22949 23252 23263
subst 22947 22949 21789 22965 23264
refl 22944
law 23266
subst 22946 22938 21789 23265 23267
+ 1 22941
= 22942 23269
= 22940 1
+ 7509 22778
+ 8098 13581
= 23273 1
+ 8403 22778
+ 21773 13581
= 23276 21802
refl 23275
law 23278
subst 23277 22778 21742 22817 23279
+ 1 13581
= 23273 23281
refl 23272
law 23283
subst 23282 7509 8403 8412 23284
subst 23274 23275 22927 23280 23285
* 8097 128
+ 8098 8407
= 23287 23288
* 8511 8
* 8511 5
+ 23291 13627
= 23290 23292
all 23293
spec 74 64 3068
spec 23294 112 23295
spec 23289 127 23296
subst 23271 23272 22927 23286 23297
refl 22939
law 23299
subst 23270 22937 22927 23298 23300
subst 22943 22944 22928 23268 23301
* 22924 1
+ 8407 23253
= 23303 23304
spec 22445 22916 22446
spec 23305 22918 23306
subst 22926 22939 22928 23302 23307
subst 22926 22928 21758 22936 23308
* 22917 233
* 22924 1686
= 23311 23303
spec 11172 112 11173
refl 23310
law 23314
subst 23312 233 22918 23313 23315
* 1 1686
= 21116 23317
= 21115 1
* 22452 22830
* 13651 22452
= 23321 1
+ 22773 22915
+ 22775 1
+ 15188 1
+ 8097 23325
= 23324 23326
+ 22441 1
+ 8511 8
= 23328 23329
all 23330
spec 23 64 3068
spec 23331 22772 23332
spec 23327 22915 23333
* 15410 22830
+ 22831 23335
* 13320 22452
+ 22832 23337
= 23338 1
+ 22773 23335
+ 22775 23337
= 23341 23324
= 23337 1
+ 22390 22914
+ 13321 1
+ 1 13321
= 23345 23346
spec 15 22390 3068
spec 23347 22914 23348
* 15410 12123
+ 22263 23350
* 13320 15410
+ 13656 23352
= 23353 1
+ 22390 23350
+ 13321 23352
= 23356 23345
= 23352 1
* 5 22629
* 5 21766
* 17 23360
= 23361 1
* 64 21735
spec 8409 21735 8411
* 59 21735
* 69 21766
* 1 21766
= 23366 23367
refl 23365
law 23369
subst 23368 59 64 8417 23370
= 1 23366
spec 84 21735 22469
subst 23372 23365 23359 23373 23370
subst 23362 23365 23363 23371 23374
subst 23362 23363 22914 23364 23375
* 375 12123
* 5 23377
* 337 15410
* 17 23379
= 23380 70
= 23379 1
* 1 11731
* 5 11754
= 23384 59
refl 23383
law 23386
subst 23385 11731 21735 22593 23387
* 4173 234
spec 22646 234 22647
* 13335 234
* 11764 375
= 23392 4173
refl 23391
law 23394
subst 23393 13335 4173 22475 23395
= 1 23392
spec 13362 234 22657
subst 23397 23391 23377 23398 23395
subst 23382 23391 23389 23396 23399
subst 23382 23389 23383 23390 23400
subst 23382 23383 22629 23388 23401
refl 23378
law 23403
subst 23381 23377 22629 23402 23404
spec 15414 12123 15415
subst 23358 23378 23359 23405 23406
subst 23358 23359 22914 23376 23407
refl 23355
law 23409
subst 23357 23350 22914 23408 23410
+ 1 23352
= 23353 23412
refl 23351
law 23414
subst 23413 22263 22390 22481 23415
subst 23354 23355 23344 23411 23416
* 13320 8
+ 13656 15412
= 23418 23419
* 13323 8
* 13323 5
+ 23422 13607
= 23421 23423
all 23424
spec 74 15410 3068
spec 23425 1 23426
spec 23420 12123 23427
subst 23343 23351 23344 23417 23428
subst 23343 23344 22915 23349 23429
refl 23340
law 23431
subst 23342 23335 22915 23430 23432
+ 1 23337
= 23338 23434
refl 23336
law 23436
subst 23435 22831 22773 22865 23437
subst 23339 23340 23323 23433 23438
spec 22493 22830 22494
subst 23322 23336 23323 23439 23440
subst 23322 23323 22917 23334 23441
* 22452 20518
* 13651 377
= 23444 22491
refl 23443
law 23446
subst 23445 20518 22830 22890 23447
* 1 377
= 21115 23449
refl 20519
law 23451
subst 23450 377 22452 22520 23452
subst 23319 23443 23320 23448 23453
subst 23319 23320 22917 23442 23454
refl 20520
law 23456
subst 23318 20519 22917 23455 23457
subst 21117 23310 22919 23316 23458
subst 21117 22919 21758 23309 23459
subst 21117 21758 21124 22912 23460
subst 21117 21124 13285 21731 23461
mp 20521 21114 23462
mp 20517 3068 23463
intro 23464
gen 23465
mp 13205 13206 23466
intro 23467
dne 23468
mp 20486 3068 23469
intro 23470
gen 23471
mp 13205 13206 23472
intro 23473
dne 23474
mp 20454 3068 23475
intro 23476
gen 23477
mp 13205 13206 23478
intro 23479
dne 23480
intro 23481
intro 23482
intro 23483
gen 23484
gen 23485
gen 23486
gen 23487
gen 23488
mp 1724 20429 23489
intro 23490
mp 1211 3068 3068
intro 23492
intro 23493
mp 1213 3068 23494
intro 23495
dne 23496
spec 1106 112 3068
mp 1034 23498 3068
intro 23499
mp 1108 23497 23500
= 18480 112
= 20139 127
* 2447 337
= 23504 234
* 8553 298
= 23506 375
* 11731 327
= 23508 1
= 1 337
= 6600 1122
imp 23511 89
all 23512
imp 23513 89
+ 1127 327
= 17 23515
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 23514 23520
imp 23521 89
imp 23522 89
imp 1118 23523
imp 23524 89
imp 23525 89
imp 252 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
= 7723 3709
imp 23535 89
all 23536
imp 23537 89
+ 3714 253
= 17 23539
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
imp 23538 23544
imp 23545 89
imp 23546 89
imp 3706 23547
imp 23548 89
imp 23549 89
imp 252 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
= 374 3709
imp 23559 89
all 23560
imp 23561 89
+ 3714 112
= 17 23563
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
imp 23562 23568
imp 23569 89
imp 23570 89
imp 3706 23571
imp 23572 89
imp 23573 89
imp 252 23574
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
imp 23582 12067
imp 23558 23583
= 374 4912
imp 23585 89
all 23586
imp 23587 89
+ 4917 112
= 17 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23588 23594
imp 23595 89
imp 23596 89
imp 4909 23597
imp 23598 89
imp 23599 89
imp 252 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 23608 104
imp 4937 23609
all 23610
spec 1441 253 3068
spec 23611 375 23612
spec 23584 17 23613
mp 23534 23614 3068
mp 1147 23615 3068
refl 375
law 23617
subst 23510 375 17 23616 23618
* 12123 327
= 23620 112
= 6496 1159
imp 23622 89
all 23623
imp 23624 89
+ 1164 298
= 17 23626
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 23625 23631
imp 23632 89
imp 23633 89
imp 1155 23634
imp 23635 89
imp 23636 89
imp 252 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
= 374 1122
imp 23646 89
all 23647
imp 23648 89
+ 1127 112
= 17 23650
imp 23651 89
all 23652
imp 23653 89
imp 23654 89
imp 23649 23655
imp 23656 89
imp 23657 89
imp 1118 23658
imp 23659 89
imp 23660 89
imp 252 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 4030
imp 23534 23670
imp 23582 104
imp 3734 23672
all 23673
spec 1441 327 3068
spec 23674 234 23675
spec 23671 5 23676
mp 23645 23677 3068
mp 1184 23678 3068
subst 11570 234 5 23679 4035
* 70 327
= 23681 112
= 1097 1513
imp 23683 89
all 23684
imp 23685 89
+ 1518 337
= 17 23687
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
imp 23686 23692
imp 23693 89
imp 23694 89
imp 1510 23695
imp 23696 89
imp 23697 89
imp 252 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
= 6496 1478
imp 23707 89
all 23708
imp 23709 89
+ 1483 298
= 17 23711
imp 23712 89
all 23713
imp 23714 89
imp 23715 89
imp 23710 23716
imp 23717 89
imp 23718 89
imp 1475 23719
imp 23720 89
imp 23721 89
imp 252 23722
imp 23723 89
imp 23724 89
all 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 7722 11953
imp 23730 23731
imp 14682 104
imp 1184 23733
all 23734
spec 1441 337 3068
spec 23735 127 23736
spec 23732 1 23737
mp 23706 23738 3068
imp 734 292
all 23740
all 23741
s 2312
= 336 23743
imp 23744 89
all 23745
imp 23746 89
* 1 23743
+ 23748 127
= 17 23749
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
imp 23747 23754
imp 23755 89
imp 23756 89
imp 23742 23757
imp 23758 89
imp 23759 89
imp 252 23760
imp 23761 89
imp 23762 89
all 23763
imp 23764 89
imp 23765 89
all 23766
imp 23767 89
+ 327 337
= 1109 23769
= 11170 13543
= 127 298
imp 23771 23772
spec 12062 337 12063
spec 23773 327 23774
+ 253 127
= 23776 1
+ 253 298
= 1 23778
refl 23769
law 23780
subst 23779 23769 253 3068 23781
subst 23777 253 23769 23782 3068
mp 23770 23775 23783
subst 23768 112 337 23784 3068
mp 7649 23739 23785
subst 11541 127 1 23786 12070
subst 23682 1 127 23787 3068
subst 23621 5 234 23680 23788
subst 23509 17 375 23619 23789
intro 23790
mp 1186 3068 3068
intro 23792
intro 23793
mp 1188 3068 23794
intro 23795
dne 23796
mp 1186 23791 23797
intro 23798
mp 403 3068 3068
intro 23800
intro 23801
mp 1188 3068 23802
intro 23803
dne 23804
mp 403 23799 23805
intro 23806
mp 1189 3068 3068
intro 23808
intro 23809
mp 1191 3068 23810
intro 23811
dne 23812
mp 1189 23807 23813
intro 23814
mp 1184 3068 3068
intro 23816
intro 23817
mp 1191 3068 23818
intro 23819
dne 23820
mp 1184 23815 23821
intro 23822
mp 1192 3068 3068
intro 23824
intro 23825
mp 1194 3068 23826
intro 23827
dne 23828
mp 1192 23823 23829
intro 23830
mp 1147 3068 3068
intro 23832
intro 23833
mp 1194 3068 23834
intro 23835
dne 23836
mp 1147 23831 23837
intro 23838
mp 1195 3068 3068
intro 23840
intro 23841
mp 1197 3068 23842
intro 23843
dne 23844
mp 1195 23839 23845
intro 23846
mp 1110 3068 3068
intro 23848
intro 23849
mp 1197 3068 23850
intro 23851
dne 23852
mp 1110 23847 23853
intro 23854
mp 1198 23855 3068
mp 23507 3068 23856
intro 23857
gen 23858
mp 1200 3068 23859
intro 23860
dne 23861
mp 23505 3068 23862
intro 23863
gen 23864
mp 1203 3068 23865
intro 23866
dne 23867
mp 23503 3068 23868
intro 23869
gen 23870
mp 1206 3068 23871
intro 23872
dne 23873
mp 23502 3068 23874
intro 23875
gen 23876
mp 1209 23501 23877
intro 23878
dne 23879
intro 23880
intro 23881
intro 23882
intro 23883
intro 23884
gen 23885
gen 23886
gen 23887
gen 23888
gen 23889
gen 23890
gen 23891
mp 1454 23491 23892
intro 23893
= 336 20346
imp 23895 89
all 23896
imp 23897 89
+ 20351 127
= 17 23899
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
imp 23898 23904
imp 23905 89
imp 23906 89
imp 20344 23907
imp 23908 89
imp 23909 89
imp 252 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 20371 104
imp 23918 23919
all 23920
all 23921
imp 1441 23922
all 23923
imp 1341 104
imp 1282 23925
all 23926
all 23927
ind 1441
spec 1343 5 3068
mp 1282 23930 3068
subst 2464 51 1 20332 23931
intro 23932
intro 23933
gen 23934
gen 23935
mp 23928 23929 23936
= 17 527
imp 23938 89
imp 403 23939
imp 23940 89
imp 23941 89
all 23942
= 169 299
imp 23944 89
all 23945
imp 23946 89
imp 23947 292
all 23948
all 23949
* 12667 5
s 23951
= 374 23952
imp 23953 89
all 23954
imp 23955 89
* 1 23952
+ 23957 112
= 17 23958
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
imp 23956 23963
imp 23964 89
imp 23965 89
imp 23950 23966
imp 23967 89
imp 23968 89
imp 252 23969
imp 23970 89
imp 23971 89
all 23972
imp 23973 89
imp 23974 89
all 23975
imp 23976 89
= 5 789
imp 23978 89
imp 7461 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 23977 23984
spec 1412 17 3068
spec 23985 5 23986
mp 23918 23987 3068
= 17 789
imp 23989 89
imp 7461 23990
imp 23991 89
imp 23992 89
all 23993
= 336 23952
imp 23995 89
all 23996
imp 23997 89
+ 23957 127
= 17 23999
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
imp 23998 24004
imp 24005 89
imp 24006 89
imp 23950 24007
imp 24008 89
imp 24009 89
imp 252 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
= 169 1043
imp 24019 89
all 24020
imp 24021 89
imp 24022 292
all 24023
all 24024
* 12731 5
s 24026
= 374 24027
imp 24028 89
all 24029
imp 24030 89
* 1 24027
+ 24032 112
= 17 24033
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
imp 24031 24038
imp 24039 89
imp 24040 89
imp 24025 24041
imp 24042 89
imp 24043 89
imp 252 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
= 5 20518
imp 24053 89
imp 8179 24054
imp 24055 89
imp 24056 89
all 24057
imp 24058 89
imp 24052 24059
spec 1412 112 3068
spec 24060 5 24061
mp 24018 24062 3068
= 21132 1
mp 23989 3068 3068
intro 24065
intro 24066
mp 23991 3068 24067
intro 24068
dne 24069
subst 2405 17 789 24070 7302
= 21132 20518
imp 8179 2464
imp 326 24073
imp 7562 104
imp 1820 24075
all 24076
spec 24077 5 3068
spec 24074 1 24078
= 112 786
imp 24080 89
imp 365 24081
mp 365 3068 3068
intro 24083
intro 24084
mp 24082 3068 24085
intro 24086
dne 24087
mp 365 24079 24088
mp 7461 3068 3068
intro 24090
intro 24091
mp 23991 3068 24092
intro 24093
dne 24094
mp 7461 24089 24095
refl 786
law 24097
subst 24072 5 1 24096 24098
subst 24064 789 17 24071 24099
mp 24080 3068 3068
intro 24101
intro 24102
mp 24082 3068 24103
intro 24104
dne 24105
subst 8498 786 17 24100 24106
mp 19309 3068 24107
intro 24108
gen 24109
mp 23994 24063 24110
intro 24111
dne 24112
mp 37 3068 24113
intro 24114
gen 24115
mp 23943 23988 24116
intro 24117
dne 24118
intro 24119
intro 24120
gen 24121
gen 24122
intro 24123
gen 24124
mp 23924 23937 24125
mp 1442 23894 24126
intro 24127
imp 23943 89
= 112 789
imp 24130 89
imp 7461 24131
imp 24132 89
imp 24133 89
all 24134
imp 24135 89
s 21132
= 7 24137
imp 24138 89
all 24139
imp 24140 89
* 1 24137
+ 24142 5
= 112 24143
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
imp 24141 24148
imp 24149 89
imp 24150 89
all 24151
= 234 265
imp 24153 89
all 24154
imp 24155 89
imp 24156 89
imp 263 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
all 24162
spec 559 5 3068
spec 24163 1 24164
spec 557 112 24165
= 127 20518
imp 24167 89
imp 8179 24168
imp 24169 89
imp 24170 89
all 24171
imp 24172 89
spec 24171 1 3068
= 127 245
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
imp 243 24179
imp 24180 89
= 375 265
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
imp 263 24186
imp 24187 89
= 375 284
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
imp 282 24193
imp 24194 89
imp 24188 24195
imp 369 24196
all 24197
all 24198
= 169 378
imp 24200 89
all 24201
imp 24202 89
+ 383 17
= 127 24204
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
imp 24203 24209
imp 24210 89
imp 24211 89
imp 24199 24212
imp 24213 89
imp 24214 89
imp 24181 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
spec 7459 17 3068
s 5395
= 237 24222
imp 24223 89
all 24224
imp 24225 89
* 1 24222
+ 24227 51
= 112 24228
imp 24229 89
all 24230
imp 24231 89
imp 24232 89
imp 24226 24233
imp 24234 89
* 276 127
s 24236
= 275 24237
imp 24238 89
all 24239
imp 24240 89
* 1 24237
+ 24242 273
= 234 24243
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
imp 24241 24248
imp 24249 89
imp 962 24250
imp 1372 24251
all 24252
all 24253
imp 24254 24151
imp 24255 89
imp 24256 89
imp 24235 24257
imp 24258 89
spec 24218 5 3068
mp 24235 3068 3068
= 7 607
imp 24262 89
all 24263
imp 24264 89
* 1 607
+ 24266 5
= 375 24267
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
imp 24265 24272
imp 24273 89
+ 23743 1
* 5671 234
s 24276
= 24275 24277
imp 24278 89
all 24279
imp 24280 89
* 1 24277
+ 24282 2312
= 375 24283
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
imp 24281 24288
imp 24289 89
imp 24274 24290
imp 12805 24291
* 276 375
s 24293
= 275 24294
imp 24295 89
all 24296
imp 24297 89
* 1 24294
+ 24299 273
= 337 24300
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
imp 24298 24305
imp 24306 89
imp 749 24307
imp 24022 24308
all 24309
spec 24310 5 3068
spec 24292 1 24311
= 3468 338
imp 24313 89
all 24314
imp 24315 89
imp 4022 5253
imp 11753 24317
spec 5262 375 5265
spec 24318 376 24319
mp 1372 24320 3068
spec 102 375 3068
mp 24316 24321 24322
mp 20341 24312 24323
mp 962 24324 3068
intro 24325
intro 24326
gen 24327
gen 24328
mp 24254 3068 24329
mp 24150 24330 3068
intro 24331
mp 24256 24261 24332
intro 24333
mp 24259 24260 24334
intro 24335
mp 24220 24221 24336
intro 24337
mp 7461 3068 24338
+ 1377 1
* 1643 17
s 24341
= 24340 24342
imp 24343 89
all 24344
imp 24345 89
* 1 24342
+ 24347 1376
= 112 24348
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
imp 24346 24353
imp 24354 89
= 336 24342
imp 24356 89
all 24357
imp 24358 89
+ 24347 127
= 112 24360
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
imp 24359 24365
imp 24366 89
* 12667 112
s 24368
= 297 24369
imp 24370 89
all 24371
imp 24372 89
* 1 24369
+ 24374 234
= 127 24375
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
imp 24373 24380
imp 24381 89
= 7 24369
imp 24383 89
all 24384
imp 24385 89
+ 24374 5
= 127 24387
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
imp 24386 24392
imp 24393 89
imp 24394 8498
imp 24382 24395
* 12731 127
s 24397
= 169 24398
imp 24399 89
all 24400
imp 24401 89
* 1 24398
+ 24403 17
= 234 24404
imp 24405 89
all 24406
imp 24407 89
imp 24408 89
imp 24402 24409
imp 24410 89
= 7 24398
imp 24412 89
all 24413
imp 24414 89
+ 24403 5
= 234 24416
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
imp 24415 24421
imp 24422 89
imp 24423 104
imp 24411 24424
all 24425
= 169 607
imp 24427 89
all 24428
imp 24429 89
+ 24266 17
= 375 24431
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
imp 24430 24436
imp 24437 89
imp 24274 104
imp 24438 24439
all 24440
all 24441
= 337 685
imp 24443 89
all 24444
imp 24445 89
imp 24446 89
imp 683 24447
imp 24448 89
= 337 835
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
imp 834 24454
imp 24455 89
imp 24456 104
imp 24449 24457
all 24458
all 24459
all 24460
spec 848 17 3068
spec 24461 5 24462
spec 24442 335 24463
spec 24426 112 24464
spec 24396 789 24465
mp 24367 24466 3068
= 2568 376
imp 24468 89
all 24469
imp 24470 89
s 21135
= 7 24472
imp 24473 89
all 24474
imp 24475 89
* 1 24472
+ 24477 5
= 127 24478
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
imp 24476 24483
imp 24484 89
+ 378 1
= 24486 24369
imp 24487 89
all 24488
imp 24489 89
+ 24374 377
= 127 24491
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
imp 24490 24496
imp 24497 89
imp 24485 24498
imp 24471 24499
imp 20341 24251
all 24501
spec 24502 127 3068
spec 24500 1 24503
mp 10646 24504 10690
mp 24150 24505 3068
mp 24355 24467 24506
mp 24130 24339 24507
intro 24508
mp 24133 24174 24509
intro 24510
mp 24173 3068 24511
intro 24512
gen 24513
mp 24152 24166 24514
intro 24515
dne 24516
intro 24517
mp 1356 3068 3068
intro 24519
intro 24520
mp 1358 3068 24521
intro 24522
dne 24523
mp 1356 24518 24524
intro 24525
mp 994 3068 3068
intro 24527
intro 24528
mp 1358 3068 24529
intro 24530
dne 24531
mp 994 24526 24532
intro 24533
mp 1359 3068 3068
intro 24535
intro 24536
mp 1361 3068 24537
intro 24538
dne 24539
mp 1359 24534 24540
intro 24541
mp 252 3068 3068
intro 24543
intro 24544
mp 1361 3068 24545
intro 24546
dne 24547
mp 252 24542 24548
intro 24549
mp 1362 24550 3068
mp 24136 3068 24551
intro 24552
gen 24553
mp 1364 3068 24554
intro 24555
dne 24556
mp 24129 3068 24557
intro 24558
gen 24559
mp 1367 3068 24560
intro 24561
dne 24562
intro 24563
gen 24564
gen 24565
mp 1413 24128 24566
intro 24567
= 5 51
= 17 51
= 336 24222
imp 24571 89
all 24572
imp 24573 89
+ 24227 127
= 112 24575
imp 24576 89
all 24577
imp 24578 89
imp 24579 89
imp 24574 24580
imp 24581 89
= 7 24222
imp 24583 89
all 24584
imp 24585 89
+ 24227 5
= 112 24587
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
imp 24586 24592
imp 24593 89
imp 24594 11707
imp 24582 24595
s 6237
= 169 24597
imp 24598 89
all 24599
imp 24600 89
* 1 24597
+ 24602 17
= 127 24603
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
imp 24601 24608
imp 24609 89
= 7 24597
imp 24611 89
all 24612
imp 24613 89
+ 24602 5
= 127 24615
imp 24616 89
all 24617
imp 24618 89
imp 24619 89
imp 24614 24620
imp 24621 89
imp 24622 104
imp 24610 24623
all 24624
= 375 685
imp 24626 89
all 24627
imp 24628 89
imp 24629 89
imp 683 24630
imp 24631 89
= 375 835
imp 24633 89
all 24634
imp 24635 89
imp 24636 89
imp 834 24637
imp 24638 89
imp 24639 104
imp 24632 24640
all 24641
all 24642
all 24643
spec 848 5 3068
spec 24644 1 24645
spec 846 0 24646
spec 24625 17 24647
spec 24596 51 24648
mp 1329 24649 3068
mp 252 24650 3068
intro 24651
mp 1329 3068 3068
intro 24653
intro 24654
mp 1331 3068 24655
intro 24656
dne 24657
mp 1329 24652 24658
intro 24659
mp 443 3068 3068
intro 24661
intro 24662
mp 1331 3068 24663
intro 24664
dne 24665
mp 443 24660 24666
intro 24667
mp 1332 3068 3068
intro 24669
intro 24670
mp 1334 3068 24671
intro 24672
dne 24673
mp 1332 24668 24674
intro 24675
mp 1334 3068 24545
intro 24677
dne 24678
mp 252 24676 24679
intro 24680
mp 1335 24681 3068
mp 24570 3068 24682
intro 24683
gen 24684
mp 1337 3068 24685
intro 24686
dne 24687
mp 24569 3068 24688
intro 24689
gen 24690
mp 1340 3068 24691
intro 24692
dne 24693
intro 24694
gen 24695
mp 1344 24568 24696
intro 24697
imp 204 89
spec 780 1 3068
spec 779 5 24700
mp 24699 24701 3068
mp 186 3068 24702
intro 24703
dne 24704
intro 24705
gen 24706
gen 24707
mp 1317 24698 24708
intro 24709
imp 440 1231
= 2 17
imp 24712 89
all 24713
imp 24714 89
= 1233 234
imp 326 1291
imp 24717 89
imp 24718 89
imp 24716 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 24715 24733
imp 24734 89
imp 24711 24735
imp 24736 89
* 55 51
= 24738 1
= 5263 5
= 5229 17
= 24738 5
= 374 0
imp 24743 89
all 24744
imp 24745 89
imp 24746 1231
= 1233 375
imp 1070 1291
imp 24749 89
imp 24750 89
imp 24748 24751
imp 24752 89
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
all 24763
imp 24764 89
imp 11633 24765
imp 24766 89
imp 24747 24767
imp 24768 89
imp 24742 24769
imp 1402 24770
imp 455 24771
imp 1437 24772
imp 24741 24773
= 1233 112
imp 1284 17976
imp 403 24776
imp 1282 24777
imp 19915 24778
imp 24775 24779
all 24780
= 5332 127
imp 18002 1231
imp 1503 1291
imp 24784 89
imp 24785 89
imp 18008 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
all 24798
imp 24799 89
imp 18007 24800
imp 24801 89
imp 24783 24802
imp 24803 89
imp 1284 24804
imp 7461 24805
imp 1282 24806
imp 1258 24807
imp 24782 24808
all 24809
all 24810
imp 18060 1231
imp 2603 1291
imp 24813 89
imp 24814 89
imp 18062 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 3984 24829
imp 24830 89
imp 24812 24831
imp 24832 89
imp 1284 24833
imp 403 24834
imp 1282 24835
imp 326 24836
imp 24716 24837
all 24838
all 24839
all 24840
= 1097 0
imp 24842 89
all 24843
imp 24844 89
imp 24845 1102
= 2 337
imp 24847 89
all 24848
imp 24849 89
= 1233 253
imp 1282 1190
imp 24852 89
imp 24853 89
imp 1147 24854
imp 24855 89
imp 24856 89
imp 24851 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
all 24863
imp 24864 89
imp 24865 89
all 24866
imp 24867 89
imp 24868 89
all 24869
imp 24870 89
imp 24850 24871
imp 24872 89
imp 24846 24873
imp 24874 89
imp 1096 24875
imp 403 24876
imp 1282 24877
imp 1070 24878
imp 24748 24879
all 24880
all 24881
all 24882
all 24883
spec 20087 0 20088
spec 24884 51 24885
spec 24841 5 24886
spec 24811 1 24887
spec 24781 51 24888
spec 24774 1 24889
mp 24740 24890 5299
mp 987 24891 3068
mp 455 24892 3068
mp 987 24893 3068
* 238 51
= 24895 1
= 24895 52
refl 24738
law 24898
subst 24897 55 1 22879 24899
subst 24896 52 1 20101 24900
mp 24739 24894 24901
mp 24737 3068 24902
intro 24903
gen 24904
mp 1030 19850 24905
intro 24906
dne 24907
gen 24908
mp 1313 24710 24909
intro 24910
spec 181 375 3068
imp 4012 10510
imp 8127 24913
= 6600 17
imp 24915 89
all 24916
imp 24917 89
= 6600 5
imp 24919 89
all 24920
imp 24921 89
imp 108 24922
imp 24918 24923
all 24924
spec 125 376 3068
spec 24925 234 24926
spec 24914 375 24927
mp 1101 24928 3068
mp 1108 24929 23500
mp 20045 24912 24930
intro 24931
dne 24932
intro 24933
mp 1103 3068 24934
imp 7562 3432
imp 24936 89
imp 24937 89
imp 2767 24938
imp 24939 89
imp 24940 89
imp 2603 24941
imp 24942 89
imp 24943 89
imp 18522 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
all 24953
imp 24954 89
spec 1208 112 3068
imp 18514 89
imp 8179 24957
imp 24958 89
imp 24959 89
imp 1538 24960
imp 24961 89
imp 24962 89
imp 7625 24963
imp 24964 89
imp 24965 89
imp 18513 24966
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
all 24972
imp 24973 89
spec 24953 17 3068
imp 18506 89
imp 7461 24976
imp 24977 89
imp 24978 89
imp 1070 24979
imp 24980 89
imp 24981 89
imp 7538 24982
imp 24983 89
imp 24984 89
imp 18504 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
spec 24972 5 3068
spec 24988 1 3068
mp 1034 3068 3068
mp 1070 3068 3068
mp 1094 3068 3068
mp 1096 23800 3068
intro 24996
mp 1617 24995 24997
intro 24998
mp 1734 24994 24999
intro 25000
mp 1737 24993 25001
intro 25002
mp 1740 24992 25003
intro 25004
mp 24990 24991 25005
intro 25006
mp 24974 24975 25007
intro 25008
mp 24955 24956 25009
intro 25010
intro 25011
mp 1211 24935 25012
intro 25013
intro 25014
intro 25015
intro 25016
intro 25017
intro 25018
gen 25019
gen 25020
gen 25021
gen 25022
gen 25023
gen 25024
gen 25025
mp 1226 24911 25026
intro 25027
imp 1368 89
all 25029
imp 25030 89
imp 1031 25031
all 25032
imp 1341 89
all 25034
imp 25035 89
ind 1031
spec 25034 51 3068
mp 455 25038 3068
intro 25039
mp 25036 25037 25040
imp 20371 89
all 25042
imp 25043 89
spec 25042 58 3068
s 12611
+ 25046 1
= 25047 20346
imp 25048 89
all 25049
imp 25050 89
+ 20351 12611
= 17 25052
imp 25053 89
all 25054
imp 25055 89
imp 25056 89
imp 25051 25057
imp 25058 89
imp 25059 89
imp 20344 25060
imp 25061 89
imp 25062 89
imp 252 25063
imp 25064 89
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
all 25069
imp 25070 89
imp 1402 25071
spec 1027 5 3068
spec 25072 1 25073
mp 987 25074 3068
mp 1025 25045 25075
intro 25076
mp 25044 3068 25077
intro 25078
gen 25079
mp 1030 3068 25080
intro 25081
dne 25082
intro 25083
gen 25084
mp 25033 25041 25085
mp 1032 25028 25086
intro 25087
* 296 127
s 25089
+ 25090 1
= 25091 20346
imp 25092 89
all 25093
imp 25094 89
+ 20351 25089
= 17 25096
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
imp 25095 25101
imp 25102 89
imp 25103 89
imp 20344 25104
imp 25105 89
imp 25106 89
imp 252 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
all 25113
imp 25114 89
* 376 234
s 25116
+ 25117 1
= 25118 23952
imp 25119 89
all 25120
imp 25121 89
+ 23957 25116
= 17 25123
imp 25124 89
all 25125
imp 25126 89
imp 25127 89
imp 25122 25128
imp 25129 89
imp 25130 89
imp 23950 25131
imp 25132 89
imp 25133 89
imp 252 25134
imp 25135 89
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
all 25140
imp 25141 89
= 7 604
imp 25143 89
all 25144
imp 25145 89
* 1 604
+ 25147 5
= 375 25148
imp 25149 89
all 25150
imp 25151 89
imp 25152 89
imp 25146 25153
imp 25154 89
imp 25155 272
imp 23947 25156
all 25157
all 25158
imp 25159 89
imp 25130 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 749 272
imp 24022 25168
all 25169
all 25170
imp 25171 89
imp 24040 25172
imp 25173 89
imp 25174 89
all 25175
imp 25176 89
imp 25177 89
all 25178
imp 25179 89
* 373 17
= 327 908
imp 25182 89
all 25183
imp 25184 89
imp 25185 89
imp 906 25186
imp 25187 89
imp 25188 272
imp 900 25189
all 25190
all 25191
imp 25192 89
imp 896 25193
imp 25194 89
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
all 25199
imp 25200 89
all 25201
all 25202
spec 931 5 3068
spec 25203 1 25204
spec 929 373 25205
spec 25180 25181 25206
* 338 375
s 25208
+ 25209 1
= 25210 24027
imp 25211 89
all 25212
imp 25213 89
+ 24032 25208
= 17 25215
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
imp 25214 25220
imp 25221 89
imp 25222 89
imp 24025 25223
imp 25224 89
imp 25225 89
imp 252 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
imp 25231 89
all 25232
imp 25233 89
* 299 337
s 25235
+ 25236 1
= 25237 5591
imp 25238 89
all 25239
imp 25240 89
+ 5596 25235
= 17 25242
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
imp 25241 25247
imp 25248 89
imp 25249 89
imp 5588 25250
imp 25251 89
imp 25252 89
imp 252 25253
imp 25254 89
imp 25255 89
all 25256
imp 25257 89
imp 25258 89
all 25259
imp 25260 89
= 112 245
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
imp 243 25266
imp 25267 89
= 234 284
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
imp 282 25273
imp 25274 89
imp 24159 25275
imp 24022 25276
all 25277
all 25278
= 112 25215
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
imp 25214 25284
imp 25285 89
imp 25286 89
imp 25279 25287
imp 25288 89
imp 25289 89
imp 25268 25290
imp 25291 89
imp 25292 89
all 25293
imp 25294 89
spec 25259 5 3068
spec 25293 1 3068
= 237 24597
imp 25298 89
all 25299
imp 25300 89
+ 24602 51
= 127 25302
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
imp 25301 25307
imp 25308 89
= 456 338
imp 25310 89
all 25311
imp 25312 89
s 11385
= 7 25314
imp 25315 89
all 25316
imp 25317 89
* 1 25314
+ 25319 5
= 234 25320
imp 25321 89
all 25322
imp 25323 89
imp 25324 89
imp 25318 25325
imp 25326 89
imp 25327 24594
imp 25313 25328
spec 25158 0 3068
spec 25329 51 25330
spec 460 234 3068
mp 10654 25331 25332
mp 25309 25333 3068
mp 252 3068 25334
= 5 337
imp 25336 89
* 276 234
s 25338
= 275 25339
imp 25340 89
all 25341
imp 25342 89
* 1 25339
+ 25344 273
= 375 25345
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
imp 25343 25350
imp 25351 89
= 5571 299
imp 25353 89
all 25354
imp 25355 89
= 5672 1043
imp 25357 89
all 25358
imp 25359 89
* 5671 375
s 25361
= 7 25362
imp 25363 89
all 25364
imp 25365 89
* 1 25362
+ 25367 5
= 337 25368
imp 25369 89
all 25370
imp 25371 89
imp 25372 89
imp 25366 25373
imp 25374 89
* 5671 127
s 25376
= 7 25377
imp 25378 89
all 25379
imp 25380 89
* 1 25377
+ 25382 5
= 234 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
imp 25381 25388
imp 25389 89
imp 25375 25390
imp 25360 25391
imp 915 25155
imp 5585 25393
all 25394
spec 25395 6 3068
spec 25392 58 25396
= 5672 6
imp 25398 89
all 25399
imp 25400 89
imp 5253 25401
spec 175 6 3068
spec 25402 337 25403
mp 369 25404 3068
mp 25356 25397 25405
* 373 375
s 25407
= 7 25408
imp 25409 89
all 25410
imp 25411 89
* 1 25408
+ 25413 5
= 337 25414
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
imp 25412 25419
imp 25420 89
= 24275 25362
imp 25422 89
all 25423
imp 25424 89
+ 25367 2312
= 337 25426
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
imp 25425 25431
imp 25432 89
imp 25421 25433
imp 11780 25434
* 276 337
s 25436
= 275 25437
imp 25438 89
all 25439
imp 25440 89
* 1 25437
+ 25442 273
= 298 25443
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
imp 25441 25448
imp 25449 89
imp 915 25450
imp 257 25451
all 25452
spec 25453 5 3068
spec 25435 1 25454
mp 369 25455 3068
all 25395
imp 1917 948
all 25458
all 25459
= 374 1043
imp 25461 89
all 25462
imp 25463 89
imp 842 25421
imp 25464 25465
imp 25460 25466
* 168 327
s 25468
= 7 25469
imp 25470 89
all 25471
imp 25472 89
* 1 25469
+ 25474 5
= 253 25475
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
imp 25473 25480
imp 25481 89
imp 25482 915
imp 1583 25483
all 25484
all 25485
imp 25155 915
imp 5585 25487
imp 25486 25488
all 25489
* 168 253
s 25491
= 7 25492
imp 25493 89
all 25494
imp 25495 89
* 1 25492
+ 25497 5
= 1035 25498
imp 25499 89
all 25500
imp 25501 89
imp 25502 89
imp 25496 25503
imp 25504 89
imp 25505 947
imp 734 25506
all 25507
all 25508
imp 749 947
imp 955 25510
imp 25509 25511
all 25512
all 25513
* 168 1035
s 25515
= 7 25516
imp 25517 89
all 25518
imp 25519 89
* 1 25516
+ 25521 5
= 1156 25522
imp 25523 89
all 25524
imp 25525 89
imp 25526 89
imp 25520 25527
imp 25528 89
= 253 742
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
imp 740 25534
imp 25535 89
imp 25529 25536
imp 734 25537
all 25538
all 25539
= 298 861
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
imp 859 25545
imp 25546 89
imp 25547 25482
imp 955 25548
imp 25540 25549
all 25550
all 25551
all 25552
* 168 1156
s 25554
= 7 25555
imp 25556 89
all 25557
imp 25558 89
* 1 25555
+ 25560 5
= 1119 25561
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
imp 25559 25566
imp 25567 89
imp 25568 749
imp 734 25569
all 25570
all 25571
imp 962 25505
imp 955 25573
imp 25572 25574
all 25575
all 25576
all 25577
all 25578
= 1148 940
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
imp 938 25584
imp 25585 89
imp 25586 749
imp 734 25587
all 25588
all 25589
= 1156 742
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 740 25595
imp 25596 89
imp 962 25597
imp 955 25598
imp 25590 25599
all 25600
all 25601
all 25602
all 25603
all 25604
spec 971 234 3068
spec 25605 127 25606
spec 25579 112 25607
spec 25553 17 25608
spec 25514 338 25609
spec 25490 5 25610
spec 25467 1 25611
mp 25457 25612 3068
mp 23947 25613 3068
mp 272 25614 3068
mp 25155 25456 25615
mp 25352 25406 25616
intro 25617
imp 2465 5253
imp 121 25619
spec 210 5 3068
spec 25620 337 25621
spec 18249 337 18250
mp 23947 25623 3068
mp 7226 25622 25624
mp 25337 25625 3068
mp 369 25618 25626
mp 291 3068 25627
intro 25628
* 6 17
s 25630
+ 25631 1
s 6
* 25633 127
s 25634
= 25632 25635
imp 25636 89
all 25637
imp 25638 89
* 1 25635
+ 25640 25630
= 234 25641
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
imp 25639 25646
imp 25647 89
subst 2424 5 337 3068 5086
+ 1045 1
* 1921 127
s 25651
= 25650 25652
imp 25653 89
all 25654
imp 25655 89
* 1 25652
+ 25657 1044
= 234 25658
imp 25659 89
all 25660
imp 25661 89
imp 25662 89
imp 25656 25663
imp 25664 89
= 7 20522
imp 25666 89
all 25667
imp 25668 89
* 1 20522
+ 25670 5
= 127 25671
imp 25672 89
all 25673
imp 25674 89
imp 25675 89
imp 25669 25676
imp 25677 89
= 1097 20522
imp 25679 89
all 25680
imp 25681 89
+ 25670 337
= 127 25683
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
imp 25682 25688
imp 25689 89
= 6496 20548
imp 25691 89
all 25692
imp 25693 89
* 1 20548
+ 25695 298
= 234 25696
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 25694 25701
imp 25702 89
= 7 20548
imp 25704 89
all 25705
imp 25706 89
+ 25695 5
= 234 25708
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
imp 25707 25713
imp 25714 89
imp 25715 12067
imp 25703 25716
= 169 13756
imp 25718 89
all 25719
imp 25720 89
* 1 13756
+ 25722 17
= 375 25723
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
imp 25721 25728
imp 25729 89
= 7 13756
imp 25731 89
all 25732
imp 25733 89
+ 25722 5
= 375 25735
imp 25736 89
all 25737
imp 25738 89
imp 25739 89
imp 25734 25740
imp 25741 89
imp 25742 104
imp 25730 25743
all 25744
= 169 25408
imp 25746 89
all 25747
imp 25748 89
+ 25413 17
= 337 25750
imp 25751 89
all 25752
imp 25753 89
imp 25754 89
imp 25749 25755
imp 25756 89
imp 25421 104
imp 25757 25758
all 25759
all 25760
= 298 685
imp 25762 89
all 25763
imp 25764 89
imp 25765 89
imp 683 25766
imp 25767 89
= 298 835
imp 25769 89
all 25770
imp 25771 89
imp 25772 89
imp 834 25773
imp 25774 89
imp 25775 104
imp 25768 25776
all 25777
all 25778
all 25779
spec 848 112 3068
spec 25780 17 25781
spec 25761 337 25782
spec 25745 375 25783
spec 25717 1 25784
* 299 234
s 25786
= 1097 25787
imp 25788 89
all 25789
imp 25790 89
* 1 25787
+ 25792 337
= 375 25793
imp 25794 89
all 25795
imp 25796 89
imp 25797 89
imp 25791 25798
imp 25799 89
= 6496 299
imp 25801 89
all 25802
imp 25803 89
= 6600 1043
imp 25805 89
all 25806
imp 25807 89
* 1043 375
s 25809
= 7 25810
imp 25811 89
all 25812
imp 25813 89
* 1 25810
+ 25815 5
= 337 25816
imp 25817 89
all 25818
imp 25819 89
imp 25820 89
imp 25814 25821
imp 25822 89
imp 25823 25715
imp 25808 25824
spec 25395 337 3068
spec 25825 375 25826
spec 92 338 3068
mp 25804 25827 25828
mp 25800 25829 3068
mp 25690 25785 25830
= 169 648
imp 25832 89
all 25833
imp 25834 89
* 1 648
+ 25836 17
= 234 25837
imp 25838 89
all 25839
imp 25840 89
imp 25841 89
imp 25835 25842
imp 25843 89
subst 25844 5 337 3068 3068
mp 25678 25831 25845
subst 25665 375 1 25846 3068
subst 25648 337 5 25649 25847
mp 291 3068 25848
intro 25849
mp 25337 25629 25850
intro 25851
dne 25852
intro 25853
intro 25854
gen 25855
gen 25856
mp 23950 3068 25857
mp 25130 25858 3068
intro 25859
mp 25133 25335 25860
intro 25861
mp 25136 25297 25862
intro 25863
mp 25295 25296 25864
intro 25865
intro 25866
mp 25159 3068 3068
intro 25868
intro 25869
mp 25161 3068 25870
intro 25871
dne 25872
mp 25159 25867 25873
intro 25874
mp 25130 3068 3068
intro 25876
intro 25877
mp 25161 3068 25878
intro 25879
dne 25880
mp 25130 25875 25881
intro 25882
mp 25162 25883 3068
mp 25261 3068 25884
intro 25885
gen 25886
mp 25164 3068 25887
intro 25888
dne 25889
mp 25234 3068 25890
intro 25891
gen 25892
mp 25167 25207 25893
intro 25894
dne 25895
intro 25896
mp 896 3068 3068
intro 25898
intro 25899
mp 977 3068 25900
intro 25901
dne 25902
mp 896 25897 25903
intro 25904
mp 975 3068 3068
intro 25906
intro 25907
mp 977 3068 25908
intro 25909
dne 25910
mp 975 25905 25911
intro 25912
mp 978 3068 3068
intro 25914
intro 25915
mp 980 3068 25916
intro 25917
dne 25918
mp 978 25913 25919
intro 25920
mp 980 3068 24545
intro 25922
dne 25923
mp 252 25921 25924
intro 25925
mp 981 25926 3068
mp 25142 3068 25927
intro 25928
gen 25929
mp 983 3068 25930
intro 25931
dne 25932
mp 25115 3068 25933
intro 25934
gen 25935
mp 986 3068 25936
intro 25937
dne 25938
intro 25939
gen 25940
gen 25941
mp 1028 25088 25942
intro 25943
* 373 337
s 25945
= 7 25946
imp 25947 89
all 25948
imp 25949 89
* 1 25946
+ 25951 5
= 298 25952
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
imp 25950 25957
imp 25958 89
imp 25959 89
all 25960
imp 947 89
all 25962
imp 25963 89
= 253 265
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
imp 263 25969
imp 25970 89
imp 25971 89
all 25972
imp 25973 89
all 25974
spec 559 375 3068
spec 25975 234 25976
spec 25964 5 25977
= 169 25946
imp 25979 89
all 25980
imp 25981 89
+ 25951 17
= 298 25983
imp 25984 89
all 25985
imp 25986 89
imp 25987 89
imp 25982 25988
imp 25989 89
* 335 298
s 25991
= 7 25992
imp 25993 89
all 25994
imp 25995 89
* 1 25992
+ 25997 5
= 327 25998
imp 25999 89
all 26000
imp 26001 89
imp 26002 89
imp 25996 26003
imp 26004 89
* 335 375
s 26006
= 169 26007
imp 26008 89
all 26009
imp 26010 89
* 1 26007
+ 26012 17
= 337 26013
imp 26014 89
all 26015
imp 26016 89
imp 26017 89
imp 26011 26018
imp 26019 89
= 7 26007
imp 26021 89
all 26022
imp 26023 89
+ 26012 5
= 337 26025
imp 26026 89
all 26027
imp 26028 89
imp 26029 89
imp 26024 26030
imp 26031 89
imp 26032 104
imp 26020 26033
* 296 337
s 26035
= 169 26036
imp 26037 89
all 26038
imp 26039 89
* 1 26036
+ 26041 17
= 298 26042
imp 26043 89
all 26044
imp 26045 89
imp 26046 89
imp 26040 26047
imp 26048 89
= 7 26036
imp 26050 89
all 26051
imp 26052 89
+ 26041 5
= 298 26054
imp 26055 89
all 26056
imp 26057 89
imp 26058 89
imp 26053 26059
imp 26060 89
imp 26061 104
imp 26049 26062
all 26063
* 373 298
s 26065
= 169 26066
imp 26067 89
all 26068
imp 26069 89
* 1 26066
+ 26071 17
= 327 26072
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
imp 26070 26077
imp 26078 89
= 7 26066
imp 26080 89
all 26081
imp 26082 89
+ 26071 5
= 327 26084
imp 26085 89
all 26086
imp 26087 89
imp 26088 89
imp 26083 26089
imp 26090 89
imp 26091 104
imp 26079 26092
all 26093
all 26094
= 253 685
imp 26096 89
all 26097
imp 26098 89
imp 26099 89
imp 683 26100
imp 26101 89
= 253 835
imp 26103 89
all 26104
imp 26105 89
imp 26106 89
imp 834 26107
imp 26108 89
imp 26109 104
imp 26102 26110
all 26111
all 26112
all 26113
spec 848 234 3068
spec 26114 127 26115
spec 26095 17 26116
spec 26064 1 26117
spec 26034 5 26118
imp 26005 26032
imp 1577 26120
imp 900 25483
all 26122
spec 26123 17 3068
spec 26121 1 26124
mp 1911 26125 3068
mp 25959 26126 3068
mp 24274 26119 26127
mp 24438 26128 3068
subst 26005 1 5 26129 3068
mp 25990 3068 26130
intro 26131
gen 26132
mp 25961 25978 26133
intro 26134
dne 26135
intro 26136
intro 26137
intro 26138
gen 26139
gen 26140
gen 26141
gen 26142
gen 26143
gen 26144
gen 26145
mp 972 25944 26146
intro 26147
imp 587 508
imp 469 26149
all 26150
= 2563 5
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
imp 26151 26156
imp 26157 89
imp 26158 89
imp 469 26159
imp 26160 89
imp 26161 89
all 26162
= 9615 5
imp 26164 89
all 26165
imp 26166 89
imp 26167 89
imp 511 26168
imp 26169 89
imp 26170 89
imp 469 26171
imp 26172 89
imp 26173 89
all 26174
imp 26175 89
spec 521 113 3068
spec 26176 5 26177
imp 947 272
imp 1372 26179
all 26180
all 26181
imp 26182 89
imp 1425 26183
imp 26184 89
imp 26185 89
all 26186
imp 26187 89
imp 26188 89
all 26189
imp 26190 89
imp 915 868
imp 900 26192
all 26193
all 26194
imp 26195 89
all 26196
imp 6298 508
imp 469 26198
all 26199
imp 947 868
imp 1372 26201
all 26202
all 26203
imp 26204 89
all 26205
imp 26206 89
imp 5854 26207
imp 26200 26208
imp 469 26209
imp 25482 868
imp 734 26211
all 26212
all 26213
imp 26214 89
all 26215
imp 26216 89
imp 4012 26217
imp 511 26218
imp 469 26219
all 26220
= 1035 742
imp 26222 89
all 26223
imp 26224 89
imp 26225 89
imp 740 26226
imp 26227 89
imp 26228 868
imp 734 26229
all 26230
all 26231
imp 26232 89
all 26233
imp 26234 89
imp 4022 26235
imp 511 26236
imp 469 26237
all 26238
all 26239
spec 881 127 3068
spec 26240 112 26241
spec 26221 17 26242
spec 26210 1 26243
mp 469 26244 3068
mp 26151 26245 3068
= 2372 2146
imp 26247 89
all 26248
imp 26249 89
= 1104 1771
imp 26251 89
all 26252
imp 26253 89
imp 26167 5854
imp 26254 26255
spec 11197 5360 11199
spec 26256 1 26257
= 5360 5360
spec 26248 5 3068
refl 5360
law 26261
mp 26259 26260 26262
intro 26263
mp 26250 26258 26264
mp 26155 26265 3068
mp 5561 26246 26266
imp 25482 272
imp 369 26268
all 26269
all 26270
imp 26271 89
imp 19903 26272
imp 26273 89
imp 26274 89
all 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
= 336 25046
imp 26281 89
all 26282
imp 26283 89
* 1 25046
+ 26285 127
= 5 26286
imp 26287 89
all 26288
imp 26289 89
imp 26290 89
imp 26284 26291
imp 26292 89
= 127 25148
imp 26294 89
all 26295
imp 26296 89
imp 26297 89
imp 25146 26298
imp 26299 89
= 112 25148
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
imp 25146 26305
imp 26306 89
imp 26300 26307
imp 1372 26308
all 26309
all 26310
imp 26311 89
imp 26293 26312
imp 26313 89
imp 26314 89
all 26315
imp 6298 639
imp 469 26317
all 26318
imp 9575 720
imp 469 26320
all 26321
s 13208
= 169 26323
imp 26324 89
all 26325
imp 26326 89
* 1 26323
+ 26328 17
= 5 26329
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
imp 26327 26334
imp 26335 89
= 234 742
imp 26337 89
all 26338
imp 26339 89
imp 26340 89
imp 740 26341
imp 26342 89
imp 26343 756
imp 369 26344
all 26345
all 26346
imp 26347 89
imp 26336 26348
imp 26349 89
imp 26350 89
all 26351
imp 26352 89
imp 504 26353
imp 26322 26354
imp 716 26355
imp 504 591
imp 469 26357
all 26358
= 5 24431
imp 26360 89
all 26361
imp 26362 89
imp 26363 89
imp 24430 26364
imp 26365 89
= 375 908
imp 26367 89
all 26368
imp 26369 89
imp 26370 89
imp 906 26371
imp 26372 89
= 112 908
imp 26374 89
all 26375
imp 26376 89
imp 26377 89
imp 906 26378
imp 26379 89
imp 26373 26380
imp 734 26381
all 26382
all 26383
imp 26384 89
imp 26366 26385
imp 26386 89
imp 26387 89
all 26388
imp 26389 89
imp 587 26390
imp 26359 26391
imp 583 26392
all 26393
spec 772 1 3068
spec 771 5 26395
spec 26394 112 26396
spec 26356 17 26397
mp 465 26398 3068
mp 26319 26399 3068
= 9615 17
imp 26401 89
all 26402
imp 26403 89
= 113 1771
imp 26405 89
all 26406
imp 26407 89
= 128 9699
imp 26409 89
all 26410
imp 26411 89
imp 9803 853
imp 26412 26413
all 9692
spec 125 17 3068
spec 26415 2146 26416
spec 26414 5 26417
= 9825 2146
spec 26406 234 3068
spec 6867 234 6868
mp 26419 26420 26421
intro 26422
mp 26408 26418 26423
mp 26404 26424 3068
mp 117 26400 26425
= 2568 340
imp 26427 89
all 26428
imp 26429 89
+ 345 375
= 17 26431
imp 26432 89
all 26433
imp 26434 89
imp 26435 89
imp 26430 26436
imp 26437 89
imp 25505 272
imp 331 26439
all 26440
all 26441
imp 26442 89
imp 26438 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 26448 89
all 26449
imp 26450 89
spec 26449 1 3068
imp 947 26307
imp 1372 26453
all 26454
all 26455
imp 26456 89
imp 26293 26457
imp 26458 89
spec 26275 17 3068
mp 26293 3068 3068
= 234 25414
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
imp 25412 26466
imp 26467 89
= 127 25414
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
imp 25412 26473
imp 26474 89
imp 26468 26475
imp 11753 26476
= 234 908
imp 26478 89
all 26479
imp 26480 89
imp 26481 89
imp 906 26482
imp 26483 89
imp 26373 26484
imp 331 26485
all 26486
spec 26487 5 3068
spec 26477 1 26488
mp 1372 26489 3068
* 373 327
s 26491
= 7 26492
imp 26493 89
all 26494
imp 26495 89
* 1 26492
+ 26497 5
= 253 26498
imp 26499 89
all 26500
imp 26501 89
imp 26502 89
imp 26496 26503
imp 26504 89
imp 26505 26468
imp 11753 26506
imp 25505 26373
imp 331 26508
all 26509
spec 26510 5 3068
spec 26507 1 26511
mp 1372 26512 3068
mp 947 26513 3068
mp 26300 26490 26514
intro 26515
intro 26516
gen 26517
gen 26518
mp 26456 26461 26519
intro 26520
mp 26459 26460 26521
intro 26522
mp 26277 26452 26523
intro 26524
intro 26525
mp 26311 3068 3068
intro 26527
intro 26528
mp 26313 3068 26529
intro 26530
dne 26531
mp 26311 26526 26532
intro 26533
intro 26461
intro 26535
mp 26313 3068 26536
intro 26537
dne 26538
mp 26293 26534 26539
intro 26540
mp 26314 26541 3068
mp 26451 3068 26542
intro 26543
gen 26544
mp 26316 26426 26545
intro 26546
dne 26547
mp 26280 3068 26548
intro 26549
gen 26550
mp 26197 26267 26551
intro 26552
dne 26553
intro 26554
mp 26155 3068 3068
intro 26556
intro 26557
mp 26157 3068 26558
intro 26559
dne 26560
mp 26155 26555 26561
intro 26562
mp 26151 3068 3068
intro 26564
intro 26565
mp 26157 3068 26566
intro 26567
dne 26568
mp 26151 26563 26569
intro 26570
mp 26158 3068 3068
intro 26572
intro 26573
mp 26160 3068 26574
intro 26575
dne 26576
mp 26158 26571 26577
intro 26578
mp 469 3068 3068
intro 26580
intro 26581
mp 26160 3068 26582
intro 26583
dne 26584
mp 469 26579 26585
intro 26586
mp 26161 26587 3068
mp 26191 3068 26588
intro 26589
gen 26590
mp 26163 26178 26591
intro 26592
dne 26593
gen 26594
gen 26595
gen 26596
gen 26597
mp 932 26148 26598
intro 26599
imp 915 26307
imp 5468 26601
all 26602
all 26603
imp 26604 89
all 26605
imp 26606 89
imp 504 26607
all 26608
spec 26608 5 3068
mp 5353 26610 5381
intro 26611
= 169 335
imp 26613 89
all 26614
imp 26615 89
imp 26616 26601
all 26617
all 26618
imp 26619 89
all 26620
imp 26621 89
imp 646 26622
imp 26608 26623
all 26624
imp 440 869
all 26626
all 26627
imp 26628 89
all 26629
imp 26630 89
imp 24715 26631
ind 26608
= 0 265
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
imp 263 26638
imp 26639 89
imp 25155 26640
imp 440 26641
all 26642
all 26643
spec 26629 0 3068
spec 181 5 3068
imp 97 5253
imp 24746 26647
spec 5262 0 5265
spec 26648 5 26649
mp 440 26650 3068
spec 97 5 3068
mp 24715 26651 26652
mp 19854 26646 26653
intro 26654
dne 26655
intro 26656
intro 26657
gen 26658
gen 26659
mp 26644 26645 26660
intro 26661
intro 26662
mp 26632 26633 26663
mp 504 3068 3068
= 169 296
imp 26666 89
all 26667
imp 26668 89
imp 947 756
imp 26669 26670
all 26671
all 26672
imp 26673 89
all 26674
imp 26675 89
imp 25421 89
all 26677
imp 915 89
all 26679
imp 26680 89
= 327 265
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
imp 263 26686
imp 26687 89
imp 26688 89
all 26689
imp 26690 89
all 26691
spec 559 234 3068
spec 26692 127 26693
spec 26681 5 26694
imp 25482 26380
imp 991 26696
all 26697
all 26698
imp 26699 89
all 26700
imp 26701 89
* 335 234
s 26703
= 169 26704
imp 26705 89
all 26706
imp 26707 89
* 1 26704
+ 26709 17
= 5 26710
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
imp 26708 26715
imp 26716 89
imp 26484 26380
imp 900 26718
all 26719
all 26720
imp 26721 89
imp 26717 26722
imp 26723 89
imp 26724 89
all 26725
= 59 375
imp 26727 89
all 26728
imp 26729 89
imp 6298 26730
imp 469 26731
all 26732
* 296 375
s 26734
= 169 26735
imp 26736 89
all 26737
imp 26738 89
* 1 26735
+ 26740 17
= 5 26741
imp 26742 89
all 26743
imp 26744 89
imp 26745 89
imp 26739 26746
imp 26747 89
= 375 940
imp 26749 89
all 26750
imp 26751 89
imp 26752 89
imp 938 26753
imp 26754 89
= 112 940
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
imp 938 26760
imp 26761 89
imp 26755 26762
imp 1372 26763
all 26764
all 26765
imp 26766 89
imp 26748 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
imp 6298 26772
imp 26733 26773
imp 5641 26774
= 59 337
imp 26776 89
all 26777
imp 26778 89
imp 504 26779
imp 469 26780
all 26781
= 5 25983
imp 26783 89
all 26784
imp 26785 89
imp 26786 89
imp 25982 26787
imp 26788 89
= 337 25475
imp 26790 89
all 26791
imp 26792 89
imp 26793 89
imp 25473 26794
imp 26795 89
= 112 25475
imp 26797 89
all 26798
imp 26799 89
imp 26800 89
imp 25473 26801
imp 26802 89
imp 26796 26803
imp 734 26804
all 26805
all 26806
imp 26807 89
imp 26789 26808
imp 26809 89
imp 26810 89
all 26811
imp 26812 89
imp 9575 26813
imp 26782 26814
imp 3463 26815
all 26816
= 298 742
imp 26818 89
all 26819
imp 26820 89
imp 26821 89
imp 740 26822
imp 26823 89
imp 26824 756
imp 734 26825
all 26826
all 26827
imp 26828 89
imp 730 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 504 26834
imp 723 26835
imp 716 26836
all 26837
all 26838
spec 772 5 3068
spec 26839 112 26840
spec 26817 17 26841
spec 26775 1 26842
mp 583 26843 3068
imp 9253 26730
imp 469 26845
spec 26846 1 3068
mp 469 26847 3068
imp 5561 108
imp 18861 26849
spec 125 1 3068
spec 124 112 26851
spec 26850 234 26852
mp 587 26853 3068
mp 6378 26854 3068
mp 9575 26848 26855
intro 26856
intro 26857
gen 26858
mp 594 26844 26859
imp 4022 108
imp 7226 26861
spec 124 375 26851
spec 26862 112 26863
* 335 337
s 26865
= 7 26866
imp 26867 89
all 26868
imp 26869 89
* 1 26866
+ 26871 5
= 298 26872
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
imp 26870 26877
imp 26878 89
imp 26879 10515
= 8 327
imp 26881 89
all 26882
imp 26883 89
imp 947 26884
all 26885
= 8 253
imp 26887 89
all 26888
imp 26889 89
imp 25971 26890
all 26891
all 26892
spec 777 375 3068
spec 26893 234 26894
spec 26886 17 26895
spec 26880 1 26896
mp 25421 26897 3068
mp 9253 26864 26898
mp 7320 26899 3068
mp 587 26860 26900
imp 25505 26762
imp 20341 26902
all 26903
all 26904
imp 26905 89
all 26906
imp 26907 89
spec 26906 1 3068
= 5 234
imp 26910 89
= 375 26084
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
imp 26083 26916
imp 26917 89
= 127 26084
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 26083 26923
imp 26924 89
imp 26918 26925
imp 17326 26926
= 234 25475
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
imp 25473 26932
imp 26933 89
imp 26796 26934
imp 369 26935
all 26936
spec 26937 5 3068
spec 26927 1 26938
mp 900 26939 3068
* 373 253
s 26941
= 7 26942
imp 26943 89
all 26944
imp 26945 89
* 1 26942
+ 26947 5
= 1035 26948
imp 26949 89
all 26950
imp 26951 89
imp 26952 89
imp 26946 26953
imp 26954 89
imp 26955 26918
imp 17326 26956
imp 25529 26796
imp 369 26958
all 26959
spec 26960 5 3068
spec 26957 1 26961
mp 900 26962 3068
mp 25482 26963 3068
mp 26484 26940 26964
intro 26965
spec 25620 234 25621
mp 991 18251 3068
mp 6344 26967 26968
mp 26911 26969 3068
mp 900 26966 26970
mp 26380 3068 26971
intro 26972
* 6 298
s 26974
= 169 26975
imp 26976 89
all 26977
imp 26978 89
* 1 26975
+ 26980 17
= 127 26981
imp 26982 89
all 26983
imp 26984 89
imp 26985 89
imp 26979 26986
imp 26987 89
subst 2424 5 234 3068 5086
* 376 327
s 26990
= 7 26991
imp 26992 89
all 26993
imp 26994 89
* 1 26991
+ 26996 5
= 253 26997
imp 26998 89
all 26999
imp 27000 89
imp 27001 89
imp 26995 27002
imp 27003 89
* 338 298
s 27005
= 7 27006
imp 27007 89
all 27008
imp 27009 89
* 1 27006
+ 27011 5
= 127 27012
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 27010 27017
imp 27018 89
= 336 26991
imp 27020 89
all 27021
imp 27022 89
+ 26996 127
= 253 27024
imp 27025 89
all 27026
imp 27027 89
imp 27028 89
imp 27023 27029
imp 27030 89
* 338 253
s 27032
= 297 27033
imp 27034 89
all 27035
imp 27036 89
* 1 27033
+ 27038 234
= 1035 27039
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
imp 27037 27044
imp 27045 89
= 7 27033
imp 27047 89
all 27048
imp 27049 89
+ 27038 5
= 1035 27051
imp 27052 89
all 27053
imp 27054 89
imp 27055 89
imp 27050 27056
imp 27057 89
imp 27058 8498
imp 27046 27059
* 299 1035
s 27061
= 169 27062
imp 27063 89
all 27064
imp 27065 89
* 1 27062
+ 27067 17
= 1156 27068
imp 27069 89
all 27070
imp 27071 89
imp 27072 89
imp 27066 27073
imp 27074 89
= 7 27062
imp 27076 89
all 27077
imp 27078 89
+ 27067 5
= 1156 27080
imp 27081 89
all 27082
imp 27083 89
imp 27084 89
imp 27079 27085
imp 27086 89
imp 27087 104
imp 27075 27088
all 27089
* 373 1156
s 27091
= 169 27092
imp 27093 89
all 27094
imp 27095 89
* 1 27092
+ 27097 17
= 1119 27098
imp 27099 89
all 27100
imp 27101 89
imp 27102 89
imp 27096 27103
imp 27104 89
= 7 27092
imp 27106 89
all 27107
imp 27108 89
+ 27097 5
= 1119 27110
imp 27111 89
all 27112
imp 27113 89
imp 27114 89
imp 27109 27115
imp 27116 89
imp 27117 104
imp 27105 27118
all 27119
all 27120
= 1148 685
imp 27122 89
all 27123
imp 27124 89
imp 27125 89
imp 683 27126
imp 27127 89
= 1148 835
imp 27129 89
all 27130
imp 27131 89
imp 27132 89
imp 834 27133
imp 27134 89
imp 27135 104
imp 27128 27136
all 27137
all 27138
all 27139
spec 848 327 3068
spec 27140 298 27141
spec 27121 234 27142
spec 27090 112 27143
spec 27060 1 27144
mp 27031 27145 3068
mp 27004 27146 3068
subst 27019 112 1 27147 3068
intro 27148
* 6 253
s 27150
= 169 27151
imp 27152 89
all 27153
imp 27154 89
* 1 27151
+ 27156 17
= 1035 27157
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
imp 27155 27162
imp 27163 89
subst 11570 234 5 26989 4035
subst 27164 5 234 27165 3068
mp 27004 27149 27166
subst 26988 234 5 26989 27167
mp 26380 3068 27168
intro 27169
mp 26911 26973 27170
intro 27171
dne 27172
intro 27173
intro 27174
gen 27175
gen 27176
mp 26699 26909 27177
intro 27178
intro 27179
mp 26721 3068 3068
intro 27181
intro 27182
mp 26723 3068 27183
intro 27184
dne 27185
mp 26721 27180 27186
intro 27187
mp 26717 3068 3068
intro 27189
intro 27190
mp 26723 3068 27191
intro 27192
dne 27193
mp 26717 27188 27194
intro 27195
mp 26724 27196 3068
mp 26908 3068 27197
intro 27198
gen 27199
mp 26726 26901 27200
intro 27201
dne 27202
mp 26702 3068 27203
intro 27204
gen 27205
mp 26678 26695 27206
intro 27207
dne 27208
mp 26676 3068 27209
intro 27210
gen 27211
mp 26606 26665 27212
intro 27213
dne 27214
intro 27215
imp 186 108
imp 5447 27217
spec 124 193 26851
spec 27218 17 27219
spec 102 1 3068
mp 102 27220 27221
mp 646 27222 3068
mp 504 27216 27223
intro 27224
intro 27225
gen 27226
mp 26625 26664 27227
mp 26609 26612 27228
intro 27229
intro 27230
intro 27231
gen 27232
gen 27233
gen 27234
gen 27235
mp 882 26600 27236
intro 27237
+ 693 5
= 27239 234
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
imp 834 27244
imp 27245 89
+ 693 17
= 27247 234
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
imp 683 27252
imp 27253 89
= 374 26704
imp 27255 89
all 27256
imp 27257 89
* 26704 1
+ 27259 112
= 27260 375
imp 27261 89
all 27262
imp 27263 89
imp 27264 89
imp 27258 27265
imp 27266 89
= 7 26704
imp 27268 89
all 27269
imp 27270 89
+ 27259 5
= 27272 375
imp 27273 89
all 27274
imp 27275 89
imp 27276 89
imp 27271 27277
imp 27278 89
imp 27279 2464
imp 27267 27280
* 26735 1
+ 27282 17
= 27283 337
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
imp 26739 27288
imp 27289 89
= 7 26735
imp 27291 89
all 27292
imp 27293 89
+ 27282 5
= 27295 337
imp 27296 89
all 27297
imp 27298 89
imp 27299 89
imp 27294 27300
imp 27301 89
imp 27302 104
imp 27290 27303
all 27304
= 805 298
imp 27306 89
all 27307
imp 27308 89
imp 27309 89
imp 804 27310
imp 27311 89
= 528 298
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 526 27317
imp 27318 89
imp 27319 104
imp 27312 27320
all 27321
all 27322
spec 824 127 3068
spec 27323 258 27324
spec 27305 5 27325
spec 27281 1 27326
+ 26709 5
= 375 27328
imp 27329 89
all 27330
imp 27331 89
imp 27332 89
imp 27271 27333
imp 27334 89
imp 27335 27279
* 736 1
+ 27337 5
= 27338 337
imp 27339 89
all 27340
imp 27341 89
imp 27342 89
imp 740 27343
imp 27344 89
imp 749 27345
all 27346
= 298 265
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
imp 263 27352
imp 27353 89
= 542 298
imp 27355 89
all 27356
imp 27357 89
imp 27358 89
imp 263 27359
imp 27360 89
imp 27354 27361
all 27362
all 27363
spec 829 127 3068
spec 27364 112 27365
spec 27347 17 27366
spec 27336 5 27367
mp 692 27368 3068
mp 27254 27327 27369
spec 27336 1 27367
mp 842 27371 3068
mp 27246 27370 27372
intro 27373
intro 27374
gen 27375
gen 27376
gen 27377
gen 27378
gen 27379
mp 849 27238 27380
intro 27381
mp 263 3068 3068
intro 27383
intro 27384
mp 271 3068 27385
intro 27386
dne 27387
mp 263 3068 27388
mp 269 3068 3068
intro 27390
intro 27391
mp 271 3068 27392
intro 27393
dne 27394
spec 27249 1 3068
* 651 5
+ 27397 17
= 27398 1
subst 11541 127 265 3068 12070
= 27398 42
= 693 684
spec 66 259 3068
spec 27402 1 27403
refl 542
law 27405
subst 27401 541 264 27404 27406
subst 27399 265 127 27400 27407
mp 543 27396 27408
intro 27409
mp 27251 3068 27410
intro 27411
gen 27412
mp 268 27395 27413
intro 27414
dne 27415
mp 546 27389 27416
intro 27417
intro 27418
gen 27419
gen 27420
gen 27421
gen 27422
mp 830 27382 27423
intro 27424
imp 791 89
all 27426
+ 786 17
= 787 27428
= 11170 6866
imp 27430 20117
spec 12062 17 12063
spec 27431 786 27432
+ 21132 127
= 27434 1
+ 20518 112
+ 21132 112
= 27436 27437
imp 504 2464
imp 121 27439
spec 214 5 3068
spec 27440 1 27441
= 374 296
imp 27443 89
all 27444
imp 27445 89
+ 1376 112
= 27447 375
+ 20518 127
= 27449 375
imp 27450 204
imp 27448 27451
imp 19085 27452
+ 377 127
= 27454 337
+ 21487 234
= 27456 337
imp 27457 204
imp 27455 27458
imp 19174 27459
all 27460
= 2568 299
imp 27462 89
all 27463
imp 27464 89
+ 339 234
= 27466 298
+ 21353 17
= 27468 298
imp 27469 204
imp 27467 27470
imp 27465 27471
all 27472
all 27473
+ 300 112
= 27475 327
* 299 1
+ 27477 17
= 27478 327
imp 27479 204
imp 27476 27480
imp 19455 27481
all 27482
all 27483
all 27484
all 11993
spec 799 234 3068
spec 27486 127 27487
spec 27485 17 27488
spec 27474 112 27489
spec 27461 1 27490
spec 27453 5 27491
mp 27446 27492 3068
mp 791 27493 3068
mp 788 27494 3068
mp 108 27442 27495
= 27434 375
= 27436 375
imp 27498 504
imp 27497 27499
imp 12677 27500
+ 377 234
= 27502 337
+ 21487 127
= 27504 337
imp 27505 204
imp 27503 27506
imp 12741 27507
all 27508
+ 339 375
= 27510 298
imp 27511 27470
imp 19384 27512
all 27513
all 27514
spec 27485 112 27488
spec 27515 17 27516
spec 27509 5 27517
spec 27501 1 27518
mp 785 27519 3068
mp 788 27520 3068
mp 791 27521 3068
mp 204 27496 27522
subst 2424 5 1 27523 5086
subst 12220 1 5 27524 12222
refl 27428
law 27526
subst 27438 5 1 27525 27527
= 1 27447
refl 790
law 27530
subst 27529 790 234 3068 27531
subst 4030 790 27428 27528 27532
subst 27435 234 27428 27533 3068
mp 27429 27433 27534
mp 19309 3068 27535
intro 27536
gen 27537
mp 27427 3068 27538
intro 27539
dne 27540
mp 37 3068 27541
intro 27542
gen 27543
mp 808 3068 27544
intro 27545
dne 27546
intro 27547
mp 816 3068 3068
intro 27549
intro 27550
mp 818 3068 27551
intro 27552
dne 27553
mp 816 27548 27554
intro 27555
mp 526 3068 3068
intro 27557
intro 27558
mp 818 3068 27559
intro 27560
dne 27561
mp 526 27556 27562
intro 27563
mp 819 27564 3068
intro 27565
mp 809 3068 3068
intro 27567
intro 27568
mp 811 3068 27569
intro 27570
dne 27571
mp 809 27566 27572
intro 27573
intro 12351
intro 27575
mp 811 3068 27576
intro 27577
dne 27578
mp 804 27574 27579
intro 27580
mp 812 27581 3068
intro 27582
intro 27583
gen 27584
gen 27585
gen 27586
gen 27587
mp 825 27425 27588
intro 27589
s 27434
+ 27591 1
= 27592 27434
imp 27593 89
all 27594
imp 27595 89
spec 181 787 3068
+ 27447 1
= 27598 27434
imp 27599 89
all 27600
imp 27601 89
= 27592 27447
imp 27603 89
all 27604
imp 27605 89
+ 21135 234
s 27607
+ 27608 1
+ 15975 127
= 27609 27610
imp 27611 89
all 27612
imp 27613 89
+ 27610 1
= 27615 5
imp 27616 89
all 27617
imp 27618 89
= 27609 5
imp 27620 89
all 27621
imp 27622 89
imp 27619 27623
imp 27614 27624
* 338 127
+ 27626 375
s 27627
+ 27628 1
= 27629 17
imp 27630 89
all 27631
imp 27632 89
= 27629 5
imp 27634 89
all 27635
imp 27636 89
imp 108 27637
imp 27633 27638
all 27639
s 787
spec 125 27641 3068
spec 27640 790 27642
spec 27625 787 27643
+ 21132 296
+ 27645 1
= 27646 27447
imp 27647 89
all 27648
imp 27649 89
= 27592 27645
imp 27651 89
all 27652
imp 27653 89
+ 21135 376
= 27609 27655
imp 27656 89
all 27657
imp 27658 89
+ 27655 1
= 27660 5
imp 27661 89
all 27662
imp 27663 89
imp 27664 27623
imp 27659 27665
+ 786 335
spec 27640 27667 27642
spec 27666 790 27668
+ 21132 335
+ 27670 1
= 27671 27645
imp 27672 89
all 27673
imp 27674 89
= 27592 27670
imp 27676 89
all 27677
imp 27678 89
+ 21135 296
= 27609 27680
imp 27681 89
all 27682
imp 27683 89
+ 27680 1
= 27685 5
imp 27686 89
all 27687
imp 27688 89
imp 27689 27623
imp 27684 27690
+ 786 373
spec 27640 27692 27642
spec 27691 27667 27693
= 27641 27692
= 27591 1
imp 27696 27623
spec 110 27641 3068
spec 27697 27692 27698
= 1 27670
addS 786 112
law 27701
refl 27692
law 27703
subst 27700 27692 27641 27702 27704
mp 27695 27699 27705
mp 27679 27694 27706
+ 21132 1
= 27708 21132
imp 27709 89
all 27710
imp 27711 89
+ 21135 1
= 27713 21135
imp 27714 89
all 27715
imp 27716 89
+ 21135 5
= 27685 27718
imp 27719 89
all 27720
imp 27721 89
imp 3369 27722
imp 27717 27723
+ 27626 1
= 27725 27626
imp 27726 89
all 27727
imp 27728 89
+ 27626 17
+ 27730 1
+ 27626 5
= 27731 27732
imp 27733 89
all 27734
imp 27735 89
imp 108 27736
imp 27729 27737
all 27738
+ 25786 1
= 27740 112
imp 27741 89
all 27742
imp 27743 89
+ 25786 17
+ 27745 1
= 27746 135
imp 27747 89
all 27748
imp 27749 89
imp 108 27750
imp 27744 27751
all 27752
all 27753
spec 144 786 3068
spec 27754 786 27755
spec 27739 373 27756
spec 27724 335 27757
spec 92 786 3068
mp 27712 27758 27759
mp 785 27760 3068
mp 27675 27707 27761
mp 27654 27669 27762
+ 1376 1
= 27764 27447
imp 27765 89
all 27766
imp 27767 89
= 27646 1376
imp 27769 89
all 27770
imp 27771 89
= 27660 15975
imp 27773 89
all 27774
imp 27775 89
= 15976 5
imp 27777 89
all 27778
imp 27779 89
imp 27780 27664
imp 27776 27781
+ 27626 338
+ 27783 1
= 27784 17
imp 27785 89
all 27786
imp 27787 89
= 27784 5
imp 27789 89
all 27790
imp 27791 89
imp 108 27792
imp 27788 27793
all 27794
spec 125 27667 3068
spec 27795 789 27796
spec 27782 790 27797
* 296 168
+ 27799 1
= 27800 1376
imp 27801 89
all 27802
imp 27803 89
= 27646 27799
imp 27805 89
all 27806
imp 27807 89
* 376 373
= 27660 27809
imp 27810 89
all 27811
imp 27812 89
+ 27809 1
= 27814 5
imp 27815 89
all 27816
imp 27817 89
imp 27818 27664
imp 27813 27819
* 335 6
spec 27795 27821 27796
spec 27820 789 27822
= 27667 27821
= 27645 1
imp 27825 27664
spec 110 27667 3068
spec 27826 27821 27827
= 1 27799
mulS 335 5
law 27830
refl 27821
law 27832
subst 27829 27821 27667 27831 27833
mp 27824 27828 27834
mp 27808 27823 27835
= 27814 377
imp 27837 89
all 27838
imp 27839 89
imp 5253 27840
imp 24471 27841
= 1097 338
imp 27843 89
all 27844
imp 27845 89
= 15984 339
imp 27847 89
all 27848
imp 27849 89
imp 108 27850
imp 27846 27851
all 27852
* 299 17
+ 27854 1
= 27855 148
imp 27856 89
all 27857
imp 27858 89
imp 108 27859
imp 6555 27860
all 27861
all 27862
spec 157 335 3068
spec 27863 335 27864
spec 27853 6 27865
spec 27842 1 27866
mp 10646 27867 10690
mp 186 27868 3068
mp 27804 27836 27869
mp 27772 27798 27870
= 790 790
spec 27766 17 3068
mp 27872 27873 27531
intro 27874
mp 27768 27871 27875
mp 27650 27763 27876
mp 27606 27644 27877
= 790 787
= 27447 1
imp 27880 27619
spec 110 790 3068
spec 27881 787 27882
= 1 27434
refl 787
law 27885
subst 27884 787 234 3068 27886
subst 27880 234 787 27887 3068
mp 27879 27883 27888
mp 27602 27878 27889
mp 27596 27597 27890
intro 27891
mp 186 27892 24702
intro 27893
dne 27894
intro 27895
intro 27896
intro 27897
gen 27898
gen 27899
gen 27900
gen 27901
gen 27902
gen 27903
mp 800 27590 27904
intro 27905
imp 12220 89
spec 210 1 3068
spec 209 5 27908
mp 204 27909 16012
subst 12220 1 5 3068 12222
mp 104 9468 27911
mp 108 3068 27912
intro 27913
mp 27907 27910 27914
intro 27915
gen 27916
gen 27917
mp 781 27906 27918
intro 27919
+ 5 264
= 27921 127
spec 18859 264 3068
* 5 651
+ 17 27924
= 27925 1
spec 5276 264 5277
subst 27926 265 127 27400 27927
mp 27922 27923 27928
intro 27929
mp 18861 3068 27930
intro 27931
gen 27932
mp 268 27395 27933
intro 27934
dne 27935
intro 27936
gen 27937
gen 27938
gen 27939
gen 27940
mp 778 27920 27941
intro 27942
s 12017
* 27944 1
* 26704 17
s 27946
= 27945 27947
imp 27948 89
all 27949
imp 27950 89
imp 2480 27951
all 27952
imp 27953 89
all 27954
imp 204 591
imp 469 27956
all 27957
* 6 375
s 27959
* 27960 1
* 25408 17
s 27962
= 27961 27963
imp 27964 89
all 27965
imp 27966 89
imp 646 27967
all 27968
imp 27969 89
all 27970
imp 27971 89
imp 27958 27972
imp 583 27973
spec 665 17 3068
spec 27974 5 27975
mp 716 27976 3068
mp 723 27977 3068
+ 26709 112
= 5 27979
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
imp 27258 27984
imp 27985 89
imp 915 26380
imp 900 27987
all 27988
all 27989
imp 27990 89
imp 27986 27991
imp 27992 89
imp 27993 89
all 27994
imp 27995 89
s 27397
* 650 234
+ 27998 17
* 27997 27999
+ 234 28000
= 28001 685
imp 28002 89
all 28003
imp 28004 89
imp 28005 89
imp 683 28006
imp 28007 89
* 26735 112
s 28009
* 26734 337
+ 28011 127
* 28010 28012
+ 337 28013
= 28014 742
imp 28015 89
all 28016
imp 28017 89
imp 28018 89
imp 740 28019
imp 28020 89
imp 749 28021
imp 734 28022
all 28023
all 28024
imp 28025 89
imp 28008 28026
imp 28027 89
s 541
* 258 127
+ 28030 5
* 28029 28031
+ 127 28032
spec 27994 28033 3068
= 25 650
imp 28035 89
all 28036
imp 28037 89
imp 121 18248
spec 175 5 3068
spec 28039 258 28040
= 128 650
imp 28042 89
all 28043
imp 28044 89
imp 5561 121
imp 2236 28046
spec 4238 112 4239
spec 28047 258 28048
mp 2712 28049 3068
+ 11385 1
= 28051 650
imp 28052 89
all 28053
imp 28054 89
= 128 11385
imp 28056 89
all 28057
imp 28058 89
= 2372 4143
imp 28060 89
all 28061
imp 28062 89
+ 4143 1
= 28064 5
imp 28065 89
all 28066
imp 28067 89
imp 28068 5561
imp 28063 28069
spec 5857 6237 5858
spec 28070 258 28071
= 112 6237
imp 8498 5561
spec 110 112 3068
spec 28074 6237 28075
= 1 11385
refl 6237
law 28078
subst 28077 6237 112 11390 28079
mp 28073 28076 28080
mp 28059 28072 28081
= 28064 786
imp 28083 89
all 28084
imp 28085 89
imp 5561 28086
imp 11916 28087
+ 5395 1
= 28089 1376
imp 28090 89
all 28091
imp 28092 89
imp 108 28093
imp 10650 28094
all 28095
= 28089 148
imp 28097 89
all 28098
imp 28099 89
imp 108 28100
imp 716 28101
all 28102
all 28103
spec 157 51 3068
spec 28104 168 28105
spec 28096 112 28106
spec 28088 112 28107
mp 11912 28108 20392
mp 11104 28109 18257
mp 28055 28082 28110
mp 28045 28050 28111
mp 28038 28041 28112
mp 683 3068 28113
* 1 28031
+ 28115 127
* 28116 259
+ 28117 5
= 28033 28118
spec 28003 28116 3068
s 693
* 28121 27999
+ 234 28122
* 1 27999
+ 28124 234
* 28125 651
+ 28126 17
= 28123 28127
s 27259
* 26703 375
+ 28130 5
* 28129 28131
+ 375 28132
* 1 28131
+ 28134 375
* 28135 26704
+ 28136 5
= 28133 28137
all 28138
s 27282
* 26734 17
+ 28141 5
* 28140 28142
+ 17 28143
* 1 28142
+ 28145 17
* 28146 26735
+ 28147 5
= 28144 28148
all 28149
all 28150
spec 678 258 3068
spec 28151 127 28152
spec 28139 5 28153
spec 28128 1 28154
mp 28119 28120 28155
intro 28156
mp 28005 28114 28157
intro 28158
mp 28008 3068 28159
= 27337 28013
imp 28161 89
all 28162
imp 28163 89
* 25946 1
= 28165 5
imp 28166 89
all 28167
imp 28168 89
= 7013 25983
imp 28170 89
all 28171
imp 28172 89
imp 28173 89
imp 25982 28174
imp 28175 89
imp 28169 28176
imp 25990 28177
+ 28130 112
* 27947 28179
= 169 25992
imp 28181 89
all 28182
imp 28183 89
+ 25997 17
= 327 28185
imp 28186 89
all 28187
imp 28188 89
imp 28189 89
imp 28184 28190
imp 28191 89
* 25992 1
= 28193 5
imp 28194 89
all 28195
imp 28196 89
+ 327 5
= 28198 28185
imp 28199 89
all 28200
imp 28201 89
imp 28202 89
imp 28184 28203
imp 28204 89
imp 28197 28205
imp 28192 28206
all 28207
= 169 26492
imp 28209 89
all 28210
imp 28211 89
+ 26497 17
= 253 28213
imp 28214 89
all 28215
imp 28216 89
imp 28217 89
imp 28212 28218
imp 28219 89
* 26492 1
= 28221 5
imp 28222 89
all 28223
imp 28224 89
+ 253 5
= 28226 28213
imp 28227 89
all 28228
imp 28229 89
imp 28230 89
imp 28212 28231
imp 28232 89
imp 28225 28233
imp 28220 28234
all 28235
all 28236
= 1035 685
imp 28238 89
all 28239
imp 28240 89
imp 28241 89
imp 683 28242
imp 28243 89
+ 1035 5
= 28245 685
imp 28246 89
all 28247
imp 28248 89
imp 28249 89
imp 683 28250
imp 28251 89
imp 697 28252
imp 28244 28253
all 28254
all 28255
all 28256
spec 711 375 3068
spec 28257 234 28258
spec 28237 5 28259
spec 28208 1 28260
spec 28178 28180 28261
mp 749 28262 3068
= 27337 28010
imp 28264 89
all 28265
imp 28266 89
* 376 337
s 28268
* 28269 127
s 28270
= 28165 28271
imp 28272 89
all 28273
imp 28274 89
* 28271 5
= 28165 28276
imp 28277 89
all 28278
imp 28279 89
imp 28275 28280
= 28193 17
imp 28282 89
all 28283
imp 28284 89
= 28193 69
imp 28286 89
all 28287
imp 28288 89
imp 28285 28289
all 28290
spec 489 27944 3068
spec 28291 27947 28292
spec 28281 28179 28293
* 6 337
s 28295
* 28296 1
= 28297 28271
imp 28298 89
all 28299
imp 28300 89
imp 11529 28301
spec 28302 5 3068
mp 734 28303 3068
mp 28267 28294 28304
mp 28164 28263 28305
intro 28306
intro 28307
gen 28308
gen 28309
mp 28025 28160 28310
intro 28311
mp 28028 28034 28312
intro 28313
mp 27996 3068 28314
intro 28315
gen 28316
mp 27955 27978 28317
intro 28318
dne 28319
intro 28320
intro 28321
intro 28322
gen 28323
gen 28324
gen 28325
gen 28326
mp 773 27943 28327
intro 28328
mp 683 3068 3068
intro 28330
intro 28331
mp 691 3068 28332
intro 28333
dne 28334
mp 683 3068 28335
mp 689 3068 3068
intro 28337
intro 28338
mp 691 3068 28339
intro 28340
dne 28341
= 8767 27979
imp 28343 89
all 28344
imp 28345 89
= 27259 17
imp 28347 89
all 28348
+ 26740 127
= 1467 28350
imp 28351 89
all 28352
imp 28353 89
* 8 26704
+ 28355 112
= 8767 28356
spec 28352 8 3068
* 18 26735
+ 28359 127
= 6866 28360
* 5 26704
+ 28362 112
subst 23510 375 28363 3068 23618
* 17 26735
+ 28365 127
+ 28366 1
= 28367 28360
* 26735 5
= 1 28369
refl 27259
law 28371
subst 28370 27259 17 3068 28372
subst 2405 17 27259 28373 7302
+ 28366 28369
= 28375 1
* 1 21743
+ 13373 112
+ 21744 28378
+ 5 28379
+ 12123 28380
+ 28377 28381
+ 1 28382
= 1 28360
= 28360 1
+ 21744 13373
+ 5 28386
+ 12123 28387
+ 28377 28388
+ 1 28389
+ 28390 112
+ 21764 13375
+ 17 28392
+ 15410 28393
+ 22913 28394
+ 5 28395
+ 28396 127
= 28397 1
+ 28389 112
+ 1 28399
+ 28395 127
+ 5 28401
= 28402 8
= 28401 1
+ 28388 112
+ 28377 28405
+ 28394 127
+ 22913 28407
+ 22913 1
= 28408 28409
= 28407 1
+ 28387 112
+ 12123 28412
+ 28393 127
+ 15410 28414
+ 15410 1
= 28415 28416
= 28414 1
+ 28386 112
+ 5 28419
+ 28392 127
+ 17 28421
= 28422 25
+ 28392 1
+ 13375 1
+ 21764 28425
= 28424 28426
+ 21895 5
+ 28428 1
+ 21895 8
= 28429 28430
all 28431
spec 23 21744 3068
spec 28432 13373 28433
spec 28427 112 28434
refl 28420
law 28436
subst 28423 28419 28379 28435 28437
+ 28393 1
+ 17 28424
= 28439 28440
spec 13050 28386 13051
spec 28441 112 28442
subst 28418 28420 28380 28438 28443
refl 28413
law 28445
subst 28417 28412 28380 28444 28446
+ 28394 1
+ 15410 28439
= 28448 28449
+ 13320 5
+ 28451 1
+ 13320 8
= 28452 28453
all 28454
spec 23 12123 3068
spec 28455 28387 28456
spec 28450 112 28457
subst 28411 28413 28381 28447 28458
refl 28406
law 28460
subst 28410 28405 28381 28459 28461
+ 28395 1
+ 22913 28448
= 28463 28464
+ 22920 5
+ 28466 1
+ 22920 8
= 28467 28468
all 28469
spec 23 28377 3068
spec 28470 28388 28471
spec 28465 112 28472
subst 28404 28406 28382 28462 28473
refl 28400
law 28475
subst 28403 28399 28382 28474 28476
+ 28396 1
+ 5 28463
= 28478 28479
spec 22 28389 12574
spec 28480 112 28481
subst 28398 28400 28383 28477 28482
= 28360 11170
= 28359 1
+ 21743 234
+ 51 28486
* 13 28487
+ 21735 375
+ 51 28489
* 13035 28490
= 28491 1
+ 28377 12123
+ 1 28493
+ 28494 28387
+ 22913 15410
+ 5 28496
+ 28497 28393
= 28498 1
+ 28493 28387
+ 1 28500
+ 28496 28393
+ 5 28502
= 28503 8
+ 28496 1
+ 22913 28416
= 28505 28506
spec 28470 12123 28471
spec 28507 28387 28508
refl 28501
law 28510
subst 28504 28500 28389 28509 28511
+ 28497 1
+ 5 28505
= 28513 28514
spec 22 28493 12574
spec 28515 28387 28516
subst 28499 28501 28390 28512 28517
* 1 28487
* 5 28487
+ 28519 28520
* 5 28490
* 17 28490
+ 28522 28523
= 28524 1
+ 28494 28520
+ 28497 28523
= 28527 28513
= 28523 1
* 5 28486
+ 13068 28530
* 17 28489
+ 8618 28532
= 28533 1
+ 5 28530
+ 17 28532
= 28536 25
+ 21735 1
* 17 28538
+ 21764 70
= 28539 28540
spec 13083 21743 13084
spec 28541 234 28542
refl 28535
law 28544
subst 28537 28530 28386 28543 28545
+ 1 28532
= 28533 28547
refl 28531
law 28549
subst 28548 13068 5 13073 28550
subst 28534 28535 28387 28546 28551
spec 13079 28486 13085
subst 28529 28531 28387 28552 28553
refl 28526
law 28555
subst 28528 28520 28387 28554 28556
+ 1 28523
= 28524 28558
= 28522 1
* 1 28486
+ 52 28561
* 5 28489
+ 13068 28563
= 28564 1
+ 1 28561
+ 5 28563
= 28567 8
* 5 28538
+ 22913 59
= 28569 28570
spec 74 1 3068
spec 73 21743 28572
spec 28571 234 28573
refl 28566
law 28575
subst 28568 28561 28493 28574 28576
+ 1 28563
= 28564 28578
refl 28562
law 28580
subst 28579 52 1 20101 28581
subst 28565 28566 28494 28577 28582
* 5 456
+ 13068 59
= 28584 28585
spec 73 51 28572
spec 28586 28486 28587
subst 28560 28562 28494 28583 28588
refl 28521
law 28590
subst 28559 28519 28494 28589 28591
subst 28525 28526 28495 28557 28592
* 13035 1
+ 59 70
= 28594 28595
spec 79 5 12534
spec 28596 28487 28597
subst 28492 28521 28495 28593 28598
subst 28492 28495 28390 28518 28599
* 13 26704
* 13035 26735
= 28602 28594
= 26735 1
+ 28486 51
+ 28489 51
= 28606 1
+ 21743 4083
+ 21735 456
+ 51 28538
= 28609 28610
+ 21766 8
+ 21766 1
+ 5 28613
= 28612 28614
all 28615
spec 34 21743 3068
spec 28616 51 28617
spec 28611 234 28618
+ 21743 4095
+ 21735 4097
= 28621 28538
refl 28620
law 28623
subst 28622 4095 4083 4103 28624
+ 28489 1
+ 21735 1104
= 28626 28627
+ 21766 5
+ 28629 1
= 28630 28612
all 28631
spec 23 21743 3068
spec 28632 234 28633
spec 28628 51 28634
subst 28607 28620 28608 28625 28635
subst 28607 28608 28487 28619 28636
s 28486
= 1 28606
+ 28486 0
s 28640
+ 28489 0
s 28642
= 28643 193
add0 28486
law 28645
refl 28641
law 28647
subst 28644 28640 28486 28646 28648
addS 28486 0
law 28650
subst 28607 28641 28638 28649 28651
refl 28605
law 28653
subst 28639 28605 28638 28652 28654
= 26735 193
= 26734 1
* 11210 234
* 4083 375
= 28659 1
+ 234 21743
spec 4101 21743 4102
+ 4143 21743
+ 4145 21735
+ 1 21735
= 28664 28665
refl 28663
law 28667
subst 28666 4143 234 4151 28668
= 22868 22870
spec 4168 127 4169
spec 28670 234 28671
subst 28660 28663 28661 28669 28672
subst 28660 28661 28486 28662 28673
= 26734 4173
refl 26703
law 28676
subst 28675 335 11210 11236 28677
subst 28657 28658 28486 28674 28678
refl 26704
law 28680
subst 28656 26703 28486 28679 28681
subst 28604 28638 28605 28655 28682
subst 28604 28605 28487 28637 28683
refl 28601
law 28685
subst 28603 26704 28487 28684 28686
= 28359 26740
spec 5276 1 5277
refl 28355
law 28690
subst 28688 8 13 28689 28691
subst 28485 28601 28488 28687 28692
subst 28485 28488 28390 28600 28693
refl 28356
law 28695
subst 28484 28355 28390 28694 28696
subst 28385 28391 28383 28483 28697
subst 28384 28356 28383 28698 28696
+ 28380 28494
+ 13375 127
+ 21764 28701
+ 17 28702
+ 28703 28497
= 28704 1
+ 12123 28379
+ 28377 28706
+ 1 28707
+ 5 28708
+ 15410 28702
+ 22913 28710
+ 5 28711
+ 17 28712
= 28713 1
+ 5 28707
+ 1 28715
+ 17 28711
+ 5 28717
= 28718 8
= 28717 1
+ 5 28706
+ 28377 28721
+ 17 28710
+ 22913 28723
= 28724 28409
+ 17 28416
+ 15410 25
= 28726 28727
+ 5 113
= 13048 28729
all 28730
spec 34 5 3068
spec 28731 12123 28732
spec 28728 28379 28733
refl 28722
law 28735
subst 28725 28721 28381 28734 28736
+ 17 28409
+ 22913 25
= 28738 28739
spec 28731 28377 28732
spec 28740 28706 28741
subst 28720 28722 28382 28737 28742
refl 28716
law 28744
subst 28719 28715 28382 28743 28745
spec 28731 1 28732
spec 32 28707 28747
subst 28714 28716 28383 28746 28748
+ 28379 28494
+ 5 28750
+ 28702 28497
+ 17 28752
= 28753 25
= 28752 1
+ 12123 28378
+ 28377 28756
+ 1 28757
+ 21744 28758
+ 15410 28701
+ 22913 28760
+ 5 28761
+ 21764 28762
= 28763 1
+ 21744 28757
+ 1 28765
+ 21764 28761
+ 5 28767
= 28768 8
= 28767 1
+ 21744 28756
+ 28377 28771
+ 21764 28760
+ 22913 28773
= 28774 28409
+ 21764 28416
+ 21764 1
+ 15410 28777
= 28776 28778
+ 21895 1
+ 5 28780
= 28430 28781
all 28782
spec 34 21744 3068
spec 28783 12123 28784
spec 28779 28378 28785
refl 28772
law 28787
subst 28775 28771 28706 28786 28788
+ 21764 28409
+ 22913 28777
= 28790 28791
spec 28783 28377 28784
spec 28792 28756 28793
subst 28770 28772 28707 28789 28794
refl 28766
law 28796
subst 28769 28765 28707 28795 28797
+ 21764 8
+ 5 28777
= 28799 28800
spec 28783 1 28784
spec 28801 28757 28802
subst 28764 28766 28708 28798 28803
+ 28378 28494
+ 21744 28805
+ 28701 28497
+ 21764 28807
= 28808 28777
= 28807 1
+ 12123 112
+ 28377 28811
+ 1 28812
+ 13373 28813
+ 15410 127
+ 22913 28815
+ 5 28816
+ 13375 28817
= 28818 1
+ 13373 28812
+ 1 28820
+ 13375 28816
+ 5 28822
= 28823 8
= 28822 1
+ 13373 28811
+ 28377 28826
+ 13375 28815
+ 22913 28828
= 28829 28409
+ 13375 28416
+ 15410 28425
= 28831 28832
+ 15195 8
+ 5 21250
= 28834 28835
all 28836
spec 34 13373 3068
spec 28837 12123 28838
spec 28833 112 28839
refl 28827
law 28841
subst 28830 28826 28756 28840 28842
+ 13375 28409
+ 22913 28425
= 28844 28845
spec 28837 28377 28838
spec 28846 28811 28847
subst 28825 28827 28757 28843 28848
refl 28821
law 28850
subst 28824 28820 28757 28849 28851
+ 13375 8
+ 5 28425
= 28853 28854
spec 28837 1 28838
spec 28855 28812 28856
subst 28819 28821 28758 28852 28857
+ 112 28494
+ 13373 28859
+ 127 28497
+ 13375 28861
= 28862 28425
= 28861 1
+ 112 28493
+ 1 28865
+ 127 28496
+ 5 28867
= 28868 8
= 28867 1
+ 112 12123
+ 28377 28871
+ 127 15410
+ 22913 28873
= 28874 28409
spec 12469 12123 12470
refl 28872
law 28877
subst 28875 28871 28811 28876 28878
+ 127 28409
+ 22913 128
= 28880 28881
+ 234 8
+ 5 2372
= 28883 28884
all 28885
spec 34 112 3068
spec 28886 28377 28887
spec 28882 12123 28888
subst 28870 28872 28812 28879 28889
refl 28866
law 28891
subst 28869 28865 28812 28890 28892
spec 28886 1 28887
spec 6849 28493 28894
subst 28864 28866 28813 28893 28895
refl 28860
law 28897
subst 28863 28859 28813 28896 28898
+ 28701 1
+ 13375 128
= 28900 28901
+ 15195 5
+ 28903 1
= 28904 28834
all 28905
spec 23 13373 3068
spec 28906 112 28907
spec 28902 28494 28908
subst 28810 28860 28814 28899 28909
subst 28810 28814 28758 28858 28910
refl 28806
law 28912
subst 28809 28805 28758 28911 28913
+ 28702 1
+ 21764 28900
= 28915 28916
spec 28432 28378 28433
spec 28917 28494 28918
subst 28755 28806 28759 28914 28919
subst 28755 28759 28708 28804 28920
refl 28751
law 28922
subst 28754 28750 28708 28921 28923
+ 28703 1
+ 17 28915
= 28925 28926
spec 13050 28379 13051
spec 28927 28494 28928
subst 28705 28751 28709 28924 28929
subst 28705 28709 28383 28749 28930
+ 28380 27259
+ 28703 28369
= 28933 28925
= 28369 1
* 28487 1
* 28490 5
= 28937 1
* 28486 1
+ 55 28939
* 28489 5
+ 238 28941
= 28942 1
+ 1 28939
+ 5 28941
= 28945 8
= 28941 1
* 21743 1
+ 28948 11543
* 21735 5
+ 28950 11737
= 28951 1
+ 28377 11543
+ 22913 11737
= 28954 28409
refl 28953
law 28956
subst 28955 11543 12123 22272 28957
= 28951 22877
= 28950 1
* 127 12123
* 234 15410
= 28962 1
* 8413 234
* 13373 1
* 5 11543
= 28965 28966
spec 85 127 8410
spec 28967 234 28968
* 8638 234
* 10662 375
= 28971 4173
= 11543 12123
spec 66 127 3068
spec 28973 1 28974
refl 28970
law 28976
subst 28972 8638 8413 28975 28977
= 1 28971
spec 22601 1 22602
spec 22220 234 28980
subst 28979 28970 28961 28981 28977
subst 28963 28970 28964 28978 28982
subst 28963 28964 28377 28969 28983
* 127 11543
* 234 11737
= 28986 11543
refl 28985
law 28988
subst 28987 11543 12123 22272 28989
spec 23080 1 23081
subst 28960 28985 28961 28990 28991
subst 28960 28961 28377 28984 28992
refl 28949
law 28994
subst 28959 28948 28377 28993 28995
subst 28952 28953 28493 28958 28996
* 28489 1
+ 23078 13335
= 28998 28999
* 28629 1
+ 23104 59
= 29001 29002
all 29003
spec 80 21743 3068
spec 29004 234 29005
spec 29000 1 29006
subst 28947 28949 28493 28997 29007
refl 28944
law 29009
subst 28946 28939 28493 29008 29010
+ 1 28941
= 28942 29012
refl 28940
law 29014
subst 29013 55 1 22879 29015
subst 28943 28944 28494 29011 29016
* 28490 1
+ 55 28998
= 29018 29019
spec 4168 28486 4169
spec 29020 1 29021
subst 28938 28940 28494 29017 29022
= 28369 64
subst 29024 26704 28487 28684 28372
subst 28935 28936 28494 29023 29025
refl 28932
law 29027
subst 28934 27259 28494 29026 29028
+ 1 28369
= 28375 29030
= 28366 1
= 28366 11170
= 28365 1
= 28365 70
refl 28362
law 29036
subst 29035 26704 28487 28684 29037
subst 29034 28520 28387 28554 29038
refl 28363
law 29040
subst 29033 28362 28387 29039 29041
subst 29032 28412 28380 28444 29042
+ 28363 27259
refl 29044
law 29045
subst 29031 28363 28380 29043 29046
subst 28376 28932 28700 29029 29047
subst 28376 28700 28383 28931 29048
subst 28376 28383 28356 28699 29049
subst 28368 27259 17 28374 29050
subst 28361 28363 375 28364 29051
mp 28357 28358 29052
intro 29053
mp 28354 3068 29054
intro 29055
gen 29056
mp 28349 3068 29057
intro 29058
dne 29059
mp 28346 3068 29060
intro 29061
gen 29062
mp 688 28342 29063
intro 29064
dne 29065
mp 702 28336 29066
intro 29067
intro 29068
intro 29069
gen 29070
gen 29071
gen 29072
gen 29073
gen 29074
mp 712 28329 29075
intro 29076
* 883 2448
+ 112 29078
= 29079 1
* 1 8511
* 112 112
* 17 29082
* 1 29083
+ 5 12446
+ 29084 29085
+ 29081 29086
+ 8403 29087
+ 64 29088
* 5 2448
+ 29090 112
* 29091 335
+ 29092 17
= 1 29093
= 29093 1
+ 29084 12446
+ 29081 29096
+ 8403 29097
+ 64 29098
+ 29099 5
* 5 12459
* 127 127
* 112 29102
* 5 29103
+ 112 12459
+ 29104 29105
+ 29101 29106
+ 21773 29107
+ 8097 29108
+ 29109 17
= 29110 1
+ 29098 5
+ 64 29112
+ 29108 17
+ 8097 29114
= 29115 8510
= 29114 1
+ 29097 5
+ 8403 29118
+ 29107 17
+ 21773 29120
= 29121 21802
= 29120 1
+ 29096 5
+ 29081 29124
+ 29106 17
+ 29101 29126
+ 29101 1
= 29127 29128
= 29126 1
+ 12446 5
+ 29084 29131
+ 29105 17
+ 29104 29133
+ 29104 1
= 29134 29135
= 29133 1
+ 5 8511
+ 17 29138
+ 112 25
+ 17 113
= 29140 29141
spec 6850 5 6851
spec 29142 8511 29143
+ 17 22441
+ 12459 17
+ 112 29146
= 29147 113
+ 12459 1
= 29149 12461
spec 15 8511 3068
spec 29150 5 29151
refl 29145
law 29153
subst 29148 22441 29138 29152 29154
+ 29105 1
+ 112 29149
= 29156 29157
spec 9846 8511 9847
spec 29158 5 29159
subst 29137 29145 29139 29155 29160
subst 29137 29139 29085 29144 29161
refl 29132
law 29163
subst 29136 29131 29085 29162 29164
+ 29106 1
+ 29104 29156
= 29166 29167
* 234 234
* 127 29169
* 17 29170
+ 29171 5
+ 29172 1
+ 29171 8
= 29173 29174
all 29175
spec 23 29084 3068
spec 29176 12446 29177
spec 29168 5 29178
subst 29130 29132 29086 29165 29179
refl 29125
law 29181
subst 29129 29124 29086 29180 29182
+ 29107 1
+ 29101 29166
= 29184 29185
* 17 21743
+ 29187 5
+ 29188 1
+ 29187 8
= 29189 29190
all 29191
spec 23 29081 3068
spec 29192 29096 29193
spec 29186 5 29194
subst 29123 29125 29087 29183 29195
refl 29119
law 29197
subst 29122 29118 29087 29196 29198
+ 29108 1
+ 21773 29184
= 29200 29201
spec 22175 29097 22176
spec 29202 5 29203
subst 29117 29119 29088 29199 29204
refl 29113
law 29206
subst 29116 29112 29088 29205 29207
+ 29109 1
+ 8097 29200
= 29209 29210
spec 23331 29098 23332
spec 29211 5 29212
subst 29111 29113 29089 29208 29213
= 29093 42
= 29092 1
+ 29081 17
+ 64 29217
* 29218 6836
+ 29101 112
+ 8097 29220
* 29221 11210
= 29222 1
+ 64 8403
+ 29224 29097
+ 8097 21773
+ 29226 1
+ 8097 21802
= 29227 29228
spec 23331 8403 23332
spec 29229 29097 29230
* 64 6836
* 29217 6836
+ 29232 29233
* 8097 11210
* 29220 11210
+ 29235 29236
= 29237 1
+ 29224 29233
+ 29226 29236
= 29240 29227
= 29236 1
+ 29081 29084
+ 29243 12446
+ 29101 29104
+ 29245 1
+ 29101 29135
= 29246 29247
spec 29192 29084 29193
spec 29248 12446 29249
* 29081 6836
+ 29251 12455
* 29101 11210
+ 29253 12456
= 29254 1
+ 29243 12455
+ 29245 12456
= 29257 29246
refl 29256
law 29259
subst 29258 12455 12446 12467 29260
= 29254 13065
= 29253 1
* 29081 51
* 29081 112
+ 29264 29265
* 29101 51
* 29101 127
+ 29267 29268
= 29269 1
+ 29081 29265
+ 29101 29268
= 29272 29128
= 29268 1
* 8511 112
* 1 29275
* 12459 127
* 5 29277
= 29278 59
* 112 8638
= 13641 29280
spec 13341 112 13342
spec 29281 112 29282
refl 29276
law 29284
subst 29279 29275 29083 29283 29285
* 29101 1
* 5 13641
= 29287 29288
spec 85 8511 8410
spec 29289 112 29290
subst 29274 29276 29084 29286 29291
refl 29271
law 29293
subst 29273 29265 29084 29292 29294
+ 1 29268
= 29269 29296
spec 53 29081 3068
refl 29266
law 29299
subst 29297 29264 29081 29298 29300
subst 29270 29271 29243 29295 29301
* 29101 456
+ 29267 29287
= 29303 29304
* 29187 8
* 29187 5
* 29187 1
+ 29307 29308
= 29306 29309
all 29310
spec 74 29081 3068
spec 29311 51 29312
spec 29305 112 29313
subst 29263 29266 29243 29302 29314
refl 29252
law 29316
subst 29262 29251 29243 29315 29317
subst 29255 29256 29244 29261 29318
* 29220 1
+ 29287 478
= 29320 29321
* 29188 1
+ 29308 59
= 29323 29324
all 29325
spec 80 29081 3068
spec 29326 17 29327
spec 29322 6836 29328
subst 29242 29252 29244 29319 29329
subst 29242 29244 29097 29250 29330
refl 29239
law 29332
subst 29241 29233 29097 29331 29333
+ 1 29236
= 29237 29335
= 29235 1
* 64 51
+ 29338 7509
* 8097 51
+ 29340 8098
= 29341 1
+ 64 7509
+ 8097 8098
= 29344 8510
refl 29343
law 29346
subst 29345 7509 8403 8412 29347
+ 1 8098
= 29341 29349
spec 53 64 3068
refl 29339
law 29352
subst 29350 29338 64 29351 29353
subst 29342 29343 29224 29348 29354
* 8097 456
+ 29340 8407
= 29356 29357
spec 23294 51 23295
spec 29358 112 29359
subst 29337 29339 29224 29355 29360
refl 29234
law 29362
subst 29336 29232 29224 29361 29363
subst 29238 29239 29225 29334 29364
* 29221 1
+ 8407 29320
= 29366 29367
spec 22445 29217 22446
spec 29368 6836 29369
subst 29223 29234 29225 29365 29370
subst 29223 29225 29099 29231 29371
* 29218 373
* 29221 335
= 29374 29366
refl 29373
law 29376
subst 29375 373 6836 12484 29377
= 29092 12727
= 29091 1
+ 64 29081
+ 29381 17
+ 8097 29101
+ 29383 1
+ 8097 29128
= 29384 29385
spec 23331 29081 23332
spec 29386 17 29387
= 29091 6866
= 29090 1
* 1 29138
* 5 25
+ 8097 59
= 29392 29393
spec 73 5 28572
spec 29394 8511 29395
= 29090 59
= 2448 1
= 2448 42
refl 668
law 29400
subst 29399 572 8511 12527 29401
subst 29398 22441 29138 29152 29402
refl 671
law 29404
subst 29397 668 29138 29403 29405
subst 29390 29391 29381 29396 29406
refl 672
law 29408
subst 29389 671 29381 29407 29409
subst 29380 29382 29218 29388 29410
refl 673
law 29412
subst 29379 672 29218 29411 29413
subst 29216 29373 29219 29378 29414
subst 29216 29219 29099 29372 29415
refl 674
law 29417
subst 29215 673 29099 29416 29418
subst 29095 29100 29089 29214 29419
subst 29094 674 29089 29420 29418
+ 29084 29138
+ 29081 29422
+ 8403 29423
+ 64 29424
+ 17 29425
+ 17 12459
+ 29104 29427
+ 29101 29428
+ 21773 29429
+ 8097 29430
+ 112 29431
= 29432 1
+ 17 29424
+ 64 29434
+ 112 29430
+ 8097 29436
= 29437 8510
= 29436 1
+ 17 29423
+ 8403 29440
+ 112 29429
+ 21773 29442
= 29443 21802
= 29442 1
+ 17 29422
+ 29081 29446
+ 112 29428
+ 29101 29448
= 29449 29128
= 29448 1
+ 29084 29139
+ 112 29427
+ 29104 29453
= 29454 29135
refl 29452
law 29456
subst 29455 29139 29085 29144 29457
+ 112 29135
+ 29104 113
= 29459 29460
spec 6850 29084 6851
spec 29461 29138 29462
subst 29451 29452 29086 29458 29463
refl 29447
law 29465
subst 29450 29446 29086 29464 29466
+ 112 29128
+ 29101 113
= 29468 29469
spec 6850 29081 6851
spec 29470 29422 29471
subst 29445 29447 29087 29467 29472
refl 29441
law 29474
subst 29444 29440 29087 29473 29475
+ 112 21802
+ 21773 113
= 29477 29478
spec 6850 8403 6851
spec 29479 29423 29480
subst 29439 29441 29088 29476 29481
refl 29435
law 29483
subst 29438 29434 29088 29482 29484
+ 112 8510
+ 8097 113
= 29486 29487
spec 6850 64 6851
spec 29488 29424 29489
subst 29433 29435 29089 29485 29490
= 29079 113
= 29078 1
+ 1 6254
+ 51 29494
* 29495 29138
+ 5 21741
+ 51 29497
* 29498 29427
= 29499 1
+ 8403 29243
+ 64 29501
+ 29138 29502
+ 21773 29245
+ 8097 29504
+ 29427 29505
= 29506 1
+ 29084 8511
+ 29081 29508
+ 8403 29509
+ 64 29510
+ 5 29511
+ 29104 12459
+ 29101 29513
+ 21773 29514
+ 8097 29515
+ 17 29516
= 29517 1
+ 5 29510
+ 64 29519
+ 17 29515
+ 8097 29521
= 29522 8510
= 29521 1
+ 5 29509
+ 8403 29525
+ 17 29514
+ 21773 29527
= 29528 21802
= 29527 1
+ 5 29508
+ 29081 29531
+ 17 29513
+ 29101 29533
= 29534 29128
+ 17 29135
+ 29104 25
= 29536 29537
spec 28731 29084 28732
spec 29538 8511 29539
refl 29532
law 29541
subst 29535 29531 29422 29540 29542
+ 17 29128
+ 29101 25
= 29544 29545
spec 28731 29081 28732
spec 29546 29508 29547
subst 29530 29532 29423 29543 29548
refl 29526
law 29550
subst 29529 29525 29423 29549 29551
+ 17 21802
+ 21773 25
= 29553 29554
spec 28731 8403 28732
spec 29555 29509 29556
subst 29524 29526 29424 29552 29557
refl 29520
law 29559
subst 29523 29519 29424 29558 29560
+ 17 8510
+ 8097 25
= 29562 29563
spec 28731 64 28732
spec 29564 29510 29565
subst 29518 29520 29425 29561 29566
+ 8511 29502
+ 5 29568
+ 12459 29505
+ 17 29570
= 29571 25
= 29570 1
+ 8511 29501
+ 64 29574
+ 12459 29504
+ 8097 29576
= 29577 8510
= 29576 1
+ 8511 29243
+ 8403 29580
+ 12459 29245
+ 21773 29582
= 29583 21802
= 29582 1
+ 8511 29084
+ 29081 29586
+ 12459 29104
+ 29101 29588
= 29589 29128
spec 29150 29084 29151
refl 29587
law 29592
subst 29590 29586 29508 29591 29593
+ 12459 29128
+ 29101 29149
= 29595 29596
+ 21743 8
+ 21743 1
+ 5 29599
= 29598 29600
all 29601
spec 34 8511 3068
spec 29602 29081 29603
spec 29597 29084 29604
subst 29585 29587 29509 29594 29605
refl 29581
law 29607
subst 29584 29580 29509 29606 29608
+ 12459 21802
+ 21773 29149
= 29610 29611
spec 29602 8403 29603
spec 29612 29243 29613
subst 29579 29581 29510 29609 29614
refl 29575
law 29616
subst 29578 29574 29510 29615 29617
+ 12459 8510
+ 8097 29149
= 29619 29620
spec 29602 64 29603
spec 29621 29501 29622
subst 29573 29575 29511 29618 29623
refl 29569
law 29625
subst 29572 29568 29511 29624 29626
+ 29427 1
+ 17 29149
= 29628 29629
spec 13050 8511 13051
spec 29630 29502 29631
subst 29507 29569 29512 29627 29632
subst 29507 29512 29425 29567 29633
* 51 29138
* 29494 29138
+ 29635 29636
* 51 29427
* 29497 29427
+ 29638 29639
= 29640 1
+ 29138 29636
+ 29427 29639
= 29643 29628
= 29639 1
+ 8403 29084
+ 29381 29646
+ 21773 29104
+ 29383 29648
= 29649 1
+ 29081 29646
+ 64 29651
+ 29101 29648
+ 8097 29653
= 29654 8510
+ 29101 21802
+ 21773 29128
= 29656 29657
+ 29187 1
+ 5 29659
= 29190 29660
all 29661
spec 34 29081 3068
spec 29662 8403 29663
spec 29658 29084 29664
refl 29652
law 29666
subst 29655 29651 29501 29665 29667
spec 29386 29646 29387
subst 29650 29652 29502 29668 29669
* 6254 29138
+ 29391 29671
* 5 29427
* 21741 29427
+ 29673 29674
= 29675 1
+ 29381 29671
+ 29383 29674
= 29678 29384
= 29674 1
* 6254 5
* 6254 8511
+ 29681 29682
* 21741 17
* 21741 12459
+ 29684 29685
= 29686 1
+ 8403 29682
+ 21773 29685
= 29689 21802
= 29685 1
* 112 8511
* 1 29692
* 127 12459
* 5 29694
= 29695 59
= 29694 1
* 572 112
* 2447 127
= 29699 8413
refl 29698
law 29701
subst 29700 572 8511 12527 29702
= 1 29699
* 2447 1
* 127 478
= 29705 29706
spec 22221 17 22222
spec 29707 112 29708
subst 29704 29698 29692 29709 29702
subst 29697 29698 29275 29703 29710
subst 29697 29275 29083 29283 29711
refl 29693
law 29713
subst 29696 29692 29083 29712 29714
* 21741 1
* 5 8638
= 29716 29717
spec 85 112 8410
spec 29718 8511 29719
subst 29691 29693 29084 29715 29720
refl 29688
law 29722
subst 29690 29682 29084 29721 29723
+ 1 29685
= 29686 29725
= 29684 1
* 1 148
* 5 146
= 29729 59
refl 29728
law 29731
subst 29730 148 8402 15792 29732
spec 29718 5 29719
subst 29727 29728 8403 29733 29734
refl 29683
law 29736
subst 29726 29681 8403 29735 29737
subst 29687 29688 29646 29724 29738
* 21741 25
+ 29684 29716
= 29740 29741
* 13291 8
* 13291 5
* 13291 1
+ 29744 29745
= 29743 29746
all 29747
spec 74 6254 3068
spec 29748 5 29749
spec 29742 8511 29750
subst 29680 29683 29646 29739 29751
refl 29677
law 29753
subst 29679 29671 29646 29752 29754
+ 1 29674
= 29675 29756
refl 29672
law 29758
subst 29757 29391 29381 29396 29759
subst 29676 29677 29647 29755 29760
* 29497 1
+ 59 29716
= 29762 29763
spec 79 6254 12534
spec 29764 29138 29765
subst 29645 29672 29647 29761 29766
subst 29645 29647 29502 29670 29767
refl 29642
law 29769
subst 29644 29636 29502 29768 29770
+ 1 29639
= 29640 29772
= 29638 1
* 51 8511
+ 238 29775
* 51 12459
+ 5395 29777
= 29778 1
+ 5 29775
+ 17 29777
= 29781 25
spec 56 8511 3068
refl 29780
law 29784
subst 29782 29775 8511 29783 29785
+ 1 29777
= 29778 29787
refl 29776
law 29789
subst 29788 238 5 5401 29790
subst 29779 29780 29138 29786 29791
* 51 25
+ 5395 55
= 29793 29794
spec 4656 5 4657
spec 29795 8511 29796
subst 29774 29776 29138 29792 29797
refl 29637
law 29799
subst 29773 29635 29138 29798 29800
subst 29641 29642 29503 29771 29801
* 29498 1
+ 55 29762
= 29803 29804
spec 4168 29494 4169
spec 29805 29138 29806
subst 29500 29637 29503 29802 29807
subst 29500 29503 29425 29634 29808
* 29495 668
* 29498 2448
= 29811 29803
refl 29810
law 29813
subst 29812 668 29138 29403 29814
* 1 2448
= 29078 29816
= 883 1
+ 29494 51
+ 29497 51
= 29820 1
+ 51 6254
+ 1 29822
spec 12562 6254 12564
+ 6254 51
+ 1 29825
+ 21741 51
+ 5 29827
= 29828 8
+ 21741 1
+ 1 21741
= 29830 29831
spec 15 6254 3068
spec 29832 51 29833
refl 29826
law 29835
subst 29829 29825 29822 29834 29836
+ 29497 1
+ 5 29830
= 29838 29839
spec 22 6254 12574
spec 29840 51 29841
subst 29821 29826 29823 29837 29842
subst 29821 29823 29495 29824 29843
s 29494
= 1 29820
+ 29494 0
s 29847
+ 29497 0
s 29849
= 29850 193
add0 29494
law 29852
refl 29848
law 29854
subst 29851 29847 29494 29853 29855
addS 29494 0
law 29857
subst 29821 29848 29845 29856 29858
refl 29819
law 29860
subst 29846 29819 29845 29859 29861
= 883 193
= 786 1
* 6836 1
* 11210 5
= 29866 1
+ 55 478
+ 238 2457
= 29869 1
+ 1 478
+ 5 2457
= 29872 8
spec 12525 1 12526
refl 29871
law 29875
subst 29873 478 6254 29874 29876
+ 1 2457
= 29869 29878
refl 29868
law 29880
subst 29879 55 1 22879 29881
subst 29870 29871 29494 29877 29882
spec 15947 1 15948
subst 29867 29868 29494 29883 29884
= 786 64
refl 527
law 29887
subst 29886 373 6836 12484 29888
subst 29864 29865 29494 29885 29889
refl 667
law 29891
subst 29863 527 29494 29890 29892
subst 29818 29845 29819 29862 29893
subst 29818 29819 29495 29844 29894
refl 669
law 29896
subst 29817 667 29495 29895 29897
subst 29493 29810 29496 29815 29898
subst 29493 29496 29425 29809 29899
refl 670
law 29901
subst 29492 669 29425 29900 29902
subst 29080 29426 29089 29491 29903
subst 29080 29089 674 29421 29904
gen 29905
gen 29906
gen 29907
gen 29908
mp 679 29077 29909
intro 29910
imp 646 27951
all 29912
imp 29913 89
all 29914
imp 29915 89
imp 204 29916
all 29917
spec 29917 1 3068
spec 92 1 3068
mp 92 29919 29920
intro 29921
imp 526 27951
all 29923
imp 29924 89
all 29925
imp 29926 89
imp 602 29927
imp 29917 29928
all 29929
imp 1230 657
all 29931
imp 29932 89
all 29933
imp 29934 89
imp 97 29935
ind 29917
s 11962
* 29938 1
* 259 0
s 29940
= 29939 29941
imp 29942 89
all 29943
imp 29944 89
imp 1230 29945
all 29946
spec 29933 0 3068
spec 181 1 3068
imp 97 186
imp 440 29950
imp 108 5253
imp 1731 29952
all 29953
spec 125 193 3068
spec 29954 0 29955
spec 29951 1 29956
mp 1230 29957 3068
mp 97 29958 7304
mp 180 29949 29959
intro 29960
dne 29961
intro 29962
gen 29963
mp 29947 29948 29964
intro 29965
intro 29966
mp 29936 29937 29967
spec 27218 5 27219
mp 102 29969 27221
mp 602 29970 3068
mp 204 3068 29971
* 26735 17
s 29973
= 27961 29974
imp 29975 89
all 29976
imp 29977 89
imp 12320 29978
all 29979
imp 29980 89
all 29981
imp 29982 89
* 607 5
= 29984 28129
imp 29985 89
all 29986
imp 29987 89
imp 29988 89
all 29989
* 736 5
= 29991 28140
imp 29992 89
all 29993
imp 29994 89
imp 29995 89
all 29996
imp 29997 89
imp 2480 29998
imp 11104 29999
imp 26733 30000
imp 5641 30001
imp 9575 26779
imp 469 30003
all 30004
* 902 5
s 28165
= 30006 30007
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
all 30012
imp 30013 89
imp 602 30014
imp 18861 30015
imp 30005 30016
imp 3463 30017
all 30018
= 59 298
imp 30020 89
all 30021
imp 30022 89
imp 587 30023
imp 469 30024
all 30025
* 934 5
* 26066 1
s 30028
= 30027 30029
imp 30030 89
all 30031
imp 30032 89
imp 30033 89
all 30034
imp 30035 89
imp 602 30036
imp 598 30037
imp 30026 30038
imp 3467 30039
all 30040
all 30041
spec 623 112 3068
spec 30042 17 30043
spec 30019 17 30044
spec 30002 5 30045
mp 583 30046 3068
mp 594 30047 3068
mp 11100 30048 11137
mp 955 30049 3068
* 28269 17
s 30051
= 28297 30052
imp 30053 89
all 30054
imp 30055 89
imp 12335 30056
all 30057
imp 30058 89
all 30059
imp 30060 89
= 7 376
imp 30062 89
all 30063
imp 30064 89
* 26975 1
* 27006 17
s 30067
= 30066 30068
imp 30069 89
all 30070
imp 30071 89
imp 30065 30072
all 30073
imp 30074 89
all 30075
imp 30076 89
* 127 30052
+ 30078 17
* 28269 30079
s 30080
= 28297 30081
imp 30082 89
all 30083
imp 30084 89
imp 12335 30085
all 30086
* 17 28129
+ 30088 1
spec 30075 30089 3068
* 934 1
= 30091 5
imp 30092 89
all 30093
imp 30094 89
s 28369
* 28010 30096
* 112 30096
+ 30098 5
* 26735 30099
s 30100
= 1 30081
* 28269 1
s 30103
* 127 30104
+ 30105 1
* 28269 30106
s 30107
* 28271 30104
= 30108 30109
* 27006 1
s 30111
* 5 30112
+ 30113 1
* 27006 30114
s 30115
* 27006 5
s 30117
* 30118 30112
= 30116 30119
all 30120
spec 634 26735 3068
spec 30121 112 30122
spec 30110 5 30123
refl 30101
law 30125
subst 30102 30101 30097 30124 30126
imp 11477 89
* 28271 30052
= 28297 30129
imp 30130 89
all 30131
imp 30132 89
* 27006 234
s 30134
= 30091 30135
imp 30136 89
all 30137
imp 30138 89
* 30135 5
= 30091 30140
imp 30141 89
all 30142
imp 30143 89
imp 30139 30144
= 28221 17
imp 30146 89
all 30147
imp 30148 89
= 28221 69
imp 30150 89
all 30151
imp 30152 89
imp 30149 30153
all 30154
* 193 375
s 30156
spec 489 30157 3068
spec 30155 28010 30158
spec 30145 30096 30159
= 30066 30135
imp 30161 89
all 30162
imp 30163 89
imp 11529 30164
spec 30165 1 3068
spec 209 127 27908
spec 492 1 3068
spec 491 127 30168
mp 12335 30169 3068
mp 6298 30167 30170
mp 30128 30171 3068
mp 2456 30166 30172
mp 28301 30160 30173
mp 30133 3068 30174
intro 30175
* 27006 112
s 30177
* 30135 30178
= 30066 30179
imp 30180 89
all 30181
imp 30182 89
subst 12220 1 127 3068 12222
* 376 298
s 30185
* 30186 1
= 30187 5
imp 30188 89
all 30189
imp 30190 89
* 30096 28010
= 1 30129
* 28271 1
* 1 28271
= 30194 30195
spec 66 28010 3068
spec 30196 30096 30197
refl 30097
law 30199
subst 30193 30097 30192 30198 30200
* 26036 1
= 30202 30052
imp 30203 89
all 30204
imp 30205 89
= 30187 30178
imp 30207 89
all 30208
imp 30209 89
* 30178 5
= 30187 30211
imp 30212 89
all 30213
imp 30214 89
imp 30210 30215
* 338 327
s 30217
* 30218 1
= 30219 17
imp 30220 89
all 30221
imp 30222 89
= 30219 69
imp 30224 89
all 30225
imp 30226 89
imp 30223 30227
all 30228
spec 489 26007 3068
spec 30229 30096 30230
spec 30216 28010 30231
* 26007 17
= 30233 30096
spec 30204 17 3068
mp 30234 30235 3068
intro 30236
mp 30206 30232 30237
subst 30191 30192 30097 30201 30238
subst 30183 127 1 30184 30239
mp 30133 3068 30240
intro 30241
mp 30128 30176 30242
intro 30243
dne 30244
subst 30095 30097 30101 30127 30245
intro 30246
gen 30247
mp 30087 30090 30248
intro 30249
mp 30077 3068 30250
intro 30251
gen 30252
mp 29987 3068 30253
intro 30254
dne 30255
mp 30061 3068 30256
intro 30257
gen 30258
mp 29990 30050 30259
intro 30260
dne 30261
mp 29983 3068 30262
intro 30263
gen 30264
mp 29915 29972 30265
intro 30266
dne 30267
intro 30268
intro 30269
gen 30270
mp 29930 29968 30271
mp 29918 29922 30272
intro 30273
intro 30274
gen 30275
gen 30276
mp 666 29911 30277
intro 30278
* 17 15750
+ 30280 5
* 112 30281
s 30282
= 30283 1
* 17 17
* 5 30285
* 1 30286
+ 5413 8097
+ 30287 30288
+ 51 30289
s 572
* 30291 15750
= 1 30292
= 30292 1
+ 51 8097
+ 51 5413
* 30295 30296
+ 51 8511
* 30298 15784
= 30299 1
+ 30287 8097
+ 30296 30301
* 5 29083
+ 30303 8511
+ 15784 30304
= 30305 1
+ 5413 30301
+ 51 30307
+ 8402 30304
+ 51 30309
= 30310 456
+ 30303 1
+ 8402 30312
+ 30303 12452
= 30313 30314
+ 13042 8
+ 5 13045
= 30316 30317
all 30318
spec 34 5413 3068
spec 30319 30287 30320
spec 30315 8097 30321
refl 30308
law 30323
subst 30311 30307 30289 30322 30324
+ 15784 1
+ 51 12452
= 30326 30327
spec 4620 5413 4621
spec 30328 30301 30329
subst 30306 30308 30290 30325 30330
* 51 30296
* 8097 30296
+ 30332 30333
* 51 15784
* 8511 15784
+ 30335 30336
= 30337 1
+ 30296 30333
+ 15784 30336
= 30340 30326
= 30336 1
+ 8097 30287
spec 8514 30287 8515
* 8097 5413
+ 29340 30345
* 8511 51
* 8511 8402
+ 30347 30348
= 30349 1
+ 8097 30345
+ 8511 30348
= 30352 8512
= 30348 1
* 1 30285
* 5 30355
* 5 29082
* 17 30357
= 30358 1
* 64 30285
spec 8409 30285 8411
* 59 30285
* 69 29082
* 1 29082
= 30363 30364
refl 30362
law 30366
subst 30365 59 64 8417 30367
= 1 30363
spec 84 30285 22469
subst 30369 30362 30356 30370 30367
subst 30359 30362 30360 30368 30371
subst 30359 30360 30287 30361 30372
* 17 5413
* 5 30374
* 112 8402
* 17 30376
= 30377 70
= 30376 1
* 5413 17
* 8402 1
* 5 478
= 30381 30382
spec 85 17 8410
spec 30383 17 30384
* 70 17
* 148 112
= 30387 6254
refl 30386
law 30389
subst 30388 70 5413 12494 30390
= 1 30387
spec 13341 1 13342
spec 13381 17 30393
subst 30392 30386 30374 30394 30390
subst 30379 30386 30380 30391 30395
subst 30379 30380 30355 30385 30396
refl 30375
law 30398
subst 30378 30374 30355 30397 30399
spec 13629 5413 13630
subst 30354 30375 30356 30400 30401
subst 30354 30356 30287 30373 30402
refl 30351
law 30404
subst 30353 30345 30287 30403 30405
+ 1 30348
= 30349 30407
spec 53 8097 3068
refl 30346
law 30410
subst 30408 29340 8097 30409 30411
subst 30350 30351 30343 30406 30412
* 8511 456
+ 30347 13627
= 30414 30415
* 12459 8
* 12459 5
+ 30418 13641
= 30417 30419
all 30420
spec 74 8097 3068
spec 30421 51 30422
spec 30416 5413 30423
subst 30342 30346 30343 30413 30424
subst 30342 30343 30301 30344 30425
refl 30339
law 30427
subst 30341 30333 30301 30426 30428
+ 1 30336
= 30337 30430
= 30335 1
* 51 5413
+ 4634 30433
* 51 8402
+ 4634 30435
= 30436 1
+ 51 30433
+ 51 30435
= 30439 456
spec 56 5413 3068
refl 30438
law 30442
subst 30440 30433 5413 30441 30443
+ 1 30435
= 30436 30445
refl 30434
law 30447
subst 30446 4634 51 4645 30448
subst 30437 30438 30296 30444 30449
spec 4652 5413 4658
subst 30432 30434 30296 30450 30451
refl 30334
law 30453
subst 30431 30332 30296 30452 30454
subst 30338 30339 30302 30429 30455
* 30298 1
+ 55 13627
= 30457 30458
spec 4168 8097 4169
spec 30459 30296 30460
subst 30300 30334 30302 30456 30461
subst 30300 30302 30290 30331 30462
* 30295 625
* 30298 15750
= 30465 30457
= 15750 1
+ 5413 51
+ 1 8402
= 12452 30469
spec 15 5413 3068
spec 30470 51 30471
s 5413
= 1 15787
= 15787 1
+ 5413 0
s 30476
= 15803 193
add0 5413
law 30479
refl 30477
law 30481
subst 30478 30476 5413 30480 30482
addS 5413 0
law 30484
subst 30475 30477 30473 30483 30485
refl 30468
law 30487
subst 30474 30468 30473 30486 30488
= 15750 193
refl 625
law 30491
subst 30490 70 5413 12494 30492
subst 30467 30473 30468 30489 30493
subst 30467 30468 30296 30472 30494
refl 30464
law 30496
subst 30466 625 30296 30495 30497
* 1 15750
= 30292 30499
= 30291 1
+ 8097 51
spec 8514 51 8515
s 8097
+ 8511 51
= 1 30505
= 30505 1
+ 8097 0
s 30508
+ 8511 0
s 30510
= 30511 193
add0 8097
law 30513
refl 30509
law 30515
subst 30512 30508 8097 30514 30516
addS 8097 0
law 30518
subst 30507 30509 30504 30517 30519
refl 30502
law 30521
subst 30506 30502 30504 30520 30522
= 30291 193
refl 630
law 30525
subst 30524 69 8097 8505 30526
subst 30501 30504 30502 30523 30527
subst 30501 30502 30295 30503 30528
refl 631
law 30530
subst 30500 630 30295 30529 30531
subst 30294 30464 30297 30498 30532
subst 30294 30297 30290 30463 30533
subst 30293 631 30290 30534 30531
+ 30289 51
+ 8402 8511
+ 30303 30537
+ 30538 51
= 30539 1
+ 51 30288
+ 30287 30541
+ 30303 456
+ 51 30312
= 30543 30544
* 17 29103
+ 30546 8
+ 30546 1
+ 5 30548
= 30547 30549
all 30550
spec 34 30287 3068
spec 30551 51 30552
spec 30545 30288 30553
+ 30288 51
+ 30287 30555
+ 30537 51
+ 30303 30557
= 30558 30312
= 30557 1
+ 5413 30295
+ 8402 456
= 30562 30327
spec 30319 51 30320
spec 30563 8097 30564
+ 5413 30502
+ 8402 30505
= 30567 12452
refl 30566
law 30569
subst 30568 30502 30295 30503 30570
+ 30537 1
+ 8402 8512
= 30572 30573
+ 13042 5
+ 30575 1
= 30576 30316
all 30577
spec 23 5413 3068
spec 30578 8097 30579
spec 30574 51 30580
subst 30560 30566 30561 30571 30581
subst 30560 30561 30541 30565 30582
refl 30556
law 30584
subst 30559 30555 30541 30583 30585
+ 30538 1
+ 30303 30572
= 30587 30588
+ 30546 5
+ 30590 1
= 30591 30547
all 30592
spec 23 30287 3068
spec 30593 30288 30594
spec 30589 51 30595
subst 30540 30556 30542 30586 30596
subst 30540 30542 30290 30554 30597
s 30289
= 1 30539
+ 30289 0
s 30601
+ 30538 0
s 30603
= 30604 193
add0 30289
law 30606
refl 30602
law 30608
subst 30605 30601 30289 30607 30609
addS 30289 0
law 30611
subst 30540 30602 30599 30610 30612
refl 30536
law 30614
subst 30600 30536 30599 30613 30615
= 30283 193
= 30282 1
* 1 8097
+ 30619 5
+ 1 30620
* 17 30621
* 5 8511
+ 30623 17
+ 5 30624
* 112 30625
= 30626 1
* 17 30620
+ 70 30628
* 112 30624
+ 148 30630
= 30631 1
+ 5413 30628
+ 8402 30630
= 30634 12452
= 30630 1
* 17 30619
+ 30637 69
* 112 30623
+ 30639 572
= 30640 1
+ 30287 69
+ 30303 572
= 30643 30312
refl 30642
law 30645
subst 30644 69 8097 8505 30646
= 30640 8627
= 30639 1
* 17 8097
* 1 30650
* 5 29692
= 30652 59
= 29692 1
* 8097 17
spec 13629 17 13630
* 69 17
= 29698 6254
refl 30657
law 30659
subst 30658 69 8097 8505 30660
= 1 29698
spec 13679 17 13680
subst 30662 30657 30650 30663 30660
subst 30654 30657 30655 30661 30664
subst 30654 30655 30286 30656 30665
refl 30651
law 30667
subst 30653 30650 30286 30666 30668
* 5413 8097
spec 30383 8097 30384
* 70 8097
* 148 8511
= 30673 29081
refl 30672
law 30675
subst 30674 70 5413 12494 30676
= 1 30673
spec 13381 8097 30393
subst 30678 30672 30637 30679 30676
subst 30649 30672 30670 30677 30680
subst 30649 30670 30651 30671 30681
subst 30649 30651 30287 30669 30682
refl 30638
law 30684
subst 30648 30637 30287 30683 30685
subst 30641 30642 30301 30647 30686
+ 30623 1
* 112 30688
+ 30639 478
= 30689 30690
spec 8641 30619 8642
spec 30691 5 30692
subst 30636 30638 30301 30687 30693
refl 30633
law 30695
subst 30635 30628 30301 30694 30696
+ 1 30630
= 30631 30698
refl 30629
law 30700
subst 30699 70 5413 12494 30701
subst 30632 30633 30307 30697 30702
spec 8641 1 8642
spec 13082 30620 30704
subst 30627 30629 30307 30703 30705
subst 30627 30307 30289 30322 30706
= 30282 478
= 30281 1
+ 30620 1
+ 30624 5
= 30711 1
+ 30619 13
+ 30623 8
+ 5 30688
= 30714 30715
* 17 12459
+ 30717 8
+ 30717 1
+ 5 30719
= 30718 30720
all 30721
spec 34 30619 3068
spec 30722 1 30723
spec 30716 5 30724
+ 30619 8
+ 30623 18
= 30727 30688
refl 30726
law 30729
subst 30728 8 13 28689 30730
+ 30624 1
+ 30623 25
= 30732 30733
+ 30717 5
+ 30735 1
= 30736 30718
all 30737
spec 23 30619 3068
spec 30738 5 30739
spec 30734 1 30740
subst 30712 30726 30713 30731 30741
subst 30712 30713 30621 30725 30742
= 30281 13
= 30280 1
* 5 30296
* 17 15784
= 30747 1
+ 5 30619
spec 5276 30619 5277
* 5 5413
+ 13068 30751
* 17 8402
+ 8618 30753
= 30754 1
+ 5 30751
+ 17 30753
= 30757 25
= 30753 1
* 64 17
spec 8409 17 8411
* 59 17
* 69 112
= 30763 6254
refl 30762
law 30765
subst 30764 59 64 8417 30766
= 1 30763
spec 84 17 22469
subst 30768 30762 30751 30769 30766
subst 30759 30762 30760 30767 30770
subst 30759 30760 30619 30761 30771
refl 30756
law 30773
subst 30758 30751 30619 30772 30774
+ 1 30753
= 30754 30776
refl 30752
law 30778
subst 30777 13068 5 13073 30779
subst 30755 30756 30749 30775 30780
spec 13079 5413 13085
subst 30748 30752 30749 30781 30782
subst 30748 30749 30620 30750 30783
= 30280 70
refl 626
law 30786
subst 30785 625 30296 30495 30787
subst 30745 30746 30620 30784 30788
refl 627
law 30790
subst 30744 626 30620 30789 30791
subst 30709 30710 30621 30743 30792
refl 628
law 30794
subst 30708 627 30621 30793 30795
subst 30618 30622 30289 30707 30796
refl 629
law 30798
subst 30617 628 30289 30797 30799
subst 30284 30599 30536 30616 30800
subst 30284 30536 30290 30598 30801
subst 30284 30290 631 30535 30802
gen 30803
gen 30804
gen 30805
mp 635 30279 30806
intro 30807
* 25408 5
* 26007 1
s 30810
= 30809 30811
imp 30812 89
all 30813
imp 30814 89
imp 30815 89
all 30816
imp 30817 89
= 58 234
imp 30819 89
all 30820
spec 26732 193 3068
spec 460 1 3068
mp 460 30822 30823
imp 853 186
imp 5468 30825
spec 29954 17 29955
spec 30826 112 30827
+ 193 5
= 30829 17
spec 644 5 3068
+ 6 17
= 30832 1
+ 51 13
+ 168 5
= 1 30835
= 30835 1
+ 6834 5
= 30838 1
+ 51 18
= 30840 456
refl 4618
law 30842
subst 30841 8 13 28689 30843
+ 6834 1
+ 51 25
= 30845 30846
spec 4620 5 4621
spec 30847 1 30848
subst 30839 4618 30834 30844 30849
= 30835 13
refl 7
law 30852
subst 30851 6 4164 5306 30853
subst 30837 4617 30834 30850 30854
subst 30836 7 30834 30855 30853
+ 456 5
spec 4620 1 4621
spec 4619 5 30858
= 30832 42
= 6 1
spec 15 1 3068
spec 14 51 30862
= 1 5275
= 5275 1
s 6264
= 5283 193
refl 30866
law 30868
subst 30867 6264 1 16053 30869
addS 1 0
law 30871
subst 30865 30866 193 30870 30872
refl 4703
law 30874
subst 30864 4703 193 30873 30875
subst 30861 4703 456 30863 30876
refl 30829
law 30878
subst 30860 193 456 30877 30879
subst 30833 30857 30834 30859 30880
subst 30833 30834 7 30856 30881
subst 30833 7 17 3068 30882
mp 30830 30831 30883
intro 30884
mp 646 30828 30885
mp 1770 30886 3068
mp 2480 30824 30887
* 26866 5
s 30202
= 30889 30890
imp 30891 89
all 30892
imp 30893 89
imp 30894 89
all 30895
imp 30896 89
* 25408 1
* 25407 25407
* 25407 30899
s 30900
= 30898 30901
imp 30902 89
all 30903
= 456 25407
imp 30905 89
all 30906
imp 30907 89
spec 570 603 3068
spec 20389 234 20390
mp 11912 30910 20392
mp 3463 30911 3068
mp 30908 30909 30912
* 296 298
s 30914
* 30915 5
s 30187
= 30916 30917
imp 30918 89
all 30919
imp 30920 89
imp 30921 89
all 30922
imp 30923 89
* 335 26865
* 12422 30925
+ 30926 5
* 26866 30927
= 30928 30890
imp 30929 89
all 30930
imp 30931 89
* 373 25407
* 2312 30933
+ 30934 1
spec 30922 30935 3068
* 25408 30935
* 26007 30934
s 30938
= 30937 30939
spec 30930 30934 3068
= 30928 1
* 25408 30934
+ 30943 30898
* 26866 30926
+ 30945 30889
= 30946 1
+ 30943 30901
* 26865 26865
* 26865 30949
s 30950
+ 30945 30951
= 30952 1
* 735 30934
s 30954
+ 30943 30955
* 25945 30926
s 30957
+ 30945 30958
= 30959 1
+ 25408 735
* 30961 30934
s 30962
+ 26866 25945
* 30964 30926
s 30965
* 1 30926
s 30967
= 30966 30968
= 1 26036
= 26036 1
+ 373 168
* 30972 375
s 30973
+ 335 373
* 30975 337
s 30976
= 30977 1
+ 25407 735
s 30979
= 1 30964
+ 26866 1
+ 26865 1
s 30983
= 30982 30984
spec 11 25407 3068
spec 30985 735 30986
refl 30961
law 30988
subst 30981 30961 30980 30987 30989
= 30977 193
* 30975 1
+ 789 527
= 30992 30993
+ 296 5
* 30995 1
+ 20518 59
= 30996 30997
all 30998
spec 80 373 3068
spec 30999 168 31000
spec 30994 375 31001
refl 30974
law 31003
subst 30991 30973 30979 31002 31004
subst 30978 30980 30961 30990 31005
s 15239
= 26036 31007
s 1455
= 1 30975
addS 373 17
law 31011
refl 30972
law 31013
subst 31010 30972 31009 31012 31014
= 296 193
+ 335 112
= 1 31017
refl 1455
law 31019
subst 31018 1455 127 3068 31020
refl 335
law 31022
subst 31016 127 1455 31021 31023
subst 11218 31009 30972 31015 31024
refl 26007
law 31026
subst 31008 335 30972 31025 31027
subst 30971 30974 30961 31006 31028
subst 30970 26007 30961 31029 31027
refl 30963
law 31031
subst 30969 30961 26007 31030 31032
+ 30943 30954
s 31034
+ 30945 30957
s 31036
= 31037 193
= 1 30965
* 30964 1
* 26866 1
* 25945 1
+ 31041 31042
= 31040 31043
+ 30915 5
* 31045 1
* 30915 1
+ 31047 59
= 31046 31048
all 31049
spec 80 25408 3068
spec 31050 735 31051
spec 31044 30934 31052
refl 30962
law 31054
subst 31039 30962 31034 31053 31055
refl 31035
law 31057
subst 31038 31034 30962 31056 31058
addS 30943 30954
law 31060
subst 30960 31035 30963 31059 31061
subst 30960 30963 30939 31033 31062
+ 30945 193
= 30952 31064
= 1 30957
= 30957 1
* 168 2312
* 375 30933
* 31068 31069
* 337 30925
* 1 31071
= 31072 30950
* 373 12422
= 1 31074
= 31074 1
* 373 273
* 335 25181
= 31078 789
refl 31077
law 31080
subst 31079 273 375 3068 31081
+ 30623 8402
+ 8097 31083
+ 5 31084
= 1 31078
= 31078 1
+ 5 8097
* 6836 31088
* 11210 12446
= 31090 1
+ 31088 31083
+ 12446 1
+ 17 8512
= 31093 31094
spec 13050 8097 13051
spec 31095 31083 31096
* 51 31088
* 112 31088
+ 31098 31099
* 51 12446
* 127 12446
+ 31101 31102
= 31103 1
+ 31088 31099
+ 12446 31102
= 31106 31093
= 31102 1
+ 8402 30623
spec 15788 30623 15789
* 112 8097
+ 148 31111
* 127 8511
+ 146 31113
= 31114 1
+ 8402 31111
+ 13042 31113
= 31117 13045
= 31113 1
* 5 572
* 17 2447
= 31121 70
refl 31120
law 31123
subst 31122 572 8511 12527 31124
* 8402 17
* 13042 1
* 17 8638
= 31127 31128
spec 13382 112 13383
spec 31129 17 31130
* 148 17
* 146 112
= 31133 6254
refl 31132
law 31135
subst 31134 148 8402 15792 31136
= 1 31133
* 146 1
* 127 70
= 31139 31140
spec 22221 5 22222
spec 31141 17 31142
subst 31138 31132 31111 31143 31136
subst 31119 31132 31126 31137 31144
subst 31119 31126 31120 31131 31145
subst 31119 31120 30623 31125 31146
refl 31116
law 31148
subst 31118 31111 30623 31147 31149
+ 1 31113
= 31114 31151
refl 31112
law 31153
subst 31152 148 8402 15792 31154
subst 31115 31116 31109 31150 31155
* 127 25
+ 146 8638
= 31157 31158
* 234 8
+ 10662 11543
= 31160 31161
all 31162
spec 74 112 3068
spec 31163 5 31164
spec 31159 8097 31165
subst 31108 31112 31109 31156 31166
subst 31108 31109 31083 31110 31167
refl 31105
law 31169
subst 31107 31099 31083 31168 31170
+ 1 31102
= 31103 31172
= 31101 1
* 51 8097
+ 238 31175
+ 5395 29775
= 31177 1
+ 5 31175
+ 17 29775
= 31180 25
spec 56 8097 3068
refl 31179
law 31183
subst 31181 31175 8097 31182 31184
+ 1 29775
= 31177 31186
refl 31176
law 31188
subst 31187 238 5 5401 31189
subst 31178 31179 31088 31185 31190
spec 29795 8097 29796
subst 31174 31176 31088 31191 31192
refl 31100
law 31194
subst 31173 31098 31088 31193 31195
subst 31104 31105 31092 31171 31196
spec 15947 31088 15948
subst 31091 31100 31092 31197 31198
subst 31091 31092 31085 31097 31199
* 6836 273
* 11210 25181
= 31202 15945
= 25181 1
* 6834 5
* 6836 17
= 31206 1
+ 238 69
+ 5395 572
= 31209 1
+ 5 69
+ 17 572
= 31212 25
refl 31211
law 31214
subst 31213 69 8097 8505 31215
= 31209 8627
refl 31208
law 31218
subst 31217 238 5 5401 31219
subst 31210 31211 31088 31216 31220
= 29865 29868
spec 4168 17 4169
spec 31222 5 31223
subst 31207 31208 31088 31221 31224
= 25181 5413
refl 273
law 31227
subst 31226 168 6834 6887 31228
subst 31204 31205 31088 31225 31229
refl 31201
law 31231
subst 31203 273 31088 31230 31232
* 1 25181
= 31078 31234
subst 31235 373 6836 12484 31081
subst 31087 31201 31089 31233 31236
subst 31087 31089 31085 31200 31237
subst 31086 31077 31085 31238 31081
* 6834 13040
* 6836 13043
= 31241 1
+ 8097 30623
+ 13040 31243
+ 8511 30717
+ 13043 31245
= 31246 1
+ 8402 31243
+ 5 31248
+ 13042 31245
+ 17 31250
= 31251 25
= 31250 1
+ 8097 31109
+ 13042 30717
+ 8511 31255
= 31256 8512
refl 31254
law 31258
subst 31257 31109 31083 31110 31259
+ 13042 8512
+ 8511 13045
= 31261 31262
+ 21732 8
+ 21732 1
+ 5 31265
= 31264 31266
all 31267
spec 34 8402 3068
spec 31268 8097 31269
spec 31263 30623 31270
subst 31253 31254 31084 31260 31271
refl 31249
law 31273
subst 31252 31248 31084 31272 31274
spec 13047 31243 13052
subst 31247 31249 31085 31275 31276
* 51 13040
* 17 13040
+ 31278 31279
* 51 13043
* 112 13043
+ 31281 31282
= 31283 1
+ 13040 31279
+ 13043 31282
= 31286 13044
= 31282 1
+ 69 30753
* 112 13042
+ 572 31290
= 31291 1
+ 8097 30753
+ 8511 31290
= 31294 8512
= 31290 1
* 8097 112
spec 13629 112 13630
* 572 127
= 31299 8413
refl 30763
law 31301
subst 31300 69 8097 8505 31302
= 1 31299
spec 13679 112 13680
subst 31304 30763 30753 31305 31302
subst 31296 30763 31297 31303 31306
subst 31296 31297 30623 31298 31307
refl 31293
law 31309
subst 31295 30753 30623 31308 31310
+ 1 31290
= 31291 31312
refl 31289
law 31314
subst 31313 69 8097 8505 31315
subst 31292 31293 31243 31311 31316
* 112 25
+ 572 478
= 31318 31319
spec 8641 5 8642
spec 31320 8402 31321
subst 31288 31289 31243 31317 31322
refl 31285
law 31324
subst 31287 31279 31243 31323 31325
+ 1 31282
= 31283 31327
= 31281 1
+ 238 30435
* 51 13042
+ 5395 31331
= 31332 1
+ 5 30435
+ 17 31331
= 31335 25
spec 56 8402 3068
refl 31334
law 31338
subst 31336 30435 8402 31337 31339
+ 1 31331
= 31332 31341
refl 31330
law 31343
subst 31342 238 5 5401 31344
subst 31333 31334 13040 31340 31345
spec 29795 8402 29796
subst 31329 31330 13040 31346 31347
refl 31280
law 31349
subst 31328 31278 13040 31348 31350
subst 31284 31285 31244 31326 31351
spec 31222 13040 31223
subst 31242 31280 31244 31352 31353
subst 31242 31244 31085 31277 31354
* 6834 2312
* 6836 12422
= 31357 29865
refl 31356
law 31359
subst 31358 2312 13040 15955 31360
* 1 12422
= 31074 31362
refl 31068
law 31364
subst 31363 168 6834 6887 31365
subst 31076 31356 31240 31361 31366
subst 31076 31240 31085 31355 31367
subst 31076 31085 31077 31239 31368
subst 31076 31077 25407 31082 31369
subst 31075 31068 25407 31370 31365
* 26865 1
= 31372 30950
= 1 31071
= 31071 1
* 375 373
* 31376 25407
* 337 335
* 31378 26865
* 1 26865
= 31379 31380
spec 15387 373 15388
refl 31377
law 31383
subst 31381 31376 25407 31382 31384
= 1 31379
* 31378 1
* 337 789
= 31387 31388
spec 15400 373 15401
spec 31389 25407 31390
subst 31386 31377 31069 31391 31384
subst 31375 31377 30899 31385 31392
refl 31069
law 31394
subst 31374 31069 30899 31393 31395
refl 30900
law 31397
subst 31373 30899 31069 31396 31398
subst 31073 25407 31068 31371 31399
* 12422 1
* 25945 31401
* 31074 13497
= 31402 31403
* 25991 59
* 786 13414
= 31405 31406
all 31407
* 21132 59
* 1376 70
= 31409 31410
all 31411
all 31412
spec 578 168 3068
spec 31413 375 31414
spec 31408 2312 31415
spec 31404 30933 31416
subst 31067 31070 30900 31400 31417
refl 30954
law 31419
subst 31066 30954 30900 31418 31420
refl 30948
law 31422
subst 31065 30900 30954 31421 31423
subst 30953 30956 30939 31063 31424
+ 30945 1
= 30946 31426
refl 30944
law 31428
subst 31427 30898 30901 3068 31429
subst 30947 30948 30939 31425 31430
+ 30926 1
* 26866 31432
+ 30945 31041
= 31433 31434
* 30915 8
+ 30916 31047
= 31436 31437
all 31438
spec 74 25408 3068
spec 31439 30934 31440
spec 31435 1 31441
subst 30942 30944 30939 31431 31442
mp 30940 30941 31443
intro 31444
mp 30932 30936 31445
intro 31446
mp 30924 3068 31447
intro 31448
gen 31449
mp 30904 30913 31450
intro 31451
dne 31452
mp 30897 3068 31453
intro 31454
gen 31455
mp 30821 30888 31456
intro 31457
dne 31458
mp 30818 3068 31459
intro 31460
gen 31461
mp 601 3068 31462
intro 31463
dne 31464
intro 31465
intro 31466
intro 31467
intro 31468
gen 31469
gen 31470
gen 31471
gen 31472
mp 624 30808 31473
intro 31474
* 2447 69
= 31476 1
* 112 83
* 112 69
* 127 31479
= 31480 1
* 112 8408
* 146 148
= 1 31483
spec 31141 70 31142
refl 574
law 31486
subst 31484 574 31482 31485 31487
= 31480 8638
= 31479 1
* 17 148
= 1 31491
= 31491 1
= 31491 70
refl 8408
law 31495
subst 31494 70 5413 12494 31496
subst 31493 30751 30619 30772 31497
subst 31492 8408 30619 31498 31496
* 17 64
= 31111 1
* 1 69
= 31120 59
refl 31502
law 31504
subst 31503 69 8097 8505 31505
* 5413 5
spec 30383 5 30384
* 70 5
= 31132 5413
refl 31509
law 31511
subst 31510 70 5413 12494 31512
= 1 31132
spec 13381 5 30393
subst 31514 31509 31500 31515 31512
subst 31501 31509 31507 31513 31516
subst 31501 31507 31502 31508 31517
subst 31501 31502 30619 31506 31518
= 31479 478
refl 83
law 31521
subst 31520 59 64 8417 31522
subst 31490 31500 30619 31519 31523
subst 31490 30619 8408 31499 31524
refl 31478
law 31526
subst 31489 83 8408 31525 31527
subst 31481 31482 574 31488 31528
spec 29707 59 29708
subst 31477 31478 574 31529 31530
gen 31531
gen 31532
gen 31533
gen 31534
mp 579 31475 31535
intro 31536
* 17 30285
s 31538
= 1403 31539
imp 31540 89
all 31541
imp 31542 89
s 59
* 6 31544
= 31545 565
spec 31541 31544 3068
s 64
* 193 31548
* 1 1
* 1 31550
s 31551
= 31549 31552
* 6 5
s 31554
* 25633 31555
= 31556 1
+ 31550 31551
+ 31550 31558
+ 31550 31559
+ 1 31560
+ 1 31561
+ 1 31562
+ 51 31563
+ 51 31564
* 193 193
* 193 31566
s 31567
* 6 6
* 6 31569
s 31570
= 1 31571
= 31571 1
+ 31564 51
+ 563 564
+ 563 31575
+ 563 31576
+ 5 31577
+ 5 31578
+ 5 31579
+ 51 31580
+ 31581 51
= 31582 1
+ 31563 51
+ 51 31584
+ 31580 51
+ 51 31586
= 31587 456
= 31586 1
+ 51 31562
+ 1 31590
spec 12562 31562 12564
+ 31562 51
+ 1 31593
+ 31579 51
+ 5 31595
= 31596 8
= 31595 1
+ 51 31561
+ 1 31599
spec 12562 31561 12564
+ 31561 51
+ 1 31602
+ 31578 51
+ 5 31604
= 31605 8
= 31604 1
+ 51 31560
+ 1 31608
spec 12562 31560 12564
+ 31560 51
+ 1 31611
+ 31577 51
+ 5 31613
= 31614 8
= 31613 1
+ 51 31559
+ 31550 31617
+ 563 456
+ 563 1
+ 51 31620
= 31619 31621
+ 30285 8
+ 30285 1
+ 5 31624
= 31623 31625
all 31626
spec 34 31550 3068
spec 31627 51 31628
spec 31622 31559 31629
+ 31559 51
+ 31550 31631
+ 31576 51
+ 563 31633
= 31634 31620
= 31633 1
+ 51 31558
+ 31550 31637
spec 31622 31558 31629
+ 31558 51
+ 31550 31640
+ 31575 51
+ 563 31642
= 31643 31620
= 31642 1
+ 51 31551
+ 31550 31646
spec 31622 31551 31629
+ 31551 51
+ 31550 31649
+ 564 51
+ 563 31651
= 31652 31620
+ 564 1
+ 1 564
= 31654 31655
spec 15 31551 3068
spec 31656 51 31657
refl 31650
law 31659
subst 31653 31649 31646 31658 31660
+ 31575 1
+ 563 31654
= 31662 31663
+ 30285 5
+ 31665 1
= 31666 31623
all 31667
spec 23 31550 3068
spec 31668 31551 31669
spec 31664 51 31670
subst 31645 31650 31647 31661 31671
subst 31645 31647 31637 31648 31672
refl 31641
law 31674
subst 31644 31640 31637 31673 31675
+ 31576 1
+ 563 31662
= 31677 31678
spec 31668 31558 31669
spec 31679 51 31680
subst 31636 31641 31638 31676 31681
subst 31636 31638 31617 31639 31682
refl 31632
law 31684
subst 31635 31631 31617 31683 31685
+ 31577 1
+ 563 31677
= 31687 31688
spec 31668 31559 31669
spec 31689 51 31690
subst 31616 31632 31618 31686 31691
subst 31616 31618 31608 31630 31692
refl 31612
law 31694
subst 31615 31611 31608 31693 31695
+ 31578 1
+ 5 31687
= 31697 31698
spec 22 31560 12574
spec 31699 51 31700
subst 31607 31612 31609 31696 31701
subst 31607 31609 31599 31610 31702
refl 31603
law 31704
subst 31606 31602 31599 31703 31705
+ 31579 1
+ 5 31697
= 31707 31708
spec 22 31561 12574
spec 31709 51 31710
subst 31598 31603 31600 31706 31711
subst 31598 31600 31590 31601 31712
refl 31594
law 31714
subst 31597 31593 31590 31713 31715
+ 31580 1
+ 5 31707
= 31717 31718
spec 22 31562 12574
spec 31719 51 31720
subst 31589 31594 31591 31716 31721
subst 31589 31591 31564 31592 31722
refl 31585
law 31724
subst 31588 31584 31564 31723 31725
+ 31581 1
+ 51 31717
= 31727 31728
spec 4620 31563 4621
spec 31729 51 31730
subst 31583 31585 31565 31726 31731
s 31564
= 1 31582
+ 31564 0
s 31735
+ 31581 0
s 31737
= 31738 193
add0 31564
law 31740
refl 31736
law 31742
subst 31739 31735 31564 31741 31743
addS 31564 0
law 31745
subst 31583 31736 31733 31744 31746
refl 31574
law 31748
subst 31734 31574 31733 31747 31749
= 31571 193
= 31570 1
+ 1 31550
+ 1 31753
+ 51 31754
* 456 31755
+ 5 563
+ 5 31757
+ 51 31758
* 4164 31759
= 31760 1
+ 1 31559
+ 31755 31762
+ 5 31576
+ 31759 31764
= 31765 1
+ 31754 31762
+ 51 31767
+ 31758 31764
+ 51 31769
= 31770 456
= 31769 1
+ 31753 31762
+ 1 31773
+ 31757 31764
+ 5 31775
= 31776 8
= 31775 1
+ 31550 31762
+ 1 31779
+ 563 31764
+ 5 31781
= 31782 8
+ 563 8
+ 5 31620
= 31784 31785
spec 31627 1 31628
spec 31786 31559 31787
refl 31780
law 31789
subst 31783 31779 31561 31788 31790
+ 31757 1
= 31792 31785
spec 22 31550 12574
spec 31793 31762 31794
subst 31778 31780 31562 31791 31795
refl 31774
law 31797
subst 31777 31773 31562 31796 31798
+ 31758 1
+ 5 31792
= 31800 31801
spec 22 31753 12574
spec 31802 31762 31803
subst 31772 31774 31563 31799 31804
refl 31768
law 31806
subst 31771 31767 31563 31805 31807
+ 31759 1
+ 51 31800
= 31809 31810
spec 4620 31754 4621
spec 31811 31762 31812
subst 31766 31768 31564 31808 31813
* 51 31755
* 1 31755
+ 31815 31816
* 51 31759
* 5 31759
+ 31818 31819
= 31820 1
+ 31755 31816
+ 31759 31819
= 31823 31809
= 31819 1
* 1 31754
+ 52 31826
* 5 31758
+ 13068 31828
= 31829 1
+ 1 31826
+ 5 31828
= 31832 8
= 31828 1
* 1 31753
+ 31550 31835
* 5 31757
+ 563 31837
= 31838 31620
* 5 8
+ 563 59
= 31840 31841
spec 73 1 28572
spec 31842 31550 31843
refl 31836
law 31845
subst 31839 31835 31558 31844 31846
spec 31842 31753 31843
subst 31834 31836 31559 31847 31848
refl 31831
law 31850
subst 31833 31826 31559 31849 31851
+ 1 31828
= 31829 31853
refl 31827
law 31855
subst 31854 52 1 20101 31856
subst 31830 31831 31762 31852 31857
spec 28586 31754 28587
subst 31825 31827 31762 31858 31859
refl 31822
law 31861
subst 31824 31816 31762 31860 31862
+ 1 31819
= 31820 31864
= 31818 1
* 51 31754
+ 4634 31867
* 51 31758
+ 4634 31869
= 31870 1
+ 51 31867
+ 51 31869
= 31873 456
= 31869 1
* 51 31753
+ 55 31876
* 51 31757
+ 238 31878
= 31879 1
+ 1 31876
+ 5 31878
= 31882 8
= 31878 1
* 51 31550
+ 55 31885
* 51 563
+ 238 31887
= 31888 1
+ 1 31885
+ 5 31887
= 31891 8
spec 56 31550 3068
refl 31890
law 31894
subst 31892 31885 31550 31893 31895
+ 1 31887
= 31888 31897
refl 31886
law 31899
subst 31898 55 1 22879 31900
subst 31889 31890 31753 31896 31901
spec 4656 1 4657
spec 4655 31550 31903
subst 31884 31886 31753 31902 31904
refl 31881
law 31906
subst 31883 31876 31753 31905 31907
+ 1 31878
= 31879 31909
refl 31877
law 31911
subst 31910 55 1 22879 31912
subst 31880 31881 31754 31908 31913
spec 4655 31753 31903
subst 31875 31877 31754 31914 31915
refl 31872
law 31917
subst 31874 31867 31754 31916 31918
+ 1 31869
= 31870 31920
refl 31868
law 31922
subst 31921 4634 51 4645 31923
subst 31871 31872 31755 31919 31924
spec 4652 31754 4658
subst 31866 31868 31755 31925 31926
refl 31817
law 31928
subst 31865 31815 31755 31927 31929
subst 31821 31822 31763 31863 31930
spec 4168 1 4169
spec 4167 31755 31932
subst 31761 31817 31763 31931 31933
subst 31761 31763 31564 31814 31934
* 456 31566
* 4164 31569
= 31937 4165
= 31569 1
* 456 456
* 4164 4164
= 31941 1
+ 456 31753
spec 4619 31753 30858
* 1 456
+ 4650 31945
* 51 4164
* 5 4164
+ 31947 31948
= 31949 1
+ 456 31945
+ 4164 31948
= 31952 4617
= 31948 1
+ 52 31550
+ 13068 563
+ 1 563
= 31956 31957
refl 31955
law 31959
subst 31958 52 1 20101 31960
spec 28586 1 28587
subst 31954 31955 31753 31961 31962
refl 31951
law 31964
subst 31953 31945 31753 31963 31965
+ 1 31948
= 31949 31967
= 31947 1
+ 4634 238
= 31970 1
+ 51 55
+ 51 238
= 31973 456
refl 31972
law 31975
subst 31974 55 1 22879 31976
+ 1 238
= 31970 31978
refl 4651
law 31980
subst 31979 4634 51 4645 31981
subst 31971 31972 456 31977 31982
spec 4652 1 4658
subst 31969 4651 456 31983 31984
refl 31946
law 31986
subst 31968 4650 456 31985 31987
subst 31950 31951 31943 31966 31988
spec 4167 456 31932
subst 31942 31946 31943 31989 31990
subst 31942 31943 31755 31944 31991
* 456 193
* 4164 6
= 31994 4165
refl 31993
law 31996
subst 31995 193 456 30877 31997
* 1 6
= 31569 31999
refl 31566
law 32001
subst 32000 193 456 30877 32002
subst 31939 31993 31940 31998 32003
subst 31939 31940 31755 31992 32004
refl 31936
law 32006
subst 31938 31566 31755 32005 32007
* 1 31569
= 31570 32009
refl 31567
law 32011
subst 32010 193 456 30877 32012
subst 31752 31936 31756 32008 32013
subst 31752 31756 31564 31935 32014
refl 31568
law 32016
subst 31751 31567 31564 32015 32017
subst 31573 31733 31574 31750 32018
subst 31573 31574 31565 31732 32019
subst 31572 31568 31565 32020 32017
+ 51 456
+ 51 31753
* 32022 32023
+ 51 4164
+ 51 31757
* 32025 32026
= 32027 1
+ 1 31762
+ 51 32029
+ 32023 32030
+ 5 31764
+ 51 32032
+ 32026 32033
= 32034 1
+ 31753 32030
+ 51 32036
+ 31757 32033
+ 51 32038
= 32039 456
= 32038 1
+ 31550 32030
+ 1 32042
+ 563 32033
+ 5 32044
= 32045 8
= 32044 1
+ 31550 32029
+ 51 32048
+ 563 32032
+ 51 32050
= 32051 456
= 32050 1
spec 31786 31762 31787
subst 32053 31780 31562 31791 32054
refl 32049
law 32056
subst 32052 32048 31562 32055 32057
spec 31622 32029 31629
subst 32047 32049 31590 32058 32059
refl 32043
law 32061
subst 32046 32042 31590 32060 32062
spec 31793 32030 31794
subst 32041 32043 31591 32063 32064
subst 32041 31591 31564 31592 32065
refl 32037
law 32067
subst 32040 32036 31564 32066 32068
+ 32026 1
+ 51 31792
= 32070 32071
spec 4620 31753 4621
spec 32072 32030 32073
subst 32035 32037 31565 32069 32074
* 51 32023
* 456 32023
+ 32076 32077
* 51 32026
* 4164 32026
+ 32079 32080
= 32081 1
+ 32023 32077
+ 32026 32080
= 32084 32070
= 32080 1
+ 1 31558
+ 32023 32087
+ 5 31575
+ 32026 32089
= 32090 1
+ 31753 32087
+ 51 32092
+ 31757 32089
+ 51 32094
= 32095 456
= 32094 1
+ 31550 32087
+ 1 32098
+ 563 32089
+ 5 32100
= 32101 8
spec 31786 31558 31787
refl 32099
law 32104
subst 32102 32098 31762 32103 32105
spec 31793 32087 31794
subst 32097 32099 32029 32106 32107
refl 32093
law 32109
subst 32096 32092 32029 32108 32110
spec 32072 32087 32073
subst 32091 32093 32030 32111 32112
* 1 32023
+ 32076 32114
* 5 32026
+ 32079 32116
= 32117 1
+ 32023 32114
+ 32026 32116
= 32120 32070
= 32116 1
+ 52 31835
+ 13068 31837
= 32124 1
+ 1 31835
+ 5 31837
= 32127 8
refl 32126
law 32129
subst 32128 31835 31558 31844 32130
+ 1 31837
= 32124 32132
refl 32123
law 32134
subst 32133 52 1 20101 32135
subst 32125 32126 32087 32131 32136
spec 28586 31753 28587
subst 32122 32123 32087 32137 32138
refl 32119
law 32140
subst 32121 32114 32087 32139 32141
+ 1 32116
= 32117 32143
= 32079 1
+ 4634 31876
+ 4634 31878
= 32147 1
+ 51 31876
+ 51 31878
= 32150 456
refl 32149
law 32152
subst 32151 31876 31753 31905 32153
= 32147 31909
refl 32146
law 32156
subst 32155 4634 51 4645 32157
subst 32148 32149 32023 32154 32158
spec 4652 31753 4658
subst 32145 32146 32023 32159 32160
refl 32115
law 32162
subst 32144 32076 32023 32161 32163
subst 32118 32119 32088 32142 32164
spec 4167 32023 31932
subst 32086 32115 32088 32165 32166
subst 32086 32088 32030 32113 32167
refl 32083
law 32169
subst 32085 32077 32030 32168 32170
+ 1 32080
= 32081 32172
refl 32078
law 32174
subst 32173 32076 32023 32161 32175
subst 32082 32083 32031 32171 32176
* 32025 1
+ 55 4165
= 32178 32179
spec 4168 456 4169
spec 32180 32023 32181
subst 32028 32078 32031 32177 32182
subst 32028 32031 31565 32075 32183
* 193 1
s 32185
* 32022 32186
* 32025 31555
= 32188 32178
= 31555 1
+ 31753 51
+ 31757 51
= 32192 1
+ 51 31550
+ 1 32194
spec 12562 31550 12564
+ 31550 51
+ 1 32197
+ 563 51
+ 5 32199
= 32200 8
= 31620 31957
spec 15 31550 3068
spec 32202 51 32203
refl 32198
law 32205
subst 32201 32197 32194 32204 32206
spec 31793 51 31794
subst 32193 32198 32195 32207 32208
subst 32193 32195 32023 32196 32209
s 31753
= 1 32192
+ 31753 0
s 32213
+ 31757 0
s 32215
= 32216 193
add0 31753
law 32218
refl 32214
law 32220
subst 32217 32213 31753 32219 32221
addS 31753 0
law 32223
subst 32193 32214 32211 32222 32224
refl 32191
law 32226
subst 32212 32191 32211 32225 32227
= 31555 193
= 31554 1
* 456 1
* 4164 5
= 32232 1
+ 55 31550
+ 238 563
= 32235 31957
refl 32234
law 32237
subst 32236 55 1 22879 32238
spec 4167 1 31932
subst 32233 32234 31753 32239 32240
= 31554 64
refl 32185
law 32243
subst 32242 193 456 30877 32244
subst 32230 32231 31753 32241 32245
refl 32186
law 32247
subst 32229 32185 31753 32246 32248
subst 32190 32211 32191 32228 32249
subst 32190 32191 32023 32210 32250
refl 32187
law 32252
subst 32189 32186 32023 32251 32253
* 1 31555
= 31556 32255
s 193
= 25633 1
+ 456 51
+ 4164 51
= 32260 1
+ 51 4703
+ 51 5275
= 32263 456
refl 32262
law 32265
subst 32264 4703 456 30863 32266
spec 4619 51 30858
subst 32261 32262 32022 32267 32268
s 456
= 1 32260
+ 456 0
s 32272
+ 4164 0
s 32274
= 32275 193
add0 456
law 32277
refl 32273
law 32279
subst 32276 32272 456 32278 32280
addS 456 0
law 32282
subst 32261 32273 32270 32281 32283
refl 32259
law 32285
subst 32271 32259 32270 32284 32286
= 25633 193
refl 32257
law 32289
subst 32288 193 456 30877 32290
subst 32258 32270 32259 32287 32291
subst 32258 32259 32022 32269 32292
* 32257 32186
refl 32294
law 32295
subst 32256 32257 32022 32293 32296
subst 31557 32187 32024 32254 32297
subst 31557 32024 31565 32184 32298
subst 31557 31565 31568 32021 32299
subst 31553 193 5 12300 32300
mp 31546 31547 32301
intro 32302
mp 31543 3068 32303
intro 32304
gen 32305
mp 196 12278 32306
intro 32307
dne 32308
intro 32309
gen 32310
mp 571 31537 32311
intro 32312
mp 192 18846 12225
intro 32314
gen 32315
mp 562 32313 32316
intro 32317
imp 549 89
all 32319
= 27239 17
imp 32321 89
all 32322
imp 32323 89
imp 32324 89
imp 834 32325
imp 32326 89
imp 32327 89
all 32328
imp 32329 89
* 193 5
spec 539 32331 3068
spec 32330 17 32332
imp 842 89
all 32334
imp 32335 89
spec 32334 1 3068
imp 27246 842
* 604 1
+ 32339 5
= 32340 375
imp 32341 89
all 32342
imp 32343 89
imp 32344 89
imp 25146 32345
imp 32346 89
imp 32347 25155
all 32348
= 542 337
imp 32350 89
all 32351
imp 32352 89
imp 32353 89
imp 263 32354
imp 32355 89
= 337 265
imp 32357 89
all 32358
imp 32359 89
imp 32360 89
imp 263 32361
imp 32362 89
imp 32356 32363
all 32364
all 32365
spec 553 112 3068
spec 32366 17 32367
spec 32349 5 32368
spec 32338 1 32369
mp 549 32370 3068
mp 272 32337 32371
intro 32372
mp 32336 3068 32373
intro 32374
gen 32375
mp 32320 32333 32376
intro 32377
dne 32378
gen 32379
gen 32380
gen 32381
mp 560 32318 32382
intro 32383
mp 548 3068 27385
intro 32385
dne 32386
mp 263 3068 32387
mp 546 3068 3068
intro 32389
intro 32390
mp 548 3068 32391
intro 32392
dne 32393
spec 687 1 3068
= 1 27398
subst 32396 542 127 3068 27406
subst 11953 542 265 27407 32397
mp 266 32395 32398
intro 32399
mp 689 3068 32400
intro 32401
gen 32402
mp 545 32394 32403
intro 32404
dne 32405
mp 269 32388 32406
intro 32407
intro 32408
gen 32409
gen 32410
gen 32411
gen 32412
mp 554 32384 32413
intro 32414
= 528 168
imp 32416 89
all 32417
imp 32418 89
imp 32419 89
imp 526 32420
imp 32421 89
imp 32422 89
all 32423
imp 32424 89
imp 538 32425
all 32426
= 12305 0
imp 32428 89
all 32429
imp 32430 89
imp 32431 89
imp 12304 32432
imp 32433 89
imp 32434 89
all 32435
imp 32436 89
ind 538
+ 58 0
= 32439 0
imp 32440 89
all 32441
imp 32442 89
imp 32443 89
imp 460 32444
imp 32445 89
spec 32435 0 3068
mp 460 3068 30823
* 193 0
+ 32449 0
= 32450 0
spec 32441 0 3068
* 6 0
+ 32453 0
= 32454 1
mul0 193
law 32456
add0 32449
law 32458
subst 32455 32449 0 32457 32459
mp 32451 32452 32460
intro 32461
mp 32443 32448 32462
intro 32463
mp 32446 32447 32464
intro 32465
mp 32437 32438 32466
+ 789 5
= 32468 373
imp 32469 89
all 32470
imp 32471 89
imp 32472 89
imp 12320 32473
imp 32474 89
imp 32475 89
all 32476
imp 32477 89
mp 532 3068 3068
intro 32479
intro 32480
mp 534 3068 32481
intro 32482
dne 32483
+ 20518 5
= 32485 335
imp 32486 89
all 32487
imp 32488 89
imp 32489 89
imp 12335 32490
imp 32491 89
imp 32492 89
all 32493
imp 32494 89
= 6 373
imp 32496 89
= 5571 335
imp 32498 89
all 32499
imp 32500 89
+ 789 168
= 32502 373
imp 32503 89
all 32504
imp 32505 89
imp 32506 89
imp 32501 32507
imp 32508 89
spec 32493 6 3068
imp 5269 89
imp 32511 19266
imp 5253 32512
spec 210 6 3068
spec 32513 373 32514
mp 26616 32515 3068
mp 32497 32516 3068
mp 32501 3068 32517
+ 527 6
= 32519 168
spec 32504 1 3068
+ 786 168
= 32522 1
s 528
s 27428
= 32525 193
refl 32524
law 32527
subst 32526 528 17 3068 32528
addS 527 5
law 32530
subst 32523 32524 168 32529 32531
mp 32520 32521 32532
intro 32533
mp 32506 32518 32534
intro 32535
mp 32509 32510 32536
intro 32537
mp 32495 3068 32538
intro 32539
+ 789 0
= 32541 373
imp 32542 89
all 32543
imp 32544 89
imp 32545 89
imp 11916 32546
imp 32547 89
spec 32493 0 3068
spec 460 112 3068
mp 11916 3068 32550
* 373 193
+ 32552 0
= 32553 168
spec 32543 193 3068
+ 27821 0
= 32556 1
+ 527 373
= 27667 1
+ 64 1
+ 64 168
= 32560 32561
= 1 335
= 1 168
refl 6
law 32565
subst 32564 6 373 3068 32566
subst 32563 373 6 32567 8527
+ 58 6
refl 32569
law 32570
subst 32562 6 373 32568 32571
subst 32559 32519 168 32532 32572
mulS 373 1
law 32574
add0 32552
law 32576
subst 32557 32552 32558 32575 32577
subst 32557 32558 168 32573 32578
mp 32554 32555 32579
intro 32580
mp 32545 32551 32581
intro 32582
mp 32548 32549 32583
intro 32584
mp 32495 3068 32585
intro 32586
mp 32497 32540 32587
intro 32588
dne 32589
mp 32495 3068 32590
intro 32591
gen 32592
mp 531 32484 32593
intro 32594
dne 32595
intro 32596
mp 534 3068 27559
intro 32598
dne 32599
mp 526 32597 32600
mp 32478 3068 32601
intro 32602
gen 32603
mp 537 3068 32604
intro 32605
dne 32606
intro 32607
gen 32608
mp 32427 32467 32609
gen 32610
mp 540 32415 32611
intro 32612
imp 19271 508
imp 469 32614
all 32615
imp 32616 512
imp 32617 89
imp 32618 89
imp 469 32619
imp 32620 89
imp 32621 89
all 32622
imp 32623 89
imp 520 32624
all 32625
imp 18780 508
imp 469 32627
all 32628
imp 32629 200
imp 32630 89
imp 32631 89
imp 469 32632
imp 32633 89
imp 32634 89
all 32635
imp 32636 89
ind 520
= 59 168
imp 32639 89
all 32640
imp 32641 89
imp 18780 32642
imp 469 32643
all 32644
imp 102 89
imp 32645 32646
imp 32647 89
imp 32648 89
imp 460 32649
imp 32650 89
spec 32635 193 3068
= 456 0
imp 32653 89
all 32654
imp 32655 89
spec 181 0 3068
spec 5439 1 5440
spec 5438 0 32658
mp 469 32659 3068
mp 18780 32660 3068
mp 32656 32657 32661
intro 32662
dne 32663
intro 32664
intro 32665
gen 32666
mp 32645 3068 32667
mp 102 32668 27221
intro 32669
mp 32648 32448 32670
intro 32671
mp 32651 32652 32672
intro 32673
mp 32637 32638 32674
= 8 335
imp 32676 89
all 32677
imp 32678 89
imp 32679 508
imp 469 32680
all 32681
imp 853 89
imp 32682 32683
imp 32684 89
imp 32685 89
imp 469 32686
imp 32687 89
imp 32688 89
all 32689
imp 32690 89
* 5 168
= 456 32692
imp 32693 89
all 32694
imp 32695 89
= 59 12401
imp 32697 89
all 32698
imp 32699 89
imp 19271 32700
imp 469 32701
all 32702
= 113 32692
imp 32704 89
all 32705
imp 32706 89
imp 32707 89
imp 32703 32708
imp 32709 89
imp 32710 89
imp 32696 32711
imp 32712 89
spec 32689 31999 3068
spec 476 1 3068
spec 475 6 32715
mp 469 32716 3068
spec 460 5 3068
mp 12245 32717 32718
mp 32696 3068 32719
imp 32564 89
= 70 112
imp 32722 89
all 32723
imp 32724 89
= 70 148
imp 32726 89
all 32727
imp 32728 89
imp 32725 32729
spec 489 1 3068
spec 488 5 32731
spec 32730 168 32732
imp 587 639
imp 469 32734
spec 32735 1 3068
mp 469 32736 3068
spec 491 17 30168
spec 209 168 27908
mp 19271 32739 3068
mp 32721 32740 3068
mp 526 32738 32741
mp 504 32737 32742
mp 508 32733 32743
mp 32700 3068 32744
intro 32745
= 64 32692
spec 32698 5 3068
= 5413 12401
subst 12220 1 168 3068 12222
= 527 6945
spec 66 168 3068
spec 32751 5 32752
subst 32749 168 1 32750 32753
mp 32747 32748 32754
intro 32755
mp 32700 3068 32756
intro 32757
mp 32721 32746 32758
intro 32759
dne 32760
intro 32761
intro 32762
gen 32763
mp 32703 3068 32764
= 8 32692
imp 32766 89
all 32767
imp 32768 89
spec 26415 1 26416
spec 4237 31999 32770
mp 121 32771 3068
spec 499 1 3068
spec 498 6 32773
mp 12245 32774 32718
mp 32769 32772 32775
mp 32707 32765 32776
intro 32777
mp 32710 32720 32778
intro 32779
mp 32713 32714 32780
intro 32781
intro 32782
mp 121 3068 3068
intro 32784
intro 32785
mp 513 3068 32786
intro 32787
dne 32788
mp 121 32783 32789
intro 32790
mp 511 3068 3068
intro 32792
intro 32793
mp 513 3068 32794
intro 32795
dne 32796
mp 511 32791 32797
intro 32798
mp 514 3068 3068
intro 32800
intro 32801
mp 516 3068 32802
intro 32803
dne 32804
mp 514 32799 32805
intro 32806
mp 516 3068 26582
intro 32808
dne 32809
mp 469 32807 32810
intro 32811
mp 517 32812 3068
mp 32691 3068 32813
intro 32814
gen 32815
mp 519 3068 32816
intro 32817
dne 32818
intro 32819
gen 32820
mp 32626 32675 32821
gen 32822
mp 522 32613 32823
intro 32824
+ 8618 1
= 32826 69
imp 32827 89
all 32828
imp 32829 89
= 25 8618
imp 32831 89
all 32832
imp 32833 89
= 113 8620
imp 32835 89
all 32836
imp 32837 89
+ 8620 1
= 32839 5
imp 32840 89
all 32841
imp 32842 89
imp 32843 121
imp 32838 32844
spec 4238 13068 4239
spec 32845 59 32846
= 5 13068
spec 9466 13068 9467
= 1 8618
refl 13068
law 32851
subst 32850 13068 5 13073 32852
mp 32848 32849 32853
mp 32834 32847 32854
= 32839 148
imp 32856 89
all 32857
imp 32858 89
imp 469 32859
imp 11100 32860
= 147 2457
imp 32862 89
all 32863
imp 32864 89
imp 108 32865
imp 11104 32866
all 32867
= 11115 148
imp 32869 89
all 32870
imp 32871 89
imp 108 32872
imp 5518 32873
all 32874
all 32875
spec 157 5 3068
spec 32876 5 32877
spec 32868 51 32878
spec 32861 1 32879
mp 5353 32880 5381
mp 469 32881 3068
mp 32830 32855 32882
intro 32883
gen 32884
gen 32885
mp 500 32825 32886
intro 32887
+ 5279 1
= 32889 5275
imp 32890 89
all 32891
imp 32892 89
= 9844 18
imp 32894 89
all 32895
imp 32896 89
imp 32897 4235
all 32898
spec 166 5 3068
spec 32899 1 32900
spec 164 51 32901
= 169 5275
imp 32903 89
all 32904
imp 32905 89
= 32889 168
imp 32907 89
all 32908
imp 32909 89
+ 6870 1
= 32911 373
imp 32912 89
all 32913
imp 32914 89
= 32911 5
imp 32916 89
all 32917
imp 32918 89
imp 5253 32919
imp 32915 32920
+ 11219 1
= 32922 17
imp 32923 89
all 32924
imp 32925 89
= 32922 5
imp 32927 89
all 32928
imp 32929 89
imp 108 32930
imp 32926 32931
all 32932
spec 125 5275 3068
spec 32933 6 32934
spec 32921 4703 32935
= 5275 6
imp 5281 32919
spec 110 5275 3068
spec 32938 6 32939
subst 32564 6 4164 5306 32566
subst 5281 4164 6 32941 5278
mp 32937 32940 32942
mp 32910 32936 32943
= 7 5275
imp 32945 89
all 32946
imp 32947 89
imp 186 5253
imp 11961 32949
spec 5262 193 5265
spec 32950 4703 32951
mp 173 32952 3068
= 193 4703
imp 30861 186
spec 110 193 3068
spec 32955 4703 32956
subst 30864 4703 456 30863 30875
subst 30861 456 4703 32958 30877
mp 32954 32957 32959
mp 32948 32953 32960
mp 32906 32944 32961
mp 32893 32902 32962
intro 32963
gen 32964
gen 32965
mp 493 32888 32966
intro 32967
= 8638 572
imp 32969 89
all 32970
imp 32971 89
* 112 64
= 32973 69
spec 32970 64 3068
* 127 8097
= 32976 1
* 478 5
* 2457 17
= 32979 5413
refl 32978
law 32981
subst 32980 478 17 3068 32982
= 1 32979
spec 22221 1 22222
spec 13340 5 32985
subst 32984 32978 32973 32986 32982
subst 32977 32978 69 32983 32987
mp 32974 32975 32988
intro 32989
mp 32972 3068 32990
intro 32991
gen 32992
mp 481 3068 32993
intro 32994
dne 32995
intro 32996
gen 32997
gen 32998
gen 32999
mp 490 32968 33000
intro 33001
+ 4634 1
= 33003 69
imp 33004 89
all 33005
imp 33006 89
= 456 4634
imp 33008 89
all 33009
imp 33010 89
= 33003 5
imp 33012 89
all 33013
imp 33014 89
imp 33015 469
imp 33011 33016
spec 5439 4634 5440
spec 33017 59 33018
= 51 4634
= 51 1
imp 33021 469
spec 110 51 3068
spec 33022 4634 33023
= 1 4634
refl 4634
law 33026
subst 33025 4634 51 4645 33027
mp 33020 33024 33028
mp 33011 33019 33029
= 33003 148
imp 33031 89
all 33032
imp 33033 89
imp 469 33034
imp 716 33035
= 28089 2457
imp 33037 89
all 33038
imp 33039 89
imp 108 33040
imp 583 33041
all 33042
spec 28104 5 28105
spec 33043 51 33044
spec 33036 1 33045
mp 465 33046 3068
mp 469 33047 3068
mp 33007 33030 33048
intro 33049
intro 33050
gen 33051
gen 33052
mp 477 33002 33053
intro 33054
gen 12251
mp 461 33055 33056
intro 33057
= 51 245
imp 33059 89
all 33060
imp 33061 89
imp 33062 89
imp 243 33063
imp 33064 89
= 51 265
imp 33066 89
all 33067
imp 33068 89
imp 33069 89
imp 263 33070
imp 33071 89
= 51 284
imp 33073 89
all 33074
imp 33075 89
imp 33076 89
imp 282 33077
imp 33078 89
imp 33072 33079
imp 440 33080
all 33081
all 33082
imp 33065 89
imp 33083 33084
imp 33085 89
imp 33086 89
imp 33065 33087
imp 33088 89
imp 33089 89
all 33090
imp 33091 89
spec 453 51 3068
s 4634
= 237 33094
imp 33095 89
all 33096
imp 33097 89
* 1 33094
+ 33099 51
= 51 33100
imp 33101 89
all 33102
imp 33103 89
imp 33104 89
imp 33098 33105
imp 33106 89
* 168 51
s 33108
= 7 33109
imp 33110 89
all 33111
imp 33112 89
* 1 33109
+ 33114 5
= 51 33115
imp 33116 89
all 33117
imp 33118 89
imp 33119 89
imp 33113 33120
imp 33121 89
* 276 51
s 33123
= 275 33124
imp 33125 89
all 33126
imp 33127 89
* 1 33124
+ 33129 273
= 51 33130
imp 33131 89
all 33132
imp 33133 89
imp 33134 89
imp 33128 33135
imp 33136 89
imp 33122 33137
imp 440 33138
all 33139
all 33140
imp 33107 89
imp 33141 33142
imp 33143 89
imp 33144 89
imp 33107 33145
imp 33146 89
spec 33090 51 3068
+ 236 0
= 33149 33094
spec 33096 0 3068
= 33149 1
= 1 33094
= 33094 1
= 33094 193
refl 33094
law 33156
subst 33155 4634 51 4645 33157
subst 33154 236 4139 4190 33158
subst 33153 33094 4139 33159 33157
+ 4139 0
add0 4139
law 33162
= 33149 6264
refl 33149
law 33165
subst 33164 236 4139 4190 33166
subst 33152 33161 4139 33163 33167
subst 33152 4139 33094 33160 33168
mp 33150 33151 33169
intro 33170
mp 33098 3068 33171
* 0 33094
+ 33173 51
= 51 33174
spec 33102 0 3068
= 1 33174
= 33174 1
+ 0 51
spec 3 51 3068
= 33174 4703
= 33173 1
* 0 4139
spec 49 4139 3068
= 33173 48
refl 33173
law 33186
subst 33185 33094 4139 33159 33187
subst 33182 33183 0 33184 33188
refl 33174
law 33190
subst 33181 33173 0 33189 33191
subst 33178 33179 51 33180 33192
subst 33177 33174 51 33193 33191
mp 33175 33176 33194
intro 33195
mp 33104 33172 33196
intro 33197
mp 33107 3068 33198
mp 33141 3068 26660
mp 33107 33200 33198
intro 33201
mp 33144 33199 33202
intro 33203
mp 33147 33148 33204
intro 33205
mp 33092 33093 33206
intro 33207
mp 455 33058 33208
intro 33209
mp 232 3068 16057
spec 5262 1 5265
spec 29953 5 33212
mp 186 33213 3068
mp 204 33214 3068
mp 19854 26646 33215
intro 33216
dne 33217
intro 33218
mp 430 33211 33219
intro 33220
intro 33221
gen 33222
gen 33223
mp 436 33210 33224
intro 33225
imp 117 89
= 221 220
* 112 193
= 220 33229
imp 33230 19311
imp 1770 33231
= 33229 221
imp 33233 2463
imp 4235 33234
all 33235
spec 226 5 3068
spec 33236 17 33237
spec 33232 1 33238
imp 32683 587
spec 206 17 3068
spec 33240 5 33241
mp 33227 33242 3068
mp 598 33239 33243
* 112 6
= 1 33245
refl 220
law 33247
subst 33246 220 221 3068 33248
mp 33228 33244 33249
subst 2424 5 17 33250 5086
mp 37 3068 33251
intro 33252
= 33229 220
imp 33254 19309
imp 132 33255
* 127 193
= 33257 221
imp 33258 11726
imp 6291 33259
all 33260
spec 226 17 3068
spec 33261 5 33262
spec 33256 1 33263
mp 117 33264 3068
mp 222 33265 3068
mp 37 3068 33266
intro 33267
mp 33227 33253 33268
intro 33269
dne 33270
intro 33271
gen 33272
gen 33273
gen 33274
mp 230 33226 33275
intro 33276
= 31999 0
= 127 128
= 1 9383
refl 6873
law 33281
subst 33280 6873 112 9602 33282
subst 33279 0 1 12223 33283
subst 8498 113 17 3068 33284
intro 33285
= 32560 0
= 8510 0
imp 33288 191
spec 218 64 3068
spec 33289 1 33290
+ 8097 5
= 33292 1
= 1 32692
mulS 1 5
law 33295
refl 31999
law 33297
subst 33294 31999 32560 33296 33298
subst 33293 31999 0 3068 33299
mp 33287 33291 33300
mp 191 33286 33301
intro 33302
+ 33245 31999
+ 33245 0
= 33304 33305
+ 1 32692
= 33307 6264
= 32692 0
imp 33308 33309
+ 1 12401
= 33311 13
= 12401 5
imp 33312 33313
all 33314
spec 46 31999 3068
spec 33315 0 33316
spec 33310 33245 33317
* 127 168
+ 33319 32692
= 33320 1
* 113 6
* 5360 168
= 33323 1
+ 33319 0
= 1 33325
add0 33245
law 33327
refl 33305
law 33329
subst 33326 33305 33245 33328 33330
= 1 33319
refl 33245
law 33333
subst 33332 33245 2693 3068 33334
subst 8612 33245 33305 33331 33335
= 33323 2313
refl 33322
law 33338
subst 33337 113 17 3068 33339
subst 33324 2693 33305 33336 33340
+ 8402 112
+ 64 33342
+ 1 33343
= 1 33323
* 6866 4164
* 12502 6834
= 33347 1
+ 1 64
+ 33349 33342
+ 31088 1
+ 5 8510
= 33351 33352
spec 22 64 12574
spec 33353 33342 33354
* 1 4164
* 112 4164
+ 33356 33357
* 5 6834
* 127 6834
+ 33359 33360
= 33361 1
+ 33349 33357
+ 31088 33360
= 33364 33351
= 33360 1
+ 112 8402
spec 12469 8402 12470
+ 8620 148
* 127 51
+ 33370 146
= 33371 1
+ 112 148
+ 127 146
= 33374 128
refl 33373
law 33376
subst 33375 148 8402 15792 33377
= 33371 15939
spec 53 112 3068
refl 33369
law 33381
subst 33379 8620 112 33380 33382
subst 33372 33373 33367 33378 33383
* 127 456
+ 33370 8638
= 33385 33386
spec 31163 51 31164
spec 33387 5 33388
subst 33366 33369 33367 33384 33389
subst 33366 33367 33342 33368 33390
refl 33363
law 33392
subst 33365 33357 33342 33391 33393
+ 1 33360
= 33361 33395
= 33359 1
+ 52 64
+ 13068 8097
= 33399 8500
refl 33398
law 33401
subst 33400 52 1 20101 33402
spec 28586 5 28587
subst 33397 33398 33349 33403 33404
refl 33358
law 33406
subst 33396 33356 33349 33405 33407
subst 33362 33363 33350 33394 33408
spec 12533 4164 12535
subst 33348 33358 33350 33409 33410
subst 33348 33350 33344 33355 33411
* 6866 6
* 12502 168
= 33414 12531
refl 33413
law 33416
subst 33415 6 4164 5306 33417
subst 33337 113 6866 12598 33339
subst 33324 33413 33346 33418 33419
subst 33324 33346 33344 33412 33420
subst 33345 33322 33344 33421 33339
+ 33342 33349
+ 13042 127
+ 33424 31088
= 33425 1
+ 64 112
+ 1 33427
+ 8402 33428
+ 8097 127
+ 5 33430
+ 13042 33431
= 33432 1
+ 8402 33427
+ 1 33434
+ 13042 33430
+ 5 33436
= 33437 8
+ 13042 8510
+ 8097 13045
= 33439 33440
spec 31268 64 31269
spec 33441 112 33442
refl 33435
law 33444
subst 33438 33434 33343 33443 33445
spec 31268 1 31269
spec 30318 33427 33447
subst 33433 33435 33344 33446 33448
+ 112 33349
+ 8402 33450
+ 127 31088
+ 13042 33452
= 33453 13045
= 33452 1
+ 112 64
+ 1 33456
+ 127 8097
+ 5 33458
= 33459 8
spec 12469 64 12470
refl 33457
law 33462
subst 33460 33456 33427 33461 33463
spec 6849 64 28894
subst 33455 33457 33428 33464 33465
refl 33451
law 33467
subst 33454 33450 33428 33466 33468
+ 33424 1
+ 13042 128
= 33470 33471
+ 21732 5
+ 33473 1
= 33474 31264
all 33475
spec 23 8402 3068
spec 33476 112 33477
spec 33472 33349 33478
subst 33426 33451 33429 33469 33479
subst 33426 33429 33344 33449 33480
+ 33342 31999
+ 33424 32692
= 33483 33470
= 32692 1
= 32692 59
subst 33486 6 4164 5306 33298
subst 33485 33356 33349 33405 33487
refl 33482
law 33489
subst 33484 31999 33349 33488 33490
= 33320 33307
= 33319 1
= 33319 8638
subst 33494 6 4164 5306 33334
subst 33493 33357 33342 33391 33495
refl 33304
law 33497
subst 33492 33245 33342 33496 33498
subst 33321 33482 33423 33491 33499
subst 33321 33423 33344 33481 33500
subst 33321 33344 33322 33422 33501
subst 33321 33322 33305 33341 33502
mp 33306 33318 33503
mp 33278 33303 33504
mp 19309 3068 33505
intro 33506
gen 33507
mp 116 3068 33508
intro 33509
dne 33510
intro 33511
intro 33512
gen 33513
gen 33514
gen 33515
mp 227 33277 33516
intro 33517
+ 5 193
= 33519 0
= 193 0
imp 33520 33521
imp 217 33522
all 33523
= 6264 0
imp 33525 231
ind 217
mp 33526 33527 16057
= 9 0
nz 8
law 33530
s 18
= 33532 1
+ 17 6
= 1 33534
addS 5 1
law 33536
refl 33519
law 33538
subst 33535 33519 9 33537 33539
subst 33533 33519 0 3068 33540
mp 33529 33531 33541
intro 33542
dne 33543
intro 33544
intro 33545
gen 33546
mp 33524 33528 33547
gen 33548
mp 219 33518 33549
intro 33550
spec 25620 1 25621
mp 108 33552 3068
mp 187 33553 3068
mp 186 33213 33554
mp 204 33555 3068
mp 19854 26646 33556
intro 33557
dne 33558
intro 33559
intro 33560
gen 33561
gen 33562
mp 215 33551 33563
intro 33564
spec 1763 1 3068
= 19322 1
= 1 133
refl 135
law 33569
subst 33568 135 17 3068 33570
subst 2405 17 135 33571 7302
= 19322 128
+ 112 193
+ 127 6
= 1 33575
= 33575 1
+ 127 4164
= 33578 1
+ 51 5360
= 33580 456
refl 6845
law 33582
subst 33581 113 6866 12598 33583
+ 127 456
+ 51 128
= 33585 33586
spec 28886 51 28887
spec 33587 1 33588
subst 33579 6845 12500 33584 33589
= 33575 128
refl 33574
law 33592
subst 33591 193 456 30877 33593
subst 33577 6844 12500 33590 33594
subst 33576 33574 12500 33595 33593
+ 11210 5
= 33597 1
+ 11210 1
= 33599 33586
spec 4620 112 4621
spec 33600 1 33601
subst 33598 6845 12500 33584 33602
= 19322 13
refl 374
law 33605
subst 33604 373 6836 12484 33606
subst 33567 6857 12500 33603 33607
subst 33567 12500 33574 33596 33608
subst 33573 193 5 12300 33609
subst 33567 135 17 33572 33610
mp 1728 33566 33611
intro 33612
mp 1765 3068 33613
intro 33614
gen 33615
mp 196 18847 33616
intro 33617
dne 33618
mp 1731 3068 33619
intro 33620
= 112 113
= 1 6873
refl 5284
law 33624
subst 33623 5284 17 6877 33625
subst 33622 0 1 12223 33626
subst 11707 25 5 3068 33627
mp 37 3068 33628
intro 33629
dne 33630
mp 1731 3068 33631
intro 33632
mp 192 33621 33633
intro 33634
dne 33635
mp 1731 3068 33636
intro 33637
gen 33638
mp 107 3068 33639
intro 33640
dne 33641
intro 33642
intro 33643
gen 33644
gen 33645
mp 211 33565 33646
intro 33647
imp 1314 19239
all 33649
imp 206 33650
all 33651
imp 97 89
imp 33653 18780
all 33654
ind 206
mp 97 3068 7304
intro 33657
dne 33658
intro 33659
gen 33660
mp 33655 33656 33661
spec 175 1 3068
spec 174 17 33663
spec 33240 1 3068
imp 853 11940
spec 175 17 3068
spec 33666 1 33667
mp 121 33668 3068
subst 5259 193 5 12300 33669
mp 1731 3068 33670
intro 33671
mp 512 33665 33672
mp 504 33664 33673
subst 32679 193 5 12300 33674
mp 18693 3068 33675
intro 33676
gen 33677
mp 196 18847 33678
intro 33679
dne 33680
mp 19239 3068 33681
intro 33682
spec 97 6 3068
subst 19271 0 1 12223 33684
mp 19239 3068 33685
intro 33686
mp 192 33683 33687
intro 33688
dne 33689
intro 33690
gen 33691
intro 33692
gen 33693
mp 33652 33662 33694
mp 207 33648 33695
intro 33696
imp 33521 89
= 6 193
imp 33699 89
all 33700
imp 33701 89
imp 33698 33702
imp 198 33703
all 33704
imp 231 89
= 0 193
imp 33707 89
all 33708
imp 33709 89
imp 33706 33710
ind 198
mp 231 3068 3995
intro 33713
dne 33714
intro 33715
mp 33711 33712 33716
= 193 193
spec 33700 1 3068
refl 193
law 33720
mp 33718 33719 33721
intro 33722
intro 33723
intro 33724
gen 33725
mp 33705 33717 33726
mp 199 33697 33727
intro 33728
spec 110 1 3068
spec 109 5 33730
subst 2424 5 1 3068 5086
mp 12220 33731 33732
mp 204 33214 33733
mp 19854 26646 33734
intro 33735
intro 33736
gen 33737
gen 33738
mp 190 33729 33739
intro 33740
nz 1
law 33742
= 33519 5282
+ 1 6
= 33745 6264
= 6 0
imp 33746 33747
+ 1 168
= 33749 13
= 168 5
imp 33750 33751
all 33752
spec 46 193 3068
spec 33753 0 33754
spec 33748 5 33755
= 33534 1
= 1 5284
refl 5282
law 33759
subst 33758 5282 5 5288 33760
subst 30837 5 5282 33761 3068
+ 17 4164
= 33763 1
+ 17 456
= 33765 30846
spec 28731 51 28732
spec 33766 1 33767
subst 33764 4618 30834 30844 33768
= 33534 25
subst 33770 193 456 30877 33539
subst 33757 12561 30834 33769 33771
subst 33757 30834 7 30856 33772
subst 33757 7 5282 33762 33773
mp 33744 33756 33774
mp 33521 33743 33775
mp 89 3068 33776
intro 33777
gen 33778
mp 179 3068 33779
intro 33780
dne 33781
intro 33782
gen 33783
mp 182 33741 33784
intro 33785
spec 11959 1 3068
= 18629 193
= 1 135
refl 25
law 33790
subst 33789 25 5 3068 33791
subst 2424 5 25 33792 5086
= 18629 1
+ 51 42
s 25
= 1 18630
= 18630 1
+ 42 51
+ 5 112
+ 33800 51
= 33801 1
+ 1 6834
spec 12562 17 12564
+ 1 5279
+ 5 6870
= 33806 8
refl 33805
law 33808
subst 33807 5279 6834 6869 33809
+ 33800 1
= 33811 28729
spec 22 17 12574
spec 33812 51 33813
subst 33802 33805 33803 33810 33814
subst 33802 33803 33795 33804 33815
s 42
= 1 33801
+ 42 0
s 33819
+ 33800 0
s 33821
= 33822 193
add0 42
law 33824
refl 33820
law 33826
subst 33823 33819 42 33825 33827
addS 42 0
law 33829
subst 33802 33820 33817 33828 33830
refl 33799
law 33832
subst 33818 33799 33817 33831 33833
= 18630 193
spec 6867 1 6868
refl 33796
law 33837
subst 33835 25 42 33836 33838
subst 33798 33817 33799 33834 33839
subst 33798 33799 33795 33816 33840
subst 33797 33796 33795 33841 33838
+ 6836 5
= 33843 1
+ 51 135
= 33845 456
refl 30846
law 33847
subst 33846 25 42 33836 33848
spec 6858 1 6859
subst 33844 30846 33795 33849 33850
= 18629 13
refl 169
law 33853
subst 33852 168 6834 6887 33854
subst 33794 30845 33795 33851 33855
subst 33794 33795 33796 33842 33856
subst 33788 25 5 33793 33857
mp 170 33787 33858
intro 33859
mp 11961 3068 33860
intro 33861
gen 33862
mp 107 3068 33863
intro 33864
dne 33865
intro 33866
gen 33867
gen 33868
mp 176 33786 33869
intro 33870
+ 113 5
= 33872 18
= 9844 113
= 5360 112
imp 33874 33875
= 2563 8
= 2146 5
imp 33877 33878
all 33879
spec 40 113 3068
spec 33880 17 33881
spec 33876 5 33882
+ 5360 17
= 33884 1
+ 1 33800
+ 133 5
= 1 33887
= 33887 1
+ 17 127
+ 33890 5
= 33891 1
+ 5 6866
spec 32 112 28747
+ 17 5360
= 33895 25
refl 28729
law 33897
subst 33896 113 6866 12598 33898
+ 33890 1
+ 17 128
= 33900 33901
spec 13050 112 13051
spec 33902 1 33903
subst 33892 28729 33893 33899 33904
subst 33892 33893 33886 33894 33905
= 33887 13
spec 12469 5 12470
refl 159
law 33909
subst 33907 135 33800 33908 33910
subst 33889 33811 33886 33906 33911
subst 33888 159 33886 33912 33910
+ 6866 5
+ 12502 17
= 33915 1
+ 1 135
+ 5 133
= 33918 8
refl 33917
law 33920
subst 33919 135 33800 33908 33921
spec 12573 5 12575
subst 33916 33917 33886 33922 33923
= 33884 42
refl 33872
law 33926
subst 33925 113 6866 12598 33927
subst 33885 33914 33886 33924 33928
subst 33885 33886 159 33913 33929
subst 33885 159 18 3068 33930
mp 33873 33883 33931
mp 114 17197 33932
intro 33933
mp 132 3068 33934
intro 33935
gen 33936
mp 162 3068 33937
intro 33938
dne 33939
intro 33940
gen 33941
gen 33942
gen 33943
mp 167 33871 33944
intro 33945
= 15870 146
imp 33947 89
all 33948
imp 33949 89
= 15882 15718
imp 33951 89
all 33952
imp 33953 89
+ 8402 8638
+ 15718 33955
= 33956 146
spec 33952 33955 3068
+ 13042 64
+ 15736 33959
= 33960 6254
= 1 8767
refl 698
law 33963
subst 33962 698 127 3068 33964
subst 11541 127 698 33965 12070
* 8767 5
+ 13042 33967
+ 15736 33968
* 8767 1
= 33969 33970
subst 12426 113 17 3068 12440
subst 2405 17 113 33972 7302
= 33969 1
+ 8402 21732
+ 12123 33975
+ 64 33976
* 698 113
* 8767 5360
= 1 33979
= 33979 1
* 11141 6866
+ 17 375
* 33983 12502
= 33984 1
+ 64 8402
+ 12123 21732
+ 33986 33987
+ 8097 13042
+ 15410 21749
+ 33989 33990
= 33991 1
+ 8402 33987
+ 64 33993
+ 13042 33990
+ 8097 33995
= 33996 8510
+ 13042 28416
+ 15410 13045
= 33998 33999
spec 31268 12123 31269
spec 34000 21732 34001
refl 33994
law 34003
subst 33997 33993 33976 34002 34004
+ 33989 1
= 34006 33440
spec 23331 8402 23332
spec 34007 33987 34008
subst 33992 33994 33977 34005 34009
* 5 6866
* 234 6866
+ 34011 34012
* 17 12502
* 375 12502
+ 34014 34015
= 34016 1
+ 33986 34012
+ 33989 34015
= 34019 34006
= 34015 1
+ 11543 15718
+ 11737 15736
= 34023 1
+ 12123 15718
+ 15410 15736
= 34026 28416
refl 34025
law 34028
subst 34027 15718 21732 22228 34029
+ 1 15736
= 34023 34031
refl 34022
law 34033
subst 34032 11543 12123 22272 34034
subst 34024 34025 33987 34030 34035
* 375 8
+ 11737 13335
= 34037 34038
spec 13535 1 13536
spec 34039 112 34040
subst 34021 34022 33987 34036 34041
refl 34018
law 34043
subst 34020 34012 33987 34042 34044
+ 1 34015
= 34016 34046
= 34014 1
+ 59 8402
+ 69 13042
= 34050 13071
refl 34049
law 34052
subst 34051 59 64 8417 34053
spec 72 112 22863
subst 34048 34049 33986 34054 34055
refl 34013
law 34057
subst 34047 34011 33986 34056 34058
subst 34017 34018 33988 34045 34059
* 33983 1
+ 70 13335
= 34061 34062
spec 13098 234 13099
spec 34063 6866 34064
subst 33985 34013 33988 34060 34065
subst 33985 33988 33977 34010 34066
* 11141 113
* 33983 5360
= 34069 34061
refl 34068
law 34071
subst 34070 113 6866 12598 34072
* 1 5360
= 33979 34074
spec 4101 5 4102
refl 33978
law 34077
subst 34075 698 11141 34076 34078
subst 33981 34068 33982 34073 34079
subst 33981 33982 33977 34067 34080
subst 33980 33978 33977 34081 34078
+ 12123 8402
+ 64 34083
+ 21732 34084
+ 15410 13042
+ 8097 34086
+ 21749 34087
= 34088 1
+ 21732 34083
+ 64 34090
+ 21749 34086
+ 8097 34092
= 34093 8510
= 34092 1
+ 21732 8402
+ 12123 34096
+ 21749 13042
+ 15410 34098
= 34099 28416
+ 21749 1
+ 1 21749
= 34101 34102
spec 15 21732 3068
spec 34103 8402 34104
refl 34097
law 34106
subst 34100 34096 33975 34105 34107
+ 21749 28416
+ 15410 34101
= 34109 34110
+ 13293 8
+ 13293 1
+ 5 34113
= 34112 34114
all 34115
spec 34 21732 3068
spec 34116 12123 34117
spec 34111 8402 34118
subst 34095 34097 33976 34108 34119
refl 34091
law 34121
subst 34094 34090 33976 34120 34122
+ 21749 8510
+ 8097 34101
= 34124 34125
spec 34116 64 34117
spec 34126 34083 34127
subst 34089 34091 33977 34123 34128
* 698 1
+ 8402 34130
+ 21732 34131
+ 21749 33968
= 34133 34101
= 33968 1
+ 64 12123
+ 8402 34136
+ 8097 15410
+ 13042 34138
= 34139 1
+ 8402 12123
+ 64 34141
+ 13042 15410
+ 8097 34143
= 34144 8510
spec 15788 12123 15789
refl 34142
law 34147
subst 34145 34141 34083 34146 34148
spec 33441 12123 33442
subst 34140 34142 34084 34149 34150
= 33968 13045
= 33967 1
* 11141 1
* 33983 5
= 34155 1
+ 59 11543
+ 69 11737
= 34158 1
+ 64 11543
+ 8097 11737
= 34161 8510
refl 34160
law 34163
subst 34162 11543 12123 22272 34164
= 34158 22877
refl 34157
law 34167
subst 34166 59 64 8417 34168
subst 34159 34160 34136 34165 34169
spec 34063 1 34064
subst 34156 34157 34136 34170 34171
= 33967 64
refl 34130
law 34174
subst 34173 698 11141 34076 34175
subst 34153 34154 34136 34172 34176
refl 34131
law 34178
subst 34152 34130 34136 34177 34179
subst 34135 34137 34084 34151 34180
refl 34132
law 34182
subst 34134 34131 34084 34181 34183
+ 1 33968
= 33969 34185
+ 15718 34131
refl 34187
law 34188
subst 34186 15718 21732 22228 34189
subst 33974 34132 34085 34184 34190
subst 33974 34085 33977 34129 34191
subst 33974 33977 33978 34082 34192
subst 33971 113 17 33973 34193
subst 33961 698 127 33966 34194
mp 33957 33958 34195
intro 34196
mp 33954 3068 34197
intro 34198
gen 34199
mp 116 3068 34200
intro 34201
dne 34202
mp 33950 3068 34203
intro 34204
gen 34205
mp 131 3068 34206
intro 34207
dne 34208
intro 34209
intro 34210
gen 34211
gen 34212
gen 34213
gen 34214
mp 158 33946 34215
intro 34216
+ 1033 1
= 34218 133
imp 34219 89
all 34220
imp 34221 89
+ 18409 1
= 34223 1033
imp 34224 89
all 34225
imp 34226 89
+ 1033 8
= 34228 133
spec 34225 8 3068
+ 18409 18
= 34231 6866
= 34231 8768
= 34231 1
+ 112 234
+ 5 34235
+ 1 34236
+ 698 113
+ 8767 5360
= 1 34239
= 34239 1
+ 11141 6866
+ 33983 12502
= 34243 1
+ 1 34235
+ 5 34245
spec 32 34235 28747
+ 234 6866
+ 5 34248
+ 375 12502
+ 17 34250
= 34251 25
= 34250 1
+ 1 1033
+ 5 18409
= 34255 8
spec 4101 112 4102
refl 34254
law 34258
subst 34256 1033 34235 34257 34259
spec 4091 1 4092
spec 11247 112 34261
subst 34253 34254 34245 34260 34262
refl 34249
law 34264
subst 34252 34248 34245 34263 34265
+ 33983 1
+ 17 1104
= 34267 34268
spec 13050 234 13051
spec 34269 6866 34270
subst 34244 34249 34246 34266 34271
subst 34244 34246 34237 34247 34272
+ 11141 113
+ 33983 5360
= 34275 34267
refl 34274
law 34277
subst 34276 113 6866 12598 34278
+ 1 5360
= 34239 34280
refl 34238
law 34282
subst 34281 698 11141 34076 34283
subst 34241 34274 34242 34279 34284
subst 34241 34242 34237 34273 34285
subst 34240 34238 34237 34286 34283
+ 34235 13
+ 127 375
+ 34289 13035
= 34290 1
+ 1 11141
+ 112 34292
+ 5 33983
+ 127 34294
= 34295 1
+ 112 11141
+ 1 34297
+ 127 33983
+ 5 34299
= 34300 8
+ 127 25
= 34302 33901
spec 28886 5 28887
spec 34303 234 34304
refl 34298
law 34306
subst 34301 34297 34236 34305 34307
spec 6849 11141 28894
subst 34296 34298 34237 34308 34309
+ 234 13
+ 112 34311
+ 375 13035
+ 127 34313
= 34314 128
= 34313 1
+ 1 698
+ 5 8767
= 34318 8
refl 34317
law 34320
subst 34319 698 11141 34076 34321
spec 11247 5 34261
subst 34316 34317 34292 34322 34323
refl 34312
law 34325
subst 34315 34311 34292 34324 34326
+ 34289 1
+ 127 1104
= 34328 34329
= 8694 28883
all 34331
spec 23 112 3068
spec 34332 234 34333
spec 34330 13 34334
subst 34291 34312 34293 34327 34335
subst 34291 34293 34237 34310 34336
+ 34235 8
+ 34289 18
= 34339 34328
refl 34338
law 34341
subst 34340 8 13 28689 34342
+ 1 18
= 34231 34344
refl 34228
law 34346
subst 34345 1033 34235 34257 34347
subst 34234 34338 34288 34343 34348
subst 34234 34288 34237 34337 34349
subst 34234 34237 34238 34287 34350
subst 34233 113 17 33973 34351
subst 34232 698 127 33966 34352
mp 34229 34230 34353
intro 34354
mp 34227 3068 34355
intro 34356
gen 34357
mp 116 3068 34358
intro 34359
dne 34360
mp 34222 3068 34361
intro 34362
gen 34363
mp 131 3068 34364
intro 34365
dne 34366
intro 34367
intro 34368
gen 34369
gen 34370
gen 34371
gen 34372
mp 145 34217 34373
intro 34374
= 6847 17
spec 5516 8 3068
+ 234 18
= 34378 1
= 34378 13
= 1 2146
subst 34381 5360 112 3068 26262
subst 11477 112 5360 34382 19048
+ 1 12502
+ 2146 5
= 1 34385
= 34385 1
+ 9825 5
= 34388 1
+ 5 11170
spec 32 127 28747
+ 17 698
= 34392 25
refl 6848
law 34394
subst 34393 128 11170 11174 34395
+ 17 2372
= 18204 34397
spec 13050 127 13051
spec 34398 1 34399
subst 34389 6848 34390 34396 34400
subst 34389 34390 34384 34391 34401
= 34385 13
spec 11172 5 11173
refl 9844
law 34405
subst 34403 5360 12502 34404 34406
subst 34387 12572 34384 34402 34407
subst 34386 9844 34384 34408 34406
+ 127 13
+ 234 13035
= 34411 1
+ 5 2146
= 34413 8
refl 34280
law 34415
subst 34414 5360 12502 34404 34416
spec 11248 1 11249
spec 28885 5 34418
subst 34412 34280 34384 34417 34419
= 34378 2372
refl 6847
law 34422
subst 34421 8 13 28689 34423
subst 34379 34410 34384 34420 34424
subst 34379 34384 9844 34409 34425
subst 34380 5360 112 34383 34426
subst 34379 113 17 33973 34427
mp 34376 34377 34428
intro 34429
mp 5518 3068 34430
intro 34431
gen 34432
mp 116 3068 34433
intro 34434
dne 34435
mp 4235 3068 34436
intro 34437
gen 34438
mp 116 3068 34439
intro 34440
dne 34441
intro 34442
intro 34443
gen 34444
gen 34445
gen 34446
mp 126 34375 34447
intro 34448
spec 106 0 3068
= 5284 1
subst 34451 5 1 3068 5288
mp 16047 34450 34452
intro 34453
intro 34454
gen 34455
gen 34456
mp 111 34449 34457
intro 34458
= 4703 193
spec 100 51 3068
= 1 6
subst 34462 193 456 30877 33721
subst 30865 456 193 34463 30863
mp 34460 34461 34464
intro 34465
gen 34466
mp 103 34459 34467
intro 34468
spec 95 1 3068
mp 3 34470 11656
intro 34471
gen 34472
mp 98 34469 34473
intro 34474
= 6264 1
spec 90 0 3068
mp 34476 34477 16053
intro 34478
gen 34479
mp 93 34475 34480
intro 34481
* 69 193
* 17 221
= 34483 34484
imp 84 34485
all 34486
* 5 15686
= 404 34488
ind 84
* 5 0
* 17 0
= 34492 70
= 1 34491
mul0 1
law 34495
refl 15686
law 34497
subst 34494 15686 0 34496 34498
refl 34491
law 34500
subst 34493 0 15686 34499 34501
= 1 34492
mul0 5
law 34504
subst 34503 34491 0 34505 34501
subst 3985 34491 34488 34502 34506
mul0 59
law 34508
subst 18470 0 34488 34507 34509
mp 34489 34490 34510
* 572 6
= 34512 1
+ 82 69
* 572 5
+ 34515 572
= 34516 1
+ 83 69
+ 31479 572
= 34519 1
+ 59 5
* 17 34521
+ 69 17
* 112 34523
= 34524 478
= 1 2693
mulS 5 1
law 34527
refl 221
law 34529
subst 34526 221 34521 34528 34530
refl 34522
law 34532
subst 34525 34521 221 34531 34533
= 1 34524
* 112 2391
+ 31479 478
= 34536 34537
spec 8641 59 8642
spec 34538 5 34539
subst 34535 34522 34518 34540 34533
subst 34520 34522 34484 34534 34541
= 34516 8627
refl 34514
law 34544
subst 34543 82 83 3068 34545
subst 34517 34518 34484 34542 34546
mulS 69 1
law 34548
subst 34513 34514 34484 34547 34549
intro 34550
gen 34551
mp 34487 34511 34552
gen 34553
gen 34554
mp 87 34482 34555
intro 34556
* 8587 5
= 34558 1
* 1 18
* 5 8587
= 34561 1
+ 5413 64
+ 8402 8097
= 34564 1
+ 70 64
+ 148 8097
= 34567 12279
spec 66 1 3068
spec 65 5 34569
refl 34566
law 34571
subst 34568 64 59 34570 34572
= 34564 8500
spec 65 17 34569
refl 34563
law 34576
subst 34574 5413 70 34575 34577
subst 34565 34566 77 34573 34578
* 5 113
+ 8402 59
= 34580 34581
spec 73 17 28572
spec 34582 5 34583
subst 34562 34563 77 34579 34584
* 8587 1
* 1 8587
= 34586 34587
spec 66 18 3068
spec 34588 1 34589
subst 34559 34560 77 34585 34590
gen 34591
gen 34592
gen 34593
mp 81 34557 34594
intro 34595
* 17 33519
+ 69 220
= 34597 34598
imp 72 34599
all 34600
* 5 6264
+ 59 34491
= 34602 34603
ind 72
* 17 5282
= 34606 1
= 69 1
+ 59 0
+ 69 0
= 34610 2391
refl 34609
law 34612
subst 34611 0 34491 34506 34613
= 1 34610
add0 59
law 34616
subst 34615 34609 59 34617 34613
subst 34608 34609 34603 34614 34618
= 34606 70
refl 34602
law 34621
subst 34620 6264 1 16053 34622
subst 34607 59 34603 34619 34623
mp 34604 34605 34624
* 112 33534
= 34626 1
* 17 9
* 112 33532
= 34629 1
+ 68 17
* 112 18
+ 34632 112
= 34633 1
+ 71 17
+ 572 148
+ 34636 112
= 34637 1
+ 70 17
+ 69 34639
+ 148 112
+ 572 34641
= 34642 2481
mulS 17 1
law 34644
subst 33246 220 34639 34645 33248
refl 34640
law 34647
subst 34643 34639 220 34646 34648
+ 34636 1
+ 572 12279
= 34650 34651
+ 11711 1
+ 2447 8
= 34653 34654
all 34655
spec 23 69 3068
spec 34656 70 34657
spec 34652 17 34658
subst 34638 34640 34598 34649 34659
= 34633 6866
refl 34631
law 34662
subst 34661 68 71 3068 34663
subst 34634 34635 34598 34660 34664
mulS 17 8
law 34666
subst 34630 34631 34598 34665 34667
= 34626 478
refl 34597
law 34670
subst 34669 33519 9 33537 34671
subst 34627 34628 34598 34668 34672
intro 34673
gen 34674
mp 34601 34625 34675
gen 34676
gen 34677
mp 75 34596 34678
intro 34679
= 221 32331
imp 65 34681
all 34682
= 15686 48
ind 65
= 34491 1
subst 34686 0 48 13173 34496
mp 34684 34685 34687
= 2693 1
= 34523 1
+ 64 5
= 1 25630
spec 62 1 3068
spec 61 5 34693
refl 32331
law 34695
subst 34692 32331 34691 34694 34696
= 34523 42
refl 34521
law 34699
subst 34698 59 64 3068 34700
subst 34690 34691 32331 34697 34701
subst 34689 34521 32331 34702 34528
intro 34703
gen 34704
mp 34683 34688 34705
gen 34706
mp 67 34680 34707
intro 34708
* 6 193
+ 221 193
= 34710 34711
imp 61 34712
all 34713
+ 15686 0
= 32449 34715
ind 61
= 32453 1
+ 34491 0
= 1 34719
add0 15686
law 34721
refl 34715
law 34723
subst 34720 34715 15686 34722 34724
subst 3985 15686 34715 34725 34499
subst 34718 0 34715 34726 32457
mp 34716 34717 34727
* 168 6
= 34729 1
+ 273 168
= 34731 1
+ 60 6
+ 69 5
+ 34734 168
= 34735 1
+ 60 5
s 34737
+ 34734 17
s 34739
= 34740 1
+ 34521 1
s 34742
+ 34523 5
s 34744
= 34745 1
+ 34521 193
+ 34523 6
= 34748 33745
refl 34747
law 34750
subst 34749 34521 221 34531 34751
= 1 34748
addS 34521 1
law 34754
subst 34753 34747 34743 34755 34751
subst 34746 34747 34711 34752 34756
= 34740 193
+ 34734 1
+ 2391 5
= 34759 34760
+ 668 1
+ 2481 5
= 34762 34763
all 34764
spec 29 59 3068
spec 34765 1 34766
spec 34761 5 34767
refl 34738
law 34769
subst 34758 34737 34742 34768 34770
subst 34741 34743 34711 34757 34771
addS 60 5
law 34773
subst 34736 34738 34711 34772 34774
= 34731 33749
subst 34776 58 60 3068 32571
subst 34732 34733 34711 34775 34777
mulS 6 1
law 34779
subst 34730 32569 34711 34778 34780
intro 34781
gen 34782
mp 34714 34728 34783
gen 34784
mp 63 34709 34785
intro 34786
* 51 193
= 34788 193
imp 56 34789
all 34790
* 51 0
= 34792 0
ind 56
mul0 51
law 34795
mp 34793 34794 34796
* 51 6
= 34798 1
+ 55 51
+ 238 51
= 34801 1
+ 55 0
s 34803
+ 238 0
s 34805
= 34806 1
s 55
= 239 193
refl 34808
law 34810
subst 34809 55 1 3068 34811
= 34806 193
add0 55
law 34814
refl 34804
law 34816
subst 34813 34803 55 34815 34817
subst 34807 34808 193 34812 34818
addS 55 0
law 34820
subst 34802 34804 193 34819 34821
mulS 51 1
law 34823
subst 34799 34800 193 34822 34824
intro 34825
gen 34826
mp 34791 34797 34827
mp 57 34787 34828
intro 34829
= 13068 1
+ 15686 1
+ 34491 5
= 34833 1
= 34833 13
refl 34832
law 34836
subst 34835 15686 0 34496 34837
subst 34834 2 1 11656 34838
mulS 1 0
law 34840
subst 34831 34832 1 34839 34841
gen 34842
mp 54 34830 34843
intro 34844
* 0 193
= 34846 0
imp 49 34847
all 34848
* 0 0
= 34850 0
ind 49
mul0 0
law 34853
mp 34851 34852 34854
* 0 6
= 34856 1
+ 48 0
+ 11658 0
= 34859 1
add0 48
law 34861
subst 34860 48 0 3068 34862
mulS 0 1
law 34864
subst 34857 34858 0 34863 34865
intro 34866
gen 34867
mp 34849 34855 34868
mp 50 34845 34869
intro 34870
= 113 25
imp 34872 19309
= 128 8
imp 34874 11726
all 34875
spec 40 17 3068
spec 34876 5 34877
spec 34873 1 34878
= 135 1
= 33800 1
spec 14 5 30862
subst 34881 13 8 34882 3068
subst 34880 42 8 34883 33836
mp 36 34879 34884
intro 34885
gen 34886
gen 34887
gen 34888
mp 47 34871 34889
intro 34890
+ 17 193
= 34892 33519
imp 34893 37
imp 38 34894
all 34895
= 5282 6264
imp 34897 104
ind 38
subst 34451 6264 1 16053 3068
subst 2464 5282 1 34900 33761
intro 34901
mp 34898 34899 34902
= 33796 9
inj 25 8
law 34905
+ 112 6
= 34907 1
subst 34908 33519 9 33537 3068
= 1 34907
addS 17 1
law 34911
refl 34892
law 34913
subst 34910 34892 33796 34912 34914
subst 33798 34892 9 34909 34915
mp 34904 34906 34916
mp 36 3068 34917
intro 34918
intro 34919
gen 34920
mp 34896 34903 34921
gen 34922
gen 34923
mp 41 34891 34924
intro 34925
+ 112 18
= 34927 1
+ 8587 5
= 34929 1
+ 13035 1
+ 13037 1
= 34932 29141
spec 13050 17 13051
spec 34933 1 34934
= 34929 13
refl 19
law 34937
subst 34936 18 13035 13111 34938
subst 34930 34931 31 34935 34939
= 1 34929
+ 8587 1
= 34942 29140
spec 9846 5 9847
spec 34943 1 34944
subst 34941 19 20 34945 34938
subst 34928 19 31 34940 34946
gen 34947
gen 34948
gen 34949
mp 35 34926 34950
intro 34951
+ 17 13
+ 135 17
= 1 34954
spec 9846 1 9847
spec 13049 5 34956
refl 26
law 34958
subst 34955 26 34953 34957 34959
= 34927 113
refl 20
law 34962
subst 34961 8 13 28689 34963
subst 34928 34953 26 34960 34964
subst 34930 20 26 34965 34945
gen 34966
gen 34967
gen 34968
mp 30 34952 34969
intro 34970
+ 18 193
+ 17 33519
= 34972 34973
imp 21 34974
all 34975
+ 8 0
+ 5 6264
= 34977 34978
ind 21
+ 18 0
= 34981 1
= 18 25
= 1 5282
refl 6264
law 34985
subst 34984 6264 1 16053 34986
subst 34983 1 6264 34987 19751
add0 8
law 34989
subst 34982 8 34978 34988 34990
mp 34979 34980 34991
+ 8587 6
= 34993 1
s 19
s 34929
= 34996 1
s 20
s 34927
= 34999 1
+ 17 9
+ 112 33532
= 35002 113
refl 35001
law 35004
subst 35003 9 33519 33540 35005
= 1 35002
addS 17 8
law 35008
subst 35007 35001 34998 35009 35005
subst 35000 35001 34973 35006 35010
= 34996 193
refl 34995
law 35013
subst 35012 19 20 3068 35014
subst 34997 34998 34973 35011 35015
addS 18 1
law 35017
subst 34994 34995 34973 35016 35018
intro 35019
gen 35020
mp 34976 34992 35021
gen 35022
gen 35023
mp 24 34971 35024
intro 35025
= 33519 30829
imp 14 35027
all 35028
= 6264 2
ind 14
= 1 5263
refl 2
law 35033
subst 35032 2 1 11656 35034
subst 16047 1 2 35035 16053
mp 35030 35031 35036
s 13
= 1 30832
spec 11 1 3068
spec 10 5 35040
subst 35039 30829 35038 35041 30879
= 33532 193
refl 9
law 35044
subst 35043 8 13 3068 35045
subst 33533 35038 30829 35042 35046
subst 33757 9 30829 35047 33537
intro 35048
gen 35049
mp 35029 35037 35050
gen 35051
mp 16 35026 35052
intro 35053
+ 6 193
s 33519
= 35055 35056
imp 10 35057
all 35058
+ 193 0
= 35060 30866
ind 10
+ 6 0
= 35063 1
subst 33699 1 6264 34987 33721
add0 193
law 35066
subst 35064 193 30866 35065 35067
mp 35061 35062 35068
+ 168 6
= 35070 1
s 7
s 30835
= 35073 1
s 9
s 33532
= 35076 193
refl 35075
law 35078
subst 35077 9 33519 33540 35079
= 35073 193
refl 35072
law 35082
subst 35081 7 9 3068 35083
subst 35074 35075 35056 35080 35084
addS 6 1
law 35086
subst 35071 35072 35056 35085 35087
intro 35088
gen 35089
mp 35059 35069 35090
gen 35091
mp 12 35054 35092
intro 35093
+ 0 193
= 35095 193
imp 3 35096
all 35097
+ 0 0
= 35099 0
ind 3
mp 35100 35101 19806
+ 0 6
= 35103 1
s 2
= 5264 193
refl 35105
law 35107
subst 35106 2 1 3068 35108
addS 0 1
law 35110
subst 35104 35105 193 35109 35111
intro 35112
gen 35113
mp 35098 35102 35114
mp 4 35094 35115"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 7 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) :=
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
