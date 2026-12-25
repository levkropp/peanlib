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
v n3
+ 0 1
s 2
v n0
+ 3 4
= 5 1
bot
imp 6 7
all 8
imp 9 7
v n1
z
= 11 12
imp 10 13
+ 1 4
= 15 2
imp 16 7
all 17
imp 18 7
v n6
+ 20 1
v n7
+ 22 20
= 21 23
s 12
s 25
+ 26 4
* 25 11
s 28
= 27 29
imp 30 7
all 31
imp 32 7
v n2
* 4 29
+ 35 25
= 34 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 33 41
imp 42 7
s 34
+ 44 4
v n12
v n11
+ 46 47
= 45 48
imp 49 7
all 50
imp 51 7
s 11
+ 53 4
* 44 1
s 55
= 54 56
imp 57 7
all 58
imp 59 7
* 4 56
+ 61 11
= 0 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 60 67
imp 68 7
* 44 11
s 70
+ 71 4
s 44
* 73 1
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 4 75
+ 80 70
= 0 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
imp 69 88
imp 52 89
all 90
all 91
v n5
s 93
+ 94 4
v n10
v n9
+ 96 97
s 98
* 99 11
s 100
= 95 101
imp 102 7
all 103
imp 104 7
* 4 101
+ 106 93
= 34 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
imp 114 7
imp 92 115
imp 116 7
imp 117 7
imp 43 118
imp 119 7
imp 120 7
all 121
imp 122 7
imp 123 7
all 124
imp 125 7
= 45 47
imp 127 7
all 128
imp 129 7
imp 130 89
all 131
all 132
s 0
+ 134 4
s 97
* 136 11
s 137
= 135 138
imp 139 7
all 140
imp 141 7
* 4 138
+ 143 0
= 34 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
imp 151 7
imp 133 152
imp 153 7
imp 154 7
imp 43 155
imp 156 7
imp 157 7
all 158
imp 159 7
imp 160 7
all 161
imp 162 7
v n8
= 45 164
imp 165 7
all 166
imp 167 7
imp 168 89
all 169
all 170
s 1
+ 172 4
s 20
* 174 11
s 175
= 173 176
imp 177 7
all 178
imp 179 7
* 4 176
+ 181 1
= 34 182
imp 183 7
all 184
imp 185 7
imp 186 7
imp 180 187
imp 188 7
imp 189 7
imp 171 190
imp 191 7
imp 192 7
imp 43 193
imp 194 7
imp 195 7
all 196
imp 197 7
imp 198 7
all 199
imp 200 7
* 11 4
* 202 93
= 203 34
imp 204 7
imp 201 205
imp 206 7
imp 207 7
imp 163 208
imp 209 7
imp 210 7
imp 126 211
imp 212 7
imp 213 7
imp 24 214
imp 215 7
imp 216 7
all 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 19 228
imp 229 7
imp 14 230
imp 231 7
= 45 22
imp 233 7
all 234
imp 235 7
+ 164 25
* 11 237
s 238
+ 239 4
= 240 75
imp 241 7
all 242
imp 243 7
+ 80 238
= 0 245
imp 246 7
all 247
imp 248 7
imp 249 7
imp 244 250
imp 251 7
imp 69 252
imp 236 253
all 254
all 255
* 94 11
s 257
= 173 258
imp 259 7
all 260
imp 261 7
* 4 258
+ 263 1
= 34 264
imp 265 7
all 266
imp 267 7
imp 268 7
imp 262 269
imp 270 7
imp 271 7
imp 256 272
imp 273 7
imp 274 7
imp 43 275
imp 276 7
imp 277 7
all 278
imp 279 7
imp 280 7
all 281
imp 282 7
+ 34 4
= 284 11
imp 285 7
all 286
imp 287 7
imp 283 288
imp 232 289
all 290
all 291
all 292
all 293"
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
s 1942
+ 2300 1
= 2301 127
imp 2302 89
all 2303
imp 2304 89
= 17 0
imp 2305 2306
= 128 1942
imp 2308 89
all 2309
imp 2310 89
+ 765 597
= 1744 2312
+ 1047 1084
= 169 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 297
all 2319
all 2320
+ 1179 1036
s 2322
* 2323 5
s 2324
= 1046 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 446
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
imp 2338 89
imp 2321 2339
imp 2340 89
imp 2341 89
imp 258 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
* 59 590
= 2351 17
imp 2352 89
imp 1146 2353
imp 2354 89
imp 2355 89
imp 1804 2356
imp 2357 89
imp 2358 89
imp 2350 2359
imp 2360 89
imp 2361 89
imp 2313 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2311 2376
imp 2377 89
imp 2307 2378
imp 2379 89
+ 798 51
* 5 2381
s 2382
+ 2383 1
= 2384 283
imp 2385 89
all 2386
imp 2387 89
+ 288 2382
= 127 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 277 2396
imp 1116 2397
all 2398
all 2399
imp 2400 1135
imp 2401 89
imp 2402 89
imp 258 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 121
imp 2380 2412
+ 590 446
s 2414
+ 2415 1
= 2416 446
imp 2417 89
all 2418
imp 2419 89
imp 2420 1306
+ 446 1
= 2422 2414
imp 2423 89
all 2424
imp 2425 89
+ 765 112
+ 798 765
= 2427 2428
+ 1076 1047
= 169 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 297
all 2435
all 2436
s 2205
* 2438 5
s 2439
= 1046 2440
imp 2441 89
all 2442
imp 2443 89
* 1 2440
+ 2445 446
= 17 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2444 2451
imp 2452 89
imp 2453 89
imp 2437 2454
imp 2455 89
imp 2456 89
imp 258 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
= 637 1755
imp 2466 89
all 2467
imp 2468 89
+ 1760 127
= 17 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
imp 2477 89
imp 1752 2478
imp 2479 89
imp 2480 89
imp 258 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 1378
imp 2490 89
imp 2491 89
imp 2465 2492
imp 2493 89
imp 2494 89
imp 2429 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2426 2509
imp 2510 89
imp 2421 2511
imp 2512 89
+ 1036 51
* 5 2514
s 2515
+ 2516 1
= 2517 283
imp 2518 89
all 2519
imp 2520 89
+ 288 2515
= 127 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 277 2529
imp 1457 2530
all 2531
all 2532
= 740 1462
imp 2534 89
all 2535
imp 2536 89
+ 1467 112
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2537 2543
imp 2544 89
imp 2545 89
imp 2533 2546
imp 2547 89
imp 2548 89
imp 258 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 108
imp 2513 2558
all 2559
s 1744
+ 2561 1
= 2562 112
imp 2563 89
all 2564
imp 2565 89
imp 2566 1306
= 113 1744
imp 2568 89
all 2569
imp 2570 89
+ 1036 590
= 1312 2572
+ 1038 1179
= 169 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 297
all 2579
all 2580
+ 1047 798
s 2582
* 2583 5
s 2584
= 1046 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 446
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
imp 2598 89
imp 2581 2599
imp 2600 89
imp 2601 89
imp 258 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 1381
imp 2611 89
imp 2612 89
imp 2573 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2571 2627
imp 2628 89
imp 2567 2629
imp 2630 89
+ 1179 51
* 5 2632
s 2633
+ 2634 1
= 2635 283
imp 2636 89
all 2637
imp 2638 89
+ 288 2633
= 127 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 277 2647
imp 948 2648
all 2649
all 2650
imp 2651 967
imp 2652 89
imp 2653 89
imp 258 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 108
imp 2631 2663
all 2664
all 2665
hyp
spec 2298 112 2667
spec 2666 17 2668
spec 2560 5 2669
spec 2413 1 2670
mp 2262 2671 2667
mp 2293 2672 2667
intro 2673
intro 2674
gen 2675
gen 2676
gen 2677
gen 2678
intro 2679
+ 127 380
s 2681
+ 2682 1
= 2683 380
imp 2684 89
all 2685
imp 2686 89
imp 2687 1306
= 740 2681
imp 2689 89
all 2690
imp 2691 89
+ 597 848
= 2017 2693
+ 1084 1753
= 169 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 297
all 2700
all 2701
+ 1036 1187
s 2703
* 2704 5
s 2705
= 1046 2706
imp 2707 89
all 2708
imp 2709 89
* 1 2706
+ 2711 446
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2710 2717
imp 2718 89
imp 2719 89
imp 2702 2720
imp 2721 89
imp 2722 89
imp 258 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2053 1378
imp 2732 89
imp 2733 89
imp 2731 2734
imp 2735 89
imp 2736 89
imp 2694 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2692 2751
imp 2752 89
imp 2688 2753
imp 2754 89
= 169 1022
imp 2756 89
all 2757
imp 2758 89
imp 2759 2279
all 2760
all 2761
* 1899 5
s 2763
= 740 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 112
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2762 2778
imp 2779 89
imp 2780 89
imp 258 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 108
imp 2755 2790
all 2791
all 2792
imp 2297 2793
all 2794
+ 112 0
s 2796
+ 2797 1
= 2798 0
imp 2799 89
all 2800
imp 2801 89
imp 2802 1306
= 2 2796
imp 2804 89
all 2805
imp 2806 89
+ 590 0
= 1452 2808
+ 1179 0
= 169 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 297
all 2815
all 2816
+ 798 0
s 2818
* 2819 5
s 2820
= 1046 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 446
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
imp 2834 89
imp 2817 2835
imp 2836 89
imp 2837 89
imp 258 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 1511 1378
imp 2847 89
imp 2848 89
imp 2846 2849
imp 2850 89
imp 2851 89
imp 2809 2852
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
imp 2807 2866
imp 2867 89
imp 2803 2868
imp 2869 89
+ 597 51
* 5 2871
s 2872
+ 2873 1
= 2874 283
imp 2875 89
all 2876
imp 2877 89
+ 288 2872
= 127 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
imp 277 2886
imp 262 2887
all 2888
all 2889
imp 2890 906
imp 2891 89
imp 2892 89
imp 258 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 108
imp 2870 2902
all 2903
all 2904
ind 2297
= 1 17
imp 2802 1450
imp 2846 1520
imp 2909 89
imp 2910 89
imp 2809 2911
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
imp 2922 89
all 2923
imp 2924 89
imp 2807 2925
imp 2926 89
imp 2908 2927
imp 2928 89
+ 127 0
s 2930
+ 2931 1
= 2932 0
imp 2933 89
all 2934
imp 2935 89
imp 2936 2306
= 2 2930
imp 2938 89
all 2939
imp 2940 89
+ 597 0
= 1452 2942
+ 1084 0
= 169 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 297
all 2949
all 2950
+ 1036 0
s 2952
* 2953 5
s 2954
= 1046 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 446
= 17 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
imp 2968 89
imp 2951 2969
imp 2970 89
imp 2971 89
imp 258 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 1511 2356
imp 2981 89
imp 2982 89
imp 2980 2983
imp 2984 89
imp 2985 89
imp 2943 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 2941 3000
imp 3001 89
imp 2937 3002
imp 3003 89
imp 2936 191
imp 1511 1272
imp 3006 89
imp 3007 89
imp 2980 3008
imp 3009 89
imp 3010 89
imp 2943 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 2941 3025
imp 3026 89
imp 3005 3027
imp 3028 89
= 17 1
imp 3029 3030
imp 3004 3031
+ 446 0
s 3033
+ 3034 1
= 3035 0
imp 3036 89
all 3037
imp 3038 89
imp 3039 1306
= 2 3033
imp 3041 89
all 3042
imp 3043 89
+ 765 0
= 1452 3045
+ 1047 0
= 169 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 297
all 3052
all 3053
s 2810
* 3055 5
s 3056
= 1046 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 446
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
imp 3070 89
imp 3054 3071
imp 3072 89
imp 3073 89
imp 258 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 2849
imp 3083 89
imp 3084 89
imp 3046 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3044 3099
imp 3100 89
imp 3040 3101
imp 3102 89
imp 3039 191
imp 3082 3008
imp 3105 89
imp 3106 89
imp 3046 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3044 3121
imp 3122 89
imp 3104 3123
imp 3124 89
imp 3125 104
imp 3103 3126
all 3127
s 2808
+ 3129 1
= 3130 112
imp 3131 89
all 3132
imp 3133 89
imp 3134 1306
= 113 2808
imp 3136 89
all 3137
imp 3138 89
= 1312 2818
+ 1076 0
= 169 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 297
all 3146
all 3147
s 2944
* 3149 5
s 3150
= 1046 3151
imp 3152 89
all 3153
imp 3154 89
* 1 3151
+ 3156 446
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3155 3162
imp 3163 89
imp 3164 89
imp 3148 3165
imp 3166 89
imp 3167 89
imp 258 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 1381
imp 3177 89
imp 3178 89
imp 3140 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3139 3193
imp 3194 89
imp 3135 3195
imp 3196 89
imp 3134 191
imp 3176 1406
imp 3199 89
imp 3200 89
imp 3140 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3139 3215
imp 3216 89
imp 3198 3217
imp 3218 89
imp 3219 104
imp 3197 3220
all 3221
all 3222
+ 17 0
spec 1432 3224 2667
spec 3223 0 3225
spec 3128 5 3226
spec 3032 51 3227
mp 2870 3228 2667
spec 1541 3224 2667
mp 2929 3229 3230
refl 5
law 3232
subst 2907 5 51 3231 3233
= 51 1
imp 3235 326
spec 110 51 2667
spec 3236 1 3237
= 1 5
imp 262 2279
all 3240
all 3241
imp 3242 906
imp 3243 89
imp 3244 89
imp 258 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 918
+ 17 51
spec 1574 3255 2667
spec 3254 1 3256
mp 2901 3257 2667
refl 1
law 3259
subst 3239 1 51 3258 3260
mp 3235 3238 3261
subst 204 51 5 3234 3262
intro 3263
intro 3264
gen 3265
gen 3266
mp 2905 2906 3267
+ 127 51
* 1 3269
= 5 3270
imp 3271 89
imp 2411 3272
imp 3273 89
imp 3274 89
all 3275
= 169 1222
imp 3277 89
all 3278
imp 3279 89
imp 3280 2397
all 3281
all 3282
s 848
* 3284 5
s 3285
= 740 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 112
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
imp 3299 89
imp 3283 3300
imp 3301 89
imp 3302 89
imp 258 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
+ 446 51
* 1 3312
= 5 3313
imp 3314 89
imp 2557 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3311 3320
imp 852 2530
all 3322
all 3323
imp 3324 933
imp 3325 89
imp 3326 89
imp 258 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
+ 590 51
* 1 3336
= 5 3337
imp 3338 89
imp 2662 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3335 3344
all 3345
+ 112 51
spec 1646 3347 2667
spec 3346 17 3348
spec 3321 1 3349
mp 2789 3350 2667
imp 2420 191
imp 2489 1272
imp 3353 89
imp 3354 89
imp 2465 3355
imp 3356 89
imp 3357 89
imp 2429 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 2426 3372
imp 3373 89
imp 3352 3374
imp 3375 89
imp 3376 89
all 3377
s 2203
+ 3379 1
= 3380 17
imp 3381 89
all 3382
imp 3383 89
imp 3384 191
= 25 2203
imp 3386 89
all 3387
imp 3388 89
= 1177 2213
+ 1038 1076
= 169 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 297
all 3396
all 3397
s 2314
* 3399 5
s 3400
= 1046 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 446
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
imp 3414 89
imp 3398 3415
imp 3416 89
imp 3417 89
imp 258 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 1275
imp 3427 89
imp 3428 89
imp 3390 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3389 3443
imp 3444 89
imp 3385 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
spec 2146 1650 2667
spec 3450 112 3451
* 3336 5
+ 3453 1
= 3454 112
imp 3455 89
all 3456
imp 3457 89
= 128 3453
imp 3459 89
all 3460
imp 3461 89
* 2871 17
= 2422 3463
imp 3464 89
all 3465
imp 3466 89
+ 3463 1
= 3468 5
imp 3469 89
all 3470
imp 3471 89
= 2422 5
imp 3473 89
all 3474
imp 3475 89
imp 3472 3476
imp 3467 3477
= 1030 17
imp 3479 89
all 3480
imp 3481 89
= 1030 5
imp 3483 89
all 3484
imp 3485 89
imp 108 3486
imp 3482 3487
all 3488
* 3312 1
spec 125 112 2667
spec 3489 3490 3491
spec 3478 17 3492
s 3453
+ 3494 1
= 3495 127
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
s 3463
+ 3501 1
= 3502 5
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
= 8 3463
imp 3508 89
all 3509
imp 3510 89
imp 3507 3511
spec 240 3490 2667
spec 3512 112 3513
* 3453 638
s 3515
+ 3516 1
= 3517 3515
imp 3518 89
all 3519
imp 3520 89
* 3490 636
spec 181 3522 2667
* 127 638
+ 3524 1
= 3525 3515
imp 3526 89
all 3527
imp 3528 89
= 3517 3524
imp 3530 89
all 3531
imp 3532 89
* 3463 848
s 3534
+ 3535 1
* 446 848
= 3536 3537
imp 3538 89
all 3539
imp 3540 89
+ 3537 1
= 3542 5
imp 3543 89
all 3544
imp 3545 89
= 3536 5
imp 3547 89
all 3548
imp 3549 89
imp 3546 3550
imp 3541 3551
* 2263 112
* 3553 1022
s 3554
+ 3555 1
= 3556 17
imp 3557 89
all 3558
imp 3559 89
= 3556 5
imp 3561 89
all 3562
imp 3563 89
imp 108 3564
imp 3560 3565
all 3566
* 112 636
s 3522
spec 125 3569 2667
spec 3567 3568 3570
spec 3552 3522 3571
= 1046 638
imp 3573 89
all 3574
imp 3575 89
= 313 638
imp 3577 89
all 3578
imp 3579 89
= 3502 446
imp 3581 89
all 3582
imp 3583 89
= 313 848
imp 3585 89
all 3586
imp 3587 89
+ 848 1
= 3589 5
imp 3590 89
all 3591
imp 3592 89
* 446 5
= 3536 3594
imp 3595 89
all 3596
imp 3597 89
imp 3593 3598
imp 3588 3599
imp 3584 3600
s 3553
+ 3602 1
= 3603 590
imp 3604 89
all 3605
imp 3606 89
* 3553 17
s 3608
+ 3609 1
* 590 5
= 3610 3611
imp 3612 89
all 3613
imp 3614 89
imp 108 3615
imp 322 3616
imp 3607 3617
all 3618
* 2381 127
s 3620
+ 3621 1
= 3622 112
imp 3623 89
all 3624
imp 3625 89
* 3620 17
s 3627
+ 3628 1
= 3629 148
imp 3630 89
all 3631
imp 3632 89
imp 108 3633
imp 322 3634
imp 3626 3635
all 3636
all 3637
spec 2159 3490 2667
spec 3638 112 3639
spec 3619 636 3640
spec 3601 636 3641
mp 3499 3642 2667
spec 317 127 2667
mp 3580 3643 3644
spec 92 636 2667
mp 3576 3645 3646
mp 3533 3572 3647
* 2415 5
+ 3649 1
= 3650 3515
imp 3651 89
all 3652
imp 3653 89
= 3525 3649
imp 3655 89
all 3656
imp 3657 89
* 3379 17
= 3542 3659
imp 3660 89
all 3661
imp 3662 89
+ 3659 1
= 3664 5
imp 3665 89
all 3666
imp 3667 89
imp 3668 3546
imp 3663 3669
* 590 1022
+ 3671 1
= 3672 17
imp 3673 89
all 3674
imp 3675 89
= 3672 5
imp 3677 89
all 3678
imp 3679 89
imp 108 3680
imp 3676 3681
all 3682
* 2300 1
spec 125 3568 2667
spec 3683 3684 3685
spec 3670 3522 3686
= 3568 3684
= 3524 1
imp 3689 3546
spec 110 3568 2667
spec 3690 3684 3691
= 1 3649
s 2415
+ 3694 1
= 3695 638
imp 3696 89
all 3697
imp 3698 89
= 112 0
imp 3699 3700
= 1046 2415
imp 3702 89
all 3703
imp 3704 89
+ 1222 112
s 2428
= 3706 3707
s 2430
= 169 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 297
all 3714
all 3715
s 2438
* 3717 5
s 3718
= 1046 3719
imp 3720 89
all 3721
imp 3722 89
* 1 3719
+ 3724 446
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3723 3730
imp 3731 89
imp 3732 89
imp 3716 3733
imp 3734 89
imp 3735 89
imp 258 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
= 637 1916
imp 3745 89
all 3746
imp 3747 89
+ 1921 127
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
imp 3756 89
imp 1913 3757
imp 3758 89
imp 3759 89
imp 258 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
* 59 597
= 3769 17
imp 3770 89
imp 1146 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 89
imp 3744 3777
imp 3778 89
imp 3779 89
imp 3708 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3705 3794
imp 3795 89
imp 3701 3796
imp 3797 89
= 3380 590
imp 3799 89
all 3800
imp 3801 89
imp 3802 1306
= 1030 2203
imp 3804 89
all 3805
imp 3806 89
= 1035 2213
imp 1112 1378
imp 3809 89
imp 3810 89
imp 3426 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3807 3828
imp 3829 89
imp 3803 3830
imp 3831 89
s 3379
+ 3833 1
= 3834 848
imp 3835 89
all 3836
imp 3837 89
imp 3838 191
= 3589 3379
imp 3840 89
all 3841
imp 3842 89
+ 1187 112
= 3844 2214
s 3391
= 169 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 297
all 3851
all 3852
s 3399
* 3854 5
s 3855
= 1046 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 446
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3869 89
imp 3853 3870
imp 3871 89
imp 3872 89
imp 258 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
s 1076
= 169 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 297
all 3887
all 3888
s 1085
* 3890 5
s 3891
= 637 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 127
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3889 3906
imp 3907 89
imp 3908 89
imp 258 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 1272
imp 3918 89
imp 3919 89
imp 3881 3920
imp 3921 89
imp 3922 89
imp 3845 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3843 3937
imp 3938 89
imp 3839 3939
imp 3940 89
* 1 638
= 3649 3942
imp 3941 3943
imp 3832 3944
s 2312
+ 3946 1
= 3947 597
imp 3948 89
all 3949
imp 3950 89
imp 3951 1306
+ 597 1
= 3953 2312
imp 3954 89
all 3955
imp 3956 89
+ 1036 112
= 3958 2322
v n16
+ 3960 1038
= 169 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 297
all 3966
all 3967
* 3709 5
s 3969
= 1046 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 446
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 3983 89
imp 3968 3984
imp 3985 89
imp 3986 89
imp 258 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
= 637 1050
imp 3996 89
all 3997
imp 3998 89
+ 1055 127
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 89
imp 1045 4008
imp 4009 89
imp 4010 89
imp 258 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 1378
imp 4020 89
imp 4021 89
imp 3995 4022
imp 4023 89
imp 4024 89
imp 3959 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 3957 4039
imp 4040 89
imp 3952 4041
imp 4042 89
s 3946
+ 4044 1
= 4045 1022
imp 4046 89
all 4047
imp 4048 89
imp 4049 191
= 1023 3946
imp 4051 89
all 4052
imp 4053 89
+ 1321 112
= 4055 2323
s 3961
= 169 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 297
all 4062
all 4063
s 3709
* 4065 5
s 4066
= 1046 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 446
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
imp 4080 89
imp 4064 4081
imp 4082 89
imp 4083 89
imp 258 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
s 1038
= 169 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 297
all 4098
all 4099
s 1048
* 4101 5
s 4102
= 637 4103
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
imp 4100 4117
imp 4118 89
imp 4119 89
imp 258 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 1272
imp 4129 89
imp 4130 89
imp 4092 4131
imp 4132 89
imp 4133 89
imp 4056 4134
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
imp 4054 4148
imp 4149 89
imp 4050 4150
imp 4151 89
* 3379 5
* 1 848
= 4153 4154
imp 4152 4155
imp 4043 4156
all 4157
+ 3707 1
= 4159 112
imp 4160 89
all 4161
imp 4162 89
imp 4163 1306
= 113 2428
imp 4165 89
all 4166
imp 4167 89
= 1312 2205
v n17
+ 4170 3960
= 169 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 297
all 4176
all 4177
* 3846 5
s 4179
= 1046 4180
imp 4181 89
all 4182
imp 4183 89
* 1 4180
+ 4185 446
= 17 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4184 4191
imp 4192 89
imp 4193 89
imp 4178 4194
imp 4195 89
imp 4196 89
imp 258 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 1381
imp 4206 89
imp 4207 89
imp 4169 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4168 4222
imp 4223 89
imp 4164 4224
imp 4225 89
s 3707
+ 4227 1
= 4228 380
imp 4229 89
all 4230
imp 4231 89
imp 4232 191
= 740 3707
imp 4234 89
all 4235
imp 4236 89
= 2017 2438
s 4171
= 169 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 297
all 4244
all 4245
s 3846
* 4247 5
s 4248
= 1046 4249
imp 4250 89
all 4251
imp 4252 89
* 1 4249
+ 4254 446
= 17 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4253 4260
imp 4261 89
imp 4262 89
imp 4246 4263
imp 4264 89
imp 4265 89
imp 258 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 2056
imp 4275 89
imp 4276 89
imp 4238 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4237 4291
imp 4292 89
imp 4233 4293
imp 4294 89
* 3946 5
= 4296 2184
imp 4295 4297
imp 4226 4298
all 4299
all 4300
spec 2190 1942 2667
spec 4301 127 4302
spec 4158 1 4303
spec 3945 112 4304
mp 3376 4305 2667
= 7 848
imp 4307 89
all 4308
imp 4309 89
imp 4310 1028
= 3844 127
imp 3917 1152
imp 4313 89
imp 4314 89
imp 1487 4315
imp 4316 89
imp 4317 89
imp 4312 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 3593 4332
imp 4333 89
imp 4311 4334
imp 4335 89
+ 446 636
+ 590 638
= 4338 1
+ 127 446
+ 51 4340
= 1 2415
= 2415 1
+ 4340 51
+ 446 590
+ 4345 51
= 4346 1
+ 51 446
+ 127 4348
+ 446 313
+ 51 2422
= 4350 4351
+ 590 8
+ 5 1030
= 4353 4354
all 4355
spec 34 127 2667
spec 4356 51 4357
spec 4352 446 4358
+ 127 3312
+ 446 3336
= 4361 2422
+ 1 590
= 1030 4363
spec 15 446 2667
spec 4364 51 4365
refl 4360
law 4367
subst 4362 3312 4348 4366 4368
+ 4345 1
+ 446 1030
= 4370 4371
+ 590 5
+ 4373 1
= 4374 4353
all 4375
spec 23 127 2667
spec 4376 446 4377
spec 4372 51 4378
subst 4347 4360 4349 4369 4379
subst 4347 4349 4341 4359 4380
s 4340
= 1 4346
+ 4340 0
s 4384
+ 4345 0
s 4386
= 4387 193
add0 4340
law 4389
refl 4385
law 4391
subst 4388 4384 4340 4390 4392
addS 4340 0
law 4394
subst 4347 4385 4382 4393 4395
refl 4344
law 4397
subst 4383 4344 4382 4396 4398
= 2415 193
spec 4364 127 4365
refl 2300
law 4402
subst 4400 1942 4340 4401 4403
subst 4343 4382 4344 4399 4404
subst 4343 4344 4341 4381 4405
subst 4342 2300 4341 4406 4403
+ 51 127
+ 446 4408
+ 590 4348
= 4410 1
+ 51 1942
+ 51 2414
= 4413 313
refl 4412
law 4415
subst 4414 1942 4340 4401 4416
+ 590 313
+ 51 1030
= 4418 4419
+ 597 8
+ 5 3953
= 4421 4422
all 4423
spec 34 446 2667
spec 4424 51 4425
spec 4420 127 4426
subst 4411 4412 4341 4417 4427
= 4338 1030
= 638 1
+ 1 446
= 2422 4431
spec 15 127 2667
spec 4432 51 4433
= 1 3312
= 3312 1
= 3034 193
add0 127
law 4438
refl 2931
law 4440
subst 4437 2930 127 4439 4441
addS 127 0
law 4443
subst 4436 2931 636 4442 4444
refl 3269
law 4446
subst 4435 3269 636 4445 4447
subst 4430 3269 4408 4434 4448
refl 4337
law 4450
subst 4429 636 4408 4449 4451
subst 4339 4409 4341 4428 4452
subst 4339 4341 2300 4407 4453
subst 4336 4337 2300 4454 2667
mp 3798 4306 4455
refl 3684
law 4457
subst 3693 3684 3568 4456 4458
mp 3688 3692 4459
mp 3658 3687 4460
* 3336 638
* 4462 5
+ 4463 1
= 4464 3515
imp 4465 89
all 4466
imp 4467 89
= 3650 4463
imp 4469 89
all 4470
imp 4471 89
* 2871 848
* 4473 17
= 3664 4474
imp 4475 89
all 4476
imp 4477 89
+ 4474 1
= 4479 5
imp 4480 89
all 4481
imp 4482 89
imp 4483 3668
imp 4478 4484
* 3946 112
+ 4486 1
= 4487 17
imp 4488 89
all 4489
imp 4490 89
= 4487 5
imp 4492 89
all 4493
imp 4494 89
imp 108 4495
imp 4491 4496
all 4497
* 3312 636
* 4499 1
spec 125 3684 2667
spec 4498 4500 4501
spec 4485 3522 4502
= 2416 4462
imp 4504 89
all 4505
imp 4506 89
= 3380 4473
imp 4508 89
all 4509
imp 4510 89
* 4473 5
= 3664 4512
imp 4513 89
all 4514
imp 4515 89
imp 108 4516
imp 4511 4517
* 2263 1022
= 3947 4519
imp 4520 89
all 4521
imp 4522 89
* 3946 17
+ 4524 1
* 4519 5
= 4525 4526
imp 4527 89
all 4528
imp 4529 89
imp 108 4530
imp 4523 4531
all 4532
* 3707 17
+ 4534 1
= 4535 148
imp 4536 89
all 4537
imp 4538 89
imp 108 4539
imp 4163 4540
all 4541
all 4542
spec 157 2300 2667
spec 4543 4499 4544
spec 4533 1 4545
spec 4518 1 4546
= 2416 2415
imp 4548 89
all 4549
imp 4550 89
= 3380 3379
imp 4552 89
all 4553
imp 4554 89
= 3380 5
imp 4556 89
all 4557
imp 4558 89
imp 4559 4559
imp 4555 4560
= 3947 17
imp 4562 89
all 4563
imp 4564 89
= 3947 5
imp 4566 89
all 4567
imp 4568 89
imp 108 4569
imp 4565 4570
all 4571
spec 125 2300 2667
spec 4572 2300 4573
spec 4561 4499 4574
= 2300 2300
imp 4343 4559
spec 110 2300 2667
spec 4577 2300 4578
mp 4576 4579 4403
mp 4551 4575 4580
* 590 446
+ 2415 4582
+ 4583 1
= 4584 4462
imp 4585 89
all 4586
imp 4587 89
= 2416 4583
imp 4589 89
all 4590
imp 4591 89
* 597 590
+ 3379 4593
= 3380 4594
imp 4595 89
all 4596
imp 4597 89
+ 4594 1
= 4599 5
imp 4600 89
all 4601
imp 4602 89
imp 4603 4559
imp 4598 4604
* 446 127
+ 2300 4606
spec 4572 4607 4573
spec 4605 4499 4608
= 4607 4607
spec 4590 4606 2667
refl 4607
law 4612
mp 4610 4611 4613
intro 4614
mp 4592 4609 4615
= 4607 4499
= 4583 1
imp 4618 4603
spec 110 4607 2667
spec 4619 4499 4620
* 127 446
+ 4622 446
+ 127 4623
+ 51 4624
= 1 4462
= 4462 1
* 4348 4408
+ 51 590
* 4629 4348
= 4630 1
+ 4408 4623
+ 4348 1
= 4633 4351
+ 51 5
+ 4635 1
+ 51 8
= 4636 4637
all 4638
spec 23 51 2667
spec 4639 127 4640
spec 4634 4623 4641
* 51 4408
* 446 4408
+ 4643 4644
* 51 4348
* 590 4348
+ 4646 4647
= 4648 1
+ 4408 4644
+ 4348 4647
= 4651 4633
= 4647 1
+ 446 4622
spec 4364 4622 4365
* 446 51
+ 4656 4606
* 590 51
+ 4658 4582
= 4659 1
+ 446 4606
+ 590 4582
= 4662 1030
* 590 1
* 1 590
= 4664 4665
spec 66 446 2667
spec 4666 127 4667
refl 4661
law 4669
subst 4663 4606 4622 4668 4670
+ 1 4582
= 4659 4672
spec 53 446 2667
refl 4657
law 4675
subst 4673 4656 446 4674 4676
subst 4660 4661 4654 4671 4677
* 590 313
+ 4658 4664
= 4679 4680
* 597 8
* 597 5
* 597 1
+ 4683 4684
= 4682 4685
all 4686
spec 74 446 2667
spec 4687 51 4688
spec 4681 127 4689
subst 4653 4657 4654 4678 4690
subst 4653 4654 4623 4655 4691
refl 4650
law 4693
subst 4652 4644 4623 4692 4694
+ 1 4647
= 4648 4696
= 4646 1
* 51 51
* 51 127
+ 4699 4700
* 51 446
+ 4699 4702
= 4703 1
+ 51 4700
+ 51 4702
= 4706 313
spec 56 127 2667
refl 4705
law 4709
subst 4707 4700 127 4708 4710
+ 1 4702
= 4703 4712
spec 56 51 2667
refl 4701
law 4715
subst 4713 4699 51 4714 4716
subst 4704 4705 4408 4711 4717
* 51 313
+ 4699 55
= 4719 4720
* 51 8
+ 244 55
= 4722 4723
all 4724
spec 74 51 2667
spec 4725 51 4726
spec 4721 127 4727
subst 4698 4701 4408 4718 4728
refl 4645
law 4730
subst 4697 4643 4408 4729 4731
subst 4649 4650 4632 4695 4732
* 4629 1
+ 55 4664
= 4734 4735
* 4635 1
+ 55 59
= 4737 4738
all 4739
spec 80 51 2667
spec 4740 446 4741
spec 4736 4408 4742
subst 4631 4645 4632 4733 4743
subst 4631 4632 4625 4642 4744
* 4348 636
* 4629 638
= 4747 4734
refl 4746
law 4749
subst 4748 636 4408 4449 4750
= 4462 3942
refl 4499
law 4753
subst 4752 3312 4348 4366 4754
subst 4627 4746 4628 4751 4755
subst 4627 4628 4625 4745 4756
subst 4626 4499 4625 4757 4754
+ 4341 4622
+ 51 4345
* 446 590
+ 4760 4761
= 4762 1
+ 4340 4622
+ 51 4764
+ 4345 4761
+ 51 4766
= 4767 313
= 4766 1
+ 127 4654
+ 590 4761
+ 446 4771
= 4772 2422
refl 4770
law 4774
subst 4773 4654 4623 4655 4775
spec 4372 4622 4378
subst 4769 4770 4624 4776 4777
refl 4765
law 4779
subst 4768 4764 4624 4778 4780
+ 4760 1
+ 51 4370
= 4782 4783
spec 4639 4340 4640
spec 4784 4622 4785
subst 4763 4765 4625 4781 4786
+ 4341 4606
+ 4760 4582
= 4789 4782
refl 4788
law 4791
subst 4790 4606 4622 4668 4792
= 4583 4672
subst 4794 2300 4341 4406 4613
subst 4618 4788 4759 4793 4795
subst 4618 4759 4625 4787 4796
subst 4618 4625 4499 4758 4797
mp 4617 4621 4798
mp 4588 4616 4799
mp 4507 4581 4800
mp 4507 4547 4801
spec 92 1 2667
mp 92 4802 4803
mp 4472 4503 4804
= 4500 3522
= 4463 1
imp 4807 4483
spec 110 4500 2667
spec 4808 3522 4809
* 1 127
* 1 4622
* 1 446
+ 4812 4813
+ 4811 4814
+ 1 4815
= 1 3515
= 3515 1
+ 1 4813
* 4819 4408
+ 5 1543
* 4821 4348
= 4822 1
+ 1 4811
+ 4824 4814
* 5 446
+ 5 4826
+ 4827 1
+ 4826 1
+ 5 4829
= 4828 4830
spec 23 1 2667
spec 22 4811 4832
spec 4831 4814 4833
* 1 4408
* 4813 4408
+ 4835 4836
* 5 4348
* 1543 4348
+ 4838 4839
= 4840 1
+ 4824 4836
+ 4827 4839
= 4843 4828
= 4839 1
+ 4813 4812
+ 1543 1
+ 1 1543
= 4847 4848
spec 15 4813 2667
spec 4849 4812 4850
* 4813 51
* 4813 127
+ 4852 4853
* 1543 51
* 1543 446
+ 4855 4856
= 4857 1
+ 4813 4853
+ 1543 4856
= 4860 4847
= 4856 1
* 1 4606
* 5 4582
= 4864 59
refl 4863
law 4866
subst 4865 4606 4622 4668 4867
* 1543 1
* 5 4664
= 4869 4870
spec 86 1 2667
spec 85 446 4872
spec 4871 127 4873
subst 4862 4863 4812 4868 4874
refl 4859
law 4876
subst 4861 4853 4812 4875 4877
+ 1 4856
= 4857 4879
spec 53 4813 2667
refl 4854
law 4882
subst 4880 4852 4813 4881 4883
subst 4858 4859 4846 4878 4884
* 1543 313
+ 4855 4869
= 4886 4887
* 17 597
* 4889 8
* 4889 5
* 4889 1
+ 4891 4892
= 4890 4893
all 4894
spec 74 4813 2667
spec 4895 51 4896
spec 4888 127 4897
subst 4845 4854 4846 4885 4898
subst 4845 4846 4814 4851 4899
refl 4842
law 4901
subst 4844 4836 4814 4900 4902
+ 1 4839
= 4840 4904
= 4838 1
+ 52 4811
* 5 51
+ 4908 4826
+ 1 4826
= 4909 4910
spec 53 1 2667
refl 4907
law 4913
subst 4911 52 1 4912 4914
* 5 313
+ 4908 59
= 4916 4917
spec 74 1 2667
spec 73 51 4919
spec 4918 127 4920
subst 4906 4907 4824 4915 4921
refl 4837
law 4923
subst 4905 4835 4824 4922 4924
subst 4841 4842 4825 4903 4925
* 4821 1
+ 59 4869
= 4927 4928
spec 80 1 2667
spec 79 4813 4930
spec 4929 4408 4931
subst 4823 4837 4825 4926 4932
subst 4823 4825 4816 4834 4933
* 4819 636
* 4821 638
= 4936 4927
refl 4935
law 4938
subst 4937 636 4408 4449 4939
= 3515 3942
= 3453 1
* 4348 1
* 4629 5
= 4944 1
* 446 1
+ 55 4946
+ 244 3611
= 4948 1
+ 1 4946
+ 5 3611
= 4951 8
spec 4666 1 4667
refl 4950
law 4954
subst 4952 4946 4813 4953 4955
+ 1 3611
= 4948 4957
spec 56 1 2667
refl 4947
law 4960
subst 4958 55 1 4959 4961
subst 4949 4950 4819 4956 4962
spec 4736 1 4742
subst 4945 4947 4819 4963 4964
= 3453 64
refl 3490
law 4967
subst 4966 3312 4348 4366 4968
subst 4942 4943 4819 4965 4969
refl 3522
law 4971
subst 4941 3490 4819 4970 4972
subst 4818 4935 4820 4940 4973
subst 4818 4820 4816 4934 4974
subst 4817 3522 4816 4975 4972
* 4625 1
+ 4761 590
+ 446 4978
+ 51 4979
* 4980 5
= 4981 1
* 4624 1
+ 55 4983
* 4979 5
+ 244 4985
= 4986 1
+ 1 4983
+ 5 4985
= 4989 8
= 4985 1
* 127 1
* 4623 1
+ 4992 4993
* 4978 5
+ 3594 4995
= 4996 1
+ 4811 4993
+ 4826 4995
= 4999 4829
= 4995 1
* 4622 1
+ 5002 4946
* 4761 5
+ 5004 3611
= 5005 1
+ 4812 4946
* 5 4761
+ 5008 3611
+ 5008 1
= 5009 5010
refl 5007
law 5012
subst 5011 4946 4813 4953 5013
= 5005 4957
= 5004 1
* 127 4813
* 446 1543
= 5018 1
* 4811 446
* 4826 1
* 5 4946
= 5021 5022
spec 85 127 4872
spec 5023 446 5024
* 4992 446
* 3594 590
= 5027 4665
= 4946 4813
spec 66 127 2667
spec 5029 1 5030
refl 5026
law 5032
subst 5028 4992 4811 5031 5033
= 1 5027
* 3594 1
* 446 59
= 5036 5037
* 3611 1
* 590 59
= 5039 5040
all 5041
spec 86 127 2667
spec 5042 1 5043
spec 5038 446 5044
subst 5035 5026 5017 5045 5033
subst 5019 5026 5020 5034 5046
subst 5019 5020 4812 5025 5047
* 127 4946
* 446 3611
= 5050 4946
refl 5049
law 5052
subst 5051 4946 4813 4953 5053
* 4761 1
* 446 4664
= 5055 5056
spec 5042 446 5043
spec 5057 1 5058
subst 5016 5049 5017 5054 5059
subst 5016 5017 4812 5048 5060
refl 5003
law 5062
subst 5015 5002 4812 5061 5063
subst 5006 5007 4814 5014 5064
* 4978 1
+ 5055 4664
= 5066 5067
* 590 597
+ 5069 5
* 5070 1
* 5069 1
+ 5072 59
= 5071 5073
all 5074
spec 80 4622 2667
spec 5075 446 5076
spec 5068 1 5077
subst 5001 5003 4814 5065 5078
refl 4998
law 5080
subst 5000 4993 4814 5079 5081
+ 1 4995
= 4996 5083
refl 4994
law 5085
subst 5084 4992 4811 5031 5086
subst 4997 4998 4815 5082 5087
* 4979 1
+ 4946 5066
= 5089 5090
* 4373 1
+ 4664 59
= 5092 5093
all 5094
spec 80 127 2667
spec 5095 4623 5096
spec 5091 1 5097
subst 4991 4994 4815 5088 5098
refl 4988
law 5100
subst 4990 4983 4815 5099 5101
+ 1 4985
= 4986 5103
refl 4984
law 5105
subst 5104 55 1 4959 5106
subst 4987 4988 4816 5102 5107
* 4980 1
+ 55 5089
= 5109 5110
spec 4740 4624 4741
spec 5111 1 5112
subst 4982 4984 4816 5108 5113
= 4463 64
refl 4500
law 5116
subst 5115 4499 4625 4757 5117
subst 4807 4977 4816 5114 5118
subst 4807 4816 3522 4976 5119
mp 4806 4810 5120
mp 4468 4805 5121
mp 3654 4461 5122
mp 3529 3648 5123
mp 3521 3523 5124
intro 5125
mp 3500 3514 5126
mp 3462 3493 5127
* 5 3336
+ 5129 1
= 5130 112
imp 5131 89
all 5132
imp 5133 89
= 3454 5129
imp 5135 89
all 5136
imp 5137 89
* 17 2871
= 3468 5139
imp 5140 89
all 5141
imp 5142 89
+ 5139 1
= 5144 5
imp 5145 89
all 5146
imp 5147 89
imp 5148 3472
imp 5143 5149
+ 3553 1
= 5151 17
imp 5152 89
all 5153
imp 5154 89
= 5151 5
imp 5156 89
all 5157
imp 5158 89
imp 108 5159
imp 5155 5160
all 5161
spec 125 3490 2667
spec 5162 3313 5163
spec 5150 17 5164
= 3490 3313
imp 4942 3472
spec 110 3490 2667
spec 5167 3313 5168
= 1 5129
= 5129 1
* 1 4348
* 5 4629
= 5173 1
+ 52 4813
+ 4908 1543
= 5176 4848
refl 5175
law 5178
subst 5177 52 1 4912 5179
spec 4918 446 4920
subst 5174 5175 4819 5180 5181
= 5129 59
refl 3313
law 5184
subst 5183 3312 4348 4366 5185
subst 5171 5172 4819 5182 5186
subst 5170 3313 4819 5187 5185
subst 4942 4819 3313 5188 4970
mp 5166 5169 5189
mp 5138 5165 5190
* 17 3336
+ 5192 1
= 5193 112
imp 5194 89
all 5195
imp 5196 89
= 5130 5192
imp 5198 89
all 5199
imp 5200 89
* 112 2871
= 5144 5202
imp 5203 89
all 5204
imp 5205 89
+ 5202 1
= 5207 5
imp 5208 89
all 5209
imp 5210 89
imp 5211 5148
imp 5206 5212
* 112 2263
+ 5214 1
= 5215 17
imp 5216 89
all 5217
imp 5218 89
= 5215 5
imp 5220 89
all 5221
imp 5222 89
imp 108 5223
imp 5219 5224
all 5225
* 5 3312
spec 125 3313 2667
spec 5226 5227 5228
spec 5213 17 5229
+ 3336 1
= 5231 3336
imp 5232 89
all 5233
imp 5234 89
+ 2871 1
= 5236 5
imp 5237 89
all 5238
imp 5239 89
= 5144 148
imp 5241 89
all 5242
imp 5243 89
imp 5240 5244
imp 457 5245
+ 430 1
* 127 5
= 5247 5248
imp 5249 89
all 5250
imp 5251 89
imp 108 5252
imp 1311 5253
all 5254
spec 157 1 2667
spec 156 5 5256
spec 5255 3312 5257
spec 5246 3312 5258
imp 2533 1688
imp 5260 89
imp 5261 89
imp 258 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 1218 2648
all 5271
all 5272
= 740 1224
imp 5274 89
all 5275
imp 5276 89
+ 1229 112
= 17 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
imp 5273 5286
imp 5287 89
imp 5288 89
imp 258 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 108
imp 3832 5298
+ 1084 51
* 5 5300
s 5301
+ 5302 1
= 5303 283
imp 5304 89
all 5305
imp 5306 89
+ 288 5301
= 127 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
imp 277 5315
imp 1183 5316
all 5317
all 5318
= 740 1189
imp 5320 89
all 5321
imp 5322 89
+ 1194 112
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
imp 5331 89
imp 5319 5332
imp 5333 89
imp 5334 89
imp 258 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 108
imp 4043 5344
all 5345
spec 5346 1 2667
spec 5299 5 5347
mp 3376 5348 2667
mp 5270 5349 2667
mp 204 5259 5350
spec 92 3312 2667
mp 5235 5351 5352
mp 5201 5230 5353
= 5227 17
= 5192 1
imp 5356 5211
spec 110 5227 2667
spec 5357 17 5358
= 1 112
refl 17
law 5361
subst 5360 17 5227 2667 5362
mp 5355 5359 5363
mp 5197 5354 5364
mp 5134 5191 5365
mp 3458 5128 5366
mp 132 2667 5367
intro 5368
gen 5369
mp 3378 3452 5370
intro 5371
dne 5372
intro 5373
mp 3271 2667 2667
intro 5375
intro 5376
mp 3273 2667 5377
intro 5378
dne 5379
mp 3271 5374 5380
intro 5381
mp 2411 2667 2667
intro 5383
intro 5384
mp 3273 2667 5385
intro 5386
dne 5387
mp 2411 5382 5388
intro 5389
mp 3274 5390 2667
mp 117 2667 5391
intro 5392
gen 5393
mp 3276 3351 5394
intro 5395
dne 5396
intro 5397
intro 5398
gen 5399
gen 5400
intro 5401
gen 5402
mp 2795 3268 5403
gen 5404
mp 2299 2680 5405
intro 5406
imp 1305 89
= 1046 5
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
= 8 446
imp 5414 89
all 5415
imp 5416 89
imp 5413 5417
spec 240 112 2667
spec 5418 17 5419
mp 5408 5420 2667
* 636 17
* 5 380
= 5422 5423
imp 1221 5286
imp 5425 89
imp 5426 89
imp 258 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
spec 892 127 2667
* 638 112
* 17 636
= 5439 5440
* 848 127
* 112 638
= 5442 5443
imp 1146 89
all 5445
spec 892 17 2667
* 1022 446
* 127 848
= 5448 5449
= 69 193
imp 5451 89
all 5452
= 59 0
imp 5454 89
spec 198 59 2667
= 0 59
= 0 1
imp 5458 89
imp 326 5459
spec 189 0 2667
spec 5460 59 5461
= 313 148
imp 5463 89
all 5464
imp 5465 89
imp 326 5466
imp 571 5467
spec 333 5 2667
spec 5468 1 5469
= 740 1323
imp 5471 89
all 5472
imp 5473 89
+ 1328 112
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5474 5480
imp 5481 89
imp 5482 89
imp 1320 5483
imp 5484 89
imp 5485 89
imp 258 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 326
spec 991 590 2667
spec 5495 5 5496
mp 1372 5497 2667
mp 322 5470 5498
imp 1460 2546
imp 5500 89
imp 5501 89
imp 258 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 326
spec 991 112 2667
spec 5511 1 5512
mp 1146 5513 2667
mp 326 5499 5514
mp 330 5462 5515
= 1 69
refl 59
law 5518
subst 5517 59 0 2667 5519
mp 5457 5516 5520
intro 5521
mp 5455 5456 5522
* 1222 590
* 446 1022
= 5524 5525
* 5524 193
* 5525 193
= 5527 5528
* 1187 597
* 5530 193
* 590 1222
* 5532 193
= 5531 5533
= 5530 5532
imp 5534 5535
* 1321 765
* 5537 193
= 5538 221
= 5537 5
imp 5539 5540
all 5541
spec 229 5524 2667
spec 5542 5525 5543
spec 5536 1 5544
* 5530 1
* 5532 1
= 5546 5547
* 5530 430
= 5549 1
* 69 590
* 1222 5551
* 5525 69
* 430 597
* 1187 5554
= 5555 1
* 1222 112
* 1187 127
= 5558 1
* 1022 17
* 5560 5
* 5561 446
* 5557 17
* 5563 590
= 5564 1
* 17 446
* 5 5566
* 446 597
* 17 5568
* 5 5569
+ 5567 5570
* 5532 430
= 1 5572
= 5572 1
+ 446 5568
* 5 17
* 5575 5576
* 590 765
+ 590 5578
* 17 112
* 5579 5580
= 5581 1
* 446 5576
* 5568 5576
+ 5583 5584
* 590 5580
* 5578 5580
+ 5586 5587
= 5588 1
+ 5567 5584
* 112 590
* 17 5591
+ 5592 5587
+ 5592 1
= 5593 5594
= 5587 1
* 5 4889
* 446 5597
* 112 765
* 17 5599
* 590 5600
= 5601 1
* 446 4889
* 5 5603
* 590 5599
* 17 5605
= 5606 70
= 5605 1
* 5566 597
* 5591 1
* 112 4664
= 5610 5611
* 5248 1
* 127 59
= 5613 5614
all 5615
spec 86 17 2667
spec 5616 446 5617
spec 5612 597 5618
* 446 17
* 5620 597
* 590 112
* 5622 765
* 1 765
= 5623 5624
spec 4666 17 4667
refl 5621
law 5627
subst 5625 5620 5566 5626 5628
= 1 5623
* 5622 1
* 590 335
= 5631 5632
* 4683 1
* 597 59
= 5634 5635
all 5636
spec 86 446 2667
spec 5637 17 5638
spec 5633 597 5639
subst 5630 5621 5603 5640 5628
subst 5608 5621 5609 5629 5641
subst 5608 5609 5569 5619 5642
refl 5604
law 5644
subst 5607 5603 5569 5643 5645
* 4826 4889
* 17 590
* 5648 1
* 17 4664
= 5649 5650
* 148 1
* 112 59
= 5652 5653
all 5654
spec 86 5 2667
spec 5655 446 5656
spec 5651 4889 5657
* 3594 4889
* 590 17
* 5660 5599
* 1 5599
= 5661 5662
spec 4666 5 4667
refl 5659
law 5665
subst 5663 3594 4826 5664 5666
= 1 5661
* 5660 1
* 590 70
= 5669 5670
spec 5637 5 5638
spec 5671 4889 5672
subst 5668 5659 5598 5673 5666
subst 5602 5659 5647 5667 5674
subst 5602 5647 5604 5658 5675
subst 5602 5604 5570 5646 5676
* 597 5576
* 446 5678
* 765 5580
* 590 5680
= 5681 4664
= 5680 1
* 597 17
* 5 5684
* 765 112
* 17 5686
= 5687 70
* 765 1
= 5689 5624
spec 66 597 2667
spec 5690 17 5691
refl 5685
law 5693
subst 5688 5684 4889 5692 5694
* 1576 17
* 17 765
* 5697 1
* 17 5689
= 5698 5699
spec 5655 597 5656
spec 5700 17 5701
* 4683 17
* 765 17
* 5704 112
= 5705 1636
spec 5690 5 5691
refl 5703
law 5708
subst 5706 4683 1576 5707 5709
= 1 5705
* 5704 1
* 765 70
= 5712 5713
* 798 5
* 5715 1
* 798 59
= 5716 5717
all 5718
spec 86 597 2667
spec 5719 5 5720
spec 5714 17 5721
subst 5711 5703 5678 5722 5709
subst 5683 5703 5696 5710 5723
subst 5683 5696 5685 5702 5724
subst 5683 5685 5597 5695 5725
refl 5679
law 5727
subst 5682 5678 5597 5726 5728
* 5578 1
* 590 5689
= 5730 5731
spec 5637 597 5638
spec 5732 5576 5733
subst 5596 5679 5598 5729 5734
subst 5596 5598 5570 5677 5735
refl 5590
law 5737
subst 5595 5584 5570 5736 5738
+ 1 5587
= 5588 5740
= 5586 1
* 5 5620
* 17 5622
= 5744 70
refl 5743
law 5746
subst 5745 5620 5566 5626 5747
* 4826 17
spec 5651 17 5657
* 3594 17
* 5660 112
= 5752 1636
refl 5751
law 5754
subst 5753 3594 4826 5664 5755
= 1 5752
spec 5671 17 5672
subst 5757 5751 5583 5758 5755
subst 5742 5751 5749 5756 5759
subst 5742 5749 5743 5750 5760
subst 5742 5743 5567 5748 5761
refl 5585
law 5763
subst 5741 5583 5567 5762 5764
subst 5589 5590 5571 5739 5765
* 5579 1
+ 4664 5730
= 5767 5768
+ 597 5
* 5770 1
+ 4684 59
= 5771 5772
all 5773
spec 80 446 2667
spec 5774 5568 5775
spec 5769 5576 5776
subst 5582 5585 5571 5766 5777
* 5575 69
* 5579 430
= 5780 5767
= 335 1636
spec 66 17 2667
spec 5782 5 5783
refl 5779
law 5785
subst 5781 69 5576 5784 5786
* 1 430
= 5572 5788
= 5532 1
+ 51 597
* 446 5791
+ 51 765
* 590 5793
= 5794 1
+ 4656 5568
+ 4658 5578
+ 1 5578
= 5797 5798
refl 5796
law 5800
subst 5799 4656 446 4674 5801
spec 4681 597 4689
subst 5795 5796 5575 5802 5803
= 5532 4664
= 1222 1
+ 765 1
+ 1 765
= 5807 5808
spec 15 597 2667
spec 5809 51 5810
= 1 2263
= 2263 1
s 2942
s 3045
= 5815 193
add0 597
law 5817
refl 5814
law 5819
subst 5816 2942 597 5818 5820
addS 597 0
law 5822
subst 5813 5814 1022 5821 5823
refl 2871
law 5825
subst 5812 2871 1022 5824 5826
subst 5806 2871 5791 5811 5827
refl 5525
law 5829
subst 5805 1022 5791 5828 5830
subst 5790 5792 5575 5804 5831
refl 5553
law 5833
subst 5789 5525 5575 5832 5834
subst 5574 5779 5577 5787 5835
subst 5574 5577 5571 5778 5836
subst 5573 5553 5571 5837 5834
+ 5576 5597
* 5839 446
+ 5580 5600
* 5841 590
= 5842 1
* 5576 446
* 5597 446
+ 5844 5845
* 5580 590
* 5600 590
+ 5847 5848
= 5849 1
+ 5567 5845
+ 5592 5848
= 5852 5594
= 5848 1
* 4889 446
* 5 5855
* 5599 590
* 17 5857
= 5858 70
= 5857 1
* 597 446
* 17 5861
* 765 590
* 112 5863
= 5864 335
spec 5690 446 5691
refl 5862
law 5867
subst 5865 5861 5568 5866 5868
* 5599 1
* 112 5689
= 5870 5871
spec 5616 597 5617
spec 5872 446 5873
subst 5860 5862 5569 5869 5874
refl 5856
law 5876
subst 5859 5855 5569 5875 5877
* 5600 1
* 17 5870
= 5879 5880
spec 5655 4889 5656
spec 5881 446 5882
subst 5854 5856 5570 5878 5883
refl 5851
law 5885
subst 5853 5845 5570 5884 5886
+ 1 5848
= 5849 5888
* 5580 1
* 17 335
= 5890 5891
spec 5655 17 5656
spec 5892 446 5893
refl 5846
law 5895
subst 5889 5844 5567 5894 5896
subst 5850 5851 5571 5887 5897
* 5841 1
+ 5890 5879
= 5899 5900
* 112 127
+ 5902 5
* 5903 1
* 5902 1
+ 5905 59
= 5904 5906
all 5907
spec 80 5576 2667
spec 5908 5597 5909
spec 5901 446 5910
subst 5843 5846 5571 5898 5911
= 5564 4665
= 5563 1
+ 17 4889
* 5915 5
+ 112 5599
* 5917 17
= 5918 1
+ 69 4891
* 5599 17
+ 430 5921
= 5922 1
+ 5576 4891
+ 5580 5921
+ 5580 1
= 5925 5926
= 5921 1
* 17 1576
* 112 5697
= 5930 1
* 5576 597
spec 5892 597 5893
* 69 597
* 430 765
= 5935 5624
refl 5934
law 5937
subst 5936 69 5576 5784 5938
= 1 5935
* 430 1
* 112 70
= 5941 5942
spec 5616 5 5617
spec 5943 597 5944
subst 5940 5934 5929 5945 5938
subst 5931 5934 5932 5939 5946
subst 5931 5932 5597 5933 5947
* 17 4683
* 112 5704
= 5950 335
refl 5949
law 5952
subst 5951 4683 1576 5707 5953
spec 5872 5 5873
subst 5928 5949 5929 5954 5955
subst 5928 5929 5597 5948 5956
refl 5924
law 5958
subst 5927 4891 5597 5957 5959
+ 1 5921
= 5922 5961
refl 5920
law 5963
subst 5962 69 5576 5784 5964
subst 5923 5924 5839 5960 5965
* 5917 1
+ 335 5870
= 5967 5968
+ 127 5
* 5970 1
+ 4992 59
= 5971 5972
all 5973
spec 80 17 2667
spec 5974 4889 5975
spec 5969 5 5976
subst 5919 5920 5839 5966 5977
* 1 17
= 5563 5979
= 5557 1
* 5791 17
* 5793 112
= 5983 1
* 51 17
+ 5985 5684
* 51 112
+ 5987 5686
= 5988 1
+ 17 5684
+ 112 5686
= 5991 113
refl 5990
law 5993
subst 5992 5684 4889 5692 5994
+ 1 5686
= 5988 5996
spec 56 17 2667
refl 5986
law 5999
subst 5997 5985 17 5998 6000
subst 5989 5990 5915 5995 6001
* 5793 1
+ 55 5689
= 6003 6004
spec 4740 597 4741
spec 6005 17 6006
subst 5984 5986 5915 6002 6007
= 5557 1636
refl 5560
law 6010
subst 6009 1022 5791 5828 6011
subst 5981 5982 5915 6008 6012
refl 5561
law 6014
subst 5980 5560 5915 6013 6015
subst 5914 5916 5839 5978 6016
refl 5562
law 6018
subst 5913 5561 5839 6017 6019
subst 5565 5840 5571 5912 6020
subst 5565 5571 5553 5838 6021
= 1 5564
* 1321 446
s 6024
+ 6025 1
= 6026 1849
imp 6027 89
all 6028
imp 6029 89
+ 1854 6024
= 17 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6030 6036
imp 6037 89
imp 6038 89
imp 1846 6039
imp 6040 89
imp 6041 89
imp 258 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
* 1753 590
s 6051
+ 6052 1
= 6053 1916
imp 6054 89
all 6055
imp 6056 89
+ 1921 6051
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6057 6063
imp 6064 89
imp 6065 89
imp 1913 6066
imp 6067 89
imp 6068 89
imp 258 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
+ 1022 127
= 6078 1222
+ 2026 1
= 6080 1222
imp 6081 89
all 6082
imp 6083 89
= 446 0
imp 6084 6085
+ 1222 1
= 6087 1187
imp 6088 89
all 6089
imp 6090 89
+ 1753 112
= 6092 1085
s 4170
= 169 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 297
all 6099
all 6100
s 4093
* 6102 5
s 6103
= 1046 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 446
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
imp 6117 89
imp 6101 6118
imp 6119 89
imp 6120 89
imp 258 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
s 3960
= 169 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 297
all 6135
all 6136
s 3882
* 6138 5
s 6139
= 637 6140
imp 6141 89
all 6142
imp 6143 89
* 1 6140
+ 6145 127
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6144 6151
imp 6152 89
imp 6153 89
imp 6137 6154
imp 6155 89
imp 6156 89
imp 258 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
* 59 798
= 6166 17
imp 6167 89
imp 1146 6168
imp 6169 89
imp 6170 89
imp 6165 6171
imp 6172 89
imp 6173 89
imp 6129 6174
imp 6175 89
imp 6176 89
imp 6093 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6091 6191
imp 6192 89
imp 6086 6193
imp 6194 89
+ 1847 1
= 6196 1187
imp 6197 89
all 6198
imp 6199 89
= 590 0
imp 6200 6201
+ 1187 1
= 6203 1321
imp 6204 89
all 6205
imp 6206 89
+ 1085 112
= 6208 1048
v n18
s 6210
= 169 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 297
all 6216
all 6217
s 6130
* 6219 5
s 6220
= 1046 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 446
= 17 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
imp 6234 89
imp 6218 6235
imp 6236 89
imp 6237 89
imp 258 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
= 637 6104
imp 6247 89
all 6248
imp 6249 89
+ 6109 127
= 17 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6250 6256
imp 6257 89
imp 6258 89
imp 6101 6259
imp 6260 89
imp 6261 89
imp 258 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
* 59 1036
= 6271 17
imp 6272 89
imp 1146 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
imp 6278 89
imp 6246 6279
imp 6280 89
imp 6281 89
imp 6209 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6207 6296
imp 6297 89
imp 6202 6298
imp 6299 89
+ 1222 446
= 6301 1187
* 1085 597
s 6303
+ 6304 1
= 6305 3892
imp 6306 89
all 6307
imp 6308 89
+ 3897 6303
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
imp 6317 89
imp 3889 6318
imp 6319 89
imp 6320 89
imp 258 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
* 5557 1
* 6330 590
= 6331 5558
imp 5435 6332
imp 6077 6333
imp 6329 6334
imp 6302 6335
imp 6300 6336
+ 1914 1
= 6338 1321
imp 6339 89
all 6340
imp 6341 89
= 597 0
imp 6342 6343
+ 1321 1
= 6345 1753
imp 6346 89
all 6347
imp 6348 89
+ 1048 112
= 6350 3882
v n19
s 6352
= 169 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 297
all 6358
all 6359
s 6094
* 6361 5
s 6362
= 1046 6363
imp 6364 89
all 6365
imp 6366 89
* 1 6363
+ 6368 446
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6367 6374
imp 6375 89
imp 6376 89
imp 6360 6377
imp 6378 89
imp 6379 89
imp 258 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
= 637 6221
imp 6389 89
all 6390
imp 6391 89
+ 6226 127
= 17 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6392 6398
imp 6399 89
imp 6400 89
imp 6218 6401
imp 6402 89
imp 6403 89
imp 258 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
* 59 1179
= 6413 17
imp 6414 89
imp 1146 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
imp 6420 89
imp 6388 6421
imp 6422 89
imp 6423 89
imp 6351 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6349 6438
imp 6439 89
imp 6344 6440
imp 6441 89
+ 1187 590
= 6443 1321
* 1048 765
s 6445
+ 6446 1
= 6447 4103
imp 6448 89
all 6449
imp 6450 89
+ 4108 6445
= 17 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6451 6457
imp 6458 89
imp 6459 89
imp 4100 6460
imp 6461 89
imp 6462 89
imp 258 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 1186 5332
imp 6472 89
imp 6473 89
imp 258 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
= 3769 6024
imp 6482 6483
imp 3917 6484
imp 6471 6485
imp 6444 6486
imp 6442 6487
all 6488
+ 3890 1
= 6490 1753
imp 6491 89
all 6492
imp 6493 89
= 765 0
imp 6494 6495
+ 1753 1
= 6497 1085
imp 6498 89
all 6499
imp 6500 89
+ 3882 112
= 6502 4093
v n20
s 6504
= 169 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 297
all 6510
all 6511
s 6211
* 6513 5
s 6514
= 1046 6515
imp 6516 89
all 6517
imp 6518 89
* 1 6515
+ 6520 446
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6519 6526
imp 6527 89
imp 6528 89
imp 6512 6529
imp 6530 89
imp 6531 89
imp 258 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
= 637 6363
imp 6541 89
all 6542
imp 6543 89
+ 6368 127
= 17 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
imp 6360 6553
imp 6554 89
imp 6555 89
imp 258 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
* 59 1084
= 6565 17
imp 6566 89
imp 1146 6567
imp 6568 89
imp 6569 89
imp 6564 6570
imp 6571 89
imp 6572 89
imp 6540 6573
imp 6574 89
imp 6575 89
imp 6503 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6501 6590
imp 6591 89
imp 6496 6592
imp 6593 89
+ 1321 597
= 6595 1753
= 1046 6140
imp 6597 89
all 6598
imp 6599 89
+ 6145 446
= 17 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6600 6606
imp 6607 89
imp 6608 89
imp 6137 6609
imp 6610 89
imp 6611 89
imp 258 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 5494 1148
imp 4128 6621
imp 6620 6622
imp 6596 6623
imp 6594 6624
all 6625
all 6626
+ 4101 1
= 6628 1085
imp 6629 89
all 6630
imp 6631 89
= 798 0
imp 6632 6633
+ 1085 1
= 6635 1048
imp 6636 89
all 6637
imp 6638 89
+ 4093 112
= 6640 6130
v n21
s 6642
= 169 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 297
all 6648
all 6649
s 6353
* 6651 5
s 6652
= 1046 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 446
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
imp 6666 89
imp 6650 6667
imp 6668 89
imp 6669 89
imp 258 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
= 637 6515
imp 6679 89
all 6680
imp 6681 89
+ 6520 127
= 17 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 6512 6691
imp 6692 89
imp 6693 89
imp 258 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
* 59 1047
= 6703 17
imp 6704 89
imp 1146 6705
imp 6706 89
imp 6707 89
imp 6702 6708
imp 6709 89
imp 6710 89
imp 6678 6711
imp 6712 89
imp 6713 89
imp 6641 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6639 6728
imp 6729 89
imp 6634 6730
imp 6731 89
imp 1146 6167
imp 6165 6733
imp 6129 6734
imp 6093 6735
imp 6732 6736
all 6737
all 6738
all 6739
+ 6138 1
= 6741 1048
imp 6742 89
all 6743
imp 6744 89
imp 6745 1028
+ 1048 1
= 6747 3882
imp 6748 89
all 6749
imp 6750 89
+ 6130 112
= 6752 6094
v n22
s 6754
= 169 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 297
all 6760
all 6761
s 6505
* 6763 5
s 6764
= 1046 6765
imp 6766 89
all 6767
imp 6768 89
* 1 6765
+ 6770 446
= 17 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6769 6776
imp 6777 89
imp 6778 89
imp 6762 6779
imp 6780 89
imp 6781 89
imp 258 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
= 637 6653
imp 6791 89
all 6792
imp 6793 89
+ 6658 127
= 17 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 89
imp 6650 6803
imp 6804 89
imp 6805 89
imp 258 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 1152
imp 6815 89
imp 6816 89
imp 6790 6817
imp 6818 89
imp 6819 89
imp 6753 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6751 6834
imp 6835 89
imp 6746 6836
imp 6837 89
imp 6270 1252
imp 6246 6839
imp 6209 6840
imp 6838 6841
all 6842
all 6843
all 6844
all 6845
+ 6102 1
= 6847 590
imp 6848 89
all 6849
imp 6850 89
imp 6851 1028
= 1030 4093
imp 6853 89
all 6854
imp 6855 89
= 1035 6211
v n23
s 6858
= 169 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 297
all 6864
all 6865
s 6643
* 6867 5
s 6868
= 1046 6869
imp 6870 89
all 6871
imp 6872 89
* 1 6869
+ 6874 446
= 17 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6873 6880
imp 6881 89
imp 6882 89
imp 6866 6883
imp 6884 89
imp 6885 89
imp 258 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 1155
imp 6895 89
imp 6896 89
imp 6857 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6856 6911
imp 6912 89
imp 6852 6913
imp 6914 89
= 1177 3882
imp 6388 1253
imp 6916 6917
imp 6915 6918
all 6919
all 6920
all 6921
all 6922
all 6923
spec 1262 1222 2667
spec 6924 1022 6925
spec 6846 446 6926
spec 6740 127 6927
spec 6627 5557 6928
spec 6489 5560 6929
spec 6337 5 6930
mp 6195 6931 2667
= 6301 1
+ 597 127
s 6934
+ 765 446
s 6936
= 6937 193
refl 6935
law 6939
subst 6938 6934 765 2667 6940
+ 127 597
+ 51 6942
= 1 6937
= 6937 1
+ 6942 51
+ 446 765
+ 6947 51
= 6948 1
+ 127 5791
spec 4352 597 4358
+ 127 2871
+ 446 2263
= 6953 2422
refl 6952
law 6955
subst 6954 2871 5791 5811 6956
+ 6947 1
+ 446 5807
= 6958 6959
spec 4376 597 4377
spec 6960 51 6961
subst 6949 6952 6950 6957 6962
subst 6949 6950 6943 6951 6963
s 6942
= 1 6948
+ 6942 0
s 6967
+ 6947 0
s 6969
= 6970 193
add0 6942
law 6972
refl 6968
law 6974
subst 6971 6967 6942 6973 6975
addS 6942 0
law 6977
subst 6949 6968 6965 6976 6978
refl 6946
law 6980
subst 6966 6946 6965 6979 6981
spec 5809 127 5810
subst 6938 6934 6942 6983 6940
subst 6945 6965 6946 6982 6984
subst 6945 6946 6943 6964 6985
subst 6944 6935 6943 6986 6940
+ 5791 127
+ 5793 446
= 6989 1
+ 51 6934
+ 51 6936
= 6992 313
refl 6991
law 6994
subst 6993 6934 6942 6983 6995
+ 5793 1
+ 51 5807
= 6997 6998
spec 4639 597 4640
spec 6999 127 7000
subst 6990 6991 6943 6996 7001
= 6301 4431
refl 6078
law 7004
subst 7003 1022 5791 5828 7005
subst 6933 6988 6943 7002 7006
subst 6933 6943 6935 6987 7007
subst 6933 6935 1222 6941 7008
mp 6079 6932 7009
= 3589 1755
imp 7011 89
all 7012
imp 7013 89
+ 1760 590
= 17 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7014 7020
imp 7021 89
imp 7022 89
imp 1752 7023
imp 7024 89
imp 7025 89
imp 258 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
= 740 1087
imp 7035 89
all 7036
imp 7037 89
+ 1092 112
= 17 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7038 7044
imp 7045 89
imp 7046 89
imp 1083 7047
imp 7048 89
imp 7049 89
imp 258 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
* 1085 112
s 7059
+ 7060 1
= 7061 3892
imp 7062 89
all 7063
imp 7064 89
+ 3897 7059
= 17 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
imp 7073 89
imp 3889 7074
imp 7075 89
imp 7076 89
imp 258 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7058 7085
spec 888 765 2667
spec 7086 112 7087
mp 7034 7088 2667
mp 6077 7010 7089
= 740 1755
imp 7091 89
all 7092
imp 7093 89
+ 1760 112
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
imp 7102 89
imp 1752 7103
imp 7104 89
imp 7105 89
imp 258 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
* 1753 112
s 7115
+ 7116 1
= 7117 1916
imp 7118 89
all 7119
imp 7120 89
+ 1921 7115
= 17 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
imp 7129 89
imp 1913 7130
imp 7131 89
imp 7132 89
imp 258 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7114 7141
spec 888 597 2667
spec 7142 17 7143
mp 1348 7144 2667
mp 6050 7090 7145
mp 1699 7146 2667
subst 6023 5562 5557 7147 6019
subst 5559 5562 5553 6022 7148
* 1187 1
= 5555 7150
= 6934 765
= 6203 765
imp 7153 89
all 7154
imp 7155 89
imp 7156 6201
= 5807 798
imp 7158 89
all 7159
imp 7160 89
+ 1179 112
= 7162 1084
= 169 4170
imp 7164 89
all 7165
imp 7166 89
imp 7167 297
all 7168
all 7169
* 4093 5
s 7171
= 1046 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 446
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
imp 7185 89
imp 7170 7186
imp 7187 89
imp 7188 89
imp 258 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
= 169 3960
imp 7198 89
all 7199
imp 7200 89
imp 7201 297
all 7202
all 7203
* 3882 5
s 7205
= 637 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 127
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
imp 7219 89
imp 7204 7220
imp 7221 89
imp 7222 89
imp 258 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 6276
imp 7232 89
imp 7233 89
imp 7197 7234
imp 7235 89
imp 7236 89
imp 7163 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7161 7251
imp 7252 89
imp 7157 7253
imp 7254 89
= 6345 798
imp 7256 89
all 7257
imp 7258 89
imp 7259 6343
+ 798 1
= 7261 1036
imp 7262 89
all 7263
imp 7264 89
+ 1084 112
= 7266 1047
= 169 6210
imp 7268 89
all 7269
imp 7270 89
imp 7271 297
all 7272
all 7273
* 6130 5
s 7275
= 1046 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 446
= 17 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
imp 7274 7290
imp 7291 89
imp 7292 89
imp 258 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
= 637 7172
imp 7302 89
all 7303
imp 7304 89
+ 7177 127
= 17 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7313 89
imp 7170 7314
imp 7315 89
imp 7316 89
imp 258 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 6418
imp 7326 89
imp 7327 89
imp 7301 7328
imp 7329 89
imp 7330 89
imp 7267 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7265 7345
imp 7346 89
imp 7260 7347
imp 7348 89
= 6936 798
= 1023 1087
imp 7351 89
all 7352
imp 7353 89
+ 1092 597
= 17 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 89
imp 1083 7363
imp 7364 89
imp 7365 89
imp 258 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
* 335 597
= 7375 127
imp 5435 7376
imp 7034 7377
imp 7374 7378
imp 7350 7379
imp 7349 7380
= 6497 1036
imp 7382 89
all 7383
imp 7384 89
imp 7385 6495
+ 1036 1
= 7387 1179
imp 7388 89
all 7389
imp 7390 89
+ 1047 112
= 7392 1076
= 169 6352
imp 7394 89
all 7395
imp 7396 89
imp 7397 297
all 7398
all 7399
* 6094 5
s 7401
= 1046 7402
imp 7403 89
all 7404
imp 7405 89
* 1 7402
+ 7407 446
= 17 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7406 7413
imp 7414 89
imp 7415 89
imp 7400 7416
imp 7417 89
imp 7418 89
imp 258 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
= 637 7276
imp 7428 89
all 7429
imp 7430 89
+ 7281 127
= 17 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7431 7437
imp 7438 89
imp 7439 89
imp 7274 7440
imp 7441 89
imp 7442 89
imp 258 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 6570
imp 7452 89
imp 7453 89
imp 7427 7454
imp 7455 89
imp 7456 89
imp 7393 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7391 7471
imp 7472 89
imp 7386 7473
imp 7474 89
+ 798 590
= 7476 1036
= 6087 1050
imp 7478 89
all 7479
imp 7480 89
+ 1055 765
= 17 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7481 7487
imp 7488 89
imp 7489 89
imp 1045 7490
imp 7491 89
imp 7492 89
imp 258 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
= 1147 446
imp 6482 7502
imp 1112 7503
imp 7501 7504
imp 7477 7505
imp 7475 7506
all 7507
= 6635 1179
imp 7509 89
all 7510
imp 7511 89
imp 7512 6633
+ 1179 1
= 7514 1084
imp 7515 89
all 7516
imp 7517 89
+ 1076 112
= 7519 1038
= 169 6504
imp 7521 89
all 7522
imp 7523 89
imp 7524 297
all 7525
all 7526
* 6211 5
s 7528
= 1046 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 446
= 17 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
imp 7542 89
imp 7527 7543
imp 7544 89
imp 7545 89
imp 258 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
= 637 7402
imp 7555 89
all 7556
imp 7557 89
+ 7407 127
= 17 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
imp 7566 89
imp 7400 7567
imp 7568 89
imp 7569 89
imp 258 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 6708
imp 7579 89
imp 7580 89
imp 7554 7581
imp 7582 89
imp 7583 89
imp 7520 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7518 7598
imp 7599 89
imp 7513 7600
imp 7601 89
+ 1036 597
= 7603 1179
= 1046 7206
imp 7605 89
all 7606
imp 7607 89
+ 7211 446
= 17 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
imp 7616 89
imp 7204 7617
imp 7618 89
imp 7619 89
imp 258 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 5494 6167
imp 4019 7629
imp 7628 7630
imp 7604 7631
imp 7602 7632
all 7633
all 7634
= 6747 1084
imp 7636 89
all 7637
imp 7638 89
= 1036 0
imp 7639 7640
+ 1084 1
= 7642 1047
imp 7643 89
all 7644
imp 7645 89
+ 1038 112
= 7647 3960
= 169 6642
imp 7649 89
all 7650
imp 7651 89
imp 7652 297
all 7653
all 7654
* 6353 5
s 7656
= 1046 7657
imp 7658 89
all 7659
imp 7660 89
* 1 7657
+ 7662 446
= 17 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7661 7668
imp 7669 89
imp 7670 89
imp 7655 7671
imp 7672 89
imp 7673 89
imp 258 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
= 637 7529
imp 7683 89
all 7684
imp 7685 89
+ 7534 127
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 89
imp 7527 7695
imp 7696 89
imp 7697 89
imp 258 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
* 59 1076
= 7707 17
imp 7708 89
imp 1146 7709
imp 7710 89
imp 7711 89
imp 7706 7712
imp 7713 89
imp 7714 89
imp 7682 7715
imp 7716 89
imp 7717 89
imp 7648 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7646 7732
imp 7733 89
imp 7641 7734
imp 7735 89
imp 1146 6272
imp 7231 7737
imp 7197 7738
imp 7163 7739
imp 7736 7740
all 7741
all 7742
all 7743
+ 3882 1
= 7745 1047
imp 7746 89
all 7747
imp 7748 89
imp 7749 1028
+ 1047 1
= 7751 1076
imp 7752 89
all 7753
imp 7754 89
+ 3960 112
= 7756 4170
= 169 6754
imp 7758 89
all 7759
imp 7760 89
imp 7761 297
all 7762
all 7763
* 6505 5
s 7765
= 1046 7766
imp 7767 89
all 7768
imp 7769 89
* 1 7766
+ 7771 446
= 17 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7770 7777
imp 7778 89
imp 7779 89
imp 7764 7780
imp 7781 89
imp 7782 89
imp 258 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
= 637 7657
imp 7792 89
all 7793
imp 7794 89
+ 7662 127
= 17 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
imp 7803 89
imp 7655 7804
imp 7805 89
imp 7806 89
imp 258 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 1152
imp 7816 89
imp 7817 89
imp 7791 7818
imp 7819 89
imp 7820 89
imp 7757 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7755 7835
imp 7836 89
imp 7750 7837
imp 7838 89
imp 7325 1252
imp 7301 7840
imp 7267 7841
imp 7839 7842
all 7843
all 7844
all 7845
all 7846
+ 4093 1
= 7848 590
imp 7849 89
all 7850
imp 7851 89
imp 7852 1028
= 1030 1038
imp 7854 89
all 7855
imp 7856 89
= 1035 6210
= 169 6858
imp 7859 89
all 7860
imp 7861 89
imp 7862 297
all 7863
all 7864
* 6643 5
s 7866
= 1046 7867
imp 7868 89
all 7869
imp 7870 89
* 1 7867
+ 7872 446
= 17 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7871 7878
imp 7879 89
imp 7880 89
imp 7865 7881
imp 7882 89
imp 7883 89
imp 258 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 1155
imp 7893 89
imp 7894 89
imp 7858 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7857 7909
imp 7910 89
imp 7853 7911
imp 7912 89
= 1177 1076
imp 7427 1253
imp 7914 7915
imp 7913 7916
all 7917
all 7918
all 7919
all 7920
all 7921
spec 1262 765 2667
spec 7922 597 7923
spec 7847 590 7924
spec 7744 127 7925
spec 7635 112 7926
spec 7508 17 7927
spec 7381 5 7928
mp 7255 7929 2667
mp 7152 7930 2667
mp 7034 7931 2667
mp 1348 7932 2667
mp 1699 7933 2667
refl 5552
law 7935
subst 7151 5551 112 7934 7936
subst 5556 5557 5553 7149 7937
* 5 5648
* 17 5578
* 5 7940
+ 7939 7941
= 1 5555
* 5793 7939
+ 51 798
* 112 597
* 17 7946
* 7945 7947
= 7948 1
* 51 7939
* 765 7939
+ 7950 7951
* 51 7947
* 798 7947
+ 7953 7954
= 7955 1
+ 7939 7951
+ 7947 7954
+ 7947 1
= 7958 7959
= 7954 1
* 765 5648
* 5 7962
* 798 7946
* 17 7964
= 7965 70
= 7964 1
* 17 5863
* 798 597
* 112 7969
= 7970 335
* 798 1
* 1 798
= 7972 7973
spec 66 765 2667
spec 7974 590 7975
refl 7968
law 7977
subst 7971 5863 5578 7976 7978
* 5697 590
* 112 798
* 7981 1
* 112 7972
= 7982 7983
spec 5616 765 5617
spec 7984 590 7985
* 5704 590
* 798 112
* 7988 597
* 1 597
= 7989 7990
spec 7974 17 7975
refl 7987
law 7993
subst 7991 5704 5697 7992 7994
= 1 7989
* 7988 1
* 798 335
= 7997 7998
* 1036 5
* 8000 1
* 1036 59
= 8001 8002
all 8003
spec 86 765 2667
spec 8004 17 8005
spec 7999 590 8006
subst 7996 7987 7962 8007 7994
subst 7967 7987 7980 7995 8008
subst 7967 7980 7968 7986 8009
subst 7967 7968 7940 7979 8010
refl 7963
law 8012
subst 7966 7962 7940 8011 8013
* 1606 5648
* 17 798
* 8016 1
* 17 7972
= 8017 8018
spec 5655 765 5656
spec 8019 5648 8020
* 765 5
* 8022 5648
* 798 17
* 8024 7946
* 1 7946
= 8025 8026
spec 7974 5 7975
refl 8023
law 8029
subst 8027 8022 1606 8028 8030
= 1 8025
* 8024 1
* 798 70
= 8033 8034
spec 8004 5 8005
spec 8035 5648 8036
subst 8032 8023 7951 8037 8030
subst 7961 8023 8015 8031 8038
subst 7961 8015 7963 8021 8039
subst 7961 7963 7941 8014 8040
refl 7957
law 8042
subst 7960 7951 7941 8041 8043
+ 1 7954
= 7955 8045
spec 56 7939 2667
refl 7952
law 8048
subst 8046 7950 7939 8047 8049
subst 7956 7957 7942 8044 8050
* 7945 1
+ 55 7972
= 8052 8053
spec 4740 765 4741
spec 8054 7939 8055
subst 7949 7952 7942 8051 8056
* 5793 5551
* 7945 5554
= 8059 8052
= 5554 1
* 5576 590
spec 5892 590 5893
= 5554 7990
refl 5551
law 8065
subst 8064 69 5576 5784 8066
subst 8061 8062 7939 8063 8067
refl 8058
law 8069
subst 8060 5551 7939 8068 8070
* 1 5554
= 5555 8072
= 1187 1
+ 1 798
= 7261 8075
spec 15 765 2667
spec 8076 51 8077
= 1 2381
= 2381 1
= 2819 193
add0 765
law 8082
refl 5815
law 8084
subst 8081 3045 765 8083 8085
addS 765 0
law 8087
subst 8080 5815 1222 8086 8088
refl 2263
law 8090
subst 8079 2263 1222 8089 8091
subst 8074 2263 5793 8078 8092
subst 8073 1222 5793 8093 7936
subst 5556 8058 7944 8071 8094
subst 5556 7944 7942 8057 8095
subst 7943 5552 7942 8096 7936
* 5579 5576
* 597 798
+ 597 8099
* 8100 5580
= 8101 1
* 590 5576
* 5578 5576
+ 8103 8104
* 597 5580
* 8099 5580
+ 8106 8107
= 8108 1
+ 7939 8104
+ 7947 8107
= 8111 7959
= 8107 1
* 5 5697
* 590 8114
* 17 7981
* 597 8116
= 8117 1
* 590 5697
* 5 8119
* 597 7981
* 17 8121
= 8122 70
= 8121 1
* 5648 765
* 7946 1
* 112 4684
= 8126 8127
spec 5616 590 5617
spec 8128 765 8129
* 5660 765
* 597 112
* 8132 798
= 8133 7973
= 4684 7990
spec 66 590 2667
spec 8135 17 8136
refl 8131
law 8138
subst 8134 5660 5648 8137 8139
= 1 8133
* 8132 1
* 597 335
= 8142 8143
* 8022 1
* 765 59
= 8145 8146
all 8147
spec 86 590 2667
spec 8148 17 8149
spec 8144 765 8150
subst 8141 8131 8119 8151 8139
subst 8124 8131 8125 8140 8152
subst 8124 8125 7940 8130 8153
refl 8120
law 8155
subst 8123 8119 7940 8154 8156
* 1543 5697
* 17 4684
= 4892 8159
spec 5655 590 5656
spec 8160 5697 8161
* 3611 5697
* 5684 7981
* 1 7981
= 8164 8165
spec 8135 5 8136
refl 8163
law 8168
subst 8166 3611 1543 8167 8169
= 1 8164
* 5684 1
* 597 70
= 8172 8173
spec 8148 5 8149
spec 8174 5697 8175
subst 8171 8163 8115 8176 8169
subst 8118 8163 8158 8170 8177
subst 8118 8158 8120 8162 8178
subst 8118 8120 7941 8157 8179
* 765 5576
* 590 8181
* 798 5580
* 597 8183
= 8184 4684
= 8183 1
* 5 5704
* 17 7988
= 8188 70
refl 8187
law 8190
subst 8189 5704 5697 7992 8191
* 1606 17
spec 8019 17 8020
* 8022 17
* 8024 112
= 8196 1636
refl 8195
law 8198
subst 8197 8022 1606 8028 8199
= 1 8196
spec 8035 17 8036
subst 8201 8195 8181 8202 8199
subst 8186 8195 8193 8200 8203
subst 8186 8193 8187 8194 8204
subst 8186 8187 8114 8192 8205
refl 8182
law 8207
subst 8185 8181 8114 8206 8208
* 8099 1
* 597 7972
= 8210 8211
spec 8148 765 8149
spec 8212 5576 8213
subst 8113 8182 8115 8209 8214
subst 8113 8115 7941 8180 8215
refl 8110
law 8217
subst 8112 8104 7941 8216 8218
+ 1 8107
= 8108 8220
= 8106 1
* 5 5660
* 17 8132
= 8224 70
refl 8223
law 8226
subst 8225 5660 5648 8137 8227
* 1543 17
spec 8160 17 8161
* 3611 17
* 5684 112
= 8232 1636
refl 8231
law 8234
subst 8233 3611 1543 8167 8235
= 1 8232
spec 8174 17 8175
subst 8237 8231 8103 8238 8235
subst 8222 8231 8229 8236 8239
subst 8222 8229 8223 8230 8240
subst 8222 8223 7939 8228 8241
refl 8105
law 8243
subst 8221 8103 7939 8242 8244
subst 8109 8110 7942 8219 8245
* 8100 1
+ 4684 8210
= 8247 8248
+ 765 5
* 8250 1
+ 5689 59
= 8251 8252
all 8253
spec 80 590 2667
spec 8254 5578 8255
spec 8249 5576 8256
subst 8102 8105 7942 8246 8257
* 5579 69
* 8100 430
= 8260 8247
refl 8259
law 8262
subst 8261 69 5576 5784 8263
= 5549 5788
= 5530 1
* 5793 590
* 7945 597
= 8268 1
* 51 590
+ 8270 5863
* 51 597
+ 8272 7969
= 8273 1
+ 590 5863
+ 597 7969
= 8276 3953
refl 8275
law 8278
subst 8277 5863 5578 7976 8279
+ 1 7969
= 8273 8281
spec 56 590 2667
refl 8271
law 8284
subst 8282 8270 590 8283 8285
subst 8274 8275 5579 8280 8286
spec 8054 590 8055
subst 8269 8271 5579 8287 8288
= 5530 7990
refl 5524
law 8291
subst 8290 1222 5793 8093 8292
subst 8266 8267 5579 8289 8293
* 5524 69
refl 8295
law 8296
subst 8265 5524 5579 8294 8297
subst 5550 8259 8098 8264 8298
subst 5550 8098 7942 8258 8299
subst 5550 7942 5552 8097 8300
subst 5550 5552 5553 7938 8301
subst 5548 69 193 2667 8302
mp 5529 5545 8303
mp 5526 2667 8304
intro 8305
gen 8306
mp 5453 5523 8307
intro 8308
dne 8309
mp 5450 2667 8310
intro 8311
gen 8312
mp 5446 5447 8313
intro 8314
dne 8315
mp 5444 2667 8316
intro 8317
gen 8318
mp 5437 5438 8319
intro 8320
dne 8321
mp 5441 2667 8322
intro 8323
gen 8324
mp 5437 5438 8325
intro 8326
dne 8327
mp 5424 2667 8328
intro 8329
gen 8330
mp 1310 5421 8331
intro 8332
dne 8333
mp 2185 2667 8334
intro 8335
= 646 5423
imp 1738 191
imp 1804 1272
imp 8339 89
imp 8340 89
imp 1780 8341
imp 8342 89
imp 8343 89
imp 1745 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 1743 8358
imp 8359 89
imp 8338 8360
imp 8361 89
imp 8362 191
imp 1738 8363
= 3589 17
imp 8365 89
all 8366
imp 8367 89
imp 8368 191
= 25 590
imp 8370 89
all 8371
imp 8372 89
= 1177 798
= 1046 1087
imp 8375 89
all 8376
imp 8377 89
+ 1092 446
= 17 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8378 8384
imp 8385 89
imp 8386 89
imp 1083 8387
imp 8388 89
imp 8389 89
imp 258 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 1275
imp 8399 89
imp 8400 89
imp 8374 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8373 8415
imp 8416 89
imp 8369 8417
imp 8418 89
imp 8419 191
imp 8368 8420
all 8421
spec 1300 112 2667
spec 8422 17 8423
spec 8364 5 8424
mp 1305 8425 2667
mp 1402 8426 2667
subst 2907 5 0 8427 3233
* 636 0
* 1 380
= 8429 8430
imp 1904 191
imp 1941 1877
imp 8433 89
imp 8434 89
imp 1906 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 642 8449
imp 8450 89
imp 8432 8451
imp 8452 89
imp 8453 191
imp 1904 8454
+ 3284 1
= 8456 17
imp 8457 89
all 8458
imp 8459 89
imp 8460 191
= 25 848
imp 8462 89
all 8463
imp 8464 89
= 1177 1187
= 1046 3892
imp 8467 89
all 8468
imp 8469 89
+ 3897 446
= 17 8471
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 8470 8476
imp 8477 89
imp 8478 89
imp 3889 8479
imp 8480 89
imp 8481 89
imp 258 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 1275
imp 8491 89
imp 8492 89
imp 8466 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8465 8507
imp 8508 89
imp 8461 8509
imp 8510 89
imp 8511 191
imp 8460 8512
all 8513
spec 1300 380 2667
spec 8514 168 8515
spec 8455 1 8516
= 1900 6
imp 8518 89
all 8519
imp 8520 89
imp 5412 8521
spec 175 380 2667
spec 8522 17 8523
mp 1305 8524 2667
mp 2082 8517 8525
mp 2182 8526 2667
subst 3239 1 0 8527 3260
= 8429 1
* 0 168
* 0 380
= 1 8531
= 8531 1
+ 51 17
* 0 8534
spec 49 8534 2667
= 8531 48
= 380 1
+ 1 112
= 113 8539
spec 15 17 2667
spec 8540 51 8541
= 1 3347
= 3347 1
s 3224
= 2797 193
add0 17
law 8547
refl 8545
law 8549
subst 8546 3224 17 8548 8550
addS 17 0
law 8552
subst 8544 8545 168 8551 8553
refl 3255
law 8555
subst 8543 3255 168 8554 8556
subst 8538 3255 8534 8542 8557
refl 8530
law 8559
subst 8537 168 8534 8558 8560
subst 8533 8535 0 8536 8561
subst 8532 8530 0 8562 8560
+ 51 112
* 8564 0
mul0 8564
law 8566
* 1 0
= 8429 8568
= 636 1
+ 1 127
= 128 8571
spec 15 112 2667
spec 8572 51 8573
= 1 3269
= 3269 1
= 2931 193
add0 112
law 8578
refl 2797
law 8580
subst 8577 2796 112 8579 8581
addS 112 0
law 8583
subst 8576 2797 380 8582 8584
refl 3347
law 8586
subst 8575 3347 380 8585 8587
subst 8570 3347 8564 8574 8588
* 380 0
refl 8590
law 8591
subst 8569 380 8564 8589 8592
subst 8529 8565 0 8567 8593
subst 8529 0 8530 8563 8594
subst 8431 0 1 8528 8595
subst 8337 0 5 8428 8596
mp 2185 2667 8597
intro 8598
mp 5408 8336 8599
intro 8600
dne 8601
intro 8602
intro 8603
gen 8604
gen 8605
gen 8606
gen 8607
mp 2191 5407 8608
intro 8609
+ 5422 1
= 8611 148
imp 8612 89
all 8613
imp 8614 89
= 2149 5422
imp 8616 89
all 8617
imp 8618 89
* 446 112
s 8620
+ 8621 1
= 8622 5439
imp 8623 89
all 8624
imp 8625 89
+ 5439 1
= 8627 5
imp 8628 89
all 8629
imp 8630 89
= 8622 5
imp 8632 89
all 8633
imp 8634 89
imp 8631 8635
imp 8626 8636
* 590 127
s 8638
+ 8639 1
= 8640 17
imp 8641 89
all 8642
imp 8643 89
= 8640 5
imp 8645 89
all 8646
imp 8647 89
imp 108 8648
imp 8644 8649
all 8650
s 148
spec 125 8652 2667
spec 8651 2183 8653
spec 8637 70 8654
+ 146 51
+ 8656 1
= 8657 5422
imp 8658 89
all 8659
imp 8660 89
= 2149 8656
imp 8662 89
all 8663
imp 8664 89
+ 8620 51
= 8622 8666
imp 8667 89
all 8668
imp 8669 89
+ 8666 1
= 8671 5
imp 8672 89
all 8673
imp 8674 89
imp 8675 8635
imp 8670 8676
+ 148 51
spec 8651 8678 8653
spec 8677 2183 8679
= 8652 8678
= 2148 1
imp 8682 8635
spec 110 8652 2667
spec 8683 8678 8684
* 5 112
+ 51 8686
= 1 8656
= 8656 1
+ 8686 51
* 17 127
+ 8691 1
+ 1 8691
= 8692 8693
spec 15 8686 2667
spec 8694 51 8695
+ 1 51
= 8656 8697
= 4992 4811
spec 66 112 2667
spec 8699 5 8700
refl 8678
law 8702
subst 8698 148 8686 8701 8703
subst 8689 8690 8687 8696 8704
subst 8688 8678 8687 8705 8703
s 8686
+ 8691 51
= 1 8708
= 8708 1
+ 8686 0
s 8711
+ 8691 0
s 8713
= 8714 193
add0 8686
law 8716
refl 8712
law 8718
subst 8715 8711 8686 8717 8719
addS 8686 0
law 8721
subst 8710 8712 8707 8720 8722
refl 8690
law 8724
subst 8709 8690 8707 8723 8725
= 2148 193
refl 8652
law 8728
subst 8727 148 8686 8701 8729
subst 8682 8707 8690 8726 8730
subst 8682 8690 8687 8696 8731
subst 8682 8687 8678 8706 8732
mp 8681 8685 8733
mp 8665 8680 8734
+ 146 17
+ 8736 1
= 8737 5422
imp 8738 89
all 8739
imp 8740 89
= 8657 8736
imp 8742 89
all 8743
imp 8744 89
+ 8620 112
= 8671 8746
imp 8747 89
all 8748
imp 8749 89
+ 8746 1
= 8751 5
imp 8752 89
all 8753
imp 8754 89
imp 8755 8675
imp 8750 8756
+ 8638 51
+ 8758 1
= 8759 17
imp 8760 89
all 8761
imp 8762 89
= 8759 5
imp 8764 89
all 8765
imp 8766 89
imp 108 8767
imp 8763 8768
all 8769
+ 148 5
spec 125 8678 2667
spec 8770 8771 8772
spec 8757 2183 8773
= 147 146
imp 8775 89
all 8776
imp 8777 89
+ 8620 1
= 8779 8620
imp 8780 89
all 8781
imp 8782 89
+ 8620 5
= 8671 8784
imp 8785 89
all 8786
imp 8787 89
imp 326 8788
imp 8783 8789
+ 8638 1
= 8791 8638
imp 8792 89
all 8793
imp 8794 89
+ 8638 17
+ 8796 1
+ 8638 5
= 8797 8798
imp 8799 89
all 8800
imp 8801 89
imp 108 8802
imp 8795 8803
all 8804
+ 5861 1
= 8806 112
imp 8807 89
all 8808
imp 8809 89
+ 5861 17
+ 8811 1
= 8812 135
imp 8813 89
all 8814
imp 8815 89
imp 108 8816
imp 8810 8817
all 8818
all 8819
spec 144 148 2667
spec 8820 148 8821
spec 8805 51 8822
spec 8790 5 8823
spec 92 148 2667
mp 8778 8824 8825
mp 322 8826 2667
mp 8745 8774 8827
= 8771 2183
= 8736 1
imp 8830 8755
spec 110 8771 2667
spec 8831 2183 8832
+ 5 8686
= 1 5422
= 5422 1
* 8564 5
* 4408 17
= 8838 1
+ 244 148
+ 5985 146
= 8841 1
+ 5 148
+ 17 146
= 8844 25
refl 8843
law 8846
subst 8845 148 8686 8701 8847
+ 1 146
= 8841 8849
spec 56 5 2667
refl 8840
law 8852
subst 8850 244 5 8851 8853
subst 8842 8843 8834 8848 8854
* 4408 1
+ 55 4992
= 8856 8857
spec 4740 112 4741
spec 8858 5 8859
subst 8839 8840 8834 8855 8860
= 5422 5979
refl 2183
law 8863
subst 8862 380 8564 8589 8864
subst 8836 8837 8834 8861 8865
subst 8835 2183 8834 8866 8864
+ 8686 5
spec 8694 5 8695
= 8736 42
refl 8771
law 8871
subst 8870 148 8686 8701 8872
subst 8830 8868 8834 8869 8873
subst 8830 8834 2183 8867 8874
mp 8829 8833 8875
mp 8741 8828 8876
mp 8661 8735 8877
mp 8619 8655 8878
= 8627 5248
imp 8880 89
all 8881
imp 8882 89
imp 121 8883
imp 1738 8884
= 3589 446
imp 8886 89
all 8887
imp 8888 89
* 848 17
+ 8890 1
= 8891 3594
imp 8892 89
all 8893
imp 8894 89
imp 108 8895
imp 8889 8896
all 8897
= 1023 112
imp 8899 89
all 8900
imp 8901 89
+ 5560 1
= 8903 148
imp 8904 89
all 8905
imp 8906 89
imp 108 8907
imp 8902 8908
all 8909
all 8910
spec 157 380 2667
spec 8911 17 8912
spec 8898 5 8913
spec 8885 1 8914
mp 1305 8915 2667
mp 108 8916 2667
mp 8615 8879 8917
intro 8918
intro 8919
intro 8920
gen 8921
gen 8922
gen 8923
gen 8924
mp 2160 8610 8925
intro 8926
s 380
+ 8928 1
= 8929 17
imp 8930 89
all 8931
imp 8932 89
imp 8933 191
= 25 380
imp 8935 89
all 8936
imp 8937 89
= 1177 848
= 1046 2028
imp 8940 89
all 8941
imp 8942 89
+ 2033 446
= 17 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8943 8949
imp 8950 89
imp 8951 89
imp 2025 8952
imp 8953 89
imp 8954 89
imp 258 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 1275
imp 8964 89
imp 8965 89
imp 8939 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8938 8980
imp 8981 89
imp 8934 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
all 8987
imp 2146 8988
all 8989
imp 322 191
= 25 0
imp 8992 89
all 8993
imp 8994 89
= 1177 0
= 1046 245
imp 8997 89
all 8998
imp 8999 89
+ 250 446
= 17 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 9000 9006
imp 9007 89
imp 9008 89
imp 300 9009
imp 9010 89
imp 9011 89
imp 258 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 1275
imp 9021 89
imp 9022 89
imp 8996 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 8995 9037
imp 9038 89
imp 8991 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
all 9044
ind 2146
imp 326 1648
imp 216 89
all 9048
imp 9049 89
= 1650 0
imp 9020 1708
imp 9052 89
imp 9053 89
imp 9051 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9050 9068
imp 9069 89
imp 9047 9070
imp 9071 89
spec 9042 0 2667
imp 326 9072
spec 1731 0 2667
spec 9074 1 9075
imp 5459 326
imp 97 9077
spec 210 0 2667
spec 9078 1 9079
spec 97 1 2667
mp 97 9080 9081
refl 0
law 9083
subst 191 0 1 2667 9084
mp 191 2667 9085
intro 9086
mp 5459 9082 9087
mp 326 9076 9088
mp 9072 9073 9089
intro 9090
mp 9044 2667 9091
intro 9092
imp 326 1450
imp 9020 1985
imp 9095 89
imp 9096 89
imp 9051 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9050 9111
imp 9112 89
imp 9094 9113
imp 9114 89
spec 9042 51 2667
subst 3239 1 0 2667 3260
spec 1541 0 2667
subst 9115 0 1 9117 9118
mp 9115 9116 9119
intro 9120
mp 9044 2667 9121
intro 9122
mp 192 9093 9123
intro 9124
dne 9125
gen 9126
mp 9045 9046 9127
spec 198 1 2667
mp 192 9129 2667
= 2078 112
imp 9131 89
all 9132
imp 9133 89
imp 9134 191
= 113 636
imp 9136 89
all 9137
imp 9138 89
= 1312 1022
imp 2112 1406
imp 9141 89
imp 9142 89
imp 9140 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9139 9157
imp 9158 89
imp 9135 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
= 637 17
imp 9165 89
all 9166
imp 9167 89
imp 9168 191
= 25 127
imp 9170 89
all 9171
imp 9172 89
= 1177 597
imp 1348 1275
imp 9175 89
imp 9176 89
imp 9174 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9173 9191
imp 9192 89
imp 9169 9193
imp 9194 89
imp 9195 89
all 9196
= 1046 17
imp 9198 89
all 9199
imp 9200 89
imp 9201 191
= 25 446
imp 9203 89
all 9204
imp 9205 89
= 1177 765
imp 1780 1275
imp 9208 89
imp 9209 89
imp 9207 9210
imp 9211 89
imp 9212 89
all 9213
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
imp 9206 9224
imp 9225 89
imp 9202 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
spec 9231 1 2667
= 1900 127
imp 9233 89
all 9234
imp 9235 89
imp 9236 191
= 128 638
imp 9238 89
all 9239
imp 9240 89
= 1744 1222
imp 1941 8341
imp 9243 89
imp 9244 89
imp 9242 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9241 9259
imp 9260 89
imp 9237 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
= 1046 380
imp 9267 89
all 9268
imp 9269 89
imp 9270 191
= 740 446
imp 9272 89
all 9273
imp 9274 89
= 2017 765
imp 1780 2056
imp 9277 89
imp 9278 89
imp 9276 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9275 9293
imp 9294 89
imp 9271 9295
imp 9296 89
imp 9297 89
all 9298
imp 8419 89
all 9300
imp 9301 89
spec 9302 6 2667
= 8456 446
imp 9304 89
all 9305
imp 9306 89
imp 9307 191
= 2422 848
imp 9309 89
all 9310
imp 9311 89
= 2427 1187
imp 8490 3355
imp 9314 89
imp 9315 89
imp 9313 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9312 9330
imp 9331 89
imp 9308 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9236 216
imp 1804 1948
imp 9339 89
imp 9340 89
imp 1941 9341
imp 9342 89
imp 9343 89
imp 9242 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9241 9358
imp 9359 89
imp 9338 9360
imp 9361 89
spec 9335 8 2667
= 8456 5
imp 9364 89
all 9365
imp 9366 89
= 18 0
imp 9367 9368
= 8 848
imp 9370 89
all 9371
imp 9372 89
= 1650 1187
* 59 2414
= 9375 17
imp 9376 89
imp 1146 9377
imp 9378 89
imp 9379 89
imp 1699 9380
imp 9381 89
imp 9382 89
imp 8490 9383
imp 9384 89
imp 9385 89
imp 9374 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9373 9400
imp 9401 89
imp 9369 9402
imp 9403 89
= 1 127
refl 112
law 9406
subst 9405 112 168 2667 9407
= 1046 112
imp 9409 89
all 9410
imp 9411 89
imp 9412 1306
= 113 446
imp 9414 89
all 9415
imp 9416 89
= 1312 765
imp 1780 1381
imp 9419 89
imp 9420 89
imp 9418 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9417 9435
imp 9436 89
imp 9413 9437
imp 9438 89
= 3589 127
imp 9440 89
all 9441
imp 9442 89
imp 9443 2306
= 128 590
imp 9445 89
all 9446
imp 9447 89
= 1744 798
imp 8398 2359
imp 9450 89
imp 9451 89
imp 9449 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9448 9466
imp 9467 89
imp 9444 9468
imp 9469 89
= 3589 636
imp 9471 89
all 9472
imp 9473 89
imp 9474 191
= 637 590
imp 9476 89
all 9477
imp 9478 89
= 1838 798
imp 8398 1877
imp 9481 89
imp 9482 89
imp 9480 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9479 9497
imp 9498 89
imp 9475 9499
imp 9500 89
= 8456 636
imp 9502 89
all 9503
imp 9504 89
imp 9505 8992
= 637 848
imp 9507 89
all 9508
imp 9509 89
= 1838 1187
+ 590 127
* 59 9512
= 9513 17
imp 9514 89
imp 1146 9515
imp 9516 89
imp 9517 89
imp 1874 9518
imp 9519 89
imp 9520 89
imp 8490 9521
imp 9522 89
imp 9523 89
imp 9511 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9510 9538
imp 9539 89
imp 9506 9540
imp 9541 89
imp 9501 9542
imp 9470 9543
= 1023 446
imp 9545 89
all 9546
imp 9547 89
imp 9548 1306
= 2422 597
imp 9550 89
all 9551
imp 9552 89
= 2427 1036
imp 1075 2492
imp 9555 89
imp 9556 89
imp 9554 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9553 9571
imp 9572 89
imp 9549 9573
imp 9574 89
= 1023 638
imp 9576 89
all 9577
imp 9578 89
imp 9579 191
= 1046 597
imp 9581 89
all 9582
imp 9583 89
= 3706 1036
imp 3768 1272
imp 9586 89
imp 9587 89
imp 1075 9588
imp 9589 89
imp 9590 89
imp 9585 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9584 9605
imp 9606 89
imp 9580 9607
imp 9608 89
s 1022
+ 9610 1
= 9611 638
imp 9612 89
all 9613
imp 9614 89
imp 9615 216
= 1046 1022
imp 9617 89
all 9618
imp 9619 89
= 3706 1321
= 1046 4103
imp 9622 89
all 9623
imp 9624 89
+ 4108 446
= 17 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9625 9631
imp 9632 89
imp 9633 89
imp 4100 9634
imp 9635 89
imp 9636 89
imp 258 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 3768 1948
imp 9646 89
imp 9647 89
imp 9645 9648
imp 9649 89
imp 9650 89
imp 9621 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9620 9665
imp 9666 89
imp 9616 9667
imp 9668 89
imp 9609 9669
imp 9575 9670
all 9671
= 6087 112
imp 9673 89
all 9674
imp 9675 89
imp 9676 1306
= 113 765
imp 9678 89
all 9679
imp 9680 89
= 1312 1179
imp 7628 1381
imp 9683 89
imp 9684 89
imp 9682 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9681 9699
imp 9700 89
imp 9677 9701
imp 9702 89
= 6087 380
imp 9704 89
all 9705
imp 9706 89
imp 9707 191
= 740 765
imp 9709 89
all 9710
imp 9711 89
= 2017 1179
imp 7628 2056
imp 9714 89
imp 9715 89
imp 9713 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9712 9730
imp 9731 89
imp 9708 9732
imp 9733 89
s 1222
+ 9735 1
= 9736 380
imp 9737 89
all 9738
imp 9739 89
imp 9740 216
= 740 1222
imp 9742 89
all 9743
imp 9744 89
= 2017 1753
imp 6620 2115
imp 9747 89
imp 9748 89
imp 9746 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9745 9763
imp 9764 89
imp 9741 9765
imp 9766 89
imp 9734 9767
imp 9703 9768
all 9769
all 9770
spec 2141 127 2667
spec 9771 17 9772
spec 9672 5 9773
spec 9544 1 9774
mp 9439 9775 2667
mp 9297 9776 2667
subst 9404 168 112 9408 9777
mp 9362 9363 9778
intro 9779
mp 9337 2667 9780
intro 9781
gen 9782
mp 9299 9303 9783
intro 9784
dne 9785
mp 9266 2667 9786
intro 9787
gen 9788
mp 9197 9232 9789
intro 9790
dne 9791
mp 9164 2667 9792
intro 9793
gen 9794
mp 196 9130 9795
intro 9796
dne 9797
mp 8987 2667 9798
intro 9799
+ 281 1
= 9801 5
imp 9802 89
all 9803
imp 9804 89
imp 9805 1450
= 8 168
imp 9807 89
all 9808
imp 9809 89
= 1650 638
= 169 1321
imp 9812 89
all 9813
imp 9814 89
imp 9815 297
all 9816
all 9817
* 9735 5
s 9819
= 1046 9820
imp 9821 89
all 9822
imp 9823 89
* 1 9820
+ 9825 446
= 17 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9824 9831
imp 9832 89
imp 9833 89
imp 9818 9834
imp 9835 89
imp 9836 89
imp 258 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 1985
imp 9846 89
imp 9847 89
imp 9811 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9810 9862
imp 9863 89
imp 9806 9864
imp 9865 89
spec 8985 51 2667
= 8929 5
imp 9868 89
all 9869
imp 9870 89
imp 9871 1450
= 8 380
imp 9873 89
all 9874
imp 9875 89
= 1650 848
imp 8963 1985
imp 9878 89
imp 9879 89
imp 9877 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9876 9894
imp 9895 89
imp 9872 9896
imp 9897 89
spec 1541 6 2667
subst 9898 0 1 9117 9899
mp 9866 9867 9900
intro 9901
mp 8987 2667 9902
intro 9903
mp 192 9800 9904
intro 9905
dne 9906
gen 9907
intro 9908
gen 9909
mp 8990 9128 9910
mp 2147 8927 9911
intro 9912
= 112 17
imp 9914 89
= 17 112
imp 9916 89
= 112 1
imp 9918 89
= 637 5
imp 9920 89
all 9921
imp 9922 89
imp 9919 9923
imp 710 9924
spec 210 17 2667
spec 9925 112 9926
mp 1311 9927 5421
subst 5360 17 112 2667 5362
mp 9914 2667 9929
intro 9930
mp 9917 9928 9931
imp 1904 9368
imp 1874 9380
imp 9934 89
imp 9935 89
imp 1941 9936
imp 9937 89
imp 9938 89
imp 1906 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 642 9953
imp 9954 89
imp 9933 9955
imp 9956 89
imp 1832 1306
imp 1874 1378
imp 9959 89
imp 9960 89
imp 1780 9961
imp 9962 89
imp 9963 89
imp 1839 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 1837 9978
imp 9979 89
imp 9958 9980
imp 9981 89
imp 1738 2306
imp 1780 2359
imp 9984 89
imp 9985 89
imp 1745 9986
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
imp 1743 10000
imp 10001 89
imp 9983 10002
imp 10003 89
+ 636 5
= 10005 446
imp 8889 3700
= 2422 590
imp 10008 89
all 10009
imp 10010 89
= 2427 798
imp 2489 3774
imp 10013 89
imp 10014 89
imp 8398 10015
imp 10016 89
imp 10017 89
imp 10012 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10011 10032
imp 10033 89
imp 10007 10034
imp 10035 89
= 3589 638
imp 10037 89
all 10038
imp 10039 89
imp 10040 191
= 1046 590
imp 10042 89
all 10043
imp 10044 89
= 3706 798
imp 8398 9588
imp 10047 89
imp 10048 89
imp 10046 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10045 10063
imp 10064 89
imp 10041 10065
imp 10066 89
= 8456 638
imp 10068 89
all 10069
imp 10070 89
= 113 0
imp 10071 10072
= 1046 848
imp 10074 89
all 10075
imp 10076 89
= 3706 1187
* 59 6934
= 10079 17
imp 10080 89
imp 1146 10081
imp 10082 89
imp 10083 89
imp 3768 10084
imp 10085 89
imp 10086 89
imp 8490 10087
imp 10088 89
imp 10089 89
imp 10078 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10077 10104
imp 10105 89
imp 10073 10106
imp 10107 89
imp 10067 10108
imp 10036 10109
imp 10006 10110
+ 638 17
= 10112 590
imp 1027 1306
imp 1075 3811
imp 10115 89
imp 10116 89
imp 1037 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 1034 10131
imp 10132 89
imp 10114 10133
imp 10134 89
= 1023 848
imp 10136 89
all 10137
imp 10138 89
imp 10139 191
= 3589 597
imp 10141 89
all 10142
imp 10143 89
= 3844 1036
imp 1075 3920
imp 10146 89
imp 10147 89
imp 10145 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10144 10162
imp 10163 89
imp 10140 10164
imp 10165 89
= 9611 848
imp 10167 89
all 10168
imp 10169 89
imp 10170 216
= 3589 1022
imp 10172 89
all 10173
imp 10174 89
= 3844 1321
imp 3917 1948
imp 10177 89
imp 10178 89
imp 9645 10179
imp 10180 89
imp 10181 89
imp 10176 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10175 10196
imp 10197 89
imp 10171 10198
imp 10199 89
imp 10166 10200
imp 10135 10201
imp 10113 10202
all 10203
+ 848 17
= 10205 597
= 6087 597
imp 10207 89
all 10208
imp 10209 89
imp 10210 1306
= 3953 765
imp 10212 89
all 10213
imp 10214 89
= 3958 1179
imp 7628 4022
imp 10217 89
imp 10218 89
imp 10216 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10215 10233
imp 10234 89
imp 10211 10235
imp 10236 89
= 6087 1022
imp 10238 89
all 10239
imp 10240 89
imp 10241 191
= 1023 765
imp 10243 89
all 10244
imp 10245 89
= 4055 1179
imp 7628 4131
imp 10248 89
imp 10249 89
imp 10247 10250
imp 10251 89
imp 10252 89
all 10253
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
imp 10246 10264
imp 10265 89
imp 10242 10266
imp 10267 89
= 9736 1022
imp 10269 89
all 10270
imp 10271 89
imp 10272 216
= 1023 1222
imp 10274 89
all 10275
imp 10276 89
= 4055 1753
imp 4128 1948
imp 10279 89
imp 10280 89
imp 6620 10281
imp 10282 89
imp 10283 89
imp 10278 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10277 10298
imp 10299 89
imp 10273 10300
imp 10301 89
imp 10268 10302
imp 10237 10303
imp 10206 10304
all 10305
all 10306
= 1733 765
= 6203 127
imp 10309 89
all 10310
imp 10311 89
imp 10312 1306
= 128 798
imp 10314 89
all 10315
imp 10316 89
= 1744 1084
imp 7197 1807
imp 10319 89
imp 10320 89
imp 10318 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10317 10335
imp 10336 89
imp 10313 10337
imp 10338 89
= 6203 636
imp 10340 89
all 10341
imp 10342 89
imp 10343 191
= 637 798
imp 10345 89
all 10346
imp 10347 89
= 1838 1084
imp 7197 1877
imp 10350 89
imp 10351 89
imp 10349 10352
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
imp 10348 10366
imp 10367 89
imp 10344 10368
imp 10369 89
= 6080 636
imp 10371 89
all 10372
imp 10373 89
imp 10374 216
= 637 1187
imp 10376 89
all 10377
imp 10378 89
= 1838 1085
imp 6129 1951
imp 10381 89
imp 10382 89
imp 10380 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10379 10397
imp 10398 89
imp 10375 10399
imp 10400 89
imp 10370 10401
imp 10339 10402
imp 10308 10403
all 10404
all 10405
all 10406
spec 1979 127 2667
spec 10407 112 10408
spec 10307 1 10409
spec 10204 17 10410
spec 10111 5 10411
mp 2013 10412 2667
mp 10004 10413 2667
mp 9982 10414 2667
mp 9957 2667 10415
intro 10416
gen 10417
mp 2015 9932 10418
intro 10419
dne 10420
mp 2136 2667 10421
intro 10422
= 1 18
= 13 51
= 740 112
imp 10426 89
all 10427
imp 10428 89
imp 10429 1450
= 113 112
imp 10431 89
all 10432
imp 10433 89
= 1312 590
imp 1372 1517
imp 10436 89
imp 10437 89
imp 1214 10438
imp 10439 89
imp 10440 89
imp 10435 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10434 10455
imp 10456 89
imp 10430 10457
imp 10458 89
imp 10429 1306
imp 1214 1381
imp 10461 89
imp 10462 89
imp 10435 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10434 10477
imp 10478 89
imp 10460 10479
imp 10480 89
= 637 127
imp 10482 89
all 10483
imp 10484 89
imp 10485 2306
= 128 127
imp 10487 89
all 10488
imp 10489 89
= 1744 597
imp 1348 2359
imp 10492 89
imp 10493 89
imp 10491 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10490 10508
imp 10509 89
imp 10486 10510
imp 10511 89
imp 10485 191
imp 1348 8341
imp 10514 89
imp 10515 89
imp 10491 10516
imp 10517 89
imp 10518 89
all 10519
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
imp 10490 10530
imp 10531 89
imp 10513 10532
imp 10533 89
imp 10534 3030
imp 10512 10535
= 1046 446
imp 10537 89
all 10538
imp 10539 89
imp 10540 1306
= 2422 446
imp 10542 89
all 10543
imp 10544 89
= 2427 765
imp 1780 2492
imp 10547 89
imp 10548 89
imp 10546 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10545 10563
imp 10564 89
imp 10541 10565
imp 10566 89
imp 10540 191
imp 1780 3355
imp 10569 89
imp 10570 89
imp 10546 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10545 10585
imp 10586 89
imp 10568 10587
imp 10588 89
imp 10589 104
imp 10567 10590
all 10591
= 3589 112
imp 10593 89
all 10594
imp 10595 89
imp 10596 1306
= 113 590
imp 10598 89
all 10599
imp 10600 89
= 1312 798
imp 8398 1381
imp 10603 89
imp 10604 89
imp 10602 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10601 10619
imp 10620 89
imp 10597 10621
imp 10622 89
imp 10596 191
imp 8398 1406
imp 10625 89
imp 10626 89
imp 10602 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10601 10641
imp 10642 89
imp 10624 10643
imp 10644 89
imp 10645 104
imp 10623 10646
all 10647
all 10648
spec 1432 17 2667
spec 10649 17 10650
spec 10592 5 10651
spec 10536 51 10652
= 7 127
imp 10654 89
all 10655
imp 10656 89
imp 10657 2306
= 1744 127
imp 1487 2359
imp 10660 89
imp 10661 89
imp 10659 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 710 10676
imp 10677 89
imp 10658 10678
imp 10679 89
subst 10680 112 17 2667 2667
mp 10481 10653 10681
spec 2006 17 2667
mp 10459 10682 10683
subst 2907 5 51 10684 3233
= 313 51
imp 1898 191
imp 1832 10687
spec 8422 168 8423
spec 10688 1 10689
= 7 636
imp 10691 89
all 10692
imp 10693 89
subst 9405 112 17 2667 9407
spec 92 168 2667
subst 10694 17 112 10695 10696
mp 2011 10690 10697
mp 2077 10698 2667
subst 3239 1 0 10699 3260
add0 51
law 10701
subst 10686 0 1 10700 10702
subst 10425 51 5 10685 10703
refl 8
law 10705
subst 10424 8 51 10704 10706
imp 10694 1450
= 1838 127
imp 1874 1517
imp 10710 89
imp 10711 89
imp 1487 10712
imp 10713 89
imp 10714 89
imp 10709 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 9923 10729
imp 10730 89
imp 10708 10731
imp 10732 89
= 380 193
refl 168
law 10735
subst 10734 17 112 10695 10736
spec 2006 168 2667
subst 10733 168 380 10737 10738
subst 8453 51 8 10707 10739
mp 2136 2667 10740
intro 10741
mp 9915 10423 10742
intro 10743
dne 10744
mp 2136 2667 10745
intro 10746
= 13 0
= 2 0
= 113 380
imp 10750 89
all 10751
imp 10752 89
imp 710 5412
imp 1738 10754
imp 108 3593
imp 8368 10756
all 10757
spec 125 380 2667
spec 10758 17 10759
spec 10755 168 10760
mp 1305 10761 2667
spec 102 17 2667
mp 10753 10762 10763
mp 2011 10690 10764
mp 2077 10765 2667
subst 3239 1 0 10766 3260
add0 0
law 10768
subst 10749 0 1 10767 10769
subst 10748 0 5 8428 10770
subst 10424 8 0 10771 10706
= 1900 5
imp 10773 89
all 10774
imp 10775 89
imp 10776 1648
= 8 638
imp 10778 89
all 10779
imp 10780 89
= 1650 1222
imp 1941 1708
imp 10783 89
imp 10784 89
imp 10782 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10781 10799
imp 10800 89
imp 10777 10801
imp 10802 89
imp 10776 10803
spec 1731 380 2667
spec 10804 168 10805
mp 2082 10806 8525
subst 8453 0 8 10772 10807
mp 2136 2667 10808
intro 10809
mp 5408 10747 10810
intro 10811
dne 10812
intro 10813
intro 10814
gen 10815
gen 10816
gen 10817
gen 10818
mp 2142 9913 10819
intro 10820
spec 892 1 2667
= 169 17
imp 10823 89
all 10824
imp 10825 89
imp 10826 1450
= 25 17
imp 10828 89
all 10829
imp 10830 89
= 1177 446
imp 1249 1517
imp 10833 89
imp 10834 89
imp 1675 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10831 10852
imp 10853 89
imp 10827 10854
imp 10855 89
* 52 51
= 10857 1
+ 5 0
= 10859 5
= 3224 17
= 1512 5
imp 10862 10459
imp 917 10863
imp 1016 10864
imp 1016 10865
imp 10861 10866
= 2796 112
= 1046 1121
imp 10869 89
all 10870
imp 10871 89
+ 1126 446
= 17 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10872 10878
imp 10879 89
imp 10880 89
imp 1119 10881
imp 10882 89
imp 10883 89
imp 258 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
= 637 1121
imp 10893 89
all 10894
imp 10895 89
+ 1126 127
= 17 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10896 10902
imp 10903 89
imp 10904 89
imp 1119 10905
imp 10906 89
imp 10907 89
imp 258 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10485 1450
imp 1804 1517
imp 10918 89
imp 10919 89
imp 1348 10920
imp 10921 89
imp 10922 89
imp 10491 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10490 10937
imp 10938 89
imp 10917 10939
imp 10940 89
imp 1513 10941
imp 917 10942
imp 10916 10943
imp 10892 10944
imp 10868 10945
all 10946
= 2930 127
imp 10540 1450
imp 2489 1517
imp 10950 89
imp 10951 89
imp 1780 10952
imp 10953 89
imp 10954 89
imp 10546 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10545 10969
imp 10970 89
imp 10949 10971
imp 10972 89
imp 1513 10973
imp 917 10974
imp 1699 10975
imp 1487 10976
imp 10948 10977
all 10978
all 10979
= 3589 590
imp 10981 89
all 10982
imp 10983 89
imp 10984 1450
= 1030 590
imp 10986 89
all 10987
imp 10988 89
= 1035 798
imp 1112 1517
imp 10991 89
imp 10992 89
imp 8398 10993
imp 10994 89
imp 10995 89
imp 10990 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 10989 11010
imp 11011 89
imp 10985 11012
imp 11013 89
imp 1513 11014
imp 1146 11015
imp 1249 11016
imp 1675 11017
imp 10832 11018
all 11019
all 11020
all 11021
= 1023 597
imp 11023 89
all 11024
imp 11025 89
imp 11026 1028
= 3953 597
imp 11028 89
all 11029
imp 11030 89
= 3958 1036
imp 4019 1152
imp 11033 89
imp 11034 89
imp 1075 11035
imp 11036 89
imp 11037 89
imp 11032 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11031 11052
imp 11053 89
imp 11027 11054
imp 11055 89
imp 1251 11056
imp 1146 11057
imp 1372 11058
imp 1214 11059
imp 10435 11060
all 11061
all 11062
all 11063
all 11064
= 6087 590
imp 11066 89
all 11067
imp 11068 89
imp 11069 1028
= 1030 765
imp 11071 89
all 11072
imp 11073 89
= 1035 1179
imp 7628 1155
imp 11076 89
imp 11077 89
imp 11075 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11074 11092
imp 11093 89
imp 11070 11094
imp 11095 89
imp 1251 11096
imp 1146 11097
imp 1249 11098
imp 1348 11099
imp 9174 11100
all 11101
all 11102
all 11103
all 11104
all 11105
spec 1444 5 2667
spec 11106 5 11107
spec 11065 51 11108
spec 11022 0 11109
spec 10980 1 11110
spec 10947 1 11111
spec 10867 51 11112
add0 5
law 11114
mp 10860 11113 11115
mp 847 11116 2667
mp 847 11117 2667
mp 312 11118 2667
* 4908 51
= 11120 1
= 11120 52
refl 10857
law 11123
subst 11122 52 1 4912 11124
subst 11121 52 1 4912 11125
mp 10858 11119 11126
mp 10856 2667 11127
intro 11128
gen 11129
mp 891 10822 11130
intro 11131
dne 11132
gen 11133
mp 2007 10821 11134
intro 11135
imp 10071 9368
imp 3768 9380
imp 11138 89
imp 11139 89
imp 8490 11140
imp 11141 89
imp 11142 89
imp 10078 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 10077 11157
imp 11158 89
imp 11137 11159
imp 11160 89
+ 112 17
= 11162 0
imp 10170 11163
* 59 2203
= 11165 17
imp 11166 89
imp 1146 11167
imp 11168 89
imp 11169 89
imp 3917 11170
imp 11171 89
imp 11172 89
imp 9645 11173
imp 11174 89
imp 11175 89
imp 10176 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 10175 11190
imp 11191 89
imp 11164 11192
imp 11193 89
imp 10272 9051
* 59 2312
= 11196 17
imp 11197 89
imp 1146 11198
imp 11199 89
imp 11200 89
imp 4128 11201
imp 11202 89
imp 11203 89
imp 6620 11204
imp 11205 89
imp 11206 89
imp 10278 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 10277 11221
imp 11222 89
imp 11195 11223
imp 11224 89
* 638 1
* 1120 11226
* 11227 1650
= 11228 5560
s 5557
+ 11230 1
= 11231 9820
imp 11232 89
all 11233
imp 11234 89
+ 9825 5557
= 17 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 11235 11241
imp 11242 89
imp 11243 89
imp 9818 11244
imp 11245 89
imp 11246 89
imp 258 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
s 5558
+ 11256 1
= 11257 2028
imp 11258 89
all 11259
imp 11260 89
+ 2033 5558
= 17 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11261 11267
imp 11268 89
imp 11269 89
imp 2025 11270
imp 11271 89
imp 11272 89
imp 258 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
+ 848 638
= 11282 1022
+ 1022 848
= 11284 1222
= 740 2028
imp 11286 89
all 11287
imp 11288 89
+ 2033 112
= 17 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11289 11295
imp 11296 89
imp 11297 89
imp 2025 11298
imp 11299 89
imp 11300 89
imp 258 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
* 5560 1
* 11310 1942
= 11311 5557
= 1942 0
imp 6084 11313
* 59 2428
= 11315 17
imp 11316 89
imp 1146 11317
imp 11318 89
imp 11319 89
imp 6165 11320
imp 11321 89
imp 11322 89
imp 6129 11323
imp 11324 89
imp 11325 89
imp 6093 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 6091 11340
imp 11341 89
imp 11314 11342
imp 11343 89
imp 11312 11344
imp 11309 11345
imp 6050 11346
imp 6077 11347
imp 11285 11348
+ 1222 1022
= 11350 1187
= 740 1849
imp 11352 89
all 11353
imp 11354 89
+ 1854 112
= 17 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11363 89
imp 1846 11364
imp 11365 89
imp 11366 89
imp 258 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
= 9375 5558
= 2414 0
imp 6200 11377
* 59 2213
= 11379 17
imp 11380 89
imp 1146 11381
imp 11382 89
imp 11383 89
imp 6270 11384
imp 11385 89
imp 11386 89
imp 6246 11387
imp 11388 89
imp 11389 89
imp 6209 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 6207 11404
imp 11405 89
imp 11378 11406
imp 11407 89
imp 11376 11408
imp 11375 11409
imp 3768 11410
imp 6329 11411
imp 11351 11412
all 11413
+ 1187 1222
= 11415 1321
= 740 1916
imp 11417 89
all 11418
imp 11419 89
+ 1921 112
= 17 11421
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11420 11426
imp 11427 89
imp 11428 89
imp 1913 11429
imp 11430 89
imp 11431 89
imp 258 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
= 2203 0
imp 6342 11441
* 59 2322
= 11443 17
imp 11444 89
imp 1146 11445
imp 11446 89
imp 11447 89
imp 6412 11448
imp 11449 89
imp 11450 89
imp 6388 11451
imp 11452 89
imp 11453 89
imp 6351 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 6349 11468
imp 11469 89
imp 11442 11470
imp 11471 89
imp 11166 11472
imp 11440 11473
imp 3917 11474
imp 9645 11475
imp 11416 11476
all 11477
all 11478
= 2312 0
imp 6494 11480
* 59 2205
= 11482 17
imp 11483 89
imp 1146 11484
imp 11485 89
imp 11486 89
imp 6564 11487
imp 11488 89
imp 11489 89
imp 6540 11490
imp 11491 89
imp 11492 89
imp 6503 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 6501 11507
imp 11508 89
imp 11481 11509
imp 11510 89
imp 11197 11511
imp 1146 11512
imp 4128 11513
imp 6620 11514
imp 10278 11515
all 11516
all 11517
all 11518
imp 6632 1028
imp 6702 1152
imp 11521 89
imp 11522 89
imp 6678 11523
imp 11524 89
imp 11525 89
imp 6641 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 6639 11540
imp 11541 89
imp 11520 11542
imp 11543 89
imp 1251 11544
imp 1146 11545
imp 6165 11546
imp 6129 11547
imp 6093 11548
all 11549
all 11550
all 11551
all 11552
= 1177 1048
= 6741 590
imp 11555 89
all 11556
imp 11557 89
imp 11558 1028
= 1030 3882
imp 11560 89
all 11561
imp 11562 89
= 1035 6094
imp 6790 1155
imp 11565 89
imp 11566 89
imp 11564 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11563 11581
imp 11582 89
imp 11559 11583
imp 11584 89
imp 1251 11585
imp 1146 11586
imp 1249 11587
imp 6246 11588
imp 11554 11589
all 11590
all 11591
all 11592
all 11593
all 11594
spec 1444 1022 2667
spec 11595 848 11596
spec 11553 1650 11597
spec 11519 638 11598
spec 11479 5560 11599
spec 11414 1120 11600
spec 11349 11226 11601
= 11284 1
+ 848 446
s 11604
+ 1022 590
s 11606
= 11607 193
refl 11605
law 11609
subst 11608 11604 597 2667 11610
+ 51 4760
= 1 11607
= 11607 1
+ 4760 51
+ 590 597
+ 51 11616
+ 11617 51
= 11618 1
+ 51 4346
+ 11616 51
+ 51 11621
= 11622 313
= 11621 1
+ 446 4629
spec 4420 590 4426
+ 590 2871
= 11627 1030
+ 1 597
= 3953 11629
spec 15 590 2667
spec 11630 51 11631
refl 4361
law 11633
subst 11628 3336 4629 11632 11634
+ 11616 1
+ 590 3953
= 11636 11637
+ 5770 1
= 11639 4421
all 11640
spec 23 446 2667
spec 11641 590 11642
spec 11638 51 11643
subst 11624 4361 11625 11635 11644
subst 11624 11625 4760 11626 11645
refl 11620
law 11647
subst 11623 4346 4760 11646 11648
+ 11617 1
+ 51 11636
= 11650 11651
spec 4639 4345 4640
spec 11652 51 11653
subst 11619 11620 11612 11649 11654
s 4760
= 1 11618
+ 4760 0
s 11658
+ 11617 0
s 11660
= 11661 193
add0 4760
law 11663
refl 11659
law 11665
subst 11662 11658 4760 11664 11666
addS 4760 0
law 11668
subst 11619 11659 11656 11667 11669
refl 11615
law 11671
subst 11657 11615 11656 11670 11672
= 11606 1
+ 4629 446
+ 5791 590
= 11676 1
+ 51 2203
= 11678 313
spec 11630 446 11631
refl 4413
law 11681
subst 11679 2414 4345 11680 11682
+ 5791 1
+ 51 3953
= 11684 11685
spec 4639 590 4640
spec 11686 446 11687
subst 11677 4413 4760 11683 11688
= 11606 4363
= 1022 1
= 1 2871
= 2871 1
= 5814 193
add0 590
law 11695
refl 3129
law 11697
subst 11694 2808 590 11696 11698
addS 590 0
law 11700
subst 11693 3129 848 11699 11701
refl 3336
law 11703
subst 11692 3336 848 11702 11704
subst 11691 3336 4629 11632 11705
refl 11604
law 11707
subst 11690 848 4629 11706 11708
subst 11674 11675 4760 11689 11709
subst 11608 11604 4760 11710 11610
subst 11614 11656 11615 11673 11711
subst 11614 11615 11612 11655 11712
subst 11613 11605 11612 11713 11610
+ 4629 4348
+ 5791 4629
= 11716 1
+ 51 4410
+ 597 4629
+ 51 11719
= 11720 313
= 11719 1
+ 597 313
= 11723 11685
+ 765 8
+ 5 5807
= 11725 11726
all 11727
spec 34 590 2667
spec 11728 51 11729
spec 11724 446 11730
subst 11722 4413 4760 11683 11731
refl 11718
law 11733
subst 11721 4410 4760 11732 11734
spec 11686 4348 11687
subst 11717 11718 11612 11735 11736
+ 4629 638
+ 5791 848
= 11739 11684
= 848 1
= 1 3336
= 3336 1
= 3129 193
add0 446
law 11745
refl 3034
law 11747
subst 11744 3033 446 11746 11748
addS 446 0
law 11750
subst 11743 3034 638 11749 11751
refl 3312
law 11753
subst 11742 3312 638 11752 11754
subst 11741 3312 4348 4366 11755
refl 11738
law 11757
subst 11740 638 4348 11756 11758
+ 1 848
= 11284 11760
refl 11282
law 11762
subst 11761 848 4629 11706 11763
subst 11603 11738 11715 11759 11764
subst 11603 11715 11612 11737 11765
subst 11603 11612 11605 11714 11766
subst 11603 11605 1022 11611 11767
mp 11283 11602 11768
mp 6050 11769 7145
* 1321 112
s 11771
+ 11772 1
= 11773 1849
imp 11774 89
all 11775
imp 11776 89
+ 1854 11771
= 17 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 11777 11783
imp 11784 89
imp 11785 89
imp 1846 11786
imp 11787 89
imp 11788 89
imp 258 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 5494 11797
spec 888 590 2667
spec 11798 5 11799
mp 1372 11800 2667
mp 11281 11770 11801
* 1187 112
s 11803
+ 11804 1
= 11805 2028
imp 11806 89
all 11807
imp 11808 89
+ 2033 11803
= 17 11810
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 11809 11815
imp 11816 89
imp 11817 89
imp 2025 11818
imp 11819 89
imp 11820 89
imp 258 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 6482 11829
spec 888 446 2667
spec 11830 1 11831
mp 5435 11832 2667
mp 11255 11802 11833
* 5560 1120
* 11835 1942
= 11836 1
* 5 11226
* 11838 127
* 848 11839
* 1120 1
* 11841 112
* 638 11842
+ 11840 11843
* 17 1120
* 11845 446
* 1022 11846
* 5561 127
* 848 11848
+ 11847 11849
= 11850 1
* 638 17
+ 8890 11852
* 1022 112
* 848 112
+ 11854 11855
* 193 112
= 11856 11857
= 1 765
= 1 11606
subst 11860 11604 597 2667 11708
refl 597
law 11862
subst 11859 597 11604 11861 11863
= 11856 1
+ 5566 5648
+ 17 11866
+ 17 11867
* 11605 17
* 11607 112
= 1 11870
= 11870 1
* 11612 17
+ 51 11617
* 11874 112
= 11875 1
* 4760 17
+ 5985 11877
* 11617 112
+ 5987 11879
= 11880 1
+ 17 11877
+ 112 11879
= 11883 113
= 11879 1
* 4345 17
+ 5985 11886
* 11616 112
+ 5987 11888
= 11889 1
+ 17 11886
+ 112 11888
= 11892 113
= 11888 1
+ 5620 5660
+ 5622 8132
= 11896 1
+ 5566 5660
+ 5591 8132
+ 5591 1
= 11899 11900
refl 11898
law 11902
subst 11901 5660 5648 8137 11903
+ 1 8132
= 11896 11905
refl 11895
law 11907
subst 11906 5620 5566 5626 11908
subst 11897 11898 11866 11904 11909
* 11616 1
+ 4664 4684
= 11911 11912
spec 5774 590 5775
spec 11913 17 11914
subst 11894 11895 11866 11910 11915
refl 11891
law 11917
subst 11893 11886 11866 11916 11918
+ 1 11888
= 11889 11920
refl 11887
law 11922
subst 11921 5985 17 5998 11923
subst 11890 11891 11867 11919 11924
* 11617 1
+ 55 11911
= 11926 11927
spec 4740 4345 4741
spec 11928 17 11929
subst 11885 11887 11867 11925 11930
refl 11882
law 11932
subst 11884 11877 11867 11931 11933
+ 1 11879
= 11880 11935
refl 11878
law 11937
subst 11936 5985 17 5998 11938
subst 11881 11882 11868 11934 11939
* 11874 1
+ 55 11926
= 11941 11942
spec 4740 4760 4741
spec 11943 17 11944
subst 11876 11878 11868 11940 11945
= 11870 1636
refl 11869
law 11948
subst 11947 11605 11612 11713 11949
subst 11872 11873 11868 11946 11950
subst 11871 11869 11868 11951 11949
+ 17 5648
+ 17 5566
+ 11953 11954
+ 112 7946
+ 112 5591
+ 11956 11957
= 11958 1
+ 5648 11954
+ 17 11960
+ 7946 11957
+ 112 11962
= 11963 113
= 11962 1
+ 5648 5566
+ 17 11966
+ 7946 5591
+ 112 11968
= 11969 113
+ 7946 1
+ 1 7946
= 11971 11972
spec 15 5648 2667
spec 11973 5566 11974
refl 11967
law 11976
subst 11970 11966 11866 11975 11977
+ 7946 113
+ 112 11971
= 11979 11980
* 127 765
+ 11982 8
+ 11982 1
+ 5 11984
= 11983 11985
all 11986
spec 34 5648 2667
spec 11987 17 11988
spec 11981 5566 11989
subst 11965 11967 11867 11978 11990
refl 11961
law 11992
subst 11964 11960 11867 11991 11993
+ 11956 1
= 11995 11980
+ 5970 1
+ 127 8
= 11997 11998
all 11999
spec 23 17 2667
spec 12000 5648 12001
spec 11996 11954 12002
subst 11959 11961 11868 11994 12003
+ 11953 11852
+ 11956 11855
= 12006 11995
= 11855 1
* 4348 17
* 4629 112
= 12010 1
+ 5985 5620
+ 5987 5622
= 12013 1
+ 17 5620
+ 112 5622
= 12016 113
refl 12015
law 12018
subst 12017 5620 5566 5626 12019
+ 1 5622
= 12013 12021
refl 12012
law 12023
subst 12022 5985 17 5998 12024
subst 12014 12015 11954 12020 12025
spec 4736 17 4742
subst 12011 12012 11954 12026 12027
= 11855 1636
refl 11852
law 12030
subst 12029 638 4348 11756 12031
subst 12008 12009 11954 12028 12032
refl 12005
law 12034
subst 12007 11852 11954 12033 12035
+ 1 11855
= 11856 12037
= 11854 1
* 4629 17
* 5791 112
= 12041 1
+ 5985 5660
+ 5987 8132
= 12044 1
+ 17 5660
+ 112 8132
= 12047 113
refl 12046
law 12049
subst 12048 5660 5648 8137 12050
= 12044 11905
refl 12043
law 12053
subst 12052 5985 17 5998 12054
subst 12045 12046 11953 12051 12055
* 5791 1
+ 55 4684
= 12057 12058
spec 4740 590 4741
spec 12059 17 12060
subst 12042 12043 11953 12056 12061
= 11854 1636
refl 8890
law 12064
subst 12063 848 4629 11706 12065
subst 12039 12040 11953 12062 12066
refl 11853
law 12068
subst 12038 8890 11953 12067 12069
subst 11865 12005 11955 12036 12070
subst 11865 11955 11868 12004 12071
subst 11865 11868 11869 11952 12072
subst 11858 11604 597 11864 12073
* 1022 1
+ 12075 11849
= 12076 11856
= 1 11846
= 4338 597
imp 10210 1028
imp 7628 11035
imp 12081 89
imp 12082 89
imp 10216 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 10215 12097
imp 12098 89
imp 12080 12099
imp 12100 89
imp 7156 6085
imp 7231 6171
imp 12103 89
imp 12104 89
imp 7197 12105
imp 12106 89
imp 12107 89
imp 7163 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 7161 12122
imp 12123 89
imp 12102 12124
imp 12125 89
= 2693 765
* 70 446
= 12128 112
imp 11309 12129
imp 1348 12130
imp 7034 12131
imp 12127 12132
imp 12126 12133
imp 7259 6201
imp 7325 6276
imp 12136 89
imp 12137 89
imp 7301 12138
imp 12139 89
imp 12140 89
imp 7267 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 7265 12155
imp 12156 89
imp 12135 12157
imp 12158 89
+ 765 1022
= 12160 798
= 2351 127
imp 11375 12162
imp 2489 12163
imp 7374 12164
imp 12161 12165
imp 12159 12166
all 12167
imp 7385 6343
imp 7451 6418
imp 12170 89
imp 12171 89
imp 7427 12172
imp 12173 89
imp 12174 89
imp 7393 12175
imp 12176 89
imp 12177 89
all 12178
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
imp 7391 12189
imp 12190 89
imp 12169 12191
imp 12192 89
+ 798 1222
= 12194 1036
imp 11440 3770
imp 1112 12196
imp 1075 12197
imp 12195 12198
imp 12193 12199
all 12200
all 12201
imp 7512 6495
imp 7578 6570
imp 12204 89
imp 12205 89
imp 7554 12206
imp 12207 89
imp 12208 89
imp 7520 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 7518 12223
imp 12224 89
imp 12203 12225
imp 12226 89
imp 1146 1148
imp 4019 12228
imp 7628 12229
imp 10216 12230
imp 12227 12231
all 12232
all 12233
all 12234
imp 7639 1028
imp 7706 1152
imp 12237 89
imp 12238 89
imp 7682 12239
imp 12240 89
imp 12241 89
imp 7648 12242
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
imp 7646 12256
imp 12257 89
imp 12236 12258
imp 12259 89
imp 7231 1252
imp 7197 12261
imp 7163 12262
imp 12260 12263
all 12264
all 12265
all 12266
all 12267
= 7745 590
imp 12269 89
all 12270
imp 12271 89
imp 12272 1028
= 1030 1076
imp 12274 89
all 12275
imp 12276 89
= 1035 4170
imp 7791 1155
imp 12279 89
imp 12280 89
imp 12278 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12277 12295
imp 12296 89
imp 12273 12297
imp 12298 89
= 1177 1047
imp 7301 1253
imp 12300 12301
imp 12299 12302
all 12303
all 12304
all 12305
all 12306
all 12307
spec 1262 597 2667
spec 12308 590 12309
spec 12268 127 12310
spec 12235 638 12311
spec 12202 17 12312
spec 12168 5 12313
spec 12134 11226 12314
mp 12101 12315 2667
= 2693 1
subst 11860 11604 4760 11710 11708
= 2693 3953
refl 4338
law 12320
subst 12319 638 4348 11756 12321
subst 12317 4410 4760 11732 12322
subst 12317 4760 11604 12318 12323
subst 12317 11604 597 2667 12324
mp 12079 12316 12325
mp 1348 12326 2667
mp 1372 12327 2667
mp 11255 12328 11833
refl 11839
law 12330
subst 12078 11839 17 12329 12331
* 848 1
+ 11854 12333
= 12334 11856
= 1 11848
= 11604 597
imp 10241 3700
imp 4128 3774
imp 12339 89
imp 12340 89
imp 7628 12341
imp 12342 89
imp 12343 89
imp 10247 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 10246 12358
imp 12359 89
imp 12338 12360
imp 12361 89
= 6203 1222
imp 12363 89
all 12364
imp 12365 89
imp 12366 1028
= 6087 798
imp 12368 89
all 12369
imp 12370 89
= 6092 1084
imp 6165 1152
imp 12373 89
imp 12374 89
imp 7197 12375
imp 12376 89
imp 12377 89
imp 12372 12378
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
imp 12371 12392
imp 12393 89
imp 12367 12394
imp 12395 89
= 11606 765
* 11310 127
= 12398 112
imp 6482 12399
imp 6050 12400
imp 7034 12401
imp 12397 12402
imp 12396 12403
= 6345 1187
imp 12405 89
all 12406
imp 12407 89
imp 12408 6085
= 6203 1036
imp 12410 89
all 12411
imp 12412 89
= 6208 1047
imp 6270 6171
imp 12415 89
imp 12416 89
imp 7301 12417
imp 12418 89
imp 12419 89
imp 12414 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12413 12434
imp 12435 89
imp 12409 12436
imp 12437 89
+ 1222 597
= 12439 798
= 1373 127
imp 5494 12441
imp 3768 12442
imp 7374 12443
imp 12440 12444
imp 12438 12445
all 12446
= 6497 1321
imp 12448 89
all 12449
imp 12450 89
imp 12451 6201
= 6345 1179
imp 12453 89
all 12454
imp 12455 89
= 6350 1076
imp 6412 6276
imp 12458 89
imp 12459 89
imp 7427 12460
imp 12461 89
imp 12462 89
imp 12457 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12456 12477
imp 12478 89
imp 12452 12479
imp 12480 89
+ 1187 765
= 12482 1036
imp 7114 2352
imp 3917 12484
imp 1075 12485
imp 12483 12486
imp 12481 12487
all 12488
all 12489
= 6635 1753
imp 12491 89
all 12492
imp 12493 89
imp 12494 6343
= 6497 1084
imp 12496 89
all 12497
imp 12498 89
= 6502 1038
imp 6564 6418
imp 12501 89
imp 12502 89
imp 7554 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12499 12520
imp 12521 89
imp 12495 12522
imp 12523 89
imp 1146 3770
imp 4128 12525
imp 7628 12526
imp 10247 12527
imp 12524 12528
all 12529
all 12530
all 12531
= 6747 1085
imp 12533 89
all 12534
imp 12535 89
imp 12536 1028
= 6635 1047
imp 12538 89
all 12539
imp 12540 89
= 6640 3960
imp 7682 11523
imp 12543 89
imp 12544 89
imp 12542 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12541 12559
imp 12560 89
imp 12537 12561
imp 12562 89
imp 6165 1252
imp 7197 12564
imp 12372 12565
imp 12563 12566
all 12567
all 12568
all 12569
all 12570
spec 12308 848 12309
spec 12571 112 12572
spec 12532 446 12573
spec 12490 17 12574
spec 12447 1120 12575
spec 12404 1 12576
mp 12362 12577 2667
mp 12337 12578 2667
mp 1348 12579 2667
mp 11281 12580 11801
mp 5435 12581 2667
refl 11842
law 12583
subst 12336 11842 17 12582 12584
subst 12335 17 11842 12585 12069
subst 12077 17 11839 12332 12586
subst 11851 11853 5560 12074 12587
* 1 8686
* 112 446
* 5 12590
* 1 12591
* 112 4761
* 5 12593
* 1 12594
* 5 5591
* 1 12596
* 5 127
* 1 12598
* 5 4622
* 1 12600
* 127 4761
* 5 12602
* 1 12603
* 127 590
* 5 12605
* 1 12606
+ 12604 12607
+ 12601 12608
+ 12599 12609
+ 12597 12610
+ 12595 12611
+ 12592 12612
+ 12589 12613
= 1 11850
+ 12595 12597
+ 12592 12616
+ 12589 12617
+ 12610 12618
* 17 4761
* 5 12620
* 446 5069
* 17 12622
* 5 12623
+ 12624 5570
+ 12621 12625
+ 5567 12626
* 5 8691
* 17 12605
* 5 12629
* 127 5069
* 17 12631
* 5 12632
* 127 597
* 17 12634
* 5 12635
+ 12633 12636
+ 12630 12637
+ 12628 12638
+ 12627 12639
= 12640 1
+ 12597 12609
+ 12595 12642
+ 12592 12643
+ 12589 12644
+ 12599 12645
+ 12636 12626
+ 12633 12647
+ 12630 12648
+ 12628 12649
+ 5567 12650
= 12651 1
+ 12599 12644
+ 12589 12653
+ 5567 12649
+ 12628 12655
+ 12628 1
= 12656 12657
= 12655 1
+ 12599 12643
+ 12592 12660
+ 5567 12648
+ 12630 12662
+ 12630 1
= 12663 12664
= 12662 1
+ 12599 12642
+ 12595 12667
+ 5567 12647
+ 12633 12669
+ 12633 1
= 12670 12671
+ 12636 1
+ 5567 12673
+ 5567 1
+ 12636 12675
= 12674 12676
+ 5592 8
+ 5 5594
= 12678 12679
all 12680
spec 34 12599 2667
spec 12681 12597 12682
spec 12677 12609 12683
refl 12668
law 12685
subst 12672 12667 12611 12684 12686
+ 5567 12671
+ 12633 12675
= 12688 12689
spec 12681 12595 12682
spec 12690 12642 12691
subst 12666 12668 12612 12687 12692
refl 12661
law 12694
subst 12665 12660 12612 12693 12695
+ 5567 12664
+ 12630 12675
= 12697 12698
spec 12681 12592 12682
spec 12699 12643 12700
subst 12659 12661 12613 12696 12701
refl 12654
law 12703
subst 12658 12653 12613 12702 12704
+ 5567 12657
+ 12628 12675
= 12706 12707
spec 12681 12589 12682
spec 12708 12644 12709
subst 12652 12654 12614 12705 12710
+ 12609 12618
+ 12599 12712
+ 12626 12639
+ 5567 12714
= 12715 12675
= 12714 1
+ 12597 12608
+ 12595 12718
+ 12592 12719
+ 12589 12720
+ 12601 12721
+ 12636 12625
+ 12633 12723
+ 12630 12724
+ 12628 12725
+ 12621 12726
= 12727 1
+ 12601 12720
+ 12589 12729
+ 12621 12725
+ 12628 12731
= 12732 12657
= 12731 1
+ 12601 12719
+ 12592 12735
+ 12621 12724
+ 12630 12737
= 12738 12664
= 12737 1
+ 12601 12718
+ 12595 12741
+ 12621 12723
+ 12633 12743
= 12744 12671
+ 12621 12673
+ 12621 1
+ 12636 12747
= 12746 12748
* 112 5069
* 17 12750
+ 12751 8
+ 12751 1
+ 5 12753
= 12752 12754
all 12755
spec 34 12601 2667
spec 12756 12597 12757
spec 12749 12608 12758
refl 12742
law 12760
subst 12745 12741 12642 12759 12761
+ 12621 12671
+ 12633 12747
= 12763 12764
spec 12756 12595 12757
spec 12765 12718 12766
subst 12740 12742 12643 12762 12767
refl 12736
law 12769
subst 12739 12735 12643 12768 12770
+ 12621 12664
+ 12630 12747
= 12772 12773
spec 12756 12592 12757
spec 12774 12719 12775
subst 12734 12736 12644 12771 12776
refl 12730
law 12778
subst 12733 12729 12644 12777 12779
+ 12621 12657
+ 12628 12747
= 12781 12782
spec 12756 12589 12757
spec 12783 12720 12784
subst 12728 12730 12645 12780 12785
+ 12608 12618
+ 12601 12787
+ 12625 12639
+ 12621 12789
= 12790 12747
= 12789 1
+ 12597 12607
+ 12595 12793
+ 12592 12794
+ 12589 12795
+ 12604 12796
+ 12636 5570
+ 12633 12798
+ 12630 12799
+ 12628 12800
+ 12624 12801
= 12802 1
+ 12604 12795
+ 12589 12804
+ 12624 12800
+ 12628 12806
= 12807 12657
= 12806 1
+ 12604 12794
+ 12592 12810
+ 12624 12799
+ 12630 12812
= 12813 12664
= 12812 1
+ 12604 12793
+ 12595 12816
+ 12624 12798
+ 12633 12818
= 12819 12671
+ 12624 12673
+ 12624 1
+ 12636 12822
= 12821 12823
* 597 765
* 590 12825
* 112 12826
* 17 12827
+ 12828 8
+ 12828 1
+ 5 12830
= 12829 12831
all 12832
spec 34 12604 2667
spec 12833 12597 12834
spec 12824 12607 12835
refl 12817
law 12837
subst 12820 12816 12718 12836 12838
+ 12624 12671
+ 12633 12822
= 12840 12841
spec 12833 12595 12834
spec 12842 12793 12843
subst 12815 12817 12719 12839 12844
refl 12811
law 12846
subst 12814 12810 12719 12845 12847
+ 12624 12664
+ 12630 12822
= 12849 12850
spec 12833 12592 12834
spec 12851 12794 12852
subst 12809 12811 12720 12848 12853
refl 12805
law 12855
subst 12808 12804 12720 12854 12856
+ 12624 12657
+ 12628 12822
= 12858 12859
spec 12833 12589 12834
spec 12860 12795 12861
subst 12803 12805 12721 12857 12862
+ 12607 12618
+ 12604 12864
+ 5570 12639
+ 12624 12866
= 12867 12822
= 12866 1
+ 12607 12617
+ 12589 12870
+ 5570 12638
+ 12628 12872
= 12873 12657
= 12872 1
+ 12607 12616
+ 12592 12876
+ 5570 12637
+ 12630 12878
= 12879 12664
= 12878 1
+ 12607 12597
+ 12595 12882
+ 5570 12636
+ 12633 12884
= 12885 12671
+ 5570 1
+ 1 5570
= 12887 12888
spec 15 12607 2667
spec 12889 12597 12890
refl 12883
law 12892
subst 12886 12882 12793 12891 12893
+ 5570 12671
+ 12633 12887
= 12895 12896
* 112 5578
* 17 12898
+ 12899 8
+ 12899 1
+ 5 12901
= 12900 12902
all 12903
spec 34 12607 2667
spec 12904 12595 12905
spec 12897 12597 12906
subst 12881 12883 12794 12894 12907
refl 12877
law 12909
subst 12880 12876 12794 12908 12910
+ 5570 12664
+ 12630 12887
= 12912 12913
spec 12904 12592 12905
spec 12914 12616 12915
subst 12875 12877 12795 12911 12916
refl 12871
law 12918
subst 12874 12870 12795 12917 12919
+ 5570 12657
+ 12628 12887
= 12921 12922
spec 12904 12589 12905
spec 12923 12617 12924
subst 12869 12871 12796 12920 12925
refl 12865
law 12927
subst 12868 12864 12796 12926 12928
+ 12625 1
+ 12624 12887
= 12930 12931
+ 12828 5
+ 12933 1
= 12934 12829
all 12935
spec 23 12604 2667
spec 12936 12607 12937
spec 12932 12618 12938
subst 12792 12865 12797 12929 12939
subst 12792 12797 12721 12863 12940
refl 12788
law 12942
subst 12791 12787 12721 12941 12943
+ 12626 1
+ 12621 12930
= 12945 12946
+ 12751 5
+ 12948 1
= 12949 12752
all 12950
spec 23 12601 2667
spec 12951 12608 12952
spec 12947 12618 12953
subst 12717 12788 12722 12944 12954
subst 12717 12722 12645 12786 12955
refl 12713
law 12957
subst 12716 12712 12645 12956 12958
+ 12627 1
+ 5567 12945
= 12960 12961
+ 5592 5
+ 12963 1
= 12964 12678
all 12965
spec 23 12599 2667
spec 12966 12609 12967
spec 12962 12618 12968
subst 12641 12713 12646 12959 12969
subst 12641 12646 12614 12711 12970
+ 12610 11843
+ 12627 11849
= 12973 12960
= 11849 1
+ 12589 12597
* 4348 12976
+ 12628 12636
* 4629 12978
= 12979 1
+ 12592 12595
+ 12976 12981
+ 12630 12633
+ 12978 12983
= 12984 1
+ 12597 12981
+ 12589 12986
+ 12636 12983
+ 12628 12988
= 12989 12657
= 12988 1
+ 12597 12595
+ 12592 12992
+ 12636 12633
+ 12630 12994
= 12995 12664
+ 1 12636
= 12673 12997
spec 15 12597 2667
spec 12998 12595 12999
refl 12993
law 13001
subst 12996 12992 12616 13000 13002
+ 12636 12664
+ 12630 12673
= 13004 13005
* 446 765
* 112 13007
* 17 13008
+ 13009 8
+ 13009 1
+ 5 13011
= 13010 13012
all 13013
spec 34 12597 2667
spec 13014 12592 13015
spec 13006 12595 13016
subst 12991 12993 12617 13003 13017
refl 12987
law 13019
subst 12990 12986 12617 13018 13020
+ 12978 1
+ 12628 12673
= 13022 13023
* 17 12590
+ 13025 5
+ 13026 1
+ 13025 8
= 13027 13028
all 13029
spec 23 12589 2667
spec 13030 12597 13031
spec 13024 12981 13032
subst 12985 12987 12618 13021 13033
* 51 12976
* 446 12976
+ 13035 13036
* 51 12978
* 590 12978
+ 13038 13039
= 13040 1
+ 12976 13036
+ 12978 13039
= 13043 13022
= 13039 1
* 446 12589
* 446 12597
+ 13046 13047
* 590 12628
* 590 12636
+ 13049 13050
= 13051 1
+ 12592 13047
+ 12630 13050
= 13054 12664
= 13050 1
* 446 12596
* 1 13057
* 590 12635
* 5 13059
= 13060 59
= 13059 1
* 446 5591
* 5 13063
* 590 12634
* 17 13065
= 13066 70
= 13065 1
* 12590 590
* 12605 1
* 127 4664
= 13070 13071
all 5038
spec 86 112 2667
spec 13073 446 13074
spec 13072 590 13075
* 8620 590
* 8638 597
= 13078 7990
spec 4666 112 4667
refl 13077
law 13081
subst 13079 8620 12590 13080 13082
= 1 13078
* 8638 1
* 590 4992
= 13085 13086
spec 5637 112 5638
spec 13087 590 13088
subst 13084 13077 13063 13089 13082
subst 13068 13077 13069 13083 13090
subst 13068 13069 12593 13076 13091
refl 13064
law 13093
subst 13067 13063 12593 13092 13094
* 4826 5591
spec 5651 5591 5657
* 3594 5591
* 5660 12634
* 1 12634
= 13099 13100
refl 13098
law 13102
subst 13101 3594 4826 5664 13103
= 1 13099
spec 5671 5591 5672
subst 13105 13098 13057 13106 13103
subst 13062 13098 13096 13104 13107
subst 13062 13096 13064 13097 13108
subst 13062 13064 12594 13095 13109
refl 13058
law 13111
subst 13061 13057 12594 13110 13112
* 4813 12596
spec 4871 12596 4873
* 4946 12596
* 3611 12635
* 1 12635
= 13117 13118
refl 13116
law 13120
subst 13119 4946 4813 4953 13121
= 1 13117
spec 5637 1 5638
spec 5041 12596 13124
subst 13123 13116 13047 13125 13121
subst 13056 13116 13114 13122 13126
subst 13056 13114 13058 13115 13127
subst 13056 13058 12595 13113 13128
refl 13053
law 13130
subst 13055 13047 12595 13129 13131
+ 1 13050
= 13051 13133
= 13049 1
* 446 8686
* 1 13136
* 590 8691
* 5 13138
= 13139 59
= 13138 1
* 5 8620
* 17 8638
= 13143 70
refl 13142
law 13145
subst 13144 8620 12590 13080 13146
* 4826 112
spec 5651 112 5657
* 3594 112
* 5660 127
= 13151 4811
refl 13150
law 13153
subst 13152 3594 4826 5664 13154
= 1 13151
spec 5671 112 5672
subst 13156 13150 13136 13157 13154
subst 13141 13150 13148 13155 13158
subst 13141 13148 13142 13149 13159
subst 13141 13142 12591 13147 13160
refl 13137
law 13162
subst 13140 13136 12591 13161 13163
* 4813 8686
spec 4871 8686 4873
* 4946 8686
* 3611 8691
* 1 8691
= 13168 13169
refl 13167
law 13171
subst 13170 4946 4813 4953 13172
= 1 13168
spec 5041 8686 13124
subst 13174 13167 13046 13175 13172
subst 13135 13167 13165 13173 13176
subst 13135 13165 13137 13166 13177
subst 13135 13137 12592 13164 13178
refl 13048
law 13180
subst 13134 13046 12592 13179 13181
subst 13052 13053 12981 13132 13182
* 590 12657
+ 13049 4664
= 13184 13185
spec 4687 12589 4688
spec 13186 12597 13187
subst 13045 13048 12981 13183 13188
refl 13042
law 13190
subst 13044 13036 12981 13189 13191
+ 1 13039
= 13040 13193
= 13038 1
* 51 12589
* 51 12597
+ 13196 13197
* 51 12628
* 51 12636
+ 13199 13200
= 13201 1
+ 12589 13197
+ 12628 13200
= 13204 12657
spec 56 12597 2667
refl 13203
law 13207
subst 13205 13197 12597 13206 13208
+ 1 13200
= 13201 13210
spec 56 12589 2667
refl 13198
law 13213
subst 13211 13196 12589 13212 13214
subst 13202 13203 12976 13209 13215
* 51 12657
+ 13199 55
= 13217 13218
spec 4725 12589 4726
spec 13219 12597 13220
subst 13195 13198 12976 13216 13221
refl 13037
law 13223
subst 13194 13035 12976 13222 13224
subst 13041 13042 12982 13192 13225
spec 4736 12976 4742
subst 12980 13037 12982 13226 13227
subst 12980 12982 12618 13034 13228
* 4348 11842
* 4629 11848
= 13231 4734
= 11848 1
* 1 1543
+ 64 13234
* 13235 112
* 5839 127
= 13237 1
* 64 112
* 13234 112
+ 13239 13240
* 5576 127
* 5597 127
+ 13242 13243
= 13244 1
+ 12589 13240
+ 12628 13243
= 13247 12657
= 13243 1
* 1543 112
* 1 13250
* 4889 127
* 5 13252
= 13253 59
= 13252 1
* 5 5622
* 597 127
* 17 13257
= 13258 70
spec 8135 112 8136
refl 13256
law 13261
subst 13259 5622 5591 13260 13262
spec 8160 112 8161
subst 13255 13256 12596 13263 13264
refl 13251
law 13266
subst 13254 13250 12596 13265 13267
* 5597 1
* 5 4892
= 13269 13270
spec 85 1543 4872
spec 13271 112 13272
subst 13249 13251 12597 13268 13273
refl 13246
law 13275
subst 13248 13240 12597 13274 13276
+ 1 13243
= 13244 13278
* 5576 1
* 5 70
= 13280 13281
spec 85 5 4872
spec 13282 112 13283
refl 13241
law 13285
subst 13279 13239 12589 13284 13286
subst 13245 13246 12976 13277 13287
* 5839 1
+ 13280 13269
= 13289 13290
+ 5580 5
* 13292 1
+ 5890 59
= 13293 13294
all 13295
spec 80 64 2667
spec 13296 13234 13297
spec 13291 112 13298
subst 13238 13241 12976 13288 13299
= 11848 4811
= 5561 1
= 5916 1
= 5920 1
+ 64 4869
+ 5576 1
= 5924 13306
= 4891 1
* 5 4665
= 5929 1
* 64 590
spec 13282 590 13283
= 5934 7990
= 70 5979
spec 66 5 2667
spec 13314 1 13315
refl 2351
law 13317
subst 13313 59 64 13316 13318
= 1 5934
spec 5655 1 5656
spec 84 590 13321
subst 13320 2351 13309 13322 13318
subst 13310 2351 13311 13319 13323
subst 13310 13311 13234 13312 13324
= 5949 70
spec 8135 1 8136
refl 4870
law 13328
subst 13326 4664 4665 13327 13329
spec 8160 1 8161
subst 13308 4870 13309 13330 13331
subst 13308 13309 13234 13325 13332
refl 13305
law 13334
subst 13307 4869 13234 13333 13335
+ 1 4891
= 5920 13337
refl 4928
law 13339
subst 13338 59 64 13316 13340
subst 13304 13305 13235 13336 13341
* 5915 1
+ 70 4892
= 13343 13344
* 135 1
+ 335 59
= 13346 13347
all 13348
spec 80 5 2667
spec 13349 1543 13350
spec 13345 1 13351
subst 13303 4928 13235 13342 13352
= 5561 64
= 5560 1
= 5982 1
= 5986 1
= 5990 25
refl 4951
law 13359
subst 13358 3611 1543 8167 13360
+ 1 5684
= 5986 13362
refl 4948
law 13364
subst 13363 244 5 8851 13365
subst 13357 4951 4821 13361 13366
spec 12059 5 12060
subst 13356 4948 4821 13367 13368
= 5560 5979
refl 1120
law 13371
subst 13370 848 4629 11706 13372
subst 13355 4944 4821 13369 13373
refl 11841
law 13375
subst 13354 1120 4821 13374 13376
subst 13302 4927 13235 13353 13377
subst 13301 11841 13235 13378 12584
subst 13233 13236 12976 13300 13379
refl 13230
law 13381
subst 13232 11842 12976 13380 13382
* 1 11848
= 11849 13384
refl 11843
law 13386
subst 13385 638 4348 11756 13387
subst 12975 13230 12977 13383 13388
subst 12975 12977 12618 13229 13389
refl 12972
law 13391
subst 12974 11843 12618 13390 13392
+ 1 11849
= 11850 13394
= 11847 1
+ 12599 12601
* 4629 13397
+ 5567 12621
* 5791 13399
= 13400 1
+ 13397 12608
+ 13399 1
+ 5567 12747
= 13403 13404
spec 12966 12601 12967
spec 13405 12608 13406
* 51 13397
* 590 13397
+ 13408 13409
* 51 13399
* 597 13399
+ 13411 13412
= 13413 1
+ 13397 13409
+ 13399 13412
= 13416 13403
= 13412 1
+ 12607 12604
spec 12889 12604 12890
* 590 12599
* 590 12601
+ 13421 13422
* 597 5567
* 597 12621
+ 13424 13425
= 13426 1
+ 12607 13422
+ 5570 13425
= 13429 12887
= 13425 1
* 590 12600
* 1 13432
* 597 12620
* 5 13434
= 13435 59
= 13434 1
* 590 4622
* 5 13438
* 597 4761
* 17 13440
= 13441 70
= 13440 1
* 127 4582
* 446 4593
= 13445 4946
spec 8135 446 8136
refl 13444
law 13448
subst 13446 4582 4761 13447 13449
* 12605 446
* 5568 1
* 446 4684
= 13452 13453
spec 5042 590 5043
spec 13454 446 13455
* 8638 446
* 5861 590
= 13458 4665
spec 8135 127 8136
refl 13457
law 13461
subst 13459 8638 12605 13460 13462
= 1 13458
* 5861 1
* 597 4946
= 13465 13466
spec 8148 127 8149
spec 13467 446 13468
subst 13464 13457 13438 13469 13462
subst 13443 13457 13451 13463 13470
subst 13443 13451 13444 13456 13471
subst 13443 13444 12602 13450 13472
refl 13439
law 13474
subst 13442 13438 12602 13473 13475
* 1543 4622
spec 8160 4622 8161
* 3611 4622
* 5684 4761
* 1 4761
= 13480 13481
refl 13479
law 13483
subst 13482 3611 1543 8167 13484
= 1 13480
spec 8174 4622 8175
subst 13486 13479 13432 13487 13484
subst 13437 13479 13477 13485 13488
subst 13437 13477 13439 13478 13489
subst 13437 13439 12603 13476 13490
refl 13433
law 13492
subst 13436 13432 12603 13491 13493
* 4665 12600
* 1576 1
* 5 4684
= 13496 13497
spec 85 590 4872
spec 13498 12600 13499
* 4664 12600
* 4683 12620
* 1 12620
= 13502 13503
refl 13501
law 13505
subst 13504 4664 4665 13327 13506
= 1 13502
spec 8148 1 8149
spec 5636 12600 13509
subst 13508 13501 13422 13510 13506
subst 13431 13501 13495 13507 13511
subst 13431 13495 13433 13500 13512
subst 13431 13433 12604 13494 13513
refl 13428
law 13515
subst 13430 13422 12604 13514 13516
+ 1 13425
= 13426 13518
= 13424 1
* 590 12598
* 1 13521
* 597 5566
* 5 13523
= 13524 59
= 13523 1
* 5 8638
= 5862 70
refl 13527
law 13529
subst 13528 8638 12605 13460 13530
* 1543 127
spec 8160 127 8161
* 3611 127
* 5684 446
= 13535 4813
refl 13534
law 13537
subst 13536 3611 1543 8167 13538
= 1 13535
spec 8174 127 8175
subst 13540 13534 13521 13541 13538
subst 13526 13534 13532 13539 13542
subst 13526 13532 13527 13533 13543
subst 13526 13527 12606 13531 13544
refl 13522
law 13546
subst 13525 13521 12606 13545 13547
* 4665 12598
spec 13498 12598 13499
* 4664 12598
* 4683 5566
* 1 5566
= 13552 13553
refl 13551
law 13555
subst 13554 4664 4665 13327 13556
= 1 13552
spec 5636 12598 13509
subst 13558 13551 13421 13559 13556
subst 13520 13551 13549 13557 13560
subst 13520 13549 13522 13550 13561
subst 13520 13522 12607 13548 13562
refl 13423
law 13564
subst 13519 13421 12607 13563 13565
subst 13427 13428 13419 13517 13566
* 597 12675
+ 13424 4684
= 13568 13569
* 765 8
+ 8022 5689
= 13571 13572
all 13573
spec 74 590 2667
spec 13574 12599 13575
spec 13570 12601 13576
subst 13418 13423 13419 13567 13577
subst 13418 13419 12608 13420 13578
refl 13415
law 13580
subst 13417 13409 12608 13579 13581
+ 1 13412
= 13413 13583
= 13411 1
* 51 12599
* 51 12601
+ 13586 13587
* 51 5567
* 51 12621
+ 13589 13590
= 13591 1
+ 12599 13587
+ 5567 13590
= 13594 12675
spec 56 12601 2667
refl 13593
law 13597
subst 13595 13587 12601 13596 13598
+ 1 13590
= 13591 13600
spec 56 12599 2667
refl 13588
law 13603
subst 13601 13586 12599 13602 13604
subst 13592 13593 13397 13599 13605
* 51 12675
+ 13589 55
= 13607 13608
spec 4725 12599 4726
spec 13609 12601 13610
subst 13585 13588 13397 13606 13611
refl 13410
law 13613
subst 13584 13408 13397 13612 13614
subst 13414 13415 13402 13582 13615
spec 12059 13397 12060
subst 13401 13410 13402 13616 13617
subst 13401 13402 12610 13407 13618
* 4629 11839
* 5791 11846
= 13621 12057
= 11846 1
* 1 4826
+ 64 13624
* 13625 127
+ 5576 7939
* 13627 446
= 13628 1
* 64 127
* 13624 127
+ 13630 13631
* 7939 446
+ 5844 13633
= 13634 1
+ 12599 13631
+ 5567 13633
= 13637 12675
= 13633 1
* 4826 127
* 1 13640
* 5648 446
* 5 13642
= 13643 59
= 13642 1
* 5 4606
* 17 4582
= 13647 70
refl 13646
law 13649
subst 13648 4606 4622 4668 13650
spec 5651 127 5657
subst 13645 13646 12600 13651 13652
refl 13641
law 13654
subst 13644 13640 12600 13653 13655
* 7939 1
* 5 5649
= 13657 13658
spec 85 4826 4872
spec 13659 127 13660
subst 13639 13641 12601 13656 13661
refl 13636
law 13663
subst 13638 13631 12601 13662 13664
+ 1 13633
= 13634 13666
spec 13282 127 13283
refl 13632
law 13669
subst 13667 13630 12599 13668 13670
subst 13635 13636 13397 13665 13671
* 13627 1
+ 13280 13657
= 13673 13674
spec 13296 13624 13297
spec 13675 127 13676
subst 13629 13632 13397 13672 13677
= 11846 4813
= 11845 1
* 5 4819
* 17 4821
= 13682 1
* 5 4813
+ 59 13684
* 17 1543
+ 69 13686
= 13687 1
+ 64 13684
+ 5576 13686
= 13690 13306
= 13686 1
* 64 446
spec 13282 446 13283
= 5551 4665
refl 1373
law 13696
subst 13695 59 64 13316 13697
= 1 5551
spec 84 446 13321
subst 13699 1373 13684 13700 13697
subst 13692 1373 13693 13698 13701
subst 13692 13693 13624 13694 13702
refl 13689
law 13704
subst 13691 13684 13624 13703 13705
+ 1 13686
= 13687 13707
refl 13685
law 13709
subst 13708 59 64 13316 13710
subst 13688 13689 13625 13706 13711
* 112 8
+ 148 335
= 13713 13714
all 13715
spec 74 5 2667
spec 13716 1 13717
spec 72 4813 13718
subst 13683 13685 13625 13712 13719
= 11845 70
= 1120 1
= 1120 64
refl 11226
law 13724
subst 13723 638 4348 11756 13725
subst 13722 4943 4819 4965 13726
refl 11838
law 13728
subst 13721 11226 4819 13727 13729
subst 13680 13681 13625 13720 13730
subst 13679 11838 13625 13731 12331
subst 13623 13626 13397 13678 13732
refl 13620
law 13734
subst 13622 11839 13397 13733 13735
* 1 11846
= 11847 13737
refl 11840
law 13739
subst 13738 848 4629 11706 13740
subst 13396 13620 13398 13736 13741
subst 13396 13398 12610 13619 13742
refl 11844
law 13744
subst 13395 11840 12610 13743 13745
subst 11851 12972 12619 13393 13746
subst 11851 12619 12614 12971 13747
subst 12615 11844 12614 13748 13745
* 1 5008
+ 13750 13234
+ 13624 13751
+ 64 13752
+ 112 127
* 13753 13754
* 17 5069
* 5 13756
+ 13757 5597
+ 7939 13758
+ 5576 13759
* 13760 4340
= 13761 1
+ 12589 12599
+ 13763 12644
+ 12628 5567
+ 13765 12649
= 13766 1
+ 13765 1
= 13768 12707
spec 13030 12599 13031
spec 13769 12644 13770
subst 13767 12654 12614 12705 13771
* 64 13754
* 13752 13754
+ 13773 13774
* 5576 4340
* 13759 4340
+ 13776 13777
= 13778 1
+ 13763 13774
+ 13765 13777
= 13781 13768
= 13777 1
+ 12592 12601
+ 13784 12719
+ 12630 12621
+ 13786 12724
= 13787 1
+ 13786 1
= 13789 12773
* 112 5568
* 17 13791
+ 13792 5
+ 13793 1
+ 13792 8
= 13794 13795
all 13796
spec 23 12592 2667
spec 13797 12601 13798
spec 13790 12719 13799
subst 13788 12736 12644 12771 13800
* 13624 13754
* 13751 13754
+ 13802 13803
* 7939 4340
* 13758 4340
+ 13805 13806
= 13807 1
+ 13784 13803
+ 13786 13806
= 13810 13789
= 13806 1
+ 12595 12604
+ 13813 12793
+ 12633 12624
+ 13815 12798
= 13816 1
+ 13815 1
= 13818 12841
* 446 12825
* 112 13820
* 17 13821
+ 13822 5
+ 13823 1
+ 13822 8
= 13824 13825
all 13826
spec 23 12595 2667
spec 13827 12604 13828
spec 13819 12793 13829
subst 13817 12817 12719 12839 13830
* 13750 13754
* 13234 13754
+ 13832 13833
* 13757 4340
* 5597 4340
+ 13835 13836
= 13837 1
+ 13813 13833
+ 13815 13836
= 13840 13818
= 13836 1
* 13234 127
+ 13240 13843
+ 13243 5845
= 13845 1
+ 12597 13843
+ 12636 5845
= 13848 12673
= 5845 1
* 1 13532
= 5856 59
= 5855 1
subst 13853 13527 12606 13531 13533
refl 13851
law 13855
subst 13852 13532 12606 13854 13856
spec 13271 127 13272
subst 13850 13851 12607 13857 13858
refl 13847
law 13860
subst 13849 13843 12607 13859 13861
+ 1 5845
= 13845 13863
refl 13844
law 13865
subst 13864 13240 12597 13274 13866
subst 13846 13847 12793 13862 13867
* 5597 128
+ 13243 13269
= 13869 13870
* 5600 8
* 5600 5
+ 13873 5879
= 13872 13874
all 13875
spec 74 13234 2667
spec 13876 112 13877
spec 13871 127 13878
subst 13842 13844 12793 13868 13879
refl 13839
law 13881
subst 13841 13833 12793 13880 13882
+ 1 13836
= 13837 13884
= 13835 1
* 13750 112
* 13750 127
+ 13887 13888
* 13757 127
* 13757 446
+ 13890 13891
= 13892 1
+ 12595 13888
+ 12633 13891
= 13895 12671
= 13891 1
* 5008 127
* 1 13898
* 13756 446
* 5 13900
= 13901 59
= 13900 1
* 4761 127
* 5 13904
* 5069 446
* 17 13906
= 13907 70
= 13906 1
* 446 12605
* 590 5568
= 13911 1
* 4622 590
spec 5057 590 5058
* 4606 590
* 4582 597
= 13916 7990
refl 13915
law 13918
subst 13917 4606 4622 4668 13919
= 1 13916
* 4582 1
* 590 4946
= 13922 13923
spec 5637 127 5638
spec 13924 590 13925
subst 13921 13915 13910 13926 13919
subst 13912 13915 13913 13920 13927
subst 13912 13913 12602 13914 13928
* 446 8638
* 590 5861
= 13931 4664
refl 13930
law 13933
subst 13932 8638 12605 13460 13934
* 590 4684
= 5072 13936
spec 5637 590 5638
spec 13937 127 13938
subst 13909 13930 13910 13935 13939
subst 13909 13910 12602 13929 13940
refl 13905
law 13942
subst 13908 13904 12602 13941 13943
* 13756 1
* 17 5072
= 13945 13946
spec 5655 4761 5656
spec 13947 127 13948
subst 13903 13905 12603 13944 13949
refl 13899
law 13951
subst 13902 13898 12603 13950 13952
* 13757 1
* 5 13945
= 13954 13955
spec 85 5008 4872
spec 13956 127 13957
subst 13897 13899 12604 13953 13958
refl 13894
law 13960
subst 13896 13888 12604 13959 13961
+ 1 13891
= 13892 13963
= 13890 1
* 5008 112
* 1 13966
* 13756 127
* 5 13968
= 13969 59
= 13968 1
* 4761 112
* 5 13972
* 5069 127
* 17 13974
= 13975 70
= 13974 1
* 446 5622
* 590 13257
= 13979 4664
refl 13978
law 13981
subst 13980 5622 5591 13260 13982
spec 13937 112 13938
subst 13977 13978 13063 13983 13984
subst 13977 13063 12593 13092 13985
refl 13973
law 13987
subst 13976 13972 12593 13986 13988
spec 13947 112 13948
subst 13971 13973 12594 13989 13990
refl 13967
law 13992
subst 13970 13966 12594 13991 13993
spec 13956 112 13957
subst 13965 13967 12595 13994 13995
refl 13889
law 13997
subst 13964 13887 12595 13996 13998
subst 13893 13894 13813 13962 13999
* 13757 128
+ 13890 13954
= 14001 14002
* 112 12825
* 17 14004
* 14005 8
* 14005 5
* 14005 1
+ 14007 14008
= 14006 14009
all 14010
spec 74 13750 2667
spec 14011 112 14012
spec 14003 127 14013
subst 13886 13889 13813 14000 14014
refl 13834
law 14016
subst 13885 13832 13813 14015 14017
subst 13838 13839 13814 13883 14018
* 13758 1
+ 13954 13269
= 14020 14021
+ 14005 5
* 14023 1
+ 14008 59
= 14024 14025
all 14026
spec 80 13750 2667
spec 14027 13234 14028
spec 14022 13754 14029
subst 13812 13834 13814 14019 14030
subst 13812 13814 12719 13831 14031
refl 13809
law 14033
subst 13811 13803 12719 14032 14034
+ 1 13806
= 13807 14036
= 13805 1
* 13624 112
+ 14039 13631
* 7939 127
+ 14041 13633
= 14042 1
+ 12592 13631
+ 12630 13633
= 14045 12664
refl 14044
law 14047
subst 14046 13631 12601 13662 14048
= 14042 13666
= 14041 1
* 1 13148
* 5648 127
* 5 14053
= 14054 59
= 14053 1
subst 14056 13142 12591 13147 13149
refl 14052
law 14058
subst 14055 13148 12591 14057 14059
spec 13659 112 13660
subst 14051 14052 12592 14060 14061
refl 14040
law 14063
subst 14050 14039 12592 14062 14064
subst 14043 14044 13784 14049 14065
* 7939 128
+ 14041 13657
= 14067 14068
* 7947 8
* 7947 5
* 7947 1
+ 14071 14072
= 14070 14073
all 14074
spec 74 13624 2667
spec 14075 112 14076
spec 14069 127 14077
subst 14038 14040 13784 14066 14078
refl 13804
law 14080
subst 14037 13802 13784 14079 14081
subst 13808 13809 13785 14035 14082
* 13759 1
+ 13657 14020
= 14084 14085
+ 7947 5
* 14087 1
+ 14072 59
= 14088 14089
all 14090
spec 80 13624 2667
spec 14091 13751 14092
spec 14086 13754 14093
subst 13783 13804 13785 14083 14094
subst 13783 13785 12644 13801 14095
refl 13780
law 14097
subst 13782 13774 12644 14096 14098
+ 1 13777
= 13778 14100
= 13776 1
+ 13239 13630
+ 13242 5844
= 14104 1
+ 12589 13630
+ 12628 5844
= 14107 12657
refl 14106
law 14109
subst 14108 13630 12599 13668 14110
+ 1 5844
= 14104 14112
refl 14103
law 14114
subst 14113 13239 12589 13284 14115
subst 14105 14106 13763 14111 14116
* 5576 128
+ 13242 13280
= 14118 14119
* 5580 8
* 5580 5
+ 14122 5890
= 14121 14123
all 14124
spec 74 64 2667
spec 14125 112 14126
spec 14120 127 14127
subst 14102 14103 13763 14117 14128
refl 13775
law 14130
subst 14101 13773 13763 14129 14131
subst 13779 13780 13764 14099 14132
* 13760 1
+ 13280 14084
= 14134 14135
spec 13296 13752 13297
spec 14136 13754 14137
subst 13762 13775 13764 14133 14138
subst 13762 13764 12614 13772 14139
* 13753 1650
* 13760 1942
= 14142 14134
spec 4432 112 4433
refl 14141
law 14145
subst 14143 1650 13754 14144 14146
* 1 1942
= 11836 14148
= 11835 1
* 4821 4819
* 5915 4821
= 14152 1
+ 13625 13751
+ 13627 1
+ 7939 1
+ 5576 14156
= 14155 14157
+ 13292 1
+ 5580 8
= 14159 14160
all 14161
spec 23 64 2667
spec 14162 13624 14163
spec 14158 13751 14164
* 1543 4819
+ 13681 14166
* 4889 4821
+ 13682 14168
= 14169 1
+ 13625 14166
+ 13627 14168
= 14172 14155
= 14168 1
+ 13234 13750
+ 5597 1
+ 1 5597
= 14176 14177
spec 15 13234 2667
spec 14178 13750 14179
* 1543 4813
+ 4869 14181
* 4889 1543
+ 4891 14183
= 14184 1
+ 13234 14181
+ 5597 14183
= 14187 14176
= 14183 1
* 5 13481
* 5 5069
* 17 14191
= 14192 1
* 64 4761
spec 13282 4761 13283
* 59 4761
* 69 5069
* 1 5069
= 14197 14198
refl 14196
law 14200
subst 14199 59 64 13316 14201
= 1 14197
spec 84 4761 13321
subst 14203 14196 14190 14204 14201
subst 14193 14196 14194 14202 14205
subst 14193 14194 13750 14195 14206
* 590 4813
* 5 14208
* 597 1543
* 17 14210
= 14211 70
= 14210 1
* 1 4582
* 5 4593
= 14215 59
refl 14214
law 14217
subst 14216 4582 4761 13447 14218
* 4665 446
spec 13498 446 13499
* 4664 446
* 4683 590
= 14223 4665
refl 14222
law 14225
subst 14224 4664 4665 13327 14226
= 1 14223
spec 5636 446 13509
subst 14228 14222 14208 14229 14226
subst 14213 14222 14220 14227 14230
subst 14213 14220 14214 14221 14231
subst 14213 14214 13481 14219 14232
refl 14209
law 14234
subst 14212 14208 13481 14233 14235
spec 8160 4813 8161
subst 14189 14209 14190 14236 14237
subst 14189 14190 13750 14207 14238
refl 14186
law 14240
subst 14188 14181 13750 14239 14241
+ 1 14183
= 14184 14243
refl 14182
law 14245
subst 14244 4869 13234 13333 14246
subst 14185 14186 14175 14242 14247
* 5599 8
* 5599 5
+ 14250 5870
= 14249 14251
all 14252
spec 74 1543 2667
spec 14253 1 14254
spec 4894 4813 14255
subst 14174 14182 14175 14248 14256
subst 14174 14175 13751 14180 14257
refl 14171
law 14259
subst 14173 14166 13751 14258 14260
+ 1 14168
= 14169 14262
refl 14167
law 14264
subst 14263 13681 13625 13720 14265
subst 14170 14171 14154 14261 14266
spec 13345 4819 13351
subst 14153 14167 14154 14267 14268
subst 14153 14154 13753 14165 14269
* 4821 11226
* 5915 1120
= 14272 13343
refl 14271
law 14274
subst 14273 11226 4819 13727 14275
* 1 1120
= 11835 14277
refl 11227
law 14279
subst 14278 1120 4821 13374 14280
subst 14150 14271 14151 14276 14281
subst 14150 14151 13753 14270 14282
refl 11228
law 14284
subst 14149 11227 13753 14283 14285
subst 11837 14141 13755 14147 14286
subst 11837 13755 12614 14140 14287
subst 11837 12614 11844 13749 14288
subst 11837 11844 5560 12588 14289
mp 11229 11834 14290
mp 11225 2667 14291
intro 14292
gen 14293
mp 5437 5438 14294
intro 14295
dne 14296
mp 11194 2667 14297
intro 14298
gen 14299
mp 5437 5438 14300
intro 14301
dne 14302
mp 11161 2667 14303
intro 14304
gen 14305
mp 5437 5438 14306
intro 14307
dne 14308
intro 14309
intro 14310
intro 14311
gen 14312
gen 14313
gen 14314
gen 14315
gen 14316
mp 1980 11136 14317
intro 14318
intro 9084
mp 1649 2667 14320
spec 181 5 2667
= 740 5
imp 14323 89
all 14324
imp 14325 89
imp 108 14326
imp 1267 14327
imp 108 9923
imp 9168 14329
all 14330
spec 125 6 2667
spec 14331 1 14332
spec 14328 5 14333
mp 186 14334 2667
mp 204 14335 2667
mp 10826 14322 14336
intro 14337
dne 14338
intro 14339
mp 1726 14321 14340
intro 14341
intro 14342
gen 14343
gen 14344
mp 1732 14319 14345
intro 14346
* 5 798
s 14348
+ 14349 1
= 14350 283
imp 14351 89
all 14352
imp 14353 89
+ 288 14348
= 127 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14354 14360
imp 14361 89
imp 277 14362
imp 1116 14363
all 14364
all 14365
imp 14366 1135
imp 14367 89
imp 14368 89
imp 258 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
= 17 4811
imp 14378 89
imp 14377 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
* 5 1036
s 14385
+ 14386 1
= 14387 283
imp 14388 89
all 14389
imp 14390 89
+ 288 14385
= 127 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14391 14397
imp 14398 89
imp 277 14399
imp 1457 14400
all 14401
all 14402
imp 14403 2546
imp 14404 89
imp 14405 89
imp 258 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
= 112 4813
imp 14415 89
imp 14414 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
s 11852
= 7 14422
imp 14423 89
all 14424
imp 14425 89
* 1 14422
+ 14427 5
= 112 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
imp 14435 89
all 14436
= 446 270
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 268 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
all 14447
spec 417 5 2667
spec 14448 1 14449
spec 415 112 14450
* 5 1179
s 14452
+ 14453 1
= 14454 283
imp 14455 89
all 14456
imp 14457 89
+ 288 14452
= 127 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
imp 277 14466
imp 1218 14467
all 14468
all 14469
imp 14470 5286
imp 14471 89
imp 14472 89
imp 258 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
= 127 4665
imp 14482 89
imp 14481 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
spec 14486 1 2667
= 127 251
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 249 14494
imp 14495 89
= 590 270
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 268 14501
imp 14502 89
= 590 14355
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 14354 14508
imp 14509 89
imp 14503 14510
imp 1116 14511
all 14512
all 14513
= 169 1121
imp 14515 89
all 14516
imp 14517 89
+ 1126 17
= 127 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14518 14524
imp 14525 89
imp 14526 89
imp 14514 14527
imp 14528 89
imp 14529 89
imp 14496 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
spec 14412 17 2667
s 5985
= 243 14537
imp 14538 89
all 14539
imp 14540 89
* 1 14537
+ 14542 51
= 112 14543
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 14541 14548
imp 14549 89
* 281 127
s 14551
= 1608 14552
imp 14553 89
all 14554
imp 14555 89
* 1 14552
+ 14557 1606
= 446 14558
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 14556 14563
imp 14564 89
imp 822 14565
imp 948 14566
all 14567
all 14568
imp 14569 14436
imp 14570 89
imp 14571 89
imp 14550 14572
imp 14573 89
spec 14533 5 2667
mp 14550 2667 2667
= 7 462
imp 14577 89
all 14578
imp 14579 89
* 1 462
+ 14581 5
= 590 14582
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 14580 14587
imp 14588 89
* 8928 446
s 14590
= 14350 14591
imp 14592 89
all 14593
imp 14594 89
* 1 14591
+ 14596 14348
= 590 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14595 14602
imp 14603 89
imp 14589 14604
imp 9745 14605
= 169 1187
imp 14607 89
all 14608
imp 14609 89
* 281 590
s 14611
= 14387 14612
imp 14613 89
all 14614
imp 14615 89
* 1 14612
+ 14617 14385
= 597 14618
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 14616 14623
imp 14624 89
imp 606 14625
imp 14610 14626
all 14627
spec 14628 5 2667
spec 14606 1 14629
= 3953 1022
imp 14631 89
all 14632
imp 14633 89
= 5807 5
imp 14635 89
all 14636
imp 14637 89
imp 14638 14326
imp 9712 14639
spec 14331 590 14332
spec 14640 848 14641
mp 948 14642 2667
spec 102 590 2667
mp 14634 14643 14644
mp 2759 14630 14645
mp 822 14646 2667
intro 14647
intro 14648
gen 14649
gen 14650
mp 14569 2667 14651
mp 14435 14652 2667
intro 14653
mp 14571 14576 14654
intro 14655
mp 14574 14575 14656
intro 14657
mp 14535 14536 14658
intro 14659
mp 14414 2667 14660
* 1899 17
s 14662
= 1545 14663
imp 14664 89
all 14665
imp 14666 89
* 1 14663
+ 14668 1543
= 112 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14667 14674
imp 14675 89
= 637 14663
imp 14677 89
all 14678
imp 14679 89
+ 14668 127
= 112 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14680 14686
imp 14687 89
* 3284 112
s 14689
= 1046 14690
imp 14691 89
all 14692
imp 14693 89
* 1 14690
+ 14695 446
= 127 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14694 14701
imp 14702 89
= 7 14690
imp 14704 89
all 14705
imp 14706 89
+ 14695 5
= 127 14708
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 14707 14713
imp 14714 89
= 127 1
imp 14715 14716
imp 14703 14717
* 9610 127
s 14719
= 169 14720
imp 14721 89
all 14722
imp 14723 89
* 1 14720
+ 14725 17
= 446 14726
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
imp 14724 14731
imp 14732 89
= 7 14720
imp 14734 89
all 14735
imp 14736 89
+ 14725 5
= 446 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 14737 14743
imp 14744 89
imp 14745 104
imp 14733 14746
all 14747
= 169 462
imp 14749 89
all 14750
imp 14751 89
+ 14581 17
= 590 14753
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14752 14758
imp 14759 89
imp 14589 104
imp 14760 14761
all 14762
all 14763
= 597 540
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 538 14769
imp 14770 89
= 597 692
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 691 14776
imp 14777 89
imp 14778 104
imp 14771 14779
all 14780
all 14781
all 14782
spec 705 17 2667
spec 14783 5 14784
spec 14764 636 14785
spec 14748 112 14786
spec 14718 4813 14787
mp 14688 14788 2667
= 3589 848
imp 14790 89
all 14791
imp 14792 89
s 11855
= 7 14794
imp 14795 89
all 14796
imp 14797 89
* 1 14794
+ 14799 5
= 127 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14798 14805
imp 14806 89
= 1578 14690
imp 14808 89
all 14809
imp 14810 89
+ 14695 1576
= 127 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 14811 14817
imp 14818 89
imp 14807 14819
imp 14793 14820
imp 2759 14566
all 14822
spec 14823 127 2667
spec 14821 1 14824
mp 3576 14825 3646
mp 14435 14826 2667
mp 14676 14789 14827
mp 14415 14661 14828
intro 14829
mp 14418 14489 14830
intro 14831
mp 14488 2667 14832
intro 14833
gen 14834
mp 14437 14451 14835
intro 14836
dne 14837
intro 14838
mp 932 2667 2667
intro 14840
intro 14841
mp 1595 2667 14842
intro 14843
dne 14844
mp 932 14839 14845
intro 14846
mp 1594 2667 2667
intro 14848
intro 14849
mp 1595 2667 14850
intro 14851
dne 14852
mp 1594 14847 14853
intro 14854
mp 1596 2667 2667
intro 14856
intro 14857
mp 1598 2667 14858
intro 14859
dne 14860
mp 1596 14855 14861
intro 14862
mp 258 2667 2667
intro 14864
intro 14865
mp 1598 2667 14866
intro 14867
dne 14868
mp 258 14863 14869
intro 14870
mp 1599 14871 2667
mp 14421 2667 14872
intro 14873
gen 14874
mp 1601 2667 14875
intro 14876
dne 14877
mp 14384 2667 14878
intro 14879
gen 14880
mp 1604 2667 14881
intro 14882
dne 14883
intro 14884
gen 14885
gen 14886
gen 14887
mp 1647 14347 14888
intro 14889
= 5 51
= 17 51
= 637 14537
imp 14893 89
all 14894
imp 14895 89
+ 14542 127
= 112 14897
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
imp 14896 14902
imp 14903 89
= 7 14537
imp 14905 89
all 14906
imp 14907 89
+ 14542 5
= 112 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14908 14914
imp 14915 89
imp 14916 9918
imp 14904 14917
s 5987
= 169 14919
imp 14920 89
all 14921
imp 14922 89
* 1 14919
+ 14924 17
= 127 14925
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
imp 14923 14930
imp 14931 89
= 7 14919
imp 14933 89
all 14934
imp 14935 89
+ 14924 5
= 127 14937
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 14936 14942
imp 14943 89
imp 14944 104
imp 14932 14945
all 14946
= 590 540
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 538 14952
imp 14953 89
= 590 692
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 691 14959
imp 14960 89
imp 14961 104
imp 14954 14962
all 14963
all 14964
all 14965
spec 705 5 2667
spec 14966 1 14967
spec 703 0 14968
spec 14947 17 14969
spec 14918 51 14970
mp 905 14971 2667
mp 258 14972 2667
intro 14973
mp 905 2667 2667
intro 14975
intro 14976
mp 1562 2667 14977
intro 14978
dne 14979
mp 905 14974 14980
intro 14981
mp 1561 2667 2667
intro 14983
intro 14984
mp 1562 2667 14985
intro 14986
dne 14987
mp 1561 14982 14988
intro 14989
mp 1563 2667 2667
intro 14991
intro 14992
mp 1565 2667 14993
intro 14994
dne 14995
mp 1563 14990 14996
intro 14997
mp 1565 2667 14866
intro 14999
dne 15000
mp 258 14998 15001
intro 15002
mp 1566 15003 2667
mp 14892 2667 15004
intro 15005
gen 15006
mp 1568 2667 15007
intro 15008
dne 15009
mp 14891 2667 15010
intro 15011
gen 15012
mp 1571 2667 15013
intro 15014
dne 15015
intro 15016
gen 15017
gen 15018
mp 1575 14890 15019
intro 15020
imp 262 1450
= 2 17
imp 15023 89
all 15024
imp 15025 89
= 1452 446
imp 1675 1520
imp 15028 89
imp 15029 89
imp 15027 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
imp 15026 15044
imp 15045 89
imp 15022 15046
imp 15047 89
* 55 51
= 15049 1
+ 0 5
= 15051 5
+ 0 17
= 15053 17
= 15049 5
= 740 0
imp 15056 89
all 15057
imp 15058 89
imp 15059 1450
= 2 112
imp 15061 89
all 15062
imp 15063 89
= 1452 590
imp 1214 1520
imp 15066 89
imp 15067 89
imp 15065 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15064 15082
imp 15083 89
imp 15060 15084
imp 15085 89
imp 15055 15086
imp 978 15087
imp 312 15088
imp 1016 15089
imp 15054 15090
= 1452 112
= 637 0
imp 15093 89
all 15094
imp 15095 89
imp 15096 1450
= 2 127
imp 15098 89
all 15099
imp 15100 89
= 1452 597
imp 1348 1520
imp 15103 89
imp 15104 89
imp 15102 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15101 15119
imp 15120 89
imp 15097 15121
imp 15122 89
imp 1513 15123
imp 1146 15124
imp 1511 15125
imp 10892 15126
imp 15092 15127
all 15128
+ 0 127
= 15130 127
= 1046 0
imp 15132 89
all 15133
imp 15134 89
imp 15135 1450
= 2 446
imp 15137 89
all 15138
imp 15139 89
= 1452 765
imp 1780 1520
imp 15142 89
imp 15143 89
imp 15141 15144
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
imp 15140 15158
imp 15159 89
imp 15136 15160
imp 15161 89
imp 1513 15162
imp 5510 15163
imp 1511 15164
imp 1487 15165
imp 15131 15166
all 15167
all 15168
= 3589 0
imp 15170 89
all 15171
imp 15172 89
imp 15173 1450
= 2 590
imp 15175 89
all 15176
imp 15177 89
= 1452 798
imp 8398 1520
imp 15180 89
imp 15181 89
imp 15179 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 15178 15196
imp 15197 89
imp 15174 15198
imp 15199 89
imp 1513 15200
imp 1146 15201
imp 1511 15202
imp 1675 15203
imp 15027 15204
all 15205
all 15206
all 15207
= 1023 0
imp 15209 89
all 15210
imp 15211 89
imp 15212 1028
= 2 597
imp 15214 89
all 15215
imp 15216 89
= 1452 1036
imp 1511 1152
imp 15219 89
imp 15220 89
imp 1075 15221
imp 15222 89
imp 15223 89
imp 15218 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15217 15238
imp 15239 89
imp 15213 15240
imp 15241 89
imp 1251 15242
imp 1146 15243
imp 1511 15244
imp 1214 15245
imp 15065 15246
all 15247
all 15248
all 15249
all 15250
spec 11106 0 11107
spec 15251 51 15252
spec 15208 5 15253
spec 15169 1 15254
spec 15129 51 15255
spec 15091 1 15256
spec 3 5 2667
mp 15052 15257 15258
mp 847 15259 2667
mp 312 15260 2667
mp 847 15261 2667
* 244 51
= 15263 1
= 15263 52
refl 15049
law 15266
subst 15265 55 1 4959 15267
subst 15264 52 1 4912 15268
mp 15050 15262 15269
mp 15048 2667 15270
intro 15271
gen 15272
mp 891 10822 15273
intro 15274
dne 15275
gen 15276
mp 1542 15021 15277
intro 15278
spec 181 590 2667
= 3953 5
imp 15281 89
all 15282
imp 15283 89
= 6087 5
imp 15285 89
all 15286
imp 15287 89
imp 15284 15288
imp 10210 15289
= 6203 17
imp 15291 89
all 15292
imp 15293 89
= 6203 5
imp 15295 89
all 15296
imp 15297 89
imp 108 15298
imp 15294 15299
all 15300
spec 125 848 2667
spec 15301 446 15302
spec 15290 590 15303
mp 1027 15304 2667
spec 1032 112 2667
mp 1178 15306 2667
intro 15307
mp 1034 15305 15308
mp 11026 15280 15309
intro 15310
dne 15311
intro 15312
mp 1029 2667 15313
+ 765 590
= 15315 798
imp 6482 3771
imp 15317 89
imp 15318 89
imp 2489 15319
imp 15320 89
imp 15321 89
imp 8398 15322
imp 15323 89
imp 15324 89
imp 15316 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
spec 1170 112 2667
+ 597 446
= 15338 765
= 1023 1755
imp 15340 89
all 15341
imp 15342 89
+ 1760 597
= 17 15344
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 15343 15349
imp 15350 89
imp 15351 89
imp 1752 15352
imp 15353 89
imp 15354 89
imp 258 15355
imp 15356 89
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
all 15361
imp 15362 89
imp 12162 89
imp 5435 15364
imp 15365 89
imp 15366 89
imp 1804 15367
imp 15368 89
imp 15369 89
imp 15363 15370
imp 15371 89
imp 15372 89
imp 15339 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
spec 15334 17 2667
= 9512 597
= 3589 1323
imp 15384 89
all 15385
imp 15386 89
+ 1328 590
= 17 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15387 15393
imp 15394 89
imp 15395 89
imp 1320 15396
imp 15397 89
imp 15398 89
imp 258 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 12129 89
imp 5510 15408
imp 15409 89
imp 15410 89
imp 1214 15411
imp 15412 89
imp 15413 89
imp 15407 15414
imp 15415 89
imp 15416 89
imp 15383 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
spec 15379 5 2667
spec 15420 1 2667
mp 1178 2667 2667
mp 1214 2667 2667
mp 1249 2667 2667
mp 1146 2667 2667
mp 1251 15428 2667
intro 15429
mp 1271 15427 15430
intro 15431
mp 1274 15426 15432
intro 15433
mp 1277 15425 15434
intro 15435
mp 1280 15424 15436
intro 15437
mp 15422 15423 15438
intro 15439
mp 15381 15382 15440
intro 15441
mp 15336 15337 15442
intro 15443
intro 15444
mp 1173 15314 15445
intro 15446
intro 15447
intro 15448
intro 15449
intro 15450
intro 15451
gen 15452
gen 15453
gen 15454
gen 15455
gen 15456
gen 15457
gen 15458
mp 1445 15279 15459
intro 15460
= 127 112
= 446 127
= 590 446
* 590 193
* 446 193
= 15465 15466
* 597 193
= 15468 15465
= 597 590
imp 15469 15470
* 765 193
= 15472 221
= 765 5
imp 15473 15474
all 15475
spec 229 590 2667
spec 15476 446 15477
spec 15471 1 15478
= 4684 4664
* 597 430
= 15481 1
* 446 69
* 69 446
* 430 590
= 15485 1
* 590 430
= 1 15487
= 15487 1
= 15487 4664
refl 15483
law 15491
subst 15490 69 5576 5784 15492
subst 15489 5583 5567 5762 15493
subst 15488 15483 5567 15494 15492
= 15485 4665
refl 15484
law 15497
subst 15496 69 5576 5784 15498
subst 15486 5844 5567 5894 15499
subst 15486 5567 15483 15495 15500
= 1 15485
* 335 590
= 15503 127
imp 5435 15504
imp 7034 15505
imp 7374 15506
imp 7350 15507
imp 12159 15508
= 3769 446
imp 6482 15510
imp 1112 15511
imp 7501 15512
imp 7477 15513
imp 12193 15514
all 15515
imp 4019 6621
imp 7628 15517
imp 7604 15518
imp 12227 15519
all 15520
all 15521
imp 7639 6633
imp 7706 6708
imp 15524 89
imp 15525 89
imp 7682 15526
imp 15527 89
imp 15528 89
imp 7648 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 7646 15543
imp 15544 89
imp 15523 15545
imp 15546 89
imp 7231 6733
imp 7197 15548
imp 7163 15549
imp 15547 15550
all 15551
all 15552
all 15553
spec 7847 446 7924
spec 15554 127 15555
spec 15522 112 15556
spec 15516 17 15557
spec 15509 5 15558
mp 12126 15559 2667
mp 7152 15560 2667
mp 7034 15561 2667
mp 1348 15562 2667
mp 1699 15563 2667
subst 15502 15484 112 15564 15498
subst 14716 15484 15483 15501 15565
subst 8061 112 15483 15566 7934
= 1 5554
subst 15568 5551 7939 8068 8066
= 15481 4684
* 590 69
refl 15571
law 15572
subst 15570 69 5576 5784 15573
subst 15482 8103 7939 8242 15574
subst 15482 7939 5551 15569 15575
subst 15482 5551 15483 15567 15576
subst 15480 69 193 2667 15577
mp 15467 15479 15578
mp 15464 2667 15579
intro 15580
gen 15581
mp 5453 5523 15582
intro 15583
dne 15584
mp 15463 2667 15585
intro 15586
gen 15587
mp 5446 5447 15588
intro 15589
dne 15590
mp 15462 2667 15591
intro 15592
gen 15593
mp 5437 5438 15594
intro 15595
dne 15596
mp 9914 2667 15597
intro 15598
gen 15599
mp 5437 5438 15600
intro 15601
dne 15602
mp 37 2667 15603
intro 15604
gen 15605
mp 1310 5421 15606
intro 15607
dne 15608
mp 104 2667 15609
intro 15610
spec 8364 1 8424
mp 1305 15612 2667
mp 1427 15613 2667
subst 3239 1 0 15614 3260
subst 3030 0 1 15615 8427
mp 104 2667 15616
intro 15617
mp 5408 15611 15618
intro 15619
dne 15620
intro 15621
intro 15622
gen 15623
gen 15624
gen 15625
gen 15626
mp 1433 15461 15627
intro 15628
mp 1268 2667 2667
intro 15630
intro 15631
mp 1295 2667 15632
intro 15633
dne 15634
mp 1267 15635 2667
intro 15636
intro 15637
gen 15638
gen 15639
gen 15640
mp 1301 15629 15641
intro 15642
mp 1173 2667 2667
intro 15644
intro 15645
mp 1175 2667 15646
intro 15647
dne 15648
mp 1034 15649 15308
= 15484 112
= 15485 127
* 127 112
* 15653 597
= 15654 446
* 4606 765
= 15656 590
* 4582 798
= 15658 1
= 1 597
= 6203 1050
imp 15661 89
all 15662
imp 15663 89
+ 1055 798
= 17 15665
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 15664 15670
imp 15671 89
imp 15672 89
imp 1045 15673
imp 15674 89
imp 15675 89
imp 258 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
= 6345 7206
imp 15685 89
all 15686
imp 15687 89
+ 7211 1036
= 17 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15688 15694
imp 15695 89
imp 15696 89
imp 7204 15697
imp 15698 89
imp 15699 89
imp 258 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
= 740 7206
imp 15709 89
all 15710
imp 15711 89
+ 7211 112
= 17 15713
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 15712 15718
imp 15719 89
imp 15720 89
imp 7204 15721
imp 15722 89
imp 15723 89
imp 258 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
= 597 1
imp 15732 15733
imp 15708 15734
= 740 7172
imp 15736 89
all 15737
imp 15738 89
+ 7177 112
= 17 15740
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 15739 15745
imp 15746 89
imp 15747 89
imp 7170 15748
imp 15749 89
imp 15750 89
imp 258 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 104
imp 7325 15760
all 15761
spec 1020 1036 2667
spec 15762 590 15763
spec 15735 17 15764
mp 15684 15765 2667
mp 1075 15766 2667
refl 590
law 15768
subst 15660 590 17 15767 15769
* 4813 798
= 15771 112
= 1 590
= 6087 1087
imp 15774 89
all 15775
imp 15776 89
+ 1092 765
= 17 15778
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15777 15783
imp 15784 89
imp 15785 89
imp 1083 15786
imp 15787 89
imp 15788 89
imp 258 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
= 740 1050
imp 15798 89
all 15799
imp 15800 89
+ 1055 112
= 17 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15801 15807
imp 15808 89
imp 15809 89
imp 1045 15810
imp 15811 89
imp 15812 89
imp 258 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
= 590 1
imp 15821 15822
imp 15684 15823
imp 15732 104
imp 7231 15825
all 15826
spec 1020 798 2667
spec 15827 446 15828
spec 15824 5 15829
mp 15797 15830 2667
mp 1112 15831 2667
refl 446
law 15833
subst 15773 446 5 15832 15834
* 70 798
= 15836 112
= 1 446
= 1023 1323
imp 15839 89
all 15840
imp 15841 89
+ 1328 597
= 17 15843
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15842 15848
imp 15849 89
imp 15850 89
imp 1320 15851
imp 15852 89
imp 15853 89
imp 258 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
= 6087 1755
imp 15863 89
all 15864
imp 15865 89
+ 1760 765
= 17 15867
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
imp 15866 15872
imp 15873 89
imp 15874 89
imp 1752 15875
imp 15876 89
imp 15877 89
imp 258 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
= 446 1
imp 7114 15887
imp 15886 15888
imp 7058 104
imp 1112 15890
all 15891
spec 1020 597 2667
spec 15892 127 15893
spec 15889 1 15894
mp 15862 15895 2667
imp 589 297
all 15897
all 15898
s 2183
= 637 15900
imp 15901 89
all 15902
imp 15903 89
* 1 15900
+ 15905 127
= 17 15906
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
imp 15904 15911
imp 15912 89
imp 15913 89
imp 15899 15914
imp 15915 89
imp 15916 89
imp 258 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
+ 798 597
= 1035 15926
= 8571 5808
= 127 765
imp 15928 15929
= 4431 13
= 446 5
imp 15931 15932
all 15933
spec 46 112 2667
spec 15934 597 15935
spec 15930 798 15936
+ 1036 127
= 15938 1
+ 1036 765
= 1 15940
refl 15926
law 15942
subst 15941 15926 1036 2667 15943
subst 15939 1036 15926 15944 2667
mp 15927 15937 15945
subst 15925 112 597 15946 2667
mp 5494 15896 15947
refl 127
law 15949
subst 15838 127 1 15948 15950
subst 15837 1 127 15951 2667
subst 15772 5 446 15835 15952
subst 15659 17 590 15770 15953
intro 15954
mp 1148 2667 2667
intro 15956
intro 15957
mp 1150 2667 15958
intro 15959
dne 15960
mp 1148 15955 15961
intro 15962
intro 15428
intro 15964
mp 1150 2667 15965
intro 15966
dne 15967
mp 1146 15963 15968
intro 15969
mp 1151 2667 2667
intro 15971
intro 15972
mp 1153 2667 15973
intro 15974
dne 15975
mp 1151 15970 15976
intro 15977
mp 1112 2667 2667
intro 15979
intro 15980
mp 1153 2667 15981
intro 15982
dne 15983
mp 1112 15978 15984
intro 15985
mp 1154 2667 2667
intro 15987
intro 15988
mp 1156 2667 15989
intro 15990
dne 15991
mp 1154 15986 15992
intro 15993
mp 1075 2667 2667
intro 15995
intro 15996
mp 1156 2667 15997
intro 15998
dne 15999
mp 1075 15994 16000
intro 16001
mp 1157 2667 2667
intro 16003
intro 16004
mp 1159 2667 16005
intro 16006
dne 16007
mp 1157 16002 16008
intro 16009
mp 1037 2667 2667
intro 16011
intro 16012
mp 1159 2667 16013
intro 16014
dne 16015
mp 1037 16010 16016
intro 16017
mp 1160 16018 2667
mp 15657 2667 16019
intro 16020
gen 16021
mp 1162 2667 16022
intro 16023
dne 16024
mp 15655 2667 16025
intro 16026
gen 16027
mp 1165 2667 16028
intro 16029
dne 16030
mp 15652 2667 16031
intro 16032
gen 16033
mp 1168 2667 16034
intro 16035
dne 16036
mp 15651 2667 16037
intro 16038
gen 16039
mp 1171 15650 16040
intro 16041
dne 16042
intro 16043
intro 16044
intro 16045
intro 16046
intro 16047
gen 16048
gen 16049
gen 16050
gen 16051
gen 16052
gen 16053
gen 16054
mp 1263 15643 16055
intro 16056
imp 2759 297
all 16058
all 16059
= 637 2764
imp 16061 89
all 16062
imp 16063 89
+ 2769 127
= 17 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 89
imp 16060 16073
imp 16074 89
imp 16075 89
imp 258 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16060 2778
imp 16085 89
imp 16086 89
imp 258 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
imp 16095 104
imp 16084 16096
all 16097
all 16098
imp 1020 16099
all 16100
imp 917 104
imp 1511 16102
all 16103
all 16104
ind 1020
spec 919 1 2667
mp 917 16107 2667
subst 3239 1 51 16108 3260
spec 919 5 2667
mp 1511 16110 2667
subst 3030 51 1 16109 16111
intro 16112
intro 16113
gen 16114
gen 16115
mp 16105 16106 16116
= 17 385
imp 16118 89
imp 1146 16119
imp 16120 89
imp 16121 89
all 16122
imp 3280 297
all 16124
all 16125
imp 16126 3300
imp 16127 89
imp 16128 89
imp 258 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
= 5 646
imp 16138 89
imp 5510 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16137 16144
spec 988 17 2667
spec 16145 5 16146
mp 16084 16147 2667
= 17 646
imp 16149 89
imp 5510 16150
imp 16151 89
imp 16152 89
all 16153
= 637 3286
imp 16155 89
all 16156
imp 16157 89
+ 3291 127
= 17 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16158 16164
imp 16165 89
imp 16166 89
imp 16126 16167
imp 16168 89
imp 16169 89
imp 258 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 14610 297
all 16179
all 16180
* 9610 5
s 16182
= 740 16183
imp 16184 89
all 16185
imp 16186 89
* 1 16183
+ 16188 112
= 17 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16187 16194
imp 16195 89
imp 16196 89
imp 16181 16197
imp 16198 89
imp 16199 89
imp 258 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
= 5 11226
imp 16209 89
imp 5435 16210
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16208 16215
spec 988 112 2667
spec 16216 5 16217
mp 16178 16218 2667
= 11852 1
mp 16149 2667 2667
intro 16221
intro 16222
mp 16151 2667 16223
intro 16224
dne 16225
subst 5360 17 646 16226 5362
= 11852 11226
imp 5435 3030
imp 1675 16229
imp 6482 104
imp 1372 16231
all 16232
spec 16233 5 2667
spec 16230 1 16234
= 112 643
imp 16236 89
imp 1699 16237
mp 1699 2667 2667
intro 16239
intro 16240
mp 16238 2667 16241
intro 16242
dne 16243
mp 1699 16235 16244
mp 5510 2667 2667
intro 16246
intro 16247
mp 16151 2667 16248
intro 16249
dne 16250
mp 5510 16245 16251
refl 643
law 16253
subst 16228 5 1 16252 16254
subst 16220 646 17 16227 16255
mp 16236 2667 2667
intro 16257
intro 16258
mp 16238 2667 16259
intro 16260
dne 16261
subst 14716 643 17 16256 16262
mp 9914 2667 16263
intro 16264
gen 16265
mp 16154 16219 16266
intro 16267
dne 16268
mp 37 2667 16269
intro 16270
gen 16271
mp 16123 16148 16272
intro 16273
dne 16274
intro 16275
intro 16276
gen 16277
gen 16278
intro 16279
gen 16280
mp 16101 16117 16281
mp 1021 16057 16282
intro 16283
imp 944 326
all 16285
imp 991 16286
all 16287
imp 917 326
all 16289
ind 991
spec 317 0 2667
subst 326 51 1 16109 16292
intro 16293
gen 16294
mp 16290 16291 16295
= 5 385
imp 16297 89
imp 1146 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16095 16303
spec 988 5 2667
spec 16304 1 16305
mp 944 16306 2667
subst 2907 5 979 2667 3233
= 313 380
imp 16309 89
all 16310
imp 16311 89
= 313 636
imp 16313 89
all 16314
imp 16315 89
= 313 643
imp 16317 89
all 16318
imp 16319 89
imp 326 16320
imp 16316 16321
spec 333 168 2667
spec 16322 1 16323
spec 317 17 2667
mp 16312 16324 16325
imp 1146 326
spec 16327 1 2667
mp 978 16328 2667
mp 326 16326 16329
subst 326 979 5 16308 16330
intro 16331
mp 980 2667 2667
intro 16333
intro 16334
mp 982 2667 16335
intro 16336
dne 16337
mp 980 16332 16338
intro 16339
mp 978 2667 2667
intro 16341
intro 16342
mp 982 2667 16343
intro 16344
dne 16345
mp 978 16340 16346
intro 16347
mp 983 16348 2667
mp 322 2667 16349
intro 16350
gen 16351
mp 985 16307 16352
intro 16353
dne 16354
intro 16355
gen 16356
intro 16357
gen 16358
mp 16288 16296 16359
mp 992 16284 16360
intro 16361
imp 16123 89
= 112 646
imp 16364 89
imp 5510 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
= 127 11226
imp 16371 89
imp 5435 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
spec 16375 1 2667
= 590 289
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 287 16383
imp 16384 89
imp 14503 16385
imp 1116 16386
all 16387
all 16388
imp 16389 14527
imp 16390 89
imp 16391 89
imp 14496 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
spec 5508 17 2667
= 280 14552
imp 16399 89
all 16400
imp 16401 89
+ 14557 278
= 446 16403
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 16402 16408
imp 16409 89
imp 822 16410
imp 948 16411
all 16412
all 16413
imp 16414 14436
imp 16415 89
imp 16416 89
imp 14550 16417
imp 16418 89
spec 16395 5 2667
+ 15900 1
= 16421 14591
imp 16422 89
all 16423
imp 16424 89
+ 14596 2183
= 590 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16425 16431
imp 16432 89
imp 14589 16433
imp 9745 16434
= 280 14612
imp 16436 89
all 16437
imp 16438 89
+ 14617 278
= 597 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16439 16445
imp 16446 89
imp 606 16447
imp 14610 16448
all 16449
spec 16450 5 2667
spec 16435 1 16451
mp 2759 16452 14645
mp 822 16453 2667
intro 16454
intro 16455
gen 16456
gen 16457
mp 16414 2667 16458
mp 14435 16459 2667
intro 16460
mp 16416 14576 16461
intro 16462
mp 16419 16420 16463
intro 16464
mp 16397 16398 16465
intro 16466
mp 5510 2667 16467
+ 953 1
= 16469 14663
imp 16470 89
all 16471
imp 16472 89
+ 14668 952
= 112 16474
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16473 16479
imp 16480 89
spec 14718 646 14787
mp 14688 16482 2667
+ 1121 1
= 16484 14690
imp 16485 89
all 16486
imp 16487 89
+ 14695 1120
= 127 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16488 16494
imp 16495 89
imp 14807 16496
imp 14793 16497
imp 2759 16411
all 16499
spec 16500 127 2667
spec 16498 1 16501
mp 3576 16502 3646
mp 14435 16503 2667
mp 16481 16483 16504
mp 16364 16468 16505
intro 16506
mp 16367 16378 16507
intro 16508
mp 16377 2667 16509
intro 16510
gen 16511
mp 14437 14451 16512
intro 16513
dne 16514
intro 16515
mp 934 2667 14842
intro 16517
dne 16518
mp 932 16516 16519
intro 16520
mp 855 2667 2667
intro 16522
intro 16523
mp 934 2667 16524
intro 16525
dne 16526
mp 855 16521 16527
intro 16528
mp 935 2667 2667
intro 16530
intro 16531
mp 937 2667 16532
intro 16533
dne 16534
mp 935 16529 16535
intro 16536
mp 937 2667 14866
intro 16538
dne 16539
mp 258 16537 16540
intro 16541
mp 938 16542 2667
mp 16370 2667 16543
intro 16544
gen 16545
mp 940 2667 16546
intro 16547
dne 16548
mp 16363 2667 16549
intro 16550
gen 16551
mp 943 2667 16552
intro 16553
dne 16554
intro 16555
gen 16556
gen 16557
mp 989 16362 16558
intro 16559
mp 907 2667 14977
intro 16561
dne 16562
mp 905 14974 16563
intro 16564
mp 300 2667 2667
intro 16566
intro 16567
mp 907 2667 16568
intro 16569
dne 16570
mp 300 16565 16571
intro 16572
mp 908 2667 2667
intro 16574
intro 16575
mp 910 2667 16576
intro 16577
dne 16578
mp 908 16573 16579
intro 16580
mp 910 2667 14866
intro 16582
dne 16583
mp 258 16581 16584
intro 16585
mp 911 16586 2667
mp 14892 2667 16587
intro 16588
gen 16589
mp 913 2667 16590
intro 16591
dne 16592
mp 14891 2667 16593
intro 16594
gen 16595
mp 916 2667 16596
intro 16597
dne 16598
intro 16599
gen 16600
mp 920 16560 16601
intro 16602
imp 944 89
all 16604
imp 16605 89
imp 892 16606
all 16607
imp 917 89
all 16609
imp 16610 89
ind 892
spec 16609 51 2667
mp 312 16613 2667
intro 16614
mp 16611 16612 16615
imp 16095 89
all 16617
imp 16618 89
spec 16617 58 2667
s 5439
+ 16621 1
= 16622 2764
imp 16623 89
all 16624
imp 16625 89
+ 2769 5439
= 17 16627
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 16626 16632
imp 16633 89
imp 16634 89
imp 16060 16635
imp 16636 89
imp 16637 89
imp 258 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 978 16646
spec 888 5 2667
spec 16647 1 16648
mp 847 16649 2667
mp 886 16620 16650
intro 16651
mp 16619 2667 16652
intro 16653
gen 16654
mp 891 2667 16655
intro 16656
dne 16657
intro 16658
gen 16659
mp 16608 16616 16660
mp 893 16603 16661
intro 16662
* 638 127
s 16664
+ 16665 1
= 16666 2764
imp 16667 89
all 16668
imp 16669 89
+ 2769 16664
= 17 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16670 16676
imp 16677 89
imp 16678 89
imp 16060 16679
imp 16680 89
imp 16681 89
imp 258 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
* 848 446
s 16691
+ 16692 1
= 16693 3286
imp 16694 89
all 16695
imp 16696 89
+ 3291 16691
= 17 16698
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
imp 16697 16703
imp 16704 89
imp 16705 89
imp 16126 16706
imp 16707 89
imp 16708 89
imp 258 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
= 7 459
imp 16718 89
all 16719
imp 16720 89
* 1 459
+ 16722 5
= 590 16723
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 16721 16728
imp 16729 89
imp 16730 277
imp 3280 16731
all 16732
all 16733
imp 16734 89
imp 16705 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 606 277
imp 14610 16743
all 16744
all 16745
imp 16746 89
imp 16196 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
* 380 17
= 798 767
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 764 16761
imp 16762 89
imp 16763 277
imp 758 16764
all 16765
all 16766
imp 16767 89
imp 754 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
all 16776
all 16777
spec 790 5 2667
spec 16778 1 16779
spec 788 380 16780
spec 16755 16756 16781
* 1022 590
s 16783
+ 16784 1
= 16785 16183
imp 16786 89
all 16787
imp 16788 89
+ 16188 16783
= 17 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16789 16795
imp 16796 89
imp 16797 89
imp 16181 16798
imp 16799 89
imp 16800 89
imp 258 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
* 1222 597
s 16810
+ 16811 1
= 16812 9820
imp 16813 89
all 16814
imp 16815 89
+ 9825 16810
= 17 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 16816 16822
imp 16823 89
imp 16824 89
imp 9818 16825
imp 16826 89
imp 16827 89
imp 258 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
= 112 251
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 249 16841
imp 16842 89
= 446 289
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
imp 287 16848
imp 16849 89
imp 14444 16850
imp 14610 16851
all 16852
all 16853
= 112 16790
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16789 16859
imp 16860 89
imp 16861 89
imp 16854 16862
imp 16863 89
imp 16864 89
imp 16843 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
spec 16834 5 2667
spec 16868 1 2667
= 243 14919
imp 16873 89
all 16874
imp 16875 89
+ 14924 51
= 127 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 16876 16882
imp 16883 89
= 313 1022
imp 16885 89
all 16886
imp 16887 89
s 4700
= 7 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 5
= 446 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
imp 16902 14916
imp 16888 16903
spec 16733 0 2667
spec 16904 51 16905
spec 317 446 2667
mp 3588 16906 16907
mp 16884 16908 2667
mp 258 2667 16909
= 5 597
imp 16911 89
* 281 446
s 16913
= 280 16914
imp 16915 89
all 16916
imp 16917 89
* 1 16914
+ 16919 278
= 590 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16918 16925
imp 16926 89
= 9801 1222
imp 16928 89
all 16929
imp 16930 89
= 8929 1187
imp 16932 89
all 16933
imp 16934 89
* 8928 590
s 16936
= 7 16937
imp 16938 89
all 16939
imp 16940 89
* 1 16937
+ 16942 5
= 597 16943
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 16941 16948
imp 16949 89
* 8928 127
s 16951
= 7 16952
imp 16953 89
all 16954
imp 16955 89
* 1 16952
+ 16957 5
= 446 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 16956 16963
imp 16964 89
imp 16950 16965
imp 16935 16966
imp 774 16730
imp 9815 16968
all 16969
spec 16970 6 2667
spec 16967 58 16971
= 8929 6
imp 16973 89
all 16974
imp 16975 89
imp 14326 16976
spec 175 6 2667
spec 16977 597 16978
mp 1116 16979 2667
mp 16931 16972 16980
= 740 798
imp 16982 89
all 16983
imp 16984 89
* 380 590
s 16986
= 7 16987
imp 16988 89
all 16989
imp 16990 89
* 1 16987
+ 16992 5
= 597 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16991 16998
imp 16999 89
= 16421 16937
imp 17001 89
all 17002
imp 17003 89
+ 16942 2183
= 597 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17004 17010
imp 17011 89
imp 17000 17012
imp 16985 17013
* 281 597
s 17015
= 280 17016
imp 17017 89
all 17018
imp 17019 89
* 1 17016
+ 17021 278
= 765 17022
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17020 17027
imp 17028 89
imp 774 17029
imp 1218 17030
all 17031
spec 17032 5 2667
spec 17014 1 17033
mp 1116 17034 2667
all 16970
imp 2022 808
all 17037
all 17038
= 740 1187
imp 17040 89
all 17041
imp 17042 89
imp 699 17000
imp 17043 17044
imp 17039 17045
* 168 798
s 17047
= 7 17048
imp 17049 89
all 17050
imp 17051 89
* 1 17048
+ 17053 5
= 1036 17054
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 17052 17059
imp 17060 89
imp 17061 774
imp 1843 17062
all 17063
all 17064
imp 16730 774
imp 9815 17066
imp 17065 17067
all 17068
* 168 1036
s 17070
= 7 17071
imp 17072 89
all 17073
imp 17074 89
* 1 17071
+ 17076 5
= 1179 17077
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17075 17082
imp 17083 89
imp 17084 807
imp 589 17085
all 17086
all 17087
imp 606 807
imp 815 17089
imp 17088 17090
all 17091
all 17092
* 168 1179
s 17094
= 7 17095
imp 17096 89
all 17097
imp 17098 89
* 1 17095
+ 17100 5
= 1084 17101
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 17099 17106
imp 17107 89
= 1036 599
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 596 17113
imp 17114 89
imp 17108 17115
imp 589 17116
all 17117
all 17118
= 765 718
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 716 17124
imp 17125 89
imp 17126 17061
imp 815 17127
imp 17119 17128
all 17129
all 17130
all 17131
* 168 1084
s 17133
= 7 17134
imp 17135 89
all 17136
imp 17137 89
* 1 17134
+ 17139 5
= 1047 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 17138 17145
imp 17146 89
imp 17147 606
imp 589 17148
all 17149
all 17150
imp 822 17084
imp 815 17152
imp 17151 17153
all 17154
all 17155
all 17156
all 17157
= 1076 800
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 797 17163
imp 17164 89
imp 17165 606
imp 589 17166
all 17167
all 17168
= 1084 599
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 596 17174
imp 17175 89
imp 822 17176
imp 815 17177
imp 17169 17178
all 17179
all 17180
all 17181
all 17182
all 17183
spec 831 446 2667
spec 17184 127 17185
spec 17158 112 17186
spec 17132 17 17187
spec 17093 1022 17188
spec 17069 5 17189
spec 17046 1 17190
mp 17036 17191 2667
mp 3280 17192 2667
mp 277 17193 2667
mp 16730 17035 17194
mp 16927 16981 17195
intro 17196
= 25 765
imp 17198 89
all 17199
imp 17200 89
imp 3030 89
imp 17202 14326
imp 121 17203
spec 210 5 2667
spec 17204 597 17205
= 740 6
imp 17207 89
all 17208
imp 17209 89
imp 17210 121
spec 349 5 2667
spec 17211 597 17212
mp 3280 17213 2667
mp 17201 17206 17214
mp 16912 17215 2667
mp 1116 17197 17216
mp 296 2667 17217
intro 17218
* 6 17
s 17220
+ 17221 1
s 6
* 17223 127
s 17224
= 17222 17225
imp 17226 89
all 17227
imp 17228 89
* 1 17225
+ 17230 17220
= 446 17231
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
imp 17229 17236
imp 17237 89
subst 2907 5 597 2667 3233
+ 1189 1
* 2026 127
s 17241
= 17240 17242
imp 17243 89
all 17244
imp 17245 89
* 1 17242
+ 17247 1188
= 446 17248
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
imp 17246 17253
imp 17254 89
= 7 11230
imp 17256 89
all 17257
imp 17258 89
* 1 11230
+ 17260 5
= 127 17261
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
imp 17259 17266
imp 17267 89
= 1023 11230
imp 17269 89
all 17270
imp 17271 89
+ 17260 597
= 127 17273
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 17272 17278
imp 17279 89
= 6087 11256
imp 17281 89
all 17282
imp 17283 89
* 1 11256
+ 17285 765
= 446 17286
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
imp 17284 17291
imp 17292 89
= 7 11256
imp 17294 89
all 17295
imp 17296 89
+ 17285 5
= 446 17298
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 17297 17303
imp 17304 89
imp 17305 15733
imp 17293 17306
= 169 6025
imp 17308 89
all 17309
imp 17310 89
* 1 6025
+ 17312 17
= 590 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
= 7 6025
imp 17321 89
all 17322
imp 17323 89
+ 17312 5
= 590 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17324 17330
imp 17331 89
imp 17332 104
imp 17320 17333
all 17334
= 169 16987
imp 17336 89
all 17337
imp 17338 89
+ 16992 17
= 597 17340
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 17339 17345
imp 17346 89
imp 17000 104
imp 17347 17348
all 17349
all 17350
= 765 540
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 538 17356
imp 17357 89
= 765 692
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 691 17363
imp 17364 89
imp 17365 104
imp 17358 17366
all 17367
all 17368
all 17369
spec 705 112 2667
spec 17370 17 17371
spec 17351 597 17372
spec 17335 590 17373
spec 17307 1 17374
* 1222 446
s 17376
= 1023 17377
imp 17378 89
all 17379
imp 17380 89
* 1 17377
+ 17382 597
= 590 17383
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
imp 17381 17388
imp 17389 89
= 6087 1222
imp 17391 89
all 17392
imp 17393 89
= 6203 1187
imp 17395 89
all 17396
imp 17397 89
* 1187 590
s 17399
= 7 17400
imp 17401 89
all 17402
imp 17403 89
* 1 17400
+ 17405 5
= 597 17406
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
imp 17404 17411
imp 17412 89
imp 17413 17305
imp 17398 17414
spec 16970 597 2667
spec 17415 590 17416
spec 92 1022 2667
mp 17394 17417 17418
mp 17390 17419 2667
mp 17280 17375 17420
= 169 503
imp 17422 89
all 17423
imp 17424 89
* 1 503
+ 17426 17
= 446 17427
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
imp 17425 17432
imp 17433 89
subst 17434 5 597 2667 2667
mp 17268 17421 17435
subst 17255 590 1 17436 2667
subst 17238 597 5 17239 17437
mp 296 2667 17438
intro 17439
mp 16912 17219 17440
intro 17441
dne 17442
intro 17443
intro 17444
gen 17445
gen 17446
mp 16126 2667 17447
mp 16705 17448 2667
intro 17449
mp 16708 16910 17450
intro 17451
mp 16711 16872 17452
intro 17453
mp 16870 16871 17454
intro 17455
intro 17456
mp 16734 2667 2667
intro 17458
intro 17459
mp 16736 2667 17460
intro 17461
dne 17462
mp 16734 17457 17463
intro 17464
mp 16705 2667 2667
intro 17466
intro 17467
mp 16736 2667 17468
intro 17469
dne 17470
mp 16705 17465 17471
intro 17472
mp 16737 17473 2667
mp 16836 2667 17474
intro 17475
gen 17476
mp 16739 2667 17477
intro 17478
dne 17479
mp 16809 2667 17480
intro 17481
gen 17482
mp 16742 16782 17483
intro 17484
dne 17485
intro 17486
mp 754 2667 2667
intro 17488
intro 17489
mp 837 2667 17490
intro 17491
dne 17492
mp 754 17487 17493
intro 17494
mp 835 2667 2667
intro 17496
intro 17497
mp 837 2667 17498
intro 17499
dne 17500
mp 835 17495 17501
intro 17502
mp 838 2667 2667
intro 17504
intro 17505
mp 840 2667 17506
intro 17507
dne 17508
mp 838 17503 17509
intro 17510
mp 840 2667 14866
intro 17512
dne 17513
mp 258 17511 17514
intro 17515
mp 841 17516 2667
mp 16717 2667 17517
intro 17518
gen 17519
mp 843 2667 17520
intro 17521
dne 17522
mp 16690 2667 17523
intro 17524
gen 17525
mp 846 2667 17526
intro 17527
dne 17528
intro 17529
gen 17530
gen 17531
mp 889 16663 17532
intro 17533
* 380 597
s 17535
= 7 17536
imp 17537 89
all 17538
imp 17539 89
* 1 17536
+ 17541 5
= 765 17542
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 17540 17547
imp 17548 89
imp 17549 89
all 17550
imp 807 89
all 17552
imp 17553 89
= 1036 270
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 268 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
all 17564
spec 417 590 2667
spec 17565 446 17566
spec 17554 5 17567
= 169 17536
imp 17569 89
all 17570
imp 17571 89
+ 17541 17
= 765 17573
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
imp 17572 17578
imp 17579 89
* 636 765
s 17581
= 7 17582
imp 17583 89
all 17584
imp 17585 89
* 1 17582
+ 17587 5
= 798 17588
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 17586 17593
imp 17594 89
* 636 590
s 17596
= 169 17597
imp 17598 89
all 17599
imp 17600 89
* 1 17597
+ 17602 17
= 597 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 17601 17608
imp 17609 89
= 7 17597
imp 17611 89
all 17612
imp 17613 89
+ 17602 5
= 597 17615
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 17614 17620
imp 17621 89
imp 17622 104
imp 17610 17623
* 638 597
s 17625
= 169 17626
imp 17627 89
all 17628
imp 17629 89
* 1 17626
+ 17631 17
= 765 17632
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 17630 17637
imp 17638 89
= 7 17626
imp 17640 89
all 17641
imp 17642 89
+ 17631 5
= 765 17644
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
imp 17643 17649
imp 17650 89
imp 17651 104
imp 17639 17652
all 17653
* 380 765
s 17655
= 169 17656
imp 17657 89
all 17658
imp 17659 89
* 1 17656
+ 17661 17
= 798 17662
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 17660 17667
imp 17668 89
= 7 17656
imp 17670 89
all 17671
imp 17672 89
+ 17661 5
= 798 17674
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
imp 17673 17679
imp 17680 89
imp 17681 104
imp 17669 17682
all 17683
all 17684
= 1036 540
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
imp 538 17690
imp 17691 89
= 1036 692
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 691 17697
imp 17698 89
imp 17699 104
imp 17692 17700
all 17701
all 17702
all 17703
spec 705 446 2667
spec 17704 127 17705
spec 17685 17 17706
spec 17654 1 17707
spec 17624 5 17708
imp 17595 17622
imp 1837 17710
imp 758 17062
all 17712
spec 17713 17 2667
spec 17711 1 17714
mp 2016 17715 2667
mp 17549 17716 2667
mp 14589 17709 17717
mp 14760 17718 2667
subst 17595 1 5 17719 2667
mp 17580 2667 17720
intro 17721
gen 17722
mp 17551 17568 17723
intro 17724
dne 17725
intro 17726
intro 17727
intro 17728
gen 17729
gen 17730
gen 17731
gen 17732
gen 17733
gen 17734
gen 17735
mp 832 17534 17736
intro 17737
imp 445 365
imp 326 17739
all 17740
+ 446 17
+ 17742 1
= 17743 5
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
imp 17741 17748
imp 17749 89
imp 17750 89
imp 326 17751
imp 17752 89
imp 17753 89
all 17754
+ 1312 1
= 17756 5
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
imp 368 17761
imp 17762 89
imp 17763 89
imp 326 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
spec 378 113 2667
spec 17769 5 17770
imp 807 277
imp 948 17772
all 17773
all 17774
imp 17775 89
imp 1004 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 774 725
imp 758 17785
all 17786
all 17787
imp 17788 89
all 17789
imp 5417 365
imp 326 17791
all 17792
imp 807 725
imp 948 17794
all 17795
all 17796
imp 17797 89
all 17798
imp 17799 89
imp 3486 17800
imp 17793 17801
imp 326 17802
imp 17061 725
imp 589 17804
all 17805
all 17806
imp 17807 89
all 17808
imp 17809 89
imp 15284 17810
imp 368 17811
imp 326 17812
all 17813
= 1179 599
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
imp 596 17819
imp 17820 89
imp 17821 725
imp 589 17822
all 17823
all 17824
imp 17825 89
all 17826
imp 17827 89
imp 14638 17828
imp 368 17829
imp 326 17830
all 17831
all 17832
spec 738 127 2667
spec 17833 112 17834
spec 17814 17 17835
spec 17803 1 17836
mp 326 17837 2667
mp 17741 17838 2667
= 2422 17742
imp 17840 89
all 17841
imp 17842 89
= 1030 1312
imp 17844 89
all 17845
imp 17846 89
imp 17760 3486
imp 17847 17848
= 3953 17
imp 17850 89
all 17851
imp 17852 89
imp 108 15284
imp 17853 17854
all 17855
spec 125 127 2667
spec 17856 5970 17857
spec 17849 1 17858
= 5970 5970
spec 17841 5 2667
refl 5970
law 17862
mp 17860 17861 17863
intro 17864
mp 17843 17859 17865
mp 17747 17866 2667
mp 3476 17839 17867
imp 17061 277
imp 1116 17869
all 17870
all 17871
imp 17872 89
imp 10880 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
= 637 16621
imp 17882 89
all 17883
imp 17884 89
* 1 16621
+ 17886 127
= 5 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 17885 17892
imp 17893 89
= 127 16723
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
imp 16721 17899
imp 17900 89
= 112 16723
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 16721 17906
imp 17907 89
imp 17901 17908
imp 948 17909
all 17910
all 17911
imp 17912 89
imp 17894 17913
imp 17914 89
imp 17915 89
all 17916
imp 5417 494
imp 326 17918
all 17919
= 8 590
imp 17921 89
all 17922
imp 17923 89
imp 17924 575
imp 326 17925
all 17926
s 5442
= 169 17928
imp 17929 89
all 17930
imp 17931 89
* 1 17928
+ 17933 17
= 5 17934
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 17932 17939
imp 17940 89
= 446 599
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 596 17946
imp 17947 89
imp 17948 613
imp 1116 17949
all 17950
all 17951
imp 17952 89
imp 17941 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 361 17958
imp 17927 17959
imp 571 17960
imp 361 450
imp 326 17962
all 17963
= 5 14753
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
imp 14752 17969
imp 17970 89
= 590 767
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 764 17976
imp 17977 89
= 112 767
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
imp 764 17983
imp 17984 89
imp 17978 17985
imp 589 17986
all 17987
all 17988
imp 17989 89
imp 17971 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 445 17995
imp 17964 17996
imp 441 17997
all 17998
spec 629 1 2667
spec 628 5 18000
spec 17999 112 18001
spec 17961 17 18002
mp 322 18003 2667
mp 17920 18004 2667
= 17756 17
imp 18006 89
all 18007
imp 18008 89
= 113 1312
imp 18010 89
all 18011
imp 18012 89
= 128 6934
imp 18014 89
all 18015
imp 18016 89
+ 6934 1
= 18018 5
imp 18019 89
all 18020
imp 18021 89
imp 18022 710
imp 18017 18023
= 2422 17
imp 18025 89
all 18026
imp 18027 89
imp 108 3476
imp 18028 18029
all 18030
spec 125 17 2667
spec 18031 17742 18032
spec 18024 5 18033
+ 17 446
= 18035 17742
spec 18011 446 2667
spec 8540 446 8541
mp 18036 18037 18038
intro 18039
mp 18013 18034 18040
mp 18009 18041 2667
mp 117 18005 18042
= 3589 1462
imp 18044 89
all 18045
imp 18046 89
+ 1467 590
= 17 18048
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
imp 18047 18053
imp 18054 89
imp 17084 277
imp 1457 18056
all 18057
all 18058
imp 18059 89
imp 18055 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
spec 18066 1 2667
imp 807 17908
imp 948 18070
all 18071
all 18072
imp 18073 89
imp 17894 18074
imp 18075 89
spec 17876 17 2667
mp 17894 2667 2667
= 446 16993
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
imp 16991 18083
imp 18084 89
= 127 16993
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
imp 16991 18090
imp 18091 89
imp 18085 18092
imp 9712 18093
= 446 767
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
imp 764 18099
imp 18100 89
imp 17978 18101
imp 1457 18102
all 18103
spec 18104 5 2667
spec 18094 1 18105
mp 948 18106 2667
* 380 798
s 18108
= 7 18109
imp 18110 89
all 18111
imp 18112 89
* 1 18109
+ 18114 5
= 1036 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
imp 18113 18120
imp 18121 89
imp 18122 18085
imp 9712 18123
imp 17084 17978
imp 1457 18125
all 18126
spec 18127 5 2667
spec 18124 1 18128
mp 948 18129 2667
mp 807 18130 2667
mp 17901 18107 18131
intro 18132
intro 18133
gen 18134
gen 18135
mp 18073 18078 18136
intro 18137
mp 18076 18077 18138
intro 18139
mp 17878 18069 18140
intro 18141
intro 18142
mp 17912 2667 2667
intro 18144
intro 18145
mp 17914 2667 18146
intro 18147
dne 18148
mp 17912 18143 18149
intro 18150
intro 18078
intro 18152
mp 17914 2667 18153
intro 18154
dne 18155
mp 17894 18151 18156
intro 18157
mp 17915 18158 2667
mp 18068 2667 18159
intro 18160
gen 18161
mp 17917 18043 18162
intro 18163
dne 18164
mp 17881 2667 18165
intro 18166
gen 18167
mp 17790 17868 18168
intro 18169
dne 18170
intro 18171
mp 17747 2667 2667
intro 18173
intro 18174
mp 17749 2667 18175
intro 18176
dne 18177
mp 17747 18172 18178
intro 18179
mp 17741 2667 2667
intro 18181
intro 18182
mp 17749 2667 18183
intro 18184
dne 18185
mp 17741 18180 18186
intro 18187
mp 17750 2667 2667
intro 18189
intro 18190
mp 17752 2667 18191
intro 18192
dne 18193
mp 17750 18188 18194
intro 18195
mp 326 2667 2667
intro 18197
intro 18198
mp 17752 2667 18199
intro 18200
dne 18201
mp 326 18196 18202
intro 18203
mp 17753 18204 2667
mp 17784 2667 18205
intro 18206
gen 18207
mp 17755 17771 18208
intro 18209
dne 18210
gen 18211
gen 18212
gen 18213
gen 18214
mp 791 17738 18215
intro 18216
= 169 127
imp 18218 89
all 18219
imp 18220 89
imp 774 17908
imp 18221 18222
all 18223
all 18224
imp 18225 89
all 18226
imp 18227 89
imp 361 18228
all 18229
spec 18229 5 2667
spec 92 5 2667
mp 10831 18231 18232
intro 18233
= 169 636
imp 18235 89
all 18236
imp 18237 89
imp 18238 18222
all 18239
all 18240
imp 18241 89
all 18242
imp 18243 89
imp 501 18244
imp 18229 18245
all 18246
imp 262 726
all 18248
all 18249
imp 18250 89
all 18251
imp 18252 89
imp 15026 18253
ind 18229
= 0 270
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
imp 268 18260
imp 18261 89
imp 16730 18262
imp 262 18263
all 18264
all 18265
spec 18251 0 2667
imp 97 14326
imp 15059 18268
spec 14331 0 14332
spec 18269 5 18270
mp 262 18271 2667
spec 97 5 2667
mp 15026 18272 18273
mp 10826 14322 18274
intro 18275
dne 18276
intro 18277
intro 18278
gen 18279
gen 18280
mp 18266 18267 18281
intro 18282
intro 18283
mp 18254 18255 18284
mp 361 2667 2667
= 169 638
imp 18287 89
all 18288
imp 18289 89
imp 807 613
imp 18290 18291
all 18292
all 18293
imp 18294 89
all 18295
imp 18296 89
imp 17000 89
all 18298
imp 774 89
all 18300
imp 18301 89
= 798 270
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
imp 268 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
all 18312
spec 417 446 2667
spec 18313 127 18314
spec 18302 5 18315
imp 17061 17985
imp 852 18317
all 18318
all 18319
imp 18320 89
all 18321
imp 18322 89
* 636 446
s 18324
= 169 18325
imp 18326 89
all 18327
imp 18328 89
* 1 18325
+ 18330 17
= 5 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 18329 18336
imp 18337 89
imp 18101 17985
imp 758 18339
all 18340
all 18341
imp 18342 89
imp 18338 18343
imp 18344 89
imp 18345 89
all 18346
= 313 446
imp 18348 89
all 18349
imp 18350 89
= 59 590
imp 18352 89
all 18353
imp 18354 89
imp 5417 18355
imp 326 18356
all 18357
* 638 590
s 18359
= 169 18360
imp 18361 89
all 18362
imp 18363 89
* 1 18360
+ 18365 17
= 5 18366
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
imp 18364 18371
imp 18372 89
= 590 800
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
imp 797 18378
imp 18379 89
= 112 800
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 797 18385
imp 18386 89
imp 18380 18387
imp 948 18388
all 18389
all 18390
imp 18391 89
imp 18373 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 5417 18397
imp 18358 18398
imp 18351 18399
= 313 590
imp 18401 89
all 18402
imp 18403 89
= 59 597
imp 18405 89
all 18406
imp 18407 89
imp 361 18408
imp 326 18409
all 18410
= 5 17573
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 17572 18416
imp 18417 89
= 597 17054
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
imp 17052 18423
imp 18424 89
= 112 17054
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
imp 17052 18430
imp 18431 89
imp 18425 18432
imp 589 18433
all 18434
all 18435
imp 18436 89
imp 18418 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 17924 18442
imp 18411 18443
imp 18404 18444
all 18445
= 765 599
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 596 18451
imp 18452 89
imp 18453 613
imp 589 18454
all 18455
all 18456
imp 18457 89
imp 585 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
imp 361 18463
imp 578 18464
imp 571 18465
all 18466
all 18467
spec 629 5 2667
spec 18468 112 18469
spec 18446 17 18470
spec 18400 1 18471
mp 441 18472 2667
= 8 597
imp 18474 89
all 18475
imp 18476 89
imp 18477 18355
imp 326 18478
spec 18479 1 2667
mp 326 18480 2667
imp 3476 108
imp 9206 18482
spec 125 1 2667
spec 124 112 18484
spec 18483 446 18485
mp 445 18486 2667
mp 9448 18487 2667
mp 17924 18481 18488
intro 18489
intro 18490
gen 18491
mp 453 18473 18492
= 3953 127
imp 18494 89
all 18495
imp 18496 89
imp 14638 108
imp 17201 18498
spec 124 590 18484
spec 18499 112 18500
* 636 597
s 18502
= 7 18503
imp 18504 89
all 18505
imp 18506 89
* 1 18503
+ 18508 5
= 765 18509
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
imp 18507 18514
imp 18515 89
= 8 765
imp 18517 89
all 18518
imp 18519 89
imp 18516 18520
= 8 798
imp 18522 89
all 18523
imp 18524 89
imp 807 18525
all 18526
= 8 1036
imp 18528 89
all 18529
imp 18530 89
imp 17561 18531
all 18532
all 18533
spec 634 590 2667
spec 18534 446 18535
spec 18527 17 18536
spec 18521 1 18537
mp 17000 18538 2667
mp 18477 18501 18539
mp 18497 18540 2667
mp 445 18493 18541
imp 17084 18387
imp 2759 18543
all 18544
all 18545
imp 18546 89
all 18547
imp 18548 89
spec 18547 1 2667
= 5 446
imp 18551 89
= 740 597
imp 18553 89
all 18554
imp 18555 89
= 590 17674
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
imp 17673 18561
imp 18562 89
= 127 17674
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
imp 17673 18568
imp 18569 89
imp 18563 18570
imp 18556 18571
= 446 17054
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
imp 17052 18577
imp 18578 89
imp 18425 18579
imp 1116 18580
all 18581
spec 18582 5 2667
spec 18572 1 18583
mp 758 18584 2667
* 380 1036
s 18586
= 7 18587
imp 18588 89
all 18589
imp 18590 89
* 1 18587
+ 18592 5
= 1179 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 18591 18598
imp 18599 89
imp 18600 18563
imp 18556 18601
imp 17108 18425
imp 1116 18603
all 18604
spec 18605 5 2667
spec 18602 1 18606
mp 758 18607 2667
mp 17061 18608 2667
mp 18101 18585 18609
intro 18610
spec 17204 446 17205
spec 17211 446 17212
mp 852 18613 2667
mp 8373 18612 18614
mp 18552 18615 2667
mp 758 18611 18616
mp 17985 2667 18617
intro 18618
* 6 765
s 18620
= 169 18621
imp 18622 89
all 18623
imp 18624 89
* 1 18621
+ 18626 17
= 127 18627
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
imp 18625 18632
imp 18633 89
subst 2907 5 446 2667 3233
* 848 798
s 18636
= 7 18637
imp 18638 89
all 18639
imp 18640 89
* 1 18637
+ 18642 5
= 1036 18643
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
imp 18641 18648
imp 18649 89
* 1022 765
s 18651
= 7 18652
imp 18653 89
all 18654
imp 18655 89
* 1 18652
+ 18657 5
= 127 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 18656 18663
imp 18664 89
= 637 18637
imp 18666 89
all 18667
imp 18668 89
+ 18642 127
= 1036 18670
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
imp 18669 18675
imp 18676 89
* 1022 1036
s 18678
= 1046 18679
imp 18680 89
all 18681
imp 18682 89
* 1 18679
+ 18684 446
= 1179 18685
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 18683 18690
imp 18691 89
= 7 18679
imp 18693 89
all 18694
imp 18695 89
+ 18684 5
= 1179 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 18696 18702
imp 18703 89
imp 18704 14716
imp 18692 18705
* 1222 1179
s 18707
= 169 18708
imp 18709 89
all 18710
imp 18711 89
* 1 18708
+ 18713 17
= 1084 18714
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
imp 18712 18719
imp 18720 89
= 7 18708
imp 18722 89
all 18723
imp 18724 89
+ 18713 5
= 1084 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
imp 18725 18731
imp 18732 89
imp 18733 104
imp 18721 18734
all 18735
* 380 1084
s 18737
= 169 18738
imp 18739 89
all 18740
imp 18741 89
* 1 18738
+ 18743 17
= 1047 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18742 18749
imp 18750 89
= 7 18738
imp 18752 89
all 18753
imp 18754 89
+ 18743 5
= 1047 18756
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 18755 18761
imp 18762 89
imp 18763 104
imp 18751 18764
all 18765
all 18766
= 1076 540
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
imp 538 18772
imp 18773 89
= 1076 692
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
imp 691 18779
imp 18780 89
imp 18781 104
imp 18774 18782
all 18783
all 18784
all 18785
spec 705 798 2667
spec 18786 765 18787
spec 18767 446 18788
spec 18736 112 18789
spec 18706 1 18790
mp 18677 18791 2667
mp 18650 18792 2667
subst 18665 112 1 18793 2667
intro 18794
* 6 1036
s 18796
= 169 18797
imp 18798 89
all 18799
imp 18800 89
* 1 18797
+ 18802 17
= 1179 18803
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
imp 18801 18808
imp 18809 89
subst 15773 446 5 18635 15834
subst 18810 5 446 18811 2667
mp 18650 18795 18812
subst 18634 446 5 18635 18813
mp 17985 2667 18814
intro 18815
mp 18552 18619 18816
intro 18817
dne 18818
intro 18819
intro 18820
gen 18821
gen 18822
mp 18320 18550 18823
intro 18824
intro 18825
mp 18342 2667 2667
intro 18827
intro 18828
mp 18344 2667 18829
intro 18830
dne 18831
mp 18342 18826 18832
intro 18833
mp 18338 2667 2667
intro 18835
intro 18836
mp 18344 2667 18837
intro 18838
dne 18839
mp 18338 18834 18840
intro 18841
mp 18345 18842 2667
mp 18549 2667 18843
intro 18844
gen 18845
mp 18347 18542 18846
intro 18847
dne 18848
mp 18323 2667 18849
intro 18850
gen 18851
mp 18299 18316 18852
intro 18853
dne 18854
mp 18297 2667 18855
intro 18856
gen 18857
mp 18227 18286 18858
intro 18859
dne 18860
intro 18861
= 25 168
imp 18863 89
all 18864
imp 18865 89
imp 186 108
imp 18866 18867
spec 124 193 18484
spec 18868 17 18869
spec 102 1 2667
mp 102 18870 18871
mp 501 18872 2667
mp 361 18862 18873
intro 18874
intro 18875
gen 18876
mp 18247 18285 18877
mp 18230 18234 18878
intro 18879
intro 18880
intro 18881
gen 18882
gen 18883
gen 18884
gen 18885
mp 739 18217 18886
intro 18887
+ 548 5
= 18889 446
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 691 18894
imp 18895 89
+ 548 17
= 18897 446
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
imp 538 18902
imp 18903 89
= 740 18325
imp 18905 89
all 18906
imp 18907 89
* 18325 1
+ 18909 112
= 18910 590
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18908 18915
imp 18916 89
= 7 18325
imp 18918 89
all 18919
imp 18920 89
+ 18909 5
= 18922 590
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18921 18927
imp 18928 89
imp 18929 3030
imp 18917 18930
* 18360 1
+ 18932 17
= 18933 597
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 18364 18938
imp 18939 89
= 7 18360
imp 18941 89
all 18942
imp 18943 89
+ 18932 5
= 18945 597
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
imp 18944 18950
imp 18951 89
imp 18952 104
imp 18940 18953
all 18954
= 662 765
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
imp 661 18960
imp 18961 89
= 386 765
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
imp 384 18967
imp 18968 89
imp 18969 104
imp 18962 18970
all 18971
all 18972
spec 681 127 2667
spec 18973 263 18974
spec 18955 5 18975
spec 18931 1 18976
+ 18330 5
= 590 18978
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
imp 18921 18983
imp 18984 89
imp 18985 18929
* 592 1
+ 18987 5
= 18988 597
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
imp 596 18993
imp 18994 89
imp 606 18995
all 18996
= 765 270
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
imp 268 19002
imp 19003 89
= 400 765
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
imp 268 19009
imp 19010 89
imp 19004 19011
all 19012
all 19013
spec 686 127 2667
spec 19014 112 19015
spec 18997 17 19016
spec 18986 5 19017
mp 547 19018 2667
mp 18904 18977 19019
spec 18986 1 19017
mp 699 19021 2667
mp 18896 19020 19022
intro 19023
intro 19024
gen 19025
gen 19026
gen 19027
gen 19028
gen 19029
mp 706 18888 19030
intro 19031
mp 268 2667 2667
intro 19033
intro 19034
mp 276 2667 19035
intro 19036
dne 19037
mp 268 2667 19038
mp 274 2667 2667
intro 19040
intro 19041
mp 276 2667 19042
intro 19043
dne 19044
spec 18899 1 2667
* 506 5
+ 19047 17
= 19048 1
subst 15838 127 270 2667 15950
= 19048 42
= 548 539
spec 66 264 2667
spec 19052 1 19053
refl 400
law 19055
subst 19051 399 269 19054 19056
subst 19049 270 127 19050 19057
mp 401 19046 19058
intro 19059
mp 18901 2667 19060
intro 19061
gen 19062
mp 273 19045 19063
intro 19064
dne 19065
mp 404 19039 19066
intro 19067
intro 19068
gen 19069
gen 19070
gen 19071
gen 19072
mp 687 19032 19073
intro 19074
imp 648 89
all 19076
+ 643 17
= 644 19078
= 8571 8539
imp 19080 15462
spec 15934 17 15935
spec 19081 643 19082
+ 11852 127
= 19084 1
+ 11226 112
+ 11852 112
= 19086 19087
imp 361 3030
imp 121 19089
spec 214 5 2667
spec 19090 1 19091
= 740 638
imp 19093 89
all 19094
imp 19095 89
+ 952 112
= 19097 590
+ 11226 127
= 19099 590
imp 19100 204
imp 19098 19101
imp 9510 19102
+ 1120 127
= 19104 597
+ 12333 446
= 19106 597
imp 19107 204
imp 19105 19108
imp 9620 19109
all 19110
= 3589 1222
imp 19112 89
all 19113
imp 19114 89
+ 1461 446
= 19116 765
+ 12075 17
= 19118 765
imp 19119 204
imp 19117 19120
imp 19115 19121
all 19122
all 19123
+ 1223 112
= 19125 798
* 1222 1
+ 19127 17
= 19128 798
imp 19129 204
imp 19126 19130
imp 10379 19131
all 19132
all 19133
all 19134
= 644 1036
= 647 1036
imp 19137 204
imp 19136 19138
imp 642 19139
all 19140
all 19141
all 19142
all 19143
spec 656 446 2667
spec 19144 127 19145
spec 19135 17 19146
spec 19124 112 19147
spec 19111 1 19148
spec 19103 5 19149
mp 19096 19150 2667
mp 648 19151 2667
mp 645 19152 2667
mp 108 19092 19153
= 19084 590
= 19086 590
imp 19156 361
imp 19155 19157
imp 10077 19158
+ 1120 446
= 19160 597
+ 12333 127
= 19162 597
imp 19163 204
imp 19161 19164
imp 10175 19165
all 19166
+ 1461 590
= 19168 765
imp 19169 19120
imp 10277 19170
all 19171
all 19172
spec 19135 112 19146
spec 19173 17 19174
spec 19167 5 19175
spec 19159 1 19176
mp 642 19177 2667
mp 645 19178 2667
mp 648 19179 2667
mp 204 19154 19180
subst 2907 5 1 19181 3233
subst 3239 1 5 19182 3260
refl 19078
law 19184
subst 19088 5 1 19183 19185
= 1 19097
refl 647
law 19188
subst 19187 647 446 2667 19189
subst 15822 647 19078 19186 19190
subst 19085 446 19078 19191 2667
mp 19079 19083 19192
mp 9914 2667 19193
intro 19194
gen 19195
mp 19077 2667 19196
intro 19197
dne 19198
mp 37 2667 19199
intro 19200
gen 19201
mp 665 2667 19202
intro 19203
dne 19204
intro 19205
mp 673 2667 2667
intro 19207
intro 19208
mp 675 2667 19209
intro 19210
dne 19211
mp 673 19206 19212
intro 19213
mp 384 2667 2667
intro 19215
intro 19216
mp 675 2667 19217
intro 19218
dne 19219
mp 384 19214 19220
intro 19221
mp 676 19222 2667
intro 19223
mp 666 2667 2667
intro 19225
intro 19226
mp 668 2667 19227
intro 19228
dne 19229
mp 666 19224 19230
intro 19231
mp 661 2667 2667
intro 19233
intro 19234
mp 668 2667 19235
intro 19236
dne 19237
mp 661 19232 19238
intro 19239
mp 669 19240 2667
intro 19241
intro 19242
gen 19243
gen 19244
gen 19245
gen 19246
mp 682 19075 19247
intro 19248
s 19084
+ 19250 1
= 19251 19084
imp 19252 89
all 19253
imp 19254 89
spec 181 644 2667
+ 19097 1
= 19257 19084
imp 19258 89
all 19259
imp 19260 89
= 19251 19097
imp 19262 89
all 19263
imp 19264 89
+ 11855 446
s 19266
+ 19267 1
+ 8890 127
= 19268 19269
imp 19270 89
all 19271
imp 19272 89
+ 19269 1
= 19274 5
imp 19275 89
all 19276
imp 19277 89
= 19268 5
imp 19279 89
all 19280
imp 19281 89
imp 19278 19282
imp 19273 19283
* 1022 127
+ 19285 590
s 19286
+ 19287 1
= 19288 17
imp 19289 89
all 19290
imp 19291 89
= 19288 5
imp 19293 89
all 19294
imp 19295 89
imp 108 19296
imp 19292 19297
all 19298
s 644
spec 125 19300 2667
spec 19299 647 19301
spec 19284 644 19302
+ 11852 638
+ 19304 1
= 19305 19097
imp 19306 89
all 19307
imp 19308 89
= 19251 19304
imp 19310 89
all 19311
imp 19312 89
+ 11855 848
= 19268 19314
imp 19315 89
all 19316
imp 19317 89
+ 19314 1
= 19319 5
imp 19320 89
all 19321
imp 19322 89
imp 19323 19282
imp 19318 19324
+ 643 636
spec 19299 19326 19301
spec 19325 647 19327
+ 11852 636
+ 19329 1
= 19330 19304
imp 19331 89
all 19332
imp 19333 89
= 19251 19329
imp 19335 89
all 19336
imp 19337 89
+ 11855 638
= 19268 19339
imp 19340 89
all 19341
imp 19342 89
+ 19339 1
= 19344 5
imp 19345 89
all 19346
imp 19347 89
imp 19348 19282
imp 19343 19349
+ 643 380
spec 19299 19351 19301
spec 19350 19326 19352
= 19300 19351
= 19250 1
imp 19355 19282
spec 110 19300 2667
spec 19356 19351 19357
= 1 19329
addS 643 112
law 19360
refl 19351
law 19362
subst 19359 19351 19300 19361 19363
mp 19354 19358 19364
mp 19338 19353 19365
+ 11852 1
= 19367 11852
imp 19368 89
all 19369
imp 19370 89
+ 11855 1
= 19372 11855
imp 19373 89
all 19374
imp 19375 89
+ 11855 5
= 19344 19377
imp 19378 89
all 19379
imp 19380 89
imp 5412 19381
imp 19376 19382
+ 19285 1
= 19384 19285
imp 19385 89
all 19386
imp 19387 89
+ 19285 17
+ 19389 1
+ 19285 5
= 19390 19391
imp 19392 89
all 19393
imp 19394 89
imp 108 19395
imp 19388 19396
all 19397
+ 17376 1
= 19399 112
imp 19400 89
all 19401
imp 19402 89
+ 17376 17
+ 19404 1
= 19405 135
imp 19406 89
all 19407
imp 19408 89
imp 108 19409
imp 19403 19410
all 19411
all 19412
spec 144 643 2667
spec 19413 643 19414
spec 19398 380 19415
spec 19383 636 19416
spec 92 643 2667
mp 19371 19417 19418
mp 642 19419 2667
mp 19334 19366 19420
mp 19313 19328 19421
+ 952 1
= 19423 19097
imp 19424 89
all 19425
imp 19426 89
= 19305 952
imp 19428 89
all 19429
imp 19430 89
= 19319 8890
imp 19432 89
all 19433
imp 19434 89
= 8891 5
imp 19436 89
all 19437
imp 19438 89
imp 19439 19323
imp 19435 19440
+ 19285 1022
+ 19442 1
= 19443 17
imp 19444 89
all 19445
imp 19446 89
= 19443 5
imp 19448 89
all 19449
imp 19450 89
imp 108 19451
imp 19447 19452
all 19453
spec 125 19326 2667
spec 19454 646 19455
spec 19441 647 19456
* 638 168
+ 19458 1
= 19459 952
imp 19460 89
all 19461
imp 19462 89
= 19305 19458
imp 19464 89
all 19465
imp 19466 89
* 848 380
= 19319 19468
imp 19469 89
all 19470
imp 19471 89
+ 19468 1
= 19473 5
imp 19474 89
all 19475
imp 19476 89
imp 19477 19323
imp 19472 19478
* 636 6
spec 19454 19480 19455
spec 19479 646 19481
= 19326 19480
= 19304 1
imp 19484 19323
spec 110 19326 2667
spec 19485 19480 19486
= 1 19458
mulS 636 5
law 19489
refl 19480
law 19491
subst 19488 19480 19326 19490 19492
mp 19483 19487 19493
mp 19467 19482 19494
= 19473 1120
imp 19496 89
all 19497
imp 19498 89
imp 14326 19499
imp 14793 19500
= 1023 1022
imp 19502 89
all 19503
imp 19504 89
= 8903 1461
imp 19506 89
all 19507
imp 19508 89
imp 108 19509
imp 19505 19510
all 19511
* 1222 17
+ 19513 1
= 19514 148
imp 19515 89
all 19516
imp 19517 89
imp 108 19518
imp 9676 19519
all 19520
all 19521
spec 157 636 2667
spec 19522 636 19523
spec 19512 6 19524
spec 19501 1 19525
mp 3576 19526 3646
mp 186 19527 2667
mp 19463 19495 19528
mp 19431 19457 19529
= 647 647
spec 19425 17 2667
mp 19531 19532 19189
intro 19533
mp 19427 19530 19534
mp 19309 19422 19535
mp 19265 19303 19536
= 647 644
= 19097 1
imp 19539 19278
spec 110 647 2667
spec 19540 644 19541
= 1 19084
refl 644
law 19544
subst 19543 644 446 2667 19545
subst 19539 446 644 19546 2667
mp 19538 19542 19547
mp 19261 19537 19548
mp 19255 19256 19549
intro 19550
imp 204 89
spec 236 1 2667
spec 235 5 19553
mp 19552 19554 2667
mp 186 19551 19555
intro 19556
dne 19557
intro 19558
intro 19559
intro 19560
gen 19561
gen 19562
gen 19563
gen 19564
gen 19565
gen 19566
mp 657 19249 19567
intro 19568
+ 5 269
= 19570 127
spec 9204 269 2667
* 5 506
+ 17 19573
= 19574 1
= 25 42
spec 15 5 2667
spec 19576 269 19577
subst 19575 270 127 19050 19578
mp 19571 19572 19579
intro 19580
mp 9206 2667 19581
intro 19582
gen 19583
mp 273 19045 19584
intro 19585
dne 19586
intro 19587
gen 19588
gen 19589
gen 19590
gen 19591
mp 635 19569 19592
intro 19593
* 6 446
s 19595
* 19596 1
* 18325 17
s 19598
= 19597 19599
imp 19600 89
all 19601
imp 19602 89
imp 10657 19603
all 19604
imp 19605 89
all 19606
imp 204 450
imp 326 19608
all 19609
* 6 590
s 19611
* 19612 1
* 16987 17
s 19614
= 19613 19615
imp 19616 89
all 19617
imp 19618 89
imp 501 19619
all 19620
imp 19621 89
all 19622
imp 19623 89
imp 19610 19624
imp 441 19625
spec 520 17 2667
spec 19626 5 19627
mp 571 19628 2667
mp 578 19629 2667
+ 18330 112
= 5 19631
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
imp 18908 19636
imp 19637 89
imp 774 17985
imp 758 19639
all 19640
all 19641
imp 19642 89
imp 19638 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
s 19047
* 505 446
+ 19650 17
* 19649 19651
+ 446 19652
= 19653 540
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
imp 538 19658
imp 19659 89
* 18360 112
s 19661
* 18359 597
+ 19663 127
* 19662 19664
+ 597 19665
= 19666 599
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 596 19671
imp 19672 89
imp 606 19673
imp 589 19674
all 19675
all 19676
imp 19677 89
imp 19660 19678
imp 19679 89
s 399
* 263 127
+ 19682 5
* 19681 19683
+ 127 19684
spec 19646 19685 2667
= 25 505
imp 19687 89
all 19688
imp 19689 89
imp 121 17210
spec 175 5 2667
spec 19691 263 19692
= 128 505
imp 19694 89
all 19695
imp 19696 89
imp 3476 121
imp 9417 19698
= 128 17
imp 19700 89
all 19701
imp 19702 89
imp 108 710
imp 19703 19704
all 19705
spec 125 5 2667
spec 19706 112 19707
spec 19699 263 19708
mp 9173 19709 2667
+ 4700 1
= 19711 505
imp 19712 89
all 19713
imp 19714 89
= 128 4700
imp 19716 89
all 19717
imp 19718 89
= 2422 4702
imp 19720 89
all 19721
imp 19722 89
+ 4702 1
= 19724 5
imp 19725 89
all 19726
imp 19727 89
imp 19728 3476
imp 19723 19729
spec 3489 5987 3491
spec 19730 263 19731
= 112 5987
imp 14716 3476
spec 110 112 2667
spec 19734 5987 19735
= 1 4700
spec 56 112 2667
refl 5987
law 19739
subst 19737 5987 112 19738 19740
mp 19733 19736 19741
mp 19719 19732 19742
= 19724 643
imp 19744 89
all 19745
imp 19746 89
imp 3476 19747
imp 16316 19748
+ 5985 1
= 19750 952
imp 19751 89
all 19752
imp 19753 89
imp 108 19754
imp 3580 19755
all 19756
= 19750 148
imp 19758 89
all 19759
imp 19760 89
imp 108 19761
imp 571 19762
all 19763
all 19764
spec 157 51 2667
spec 19765 168 19766
spec 19757 112 19767
spec 19749 112 19768
mp 16312 19769 16325
spec 92 112 2667
mp 10490 19770 19771
mp 19715 19743 19772
mp 19697 19710 19773
mp 19690 19693 19774
mp 538 2667 19775
* 1 19683
+ 19777 127
* 19778 264
+ 19779 5
= 19685 19780
spec 19655 19778 2667
s 548
* 19783 19651
+ 446 19784
* 1 19651
+ 19786 446
* 19787 506
+ 19788 17
= 19785 19789
s 18909
* 18324 590
+ 19792 5
* 19791 19793
+ 590 19794
* 1 19793
+ 19796 590
* 19797 18325
+ 19798 5
= 19795 19799
all 19800
s 18932
* 18359 17
+ 19803 5
* 19802 19804
+ 17 19805
* 1 19804
+ 19807 17
* 19808 18360
+ 19809 5
= 19806 19810
all 19811
all 19812
spec 533 263 2667
spec 19813 127 19814
spec 19801 5 19815
spec 19790 1 19816
mp 19781 19782 19817
intro 19818
mp 19657 19776 19819
intro 19820
mp 19660 2667 19821
= 18987 19665
imp 19823 89
all 19824
imp 19825 89
* 17536 1
= 19827 5
imp 19828 89
all 19829
imp 19830 89
= 8250 17573
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
imp 17572 19836
imp 19837 89
imp 19831 19838
imp 17580 19839
+ 19792 112
* 19599 19841
= 169 17582
imp 19843 89
all 19844
imp 19845 89
+ 17587 17
= 798 19847
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 19846 19852
imp 19853 89
* 17582 1
= 19855 5
imp 19856 89
all 19857
imp 19858 89
+ 798 5
= 19860 19847
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
imp 19846 19865
imp 19866 89
imp 19859 19867
imp 19854 19868
all 19869
= 169 18109
imp 19871 89
all 19872
imp 19873 89
+ 18114 17
= 1036 19875
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
imp 19874 19880
imp 19881 89
* 18109 1
= 19883 5
imp 19884 89
all 19885
imp 19886 89
+ 1036 5
= 19888 19875
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
imp 19874 19893
imp 19894 89
imp 19887 19895
imp 19882 19896
all 19897
all 19898
= 1179 540
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
imp 538 19904
imp 19905 89
+ 1179 5
= 19907 540
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
imp 538 19912
imp 19913 89
imp 552 19914
imp 19906 19915
all 19916
all 19917
all 19918
spec 566 590 2667
spec 19919 446 19920
spec 19899 5 19921
spec 19870 1 19922
spec 19840 19842 19923
mp 606 19924 2667
= 18987 19662
imp 19926 89
all 19927
imp 19928 89
* 848 597
s 19930
* 19931 127
s 19932
= 19827 19933
imp 19934 89
all 19935
imp 19936 89
* 19933 5
= 19827 19938
imp 19939 89
all 19940
imp 19941 89
imp 19937 19942
= 19855 17
imp 19944 89
all 19945
imp 19946 89
= 19855 69
imp 19948 89
all 19949
imp 19950 89
imp 19947 19951
all 19952
spec 346 19596 2667
spec 19953 19599 19954
spec 19943 19841 19955
= 7 590
imp 19957 89
all 19958
imp 19959 89
* 6 597
s 19961
* 19962 1
= 19963 19933
imp 19964 89
all 19965
imp 19966 89
imp 19960 19967
spec 19968 5 2667
mp 589 19969 2667
mp 19929 19956 19970
mp 19826 19925 19971
intro 19972
intro 19973
gen 19974
gen 19975
mp 19677 19822 19976
intro 19977
mp 19680 19686 19978
intro 19979
mp 19648 2667 19980
intro 19981
gen 19982
mp 19607 19630 19983
intro 19984
dne 19985
intro 19986
intro 19987
intro 19988
gen 19989
gen 19990
gen 19991
gen 19992
mp 630 19594 19993
intro 19994
mp 538 2667 2667
intro 19996
intro 19997
mp 546 2667 19998
intro 19999
dne 20000
mp 538 2667 20001
mp 544 2667 2667
intro 20003
intro 20004
mp 546 2667 20005
intro 20006
dne 20007
+ 590 17
= 20009 19631
imp 20010 89
all 20011
imp 20012 89
= 18909 17
imp 20014 89
all 20015
+ 18365 127
= 1744 20017
imp 20018 89
all 20019
imp 20020 89
* 8 18325
+ 20022 112
= 20009 20023
spec 20019 8 2667
* 18 18360
+ 20026 127
= 8539 20027
* 5 18325
+ 20029 112
subst 15660 590 20030 2667 15769
* 17 18360
+ 20032 127
+ 20033 1
= 20034 20027
* 18360 5
= 1 20036
refl 18909
law 20038
subst 20037 18909 17 2667 20039
subst 5360 17 18909 20040 5362
+ 20033 20036
= 20042 1
+ 4826 112
+ 12600 20044
+ 5 20045
+ 4813 20046
+ 4812 20047
+ 1 20048
= 1 20027
= 20027 1
+ 12600 4826
+ 5 20052
+ 4813 20053
+ 4812 20054
+ 1 20055
+ 20056 112
+ 12620 5648
+ 17 20058
+ 1543 20059
+ 5008 20060
+ 5 20061
+ 20062 127
= 20063 1
+ 20055 112
+ 1 20065
+ 20061 127
+ 5 20067
= 20068 8
= 20067 1
+ 20054 112
+ 4812 20071
+ 20060 127
+ 5008 20073
= 20074 5010
= 20073 1
+ 20053 112
+ 4813 20077
+ 20059 127
+ 1543 20079
= 20080 4847
= 20079 1
+ 20052 112
+ 5 20083
+ 20058 127
+ 17 20085
= 20086 25
+ 20058 1
+ 5648 1
+ 12620 20089
= 20088 20090
+ 12750 5
+ 20092 1
+ 12750 8
= 20093 20094
all 20095
spec 23 12600 2667
spec 20096 4826 20097
spec 20091 112 20098
refl 20084
law 20100
subst 20087 20083 20045 20099 20101
+ 20059 1
+ 17 20088
= 20103 20104
+ 112 8
= 159 20106
all 20107
spec 23 5 2667
spec 20108 20052 20109
spec 20105 112 20110
subst 20082 20084 20046 20102 20111
refl 20078
law 20113
subst 20081 20077 20046 20112 20114
+ 20060 1
+ 1543 20103
= 20116 20117
+ 4889 5
+ 20119 1
+ 4889 8
= 20120 20121
all 20122
spec 23 4813 2667
spec 20123 20053 20124
spec 20118 112 20125
subst 20076 20078 20047 20115 20126
refl 20072
law 20128
subst 20075 20071 20047 20127 20129
+ 20061 1
+ 5008 20116
= 20131 20132
+ 13756 5
+ 20134 1
+ 13756 8
= 20135 20136
all 20137
spec 23 4812 2667
spec 20138 20054 20139
spec 20133 112 20140
subst 20070 20072 20048 20130 20141
refl 20066
law 20143
subst 20069 20065 20048 20142 20144
+ 20062 1
+ 5 20131
= 20146 20147
spec 22 20055 4832
spec 20148 112 20149
subst 20064 20066 20049 20145 20150
= 20027 8571
= 20026 1
+ 51 4623
* 13 20154
+ 5 17
+ 51 4978
* 20156 20157
= 20158 1
+ 1 4814
+ 20160 20053
+ 5008 1543
+ 5 20162
+ 20163 20059
= 20164 1
+ 4814 20053
+ 1 20166
+ 20162 20059
+ 5 20168
= 20169 8
+ 20162 1
+ 5008 4847
= 20171 20172
spec 20138 4813 20139
spec 20173 20053 20174
refl 20167
law 20176
subst 20170 20166 20055 20175 20177
+ 20163 1
+ 5 20171
= 20179 20180
spec 22 4814 4832
spec 20181 20053 20182
subst 20165 20167 20056 20178 20183
* 1 20154
* 5 20154
+ 20185 20186
* 5 20157
* 17 20157
+ 20188 20189
= 20190 1
+ 20160 20186
+ 20163 20189
= 20193 20179
= 20189 1
* 5 4623
+ 4908 20196
* 17 51
* 17 4978
+ 20198 20199
= 20200 1
+ 5 20196
+ 17 20199
= 20203 25
+ 4761 1
* 17 20205
+ 12620 70
= 20206 20207
spec 13716 4622 13717
spec 20208 446 20209
refl 20202
law 20211
subst 20204 20196 20052 20210 20212
+ 1 20199
= 20200 20214
spec 53 5 2667
refl 20197
law 20217
subst 20215 4908 5 20216 20218
subst 20201 20202 20053 20213 20219
* 17 313
+ 20198 70
= 20221 20222
spec 13716 51 13717
spec 20223 4623 20224
subst 20195 20197 20053 20220 20225
refl 20192
law 20227
subst 20194 20186 20053 20226 20228
+ 1 20189
= 20190 20230
= 20188 1
* 1 4623
+ 52 20233
* 5 4978
+ 4908 20235
= 20236 1
+ 1 20233
+ 5 20235
= 20239 8
* 5 20205
+ 5008 59
= 20241 20242
spec 73 4622 4919
spec 20243 446 20244
refl 20238
law 20246
subst 20240 20233 4814 20245 20247
+ 1 20235
= 20236 20249
refl 20234
law 20251
subst 20250 52 1 4912 20252
subst 20237 20238 20160 20248 20253
spec 4918 4623 4920
subst 20232 20234 20160 20254 20255
refl 20187
law 20257
subst 20231 20185 20160 20256 20258
subst 20191 20192 20161 20229 20259
* 20156 1
+ 59 70
= 20261 20262
spec 79 5 4930
spec 20263 20154 20264
subst 20159 20187 20161 20260 20265
subst 20159 20161 20056 20184 20266
* 13 18325
* 20156 18360
= 20269 20261
= 18360 1
+ 4623 51
+ 4978 51
= 20273 1
+ 4622 4348
+ 4761 313
+ 51 20205
= 20276 20277
+ 5069 8
+ 5069 1
+ 5 20280
= 20279 20281
all 20282
spec 34 4622 2667
spec 20283 51 20284
spec 20278 446 20285
+ 4622 3312
+ 4761 3336
= 20288 20205
refl 20287
law 20290
subst 20289 3312 4348 4366 20291
+ 4978 1
+ 4761 1030
= 20293 20294
+ 5070 1
= 20296 20279
all 20297
spec 23 4622 2667
spec 20298 446 20299
spec 20295 51 20300
subst 20274 20287 20275 20292 20301
subst 20274 20275 20154 20286 20302
s 4623
= 1 20273
+ 4623 0
s 20306
+ 4978 0
s 20308
= 20309 193
add0 4623
law 20311
refl 20307
law 20313
subst 20310 20306 4623 20312 20314
addS 4623 0
law 20316
subst 20274 20307 20304 20315 20317
refl 20272
law 20319
subst 20305 20272 20304 20318 20320
= 18360 193
= 18359 1
* 4408 446
* 4348 590
= 20325 1
+ 4702 4622
+ 8270 4761
+ 1 4761
= 20328 20329
spec 56 446 2667
refl 20327
law 20332
subst 20330 4702 446 20331 20333
= 4943 4947
spec 4740 127 4741
spec 20335 446 20336
subst 20326 20327 4654 20334 20337
subst 20326 4654 4623 4655 20338
= 18359 4665
refl 18324
law 20341
subst 20340 636 4408 4449 20342
subst 20323 20324 4623 20339 20343
refl 18325
law 20345
subst 20322 18324 4623 20344 20346
subst 20271 20304 20272 20321 20347
subst 20271 20272 20154 20303 20348
refl 20268
law 20350
subst 20270 18325 20154 20349 20351
= 20026 18365
spec 19576 1 19577
refl 20022
law 20355
subst 20353 8 13 20354 20356
subst 20153 20268 20155 20352 20357
subst 20153 20155 20056 20267 20358
refl 20023
law 20360
subst 20152 20022 20056 20359 20361
subst 20051 20057 20049 20151 20362
subst 20050 20023 20049 20363 20361
+ 20046 20160
+ 5648 127
+ 12620 20366
+ 17 20367
+ 20368 20163
= 20369 1
+ 4813 20045
+ 4812 20371
+ 1 20372
+ 5 20373
+ 1543 20367
+ 5008 20375
+ 5 20376
+ 17 20377
= 20378 1
+ 5 20372
+ 1 20380
+ 17 20376
+ 5 20382
= 20383 8
= 20382 1
+ 5 20371
+ 4812 20386
+ 17 20375
+ 5008 20388
= 20389 5010
+ 17 4847
+ 1543 25
= 20391 20392
+ 5 113
= 20106 20394
all 20395
spec 34 5 2667
spec 20396 4813 20397
spec 20393 20045 20398
refl 20387
law 20400
subst 20390 20386 20047 20399 20401
+ 17 5010
+ 5008 25
= 20403 20404
spec 20396 4812 20397
spec 20405 20371 20406
subst 20385 20387 20048 20402 20407
refl 20381
law 20409
subst 20384 20380 20048 20408 20410
spec 20396 1 20397
spec 32 20372 20412
subst 20379 20381 20049 20411 20413
+ 20045 20160
+ 5 20415
+ 20367 20163
+ 17 20417
= 20418 25
= 20417 1
+ 4813 20044
+ 4812 20421
+ 1 20422
+ 12600 20423
+ 1543 20366
+ 5008 20425
+ 5 20426
+ 12620 20427
= 20428 1
+ 12600 20422
+ 1 20430
+ 12620 20426
+ 5 20432
= 20433 8
= 20432 1
+ 12600 20421
+ 4812 20436
+ 12620 20425
+ 5008 20438
= 20439 5010
+ 12620 4847
+ 12620 1
+ 1543 20442
= 20441 20443
+ 12750 1
+ 5 20445
= 20094 20446
all 20447
spec 34 12600 2667
spec 20448 4813 20449
spec 20444 20044 20450
refl 20437
law 20452
subst 20440 20436 20371 20451 20453
+ 12620 5010
+ 5008 20442
= 20455 20456
spec 20448 4812 20449
spec 20457 20421 20458
subst 20435 20437 20372 20454 20459
refl 20431
law 20461
subst 20434 20430 20372 20460 20462
+ 12620 8
+ 5 20442
= 20464 20465
spec 20448 1 20449
spec 20466 20422 20467
subst 20429 20431 20373 20463 20468
+ 20044 20160
+ 12600 20470
+ 20366 20163
+ 12620 20472
= 20473 20442
= 20472 1
+ 4813 112
+ 4812 20476
+ 1 20477
+ 4826 20478
+ 1543 127
+ 5008 20480
+ 5 20481
+ 5648 20482
= 20483 1
+ 4826 20477
+ 1 20485
+ 5648 20481
+ 5 20487
= 20488 8
= 20487 1
+ 4826 20476
+ 4812 20491
+ 5648 20480
+ 5008 20493
= 20494 5010
+ 5648 4847
+ 1543 20089
= 20496 20497
+ 7946 8
+ 5 11971
= 20499 20500
all 20501
spec 34 4826 2667
spec 20502 4813 20503
spec 20498 112 20504
refl 20492
law 20506
subst 20495 20491 20421 20505 20507
+ 5648 5010
+ 5008 20089
= 20509 20510
spec 20502 4812 20503
spec 20511 20476 20512
subst 20490 20492 20422 20508 20513
refl 20486
law 20515
subst 20489 20485 20422 20514 20516
+ 5648 8
+ 5 20089
= 20518 20519
spec 20502 1 20503
spec 20520 20477 20521
subst 20484 20486 20423 20517 20522
+ 112 20160
+ 4826 20524
+ 127 20163
+ 5648 20526
= 20527 20089
= 20526 1
+ 112 4814
+ 1 20530
+ 127 20162
+ 5 20532
= 20533 8
= 20532 1
+ 112 4813
+ 4812 20536
+ 127 1543
+ 5008 20538
= 20539 5010
spec 8572 4813 8573
refl 20537
law 20542
subst 20540 20536 20476 20541 20543
+ 127 5010
+ 5008 128
= 20545 20546
+ 446 8
+ 5 2422
= 20548 20549
all 20550
spec 34 112 2667
spec 20551 4812 20552
spec 20547 4813 20553
subst 20535 20537 20477 20544 20554
refl 20531
law 20556
subst 20534 20530 20477 20555 20557
+ 5 128
= 11998 20559
spec 20551 1 20552
spec 20560 4814 20561
subst 20529 20531 20478 20558 20562
refl 20525
law 20564
subst 20528 20524 20478 20563 20565
+ 20366 1
+ 5648 128
= 20567 20568
+ 7946 5
+ 20570 1
= 20571 20499
all 20572
spec 23 4826 2667
spec 20573 112 20574
spec 20569 20160 20575
subst 20475 20525 20479 20566 20576
subst 20475 20479 20423 20523 20577
refl 20471
law 20579
subst 20474 20470 20423 20578 20580
+ 20367 1
+ 12620 20567
= 20582 20583
spec 20096 20044 20097
spec 20584 20160 20585
subst 20420 20471 20424 20581 20586
subst 20420 20424 20373 20469 20587
refl 20416
law 20589
subst 20419 20415 20373 20588 20590
+ 20368 1
+ 17 20582
= 20592 20593
spec 20108 20045 20109
spec 20594 20160 20595
subst 20370 20416 20374 20591 20596
subst 20370 20374 20049 20414 20597
+ 20046 18909
+ 20368 20036
= 20600 20592
= 20036 1
* 20154 1
* 20157 5
= 20604 1
+ 55 4993
+ 244 4995
= 20607 1
+ 1 4993
+ 5 4995
= 20610 8
refl 20609
law 20612
subst 20611 4993 4814 5079 20613
= 20607 5083
refl 20606
law 20616
subst 20615 55 1 4959 20617
subst 20608 20609 20160 20614 20618
* 20157 1
+ 55 5066
= 20620 20621
spec 4740 4623 4741
spec 20622 1 20623
subst 20605 20606 20160 20619 20624
= 20036 64
subst 20626 18325 20154 20349 20039
subst 20602 20603 20160 20625 20627
refl 20599
law 20629
subst 20601 18909 20160 20628 20630
+ 1 20036
= 20042 20632
= 20033 1
= 20033 8571
= 20032 1
= 20032 70
refl 20029
law 20638
subst 20637 18325 20154 20349 20639
subst 20636 20186 20053 20226 20640
refl 20030
law 20642
subst 20635 20029 20053 20641 20643
subst 20634 20077 20046 20112 20644
+ 20030 18909
refl 20646
law 20647
subst 20633 20030 20046 20645 20648
subst 20043 20599 20365 20631 20649
subst 20043 20365 20049 20598 20650
subst 20043 20049 20023 20364 20651
subst 20035 18909 17 20041 20652
subst 20028 20030 590 20031 20653
mp 20024 20025 20654
intro 20655
mp 20021 2667 20656
intro 20657
gen 20658
mp 20016 2667 20659
intro 20660
dne 20661
mp 20013 2667 20662
intro 20663
gen 20664
mp 543 20008 20665
intro 20666
dne 20667
mp 557 20002 20668
intro 20669
intro 20670
intro 20671
gen 20672
gen 20673
gen 20674
gen 20675
gen 20676
mp 567 19995 20677
intro 20678
+ 15653 17
* 741 20680
+ 112 20681
= 20682 1
* 1 5580
* 112 112
* 17 20685
* 1 20686
+ 17 5580
+ 5 20688
+ 20687 20689
+ 20684 20690
+ 12589 20691
+ 64 20692
* 5 20680
+ 20694 112
* 20695 636
+ 20696 17
= 1 20697
= 20697 1
+ 20687 20688
+ 20684 20700
+ 12589 20701
+ 64 20702
+ 20703 5
* 5 5902
* 127 127
* 112 20706
* 5 20707
+ 112 5902
+ 20708 20709
+ 20705 20710
+ 12628 20711
+ 5576 20712
+ 20713 17
= 20714 1
+ 20702 5
+ 64 20716
+ 20712 17
+ 5576 20718
= 20719 13306
= 20718 1
+ 20701 5
+ 12589 20722
+ 20711 17
+ 12628 20724
= 20725 12657
= 20724 1
+ 20700 5
+ 20684 20728
+ 20710 17
+ 20705 20730
+ 20705 1
= 20731 20732
= 20730 1
+ 20688 5
+ 20687 20735
+ 20709 17
+ 20708 20737
+ 20708 1
= 20738 20739
= 20737 1
+ 5 5580
+ 17 20742
+ 112 25
+ 17 113
= 20744 20745
all 20560
spec 34 17 2667
spec 20747 5 20748
spec 20746 5580 20749
+ 17 13292
+ 5902 17
+ 112 20752
= 20753 113
+ 5902 1
+ 1 5902
= 20755 20756
spec 15 5580 2667
spec 20757 5 20758
refl 20751
law 20760
subst 20754 13292 20742 20759 20761
+ 20709 1
+ 112 20755
= 20763 20764
spec 12000 5580 12001
spec 20765 5 20766
subst 20741 20751 20743 20762 20767
subst 20741 20743 20689 20750 20768
refl 20736
law 20770
subst 20740 20735 20689 20769 20771
+ 20710 1
+ 20708 20763
= 20773 20774
* 446 446
* 127 20776
* 17 20777
+ 20778 5
+ 20779 1
+ 20778 8
= 20780 20781
all 20782
spec 23 20687 2667
spec 20783 20688 20784
spec 20775 5 20785
subst 20734 20736 20690 20772 20786
refl 20729
law 20788
subst 20733 20728 20690 20787 20789
+ 20711 1
+ 20705 20773
= 20791 20792
* 17 4622
+ 20794 5
+ 20795 1
+ 20794 8
= 20796 20797
all 20798
spec 23 20684 2667
spec 20799 20700 20800
spec 20793 5 20801
subst 20727 20729 20691 20790 20802
refl 20723
law 20804
subst 20726 20722 20691 20803 20805
+ 20712 1
+ 12628 20791
= 20807 20808
spec 13030 20701 13031
spec 20809 5 20810
subst 20721 20723 20692 20806 20811
refl 20717
law 20813
subst 20720 20716 20692 20812 20814
+ 20713 1
+ 5576 20807
= 20816 20817
spec 14162 20702 14163
spec 20818 5 20819
subst 20715 20717 20693 20815 20820
= 20697 42
= 20696 1
+ 20684 17
+ 64 20824
* 20825 8564
+ 20705 112
+ 5576 20827
* 20828 4408
= 20829 1
+ 64 12589
+ 20831 20701
+ 5576 12628
+ 20833 1
+ 5576 12657
= 20834 20835
spec 14162 12589 14163
spec 20836 20701 20837
* 64 8564
* 20824 8564
+ 20839 20840
* 5576 4408
* 20827 4408
+ 20842 20843
= 20844 1
+ 20831 20840
+ 20833 20843
= 20847 20834
= 20843 1
+ 20684 20687
+ 20850 20688
+ 20705 20708
+ 20852 1
+ 20705 20739
= 20853 20854
spec 20799 20687 20800
spec 20855 20688 20856
* 20684 8564
* 17 8564
+ 20858 20859
* 20705 4408
* 112 4408
+ 20861 20862
= 20863 1
+ 20850 20859
+ 20852 20862
= 20866 20853
= 20862 1
+ 20198 5580
* 112 51
+ 20870 5902
= 20871 20756
spec 53 17 2667
refl 20869
law 20874
subst 20872 20198 17 20873 20875
* 112 313
+ 20870 335
= 20877 20878
* 127 8
+ 5248 4992
= 20880 20881
all 20882
spec 74 17 2667
spec 20883 51 20884
spec 20879 112 20885
subst 20868 20869 20688 20876 20886
refl 20865
law 20888
subst 20867 20859 20688 20887 20889
+ 1 20862
= 20863 20891
= 20861 1
* 20684 51
* 20684 112
+ 20894 20895
* 20705 51
* 20705 127
+ 20897 20898
= 20899 1
+ 20684 20895
+ 20705 20898
= 20902 20732
= 20898 1
* 5580 112
* 1 20905
* 5902 127
* 5 20907
= 20908 59
* 112 4992
= 5905 20910
spec 5616 112 5617
spec 20911 112 20912
refl 20906
law 20914
subst 20909 20905 20686 20913 20915
* 20705 1
* 5 5905
= 20917 20918
spec 85 5580 4872
spec 20919 112 20920
subst 20904 20906 20687 20916 20921
refl 20901
law 20923
subst 20903 20895 20687 20922 20924
+ 1 20898
= 20899 20926
spec 53 20684 2667
refl 20896
law 20929
subst 20927 20894 20684 20928 20930
subst 20900 20901 20850 20925 20931
* 20705 313
+ 20897 20917
= 20933 20934
* 20794 8
* 20794 5
* 20794 1
+ 20937 20938
= 20936 20939
all 20940
spec 74 20684 2667
spec 20941 51 20942
spec 20935 112 20943
subst 20893 20896 20850 20932 20944
refl 20860
law 20946
subst 20892 20858 20850 20945 20947
subst 20864 20865 20851 20890 20948
* 20827 1
+ 20917 335
= 20950 20951
* 20795 1
+ 20938 59
= 20953 20954
all 20955
spec 80 20684 2667
spec 20956 17 20957
spec 20952 8564 20958
subst 20849 20860 20851 20949 20959
subst 20849 20851 20701 20857 20960
refl 20846
law 20962
subst 20848 20840 20701 20961 20963
+ 1 20843
= 20844 20965
= 20842 1
* 64 51
+ 20968 13239
* 5576 51
+ 20970 13242
= 20971 1
+ 64 13239
+ 5576 13242
= 20974 13306
refl 20973
law 20976
subst 20975 13239 12589 13284 20977
+ 1 13242
= 20971 20979
spec 53 64 2667
refl 20969
law 20982
subst 20980 20968 64 20981 20983
subst 20972 20973 20831 20978 20984
* 5576 313
+ 20970 13280
= 20986 20987
spec 14125 51 14126
spec 20988 112 20989
subst 20967 20969 20831 20985 20990
refl 20841
law 20992
subst 20966 20839 20831 20991 20993
subst 20845 20846 20832 20964 20994
* 20828 1
+ 13280 20950
= 20996 20997
spec 13296 20824 13297
spec 20998 8564 20999
subst 20830 20841 20832 20995 21000
subst 20830 20832 20703 20838 21001
* 20825 380
* 20828 636
= 21004 20996
refl 21003
law 21006
subst 21005 380 8564 8589 21007
* 1 636
= 20696 21009
= 20695 1
+ 64 20684
+ 21012 17
+ 5576 20705
+ 21014 1
+ 5576 20732
= 21015 21016
spec 14162 20684 14163
spec 21017 17 21018
= 20695 8539
= 20694 1
* 1 20742
* 5 25
+ 5576 59
= 21023 21024
spec 73 5 4919
spec 21025 5580 21026
= 20694 59
= 20680 1
= 20680 42
spec 8699 17 8700
refl 523
law 21032
subst 21030 430 5580 21031 21033
subst 21029 13292 20742 20759 21034
refl 526
law 21036
subst 21028 523 20742 21035 21037
subst 21021 21022 21012 21027 21038
refl 527
law 21040
subst 21020 526 21012 21039 21041
subst 21011 21013 20825 21019 21042
refl 528
law 21044
subst 21010 527 20825 21043 21045
subst 20823 21003 20826 21008 21046
subst 20823 20826 20703 21002 21047
refl 529
law 21049
subst 20822 528 20703 21048 21050
subst 20699 20704 20693 20821 21051
subst 20698 529 20693 21052 21050
+ 20687 20742
+ 20684 21054
+ 12589 21055
+ 64 21056
+ 17 21057
+ 17 5902
+ 20708 21059
+ 20705 21060
+ 12628 21061
+ 5576 21062
+ 112 21063
= 21064 1
+ 17 21056
+ 64 21066
+ 112 21062
+ 5576 21068
= 21069 13306
= 21068 1
+ 17 21055
+ 12589 21072
+ 112 21061
+ 12628 21074
= 21075 12657
= 21074 1
+ 17 21054
+ 20684 21078
+ 112 21060
+ 20705 21080
= 21081 20732
= 21080 1
+ 20687 20743
+ 112 21059
+ 20708 21085
= 21086 20739
refl 21084
law 21088
subst 21087 20743 20689 20750 21089
+ 112 20739
+ 20708 113
= 21091 21092
spec 20747 20687 20748
spec 21093 20742 21094
subst 21083 21084 20690 21090 21095
refl 21079
law 21097
subst 21082 21078 20690 21096 21098
+ 112 20732
+ 20705 113
= 21100 21101
spec 20747 20684 20748
spec 21102 21054 21103
subst 21077 21079 20691 21099 21104
refl 21073
law 21106
subst 21076 21072 20691 21105 21107
+ 112 12657
+ 12628 113
= 21109 21110
spec 20747 12589 20748
spec 21111 21055 21112
subst 21071 21073 20692 21108 21113
refl 21067
law 21115
subst 21070 21066 20692 21114 21116
+ 112 13306
+ 5576 113
= 21118 21119
spec 20747 64 20748
spec 21120 21056 21121
subst 21065 21067 20693 21117 21122
= 20682 113
= 20681 1
+ 1 1636
+ 51 21126
* 21127 20742
+ 5 12598
+ 51 21129
* 21130 21059
= 21131 1
+ 12589 20850
+ 64 21133
+ 20742 21134
+ 12628 20852
+ 5576 21136
+ 21059 21137
= 21138 1
+ 20687 5580
+ 20684 21140
+ 12589 21141
+ 64 21142
+ 5 21143
+ 20708 5902
+ 20705 21145
+ 12628 21146
+ 5576 21147
+ 17 21148
= 21149 1
+ 5 21142
+ 64 21151
+ 17 21147
+ 5576 21153
= 21154 13306
= 21153 1
+ 5 21141
+ 12589 21157
+ 17 21146
+ 12628 21159
= 21160 12657
= 21159 1
+ 5 21140
+ 20684 21163
+ 17 21145
+ 20705 21165
= 21166 20732
+ 17 20739
+ 20708 25
= 21168 21169
spec 20396 20687 20397
spec 21170 5580 21171
refl 21164
law 21173
subst 21167 21163 21054 21172 21174
+ 17 20732
+ 20705 25
= 21176 21177
spec 20396 20684 20397
spec 21178 21140 21179
subst 21162 21164 21055 21175 21180
refl 21158
law 21182
subst 21161 21157 21055 21181 21183
+ 17 12657
+ 12628 25
= 21185 21186
spec 20396 12589 20397
spec 21187 21141 21188
subst 21156 21158 21056 21184 21189
refl 21152
law 21191
subst 21155 21151 21056 21190 21192
+ 17 13306
+ 5576 25
= 21194 21195
spec 20396 64 20397
spec 21196 21142 21197
subst 21150 21152 21057 21193 21198
+ 5580 21134
+ 5 21200
+ 5902 21137
+ 17 21202
= 21203 25
= 21202 1
+ 5580 21133
+ 64 21206
+ 5902 21136
+ 5576 21208
= 21209 13306
= 21208 1
+ 5580 20850
+ 12589 21212
+ 5902 20852
+ 12628 21214
= 21215 12657
= 21214 1
+ 5580 20687
+ 20684 21218
+ 5902 20708
+ 20705 21220
= 21221 20732
spec 20757 20687 20758
refl 21219
law 21224
subst 21222 21218 21140 21223 21225
+ 5902 20732
+ 20705 20755
= 21227 21228
+ 4622 8
+ 4622 1
+ 5 21231
= 21230 21232
all 21233
spec 34 5580 2667
spec 21234 20684 21235
spec 21229 20687 21236
subst 21217 21219 21141 21226 21237
refl 21213
law 21239
subst 21216 21212 21141 21238 21240
+ 5902 12657
+ 12628 20755
= 21242 21243
spec 21234 12589 21235
spec 21244 20850 21245
subst 21211 21213 21142 21241 21246
refl 21207
law 21248
subst 21210 21206 21142 21247 21249
+ 5902 13306
+ 5576 20755
= 21251 21252
spec 21234 64 21235
spec 21253 21133 21254
subst 21205 21207 21143 21250 21255
refl 21201
law 21257
subst 21204 21200 21143 21256 21258
+ 21059 1
+ 17 20755
= 21260 21261
spec 20108 5580 20109
spec 21262 21134 21263
subst 21139 21201 21144 21259 21264
subst 21139 21144 21057 21199 21265
* 51 20742
* 21126 20742
+ 21267 21268
* 51 21059
* 21129 21059
+ 21270 21271
= 21272 1
+ 20742 21268
+ 21059 21271
= 21275 21260
= 21271 1
+ 12589 20687
+ 21012 21278
+ 12628 20708
+ 21014 21280
= 21281 1
+ 20684 21278
+ 64 21283
+ 20705 21280
+ 5576 21285
= 21286 13306
+ 20705 12657
+ 12628 20732
= 21288 21289
+ 20794 1
+ 5 21291
= 20797 21292
all 21293
spec 34 20684 2667
spec 21294 12589 21295
spec 21290 20687 21296
refl 21284
law 21298
subst 21287 21283 21133 21297 21299
spec 21017 21278 21018
subst 21282 21284 21134 21300 21301
* 1636 20742
+ 21022 21303
* 5 21059
* 12598 21059
+ 21305 21306
= 21307 1
+ 21012 21303
+ 21014 21306
= 21310 21015
= 21306 1
* 1636 5
* 1636 5580
+ 21313 21314
* 12598 17
* 12598 5902
+ 21316 21317
= 21318 1
+ 12589 21314
+ 12628 21317
= 21321 12657
= 21317 1
* 112 5580
* 1 21324
* 127 5902
* 5 21326
= 21327 59
= 21326 1
* 430 112
* 15653 127
= 21331 4811
refl 21330
law 21333
subst 21332 430 5580 21031 21334
= 1 21331
* 15653 1
* 127 335
= 21337 21338
spec 13073 17 13074
spec 21339 112 21340
subst 21336 21330 21324 21341 21334
subst 21329 21330 20905 21335 21342
subst 21329 20905 20686 20913 21343
refl 21325
law 21345
subst 21328 21324 20686 21344 21346
* 12598 1
* 5 4992
= 21348 21349
spec 85 112 4872
spec 21350 5580 21351
subst 21323 21325 20687 21347 21352
refl 21320
law 21354
subst 21322 21314 20687 21353 21355
+ 1 21317
= 21318 21357
= 21316 1
* 1 148
* 5 146
= 21361 59
refl 21360
law 21363
subst 21362 148 8686 8701 21364
spec 21350 5 21351
subst 21359 21360 12589 21365 21366
refl 21315
law 21368
subst 21358 21313 12589 21367 21369
subst 21319 21320 21278 21356 21370
* 12598 25
+ 21316 21348
= 21372 21373
* 5566 8
* 5566 5
* 5566 1
+ 21376 21377
= 21375 21378
all 21379
spec 74 1636 2667
spec 21380 5 21381
spec 21374 5580 21382
subst 21312 21315 21278 21371 21383
refl 21309
law 21385
subst 21311 21303 21278 21384 21386
+ 1 21306
= 21307 21388
refl 21304
law 21390
subst 21389 21022 21012 21027 21391
subst 21308 21309 21279 21387 21392
* 21129 1
+ 59 21348
= 21394 21395
spec 79 1636 4930
spec 21396 20742 21397
subst 21277 21304 21279 21393 21398
subst 21277 21279 21134 21302 21399
refl 21274
law 21401
subst 21276 21268 21134 21400 21402
+ 1 21271
= 21272 21404
= 21270 1
* 51 5580
+ 244 21407
* 51 5902
+ 5985 21409
= 21410 1
+ 5 21407
+ 17 21409
= 21413 25
spec 56 5580 2667
refl 21412
law 21416
subst 21414 21407 5580 21415 21417
+ 1 21409
= 21410 21419
refl 21408
law 21421
subst 21420 244 5 8851 21422
subst 21411 21412 20742 21418 21423
* 51 25
+ 5985 55
= 21425 21426
spec 4725 5 4726
spec 21427 5580 21428
subst 21406 21408 20742 21424 21429
refl 21269
law 21431
subst 21405 21267 20742 21430 21432
subst 21273 21274 21135 21403 21433
* 21130 1
+ 55 21394
= 21435 21436
spec 4740 21126 4741
spec 21437 20742 21438
subst 21132 21269 21135 21434 21439
subst 21132 21135 21057 21266 21440
* 21127 523
* 21130 20680
= 21443 21435
refl 21442
law 21445
subst 21444 523 20742 21035 21446
* 1 20680
= 20681 21448
= 741 1
+ 21126 51
+ 21129 51
= 21452 1
+ 51 1636
+ 1 21454
+ 5 313
= 21456 4637
spec 34 1 2667
spec 33 51 21458
spec 21457 1636 21459
+ 1636 51
+ 1 21461
+ 12598 51
+ 5 21463
= 21464 8
+ 12598 1
+ 1 12598
= 21466 21467
spec 15 1636 2667
spec 21468 51 21469
refl 21462
law 21471
subst 21465 21461 21454 21470 21472
+ 21129 1
+ 5 21466
= 21474 21475
spec 22 1636 4832
spec 21476 51 21477
subst 21453 21462 21455 21473 21478
subst 21453 21455 21127 21460 21479
s 21126
= 1 21452
+ 21126 0
s 21483
+ 21129 0
s 21485
= 21486 193
add0 21126
law 21488
refl 21484
law 21490
subst 21487 21483 21126 21489 21491
addS 21126 0
law 21493
subst 21453 21484 21481 21492 21494
refl 21451
law 21496
subst 21482 21451 21481 21495 21497
= 741 193
= 643 1
* 8564 1
* 4408 5
= 21502 1
+ 55 335
+ 244 5248
= 21505 1
+ 1 335
+ 5 5248
= 21508 8
spec 8699 1 8700
refl 21507
law 21511
subst 21509 335 1636 21510 21512
+ 1 5248
= 21505 21514
refl 21504
law 21516
subst 21515 55 1 4959 21517
subst 21506 21507 21126 21513 21518
spec 8858 1 8859
subst 21503 21504 21126 21519 21520
= 643 64
refl 385
law 21523
subst 21522 380 8564 8589 21524
subst 21500 21501 21126 21521 21525
refl 522
law 21527
subst 21499 385 21126 21526 21528
subst 21450 21481 21451 21498 21529
subst 21450 21451 21127 21480 21530
refl 524
law 21532
subst 21449 522 21127 21531 21533
subst 21125 21442 21128 21447 21534
subst 21125 21128 21057 21441 21535
refl 525
law 21537
subst 21124 524 21057 21536 21538
subst 20683 21058 20693 21123 21539
subst 20683 20693 529 21053 21540
gen 21541
gen 21542
gen 21543
gen 21544
mp 534 20679 21545
intro 21546
imp 501 19603
all 21548
imp 21549 89
all 21550
imp 21551 89
imp 204 21552
all 21553
spec 21553 1 2667
mp 92 21555 4803
intro 21556
imp 384 19603
all 21558
imp 21559 89
all 21560
imp 21561 89
imp 234 21562
imp 21553 21563
all 21564
imp 1449 512
all 21566
imp 21567 89
all 21568
imp 21569 89
imp 97 21570
ind 21553
* 6 112
s 21573
* 21574 1
* 264 0
s 21576
= 21575 21577
imp 21578 89
all 21579
imp 21580 89
imp 1449 21581
all 21582
spec 21568 0 2667
spec 181 1 2667
imp 97 186
imp 262 21586
all 14328
spec 125 193 2667
spec 21588 0 21589
spec 21587 1 21590
mp 1449 21591 2667
mp 97 21592 9081
mp 180 21585 21593
intro 21594
dne 21595
intro 21596
gen 21597
mp 21583 21584 21598
intro 21599
intro 21600
mp 21571 21572 21601
spec 18868 5 18869
mp 102 21603 18871
mp 234 21604 2667
mp 204 2667 21605
* 18360 17
s 21607
= 19613 21608
imp 21609 89
all 21610
imp 21611 89
imp 10694 21612
all 21613
imp 21614 89
all 21615
imp 21616 89
* 462 5
= 21618 19791
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
* 592 5
= 21625 19802
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 10657 21632
imp 10490 21633
imp 18358 21634
imp 18351 21635
imp 17924 18408
imp 326 21637
all 21638
* 760 5
s 19827
= 21640 21641
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 234 21648
imp 9206 21649
imp 21639 21650
imp 18404 21651
all 21652
= 313 597
imp 21654 89
all 21655
imp 21656 89
= 59 765
imp 21658 89
all 21659
imp 21660 89
imp 445 21661
imp 326 21662
all 21663
* 793 5
* 17656 1
s 21666
= 21665 21667
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 234 21674
imp 457 21675
imp 21664 21676
imp 21657 21677
all 21678
all 21679
spec 478 112 2667
spec 21680 17 21681
spec 21653 17 21682
spec 21636 5 21683
mp 441 21684 2667
mp 453 21685 2667
spec 92 17 2667
mp 10434 21686 21687
mp 815 21688 2667
= 7 638
imp 21690 89
all 21691
imp 21692 89
* 19931 17
s 21694
= 19963 21695
imp 21696 89
all 21697
imp 21698 89
imp 21693 21699
all 21700
imp 21701 89
all 21702
imp 21703 89
* 18621 1
* 18652 17
s 21706
= 21705 21707
imp 21708 89
all 21709
imp 21710 89
imp 4310 21711
all 21712
imp 21713 89
all 21714
imp 21715 89
* 127 21695
+ 21717 17
* 19931 21718
s 21719
= 19963 21720
imp 21721 89
all 21722
imp 21723 89
imp 21693 21724
all 21725
* 17 19791
+ 21727 1
spec 21714 21728 2667
* 793 1
= 21730 5
imp 21731 89
all 21732
imp 21733 89
s 20036
* 19662 21735
* 112 21735
+ 21737 5
* 18360 21738
s 21739
= 1 21720
* 19931 1
s 21742
* 127 21743
+ 21744 1
* 19931 21745
s 21746
* 19933 21743
= 21747 21748
* 18652 1
s 21750
* 5 21751
+ 21752 1
* 18652 21753
s 21754
* 18652 5
s 21756
* 21757 21751
= 21755 21758
all 21759
spec 489 18360 2667
spec 21760 112 21761
spec 21749 5 21762
refl 21740
law 21764
subst 21741 21740 21736 21763 21765
imp 9405 89
* 19933 21695
= 19963 21768
imp 21769 89
all 21770
imp 21771 89
* 18652 446
s 21773
= 21730 21774
imp 21775 89
all 21776
imp 21777 89
* 21774 5
= 21730 21779
imp 21780 89
all 21781
imp 21782 89
imp 21778 21783
= 19883 17
imp 21785 89
all 21786
imp 21787 89
= 19883 69
imp 21789 89
all 21790
imp 21791 89
imp 21788 21792
all 21793
* 193 590
s 21795
spec 346 21796 2667
spec 21794 19662 21797
spec 21784 21735 21798
= 7 446
imp 21800 89
all 21801
imp 21802 89
= 21705 21774
imp 21804 89
all 21805
imp 21806 89
imp 19960 21807
spec 21808 1 2667
spec 210 1 2667
spec 209 127 21810
spec 349 1 2667
spec 348 127 21812
mp 21693 21813 2667
mp 5417 21811 21814
mp 21767 21815 2667
mp 21803 21809 21816
mp 19967 21799 21817
mp 21772 2667 21818
intro 21819
* 18652 112
s 21821
* 21774 21822
= 21705 21823
imp 21824 89
all 21825
imp 21826 89
subst 3239 1 127 2667 3260
* 848 765
s 21829
* 21830 1
= 21831 5
imp 21832 89
all 21833
imp 21834 89
* 21735 19662
= 1 21768
* 19933 1
* 1 19933
= 21838 21839
spec 66 19662 2667
spec 21840 21735 21841
refl 21736
law 21843
subst 21837 21736 21836 21842 21844
* 17626 1
= 21846 21695
imp 21847 89
all 21848
imp 21849 89
= 21831 21822
imp 21851 89
all 21852
imp 21853 89
* 21822 5
= 21831 21855
imp 21856 89
all 21857
imp 21858 89
imp 21854 21859
* 1022 798
s 21861
* 21862 1
= 21863 17
imp 21864 89
all 21865
imp 21866 89
= 21863 69
imp 21868 89
all 21869
imp 21870 89
imp 21867 21871
all 21872
spec 346 17597 2667
spec 21873 21735 21874
spec 21860 19662 21875
* 17597 17
= 21877 21735
spec 21848 17 2667
mp 21878 21879 2667
intro 21880
mp 21850 21876 21881
subst 21835 21836 21736 21845 21882
subst 21827 127 1 21828 21883
mp 21772 2667 21884
intro 21885
mp 21767 21820 21886
intro 21887
dne 21888
subst 21734 21736 21740 21766 21889
intro 21890
gen 21891
mp 21726 21729 21892
intro 21893
mp 21716 2667 21894
intro 21895
gen 21896
mp 21621 2667 21897
intro 21898
dne 21899
mp 21704 2667 21900
intro 21901
gen 21902
mp 21624 21689 21903
intro 21904
dne 21905
mp 21617 2667 21906
intro 21907
gen 21908
mp 21551 21606 21909
intro 21910
dne 21911
intro 21912
intro 21913
gen 21914
mp 21565 21602 21915
mp 21554 21557 21916
intro 21917
intro 21918
gen 21919
gen 21920
mp 521 21547 21921
intro 21922
* 17 8652
+ 21924 5
* 112 21925
s 21926
= 21927 1
* 17 17
* 5 21929
* 1 21930
+ 5979 5576
+ 21931 21932
+ 51 21933
s 430
* 21935 8652
= 1 21936
= 21936 1
+ 51 5576
+ 51 5979
* 21939 21940
+ 51 5580
* 21942 8687
= 21943 1
+ 21931 5576
+ 21940 21945
* 5 20686
+ 21947 5580
+ 8687 21948
= 21949 1
+ 5979 21945
+ 51 21951
+ 8686 21948
+ 51 21953
= 21954 313
+ 21947 1
+ 8686 21956
+ 8686 1
+ 21947 21958
= 21957 21959
+ 8691 8
+ 5 8692
= 21961 21962
all 21963
spec 34 5979 2667
spec 21964 21931 21965
spec 21960 5576 21966
refl 21952
law 21968
subst 21955 21951 21933 21967 21969
+ 8687 1
+ 51 21958
= 21971 21972
spec 4639 5979 4640
spec 21973 21945 21974
subst 21950 21952 21934 21970 21975
* 51 21940
* 5576 21940
+ 21977 21978
* 51 8687
* 5580 8687
+ 21980 21981
= 21982 1
+ 21940 21978
+ 8687 21981
= 21985 21971
= 21981 1
+ 5576 21931
+ 1 5580
= 5926 21989
spec 15 5576 2667
spec 21990 21931 21991
* 5576 5979
+ 20970 21993
* 5580 51
* 5580 8686
+ 21995 21996
= 21997 1
+ 5576 21993
+ 5580 21996
= 22000 5926
= 21996 1
* 1 21929
* 5 22003
* 5 20685
* 17 22005
= 22006 1
* 64 21929
spec 13282 21929 13283
* 59 21929
* 69 20685
* 1 20685
= 22011 22012
refl 22010
law 22014
subst 22013 59 64 13316 22015
= 1 22011
spec 84 21929 13321
subst 22017 22010 22004 22018 22015
subst 22007 22010 22008 22016 22019
subst 22007 22008 21931 22009 22020
* 17 5979
* 5 22022
* 112 8686
* 17 22024
= 22025 70
= 22024 1
* 5979 17
* 8686 1
* 5 335
= 22029 22030
spec 85 17 4872
spec 22031 17 22032
* 70 17
* 148 112
= 22035 1636
spec 5782 1 5783
refl 22034
law 22038
subst 22036 70 5979 22037 22039
= 1 22035
spec 5616 1 5617
spec 5654 17 22042
subst 22041 22034 22022 22043 22039
subst 22027 22034 22028 22040 22044
subst 22027 22028 22003 22033 22045
refl 22023
law 22047
subst 22026 22022 22003 22046 22048
spec 5892 5979 5893
subst 22002 22023 22004 22049 22050
subst 22002 22004 21931 22021 22051
refl 21999
law 22053
subst 22001 21993 21931 22052 22054
+ 1 21996
= 21997 22056
spec 53 5576 2667
refl 21994
law 22059
subst 22057 20970 5576 22058 22060
subst 21998 21999 21988 22055 22061
* 5580 313
+ 21995 5890
= 22063 22064
* 5902 8
* 5902 5
+ 22067 5905
= 22066 22068
all 22069
spec 74 5576 2667
spec 22070 51 22071
spec 22065 5979 22072
subst 21987 21994 21988 22062 22073
subst 21987 21988 21945 21992 22074
refl 21984
law 22076
subst 21986 21978 21945 22075 22077
+ 1 21981
= 21982 22079
= 21980 1
* 51 5979
+ 4699 22082
* 51 8686
+ 4699 22084
= 22085 1
+ 51 22082
+ 51 22084
= 22088 313
spec 56 5979 2667
refl 22087
law 22091
subst 22089 22082 5979 22090 22092
+ 1 22084
= 22085 22094
refl 22083
law 22096
subst 22095 4699 51 4714 22097
subst 22086 22087 21940 22093 22098
spec 4721 5979 4727
subst 22081 22083 21940 22099 22100
refl 21979
law 22102
subst 22080 21977 21940 22101 22103
subst 21983 21984 21946 22078 22104
* 21942 1
+ 55 5890
= 22106 22107
spec 4740 5576 4741
spec 22108 21940 22109
subst 21944 21979 21946 22105 22110
subst 21944 21946 21934 21976 22111
* 21939 480
* 21942 8652
= 22114 22106
= 8652 1
+ 5979 51
+ 1 8686
= 21958 22118
spec 15 5979 2667
spec 22119 51 22120
s 5979
= 1 8690
= 8690 1
+ 5979 0
s 22125
= 8712 193
add0 5979
law 22128
refl 22126
law 22130
subst 22127 22125 5979 22129 22131
addS 5979 0
law 22133
subst 22124 22126 22122 22132 22134
refl 22117
law 22136
subst 22123 22117 22122 22135 22137
= 8652 193
refl 480
law 22140
subst 22139 70 5979 22037 22141
subst 22116 22122 22117 22138 22142
subst 22116 22117 21940 22121 22143
refl 22113
law 22145
subst 22115 480 21940 22144 22146
* 1 8652
= 21936 22148
= 21935 1
+ 5576 51
spec 21990 51 21991
s 5576
+ 5580 51
= 1 22154
= 22154 1
+ 5576 0
s 22157
+ 5580 0
s 22159
= 22160 193
add0 5576
law 22162
refl 22158
law 22164
subst 22161 22157 5576 22163 22165
addS 5576 0
law 22167
subst 22156 22158 22153 22166 22168
refl 22151
law 22170
subst 22155 22151 22153 22169 22171
= 21935 193
refl 485
law 22174
subst 22173 69 5576 5784 22175
subst 22150 22153 22151 22172 22176
subst 22150 22151 21939 22152 22177
refl 486
law 22179
subst 22149 485 21939 22178 22180
subst 21938 22113 21941 22147 22181
subst 21938 21941 21934 22112 22182
subst 21937 486 21934 22183 22180
+ 21933 51
+ 8686 5580
+ 21947 22186
+ 22187 51
= 22188 1
+ 51 21932
+ 21931 22190
+ 21947 313
+ 51 21956
= 22192 22193
* 17 20707
+ 22195 8
+ 22195 1
+ 5 22197
= 22196 22198
all 22199
spec 34 21931 2667
spec 22200 51 22201
spec 22194 21932 22202
+ 21932 51
+ 21931 22204
+ 22186 51
+ 21947 22206
= 22207 21956
= 22206 1
+ 5979 21939
+ 8686 313
= 22211 21972
spec 21964 51 21965
spec 22212 5576 22213
+ 5979 22151
+ 8686 22154
= 22216 21958
refl 22215
law 22218
subst 22217 22151 21939 22152 22219
+ 22186 1
+ 8686 5926
= 22221 22222
+ 8691 5
+ 22224 1
= 22225 21961
all 22226
spec 23 5979 2667
spec 22227 5576 22228
spec 22223 51 22229
subst 22209 22215 22210 22220 22230
subst 22209 22210 22190 22214 22231
refl 22205
law 22233
subst 22208 22204 22190 22232 22234
+ 22187 1
+ 21947 22221
= 22236 22237
+ 22195 5
+ 22239 1
= 22240 22196
all 22241
spec 23 21931 2667
spec 22242 21932 22243
spec 22238 51 22244
subst 22189 22205 22191 22235 22245
subst 22189 22191 21934 22203 22246
s 21933
= 1 22188
+ 21933 0
s 22250
+ 22187 0
s 22252
= 22253 193
add0 21933
law 22255
refl 22251
law 22257
subst 22254 22250 21933 22256 22258
addS 21933 0
law 22260
subst 22189 22251 22248 22259 22261
refl 22185
law 22263
subst 22249 22185 22248 22262 22264
= 21927 193
= 21926 1
* 1 5576
+ 22268 5
+ 1 22269
* 17 22270
* 5 5580
+ 22272 17
+ 5 22273
* 112 22274
= 22275 1
* 17 22269
+ 70 22277
* 112 22273
+ 148 22279
= 22280 1
+ 5979 22277
+ 8686 22279
= 22283 21958
= 22279 1
* 17 22268
+ 22286 69
* 112 22272
+ 22288 430
= 22289 1
+ 21931 69
+ 21947 430
= 22292 21956
refl 22291
law 22294
subst 22293 69 5576 5784 22295
+ 1 430
= 22289 22297
= 22288 1
* 17 5576
* 1 22300
* 5 21324
= 22302 59
= 21324 1
* 5576 17
spec 5892 17 5893
* 69 17
= 21330 1636
refl 22307
law 22309
subst 22308 69 5576 5784 22310
= 1 21330
spec 5943 17 5944
subst 22312 22307 22300 22313 22310
subst 22304 22307 22305 22311 22314
subst 22304 22305 21930 22306 22315
refl 22301
law 22317
subst 22303 22300 21930 22316 22318
* 5979 5576
spec 22031 5576 22032
* 70 5576
* 148 5580
= 22323 20684
refl 22322
law 22325
subst 22324 70 5979 22037 22326
= 1 22323
spec 5654 5576 22042
subst 22328 22322 22286 22329 22326
subst 22299 22322 22320 22327 22330
subst 22299 22320 22301 22321 22331
subst 22299 22301 21931 22319 22332
refl 22287
law 22334
subst 22298 22286 21931 22333 22335
subst 22290 22291 21945 22296 22336
+ 22272 1
* 112 22338
+ 22288 335
= 22339 22340
spec 20883 22268 20884
spec 22341 5 22342
subst 22285 22287 21945 22337 22343
refl 22282
law 22345
subst 22284 22277 21945 22344 22346
+ 1 22279
= 22280 22348
refl 22278
law 22350
subst 22349 70 5979 22037 22351
subst 22281 22282 21951 22347 22352
spec 20883 1 20884
spec 13715 22269 22354
subst 22276 22278 21951 22353 22355
subst 22276 21951 21933 21967 22356
= 21926 335
= 21925 1
+ 22269 1
+ 22273 5
= 22361 1
+ 22268 13
+ 22272 8
+ 5 22338
= 22364 22365
* 17 5902
+ 22367 8
+ 22367 1
+ 5 22369
= 22368 22370
all 22371
spec 34 22268 2667
spec 22372 1 22373
spec 22366 5 22374
+ 22268 8
+ 22272 18
= 22377 22338
refl 22376
law 22379
subst 22378 8 13 20354 22380
+ 22273 1
+ 22272 25
= 22382 22383
+ 22367 5
+ 22385 1
= 22386 22368
all 22387
spec 23 22268 2667
spec 22388 5 22389
spec 22384 1 22390
subst 22362 22376 22363 22381 22391
subst 22362 22363 22270 22375 22392
= 21925 13
= 21924 1
* 5 21940
* 17 8687
= 22397 1
+ 5 22268
spec 19576 22268 19577
* 5 5979
+ 4908 22401
* 17 8686
+ 20198 22403
= 22404 1
+ 5 22401
+ 17 22403
= 22407 25
= 22403 1
* 64 17
spec 13282 17 13283
* 59 17
* 69 112
= 22413 1636
refl 22412
law 22415
subst 22414 59 64 13316 22416
= 1 22413
spec 84 17 13321
subst 22418 22412 22401 22419 22416
subst 22409 22412 22410 22417 22420
subst 22409 22410 22268 22411 22421
refl 22406
law 22423
subst 22408 22401 22268 22422 22424
+ 1 22403
= 22404 22426
refl 22402
law 22428
subst 22427 4908 5 20216 22429
subst 22405 22406 22399 22425 22430
spec 20223 5979 20224
subst 22398 22402 22399 22431 22432
subst 22398 22399 22269 22400 22433
= 21924 70
refl 481
law 22436
subst 22435 480 21940 22144 22437
subst 22395 22396 22269 22434 22438
refl 482
law 22440
subst 22394 481 22269 22439 22441
subst 22359 22360 22270 22393 22442
refl 483
law 22444
subst 22358 482 22270 22443 22445
subst 22267 22271 21933 22357 22446
refl 484
law 22448
subst 22266 483 21933 22447 22449
subst 21928 22248 22185 22265 22450
subst 21928 22185 21934 22247 22451
subst 21928 21934 486 22184 22452
gen 22453
gen 22454
gen 22455
mp 490 21923 22456
intro 22457
* 16987 5
* 17597 1
s 22460
= 22459 22461
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
= 58 446
imp 22469 89
all 22470
spec 18357 193 2667
spec 317 1 2667
mp 317 22472 22473
imp 710 186
imp 18221 22475
spec 21588 17 21589
spec 22476 112 22477
+ 193 5
= 22479 17
spec 499 5 2667
+ 6 17
= 22482 1
+ 51 13
+ 168 5
= 1 22485
= 22485 1
+ 8534 5
= 22488 1
+ 51 18
= 22490 313
refl 4637
law 22492
subst 22491 8 13 20354 22493
+ 8534 1
+ 51 25
= 22495 22496
spec 4639 5 4640
spec 22497 1 22498
subst 22489 4637 22484 22494 22499
= 22485 13
= 168 1
+ 5 51
spec 19576 51 19577
= 1 3255
= 3255 1
s 10859
= 8545 193
refl 22507
law 22509
subst 22508 10859 5 11115 22510
addS 5 0
law 22512
subst 22506 22507 6 22511 22513
refl 22503
law 22515
subst 22505 22503 6 22514 22516
subst 22502 22503 4635 22504 22517
refl 7
law 22519
subst 22501 6 4635 22518 22520
subst 22487 4636 22484 22500 22521
subst 22486 7 22484 22522 22520
+ 313 5
spec 4639 1 4640
spec 4638 5 22525
= 22482 42
= 6 1
spec 15 1 2667
spec 14 51 22529
= 1 22503
= 22503 1
+ 1 0
s 22533
= 22507 193
add0 1
law 22536
refl 22534
law 22538
subst 22535 22533 1 22537 22539
addS 1 0
law 22541
subst 22532 22534 193 22540 22542
refl 8697
law 22544
subst 22531 8697 193 22543 22545
subst 22528 8697 313 22530 22546
refl 22479
law 22548
subst 22527 193 313 22547 22549
subst 22483 22524 22484 22526 22550
subst 22483 22484 7 22523 22551
subst 22483 7 17 2667 22552
mp 22480 22481 22553
intro 22554
mp 501 22478 22555
mp 1311 22556 2667
mp 10657 22474 22557
* 18503 5
s 21846
= 22559 22560
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
* 16987 1
* 16986 16986
* 16986 22569
s 22570
= 22568 22571
imp 22572 89
all 22573
= 313 16986
imp 22575 89
all 22576
imp 22577 89
spec 428 458 2667
spec 16322 446 16323
mp 16312 22580 16325
mp 18404 22581 2667
mp 22578 22579 22582
* 638 765
s 22584
* 22585 5
s 21831
= 22586 22587
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
all 22592
imp 22593 89
* 636 18502
* 5422 22595
+ 22596 5
* 18503 22597
= 22598 22560
imp 22599 89
all 22600
imp 22601 89
* 380 16986
* 2183 22603
+ 22604 1
spec 22592 22605 2667
* 16987 22605
* 17597 22604
s 22608
= 22607 22609
spec 22600 22604 2667
= 22598 1
* 16987 22604
+ 22613 22568
* 18503 22596
+ 22615 22559
= 22616 1
+ 22613 22571
* 18502 18502
* 18502 22619
s 22620
+ 22615 22621
= 22622 1
* 591 22604
s 22624
+ 22613 22625
* 17535 22596
s 22627
+ 22615 22628
= 22629 1
+ 16987 591
* 22631 22604
s 22632
+ 18503 17535
* 22634 22596
s 22635
* 1 22596
s 22637
= 22636 22638
= 1 17626
= 17626 1
+ 380 168
* 22642 590
s 22643
+ 636 380
* 22645 597
s 22646
= 22647 1
+ 16986 591
s 22649
= 1 22634
+ 18503 1
+ 18502 1
s 22653
= 22652 22654
spec 11 16986 2667
spec 22655 591 22656
refl 22631
law 22658
subst 22651 22631 22650 22657 22659
= 22647 193
* 22645 1
+ 646 385
= 22662 22663
+ 638 5
* 22665 1
+ 11226 59
= 22666 22667
all 22668
spec 80 380 2667
spec 22669 168 22670
spec 22664 590 22671
refl 22644
law 22673
subst 22661 22643 22649 22672 22674
subst 22648 22650 22631 22660 22675
s 7990
= 17626 22677
s 1733
= 1 22645
addS 380 17
law 22681
refl 22642
law 22683
subst 22680 22642 22679 22682 22684
= 638 193
+ 636 112
= 1 22687
refl 1733
law 22689
subst 22688 1733 127 2667 22690
refl 636
law 22692
subst 22686 127 1733 22691 22693
subst 4430 22679 22642 22685 22694
refl 17597
law 22696
subst 22678 636 22642 22695 22697
subst 22641 22644 22631 22676 22698
subst 22640 17597 22631 22699 22697
refl 22633
law 22701
subst 22639 22631 17597 22700 22702
+ 22613 22624
s 22704
+ 22615 22627
s 22706
= 22707 193
= 1 22635
* 22634 1
* 18503 1
* 17535 1
+ 22711 22712
= 22710 22713
+ 22585 5
* 22715 1
* 22585 1
+ 22717 59
= 22716 22718
all 22719
spec 80 16987 2667
spec 22720 591 22721
spec 22714 22604 22722
refl 22632
law 22724
subst 22709 22632 22704 22723 22725
refl 22705
law 22727
subst 22708 22704 22632 22726 22728
addS 22613 22624
law 22730
subst 22630 22705 22633 22729 22731
subst 22630 22633 22609 22703 22732
+ 22615 193
= 22622 22734
= 1 22627
= 22627 1
* 168 2183
* 590 22603
* 22738 22739
* 597 22595
* 1 22741
= 22742 22620
* 380 5422
= 1 22744
= 22744 1
* 380 278
* 636 16756
= 22748 646
refl 22747
law 22750
subst 22749 278 590 2667 22751
+ 22272 8686
+ 5576 22753
+ 5 22754
= 1 22748
= 22748 1
+ 5 5576
* 8564 22758
* 4408 20688
= 22760 1
+ 22758 22753
+ 20688 1
+ 17 5926
= 22763 22764
spec 20108 5576 20109
spec 22765 22753 22766
* 51 22758
* 112 22758
+ 22768 22769
* 51 20688
* 127 20688
+ 22771 22772
= 22773 1
+ 22758 22769
+ 20688 22772
= 22776 22763
= 22772 1
+ 8686 22272
spec 8694 22272 8695
* 112 5576
+ 148 22781
* 127 5580
+ 146 22783
= 22784 1
+ 8686 22781
+ 8691 22783
= 22787 8692
= 22783 1
* 5 430
* 17 15653
= 22791 70
refl 22790
law 22793
subst 22792 430 5580 21031 22794
* 8686 17
* 8691 1
* 17 4992
= 22797 22798
spec 5655 112 5656
spec 22799 17 22800
* 148 17
* 146 112
= 22803 1636
refl 22802
law 22805
subst 22804 148 8686 8701 22806
= 1 22803
* 146 1
* 127 70
= 22809 22810
spec 13073 5 13074
spec 22811 17 22812
subst 22808 22802 22781 22813 22806
subst 22789 22802 22796 22807 22814
subst 22789 22796 22790 22801 22815
subst 22789 22790 22272 22795 22816
refl 22786
law 22818
subst 22788 22781 22272 22817 22819
+ 1 22783
= 22784 22821
refl 22782
law 22823
subst 22822 148 8686 8701 22824
subst 22785 22786 22779 22820 22825
* 127 25
+ 146 4992
= 22827 22828
* 446 8
+ 3594 4946
= 22830 22831
all 22832
spec 74 112 2667
spec 22833 5 22834
spec 22829 5576 22835
subst 22778 22782 22779 22826 22836
subst 22778 22779 22753 22780 22837
refl 22775
law 22839
subst 22777 22769 22753 22838 22840
+ 1 22772
= 22773 22842
= 22771 1
* 51 5576
+ 244 22845
+ 5985 21407
= 22847 1
+ 5 22845
+ 17 21407
= 22850 25
spec 56 5576 2667
refl 22849
law 22853
subst 22851 22845 5576 22852 22854
+ 1 21407
= 22847 22856
refl 22846
law 22858
subst 22857 244 5 8851 22859
subst 22848 22849 22758 22855 22860
spec 21427 5576 21428
subst 22844 22846 22758 22861 22862
refl 22770
law 22864
subst 22843 22768 22758 22863 22865
subst 22774 22775 22762 22841 22866
spec 8858 22758 8859
subst 22761 22770 22762 22867 22868
subst 22761 22762 22755 22767 22869
* 8564 278
* 4408 16756
= 22872 8856
= 16756 1
* 8534 5
* 8564 17
= 22876 1
+ 244 69
+ 5985 430
= 22879 1
+ 5 69
+ 17 430
= 22882 25
refl 22881
law 22884
subst 22883 69 5576 5784 22885
= 22879 22297
refl 22878
law 22888
subst 22887 244 5 8851 22889
subst 22880 22881 22758 22886 22890
= 21501 21504
spec 4740 17 4741
spec 22892 5 22893
subst 22877 22878 22758 22891 22894
= 16756 5979
refl 278
law 22897
subst 22896 168 8534 8558 22898
subst 22874 22875 22758 22895 22899
refl 22871
law 22901
subst 22873 278 22758 22900 22902
* 1 16756
= 22748 22904
subst 22905 380 8564 8589 22751
subst 22757 22871 22759 22903 22906
subst 22757 22759 22755 22870 22907
subst 22756 22747 22755 22908 22751
* 8534 8834
+ 17 8691
* 8564 22911
= 22912 1
+ 5576 22272
+ 8834 22914
+ 5580 22367
+ 22911 22916
= 22917 1
+ 8686 22914
+ 5 22919
+ 8691 22916
+ 17 22921
= 22922 25
= 22921 1
+ 5576 22779
+ 8691 22367
+ 5580 22926
= 22927 5926
refl 22925
law 22929
subst 22928 22779 22753 22780 22930
+ 8691 5926
+ 5580 8692
= 22932 22933
+ 12590 8
+ 12590 1
+ 5 22936
= 22935 22937
all 22938
spec 34 8686 2667
spec 22939 5576 22940
spec 22934 22272 22941
subst 22924 22925 22754 22931 22942
refl 22920
law 22944
subst 22923 22919 22754 22943 22945
+ 22911 1
+ 17 8692
= 22947 22948
spec 20108 8686 20109
spec 22949 22914 22950
subst 22918 22920 22755 22946 22951
* 51 8834
* 17 8834
+ 22953 22954
* 51 22911
* 112 22911
+ 22956 22957
= 22958 1
+ 8834 22954
+ 22911 22957
= 22961 22947
= 22957 1
+ 69 22403
* 112 8691
+ 430 22965
= 22966 1
+ 5576 22403
+ 5580 22965
= 22969 5926
= 22965 1
* 5576 112
spec 5892 112 5893
* 430 127
= 22974 4811
refl 22413
law 22976
subst 22975 69 5576 5784 22977
= 1 22974
spec 5943 112 5944
subst 22979 22413 22403 22980 22977
subst 22971 22413 22972 22978 22981
subst 22971 22972 22272 22973 22982
refl 22968
law 22984
subst 22970 22403 22272 22983 22985
+ 1 22965
= 22966 22987
refl 22964
law 22989
subst 22988 69 5576 5784 22990
subst 22967 22968 22914 22986 22991
* 112 25
+ 430 335
= 22993 22994
spec 20883 5 20884
spec 22995 8686 22996
subst 22963 22964 22914 22992 22997
refl 22960
law 22999
subst 22962 22954 22914 22998 23000
+ 1 22957
= 22958 23002
= 22956 1
+ 244 22084
* 51 8691
+ 5985 23006
= 23007 1
+ 5 22084
+ 17 23006
= 23010 25
spec 56 8686 2667
refl 23009
law 23013
subst 23011 22084 8686 23012 23014
+ 1 23006
= 23007 23016
refl 23005
law 23018
subst 23017 244 5 8851 23019
subst 23008 23009 8834 23015 23020
spec 21427 8686 21428
subst 23004 23005 8834 23021 23022
refl 22955
law 23024
subst 23003 22953 8834 23023 23025
subst 22959 22960 22915 23001 23026
spec 22892 8834 22893
subst 22913 22955 22915 23027 23028
subst 22913 22915 22755 22952 23029
* 8534 2183
* 8564 5422
= 23032 21501
refl 23031
law 23034
subst 23033 2183 8834 8866 23035
* 1 5422
= 22744 23037
refl 22738
law 23039
subst 23038 168 8534 8558 23040
subst 22746 23031 22910 23036 23041
subst 22746 22910 22755 23030 23042
subst 22746 22755 22747 22909 23043
subst 22746 22747 16986 22752 23044
subst 22745 22738 16986 23045 23040
* 18502 1
= 23047 22620
= 1 22741
= 22741 1
* 590 380
* 23051 16986
* 597 636
* 23053 18502
* 1 18502
= 23054 23055
spec 8135 380 8136
refl 23052
law 23058
subst 23056 23051 16986 23057 23059
= 1 23054
* 23053 1
* 597 646
= 23062 23063
spec 8148 380 8149
spec 23064 16986 23065
subst 23061 23052 22739 23066 23059
subst 23050 23052 22569 23060 23067
refl 22739
law 23069
subst 23049 22739 22569 23068 23070
refl 22570
law 23072
subst 23048 22569 22739 23071 23073
subst 22743 16986 22738 23046 23074
* 5422 1
* 17535 23076
* 22744 4684
= 23077 23078
* 17581 59
* 643 5689
= 23080 23081
all 23082
* 11852 59
* 952 70
= 23084 23085
all 23086
all 23087
spec 436 168 2667
spec 23088 590 23089
spec 23083 2183 23090
spec 23079 22603 23091
subst 22737 22740 22570 23075 23092
refl 22624
law 23094
subst 22736 22624 22570 23093 23095
refl 22618
law 23097
subst 22735 22570 22624 23096 23098
subst 22623 22626 22609 22733 23099
+ 22615 1
= 22616 23101
refl 22614
law 23103
subst 23102 22568 22571 2667 23104
subst 22617 22618 22609 23100 23105
+ 22596 1
* 18503 23107
+ 22615 22711
= 23108 23109
* 22585 8
+ 22586 22717
= 23111 23112
all 23113
spec 74 16987 2667
spec 23114 22604 23115
spec 23110 1 23116
subst 22612 22614 22609 23106 23117
mp 22610 22611 23118
intro 23119
mp 22602 22606 23120
intro 23121
mp 22594 2667 23122
intro 23123
gen 23124
mp 22574 22583 23125
intro 23126
dne 23127
mp 22567 2667 23128
intro 23129
gen 23130
mp 22471 22558 23131
intro 23132
dne 23133
mp 22468 2667 23134
intro 23135
gen 23136
mp 233 2667 23137
intro 23138
dne 23139
intro 23140
intro 23141
intro 23142
intro 23143
gen 23144
gen 23145
gen 23146
gen 23147
mp 479 22458 23148
intro 23149
* 15653 69
= 23151 1
* 112 83
* 112 69
* 127 23154
= 23155 1
* 112 13281
* 146 148
= 1 23158
spec 22811 70 22812
refl 432
law 23161
subst 23159 432 23157 23160 23162
= 23155 4992
= 23154 1
* 17 148
= 1 23166
= 23166 1
= 23166 70
refl 13281
law 23170
subst 23169 70 5979 22037 23171
subst 23168 22401 22268 22422 23172
subst 23167 13281 22268 23173 23171
* 17 64
= 22781 1
* 1 69
= 22790 59
refl 23177
law 23179
subst 23178 69 5576 5784 23180
* 5979 5
spec 22031 5 22032
* 70 5
= 22802 5979
refl 23184
law 23186
subst 23185 70 5979 22037 23187
= 1 22802
spec 5654 5 22042
subst 23189 23184 23175 23190 23187
subst 23176 23184 23182 23188 23191
subst 23176 23182 23177 23183 23192
subst 23176 23177 22268 23181 23193
= 23154 335
refl 83
law 23196
subst 23195 59 64 13316 23197
subst 23165 23175 22268 23194 23198
subst 23165 22268 13281 23174 23199
refl 23153
law 23201
subst 23164 83 13281 23200 23202
subst 23156 23157 432 23163 23203
spec 21339 59 21340
subst 23152 23153 432 23204 23205
gen 23206
gen 23207
gen 23208
gen 23209
mp 437 23150 23210
intro 23211
spec 419 1 2667
mp 326 23213 2667
* 17 21929
s 23215
= 979 23216
imp 23217 89
all 23218
imp 23219 89
s 59
* 6 23221
= 23222 423
spec 23218 23221 2667
s 64
* 193 23225
* 1 1
* 1 23227
s 23228
= 23226 23229
subst 2907 5 193 2667 3233
* 6 5
s 23232
* 17223 23233
= 23234 1
+ 23227 23228
+ 23227 23236
+ 23227 23237
+ 1 23238
+ 1 23239
+ 1 23240
+ 51 23241
+ 51 23242
* 193 193
* 193 23244
s 23245
* 6 6
* 6 23247
s 23248
= 1 23249
= 23249 1
+ 23242 51
+ 421 422
+ 421 23253
+ 421 23254
+ 5 23255
+ 5 23256
+ 5 23257
+ 51 23258
+ 23259 51
= 23260 1
+ 23241 51
+ 51 23262
+ 23258 51
+ 51 23264
= 23265 313
= 23264 1
+ 51 23240
+ 1 23268
spec 21457 23240 21459
+ 23240 51
+ 1 23271
+ 23257 51
+ 5 23273
= 23274 8
= 23273 1
+ 51 23239
+ 1 23277
spec 21457 23239 21459
+ 23239 51
+ 1 23280
+ 23256 51
+ 5 23282
= 23283 8
= 23282 1
+ 51 23238
+ 1 23286
spec 21457 23238 21459
+ 23238 51
+ 1 23289
+ 23255 51
+ 5 23291
= 23292 8
= 23291 1
+ 51 23237
+ 23227 23295
+ 421 313
+ 421 1
+ 51 23298
= 23297 23299
+ 21929 8
+ 21929 1
+ 5 23302
= 23301 23303
all 23304
spec 34 23227 2667
spec 23305 51 23306
spec 23300 23237 23307
+ 23237 51
+ 23227 23309
+ 23254 51
+ 421 23311
= 23312 23298
= 23311 1
+ 51 23236
+ 23227 23315
spec 23300 23236 23307
+ 23236 51
+ 23227 23318
+ 23253 51
+ 421 23320
= 23321 23298
= 23320 1
+ 51 23228
+ 23227 23324
spec 23300 23228 23307
+ 23228 51
+ 23227 23327
+ 422 51
+ 421 23329
= 23330 23298
+ 422 1
+ 1 422
= 23332 23333
spec 15 23228 2667
spec 23334 51 23335
refl 23328
law 23337
subst 23331 23327 23324 23336 23338
+ 23253 1
+ 421 23332
= 23340 23341
+ 21929 5
+ 23343 1
= 23344 23301
all 23345
spec 23 23227 2667
spec 23346 23228 23347
spec 23342 51 23348
subst 23323 23328 23325 23339 23349
subst 23323 23325 23315 23326 23350
refl 23319
law 23352
subst 23322 23318 23315 23351 23353
+ 23254 1
+ 421 23340
= 23355 23356
spec 23346 23236 23347
spec 23357 51 23358
subst 23314 23319 23316 23354 23359
subst 23314 23316 23295 23317 23360
refl 23310
law 23362
subst 23313 23309 23295 23361 23363
+ 23255 1
+ 421 23355
= 23365 23366
spec 23346 23237 23347
spec 23367 51 23368
subst 23294 23310 23296 23364 23369
subst 23294 23296 23286 23308 23370
refl 23290
law 23372
subst 23293 23289 23286 23371 23373
+ 23256 1
+ 5 23365
= 23375 23376
spec 22 23238 4832
spec 23377 51 23378
subst 23285 23290 23287 23374 23379
subst 23285 23287 23277 23288 23380
refl 23281
law 23382
subst 23284 23280 23277 23381 23383
+ 23257 1
+ 5 23375
= 23385 23386
spec 22 23239 4832
spec 23387 51 23388
subst 23276 23281 23278 23384 23389
subst 23276 23278 23268 23279 23390
refl 23272
law 23392
subst 23275 23271 23268 23391 23393
+ 23258 1
+ 5 23385
= 23395 23396
spec 22 23240 4832
spec 23397 51 23398
subst 23267 23272 23269 23394 23399
subst 23267 23269 23242 23270 23400
refl 23263
law 23402
subst 23266 23262 23242 23401 23403
+ 23259 1
+ 51 23395
= 23405 23406
spec 4639 23241 4640
spec 23407 51 23408
subst 23261 23263 23243 23404 23409
s 23242
= 1 23260
+ 23242 0
s 23413
+ 23259 0
s 23415
= 23416 193
add0 23242
law 23418
refl 23414
law 23420
subst 23417 23413 23242 23419 23421
addS 23242 0
law 23423
subst 23261 23414 23411 23422 23424
refl 23252
law 23426
subst 23412 23252 23411 23425 23427
= 23249 193
= 23248 1
+ 1 23227
+ 1 23431
+ 51 23432
* 313 23433
+ 5 421
+ 5 23435
+ 51 23436
* 4635 23437
= 23438 1
+ 1 23237
+ 23433 23440
+ 5 23254
+ 23437 23442
= 23443 1
+ 23432 23440
+ 51 23445
+ 23436 23442
+ 51 23447
= 23448 313
= 23447 1
+ 23431 23440
+ 1 23451
+ 23435 23442
+ 5 23453
= 23454 8
= 23453 1
+ 23227 23440
+ 1 23457
+ 421 23442
+ 5 23459
= 23460 8
+ 421 8
+ 5 23298
= 23462 23463
spec 23305 1 23306
spec 23464 23237 23465
refl 23458
law 23467
subst 23461 23457 23239 23466 23468
+ 23435 1
= 23470 23463
spec 22 23227 4832
spec 23471 23440 23472
subst 23456 23458 23240 23469 23473
refl 23452
law 23475
subst 23455 23451 23240 23474 23476
+ 23436 1
+ 5 23470
= 23478 23479
spec 22 23431 4832
spec 23480 23440 23481
subst 23450 23452 23241 23477 23482
refl 23446
law 23484
subst 23449 23445 23241 23483 23485
+ 23437 1
+ 51 23478
= 23487 23488
spec 4639 23432 4640
spec 23489 23440 23490
subst 23444 23446 23242 23486 23491
* 51 23433
* 1 23433
+ 23493 23494
* 51 23437
* 5 23437
+ 23496 23497
= 23498 1
+ 23433 23494
+ 23437 23497
= 23501 23487
= 23497 1
* 1 23432
+ 52 23504
* 5 23436
+ 4908 23506
= 23507 1
+ 1 23504
+ 5 23506
= 23510 8
= 23506 1
* 1 23431
+ 23227 23513
* 5 23435
+ 421 23515
= 23516 23298
* 5 8
+ 421 59
= 23518 23519
spec 73 1 4919
spec 23520 23227 23521
refl 23514
law 23523
subst 23517 23513 23236 23522 23524
spec 23520 23431 23521
subst 23512 23514 23237 23525 23526
refl 23509
law 23528
subst 23511 23504 23237 23527 23529
+ 1 23506
= 23507 23531
refl 23505
law 23533
subst 23532 52 1 4912 23534
subst 23508 23509 23440 23530 23535
spec 4918 23432 4920
subst 23503 23505 23440 23536 23537
refl 23500
law 23539
subst 23502 23494 23440 23538 23540
+ 1 23497
= 23498 23542
= 23496 1
* 51 23432
+ 4699 23545
* 51 23436
+ 4699 23547
= 23548 1
+ 51 23545
+ 51 23547
= 23551 313
= 23547 1
* 51 23431
+ 55 23554
* 51 23435
+ 244 23556
= 23557 1
+ 1 23554
+ 5 23556
= 23560 8
= 23556 1
* 51 23227
+ 55 23563
* 51 421
+ 244 23565
= 23566 1
+ 1 23563
+ 5 23565
= 23569 8
spec 56 23227 2667
refl 23568
law 23572
subst 23570 23563 23227 23571 23573
+ 1 23565
= 23566 23575
refl 23564
law 23577
subst 23576 55 1 4959 23578
subst 23567 23568 23431 23574 23579
spec 4725 1 4726
spec 4724 23227 23581
subst 23562 23564 23431 23580 23582
refl 23559
law 23584
subst 23561 23554 23431 23583 23585
+ 1 23556
= 23557 23587
refl 23555
law 23589
subst 23588 55 1 4959 23590
subst 23558 23559 23432 23586 23591
spec 4724 23431 23581
subst 23553 23555 23432 23592 23593
refl 23550
law 23595
subst 23552 23545 23432 23594 23596
+ 1 23547
= 23548 23598
refl 23546
law 23600
subst 23599 4699 51 4714 23601
subst 23549 23550 23433 23597 23602
spec 4721 23432 4727
subst 23544 23546 23433 23603 23604
refl 23495
law 23606
subst 23543 23493 23433 23605 23607
subst 23499 23500 23441 23541 23608
spec 4740 1 4741
spec 4739 23433 23610
subst 23439 23495 23441 23609 23611
subst 23439 23441 23242 23492 23612
* 313 23244
* 4635 23247
= 23615 4737
= 23247 1
* 313 313
* 4635 4635
= 23619 1
+ 313 23431
spec 4638 23431 22525
* 1 313
+ 4719 23623
* 51 4635
* 5 4635
+ 23625 23626
= 23627 1
+ 313 23623
+ 4635 23626
= 23630 4636
= 23626 1
+ 52 23227
+ 4908 421
+ 1 421
= 23634 23635
refl 23633
law 23637
subst 23636 52 1 4912 23638
spec 4918 1 4920
subst 23632 23633 23431 23639 23640
refl 23629
law 23642
subst 23631 23623 23431 23641 23643
+ 1 23626
= 23627 23645
= 23625 1
+ 4699 244
= 23648 1
+ 51 55
+ 51 244
= 23651 313
refl 23650
law 23653
subst 23652 55 1 4959 23654
+ 1 244
= 23648 23656
refl 4720
law 23658
subst 23657 4699 51 4714 23659
subst 23649 23650 313 23655 23660
spec 4721 1 4727
subst 23647 4720 313 23661 23662
refl 23624
law 23664
subst 23646 4719 313 23663 23665
subst 23628 23629 23621 23644 23666
spec 4739 313 23610
subst 23620 23624 23621 23667 23668
subst 23620 23621 23433 23622 23669
* 313 193
* 4635 6
= 23672 4737
refl 23671
law 23674
subst 23673 193 313 22547 23675
* 1 6
= 23247 23677
refl 23244
law 23679
subst 23678 193 313 22547 23680
subst 23617 23671 23618 23676 23681
subst 23617 23618 23433 23670 23682
refl 23614
law 23684
subst 23616 23244 23433 23683 23685
* 1 23247
= 23248 23687
refl 23245
law 23689
subst 23688 193 313 22547 23690
subst 23430 23614 23434 23686 23691
subst 23430 23434 23242 23613 23692
refl 23246
law 23694
subst 23429 23245 23242 23693 23695
subst 23251 23411 23252 23428 23696
subst 23251 23252 23243 23410 23697
subst 23250 23246 23243 23698 23695
+ 51 313
+ 51 23431
* 23700 23701
+ 51 4635
+ 51 23435
* 23703 23704
= 23705 1
+ 1 23440
+ 51 23707
+ 23701 23708
+ 5 23442
+ 51 23710
+ 23704 23711
= 23712 1
+ 23431 23708
+ 51 23714
+ 23435 23711
+ 51 23716
= 23717 313
= 23716 1
+ 23227 23708
+ 1 23720
+ 421 23711
+ 5 23722
= 23723 8
= 23722 1
+ 23227 23707
+ 51 23726
+ 421 23710
+ 51 23728
= 23729 313
= 23728 1
spec 23464 23440 23465
subst 23731 23458 23240 23469 23732
refl 23727
law 23734
subst 23730 23726 23240 23733 23735
spec 23300 23707 23307
subst 23725 23727 23268 23736 23737
refl 23721
law 23739
subst 23724 23720 23268 23738 23740
spec 23471 23708 23472
subst 23719 23721 23269 23741 23742
subst 23719 23269 23242 23270 23743
refl 23715
law 23745
subst 23718 23714 23242 23744 23746
+ 23704 1
+ 51 23470
= 23748 23749
spec 4639 23431 4640
spec 23750 23708 23751
subst 23713 23715 23243 23747 23752
* 51 23701
* 313 23701
+ 23754 23755
* 51 23704
* 4635 23704
+ 23757 23758
= 23759 1
+ 23701 23755
+ 23704 23758
= 23762 23748
= 23758 1
+ 1 23236
+ 23701 23765
+ 5 23253
+ 23704 23767
= 23768 1
+ 23431 23765
+ 51 23770
+ 23435 23767
+ 51 23772
= 23773 313
= 23772 1
+ 23227 23765
+ 1 23776
+ 421 23767
+ 5 23778
= 23779 8
spec 23464 23236 23465
refl 23777
law 23782
subst 23780 23776 23440 23781 23783
spec 23471 23765 23472
subst 23775 23777 23707 23784 23785
refl 23771
law 23787
subst 23774 23770 23707 23786 23788
spec 23750 23765 23751
subst 23769 23771 23708 23789 23790
* 1 23701
+ 23754 23792
* 5 23704
+ 23757 23794
= 23795 1
+ 23701 23792
+ 23704 23794
= 23798 23748
= 23794 1
+ 52 23513
+ 4908 23515
= 23802 1
+ 1 23513
+ 5 23515
= 23805 8
refl 23804
law 23807
subst 23806 23513 23236 23522 23808
+ 1 23515
= 23802 23810
refl 23801
law 23812
subst 23811 52 1 4912 23813
subst 23803 23804 23765 23809 23814
spec 4918 23431 4920
subst 23800 23801 23765 23815 23816
refl 23797
law 23818
subst 23799 23792 23765 23817 23819
+ 1 23794
= 23795 23821
= 23757 1
+ 4699 23554
+ 4699 23556
= 23825 1
+ 51 23554
+ 51 23556
= 23828 313
refl 23827
law 23830
subst 23829 23554 23431 23583 23831
= 23825 23587
refl 23824
law 23834
subst 23833 4699 51 4714 23835
subst 23826 23827 23701 23832 23836
spec 4721 23431 4727
subst 23823 23824 23701 23837 23838
refl 23793
law 23840
subst 23822 23754 23701 23839 23841
subst 23796 23797 23766 23820 23842
spec 4739 23701 23610
subst 23764 23793 23766 23843 23844
subst 23764 23766 23708 23791 23845
refl 23761
law 23847
subst 23763 23755 23708 23846 23848
+ 1 23758
= 23759 23850
refl 23756
law 23852
subst 23851 23754 23701 23839 23853
subst 23760 23761 23709 23849 23854
* 23703 1
+ 55 4737
= 23856 23857
spec 4740 313 4741
spec 23858 23701 23859
subst 23706 23756 23709 23855 23860
subst 23706 23709 23243 23753 23861
* 193 1
s 23863
* 23700 23864
* 23703 23233
= 23866 23856
= 23233 1
+ 23431 51
+ 23435 51
= 23870 1
+ 51 23227
+ 1 23872
spec 21457 23227 21459
+ 23227 51
+ 1 23875
+ 421 51
+ 5 23877
= 23878 8
= 23298 23635
spec 15 23227 2667
spec 23880 51 23881
refl 23876
law 23883
subst 23879 23875 23872 23882 23884
spec 23471 51 23472
subst 23871 23876 23873 23885 23886
subst 23871 23873 23701 23874 23887
s 23431
= 1 23870
+ 23431 0
s 23891
+ 23435 0
s 23893
= 23894 193
add0 23431
law 23896
refl 23892
law 23898
subst 23895 23891 23431 23897 23899
addS 23431 0
law 23901
subst 23871 23892 23889 23900 23902
refl 23869
law 23904
subst 23890 23869 23889 23903 23905
= 23233 193
= 23232 1
* 313 1
* 4635 5
= 23910 1
+ 55 23227
+ 244 421
= 23913 23635
refl 23912
law 23915
subst 23914 55 1 4959 23916
spec 4739 1 23610
subst 23911 23912 23431 23917 23918
= 23232 64
refl 23863
law 23921
subst 23920 193 313 22547 23922
subst 23908 23909 23431 23919 23923
refl 23864
law 23925
subst 23907 23863 23431 23924 23926
subst 23868 23889 23869 23906 23927
subst 23868 23869 23701 23888 23928
refl 23865
law 23930
subst 23867 23864 23701 23929 23931
* 1 23233
= 23234 23933
s 193
= 17223 1
+ 313 51
+ 4635 51
= 23938 1
+ 51 8697
+ 51 22503
= 23941 313
refl 23940
law 23943
subst 23942 8697 313 22530 23944
spec 4638 51 22525
subst 23939 23940 23700 23945 23946
s 313
= 1 23938
+ 313 0
s 23950
+ 4635 0
s 23952
= 23953 193
add0 313
law 23955
refl 23951
law 23957
subst 23954 23950 313 23956 23958
addS 313 0
law 23960
subst 23939 23951 23948 23959 23961
refl 23937
law 23963
subst 23949 23937 23948 23962 23964
= 17223 193
refl 23935
law 23967
subst 23966 193 313 22547 23968
subst 23936 23948 23937 23965 23969
subst 23936 23937 23700 23947 23970
* 23935 23864
refl 23972
law 23973
subst 23934 23935 23700 23971 23974
subst 23235 23865 23702 23932 23975
subst 23235 23702 23243 23862 23976
subst 23235 23243 23246 23699 23977
subst 23230 193 5 23231 23978
mp 23223 23224 23979
intro 23980
mp 23220 2667 23981
intro 23982
gen 23983
mp 196 23214 23984
intro 23985
dne 23986
intro 23987
gen 23988
mp 429 23212 23989
intro 23990
spec 5460 1 5461
mp 326 23992 2667
mp 5458 23993 9117
intro 23994
mp 192 9129 23995
intro 23996
gen 23997
mp 420 23991 23998
intro 23999
imp 407 89
all 24001
= 18889 17
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 691 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
* 193 5
spec 397 24013 2667
spec 24012 17 24014
imp 699 89
all 24016
imp 24017 89
spec 24016 1 2667
imp 18896 699
* 459 1
+ 24021 5
= 24022 590
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
imp 16721 24027
imp 24028 89
imp 24029 16730
all 24030
= 400 597
imp 24032 89
all 24033
imp 24034 89
imp 24035 89
imp 268 24036
imp 24037 89
= 597 270
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
imp 268 24043
imp 24044 89
imp 24038 24045
all 24046
all 24047
spec 411 112 2667
spec 24048 17 24049
spec 24031 5 24050
spec 24020 1 24051
mp 407 24052 2667
mp 277 24019 24053
intro 24054
mp 24018 2667 24055
intro 24056
gen 24057
mp 24002 24015 24058
intro 24059
dne 24060
gen 24061
gen 24062
gen 24063
mp 418 24000 24064
intro 24065
mp 406 2667 19035
intro 24067
dne 24068
mp 268 2667 24069
mp 404 2667 2667
intro 24071
intro 24072
mp 406 2667 24073
intro 24074
dne 24075
spec 542 1 2667
= 1 19048
subst 24078 400 127 2667 19056
subst 15887 400 270 19057 24079
mp 271 24077 24080
intro 24081
mp 544 2667 24082
intro 24083
gen 24084
mp 403 24076 24085
intro 24086
dne 24087
mp 274 24070 24088
intro 24089
intro 24090
gen 24091
gen 24092
gen 24093
gen 24094
mp 412 24066 24095
intro 24096
= 386 168
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
imp 384 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 396 24107
all 24108
= 7 168
imp 24110 89
all 24111
imp 24112 89
+ 979 5
= 24114 0
imp 24115 89
all 24116
imp 24117 89
imp 24118 89
imp 24113 24119
imp 24120 89
imp 24121 89
all 24122
imp 24123 89
ind 396
+ 58 0
= 24126 0
imp 24127 89
all 24128
imp 24129 89
imp 24130 89
imp 317 24131
imp 24132 89
spec 24122 0 2667
mp 317 2667 22473
* 193 0
+ 24136 0
= 24137 0
spec 24128 0 2667
* 6 0
+ 24140 0
= 24141 1
mul0 193
law 24143
add0 24136
law 24145
subst 24142 24136 0 24144 24146
mp 24138 24139 24147
intro 24148
mp 24130 24135 24149
intro 24150
mp 24133 24134 24151
intro 24152
mp 24124 24125 24153
+ 646 5
= 24155 380
imp 24156 89
all 24157
imp 24158 89
imp 24159 89
imp 10694 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
mp 390 2667 2667
intro 24166
intro 24167
mp 392 2667 24168
intro 24169
dne 24170
+ 11226 5
= 24172 636
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
imp 21693 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
= 6 380
imp 24183 89
= 9801 636
imp 24185 89
all 24186
imp 24187 89
+ 646 168
= 24189 380
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
imp 24188 24194
imp 24195 89
spec 24180 6 2667
imp 22502 89
imp 24198 9871
imp 14326 24199
spec 210 6 2667
spec 24200 380 24201
mp 18238 24202 2667
mp 24184 24203 2667
mp 24188 2667 24204
+ 385 6
= 24206 168
spec 24191 1 2667
+ 643 168
= 24209 1
s 386
s 19078
= 24212 193
refl 24211
law 24214
subst 24213 386 17 2667 24215
addS 385 5
law 24217
subst 24210 24211 168 24216 24218
mp 24207 24208 24219
intro 24220
mp 24193 24205 24221
intro 24222
mp 24196 24197 24223
intro 24224
mp 24182 2667 24225
intro 24226
+ 646 0
= 24228 380
imp 24229 89
all 24230
imp 24231 89
imp 24232 89
imp 16316 24233
imp 24234 89
spec 24180 0 2667
spec 317 112 2667
mp 16316 2667 24237
* 380 193
+ 24239 0
= 24240 168
spec 24230 193 2667
+ 19480 0
= 24243 1
+ 385 380
= 19326 1
+ 64 1
+ 64 168
= 24247 24248
= 1 636
= 1 168
refl 6
law 24252
subst 24251 6 380 2667 24253
refl 380
law 24255
subst 24250 380 6 24254 24256
+ 58 6
refl 24258
law 24259
subst 24249 6 380 24257 24260
subst 24246 24206 168 24219 24261
mulS 380 1
law 24263
add0 24239
law 24265
subst 24244 24239 24245 24264 24266
subst 24244 24245 168 24262 24267
mp 24241 24242 24268
intro 24269
mp 24232 24238 24270
intro 24271
mp 24235 24236 24272
intro 24273
mp 24182 2667 24274
intro 24275
mp 24184 24227 24276
intro 24277
dne 24278
mp 24182 2667 24279
intro 24280
gen 24281
mp 389 24171 24282
intro 24283
dne 24284
intro 24285
mp 392 2667 19217
intro 24287
dne 24288
mp 384 24286 24289
mp 24165 2667 24290
intro 24291
gen 24292
mp 395 2667 24293
intro 24294
dne 24295
intro 24296
gen 24297
mp 24109 24154 24298
gen 24299
mp 398 24097 24300
intro 24301
imp 9876 365
imp 326 24303
all 24304
imp 24305 369
imp 24306 89
imp 24307 89
imp 326 24308
imp 24309 89
imp 24310 89
all 24311
imp 24312 89
imp 377 24313
all 24314
imp 9050 365
imp 326 24316
all 24317
imp 24318 200
imp 24319 89
imp 24320 89
imp 326 24321
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
ind 377
= 59 168
imp 24328 89
all 24329
imp 24330 89
imp 9050 24331
imp 326 24332
all 24333
imp 102 89
imp 24334 24335
imp 24336 89
imp 24337 89
imp 317 24338
imp 24339 89
spec 24324 193 2667
= 313 0
imp 24342 89
all 24343
imp 24344 89
spec 181 0 2667
imp 108 326
imp 322 24347
all 24348
spec 125 51 2667
spec 24349 1 24350
spec 24348 0 24351
mp 326 24352 2667
mp 9050 24353 2667
mp 24345 24346 24354
intro 24355
dne 24356
intro 24357
intro 24358
gen 24359
mp 24334 2667 24360
mp 102 24361 18871
intro 24362
mp 24337 24135 24363
intro 24364
mp 24340 24341 24365
intro 24366
mp 24326 24327 24367
= 8 636
imp 24369 89
all 24370
imp 24371 89
imp 24372 365
imp 326 24373
all 24374
imp 710 89
imp 24375 24376
imp 24377 89
imp 24378 89
imp 326 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
* 5 168
= 313 24385
imp 24386 89
all 24387
imp 24388 89
* 17 380
= 59 24390
imp 24391 89
all 24392
imp 24393 89
imp 9876 24394
imp 326 24395
all 24396
= 113 24385
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
imp 24397 24402
imp 24403 89
imp 24404 89
imp 24389 24405
imp 24406 89
spec 24382 23677 2667
= 313 168
imp 24409 89
all 24410
imp 24411 89
spec 333 1 2667
spec 332 6 24413
mp 326 24414 2667
spec 317 5 2667
mp 24412 24415 24416
mp 24389 2667 24417
imp 24251 89
= 70 112
imp 24420 89
all 24421
imp 24422 89
= 70 148
imp 24424 89
all 24425
imp 24426 89
imp 24423 24427
spec 346 1 2667
spec 345 5 24429
spec 24428 168 24430
imp 445 494
imp 326 24432
spec 24433 1 2667
mp 326 24434 2667
spec 348 17 21812
spec 209 168 21810
mp 9876 24437 2667
mp 24419 24438 2667
mp 384 24436 24439
mp 361 24435 24440
mp 365 24431 24441
mp 24394 2667 24442
intro 24443
= 64 24385
spec 24392 5 2667
= 5979 24390
subst 3239 1 168 2667 3260
= 385 8430
spec 66 168 2667
spec 24449 5 24450
subst 24447 168 1 24448 24451
mp 24445 24446 24452
intro 24453
mp 24394 2667 24454
intro 24455
mp 24419 24444 24456
intro 24457
dne 24458
intro 24459
intro 24460
gen 24461
mp 24397 2667 24462
= 8 24385
imp 24464 89
all 24465
imp 24466 89
spec 18031 1 18032
spec 19705 23677 24468
mp 121 24469 2667
spec 356 1 2667
spec 355 6 24471
mp 24412 24472 24416
mp 24467 24470 24473
mp 24401 24463 24474
intro 24475
mp 24404 24418 24476
intro 24477
mp 24407 24408 24478
intro 24479
intro 24480
mp 121 2667 2667
intro 24482
intro 24483
mp 370 2667 24484
intro 24485
dne 24486
mp 121 24481 24487
intro 24488
mp 368 2667 2667
intro 24490
intro 24491
mp 370 2667 24492
intro 24493
dne 24494
mp 368 24489 24495
intro 24496
mp 371 2667 2667
intro 24498
intro 24499
mp 373 2667 24500
intro 24501
dne 24502
mp 371 24497 24503
intro 24504
mp 373 2667 18199
intro 24506
dne 24507
mp 326 24505 24508
intro 24509
mp 374 24510 2667
mp 24384 2667 24511
intro 24512
gen 24513
mp 376 2667 24514
intro 24515
dne 24516
intro 24517
gen 24518
mp 24315 24368 24519
gen 24520
mp 379 24302 24521
intro 24522
+ 20198 1
= 24524 69
imp 24525 89
all 24526
imp 24527 89
= 25 20198
imp 24529 89
all 24530
imp 24531 89
= 113 20870
imp 24533 89
all 24534
imp 24535 89
+ 20870 1
= 24537 5
imp 24538 89
all 24539
imp 24540 89
imp 24541 121
imp 24536 24542
spec 19706 4908 19707
spec 24543 59 24544
= 5 4908
imp 3030 121
spec 110 5 2667
spec 24547 4908 24548
= 1 20198
refl 4908
law 24551
subst 24550 4908 5 20216 24552
mp 24546 24549 24553
mp 24532 24545 24554
= 24537 148
imp 24556 89
all 24557
imp 24558 89
imp 326 24559
imp 10434 24560
= 147 5248
imp 24562 89
all 24563
imp 24564 89
imp 108 24565
imp 10490 24566
all 24567
= 2422 112
imp 24569 89
all 24570
imp 24571 89
+ 5620 1
= 24573 148
imp 24574 89
all 24575
imp 24576 89
imp 108 24577
imp 24572 24578
all 24579
all 24580
spec 157 5 2667
spec 24581 5 24582
spec 24568 51 24583
spec 24561 1 24584
mp 10831 24585 18232
mp 326 24586 2667
mp 24528 24555 24587
intro 24588
gen 24589
gen 24590
mp 357 24523 24591
intro 24592
+ 3255 1
= 24594 22503
imp 24595 89
all 24596
imp 24597 89
= 11997 18
imp 24599 89
all 24600
imp 24601 89
imp 24602 19703
all 24603
spec 166 5 2667
spec 24604 1 24605
spec 164 51 24606
= 169 22503
imp 24608 89
all 24609
imp 24610 89
= 24594 168
imp 24612 89
all 24613
imp 24614 89
+ 3347 1
= 24616 380
imp 24617 89
all 24618
imp 24619 89
= 24616 5
imp 24621 89
all 24622
imp 24623 89
imp 14326 24624
imp 24620 24625
+ 3269 1
= 24627 17
imp 24628 89
all 24629
imp 24630 89
= 24627 5
imp 24632 89
all 24633
imp 24634 89
imp 108 24635
imp 24631 24636
all 24637
spec 125 22503 2667
spec 24638 6 24639
spec 24626 8697 24640
= 22503 6
imp 22506 24624
spec 110 22503 2667
spec 24643 6 24644
subst 24251 6 4635 22518 24253
subst 22506 4635 6 24646 22504
mp 24642 24645 24647
mp 24615 24641 24648
= 7 22503
imp 24650 89
all 24651
imp 24652 89
= 740 168
imp 24654 89
all 24655
imp 24656 89
imp 186 14326
imp 24657 24658
spec 14331 193 14332
spec 24659 8697 24660
mp 173 24661 2667
= 193 8697
imp 22528 186
spec 110 193 2667
spec 24664 8697 24665
subst 22531 8697 313 22530 22545
subst 22528 313 8697 24667 22547
mp 24663 24666 24668
mp 24653 24662 24669
mp 24611 24649 24670
mp 24598 24607 24671
intro 24672
gen 24673
gen 24674
mp 350 24593 24675
intro 24676
= 4992 430
imp 24678 89
all 24679
imp 24680 89
* 112 64
= 24682 69
spec 24679 64 2667
* 127 5576
= 24685 1
* 335 5
* 5248 17
= 24688 5979
refl 24687
law 24690
subst 24689 335 17 2667 24691
= 1 24688
spec 13073 1 13074
spec 5615 5 24694
subst 24693 24687 24682 24695 24691
subst 24686 24687 69 24692 24696
mp 24683 24684 24697
intro 24698
mp 24681 2667 24699
intro 24700
gen 24701
mp 338 2667 24702
intro 24703
dne 24704
intro 24705
gen 24706
gen 24707
gen 24708
mp 347 24677 24709
intro 24710
+ 4699 1
= 24712 69
imp 24713 89
all 24714
imp 24715 89
= 313 4699
imp 24717 89
all 24718
imp 24719 89
= 24712 5
imp 24721 89
all 24722
imp 24723 89
imp 24724 326
imp 24720 24725
spec 24349 4699 24350
spec 24726 59 24727
= 51 4699
spec 3236 4699 3237
= 1 4699
refl 4699
law 24732
subst 24731 4699 51 4714 24733
mp 24729 24730 24734
mp 24720 24728 24735
= 24712 148
imp 24737 89
all 24738
imp 24739 89
imp 326 24740
imp 571 24741
= 19750 5248
imp 24743 89
all 24744
imp 24745 89
imp 108 24746
imp 441 24747
all 24748
spec 19765 5 19766
spec 24749 51 24750
spec 24742 1 24751
mp 322 24752 2667
mp 326 24753 2667
mp 24716 24736 24754
intro 24755
intro 24756
gen 24757
gen 24758
mp 334 24711 24759
intro 24760
imp 97 317
spec 175 0 2667
spec 24762 1 24763
mp 97 24764 9081
gen 24765
mp 318 24761 24766
intro 24767
= 51 251
imp 24769 89
all 24770
imp 24771 89
imp 24772 89
imp 249 24773
imp 24774 89
= 51 270
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
imp 268 24780
imp 24781 89
= 51 289
imp 24783 89
all 24784
imp 24785 89
imp 24786 89
imp 287 24787
imp 24788 89
imp 24782 24789
imp 262 24790
all 24791
all 24792
imp 24775 89
imp 24793 24794
imp 24795 89
imp 24796 89
imp 24775 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
spec 310 51 2667
s 4699
= 243 24804
imp 24805 89
all 24806
imp 24807 89
* 1 24804
+ 24809 51
= 51 24810
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
imp 24808 24815
imp 24816 89
* 168 51
s 24818
= 7 24819
imp 24820 89
all 24821
imp 24822 89
* 1 24819
+ 24824 5
= 51 24825
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
imp 24823 24830
imp 24831 89
* 281 51
s 24833
= 280 24834
imp 24835 89
all 24836
imp 24837 89
* 1 24834
+ 24839 278
= 51 24840
imp 24841 89
all 24842
imp 24843 89
imp 24844 89
imp 24838 24845
imp 24846 89
imp 24832 24847
imp 262 24848
all 24849
all 24850
imp 24817 89
imp 24851 24852
imp 24853 89
imp 24854 89
imp 24817 24855
imp 24856 89
spec 24800 51 2667
+ 242 0
= 24859 24804
spec 24806 0 2667
= 24859 1
+ 51 51
= 1 24804
= 24804 1
= 1 24863
= 24863 1
+ 51 0
s 24868
= 24869 193
refl 24869
law 24871
subst 24870 24868 51 10702 24872
addS 51 0
law 24874
subst 24867 24869 242 24873 24875
refl 24863
law 24877
subst 24866 24863 242 24876 24878
= 24804 193
refl 24804
law 24881
subst 24880 4699 51 4714 24882
subst 24865 242 24863 24879 24883
subst 24864 24804 24863 24884 24882
+ 24863 0
add0 24863
law 24887
= 24859 22533
refl 24859
law 24890
subst 24889 242 24863 24879 24891
subst 24862 24886 24863 24888 24892
subst 24862 24863 24804 24885 24893
mp 24860 24861 24894
intro 24895
mp 24808 2667 24896
* 0 24804
+ 24898 51
= 51 24899
spec 24812 0 2667
= 1 24899
= 24899 1
+ 0 51
spec 3 51 2667
= 24899 8697
= 24898 1
* 0 24863
spec 49 24863 2667
= 24898 48
refl 24898
law 24911
subst 24910 24804 24863 24884 24912
subst 24907 24908 0 24909 24913
refl 24899
law 24915
subst 24906 24898 0 24914 24916
subst 24903 24904 51 24905 24917
subst 24902 24899 51 24918 24916
mp 24900 24901 24919
intro 24920
mp 24814 24897 24921
intro 24922
mp 24817 2667 24923
mp 24851 2667 18281
mp 24817 24925 24923
intro 24926
mp 24854 24924 24927
intro 24928
mp 24857 24858 24929
intro 24930
mp 24802 24803 24931
intro 24932
mp 312 24768 24933
intro 24934
mp 186 2667 19555
intro 24936
dne 24937
intro 24938
gen 24939
gen 24940
mp 241 24935 24941
intro 24942
imp 3239 89
spec 209 5 21810
imp 369 361
spec 206 5 2667
spec 24946 1 24947
mp 200 24948 2667
mp 204 24945 24949
spec 24547 1 24548
subst 3239 1 5 2667 3260
mp 104 24951 24952
mp 108 2667 24953
intro 24954
mp 24944 24950 24955
intro 24956
gen 24957
gen 24958
mp 237 24943 24959
intro 24960
imp 117 89
= 221 220
* 112 193
= 220 24964
imp 24965 9916
imp 1311 24966
= 24964 221
= 112 5
imp 24968 24969
imp 19703 24970
all 24971
spec 226 5 2667
spec 24972 17 24973
spec 24967 1 24974
imp 24376 445
spec 206 17 2667
spec 24976 5 24977
mp 24962 24978 2667
mp 457 24975 24979
* 112 6
= 1 24981
refl 220
law 24983
subst 24982 220 221 2667 24984
mp 24963 24980 24985
subst 2907 5 17 24986 3233
mp 37 2667 24987
intro 24988
= 24964 220
imp 24990 9914
imp 132 24991
* 127 193
= 24993 221
= 127 5
imp 24994 24995
imp 18028 24996
all 24997
spec 226 17 2667
spec 24998 5 24999
spec 24992 1 25000
mp 117 25001 2667
mp 222 25002 2667
mp 37 2667 25003
intro 25004
mp 24962 24989 25005
intro 25006
dne 25007
intro 25008
gen 25009
gen 25010
gen 25011
mp 230 24961 25012
intro 25013
= 23677 0
= 127 128
= 1 2930
refl 2796
law 25018
subst 25017 2796 112 8579 25019
subst 25016 0 1 9117 25020
subst 14716 113 17 2667 25021
intro 25022
= 24247 0
= 13306 0
imp 25025 191
spec 218 64 2667
spec 25026 1 25027
+ 5576 5
= 25029 1
= 1 24385
mulS 1 5
law 25032
refl 23677
law 25034
subst 25031 23677 24247 25033 25035
subst 25030 23677 0 2667 25036
mp 25024 25028 25037
mp 191 25023 25038
intro 25039
+ 24981 23677
+ 24981 0
= 25041 25042
+ 1 24385
= 25044 22533
= 24385 0
imp 25045 25046
+ 1 24390
= 25048 13
= 24390 5
imp 25049 25050
all 25051
spec 46 23677 2667
spec 25052 0 25053
spec 25047 24981 25054
* 127 168
+ 25056 24385
= 25057 1
* 113 6
* 5970 168
= 25060 1
* 17 6
* 112 168
= 25063 1
+ 25056 0
= 1 25065
add0 24981
law 25067
refl 25042
law 25069
subst 25066 25042 24981 25068 25070
= 1 25056
refl 24981
law 25073
subst 25072 24981 25062 2667 25074
subst 25064 24981 25042 25071 25075
= 25060 2184
refl 25059
law 25078
subst 25077 113 17 2667 25079
subst 25061 25062 25042 25076 25080
+ 8686 112
+ 64 25082
+ 1 25083
= 1 25060
* 8539 4635
+ 5 127
* 25087 8534
= 25088 1
+ 1 64
+ 25090 25082
+ 22758 1
+ 5 13306
= 25092 25093
spec 22 64 4832
spec 25094 25082 25095
* 1 4635
* 112 4635
+ 25097 25098
* 5 8534
* 127 8534
+ 25100 25101
= 25102 1
+ 25090 25098
+ 22758 25101
= 25105 25092
= 25101 1
+ 112 8686
spec 8572 8686 8573
+ 20870 148
* 127 51
+ 25111 146
= 25112 1
+ 112 148
+ 127 146
= 25115 128
refl 25114
law 25117
subst 25116 148 8686 8701 25118
= 25112 8849
spec 53 112 2667
refl 25110
law 25122
subst 25120 20870 112 25121 25123
subst 25113 25114 25108 25119 25124
* 127 313
+ 25111 4992
= 25126 25127
spec 22833 51 22834
spec 25128 5 25129
subst 25107 25110 25108 25125 25130
subst 25107 25108 25082 25109 25131
refl 25104
law 25133
subst 25106 25098 25082 25132 25134
+ 1 25101
= 25102 25136
= 25100 1
+ 52 64
+ 4908 5576
+ 1 5576
= 25140 25141
refl 25139
law 25143
subst 25142 52 1 4912 25144
spec 4918 5 4920
subst 25138 25139 25090 25145 25146
refl 25099
law 25148
subst 25137 25097 25090 25147 25149
subst 25103 25104 25091 25135 25150
* 25087 1
+ 59 4992
= 25152 25153
spec 79 112 4930
spec 25154 4635 25155
subst 25089 25099 25091 25151 25156
subst 25089 25091 25084 25096 25157
* 8539 6
* 25087 168
= 25160 25152
refl 25159
law 25162
subst 25161 6 4635 22518 25163
spec 8572 1 8573
subst 25077 113 8539 25165 25079
subst 25061 25159 25086 25164 25166
subst 25061 25086 25084 25158 25167
subst 25085 25059 25084 25168 25079
+ 25082 25090
+ 8691 127
+ 25171 22758
= 25172 1
+ 64 112
+ 1 25174
+ 8686 25175
+ 5576 127
+ 5 25177
+ 8691 25178
= 25179 1
+ 8686 25174
+ 1 25181
+ 8691 25177
+ 5 25183
= 25184 8
+ 8691 13306
+ 5576 8692
= 25186 25187
spec 22939 64 22940
spec 25188 112 25189
refl 25182
law 25191
subst 25185 25181 25083 25190 25192
spec 22939 1 22940
spec 21963 25174 25194
subst 25180 25182 25084 25193 25195
+ 112 25090
+ 8686 25197
+ 127 22758
+ 8691 25199
= 25200 8692
= 25199 1
+ 112 64
+ 1 25203
+ 127 5576
+ 5 25205
= 25206 8
spec 8572 64 8573
refl 25204
law 25209
subst 25207 25203 25174 25208 25210
spec 20560 64 20561
subst 25202 25204 25175 25211 25212
refl 25198
law 25214
subst 25201 25197 25175 25213 25215
+ 25171 1
+ 8691 128
= 25217 25218
+ 12590 5
+ 25220 1
= 25221 22935
all 25222
spec 23 8686 2667
spec 25223 112 25224
spec 25219 25090 25225
subst 25173 25198 25176 25216 25226
subst 25173 25176 25084 25196 25227
+ 25082 23677
+ 25171 24385
= 25230 25217
= 24385 1
= 24385 59
subst 25233 6 4635 22518 25035
subst 25232 25097 25090 25147 25234
refl 25229
law 25236
subst 25231 23677 25090 25235 25237
= 25057 25044
= 25056 1
= 25056 4992
subst 25241 6 4635 22518 25074
subst 25240 25098 25082 25132 25242
refl 25041
law 25244
subst 25239 24981 25082 25243 25245
subst 25058 25229 25170 25238 25246
subst 25058 25170 25084 25228 25247
subst 25058 25084 25059 25169 25248
subst 25058 25059 25042 25081 25249
mp 25043 25055 25250
mp 25015 25040 25251
mp 9914 2667 25252
intro 25253
gen 25254
mp 116 2667 25255
intro 25256
dne 25257
intro 25258
intro 25259
gen 25260
gen 25261
gen 25262
mp 227 25014 25263
intro 25264
+ 5 193
= 25266 0
= 193 0
imp 25267 25268
imp 217 25269
all 25270
= 22533 0
imp 25272 1648
ind 217
mp 25273 25274 14320
= 9 0
nz 8
law 25277
s 18
= 25279 1
+ 17 6
= 1 25281
addS 5 1
law 25283
refl 25266
law 25285
subst 25282 25266 9 25284 25286
subst 25280 25266 0 2667 25287
mp 25276 25278 25288
intro 25289
dne 25290
intro 25291
intro 25292
gen 25293
mp 25271 25275 25294
gen 25295
mp 219 25265 25296
intro 25297
spec 17204 1 17205
mp 108 25299 2667
mp 187 25300 2667
mp 186 14334 25301
mp 204 25302 2667
mp 10826 14322 25303
intro 25304
dne 25305
intro 25306
intro 25307
gen 25308
gen 25309
mp 215 25298 25310
intro 25311
spec 1303 1 2667
= 10005 1
= 1 133
refl 135
law 25316
subst 25315 135 17 2667 25317
subst 5360 17 135 25318 5362
= 10005 128
+ 51 8539
+ 112 193
+ 127 6
= 1 25323
= 25323 1
+ 112 313
+ 127 4635
= 25327 1
+ 51 113
+ 51 5970
= 25330 313
refl 25329
law 25332
subst 25331 113 8539 25165 25333
+ 127 313
+ 51 128
= 25335 25336
spec 20551 51 20552
spec 25337 1 25338
subst 25328 25329 25321 25334 25339
= 25323 128
refl 25322
law 25342
subst 25341 193 313 22547 25343
subst 25325 25326 25321 25340 25344
subst 25324 25322 25321 25345 25343
+ 8564 1
+ 4408 5
= 25348 1
+ 4408 1
= 25350 25336
spec 4639 112 4640
spec 25351 1 25352
subst 25349 25329 25321 25334 25353
= 10005 13
refl 740
law 25356
subst 25355 380 8564 8589 25357
subst 25314 25347 25321 25354 25358
subst 25314 25321 25322 25346 25359
subst 25320 193 5 23231 25360
subst 25314 135 17 25319 25361
mp 1264 25313 25362
intro 25363
mp 1305 2667 25364
intro 25365
gen 25366
mp 196 9130 25367
intro 25368
dne 25369
mp 1267 2667 25370
intro 25371
= 112 113
= 1 2796
refl 3224
law 25375
subst 25374 3224 17 8548 25376
subst 25373 0 1 9117 25377
subst 9918 25 5 2667 25378
mp 37 2667 25379
intro 25380
dne 25381
mp 1267 2667 25382
intro 25383
mp 192 25372 25384
intro 25385
dne 25386
mp 1267 2667 25387
intro 25388
gen 25389
mp 107 2667 25390
intro 25391
dne 25392
intro 25393
intro 25394
gen 25395
gen 25396
mp 211 25312 25397
intro 25398
imp 238 9810
all 25400
imp 206 25401
all 25402
imp 97 89
imp 25404 9050
all 25405
ind 206
mp 97 2667 9081
intro 25408
dne 25409
intro 25410
gen 25411
mp 25406 25407 25412
spec 175 1 2667
spec 174 17 25414
spec 24976 1 2667
= 637 6
imp 25417 89
all 25418
imp 25419 89
imp 710 25420
spec 175 17 2667
spec 25421 1 25422
mp 121 25423 2667
subst 9923 193 5 23231 25424
mp 1267 2667 25425
intro 25426
mp 369 25416 25427
mp 361 25415 25428
subst 24372 193 5 23231 25429
mp 8938 2667 25430
intro 25431
gen 25432
mp 196 9130 25433
intro 25434
dne 25435
mp 9810 2667 25436
intro 25437
spec 97 6 2667
subst 9876 0 1 9117 25439
mp 9810 2667 25440
intro 25441
mp 192 25438 25442
intro 25443
dne 25444
intro 25445
gen 25446
intro 25447
gen 25448
mp 25403 25413 25449
mp 207 25399 25450
intro 25451
imp 25268 89
= 6 193
imp 25454 89
all 25455
imp 25456 89
imp 25453 25457
imp 198 25458
all 25459
imp 1648 89
= 0 193
imp 25462 89
all 25463
imp 25464 89
imp 25461 25465
ind 198
mp 1648 2667 9084
intro 25468
dne 25469
intro 25470
mp 25466 25467 25471
= 193 193
spec 25455 1 2667
refl 193
law 25475
mp 25473 25474 25476
intro 25477
intro 25478
intro 25479
gen 25480
mp 25460 25472 25481
mp 199 25452 25482
intro 25483
spec 110 1 2667
spec 109 5 25485
subst 2907 5 1 2667 3233
mp 3239 25486 25487
mp 204 14335 25488
mp 10826 14322 25489
intro 25490
intro 25491
gen 25492
gen 25493
mp 190 25484 25494
intro 25495
nz 1
law 25497
= 25266 10859
+ 1 6
= 25500 22533
= 6 0
imp 25501 25502
+ 1 168
= 25504 13
= 168 5
imp 25505 25506
all 25507
spec 46 193 2667
spec 25508 0 25509
spec 25503 5 25510
= 25281 1
= 1 3224
refl 10859
law 25514
subst 25513 10859 5 11115 25515
subst 22487 5 10859 25516 2667
+ 17 4635
= 25518 1
+ 17 313
= 25520 22496
spec 20396 51 20397
spec 25521 1 25522
subst 25519 4637 22484 22494 25523
= 25281 25
subst 25525 193 313 22547 25286
subst 25512 21456 22484 25524 25526
subst 25512 22484 7 22523 25527
subst 25512 7 10859 25517 25528
mp 25499 25511 25529
mp 25268 25498 25530
mp 89 2667 25531
intro 25532
gen 25533
mp 179 2667 25534
intro 25535
dne 25536
intro 25537
gen 25538
mp 182 25496 25539
intro 25540
spec 24655 1 2667
+ 380 5
= 25543 193
= 1 135
refl 25
law 25546
subst 25545 25 5 2667 25547
subst 2907 5 25 25548 3233
= 25543 1
+ 51 42
s 25
s 135
= 1 25553
= 25553 1
+ 42 51
+ 5 112
+ 25557 51
= 25558 1
+ 1 8534
spec 21457 17 21459
+ 1 3255
+ 5 3347
= 25563 8
refl 25562
law 25565
subst 25564 3255 8534 8542 25566
+ 25557 1
= 25568 20394
spec 22 17 4832
spec 25569 51 25570
subst 25559 25562 25560 25567 25571
subst 25559 25560 25551 25561 25572
s 42
= 1 25558
+ 42 0
s 25576
+ 25557 0
s 25578
= 25579 193
add0 42
law 25581
refl 25577
law 25583
subst 25580 25576 42 25582 25584
addS 42 0
law 25586
subst 25559 25577 25574 25585 25587
refl 25556
law 25589
subst 25575 25556 25574 25588 25590
= 25553 193
spec 8540 1 8541
refl 25552
law 25594
subst 25592 25 42 25593 25595
subst 25555 25574 25556 25591 25596
subst 25555 25556 25551 25573 25597
subst 25554 25552 25551 25598 25595
+ 8564 5
= 25600 1
+ 51 135
= 25602 313
refl 22496
law 25604
subst 25603 25 42 25593 25605
= 25347 25329
spec 4639 17 4640
spec 25607 1 25608
subst 25601 22496 25551 25606 25609
= 25543 13
refl 169
law 25612
subst 25611 168 8534 8558 25613
subst 25550 22495 25551 25610 25614
subst 25550 25551 25552 25599 25615
subst 25544 25 5 25549 25616
mp 170 25542 25617
intro 25618
mp 24657 2667 25619
intro 25620
gen 25621
mp 107 2667 25622
intro 25623
dne 25624
intro 25625
gen 25626
gen 25627
mp 176 25541 25628
intro 25629
spec 130 1 2667
+ 113 5
= 25632 18
= 11997 113
= 5970 112
imp 25634 25635
= 17743 8
= 17742 5
imp 25637 25638
all 25639
spec 40 113 2667
spec 25640 17 25641
spec 25636 5 25642
+ 5970 17
= 25644 1
+ 1 25557
+ 133 5
= 1 25647
= 25647 1
+ 17 127
+ 25650 5
= 25651 1
+ 5 8539
spec 32 112 20412
+ 17 5970
= 25655 25
refl 20394
law 25657
subst 25656 113 8539 25165 25658
+ 25650 1
+ 17 128
= 25660 25661
spec 20108 112 20109
spec 25662 1 25663
subst 25652 20394 25653 25659 25664
subst 25652 25653 25646 25654 25665
= 25647 13
spec 8572 5 8573
refl 159
law 25669
subst 25667 135 25557 25668 25670
subst 25649 25568 25646 25666 25671
subst 25648 159 25646 25672 25670
+ 8539 5
+ 25087 17
= 25675 1
+ 1 135
+ 5 133
= 25678 8
refl 25677
law 25680
subst 25679 135 25557 25668 25681
+ 25087 1
= 25683 20559
spec 22 112 4832
spec 25684 5 25685
subst 25676 25677 25646 25682 25686
= 25644 42
refl 25632
law 25689
subst 25688 113 8539 25165 25690
subst 25645 25674 25646 25687 25691
subst 25645 25646 159 25673 25692
subst 25645 159 18 2667 25693
mp 25633 25643 25694
mp 114 25631 25695
intro 25696
mp 132 2667 25697
intro 25698
gen 25699
mp 162 2667 25700
intro 25701
dne 25702
intro 25703
gen 25704
gen 25705
gen 25706
mp 167 25630 25707
intro 25708
= 8779 146
imp 25710 89
all 25711
imp 25712 89
= 8791 8620
imp 25714 89
all 25715
imp 25716 89
+ 8686 4992
+ 8620 25718
= 25719 146
spec 25715 25718 2667
+ 8691 64
+ 8638 25722
= 25723 1636
= 1 20009
refl 553
law 25726
subst 25725 553 127 2667 25727
subst 15838 127 553 25728 15950
* 20009 5
+ 8691 25730
+ 8638 25731
* 20009 1
= 25732 25733
= 1 5970
refl 113
law 25736
subst 25735 113 17 2667 25737
subst 5360 17 113 25738 5362
= 25732 1
+ 8686 12590
+ 4813 25741
+ 64 25742
* 553 113
* 20009 5970
= 1 25745
= 25745 1
+ 5 446
* 25748 8539
+ 17 590
* 25750 25087
= 25751 1
+ 64 8686
+ 4813 12590
+ 25753 25754
+ 5576 8691
+ 1543 12605
+ 25756 25757
= 25758 1
+ 8686 25754
+ 64 25760
+ 8691 25757
+ 5576 25762
= 25763 13306
+ 8691 4847
+ 1543 8692
= 25765 25766
spec 22939 4813 22940
spec 25767 12590 25768
refl 25761
law 25770
subst 25764 25760 25742 25769 25771
+ 25756 1
= 25773 25187
spec 14162 8686 14163
spec 25774 25754 25775
subst 25759 25761 25743 25772 25776
* 5 8539
* 446 8539
+ 25778 25779
* 17 25087
* 590 25087
+ 25781 25782
= 25783 1
+ 25753 25779
+ 25756 25782
= 25786 25773
= 25782 1
+ 4946 8620
+ 3611 8638
= 25790 1
+ 4813 8620
+ 1543 8638
= 25793 4847
refl 25792
law 25795
subst 25794 8620 12590 13080 25796
+ 1 8638
= 25790 25798
refl 25789
law 25800
subst 25799 4946 4813 4953 25801
subst 25791 25792 25754 25797 25802
* 590 8
+ 3611 4664
= 25804 25805
spec 4687 1 4688
spec 25806 112 25807
subst 25788 25789 25754 25803 25808
refl 25785
law 25810
subst 25787 25779 25754 25809 25811
+ 1 25782
= 25783 25813
= 25781 1
+ 59 8686
+ 69 8691
= 25817 8693
refl 25816
law 25819
subst 25818 59 64 13316 25820
spec 72 112 13718
subst 25815 25816 25753 25821 25822
refl 25780
law 25824
subst 25814 25778 25753 25823 25825
subst 25784 25785 25755 25812 25826
* 25750 1
+ 70 4664
= 25828 25829
spec 13349 446 13350
spec 25830 8539 25831
subst 25752 25780 25755 25827 25832
subst 25752 25755 25743 25777 25833
* 25748 113
* 25750 5970
= 25836 25828
refl 25835
law 25838
subst 25837 113 8539 25165 25839
* 1 5970
= 25745 25841
spec 4364 5 4365
refl 25744
law 25844
subst 25842 553 25748 25843 25845
subst 25747 25835 25749 25840 25846
subst 25747 25749 25743 25834 25847
subst 25746 25744 25743 25848 25845
+ 4813 8686
+ 64 25850
+ 12590 25851
+ 1543 8691
+ 5576 25853
+ 12605 25854
= 25855 1
+ 12590 25850
+ 64 25857
+ 12605 25853
+ 5576 25859
= 25860 13306
= 25859 1
+ 12590 8686
+ 4813 25863
+ 12605 8691
+ 1543 25865
= 25866 4847
+ 12605 1
+ 1 12605
= 25868 25869
spec 15 12590 2667
spec 25870 8686 25871
refl 25864
law 25873
subst 25867 25863 25741 25872 25874
+ 12605 4847
+ 1543 25868
= 25876 25877
+ 5568 8
+ 5568 1
+ 5 25880
= 25879 25881
all 25882
spec 34 12590 2667
spec 25883 4813 25884
spec 25878 8686 25885
subst 25862 25864 25742 25875 25886
refl 25858
law 25888
subst 25861 25857 25742 25887 25889
+ 12605 13306
+ 5576 25868
= 25891 25892
spec 25883 64 25884
spec 25893 25850 25894
subst 25856 25858 25743 25890 25895
* 553 1
+ 8686 25897
+ 12590 25898
+ 12605 25731
= 25900 25868
= 25731 1
+ 64 4813
+ 8686 25903
+ 5576 1543
+ 8691 25905
= 25906 1
+ 8686 4813
+ 64 25908
+ 8691 1543
+ 5576 25910
= 25911 13306
spec 8694 4813 8695
refl 25909
law 25914
subst 25912 25908 25850 25913 25915
spec 25188 4813 25189
subst 25907 25909 25851 25916 25917
= 25731 8692
= 25730 1
* 25748 1
* 25750 5
= 25922 1
+ 59 4946
+ 69 3611
= 25925 1
+ 64 4946
+ 5576 3611
= 25928 13306
refl 25927
law 25930
subst 25929 4946 4813 4953 25931
= 25925 4957
refl 25924
law 25934
subst 25933 59 64 13316 25935
subst 25926 25927 25903 25932 25936
spec 25830 1 25831
subst 25923 25924 25903 25937 25938
= 25730 64
refl 25897
law 25941
subst 25940 553 25748 25843 25942
subst 25920 25921 25903 25939 25943
refl 25898
law 25945
subst 25919 25897 25903 25944 25946
subst 25902 25904 25851 25918 25947
refl 25899
law 25949
subst 25901 25898 25851 25948 25950
+ 1 25731
= 25732 25952
+ 8620 25898
refl 25954
law 25955
subst 25953 8620 12590 13080 25956
subst 25740 25899 25852 25951 25957
subst 25740 25852 25743 25896 25958
subst 25740 25743 25744 25849 25959
subst 25734 113 17 25739 25960
subst 25724 553 127 25729 25961
mp 25720 25721 25962
intro 25963
mp 25717 2667 25964
intro 25965
gen 25966
mp 116 2667 25967
intro 25968
dne 25969
mp 25713 2667 25970
intro 25971
gen 25972
mp 131 2667 25973
intro 25974
dne 25975
intro 25976
intro 25977
gen 25978
gen 25979
gen 25980
gen 25981
mp 158 25709 25982
intro 25983
+ 1177 1
= 25985 133
imp 25986 89
all 25987
imp 25988 89
+ 9512 1
= 25990 1177
imp 25991 89
all 25992
imp 25993 89
+ 1177 8
= 25995 133
spec 25992 8 2667
+ 9512 18
= 25998 8539
+ 20009 1
= 25998 26000
= 25998 1
+ 112 446
+ 5 26003
+ 1 26004
+ 553 113
+ 20009 5970
= 1 26007
= 26007 1
+ 25748 8539
+ 25750 25087
= 26011 1
+ 1 26003
+ 5 26013
spec 32 26003 20412
+ 446 8539
+ 5 26016
+ 590 25087
+ 17 26018
= 26019 25
= 26018 1
+ 1 1177
+ 5 9512
= 26023 8
spec 4364 112 4365
refl 26022
law 26026
subst 26024 1177 26003 26025 26027
spec 4424 1 4425
spec 4355 112 26029
subst 26021 26022 26013 26028 26030
refl 26017
law 26032
subst 26020 26016 26013 26031 26033
+ 25750 1
+ 17 1030
= 26035 26036
spec 20108 446 20109
spec 26037 8539 26038
subst 26012 26017 26014 26034 26039
subst 26012 26014 26005 26015 26040
+ 25748 113
+ 25750 5970
= 26043 26035
refl 26042
law 26045
subst 26044 113 8539 25165 26046
+ 1 5970
= 26007 26048
refl 26006
law 26050
subst 26049 553 25748 25843 26051
subst 26009 26042 26010 26047 26052
subst 26009 26010 26005 26041 26053
subst 26008 26006 26005 26054 26051
+ 26003 13
+ 127 590
+ 26057 20156
= 26058 1
+ 1 25748
+ 112 26060
+ 5 25750
+ 127 26062
= 26063 1
+ 112 25748
+ 1 26065
+ 127 25750
+ 5 26067
= 26068 8
+ 127 25
= 26070 25661
spec 20551 5 20552
spec 26071 446 26072
refl 26066
law 26074
subst 26069 26065 26004 26073 26075
spec 20560 25748 20561
subst 26064 26066 26005 26076 26077
+ 446 13
+ 112 26079
+ 590 20156
+ 127 26081
= 26082 128
= 26081 1
+ 1 553
+ 5 20009
= 26086 8
refl 26085
law 26088
subst 26087 553 25748 25843 26089
spec 4355 5 26029
subst 26084 26085 26060 26090 26091
refl 26080
law 26093
subst 26083 26079 26060 26092 26094
+ 26057 1
+ 127 1030
= 26096 26097
+ 553 1
= 26099 20548
all 26100
spec 23 112 2667
spec 26101 446 26102
spec 26098 13 26103
subst 26059 26080 26061 26095 26104
subst 26059 26061 26005 26078 26105
+ 26003 8
+ 26057 18
= 26108 26096
refl 26107
law 26110
subst 26109 8 13 20354 26111
+ 1 18
= 25998 26113
refl 25995
law 26115
subst 26114 1177 26003 26025 26116
subst 26002 26107 26056 26112 26117
subst 26002 26056 26005 26106 26118
subst 26002 26005 26006 26055 26119
subst 26001 113 17 25739 26120
subst 25999 553 127 25729 26121
mp 25996 25997 26122
intro 26123
mp 25994 2667 26124
intro 26125
gen 26126
mp 116 2667 26127
intro 26128
dne 26129
mp 25989 2667 26130
intro 26131
gen 26132
mp 131 2667 26133
intro 26134
dne 26135
intro 26136
intro 26137
gen 26138
gen 26139
gen 26140
gen 26141
mp 145 25984 26142
intro 26143
= 11998 17
spec 24570 8 2667
+ 446 18
= 26147 1
= 26147 13
= 1 17742
subst 26150 5970 112 2667 17863
subst 9405 112 5970 26151 9407
+ 1 25087
+ 17742 5
= 1 26154
= 26154 1
+ 18035 5
= 26157 1
+ 5 8571
spec 32 127 20412
+ 17 553
= 26161 25
spec 4432 1 4433
refl 20559
law 26164
subst 26162 128 8571 26163 26165
+ 18035 1
+ 17 2422
= 26167 26168
spec 20108 127 20109
spec 26169 1 26170
subst 26158 20559 26159 26166 26171
subst 26158 26159 26153 26160 26172
= 26154 13
spec 4432 5 4433
refl 11997
law 26176
subst 26174 5970 25087 26175 26177
subst 26156 25683 26153 26173 26178
subst 26155 11997 26153 26179 26177
+ 127 13
+ 446 20156
= 26182 1
+ 5 17742
= 26184 8
refl 26048
law 26186
subst 26185 5970 25087 26175 26187
spec 4356 1 4357
spec 20550 5 26189
subst 26183 26048 26153 26188 26190
= 26147 2422
refl 11998
law 26193
subst 26192 8 13 20354 26194
subst 26148 26181 26153 26191 26195
subst 26148 26153 11997 26180 26196
subst 26149 5970 112 26152 26197
subst 26148 113 17 25739 26198
mp 26145 26146 26199
intro 26200
mp 24572 2667 26201
intro 26202
gen 26203
mp 116 2667 26204
intro 26205
dne 26206
mp 19703 2667 26207
intro 26208
gen 26209
mp 116 2667 26210
intro 26211
dne 26212
intro 26213
intro 26214
gen 26215
gen 26216
gen 26217
mp 126 26144 26218
intro 26219
= 10859 1
spec 106 0 2667
= 3224 1
subst 26223 5 1 2667 11115
mp 26221 26222 26224
intro 26225
intro 26226
gen 26227
gen 26228
mp 111 26220 26229
intro 26230
= 8697 193
spec 100 51 2667
= 1 6
subst 26234 193 313 22547 25476
subst 22532 313 193 26235 22530
mp 26232 26233 26236
intro 26237
gen 26238
mp 103 26231 26239
intro 26240
spec 95 1 2667
spec 3 1 2667
mp 3 26242 26243
intro 26244
gen 26245
mp 98 26241 26246
intro 26247
= 22533 1
spec 90 0 2667
mp 26249 26250 22537
intro 26251
gen 26252
mp 93 26248 26253
intro 26254
* 69 193
* 17 221
= 26256 26257
imp 84 26258
all 26259
* 5 8568
= 1700 26261
ind 84
* 69 0
= 26264 1
* 5 0
* 17 0
= 26267 70
= 1 26266
mul0 1
law 26270
refl 8568
law 26272
subst 26269 8568 0 26271 26273
refl 26266
law 26275
subst 26268 0 8568 26274 26276
= 1 26267
mul0 5
law 26279
subst 26278 26266 0 26280 26276
subst 5458 26266 26261 26277 26281
mul0 59
law 26283
subst 26265 0 26261 26282 26284
mp 26262 26263 26285
* 430 6
= 26287 1
+ 82 69
* 430 5
+ 26290 430
= 26291 1
+ 83 69
+ 23154 430
= 26294 1
+ 59 5
* 17 26296
+ 69 17
* 112 26298
= 26299 335
= 1 25062
mulS 5 1
law 26302
refl 221
law 26304
subst 26301 221 26296 26303 26305
refl 26297
law 26307
subst 26300 26296 221 26306 26308
= 1 26299
+ 69 1
* 112 26311
+ 23154 335
= 26312 26313
spec 20883 59 20884
spec 26314 5 26315
subst 26310 26297 26293 26316 26308
subst 26295 26297 26257 26309 26317
= 26291 22297
refl 26289
law 26320
subst 26319 82 83 2667 26321
subst 26292 26293 26257 26318 26322
mulS 69 1
law 26324
subst 26288 26289 26257 26323 26325
intro 26326
gen 26327
mp 26260 26286 26328
gen 26329
gen 26330
mp 87 26255 26331
intro 26332
* 11162 5
= 26334 1
* 1 18
* 5 11162
= 26337 1
+ 5979 64
+ 8686 5576
= 26340 1
+ 70 64
+ 148 5576
+ 148 1
= 26343 26344
spec 66 1 2667
spec 65 5 26346
refl 26342
law 26348
subst 26345 64 59 26347 26349
= 26340 25141
spec 65 17 26346
refl 26339
law 26353
subst 26351 5979 70 26352 26354
subst 26341 26342 77 26350 26355
* 5 113
+ 8686 59
= 26357 26358
spec 73 17 4919
spec 26359 5 26360
subst 26338 26339 77 26356 26361
* 11162 1
* 1 11162
= 26363 26364
spec 66 18 2667
spec 26365 1 26366
subst 26335 26336 77 26362 26367
gen 26368
gen 26369
gen 26370
mp 81 26333 26371
intro 26372
* 17 25266
+ 69 220
= 26374 26375
imp 72 26376
all 26377
* 5 22533
+ 59 26266
= 26379 26380
ind 72
* 17 10859
= 26383 1
= 69 1
+ 59 0
+ 69 0
= 26387 26311
refl 26386
law 26389
subst 26388 0 26266 26281 26390
= 1 26387
add0 59
law 26393
subst 26392 26386 59 26394 26390
subst 26385 26386 26380 26391 26395
= 26383 70
refl 26379
law 26398
subst 26397 22533 1 22537 26399
subst 26384 59 26380 26396 26400
mp 26381 26382 26401
* 112 25281
= 26403 1
* 17 9
* 112 25279
= 26406 1
+ 68 17
* 112 18
+ 26409 112
= 26410 1
+ 71 17
+ 430 148
+ 26413 112
= 26414 1
+ 70 17
+ 69 26416
+ 148 112
+ 430 26418
= 26419 5247
mulS 17 1
law 26421
subst 24982 220 26416 26422 24984
refl 26417
law 26424
subst 26420 26416 220 26423 26425
+ 26413 1
+ 430 26344
= 26427 26428
+ 15653 5
+ 26430 1
+ 15653 8
= 26431 26432
all 26433
spec 23 69 2667
spec 26434 70 26435
spec 26429 17 26436
subst 26415 26417 26375 26426 26437
= 26410 8539
refl 26408
law 26440
subst 26439 68 71 2667 26441
subst 26411 26412 26375 26438 26442
mulS 17 8
law 26444
subst 26407 26408 26375 26443 26445
= 26403 335
refl 26374
law 26448
subst 26447 25266 9 25284 26449
subst 26404 26405 26375 26446 26450
intro 26451
gen 26452
mp 26378 26402 26453
gen 26454
gen 26455
mp 75 26373 26456
intro 26457
= 221 24013
imp 65 26459
all 26460
= 8568 48
ind 65
= 26266 1
* 0 5
= 1 26465
spec 49 1 2667
refl 48
law 26468
subst 26466 48 0 26467 26469
subst 26464 0 48 26470 26271
mp 26462 26463 26471
= 25062 1
= 26298 1
+ 64 5
= 1 17220
spec 62 1 2667
spec 61 5 26477
refl 24013
law 26479
subst 26476 24013 26475 26478 26480
= 26298 42
refl 26296
law 26483
subst 26482 59 64 2667 26484
subst 26474 26475 24013 26481 26485
subst 26473 26296 24013 26486 26303
intro 26487
gen 26488
mp 26461 26472 26489
gen 26490
mp 67 26458 26491
intro 26492
* 6 193
+ 221 193
= 26494 26495
imp 61 26496
all 26497
+ 8568 0
= 24136 26499
ind 61
= 24140 1
+ 26266 0
= 1 26503
add0 8568
law 26505
refl 26499
law 26507
subst 26504 26499 8568 26506 26508
subst 5458 8568 26499 26509 26274
subst 26502 0 26499 26510 24144
mp 26500 26501 26511
* 168 6
= 26513 1
+ 278 168
= 26515 1
+ 60 6
+ 69 5
+ 26518 168
= 26519 1
+ 60 5
s 26521
+ 26518 17
s 26523
= 26524 1
+ 26296 1
s 26526
+ 26298 5
s 26528
= 26529 1
+ 26296 193
+ 26298 6
= 26532 25500
refl 26531
law 26534
subst 26533 26296 221 26306 26535
= 1 26532
addS 26296 1
law 26538
subst 26537 26531 26527 26539 26535
subst 26530 26531 26495 26536 26540
= 26524 193
+ 26518 1
+ 26311 5
= 26543 26544
+ 523 1
+ 5247 5
= 26546 26547
all 26548
spec 29 59 2667
spec 26549 1 26550
spec 26545 5 26551
refl 26522
law 26553
subst 26542 26521 26526 26552 26554
subst 26525 26527 26495 26541 26555
addS 60 5
law 26557
subst 26520 26522 26495 26556 26558
= 26515 25504
subst 26560 58 60 2667 24260
subst 26516 26517 26495 26559 26561
mulS 6 1
law 26563
subst 26514 24258 26495 26562 26564
intro 26565
gen 26566
mp 26498 26512 26567
gen 26568
mp 63 26493 26569
intro 26570
* 51 193
= 26572 193
imp 56 26573
all 26574
* 51 0
= 26576 0
ind 56
mul0 51
law 26579
mp 26577 26578 26580
* 51 6
= 26582 1
+ 55 51
+ 244 51
= 26585 1
+ 55 0
s 26587
+ 244 0
s 26589
= 26590 1
s 55
= 245 193
refl 26592
law 26594
subst 26593 55 1 2667 26595
= 26590 193
add0 55
law 26598
refl 26588
law 26600
subst 26597 26587 55 26599 26601
subst 26591 26592 193 26596 26602
addS 55 0
law 26604
subst 26586 26588 193 26603 26605
mulS 51 1
law 26607
subst 26583 26584 193 26606 26608
intro 26609
gen 26610
mp 26575 26581 26611
mp 57 26571 26612
intro 26613
= 4908 1
+ 8568 1
+ 26266 5
= 26617 1
= 26617 13
refl 26616
law 26620
subst 26619 8568 0 26271 26621
subst 26618 2 1 26243 26622
mulS 1 0
law 26624
subst 26615 26616 1 26623 26625
gen 26626
mp 54 26614 26627
intro 26628
* 0 193
= 26630 0
imp 49 26631
all 26632
* 0 0
= 26634 0
ind 49
mul0 0
law 26637
mp 26635 26636 26638
* 0 6
= 26640 1
+ 48 0
+ 26465 0
= 26643 1
add0 48
law 26645
subst 26644 48 0 2667 26646
mulS 0 1
law 26648
subst 26641 26642 0 26647 26649
intro 26650
gen 26651
mp 26633 26639 26652
mp 50 26629 26653
intro 26654
= 113 25
imp 26656 9914
= 128 8
imp 26658 24995
all 26659
spec 40 17 2667
spec 26660 5 26661
spec 26657 1 26662
= 135 1
= 25557 1
spec 14 5 22529
subst 26665 13 8 26666 2667
subst 26664 42 8 26667 25593
mp 36 26663 26668
intro 26669
gen 26670
gen 26671
gen 26672
mp 47 26655 26673
intro 26674
+ 17 193
= 26676 25266
imp 26677 37
imp 38 26678
all 26679
= 10859 22533
imp 26681 104
ind 38
subst 26223 22533 1 22537 2667
subst 3030 10859 1 26684 25516
intro 26685
mp 26682 26683 26686
= 25552 9
inj 25 8
law 26689
+ 112 6
= 26691 1
subst 26692 25266 9 25284 2667
= 1 26691
addS 17 1
law 26695
refl 26676
law 26697
subst 26694 26676 25552 26696 26698
subst 25555 26676 9 26693 26699
mp 26688 26690 26700
mp 36 2667 26701
intro 26702
intro 26703
gen 26704
mp 26680 26687 26705
gen 26706
gen 26707
mp 41 26675 26708
intro 26709
+ 112 18
= 26711 1
+ 11162 5
= 26713 1
+ 20156 1
+ 17 112
+ 26716 1
= 26717 20745
spec 20108 17 20109
spec 26718 1 26719
= 26713 13
spec 8540 5 8541
refl 19
law 26723
subst 26721 18 20156 26722 26724
subst 26714 26715 31 26720 26725
= 1 26713
+ 11162 1
= 26728 20744
spec 12000 5 12001
spec 26729 1 26730
subst 26727 19 20 26731 26724
subst 26712 19 31 26726 26732
gen 26733
gen 26734
gen 26735
mp 35 26710 26736
intro 26737
+ 17 13
+ 135 17
= 1 26740
spec 12000 1 12001
spec 20107 5 26742
refl 26
law 26744
subst 26741 26 26739 26743 26745
= 26711 113
refl 20
law 26748
subst 26747 8 13 20354 26749
subst 26712 26739 26 26746 26750
subst 26714 20 26 26751 26731
gen 26752
gen 26753
gen 26754
mp 30 26738 26755
intro 26756
+ 18 193
+ 17 25266
= 26758 26759
imp 21 26760
all 26761
+ 8 0
+ 5 22533
= 26763 26764
ind 21
+ 18 0
= 26767 1
= 18 25
= 1 10859
refl 22533
law 26771
subst 26770 22533 1 22537 26772
subst 26769 1 22533 26773 10706
add0 8
law 26775
subst 26768 8 26764 26774 26776
mp 26765 26766 26777
+ 11162 6
= 26779 1
s 19
s 26713
= 26782 1
s 20
s 26711
= 26785 1
+ 17 9
+ 112 25279
= 26788 113
refl 26787
law 26790
subst 26789 9 25266 25287 26791
= 1 26788
addS 17 8
law 26794
subst 26793 26787 26784 26795 26791
subst 26786 26787 26759 26792 26796
= 26782 193
refl 26781
law 26799
subst 26798 19 20 2667 26800
subst 26783 26784 26759 26797 26801
addS 18 1
law 26803
subst 26780 26781 26759 26802 26804
intro 26805
gen 26806
mp 26762 26778 26807
gen 26808
gen 26809
mp 24 26757 26810
intro 26811
= 25266 22479
imp 14 26813
all 26814
= 22533 2
ind 14
= 1 15051
refl 2
law 26819
subst 26818 2 1 26243 26820
subst 26221 1 2 26821 22537
mp 26816 26817 26822
s 13
= 1 22482
spec 11 1 2667
spec 10 5 26826
subst 26825 22479 26824 26827 22549
= 25279 193
refl 9
law 26830
subst 26829 8 13 2667 26831
subst 25280 26824 22479 26828 26832
subst 25512 9 22479 26833 25284
intro 26834
gen 26835
mp 26815 26823 26836
gen 26837
mp 16 26812 26838
intro 26839
+ 6 193
s 25266
= 26841 26842
imp 10 26843
all 26844
+ 193 0
= 26846 22534
ind 10
+ 6 0
= 26849 1
subst 25454 1 22533 26773 25476
add0 193
law 26852
subst 26850 193 22534 26851 26853
mp 26847 26848 26854
+ 168 6
= 26856 1
s 7
s 22485
= 26859 1
s 9
s 25279
= 26862 193
refl 26861
law 26864
subst 26863 9 25266 25287 26865
= 26859 193
refl 26858
law 26868
subst 26867 7 9 2667 26869
subst 26860 26861 26842 26866 26870
addS 6 1
law 26872
subst 26857 26858 26842 26871 26873
intro 26874
gen 26875
mp 26845 26855 26876
gen 26877
mp 12 26840 26878
intro 26879
+ 0 193
= 26881 193
imp 3 26882
all 26883
+ 0 0
= 26885 0
ind 3
mp 26886 26887 10769
+ 0 6
= 26889 1
s 2
s 15051
= 26892 193
refl 26891
law 26894
subst 26893 2 1 2667 26895
addS 0 1
law 26897
subst 26890 26891 193 26896 26898
intro 26899
gen 26900
mp 26884 26888 26901
mp 4 26880 26902"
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
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (n0 + (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (n0 + (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (n0 + (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
