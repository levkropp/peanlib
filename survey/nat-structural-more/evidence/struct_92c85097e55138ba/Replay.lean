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
+ 12 2
* 11 4
s 14
= 13 15
imp 16 6
all 17
imp 18 6
* 2 15
+ 20 11
= 0 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 19 26
imp 27 6
v n10
= 3 29
imp 30 6
all 31
imp 32 6
s 4
+ 34 2
v n3
* 1 36
s 37
= 35 38
imp 39 6
all 40
imp 41 6
v n4
* 2 38
+ 44 4
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
* 4 12
s 53
+ 54 2
s 1
* 56 36
s 57
= 55 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 53
= 43 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
imp 52 71
imp 33 72
all 73
all 74
v n6
s 76
+ 77 2
v n8
s 79
* 80 4
s 81
= 78 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 76
= 0 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 75 96
imp 97 6
imp 98 6
imp 28 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
= 3 79
imp 108 6
all 109
imp 110 6
imp 111 72
all 112
all 113
v n5
s 115
+ 116 2
* 77 4
s 118
= 117 119
imp 120 6
all 121
imp 122 6
* 2 119
+ 124 115
= 0 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
imp 132 6
imp 114 133
imp 134 6
imp 135 6
imp 28 136
imp 137 6
imp 138 6
all 139
imp 140 6
imp 141 6
all 142
imp 143 6
v n9
= 3 145
imp 146 6
all 147
imp 148 6
imp 149 72
all 150
all 151
s 43
+ 153 2
v n7
s 155
* 156 4
s 157
= 154 158
imp 159 6
all 160
imp 161 6
* 2 158
+ 163 43
= 0 164
imp 165 6
all 166
imp 167 6
imp 168 6
imp 162 169
imp 170 6
imp 171 6
imp 152 172
imp 173 6
imp 174 6
imp 28 175
imp 176 6
imp 177 6
all 178
imp 179 6
imp 180 6
all 181
imp 182 6
= 3 76
imp 184 6
all 185
imp 186 6
imp 187 72
all 188
all 189
s 36
+ 191 2
* 153 4
s 193
= 192 194
imp 195 6
all 196
imp 197 6
* 2 194
+ 199 36
= 0 200
imp 201 6
all 202
imp 203 6
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 190 208
imp 209 6
imp 210 6
imp 28 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
+ 36 11
s 220
+ 221 2
+ 4 11
= 222 223
imp 224 6
all 225
imp 226 6
imp 219 227
imp 183 228
imp 144 229
imp 107 230
all 231
all 232
all 233
all 234
imp 9 235
all 236
all 237"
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
s 127
+ 216 1
= 217 112
imp 218 89
all 219
imp 220 89
s 133
+ 222 1
= 223 135
imp 224 89
all 225
imp 226 89
imp 108 227
imp 221 228
all 229
all 230
all 231
all 232
+ 51 1
= 234 17
imp 235 89
all 236
imp 237 89
s 146
+ 239 1
= 240 148
imp 241 89
all 242
imp 243 89
imp 108 244
imp 238 245
imp 221 246
all 247
all 248
all 249
all 250
= 7 17
imp 252 89
all 253
imp 254 89
imp 200 255
all 256
all 257
v n5
s 259
= 217 260
imp 261 89
all 262
imp 263 89
* 216 5
+ 265 112
= 266 259
* 216 1
+ 268 17
= 269 259
imp 270 204
imp 267 271
imp 264 272
all 273
all 274
all 275
all 276
all 277
all 278
s 112
= 169 280
imp 281 89
all 282
imp 283 89
* 280 1
+ 285 17
= 286 127
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
= 7 280
imp 294 89
all 295
imp 296 89
+ 285 5
= 298 127
imp 299 89
all 300
imp 301 89
imp 302 89
imp 297 303
imp 304 89
imp 305 104
imp 293 306
all 307
all 308
all 309
all 310
* 168 112
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 5
= 127 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
* 313 1
+ 327 5
= 328 127
imp 329 89
all 330
imp 331 89
imp 332 89
imp 317 333
imp 334 89
imp 326 335
all 336
all 337
all 338
all 339
* 280 127
s 341
= 169 342
imp 343 89
all 344
imp 345 89
* 1 342
+ 347 17
= 259 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 346 353
imp 354 89
= 7 342
imp 356 89
all 357
imp 358 89
+ 347 5
= 259 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 359 365
imp 366 89
imp 367 104
imp 355 368
all 369
all 370
all 371
all 372
all 373
s 51
+ 375 1
* 51 5
s 377
= 376 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 51
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
= 169 0
imp 392 89
all 393
imp 394 89
v n6
* 5 396
s 397
+ 398 1
s 168
* 400 112
s 401
= 399 402
imp 403 89
all 404
imp 405 89
* 1 402
+ 407 397
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
imp 326 415
imp 395 416
all 417
all 418
+ 280 1
= 420 378
imp 421 89
all 422
imp 423 89
+ 383 112
= 17 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 424 430
imp 431 89
imp 432 89
imp 419 433
imp 434 89
imp 435 89
imp 391 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
= 1 51
imp 444 445
all 446
all 447
= 234 6
imp 449 89
all 450
imp 451 89
all 452
= 298 17
imp 454 89
all 455
imp 456 89
imp 457 89
imp 297 458
imp 459 89
imp 460 89
all 461
imp 462 89
all 463
all 464
imp 335 326
all 466
all 467
all 468
all 469
imp 326 89
all 471
imp 472 89
all 473
all 474
all 475
s 396
= 169 477
imp 478 89
all 479
imp 480 89
v n7
* 5 482
s 483
+ 484 1
= 485 402
imp 486 89
all 487
imp 488 89
+ 407 483
= 127 490
imp 491 89
all 492
imp 493 89
imp 494 89
imp 489 495
imp 496 89
imp 326 497
imp 481 498
all 499
all 500
s 216
* 502 5
s 503
= 420 504
imp 505 89
all 506
imp 507 89
* 1 504
+ 509 112
= 17 510
imp 511 89
all 512
imp 513 89
imp 514 89
imp 508 515
imp 516 89
imp 517 89
imp 501 518
imp 519 89
imp 520 89
imp 391 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
= 169 482
imp 530 89
all 531
imp 532 89
v n8
* 5 534
s 535
+ 536 1
= 537 402
imp 538 89
all 539
imp 540 89
+ 407 535
= 127 542
imp 543 89
all 544
imp 545 89
imp 546 89
imp 541 547
imp 548 89
imp 326 549
imp 533 550
all 551
all 552
* 260 5
s 554
= 420 555
imp 556 89
all 557
imp 558 89
* 1 555
+ 560 112
= 17 561
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
imp 568 89
imp 553 569
imp 570 89
imp 571 89
imp 391 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
* 1 112
= 5 581
imp 582 89
imp 580 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 529 588
all 589
all 590
all 591
= 234 5
imp 593 89
all 594
imp 595 89
= 234 69
imp 597 89
all 598
imp 599 89
imp 596 600
imp 238 601
all 602
all 603
= 169 396
imp 605 89
all 606
imp 607 89
imp 608 498
all 609
all 610
s 265
= 420 612
imp 613 89
all 614
imp 615 89
* 1 612
+ 617 112
= 17 618
imp 619 89
all 620
imp 621 89
imp 622 89
imp 616 623
imp 624 89
imp 625 89
imp 611 626
imp 627 89
imp 628 89
imp 391 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 596
all 638
all 639
imp 596 640
all 641
= 25 69
imp 643 89
all 644
imp 645 89
imp 596 646
all 647
all 648
= 70 5
imp 650 89
all 651
imp 652 89
imp 192 108
imp 653 654
all 655
all 656
* 5 259
s 658
+ 659 1
= 660 402
imp 661 89
all 662
imp 663 89
+ 407 658
= 127 665
imp 666 89
all 667
imp 668 89
imp 669 89
imp 664 670
imp 671 89
imp 326 672
imp 395 673
all 674
all 675
imp 391 89
imp 676 677
imp 678 89
imp 679 89
imp 391 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
* 112 1
= 690 17
imp 691 89
all 692
imp 693 89
= 690 69
imp 695 89
all 696
imp 697 89
imp 694 698
all 699
all 700
all 701
imp 173 108
all 703
all 704
= 8 112
imp 706 89
all 707
imp 708 89
= 59 17
imp 710 89
all 711
imp 712 89
imp 709 713
imp 596 714
all 715
imp 121 89
imp 716 717
imp 718 89
imp 719 89
imp 596 720
imp 721 89
imp 722 89
all 723
imp 724 89
all 725
all 726
imp 596 197
all 728
* 5 5
* 5 730
s 731
= 58 732
imp 733 89
all 734
imp 735 89
imp 596 736
all 737
* 112 17
* 739 59
* 148 70
= 740 741
all 742
all 743
all 744
all 745
= 234 127
imp 747 89
all 748
imp 749 89
= 8 127
imp 751 89
all 752
imp 753 89
= 59 259
imp 755 89
all 756
imp 757 89
imp 754 758
imp 596 759
all 760
= 25 112
imp 762 89
all 763
imp 764 89
* 168 259
s 766
* 767 5
* 280 259
s 769
* 770 1
s 771
= 768 772
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
imp 255 779
imp 765 780
imp 761 781
imp 750 782
all 783
all 784
all 785
all 786
s 70
* 5 788
+ 789 1
* 17 790
s 791
s 69
* 793 788
= 792 794
all 795
all 796
all 797
= 59 112
imp 799 89
all 800
imp 801 89
imp 204 802
imp 596 803
all 804
= 7 112
imp 806 89
all 807
imp 808 89
* 6 127
s 810
* 811 1
* 342 17
s 813
= 812 814
imp 815 89
all 816
imp 817 89
imp 809 818
all 819
imp 820 89
all 821
imp 822 89
imp 805 823
imp 238 824
all 825
all 826
s 285
+ 739 5
* 828 829
+ 17 830
* 1 829
+ 832 17
* 833 280
+ 834 5
= 831 835
all 836
all 837
all 838
all 839
* 342 1
= 841 5
imp 842 89
all 843
imp 844 89
+ 259 5
= 846 348
imp 847 89
all 848
imp 849 89
imp 850 89
imp 346 851
imp 852 89
imp 845 853
imp 355 854
all 855
all 856
all 857
all 858
all 859
= 234 112
imp 861 89
all 862
imp 863 89
= 59 127
imp 865 89
all 866
imp 867 89
imp 709 868
imp 596 869
all 870
= 5 348
imp 872 89
all 873
imp 874 89
imp 875 89
imp 346 876
imp 877 89
= 169 259
imp 879 89
all 880
imp 881 89
* 168 396
s 883
= 7 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 5
= 482 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
= 112 890
imp 898 89
all 899
imp 900 89
imp 901 89
imp 888 902
imp 903 89
imp 897 904
imp 882 905
all 906
all 907
imp 908 89
imp 878 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 709 914
imp 871 915
imp 864 916
all 917
all 918
all 919
all 920
imp 326 754
all 922
all 923
all 924
all 925
= 128 5
imp 927 89
all 928
imp 929 89
* 168 127
s 931
= 7 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 5
= 112 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
imp 897 945
imp 882 946
all 947
all 948
imp 949 89
all 950
imp 951 89
imp 930 952
imp 716 953
imp 596 954
all 955
all 956
all 957
all 958
* 168 482
s 960
= 7 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 5
= 534 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
imp 974 326
imp 608 975
all 976
all 977
imp 978 89
imp 625 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
all 987
all 988
all 989
all 990
* 168 534
s 992
= 7 993
imp 994 89
all 995
imp 996 89
v n9
* 1 993
+ 999 5
= 998 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 997 1005
imp 1006 89
imp 1007 897
imp 882 1008
all 1009
all 1010
= 169 112
imp 1012 89
all 1013
imp 1014 89
= 259 938
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 936 1020
imp 1021 89
imp 1022 897
imp 1015 1023
imp 1011 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
all 1031
* 112 259
s 1033
+ 1034 1
= 1035 504
imp 1036 89
all 1037
imp 1038 89
+ 509 1033
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 501 1048
imp 1049 89
imp 1050 89
imp 391 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 637 1059
all 1060
all 1061
all 1062
imp 637 89
all 1064
imp 1065 89
all 1066
all 1067
= 217 555
imp 1069 89
all 1070
imp 1071 89
+ 560 127
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 553 1081
imp 1082 89
imp 1083 89
imp 391 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 580 104
imp 1092 1093
all 1094
all 1095
all 1096
all 1097
* 5 998
s 1099
+ 1100 1
= 1101 402
imp 1102 89
all 1103
imp 1104 89
+ 407 1099
= 127 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 326 1113
imp 608 1114
all 1115
all 1116
imp 1117 626
imp 1118 89
imp 1119 89
imp 391 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
+ 534 396
= 169 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 1114
all 1134
all 1135
* 259 112
s 1137
+ 1138 1
+ 396 127
s 1140
* 1141 5
s 1142
= 1139 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 1137
= 17 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
imp 1156 89
imp 1136 1157
imp 1158 89
imp 1159 89
imp 391 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1128 1168
all 1169
all 1170
imp 637 1171
all 1172
all 1173
all 1174
= 169 534
imp 1176 89
all 1177
imp 1178 89
imp 1179 1114
all 1180
all 1181
* 477 5
s 1183
= 217 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 127
= 17 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
imp 1197 89
imp 1182 1198
imp 1199 89
imp 1200 89
imp 391 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 533 1114
all 1210
all 1211
imp 1212 569
imp 1213 89
imp 1214 89
imp 391 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 653
imp 1209 1224
imp 132 1225
all 1226
all 1227
all 1228
all 1229
all 1230
= 234 259
imp 1232 89
all 1233
imp 1234 89
imp 1223 108
imp 1209 1236
imp 132 1237
imp 1235 1238
all 1239
all 1240
all 1241
all 1242
all 1243
= 376 259
imp 1245 89
all 1246
imp 1247 89
imp 1223 186
imp 1209 1249
imp 221 1250
imp 1248 1251
all 1252
all 1253
all 1254
all 1255
all 1256
= 234 51
imp 1258 89
all 1259
imp 1260 89
= 420 5
imp 1262 89
all 1263
imp 1264 89
= 217 17
imp 1266 89
all 1267
imp 1268 89
+ 127 51
s 1270
+ 1271 1
= 1272 18
imp 1273 89
all 1274
imp 1275 89
imp 596 1276
imp 1269 1277
+ 260 1
= 1279 112
imp 1280 89
all 1281
imp 1282 89
+ 259 17
s 1284
+ 1285 1
= 1286 135
imp 1287 89
all 1288
imp 1289 89
imp 108 1290
imp 1283 1291
all 1292
+ 477 1
= 1294 112
imp 1295 89
all 1296
imp 1297 89
+ 396 17
s 1299
+ 1300 1
= 1301 135
imp 1302 89
all 1303
imp 1304 89
imp 108 1305
imp 1298 1306
all 1307
all 1308
hyp
spec 232 17 1310
spec 1309 1 1311
spec 1293 51 1312
spec 1278 51 1313
* 5 375
s 1315
+ 1316 1
= 1317 402
imp 1318 89
all 1319
imp 1320 89
+ 407 1315
= 127 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 326 1329
imp 608 1330
all 1331
all 1332
imp 1333 626
imp 1334 89
imp 1335 89
imp 391 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1179 1330
all 1345
all 1346
= 1279 1184
imp 1348 89
all 1349
imp 1350 89
+ 1189 259
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 1359 89
imp 1347 1360
imp 1361 89
imp 1362 89
imp 391 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
= 376 375
imp 1372 89
all 1373
imp 1374 89
= 169 998
imp 1376 89
all 1377
imp 1378 89
imp 1379 1330
all 1380
all 1381
s 482
* 1383 5
s 1384
= 1294 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 396
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
imp 1398 89
imp 1382 1399
imp 1400 89
imp 1401 89
imp 391 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 533 1330
all 1411
all 1412
imp 1413 569
imp 1414 89
imp 1415 89
imp 391 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
= 217 5
imp 1425 89
all 1426
imp 1427 89
imp 1424 1428
imp 1410 1429
imp 1283 1430
imp 1375 1431
= 1294 127
imp 1433 89
all 1434
imp 1435 89
v n10
= 169 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 1330
all 1442
all 1443
s 534
* 1445 5
s 1446
= 217 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 127
= 17 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
imp 1460 89
imp 1444 1461
imp 1462 89
imp 1463 89
imp 391 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
= 420 1184
imp 1473 89
all 1474
imp 1475 89
+ 1189 112
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 1484 89
imp 1347 1485
imp 1486 89
imp 1487 89
imp 391 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 186
imp 1472 1497
imp 1436 1498
imp 1375 1499
all 1500
+ 1383 1
= 1502 112
imp 1503 89
all 1504
imp 1505 89
v n11
= 169 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 1330
all 1512
all 1513
s 998
* 1515 5
s 1516
= 217 1517
imp 1518 89
all 1519
imp 1520 89
* 1 1517
+ 1522 127
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1521 1528
imp 1529 89
imp 1530 89
imp 1514 1531
imp 1532 89
imp 1533 89
imp 391 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1424 186
imp 1542 1543
imp 1506 1544
imp 1375 1545
all 1546
all 1547
imp 1347 1198
imp 1549 89
imp 1550 89
imp 391 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 1543
imp 221 1560
imp 1375 1561
all 1562
all 1563
all 1564
spec 1256 375 1310
spec 1565 112 1566
spec 1548 5 1567
spec 1501 17 1568
spec 1432 1 1569
spec 92 375 1310
mp 1375 1570 1571
= 217 1385
imp 1573 89
all 1574
imp 1575 89
+ 1390 127
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 1382 1585
imp 1586 89
imp 1587 89
imp 391 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
= 1294 1447
imp 1597 89
all 1598
imp 1599 89
+ 1452 396
= 17 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 1608 89
imp 1444 1609
imp 1610 89
imp 1611 89
imp 391 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
= 1294 259
imp 1621 89
all 1622
imp 1623 89
= 1502 396
imp 1625 89
all 1626
imp 1627 89
= 1502 1517
imp 1629 89
all 1630
imp 1631 89
+ 1522 482
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1514 1641
imp 1642 89
imp 1643 89
imp 391 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 420 1447
imp 1653 89
all 1654
imp 1655 89
+ 1452 112
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 1444 1665
imp 1666 89
imp 1667 89
imp 391 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
= 1279 5
imp 1677 89
all 1678
imp 1679 89
imp 1676 1680
imp 1652 1681
imp 1628 1682
imp 1375 1683
+ 1445 1
= 1685 482
imp 1686 89
all 1687
imp 1688 89
v n12
= 169 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 1330
all 1695
all 1696
s 1437
* 1698 5
s 1699
= 217 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 127
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 89
imp 1697 1714
imp 1715 89
imp 1716 89
imp 391 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
= 420 1517
imp 1726 89
all 1727
imp 1728 89
+ 1522 112
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1729 1735
imp 1736 89
imp 1737 89
imp 1514 1738
imp 1739 89
imp 1740 89
imp 391 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 186
imp 1725 1750
imp 1689 1751
imp 1375 1752
all 1753
+ 1515 1
= 1755 112
imp 1756 89
all 1757
imp 1758 89
v n13
= 169 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 1330
all 1765
all 1766
s 1507
* 1768 5
s 1769
= 217 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 127
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1767 1784
imp 1785 89
imp 1786 89
imp 391 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 1543
imp 1759 1796
imp 1375 1797
all 1798
all 1799
spec 1565 259 1566
spec 1800 127 1801
spec 1754 112 1802
spec 1684 5 1803
mp 1375 1804 1571
mp 1624 1805 1310
mp 1620 1806 1310
mp 1596 1807 1310
mp 1269 1572 1808
mp 1371 1809 1310
mp 1344 1810 1310
mp 1265 1314 1811
spec 92 51 1310
mp 1261 1812 1813
intro 1814
intro 1815
intro 1816
intro 1817
gen 1818
gen 1819
gen 1820
gen 1821
intro 1822
gen 1823
gen 1824
intro 1825
* 17 259
+ 1827 1
= 1828 5
imp 1829 89
all 1830
imp 1831 89
= 169 1827
imp 1833 89
all 1834
imp 1835 89
* 112 396
= 420 1837
imp 1838 89
all 1839
imp 1840 89
+ 1837 1
= 1842 5
imp 1843 89
all 1844
imp 1845 89
imp 1846 1265
imp 1841 1847
imp 108 1428
imp 1269 1849
all 1850
* 5 127
spec 125 6 1310
spec 1851 1852 1853
spec 1848 1 1854
* 51 17
s 1856
+ 1857 1
= 1858 1827
imp 1859 89
all 1860
imp 1861 89
= 169 1857
imp 1863 89
all 1864
imp 1865 89
* 51 112
s 1867
= 420 1868
imp 1869 89
all 1870
imp 1871 89
+ 1868 1
= 1873 5
imp 1874 89
all 1875
imp 1876 89
imp 1877 1265
imp 1872 1878
spec 1851 378 1853
spec 1879 1852 1880
= 6 378
= 168 1
imp 1883 1265
spec 110 6 1310
spec 1884 378 1885
+ 51 5
= 1 1857
= 1857 1
+ 5 51
= 25 42
spec 15 5 1310
spec 1891 51 1892
+ 17 51
= 1 1894
= 1894 1
+ 5 0
s 1897
+ 17 0
s 1899
= 1900 193
add0 5
law 1902
refl 1898
law 1904
subst 1901 1897 5 1903 1905
addS 5 0
law 1907
subst 1896 1898 6 1906 1908
refl 1890
law 1910
subst 1895 1890 6 1909 1911
= 1857 193
spec 56 5 1310
refl 378
law 1915
subst 1913 377 5 1914 1916
subst 1889 6 1890 1912 1917
subst 1889 1890 1887 1893 1918
subst 1888 378 1887 1919 1916
subst 1883 1890 1887 1893 1912
subst 1883 1887 378 1920 1921
mp 1882 1886 1922
mp 1866 1881 1923
* 259 17
+ 1925 1
= 1926 1827
imp 1927 89
all 1928
imp 1929 89
= 1858 1925
imp 1931 89
all 1932
imp 1933 89
* 396 112
= 1873 1935
imp 1936 89
all 1937
imp 1938 89
+ 1935 1
= 1940 5
imp 1941 89
all 1942
imp 1943 89
imp 1944 1877
imp 1939 1945
* 51 127
s 1947
+ 1948 1
= 1949 17
imp 1950 89
all 1951
imp 1952 89
= 1949 5
imp 1954 89
all 1955
imp 1956 89
imp 108 1957
imp 1953 1958
all 1959
* 127 5
spec 125 378 1310
spec 1960 1961 1962
spec 1946 1852 1963
= 25 17
imp 1965 89
all 1966
imp 1967 89
= 376 396
imp 1969 89
all 1970
imp 1971 89
* 396 5
= 1873 1973
imp 1974 89
all 1975
imp 1976 89
imp 121 1977
imp 864 1978
imp 1972 1979
= 376 482
imp 1981 89
all 1982
imp 1983 89
* 482 5
= 1858 1985
imp 1986 89
all 1987
imp 1988 89
imp 108 1989
imp 238 1990
imp 1984 1991
all 1992
= 376 112
imp 1994 89
all 1995
imp 1996 89
= 1858 148
imp 1998 89
all 1999
imp 2000 89
imp 108 2001
imp 238 2002
imp 1997 2003
all 2004
all 2005
spec 250 51 1310
spec 2006 127 2007
spec 1993 5 2008
spec 1980 5 2009
mp 1248 2010 1310
* 5 1437
s 2012
+ 2013 1
= 2014 402
imp 2015 89
all 2016
imp 2017 89
+ 407 2012
= 127 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 326 2026
imp 1379 2027
all 2028
all 2029
= 420 1385
imp 2031 89
all 2032
imp 2033 89
+ 1390 112
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 2042 89
imp 2030 2043
imp 2044 89
imp 2045 89
imp 391 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 596
* 5 1507
s 2056
+ 2057 1
= 2058 402
imp 2059 89
all 2060
imp 2061 89
+ 407 2056
= 127 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 326 2070
imp 608 2071
all 2072
all 2073
imp 2074 626
imp 2075 89
imp 2076 89
imp 391 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 596
all 2086
spec 641 127 1310
= 234 375
imp 2089 89
all 2090
imp 2091 89
= 376 5
imp 2093 89
all 2094
imp 2095 89
imp 2096 596
imp 2092 2097
imp 108 596
imp 238 2099
all 2100
spec 125 51 1310
spec 2101 375 2102
spec 2098 127 2103
spec 102 51 1310
mp 2092 2104 2105
mp 1248 2106 1310
mp 1235 2088 2107
spec 2087 112 2108
spec 2055 5 2109
mp 1209 2110 1310
mp 238 2011 2111
spec 92 5 1310
mp 1968 2112 2113
mp 1934 1964 2114
= 1961 1852
= 1925 1
imp 2117 1944
spec 110 1961 1310
spec 2118 1852 2119
* 259 1
* 1 259
= 2121 2122
spec 66 127 1310
spec 2123 5 2124
mp 2116 2120 2125
mp 1930 2115 2126
mp 1862 1924 2127
mp 1836 1855 2128
= 169 1445
imp 2130 89
all 2131
imp 2132 89
imp 2133 1114
all 2134
all 2135
* 127 482
s 2137
+ 2138 1
s 477
* 2140 5
s 2141
= 2139 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 2137
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
imp 2155 89
imp 2136 2156
imp 2157 89
imp 2158 89
imp 391 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
= 234 396
imp 2168 89
all 2169
imp 2170 89
= 1279 127
imp 2172 89
all 2173
imp 2174 89
= 169 1515
imp 2176 89
all 2177
imp 2178 89
imp 2179 2027
all 2180
all 2181
* 259 534
s 2183
+ 2184 1
s 1383
* 2186 5
s 2187
= 2185 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 2183
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
imp 2201 89
imp 2182 2202
imp 2203 89
imp 2204 89
imp 391 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 1179 2027
all 2214
all 2215
imp 2216 1485
imp 2217 89
imp 2218 89
imp 391 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 1846
imp 2213 2228
imp 2175 2229
imp 2171 2230
= 234 482
imp 2232 89
all 2233
imp 2234 89
= 169 1698
imp 2236 89
all 2237
imp 2238 89
imp 2239 2071
all 2240
all 2241
s 1445
* 2243 5
s 2244
= 217 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 127
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2258 89
imp 2242 2259
imp 2260 89
imp 2261 89
imp 391 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 1379 2071
all 2271
all 2272
imp 2273 2043
imp 2274 89
imp 2275 89
imp 391 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 108
imp 2270 2285
imp 1624 2286
imp 2235 2287
all 2288
= 234 534
imp 2290 89
all 2291
imp 2292 89
= 169 1768
imp 2294 89
all 2295
imp 2296 89
* 5 1690
s 2298
+ 2299 1
= 2300 402
imp 2301 89
all 2302
imp 2303 89
+ 407 2298
= 127 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2304 2310
imp 2311 89
imp 326 2312
imp 2297 2313
all 2314
all 2315
s 1515
* 2317 5
s 2318
= 217 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 127
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
imp 2332 89
imp 2316 2333
imp 2334 89
imp 2335 89
imp 391 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 533 2313
all 2345
all 2346
imp 2347 569
imp 2348 89
imp 2349 89
imp 391 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 108
imp 2344 2359
imp 1506 2360
imp 2293 2361
all 2362
all 2363
= 234 998
imp 2365 89
all 2366
imp 2367 89
* 5 1760
s 2369
+ 2370 1
= 2371 402
imp 2372 89
all 2373
imp 2374 89
+ 407 2369
= 127 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2375 2381
imp 2382 89
imp 326 2383
imp 1179 2384
all 2385
all 2386
imp 2387 1198
imp 2388 89
imp 2389 89
imp 391 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 533 2384
all 2399
all 2400
imp 2401 569
imp 2402 89
imp 2403 89
imp 391 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 108
imp 2398 2413
imp 132 2414
imp 2368 2415
all 2416
all 2417
all 2418
spec 1243 127 1310
spec 2419 280 2420
spec 2364 17 2421
spec 2289 1852 2422
spec 2231 1 2423
mp 1235 2424 2107
mp 221 2425 1310
* 112 534
s 2427
+ 2428 1
= 2429 2188
imp 2430 89
all 2431
imp 2432 89
+ 2193 2427
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2433 2439
imp 2440 89
imp 2441 89
imp 2182 2442
imp 2443 89
imp 2444 89
imp 391 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2054 2453
imp 481 2071
all 2455
all 2456
* 112 998
s 2458
+ 2459 1
= 2460 504
imp 2461 89
all 2462
imp 2463 89
+ 509 2458
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
imp 2472 89
imp 2457 2473
imp 2474 89
imp 2475 89
imp 391 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2085 2484
all 2485
spec 1062 127 1310
spec 2486 112 2487
spec 2454 5 2488
mp 1209 2489 1310
mp 2167 2426 2490
mp 1223 2491 1310
mp 1832 2129 2492
intro 2493
intro 2494
intro 2495
intro 2496
gen 2497
gen 2498
gen 2499
gen 2500
gen 2501
mp 1257 1826 2502
intro 2503
= 690 5
imp 2505 89
all 2506
imp 2507 89
imp 192 121
imp 2508 2509
spec 656 5 1310
spec 2510 1 2511
+ 259 1
= 2513 127
imp 2514 89
all 2515
imp 2516 89
= 1279 1385
imp 2518 89
all 2519
imp 2520 89
+ 1390 259
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2529 89
imp 2030 2530
imp 2531 89
imp 2532 89
imp 391 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2227 2508
imp 2541 2542
imp 2517 2543
+ 396 1
= 2545 259
imp 2546 89
all 2547
imp 2548 89
imp 1441 2071
all 2550
all 2551
imp 2552 1461
imp 2553 89
imp 2554 89
imp 391 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2284 653
imp 2563 2564
imp 2549 2565
all 2566
+ 482 1
= 2568 112
imp 2569 89
all 2570
imp 2571 89
imp 1511 2313
all 2573
all 2574
imp 2575 1531
imp 2576 89
imp 2577 89
imp 391 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2358 653
imp 2586 2587
imp 2572 2588
all 2589
all 2590
imp 2412 653
imp 2398 2592
imp 132 2593
all 2594
all 2595
all 2596
spec 1230 127 1310
spec 2597 112 2598
spec 2591 17 2599
spec 2567 5 2600
spec 2544 1 2601
mp 132 2602 1310
mp 1209 2603 1310
mp 1223 2604 1310
mp 653 2512 2605
= 0 1
imp 2607 89
imp 596 2608
spec 189 0 1310
spec 2609 1 2610
imp 2227 596
mp 1235 2088 1310
spec 2087 17 2613
spec 2612 1 2614
mp 1223 2615 1310
mp 596 2611 2616
= 1 5
refl 1
law 2619
subst 2618 1 0 1310 2620
mp 2607 2617 2621
intro 2622
mp 192 2606 2623
intro 2624
intro 2625
intro 2626
intro 2627
gen 2628
gen 2629
gen 2630
gen 2631
gen 2632
mp 1244 2504 2633
intro 2634
imp 2085 89
all 2636
imp 608 2313
all 2638
all 2639
imp 2640 626
imp 2641 89
imp 2642 89
imp 391 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
spec 1067 259 1310
spec 2654 1 2655
* 127 1
= 2657 112
imp 2658 89
all 2659
imp 2660 89
= 2121 5
imp 2662 89
all 2663
imp 2664 89
imp 2273 2530
imp 2666 89
imp 2667 89
imp 391 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
s 1935
+ 2677 1
= 2678 1385
imp 2679 89
all 2680
imp 2681 89
+ 1390 1935
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2682 2688
imp 2689 89
imp 2690 89
imp 2273 2691
imp 2692 89
imp 2693 89
imp 391 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 1441 2313
all 2703
all 2704
* 482 127
s 2706
+ 2707 1
= 2708 1447
imp 2709 89
all 2710
imp 2711 89
+ 1452 2706
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 2705 2721
imp 2722 89
imp 2723 89
imp 391 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2705 1665
imp 2733 89
imp 2734 89
imp 391 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
= 1961 1
imp 2743 2744
imp 2732 2745
imp 1511 2384
all 2747
all 2748
imp 2749 1531
imp 2750 89
imp 2751 89
imp 391 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2749 1738
imp 2761 89
imp 2762 89
imp 391 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 104
imp 2760 2772
all 2773
v n14
* 5 2775
s 2776
+ 2777 1
= 2778 402
imp 2779 89
all 2780
imp 2781 89
+ 407 2776
= 127 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 326 2790
imp 533 2791
all 2792
all 2793
imp 2794 1081
imp 2795 89
imp 2796 89
imp 391 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2794 569
imp 2806 89
imp 2807 89
imp 391 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 104
imp 2805 2817
all 2818
all 2819
spec 1097 396 1310
spec 2820 127 2821
spec 2774 690 2822
spec 2746 17 2823
imp 882 2313
all 2825
all 2826
* 280 5
s 2828
= 2708 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 2706
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 89
imp 2827 2843
imp 2844 89
imp 2845 89
imp 391 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
+ 1507 482
= 169 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 2313
all 2860
all 2861
* 482 112
s 2863
+ 2864 1
+ 998 259
s 2866
* 2867 5
s 2868
= 2865 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 2863
= 17 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
imp 2882 89
imp 2862 2883
imp 2884 89
imp 2885 89
imp 391 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2358 2894
imp 608 2384
all 2896
all 2897
imp 2898 626
imp 2899 89
imp 2900 89
imp 391 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
+ 1690 396
= 169 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 2384
all 2915
all 2916
* 534 112
s 2918
+ 2919 1
+ 1437 127
s 2921
* 2922 5
s 2923
= 2920 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 2918
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 89
imp 2917 2938
imp 2939 89
imp 2940 89
imp 391 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2909 2949
all 2950
imp 2552 1609
imp 2952 89
imp 2953 89
imp 391 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2575 1738
imp 2963 89
imp 2964 89
imp 391 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 608 2791
all 2974
all 2975
imp 2976 626
imp 2977 89
imp 2978 89
imp 391 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
+ 1760 396
= 169 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 2791
all 2993
all 2994
+ 1507 127
s 2996
* 2997 5
s 2998
= 1139 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 1137
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 89
imp 2995 3013
imp 3014 89
imp 3015 89
imp 391 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2987 3024
all 3025
all 3026
imp 2973 3027
v n15
* 5 3029
s 3030
+ 3031 1
= 3032 402
imp 3033 89
all 3034
imp 3035 89
+ 407 3030
= 127 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3036 3042
imp 3043 89
imp 326 3044
imp 608 3045
all 3046
all 3047
imp 3048 626
imp 3049 89
imp 3050 89
imp 391 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 1133 3045
all 3060
all 3061
imp 3062 1157
imp 3063 89
imp 3064 89
imp 391 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3059 3073
all 3074
all 3075
imp 2909 3076
all 3077
spec 1174 396 1310
spec 3078 259 3079
spec 3028 112 3080
mp 2962 3081 1310
spec 2951 5 3082
spec 2895 1 3083
mp 2085 3084 1310
subst 2854 846 127 1310 3085
mp 2702 2824 3086
mp 2676 3087 1310
= 690 690
= 2657 1961
imp 3090 89
spec 3091 1 1310
refl 690
law 3093
mp 3089 3092 3094
intro 3095
subst 2665 690 17 3088 3096
mp 2661 1310 3097
intro 3098
gen 3099
mp 2637 2656 3100
intro 3101
dne 3102
mp 694 1310 3103
intro 3104
gen 3105
mp 131 1310 3106
intro 3107
dne 3108
intro 3109
intro 3110
intro 3111
gen 3112
gen 3113
gen 3114
gen 3115
gen 3116
mp 1231 2635 3117
intro 3118
imp 481 1114
all 3120
all 3121
imp 3122 518
imp 3123 89
imp 3124 89
imp 391 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
+ 534 477
= 169 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 1114
all 3139
all 3140
+ 396 216
s 3142
* 3143 5
s 3144
= 1139 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 1137
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 3158 89
imp 3141 3159
imp 3160 89
imp 3161 89
imp 391 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3133 3170
all 3171
imp 1170 3172
all 3173
imp 395 550
all 3175
all 3176
imp 3177 433
imp 3178 89
imp 3179 89
imp 391 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
+ 482 0
= 169 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 550
all 3194
all 3195
* 127 112
s 3197
+ 3198 1
+ 259 0
s 3200
* 3201 5
s 3202
= 3199 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 3197
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
imp 3216 89
imp 3196 3217
imp 3218 89
imp 3219 89
imp 391 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3188 3228
all 3229
ind 1170
+ 534 0
= 169 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 1114
all 3237
all 3238
+ 396 0
s 3240
* 3241 5
s 3242
= 420 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 112
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
imp 3256 89
imp 3239 3257
imp 3258 89
imp 3259 89
imp 391 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
= 1 69
= 70 17
imp 395 1114
all 3271
all 3272
imp 3273 433
imp 3274 89
imp 3275 89
imp 391 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 445
spec 447 112 1310
spec 3285 1 3286
mp 3188 3287 1310
subst 2618 1 51 3288 2620
spec 53 5 1310
subst 3270 51 1 3289 3290
refl 59
law 3292
subst 3269 59 5 3291 3293
imp 882 1114
all 3295
all 3296
= 1279 2829
imp 3298 89
all 3299
imp 3300 89
+ 2834 259
= 17 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3301 3307
imp 3308 89
imp 3309 89
imp 3297 3310
imp 3311 89
imp 3312 89
imp 391 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
+ 112 0
= 1 3322
add0 17
law 3324
refl 1899
law 3326
subst 3323 1899 17 3325 3327
subst 3321 17 1899 3328 1310
subst 3268 5 59 3294 3329
intro 3330
gen 3331
mp 3230 3231 3332
imp 533 2027
all 3334
all 3335
imp 3336 569
imp 3337 89
imp 3338 89
imp 391 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
= 5 2122
imp 3348 89
imp 3347 3349
imp 3350 89
imp 3351 89
all 3352
= 169 1383
imp 3354 89
all 3355
imp 3356 89
imp 3357 2027
all 3358
all 3359
s 260
* 3361 5
s 3362
= 420 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 112
= 17 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
imp 3376 89
imp 3360 3377
imp 3378 89
imp 3379 89
imp 391 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 1179 2071
all 3389
all 3390
imp 3391 1485
imp 3392 89
imp 3393 89
imp 391 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
* 1 396
= 5 3403
imp 3404 89
imp 3402 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3388 3410
imp 2457 518
imp 3412 89
imp 3413 89
imp 391 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
* 1 482
= 5 3423
imp 3424 89
imp 2358 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3422 3430
all 3431
spec 591 127 1310
spec 3432 5 3433
spec 3411 1 3434
mp 3133 3435 1310
+ 998 1383
= 169 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 2027
all 3442
all 3443
* 396 127
s 3445
+ 3446 1
+ 482 260
s 3448
* 3449 5
s 3450
= 3447 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 3445
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
imp 3464 89
imp 3444 3465
imp 3466 89
imp 3467 89
imp 391 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
+ 1437 1445
= 169 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 2071
all 3482
all 3483
s 3134
* 3485 5
s 3486
= 420 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 112
= 17 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
imp 3500 89
imp 3484 3501
imp 3502 89
imp 3503 89
imp 391 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
* 690 259
* 1961 396
= 3514 1
* 112 2122
* 127 397
= 3517 2657
= 1 17
refl 5
law 3520
subst 3519 5 2122 1310 3521
refl 3516
law 3523
subst 3518 2122 5 3522 3524
* 1 1033
= 1 3517
= 3517 1
* 581 259
* 1852 1
* 5 2657
= 3530 3531
spec 86 1 1310
spec 85 112 3533
spec 3532 259 3534
= 3514 3403
* 1 127
= 2657 3537
spec 66 112 1310
spec 3538 1 3539
refl 3513
law 3541
subst 3536 690 581 3540 3542
= 1 3514
* 1961 1
* 127 59
= 3545 3546
* 259 5
* 3548 1
* 259 59
= 3549 3550
all 3551
spec 86 112 1310
spec 3552 1 3553
spec 3547 259 3554
subst 3544 3513 3516 3555 3542
subst 3528 3513 3529 3543 3556
subst 3528 3529 3526 3535 3557
subst 3527 3516 3526 3558 3524
subst 3515 3529 3526 3535 3543
subst 3515 3526 3516 3559 3560
subst 3515 3516 148 3525 3561
imp 882 2071
all 3563
all 3564
* 2706 998
s 3566
+ 3567 1
= 3568 2829
imp 3569 89
all 3570
imp 3571 89
+ 2834 3566
= 17 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
imp 3580 89
imp 3565 3581
imp 3582 89
imp 3583 89
imp 391 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
+ 127 168
+ 259 112
s 3594
= 3595 1
+ 17 127
+ 51 3597
+ 259 280
= 1 3599
= 3599 1
+ 51 17
+ 127 3602
+ 51 112
+ 259 3604
= 3605 1
+ 51 133
+ 51 3594
= 3608 234
+ 1 259
= 2513 3610
spec 15 127 1310
spec 3611 17 3612
refl 3607
law 3614
subst 3609 133 3597 3613 3615
+ 259 234
+ 51 2513
= 3617 3618
+ 396 8
+ 5 2545
= 3620 3621
all 3622
spec 34 127 1310
spec 3623 51 3624
spec 3619 17 3625
subst 3606 3607 3598 3616 3626
= 3599 2513
= 280 1
+ 1 112
= 113 3630
spec 15 17 1310
spec 3631 51 3632
+ 112 51
= 1 3634
= 3634 1
s 3322
= 3637 193
refl 1900
law 3639
subst 3638 1899 17 3325 3640
addS 17 0
law 3642
subst 3636 1900 168 3641 3643
refl 1894
law 3645
subst 3635 1894 168 3644 3646
subst 3629 1894 3602 3633 3647
refl 3593
law 3649
subst 3628 168 3602 3648 3650
subst 3601 3603 3598 3627 3651
subst 3600 3593 3598 3652 3650
+ 3597 51
+ 112 259
+ 3655 51
= 3656 1
+ 51 127
+ 17 3658
+ 112 234
+ 51 113
= 3660 3661
+ 127 8
+ 5 128
= 3663 3664
all 3665
spec 34 17 1310
spec 3666 51 3667
spec 3662 127 3668
+ 17 1270
+ 259 51
+ 112 3671
= 3672 113
spec 3611 51 3612
refl 3670
law 3675
subst 3673 1270 3658 3674 3676
+ 3655 1
+ 112 2513
= 3678 3679
+ 127 5
+ 3681 1
= 3682 3663
all 3683
spec 23 17 1310
spec 3684 127 3685
spec 3680 51 3686
subst 3657 3670 3659 3677 3687
subst 3657 3659 3598 3669 3688
s 3597
= 1 3656
+ 3597 0
s 3692
+ 3655 0
s 3694
= 3695 193
add0 3597
law 3697
refl 3693
law 3699
subst 3696 3692 3597 3698 3700
addS 3597 0
law 3702
subst 3657 3693 3690 3701 3703
refl 3654
law 3705
subst 3691 3654 3690 3704 3706
= 3595 193
refl 222
law 3709
subst 3708 133 3597 3613 3710
subst 3596 3690 3654 3707 3711
subst 3596 3654 3598 3689 3712
subst 3596 3598 3593 3653 3713
+ 998 482
= 169 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 2027
all 3720
all 3721
+ 482 259
s 3723
* 3724 5
s 3725
= 2678 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 1935
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 3722 3740
imp 3741 89
imp 3742 89
imp 391 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
+ 1437 534
= 169 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 2071
all 3757
all 3758
s 1129
* 3760 5
s 3761
= 420 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 112
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
imp 3775 89
imp 3759 3776
imp 3777 89
imp 3778 89
imp 391 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
s 3752
= 169 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 2071
all 3793
all 3794
s 3760
* 3796 5
s 3797
= 2460 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 2458
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3795 3812
imp 3813 89
imp 3814 89
imp 391 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3787 3823
imp 481 2313
all 3825
all 3826
* 112 1437
s 3828
+ 3829 1
= 3830 504
imp 3831 89
all 3832
imp 3833 89
+ 509 3828
= 17 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3834 3840
imp 3841 89
imp 3842 89
imp 3827 3843
imp 3844 89
imp 3845 89
imp 391 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 2651 3854
all 3855
spec 1062 259 1310
spec 3856 133 3857
spec 3824 690 3858
= 2865 3762
imp 3860 89
all 3861
imp 3862 89
+ 3767 2863
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 3871 89
imp 3759 3872
imp 3873 89
imp 3874 89
imp 391 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3402 3883
spec 3884 1 1310
mp 3347 3885 1310
mp 3751 3859 3886
subst 3592 222 3593 3714 3887
subst 3512 3513 148 3562 3888
intro 3889
mp 3348 1310 1310
intro 3891
intro 3892
mp 3350 1310 3893
intro 3894
dne 3895
mp 3348 3890 3896
intro 3897
mp 3347 1310 1310
intro 3899
intro 3900
mp 3350 1310 3901
intro 3902
dne 3903
mp 3347 3898 3904
intro 3905
mp 3351 3906 1310
mp 3476 1310 3907
intro 3908
gen 3909
mp 3353 3436 3910
intro 3911
dne 3912
intro 3913
gen 3914
intro 3915
gen 3916
mp 3174 3333 3917
intro 3918
gen 3919
gen 3920
gen 3921
mp 1175 3119 3922
intro 3923
imp 3357 550
all 3925
all 3926
= 217 3363
imp 3928 89
all 3929
imp 3930 89
+ 3368 127
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 89
imp 3927 3940
imp 3941 89
imp 3942 89
imp 391 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3927 3377
imp 3952 89
imp 3953 89
imp 391 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 104
imp 3951 3963
all 3964
all 3965
imp 1096 3966
all 3967
imp 395 498
all 3969
all 3970
= 217 378
imp 3972 89
all 3973
imp 3974 89
+ 383 127
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 3983 89
imp 3971 3984
imp 3985 89
imp 3986 89
imp 391 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3971 433
imp 3996 89
imp 3997 89
imp 391 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 104
imp 3995 4007
all 4008
all 4009
ind 1096
= 17 1
imp 3188 445
spec 447 17 1310
spec 4013 1 4014
mp 4006 4015 1310
subst 2618 1 51 4016 2620
spec 4013 5 4014
mp 3995 4018 1310
subst 4012 51 1 4017 4019
intro 4020
intro 4021
gen 4022
gen 4023
mp 4010 4011 4024
imp 1182 1485
imp 4026 89
imp 4027 89
imp 391 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
= 17 3537
imp 4037 89
imp 4036 4038
imp 4039 89
imp 4040 89
all 4041
= 420 2142
imp 4043 89
all 4044
imp 4045 89
+ 2147 112
= 17 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 4054 89
imp 2136 4055
imp 4056 89
imp 4057 89
imp 391 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 2054 3349
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4066 4071
imp 481 2027
all 4073
all 4074
imp 4075 518
imp 4076 89
imp 4077 89
imp 391 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 533 2071
all 4087
all 4088
imp 4089 569
imp 4090 89
imp 4091 89
imp 391 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 3405
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4086 4105
all 4106
spec 591 112 1310
spec 4107 17 4108
spec 4072 5 4109
mp 3951 4110 1310
= 17 2122
imp 4112 89
imp 2054 4113
imp 4114 89
imp 4115 89
all 4116
= 217 2142
imp 4118 89
all 4119
imp 4120 89
+ 2147 127
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4121 4127
imp 4128 89
imp 4129 89
imp 2136 4130
imp 4131 89
imp 4132 89
imp 391 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
= 420 2188
imp 4142 89
all 4143
imp 4144 89
+ 2193 112
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
imp 4153 89
imp 2182 4154
imp 4155 89
imp 4156 89
imp 391 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 2552 1665
imp 4166 89
imp 4167 89
imp 391 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 3405
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4165 4181
spec 3432 112 3433
spec 4182 5 4183
mp 4141 4184 1310
= 112 17
= 127 1
* 17 396
= 4188 1
= 1 112
mp 4112 1310 1310
intro 4191
intro 4192
mp 4114 1310 4193
intro 4194
dne 4195
refl 17
law 4197
subst 4190 17 2122 4196 4198
= 4188 3403
imp 2030 1585
imp 4201 89
imp 4202 89
imp 391 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
= 1279 1447
imp 4212 89
all 4213
imp 4214 89
+ 1452 259
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4215 4221
imp 4222 89
imp 4223 89
imp 2552 4224
imp 4225 89
imp 4226 89
imp 391 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4176 4012
imp 4235 4236
imp 2973 104
imp 2586 4238
all 4239
spec 4240 5 1310
spec 4237 1 4241
= 112 658
imp 4243 89
imp 4211 4244
mp 4211 1310 1310
intro 4246
intro 4247
mp 4245 1310 4248
intro 4249
dne 4250
mp 4211 4242 4251
mp 2054 1310 1310
intro 4253
intro 4254
mp 4114 1310 4255
intro 4256
dne 4257
mp 2054 4252 4258
refl 658
law 4260
subst 4200 5 1 4259 4261
subst 4189 2122 17 4199 4262
mp 4243 1310 1310
intro 4264
intro 4265
mp 4245 1310 4266
intro 4267
dne 4268
subst 4187 658 17 4263 4269
mp 4186 1310 4270
intro 4271
gen 4272
mp 4117 4185 4273
intro 4274
dne 4275
mp 37 1310 4276
intro 4277
gen 4278
mp 4042 4111 4279
intro 4280
dne 4281
intro 4282
intro 4283
gen 4284
gen 4285
intro 4286
gen 4287
mp 3968 4025 4288
gen 4289
mp 1098 3924 4290
intro 4291
imp 529 89
all 4293
imp 4294 89
imp 1066 4295
all 4296
imp 444 89
all 4298
imp 4299 89
ind 1066
spec 4298 51 1310
spec 688 1 1310
mp 688 4302 4303
intro 4304
mp 4300 4301 4305
imp 3962 89
all 4307
imp 4308 89
* 1 17
spec 4307 4310 1310
s 1837
+ 4312 1
= 4313 3363
imp 4314 89
all 4315
imp 4316 89
+ 3368 1837
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 89
imp 3927 4326
imp 4327 89
imp 4328 89
imp 391 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 580 4337
* 112 482
s 4339
+ 4340 1
= 4341 504
imp 4342 89
all 4343
imp 4344 89
+ 509 4339
= 17 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4345 4351
imp 4352 89
imp 4353 89
imp 3122 4354
imp 4355 89
imp 4356 89
imp 391 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 1128 4365
all 4366
spec 1062 17 1310
spec 4367 5 4368
spec 4338 1 4369
mp 637 4370 1310
mp 1059 4311 4371
intro 4372
mp 4309 1310 4373
intro 4374
gen 4375
mp 1065 1310 4376
intro 4377
dne 4378
intro 4379
gen 4380
mp 4297 4306 4381
gen 4382
mp 1068 4292 4383
intro 4384
* 127 396
s 4386
+ 4387 1
= 4388 3363
imp 4389 89
all 4390
imp 4391 89
+ 3368 4386
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4392 4398
imp 4399 89
imp 4400 89
imp 3927 4401
imp 4402 89
imp 4403 89
imp 391 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
* 259 482
s 4413
+ 4414 1
= 4415 2142
imp 4416 89
all 4417
imp 4418 89
+ 2147 4413
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 89
imp 2136 4428
imp 4429 89
imp 4430 89
imp 391 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
= 7 767
imp 4440 89
all 4441
imp 4442 89
* 1 767
+ 4444 5
= 396 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
imp 4452 326
imp 2133 4453
all 4454
all 4455
imp 4456 89
imp 4427 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 897 326
imp 2179 4465
all 4466
all 4467
imp 4468 89
imp 4153 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
* 17 127
= 998 967
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 965 4483
imp 4484 89
imp 4485 326
imp 608 4486
all 4487
all 4488
imp 4489 89
imp 625 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
all 4498
all 4499
spec 990 5 1310
spec 4500 1 4501
spec 988 280 4502
spec 4477 4478 4503
* 396 534
s 4505
+ 4506 1
= 4507 2188
imp 4508 89
all 4509
imp 4510 89
+ 2193 4505
= 17 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 89
imp 2182 4520
imp 4521 89
imp 4522 89
imp 391 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
* 482 998
s 4532
+ 4533 1
= 4534 2245
imp 4535 89
all 4536
imp 4537 89
+ 2250 4532
= 17 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
imp 4546 89
imp 2242 4547
imp 4548 89
imp 4549 89
imp 391 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
= 112 384
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 382 4563
imp 4564 89
= 259 319
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 317 4570
imp 4571 89
= 259 2019
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 2018 4577
imp 4578 89
imp 4572 4579
imp 2179 4580
all 4581
all 4582
= 112 4512
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4511 4588
imp 4589 89
imp 4590 89
imp 4583 4591
imp 4592 89
imp 4593 89
imp 4565 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
spec 4556 5 1310
spec 4597 1 1310
= 376 1868
imp 4602 89
all 4603
imp 4604 89
* 1 1868
+ 4606 51
= 127 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4605 4612
imp 4613 89
= 234 477
imp 4615 89
all 4616
imp 4617 89
= 234 1383
imp 4619 89
all 4620
imp 4621 89
= 7 1948
imp 4623 89
all 4624
imp 4625 89
* 1 1948
+ 4627 5
= 259 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
= 7 1857
imp 4636 89
all 4637
imp 4638 89
* 1 1857
+ 4640 5
= 112 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4635 4648
imp 4622 4649
spec 4455 0 1310
spec 4650 51 4651
spec 452 259 1310
mp 4618 4652 4653
mp 4614 4654 1310
mp 391 1310 4655
= 5 482
imp 4657 89
* 400 259
s 4659
= 1101 4660
imp 4661 89
all 4662
imp 4663 89
* 1 4660
+ 4665 1099
= 396 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4664 4671
imp 4672 89
+ 400 1
= 4674 1445
imp 4675 89
all 4676
imp 4677 89
s 280
+ 4679 1
= 4680 1515
imp 4681 89
all 4682
imp 4683 89
* 4679 396
s 4685
= 7 4686
imp 4687 89
all 4688
imp 4689 89
* 1 4686
+ 4691 5
= 482 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4690 4697
imp 4698 89
* 4679 127
s 4700
= 7 4701
imp 4702 89
all 4703
imp 4704 89
* 1 4701
+ 4706 5
= 259 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4705 4712
imp 4713 89
imp 4699 4714
imp 4684 4715
* 1 534
imp 974 4452
imp 2239 4718
all 4719
spec 4720 6 1310
spec 4716 4717 4721
= 4680 6
imp 4723 89
all 4724
imp 4725 89
imp 1265 4726
spec 175 6 1310
spec 4727 482 4728
mp 1179 4729 1310
mp 4678 4722 4730
= 420 998
imp 4732 89
all 4733
imp 4734 89
* 280 396
s 4736
= 7 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 5
= 482 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
= 2014 4686
imp 4751 89
all 4752
imp 4753 89
+ 4691 2012
= 482 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4754 4760
imp 4761 89
imp 4750 4762
imp 4735 4763
* 400 482
s 4765
= 2058 4766
imp 4767 89
all 4768
imp 4769 89
* 1 4766
+ 4771 2056
= 534 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4770 4777
imp 4778 89
imp 974 4779
imp 1441 4780
all 4781
spec 4782 5 1310
spec 4764 1 4783
mp 1179 4784 1310
all 4720
imp 2297 1008
all 4787
all 4788
= 420 1515
imp 4790 89
all 4791
imp 4792 89
imp 367 4750
imp 4793 4794
imp 4789 4795
s 1690
= 169 4797
imp 4798 89
all 4799
imp 4800 89
* 168 998
s 4802
= 7 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 5
= 1437 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
imp 4816 974
imp 4801 4817
all 4818
all 4819
imp 4452 974
imp 2239 4821
imp 4820 4822
all 4823
* 168 1437
s 4825
= 7 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 5
= 1507 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4839 1007
imp 882 4840
all 4841
all 4842
imp 897 1007
imp 1015 4844
imp 4843 4845
all 4846
all 4847
* 168 1507
s 4849
= 7 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 5
= 1690 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
= 1437 890
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 888 4868
imp 4869 89
imp 4863 4870
imp 882 4871
all 4872
all 4873
= 534 938
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 936 4879
imp 4880 89
imp 4881 4816
imp 1015 4882
imp 4874 4883
all 4884
all 4885
all 4886
* 168 1690
s 4888
= 7 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 5
= 1760 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 897
imp 882 4903
all 4904
all 4905
imp 1022 4839
imp 1015 4907
imp 4906 4908
all 4909
all 4910
all 4911
all 4912
= 2775 1000
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 997 4918
imp 4919 89
imp 4920 897
imp 882 4921
all 4922
all 4923
= 1690 890
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 888 4929
imp 4930 89
imp 1022 4931
imp 1015 4932
imp 4924 4933
all 4934
all 4935
all 4936
all 4937
all 4938
spec 1031 259 1310
spec 4939 127 4940
spec 4913 112 4941
spec 4887 17 4942
spec 4848 1383 4943
spec 4824 5 4944
spec 4796 1 4945
mp 4786 4946 1310
mp 2133 4947 1310
mp 326 4948 1310
mp 4452 4785 4949
mp 4673 4731 4950
intro 4951
= 25 534
imp 4953 89
all 4954
imp 4955 89
imp 4012 89
imp 4957 1265
imp 121 4958
spec 210 5 1310
spec 4959 482 4960
= 420 6
imp 4962 89
all 4963
imp 4964 89
imp 4965 121
spec 704 5 1310
spec 4966 482 4967
mp 2133 4968 1310
mp 4956 4961 4969
mp 4658 4970 1310
mp 1179 4952 4971
mp 1113 1310 4972
intro 4973
* 17 1437
s 4975
+ 4976 1
s 6
* 4978 127
s 4979
= 4977 4980
imp 4981 89
all 4982
imp 4983 89
* 1 4980
+ 4985 4975
= 259 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4984 4991
imp 4992 89
subst 3519 5 482 1310 3521
* 2317 127
s 4995
= 2014 4996
imp 4997 89
all 4998
imp 4999 89
* 1 4996
+ 5001 2012
= 259 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
* 1445 112
s 5010
= 7 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 5
= 127 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
= 1502 5011
imp 5025 89
all 5026
imp 5027 89
+ 5016 482
= 127 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
* 1515 127
s 5037
= 1685 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 534
= 259 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 7 5038
imp 5052 89
all 5053
imp 5054 89
+ 5043 5
= 259 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
= 482 1
imp 5063 5064
imp 5051 5065
* 1698 259
s 5067
= 169 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 17
= 396 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
= 7 5068
imp 5082 89
all 5083
imp 5084 89
+ 5073 5
= 396 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 104
imp 5081 5094
all 5095
= 169 4737
imp 5097 89
all 5098
imp 5099 89
+ 4742 17
= 482 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5100 5106
imp 5107 89
imp 4750 104
imp 5108 5109
all 5110
all 5111
= 534 348
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 346 5117
imp 5118 89
= 534 360
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 359 5124
imp 5125 89
imp 5126 104
imp 5119 5127
all 5128
all 5129
all 5130
spec 373 112 1310
spec 5131 17 5132
spec 5112 482 5133
spec 5096 396 5134
spec 5066 1 5135
* 1445 259
s 5137
= 1502 5138
imp 5139 89
all 5140
imp 5141 89
* 1 5138
+ 5143 482
= 396 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5142 5149
imp 5150 89
= 1685 1445
imp 5152 89
all 5153
imp 5154 89
= 1755 1515
imp 5156 89
all 5157
imp 5158 89
* 1515 396
s 5160
= 7 5161
imp 5162 89
all 5163
imp 5164 89
* 1 5161
+ 5166 5
= 482 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5165 5172
imp 5173 89
imp 5174 5063
imp 5159 5175
spec 4720 482 1310
spec 5176 396 5177
spec 92 1383 1310
mp 5155 5178 5179
mp 5151 5180 1310
mp 5036 5136 5181
= 169 811
imp 5183 89
all 5184
imp 5185 89
* 1 811
+ 5187 17
= 259 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
subst 5195 5 482 1310 1310
mp 5024 5182 5196
subst 5009 396 1 5197 1310
subst 4993 482 5 4994 5198
mp 1113 1310 5199
intro 5200
mp 4658 4974 5201
intro 5202
dne 5203
intro 5204
intro 5205
gen 5206
gen 5207
mp 2136 1310 5208
mp 4427 5209 1310
intro 5210
mp 4430 4656 5211
intro 5212
mp 4433 4601 5213
intro 5214
mp 4599 4600 5215
intro 5216
intro 5217
mp 4456 1310 1310
intro 5219
intro 5220
mp 4458 1310 5221
intro 5222
dne 5223
mp 4456 5218 5224
intro 5225
mp 4427 1310 1310
intro 5227
intro 5228
mp 4458 1310 5229
intro 5230
dne 5231
mp 4427 5226 5232
intro 5233
mp 4459 5234 1310
mp 4558 1310 5235
intro 5236
gen 5237
mp 4461 1310 5238
intro 5239
dne 5240
mp 4531 1310 5241
intro 5242
gen 5243
mp 4464 4504 5244
intro 5245
dne 5246
intro 5247
mp 625 1310 1310
intro 5249
intro 5250
mp 627 1310 5251
intro 5252
dne 5253
mp 625 5248 5254
intro 5255
mp 611 1310 1310
intro 5257
intro 5258
mp 627 1310 5259
intro 5260
dne 5261
mp 611 5256 5262
intro 5263
mp 628 1310 1310
intro 5265
intro 5266
mp 630 1310 5267
intro 5268
dne 5269
mp 628 5264 5270
intro 5271
mp 391 1310 1310
intro 5273
intro 5274
mp 630 1310 5275
intro 5276
dne 5277
mp 391 5272 5278
intro 5279
mp 631 5280 1310
mp 4439 1310 5281
intro 5282
gen 5283
mp 633 1310 5284
intro 5285
dne 5286
mp 4412 1310 5287
intro 5288
gen 5289
mp 636 1310 5290
intro 5291
dne 5292
intro 5293
gen 5294
gen 5295
gen 5296
mp 1063 4385 5297
intro 5298
* 280 482
s 5300
= 7 5301
imp 5302 89
all 5303
imp 5304 89
* 1 5301
+ 5306 5
= 534 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5305 5312
imp 5313 89
imp 5314 89
all 5315
imp 1007 89
all 5317
imp 5318 89
= 1437 319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 317 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
all 5329
spec 475 396 1310
spec 5330 259 5331
spec 5319 5 5332
= 169 5301
imp 5334 89
all 5335
imp 5336 89
+ 5306 17
= 534 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5337 5343
imp 5344 89
* 216 534
s 5346
= 7 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 5
= 998 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
= 169 770
imp 5361 89
all 5362
imp 5363 89
* 1 770
+ 5365 17
= 396 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
= 7 770
imp 5374 89
all 5375
imp 5376 89
+ 5365 5
= 396 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5377 5383
imp 5384 89
* 216 396
s 5386
= 169 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 17
= 482 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
= 7 5387
imp 5401 89
all 5402
imp 5403 89
+ 5392 5
= 482 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5404 5410
imp 5411 89
imp 5412 104
imp 5400 5413
* 260 482
s 5415
= 169 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 17
= 534 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
= 7 5416
imp 5430 89
all 5431
imp 5432 89
+ 5421 5
= 534 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5433 5439
imp 5440 89
imp 5441 104
imp 5429 5442
all 5443
* 280 534
s 5445
= 169 5446
imp 5447 89
all 5448
imp 5449 89
* 1 5446
+ 5451 17
= 998 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
= 7 5446
imp 5460 89
all 5461
imp 5462 89
+ 5451 5
= 998 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5463 5469
imp 5470 89
imp 5471 104
imp 5459 5472
all 5473
all 5474
= 1437 348
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 346 5480
imp 5481 89
= 1437 360
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 359 5487
imp 5488 89
imp 5489 104
imp 5482 5490
all 5491
all 5492
all 5493
spec 373 259 1310
spec 5494 127 5495
spec 5475 17 5496
spec 5444 1 5497
spec 5414 5 5498
= 420 127
imp 5500 89
all 5501
imp 5502 89
= 217 259
imp 5504 89
all 5505
imp 5506 89
imp 5360 5412
imp 5507 5508
imp 608 4817
all 5510
spec 5511 17 1310
spec 5509 1 5512
mp 5503 5513 1310
mp 5314 5514 1310
mp 5385 5499 5515
mp 5373 5516 1310
subst 5360 1 5 5517 1310
mp 5345 1310 5518
intro 5519
gen 5520
mp 5316 5333 5521
intro 5522
dne 5523
intro 5524
intro 5525
intro 5526
gen 5527
gen 5528
gen 5529
gen 5530
gen 5531
gen 5532
gen 5533
mp 1032 5299 5534
intro 5535
imp 754 713
imp 596 5537
all 5538
+ 1284 1
= 5540 5
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5546 89
imp 5547 89
imp 596 5548
imp 5549 89
imp 5550 89
all 5551
+ 396 112
+ 5553 1
= 5554 5
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 716 5559
imp 5560 89
imp 5561 89
imp 596 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
spec 726 113 1310
spec 5567 5 5568
imp 1007 326
imp 533 5570
all 5571
all 5572
imp 5573 89
imp 1080 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 974 945
imp 608 5583
all 5584
all 5585
imp 5586 89
all 5587
= 2513 5
imp 5589 89
all 5590
imp 5591 89
= 8 259
imp 5593 89
all 5594
imp 5595 89
imp 5596 713
imp 596 5597
all 5598
= 2545 5
imp 5600 89
all 5601
imp 5602 89
imp 1007 945
imp 533 5604
all 5605
all 5606
imp 5607 89
all 5608
imp 5609 89
imp 5603 5610
imp 5599 5611
imp 596 5612
= 2568 5
imp 5614 89
all 5615
imp 5616 89
imp 4816 945
imp 882 5618
all 5619
all 5620
imp 5621 89
all 5622
imp 5623 89
imp 5617 5624
imp 716 5625
imp 596 5626
all 5627
+ 534 1
= 5629 5
imp 5630 89
all 5631
imp 5632 89
= 1507 890
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 888 5638
imp 5639 89
imp 5640 945
imp 882 5641
all 5642
all 5643
imp 5644 89
all 5645
imp 5646 89
imp 5633 5647
imp 716 5648
imp 596 5649
all 5650
all 5651
spec 958 127 1310
spec 5652 112 5653
spec 5628 17 5654
spec 5613 1 5655
mp 596 5656 1310
mp 5539 5657 1310
= 2513 1284
imp 5659 89
all 5660
imp 5661 89
= 2545 5553
imp 5663 89
all 5664
imp 5665 89
imp 5558 5603
imp 5666 5667
= 2568 17
imp 5669 89
all 5670
imp 5671 89
imp 108 5617
imp 5672 5673
all 5674
spec 125 127 1310
spec 5675 3681 5676
spec 5668 1 5677
= 3681 3681
spec 5660 5 1310
refl 3681
law 5681
mp 5679 5680 5682
intro 5683
mp 5662 5678 5684
mp 5544 5685 1310
mp 5592 5658 5686
imp 4816 326
imp 1179 5688
all 5689
all 5690
imp 5691 89
imp 1359 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
* 260 112
s 5701
= 217 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 127
= 5 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
= 127 4445
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 4443 5720
imp 5721 89
= 112 4445
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 4443 5727
imp 5728 89
imp 5722 5729
imp 533 5730
all 5731
all 5732
imp 5733 89
imp 5715 5734
imp 5735 89
imp 5736 89
all 5737
imp 5596 802
imp 596 5739
all 5740
= 8 396
imp 5742 89
all 5743
imp 5744 89
imp 5745 868
imp 596 5746
all 5747
* 477 127
s 5749
= 169 5750
imp 5751 89
all 5752
imp 5753 89
* 1 5750
+ 5755 17
= 5 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
= 259 890
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 888 5768
imp 5769 89
imp 5770 904
imp 1179 5771
all 5772
all 5773
imp 5774 89
imp 5763 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 709 5780
imp 5748 5781
imp 864 5782
imp 709 758
imp 596 5784
all 5785
= 5 5366
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5364 5791
imp 5792 89
= 396 967
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 965 5798
imp 5799 89
= 112 967
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 965 5805
imp 5806 89
imp 5800 5807
imp 882 5808
all 5809
all 5810
imp 5811 89
imp 5793 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 754 5817
imp 5786 5818
imp 750 5819
all 5820
spec 920 1 1310
spec 919 5 5822
spec 5821 112 5823
spec 5783 17 5824
mp 238 5825 1310
mp 5741 5826 1310
= 5554 17
imp 5828 89
all 5829
imp 5830 89
= 113 5553
imp 5832 89
all 5833
imp 5834 89
+ 482 127
= 128 5836
imp 5837 89
all 5838
imp 5839 89
+ 5836 1
= 5841 5
imp 5842 89
all 5843
imp 5844 89
imp 5845 930
imp 5840 5846
= 2513 17
imp 5848 89
all 5849
imp 5850 89
imp 108 5592
imp 5851 5852
all 5853
spec 125 17 1310
spec 5854 1284 5855
spec 5847 5 5856
+ 17 259
= 5858 1284
spec 5833 259 1310
spec 3631 259 3632
mp 5859 5860 5861
intro 5862
mp 5835 5857 5863
mp 5831 5864 1310
mp 117 5827 5865
imp 4839 326
imp 1379 5867
all 5868
all 5869
imp 5870 89
imp 1398 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
spec 5877 1 1310
imp 1007 5729
imp 533 5881
all 5882
all 5883
imp 5884 89
imp 5715 5885
imp 5886 89
spec 5695 17 1310
mp 5715 1310 1310
= 420 534
imp 5890 89
all 5891
imp 5892 89
= 259 4743
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 4741 5898
imp 5899 89
= 127 4743
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 4741 5905
imp 5906 89
imp 5900 5907
imp 5893 5908
= 259 967
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 965 5914
imp 5915 89
imp 5800 5916
imp 1379 5917
all 5918
spec 5919 5 1310
spec 5909 1 5920
mp 533 5921 1310
* 280 998
s 5923
= 7 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 5
= 1437 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 5900
imp 5893 5938
imp 4839 5800
imp 1379 5940
all 5941
spec 5942 5 1310
spec 5939 1 5943
mp 533 5944 1310
mp 1007 5945 1310
mp 5722 5922 5946
intro 5947
intro 5948
gen 5949
gen 5950
mp 5884 5889 5951
intro 5952
mp 5887 5888 5953
intro 5954
mp 5697 5880 5955
intro 5956
intro 5957
mp 5733 1310 1310
intro 5959
intro 5960
mp 5735 1310 5961
intro 5962
dne 5963
mp 5733 5958 5964
intro 5965
intro 5889
intro 5967
mp 5735 1310 5968
intro 5969
dne 5970
mp 5715 5966 5971
intro 5972
mp 5736 5973 1310
mp 5879 1310 5974
intro 5975
gen 5976
mp 5738 5866 5977
intro 5978
dne 5979
mp 5700 1310 5980
intro 5981
gen 5982
mp 5588 5687 5983
intro 5984
dne 5985
intro 5986
mp 5544 1310 1310
intro 5988
intro 5989
mp 5546 1310 5990
intro 5991
dne 5992
mp 5544 5987 5993
intro 5994
mp 5539 1310 1310
intro 5996
intro 5997
mp 5546 1310 5998
intro 5999
dne 6000
mp 5539 5995 6001
intro 6002
mp 5547 1310 1310
intro 6004
intro 6005
mp 5549 1310 6006
intro 6007
dne 6008
mp 5547 6003 6009
intro 6010
mp 596 1310 1310
intro 6012
intro 6013
mp 5549 1310 6014
intro 6015
dne 6016
mp 596 6011 6017
intro 6018
mp 5550 6019 1310
mp 5582 1310 6020
intro 6021
gen 6022
mp 5552 5569 6023
intro 6024
dne 6025
gen 6026
gen 6027
gen 6028
gen 6029
mp 991 5536 6030
intro 6031
= 169 127
imp 6033 89
all 6034
imp 6035 89
imp 974 5729
imp 6036 6037
all 6038
all 6039
imp 6040 89
all 6041
imp 6042 89
imp 709 6043
all 6044
spec 6044 5 1310
mp 1968 6046 2113
intro 6047
= 169 216
imp 6049 89
all 6050
imp 6051 89
imp 6052 6037
all 6053
all 6054
imp 6055 89
all 6056
imp 6057 89
imp 809 6058
imp 6044 6059
all 6060
= 2 17
imp 6062 89
all 6063
imp 6064 89
imp 395 946
all 6066
all 6067
imp 6068 89
all 6069
imp 6070 89
imp 6065 6071
ind 6044
= 0 319
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 317 6078
imp 6079 89
imp 4452 6080
imp 395 6081
all 6082
all 6083
spec 6069 0 1310
= 169 17
imp 6086 89
all 6087
imp 6088 89
spec 181 5 1310
= 420 0
imp 6091 89
all 6092
imp 6093 89
imp 97 1265
imp 6094 6095
spec 1851 0 1853
spec 6096 5 6097
mp 395 6098 1310
spec 97 5 1310
mp 6065 6099 6100
mp 6089 6090 6101
intro 6102
dne 6103
intro 6104
intro 6105
gen 6106
gen 6107
mp 6084 6085 6108
intro 6109
intro 6110
mp 6072 6073 6111
mp 709 1310 1310
= 169 260
imp 6114 89
all 6115
imp 6116 89
imp 1007 904
imp 6117 6118
all 6119
all 6120
imp 6121 89
all 6122
imp 6123 89
imp 4750 89
all 6125
imp 974 89
all 6127
imp 6128 89
= 998 319
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 317 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
all 6139
spec 475 259 1310
spec 6140 127 6141
spec 6129 5 6142
imp 4816 5807
imp 481 6144
all 6145
all 6146
imp 6147 89
all 6148
imp 6149 89
* 216 259
s 6151
= 169 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 17
= 5 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
imp 5916 5807
imp 608 6166
all 6167
all 6168
imp 6169 89
imp 6165 6170
imp 6171 89
imp 6172 89
all 6173
= 59 396
imp 6175 89
all 6176
imp 6177 89
imp 5596 6178
imp 596 6179
all 6180
* 260 396
s 6182
= 169 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 17
= 5 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
= 396 1000
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 997 6201
imp 6202 89
= 112 1000
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 997 6208
imp 6209 89
imp 6203 6210
imp 533 6211
all 6212
all 6213
imp 6214 89
imp 6196 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 5596 6220
imp 6181 6221
imp 1235 6222
= 59 482
imp 6224 89
all 6225
imp 6226 89
imp 709 6227
imp 596 6228
all 6229
= 5 5338
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 5337 6235
imp 6236 89
= 482 4809
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 4807 6242
imp 6243 89
= 112 4809
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 4807 6249
imp 6250 89
imp 6244 6251
imp 882 6252
all 6253
all 6254
imp 6255 89
imp 6237 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 5745 6261
imp 6230 6262
imp 2171 6263
all 6264
= 534 890
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 888 6270
imp 6271 89
imp 6272 904
imp 882 6273
all 6274
all 6275
imp 6276 89
imp 878 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 709 6282
imp 871 6283
imp 864 6284
all 6285
all 6286
spec 920 5 1310
spec 6287 112 6288
spec 6265 17 6289
spec 6223 1 6290
mp 750 6291 1310
= 8 482
imp 6293 89
all 6294
imp 6295 89
imp 6296 6178
imp 596 6297
spec 6298 1 1310
mp 596 6299 1310
= 128 396
imp 6301 89
all 6302
imp 6303 89
= 25 259
imp 6305 89
all 6306
imp 6307 89
imp 5592 108
imp 6308 6309
spec 125 1 1310
spec 124 112 6311
spec 6310 259 6312
mp 754 6313 1310
mp 6304 6314 1310
mp 5745 6300 6315
intro 6316
intro 6317
gen 6318
mp 761 6292 6319
= 2568 127
imp 6321 89
all 6322
imp 6323 89
imp 5633 108
imp 4956 6325
spec 124 396 6311
spec 6326 112 6327
* 216 482
s 6329
= 7 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 5
= 534 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
= 8 534
imp 6344 89
all 6345
imp 6346 89
imp 6343 6347
= 8 998
imp 6349 89
all 6350
imp 6351 89
imp 1007 6352
all 6353
= 8 1437
imp 6355 89
all 6356
imp 6357 89
imp 5326 6358
all 6359
all 6360
spec 925 396 1310
spec 6361 259 6362
spec 6354 17 6363
spec 6348 1 6364
mp 4750 6365 1310
mp 6296 6328 6366
mp 6324 6367 1310
mp 754 6320 6368
imp 4839 6210
imp 3357 6370
all 6371
all 6372
imp 6373 89
all 6374
imp 6375 89
spec 6374 1 1310
= 5 259
imp 6378 89
= 420 482
imp 6380 89
all 6381
imp 6382 89
= 396 5464
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 5463 6388
imp 6389 89
= 127 5464
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 5463 6395
imp 6396 89
imp 6390 6397
imp 6383 6398
= 259 4809
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 4807 6404
imp 6405 89
imp 6244 6406
imp 1179 6407
all 6408
spec 6409 5 1310
spec 6399 1 6410
mp 608 6411 1310
* 280 1437
s 6413
= 7 6414
imp 6415 89
all 6416
imp 6417 89
* 1 6414
+ 6419 5
= 1507 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6418 6425
imp 6426 89
imp 6427 6390
imp 6383 6428
imp 4863 6244
imp 1179 6430
all 6431
spec 6432 5 1310
spec 6429 1 6433
mp 608 6434 1310
mp 4816 6435 1310
mp 5916 6412 6436
intro 6437
= 25 396
imp 6439 89
all 6440
imp 6441 89
spec 4959 259 4960
spec 4966 259 4967
mp 481 6444 1310
mp 6442 6443 6445
mp 6379 6446 1310
mp 608 6438 6447
mp 5807 1310 6448
intro 6449
* 6 534
s 6451
= 169 6452
imp 6453 89
all 6454
imp 6455 89
* 1 6452
+ 6457 17
= 127 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6456 6463
imp 6464 89
subst 3519 5 259 1310 3521
* 477 998
s 6467
= 7 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 5
= 1437 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
* 1383 534
s 6482
= 7 6483
imp 6484 89
all 6485
imp 6486 89
* 1 6483
+ 6488 5
= 127 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6487 6494
imp 6495 89
= 217 6468
imp 6497 89
all 6498
imp 6499 89
+ 6473 127
= 1437 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
* 1383 1437
s 6509
= 1279 6510
imp 6511 89
all 6512
imp 6513 89
* 1 6510
+ 6515 259
= 1507 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6514 6521
imp 6522 89
= 7 6510
imp 6524 89
all 6525
imp 6526 89
+ 6515 5
= 1507 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6535 4187
imp 6523 6536
* 1445 1507
s 6538
= 169 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 17
= 1690 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
= 7 6539
imp 6553 89
all 6554
imp 6555 89
+ 6544 5
= 1690 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 104
imp 6552 6565
all 6566
* 280 1690
s 6568
= 169 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 17
= 1760 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
= 7 6569
imp 6583 89
all 6584
imp 6585 89
+ 6574 5
= 1760 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
imp 6594 104
imp 6582 6595
all 6596
all 6597
= 2775 348
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 346 6603
imp 6604 89
= 2775 360
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 359 6610
imp 6611 89
imp 6612 104
imp 6605 6613
all 6614
all 6615
all 6616
spec 373 998 1310
spec 6617 534 6618
spec 6598 259 6619
spec 6567 112 6620
spec 6537 1 6621
mp 6508 6622 1310
mp 6481 6623 1310
subst 6496 112 1 6624 1310
intro 6625
* 6 1437
s 6627
= 169 6628
imp 6629 89
all 6630
imp 6631 89
* 1 6628
+ 6633 17
= 1507 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6632 6639
imp 6640 89
= 1 396
refl 259
law 6643
subst 6642 259 5 6466 6644
subst 6641 5 259 6645 1310
mp 6481 6626 6646
subst 6465 259 5 6466 6647
mp 5807 1310 6648
intro 6649
mp 6379 6450 6650
intro 6651
dne 6652
intro 6653
intro 6654
gen 6655
gen 6656
mp 6147 6377 6657
intro 6658
intro 6659
mp 6169 1310 1310
intro 6661
intro 6662
mp 6171 1310 6663
intro 6664
dne 6665
mp 6169 6660 6666
intro 6667
mp 6165 1310 1310
intro 6669
intro 6670
mp 6171 1310 6671
intro 6672
dne 6673
mp 6165 6668 6674
intro 6675
mp 6172 6676 1310
mp 6376 1310 6677
intro 6678
gen 6679
mp 6174 6369 6680
intro 6681
dne 6682
mp 6150 1310 6683
intro 6684
gen 6685
mp 6126 6143 6686
intro 6687
dne 6688
mp 6124 1310 6689
intro 6690
gen 6691
mp 6042 6113 6692
intro 6693
dne 6694
intro 6695
= 25 168
imp 6697 89
all 6698
imp 6699 89
imp 186 108
imp 6700 6701
spec 124 193 6311
spec 6702 17 6703
spec 102 1 1310
mp 102 6704 6705
mp 809 6706 1310
mp 709 6696 6707
intro 6708
intro 6709
gen 6710
mp 6061 6112 6711
mp 6045 6048 6712
intro 6713
intro 6714
intro 6715
gen 6716
gen 6717
gen 6718
gen 6719
mp 959 6032 6720
intro 6721
mp 323 1310 1310
intro 6723
intro 6724
mp 325 1310 6725
intro 6726
dne 6727
+ 5 318
= 6729 127
spec 6306 318 1310
* 5 342
+ 17 6732
= 6733 1
= 1 259
refl 127
law 6736
subst 6735 127 319 1310 6737
spec 1891 318 1892
subst 6734 319 127 6738 6739
mp 6730 6731 6740
intro 6741
mp 6308 1310 6742
intro 6743
gen 6744
mp 322 6728 6745
intro 6746
dne 6747
intro 6748
gen 6749
gen 6750
gen 6751
gen 6752
mp 926 6722 6753
intro 6754
= 7 127
imp 6756 89
all 6757
imp 6758 89
* 6 259
s 6760
* 6761 1
* 6152 17
s 6763
= 6762 6764
imp 6765 89
all 6766
imp 6767 89
imp 6759 6768
all 6769
imp 6770 89
all 6771
imp 204 758
imp 596 6773
all 6774
* 6 396
s 6776
* 6777 1
* 4737 17
s 6779
= 6778 6780
imp 6781 89
all 6782
imp 6783 89
imp 809 6784
all 6785
imp 6786 89
all 6787
imp 6788 89
imp 6775 6789
imp 750 6790
spec 826 17 1310
spec 6791 5 6792
mp 864 6793 1310
mp 871 6794 1310
= 420 6152
imp 6796 89
all 6797
imp 6798 89
+ 6157 112
= 5 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6799 6805
imp 6806 89
imp 974 5807
imp 608 6808
all 6809
all 6810
imp 6811 89
imp 6807 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
* 342 5
s 6818
* 341 259
+ 6820 17
* 6819 6821
+ 259 6822
= 6823 348
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 346 6828
imp 6829 89
* 6183 112
s 6831
* 6182 482
+ 6833 127
* 6832 6834
+ 482 6835
= 6836 890
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 888 6841
imp 6842 89
imp 897 6843
imp 882 6844
all 6845
all 6846
imp 6847 89
imp 6830 6848
imp 6849 89
s 327
* 312 127
+ 6852 5
* 6851 6853
+ 127 6854
spec 6815 6855 1310
= 25 341
imp 6857 89
all 6858
imp 6859 89
imp 121 4965
spec 175 5 1310
spec 6861 312 6862
= 128 341
imp 6864 89
all 6865
imp 6866 89
= 25 127
imp 6868 89
all 6869
imp 6870 89
= 113 259
imp 6872 89
all 6873
imp 6874 89
imp 5592 121
imp 6875 6876
= 128 17
imp 6878 89
all 6879
imp 6880 89
imp 108 930
imp 6881 6882
all 6883
spec 125 5 1310
spec 6884 112 6885
spec 6877 312 6886
mp 6871 6887 1310
+ 1947 1
= 6889 341
imp 6890 89
all 6891
imp 6892 89
= 128 1947
imp 6894 89
all 6895
imp 6896 89
* 51 259
= 2513 6898
imp 6899 89
all 6900
imp 6901 89
+ 6898 1
= 6903 5
imp 6904 89
all 6905
imp 6906 89
imp 6907 5592
imp 6902 6908
= 2545 17
imp 6910 89
all 6911
imp 6912 89
imp 108 5603
imp 6913 6914
all 6915
spec 125 112 1310
spec 6916 1867 6917
spec 6909 312 6918
= 112 1867
imp 4187 5592
spec 110 112 1310
spec 6921 1867 6922
= 1 1947
spec 56 112 1310
refl 1867
law 6926
subst 6924 1867 112 6925 6927
mp 6920 6923 6928
mp 6897 6919 6929
= 128 127
imp 6931 89
all 6932
imp 6933 89
= 234 280
imp 6935 89
all 6936
imp 6937 89
= 234 216
imp 6939 89
all 6940
imp 6941 89
= 6903 265
imp 6943 89
all 6944
imp 6945 89
imp 5592 6946
imp 6942 6947
= 234 260
imp 6949 89
all 6950
imp 6951 89
+ 1856 1
= 6953 554
imp 6954 89
all 6955
imp 6956 89
imp 108 6957
imp 6952 6958
all 6959
= 6953 148
imp 6961 89
all 6962
imp 6963 89
imp 108 6964
imp 864 6965
all 6966
all 6967
spec 157 51 1310
spec 6968 168 6969
spec 6960 112 6970
spec 6948 112 6971
spec 452 17 1310
mp 6938 6972 6973
spec 92 112 1310
mp 6934 6974 6975
mp 6893 6930 6976
mp 6867 6888 6977
mp 6860 6863 6978
mp 346 1310 6979
* 1 6853
+ 6981 127
* 6982 313
+ 6983 5
= 6855 6984
spec 6825 6982 1310
s 841
* 6987 6821
+ 259 6988
* 1 6821
+ 6990 259
* 6991 342
+ 6992 17
= 6989 6993
* 6152 1
s 6995
* 6151 396
+ 6997 5
* 6996 6998
+ 396 6999
* 1 6998
+ 7001 396
* 7002 6152
+ 7003 5
= 7000 7004
all 7005
* 6183 1
s 7007
* 6182 17
+ 7009 5
* 7008 7010
+ 17 7011
* 1 7010
+ 7013 17
* 7014 6183
+ 7015 5
= 7012 7016
all 7017
all 7018
spec 839 312 1310
spec 7019 127 7020
spec 7006 5 7021
spec 6994 1 7022
mp 6985 6986 7023
intro 7024
mp 6827 6980 7025
intro 7026
mp 6830 1310 7027
* 884 1
= 7029 6835
imp 7030 89
all 7031
imp 7032 89
* 5301 1
= 7034 5
imp 7035 89
all 7036
imp 7037 89
+ 534 5
= 7039 5338
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 5337 7044
imp 7045 89
imp 7038 7046
imp 5345 7047
+ 6997 112
* 6764 7049
= 169 5347
imp 7051 89
all 7052
imp 7053 89
+ 5352 17
= 998 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
* 5347 1
= 7063 5
imp 7064 89
all 7065
imp 7066 89
+ 998 5
= 7068 7055
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7054 7073
imp 7074 89
imp 7067 7075
imp 7062 7076
all 7077
= 169 5924
imp 7079 89
all 7080
imp 7081 89
+ 5929 17
= 1437 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
* 5924 1
= 7091 5
imp 7092 89
all 7093
imp 7094 89
+ 1437 5
= 7096 7083
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7082 7101
imp 7102 89
imp 7095 7103
imp 7090 7104
all 7105
all 7106
= 1507 348
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 346 7112
imp 7113 89
+ 1507 5
= 7115 348
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 346 7120
imp 7121 89
imp 845 7122
imp 7114 7123
all 7124
all 7125
all 7126
spec 859 396 1310
spec 7127 259 7128
spec 7107 5 7129
spec 7078 1 7130
spec 7048 7050 7131
mp 897 7132 1310
= 7029 6832
imp 7134 89
all 7135
imp 7136 89
* 477 482
s 7138
* 7139 127
s 7140
= 7034 7141
imp 7142 89
all 7143
imp 7144 89
* 7141 5
= 7034 7146
imp 7147 89
all 7148
imp 7149 89
imp 7145 7150
= 7063 17
imp 7152 89
all 7153
imp 7154 89
= 7063 69
imp 7156 89
all 7157
imp 7158 89
imp 7155 7159
all 7160
spec 701 6761 1310
spec 7161 6764 7162
spec 7151 7049 7163
= 7 396
imp 7165 89
all 7166
imp 7167 89
* 6 482
s 7169
* 7170 1
= 7171 7141
imp 7172 89
all 7173
imp 7174 89
imp 7168 7175
spec 7176 5 1310
mp 882 7177 1310
mp 7137 7164 7178
mp 7033 7133 7179
intro 7180
intro 7181
gen 7182
gen 7183
mp 6847 7028 7184
intro 7185
mp 6850 6856 7186
intro 7187
mp 6817 1310 7188
intro 7189
gen 7190
mp 6772 6795 7191
intro 7192
dne 7193
intro 7194
intro 7195
intro 7196
gen 7197
gen 7198
gen 7199
gen 7200
mp 921 6755 7201
intro 7202
mp 346 1310 1310
intro 7204
intro 7205
mp 354 1310 7206
intro 7207
dne 7208
mp 346 1310 7209
mp 352 1310 1310
intro 7211
intro 7212
mp 354 1310 7213
intro 7214
dne 7215
= 1299 6800
imp 7217 89
all 7218
imp 7219 89
= 6995 17
imp 7221 89
all 7222
+ 482 112
+ 6188 127
= 7224 7225
imp 7226 89
all 7227
imp 7228 89
* 8 6152
+ 7230 112
= 1299 7231
spec 7227 8 1310
* 18 6183
+ 7234 127
= 3630 7235
* 5 6152
+ 7237 112
= 1 482
refl 396
law 7240
subst 7239 396 7238 1310 7241
* 17 6183
+ 7243 127
+ 7244 1
= 7245 7235
* 6183 5
= 1 7247
refl 6995
law 7249
subst 7248 6995 17 1310 7250
subst 4190 17 6995 7251 4198
+ 7244 7247
= 7253 1
* 127 259
* 1 7255
* 5 7255
+ 658 112
+ 7257 7258
+ 5 7259
+ 2122 7260
+ 7256 7261
+ 1 7262
= 1 7235
= 7235 1
+ 7257 658
+ 5 7266
+ 2122 7267
+ 7256 7268
+ 1 7269
+ 7270 112
* 259 396
* 5 7272
* 17 7272
+ 7274 4188
+ 17 7275
+ 397 7276
+ 7273 7277
+ 5 7278
+ 7279 127
= 7280 1
+ 7269 112
+ 1 7282
+ 7278 127
+ 5 7284
= 7285 8
= 7284 1
+ 7268 112
+ 7256 7288
+ 7277 127
+ 7273 7290
+ 7273 1
= 7291 7292
= 7290 1
+ 7267 112
+ 2122 7295
+ 7276 127
+ 397 7297
+ 397 1
= 7298 7299
= 7297 1
+ 7266 112
+ 5 7302
+ 7275 127
+ 17 7304
= 7305 25
+ 7275 1
+ 4188 1
+ 7274 7308
= 7307 7309
* 396 482
* 112 7311
+ 7312 5
+ 7313 1
+ 7312 8
= 7314 7315
all 7316
spec 23 7257 1310
spec 7317 658 7318
spec 7310 112 7319
refl 7303
law 7321
subst 7306 7302 7259 7320 7322
+ 7276 1
+ 17 7307
= 7324 7325
+ 112 8
= 159 7327
all 7328
spec 23 5 1310
spec 7329 7266 7330
spec 7326 112 7331
subst 7301 7303 7260 7323 7332
refl 7296
law 7334
subst 7300 7295 7260 7333 7335
+ 7277 1
+ 397 7324
= 7337 7338
* 17 482
+ 7340 5
+ 7341 1
+ 7340 8
= 7342 7343
all 7344
spec 23 2122 1310
spec 7345 7267 7346
spec 7339 112 7347
subst 7294 7296 7261 7336 7348
refl 7289
law 7350
subst 7293 7288 7261 7349 7351
+ 7278 1
+ 7273 7337
= 7353 7354
* 17 7311
+ 7356 5
+ 7357 1
+ 7356 8
= 7358 7359
all 7360
spec 23 7256 1310
spec 7361 7268 7362
spec 7355 112 7363
subst 7287 7289 7262 7352 7364
refl 7283
law 7366
subst 7286 7282 7262 7365 7367
+ 7279 1
+ 5 7353
= 7369 7370
spec 23 1 1310
spec 22 7269 7372
spec 7371 112 7373
subst 7281 7283 7263 7368 7374
+ 1 127
= 7235 7376
= 7234 1
+ 7255 259
+ 51 7379
* 13 7380
+ 5 17
+ 7272 396
+ 51 7383
* 7382 7384
= 7385 1
+ 7256 2122
+ 1 7387
+ 7388 7267
+ 7273 397
+ 5 7390
+ 7391 7276
= 7392 1
+ 7387 7267
+ 1 7394
+ 7390 7276
+ 5 7396
= 7397 8
+ 7390 1
+ 7273 7299
= 7399 7400
spec 7361 2122 7362
spec 7401 7267 7402
refl 7395
law 7404
subst 7398 7394 7269 7403 7405
+ 7391 1
+ 5 7399
= 7407 7408
spec 22 7387 7372
spec 7409 7267 7410
subst 7393 7395 7270 7406 7411
* 1 7380
* 5 7380
+ 7413 7414
* 5 7384
* 17 7384
+ 7416 7417
= 7418 1
+ 7388 7414
+ 7391 7417
= 7421 7407
= 7417 1
* 5 51
* 5 7379
+ 7424 7425
* 17 51
* 17 7383
+ 7427 7428
= 7429 1
+ 5 7425
+ 17 7428
= 7432 25
+ 7272 1
* 17 7434
+ 7274 70
= 7435 7436
* 112 8
+ 148 690
= 7438 7439
all 7440
spec 74 5 1310
spec 7441 7255 7442
spec 7437 259 7443
refl 7431
law 7445
subst 7433 7425 7266 7444 7446
+ 1 7428
= 7429 7448
refl 7426
law 7450
subst 7449 7424 5 3290 7451
subst 7430 7431 7267 7447 7452
* 17 234
+ 7427 70
= 7454 7455
spec 7441 51 7442
spec 7456 7379 7457
subst 7423 7426 7267 7453 7458
refl 7420
law 7460
subst 7422 7414 7267 7459 7461
+ 1 7417
= 7418 7463
= 7416 1
* 1 7379
+ 52 7466
* 5 7383
+ 7424 7468
= 7469 1
+ 1 7466
+ 5 7468
= 7472 8
* 5 7434
+ 7273 59
= 7474 7475
spec 74 1 1310
spec 73 7255 7477
spec 7476 259 7478
refl 7471
law 7480
subst 7473 7466 7387 7479 7481
+ 1 7468
= 7469 7483
spec 53 1 1310
refl 7467
law 7486
subst 7484 52 1 7485 7487
subst 7470 7471 7388 7482 7488
* 5 234
+ 7424 59
= 7490 7491
spec 73 51 7477
spec 7492 7379 7493
subst 7465 7467 7388 7489 7494
refl 7415
law 7496
subst 7464 7413 7388 7495 7497
subst 7419 7420 7389 7462 7498
* 7382 1
+ 59 70
= 7500 7501
spec 80 1 1310
spec 79 5 7503
spec 7502 7380 7504
subst 7386 7415 7389 7499 7505
subst 7386 7389 7270 7412 7506
* 13 6152
* 7382 6183
= 7509 7500
= 6183 1
+ 7379 51
+ 7383 51
= 7513 1
+ 51 259
+ 7255 7515
+ 7272 234
+ 51 7434
= 7517 7518
+ 7311 8
+ 7311 1
+ 5 7521
= 7520 7522
all 7523
spec 34 7255 1310
spec 7524 51 7525
spec 7519 259 7526
+ 7255 3671
+ 396 51
+ 7272 7529
= 7530 7434
+ 1 396
= 2545 7532
spec 15 259 1310
spec 7533 51 7534
refl 7528
law 7536
subst 7531 3671 7515 7535 7537
+ 7383 1
+ 7272 2545
= 7539 7540
+ 7311 5
+ 7542 1
= 7543 7520
all 7544
spec 23 7255 1310
spec 7545 259 7546
spec 7541 51 7547
subst 7514 7528 7516 7538 7548
subst 7514 7516 7380 7527 7549
s 7379
= 1 7513
+ 7379 0
s 7553
+ 7383 0
s 7555
= 7556 193
add0 7379
law 7558
refl 7554
law 7560
subst 7557 7553 7379 7559 7561
addS 7379 0
law 7563
subst 7514 7554 7551 7562 7564
refl 7512
law 7566
subst 7552 7512 7551 7565 7567
= 6183 193
= 6182 1
* 3658 259
* 7515 396
= 7572 1
+ 259 7255
spec 7533 7255 7534
+ 6898 7255
* 51 396
+ 7577 7272
+ 1 7272
= 7578 7579
spec 56 259 1310
refl 7576
law 7582
subst 7580 6898 259 7581 7583
* 7515 1
+ 55 2121
= 7585 7586
* 1887 1
+ 55 59
= 7588 7589
all 7590
spec 80 51 1310
spec 7591 127 7592
spec 7587 259 7593
subst 7573 7576 7574 7584 7594
subst 7573 7574 7379 7575 7595
= 6182 3403
= 260 1
= 1 3671
= 3671 1
+ 127 0
s 7601
= 3201 193
add0 127
law 7604
refl 7602
law 7606
subst 7603 7601 127 7605 7607
addS 127 0
law 7609
subst 7600 7602 216 7608 7610
refl 1270
law 7612
subst 7599 1270 216 7611 7613
subst 7598 1270 3658 3674 7614
refl 6151
law 7616
subst 7597 216 3658 7615 7617
subst 7570 7571 7379 7596 7618
refl 6152
law 7620
subst 7569 6151 7379 7619 7621
subst 7511 7551 7512 7568 7622
subst 7511 7512 7380 7550 7623
refl 7508
law 7625
subst 7510 6152 7380 7624 7626
= 7234 6188
spec 1891 1 1892
refl 7230
law 7630
subst 7628 8 13 7629 7631
subst 7378 7508 7381 7627 7632
subst 7378 7381 7270 7507 7633
refl 7231
law 7635
subst 7377 7230 7270 7634 7636
subst 7265 7271 7263 7375 7637
subst 7264 7231 7263 7638 7636
+ 7260 7388
+ 4188 127
+ 7274 7641
+ 17 7642
+ 7643 7391
= 7644 1
+ 2122 7259
+ 7256 7646
+ 1 7647
+ 5 7648
+ 397 7642
+ 7273 7650
+ 5 7651
+ 17 7652
= 7653 1
+ 5 7647
+ 1 7655
+ 17 7651
+ 5 7657
= 7658 8
= 7657 1
+ 5 7646
+ 7256 7661
+ 17 7650
+ 7273 7663
= 7664 7292
+ 17 7299
+ 397 25
= 7666 7667
+ 5 113
= 7327 7669
all 7670
spec 34 5 1310
spec 7671 2122 7672
spec 7668 7259 7673
refl 7662
law 7675
subst 7665 7661 7261 7674 7676
+ 17 7292
+ 7273 25
= 7678 7679
spec 7671 7256 7672
spec 7680 7646 7681
subst 7660 7662 7262 7677 7682
refl 7656
law 7684
subst 7659 7655 7262 7683 7685
spec 7671 1 7672
spec 32 7647 7687
subst 7654 7656 7263 7686 7688
+ 7259 7388
+ 5 7690
+ 7642 7391
+ 17 7692
= 7693 25
= 7692 1
+ 2122 7258
+ 7256 7696
+ 1 7697
+ 7257 7698
+ 397 7641
+ 7273 7700
+ 5 7701
+ 7274 7702
= 7703 1
+ 7257 7697
+ 1 7705
+ 7274 7701
+ 5 7707
= 7708 8
= 7707 1
+ 7257 7696
+ 7256 7711
+ 7274 7700
+ 7273 7713
= 7714 7292
+ 7274 7299
+ 7274 1
+ 397 7717
= 7716 7718
+ 7312 1
+ 5 7720
= 7315 7721
all 7722
spec 34 7257 1310
spec 7723 2122 7724
spec 7719 7258 7725
refl 7712
law 7727
subst 7715 7711 7646 7726 7728
+ 7274 7292
+ 7273 7717
= 7730 7731
spec 7723 7256 7724
spec 7732 7696 7733
subst 7710 7712 7647 7729 7734
refl 7706
law 7736
subst 7709 7705 7647 7735 7737
+ 7274 8
+ 5 7717
= 7739 7740
spec 7723 1 7724
spec 7741 7697 7742
subst 7704 7706 7648 7738 7743
+ 7258 7388
+ 7257 7745
+ 7641 7391
+ 7274 7747
= 7748 7717
= 7747 1
+ 2122 112
+ 7256 7751
+ 1 7752
+ 658 7753
+ 397 127
+ 7273 7755
+ 5 7756
+ 4188 7757
= 7758 1
+ 658 7752
+ 1 7760
+ 4188 7756
+ 5 7762
= 7763 8
= 7762 1
+ 658 7751
+ 7256 7766
+ 4188 7755
+ 7273 7768
= 7769 7292
+ 4188 7299
+ 397 7308
= 7771 7772
+ 4339 8
+ 4339 1
+ 5 7775
= 7774 7776
all 7777
spec 34 658 1310
spec 7778 2122 7779
spec 7773 112 7780
refl 7767
law 7782
subst 7770 7766 7696 7781 7783
+ 4188 7292
+ 7273 7308
= 7785 7786
spec 7778 7256 7779
spec 7787 7751 7788
subst 7765 7767 7697 7784 7789
refl 7761
law 7791
subst 7764 7760 7697 7790 7792
+ 4188 8
+ 5 7308
= 7794 7795
spec 7778 1 7779
spec 7796 7752 7797
subst 7759 7761 7698 7793 7798
+ 112 7388
+ 658 7800
+ 127 7391
+ 4188 7802
= 7803 7308
= 7802 1
+ 112 7387
+ 1 7806
+ 127 7390
+ 5 7808
= 7809 8
= 7808 1
+ 112 2122
+ 7256 7812
+ 127 397
+ 7273 7814
= 7815 7292
= 128 7376
spec 15 112 1310
spec 7817 2122 7818
refl 7813
law 7820
subst 7816 7812 7751 7819 7821
+ 127 7292
+ 7273 128
= 7823 7824
+ 259 8
+ 5 2513
= 7826 7827
all 7828
spec 34 112 1310
spec 7829 7256 7830
spec 7825 2122 7831
subst 7811 7813 7752 7822 7832
refl 7807
law 7834
subst 7810 7806 7752 7833 7835
spec 7829 1 7830
spec 3665 7387 7837
subst 7805 7807 7753 7836 7838
refl 7801
law 7840
subst 7804 7800 7753 7839 7841
+ 7641 1
+ 4188 128
= 7843 7844
+ 4339 5
+ 7846 1
= 7847 7774
all 7848
spec 23 658 1310
spec 7849 112 7850
spec 7845 7388 7851
subst 7750 7801 7754 7842 7852
subst 7750 7754 7698 7799 7853
refl 7746
law 7855
subst 7749 7745 7698 7854 7856
+ 7642 1
+ 7274 7843
= 7858 7859
spec 7317 7258 7318
spec 7860 7388 7861
subst 7695 7746 7699 7857 7862
subst 7695 7699 7648 7744 7863
refl 7691
law 7865
subst 7694 7690 7648 7864 7866
+ 7643 1
+ 17 7858
= 7868 7869
spec 7329 7259 7330
spec 7870 7388 7871
subst 7645 7691 7649 7867 7872
subst 7645 7649 7263 7689 7873
+ 7260 6995
+ 7643 7247
= 7876 7868
= 7247 1
* 7380 1
* 7384 5
= 7880 1
* 7379 1
+ 55 7882
* 7383 5
+ 377 7884
= 7885 1
+ 1 7882
+ 5 7884
= 7888 8
= 7884 1
* 7255 1
+ 7891 2121
* 7272 5
+ 7893 1973
= 7894 1
+ 7256 2121
+ 7273 1973
= 7897 7292
* 396 1
= 7899 3403
spec 66 259 1310
spec 7900 1 7901
refl 7896
law 7903
subst 7898 2121 2122 7902 7904
+ 1 1973
= 7894 7906
= 7893 1
* 127 2122
* 259 397
= 7910 1
* 3537 259
* 658 1
* 5 2121
= 7913 7914
spec 85 127 3533
spec 7915 259 7916
* 2657 259
* 3548 396
= 7919 3403
spec 2123 1 2124
refl 7918
law 7922
subst 7920 2657 3537 7921 7923
= 1 7919
* 1973 1
* 396 59
= 7926 7927
all 7928
spec 86 127 1310
spec 7929 1 7930
spec 3551 259 7931
subst 7925 7918 7909 7932 7923
subst 7911 7918 7912 7924 7933
subst 7911 7912 7256 7917 7934
* 127 2121
* 259 1973
= 7937 2121
refl 7936
law 7939
subst 7938 2121 2122 7902 7940
* 7272 1
* 259 7899
= 7942 7943
spec 7929 259 7930
spec 7944 1 7945
subst 7908 7936 7909 7941 7946
subst 7908 7909 7256 7935 7947
refl 7892
law 7949
subst 7907 7891 7256 7948 7950
subst 7895 7896 7387 7905 7951
* 7383 1
+ 7942 7899
= 7953 7954
* 7542 1
* 7311 1
+ 7957 59
= 7956 7958
all 7959
spec 80 7255 1310
spec 7960 259 7961
spec 7955 1 7962
subst 7890 7892 7387 7952 7963
refl 7887
law 7965
subst 7889 7882 7387 7964 7966
+ 1 7884
= 7885 7968
spec 56 1 1310
refl 7883
law 7971
subst 7969 55 1 7970 7972
subst 7886 7887 7388 7967 7973
* 7384 1
+ 55 7953
= 7975 7976
spec 7591 7379 7592
spec 7977 1 7978
subst 7881 7883 7388 7974 7979
= 7247 64
subst 7981 6152 7380 7624 7250
subst 7878 7879 7388 7980 7982
refl 7875
law 7984
subst 7877 6995 7388 7983 7985
+ 1 7247
= 7253 7987
= 7244 1
= 7244 7376
= 7243 1
= 7243 70
refl 7237
law 7993
subst 7992 6152 7380 7624 7994
subst 7991 7414 7267 7459 7995
refl 7238
law 7997
subst 7990 7237 7267 7996 7998
subst 7989 7295 7260 7333 7999
+ 7238 6995
refl 8001
law 8002
subst 7988 7238 7260 8000 8003
subst 7254 7875 7640 7986 8004
subst 7254 7640 7263 7874 8005
subst 7254 7263 7231 7639 8006
subst 7246 6995 17 7252 8007
subst 7236 7238 396 7242 8008
mp 7232 7233 8009
intro 8010
mp 7229 1310 8011
intro 8012
gen 8013
mp 7223 1310 8014
intro 8015
dne 8016
mp 7220 1310 8017
intro 8018
gen 8019
mp 351 7216 8020
intro 8021
dne 8022
mp 850 7210 8023
intro 8024
intro 8025
intro 8026
gen 8027
gen 8028
gen 8029
gen 8030
gen 8031
mp 860 7203 8032
intro 8033
+ 3197 17
* 612 8035
+ 112 8036
= 8037 1
* 5 112
* 1 8039
* 17 112
* 1 8041
* 112 112
* 17 8043
* 1 8044
+ 17 8041
+ 5 8046
+ 8045 8047
+ 8042 8048
+ 8040 8049
+ 64 8050
* 5 8035
+ 8052 112
* 8053 216
+ 8054 17
= 1 8055
= 8055 1
+ 8045 8046
+ 8042 8058
+ 8040 8059
+ 64 8060
+ 8061 5
* 5 17
* 5 4478
* 112 127
* 5 8065
* 127 127
* 112 8067
* 5 8068
+ 112 8065
+ 8069 8070
+ 8066 8071
+ 8064 8072
+ 8063 8073
+ 8074 17
= 8075 1
+ 8060 5
+ 64 8077
+ 8073 17
+ 8063 8079
+ 8063 1
= 8080 8081
= 8079 1
+ 8059 5
+ 8040 8084
+ 8072 17
+ 8064 8086
+ 8064 1
= 8087 8088
= 8086 1
+ 8058 5
+ 8042 8091
+ 8071 17
+ 8066 8093
+ 8066 1
= 8094 8095
= 8093 1
+ 8046 5
+ 8045 8098
+ 8070 17
+ 8069 8100
+ 8069 1
= 8101 8102
= 8100 1
+ 5 8041
+ 17 8105
+ 112 25
+ 17 113
= 8107 8108
spec 3666 5 3667
spec 8109 8041 8110
+ 8041 5
+ 17 8112
+ 8065 17
+ 112 8114
= 8115 113
+ 8065 1
+ 1 8065
= 8117 8118
spec 15 8041 1310
spec 8119 5 8120
refl 8113
law 8122
subst 8116 8112 8105 8121 8123
+ 8070 1
+ 112 8117
= 8125 8126
spec 3684 8041 3685
spec 8127 5 8128
subst 8104 8113 8106 8124 8129
subst 8104 8106 8047 8111 8130
refl 8099
law 8132
subst 8103 8098 8047 8131 8133
+ 8071 1
+ 8069 8125
= 8135 8136
* 259 259
* 127 8138
* 17 8139
+ 8140 5
+ 8141 1
+ 8140 8
= 8142 8143
all 8144
spec 23 8045 1310
spec 8145 8046 8146
spec 8137 5 8147
subst 8097 8099 8048 8134 8148
refl 8092
law 8150
subst 8096 8091 8048 8149 8151
+ 8072 1
+ 8066 8135
= 8153 8154
* 17 7255
+ 8156 5
+ 8157 1
+ 8156 8
= 8158 8159
all 8160
spec 23 8042 1310
spec 8161 8058 8162
spec 8155 5 8163
subst 8090 8092 8049 8152 8164
refl 8085
law 8166
subst 8089 8084 8049 8165 8167
+ 8073 1
+ 8064 8153
= 8169 8170
* 17 1033
+ 8172 5
+ 8173 1
+ 8172 8
= 8174 8175
all 8176
spec 23 8040 1310
spec 8177 8059 8178
spec 8171 5 8179
subst 8083 8085 8050 8168 8180
refl 8078
law 8182
subst 8082 8077 8050 8181 8183
+ 8074 1
+ 8063 8169
= 8185 8186
+ 8112 1
+ 8041 8
= 8188 8189
all 8190
spec 23 64 1310
spec 8191 8060 8192
spec 8187 5 8193
subst 8076 8078 8051 8184 8194
= 8055 42
= 8054 1
+ 8042 17
+ 64 8198
* 8199 3604
+ 8066 112
+ 8063 8201
* 8202 3658
= 8203 1
+ 64 8040
+ 8205 8059
+ 8063 8064
+ 8207 1
+ 8063 8088
= 8208 8209
spec 8191 8040 8192
spec 8210 8059 8211
* 64 3604
* 8198 3604
+ 8213 8214
* 8063 3658
* 8201 3658
+ 8216 8217
= 8218 1
+ 8205 8214
+ 8207 8217
= 8221 8208
= 8217 1
+ 8042 8045
+ 8224 8046
+ 8066 8069
+ 8226 1
+ 8066 8102
= 8227 8228
spec 8161 8045 8162
spec 8229 8046 8230
* 8042 3604
* 17 3604
+ 8232 8233
* 8066 3658
* 112 3658
+ 8235 8236
= 8237 1
+ 8224 8233
+ 8226 8236
= 8240 8227
= 8236 1
+ 7427 8041
* 112 51
+ 8244 8065
= 8245 8118
spec 53 17 1310
refl 8243
law 8248
subst 8246 7427 17 8247 8249
* 112 234
+ 8244 690
= 8251 8252
* 127 8
+ 1961 2657
= 8254 8255
all 8256
spec 74 17 1310
spec 8257 51 8258
spec 8253 112 8259
subst 8242 8243 8046 8250 8260
refl 8239
law 8262
subst 8241 8233 8046 8261 8263
+ 1 8236
= 8237 8265
= 8235 1
* 8042 51
* 8042 112
+ 8268 8269
* 8066 51
* 8066 127
+ 8271 8272
= 8273 1
+ 8042 8269
+ 8066 8272
= 8276 8095
= 8272 1
* 8041 112
* 1 8279
* 8065 127
* 5 8281
= 8282 59
* 8065 1
* 112 2657
= 8284 8285
all 3547
spec 86 17 1310
spec 8287 112 8288
spec 8286 112 8289
refl 8280
law 8291
subst 8283 8279 8044 8290 8292
* 8066 1
* 5 8284
= 8294 8295
spec 85 8041 3533
spec 8296 112 8297
subst 8278 8280 8045 8293 8298
refl 8275
law 8300
subst 8277 8269 8045 8299 8301
+ 1 8272
= 8273 8303
spec 53 8042 1310
refl 8270
law 8306
subst 8304 8268 8042 8305 8307
subst 8274 8275 8224 8302 8308
* 8066 234
+ 8271 8294
= 8310 8311
* 8156 8
* 8156 5
* 8156 1
+ 8314 8315
= 8313 8316
all 8317
spec 74 8042 1310
spec 8318 51 8319
spec 8312 112 8320
subst 8267 8270 8224 8309 8321
refl 8234
law 8323
subst 8266 8232 8224 8322 8324
subst 8238 8239 8225 8264 8325
* 8201 1
+ 8294 690
= 8327 8328
* 8157 1
+ 8315 59
= 8330 8331
all 8332
spec 80 8042 1310
spec 8333 17 8334
spec 8329 3604 8335
subst 8223 8234 8225 8326 8336
subst 8223 8225 8059 8231 8337
refl 8220
law 8339
subst 8222 8214 8059 8338 8340
+ 1 8217
= 8218 8342
= 8216 1
* 64 51
* 64 112
+ 8345 8346
* 8063 51
* 8063 127
+ 8348 8349
= 8350 1
+ 64 8346
+ 8063 8349
= 8353 8081
* 8063 1
* 5 70
= 8355 8356
spec 85 5 3533
spec 8357 112 8358
refl 8352
law 8360
subst 8354 8346 8040 8359 8361
+ 1 8349
= 8350 8363
spec 53 64 1310
refl 8347
law 8366
subst 8364 8345 64 8365 8367
subst 8351 8352 8205 8362 8368
* 8063 234
+ 8348 8355
= 8370 8371
* 8041 8
* 8041 5
* 8041 1
+ 8374 8375
= 8373 8376
all 8377
spec 74 64 1310
spec 8378 51 8379
spec 8372 112 8380
subst 8344 8347 8205 8369 8381
refl 8215
law 8383
subst 8343 8213 8205 8382 8384
subst 8219 8220 8206 8341 8385
* 8202 1
+ 8355 8327
= 8387 8388
* 8112 1
+ 8375 59
= 8390 8391
all 8392
spec 80 64 1310
spec 8393 8198 8394
spec 8389 3604 8395
subst 8204 8215 8206 8386 8396
subst 8204 8206 8061 8212 8397
* 8199 280
* 8202 216
= 8400 8387
= 216 1
spec 7817 51 7818
= 1 1270
= 1270 1
= 7602 193
add0 112
law 8407
refl 3637
law 8409
subst 8406 3322 112 8408 8410
addS 112 0
law 8412
subst 8405 3637 280 8411 8413
refl 3634
law 8415
subst 8404 3634 280 8414 8416
subst 8402 3634 3604 8403 8417
refl 8399
law 8419
subst 8401 280 3604 8418 8420
* 1 216
= 8054 8422
= 8053 1
+ 64 8042
+ 8425 17
+ 8063 8066
+ 8427 1
+ 8063 8095
= 8428 8429
spec 8191 8042 8192
spec 8430 17 8431
= 8053 3630
= 8052 1
* 1 8105
* 5 25
+ 8063 59
= 8436 8437
spec 73 5 7477
spec 8438 8041 8439
= 8052 59
= 8035 1
= 8035 42
spec 3538 17 3539
refl 829
law 8445
subst 8443 739 8041 8444 8446
subst 8442 8112 8105 8121 8447
refl 832
law 8449
subst 8441 829 8105 8448 8450
subst 8434 8435 8425 8440 8451
refl 833
law 8453
subst 8433 832 8425 8452 8454
subst 8424 8426 8199 8432 8455
refl 834
law 8457
subst 8423 833 8199 8456 8458
subst 8197 8399 8200 8421 8459
subst 8197 8200 8061 8398 8460
refl 835
law 8462
subst 8196 834 8061 8461 8463
subst 8057 8062 8051 8195 8464
subst 8056 835 8051 8465 8463
+ 8045 8105
+ 8042 8467
+ 8040 8468
+ 64 8469
+ 17 8470
+ 17 8065
+ 8069 8472
+ 8066 8473
+ 8064 8474
+ 8063 8475
+ 112 8476
= 8477 1
+ 17 8469
+ 64 8479
+ 112 8475
+ 8063 8481
= 8482 8081
= 8481 1
+ 17 8468
+ 8040 8485
+ 112 8474
+ 8064 8487
= 8488 8088
= 8487 1
+ 17 8467
+ 8042 8491
+ 112 8473
+ 8066 8493
= 8494 8095
= 8493 1
+ 8045 8106
+ 112 8472
+ 8069 8498
= 8499 8102
refl 8497
law 8501
subst 8500 8106 8047 8111 8502
+ 112 8102
+ 8069 113
= 8504 8505
spec 3666 8045 3667
spec 8506 8105 8507
subst 8496 8497 8048 8503 8508
refl 8492
law 8510
subst 8495 8491 8048 8509 8511
+ 112 8095
+ 8066 113
= 8513 8514
spec 3666 8042 3667
spec 8515 8467 8516
subst 8490 8492 8049 8512 8517
refl 8486
law 8519
subst 8489 8485 8049 8518 8520
+ 112 8088
+ 8064 113
= 8522 8523
spec 3666 8040 3667
spec 8524 8468 8525
subst 8484 8486 8050 8521 8526
refl 8480
law 8528
subst 8483 8479 8050 8527 8529
+ 112 8081
+ 8063 113
= 8531 8532
spec 3666 64 3667
spec 8533 8469 8534
subst 8478 8480 8051 8530 8535
= 8037 113
= 8036 1
+ 1 581
+ 51 8539
* 8540 8105
+ 5 1852
+ 51 8542
* 8543 8472
= 8544 1
+ 8040 8224
+ 64 8546
+ 8105 8547
+ 8064 8226
+ 8063 8549
+ 8472 8550
= 8551 1
+ 8045 8041
+ 8042 8553
+ 8040 8554
+ 64 8555
+ 5 8556
+ 8069 8065
+ 8066 8558
+ 8064 8559
+ 8063 8560
+ 17 8561
= 8562 1
+ 5 8555
+ 64 8564
+ 17 8560
+ 8063 8566
= 8567 8081
= 8566 1
+ 5 8554
+ 8040 8570
+ 17 8559
+ 8064 8572
= 8573 8088
= 8572 1
+ 5 8553
+ 8042 8576
+ 17 8558
+ 8066 8578
= 8579 8095
+ 17 8102
+ 8069 25
= 8581 8582
spec 7671 8045 7672
spec 8583 8041 8584
refl 8577
law 8586
subst 8580 8576 8467 8585 8587
+ 17 8095
+ 8066 25
= 8589 8590
spec 7671 8042 7672
spec 8591 8553 8592
subst 8575 8577 8468 8588 8593
refl 8571
law 8595
subst 8574 8570 8468 8594 8596
+ 17 8088
+ 8064 25
= 8598 8599
spec 7671 8040 7672
spec 8600 8554 8601
subst 8569 8571 8469 8597 8602
refl 8565
law 8604
subst 8568 8564 8469 8603 8605
+ 17 8081
+ 8063 25
= 8607 8608
spec 7671 64 7672
spec 8609 8555 8610
subst 8563 8565 8470 8606 8611
+ 8041 8547
+ 5 8613
+ 8065 8550
+ 17 8615
= 8616 25
= 8615 1
+ 8041 8546
+ 64 8619
+ 8065 8549
+ 8063 8621
= 8622 8081
= 8621 1
+ 8041 8224
+ 8040 8625
+ 8065 8226
+ 8064 8627
= 8628 8088
= 8627 1
+ 8041 8045
+ 8042 8631
+ 8065 8069
+ 8066 8633
= 8634 8095
spec 8119 8045 8120
refl 8632
law 8637
subst 8635 8631 8553 8636 8638
+ 8065 8095
+ 8066 8117
= 8640 8641
+ 7255 8
+ 7255 1
+ 5 8644
= 8643 8645
all 8646
spec 34 8041 1310
spec 8647 8042 8648
spec 8642 8045 8649
subst 8630 8632 8554 8639 8650
refl 8626
law 8652
subst 8629 8625 8554 8651 8653
+ 8065 8088
+ 8064 8117
= 8655 8656
spec 8647 8040 8648
spec 8657 8224 8658
subst 8624 8626 8555 8654 8659
refl 8620
law 8661
subst 8623 8619 8555 8660 8662
+ 8065 8081
+ 8063 8117
= 8664 8665
spec 8647 64 8648
spec 8666 8546 8667
subst 8618 8620 8556 8663 8668
refl 8614
law 8670
subst 8617 8613 8556 8669 8671
+ 8472 1
+ 17 8117
= 8673 8674
spec 7329 8041 7330
spec 8675 8547 8676
subst 8552 8614 8557 8672 8677
subst 8552 8557 8470 8612 8678
* 51 8105
* 8539 8105
+ 8680 8681
* 51 8472
* 8542 8472
+ 8683 8684
= 8685 1
+ 8105 8681
+ 8472 8684
= 8688 8673
= 8684 1
+ 8040 8045
+ 8425 8691
+ 8064 8069
+ 8427 8693
= 8694 1
+ 8042 8691
+ 64 8696
+ 8066 8693
+ 8063 8698
= 8699 8081
+ 8066 8088
+ 8064 8095
= 8701 8702
+ 8156 1
+ 5 8704
= 8159 8705
all 8706
spec 34 8042 1310
spec 8707 8040 8708
spec 8703 8045 8709
refl 8697
law 8711
subst 8700 8696 8546 8710 8712
spec 8430 8691 8431
subst 8695 8697 8547 8713 8714
* 581 8105
+ 8435 8716
* 5 8472
* 1852 8472
+ 8718 8719
= 8720 1
+ 8425 8716
+ 8427 8719
= 8723 8428
= 8719 1
* 581 5
* 581 8041
+ 8726 8727
* 1852 17
* 1852 8065
+ 8729 8730
= 8731 1
+ 8040 8727
+ 8064 8730
= 8734 8088
= 8730 1
* 112 8041
* 1 8737
* 127 8065
* 5 8739
= 8740 59
= 8739 1
* 739 112
* 3197 127
= 8744 3537
refl 8743
law 8746
subst 8745 739 8041 8444 8747
= 1 8744
* 3197 1
* 127 690
= 8750 8751
spec 3552 17 3553
spec 8752 112 8753
subst 8749 8743 8737 8754 8747
subst 8742 8743 8279 8748 8755
subst 8742 8279 8044 8290 8756
refl 8738
law 8758
subst 8741 8737 8044 8757 8759
spec 3532 8041 3534
subst 8736 8738 8045 8760 8761
refl 8733
law 8763
subst 8735 8727 8045 8762 8764
+ 1 8730
= 8731 8766
= 8729 1
* 1 148
* 5 146
= 8770 59
spec 3538 5 3539
refl 8769
law 8773
subst 8771 148 8039 8772 8774
spec 3532 5 3534
subst 8768 8769 8040 8775 8776
refl 8728
law 8778
subst 8767 8726 8040 8777 8779
subst 8732 8733 8691 8765 8780
* 1852 25
+ 8729 3530
= 8782 8783
* 1827 8
* 1827 5
* 1827 1
+ 8786 8787
= 8785 8788
all 8789
spec 74 581 1310
spec 8790 5 8791
spec 8784 8041 8792
subst 8725 8728 8691 8781 8793
refl 8722
law 8795
subst 8724 8716 8691 8794 8796
+ 1 8719
= 8720 8798
refl 8717
law 8800
subst 8799 8435 8425 8440 8801
subst 8721 8722 8692 8797 8802
* 8542 1
+ 59 3530
= 8804 8805
spec 79 581 7503
spec 8806 8105 8807
subst 8690 8717 8692 8803 8808
subst 8690 8692 8547 8715 8809
refl 8687
law 8811
subst 8689 8681 8547 8810 8812
+ 1 8684
= 8685 8814
= 8683 1
* 51 8041
+ 377 8817
* 51 8065
+ 1856 8819
= 8820 1
+ 5 8817
+ 17 8819
= 8823 25
spec 56 8041 1310
refl 8822
law 8826
subst 8824 8817 8041 8825 8827
+ 1 8819
= 8820 8829
refl 8818
law 8831
subst 8830 377 5 1914 8832
subst 8821 8822 8105 8828 8833
* 51 25
+ 1856 55
= 8835 8836
* 51 8
+ 377 55
= 8838 8839
all 8840
spec 74 51 1310
spec 8841 5 8842
spec 8837 8041 8843
subst 8816 8818 8105 8834 8844
refl 8682
law 8846
subst 8815 8680 8105 8845 8847
subst 8686 8687 8548 8813 8848
* 8543 1
+ 55 8804
= 8850 8851
spec 7591 8539 7592
spec 8852 8105 8853
subst 8545 8682 8548 8849 8854
subst 8545 8548 8470 8679 8855
* 8540 829
* 8543 8035
= 8858 8850
refl 8857
law 8860
subst 8859 829 8105 8448 8861
* 1 8035
= 8036 8863
= 612 1
+ 8539 51
+ 8542 51
= 8867 1
+ 51 581
+ 1 8869
+ 5 234
+ 51 8
= 8871 8872
spec 34 1 1310
spec 33 51 8874
spec 8873 581 8875
+ 581 51
+ 1 8877
+ 1852 51
+ 5 8879
= 8880 8
+ 1852 1
+ 1 1852
= 8882 8883
spec 15 581 1310
spec 8884 51 8885
refl 8878
law 8887
subst 8881 8877 8869 8886 8888
+ 8542 1
+ 5 8882
= 8890 8891
spec 22 581 7372
spec 8892 51 8893
subst 8868 8878 8870 8889 8894
subst 8868 8870 8540 8876 8895
s 8539
= 1 8867
+ 8539 0
s 8899
+ 8542 0
s 8901
= 8902 193
add0 8539
law 8904
refl 8900
law 8906
subst 8903 8899 8539 8905 8907
addS 8539 0
law 8909
subst 8868 8900 8897 8908 8910
refl 8866
law 8912
subst 8898 8866 8897 8911 8913
= 612 193
= 265 1
* 3604 1
* 3658 5
= 8918 1
+ 55 690
+ 377 1961
= 8921 1
+ 1 690
+ 5 1961
= 8924 8
refl 8923
law 8926
subst 8925 690 581 3540 8927
+ 1 1961
= 8921 8929
refl 8920
law 8931
subst 8930 55 1 7970 8932
subst 8922 8923 8539 8928 8933
* 3658 1
+ 55 2657
= 8935 8936
spec 7591 112 7592
spec 8937 1 8938
subst 8919 8920 8539 8934 8939
= 265 64
refl 285
law 8942
subst 8941 280 3604 8418 8943
subst 8916 8917 8539 8940 8944
refl 828
law 8946
subst 8915 285 8539 8945 8947
subst 8865 8897 8866 8914 8948
subst 8865 8866 8540 8896 8949
refl 830
law 8951
subst 8864 828 8540 8950 8952
subst 8538 8857 8541 8862 8953
subst 8538 8541 8470 8856 8954
refl 831
law 8956
subst 8537 830 8470 8955 8957
subst 8038 8471 8051 8536 8958
subst 8038 8051 835 8466 8959
gen 8960
gen 8961
gen 8962
gen 8963
mp 840 8034 8964
intro 8965
imp 809 6768
all 8967
imp 8968 89
all 8969
imp 8970 89
imp 204 8971
all 8972
spec 8972 1 1310
spec 92 1 1310
mp 92 8974 8975
intro 8976
imp 297 6768
all 8978
imp 8979 89
all 8980
imp 8981 89
imp 255 8982
imp 8972 8983
all 8984
= 7 0
imp 8986 89
all 8987
imp 8988 89
imp 8989 818
all 8990
imp 8991 89
all 8992
imp 8993 89
imp 97 8994
ind 8972
* 6 112
s 8997
* 8998 1
* 313 0
s 9000
= 8999 9001
imp 9002 89
all 9003
imp 9004 89
imp 8989 9005
all 9006
spec 8992 0 1310
spec 181 1 1310
imp 97 186
imp 395 9010
= 420 17
imp 9012 89
all 9013
imp 9014 89
imp 108 1265
imp 9015 9016
all 9017
spec 125 193 1310
spec 9018 0 9019
spec 9011 1 9020
mp 8989 9021 1310
spec 97 1 1310
mp 97 9022 9023
mp 180 9009 9024
intro 9025
dne 9026
intro 9027
gen 9028
mp 9007 9008 9029
intro 9030
intro 9031
mp 8995 8996 9032
spec 6702 5 6703
mp 102 9034 6705
mp 255 9035 1310
mp 204 1310 9036
= 7 216
imp 9038 89
all 9039
imp 9040 89
* 6183 17
s 9042
= 6778 9043
imp 9044 89
all 9045
imp 9046 89
imp 9041 9047
all 9048
imp 9049 89
all 9050
imp 9051 89
* 770 5
= 9053 6996
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
= 113 112
imp 9060 89
all 9061
imp 9062 89
* 884 5
= 9064 7008
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 6759 9071
imp 6934 9072
imp 6181 9073
imp 1235 9074
imp 5745 6227
imp 596 9076
all 9077
* 961 5
s 7034
= 9079 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 255 9087
imp 6308 9088
imp 9078 9089
imp 2171 9090
all 9091
= 59 534
imp 9093 89
all 9094
imp 9095 89
imp 754 9096
imp 596 9097
all 9098
* 993 5
* 5446 1
s 9101
= 9100 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 255 9109
imp 765 9110
imp 9099 9111
imp 2235 9112
all 9113
all 9114
spec 786 112 1310
spec 9115 17 9116
spec 9092 17 9117
spec 9075 5 9118
mp 750 9119 1310
mp 761 9120 1310
spec 92 17 1310
mp 9063 9121 9122
mp 1015 9123 1310
= 7 260
imp 9125 89
all 9126
imp 9127 89
* 7139 17
s 9129
= 7171 9130
imp 9131 89
all 9132
imp 9133 89
imp 9128 9134
all 9135
imp 9136 89
all 9137
imp 9138 89
= 7 477
imp 9140 89
all 9141
imp 9142 89
* 6452 1
* 6483 17
s 9145
= 9144 9146
imp 9147 89
all 9148
imp 9149 89
imp 9143 9150
all 9151
imp 9152 89
all 9153
imp 9154 89
* 127 9130
+ 9156 17
* 7139 9157
s 9158
= 7171 9159
imp 9160 89
all 9161
imp 9162 89
imp 9128 9163
all 9164
* 17 6996
+ 9166 1
spec 9153 9167 1310
* 993 1
= 9169 5
imp 9170 89
all 9171
imp 9172 89
s 7247
* 6832 9174
* 112 9174
+ 9176 5
* 6183 9177
s 9178
= 1 9159
* 7139 1
s 9181
* 127 9182
+ 9183 1
* 7139 9184
s 9185
* 7141 9182
= 9186 9187
* 6483 1
s 9189
* 5 9190
+ 9191 1
* 6483 9192
s 9193
* 6483 5
s 9195
* 9196 9190
= 9194 9197
all 9198
spec 797 6183 1310
spec 9199 112 9200
spec 9188 5 9201
refl 9179
law 9203
subst 9180 9179 9175 9202 9204
= 1 127
imp 9206 89
* 7141 9130
= 7171 9208
imp 9209 89
all 9210
imp 9211 89
* 6483 259
s 9213
= 9169 9214
imp 9215 89
all 9216
imp 9217 89
* 9214 5
= 9169 9219
imp 9220 89
all 9221
imp 9222 89
imp 9218 9223
= 7091 17
imp 9225 89
all 9226
imp 9227 89
= 7091 69
imp 9229 89
all 9230
imp 9231 89
imp 9228 9232
all 9233
* 193 396
s 9235
spec 701 9236 1310
spec 9234 6832 9237
spec 9224 9174 9238
= 7 259
imp 9240 89
all 9241
imp 9242 89
= 9144 9214
imp 9244 89
all 9245
imp 9246 89
imp 7168 9247
spec 9248 1 1310
spec 210 1 1310
spec 209 127 9250
spec 704 1 1310
spec 703 127 9252
mp 9128 9253 1310
mp 5596 9251 9254
mp 9207 9255 1310
mp 9243 9249 9256
mp 7175 9239 9257
mp 9212 1310 9258
intro 9259
* 6483 112
s 9261
* 9214 9262
= 9144 9263
imp 9264 89
all 9265
imp 9266 89
subst 2618 1 127 1310 2620
* 477 534
s 9269
* 9270 1
= 9271 5
imp 9272 89
all 9273
imp 9274 89
* 9174 6832
= 1 9208
* 7141 1
* 1 7141
= 9278 9279
spec 66 6832 1310
spec 9280 9174 9281
refl 9175
law 9283
subst 9277 9175 9276 9282 9284
* 5416 1
= 9286 9130
imp 9287 89
all 9288
imp 9289 89
= 9271 9262
imp 9291 89
all 9292
imp 9293 89
* 9262 5
= 9271 9295
imp 9296 89
all 9297
imp 9298 89
imp 9294 9299
* 1383 998
s 9301
* 9302 1
= 9303 17
imp 9304 89
all 9305
imp 9306 89
= 9303 69
imp 9308 89
all 9309
imp 9310 89
imp 9307 9311
all 9312
spec 701 5387 1310
spec 9313 9174 9314
spec 9300 6832 9315
* 5387 17
= 9317 9174
spec 9288 17 1310
mp 9318 9319 1310
intro 9320
mp 9290 9316 9321
subst 9275 9276 9175 9285 9322
subst 9267 127 1 9268 9323
mp 9212 1310 9324
intro 9325
mp 9207 9260 9326
intro 9327
dne 9328
subst 9173 9175 9179 9205 9329
intro 9330
gen 9331
mp 9165 9168 9332
intro 9333
mp 9155 1310 9334
intro 9335
gen 9336
mp 9056 1310 9337
intro 9338
dne 9339
mp 9139 1310 9340
intro 9341
gen 9342
mp 9059 9124 9343
intro 9344
dne 9345
mp 9052 1310 9346
intro 9347
gen 9348
mp 8970 9037 9349
intro 9350
dne 9351
intro 9352
intro 9353
gen 9354
mp 8985 9033 9355
mp 8973 8977 9356
intro 9357
intro 9358
gen 9359
gen 9360
mp 827 8966 9361
intro 9362
s 148
* 17 9364
+ 9365 5
* 112 9366
s 9367
= 9368 1
* 17 17
* 5 9370
* 1 9371
+ 4310 8063
+ 9372 9373
+ 51 9374
s 739
* 9376 9364
= 1 9377
= 9377 1
+ 51 8063
+ 51 4310
* 9380 9381
+ 51 8041
+ 51 8039
* 9383 9384
= 9385 1
+ 9372 8063
+ 9381 9387
* 5 8044
+ 9389 8041
+ 9384 9390
= 9391 1
+ 4310 9387
+ 51 9393
+ 8039 9390
+ 51 9395
= 9396 234
+ 9389 1
+ 8039 9398
+ 8039 1
+ 9389 9400
= 9399 9401
+ 4478 8
+ 4478 1
+ 5 9404
= 9403 9405
all 9406
spec 34 4310 1310
spec 9407 9372 9408
spec 9402 8063 9409
refl 9394
law 9411
subst 9397 9393 9374 9410 9412
+ 9384 1
+ 51 9400
= 9414 9415
+ 1887 1
= 9417 8872
all 9418
spec 23 51 1310
spec 9419 4310 9420
spec 9416 9387 9421
subst 9392 9394 9375 9413 9422
* 51 9381
* 8063 9381
+ 9424 9425
* 51 9384
* 8041 9384
+ 9427 9428
= 9429 1
+ 9381 9425
+ 9384 9428
= 9432 9414
= 9428 1
+ 8063 9372
+ 8041 1
+ 1 8041
= 9436 9437
spec 15 8063 1310
spec 9438 9372 9439
* 8063 4310
+ 8348 9441
* 8041 51
* 8041 8039
+ 9443 9444
= 9445 1
+ 8063 9441
+ 8041 9444
= 9448 9436
= 9444 1
* 1 9370
* 5 9451
* 5 8043
* 17 9453
= 9454 1
* 64 9370
spec 8357 9370 8358
* 59 9370
* 69 8043
* 1 8043
= 9459 9460
= 70 4310
spec 66 5 1310
spec 9462 1 9463
refl 9458
law 9465
subst 9461 59 64 9464 9466
= 1 9459
* 148 1
* 112 59
= 9469 9470
all 9471
spec 86 5 1310
spec 9472 1 9473
spec 84 9370 9474
subst 9468 9458 9452 9475 9466
subst 9455 9458 9456 9467 9476
subst 9455 9456 9372 9457 9477
* 17 4310
* 5 9479
* 112 8039
* 17 9481
= 9482 70
= 9481 1
* 4310 17
* 8039 1
* 5 690
= 9486 9487
spec 85 17 3533
spec 9488 17 9489
* 70 17
* 148 112
= 9492 581
= 690 581
spec 66 17 1310
spec 9494 1 9495
refl 9491
law 9497
subst 9493 70 4310 9496 9498
= 1 9492
spec 8287 1 8288
spec 9471 17 9501
subst 9500 9491 9479 9502 9498
subst 9484 9491 9485 9499 9503
subst 9484 9485 9451 9490 9504
refl 9480
law 9506
subst 9483 9479 9451 9505 9507
* 17 690
= 8375 9509
spec 9472 17 9473
spec 9510 4310 9511
subst 9450 9480 9452 9508 9512
subst 9450 9452 9372 9478 9513
refl 9447
law 9515
subst 9449 9441 9372 9514 9516
+ 1 9444
= 9445 9518
spec 53 8063 1310
refl 9442
law 9521
subst 9519 8348 8063 9520 9522
subst 9446 9447 9435 9517 9523
* 8041 234
+ 9443 8375
= 9525 9526
* 8065 8
* 8065 5
+ 9529 8284
= 9528 9530
all 9531
spec 74 8063 1310
spec 9532 51 9533
spec 9527 4310 9534
subst 9434 9442 9435 9524 9535
subst 9434 9435 9387 9440 9536
refl 9431
law 9538
subst 9433 9425 9387 9537 9539
+ 1 9428
= 9429 9541
= 9427 1
* 51 51
* 51 4310
+ 9544 9545
* 51 8039
+ 9544 9547
= 9548 1
+ 51 9545
+ 51 9547
= 9551 234
spec 56 4310 1310
refl 9550
law 9554
subst 9552 9545 4310 9553 9555
+ 1 9547
= 9548 9557
spec 56 51 1310
refl 9546
law 9560
subst 9558 9544 51 9559 9561
subst 9549 9550 9381 9556 9562
* 51 234
+ 9544 55
= 9564 9565
spec 8841 51 8842
spec 9566 4310 9567
subst 9543 9546 9381 9563 9568
refl 9426
law 9570
subst 9542 9424 9381 9569 9571
subst 9430 9431 9388 9540 9572
* 9383 1
+ 55 8375
= 9574 9575
spec 7591 8063 7592
spec 9576 9381 9577
subst 9386 9426 9388 9573 9578
subst 9386 9388 9375 9423 9579
* 9380 788
* 9383 9364
= 9582 9574
= 9364 1
+ 4310 51
+ 1 8039
= 9400 9586
spec 15 4310 1310
spec 9587 51 9588
s 4310
+ 8039 51
= 1 9591
= 9591 1
+ 4310 0
s 9594
+ 8039 0
s 9596
= 9597 193
add0 4310
law 9599
refl 9595
law 9601
subst 9598 9594 4310 9600 9602
addS 4310 0
law 9604
subst 9593 9595 9590 9603 9605
refl 9585
law 9607
subst 9592 9585 9590 9606 9608
= 9364 193
refl 788
law 9611
subst 9610 70 4310 9496 9612
subst 9584 9590 9585 9609 9613
subst 9584 9585 9381 9589 9614
refl 9581
law 9616
subst 9583 788 9381 9615 9617
* 1 9364
= 9377 9619
= 9376 1
+ 8063 51
spec 9438 51 9439
s 8063
+ 8041 51
= 1 9625
= 9625 1
+ 8063 0
s 9628
+ 8041 0
s 9630
= 9631 193
add0 8063
law 9633
refl 9629
law 9635
subst 9632 9628 8063 9634 9636
addS 8063 0
law 9638
subst 9627 9629 9624 9637 9639
refl 9622
law 9641
subst 9626 9622 9624 9640 9642
= 9376 193
spec 9494 5 9495
refl 793
law 9646
subst 9644 69 8063 9645 9647
subst 9621 9624 9622 9643 9648
subst 9621 9622 9380 9623 9649
refl 794
law 9651
subst 9620 793 9380 9650 9652
subst 9379 9581 9382 9618 9653
subst 9379 9382 9375 9580 9654
subst 9378 794 9375 9655 9652
+ 9374 51
+ 8039 8041
+ 9389 9658
+ 9659 51
= 9660 1
+ 51 9373
+ 9372 9662
+ 9389 234
+ 51 9398
= 9664 9665
* 17 8068
+ 9667 8
+ 9667 1
+ 5 9669
= 9668 9670
all 9671
spec 34 9372 1310
spec 9672 51 9673
spec 9666 9373 9674
+ 9373 51
+ 9372 9676
+ 9658 51
+ 9389 9678
= 9679 9398
= 9678 1
+ 4310 9380
+ 8039 234
= 9683 9415
spec 9407 51 9408
spec 9684 8063 9685
+ 4310 9622
+ 8039 9625
= 9688 9400
refl 9687
law 9690
subst 9689 9622 9380 9623 9691
+ 9658 1
+ 8039 9436
= 9693 9694
+ 4478 5
+ 9696 1
= 9697 9403
all 9698
spec 23 4310 1310
spec 9699 8063 9700
spec 9695 51 9701
subst 9681 9687 9682 9692 9702
subst 9681 9682 9662 9686 9703
refl 9677
law 9705
subst 9680 9676 9662 9704 9706
+ 9659 1
+ 9389 9693
= 9708 9709
+ 9667 5
+ 9711 1
= 9712 9668
all 9713
spec 23 9372 1310
spec 9714 9373 9715
spec 9710 51 9716
subst 9661 9677 9663 9707 9717
subst 9661 9663 9375 9675 9718
s 9374
= 1 9660
+ 9374 0
s 9722
+ 9659 0
s 9724
= 9725 193
add0 9374
law 9727
refl 9723
law 9729
subst 9726 9722 9374 9728 9730
addS 9374 0
law 9732
subst 9661 9723 9720 9731 9733
refl 9657
law 9735
subst 9721 9657 9720 9734 9736
= 9368 193
= 9367 1
* 1 8063
+ 9740 5
+ 1 9741
* 17 9742
* 5 8041
+ 9744 17
+ 5 9745
* 112 9746
= 9747 1
* 17 9741
+ 70 9749
* 112 9745
+ 148 9751
= 9752 1
+ 4310 9749
+ 8039 9751
= 9755 9400
= 9751 1
* 17 9740
+ 9758 69
* 112 9744
+ 9760 739
= 9761 1
+ 9372 69
+ 9389 739
= 9764 9398
refl 9763
law 9766
subst 9765 69 8063 9645 9767
+ 1 739
= 9761 9769
= 9760 1
* 17 8063
* 1 9772
* 5 8737
= 9774 59
= 8737 1
* 8063 17
spec 9510 17 9511
* 69 17
= 8743 581
refl 9779
law 9781
subst 9780 69 8063 9645 9782
= 1 8743
* 739 1
* 112 70
= 9785 9786
spec 8287 5 8288
spec 9787 17 9788
subst 9784 9779 9772 9789 9782
subst 9776 9779 9777 9783 9790
subst 9776 9777 9371 9778 9791
refl 9773
law 9793
subst 9775 9772 9371 9792 9794
* 4310 8063
spec 9488 8063 9489
* 70 8063
* 148 8041
= 9799 8042
refl 9798
law 9801
subst 9800 70 4310 9496 9802
= 1 9799
spec 9471 8063 9501
subst 9804 9798 9758 9805 9802
subst 9771 9798 9796 9803 9806
subst 9771 9796 9773 9797 9807
subst 9771 9773 9372 9795 9808
refl 9759
law 9810
subst 9770 9758 9372 9809 9811
subst 9762 9763 9387 9768 9812
+ 9744 1
* 112 9814
+ 9760 690
= 9815 9816
spec 8257 9740 8258
spec 9817 5 9818
subst 9757 9759 9387 9813 9819
refl 9754
law 9821
subst 9756 9749 9387 9820 9822
+ 1 9751
= 9752 9824
refl 9750
law 9826
subst 9825 70 4310 9496 9827
subst 9753 9754 9393 9823 9828
spec 8257 1 8258
spec 7440 9741 9830
subst 9748 9750 9393 9829 9831
subst 9748 9393 9374 9410 9832
= 9367 690
= 9366 1
+ 9741 1
+ 9745 5
= 9837 1
+ 9740 13
+ 9744 8
+ 5 9814
= 9840 9841
* 17 8065
+ 9843 8
+ 9843 1
+ 5 9845
= 9844 9846
all 9847
spec 34 9740 1310
spec 9848 1 9849
spec 9842 5 9850
+ 9740 8
+ 9744 18
= 9853 9814
refl 9852
law 9855
subst 9854 8 13 7629 9856
+ 9745 1
+ 9744 25
= 9858 9859
+ 9843 5
+ 9861 1
= 9862 9844
all 9863
spec 23 9740 1310
spec 9864 5 9865
spec 9860 1 9866
subst 9838 9852 9839 9857 9867
subst 9838 9839 9742 9851 9868
= 9366 13
= 9365 1
* 5 9381
* 17 9384
= 9873 1
+ 5 9740
spec 1891 9740 1892
* 5 4310
+ 7424 9877
* 17 8039
+ 7427 9879
= 9880 1
+ 5 9877
+ 17 9879
= 9883 25
= 9879 1
* 64 17
spec 8357 17 8358
* 59 17
* 69 112
= 9889 581
refl 9888
law 9891
subst 9890 59 64 9464 9892
= 1 9889
spec 84 17 9474
subst 9894 9888 9877 9895 9892
subst 9885 9888 9886 9893 9896
subst 9885 9886 9740 9887 9897
refl 9882
law 9899
subst 9884 9877 9740 9898 9900
+ 1 9879
= 9880 9902
refl 9878
law 9904
subst 9903 7424 5 3290 9905
subst 9881 9882 9875 9901 9906
spec 7456 4310 7457
subst 9874 9878 9875 9907 9908
subst 9874 9875 9741 9876 9909
= 9365 70
refl 789
law 9912
subst 9911 788 9381 9615 9913
subst 9871 9872 9741 9910 9914
refl 790
law 9916
subst 9870 789 9741 9915 9917
subst 9835 9836 9742 9869 9918
refl 791
law 9920
subst 9834 790 9742 9919 9921
subst 9739 9743 9374 9833 9922
refl 792
law 9924
subst 9738 791 9374 9923 9925
subst 9369 9720 9657 9737 9926
subst 9369 9657 9375 9719 9927
subst 9369 9375 794 9656 9928
gen 9929
gen 9930
gen 9931
mp 798 9363 9932
intro 9933
* 4737 5
* 5387 1
s 9936
= 9935 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
= 58 259
imp 9945 89
all 9946
spec 6180 193 1310
spec 452 1 1310
mp 452 9948 9949
= 113 127
imp 9951 89
all 9952
imp 9953 89
imp 930 186
imp 6036 9955
spec 9018 17 9019
spec 9956 112 9957
+ 193 5
= 9959 17
spec 807 5 1310
+ 6 17
= 9962 1
+ 51 13
+ 168 5
= 1 9965
= 9965 1
+ 3602 5
= 9968 1
+ 51 18
= 9970 234
refl 8872
law 9972
subst 9971 8 13 7629 9973
+ 3602 1
+ 51 25
= 9975 9976
spec 9419 5 9420
spec 9977 1 9978
subst 9969 8872 9964 9974 9979
= 9965 13
refl 7
law 9982
subst 9981 6 1887 1921 9983
subst 9967 9417 9964 9980 9984
subst 9966 7 9964 9985 9983
+ 234 5
spec 9419 1 9420
spec 9418 5 9988
= 9962 42
= 6 1
+ 1 51
spec 15 1 1310
spec 14 51 9993
= 1 1890
= 1890 1
+ 1 0
s 9997
= 1898 193
add0 1
law 10000
refl 9998
law 10002
subst 9999 9997 1 10001 10003
addS 1 0
law 10005
subst 9996 9998 193 10004 10006
refl 9992
law 10008
subst 9995 9992 193 10007 10009
subst 9991 9992 234 9994 10010
refl 9959
law 10012
subst 9990 193 234 10011 10013
subst 9963 9987 9964 9989 10014
subst 9963 9964 7 9986 10015
subst 9963 7 17 1310 10016
mp 9960 9961 10017
intro 10018
mp 809 9958 10019
mp 9954 10020 1310
mp 6759 9950 10021
* 6330 5
s 9286
= 10023 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
* 4737 1
* 4736 4736
* 4736 10033
s 10034
= 10032 10035
imp 10036 89
all 10037
= 234 4736
imp 10039 89
all 10040
imp 10041 89
spec 737 766 1310
= 234 265
imp 10044 89
all 10045
imp 10046 89
imp 596 10047
imp 6942 10048
spec 603 168 1310
spec 10049 259 10050
mp 6938 10051 6973
mp 2171 10052 1310
mp 10042 10043 10053
* 260 534
s 10055
* 10056 5
s 9271
= 10057 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
* 216 17
* 216 6329
* 10066 10067
+ 10068 5
* 6330 10069
= 10070 10024
imp 10071 89
all 10072
imp 10073 89
* 280 4736
* 2828 10075
+ 10076 1
spec 10063 10077 1310
* 4737 10077
* 5387 10076
s 10080
= 10079 10081
spec 10072 10076 1310
= 10070 1
* 4737 10076
+ 10085 10032
* 6330 10068
+ 10087 10023
= 10088 1
+ 10085 10035
* 6329 6329
* 6329 10091
s 10092
+ 10087 10093
= 10094 1
* 883 10076
s 10096
+ 10085 10097
* 5300 10068
s 10099
+ 10087 10100
= 10101 1
+ 4737 883
* 10103 10076
s 10104
+ 6330 5300
* 10106 10068
s 10107
* 1 10068
s 10109
= 10108 10110
= 1 5416
= 5416 1
+ 280 168
* 10114 396
s 10115
+ 216 280
* 10117 482
s 10118
= 10119 1
+ 4736 883
s 10121
= 1 10106
+ 6330 1
+ 6329 1
s 10125
= 10124 10126
spec 11 4736 1310
spec 10127 883 10128
refl 10103
law 10130
subst 10123 10103 10122 10129 10131
= 10119 193
* 10117 1
+ 268 285
= 10134 10135
+ 260 5
* 10137 1
* 260 1
+ 10139 59
= 10138 10140
all 10141
spec 80 280 1310
spec 10142 168 10143
spec 10136 396 10144
refl 10116
law 10146
subst 10133 10115 10121 10145 10147
subst 10120 10122 10103 10132 10148
s 3423
= 5416 10150
+ 280 17
s 10152
= 1 10117
addS 280 17
law 10155
refl 10114
law 10157
subst 10154 10114 10153 10156 10158
= 260 193
+ 216 112
= 1 10161
refl 10152
law 10163
subst 10162 10152 127 1310 10164
refl 216
law 10166
subst 10160 127 10152 10165 10167
subst 7598 10153 10114 10159 10168
refl 5387
law 10170
subst 10151 216 10114 10169 10171
subst 10113 10116 10103 10149 10172
subst 10112 5387 10103 10173 10171
refl 10105
law 10175
subst 10111 10103 5387 10174 10176
+ 10085 10096
s 10178
+ 10087 10099
s 10180
= 10181 193
= 1 10107
* 10106 1
* 6330 1
* 5300 1
+ 10185 10186
= 10184 10187
+ 10056 5
* 10189 1
* 10056 1
+ 10191 59
= 10190 10192
all 10193
spec 80 4737 1310
spec 10194 883 10195
spec 10188 10076 10196
refl 10104
law 10198
subst 10183 10104 10178 10197 10199
refl 10179
law 10201
subst 10182 10178 10104 10200 10202
addS 10085 10096
law 10204
subst 10102 10179 10105 10203 10205
subst 10102 10105 10081 10177 10206
+ 10087 193
= 10094 10208
= 1 10099
= 10099 1
* 168 2828
* 396 10075
* 10212 10213
* 482 10067
* 1 10215
= 10216 10092
* 280 10066
= 1 10218
= 10218 1
* 168 5
* 280 10221
* 280 17
* 216 10223
= 10224 268
refl 10222
law 10226
subst 10225 10221 396 1310 10227
+ 9744 8039
+ 8063 10229
+ 5 10230
= 1 10224
= 10224 1
+ 5 8063
* 3604 10234
* 3658 8046
= 10236 1
+ 10234 10229
+ 8046 1
+ 17 9436
= 10239 10240
spec 7329 8063 7330
spec 10241 10229 10242
* 51 10234
* 112 10234
+ 10244 10245
* 51 8046
* 127 8046
+ 10247 10248
= 10249 1
+ 10234 10245
+ 8046 10248
= 10252 10239
= 10248 1
+ 8039 9744
+ 1 4478
= 9404 10256
spec 15 8039 1310
spec 10257 9744 10258
* 112 8063
+ 148 10260
* 127 8041
+ 146 10262
= 10263 1
+ 8039 10260
+ 4478 10262
= 10266 9404
= 10262 1
* 5 739
* 17 3197
= 10270 70
refl 10269
law 10272
subst 10271 739 8041 8444 10273
* 8039 17
* 4478 1
* 17 2657
= 10276 10277
spec 9472 112 9473
spec 10278 17 10279
* 148 17
* 146 112
= 10282 581
refl 10281
law 10284
subst 10283 148 8039 8772 10285
= 1 10282
* 146 1
* 127 70
= 10288 10289
spec 3552 5 3553
spec 10290 17 10291
subst 10287 10281 10260 10292 10285
subst 10268 10281 10275 10286 10293
subst 10268 10275 10269 10280 10294
subst 10268 10269 9744 10274 10295
refl 10265
law 10297
subst 10267 10260 9744 10296 10298
+ 1 10262
= 10263 10300
refl 10261
law 10302
subst 10301 148 8039 8772 10303
subst 10264 10265 10255 10299 10304
* 127 25
+ 146 2657
= 10306 10307
* 259 8
+ 3548 2121
= 10309 10310
all 10311
spec 74 112 1310
spec 10312 5 10313
spec 10308 8063 10314
subst 10254 10261 10255 10305 10315
subst 10254 10255 10229 10259 10316
refl 10251
law 10318
subst 10253 10245 10229 10317 10319
+ 1 10248
= 10249 10321
= 10247 1
* 51 8063
+ 377 10324
+ 1856 8817
= 10326 1
+ 5 10324
+ 17 8817
= 10329 25
spec 56 8063 1310
refl 10328
law 10332
subst 10330 10324 8063 10331 10333
+ 1 8817
= 10326 10335
refl 10325
law 10337
subst 10336 377 5 1914 10338
subst 10327 10328 10234 10334 10339
spec 8837 8063 8843
subst 10323 10325 10234 10340 10341
refl 10246
law 10343
subst 10322 10244 10234 10342 10344
subst 10250 10251 10238 10320 10345
spec 8937 10234 8938
subst 10237 10246 10238 10346 10347
subst 10237 10238 10231 10243 10348
* 3604 10221
* 3658 10223
= 10351 8935
= 10223 1
* 3602 5
* 3604 17
= 10355 1
+ 377 69
+ 1856 739
= 10358 1
+ 5 69
+ 17 739
= 10361 25
refl 10360
law 10363
subst 10362 69 8063 9645 10364
= 10358 9769
refl 10357
law 10367
subst 10366 377 5 1914 10368
subst 10359 10360 10234 10365 10369
= 8917 8920
spec 7591 17 7592
spec 10371 5 10372
subst 10356 10357 10234 10370 10373
= 10223 4310
refl 10221
law 10376
subst 10375 168 3602 3648 10377
subst 10353 10354 10234 10374 10378
refl 10350
law 10380
subst 10352 10221 10234 10379 10381
* 1 10223
= 10224 10383
subst 10384 280 3604 8418 10227
subst 10233 10350 10235 10382 10385
subst 10233 10235 10231 10349 10386
subst 10232 10222 10231 10387 10227
+ 5 8039
* 3602 10389
+ 17 4478
* 3604 10391
= 10392 1
+ 8063 9744
+ 10389 10394
+ 8041 9843
+ 10391 10396
= 10397 1
+ 8039 10394
+ 5 10399
+ 4478 10396
+ 17 10401
= 10402 25
= 10401 1
+ 8063 10255
+ 4478 9843
+ 8041 10406
= 10407 9436
refl 10405
law 10409
subst 10408 10255 10229 10259 10410
+ 4478 9436
+ 8041 9404
= 10412 10413
+ 1033 8
+ 1033 1
+ 5 10416
= 10415 10417
all 10418
spec 34 8039 1310
spec 10419 8063 10420
spec 10414 9744 10421
subst 10404 10405 10230 10411 10422
refl 10400
law 10424
subst 10403 10399 10230 10423 10425
+ 10391 1
+ 17 9404
= 10427 10428
spec 7329 8039 7330
spec 10429 10394 10430
subst 10398 10400 10231 10426 10431
* 51 10389
* 17 10389
+ 10433 10434
* 51 10391
* 112 10391
+ 10436 10437
= 10438 1
+ 10389 10434
+ 10391 10437
= 10441 10427
= 10437 1
+ 69 9879
* 112 4478
+ 739 10445
= 10446 1
+ 8063 9879
+ 8041 10445
= 10449 9436
= 10445 1
* 8063 112
spec 9510 112 9511
* 739 127
= 10454 3537
refl 9889
law 10456
subst 10455 69 8063 9645 10457
= 1 10454
spec 9787 112 9788
subst 10459 9889 9879 10460 10457
subst 10451 9889 10452 10458 10461
subst 10451 10452 9744 10453 10462
refl 10448
law 10464
subst 10450 9879 9744 10463 10465
+ 1 10445
= 10446 10467
refl 10444
law 10469
subst 10468 69 8063 9645 10470
subst 10447 10448 10394 10466 10471
* 112 25
+ 739 690
= 10473 10474
spec 8257 5 8258
spec 10475 8039 10476
subst 10443 10444 10394 10472 10477
refl 10440
law 10479
subst 10442 10434 10394 10478 10480
+ 1 10437
= 10438 10482
= 10436 1
+ 377 9547
* 51 4478
+ 1856 10486
= 10487 1
+ 5 9547
+ 17 10486
= 10490 25
spec 56 8039 1310
refl 10489
law 10493
subst 10491 9547 8039 10492 10494
+ 1 10486
= 10487 10496
refl 10485
law 10498
subst 10497 377 5 1914 10499
subst 10488 10489 10389 10495 10500
spec 8837 8039 8843
subst 10484 10485 10389 10501 10502
refl 10435
law 10504
subst 10483 10433 10389 10503 10505
subst 10439 10440 10395 10481 10506
spec 10371 10389 10372
subst 10393 10435 10395 10507 10508
subst 10393 10395 10231 10432 10509
* 3602 2828
* 3604 10066
= 10512 8917
= 10066 1
* 3604 5
* 3658 17
= 10516 1
+ 377 148
+ 1856 146
= 10519 1
+ 5 148
+ 17 146
= 10522 25
refl 10521
law 10524
subst 10523 148 8039 8772 10525
+ 1 146
= 10519 10527
refl 10518
law 10529
subst 10528 377 5 1914 10530
subst 10520 10521 10389 10526 10531
spec 8937 5 8938
subst 10517 10518 10389 10532 10533
= 10066 4310
refl 2828
law 10536
subst 10535 280 3604 8418 10537
subst 10514 10515 10389 10534 10538
refl 10511
law 10540
subst 10513 2828 10389 10539 10541
* 1 10066
= 10218 10543
refl 10212
law 10545
subst 10544 168 3602 3648 10546
subst 10220 10511 10390 10542 10547
subst 10220 10390 10231 10510 10548
subst 10220 10231 10222 10388 10549
subst 10220 10222 4736 10228 10550
subst 10219 10212 4736 10551 10546
* 6329 1
= 10553 10092
= 1 10215
= 10215 1
* 396 280
* 10557 4736
* 482 216
* 10559 6329
* 1 6329
= 10560 10561
* 482 1
= 10563 3423
spec 66 396 1310
spec 10564 280 10565
refl 10558
law 10567
subst 10562 10557 4736 10566 10568
= 1 10560
* 10559 1
* 482 268
= 10571 10572
* 534 5
* 10574 1
* 534 59
= 10575 10576
all 10577
spec 86 396 1310
spec 10578 280 10579
spec 10573 4736 10580
subst 10570 10558 10213 10581 10568
subst 10556 10558 10033 10569 10582
refl 10213
law 10584
subst 10555 10213 10033 10583 10585
refl 10034
law 10587
subst 10554 10033 10213 10586 10588
subst 10217 4736 10212 10552 10589
* 10066 1
* 5300 10591
* 10218 10563
= 10592 10593
* 5346 59
* 534 1
* 265 10596
= 10595 10597
all 10598
* 260 17
* 10600 59
* 554 70
= 10601 10602
all 10603
all 10604
spec 745 168 1310
spec 10605 396 10606
spec 10599 2828 10607
spec 10594 10075 10608
subst 10211 10214 10034 10590 10609
refl 10096
law 10611
subst 10210 10096 10034 10610 10612
refl 10090
law 10614
subst 10209 10034 10096 10613 10615
subst 10095 10098 10081 10207 10616
+ 10087 1
= 10088 10618
refl 10086
law 10620
subst 10619 10032 10035 1310 10621
subst 10089 10090 10081 10617 10622
+ 10068 1
* 6330 10624
+ 10087 10185
= 10625 10626
* 10056 8
+ 10057 10191
= 10628 10629
all 10630
spec 74 4737 1310
spec 10631 10076 10632
spec 10627 1 10633
subst 10084 10086 10081 10623 10634
mp 10082 10083 10635
intro 10636
mp 10074 10078 10637
intro 10638
mp 10065 1310 10639
intro 10640
gen 10641
mp 10038 10054 10642
intro 10643
dne 10644
mp 10031 1310 10645
intro 10646
gen 10647
mp 9947 10022 10648
intro 10649
dne 10650
mp 9944 1310 10651
intro 10652
gen 10653
mp 254 1310 10654
intro 10655
dne 10656
intro 10657
intro 10658
intro 10659
intro 10660
gen 10661
gen 10662
gen 10663
gen 10664
mp 787 9934 10665
intro 10666
* 3197 69
= 10668 1
* 112 83
* 112 69
* 127 10671
= 10672 1
* 112 8356
* 146 148
= 1 10675
spec 10290 70 10291
refl 741
law 10678
subst 10676 741 10674 10677 10679
= 10672 2657
= 10671 1
* 17 148
= 1 10683
= 10683 1
= 10683 70
refl 8356
law 10687
subst 10686 70 4310 9496 10688
subst 10685 9877 9740 9898 10689
subst 10684 8356 9740 10690 10688
* 17 64
= 10260 1
* 1 69
= 10269 59
refl 10694
law 10696
subst 10695 69 8063 9645 10697
* 4310 5
spec 9488 5 9489
* 70 5
= 10281 4310
refl 10701
law 10703
subst 10702 70 4310 9496 10704
= 1 10281
spec 9471 5 9501
subst 10706 10701 10692 10707 10704
subst 10693 10701 10699 10705 10708
subst 10693 10699 10694 10700 10709
subst 10693 10694 9740 10698 10710
= 10671 690
refl 83
law 10713
subst 10712 59 64 9464 10714
subst 10682 10692 9740 10711 10715
subst 10682 9740 8356 10691 10716
refl 10670
law 10718
subst 10681 83 8356 10717 10719
subst 10673 10674 741 10680 10720
spec 8752 59 8753
subst 10669 10670 741 10721 10722
gen 10723
gen 10724
gen 10725
gen 10726
mp 746 10667 10727
intro 10728
spec 728 1 1310
mp 596 10730 1310
* 168 1
* 17 9370
s 10733
= 10732 10734
imp 10735 89
all 10736
imp 10737 89
s 59
* 6 10739
= 10740 732
spec 10736 10739 1310
s 64
* 193 10743
* 1 1
* 1 10745
s 10746
= 10744 10747
subst 3519 5 193 1310 3521
* 6 5
s 10750
* 4978 10751
= 10752 1
+ 10745 10746
+ 10745 10754
+ 10745 10755
+ 1 10756
+ 1 10757
+ 1 10758
+ 51 10759
+ 51 10760
* 193 193
* 193 10762
s 10763
* 6 6
* 6 10765
s 10766
= 1 10767
= 10767 1
+ 10760 51
+ 730 731
+ 730 10771
+ 730 10772
+ 5 10773
+ 5 10774
+ 5 10775
+ 51 10776
+ 10777 51
= 10778 1
+ 10759 51
+ 51 10780
+ 10776 51
+ 51 10782
= 10783 234
= 10782 1
+ 51 10758
+ 1 10786
spec 8873 10758 8875
+ 10758 51
+ 1 10789
+ 10775 51
+ 5 10791
= 10792 8
= 10791 1
+ 51 10757
+ 1 10795
spec 8873 10757 8875
+ 10757 51
+ 1 10798
+ 10774 51
+ 5 10800
= 10801 8
= 10800 1
+ 51 10756
+ 1 10804
spec 8873 10756 8875
+ 10756 51
+ 1 10807
+ 10773 51
+ 5 10809
= 10810 8
= 10809 1
+ 51 10755
+ 10745 10813
+ 730 234
+ 730 1
+ 51 10816
= 10815 10817
+ 9370 8
+ 9370 1
+ 5 10820
= 10819 10821
all 10822
spec 34 10745 1310
spec 10823 51 10824
spec 10818 10755 10825
+ 10755 51
+ 10745 10827
+ 10772 51
+ 730 10829
= 10830 10816
= 10829 1
+ 51 10754
+ 10745 10833
spec 10818 10754 10825
+ 10754 51
+ 10745 10836
+ 10771 51
+ 730 10838
= 10839 10816
= 10838 1
+ 51 10746
+ 10745 10842
spec 10818 10746 10825
+ 10746 51
+ 10745 10845
+ 731 51
+ 730 10847
= 10848 10816
+ 731 1
+ 1 731
= 10850 10851
spec 15 10746 1310
spec 10852 51 10853
refl 10846
law 10855
subst 10849 10845 10842 10854 10856
+ 10771 1
+ 730 10850
= 10858 10859
+ 9370 5
+ 10861 1
= 10862 10819
all 10863
spec 23 10745 1310
spec 10864 10746 10865
spec 10860 51 10866
subst 10841 10846 10843 10857 10867
subst 10841 10843 10833 10844 10868
refl 10837
law 10870
subst 10840 10836 10833 10869 10871
+ 10772 1
+ 730 10858
= 10873 10874
spec 10864 10754 10865
spec 10875 51 10876
subst 10832 10837 10834 10872 10877
subst 10832 10834 10813 10835 10878
refl 10828
law 10880
subst 10831 10827 10813 10879 10881
+ 10773 1
+ 730 10873
= 10883 10884
spec 10864 10755 10865
spec 10885 51 10886
subst 10812 10828 10814 10882 10887
subst 10812 10814 10804 10826 10888
refl 10808
law 10890
subst 10811 10807 10804 10889 10891
+ 10774 1
+ 5 10883
= 10893 10894
spec 22 10756 7372
spec 10895 51 10896
subst 10803 10808 10805 10892 10897
subst 10803 10805 10795 10806 10898
refl 10799
law 10900
subst 10802 10798 10795 10899 10901
+ 10775 1
+ 5 10893
= 10903 10904
spec 22 10757 7372
spec 10905 51 10906
subst 10794 10799 10796 10902 10907
subst 10794 10796 10786 10797 10908
refl 10790
law 10910
subst 10793 10789 10786 10909 10911
+ 10776 1
+ 5 10903
= 10913 10914
spec 22 10758 7372
spec 10915 51 10916
subst 10785 10790 10787 10912 10917
subst 10785 10787 10760 10788 10918
refl 10781
law 10920
subst 10784 10780 10760 10919 10921
+ 10777 1
+ 51 10913
= 10923 10924
spec 9419 10759 9420
spec 10925 51 10926
subst 10779 10781 10761 10922 10927
s 10760
= 1 10778
+ 10760 0
s 10931
+ 10777 0
s 10933
= 10934 193
add0 10760
law 10936
refl 10932
law 10938
subst 10935 10931 10760 10937 10939
addS 10760 0
law 10941
subst 10779 10932 10929 10940 10942
refl 10770
law 10944
subst 10930 10770 10929 10943 10945
= 10767 193
= 10766 1
+ 1 10745
+ 1 10949
+ 51 10950
* 234 10951
+ 5 730
+ 5 10953
+ 51 10954
* 1887 10955
= 10956 1
+ 1 10755
+ 10951 10958
+ 5 10772
+ 10955 10960
= 10961 1
+ 10950 10958
+ 51 10963
+ 10954 10960
+ 51 10965
= 10966 234
= 10965 1
+ 10949 10958
+ 1 10969
+ 10953 10960
+ 5 10971
= 10972 8
= 10971 1
+ 10745 10958
+ 1 10975
+ 730 10960
+ 5 10977
= 10978 8
+ 730 8
+ 5 10816
= 10980 10981
spec 10823 1 10824
spec 10982 10755 10983
refl 10976
law 10985
subst 10979 10975 10757 10984 10986
+ 10953 1
= 10988 10981
spec 22 10745 7372
spec 10989 10958 10990
subst 10974 10976 10758 10987 10991
refl 10970
law 10993
subst 10973 10969 10758 10992 10994
+ 10954 1
+ 5 10988
= 10996 10997
spec 22 10949 7372
spec 10998 10958 10999
subst 10968 10970 10759 10995 11000
refl 10964
law 11002
subst 10967 10963 10759 11001 11003
+ 10955 1
+ 51 10996
= 11005 11006
spec 9419 10950 9420
spec 11007 10958 11008
subst 10962 10964 10760 11004 11009
* 51 10951
* 1 10951
+ 11011 11012
* 51 10955
* 5 10955
+ 11014 11015
= 11016 1
+ 10951 11012
+ 10955 11015
= 11019 11005
= 11015 1
* 1 10950
+ 52 11022
* 5 10954
+ 7424 11024
= 11025 1
+ 1 11022
+ 5 11024
= 11028 8
= 11024 1
* 1 10949
+ 10745 11031
* 5 10953
+ 730 11033
= 11034 10816
* 5 8
+ 730 59
= 11036 11037
spec 73 1 7477
spec 11038 10745 11039
refl 11032
law 11041
subst 11035 11031 10754 11040 11042
spec 11038 10949 11039
subst 11030 11032 10755 11043 11044
refl 11027
law 11046
subst 11029 11022 10755 11045 11047
+ 1 11024
= 11025 11049
refl 11023
law 11051
subst 11050 52 1 7485 11052
subst 11026 11027 10958 11048 11053
spec 7492 10950 7493
subst 11021 11023 10958 11054 11055
refl 11018
law 11057
subst 11020 11012 10958 11056 11058
+ 1 11015
= 11016 11060
= 11014 1
* 51 10950
+ 9544 11063
* 51 10954
+ 9544 11065
= 11066 1
+ 51 11063
+ 51 11065
= 11069 234
= 11065 1
* 51 10949
+ 55 11072
* 51 10953
+ 377 11074
= 11075 1
+ 1 11072
+ 5 11074
= 11078 8
= 11074 1
* 51 10745
+ 55 11081
* 51 730
+ 377 11083
= 11084 1
+ 1 11081
+ 5 11083
= 11087 8
spec 56 10745 1310
refl 11086
law 11090
subst 11088 11081 10745 11089 11091
+ 1 11083
= 11084 11093
refl 11082
law 11095
subst 11094 55 1 7970 11096
subst 11085 11086 10949 11092 11097
spec 8841 1 8842
spec 8840 10745 11099
subst 11080 11082 10949 11098 11100
refl 11077
law 11102
subst 11079 11072 10949 11101 11103
+ 1 11074
= 11075 11105
refl 11073
law 11107
subst 11106 55 1 7970 11108
subst 11076 11077 10950 11104 11109
spec 8840 10949 11099
subst 11071 11073 10950 11110 11111
refl 11068
law 11113
subst 11070 11063 10950 11112 11114
+ 1 11065
= 11066 11116
refl 11064
law 11118
subst 11117 9544 51 9559 11119
subst 11067 11068 10951 11115 11120
spec 9566 10950 9567
subst 11062 11064 10951 11121 11122
refl 11013
law 11124
subst 11061 11011 10951 11123 11125
subst 11017 11018 10959 11059 11126
spec 7591 1 7592
spec 7590 10951 11128
subst 10957 11013 10959 11127 11129
subst 10957 10959 10760 11010 11130
* 234 10762
* 1887 10765
= 11133 7588
= 10765 1
* 234 234
* 1887 1887
= 11137 1
+ 234 10949
spec 9418 10949 9988
* 1 234
+ 9564 11141
* 51 1887
* 5 1887
+ 11143 11144
= 11145 1
+ 234 11141
+ 1887 11144
= 11148 9417
= 11144 1
+ 52 10745
+ 7424 730
+ 1 730
= 11152 11153
refl 11151
law 11155
subst 11154 52 1 7485 11156
spec 7492 1 7493
subst 11150 11151 10949 11157 11158
refl 11147
law 11160
subst 11149 11141 10949 11159 11161
+ 1 11144
= 11145 11163
= 11143 1
+ 9544 377
= 11166 1
+ 51 55
+ 51 377
= 11169 234
refl 11168
law 11171
subst 11170 55 1 7970 11172
+ 1 377
= 11166 11174
refl 9565
law 11176
subst 11175 9544 51 9559 11177
subst 11167 11168 234 11173 11178
spec 9566 1 9567
subst 11165 9565 234 11179 11180
refl 11142
law 11182
subst 11164 9564 234 11181 11183
subst 11146 11147 11139 11162 11184
spec 7590 234 11128
subst 11138 11142 11139 11185 11186
subst 11138 11139 10951 11140 11187
* 234 193
* 1887 6
= 11190 7588
refl 11189
law 11192
subst 11191 193 234 10011 11193
* 1 6
= 10765 11195
refl 10762
law 11197
subst 11196 193 234 10011 11198
subst 11135 11189 11136 11194 11199
subst 11135 11136 10951 11188 11200
refl 11132
law 11202
subst 11134 10762 10951 11201 11203
* 1 10765
= 10766 11205
refl 10763
law 11207
subst 11206 193 234 10011 11208
subst 10948 11132 10952 11204 11209
subst 10948 10952 10760 11131 11210
refl 10764
law 11212
subst 10947 10763 10760 11211 11213
subst 10769 10929 10770 10946 11214
subst 10769 10770 10761 10928 11215
subst 10768 10764 10761 11216 11213
+ 51 234
+ 51 10949
* 11218 11219
+ 51 1887
+ 51 10953
* 11221 11222
= 11223 1
+ 1 10958
+ 51 11225
+ 11219 11226
+ 5 10960
+ 51 11228
+ 11222 11229
= 11230 1
+ 10949 11226
+ 51 11232
+ 10953 11229
+ 51 11234
= 11235 234
= 11234 1
+ 10745 11226
+ 1 11238
+ 730 11229
+ 5 11240
= 11241 8
= 11240 1
+ 10745 11225
+ 51 11244
+ 730 11228
+ 51 11246
= 11247 234
= 11246 1
spec 10982 10958 10983
subst 11249 10976 10758 10987 11250
refl 11245
law 11252
subst 11248 11244 10758 11251 11253
spec 10818 11225 10825
subst 11243 11245 10786 11254 11255
refl 11239
law 11257
subst 11242 11238 10786 11256 11258
spec 10989 11226 10990
subst 11237 11239 10787 11259 11260
subst 11237 10787 10760 10788 11261
refl 11233
law 11263
subst 11236 11232 10760 11262 11264
+ 11222 1
+ 51 10988
= 11266 11267
spec 9419 10949 9420
spec 11268 11226 11269
subst 11231 11233 10761 11265 11270
* 51 11219
* 234 11219
+ 11272 11273
* 51 11222
* 1887 11222
+ 11275 11276
= 11277 1
+ 11219 11273
+ 11222 11276
= 11280 11266
= 11276 1
+ 1 10754
+ 11219 11283
+ 5 10771
+ 11222 11285
= 11286 1
+ 10949 11283
+ 51 11288
+ 10953 11285
+ 51 11290
= 11291 234
= 11290 1
+ 10745 11283
+ 1 11294
+ 730 11285
+ 5 11296
= 11297 8
spec 10982 10754 10983
refl 11295
law 11300
subst 11298 11294 10958 11299 11301
spec 10989 11283 10990
subst 11293 11295 11225 11302 11303
refl 11289
law 11305
subst 11292 11288 11225 11304 11306
spec 11268 11283 11269
subst 11287 11289 11226 11307 11308
* 1 11219
+ 11272 11310
* 5 11222
+ 11275 11312
= 11313 1
+ 11219 11310
+ 11222 11312
= 11316 11266
= 11312 1
+ 52 11031
+ 7424 11033
= 11320 1
+ 1 11031
+ 5 11033
= 11323 8
refl 11322
law 11325
subst 11324 11031 10754 11040 11326
+ 1 11033
= 11320 11328
refl 11319
law 11330
subst 11329 52 1 7485 11331
subst 11321 11322 11283 11327 11332
spec 7492 10949 7493
subst 11318 11319 11283 11333 11334
refl 11315
law 11336
subst 11317 11310 11283 11335 11337
+ 1 11312
= 11313 11339
= 11275 1
+ 9544 11072
+ 9544 11074
= 11343 1
+ 51 11072
+ 51 11074
= 11346 234
refl 11345
law 11348
subst 11347 11072 10949 11101 11349
= 11343 11105
refl 11342
law 11352
subst 11351 9544 51 9559 11353
subst 11344 11345 11219 11350 11354
spec 9566 10949 9567
subst 11341 11342 11219 11355 11356
refl 11311
law 11358
subst 11340 11272 11219 11357 11359
subst 11314 11315 11284 11338 11360
spec 7590 11219 11128
subst 11282 11311 11284 11361 11362
subst 11282 11284 11226 11309 11363
refl 11279
law 11365
subst 11281 11273 11226 11364 11366
+ 1 11276
= 11277 11368
refl 11274
law 11370
subst 11369 11272 11219 11357 11371
subst 11278 11279 11227 11367 11372
* 11221 1
+ 55 7588
= 11374 11375
spec 7591 234 7592
spec 11376 11219 11377
subst 11224 11274 11227 11373 11378
subst 11224 11227 10761 11271 11379
* 193 1
s 11381
* 11218 11382
* 11221 10751
= 11384 11374
= 10751 1
+ 10949 51
+ 10953 51
= 11388 1
+ 51 10745
+ 1 11390
spec 8873 10745 8875
+ 10745 51
+ 1 11393
+ 730 51
+ 5 11395
= 11396 8
= 10816 11153
spec 15 10745 1310
spec 11398 51 11399
refl 11394
law 11401
subst 11397 11393 11390 11400 11402
spec 10989 51 10990
subst 11389 11394 11391 11403 11404
subst 11389 11391 11219 11392 11405
s 10949
= 1 11388
+ 10949 0
s 11409
+ 10953 0
s 11411
= 11412 193
add0 10949
law 11414
refl 11410
law 11416
subst 11413 11409 10949 11415 11417
addS 10949 0
law 11419
subst 11389 11410 11407 11418 11420
refl 11387
law 11422
subst 11408 11387 11407 11421 11423
= 10751 193
= 10750 1
* 234 1
* 1887 5
= 11428 1
+ 55 10745
+ 377 730
= 11431 11153
refl 11430
law 11433
subst 11432 55 1 7970 11434
spec 7590 1 11128
subst 11429 11430 10949 11435 11436
= 10750 64
refl 11381
law 11439
subst 11438 193 234 10011 11440
subst 11426 11427 10949 11437 11441
refl 11382
law 11443
subst 11425 11381 10949 11442 11444
subst 11386 11407 11387 11424 11445
subst 11386 11387 11219 11406 11446
refl 11383
law 11448
subst 11385 11382 11219 11447 11449
* 1 10751
= 10752 11451
s 193
= 4978 1
+ 234 51
+ 1887 51
= 11456 1
+ 51 9992
+ 51 1890
= 11459 234
refl 11458
law 11461
subst 11460 9992 234 9994 11462
spec 9418 51 9988
subst 11457 11458 11218 11463 11464
s 234
= 1 11456
+ 234 0
s 11468
+ 1887 0
s 11470
= 11471 193
add0 234
law 11473
refl 11469
law 11475
subst 11472 11468 234 11474 11476
addS 234 0
law 11478
subst 11457 11469 11466 11477 11479
refl 11455
law 11481
subst 11467 11455 11466 11480 11482
= 4978 193
refl 11453
law 11485
subst 11484 193 234 10011 11486
subst 11454 11466 11455 11483 11487
subst 11454 11455 11218 11465 11488
* 11453 11382
refl 11490
law 11491
subst 11452 11453 11218 11489 11492
subst 10753 11383 11220 11450 11493
subst 10753 11220 10761 11380 11494
subst 10753 10761 10764 11217 11495
subst 10748 193 5 10749 11496
mp 10741 10742 11497
intro 11498
mp 10738 1310 11499
intro 11500
gen 11501
mp 196 10731 11502
intro 11503
dne 11504
intro 11505
gen 11506
mp 738 10729 11507
intro 11508
spec 198 1 1310
mp 596 2611 1310
mp 2607 11511 2621
intro 11512
mp 192 11510 11513
intro 11514
gen 11515
mp 729 11509 11516
intro 11517
= 8 280
imp 11519 89
all 11520
imp 11521 89
imp 11522 713
imp 596 11523
all 11524
imp 11525 717
imp 11526 89
imp 11527 89
imp 596 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 725 11533
all 11534
= 8 0
imp 11536 89
all 11537
imp 11538 89
imp 11539 713
imp 596 11540
all 11541
imp 11542 200
imp 11543 89
imp 11544 89
imp 596 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
ind 725
= 59 168
imp 11552 89
all 11553
imp 11554 89
imp 11539 11555
imp 596 11556
all 11557
imp 102 89
imp 11558 11559
imp 11560 89
imp 11561 89
imp 452 11562
imp 11563 89
spec 11548 193 1310
mp 452 1310 9949
= 234 0
imp 11567 89
all 11568
imp 11569 89
spec 181 0 1310
spec 2101 1 2102
spec 2100 0 11572
mp 596 11573 1310
mp 11539 11574 1310
mp 11570 11571 11575
intro 11576
dne 11577
intro 11578
intro 11579
gen 11580
mp 11558 1310 11581
mp 102 11582 6705
intro 11583
mp 11561 11566 11584
intro 11585
mp 11564 11565 11586
intro 11587
mp 11550 11551 11588
= 8 216
imp 11590 89
all 11591
imp 11592 89
imp 11593 713
imp 596 11594
all 11595
imp 930 89
imp 11596 11597
imp 11598 89
imp 11599 89
imp 596 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
* 5 168
= 234 11606
imp 11607 89
all 11608
imp 11609 89
* 17 280
= 59 11611
imp 11612 89
all 11613
imp 11614 89
imp 11522 11615
imp 596 11616
all 11617
= 113 11606
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11618 11623
imp 11624 89
imp 11625 89
imp 11610 11626
imp 11627 89
spec 11603 11195 1310
= 234 168
imp 11630 89
all 11631
imp 11632 89
spec 603 1 1310
spec 602 6 11634
mp 596 11635 1310
spec 452 5 1310
mp 11633 11636 11637
mp 11610 1310 11638
= 1 168
imp 11640 89
= 70 112
imp 11642 89
all 11643
imp 11644 89
= 70 148
imp 11646 89
all 11647
imp 11648 89
imp 11645 11649
spec 701 1 1310
spec 700 5 11651
spec 11650 168 11652
imp 754 802
imp 596 11654
spec 11655 1 1310
mp 596 11656 1310
spec 703 17 9252
spec 209 168 9250
mp 11522 11659 1310
mp 11641 11660 1310
mp 297 11658 11661
mp 709 11657 11662
mp 713 11653 11663
mp 11615 1310 11664
intro 11665
= 64 11606
spec 11613 5 1310
= 4310 11611
subst 2618 1 168 1310 2620
* 1 280
= 285 11671
spec 66 168 1310
spec 11672 5 11673
subst 11669 168 1 11670 11674
mp 11667 11668 11675
intro 11676
mp 11615 1310 11677
intro 11678
mp 11641 11666 11679
intro 11680
dne 11681
intro 11682
intro 11683
gen 11684
mp 11618 1310 11685
= 8 11606
imp 11687 89
all 11688
imp 11689 89
spec 5854 1 5855
spec 6883 11195 11691
mp 121 11692 1310
spec 648 1 1310
spec 647 6 11694
mp 11633 11695 11637
mp 11690 11693 11696
mp 11622 11686 11697
intro 11698
mp 11625 11639 11699
intro 11700
mp 11628 11629 11701
intro 11702
intro 11703
mp 121 1310 1310
intro 11705
intro 11706
mp 718 1310 11707
intro 11708
dne 11709
mp 121 11704 11710
intro 11711
mp 716 1310 1310
intro 11713
intro 11714
mp 718 1310 11715
intro 11716
dne 11717
mp 716 11712 11718
intro 11719
mp 719 1310 1310
intro 11721
intro 11722
mp 721 1310 11723
intro 11724
dne 11725
mp 719 11720 11726
intro 11727
mp 721 1310 6014
intro 11729
dne 11730
mp 596 11728 11731
intro 11732
mp 722 11733 1310
mp 11605 1310 11734
intro 11735
gen 11736
mp 724 1310 11737
intro 11738
dne 11739
intro 11740
gen 11741
mp 11535 11589 11742
gen 11743
mp 727 11518 11744
intro 11745
+ 1894 1
= 11747 1890
imp 11748 89
all 11749
imp 11750 89
= 3682 18
imp 11752 89
all 11753
imp 11754 89
imp 11755 6881
all 11756
spec 166 5 1310
spec 11757 1 11758
spec 164 51 11759
= 169 1890
imp 11761 89
all 11762
imp 11763 89
= 11747 168
imp 11765 89
all 11766
imp 11767 89
+ 3634 1
= 11769 280
imp 11770 89
all 11771
imp 11772 89
= 11769 5
imp 11774 89
all 11775
imp 11776 89
imp 1265 11777
imp 11773 11778
+ 1270 1
= 11780 17
imp 11781 89
all 11782
imp 11783 89
= 11780 5
imp 11785 89
all 11786
imp 11787 89
imp 108 11788
imp 11784 11789
all 11790
spec 125 1890 1310
spec 11791 6 11792
spec 11779 9992 11793
= 1890 6
imp 1896 11777
spec 110 1890 1310
spec 11796 6 11797
refl 6
law 11799
subst 11640 6 1887 1921 11800
subst 1896 1887 6 11801 1893
mp 11795 11798 11802
mp 11768 11794 11803
= 7 1890
imp 11805 89
all 11806
imp 11807 89
= 420 168
imp 11809 89
all 11810
imp 11811 89
imp 186 1265
imp 11812 11813
spec 1851 193 1853
spec 11814 9992 11815
mp 173 11816 1310
= 193 9992
imp 9991 186
spec 110 193 1310
spec 11819 9992 11820
subst 9995 9992 234 9994 10009
subst 9991 234 9992 11822 10011
mp 11818 11821 11823
mp 11808 11817 11824
mp 11764 11804 11825
mp 11751 11760 11826
intro 11827
gen 11828
gen 11829
mp 705 11746 11830
intro 11831
= 2657 739
imp 11833 89
all 11834
imp 11835 89
* 112 64
= 11837 69
spec 11834 64 1310
* 127 8063
= 11840 1
* 690 5
* 1961 17
= 11843 4310
refl 11842
law 11845
subst 11844 690 17 1310 11846
= 1 11843
spec 3547 5 3554
subst 11848 11842 11837 11849 11846
subst 11841 11842 69 11847 11850
mp 11838 11839 11851
intro 11852
mp 11836 1310 11853
intro 11854
gen 11855
mp 693 1310 11856
intro 11857
dne 11858
intro 11859
gen 11860
gen 11861
gen 11862
mp 702 11832 11863
intro 11864
= 51 384
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 382 11870
imp 11871 89
= 51 319
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 317 11877
imp 11878 89
s 1852
+ 11880 1
= 11881 402
imp 11882 89
all 11883
imp 11884 89
+ 407 1852
= 51 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11885 11891
imp 11892 89
imp 11879 11893
imp 395 11894
all 11895
all 11896
imp 11872 89
imp 11897 11898
imp 11899 89
imp 11900 89
imp 11872 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
spec 686 51 1310
s 9544
= 376 11908
imp 11909 89
all 11910
imp 11911 89
* 1 11908
+ 11913 51
= 51 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11912 11919
imp 11920 89
* 168 51
s 11922
= 7 11923
imp 11924 89
all 11925
imp 11926 89
* 1 11923
+ 11928 5
= 51 11929
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 11927 11934
imp 11935 89
s 8039
+ 11937 1
* 400 51
s 11939
= 11938 11940
imp 11941 89
all 11942
imp 11943 89
* 1 11940
+ 11945 8039
= 51 11946
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 11944 11951
imp 11952 89
imp 11936 11953
imp 395 11954
all 11955
all 11956
imp 11921 89
imp 11957 11958
imp 11959 89
imp 11960 89
imp 11921 11961
imp 11962 89
spec 11904 51 1310
+ 375 0
= 11965 11908
spec 11910 0 1310
= 11965 1
+ 51 51
= 1 11908
= 11908 1
= 1 11969
= 11969 1
+ 51 0
s 11974
= 11975 193
add0 51
law 11977
refl 11975
law 11979
subst 11976 11974 51 11978 11980
addS 51 0
law 11982
subst 11973 11975 375 11981 11983
refl 11969
law 11985
subst 11972 11969 375 11984 11986
= 11908 193
refl 11908
law 11989
subst 11988 9544 51 9559 11990
subst 11971 375 11969 11987 11991
subst 11970 11908 11969 11992 11990
+ 11969 0
add0 11969
law 11995
= 11965 9997
refl 11965
law 11998
subst 11997 375 11969 11987 11999
subst 11968 11994 11969 11996 12000
subst 11968 11969 11908 11993 12001
mp 11966 11967 12002
intro 12003
mp 11912 1310 12004
* 0 11908
+ 12006 51
= 51 12007
spec 11916 0 1310
= 1 12007
= 12007 1
+ 0 51
spec 3 51 1310
= 12007 9992
= 12006 1
* 0 11969
spec 49 11969 1310
= 12006 48
refl 12006
law 12019
subst 12018 11908 11969 11992 12020
subst 12015 12016 0 12017 12021
refl 12007
law 12023
subst 12014 12006 0 12022 12024
subst 12011 12012 51 12013 12025
subst 12010 12007 51 12026 12024
mp 12008 12009 12027
intro 12028
mp 11918 12005 12029
intro 12030
mp 11921 1310 12031
mp 11957 1310 6108
mp 11921 12033 12031
intro 12034
mp 11960 12032 12035
intro 12036
mp 11963 11964 12037
intro 12038
mp 11906 11907 12039
intro 12040
gen 12041
mp 689 11865 12042
intro 12043
+ 148 1
= 12045 17
imp 12046 89
all 12047
imp 12048 89
= 113 148
imp 12050 89
all 12051
imp 12052 89
= 128 146
imp 12054 89
all 12055
imp 12056 89
= 147 5
imp 12058 89
all 12059
imp 12060 89
imp 12061 930
imp 12057 12062
spec 5854 70 5855
spec 12063 5 12064
= 128 1961
imp 12066 89
all 12067
imp 12068 89
imp 596 12069
spec 648 17 1310
spec 12070 1 12071
imp 2608 596
imp 97 12073
spec 210 0 1310
spec 12074 1 12075
mp 97 12076 9023
refl 0
law 12078
subst 191 0 1 1310 12079
mp 191 1310 12080
intro 12081
mp 2608 12077 12082
mp 596 12072 12083
mp 12053 12065 12084
= 148 1
imp 12086 12061
spec 110 70 1310
spec 12087 5 12088
mp 650 12089 1310
mp 12049 12085 12090
intro 12091
= 5 0
* 17 0
mul0 17
law 12095
= 148 690
refl 70
law 12098
subst 12097 1 0 1310 12099
subst 12086 12094 0 12096 12100
= 1 148
subst 12102 70 5 1310 12099
subst 4012 70 0 12101 12103
mp 12093 1310 12104
intro 12105
mp 192 12092 12106
mp 117 1310 12107
intro 12108
gen 12109
mp 652 1310 12110
intro 12111
dne 12112
intro 12113
intro 12114
gen 12115
gen 12116
mp 657 12044 12117
intro 12118
+ 7427 1
= 12120 69
imp 12121 89
all 12122
imp 12123 89
= 25 7427
imp 12125 89
all 12126
imp 12127 89
= 113 8244
imp 12129 89
all 12130
imp 12131 89
+ 8244 1
= 12133 5
imp 12134 89
all 12135
imp 12136 89
imp 12137 121
imp 12132 12138
spec 6884 7424 6885
spec 12139 59 12140
= 5 7424
imp 4012 121
spec 110 5 1310
spec 12143 7424 12144
= 1 7427
refl 7424
law 12147
subst 12146 7424 5 3290 12148
mp 12142 12145 12149
mp 12128 12141 12150
= 12133 148
imp 12152 89
all 12153
imp 12154 89
imp 596 12155
imp 9063 12156
= 147 1961
imp 12158 89
all 12159
imp 12160 89
imp 108 12161
imp 6934 12162
all 12163
= 2513 112
imp 12165 89
all 12166
imp 12167 89
= 1926 148
imp 12169 89
all 12170
imp 12171 89
imp 108 12172
imp 12168 12173
all 12174
all 12175
spec 157 5 1310
spec 12176 5 12177
spec 12164 51 12178
spec 12157 1 12179
mp 1968 12180 2113
mp 596 12181 1310
mp 12124 12151 12182
intro 12183
gen 12184
gen 12185
mp 649 12119 12186
intro 12187
imp 529 596
all 12189
imp 639 12190
all 12191
imp 444 596
all 12193
ind 639
imp 4006 445
spec 447 5 1310
spec 12196 1 12197
mp 444 12198 1310
subst 2618 1 51 12199 2620
subst 596 51 1 12200 1813
intro 12201
gen 12202
mp 12194 12195 12203
= 5 3537
imp 12205 89
imp 4036 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 3962 12211
imp 3353 89
imp 3133 12213
all 12214
spec 591 17 1310
spec 12215 5 12216
spec 12212 1 12217
mp 529 12218 1310
mp 582 1310 1310
intro 12220
intro 12221
mp 584 1310 12222
intro 12223
dne 12224
subst 3519 5 581 12225 3521
spec 602 112 11634
imp 4036 596
spec 12228 1 1310
mp 580 1310 1310
intro 12230
intro 12231
mp 584 1310 12232
intro 12233
dne 12234
mp 580 12229 12235
mp 596 12227 12236
mp 750 12237 1310
subst 596 581 5 12226 12238
mp 238 1310 12239
intro 12240
gen 12241
mp 587 12219 12242
intro 12243
dne 12244
intro 12245
gen 12246
intro 12247
gen 12248
mp 12192 12204 12249
intro 12250
gen 12251
mp 642 12188 12252
intro 12253
+ 9544 1
= 12255 69
imp 12256 89
all 12257
imp 12258 89
= 234 9544
imp 12260 89
all 12261
imp 12262 89
= 12255 5
imp 12264 89
all 12265
imp 12266 89
imp 12267 596
imp 12263 12268
spec 2101 9544 2102
spec 12269 59 12270
= 51 9544
= 51 1
imp 12273 596
spec 110 51 1310
spec 12274 9544 12275
= 1 9544
refl 9544
law 12278
subst 12277 9544 51 9559 12279
mp 12272 12276 12280
mp 12263 12271 12281
= 12255 148
imp 12283 89
all 12284
imp 12285 89
imp 596 12286
imp 864 12287
= 6953 1961
imp 12289 89
all 12290
imp 12291 89
imp 108 12292
imp 750 12293
all 12294
spec 6968 5 6969
spec 12295 51 12296
spec 12288 1 12297
mp 238 12298 1310
mp 596 12299 1310
mp 12259 12282 12300
intro 12301
intro 12302
gen 12303
gen 12304
mp 604 12254 12305
intro 12306
imp 4042 89
= 112 2122
imp 12309 89
imp 2054 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
s 10600
= 7 12316
imp 12317 89
all 12318
imp 12319 89
* 1 12316
+ 12321 5
= 112 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 12320 12327
imp 12328 89
imp 12329 89
all 12330
imp 4572 89
all 12332
imp 12333 89
all 12334
spec 475 5 1310
spec 12335 1 12336
spec 473 112 12337
= 127 3403
imp 12339 89
imp 4176 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
spec 12343 1 1310
= 127 384
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 382 12351
imp 12352 89
= 396 319
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 317 12358
imp 12359 89
= 396 1106
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 1105 12365
imp 12366 89
imp 12360 12367
imp 1179 12368
all 12369
all 12370
= 169 1184
imp 12372 89
all 12373
imp 12374 89
+ 1189 17
= 127 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12375 12381
imp 12382 89
imp 12383 89
imp 12371 12384
imp 12385 89
imp 12386 89
imp 12353 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
spec 2052 17 1310
= 376 1857
imp 12394 89
all 12395
imp 12396 89
+ 4640 51
= 112 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12397 12403
imp 12404 89
* 400 127
s 12406
= 537 12407
imp 12408 89
all 12409
imp 12410 89
* 1 12407
+ 12412 535
= 259 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12411 12418
imp 12419 89
imp 1022 12420
imp 533 12421
all 12422
all 12423
imp 12424 12330
imp 12425 89
imp 12426 89
imp 12405 12427
imp 12428 89
spec 12390 5 1310
mp 12405 1310 1310
= 420 1445
imp 12432 89
all 12433
imp 12434 89
* 4679 259
s 12436
= 1101 12437
imp 12438 89
all 12439
imp 12440 89
* 1 12437
+ 12442 1099
= 396 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12441 12448
imp 12449 89
imp 5385 12450
imp 12435 12451
* 400 396
s 12453
= 2014 12454
imp 12455 89
all 12456
imp 12457 89
* 1 12454
+ 12459 2012
= 482 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12458 12465
imp 12466 89
imp 897 12467
imp 2179 12468
all 12469
spec 12470 5 1310
spec 12452 1 12471
= 2568 1383
imp 12473 89
all 12474
imp 12475 89
imp 5633 1265
imp 5893 12477
spec 1851 396 1853
spec 12478 477 12479
mp 533 12480 1310
spec 102 396 1310
mp 12476 12481 12482
mp 3357 12472 12483
mp 1022 12484 1310
intro 12485
intro 12486
gen 12487
gen 12488
mp 12424 1310 12489
mp 12329 12490 1310
intro 12491
mp 12426 12431 12492
intro 12493
mp 12429 12430 12494
intro 12495
mp 12392 12393 12496
intro 12497
mp 2054 1310 12498
* 3361 17
s 12500
= 399 12501
imp 12502 89
all 12503
imp 12504 89
* 1 12501
+ 12506 397
= 112 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12505 12512
imp 12513 89
= 217 12501
imp 12515 89
all 12516
imp 12517 89
+ 12506 127
= 112 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12518 12524
imp 12525 89
* 2140 112
s 12527
= 1279 12528
imp 12529 89
all 12530
imp 12531 89
* 1 12528
+ 12533 259
= 127 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
= 7 12528
imp 12542 89
all 12543
imp 12544 89
+ 12533 5
= 127 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12545 12551
imp 12552 89
imp 12553 4187
imp 12541 12554
* 2186 127
s 12556
= 169 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 17
= 259 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
= 7 12557
imp 12571 89
all 12572
imp 12573 89
+ 12562 5
= 259 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12574 12580
imp 12581 89
imp 12582 104
imp 12570 12583
all 12584
imp 5385 104
imp 5373 12586
all 12587
all 12588
= 482 348
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 346 12594
imp 12595 89
= 482 360
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 359 12601
imp 12602 89
imp 12603 104
imp 12596 12604
all 12605
all 12606
all 12607
spec 373 17 1310
spec 12608 5 12609
spec 12589 216 12610
spec 12585 112 12611
spec 12555 2122 12612
mp 12526 12613 1310
= 1279 260
imp 12615 89
all 12616
imp 12617 89
= 1294 477
imp 12619 89
all 12620
imp 12621 89
* 477 112
s 12623
= 7 12624
imp 12625 89
all 12626
imp 12627 89
* 1 12624
+ 12629 5
= 127 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12628 12635
imp 12636 89
= 485 12528
imp 12638 89
all 12639
imp 12640 89
+ 12533 483
= 127 12642
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 12641 12647
imp 12648 89
imp 12637 12649
imp 12622 12650
imp 3357 12421
all 12652
spec 12653 127 1310
spec 12651 1 12654
spec 92 216 1310
mp 12618 12655 12656
mp 12329 12657 1310
mp 12514 12614 12658
mp 12309 12499 12659
intro 12660
mp 12312 12346 12661
intro 12662
mp 12345 1310 12663
intro 12664
gen 12665
mp 12331 12338 12666
intro 12667
dne 12668
intro 12669
mp 517 1310 1310
intro 12671
intro 12672
mp 519 1310 12673
intro 12674
dne 12675
mp 517 12670 12676
intro 12677
mp 501 1310 1310
intro 12679
intro 12680
mp 519 1310 12681
intro 12682
dne 12683
mp 501 12678 12684
intro 12685
mp 520 1310 1310
intro 12687
intro 12688
mp 522 1310 12689
intro 12690
dne 12691
mp 520 12686 12692
intro 12693
mp 522 1310 5275
intro 12695
dne 12696
mp 391 12694 12697
intro 12698
mp 523 12699 1310
mp 12315 1310 12700
intro 12701
gen 12702
mp 525 1310 12703
intro 12704
dne 12705
mp 12308 1310 12706
intro 12707
gen 12708
mp 528 1310 12709
intro 12710
dne 12711
intro 12712
gen 12713
gen 12714
gen 12715
mp 592 12307 12716
intro 12717
imp 335 89
all 12719
+ 841 5
= 12721 17
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 359 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
* 193 5
spec 464 12732 1310
spec 12731 17 12733
imp 367 89
all 12735
imp 12736 89
spec 12735 1 1310
= 12721 259
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 359 12743
imp 12744 89
imp 12745 367
* 767 1
+ 12747 5
= 12748 396
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 4443 12753
imp 12754 89
imp 12755 4452
all 12756
= 328 482
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 317 12762
imp 12763 89
= 482 319
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 317 12769
imp 12770 89
imp 12764 12771
all 12772
all 12773
spec 469 112 1310
spec 12774 17 12775
spec 12757 5 12776
spec 12746 1 12777
mp 335 12778 1310
mp 326 12738 12779
intro 12780
mp 12737 1310 12781
intro 12782
gen 12783
mp 12720 12734 12784
intro 12785
dne 12786
gen 12787
gen 12788
gen 12789
mp 476 12718 12790
intro 12791
mp 317 1310 1310
intro 12793
intro 12794
mp 334 1310 12795
intro 12796
dne 12797
mp 317 1310 12798
mp 332 1310 1310
intro 12800
intro 12801
mp 334 1310 12802
intro 12803
dne 12804
spec 350 1 1310
= 259 1
+ 6818 17
= 12808 42
= 841 347
spec 66 313 1310
spec 12810 1 12811
refl 328
law 12813
subst 12809 327 318 12812 12814
= 1 12808
subst 12816 328 127 1310 12814
subst 12807 328 319 12815 12817
mp 320 12806 12818
intro 12819
mp 352 1310 12820
intro 12821
gen 12822
mp 331 12805 12823
intro 12824
dne 12825
mp 323 12799 12826
intro 12827
intro 12828
gen 12829
gen 12830
gen 12831
gen 12832
mp 470 12792 12833
intro 12834
= 298 168
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 297 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 463 12845
all 12846
= 7 168
imp 12848 89
all 12849
imp 12850 89
+ 10732 5
= 12852 0
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 12851 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
ind 463
+ 58 0
= 12864 0
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 452 12869
imp 12870 89
spec 12860 0 1310
* 193 0
+ 12873 0
= 12874 0
spec 12866 0 1310
* 6 0
+ 12877 0
= 12878 1
mul0 193
law 12880
add0 12873
law 12882
subst 12879 12873 0 12881 12883
mp 12875 12876 12884
intro 12885
mp 12868 11566 12886
intro 12887
mp 12871 12872 12888
intro 12889
mp 12862 12863 12890
+ 268 5
= 12892 280
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 9041 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
mp 457 1310 1310
intro 12903
intro 12904
mp 459 1310 12905
intro 12906
dne 12907
+ 10139 5
= 12909 216
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
imp 9128 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
= 6 280
imp 12920 89
= 4674 216
imp 12922 89
all 12923
imp 12924 89
+ 268 168
= 12926 280
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
spec 12917 6 1310
imp 1883 89
= 4680 5
imp 12936 89
all 12937
imp 12938 89
imp 12935 12939
imp 1265 12940
spec 210 6 1310
spec 12941 280 12942
mp 6052 12943 1310
mp 12921 12944 1310
mp 12925 1310 12945
+ 285 6
= 12947 168
spec 12928 1 1310
+ 265 168
= 12950 1
s 298
+ 265 17
s 12953
= 12954 193
refl 12952
law 12956
subst 12955 298 17 1310 12957
addS 285 5
law 12959
subst 12951 12952 168 12958 12960
mp 12948 12949 12961
intro 12962
mp 12930 12946 12963
intro 12964
mp 12933 12934 12965
intro 12966
mp 12919 1310 12967
intro 12968
+ 268 0
= 12970 280
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 6942 12975
imp 12976 89
spec 12917 0 1310
spec 452 112 1310
mp 6942 1310 12979
* 280 193
+ 12981 0
= 12982 168
spec 12972 193 1310
* 216 6
+ 12985 0
= 12986 1
+ 285 280
+ 265 216
= 12989 1
+ 64 1
+ 64 168
= 12991 12992
= 1 216
subst 11640 6 280 1310 11800
refl 280
law 12996
subst 12994 280 6 12995 12997
+ 58 6
refl 12999
law 13000
subst 12993 6 280 12998 13001
subst 12990 12947 168 12961 13002
mulS 280 1
law 13004
add0 12981
law 13006
subst 12987 12981 12988 13005 13007
subst 12987 12988 168 13003 13008
mp 12983 12984 13009
intro 13010
mp 12974 12980 13011
intro 13012
mp 12977 12978 13013
intro 13014
mp 12919 1310 13015
intro 13016
mp 12921 12969 13017
intro 13018
dne 13019
mp 12919 1310 13020
intro 13021
gen 13022
mp 456 12908 13023
intro 13024
dne 13025
intro 13026
mp 297 1310 1310
intro 13028
intro 13029
mp 459 1310 13030
intro 13031
dne 13032
mp 297 13027 13033
mp 12902 1310 13034
intro 13035
gen 13036
mp 462 1310 13037
intro 13038
dne 13039
intro 13040
gen 13041
mp 12847 12891 13042
gen 13043
mp 465 12835 13044
intro 13045
imp 97 452
spec 175 0 1310
spec 13047 1 13048
mp 97 13049 9023
gen 13050
mp 453 13046 13051
intro 13052
= 5 51
= 17 51
= 217 1857
imp 13056 89
all 13057
imp 13058 89
+ 4640 127
= 112 13060
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 13059 13065
imp 13066 89
= 112 1
imp 4648 13068
imp 13067 13069
= 169 1868
imp 13071 89
all 13072
imp 13073 89
+ 4606 17
= 127 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13074 13080
imp 13081 89
= 7 1868
imp 13083 89
all 13084
imp 13085 89
+ 4606 5
= 127 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13086 13092
imp 13093 89
imp 13094 104
imp 13082 13095
all 13096
= 396 348
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 346 13102
imp 13103 89
= 396 360
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 359 13109
imp 13110 89
imp 13111 104
imp 13104 13112
all 13113
all 13114
all 13115
spec 373 5 1310
spec 13116 1 13117
spec 371 0 13118
spec 13097 17 13119
spec 13070 51 13120
mp 432 13121 1310
mp 391 13122 1310
intro 13123
mp 432 1310 1310
intro 13125
intro 13126
mp 434 1310 13127
intro 13128
dne 13129
mp 432 13124 13130
intro 13131
mp 419 1310 1310
intro 13133
intro 13134
mp 434 1310 13135
intro 13136
dne 13137
mp 419 13132 13138
intro 13139
mp 435 1310 1310
intro 13141
intro 13142
mp 437 1310 13143
intro 13144
dne 13145
mp 435 13140 13146
intro 13147
mp 437 1310 5275
intro 13149
dne 13150
mp 391 13148 13151
intro 13152
mp 438 13153 1310
mp 13055 1310 13154
intro 13155
gen 13156
mp 440 1310 13157
intro 13158
dne 13159
mp 13054 1310 13160
intro 13161
gen 13162
mp 443 1310 13163
intro 13164
dne 13165
intro 13166
gen 13167
gen 13168
mp 448 13053 13169
intro 13170
+ 841 17
= 13172 259
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 346 13177
imp 13178 89
+ 6995 112
= 13180 396
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 6799 13185
imp 13186 89
= 7 6152
imp 13188 89
all 13189
imp 13190 89
+ 6995 5
= 13192 396
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 13191 13197
imp 13198 89
imp 13199 4012
imp 13187 13200
+ 7007 17
= 13202 482
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 6187 13207
imp 13208 89
= 7 6183
imp 13210 89
all 13211
imp 13212 89
+ 7007 5
= 13214 482
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 13213 13219
imp 13220 89
imp 13221 104
imp 13209 13222
all 13223
= 286 534
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 284 13229
imp 13230 89
= 298 534
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 297 13236
imp 13237 89
imp 13238 104
imp 13231 13239
all 13240
all 13241
spec 310 127 1310
spec 13242 312 13243
spec 13224 5 13244
spec 13201 1 13245
+ 6157 5
= 396 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13191 13252
imp 13253 89
imp 13254 13199
+ 7029 5
= 13256 482
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 888 13261
imp 13262 89
imp 897 13263
all 13264
= 534 319
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 317 13270
imp 13271 89
= 328 534
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 317 13277
imp 13278 89
imp 13272 13279
all 13280
all 13281
spec 339 127 1310
spec 13282 112 13283
spec 13265 17 13284
spec 13255 5 13285
mp 355 13286 1310
mp 13179 13246 13287
spec 13255 1 13285
mp 367 13289 1310
mp 12745 13288 13290
intro 13291
intro 13292
gen 13293
gen 13294
gen 13295
gen 13296
gen 13297
mp 374 13171 13298
intro 13299
mp 325 1310 12795
intro 13301
dne 13302
mp 317 1310 13303
spec 13174 1 1310
= 12808 1
subst 13306 319 127 6738 12815
mp 329 13305 13307
intro 13308
mp 13176 1310 13309
intro 13310
gen 13311
mp 322 6728 13312
intro 13313
dne 13314
mp 332 13304 13315
intro 13316
intro 13317
gen 13318
gen 13319
gen 13320
gen 13321
mp 340 13300 13322
intro 13323
imp 270 89
all 13325
= 266 12953
= 7376 3630
= 127 112
imp 13328 13329
= 3610 13
= 259 5
imp 13331 13332
all 13333
spec 46 112 1310
spec 13334 17 13335
spec 13330 265 13336
+ 10600 127
= 13338 1
= 396 1
+ 10139 112
+ 10600 112
= 13341 13342
imp 709 4012
imp 121 13344
spec 214 5 1310
spec 13345 1 13346
= 420 260
imp 13348 89
all 13349
imp 13350 89
= 217 477
imp 13352 89
all 13353
imp 13354 89
+ 554 112
= 13356 396
+ 10139 127
= 13358 396
imp 13359 204
imp 13357 13360
imp 13355 13361
= 1279 1383
imp 13363 89
all 13364
imp 13365 89
+ 1183 127
= 13367 482
* 477 1
+ 13369 259
= 13370 482
imp 13371 204
imp 13368 13372
imp 13366 13373
all 13374
= 1294 1445
imp 13376 89
all 13377
imp 13378 89
+ 1384 259
= 13380 534
* 1383 1
+ 13382 17
= 13383 534
imp 13384 204
imp 13381 13385
imp 13379 13386
all 13387
all 13388
= 217 1515
imp 13390 89
all 13391
imp 13392 89
+ 1446 112
= 13394 998
* 1445 1
+ 13396 17
= 13397 998
imp 13398 204
imp 13395 13399
imp 13393 13400
all 13401
all 13402
all 13403
= 266 1437
= 269 1437
imp 13406 204
imp 13405 13407
imp 264 13408
all 13409
all 13410
all 13411
all 13412
spec 278 259 1310
spec 13413 127 13414
spec 13404 17 13415
spec 13389 112 13416
spec 13375 1 13417
spec 13362 5 13418
mp 13351 13419 1310
mp 270 13420 1310
mp 267 13421 1310
mp 108 13347 13422
= 1279 477
imp 13424 89
all 13425
imp 13426 89
= 13338 396
= 13341 396
imp 13429 709
imp 13428 13430
imp 13427 13431
= 1294 1383
imp 13433 89
all 13434
imp 13435 89
+ 1183 259
= 13437 482
+ 13369 127
= 13439 482
imp 13440 204
imp 13438 13441
imp 13436 13442
all 13443
= 1502 1445
imp 13445 89
all 13446
imp 13447 89
+ 1384 396
= 13449 534
imp 13450 13385
imp 13448 13451
all 13452
all 13453
spec 13404 112 13415
spec 13454 17 13455
spec 13444 5 13456
spec 13432 1 13457
mp 264 13458 1310
mp 267 13459 1310
mp 270 13460 1310
mp 204 13423 13461
subst 3519 5 1 13462 3521
subst 2618 1 5 13463 2620
refl 12953
law 13465
subst 13343 5 1 13464 13466
= 1 13356
refl 269
law 13469
subst 13468 269 259 1310 13470
subst 13340 269 12953 13467 13471
subst 13339 259 12953 13472 1310
mp 13327 13337 13473
mp 4186 1310 13474
intro 13475
gen 13476
mp 13326 1310 13477
intro 13478
dne 13479
mp 37 1310 13480
intro 13481
gen 13482
mp 289 1310 13483
intro 13484
dne 13485
intro 13486
mp 302 1310 1310
intro 13488
intro 13489
mp 304 1310 13490
intro 13491
dne 13492
mp 302 13487 13493
intro 13494
mp 304 1310 13030
intro 13496
dne 13497
mp 297 13495 13498
intro 13499
mp 305 13500 1310
intro 13501
mp 290 1310 1310
intro 13503
intro 13504
mp 292 1310 13505
intro 13506
dne 13507
mp 290 13502 13508
intro 13509
mp 284 1310 1310
intro 13511
intro 13512
mp 292 1310 13513
intro 13514
dne 13515
mp 284 13510 13516
intro 13517
mp 293 13518 1310
intro 13519
intro 13520
gen 13521
gen 13522
gen 13523
gen 13524
mp 311 13324 13525
intro 13526
s 13338
+ 13528 1
= 13529 13338
imp 13530 89
all 13531
imp 13532 89
spec 181 266 1310
+ 13356 1
= 13535 13338
imp 13536 89
all 13537
imp 13538 89
= 13529 13356
imp 13540 89
all 13541
imp 13542 89
+ 12623 259
s 13544
+ 13545 1
* 477 17
+ 13547 127
= 13546 13548
imp 13549 89
all 13550
imp 13551 89
+ 13548 1
= 13553 5
imp 13554 89
all 13555
imp 13556 89
= 13546 5
imp 13558 89
all 13559
imp 13560 89
imp 13557 13561
imp 13552 13562
* 1383 127
+ 13564 396
s 13565
+ 13566 1
= 13567 17
imp 13568 89
all 13569
imp 13570 89
= 13567 5
imp 13572 89
all 13573
imp 13574 89
imp 108 13575
imp 13571 13576
all 13577
s 266
spec 125 13579 1310
spec 13578 269 13580
spec 13563 266 13581
+ 10600 260
+ 13583 1
= 13584 13356
imp 13585 89
all 13586
imp 13587 89
= 13529 13583
imp 13589 89
all 13590
imp 13591 89
+ 12623 477
= 13546 13593
imp 13594 89
all 13595
imp 13596 89
+ 13593 1
= 13598 5
imp 13599 89
all 13600
imp 13601 89
imp 13602 13561
imp 13597 13603
spec 13578 12989 13580
spec 13604 269 13605
+ 10600 216
+ 13607 1
= 13608 13583
imp 13609 89
all 13610
imp 13611 89
= 13529 13607
imp 13613 89
all 13614
imp 13615 89
+ 12623 260
= 13546 13617
imp 13618 89
all 13619
imp 13620 89
+ 13617 1
= 13622 5
imp 13623 89
all 13624
imp 13625 89
imp 13626 13561
imp 13621 13627
+ 265 280
spec 13578 13629 13580
spec 13628 12989 13630
= 13579 13629
= 13528 1
imp 13633 13561
spec 110 13579 1310
spec 13634 13629 13635
= 1 13607
addS 265 112
law 13638
refl 13629
law 13640
subst 13637 13629 13579 13639 13641
mp 13632 13636 13642
mp 13616 13631 13643
+ 10600 1
= 13645 10600
imp 13646 89
all 13647
imp 13648 89
+ 12623 1
= 13650 12623
imp 13651 89
all 13652
imp 13653 89
+ 12623 5
= 13622 13655
imp 13656 89
all 13657
imp 13658 89
imp 1680 13659
imp 13654 13660
+ 13564 1
= 13662 13564
imp 13663 89
all 13664
imp 13665 89
+ 13564 17
+ 13667 1
+ 13564 5
= 13668 13669
imp 13670 89
all 13671
imp 13672 89
imp 108 13673
imp 13666 13674
all 13675
+ 5137 1
= 13677 112
imp 13678 89
all 13679
imp 13680 89
+ 5137 17
+ 13682 1
= 13683 135
imp 13684 89
all 13685
imp 13686 89
imp 108 13687
imp 13681 13688
all 13689
all 13690
spec 144 265 1310
spec 13691 265 13692
spec 13676 280 13693
spec 13661 216 13694
spec 92 265 1310
mp 13649 13695 13696
mp 264 13697 1310
mp 13612 13644 13698
mp 13592 13606 13699
+ 554 1
= 13701 13356
imp 13702 89
all 13703
imp 13704 89
= 13584 554
imp 13706 89
all 13707
imp 13708 89
= 13598 13547
imp 13710 89
all 13711
imp 13712 89
+ 13547 1
= 13714 5
imp 13715 89
all 13716
imp 13717 89
imp 13718 13602
imp 13713 13719
+ 13564 1383
+ 13721 1
= 13722 17
imp 13723 89
all 13724
imp 13725 89
= 13722 5
imp 13727 89
all 13728
imp 13729 89
imp 108 13730
imp 13726 13731
all 13732
spec 125 12989 1310
spec 13733 268 13734
spec 13720 269 13735
* 260 168
+ 13737 1
= 13738 554
imp 13739 89
all 13740
imp 13741 89
= 13584 13737
imp 13743 89
all 13744
imp 13745 89
* 477 280
= 13598 13747
imp 13748 89
all 13749
imp 13750 89
+ 13747 1
= 13752 5
imp 13753 89
all 13754
imp 13755 89
imp 13756 13602
imp 13751 13757
spec 13733 12985 13734
spec 13758 268 13759
= 12989 12985
= 13583 1
imp 13762 13602
spec 110 12989 1310
spec 13763 12985 13764
= 1 13737
mulS 216 5
law 13767
refl 12985
law 13769
subst 13766 12985 12989 13768 13770
mp 13761 13765 13771
mp 13746 13760 13772
= 13752 1183
imp 13774 89
all 13775
imp 13776 89
imp 1265 13777
imp 12622 13778
= 1502 1383
imp 13780 89
all 13781
imp 13782 89
* 1383 17
+ 13784 1
= 13785 1384
imp 13786 89
all 13787
imp 13788 89
imp 108 13789
imp 13783 13790
all 13791
= 1685 112
imp 13793 89
all 13794
imp 13795 89
* 1445 17
+ 13797 1
= 13798 148
imp 13799 89
all 13800
imp 13801 89
imp 108 13802
imp 13796 13803
all 13804
all 13805
spec 157 216 1310
spec 13806 216 13807
spec 13792 6 13808
spec 13779 1 13809
mp 12618 13810 12656
mp 186 13811 1310
mp 13742 13773 13812
mp 13709 13736 13813
= 269 269
spec 13703 17 1310
mp 13815 13816 13470
intro 13817
mp 13705 13814 13818
mp 13588 13700 13819
mp 13543 13582 13820
= 269 266
= 13356 1
imp 13823 13557
spec 110 269 1310
spec 13824 266 13825
= 1 13338
refl 266
law 13828
subst 13827 266 259 1310 13829
subst 13823 259 266 13830 1310
mp 13822 13826 13831
mp 13539 13821 13832
mp 13533 13534 13833
intro 13834
imp 204 89
spec 257 1 1310
spec 256 5 13837
mp 13836 13838 1310
mp 186 13835 13839
intro 13840
dne 13841
intro 13842
intro 13843
intro 13844
gen 13845
gen 13846
gen 13847
gen 13848
gen 13849
gen 13850
mp 279 13527 13851
intro 13852
imp 2618 89
spec 209 5 9250
imp 717 709
spec 206 5 1310
spec 13856 1 13857
mp 200 13858 1310
mp 204 13855 13859
spec 12143 1 12144
subst 2618 1 5 1310 2620
mp 104 13861 13862
mp 108 1310 13863
intro 13864
mp 13854 13860 13865
intro 13866
gen 13867
gen 13868
mp 258 13853 13869
intro 13870
+ 10066 1
= 13872 148
imp 13873 89
all 13874
imp 13875 89
= 240 10066
imp 13877 89
all 13878
imp 13879 89
= 1139 5701
imp 13881 89
all 13882
imp 13883 89
+ 5701 1
= 13885 5
imp 13886 89
all 13887
imp 13888 89
= 1139 5
imp 13890 89
all 13891
imp 13892 89
imp 13889 13893
imp 13884 13894
= 3447 17
imp 13896 89
all 13897
imp 13898 89
= 3447 5
imp 13900 89
all 13901
imp 13902 89
imp 108 13903
imp 13899 13904
all 13905
spec 125 9364 1310
spec 13906 2828 13907
spec 13895 70 13908
+ 146 51
+ 13910 1
= 13911 10066
imp 13912 89
all 13913
imp 13914 89
= 240 13910
imp 13916 89
all 13917
imp 13918 89
+ 1137 51
= 1139 13920
imp 13921 89
all 13922
imp 13923 89
+ 13920 1
= 13925 5
imp 13926 89
all 13927
imp 13928 89
imp 13929 13893
imp 13924 13930
+ 148 51
spec 13906 13932 13907
spec 13931 2828 13933
= 9364 13932
= 239 1
imp 13936 13893
spec 110 9364 1310
spec 13937 13932 13938
= 1 13910
= 13910 1
spec 10257 51 10258
= 13910 9992
refl 13932
law 13944
subst 13943 148 8039 8772 13945
subst 13941 9591 9384 13942 13946
subst 13940 13932 9384 13947 13945
+ 4478 51
= 1 13949
= 13949 1
+ 4478 0
s 13952
= 13953 193
add0 8039
law 13955
refl 9597
law 13957
subst 13954 9596 8039 13956 13958
addS 8039 0
law 13960
subst 13951 9597 11937 13959 13961
refl 9591
law 13963
subst 13950 9591 11937 13962 13964
= 239 193
refl 9364
law 13967
subst 13966 148 8039 8772 13968
subst 13936 11937 9591 13965 13969
subst 13936 9591 9384 13942 13970
subst 13936 9384 13932 13948 13971
mp 13935 13939 13972
mp 13919 13934 13973
+ 146 17
+ 13975 1
= 13976 10066
imp 13977 89
all 13978
imp 13979 89
= 13911 13975
imp 13981 89
all 13982
imp 13983 89
+ 1137 112
= 13925 13985
imp 13986 89
all 13987
imp 13988 89
+ 13985 1
= 13990 5
imp 13991 89
all 13992
imp 13993 89
imp 13994 13929
imp 13989 13995
+ 3445 51
+ 13997 1
= 13998 17
imp 13999 89
all 14000
imp 14001 89
= 13998 5
imp 14003 89
all 14004
imp 14005 89
imp 108 14006
imp 14002 14007
all 14008
+ 148 5
spec 125 13932 1310
spec 14009 14010 14011
spec 13996 2828 14012
= 147 146
imp 14014 89
all 14015
imp 14016 89
+ 1137 1
= 14018 1137
imp 14019 89
all 14020
imp 14021 89
+ 1137 5
= 13925 14023
imp 14024 89
all 14025
imp 14026 89
imp 596 14027
imp 14022 14028
+ 3445 1
= 14030 3445
imp 14031 89
all 14032
imp 14033 89
+ 3445 17
+ 14035 1
+ 3445 5
= 14036 14037
imp 14038 89
all 14039
imp 14040 89
imp 108 14041
imp 14034 14042
all 14043
* 482 259
+ 14045 1
= 14046 112
imp 14047 89
all 14048
imp 14049 89
+ 14045 17
+ 14051 1
= 14052 135
imp 14053 89
all 14054
imp 14055 89
imp 108 14056
imp 14050 14057
all 14058
all 14059
spec 144 148 1310
spec 14060 148 14061
spec 14044 51 14062
spec 14029 5 14063
spec 92 148 1310
mp 14017 14064 14065
mp 238 14066 1310
mp 13984 14013 14067
= 14010 2828
= 13975 1
imp 14070 13994
spec 110 14010 1310
spec 14071 2828 14072
= 1 10066
subst 14074 2828 10389 10539 10537
+ 8039 5
spec 10257 5 10258
= 13975 42
refl 14010
law 14079
subst 14078 148 8039 8772 14080
subst 14070 14076 10389 14077 14081
subst 14070 10389 2828 14075 14082
mp 14069 14073 14083
mp 13980 14068 14084
mp 13915 13974 14085
mp 13880 13909 14086
= 13885 1961
imp 14088 89
all 14089
imp 14090 89
imp 121 14091
imp 2175 14092
= 13714 3548
imp 14094 89
all 14095
imp 14096 89
imp 108 14097
imp 1624 14098
all 14099
= 13785 148
imp 14101 89
all 14102
imp 14103 89
imp 108 14104
imp 1506 14105
all 14106
all 14107
spec 157 280 1310
spec 14108 17 14109
spec 14100 5 14110
spec 14093 1 14111
mp 221 14112 1310
mp 108 14113 1310
mp 13876 14087 14114
intro 14115
intro 14116
intro 14117
gen 14118
gen 14119
gen 14120
gen 14121
mp 251 13871 14122
intro 14123
+ 216 17
+ 14125 1
= 14126 135
imp 14127 89
all 14128
imp 14129 89
= 223 14125
imp 14131 89
all 14132
imp 14133 89
+ 3595 1
+ 260 112
= 14135 14136
imp 14137 89
all 14138
imp 14139 89
+ 14136 1
= 14141 5
imp 14142 89
all 14143
imp 14144 89
= 14135 5
imp 14146 89
all 14147
imp 14148 89
imp 14145 14149
imp 14140 14150
+ 1141 1
= 14152 17
imp 14153 89
all 14154
imp 14155 89
= 14152 5
imp 14157 89
all 14158
imp 14159 89
imp 108 14160
imp 14156 14161
all 14162
+ 280 5
s 135
spec 125 14165 1310
spec 14163 14164 14166
spec 14151 25 14167
= 14165 14164
= 222 1
imp 14170 14149
spec 110 14165 1310
spec 14171 14164 14172
= 1 14125
s 128
= 217 14175
spec 11 112 1310
spec 14176 5 14177
refl 14164
law 14179
subst 14174 14164 14165 14178 14180
mp 14169 14173 14181
mp 14134 14168 14182
= 14141 3681
imp 14184 89
all 14185
imp 14186 89
imp 121 14187
imp 2175 14188
+ 477 17
+ 14190 1
= 14191 846
imp 14192 89
all 14193
imp 14194 89
imp 108 14195
imp 1624 14196
all 14197
+ 1383 17
+ 14199 1
= 14200 135
imp 14201 89
all 14202
imp 14203 89
imp 108 14204
imp 1506 14205
all 14206
all 14207
spec 144 280 1310
spec 14208 17 14209
spec 14198 5 14210
spec 14189 1 14211
mp 221 14212 1310
mp 108 14213 1310
mp 14130 14183 14214
intro 14215
intro 14216
gen 14217
gen 14218
gen 14219
gen 14220
mp 233 14124 14221
intro 14222
spec 1851 1 1853
spec 9017 5 14224
spec 4959 1 4960
mp 108 14226 1310
mp 187 14227 1310
mp 186 14225 14228
mp 204 14229 1310
mp 6089 6090 14230
intro 14231
dne 14232
intro 14233
intro 14234
gen 14235
gen 14236
mp 215 14223 14237
intro 14238
mp 192 11510 1310
spec 219 1 1310
+ 216 5
= 14242 1
= 1 133
refl 135
law 14245
subst 14244 135 17 1310 14246
subst 4190 17 135 14247 4198
= 14242 128
+ 51 3630
+ 112 193
+ 127 6
= 1 14252
= 14252 1
+ 127 1887
= 14255 1
+ 51 3681
= 14257 234
spec 7817 1 7818
refl 3661
law 14260
subst 14258 113 3630 14259 14261
+ 127 234
+ 51 128
= 14263 14264
spec 7829 51 7830
spec 14265 1 14266
subst 14256 3661 14250 14262 14267
= 14252 128
refl 14251
law 14270
subst 14269 193 234 10011 14271
subst 14254 3660 14250 14268 14272
subst 14253 14251 14250 14273 14271
+ 3604 1
+ 3658 5
= 14276 1
+ 3658 1
= 14278 14264
spec 9419 112 9420
spec 14279 1 14280
subst 14277 3661 14250 14262 14281
= 14242 13
refl 420
law 14284
subst 14283 280 3604 8418 14285
subst 14243 14275 14250 14282 14286
subst 14243 14250 14251 14274 14287
subst 14249 193 5 10749 14288
subst 14243 135 17 14248 14289
mp 9012 14241 14290
intro 14291
mp 221 1310 14292
intro 14293
gen 14294
mp 196 14240 14295
intro 14296
dne 14297
mp 9015 1310 14298
intro 14299
= 112 113
subst 14301 0 1 2621 3328
subst 13068 25 5 1310 14302
mp 37 1310 14303
intro 14304
dne 14305
mp 9015 1310 14306
intro 14307
mp 192 14300 14308
intro 14309
dne 14310
mp 9015 1310 14311
intro 14312
gen 14313
mp 107 1310 14314
intro 14315
dne 14316
intro 14317
intro 14318
gen 14319
gen 14320
mp 211 14239 14321
intro 14322
imp 186 89
= 8 168
imp 14325 89
all 14326
imp 14327 89
imp 14324 14328
all 14329
imp 206 14330
all 14331
imp 97 89
imp 14333 11539
all 14334
ind 206
mp 97 1310 9023
intro 14337
dne 14338
intro 14339
gen 14340
mp 14335 14336 14341
= 25 280
imp 14343 89
all 14344
imp 14345 89
spec 175 1 1310
spec 174 17 14347
imp 11597 754
spec 14349 1 1310
= 217 6
imp 14351 89
all 14352
imp 14353 89
imp 930 14354
spec 175 17 1310
spec 14355 1 14356
mp 121 14357 1310
subst 1428 193 5 10749 14358
mp 9015 1310 14359
intro 14360
mp 717 14350 14361
mp 709 14348 14362
subst 11593 193 5 10749 14363
mp 14346 1310 14364
intro 14365
gen 14366
mp 196 14240 14367
intro 14368
dne 14369
mp 14328 1310 14370
intro 14371
spec 97 6 1310
subst 11522 0 1 2621 14373
mp 14328 1310 14374
intro 14375
mp 192 14372 14376
intro 14377
dne 14378
intro 14379
gen 14380
intro 14381
gen 14382
mp 14332 14342 14383
mp 207 14323 14384
intro 14385
= 193 0
imp 14387 89
= 6 193
imp 14389 89
all 14390
imp 14391 89
imp 14388 14392
imp 198 14393
all 14394
= 0 0
imp 14396 89
= 0 193
imp 14398 89
all 14399
imp 14400 89
imp 14397 14401
ind 198
mp 14396 1310 12079
intro 14404
dne 14405
intro 14406
mp 14402 14403 14407
= 193 193
spec 14390 1 1310
refl 193
law 14411
mp 14409 14410 14412
intro 14413
intro 14414
intro 14415
gen 14416
mp 14395 14408 14417
mp 199 14386 14418
intro 14419
mp 186 14225 1310
spec 110 1 1310
spec 109 5 14422
subst 3519 5 1 1310 3521
mp 2618 14423 14424
mp 204 14421 14425
mp 6089 6090 14426
intro 14427
intro 14428
gen 14429
gen 14430
mp 190 14420 14431
intro 14432
nz 1
law 14434
+ 5 193
= 14436 1897
+ 1 6
= 14438 9997
= 6 0
imp 14439 14440
+ 1 168
= 14442 13
= 168 5
imp 14443 14444
all 14445
spec 46 193 1310
spec 14446 0 14447
spec 14441 5 14448
+ 17 6
= 14450 1
= 1 1899
refl 1897
law 14453
subst 14452 1897 5 1903 14454
subst 9967 5 1897 14455 1310
+ 17 1887
= 14457 1
+ 17 234
= 14459 9976
spec 7671 51 7672
spec 14460 1 14461
subst 14458 8872 9964 9974 14462
= 14450 25
refl 14436
law 14465
subst 14464 193 234 10011 14466
subst 14451 8871 9964 14463 14467
subst 14451 9964 7 9986 14468
subst 14451 7 1897 14456 14469
mp 14437 14449 14470
mp 14387 14435 14471
mp 89 1310 14472
intro 14473
gen 14474
mp 179 1310 14475
intro 14476
dne 14477
intro 14478
gen 14479
mp 182 14433 14480
intro 14481
spec 11810 1 1310
= 14164 193
= 1 135
refl 25
law 14486
subst 14485 25 5 1310 14487
subst 3519 5 25 14488 3521
= 14164 1
+ 51 42
s 25
= 1 14165
= 14165 1
+ 42 51
+ 5 112
+ 14496 51
= 14497 1
+ 1 3602
spec 8873 17 8875
+ 1 1894
+ 5 3634
= 14502 8
refl 14501
law 14504
subst 14503 1894 3602 3633 14505
+ 14496 1
= 14507 7669
spec 22 17 7372
spec 14508 51 14509
subst 14498 14501 14499 14506 14510
subst 14498 14499 14491 14500 14511
s 42
= 1 14497
+ 42 0
s 14515
+ 14496 0
s 14517
= 14518 193
add0 42
law 14520
refl 14516
law 14522
subst 14519 14515 42 14521 14523
addS 42 0
law 14525
subst 14498 14516 14513 14524 14526
refl 14495
law 14528
subst 14514 14495 14513 14527 14529
= 14165 193
spec 3631 1 3632
refl 14492
law 14533
subst 14531 25 42 14532 14534
subst 14494 14513 14495 14530 14535
subst 14494 14495 14491 14512 14536
subst 14493 14492 14491 14537 14534
+ 3604 5
= 14539 1
+ 51 135
= 14541 234
refl 9976
law 14543
subst 14542 25 42 14532 14544
= 14275 3661
spec 9419 17 9420
spec 14546 1 14547
subst 14540 9976 14491 14545 14548
= 14164 13
refl 169
law 14551
subst 14550 168 3602 3648 14552
subst 14490 9975 14491 14549 14553
subst 14490 14491 14492 14538 14554
subst 14484 25 5 14489 14555
mp 170 14483 14556
intro 14557
mp 11812 1310 14558
intro 14559
gen 14560
mp 107 1310 14561
intro 14562
dne 14563
intro 14564
gen 14565
gen 14566
mp 176 14482 14567
intro 14568
spec 130 1 1310
+ 113 5
= 14571 18
= 3682 113
= 3681 112
imp 14573 14574
= 5540 8
= 1284 5
imp 14576 14577
all 14578
spec 40 113 1310
spec 14579 17 14580
spec 14575 5 14581
+ 3681 17
= 14583 1
+ 1 14496
+ 133 5
= 1 14586
= 14586 1
+ 3597 5
= 14589 1
+ 5 3630
spec 32 112 7687
+ 17 3681
= 14593 25
refl 7669
law 14595
subst 14594 113 3630 14259 14596
+ 3597 1
+ 17 128
= 14598 14599
spec 7329 112 7330
spec 14600 1 14601
subst 14590 7669 14591 14597 14602
subst 14590 14591 14585 14592 14603
= 14586 13
spec 7817 5 7818
refl 159
law 14607
subst 14605 135 14496 14606 14608
subst 14588 14507 14585 14604 14609
subst 14587 159 14585 14610 14608
+ 3630 5
+ 5 127
+ 14613 17
= 14614 1
+ 1 135
+ 5 133
= 14617 8
refl 14616
law 14619
subst 14618 135 14496 14606 14620
+ 14613 1
= 14622 3664
spec 22 112 7372
spec 14623 5 14624
subst 14615 14616 14585 14621 14625
= 14583 42
refl 14571
law 14628
subst 14627 113 3630 14259 14629
subst 14584 14612 14585 14626 14630
subst 14584 14585 159 14611 14631
subst 14584 159 18 1310 14632
mp 14572 14582 14633
mp 114 14570 14634
intro 14635
mp 132 1310 14636
intro 14637
gen 14638
mp 162 1310 14639
intro 14640
dne 14641
intro 14642
gen 14643
gen 14644
gen 14645
mp 167 14569 14646
intro 14647
= 14018 146
imp 14649 89
all 14650
imp 14651 89
= 14030 1137
imp 14653 89
all 14654
imp 14655 89
+ 8039 2657
+ 1137 14657
= 14658 146
spec 14654 14657 1310
+ 4478 64
+ 3445 14661
= 14662 581
= 1 1299
refl 846
law 14665
subst 14664 846 127 1310 14666
subst 6735 127 846 14667 6737
* 1299 5
+ 4478 14669
+ 3445 14670
* 1299 1
= 14671 14672
= 1 3681
refl 113
law 14675
subst 14674 113 17 1310 14676
subst 4190 17 113 14677 4198
= 14671 1
+ 8039 1033
+ 2122 14680
+ 64 14681
* 846 113
* 1299 3681
= 1 14684
= 14684 1
+ 5 259
* 14687 3630
+ 17 396
* 14689 14613
= 14690 1
+ 64 8039
+ 2122 1033
+ 14692 14693
+ 8063 4478
+ 397 4386
+ 14695 14696
= 14697 1
+ 8039 14693
+ 64 14699
+ 4478 14696
+ 8063 14701
= 14702 8081
+ 4478 7299
+ 397 9404
= 14704 14705
spec 10419 2122 10420
spec 14706 1033 14707
refl 14700
law 14709
subst 14703 14699 14681 14708 14710
+ 14695 1
+ 8063 9404
= 14712 14713
spec 8191 8039 8192
spec 14714 14693 14715
subst 14698 14700 14682 14711 14716
* 5 3630
* 259 3630
+ 14718 14719
* 17 14613
* 396 14613
+ 14721 14722
= 14723 1
+ 14692 14719
+ 14695 14722
= 14726 14712
= 14722 1
+ 2121 1137
+ 1973 3445
= 14730 1
+ 2122 1137
+ 397 3445
= 14733 7299
spec 7900 112 7901
refl 14732
law 14736
subst 14734 1137 1033 14735 14737
+ 1 3445
= 14730 14739
refl 14729
law 14741
subst 14740 2121 2122 7902 14742
subst 14731 14732 14693 14738 14743
* 396 8
+ 1973 7899
= 14745 14746
* 482 8
+ 1985 10563
= 14748 14749
all 14750
spec 74 259 1310
spec 14751 1 14752
spec 14747 112 14753
subst 14728 14729 14693 14744 14754
refl 14725
law 14756
subst 14727 14719 14693 14755 14757
+ 1 14722
= 14723 14759
= 14721 1
+ 59 8039
+ 69 4478
= 14763 10256
refl 14762
law 14765
subst 14764 59 64 9464 14766
spec 7441 1 7442
spec 72 112 14768
subst 14761 14762 14692 14767 14769
refl 14720
law 14771
subst 14760 14718 14692 14770 14772
subst 14724 14725 14694 14758 14773
* 14689 1
+ 70 7899
= 14775 14776
* 135 1
+ 690 59
= 14778 14779
all 14780
spec 80 5 1310
spec 14781 259 14782
spec 14777 3630 14783
subst 14691 14720 14694 14774 14784
subst 14691 14694 14682 14717 14785
* 14687 113
* 14689 3681
= 14788 14775
refl 14787
law 14790
subst 14789 113 3630 14259 14791
* 1 3681
= 14684 14793
spec 7533 5 7534
refl 14683
law 14796
subst 14794 846 14687 14795 14797
subst 14686 14787 14688 14792 14798
subst 14686 14688 14682 14786 14799
subst 14685 14683 14682 14800 14797
+ 2122 8039
+ 64 14802
+ 1033 14803
+ 397 4478
+ 8063 14805
+ 4386 14806
= 14807 1
+ 1033 14802
+ 64 14809
+ 4386 14805
+ 8063 14811
= 14812 8081
= 14811 1
+ 1033 8039
+ 2122 14815
+ 4386 4478
+ 397 14817
= 14818 7299
+ 4386 1
+ 1 4386
= 14820 14821
spec 15 1033 1310
spec 14822 8039 14823
refl 14816
law 14825
subst 14819 14815 14680 14824 14826
+ 4386 7299
+ 397 14820
= 14828 14829
+ 4413 8
+ 4413 1
+ 5 14832
= 14831 14833
all 14834
spec 34 1033 1310
spec 14835 2122 14836
spec 14830 8039 14837
subst 14814 14816 14681 14827 14838
refl 14810
law 14840
subst 14813 14809 14681 14839 14841
+ 4386 8081
+ 8063 14820
= 14843 14844
spec 14835 64 14836
spec 14845 14802 14846
subst 14808 14810 14682 14842 14847
* 846 1
+ 8039 14849
+ 1033 14850
+ 4386 14670
= 14852 14820
= 14670 1
+ 64 2122
+ 8039 14855
+ 8063 397
+ 4478 14857
= 14858 1
+ 8039 2122
+ 64 14860
+ 4478 397
+ 8063 14862
= 14863 8081
spec 10257 2122 10258
refl 14861
law 14866
subst 14864 14860 14802 14865 14867
+ 4478 8081
= 14869 14713
spec 10419 64 10420
spec 14870 2122 14871
subst 14859 14861 14803 14868 14872
= 14670 9404
= 14669 1
* 14687 1
* 14689 5
= 14877 1
+ 59 2121
+ 69 1973
= 14880 1
+ 64 2121
+ 8063 1973
= 14883 8081
refl 14882
law 14885
subst 14884 2121 2122 7902 14886
= 14880 7906
refl 14879
law 14889
subst 14888 59 64 9464 14890
subst 14881 14882 14855 14887 14891
spec 14777 1 14783
subst 14878 14879 14855 14892 14893
= 14669 64
refl 14849
law 14896
subst 14895 846 14687 14795 14897
subst 14875 14876 14855 14894 14898
refl 14850
law 14900
subst 14874 14849 14855 14899 14901
subst 14854 14856 14803 14873 14902
refl 14851
law 14904
subst 14853 14850 14803 14903 14905
+ 1 14670
= 14671 14907
+ 1137 14850
refl 14909
law 14910
subst 14908 1137 1033 14735 14911
subst 14679 14851 14804 14906 14912
subst 14679 14804 14682 14848 14913
subst 14679 14682 14683 14801 14914
subst 14673 113 17 14678 14915
subst 14663 846 127 14668 14916
mp 14659 14660 14917
intro 14918
mp 14656 1310 14919
intro 14920
gen 14921
mp 116 1310 14922
intro 14923
dne 14924
mp 14652 1310 14925
intro 14926
gen 14927
mp 131 1310 14928
intro 14929
dne 14930
intro 14931
intro 14932
gen 14933
gen 14934
gen 14935
gen 14936
mp 158 14648 14937
intro 14938
+ 3594 1
= 14940 133
imp 14941 89
all 14942
imp 14943 89
+ 1140 1
= 14945 3594
imp 14946 89
all 14947
imp 14948 89
+ 3594 8
= 14950 133
spec 14947 8 1310
+ 1140 18
= 14953 3630
+ 1299 1
= 14953 14955
= 14953 1
+ 5 3655
+ 1 14958
+ 846 113
+ 1299 3681
= 1 14961
= 14961 1
+ 14687 3630
+ 14689 14613
= 14965 1
+ 1 3655
+ 5 14967
spec 32 3655 7687
+ 259 3630
+ 5 14970
+ 396 14613
+ 17 14972
= 14973 25
= 14972 1
+ 1 3594
+ 5 1140
= 14977 8
spec 7533 112 7534
refl 14976
law 14980
subst 14978 3594 3655 14979 14981
+ 482 8
+ 5 2568
= 14983 14984
all 14985
spec 34 259 1310
spec 14986 1 14987
spec 3622 112 14988
subst 14975 14976 14967 14982 14989
refl 14971
law 14991
subst 14974 14970 14967 14990 14992
+ 14689 1
+ 17 2545
= 14994 14995
spec 7329 259 7330
spec 14996 3630 14997
subst 14966 14971 14968 14993 14998
subst 14966 14968 14959 14969 14999
+ 14687 113
+ 14689 3681
= 15002 14994
refl 15001
law 15004
subst 15003 113 3630 14259 15005
+ 1 3681
= 14961 15007
refl 14960
law 15009
subst 15008 846 14687 14795 15010
subst 14963 15001 14964 15006 15011
subst 14963 14964 14959 15000 15012
subst 14962 14960 14959 15013 15010
+ 3655 13
+ 127 396
+ 15016 7382
= 15017 1
+ 1 14687
+ 112 15019
+ 5 14689
+ 127 15021
= 15022 1
+ 112 14687
+ 1 15024
+ 127 14689
+ 5 15026
= 15027 8
+ 127 25
= 15029 14599
spec 7829 5 7830
spec 15030 259 15031
refl 15025
law 15033
subst 15028 15024 14958 15032 15034
spec 3665 14687 7837
subst 15023 15025 14959 15035 15036
+ 259 13
+ 112 15038
+ 396 7382
+ 127 15040
= 15041 128
= 15040 1
+ 1 846
+ 5 1299
= 15045 8
refl 15044
law 15047
subst 15046 846 14687 14795 15048
spec 3622 5 14988
subst 15043 15044 15019 15049 15050
refl 15039
law 15052
subst 15042 15038 15019 15051 15053
+ 15016 1
+ 127 2545
= 15055 15056
+ 846 1
= 15058 7826
all 15059
spec 23 112 1310
spec 15060 259 15061
spec 15057 13 15062
subst 15018 15039 15020 15054 15063
subst 15018 15020 14959 15037 15064
+ 3655 8
+ 15016 18
= 15067 15055
refl 15066
law 15069
subst 15068 8 13 7629 15070
+ 1 18
= 14953 15072
refl 14950
law 15074
subst 15073 3594 3655 14979 15075
subst 14957 15066 15015 15071 15076
subst 14957 15015 14959 15065 15077
subst 14957 14959 14960 15014 15078
subst 14956 113 17 14678 15079
subst 14954 846 127 14668 15080
mp 14951 14952 15081
intro 15082
mp 14949 1310 15083
intro 15084
gen 15085
mp 116 1310 15086
intro 15087
dne 15088
mp 14944 1310 15089
intro 15090
gen 15091
mp 131 1310 15092
intro 15093
dne 15094
intro 15095
intro 15096
gen 15097
gen 15098
gen 15099
gen 15100
mp 145 14939 15101
intro 15102
= 3663 17
spec 12166 8 1310
+ 259 18
= 15106 1
= 15106 13
= 1 1284
subst 15109 3681 112 1310 5682
refl 112
law 15111
subst 9206 112 3681 15110 15112
+ 1 14613
+ 1284 5
= 1 15115
= 15115 1
+ 5858 5
= 15118 1
+ 5 7376
spec 32 127 7687
+ 17 846
= 15122 25
spec 3611 1 3612
refl 3664
law 15125
subst 15123 128 7376 15124 15126
+ 5858 1
+ 17 2513
= 15128 15129
spec 7329 127 7330
spec 15130 1 15131
subst 15119 3664 15120 15127 15132
subst 15119 15120 15114 15121 15133
= 15115 13
spec 3611 5 3612
refl 3682
law 15137
subst 15135 3681 14613 15136 15138
subst 15117 14622 15114 15134 15139
subst 15116 3682 15114 15140 15138
+ 127 13
+ 259 7382
= 15143 1
+ 5 1284
= 15145 8
refl 15007
law 15147
subst 15146 3681 14613 15136 15148
spec 3623 1 3624
spec 7828 5 15150
subst 15144 15007 15114 15149 15151
= 15106 2513
refl 3663
law 15154
subst 15153 8 13 7629 15155
subst 15107 15142 15114 15152 15156
subst 15107 15114 3682 15141 15157
subst 15108 3681 112 15113 15158
subst 15107 113 17 14678 15159
mp 15104 15105 15160
intro 15161
mp 12168 1310 15162
intro 15163
gen 15164
mp 116 1310 15165
intro 15166
dne 15167
mp 6881 1310 15168
intro 15169
gen 15170
mp 116 1310 15171
intro 15172
dne 15173
intro 15174
intro 15175
gen 15176
gen 15177
gen 15178
mp 126 15103 15179
intro 15180
= 1897 1
spec 106 0 1310
= 1899 1
subst 15184 5 1 1310 1903
mp 15182 15183 15185
intro 15186
intro 15187
gen 15188
gen 15189
mp 111 15181 15190
intro 15191
= 9992 193
spec 100 51 1310
= 1 6
subst 15195 193 234 10011 14412
subst 9996 234 193 15196 9994
mp 15193 15194 15197
intro 15198
gen 15199
mp 103 15192 15200
intro 15201
spec 95 1 1310
spec 3 1 1310
mp 3 15203 15204
intro 15205
gen 15206
mp 98 15202 15207
intro 15208
= 9997 1
spec 90 0 1310
mp 15210 15211 10001
intro 15212
gen 15213
mp 93 15209 15214
intro 15215
* 69 193
* 5 193
* 17 15218
= 15217 15219
imp 84 15220
all 15221
* 59 0
* 1 0
* 5 15224
= 15223 15225
ind 84
* 69 0
= 15228 1
* 5 0
= 12094 70
= 1 15230
mul0 1
law 15233
refl 15224
law 15235
subst 15232 15224 0 15234 15236
refl 15230
law 15238
subst 15231 0 15224 15237 15239
= 1 12094
mul0 5
law 15242
subst 15241 15230 0 15243 15239
subst 2607 15230 15225 15240 15244
mul0 59
law 15246
subst 15229 0 15225 15245 15247
mp 15226 15227 15248
* 739 6
= 15250 1
+ 82 69
* 739 5
+ 15253 739
= 15254 1
+ 83 69
+ 10671 739
= 15257 1
+ 59 5
* 17 15259
+ 69 17
* 112 15261
= 15262 690
* 17 6
= 1 15264
mulS 5 1
law 15266
refl 15218
law 15268
subst 15265 15218 15259 15267 15269
refl 15260
law 15271
subst 15263 15259 15218 15270 15272
= 1 15262
+ 69 1
* 112 15275
+ 10671 690
= 15276 15277
spec 8257 59 8258
spec 15278 5 15279
subst 15274 15260 15256 15280 15272
subst 15258 15260 15219 15273 15281
= 15254 9769
refl 15252
law 15284
subst 15283 82 83 1310 15285
subst 15255 15256 15219 15282 15286
mulS 69 1
law 15288
subst 15251 15252 15219 15287 15289
intro 15290
gen 15291
mp 15222 15249 15292
gen 15293
gen 15294
mp 87 15216 15295
intro 15296
+ 112 17
* 15298 5
= 15299 1
* 1 18
* 5 15298
= 15302 1
+ 4310 64
+ 8039 8063
= 15305 1
+ 70 64
+ 148 8063
= 15308 12045
spec 66 1 1310
spec 65 5 15310
refl 15307
law 15312
subst 15309 64 59 15311 15313
+ 1 8063
= 15305 15315
spec 65 17 15310
refl 15304
law 15318
subst 15316 4310 70 15317 15319
subst 15306 15307 77 15314 15320
* 5 113
+ 8039 59
= 15322 15323
spec 73 17 7477
spec 15324 5 15325
subst 15303 15304 77 15321 15326
* 15298 1
* 1 15298
= 15328 15329
spec 66 18 1310
spec 15330 1 15331
subst 15300 15301 77 15327 15332
gen 15333
gen 15334
gen 15335
mp 81 15297 15336
intro 15337
* 17 14436
* 17 193
+ 69 15340
= 15339 15341
imp 72 15342
all 15343
* 5 9997
+ 59 15230
= 15345 15346
ind 72
* 17 1897
= 15349 1
= 69 1
+ 59 0
+ 69 0
= 15353 15275
refl 15352
law 15355
subst 15354 0 15230 15244 15356
= 1 15353
add0 59
law 15359
subst 15358 15352 59 15360 15356
subst 15351 15352 15346 15357 15361
= 15349 70
refl 15345
law 15364
subst 15363 9997 1 10001 15365
subst 15350 59 15346 15362 15366
mp 15347 15348 15367
* 112 14450
= 15369 1
* 17 9
s 18
* 112 15372
= 15373 1
+ 68 17
* 112 18
+ 15376 112
= 15377 1
+ 71 17
+ 739 148
+ 15380 112
= 15381 1
+ 70 17
+ 69 15383
+ 148 112
+ 739 15385
+ 739 1
= 15386 15387
* 112 6
= 1 15389
mulS 17 1
law 15391
refl 15340
law 15393
subst 15390 15340 15383 15392 15394
refl 15384
law 15396
subst 15388 15383 15340 15395 15397
+ 15380 1
+ 739 12045
= 15399 15400
+ 3197 5
+ 15402 1
+ 3197 8
= 15403 15404
all 15405
spec 23 69 1310
spec 15406 70 15407
spec 15401 17 15408
subst 15382 15384 15341 15398 15409
= 15377 3630
refl 15375
law 15412
subst 15411 68 71 1310 15413
subst 15378 15379 15341 15410 15414
mulS 17 8
law 15416
subst 15374 15375 15341 15415 15417
= 15369 690
addS 5 1
law 15420
refl 15339
law 15422
subst 15419 14436 9 15421 15423
subst 15370 15371 15341 15418 15424
intro 15425
gen 15426
mp 15344 15368 15427
gen 15428
gen 15429
mp 75 15338 15430
intro 15431
= 15218 12732
imp 65 15433
all 15434
= 15224 48
ind 65
= 15230 1
* 0 5
= 1 15439
spec 49 1 1310
refl 48
law 15442
subst 15440 48 0 15441 15443
subst 15438 0 48 15444 15234
mp 15436 15437 15445
= 15264 1
= 15261 1
+ 64 5
* 6 17
= 1 15450
spec 62 1 1310
spec 61 5 15452
refl 12732
law 15454
subst 15451 12732 15449 15453 15455
= 15261 42
refl 15259
law 15458
subst 15457 59 64 1310 15459
subst 15448 15449 12732 15456 15460
subst 15447 15259 12732 15461 15267
intro 15462
gen 15463
mp 15435 15446 15464
gen 15465
mp 67 15432 15466
intro 15467
* 6 193
+ 15218 193
= 15469 15470
imp 61 15471
all 15472
+ 15224 0
= 12873 15474
ind 61
= 12877 1
+ 15230 0
= 1 15478
add0 15224
law 15480
refl 15474
law 15482
subst 15479 15474 15224 15481 15483
subst 2607 15224 15474 15484 15237
subst 15477 0 15474 15485 12881
mp 15475 15476 15486
* 168 6
= 15488 1
+ 10221 168
= 15490 1
+ 60 6
+ 69 5
+ 15493 168
= 15494 1
+ 60 5
s 15496
+ 15493 17
s 15498
= 15499 1
+ 15259 1
s 15501
+ 15261 5
s 15503
= 15504 1
+ 15259 193
+ 15261 6
= 15507 14438
refl 15506
law 15509
subst 15508 15259 15218 15270 15510
= 1 15507
addS 15259 1
law 15513
subst 15512 15506 15502 15514 15510
subst 15505 15506 15470 15511 15515
= 15499 193
+ 15493 1
+ 15275 5
= 15518 15519
+ 829 1
+ 15387 5
= 15521 15522
all 15523
spec 29 59 1310
spec 15524 1 15525
spec 15520 5 15526
refl 15497
law 15528
subst 15517 15496 15501 15527 15529
subst 15500 15502 15470 15516 15530
addS 60 5
law 15532
subst 15495 15497 15470 15531 15533
= 15490 14442
subst 15535 58 60 1310 13001
subst 15491 15492 15470 15534 15536
mulS 6 1
law 15538
subst 15489 12999 15470 15537 15539
intro 15540
gen 15541
mp 15473 15487 15542
gen 15543
mp 63 15468 15544
intro 15545
* 51 193
= 15547 193
imp 56 15548
all 15549
* 51 0
= 15551 0
ind 56
mul0 51
law 15554
mp 15552 15553 15555
* 51 6
= 15557 1
+ 55 51
+ 377 51
= 15560 1
+ 55 0
s 15562
+ 377 0
s 15564
= 15565 1
s 55
= 378 193
refl 15567
law 15569
subst 15568 55 1 1310 15570
= 15565 193
add0 55
law 15573
refl 15563
law 15575
subst 15572 15562 55 15574 15576
subst 15566 15567 193 15571 15577
addS 55 0
law 15579
subst 15561 15563 193 15578 15580
mulS 51 1
law 15582
subst 15558 15559 193 15581 15583
intro 15584
gen 15585
mp 15550 15556 15586
mp 57 15546 15587
intro 15588
= 7424 1
+ 15224 1
+ 15230 5
= 15592 1
= 15592 13
refl 15591
law 15595
subst 15594 15224 0 15234 15596
subst 15593 2 1 15204 15597
mulS 1 0
law 15599
subst 15590 15591 1 15598 15600
gen 15601
mp 54 15589 15602
intro 15603
* 0 193
= 15605 0
imp 49 15606
all 15607
* 0 0
= 15609 0
ind 49
mul0 0
law 15612
mp 15610 15611 15613
* 0 6
= 15615 1
+ 48 0
+ 15439 0
= 15618 1
add0 48
law 15620
subst 15619 48 0 1310 15621
mulS 0 1
law 15623
subst 15616 15617 0 15622 15624
intro 15625
gen 15626
mp 15608 15614 15627
mp 50 15604 15628
intro 15629
= 113 25
imp 15631 4186
= 128 8
= 127 5
imp 15633 15634
all 15635
spec 40 17 1310
spec 15636 5 15637
spec 15632 1 15638
= 135 1
= 14496 1
spec 14 5 9993
subst 15641 13 8 15642 1310
subst 15640 42 8 15643 14532
mp 36 15639 15644
intro 15645
gen 15646
gen 15647
gen 15648
mp 47 15630 15649
intro 15650
+ 17 193
= 15652 14436
imp 15653 37
imp 38 15654
all 15655
= 1897 9997
imp 15657 104
ind 38
subst 15184 9997 1 10001 1310
subst 4012 1897 1 15660 14455
intro 15661
mp 15658 15659 15662
= 14492 9
inj 25 8
law 15665
+ 112 6
= 15667 1
subst 15668 14436 9 15421 1310
= 1 15667
addS 17 1
law 15671
refl 15652
law 15673
subst 15670 15652 14492 15672 15674
subst 14494 15652 9 15669 15675
mp 15664 15666 15676
mp 36 1310 15677
intro 15678
intro 15679
gen 15680
mp 15656 15663 15681
gen 15682
gen 15683
mp 41 15651 15684
intro 15685
+ 112 18
= 15687 1
+ 15298 5
= 15689 1
+ 7382 1
+ 17 112
+ 15692 1
= 15693 8108
spec 7329 17 7330
spec 15694 1 15695
= 15689 13
spec 3631 5 3632
refl 19
law 15699
subst 15697 18 7382 15698 15700
subst 15690 15691 31 15696 15701
= 1 15689
+ 15298 1
= 15704 8107
spec 3684 5 3685
spec 15705 1 15706
subst 15703 19 20 15707 15700
subst 15688 19 31 15702 15708
gen 15709
gen 15710
gen 15711
mp 35 15686 15712
intro 15713
+ 17 13
+ 135 17
= 1 15716
spec 3684 1 3685
spec 7328 5 15718
refl 26
law 15720
subst 15717 26 15715 15719 15721
= 15687 113
refl 20
law 15724
subst 15723 8 13 7629 15725
subst 15688 15715 26 15722 15726
subst 15690 20 26 15727 15707
gen 15728
gen 15729
gen 15730
mp 30 15714 15731
intro 15732
+ 18 193
+ 17 14436
= 15734 15735
imp 21 15736
all 15737
+ 8 0
+ 5 9997
= 15739 15740
ind 21
+ 18 0
= 15743 1
= 18 25
= 1 1897
refl 9997
law 15747
subst 15746 9997 1 10001 15748
refl 8
law 15750
subst 15745 1 9997 15749 15751
add0 8
law 15753
subst 15744 8 15740 15752 15754
mp 15741 15742 15755
+ 15298 6
= 15757 1
s 19
s 15689
= 15760 1
s 20
s 15687
= 15763 1
+ 17 9
+ 112 15372
= 15766 113
= 1 14450
subst 15768 14436 9 15421 14466
refl 15765
law 15770
subst 15767 9 14436 15769 15771
= 1 15766
addS 17 8
law 15774
subst 15773 15765 15762 15775 15771
subst 15764 15765 15735 15772 15776
= 15760 193
refl 15759
law 15779
subst 15778 19 20 1310 15780
subst 15761 15762 15735 15777 15781
addS 18 1
law 15783
subst 15758 15759 15735 15782 15784
intro 15785
gen 15786
mp 15738 15756 15787
gen 15788
gen 15789
mp 24 15733 15790
intro 15791
= 14436 9959
imp 14 15793
all 15794
= 9997 2
ind 14
+ 0 5
= 1 15798
refl 2
law 15800
subst 15799 2 1 15204 15801
subst 15182 1 2 15802 10001
mp 15796 15797 15803
= 15372 1
s 13
= 1 9962
spec 11 1 1310
spec 10 5 15808
subst 15807 9959 15806 15809 10013
= 15372 193
refl 9
law 15812
subst 15811 8 13 1310 15813
subst 15805 15806 9959 15810 15814
subst 14451 9 9959 15815 15421
intro 15816
gen 15817
mp 15795 15804 15818
gen 15819
mp 16 15792 15820
intro 15821
+ 6 193
s 14436
= 15823 15824
imp 10 15825
all 15826
+ 193 0
= 15828 9998
ind 10
+ 6 0
= 15831 1
subst 14389 1 9997 15749 14412
add0 193
law 15834
subst 15832 193 9998 15833 15835
mp 15829 15830 15836
+ 168 6
= 15838 1
s 7
s 9965
= 15841 1
s 9
s 15372
= 15844 193
refl 15843
law 15846
subst 15845 9 14436 15769 15847
= 15841 193
refl 15840
law 15850
subst 15849 7 9 1310 15851
subst 15842 15843 15824 15848 15852
addS 6 1
law 15854
subst 15839 15840 15824 15853 15855
intro 15856
gen 15857
mp 15827 15837 15858
gen 15859
mp 12 15822 15860
intro 15861
+ 0 193
= 15863 193
imp 3 15864
all 15865
+ 0 0
= 15867 0
ind 3
add0 0
law 15870
mp 15868 15869 15871
+ 0 6
= 15873 1
s 2
s 15798
= 15876 193
refl 15875
law 15878
subst 15877 2 1 1310 15879
addS 0 1
law 15881
subst 15874 15875 193 15880 15882
intro 15883
gen 15884
mp 15866 15872 15885
mp 4 15862 15886"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ (n3 + (Nat.succ 0))) + n6) = (n5 + (Nat.succ 0))) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, (((Nat.succ (n3 + (Nat.succ 0))) + n6) = (n5 + (Nat.succ 0))))))))))))))) :=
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
