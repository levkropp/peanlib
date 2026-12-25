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
v n4
s 9
+ 10 1
v n5
= 11 12
imp 13 5
all 14
imp 15 5
z
= 3 17
imp 16 18
+ 12 1
= 20 9
imp 21 5
all 22
imp 23 5
v n8
v n3
+ 25 26
v n7
= 27 28
s 17
s 30
+ 31 1
* 30 3
s 33
= 32 34
imp 35 5
all 36
imp 37 5
* 1 34
+ 39 30
= 0 40
imp 41 5
all 42
imp 43 5
imp 44 5
imp 38 45
imp 46 5
s 0
+ 48 1
v n12
= 49 50
imp 51 5
all 52
imp 53 5
s 3
+ 55 1
* 48 26
s 57
= 56 58
imp 59 5
all 60
imp 61 5
* 1 58
+ 63 3
= 9 64
imp 65 5
all 66
imp 67 5
imp 68 5
imp 62 69
imp 70 5
* 48 3
s 72
+ 73 1
s 48
* 75 26
s 76
= 74 77
imp 78 5
all 79
imp 80 5
* 1 77
+ 82 72
= 9 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 81 88
imp 89 5
imp 71 90
imp 54 91
all 92
all 93
s 12
+ 95 1
v n10
s 97
* 98 3
s 99
= 96 100
imp 101 5
all 102
imp 103 5
* 1 100
+ 105 12
= 0 106
imp 107 5
all 108
imp 109 5
imp 110 5
imp 104 111
imp 112 5
imp 113 5
imp 94 114
imp 115 5
imp 116 5
imp 47 117
imp 118 5
imp 119 5
all 120
imp 121 5
imp 122 5
all 123
imp 124 5
v n13
= 49 126
imp 127 5
all 128
imp 129 5
imp 130 91
all 131
all 132
v n11
s 134
* 135 3
s 136
= 11 137
imp 138 5
all 139
imp 140 5
* 1 137
+ 142 9
= 0 143
imp 144 5
all 145
imp 146 5
imp 147 5
imp 141 148
imp 149 5
imp 150 5
imp 133 151
imp 152 5
imp 153 5
imp 47 154
imp 155 5
imp 156 5
all 157
imp 158 5
imp 159 5
all 160
imp 161 5
= 49 25
imp 163 5
all 164
imp 165 5
imp 166 91
all 167
all 168
s 26
+ 170 1
v n6
s 172
* 173 3
s 174
= 171 175
imp 176 5
all 177
imp 178 5
* 1 175
+ 180 26
= 0 181
imp 182 5
all 183
imp 184 5
imp 185 5
imp 179 186
imp 187 5
imp 188 5
imp 169 189
imp 190 5
imp 191 5
imp 47 192
imp 193 5
imp 194 5
all 195
imp 196 5
imp 197 5
all 198
imp 199 5
* 3 1
* 201 12
= 202 0
imp 203 5
imp 200 204
imp 205 5
imp 206 5
imp 162 207
imp 208 5
imp 209 5
imp 125 210
imp 211 5
imp 212 5
imp 29 213
imp 214 5
imp 215 5
all 216
imp 217 5
imp 218 5
all 219
imp 220 5
imp 221 5
all 222
imp 223 5
imp 224 5
all 225
imp 226 5
imp 24 227
imp 228 5
imp 19 229
imp 230 5
= 171 12
imp 232 5
all 233
imp 234 5
= 1 17
imp 235 236
= 20 26
imp 238 5
all 239
imp 240 5
= 27 172
= 49 134
imp 243 5
all 244
imp 245 5
imp 246 91
all 247
all 248
v n9
s 250
* 251 3
s 252
= 96 253
imp 254 5
all 255
imp 256 5
* 1 253
+ 258 12
= 0 259
imp 260 5
all 261
imp 262 5
imp 263 5
imp 257 264
imp 265 5
imp 266 5
imp 249 267
imp 268 5
imp 269 5
imp 47 270
imp 271 5
imp 272 5
all 273
imp 274 5
imp 275 5
all 276
imp 277 5
* 201 9
= 279 0
imp 280 5
imp 200 281
imp 282 5
imp 283 5
imp 162 284
imp 285 5
imp 286 5
imp 278 287
imp 288 5
imp 289 5
imp 242 290
imp 291 5
imp 292 5
all 293
imp 294 5
imp 295 5
all 296
imp 297 5
imp 298 5
all 299
imp 300 5
imp 301 5
all 302
imp 303 5
imp 241 304
imp 305 5
imp 237 306
imp 307 5
imp 308 8
imp 231 309
all 310
all 311
imp 8 312
all 313
all 314
all 315"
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
= 0 0
imp 186 1434
+ 127 112
= 1436 446
= 1046 1224
imp 1438 89
all 1439
imp 1440 89
+ 1229 446
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 89
imp 1221 1450
imp 1451 89
imp 1452 89
imp 258 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 169 798
imp 1462 89
all 1463
imp 1464 89
imp 1465 297
all 1466
all 1467
* 1022 5
s 1469
= 637 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1468 1484
imp 1485 89
imp 1486 89
imp 258 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
* 59 0
= 1496 17
imp 1497 89
imp 1146 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1461 1504
imp 1505 89
imp 1506 89
imp 1437 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 204 1521
imp 1522 89
imp 1435 1523
imp 1524 89
imp 186 1525
all 1526
all 1527
imp 1251 1176
imp 1146 1529
imp 1249 1530
imp 1214 1531
imp 1178 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
= 7 0
imp 1541 89
all 1542
imp 1543 89
= 51 0
imp 1544 1545
+ 0 112
= 1547 127
= 1046 1470
imp 1549 89
all 1550
imp 1551 89
+ 1475 446
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1468 1561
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
= 637 245
imp 1573 89
all 1574
imp 1575 89
+ 250 127
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 300 1585
imp 1586 89
imp 1587 89
imp 258 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
* 59 51
= 1597 17
imp 1598 89
imp 1146 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
imp 1572 1605
imp 1606 89
imp 1607 89
imp 1548 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 97 1622
imp 1623 89
imp 1546 1624
imp 1625 89
all 1626
+ 380 17
= 1628 127
= 1046 127
imp 1630 89
all 1631
imp 1632 89
imp 1633 1306
= 128 446
imp 1635 89
all 1636
imp 1637 89
+ 597 112
= 1639 765
= 169 1047
imp 1641 89
all 1642
imp 1643 89
imp 1644 297
all 1645
all 1646
s 1179
* 1648 5
s 1649
= 1046 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 446
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1647 1664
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
= 637 1323
imp 1676 89
all 1677
imp 1678 89
+ 1328 127
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1687 89
imp 1320 1688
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
imp 1699 1378
imp 1700 89
imp 1701 89
imp 1675 1702
imp 1703 89
imp 1704 89
imp 1640 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1638 1719
imp 1720 89
imp 1634 1721
imp 1722 89
= 1046 636
imp 1724 89
all 1725
imp 1726 89
imp 1727 191
= 637 446
imp 1729 89
all 1730
imp 1731 89
+ 1022 112
= 1733 765
= 169 1085
imp 1735 89
all 1736
imp 1737 89
imp 1738 297
all 1739
all 1740
s 1321
* 1742 5
s 1743
= 637 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 127
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1741 1758
imp 1759 89
imp 1760 89
imp 258 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 1272
imp 1770 89
imp 1771 89
imp 1675 1772
imp 1773 89
imp 1774 89
imp 1734 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1732 1789
imp 1790 89
imp 1728 1791
imp 1792 89
s 638
+ 1794 1
= 1795 636
imp 1796 89
all 1797
imp 1798 89
imp 1799 216
= 1733 1222
= 169 1048
imp 1802 89
all 1803
imp 1804 89
imp 1805 297
all 1806
all 1807
s 1648
* 1809 5
s 1810
= 1046 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 446
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 89
imp 1808 1825
imp 1826 89
imp 1827 89
imp 258 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
+ 446 127
* 59 1837
= 1838 17
imp 1839 89
imp 1146 1840
imp 1841 89
imp 1842 89
imp 1769 1843
imp 1844 89
imp 1845 89
imp 1836 1846
imp 1847 89
imp 1848 89
imp 1801 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 642 1863
imp 1864 89
imp 1800 1865
imp 1866 89
imp 1793 1867
imp 1723 1868
imp 1629 1869
all 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1545
= 1436 127
imp 1495 1602
imp 1878 89
imp 1879 89
imp 1572 1880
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
= 637 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 740 127
imp 1908 89
all 1909
imp 1910 89
+ 848 112
= 1912 597
= 169 1648
imp 1914 89
all 1915
imp 1916 89
imp 1917 297
all 1918
all 1919
s 1187
* 1921 5
s 1922
= 637 1923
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
imp 258 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1272
imp 1949 89
imp 1950 89
imp 1348 1951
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
+ 859 1
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 740 636
imp 1979 89
all 1980
imp 1981 89
= 1912 1022
= 1046 1744
imp 1984 89
all 1985
imp 1986 89
+ 1749 446
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1741 1996
imp 1997 89
imp 1998 89
imp 258 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1843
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
imp 1402 2032
all 2033
all 2034
all 2035
all 2036
imp 1296 89
all 2038
imp 2039 89
all 2040
all 2041
= 17 0
imp 1799 2043
* 59 590
= 2045 17
imp 2046 89
imp 1146 2047
imp 2048 89
imp 2049 89
imp 1769 2050
imp 2051 89
imp 2052 89
imp 1836 2053
imp 2054 89
imp 2055 89
imp 1801 2056
imp 2057 89
imp 2058 89
all 2059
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
imp 642 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1793 2075
imp 1723 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 1973 112
imp 2084 89
all 2085
imp 2086 89
imp 2087 191
= 113 636
imp 2089 89
all 2090
imp 2091 89
= 1312 1022
imp 2007 1406
imp 2094 89
imp 2095 89
imp 2093 2096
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
imp 2107 89
all 2108
imp 2109 89
imp 2092 2110
imp 2111 89
imp 2088 2112
imp 2113 89
imp 2114 108
imp 1402 2115
all 2116
all 2117
all 2118
all 2119
+ 446 17
s 2121
+ 2122 1
= 2123 127
imp 2124 89
all 2125
imp 2126 89
imp 2127 191
= 128 2121
imp 2129 89
all 2130
imp 2131 89
+ 765 446
= 1639 2133
+ 1047 1036
= 169 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 297
all 2140
all 2141
+ 1179 765
s 2143
* 2144 5
s 2145
= 1046 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 446
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2142 2160
imp 2161 89
imp 2162 89
imp 258 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 1699 1272
imp 2172 89
imp 2173 89
imp 2171 2174
imp 2175 89
imp 2176 89
imp 2134 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2132 2191
imp 2192 89
imp 2128 2193
imp 2194 89
imp 2195 121
all 2196
all 2197
imp 1296 2198
all 2199
all 2200
all 2201
= 1046 112
imp 2203 89
all 2204
imp 2205 89
imp 2206 1306
= 113 446
imp 2208 89
all 2209
imp 2210 89
= 1312 765
imp 1675 1381
imp 2213 89
imp 2214 89
imp 2212 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2211 2229
imp 2230 89
imp 2207 2231
imp 2232 89
imp 1427 108
imp 2233 2234
all 2235
all 2236
imp 117 2237
all 2238
all 2239
all 2240
= 128 17
imp 2242 89
all 2243
imp 2244 89
+ 848 1
= 2246 112
imp 2247 89
all 2248
imp 2249 89
imp 2250 1306
= 113 590
imp 2252 89
all 2253
imp 2254 89
= 1312 798
= 1046 1087
imp 2257 89
all 2258
imp 2259 89
+ 1092 446
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 89
imp 1083 2269
imp 2270 89
imp 2271 89
imp 258 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 1381
imp 2281 89
imp 2282 89
imp 2256 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2255 2297
imp 2298 89
imp 2251 2299
imp 2300 89
imp 2301 2234
all 2302
all 2303
imp 2245 2304
all 2305
hyp
spec 2240 5 2307
spec 2306 1 2308
spec 2238 17 2309
mp 108 2310 2307
intro 2311
gen 2312
gen 2313
gen 2314
intro 2315
+ 446 1
= 2317 127
imp 2318 89
all 2319
+ 590 5
s 2321
+ 2322 1
= 2323 127
imp 2324 89
all 2325
imp 2326 89
imp 2327 1306
= 128 2321
imp 2329 89
all 2330
imp 2331 89
+ 798 127
= 1639 2333
+ 1076 798
= 169 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 297
all 2340
all 2341
+ 1084 597
s 2343
* 2344 5
s 2345
= 1046 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 446
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
imp 2359 89
imp 2342 2360
imp 2361 89
imp 2362 89
imp 258 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 1702
imp 2372 89
imp 2373 89
imp 2334 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2332 2388
imp 2389 89
imp 2328 2390
imp 2391 89
+ 597 17
s 2393
+ 2394 1
= 2395 446
imp 2396 89
all 2397
imp 2398 89
imp 2399 191
= 2317 2393
imp 2401 89
all 2402
imp 2403 89
+ 765 112
+ 1036 446
= 2405 2406
+ 1038 1036
= 169 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 297
all 2413
all 2414
+ 1047 765
s 2416
* 2417 5
s 2418
= 1046 2419
imp 2420 89
all 2421
imp 2422 89
* 1 2419
+ 2424 446
= 17 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2423 2430
imp 2431 89
imp 2432 89
imp 2415 2433
imp 2434 89
imp 2435 89
imp 258 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
= 637 1650
imp 2445 89
all 2446
imp 2447 89
+ 1655 127
= 17 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2455 89
imp 2456 89
imp 1647 2457
imp 2458 89
imp 2459 89
imp 258 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 1272
imp 2469 89
imp 2470 89
imp 2444 2471
imp 2472 89
imp 2473 89
imp 2407 2474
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
imp 2485 89
all 2486
imp 2487 89
imp 2404 2488
imp 2489 89
imp 2400 2490
imp 2491 89
imp 2492 710
+ 765 17
s 2494
+ 2495 1
= 2496 590
imp 2497 89
all 2498
imp 2499 89
imp 2500 191
= 1030 2494
imp 2502 89
all 2503
imp 2504 89
+ 1179 446
= 1035 2506
v n16
+ 2508 1036
= 169 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 297
all 2514
all 2515
+ 1076 765
s 2517
* 2518 5
s 2519
= 1046 2520
imp 2521 89
all 2522
imp 2523 89
* 1 2520
+ 2525 446
= 17 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2524 2531
imp 2532 89
imp 2533 89
imp 2516 2534
imp 2535 89
imp 2536 89
imp 258 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 1112 1272
imp 2546 89
imp 2547 89
imp 2545 2548
imp 2549 89
imp 2550 89
imp 2507 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2505 2565
imp 2566 89
imp 2501 2567
imp 2568 89
= 2317 5
imp 2570 89
all 2571
imp 2572 89
imp 2569 2573
all 2574
= 2246 127
imp 2576 89
all 2577
imp 2578 89
imp 2579 2043
= 128 590
imp 2581 89
all 2582
imp 2583 89
= 1639 798
imp 1699 2050
imp 2586 89
imp 2587 89
imp 2280 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2584 2605
imp 2606 89
imp 2580 2607
imp 2608 89
= 1023 446
imp 2610 89
all 2611
imp 2612 89
imp 2613 191
= 2317 597
imp 2615 89
all 2616
imp 2617 89
= 2405 1036
imp 1075 2471
imp 2620 89
imp 2621 89
imp 2619 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2618 2636
imp 2637 89
imp 2614 2638
imp 2639 89
+ 798 17
s 2641
+ 2642 1
= 2643 597
imp 2644 89
all 2645
imp 2646 89
imp 2647 191
+ 597 1
= 2649 2641
imp 2650 89
all 2651
imp 2652 89
+ 1036 112
+ 1084 446
= 2654 2655
v n17
+ 2657 1036
= 169 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 297
all 2663
all 2664
+ 1038 765
s 2666
* 2667 5
s 2668
= 1046 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 446
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
imp 2682 89
imp 2665 2683
imp 2684 89
imp 2685 89
imp 258 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
= 637 1050
imp 2695 89
all 2696
imp 2697 89
+ 1055 127
= 17 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2698 2704
imp 2705 89
imp 2706 89
imp 1045 2707
imp 2708 89
imp 2709 89
imp 258 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 1272
imp 2719 89
imp 2720 89
imp 2694 2721
imp 2722 89
imp 2723 89
imp 2656 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2653 2738
imp 2739 89
imp 2648 2740
imp 2741 89
imp 2742 121
all 2743
all 2744
imp 2640 2745
+ 1222 1
= 2747 17
imp 2748 89
all 2749
imp 2750 89
imp 2751 191
= 25 765
imp 2753 89
all 2754
imp 2755 89
= 1177 1179
= 169 2508
imp 2758 89
all 2759
imp 2760 89
imp 2761 297
all 2762
all 2763
s 1076
* 2765 5
s 2766
= 1046 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 446
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
imp 2780 89
imp 2764 2781
imp 2782 89
imp 2783 89
imp 258 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 1275
imp 2793 89
imp 2794 89
imp 2757 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2756 2809
imp 2810 89
imp 2752 2811
imp 2812 89
+ 1036 17
s 2814
+ 2815 1
= 2816 127
imp 2817 89
all 2818
imp 2819 89
imp 2820 191
= 128 2814
imp 2822 89
all 2823
imp 2824 89
+ 1047 446
= 1639 2826
v n18
+ 2828 1036
= 169 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 297
all 2834
all 2835
+ 2508 765
s 2837
* 2838 5
s 2839
= 1046 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 446
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2853 89
imp 2836 2854
imp 2855 89
imp 2856 89
imp 258 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 2174
imp 2866 89
imp 2867 89
imp 2827 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2825 2882
imp 2883 89
imp 2821 2884
imp 2885 89
imp 2886 121
all 2887
all 2888
imp 2813 2889
all 2890
spec 2201 446 2307
spec 2891 112 2892
spec 2746 17 2893
mp 2609 2894 2307
spec 2575 1 2895
spec 2493 5 2896
= 7 446
imp 2898 89
all 2899
imp 2900 89
imp 2901 2043
= 2405 127
imp 2468 2050
imp 2904 89
imp 2905 89
imp 1572 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2573 2923
imp 2924 89
imp 2902 2925
imp 2926 89
= 1 2321
refl 2317
law 2929
subst 2928 2317 127 2307 2930
subst 2927 127 2317 2931 2307
mp 2392 2897 2932
mp 117 2307 2933
intro 2934
gen 2935
mp 2320 2307 2936
intro 2937
dne 2938
intro 2939
intro 2940
gen 2941
gen 2942
intro 2943
gen 2944
gen 2945
gen 2946
mp 2241 2316 2947
intro 2948
+ 446 168
s 2950
+ 2951 1
= 2952 127
imp 2953 89
all 2954
imp 2955 89
imp 2956 191
= 128 2950
imp 2958 89
all 2959
imp 2960 89
+ 765 638
= 1639 2962
+ 1047 1321
= 169 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 297
all 2969
all 2970
+ 1179 1222
s 2972
* 2973 5
s 2974
= 1046 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 446
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2971 2989
imp 2990 89
imp 2991 89
imp 258 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 2174
imp 3001 89
imp 3002 89
imp 2963 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 2961 3017
imp 3018 89
imp 2957 3019
imp 3020 89
imp 3021 121
all 3022
imp 2197 3023
all 3024
+ 127 0
s 3026
+ 3027 1
= 3028 112
imp 3029 89
all 3030
imp 3031 89
imp 3032 191
= 113 3026
imp 3034 89
all 3035
imp 3036 89
+ 597 0
= 1312 3038
+ 1084 0
= 169 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 297
all 3045
all 3046
+ 1036 0
s 3048
* 3049 5
s 3050
= 1046 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 446
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3047 3065
imp 3066 89
imp 3067 89
imp 258 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 1406
imp 3077 89
imp 3078 89
imp 3039 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3037 3093
imp 3094 89
imp 3033 3095
imp 3096 89
imp 3097 108
all 3098
ind 2197
= 17 1
imp 3101 121
spec 110 5 2307
spec 3102 1 3103
imp 1633 2043
imp 1675 2588
imp 3106 89
imp 3107 89
imp 1640 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 1638 3122
imp 3123 89
imp 3105 3124
imp 3125 89
imp 1633 191
imp 1675 2174
imp 3128 89
imp 3129 89
imp 1640 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 1638 3144
imp 3145 89
imp 3127 3146
imp 3147 89
imp 3148 3101
imp 3126 3149
= 2246 446
imp 3151 89
all 3152
imp 3153 89
imp 3154 1306
= 2317 590
imp 3156 89
all 3157
imp 3158 89
= 2405 798
imp 2468 1378
imp 3161 89
imp 3162 89
imp 2280 3163
imp 3164 89
imp 3165 89
imp 3160 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3159 3180
imp 3181 89
imp 3155 3182
imp 3183 89
imp 3154 191
imp 2280 2471
imp 3186 89
imp 3187 89
imp 3160 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3159 3202
imp 3203 89
imp 3185 3204
imp 3205 89
imp 3206 104
imp 3184 3207
all 3208
= 1023 112
imp 3210 89
all 3211
imp 3212 89
imp 3213 1306
= 113 597
imp 3215 89
all 3216
imp 3217 89
= 1312 1036
imp 1075 1381
imp 3220 89
imp 3221 89
imp 3219 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3218 3236
imp 3237 89
imp 3214 3238
imp 3239 89
imp 3213 191
imp 1075 1406
imp 3242 89
imp 3243 89
imp 3219 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3218 3258
imp 3259 89
imp 3241 3260
imp 3261 89
imp 3262 104
imp 3240 3263
all 3264
all 3265
spec 1432 112 2307
spec 3266 17 3267
spec 3209 5 3268
spec 3150 1 3269
mp 1402 3270 2307
= 7 127
imp 3272 89
all 3273
imp 3274 89
imp 3275 1306
= 1639 127
imp 1572 1702
imp 3278 89
imp 3279 89
imp 3277 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 710 3294
imp 3295 89
imp 3276 3296
imp 3297 89
+ 112 0
add0 112
law 3300
subst 3298 3299 112 3301 2307
mp 1427 3271 3302
mp 104 3104 3303
intro 3304
gen 3305
mp 3099 3100 3306
s 1312
+ 3308 1
= 3309 446
imp 3310 89
all 3311
imp 3312 89
imp 3313 191
= 2317 1312
imp 3315 89
all 3316
imp 3317 89
+ 798 590
= 2405 3319
+ 1076 1179
= 169 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 297
all 3326
all 3327
+ 1084 798
s 3329
* 3330 5
s 3331
= 1046 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 446
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
imp 3328 3346
imp 3347 89
imp 3348 89
imp 258 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 2471
imp 3358 89
imp 3359 89
imp 3320 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3318 3374
imp 3375 89
imp 3314 3376
imp 3377 89
imp 3378 89
all 3379
+ 597 127
s 3381
+ 3382 1
= 3383 17
imp 3384 89
all 3385
imp 3386 89
imp 3387 191
= 25 3381
imp 3389 89
all 3390
imp 3391 89
+ 1036 597
= 1177 3393
+ 1038 1084
= 169 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 297
all 3400
all 3401
s 2135
* 3403 5
s 3404
= 1046 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 446
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3402 3419
imp 3420 89
imp 3421 89
imp 258 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 1275
imp 3431 89
imp 3432 89
imp 3394 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3392 3447
imp 3448 89
imp 3388 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
+ 127 5
spec 2041 3455 2307
spec 3454 112 3456
= 2317 17
imp 3458 89
all 3459
imp 3460 89
imp 108 2573
imp 3461 3462
= 1030 17
imp 3464 89
all 3465
imp 3466 89
= 1030 5
imp 3468 89
all 3469
imp 3470 89
imp 108 3471
imp 3467 3472
all 3473
spec 125 112 2307
spec 3474 1 3475
spec 3463 5 3476
= 3383 590
imp 3478 89
all 3479
imp 3480 89
imp 3481 191
= 1030 3381
imp 3483 89
all 3484
imp 3485 89
= 1035 3393
imp 3430 2548
imp 3488 89
imp 3489 89
imp 3487 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3486 3504
imp 3505 89
imp 3482 3506
imp 3507 89
imp 3508 2573
spec 3509 1 2307
mp 3378 3510 2307
mp 710 3477 3511
s 3308
+ 3513 1
= 3514 446
imp 3515 89
all 3516
imp 3517 89
imp 3518 1306
= 2317 3308
imp 3520 89
all 3521
imp 3522 89
s 3319
= 2405 3524
s 3321
= 169 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 297
all 3531
all 3532
s 3330
* 3534 5
s 3535
= 1046 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 446
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3549 89
imp 3533 3550
imp 3551 89
imp 3552 89
imp 258 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 3163
imp 3562 89
imp 3563 89
imp 3525 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3523 3578
imp 3579 89
imp 3519 3580
imp 3581 89
imp 3481 1306
imp 1112 1378
imp 3584 89
imp 3585 89
imp 3430 3586
imp 3587 89
imp 3588 89
imp 3487 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3486 3603
imp 3604 89
imp 3583 3605
imp 3606 89
s 3382
+ 3608 1
= 3609 590
imp 3610 89
all 3611
imp 3612 89
imp 3613 191
= 1030 3382
imp 3615 89
all 3616
imp 3617 89
s 3393
= 1035 3619
s 3395
= 169 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 297
all 3626
all 3627
s 3403
* 3629 5
s 3630
= 1046 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 446
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3644 89
imp 3628 3645
imp 3646 89
imp 3647 89
imp 258 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 2548
imp 3657 89
imp 3658 89
imp 3620 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3618 3673
imp 3674 89
imp 3614 3675
imp 3676 89
imp 3677 108
imp 3607 3678
s 2133
+ 3680 1
= 3681 597
imp 3682 89
all 3683
imp 3684 89
imp 3685 1306
= 2649 2133
imp 3687 89
all 3688
imp 3689 89
= 2654 2143
+ 2508 1047
= 169 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 297
all 3697
all 3698
* 3526 5
s 3700
= 1046 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 446
= 17 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
imp 3714 89
imp 3699 3715
imp 3716 89
imp 3717 89
imp 258 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 2718 1378
imp 3727 89
imp 3728 89
imp 3726 3729
imp 3730 89
imp 3731 89
imp 3691 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3690 3746
imp 3747 89
imp 3686 3748
imp 3749 89
s 3680
+ 3751 1
= 3752 597
imp 3753 89
all 3754
imp 3755 89
imp 3756 191
= 2649 3680
imp 3758 89
all 3759
imp 3760 89
= 2654 2144
s 3692
= 169 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 297
all 3768
all 3769
s 3526
* 3771 5
s 3772
= 1046 3773
imp 3774 89
all 3775
imp 3776 89
* 1 3773
+ 3778 446
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3777 3784
imp 3785 89
imp 3786 89
imp 3770 3787
imp 3788 89
imp 3789 89
imp 258 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 2721
imp 3799 89
imp 3800 89
imp 3762 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3761 3815
imp 3816 89
imp 3757 3817
imp 3818 89
imp 3819 108
imp 3750 3820
all 3821
+ 3524 1
= 3823 112
imp 3824 89
all 3825
imp 3826 89
imp 3827 1306
= 113 3319
imp 3829 89
all 3830
imp 3831 89
= 1312 3329
+ 2657 1076
= 169 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 297
all 3839
all 3840
* 3621 5
s 3842
= 1046 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 446
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
imp 3856 89
imp 3841 3857
imp 3858 89
imp 3859 89
imp 258 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 1381
imp 3869 89
imp 3870 89
imp 3833 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3832 3885
imp 3886 89
imp 3828 3887
imp 3888 89
s 3524
+ 3890 1
= 3891 112
imp 3892 89
all 3893
imp 3894 89
imp 3895 191
= 113 3524
imp 3897 89
all 3898
imp 3899 89
= 1312 3330
s 3834
= 169 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 297
all 3907
all 3908
s 3621
* 3910 5
s 3911
= 1046 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 446
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3925 89
imp 3909 3926
imp 3927 89
imp 3928 89
imp 258 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 1406
imp 3938 89
imp 3939 89
imp 3901 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3900 3954
imp 3955 89
imp 3896 3956
imp 3957 89
imp 3958 108
imp 3889 3959
all 3960
all 3961
spec 2119 2121 2307
spec 3962 127 3963
spec 3822 1 3964
spec 3679 5 3965
mp 3378 3966 2307
= 7 590
imp 3968 89
all 3969
imp 3970 89
imp 3971 2043
= 1035 127
imp 1112 2050
imp 3974 89
imp 3975 89
imp 1572 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3471 3993
imp 3994 89
imp 3972 3995
imp 3996 89
+ 590 380
= 3998 1
+ 17 446
+ 51 4000
= 1 3308
= 3308 1
+ 4000 51
+ 112 590
+ 4005 51
= 4006 1
+ 51 446
+ 17 4008
+ 112 313
+ 51 113
= 4010 4011
+ 127 8
+ 5 128
= 4013 4014
all 4015
spec 34 17 2307
spec 4016 51 4017
spec 4012 446 4018
+ 446 51
+ 17 4020
+ 590 51
+ 112 4022
= 4023 113
+ 1 590
= 1030 4025
spec 15 446 2307
spec 4026 51 4027
refl 4021
law 4029
subst 4024 4020 4008 4028 4030
+ 4005 1
+ 112 1030
= 4032 4033
+ 3455 1
= 4035 4013
all 4036
spec 23 17 2307
spec 4037 446 4038
spec 4034 51 4039
subst 4007 4021 4009 4031 4040
subst 4007 4009 4001 4019 4041
s 4000
= 1 4006
+ 4000 0
s 4045
+ 4005 0
s 4047
= 4048 193
add0 4000
law 4050
refl 4046
law 4052
subst 4049 4045 4000 4051 4053
addS 4000 0
law 4055
subst 4007 4046 4043 4054 4056
refl 4004
law 4058
subst 4044 4004 4043 4057 4059
= 3308 193
spec 4026 17 4027
refl 2122
law 4063
subst 4061 2121 4000 4062 4064
subst 4003 4043 4004 4060 4065
subst 4003 4004 4001 4042 4066
subst 4002 2122 4001 4067 4064
+ 51 17
+ 446 4069
+ 51 112
+ 590 4071
= 4072 1
+ 51 2121
+ 51 1312
= 4075 313
refl 4074
law 4077
subst 4076 2121 4000 4062 4078
+ 590 313
+ 51 1030
= 4080 4081
+ 597 8
+ 5 2649
= 4083 4084
all 4085
spec 34 446 2307
spec 4086 51 4087
spec 4082 17 4088
subst 4073 4074 4001 4079 4089
= 3998 1030
= 380 1
+ 17 51
+ 1 112
= 113 4094
spec 15 17 2307
spec 4095 51 4096
+ 112 51
= 1 4098
= 4098 1
+ 17 0
s 4101
s 3299
= 4103 193
add0 17
law 4105
refl 4102
law 4107
subst 4104 4101 17 4106 4108
addS 17 0
law 4110
subst 4100 4102 168 4109 4111
refl 4093
law 4113
subst 4099 4093 168 4112 4114
subst 4092 4093 4069 4097 4115
refl 2950
law 4117
subst 4091 168 4069 4116 4118
subst 3999 4070 4001 4090 4119
subst 3999 4001 2122 4068 4120
subst 3997 2950 2122 4121 2307
mp 3582 3967 4122
mp 204 3512 4123
mp 2245 2307 4124
intro 4125
gen 4126
mp 3380 3457 4127
intro 4128
dne 4129
intro 4130
gen 4131
intro 4132
gen 4133
mp 3025 3307 4134
intro 4135
gen 4136
gen 4137
gen 4138
mp 2202 2949 4139
intro 4140
imp 2043 89
= 112 193
imp 4143 89
all 4144
spec 198 17 2307
mp 4142 4146 2307
= 2246 17
imp 4148 89
all 4149
imp 4150 89
imp 4151 191
= 25 590
imp 4153 89
all 4154
imp 4155 89
= 1177 798
imp 2280 1275
imp 4158 89
imp 4159 89
imp 4157 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4156 4174
imp 4175 89
imp 4152 4176
imp 4177 89
imp 4178 89
all 4179
= 1023 17
imp 4181 89
all 4182
imp 4183 89
imp 4184 191
= 25 597
imp 4186 89
all 4187
imp 4188 89
= 1177 1036
imp 1075 1275
imp 4191 89
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4189 4207
imp 4208 89
imp 4185 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
spec 2041 127 2307
spec 4214 1 4215
spec 130 1 2307
= 3455 1
= 1 112
= 2246 168
imp 4220 89
all 4221
imp 4222 89
= 112 0
imp 4223 4224
+ 638 112
= 4226 798
= 169 1321
imp 4228 89
all 4229
imp 4230 89
imp 4231 297
all 4232
all 4233
s 1222
* 4235 5
s 4236
= 637 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 127
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
imp 4250 89
imp 4234 4251
imp 4252 89
imp 4253 89
imp 258 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
* 59 597
= 4263 17
imp 4264 89
imp 1146 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
imp 2280 4271
imp 4272 89
imp 4273 89
imp 4227 4274
imp 4275 89
imp 4276 89
all 4277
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
imp 758 4288
imp 4289 89
imp 4225 4290
imp 4291 89
s 848
+ 4293 1
= 4294 168
imp 4295 89
all 4296
imp 4297 89
imp 4298 2043
= 4226 1187
= 169 2765
imp 4301 89
all 4302
imp 4303 89
imp 4304 297
all 4305
all 4306
s 1085
* 4308 5
s 4309
= 1046 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 446
= 17 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
imp 4323 89
imp 4307 4324
imp 4325 89
imp 4326 89
imp 258 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4262 2050
imp 4336 89
imp 4337 89
imp 4335 4338
imp 4339 89
imp 4340 89
imp 4300 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 852 4355
imp 4356 89
imp 4299 4357
imp 4358 89
s 1022
+ 4360 1
= 4361 380
imp 4362 89
all 4363
imp 4364 89
imp 4365 4224
= 740 1022
imp 4367 89
all 4368
imp 4369 89
= 1912 1321
s 1038
= 169 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 297
all 4377
all 4378
s 1048
* 4380 5
s 4381
= 1046 4382
imp 4383 89
all 4384
imp 4385 89
* 1 4382
+ 4387 446
= 17 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4386 4393
imp 4394 89
imp 4395 89
imp 4379 4396
imp 4397 89
imp 4398 89
imp 258 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 1948 4268
imp 4408 89
imp 4409 89
imp 4407 4410
imp 4411 89
imp 4412 89
imp 4371 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4370 4427
imp 4428 89
imp 4366 4429
imp 4430 89
= 1023 380
imp 4432 89
all 4433
imp 4434 89
imp 4435 191
= 740 597
imp 4437 89
all 4438
imp 4439 89
= 1912 1036
imp 1075 1951
imp 4442 89
imp 4443 89
imp 4441 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4440 4458
imp 4459 89
imp 4436 4460
imp 4461 89
= 112 8
imp 4462 4463
imp 3240 4464
imp 4431 4465
+ 4235 1
= 4467 636
imp 4468 89
all 4469
imp 4470 89
imp 4471 1028
= 637 1222
imp 4473 89
all 4474
imp 4475 89
= 1733 1648
s 2508
= 169 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 297
all 4483
all 4484
s 2765
* 4486 5
s 4487
= 1046 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 446
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 89
imp 4485 4502
imp 4503 89
imp 4504 89
imp 258 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 1769 1152
imp 4514 89
imp 4515 89
imp 4513 4516
imp 4517 89
imp 4518 89
imp 4477 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4476 4533
imp 4534 89
imp 4472 4535
imp 4536 89
= 2747 127
imp 4538 89
all 4539
imp 4540 89
imp 4541 1306
= 128 765
imp 4543 89
all 4544
imp 4545 89
= 1639 1179
imp 2792 1702
imp 4548 89
imp 4549 89
imp 4547 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4546 4564
imp 4565 89
imp 4542 4566
imp 4567 89
= 2747 636
imp 4569 89
all 4570
imp 4571 89
imp 4572 191
= 637 765
imp 4574 89
all 4575
imp 4576 89
= 1733 1179
imp 2792 1772
imp 4579 89
imp 4580 89
imp 4578 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4577 4595
imp 4596 89
imp 4573 4597
imp 4598 89
= 127 8
imp 4599 4600
imp 4568 4601
imp 4537 4602
all 4603
+ 1921 1
= 4605 638
imp 4606 89
all 4607
imp 4608 89
imp 4609 2043
= 1046 1187
imp 4611 89
all 4612
imp 4613 89
+ 1222 112
= 4615 1085
s 2657
= 169 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 297
all 4622
all 4623
s 4372
* 4625 5
s 4626
= 1046 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 446
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
imp 4640 89
imp 4624 4641
imp 4642 89
imp 4643 89
imp 258 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
= 637 1811
imp 4653 89
all 4654
imp 4655 89
+ 1816 127
= 17 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 4664 89
imp 1808 4665
imp 4666 89
imp 4667 89
imp 258 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 2050
imp 4677 89
imp 4678 89
imp 4652 4679
imp 4680 89
imp 4681 89
imp 4616 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4614 4696
imp 4697 89
imp 4610 4698
imp 4699 89
+ 1187 1
= 4701 446
imp 4702 89
all 4703
imp 4704 89
imp 4705 1306
= 2317 798
imp 4707 89
all 4708
imp 4709 89
= 2405 1084
= 169 2657
imp 4712 89
all 4713
imp 4714 89
imp 4715 297
all 4716
all 4717
* 4372 5
s 4719
= 1046 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 446
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 89
imp 4718 4734
imp 4735 89
imp 4736 89
imp 258 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 3163
imp 4746 89
imp 4747 89
imp 4711 4748
imp 4749 89
imp 4750 89
all 4751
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
imp 4710 4762
imp 4763 89
imp 4706 4764
imp 4765 89
= 4701 638
imp 4767 89
all 4768
imp 4769 89
imp 4770 191
= 1046 798
imp 4772 89
all 4773
imp 4774 89
= 4615 1084
imp 4676 1272
imp 4777 89
imp 4778 89
imp 4745 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4775 4796
imp 4797 89
imp 4771 4798
imp 4799 89
imp 4800 2075
imp 4766 4801
imp 4700 4802
all 4803
all 4804
+ 1742 1
= 4806 636
imp 4807 89
all 4808
imp 4809 89
imp 4810 2043
= 637 1321
imp 4812 89
all 4813
imp 4814 89
= 1733 1048
s 2828
= 169 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 297
all 4822
all 4823
s 4478
* 4825 5
s 4826
= 1046 4827
imp 4828 89
all 4829
imp 4830 89
* 1 4827
+ 4832 446
= 17 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4831 4838
imp 4839 89
imp 4840 89
imp 4824 4841
imp 4842 89
imp 4843 89
imp 258 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 2053
imp 4853 89
imp 4854 89
imp 4816 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4815 4869
imp 4870 89
imp 4811 4871
imp 4872 89
+ 1321 1
= 4874 127
imp 4875 89
all 4876
imp 4877 89
imp 4878 1306
= 128 1036
imp 4880 89
all 4881
imp 4882 89
= 1639 1047
= 169 2828
imp 4885 89
all 4886
imp 4887 89
imp 4888 297
all 4889
all 4890
* 4478 5
s 4892
= 1046 4893
imp 4894 89
all 4895
imp 4896 89
* 1 4893
+ 4898 446
= 17 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4897 4904
imp 4905 89
imp 4906 89
imp 4891 4907
imp 4908 89
imp 4909 89
imp 258 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 1702
imp 4919 89
imp 4920 89
imp 4884 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4883 4935
imp 4936 89
imp 4879 4937
imp 4938 89
= 4874 636
imp 4940 89
all 4941
imp 4942 89
imp 4943 191
= 637 1036
imp 4945 89
all 4946
imp 4947 89
= 1733 1047
imp 4918 1772
imp 4950 89
imp 4951 89
imp 4949 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4948 4966
imp 4967 89
imp 4944 4968
imp 4969 89
imp 4970 2075
imp 4939 4971
imp 4873 4972
all 4973
all 4974
all 4975
spec 2082 446 2307
spec 4976 5 4977
spec 4805 17 4978
spec 4604 1 4979
spec 4466 112 4980
= 4361 5
imp 4982 89
all 4983
imp 4984 89
imp 4985 4224
= 8 1022
imp 4987 89
all 4988
imp 4989 89
= 1436 1321
imp 1495 4268
imp 4992 89
imp 4993 89
imp 4407 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 4990 5011
imp 5012 89
imp 4986 5013
imp 5014 89
subst 5015 127 6 2307 2307
mp 4359 4981 5016
mp 4178 5017 2307
= 1023 5
imp 5019 89
all 5020
imp 5021 89
imp 5022 1028
= 8 597
imp 5024 89
all 5025
imp 5026 89
= 1436 1036
imp 1495 1152
imp 5029 89
imp 5030 89
imp 1075 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5027 5048
imp 5049 89
imp 5023 5050
imp 5051 89
subst 5052 127 6 2307 2307
mp 4292 5018 5053
refl 17
law 5055
subst 4219 17 4094 5054 5056
+ 1 127
= 128 5058
spec 15 112 2307
spec 5059 1 5060
subst 4218 4094 17 5057 5061
mp 114 4217 5062
intro 5063
mp 132 2307 5064
intro 5065
gen 5066
mp 4180 4216 5067
intro 5068
dne 5069
mp 117 2307 5070
intro 5071
gen 5072
mp 4145 4147 5073
intro 5074
dne 5075
mp 108 2307 5076
intro 5077
= 1 5
= 1973 0
imp 5080 89
all 5081
imp 5082 89
imp 5083 1545
= 2 636
imp 5085 89
all 5086
imp 5087 89
= 1547 1022
imp 2007 1605
imp 5090 89
imp 5091 89
imp 5089 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5088 5106
imp 5107 89
imp 5084 5108
imp 5109 89
imp 5083 191
imp 1596 1272
imp 5112 89
imp 5113 89
imp 2007 5114
imp 5115 89
imp 5116 89
imp 5089 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5088 5131
imp 5132 89
imp 5111 5133
imp 5134 89
= 1795 0
imp 5136 89
all 5137
imp 5138 89
imp 5139 1306
= 2 638
imp 5141 89
all 5142
imp 5143 89
= 1547 1222
imp 1596 1378
imp 5146 89
imp 5147 89
imp 1836 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5144 5165
imp 5166 89
imp 5140 5167
imp 5168 89
imp 5139 191
imp 1836 5114
imp 5171 89
imp 5172 89
imp 5145 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5144 5187
imp 5188 89
imp 5170 5189
imp 5190 89
imp 5191 104
imp 5169 5192
= 4294 0
imp 5194 89
all 5195
imp 5196 89
imp 5197 1306
= 2 848
imp 5199 89
all 5200
imp 5201 89
= 1547 1187
imp 4335 5148
imp 5204 89
imp 5205 89
imp 5203 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5202 5220
imp 5221 89
imp 5198 5222
imp 5223 89
imp 5197 191
imp 4335 5114
imp 5226 89
imp 5227 89
imp 5203 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5202 5242
imp 5243 89
imp 5225 5244
imp 5245 89
imp 5246 104
imp 5224 5247
all 5248
= 4361 112
imp 5250 89
all 5251
imp 5252 89
imp 5253 1306
= 113 1022
imp 5255 89
all 5256
imp 5257 89
= 1312 1321
imp 4407 1381
imp 5260 89
imp 5261 89
imp 5259 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5258 5276
imp 5277 89
imp 5254 5278
imp 5279 89
imp 5253 191
imp 4407 1406
imp 5282 89
imp 5283 89
imp 5259 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5258 5298
imp 5299 89
imp 5281 5300
imp 5301 89
imp 5302 104
imp 5280 5303
all 5304
all 5305
spec 1432 380 2307
spec 5306 0 5307
spec 5249 1 5308
spec 5193 51 5309
= 1795 5
imp 5311 89
all 5312
imp 5313 89
imp 5314 1306
= 8 638
imp 5316 89
all 5317
imp 5318 89
= 1436 1222
imp 1495 1378
imp 5321 89
imp 5322 89
imp 1836 5323
imp 5324 89
imp 5325 89
imp 5320 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5319 5340
imp 5341 89
imp 5315 5342
imp 5343 89
subst 5344 17 0 2307 2307
mp 5135 5310 5345
spec 1626 380 2307
mp 5110 5346 5347
refl 1
law 5349
subst 5079 1 51 5348 5350
= 637 0
imp 5352 89
all 5353
imp 5354 89
imp 5355 1545
= 2 127
imp 5357 89
all 5358
imp 5359 89
= 1547 597
imp 1348 1605
imp 5362 89
imp 5363 89
imp 5361 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5360 5378
imp 5379 89
imp 5356 5380
imp 5381 89
imp 5355 1306
imp 1348 5148
imp 5384 89
imp 5385 89
imp 5361 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5360 5400
imp 5401 89
imp 5383 5402
imp 5403 89
= 1046 0
imp 5405 89
all 5406
imp 5407 89
imp 5408 2043
= 2 446
imp 5410 89
all 5411
imp 5412 89
= 1547 765
imp 1596 2050
imp 5415 89
imp 5416 89
imp 1675 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5413 5434
imp 5435 89
imp 5409 5436
imp 5437 89
imp 5408 191
imp 1675 5114
imp 5440 89
imp 5441 89
imp 5414 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5413 5456
imp 5457 89
imp 5439 5458
imp 5459 89
imp 5460 3101
imp 5438 5461
= 2246 0
imp 5463 89
all 5464
imp 5465 89
imp 5466 1306
= 2 590
imp 5468 89
all 5469
imp 5470 89
= 1547 798
imp 2280 5148
imp 5473 89
imp 5474 89
imp 5472 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5471 5489
imp 5490 89
imp 5467 5491
imp 5492 89
imp 5466 191
imp 2280 5114
imp 5495 89
imp 5496 89
imp 5472 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5471 5511
imp 5512 89
imp 5494 5513
imp 5514 89
imp 5515 104
imp 5493 5516
all 5517
spec 3266 0 3267
spec 5518 5 5519
spec 5462 51 5520
= 1046 5
imp 5522 89
all 5523
imp 5524 89
imp 5525 2043
= 8 446
imp 5527 89
all 5528
imp 5529 89
= 1436 765
imp 1495 2050
imp 5532 89
imp 5533 89
imp 1675 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5530 5551
imp 5552 89
imp 5526 5553
imp 5554 89
subst 5555 17 0 2307 2307
mp 5404 5521 5556
spec 1626 112 2307
mp 5382 5557 5558
subst 3101 51 1 5351 5559
mp 104 3104 5560
mp 108 2307 5561
intro 5562
mp 4142 5078 5563
intro 5564
dne 5565
intro 5566
intro 5567
gen 5568
gen 5569
gen 5570
gen 5571
mp 2120 4141 5572
intro 5573
= 4294 638
imp 5575 89
all 5576
imp 5577 89
imp 5578 4224
= 1046 848
imp 5580 89
all 5581
imp 5582 89
= 4615 1187
imp 4676 4268
imp 5585 89
imp 5586 89
imp 4335 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5583 5604
imp 5605 89
imp 5579 5606
imp 5607 89
imp 5578 191
imp 4335 4779
imp 5610 89
imp 5611 89
imp 5584 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5583 5626
imp 5627 89
imp 5609 5628
imp 5629 89
= 112 1
imp 5630 5631
imp 5608 5632
= 4361 848
imp 5634 89
all 5635
imp 5636 89
imp 5637 1306
= 2246 1022
imp 5639 89
all 5640
imp 5641 89
+ 1187 112
= 5643 1321
= 637 4310
imp 5645 89
all 5646
imp 5647 89
+ 4315 127
= 17 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 5656 89
imp 4307 5657
imp 5658 89
imp 5659 89
imp 258 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 1378
imp 5669 89
imp 5670 89
imp 4407 5671
imp 5672 89
imp 5673 89
imp 5644 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5642 5688
imp 5689 89
imp 5638 5690
imp 5691 89
imp 5637 191
imp 5668 1272
imp 5694 89
imp 5695 89
imp 4407 5696
imp 5697 89
imp 5698 89
imp 5644 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5642 5713
imp 5714 89
imp 5693 5715
imp 5716 89
imp 5717 104
imp 5692 5718
all 5719
= 4467 112
imp 5721 89
all 5722
imp 5723 89
imp 5724 1306
= 113 1222
imp 5726 89
all 5727
imp 5728 89
= 1312 1648
imp 4513 1381
imp 5731 89
imp 5732 89
imp 5730 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5729 5747
imp 5748 89
imp 5725 5749
imp 5750 89
imp 5724 191
imp 4513 1406
imp 5753 89
imp 5754 89
imp 5730 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5729 5769
imp 5770 89
imp 5752 5771
imp 5772 89
imp 5773 104
imp 5751 5774
all 5775
all 5776
spec 1432 636 2307
spec 5777 380 5778
spec 5720 17 5779
spec 5633 8 5780
mp 2074 5781 2307
imp 3154 2043
imp 2280 2906
imp 5784 89
imp 5785 89
imp 3160 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 3159 5800
imp 5801 89
imp 5783 5802
imp 5803 89
= 2246 638
imp 5805 89
all 5806
imp 5807 89
imp 5808 191
= 1046 590
imp 5810 89
all 5811
imp 5812 89
= 4615 798
imp 2280 4779
imp 5815 89
imp 5816 89
imp 5814 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5813 5831
imp 5832 89
imp 5809 5833
imp 5834 89
= 25 0
imp 5578 5836
+ 590 127
* 59 5838
= 5839 17
imp 5840 89
imp 1146 5841
imp 5842 89
imp 5843 89
imp 4676 5844
imp 5845 89
imp 5846 89
imp 4335 5847
imp 5848 89
imp 5849 89
imp 5584 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5583 5864
imp 5865 89
imp 5837 5866
imp 5867 89
imp 5835 5868
imp 5804 5869
imp 1027 1306
imp 1075 3586
imp 5872 89
imp 5873 89
imp 1037 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 1034 5888
imp 5889 89
imp 5871 5890
imp 5891 89
= 1023 848
imp 5893 89
all 5894
imp 5895 89
imp 5896 191
= 2246 597
imp 5898 89
all 5899
imp 5900 89
= 5643 1036
imp 1075 5696
imp 5903 89
imp 5904 89
imp 5902 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5901 5919
imp 5920 89
imp 5897 5921
imp 5922 89
imp 5637 216
imp 5668 1843
imp 5925 89
imp 5926 89
imp 4407 5927
imp 5928 89
imp 5929 89
imp 5644 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5642 5944
imp 5945 89
imp 5924 5946
imp 5947 89
imp 5923 5948
imp 5892 5949
all 5950
= 2747 112
imp 5952 89
all 5953
imp 5954 89
imp 5955 1306
= 113 765
imp 5957 89
all 5958
imp 5959 89
= 1312 1179
imp 2792 1381
imp 5962 89
imp 5963 89
imp 5961 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5960 5978
imp 5979 89
imp 5956 5980
imp 5981 89
= 2747 380
imp 5983 89
all 5984
imp 5985 89
imp 5986 191
= 740 765
imp 5988 89
all 5989
imp 5990 89
= 1912 1179
imp 2792 1951
imp 5993 89
imp 5994 89
imp 5992 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 5991 6009
imp 6010 89
imp 5987 6011
imp 6012 89
= 4467 380
imp 6014 89
all 6015
imp 6016 89
imp 6017 216
= 740 1222
imp 6019 89
all 6020
imp 6021 89
= 1912 1648
imp 4513 2010
imp 6024 89
imp 6025 89
imp 6023 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6022 6040
imp 6041 89
imp 6018 6042
imp 6043 89
imp 6013 6044
imp 5982 6045
all 6046
all 6047
spec 2036 127 2307
spec 6048 112 6049
spec 5951 5 6050
spec 5870 1 6051
mp 1723 6052 2307
mp 1793 6053 2307
mp 1867 5782 6054
intro 6055
intro 6056
intro 6057
gen 6058
gen 6059
gen 6060
gen 6061
gen 6062
mp 2083 5574 6063
intro 6064
s 380
+ 6066 1
= 6067 17
imp 6068 89
all 6069
imp 6070 89
imp 6071 191
= 25 380
imp 6073 89
all 6074
imp 6075 89
= 1177 848
= 1046 1923
imp 6078 89
all 6079
imp 6080 89
+ 1928 446
= 17 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 6089 89
imp 1920 6090
imp 6091 89
imp 6092 89
imp 258 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 1275
imp 6102 89
imp 6103 89
imp 6077 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6076 6118
imp 6119 89
imp 6072 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
all 6125
imp 2041 6126
all 6127
imp 322 191
imp 5836 89
all 6130
imp 6131 89
= 1177 0
= 1046 245
imp 6134 89
all 6135
imp 6136 89
+ 250 446
= 17 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6137 6143
imp 6144 89
imp 6145 89
imp 300 6146
imp 6147 89
imp 6148 89
imp 258 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 1275
imp 6158 89
imp 6159 89
imp 6133 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6132 6174
imp 6175 89
imp 6129 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
all 6181
ind 2041
imp 326 1434
imp 216 89
all 6185
imp 6186 89
= 1436 0
imp 6157 1504
imp 6189 89
imp 6190 89
imp 6188 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6187 6205
imp 6206 89
imp 6184 6207
imp 6208 89
spec 6179 0 2307
imp 326 6209
spec 1527 0 2307
spec 6211 1 6212
= 0 1
imp 6214 89
imp 6215 326
imp 97 6216
spec 210 0 2307
spec 6217 1 6218
spec 97 1 2307
mp 97 6219 6220
refl 0
law 6222
subst 191 0 1 2307 6223
mp 191 2307 6224
intro 6225
mp 6215 6221 6226
mp 326 6213 6227
mp 6209 6210 6228
intro 6229
mp 6181 2307 6230
intro 6231
imp 326 1545
imp 6157 1880
imp 6234 89
imp 6235 89
imp 6188 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6187 6250
imp 6251 89
imp 6233 6252
imp 6253 89
spec 6179 51 2307
subst 5079 1 0 2307 5350
spec 1626 0 2307
subst 6254 0 1 6256 6257
mp 6254 6255 6258
intro 6259
mp 6181 2307 6260
intro 6261
mp 192 6232 6262
intro 6263
dne 6264
gen 6265
mp 6182 6183 6266
spec 198 1 2307
mp 192 6268 2307
imp 2114 89
all 6270
imp 6271 89
= 637 17
imp 6273 89
all 6274
imp 6275 89
imp 6276 191
= 25 127
imp 6278 89
all 6279
imp 6280 89
= 1177 597
imp 1348 1275
imp 6283 89
imp 6284 89
imp 6282 6285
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
imp 6296 89
all 6297
imp 6298 89
imp 6281 6299
imp 6300 89
imp 6277 6301
imp 6302 89
imp 6303 89
all 6304
= 1046 17
imp 6306 89
all 6307
imp 6308 89
imp 6309 191
= 25 446
imp 6311 89
all 6312
imp 6313 89
= 1177 765
imp 1675 1275
imp 6316 89
imp 6317 89
imp 6315 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6314 6332
imp 6333 89
imp 6310 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
spec 6339 1 2307
= 1795 127
imp 6341 89
all 6342
imp 6343 89
imp 6344 191
= 128 638
imp 6346 89
all 6347
imp 6348 89
= 1639 1222
imp 1836 2174
imp 6351 89
imp 6352 89
imp 6350 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6349 6367
imp 6368 89
imp 6345 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
= 1046 380
imp 6375 89
all 6376
imp 6377 89
imp 6378 191
= 740 446
imp 6380 89
all 6381
imp 6382 89
= 1912 765
imp 1675 1951
imp 6385 89
imp 6386 89
imp 6384 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6383 6401
imp 6402 89
imp 6379 6403
imp 6404 89
imp 6405 89
all 6406
imp 4180 89
spec 6408 6 2307
= 4294 446
imp 6410 89
all 6411
imp 6412 89
imp 6413 191
= 2317 848
imp 6415 89
all 6416
imp 6417 89
= 2405 1187
imp 4335 2471
imp 6420 89
imp 6421 89
imp 6419 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6418 6436
imp 6437 89
imp 6414 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6344 216
imp 1699 1843
imp 6445 89
imp 6446 89
imp 1836 6447
imp 6448 89
imp 6449 89
imp 6350 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6349 6464
imp 6465 89
imp 6444 6466
imp 6467 89
spec 6441 8 2307
= 4294 5
imp 6470 89
all 6471
imp 6472 89
= 18 0
imp 6473 6474
= 8 848
imp 6476 89
all 6477
imp 6478 89
= 1436 1187
+ 590 446
* 59 6481
= 6482 17
imp 6483 89
imp 1146 6484
imp 6485 89
imp 6486 89
imp 1495 6487
imp 6488 89
imp 6489 89
imp 4335 6490
imp 6491 89
imp 6492 89
imp 6480 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6479 6507
imp 6508 89
imp 6475 6509
imp 6510 89
= 1 127
refl 112
law 6513
subst 6512 112 168 2307 6514
= 2246 636
imp 6516 89
all 6517
imp 6518 89
imp 6519 191
= 637 590
imp 6521 89
all 6522
imp 6523 89
= 1733 798
imp 2280 1772
imp 6526 89
imp 6527 89
imp 6525 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6524 6542
imp 6543 89
imp 6520 6544
imp 6545 89
= 4294 636
imp 6547 89
all 6548
imp 6549 89
imp 6550 5836
= 637 848
imp 6552 89
all 6553
imp 6554 89
= 1733 1187
imp 1769 5844
imp 6557 89
imp 6558 89
imp 4335 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6555 6576
imp 6577 89
imp 6551 6578
imp 6579 89
imp 6546 6580
imp 2609 6581
imp 2613 1306
imp 1075 3163
imp 6584 89
imp 6585 89
imp 2619 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 2618 6600
imp 6601 89
imp 6583 6602
imp 6603 89
= 1023 638
imp 6605 89
all 6606
imp 6607 89
imp 6608 191
= 1046 597
imp 6610 89
all 6611
imp 6612 89
= 4615 1036
imp 1075 4779
imp 6615 89
imp 6616 89
imp 6614 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6613 6631
imp 6632 89
imp 6609 6633
imp 6634 89
= 4361 638
imp 6636 89
all 6637
imp 6638 89
imp 6639 216
= 1046 1022
imp 6641 89
all 6642
imp 6643 89
= 4615 1321
imp 4676 1843
imp 6646 89
imp 6647 89
imp 4407 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6644 6665
imp 6666 89
imp 6640 6667
imp 6668 89
imp 6635 6669
imp 6604 6670
all 6671
spec 6048 17 6049
spec 6672 5 6673
spec 6582 1 6674
mp 2233 6675 2307
mp 6405 6676 2307
subst 6511 168 112 6515 6677
mp 6468 6469 6678
intro 6679
mp 6443 2307 6680
intro 6681
gen 6682
mp 6407 6409 6683
intro 6684
dne 6685
mp 6374 2307 6686
intro 6687
gen 6688
mp 6305 6340 6689
intro 6690
dne 6691
mp 6272 2307 6692
intro 6693
gen 6694
mp 196 6269 6695
intro 6696
dne 6697
mp 6125 2307 6698
intro 6699
+ 281 1
= 6701 5
imp 6702 89
all 6703
imp 6704 89
imp 6705 1545
= 8 168
imp 6707 89
all 6708
imp 6709 89
= 1436 638
= 1046 4237
imp 6712 89
all 6713
imp 6714 89
+ 4242 446
= 17 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6715 6721
imp 6722 89
imp 6723 89
imp 4234 6724
imp 6725 89
imp 6726 89
imp 258 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 1880
imp 6736 89
imp 6737 89
imp 6711 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6710 6752
imp 6753 89
imp 6706 6754
imp 6755 89
spec 6123 51 2307
= 6067 5
imp 6758 89
all 6759
imp 6760 89
imp 6761 1545
= 8 380
imp 6763 89
all 6764
imp 6765 89
= 1436 848
imp 6101 1880
imp 6768 89
imp 6769 89
imp 6767 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6766 6784
imp 6785 89
imp 6762 6786
imp 6787 89
spec 1626 6 2307
subst 6788 0 1 6256 6789
mp 6756 6757 6790
intro 6791
mp 6125 2307 6792
intro 6793
mp 192 6700 6794
intro 6795
dne 6796
gen 6797
intro 6798
gen 6799
mp 6128 6267 6800
mp 2042 6065 6801
intro 6802
imp 1305 89
= 112 17
imp 6805 89
= 17 112
imp 6807 89
imp 5631 89
= 637 5
imp 6810 89
all 6811
imp 6812 89
imp 6809 6813
imp 710 6814
spec 210 17 2307
spec 6815 112 6816
imp 5525 89
imp 6818 5530
spec 240 112 2307
spec 6819 17 6820
mp 6804 6821 2307
mp 1311 6817 6822
subst 4219 17 112 2307 5056
mp 6805 2307 6824
intro 6825
mp 6808 6823 6826
imp 1799 6474
imp 1769 6487
imp 6829 89
imp 6830 89
imp 1836 6831
imp 6832 89
imp 6833 89
imp 1801 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 642 6848
imp 6849 89
imp 6828 6850
imp 6851 89
imp 1727 1306
imp 1769 1378
imp 6854 89
imp 6855 89
imp 1675 6856
imp 6857 89
imp 6858 89
imp 1734 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 1732 6873
imp 6874 89
imp 6853 6875
imp 6876 89
+ 636 5
= 6878 446
imp 3154 4224
imp 2468 4268
imp 6881 89
imp 6882 89
imp 2280 6883
imp 6884 89
imp 6885 89
imp 3160 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 3159 6900
imp 6901 89
imp 6880 6902
imp 6903 89
= 113 0
imp 5578 6905
* 59 3381
= 6907 17
imp 6908 89
imp 1146 6909
imp 6910 89
imp 6911 89
imp 4676 6912
imp 6913 89
imp 6914 89
imp 4335 6915
imp 6916 89
imp 6917 89
imp 5584 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 5583 6932
imp 6933 89
imp 6906 6934
imp 6935 89
imp 5835 6936
imp 6904 6937
imp 6879 6938
+ 638 17
= 6940 590
imp 6941 5950
all 6942
+ 848 17
= 6944 597
= 2747 597
imp 6946 89
all 6947
imp 6948 89
imp 6949 1306
= 2649 765
imp 6951 89
all 6952
imp 6953 89
= 2654 1179
imp 2792 3729
imp 6956 89
imp 6957 89
imp 6955 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6954 6972
imp 6973 89
imp 6950 6974
imp 6975 89
= 2747 1022
imp 6977 89
all 6978
imp 6979 89
imp 6980 191
= 1023 765
imp 6982 89
all 6983
imp 6984 89
+ 1321 112
= 6986 1179
= 637 4382
imp 6988 89
all 6989
imp 6990 89
+ 4387 127
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
imp 4379 7000
imp 7001 89
imp 7002 89
imp 258 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 1272
imp 7012 89
imp 7013 89
imp 2792 7014
imp 7015 89
imp 7016 89
imp 6987 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 6985 7031
imp 7032 89
imp 6981 7033
imp 7034 89
= 4467 1022
imp 7036 89
all 7037
imp 7038 89
imp 7039 216
= 1023 1222
imp 7041 89
all 7042
imp 7043 89
= 6986 1648
imp 7011 1843
imp 7046 89
imp 7047 89
imp 4513 7048
imp 7049 89
imp 7050 89
imp 7045 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7044 7065
imp 7066 89
imp 7040 7067
imp 7068 89
imp 7035 7069
imp 6976 7070
imp 6945 7071
all 7072
all 7073
= 1628 765
= 4701 127
imp 7076 89
all 7077
imp 7078 89
imp 7079 1306
= 128 798
imp 7081 89
all 7082
imp 7083 89
= 1639 1084
imp 4745 1702
imp 7086 89
imp 7087 89
imp 7085 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7084 7102
imp 7103 89
imp 7080 7104
imp 7105 89
= 4701 636
imp 7107 89
all 7108
imp 7109 89
imp 7110 191
= 637 798
imp 7112 89
all 7113
imp 7114 89
= 1733 1084
imp 4745 1772
imp 7117 89
imp 7118 89
imp 7116 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7115 7133
imp 7134 89
imp 7111 7135
imp 7136 89
= 4605 636
imp 7138 89
all 7139
imp 7140 89
imp 7141 216
= 637 1187
imp 7143 89
all 7144
imp 7145 89
= 1733 1085
imp 4652 1846
imp 7148 89
imp 7149 89
imp 7147 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7146 7164
imp 7165 89
imp 7142 7166
imp 7167 89
imp 7137 7168
imp 7106 7169
imp 7075 7170
all 7171
all 7172
all 7173
spec 1874 127 2307
spec 7174 112 7175
spec 7074 1 7176
spec 6943 17 7177
spec 6939 5 7178
mp 1908 7179 2307
mp 3126 7180 2307
mp 6877 7181 2307
mp 6852 2307 7182
intro 7183
gen 7184
mp 1910 6827 7185
intro 7186
dne 7187
mp 2031 2307 7188
intro 7189
imp 1799 191
imp 1836 1772
imp 7192 89
imp 7193 89
imp 1801 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 642 7208
imp 7209 89
imp 7191 7210
imp 7211 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 7216 89
all 7217
imp 7218 89
imp 7219 1545
= 113 112
imp 7221 89
all 7222
imp 7223 89
= 1312 590
imp 1372 1602
imp 7226 89
imp 7227 89
imp 1214 7228
imp 7229 89
imp 7230 89
imp 7225 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7224 7245
imp 7246 89
imp 7220 7247
imp 7248 89
imp 7219 1306
imp 1214 1381
imp 7251 89
imp 7252 89
imp 7225 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7224 7267
imp 7268 89
imp 7250 7269
imp 7270 89
= 637 127
imp 7272 89
all 7273
imp 7274 89
imp 7275 2043
= 128 127
imp 7277 89
all 7278
imp 7279 89
= 1639 597
imp 1348 2588
imp 7282 89
imp 7283 89
imp 7281 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7280 7298
imp 7299 89
imp 7276 7300
imp 7301 89
imp 7275 191
imp 1348 2174
imp 7304 89
imp 7305 89
imp 7281 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7280 7320
imp 7321 89
imp 7303 7322
imp 7323 89
imp 7324 3101
imp 7302 7325
= 1046 446
imp 7327 89
all 7328
imp 7329 89
imp 7330 1306
= 2317 446
imp 7332 89
all 7333
imp 7334 89
= 2405 765
imp 1675 3163
imp 7337 89
imp 7338 89
imp 7336 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7335 7353
imp 7354 89
imp 7331 7355
imp 7356 89
imp 7330 191
imp 1675 2471
imp 7359 89
imp 7360 89
imp 7336 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7335 7375
imp 7376 89
imp 7358 7377
imp 7378 89
imp 7379 104
imp 7357 7380
all 7381
imp 2250 191
imp 2280 1406
imp 7384 89
imp 7385 89
imp 2256 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 2255 7400
imp 7401 89
imp 7383 7402
imp 7403 89
imp 7404 104
imp 2301 7405
all 7406
all 7407
spec 1432 17 2307
spec 7408 17 7409
spec 7382 5 7410
spec 7326 51 7411
imp 3275 2043
imp 1572 2588
imp 7414 89
imp 7415 89
imp 3277 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 710 7430
imp 7431 89
imp 7413 7432
imp 7433 89
subst 7434 112 17 2307 2307
mp 7271 7412 7435
spec 1901 17 2307
mp 7249 7436 7437
refl 5
law 7439
subst 7215 5 51 7438 7440
= 313 51
imp 1793 191
imp 1727 7443
imp 4178 191
imp 4151 7445
all 7446
spec 1300 112 2307
spec 7447 168 7448
spec 7444 1 7449
= 7 636
imp 7451 89
all 7452
imp 7453 89
subst 6512 112 17 2307 6514
spec 92 168 2307
subst 7454 17 112 7455 7456
mp 1906 7450 7457
mp 1972 7458 2307
subst 5079 1 0 7459 5350
add0 51
law 7461
subst 7442 0 1 7460 7462
subst 7214 51 5 7441 7463
refl 8
law 7465
subst 7213 8 51 7464 7466
imp 7454 1545
= 1733 127
imp 1769 1602
imp 7470 89
imp 7471 89
imp 1572 7472
imp 7473 89
imp 7474 89
imp 7469 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 6813 7489
imp 7490 89
imp 7468 7491
imp 7492 89
= 380 193
refl 168
law 7495
subst 7494 17 112 7455 7496
spec 1901 168 2307
subst 7493 168 380 7497 7498
subst 7212 51 8 7467 7499
mp 2031 2307 7500
intro 7501
mp 6806 7190 7502
intro 7503
dne 7504
mp 2031 2307 7505
intro 7506
= 13 0
imp 3148 191
imp 1633 7509
spec 7447 17 7448
spec 7510 5 7511
mp 1305 7512 2307
mp 1402 7513 2307
subst 7215 5 0 7514 7440
= 2 0
= 113 380
imp 7517 89
all 7518
imp 7519 89
imp 710 5525
imp 1633 7521
= 2246 5
imp 7523 89
all 7524
imp 7525 89
imp 108 7526
imp 4151 7527
all 7528
spec 125 380 2307
spec 7529 17 7530
spec 7522 168 7531
mp 1305 7532 2307
spec 102 17 2307
mp 7520 7533 7534
mp 1906 7450 7535
mp 1972 7536 2307
subst 5079 1 0 7537 5350
add0 0
law 7539
subst 7516 0 1 7538 7540
subst 7508 0 5 7515 7541
subst 7213 8 0 7542 7466
imp 5314 1434
imp 1836 1504
imp 7545 89
imp 7546 89
imp 5320 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 5319 7561
imp 7562 89
imp 7544 7563
imp 7564 89
imp 5314 7565
spec 1527 380 2307
spec 7566 168 7567
= 1795 6
imp 7569 89
all 7570
imp 7571 89
imp 5525 7572
spec 175 380 2307
spec 7573 17 7574
mp 1305 7575 2307
mp 1977 7568 7576
subst 7212 0 8 7543 7577
mp 2031 2307 7578
intro 7579
mp 6804 7507 7580
intro 7581
dne 7582
intro 7583
intro 7584
gen 7585
gen 7586
gen 7587
gen 7588
mp 2037 6803 7589
intro 7590
spec 892 1 2307
= 169 17
imp 7593 89
all 7594
imp 7595 89
imp 7596 1545
= 25 17
imp 7598 89
all 7599
imp 7600 89
= 1177 446
imp 1249 1602
imp 7603 89
imp 7604 89
imp 1461 7605
imp 7606 89
imp 7607 89
imp 7602 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7601 7622
imp 7623 89
imp 7597 7624
imp 7625 89
* 52 51
= 7627 1
+ 5 0
= 7629 5
= 4101 17
= 1597 5
imp 7632 7249
imp 917 7633
imp 1016 7634
imp 1016 7635
imp 7631 7636
= 3299 112
= 1046 1121
imp 7639 89
all 7640
imp 7641 89
+ 1126 446
= 17 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 89
imp 1119 7651
imp 7652 89
imp 7653 89
imp 258 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 637 1121
imp 7663 89
all 7664
imp 7665 89
+ 1126 127
= 17 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 89
imp 1119 7675
imp 7676 89
imp 7677 89
imp 258 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7275 1545
imp 1699 1602
imp 7688 89
imp 7689 89
imp 1348 7690
imp 7691 89
imp 7692 89
imp 7281 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7280 7707
imp 7708 89
imp 7687 7709
imp 7710 89
imp 1598 7711
imp 917 7712
imp 7686 7713
imp 7662 7714
imp 7638 7715
all 7716
= 3026 127
imp 7330 1545
imp 2468 1602
imp 7720 89
imp 7721 89
imp 1675 7722
imp 7723 89
imp 7724 89
imp 7336 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7335 7739
imp 7740 89
imp 7719 7741
imp 7742 89
imp 1598 7743
imp 917 7744
imp 1495 7745
imp 1572 7746
imp 7718 7747
all 7748
all 7749
= 2246 590
imp 7751 89
all 7752
imp 7753 89
imp 7754 1545
= 1030 590
imp 7756 89
all 7757
imp 7758 89
= 1035 798
imp 1112 1602
imp 7761 89
imp 7762 89
imp 2280 7763
imp 7764 89
imp 7765 89
imp 7760 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7759 7780
imp 7781 89
imp 7755 7782
imp 7783 89
imp 1598 7784
imp 1146 7785
imp 1249 7786
imp 1461 7787
imp 7602 7788
all 7789
all 7790
all 7791
= 1023 597
imp 7793 89
all 7794
imp 7795 89
imp 7796 1028
= 2649 597
imp 7798 89
all 7799
imp 7800 89
= 2654 1036
imp 2718 1152
imp 7803 89
imp 7804 89
imp 1075 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7801 7822
imp 7823 89
imp 7797 7824
imp 7825 89
imp 1251 7826
imp 1146 7827
imp 1372 7828
imp 1214 7829
imp 7225 7830
all 7831
all 7832
all 7833
all 7834
= 2747 590
imp 7836 89
all 7837
imp 7838 89
imp 7839 1028
= 1030 765
imp 7841 89
all 7842
imp 7843 89
= 1035 1179
imp 2792 1155
imp 7846 89
imp 7847 89
imp 7845 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7844 7862
imp 7863 89
imp 7840 7864
imp 7865 89
imp 1251 7866
imp 1146 7867
imp 1249 7868
imp 1348 7869
imp 6282 7870
all 7871
all 7872
all 7873
all 7874
all 7875
spec 1539 5 2307
spec 7876 5 7877
spec 7835 51 7878
spec 7792 0 7879
spec 7750 1 7880
spec 7717 1 7881
spec 7637 51 7882
add0 5
law 7884
mp 7630 7883 7885
mp 847 7886 2307
mp 847 7887 2307
mp 312 7888 2307
* 5 51
* 7890 51
= 7891 1
spec 53 1 2307
= 7891 52
refl 7627
law 7895
subst 7894 52 1 7893 7896
subst 7892 52 1 7893 7897
mp 7628 7889 7898
mp 7626 2307 7899
intro 7900
gen 7901
mp 891 7592 7902
intro 7903
dne 7904
gen 7905
mp 1902 7591 7906
intro 7907
= 740 1224
imp 7909 89
all 7910
imp 7911 89
+ 1229 112
= 17 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
imp 7920 89
imp 1221 7921
imp 7922 89
imp 7923 89
imp 258 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
spec 892 127 2307
imp 5578 6474
imp 4676 6487
imp 7937 89
imp 7938 89
imp 4335 7939
imp 7940 89
imp 7941 89
imp 5584 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 5583 7956
imp 7957 89
imp 7936 7958
imp 7959 89
+ 112 17
= 7961 0
imp 5637 7962
+ 597 590
* 59 7964
= 7965 17
imp 7966 89
imp 1146 7967
imp 7968 89
imp 7969 89
imp 5668 7970
imp 7971 89
imp 7972 89
imp 4407 7973
imp 7974 89
imp 7975 89
imp 5644 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 5642 7990
imp 7991 89
imp 7963 7992
imp 7993 89
imp 7039 6188
+ 765 597
* 59 7996
= 7997 17
imp 7998 89
imp 1146 7999
imp 8000 89
imp 8001 89
imp 7011 8002
imp 8003 89
imp 8004 89
imp 4513 8005
imp 8006 89
imp 8007 89
imp 7045 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 7044 8022
imp 8023 89
imp 7995 8024
imp 8025 89
* 638 1
* 1120 8027
* 8028 1436
* 1022 17
= 8029 8030
* 1222 112
s 8032
+ 8033 1
= 8034 4237
imp 8035 89
all 8036
imp 8037 89
+ 4242 8032
= 17 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8038 8044
imp 8045 89
imp 8046 89
imp 4234 8047
imp 8048 89
imp 8049 89
imp 258 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
* 1187 127
s 8059
+ 8060 1
= 8061 1923
imp 8062 89
all 8063
imp 8064 89
+ 1928 8059
= 17 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8065 8071
imp 8072 89
imp 8073 89
imp 1920 8074
imp 8075 89
imp 8076 89
imp 258 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
* 1321 446
s 8086
+ 8087 1
= 8088 1744
imp 8089 89
all 8090
imp 8091 89
+ 1749 8086
= 17 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8092 8098
imp 8099 89
imp 8100 89
imp 1741 8101
imp 8102 89
imp 8103 89
imp 258 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
+ 848 638
= 8113 1022
+ 1022 848
= 8115 1222
* 1648 590
s 8117
+ 8118 1
= 8119 1811
imp 8120 89
all 8121
imp 8122 89
+ 1816 8117
= 17 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8123 8129
imp 8130 89
imp 8131 89
imp 1808 8132
imp 8133 89
imp 8134 89
imp 258 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
= 740 1923
imp 8144 89
all 8145
imp 8146 89
+ 1928 112
= 17 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 89
imp 1920 8156
imp 8157 89
imp 8158 89
imp 258 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
* 8030 1
* 8168 1837
= 8169 8032
= 4605 1222
imp 8171 89
all 8172
imp 8173 89
= 1837 0
imp 8174 8175
= 2747 1187
imp 8177 89
all 8178
imp 8179 89
+ 1648 112
= 8181 1085
= 637 4488
imp 8183 89
all 8184
imp 8185 89
+ 4493 127
= 17 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8186 8192
imp 8193 89
imp 8194 89
imp 4485 8195
imp 8196 89
imp 8197 89
imp 258 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
+ 798 765
* 59 8207
= 8208 17
imp 8209 89
imp 1146 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
imp 8215 89
imp 4652 8216
imp 8217 89
imp 8218 89
imp 8182 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8180 8233
imp 8234 89
imp 8176 8235
imp 8236 89
imp 8170 8237
imp 8167 8238
imp 8112 8239
imp 8143 8240
imp 8116 8241
+ 1222 1022
= 8243 1187
* 1085 597
s 8245
+ 8246 1
= 8247 4310
imp 8248 89
all 8249
imp 8250 89
+ 4315 8245
= 17 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8251 8257
imp 8258 89
imp 8259 89
imp 4307 8260
imp 8261 89
imp 8262 89
imp 258 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
= 740 1744
imp 8272 89
all 8273
imp 8274 89
+ 1749 112
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
imp 1741 8284
imp 8285 89
imp 8286 89
imp 258 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
= 6482 8059
= 4806 1187
imp 8297 89
all 8298
imp 8299 89
= 6481 0
imp 8300 8301
= 4701 1321
imp 8303 89
all 8304
imp 8305 89
+ 1085 112
= 8307 1048
= 637 4627
imp 8309 89
all 8310
imp 8311 89
+ 4632 127
= 17 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8312 8318
imp 8319 89
imp 8320 89
imp 4624 8321
imp 8322 89
imp 8323 89
imp 258 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
+ 1036 798
* 59 8333
= 8334 17
imp 8335 89
imp 1146 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
imp 8341 89
imp 4852 8342
imp 8343 89
imp 8344 89
imp 8308 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8306 8359
imp 8360 89
imp 8302 8361
imp 8362 89
imp 8296 8363
imp 8295 8364
imp 4676 8365
imp 8271 8366
imp 8244 8367
all 8368
+ 1187 1222
= 8370 1321
= 740 1811
imp 8372 89
all 8373
imp 8374 89
+ 1816 112
= 17 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8375 8381
imp 8382 89
imp 8383 89
imp 1808 8384
imp 8385 89
imp 8386 89
imp 258 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
+ 1809 1
= 8396 1321
imp 8397 89
all 8398
imp 8399 89
= 7964 0
imp 8400 8401
= 4874 1648
imp 8403 89
all 8404
imp 8405 89
+ 1048 112
= 8407 2765
v n19
s 8409
= 169 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 297
all 8415
all 8416
s 4617
* 8418 5
s 8419
= 1046 8420
imp 8421 89
all 8422
imp 8423 89
* 1 8420
+ 8425 446
= 17 8426
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8424 8431
imp 8432 89
imp 8433 89
imp 8417 8434
imp 8435 89
imp 8436 89
imp 258 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
= 637 4827
imp 8446 89
all 8447
imp 8448 89
+ 4832 127
= 17 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8449 8455
imp 8456 89
imp 8457 89
imp 4824 8458
imp 8459 89
imp 8460 89
imp 258 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
+ 1179 1036
* 59 8470
= 8471 17
imp 8472 89
imp 1146 8473
imp 8474 89
imp 8475 89
imp 8469 8476
imp 8477 89
imp 8478 89
imp 8445 8479
imp 8480 89
imp 8481 89
imp 8408 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8406 8496
imp 8497 89
imp 8402 8498
imp 8499 89
imp 7966 8500
imp 8395 8501
imp 5668 8502
imp 4407 8503
imp 8371 8504
all 8505
all 8506
+ 4308 1
= 8508 1648
imp 8509 89
all 8510
imp 8511 89
= 7996 0
imp 8512 8513
+ 1648 1
= 8515 1085
imp 8516 89
all 8517
imp 8518 89
+ 2765 112
= 8520 4372
v n20
s 8522
= 169 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 297
all 8528
all 8529
s 4817
* 8531 5
s 8532
= 1046 8533
imp 8534 89
all 8535
imp 8536 89
* 1 8533
+ 8538 446
= 17 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8537 8544
imp 8545 89
imp 8546 89
imp 8530 8547
imp 8548 89
imp 8549 89
imp 258 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
= 637 8420
imp 8559 89
all 8560
imp 8561 89
+ 8425 127
= 17 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8562 8568
imp 8569 89
imp 8570 89
imp 8417 8571
imp 8572 89
imp 8573 89
imp 258 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
+ 1084 1179
* 59 8583
= 8584 17
imp 8585 89
imp 1146 8586
imp 8587 89
imp 8588 89
imp 8582 8589
imp 8590 89
imp 8591 89
imp 8558 8592
imp 8593 89
imp 8594 89
imp 8521 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8519 8609
imp 8610 89
imp 8514 8611
imp 8612 89
imp 7998 8613
imp 1146 8614
imp 7011 8615
imp 4513 8616
imp 7045 8617
all 8618
all 8619
all 8620
+ 4380 1
= 8622 1085
imp 8623 89
all 8624
imp 8625 89
imp 8626 1028
+ 1085 1
= 8628 1048
imp 8629 89
all 8630
imp 8631 89
+ 4372 112
= 8633 4478
v n21
s 8635
= 169 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 297
all 8641
all 8642
s 8410
* 8644 5
s 8645
= 1046 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 446
= 17 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
imp 8659 89
imp 8643 8660
imp 8661 89
imp 8662 89
imp 258 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
= 637 8533
imp 8672 89
all 8673
imp 8674 89
+ 8538 127
= 17 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8683 89
imp 8530 8684
imp 8685 89
imp 8686 89
imp 258 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 1152
imp 8696 89
imp 8697 89
imp 8671 8698
imp 8699 89
imp 8700 89
imp 8634 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8632 8715
imp 8716 89
imp 8627 8717
imp 8718 89
imp 1251 8719
imp 1146 8720
imp 8206 8721
imp 4652 8722
imp 8182 8723
all 8724
all 8725
all 8726
all 8727
= 1177 1048
+ 4486 1
= 8730 590
imp 8731 89
all 8732
imp 8733 89
imp 8734 1028
= 1030 2765
imp 8736 89
all 8737
imp 8738 89
= 1035 4617
v n22
s 8741
= 169 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 297
all 8747
all 8748
s 8523
* 8750 5
s 8751
= 1046 8752
imp 8753 89
all 8754
imp 8755 89
* 1 8752
+ 8757 446
= 17 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8756 8763
imp 8764 89
imp 8765 89
imp 8749 8766
imp 8767 89
imp 8768 89
imp 258 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 1155
imp 8778 89
imp 8779 89
imp 8740 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8739 8794
imp 8795 89
imp 8735 8796
imp 8797 89
imp 1251 8798
imp 1146 8799
imp 1249 8800
imp 4852 8801
imp 8729 8802
all 8803
all 8804
all 8805
all 8806
all 8807
spec 1539 1022 2307
spec 8808 848 8809
spec 8728 1436 8810
spec 8621 638 8811
spec 8507 8030 8812
spec 8369 1120 8813
spec 8242 8027 8814
= 8115 1
+ 848 446
s 8817
+ 1022 590
s 8819
= 8820 193
refl 8818
law 8822
subst 8821 8817 597 2307 8823
+ 446 590
+ 51 8825
+ 51 8826
= 1 8820
= 8820 1
+ 8826 51
+ 590 597
+ 51 8831
+ 8832 51
= 8833 1
+ 8825 51
+ 51 8835
+ 8831 51
+ 51 8837
= 8838 313
= 8837 1
+ 51 590
+ 446 8841
spec 4082 590 4088
+ 446 4022
+ 597 51
+ 590 8845
= 8846 1030
+ 1 597
= 2649 8848
spec 15 590 2307
spec 8849 51 8850
refl 8844
law 8852
subst 8847 4022 8841 8851 8853
+ 8831 1
+ 590 2649
= 8855 8856
+ 597 5
+ 8858 1
= 8859 4083
all 8860
spec 23 446 2307
spec 8861 590 8862
spec 8857 51 8863
subst 8840 8844 8842 8854 8864
subst 8840 8842 8826 8843 8865
refl 8836
law 8867
subst 8839 8835 8826 8866 8868
+ 8832 1
+ 51 8855
= 8870 8871
+ 51 5
+ 8873 1
+ 51 8
= 8874 8875
all 8876
spec 23 51 2307
spec 8877 8825 8878
spec 8872 51 8879
subst 8834 8836 8827 8869 8880
s 8826
= 1 8833
+ 8826 0
s 8884
+ 8832 0
s 8886
= 8887 193
add0 8826
law 8889
refl 8885
law 8891
subst 8888 8884 8826 8890 8892
addS 8826 0
law 8894
subst 8834 8885 8882 8893 8895
refl 8830
law 8897
subst 8883 8830 8882 8896 8898
= 8819 1
+ 8841 446
+ 51 597
+ 8902 590
= 8903 1
+ 51 6481
+ 51 7964
= 8906 313
spec 8849 446 8850
refl 8905
law 8909
subst 8907 6481 8825 8908 8910
+ 8902 1
+ 51 2649
= 8912 8913
spec 8877 590 8878
spec 8914 446 8915
subst 8904 8905 8826 8911 8916
= 8819 4025
= 1022 1
= 1 8845
= 8845 1
+ 590 0
s 8922
s 3038
= 8924 193
add0 590
law 8926
refl 8923
law 8928
subst 8925 8922 590 8927 8929
addS 590 0
law 8931
subst 8921 8923 848 8930 8932
refl 4022
law 8934
subst 8920 4022 848 8933 8935
subst 8919 4022 8841 8851 8936
refl 8817
law 8938
subst 8918 848 8841 8937 8939
subst 8900 8901 8826 8917 8940
subst 8821 8817 8826 8941 8823
subst 8829 8882 8830 8899 8942
subst 8829 8830 8827 8881 8943
subst 8828 8818 8827 8944 8823
+ 8841 4008
+ 8902 8841
= 8947 1
+ 590 4008
+ 51 8949
+ 597 8841
+ 51 8951
= 8952 313
= 8951 1
+ 597 313
= 8955 8913
+ 765 8
+ 765 1
+ 5 8958
= 8957 8959
all 8960
spec 34 590 2307
spec 8961 51 8962
spec 8956 446 8963
subst 8954 8905 8826 8911 8964
refl 8950
law 8966
subst 8953 8949 8826 8965 8967
spec 8914 4008 8915
subst 8948 8950 8827 8968 8969
+ 8841 638
+ 8902 848
= 8972 8912
= 848 1
= 1 4022
= 4022 1
+ 446 0
s 8977
= 8923 193
add0 446
law 8980
refl 8978
law 8982
subst 8979 8977 446 8981 8983
addS 446 0
law 8985
subst 8976 8978 638 8984 8986
refl 4020
law 8988
subst 8975 4020 638 8987 8989
subst 8974 4020 4008 4028 8990
refl 8971
law 8992
subst 8973 638 4008 8991 8993
+ 1 848
= 8115 8995
refl 8113
law 8997
subst 8996 848 8841 8937 8998
subst 8816 8971 8946 8994 8999
subst 8816 8946 8827 8970 9000
subst 8816 8827 8818 8945 9001
subst 8816 8818 1022 8824 9002
mp 8114 8815 9003
= 740 1650
imp 9005 89
all 9006
imp 9007 89
+ 1655 112
= 17 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9008 9014
imp 9015 89
imp 9016 89
imp 1647 9017
imp 9018 89
imp 9019 89
imp 258 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
* 1648 112
s 9029
+ 9030 1
= 9031 1811
imp 9032 89
all 9033
imp 9034 89
+ 1816 9029
= 17 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
imp 9043 89
imp 1808 9044
imp 9045 89
imp 9046 89
imp 258 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9028 9055
spec 888 597 2307
spec 9056 17 9057
mp 1348 9058 2307
mp 8112 9004 9059
= 740 1323
imp 9061 89
all 9062
imp 9063 89
+ 1328 112
= 17 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9064 9070
imp 9071 89
imp 9072 89
imp 1320 9073
imp 9074 89
imp 9075 89
imp 258 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
* 1321 112
s 9085
+ 9086 1
= 9087 1744
imp 9088 89
all 9089
imp 9090 89
+ 1749 9085
= 17 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9091 9097
imp 9098 89
imp 9099 89
imp 1741 9100
imp 9101 89
imp 9102 89
imp 258 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9084 9111
spec 888 590 2307
spec 9112 5 9113
mp 1372 9114 2307
mp 8085 9060 9115
= 740 1189
imp 9117 89
all 9118
imp 9119 89
+ 1194 112
= 17 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 9128 89
imp 1186 9129
imp 9130 89
imp 9131 89
imp 258 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
* 1187 112
s 9141
+ 9142 1
= 9143 1923
imp 9144 89
all 9145
imp 9146 89
+ 1928 9141
= 17 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9147 9153
imp 9154 89
imp 9155 89
imp 1920 9156
imp 9157 89
imp 9158 89
imp 258 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9140 9167
spec 888 446 2307
spec 9168 1 9169
mp 7932 9170 2307
mp 8058 9116 9171
* 8030 1120
* 9173 1837
= 9174 1
* 5 8027
* 9176 127
* 848 9177
* 1120 1
* 9179 112
* 638 9180
+ 9178 9181
* 17 1120
* 9183 446
* 1022 9184
* 8030 5
* 9186 127
* 848 9187
+ 9185 9188
= 9189 1
* 848 17
* 638 17
+ 9191 9192
* 1022 112
* 848 112
+ 9194 9195
* 193 112
= 9196 9197
= 1 765
= 1 8819
subst 9200 8817 597 2307 8939
refl 597
law 9202
subst 9199 597 8817 9201 9203
= 9196 1
* 17 446
* 17 590
+ 9206 9207
+ 17 9208
+ 17 9209
* 8818 17
* 8820 112
= 1 9212
= 9212 1
* 8827 17
+ 51 8832
* 9216 112
= 9217 1
* 51 17
* 8826 17
+ 9219 9220
* 51 112
* 8832 112
+ 9222 9223
= 9224 1
+ 17 9220
+ 112 9223
= 9227 113
= 9223 1
* 8825 17
+ 9219 9230
* 8831 112
+ 9222 9232
= 9233 1
+ 17 9230
+ 112 9232
= 9236 113
= 9232 1
* 446 17
* 590 17
+ 9239 9240
* 590 112
* 597 112
+ 9242 9243
= 9244 1
+ 9206 9240
* 112 590
+ 9247 9243
+ 9247 1
= 9248 9249
* 597 1
* 1 597
= 9251 9252
spec 66 590 2307
spec 9253 17 9254
refl 9246
law 9256
subst 9250 9240 9207 9255 9257
+ 1 9243
= 9244 9259
* 590 1
* 1 590
= 9261 9262
spec 66 446 2307
spec 9263 17 9264
refl 9241
law 9266
subst 9260 9239 9206 9265 9267
subst 9245 9246 9208 9258 9268
* 8831 1
+ 9261 9251
= 9270 9271
* 8858 1
+ 9251 59
= 9273 9274
all 9275
spec 80 446 2307
spec 9276 590 9277
spec 9272 17 9278
subst 9238 9241 9208 9269 9279
refl 9235
law 9281
subst 9237 9230 9208 9280 9282
+ 1 9232
= 9233 9284
spec 56 17 2307
refl 9231
law 9287
subst 9285 9219 17 9286 9288
subst 9234 9235 9209 9283 9289
* 8832 1
+ 55 9270
= 9291 9292
* 8873 1
+ 55 59
= 9294 9295
all 9296
spec 80 51 2307
spec 9297 8825 9298
spec 9293 17 9299
subst 9229 9231 9209 9290 9300
refl 9226
law 9302
subst 9228 9220 9209 9301 9303
+ 1 9223
= 9224 9305
refl 9221
law 9307
subst 9306 9219 17 9286 9308
subst 9225 9226 9210 9304 9309
* 9216 1
+ 55 9291
= 9311 9312
spec 9297 8826 9298
spec 9313 17 9314
subst 9218 9221 9210 9310 9315
* 1 112
= 9212 9317
refl 9211
law 9319
subst 9318 8818 8827 8944 9320
subst 9214 9215 9210 9316 9321
subst 9213 9211 9210 9322 9320
+ 17 9207
+ 17 9206
+ 9324 9325
* 112 597
+ 112 9327
+ 112 9247
+ 9328 9329
= 9330 1
+ 9207 9325
+ 17 9332
+ 9327 9329
+ 112 9334
= 9335 113
= 9334 1
+ 9207 9206
+ 17 9338
+ 9327 9247
+ 112 9340
= 9341 113
+ 9327 1
+ 1 9327
= 9343 9344
spec 15 9207 2307
spec 9345 9206 9346
refl 9339
law 9348
subst 9342 9338 9208 9347 9349
+ 9327 113
+ 112 9343
= 9351 9352
* 127 765
+ 9354 8
+ 9354 1
+ 5 9356
= 9355 9357
all 9358
spec 34 9207 2307
spec 9359 17 9360
spec 9353 9206 9361
subst 9337 9339 9209 9350 9362
refl 9333
law 9364
subst 9336 9332 9209 9363 9365
+ 9328 1
= 9367 9352
spec 4037 9207 4038
spec 9368 9325 9369
subst 9331 9333 9210 9366 9370
+ 9324 9192
+ 9328 9195
= 9373 9367
= 9195 1
* 4008 17
* 8841 112
= 9377 1
+ 9219 9239
+ 9222 9242
= 9380 1
+ 17 9239
+ 112 9242
= 9383 113
refl 9382
law 9385
subst 9384 9239 9206 9265 9386
+ 1 9242
= 9380 9388
refl 9379
law 9390
subst 9389 9219 17 9286 9391
subst 9381 9382 9325 9387 9392
* 8841 1
+ 55 9261
= 9394 9395
spec 9297 446 9298
spec 9396 17 9397
subst 9378 9379 9325 9393 9398
= 9195 9317
refl 9192
law 9401
subst 9400 638 4008 8991 9402
subst 9375 9376 9325 9399 9403
refl 9372
law 9405
subst 9374 9192 9325 9404 9406
+ 1 9195
= 9196 9408
= 9194 1
* 8841 17
* 8902 112
= 9412 1
+ 9219 9240
+ 9222 9243
= 9415 1
+ 17 9240
+ 112 9243
= 9418 113
refl 9417
law 9420
subst 9419 9240 9207 9255 9421
= 9415 9259
refl 9414
law 9424
subst 9423 9219 17 9286 9425
subst 9416 9417 9324 9422 9426
* 8902 1
+ 55 9251
= 9428 9429
spec 9297 590 9298
spec 9430 17 9431
subst 9413 9414 9324 9427 9432
= 9194 9317
refl 9191
law 9435
subst 9434 848 8841 8937 9436
subst 9410 9411 9324 9433 9437
refl 9193
law 9439
subst 9409 9191 9324 9438 9440
subst 9205 9372 9326 9407 9441
subst 9205 9326 9210 9371 9442
subst 9205 9210 9211 9323 9443
subst 9198 8817 597 9204 9444
* 1022 1
+ 9446 9188
= 9447 9196
= 1 9184
+ 590 638
= 9450 597
imp 6949 1028
imp 2792 7805
imp 9453 89
imp 9454 89
imp 6955 9455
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
imp 9466 89
all 9467
imp 9468 89
imp 6954 9469
imp 9470 89
imp 9452 9471
imp 9472 89
= 4701 765
imp 9474 89
all 9475
imp 9476 89
= 446 0
imp 9477 9478
= 8958 798
imp 9480 89
all 9481
imp 9482 89
+ 1179 112
= 9484 1084
= 637 2767
imp 9486 89
all 9487
imp 9488 89
+ 2772 127
= 17 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9489 9495
imp 9496 89
imp 9497 89
imp 2764 9498
imp 9499 89
imp 9500 89
imp 258 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
* 59 798
= 9510 17
imp 9511 89
imp 1146 9512
imp 9513 89
imp 9514 89
imp 9509 9515
imp 9516 89
imp 9517 89
imp 4745 9518
imp 9519 89
imp 9520 89
imp 9485 9521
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
imp 9532 89
all 9533
imp 9534 89
imp 9483 9535
imp 9536 89
imp 9479 9537
imp 9538 89
+ 597 848
= 9540 765
= 2246 1650
imp 9542 89
all 9543
imp 9544 89
+ 1655 590
= 17 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9545 9551
imp 9552 89
imp 9553 89
imp 1647 9554
imp 9555 89
imp 9556 89
imp 258 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
* 70 446
= 9566 112
imp 8167 9567
imp 1348 9568
imp 9565 9569
imp 9541 9570
imp 9539 9571
= 4874 798
imp 9573 89
all 9574
imp 9575 89
= 590 0
imp 9576 9577
+ 798 1
= 9579 1036
imp 9580 89
all 9581
imp 9582 89
+ 1084 112
= 9584 1047
= 637 4720
imp 9586 89
all 9587
imp 9588 89
+ 4725 127
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 4718 9598
imp 9599 89
imp 9600 89
imp 258 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
* 59 1036
= 9610 17
imp 9611 89
imp 1146 9612
imp 9613 89
imp 9614 89
imp 9609 9615
imp 9616 89
imp 9617 89
imp 4918 9618
imp 9619 89
imp 9620 89
imp 9585 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9583 9635
imp 9636 89
imp 9578 9637
imp 9638 89
+ 765 1022
= 9640 798
= 1023 1087
imp 9642 89
all 9643
imp 9644 89
+ 1092 597
= 17 9646
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 9645 9651
imp 9652 89
imp 9653 89
imp 1083 9654
imp 9655 89
imp 9656 89
imp 258 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
= 2045 127
imp 8295 9666
imp 2468 9667
imp 9665 9668
imp 9641 9669
imp 9639 9670
all 9671
= 8515 1036
imp 9673 89
all 9674
imp 9675 89
= 597 0
imp 9676 9677
+ 1036 1
= 9679 1179
imp 9680 89
all 9681
imp 9682 89
+ 1047 112
= 9684 1076
= 169 8409
imp 9686 89
all 9687
imp 9688 89
imp 9689 297
all 9690
all 9691
* 4617 5
s 9693
= 1046 9694
imp 9695 89
all 9696
imp 9697 89
* 1 9694
+ 9699 446
= 17 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9698 9705
imp 9706 89
imp 9707 89
imp 9692 9708
imp 9709 89
imp 9710 89
imp 258 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
= 637 4893
imp 9720 89
all 9721
imp 9722 89
+ 4898 127
= 17 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9723 9729
imp 9730 89
imp 9731 89
imp 4891 9732
imp 9733 89
imp 9734 89
imp 258 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
* 59 1179
= 9744 17
imp 9745 89
imp 1146 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
imp 9751 89
imp 9719 9752
imp 9753 89
imp 9754 89
imp 9685 9755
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
imp 9683 9769
imp 9770 89
imp 9678 9771
imp 9772 89
+ 798 1222
= 9774 1036
imp 8395 4264
imp 1112 9776
imp 1075 9777
imp 9775 9778
imp 9773 9779
all 9780
all 9781
= 8628 1179
imp 9783 89
all 9784
imp 9785 89
= 765 0
imp 9786 9787
+ 1179 1
= 9789 1084
imp 9790 89
all 9791
imp 9792 89
+ 1076 112
= 9794 1038
= 169 8522
imp 9796 89
all 9797
imp 9798 89
imp 9799 297
all 9800
all 9801
* 4817 5
s 9803
= 1046 9804
imp 9805 89
all 9806
imp 9807 89
* 1 9804
+ 9809 446
= 17 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9808 9815
imp 9816 89
imp 9817 89
imp 9802 9818
imp 9819 89
imp 9820 89
imp 258 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
= 637 9694
imp 9830 89
all 9831
imp 9832 89
+ 9699 127
= 17 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9833 9839
imp 9840 89
imp 9841 89
imp 9692 9842
imp 9843 89
imp 9844 89
imp 258 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
* 59 1084
= 9854 17
imp 9855 89
imp 1146 9856
imp 9857 89
imp 9858 89
imp 9853 9859
imp 9860 89
imp 9861 89
imp 9829 9862
imp 9863 89
imp 9864 89
imp 9795 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9793 9879
imp 9880 89
imp 9788 9881
imp 9882 89
imp 1146 1148
imp 2718 9884
imp 2792 9885
imp 6955 9886
imp 9883 9887
all 9888
all 9889
all 9890
+ 1048 1
= 9892 1084
imp 9893 89
all 9894
imp 9895 89
imp 9896 1028
+ 1084 1
= 9898 1047
imp 9899 89
all 9900
imp 9901 89
+ 1038 112
= 9903 2508
= 169 8635
imp 9905 89
all 9906
imp 9907 89
imp 9908 297
all 9909
all 9910
* 8410 5
s 9912
= 1046 9913
imp 9914 89
all 9915
imp 9916 89
* 1 9913
+ 9918 446
= 17 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9917 9924
imp 9925 89
imp 9926 89
imp 9911 9927
imp 9928 89
imp 9929 89
imp 258 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
= 637 9804
imp 9939 89
all 9940
imp 9941 89
+ 9809 127
= 17 9943
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9942 9948
imp 9949 89
imp 9950 89
imp 9802 9951
imp 9952 89
imp 9953 89
imp 258 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 1152
imp 9963 89
imp 9964 89
imp 9938 9965
imp 9966 89
imp 9967 89
imp 9904 9968
imp 9969 89
imp 9970 89
all 9971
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
imp 9902 9982
imp 9983 89
imp 9897 9984
imp 9985 89
imp 9509 1252
imp 4745 9987
imp 9485 9988
imp 9986 9989
all 9990
all 9991
all 9992
all 9993
+ 2765 1
= 9995 590
imp 9996 89
all 9997
imp 9998 89
imp 9999 1028
= 1030 1076
imp 10001 89
all 10002
imp 10003 89
= 1035 2657
= 169 8741
imp 10006 89
all 10007
imp 10008 89
imp 10009 297
all 10010
all 10011
* 8523 5
s 10013
= 1046 10014
imp 10015 89
all 10016
imp 10017 89
* 1 10014
+ 10019 446
= 17 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10018 10025
imp 10026 89
imp 10027 89
imp 10012 10028
imp 10029 89
imp 10030 89
imp 258 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 1155
imp 10040 89
imp 10041 89
imp 10005 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10004 10056
imp 10057 89
imp 10000 10058
imp 10059 89
= 1177 1047
imp 4918 1253
imp 10061 10062
imp 10060 10063
all 10064
all 10065
all 10066
all 10067
all 10068
spec 1262 597 2307
spec 10069 590 10070
spec 9994 127 10071
spec 9891 638 10072
spec 9782 17 10073
spec 9672 5 10074
spec 9572 8027 10075
mp 9473 10076 2307
= 9540 1
subst 9200 8817 8826 8941 8939
= 9540 2649
refl 9450
law 10081
subst 10080 638 4008 8991 10082
subst 10078 8949 8826 8965 10083
subst 10078 8826 8817 10079 10084
subst 10078 8817 597 2307 10085
mp 9451 10077 10086
mp 1348 10087 2307
mp 1372 10088 2307
mp 8058 10089 9171
refl 9177
law 10091
subst 9449 9177 17 10090 10092
* 848 1
+ 9194 10094
= 10095 9196
= 1 9187
= 8817 597
imp 6980 4224
imp 7011 4268
imp 10100 89
imp 10101 89
imp 2792 10102
imp 10103 89
imp 10104 89
imp 6987 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 6985 10119
imp 10120 89
imp 10099 10121
imp 10122 89
= 4701 1222
imp 10124 89
all 10125
imp 10126 89
imp 10127 1028
= 2747 798
imp 10129 89
all 10130
imp 10131 89
= 8181 1084
imp 8206 1152
imp 10134 89
imp 10135 89
imp 4745 10136
imp 10137 89
imp 10138 89
imp 10133 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10132 10153
imp 10154 89
imp 10128 10155
imp 10156 89
= 8819 765
* 8168 127
= 10159 112
imp 9140 10160
imp 8112 10161
imp 9565 10162
imp 10158 10163
imp 10157 10164
= 4874 1187
imp 10166 89
all 10167
imp 10168 89
imp 10169 9478
= 4701 1036
imp 10171 89
all 10172
imp 10173 89
= 8307 1047
imp 8332 9515
imp 10176 89
imp 10177 89
imp 4918 10178
imp 10179 89
imp 10180 89
imp 10175 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10174 10195
imp 10196 89
imp 10170 10197
imp 10198 89
+ 1222 597
= 10200 798
= 1373 127
imp 9084 10202
imp 4676 10203
imp 9665 10204
imp 10201 10205
imp 10199 10206
all 10207
= 8515 1321
imp 10209 89
all 10210
imp 10211 89
imp 10212 9577
= 4874 1179
imp 10214 89
all 10215
imp 10216 89
= 8407 1076
imp 8469 9615
imp 10219 89
imp 10220 89
imp 9719 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10217 10238
imp 10239 89
imp 10213 10240
imp 10241 89
+ 1187 765
= 10243 1036
imp 9028 2046
imp 5668 10245
imp 1075 10246
imp 10244 10247
imp 10242 10248
all 10249
all 10250
= 8628 1648
imp 10252 89
all 10253
imp 10254 89
imp 10255 9677
= 8515 1084
imp 10257 89
all 10258
imp 10259 89
= 8520 1038
imp 8582 9749
imp 10262 89
imp 10263 89
imp 9829 10264
imp 10265 89
imp 10266 89
imp 10261 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10260 10281
imp 10282 89
imp 10256 10283
imp 10284 89
imp 1146 4264
imp 7011 10286
imp 2792 10287
imp 6987 10288
imp 10285 10289
all 10290
all 10291
all 10292
= 9892 1085
imp 10294 89
all 10295
imp 10296 89
imp 10297 1028
= 8628 1047
imp 10299 89
all 10300
imp 10301 89
= 8633 2508
imp 9938 8698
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
imp 8206 1252
imp 4745 10325
imp 10133 10326
imp 10324 10327
all 10328
all 10329
all 10330
all 10331
spec 10069 848 10070
spec 10332 112 10333
spec 10293 446 10334
spec 10251 17 10335
spec 10208 1120 10336
spec 10165 1 10337
mp 10123 10338 2307
mp 10098 10339 2307
mp 1348 10340 2307
mp 8085 10341 9115
mp 7932 10342 2307
refl 9180
law 10344
subst 10097 9180 17 10343 10345
subst 10096 17 9180 10346 9440
subst 9448 17 9177 10093 10347
subst 9190 9193 8030 9445 10348
* 5 112
* 1 10350
* 112 446
* 5 10352
* 1 10353
* 446 590
* 112 10355
* 5 10356
* 1 10357
* 5 9247
* 1 10359
* 5 127
* 1 10361
* 127 446
* 5 10363
* 1 10364
* 127 10355
* 5 10366
* 1 10367
* 127 590
* 5 10369
* 1 10370
+ 10368 10371
+ 10365 10372
+ 10362 10373
+ 10360 10374
+ 10358 10375
+ 10354 10376
+ 10351 10377
= 1 9189
+ 10358 10360
+ 10354 10380
+ 10351 10381
+ 10374 10382
* 5 9206
* 17 10355
* 5 10385
* 590 597
* 446 10387
* 17 10388
* 5 10389
* 446 597
* 17 10391
* 5 10392
+ 10390 10393
+ 10386 10394
+ 10384 10395
* 17 127
* 5 10397
* 17 10369
* 5 10399
* 127 10387
* 17 10401
* 5 10402
* 127 597
* 17 10404
* 5 10405
+ 10403 10406
+ 10400 10407
+ 10398 10408
+ 10396 10409
= 10410 1
+ 10360 10373
+ 10358 10412
+ 10354 10413
+ 10351 10414
+ 10362 10415
+ 10406 10395
+ 10403 10417
+ 10400 10418
+ 10398 10419
+ 10384 10420
= 10421 1
+ 10362 10414
+ 10351 10423
+ 10384 10419
+ 10398 10425
+ 10398 1
= 10426 10427
= 10425 1
+ 10362 10413
+ 10354 10430
+ 10384 10418
+ 10400 10432
+ 10400 1
= 10433 10434
= 10432 1
+ 10362 10412
+ 10358 10437
+ 10384 10417
+ 10403 10439
+ 10403 1
= 10440 10441
+ 10406 1
+ 10384 10443
+ 10384 1
+ 10406 10445
= 10444 10446
* 17 9247
+ 10448 8
+ 10448 1
+ 5 10450
= 10449 10451
all 10452
spec 34 10362 2307
spec 10453 10360 10454
spec 10447 10373 10455
refl 10438
law 10457
subst 10442 10437 10375 10456 10458
+ 10384 10441
+ 10403 10445
= 10460 10461
spec 10453 10358 10454
spec 10462 10412 10463
subst 10436 10438 10376 10459 10464
refl 10431
law 10466
subst 10435 10430 10376 10465 10467
+ 10384 10434
+ 10400 10445
= 10469 10470
spec 10453 10354 10454
spec 10471 10413 10472
subst 10429 10431 10377 10468 10473
refl 10424
law 10475
subst 10428 10423 10377 10474 10476
+ 10384 10427
+ 10398 10445
= 10478 10479
spec 10453 10351 10454
spec 10480 10414 10481
subst 10422 10424 10378 10477 10482
+ 10373 10382
+ 10362 10484
+ 10395 10409
+ 10384 10486
= 10487 10445
= 10486 1
+ 10360 10372
+ 10358 10490
+ 10354 10491
+ 10351 10492
+ 10365 10493
+ 10406 10394
+ 10403 10495
+ 10400 10496
+ 10398 10497
+ 10386 10498
= 10499 1
+ 10365 10492
+ 10351 10501
+ 10386 10497
+ 10398 10503
= 10504 10427
= 10503 1
+ 10365 10491
+ 10354 10507
+ 10386 10496
+ 10400 10509
= 10510 10434
= 10509 1
+ 10365 10490
+ 10358 10513
+ 10386 10495
+ 10403 10515
= 10516 10441
+ 10386 10443
+ 10386 1
+ 10406 10519
= 10518 10520
* 112 10387
* 17 10522
+ 10523 8
+ 10523 1
+ 5 10525
= 10524 10526
all 10527
spec 34 10365 2307
spec 10528 10360 10529
spec 10521 10372 10530
refl 10514
law 10532
subst 10517 10513 10412 10531 10533
+ 10386 10441
+ 10403 10519
= 10535 10536
spec 10528 10358 10529
spec 10537 10490 10538
subst 10512 10514 10413 10534 10539
refl 10508
law 10541
subst 10511 10507 10413 10540 10542
+ 10386 10434
+ 10400 10519
= 10544 10545
spec 10528 10354 10529
spec 10546 10491 10547
subst 10506 10508 10414 10543 10548
refl 10502
law 10550
subst 10505 10501 10414 10549 10551
+ 10386 10427
+ 10398 10519
= 10553 10554
spec 10528 10351 10529
spec 10555 10492 10556
subst 10500 10502 10415 10552 10557
+ 10372 10382
+ 10365 10559
+ 10394 10409
+ 10386 10561
= 10562 10519
= 10561 1
+ 10360 10371
+ 10358 10565
+ 10354 10566
+ 10351 10567
+ 10368 10568
+ 10406 10393
+ 10403 10570
+ 10400 10571
+ 10398 10572
+ 10390 10573
= 10574 1
+ 10368 10567
+ 10351 10576
+ 10390 10572
+ 10398 10578
= 10579 10427
= 10578 1
+ 10368 10566
+ 10354 10582
+ 10390 10571
+ 10400 10584
= 10585 10434
= 10584 1
+ 10368 10565
+ 10358 10588
+ 10390 10570
+ 10403 10590
= 10591 10441
+ 10390 10443
+ 10390 1
+ 10406 10594
= 10593 10595
* 597 765
* 590 10597
* 112 10598
* 17 10599
+ 10600 8
+ 10600 1
+ 5 10602
= 10601 10603
all 10604
spec 34 10368 2307
spec 10605 10360 10606
spec 10596 10371 10607
refl 10589
law 10609
subst 10592 10588 10490 10608 10610
+ 10390 10441
+ 10403 10594
= 10612 10613
spec 10605 10358 10606
spec 10614 10565 10615
subst 10587 10589 10491 10611 10616
refl 10583
law 10618
subst 10586 10582 10491 10617 10619
+ 10390 10434
+ 10400 10594
= 10621 10622
spec 10605 10354 10606
spec 10623 10566 10624
subst 10581 10583 10492 10620 10625
refl 10577
law 10627
subst 10580 10576 10492 10626 10628
+ 10390 10427
+ 10398 10594
= 10630 10631
spec 10605 10351 10606
spec 10632 10567 10633
subst 10575 10577 10493 10629 10634
+ 10371 10382
+ 10368 10636
+ 10393 10409
+ 10390 10638
= 10639 10594
= 10638 1
+ 10371 10381
+ 10351 10642
+ 10393 10408
+ 10398 10644
= 10645 10427
= 10644 1
+ 10371 10380
+ 10354 10648
+ 10393 10407
+ 10400 10650
= 10651 10434
= 10650 1
+ 10371 10360
+ 10358 10654
+ 10393 10406
+ 10403 10656
= 10657 10441
+ 10393 1
+ 1 10393
= 10659 10660
spec 15 10371 2307
spec 10661 10360 10662
refl 10655
law 10664
subst 10658 10654 10565 10663 10665
+ 10393 10441
+ 10403 10659
= 10667 10668
* 590 765
* 112 10670
* 17 10671
+ 10672 8
+ 10672 1
+ 5 10674
= 10673 10675
all 10676
spec 34 10371 2307
spec 10677 10358 10678
spec 10669 10360 10679
subst 10653 10655 10566 10666 10680
refl 10649
law 10682
subst 10652 10648 10566 10681 10683
+ 10393 10434
+ 10400 10659
= 10685 10686
spec 10677 10354 10678
spec 10687 10380 10688
subst 10647 10649 10567 10684 10689
refl 10643
law 10691
subst 10646 10642 10567 10690 10692
+ 10393 10427
+ 10398 10659
= 10694 10695
spec 10677 10351 10678
spec 10696 10381 10697
subst 10641 10643 10568 10693 10698
refl 10637
law 10700
subst 10640 10636 10568 10699 10701
+ 10394 1
+ 10390 10659
= 10703 10704
+ 10600 5
+ 10706 1
= 10707 10601
all 10708
spec 23 10368 2307
spec 10709 10371 10710
spec 10705 10382 10711
subst 10564 10637 10569 10702 10712
subst 10564 10569 10493 10635 10713
refl 10560
law 10715
subst 10563 10559 10493 10714 10716
+ 10395 1
+ 10386 10703
= 10718 10719
+ 10523 5
+ 10721 1
= 10722 10524
all 10723
spec 23 10365 2307
spec 10724 10372 10725
spec 10720 10382 10726
subst 10489 10560 10494 10717 10727
subst 10489 10494 10415 10558 10728
refl 10485
law 10730
subst 10488 10484 10415 10729 10731
+ 10396 1
+ 10384 10718
= 10733 10734
+ 10448 5
+ 10736 1
= 10737 10449
all 10738
spec 23 10362 2307
spec 10739 10373 10740
spec 10735 10382 10741
subst 10411 10485 10416 10732 10742
subst 10411 10416 10378 10483 10743
+ 10374 9181
+ 10396 9188
= 10746 10733
= 9188 1
+ 10351 10360
* 4008 10749
+ 10398 10406
* 8841 10751
= 10752 1
+ 10354 10358
+ 10749 10754
+ 10400 10403
+ 10751 10756
= 10757 1
+ 10360 10754
+ 10351 10759
+ 10406 10756
+ 10398 10761
= 10762 10427
= 10761 1
+ 10360 10358
+ 10354 10765
+ 10406 10403
+ 10400 10767
= 10768 10434
+ 1 10406
= 10443 10770
spec 15 10360 2307
spec 10771 10358 10772
refl 10766
law 10774
subst 10769 10765 10380 10773 10775
+ 10406 10434
+ 10400 10443
= 10777 10778
* 446 765
* 112 10780
* 17 10781
+ 10782 8
+ 10782 1
+ 5 10784
= 10783 10785
all 10786
spec 34 10360 2307
spec 10787 10354 10788
spec 10779 10358 10789
subst 10764 10766 10381 10776 10790
refl 10760
law 10792
subst 10763 10759 10381 10791 10793
+ 10751 1
+ 10398 10443
= 10795 10796
* 17 10352
+ 10798 5
+ 10799 1
+ 10798 8
= 10800 10801
all 10802
spec 23 10351 2307
spec 10803 10360 10804
spec 10797 10754 10805
subst 10758 10760 10382 10794 10806
* 51 10749
* 446 10749
+ 10808 10809
* 51 10751
* 590 10751
+ 10811 10812
= 10813 1
+ 10749 10809
+ 10751 10812
= 10816 10795
= 10812 1
* 446 10351
* 446 10360
+ 10819 10820
* 590 10398
* 590 10406
+ 10822 10823
= 10824 1
+ 10354 10820
+ 10400 10823
= 10827 10434
= 10823 1
* 446 10359
* 1 10830
* 590 10405
* 5 10832
= 10833 59
= 10832 1
* 446 9247
* 5 10836
* 590 10404
* 17 10838
= 10839 70
= 10838 1
* 10352 590
* 10369 1
* 127 9261
= 10843 10844
* 446 5
* 10846 1
* 446 59
= 10847 10848
all 10849
spec 86 112 2307
spec 10850 446 10851
spec 10845 590 10852
* 446 112
* 10854 590
* 590 127
* 10856 597
= 10857 9252
spec 9263 112 9264
refl 10855
law 10860
subst 10858 10854 10352 10859 10861
= 1 10857
* 10856 1
* 127 1
* 590 10865
= 10864 10866
* 597 5
* 10868 1
* 597 59
= 10869 10870
all 10871
spec 86 446 2307
spec 10872 112 10873
spec 10867 590 10874
subst 10863 10855 10836 10875 10861
subst 10841 10855 10842 10862 10876
subst 10841 10842 10356 10853 10877
refl 10837
law 10879
subst 10840 10836 10356 10878 10880
* 5 446
* 10882 9247
* 9207 1
* 17 9261
= 10884 10885
* 148 1
* 112 59
= 10887 10888
all 10889
spec 86 5 2307
spec 10890 446 10891
spec 10886 9247 10892
* 10846 9247
* 9240 10404
* 1 10404
= 10895 10896
spec 9263 5 9264
refl 10894
law 10899
subst 10897 10846 10882 10898 10900
= 1 10895
* 9240 1
* 590 70
= 10903 10904
spec 10872 5 10873
spec 10905 9247 10906
subst 10902 10894 10830 10907 10900
subst 10835 10894 10883 10901 10908
subst 10835 10883 10837 10893 10909
subst 10835 10837 10357 10881 10910
refl 10831
law 10912
subst 10834 10830 10357 10911 10913
* 1 446
* 10915 10359
* 5 590
* 10917 1
* 5 9261
= 10918 10919
spec 86 1 2307
spec 85 446 10921
spec 10920 10359 10922
* 446 1
* 10924 10359
* 590 5
* 10926 10405
* 1 10405
= 10927 10928
spec 9263 1 9264
refl 10925
law 10931
subst 10929 10924 10915 10930 10932
= 1 10927
* 10926 1
* 590 59
= 10935 10936
spec 10872 1 10873
spec 10937 10359 10938
subst 10934 10925 10820 10939 10932
subst 10829 10925 10916 10933 10940
subst 10829 10916 10831 10923 10941
subst 10829 10831 10358 10914 10942
refl 10826
law 10944
subst 10828 10820 10358 10943 10945
+ 1 10823
= 10824 10947
= 10822 1
* 446 10350
* 1 10950
* 590 10397
* 5 10952
= 10953 59
= 10952 1
* 5 10854
* 17 10856
= 10957 70
refl 10956
law 10959
subst 10958 10854 10352 10859 10960
* 10882 112
spec 10886 112 10892
* 10846 112
* 9240 127
* 1 127
= 10965 10966
refl 10964
law 10968
subst 10967 10846 10882 10898 10969
= 1 10965
spec 10905 112 10906
subst 10971 10964 10950 10972 10969
subst 10955 10964 10962 10970 10973
subst 10955 10962 10956 10963 10974
subst 10955 10956 10353 10961 10975
refl 10951
law 10977
subst 10954 10950 10353 10976 10978
* 10915 10350
spec 10920 10350 10922
* 10924 10350
* 10926 10397
* 1 10397
= 10983 10984
refl 10982
law 10986
subst 10985 10924 10915 10930 10987
= 1 10983
spec 10937 10350 10938
subst 10989 10982 10819 10990 10987
subst 10949 10982 10980 10988 10991
subst 10949 10980 10951 10981 10992
subst 10949 10951 10354 10979 10993
refl 10821
law 10995
subst 10948 10819 10354 10994 10996
subst 10825 10826 10754 10946 10997
* 590 10427
+ 10822 9261
= 10999 11000
* 597 8
+ 10868 9251
= 11002 11003
all 11004
spec 74 446 2307
spec 11005 10351 11006
spec 11001 10360 11007
subst 10818 10821 10754 10998 11008
refl 10815
law 11010
subst 10817 10809 10754 11009 11011
+ 1 10812
= 10813 11013
= 10811 1
* 51 10351
* 51 10360
+ 11016 11017
* 51 10398
* 51 10406
+ 11019 11020
= 11021 1
+ 10351 11017
+ 10398 11020
= 11024 10427
spec 56 10360 2307
refl 11023
law 11027
subst 11025 11017 10360 11026 11028
+ 1 11020
= 11021 11030
spec 56 10351 2307
refl 11018
law 11033
subst 11031 11016 10351 11032 11034
subst 11022 11023 10749 11029 11035
* 51 10427
+ 11019 55
= 11037 11038
* 51 8
+ 244 55
= 11040 11041
all 11042
spec 74 51 2307
spec 11043 10351 11044
spec 11039 10360 11045
subst 11015 11018 10749 11036 11046
refl 10810
law 11048
subst 11014 10808 10749 11047 11049
subst 10814 10815 10755 11012 11050
spec 9396 10749 9397
subst 10753 10810 10755 11051 11052
subst 10753 10755 10382 10807 11053
* 4008 9180
* 8841 9187
= 11056 9394
= 9187 1
* 1 10917
+ 64 11059
* 11060 112
* 5 17
* 17 597
* 5 11063
+ 11062 11064
* 11065 127
= 11066 1
* 64 112
* 11059 112
+ 11068 11069
* 11062 127
* 11064 127
+ 11071 11072
= 11073 1
+ 10351 11069
+ 10398 11072
= 11076 10427
= 11072 1
* 10917 112
* 1 11079
* 11063 127
* 5 11081
= 11082 59
= 11081 1
* 5 9242
* 597 127
* 17 11086
= 11087 70
spec 9253 112 9254
refl 11085
law 11090
subst 11088 9242 9247 11089 11091
* 11063 1
* 17 9251
= 11093 11094
spec 10890 590 10891
spec 11095 112 11096
subst 11084 11085 10359 11092 11097
refl 11080
law 11099
subst 11083 11079 10359 11098 11100
* 11064 1
* 5 11093
= 11102 11103
spec 85 10917 10921
spec 11104 112 11105
subst 11078 11080 10360 11101 11106
refl 11075
law 11108
subst 11077 11069 10360 11107 11109
+ 1 11072
= 11073 11111
* 11062 1
* 5 70
= 11113 11114
spec 85 5 10921
spec 11115 112 11116
refl 11070
law 11118
subst 11112 11068 10351 11117 11119
subst 11074 11075 10749 11110 11120
* 11065 1
+ 11113 11102
= 11122 11123
* 17 112
+ 11125 5
* 11126 1
* 11125 1
+ 11128 59
= 11127 11129
all 11130
spec 80 64 2307
spec 11131 11059 11132
spec 11124 112 11133
subst 11067 11070 10749 11121 11134
= 9187 10966
= 9186 1
+ 5 10917
* 11138 1
+ 17 11063
* 11140 5
= 11141 1
+ 59 10918
* 11063 5
+ 69 11144
= 11145 1
+ 64 10918
+ 11062 11144
+ 11062 1
= 11148 11149
= 11144 1
* 5 9262
* 5 597
* 17 11153
= 11154 1
* 64 590
spec 11115 590 11116
* 69 597
= 11158 9252
* 1 17
= 70 11160
spec 66 5 2307
spec 11161 1 11162
refl 2045
law 11164
subst 11159 59 64 11163 11165
= 1 11158
spec 10890 1 10891
spec 84 590 11168
subst 11167 2045 11152 11169 11165
subst 11155 2045 11156 11166 11170
subst 11155 11156 11059 11157 11171
* 17 10868
= 11173 70
spec 9253 1 9254
refl 10919
law 11176
subst 11174 9261 9262 11175 11177
spec 11095 1 11096
subst 11151 10919 11152 11178 11179
subst 11151 11152 11059 11172 11180
refl 11147
law 11182
subst 11150 10918 11059 11181 11183
+ 1 11144
= 11145 11185
refl 11143
law 11187
subst 11186 59 64 11163 11188
subst 11146 11147 11060 11184 11189
* 11140 1
+ 70 11093
= 11191 11192
* 135 1
+ 335 59
= 11194 11195
all 11196
spec 80 5 2307
spec 11197 10917 11198
spec 11193 1 11199
subst 11142 11143 11060 11190 11200
= 9186 64
= 8030 1
* 8841 5
* 8902 17
= 11205 1
+ 244 10926
* 597 17
+ 9219 11208
= 11209 1
+ 5 10926
+ 17 11208
= 11212 25
spec 9253 5 9254
refl 11211
law 11215
subst 11213 10926 10917 11214 11216
+ 1 11208
= 11209 11218
spec 56 5 2307
refl 11207
law 11221
subst 11219 244 5 11220 11222
subst 11210 11211 11138 11217 11223
spec 9430 5 9431
subst 11206 11207 11138 11224 11225
= 8030 11160
refl 1120
law 11228
subst 11227 848 8841 8937 11229
subst 11203 11204 11138 11226 11230
refl 9179
law 11232
subst 11202 1120 11138 11231 11233
subst 11137 11139 11060 11201 11234
subst 11136 9179 11060 11235 10345
subst 11058 11061 10749 11135 11236
refl 11055
law 11238
subst 11057 9180 10749 11237 11239
* 1 9187
= 9188 11241
refl 9181
law 11243
subst 11242 638 4008 8991 11244
subst 10748 11055 10750 11240 11245
subst 10748 10750 10382 11054 11246
refl 10745
law 11248
subst 10747 9181 10382 11247 11249
+ 1 9188
= 9189 11251
= 9185 1
+ 10362 10365
* 8841 11254
+ 10384 10386
* 8902 11256
= 11257 1
+ 11254 10372
+ 11256 1
+ 10384 10519
= 11260 11261
spec 10739 10365 10740
spec 11262 10372 11263
* 51 11254
* 590 11254
+ 11265 11266
* 51 11256
* 597 11256
+ 11268 11269
= 11270 1
+ 11254 11266
+ 11256 11269
= 11273 11260
= 11269 1
+ 10371 10368
spec 10661 10368 10662
* 590 10362
* 590 10365
+ 11278 11279
* 597 10384
* 597 10386
+ 11281 11282
= 11283 1
+ 10371 11279
+ 10393 11282
= 11286 10659
= 11282 1
* 590 10364
* 1 11289
* 597 10385
* 5 11291
= 11292 59
= 11291 1
* 590 10363
* 5 11295
* 597 10355
* 17 11297
= 11298 70
= 11297 1
* 590 446
* 127 11301
* 597 590
* 446 11303
= 11304 10924
spec 9253 446 9254
refl 11302
law 11307
subst 11305 11301 10355 11306 11308
* 10369 446
* 10391 1
* 446 9251
= 11311 11312
all 10937
spec 86 127 2307
spec 11314 590 11315
spec 11313 446 11316
* 10856 446
* 597 446
* 11319 590
= 11320 9262
spec 9253 127 9254
refl 11318
law 11323
subst 11321 10856 10369 11322 11324
= 1 11320
* 11319 1
* 597 10924
= 11327 11328
* 765 5
* 11330 1
* 765 59
= 11331 11332
all 11333
spec 86 590 2307
spec 11334 127 11335
spec 11329 446 11336
subst 11326 11318 11295 11337 11324
subst 11300 11318 11310 11325 11338
subst 11300 11310 11302 11317 11339
subst 11300 11302 10366 11309 11340
refl 11296
law 11342
subst 11299 11295 10366 11341 11343
* 10917 10363
spec 11095 10363 11096
* 10926 10363
* 11208 10355
* 1 10355
= 11348 11349
refl 11347
law 11351
subst 11350 10926 10917 11214 11352
= 1 11348
* 11208 1
* 597 70
= 11355 11356
spec 11334 5 11335
spec 11357 10363 11358
subst 11354 11347 11289 11359 11352
subst 11294 11347 11345 11353 11360
subst 11294 11345 11296 11346 11361
subst 11294 11296 10367 11344 11362
refl 11290
law 11364
subst 11293 11289 10367 11363 11365
* 9262 10364
* 11153 1
* 5 9251
= 11368 11369
spec 85 590 10921
spec 11370 10364 11371
* 9261 10364
* 10868 10385
* 1 10385
= 11374 11375
refl 11373
law 11377
subst 11376 9261 9262 11175 11378
= 1 11374
spec 11334 1 11335
spec 10871 10364 11381
subst 11380 11373 11279 11382 11378
subst 11288 11373 11367 11379 11383
subst 11288 11367 11290 11372 11384
subst 11288 11290 10368 11366 11385
refl 11285
law 11387
subst 11287 11279 10368 11386 11388
+ 1 11282
= 11283 11390
= 11281 1
* 590 10361
* 1 11393
* 597 9206
* 5 11395
= 11396 59
= 11395 1
* 5 10856
* 17 11319
= 11400 70
refl 11399
law 11402
subst 11401 10856 10369 11322 11403
* 10917 127
spec 11095 127 11096
* 10926 127
* 11208 446
= 11408 10915
refl 11407
law 11410
subst 11409 10926 10917 11214 11411
= 1 11408
spec 11357 127 11358
subst 11413 11407 11393 11414 11411
subst 11398 11407 11405 11412 11415
subst 11398 11405 11399 11406 11416
subst 11398 11399 10370 11404 11417
refl 11394
law 11419
subst 11397 11393 10370 11418 11420
* 9262 10361
spec 11370 10361 11371
* 9261 10361
* 10868 9206
* 1 9206
= 11425 11426
refl 11424
law 11428
subst 11427 9261 9262 11175 11429
= 1 11425
spec 10871 10361 11381
subst 11431 11424 11278 11432 11429
subst 11392 11424 11422 11430 11433
subst 11392 11422 11394 11423 11434
subst 11392 11394 10371 11421 11435
refl 11280
law 11437
subst 11391 11278 10371 11436 11438
subst 11284 11285 11276 11389 11439
* 597 10445
+ 11281 9251
= 11441 11442
* 765 8
* 765 1
+ 11330 11445
= 11444 11446
all 11447
spec 74 590 2307
spec 11448 10362 11449
spec 11443 10365 11450
subst 11275 11280 11276 11440 11451
subst 11275 11276 10372 11277 11452
refl 11272
law 11454
subst 11274 11266 10372 11453 11455
+ 1 11269
= 11270 11457
= 11268 1
* 51 10362
* 51 10365
+ 11460 11461
* 51 10384
* 51 10386
+ 11463 11464
= 11465 1
+ 10362 11461
+ 10384 11464
= 11468 10445
spec 56 10365 2307
refl 11467
law 11471
subst 11469 11461 10365 11470 11472
+ 1 11464
= 11465 11474
spec 56 10362 2307
refl 11462
law 11477
subst 11475 11460 10362 11476 11478
subst 11466 11467 11254 11473 11479
* 51 10445
+ 11463 55
= 11481 11482
spec 11043 10362 11044
spec 11483 10365 11484
subst 11459 11462 11254 11480 11485
refl 11267
law 11487
subst 11458 11265 11254 11486 11488
subst 11271 11272 11259 11456 11489
spec 9430 11254 9431
subst 11258 11267 11259 11490 11491
subst 11258 11259 10374 11264 11492
* 8841 9177
* 8902 9184
= 11495 9428
= 9184 1
* 1 10882
+ 64 11498
* 11499 127
* 5 9207
+ 11062 11501
* 11502 446
= 11503 1
* 64 127
* 11498 127
+ 11505 11506
* 11062 446
* 11501 446
+ 11508 11509
= 11510 1
+ 10362 11506
+ 10384 11509
= 11513 10445
= 11509 1
* 10882 127
* 1 11516
* 9207 446
* 5 11518
= 11519 59
= 11518 1
* 446 127
* 5 11522
* 17 11301
= 11524 70
spec 9263 127 9264
refl 11523
law 11527
subst 11525 11522 10363 11526 11528
spec 10886 127 10892
subst 11521 11523 10364 11529 11530
refl 11517
law 11532
subst 11520 11516 10364 11531 11533
* 11501 1
* 5 10884
= 11535 11536
spec 85 10882 10921
spec 11537 127 11538
subst 11515 11517 10365 11534 11539
refl 11512
law 11541
subst 11514 11506 10365 11540 11542
+ 1 11509
= 11510 11544
spec 11115 127 11116
refl 11507
law 11547
subst 11545 11505 10362 11546 11548
subst 11511 11512 11254 11543 11549
* 11502 1
+ 11113 11535
= 11551 11552
spec 11131 11498 11132
spec 11553 127 11554
subst 11504 11507 11254 11550 11555
= 9184 10915
= 9183 1
+ 1 10915
* 5 11559
* 17 11138
= 11561 1
* 5 10915
+ 59 11563
* 17 10917
+ 69 11565
= 11566 1
+ 64 11563
+ 11062 11565
= 11569 11149
= 11565 1
* 64 446
spec 11115 446 11116
* 69 590
= 11574 9262
refl 1373
law 11576
subst 11575 59 64 11163 11577
= 1 11574
spec 84 446 11168
subst 11579 1373 11563 11580 11577
subst 11571 1373 11572 11578 11581
subst 11571 11572 11498 11573 11582
refl 11568
law 11584
subst 11570 11563 11498 11583 11585
+ 1 11565
= 11566 11587
refl 11564
law 11589
subst 11588 59 64 11163 11590
subst 11567 11568 11499 11586 11591
* 112 8
+ 148 335
= 11593 11594
all 11595
spec 74 5 2307
spec 11596 1 11597
spec 72 10915 11598
subst 11562 11564 11499 11592 11599
= 9183 70
= 1120 1
* 4008 1
= 11204 1
+ 55 10924
= 11207 1
+ 1 10924
= 11211 8
refl 11607
law 11609
subst 11608 10924 10915 10930 11610
+ 1 10926
= 11207 11612
spec 56 1 2307
refl 11605
law 11615
subst 11613 55 1 11614 11616
subst 11606 11607 11559 11611 11617
spec 9396 1 9397
subst 11604 11605 11559 11618 11619
= 1120 64
refl 8027
law 11622
subst 11621 638 4008 8991 11623
subst 11602 11603 11559 11620 11624
refl 9176
law 11626
subst 11601 8027 11559 11625 11627
subst 11558 11560 11499 11600 11628
subst 11557 9176 11499 11629 10092
subst 11497 11500 11254 11556 11630
refl 11494
law 11632
subst 11496 9177 11254 11631 11633
* 1 9184
= 9185 11635
refl 9178
law 11637
subst 11636 848 8841 8937 11638
subst 11253 11494 11255 11634 11639
subst 11253 11255 10374 11493 11640
refl 9182
law 11642
subst 11252 9178 10374 11641 11643
subst 9190 10745 10383 11250 11644
subst 9190 10383 10378 10744 11645
subst 10379 9182 10378 11646 11643
* 5 10355
* 1 11648
+ 11649 11059
+ 11498 11650
+ 64 11651
+ 112 127
* 11652 11653
* 17 10387
* 5 11655
+ 11656 11064
+ 11501 11657
+ 11062 11658
+ 127 446
* 11659 11660
= 11661 1
+ 10351 10362
+ 11663 10414
+ 10398 10384
+ 11665 10419
= 11666 1
+ 11665 1
= 11668 10479
spec 10803 10362 10804
spec 11669 10414 11670
subst 11667 10424 10378 10477 11671
* 64 11653
* 11651 11653
+ 11673 11674
* 11062 11660
* 11658 11660
+ 11676 11677
= 11678 1
+ 11663 11674
+ 11665 11677
= 11681 11668
= 11677 1
+ 10354 10365
+ 11684 10491
+ 10400 10386
+ 11686 10496
= 11687 1
+ 11686 1
= 11689 10545
* 112 10391
* 17 11691
+ 11692 5
+ 11693 1
+ 11692 8
= 11694 11695
all 11696
spec 23 10354 2307
spec 11697 10365 11698
spec 11690 10491 11699
subst 11688 10508 10414 10543 11700
* 11498 11653
* 11650 11653
+ 11702 11703
* 11501 11660
* 11657 11660
+ 11705 11706
= 11707 1
+ 11684 11703
+ 11686 11706
= 11710 11689
= 11706 1
+ 10358 10368
+ 11713 10565
+ 10403 10390
+ 11715 10570
= 11716 1
+ 11715 1
= 11718 10613
* 446 10597
* 112 11720
* 17 11721
+ 11722 5
+ 11723 1
+ 11722 8
= 11724 11725
all 11726
spec 23 10358 2307
spec 11727 10368 11728
spec 11719 10565 11729
subst 11717 10589 10491 10611 11730
* 11649 11653
* 11059 11653
+ 11732 11733
* 11656 11660
* 11064 11660
+ 11735 11736
= 11737 1
+ 11713 11733
+ 11715 11736
= 11740 11718
= 11736 1
* 11059 127
+ 11069 11743
* 11064 446
+ 11072 11745
= 11746 1
+ 10360 11743
+ 10406 11745
= 11749 10443
= 11745 1
* 1 11405
* 11063 446
* 5 11753
= 11754 59
= 11753 1
subst 11756 11399 10370 11404 11406
refl 11752
law 11758
subst 11755 11405 10370 11757 11759
spec 11104 127 11105
subst 11751 11752 10371 11760 11761
refl 11748
law 11763
subst 11750 11743 10371 11762 11764
+ 1 11745
= 11746 11766
refl 11744
law 11768
subst 11767 11069 10360 11107 11769
subst 11747 11748 10565 11765 11770
* 11064 128
+ 11072 11102
= 11772 11773
* 112 765
* 17 11775
* 11776 8
* 11776 5
* 11776 1
+ 11778 11779
= 11777 11780
all 11781
spec 74 11059 2307
spec 11782 112 11783
spec 11774 127 11784
subst 11742 11744 10565 11771 11785
refl 11739
law 11787
subst 11741 11733 10565 11786 11788
+ 1 11736
= 11737 11790
= 11735 1
* 11649 112
* 11649 127
+ 11793 11794
* 11656 127
* 11656 446
+ 11796 11797
= 11798 1
+ 10358 11794
+ 10403 11797
= 11801 10441
= 11797 1
* 11648 127
* 1 11804
* 11655 446
* 5 11806
= 11807 59
= 11806 1
* 10355 127
* 5 11810
* 10387 446
* 17 11812
= 11813 70
= 11812 1
* 446 10369
* 590 10391
= 11817 1
* 10363 590
* 10355 1
* 446 9261
= 11820 11821
spec 11314 446 11315
spec 11822 590 11823
* 11522 590
* 11301 597
= 11826 9252
refl 11825
law 11828
subst 11827 11522 10363 11526 11829
= 1 11826
* 11301 1
* 590 10924
= 11832 11833
spec 10872 127 10873
spec 11834 590 11835
subst 11831 11825 11816 11836 11829
subst 11818 11825 11819 11830 11837
subst 11818 11819 10366 11824 11838
* 446 10856
* 590 11319
= 11841 9261
refl 11840
law 11843
subst 11842 10856 10369 11322 11844
* 10387 1
* 590 9251
= 11846 11847
spec 10872 590 10873
spec 11848 127 11849
subst 11815 11840 11816 11845 11850
subst 11815 11816 10366 11839 11851
refl 11811
law 11853
subst 11814 11810 10366 11852 11854
* 11655 1
* 17 11846
= 11856 11857
spec 10890 10355 10891
spec 11858 127 11859
subst 11809 11811 10367 11855 11860
refl 11805
law 11862
subst 11808 11804 10367 11861 11863
* 11656 1
* 5 11856
= 11865 11866
spec 85 11648 10921
spec 11867 127 11868
subst 11803 11805 10368 11864 11869
refl 11800
law 11871
subst 11802 11794 10368 11870 11872
+ 1 11797
= 11798 11874
= 11796 1
* 11648 112
* 1 11877
* 11655 127
* 5 11879
= 11880 59
= 11879 1
* 10355 112
* 5 11883
* 10387 127
* 17 11885
= 11886 70
= 11885 1
* 446 9242
* 590 11086
= 11890 9261
refl 11889
law 11892
subst 11891 9242 9247 11089 11893
spec 11848 112 11849
subst 11888 11889 10836 11894 11895
subst 11888 10836 10356 10878 11896
refl 11884
law 11898
subst 11887 11883 10356 11897 11899
spec 11858 112 11859
subst 11882 11884 10357 11900 11901
refl 11878
law 11903
subst 11881 11877 10357 11902 11904
spec 11867 112 11868
subst 11876 11878 10358 11905 11906
refl 11795
law 11908
subst 11875 11793 10358 11907 11909
subst 11799 11800 11713 11873 11910
* 11656 128
+ 11796 11865
= 11912 11913
* 112 10597
* 17 11915
* 11916 8
* 11916 5
* 11916 1
+ 11918 11919
= 11917 11920
all 11921
spec 74 11649 2307
spec 11922 112 11923
spec 11914 127 11924
subst 11792 11795 11713 11911 11925
refl 11734
law 11927
subst 11791 11732 11713 11926 11928
subst 11738 11739 11714 11789 11929
* 11657 1
+ 11865 11102
= 11931 11932
+ 11916 5
* 11934 1
+ 11919 59
= 11935 11936
all 11937
spec 80 11649 2307
spec 11938 11059 11939
spec 11933 11653 11940
subst 11712 11734 11714 11930 11941
subst 11712 11714 10491 11731 11942
refl 11709
law 11944
subst 11711 11703 10491 11943 11945
+ 1 11706
= 11707 11947
= 11705 1
* 11498 112
+ 11950 11506
* 11501 127
+ 11952 11509
= 11953 1
+ 10354 11506
+ 10400 11509
= 11956 10434
refl 11955
law 11958
subst 11957 11506 10365 11540 11959
= 11953 11544
= 11952 1
* 1 10962
* 9207 127
* 5 11964
= 11965 59
= 11964 1
subst 11967 10956 10353 10961 10963
refl 11963
law 11969
subst 11966 10962 10353 11968 11970
spec 11537 112 11538
subst 11962 11963 10354 11971 11972
refl 11951
law 11974
subst 11961 11950 10354 11973 11975
subst 11954 11955 11684 11960 11976
* 11501 128
+ 11952 11535
= 11978 11979
* 17 9327
* 11981 8
* 11981 5
* 11981 1
+ 11983 11984
= 11982 11985
all 11986
spec 74 11498 2307
spec 11987 112 11988
spec 11980 127 11989
subst 11949 11951 11684 11977 11990
refl 11704
law 11992
subst 11948 11702 11684 11991 11993
subst 11708 11709 11685 11946 11994
* 11658 1
+ 11535 11931
= 11996 11997
+ 11981 5
* 11999 1
+ 11984 59
= 12000 12001
all 12002
spec 80 11498 2307
spec 12003 11650 12004
spec 11998 11653 12005
subst 11683 11704 11685 11995 12006
subst 11683 11685 10414 11701 12007
refl 11680
law 12009
subst 11682 11674 10414 12008 12010
+ 1 11677
= 11678 12012
= 11676 1
+ 11068 11505
+ 11071 11508
= 12016 1
+ 10351 11505
+ 10398 11508
= 12019 10427
refl 12018
law 12021
subst 12020 11505 10362 11546 12022
+ 1 11508
= 12016 12024
refl 12015
law 12026
subst 12025 11068 10351 11117 12027
subst 12017 12018 11663 12023 12028
* 11062 128
+ 11071 11113
= 12030 12031
* 11125 8
* 11125 5
+ 12034 11128
= 12033 12035
all 12036
spec 74 64 2307
spec 12037 112 12038
spec 12032 127 12039
subst 12014 12015 11663 12029 12040
refl 11675
law 12042
subst 12013 11673 11663 12041 12043
subst 11679 11680 11664 12011 12044
* 11659 1
+ 11113 11996
= 12046 12047
spec 11131 11651 11132
spec 12048 11653 12049
subst 11662 11675 11664 12045 12050
subst 11662 11664 10378 11672 12051
* 11652 1436
* 11659 1837
= 12054 12046
+ 1 446
= 2317 12056
spec 15 127 2307
spec 12057 112 12058
refl 12053
law 12060
subst 12055 1436 11653 12059 12061
* 1 1837
= 9174 12063
= 9173 1
* 11138 11559
* 11140 11138
= 12067 1
+ 11499 11650
+ 11502 1
+ 11501 1
+ 11062 12071
= 12070 12072
+ 11126 1
+ 11125 8
= 12074 12075
all 12076
spec 23 64 2307
spec 12077 11498 12078
spec 12073 11650 12079
* 10917 11559
+ 11560 12081
* 11063 11138
+ 11561 12083
= 12084 1
+ 11499 12081
+ 11502 12083
= 12087 12070
= 12083 1
+ 11059 11649
+ 11064 1
+ 1 11064
= 12091 12092
spec 15 11059 2307
spec 12093 11649 12094
* 10917 10915
+ 10918 12096
* 11063 10917
+ 11144 12098
= 12099 1
+ 11059 12096
+ 11064 12098
= 12102 12091
= 12098 1
* 5 11349
* 5 10387
* 17 12106
= 12107 1
* 64 10355
spec 11115 10355 11116
* 59 10355
* 69 10387
* 1 10387
= 12112 12113
refl 12111
law 12115
subst 12114 59 64 11163 12116
= 1 12112
spec 84 10355 11168
subst 12118 12111 12105 12119 12116
subst 12108 12111 12109 12117 12120
subst 12108 12109 11649 12110 12121
* 590 10915
* 5 12123
* 597 10917
* 17 12125
= 12126 70
= 12125 1
* 1 11301
* 5 11303
= 12130 59
refl 12129
law 12132
subst 12131 11301 10355 11306 12133
* 9262 446
spec 11370 446 11371
* 9261 446
* 10868 590
= 12138 9262
refl 12137
law 12140
subst 12139 9261 9262 11175 12141
= 1 12138
spec 10871 446 11381
subst 12143 12137 12123 12144 12141
subst 12128 12137 12135 12142 12145
subst 12128 12135 12129 12136 12146
subst 12128 12129 11349 12134 12147
refl 12124
law 12149
subst 12127 12123 11349 12148 12150
spec 11095 10915 11096
subst 12104 12124 12105 12151 12152
subst 12104 12105 11649 12122 12153
refl 12101
law 12155
subst 12103 12096 11649 12154 12156
+ 1 12098
= 12099 12158
refl 12097
law 12160
subst 12159 10918 11059 11181 12161
subst 12100 12101 12090 12157 12162
* 11063 8
+ 11144 11093
= 12164 12165
* 11775 8
* 11775 5
* 11775 1
+ 12168 12169
= 12167 12170
all 12171
spec 74 10917 2307
spec 12172 1 12173
spec 12166 10915 12174
subst 12089 12097 12090 12163 12175
subst 12089 12090 11650 12095 12176
refl 12086
law 12178
subst 12088 12081 11650 12177 12179
+ 1 12083
= 12084 12181
refl 12082
law 12183
subst 12182 11560 11499 11600 12184
subst 12085 12086 12069 12180 12185
spec 11193 11559 11199
subst 12068 12082 12069 12186 12187
subst 12068 12069 11652 12080 12188
* 11138 8027
* 11140 1120
= 12191 11191
refl 12190
law 12193
subst 12192 8027 11559 11625 12194
* 1 1120
= 9173 12196
refl 8028
law 12198
subst 12197 1120 11138 11231 12199
subst 12065 12190 12066 12195 12200
subst 12065 12066 11652 12189 12201
refl 8029
law 12203
subst 12064 8028 11652 12202 12204
subst 9175 12053 11654 12062 12205
subst 9175 11654 10378 12052 12206
subst 9175 10378 9182 11647 12207
subst 9175 9182 8030 10349 12208
mp 8031 9172 12209
mp 8026 2307 12210
intro 12211
gen 12212
mp 7934 7935 12213
intro 12214
dne 12215
mp 7994 2307 12216
intro 12217
gen 12218
mp 7934 7935 12219
intro 12220
dne 12221
mp 7960 2307 12222
intro 12223
gen 12224
mp 7934 7935 12225
intro 12226
dne 12227
intro 12228
intro 12229
intro 12230
gen 12231
gen 12232
gen 12233
gen 12234
gen 12235
mp 1875 7908 12236
intro 12237
imp 262 1545
= 2 17
imp 12240 89
all 12241
imp 12242 89
= 1547 446
imp 1461 1605
imp 12245 89
imp 12246 89
imp 12244 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12243 12261
imp 12262 89
imp 12239 12263
imp 12264 89
* 55 51
= 12266 1
+ 0 5
= 12268 5
+ 0 17
= 12270 17
= 12266 5
= 740 0
imp 12273 89
all 12274
imp 12275 89
imp 12276 1545
= 2 112
imp 12278 89
all 12279
imp 12280 89
= 1547 590
imp 1214 1605
imp 12283 89
imp 12284 89
imp 12282 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12281 12299
imp 12300 89
imp 12277 12301
imp 12302 89
imp 12272 12303
imp 978 12304
imp 312 12305
imp 1016 12306
imp 12271 12307
= 1547 112
imp 1598 5382
imp 1146 12310
imp 1596 12311
imp 7662 12312
imp 12309 12313
all 12314
+ 0 127
= 12316 127
= 740 1470
imp 12318 89
all 12319
imp 12320 89
+ 1475 112
= 17 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 12321 12327
imp 12328 89
imp 12329 89
imp 1468 12330
imp 12331 89
imp 12332 89
imp 258 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 5408 1545
imp 1675 1605
imp 12343 89
imp 12344 89
imp 5414 12345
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
imp 5413 12359
imp 12360 89
imp 12342 12361
imp 12362 89
imp 1598 12363
imp 12341 12364
imp 1596 12365
imp 1572 12366
imp 12317 12367
all 12368
all 12369
imp 5466 1545
imp 2280 1605
imp 12372 89
imp 12373 89
imp 5472 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 5471 12388
imp 12389 89
imp 12371 12390
imp 12391 89
imp 1598 12392
imp 1146 12393
imp 1596 12394
imp 1461 12395
imp 12244 12396
all 12397
all 12398
all 12399
= 1023 0
imp 12401 89
all 12402
imp 12403 89
imp 12404 1028
= 2 597
imp 12406 89
all 12407
imp 12408 89
= 1547 1036
imp 1596 1152
imp 12411 89
imp 12412 89
imp 1075 12413
imp 12414 89
imp 12415 89
imp 12410 12416
imp 12417 89
imp 12418 89
all 12419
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
imp 12409 12430
imp 12431 89
imp 12405 12432
imp 12433 89
imp 1251 12434
imp 1146 12435
imp 1596 12436
imp 1214 12437
imp 12282 12438
all 12439
all 12440
all 12441
all 12442
spec 7876 0 7877
spec 12443 51 12444
spec 12400 5 12445
spec 12370 1 12446
spec 12315 51 12447
spec 12308 1 12448
spec 3 5 2307
mp 12269 12449 12450
mp 847 12451 2307
mp 312 12452 2307
mp 847 12453 2307
* 244 51
= 12455 1
= 12455 52
refl 12266
law 12458
subst 12457 55 1 11614 12459
subst 12456 52 1 7893 12460
mp 12267 12454 12461
mp 12265 2307 12462
intro 12463
gen 12464
mp 891 7592 12465
intro 12466
dne 12467
gen 12468
mp 1627 12238 12469
intro 12470
spec 181 590 2307
= 2649 5
imp 12473 89
all 12474
imp 12475 89
= 2747 5
imp 12477 89
all 12478
imp 12479 89
imp 12476 12480
imp 6949 12481
= 4701 17
imp 12483 89
all 12484
imp 12485 89
= 4701 5
imp 12487 89
all 12488
imp 12489 89
imp 108 12490
imp 12486 12491
all 12492
spec 125 848 2307
spec 12493 446 12494
spec 12482 590 12495
mp 1027 12496 2307
spec 1032 112 2307
mp 1178 12498 2307
intro 12499
mp 1034 12497 12500
mp 7796 12472 12501
intro 12502
dne 12503
intro 12504
mp 1029 2307 12505
+ 765 590
= 12507 798
imp 9140 4265
imp 12509 89
imp 12510 89
imp 2468 12511
imp 12512 89
imp 12513 89
imp 2280 12514
imp 12515 89
imp 12516 89
imp 12508 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
spec 1170 112 2307
+ 597 446
= 12530 765
= 1023 1650
imp 12532 89
all 12533
imp 12534 89
+ 1655 597
= 17 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12535 12541
imp 12542 89
imp 12543 89
imp 1647 12544
imp 12545 89
imp 12546 89
imp 258 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 9666 89
imp 7932 12556
imp 12557 89
imp 12558 89
imp 1699 12559
imp 12560 89
imp 12561 89
imp 12555 12562
imp 12563 89
imp 12564 89
imp 12531 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
spec 12526 17 2307
= 5838 597
= 2246 1323
imp 12576 89
all 12577
imp 12578 89
+ 1328 590
= 17 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12579 12585
imp 12586 89
imp 12587 89
imp 1320 12588
imp 12589 89
imp 12590 89
imp 258 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 9567 89
imp 12341 12600
imp 12601 89
imp 12602 89
imp 1214 12603
imp 12604 89
imp 12605 89
imp 12599 12606
imp 12607 89
imp 12608 89
imp 12575 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
spec 12571 5 2307
spec 12612 1 2307
mp 1178 2307 2307
mp 1214 2307 2307
mp 1249 2307 2307
mp 1146 2307 2307
mp 1251 12620 2307
intro 12621
mp 1271 12619 12622
intro 12623
mp 1274 12618 12624
intro 12625
mp 1277 12617 12626
intro 12627
mp 1280 12616 12628
intro 12629
mp 12614 12615 12630
intro 12631
mp 12573 12574 12632
intro 12633
mp 12528 12529 12634
intro 12635
intro 12636
mp 1173 12506 12637
intro 12638
intro 12639
intro 12640
intro 12641
intro 12642
intro 12643
gen 12644
gen 12645
gen 12646
gen 12647
gen 12648
gen 12649
gen 12650
mp 1540 12471 12651
intro 12652
intro 6223
mp 1435 2307 12654
spec 181 5 2307
= 740 5
imp 12657 89
all 12658
imp 12659 89
imp 108 12660
imp 1267 12661
imp 108 6813
imp 6276 12663
all 12664
spec 125 6 2307
spec 12665 1 12666
spec 12662 5 12667
mp 186 12668 2307
mp 204 12669 2307
mp 7596 12656 12670
intro 12671
dne 12672
intro 12673
mp 1522 12655 12674
intro 12675
intro 12676
gen 12677
gen 12678
mp 1528 12653 12679
intro 12680
= 127 112
imp 1146 89
all 12683
spec 892 17 2307
= 446 127
= 69 193
imp 12687 89
all 12688
= 59 0
imp 12690 89
spec 198 59 2307
= 0 59
imp 326 6215
spec 189 0 2307
spec 12694 59 12695
= 313 148
imp 12697 89
all 12698
imp 12699 89
imp 326 12700
imp 571 12701
spec 333 5 2307
spec 12702 1 12703
imp 9084 326
spec 991 590 2307
spec 12705 5 12706
mp 1372 12707 2307
mp 322 12704 12708
imp 12341 326
spec 991 112 2307
spec 12710 1 12711
mp 1146 12712 2307
mp 326 12709 12713
mp 330 12696 12714
= 1 69
refl 59
law 12717
subst 12716 59 0 2307 12718
mp 12693 12715 12719
intro 12720
mp 12691 12692 12721
= 590 446
* 590 193
* 446 193
= 12724 12725
* 597 193
= 12727 12724
= 597 590
imp 12728 12729
* 765 193
= 12731 221
= 765 5
imp 12732 12733
all 12734
spec 229 590 2307
spec 12735 446 12736
spec 12730 1 12737
= 9251 9261
* 597 430
= 12740 1
* 446 69
* 430 597
= 12743 1
= 127 1
* 69 446
* 430 590
= 12747 1
* 590 430
= 1 12749
= 12749 1
* 446 11062
* 590 11125
= 12753 1
* 5 9239
* 17 9242
= 12756 70
refl 12755
law 12758
subst 12757 9239 9206 9265 12759
* 10882 17
spec 10886 17 10892
* 10846 17
* 9240 112
= 12764 9317
refl 12763
law 12766
subst 12765 10846 10882 10898 12767
= 1 12764
spec 10905 17 10906
subst 12769 12763 12752 12770 12767
subst 12754 12763 12761 12768 12771
subst 12754 12761 12755 12762 12772
subst 12754 12755 10384 12760 12773
= 12749 9261
= 335 9317
spec 66 17 2307
spec 12776 5 12777
refl 12742
law 12779
subst 12775 69 11062 12778 12780
subst 12751 12752 10384 12774 12781
subst 12750 12742 10384 12782 12780
* 17 335
= 11128 12784
spec 10890 17 10891
spec 12785 446 12786
= 12747 9262
refl 12746
law 12789
subst 12788 69 11062 12778 12790
subst 12748 11508 10384 12787 12791
subst 12748 10384 12742 12783 12792
= 1 12747
= 3381 765
= 2133 798
* 335 590
= 12797 127
imp 7932 12798
imp 9565 12799
imp 9665 12800
imp 12796 12801
imp 9639 12802
= 3319 1036
= 2747 1050
imp 12805 89
all 12806
imp 12807 89
+ 1055 765
= 17 12809
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
imp 12808 12814
imp 12815 89
imp 12816 89
imp 1045 12817
imp 12818 89
imp 12819 89
imp 258 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
= 4263 446
imp 9140 12829
imp 1112 12830
imp 12828 12831
imp 12804 12832
imp 9773 12833
all 12834
= 3393 1179
imp 9084 1148
imp 2718 12837
imp 2792 12838
imp 12836 12839
imp 9883 12840
all 12841
all 12842
= 798 0
imp 9896 12844
* 59 1047
= 12846 17
imp 12847 89
imp 1146 12848
imp 12849 89
imp 12850 89
imp 9962 12851
imp 12852 89
imp 12853 89
imp 9938 12854
imp 12855 89
imp 12856 89
imp 9904 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 9902 12871
imp 12872 89
imp 12845 12873
imp 12874 89
imp 1146 9511
imp 9509 12876
imp 4745 12877
imp 9485 12878
imp 12875 12879
all 12880
all 12881
all 12882
= 9995 1047
imp 12884 89
all 12885
imp 12886 89
imp 12887 1028
+ 1047 1
= 12889 1076
imp 12890 89
all 12891
imp 12892 89
+ 2508 112
= 12894 2657
= 637 9913
imp 12896 89
all 12897
imp 12898 89
+ 9918 127
= 17 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12899 12905
imp 12906 89
imp 12907 89
imp 9911 12908
imp 12909 89
imp 12910 89
imp 258 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 1152
imp 12920 89
imp 12921 89
imp 10039 12922
imp 12923 89
imp 12924 89
imp 12895 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12893 12939
imp 12940 89
imp 12888 12941
imp 12942 89
imp 9609 1252
imp 4918 12944
imp 9585 12945
imp 12943 12946
all 12947
all 12948
all 12949
all 12950
+ 4372 1
= 12952 590
imp 12953 89
all 12954
imp 12955 89
imp 12956 1028
= 1030 1038
imp 12958 89
all 12959
imp 12960 89
= 1035 2828
v n23
= 169 12963
imp 12964 89
all 12965
imp 12966 89
imp 12967 297
all 12968
all 12969
* 8636 5
s 12971
= 1046 12972
imp 12973 89
all 12974
imp 12975 89
* 1 12972
+ 12977 446
= 17 12978
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 12976 12983
imp 12984 89
imp 12985 89
imp 12970 12986
imp 12987 89
imp 12988 89
imp 258 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 1155
imp 12998 89
imp 12999 89
imp 12962 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 12961 13014
imp 13015 89
imp 12957 13016
imp 13017 89
= 1177 1076
imp 9719 1253
imp 13019 13020
imp 13018 13021
all 13022
all 13023
all 13024
all 13025
all 13026
spec 1262 765 2307
spec 13027 597 13028
spec 12951 446 13029
spec 12883 127 13030
spec 12843 112 13031
spec 12835 17 13032
spec 12803 5 13033
mp 9539 13034 2307
mp 12795 13035 2307
mp 9565 13036 2307
mp 1348 13037 2307
mp 1495 13038 2307
subst 12794 12746 112 13039 12790
subst 12745 12746 12742 12793 13040
imp 9477 9577
imp 9509 9615
imp 13043 89
imp 13044 89
imp 4745 13045
imp 13046 89
imp 13047 89
imp 9485 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 9483 13062
imp 13063 89
imp 13042 13064
imp 13065 89
imp 9576 9677
imp 9609 9749
imp 13068 89
imp 13069 89
imp 4918 13070
imp 13071 89
imp 13072 89
imp 9585 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 9583 13087
imp 13088 89
imp 13067 13089
imp 13090 89
* 335 597
= 13092 127
imp 7932 13093
imp 9565 13094
imp 9665 13095
imp 12796 13096
imp 13091 13097
imp 9676 9787
imp 9743 9859
imp 13100 89
imp 13101 89
imp 9719 13102
imp 13103 89
imp 13104 89
imp 9685 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 9683 13119
imp 13120 89
imp 13099 13121
imp 13122 89
= 1147 446
imp 9140 13124
imp 1112 13125
imp 12828 13126
imp 12804 13127
imp 13123 13128
all 13129
imp 9786 12844
imp 9853 12851
imp 13132 89
imp 13133 89
imp 9829 13134
imp 13135 89
imp 13136 89
imp 9795 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 9793 13151
imp 13152 89
imp 13131 13153
imp 13154 89
imp 9084 9511
imp 2718 13156
imp 2792 13157
imp 12836 13158
imp 13155 13159
all 13160
all 13161
= 1036 0
imp 9896 13163
* 59 1076
= 13165 17
imp 13166 89
imp 1146 13167
imp 13168 89
imp 13169 89
imp 9962 13170
imp 13171 89
imp 13172 89
imp 9938 13173
imp 13174 89
imp 13175 89
imp 9904 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 9902 13190
imp 13191 89
imp 13164 13192
imp 13193 89
imp 1146 9611
imp 9509 13195
imp 4745 13196
imp 9485 13197
imp 13194 13198
all 13199
all 13200
all 13201
spec 12951 590 13029
spec 13202 127 13203
spec 13162 112 13204
spec 13130 17 13205
spec 13098 5 13206
mp 13066 13207 2307
mp 12795 13208 2307
mp 9565 13209 2307
mp 1348 13210 2307
mp 1495 13211 2307
subst 12744 112 12742 13041 13212
= 1 12743
* 11062 590
spec 12785 590 12786
= 12743 9252
refl 11574
law 13218
subst 13217 69 11062 12778 13219
subst 12744 13215 11501 13216 13220
subst 13214 11574 11501 13221 13219
* 590 11062
* 597 11125
= 13224 1
* 5 9240
* 17 9243
= 13227 70
refl 13226
law 13229
subst 13228 9240 9207 9255 13230
* 10917 17
spec 11095 17 11096
* 10926 17
* 11208 112
= 13235 9317
refl 13234
law 13237
subst 13236 10926 10917 11214 13238
= 1 13235
spec 11357 17 11358
subst 13240 13234 13223 13241 13238
subst 13225 13234 13232 13239 13242
subst 13225 13232 13226 13233 13243
subst 13225 13226 11501 13231 13244
= 12740 9251
* 590 69
refl 13247
law 13248
subst 13246 69 11062 12778 13249
subst 12741 13223 11501 13245 13250
subst 12741 11501 11574 13222 13251
subst 12741 11574 12742 13213 13252
subst 12739 69 193 2307 13253
mp 12726 12738 13254
mp 12723 2307 13255
intro 13256
gen 13257
mp 12689 12722 13258
intro 13259
dne 13260
mp 12686 2307 13261
intro 13262
gen 13263
mp 12684 12685 13264
intro 13265
dne 13266
mp 12682 2307 13267
intro 13268
gen 13269
mp 7934 7935 13270
intro 13271
dne 13272
mp 6805 2307 13273
intro 13274
gen 13275
mp 7934 7935 13276
intro 13277
dne 13278
mp 37 2307 13279
intro 13280
gen 13281
mp 1310 6822 13282
intro 13283
dne 13284
mp 104 2307 13285
intro 13286
spec 7510 1 7511
mp 1305 13288 2307
mp 1427 13289 2307
subst 5079 1 0 13290 5350
subst 3101 0 1 13291 7514
mp 104 2307 13292
intro 13293
mp 6804 13287 13294
intro 13295
dne 13296
intro 13297
intro 13298
gen 13299
gen 13300
gen 13301
gen 13302
mp 1433 12681 13303
intro 13304
mp 1268 2307 2307
intro 13306
intro 13307
mp 1295 2307 13308
intro 13309
dne 13310
mp 1267 13311 2307
intro 13312
intro 13313
gen 13314
gen 13315
gen 13316
mp 1301 13305 13317
intro 13318
mp 1173 2307 2307
intro 13320
intro 13321
mp 1175 2307 13322
intro 13323
dne 13324
mp 1034 13325 12500
= 12746 112
= 12747 127
* 127 112
* 13329 597
= 13330 446
* 11522 765
= 13332 590
* 11301 798
= 13334 1
= 1 597
= 4701 1050
imp 13337 89
all 13338
imp 13339 89
+ 1055 798
= 17 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 13340 13346
imp 13347 89
imp 13348 89
imp 1045 13349
imp 13350 89
imp 13351 89
imp 258 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
= 4874 2767
imp 13361 89
all 13362
imp 13363 89
+ 2772 1036
= 17 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13364 13370
imp 13371 89
imp 13372 89
imp 2764 13373
imp 13374 89
imp 13375 89
imp 258 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
= 740 2767
imp 13385 89
all 13386
imp 13387 89
+ 2772 112
= 17 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13388 13394
imp 13395 89
imp 13396 89
imp 2764 13397
imp 13398 89
imp 13399 89
imp 258 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
= 597 1
imp 13408 13409
imp 13384 13410
= 740 4720
imp 13412 89
all 13413
imp 13414 89
+ 4725 112
= 17 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13415 13421
imp 13422 89
imp 13423 89
imp 4718 13424
imp 13425 89
imp 13426 89
imp 258 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 104
imp 9609 13436
all 13437
spec 1020 1036 2307
spec 13438 590 13439
spec 13411 17 13440
mp 13360 13441 2307
mp 1075 13442 2307
refl 590
law 13444
subst 13336 590 17 13443 13445
* 10915 798
= 13447 112
= 1 590
= 2747 1087
imp 13450 89
all 13451
imp 13452 89
+ 1092 765
= 17 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13453 13459
imp 13460 89
imp 13461 89
imp 1083 13462
imp 13463 89
imp 13464 89
imp 258 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
= 740 1050
imp 13474 89
all 13475
imp 13476 89
+ 1055 112
= 17 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13477 13483
imp 13484 89
imp 13485 89
imp 1045 13486
imp 13487 89
imp 13488 89
imp 258 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
= 590 1
imp 13497 13498
imp 13360 13499
imp 13408 104
imp 9509 13501
all 13502
spec 1020 798 2307
spec 13503 446 13504
spec 13500 5 13505
mp 13473 13506 2307
mp 1112 13507 2307
refl 446
law 13509
subst 13449 446 5 13508 13510
* 70 798
= 13512 112
= 1 446
= 1023 1323
imp 13515 89
all 13516
imp 13517 89
+ 1328 597
= 17 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13518 13524
imp 13525 89
imp 13526 89
imp 1320 13527
imp 13528 89
imp 13529 89
imp 258 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
= 2747 1650
imp 13539 89
all 13540
imp 13541 89
+ 1655 765
= 17 13543
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
imp 13542 13548
imp 13549 89
imp 13550 89
imp 1647 13551
imp 13552 89
imp 13553 89
imp 258 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
= 446 1
imp 9028 13563
imp 13562 13564
= 740 1087
imp 13566 89
all 13567
imp 13568 89
+ 1092 112
= 17 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13569 13575
imp 13576 89
imp 13577 89
imp 1083 13578
imp 13579 89
imp 13580 89
imp 258 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 104
imp 1112 13590
all 13591
spec 1020 597 2307
spec 13592 127 13593
spec 13565 1 13594
mp 13538 13595 2307
imp 589 297
all 13597
all 13598
* 380 5
s 13600
= 637 13601
imp 13602 89
all 13603
imp 13604 89
* 1 13601
+ 13606 127
= 17 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 13605 13612
imp 13613 89
imp 13614 89
imp 13599 13615
imp 13616 89
imp 13617 89
imp 258 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
+ 798 597
= 1035 13627
+ 1 765
= 5058 13629
= 127 765
imp 13630 13631
= 12056 13
= 446 5
imp 13633 13634
all 13635
spec 46 112 2307
spec 13636 597 13637
spec 13632 798 13638
+ 1036 127
= 13640 1
+ 1036 765
= 1 13642
refl 13627
law 13644
subst 13643 13627 1036 2307 13645
subst 13641 1036 13627 13646 2307
mp 13628 13639 13647
subst 13626 112 597 13648 2307
mp 9084 13596 13649
refl 127
law 13651
subst 13514 127 1 13650 13652
subst 13513 1 127 13653 2307
subst 13448 5 446 13511 13654
subst 13335 17 590 13446 13655
intro 13656
mp 1148 2307 2307
intro 13658
intro 13659
mp 1150 2307 13660
intro 13661
dne 13662
mp 1148 13657 13663
intro 13664
intro 12620
intro 13666
mp 1150 2307 13667
intro 13668
dne 13669
mp 1146 13665 13670
intro 13671
mp 1151 2307 2307
intro 13673
intro 13674
mp 1153 2307 13675
intro 13676
dne 13677
mp 1151 13672 13678
intro 13679
mp 1112 2307 2307
intro 13681
intro 13682
mp 1153 2307 13683
intro 13684
dne 13685
mp 1112 13680 13686
intro 13687
mp 1154 2307 2307
intro 13689
intro 13690
mp 1156 2307 13691
intro 13692
dne 13693
mp 1154 13688 13694
intro 13695
mp 1075 2307 2307
intro 13697
intro 13698
mp 1156 2307 13699
intro 13700
dne 13701
mp 1075 13696 13702
intro 13703
mp 1157 2307 2307
intro 13705
intro 13706
mp 1159 2307 13707
intro 13708
dne 13709
mp 1157 13704 13710
intro 13711
mp 1037 2307 2307
intro 13713
intro 13714
mp 1159 2307 13715
intro 13716
dne 13717
mp 1037 13712 13718
intro 13719
mp 1160 13720 2307
mp 13333 2307 13721
intro 13722
gen 13723
mp 1162 2307 13724
intro 13725
dne 13726
mp 13331 2307 13727
intro 13728
gen 13729
mp 1165 2307 13730
intro 13731
dne 13732
mp 13328 2307 13733
intro 13734
gen 13735
mp 1168 2307 13736
intro 13737
dne 13738
mp 13327 2307 13739
intro 13740
gen 13741
mp 1171 13326 13742
intro 13743
dne 13744
intro 13745
intro 13746
intro 13747
intro 13748
intro 13749
gen 13750
gen 13751
gen 13752
gen 13753
gen 13754
gen 13755
gen 13756
mp 1263 13319 13757
intro 13758
= 169 1022
imp 13760 89
all 13761
imp 13762 89
imp 13763 297
all 13764
all 13765
* 1794 5
s 13767
= 637 13768
imp 13769 89
all 13770
imp 13771 89
* 1 13768
+ 13773 127
= 17 13774
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
imp 13772 13779
imp 13780 89
imp 13781 89
imp 13766 13782
imp 13783 89
imp 13784 89
imp 258 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
= 740 13768
imp 13794 89
all 13795
imp 13796 89
+ 13773 112
= 17 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13797 13803
imp 13804 89
imp 13805 89
imp 13766 13806
imp 13807 89
imp 13808 89
imp 258 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 13817 104
imp 13793 13818
all 13819
all 13820
imp 1020 13821
all 13822
imp 917 104
imp 1596 13824
all 13825
all 13826
ind 1020
spec 919 1 2307
mp 917 13829 2307
subst 5079 1 51 13830 5350
spec 919 5 2307
mp 1596 13832 2307
subst 3101 51 1 13831 13833
intro 13834
intro 13835
gen 13836
gen 13837
mp 13827 13828 13838
= 17 385
imp 13840 89
imp 1146 13841
imp 13842 89
imp 13843 89
all 13844
= 169 1222
imp 13846 89
all 13847
imp 13848 89
imp 13849 297
all 13850
all 13851
* 4293 5
s 13853
= 740 13854
imp 13855 89
all 13856
imp 13857 89
* 1 13854
+ 13859 112
= 17 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13858 13865
imp 13866 89
imp 13867 89
imp 13852 13868
imp 13869 89
imp 13870 89
imp 258 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
= 5 646
imp 13880 89
imp 12341 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13879 13886
spec 988 17 2307
spec 13887 5 13888
mp 13793 13889 2307
= 17 646
imp 13891 89
imp 12341 13892
imp 13893 89
imp 13894 89
all 13895
= 637 13854
imp 13897 89
all 13898
imp 13899 89
+ 13859 127
= 17 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13900 13906
imp 13907 89
imp 13908 89
imp 13852 13909
imp 13910 89
imp 13911 89
imp 258 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
= 169 1187
imp 13921 89
all 13922
imp 13923 89
imp 13924 297
all 13925
all 13926
* 4360 5
s 13928
= 740 13929
imp 13930 89
all 13931
imp 13932 89
* 1 13929
+ 13934 112
= 17 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13933 13940
imp 13941 89
imp 13942 89
imp 13927 13943
imp 13944 89
imp 13945 89
imp 258 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
= 5 8027
imp 13955 89
imp 7932 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13954 13961
spec 988 112 2307
spec 13962 5 13963
mp 13920 13964 2307
= 9192 1
mp 13891 2307 2307
intro 13967
intro 13968
mp 13893 2307 13969
intro 13970
dne 13971
subst 4219 17 646 13972 5056
= 9192 8027
imp 7932 3101
imp 1461 13975
imp 9140 104
imp 1372 13977
all 13978
spec 13979 5 2307
spec 13976 1 13980
= 112 643
imp 13982 89
imp 1495 13983
mp 1495 2307 2307
intro 13985
intro 13986
mp 13984 2307 13987
intro 13988
dne 13989
mp 1495 13981 13990
mp 12341 2307 2307
intro 13992
intro 13993
mp 13893 2307 13994
intro 13995
dne 13996
mp 12341 13991 13997
refl 643
law 13999
subst 13974 5 1 13998 14000
subst 13966 646 17 13973 14001
mp 13982 2307 2307
intro 14003
intro 14004
mp 13984 2307 14005
intro 14006
dne 14007
subst 12745 643 17 14002 14008
mp 6805 2307 14009
intro 14010
gen 14011
mp 13896 13965 14012
intro 14013
dne 14014
mp 37 2307 14015
intro 14016
gen 14017
mp 13845 13890 14018
intro 14019
dne 14020
intro 14021
intro 14022
gen 14023
gen 14024
intro 14025
gen 14026
mp 13823 13839 14027
mp 1021 13759 14028
intro 14029
imp 944 326
all 14031
imp 991 14032
all 14033
imp 917 326
all 14035
ind 991
spec 317 0 2307
subst 326 51 1 13831 14038
intro 14039
gen 14040
mp 14036 14037 14041
= 5 385
imp 14043 89
imp 1146 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 13817 14049
spec 988 5 2307
spec 14050 1 14051
mp 944 14052 2307
subst 7215 5 979 2307 7440
= 313 380
imp 14055 89
all 14056
imp 14057 89
= 313 636
imp 14059 89
all 14060
imp 14061 89
= 313 643
imp 14063 89
all 14064
imp 14065 89
imp 326 14066
imp 14062 14067
spec 333 168 2307
spec 14068 1 14069
spec 317 17 2307
mp 14058 14070 14071
imp 1146 326
spec 14073 1 2307
mp 978 14074 2307
mp 326 14072 14075
subst 326 979 5 14054 14076
intro 14077
mp 980 2307 2307
intro 14079
intro 14080
mp 982 2307 14081
intro 14082
dne 14083
mp 980 14078 14084
intro 14085
mp 978 2307 2307
intro 14087
intro 14088
mp 982 2307 14089
intro 14090
dne 14091
mp 978 14086 14092
intro 14093
mp 983 14094 2307
mp 322 2307 14095
intro 14096
gen 14097
mp 985 14053 14098
intro 14099
dne 14100
intro 14101
gen 14102
intro 14103
gen 14104
mp 14034 14042 14105
mp 992 14030 14106
intro 14107
imp 13845 89
= 112 646
imp 14110 89
imp 12341 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
s 9192
= 7 14117
imp 14118 89
all 14119
imp 14120 89
* 1 14117
+ 14122 5
= 112 14123
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 14121 14128
imp 14129 89
imp 14130 89
all 14131
= 446 270
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 268 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
all 14142
spec 417 5 2307
spec 14143 1 14144
spec 415 112 14145
= 127 8027
imp 14147 89
imp 7932 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
spec 14151 1 2307
= 127 251
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 249 14159
imp 14160 89
= 590 270
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 268 14166
imp 14167 89
= 590 289
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 287 14173
imp 14174 89
imp 14168 14175
imp 1116 14176
all 14177
all 14178
= 169 1121
imp 14180 89
all 14181
imp 14182 89
+ 1126 17
= 127 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14183 14189
imp 14190 89
imp 14191 89
imp 14179 14192
imp 14193 89
imp 14194 89
imp 14161 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
spec 12339 17 2307
s 9219
= 243 14202
imp 14203 89
all 14204
imp 14205 89
* 1 14202
+ 14207 51
= 112 14208
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14206 14213
imp 14214 89
* 281 127
s 14216
= 280 14217
imp 14218 89
all 14219
imp 14220 89
* 1 14217
+ 14222 278
= 446 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14221 14228
imp 14229 89
imp 822 14230
imp 948 14231
all 14232
all 14233
imp 14234 14131
imp 14235 89
imp 14236 89
imp 14215 14237
imp 14238 89
spec 14198 5 2307
mp 14215 2307 2307
= 7 462
imp 14242 89
all 14243
imp 14244 89
* 1 462
+ 14246 5
= 590 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14245 14252
imp 14253 89
+ 13601 1
* 6066 446
s 14256
= 14255 14257
imp 14258 89
all 14259
imp 14260 89
* 1 14257
+ 14262 13600
= 590 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14261 14268
imp 14269 89
imp 14254 14270
imp 6022 14271
* 281 590
s 14273
= 280 14274
imp 14275 89
all 14276
imp 14277 89
* 1 14274
+ 14279 278
= 597 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14278 14285
imp 14286 89
imp 606 14287
imp 13924 14288
all 14289
spec 14290 5 2307
spec 14272 1 14291
= 2649 1022
imp 14293 89
all 14294
imp 14295 89
= 8958 5
imp 14297 89
all 14298
imp 14299 89
imp 14300 12660
imp 5991 14301
spec 12665 590 12666
spec 14302 848 14303
mp 948 14304 2307
spec 102 590 2307
mp 14296 14305 14306
mp 13763 14292 14307
mp 822 14308 2307
intro 14309
intro 14310
gen 14311
gen 14312
mp 14234 2307 14313
mp 14130 14314 2307
intro 14315
mp 14236 14241 14316
intro 14317
mp 14239 14240 14318
intro 14319
mp 14200 14201 14320
intro 14321
mp 12341 2307 14322
+ 953 1
* 1794 17
s 14325
= 14324 14326
imp 14327 89
all 14328
imp 14329 89
* 1 14326
+ 14331 952
= 112 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14330 14337
imp 14338 89
= 637 14326
imp 14340 89
all 14341
imp 14342 89
+ 14331 127
= 112 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14343 14349
imp 14350 89
* 4293 112
s 14352
= 1046 14353
imp 14354 89
all 14355
imp 14356 89
* 1 14353
+ 14358 446
= 127 14359
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
imp 14357 14364
imp 14365 89
= 7 14353
imp 14367 89
all 14368
imp 14369 89
+ 14358 5
= 127 14371
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 14370 14376
imp 14377 89
imp 14378 12745
imp 14366 14379
* 4360 127
s 14381
= 169 14382
imp 14383 89
all 14384
imp 14385 89
* 1 14382
+ 14387 17
= 446 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14386 14393
imp 14394 89
= 7 14382
imp 14396 89
all 14397
imp 14398 89
+ 14387 5
= 446 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 14399 14405
imp 14406 89
imp 14407 104
imp 14395 14408
all 14409
= 169 462
imp 14411 89
all 14412
imp 14413 89
+ 14246 17
= 590 14415
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
imp 14414 14420
imp 14421 89
imp 14254 104
imp 14422 14423
all 14424
all 14425
= 597 540
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 538 14431
imp 14432 89
= 597 692
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 691 14438
imp 14439 89
imp 14440 104
imp 14433 14441
all 14442
all 14443
all 14444
spec 705 17 2307
spec 14445 5 14446
spec 14426 636 14447
spec 14410 112 14448
spec 14380 646 14449
mp 14351 14450 2307
= 1046 638
imp 14452 89
all 14453
imp 14454 89
= 2246 848
imp 14456 89
all 14457
imp 14458 89
s 9195
= 7 14460
imp 14461 89
all 14462
imp 14463 89
* 1 14460
+ 14465 5
= 127 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
+ 1121 1
= 14474 14353
imp 14475 89
all 14476
imp 14477 89
+ 14358 1120
= 127 14479
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
imp 14478 14484
imp 14485 89
imp 14473 14486
imp 14459 14487
imp 13763 14231
all 14489
spec 14490 127 2307
spec 14488 1 14491
spec 92 636 2307
mp 14455 14492 14493
mp 14130 14494 2307
mp 14339 14451 14495
mp 14110 14323 14496
intro 14497
mp 14113 14154 14498
intro 14499
mp 14153 2307 14500
intro 14501
gen 14502
mp 14132 14146 14503
intro 14504
dne 14505
intro 14506
mp 932 2307 2307
intro 14508
intro 14509
mp 934 2307 14510
intro 14511
dne 14512
mp 932 14507 14513
intro 14514
mp 855 2307 2307
intro 14516
intro 14517
mp 934 2307 14518
intro 14519
dne 14520
mp 855 14515 14521
intro 14522
mp 935 2307 2307
intro 14524
intro 14525
mp 937 2307 14526
intro 14527
dne 14528
mp 935 14523 14529
intro 14530
mp 258 2307 2307
intro 14532
intro 14533
mp 937 2307 14534
intro 14535
dne 14536
mp 258 14531 14537
intro 14538
mp 938 14539 2307
mp 14116 2307 14540
intro 14541
gen 14542
mp 940 2307 14543
intro 14544
dne 14545
mp 14109 2307 14546
intro 14547
gen 14548
mp 943 2307 14549
intro 14550
dne 14551
intro 14552
gen 14553
gen 14554
mp 989 14108 14555
intro 14556
= 5 51
= 17 51
= 637 14202
imp 14560 89
all 14561
imp 14562 89
+ 14207 127
= 112 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14563 14569
imp 14570 89
= 7 14202
imp 14572 89
all 14573
imp 14574 89
+ 14207 5
= 112 14576
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 14575 14581
imp 14582 89
imp 14583 5631
imp 14571 14584
s 9222
= 169 14586
imp 14587 89
all 14588
imp 14589 89
* 1 14586
+ 14591 17
= 127 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14590 14597
imp 14598 89
= 7 14586
imp 14600 89
all 14601
imp 14602 89
+ 14591 5
= 127 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14603 14609
imp 14610 89
imp 14611 104
imp 14599 14612
all 14613
= 590 540
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 538 14619
imp 14620 89
= 590 692
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 691 14626
imp 14627 89
imp 14628 104
imp 14621 14629
all 14630
all 14631
all 14632
spec 705 5 2307
spec 14633 1 14634
spec 703 0 14635
spec 14614 17 14636
spec 14585 51 14637
mp 905 14638 2307
mp 258 14639 2307
intro 14640
mp 905 2307 2307
intro 14642
intro 14643
mp 907 2307 14644
intro 14645
dne 14646
mp 905 14641 14647
intro 14648
mp 300 2307 2307
intro 14650
intro 14651
mp 907 2307 14652
intro 14653
dne 14654
mp 300 14649 14655
intro 14656
mp 908 2307 2307
intro 14658
intro 14659
mp 910 2307 14660
intro 14661
dne 14662
mp 908 14657 14663
intro 14664
mp 910 2307 14534
intro 14666
dne 14667
mp 258 14665 14668
intro 14669
mp 911 14670 2307
mp 14559 2307 14671
intro 14672
gen 14673
mp 913 2307 14674
intro 14675
dne 14676
mp 14558 2307 14677
intro 14678
gen 14679
mp 916 2307 14680
intro 14681
dne 14682
intro 14683
gen 14684
mp 920 14557 14685
intro 14686
imp 944 89
all 14688
imp 14689 89
imp 892 14690
all 14691
imp 917 89
all 14693
imp 14694 89
ind 892
spec 14693 51 2307
mp 312 14697 2307
intro 14698
mp 14695 14696 14699
imp 13817 89
all 14701
imp 14702 89
spec 14701 58 2307
* 638 112
s 14705
+ 14706 1
= 14707 13768
imp 14708 89
all 14709
imp 14710 89
+ 13773 14705
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 89
imp 13766 14720
imp 14721 89
imp 14722 89
imp 258 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 978 14731
spec 888 5 2307
spec 14732 1 14733
mp 847 14734 2307
mp 886 14704 14735
intro 14736
mp 14703 2307 14737
intro 14738
gen 14739
mp 891 2307 14740
intro 14741
dne 14742
intro 14743
gen 14744
mp 14692 14700 14745
mp 893 14687 14746
intro 14747
* 638 127
s 14749
+ 14750 1
= 14751 13768
imp 14752 89
all 14753
imp 14754 89
+ 13773 14749
= 17 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14755 14761
imp 14762 89
imp 14763 89
imp 13766 14764
imp 14765 89
imp 14766 89
imp 258 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
* 848 446
s 14776
+ 14777 1
= 14778 13854
imp 14779 89
all 14780
imp 14781 89
+ 13859 14776
= 17 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14782 14788
imp 14789 89
imp 14790 89
imp 13852 14791
imp 14792 89
imp 14793 89
imp 258 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
= 7 459
imp 14803 89
all 14804
imp 14805 89
* 1 459
+ 14807 5
= 590 14808
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 14806 14813
imp 14814 89
imp 14815 277
imp 13849 14816
all 14817
all 14818
imp 14819 89
imp 14790 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 606 277
imp 13924 14828
all 14829
all 14830
imp 14831 89
imp 13942 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
* 380 17
= 798 767
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 764 14846
imp 14847 89
imp 14848 277
imp 758 14849
all 14850
all 14851
imp 14852 89
imp 754 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
all 14861
all 14862
spec 790 5 2307
spec 14863 1 14864
spec 788 380 14865
spec 14840 14841 14866
* 1022 590
s 14868
+ 14869 1
= 14870 13929
imp 14871 89
all 14872
imp 14873 89
+ 13934 14868
= 17 14875
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 14874 14880
imp 14881 89
imp 14882 89
imp 13927 14883
imp 14884 89
imp 14885 89
imp 258 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
* 1222 597
s 14895
+ 14896 1
= 14897 4237
imp 14898 89
all 14899
imp 14900 89
+ 4242 14895
= 17 14902
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 14901 14907
imp 14908 89
imp 14909 89
imp 4234 14910
imp 14911 89
imp 14912 89
imp 258 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
= 112 251
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 249 14926
imp 14927 89
= 446 289
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 287 14933
imp 14934 89
imp 14139 14935
imp 13924 14936
all 14937
all 14938
= 112 14875
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14874 14944
imp 14945 89
imp 14946 89
imp 14939 14947
imp 14948 89
imp 14949 89
imp 14928 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
spec 14919 5 2307
spec 14953 1 2307
= 243 14586
imp 14958 89
all 14959
imp 14960 89
+ 14591 51
= 127 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14961 14967
imp 14968 89
= 313 848
imp 14970 89
all 14971
imp 14972 89
= 313 1022
imp 14974 89
all 14975
imp 14976 89
* 51 127
s 14978
= 7 14979
imp 14980 89
all 14981
imp 14982 89
* 1 14979
+ 14984 5
= 446 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14983 14990
imp 14991 89
imp 14992 14583
imp 14977 14993
spec 14818 0 2307
spec 14994 51 14995
spec 317 446 2307
mp 14973 14996 14997
mp 14969 14998 2307
mp 258 2307 14999
= 5 597
imp 15001 89
* 281 446
s 15003
= 280 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 278
= 590 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
= 6701 1222
imp 15018 89
all 15019
imp 15020 89
= 6067 1187
imp 15022 89
all 15023
imp 15024 89
* 6066 590
s 15026
= 7 15027
imp 15028 89
all 15029
imp 15030 89
* 1 15027
+ 15032 5
= 597 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15031 15038
imp 15039 89
* 6066 127
s 15041
= 7 15042
imp 15043 89
all 15044
imp 15045 89
* 1 15042
+ 15047 5
= 446 15048
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 15046 15053
imp 15054 89
imp 15040 15055
imp 15025 15056
imp 774 14815
imp 4231 15058
all 15059
spec 15060 6 2307
spec 15057 58 15061
= 6067 6
imp 15063 89
all 15064
imp 15065 89
imp 12660 15066
spec 175 6 2307
spec 15067 597 15068
mp 1116 15069 2307
mp 15021 15062 15070
= 740 798
imp 15072 89
all 15073
imp 15074 89
* 380 590
s 15076
= 7 15077
imp 15078 89
all 15079
imp 15080 89
* 1 15077
+ 15082 5
= 597 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15081 15088
imp 15089 89
= 14255 15027
imp 15091 89
all 15092
imp 15093 89
+ 15032 13600
= 597 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 15094 15100
imp 15101 89
imp 15090 15102
imp 15075 15103
* 281 597
s 15105
= 280 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 278
= 765 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
imp 774 15119
imp 1218 15120
all 15121
spec 15122 5 2307
spec 15104 1 15123
mp 1116 15124 2307
all 15060
imp 1917 808
all 15127
all 15128
= 740 1187
imp 15130 89
all 15131
imp 15132 89
imp 699 15090
imp 15133 15134
imp 15129 15135
* 168 798
s 15137
= 7 15138
imp 15139 89
all 15140
imp 15141 89
* 1 15138
+ 15143 5
= 1036 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15142 15149
imp 15150 89
imp 15151 774
imp 1738 15152
all 15153
all 15154
imp 14815 774
imp 4231 15156
imp 15155 15157
all 15158
* 168 1036
s 15160
= 7 15161
imp 15162 89
all 15163
imp 15164 89
* 1 15161
+ 15166 5
= 1179 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15165 15172
imp 15173 89
imp 15174 807
imp 589 15175
all 15176
all 15177
imp 606 807
imp 815 15179
imp 15178 15180
all 15181
all 15182
* 168 1179
s 15184
= 7 15185
imp 15186 89
all 15187
imp 15188 89
* 1 15185
+ 15190 5
= 1084 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15189 15196
imp 15197 89
= 1036 599
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 596 15203
imp 15204 89
imp 15198 15205
imp 589 15206
all 15207
all 15208
= 765 718
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 716 15214
imp 15215 89
imp 15216 15151
imp 815 15217
imp 15209 15218
all 15219
all 15220
all 15221
* 168 1084
s 15223
= 7 15224
imp 15225 89
all 15226
imp 15227 89
* 1 15224
+ 15229 5
= 1047 15230
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
imp 15228 15235
imp 15236 89
imp 15237 606
imp 589 15238
all 15239
all 15240
imp 822 15174
imp 815 15242
imp 15241 15243
all 15244
all 15245
all 15246
all 15247
= 1076 800
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 797 15253
imp 15254 89
imp 15255 606
imp 589 15256
all 15257
all 15258
= 1084 599
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 596 15264
imp 15265 89
imp 822 15266
imp 815 15267
imp 15259 15268
all 15269
all 15270
all 15271
all 15272
all 15273
spec 831 446 2307
spec 15274 127 15275
spec 15248 112 15276
spec 15222 17 15277
spec 15183 1022 15278
spec 15159 5 15279
spec 15136 1 15280
mp 15126 15281 2307
mp 13849 15282 2307
mp 277 15283 2307
mp 14815 15125 15284
mp 15017 15071 15285
intro 15286
imp 3101 89
imp 15288 12660
imp 121 15289
spec 210 5 2307
spec 15290 597 15291
= 740 6
imp 15293 89
all 15294
imp 15295 89
imp 15296 121
spec 349 5 2307
spec 15297 597 15298
mp 13849 15299 2307
mp 2756 15292 15300
mp 15002 15301 2307
mp 1116 15287 15302
mp 296 2307 15303
intro 15304
* 6 17
s 15306
+ 15307 1
s 6
* 15309 127
s 15310
= 15308 15311
imp 15312 89
all 15313
imp 15314 89
* 1 15311
+ 15316 15306
= 446 15317
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 15315 15322
imp 15323 89
subst 7215 5 597 2307 7440
+ 1189 1
* 1921 127
s 15327
= 15326 15328
imp 15329 89
all 15330
imp 15331 89
* 1 15328
+ 15333 1188
= 446 15334
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 15332 15339
imp 15340 89
= 7 8033
imp 15342 89
all 15343
imp 15344 89
* 1 8033
+ 15346 5
= 127 15347
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 15345 15352
imp 15353 89
= 1023 8033
imp 15355 89
all 15356
imp 15357 89
+ 15346 597
= 127 15359
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 15358 15364
imp 15365 89
= 2747 8060
imp 15367 89
all 15368
imp 15369 89
* 1 8060
+ 15371 765
= 446 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 15370 15377
imp 15378 89
= 7 8060
imp 15380 89
all 15381
imp 15382 89
+ 15371 5
= 446 15384
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 15383 15389
imp 15390 89
imp 15391 13409
imp 15379 15392
= 169 8087
imp 15394 89
all 15395
imp 15396 89
* 1 8087
+ 15398 17
= 590 15399
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15397 15404
imp 15405 89
= 7 8087
imp 15407 89
all 15408
imp 15409 89
+ 15398 5
= 590 15411
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
imp 15410 15416
imp 15417 89
imp 15418 104
imp 15406 15419
all 15420
= 169 15077
imp 15422 89
all 15423
imp 15424 89
+ 15082 17
= 597 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15425 15431
imp 15432 89
imp 15090 104
imp 15433 15434
all 15435
all 15436
= 765 540
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 538 15442
imp 15443 89
= 765 692
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 691 15449
imp 15450 89
imp 15451 104
imp 15444 15452
all 15453
all 15454
all 15455
spec 705 112 2307
spec 15456 17 15457
spec 15437 597 15458
spec 15421 590 15459
spec 15393 1 15460
* 1222 446
s 15462
= 1023 15463
imp 15464 89
all 15465
imp 15466 89
* 1 15463
+ 15468 597
= 590 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 15467 15474
imp 15475 89
= 2747 1222
imp 15477 89
all 15478
imp 15479 89
= 4701 1187
imp 15481 89
all 15482
imp 15483 89
* 1187 590
s 15485
= 7 15486
imp 15487 89
all 15488
imp 15489 89
* 1 15486
+ 15491 5
= 597 15492
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 15490 15497
imp 15498 89
imp 15499 15391
imp 15484 15500
spec 15060 597 2307
spec 15501 590 15502
spec 92 1022 2307
mp 15480 15503 15504
mp 15476 15505 2307
mp 15366 15461 15506
= 169 503
imp 15508 89
all 15509
imp 15510 89
* 1 503
+ 15512 17
= 446 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15511 15518
imp 15519 89
subst 15520 5 597 2307 2307
mp 15354 15507 15521
subst 15341 590 1 15522 2307
subst 15324 597 5 15325 15523
mp 296 2307 15524
intro 15525
mp 15002 15305 15526
intro 15527
dne 15528
intro 15529
intro 15530
gen 15531
gen 15532
mp 13852 2307 15533
mp 14790 15534 2307
intro 15535
mp 14793 15000 15536
intro 15537
mp 14796 14957 15538
intro 15539
mp 14955 14956 15540
intro 15541
intro 15542
mp 14819 2307 2307
intro 15544
intro 15545
mp 14821 2307 15546
intro 15547
dne 15548
mp 14819 15543 15549
intro 15550
mp 14790 2307 2307
intro 15552
intro 15553
mp 14821 2307 15554
intro 15555
dne 15556
mp 14790 15551 15557
intro 15558
mp 14822 15559 2307
mp 14921 2307 15560
intro 15561
gen 15562
mp 14824 2307 15563
intro 15564
dne 15565
mp 14894 2307 15566
intro 15567
gen 15568
mp 14827 14867 15569
intro 15570
dne 15571
intro 15572
mp 754 2307 2307
intro 15574
intro 15575
mp 837 2307 15576
intro 15577
dne 15578
mp 754 15573 15579
intro 15580
mp 835 2307 2307
intro 15582
intro 15583
mp 837 2307 15584
intro 15585
dne 15586
mp 835 15581 15587
intro 15588
mp 838 2307 2307
intro 15590
intro 15591
mp 840 2307 15592
intro 15593
dne 15594
mp 838 15589 15595
intro 15596
mp 840 2307 14534
intro 15598
dne 15599
mp 258 15597 15600
intro 15601
mp 841 15602 2307
mp 14802 2307 15603
intro 15604
gen 15605
mp 843 2307 15606
intro 15607
dne 15608
mp 14775 2307 15609
intro 15610
gen 15611
mp 846 2307 15612
intro 15613
dne 15614
intro 15615
gen 15616
gen 15617
mp 889 14748 15618
intro 15619
* 380 597
s 15621
= 7 15622
imp 15623 89
all 15624
imp 15625 89
* 1 15622
+ 15627 5
= 765 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 15626 15633
imp 15634 89
imp 15635 89
all 15636
imp 807 89
all 15638
imp 15639 89
= 1036 270
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 268 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
all 15650
spec 417 590 2307
spec 15651 446 15652
spec 15640 5 15653
= 169 15622
imp 15655 89
all 15656
imp 15657 89
+ 15627 17
= 765 15659
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
imp 15658 15664
imp 15665 89
* 636 765
s 15667
= 7 15668
imp 15669 89
all 15670
imp 15671 89
* 1 15668
+ 15673 5
= 798 15674
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 15672 15679
imp 15680 89
* 636 590
s 15682
= 169 15683
imp 15684 89
all 15685
imp 15686 89
* 1 15683
+ 15688 17
= 597 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15687 15694
imp 15695 89
= 7 15683
imp 15697 89
all 15698
imp 15699 89
+ 15688 5
= 597 15701
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 15700 15706
imp 15707 89
imp 15708 104
imp 15696 15709
* 638 597
s 15711
= 169 15712
imp 15713 89
all 15714
imp 15715 89
* 1 15712
+ 15717 17
= 765 15718
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 15716 15723
imp 15724 89
= 7 15712
imp 15726 89
all 15727
imp 15728 89
+ 15717 5
= 765 15730
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15729 15735
imp 15736 89
imp 15737 104
imp 15725 15738
all 15739
* 380 765
s 15741
= 169 15742
imp 15743 89
all 15744
imp 15745 89
* 1 15742
+ 15747 17
= 798 15748
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 15746 15753
imp 15754 89
= 7 15742
imp 15756 89
all 15757
imp 15758 89
+ 15747 5
= 798 15760
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
imp 15759 15765
imp 15766 89
imp 15767 104
imp 15755 15768
all 15769
all 15770
= 1036 540
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
imp 538 15776
imp 15777 89
= 1036 692
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 691 15783
imp 15784 89
imp 15785 104
imp 15778 15786
all 15787
all 15788
all 15789
spec 705 446 2307
spec 15790 127 15791
spec 15771 17 15792
spec 15740 1 15793
spec 15710 5 15794
imp 15681 15708
imp 1732 15796
imp 758 15152
all 15798
spec 15799 17 2307
spec 15797 1 15800
mp 1911 15801 2307
mp 15635 15802 2307
mp 14254 15795 15803
mp 14422 15804 2307
subst 15681 1 5 15805 2307
mp 15666 2307 15806
intro 15807
gen 15808
mp 15637 15654 15809
intro 15810
dne 15811
intro 15812
intro 15813
intro 15814
gen 15815
gen 15816
gen 15817
gen 15818
gen 15819
gen 15820
gen 15821
mp 832 15620 15822
intro 15823
imp 445 365
imp 326 15825
all 15826
+ 2121 1
= 15828 5
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15827 15833
imp 15834 89
imp 15835 89
imp 326 15836
imp 15837 89
imp 15838 89
all 15839
+ 1312 1
= 15841 5
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 368 15846
imp 15847 89
imp 15848 89
imp 326 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
spec 378 113 2307
spec 15854 5 15855
imp 807 277
imp 948 15857
all 15858
all 15859
imp 15860 89
imp 1004 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 774 725
imp 758 15870
all 15871
all 15872
imp 15873 89
all 15874
imp 5530 365
imp 326 15876
all 15877
imp 807 725
imp 948 15879
all 15880
all 15881
imp 15882 89
all 15883
imp 15884 89
imp 3471 15885
imp 15878 15886
imp 326 15887
imp 15151 725
imp 589 15889
all 15890
all 15891
imp 15892 89
all 15893
imp 15894 89
imp 12476 15895
imp 368 15896
imp 326 15897
all 15898
= 1179 599
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
imp 596 15904
imp 15905 89
imp 15906 725
imp 589 15907
all 15908
all 15909
imp 15910 89
all 15911
imp 15912 89
imp 14300 15913
imp 368 15914
imp 326 15915
all 15916
all 15917
spec 738 127 2307
spec 15918 112 15919
spec 15899 17 15920
spec 15888 1 15921
mp 326 15922 2307
mp 15827 15923 2307
= 2317 2121
imp 15925 89
all 15926
imp 15927 89
= 1030 1312
imp 15929 89
all 15930
imp 15931 89
imp 15845 3471
imp 15932 15933
= 2649 17
imp 15935 89
all 15936
imp 15937 89
imp 108 12476
imp 15938 15939
all 15940
spec 125 127 2307
spec 15941 3455 15942
spec 15934 1 15943
= 3455 3455
spec 15926 5 2307
refl 3455
law 15947
mp 15945 15946 15948
intro 15949
mp 15928 15944 15950
mp 15832 15951 2307
mp 2573 15924 15952
imp 15151 277
imp 1116 15954
all 15955
all 15956
imp 15957 89
imp 7650 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
= 637 14706
imp 15967 89
all 15968
imp 15969 89
* 1 14706
+ 15971 127
= 5 15972
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 15970 15977
imp 15978 89
= 127 14808
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 14806 15984
imp 15985 89
= 112 14808
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 14806 15991
imp 15992 89
imp 15986 15993
imp 948 15994
all 15995
all 15996
imp 15997 89
imp 15979 15998
imp 15999 89
imp 16000 89
all 16001
imp 5530 494
imp 326 16003
all 16004
= 8 590
imp 16006 89
all 16007
imp 16008 89
imp 16009 575
imp 326 16010
all 16011
* 848 127
s 16013
= 169 16014
imp 16015 89
all 16016
imp 16017 89
* 1 16014
+ 16019 17
= 5 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 16018 16025
imp 16026 89
= 446 599
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 596 16032
imp 16033 89
imp 16034 613
imp 1116 16035
all 16036
all 16037
imp 16038 89
imp 16027 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 361 16044
imp 16012 16045
imp 571 16046
imp 361 450
imp 326 16048
all 16049
= 5 14415
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 14414 16055
imp 16056 89
= 590 767
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 764 16062
imp 16063 89
= 112 767
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 764 16069
imp 16070 89
imp 16064 16071
imp 589 16072
all 16073
all 16074
imp 16075 89
imp 16057 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 445 16081
imp 16050 16082
imp 441 16083
all 16084
spec 629 1 2307
spec 628 5 16086
spec 16085 112 16087
spec 16047 17 16088
mp 322 16089 2307
mp 16005 16090 2307
= 15841 17
imp 16092 89
all 16093
imp 16094 89
= 113 1312
imp 16096 89
all 16097
imp 16098 89
= 128 3381
imp 16100 89
all 16101
imp 16102 89
+ 3381 1
= 16104 5
imp 16105 89
all 16106
imp 16107 89
imp 16108 710
imp 16103 16109
all 3463
spec 125 17 2307
spec 16111 2121 16112
spec 16110 5 16113
= 4000 2121
spec 16097 446 2307
spec 4095 446 4096
mp 16115 16116 16117
intro 16118
mp 16099 16114 16119
mp 16095 16120 2307
mp 117 16091 16121
= 2246 1470
imp 16123 89
all 16124
imp 16125 89
+ 1475 590
= 17 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 16126 16132
imp 16133 89
imp 15174 277
imp 1465 16135
all 16136
all 16137
imp 16138 89
imp 16134 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
spec 16145 1 2307
imp 807 15993
imp 948 16149
all 16150
all 16151
imp 16152 89
imp 15979 16153
imp 16154 89
spec 15961 17 2307
mp 15979 2307 2307
= 446 15083
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 15081 16162
imp 16163 89
= 127 15083
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 15081 16169
imp 16170 89
imp 16164 16171
imp 5991 16172
= 446 767
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 764 16178
imp 16179 89
imp 16064 16180
imp 1465 16181
all 16182
spec 16183 5 2307
spec 16173 1 16184
mp 948 16185 2307
* 380 798
s 16187
= 7 16188
imp 16189 89
all 16190
imp 16191 89
* 1 16188
+ 16193 5
= 1036 16194
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 16192 16199
imp 16200 89
imp 16201 16164
imp 5991 16202
imp 15174 16064
imp 1465 16204
all 16205
spec 16206 5 2307
spec 16203 1 16207
mp 948 16208 2307
mp 807 16209 2307
mp 15986 16186 16210
intro 16211
intro 16212
gen 16213
gen 16214
mp 16152 16157 16215
intro 16216
mp 16155 16156 16217
intro 16218
mp 15963 16148 16219
intro 16220
intro 16221
mp 15997 2307 2307
intro 16223
intro 16224
mp 15999 2307 16225
intro 16226
dne 16227
mp 15997 16222 16228
intro 16229
intro 16157
intro 16231
mp 15999 2307 16232
intro 16233
dne 16234
mp 15979 16230 16235
intro 16236
mp 16000 16237 2307
mp 16147 2307 16238
intro 16239
gen 16240
mp 16002 16122 16241
intro 16242
dne 16243
mp 15966 2307 16244
intro 16245
gen 16246
mp 15875 15953 16247
intro 16248
dne 16249
intro 16250
mp 15832 2307 2307
intro 16252
intro 16253
mp 15834 2307 16254
intro 16255
dne 16256
mp 15832 16251 16257
intro 16258
mp 15827 2307 2307
intro 16260
intro 16261
mp 15834 2307 16262
intro 16263
dne 16264
mp 15827 16259 16265
intro 16266
mp 15835 2307 2307
intro 16268
intro 16269
mp 15837 2307 16270
intro 16271
dne 16272
mp 15835 16267 16273
intro 16274
mp 326 2307 2307
intro 16276
intro 16277
mp 15837 2307 16278
intro 16279
dne 16280
mp 326 16275 16281
intro 16282
mp 15838 16283 2307
mp 15869 2307 16284
intro 16285
gen 16286
mp 15840 15856 16287
intro 16288
dne 16289
gen 16290
gen 16291
gen 16292
gen 16293
mp 791 15824 16294
intro 16295
= 169 127
imp 16297 89
all 16298
imp 16299 89
imp 774 15993
imp 16300 16301
all 16302
all 16303
imp 16304 89
all 16305
imp 16306 89
imp 361 16307
all 16308
spec 16308 5 2307
spec 92 5 2307
mp 7601 16310 16311
intro 16312
= 169 636
imp 16314 89
all 16315
imp 16316 89
imp 16317 16301
all 16318
all 16319
imp 16320 89
all 16321
imp 16322 89
imp 501 16323
imp 16308 16324
all 16325
imp 262 726
all 16327
all 16328
imp 16329 89
all 16330
imp 16331 89
imp 12243 16332
ind 16308
= 0 270
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 268 16339
imp 16340 89
imp 14815 16341
imp 262 16342
all 16343
all 16344
spec 16330 0 2307
imp 97 12660
imp 12276 16347
spec 12665 0 12666
spec 16348 5 16349
mp 262 16350 2307
spec 97 5 2307
mp 12243 16351 16352
mp 7596 12656 16353
intro 16354
dne 16355
intro 16356
intro 16357
gen 16358
gen 16359
mp 16345 16346 16360
intro 16361
intro 16362
mp 16333 16334 16363
mp 361 2307 2307
= 169 638
imp 16366 89
all 16367
imp 16368 89
imp 807 613
imp 16369 16370
all 16371
all 16372
imp 16373 89
all 16374
imp 16375 89
imp 15090 89
all 16377
imp 774 89
all 16379
imp 16380 89
= 798 270
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 268 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
all 16391
spec 417 446 2307
spec 16392 127 16393
spec 16381 5 16394
imp 15151 16071
imp 852 16396
all 16397
all 16398
imp 16399 89
all 16400
imp 16401 89
* 636 446
s 16403
= 169 16404
imp 16405 89
all 16406
imp 16407 89
* 1 16404
+ 16409 17
= 5 16410
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16408 16415
imp 16416 89
imp 16180 16071
imp 758 16418
all 16419
all 16420
imp 16421 89
imp 16417 16422
imp 16423 89
imp 16424 89
all 16425
= 313 446
imp 16427 89
all 16428
imp 16429 89
= 59 590
imp 16431 89
all 16432
imp 16433 89
imp 5530 16434
imp 326 16435
all 16436
* 638 590
s 16438
= 169 16439
imp 16440 89
all 16441
imp 16442 89
* 1 16439
+ 16444 17
= 5 16445
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 16443 16450
imp 16451 89
= 590 800
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 797 16457
imp 16458 89
= 112 800
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 797 16464
imp 16465 89
imp 16459 16466
imp 948 16467
all 16468
all 16469
imp 16470 89
imp 16452 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 5530 16476
imp 16437 16477
imp 16430 16478
= 313 590
imp 16480 89
all 16481
imp 16482 89
= 59 597
imp 16484 89
all 16485
imp 16486 89
imp 361 16487
imp 326 16488
all 16489
= 5 15659
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 15658 16495
imp 16496 89
= 597 15144
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 15142 16502
imp 16503 89
= 112 15144
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 15142 16509
imp 16510 89
imp 16504 16511
imp 589 16512
all 16513
all 16514
imp 16515 89
imp 16497 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16009 16521
imp 16490 16522
imp 16483 16523
all 16524
= 765 599
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 596 16530
imp 16531 89
imp 16532 613
imp 589 16533
all 16534
all 16535
imp 16536 89
imp 585 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 361 16542
imp 578 16543
imp 571 16544
all 16545
all 16546
spec 629 5 2307
spec 16547 112 16548
spec 16525 17 16549
spec 16479 1 16550
mp 441 16551 2307
imp 5027 16434
imp 326 16553
spec 16554 1 2307
mp 326 16555 2307
imp 2573 108
imp 6314 16557
spec 125 1 2307
spec 124 112 16559
spec 16558 446 16560
mp 445 16561 2307
mp 2584 16562 2307
mp 16009 16556 16563
intro 16564
intro 16565
gen 16566
mp 453 16552 16567
= 2649 127
imp 16569 89
all 16570
imp 16571 89
imp 14300 108
imp 2756 16573
spec 124 590 16559
spec 16574 112 16575
* 636 597
s 16577
= 7 16578
imp 16579 89
all 16580
imp 16581 89
* 1 16578
+ 16583 5
= 765 16584
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 16582 16589
imp 16590 89
= 8 765
imp 16592 89
all 16593
imp 16594 89
imp 16591 16595
= 8 798
imp 16597 89
all 16598
imp 16599 89
imp 807 16600
all 16601
= 8 1036
imp 16603 89
all 16604
imp 16605 89
imp 15647 16606
all 16607
all 16608
spec 634 590 2307
spec 16609 446 16610
spec 16602 17 16611
spec 16596 1 16612
mp 15090 16613 2307
mp 5027 16576 16614
mp 16572 16615 2307
mp 445 16568 16616
imp 15174 16466
imp 13763 16618
all 16619
all 16620
imp 16621 89
all 16622
imp 16623 89
spec 16622 1 2307
= 5 446
imp 16626 89
= 590 15760
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 15759 16632
imp 16633 89
= 127 15760
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 15759 16639
imp 16640 89
imp 16634 16641
imp 4440 16642
= 446 15144
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 15142 16648
imp 16649 89
imp 16504 16650
imp 1116 16651
all 16652
spec 16653 5 2307
spec 16643 1 16654
mp 758 16655 2307
* 380 1036
s 16657
= 7 16658
imp 16659 89
all 16660
imp 16661 89
* 1 16658
+ 16663 5
= 1179 16664
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 16662 16669
imp 16670 89
imp 16671 16634
imp 4440 16672
imp 15198 16504
imp 1116 16674
all 16675
spec 16676 5 2307
spec 16673 1 16677
mp 758 16678 2307
mp 15151 16679 2307
mp 16180 16656 16680
intro 16681
spec 15290 446 15291
spec 15297 446 15298
mp 852 16684 2307
mp 4156 16683 16685
mp 16627 16686 2307
mp 758 16682 16687
mp 16071 2307 16688
intro 16689
* 6 765
s 16691
= 169 16692
imp 16693 89
all 16694
imp 16695 89
* 1 16692
+ 16697 17
= 127 16698
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
imp 16696 16703
imp 16704 89
subst 7215 5 446 2307 7440
* 848 798
s 16707
= 7 16708
imp 16709 89
all 16710
imp 16711 89
* 1 16708
+ 16713 5
= 1036 16714
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 16712 16719
imp 16720 89
* 1022 765
s 16722
= 7 16723
imp 16724 89
all 16725
imp 16726 89
* 1 16723
+ 16728 5
= 127 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16727 16734
imp 16735 89
= 637 16708
imp 16737 89
all 16738
imp 16739 89
+ 16713 127
= 1036 16741
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16740 16746
imp 16747 89
* 1022 1036
s 16749
= 1046 16750
imp 16751 89
all 16752
imp 16753 89
* 1 16750
+ 16755 446
= 1179 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16754 16761
imp 16762 89
= 7 16750
imp 16764 89
all 16765
imp 16766 89
+ 16755 5
= 1179 16768
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
imp 16767 16773
imp 16774 89
imp 16775 12745
imp 16763 16776
* 1222 1179
s 16778
= 169 16779
imp 16780 89
all 16781
imp 16782 89
* 1 16779
+ 16784 17
= 1084 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16783 16790
imp 16791 89
= 7 16779
imp 16793 89
all 16794
imp 16795 89
+ 16784 5
= 1084 16797
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 16796 16802
imp 16803 89
imp 16804 104
imp 16792 16805
all 16806
* 380 1084
s 16808
= 169 16809
imp 16810 89
all 16811
imp 16812 89
* 1 16809
+ 16814 17
= 1047 16815
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16813 16820
imp 16821 89
= 7 16809
imp 16823 89
all 16824
imp 16825 89
+ 16814 5
= 1047 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16826 16832
imp 16833 89
imp 16834 104
imp 16822 16835
all 16836
all 16837
= 1076 540
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 538 16843
imp 16844 89
= 1076 692
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 691 16850
imp 16851 89
imp 16852 104
imp 16845 16853
all 16854
all 16855
all 16856
spec 705 798 2307
spec 16857 765 16858
spec 16838 446 16859
spec 16807 112 16860
spec 16777 1 16861
mp 16748 16862 2307
mp 16721 16863 2307
subst 16736 112 1 16864 2307
intro 16865
* 6 1036
s 16867
= 169 16868
imp 16869 89
all 16870
imp 16871 89
* 1 16868
+ 16873 17
= 1179 16874
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 16872 16879
imp 16880 89
subst 13449 446 5 16706 13510
subst 16881 5 446 16882 2307
mp 16721 16866 16883
subst 16705 446 5 16706 16884
mp 16071 2307 16885
intro 16886
mp 16627 16690 16887
intro 16888
dne 16889
intro 16890
intro 16891
gen 16892
gen 16893
mp 16399 16625 16894
intro 16895
intro 16896
mp 16421 2307 2307
intro 16898
intro 16899
mp 16423 2307 16900
intro 16901
dne 16902
mp 16421 16897 16903
intro 16904
mp 16417 2307 2307
intro 16906
intro 16907
mp 16423 2307 16908
intro 16909
dne 16910
mp 16417 16905 16911
intro 16912
mp 16424 16913 2307
mp 16624 2307 16914
intro 16915
gen 16916
mp 16426 16617 16917
intro 16918
dne 16919
mp 16402 2307 16920
intro 16921
gen 16922
mp 16378 16395 16923
intro 16924
dne 16925
mp 16376 2307 16926
intro 16927
gen 16928
mp 16306 16365 16929
intro 16930
dne 16931
intro 16932
= 25 168
imp 16934 89
all 16935
imp 16936 89
imp 186 108
imp 16937 16938
spec 124 193 16559
spec 16939 17 16940
spec 102 1 2307
mp 102 16941 16942
mp 501 16943 2307
mp 361 16933 16944
intro 16945
intro 16946
gen 16947
mp 16326 16364 16948
mp 16309 16313 16949
intro 16950
intro 16951
intro 16952
gen 16953
gen 16954
gen 16955
gen 16956
mp 739 16296 16957
intro 16958
+ 548 5
= 16960 446
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 691 16965
imp 16966 89
+ 548 17
= 16968 446
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 538 16973
imp 16974 89
= 740 16404
imp 16976 89
all 16977
imp 16978 89
* 16404 1
+ 16980 112
= 16981 590
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16979 16986
imp 16987 89
= 7 16404
imp 16989 89
all 16990
imp 16991 89
+ 16980 5
= 16993 590
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
imp 17000 3101
imp 16988 17001
* 16439 1
+ 17003 17
= 17004 597
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 16443 17009
imp 17010 89
= 7 16439
imp 17012 89
all 17013
imp 17014 89
+ 17003 5
= 17016 597
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17015 17021
imp 17022 89
imp 17023 104
imp 17011 17024
all 17025
= 662 765
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 661 17031
imp 17032 89
= 386 765
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 384 17038
imp 17039 89
imp 17040 104
imp 17033 17041
all 17042
all 17043
spec 681 127 2307
spec 17044 263 17045
spec 17026 5 17046
spec 17002 1 17047
+ 16409 5
= 590 17049
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 16992 17054
imp 17055 89
imp 17056 17000
* 592 1
+ 17058 5
= 17059 597
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 596 17064
imp 17065 89
imp 606 17066
all 17067
= 765 270
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 268 17073
imp 17074 89
= 400 765
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 268 17080
imp 17081 89
imp 17075 17082
all 17083
all 17084
spec 686 127 2307
spec 17085 112 17086
spec 17068 17 17087
spec 17057 5 17088
mp 547 17089 2307
mp 16975 17048 17090
spec 17057 1 17088
mp 699 17092 2307
mp 16967 17091 17093
intro 17094
intro 17095
gen 17096
gen 17097
gen 17098
gen 17099
gen 17100
mp 706 16959 17101
intro 17102
mp 268 2307 2307
intro 17104
intro 17105
mp 276 2307 17106
intro 17107
dne 17108
mp 268 2307 17109
mp 274 2307 2307
intro 17111
intro 17112
mp 276 2307 17113
intro 17114
dne 17115
spec 16970 1 2307
* 506 5
+ 17118 17
= 17119 1
subst 13514 127 270 2307 13652
= 17119 42
= 548 539
spec 66 264 2307
spec 17123 1 17124
refl 400
law 17126
subst 17122 399 269 17125 17127
subst 17120 270 127 17121 17128
mp 401 17117 17129
intro 17130
mp 16972 2307 17131
intro 17132
gen 17133
mp 273 17116 17134
intro 17135
dne 17136
mp 404 17110 17137
intro 17138
intro 17139
gen 17140
gen 17141
gen 17142
gen 17143
mp 687 17103 17144
intro 17145
imp 648 89
all 17147
+ 643 17
= 644 17149
= 5058 4094
imp 17151 12682
spec 13636 17 13637
spec 17152 643 17153
+ 9192 127
= 17155 1
+ 8027 112
+ 9192 112
= 17157 17158
imp 361 3101
imp 121 17160
spec 214 5 2307
spec 17161 1 17162
= 740 638
imp 17164 89
all 17165
imp 17166 89
+ 952 112
= 17168 590
+ 8027 127
= 17170 590
imp 17171 204
imp 17169 17172
imp 6555 17173
+ 1120 127
= 17175 597
+ 10094 446
= 17177 597
imp 17178 204
imp 17176 17179
imp 6644 17180
all 17181
= 2246 1222
imp 17183 89
all 17184
imp 17185 89
+ 1469 446
= 17187 765
+ 9446 17
= 17189 765
imp 17190 204
imp 17188 17191
imp 17186 17192
all 17193
all 17194
+ 1223 112
= 17196 798
* 1222 1
+ 17198 17
= 17199 798
imp 17200 204
imp 17197 17201
imp 7146 17202
all 17203
all 17204
all 17205
= 644 1036
= 647 1036
imp 17208 204
imp 17207 17209
imp 642 17210
all 17211
all 17212
all 17213
all 17214
spec 656 446 2307
spec 17215 127 17216
spec 17206 17 17217
spec 17195 112 17218
spec 17182 1 17219
spec 17174 5 17220
mp 17167 17221 2307
mp 648 17222 2307
mp 645 17223 2307
mp 108 17163 17224
= 17155 590
= 17157 590
imp 17227 361
imp 17226 17228
imp 5583 17229
+ 1120 446
= 17231 597
+ 10094 127
= 17233 597
imp 17234 204
imp 17232 17235
imp 5642 17236
all 17237
+ 1469 590
= 17239 765
imp 17240 17191
imp 7044 17241
all 17242
all 17243
spec 17206 112 17217
spec 17244 17 17245
spec 17238 5 17246
spec 17230 1 17247
mp 642 17248 2307
mp 645 17249 2307
mp 648 17250 2307
mp 204 17225 17251
subst 7215 5 1 17252 7440
subst 5079 1 5 17253 5350
refl 17149
law 17255
subst 17159 5 1 17254 17256
= 1 17168
refl 647
law 17259
subst 17258 647 446 2307 17260
subst 13498 647 17149 17257 17261
subst 17156 446 17149 17262 2307
mp 17150 17154 17263
mp 6805 2307 17264
intro 17265
gen 17266
mp 17148 2307 17267
intro 17268
dne 17269
mp 37 2307 17270
intro 17271
gen 17272
mp 665 2307 17273
intro 17274
dne 17275
intro 17276
mp 673 2307 2307
intro 17278
intro 17279
mp 675 2307 17280
intro 17281
dne 17282
mp 673 17277 17283
intro 17284
mp 384 2307 2307
intro 17286
intro 17287
mp 675 2307 17288
intro 17289
dne 17290
mp 384 17285 17291
intro 17292
mp 676 17293 2307
intro 17294
mp 666 2307 2307
intro 17296
intro 17297
mp 668 2307 17298
intro 17299
dne 17300
mp 666 17295 17301
intro 17302
mp 661 2307 2307
intro 17304
intro 17305
mp 668 2307 17306
intro 17307
dne 17308
mp 661 17303 17309
intro 17310
mp 669 17311 2307
intro 17312
intro 17313
gen 17314
gen 17315
gen 17316
gen 17317
mp 682 17146 17318
intro 17319
s 17155
+ 17321 1
= 17322 17155
imp 17323 89
all 17324
imp 17325 89
spec 181 644 2307
+ 17168 1
= 17328 17155
imp 17329 89
all 17330
imp 17331 89
= 17322 17168
imp 17333 89
all 17334
imp 17335 89
+ 9195 446
s 17337
+ 17338 1
+ 9191 127
= 17339 17340
imp 17341 89
all 17342
imp 17343 89
+ 17340 1
= 17345 5
imp 17346 89
all 17347
imp 17348 89
= 17339 5
imp 17350 89
all 17351
imp 17352 89
imp 17349 17353
imp 17344 17354
* 1022 127
+ 17356 590
s 17357
+ 17358 1
= 17359 17
imp 17360 89
all 17361
imp 17362 89
= 17359 5
imp 17364 89
all 17365
imp 17366 89
imp 108 17367
imp 17363 17368
all 17369
s 644
spec 125 17371 2307
spec 17370 647 17372
spec 17355 644 17373
+ 9192 638
+ 17375 1
= 17376 17168
imp 17377 89
all 17378
imp 17379 89
= 17322 17375
imp 17381 89
all 17382
imp 17383 89
+ 9195 848
= 17339 17385
imp 17386 89
all 17387
imp 17388 89
+ 17385 1
= 17390 5
imp 17391 89
all 17392
imp 17393 89
imp 17394 17353
imp 17389 17395
+ 643 636
spec 17370 17397 17372
spec 17396 647 17398
+ 9192 636
+ 17400 1
= 17401 17375
imp 17402 89
all 17403
imp 17404 89
= 17322 17400
imp 17406 89
all 17407
imp 17408 89
+ 9195 638
= 17339 17410
imp 17411 89
all 17412
imp 17413 89
+ 17410 1
= 17415 5
imp 17416 89
all 17417
imp 17418 89
imp 17419 17353
imp 17414 17420
+ 643 380
spec 17370 17422 17372
spec 17421 17397 17423
= 17371 17422
= 17321 1
imp 17426 17353
spec 110 17371 2307
spec 17427 17422 17428
= 1 17400
addS 643 112
law 17431
refl 17422
law 17433
subst 17430 17422 17371 17432 17434
mp 17425 17429 17435
mp 17409 17424 17436
+ 9192 1
= 17438 9192
imp 17439 89
all 17440
imp 17441 89
+ 9195 1
= 17443 9195
imp 17444 89
all 17445
imp 17446 89
+ 9195 5
= 17415 17448
imp 17449 89
all 17450
imp 17451 89
imp 5525 17452
imp 17447 17453
+ 17356 1
= 17455 17356
imp 17456 89
all 17457
imp 17458 89
+ 17356 17
+ 17460 1
+ 17356 5
= 17461 17462
imp 17463 89
all 17464
imp 17465 89
imp 108 17466
imp 17459 17467
all 17468
+ 15462 1
= 17470 112
imp 17471 89
all 17472
imp 17473 89
+ 15462 17
+ 17475 1
= 17476 135
imp 17477 89
all 17478
imp 17479 89
imp 108 17480
imp 17474 17481
all 17482
all 17483
spec 144 643 2307
spec 17484 643 17485
spec 17469 380 17486
spec 17454 636 17487
spec 92 643 2307
mp 17442 17488 17489
mp 642 17490 2307
mp 17405 17437 17491
mp 17384 17399 17492
+ 952 1
= 17494 17168
imp 17495 89
all 17496
imp 17497 89
= 17376 952
imp 17499 89
all 17500
imp 17501 89
= 17390 9191
imp 17503 89
all 17504
imp 17505 89
+ 9191 1
= 17507 5
imp 17508 89
all 17509
imp 17510 89
imp 17511 17394
imp 17506 17512
+ 17356 1022
+ 17514 1
= 17515 17
imp 17516 89
all 17517
imp 17518 89
= 17515 5
imp 17520 89
all 17521
imp 17522 89
imp 108 17523
imp 17519 17524
all 17525
spec 125 17397 2307
spec 17526 646 17527
spec 17513 647 17528
* 638 168
+ 17530 1
= 17531 952
imp 17532 89
all 17533
imp 17534 89
= 17376 17530
imp 17536 89
all 17537
imp 17538 89
* 848 380
= 17390 17540
imp 17541 89
all 17542
imp 17543 89
+ 17540 1
= 17545 5
imp 17546 89
all 17547
imp 17548 89
imp 17549 17394
imp 17544 17550
* 636 6
spec 17526 17552 17527
spec 17551 646 17553
= 17397 17552
= 17375 1
imp 17556 17394
spec 110 17397 2307
spec 17557 17552 17558
= 1 17530
mulS 636 5
law 17561
refl 17552
law 17563
subst 17560 17552 17397 17562 17564
mp 17555 17559 17565
mp 17539 17554 17566
= 17545 1120
imp 17568 89
all 17569
imp 17570 89
imp 12660 17571
imp 14459 17572
= 1023 1022
imp 17574 89
all 17575
imp 17576 89
+ 8030 1
= 17578 1469
imp 17579 89
all 17580
imp 17581 89
imp 108 17582
imp 17577 17583
all 17584
* 1222 17
+ 17586 1
= 17587 148
imp 17588 89
all 17589
imp 17590 89
imp 108 17591
imp 5955 17592
all 17593
all 17594
spec 157 636 2307
spec 17595 636 17596
spec 17585 6 17597
spec 17573 1 17598
mp 14455 17599 14493
mp 186 17600 2307
mp 17535 17567 17601
mp 17502 17529 17602
= 647 647
spec 17496 17 2307
mp 17604 17605 17260
intro 17606
mp 17498 17603 17607
mp 17380 17493 17608
mp 17336 17374 17609
= 647 644
= 17168 1
imp 17612 17349
spec 110 647 2307
spec 17613 644 17614
= 1 17155
refl 644
law 17617
subst 17616 644 446 2307 17618
subst 17612 446 644 17619 2307
mp 17611 17615 17620
mp 17332 17610 17621
mp 17326 17327 17622
intro 17623
imp 204 89
spec 236 1 2307
spec 235 5 17626
mp 17625 17627 2307
mp 186 17624 17628
intro 17629
dne 17630
intro 17631
intro 17632
intro 17633
gen 17634
gen 17635
gen 17636
gen 17637
gen 17638
gen 17639
mp 657 17320 17640
intro 17641
+ 5 269
= 17643 127
spec 6312 269 2307
* 5 506
+ 17 17646
= 17647 1
= 25 42
spec 15 5 2307
spec 17649 269 17650
subst 17648 270 127 17121 17651
mp 17644 17645 17652
intro 17653
mp 6314 2307 17654
intro 17655
gen 17656
mp 273 17116 17657
intro 17658
dne 17659
intro 17660
gen 17661
gen 17662
gen 17663
gen 17664
mp 635 17642 17665
intro 17666
* 6 446
s 17668
* 17669 1
* 16404 17
s 17671
= 17670 17672
imp 17673 89
all 17674
imp 17675 89
imp 3275 17676
all 17677
imp 17678 89
all 17679
imp 204 450
imp 326 17681
all 17682
* 6 590
s 17684
* 17685 1
* 15077 17
s 17687
= 17686 17688
imp 17689 89
all 17690
imp 17691 89
imp 501 17692
all 17693
imp 17694 89
all 17695
imp 17696 89
imp 17683 17697
imp 441 17698
spec 520 17 2307
spec 17699 5 17700
mp 571 17701 2307
mp 578 17702 2307
+ 16409 112
= 5 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 16979 17709
imp 17710 89
imp 774 16071
imp 758 17712
all 17713
all 17714
imp 17715 89
imp 17711 17716
imp 17717 89
imp 17718 89
all 17719
imp 17720 89
s 17118
* 505 446
+ 17723 17
* 17722 17724
+ 446 17725
= 17726 540
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
imp 538 17731
imp 17732 89
* 16439 112
s 17734
* 16438 597
+ 17736 127
* 17735 17737
+ 597 17738
= 17739 599
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
imp 596 17744
imp 17745 89
imp 606 17746
imp 589 17747
all 17748
all 17749
imp 17750 89
imp 17733 17751
imp 17752 89
s 399
* 263 127
+ 17755 5
* 17754 17756
+ 127 17757
spec 17719 17758 2307
= 25 505
imp 17760 89
all 17761
imp 17762 89
imp 121 15296
spec 175 5 2307
spec 17764 263 17765
= 128 505
imp 17767 89
all 17768
imp 17769 89
imp 2573 121
imp 2211 17771
imp 108 710
imp 2245 17773
all 17774
spec 125 5 2307
spec 17775 112 17776
spec 17772 263 17777
mp 6281 17778 2307
+ 14978 1
= 17780 505
imp 17781 89
all 17782
imp 17783 89
= 128 14978
imp 17785 89
all 17786
imp 17787 89
* 51 446
= 2317 17789
imp 17790 89
all 17791
imp 17792 89
+ 17789 1
= 17794 5
imp 17795 89
all 17796
imp 17797 89
imp 17798 2573
imp 17793 17799
spec 3474 9222 3475
spec 17800 263 17801
= 112 9222
imp 12745 2573
spec 110 112 2307
spec 17804 9222 17805
= 1 14978
spec 56 112 2307
refl 9222
law 17809
subst 17807 9222 112 17808 17810
mp 17803 17806 17811
mp 17788 17802 17812
= 17794 643
imp 17814 89
all 17815
imp 17816 89
imp 2573 17817
imp 14062 17818
= 313 638
imp 17820 89
all 17821
imp 17822 89
+ 9219 1
= 17824 952
imp 17825 89
all 17826
imp 17827 89
imp 108 17828
imp 17823 17829
all 17830
= 17824 148
imp 17832 89
all 17833
imp 17834 89
imp 108 17835
imp 571 17836
all 17837
all 17838
spec 157 51 2307
spec 17839 168 17840
spec 17831 112 17841
spec 17819 112 17842
mp 14058 17843 14071
spec 92 112 2307
mp 7280 17844 17845
mp 17784 17813 17846
mp 17770 17779 17847
mp 17763 17766 17848
mp 538 2307 17849
* 1 17756
+ 17851 127
* 17852 264
+ 17853 5
= 17758 17854
spec 17728 17852 2307
s 548
* 17857 17724
+ 446 17858
* 1 17724
+ 17860 446
* 17861 506
+ 17862 17
= 17859 17863
s 16980
* 16403 590
+ 17866 5
* 17865 17867
+ 590 17868
* 1 17867
+ 17870 590
* 17871 16404
+ 17872 5
= 17869 17873
all 17874
s 17003
* 16438 17
+ 17877 5
* 17876 17878
+ 17 17879
* 1 17878
+ 17881 17
* 17882 16439
+ 17883 5
= 17880 17884
all 17885
all 17886
spec 533 263 2307
spec 17887 127 17888
spec 17875 5 17889
spec 17864 1 17890
mp 17855 17856 17891
intro 17892
mp 17730 17850 17893
intro 17894
mp 17733 2307 17895
= 17058 17738
imp 17897 89
all 17898
imp 17899 89
* 15622 1
= 17901 5
imp 17902 89
all 17903
imp 17904 89
+ 765 5
= 17906 15659
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
imp 15658 17911
imp 17912 89
imp 17905 17913
imp 15666 17914
+ 17866 112
* 17672 17916
= 169 15668
imp 17918 89
all 17919
imp 17920 89
+ 15673 17
= 798 17922
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
imp 17921 17927
imp 17928 89
* 15668 1
= 17930 5
imp 17931 89
all 17932
imp 17933 89
+ 798 5
= 17935 17922
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 17921 17940
imp 17941 89
imp 17934 17942
imp 17929 17943
all 17944
= 169 16188
imp 17946 89
all 17947
imp 17948 89
+ 16193 17
= 1036 17950
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 17949 17955
imp 17956 89
* 16188 1
= 17958 5
imp 17959 89
all 17960
imp 17961 89
+ 1036 5
= 17963 17950
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
imp 17949 17968
imp 17969 89
imp 17962 17970
imp 17957 17971
all 17972
all 17973
= 1179 540
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 538 17979
imp 17980 89
+ 1179 5
= 17982 540
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
imp 538 17987
imp 17988 89
imp 552 17989
imp 17981 17990
all 17991
all 17992
all 17993
spec 566 590 2307
spec 17994 446 17995
spec 17974 5 17996
spec 17945 1 17997
spec 17915 17917 17998
mp 606 17999 2307
= 17058 17735
imp 18001 89
all 18002
imp 18003 89
* 848 597
s 18005
* 18006 127
s 18007
= 17901 18008
imp 18009 89
all 18010
imp 18011 89
* 18008 5
= 17901 18013
imp 18014 89
all 18015
imp 18016 89
imp 18012 18017
= 17930 17
imp 18019 89
all 18020
imp 18021 89
= 17930 69
imp 18023 89
all 18024
imp 18025 89
imp 18022 18026
all 18027
spec 346 17669 2307
spec 18028 17672 18029
spec 18018 17916 18030
* 6 597
s 18032
* 18033 1
= 18034 18008
imp 18035 89
all 18036
imp 18037 89
imp 3971 18038
spec 18039 5 2307
mp 589 18040 2307
mp 18004 18031 18041
mp 17900 18000 18042
intro 18043
intro 18044
gen 18045
gen 18046
mp 17750 17896 18047
intro 18048
mp 17753 17759 18049
intro 18050
mp 17721 2307 18051
intro 18052
gen 18053
mp 17680 17703 18054
intro 18055
dne 18056
intro 18057
intro 18058
intro 18059
gen 18060
gen 18061
gen 18062
gen 18063
mp 630 17667 18064
intro 18065
mp 538 2307 2307
intro 18067
intro 18068
mp 546 2307 18069
intro 18070
dne 18071
mp 538 2307 18072
mp 544 2307 2307
intro 18074
intro 18075
mp 546 2307 18076
intro 18077
dne 18078
+ 590 17
= 18080 17704
imp 18081 89
all 18082
imp 18083 89
= 16980 17
imp 18085 89
all 18086
+ 16444 127
= 1639 18088
imp 18089 89
all 18090
imp 18091 89
* 8 16404
+ 18093 112
= 18080 18094
spec 18090 8 2307
* 18 16439
+ 18097 127
= 4094 18098
* 5 16404
+ 18100 112
subst 13336 590 18101 2307 13445
* 17 16439
+ 18103 127
+ 18104 1
= 18105 18098
* 16439 5
= 1 18107
refl 16980
law 18109
subst 18108 16980 17 2307 18110
subst 4219 17 16980 18111 5056
+ 18104 18107
= 18113 1
* 1 10363
+ 10882 112
+ 10364 18116
+ 5 18117
+ 10915 18118
+ 18115 18119
+ 1 18120
= 1 18098
= 18098 1
+ 10364 10882
+ 5 18124
+ 10915 18125
+ 18115 18126
+ 1 18127
+ 18128 112
+ 10385 9207
+ 17 18130
+ 10917 18131
+ 11648 18132
+ 5 18133
+ 18134 127
= 18135 1
+ 18127 112
+ 1 18137
+ 18133 127
+ 5 18139
= 18140 8
= 18139 1
+ 18126 112
+ 18115 18143
+ 18132 127
+ 11648 18145
+ 11648 1
= 18146 18147
= 18145 1
+ 18125 112
+ 10915 18150
+ 18131 127
+ 10917 18152
+ 10917 1
= 18153 18154
= 18152 1
+ 18124 112
+ 5 18157
+ 18130 127
+ 17 18159
= 18160 25
+ 18130 1
+ 9207 1
+ 10385 18163
= 18162 18164
+ 10522 5
+ 18166 1
+ 10522 8
= 18167 18168
all 18169
spec 23 10364 2307
spec 18170 10882 18171
spec 18165 112 18172
refl 18158
law 18174
subst 18161 18157 18117 18173 18175
+ 18131 1
+ 17 18162
= 18177 18178
+ 112 8
= 159 18180
all 18181
spec 23 5 2307
spec 18182 18124 18183
spec 18179 112 18184
subst 18156 18158 18118 18176 18185
refl 18151
law 18187
subst 18155 18150 18118 18186 18188
+ 18132 1
+ 10917 18177
= 18190 18191
+ 11063 5
+ 18193 1
+ 11063 8
= 18194 18195
all 18196
spec 23 10915 2307
spec 18197 18125 18198
spec 18192 112 18199
subst 18149 18151 18119 18189 18200
refl 18144
law 18202
subst 18148 18143 18119 18201 18203
+ 18133 1
+ 11648 18190
= 18205 18206
+ 11655 5
+ 18208 1
+ 11655 8
= 18209 18210
all 18211
spec 23 18115 2307
spec 18212 18126 18213
spec 18207 112 18214
subst 18142 18144 18120 18204 18215
refl 18138
law 18217
subst 18141 18137 18120 18216 18218
+ 18134 1
+ 5 18205
= 18220 18221
spec 23 1 2307
spec 22 18127 18223
spec 18222 112 18224
subst 18136 18138 18121 18219 18225
= 18098 5058
= 18097 1
+ 10363 446
+ 51 18229
* 13 18230
+ 5 17
+ 10355 590
+ 51 18233
* 18232 18234
= 18235 1
+ 18115 10915
+ 1 18237
+ 18238 18125
+ 11648 10917
+ 5 18240
+ 18241 18131
= 18242 1
+ 18237 18125
+ 1 18244
+ 18240 18131
+ 5 18246
= 18247 8
+ 18240 1
+ 11648 18154
= 18249 18250
spec 18212 10915 18213
spec 18251 18125 18252
refl 18245
law 18254
subst 18248 18244 18127 18253 18255
+ 18241 1
+ 5 18249
= 18257 18258
spec 22 18237 18223
spec 18259 18125 18260
subst 18243 18245 18128 18256 18261
* 1 18230
* 5 18230
+ 18263 18264
* 5 18234
* 17 18234
+ 18266 18267
= 18268 1
+ 18238 18264
+ 18241 18267
= 18271 18257
= 18267 1
* 5 18229
+ 7890 18274
* 17 51
* 17 18233
+ 18276 18277
= 18278 1
+ 5 18274
+ 17 18277
= 18281 25
+ 10355 1
* 17 18283
+ 10385 70
= 18284 18285
spec 11596 10363 11597
spec 18286 446 18287
refl 18280
law 18289
subst 18282 18274 18124 18288 18290
+ 1 18277
= 18278 18292
spec 53 5 2307
refl 18275
law 18295
subst 18293 7890 5 18294 18296
subst 18279 18280 18125 18291 18297
* 17 313
+ 18276 70
= 18299 18300
spec 11596 51 11597
spec 18301 18229 18302
subst 18273 18275 18125 18298 18303
refl 18270
law 18305
subst 18272 18264 18125 18304 18306
+ 1 18267
= 18268 18308
= 18266 1
* 1 18229
+ 52 18311
* 5 18233
+ 7890 18313
= 18314 1
+ 1 18311
+ 5 18313
= 18317 8
* 5 18283
+ 11648 59
= 18319 18320
spec 74 1 2307
spec 73 10363 18322
spec 18321 446 18323
refl 18316
law 18325
subst 18318 18311 18237 18324 18326
+ 1 18313
= 18314 18328
refl 18312
law 18330
subst 18329 52 1 7893 18331
subst 18315 18316 18238 18327 18332
* 5 313
+ 7890 59
= 18334 18335
spec 73 51 18322
spec 18336 18229 18337
subst 18310 18312 18238 18333 18338
refl 18265
law 18340
subst 18309 18263 18238 18339 18341
subst 18269 18270 18239 18307 18342
* 18232 1
+ 59 70
= 18344 18345
spec 80 1 2307
spec 79 5 18347
spec 18346 18230 18348
subst 18236 18265 18239 18343 18349
subst 18236 18239 18128 18262 18350
* 13 16404
* 18232 16439
= 18353 18344
= 16439 1
+ 18229 51
+ 18233 51
= 18357 1
+ 10363 4008
+ 10355 313
+ 51 18283
= 18360 18361
+ 10387 8
+ 10387 1
+ 5 18364
= 18363 18365
all 18366
spec 34 10363 2307
spec 18367 51 18368
spec 18362 446 18369
+ 10363 4020
+ 10355 4022
= 18372 18283
refl 18371
law 18374
subst 18373 4020 4008 4028 18375
+ 18233 1
+ 10355 1030
= 18377 18378
+ 10387 5
+ 18380 1
= 18381 18363
all 18382
spec 23 10363 2307
spec 18383 446 18384
spec 18379 51 18385
subst 18358 18371 18359 18376 18386
subst 18358 18359 18230 18370 18387
s 18229
= 1 18357
+ 18229 0
s 18391
+ 18233 0
s 18393
= 18394 193
add0 18229
law 18396
refl 18392
law 18398
subst 18395 18391 18229 18397 18399
addS 18229 0
law 18401
subst 18358 18392 18389 18400 18402
refl 18356
law 18404
subst 18390 18356 18389 18403 18405
= 16439 193
= 16438 1
+ 51 127
* 18409 446
* 4008 590
= 18411 1
+ 446 10363
spec 4026 10363 4027
+ 17789 10363
* 51 590
+ 18416 10355
+ 1 10355
= 18417 18418
spec 56 446 2307
refl 18415
law 18421
subst 18419 17789 446 18420 18422
= 11603 11605
spec 9297 127 9298
spec 18424 446 18425
subst 18412 18415 18413 18423 18426
subst 18412 18413 18229 18414 18427
= 16438 9262
= 638 1
+ 127 51
spec 12057 51 12058
= 1 4020
= 4020 1
= 8978 193
add0 127
law 18436
refl 3027
law 18438
subst 18435 3026 127 18437 18439
addS 127 0
law 18441
subst 18434 3027 636 18440 18442
refl 18431
law 18444
subst 18433 18431 636 18443 18445
subst 18430 18431 18409 18432 18446
refl 16403
law 18448
subst 18429 636 18409 18447 18449
subst 18408 18410 18229 18428 18450
refl 16404
law 18452
subst 18407 16403 18229 18451 18453
subst 18355 18389 18356 18406 18454
subst 18355 18356 18230 18388 18455
refl 18352
law 18457
subst 18354 16404 18230 18456 18458
= 18097 16444
spec 17649 1 17650
refl 18093
law 18462
subst 18460 8 13 18461 18463
subst 18228 18352 18231 18459 18464
subst 18228 18231 18128 18351 18465
refl 18094
law 18467
subst 18227 18093 18128 18466 18468
subst 18123 18129 18121 18226 18469
subst 18122 18094 18121 18470 18468
+ 18118 18238
+ 9207 127
+ 10385 18473
+ 17 18474
+ 18475 18241
= 18476 1
+ 10915 18117
+ 18115 18478
+ 1 18479
+ 5 18480
+ 10917 18474
+ 11648 18482
+ 5 18483
+ 17 18484
= 18485 1
+ 5 18479
+ 1 18487
+ 17 18483
+ 5 18489
= 18490 8
= 18489 1
+ 5 18478
+ 18115 18493
+ 17 18482
+ 11648 18495
= 18496 18147
+ 17 18154
+ 10917 25
= 18498 18499
+ 5 113
= 18180 18501
all 18502
spec 34 5 2307
spec 18503 10915 18504
spec 18500 18117 18505
refl 18494
law 18507
subst 18497 18493 18119 18506 18508
+ 17 18147
+ 11648 25
= 18510 18511
spec 18503 18115 18504
spec 18512 18478 18513
subst 18492 18494 18120 18509 18514
refl 18488
law 18516
subst 18491 18487 18120 18515 18517
spec 18503 1 18504
spec 32 18479 18519
subst 18486 18488 18121 18518 18520
+ 18117 18238
+ 5 18522
+ 18474 18241
+ 17 18524
= 18525 25
= 18524 1
+ 10915 18116
+ 18115 18528
+ 1 18529
+ 10364 18530
+ 10917 18473
+ 11648 18532
+ 5 18533
+ 10385 18534
= 18535 1
+ 10364 18529
+ 1 18537
+ 10385 18533
+ 5 18539
= 18540 8
= 18539 1
+ 10364 18528
+ 18115 18543
+ 10385 18532
+ 11648 18545
= 18546 18147
+ 10385 18154
+ 10385 1
+ 10917 18549
= 18548 18550
+ 10522 1
+ 5 18552
= 18168 18553
all 18554
spec 34 10364 2307
spec 18555 10915 18556
spec 18551 18116 18557
refl 18544
law 18559
subst 18547 18543 18478 18558 18560
+ 10385 18147
+ 11648 18549
= 18562 18563
spec 18555 18115 18556
spec 18564 18528 18565
subst 18542 18544 18479 18561 18566
refl 18538
law 18568
subst 18541 18537 18479 18567 18569
+ 10385 8
+ 5 18549
= 18571 18572
spec 18555 1 18556
spec 18573 18529 18574
subst 18536 18538 18480 18570 18575
+ 18116 18238
+ 10364 18577
+ 18473 18241
+ 10385 18579
= 18580 18549
= 18579 1
+ 10915 112
+ 18115 18583
+ 1 18584
+ 10882 18585
+ 10917 127
+ 11648 18587
+ 5 18588
+ 9207 18589
= 18590 1
+ 10882 18584
+ 1 18592
+ 9207 18588
+ 5 18594
= 18595 8
= 18594 1
+ 10882 18583
+ 18115 18598
+ 9207 18587
+ 11648 18600
= 18601 18147
+ 9207 18154
+ 10917 18163
= 18603 18604
+ 9327 8
+ 5 9343
= 18606 18607
all 18608
spec 34 10882 2307
spec 18609 10915 18610
spec 18605 112 18611
refl 18599
law 18613
subst 18602 18598 18528 18612 18614
+ 9207 18147
+ 11648 18163
= 18616 18617
spec 18609 18115 18610
spec 18618 18583 18619
subst 18597 18599 18529 18615 18620
refl 18593
law 18622
subst 18596 18592 18529 18621 18623
+ 9207 8
+ 5 18163
= 18625 18626
spec 18609 1 18610
spec 18627 18584 18628
subst 18591 18593 18530 18624 18629
+ 112 18238
+ 10882 18631
+ 127 18241
+ 9207 18633
= 18634 18163
= 18633 1
+ 112 18237
+ 1 18637
+ 127 18240
+ 5 18639
= 18640 8
= 18639 1
+ 112 10915
+ 18115 18643
+ 127 10917
+ 11648 18645
= 18646 18147
spec 5059 10915 5060
refl 18644
law 18649
subst 18647 18643 18583 18648 18650
+ 127 18147
+ 11648 128
= 18652 18653
+ 446 8
+ 5 2317
= 18655 18656
all 18657
spec 34 112 2307
spec 18658 18115 18659
spec 18654 10915 18660
subst 18642 18644 18584 18651 18661
refl 18638
law 18663
subst 18641 18637 18584 18662 18664
spec 18658 1 18659
spec 4015 18237 18666
subst 18636 18638 18585 18665 18667
refl 18632
law 18669
subst 18635 18631 18585 18668 18670
+ 18473 1
+ 9207 128
= 18672 18673
+ 9327 5
+ 18675 1
= 18676 18606
all 18677
spec 23 10882 2307
spec 18678 112 18679
spec 18674 18238 18680
subst 18582 18632 18586 18671 18681
subst 18582 18586 18530 18630 18682
refl 18578
law 18684
subst 18581 18577 18530 18683 18685
+ 18474 1
+ 10385 18672
= 18687 18688
spec 18170 18116 18171
spec 18689 18238 18690
subst 18527 18578 18531 18686 18691
subst 18527 18531 18480 18576 18692
refl 18523
law 18694
subst 18526 18522 18480 18693 18695
+ 18475 1
+ 17 18687
= 18697 18698
spec 18182 18117 18183
spec 18699 18238 18700
subst 18477 18523 18481 18696 18701
subst 18477 18481 18121 18521 18702
+ 18118 16980
+ 18475 18107
= 18705 18697
= 18107 1
* 18230 1
* 18234 5
= 18709 1
* 18229 1
+ 55 18711
* 18233 5
+ 244 18713
= 18714 1
+ 1 18711
+ 5 18713
= 18717 8
= 18713 1
* 10363 1
+ 18720 10924
* 10355 5
+ 18722 10926
= 18723 1
+ 18115 10924
+ 11648 10926
= 18726 18147
refl 18725
law 18728
subst 18727 10924 10915 10930 18729
= 18723 11612
= 18722 1
* 127 10915
* 446 10917
= 18734 1
* 10966 446
* 10882 1
* 5 10924
= 18737 18738
spec 85 127 10921
spec 18739 446 18740
* 10865 446
* 10846 590
= 18743 9262
= 10924 10915
spec 66 127 2307
spec 18745 1 18746
refl 18742
law 18748
subst 18744 10865 10966 18747 18749
= 1 18743
spec 11314 1 11315
spec 10849 446 18752
subst 18751 18742 18733 18753 18749
subst 18735 18742 18736 18750 18754
subst 18735 18736 18115 18741 18755
* 127 10924
* 446 10926
= 18758 10924
refl 18757
law 18760
subst 18759 10924 10915 10930 18761
spec 11822 1 11823
subst 18732 18757 18733 18762 18763
subst 18732 18733 18115 18756 18764
refl 18721
law 18766
subst 18731 18720 18115 18765 18767
subst 18724 18725 18237 18730 18768
* 18233 1
+ 11820 9261
= 18770 18771
* 18380 1
+ 11846 59
= 18773 18774
all 18775
spec 80 10363 2307
spec 18776 446 18777
spec 18772 1 18778
subst 18719 18721 18237 18769 18779
refl 18716
law 18781
subst 18718 18711 18237 18780 18782
+ 1 18713
= 18714 18784
refl 18712
law 18786
subst 18785 55 1 11614 18787
subst 18715 18716 18238 18783 18788
* 18234 1
+ 55 18770
= 18790 18791
spec 9297 18229 9298
spec 18792 1 18793
subst 18710 18712 18238 18789 18794
= 18107 64
subst 18796 16404 18230 18456 18110
subst 18707 18708 18238 18795 18797
refl 18704
law 18799
subst 18706 16980 18238 18798 18800
+ 1 18107
= 18113 18802
= 18104 1
= 18104 5058
= 18103 1
= 18103 70
refl 18100
law 18808
subst 18807 16404 18230 18456 18809
subst 18806 18264 18125 18304 18810
refl 18101
law 18812
subst 18805 18100 18125 18811 18813
subst 18804 18150 18118 18186 18814
+ 18101 16980
refl 18816
law 18817
subst 18803 18101 18118 18815 18818
subst 18114 18704 18472 18801 18819
subst 18114 18472 18121 18703 18820
subst 18114 18121 18094 18471 18821
subst 18106 16980 17 18112 18822
subst 18099 18101 590 18102 18823
mp 18095 18096 18824
intro 18825
mp 18092 2307 18826
intro 18827
gen 18828
mp 18087 2307 18829
intro 18830
dne 18831
mp 18084 2307 18832
intro 18833
gen 18834
mp 543 18079 18835
intro 18836
dne 18837
mp 557 18073 18838
intro 18839
intro 18840
intro 18841
gen 18842
gen 18843
gen 18844
gen 18845
gen 18846
mp 567 18066 18847
intro 18848
+ 13329 17
* 741 18850
+ 112 18851
= 18852 1
* 1 11125
* 112 112
* 17 18855
* 1 18856
+ 17 11125
+ 5 18858
+ 18857 18859
+ 18854 18860
+ 10351 18861
+ 64 18862
* 5 18850
+ 18864 112
* 18865 636
+ 18866 17
= 1 18867
= 18867 1
+ 18857 18858
+ 18854 18870
+ 10351 18871
+ 64 18872
+ 18873 5
* 112 127
* 5 18875
* 127 127
* 112 18877
* 5 18878
+ 112 18875
+ 18879 18880
+ 18876 18881
+ 10398 18882
+ 11062 18883
+ 18884 17
= 18885 1
+ 18872 5
+ 64 18887
+ 18883 17
+ 11062 18889
= 18890 11149
= 18889 1
+ 18871 5
+ 10351 18893
+ 18882 17
+ 10398 18895
= 18896 10427
= 18895 1
+ 18870 5
+ 18854 18899
+ 18881 17
+ 18876 18901
+ 18876 1
= 18902 18903
= 18901 1
+ 18858 5
+ 18857 18906
+ 18880 17
+ 18879 18908
+ 18879 1
= 18909 18910
= 18908 1
+ 5 11125
+ 17 18913
+ 112 25
+ 17 113
= 18915 18916
spec 4016 5 4017
spec 18917 11125 18918
+ 17 11126
+ 18875 17
+ 112 18921
= 18922 113
+ 18875 1
+ 1 18875
= 18924 18925
spec 15 11125 2307
spec 18926 5 18927
refl 18920
law 18929
subst 18923 11126 18913 18928 18930
+ 18880 1
+ 112 18924
= 18932 18933
spec 4037 11125 4038
spec 18934 5 18935
subst 18912 18920 18914 18931 18936
subst 18912 18914 18859 18919 18937
refl 18907
law 18939
subst 18911 18906 18859 18938 18940
+ 18881 1
+ 18879 18932
= 18942 18943
* 446 446
* 127 18945
* 17 18946
+ 18947 5
+ 18948 1
+ 18947 8
= 18949 18950
all 18951
spec 23 18857 2307
spec 18952 18858 18953
spec 18944 5 18954
subst 18905 18907 18860 18941 18955
refl 18900
law 18957
subst 18904 18899 18860 18956 18958
+ 18882 1
+ 18876 18942
= 18960 18961
* 17 10363
+ 18963 5
+ 18964 1
+ 18963 8
= 18965 18966
all 18967
spec 23 18854 2307
spec 18968 18870 18969
spec 18962 5 18970
subst 18898 18900 18861 18959 18971
refl 18894
law 18973
subst 18897 18893 18861 18972 18974
+ 18883 1
+ 10398 18960
= 18976 18977
spec 10803 18871 10804
spec 18978 5 18979
subst 18892 18894 18862 18975 18980
refl 18888
law 18982
subst 18891 18887 18862 18981 18983
+ 18884 1
+ 11062 18976
= 18985 18986
spec 12077 18872 12078
spec 18987 5 18988
subst 18886 18888 18863 18984 18989
= 18867 42
= 18866 1
+ 18854 17
+ 64 18993
* 18994 4071
+ 18876 112
+ 11062 18996
* 18997 18409
= 18998 1
+ 64 10351
+ 19000 18871
+ 11062 10398
+ 19002 1
+ 11062 10427
= 19003 19004
spec 12077 10351 12078
spec 19005 18871 19006
* 64 4071
* 18993 4071
+ 19008 19009
* 11062 18409
* 18996 18409
+ 19011 19012
= 19013 1
+ 19000 19009
+ 19002 19012
= 19016 19003
= 19012 1
+ 18854 18857
+ 19019 18858
+ 18876 18879
+ 19021 1
+ 18876 18910
= 19022 19023
spec 18968 18857 18969
spec 19024 18858 19025
* 18854 4071
* 17 4071
+ 19027 19028
* 18876 18409
* 112 18409
+ 19030 19031
= 19032 1
+ 19019 19028
+ 19021 19031
= 19035 19022
= 19031 1
+ 18276 11125
* 112 51
+ 19039 18875
= 19040 18925
spec 53 17 2307
refl 19038
law 19043
subst 19041 18276 17 19042 19044
* 112 313
+ 19039 335
= 19046 19047
* 127 8
* 127 5
+ 19050 10865
= 19049 19051
all 19052
spec 74 17 2307
spec 19053 51 19054
spec 19048 112 19055
subst 19037 19038 18858 19045 19056
refl 19034
law 19058
subst 19036 19028 18858 19057 19059
+ 1 19031
= 19032 19061
= 19030 1
* 18854 51
* 18854 112
+ 19064 19065
* 18876 51
* 18876 127
+ 19067 19068
= 19069 1
+ 18854 19065
+ 18876 19068
= 19072 18903
= 19068 1
* 11125 112
* 1 19075
* 18875 127
* 5 19077
= 19078 59
* 18875 1
* 112 10865
= 19080 19081
* 19050 1
* 127 59
= 19083 19084
all 19085
spec 86 17 2307
spec 19086 112 19087
spec 19082 112 19088
refl 19076
law 19090
subst 19079 19075 18856 19089 19091
* 18876 1
* 5 19080
= 19093 19094
spec 85 11125 10921
spec 19095 112 19096
subst 19074 19076 18857 19092 19097
refl 19071
law 19099
subst 19073 19065 18857 19098 19100
+ 1 19068
= 19069 19102
spec 53 18854 2307
refl 19066
law 19105
subst 19103 19064 18854 19104 19106
subst 19070 19071 19019 19101 19107
* 18876 313
+ 19067 19093
= 19109 19110
* 18963 8
* 18963 5
* 18963 1
+ 19113 19114
= 19112 19115
all 19116
spec 74 18854 2307
spec 19117 51 19118
spec 19111 112 19119
subst 19063 19066 19019 19108 19120
refl 19029
law 19122
subst 19062 19027 19019 19121 19123
subst 19033 19034 19020 19060 19124
* 18996 1
+ 19093 335
= 19126 19127
* 18964 1
+ 19114 59
= 19129 19130
all 19131
spec 80 18854 2307
spec 19132 17 19133
spec 19128 4071 19134
subst 19018 19029 19020 19125 19135
subst 19018 19020 18871 19026 19136
refl 19015
law 19138
subst 19017 19009 18871 19137 19139
+ 1 19012
= 19013 19141
= 19011 1
* 64 51
+ 19144 11068
* 11062 51
+ 19146 11071
= 19147 1
+ 64 11068
+ 11062 11071
= 19150 11149
refl 19149
law 19152
subst 19151 11068 10351 11117 19153
+ 1 11071
= 19147 19155
spec 53 64 2307
refl 19145
law 19158
subst 19156 19144 64 19157 19159
subst 19148 19149 19000 19154 19160
* 11062 313
+ 19146 11113
= 19162 19163
spec 12037 51 12038
spec 19164 112 19165
subst 19143 19145 19000 19161 19166
refl 19010
law 19168
subst 19142 19008 19000 19167 19169
subst 19014 19015 19001 19140 19170
* 18997 1
+ 11113 19126
= 19172 19173
spec 11131 18993 11132
spec 19174 4071 19175
subst 18999 19010 19001 19171 19176
subst 18999 19001 18873 19007 19177
* 18994 380
* 18997 636
= 19180 19172
= 636 1
spec 5059 51 5060
= 1 18431
= 18431 1
= 3027 193
refl 4103
law 19187
subst 19186 3299 112 3301 19188
addS 112 0
law 19190
subst 19185 4103 380 19189 19191
refl 4098
law 19193
subst 19184 4098 380 19192 19194
subst 19182 4098 4071 19183 19195
refl 19179
law 19197
subst 19181 380 4071 19196 19198
* 1 636
= 18866 19200
= 18865 1
+ 64 18854
+ 19203 17
+ 11062 18876
+ 19205 1
+ 11062 18903
= 19206 19207
spec 12077 18854 12078
spec 19208 17 19209
= 18865 4094
= 18864 1
* 1 18913
* 5 25
+ 11062 59
= 19214 19215
spec 73 5 18322
spec 19216 11125 19217
= 18864 59
= 18850 1
= 18850 42
= 10865 10966
spec 66 112 2307
spec 19222 17 19223
refl 523
law 19225
subst 19221 430 11125 19224 19226
subst 19220 11126 18913 18928 19227
refl 526
law 19229
subst 19219 523 18913 19228 19230
subst 19212 19213 19203 19218 19231
refl 527
law 19233
subst 19211 526 19203 19232 19234
subst 19202 19204 18994 19210 19235
refl 528
law 19237
subst 19201 527 18994 19236 19238
subst 18992 19179 18995 19199 19239
subst 18992 18995 18873 19178 19240
refl 529
law 19242
subst 18991 528 18873 19241 19243
subst 18869 18874 18863 18990 19244
subst 18868 529 18863 19245 19243
+ 18857 18913
+ 18854 19247
+ 10351 19248
+ 64 19249
+ 17 19250
+ 17 18875
+ 18879 19252
+ 18876 19253
+ 10398 19254
+ 11062 19255
+ 112 19256
= 19257 1
+ 17 19249
+ 64 19259
+ 112 19255
+ 11062 19261
= 19262 11149
= 19261 1
+ 17 19248
+ 10351 19265
+ 112 19254
+ 10398 19267
= 19268 10427
= 19267 1
+ 17 19247
+ 18854 19271
+ 112 19253
+ 18876 19273
= 19274 18903
= 19273 1
+ 18857 18914
+ 112 19252
+ 18879 19278
= 19279 18910
refl 19277
law 19281
subst 19280 18914 18859 18919 19282
+ 112 18910
+ 18879 113
= 19284 19285
spec 4016 18857 4017
spec 19286 18913 19287
subst 19276 19277 18860 19283 19288
refl 19272
law 19290
subst 19275 19271 18860 19289 19291
+ 112 18903
+ 18876 113
= 19293 19294
spec 4016 18854 4017
spec 19295 19247 19296
subst 19270 19272 18861 19292 19297
refl 19266
law 19299
subst 19269 19265 18861 19298 19300
+ 112 10427
+ 10398 113
= 19302 19303
spec 4016 10351 4017
spec 19304 19248 19305
subst 19264 19266 18862 19301 19306
refl 19260
law 19308
subst 19263 19259 18862 19307 19309
+ 112 11149
+ 11062 113
= 19311 19312
spec 4016 64 4017
spec 19313 19249 19314
subst 19258 19260 18863 19310 19315
= 18852 113
= 18851 1
+ 1 9317
+ 51 19319
* 19320 18913
+ 5 10361
+ 51 19322
* 19323 19252
= 19324 1
+ 10351 19019
+ 64 19326
+ 18913 19327
+ 10398 19021
+ 11062 19329
+ 19252 19330
= 19331 1
+ 18857 11125
+ 18854 19333
+ 10351 19334
+ 64 19335
+ 5 19336
+ 18879 18875
+ 18876 19338
+ 10398 19339
+ 11062 19340
+ 17 19341
= 19342 1
+ 5 19335
+ 64 19344
+ 17 19340
+ 11062 19346
= 19347 11149
= 19346 1
+ 5 19334
+ 10351 19350
+ 17 19339
+ 10398 19352
= 19353 10427
= 19352 1
+ 5 19333
+ 18854 19356
+ 17 19338
+ 18876 19358
= 19359 18903
+ 17 18910
+ 18879 25
= 19361 19362
spec 18503 18857 18504
spec 19363 11125 19364
refl 19357
law 19366
subst 19360 19356 19247 19365 19367
+ 17 18903
+ 18876 25
= 19369 19370
spec 18503 18854 18504
spec 19371 19333 19372
subst 19355 19357 19248 19368 19373
refl 19351
law 19375
subst 19354 19350 19248 19374 19376
+ 17 10427
+ 10398 25
= 19378 19379
spec 18503 10351 18504
spec 19380 19334 19381
subst 19349 19351 19249 19377 19382
refl 19345
law 19384
subst 19348 19344 19249 19383 19385
+ 17 11149
+ 11062 25
= 19387 19388
spec 18503 64 18504
spec 19389 19335 19390
subst 19343 19345 19250 19386 19391
+ 11125 19327
+ 5 19393
+ 18875 19330
+ 17 19395
= 19396 25
= 19395 1
+ 11125 19326
+ 64 19399
+ 18875 19329
+ 11062 19401
= 19402 11149
= 19401 1
+ 11125 19019
+ 10351 19405
+ 18875 19021
+ 10398 19407
= 19408 10427
= 19407 1
+ 11125 18857
+ 18854 19411
+ 18875 18879
+ 18876 19413
= 19414 18903
spec 18926 18857 18927
refl 19412
law 19417
subst 19415 19411 19333 19416 19418
+ 18875 18903
+ 18876 18924
= 19420 19421
+ 10363 8
+ 10363 1
+ 5 19424
= 19423 19425
all 19426
spec 34 11125 2307
spec 19427 18854 19428
spec 19422 18857 19429
subst 19410 19412 19334 19419 19430
refl 19406
law 19432
subst 19409 19405 19334 19431 19433
+ 18875 10427
+ 10398 18924
= 19435 19436
spec 19427 10351 19428
spec 19437 19019 19438
subst 19404 19406 19335 19434 19439
refl 19400
law 19441
subst 19403 19399 19335 19440 19442
+ 18875 11149
+ 11062 18924
= 19444 19445
spec 19427 64 19428
spec 19446 19326 19447
subst 19398 19400 19336 19443 19448
refl 19394
law 19450
subst 19397 19393 19336 19449 19451
+ 19252 1
+ 17 18924
= 19453 19454
spec 18182 11125 18183
spec 19455 19327 19456
subst 19332 19394 19337 19452 19457
subst 19332 19337 19250 19392 19458
* 51 18913
* 19319 18913
+ 19460 19461
* 51 19252
* 19322 19252
+ 19463 19464
= 19465 1
+ 18913 19461
+ 19252 19464
= 19468 19453
= 19464 1
+ 10351 18857
+ 19203 19471
+ 10398 18879
+ 19205 19473
= 19474 1
+ 18854 19471
+ 64 19476
+ 18876 19473
+ 11062 19478
= 19479 11149
+ 18876 10427
+ 10398 18903
= 19481 19482
+ 18963 1
+ 5 19484
= 18966 19485
all 19486
spec 34 18854 2307
spec 19487 10351 19488
spec 19483 18857 19489
refl 19477
law 19491
subst 19480 19476 19326 19490 19492
spec 19208 19471 19209
subst 19475 19477 19327 19493 19494
* 9317 18913
+ 19213 19496
* 5 19252
* 10361 19252
+ 19498 19499
= 19500 1
+ 19203 19496
+ 19205 19499
= 19503 19206
= 19499 1
* 9317 5
* 9317 11125
+ 19506 19507
* 10361 17
* 10361 18875
+ 19509 19510
= 19511 1
+ 10351 19507
+ 10398 19510
= 19514 10427
= 19510 1
* 112 11125
* 1 19517
* 127 18875
* 5 19519
= 19520 59
= 19519 1
* 430 112
* 13329 127
= 19524 10966
refl 19523
law 19526
subst 19525 430 11125 19224 19527
= 1 19524
* 13329 1
* 127 335
= 19530 19531
spec 10850 17 10851
spec 19532 112 19533
subst 19529 19523 19517 19534 19527
subst 19522 19523 19075 19528 19535
subst 19522 19075 18856 19089 19536
refl 19518
law 19538
subst 19521 19517 18856 19537 19539
* 10361 1
* 5 10865
= 19541 19542
spec 85 112 10921
spec 19543 11125 19544
subst 19516 19518 18857 19540 19545
refl 19513
law 19547
subst 19515 19507 18857 19546 19548
+ 1 19510
= 19511 19550
= 19509 1
* 1 148
* 5 146
= 19554 59
spec 19222 5 19223
refl 19553
law 19557
subst 19555 148 10350 19556 19558
spec 19543 5 19544
subst 19552 19553 10351 19559 19560
refl 19508
law 19562
subst 19551 19506 10351 19561 19563
subst 19512 19513 19471 19549 19564
* 10361 25
+ 19509 19541
= 19566 19567
* 9206 8
* 9206 5
* 9206 1
+ 19570 19571
= 19569 19572
all 19573
spec 74 9317 2307
spec 19574 5 19575
spec 19568 11125 19576
subst 19505 19508 19471 19565 19577
refl 19502
law 19579
subst 19504 19496 19471 19578 19580
+ 1 19499
= 19500 19582
refl 19497
law 19584
subst 19583 19213 19203 19218 19585
subst 19501 19502 19472 19581 19586
* 19322 1
+ 59 19541
= 19588 19589
spec 79 9317 18347
spec 19590 18913 19591
subst 19470 19497 19472 19587 19592
subst 19470 19472 19327 19495 19593
refl 19467
law 19595
subst 19469 19461 19327 19594 19596
+ 1 19464
= 19465 19598
= 19463 1
* 51 11125
+ 244 19601
* 51 18875
+ 9219 19603
= 19604 1
+ 5 19601
+ 17 19603
= 19607 25
spec 56 11125 2307
refl 19606
law 19610
subst 19608 19601 11125 19609 19611
+ 1 19603
= 19604 19613
refl 19602
law 19615
subst 19614 244 5 11220 19616
subst 19605 19606 18913 19612 19617
* 51 25
+ 9219 55
= 19619 19620
spec 11043 5 11044
spec 19621 11125 19622
subst 19600 19602 18913 19618 19623
refl 19462
law 19625
subst 19599 19460 18913 19624 19626
subst 19466 19467 19328 19597 19627
* 19323 1
+ 55 19588
= 19629 19630
spec 9297 19319 9298
spec 19631 18913 19632
subst 19325 19462 19328 19628 19633
subst 19325 19328 19250 19459 19634
* 19320 523
* 19323 18850
= 19637 19629
refl 19636
law 19639
subst 19638 523 18913 19228 19640
* 1 18850
= 18851 19642
= 741 1
+ 19319 51
+ 19322 51
= 19646 1
+ 51 9317
+ 1 19648
+ 5 313
= 19650 8875
spec 34 1 2307
spec 33 51 19652
spec 19651 9317 19653
+ 9317 51
+ 1 19655
+ 10361 51
+ 5 19657
= 19658 8
+ 10361 1
+ 1 10361
= 19660 19661
spec 15 9317 2307
spec 19662 51 19663
refl 19656
law 19665
subst 19659 19655 19648 19664 19666
+ 19322 1
+ 5 19660
= 19668 19669
spec 22 9317 18223
spec 19670 51 19671
subst 19647 19656 19649 19667 19672
subst 19647 19649 19320 19654 19673
s 19319
= 1 19646
+ 19319 0
s 19677
+ 19322 0
s 19679
= 19680 193
add0 19319
law 19682
refl 19678
law 19684
subst 19681 19677 19319 19683 19685
addS 19319 0
law 19687
subst 19647 19678 19675 19686 19688
refl 19645
law 19690
subst 19676 19645 19675 19689 19691
= 741 193
= 643 1
* 4071 1
* 18409 5
= 19696 1
+ 55 335
+ 244 19050
= 19699 1
+ 1 335
+ 5 19050
= 19702 8
spec 19222 1 19223
refl 19701
law 19705
subst 19703 335 9317 19704 19706
+ 1 19050
= 19699 19708
refl 19698
law 19710
subst 19709 55 1 11614 19711
subst 19700 19701 19319 19707 19712
* 18409 1
+ 55 10865
= 19714 19715
spec 9297 112 9298
spec 19716 1 19717
subst 19697 19698 19319 19713 19718
= 643 64
refl 385
law 19721
subst 19720 380 4071 19196 19722
subst 19694 19695 19319 19719 19723
refl 522
law 19725
subst 19693 385 19319 19724 19726
subst 19644 19675 19645 19692 19727
subst 19644 19645 19320 19674 19728
refl 524
law 19730
subst 19643 522 19320 19729 19731
subst 19318 19636 19321 19641 19732
subst 19318 19321 19250 19635 19733
refl 525
law 19735
subst 19317 524 19250 19734 19736
subst 18853 19251 18863 19316 19737
subst 18853 18863 529 19246 19738
gen 19739
gen 19740
gen 19741
gen 19742
mp 534 18849 19743
intro 19744
imp 501 17676
all 19746
imp 19747 89
all 19748
imp 19749 89
imp 204 19750
all 19751
spec 19751 1 2307
spec 92 1 2307
mp 92 19753 19754
intro 19755
imp 384 17676
all 19757
imp 19758 89
all 19759
imp 19760 89
imp 234 19761
imp 19751 19762
all 19763
imp 1544 512
all 19765
imp 19766 89
all 19767
imp 19768 89
imp 97 19769
ind 19751
* 6 112
s 19772
* 19773 1
* 264 0
s 19775
= 19774 19776
imp 19777 89
all 19778
imp 19779 89
imp 1544 19780
all 19781
spec 19767 0 2307
spec 181 1 2307
imp 97 186
imp 262 19785
all 12662
spec 125 193 2307
spec 19787 0 19788
spec 19786 1 19789
mp 1544 19790 2307
mp 97 19791 6220
mp 180 19784 19792
intro 19793
dne 19794
intro 19795
gen 19796
mp 19782 19783 19797
intro 19798
intro 19799
mp 19770 19771 19800
spec 16939 5 16940
mp 102 19802 16942
mp 234 19803 2307
mp 204 2307 19804
* 16439 17
s 19806
= 17686 19807
imp 19808 89
all 19809
imp 19810 89
imp 7454 19811
all 19812
imp 19813 89
all 19814
imp 19815 89
* 462 5
= 19817 17865
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
all 19822
* 592 5
= 19824 17876
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 3275 19831
imp 7280 19832
imp 16437 19833
imp 16430 19834
imp 16009 16487
imp 326 19836
all 19837
* 760 5
s 17901
= 19839 19840
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 234 19847
imp 6314 19848
imp 19838 19849
imp 16483 19850
all 19851
= 313 597
imp 19853 89
all 19854
imp 19855 89
= 59 765
imp 19857 89
all 19858
imp 19859 89
imp 445 19860
imp 326 19861
all 19862
* 793 5
* 15742 1
s 19865
= 19864 19866
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 234 19873
imp 457 19874
imp 19863 19875
imp 19856 19876
all 19877
all 19878
spec 478 112 2307
spec 19879 17 19880
spec 19852 17 19881
spec 19835 5 19882
mp 441 19883 2307
mp 453 19884 2307
spec 92 17 2307
mp 7224 19885 19886
mp 815 19887 2307
= 7 638
imp 19889 89
all 19890
imp 19891 89
* 18006 17
s 19893
= 18034 19894
imp 19895 89
all 19896
imp 19897 89
imp 19892 19898
all 19899
imp 19900 89
all 19901
imp 19902 89
= 7 848
imp 19904 89
all 19905
imp 19906 89
* 16692 1
* 16723 17
s 19909
= 19908 19910
imp 19911 89
all 19912
imp 19913 89
imp 19907 19914
all 19915
imp 19916 89
all 19917
imp 19918 89
* 127 19894
+ 19920 17
* 18006 19921
s 19922
= 18034 19923
imp 19924 89
all 19925
imp 19926 89
imp 19892 19927
all 19928
* 17 17865
+ 19930 1
spec 19917 19931 2307
* 793 1
= 19933 5
imp 19934 89
all 19935
imp 19936 89
s 18107
* 17735 19938
* 112 19938
+ 19940 5
* 16439 19941
s 19942
= 1 19923
* 18006 1
s 19945
* 127 19946
+ 19947 1
* 18006 19948
s 19949
* 18008 19946
= 19950 19951
* 16723 1
s 19953
* 5 19954
+ 19955 1
* 16723 19956
s 19957
* 16723 5
s 19959
* 19960 19954
= 19958 19961
all 19962
spec 489 16439 2307
spec 19963 112 19964
spec 19952 5 19965
refl 19943
law 19967
subst 19944 19943 19939 19966 19968
imp 6512 89
* 18008 19894
= 18034 19971
imp 19972 89
all 19973
imp 19974 89
* 16723 446
s 19976
= 19933 19977
imp 19978 89
all 19979
imp 19980 89
* 19977 5
= 19933 19982
imp 19983 89
all 19984
imp 19985 89
imp 19981 19986
= 17958 17
imp 19988 89
all 19989
imp 19990 89
= 17958 69
imp 19992 89
all 19993
imp 19994 89
imp 19991 19995
all 19996
* 193 590
s 19998
spec 346 19999 2307
spec 19997 17735 20000
spec 19987 19938 20001
= 19908 19977
imp 20003 89
all 20004
imp 20005 89
imp 3971 20006
spec 20007 1 2307
spec 210 1 2307
spec 209 127 20009
spec 349 1 2307
spec 348 127 20011
mp 19892 20012 2307
mp 5530 20010 20013
mp 19970 20014 2307
mp 2901 20008 20015
mp 18038 20002 20016
mp 19975 2307 20017
intro 20018
* 16723 112
s 20020
* 19977 20021
= 19908 20022
imp 20023 89
all 20024
imp 20025 89
subst 5079 1 127 2307 5350
* 848 765
s 20028
* 20029 1
= 20030 5
imp 20031 89
all 20032
imp 20033 89
* 19938 17735
= 1 19971
* 18008 1
* 1 18008
= 20037 20038
spec 66 17735 2307
spec 20039 19938 20040
refl 19939
law 20042
subst 20036 19939 20035 20041 20043
* 15712 1
= 20045 19894
imp 20046 89
all 20047
imp 20048 89
= 20030 20021
imp 20050 89
all 20051
imp 20052 89
* 20021 5
= 20030 20054
imp 20055 89
all 20056
imp 20057 89
imp 20053 20058
* 1022 798
s 20060
* 20061 1
= 20062 17
imp 20063 89
all 20064
imp 20065 89
= 20062 69
imp 20067 89
all 20068
imp 20069 89
imp 20066 20070
all 20071
spec 346 15683 2307
spec 20072 19938 20073
spec 20059 17735 20074
* 15683 17
= 20076 19938
spec 20047 17 2307
mp 20077 20078 2307
intro 20079
mp 20049 20075 20080
subst 20034 20035 19939 20044 20081
subst 20026 127 1 20027 20082
mp 19975 2307 20083
intro 20084
mp 19970 20019 20085
intro 20086
dne 20087
subst 19937 19939 19943 19969 20088
intro 20089
gen 20090
mp 19929 19932 20091
intro 20092
mp 19919 2307 20093
intro 20094
gen 20095
mp 19820 2307 20096
intro 20097
dne 20098
mp 19903 2307 20099
intro 20100
gen 20101
mp 19823 19888 20102
intro 20103
dne 20104
mp 19816 2307 20105
intro 20106
gen 20107
mp 19749 19805 20108
intro 20109
dne 20110
intro 20111
intro 20112
gen 20113
mp 19764 19801 20114
mp 19752 19756 20115
intro 20116
intro 20117
gen 20118
gen 20119
mp 521 19745 20120
intro 20121
s 148
* 17 20123
+ 20124 5
* 112 20125
s 20126
= 20127 1
* 17 17
* 5 20129
* 1 20130
+ 11160 11062
+ 20131 20132
+ 51 20133
s 430
* 20135 20123
= 1 20136
= 20136 1
+ 51 11062
+ 51 11160
* 20139 20140
+ 51 11125
+ 51 10350
* 20142 20143
= 20144 1
+ 20131 11062
+ 20140 20146
* 5 18856
+ 20148 11125
+ 20143 20149
= 20150 1
+ 11160 20146
+ 51 20152
+ 10350 20149
+ 51 20154
= 20155 313
+ 20148 1
+ 10350 20157
+ 10350 1
+ 20148 20159
= 20158 20160
+ 10397 8
+ 10397 1
+ 5 20163
= 20162 20164
all 20165
spec 34 11160 2307
spec 20166 20131 20167
spec 20161 11062 20168
refl 20153
law 20170
subst 20156 20152 20133 20169 20171
+ 20143 1
+ 51 20159
= 20173 20174
spec 8877 11160 8878
spec 20175 20146 20176
subst 20151 20153 20134 20172 20177
* 51 20140
* 11062 20140
+ 20179 20180
* 51 20143
* 11125 20143
+ 20182 20183
= 20184 1
+ 20140 20180
+ 20143 20183
= 20187 20173
= 20183 1
+ 11062 20131
+ 11125 1
+ 1 11125
= 20191 20192
spec 15 11062 2307
spec 20193 20131 20194
* 11062 11160
+ 19146 20196
* 11125 51
* 11125 10350
+ 20198 20199
= 20200 1
+ 11062 20196
+ 11125 20199
= 20203 20191
= 20199 1
* 1 20129
* 5 20206
* 5 18855
* 17 20208
= 20209 1
* 64 20129
spec 11115 20129 11116
* 59 20129
* 69 18855
* 1 18855
= 20214 20215
refl 20213
law 20217
subst 20216 59 64 11163 20218
= 1 20214
spec 84 20129 11168
subst 20220 20213 20207 20221 20218
subst 20210 20213 20211 20219 20222
subst 20210 20211 20131 20212 20223
* 17 11160
* 5 20225
* 112 10350
* 17 20227
= 20228 70
= 20227 1
* 11160 17
* 10350 1
* 5 335
= 20232 20233
spec 85 17 10921
spec 20234 17 20235
* 70 17
* 148 112
= 20238 9317
spec 12776 1 12777
refl 20237
law 20241
subst 20239 70 11160 20240 20242
= 1 20238
spec 19086 1 19087
spec 10889 17 20245
subst 20244 20237 20225 20246 20242
subst 20230 20237 20231 20243 20247
subst 20230 20231 20206 20236 20248
refl 20226
law 20250
subst 20229 20225 20206 20249 20251
spec 12785 11160 12786
subst 20205 20226 20207 20252 20253
subst 20205 20207 20131 20224 20254
refl 20202
law 20256
subst 20204 20196 20131 20255 20257
+ 1 20199
= 20200 20259
spec 53 11062 2307
refl 20197
law 20262
subst 20260 19146 11062 20261 20263
subst 20201 20202 20190 20258 20264
* 11125 313
+ 20198 11128
= 20266 20267
* 18875 8
* 18875 5
+ 20270 19080
= 20269 20271
all 20272
spec 74 11062 2307
spec 20273 51 20274
spec 20268 11160 20275
subst 20189 20197 20190 20265 20276
subst 20189 20190 20146 20195 20277
refl 20186
law 20279
subst 20188 20180 20146 20278 20280
+ 1 20183
= 20184 20282
= 20182 1
* 51 51
* 51 11160
+ 20285 20286
* 51 10350
+ 20285 20288
= 20289 1
+ 51 20286
+ 51 20288
= 20292 313
spec 56 11160 2307
refl 20291
law 20295
subst 20293 20286 11160 20294 20296
+ 1 20288
= 20289 20298
spec 56 51 2307
refl 20287
law 20301
subst 20299 20285 51 20300 20302
subst 20290 20291 20140 20297 20303
* 51 313
+ 20285 55
= 20305 20306
spec 11043 51 11044
spec 20307 11160 20308
subst 20284 20287 20140 20304 20309
refl 20181
law 20311
subst 20283 20179 20140 20310 20312
subst 20185 20186 20147 20281 20313
* 20142 1
+ 55 11128
= 20315 20316
spec 9297 11062 9298
spec 20317 20140 20318
subst 20145 20181 20147 20314 20319
subst 20145 20147 20134 20178 20320
* 20139 480
* 20142 20123
= 20323 20315
= 20123 1
+ 11160 51
+ 1 10350
= 20159 20327
spec 15 11160 2307
spec 20328 51 20329
s 11160
+ 10350 51
= 1 20332
= 20332 1
+ 11160 0
s 20335
+ 10350 0
s 20337
= 20338 193
add0 11160
law 20340
refl 20336
law 20342
subst 20339 20335 11160 20341 20343
addS 11160 0
law 20345
subst 20334 20336 20331 20344 20346
refl 20326
law 20348
subst 20333 20326 20331 20347 20349
= 20123 193
refl 480
law 20352
subst 20351 70 11160 20240 20353
subst 20325 20331 20326 20350 20354
subst 20325 20326 20140 20330 20355
refl 20322
law 20357
subst 20324 480 20140 20356 20358
* 1 20123
= 20136 20360
= 20135 1
+ 11062 51
spec 20193 51 20194
s 11062
+ 11125 51
= 1 20366
= 20366 1
+ 11062 0
s 20369
+ 11125 0
s 20371
= 20372 193
add0 11062
law 20374
refl 20370
law 20376
subst 20373 20369 11062 20375 20377
addS 11062 0
law 20379
subst 20368 20370 20365 20378 20380
refl 20363
law 20382
subst 20367 20363 20365 20381 20383
= 20135 193
refl 485
law 20386
subst 20385 69 11062 12778 20387
subst 20362 20365 20363 20384 20388
subst 20362 20363 20139 20364 20389
refl 486
law 20391
subst 20361 485 20139 20390 20392
subst 20138 20322 20141 20359 20393
subst 20138 20141 20134 20321 20394
subst 20137 486 20134 20395 20392
+ 20133 51
+ 10350 11125
+ 20148 20398
+ 20399 51
= 20400 1
+ 51 20132
+ 20131 20402
+ 20148 313
+ 51 20157
= 20404 20405
* 17 18878
+ 20407 8
+ 20407 1
+ 5 20409
= 20408 20410
all 20411
spec 34 20131 2307
spec 20412 51 20413
spec 20406 20132 20414
+ 20132 51
+ 20131 20416
+ 20398 51
+ 20148 20418
= 20419 20157
= 20418 1
+ 11160 20139
+ 10350 313
= 20423 20174
spec 20166 51 20167
spec 20424 11062 20425
+ 11160 20363
+ 10350 20366
= 20428 20159
refl 20427
law 20430
subst 20429 20363 20139 20364 20431
+ 20398 1
+ 10350 20191
= 20433 20434
+ 10397 5
+ 20436 1
= 20437 20162
all 20438
spec 23 11160 2307
spec 20439 11062 20440
spec 20435 51 20441
subst 20421 20427 20422 20432 20442
subst 20421 20422 20402 20426 20443
refl 20417
law 20445
subst 20420 20416 20402 20444 20446
+ 20399 1
+ 20148 20433
= 20448 20449
+ 20407 5
+ 20451 1
= 20452 20408
all 20453
spec 23 20131 2307
spec 20454 20132 20455
spec 20450 51 20456
subst 20401 20417 20403 20447 20457
subst 20401 20403 20134 20415 20458
s 20133
= 1 20400
+ 20133 0
s 20462
+ 20399 0
s 20464
= 20465 193
add0 20133
law 20467
refl 20463
law 20469
subst 20466 20462 20133 20468 20470
addS 20133 0
law 20472
subst 20401 20463 20460 20471 20473
refl 20397
law 20475
subst 20461 20397 20460 20474 20476
= 20127 193
= 20126 1
* 1 11062
+ 20480 5
+ 1 20481
* 17 20482
* 5 11125
+ 20484 17
+ 5 20485
* 112 20486
= 20487 1
* 17 20481
+ 70 20489
* 112 20485
+ 148 20491
= 20492 1
+ 11160 20489
+ 10350 20491
= 20495 20159
= 20491 1
* 17 20480
+ 20498 69
* 112 20484
+ 20500 430
= 20501 1
+ 20131 69
+ 20148 430
= 20504 20157
refl 20503
law 20506
subst 20505 69 11062 12778 20507
+ 1 430
= 20501 20509
= 20500 1
* 17 11062
* 1 20512
* 5 19517
= 20514 59
= 19517 1
* 11062 17
spec 12785 17 12786
* 69 17
= 19523 9317
refl 20519
law 20521
subst 20520 69 11062 12778 20522
= 1 19523
* 430 1
* 112 70
= 20525 20526
spec 19086 5 19087
spec 20527 17 20528
subst 20524 20519 20512 20529 20522
subst 20516 20519 20517 20523 20530
subst 20516 20517 20130 20518 20531
refl 20513
law 20533
subst 20515 20512 20130 20532 20534
* 11160 11062
spec 20234 11062 20235
* 70 11062
* 148 11125
= 20539 18854
refl 20538
law 20541
subst 20540 70 11160 20240 20542
= 1 20539
spec 10889 11062 20245
subst 20544 20538 20498 20545 20542
subst 20511 20538 20536 20543 20546
subst 20511 20536 20513 20537 20547
subst 20511 20513 20131 20535 20548
refl 20499
law 20550
subst 20510 20498 20131 20549 20551
subst 20502 20503 20146 20508 20552
+ 20484 1
* 112 20554
+ 20500 335
= 20555 20556
spec 19053 20480 19054
spec 20557 5 20558
subst 20497 20499 20146 20553 20559
refl 20494
law 20561
subst 20496 20489 20146 20560 20562
+ 1 20491
= 20492 20564
refl 20490
law 20566
subst 20565 70 11160 20240 20567
subst 20493 20494 20152 20563 20568
spec 19053 1 19054
spec 11595 20481 20570
subst 20488 20490 20152 20569 20571
subst 20488 20152 20133 20169 20572
= 20126 335
= 20125 1
+ 20481 1
+ 20485 5
= 20577 1
+ 20480 13
+ 20484 8
+ 5 20554
= 20580 20581
* 17 18875
+ 20583 8
+ 20583 1
+ 5 20585
= 20584 20586
all 20587
spec 34 20480 2307
spec 20588 1 20589
spec 20582 5 20590
+ 20480 8
+ 20484 18
= 20593 20554
refl 20592
law 20595
subst 20594 8 13 18461 20596
+ 20485 1
+ 20484 25
= 20598 20599
+ 20583 5
+ 20601 1
= 20602 20584
all 20603
spec 23 20480 2307
spec 20604 5 20605
spec 20600 1 20606
subst 20578 20592 20579 20597 20607
subst 20578 20579 20482 20591 20608
= 20125 13
= 20124 1
* 5 20140
* 17 20143
= 20613 1
+ 5 20480
spec 17649 20480 17650
* 5 11160
+ 7890 20617
* 17 10350
+ 18276 20619
= 20620 1
+ 5 20617
+ 17 20619
= 20623 25
= 20619 1
* 64 17
spec 11115 17 11116
* 59 17
* 69 112
= 20629 9317
refl 20628
law 20631
subst 20630 59 64 11163 20632
= 1 20629
spec 84 17 11168
subst 20634 20628 20617 20635 20632
subst 20625 20628 20626 20633 20636
subst 20625 20626 20480 20627 20637
refl 20622
law 20639
subst 20624 20617 20480 20638 20640
+ 1 20619
= 20620 20642
refl 20618
law 20644
subst 20643 7890 5 18294 20645
subst 20621 20622 20615 20641 20646
spec 18301 11160 18302
subst 20614 20618 20615 20647 20648
subst 20614 20615 20481 20616 20649
= 20124 70
refl 481
law 20652
subst 20651 480 20140 20356 20653
subst 20611 20612 20481 20650 20654
refl 482
law 20656
subst 20610 481 20481 20655 20657
subst 20575 20576 20482 20609 20658
refl 483
law 20660
subst 20574 482 20482 20659 20661
subst 20479 20483 20133 20573 20662
refl 484
law 20664
subst 20478 483 20133 20663 20665
subst 20128 20460 20397 20477 20666
subst 20128 20397 20134 20459 20667
subst 20128 20134 486 20396 20668
gen 20669
gen 20670
gen 20671
mp 490 20122 20672
intro 20673
* 15077 5
* 15683 1
s 20676
= 20675 20677
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
= 58 446
imp 20685 89
all 20686
spec 16436 193 2307
spec 317 1 2307
mp 317 20688 20689
imp 710 186
imp 16300 20691
spec 19787 17 19788
spec 20692 112 20693
+ 193 5
= 20695 17
spec 499 5 2307
+ 6 17
= 20698 1
+ 51 13
+ 168 5
= 1 20701
= 20701 1
+ 4069 5
= 20704 1
+ 51 18
= 20706 313
refl 8875
law 20708
subst 20707 8 13 18461 20709
+ 4069 1
+ 51 25
= 20711 20712
spec 8877 5 8878
spec 20713 1 20714
subst 20705 8875 20700 20710 20715
= 20701 13
= 168 1
+ 5 51
spec 17649 51 17650
= 1 4093
= 4093 1
s 7629
= 4102 193
refl 20723
law 20725
subst 20724 7629 5 7885 20726
addS 5 0
law 20728
subst 20722 20723 6 20727 20729
refl 20719
law 20731
subst 20721 20719 6 20730 20732
subst 20718 20719 8873 20720 20733
refl 7
law 20735
subst 20717 6 8873 20734 20736
subst 20703 8874 20700 20716 20737
subst 20702 7 20700 20738 20736
+ 313 5
spec 8877 1 8878
spec 8876 5 20741
= 20698 42
= 6 1
+ 1 51
spec 15 1 2307
spec 14 51 20746
= 1 20719
= 20719 1
+ 1 0
s 20750
= 20723 193
add0 1
law 20753
refl 20751
law 20755
subst 20752 20750 1 20754 20756
addS 1 0
law 20758
subst 20749 20751 193 20757 20759
refl 20745
law 20761
subst 20748 20745 193 20760 20762
subst 20744 20745 313 20747 20763
refl 20695
law 20765
subst 20743 193 313 20764 20766
subst 20699 20740 20700 20742 20767
subst 20699 20700 7 20739 20768
subst 20699 7 17 2307 20769
mp 20696 20697 20770
intro 20771
mp 501 20694 20772
mp 1311 20773 2307
mp 3275 20690 20774
* 16578 5
s 20045
= 20776 20777
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
* 15077 1
* 15076 15076
* 15076 20786
s 20787
= 20785 20788
imp 20789 89
all 20790
= 313 15076
imp 20792 89
all 20793
imp 20794 89
spec 428 458 2307
spec 14068 446 14069
mp 14058 20797 14071
mp 16483 20798 2307
mp 20795 20796 20799
* 638 765
s 20801
* 20802 5
s 20030
= 20803 20804
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
all 20809
imp 20810 89
* 636 17
* 636 16577
* 20812 20813
+ 20814 5
* 16578 20815
= 20816 20777
imp 20817 89
all 20818
imp 20819 89
* 380 15076
* 13600 20821
+ 20822 1
spec 20809 20823 2307
* 15077 20823
* 15683 20822
s 20826
= 20825 20827
spec 20818 20822 2307
= 20816 1
* 15077 20822
+ 20831 20785
* 16578 20814
+ 20833 20776
= 20834 1
+ 20831 20788
* 16577 16577
* 16577 20837
s 20838
+ 20833 20839
= 20840 1
* 591 20822
s 20842
+ 20831 20843
* 15621 20814
s 20845
+ 20833 20846
= 20847 1
+ 15077 591
* 20849 20822
s 20850
+ 16578 15621
* 20852 20814
s 20853
* 1 20814
s 20855
= 20854 20856
= 1 15712
= 15712 1
+ 380 168
* 20860 590
s 20861
+ 636 380
* 20863 597
s 20864
= 20865 1
+ 15076 591
s 20867
= 1 20852
+ 16578 1
+ 16577 1
s 20871
= 20870 20872
spec 11 15076 2307
spec 20873 591 20874
refl 20849
law 20876
subst 20869 20849 20868 20875 20877
= 20865 193
* 20863 1
+ 646 385
= 20880 20881
+ 638 5
* 20883 1
+ 8027 59
= 20884 20885
all 20886
spec 80 380 2307
spec 20887 168 20888
spec 20882 590 20889
refl 20862
law 20891
subst 20879 20861 20867 20890 20892
subst 20866 20868 20849 20878 20893
s 9252
= 15712 20895
s 1628
= 1 20863
addS 380 17
law 20899
refl 20860
law 20901
subst 20898 20860 20897 20900 20902
= 638 193
+ 636 112
= 1 20905
refl 1628
law 20907
subst 20906 1628 127 2307 20908
refl 636
law 20910
subst 20904 127 1628 20909 20911
subst 18430 20897 20860 20903 20912
refl 15683
law 20914
subst 20896 636 20860 20913 20915
subst 20859 20862 20849 20894 20916
subst 20858 15683 20849 20917 20915
refl 20851
law 20919
subst 20857 20849 15683 20918 20920
+ 20831 20842
s 20922
+ 20833 20845
s 20924
= 20925 193
= 1 20853
* 20852 1
* 16578 1
* 15621 1
+ 20929 20930
= 20928 20931
+ 20802 5
* 20933 1
* 20802 1
+ 20935 59
= 20934 20936
all 20937
spec 80 15077 2307
spec 20938 591 20939
spec 20932 20822 20940
refl 20850
law 20942
subst 20927 20850 20922 20941 20943
refl 20923
law 20945
subst 20926 20922 20850 20944 20946
addS 20831 20842
law 20948
subst 20848 20923 20851 20947 20949
subst 20848 20851 20827 20921 20950
+ 20833 193
= 20840 20952
= 1 20845
= 20845 1
* 168 13600
* 590 20821
* 20956 20957
* 597 20813
* 1 20959
= 20960 20838
* 380 20812
= 1 20962
= 20962 1
* 380 278
* 636 14841
= 20966 646
refl 20965
law 20968
subst 20967 278 590 2307 20969
+ 20484 10350
+ 11062 20971
+ 5 20972
= 1 20966
= 20966 1
+ 5 11062
* 4071 20976
* 18409 18858
= 20978 1
+ 20976 20971
+ 18858 1
+ 17 20191
= 20981 20982
spec 18182 11062 18183
spec 20983 20971 20984
* 51 20976
* 112 20976
+ 20986 20987
* 51 18858
* 127 18858
+ 20989 20990
= 20991 1
+ 20976 20987
+ 18858 20990
= 20994 20981
= 20990 1
+ 10350 20484
+ 1 10397
= 20163 20998
spec 15 10350 2307
spec 20999 20484 21000
* 112 11062
+ 148 21002
* 127 11125
+ 146 21004
= 21005 1
+ 10350 21002
+ 10397 21004
= 21008 20163
= 21004 1
* 5 430
* 17 13329
= 21012 70
refl 21011
law 21014
subst 21013 430 11125 19224 21015
* 10350 17
* 10397 1
* 17 10865
= 21018 21019
spec 10890 112 10891
spec 21020 17 21021
* 148 17
* 146 112
= 21024 9317
refl 21023
law 21026
subst 21025 148 10350 19556 21027
= 1 21024
* 146 1
* 127 70
= 21030 21031
spec 10850 5 10851
spec 21032 17 21033
subst 21029 21023 21002 21034 21027
subst 21010 21023 21017 21028 21035
subst 21010 21017 21011 21022 21036
subst 21010 21011 20484 21016 21037
refl 21007
law 21039
subst 21009 21002 20484 21038 21040
+ 1 21004
= 21005 21042
refl 21003
law 21044
subst 21043 148 10350 19556 21045
subst 21006 21007 20997 21041 21046
* 127 25
+ 146 10865
= 21048 21049
* 446 8
+ 10846 10924
= 21051 21052
all 21053
spec 74 112 2307
spec 21054 5 21055
spec 21050 11062 21056
subst 20996 21003 20997 21047 21057
subst 20996 20997 20971 21001 21058
refl 20993
law 21060
subst 20995 20987 20971 21059 21061
+ 1 20990
= 20991 21063
= 20989 1
* 51 11062
+ 244 21066
+ 9219 19601
= 21068 1
+ 5 21066
+ 17 19601
= 21071 25
spec 56 11062 2307
refl 21070
law 21074
subst 21072 21066 11062 21073 21075
+ 1 19601
= 21068 21077
refl 21067
law 21079
subst 21078 244 5 11220 21080
subst 21069 21070 20976 21076 21081
spec 19621 11062 19622
subst 21065 21067 20976 21082 21083
refl 20988
law 21085
subst 21064 20986 20976 21084 21086
subst 20992 20993 20980 21062 21087
spec 19716 20976 19717
subst 20979 20988 20980 21088 21089
subst 20979 20980 20973 20985 21090
* 4071 278
* 18409 14841
= 21093 19714
= 14841 1
* 4069 5
* 4071 17
= 21097 1
+ 244 69
+ 9219 430
= 21100 1
+ 5 69
+ 17 430
= 21103 25
refl 21102
law 21105
subst 21104 69 11062 12778 21106
= 21100 20509
refl 21099
law 21109
subst 21108 244 5 11220 21110
subst 21101 21102 20976 21107 21111
= 19695 19698
spec 9297 17 9298
spec 21113 5 21114
subst 21098 21099 20976 21112 21115
= 14841 11160
refl 278
law 21118
subst 21117 168 4069 4116 21119
subst 21095 21096 20976 21116 21120
refl 21092
law 21122
subst 21094 278 20976 21121 21123
* 1 14841
= 20966 21125
subst 21126 380 4071 19196 20969
subst 20975 21092 20977 21124 21127
subst 20975 20977 20973 21091 21128
subst 20974 20965 20973 21129 20969
+ 5 10350
* 4069 21131
+ 17 10397
* 4071 21133
= 21134 1
+ 11062 20484
+ 21131 21136
+ 11125 20583
+ 21133 21138
= 21139 1
+ 10350 21136
+ 5 21141
+ 10397 21138
+ 17 21143
= 21144 25
= 21143 1
+ 11062 20997
+ 10397 20583
+ 11125 21148
= 21149 20191
refl 21147
law 21151
subst 21150 20997 20971 21001 21152
+ 10397 20191
+ 11125 20163
= 21154 21155
+ 10352 8
+ 10352 1
+ 5 21158
= 21157 21159
all 21160
spec 34 10350 2307
spec 21161 11062 21162
spec 21156 20484 21163
subst 21146 21147 20972 21153 21164
refl 21142
law 21166
subst 21145 21141 20972 21165 21167
+ 21133 1
+ 17 20163
= 21169 21170
spec 18182 10350 18183
spec 21171 21136 21172
subst 21140 21142 20973 21168 21173
* 51 21131
* 17 21131
+ 21175 21176
* 51 21133
* 112 21133
+ 21178 21179
= 21180 1
+ 21131 21176
+ 21133 21179
= 21183 21169
= 21179 1
+ 69 20619
* 112 10397
+ 430 21187
= 21188 1
+ 11062 20619
+ 11125 21187
= 21191 20191
= 21187 1
* 11062 112
spec 12785 112 12786
* 430 127
= 21196 10966
refl 20629
law 21198
subst 21197 69 11062 12778 21199
= 1 21196
spec 20527 112 20528
subst 21201 20629 20619 21202 21199
subst 21193 20629 21194 21200 21203
subst 21193 21194 20484 21195 21204
refl 21190
law 21206
subst 21192 20619 20484 21205 21207
+ 1 21187
= 21188 21209
refl 21186
law 21211
subst 21210 69 11062 12778 21212
subst 21189 21190 21136 21208 21213
* 112 25
+ 430 335
= 21215 21216
spec 19053 5 19054
spec 21217 10350 21218
subst 21185 21186 21136 21214 21219
refl 21182
law 21221
subst 21184 21176 21136 21220 21222
+ 1 21179
= 21180 21224
= 21178 1
+ 244 20288
* 51 10397
+ 9219 21228
= 21229 1
+ 5 20288
+ 17 21228
= 21232 25
spec 56 10350 2307
refl 21231
law 21235
subst 21233 20288 10350 21234 21236
+ 1 21228
= 21229 21238
refl 21227
law 21240
subst 21239 244 5 11220 21241
subst 21230 21231 21131 21237 21242
spec 19621 10350 19622
subst 21226 21227 21131 21243 21244
refl 21177
law 21246
subst 21225 21175 21131 21245 21247
subst 21181 21182 21137 21223 21248
spec 21113 21131 21114
subst 21135 21177 21137 21249 21250
subst 21135 21137 20973 21174 21251
* 4069 13600
* 4071 20812
= 21254 19695
= 20812 1
* 4071 5
* 18409 17
= 21258 1
+ 244 148
+ 9219 146
= 21261 1
+ 5 148
+ 17 146
= 21264 25
refl 21263
law 21266
subst 21265 148 10350 19556 21267
+ 1 146
= 21261 21269
refl 21260
law 21271
subst 21270 244 5 11220 21272
subst 21262 21263 21131 21268 21273
spec 19716 5 19717
subst 21259 21260 21131 21274 21275
= 20812 11160
refl 13600
law 21278
subst 21277 380 4071 19196 21279
subst 21256 21257 21131 21276 21280
refl 21253
law 21282
subst 21255 13600 21131 21281 21283
* 1 20812
= 20962 21285
refl 20956
law 21287
subst 21286 168 4069 4116 21288
subst 20964 21253 21132 21284 21289
subst 20964 21132 20973 21252 21290
subst 20964 20973 20965 21130 21291
subst 20964 20965 15076 20970 21292
subst 20963 20956 15076 21293 21288
* 16577 1
= 21295 20838
= 1 20959
= 20959 1
* 590 380
* 21299 15076
* 597 636
* 21301 16577
* 1 16577
= 21302 21303
spec 9253 380 9254
refl 21300
law 21306
subst 21304 21299 15076 21305 21307
= 1 21302
* 21301 1
* 597 646
= 21310 21311
spec 11334 380 11335
spec 21312 15076 21313
subst 21309 21300 20957 21314 21307
subst 21298 21300 20786 21308 21315
refl 20957
law 21317
subst 21297 20957 20786 21316 21318
refl 20787
law 21320
subst 21296 20786 20957 21319 21321
subst 20961 15076 20956 21294 21322
* 20812 1
* 15621 21324
* 20962 9251
= 21325 21326
* 15667 59
* 643 11445
= 21328 21329
all 21330
* 9192 59
* 952 70
= 21332 21333
all 21334
all 21335
spec 436 168 2307
spec 21336 590 21337
spec 21331 13600 21338
spec 21327 20821 21339
subst 20955 20958 20787 21323 21340
refl 20842
law 21342
subst 20954 20842 20787 21341 21343
refl 20836
law 21345
subst 20953 20787 20842 21344 21346
subst 20841 20844 20827 20951 21347
+ 20833 1
= 20834 21349
refl 20832
law 21351
subst 21350 20785 20788 2307 21352
subst 20835 20836 20827 21348 21353
+ 20814 1
* 16578 21355
+ 20833 20929
= 21356 21357
* 20802 8
+ 20803 20935
= 21359 21360
all 21361
spec 74 15077 2307
spec 21362 20822 21363
spec 21358 1 21364
subst 20830 20832 20827 21354 21365
mp 20828 20829 21366
intro 21367
mp 20820 20824 21368
intro 21369
mp 20811 2307 21370
intro 21371
gen 21372
mp 20791 20800 21373
intro 21374
dne 21375
mp 20784 2307 21376
intro 21377
gen 21378
mp 20687 20775 21379
intro 21380
dne 21381
mp 20684 2307 21382
intro 21383
gen 21384
mp 233 2307 21385
intro 21386
dne 21387
intro 21388
intro 21389
intro 21390
intro 21391
gen 21392
gen 21393
gen 21394
gen 21395
mp 479 20674 21396
intro 21397
* 13329 69
= 21399 1
* 112 83
* 112 69
* 127 21402
= 21403 1
* 112 11114
* 146 148
= 1 21406
spec 21032 70 21033
refl 432
law 21409
subst 21407 432 21405 21408 21410
= 21403 10865
= 21402 1
* 17 148
= 1 21414
= 21414 1
= 21414 70
refl 11114
law 21418
subst 21417 70 11160 20240 21419
subst 21416 20617 20480 20638 21420
subst 21415 11114 20480 21421 21419
* 17 64
= 21002 1
* 1 69
= 21011 59
refl 21425
law 21427
subst 21426 69 11062 12778 21428
* 11160 5
spec 20234 5 20235
* 70 5
= 21023 11160
refl 21432
law 21434
subst 21433 70 11160 20240 21435
= 1 21023
spec 10889 5 20245
subst 21437 21432 21423 21438 21435
subst 21424 21432 21430 21436 21439
subst 21424 21430 21425 21431 21440
subst 21424 21425 20480 21429 21441
= 21402 335
refl 83
law 21444
subst 21443 59 64 11163 21445
subst 21413 21423 20480 21442 21446
subst 21413 20480 11114 21422 21447
refl 21401
law 21449
subst 21412 83 11114 21448 21450
subst 21404 21405 432 21411 21451
spec 19532 59 19533
subst 21400 21401 432 21452 21453
gen 21454
gen 21455
gen 21456
gen 21457
mp 437 21398 21458
intro 21459
spec 419 1 2307
mp 326 21461 2307
* 17 20129
s 21463
= 979 21464
imp 21465 89
all 21466
imp 21467 89
s 59
* 6 21469
= 21470 423
spec 21466 21469 2307
s 64
* 193 21473
* 1 1
* 1 21475
s 21476
= 21474 21477
subst 7215 5 193 2307 7440
* 6 5
s 21480
* 15309 21481
= 21482 1
+ 21475 21476
+ 21475 21484
+ 21475 21485
+ 1 21486
+ 1 21487
+ 1 21488
+ 51 21489
+ 51 21490
* 193 193
* 193 21492
s 21493
* 6 6
* 6 21495
s 21496
= 1 21497
= 21497 1
+ 21490 51
+ 421 422
+ 421 21501
+ 421 21502
+ 5 21503
+ 5 21504
+ 5 21505
+ 51 21506
+ 21507 51
= 21508 1
+ 21489 51
+ 51 21510
+ 21506 51
+ 51 21512
= 21513 313
= 21512 1
+ 51 21488
+ 1 21516
spec 19651 21488 19653
+ 21488 51
+ 1 21519
+ 21505 51
+ 5 21521
= 21522 8
= 21521 1
+ 51 21487
+ 1 21525
spec 19651 21487 19653
+ 21487 51
+ 1 21528
+ 21504 51
+ 5 21530
= 21531 8
= 21530 1
+ 51 21486
+ 1 21534
spec 19651 21486 19653
+ 21486 51
+ 1 21537
+ 21503 51
+ 5 21539
= 21540 8
= 21539 1
+ 51 21485
+ 21475 21543
+ 421 313
+ 421 1
+ 51 21546
= 21545 21547
+ 20129 8
+ 20129 1
+ 5 21550
= 21549 21551
all 21552
spec 34 21475 2307
spec 21553 51 21554
spec 21548 21485 21555
+ 21485 51
+ 21475 21557
+ 21502 51
+ 421 21559
= 21560 21546
= 21559 1
+ 51 21484
+ 21475 21563
spec 21548 21484 21555
+ 21484 51
+ 21475 21566
+ 21501 51
+ 421 21568
= 21569 21546
= 21568 1
+ 51 21476
+ 21475 21572
spec 21548 21476 21555
+ 21476 51
+ 21475 21575
+ 422 51
+ 421 21577
= 21578 21546
+ 422 1
+ 1 422
= 21580 21581
spec 15 21476 2307
spec 21582 51 21583
refl 21576
law 21585
subst 21579 21575 21572 21584 21586
+ 21501 1
+ 421 21580
= 21588 21589
+ 20129 5
+ 21591 1
= 21592 21549
all 21593
spec 23 21475 2307
spec 21594 21476 21595
spec 21590 51 21596
subst 21571 21576 21573 21587 21597
subst 21571 21573 21563 21574 21598
refl 21567
law 21600
subst 21570 21566 21563 21599 21601
+ 21502 1
+ 421 21588
= 21603 21604
spec 21594 21484 21595
spec 21605 51 21606
subst 21562 21567 21564 21602 21607
subst 21562 21564 21543 21565 21608
refl 21558
law 21610
subst 21561 21557 21543 21609 21611
+ 21503 1
+ 421 21603
= 21613 21614
spec 21594 21485 21595
spec 21615 51 21616
subst 21542 21558 21544 21612 21617
subst 21542 21544 21534 21556 21618
refl 21538
law 21620
subst 21541 21537 21534 21619 21621
+ 21504 1
+ 5 21613
= 21623 21624
spec 22 21486 18223
spec 21625 51 21626
subst 21533 21538 21535 21622 21627
subst 21533 21535 21525 21536 21628
refl 21529
law 21630
subst 21532 21528 21525 21629 21631
+ 21505 1
+ 5 21623
= 21633 21634
spec 22 21487 18223
spec 21635 51 21636
subst 21524 21529 21526 21632 21637
subst 21524 21526 21516 21527 21638
refl 21520
law 21640
subst 21523 21519 21516 21639 21641
+ 21506 1
+ 5 21633
= 21643 21644
spec 22 21488 18223
spec 21645 51 21646
subst 21515 21520 21517 21642 21647
subst 21515 21517 21490 21518 21648
refl 21511
law 21650
subst 21514 21510 21490 21649 21651
+ 21507 1
+ 51 21643
= 21653 21654
spec 8877 21489 8878
spec 21655 51 21656
subst 21509 21511 21491 21652 21657
s 21490
= 1 21508
+ 21490 0
s 21661
+ 21507 0
s 21663
= 21664 193
add0 21490
law 21666
refl 21662
law 21668
subst 21665 21661 21490 21667 21669
addS 21490 0
law 21671
subst 21509 21662 21659 21670 21672
refl 21500
law 21674
subst 21660 21500 21659 21673 21675
= 21497 193
= 21496 1
+ 1 21475
+ 1 21679
+ 51 21680
* 313 21681
+ 5 421
+ 5 21683
+ 51 21684
* 8873 21685
= 21686 1
+ 1 21485
+ 21681 21688
+ 5 21502
+ 21685 21690
= 21691 1
+ 21680 21688
+ 51 21693
+ 21684 21690
+ 51 21695
= 21696 313
= 21695 1
+ 21679 21688
+ 1 21699
+ 21683 21690
+ 5 21701
= 21702 8
= 21701 1
+ 21475 21688
+ 1 21705
+ 421 21690
+ 5 21707
= 21708 8
+ 421 8
+ 5 21546
= 21710 21711
spec 21553 1 21554
spec 21712 21485 21713
refl 21706
law 21715
subst 21709 21705 21487 21714 21716
+ 21683 1
= 21718 21711
spec 22 21475 18223
spec 21719 21688 21720
subst 21704 21706 21488 21717 21721
refl 21700
law 21723
subst 21703 21699 21488 21722 21724
+ 21684 1
+ 5 21718
= 21726 21727
spec 22 21679 18223
spec 21728 21688 21729
subst 21698 21700 21489 21725 21730
refl 21694
law 21732
subst 21697 21693 21489 21731 21733
+ 21685 1
+ 51 21726
= 21735 21736
spec 8877 21680 8878
spec 21737 21688 21738
subst 21692 21694 21490 21734 21739
* 51 21681
* 1 21681
+ 21741 21742
* 51 21685
* 5 21685
+ 21744 21745
= 21746 1
+ 21681 21742
+ 21685 21745
= 21749 21735
= 21745 1
* 1 21680
+ 52 21752
* 5 21684
+ 7890 21754
= 21755 1
+ 1 21752
+ 5 21754
= 21758 8
= 21754 1
* 1 21679
+ 21475 21761
* 5 21683
+ 421 21763
= 21764 21546
* 5 8
+ 421 59
= 21766 21767
spec 73 1 18322
spec 21768 21475 21769
refl 21762
law 21771
subst 21765 21761 21484 21770 21772
spec 21768 21679 21769
subst 21760 21762 21485 21773 21774
refl 21757
law 21776
subst 21759 21752 21485 21775 21777
+ 1 21754
= 21755 21779
refl 21753
law 21781
subst 21780 52 1 7893 21782
subst 21756 21757 21688 21778 21783
spec 18336 21680 18337
subst 21751 21753 21688 21784 21785
refl 21748
law 21787
subst 21750 21742 21688 21786 21788
+ 1 21745
= 21746 21790
= 21744 1
* 51 21680
+ 20285 21793
* 51 21684
+ 20285 21795
= 21796 1
+ 51 21793
+ 51 21795
= 21799 313
= 21795 1
* 51 21679
+ 55 21802
* 51 21683
+ 244 21804
= 21805 1
+ 1 21802
+ 5 21804
= 21808 8
= 21804 1
* 51 21475
+ 55 21811
* 51 421
+ 244 21813
= 21814 1
+ 1 21811
+ 5 21813
= 21817 8
spec 56 21475 2307
refl 21816
law 21820
subst 21818 21811 21475 21819 21821
+ 1 21813
= 21814 21823
refl 21812
law 21825
subst 21824 55 1 11614 21826
subst 21815 21816 21679 21822 21827
spec 11043 1 11044
spec 11042 21475 21829
subst 21810 21812 21679 21828 21830
refl 21807
law 21832
subst 21809 21802 21679 21831 21833
+ 1 21804
= 21805 21835
refl 21803
law 21837
subst 21836 55 1 11614 21838
subst 21806 21807 21680 21834 21839
spec 11042 21679 21829
subst 21801 21803 21680 21840 21841
refl 21798
law 21843
subst 21800 21793 21680 21842 21844
+ 1 21795
= 21796 21846
refl 21794
law 21848
subst 21847 20285 51 20300 21849
subst 21797 21798 21681 21845 21850
spec 20307 21680 20308
subst 21792 21794 21681 21851 21852
refl 21743
law 21854
subst 21791 21741 21681 21853 21855
subst 21747 21748 21689 21789 21856
spec 9297 1 9298
spec 9296 21681 21858
subst 21687 21743 21689 21857 21859
subst 21687 21689 21490 21740 21860
* 313 21492
* 8873 21495
= 21863 9294
= 21495 1
* 313 313
* 8873 8873
= 21867 1
+ 313 21679
spec 8876 21679 20741
* 1 313
+ 20305 21871
* 51 8873
* 5 8873
+ 21873 21874
= 21875 1
+ 313 21871
+ 8873 21874
= 21878 8874
= 21874 1
+ 52 21475
+ 7890 421
+ 1 421
= 21882 21883
refl 21881
law 21885
subst 21884 52 1 7893 21886
spec 18336 1 18337
subst 21880 21881 21679 21887 21888
refl 21877
law 21890
subst 21879 21871 21679 21889 21891
+ 1 21874
= 21875 21893
= 21873 1
+ 20285 244
= 21896 1
+ 51 55
+ 51 244
= 21899 313
refl 21898
law 21901
subst 21900 55 1 11614 21902
+ 1 244
= 21896 21904
refl 20306
law 21906
subst 21905 20285 51 20300 21907
subst 21897 21898 313 21903 21908
spec 20307 1 20308
subst 21895 20306 313 21909 21910
refl 21872
law 21912
subst 21894 20305 313 21911 21913
subst 21876 21877 21869 21892 21914
spec 9296 313 21858
subst 21868 21872 21869 21915 21916
subst 21868 21869 21681 21870 21917
* 313 193
* 8873 6
= 21920 9294
refl 21919
law 21922
subst 21921 193 313 20764 21923
* 1 6
= 21495 21925
refl 21492
law 21927
subst 21926 193 313 20764 21928
subst 21865 21919 21866 21924 21929
subst 21865 21866 21681 21918 21930
refl 21862
law 21932
subst 21864 21492 21681 21931 21933
* 1 21495
= 21496 21935
refl 21493
law 21937
subst 21936 193 313 20764 21938
subst 21678 21862 21682 21934 21939
subst 21678 21682 21490 21861 21940
refl 21494
law 21942
subst 21677 21493 21490 21941 21943
subst 21499 21659 21500 21676 21944
subst 21499 21500 21491 21658 21945
subst 21498 21494 21491 21946 21943
+ 51 313
+ 51 21679
* 21948 21949
+ 51 8873
+ 51 21683
* 21951 21952
= 21953 1
+ 1 21688
+ 51 21955
+ 21949 21956
+ 5 21690
+ 51 21958
+ 21952 21959
= 21960 1
+ 21679 21956
+ 51 21962
+ 21683 21959
+ 51 21964
= 21965 313
= 21964 1
+ 21475 21956
+ 1 21968
+ 421 21959
+ 5 21970
= 21971 8
= 21970 1
+ 21475 21955
+ 51 21974
+ 421 21958
+ 51 21976
= 21977 313
= 21976 1
spec 21712 21688 21713
subst 21979 21706 21488 21717 21980
refl 21975
law 21982
subst 21978 21974 21488 21981 21983
spec 21548 21955 21555
subst 21973 21975 21516 21984 21985
refl 21969
law 21987
subst 21972 21968 21516 21986 21988
spec 21719 21956 21720
subst 21967 21969 21517 21989 21990
subst 21967 21517 21490 21518 21991
refl 21963
law 21993
subst 21966 21962 21490 21992 21994
+ 21952 1
+ 51 21718
= 21996 21997
spec 8877 21679 8878
spec 21998 21956 21999
subst 21961 21963 21491 21995 22000
* 51 21949
* 313 21949
+ 22002 22003
* 51 21952
* 8873 21952
+ 22005 22006
= 22007 1
+ 21949 22003
+ 21952 22006
= 22010 21996
= 22006 1
+ 1 21484
+ 21949 22013
+ 5 21501
+ 21952 22015
= 22016 1
+ 21679 22013
+ 51 22018
+ 21683 22015
+ 51 22020
= 22021 313
= 22020 1
+ 21475 22013
+ 1 22024
+ 421 22015
+ 5 22026
= 22027 8
spec 21712 21484 21713
refl 22025
law 22030
subst 22028 22024 21688 22029 22031
spec 21719 22013 21720
subst 22023 22025 21955 22032 22033
refl 22019
law 22035
subst 22022 22018 21955 22034 22036
spec 21998 22013 21999
subst 22017 22019 21956 22037 22038
* 1 21949
+ 22002 22040
* 5 21952
+ 22005 22042
= 22043 1
+ 21949 22040
+ 21952 22042
= 22046 21996
= 22042 1
+ 52 21761
+ 7890 21763
= 22050 1
+ 1 21761
+ 5 21763
= 22053 8
refl 22052
law 22055
subst 22054 21761 21484 21770 22056
+ 1 21763
= 22050 22058
refl 22049
law 22060
subst 22059 52 1 7893 22061
subst 22051 22052 22013 22057 22062
spec 18336 21679 18337
subst 22048 22049 22013 22063 22064
refl 22045
law 22066
subst 22047 22040 22013 22065 22067
+ 1 22042
= 22043 22069
= 22005 1
+ 20285 21802
+ 20285 21804
= 22073 1
+ 51 21802
+ 51 21804
= 22076 313
refl 22075
law 22078
subst 22077 21802 21679 21831 22079
= 22073 21835
refl 22072
law 22082
subst 22081 20285 51 20300 22083
subst 22074 22075 21949 22080 22084
spec 20307 21679 20308
subst 22071 22072 21949 22085 22086
refl 22041
law 22088
subst 22070 22002 21949 22087 22089
subst 22044 22045 22014 22068 22090
spec 9296 21949 21858
subst 22012 22041 22014 22091 22092
subst 22012 22014 21956 22039 22093
refl 22009
law 22095
subst 22011 22003 21956 22094 22096
+ 1 22006
= 22007 22098
refl 22004
law 22100
subst 22099 22002 21949 22087 22101
subst 22008 22009 21957 22097 22102
* 21951 1
+ 55 9294
= 22104 22105
spec 9297 313 9298
spec 22106 21949 22107
subst 21954 22004 21957 22103 22108
subst 21954 21957 21491 22001 22109
* 193 1
s 22111
* 21948 22112
* 21951 21481
= 22114 22104
= 21481 1
+ 21679 51
+ 21683 51
= 22118 1
+ 51 21475
+ 1 22120
spec 19651 21475 19653
+ 21475 51
+ 1 22123
+ 421 51
+ 5 22125
= 22126 8
= 21546 21883
spec 15 21475 2307
spec 22128 51 22129
refl 22124
law 22131
subst 22127 22123 22120 22130 22132
spec 21719 51 21720
subst 22119 22124 22121 22133 22134
subst 22119 22121 21949 22122 22135
s 21679
= 1 22118
+ 21679 0
s 22139
+ 21683 0
s 22141
= 22142 193
add0 21679
law 22144
refl 22140
law 22146
subst 22143 22139 21679 22145 22147
addS 21679 0
law 22149
subst 22119 22140 22137 22148 22150
refl 22117
law 22152
subst 22138 22117 22137 22151 22153
= 21481 193
= 21480 1
* 313 1
* 8873 5
= 22158 1
+ 55 21475
+ 244 421
= 22161 21883
refl 22160
law 22163
subst 22162 55 1 11614 22164
spec 9296 1 21858
subst 22159 22160 21679 22165 22166
= 21480 64
refl 22111
law 22169
subst 22168 193 313 20764 22170
subst 22156 22157 21679 22167 22171
refl 22112
law 22173
subst 22155 22111 21679 22172 22174
subst 22116 22137 22117 22154 22175
subst 22116 22117 21949 22136 22176
refl 22113
law 22178
subst 22115 22112 21949 22177 22179
* 1 21481
= 21482 22181
s 193
= 15309 1
+ 313 51
+ 8873 51
= 22186 1
+ 51 20745
+ 51 20719
= 22189 313
refl 22188
law 22191
subst 22190 20745 313 20747 22192
spec 8876 51 20741
subst 22187 22188 21948 22193 22194
s 313
= 1 22186
+ 313 0
s 22198
+ 8873 0
s 22200
= 22201 193
add0 313
law 22203
refl 22199
law 22205
subst 22202 22198 313 22204 22206
addS 313 0
law 22208
subst 22187 22199 22196 22207 22209
refl 22185
law 22211
subst 22197 22185 22196 22210 22212
= 15309 193
refl 22183
law 22215
subst 22214 193 313 20764 22216
subst 22184 22196 22185 22213 22217
subst 22184 22185 21948 22195 22218
* 22183 22112
refl 22220
law 22221
subst 22182 22183 21948 22219 22222
subst 21483 22113 21950 22180 22223
subst 21483 21950 21491 22110 22224
subst 21483 21491 21494 21947 22225
subst 21478 193 5 21479 22226
mp 21471 21472 22227
intro 22228
mp 21468 2307 22229
intro 22230
gen 22231
mp 196 21462 22232
intro 22233
dne 22234
intro 22235
gen 22236
mp 429 21460 22237
intro 22238
spec 12694 1 12695
mp 326 22240 2307
mp 6214 22241 6256
intro 22242
mp 192 6268 22243
intro 22244
gen 22245
mp 420 22239 22246
intro 22247
imp 407 89
all 22249
= 16960 17
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
imp 691 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
* 193 5
spec 397 22261 2307
spec 22260 17 22262
imp 699 89
all 22264
imp 22265 89
spec 22264 1 2307
imp 16967 699
* 459 1
+ 22269 5
= 22270 590
imp 22271 89
all 22272
imp 22273 89
imp 22274 89
imp 14806 22275
imp 22276 89
imp 22277 14815
all 22278
= 400 597
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 268 22284
imp 22285 89
= 597 270
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
imp 268 22291
imp 22292 89
imp 22286 22293
all 22294
all 22295
spec 411 112 2307
spec 22296 17 22297
spec 22279 5 22298
spec 22268 1 22299
mp 407 22300 2307
mp 277 22267 22301
intro 22302
mp 22266 2307 22303
intro 22304
gen 22305
mp 22250 22263 22306
intro 22307
dne 22308
gen 22309
gen 22310
gen 22311
mp 418 22248 22312
intro 22313
mp 406 2307 17106
intro 22315
dne 22316
mp 268 2307 22317
mp 404 2307 2307
intro 22319
intro 22320
mp 406 2307 22321
intro 22322
dne 22323
spec 542 1 2307
= 1 17119
subst 22326 400 127 2307 17127
subst 13563 400 270 17128 22327
mp 271 22325 22328
intro 22329
mp 544 2307 22330
intro 22331
gen 22332
mp 403 22324 22333
intro 22334
dne 22335
mp 274 22318 22336
intro 22337
intro 22338
gen 22339
gen 22340
gen 22341
gen 22342
mp 412 22314 22343
intro 22344
= 386 168
imp 22346 89
all 22347
imp 22348 89
imp 22349 89
imp 384 22350
imp 22351 89
imp 22352 89
all 22353
imp 22354 89
imp 396 22355
all 22356
= 7 168
imp 22358 89
all 22359
imp 22360 89
+ 979 5
= 22362 0
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
imp 22361 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
ind 396
+ 58 0
= 22374 0
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
imp 317 22379
imp 22380 89
spec 22370 0 2307
mp 317 2307 20689
* 193 0
+ 22384 0
= 22385 0
spec 22376 0 2307
* 6 0
+ 22388 0
= 22389 1
mul0 193
law 22391
add0 22384
law 22393
subst 22390 22384 0 22392 22394
mp 22386 22387 22395
intro 22396
mp 22378 22383 22397
intro 22398
mp 22381 22382 22399
intro 22400
mp 22372 22373 22401
+ 646 5
= 22403 380
imp 22404 89
all 22405
imp 22406 89
imp 22407 89
imp 7454 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
mp 390 2307 2307
intro 22414
intro 22415
mp 392 2307 22416
intro 22417
dne 22418
+ 8027 5
= 22420 636
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
imp 19892 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
= 6 380
imp 22431 89
= 6701 636
imp 22433 89
all 22434
imp 22435 89
+ 646 168
= 22437 380
imp 22438 89
all 22439
imp 22440 89
imp 22441 89
imp 22436 22442
imp 22443 89
spec 22428 6 2307
imp 20718 89
imp 22446 6761
imp 12660 22447
spec 210 6 2307
spec 22448 380 22449
mp 16317 22450 2307
mp 22432 22451 2307
mp 22436 2307 22452
+ 385 6
= 22454 168
spec 22439 1 2307
+ 643 168
= 22457 1
s 386
s 17149
= 22460 193
refl 22459
law 22462
subst 22461 386 17 2307 22463
addS 385 5
law 22465
subst 22458 22459 168 22464 22466
mp 22455 22456 22467
intro 22468
mp 22441 22453 22469
intro 22470
mp 22444 22445 22471
intro 22472
mp 22430 2307 22473
intro 22474
+ 646 0
= 22476 380
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 14062 22481
imp 22482 89
spec 22428 0 2307
spec 317 112 2307
mp 14062 2307 22485
* 380 193
+ 22487 0
= 22488 168
spec 22478 193 2307
+ 17552 0
= 22491 1
+ 385 380
= 17397 1
+ 64 1
+ 64 168
= 22495 22496
= 1 636
= 1 168
refl 6
law 22500
subst 22499 6 380 2307 22501
refl 380
law 22503
subst 22498 380 6 22502 22504
+ 58 6
refl 22506
law 22507
subst 22497 6 380 22505 22508
subst 22494 22454 168 22467 22509
mulS 380 1
law 22511
add0 22487
law 22513
subst 22492 22487 22493 22512 22514
subst 22492 22493 168 22510 22515
mp 22489 22490 22516
intro 22517
mp 22480 22486 22518
intro 22519
mp 22483 22484 22520
intro 22521
mp 22430 2307 22522
intro 22523
mp 22432 22475 22524
intro 22525
dne 22526
mp 22430 2307 22527
intro 22528
gen 22529
mp 389 22419 22530
intro 22531
dne 22532
intro 22533
mp 392 2307 17288
intro 22535
dne 22536
mp 384 22534 22537
mp 22413 2307 22538
intro 22539
gen 22540
mp 395 2307 22541
intro 22542
dne 22543
intro 22544
gen 22545
mp 22357 22402 22546
gen 22547
mp 398 22345 22548
intro 22549
imp 6766 365
imp 326 22551
all 22552
imp 22553 369
imp 22554 89
imp 22555 89
imp 326 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
imp 377 22561
all 22562
imp 6187 365
imp 326 22564
all 22565
imp 22566 200
imp 22567 89
imp 22568 89
imp 326 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
ind 377
= 59 168
imp 22576 89
all 22577
imp 22578 89
imp 6187 22579
imp 326 22580
all 22581
imp 102 89
imp 22582 22583
imp 22584 89
imp 22585 89
imp 317 22586
imp 22587 89
spec 22572 193 2307
= 313 0
imp 22590 89
all 22591
imp 22592 89
spec 181 0 2307
imp 108 326
imp 322 22595
all 22596
spec 125 51 2307
spec 22597 1 22598
spec 22596 0 22599
mp 326 22600 2307
mp 6187 22601 2307
mp 22593 22594 22602
intro 22603
dne 22604
intro 22605
intro 22606
gen 22607
mp 22582 2307 22608
mp 102 22609 16942
intro 22610
mp 22585 22383 22611
intro 22612
mp 22588 22589 22613
intro 22614
mp 22574 22575 22615
= 8 636
imp 22617 89
all 22618
imp 22619 89
imp 22620 365
imp 326 22621
all 22622
imp 710 89
imp 22623 22624
imp 22625 89
imp 22626 89
imp 326 22627
imp 22628 89
imp 22629 89
all 22630
imp 22631 89
* 5 168
= 313 22633
imp 22634 89
all 22635
imp 22636 89
* 17 380
= 59 22638
imp 22639 89
all 22640
imp 22641 89
imp 6766 22642
imp 326 22643
all 22644
= 113 22633
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
imp 22645 22650
imp 22651 89
imp 22652 89
imp 22637 22653
imp 22654 89
spec 22630 21925 2307
= 313 168
imp 22657 89
all 22658
imp 22659 89
spec 333 1 2307
spec 332 6 22661
mp 326 22662 2307
spec 317 5 2307
mp 22660 22663 22664
mp 22637 2307 22665
imp 22499 89
= 70 112
imp 22668 89
all 22669
imp 22670 89
= 70 148
imp 22672 89
all 22673
imp 22674 89
imp 22671 22675
spec 346 1 2307
spec 345 5 22677
spec 22676 168 22678
imp 445 494
imp 326 22680
spec 22681 1 2307
mp 326 22682 2307
spec 348 17 20011
spec 209 168 20009
mp 6766 22685 2307
mp 22667 22686 2307
mp 384 22684 22687
mp 361 22683 22688
mp 365 22679 22689
mp 22642 2307 22690
intro 22691
= 64 22633
spec 22640 5 2307
= 11160 22638
subst 5079 1 168 2307 5350
* 1 380
= 385 22697
spec 66 168 2307
spec 22698 5 22699
subst 22695 168 1 22696 22700
mp 22693 22694 22701
intro 22702
mp 22642 2307 22703
intro 22704
mp 22667 22692 22705
intro 22706
dne 22707
intro 22708
intro 22709
gen 22710
mp 22645 2307 22711
= 8 22633
imp 22713 89
all 22714
imp 22715 89
spec 16111 1 16112
spec 17774 21925 22717
mp 121 22718 2307
spec 356 1 2307
spec 355 6 22720
mp 22660 22721 22664
mp 22716 22719 22722
mp 22649 22712 22723
intro 22724
mp 22652 22666 22725
intro 22726
mp 22655 22656 22727
intro 22728
intro 22729
mp 121 2307 2307
intro 22731
intro 22732
mp 370 2307 22733
intro 22734
dne 22735
mp 121 22730 22736
intro 22737
mp 368 2307 2307
intro 22739
intro 22740
mp 370 2307 22741
intro 22742
dne 22743
mp 368 22738 22744
intro 22745
mp 371 2307 2307
intro 22747
intro 22748
mp 373 2307 22749
intro 22750
dne 22751
mp 371 22746 22752
intro 22753
mp 373 2307 16278
intro 22755
dne 22756
mp 326 22754 22757
intro 22758
mp 374 22759 2307
mp 22632 2307 22760
intro 22761
gen 22762
mp 376 2307 22763
intro 22764
dne 22765
intro 22766
gen 22767
mp 22563 22616 22768
gen 22769
mp 379 22550 22770
intro 22771
+ 18276 1
= 22773 69
imp 22774 89
all 22775
imp 22776 89
= 25 18276
imp 22778 89
all 22779
imp 22780 89
= 113 19039
imp 22782 89
all 22783
imp 22784 89
+ 19039 1
= 22786 5
imp 22787 89
all 22788
imp 22789 89
imp 22790 121
imp 22785 22791
spec 17775 7890 17776
spec 22792 59 22793
= 5 7890
spec 3102 7890 3103
= 1 18276
refl 7890
law 22798
subst 22797 7890 5 18294 22799
mp 22795 22796 22800
mp 22781 22794 22801
= 22786 148
imp 22803 89
all 22804
imp 22805 89
imp 326 22806
imp 7224 22807
= 147 19050
imp 22809 89
all 22810
imp 22811 89
imp 108 22812
imp 7280 22813
all 22814
= 2317 112
imp 22816 89
all 22817
imp 22818 89
+ 9239 1
= 22820 148
imp 22821 89
all 22822
imp 22823 89
imp 108 22824
imp 22819 22825
all 22826
all 22827
spec 157 5 2307
spec 22828 5 22829
spec 22815 51 22830
spec 22808 1 22831
mp 7601 22832 16311
mp 326 22833 2307
mp 22777 22802 22834
intro 22835
gen 22836
gen 22837
mp 357 22772 22838
intro 22839
+ 4093 1
= 22841 20719
imp 22842 89
all 22843
imp 22844 89
= 4035 18
imp 22846 89
all 22847
imp 22848 89
imp 22849 2245
all 22850
spec 166 5 2307
spec 22851 1 22852
spec 164 51 22853
= 169 20719
imp 22855 89
all 22856
imp 22857 89
= 22841 168
imp 22859 89
all 22860
imp 22861 89
+ 4098 1
= 22863 380
imp 22864 89
all 22865
imp 22866 89
= 22863 5
imp 22868 89
all 22869
imp 22870 89
imp 12660 22871
imp 22867 22872
+ 18431 1
= 22874 17
imp 22875 89
all 22876
imp 22877 89
= 22874 5
imp 22879 89
all 22880
imp 22881 89
imp 108 22882
imp 22878 22883
all 22884
spec 125 20719 2307
spec 22885 6 22886
spec 22873 20745 22887
= 20719 6
imp 20722 22871
spec 110 20719 2307
spec 22890 6 22891
subst 22499 6 8873 20734 22501
subst 20722 8873 6 22893 20720
mp 22889 22892 22894
mp 22862 22888 22895
= 7 20719
imp 22897 89
all 22898
imp 22899 89
= 740 168
imp 22901 89
all 22902
imp 22903 89
imp 186 12660
imp 22904 22905
spec 12665 193 12666
spec 22906 20745 22907
mp 173 22908 2307
= 193 20745
imp 20744 186
spec 110 193 2307
spec 22911 20745 22912
subst 20748 20745 313 20747 20762
subst 20744 313 20745 22914 20764
mp 22910 22913 22915
mp 22900 22909 22916
mp 22858 22896 22917
mp 22845 22854 22918
intro 22919
gen 22920
gen 22921
mp 350 22840 22922
intro 22923
= 10865 430
imp 22925 89
all 22926
imp 22927 89
* 112 64
= 22929 69
spec 22926 64 2307
* 127 11062
= 22932 1
* 335 5
* 19050 17
= 22935 11160
refl 22934
law 22937
subst 22936 335 17 2307 22938
= 1 22935
spec 10850 1 10851
spec 19085 5 22941
subst 22940 22934 22929 22942 22938
subst 22933 22934 69 22939 22943
mp 22930 22931 22944
intro 22945
mp 22928 2307 22946
intro 22947
gen 22948
mp 338 2307 22949
intro 22950
dne 22951
intro 22952
gen 22953
gen 22954
gen 22955
mp 347 22924 22956
intro 22957
+ 20285 1
= 22959 69
imp 22960 89
all 22961
imp 22962 89
= 313 20285
imp 22964 89
all 22965
imp 22966 89
= 22959 5
imp 22968 89
all 22969
imp 22970 89
imp 22971 326
imp 22967 22972
spec 22597 20285 22598
spec 22973 59 22974
= 51 20285
= 51 1
imp 22977 326
spec 110 51 2307
spec 22978 20285 22979
= 1 20285
refl 20285
law 22982
subst 22981 20285 51 20300 22983
mp 22976 22980 22984
mp 22967 22975 22985
= 22959 148
imp 22987 89
all 22988
imp 22989 89
imp 326 22990
imp 571 22991
= 17824 19050
imp 22993 89
all 22994
imp 22995 89
imp 108 22996
imp 441 22997
all 22998
spec 17839 5 17840
spec 22999 51 23000
spec 22992 1 23001
mp 322 23002 2307
mp 326 23003 2307
mp 22963 22986 23004
intro 23005
intro 23006
gen 23007
gen 23008
mp 334 22958 23009
intro 23010
imp 97 317
spec 175 0 2307
spec 23012 1 23013
mp 97 23014 6220
gen 23015
mp 318 23011 23016
intro 23017
= 51 251
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
imp 249 23023
imp 23024 89
= 51 270
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 268 23030
imp 23031 89
= 51 289
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
imp 287 23037
imp 23038 89
imp 23032 23039
imp 262 23040
all 23041
all 23042
imp 23025 89
imp 23043 23044
imp 23045 89
imp 23046 89
imp 23025 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
spec 310 51 2307
s 20285
= 243 23054
imp 23055 89
all 23056
imp 23057 89
* 1 23054
+ 23059 51
= 51 23060
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 23058 23065
imp 23066 89
* 168 51
s 23068
= 7 23069
imp 23070 89
all 23071
imp 23072 89
* 1 23069
+ 23074 5
= 51 23075
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 23073 23080
imp 23081 89
* 281 51
s 23083
= 280 23084
imp 23085 89
all 23086
imp 23087 89
* 1 23084
+ 23089 278
= 51 23090
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 23088 23095
imp 23096 89
imp 23082 23097
imp 262 23098
all 23099
all 23100
imp 23067 89
imp 23101 23102
imp 23103 89
imp 23104 89
imp 23067 23105
imp 23106 89
spec 23050 51 2307
+ 242 0
= 23109 23054
spec 23056 0 2307
= 23109 1
+ 51 51
= 1 23054
= 23054 1
= 1 23113
= 23113 1
+ 51 0
s 23118
= 23119 193
refl 23119
law 23121
subst 23120 23118 51 7462 23122
addS 51 0
law 23124
subst 23117 23119 242 23123 23125
refl 23113
law 23127
subst 23116 23113 242 23126 23128
= 23054 193
refl 23054
law 23131
subst 23130 20285 51 20300 23132
subst 23115 242 23113 23129 23133
subst 23114 23054 23113 23134 23132
+ 23113 0
add0 23113
law 23137
= 23109 20750
refl 23109
law 23140
subst 23139 242 23113 23129 23141
subst 23112 23136 23113 23138 23142
subst 23112 23113 23054 23135 23143
mp 23110 23111 23144
intro 23145
mp 23058 2307 23146
* 0 23054
+ 23148 51
= 51 23149
spec 23062 0 2307
= 1 23149
= 23149 1
+ 0 51
spec 3 51 2307
= 23149 20745
= 23148 1
* 0 23113
spec 49 23113 2307
= 23148 48
refl 23148
law 23161
subst 23160 23054 23113 23134 23162
subst 23157 23158 0 23159 23163
refl 23149
law 23165
subst 23156 23148 0 23164 23166
subst 23153 23154 51 23155 23167
subst 23152 23149 51 23168 23166
mp 23150 23151 23169
intro 23170
mp 23064 23147 23171
intro 23172
mp 23067 2307 23173
mp 23101 2307 16360
mp 23067 23175 23173
intro 23176
mp 23104 23174 23177
intro 23178
mp 23107 23108 23179
intro 23180
mp 23052 23053 23181
intro 23182
mp 312 23018 23183
intro 23184
mp 186 2307 17628
intro 23186
dne 23187
intro 23188
gen 23189
gen 23190
mp 241 23185 23191
intro 23192
imp 5079 89
spec 209 5 20009
imp 369 361
spec 206 5 2307
spec 23196 1 23197
mp 200 23198 2307
mp 204 23195 23199
subst 5079 1 5 2307 5350
mp 104 3104 23201
mp 108 2307 23202
intro 23203
mp 23194 23200 23204
intro 23205
gen 23206
gen 23207
mp 237 23193 23208
intro 23209
imp 117 89
= 221 220
* 112 193
= 220 23213
imp 23214 6807
imp 1311 23215
= 23213 221
= 112 5
imp 23217 23218
imp 2245 23219
all 23220
spec 226 5 2307
spec 23221 17 23222
spec 23216 1 23223
imp 22624 445
spec 206 17 2307
spec 23225 5 23226
mp 23211 23227 2307
mp 457 23224 23228
* 112 6
= 1 23230
refl 220
law 23232
subst 23231 220 221 2307 23233
mp 23212 23229 23234
subst 7215 5 17 23235 7440
mp 37 2307 23236
intro 23237
= 23213 220
imp 23239 6805
imp 132 23240
* 127 193
= 23242 221
= 127 5
imp 23243 23244
imp 3461 23245
all 23246
spec 226 17 2307
spec 23247 5 23248
spec 23241 1 23249
mp 117 23250 2307
mp 222 23251 2307
mp 37 2307 23252
intro 23253
mp 23211 23238 23254
intro 23255
dne 23256
intro 23257
gen 23258
gen 23259
gen 23260
mp 230 23210 23261
intro 23262
= 21925 0
= 127 128
= 1 3026
refl 3299
law 23267
subst 23266 3299 112 3301 23268
subst 23265 0 1 6256 23269
subst 12745 113 17 2307 23270
intro 23271
= 22495 0
= 11149 0
imp 23274 191
spec 218 64 2307
spec 23275 1 23276
+ 11062 5
= 23278 1
= 1 22633
mulS 1 5
law 23281
refl 21925
law 23283
subst 23280 21925 22495 23282 23284
subst 23279 21925 0 2307 23285
mp 23273 23277 23286
mp 191 23272 23287
intro 23288
+ 23230 21925
+ 23230 0
= 23290 23291
+ 1 22633
= 23293 20750
= 22633 0
imp 23294 23295
+ 1 22638
= 23297 13
= 22638 5
imp 23298 23299
all 23300
spec 46 21925 2307
spec 23301 0 23302
spec 23296 23230 23303
* 127 168
+ 23305 22633
= 23306 1
* 113 6
* 3455 168
= 23309 1
* 17 6
* 112 168
= 23312 1
+ 23305 0
= 1 23314
add0 23230
law 23316
refl 23291
law 23318
subst 23315 23291 23230 23317 23319
= 1 23305
refl 23230
law 23322
subst 23321 23230 23311 2307 23323
subst 23313 23230 23291 23320 23324
* 1 168
= 23309 23326
refl 23308
law 23328
subst 23327 113 17 2307 23329
subst 23310 23311 23291 23325 23330
+ 10350 112
+ 64 23332
+ 1 23333
= 1 23309
* 4094 8873
+ 5 127
* 23337 4069
= 23338 1
+ 1 64
+ 23340 23332
+ 20976 1
+ 5 11149
= 23342 23343
spec 22 64 18223
spec 23344 23332 23345
* 1 8873
* 112 8873
+ 23347 23348
* 5 4069
* 127 4069
+ 23350 23351
= 23352 1
+ 23340 23348
+ 20976 23351
= 23355 23342
= 23351 1
+ 112 10350
spec 5059 10350 5060
+ 19039 148
* 127 51
+ 23361 146
= 23362 1
+ 112 148
+ 127 146
= 23365 128
refl 23364
law 23367
subst 23366 148 10350 19556 23368
= 23362 21269
spec 53 112 2307
refl 23360
law 23372
subst 23370 19039 112 23371 23373
subst 23363 23364 23358 23369 23374
* 127 313
+ 23361 10865
= 23376 23377
spec 21054 51 21055
spec 23378 5 23379
subst 23357 23360 23358 23375 23380
subst 23357 23358 23332 23359 23381
refl 23354
law 23383
subst 23356 23348 23332 23382 23384
+ 1 23351
= 23352 23386
= 23350 1
+ 52 64
+ 7890 11062
+ 1 11062
= 23390 23391
refl 23389
law 23393
subst 23392 52 1 7893 23394
spec 18336 5 18337
subst 23388 23389 23340 23395 23396
refl 23349
law 23398
subst 23387 23347 23340 23397 23399
subst 23353 23354 23341 23385 23400
* 23337 1
+ 59 10865
= 23402 23403
spec 79 112 18347
spec 23404 8873 23405
subst 23339 23349 23341 23401 23406
subst 23339 23341 23334 23346 23407
* 4094 6
* 23337 168
= 23410 23402
refl 23409
law 23412
subst 23411 6 8873 20734 23413
subst 23327 113 4094 5061 23329
subst 23310 23409 23336 23414 23415
subst 23310 23336 23334 23408 23416
subst 23335 23308 23334 23417 23329
+ 23332 23340
+ 10397 127
+ 23420 20976
= 23421 1
+ 64 112
+ 1 23423
+ 10350 23424
+ 11062 127
+ 5 23426
+ 10397 23427
= 23428 1
+ 10350 23423
+ 1 23430
+ 10397 23426
+ 5 23432
= 23433 8
+ 10397 11149
+ 11062 20163
= 23435 23436
spec 21161 64 21162
spec 23437 112 23438
refl 23431
law 23440
subst 23434 23430 23333 23439 23441
spec 21161 1 21162
spec 20165 23423 23443
subst 23429 23431 23334 23442 23444
+ 112 23340
+ 10350 23446
+ 127 20976
+ 10397 23448
= 23449 20163
= 23448 1
+ 112 64
+ 1 23452
+ 127 11062
+ 5 23454
= 23455 8
spec 5059 64 5060
refl 23453
law 23458
subst 23456 23452 23423 23457 23459
spec 4015 64 18666
subst 23451 23453 23424 23460 23461
refl 23447
law 23463
subst 23450 23446 23424 23462 23464
+ 23420 1
+ 10397 128
= 23466 23467
+ 10352 5
+ 23469 1
= 23470 21157
all 23471
spec 23 10350 2307
spec 23472 112 23473
spec 23468 23340 23474
subst 23422 23447 23425 23465 23475
subst 23422 23425 23334 23445 23476
+ 23332 21925
+ 23420 22633
= 23479 23466
= 22633 1
= 22633 59
subst 23482 6 8873 20734 23284
subst 23481 23347 23340 23397 23483
refl 23478
law 23485
subst 23480 21925 23340 23484 23486
= 23306 23293
= 23305 1
= 23305 10865
subst 23490 6 8873 20734 23323
subst 23489 23348 23332 23382 23491
refl 23290
law 23493
subst 23488 23230 23332 23492 23494
subst 23307 23478 23419 23487 23495
subst 23307 23419 23334 23477 23496
subst 23307 23334 23308 23418 23497
subst 23307 23308 23291 23331 23498
mp 23292 23304 23499
mp 23264 23289 23500
mp 6805 2307 23501
intro 23502
gen 23503
mp 116 2307 23504
intro 23505
dne 23506
intro 23507
intro 23508
gen 23509
gen 23510
gen 23511
mp 227 23263 23512
intro 23513
+ 5 193
= 23515 0
= 193 0
imp 23516 23517
imp 217 23518
all 23519
= 20750 0
imp 23521 1434
ind 217
mp 23522 23523 12654
= 9 0
nz 8
law 23526
s 18
= 23528 1
+ 17 6
= 1 23530
addS 5 1
law 23532
refl 23515
law 23534
subst 23531 23515 9 23533 23535
subst 23529 23515 0 2307 23536
mp 23525 23527 23537
intro 23538
dne 23539
intro 23540
intro 23541
gen 23542
mp 23520 23524 23543
gen 23544
mp 219 23514 23545
intro 23546
spec 15290 1 15291
mp 108 23548 2307
mp 187 23549 2307
mp 186 12668 23550
mp 204 23551 2307
mp 7596 12656 23552
intro 23553
dne 23554
intro 23555
intro 23556
gen 23557
gen 23558
mp 215 23547 23559
intro 23560
spec 1303 1 2307
= 6878 1
= 1 133
refl 135
law 23565
subst 23564 135 17 2307 23566
subst 4219 17 135 23567 5056
= 6878 128
+ 51 4094
+ 112 193
+ 127 6
= 1 23572
= 23572 1
+ 127 8873
= 23575 1
+ 51 3455
= 23577 313
refl 4011
law 23579
subst 23578 113 4094 5061 23580
+ 127 313
+ 51 128
= 23582 23583
spec 18658 51 18659
spec 23584 1 23585
subst 23576 4011 23570 23581 23586
= 23572 128
refl 23571
law 23589
subst 23588 193 313 20764 23590
subst 23574 4010 23570 23587 23591
subst 23573 23571 23570 23592 23590
+ 4071 1
+ 18409 5
= 23595 1
+ 18409 1
= 23597 23583
spec 8877 112 8878
spec 23598 1 23599
subst 23596 4011 23570 23581 23600
= 6878 13
refl 740
law 23603
subst 23602 380 4071 19196 23604
subst 23563 23594 23570 23601 23605
subst 23563 23570 23571 23593 23606
subst 23569 193 5 21479 23607
subst 23563 135 17 23568 23608
mp 1264 23562 23609
intro 23610
mp 1305 2307 23611
intro 23612
gen 23613
mp 196 6269 23614
intro 23615
dne 23616
mp 1267 2307 23617
intro 23618
= 112 113
= 1 3299
refl 4101
law 23622
subst 23621 4101 17 4106 23623
subst 23620 0 1 6256 23624
subst 5631 25 5 2307 23625
mp 37 2307 23626
intro 23627
dne 23628
mp 1267 2307 23629
intro 23630
mp 192 23619 23631
intro 23632
dne 23633
mp 1267 2307 23634
intro 23635
gen 23636
mp 107 2307 23637
intro 23638
dne 23639
intro 23640
intro 23641
gen 23642
gen 23643
mp 211 23561 23644
intro 23645
imp 238 6710
all 23647
imp 206 23648
all 23649
imp 97 89
imp 23651 6187
all 23652
ind 206
mp 97 2307 6220
intro 23655
dne 23656
intro 23657
gen 23658
mp 23653 23654 23659
spec 175 1 2307
spec 174 17 23661
spec 23225 1 2307
= 637 6
imp 23664 89
all 23665
imp 23666 89
imp 710 23667
spec 175 17 2307
spec 23668 1 23669
mp 121 23670 2307
subst 6813 193 5 21479 23671
mp 1267 2307 23672
intro 23673
mp 369 23663 23674
mp 361 23662 23675
subst 22620 193 5 21479 23676
mp 6076 2307 23677
intro 23678
gen 23679
mp 196 6269 23680
intro 23681
dne 23682
mp 6710 2307 23683
intro 23684
spec 97 6 2307
subst 6766 0 1 6256 23686
mp 6710 2307 23687
intro 23688
mp 192 23685 23689
intro 23690
dne 23691
intro 23692
gen 23693
intro 23694
gen 23695
mp 23650 23660 23696
mp 207 23646 23697
intro 23698
imp 23517 89
= 6 193
imp 23701 89
all 23702
imp 23703 89
imp 23700 23704
imp 198 23705
all 23706
imp 1434 89
= 0 193
imp 23709 89
all 23710
imp 23711 89
imp 23708 23712
ind 198
mp 1434 2307 6223
intro 23715
dne 23716
intro 23717
mp 23713 23714 23718
= 193 193
spec 23702 1 2307
refl 193
law 23722
mp 23720 23721 23723
intro 23724
intro 23725
intro 23726
gen 23727
mp 23707 23719 23728
mp 199 23699 23729
intro 23730
spec 110 1 2307
spec 109 5 23732
subst 7215 5 1 2307 7440
mp 5079 23733 23734
mp 204 12669 23735
mp 7596 12656 23736
intro 23737
intro 23738
gen 23739
gen 23740
mp 190 23731 23741
intro 23742
nz 1
law 23744
= 23515 7629
+ 1 6
= 23747 20750
= 6 0
imp 23748 23749
+ 1 168
= 23751 13
= 168 5
imp 23752 23753
all 23754
spec 46 193 2307
spec 23755 0 23756
spec 23750 5 23757
= 23530 1
= 1 4101
refl 7629
law 23761
subst 23760 7629 5 7885 23762
subst 20703 5 7629 23763 2307
+ 17 8873
= 23765 1
+ 17 313
= 23767 20712
spec 18503 51 18504
spec 23768 1 23769
subst 23766 8875 20700 20710 23770
= 23530 25
subst 23772 193 313 20764 23535
subst 23759 19650 20700 23771 23773
subst 23759 20700 7 20739 23774
subst 23759 7 7629 23764 23775
mp 23746 23758 23776
mp 23517 23745 23777
mp 89 2307 23778
intro 23779
gen 23780
mp 179 2307 23781
intro 23782
dne 23783
intro 23784
gen 23785
mp 182 23743 23786
intro 23787
spec 22902 1 2307
+ 380 5
= 23790 193
= 1 135
refl 25
law 23793
subst 23792 25 5 2307 23794
subst 7215 5 25 23795 7440
= 23790 1
+ 51 42
s 25
s 135
= 1 23800
= 23800 1
+ 42 51
+ 5 112
+ 23804 51
= 23805 1
+ 1 4069
spec 19651 17 19653
+ 1 4093
+ 5 4098
= 23810 8
refl 23809
law 23812
subst 23811 4093 4069 4097 23813
+ 23804 1
= 23815 18501
spec 22 17 18223
spec 23816 51 23817
subst 23806 23809 23807 23814 23818
subst 23806 23807 23798 23808 23819
s 42
= 1 23805
+ 42 0
s 23823
+ 23804 0
s 23825
= 23826 193
add0 42
law 23828
refl 23824
law 23830
subst 23827 23823 42 23829 23831
addS 42 0
law 23833
subst 23806 23824 23821 23832 23834
refl 23803
law 23836
subst 23822 23803 23821 23835 23837
= 23800 193
spec 4095 1 4096
refl 23799
law 23841
subst 23839 25 42 23840 23842
subst 23802 23821 23803 23838 23843
subst 23802 23803 23798 23820 23844
subst 23801 23799 23798 23845 23842
+ 4071 5
= 23847 1
+ 51 135
= 23849 313
refl 20712
law 23851
subst 23850 25 42 23840 23852
= 23594 4011
spec 8877 17 8878
spec 23854 1 23855
subst 23848 20712 23798 23853 23856
= 23790 13
refl 169
law 23859
subst 23858 168 4069 4116 23860
subst 23797 20711 23798 23857 23861
subst 23797 23798 23799 23846 23862
subst 23791 25 5 23796 23863
mp 170 23789 23864
intro 23865
mp 22904 2307 23866
intro 23867
gen 23868
mp 107 2307 23869
intro 23870
dne 23871
intro 23872
gen 23873
gen 23874
mp 176 23788 23875
intro 23876
+ 113 5
= 23878 18
= 4035 113
= 3455 112
imp 23880 23881
= 15828 8
= 2121 5
imp 23883 23884
all 23885
spec 40 113 2307
spec 23886 17 23887
spec 23882 5 23888
+ 3455 17
= 23890 1
+ 1 23804
+ 133 5
= 1 23893
= 23893 1
+ 17 127
+ 23896 5
= 23897 1
+ 5 4094
spec 32 112 18519
+ 17 3455
= 23901 25
refl 18501
law 23903
subst 23902 113 4094 5061 23904
+ 23896 1
+ 17 128
= 23906 23907
spec 18182 112 18183
spec 23908 1 23909
subst 23898 18501 23899 23905 23910
subst 23898 23899 23892 23900 23911
= 23893 13
spec 5059 5 5060
refl 159
law 23915
subst 23913 135 23804 23914 23916
subst 23895 23815 23892 23912 23917
subst 23894 159 23892 23918 23916
+ 4094 5
+ 23337 17
= 23921 1
+ 1 135
+ 5 133
= 23924 8
refl 23923
law 23926
subst 23925 135 23804 23914 23927
+ 23337 1
= 23929 4014
spec 22 112 18223
spec 23930 5 23931
subst 23922 23923 23892 23928 23932
= 23890 42
refl 23878
law 23935
subst 23934 113 4094 5061 23936
subst 23891 23920 23892 23933 23937
subst 23891 23892 159 23919 23938
subst 23891 159 18 2307 23939
mp 23879 23889 23940
mp 114 4217 23941
intro 23942
mp 132 2307 23943
intro 23944
gen 23945
mp 162 2307 23946
intro 23947
dne 23948
intro 23949
gen 23950
gen 23951
gen 23952
mp 167 23877 23953
intro 23954
+ 10854 1
= 23956 146
imp 23957 89
all 23958
imp 23959 89
+ 10856 1
= 23961 10854
imp 23962 89
all 23963
imp 23964 89
+ 10350 10865
+ 10854 23966
= 23967 146
spec 23963 23966 2307
+ 10397 64
+ 10856 23970
= 23971 9317
= 1 18080
refl 553
law 23974
subst 23973 553 127 2307 23975
subst 13514 127 553 23976 13652
* 18080 5
+ 10397 23978
+ 10856 23979
* 18080 1
= 23980 23981
= 1 3455
refl 113
law 23984
subst 23983 113 17 2307 23985
subst 4219 17 113 23986 5056
= 23980 1
+ 10350 10352
+ 10915 23989
+ 64 23990
* 553 113
* 18080 3455
= 1 23993
= 23993 1
+ 5 446
* 23996 4094
+ 17 590
* 23998 23337
= 23999 1
+ 64 10350
+ 10915 10352
+ 24001 24002
+ 11062 10397
+ 10917 10369
+ 24004 24005
= 24006 1
+ 10350 24002
+ 64 24008
+ 10397 24005
+ 11062 24010
= 24011 11149
+ 10397 18154
+ 10917 20163
= 24013 24014
spec 21161 10915 21162
spec 24015 10352 24016
refl 24009
law 24018
subst 24012 24008 23990 24017 24019
+ 24004 1
= 24021 23436
spec 12077 10350 12078
spec 24022 24002 24023
subst 24007 24009 23991 24020 24024
* 5 4094
* 446 4094
+ 24026 24027
* 17 23337
* 590 23337
+ 24029 24030
= 24031 1
+ 24001 24027
+ 24004 24030
= 24034 24021
= 24030 1
+ 10924 10854
+ 10926 10856
= 24038 1
+ 10915 10854
+ 10917 10856
= 24041 18154
refl 24040
law 24043
subst 24042 10854 10352 10859 24044
+ 1 10856
= 24038 24046
refl 24037
law 24048
subst 24047 10924 10915 10930 24049
subst 24039 24040 24002 24045 24050
* 590 8
+ 10926 9261
= 24052 24053
spec 11005 1 11006
spec 24054 112 24055
subst 24036 24037 24002 24051 24056
refl 24033
law 24058
subst 24035 24027 24002 24057 24059
+ 1 24030
= 24031 24061
= 24029 1
+ 59 10350
+ 69 10397
= 24065 20998
refl 24064
law 24067
subst 24066 59 64 11163 24068
spec 72 112 11598
subst 24063 24064 24001 24069 24070
refl 24028
law 24072
subst 24062 24026 24001 24071 24073
subst 24032 24033 24003 24060 24074
* 23998 1
+ 70 9261
= 24076 24077
spec 11197 446 11198
spec 24078 4094 24079
subst 24000 24028 24003 24075 24080
subst 24000 24003 23991 24025 24081
* 23996 113
* 23998 3455
= 24084 24076
refl 24083
law 24086
subst 24085 113 4094 5061 24087
* 1 3455
= 23993 24089
spec 4026 5 4027
refl 23992
law 24092
subst 24090 553 23996 24091 24093
subst 23995 24083 23997 24088 24094
subst 23995 23997 23991 24082 24095
subst 23994 23992 23991 24096 24093
+ 10915 10350
+ 64 24098
+ 10352 24099
+ 10917 10397
+ 11062 24101
+ 10369 24102
= 24103 1
+ 10352 24098
+ 64 24105
+ 10369 24101
+ 11062 24107
= 24108 11149
= 24107 1
+ 10352 10350
+ 10915 24111
+ 10369 10397
+ 10917 24113
= 24114 18154
+ 10369 1
+ 1 10369
= 24116 24117
spec 15 10352 2307
spec 24118 10350 24119
refl 24112
law 24121
subst 24115 24111 23989 24120 24122
+ 10369 18154
+ 10917 24116
= 24124 24125
+ 10391 8
+ 10391 1
+ 5 24128
= 24127 24129
all 24130
spec 34 10352 2307
spec 24131 10915 24132
spec 24126 10350 24133
subst 24110 24112 23990 24123 24134
refl 24106
law 24136
subst 24109 24105 23990 24135 24137
+ 10369 11149
+ 11062 24116
= 24139 24140
spec 24131 64 24132
spec 24141 24098 24142
subst 24104 24106 23991 24138 24143
* 553 1
+ 10350 24145
+ 10352 24146
+ 10369 23979
= 24148 24116
= 23979 1
+ 64 10915
+ 10350 24151
+ 11062 10917
+ 10397 24153
= 24154 1
+ 10350 10915
+ 64 24156
+ 10397 10917
+ 11062 24158
= 24159 11149
spec 20999 10915 21000
refl 24157
law 24162
subst 24160 24156 24098 24161 24163
spec 23437 10915 23438
subst 24155 24157 24099 24164 24165
= 23979 20163
= 23978 1
* 23996 1
* 23998 5
= 24170 1
+ 59 10924
+ 69 10926
= 24173 1
+ 64 10924
+ 11062 10926
= 24176 11149
refl 24175
law 24178
subst 24177 10924 10915 10930 24179
= 24173 11612
refl 24172
law 24182
subst 24181 59 64 11163 24183
subst 24174 24175 24151 24180 24184
spec 24078 1 24079
subst 24171 24172 24151 24185 24186
= 23978 64
refl 24145
law 24189
subst 24188 553 23996 24091 24190
subst 24168 24169 24151 24187 24191
refl 24146
law 24193
subst 24167 24145 24151 24192 24194
subst 24150 24152 24099 24166 24195
refl 24147
law 24197
subst 24149 24146 24099 24196 24198
+ 1 23979
= 23980 24200
+ 10854 24146
refl 24202
law 24203
subst 24201 10854 10352 10859 24204
subst 23988 24147 24100 24199 24205
subst 23988 24100 23991 24144 24206
subst 23988 23991 23992 24097 24207
subst 23982 113 17 23987 24208
subst 23972 553 127 23977 24209
mp 23968 23969 24210
intro 24211
mp 23965 2307 24212
intro 24213
gen 24214
mp 116 2307 24215
intro 24216
dne 24217
mp 23960 2307 24218
intro 24219
gen 24220
mp 131 2307 24221
intro 24222
dne 24223
intro 24224
intro 24225
gen 24226
gen 24227
gen 24228
gen 24229
mp 158 23955 24230
intro 24231
+ 1177 1
= 24233 133
imp 24234 89
all 24235
imp 24236 89
+ 5838 1
= 24238 1177
imp 24239 89
all 24240
imp 24241 89
+ 1177 8
= 24243 133
spec 24240 8 2307
+ 5838 18
= 24246 4094
+ 18080 1
= 24246 24248
= 24246 1
+ 112 446
+ 5 24251
+ 1 24252
+ 553 113
+ 18080 3455
= 1 24255
= 24255 1
+ 23996 4094
+ 23998 23337
= 24259 1
+ 1 24251
+ 5 24261
spec 32 24251 18519
+ 446 4094
+ 5 24264
+ 590 23337
+ 17 24266
= 24267 25
= 24266 1
+ 1 1177
+ 5 5838
= 24271 8
spec 4026 112 4027
refl 24270
law 24274
subst 24272 1177 24251 24273 24275
+ 590 8
+ 5 1030
= 24277 24278
spec 4086 1 4087
spec 24279 112 24280
subst 24269 24270 24261 24276 24281
refl 24265
law 24283
subst 24268 24264 24261 24282 24284
+ 23998 1
+ 17 1030
= 24286 24287
spec 18182 446 18183
spec 24288 4094 24289
subst 24260 24265 24262 24285 24290
subst 24260 24262 24253 24263 24291
+ 23996 113
+ 23998 3455
= 24294 24286
refl 24293
law 24296
subst 24295 113 4094 5061 24297
+ 1 3455
= 24255 24299
refl 24254
law 24301
subst 24300 553 23996 24091 24302
subst 24257 24293 24258 24298 24303
subst 24257 24258 24253 24292 24304
subst 24256 24254 24253 24305 24302
+ 24251 13
+ 127 590
+ 24308 18232
= 24309 1
+ 1 23996
+ 112 24311
+ 5 23998
+ 127 24313
= 24314 1
+ 112 23996
+ 1 24316
+ 127 23998
+ 5 24318
= 24319 8
+ 127 25
= 24321 23907
spec 18658 5 18659
spec 24322 446 24323
refl 24317
law 24325
subst 24320 24316 24252 24324 24326
spec 4015 23996 18666
subst 24315 24317 24253 24327 24328
+ 446 13
+ 112 24330
+ 590 18232
+ 127 24332
= 24333 128
= 24332 1
+ 1 553
+ 5 18080
= 24337 8
refl 24336
law 24339
subst 24338 553 23996 24091 24340
spec 24279 5 24280
subst 24335 24336 24311 24341 24342
refl 24331
law 24344
subst 24334 24330 24311 24343 24345
+ 24308 1
+ 127 1030
= 24347 24348
+ 553 1
= 24350 18655
all 24351
spec 23 112 2307
spec 24352 446 24353
spec 24349 13 24354
subst 24310 24331 24312 24346 24355
subst 24310 24312 24253 24329 24356
+ 24251 8
+ 24308 18
= 24359 24347
refl 24358
law 24361
subst 24360 8 13 18461 24362
+ 1 18
= 24246 24364
refl 24243
law 24366
subst 24365 1177 24251 24273 24367
subst 24250 24358 24307 24363 24368
subst 24250 24307 24253 24357 24369
subst 24250 24253 24254 24306 24370
subst 24249 113 17 23987 24371
subst 24247 553 127 23977 24372
mp 24244 24245 24373
intro 24374
mp 24242 2307 24375
intro 24376
gen 24377
mp 116 2307 24378
intro 24379
dne 24380
mp 24237 2307 24381
intro 24382
gen 24383
mp 131 2307 24384
intro 24385
dne 24386
intro 24387
intro 24388
gen 24389
gen 24390
gen 24391
gen 24392
mp 145 24232 24393
intro 24394
= 4013 17
spec 22817 8 2307
+ 446 18
= 24398 1
= 24398 13
= 1 2121
subst 24401 3455 112 2307 15948
subst 6512 112 3455 24402 6514
+ 1 23337
+ 2121 5
= 1 24405
= 24405 1
+ 4000 5
= 24408 1
+ 5 5058
spec 32 127 18519
+ 17 553
= 24412 25
spec 12057 1 12058
refl 4014
law 24415
subst 24413 128 5058 24414 24416
+ 4000 1
+ 17 2317
= 24418 24419
spec 18182 127 18183
spec 24420 1 24421
subst 24409 4014 24410 24417 24422
subst 24409 24410 24404 24411 24423
= 24405 13
spec 12057 5 12058
refl 4035
law 24427
subst 24425 3455 23337 24426 24428
subst 24407 23929 24404 24424 24429
subst 24406 4035 24404 24430 24428
+ 127 13
+ 446 18232
= 24433 1
+ 5 2121
= 24435 8
refl 24299
law 24437
subst 24436 3455 23337 24426 24438
all 24279
spec 34 127 2307
spec 24440 1 24441
spec 18657 5 24442
subst 24434 24299 24404 24439 24443
= 24398 2317
refl 4013
law 24446
subst 24445 8 13 18461 24447
subst 24399 24432 24404 24444 24448
subst 24399 24404 4035 24431 24449
subst 24400 3455 112 24403 24450
subst 24399 113 17 23987 24451
mp 24396 24397 24452
intro 24453
mp 22819 2307 24454
intro 24455
gen 24456
mp 116 2307 24457
intro 24458
dne 24459
mp 2245 2307 24460
intro 24461
gen 24462
mp 116 2307 24463
intro 24464
dne 24465
intro 24466
intro 24467
gen 24468
gen 24469
gen 24470
mp 126 24395 24471
intro 24472
= 7629 1
spec 106 0 2307
= 4101 1
subst 24476 5 1 2307 7885
mp 24474 24475 24477
intro 24478
intro 24479
gen 24480
gen 24481
mp 111 24473 24482
intro 24483
= 20745 193
spec 100 51 2307
= 1 6
subst 24487 193 313 20764 23723
subst 20749 313 193 24488 20747
mp 24485 24486 24489
intro 24490
gen 24491
mp 103 24484 24492
intro 24493
spec 95 1 2307
spec 3 1 2307
mp 3 24495 24496
intro 24497
gen 24498
mp 98 24494 24499
intro 24500
= 20750 1
spec 90 0 2307
mp 24502 24503 20754
intro 24504
gen 24505
mp 93 24501 24506
intro 24507
* 69 193
* 17 221
= 24509 24510
imp 84 24511
all 24512
* 1 0
* 5 24514
= 1496 24515
ind 84
* 69 0
= 24518 1
* 5 0
* 17 0
= 24521 70
= 1 24520
mul0 1
law 24524
refl 24514
law 24526
subst 24523 24514 0 24525 24527
refl 24520
law 24529
subst 24522 0 24514 24528 24530
= 1 24521
mul0 5
law 24533
subst 24532 24520 0 24534 24530
subst 6214 24520 24515 24531 24535
mul0 59
law 24537
subst 24519 0 24515 24536 24538
mp 24516 24517 24539
* 430 6
= 24541 1
+ 82 69
* 430 5
+ 24544 430
= 24545 1
+ 83 69
+ 21402 430
= 24548 1
+ 59 5
* 17 24550
+ 69 17
* 112 24552
= 24553 335
= 1 23311
mulS 5 1
law 24556
refl 221
law 24558
subst 24555 221 24550 24557 24559
refl 24551
law 24561
subst 24554 24550 221 24560 24562
= 1 24553
+ 69 1
* 112 24565
+ 21402 335
= 24566 24567
spec 19053 59 19054
spec 24568 5 24569
subst 24564 24551 24547 24570 24562
subst 24549 24551 24510 24563 24571
= 24545 20509
refl 24543
law 24574
subst 24573 82 83 2307 24575
subst 24546 24547 24510 24572 24576
mulS 69 1
law 24578
subst 24542 24543 24510 24577 24579
intro 24580
gen 24581
mp 24513 24540 24582
gen 24583
gen 24584
mp 87 24508 24585
intro 24586
* 7961 5
= 24588 1
* 1 18
* 5 7961
= 24591 1
+ 11160 64
+ 10350 11062
= 24594 1
+ 70 64
+ 148 11062
+ 148 1
= 24597 24598
spec 66 1 2307
spec 65 5 24600
refl 24596
law 24602
subst 24599 64 59 24601 24603
= 24594 23391
spec 65 17 24600
refl 24593
law 24607
subst 24605 11160 70 24606 24608
subst 24595 24596 77 24604 24609
* 5 113
+ 10350 59
= 24611 24612
spec 73 17 18322
spec 24613 5 24614
subst 24592 24593 77 24610 24615
* 7961 1
* 1 7961
= 24617 24618
spec 66 18 2307
spec 24619 1 24620
subst 24589 24590 77 24616 24621
gen 24622
gen 24623
gen 24624
mp 81 24587 24625
intro 24626
* 17 23515
+ 69 220
= 24628 24629
imp 72 24630
all 24631
* 5 20750
+ 59 24520
= 24633 24634
ind 72
* 17 7629
= 24637 1
= 69 1
+ 59 0
+ 69 0
= 24641 24565
refl 24640
law 24643
subst 24642 0 24520 24535 24644
= 1 24641
add0 59
law 24647
subst 24646 24640 59 24648 24644
subst 24639 24640 24634 24645 24649
= 24637 70
refl 24633
law 24652
subst 24651 20750 1 20754 24653
subst 24638 59 24634 24650 24654
mp 24635 24636 24655
* 112 23530
= 24657 1
* 17 9
* 112 23528
= 24660 1
+ 68 17
* 112 18
+ 24663 112
= 24664 1
+ 71 17
+ 430 148
+ 24667 112
= 24668 1
+ 70 17
+ 69 24670
+ 148 112
+ 430 24672
+ 430 1
= 24673 24674
mulS 17 1
law 24676
subst 23231 220 24670 24677 23233
refl 24671
law 24679
subst 24675 24670 220 24678 24680
+ 24667 1
+ 430 24598
= 24682 24683
+ 13329 5
+ 24685 1
+ 13329 8
= 24686 24687
all 24688
spec 23 69 2307
spec 24689 70 24690
spec 24684 17 24691
subst 24669 24671 24629 24681 24692
= 24664 4094
refl 24662
law 24695
subst 24694 68 71 2307 24696
subst 24665 24666 24629 24693 24697
mulS 17 8
law 24699
subst 24661 24662 24629 24698 24700
= 24657 335
refl 24628
law 24703
subst 24702 23515 9 23533 24704
subst 24658 24659 24629 24701 24705
intro 24706
gen 24707
mp 24632 24656 24708
gen 24709
gen 24710
mp 75 24627 24711
intro 24712
= 221 22261
imp 65 24714
all 24715
= 24514 48
ind 65
= 24520 1
* 0 5
= 1 24720
spec 49 1 2307
refl 48
law 24723
subst 24721 48 0 24722 24724
subst 24719 0 48 24725 24525
mp 24717 24718 24726
= 23311 1
= 24552 1
+ 64 5
= 1 15306
spec 62 1 2307
spec 61 5 24732
refl 22261
law 24734
subst 24731 22261 24730 24733 24735
= 24552 42
refl 24550
law 24738
subst 24737 59 64 2307 24739
subst 24729 24730 22261 24736 24740
subst 24728 24550 22261 24741 24557
intro 24742
gen 24743
mp 24716 24727 24744
gen 24745
mp 67 24713 24746
intro 24747
* 6 193
+ 221 193
= 24749 24750
imp 61 24751
all 24752
+ 24514 0
= 22384 24754
ind 61
= 22388 1
+ 24520 0
= 1 24758
add0 24514
law 24760
refl 24754
law 24762
subst 24759 24754 24514 24761 24763
subst 6214 24514 24754 24764 24528
subst 24757 0 24754 24765 22392
mp 24755 24756 24766
* 168 6
= 24768 1
+ 278 168
= 24770 1
+ 60 6
+ 69 5
+ 24773 168
= 24774 1
+ 60 5
s 24776
+ 24773 17
s 24778
= 24779 1
+ 24550 1
s 24781
+ 24552 5
s 24783
= 24784 1
+ 24550 193
+ 24552 6
= 24787 23747
refl 24786
law 24789
subst 24788 24550 221 24560 24790
= 1 24787
addS 24550 1
law 24793
subst 24792 24786 24782 24794 24790
subst 24785 24786 24750 24791 24795
= 24779 193
+ 24773 1
+ 24565 5
= 24798 24799
+ 523 1
+ 24674 5
= 24801 24802
all 24803
spec 29 59 2307
spec 24804 1 24805
spec 24800 5 24806
refl 24777
law 24808
subst 24797 24776 24781 24807 24809
subst 24780 24782 24750 24796 24810
addS 60 5
law 24812
subst 24775 24777 24750 24811 24813
= 24770 23751
subst 24815 58 60 2307 22508
subst 24771 24772 24750 24814 24816
mulS 6 1
law 24818
subst 24769 22506 24750 24817 24819
intro 24820
gen 24821
mp 24753 24767 24822
gen 24823
mp 63 24748 24824
intro 24825
* 51 193
= 24827 193
imp 56 24828
all 24829
* 51 0
= 24831 0
ind 56
mul0 51
law 24834
mp 24832 24833 24835
* 51 6
= 24837 1
+ 55 51
+ 244 51
= 24840 1
+ 55 0
s 24842
+ 244 0
s 24844
= 24845 1
s 55
= 245 193
refl 24847
law 24849
subst 24848 55 1 2307 24850
= 24845 193
add0 55
law 24853
refl 24843
law 24855
subst 24852 24842 55 24854 24856
subst 24846 24847 193 24851 24857
addS 55 0
law 24859
subst 24841 24843 193 24858 24860
mulS 51 1
law 24862
subst 24838 24839 193 24861 24863
intro 24864
gen 24865
mp 24830 24836 24866
mp 57 24826 24867
intro 24868
= 7890 1
+ 24514 1
+ 24520 5
= 24872 1
= 24872 13
refl 24871
law 24875
subst 24874 24514 0 24525 24876
subst 24873 2 1 24496 24877
mulS 1 0
law 24879
subst 24870 24871 1 24878 24880
gen 24881
mp 54 24869 24882
intro 24883
* 0 193
= 24885 0
imp 49 24886
all 24887
* 0 0
= 24889 0
ind 49
mul0 0
law 24892
mp 24890 24891 24893
* 0 6
= 24895 1
+ 48 0
+ 24720 0
= 24898 1
add0 48
law 24900
subst 24899 48 0 2307 24901
mulS 0 1
law 24903
subst 24896 24897 0 24902 24904
intro 24905
gen 24906
mp 24888 24894 24907
mp 50 24884 24908
intro 24909
= 113 25
imp 24911 6805
= 128 8
imp 24913 23244
all 24914
spec 40 17 2307
spec 24915 5 24916
spec 24912 1 24917
= 135 1
= 23804 1
spec 14 5 20746
subst 24920 13 8 24921 2307
subst 24919 42 8 24922 23840
mp 36 24918 24923
intro 24924
gen 24925
gen 24926
gen 24927
mp 47 24910 24928
intro 24929
+ 17 193
= 24931 23515
imp 24932 37
imp 38 24933
all 24934
= 7629 20750
imp 24936 104
ind 38
subst 24476 20750 1 20754 2307
subst 3101 7629 1 24939 23763
intro 24940
mp 24937 24938 24941
= 23799 9
inj 25 8
law 24944
+ 112 6
= 24946 1
subst 24947 23515 9 23533 2307
= 1 24946
addS 17 1
law 24950
refl 24931
law 24952
subst 24949 24931 23799 24951 24953
subst 23802 24931 9 24948 24954
mp 24943 24945 24955
mp 36 2307 24956
intro 24957
intro 24958
gen 24959
mp 24935 24942 24960
gen 24961
gen 24962
mp 41 24930 24963
intro 24964
+ 112 18
= 24966 1
+ 7961 5
= 24968 1
+ 18232 1
+ 17 112
+ 24971 1
= 24972 18916
spec 18182 17 18183
spec 24973 1 24974
= 24968 13
spec 4095 5 4096
refl 19
law 24978
subst 24976 18 18232 24977 24979
subst 24969 24970 31 24975 24980
= 1 24968
+ 7961 1
= 24983 18915
spec 4037 5 4038
spec 24984 1 24985
subst 24982 19 20 24986 24979
subst 24967 19 31 24981 24987
gen 24988
gen 24989
gen 24990
mp 35 24965 24991
intro 24992
+ 17 13
+ 135 17
= 1 24995
spec 4037 1 4038
spec 18181 5 24997
refl 26
law 24999
subst 24996 26 24994 24998 25000
= 24966 113
refl 20
law 25003
subst 25002 8 13 18461 25004
subst 24967 24994 26 25001 25005
subst 24969 20 26 25006 24986
gen 25007
gen 25008
gen 25009
mp 30 24993 25010
intro 25011
+ 18 193
+ 17 23515
= 25013 25014
imp 21 25015
all 25016
+ 8 0
+ 5 20750
= 25018 25019
ind 21
+ 18 0
= 25022 1
= 18 25
= 1 7629
refl 20750
law 25026
subst 25025 20750 1 20754 25027
subst 25024 1 20750 25028 7466
add0 8
law 25030
subst 25023 8 25019 25029 25031
mp 25020 25021 25032
+ 7961 6
= 25034 1
s 19
s 24968
= 25037 1
s 20
s 24966
= 25040 1
+ 17 9
+ 112 23528
= 25043 113
refl 25042
law 25045
subst 25044 9 23515 23536 25046
= 1 25043
addS 17 8
law 25049
subst 25048 25042 25039 25050 25046
subst 25041 25042 25014 25047 25051
= 25037 193
refl 25036
law 25054
subst 25053 19 20 2307 25055
subst 25038 25039 25014 25052 25056
addS 18 1
law 25058
subst 25035 25036 25014 25057 25059
intro 25060
gen 25061
mp 25017 25033 25062
gen 25063
gen 25064
mp 24 25012 25065
intro 25066
= 23515 20695
imp 14 25068
all 25069
= 20750 2
ind 14
= 1 12268
refl 2
law 25074
subst 25073 2 1 24496 25075
subst 24474 1 2 25076 20754
mp 25071 25072 25077
s 13
= 1 20698
spec 11 1 2307
spec 10 5 25081
subst 25080 20695 25079 25082 20766
= 23528 193
refl 9
law 25085
subst 25084 8 13 2307 25086
subst 23529 25079 20695 25083 25087
subst 23759 9 20695 25088 23533
intro 25089
gen 25090
mp 25070 25078 25091
gen 25092
mp 16 25067 25093
intro 25094
+ 6 193
s 23515
= 25096 25097
imp 10 25098
all 25099
+ 193 0
= 25101 20751
ind 10
+ 6 0
= 25104 1
subst 23701 1 20750 25028 23723
add0 193
law 25107
subst 25105 193 20751 25106 25108
mp 25102 25103 25109
+ 168 6
= 25111 1
s 7
s 20701
= 25114 1
s 9
s 23528
= 25117 193
refl 25116
law 25119
subst 25118 9 23515 23536 25120
= 25114 193
refl 25113
law 25123
subst 25122 7 9 2307 25124
subst 25115 25116 25097 25121 25125
addS 6 1
law 25127
subst 25112 25113 25097 25126 25128
intro 25129
gen 25130
mp 25100 25110 25131
gen 25132
mp 12 25095 25133
intro 25134
+ 0 193
= 25136 193
imp 3 25137
all 25138
+ 0 0
= 25140 0
ind 3
mp 25141 25142 7540
+ 0 6
= 25144 1
s 2
s 12268
= 25147 193
refl 25146
law 25149
subst 25148 2 1 2307 25150
addS 0 1
law 25152
subst 25145 25146 193 25151 25153
intro 25154
gen 25155
mp 25139 25143 25156
mp 4 25135 25157"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n0 + n5) = n1) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n0 + n5) = n2) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n0 + n5) = n1) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n0 + n5) = n2) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
