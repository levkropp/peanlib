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
+ 10 1
* 10 3
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 0 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
s 10
+ 27 1
* 27 3
s 29
= 28 30
imp 31 5
all 32
imp 33 5
* 1 30
+ 35 10
= 0 36
imp 37 5
all 38
imp 39 5
imp 40 5
imp 34 41
imp 42 5
v n3
s 44
s 45
+ 46 1
v n9
= 47 48
imp 49 5
all 50
imp 51 5
s 0
+ 53 1
v n4
* 45 55
s 56
= 54 57
imp 58 5
all 59
imp 60 5
v n5
* 1 57
+ 63 0
= 62 64
imp 65 5
all 66
imp 67 5
imp 68 5
imp 61 69
imp 70 5
s 3
+ 72 1
* 46 55
s 74
= 73 75
imp 76 5
all 77
imp 78 5
* 1 75
+ 80 3
= 62 81
imp 82 5
all 83
imp 84 5
imp 85 5
imp 79 86
imp 87 5
+ 0 3
s 89
+ 90 1
s 46
* 92 55
s 93
= 91 94
imp 95 5
all 96
imp 97 5
* 1 94
+ 99 89
= 62 100
imp 101 5
all 102
imp 103 5
imp 104 5
imp 98 105
imp 106 5
imp 88 107
imp 71 108
imp 52 109
all 110
all 111
all 112
s 55
+ 114 1
v n6
s 116
* 117 3
s 118
= 115 119
imp 120 5
all 121
imp 122 5
* 1 119
+ 124 55
= 0 125
imp 126 5
all 127
imp 128 5
imp 129 5
imp 123 130
imp 131 5
imp 132 5
imp 113 133
imp 134 5
imp 135 5
imp 43 136
imp 137 5
imp 138 5
imp 26 139
imp 140 5
imp 141 5
all 142
imp 143 5
imp 144 5
all 145
imp 146 5
v n8
= 47 148
imp 149 5
all 150
imp 151 5
imp 152 109
all 153
all 154
all 155
+ 45 1
s 62
* 158 3
s 159
= 157 160
imp 161 5
all 162
imp 163 5
* 1 160
+ 165 44
= 0 166
imp 167 5
all 168
imp 169 5
imp 170 5
imp 164 171
imp 172 5
imp 173 5
imp 156 174
imp 175 5
imp 176 5
imp 43 177
imp 178 5
imp 179 5
imp 26 180
imp 181 5
imp 182 5
all 183
imp 184 5
imp 185 5
all 186
imp 187 5
imp 188 8
imp 147 189
all 190
all 191
imp 8 192
all 193
all 194"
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
imp 356 89
imp 418 801
imp 802 89
imp 803 89
imp 373 804
imp 805 89
imp 806 89
imp 356 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 373 89
imp 456 816
imp 817 89
imp 818 89
imp 373 819
imp 820 89
imp 821 89
imp 356 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
= 341 17
imp 831 89
all 832
imp 833 89
= 341 5
imp 835 89
all 836
imp 837 89
= 341 69
imp 839 89
all 840
imp 841 89
imp 838 842
imp 834 843
all 844
all 845
* 112 1
= 847 17
imp 848 89
all 849
imp 850 89
= 847 69
imp 852 89
all 853
imp 854 89
imp 851 855
all 856
all 857
all 858
imp 173 108
all 860
all 861
= 25 69
imp 863 89
all 864
imp 865 89
imp 838 866
all 867
all 868
= 8 112
imp 870 89
all 871
imp 872 89
= 59 17
imp 874 89
all 875
imp 876 89
imp 873 877
imp 838 878
all 879
imp 121 89
imp 880 881
imp 882 89
imp 883 89
imp 838 884
imp 885 89
imp 886 89
all 887
imp 888 89
all 889
all 890
imp 838 197
all 892
* 5 5
* 5 894
s 895
= 58 896
imp 897 89
all 898
imp 899 89
imp 838 900
all 901
* 112 17
* 903 59
* 148 70
= 904 905
all 906
all 907
all 908
all 909
= 341 127
imp 911 89
all 912
imp 913 89
= 8 127
imp 915 89
all 916
imp 917 89
= 59 225
imp 919 89
all 920
imp 921 89
imp 918 922
imp 838 923
all 924
= 25 112
imp 926 89
all 927
imp 928 89
* 168 225
s 930
* 931 5
* 246 225
s 933
* 934 1
s 935
= 932 936
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 219 943
imp 929 944
imp 925 945
imp 914 946
all 947
all 948
all 949
all 950
s 70
* 5 952
+ 953 1
* 17 954
s 955
s 69
* 957 952
= 956 958
all 959
all 960
all 961
= 59 112
imp 963 89
all 964
imp 965 89
imp 204 966
imp 838 967
all 968
= 7 112
imp 970 89
all 971
imp 972 89
* 6 127
s 974
* 975 1
* 308 17
s 977
= 976 978
imp 979 89
all 980
imp 981 89
imp 973 982
all 983
imp 984 89
all 985
imp 986 89
imp 969 987
imp 834 988
all 989
all 990
s 251
+ 903 5
* 992 993
+ 17 994
* 1 993
+ 996 17
* 997 246
+ 998 5
= 995 999
all 1000
all 1001
all 1002
all 1003
* 308 1
= 1005 5
imp 1006 89
all 1007
imp 1008 89
+ 225 5
= 1010 314
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 312 1015
imp 1016 89
imp 1009 1017
imp 321 1018
all 1019
all 1020
all 1021
all 1022
all 1023
= 341 112
imp 1025 89
all 1026
imp 1027 89
= 59 127
imp 1029 89
all 1030
imp 1031 89
imp 873 1032
imp 838 1033
all 1034
= 5 314
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 312 1040
imp 1041 89
= 169 225
imp 1043 89
all 1044
imp 1045 89
* 168 567
s 1047
= 7 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 5
= 515 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
= 112 1054
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1052 1066
imp 1067 89
imp 1061 1068
imp 1046 1069
all 1070
all 1071
imp 1072 89
imp 1042 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 873 1078
imp 1035 1079
imp 1028 1080
all 1081
all 1082
all 1083
all 1084
imp 292 918
all 1086
all 1087
all 1088
all 1089
= 128 5
imp 1091 89
all 1092
imp 1093 89
* 168 127
s 1095
= 7 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 5
= 112 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
imp 1061 1109
imp 1046 1110
all 1111
all 1112
imp 1113 89
all 1114
imp 1115 89
imp 1094 1116
imp 880 1117
imp 838 1118
all 1119
all 1120
all 1121
all 1122
s 231
= 419 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 112
= 17 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
= 169 567
imp 1138 89
all 1139
imp 1140 89
* 168 515
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 5
= 655 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
imp 1156 292
imp 1141 1157
all 1158
all 1159
imp 1160 89
imp 1137 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
all 1169
all 1170
all 1171
all 1172
* 168 655
s 1174
= 7 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 5
= 558 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 1061
imp 1046 1189
all 1190
all 1191
= 169 112
imp 1193 89
all 1194
imp 1195 89
= 225 1102
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1100 1201
imp 1202 89
imp 1203 1061
imp 1196 1204
imp 1192 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
= 375 516
imp 1214 89
all 1215
imp 1216 89
imp 1217 414
all 1218
all 1219
all 1220
* 526 5
s 1222
= 419 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 112
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1221 1237
imp 1238 89
imp 1239 89
imp 373 1240
imp 1241 89
imp 1242 89
imp 356 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
s 725
= 375 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 414
all 1257
all 1258
all 1259
+ 112 127
s 1261
+ 1262 1
s 734
* 1264 5
s 1265
= 1263 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 1261
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1260 1280
imp 1281 89
imp 1282 89
imp 373 1283
imp 1284 89
imp 1285 89
imp 356 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 720 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1251 1300
all 1301
all 1302
imp 1251 89
all 1304
imp 1305 89
all 1306
= 375 515
imp 1308 89
all 1309
imp 1310 89
imp 1311 414
all 1312
all 1313
all 1314
imp 1137 89
imp 1315 1316
imp 1317 89
imp 1318 89
imp 373 1319
imp 1320 89
imp 1321 89
imp 356 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
all 1333
+ 127 112
s 1335
+ 1336 1
= 1337 1266
imp 1338 89
all 1339
imp 1340 89
+ 1271 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 1260 1350
imp 1351 89
imp 1352 89
imp 373 1353
imp 1354 89
imp 1355 89
imp 356 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 791 1364
imp 693 1365
all 1366
all 1367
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
imp 791 108
imp 693 1473
all 1474
all 1475
all 1476
+ 558 515
= 375 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 414
all 1483
all 1484
all 1485
+ 567 127
s 1487
* 1488 5
s 1489
= 419 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 112
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1486 1504
imp 1505 89
imp 1506 89
imp 373 1507
imp 1508 89
imp 1509 89
imp 356 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 121
all 1519
all 1520
imp 1330 1521
all 1522
all 1523
imp 720 108
imp 598 1525
imp 132 1526
all 1527
all 1528
all 1529
all 1530
+ 225 1
= 1532 127
imp 1533 89
all 1534
imp 1535 89
v n10
= 375 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 414
all 1542
all 1543
all 1544
* 516 5
s 1546
= 1370 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 225
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1545 1561
imp 1562 89
imp 1563 89
imp 373 1564
imp 1565 89
imp 1566 89
imp 356 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
= 419 570
imp 1576 89
all 1577
imp 1578 89
+ 575 112
= 17 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1579 1585
imp 1586 89
imp 1587 89
imp 566 1588
imp 1589 89
imp 1590 89
imp 373 1591
imp 1592 89
imp 1593 89
imp 356 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 121
imp 1575 1603
imp 1536 1604
+ 567 1
= 1606 225
imp 1607 89
all 1608
imp 1609 89
v n11
= 375 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 414
all 1616
all 1617
all 1618
* 725 5
s 1620
= 224 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 127
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1619 1635
imp 1636 89
imp 1637 89
imp 373 1638
imp 1639 89
imp 1640 89
imp 356 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
= 419 1547
imp 1650 89
all 1651
imp 1652 89
+ 1552 112
= 17 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 1661 89
imp 1545 1662
imp 1663 89
imp 1664 89
imp 373 1665
imp 1666 89
imp 1667 89
imp 356 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 108
imp 1649 1677
imp 1610 1678
all 1679
+ 515 1
= 1681 112
imp 1682 89
all 1683
imp 1684 89
v n12
= 375 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 414
all 1691
all 1692
all 1693
* 599 5
s 1695
= 224 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 127
= 17 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
imp 1709 89
imp 1694 1710
imp 1711 89
imp 1712 89
imp 373 1713
imp 1714 89
imp 1715 89
imp 356 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 1525
imp 1685 1725
all 1726
all 1727
hyp
spec 1530 112 1729
spec 1728 17 1730
spec 1680 5 1731
spec 1605 1 1732
mp 132 1733 1729
mp 598 1734 1729
mp 720 1735 1729
intro 1736
intro 1737
gen 1738
gen 1739
intro 1740
gen 1741
gen 1742
intro 1743
+ 1537 567
= 375 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 414
all 1750
all 1751
all 1752
+ 515 112
s 1754
* 1755 5
s 1756
= 224 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 127
= 17 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
imp 1770 89
imp 1753 1771
imp 1772 89
imp 1773 89
imp 373 1774
imp 1775 89
imp 1776 89
imp 356 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 1611 515
= 375 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 414
all 1791
all 1792
all 1793
+ 655 127
s 1795
* 1796 5
s 1797
= 419 1798
imp 1799 89
all 1800
imp 1801 89
* 1 1798
+ 1803 112
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1802 1809
imp 1810 89
imp 1811 89
imp 1794 1812
imp 1813 89
imp 1814 89
imp 373 1815
imp 1816 89
imp 1817 89
imp 356 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 1094
+ 1686 515
= 375 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 414
all 1833
all 1834
all 1835
+ 558 127
s 1837
* 1838 5
s 1839
= 419 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 112
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1836 1854
imp 1855 89
imp 1856 89
imp 373 1857
imp 1858 89
imp 1859 89
imp 356 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
= 1532 5
imp 1869 89
all 1870
imp 1871 89
imp 1868 1872
all 1873
= 419 1621
imp 1875 89
all 1876
imp 1877 89
+ 1626 112
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
imp 1886 89
imp 1619 1887
imp 1888 89
imp 1889 89
imp 373 1890
imp 1891 89
imp 1892 89
imp 356 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
v n13
+ 1902 515
= 375 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 414
all 1908
all 1909
all 1910
+ 1537 127
s 1912
* 1913 5
s 1914
= 419 1915
imp 1916 89
all 1917
imp 1918 89
* 1 1915
+ 1920 112
= 17 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1919 1926
imp 1927 89
imp 1928 89
imp 1911 1929
imp 1930 89
imp 1931 89
imp 373 1932
imp 1933 89
imp 1934 89
imp 356 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 121
all 1944
all 1945
imp 1901 1946
spec 1523 127 1729
spec 1947 17 1948
mp 1575 1949 1729
spec 1874 1 1950
spec 1827 5 1951
= 375 567
imp 1953 89
all 1954
imp 1955 89
imp 1956 414
all 1957
all 1958
all 1959
* 246 5
s 1961
= 1370 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 225
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1960 1976
imp 1977 89
imp 1978 89
imp 373 1979
imp 1980 89
imp 1981 89
imp 356 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
= 1 1010
refl 128
law 1992
subst 1991 128 112 1729 1993
subst 1990 112 128 1994 1729
mp 1785 1952 1995
mp 117 1729 1996
intro 1997
gen 1998
mp 131 1729 1999
intro 2000
dne 2001
intro 2002
intro 2003
intro 2004
gen 2005
gen 2006
gen 2007
gen 2008
mp 1531 1744 2009
intro 2010
+ 558 516
= 375 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 414
all 2017
all 2018
all 2019
+ 567 223
s 2021
* 2022 5
s 2023
= 419 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 112
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2020 2038
imp 2039 89
imp 2040 89
imp 373 2041
imp 2042 89
imp 2043 89
imp 356 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 121
all 2053
imp 1520 2054
all 2055
+ 655 0
= 375 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 414
all 2062
all 2063
all 2064
+ 225 0
s 2066
* 2067 5
s 2068
= 419 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 112
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
imp 2082 89
imp 2065 2083
imp 2084 89
imp 2085 89
imp 373 2086
imp 2087 89
imp 2088 89
imp 356 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 108
all 2098
ind 1520
= 17 1
imp 2101 121
spec 110 5 1729
spec 2102 1 2103
imp 1602 2101
imp 1397 2105
= 224 1547
imp 2107 89
all 2108
imp 2109 89
+ 1552 127
= 17 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2110 2116
imp 2117 89
imp 2118 89
imp 1545 2119
imp 2120 89
imp 2121 89
imp 373 2122
imp 2123 89
imp 2124 89
imp 356 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 1676 104
imp 2133 2134
all 2135
spec 724 17 1729
spec 2136 5 2137
spec 2106 1 2138
mp 693 2139 1729
= 224 1962
imp 2141 89
all 2142
imp 2143 89
+ 1967 127
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 89
imp 1960 2153
imp 2154 89
imp 2155 89
imp 373 2156
imp 2157 89
imp 2158 89
imp 356 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
+ 17 0
add0 17
law 2169
subst 2167 2168 17 2170 1729
mp 720 2140 2171
mp 104 2104 2172
intro 2173
gen 2174
mp 2099 2100 2175
+ 1537 655
= 375 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 414
all 2182
all 2183
all 2184
+ 515 225
s 2186
* 2187 5
s 2188
= 419 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 112
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2185 2203
imp 2204 89
imp 2205 89
imp 373 2206
imp 2207 89
imp 2208 89
imp 356 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
spec 1333 135 1729
= 128 17
imp 2221 89
all 2222
imp 2223 89
= 1532 17
imp 2225 89
all 2226
imp 2227 89
imp 108 1872
imp 2228 2229
= 1606 17
imp 2231 89
all 2232
imp 2233 89
= 1606 5
imp 2235 89
all 2236
imp 2237 89
imp 108 2238
imp 2234 2239
all 2240
spec 125 112 1729
spec 2241 1 2242
spec 2230 5 2243
+ 1611 558
= 375 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 414
all 2250
all 2251
all 2252
+ 655 567
s 2254
* 2255 5
s 2256
= 419 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 112
= 17 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
imp 2270 89
imp 2253 2271
imp 2272 89
imp 2273 89
imp 373 2274
imp 2275 89
imp 2276 89
imp 356 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 1872
spec 2286 1 1729
mp 2217 2287 1729
mp 1094 2244 2288
s 2177
= 375 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 414
all 2295
all 2296
all 2297
s 2187
* 2299 5
s 2300
= 224 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 127
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
imp 2314 89
imp 2298 2315
imp 2316 89
imp 2317 89
imp 373 2318
imp 2319 89
imp 2320 89
imp 356 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
= 224 2257
imp 2330 89
all 2331
imp 2332 89
+ 2262 127
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 89
imp 2253 2342
imp 2343 89
imp 2344 89
imp 373 2345
imp 2346 89
imp 2347 89
imp 356 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
s 2245
= 375 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 414
all 2362
all 2363
all 2364
s 2255
* 2366 5
s 2367
= 419 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 112
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
imp 2381 89
imp 2365 2382
imp 2383 89
imp 2384 89
imp 373 2385
imp 2386 89
imp 2387 89
imp 356 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 108
imp 2356 2397
+ 1686 1537
= 375 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 414
all 2404
all 2405
all 2406
s 1478
* 2408 5
s 2409
= 224 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 127
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
imp 2423 89
imp 2407 2424
imp 2425 89
imp 2426 89
imp 373 2427
imp 2428 89
imp 2429 89
imp 356 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
s 2399
= 375 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 414
all 2444
all 2445
all 2446
s 2408
* 2448 5
s 2449
= 419 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 112
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 2463 89
imp 2447 2464
imp 2465 89
imp 2466 89
imp 373 2467
imp 2468 89
imp 2469 89
imp 356 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 108
imp 2438 2479
all 2480
spec 1476 133 1729
spec 2481 1 2482
spec 2398 5 2483
mp 2217 2484 1729
+ 127 168
s 133
+ 225 246
= 2488 1
+ 17 127
+ 51 2490
+ 225 112
s 2492
= 1 2493
= 2493 1
+ 2490 51
+ 112 225
+ 2497 51
= 2498 1
+ 51 127
+ 17 2500
+ 112 341
+ 51 113
= 2502 2503
+ 127 8
+ 5 128
= 2505 2506
all 2507
spec 34 17 1729
spec 2508 51 2509
spec 2504 127 2510
+ 127 51
+ 17 2512
+ 225 51
+ 112 2514
= 2515 113
+ 1 225
= 1532 2517
spec 15 127 1729
spec 2518 51 2519
refl 2513
law 2521
subst 2516 2512 2500 2520 2522
+ 2497 1
+ 112 1532
= 2524 2525
+ 127 5
+ 2527 1
= 2528 2505
all 2529
spec 23 17 1729
spec 2530 127 2531
spec 2526 51 2532
subst 2499 2513 2501 2523 2533
subst 2499 2501 2491 2511 2534
s 2490
= 1 2498
+ 2490 0
s 2538
+ 2497 0
s 2540
= 2541 193
add0 2490
law 2543
refl 2539
law 2545
subst 2542 2538 2490 2544 2546
addS 2490 0
law 2548
subst 2499 2539 2536 2547 2549
refl 2496
law 2551
subst 2537 2496 2536 2550 2552
= 2493 193
spec 2518 17 2519
refl 2487
law 2556
subst 2554 133 2490 2555 2557
subst 2495 2536 2496 2553 2558
subst 2495 2496 2491 2535 2559
subst 2494 2487 2491 2560 2557
+ 51 17
+ 127 2562
+ 51 112
+ 225 2564
= 2565 1
+ 51 133
+ 51 2492
= 2568 341
refl 2567
law 2570
subst 2569 133 2490 2555 2571
+ 225 341
+ 51 1532
= 2573 2574
+ 567 8
+ 5 1606
= 2576 2577
all 2578
spec 34 127 1729
spec 2579 51 2580
spec 2575 17 2581
subst 2566 2567 2491 2572 2582
= 2488 1532
= 246 1
+ 17 51
+ 1 112
= 113 2587
spec 15 17 1729
spec 2588 51 2589
+ 112 51
= 1 2591
= 2591 1
s 2168
+ 112 0
s 2595
= 2596 193
refl 2594
law 2598
subst 2597 2168 17 2170 2599
addS 17 0
law 2601
subst 2593 2594 168 2600 2602
refl 2586
law 2604
subst 2592 2586 168 2603 2605
subst 2585 2586 2562 2590 2606
refl 2486
law 2608
subst 2584 168 2562 2607 2609
subst 2489 2563 2491 2583 2610
subst 2489 2491 2487 2561 2611
subst 1990 2486 2487 2612 1729
mp 2329 2485 2613
mp 204 2289 2614
mp 2224 1729 2615
intro 2616
gen 2617
mp 2219 2220 2618
intro 2619
dne 2620
intro 2621
gen 2622
intro 2623
gen 2624
mp 2056 2176 2625
intro 2626
gen 2627
gen 2628
mp 1524 2011 2629
intro 2630
= 17 0
imp 2632 89
= 112 193
imp 2634 89
all 2635
spec 198 17 1729
mp 2633 2637 1729
spec 1333 1 1729
spec 130 1 1729
= 2527 1
= 1 112
= 1370 529
imp 2643 89
all 2644
imp 2645 89
+ 534 225
= 17 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
imp 2654 89
imp 525 2655
imp 2656 89
imp 2657 89
imp 373 2658
imp 2659 89
imp 2660 89
imp 356 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
+ 568 1
= 2670 1223
imp 2671 89
all 2672
imp 2673 89
+ 1228 567
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 1221 2683
imp 2684 89
imp 2685 89
imp 373 2686
imp 2687 89
imp 2688 89
imp 356 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
+ 516 1
= 2698 736
imp 2699 89
all 2700
imp 2701 89
+ 741 515
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2702 2708
imp 2709 89
imp 2710 89
imp 733 2711
imp 2712 89
imp 2713 89
imp 373 2714
imp 2715 89
imp 2716 89
imp 356 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
= 419 1266
imp 2726 89
all 2727
imp 2728 89
+ 1271 112
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2729 2735
imp 2736 89
imp 2737 89
imp 1260 2738
imp 2739 89
imp 2740 89
imp 373 2741
imp 2742 89
imp 2743 89
imp 356 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
+ 5 127
= 1 2753
imp 2752 2754
imp 2725 2755
imp 693 2756
s 1537
= 375 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 414
all 2763
all 2764
all 2765
* 517 5
s 2767
= 224 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 127
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2781 89
imp 2766 2782
imp 2783 89
imp 2784 89
imp 373 2785
imp 2786 89
imp 2787 89
imp 356 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
s 2758
= 375 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 414
all 2802
all 2803
all 2804
s 517
* 2806 5
s 2807
= 419 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 112
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 89
imp 2805 2822
imp 2823 89
imp 2824 89
imp 373 2825
imp 2826 89
imp 2827 89
imp 356 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 1465
imp 2796 2837
imp 1575 2838
all 2839
all 2840
spec 1471 5 1729
spec 2841 1 2842
spec 1469 112 2843
spec 2757 17 2844
mp 1330 2845 1729
= 2698 1962
imp 2847 89
all 2848
imp 2849 89
+ 1967 515
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 89
imp 1960 2859
imp 2860 89
imp 2861 89
imp 373 2862
imp 2863 89
imp 2864 89
imp 356 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
subst 2873 127 6 1729 1729
mp 2697 2846 2874
= 2670 1962
imp 2876 89
all 2877
imp 2878 89
+ 1967 567
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2879 2885
imp 2886 89
imp 2887 89
imp 1960 2888
imp 2889 89
imp 2890 89
imp 373 2891
imp 2892 89
imp 2893 89
imp 356 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
s 6
= 226 193
refl 223
law 2905
subst 2904 127 6 1729 2906
subst 2902 223 2903 2907 1729
mp 2669 2875 2908
refl 17
law 2910
subst 2642 17 2587 2909 2911
+ 1 127
= 128 2913
spec 15 112 1729
spec 2914 1 2915
subst 2641 2587 17 2912 2916
mp 114 2640 2917
intro 2918
mp 132 1729 2919
intro 2920
gen 2921
mp 1332 2639 2922
intro 2923
dne 2924
mp 117 1729 2925
intro 2926
gen 2927
mp 2636 2638 2928
intro 2929
dne 2930
mp 108 1729 2931
intro 2932
= 1 17
= 224 343
imp 2935 89
all 2936
imp 2937 89
+ 348 127
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2938 2944
imp 2945 89
imp 2946 89
imp 418 2947
imp 2948 89
imp 2949 89
imp 373 2950
imp 2951 89
imp 2952 89
imp 356 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
spec 447 5 1729
subst 1990 17 0 1729 1729
mp 2961 2962 2963
refl 5
law 2965
subst 2934 5 0 2964 2966
spec 97 1 1729
subst 204 0 5 2967 2968
mp 108 1729 2969
intro 2970
mp 2633 2933 2971
intro 2972
dne 2973
intro 2974
intro 2975
gen 2976
gen 2977
gen 2978
mp 1477 2631 2979
intro 2980
+ 225 127
s 2982
+ 2983 1
= 2984 1436
imp 2985 89
all 2986
imp 2987 89
+ 1441 2982
= 17 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2988 2994
imp 2995 89
imp 2996 89
imp 1433 2997
imp 2998 89
imp 2999 89
imp 373 3000
imp 3001 89
imp 3002 89
imp 356 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 224 2808
imp 3012 89
all 3013
imp 3014 89
+ 2813 127
= 17 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3015 3021
imp 3022 89
imp 3023 89
imp 2805 3024
imp 3025 89
imp 3026 89
imp 373 3027
imp 3028 89
imp 3029 89
imp 356 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 2836 104
imp 3038 3039
s 1611
s 3041
= 375 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 414
all 3047
all 3048
all 3049
s 1252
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
= 419 3053
imp 3082 89
all 3083
imp 3084 89
+ 3058 112
= 17 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 89
imp 3050 3094
imp 3095 89
imp 3096 89
imp 373 3097
imp 3098 89
imp 3099 89
imp 356 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 104
imp 3081 3109
all 3110
spec 724 374 1729
spec 3111 1 3112
spec 3040 18 3113
mp 1464 3114 1729
= 2670 1547
imp 3116 89
all 3117
imp 3118 89
+ 1552 567
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 1545 3128
imp 3129 89
imp 3130 89
imp 373 3131
imp 3132 89
imp 3133 89
imp 356 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
= 419 2768
imp 3143 89
all 3144
imp 3145 89
+ 2773 112
= 17 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3146 3152
imp 3153 89
imp 3154 89
imp 2766 3155
imp 3156 89
imp 3157 89
imp 373 3158
imp 3159 89
imp 3160 89
imp 356 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
+ 567 112
s 3170
+ 3171 1
= 3172 2808
imp 3173 89
all 3174
imp 3175 89
+ 2813 3170
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 89
imp 2805 3185
imp 3186 89
imp 3187 89
imp 373 3188
imp 3189 89
imp 3190 89
imp 356 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3169 3199
imp 3142 3200
= 375 3041
imp 3202 89
all 3203
imp 3204 89
imp 3205 414
all 3206
all 3207
all 3208
* 1252 5
s 3210
= 419 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 112
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
imp 3224 89
imp 3209 3225
imp 3226 89
imp 3227 89
imp 373 3228
imp 3229 89
imp 3230 89
imp 356 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
= 1337 3053
imp 3240 89
all 3241
imp 3242 89
+ 3058 1335
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
imp 3251 89
imp 3050 3252
imp 3253 89
imp 3254 89
imp 373 3255
imp 3256 89
imp 3257 89
imp 356 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3239 3266
imp 1649 3267
all 3268
spec 1368 112 1729
spec 3269 17 3270
spec 3201 5 3271
mp 1397 3272 1729
mp 1424 3273 1729
mp 3011 3115 3274
intro 3275
intro 3276
intro 3277
gen 3278
gen 3279
gen 3280
gen 3281
mp 1472 2981 3282
intro 3283
= 1263 1436
imp 3285 89
all 3286
imp 3287 89
+ 1441 1261
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3288 3294
imp 3295 89
imp 3296 89
imp 1433 3297
imp 3298 89
imp 3299 89
imp 373 3300
imp 3301 89
imp 3302 89
imp 356 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 1602 3312
imp 3313 89
imp 3314 89
all 3315
= 1263 2808
imp 3317 89
all 3318
imp 3319 89
+ 2813 1261
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3320 3326
imp 3327 89
imp 3328 89
imp 2805 3329
imp 3330 89
imp 3331 89
imp 373 3332
imp 3333 89
imp 3334 89
imp 356 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 1676 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 638 3349
spec 1302 17 1729
spec 3350 1 3351
mp 791 3352 1729
s 2497
+ 3354 1
= 3355 2808
imp 3356 89
all 3357
imp 3358 89
+ 2813 2497
= 17 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3359 3365
imp 3366 89
imp 3367 89
imp 2805 3368
imp 3369 89
imp 3370 89
imp 373 3371
imp 3372 89
imp 3373 89
imp 356 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 1901 104
imp 1649 3383
all 3384
spec 724 112 1729
spec 3385 1 3386
spec 2135 17 3387
mp 1602 1729 1729
intro 3389
intro 3390
mp 3313 1729 3391
intro 3392
dne 3393
mp 1602 3388 3394
mp 1397 3395 1729
mp 3311 1729 1729
intro 3397
intro 3398
mp 3313 1729 3399
intro 3400
dne 3401
subst 3382 1 17 3396 3402
mp 3011 1729 3403
intro 3404
gen 3405
mp 3316 3353 3406
intro 3407
dne 3408
intro 3409
intro 3410
gen 3411
gen 3412
gen 3413
mp 1369 3284 3414
intro 3415
imp 1333 1306
all 3417
imp 446 89
all 3419
imp 3420 89
ind 1333
spec 3419 0 1729
mp 815 3423 1729
intro 3424
mp 3421 3422 3425
spec 1306 1 1729
intro 3427
gen 3428
mp 3418 3426 3429
mp 1334 3416 3430
intro 3431
imp 557 89
all 3433
imp 3434 89
imp 1306 3435
all 3436
imp 483 89
all 3438
imp 3439 89
ind 1306
spec 3438 51 1729
mp 830 3442 1729
intro 3443
mp 3440 3441 3444
imp 2752 89
all 3446
imp 3447 89
imp 3316 89
imp 791 3449
spec 1302 5 1729
spec 3450 1 3451
mp 1251 3452 1729
imp 1464 89
all 3454
imp 3455 89
spec 3454 13 1729
mp 1294 1729 1729
intro 3458
intro 3459
mp 1296 1729 3460
intro 3461
dne 3462
mp 1294 3457 3463
intro 3464
mp 3456 1729 3465
intro 3466
gen 3467
mp 1299 3453 3468
intro 3469
dne 3470
mp 3448 1729 3471
intro 3472
gen 3473
mp 1305 1729 3474
intro 3475
dne 3476
intro 3477
gen 3478
mp 3437 3445 3479
mp 1307 3432 3480
intro 3481
= 3355 1436
imp 3483 89
all 3484
imp 3485 89
+ 1441 2497
= 17 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3486 3492
imp 3493 89
imp 3494 89
imp 1433 3495
imp 3496 89
imp 3497 89
imp 373 3498
imp 3499 89
imp 3500 89
imp 356 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 1602 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
+ 112 567
s 3516
+ 3517 1
= 3518 2808
imp 3519 89
all 3520
imp 3521 89
+ 2813 3516
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3522 3528
imp 3529 89
imp 3530 89
imp 2805 3531
imp 3532 89
imp 3533 89
imp 373 3534
imp 3535 89
imp 3536 89
imp 356 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 1676 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
* 226 17
s 3552
= 7 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 5
= 112 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
imp 3566 89
all 3567
= 225 285
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 283 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
all 3578
spec 513 5 1729
spec 3579 1 3580
spec 511 112 3581
+ 112 515
s 3583
+ 3584 1
= 3585 3053
imp 3586 89
all 3587
imp 3588 89
+ 3058 3583
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 3050 3598
imp 3599 89
imp 3600 89
imp 373 3601
imp 3602 89
imp 3603 89
imp 356 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 1901 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
spec 3616 1 1729
= 127 349
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 347 3624
imp 3625 89
= 127 366
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 364 3631
imp 3632 89
= 515 314
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 312 3638
imp 3639 89
= 515 387
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 385 3645
imp 3646 89
= 515 405
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 403 3652
imp 3653 89
imp 3647 3654
imp 3640 3655
imp 562 3656
all 3657
all 3658
all 3659
= 169 570
imp 3661 89
all 3662
imp 3663 89
+ 575 17
= 127 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3672 89
imp 3660 3673
imp 3674 89
imp 3675 89
imp 3633 3676
imp 3677 89
imp 3678 89
imp 3626 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
spec 1674 17 1729
* 51 17
s 3686
= 341 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 0
= 112 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
* 357 17
s 3701
= 358 3702
imp 3703 89
all 3704
imp 3705 89
* 1 3702
+ 3707 51
= 112 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
= 169 934
imp 3716 89
all 3717
imp 3718 89
* 1 934
+ 3720 17
= 567 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
* 374 225
s 3729
= 7 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 5
= 567 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
* 397 225
s 3744
= 396 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 18
= 567 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
imp 3743 3758
imp 3728 3759
imp 659 3760
all 3761
all 3762
all 3763
imp 3764 3567
imp 3765 89
imp 3766 89
imp 3715 3767
imp 3768 89
imp 3769 89
imp 3700 3770
imp 3771 89
spec 3682 5 1729
mp 3700 1729 1729
mp 3715 1729 1729
+ 526 1
= 3776 599
imp 3777 89
all 3778
imp 3779 89
* 223 567
s 3781
= 419 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 112
= 515 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
* 526 567
s 3796
= 7 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 5
= 515 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
s 135
+ 3811 1
* 527 567
s 3813
= 3812 3814
imp 3815 89
all 3816
imp 3817 89
* 1 3814
+ 3819 135
= 515 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3818 3825
imp 3826 89
imp 3810 3827
imp 3795 3828
imp 3780 3829
+ 734 1
= 3831 2758
imp 3832 89
all 3833
imp 3834 89
* 226 515
s 3836
= 169 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 17
= 655 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
* 734 515
s 3851
= 7 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 5
= 655 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
* 1264 515
s 3866
= 396 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 18
= 655 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3865 3880
imp 3850 3881
imp 3835 3882
all 3883
* 246 655
s 3885
= 169 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 17
= 558 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
* 374 655
s 3900
= 7 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 5
= 558 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
* 397 655
s 3915
= 396 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 18
= 558 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
imp 3914 3929
imp 3899 3930
imp 3205 3931
all 3932
all 3933
spec 3934 17 1729
spec 3884 5 3935
spec 3830 1 3936
+ 655 1
= 3938 725
imp 3939 89
all 3940
imp 3941 89
= 3776 558
imp 3943 89
all 3944
imp 3945 89
+ 558 1
= 3947 5
imp 3948 89
all 3949
imp 3950 89
= 3776 5
imp 3952 89
all 3953
imp 3954 89
imp 3951 3955
imp 3946 3956
= 3831 17
imp 3958 89
all 3959
imp 3960 89
= 3831 5
imp 3962 89
all 3963
imp 3964 89
imp 108 3965
imp 3961 3966
all 3967
s 168
spec 125 3969 1729
spec 3968 515 3970
spec 3957 516 3971
mp 659 3972 1729
spec 102 515 1729
mp 3942 3973 3974
mp 729 3937 3975
mp 3728 3976 1729
mp 3743 3977 1729
intro 3978
intro 3979
intro 3980
gen 3981
gen 3982
gen 3983
mp 3764 1729 3984
mp 3566 3985 1729
intro 3986
mp 3766 3775 3987
intro 3988
mp 3769 3774 3989
intro 3990
mp 3772 3773 3991
intro 3992
mp 3684 3685 3993
intro 3994
mp 1676 1729 3995
= 169 1425
imp 3997 89
all 3998
imp 3999 89
imp 1061 292
imp 4000 4001
all 4002
all 4003
imp 4004 89
imp 3530 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
= 169 2797
imp 4013 89
all 4014
imp 4015 89
imp 4016 1157
all 4017
all 4018
imp 4019 89
imp 3093 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 1188 292
imp 1141 4029
all 4030
all 4031
imp 4032 89
imp 1137 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
all 4041
= 1537 1149
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 1147 4047
imp 4048 89
imp 4049 292
imp 1141 4050
all 4051
all 4052
imp 4053 89
imp 1137 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
all 4062
all 4063
spec 1172 17 1729
spec 4064 5 4065
spec 4042 526 4066
spec 4028 2587 4067
+ 127 515
s 4069
+ 4070 1
= 4071 3053
imp 4072 89
all 4073
imp 4074 89
+ 3058 4069
= 17 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 89
imp 3050 4084
imp 4085 89
imp 4086 89
imp 373 4087
imp 4088 89
imp 4089 89
imp 356 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
s 1686
s 4099
= 375 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 414
all 4105
all 4106
all 4107
+ 225 655
s 4109
+ 4110 1
s 1425
* 4112 5
s 4113
= 4111 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 4109
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 89
imp 4108 4128
imp 4129 89
imp 4130 89
imp 373 4131
imp 4132 89
imp 4133 89
imp 356 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 112 349
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 347 4147
imp 4148 89
= 112 366
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 364 4154
imp 4155 89
= 567 314
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 312 4161
imp 4162 89
= 567 387
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 385 4168
imp 4169 89
= 567 405
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 403 4175
imp 4176 89
imp 4170 4177
imp 4163 4178
imp 3046 4179
all 4180
all 4181
all 4182
= 112 4076
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4075 4188
imp 4189 89
imp 4190 89
imp 4183 4191
imp 4192 89
imp 4193 89
imp 4156 4194
imp 4195 89
imp 4196 89
imp 4149 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
spec 4140 5 1729
spec 4200 1 1729
* 51 127
s 4205
= 341 4206
imp 4207 89
all 4208
imp 4209 89
* 1 4206
+ 4211 0
= 225 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4210 4217
imp 4218 89
= 341 517
imp 4220 89
all 4221
imp 4222 89
= 341 1252
imp 4224 89
all 4225
imp 4226 89
* 51 225
s 4228
= 7 4229
imp 4230 89
all 4231
imp 4232 89
* 1 4229
+ 4234 5
= 567 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
= 7 3687
imp 4243 89
all 4244
imp 4245 89
+ 3692 5
= 112 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4246 4252
imp 4253 89
imp 4242 4254
imp 4227 4255
spec 4003 0 1729
spec 4256 0 4257
spec 490 568 1729
mp 4223 4258 4259
mp 4219 4260 1729
mp 356 1729 4261
* 357 127
s 4263
= 358 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 51
= 225 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
= 358 517
imp 4278 89
all 4279
imp 4280 89
= 358 1252
imp 4282 89
all 4283
imp 4284 89
* 357 225
s 4286
= 7 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 5
= 567 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
= 7 3702
imp 4301 89
all 4302
imp 4303 89
+ 3707 5
= 112 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4304 4310
imp 4311 89
imp 4300 4312
imp 4285 4313
spec 4003 51 1729
spec 4314 51 4315
= 341 516
imp 4317 89
all 4318
imp 4319 89
= 358 6
imp 4321 89
all 4322
imp 4323 89
imp 838 4324
spec 175 51 1729
spec 4325 568 4326
spec 490 567 1729
mp 4320 4327 4328
mp 4281 4316 4329
mp 4277 4330 1729
mp 373 1729 4331
= 17 558
imp 4333 89
* 397 515
s 4335
= 396 4336
imp 4337 89
all 4338
imp 4339 89
* 1 4336
+ 4341 18
= 655 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4340 4347
imp 4348 89
+ 397 1
= 4350 2797
imp 4351 89
all 4352
imp 4353 89
+ 527 1
= 4355 3042
imp 4356 89
all 4357
imp 4358 89
* 527 655
s 4360
= 7 4361
imp 4362 89
all 4363
imp 4364 89
* 1 4361
+ 4366 5
= 558 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4365 4372
imp 4373 89
* 527 225
s 4375
= 7 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 5
= 567 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
imp 4374 4389
imp 4359 4390
= 169 4100
imp 4392 89
all 4393
imp 4394 89
* 168 558
s 4396
= 7 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 5
= 1537 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
imp 4410 1061
imp 4395 4411
all 4412
spec 4413 3969 1729
spec 4391 8 4414
= 4355 6
imp 4416 89
all 4417
imp 4418 89
imp 3955 4419
spec 175 3969 1729
spec 4420 599 4421
mp 2762 4422 1729
mp 4354 4415 4423
* 374 515
s 4425
= 7 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 5
= 655 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
* 246 515
s 4440
= 169 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 17
= 655 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
= 3776 3041
imp 4455 89
all 4456
imp 4457 89
* 223 655
s 4459
= 419 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 112
= 558 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
* 526 655
s 4474
= 7 4475
imp 4476 89
all 4477
imp 4478 89
* 1 4475
+ 4480 5
= 558 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4479 4486
imp 4487 89
= 3812 4361
imp 4489 89
all 4490
imp 4491 89
+ 4366 135
= 558 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 4488 4500
imp 4473 4501
imp 4458 4502
= 3831 4099
imp 4504 89
all 4505
imp 4506 89
* 226 558
s 4508
= 169 4509
imp 4510 89
all 4511
imp 4512 89
* 1 4509
+ 4514 17
= 1537 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
* 734 558
s 4523
= 7 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 5
= 1537 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
* 1264 558
s 4538
= 396 4539
imp 4540 89
all 4541
imp 4542 89
* 1 4539
+ 4544 18
= 1537 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4543 4550
imp 4551 89
imp 4537 4552
imp 4522 4553
imp 4507 4554
all 4555
s 1902
= 375 4557
imp 4558 89
all 4559
imp 4560 89
* 246 1537
s 4562
= 169 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 17
= 1611 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
* 374 1537
s 4577
= 7 4578
imp 4579 89
all 4580
imp 4581 89
* 1 4578
+ 4583 5
= 1611 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4582 4589
imp 4590 89
* 397 1537
s 4592
= 396 4593
imp 4594 89
all 4595
imp 4596 89
* 1 4593
+ 4598 18
= 1611 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4597 4604
imp 4605 89
imp 4591 4606
imp 4576 4607
imp 4561 4608
all 4609
all 4610
spec 4611 17 1729
spec 4556 5 4612
spec 4503 1 4613
mp 2762 4614 1729
= 419 2797
imp 4616 89
all 4617
imp 4618 89
all 4413
s 4557
= 169 4621
imp 4622 89
all 4623
imp 4624 89
* 168 1537
s 4626
= 7 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 5
= 1611 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
imp 4640 1156
imp 4625 4641
all 4642
all 4643
= 224 3042
imp 4645 89
all 4646
imp 4647 89
* 223 225
s 4649
= 7 4650
imp 4651 89
all 4652
imp 4653 89
* 1 4650
+ 4655 5
= 567 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4654 4661
imp 4662 89
= 7 4460
imp 4664 89
all 4665
imp 4666 89
+ 4465 5
= 558 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4667 4673
imp 4674 89
imp 4663 4675
imp 4648 4676
imp 4644 4677
v n14
s 4679
s 4680
= 169 4681
imp 4682 89
all 4683
imp 4684 89
* 168 1611
s 4686
= 7 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 5
= 1686 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
imp 4700 1188
imp 4685 4701
all 4702
all 4703
imp 1061 4410
imp 4395 4705
imp 4704 4706
all 4707
* 168 1686
s 4709
= 7 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 5
= 1902 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 4410
imp 1046 4724
all 4725
all 4726
imp 1156 4640
imp 1196 4728
imp 4727 4729
all 4730
all 4731
* 168 1902
s 4733
= 7 4734
imp 4735 89
all 4736
imp 4737 89
* 1 4734
+ 4739 5
= 4679 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4738 4745
imp 4746 89
= 1611 1054
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 1052 4752
imp 4753 89
imp 4747 4754
imp 1046 4755
all 4756
all 4757
= 558 1102
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 1100 4763
imp 4764 89
imp 4765 4700
imp 1196 4766
imp 4758 4767
all 4768
all 4769
all 4770
* 168 4679
s 4772
= 7 4773
imp 4774 89
all 4775
imp 4776 89
v n15
* 1 4773
+ 4779 5
= 4778 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4777 4785
imp 4786 89
imp 4787 1061
imp 1046 4788
all 4789
all 4790
imp 1203 4723
imp 1196 4792
imp 4791 4793
all 4794
all 4795
all 4796
all 4797
v n16
= 4799 1181
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 1179 4804
imp 4805 89
imp 4806 1061
imp 1046 4807
all 4808
all 4809
= 4679 1054
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 1052 4815
imp 4816 89
imp 1203 4817
imp 1196 4818
imp 4810 4819
all 4820
all 4821
all 4822
all 4823
all 4824
spec 1212 515 1729
spec 4825 567 4826
spec 4798 127 4827
spec 4771 112 4828
spec 4732 1425 4829
spec 4708 17 4830
spec 4678 5 4831
mp 4620 4832 1729
= 419 374
imp 4834 89
all 4835
imp 4836 89
= 224 526
imp 4838 89
all 4839
imp 4840 89
= 224 5
imp 4842 89
all 4843
imp 4844 89
imp 3955 4845
imp 4841 4846
= 1370 17
imp 4848 89
all 4849
imp 4850 89
= 1370 5
imp 4852 89
all 4853
imp 4854 89
imp 108 4855
imp 4851 4856
all 4857
spec 125 168 1729
spec 4858 3969 4859
spec 4847 1425 4860
spec 102 168 1729
mp 4837 4861 4862
mp 2801 4863 1729
mp 4619 4833 4864
mp 321 4865 1729
mp 4454 4615 4866
= 3776 3042
imp 4868 89
all 4869
imp 4870 89
* 526 225
s 4872
= 7 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 5
= 567 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
imp 4886 4488
imp 4871 4887
imp 4644 4888
spec 4708 168 4830
spec 4889 1 4890
mp 4620 4891 1729
mp 2801 4892 1729
mp 394 4893 1729
mp 4439 4867 4894
mp 4349 4424 4895
intro 4896
= 419 1537
imp 4898 89
all 4899
imp 4900 89
= 3776 6
imp 4902 89
all 4903
imp 4904 89
imp 4845 4905
spec 175 168 1729
spec 4906 558 4907
= 113 1537
imp 4909 89
all 4910
imp 4911 89
= 112 1
imp 4913 89
imp 4914 4845
imp 1094 4915
spec 210 17 1729
spec 4916 558 4917
= 419 2758
imp 4919 89
all 4920
imp 4921 89
= 224 6
imp 4923 89
all 4924
imp 4925 89
imp 4926 1094
spec 861 17 1729
spec 4927 558 4928
imp 4905 4845
spec 861 168 1729
spec 4930 599 4931
mp 2801 4932 1729
mp 4922 4929 4933
mp 4912 4918 4934
mp 4334 4935 1729
mp 4901 4908 4936
mp 2762 4897 4937
mp 412 1729 4938
intro 4939
+ 112 17
s 4941
+ 4942 1
s 2903
* 4944 225
s 4945
= 4943 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 4941
= 567 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
subst 2642 17 558 1729 2911
+ 5 17
s 4961
+ 4962 1
s 3042
* 4964 225
s 4965
= 4963 4966
imp 4967 89
all 4968
imp 4969 89
* 1 4966
+ 4971 4961
= 567 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4970 4977
imp 4978 89
* 2758 127
s 4980
= 169 4981
imp 4982 89
all 4983
imp 4984 89
* 1 4981
+ 4986 17
= 225 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4985 4992
imp 4993 89
= 2670 4981
imp 4995 89
all 4996
imp 4997 89
+ 4986 567
= 225 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
* 3041 225
s 5007
= 2698 5008
imp 5009 89
all 5010
imp 5011 89
* 1 5008
+ 5013 515
= 567 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
= 7 5008
imp 5022 89
all 5023
imp 5024 89
+ 5013 5
= 567 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5025 5031
imp 5032 89
= 567 1
imp 5033 5034
imp 5021 5035
* 4099 567
s 5037
= 169 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 17
= 515 5044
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
= 515 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
imp 5063 104
imp 5051 5064
all 5065
= 7 4441
imp 5067 89
all 5068
imp 5069 89
+ 4446 5
= 655 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5070 5076
imp 5077 89
imp 5078 104
imp 4454 5079
all 5080
all 5081
= 558 314
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 312 5087
imp 5088 89
= 558 326
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 325 5094
imp 5095 89
imp 5096 104
imp 5089 5097
all 5098
all 5099
all 5100
spec 339 127 1729
spec 5101 112 5102
spec 5082 558 5103
spec 5066 225 5104
spec 5036 5 5105
* 2758 515
s 5107
= 2670 5108
imp 5109 89
all 5110
imp 5111 89
* 1 5108
+ 5113 567
= 655 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5112 5119
imp 5120 89
+ 2758 1
= 5122 2797
imp 5123 89
all 5124
imp 5125 89
+ 3041 1
= 5127 3042
imp 5128 89
all 5129
imp 5130 89
* 3041 655
s 5132
= 7 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 5
= 558 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
imp 5146 5033
imp 5131 5147
spec 4413 558 1729
spec 5148 225 5149
= 5122 2758
imp 5151 89
all 5152
imp 5153 89
= 5127 3041
imp 5155 89
all 5156
imp 5157 89
= 5127 5
imp 5159 89
all 5160
imp 5161 89
imp 5162 5162
imp 5158 5163
+ 4099 1
= 5165 17
imp 5166 89
all 5167
imp 5168 89
= 5165 5
imp 5170 89
all 5171
imp 5172 89
imp 108 5173
imp 5169 5174
all 5175
spec 125 599 1729
spec 5176 599 5177
spec 5164 1425 5178
spec 92 599 1729
mp 5154 5179 5180
spec 102 599 1729
mp 5126 5181 5182
mp 5126 5150 5183
mp 5121 5184 1729
mp 5006 5106 5185
* 6 225
s 5187
= 419 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 112
= 567 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
subst 5201 17 558 1729 1729
mp 4994 5186 5202
+ 515 5
s 5204
+ 5205 1
= 5206 4966
imp 5207 89
all 5208
imp 5209 89
+ 4971 5204
= 567 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
* 2797 127
s 5219
= 7 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 5
= 225 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
+ 599 1
= 5234 5220
imp 5235 89
all 5236
imp 5237 89
+ 5225 558
= 225 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5238 5244
imp 5245 89
* 3042 225
s 5247
= 5122 5248
imp 5249 89
all 5250
imp 5251 89
* 1 5248
+ 5253 1537
= 567 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5252 5259
imp 5260 89
= 7 5248
imp 5262 89
all 5263
imp 5264 89
+ 5253 5
= 567 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5265 5271
imp 5272 89
= 558 1
imp 5273 5274
imp 5261 5275
* 4100 567
s 5277
= 169 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 17
= 515 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
= 7 5278
imp 5292 89
all 5293
imp 5294 89
+ 5283 5
= 515 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 5303 104
imp 5291 5304
all 5305
spec 5082 599 5103
spec 5306 655 5307
spec 5276 1 5308
* 2797 515
s 5310
= 5234 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 558
= 655 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
+ 2797 1
= 5325 2797
imp 5326 89
all 5327
imp 5328 89
+ 3042 1
= 5330 3042
imp 5331 89
all 5332
imp 5333 89
* 3042 655
s 5335
= 7 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 5
= 558 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 5273
imp 5334 5350
spec 4413 599 1729
spec 5351 655 5352
spec 92 1425 1729
mp 5329 5353 5354
mp 5324 5355 1729
mp 5246 5309 5356
* 2903 225
s 5358
= 169 5359
imp 5360 89
all 5361
imp 5362 89
* 1 5359
+ 5364 17
= 567 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5363 5370
imp 5371 89
subst 5372 17 558 1729 1729
mp 5233 5357 5373
subst 5218 655 1 5374 1729
subst 4979 225 5 5203 5375
subst 4959 558 17 4960 5376
mp 412 1729 5377
intro 5378
mp 4334 4940 5379
intro 5380
dne 5381
intro 5382
intro 5383
intro 5384
gen 5385
gen 5386
gen 5387
mp 2805 1729 5388
mp 3530 5389 1729
intro 5390
mp 3533 4332 5391
intro 5392
mp 3536 4262 5393
intro 5394
mp 3539 4204 5395
intro 5396
mp 4202 4203 5397
intro 5398
intro 5399
mp 4004 1729 1729
intro 5401
intro 5402
mp 4006 1729 5403
intro 5404
dne 5405
mp 4004 5400 5406
intro 5407
mp 3530 1729 1729
intro 5409
intro 5410
mp 4006 1729 5411
intro 5412
dne 5413
mp 3530 5408 5414
intro 5415
mp 4007 5416 1729
mp 4142 1729 5417
intro 5418
gen 5419
mp 4009 1729 5420
intro 5421
dne 5422
mp 4098 1729 5423
intro 5424
gen 5425
mp 4012 4068 5426
intro 5427
dne 5428
mp 3545 3996 5429
intro 5430
mp 3548 3619 5431
intro 5432
mp 3618 1729 5433
intro 5434
gen 5435
mp 3568 3582 5436
intro 5437
dne 5438
intro 5439
mp 1236 1729 1729
intro 5441
intro 5442
mp 1238 1729 5443
intro 5444
dne 5445
mp 1236 5440 5446
intro 5447
mp 1221 1729 1729
intro 5449
intro 5450
mp 1238 1729 5451
intro 5452
dne 5453
mp 1221 5448 5454
intro 5455
mp 1239 1729 1729
intro 5457
intro 5458
mp 1241 1729 5459
intro 5460
dne 5461
mp 1239 5456 5462
intro 5463
mp 373 1729 1729
intro 5465
intro 5466
mp 1241 1729 5467
intro 5468
dne 5469
mp 373 5464 5470
intro 5471
mp 1242 1729 1729
intro 5473
intro 5474
mp 1244 1729 5475
intro 5476
dne 5477
mp 1242 5472 5478
intro 5479
mp 356 1729 1729
intro 5481
intro 5482
mp 1244 1729 5483
intro 5484
dne 5485
mp 356 5480 5486
intro 5487
mp 1245 5488 1729
mp 3551 1729 5489
intro 5490
gen 5491
mp 1247 1729 5492
intro 5493
dne 5494
mp 3515 1729 5495
intro 5496
gen 5497
mp 1250 1729 5498
intro 5499
dne 5500
intro 5501
gen 5502
gen 5503
mp 1303 3482 5504
intro 5505
imp 5078 89
all 5507
imp 1188 89
all 5509
imp 5510 89
= 1537 285
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 283 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
all 5521
spec 513 567 1729
spec 5522 225 5523
spec 5511 5 5524
= 7 934
imp 5526 89
all 5527
imp 5528 89
+ 3720 5
= 567 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
= 169 3782
imp 5538 89
all 5539
imp 5540 89
+ 3787 17
= 515 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5541 5547
imp 5548 89
= 7 3782
imp 5550 89
all 5551
imp 5552 89
+ 3787 5
= 515 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
imp 5561 104
imp 5549 5562
= 7 3837
imp 5564 89
all 5565
imp 5566 89
+ 3842 5
= 655 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 104
imp 3850 5576
all 5577
= 7 3886
imp 5579 89
all 5580
imp 5581 89
+ 3891 5
= 558 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 104
imp 3899 5591
all 5592
all 5593
= 1537 314
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 312 5599
imp 5600 89
= 1537 326
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 325 5606
imp 5607 89
imp 5608 104
imp 5601 5609
all 5610
all 5611
all 5612
spec 339 225 1729
spec 5613 127 5614
spec 5594 17 5615
spec 5578 1 5616
spec 5563 5 5617
= 419 127
imp 5619 89
all 5620
imp 5621 89
= 224 225
imp 5623 89
all 5624
imp 5625 89
imp 4675 5561
imp 5626 5627
imp 4410 1156
imp 1141 5629
all 5630
spec 5631 17 1729
spec 5628 1 5632
mp 5622 5633 1729
mp 5078 5634 1729
mp 5537 5618 5635
mp 3728 5636 1729
subst 4675 1 5 5637 1729
mp 4454 1729 5638
intro 5639
gen 5640
mp 5508 5525 5641
intro 5642
dne 5643
intro 5644
intro 5645
intro 5646
gen 5647
gen 5648
gen 5649
gen 5650
gen 5651
gen 5652
gen 5653
mp 1213 5506 5654
intro 5655
imp 918 877
imp 838 5657
all 5658
+ 225 17
+ 5660 1
= 5661 5
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
imp 5668 89
imp 838 5669
imp 5670 89
imp 5671 89
all 5672
+ 3170 1
= 5674 5
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 880 5679
imp 5680 89
imp 5681 89
imp 838 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
spec 890 113 1729
spec 5687 5 5688
= 169 515
imp 5690 89
all 5691
imp 5692 89
imp 5693 4029
all 5694
all 5695
imp 5696 89
imp 678 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 1156 1109
imp 1141 5706
all 5707
all 5708
imp 5709 89
all 5710
= 8 225
imp 5712 89
all 5713
imp 5714 89
imp 5715 877
imp 838 5716
all 5717
imp 1188 1109
imp 5693 5719
all 5720
all 5721
imp 5722 89
all 5723
imp 5724 89
imp 2238 5725
imp 5718 5726
imp 838 5727
= 1681 5
imp 5729 89
all 5730
imp 5731 89
imp 4410 1109
imp 1046 5733
all 5734
all 5735
imp 5736 89
all 5737
imp 5738 89
imp 5732 5739
imp 880 5740
imp 838 5741
all 5742
= 3938 5
imp 5744 89
all 5745
imp 5746 89
imp 4754 1109
imp 1046 5748
all 5749
all 5750
imp 5751 89
all 5752
imp 5753 89
imp 5747 5754
imp 880 5755
imp 838 5756
all 5757
all 5758
spec 1122 127 1729
spec 5759 112 5760
spec 5743 17 5761
spec 5728 1 5762
mp 838 5763 1729
mp 5659 5764 1729
= 1532 5660
imp 5766 89
all 5767
imp 5768 89
= 1606 3170
imp 5770 89
all 5771
imp 5772 89
imp 5678 2238
imp 5773 5774
= 1681 17
imp 5776 89
all 5777
imp 5778 89
imp 108 5732
imp 5779 5780
all 5781
spec 125 127 1729
spec 5782 2527 5783
spec 5775 1 5784
= 2527 2527
spec 5767 5 1729
refl 2527
law 5788
mp 5786 5787 5789
intro 5790
mp 5769 5785 5791
mp 5665 5792 1729
mp 1872 5765 5793
= 169 655
imp 5795 89
all 5796
imp 5797 89
imp 4410 292
imp 5798 5799
all 5800
all 5801
imp 5802 89
imp 1382 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
* 226 112
s 5812
= 224 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 127
= 5 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
= 7 931
imp 5827 89
all 5828
imp 5829 89
* 1 931
+ 5831 5
= 127 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
= 112 5832
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5830 5844
imp 5845 89
imp 5839 5846
imp 5693 5847
all 5848
all 5849
imp 5850 89
imp 5826 5851
imp 5852 89
imp 5853 89
all 5854
imp 5715 966
imp 838 5856
all 5857
= 8 567
imp 5859 89
all 5860
imp 5861 89
imp 5862 1032
imp 838 5863
all 5864
* 568 127
s 5866
= 169 5867
imp 5868 89
all 5869
imp 5870 89
* 1 5867
+ 5872 17
= 5 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5871 5878
imp 5879 89
= 225 1054
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 1052 5885
imp 5886 89
imp 5887 1068
imp 5798 5888
all 5889
all 5890
imp 5891 89
imp 5880 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 873 5897
imp 5865 5898
imp 1028 5899
imp 873 922
imp 838 5901
all 5902
= 5 3721
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 3719 5908
imp 5909 89
= 567 1149
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 1147 5915
imp 5916 89
= 112 1149
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 1147 5922
imp 5923 89
imp 5917 5924
imp 1046 5925
all 5926
all 5927
imp 5928 89
imp 5910 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 918 5934
imp 5903 5935
imp 914 5936
all 5937
spec 1084 1 1729
spec 1083 5 5939
spec 5938 112 5940
spec 5900 17 5941
mp 834 5942 1729
mp 5858 5943 1729
= 5674 17
imp 5945 89
all 5946
imp 5947 89
= 113 3170
imp 5949 89
all 5950
imp 5951 89
+ 515 127
= 128 5953
imp 5954 89
all 5955
imp 5956 89
+ 5953 1
= 5958 5
imp 5959 89
all 5960
imp 5961 89
imp 5962 1094
imp 5957 5963
all 2230
spec 125 17 1729
spec 5965 5660 5966
spec 5964 5 5967
+ 17 225
= 5969 5660
spec 5950 225 1729
spec 2588 225 2589
mp 5970 5971 5972
intro 5973
mp 5952 5968 5974
mp 5948 5975 1729
mp 117 5944 5976
= 169 558
imp 5978 89
all 5979
imp 5980 89
imp 4640 292
imp 5981 5982
all 5983
all 5984
imp 5985 89
imp 3127 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
spec 5992 1 1729
imp 1188 5846
imp 5693 5996
all 5997
all 5998
imp 5999 89
imp 5826 6000
imp 6001 89
spec 5806 17 1729
mp 5826 1729 1729
= 419 655
imp 6005 89
all 6006
imp 6007 89
* 246 567
s 6009
= 7 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 5
= 225 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
= 127 6016
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6014 6028
imp 6029 89
imp 6023 6030
imp 6008 6031
= 225 1149
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 1147 6037
imp 6038 89
imp 5917 6039
imp 5981 6040
all 6041
spec 6042 5 1729
spec 6032 1 6043
mp 5693 6044 1729
* 246 558
s 6046
= 7 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 5
= 1537 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
imp 6060 6023
imp 6008 6061
imp 4640 5917
imp 5981 6063
all 6064
spec 6065 5 1729
spec 6062 1 6066
mp 5693 6067 1729
mp 1188 6068 1729
mp 5839 6045 6069
intro 6070
intro 6071
gen 6072
gen 6073
mp 5999 6004 6074
intro 6075
mp 6002 6003 6076
intro 6077
mp 5808 5995 6078
intro 6079
intro 6080
mp 5850 1729 1729
intro 6082
intro 6083
mp 5852 1729 6084
intro 6085
dne 6086
mp 5850 6081 6087
intro 6088
intro 6004
intro 6090
mp 5852 1729 6091
intro 6092
dne 6093
mp 5826 6089 6094
intro 6095
mp 5853 6096 1729
mp 5994 1729 6097
intro 6098
gen 6099
mp 5855 5977 6100
intro 6101
dne 6102
mp 5811 1729 6103
intro 6104
gen 6105
mp 5711 5794 6106
intro 6107
dne 6108
intro 6109
mp 5665 1729 1729
intro 6111
intro 6112
mp 5667 1729 6113
intro 6114
dne 6115
mp 5665 6110 6116
intro 6117
mp 5659 1729 1729
intro 6119
intro 6120
mp 5667 1729 6121
intro 6122
dne 6123
mp 5659 6118 6124
intro 6125
mp 5668 1729 1729
intro 6127
intro 6128
mp 5670 1729 6129
intro 6130
dne 6131
mp 5668 6126 6132
intro 6133
mp 838 1729 1729
intro 6135
intro 6136
mp 5670 1729 6137
intro 6138
dne 6139
mp 838 6134 6140
intro 6141
mp 5671 6142 1729
mp 5705 1729 6143
intro 6144
gen 6145
mp 5673 5689 6146
intro 6147
dne 6148
gen 6149
gen 6150
gen 6151
gen 6152
mp 1173 5656 6153
intro 6154
= 169 127
imp 6156 89
all 6157
imp 6158 89
imp 1156 5846
imp 6159 6160
all 6161
all 6162
imp 6163 89
all 6164
imp 6165 89
imp 873 6166
all 6167
= 25 17
imp 6169 89
all 6170
imp 6171 89
spec 6167 5 1729
spec 92 5 1729
mp 6172 6173 6174
intro 6175
= 169 223
imp 6177 89
all 6178
imp 6179 89
imp 6180 6160
all 6181
all 6182
imp 6183 89
all 6184
imp 6185 89
imp 973 6186
imp 6167 6187
all 6188
= 2 17
imp 6190 89
all 6191
imp 6192 89
= 169 0
imp 6194 89
all 6195
imp 6196 89
imp 6197 1110
all 6198
all 6199
imp 6200 89
all 6201
imp 6202 89
imp 6193 6203
ind 6167
= 567 5832
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 5830 6210
imp 6211 89
= 0 285
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 283 6217
imp 6218 89
imp 6212 6219
imp 6197 6220
all 6221
all 6222
spec 6201 0 1729
= 169 17
imp 6225 89
all 6226
imp 6227 89
spec 181 5 1729
= 419 0
imp 6230 89
all 6231
imp 6232 89
= 419 5
imp 6234 89
all 6235
imp 6236 89
imp 97 6237
imp 6233 6238
= 224 17
imp 6240 89
all 6241
imp 6242 89
imp 108 4845
imp 6243 6244
all 6245
spec 125 6 1729
spec 6246 0 6247
spec 6239 5 6248
mp 6197 6249 1729
spec 97 5 1729
mp 6193 6250 6251
mp 6228 6229 6252
intro 6253
dne 6254
intro 6255
intro 6256
gen 6257
gen 6258
mp 6223 6224 6259
intro 6260
intro 6261
mp 6204 6205 6262
mp 873 1729 1729
= 169 226
imp 6265 89
all 6266
imp 6267 89
imp 1188 1068
imp 6268 6269
all 6270
all 6271
imp 6272 89
all 6273
imp 6274 89
= 515 6016
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6014 6280
imp 6281 89
imp 6282 89
all 6283
imp 1156 89
all 6285
imp 6286 89
= 558 285
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 283 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
all 6297
spec 513 225 1729
spec 6298 127 6299
spec 6287 5 6300
= 169 568
imp 6302 89
all 6303
imp 6304 89
imp 4410 5924
imp 6305 6306
all 6307
all 6308
imp 6309 89
all 6310
imp 6311 89
= 169 4650
imp 6313 89
all 6314
imp 6315 89
+ 4655 17
= 5 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6316 6322
imp 6323 89
imp 6039 5924
imp 1141 6325
all 6326
all 6327
imp 6328 89
imp 6324 6329
imp 6330 89
imp 6331 89
all 6332
= 341 225
imp 6334 89
all 6335
imp 6336 89
= 59 567
imp 6338 89
all 6339
imp 6340 89
imp 5715 6341
imp 838 6342
all 6343
* 226 567
s 6345
= 169 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 17
= 5 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
= 567 1181
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 1179 6364
imp 6365 89
= 112 1181
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 1179 6371
imp 6372 89
imp 6366 6373
imp 5693 6374
all 6375
all 6376
imp 6377 89
imp 6359 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 5715 6383
imp 6344 6384
imp 6337 6385
= 341 567
imp 6387 89
all 6388
imp 6389 89
= 59 515
imp 6391 89
all 6392
imp 6393 89
imp 873 6394
imp 838 6395
all 6396
= 5 4447
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 4445 6402
imp 6403 89
= 515 4403
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 4401 6409
imp 6410 89
= 112 4403
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 4401 6416
imp 6417 89
imp 6411 6418
imp 1046 6419
all 6420
all 6421
imp 6422 89
imp 6404 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 5862 6428
imp 6397 6429
imp 6390 6430
all 6431
= 655 1054
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 1052 6437
imp 6438 89
imp 6439 1068
imp 1046 6440
all 6441
all 6442
imp 6443 89
imp 1042 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 873 6449
imp 1035 6450
imp 1028 6451
all 6452
all 6453
spec 1084 5 1729
spec 6454 112 6455
spec 6432 17 6456
spec 6386 1 6457
mp 914 6458 1729
= 8 515
imp 6460 89
all 6461
imp 6462 89
imp 6463 6341
imp 838 6464
spec 6465 1 1729
mp 838 6466 1729
= 128 567
imp 6468 89
all 6469
imp 6470 89
= 25 225
imp 6472 89
all 6473
imp 6474 89
imp 1872 108
imp 6475 6476
spec 125 1 1729
spec 124 112 6478
spec 6477 225 6479
mp 918 6480 1729
mp 6471 6481 1729
mp 5862 6467 6482
intro 6483
intro 6484
gen 6485
mp 925 6459 6486
= 1681 127
imp 6488 89
all 6489
imp 6490 89
= 25 655
imp 6492 89
all 6493
imp 6494 89
imp 5747 108
imp 6495 6496
spec 124 567 6478
spec 6497 112 6498
* 223 515
s 6500
= 7 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 5
= 655 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
= 8 655
imp 6515 89
all 6516
imp 6517 89
imp 6514 6518
= 8 558
imp 6520 89
all 6521
imp 6522 89
imp 1188 6523
all 6524
= 8 1537
imp 6526 89
all 6527
imp 6528 89
imp 5518 6529
all 6530
all 6531
spec 1089 567 1729
spec 6532 225 6533
spec 6525 17 6534
spec 6519 1 6535
mp 6282 6536 1729
mp 6463 6499 6537
mp 6491 6538 1729
mp 918 6487 6539
= 169 516
imp 6541 89
all 6542
imp 6543 89
imp 4640 6373
imp 6544 6545
all 6546
all 6547
imp 6548 89
all 6549
imp 6550 89
spec 6549 1 1729
= 5 225
imp 6553 89
= 419 515
imp 6555 89
all 6556
imp 6557 89
= 567 5583
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 5582 6563
imp 6564 89
= 127 5583
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 5582 6570
imp 6571 89
imp 6565 6572
imp 6558 6573
= 225 4403
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 4401 6579
imp 6580 89
imp 6411 6581
imp 5798 6582
all 6583
spec 6584 5 1729
spec 6574 1 6585
mp 1141 6586 1729
= 7 4563
imp 6588 89
all 6589
imp 6590 89
+ 4568 5
= 1611 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6591 6597
imp 6598 89
imp 6599 6565
imp 6558 6600
imp 4700 6411
imp 5798 6602
all 6603
spec 6604 5 1729
spec 6601 1 6605
mp 1141 6606 1729
mp 4410 6607 1729
mp 6039 6587 6608
intro 6609
= 25 567
imp 6611 89
all 6612
imp 6613 89
imp 2101 89
imp 6615 6237
imp 121 6616
spec 210 5 1729
spec 6617 225 6618
= 419 6
imp 6620 89
all 6621
imp 6622 89
imp 6623 121
spec 861 5 1729
spec 6624 225 6625
mp 6305 6626 1729
mp 6614 6619 6627
mp 6554 6628 1729
mp 1141 6610 6629
mp 5924 1729 6630
intro 6631
* 6 655
s 6633
= 169 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 17
= 127 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
subst 2934 5 225 1729 2966
* 568 558
s 6649
= 7 6650
imp 6651 89
all 6652
imp 6653 89
* 1 6650
+ 6655 5
= 1537 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
* 516 655
s 6664
= 7 6665
imp 6666 89
all 6667
imp 6668 89
* 1 6665
+ 6670 5
= 127 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
= 224 6650
imp 6679 89
all 6680
imp 6681 89
+ 6655 127
= 1537 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
* 516 1537
s 6691
= 1370 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 225
= 1611 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6696 6703
imp 6704 89
= 7 6692
imp 6706 89
all 6707
imp 6708 89
+ 6697 5
= 1611 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
= 127 1
imp 6717 6718
imp 6705 6719
* 725 1611
s 6721
= 169 6722
imp 6723 89
all 6724
imp 6725 89
* 1 6722
+ 6727 17
= 1686 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6726 6733
imp 6734 89
= 7 6722
imp 6736 89
all 6737
imp 6738 89
+ 6727 5
= 1686 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6739 6745
imp 6746 89
imp 6747 104
imp 6735 6748
all 6749
* 246 1686
s 6751
= 169 6752
imp 6753 89
all 6754
imp 6755 89
* 1 6752
+ 6757 17
= 1902 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6756 6763
imp 6764 89
= 7 6752
imp 6766 89
all 6767
imp 6768 89
+ 6757 5
= 1902 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6769 6775
imp 6776 89
imp 6777 104
imp 6765 6778
all 6779
all 6780
= 4679 314
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 312 6786
imp 6787 89
= 4679 326
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 325 6793
imp 6794 89
imp 6795 104
imp 6788 6796
all 6797
all 6798
all 6799
spec 339 558 1729
spec 6800 655 6801
spec 6781 225 6802
spec 6750 112 6803
spec 6720 1 6804
mp 6690 6805 1729
mp 6663 6806 1729
subst 6678 112 1 6807 1729
intro 6808
* 6 1537
s 6810
= 169 6811
imp 6812 89
all 6813
imp 6814 89
* 1 6811
+ 6816 17
= 1611 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6815 6822
imp 6823 89
= 1 567
refl 225
law 6826
subst 6825 225 5 6648 6827
subst 6824 5 225 6828 1729
mp 6663 6809 6829
subst 6647 225 5 6648 6830
mp 5924 1729 6831
intro 6832
mp 6554 6632 6833
intro 6834
dne 6835
intro 6836
intro 6837
gen 6838
gen 6839
mp 6309 6552 6840
intro 6841
intro 6842
mp 6328 1729 1729
intro 6844
intro 6845
mp 6330 1729 6846
intro 6847
dne 6848
mp 6328 6843 6849
intro 6850
mp 6324 1729 1729
intro 6852
intro 6853
mp 6330 1729 6854
intro 6855
dne 6856
mp 6324 6851 6857
intro 6858
mp 6331 6859 1729
mp 6551 1729 6860
intro 6861
gen 6862
mp 6333 6540 6863
intro 6864
dne 6865
mp 6312 1729 6866
intro 6867
gen 6868
mp 6284 6301 6869
intro 6870
dne 6871
mp 6275 1729 6872
intro 6873
gen 6874
mp 6165 6264 6875
intro 6876
dne 6877
intro 6878
= 25 168
imp 6880 89
all 6881
imp 6882 89
imp 186 108
imp 6883 6884
spec 124 193 6478
spec 6885 17 6886
spec 102 1 1729
mp 102 6887 6888
mp 973 6889 1729
mp 873 6879 6890
intro 6891
intro 6892
gen 6893
mp 6189 6263 6894
mp 6168 6176 6895
intro 6896
intro 6897
intro 6898
gen 6899
gen 6900
gen 6901
gen 6902
mp 1123 6155 6903
intro 6904
mp 289 1729 1729
intro 6906
intro 6907
mp 291 1729 6908
intro 6909
dne 6910
+ 5 284
= 6912 127
spec 6473 284 1729
* 5 308
+ 17 6915
= 6916 1
= 1 225
refl 127
law 6919
subst 6918 127 285 1729 6920
= 25 42
spec 15 5 1729
spec 6922 284 6923
subst 6917 285 127 6921 6924
mp 6913 6914 6925
intro 6926
mp 6475 1729 6927
intro 6928
gen 6929
mp 288 6911 6930
intro 6931
dne 6932
intro 6933
gen 6934
gen 6935
gen 6936
gen 6937
mp 1090 6905 6938
intro 6939
= 7 127
imp 6941 89
all 6942
imp 6943 89
* 5188 1
* 4650 17
s 6946
= 6945 6947
imp 6948 89
all 6949
imp 6950 89
imp 6944 6951
all 6952
imp 6953 89
all 6954
imp 204 922
imp 838 6956
all 6957
* 6 567
s 6959
* 6960 1
* 6010 17
s 6962
= 6961 6963
imp 6964 89
all 6965
imp 6966 89
imp 973 6967
all 6968
imp 6969 89
all 6970
imp 6971 89
imp 6958 6972
imp 914 6973
spec 990 17 1729
spec 6974 5 6975
mp 1028 6976 1729
mp 1035 6977 1729
= 419 4650
imp 6979 89
all 6980
imp 6981 89
+ 4655 112
= 5 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6982 6988
imp 6989 89
imp 1156 5924
imp 1141 6991
all 6992
all 6993
imp 6994 89
imp 6990 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
* 308 5
s 7001
* 307 225
+ 7003 17
* 7002 7004
+ 225 7005
= 7006 314
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 312 7011
imp 7012 89
* 6346 112
s 7014
* 6345 515
+ 7016 127
* 7015 7017
+ 515 7018
= 7019 1054
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 1052 7024
imp 7025 89
imp 1061 7026
imp 1046 7027
all 7028
all 7029
imp 7030 89
imp 7013 7031
imp 7032 89
s 293
* 278 127
+ 7035 5
* 7034 7036
+ 127 7037
spec 6998 7038 1729
= 25 307
imp 7040 89
all 7041
imp 7042 89
imp 121 6623
spec 175 5 1729
spec 7044 278 7045
= 128 307
imp 7047 89
all 7048
imp 7049 89
= 25 127
imp 7051 89
all 7052
imp 7053 89
= 113 225
imp 7055 89
all 7056
imp 7057 89
imp 1872 121
imp 7058 7059
imp 108 1094
imp 2224 7061
all 7062
spec 125 5 1729
spec 7063 112 7064
spec 7060 278 7065
mp 7054 7066 1729
+ 4205 1
= 7068 307
imp 7069 89
all 7070
imp 7071 89
= 128 4205
imp 7073 89
all 7074
imp 7075 89
= 1532 4228
imp 7077 89
all 7078
imp 7079 89
+ 4228 1
= 7081 5
imp 7082 89
all 7083
imp 7084 89
imp 7085 1872
imp 7080 7086
* 51 112
spec 2241 7088 2242
spec 7087 278 7089
= 112 7088
imp 6718 1872
spec 110 112 1729
spec 7092 7088 7093
= 1 4205
spec 56 112 1729
refl 7088
law 7097
subst 7095 7088 112 7096 7098
mp 7091 7094 7099
mp 7076 7090 7100
= 128 127
imp 7102 89
all 7103
imp 7104 89
= 341 246
imp 7106 89
all 7107
imp 7108 89
= 341 223
imp 7110 89
all 7111
imp 7112 89
= 7081 231
imp 7114 89
all 7115
imp 7116 89
imp 1872 7117
imp 7113 7118
= 341 226
imp 7120 89
all 7121
imp 7122 89
+ 3686 1
= 7124 664
imp 7125 89
all 7126
imp 7127 89
imp 108 7128
imp 7123 7129
all 7130
= 7124 148
imp 7132 89
all 7133
imp 7134 89
imp 108 7135
imp 1028 7136
all 7137
all 7138
spec 157 51 1729
spec 7139 168 7140
spec 7131 112 7141
spec 7119 112 7142
spec 490 17 1729
mp 7109 7143 7144
spec 92 112 1729
mp 7105 7145 7146
mp 7072 7101 7147
mp 7050 7067 7148
mp 7043 7046 7149
mp 312 1729 7150
* 1 7036
+ 7152 127
* 7153 279
+ 7154 5
= 7038 7155
spec 7008 7153 1729
s 1005
* 7158 7004
+ 225 7159
* 1 7004
+ 7161 225
* 7162 308
+ 7163 17
= 7160 7164
* 4650 1
s 7166
* 4649 567
+ 7168 5
* 7167 7169
+ 567 7170
* 1 7169
+ 7172 567
* 7173 4650
+ 7174 5
= 7171 7175
all 7176
* 6346 1
s 7178
* 6345 17
+ 7180 5
* 7179 7181
+ 17 7182
* 1 7181
+ 7184 17
* 7185 6346
+ 7186 5
= 7183 7187
all 7188
all 7189
spec 1003 278 1729
spec 7190 127 7191
spec 7177 5 7192
spec 7165 1 7193
mp 7156 7157 7194
intro 7195
mp 7010 7151 7196
intro 7197
mp 7013 1729 7198
* 1048 1
= 7200 7018
imp 7201 89
all 7202
imp 7203 89
* 4441 1
= 7205 5
imp 7206 89
all 7207
imp 7208 89
+ 655 5
= 7210 4447
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 4445 7215
imp 7216 89
imp 7209 7217
imp 4454 7218
+ 7168 112
* 6947 7220
= 169 4460
imp 7222 89
all 7223
imp 7224 89
+ 4465 17
= 558 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7225 7231
imp 7232 89
* 4460 1
= 7234 5
imp 7235 89
all 7236
imp 7237 89
+ 558 5
= 7239 7226
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7225 7244
imp 7245 89
imp 7238 7246
imp 7233 7247
all 7248
= 169 6047
imp 7250 89
all 7251
imp 7252 89
+ 6052 17
= 1537 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7253 7259
imp 7260 89
* 6047 1
= 7262 5
imp 7263 89
all 7264
imp 7265 89
+ 1537 5
= 7267 7254
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7253 7272
imp 7273 89
imp 7266 7274
imp 7261 7275
all 7276
all 7277
= 1611 314
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 312 7283
imp 7284 89
+ 1611 5
= 7286 314
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 312 7291
imp 7292 89
imp 1009 7293
imp 7285 7294
all 7295
all 7296
all 7297
spec 1023 567 1729
spec 7298 225 7299
spec 7278 5 7300
spec 7249 1 7301
spec 7219 7221 7302
mp 1061 7303 1729
= 7200 7015
imp 7305 89
all 7306
imp 7307 89
* 568 515
s 7309
* 7310 127
s 7311
= 7205 7312
imp 7313 89
all 7314
imp 7315 89
* 7312 5
= 7205 7317
imp 7318 89
all 7319
imp 7320 89
imp 7316 7321
= 7234 17
imp 7323 89
all 7324
imp 7325 89
= 7234 69
imp 7327 89
all 7328
imp 7329 89
imp 7326 7330
all 7331
spec 858 5188 1729
spec 7332 6947 7333
spec 7322 7220 7334
= 7 567
imp 7336 89
all 7337
imp 7338 89
* 6 515
s 7340
* 7341 1
= 7342 7312
imp 7343 89
all 7344
imp 7345 89
imp 7339 7346
spec 7347 5 1729
mp 1046 7348 1729
mp 7308 7335 7349
mp 7204 7304 7350
intro 7351
intro 7352
gen 7353
gen 7354
mp 7030 7199 7355
intro 7356
mp 7033 7039 7357
intro 7358
mp 7000 1729 7359
intro 7360
gen 7361
mp 6955 6978 7362
intro 7363
dne 7364
intro 7365
intro 7366
intro 7367
gen 7368
gen 7369
gen 7370
gen 7371
mp 1085 6940 7372
intro 7373
mp 312 1729 1729
intro 7375
intro 7376
mp 320 1729 7377
intro 7378
dne 7379
mp 312 1729 7380
mp 318 1729 1729
intro 7382
intro 7383
mp 320 1729 7384
intro 7385
dne 7386
+ 567 17
= 7388 6983
imp 7389 89
all 7390
imp 7391 89
= 7166 17
imp 7393 89
all 7394
+ 6351 127
= 1754 7396
imp 7397 89
all 7398
imp 7399 89
* 8 4650
+ 7401 112
= 7388 7402
spec 7398 8 1729
* 18 6346
+ 7405 127
= 2587 7406
* 5 4650
+ 7408 112
= 1 515
refl 567
law 7411
subst 7410 567 7409 1729 7412
* 17 6346
+ 7414 127
+ 7415 1
= 7416 7406
* 6346 5
= 1 7418
refl 7166
law 7420
subst 7419 7166 17 1729 7421
subst 2642 17 7166 7422 2911
+ 7415 7418
= 7424 1
* 127 225
* 1 7426
* 1 225
* 5 7426
* 5 225
+ 7430 112
+ 7429 7431
+ 5 7432
+ 7428 7433
+ 7427 7434
+ 1 7435
= 1 7406
= 7406 1
+ 7429 7430
+ 5 7439
+ 7428 7440
+ 7427 7441
+ 1 7442
+ 7443 112
* 225 567
* 5 7445
* 5 567
* 17 7445
* 17 567
+ 7448 7449
+ 17 7450
+ 7447 7451
+ 7446 7452
+ 5 7453
+ 7454 127
= 7455 1
+ 7442 112
+ 1 7457
+ 7453 127
+ 5 7459
= 7460 8
= 7459 1
+ 7441 112
+ 7427 7463
+ 7452 127
+ 7446 7465
+ 7446 1
= 7466 7467
= 7465 1
+ 7440 112
+ 7428 7470
+ 7451 127
+ 7447 7472
+ 7447 1
= 7473 7474
= 7472 1
+ 7439 112
+ 5 7477
+ 7450 127
+ 17 7479
= 7480 25
+ 7450 1
+ 7449 1
+ 7448 7483
= 7482 7484
* 567 515
* 112 7486
+ 7487 5
+ 7488 1
+ 7487 8
= 7489 7490
all 7491
spec 23 7429 1729
spec 7492 7430 7493
spec 7485 112 7494
refl 7478
law 7496
subst 7481 7477 7432 7495 7497
+ 7451 1
+ 17 7482
= 7499 7500
+ 112 8
= 159 7502
all 7503
spec 23 5 1729
spec 7504 7439 7505
spec 7501 112 7506
subst 7476 7478 7433 7498 7507
refl 7471
law 7509
subst 7475 7470 7433 7508 7510
+ 7452 1
+ 7447 7499
= 7512 7513
* 17 515
+ 7515 5
+ 7516 1
+ 7515 8
= 7517 7518
all 7519
spec 23 7428 1729
spec 7520 7440 7521
spec 7514 112 7522
subst 7469 7471 7434 7511 7523
refl 7464
law 7525
subst 7468 7463 7434 7524 7526
+ 7453 1
+ 7446 7512
= 7528 7529
* 17 7486
+ 7531 5
+ 7532 1
+ 7531 8
= 7533 7534
all 7535
spec 23 7427 1729
spec 7536 7441 7537
spec 7530 112 7538
subst 7462 7464 7435 7527 7539
refl 7458
law 7541
subst 7461 7457 7435 7540 7542
+ 7454 1
+ 5 7528
= 7544 7545
spec 23 1 1729
spec 22 7442 7547
spec 7546 112 7548
subst 7456 7458 7436 7543 7549
= 7406 2913
= 7405 1
+ 7426 225
+ 51 7553
* 13 7554
+ 7445 567
+ 51 7556
* 4961 7557
= 7558 1
+ 7427 7428
+ 1 7560
+ 7561 7440
+ 7446 7447
+ 5 7563
+ 7564 7451
= 7565 1
+ 7560 7440
+ 1 7567
+ 7563 7451
+ 5 7569
= 7570 8
+ 7563 1
+ 7446 7474
= 7572 7573
spec 7536 7428 7537
spec 7574 7440 7575
refl 7568
law 7577
subst 7571 7567 7442 7576 7578
+ 7564 1
+ 5 7572
= 7580 7581
spec 22 7560 7547
spec 7582 7440 7583
subst 7566 7568 7443 7579 7584
* 1 7554
* 5 7554
+ 7586 7587
* 5 7557
* 17 7557
+ 7589 7590
= 7591 1
+ 7561 7587
+ 7564 7590
= 7594 7580
= 7590 1
* 5 51
* 5 7553
+ 7597 7598
* 17 51
* 17 7556
+ 7600 7601
= 7602 1
+ 5 7598
+ 17 7601
= 7605 25
+ 7445 1
* 17 7607
+ 7448 70
= 7608 7609
* 112 8
+ 148 847
= 7611 7612
all 7613
spec 74 5 1729
spec 7614 7426 7615
spec 7610 225 7616
refl 7604
law 7618
subst 7606 7598 7439 7617 7619
+ 1 7601
= 7602 7621
spec 53 5 1729
refl 7599
law 7624
subst 7622 7597 5 7623 7625
subst 7603 7604 7440 7620 7626
* 17 341
+ 7600 70
= 7628 7629
spec 7614 51 7615
spec 7630 7553 7631
subst 7596 7599 7440 7627 7632
refl 7593
law 7634
subst 7595 7587 7440 7633 7635
+ 1 7590
= 7591 7637
= 7589 1
* 1 7553
+ 52 7640
* 5 7556
+ 7597 7642
= 7643 1
+ 1 7640
+ 5 7642
= 7646 8
* 5 7607
+ 7446 59
= 7648 7649
spec 74 1 1729
spec 73 7426 7651
spec 7650 225 7652
refl 7645
law 7654
subst 7647 7640 7560 7653 7655
+ 1 7642
= 7643 7657
spec 53 1 1729
refl 7641
law 7660
subst 7658 52 1 7659 7661
subst 7644 7645 7561 7656 7662
* 5 341
+ 7597 59
= 7664 7665
spec 73 51 7651
spec 7666 7553 7667
subst 7639 7641 7561 7663 7668
refl 7588
law 7670
subst 7638 7586 7561 7669 7671
subst 7592 7593 7562 7636 7672
* 4961 1
+ 59 70
= 7674 7675
spec 80 1 1729
spec 79 5 7677
spec 7676 7554 7678
subst 7559 7588 7562 7673 7679
subst 7559 7562 7443 7585 7680
* 13 4650
* 4961 6346
= 7683 7674
= 6346 1
+ 7553 51
+ 7556 51
= 7687 1
+ 51 225
+ 7426 7689
+ 7445 341
+ 51 7607
= 7691 7692
+ 7486 8
+ 7486 1
+ 5 7695
= 7694 7696
all 7697
spec 34 7426 1729
spec 7698 51 7699
spec 7693 225 7700
+ 7426 2514
+ 567 51
+ 7445 7703
= 7704 7607
+ 1 567
= 1606 7706
spec 15 225 1729
spec 7707 51 7708
refl 7702
law 7710
subst 7705 2514 7689 7709 7711
+ 7556 1
+ 7445 1606
= 7713 7714
+ 7486 5
+ 7716 1
= 7717 7694
all 7718
spec 23 7426 1729
spec 7719 225 7720
spec 7715 51 7721
subst 7688 7702 7690 7712 7722
subst 7688 7690 7554 7701 7723
s 7553
= 1 7687
+ 7553 0
s 7727
+ 7556 0
s 7729
= 7730 193
add0 7553
law 7732
refl 7728
law 7734
subst 7731 7727 7553 7733 7735
addS 7553 0
law 7737
subst 7688 7728 7725 7736 7738
refl 7686
law 7740
subst 7726 7686 7725 7739 7741
= 6346 193
= 6345 1
* 2500 225
* 7689 567
= 7746 1
+ 225 7426
spec 7707 7426 7708
+ 4228 7426
* 51 567
+ 7751 7445
+ 1 7445
= 7752 7753
spec 56 225 1729
refl 7750
law 7756
subst 7754 4228 225 7755 7757
* 7689 1
* 225 1
+ 55 7760
= 7759 7761
+ 51 5
* 7763 1
+ 55 59
= 7764 7765
all 7766
spec 80 51 1729
spec 7767 127 7768
spec 7762 225 7769
subst 7747 7750 7748 7758 7770
subst 7747 7748 7553 7749 7771
* 1 567
= 6345 7773
= 226 1
= 1 2514
= 2514 1
+ 127 0
s 7778
= 2067 193
add0 127
law 7781
refl 7779
law 7783
subst 7780 7778 127 7782 7784
addS 127 0
law 7786
subst 7777 7779 223 7785 7787
refl 2512
law 7789
subst 7776 2512 223 7788 7790
subst 7775 2512 2500 2520 7791
refl 4649
law 7793
subst 7774 223 2500 7792 7794
subst 7744 7745 7553 7772 7795
refl 4650
law 7797
subst 7743 4649 7553 7796 7798
subst 7685 7725 7686 7742 7799
subst 7685 7686 7554 7724 7800
refl 7682
law 7802
subst 7684 4650 7554 7801 7803
= 7405 6351
spec 6922 1 6923
refl 7401
law 7807
subst 7805 8 13 7806 7808
subst 7552 7682 7555 7804 7809
subst 7552 7555 7443 7681 7810
refl 7402
law 7812
subst 7551 7401 7443 7811 7813
subst 7438 7444 7436 7550 7814
subst 7437 7402 7436 7815 7813
+ 7433 7561
+ 7449 127
+ 7448 7818
+ 17 7819
+ 7820 7564
= 7821 1
+ 7428 7432
+ 7427 7823
+ 1 7824
+ 5 7825
+ 7447 7819
+ 7446 7827
+ 5 7828
+ 17 7829
= 7830 1
+ 5 7824
+ 1 7832
+ 17 7828
+ 5 7834
= 7835 8
= 7834 1
+ 5 7823
+ 7427 7838
+ 17 7827
+ 7446 7840
= 7841 7467
+ 17 7474
+ 7447 25
= 7843 7844
+ 5 113
= 7502 7846
all 7847
spec 34 5 1729
spec 7848 7428 7849
spec 7845 7432 7850
refl 7839
law 7852
subst 7842 7838 7434 7851 7853
+ 17 7467
+ 7446 25
= 7855 7856
spec 7848 7427 7849
spec 7857 7823 7858
subst 7837 7839 7435 7854 7859
refl 7833
law 7861
subst 7836 7832 7435 7860 7862
spec 7848 1 7849
spec 32 7824 7864
subst 7831 7833 7436 7863 7865
+ 7432 7561
+ 5 7867
+ 7819 7564
+ 17 7869
= 7870 25
= 7869 1
+ 7428 7431
+ 7427 7873
+ 1 7874
+ 7429 7875
+ 7447 7818
+ 7446 7877
+ 5 7878
+ 7448 7879
= 7880 1
+ 7429 7874
+ 1 7882
+ 7448 7878
+ 5 7884
= 7885 8
= 7884 1
+ 7429 7873
+ 7427 7888
+ 7448 7877
+ 7446 7890
= 7891 7467
+ 7448 7474
+ 7448 1
+ 7447 7894
= 7893 7895
+ 7487 1
+ 5 7897
= 7490 7898
all 7899
spec 34 7429 1729
spec 7900 7428 7901
spec 7896 7431 7902
refl 7889
law 7904
subst 7892 7888 7823 7903 7905
+ 7448 7467
+ 7446 7894
= 7907 7908
spec 7900 7427 7901
spec 7909 7873 7910
subst 7887 7889 7824 7906 7911
refl 7883
law 7913
subst 7886 7882 7824 7912 7914
+ 7448 8
+ 5 7894
= 7916 7917
spec 7900 1 7901
spec 7918 7874 7919
subst 7881 7883 7825 7915 7920
+ 7431 7561
+ 7429 7922
+ 7818 7564
+ 7448 7924
= 7925 7894
= 7924 1
+ 7428 112
+ 7427 7928
+ 1 7929
+ 7430 7930
+ 7447 127
+ 7446 7932
+ 5 7933
+ 7449 7934
= 7935 1
+ 7430 7929
+ 1 7937
+ 7449 7933
+ 5 7939
= 7940 8
= 7939 1
+ 7430 7928
+ 7427 7943
+ 7449 7932
+ 7446 7945
= 7946 7467
+ 7449 7474
+ 7447 7483
= 7948 7949
* 112 515
+ 7951 8
+ 7951 1
+ 5 7953
= 7952 7954
all 7955
spec 34 7430 1729
spec 7956 7428 7957
spec 7950 112 7958
refl 7944
law 7960
subst 7947 7943 7873 7959 7961
+ 7449 7467
+ 7446 7483
= 7963 7964
spec 7956 7427 7957
spec 7965 7928 7966
subst 7942 7944 7874 7962 7967
refl 7938
law 7969
subst 7941 7937 7874 7968 7970
+ 7449 8
+ 5 7483
= 7972 7973
spec 7956 1 7957
spec 7974 7929 7975
subst 7936 7938 7875 7971 7976
+ 112 7561
+ 7430 7978
+ 127 7564
+ 7449 7980
= 7981 7483
= 7980 1
+ 112 7560
+ 1 7984
+ 127 7563
+ 5 7986
= 7987 8
= 7986 1
+ 112 7428
+ 7427 7990
+ 127 7447
+ 7446 7992
= 7993 7467
spec 2914 7428 2915
refl 7991
law 7996
subst 7994 7990 7928 7995 7997
+ 127 7467
+ 7446 128
= 7999 8000
+ 225 8
+ 5 1532
= 8002 8003
all 8004
spec 34 112 1729
spec 8005 7427 8006
spec 8001 7428 8007
subst 7989 7991 7929 7998 8008
refl 7985
law 8010
subst 7988 7984 7929 8009 8011
spec 8005 1 8006
spec 2507 7560 8013
subst 7983 7985 7930 8012 8014
refl 7979
law 8016
subst 7982 7978 7930 8015 8017
+ 7818 1
+ 7449 128
= 8019 8020
+ 7951 5
+ 8022 1
= 8023 7952
all 8024
spec 23 7430 1729
spec 8025 112 8026
spec 8021 7561 8027
subst 7927 7979 7931 8018 8028
subst 7927 7931 7875 7977 8029
refl 7923
law 8031
subst 7926 7922 7875 8030 8032
+ 7819 1
+ 7448 8019
= 8034 8035
spec 7492 7431 7493
spec 8036 7561 8037
subst 7872 7923 7876 8033 8038
subst 7872 7876 7825 7921 8039
refl 7868
law 8041
subst 7871 7867 7825 8040 8042
+ 7820 1
+ 17 8034
= 8044 8045
spec 7504 7432 7505
spec 8046 7561 8047
subst 7822 7868 7826 8043 8048
subst 7822 7826 7436 7866 8049
+ 7433 7166
+ 7820 7418
= 8052 8044
= 7418 1
* 7554 1
* 7557 5
= 8056 1
* 7553 1
+ 55 8058
* 7556 5
+ 342 8060
= 8061 1
+ 1 8058
+ 5 8060
= 8064 8
= 8060 1
* 7426 1
+ 8067 7760
* 7445 5
* 567 5
+ 8069 8070
= 8071 1
+ 7427 7760
+ 7446 8070
= 8074 7467
* 567 1
= 8076 7773
spec 66 225 1729
spec 8077 1 8078
refl 8073
law 8080
subst 8075 7760 7428 8079 8081
+ 1 8070
= 8071 8083
= 8069 1
* 127 7428
* 225 7447
= 8087 1
* 1 127
* 8089 225
* 7430 1
* 5 7760
= 8091 8092
spec 86 1 1729
spec 85 127 8094
spec 8093 225 8095
* 127 1
* 8097 225
* 225 5
* 8099 567
= 8100 7773
= 7760 7428
spec 66 127 1729
spec 8102 1 8103
refl 8098
law 8105
subst 8101 8097 8089 8104 8106
= 1 8100
* 8099 1
* 225 59
= 8109 8110
* 8070 1
* 567 59
= 8112 8113
all 8114
spec 86 127 1729
spec 8115 1 8116
spec 8111 225 8117
subst 8108 8098 8086 8118 8106
subst 8088 8098 8090 8107 8119
subst 8088 8090 7427 8096 8120
* 127 7760
* 225 8070
= 8123 7760
refl 8122
law 8125
subst 8124 7760 7428 8079 8126
* 7445 1
* 225 8076
= 8128 8129
spec 8115 225 8116
spec 8130 1 8131
subst 8085 8122 8086 8127 8132
subst 8085 8086 7427 8121 8133
refl 8068
law 8135
subst 8084 8067 7427 8134 8136
subst 8072 8073 7560 8082 8137
* 7556 1
+ 8128 8076
= 8139 8140
* 7716 1
* 7486 1
+ 8143 59
= 8142 8144
all 8145
spec 80 7426 1729
spec 8146 225 8147
spec 8141 1 8148
subst 8066 8068 7560 8138 8149
refl 8063
law 8151
subst 8065 8058 7560 8150 8152
+ 1 8060
= 8061 8154
spec 56 1 1729
refl 8059
law 8157
subst 8155 55 1 8156 8158
subst 8062 8063 7561 8153 8159
* 7557 1
+ 55 8139
= 8161 8162
spec 7767 7553 7768
spec 8163 1 8164
subst 8057 8059 7561 8160 8165
= 7418 64
subst 8167 4650 7554 7801 7421
subst 8054 8055 7561 8166 8168
refl 8051
law 8170
subst 8053 7166 7561 8169 8171
+ 1 7418
= 7424 8173
= 7415 1
= 7415 2913
= 7414 1
= 7414 70
refl 7408
law 8179
subst 8178 4650 7554 7801 8180
subst 8177 7587 7440 7633 8181
refl 7409
law 8183
subst 8176 7408 7440 8182 8184
subst 8175 7470 7433 7508 8185
+ 7409 7166
refl 8187
law 8188
subst 8174 7409 7433 8186 8189
subst 7425 8051 7817 8172 8190
subst 7425 7817 7436 8050 8191
subst 7425 7436 7402 7816 8192
subst 7417 7166 17 7423 8193
subst 7407 7409 567 7413 8194
mp 7403 7404 8195
intro 8196
mp 7400 1729 8197
intro 8198
gen 8199
mp 7395 1729 8200
intro 8201
dne 8202
mp 7392 1729 8203
intro 8204
gen 8205
mp 317 7387 8206
intro 8207
dne 8208
mp 1014 7381 8209
intro 8210
intro 8211
intro 8212
gen 8213
gen 8214
gen 8215
gen 8216
gen 8217
mp 1024 7374 8218
intro 8219
* 127 112
+ 8221 17
* 1124 8222
+ 112 8223
= 8224 1
* 5 112
* 1 8226
* 17 112
* 1 8228
* 112 112
* 17 8230
* 1 8231
+ 17 8228
+ 5 8233
+ 8232 8234
+ 8229 8235
+ 8227 8236
+ 64 8237
* 5 8222
+ 8239 112
* 8240 223
+ 8241 17
= 1 8242
= 8242 1
+ 8232 8233
+ 8229 8245
+ 8227 8246
+ 64 8247
+ 8248 5
* 5 17
* 17 127
* 5 8251
* 112 127
* 5 8253
* 127 127
* 112 8255
* 5 8256
+ 112 8253
+ 8257 8258
+ 8254 8259
+ 8252 8260
+ 8250 8261
+ 8262 17
= 8263 1
+ 8247 5
+ 64 8265
+ 8261 17
+ 8250 8267
+ 8250 1
= 8268 8269
= 8267 1
+ 8246 5
+ 8227 8272
+ 8260 17
+ 8252 8274
+ 8252 1
= 8275 8276
= 8274 1
+ 8245 5
+ 8229 8279
+ 8259 17
+ 8254 8281
+ 8254 1
= 8282 8283
= 8281 1
+ 8233 5
+ 8232 8286
+ 8258 17
+ 8257 8288
+ 8257 1
= 8289 8290
= 8288 1
+ 5 8228
+ 17 8293
+ 112 25
+ 17 113
= 8295 8296
spec 2508 5 2509
spec 8297 8228 8298
+ 8228 5
+ 17 8300
+ 8253 17
+ 112 8302
= 8303 113
+ 8253 1
+ 1 8253
= 8305 8306
spec 15 8228 1729
spec 8307 5 8308
refl 8301
law 8310
subst 8304 8300 8293 8309 8311
+ 8258 1
+ 112 8305
= 8313 8314
spec 2530 8228 2531
spec 8315 5 8316
subst 8292 8301 8294 8312 8317
subst 8292 8294 8234 8299 8318
refl 8287
law 8320
subst 8291 8286 8234 8319 8321
+ 8259 1
+ 8257 8313
= 8323 8324
* 225 225
* 127 8326
* 17 8327
+ 8328 5
+ 8329 1
+ 8328 8
= 8330 8331
all 8332
spec 23 8232 1729
spec 8333 8233 8334
spec 8325 5 8335
subst 8285 8287 8235 8322 8336
refl 8280
law 8338
subst 8284 8279 8235 8337 8339
+ 8260 1
+ 8254 8323
= 8341 8342
* 17 7426
+ 8344 5
+ 8345 1
+ 8344 8
= 8346 8347
all 8348
spec 23 8229 1729
spec 8349 8245 8350
spec 8343 5 8351
subst 8278 8280 8236 8340 8352
refl 8273
law 8354
subst 8277 8272 8236 8353 8355
+ 8261 1
+ 8252 8341
= 8357 8358
* 112 225
* 17 8360
+ 8361 5
+ 8362 1
+ 8361 8
= 8363 8364
all 8365
spec 23 8227 1729
spec 8366 8246 8367
spec 8359 5 8368
subst 8271 8273 8237 8356 8369
refl 8266
law 8371
subst 8270 8265 8237 8370 8372
+ 8262 1
+ 8250 8357
= 8374 8375
+ 8300 1
+ 8228 8
= 8377 8378
all 8379
spec 23 64 1729
spec 8380 8247 8381
spec 8376 5 8382
subst 8264 8266 8238 8373 8383
= 8242 42
= 8241 1
+ 8229 17
+ 64 8387
* 8388 2564
+ 8254 112
+ 8250 8390
* 8391 2500
= 8392 1
+ 64 8227
+ 8394 8246
+ 8250 8252
+ 8396 1
+ 8250 8276
= 8397 8398
spec 8380 8227 8381
spec 8399 8246 8400
* 64 2564
* 8387 2564
+ 8402 8403
* 8250 2500
* 8390 2500
+ 8405 8406
= 8407 1
+ 8394 8403
+ 8396 8406
= 8410 8397
= 8406 1
+ 8229 8232
+ 8413 8233
+ 8254 8257
+ 8415 1
+ 8254 8290
= 8416 8417
spec 8349 8232 8350
spec 8418 8233 8419
* 8229 2564
* 17 2564
+ 8421 8422
* 8254 2500
* 112 2500
+ 8424 8425
= 8426 1
+ 8413 8422
+ 8415 8425
= 8429 8416
= 8425 1
+ 7600 8228
* 112 51
+ 8433 8253
= 8434 8306
spec 53 17 1729
refl 8432
law 8437
subst 8435 7600 17 8436 8438
* 112 341
+ 8433 847
= 8440 8441
* 127 8
* 127 5
+ 8444 8097
= 8443 8445
all 8446
spec 74 17 1729
spec 8447 51 8448
spec 8442 112 8449
subst 8431 8432 8233 8439 8450
refl 8428
law 8452
subst 8430 8422 8233 8451 8453
+ 1 8425
= 8426 8455
= 8424 1
* 8229 51
* 8229 112
+ 8458 8459
* 8254 51
* 8254 127
+ 8461 8462
= 8463 1
+ 8229 8459
+ 8254 8462
= 8466 8283
= 8462 1
* 8228 112
* 1 8469
* 8253 127
* 5 8471
= 8472 59
* 8253 1
* 112 8097
= 8474 8475
* 8444 1
* 127 59
= 8477 8478
all 8479
spec 86 17 1729
spec 8480 112 8481
spec 8476 112 8482
refl 8470
law 8484
subst 8473 8469 8231 8483 8485
* 8254 1
* 5 8474
= 8487 8488
spec 85 8228 8094
spec 8489 112 8490
subst 8468 8470 8232 8486 8491
refl 8465
law 8493
subst 8467 8459 8232 8492 8494
+ 1 8462
= 8463 8496
spec 53 8229 1729
refl 8460
law 8499
subst 8497 8458 8229 8498 8500
subst 8464 8465 8413 8495 8501
* 8254 341
+ 8461 8487
= 8503 8504
* 8344 8
* 8344 5
* 8344 1
+ 8507 8508
= 8506 8509
all 8510
spec 74 8229 1729
spec 8511 51 8512
spec 8505 112 8513
subst 8457 8460 8413 8502 8514
refl 8423
law 8516
subst 8456 8421 8413 8515 8517
subst 8427 8428 8414 8454 8518
* 8390 1
+ 8487 847
= 8520 8521
* 8345 1
+ 8508 59
= 8523 8524
all 8525
spec 80 8229 1729
spec 8526 17 8527
spec 8522 2564 8528
subst 8412 8423 8414 8519 8529
subst 8412 8414 8246 8420 8530
refl 8409
law 8532
subst 8411 8403 8246 8531 8533
+ 1 8406
= 8407 8535
= 8405 1
* 64 51
* 64 112
+ 8538 8539
* 8250 51
* 8250 127
+ 8541 8542
= 8543 1
+ 64 8539
+ 8250 8542
= 8546 8269
* 8250 1
* 5 70
= 8548 8549
spec 85 5 8094
spec 8550 112 8551
refl 8545
law 8553
subst 8547 8539 8227 8552 8554
+ 1 8542
= 8543 8556
spec 53 64 1729
refl 8540
law 8559
subst 8557 8538 64 8558 8560
subst 8544 8545 8394 8555 8561
* 8250 341
+ 8541 8548
= 8563 8564
* 8228 8
* 8228 5
* 8228 1
+ 8567 8568
= 8566 8569
all 8570
spec 74 64 1729
spec 8571 51 8572
spec 8565 112 8573
subst 8537 8540 8394 8562 8574
refl 8404
law 8576
subst 8536 8402 8394 8575 8577
subst 8408 8409 8395 8534 8578
* 8391 1
+ 8548 8520
= 8580 8581
* 8300 1
+ 8568 59
= 8583 8584
all 8585
spec 80 64 1729
spec 8586 8387 8587
spec 8582 2564 8588
subst 8393 8404 8395 8579 8589
subst 8393 8395 8248 8401 8590
* 8388 246
* 8391 223
= 8593 8580
= 223 1
spec 2914 51 2915
= 1 2512
= 2512 1
= 7779 193
add0 112
law 8600
refl 2596
law 8602
subst 8599 2595 112 8601 8603
addS 112 0
law 8605
subst 8598 2596 246 8604 8606
refl 2591
law 8608
subst 8597 2591 246 8607 8609
subst 8595 2591 2564 8596 8610
refl 8592
law 8612
subst 8594 246 2564 8611 8613
* 1 223
= 8241 8615
= 8240 1
+ 64 8229
+ 8618 17
+ 8250 8254
+ 8620 1
+ 8250 8283
= 8621 8622
spec 8380 8229 8381
spec 8623 17 8624
= 8240 2587
= 8239 1
* 1 8293
* 5 25
+ 8250 59
= 8629 8630
spec 73 5 7651
spec 8631 8228 8632
= 8239 59
= 8222 1
= 8222 42
= 8097 8089
spec 66 112 1729
spec 8637 17 8638
refl 993
law 8640
subst 8636 903 8228 8639 8641
subst 8635 8300 8293 8309 8642
refl 996
law 8644
subst 8634 993 8293 8643 8645
subst 8627 8628 8618 8633 8646
refl 997
law 8648
subst 8626 996 8618 8647 8649
subst 8617 8619 8388 8625 8650
refl 998
law 8652
subst 8616 997 8388 8651 8653
subst 8386 8592 8389 8614 8654
subst 8386 8389 8248 8591 8655
refl 999
law 8657
subst 8385 998 8248 8656 8658
subst 8244 8249 8238 8384 8659
subst 8243 999 8238 8660 8658
+ 8232 8293
+ 8229 8662
+ 8227 8663
+ 64 8664
+ 17 8665
+ 17 8253
+ 8257 8667
+ 8254 8668
+ 8252 8669
+ 8250 8670
+ 112 8671
= 8672 1
+ 17 8664
+ 64 8674
+ 112 8670
+ 8250 8676
= 8677 8269
= 8676 1
+ 17 8663
+ 8227 8680
+ 112 8669
+ 8252 8682
= 8683 8276
= 8682 1
+ 17 8662
+ 8229 8686
+ 112 8668
+ 8254 8688
= 8689 8283
= 8688 1
+ 8232 8294
+ 112 8667
+ 8257 8693
= 8694 8290
refl 8692
law 8696
subst 8695 8294 8234 8299 8697
+ 112 8290
+ 8257 113
= 8699 8700
spec 2508 8232 2509
spec 8701 8293 8702
subst 8691 8692 8235 8698 8703
refl 8687
law 8705
subst 8690 8686 8235 8704 8706
+ 112 8283
+ 8254 113
= 8708 8709
spec 2508 8229 2509
spec 8710 8662 8711
subst 8685 8687 8236 8707 8712
refl 8681
law 8714
subst 8684 8680 8236 8713 8715
+ 112 8276
+ 8252 113
= 8717 8718
spec 2508 8227 2509
spec 8719 8663 8720
subst 8679 8681 8237 8716 8721
refl 8675
law 8723
subst 8678 8674 8237 8722 8724
+ 112 8269
+ 8250 113
= 8726 8727
spec 2508 64 2509
spec 8728 8664 8729
subst 8673 8675 8238 8725 8730
= 8224 113
= 8223 1
* 1 112
+ 1 8734
+ 51 8735
* 8736 8293
* 5 127
+ 5 8738
+ 51 8739
* 8740 8667
= 8741 1
+ 8227 8413
+ 64 8743
+ 8293 8744
+ 8252 8415
+ 8250 8746
+ 8667 8747
= 8748 1
+ 8232 8228
+ 8229 8750
+ 8227 8751
+ 64 8752
+ 5 8753
+ 8257 8253
+ 8254 8755
+ 8252 8756
+ 8250 8757
+ 17 8758
= 8759 1
+ 5 8752
+ 64 8761
+ 17 8757
+ 8250 8763
= 8764 8269
= 8763 1
+ 5 8751
+ 8227 8767
+ 17 8756
+ 8252 8769
= 8770 8276
= 8769 1
+ 5 8750
+ 8229 8773
+ 17 8755
+ 8254 8775
= 8776 8283
+ 17 8290
+ 8257 25
= 8778 8779
spec 7848 8232 7849
spec 8780 8228 8781
refl 8774
law 8783
subst 8777 8773 8662 8782 8784
+ 17 8283
+ 8254 25
= 8786 8787
spec 7848 8229 7849
spec 8788 8750 8789
subst 8772 8774 8663 8785 8790
refl 8768
law 8792
subst 8771 8767 8663 8791 8793
+ 17 8276
+ 8252 25
= 8795 8796
spec 7848 8227 7849
spec 8797 8751 8798
subst 8766 8768 8664 8794 8799
refl 8762
law 8801
subst 8765 8761 8664 8800 8802
+ 17 8269
+ 8250 25
= 8804 8805
spec 7848 64 7849
spec 8806 8752 8807
subst 8760 8762 8665 8803 8808
+ 8228 8744
+ 5 8810
+ 8253 8747
+ 17 8812
= 8813 25
= 8812 1
+ 8228 8743
+ 64 8816
+ 8253 8746
+ 8250 8818
= 8819 8269
= 8818 1
+ 8228 8413
+ 8227 8822
+ 8253 8415
+ 8252 8824
= 8825 8276
= 8824 1
+ 8228 8232
+ 8229 8828
+ 8253 8257
+ 8254 8830
= 8831 8283
spec 8307 8232 8308
refl 8829
law 8834
subst 8832 8828 8750 8833 8835
+ 8253 8283
+ 8254 8305
= 8837 8838
+ 7426 8
+ 7426 1
+ 5 8841
= 8840 8842
all 8843
spec 34 8228 1729
spec 8844 8229 8845
spec 8839 8232 8846
subst 8827 8829 8751 8836 8847
refl 8823
law 8849
subst 8826 8822 8751 8848 8850
+ 8253 8276
+ 8252 8305
= 8852 8853
spec 8844 8227 8845
spec 8854 8413 8855
subst 8821 8823 8752 8851 8856
refl 8817
law 8858
subst 8820 8816 8752 8857 8859
+ 8253 8269
+ 8250 8305
= 8861 8862
spec 8844 64 8845
spec 8863 8743 8864
subst 8815 8817 8753 8860 8865
refl 8811
law 8867
subst 8814 8810 8753 8866 8868
+ 8667 1
+ 17 8305
= 8870 8871
spec 7504 8228 7505
spec 8872 8744 8873
subst 8749 8811 8754 8869 8874
subst 8749 8754 8665 8809 8875
* 51 8293
* 8735 8293
+ 8877 8878
* 51 8667
* 8739 8667
+ 8880 8881
= 8882 1
+ 8293 8878
+ 8667 8881
= 8885 8870
= 8881 1
+ 8227 8232
+ 8618 8888
+ 8252 8257
+ 8620 8890
= 8891 1
+ 8229 8888
+ 64 8893
+ 8254 8890
+ 8250 8895
= 8896 8269
+ 8254 8276
+ 8252 8283
= 8898 8899
+ 8344 1
+ 5 8901
= 8347 8902
all 8903
spec 34 8229 1729
spec 8904 8227 8905
spec 8900 8232 8906
refl 8894
law 8908
subst 8897 8893 8743 8907 8909
spec 8623 8888 8624
subst 8892 8894 8744 8910 8911
* 8734 8293
+ 8628 8913
* 5 8667
* 8738 8667
+ 8915 8916
= 8917 1
+ 8618 8913
+ 8620 8916
= 8920 8621
= 8916 1
* 8734 5
* 8734 8228
+ 8923 8924
* 8738 17
* 8738 8253
+ 8926 8927
= 8928 1
+ 8227 8924
+ 8252 8927
= 8931 8276
= 8927 1
* 112 8228
* 1 8934
* 127 8253
* 5 8936
= 8937 59
= 8936 1
* 903 112
* 8221 127
= 8941 8089
refl 8940
law 8943
subst 8942 903 8228 8639 8944
= 1 8941
* 8221 1
* 127 847
= 8947 8948
all 8111
spec 86 112 1729
spec 8950 17 8951
spec 8949 112 8952
subst 8946 8940 8934 8953 8944
subst 8939 8940 8469 8945 8954
subst 8939 8469 8231 8483 8955
refl 8935
law 8957
subst 8938 8934 8231 8956 8958
* 8738 1
* 5 8097
= 8960 8961
spec 85 112 8094
spec 8962 8228 8963
subst 8933 8935 8232 8959 8964
refl 8930
law 8966
subst 8932 8924 8232 8965 8967
+ 1 8927
= 8928 8969
= 8926 1
* 1 148
* 5 146
= 8973 59
spec 8637 5 8638
refl 8972
law 8976
subst 8974 148 8226 8975 8977
spec 8962 5 8963
subst 8971 8972 8227 8978 8979
refl 8925
law 8981
subst 8970 8923 8227 8980 8982
subst 8929 8930 8888 8968 8983
* 8738 25
+ 8926 8960
= 8985 8986
* 17 225
* 8988 8
* 8988 5
* 8988 1
+ 8990 8991
= 8989 8992
all 8993
spec 74 8734 1729
spec 8994 5 8995
spec 8987 8228 8996
subst 8922 8925 8888 8984 8997
refl 8919
law 8999
subst 8921 8913 8888 8998 9000
+ 1 8916
= 8917 9002
refl 8914
law 9004
subst 9003 8628 8618 8633 9005
subst 8918 8919 8889 9001 9006
* 8739 1
+ 59 8960
= 9008 9009
spec 79 8734 7677
spec 9010 8293 9011
subst 8887 8914 8889 9007 9012
subst 8887 8889 8744 8912 9013
refl 8884
law 9015
subst 8886 8878 8744 9014 9016
+ 1 8881
= 8882 9018
= 8880 1
* 51 8228
+ 342 9021
* 51 8253
+ 3686 9023
= 9024 1
+ 5 9021
+ 17 9023
= 9027 25
spec 56 8228 1729
refl 9026
law 9030
subst 9028 9021 8228 9029 9031
+ 1 9023
= 9024 9033
spec 56 5 1729
refl 9022
law 9036
subst 9034 342 5 9035 9037
subst 9025 9026 8293 9032 9038
* 51 25
+ 3686 55
= 9040 9041
* 51 8
+ 342 55
= 9043 9044
all 9045
spec 74 51 1729
spec 9046 5 9047
spec 9042 8228 9048
subst 9020 9022 8293 9039 9049
refl 8879
law 9051
subst 9019 8877 8293 9050 9052
subst 8883 8884 8745 9017 9053
* 8740 1
+ 55 9008
= 9055 9056
spec 7767 8735 7768
spec 9057 8293 9058
subst 8742 8879 8745 9054 9059
subst 8742 8745 8665 8876 9060
* 8736 993
* 8740 8222
= 9063 9055
refl 9062
law 9065
subst 9064 993 8293 8643 9066
* 1 8222
= 8223 9068
= 1124 1
+ 8735 51
+ 8739 51
= 9072 1
+ 51 8734
+ 1 9074
+ 5 341
+ 51 8
= 9076 9077
spec 34 1 1729
spec 33 51 9079
spec 9078 8734 9080
+ 8734 51
+ 1 9082
+ 8738 51
+ 5 9084
= 9085 8
+ 8738 1
+ 1 8738
= 9087 9088
spec 15 8734 1729
spec 9089 51 9090
refl 9083
law 9092
subst 9086 9082 9074 9091 9093
+ 8739 1
+ 5 9087
= 9095 9096
spec 22 8734 7547
spec 9097 51 9098
subst 9073 9083 9075 9094 9099
subst 9073 9075 8736 9081 9100
s 8735
= 1 9072
+ 8735 0
s 9104
+ 8739 0
s 9106
= 9107 193
add0 8735
law 9109
refl 9105
law 9111
subst 9108 9104 8735 9110 9112
addS 8735 0
law 9114
subst 9073 9105 9102 9113 9115
refl 9071
law 9117
subst 9103 9071 9102 9116 9118
= 1124 193
= 231 1
* 2564 1
* 2500 5
= 9123 1
+ 55 847
+ 342 8444
= 9126 1
+ 1 847
+ 5 8444
= 9129 8
spec 8637 1 8638
refl 9128
law 9132
subst 9130 847 8734 9131 9133
+ 1 8444
= 9126 9135
refl 9125
law 9137
subst 9136 55 1 8156 9138
subst 9127 9128 8735 9134 9139
* 2500 1
+ 55 8097
= 9141 9142
spec 7767 112 7768
spec 9143 1 9144
subst 9124 9125 8735 9140 9145
= 231 64
refl 251
law 9148
subst 9147 246 2564 8611 9149
subst 9121 9122 8735 9146 9150
refl 992
law 9152
subst 9120 251 8735 9151 9153
subst 9070 9102 9071 9119 9154
subst 9070 9071 8736 9101 9155
refl 994
law 9157
subst 9069 992 8736 9156 9158
subst 8733 9062 8737 9067 9159
subst 8733 8737 8665 9061 9160
refl 995
law 9162
subst 8732 994 8665 9161 9163
subst 8225 8666 8238 8731 9164
subst 8225 8238 999 8661 9165
gen 9166
gen 9167
gen 9168
gen 9169
mp 1004 8220 9170
intro 9171
imp 973 6951
all 9173
imp 9174 89
all 9175
imp 9176 89
imp 204 9177
all 9178
spec 9178 1 1729
spec 92 1 1729
mp 92 9180 9181
intro 9182
imp 263 6951
all 9184
imp 9185 89
all 9186
imp 9187 89
imp 219 9188
imp 9178 9189
all 9190
= 7 0
imp 9192 89
all 9193
imp 9194 89
imp 9195 982
all 9196
imp 9197 89
all 9198
imp 9199 89
imp 97 9200
ind 9178
* 6 112
s 9203
* 9204 1
* 279 0
s 9206
= 9205 9207
imp 9208 89
all 9209
imp 9210 89
imp 9195 9211
all 9212
spec 9198 0 1729
spec 181 1 1729
imp 97 186
imp 6197 9216
= 419 17
imp 9218 89
all 9219
imp 9220 89
imp 108 6237
imp 9221 9222
all 9223
spec 125 193 1729
spec 9224 0 9225
spec 9217 1 9226
mp 9195 9227 1729
mp 97 9228 2968
mp 180 9215 9229
intro 9230
dne 9231
intro 9232
gen 9233
mp 9213 9214 9234
intro 9235
intro 9236
mp 9201 9202 9237
spec 6885 5 6886
mp 102 9239 6888
mp 219 9240 1729
mp 204 1729 9241
= 7 223
imp 9243 89
all 9244
imp 9245 89
* 6346 17
s 9247
= 6961 9248
imp 9249 89
all 9250
imp 9251 89
imp 9246 9252
all 9253
imp 9254 89
all 9255
imp 9256 89
* 934 5
= 9258 7167
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
= 113 112
imp 9265 89
all 9266
imp 9267 89
* 1048 5
= 9269 7179
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 6944 9276
imp 7105 9277
imp 6344 9278
imp 6337 9279
imp 5862 6394
imp 838 9281
all 9282
* 1143 5
s 7205
= 9284 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 219 9292
imp 6475 9293
imp 9283 9294
imp 6390 9295
all 9296
= 341 515
imp 9298 89
all 9299
imp 9300 89
= 59 655
imp 9302 89
all 9303
imp 9304 89
imp 918 9305
imp 838 9306
all 9307
* 1175 5
* 3886 1
s 9310
= 9309 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 219 9318
imp 929 9319
imp 9308 9320
imp 9301 9321
all 9322
all 9323
spec 950 112 1729
spec 9324 17 9325
spec 9297 17 9326
spec 9280 5 9327
mp 914 9328 1729
mp 925 9329 1729
spec 92 17 1729
mp 9268 9330 9331
mp 1196 9332 1729
= 7 226
imp 9334 89
all 9335
imp 9336 89
* 7310 17
s 9338
= 7342 9339
imp 9340 89
all 9341
imp 9342 89
imp 9337 9343
all 9344
imp 9345 89
all 9346
imp 9347 89
= 7 568
imp 9349 89
all 9350
imp 9351 89
* 6634 1
* 6665 17
s 9354
= 9353 9355
imp 9356 89
all 9357
imp 9358 89
imp 9352 9359
all 9360
imp 9361 89
all 9362
imp 9363 89
* 127 9339
+ 9365 17
* 7310 9366
s 9367
= 7342 9368
imp 9369 89
all 9370
imp 9371 89
imp 9337 9372
all 9373
* 17 7167
+ 9375 1
spec 9362 9376 1729
* 1175 1
= 9378 5
imp 9379 89
all 9380
imp 9381 89
s 7418
* 7015 9383
* 112 9383
+ 9385 5
* 6346 9386
s 9387
= 1 9368
* 7310 1
s 9390
* 127 9391
+ 9392 1
* 7310 9393
s 9394
* 7312 9391
= 9395 9396
* 6665 1
s 9398
* 5 9399
+ 9400 1
* 6665 9401
s 9402
* 6665 5
s 9404
* 9405 9399
= 9403 9406
all 9407
spec 961 6346 1729
spec 9408 112 9409
spec 9397 5 9410
refl 9388
law 9412
subst 9389 9388 9384 9411 9413
= 1 127
imp 9415 89
* 7312 9339
= 7342 9417
imp 9418 89
all 9419
imp 9420 89
* 6665 225
s 9422
= 9378 9423
imp 9424 89
all 9425
imp 9426 89
* 9423 5
= 9378 9428
imp 9429 89
all 9430
imp 9431 89
imp 9427 9432
= 7262 17
imp 9434 89
all 9435
imp 9436 89
= 7262 69
imp 9438 89
all 9439
imp 9440 89
imp 9437 9441
all 9442
* 193 567
s 9444
spec 858 9445 1729
spec 9443 7015 9446
spec 9433 9383 9447
= 7 225
imp 9449 89
all 9450
imp 9451 89
= 9353 9423
imp 9453 89
all 9454
imp 9455 89
imp 7339 9456
spec 9457 1 1729
spec 210 1 1729
spec 209 127 9459
spec 861 1 1729
spec 860 127 9461
mp 9337 9462 1729
mp 5715 9460 9463
mp 9416 9464 1729
mp 9452 9458 9465
mp 7346 9448 9466
mp 9421 1729 9467
intro 9468
* 6665 112
s 9470
* 9423 9471
= 9353 9472
imp 9473 89
all 9474
imp 9475 89
= 1 5
refl 1
law 9478
subst 9477 1 127 1729 9479
* 568 655
s 9481
* 9482 1
= 9483 5
imp 9484 89
all 9485
imp 9486 89
* 9383 7015
= 1 9417
* 7312 1
* 1 7312
= 9490 9491
spec 66 7015 1729
spec 9492 9383 9493
refl 9384
law 9495
subst 9489 9384 9488 9494 9496
* 3837 1
= 9498 9339
imp 9499 89
all 9500
imp 9501 89
= 9483 9471
imp 9503 89
all 9504
imp 9505 89
* 9471 5
= 9483 9507
imp 9508 89
all 9509
imp 9510 89
imp 9506 9511
* 516 558
s 9513
* 9514 1
= 9515 17
imp 9516 89
all 9517
imp 9518 89
= 9515 69
imp 9520 89
all 9521
imp 9522 89
imp 9519 9523
all 9524
spec 858 3782 1729
spec 9525 9383 9526
spec 9512 7015 9527
* 3782 17
= 9529 9383
spec 9500 17 1729
mp 9530 9531 1729
intro 9532
mp 9502 9528 9533
subst 9487 9488 9384 9497 9534
subst 9476 127 1 9480 9535
mp 9421 1729 9536
intro 9537
mp 9416 9469 9538
intro 9539
dne 9540
subst 9382 9384 9388 9414 9541
intro 9542
gen 9543
mp 9374 9377 9544
intro 9545
mp 9364 1729 9546
intro 9547
gen 9548
mp 9261 1729 9549
intro 9550
dne 9551
mp 9348 1729 9552
intro 9553
gen 9554
mp 9264 9333 9555
intro 9556
dne 9557
mp 9257 1729 9558
intro 9559
gen 9560
mp 9176 9242 9561
intro 9562
dne 9563
intro 9564
intro 9565
gen 9566
mp 9191 9238 9567
mp 9179 9183 9568
intro 9569
intro 9570
gen 9571
gen 9572
mp 991 9172 9573
intro 9574
s 148
* 17 9576
+ 9577 5
* 112 9578
s 9579
= 9580 1
* 17 17
* 5 9582
* 1 9583
* 1 17
+ 9585 8250
+ 9584 9586
+ 51 9587
s 903
* 9589 9576
= 1 9590
= 9590 1
+ 51 8250
+ 51 9585
* 9593 9594
+ 51 8228
+ 51 8226
* 9596 9597
= 9598 1
+ 9584 8250
+ 9594 9600
* 5 8231
+ 9602 8228
+ 9597 9603
= 9604 1
+ 9585 9600
+ 51 9606
+ 8226 9603
+ 51 9608
= 9609 341
+ 9602 1
+ 8226 9611
+ 8226 1
+ 9602 9613
= 9612 9614
+ 8251 8
+ 8251 1
+ 5 9617
= 9616 9618
all 9619
spec 34 9585 1729
spec 9620 9584 9621
spec 9615 8250 9622
refl 9607
law 9624
subst 9610 9606 9587 9623 9625
+ 9597 1
+ 51 9613
= 9627 9628
+ 7763 1
= 9630 9077
all 9631
spec 23 51 1729
spec 9632 9585 9633
spec 9629 9600 9634
subst 9605 9607 9588 9626 9635
* 51 9594
* 8250 9594
+ 9637 9638
* 51 9597
* 8228 9597
+ 9640 9641
= 9642 1
+ 9594 9638
+ 9597 9641
= 9645 9627
= 9641 1
+ 8250 9584
+ 8228 1
+ 1 8228
= 9649 9650
spec 15 8250 1729
spec 9651 9584 9652
* 8250 9585
+ 8541 9654
* 8228 51
* 8228 8226
+ 9656 9657
= 9658 1
+ 8250 9654
+ 8228 9657
= 9661 9649
= 9657 1
* 1 9582
* 5 9664
* 5 8230
* 17 9666
= 9667 1
* 64 9582
spec 8550 9582 8551
* 59 9582
* 69 8230
* 1 8230
= 9672 9673
= 70 9585
spec 66 5 1729
spec 9675 1 9676
refl 9671
law 9678
subst 9674 59 64 9677 9679
= 1 9672
* 148 1
* 112 59
= 9682 9683
all 9684
spec 86 5 1729
spec 9685 1 9686
spec 84 9582 9687
subst 9681 9671 9665 9688 9679
subst 9668 9671 9669 9680 9689
subst 9668 9669 9584 9670 9690
* 17 9585
* 5 9692
* 112 8226
* 17 9694
= 9695 70
= 9694 1
* 9585 17
* 8226 1
* 5 847
= 9699 9700
spec 85 17 8094
spec 9701 17 9702
* 70 17
* 148 112
= 9705 8734
= 847 8734
spec 66 17 1729
spec 9707 1 9708
refl 9704
law 9710
subst 9706 70 9585 9709 9711
= 1 9705
spec 8480 1 8481
spec 9684 17 9714
subst 9713 9704 9692 9715 9711
subst 9697 9704 9698 9712 9716
subst 9697 9698 9664 9703 9717
refl 9693
law 9719
subst 9696 9692 9664 9718 9720
* 17 847
= 8568 9722
spec 9685 17 9686
spec 9723 9585 9724
subst 9663 9693 9665 9721 9725
subst 9663 9665 9584 9691 9726
refl 9660
law 9728
subst 9662 9654 9584 9727 9729
+ 1 9657
= 9658 9731
spec 53 8250 1729
refl 9655
law 9734
subst 9732 8541 8250 9733 9735
subst 9659 9660 9648 9730 9736
* 8228 341
+ 9656 8568
= 9738 9739
* 8253 8
* 8253 5
+ 9742 8474
= 9741 9743
all 9744
spec 74 8250 1729
spec 9745 51 9746
spec 9740 9585 9747
subst 9647 9655 9648 9737 9748
subst 9647 9648 9600 9653 9749
refl 9644
law 9751
subst 9646 9638 9600 9750 9752
+ 1 9641
= 9642 9754
= 9640 1
* 51 51
* 51 9585
+ 9757 9758
* 51 8226
+ 9757 9760
= 9761 1
+ 51 9758
+ 51 9760
= 9764 341
spec 56 9585 1729
refl 9763
law 9767
subst 9765 9758 9585 9766 9768
+ 1 9760
= 9761 9770
spec 56 51 1729
refl 9759
law 9773
subst 9771 9757 51 9772 9774
subst 9762 9763 9594 9769 9775
* 51 341
+ 9757 55
= 9777 9778
spec 9046 51 9047
spec 9779 9585 9780
subst 9756 9759 9594 9776 9781
refl 9639
law 9783
subst 9755 9637 9594 9782 9784
subst 9643 9644 9601 9753 9785
* 9596 1
+ 55 8568
= 9787 9788
spec 7767 8250 7768
spec 9789 9594 9790
subst 9599 9639 9601 9786 9791
subst 9599 9601 9588 9636 9792
* 9593 952
* 9596 9576
= 9795 9787
= 9576 1
+ 9585 51
+ 1 8226
= 9613 9799
spec 15 9585 1729
spec 9800 51 9801
s 9585
+ 8226 51
= 1 9804
= 9804 1
+ 9585 0
s 9807
+ 8226 0
s 9809
= 9810 193
add0 9585
law 9812
refl 9808
law 9814
subst 9811 9807 9585 9813 9815
addS 9585 0
law 9817
subst 9806 9808 9803 9816 9818
refl 9798
law 9820
subst 9805 9798 9803 9819 9821
= 9576 193
refl 952
law 9824
subst 9823 70 9585 9709 9825
subst 9797 9803 9798 9822 9826
subst 9797 9798 9594 9802 9827
refl 9794
law 9829
subst 9796 952 9594 9828 9830
* 1 9576
= 9590 9832
= 9589 1
+ 8250 51
spec 9651 51 9652
s 8250
+ 8228 51
= 1 9838
= 9838 1
+ 8250 0
s 9841
+ 8228 0
s 9843
= 9844 193
add0 8250
law 9846
refl 9842
law 9848
subst 9845 9841 8250 9847 9849
addS 8250 0
law 9851
subst 9840 9842 9837 9850 9852
refl 9835
law 9854
subst 9839 9835 9837 9853 9855
= 9589 193
spec 9707 5 9708
refl 957
law 9859
subst 9857 69 8250 9858 9860
subst 9834 9837 9835 9856 9861
subst 9834 9835 9593 9836 9862
refl 958
law 9864
subst 9833 957 9593 9863 9865
subst 9592 9794 9595 9831 9866
subst 9592 9595 9588 9793 9867
subst 9591 958 9588 9868 9865
+ 9587 51
+ 8226 8228
+ 9602 9871
+ 9872 51
= 9873 1
+ 51 9586
+ 9584 9875
+ 9602 341
+ 51 9611
= 9877 9878
* 17 8256
+ 9880 8
+ 9880 1
+ 5 9882
= 9881 9883
all 9884
spec 34 9584 1729
spec 9885 51 9886
spec 9879 9586 9887
+ 9586 51
+ 9584 9889
+ 9871 51
+ 9602 9891
= 9892 9611
= 9891 1
+ 9585 9593
+ 8226 341
= 9896 9628
spec 9620 51 9621
spec 9897 8250 9898
+ 9585 9835
+ 8226 9838
= 9901 9613
refl 9900
law 9903
subst 9902 9835 9593 9836 9904
+ 9871 1
+ 8226 9649
= 9906 9907
+ 8251 5
+ 9909 1
= 9910 9616
all 9911
spec 23 9585 1729
spec 9912 8250 9913
spec 9908 51 9914
subst 9894 9900 9895 9905 9915
subst 9894 9895 9875 9899 9916
refl 9890
law 9918
subst 9893 9889 9875 9917 9919
+ 9872 1
+ 9602 9906
= 9921 9922
+ 9880 5
+ 9924 1
= 9925 9881
all 9926
spec 23 9584 1729
spec 9927 9586 9928
spec 9923 51 9929
subst 9874 9890 9876 9920 9930
subst 9874 9876 9588 9888 9931
s 9587
= 1 9873
+ 9587 0
s 9935
+ 9872 0
s 9937
= 9938 193
add0 9587
law 9940
refl 9936
law 9942
subst 9939 9935 9587 9941 9943
addS 9587 0
law 9945
subst 9874 9936 9933 9944 9946
refl 9870
law 9948
subst 9934 9870 9933 9947 9949
= 9580 193
= 9579 1
* 1 8250
+ 9953 5
+ 1 9954
* 17 9955
* 5 8228
+ 9957 17
+ 5 9958
* 112 9959
= 9960 1
* 17 9954
+ 70 9962
* 112 9958
+ 148 9964
= 9965 1
+ 9585 9962
+ 8226 9964
= 9968 9613
= 9964 1
* 17 9953
+ 9971 69
* 112 9957
+ 9973 903
= 9974 1
+ 9584 69
+ 9602 903
= 9977 9611
refl 9976
law 9979
subst 9978 69 8250 9858 9980
+ 1 903
= 9974 9982
= 9973 1
* 17 8250
* 1 9985
* 5 8934
= 9987 59
= 8934 1
* 8250 17
spec 9723 17 9724
* 69 17
= 8940 8734
refl 9992
law 9994
subst 9993 69 8250 9858 9995
= 1 8940
* 903 1
* 112 70
= 9998 9999
spec 8480 5 8481
spec 10000 17 10001
subst 9997 9992 9985 10002 9995
subst 9989 9992 9990 9996 10003
subst 9989 9990 9583 9991 10004
refl 9986
law 10006
subst 9988 9985 9583 10005 10007
* 9585 8250
spec 9701 8250 9702
* 70 8250
* 148 8228
= 10012 8229
refl 10011
law 10014
subst 10013 70 9585 9709 10015
= 1 10012
spec 9684 8250 9714
subst 10017 10011 9971 10018 10015
subst 9984 10011 10009 10016 10019
subst 9984 10009 9986 10010 10020
subst 9984 9986 9584 10008 10021
refl 9972
law 10023
subst 9983 9971 9584 10022 10024
subst 9975 9976 9600 9981 10025
+ 9957 1
* 112 10027
+ 9973 847
= 10028 10029
spec 8447 9953 8448
spec 10030 5 10031
subst 9970 9972 9600 10026 10032
refl 9967
law 10034
subst 9969 9962 9600 10033 10035
+ 1 9964
= 9965 10037
refl 9963
law 10039
subst 10038 70 9585 9709 10040
subst 9966 9967 9606 10036 10041
spec 8447 1 8448
spec 7613 9954 10043
subst 9961 9963 9606 10042 10044
subst 9961 9606 9587 9623 10045
= 9579 847
= 9578 1
+ 9954 1
+ 9958 5
= 10050 1
+ 9953 13
+ 9957 8
+ 5 10027
= 10053 10054
* 17 8253
+ 10056 8
+ 10056 1
+ 5 10058
= 10057 10059
all 10060
spec 34 9953 1729
spec 10061 1 10062
spec 10055 5 10063
+ 9953 8
+ 9957 18
= 10066 10027
refl 10065
law 10068
subst 10067 8 13 7806 10069
+ 9958 1
+ 9957 25
= 10071 10072
+ 10056 5
+ 10074 1
= 10075 10057
all 10076
spec 23 9953 1729
spec 10077 5 10078
spec 10073 1 10079
subst 10051 10065 10052 10070 10080
subst 10051 10052 9955 10064 10081
= 9578 13
= 9577 1
* 5 9594
* 17 9597
= 10086 1
+ 5 9953
spec 6922 9953 6923
* 5 9585
+ 7597 10090
* 17 8226
+ 7600 10092
= 10093 1
+ 5 10090
+ 17 10092
= 10096 25
= 10092 1
* 64 17
spec 8550 17 8551
* 59 17
* 69 112
= 10102 8734
refl 10101
law 10104
subst 10103 59 64 9677 10105
= 1 10102
spec 84 17 9687
subst 10107 10101 10090 10108 10105
subst 10098 10101 10099 10106 10109
subst 10098 10099 9953 10100 10110
refl 10095
law 10112
subst 10097 10090 9953 10111 10113
+ 1 10092
= 10093 10115
refl 10091
law 10117
subst 10116 7597 5 7623 10118
subst 10094 10095 10088 10114 10119
spec 7630 9585 7631
subst 10087 10091 10088 10120 10121
subst 10087 10088 9954 10089 10122
= 9577 70
refl 953
law 10125
subst 10124 952 9594 9828 10126
subst 10084 10085 9954 10123 10127
refl 954
law 10129
subst 10083 953 9954 10128 10130
subst 10048 10049 9955 10082 10131
refl 955
law 10133
subst 10047 954 9955 10132 10134
subst 9952 9956 9587 10046 10135
refl 956
law 10137
subst 9951 955 9587 10136 10138
subst 9581 9933 9870 9950 10139
subst 9581 9870 9588 9932 10140
subst 9581 9588 958 9869 10141
gen 10142
gen 10143
gen 10144
mp 962 9575 10145
intro 10146
* 6010 5
* 3782 1
s 10149
= 10148 10150
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
= 58 225
imp 10158 89
all 10159
spec 6343 193 1729
spec 490 1 1729
mp 490 10161 10162
= 113 127
imp 10164 89
all 10165
imp 10166 89
imp 1094 186
imp 6159 10168
spec 9224 17 9225
spec 10169 112 10170
+ 193 5
= 10172 17
spec 971 5 1729
+ 6 17
= 10175 1
+ 51 13
+ 168 5
= 1 10178
= 10178 1
+ 2562 5
= 10181 1
+ 51 18
= 10183 341
refl 9077
law 10185
subst 10184 8 13 7806 10186
+ 2562 1
+ 51 25
= 10188 10189
spec 9632 5 9633
spec 10190 1 10191
subst 10182 9077 10177 10187 10192
= 10178 13
= 168 1
+ 5 51
spec 6922 51 6923
= 1 2586
= 2586 1
+ 5 0
s 10200
= 2594 193
add0 5
law 10203
refl 10201
law 10205
subst 10202 10200 5 10204 10206
addS 5 0
law 10208
subst 10199 10201 6 10207 10209
refl 10196
law 10211
subst 10198 10196 6 10210 10212
subst 10195 10196 7763 10197 10213
refl 7
law 10215
subst 10194 6 7763 10214 10216
subst 10180 9630 10177 10193 10217
subst 10179 7 10177 10218 10216
+ 341 5
spec 9632 1 9633
spec 9631 5 10221
= 10175 42
= 6 1
+ 1 51
spec 15 1 1729
spec 14 51 10226
= 1 10196
= 10196 1
+ 1 0
s 10230
= 10201 193
add0 1
law 10233
refl 10231
law 10235
subst 10232 10230 1 10234 10236
addS 1 0
law 10238
subst 10229 10231 193 10237 10239
refl 10225
law 10241
subst 10228 10225 193 10240 10242
subst 10224 10225 341 10227 10243
refl 10172
law 10245
subst 10223 193 341 10244 10246
subst 10176 10220 10177 10222 10247
subst 10176 10177 7 10219 10248
subst 10176 7 17 1729 10249
mp 10173 10174 10250
intro 10251
mp 973 10171 10252
mp 10167 10253 1729
mp 6944 10163 10254
* 6501 5
s 9498
= 10256 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
* 6010 1
* 6009 6009
* 6009 10266
s 10267
= 10265 10268
imp 10269 89
all 10270
= 341 6009
imp 10272 89
all 10273
imp 10274 89
spec 901 930 1729
= 341 231
imp 10277 89
all 10278
imp 10279 89
imp 838 10280
imp 7113 10281
spec 845 168 1729
spec 10282 225 10283
mp 7109 10284 7144
mp 6390 10285 1729
mp 10275 10276 10286
* 226 655
s 10288
* 10289 5
s 9483
= 10290 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
* 223 17
* 223 6500
* 10299 10300
+ 10301 5
* 6501 10302
= 10303 10257
imp 10304 89
all 10305
imp 10306 89
* 246 6009
* 1961 10308
+ 10309 1
spec 10296 10310 1729
* 6010 10310
* 3782 10309
s 10313
= 10312 10314
spec 10305 10309 1729
= 10303 1
* 6010 10309
+ 10318 10265
* 6501 10301
+ 10320 10256
= 10321 1
+ 10318 10268
* 6500 6500
* 6500 10324
s 10325
+ 10320 10326
= 10327 1
* 1047 10309
s 10329
+ 10318 10330
* 4440 10301
s 10332
+ 10320 10333
= 10334 1
+ 6010 1047
* 10336 10309
s 10337
+ 6501 4440
* 10339 10301
s 10340
* 1 10301
s 10342
= 10341 10343
= 1 3837
= 3837 1
+ 246 168
* 10347 567
s 10348
+ 223 246
* 10350 515
s 10351
= 10352 1
+ 6009 1047
s 10354
= 1 10339
+ 6501 1
+ 6500 1
s 10358
= 10357 10359
spec 11 6009 1729
spec 10360 1047 10361
refl 10336
law 10363
subst 10356 10336 10355 10362 10364
= 10352 193
* 10350 1
+ 234 251
= 10367 10368
+ 226 5
* 10370 1
* 226 1
+ 10372 59
= 10371 10373
all 10374
spec 80 246 1729
spec 10375 168 10376
spec 10369 567 10377
refl 10349
law 10379
subst 10366 10348 10354 10378 10380
subst 10353 10355 10336 10365 10381
* 1 515
s 10383
= 3837 10384
+ 246 17
s 10386
= 1 10350
addS 246 17
law 10389
refl 10347
law 10391
subst 10388 10347 10387 10390 10392
+ 223 112
= 1 10394
refl 10386
law 10396
subst 10395 10386 127 1729 10397
subst 2904 127 10386 10398 2906
subst 7775 10387 10347 10393 10399
refl 3782
law 10401
subst 10385 223 10347 10400 10402
subst 10346 10349 10336 10382 10403
subst 10345 3782 10336 10404 10402
refl 10338
law 10406
subst 10344 10336 3782 10405 10407
+ 10318 10329
s 10409
+ 10320 10332
s 10411
= 10412 193
= 1 10340
* 10339 1
* 6501 1
* 4440 1
+ 10416 10417
= 10415 10418
+ 10289 5
* 10420 1
* 10289 1
+ 10422 59
= 10421 10423
all 10424
spec 80 6010 1729
spec 10425 1047 10426
spec 10419 10309 10427
refl 10337
law 10429
subst 10414 10337 10409 10428 10430
refl 10410
law 10432
subst 10413 10409 10337 10431 10433
addS 10318 10329
law 10435
subst 10335 10410 10338 10434 10436
subst 10335 10338 10314 10408 10437
+ 10320 193
= 10327 10439
= 1 10332
= 10332 1
* 168 1961
* 567 10308
* 10443 10444
* 515 10300
* 1 10446
= 10447 10325
* 246 10299
= 1 10449
= 10449 1
* 168 5
* 246 10452
* 246 17
* 223 10454
= 10455 234
refl 10453
law 10457
subst 10456 10452 567 1729 10458
+ 9957 8226
+ 8250 10460
+ 5 10461
= 1 10455
= 10455 1
+ 5 8250
* 2564 10465
* 2500 8233
= 10467 1
+ 10465 10460
+ 8233 1
+ 17 9649
= 10470 10471
spec 7504 8250 7505
spec 10472 10460 10473
* 51 10465
* 112 10465
+ 10475 10476
* 51 8233
* 127 8233
+ 10478 10479
= 10480 1
+ 10465 10476
+ 8233 10479
= 10483 10470
= 10479 1
+ 8226 9957
+ 1 8251
= 9617 10487
spec 15 8226 1729
spec 10488 9957 10489
* 112 8250
+ 148 10491
* 127 8228
+ 146 10493
= 10494 1
+ 8226 10491
+ 8251 10493
= 10497 9617
= 10493 1
* 5 903
* 17 8221
= 10501 70
refl 10500
law 10503
subst 10502 903 8228 8639 10504
* 8226 17
* 8251 1
* 17 8097
= 10507 10508
spec 9685 112 9686
spec 10509 17 10510
* 148 17
* 146 112
= 10513 8734
refl 10512
law 10515
subst 10514 148 8226 8975 10516
= 1 10513
* 146 1
* 127 70
= 10519 10520
spec 8950 5 8951
spec 10521 17 10522
subst 10518 10512 10491 10523 10516
subst 10499 10512 10506 10517 10524
subst 10499 10506 10500 10511 10525
subst 10499 10500 9957 10505 10526
refl 10496
law 10528
subst 10498 10491 9957 10527 10529
+ 1 10493
= 10494 10531
refl 10492
law 10533
subst 10532 148 8226 8975 10534
subst 10495 10496 10486 10530 10535
* 127 25
+ 146 8097
= 10537 10538
* 225 8
+ 8099 7760
= 10540 10541
all 10542
spec 74 112 1729
spec 10543 5 10544
spec 10539 8250 10545
subst 10485 10492 10486 10536 10546
subst 10485 10486 10460 10490 10547
refl 10482
law 10549
subst 10484 10476 10460 10548 10550
+ 1 10479
= 10480 10552
= 10478 1
* 51 8250
+ 342 10555
+ 3686 9021
= 10557 1
+ 5 10555
+ 17 9021
= 10560 25
spec 56 8250 1729
refl 10559
law 10563
subst 10561 10555 8250 10562 10564
+ 1 9021
= 10557 10566
refl 10556
law 10568
subst 10567 342 5 9035 10569
subst 10558 10559 10465 10565 10570
spec 9042 8250 9048
subst 10554 10556 10465 10571 10572
refl 10477
law 10574
subst 10553 10475 10465 10573 10575
subst 10481 10482 10469 10551 10576
spec 9143 10465 9144
subst 10468 10477 10469 10577 10578
subst 10468 10469 10462 10474 10579
* 2564 10452
* 2500 10454
= 10582 9141
= 10454 1
* 2562 5
* 2564 17
= 10586 1
+ 342 69
+ 3686 903
= 10589 1
+ 5 69
+ 17 903
= 10592 25
refl 10591
law 10594
subst 10593 69 8250 9858 10595
= 10589 9982
refl 10588
law 10598
subst 10597 342 5 9035 10599
subst 10590 10591 10465 10596 10600
= 9122 9125
spec 7767 17 7768
spec 10602 5 10603
subst 10587 10588 10465 10601 10604
= 10454 9585
refl 10452
law 10607
subst 10606 168 2562 2607 10608
subst 10584 10585 10465 10605 10609
refl 10581
law 10611
subst 10583 10452 10465 10610 10612
* 1 10454
= 10455 10614
subst 10615 246 2564 8611 10458
subst 10464 10581 10466 10613 10616
subst 10464 10466 10462 10580 10617
subst 10463 10453 10462 10618 10458
+ 5 8226
* 2562 10620
+ 17 8251
* 2564 10622
= 10623 1
+ 8250 9957
+ 10620 10625
+ 8228 10056
+ 10622 10627
= 10628 1
+ 8226 10625
+ 5 10630
+ 8251 10627
+ 17 10632
= 10633 25
= 10632 1
+ 8250 10486
+ 8251 10056
+ 8228 10637
= 10638 9649
refl 10636
law 10640
subst 10639 10486 10460 10490 10641
+ 8251 9649
+ 8228 9617
= 10643 10644
+ 8360 8
+ 8360 1
+ 5 10647
= 10646 10648
all 10649
spec 34 8226 1729
spec 10650 8250 10651
spec 10645 9957 10652
subst 10635 10636 10461 10642 10653
refl 10631
law 10655
subst 10634 10630 10461 10654 10656
+ 10622 1
+ 17 9617
= 10658 10659
spec 7504 8226 7505
spec 10660 10625 10661
subst 10629 10631 10462 10657 10662
* 51 10620
* 17 10620
+ 10664 10665
* 51 10622
* 112 10622
+ 10667 10668
= 10669 1
+ 10620 10665
+ 10622 10668
= 10672 10658
= 10668 1
+ 69 10092
* 112 8251
+ 903 10676
= 10677 1
+ 8250 10092
+ 8228 10676
= 10680 9649
= 10676 1
* 8250 112
spec 9723 112 9724
* 903 127
= 10685 8089
refl 10102
law 10687
subst 10686 69 8250 9858 10688
= 1 10685
spec 10000 112 10001
subst 10690 10102 10092 10691 10688
subst 10682 10102 10683 10689 10692
subst 10682 10683 9957 10684 10693
refl 10679
law 10695
subst 10681 10092 9957 10694 10696
+ 1 10676
= 10677 10698
refl 10675
law 10700
subst 10699 69 8250 9858 10701
subst 10678 10679 10625 10697 10702
* 112 25
+ 903 847
= 10704 10705
spec 8447 5 8448
spec 10706 8226 10707
subst 10674 10675 10625 10703 10708
refl 10671
law 10710
subst 10673 10665 10625 10709 10711
+ 1 10668
= 10669 10713
= 10667 1
+ 342 9760
* 51 8251
+ 3686 10717
= 10718 1
+ 5 9760
+ 17 10717
= 10721 25
spec 56 8226 1729
refl 10720
law 10724
subst 10722 9760 8226 10723 10725
+ 1 10717
= 10718 10727
refl 10716
law 10729
subst 10728 342 5 9035 10730
subst 10719 10720 10620 10726 10731
spec 9042 8226 9048
subst 10715 10716 10620 10732 10733
refl 10666
law 10735
subst 10714 10664 10620 10734 10736
subst 10670 10671 10626 10712 10737
spec 10602 10620 10603
subst 10624 10666 10626 10738 10739
subst 10624 10626 10462 10663 10740
* 2562 1961
* 2564 10299
= 10743 9122
= 10299 1
* 2564 5
* 2500 17
= 10747 1
+ 342 148
+ 3686 146
= 10750 1
+ 5 148
+ 17 146
= 10753 25
refl 10752
law 10755
subst 10754 148 8226 8975 10756
+ 1 146
= 10750 10758
refl 10749
law 10760
subst 10759 342 5 9035 10761
subst 10751 10752 10620 10757 10762
spec 9143 5 9144
subst 10748 10749 10620 10763 10764
= 10299 9585
refl 1961
law 10767
subst 10766 246 2564 8611 10768
subst 10745 10746 10620 10765 10769
refl 10742
law 10771
subst 10744 1961 10620 10770 10772
* 1 10299
= 10449 10774
refl 10443
law 10776
subst 10775 168 2562 2607 10777
subst 10451 10742 10621 10773 10778
subst 10451 10621 10462 10741 10779
subst 10451 10462 10453 10619 10780
subst 10451 10453 6009 10459 10781
subst 10450 10443 6009 10782 10777
* 6500 1
= 10784 10325
= 1 10446
= 10446 1
* 567 246
* 10788 6009
* 515 223
* 10790 6500
* 1 6500
= 10791 10792
* 515 1
= 10794 10383
spec 66 567 1729
spec 10795 246 10796
refl 10789
law 10798
subst 10793 10788 6009 10797 10799
= 1 10791
* 10790 1
* 515 234
= 10802 10803
* 655 5
* 10805 1
* 655 59
= 10806 10807
all 10808
spec 86 567 1729
spec 10809 246 10810
spec 10804 6009 10811
subst 10801 10789 10444 10812 10799
subst 10787 10789 10266 10800 10813
refl 10444
law 10815
subst 10786 10444 10266 10814 10816
refl 10267
law 10818
subst 10785 10266 10444 10817 10819
subst 10448 6009 10443 10783 10820
* 10299 1
* 4440 10822
* 10449 10794
= 10823 10824
* 4459 59
* 655 1
* 231 10827
= 10826 10828
all 10829
* 3552 59
* 664 70
= 10831 10832
all 10833
all 10834
spec 909 168 1729
spec 10835 567 10836
spec 10830 1961 10837
spec 10825 10308 10838
subst 10442 10445 10267 10821 10839
refl 10329
law 10841
subst 10441 10329 10267 10840 10842
refl 10323
law 10844
subst 10440 10267 10329 10843 10845
subst 10328 10331 10314 10438 10846
+ 10320 1
= 10321 10848
refl 10319
law 10850
subst 10849 10265 10268 1729 10851
subst 10322 10323 10314 10847 10852
+ 10301 1
* 6501 10854
+ 10320 10416
= 10855 10856
* 10289 8
+ 10290 10422
= 10858 10859
all 10860
spec 74 6010 1729
spec 10861 10309 10862
spec 10857 1 10863
subst 10317 10319 10314 10853 10864
mp 10315 10316 10865
intro 10866
mp 10307 10311 10867
intro 10868
mp 10298 1729 10869
intro 10870
gen 10871
mp 10271 10287 10872
intro 10873
dne 10874
mp 10264 1729 10875
intro 10876
gen 10877
mp 10160 10255 10878
intro 10879
dne 10880
mp 10157 1729 10881
intro 10882
gen 10883
mp 218 1729 10884
intro 10885
dne 10886
intro 10887
intro 10888
intro 10889
intro 10890
gen 10891
gen 10892
gen 10893
gen 10894
mp 951 10147 10895
intro 10896
* 8221 69
= 10898 1
* 112 83
* 112 69
* 127 10901
= 10902 1
* 112 8549
* 146 148
= 1 10905
spec 10521 70 10522
refl 905
law 10908
subst 10906 905 10904 10907 10909
= 10902 8097
= 10901 1
* 17 148
= 1 10913
= 10913 1
= 10913 70
refl 8549
law 10917
subst 10916 70 9585 9709 10918
subst 10915 10090 9953 10111 10919
subst 10914 8549 9953 10920 10918
* 17 64
= 10491 1
* 1 69
= 10500 59
refl 10924
law 10926
subst 10925 69 8250 9858 10927
* 9585 5
spec 9701 5 9702
* 70 5
= 10512 9585
refl 10931
law 10933
subst 10932 70 9585 9709 10934
= 1 10512
spec 9684 5 9714
subst 10936 10931 10922 10937 10934
subst 10923 10931 10929 10935 10938
subst 10923 10929 10924 10930 10939
subst 10923 10924 9953 10928 10940
= 10901 847
refl 83
law 10943
subst 10942 59 64 9677 10944
subst 10912 10922 9953 10941 10945
subst 10912 9953 8549 10921 10946
refl 10900
law 10948
subst 10911 83 8549 10947 10949
subst 10903 10904 905 10910 10950
spec 8949 59 8952
subst 10899 10900 905 10951 10952
gen 10953
gen 10954
gen 10955
gen 10956
mp 910 10897 10957
intro 10958
spec 892 1 1729
mp 838 10960 1729
* 168 1
* 17 9582
s 10963
= 10962 10964
imp 10965 89
all 10966
imp 10967 89
s 59
* 6 10969
= 10970 896
spec 10966 10969 1729
s 64
* 193 10973
* 1 1
* 1 10975
s 10976
= 10974 10977
subst 2934 5 193 1729 2966
* 6 5
s 10980
* 2903 10981
= 10982 1
+ 10975 10976
+ 10975 10984
+ 10975 10985
+ 1 10986
+ 1 10987
+ 1 10988
+ 51 10989
+ 51 10990
* 193 193
* 193 10992
s 10993
* 6 6
* 6 10995
s 10996
= 1 10997
= 10997 1
+ 10990 51
+ 894 895
+ 894 11001
+ 894 11002
+ 5 11003
+ 5 11004
+ 5 11005
+ 51 11006
+ 11007 51
= 11008 1
+ 10989 51
+ 51 11010
+ 11006 51
+ 51 11012
= 11013 341
= 11012 1
+ 51 10988
+ 1 11016
spec 9078 10988 9080
+ 10988 51
+ 1 11019
+ 11005 51
+ 5 11021
= 11022 8
= 11021 1
+ 51 10987
+ 1 11025
spec 9078 10987 9080
+ 10987 51
+ 1 11028
+ 11004 51
+ 5 11030
= 11031 8
= 11030 1
+ 51 10986
+ 1 11034
spec 9078 10986 9080
+ 10986 51
+ 1 11037
+ 11003 51
+ 5 11039
= 11040 8
= 11039 1
+ 51 10985
+ 10975 11043
+ 894 341
+ 894 1
+ 51 11046
= 11045 11047
+ 9582 8
+ 9582 1
+ 5 11050
= 11049 11051
all 11052
spec 34 10975 1729
spec 11053 51 11054
spec 11048 10985 11055
+ 10985 51
+ 10975 11057
+ 11002 51
+ 894 11059
= 11060 11046
= 11059 1
+ 51 10984
+ 10975 11063
spec 11048 10984 11055
+ 10984 51
+ 10975 11066
+ 11001 51
+ 894 11068
= 11069 11046
= 11068 1
+ 51 10976
+ 10975 11072
spec 11048 10976 11055
+ 10976 51
+ 10975 11075
+ 895 51
+ 894 11077
= 11078 11046
+ 895 1
+ 1 895
= 11080 11081
spec 15 10976 1729
spec 11082 51 11083
refl 11076
law 11085
subst 11079 11075 11072 11084 11086
+ 11001 1
+ 894 11080
= 11088 11089
+ 9582 5
+ 11091 1
= 11092 11049
all 11093
spec 23 10975 1729
spec 11094 10976 11095
spec 11090 51 11096
subst 11071 11076 11073 11087 11097
subst 11071 11073 11063 11074 11098
refl 11067
law 11100
subst 11070 11066 11063 11099 11101
+ 11002 1
+ 894 11088
= 11103 11104
spec 11094 10984 11095
spec 11105 51 11106
subst 11062 11067 11064 11102 11107
subst 11062 11064 11043 11065 11108
refl 11058
law 11110
subst 11061 11057 11043 11109 11111
+ 11003 1
+ 894 11103
= 11113 11114
spec 11094 10985 11095
spec 11115 51 11116
subst 11042 11058 11044 11112 11117
subst 11042 11044 11034 11056 11118
refl 11038
law 11120
subst 11041 11037 11034 11119 11121
+ 11004 1
+ 5 11113
= 11123 11124
spec 22 10986 7547
spec 11125 51 11126
subst 11033 11038 11035 11122 11127
subst 11033 11035 11025 11036 11128
refl 11029
law 11130
subst 11032 11028 11025 11129 11131
+ 11005 1
+ 5 11123
= 11133 11134
spec 22 10987 7547
spec 11135 51 11136
subst 11024 11029 11026 11132 11137
subst 11024 11026 11016 11027 11138
refl 11020
law 11140
subst 11023 11019 11016 11139 11141
+ 11006 1
+ 5 11133
= 11143 11144
spec 22 10988 7547
spec 11145 51 11146
subst 11015 11020 11017 11142 11147
subst 11015 11017 10990 11018 11148
refl 11011
law 11150
subst 11014 11010 10990 11149 11151
+ 11007 1
+ 51 11143
= 11153 11154
spec 9632 10989 9633
spec 11155 51 11156
subst 11009 11011 10991 11152 11157
s 10990
= 1 11008
+ 10990 0
s 11161
+ 11007 0
s 11163
= 11164 193
add0 10990
law 11166
refl 11162
law 11168
subst 11165 11161 10990 11167 11169
addS 10990 0
law 11171
subst 11009 11162 11159 11170 11172
refl 11000
law 11174
subst 11160 11000 11159 11173 11175
= 10997 193
= 10996 1
+ 1 10975
+ 1 11179
+ 51 11180
* 341 11181
+ 5 894
+ 5 11183
+ 51 11184
* 7763 11185
= 11186 1
+ 1 10985
+ 11181 11188
+ 5 11002
+ 11185 11190
= 11191 1
+ 11180 11188
+ 51 11193
+ 11184 11190
+ 51 11195
= 11196 341
= 11195 1
+ 11179 11188
+ 1 11199
+ 11183 11190
+ 5 11201
= 11202 8
= 11201 1
+ 10975 11188
+ 1 11205
+ 894 11190
+ 5 11207
= 11208 8
+ 894 8
+ 5 11046
= 11210 11211
spec 11053 1 11054
spec 11212 10985 11213
refl 11206
law 11215
subst 11209 11205 10987 11214 11216
+ 11183 1
= 11218 11211
spec 22 10975 7547
spec 11219 11188 11220
subst 11204 11206 10988 11217 11221
refl 11200
law 11223
subst 11203 11199 10988 11222 11224
+ 11184 1
+ 5 11218
= 11226 11227
spec 22 11179 7547
spec 11228 11188 11229
subst 11198 11200 10989 11225 11230
refl 11194
law 11232
subst 11197 11193 10989 11231 11233
+ 11185 1
+ 51 11226
= 11235 11236
spec 9632 11180 9633
spec 11237 11188 11238
subst 11192 11194 10990 11234 11239
* 51 11181
* 1 11181
+ 11241 11242
* 51 11185
* 5 11185
+ 11244 11245
= 11246 1
+ 11181 11242
+ 11185 11245
= 11249 11235
= 11245 1
* 1 11180
+ 52 11252
* 5 11184
+ 7597 11254
= 11255 1
+ 1 11252
+ 5 11254
= 11258 8
= 11254 1
* 1 11179
+ 10975 11261
* 5 11183
+ 894 11263
= 11264 11046
* 5 8
+ 894 59
= 11266 11267
spec 73 1 7651
spec 11268 10975 11269
refl 11262
law 11271
subst 11265 11261 10984 11270 11272
spec 11268 11179 11269
subst 11260 11262 10985 11273 11274
refl 11257
law 11276
subst 11259 11252 10985 11275 11277
+ 1 11254
= 11255 11279
refl 11253
law 11281
subst 11280 52 1 7659 11282
subst 11256 11257 11188 11278 11283
spec 7666 11180 7667
subst 11251 11253 11188 11284 11285
refl 11248
law 11287
subst 11250 11242 11188 11286 11288
+ 1 11245
= 11246 11290
= 11244 1
* 51 11180
+ 9757 11293
* 51 11184
+ 9757 11295
= 11296 1
+ 51 11293
+ 51 11295
= 11299 341
= 11295 1
* 51 11179
+ 55 11302
* 51 11183
+ 342 11304
= 11305 1
+ 1 11302
+ 5 11304
= 11308 8
= 11304 1
* 51 10975
+ 55 11311
* 51 894
+ 342 11313
= 11314 1
+ 1 11311
+ 5 11313
= 11317 8
spec 56 10975 1729
refl 11316
law 11320
subst 11318 11311 10975 11319 11321
+ 1 11313
= 11314 11323
refl 11312
law 11325
subst 11324 55 1 8156 11326
subst 11315 11316 11179 11322 11327
spec 9046 1 9047
spec 9045 10975 11329
subst 11310 11312 11179 11328 11330
refl 11307
law 11332
subst 11309 11302 11179 11331 11333
+ 1 11304
= 11305 11335
refl 11303
law 11337
subst 11336 55 1 8156 11338
subst 11306 11307 11180 11334 11339
spec 9045 11179 11329
subst 11301 11303 11180 11340 11341
refl 11298
law 11343
subst 11300 11293 11180 11342 11344
+ 1 11295
= 11296 11346
refl 11294
law 11348
subst 11347 9757 51 9772 11349
subst 11297 11298 11181 11345 11350
spec 9779 11180 9780
subst 11292 11294 11181 11351 11352
refl 11243
law 11354
subst 11291 11241 11181 11353 11355
subst 11247 11248 11189 11289 11356
spec 7767 1 7768
spec 7766 11181 11358
subst 11187 11243 11189 11357 11359
subst 11187 11189 10990 11240 11360
* 341 10992
* 7763 10995
= 11363 7764
= 10995 1
* 341 341
* 7763 7763
= 11367 1
+ 341 11179
spec 9631 11179 10221
* 1 341
+ 9777 11371
* 51 7763
* 5 7763
+ 11373 11374
= 11375 1
+ 341 11371
+ 7763 11374
= 11378 9630
= 11374 1
+ 52 10975
+ 7597 894
+ 1 894
= 11382 11383
refl 11381
law 11385
subst 11384 52 1 7659 11386
spec 7666 1 7667
subst 11380 11381 11179 11387 11388
refl 11377
law 11390
subst 11379 11371 11179 11389 11391
+ 1 11374
= 11375 11393
= 11373 1
+ 9757 342
= 11396 1
+ 51 55
+ 51 342
= 11399 341
refl 11398
law 11401
subst 11400 55 1 8156 11402
+ 1 342
= 11396 11404
refl 9778
law 11406
subst 11405 9757 51 9772 11407
subst 11397 11398 341 11403 11408
spec 9779 1 9780
subst 11395 9778 341 11409 11410
refl 11372
law 11412
subst 11394 9777 341 11411 11413
subst 11376 11377 11369 11392 11414
spec 7766 341 11358
subst 11368 11372 11369 11415 11416
subst 11368 11369 11181 11370 11417
* 341 193
* 7763 6
= 11420 7764
refl 11419
law 11422
subst 11421 193 341 10244 11423
* 1 6
= 10995 11425
refl 10992
law 11427
subst 11426 193 341 10244 11428
subst 11365 11419 11366 11424 11429
subst 11365 11366 11181 11418 11430
refl 11362
law 11432
subst 11364 10992 11181 11431 11433
* 1 10995
= 10996 11435
refl 10993
law 11437
subst 11436 193 341 10244 11438
subst 11178 11362 11182 11434 11439
subst 11178 11182 10990 11361 11440
refl 10994
law 11442
subst 11177 10993 10990 11441 11443
subst 10999 11159 11000 11176 11444
subst 10999 11000 10991 11158 11445
subst 10998 10994 10991 11446 11443
+ 51 341
+ 51 11179
* 11448 11449
+ 51 7763
+ 51 11183
* 11451 11452
= 11453 1
+ 1 11188
+ 51 11455
+ 11449 11456
+ 5 11190
+ 51 11458
+ 11452 11459
= 11460 1
+ 11179 11456
+ 51 11462
+ 11183 11459
+ 51 11464
= 11465 341
= 11464 1
+ 10975 11456
+ 1 11468
+ 894 11459
+ 5 11470
= 11471 8
= 11470 1
+ 10975 11455
+ 51 11474
+ 894 11458
+ 51 11476
= 11477 341
= 11476 1
spec 11212 11188 11213
subst 11479 11206 10988 11217 11480
refl 11475
law 11482
subst 11478 11474 10988 11481 11483
spec 11048 11455 11055
subst 11473 11475 11016 11484 11485
refl 11469
law 11487
subst 11472 11468 11016 11486 11488
spec 11219 11456 11220
subst 11467 11469 11017 11489 11490
subst 11467 11017 10990 11018 11491
refl 11463
law 11493
subst 11466 11462 10990 11492 11494
+ 11452 1
+ 51 11218
= 11496 11497
spec 9632 11179 9633
spec 11498 11456 11499
subst 11461 11463 10991 11495 11500
* 51 11449
* 341 11449
+ 11502 11503
* 51 11452
* 7763 11452
+ 11505 11506
= 11507 1
+ 11449 11503
+ 11452 11506
= 11510 11496
= 11506 1
+ 1 10984
+ 11449 11513
+ 5 11001
+ 11452 11515
= 11516 1
+ 11179 11513
+ 51 11518
+ 11183 11515
+ 51 11520
= 11521 341
= 11520 1
+ 10975 11513
+ 1 11524
+ 894 11515
+ 5 11526
= 11527 8
spec 11212 10984 11213
refl 11525
law 11530
subst 11528 11524 11188 11529 11531
spec 11219 11513 11220
subst 11523 11525 11455 11532 11533
refl 11519
law 11535
subst 11522 11518 11455 11534 11536
spec 11498 11513 11499
subst 11517 11519 11456 11537 11538
* 1 11449
+ 11502 11540
* 5 11452
+ 11505 11542
= 11543 1
+ 11449 11540
+ 11452 11542
= 11546 11496
= 11542 1
+ 52 11261
+ 7597 11263
= 11550 1
+ 1 11261
+ 5 11263
= 11553 8
refl 11552
law 11555
subst 11554 11261 10984 11270 11556
+ 1 11263
= 11550 11558
refl 11549
law 11560
subst 11559 52 1 7659 11561
subst 11551 11552 11513 11557 11562
spec 7666 11179 7667
subst 11548 11549 11513 11563 11564
refl 11545
law 11566
subst 11547 11540 11513 11565 11567
+ 1 11542
= 11543 11569
= 11505 1
+ 9757 11302
+ 9757 11304
= 11573 1
+ 51 11302
+ 51 11304
= 11576 341
refl 11575
law 11578
subst 11577 11302 11179 11331 11579
= 11573 11335
refl 11572
law 11582
subst 11581 9757 51 9772 11583
subst 11574 11575 11449 11580 11584
spec 9779 11179 9780
subst 11571 11572 11449 11585 11586
refl 11541
law 11588
subst 11570 11502 11449 11587 11589
subst 11544 11545 11514 11568 11590
spec 7766 11449 11358
subst 11512 11541 11514 11591 11592
subst 11512 11514 11456 11539 11593
refl 11509
law 11595
subst 11511 11503 11456 11594 11596
+ 1 11506
= 11507 11598
refl 11504
law 11600
subst 11599 11502 11449 11587 11601
subst 11508 11509 11457 11597 11602
* 11451 1
+ 55 7764
= 11604 11605
spec 7767 341 7768
spec 11606 11449 11607
subst 11454 11504 11457 11603 11608
subst 11454 11457 10991 11501 11609
* 193 1
s 11611
* 11448 11612
* 11451 10981
= 11614 11604
= 10981 1
+ 11179 51
+ 11183 51
= 11618 1
+ 51 10975
+ 1 11620
spec 9078 10975 9080
+ 10975 51
+ 1 11623
+ 894 51
+ 5 11625
= 11626 8
= 11046 11383
spec 15 10975 1729
spec 11628 51 11629
refl 11624
law 11631
subst 11627 11623 11620 11630 11632
spec 11219 51 11220
subst 11619 11624 11621 11633 11634
subst 11619 11621 11449 11622 11635
s 11179
= 1 11618
+ 11179 0
s 11639
+ 11183 0
s 11641
= 11642 193
add0 11179
law 11644
refl 11640
law 11646
subst 11643 11639 11179 11645 11647
addS 11179 0
law 11649
subst 11619 11640 11637 11648 11650
refl 11617
law 11652
subst 11638 11617 11637 11651 11653
= 10981 193
= 10980 1
* 341 1
* 7763 5
= 11658 1
+ 55 10975
+ 342 894
= 11661 11383
refl 11660
law 11663
subst 11662 55 1 8156 11664
spec 7766 1 11358
subst 11659 11660 11179 11665 11666
= 10980 64
refl 11611
law 11669
subst 11668 193 341 10244 11670
subst 11656 11657 11179 11667 11671
refl 11612
law 11673
subst 11655 11611 11179 11672 11674
subst 11616 11637 11617 11654 11675
subst 11616 11617 11449 11636 11676
refl 11613
law 11678
subst 11615 11612 11449 11677 11679
* 1 10981
= 10982 11681
s 193
= 2903 1
+ 341 51
+ 7763 51
= 11686 1
+ 51 10225
+ 51 10196
= 11689 341
refl 11688
law 11691
subst 11690 10225 341 10227 11692
spec 9631 51 10221
subst 11687 11688 11448 11693 11694
s 341
= 1 11686
+ 341 0
s 11698
+ 7763 0
s 11700
= 11701 193
add0 341
law 11703
refl 11699
law 11705
subst 11702 11698 341 11704 11706
addS 341 0
law 11708
subst 11687 11699 11696 11707 11709
refl 11685
law 11711
subst 11697 11685 11696 11710 11712
= 2903 193
refl 11683
law 11715
subst 11714 193 341 10244 11716
subst 11684 11696 11685 11713 11717
subst 11684 11685 11448 11695 11718
* 11683 11612
refl 11720
law 11721
subst 11682 11683 11448 11719 11722
subst 10983 11613 11450 11680 11723
subst 10983 11450 10991 11610 11724
subst 10983 10991 10994 11447 11725
subst 10978 193 5 10979 11726
mp 10971 10972 11727
intro 11728
mp 10968 1729 11729
intro 11730
gen 11731
mp 196 10961 11732
intro 11733
dne 11734
intro 11735
gen 11736
mp 902 10959 11737
intro 11738
spec 198 1 1729
= 0 1
imp 11741 89
imp 838 11742
spec 189 0 1729
spec 11743 1 11744
mp 838 11745 1729
subst 9477 1 0 1729 9479
mp 11741 11746 11747
intro 11748
mp 192 11740 11749
intro 11750
gen 11751
mp 893 11739 11752
intro 11753
= 8 246
imp 11755 89
all 11756
imp 11757 89
imp 11758 877
imp 838 11759
all 11760
imp 11761 881
imp 11762 89
imp 11763 89
imp 838 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 889 11769
all 11770
= 8 0
imp 11772 89
all 11773
imp 11774 89
imp 11775 877
imp 838 11776
all 11777
imp 11778 200
imp 11779 89
imp 11780 89
imp 838 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
ind 889
= 59 168
imp 11788 89
all 11789
imp 11790 89
imp 11775 11791
imp 838 11792
all 11793
imp 102 89
imp 11794 11795
imp 11796 89
imp 11797 89
imp 490 11798
imp 11799 89
spec 11784 193 1729
mp 490 1729 10162
= 341 0
imp 11803 89
all 11804
imp 11805 89
spec 181 0 1729
imp 108 838
imp 834 11808
all 11809
spec 125 51 1729
spec 11810 1 11811
spec 11809 0 11812
mp 838 11813 1729
mp 11775 11814 1729
mp 11806 11807 11815
intro 11816
dne 11817
intro 11818
intro 11819
gen 11820
mp 11794 1729 11821
mp 102 11822 6888
intro 11823
mp 11797 11802 11824
intro 11825
mp 11800 11801 11826
intro 11827
mp 11786 11787 11828
= 8 223
imp 11830 89
all 11831
imp 11832 89
imp 11833 877
imp 838 11834
all 11835
imp 1094 89
imp 11836 11837
imp 11838 89
imp 11839 89
imp 838 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
* 5 168
= 341 11846
imp 11847 89
all 11848
imp 11849 89
* 17 246
= 59 11851
imp 11852 89
all 11853
imp 11854 89
imp 11758 11855
imp 838 11856
all 11857
= 113 11846
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11858 11863
imp 11864 89
imp 11865 89
imp 11850 11866
imp 11867 89
spec 11843 11425 1729
= 341 168
imp 11870 89
all 11871
imp 11872 89
spec 845 1 1729
spec 844 6 11874
mp 838 11875 1729
spec 490 5 1729
mp 11873 11876 11877
mp 11850 1729 11878
= 1 168
imp 11880 89
= 70 112
imp 11882 89
all 11883
imp 11884 89
= 70 148
imp 11886 89
all 11887
imp 11888 89
imp 11885 11889
spec 858 1 1729
spec 857 5 11891
spec 11890 168 11892
imp 918 966
imp 838 11894
spec 11895 1 1729
mp 838 11896 1729
spec 860 17 9461
spec 209 168 9459
mp 11758 11899 1729
mp 11881 11900 1729
mp 263 11898 11901
mp 873 11897 11902
mp 877 11893 11903
mp 11855 1729 11904
intro 11905
= 64 11846
spec 11853 5 1729
= 9585 11851
subst 9477 1 168 1729 9479
* 1 246
= 251 11911
spec 66 168 1729
spec 11912 5 11913
subst 11909 168 1 11910 11914
mp 11907 11908 11915
intro 11916
mp 11855 1729 11917
intro 11918
mp 11881 11906 11919
intro 11920
dne 11921
intro 11922
intro 11923
gen 11924
mp 11858 1729 11925
= 8 11846
imp 11927 89
all 11928
imp 11929 89
spec 5965 1 5966
spec 7062 11425 11931
mp 121 11932 1729
spec 868 1 1729
spec 867 6 11934
mp 11873 11935 11877
mp 11930 11933 11936
mp 11862 11926 11937
intro 11938
mp 11865 11879 11939
intro 11940
mp 11868 11869 11941
intro 11942
intro 11943
mp 121 1729 1729
intro 11945
intro 11946
mp 882 1729 11947
intro 11948
dne 11949
mp 121 11944 11950
intro 11951
mp 880 1729 1729
intro 11953
intro 11954
mp 882 1729 11955
intro 11956
dne 11957
mp 880 11952 11958
intro 11959
mp 883 1729 1729
intro 11961
intro 11962
mp 885 1729 11963
intro 11964
dne 11965
mp 883 11960 11966
intro 11967
mp 885 1729 6137
intro 11969
dne 11970
mp 838 11968 11971
intro 11972
mp 886 11973 1729
mp 11845 1729 11974
intro 11975
gen 11976
mp 888 1729 11977
intro 11978
dne 11979
intro 11980
gen 11981
mp 11771 11829 11982
gen 11983
mp 891 11754 11984
intro 11985
+ 7600 1
= 11987 69
imp 11988 89
all 11989
imp 11990 89
= 25 7600
imp 11992 89
all 11993
imp 11994 89
= 113 8433
imp 11996 89
all 11997
imp 11998 89
+ 8433 1
= 12000 5
imp 12001 89
all 12002
imp 12003 89
imp 12004 121
imp 11999 12005
spec 7063 7597 7064
spec 12006 59 12007
= 5 7597
spec 2102 7597 2103
= 1 7600
refl 7597
law 12012
subst 12011 7597 5 7623 12013
mp 12009 12010 12014
mp 11995 12008 12015
= 12000 148
imp 12017 89
all 12018
imp 12019 89
imp 838 12020
imp 9268 12021
= 147 8444
imp 12023 89
all 12024
imp 12025 89
imp 108 12026
imp 7105 12027
all 12028
= 1532 112
imp 12030 89
all 12031
imp 12032 89
* 225 17
+ 12034 1
= 12035 148
imp 12036 89
all 12037
imp 12038 89
imp 108 12039
imp 12033 12040
all 12041
all 12042
spec 157 5 1729
spec 12043 5 12044
spec 12029 51 12045
spec 12022 1 12046
mp 6172 12047 6174
mp 838 12048 1729
mp 11991 12016 12049
intro 12050
gen 12051
gen 12052
mp 869 11986 12053
intro 12054
+ 2586 1
= 12056 10196
imp 12057 89
all 12058
imp 12059 89
= 2528 18
imp 12061 89
all 12062
imp 12063 89
imp 12064 2224
all 12065
spec 166 5 1729
spec 12066 1 12067
spec 164 51 12068
= 169 10196
imp 12070 89
all 12071
imp 12072 89
= 12056 168
imp 12074 89
all 12075
imp 12076 89
+ 2591 1
= 12078 246
imp 12079 89
all 12080
imp 12081 89
= 12078 5
imp 12083 89
all 12084
imp 12085 89
imp 6237 12086
imp 12082 12087
+ 2512 1
= 12089 17
imp 12090 89
all 12091
imp 12092 89
= 12089 5
imp 12094 89
all 12095
imp 12096 89
imp 108 12097
imp 12093 12098
all 12099
spec 125 10196 1729
spec 12100 6 12101
spec 12088 10225 12102
= 10196 6
imp 10199 12086
spec 110 10196 1729
spec 12105 6 12106
refl 6
law 12108
subst 11880 6 7763 10214 12109
subst 10199 7763 6 12110 10197
mp 12104 12107 12111
mp 12077 12103 12112
= 7 10196
imp 12114 89
all 12115
imp 12116 89
= 419 168
imp 12118 89
all 12119
imp 12120 89
imp 186 6237
imp 12121 12122
spec 6246 193 6247
spec 12123 10225 12124
mp 173 12125 1729
= 193 10225
imp 10224 186
spec 110 193 1729
spec 12128 10225 12129
subst 10228 10225 341 10227 10242
subst 10224 341 10225 12131 10244
mp 12127 12130 12132
mp 12117 12126 12133
mp 12073 12113 12134
mp 12060 12069 12135
intro 12136
gen 12137
gen 12138
mp 862 12055 12139
intro 12140
= 8097 903
imp 12142 89
all 12143
imp 12144 89
* 112 64
= 12146 69
spec 12143 64 1729
* 127 8250
= 12149 1
* 847 5
* 8444 17
= 12152 9585
refl 12151
law 12154
subst 12153 847 17 1729 12155
= 1 12152
spec 8950 1 8951
spec 8479 5 12158
subst 12157 12151 12146 12159 12155
subst 12150 12151 69 12156 12160
mp 12147 12148 12161
intro 12162
mp 12145 1729 12163
intro 12164
gen 12165
mp 850 1729 12166
intro 12167
dne 12168
intro 12169
gen 12170
gen 12171
gen 12172
mp 859 12141 12173
intro 12174
+ 9757 1
= 12176 69
imp 12177 89
all 12178
imp 12179 89
= 341 9757
imp 12181 89
all 12182
imp 12183 89
= 12176 5
imp 12185 89
all 12186
imp 12187 89
imp 12188 838
imp 12184 12189
spec 11810 9757 11811
spec 12190 59 12191
= 51 9757
= 51 1
imp 12194 838
spec 110 51 1729
spec 12195 9757 12196
= 1 9757
refl 9757
law 12199
subst 12198 9757 51 9772 12200
mp 12193 12197 12201
mp 12184 12192 12202
= 12176 148
imp 12204 89
all 12205
imp 12206 89
imp 838 12207
imp 1028 12208
= 7124 8444
imp 12210 89
all 12211
imp 12212 89
imp 108 12213
imp 914 12214
all 12215
spec 7139 5 7140
spec 12216 51 12217
spec 12209 1 12218
mp 834 12219 1729
mp 838 12220 1729
mp 12180 12203 12221
intro 12222
intro 12223
gen 12224
gen 12225
mp 846 12175 12226
intro 12227
s 357
s 12229
= 12230 349
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 347 12235
imp 12236 89
= 12230 366
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 364 12242
imp 12243 89
= 12230 314
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 312 12249
imp 12250 89
= 12230 387
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 385 12256
imp 12257 89
= 12230 405
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 403 12263
imp 12264 89
imp 12258 12265
imp 12251 12266
imp 452 12267
all 12268
all 12269
all 12270
imp 12244 89
imp 12271 12272
imp 12273 89
imp 12274 89
imp 12244 12275
imp 12276 89
imp 12277 89
imp 12237 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
spec 828 12230 1729
s 9757
= 341 12285
imp 12286 89
all 12287
imp 12288 89
* 1 12285
+ 12290 0
= 12230 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 12289 12296
imp 12297 89
* 357 51
s 12299
= 358 12300
imp 12301 89
all 12302
imp 12303 89
* 1 12300
+ 12305 51
= 12230 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12304 12311
imp 12312 89
* 246 51
s 12314
= 169 12315
imp 12316 89
all 12317
imp 12318 89
* 1 12315
+ 12320 17
= 12230 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 12319 12326
imp 12327 89
* 374 51
s 12329
= 7 12330
imp 12331 89
all 12332
imp 12333 89
* 1 12330
+ 12335 5
= 12230 12336
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 12334 12341
imp 12342 89
* 397 51
s 12344
= 396 12345
imp 12346 89
all 12347
imp 12348 89
* 1 12345
+ 12350 18
= 12230 12351
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 12349 12356
imp 12357 89
imp 12343 12358
imp 12328 12359
imp 452 12360
all 12361
all 12362
all 12363
imp 12313 89
imp 12364 12365
imp 12366 89
imp 12367 89
imp 12313 12368
imp 12369 89
imp 12370 89
imp 12298 12371
imp 12372 89
spec 12281 51 1729
+ 51 51
= 12375 12285
spec 12287 51 1729
= 1 12285
= 12285 1
= 1 12375
= 12375 1
+ 51 0
s 12382
= 12383 193
add0 51
law 12385
refl 12383
law 12387
subst 12384 12382 51 12386 12388
addS 51 0
law 12390
subst 12381 12383 357 12389 12391
refl 12375
law 12393
subst 12380 12375 357 12392 12394
= 12285 193
refl 12285
law 12397
subst 12396 9757 51 9772 12398
subst 12379 357 12375 12395 12399
subst 12378 12285 12375 12400 12398
mp 12376 12377 12401
intro 12402
mp 12289 1729 12403
* 357 12285
+ 12405 0
= 12230 12406
spec 12293 357 1729
= 12230 1
+ 51 12375
+ 51 12410
= 1 12406
= 12406 1
+ 12411 0
add0 12411
law 12415
= 12406 10230
= 12405 1
* 12375 12375
= 12419 1
+ 12375 12375
+ 12375 1
= 12422 11448
spec 9632 51 9633
spec 12423 12375 12424
* 51 12375
+ 12426 12426
= 12427 1
+ 12375 12426
= 12429 12422
= 12426 1
+ 9757 9757
= 12432 1
+ 51 9757
= 12434 341
refl 12434
law 12436
subst 12435 9757 51 9772 12437
+ 1 9757
= 12432 12439
refl 12432
law 12441
subst 12440 9757 51 9772 12442
subst 12433 12434 12375 12438 12443
spec 9779 51 9780
subst 12431 12432 12375 12444 12445
refl 12429
law 12447
subst 12430 12426 12375 12446 12448
+ 1 12426
= 12427 12450
refl 12427
law 12452
subst 12451 12426 12375 12446 12453
subst 12428 12429 12421 12449 12454
* 12375 1
+ 55 55
= 12456 12457
spec 7767 51 7768
spec 12458 12375 12459
subst 12420 12427 12421 12455 12460
subst 12420 12421 12411 12425 12461
* 12375 12285
= 12463 12456
refl 12463
law 12465
subst 12464 12285 12375 12400 12466
= 12405 12290
refl 12405
law 12469
subst 12468 357 12375 12395 12470
subst 12418 12463 12419 12467 12471
subst 12418 12419 12411 12462 12472
refl 12406
law 12474
subst 12417 12405 12411 12473 12475
subst 12413 12414 12411 12416 12476
subst 12412 12406 12411 12477 12475
+ 12410 51
= 12479 1
+ 12375 51
+ 51 12481
= 12482 341
spec 12423 51 12424
refl 12482
law 12485
subst 12483 12481 12410 12484 12486
+ 12410 1
+ 51 12422
= 12488 12489
spec 9632 12375 9633
spec 12490 51 12491
subst 12480 12482 12411 12487 12492
s 12410
= 1 12479
+ 12410 0
s 12496
= 12497 193
add0 12410
law 12499
refl 12497
law 12501
subst 12498 12496 12410 12500 12502
addS 12410 0
law 12504
subst 12480 12497 12494 12503 12505
refl 12479
law 12507
subst 12495 12479 12494 12506 12508
= 12230 193
= 12229 1
s 12375
= 1 12481
= 12481 1
+ 12375 0
s 12515
= 12516 193
add0 12375
law 12518
refl 12516
law 12520
subst 12517 12515 12375 12519 12521
addS 12375 0
law 12523
subst 12514 12516 12512 12522 12524
refl 12481
law 12526
subst 12513 12481 12512 12525 12527
= 12229 193
refl 12229
law 12530
subst 12529 357 12375 12395 12531
subst 12511 12512 12481 12528 12532
subst 12511 12481 12410 12484 12533
refl 12230
law 12535
subst 12510 12229 12410 12534 12536
subst 12409 12494 12479 12509 12537
subst 12409 12479 12411 12493 12538
subst 12409 12411 12406 12478 12539
mp 12407 12408 12540
intro 12541
mp 12295 12404 12542
intro 12543
mp 12298 1729 12544
+ 357 51
= 12546 12300
spec 12302 51 1729
= 12546 1
= 1 12300
= 12300 1
= 12300 193
= 12299 1
* 12375 51
= 12554 1
spec 12458 51 12459
subst 12555 12432 12375 12444 12556
= 12299 52
refl 12299
law 12559
subst 12558 357 12375 12395 12560
subst 12553 12554 12375 12557 12561
refl 12300
law 12563
subst 12552 12299 12375 12562 12564
subst 12551 12512 12481 12528 12565
subst 12551 12481 12410 12484 12566
subst 12550 12300 12410 12567 12564
= 12546 10225
refl 12546
law 12570
subst 12569 357 12375 12395 12571
subst 12549 12481 12410 12484 12572
subst 12549 12410 12300 12568 12573
mp 12547 12548 12574
intro 12575
mp 12304 1729 12576
* 51 12300
+ 12578 51
= 12230 12579
spec 12308 51 1729
= 1 12579
= 12579 1
= 12579 10225
= 12578 1
* 51 12410
= 12586 1
+ 9757 12426
= 12588 1
+ 51 12426
= 12590 341
refl 12590
law 12592
subst 12591 12426 12375 12446 12593
= 12588 12450
refl 12588
law 12596
subst 12595 9757 51 9772 12597
subst 12589 12590 12410 12594 12598
spec 9779 12375 9780
subst 12587 12588 12410 12599 12600
= 12578 55
refl 12578
law 12603
subst 12602 12300 12410 12567 12604
subst 12585 12586 12410 12601 12605
refl 12579
law 12607
subst 12584 12578 12410 12606 12608
subst 12583 12479 12411 12493 12609
subst 12582 12579 12411 12610 12608
subst 12409 12411 12579 12611 12539
mp 12580 12581 12612
intro 12613
mp 12310 12577 12614
intro 12615
mp 12313 1729 12616
= 375 246
imp 12618 89
all 12619
imp 12620 89
spec 181 168 1729
= 3776 51
imp 12623 89
all 12624
imp 12625 89
imp 838 3955
imp 12626 12627
spec 3968 51 3970
spec 12628 168 12629
mp 452 12630 1729
mp 7109 12631 7144
mp 12621 12622 12632
intro 12633
dne 12634
intro 12635
intro 12636
intro 12637
gen 12638
gen 12639
gen 12640
mp 12364 1729 12641
mp 12313 12642 12616
intro 12643
mp 12367 12617 12644
intro 12645
mp 12370 12545 12646
intro 12647
mp 12373 12374 12648
intro 12649
mp 12283 12284 12650
intro 12651
mp 830 12228 12652
intro 12653
imp 379 12267
all 12655
all 12656
all 12657
imp 12237 89
imp 12658 12659
imp 12660 89
imp 12661 89
imp 12244 12662
imp 12663 89
imp 12664 89
imp 12237 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
spec 813 12230 1729
imp 379 12360
all 12672
all 12673
all 12674
imp 12298 89
imp 12675 12676
imp 12677 89
imp 12678 89
imp 12313 12679
imp 12680 89
imp 12681 89
imp 12298 12682
imp 12683 89
spec 12668 51 1729
= 2 246
imp 12686 89
all 12687
imp 12688 89
= 3776 0
imp 12690 89
all 12691
imp 12692 89
imp 97 3955
imp 12693 12694
spec 3968 0 3970
spec 12695 168 12696
mp 379 12697 1729
spec 97 168 1729
mp 12689 12698 12699
mp 12621 12622 12700
intro 12701
dne 12702
intro 12703
intro 12704
intro 12705
gen 12706
gen 12707
gen 12708
mp 12675 1729 12709
mp 12298 12710 12544
intro 12711
mp 12678 12617 12712
intro 12713
mp 12681 12545 12714
intro 12715
mp 12684 12685 12716
intro 12717
mp 12670 12671 12718
intro 12719
mp 815 12654 12720
intro 12721
spec 798 1 1729
mp 724 1729 1729
intro 12724
intro 12725
mp 797 12723 12726
intro 12727
dne 12728
gen 12729
mp 800 12722 12730
intro 12731
= 224 1266
imp 12733 89
all 12734
imp 12735 89
+ 1271 127
= 17 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12736 12742
imp 12743 89
imp 12744 89
imp 1260 12745
imp 12746 89
imp 12747 89
imp 373 12748
imp 12749 89
imp 12750 89
imp 356 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 2752 104
imp 12759 12760
all 12761
all 12762
imp 12763 89
imp 795 12764
imp 12765 89
imp 798 12766
all 12767
imp 446 104
imp 2961 12769
all 12770
all 12771
= 224 360
imp 12773 89
all 12774
imp 12775 89
+ 365 127
= 17 12777
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 12776 12782
imp 12783 89
imp 12784 89
imp 456 12785
imp 12786 89
imp 12787 89
imp 373 12788
imp 12789 89
imp 12790 89
imp 356 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 483 104
imp 12799 12800
all 12801
all 12802
imp 12803 89
imp 12772 12804
imp 12805 89
ind 798
spec 447 1 1729
mp 446 12808 1729
subst 9477 1 0 12809 9479
mp 2961 2962 1729
subst 2101 0 1 12810 12811
intro 12812
intro 12813
gen 12814
gen 12815
mp 12772 1729 12816
spec 485 1 1729
mp 483 12818 1729
subst 9477 1 51 12819 9479
spec 485 5 1729
mp 12799 12821 1729
subst 2101 51 1 12820 12822
intro 12823
intro 12824
gen 12825
gen 12826
mp 12803 12817 12827
intro 12828
mp 12806 12807 12829
mp 795 1729 1729
intro 12831
intro 12832
mp 797 1729 12833
intro 12834
dne 12835
mp 795 1729 12836
= 112 8
imp 12838 89
imp 3169 12839
imp 12840 89
imp 12841 89
imp 2133 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 3239 640
imp 12850 89
imp 12851 89
imp 1649 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 1464 12860
spec 653 17 1729
spec 12861 5 12862
mp 12759 12863 1729
= 112 17
= 375 4099
imp 12866 89
all 12867
imp 12868 89
imp 12869 414
all 12870
all 12871
all 12872
* 1425 5
s 12874
= 419 12875
imp 12876 89
all 12877
imp 12878 89
* 1 12875
+ 12880 112
= 17 12881
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 12879 12886
imp 12887 89
imp 12888 89
imp 12873 12889
imp 12890 89
imp 12891 89
imp 373 12892
imp 12893 89
imp 12894 89
imp 356 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
= 127 8
imp 12904 89
imp 12903 12905
imp 12906 89
imp 12907 89
imp 1724 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
= 1370 2808
imp 12916 89
all 12917
imp 12918 89
+ 2813 225
= 17 12920
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 12919 12925
imp 12926 89
imp 12927 89
imp 2805 12928
imp 12929 89
imp 12930 89
imp 373 12931
imp 12932 89
imp 12933 89
imp 356 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
= 375 1902
imp 12943 89
all 12944
imp 12945 89
imp 12946 414
all 12947
all 12948
all 12949
* 2758 5
s 12951
= 224 12952
imp 12953 89
all 12954
imp 12955 89
* 1 12952
+ 12957 127
= 17 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 12956 12963
imp 12964 89
imp 12965 89
imp 12950 12966
imp 12967 89
imp 12968 89
imp 373 12969
imp 12970 89
imp 12971 89
imp 356 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 4561 414
all 12981
all 12982
all 12983
* 2797 5
s 12985
= 419 12986
imp 12987 89
all 12988
imp 12989 89
* 1 12986
+ 12991 112
= 17 12992
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 12990 12997
imp 12998 89
imp 12999 89
imp 12984 13000
imp 13001 89
imp 13002 89
imp 373 13003
imp 13004 89
imp 13005 89
imp 356 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 640
imp 13015 89
imp 13016 89
imp 12980 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 3108 13025
spec 653 127 1729
spec 13026 17 13027
mp 12942 13028 1729
= 127 112
= 225 127
= 1335 1
subst 6918 127 8 1729 6920
= 2587 18
= 2670 1696
imp 13035 89
all 13036
imp 13037 89
+ 1701 567
= 17 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
imp 13046 89
imp 1694 13047
imp 13048 89
imp 13049 89
imp 373 13050
imp 13051 89
imp 13052 89
imp 356 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
= 2698 12952
imp 13062 89
all 13063
imp 13064 89
+ 12957 515
= 17 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13065 13071
imp 13072 89
imp 13073 89
imp 12950 13074
imp 13075 89
imp 13076 89
imp 373 13077
imp 13078 89
imp 13079 89
imp 356 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
= 419 12952
imp 13089 89
all 13090
imp 13091 89
+ 12957 112
= 17 13093
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
imp 13092 13098
imp 13099 89
imp 13100 89
imp 12950 13101
imp 13102 89
imp 13103 89
imp 373 13104
imp 13105 89
imp 13106 89
imp 356 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 6718
imp 13088 13116
= 375 4679
imp 13118 89
all 13119
imp 13120 89
imp 13121 414
all 13122
all 13123
all 13124
* 3041 5
s 13126
= 224 13127
imp 13128 89
all 13129
imp 13130 89
* 1 13127
+ 13132 127
= 17 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13131 13138
imp 13139 89
imp 13140 89
imp 13125 13141
imp 13142 89
imp 13143 89
imp 373 13144
imp 13145 89
imp 13146 89
imp 356 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
= 419 13127
imp 13156 89
all 13157
imp 13158 89
+ 13132 112
= 17 13160
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 13159 13165
imp 13166 89
imp 13167 89
imp 13125 13168
imp 13169 89
imp 13170 89
imp 373 13171
imp 13172 89
imp 13173 89
imp 356 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13182 104
imp 13155 13183
all 13184
all 13185
= 375 4680
imp 13187 89
all 13188
imp 13189 89
imp 13190 414
all 13191
all 13192
all 13193
* 3042 5
s 13195
= 224 13196
imp 13197 89
all 13198
imp 13199 89
* 1 13196
+ 13201 127
= 17 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13200 13207
imp 13208 89
imp 13209 89
imp 13194 13210
imp 13211 89
imp 13212 89
imp 373 13213
imp 13214 89
imp 13215 89
imp 356 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
= 419 13196
imp 13225 89
all 13226
imp 13227 89
+ 13201 112
= 17 13229
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 13228 13234
imp 13235 89
imp 13236 89
imp 13194 13237
imp 13238 89
imp 13239 89
imp 373 13240
imp 13241 89
imp 13242 89
imp 356 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13251 104
imp 13224 13252
all 13253
all 13254
imp 13255 89
imp 13186 13256
mp 13186 1729 1729
intro 13258
intro 13259
mp 13257 1729 13260
intro 13261
dne 13262
spec 13185 112 13263
spec 13117 5 13264
mp 13061 13265 1729
mp 1724 13266 1729
refl 112
law 13268
subst 9415 112 5 13267 13269
= 25 18
= 1370 12875
imp 13272 89
all 13273
imp 13274 89
+ 12880 225
= 17 13276
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 13275 13281
imp 13282 89
imp 13283 89
imp 12873 13284
imp 13285 89
imp 13286 89
imp 373 13287
imp 13288 89
imp 13289 89
imp 356 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
= 2670 12986
imp 13299 89
all 13300
imp 13301 89
+ 12991 567
= 17 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13302 13308
imp 13309 89
imp 13310 89
imp 12984 13311
imp 13312 89
imp 13313 89
imp 373 13314
imp 13315 89
imp 13316 89
imp 356 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13014 4913
imp 13325 13326
mp 13255 1729 1729
intro 13328
intro 13329
mp 13257 1729 13330
intro 13331
dne 13332
spec 13254 17 13333
spec 13327 1 13334
mp 13298 13335 1729
mp 12903 13336 1729
subst 2642 17 1 13337 2911
refl 8
law 13339
subst 13271 1 17 13338 13340
subst 13034 5 112 13270 13341
subst 13032 8 127 13033 13342
subst 5034 4941 127 13343 1729
intro 13344
mp 12904 1729 1729
intro 13346
intro 13347
mp 12906 1729 13348
intro 13349
dne 13350
mp 12904 13345 13351
intro 13352
mp 12903 1729 1729
intro 13354
intro 13355
mp 12906 1729 13356
intro 13357
dne 13358
mp 12903 13353 13359
intro 13360
mp 12907 1729 1729
intro 13362
intro 13363
mp 12909 1729 13364
intro 13365
dne 13366
mp 12907 13361 13367
intro 13368
mp 1724 1729 1729
intro 13370
intro 13371
mp 12909 1729 13372
intro 13373
dne 13374
mp 1724 13369 13375
intro 13376
mp 12910 13377 1729
mp 13031 1729 13378
intro 13379
gen 13380
mp 12912 1729 13381
intro 13382
dne 13383
mp 13030 1729 13384
intro 13385
gen 13386
mp 12915 13029 13387
intro 13388
dne 13389
intro 13390
mp 12838 1729 1729
intro 13392
intro 13393
mp 12840 1729 13394
intro 13395
dne 13396
mp 12838 13391 13397
intro 13398
mp 3169 1729 1729
intro 13400
intro 13401
mp 12840 1729 13402
intro 13403
dne 13404
mp 3169 13399 13405
intro 13406
mp 12841 1729 1729
intro 13408
intro 13409
mp 12843 1729 13410
intro 13411
dne 13412
mp 12841 13407 13413
intro 13414
mp 2133 1729 1729
intro 13416
intro 13417
mp 12843 1729 13418
intro 13419
dne 13420
mp 2133 13415 13421
intro 13422
mp 12844 13423 1729
mp 12865 1729 13424
intro 13425
gen 13426
mp 12846 1729 13427
intro 13428
dne 13429
mp 37 1729 13430
intro 13431
gen 13432
mp 12849 12864 13433
intro 13434
dne 13435
intro 13436
intro 13437
gen 13438
gen 13439
mp 12763 12837 13440
intro 13441
intro 13442
gen 13443
mp 12768 12830 13444
mp 799 12732 13445
intro 13446
imp 12849 89
imp 3239 12905
imp 13449 89
imp 13450 89
imp 1649 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
= 225 8
imp 13460 89
imp 12903 13461
imp 13462 89
imp 13463 89
imp 1724 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
* 608 112
s 13473
= 7 13474
imp 13475 89
all 13476
imp 13477 89
* 1 13474
+ 13479 5
= 127 13480
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 13478 13485
imp 13486 89
imp 13487 89
all 13488
imp 1203 89
all 13490
imp 13491 89
= 567 285
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 283 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
all 13502
spec 513 17 1729
spec 13503 5 13504
spec 13492 223 13505
= 567 8
imp 13507 89
imp 13014 13508
imp 13509 89
imp 13510 89
imp 12980 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
= 1370 1696
imp 13520 89
all 13521
imp 13522 89
+ 1701 225
= 17 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13523 13529
imp 13530 89
imp 13531 89
imp 1694 13532
imp 13533 89
imp 13534 89
imp 373 13535
imp 13536 89
imp 13537 89
imp 356 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
= 225 25
imp 13547 89
imp 12903 13548
imp 13549 89
imp 13550 89
imp 13546 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
spec 13517 5 1729
spec 13554 1 1729
= 225 349
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 347 13563
imp 13564 89
= 225 366
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 364 13570
imp 13571 89
= 655 314
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 312 13577
imp 13578 89
= 655 387
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 385 13584
imp 13585 89
= 655 405
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 403 13591
imp 13592 89
imp 13586 13593
imp 13579 13594
imp 1541 13595
all 13596
all 13597
all 13598
= 225 1654
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 1653 13604
imp 13605 89
imp 13606 89
imp 13599 13607
imp 13608 89
imp 13609 89
imp 13572 13610
imp 13611 89
imp 13612 89
imp 13565 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
spec 1647 112 1729
s 7088
= 341 13620
imp 13621 89
all 13622
imp 13623 89
* 1 13620
+ 13625 0
= 127 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 13624 13631
imp 13632 89
* 357 112
s 13634
= 358 13635
imp 13636 89
all 13637
imp 13638 89
* 1 13635
+ 13640 51
= 127 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13639 13646
imp 13647 89
= 169 6010
imp 13649 89
all 13650
imp 13651 89
+ 6015 17
= 515 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 13652 13658
imp 13659 89
* 374 567
s 13661
= 7 13662
imp 13663 89
all 13664
imp 13665 89
* 1 13662
+ 13667 5
= 515 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13666 13673
imp 13674 89
* 397 567
s 13676
= 396 13677
imp 13678 89
all 13679
imp 13680 89
* 1 13677
+ 13682 18
= 515 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13681 13688
imp 13689 89
imp 13675 13690
imp 13660 13691
imp 562 13692
all 13693
all 13694
all 13695
* 568 112
s 13697
= 169 13698
imp 13699 89
all 13700
imp 13701 89
* 1 13698
+ 13703 17
= 127 13704
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 13702 13709
imp 13710 89
imp 13711 89
imp 13696 13712
imp 13713 89
imp 13714 89
imp 13648 13715
imp 13716 89
imp 13717 89
imp 13633 13718
imp 13719 89
spec 13616 17 1729
mp 13633 1729 1729
mp 13648 1729 1729
= 3776 2797
imp 13724 89
all 13725
imp 13726 89
= 419 6501
imp 13728 89
all 13729
imp 13730 89
+ 6506 112
= 655 13732
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
imp 13731 13737
imp 13738 89
* 526 515
s 13740
= 7 13741
imp 13742 89
all 13743
imp 13744 89
* 1 13741
+ 13746 5
= 655 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13745 13752
imp 13753 89
* 527 515
s 13755
= 3812 13756
imp 13757 89
all 13758
imp 13759 89
* 1 13756
+ 13761 135
= 655 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13760 13767
imp 13768 89
imp 13754 13769
imp 13739 13770
imp 13727 13771
= 3831 3042
imp 13773 89
all 13774
imp 13775 89
= 169 10289
imp 13777 89
all 13778
imp 13779 89
* 1 10289
+ 13781 17
= 558 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13780 13787
imp 13788 89
* 734 655
s 13790
= 7 13791
imp 13792 89
all 13793
imp 13794 89
* 1 13791
+ 13796 5
= 558 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13795 13802
imp 13803 89
* 1264 655
s 13805
= 396 13806
imp 13807 89
all 13808
imp 13809 89
* 1 13806
+ 13811 18
= 558 13812
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 13810 13817
imp 13818 89
imp 13804 13819
imp 13789 13820
imp 13776 13821
all 13822
* 374 558
s 13824
= 7 13825
imp 13826 89
all 13827
imp 13828 89
* 1 13825
+ 13830 5
= 1537 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13829 13836
imp 13837 89
* 397 558
s 13839
= 396 13840
imp 13841 89
all 13842
imp 13843 89
* 1 13840
+ 13845 18
= 1537 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13844 13851
imp 13852 89
imp 13838 13853
imp 7261 13854
imp 4104 13855
all 13856
all 13857
spec 13858 17 1729
spec 13823 5 13859
spec 13772 1 13860
= 3947 1425
imp 13862 89
all 13863
imp 13864 89
= 3776 1537
imp 13866 89
all 13867
imp 13868 89
+ 1537 1
= 13870 5
imp 13871 89
all 13872
imp 13873 89
imp 13874 3955
imp 13869 13875
spec 3968 655 3970
spec 13876 1252 13877
mp 562 13878 1729
= 5234 1425
imp 13880 89
all 13881
imp 13882 89
= 3947 599
imp 13884 89
all 13885
imp 13886 89
= 13870 2758
imp 13888 89
all 13889
imp 13890 89
= 5122 5
imp 13892 89
all 13893
imp 13894 89
imp 13895 13874
imp 13891 13896
+ 1611 1
= 13898 17
imp 13899 89
all 13900
imp 13901 89
= 13898 5
imp 13903 89
all 13904
imp 13905 89
imp 108 13906
imp 13902 13907
all 13908
spec 125 655 1729
spec 13909 725 13910
spec 13897 1252 13911
spec 102 655 1729
mp 13887 13912 13913
= 5234 599
imp 13915 89
all 13916
imp 13917 89
imp 13895 13895
imp 5154 13919
= 5127 17
imp 13921 89
all 13922
imp 13923 89
imp 108 5162
imp 13924 13925
all 13926
spec 125 725 1729
spec 13927 725 13928
spec 13920 1252 13929
spec 92 725 1729
mp 13918 13930 13931
spec 102 725 1729
mp 13883 13932 13933
mp 13883 13914 13934
mp 13865 13879 13935
mp 1429 13861 13936
mp 13660 13937 1729
mp 13675 13938 1729
intro 13939
intro 13940
intro 13941
gen 13942
gen 13943
gen 13944
mp 13696 1729 13945
mp 13711 13946 1729
intro 13947
mp 13714 13723 13948
intro 13949
mp 13717 13722 13950
intro 13951
mp 13720 13721 13952
intro 13953
mp 13618 13619 13954
intro 13955
mp 1649 1729 13956
imp 2762 13595
all 13958
all 13959
all 13960
= 169 2768
imp 13962 89
all 13963
imp 13964 89
+ 2773 17
= 225 13966
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 13965 13971
imp 13972 89
imp 13973 89
imp 13961 13974
imp 13975 89
imp 13976 89
imp 13572 13977
imp 13978 89
imp 13979 89
imp 13565 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
spec 3237 112 1729
imp 603 13692
all 13987
all 13988
all 13989
imp 13990 13488
imp 13991 89
imp 13992 89
imp 13648 13993
imp 13994 89
imp 13995 89
imp 13633 13996
imp 13997 89
spec 13983 17 1729
= 3776 2758
imp 14000 89
all 14001
imp 14002 89
imp 13895 3955
imp 14003 14004
spec 3968 725 3970
spec 14005 1252 14006
mp 603 14007 1729
mp 13883 14008 13933
mp 1429 13861 14009
mp 13660 14010 1729
mp 13675 14011 1729
intro 14012
intro 14013
intro 14014
gen 14015
gen 14016
gen 14017
mp 13990 1729 14018
mp 13487 14019 1729
intro 14020
mp 13992 13723 14021
intro 14022
mp 13995 13722 14023
intro 14024
mp 13998 13999 14025
intro 14026
mp 13985 13986 14027
intro 14028
mp 3239 1729 14029
* 1434 112
s 14031
= 396 14032
imp 14033 89
all 14034
imp 14035 89
* 1 14032
+ 14037 18
= 127 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 14036 14043
imp 14044 89
= 1370 14032
imp 14046 89
all 14047
imp 14048 89
+ 14037 225
= 127 14050
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 14049 14055
imp 14056 89
* 2806 127
s 14058
= 2670 14059
imp 14060 89
all 14061
imp 14062 89
* 1 14059
+ 14064 567
= 225 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 14063 14070
imp 14071 89
= 7 14059
imp 14073 89
all 14074
imp 14075 89
+ 14064 5
= 225 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14076 14082
imp 14083 89
= 225 1
imp 14084 14085
imp 14072 14086
* 3051 225
s 14088
= 169 14089
imp 14090 89
all 14091
imp 14092 89
* 1 14089
+ 14094 17
= 567 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 14093 14100
imp 14101 89
= 7 14089
imp 14103 89
all 14104
imp 14105 89
+ 14094 5
= 567 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14106 14112
imp 14113 89
imp 14114 104
imp 14102 14115
all 14116
imp 6282 104
imp 13660 14118
all 14119
all 14120
= 655 326
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 325 14126
imp 14127 89
imp 14128 104
imp 13579 14129
all 14130
all 14131
all 14132
spec 339 112 1729
spec 14133 17 14134
spec 14121 734 14135
spec 14117 127 14136
spec 14087 8 14137
mp 14057 14138 1729
+ 608 1
= 14140 608
imp 14141 89
all 14142
imp 14143 89
+ 517 1
= 14145 517
imp 14146 89
all 14147
imp 14148 89
* 516 127
s 14150
= 419 14151
imp 14152 89
all 14153
imp 14154 89
* 1 14151
+ 14156 112
= 225 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14155 14162
imp 14163 89
* 517 127
s 14165
= 7 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 5
= 225 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
= 3812 14059
imp 14180 89
all 14181
imp 14182 89
+ 14064 135
= 225 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14183 14189
imp 14190 89
imp 14179 14191
imp 14164 14192
imp 14149 14193
+ 1252 1
= 14195 1252
imp 14196 89
all 14197
imp 14198 89
* 725 225
s 14200
= 169 14201
imp 14202 89
all 14203
imp 14204 89
* 1 14201
+ 14206 17
= 567 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14205 14212
imp 14213 89
* 1252 225
s 14215
= 7 14216
imp 14217 89
all 14218
imp 14219 89
* 1 14216
+ 14221 5
= 567 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14220 14227
imp 14228 89
= 396 14089
imp 14230 89
all 14231
imp 14232 89
+ 14094 18
= 567 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14233 14239
imp 14240 89
imp 14229 14241
imp 14214 14242
imp 14199 14243
all 14244
imp 1429 13692
all 14246
all 14247
spec 14248 225 1729
spec 14245 5 14249
spec 14194 1 14250
spec 92 734 1729
mp 14144 14251 14252
mp 13711 14253 1729
mp 13487 14254 1729
mp 14045 14139 14255
mp 12904 14030 14256
intro 14257
mp 13450 13957 14258
intro 14259
mp 13453 13558 14260
intro 14261
mp 13556 13557 14262
intro 14263
mp 13519 1729 14264
intro 14265
gen 14266
mp 13489 13506 14267
intro 14268
dne 14269
mp 13472 1729 14270
intro 14271
gen 14272
mp 3568 3582 14273
intro 14274
dne 14275
intro 14276
mp 542 1729 1729
intro 14278
intro 14279
mp 544 1729 14280
intro 14281
dne 14282
mp 542 14277 14283
intro 14284
mp 525 1729 1729
intro 14286
intro 14287
mp 544 1729 14288
intro 14289
dne 14290
mp 525 14285 14291
intro 14292
mp 545 1729 1729
intro 14294
intro 14295
mp 547 1729 14296
intro 14297
dne 14298
mp 545 14293 14299
intro 14300
mp 547 1729 5467
intro 14302
dne 14303
mp 373 14301 14304
intro 14305
mp 548 1729 1729
intro 14307
intro 14308
mp 550 1729 14309
intro 14310
dne 14311
mp 548 14306 14312
intro 14313
mp 550 1729 5483
intro 14315
dne 14316
mp 356 14314 14317
intro 14318
mp 551 14319 1729
mp 13459 1729 14320
intro 14321
gen 14322
mp 553 1729 14323
intro 14324
dne 14325
mp 13448 1729 14326
intro 14327
gen 14328
mp 556 1729 14329
intro 14330
dne 14331
intro 14332
gen 14333
gen 14334
mp 654 13447 14335
intro 14336
imp 301 89
all 14338
+ 1005 5
= 14340 17
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 325 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
* 193 5
spec 502 14351 1729
spec 14350 17 14352
imp 333 89
all 14354
imp 14355 89
spec 14354 1 1729
= 14340 225
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 325 14362
imp 14363 89
imp 14364 333
* 931 1
+ 14366 5
= 14367 567
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
imp 5830 14372
imp 14373 89
imp 14374 6212
all 14375
= 294 515
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 283 14381
imp 14382 89
= 515 285
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 283 14388
imp 14389 89
imp 14383 14390
all 14391
all 14392
spec 507 112 1729
spec 14393 17 14394
spec 14376 5 14395
spec 14365 1 14396
mp 301 14397 1729
mp 292 14357 14398
intro 14399
mp 14356 1729 14400
intro 14401
gen 14402
mp 14339 14353 14403
intro 14404
dne 14405
gen 14406
gen 14407
gen 14408
mp 514 14337 14409
intro 14410
mp 283 1729 1729
intro 14412
intro 14413
mp 300 1729 14414
intro 14415
dne 14416
mp 283 1729 14417
mp 298 1729 1729
intro 14419
intro 14420
mp 300 1729 14421
intro 14422
dne 14423
spec 316 1 1729
+ 7001 17
= 14426 42
= 1005 313
spec 66 279 1729
spec 14428 1 14429
refl 294
law 14431
subst 14427 293 284 14430 14432
= 1 14426
subst 14434 294 127 1729 14432
subst 14085 294 285 14433 14435
mp 286 14425 14436
intro 14437
mp 318 1729 14438
intro 14439
gen 14440
mp 297 14424 14441
intro 14442
dne 14443
mp 289 14418 14444
intro 14445
intro 14446
gen 14447
gen 14448
gen 14449
gen 14450
mp 508 14411 14451
intro 14452
= 264 168
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 263 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 501 14463
all 14464
= 7 168
imp 14466 89
all 14467
imp 14468 89
+ 10962 5
= 14470 0
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 14469 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
ind 501
+ 58 0
= 14482 0
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 490 14487
imp 14488 89
spec 14478 0 1729
* 193 0
+ 14491 0
= 14492 0
spec 14484 0 1729
* 6 0
+ 14495 0
= 14496 1
mul0 193
law 14498
add0 14491
law 14500
subst 14497 14491 0 14499 14501
mp 14493 14494 14502
intro 14503
mp 14486 11802 14504
intro 14505
mp 14489 14490 14506
intro 14507
mp 14480 14481 14508
+ 234 5
= 14510 246
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
imp 9246 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
mp 495 1729 1729
intro 14521
intro 14522
mp 497 1729 14523
intro 14524
dne 14525
+ 10372 5
= 14527 223
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 9337 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
= 6 246
imp 14538 89
+ 3969 1
= 14540 223
imp 14541 89
all 14542
imp 14543 89
+ 234 168
= 14545 246
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
imp 14544 14550
imp 14551 89
spec 14535 6 1729
imp 10195 89
= 375 5
imp 14555 89
all 14556
imp 14557 89
imp 14554 14558
imp 6237 14559
spec 210 6 1729
spec 14560 246 14561
mp 6180 14562 1729
mp 14539 14563 1729
mp 14544 1729 14564
+ 251 6
= 14566 168
spec 14547 1 1729
+ 231 168
= 14569 1
s 264
+ 231 17
s 14572
= 14573 193
refl 14571
law 14575
subst 14574 264 17 1729 14576
addS 251 5
law 14578
subst 14570 14571 168 14577 14579
mp 14567 14568 14580
intro 14581
mp 14549 14565 14582
intro 14583
mp 14552 14553 14584
intro 14585
mp 14537 1729 14586
intro 14587
+ 234 0
= 14589 246
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 7113 14594
imp 14595 89
spec 14535 0 1729
spec 490 112 1729
mp 7113 1729 14598
* 246 193
+ 14600 0
= 14601 168
spec 14591 193 1729
* 223 6
+ 14604 0
= 14605 1
+ 251 246
+ 231 223
= 14608 1
+ 64 1
+ 64 168
= 14610 14611
= 1 223
subst 11880 6 246 1729 12109
refl 246
law 14615
subst 14613 246 6 14614 14616
+ 58 6
refl 14618
law 14619
subst 14612 6 246 14617 14620
subst 14609 14566 168 14580 14621
mulS 246 1
law 14623
add0 14600
law 14625
subst 14606 14600 14607 14624 14626
subst 14606 14607 168 14622 14627
mp 14602 14603 14628
intro 14629
mp 14593 14599 14630
intro 14631
mp 14596 14597 14632
intro 14633
mp 14537 1729 14634
intro 14635
mp 14539 14588 14636
intro 14637
dne 14638
mp 14537 1729 14639
intro 14640
gen 14641
mp 494 14526 14642
intro 14643
dne 14644
intro 14645
mp 263 1729 1729
intro 14647
intro 14648
mp 497 1729 14649
intro 14650
dne 14651
mp 263 14646 14652
mp 14520 1729 14653
intro 14654
gen 14655
mp 500 1729 14656
intro 14657
dne 14658
intro 14659
gen 14660
mp 14465 14509 14661
gen 14662
mp 503 14453 14663
intro 14664
imp 97 490
spec 175 0 1729
spec 14666 1 14667
mp 97 14668 2968
gen 14669
mp 491 14665 14670
intro 14671
= 5 51
= 17 51
= 224 3702
imp 14675 89
all 14676
imp 14677 89
+ 3707 127
= 112 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14678 14684
imp 14685 89
imp 4312 4913
imp 14686 14687
= 169 13635
imp 14689 89
all 14690
imp 14691 89
+ 13640 17
= 127 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14692 14698
imp 14699 89
= 7 13635
imp 14701 89
all 14702
imp 14703 89
+ 13640 5
= 127 14705
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 14704 14710
imp 14711 89
imp 14712 104
imp 14700 14713
all 14714
= 567 326
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 325 14720
imp 14721 89
imp 14722 104
imp 4163 14723
all 14724
all 14725
all 14726
spec 339 5 1729
spec 14727 1 14728
spec 337 51 14729
spec 14715 17 14730
spec 14688 51 14731
mp 468 14732 1729
mp 373 14733 1729
intro 14734
mp 468 1729 1729
intro 14736
intro 14737
mp 470 1729 14738
intro 14739
dne 14740
mp 468 14735 14741
intro 14742
mp 456 1729 1729
intro 14744
intro 14745
mp 470 1729 14746
intro 14747
dne 14748
mp 456 14743 14749
intro 14750
mp 471 1729 1729
intro 14752
intro 14753
mp 473 1729 14754
intro 14755
dne 14756
mp 471 14751 14757
intro 14758
mp 473 1729 5467
intro 14760
dne 14761
mp 373 14759 14762
intro 14763
mp 474 1729 1729
intro 14765
intro 14766
mp 476 1729 14767
intro 14768
dne 14769
mp 474 14764 14770
intro 14771
mp 476 1729 5483
intro 14773
dne 14774
mp 356 14772 14775
intro 14776
mp 477 14777 1729
mp 14674 1729 14778
intro 14779
gen 14780
mp 479 1729 14781
intro 14782
dne 14783
mp 14673 1729 14784
intro 14785
gen 14786
mp 482 1729 14787
intro 14788
dne 14789
intro 14790
gen 14791
mp 486 14672 14792
intro 14793
= 5 0
= 224 3687
imp 14796 89
all 14797
imp 14798 89
+ 3692 127
= 112 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14799 14805
imp 14806 89
imp 4254 4913
imp 14807 14808
= 169 13620
imp 14810 89
all 14811
imp 14812 89
+ 13625 17
= 127 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14813 14819
imp 14820 89
= 7 13620
imp 14822 89
all 14823
imp 14824 89
+ 13625 5
= 127 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
imp 14833 104
imp 14821 14834
all 14835
spec 337 0 14729
spec 14836 17 14837
spec 14809 0 14838
mp 431 14839 1729
mp 356 14840 1729
intro 14841
mp 431 1729 1729
intro 14843
intro 14844
mp 433 1729 14845
intro 14846
dne 14847
mp 431 14842 14848
intro 14849
mp 418 1729 1729
intro 14851
intro 14852
mp 433 1729 14853
intro 14854
dne 14855
mp 418 14850 14856
intro 14857
mp 434 1729 1729
intro 14859
intro 14860
mp 436 1729 14861
intro 14862
dne 14863
mp 434 14858 14864
intro 14865
mp 436 1729 5467
intro 14867
dne 14868
mp 373 14866 14869
intro 14870
mp 437 1729 1729
intro 14872
intro 14873
mp 439 1729 14874
intro 14875
dne 14876
mp 437 14871 14877
intro 14878
mp 439 1729 5483
intro 14880
dne 14881
mp 356 14879 14882
intro 14883
mp 440 14884 1729
mp 2632 1729 14885
intro 14886
gen 14887
mp 442 1729 14888
intro 14889
dne 14890
mp 14795 1729 14891
intro 14892
gen 14893
mp 445 1729 14894
intro 14895
dne 14896
intro 14897
gen 14898
mp 448 14794 14899
intro 14900
+ 1005 17
= 14902 225
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 312 14907
imp 14908 89
+ 7166 112
= 14910 567
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 6982 14915
imp 14916 89
+ 7166 5
= 14918 567
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 4654 14923
imp 14924 89
imp 14925 2101
imp 14917 14926
+ 7178 17
= 14928 515
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 6350 14933
imp 14934 89
= 7 6346
imp 14936 89
all 14937
imp 14938 89
+ 7178 5
= 14940 515
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14939 14945
imp 14946 89
imp 14947 104
imp 14935 14948
all 14949
= 252 655
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
imp 250 14955
imp 14956 89
= 264 655
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 263 14962
imp 14963 89
imp 14964 104
imp 14957 14965
all 14966
all 14967
spec 276 127 1729
spec 14968 278 14969
spec 14950 5 14970
spec 14927 1 14971
imp 4663 14925
+ 7200 5
= 14974 515
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
imp 1052 14979
imp 14980 89
imp 1061 14981
all 14982
= 655 285
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 283 14988
imp 14989 89
= 294 655
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 283 14995
imp 14996 89
imp 14990 14997
all 14998
all 14999
spec 305 127 1729
spec 15000 112 15001
spec 14983 17 15002
spec 14973 5 15003
mp 321 15004 1729
mp 14909 14972 15005
spec 14973 1 15003
mp 333 15007 1729
mp 14364 15006 15008
intro 15009
intro 15010
gen 15011
gen 15012
gen 15013
gen 15014
gen 15015
mp 340 14901 15016
intro 15017
mp 291 1729 14414
intro 15019
dne 15020
mp 283 1729 15021
spec 14904 1 1729
= 14426 1
subst 15024 285 127 6921 14433
mp 295 15023 15025
intro 15026
mp 14906 1729 15027
intro 15028
gen 15029
mp 288 6911 15030
intro 15031
dne 15032
mp 298 15022 15033
intro 15034
intro 15035
gen 15036
gen 15037
gen 15038
gen 15039
mp 306 15018 15040
intro 15041
imp 236 89
all 15043
= 232 14572
= 2913 2587
imp 15046 13030
= 2517 13
= 225 5
imp 15048 15049
all 15050
spec 46 112 1729
spec 15051 17 15052
spec 15047 231 15053
+ 3552 127
= 15055 1
+ 10372 112
+ 3552 112
= 15057 15058
imp 873 2101
imp 121 15060
spec 214 5 1729
spec 15061 1 15062
= 419 226
imp 15064 89
all 15065
imp 15066 89
= 224 568
imp 15068 89
all 15069
imp 15070 89
+ 664 112
= 15072 567
+ 10372 127
= 15074 567
imp 15075 204
imp 15073 15076
imp 15071 15077
= 1370 516
imp 15079 89
all 15080
imp 15081 89
+ 569 127
= 15083 515
* 568 1
+ 15085 225
= 15086 515
imp 15087 204
imp 15084 15088
imp 15082 15089
all 15090
= 2670 725
imp 15092 89
all 15093
imp 15094 89
+ 1546 225
= 15096 655
* 516 1
+ 15098 17
= 15099 655
imp 15100 204
imp 15097 15101
imp 15095 15102
all 15103
all 15104
= 224 599
imp 15106 89
all 15107
imp 15108 89
+ 1620 112
= 15110 558
* 725 1
+ 15112 17
= 15113 558
imp 15114 204
imp 15111 15115
imp 15109 15116
all 15117
all 15118
all 15119
= 232 1537
= 235 1537
imp 15122 204
imp 15121 15123
imp 230 15124
all 15125
all 15126
all 15127
all 15128
spec 244 225 1729
spec 15129 127 15130
spec 15120 17 15131
spec 15105 112 15132
spec 15091 1 15133
spec 15078 5 15134
mp 15067 15135 1729
mp 236 15136 1729
mp 233 15137 1729
mp 108 15063 15138
= 1370 568
imp 15140 89
all 15141
imp 15142 89
= 15055 567
= 15057 567
imp 15145 873
imp 15144 15146
imp 15143 15147
= 2670 516
imp 15149 89
all 15150
imp 15151 89
+ 569 225
= 15153 515
+ 15085 127
= 15155 515
imp 15156 204
imp 15154 15157
imp 15152 15158
all 15159
= 2698 725
imp 15161 89
all 15162
imp 15163 89
+ 1546 567
= 15165 655
imp 15166 15101
imp 15164 15167
all 15168
all 15169
spec 15120 112 15131
spec 15170 17 15171
spec 15160 5 15172
spec 15148 1 15173
mp 230 15174 1729
mp 233 15175 1729
mp 236 15176 1729
mp 204 15139 15177
subst 2934 5 1 15178 2966
subst 9477 1 5 15179 9479
refl 14572
law 15181
subst 15059 5 1 15180 15182
= 1 15072
refl 235
law 15185
subst 15184 235 225 1729 15186
subst 5034 235 14572 15183 15187
subst 15056 225 14572 15188 1729
mp 15045 15054 15189
mp 12865 1729 15190
intro 15191
gen 15192
mp 15044 1729 15193
intro 15194
dne 15195
mp 37 1729 15196
intro 15197
gen 15198
mp 255 1729 15199
intro 15200
dne 15201
intro 15202
mp 268 1729 1729
intro 15204
intro 15205
mp 270 1729 15206
intro 15207
dne 15208
mp 268 15203 15209
intro 15210
mp 270 1729 14649
intro 15212
dne 15213
mp 263 15211 15214
intro 15215
mp 271 15216 1729
intro 15217
mp 256 1729 1729
intro 15219
intro 15220
mp 258 1729 15221
intro 15222
dne 15223
mp 256 15218 15224
intro 15225
mp 250 1729 1729
intro 15227
intro 15228
mp 258 1729 15229
intro 15230
dne 15231
mp 250 15226 15232
intro 15233
mp 259 15234 1729
intro 15235
intro 15236
gen 15237
gen 15238
gen 15239
gen 15240
mp 277 15042 15241
intro 15242
s 15055
+ 15244 1
= 15245 15055
imp 15246 89
all 15247
imp 15248 89
spec 181 232 1729
+ 15072 1
= 15251 15055
imp 15252 89
all 15253
imp 15254 89
= 15245 15072
imp 15256 89
all 15257
imp 15258 89
+ 13697 225
s 15260
+ 15261 1
* 568 17
+ 15263 127
= 15262 15264
imp 15265 89
all 15266
imp 15267 89
+ 15264 1
= 15269 5
imp 15270 89
all 15271
imp 15272 89
= 15262 5
imp 15274 89
all 15275
imp 15276 89
imp 15273 15277
imp 15268 15278
+ 14150 567
s 15280
+ 15281 1
= 15282 17
imp 15283 89
all 15284
imp 15285 89
= 15282 5
imp 15287 89
all 15288
imp 15289 89
imp 108 15290
imp 15286 15291
all 15292
s 232
spec 125 15294 1729
spec 15293 235 15295
spec 15279 232 15296
+ 3552 226
+ 15298 1
= 15299 15072
imp 15300 89
all 15301
imp 15302 89
= 15245 15298
imp 15304 89
all 15305
imp 15306 89
+ 13697 568
= 15262 15308
imp 15309 89
all 15310
imp 15311 89
+ 15308 1
= 15313 5
imp 15314 89
all 15315
imp 15316 89
imp 15317 15277
imp 15312 15318
spec 15293 14608 15295
spec 15319 235 15320
+ 3552 223
+ 15322 1
= 15323 15298
imp 15324 89
all 15325
imp 15326 89
= 15245 15322
imp 15328 89
all 15329
imp 15330 89
+ 13697 226
= 15262 15332
imp 15333 89
all 15334
imp 15335 89
+ 15332 1
= 15337 5
imp 15338 89
all 15339
imp 15340 89
imp 15341 15277
imp 15336 15342
+ 231 246
spec 15293 15344 15295
spec 15343 14608 15345
= 15294 15344
= 15244 1
imp 15348 15277
spec 110 15294 1729
spec 15349 15344 15350
= 1 15322
addS 231 112
law 15353
refl 15344
law 15355
subst 15352 15344 15294 15354 15356
mp 15347 15351 15357
mp 15331 15346 15358
+ 3552 1
= 15360 3552
imp 15361 89
all 15362
imp 15363 89
+ 13697 1
= 15365 13697
imp 15366 89
all 15367
imp 15368 89
+ 13697 5
= 15337 15370
imp 15371 89
all 15372
imp 15373 89
imp 4855 15374
imp 15369 15375
+ 14150 1
= 15377 14150
imp 15378 89
all 15379
imp 15380 89
+ 14150 17
+ 15382 1
+ 14150 5
= 15383 15384
imp 15385 89
all 15386
imp 15387 89
imp 108 15388
imp 15381 15389
all 15390
+ 14200 1
= 15392 112
imp 15393 89
all 15394
imp 15395 89
+ 14200 17
+ 15397 1
= 15398 135
imp 15399 89
all 15400
imp 15401 89
imp 108 15402
imp 15396 15403
all 15404
all 15405
spec 144 231 1729
spec 15406 231 15407
spec 15391 246 15408
spec 15376 223 15409
spec 92 231 1729
mp 15364 15410 15411
mp 230 15412 1729
mp 15327 15359 15413
mp 15307 15321 15414
+ 664 1
= 15416 15072
imp 15417 89
all 15418
imp 15419 89
= 15299 664
imp 15421 89
all 15422
imp 15423 89
= 15313 15263
imp 15425 89
all 15426
imp 15427 89
+ 15263 1
= 15429 5
imp 15430 89
all 15431
imp 15432 89
imp 15433 15317
imp 15428 15434
+ 14150 516
+ 15436 1
= 15437 17
imp 15438 89
all 15439
imp 15440 89
= 15437 5
imp 15442 89
all 15443
imp 15444 89
imp 108 15445
imp 15441 15446
all 15447
spec 125 14608 1729
spec 15448 234 15449
spec 15435 235 15450
* 226 168
+ 15452 1
= 15453 664
imp 15454 89
all 15455
imp 15456 89
= 15299 15452
imp 15458 89
all 15459
imp 15460 89
* 568 246
= 15313 15462
imp 15463 89
all 15464
imp 15465 89
+ 15462 1
= 15467 5
imp 15468 89
all 15469
imp 15470 89
imp 15471 15317
imp 15466 15472
spec 15448 14604 15449
spec 15473 234 15474
= 14608 14604
= 15298 1
imp 15477 15317
spec 110 14608 1729
spec 15478 14604 15479
= 1 15452
mulS 223 5
law 15482
refl 14604
law 15484
subst 15481 14604 14608 15483 15485
mp 15476 15480 15486
mp 15461 15475 15487
= 1370 226
imp 15489 89
all 15490
imp 15491 89
= 2670 568
imp 15493 89
all 15494
imp 15495 89
= 15467 569
imp 15497 89
all 15498
imp 15499 89
imp 6237 15500
imp 15496 15501
= 2698 516
imp 15503 89
all 15504
imp 15505 89
* 516 17
+ 15507 1
= 15508 1546
imp 15509 89
all 15510
imp 15511 89
imp 108 15512
imp 15506 15513
all 15514
+ 725 1
= 15516 112
imp 15517 89
all 15518
imp 15519 89
* 725 17
+ 15521 1
= 15522 148
imp 15523 89
all 15524
imp 15525 89
imp 108 15526
imp 15520 15527
all 15528
all 15529
spec 157 223 1729
spec 15530 223 15531
spec 15515 6 15532
spec 15502 1 15533
spec 92 223 1729
mp 15492 15534 15535
mp 186 15536 1729
mp 15457 15488 15537
mp 15424 15451 15538
= 235 235
spec 15418 17 1729
mp 15540 15541 15186
intro 15542
mp 15420 15539 15543
mp 15303 15415 15544
mp 15259 15297 15545
= 235 232
= 15072 1
imp 15548 15273
spec 110 235 1729
spec 15549 232 15550
= 1 15055
refl 232
law 15553
subst 15552 232 225 1729 15554
subst 15548 225 232 15555 1729
mp 15547 15551 15556
mp 15255 15546 15557
mp 15249 15250 15558
intro 15559
imp 204 89
spec 221 1 1729
spec 220 5 15562
mp 15561 15563 1729
mp 186 15560 15564
intro 15565
dne 15566
intro 15567
intro 15568
intro 15569
gen 15570
gen 15571
gen 15572
gen 15573
gen 15574
gen 15575
mp 245 15243 15576
intro 15577
imp 9477 89
spec 209 5 9459
imp 881 873
spec 206 5 1729
spec 15581 1 15582
mp 200 15583 1729
mp 204 15580 15584
subst 9477 1 5 1729 9479
mp 104 2104 15586
mp 108 1729 15587
intro 15588
mp 15579 15585 15589
intro 15590
gen 15591
gen 15592
mp 222 15578 15593
intro 15594
spec 6246 1 6247
spec 9223 5 15596
spec 6617 1 6618
mp 108 15598 1729
mp 187 15599 1729
mp 186 15597 15600
mp 204 15601 1729
mp 6228 6229 15602
intro 15603
dne 15604
intro 15605
intro 15606
gen 15607
gen 15608
mp 215 15595 15609
intro 15610
mp 192 11740 1729
= 224 112
imp 15613 89
all 15614
imp 15615 89
spec 15614 1 1729
+ 223 5
= 15618 1
= 1 133
refl 135
law 15621
subst 15620 135 17 1729 15622
subst 2642 17 135 15623 2911
= 15618 128
+ 51 2587
+ 112 193
+ 127 6
= 1 15628
= 15628 1
+ 127 7763
= 15631 1
+ 51 2527
= 15633 341
refl 2503
law 15635
subst 15634 113 2587 2916 15636
+ 127 341
+ 51 128
= 15638 15639
spec 8005 51 8006
spec 15640 1 15641
subst 15632 2503 15626 15637 15642
= 15628 128
refl 15627
law 15645
subst 15644 193 341 10244 15646
subst 15630 2502 15626 15643 15647
subst 15629 15627 15626 15648 15646
+ 2564 1
+ 2500 5
= 15651 1
+ 2500 1
= 15653 15639
spec 9632 112 9633
spec 15654 1 15655
subst 15652 2503 15626 15637 15656
= 15618 13
refl 419
law 15659
subst 15658 246 2564 8611 15660
subst 15619 15650 15626 15657 15661
subst 15619 15626 15627 15649 15662
subst 15625 193 5 10979 15663
subst 15619 135 17 15624 15664
mp 9218 15617 15665
intro 15666
mp 15616 1729 15667
intro 15668
gen 15669
mp 196 15612 15670
intro 15671
dne 15672
mp 9221 1729 15673
intro 15674
= 112 113
= 1 2595
refl 2168
law 15678
subst 15677 2168 17 2170 15679
subst 15676 0 1 11747 15680
subst 4913 25 5 1729 15681
mp 37 1729 15682
intro 15683
dne 15684
mp 9221 1729 15685
intro 15686
mp 192 15675 15687
intro 15688
dne 15689
mp 9221 1729 15690
intro 15691
gen 15692
mp 107 1729 15693
intro 15694
dne 15695
intro 15696
intro 15697
gen 15698
gen 15699
mp 211 15611 15700
intro 15701
imp 186 89
= 8 168
imp 15704 89
all 15705
imp 15706 89
imp 15703 15707
all 15708
imp 206 15709
all 15710
imp 97 89
imp 15712 11775
all 15713
ind 206
mp 97 1729 2968
intro 15716
dne 15717
intro 15718
gen 15719
mp 15714 15715 15720
= 25 246
imp 15722 89
all 15723
imp 15724 89
spec 175 1 1729
spec 174 17 15726
imp 11837 918
spec 15728 1 1729
imp 1094 4926
spec 175 17 1729
spec 15730 1 15731
mp 121 15732 1729
subst 4845 193 5 10979 15733
mp 9221 1729 15734
intro 15735
mp 881 15729 15736
mp 873 15727 15737
subst 11833 193 5 10979 15738
mp 15725 1729 15739
intro 15740
gen 15741
mp 196 15612 15742
intro 15743
dne 15744
mp 15707 1729 15745
intro 15746
spec 97 6 1729
subst 11758 0 1 11747 15748
mp 15707 1729 15749
intro 15750
mp 192 15747 15751
intro 15752
dne 15753
intro 15754
gen 15755
intro 15756
gen 15757
mp 15711 15721 15758
mp 207 15702 15759
intro 15760
= 193 0
imp 15762 89
= 6 193
imp 15764 89
all 15765
imp 15766 89
imp 15763 15767
imp 198 15768
all 15769
= 0 0
imp 15771 89
= 0 193
imp 15773 89
all 15774
imp 15775 89
imp 15772 15776
ind 198
refl 0
law 15779
mp 15771 1729 15780
intro 15781
dne 15782
intro 15783
mp 15777 15778 15784
= 193 193
spec 15765 1 1729
refl 193
law 15788
mp 15786 15787 15789
intro 15790
intro 15791
intro 15792
gen 15793
mp 15770 15785 15794
mp 199 15761 15795
intro 15796
mp 186 15597 1729
spec 110 1 1729
spec 109 5 15799
subst 2934 5 1 1729 2966
mp 9477 15800 15801
mp 204 15798 15802
mp 6228 6229 15803
intro 15804
intro 15805
gen 15806
gen 15807
mp 190 15797 15808
intro 15809
nz 1
law 15811
+ 5 193
= 15813 10200
+ 1 6
= 15815 10230
= 6 0
imp 15816 15817
+ 1 168
= 15819 13
= 168 5
imp 15820 15821
all 15822
spec 46 193 1729
spec 15823 0 15824
spec 15818 5 15825
+ 17 6
= 15827 1
= 1 2168
refl 10200
law 15830
subst 15829 10200 5 10204 15831
subst 10180 5 10200 15832 1729
+ 17 7763
= 15834 1
+ 17 341
= 15836 10189
spec 7848 51 7849
spec 15837 1 15838
subst 15835 9077 10177 10187 15839
= 15827 25
refl 15813
law 15842
subst 15841 193 341 10244 15843
subst 15828 9076 10177 15840 15844
subst 15828 10177 7 10219 15845
subst 15828 7 10200 15833 15846
mp 15814 15826 15847
mp 15762 15812 15848
mp 89 1729 15849
intro 15850
gen 15851
mp 179 1729 15852
intro 15853
dne 15854
intro 15855
gen 15856
mp 182 15810 15857
intro 15858
spec 12119 1 1729
+ 246 5
= 15861 193
= 1 135
refl 25
law 15864
subst 15863 25 5 1729 15865
subst 2934 5 25 15866 2966
= 15861 1
+ 51 42
s 25
= 1 3811
= 3811 1
+ 42 51
+ 5 112
+ 15874 51
= 15875 1
+ 1 2562
spec 9078 17 9080
+ 1 2586
+ 5 2591
= 15880 8
refl 15879
law 15882
subst 15881 2586 2562 2590 15883
+ 15874 1
= 15885 7846
spec 22 17 7547
spec 15886 51 15887
subst 15876 15879 15877 15884 15888
subst 15876 15877 15869 15878 15889
s 42
= 1 15875
+ 42 0
s 15893
+ 15874 0
s 15895
= 15896 193
add0 42
law 15898
refl 15894
law 15900
subst 15897 15893 42 15899 15901
addS 42 0
law 15903
subst 15876 15894 15891 15902 15904
refl 15873
law 15906
subst 15892 15873 15891 15905 15907
= 3811 193
spec 2588 1 2589
refl 15870
law 15911
subst 15909 25 42 15910 15912
subst 15872 15891 15873 15908 15913
subst 15872 15873 15869 15890 15914
subst 15871 15870 15869 15915 15912
+ 2564 5
= 15917 1
+ 51 135
= 15919 341
refl 10189
law 15921
subst 15920 25 42 15910 15922
= 15650 2503
spec 9632 17 9633
spec 15924 1 15925
subst 15918 10189 15869 15923 15926
= 15861 13
refl 169
law 15929
subst 15928 168 2562 2607 15930
subst 15868 10188 15869 15927 15931
subst 15868 15869 15870 15916 15932
subst 15862 25 5 15867 15933
mp 170 15860 15934
intro 15935
mp 12121 1729 15936
intro 15937
gen 15938
mp 107 1729 15939
intro 15940
dne 15941
intro 15942
gen 15943
gen 15944
mp 176 15859 15945
intro 15946
+ 113 5
= 15948 18
= 2528 113
= 2527 112
imp 15950 15951
= 5661 8
= 5660 5
imp 15953 15954
all 15955
spec 40 113 1729
spec 15956 17 15957
spec 15952 5 15958
+ 2527 17
= 15960 1
+ 1 15874
+ 133 5
= 1 15963
= 15963 1
+ 2490 5
= 15966 1
+ 5 2587
spec 32 112 7864
+ 17 2527
= 15970 25
refl 7846
law 15972
subst 15971 113 2587 2916 15973
+ 2490 1
+ 17 128
= 15975 15976
spec 7504 112 7505
spec 15977 1 15978
subst 15967 7846 15968 15974 15979
subst 15967 15968 15962 15969 15980
= 15963 13
spec 2914 5 2915
refl 159
law 15984
subst 15982 135 15874 15983 15985
subst 15965 15885 15962 15981 15986
subst 15964 159 15962 15987 15985
+ 2587 5
+ 2753 17
= 15990 1
+ 1 135
+ 5 133
= 15993 8
refl 15992
law 15995
subst 15994 135 15874 15983 15996
+ 2753 1
= 15998 2506
spec 22 112 7547
spec 15999 5 16000
subst 15991 15992 15962 15997 16001
= 15960 42
refl 15948
law 16004
subst 16003 113 2587 2916 16005
subst 15961 15989 15962 16002 16006
subst 15961 15962 159 15988 16007
subst 15961 159 18 1729 16008
mp 15949 15959 16009
mp 114 2640 16010
intro 16011
mp 132 1729 16012
intro 16013
gen 16014
mp 162 1729 16015
intro 16016
dne 16017
intro 16018
gen 16019
gen 16020
gen 16021
mp 167 15947 16022
intro 16023
* 225 112
+ 16025 1
= 16026 146
imp 16027 89
all 16028
imp 16029 89
* 567 127
+ 16031 1
= 16032 16025
imp 16033 89
all 16034
imp 16035 89
+ 8226 8097
+ 16025 16037
= 16038 146
spec 16034 16037 1729
+ 8251 64
+ 16031 16041
= 16042 8734
= 1 7388
refl 1010
law 16045
subst 16044 1010 127 1729 16046
subst 6918 127 1010 16047 6920
* 7388 5
+ 8251 16049
+ 16031 16050
* 7388 1
= 16051 16052
= 1 2527
refl 113
law 16055
subst 16054 113 17 1729 16056
subst 2642 17 113 16057 2911
= 16051 1
+ 8226 8360
+ 7428 16060
+ 64 16061
* 1010 113
* 7388 2527
= 1 16064
= 16064 1
+ 5 225
* 16067 2587
+ 17 567
* 16069 2753
= 16070 1
+ 64 8226
+ 7428 8360
+ 16072 16073
+ 8250 8251
* 127 567
+ 7447 16076
+ 16075 16077
= 16078 1
+ 8226 16073
+ 64 16080
+ 8251 16077
+ 8250 16082
= 16083 8269
+ 8251 7474
+ 7447 9617
= 16085 16086
spec 10650 7428 10651
spec 16087 8360 16088
refl 16081
law 16090
subst 16084 16080 16061 16089 16091
+ 16075 1
+ 8250 9617
= 16093 16094
spec 8380 8226 8381
spec 16095 16073 16096
subst 16079 16081 16062 16092 16097
* 5 2587
* 225 2587
+ 16099 16100
* 17 2753
* 567 2753
+ 16102 16103
= 16104 1
+ 16072 16100
+ 16075 16103
= 16107 16093
= 16103 1
+ 7760 16025
+ 8070 16031
= 16111 1
+ 7428 16025
+ 7447 16031
= 16114 7474
spec 8077 112 8078
refl 16113
law 16117
subst 16115 16025 8360 16116 16118
+ 1 16031
= 16111 16120
refl 16110
law 16122
subst 16121 7760 7428 8079 16123
subst 16112 16113 16073 16119 16124
* 567 8
+ 8070 8076
= 16126 16127
* 515 8
* 515 5
+ 16130 10794
= 16129 16131
all 16132
spec 74 225 1729
spec 16133 1 16134
spec 16128 112 16135
subst 16109 16110 16073 16125 16136
refl 16106
law 16138
subst 16108 16100 16073 16137 16139
+ 1 16103
= 16104 16141
= 16102 1
+ 59 8226
+ 69 8251
= 16145 10487
refl 16144
law 16147
subst 16146 59 64 9677 16148
spec 7614 1 7615
spec 72 112 16150
subst 16143 16144 16072 16149 16151
refl 16101
law 16153
subst 16142 16099 16072 16152 16154
subst 16105 16106 16074 16140 16155
* 16069 1
+ 70 8076
= 16157 16158
* 135 1
+ 847 59
= 16160 16161
all 16162
spec 80 5 1729
spec 16163 225 16164
spec 16159 2587 16165
subst 16071 16101 16074 16156 16166
subst 16071 16074 16062 16098 16167
* 16067 113
* 16069 2527
= 16170 16157
refl 16169
law 16172
subst 16171 113 2587 2916 16173
* 1 2527
= 16064 16175
spec 7707 5 7708
refl 16063
law 16178
subst 16176 1010 16067 16177 16179
subst 16066 16169 16068 16174 16180
subst 16066 16068 16062 16168 16181
subst 16065 16063 16062 16182 16179
+ 7428 8226
+ 64 16184
+ 8360 16185
+ 7447 8251
+ 8250 16187
+ 16076 16188
= 16189 1
+ 8360 16184
+ 64 16191
+ 16076 16187
+ 8250 16193
= 16194 8269
= 16193 1
+ 8360 8226
+ 7428 16197
+ 16076 8251
+ 7447 16199
= 16200 7474
+ 16076 1
+ 1 16076
= 16202 16203
spec 15 8360 1729
spec 16204 8226 16205
refl 16198
law 16207
subst 16201 16197 16060 16206 16208
+ 16076 7474
+ 7447 16202
= 16210 16211
* 225 515
+ 16213 8
+ 16213 1
+ 5 16215
= 16214 16216
all 16217
spec 34 8360 1729
spec 16218 7428 16219
spec 16212 8226 16220
subst 16196 16198 16061 16209 16221
refl 16192
law 16223
subst 16195 16191 16061 16222 16224
+ 16076 8269
+ 8250 16202
= 16226 16227
spec 16218 64 16219
spec 16228 16184 16229
subst 16190 16192 16062 16225 16230
* 1010 1
+ 8226 16232
+ 8360 16233
+ 16076 16050
= 16235 16202
= 16050 1
+ 64 7428
+ 8226 16238
+ 8250 7447
+ 8251 16240
= 16241 1
+ 8226 7428
+ 64 16243
+ 8251 7447
+ 8250 16245
= 16246 8269
spec 10488 7428 10489
refl 16244
law 16249
subst 16247 16243 16184 16248 16250
+ 8251 8269
= 16252 16094
spec 10650 64 10651
spec 16253 7428 16254
subst 16242 16244 16185 16251 16255
= 16050 9617
= 16049 1
* 16067 1
* 16069 5
= 16260 1
+ 59 7760
+ 69 8070
= 16263 1
+ 64 7760
+ 8250 8070
= 16266 8269
refl 16265
law 16268
subst 16267 7760 7428 8079 16269
= 16263 8083
refl 16262
law 16272
subst 16271 59 64 9677 16273
subst 16264 16265 16238 16270 16274
spec 16159 1 16165
subst 16261 16262 16238 16275 16276
= 16049 64
refl 16232
law 16279
subst 16278 1010 16067 16177 16280
subst 16258 16259 16238 16277 16281
refl 16233
law 16283
subst 16257 16232 16238 16282 16284
subst 16237 16239 16185 16256 16285
refl 16234
law 16287
subst 16236 16233 16185 16286 16288
+ 1 16050
= 16051 16290
+ 16025 16233
refl 16292
law 16293
subst 16291 16025 8360 16116 16294
subst 16059 16234 16186 16289 16295
subst 16059 16186 16062 16231 16296
subst 16059 16062 16063 16183 16297
subst 16053 113 17 16058 16298
subst 16043 1010 127 16048 16299
mp 16039 16040 16300
intro 16301
mp 16036 1729 16302
intro 16303
gen 16304
mp 116 1729 16305
intro 16306
dne 16307
mp 16030 1729 16308
intro 16309
gen 16310
mp 131 1729 16311
intro 16312
dne 16313
intro 16314
intro 16315
gen 16316
gen 16317
gen 16318
gen 16319
mp 158 16024 16320
intro 16321
+ 2492 1
= 16323 133
imp 16324 89
all 16325
imp 16326 89
+ 1487 1
= 16328 2492
imp 16329 89
all 16330
imp 16331 89
+ 2492 8
= 16333 133
spec 16330 8 1729
+ 1487 18
= 16336 2587
+ 7388 1
= 16336 16338
= 16336 1
+ 5 2497
+ 1 16341
+ 1010 113
+ 7388 2527
= 1 16344
= 16344 1
+ 16067 2587
+ 16069 2753
= 16348 1
+ 1 2497
+ 5 16350
spec 32 2497 7864
+ 225 2587
+ 5 16353
+ 567 2753
+ 17 16355
= 16356 25
= 16355 1
+ 1 2492
+ 5 1487
= 16360 8
spec 7707 112 7708
refl 16359
law 16363
subst 16361 2492 2497 16362 16364
+ 515 8
+ 5 1681
= 16366 16367
all 16368
spec 34 225 1729
spec 16369 1 16370
spec 2578 112 16371
subst 16358 16359 16350 16365 16372
refl 16354
law 16374
subst 16357 16353 16350 16373 16375
+ 16069 1
+ 17 1606
= 16377 16378
spec 7504 225 7505
spec 16379 2587 16380
subst 16349 16354 16351 16376 16381
subst 16349 16351 16342 16352 16382
+ 16067 113
+ 16069 2527
= 16385 16377
refl 16384
law 16387
subst 16386 113 2587 2916 16388
+ 1 2527
= 16344 16390
refl 16343
law 16392
subst 16391 1010 16067 16177 16393
subst 16346 16384 16347 16389 16394
subst 16346 16347 16342 16383 16395
subst 16345 16343 16342 16396 16393
+ 2497 13
+ 127 567
+ 16399 4961
= 16400 1
+ 1 16067
+ 112 16402
+ 5 16069
+ 127 16404
= 16405 1
+ 112 16067
+ 1 16407
+ 127 16069
+ 5 16409
= 16410 8
+ 127 25
= 16412 15976
spec 8005 5 8006
spec 16413 225 16414
refl 16408
law 16416
subst 16411 16407 16341 16415 16417
spec 2507 16067 8013
subst 16406 16408 16342 16418 16419
+ 225 13
+ 112 16421
+ 567 4961
+ 127 16423
= 16424 128
= 16423 1
+ 1 1010
+ 5 7388
= 16428 8
refl 16427
law 16430
subst 16429 1010 16067 16177 16431
spec 2578 5 16371
subst 16426 16427 16402 16432 16433
refl 16422
law 16435
subst 16425 16421 16402 16434 16436
+ 16399 1
+ 127 1606
= 16438 16439
+ 1010 1
= 16441 8002
all 16442
spec 23 112 1729
spec 16443 225 16444
spec 16440 13 16445
subst 16401 16422 16403 16437 16446
subst 16401 16403 16342 16420 16447
+ 2497 8
+ 16399 18
= 16450 16438
refl 16449
law 16452
subst 16451 8 13 7806 16453
+ 1 18
= 16336 16455
refl 16333
law 16457
subst 16456 2492 2497 16362 16458
subst 16340 16449 16398 16454 16459
subst 16340 16398 16342 16448 16460
subst 16340 16342 16343 16397 16461
subst 16339 113 17 16058 16462
subst 16337 1010 127 16048 16463
mp 16334 16335 16464
intro 16465
mp 16332 1729 16466
intro 16467
gen 16468
mp 116 1729 16469
intro 16470
dne 16471
mp 16327 1729 16472
intro 16473
gen 16474
mp 131 1729 16475
intro 16476
dne 16477
intro 16478
intro 16479
gen 16480
gen 16481
gen 16482
gen 16483
mp 145 16322 16484
intro 16485
= 2505 17
spec 12031 8 1729
+ 225 18
= 16489 1
= 16489 13
= 1 5660
subst 16492 2527 112 1729 5789
subst 9415 112 2527 16493 13269
+ 1 2753
+ 5660 5
= 1 16496
= 16496 1
+ 5969 5
= 16499 1
+ 5 2913
spec 32 127 7864
+ 17 1010
= 16503 25
spec 2518 1 2519
refl 2506
law 16506
subst 16504 128 2913 16505 16507
+ 5969 1
+ 17 1532
= 16509 16510
spec 7504 127 7505
spec 16511 1 16512
subst 16500 2506 16501 16508 16513
subst 16500 16501 16495 16502 16514
= 16496 13
spec 2518 5 2519
refl 2528
law 16518
subst 16516 2527 2753 16517 16519
subst 16498 15998 16495 16515 16520
subst 16497 2528 16495 16521 16519
+ 127 13
+ 225 4961
= 16524 1
+ 5 5660
= 16526 8
refl 16390
law 16528
subst 16527 2527 2753 16517 16529
spec 2579 1 2580
spec 8004 5 16531
subst 16525 16390 16495 16530 16532
= 16489 1532
refl 2505
law 16535
subst 16534 8 13 7806 16536
subst 16490 16523 16495 16533 16537
subst 16490 16495 2528 16522 16538
subst 16491 2527 112 16494 16539
subst 16490 113 17 16058 16540
mp 16487 16488 16541
intro 16542
mp 12033 1729 16543
intro 16544
gen 16545
mp 116 1729 16546
intro 16547
dne 16548
mp 2224 1729 16549
intro 16550
gen 16551
mp 116 1729 16552
intro 16553
dne 16554
intro 16555
intro 16556
gen 16557
gen 16558
gen 16559
mp 126 16486 16560
intro 16561
= 10200 1
spec 106 0 1729
= 2168 1
subst 16565 5 1 1729 10204
mp 16563 16564 16566
intro 16567
intro 16568
gen 16569
gen 16570
mp 111 16562 16571
intro 16572
= 10225 193
spec 100 51 1729
= 1 6
subst 16576 193 341 10244 15789
subst 10229 341 193 16577 10227
mp 16574 16575 16578
intro 16579
gen 16580
mp 103 16573 16581
intro 16582
spec 95 1 1729
spec 3 1 1729
mp 3 16584 16585
intro 16586
gen 16587
mp 98 16583 16588
intro 16589
= 10230 1
spec 90 0 1729
mp 16591 16592 10234
intro 16593
gen 16594
mp 93 16590 16595
intro 16596
* 69 193
* 5 193
* 17 16599
= 16598 16600
imp 84 16601
all 16602
* 59 0
* 1 0
* 5 16605
= 16604 16606
ind 84
* 69 0
= 16609 1
* 5 0
* 17 0
= 16612 70
= 1 16611
mul0 1
law 16615
refl 16605
law 16617
subst 16614 16605 0 16616 16618
refl 16611
law 16620
subst 16613 0 16605 16619 16621
= 1 16612
mul0 5
law 16624
subst 16623 16611 0 16625 16621
subst 11741 16611 16606 16622 16626
mul0 59
law 16628
subst 16610 0 16606 16627 16629
mp 16607 16608 16630
* 903 6
= 16632 1
+ 82 69
* 903 5
+ 16635 903
= 16636 1
+ 83 69
+ 10901 903
= 16639 1
+ 59 5
* 17 16641
+ 69 17
* 112 16643
= 16644 847
* 17 6
= 1 16646
mulS 5 1
law 16648
refl 16599
law 16650
subst 16647 16599 16641 16649 16651
refl 16642
law 16653
subst 16645 16641 16599 16652 16654
= 1 16644
+ 69 1
* 112 16657
+ 10901 847
= 16658 16659
spec 8447 59 8448
spec 16660 5 16661
subst 16656 16642 16638 16662 16654
subst 16640 16642 16600 16655 16663
= 16636 9982
refl 16634
law 16666
subst 16665 82 83 1729 16667
subst 16637 16638 16600 16664 16668
mulS 69 1
law 16670
subst 16633 16634 16600 16669 16671
intro 16672
gen 16673
mp 16603 16631 16674
gen 16675
gen 16676
mp 87 16597 16677
intro 16678
* 4941 5
= 16680 1
* 1 18
* 5 4941
= 16683 1
+ 9585 64
+ 8226 8250
= 16686 1
+ 70 64
+ 148 8250
+ 148 1
= 16689 16690
spec 66 1 1729
spec 65 5 16692
refl 16688
law 16694
subst 16691 64 59 16693 16695
+ 1 8250
= 16686 16697
spec 65 17 16692
refl 16685
law 16700
subst 16698 9585 70 16699 16701
subst 16687 16688 77 16696 16702
* 5 113
+ 8226 59
= 16704 16705
spec 73 17 7651
spec 16706 5 16707
subst 16684 16685 77 16703 16708
* 4941 1
* 1 4941
= 16710 16711
spec 66 18 1729
spec 16712 1 16713
subst 16681 16682 77 16709 16714
gen 16715
gen 16716
gen 16717
mp 81 16679 16718
intro 16719
* 17 15813
* 17 193
+ 69 16722
= 16721 16723
imp 72 16724
all 16725
* 5 10230
+ 59 16611
= 16727 16728
ind 72
* 17 10200
= 16731 1
= 69 1
+ 59 0
+ 69 0
= 16735 16657
refl 16734
law 16737
subst 16736 0 16611 16626 16738
= 1 16735
add0 59
law 16741
subst 16740 16734 59 16742 16738
subst 16733 16734 16728 16739 16743
= 16731 70
refl 16727
law 16746
subst 16745 10230 1 10234 16747
subst 16732 59 16728 16744 16748
mp 16729 16730 16749
* 112 15827
= 16751 1
* 17 9
* 112 395
= 16754 1
+ 68 17
* 112 18
+ 16757 112
= 16758 1
+ 71 17
+ 903 148
+ 16761 112
= 16762 1
+ 70 17
+ 69 16764
+ 148 112
+ 903 16766
+ 903 1
= 16767 16768
* 112 6
= 1 16770
mulS 17 1
law 16772
refl 16722
law 16774
subst 16771 16722 16764 16773 16775
refl 16765
law 16777
subst 16769 16764 16722 16776 16778
+ 16761 1
+ 903 16690
= 16780 16781
+ 8221 5
+ 16783 1
+ 8221 8
= 16784 16785
all 16786
spec 23 69 1729
spec 16787 70 16788
spec 16782 17 16789
subst 16763 16765 16723 16779 16790
= 16758 2587
refl 16756
law 16793
subst 16792 68 71 1729 16794
subst 16759 16760 16723 16791 16795
mulS 17 8
law 16797
subst 16755 16756 16723 16796 16798
= 16751 847
addS 5 1
law 16801
refl 16721
law 16803
subst 16800 15813 9 16802 16804
subst 16752 16753 16723 16799 16805
intro 16806
gen 16807
mp 16726 16750 16808
gen 16809
gen 16810
mp 75 16720 16811
intro 16812
= 16599 14351
imp 65 16814
all 16815
= 16605 48
ind 65
= 16611 1
* 0 5
= 1 16820
spec 49 1 1729
refl 48
law 16823
subst 16821 48 0 16822 16824
subst 16819 0 48 16825 16616
mp 16817 16818 16826
= 16646 1
= 16643 1
+ 64 5
* 6 17
= 1 16831
spec 62 1 1729
spec 61 5 16833
refl 14351
law 16835
subst 16832 14351 16830 16834 16836
= 16643 42
refl 16641
law 16839
subst 16838 59 64 1729 16840
subst 16829 16830 14351 16837 16841
subst 16828 16641 14351 16842 16649
intro 16843
gen 16844
mp 16816 16827 16845
gen 16846
mp 67 16813 16847
intro 16848
* 6 193
+ 16599 193
= 16850 16851
imp 61 16852
all 16853
+ 16605 0
= 14491 16855
ind 61
= 14495 1
+ 16611 0
= 1 16859
add0 16605
law 16861
refl 16855
law 16863
subst 16860 16855 16605 16862 16864
subst 11741 16605 16855 16865 16619
subst 16858 0 16855 16866 14499
mp 16856 16857 16867
* 168 6
= 16869 1
+ 10452 168
= 16871 1
+ 60 6
+ 69 5
+ 16874 168
= 16875 1
+ 60 5
s 16877
+ 16874 17
s 16879
= 16880 1
+ 16641 1
s 16882
+ 16643 5
s 16884
= 16885 1
+ 16641 193
+ 16643 6
= 16888 15815
refl 16887
law 16890
subst 16889 16641 16599 16652 16891
= 1 16888
addS 16641 1
law 16894
subst 16893 16887 16883 16895 16891
subst 16886 16887 16851 16892 16896
= 16880 193
+ 16874 1
+ 16657 5
= 16899 16900
+ 993 1
+ 16768 5
= 16902 16903
all 16904
spec 29 59 1729
spec 16905 1 16906
spec 16901 5 16907
refl 16878
law 16909
subst 16898 16877 16882 16908 16910
subst 16881 16883 16851 16897 16911
addS 60 5
law 16913
subst 16876 16878 16851 16912 16914
= 16871 15819
subst 16916 58 60 1729 14620
subst 16872 16873 16851 16915 16917
mulS 6 1
law 16919
subst 16870 14618 16851 16918 16920
intro 16921
gen 16922
mp 16854 16868 16923
gen 16924
mp 63 16849 16925
intro 16926
* 51 193
= 16928 193
imp 56 16929
all 16930
* 51 0
= 16932 0
ind 56
mul0 51
law 16935
mp 16933 16934 16936
* 51 6
= 16938 1
+ 55 51
+ 342 51
= 16941 1
+ 55 0
s 16943
+ 342 0
s 16945
= 16946 1
s 55
= 343 193
refl 16948
law 16950
subst 16949 55 1 1729 16951
= 16946 193
add0 55
law 16954
refl 16944
law 16956
subst 16953 16943 55 16955 16957
subst 16947 16948 193 16952 16958
addS 55 0
law 16960
subst 16942 16944 193 16959 16961
mulS 51 1
law 16963
subst 16939 16940 193 16962 16964
intro 16965
gen 16966
mp 16931 16937 16967
mp 57 16927 16968
intro 16969
= 7597 1
+ 16605 1
+ 16611 5
= 16973 1
= 16973 13
refl 16972
law 16976
subst 16975 16605 0 16616 16977
subst 16974 2 1 16585 16978
mulS 1 0
law 16980
subst 16971 16972 1 16979 16981
gen 16982
mp 54 16970 16983
intro 16984
* 0 193
= 16986 0
imp 49 16987
all 16988
* 0 0
= 16990 0
ind 49
mul0 0
law 16993
mp 16991 16992 16994
* 0 6
= 16996 1
+ 48 0
+ 16820 0
= 16999 1
add0 48
law 17001
subst 17000 48 0 1729 17002
mulS 0 1
law 17004
subst 16997 16998 0 17003 17005
intro 17006
gen 17007
mp 16989 16995 17008
mp 50 16985 17009
intro 17010
= 113 25
imp 17012 12865
= 128 8
= 127 5
imp 17014 17015
all 17016
spec 40 17 1729
spec 17017 5 17018
spec 17013 1 17019
= 135 1
= 15874 1
spec 14 5 10226
subst 17022 13 8 17023 1729
subst 17021 42 8 17024 15910
mp 36 17020 17025
intro 17026
gen 17027
gen 17028
gen 17029
mp 47 17011 17030
intro 17031
+ 17 193
= 17033 15813
imp 17034 37
imp 38 17035
all 17036
= 10200 10230
imp 17038 104
ind 38
subst 16565 10230 1 10234 1729
subst 2101 10200 1 17041 15832
intro 17042
mp 17039 17040 17043
= 15870 9
inj 25 8
law 17046
+ 112 6
= 17048 1
subst 17049 15813 9 16802 1729
= 1 17048
addS 17 1
law 17052
refl 17033
law 17054
subst 17051 17033 15870 17053 17055
subst 15872 17033 9 17050 17056
mp 17045 17047 17057
mp 36 1729 17058
intro 17059
intro 17060
gen 17061
mp 17037 17044 17062
gen 17063
gen 17064
mp 41 17032 17065
intro 17066
+ 112 18
= 17068 1
+ 4941 5
= 17070 1
+ 4961 1
+ 17 112
+ 17073 1
= 17074 8296
spec 7504 17 7505
spec 17075 1 17076
= 17070 13
spec 2588 5 2589
refl 19
law 17080
subst 17078 18 4961 17079 17081
subst 17071 17072 31 17077 17082
= 1 17070
+ 4941 1
= 17085 8295
spec 2530 5 2531
spec 17086 1 17087
subst 17084 19 20 17088 17081
subst 17069 19 31 17083 17089
gen 17090
gen 17091
gen 17092
mp 35 17067 17093
intro 17094
+ 17 13
+ 135 17
= 1 17097
spec 2530 1 2531
spec 7503 5 17099
refl 26
law 17101
subst 17098 26 17096 17100 17102
= 17068 113
refl 20
law 17105
subst 17104 8 13 7806 17106
subst 17069 17096 26 17103 17107
subst 17071 20 26 17108 17088
gen 17109
gen 17110
gen 17111
mp 30 17095 17112
intro 17113
+ 18 193
+ 17 15813
= 17115 17116
imp 21 17117
all 17118
+ 8 0
+ 5 10230
= 17120 17121
ind 21
+ 18 0
= 17124 1
= 18 25
= 1 10200
refl 10230
law 17128
subst 17127 10230 1 10234 17129
subst 17126 1 10230 17130 13340
add0 8
law 17132
subst 17125 8 17121 17131 17133
mp 17122 17123 17134
+ 4941 6
= 17136 1
s 19
s 17070
= 17139 1
s 20
s 17068
= 17142 1
+ 17 9
+ 112 395
= 17145 113
= 1 15827
subst 17147 15813 9 16802 15843
refl 17144
law 17149
subst 17146 9 15813 17148 17150
= 1 17145
addS 17 8
law 17153
subst 17152 17144 17141 17154 17150
subst 17143 17144 17116 17151 17155
= 17139 193
refl 17138
law 17158
subst 17157 19 20 1729 17159
subst 17140 17141 17116 17156 17160
addS 18 1
law 17162
subst 17137 17138 17116 17161 17163
intro 17164
gen 17165
mp 17119 17135 17166
gen 17167
gen 17168
mp 24 17114 17169
intro 17170
= 15813 10172
imp 14 17172
all 17173
= 10230 2
ind 14
+ 0 5
= 1 17177
refl 2
law 17179
subst 17178 2 1 16585 17180
subst 16563 1 2 17181 10234
mp 17175 17176 17182
= 395 1
s 13
= 1 10175
spec 11 1 1729
spec 10 5 17187
subst 17186 10172 17185 17188 10246
= 395 193
refl 9
law 17191
subst 17190 8 13 1729 17192
subst 17184 17185 10172 17189 17193
subst 15828 9 10172 17194 16802
intro 17195
gen 17196
mp 17174 17183 17197
gen 17198
mp 16 17171 17199
intro 17200
+ 6 193
s 15813
= 17202 17203
imp 10 17204
all 17205
+ 193 0
= 17207 10231
ind 10
+ 6 0
= 17210 1
subst 15764 1 10230 17130 15789
add0 193
law 17213
subst 17211 193 10231 17212 17214
mp 17208 17209 17215
+ 168 6
= 17217 1
s 7
s 10178
= 17220 1
s 9
s 395
= 17223 193
refl 17222
law 17225
subst 17224 9 15813 17148 17226
= 17220 193
refl 17219
law 17229
subst 17228 7 9 1729 17230
subst 17221 17222 17203 17227 17231
addS 6 1
law 17233
subst 17218 17219 17203 17232 17234
intro 17235
gen 17236
mp 17206 17216 17237
gen 17238
mp 12 17201 17239
intro 17240
+ 0 193
= 17242 193
imp 3 17243
all 17244
+ 0 0
= 17246 0
ind 3
add0 0
law 17249
mp 17247 17248 17250
+ 0 6
= 17252 1
s 2
s 17177
= 17255 193
refl 17254
law 17257
subst 17256 2 1 1729 17258
addS 0 1
law 17260
subst 17253 17254 193 17259 17261
intro 17262
gen 17263
mp 17245 17251 17264
mp 4 17241 17265"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 3 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
