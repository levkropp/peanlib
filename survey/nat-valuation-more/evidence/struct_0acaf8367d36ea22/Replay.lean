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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
= 11 3
imp 42 7
v n4
+ 44 3
= 45 1
imp 46 7
all 47
imp 48 7
= 11 0
imp 49 50
= 5 0
imp 52 50
* 1 11
s 54
= 4 55
imp 56 7
all 57
imp 58 7
* 3 55
+ 60 1
= 5 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 59 66
imp 67 7
s 5
+ 69 3
v n7
= 70 71
imp 72 7
all 73
imp 74 7
s 11
+ 76 3
* 69 13
s 78
= 77 79
imp 80 7
all 81
imp 82 7
* 3 79
+ 84 11
= 44 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
v n9
* 11 93
s 94
+ 95 3
s 69
* 97 13
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 94
= 44 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 92 112
imp 75 113
all 114
all 115
s 13
+ 117 3
v n5
s 119
* 120 11
s 121
= 118 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 13
= 5 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 116 136
imp 137 7
imp 138 7
imp 68 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
* 3 11
= 148 13
imp 149 7
imp 147 150
imp 151 7
imp 152 7
all 153
imp 154 7
= 4 44
imp 156 7
all 157
imp 158 7
imp 52 7
* 44 3
= 161 11
imp 162 7
all 163
imp 164 7
imp 165 7
imp 160 166
imp 159 167
imp 168 7
imp 155 169
imp 170 7
imp 171 7
imp 53 172
imp 173 7
imp 174 7
imp 51 175
imp 176 7
imp 177 7
all 178
imp 179 7
= 3 0
imp 180 181
all 182
imp 43 183
imp 41 184
imp 26 185
all 186
all 187"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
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
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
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
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
imp 1214 574
all 1446
imp 1434 1447
all 1448
all 1449
all 1450
all 1451
= 118 51
imp 1453 89
all 1454
imp 1455 89
imp 1456 1405
= 0 0
imp 1458 1405
= 64 0
imp 1460 89
imp 1047 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 237 117
imp 1467 89
all 1468
imp 1469 89
imp 1458 89
imp 921 89
imp 1471 1472
imp 1470 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1459 1478
imp 1479 89
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 1405
all 1484
all 1485
all 1486
imp 1434 1406
all 1488
all 1489
all 1490
all 1491
+ 589 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1340
= 132 0
imp 1499 1340
v n11
* 5 1501
s 1502
+ 1503 1
= 1504 278
imp 1505 89
all 1506
imp 1507 89
+ 283 1502
= 132 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 271 1516
imp 1282 1517
all 1518
all 1519
imp 1520 1302
imp 1521 89
imp 1522 89
imp 252 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 1048 272
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 237 589
imp 1539 89
all 1540
imp 1541 89
imp 1499 89
* 589 1
= 1544 117
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1554 89
imp 1500 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1497 1405
imp 1499 1405
imp 1001 1517
all 1563
all 1564
imp 1565 1036
imp 1566 89
imp 1567 89
imp 252 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 64 272
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 1544 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1543 1588
imp 1542 1589
imp 1590 89
imp 1583 1591
imp 1592 89
imp 1593 89
imp 1562 1594
imp 1595 89
imp 1596 89
imp 1561 1597
imp 1598 89
= 117 5
imp 1599 1600
imp 1560 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 917 89
imp 1434 89
all 1610
imp 1611 89
imp 1612 196
all 1613
imp 1609 1614
all 1615
all 1616
= 237 17
imp 1618 89
all 1619
imp 1620 89
imp 970 89
= 1 17
imp 1622 1623
imp 493 1624
all 1625
imp 1626 89
imp 1621 1627
imp 1628 89
= 237 5
imp 1630 89
all 1631
imp 1632 89
= 1 5
imp 1622 1634
imp 361 1635
all 1636
imp 1637 89
imp 1633 1638
imp 1639 89
imp 917 109
imp 109 917
imp 1642 89
imp 1641 1643
imp 1644 89
imp 1640 1645
imp 1629 1646
all 1647
all 1648
imp 1338 1405
imp 1269 1408
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1224 1278
imp 1238 1656
imp 1657 89
imp 1655 1658
imp 1659 89
imp 1660 89
imp 1407 1661
imp 1662 89
imp 1663 89
imp 1650 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 196
all 1670
imp 1472 1671
hyp
spec 1616 5 1673
spec 1672 1 1674
= 1 117
imp 1622 1676
imp 574 1677
all 1678
imp 1679 89
imp 1470 1680
imp 1681 89
= 17 1
imp 921 1683
imp 1683 921
imp 1685 89
imp 1684 1686
imp 1687 89
imp 1640 1688
imp 1682 1689
spec 1648 5 1673
spec 1690 1 1691
mp 1629 1692 1673
mp 1640 1693 1673
mp 1641 1673 1673
intro 1695
intro 1696
mp 1644 1694 1697
intro 1698
dne 1699
mp 917 1700 1673
mp 109 1673 1701
intro 1702
mp 1609 1675 1703
intro 1704
intro 1705
intro 1706
gen 1707
gen 1708
intro 1709
= 5 51
imp 1711 89
mp 1637 1673 1673
intro 1713
intro 1714
mp 1639 1673 1715
intro 1716
dne 1717
spec 1636 5 1718
mp 917 1719 1673
= 51 5
= 51 1
imp 1722 89
imp 1633 1723
spec 194 51 1673
spec 1724 5 1725
mp 1621 1673 1673
intro 1727
intro 1728
mp 1628 1673 1729
intro 1730
dne 1731
mp 1621 1726 1732
refl 5
law 1734
subst 1623 5 51 1673 1735
mp 1721 1733 1736
intro 1737
mp 1712 1720 1738
intro 1739
mp 1641 1673 1740
spec 92 5 1673
subst 921 5 1 1673 1742
intro 1743
mp 1642 1741 1744
intro 1745
intro 1746
intro 1747
gen 1748
gen 1749
mp 1649 1710 1750
intro 1751
imp 1404 1458
imp 1223 1458
imp 256 1105
all 1755
all 1756
imp 1757 958
imp 1758 89
imp 1759 89
imp 252 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
= 1048 117
imp 1769 89
imp 1768 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
= 1418 117
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1224 1780
imp 1417 1781
imp 1782 89
imp 1775 1783
imp 1784 89
imp 1785 89
imp 1754 1786
imp 1787 89
imp 1788 89
imp 1753 1789
imp 1790 89
imp 1338 1458
imp 1340 1458
imp 256 1255
all 1794
all 1795
imp 1796 958
imp 1797 89
imp 1798 89
imp 252 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 64 132
imp 1808 89
imp 1807 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1377 1278
imp 1238 1815
imp 1816 89
imp 1814 1817
imp 1818 89
imp 1819 89
imp 1793 1820
imp 1821 89
imp 1822 89
imp 1792 1823
imp 1824 89
imp 1825 1223
imp 1393 1826
+ 596 1
= 1828 51
imp 1829 89
all 1830
imp 1831 89
imp 1832 1499
= 272 0
imp 1834 1499
= 174 1239
imp 1836 89
all 1837
imp 1838 89
v n12
* 5 1840
s 1841
+ 1842 1
= 1843 278
imp 1844 89
all 1845
imp 1846 89
+ 283 1841
= 132 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1847 1853
imp 1854 89
imp 271 1855
imp 1839 1856
all 1857
all 1858
s 767
* 1860 5
s 1861
= 742 1862
imp 1863 89
all 1864
imp 1865 89
* 1 1862
+ 1867 117
= 17 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1866 1873
imp 1874 89
imp 1875 89
imp 1859 1876
imp 1877 89
imp 1878 89
imp 252 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
= 1048 589
imp 1888 89
imp 1887 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
= 237 596
imp 1895 89
all 1896
imp 1897 89
imp 1834 89
* 596 1
= 1900 117
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1898 1906
imp 1907 89
imp 1894 1908
imp 1909 89
imp 1910 89
imp 1835 1911
imp 1912 89
imp 1913 89
imp 1833 1914
imp 1915 89
imp 1832 1405
imp 1834 1405
imp 1001 1856
all 1919
all 1920
imp 1921 1036
imp 1922 89
imp 1923 89
imp 252 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
= 64 589
imp 1933 89
imp 1932 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
= 1900 5
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1899 1944
imp 1898 1945
imp 1946 89
imp 1939 1947
imp 1948 89
imp 1949 89
imp 1918 1950
imp 1951 89
imp 1952 89
imp 1917 1953
imp 1954 89
= 132 5
imp 1955 1956
imp 1916 1957
all 1958
all 1959
+ 767 1
= 1961 51
imp 1962 89
all 1963
imp 1964 89
imp 1965 1340
= 589 0
imp 1967 1340
v n13
* 5 1969
s 1970
+ 1971 1
= 1972 278
imp 1973 89
all 1974
imp 1975 89
+ 283 1970
= 132 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 271 1984
imp 1282 1985
all 1986
all 1987
imp 1988 1302
imp 1989 89
imp 1990 89
imp 252 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 1048 596
imp 2000 89
imp 1999 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
= 237 767
imp 2007 89
all 2008
imp 2009 89
imp 1967 89
* 767 1
= 2012 117
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2011 2017
imp 2010 2018
imp 2019 89
imp 2006 2020
imp 2021 89
imp 2022 89
imp 1968 2023
imp 2024 89
imp 2025 89
imp 1966 2026
imp 2027 89
imp 1965 1405
imp 1967 1405
imp 1001 1985
all 2031
all 2032
imp 2033 1036
imp 2034 89
imp 2035 89
imp 252 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
= 64 596
imp 2045 89
imp 2044 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
= 2012 5
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2011 2056
imp 2010 2057
imp 2058 89
imp 2051 2059
imp 2060 89
imp 2061 89
imp 2030 2062
imp 2063 89
imp 2064 89
imp 2029 2065
imp 2066 89
imp 2067 1600
imp 2028 2068
all 2069
all 2070
all 2071
+ 800 1
= 2073 51
imp 2074 89
all 2075
imp 2076 89
imp 2077 1340
v n14
* 5 2079
s 2080
+ 2081 1
= 2082 278
imp 2083 89
all 2084
imp 2085 89
+ 283 2080
= 132 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 271 2094
imp 1282 2095
all 2096
all 2097
imp 2098 1302
imp 2099 89
imp 2100 89
imp 252 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 1533
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
= 237 800
imp 2115 89
all 2116
imp 2117 89
* 800 1
= 2119 117
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 1543 2124
imp 2118 2125
imp 2126 89
imp 2114 2127
imp 2128 89
imp 2129 89
imp 1500 2130
imp 2131 89
imp 2132 89
imp 2078 2133
imp 2134 89
imp 2077 1405
imp 1001 2095
all 2137
all 2138
imp 2139 1036
imp 2140 89
imp 2141 89
imp 252 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 1578
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
= 2119 5
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 1543 2160
imp 2118 2161
imp 2162 89
imp 2155 2163
imp 2164 89
imp 2165 89
imp 1562 2166
imp 2167 89
imp 2168 89
imp 2136 2169
imp 2170 89
imp 2171 1600
imp 2135 2172
all 2173
all 2174
all 2175
all 2176
spec 1607 117 1673
spec 2177 17 2178
spec 2072 5 2179
spec 1960 1 2180
spec 1603 0 2181
spec 1827 17 2182
mp 1434 2183 1673
refl 0
law 2185
intro 2186
mp 1753 1673 2187
mp 1754 1673 2187
imp 256 1017
all 2190
all 2191
imp 2192 296
imp 2193 89
imp 2194 89
imp 252 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
* 51 17
= 2204 17
imp 2205 89
imp 2203 2206
imp 2207 89
spec 1773 51 1673
spec 307 117 1673
mp 2203 1673 2210
spec 56 17 1673
mp 2205 2211 2212
intro 2213
mp 2208 2209 2214
intro 2215
mp 1775 1673 2216
intro 1673
intro 2218
mp 1782 2217 2219
intro 2220
mp 1785 2189 2221
intro 2222
mp 1788 2188 2223
intro 2224
mp 1791 2184 2225
mp 1405 1673 2226
intro 2227
gen 2228
mp 1611 1673 2229
intro 2230
dne 2231
intro 2232
gen 2233
intro 2234
gen 2235
gen 2236
mp 1617 1752 2237
intro 2238
imp 1497 89
= 25 132
imp 2241 89
all 2242
imp 2243 89
= 1334 5
imp 2245 89
all 2246
imp 2247 89
= 8 272
imp 2249 89
all 2250
imp 2251 89
= 132 1
imp 2252 2253
imp 2248 2254
spec 219 117 1673
spec 2255 5 2256
= 59 589
imp 2258 89
all 2259
imp 2260 89
imp 1531 2261
all 2262
imp 2263 1319
imp 1319 2263
imp 2265 89
imp 2264 2266
imp 1576 1577
all 2268
imp 1170 1856
all 2270
all 2271
imp 2272 1357
imp 2273 89
imp 2274 89
imp 252 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 1933
all 2284
= 59 596
imp 2286 89
all 2287
imp 2288 89
imp 1887 2289
all 2290
= 1334 117
imp 2292 89
all 2293
imp 2294 89
imp 2291 2295
imp 2295 2291
imp 2297 89
imp 2296 2298
imp 2299 89
imp 1944 2300
imp 2285 2301
imp 1899 2302
imp 1898 2303
imp 2044 2045
all 2305
= 174 1501
imp 2307 89
all 2308
imp 2309 89
imp 2310 1985
all 2311
all 2312
s 800
* 2314 5
s 2315
= 742 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 117
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
imp 2329 89
imp 2313 2330
imp 2331 89
imp 2332 89
imp 252 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
= 59 767
imp 2342 89
all 2343
imp 2344 89
imp 2341 2345
all 2346
= 1493 17
imp 2348 89
all 2349
imp 2350 89
imp 2347 2351
imp 2351 2347
imp 2353 89
imp 2352 2354
imp 2355 89
imp 2056 2356
imp 2306 2357
imp 2011 2358
imp 2010 2359
all 2360
imp 2150 1270
all 2362
= 174 1840
imp 2364 89
all 2365
imp 2366 89
imp 2367 2095
all 2368
all 2369
s 1239
* 2371 5
s 2372
= 742 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 117
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2370 2387
imp 2388 89
imp 2389 89
imp 252 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 574
all 2399
= 1828 17
imp 2401 89
all 2402
imp 2403 89
imp 2400 2404
imp 2404 2400
imp 2406 89
imp 2405 2407
imp 2408 89
imp 2160 2409
imp 2363 2410
imp 1224 2411
imp 2118 2412
all 2413
all 2414
= 237 1239
imp 2416 89
all 2417
imp 2418 89
v n15
* 5 2420
s 2421
+ 2422 1
= 2423 278
imp 2424 89
all 2425
imp 2426 89
+ 283 2421
= 132 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 271 2435
imp 1001 2436
all 2437
all 2438
imp 2439 1036
imp 2440 89
imp 2441 89
imp 252 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 1270
all 2451
* 1239 1
= 2453 5
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 1282 2436
all 2459
all 2460
imp 2461 1302
imp 2462 89
imp 2463 89
imp 252 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 574
all 2473
imp 2474 1319
imp 1319 2474
imp 2476 89
imp 2475 2477
imp 2478 89
imp 2458 2479
imp 2452 2480
imp 1224 2481
imp 2419 2482
all 2483
all 2484
all 2485
spec 1332 272 1673
spec 2486 117 2487
spec 2415 132 2488
spec 2361 5 2489
spec 2304 1 2490
= 1828 5
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
= 7 596
imp 2497 89
all 2498
imp 2499 89
imp 2496 2500
spec 636 272 1673
spec 2501 51 2502
mp 2240 2503 1673
mp 1542 2491 2504
mp 1543 2505 1673
imp 1832 1223
imp 1834 1223
imp 2283 1934
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 1947
imp 2514 89
imp 2515 89
imp 2508 2516
imp 2517 89
imp 2518 89
imp 2507 2519
imp 2520 89
imp 2521 2285
imp 2067 2306
all 2523
imp 2150 1408
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 1224 2160
imp 2118 2530
imp 2531 89
imp 2529 2532
imp 2533 89
imp 2534 89
imp 1407 2535
imp 2536 89
imp 2537 89
imp 2136 2538
imp 2539 89
imp 2540 2363
all 2541
all 2542
spec 1439 272 1673
spec 2543 132 2544
spec 2524 5 2545
spec 2522 1 2546
mp 1599 2547 1673
mp 2269 2506 2548
imp 2521 1946
imp 2067 2058
all 2551
imp 2540 2531
all 2553
all 2554
spec 1444 272 1673
spec 2555 132 2556
spec 2552 5 2557
spec 2550 1 2558
mp 1599 2559 1673
mp 1542 2560 2504
mp 1543 2561 1673
mp 1588 2549 2562
mp 2264 1673 1673
intro 2564
intro 2565
mp 2267 2563 2566
intro 2567
dne 2568
imp 1887 1934
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 1947
imp 2575 89
imp 2576 89
imp 1835 2577
imp 2578 89
imp 2579 89
imp 1833 2580
imp 2581 89
imp 2582 2291
imp 2044 2345
all 2584
imp 2067 2585
all 2586
imp 2150 574
all 2588
imp 2540 2589
all 2590
all 2591
spec 1451 272 1673
spec 2592 132 2593
spec 2587 117 2594
spec 2583 17 2595
mp 1560 2596 1673
mp 2263 2569 2597
mp 1319 2257 2598
imp 1576 2261
all 2600
imp 2601 2244
imp 2244 2601
imp 2603 89
imp 2602 2604
imp 1531 1532
all 2606
imp 1887 1933
all 2608
imp 2283 2289
all 2610
= 118 272
imp 2612 89
all 2613
imp 2614 89
imp 2611 2615
imp 2615 2611
imp 2617 89
imp 2616 2618
imp 2619 89
imp 1944 2620
imp 2609 2621
imp 1899 2622
imp 1898 2623
imp 1999 2345
all 2625
imp 2626 1319
imp 1319 2626
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2056 2631
imp 2306 2632
imp 2011 2633
imp 2010 2634
all 2635
imp 1839 2095
all 2637
all 2638
imp 2639 1876
imp 2640 89
imp 2641 89
imp 252 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 574
all 2651
= 1334 17
imp 2653 89
all 2654
imp 2655 89
imp 2652 2656
imp 2656 2652
imp 2658 89
imp 2657 2659
imp 2660 89
imp 2160 2661
imp 2363 2662
imp 1224 2663
imp 2118 2664
all 2665
all 2666
spec 2486 5 2487
spec 2667 132 2668
spec 2636 117 2669
spec 2624 17 2670
mp 1542 2671 2504
mp 1543 2672 1673
imp 2582 2609
spec 2524 117 2545
spec 2674 17 2675
mp 1560 2676 1673
mp 2607 2673 2677
imp 2582 1946
spec 2552 117 2557
spec 2679 17 2680
mp 1560 2681 1673
mp 1542 2682 2504
mp 1543 2683 1673
mp 1549 2678 2684
mp 2602 1673 1673
intro 2686
intro 2687
mp 2605 2685 2688
intro 2689
dne 2690
imp 2521 2611
spec 2587 5 2594
spec 2692 1 2693
mp 1599 2694 1673
mp 2601 2691 2695
mp 2244 2599 2696
mp 1600 1673 2697
intro 2698
imp 1576 1461
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 1471 1588
imp 1542 2705
imp 2706 89
imp 2704 2707
imp 2708 89
imp 2709 89
imp 1459 2710
imp 2711 89
imp 2712 89
imp 1561 2713
imp 2714 89
imp 1458 1223
imp 2283 1461
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 1471 1944
imp 1898 2722
imp 2723 89
imp 2721 2724
imp 2725 89
imp 2726 89
imp 2716 2727
imp 2728 89
imp 2729 89
imp 2507 2730
imp 2731 89
imp 2732 1223
imp 2044 1461
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 1471 2056
imp 2010 2739
imp 2740 89
imp 2738 2741
imp 2742 89
imp 2743 89
imp 1459 2744
imp 2745 89
imp 2746 89
imp 2029 2747
imp 2748 89
imp 2749 1405
all 2750
spec 1486 272 1673
spec 2751 5 2752
spec 2733 1 2753
imp 196 1223
= 1369 5
imp 2756 89
imp 2283 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
= 1900 17
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 197 2767
imp 1898 2768
imp 2769 89
imp 2762 2770
imp 2771 89
imp 2772 89
imp 2755 2773
imp 2774 89
imp 2775 89
imp 2507 2776
imp 2777 89
subst 2778 132 0 1673 1673
mp 2715 2754 2779
subst 1623 5 0 2780 1735
imp 1458 1340
= 1048 0
imp 2783 89
imp 1531 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 1471 1549
imp 1542 2790
imp 2791 89
imp 2789 2792
imp 2793 89
imp 2794 89
imp 2782 2795
imp 2796 89
imp 2797 89
imp 1498 2798
imp 2799 89
imp 1458 1499
imp 1887 1461
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 2724
imp 2807 89
imp 2808 89
imp 2801 2809
imp 2810 89
imp 2811 89
imp 1833 2812
imp 2813 89
imp 2814 1499
spec 2751 117 2752
spec 2815 17 2816
imp 196 1499
* 1 132
= 2819 5
imp 2820 89
imp 1887 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 1900 132
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 197 2831
imp 1898 2832
imp 2833 89
imp 2826 2834
imp 2835 89
imp 2836 89
imp 2818 2837
imp 2838 89
imp 2839 89
imp 1833 2840
imp 2841 89
subst 2842 132 0 1673 1673
mp 2800 2817 2843
subst 2253 0 5 2781 2844
mp 1600 1673 2845
intro 2846
mp 1543 2699 2847
intro 2848
dne 2849
mp 1600 1673 2850
intro 2851
imp 2521 2507
imp 2067 2029
all 2854
imp 2540 2136
all 2856
all 2857
spec 1491 272 1673
spec 2858 132 2859
spec 2855 5 2860
spec 2853 1 2861
mp 1599 2862 1673
mp 1497 2863 1673
subst 1623 5 0 2864 1735
imp 2582 1833
spec 2855 117 2860
spec 2866 17 2867
mp 1560 2868 1673
mp 1497 2869 1673
subst 2253 0 5 2865 2870
mp 1600 1673 2871
intro 2872
mp 2240 2852 2873
intro 2874
dne 2875
intro 2876
intro 2877
gen 2878
gen 2879
gen 2880
gen 2881
gen 2882
gen 2883
mp 1608 2239 2884
intro 2885
mp 1404 1673 1673
intro 2887
mp 1425 1673 1673
intro 2889
intro 2890
mp 1427 1673 2891
intro 2892
dne 2893
mp 1425 2888 2894
intro 2895
mp 1413 1673 1673
intro 2897
intro 2898
mp 1427 1673 2899
intro 2900
dne 2901
mp 1413 2896 2902
intro 2903
mp 1428 1673 1673
intro 2905
intro 2906
mp 1430 1673 2907
intro 2908
dne 2909
mp 1428 2904 2910
intro 2911
mp 1407 1673 1673
intro 2913
intro 2914
mp 1430 1673 2915
intro 2916
dne 2917
mp 1407 2912 2918
intro 2919
mp 1431 1673 1673
intro 2921
intro 2922
mp 1433 1673 2923
intro 2924
dne 2925
mp 1431 2920 2926
intro 2927
mp 1406 1673 1673
intro 2929
intro 2930
mp 1433 1673 2931
intro 2932
dne 2933
mp 1406 2928 2934
intro 2935
mp 1434 2936 1673
intro 2937
intro 2938
gen 2939
gen 2940
gen 2941
gen 2942
mp 1492 2886 2943
intro 2944
mp 1458 1673 2186
intro 2946
mp 1474 1673 1673
intro 2948
intro 2949
mp 1476 1673 2950
intro 2951
dne 2952
mp 1474 2947 2953
intro 2954
mp 1466 1673 1673
intro 2956
intro 2957
mp 1476 1673 2958
intro 2959
dne 2960
mp 1466 2955 2961
intro 2962
mp 1477 1673 1673
intro 2964
intro 2965
mp 1479 1673 2966
intro 2967
dne 2968
mp 1477 2963 2969
intro 2970
mp 1459 1673 1673
intro 2972
intro 2973
mp 1479 1673 2974
intro 2975
dne 2976
mp 1459 2971 2977
intro 2978
mp 1480 1673 1673
intro 2980
intro 2981
mp 1482 1673 2982
intro 2983
dne 2984
mp 1480 2979 2985
intro 2986
mp 1457 1673 1673
intro 2988
intro 2989
mp 1482 1673 2990
intro 2991
dne 2992
mp 1457 2987 2993
intro 2994
mp 1483 2995 1673
intro 2996
gen 2997
gen 2998
gen 2999
mp 1487 2945 3000
intro 3001
spec 572 5 1673
imp 1368 1370
imp 1560 3004
= 1369 589
imp 3006 89
imp 1887 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 1899 2767
imp 1898 3013
imp 3014 89
imp 3012 3015
imp 3016 89
imp 3017 89
imp 1835 3018
imp 3019 89
imp 3020 89
imp 1833 3021
imp 3022 89
imp 1531 1577
imp 3023 3024
all 3025
imp 1965 1223
imp 1967 1223
imp 1170 1985
all 3029
all 3030
imp 3031 1357
imp 3032 89
imp 3033 89
imp 252 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 1369 596
imp 3043 89
imp 3042 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 2012 17
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 2011 3054
imp 2010 3055
imp 3056 89
imp 3049 3057
imp 3058 89
imp 3059 89
imp 3028 3060
imp 3061 89
imp 3062 89
imp 3027 3063
imp 3064 89
imp 1932 1933
imp 3065 3066
all 3067
all 3068
imp 2077 1223
imp 1170 2095
all 3071
all 3072
imp 3073 1357
imp 3074 89
imp 3075 89
imp 252 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 1371
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
= 2119 17
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 1377 3094
imp 2118 3095
imp 3096 89
imp 3089 3097
imp 3098 89
imp 3099 89
imp 1341 3100
imp 3101 89
imp 3102 89
imp 3070 3103
imp 3104 89
imp 2044 1270
imp 3105 3106
all 3107
all 3108
all 3109
spec 1399 132 1673
spec 3110 117 3111
spec 3069 17 3112
spec 3026 5 3113
spec 3005 1 3114
mp 1393 3115 1673
mp 1214 3116 1673
mp 1270 3003 3117
intro 3118
intro 3119
gen 3120
intro 3121
gen 3122
gen 3123
gen 3124
gen 3125
mp 1452 3002 3126
intro 3127
mp 1417 1673 1673
mp 1224 3129 1673
intro 3130
mp 1425 3131 2894
intro 3132
mp 1413 3133 2902
intro 3134
mp 1428 3135 2910
intro 3136
mp 1407 3137 2918
intro 3138
mp 1431 3139 2926
intro 3140
mp 1406 3141 2934
intro 3142
mp 1434 3143 1673
intro 3144
intro 3145
intro 3146
gen 3147
gen 3148
gen 3149
gen 3150
mp 1445 3128 3151
intro 3152
intro 3117
gen 3154
intro 3155
gen 3156
gen 3157
gen 3158
gen 3159
mp 1440 3153 3160
intro 3161
* 5 17
= 3163 132
imp 1344 1189
imp 3165 89
imp 3166 89
imp 252 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
= 639 1288
imp 3176 89
all 3177
imp 3178 89
+ 1293 132
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 1520 3188
imp 3189 89
imp 3190 89
imp 252 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 1531 109
imp 3199 3200
= 639 1862
imp 3202 89
all 3203
imp 3204 89
+ 1867 132
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 89
imp 1859 3214
imp 3215 89
imp 3216 89
imp 252 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 1887 109
imp 3225 3226
all 3227
imp 2033 1072
imp 3229 89
imp 3230 89
imp 252 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 2044 109
imp 3239 3240
all 3241
all 3242
spec 1088 272 1673
spec 3243 117 3244
spec 3228 1 3245
spec 3201 5 3246
mp 1368 3247 1673
mp 3175 3248 1673
subst 1532 1 5 3249 1673
intro 3250
mp 1370 1673 1673
intro 3252
intro 3253
mp 1372 1673 3254
intro 3255
dne 3256
mp 1370 3251 3257
intro 3258
mp 1368 1673 1673
intro 3260
intro 3261
mp 1372 1673 3262
intro 3263
dne 3264
mp 1368 3259 3265
intro 3266
mp 1373 3267 1673
mp 3164 1673 3268
intro 3269
gen 3270
mp 1375 1673 3271
intro 3272
dne 3273
intro 3274
mp 1384 1673 1673
intro 3276
intro 3277
mp 1386 1673 3278
intro 3279
dne 3280
mp 1384 3275 3281
intro 3282
mp 1376 1673 1673
intro 3284
intro 3285
mp 1386 1673 3286
intro 3287
dne 3288
mp 1376 3283 3289
intro 3290
mp 1387 1673 1673
intro 3292
intro 3293
mp 1389 1673 3294
intro 3295
dne 3296
mp 1387 3291 3297
intro 3298
mp 1341 1673 1673
intro 3300
intro 3301
mp 1389 1673 3302
intro 3303
dne 3304
mp 1341 3299 3305
intro 3306
mp 1390 1673 1673
intro 3308
intro 3309
mp 1392 1673 3310
intro 3311
dne 3312
mp 1390 3307 3313
intro 3314
mp 1339 1673 1673
intro 3316
intro 3317
mp 1392 1673 3318
intro 3319
dne 3320
mp 1339 3315 3321
intro 3322
mp 1393 3323 1673
intro 3324
intro 3325
gen 3326
gen 3327
gen 3328
gen 3329
gen 3330
mp 1400 3162 3331
intro 3332
imp 1269 89
all 3334
imp 760 1517
all 3336
all 3337
imp 3338 854
imp 3339 89
imp 3340 89
imp 252 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
spec 912 132 1673
spec 3352 5 3353
imp 1839 1517
all 3355
all 3356
imp 3357 1876
imp 3358 89
imp 3359 89
imp 252 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 760 1856
all 3371
all 3372
imp 3373 854
imp 3374 89
imp 3375 89
imp 252 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
spec 912 272 1673
spec 3387 132 3388
* 17 596
* 3390 1
= 3391 272
imp 3392 89
all 3393
imp 3394 89
* 17 117
= 3391 3396
imp 3397 89
all 3398
imp 3399 89
imp 1405 89
* 117 767
* 3402 1
= 3403 153
imp 3404 89
all 3405
imp 3406 89
imp 3407 2055
imp 1224 3408
* 151 1
* 132 5
= 3410 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 917
imp 1377 3416
all 3417
spec 1233 5 1673
spec 3418 589 3419
spec 3409 17 3420
= 272 1
subst 1623 5 0 1673 1735
spec 49 17 1673
subst 2783 0 5 3423 3424
= 1 3396
refl 3163
law 3427
subst 3426 3163 132 1673 3428
subst 3422 3163 0 3425 3429
mp 1499 1673 3430
intro 3431
mp 3401 3421 3432
= 3403 5
imp 3434 89
all 3435
imp 3436 89
subst 3437 132 3163 3429 1673
mp 3400 3433 3438
mp 1904 1673 3439
intro 3440
= 3391 5
imp 3442 89
all 3443
imp 3444 89
= 3403 17
imp 3446 89
all 3447
imp 3448 89
imp 917 3437
imp 3449 3450
* 132 800
* 3452 1
= 3453 17
imp 3454 89
all 3455
imp 3456 89
= 3453 5
imp 3458 89
all 3459
imp 3460 89
imp 917 3461
imp 3457 3462
all 3463
spec 925 927 1673
spec 3464 1 3465
spec 3451 132 3466
= 174 1860
imp 3468 89
all 3469
imp 3470 89
imp 3471 1517
all 3472
all 3473
s 3452
+ 3475 1
s 866
* 3477 5
s 3478
= 3476 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 3452
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
imp 3492 89
imp 3474 3493
imp 3494 89
imp 3495 89
imp 252 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
= 639 589
imp 3505 89
all 3506
imp 3507 89
+ 640 1
= 3509 596
imp 3510 89
all 3511
imp 3512 89
= 174 2314
imp 3514 89
all 3515
imp 3516 89
imp 3517 1856
all 3518
all 3519
* 272 1239
s 3521
+ 3522 1
s 1286
* 3524 5
s 3525
= 3523 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 3521
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
imp 3539 89
imp 3520 3540
imp 3541 89
imp 3542 89
imp 252 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 2310 1856
all 3552
all 3553
imp 3554 2330
imp 3555 89
imp 3556 89
imp 252 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 3437
imp 3551 3566
imp 3513 3567
+ 866 1
= 3569 767
imp 3570 89
all 3571
imp 3572 89
= 174 2371
imp 3574 89
all 3575
imp 3576 89
imp 3577 1985
all 3578
all 3579
s 1860
* 3581 5
s 3582
= 639 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 132
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
imp 3596 89
imp 3580 3597
imp 3598 89
imp 3599 89
imp 252 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 2367 1985
all 3609
all 3610
imp 3611 2387
imp 3612 89
imp 3613 89
imp 252 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 917
imp 3608 3623
imp 3573 3624
all 3625
+ 1286 1
= 3627 117
imp 3628 89
all 3629
imp 3630 89
s 1501
= 174 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 2095
all 3637
all 3638
s 2314
* 3640 5
s 3641
= 639 3642
imp 3643 89
all 3644
imp 3645 89
* 1 3642
+ 3647 132
= 17 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3646 3653
imp 3654 89
imp 3655 89
imp 3639 3656
imp 3657 89
imp 3658 89
imp 252 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 2150 917
imp 3667 3668
imp 3631 3669
all 3670
all 3671
imp 1170 2436
all 3673
all 3674
imp 3675 1189
imp 3676 89
imp 3677 89
imp 252 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 2450 917
imp 3686 3687
imp 137 3688
all 3689
all 3690
all 3691
spec 1221 589 1673
spec 3692 376 3693
spec 3672 272 3694
spec 3626 927 3695
spec 3568 1 3696
= 1493 132
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
spec 2501 117 2502
mp 3702 3703 1673
mp 3508 3697 3704
imp 1170 1517
all 3706
all 3707
imp 3708 1189
imp 3709 89
imp 3710 89
imp 252 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 1282 1856
all 3720
all 3721
imp 3722 1302
imp 3723 89
imp 3724 89
imp 252 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
* 117 1239
s 3734
+ 3735 1
= 3736 3526
imp 3737 89
all 3738
imp 3739 89
+ 3531 3734
= 17 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
imp 3748 89
imp 3520 3749
imp 3750 89
imp 3751 89
imp 252 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3733 3760
imp 760 1985
all 3762
all 3763
imp 3764 854
imp 3765 89
imp 3766 89
imp 252 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 870 1985
all 3776
all 3777
* 117 1501
s 3779
+ 3780 1
= 3781 879
imp 3782 89
all 3783
imp 3784 89
+ 884 3779
= 17 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3785 3791
imp 3792 89
imp 3793 89
imp 3778 3794
imp 3795 89
imp 3796 89
imp 252 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3775 3805
all 3806
spec 907 589 1673
spec 3807 117 3808
spec 3761 5 3809
mp 3719 3810 1673
mp 3504 3705 3811
mp 3368 3812 1673
mp 3445 3467 3813
imp 3565 2261
spec 3815 1 1673
mp 3368 3816 1673
mp 445 3814 3817
mp 3395 3441 3818
intro 3819
imp 3733 1532
spec 3821 5 1673
mp 3719 3822 1673
mp 3164 3820 3823
mp 89 1673 3824
intro 3825
gen 3826
mp 3370 3389 3827
intro 3828
dne 3829
mp 89 1673 3830
intro 3831
gen 3832
mp 3335 3354 3833
intro 3834
dne 3835
intro 3836
dne 3837
intro 3838
mp 1320 1673 3839
imp 3708 1357
imp 3841 89
imp 3842 89
imp 252 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
spec 3387 17 3388
= 70 272
imp 3855 89
all 3856
imp 3857 89
= 1418 17
imp 3859 89
all 3860
imp 3861 89
imp 917 1422
imp 3862 3863
all 3864
spec 925 5 1673
spec 3865 1 3866
spec 923 132 3867
imp 3357 3214
imp 3869 89
imp 3870 89
imp 252 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 1828 272
imp 3880 89
all 3881
imp 3882 89
= 3509 2316
imp 3884 89
all 3885
imp 3886 89
+ 2321 272
= 17 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3887 3893
imp 3894 89
imp 3895 89
imp 3554 3896
imp 3897 89
imp 3898 89
imp 252 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3733 921
imp 3907 3908
imp 3883 3909
= 1961 589
imp 3911 89
all 3912
imp 3913 89
= 639 2373
imp 3915 89
all 3916
imp 3917 89
+ 2378 132
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3611 3927
imp 3928 89
imp 3929 89
imp 252 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 1839 1985
all 3939
all 3940
imp 3941 1876
imp 3942 89
imp 3943 89
imp 252 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 917
imp 3938 3953
imp 3914 3954
all 3955
= 2073 117
imp 3957 89
all 3958
imp 3959 89
= 174 1969
imp 3961 89
all 3962
imp 3963 89
imp 3964 2095
all 3965
all 3966
* 3632 5
s 3968
= 639 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 132
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
imp 3982 89
imp 3967 3983
imp 3984 89
imp 3985 89
imp 252 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 3668
imp 3960 3995
all 3996
all 3997
spec 3692 272 3693
spec 3998 117 3999
spec 3956 5 4000
spec 3910 1 4001
mp 3701 4002 1673
mp 3879 4003 1673
mp 3851 4004 1673
mp 917 3868 4005
spec 443 17 1673
spec 3821 1 1673
mp 3851 4008 1673
mp 1370 4007 4009
intro 4010
mp 445 4006 4011
mp 3858 1673 4012
intro 4013
gen 4014
mp 3853 3854 4015
intro 4016
dne 4017
intro 4018
gen 4019
intro 4020
mp 1321 3840 4021
intro 4022
intro 4023
intro 4024
intro 4025
intro 4026
gen 4027
gen 4028
gen 4029
gen 4030
gen 4031
mp 1333 3333 4032
intro 4033
spec 333 1 1673
= 132 198
imp 4036 89
all 4037
spec 203 117 1673
mp 1377 4039 1673
= 153 17
* 153 198
= 4042 225
* 151 198
* 117 198
= 4044 4045
= 151 117
imp 4046 4047
* 1128 198
= 4049 226
= 1128 5
imp 4050 4051
all 4052
spec 234 153 1673
spec 4053 17 4054
spec 4048 1 4055
= 3410 331
* 151 272
= 4058 1
* 132 117
* 4060 5
* 17 132
* 272 132
* 4063 17
= 4064 1
* 1 272
= 1273 4066
spec 66 132 1673
spec 4067 17 4068
subst 4065 151 4062 4069 1673
* 117 132
* 5 4071
= 1 4064
* 4071 5
* 132 272
* 4075 17
= 4076 1
* 5 132
* 117 4078
* 17 272
* 132 4080
= 4081 1
* 5 117
* 4083 132
* 4062 1
* 17 1418
= 4085 4086
* 153 1
* 117 59
= 4088 4089
all 4090
spec 86 5 1673
spec 4091 117 4092
spec 4087 132 4093
* 153 132
= 4058 4066
= 1418 2819
spec 66 117 1673
spec 4097 5 4098
refl 4095
law 4100
subst 4096 153 4083 4099 4101
= 1 4058
* 132 70
= 3410 4104
* 272 5
* 4106 1
* 272 59
= 4107 4108
all 4109
spec 86 117 1673
spec 4110 5 4111
spec 4105 132 4112
subst 4103 4095 4079 4113 4101
subst 4082 4095 4084 4102 4114
subst 4082 4084 4072 4094 4115
* 117 3411
* 272 17
* 132 4118
= 4119 1418
spec 4067 5 4068
refl 4117
law 4122
subst 4120 3411 4078 4121 4123
* 4075 1
* 132 1273
= 4125 4126
spec 4110 132 4111
spec 4127 5 4128
subst 4077 4117 4079 4124 4129
subst 4077 4079 4072 4116 4130
= 4064 1369
spec 4067 117 4068
refl 4061
law 4134
subst 4132 4060 4071 4133 4135
subst 4065 4074 4072 4131 4136
subst 4073 4061 4072 4137 4135
subst 4059 4084 4072 4094 4102
subst 4059 4072 4061 4138 4139
subst 4059 4061 4062 4070 4140
subst 4057 132 198 1673 4141
mp 4043 4056 4142
mp 4041 1673 4143
intro 4144
gen 4145
mp 4038 4040 4146
intro 4147
dne 4148
mp 914 4035 4149
intro 4150
mp 335 1673 4151
intro 4152
gen 4153
mp 1228 1673 4154
intro 4155
dne 4156
intro 4157
intro 4158
gen 4159
gen 4160
gen 4161
mp 1234 4034 4162
intro 4163
spec 3387 1 3388
= 3509 1288
imp 4166 89
all 4167
imp 4168 89
+ 1293 272
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4169 4175
imp 4176 89
imp 4177 89
imp 1520 4178
imp 4179 89
imp 4180 89
imp 252 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
* 589 117
s 4190
+ 4191 1
= 4192 1288
imp 4193 89
all 4194
imp 4195 89
+ 1293 4190
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 1520 4205
imp 4206 89
imp 4207 89
imp 252 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
* 596 132
s 4217
+ 4218 1
= 4219 1862
imp 4220 89
all 4221
imp 4222 89
+ 1867 4217
= 17 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4223 4229
imp 4230 89
imp 4231 89
imp 1859 4232
imp 4233 89
imp 4234 89
imp 252 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
= 3411 1
imp 1887 4244
imp 4243 4245
= 639 2316
imp 4247 89
all 4248
imp 4249 89
+ 2321 132
= 17 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
imp 4258 89
imp 2313 4259
imp 4260 89
imp 4261 89
imp 252 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 2341 109
imp 4270 4271
all 4272
imp 2139 1072
imp 4274 89
imp 4275 89
imp 252 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 2150 109
imp 4284 4285
all 4286
all 4287
spec 1088 589 1673
spec 4288 132 4289
spec 4273 331 4290
spec 4246 17 4291
imp 588 1856
all 4293
all 4294
* 376 5
s 4296
= 4219 4297
imp 4298 89
all 4299
imp 4300 89
* 1 4297
+ 4302 4217
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4301 4308
imp 4309 89
imp 4310 89
imp 4295 4311
imp 4312 89
imp 4313 89
imp 252 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
+ 1501 596
= 174 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 1856
all 4328
all 4329
* 596 117
s 4331
+ 4332 1
+ 800 272
s 4334
* 4335 5
s 4336
= 4333 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 4331
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
imp 4350 89
imp 4330 4351
imp 4352 89
imp 4353 89
imp 252 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 1932 4362
+ 1840 589
= 174 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 1985
all 4369
all 4370
* 767 117
s 4372
+ 4373 1
+ 1239 132
s 4375
* 4376 5
s 4377
= 4374 4378
imp 4379 89
all 4380
imp 4381 89
* 1 4378
+ 4383 4372
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4382 4389
imp 4390 89
imp 4391 89
imp 4371 4392
imp 4393 89
imp 4394 89
imp 252 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 3775 4403
all 4404
= 3569 1862
imp 4406 89
all 4407
imp 4408 89
+ 1867 589
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
imp 4417 89
imp 3357 4418
imp 4419 89
imp 4420 89
imp 252 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 760 2095
all 4430
all 4431
imp 4432 854
imp 4433 89
imp 4434 89
imp 252 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
+ 1969 589
= 174 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 2095
all 4449
all 4450
+ 1501 132
s 4452
* 4453 5
s 4454
= 1130 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 1128
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
imp 4468 89
imp 4451 4469
imp 4470 89
imp 4471 89
imp 252 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4443 4480
all 4481
all 4482
imp 3565 4483
imp 760 2436
all 4485
all 4486
imp 4487 854
imp 4488 89
imp 4489 89
imp 252 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 1124 2436
all 4499
all 4500
imp 4501 1148
imp 4502 89
imp 4503 89
imp 252 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4498 4512
all 4513
all 4514
imp 3775 4515
all 4516
spec 1165 589 1673
spec 4517 272 4518
spec 4484 117 4519
mp 4429 4520 1673
spec 4405 5 4521
spec 4363 1 4522
mp 3349 4523 1673
subst 4322 552 132 1673 4524
mp 4216 4292 4525
mp 4189 4526 1673
= 331 331
= 1418 3411
imp 4529 89
spec 4530 1 1673
refl 331
law 4532
mp 4528 4531 4533
intro 4534
subst 1277 331 17 4527 4535
mp 1779 1673 4536
intro 4537
gen 4538
mp 3351 4165 4539
intro 4540
dne 4541
mp 335 1673 4542
intro 4543
gen 4544
mp 136 1673 4545
intro 4546
dne 4547
intro 4548
intro 4549
intro 4550
gen 4551
gen 4552
gen 4553
gen 4554
gen 4555
mp 1222 4164 4556
intro 4557
imp 870 1105
all 4559
all 4560
imp 4561 986
imp 4562 89
imp 4563 89
imp 252 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
+ 767 866
= 174 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 1105
all 4578
all 4579
+ 589 638
s 4581
* 4582 5
s 4583
= 1130 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 1128
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
imp 4597 89
imp 4580 4598
imp 4599 89
imp 4600 89
imp 252 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4572 4609
all 4610
imp 1161 4611
all 4612
imp 2192 958
imp 4614 89
imp 4615 89
imp 252 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
+ 596 0
= 174 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 1017
all 4630
all 4631
s 4060
+ 4633 1
+ 272 0
s 4635
* 4636 5
s 4637
= 4634 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 4060
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4632 4652
imp 4653 89
imp 4654 89
imp 252 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4624 4663
all 4664
ind 1161
+ 767 0
= 174 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 1105
all 4672
all 4673
+ 589 0
s 4675
* 4676 5
s 4677
= 742 4678
imp 4679 89
all 4680
imp 4681 89
* 1 4678
+ 4683 117
= 17 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4682 4689
imp 4690 89
imp 4691 89
imp 4674 4692
imp 4693 89
imp 4694 89
imp 252 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
= 1 69
= 70 17
imp 1768 970
spec 972 117 1673
spec 4706 1 4707
mp 4624 4708 1673
refl 1
law 4710
subst 1634 1 51 4709 4711
spec 53 5 1673
subst 4705 51 1 4712 4713
refl 59
law 4715
subst 4704 59 5 4714 4716
imp 588 1105
all 4718
all 4719
= 3509 4297
imp 4721 89
all 4722
imp 4723 89
+ 4302 272
= 17 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
imp 4732 89
imp 4720 4733
imp 4734 89
imp 4735 89
imp 252 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
+ 17 0
+ 117 0
= 1 4746
add0 17
law 4748
refl 4745
law 4750
subst 4747 4745 17 4749 4751
subst 4744 17 4745 4752 1673
subst 4703 5 59 4717 4753
intro 4754
gen 4755
mp 4665 4666 4756
= 5 4066
imp 4758 89
imp 1269 4759
imp 4760 89
imp 4761 89
all 4762
= 174 1286
imp 4764 89
all 4765
imp 4766 89
imp 4767 1255
all 4768
all 4769
s 640
* 4771 5
s 4772
= 742 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 117
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
imp 4786 89
imp 4770 4787
imp 4788 89
imp 4789 89
imp 252 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
* 1 589
= 5 4799
imp 4800 89
imp 3851 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4798 4806
imp 870 1517
all 4808
all 4809
imp 4810 986
imp 4811 89
imp 4812 89
imp 252 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
* 1 596
= 5 4822
imp 4823 89
imp 1932 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4821 4829
all 4830
spec 1058 132 1673
spec 4831 5 4832
spec 4807 1 4833
mp 4572 4834 1673
+ 800 1286
= 174 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 1255
all 4841
all 4842
* 589 132
s 4844
+ 4845 1
+ 596 640
s 4847
* 4848 5
s 4849
= 4846 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 4844
= 17 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
imp 4863 89
imp 4843 4864
imp 4865 89
imp 4866 89
imp 252 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
+ 1239 1860
= 174 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 1517
all 4881
all 4882
s 4573
* 4884 5
s 4885
= 742 4886
imp 4887 89
all 4888
imp 4889 89
* 1 4886
+ 4891 117
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4890 4897
imp 4898 89
imp 4899 89
imp 4883 4900
imp 4901 89
imp 4902 89
imp 252 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
* 331 272
* 3411 589
= 4913 1
* 117 4066
* 132 927
= 4916 1418
subst 1623 5 4066 1673 1735
refl 4915
law 4919
subst 4917 4066 5 4918 4920
* 1 874
= 1 4916
= 4916 1
* 1048 272
* 4078 1
* 5 1418
= 4926 4927
spec 86 1 1673
spec 85 117 4929
spec 4928 272 4930
= 4913 4799
spec 4097 1 4098
refl 4912
law 4934
subst 4932 331 1048 4933 4935
= 1 4913
* 3411 1
* 132 59
= 4938 4939
spec 4110 1 4111
spec 4940 272 4941
subst 4937 4912 4915 4942 4935
subst 4924 4912 4925 4936 4943
subst 4924 4925 4922 4931 4944
subst 4923 4915 4922 4945 4920
subst 4914 4925 4922 4931 4936
subst 4914 4922 4915 4946 4947
subst 4914 4915 153 4921 4948
imp 588 1517
all 4950
all 4951
* 4217 800
s 4953
+ 4954 1
= 4955 4297
imp 4956 89
all 4957
imp 4958 89
+ 4302 4953
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 4952 4968
imp 4969 89
imp 4970 89
imp 252 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
s 138
+ 132 173
+ 272 117
s 4982
= 4983 1
+ 17 132
+ 51 4985
+ 272 376
= 1 4987
= 4987 1
+ 51 17
+ 132 4990
+ 51 117
+ 272 4992
= 4993 1
+ 51 138
+ 51 4982
= 4996 309
+ 1 272
= 1334 4998
spec 15 132 1673
spec 4999 17 5000
refl 4995
law 5002
subst 4997 138 4985 5001 5003
+ 272 309
+ 51 1334
= 5005 5006
+ 589 8
+ 5 1493
= 5008 5009
all 5010
spec 34 132 1673
spec 5011 51 5012
spec 5007 17 5013
subst 4994 4995 4986 5004 5014
= 4987 1334
= 376 1
+ 17 51
+ 1 117
= 118 5019
spec 15 17 1673
spec 5020 51 5021
+ 117 51
= 1 5023
= 5023 1
s 4745
s 4746
= 5027 198
refl 5026
law 5029
subst 5028 4745 17 4749 5030
addS 17 0
law 5032
subst 5025 5026 173 5031 5033
refl 5018
law 5035
subst 5024 5018 173 5034 5036
subst 5017 5018 4990 5022 5037
refl 4981
law 5039
subst 5016 173 4990 5038 5040
subst 4989 4991 4986 5015 5041
subst 4988 4981 4986 5042 5040
+ 4985 51
+ 117 272
+ 5045 51
= 5046 1
+ 51 132
+ 17 5048
+ 117 309
+ 51 118
= 5050 5051
+ 132 8
+ 5 133
= 5053 5054
all 5055
spec 34 17 1673
spec 5056 51 5057
spec 5052 132 5058
+ 132 51
+ 17 5060
+ 272 51
+ 117 5062
= 5063 118
spec 4999 51 5000
refl 5061
law 5066
subst 5064 5060 5048 5065 5067
+ 5045 1
+ 117 1334
= 5069 5070
+ 132 5
+ 5072 1
= 5073 5053
all 5074
spec 23 17 1673
spec 5075 132 5076
spec 5071 51 5077
subst 5047 5061 5049 5068 5078
subst 5047 5049 4986 5059 5079
s 4985
= 1 5046
+ 4985 0
s 5083
+ 5045 0
s 5085
= 5086 198
add0 4985
law 5088
refl 5084
law 5090
subst 5087 5083 4985 5089 5091
addS 4985 0
law 5093
subst 5047 5084 5081 5092 5094
refl 5044
law 5096
subst 5082 5044 5081 5095 5097
= 4983 198
refl 4980
law 5100
subst 5099 138 4985 5001 5101
subst 4984 5081 5044 5098 5102
subst 4984 5044 4986 5080 5103
subst 4984 4986 4981 5043 5104
+ 800 596
= 174 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 1255
all 5111
all 5112
+ 596 272
s 5114
* 5115 5
s 5116
= 4192 5117
imp 5118 89
all 5119
imp 5120 89
* 1 5117
+ 5122 4190
= 17 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5121 5128
imp 5129 89
imp 5130 89
imp 5113 5131
imp 5132 89
imp 5133 89
imp 252 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
+ 1239 767
= 174 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 1517
all 5148
all 5149
s 1120
* 5151 5
s 5152
= 742 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 117
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 89
imp 5150 5167
imp 5168 89
imp 5169 89
imp 252 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
s 5143
= 174 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 1517
all 5184
all 5185
* 117 800
s 5187
+ 5188 1
s 5151
* 5190 5
s 5191
= 5189 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 5187
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 89
imp 5186 5206
imp 5207 89
imp 5208 89
imp 252 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5178 5217
imp 870 1856
all 5219
all 5220
= 3736 879
imp 5222 89
all 5223
imp 5224 89
+ 884 3734
= 17 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5225 5231
imp 5232 89
imp 5233 89
imp 5221 5234
imp 5235 89
imp 5236 89
imp 252 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 3384 5245
all 5246
spec 907 272 1673
spec 5247 138 5248
spec 5218 331 5249
= 4333 5153
imp 5251 89
all 5252
imp 5253 89
+ 5158 4331
= 17 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 89
imp 5150 5263
imp 5264 89
imp 5265 89
imp 252 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 3851 5274
spec 5275 1 1673
mp 1269 5276 1673
mp 5142 5250 5277
subst 4979 4980 4981 5105 5278
subst 4911 4912 153 4949 5279
intro 5280
mp 4758 1673 1673
intro 5282
intro 5283
mp 4760 1673 5284
intro 5285
dne 5286
mp 4758 5281 5287
intro 5288
mp 1269 1673 1673
intro 5290
intro 5291
mp 4760 1673 5292
intro 5293
dne 5294
mp 1269 5289 5295
intro 5296
mp 4761 5297 1673
mp 4875 1673 5298
intro 5299
gen 5300
mp 4763 4835 5301
intro 5302
dne 5303
intro 5304
gen 5305
intro 5306
gen 5307
mp 4613 4757 5308
intro 5309
gen 5310
gen 5311
gen 5312
mp 1166 4558 5313
intro 5314
imp 4767 1017
all 5316
all 5317
= 639 4773
imp 5319 89
all 5320
imp 5321 89
+ 4778 132
= 17 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 89
imp 5318 5331
imp 5332 89
imp 5333 89
imp 252 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5318 4787
imp 5343 89
imp 5344 89
imp 252 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 109
imp 5342 5354
all 5355
all 5356
imp 1087 5357
all 5358
imp 256 850
all 5360
all 5361
= 639 239
imp 5363 89
all 5364
imp 5365 89
+ 244 132
= 17 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5366 5372
imp 5373 89
imp 5374 89
imp 5362 5375
imp 5376 89
imp 5377 89
imp 252 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5362 958
imp 5387 89
imp 5388 89
imp 252 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 109
imp 5386 5398
all 5399
all 5400
ind 1087
imp 4624 970
spec 972 17 1673
spec 5403 1 5404
mp 5397 5405 1673
subst 1634 1 51 5406 4711
spec 5403 5 5404
mp 5386 5408 1673
subst 1683 51 1 5407 5409
intro 5410
intro 5411
gen 5412
gen 5413
mp 5401 5402 5414
imp 1173 1357
imp 5416 89
imp 5417 89
imp 252 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
= 17 2819
imp 5427 89
imp 5426 5428
imp 5429 89
imp 5430 89
all 5431
imp 3471 1105
all 5433
all 5434
= 742 3479
imp 5436 89
all 5437
imp 5438 89
+ 3484 117
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 89
imp 5435 5448
imp 5449 89
imp 5450 89
imp 252 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 1313 4759
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5459 5464
imp 870 1255
all 5466
all 5467
imp 5468 986
imp 5469 89
imp 5470 89
imp 252 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 1576 4801
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5479 5484
all 5485
spec 1058 117 1673
spec 5486 17 5487
spec 5465 5 5488
mp 5342 5489 1673
= 17 4066
imp 5491 89
imp 1313 5492
imp 5493 89
imp 5494 89
all 5495
= 639 3479
imp 5497 89
all 5498
imp 5499 89
+ 3484 132
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5500 5506
imp 5507 89
imp 5508 89
imp 5435 5509
imp 5510 89
imp 5511 89
imp 252 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 3517 1255
all 5521
all 5522
= 742 3526
imp 5524 89
all 5525
imp 5526 89
+ 3531 117
= 17 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5527 5533
imp 5534 89
imp 5535 89
imp 5523 5536
imp 5537 89
imp 5538 89
imp 252 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 3368 4801
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5547 5552
spec 4831 117 4832
spec 5553 5 5554
mp 5520 5555 1673
= 117 17
* 17 589
= 5558 1
mp 5491 1673 1673
intro 5560
intro 5561
mp 5493 1673 5562
intro 5563
dne 5564
refl 17
law 5566
subst 1676 17 4066 5565 5567
= 5558 4799
imp 1285 3188
imp 5570 89
imp 5571 89
imp 252 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
= 3509 1862
imp 5581 89
all 5582
imp 5583 89
+ 1867 272
= 17 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
imp 3357 5593
imp 5594 89
imp 5595 89
imp 252 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 3368 1683
imp 5604 5605
imp 3554 4259
imp 5607 89
imp 5608 89
imp 252 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 3565 109
imp 5617 5618
all 5619
spec 5620 5 1673
spec 5606 1 5621
= 117 273
imp 5623 89
imp 5580 5624
mp 5580 1673 1673
intro 5626
intro 5627
mp 5625 1673 5628
intro 5629
dne 5630
mp 5580 5622 5631
mp 1313 1673 1673
intro 5633
intro 5634
mp 5493 1673 5635
intro 5636
dne 5637
mp 1313 5632 5638
refl 273
law 5640
subst 5569 5 1 5639 5641
subst 5559 4066 17 5568 5642
mp 5623 1673 1673
intro 5644
intro 5645
mp 5625 1673 5646
intro 5647
dne 5648
subst 2253 273 17 5643 5649
mp 5557 1673 5650
intro 5651
gen 5652
mp 5496 5556 5653
intro 5654
dne 5655
mp 37 1673 5656
intro 5657
gen 5658
mp 5432 5490 5659
intro 5660
dne 5661
intro 5662
intro 5663
gen 5664
gen 5665
intro 5666
gen 5667
mp 5359 5415 5668
gen 5669
mp 1089 5315 5670
intro 5671
imp 5432 89
= 117 4066
imp 5674 89
imp 1313 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
* 640 17
s 5681
= 7 5682
imp 5683 89
all 5684
imp 5685 89
* 1 5682
+ 5687 5
= 117 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5686 5693
imp 5694 89
imp 5695 89
all 5696
= 272 264
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 262 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
all 5707
spec 413 5 1673
spec 5708 1 5709
spec 411 117 5710
= 132 4799
imp 5712 89
imp 3368 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
spec 5716 1 1673
= 132 245
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 243 5724
imp 5725 89
= 589 264
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 262 5731
imp 5732 89
= 589 1097
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 1096 5738
imp 5739 89
imp 5733 5740
imp 1170 5741
all 5742
all 5743
= 174 1175
imp 5745 89
all 5746
imp 5747 89
+ 1180 17
= 132 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
imp 5756 89
imp 5744 5757
imp 5758 89
imp 5759 89
imp 5726 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
spec 1311 17 1673
s 2204
= 237 5767
imp 5768 89
all 5769
imp 5770 89
* 1 5767
+ 5772 51
= 117 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5771 5778
imp 5779 89
* 276 132
s 5781
= 1004 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 1002
= 272 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
imp 824 5795
imp 1001 5796
all 5797
all 5798
imp 5799 5696
imp 5800 89
imp 5801 89
imp 5780 5802
imp 5803 89
spec 5763 5 1673
mp 5780 1673 1673
= 742 1860
imp 5807 89
all 5808
imp 5809 89
= 7 461
imp 5811 89
all 5812
imp 5813 89
* 1 461
+ 5815 5
= 589 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
s 376
* 5824 272
s 5825
= 1092 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 1090
= 589 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 5823 5839
imp 5810 5840
* 276 589
s 5842
= 1242 5843
imp 5844 89
all 5845
imp 5846 89
* 1 5843
+ 5848 1240
= 596 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5847 5854
imp 5855 89
imp 605 5856
imp 3517 5857
all 5858
spec 5859 5 1673
spec 5841 1 5860
= 1828 1286
imp 5862 89
all 5863
imp 5864 89
= 742 767
imp 5866 89
all 5867
imp 5868 89
= 1961 5
imp 5870 89
all 5871
imp 5872 89
= 742 5
imp 5874 89
all 5875
imp 5876 89
imp 5873 5877
imp 5869 5878
= 639 17
imp 5880 89
all 5881
imp 5882 89
= 639 5
imp 5884 89
all 5885
imp 5886 89
imp 113 5887
imp 5883 5888
all 5889
spec 130 6 1673
spec 5890 589 5891
spec 5879 866 5892
mp 1001 5893 1673
spec 107 589 1673
mp 5865 5894 5895
mp 4767 5861 5896
mp 824 5897 1673
intro 5898
intro 5899
gen 5900
gen 5901
mp 5799 1673 5902
mp 5695 5903 1673
intro 5904
mp 5801 5806 5905
intro 5906
mp 5804 5805 5907
intro 5908
mp 5765 5766 5909
intro 5910
mp 1313 1673 5911
* 4771 17
s 5913
= 929 5914
imp 5915 89
all 5916
imp 5917 89
* 1 5914
+ 5919 927
= 117 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5918 5925
imp 5926 89
= 639 5914
imp 5928 89
all 5929
imp 5930 89
+ 5919 132
= 117 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5931 5937
imp 5938 89
* 3477 117
s 5940
= 3509 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 272
= 132 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
= 7 5941
imp 5955 89
all 5956
imp 5957 89
+ 5946 5
= 132 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
imp 5966 2253
imp 5954 5967
* 3524 132
s 5969
= 174 5970
imp 5971 89
all 5972
imp 5973 89
* 1 5970
+ 5975 17
= 272 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5974 5981
imp 5982 89
= 7 5970
imp 5984 89
all 5985
imp 5986 89
+ 5975 5
= 272 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 109
imp 5983 5996
all 5997
= 174 461
imp 5999 89
all 6000
imp 6001 89
+ 5815 17
= 589 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 5823 109
imp 6010 6011
all 6012
all 6013
= 596 539
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 537 6019
imp 6020 89
= 596 694
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 693 6026
imp 6027 89
imp 6028 109
imp 6021 6029
all 6030
all 6031
all 6032
spec 707 17 1673
spec 6033 5 6034
spec 6014 638 6035
spec 5998 117 6036
spec 5968 4066 6037
mp 5939 6038 1673
= 3509 640
imp 6040 89
all 6041
imp 6042 89
= 3569 866
imp 6044 89
all 6045
imp 6046 89
* 866 117
s 6048
= 7 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 5
= 132 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
= 837 5941
imp 6063 89
all 6064
imp 6065 89
+ 5946 835
= 132 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6062 6074
imp 6047 6075
imp 4767 5796
all 6077
spec 6078 132 1673
spec 6076 1 6079
spec 97 638 1673
mp 6043 6080 6081
mp 5695 6082 1673
mp 5927 6039 6083
mp 5674 5912 6084
intro 6085
mp 5677 5719 6086
intro 6087
mp 5718 1673 6088
intro 6089
gen 6090
mp 5697 5711 6091
intro 6092
dne 6093
intro 6094
mp 985 1673 1673
intro 6096
intro 6097
mp 987 1673 6098
intro 6099
dne 6100
mp 985 6095 6101
intro 6102
mp 873 1673 1673
intro 6104
intro 6105
mp 987 1673 6106
intro 6107
dne 6108
mp 873 6103 6109
intro 6110
mp 988 1673 1673
intro 6112
intro 6113
mp 990 1673 6114
intro 6115
dne 6116
mp 988 6111 6117
intro 6118
mp 252 1673 1673
intro 6120
intro 6121
mp 990 1673 6122
intro 6123
dne 6124
mp 252 6119 6125
intro 6126
mp 991 6127 1673
mp 5680 1673 6128
intro 6129
gen 6130
mp 993 1673 6131
intro 6132
dne 6133
mp 5673 1673 6134
intro 6135
gen 6136
mp 996 1673 6137
intro 6138
dne 6139
intro 6140
gen 6141
gen 6142
gen 6143
mp 1059 5672 6144
intro 6145
= 17 51
= 639 5767
imp 6148 89
all 6149
imp 6150 89
+ 5772 132
= 117 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6151 6157
imp 6158 89
= 7 5767
imp 6160 89
all 6161
imp 6162 89
+ 5772 5
= 117 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
= 117 1
imp 6171 6172
imp 6159 6173
* 51 117
s 6175
= 174 6176
imp 6177 89
all 6178
imp 6179 89
* 1 6176
+ 6181 17
= 132 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6180 6187
imp 6188 89
= 7 6176
imp 6190 89
all 6191
imp 6192 89
+ 6181 5
= 132 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 109
imp 6189 6202
all 6203
= 589 539
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 537 6209
imp 6210 89
= 589 694
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 693 6216
imp 6217 89
imp 6218 109
imp 6211 6219
all 6220
all 6221
all 6222
spec 707 5 1673
spec 6223 1 6224
spec 705 0 6225
spec 6204 17 6226
spec 6174 51 6227
mp 957 6228 1673
mp 252 6229 1673
intro 6230
mp 957 1673 1673
intro 6232
intro 6233
mp 959 1673 6234
intro 6235
dne 6236
mp 957 6231 6237
intro 6238
mp 945 1673 1673
intro 6240
intro 6241
mp 959 1673 6242
intro 6243
dne 6244
mp 945 6239 6245
intro 6246
mp 960 1673 1673
intro 6248
intro 6249
mp 962 1673 6250
intro 6251
dne 6252
mp 960 6247 6253
intro 6254
mp 962 1673 6122
intro 6256
dne 6257
mp 252 6255 6258
intro 6259
mp 963 6260 1673
mp 6147 1673 6261
intro 6262
gen 6263
mp 965 1673 6264
intro 6265
dne 6266
mp 1711 1673 6267
intro 6268
gen 6269
mp 968 1673 6270
intro 6271
dne 6272
intro 6273
gen 6274
gen 6275
mp 973 6146 6276
intro 6277
= 1273 117
imp 6279 89
all 6280
imp 6281 89
= 4939 17
spec 6280 59 1673
* 272 69
= 6285 1
* 4118 5
= 6287 1
= 6287 64
refl 4938
law 6290
subst 6289 3411 117 1673 6291
subst 6288 331 17 1673 6292
= 1 6287
* 4118 1
* 272 70
= 6295 6296
* 589 5
* 6298 1
* 589 59
= 6299 6300
all 6301
spec 86 132 1673
spec 6302 5 6303
spec 6297 1 6304
subst 6294 4938 4939 6305 6291
subst 6286 4938 17 6293 6306
mp 6283 6284 6307
intro 6308
mp 6282 1673 6309
intro 6310
gen 6311
mp 334 1673 6312
intro 6313
dne 6314
mp 3862 1673 6315
intro 6316
gen 6317
mp 334 1673 6318
intro 6319
dne 6320
intro 6321
intro 6322
gen 6323
gen 6324
gen 6325
mp 926 6278 6326
intro 6327
imp 997 89
all 6329
imp 6330 89
imp 911 6331
all 6332
imp 969 89
all 6334
imp 6335 89
ind 911
spec 6334 51 1673
spec 307 1 1673
mp 307 6338 6339
intro 6340
mp 6336 6337 6341
imp 5353 89
all 6343
imp 6344 89
spec 6343 1369 1673
* 117 589
s 6347
+ 6348 1
= 6349 4773
imp 6350 89
all 6351
imp 6352 89
+ 4778 6347
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 5318 6362
imp 6363 89
imp 6364 89
imp 252 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 1047 6373
* 117 596
s 6375
+ 6376 1
= 6377 879
imp 6378 89
all 6379
imp 6380 89
+ 884 6375
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 89
imp 4561 6390
imp 6391 89
imp 6392 89
imp 252 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 1119 6401
all 6402
spec 907 17 1673
spec 6403 5 6404
spec 6374 1 6405
mp 865 6406 1673
mp 904 6346 6407
intro 6408
mp 6345 1673 6409
intro 6410
gen 6411
mp 910 1673 6412
intro 6413
dne 6414
intro 6415
gen 6416
mp 6333 6342 6417
gen 6418
mp 913 6328 6419
intro 6420
* 132 589
s 6422
+ 6423 1
= 6424 4773
imp 6425 89
all 6426
imp 6427 89
+ 4778 6422
= 17 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6436 89
imp 5318 6437
imp 6438 89
imp 6439 89
imp 252 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
* 272 596
s 6449
+ 6450 1
= 6451 3479
imp 6452 89
all 6453
imp 6454 89
+ 3484 6449
= 17 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6455 6461
imp 6462 89
imp 6463 89
imp 5435 6464
imp 6465 89
imp 6466 89
imp 252 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
= 7 458
imp 6476 89
all 6477
imp 6478 89
* 1 458
+ 6480 5
= 589 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6479 6486
imp 6487 89
imp 6488 271
imp 3471 6489
all 6490
all 6491
imp 6492 89
imp 6463 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 605 271
imp 3517 6501
all 6502
all 6503
imp 6504 89
imp 5535 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
= 800 769
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 766 6518
imp 6519 89
imp 6520 271
imp 760 6521
all 6522
all 6523
imp 6524 89
imp 756 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
all 6533
all 6534
spec 792 5 1673
spec 6535 1 6536
spec 790 376 6537
spec 6513 4062 6538
* 589 767
s 6540
+ 6541 1
= 6542 3526
imp 6543 89
all 6544
imp 6545 89
+ 3531 6540
= 17 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6546 6552
imp 6553 89
imp 6554 89
imp 5523 6555
imp 6556 89
imp 6557 89
imp 252 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 3577 1517
all 6567
all 6568
* 596 800
s 6570
+ 6571 1
= 6572 3583
imp 6573 89
all 6574
imp 6575 89
+ 3588 6570
= 17 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6576 6582
imp 6583 89
imp 6584 89
imp 6569 6585
imp 6586 89
imp 6587 89
imp 252 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
= 117 245
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 243 6601
imp 6602 89
= 272 1247
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 1246 6608
imp 6609 89
imp 5704 6610
imp 3517 6611
all 6612
all 6613
= 117 6547
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6546 6619
imp 6620 89
imp 6621 89
imp 6614 6622
imp 6623 89
imp 6624 89
imp 6603 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
spec 6594 5 1673
spec 6628 1 1673
= 237 6176
imp 6633 89
all 6634
imp 6635 89
+ 6181 51
= 132 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6636 6642
imp 6643 89
= 309 866
imp 6645 89
all 6646
imp 6647 89
= 309 1286
imp 6649 89
all 6650
imp 6651 89
* 51 132
s 6653
= 7 6654
imp 6655 89
all 6656
imp 6657 89
* 1 6654
+ 6659 5
= 272 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6658 6665
imp 6666 89
imp 6667 6171
imp 6652 6668
spec 6491 0 1673
spec 6669 51 6670
spec 313 272 1673
mp 6648 6671 6672
mp 6644 6673 1673
mp 252 1673 6674
= 5 596
imp 6676 89
* 276 272
s 6678
= 1092 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 1090
= 589 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
+ 276 1
= 6693 1860
imp 6694 89
all 6695
imp 6696 89
+ 5824 1
= 6698 2314
imp 6699 89
all 6700
imp 6701 89
* 5824 589
s 6703
= 7 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 5
= 596 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
* 5824 132
s 6718
= 7 6719
imp 6720 89
all 6721
imp 6722 89
* 1 6719
+ 6724 5
= 272 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
imp 6717 6732
imp 6702 6733
* 1 767
imp 776 6488
imp 3577 6736
all 6737
spec 6738 6 1673
spec 6734 6735 6739
= 6698 6
imp 6741 89
all 6742
imp 6743 89
imp 5877 6744
spec 180 6 1673
spec 6745 596 6746
mp 1170 6747 1673
mp 6697 6740 6748
= 742 800
imp 6750 89
all 6751
imp 6752 89
* 376 589
s 6754
= 7 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 5
= 596 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
= 1242 6704
imp 6769 89
all 6770
imp 6771 89
+ 6709 1240
= 596 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6772 6778
imp 6779 89
imp 6768 6780
imp 6753 6781
* 276 596
s 6783
= 1504 6784
imp 6785 89
all 6786
imp 6787 89
* 1 6784
+ 6789 1502
= 767 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
imp 776 6797
imp 1839 6798
all 6799
spec 6800 5 1673
spec 6782 1 6801
mp 1170 6802 1673
all 6738
imp 3636 810
all 6805
all 6806
= 742 2314
imp 6808 89
all 6809
imp 6810 89
imp 701 6768
imp 6811 6812
imp 6807 6813
s 1840
= 174 6815
imp 6816 89
all 6817
imp 6818 89
* 173 800
s 6820
= 7 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 5
= 1239 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
imp 6834 776
imp 6819 6835
all 6836
all 6837
imp 6488 776
imp 3577 6839
imp 6838 6840
all 6841
* 173 1239
s 6843
= 7 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 5
= 1501 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 809
imp 588 6858
all 6859
all 6860
imp 605 809
imp 817 6862
imp 6861 6863
all 6864
all 6865
* 173 1501
s 6867
= 7 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 5
= 1840 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
= 1239 598
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 595 6886
imp 6887 89
imp 6881 6888
imp 588 6889
all 6890
all 6891
= 767 720
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 718 6897
imp 6898 89
imp 6899 6834
imp 817 6900
imp 6892 6901
all 6902
all 6903
all 6904
* 173 1840
s 6906
= 7 6907
imp 6908 89
all 6909
imp 6910 89
* 1 6907
+ 6912 5
= 1969 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6911 6918
imp 6919 89
imp 6920 605
imp 588 6921
all 6922
all 6923
imp 824 6857
imp 817 6925
imp 6924 6926
all 6927
all 6928
all 6929
all 6930
= 2079 802
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 799 6936
imp 6937 89
imp 6938 605
imp 588 6939
all 6940
all 6941
= 1840 598
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 595 6947
imp 6948 89
imp 824 6949
imp 817 6950
imp 6942 6951
all 6952
all 6953
all 6954
all 6955
all 6956
spec 833 272 1673
spec 6957 132 6958
spec 6931 117 6959
spec 6905 17 6960
spec 6866 1286 6961
spec 6842 5 6962
spec 6814 1 6963
mp 6804 6964 1673
mp 3471 6965 1673
mp 271 6966 1673
mp 6488 6803 6967
mp 6692 6749 6968
intro 6969
= 25 767
imp 6971 89
all 6972
imp 6973 89
imp 1683 89
imp 6975 5877
imp 126 6976
spec 215 5 1673
spec 6977 596 6978
= 742 6
imp 6980 89
all 6981
imp 6982 89
imp 6983 126
spec 345 5 1673
spec 6984 596 6985
mp 3471 6986 1673
mp 6974 6979 6987
mp 6677 6988 1673
mp 1170 6970 6989
mp 1104 1673 6990
intro 6991
* 17 1239
s 6993
+ 6994 1
s 6
* 6996 132
s 6997
= 6995 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 6993
= 272 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
subst 1623 5 596 1673 1735
* 3640 132
s 7013
= 1242 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 1240
= 272 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
* 1860 117
s 7028
= 7 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 5
= 132 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
= 3627 7029
imp 7043 89
all 7044
imp 7045 89
+ 7034 596
= 132 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7046 7052
imp 7053 89
+ 1860 1
* 2314 132
s 7056
= 7055 7057
imp 7058 89
all 7059
imp 7060 89
* 1 7057
+ 7062 767
= 272 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7061 7068
imp 7069 89
= 7 7057
imp 7071 89
all 7072
imp 7073 89
+ 7062 5
= 272 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
= 596 1
imp 7082 7083
imp 7070 7084
* 2371 272
s 7086
= 174 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 17
= 589 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
= 7 7087
imp 7101 89
all 7102
imp 7103 89
+ 7092 5
= 589 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7104 7110
imp 7111 89
imp 7112 109
imp 7100 7113
all 7114
= 174 6755
imp 7116 89
all 7117
imp 7118 89
+ 6760 17
= 596 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 6768 109
imp 7127 7128
all 7129
all 7130
= 767 539
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 537 7136
imp 7137 89
= 767 694
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 693 7143
imp 7144 89
imp 7145 109
imp 7138 7146
all 7147
all 7148
all 7149
spec 707 117 1673
spec 7150 17 7151
spec 7131 596 7152
spec 7115 589 7153
spec 7085 1 7154
* 1860 272
s 7156
= 3627 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 596
= 589 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
= 7055 1860
imp 7171 89
all 7172
imp 7173 89
+ 2314 1
= 7175 2314
imp 7176 89
all 7177
imp 7178 89
* 2314 589
s 7180
= 7 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 5
= 596 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
imp 7194 7082
imp 7179 7195
spec 6738 596 1673
spec 7196 589 7197
spec 97 1286 1673
mp 7174 7198 7199
mp 7170 7200 1673
mp 7054 7155 7201
= 174 502
imp 7203 89
all 7204
imp 7205 89
* 1 502
+ 7207 17
= 272 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 7206 7213
imp 7214 89
subst 7215 5 596 1673 1673
mp 7042 7202 7216
subst 7027 589 1 7217 1673
subst 7011 596 5 7012 7218
mp 1104 1673 7219
intro 7220
mp 6677 6992 7221
intro 7222
dne 7223
intro 7224
intro 7225
gen 7226
gen 7227
mp 5435 1673 7228
mp 6463 7229 1673
intro 7230
mp 6466 6675 7231
intro 7232
mp 6469 6632 7233
intro 7234
mp 6630 6631 7235
intro 7236
intro 7237
mp 6492 1673 1673
intro 7239
intro 7240
mp 6494 1673 7241
intro 7242
dne 7243
mp 6492 7238 7244
intro 7245
mp 6463 1673 1673
intro 7247
intro 7248
mp 6494 1673 7249
intro 7250
dne 7251
mp 6463 7246 7252
intro 7253
mp 6495 7254 1673
mp 6596 1673 7255
intro 7256
gen 7257
mp 6497 1673 7258
intro 7259
dne 7260
mp 6566 1673 7261
intro 7262
gen 7263
mp 6500 6539 7264
intro 7265
dne 7266
intro 7267
mp 756 1673 1673
intro 7269
intro 7270
mp 855 1673 7271
intro 7272
dne 7273
mp 756 7268 7274
intro 7275
mp 853 1673 1673
intro 7277
intro 7278
mp 855 1673 7279
intro 7280
dne 7281
mp 853 7276 7282
intro 7283
mp 856 1673 1673
intro 7285
intro 7286
mp 858 1673 7287
intro 7288
dne 7289
mp 856 7284 7290
intro 7291
mp 858 1673 6122
intro 7293
dne 7294
mp 252 7292 7295
intro 7296
mp 859 7297 1673
mp 6475 1673 7298
intro 7299
gen 7300
mp 861 1673 7301
intro 7302
dne 7303
mp 6448 1673 7304
intro 7305
gen 7306
mp 864 1673 7307
intro 7308
dne 7309
intro 7310
gen 7311
gen 7312
gen 7313
mp 908 6421 7314
intro 7315
* 376 596
s 7317
= 7 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 5
= 767 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
imp 7331 89
all 7332
imp 809 89
all 7334
imp 7335 89
= 1239 264
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 262 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
all 7346
spec 413 589 1673
spec 7347 272 7348
spec 7336 5 7349
= 174 7318
imp 7351 89
all 7352
imp 7353 89
+ 7323 17
= 767 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
* 638 767
s 7363
= 7 7364
imp 7365 89
all 7366
imp 7367 89
* 1 7364
+ 7369 5
= 800 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7368 7375
imp 7376 89
* 638 589
s 7378
= 174 7379
imp 7380 89
all 7381
imp 7382 89
* 1 7379
+ 7384 17
= 596 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7383 7390
imp 7391 89
= 7 7379
imp 7393 89
all 7394
imp 7395 89
+ 7384 5
= 596 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7396 7402
imp 7403 89
imp 7404 109
imp 7392 7405
* 640 596
s 7407
= 174 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 17
= 767 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
= 7 7408
imp 7422 89
all 7423
imp 7424 89
+ 7413 5
= 767 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7425 7431
imp 7432 89
imp 7433 109
imp 7421 7434
all 7435
* 376 767
s 7437
= 174 7438
imp 7439 89
all 7440
imp 7441 89
* 1 7438
+ 7443 17
= 800 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
= 7 7438
imp 7452 89
all 7453
imp 7454 89
+ 7443 5
= 800 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 109
imp 7451 7464
all 7465
all 7466
= 1239 539
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 537 7472
imp 7473 89
= 1239 694
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 693 7479
imp 7480 89
imp 7481 109
imp 7474 7482
all 7483
all 7484
all 7485
spec 707 272 1673
spec 7486 132 7487
spec 7467 17 7488
spec 7436 1 7489
spec 7406 5 7490
= 742 132
imp 7492 89
all 7493
imp 7494 89
= 639 272
imp 7496 89
all 7497
imp 7498 89
imp 7377 7404
imp 7499 7500
imp 760 6835
all 7502
spec 7503 17 1673
spec 7501 1 7504
mp 7495 7505 1673
mp 7331 7506 1673
mp 5823 7491 7507
mp 6010 7508 1673
subst 7377 1 5 7509 1673
mp 7362 1673 7510
intro 7511
gen 7512
mp 7333 7350 7513
intro 7514
dne 7515
intro 7516
intro 7517
intro 7518
gen 7519
gen 7520
gen 7521
gen 7522
gen 7523
gen 7524
gen 7525
mp 834 7316 7526
intro 7527
imp 441 361
imp 322 7529
all 7530
+ 272 17
+ 7532 1
= 7533 5
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
imp 7540 89
imp 322 7541
imp 7542 89
imp 7543 89
all 7544
+ 589 117
+ 7546 1
= 7547 5
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 364 7552
imp 7553 89
imp 7554 89
imp 322 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
spec 374 118 1673
spec 7560 5 7561
imp 809 271
imp 1001 7563
all 7564
all 7565
imp 7566 89
imp 1071 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 776 727
imp 760 7576
all 7577
all 7578
imp 7579 89
all 7580
imp 2252 361
imp 322 7582
all 7583
= 1493 5
imp 7585 89
all 7586
imp 7587 89
imp 809 727
imp 1001 7589
all 7590
all 7591
imp 7592 89
all 7593
imp 7594 89
imp 7588 7595
imp 7584 7596
imp 322 7597
imp 6834 727
imp 588 7599
all 7600
all 7601
imp 7602 89
all 7603
imp 7604 89
imp 2495 7605
imp 364 7606
imp 322 7607
all 7608
= 1501 598
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 595 7614
imp 7615 89
imp 7616 727
imp 588 7617
all 7618
all 7619
imp 7620 89
all 7621
imp 7622 89
imp 5873 7623
imp 364 7624
imp 322 7625
all 7626
all 7627
spec 740 132 1673
spec 7628 117 7629
spec 7609 17 7630
spec 7598 1 7631
mp 322 7632 1673
mp 7531 7633 1673
= 1334 7532
imp 7635 89
all 7636
imp 7637 89
= 1493 7546
imp 7639 89
all 7640
imp 7641 89
imp 7551 7588
imp 7642 7643
imp 113 2495
imp 2404 7645
all 7646
spec 130 132 1673
spec 7647 5072 7648
spec 7644 1 7649
= 5072 5072
spec 7636 5 1673
refl 5072
law 7653
mp 7651 7652 7654
intro 7655
mp 7638 7650 7656
mp 7537 7657 1673
mp 2248 7634 7658
= 3509 1175
imp 7660 89
all 7661
imp 7662 89
+ 1180 272
= 17 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
imp 6834 271
imp 1170 7672
all 7673
all 7674
imp 7675 89
imp 7671 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
* 640 117
s 7685
= 639 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 132
= 5 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
= 132 6481
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 6479 7704
imp 7705 89
= 117 6481
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 6479 7711
imp 7712 89
imp 7706 7713
imp 1001 7714
all 7715
all 7716
imp 7717 89
imp 7699 7718
imp 7719 89
imp 7720 89
all 7721
imp 2252 493
imp 322 7723
all 7724
= 8 589
imp 7726 89
all 7727
imp 7728 89
imp 7729 574
imp 322 7730
all 7731
* 866 132
s 7733
= 174 7734
imp 7735 89
all 7736
imp 7737 89
* 1 7734
+ 7739 17
= 5 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7738 7745
imp 7746 89
= 272 598
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 595 7752
imp 7753 89
imp 7754 612
imp 1170 7755
all 7756
all 7757
imp 7758 89
imp 7747 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 357 7764
imp 7732 7765
imp 570 7766
imp 357 445
imp 322 7768
all 7769
= 5 6003
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 6002 7775
imp 7776 89
= 589 769
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 766 7782
imp 7783 89
= 117 769
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 766 7789
imp 7790 89
imp 7784 7791
imp 588 7792
all 7793
all 7794
imp 7795 89
imp 7777 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 441 7801
imp 7770 7802
imp 437 7803
all 7804
spec 628 1 1673
spec 627 5 7806
spec 7805 117 7807
spec 7767 17 7808
mp 318 7809 1673
mp 7725 7810 1673
= 7547 17
imp 7812 89
all 7813
imp 7814 89
= 118 7546
imp 7816 89
all 7817
imp 7818 89
+ 596 132
= 133 7820
imp 7821 89
all 7822
imp 7823 89
+ 7820 1
= 7825 5
imp 7826 89
all 7827
imp 7828 89
imp 7829 712
imp 7824 7830
imp 113 2248
imp 2656 7832
all 7833
spec 130 17 1673
spec 7834 7532 7835
spec 7831 5 7836
+ 17 272
= 7838 7532
spec 7817 272 1673
spec 5020 272 5021
mp 7839 7840 7841
intro 7842
mp 7819 7837 7843
mp 7815 7844 1673
mp 122 7811 7845
= 3569 1288
imp 7847 89
all 7848
imp 7849 89
+ 1293 589
= 17 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7850 7856
imp 7857 89
imp 6857 271
imp 1282 7859
all 7860
all 7861
imp 7862 89
imp 7858 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
spec 7869 1 1673
imp 809 7713
imp 1001 7873
all 7874
all 7875
imp 7876 89
imp 7699 7877
imp 7878 89
spec 7679 17 1673
mp 7699 1673 1673
= 272 6761
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 6759 7886
imp 7887 89
= 132 6761
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 6759 7893
imp 7894 89
imp 7888 7895
imp 5869 7896
= 272 769
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 766 7902
imp 7903 89
imp 7784 7904
imp 1282 7905
all 7906
spec 7907 5 1673
spec 7897 1 7908
mp 1001 7909 1673
* 376 800
s 7911
= 7 7912
imp 7913 89
all 7914
imp 7915 89
* 1 7912
+ 7917 5
= 1239 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7916 7923
imp 7924 89
imp 7925 7888
imp 5869 7926
imp 6857 7784
imp 1282 7928
all 7929
spec 7930 5 1673
spec 7927 1 7931
mp 1001 7932 1673
mp 809 7933 1673
mp 7706 7910 7934
intro 7935
intro 7936
gen 7937
gen 7938
mp 7876 7881 7939
intro 7940
mp 7879 7880 7941
intro 7942
mp 7681 7872 7943
intro 7944
intro 7945
mp 7717 1673 1673
intro 7947
intro 7948
mp 7719 1673 7949
intro 7950
dne 7951
mp 7717 7946 7952
intro 7953
intro 7881
intro 7955
mp 7719 1673 7956
intro 7957
dne 7958
mp 7699 7954 7959
intro 7960
mp 7720 7961 1673
mp 7871 1673 7962
intro 7963
gen 7964
mp 7722 7846 7965
intro 7966
dne 7967
mp 7684 1673 7968
intro 7969
gen 7970
mp 7581 7659 7971
intro 7972
dne 7973
intro 7974
mp 7537 1673 1673
intro 7976
intro 7977
mp 7539 1673 7978
intro 7979
dne 7980
mp 7537 7975 7981
intro 7982
mp 7531 1673 1673
intro 7984
intro 7985
mp 7539 1673 7986
intro 7987
dne 7988
mp 7531 7983 7989
intro 7990
mp 7540 1673 1673
intro 7992
intro 7993
mp 7542 1673 7994
intro 7995
dne 7996
mp 7540 7991 7997
intro 7998
mp 322 1673 1673
intro 8000
intro 8001
mp 7542 1673 8002
intro 8003
dne 8004
mp 322 7999 8005
intro 8006
mp 7543 8007 1673
mp 7575 1673 8008
intro 8009
gen 8010
mp 7545 7562 8011
intro 8012
dne 8013
gen 8014
gen 8015
gen 8016
gen 8017
mp 793 7528 8018
intro 8019
= 174 132
imp 8021 89
all 8022
imp 8023 89
imp 776 7713
imp 8024 8025
all 8026
all 8027
imp 8028 89
all 8029
imp 8030 89
imp 357 8031
all 8032
= 25 17
imp 8034 89
all 8035
imp 8036 89
spec 8032 5 1673
spec 97 5 1673
mp 8037 8038 8039
intro 8040
= 174 638
imp 8042 89
all 8043
imp 8044 89
imp 8045 8025
all 8046
all 8047
imp 8048 89
all 8049
imp 8050 89
imp 500 8051
imp 8032 8052
all 8053
= 2 17
imp 8055 89
all 8056
imp 8057 89
imp 256 728
all 8059
all 8060
imp 8061 89
all 8062
imp 8063 89
imp 8058 8064
ind 8032
= 0 264
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 262 8071
imp 8072 89
imp 6488 8073
imp 256 8074
all 8075
all 8076
spec 8062 0 1673
= 174 17
imp 8079 89
all 8080
imp 8081 89
spec 186 5 1673
= 742 0
imp 8084 89
all 8085
imp 8086 89
imp 102 5877
imp 8087 8088
spec 5890 0 5891
spec 8089 5 8090
mp 256 8091 1673
spec 102 5 1673
mp 8058 8092 8093
mp 8082 8083 8094
intro 8095
dne 8096
intro 8097
intro 8098
gen 8099
gen 8100
mp 8077 8078 8101
intro 8102
intro 8103
mp 8065 8066 8104
mp 357 1673 1673
= 174 640
imp 8107 89
all 8108
imp 8109 89
imp 809 612
imp 8110 8111
all 8112
all 8113
imp 8114 89
all 8115
imp 8116 89
imp 6768 89
all 8118
imp 776 89
all 8120
imp 8121 89
= 800 264
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 262 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
all 8132
spec 413 272 1673
spec 8133 132 8134
spec 8122 5 8135
imp 6834 7791
imp 870 8137
all 8138
all 8139
imp 8140 89
all 8141
imp 8142 89
* 638 272
s 8144
= 174 8145
imp 8146 89
all 8147
imp 8148 89
* 1 8145
+ 8150 17
= 5 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8149 8156
imp 8157 89
imp 7904 7791
imp 760 8159
all 8160
all 8161
imp 8162 89
imp 8158 8163
imp 8164 89
imp 8165 89
all 8166
= 309 272
imp 8168 89
all 8169
imp 8170 89
imp 2252 2261
imp 322 8172
all 8173
* 640 589
s 8175
= 174 8176
imp 8177 89
all 8178
imp 8179 89
* 1 8176
+ 8181 17
= 5 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8180 8187
imp 8188 89
= 589 802
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 799 8194
imp 8195 89
= 117 802
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 799 8201
imp 8202 89
imp 8196 8203
imp 1001 8204
all 8205
all 8206
imp 8207 89
imp 8189 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 2252 8213
imp 8174 8214
imp 8171 8215
= 309 589
imp 8217 89
all 8218
imp 8219 89
imp 357 2289
imp 322 8221
all 8222
= 5 7355
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 7354 8228
imp 8229 89
= 596 6827
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 6825 8235
imp 8236 89
= 117 6827
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 6825 8242
imp 8243 89
imp 8237 8244
imp 588 8245
all 8246
all 8247
imp 8248 89
imp 8230 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 7729 8254
imp 8223 8255
imp 8220 8256
all 8257
= 767 598
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 595 8263
imp 8264 89
imp 8265 612
imp 588 8266
all 8267
all 8268
imp 8269 89
imp 584 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 357 8275
imp 577 8276
imp 570 8277
all 8278
all 8279
spec 628 5 1673
spec 8280 117 8281
spec 8258 17 8282
spec 8216 1 8283
mp 437 8284 1673
= 8 596
imp 8286 89
all 8287
imp 8288 89
imp 8289 2261
imp 322 8290
spec 8291 1 1673
mp 322 8292 1673
= 133 589
imp 8294 89
all 8295
imp 8296 89
= 25 272
imp 8298 89
all 8299
imp 8300 89
imp 2248 113
imp 8301 8302
spec 130 1 1673
spec 129 117 8304
spec 8303 272 8305
mp 441 8306 1673
mp 8297 8307 1673
mp 7729 8293 8308
intro 8309
intro 8310
gen 8311
mp 448 8285 8312
= 1828 132
imp 8314 89
all 8315
imp 8316 89
imp 5873 113
imp 6974 8318
spec 129 589 8304
spec 8319 117 8320
* 638 596
s 8322
= 7 8323
imp 8324 89
all 8325
imp 8326 89
* 1 8323
+ 8328 5
= 767 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8327 8334
imp 8335 89
= 8 767
imp 8337 89
all 8338
imp 8339 89
imp 8336 8340
= 8 800
imp 8342 89
all 8343
imp 8344 89
imp 809 8345
all 8346
= 8 1239
imp 8348 89
all 8349
imp 8350 89
imp 7343 8351
all 8352
all 8353
spec 633 589 1673
spec 8354 272 8355
spec 8347 17 8356
spec 8341 1 8357
mp 6768 8358 1673
mp 8289 8321 8359
mp 8317 8360 1673
mp 441 8313 8361
imp 6857 8203
imp 4767 8363
all 8364
all 8365
imp 8366 89
all 8367
imp 8368 89
spec 8367 1 1673
= 5 272
imp 8371 89
= 742 596
imp 8373 89
all 8374
imp 8375 89
= 589 7456
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 7455 8381
imp 8382 89
= 132 7456
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 7455 8388
imp 8389 89
imp 8383 8390
imp 8376 8391
= 272 6827
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 6825 8397
imp 8398 89
imp 8237 8399
imp 1170 8400
all 8401
spec 8402 5 1673
spec 8392 1 8403
mp 760 8404 1673
* 376 1239
s 8406
= 7 8407
imp 8408 89
all 8409
imp 8410 89
* 1 8407
+ 8412 5
= 1501 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8411 8418
imp 8419 89
imp 8420 8383
imp 8376 8421
imp 6881 8237
imp 1170 8423
all 8424
spec 8425 5 1673
spec 8422 1 8426
mp 760 8427 1673
mp 6834 8428 1673
mp 7904 8405 8429
intro 8430
= 25 589
imp 8432 89
all 8433
imp 8434 89
spec 6977 272 6978
spec 6984 272 6985
mp 870 8437 1673
mp 8435 8436 8438
mp 8372 8439 1673
mp 760 8431 8440
mp 7791 1673 8441
intro 8442
* 6 767
s 8444
= 174 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 17
= 132 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
subst 1623 5 272 1673 1735
* 866 800
s 8460
= 7 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 5
= 1239 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
* 1286 767
s 8475
= 7 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 5
= 132 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
= 639 8461
imp 8490 89
all 8491
imp 8492 89
+ 8466 132
= 1239 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8493 8499
imp 8500 89
* 1286 1239
s 8502
= 3509 8503
imp 8504 89
all 8505
imp 8506 89
* 1 8503
+ 8508 272
= 1501 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8507 8514
imp 8515 89
= 7 8503
imp 8517 89
all 8518
imp 8519 89
+ 8508 5
= 1501 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8520 8526
imp 8527 89
imp 8528 2253
imp 8516 8529
* 1860 1501
s 8531
= 174 8532
imp 8533 89
all 8534
imp 8535 89
* 1 8532
+ 8537 17
= 1840 8538
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 8536 8543
imp 8544 89
= 7 8532
imp 8546 89
all 8547
imp 8548 89
+ 8537 5
= 1840 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8549 8555
imp 8556 89
imp 8557 109
imp 8545 8558
all 8559
* 376 1840
s 8561
= 174 8562
imp 8563 89
all 8564
imp 8565 89
* 1 8562
+ 8567 17
= 1969 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8566 8573
imp 8574 89
= 7 8562
imp 8576 89
all 8577
imp 8578 89
+ 8567 5
= 1969 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8579 8585
imp 8586 89
imp 8587 109
imp 8575 8588
all 8589
all 8590
= 2079 539
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 537 8596
imp 8597 89
= 2079 694
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 693 8603
imp 8604 89
imp 8605 109
imp 8598 8606
all 8607
all 8608
all 8609
spec 707 800 1673
spec 8610 767 8611
spec 8591 272 8612
spec 8560 117 8613
spec 8530 1 8614
mp 8501 8615 1673
mp 8474 8616 1673
subst 8489 117 1 8617 1673
intro 8618
* 6 1239
s 8620
= 174 8621
imp 8622 89
all 8623
imp 8624 89
* 1 8621
+ 8626 17
= 1501 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8625 8632
imp 8633 89
= 1 589
refl 272
law 8636
subst 8635 272 5 8459 8637
subst 8634 5 272 8638 1673
mp 8474 8619 8639
subst 8458 272 5 8459 8640
mp 7791 1673 8641
intro 8642
mp 8372 8443 8643
intro 8644
dne 8645
intro 8646
intro 8647
gen 8648
gen 8649
mp 8140 8370 8650
intro 8651
intro 8652
mp 8162 1673 1673
intro 8654
intro 8655
mp 8164 1673 8656
intro 8657
dne 8658
mp 8162 8653 8659
intro 8660
mp 8158 1673 1673
intro 8662
intro 8663
mp 8164 1673 8664
intro 8665
dne 8666
mp 8158 8661 8667
intro 8668
mp 8165 8669 1673
mp 8369 1673 8670
intro 8671
gen 8672
mp 8167 8362 8673
intro 8674
dne 8675
mp 8143 1673 8676
intro 8677
gen 8678
mp 8119 8136 8679
intro 8680
dne 8681
mp 8117 1673 8682
intro 8683
gen 8684
mp 8030 8106 8685
intro 8686
dne 8687
intro 8688
= 25 173
imp 8690 89
all 8691
imp 8692 89
imp 191 113
imp 8693 8694
spec 129 198 8304
spec 8695 17 8696
spec 107 1 1673
mp 107 8697 8698
mp 500 8699 1673
mp 357 8689 8700
intro 8701
intro 8702
gen 8703
mp 8054 8105 8704
mp 8033 8041 8705
intro 8706
intro 8707
intro 8708
gen 8709
gen 8710
gen 8711
gen 8712
mp 741 8020 8713
intro 8714
+ 547 5
= 8716 272
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 693 8721
imp 8722 89
+ 547 17
= 8724 272
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 537 8729
imp 8730 89
= 742 8145
imp 8732 89
all 8733
imp 8734 89
* 8145 1
+ 8736 117
= 8737 589
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
= 7 8145
imp 8745 89
all 8746
imp 8747 89
+ 8736 5
= 8749 589
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 8756 1683
imp 8744 8757
* 8176 1
+ 8759 17
= 8760 596
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8180 8765
imp 8766 89
= 7 8176
imp 8768 89
all 8769
imp 8770 89
+ 8759 5
= 8772 596
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
imp 8779 109
imp 8767 8780
all 8781
= 664 767
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 663 8787
imp 8788 89
= 382 767
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 380 8794
imp 8795 89
imp 8796 109
imp 8789 8797
all 8798
all 8799
spec 683 132 1673
spec 8800 257 8801
spec 8782 5 8802
spec 8758 1 8803
+ 8150 5
= 589 8805
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 8748 8810
imp 8811 89
imp 8812 8756
* 591 1
+ 8814 5
= 8815 596
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 595 8820
imp 8821 89
imp 605 8822
all 8823
= 767 264
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 262 8829
imp 8830 89
= 396 767
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 262 8836
imp 8837 89
imp 8831 8838
all 8839
all 8840
spec 688 132 1673
spec 8841 117 8842
spec 8824 17 8843
spec 8813 5 8844
mp 546 8845 1673
mp 8731 8804 8846
spec 8813 1 8844
mp 701 8848 1673
mp 8723 8847 8849
intro 8850
intro 8851
gen 8852
gen 8853
gen 8854
gen 8855
gen 8856
mp 708 8715 8857
intro 8858
mp 262 1673 1673
intro 8860
intro 8861
mp 270 1673 8862
intro 8863
dne 8864
mp 262 1673 8865
mp 268 1673 1673
intro 8867
intro 8868
mp 270 1673 8869
intro 8870
dne 8871
spec 8726 1 1673
* 505 5
+ 8874 17
= 8875 1
= 1 272
refl 132
law 8878
subst 8877 132 264 1673 8879
= 8875 42
= 547 538
spec 66 258 1673
spec 8882 1 8883
refl 396
law 8885
subst 8881 395 263 8884 8886
subst 8876 264 132 8880 8887
mp 397 8873 8888
intro 8889
mp 8728 1673 8890
intro 8891
gen 8892
mp 267 8872 8893
intro 8894
dne 8895
mp 400 8866 8896
intro 8897
intro 8898
gen 8899
gen 8900
gen 8901
gen 8902
mp 689 8859 8903
intro 8904
imp 650 89
all 8906
+ 645 17
= 646 8908
+ 1 132
= 8910 5019
= 132 117
imp 8911 8912
= 4998 13
= 272 5
imp 8914 8915
all 8916
spec 46 117 1673
spec 8917 17 8918
spec 8913 645 8919
+ 5681 132
= 8921 1
= 589 1
* 640 1
+ 8924 117
+ 5681 117
= 8925 8926
imp 357 1683
imp 126 8928
spec 219 5 1673
spec 8929 1 8930
= 742 640
imp 8932 89
all 8933
imp 8934 89
= 639 866
imp 8936 89
all 8937
imp 8938 89
+ 1021 117
= 8940 589
+ 8924 132
= 8942 589
imp 8943 209
imp 8941 8944
imp 8939 8945
= 3509 1286
imp 8947 89
all 8948
imp 8949 89
+ 1174 132
= 8951 596
* 866 1
+ 8953 272
= 8954 596
imp 8955 209
imp 8952 8956
imp 8950 8957
all 8958
= 3569 1860
imp 8960 89
all 8961
imp 8962 89
+ 1287 272
= 8964 767
* 1286 1
+ 8966 17
= 8967 767
imp 8968 209
imp 8965 8969
imp 8963 8970
all 8971
all 8972
= 639 2314
imp 8974 89
all 8975
imp 8976 89
+ 1861 117
= 8978 800
* 1860 1
+ 8980 17
= 8981 800
imp 8982 209
imp 8979 8983
imp 8977 8984
all 8985
all 8986
all 8987
= 646 1239
= 649 1239
imp 8990 209
imp 8989 8991
imp 644 8992
all 8993
all 8994
all 8995
all 8996
spec 658 272 1673
spec 8997 132 8998
spec 8988 17 8999
spec 8973 117 9000
spec 8959 1 9001
spec 8946 5 9002
mp 8935 9003 1673
mp 650 9004 1673
mp 647 9005 1673
mp 113 8931 9006
= 3509 866
imp 9008 89
all 9009
imp 9010 89
= 8921 589
= 8925 589
imp 9013 357
imp 9012 9014
imp 9011 9015
= 3569 1286
imp 9017 89
all 9018
imp 9019 89
+ 1174 272
= 9021 596
+ 8953 132
= 9023 596
imp 9024 209
imp 9022 9025
imp 9020 9026
all 9027
= 3627 1860
imp 9029 89
all 9030
imp 9031 89
+ 1287 589
= 9033 767
imp 9034 8969
imp 9032 9035
all 9036
all 9037
spec 8988 117 8999
spec 9038 17 9039
spec 9028 5 9040
spec 9016 1 9041
mp 644 9042 1673
mp 647 9043 1673
mp 650 9044 1673
mp 209 9007 9045
subst 1623 5 1 9046 1735
subst 1634 1 5 9047 4711
refl 8908
law 9049
subst 8927 5 1 9048 9050
= 1 8940
refl 649
law 9053
subst 9052 649 272 1673 9054
subst 8923 649 8908 9051 9055
subst 8922 272 8908 9056 1673
mp 8909 8920 9057
mp 5557 1673 9058
intro 9059
gen 9060
mp 8907 1673 9061
intro 9062
dne 9063
mp 37 1673 9064
intro 9065
gen 9066
mp 667 1673 9067
intro 9068
dne 9069
intro 9070
mp 675 1673 1673
intro 9072
intro 9073
mp 677 1673 9074
intro 9075
dne 9076
mp 675 9071 9077
intro 9078
mp 380 1673 1673
intro 9080
intro 9081
mp 677 1673 9082
intro 9083
dne 9084
mp 380 9079 9085
intro 9086
mp 678 9087 1673
intro 9088
mp 668 1673 1673
intro 9090
intro 9091
mp 670 1673 9092
intro 9093
dne 9094
mp 668 9089 9095
intro 9096
mp 663 1673 1673
intro 9098
intro 9099
mp 670 1673 9100
intro 9101
dne 9102
mp 663 9097 9103
intro 9104
mp 671 9105 1673
intro 9106
intro 9107
gen 9108
gen 9109
gen 9110
gen 9111
mp 684 8905 9112
intro 9113
s 8921
+ 9115 1
= 9116 8921
imp 9117 89
all 9118
imp 9119 89
spec 186 646 1673
+ 8940 1
= 9122 8921
imp 9123 89
all 9124
imp 9125 89
= 9116 8940
imp 9127 89
all 9128
imp 9129 89
+ 6048 272
s 9131
+ 9132 1
* 866 17
+ 9134 132
= 9133 9135
imp 9136 89
all 9137
imp 9138 89
+ 9135 1
= 9140 5
imp 9141 89
all 9142
imp 9143 89
= 9133 5
imp 9145 89
all 9146
imp 9147 89
imp 9144 9148
imp 9139 9149
* 1286 132
+ 9151 589
s 9152
+ 9153 1
= 9154 17
imp 9155 89
all 9156
imp 9157 89
= 9154 5
imp 9159 89
all 9160
imp 9161 89
imp 113 9162
imp 9158 9163
all 9164
s 646
spec 130 9166 1673
spec 9165 649 9167
spec 9150 646 9168
+ 5681 640
+ 9170 1
= 9171 8940
imp 9172 89
all 9173
imp 9174 89
= 9116 9170
imp 9176 89
all 9177
imp 9178 89
+ 6048 866
= 9133 9180
imp 9181 89
all 9182
imp 9183 89
+ 9180 1
= 9185 5
imp 9186 89
all 9187
imp 9188 89
imp 9189 9148
imp 9184 9190
+ 645 638
spec 9165 9192 9167
spec 9191 649 9193
+ 5681 638
+ 9195 1
= 9196 9170
imp 9197 89
all 9198
imp 9199 89
= 9116 9195
imp 9201 89
all 9202
imp 9203 89
+ 6048 640
= 9133 9205
imp 9206 89
all 9207
imp 9208 89
+ 9205 1
= 9210 5
imp 9211 89
all 9212
imp 9213 89
imp 9214 9148
imp 9209 9215
+ 645 376
spec 9165 9217 9167
spec 9216 9192 9218
= 9166 9217
= 9115 1
imp 9221 9148
spec 115 9166 1673
spec 9222 9217 9223
= 1 9195
addS 645 117
law 9226
refl 9217
law 9228
subst 9225 9217 9166 9227 9229
mp 9220 9224 9230
mp 9204 9219 9231
+ 5681 1
= 9233 5681
imp 9234 89
all 9235
imp 9236 89
+ 6048 1
= 9238 6048
imp 9239 89
all 9240
imp 9241 89
= 3509 5
imp 9243 89
all 9244
imp 9245 89
+ 6048 5
= 9210 9247
imp 9248 89
all 9249
imp 9250 89
imp 9246 9251
imp 9242 9252
+ 9151 1
= 9254 9151
imp 9255 89
all 9256
imp 9257 89
+ 9151 17
+ 9259 1
+ 9151 5
= 9260 9261
imp 9262 89
all 9263
imp 9264 89
imp 113 9265
imp 9258 9266
all 9267
+ 7156 1
= 9269 117
imp 9270 89
all 9271
imp 9272 89
+ 7156 17
+ 9274 1
= 9275 140
imp 9276 89
all 9277
imp 9278 89
imp 113 9279
imp 9273 9280
all 9281
all 9282
spec 149 645 1673
spec 9283 645 9284
spec 9268 376 9285
spec 9253 638 9286
spec 97 645 1673
mp 9237 9287 9288
mp 644 9289 1673
mp 9200 9232 9290
mp 9179 9194 9291
+ 1021 1
= 9293 8940
imp 9294 89
all 9295
imp 9296 89
= 9171 1021
imp 9298 89
all 9299
imp 9300 89
= 9185 9134
imp 9302 89
all 9303
imp 9304 89
+ 9134 1
= 9306 5
imp 9307 89
all 9308
imp 9309 89
imp 9310 9189
imp 9305 9311
+ 9151 1286
+ 9313 1
= 9314 17
imp 9315 89
all 9316
imp 9317 89
= 9314 5
imp 9319 89
all 9320
imp 9321 89
imp 113 9322
imp 9318 9323
all 9324
spec 130 9192 1673
spec 9325 648 9326
spec 9312 649 9327
* 640 173
+ 9329 1
= 9330 1021
imp 9331 89
all 9332
imp 9333 89
= 9171 9329
imp 9335 89
all 9336
imp 9337 89
* 866 376
= 9185 9339
imp 9340 89
all 9341
imp 9342 89
+ 9339 1
= 9344 5
imp 9345 89
all 9346
imp 9347 89
imp 9348 9189
imp 9343 9349
* 638 6
spec 9325 9351 9326
spec 9350 648 9352
= 9192 9351
= 9170 1
imp 9355 9189
spec 115 9192 1673
spec 9356 9351 9357
= 1 9329
mulS 638 5
law 9360
refl 9351
law 9362
subst 9359 9351 9192 9361 9363
mp 9354 9358 9364
mp 9338 9353 9365
= 9344 1174
imp 9367 89
all 9368
imp 9369 89
imp 5877 9370
imp 6047 9371
= 3627 1286
imp 9373 89
all 9374
imp 9375 89
* 1286 17
+ 9377 1
= 9378 1287
imp 9379 89
all 9380
imp 9381 89
imp 113 9382
imp 9376 9383
all 9384
= 7055 117
imp 9386 89
all 9387
imp 9388 89
* 1860 17
+ 9390 1
= 9391 153
imp 9392 89
all 9393
imp 9394 89
imp 113 9395
imp 9389 9396
all 9397
all 9398
spec 162 638 1673
spec 9399 638 9400
spec 9385 6 9401
spec 9372 1 9402
mp 6043 9403 6081
mp 191 9404 1673
mp 9334 9366 9405
mp 9301 9328 9406
= 649 649
spec 9295 17 1673
mp 9408 9409 9054
intro 9410
mp 9297 9407 9411
mp 9175 9292 9412
mp 9130 9169 9413
= 649 646
= 8940 1
imp 9416 9144
spec 115 649 1673
spec 9417 646 9418
= 1 8921
refl 646
law 9421
subst 9420 646 272 1673 9422
subst 9416 272 646 9423 1673
mp 9415 9419 9424
mp 9126 9414 9425
mp 9120 9121 9426
intro 9427
imp 209 89
spec 636 1 1673
spec 635 5 9430
mp 9429 9431 1673
mp 191 9428 9432
intro 9433
dne 9434
intro 9435
intro 9436
intro 9437
gen 9438
gen 9439
gen 9440
gen 9441
gen 9442
gen 9443
mp 659 9114 9444
intro 9445
imp 1634 89
spec 215 1 1673
spec 214 5 9448
imp 365 357
spec 211 5 1673
spec 9450 1 9451
mp 205 9452 1673
mp 209 9449 9453
imp 1683 126
spec 115 5 1673
spec 9455 1 9456
subst 1634 1 5 1673 4711
mp 109 9457 9458
mp 113 1673 9459
intro 9460
mp 9447 9454 9461
intro 9462
gen 9463
gen 9464
mp 637 9446 9465
intro 9466
+ 5 263
= 9468 132
spec 8299 263 1673
* 5 505
+ 17 9471
= 9472 1
= 25 42
spec 15 5 1673
spec 9474 263 9475
subst 9473 264 132 8880 9476
mp 9469 9470 9477
intro 9478
mp 8301 1673 9479
intro 9480
gen 9481
mp 267 8872 9482
intro 9483
dne 9484
intro 9485
gen 9486
gen 9487
gen 9488
gen 9489
mp 634 9467 9490
intro 9491
= 7 132
imp 9493 89
all 9494
imp 9495 89
* 6 272
s 9497
* 9498 1
* 8145 17
s 9500
= 9499 9501
imp 9502 89
all 9503
imp 9504 89
imp 9496 9505
all 9506
imp 9507 89
all 9508
imp 209 445
imp 322 9510
all 9511
* 6 589
s 9513
* 9514 1
* 6755 17
s 9516
= 9515 9517
imp 9518 89
all 9519
imp 9520 89
imp 500 9521
all 9522
imp 9523 89
all 9524
imp 9525 89
imp 9512 9526
imp 437 9527
spec 519 17 1673
spec 9528 5 9529
mp 570 9530 1673
mp 577 9531 1673
+ 8150 117
= 5 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 8735 9538
imp 9539 89
imp 776 7791
imp 760 9541
all 9542
all 9543
imp 9544 89
imp 9540 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
s 8874
* 504 272
+ 9552 17
* 9551 9553
+ 272 9554
= 9555 539
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 537 9560
imp 9561 89
* 8176 117
s 9563
* 8175 596
+ 9565 132
* 9564 9566
+ 596 9567
= 9568 598
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 595 9573
imp 9574 89
imp 605 9575
imp 588 9576
all 9577
all 9578
imp 9579 89
imp 9562 9580
imp 9581 89
s 395
* 257 132
+ 9584 5
* 9583 9585
+ 132 9586
spec 9548 9587 1673
= 25 504
imp 9589 89
all 9590
imp 9591 89
imp 126 6983
spec 180 5 1673
spec 9593 257 9594
= 133 504
imp 9596 89
all 9597
imp 9598 89
imp 2248 126
imp 2615 9600
imp 113 712
imp 1319 9602
all 9603
spec 130 5 1673
spec 9604 117 9605
spec 9601 257 9606
mp 2244 9607 1673
+ 6653 1
= 9609 504
imp 9610 89
all 9611
imp 9612 89
= 133 6653
imp 9614 89
all 9615
imp 9616 89
* 51 272
= 1334 9618
imp 9619 89
all 9620
imp 9621 89
+ 9618 1
= 9623 5
imp 9624 89
all 9625
imp 9626 89
imp 9627 2248
imp 9622 9628
imp 113 7588
imp 2351 9630
all 9631
spec 130 117 1673
spec 9632 6175 9633
spec 9629 257 9634
= 117 6175
imp 2253 2248
spec 115 117 1673
spec 9637 6175 9638
= 1 6653
spec 56 117 1673
refl 6175
law 9642
subst 9640 6175 117 9641 9643
mp 9636 9639 9644
mp 9617 9635 9645
= 133 132
imp 9647 89
all 9648
imp 9649 89
= 309 376
imp 9651 89
all 9652
imp 9653 89
= 309 638
imp 9655 89
all 9656
imp 9657 89
= 9623 645
imp 9659 89
all 9660
imp 9661 89
imp 2248 9662
imp 9658 9663
= 309 640
imp 9665 89
all 9666
imp 9667 89
+ 2204 1
= 9669 1021
imp 9670 89
all 9671
imp 9672 89
imp 113 9673
imp 9668 9674
all 9675
= 9669 153
imp 9677 89
all 9678
imp 9679 89
imp 113 9680
imp 570 9681
all 9682
all 9683
spec 162 51 1673
spec 9684 173 9685
spec 9676 117 9686
spec 9664 117 9687
spec 313 17 1673
mp 9654 9688 9689
spec 97 117 1673
mp 9650 9690 9691
mp 9613 9646 9692
mp 9599 9608 9693
mp 9592 9595 9694
mp 537 1673 9695
* 1 9585
+ 9697 132
* 9698 258
+ 9699 5
= 9587 9700
spec 9557 9698 1673
s 547
* 9703 9553
+ 272 9704
* 1 9553
+ 9706 272
* 9707 505
+ 9708 17
= 9705 9709
s 8736
* 8144 589
+ 9712 5
* 9711 9713
+ 589 9714
* 1 9713
+ 9716 589
* 9717 8145
+ 9718 5
= 9715 9719
all 9720
s 8759
* 8175 17
+ 9723 5
* 9722 9724
+ 17 9725
* 1 9724
+ 9727 17
* 9728 8176
+ 9729 5
= 9726 9730
all 9731
all 9732
spec 532 257 1673
spec 9733 132 9734
spec 9721 5 9735
spec 9710 1 9736
mp 9701 9702 9737
intro 9738
mp 9559 9696 9739
intro 9740
mp 9562 1673 9741
= 8814 9567
imp 9743 89
all 9744
imp 9745 89
* 7318 1
= 9747 5
imp 9748 89
all 9749
imp 9750 89
+ 767 5
= 9752 7355
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 7354 9757
imp 9758 89
imp 9751 9759
imp 7362 9760
+ 9712 117
* 9501 9762
= 174 7364
imp 9764 89
all 9765
imp 9766 89
+ 7369 17
= 800 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9767 9773
imp 9774 89
* 7364 1
= 9776 5
imp 9777 89
all 9778
imp 9779 89
+ 800 5
= 9781 9768
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9767 9786
imp 9787 89
imp 9780 9788
imp 9775 9789
all 9790
= 174 7912
imp 9792 89
all 9793
imp 9794 89
+ 7917 17
= 1239 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9795 9801
imp 9802 89
* 7912 1
= 9804 5
imp 9805 89
all 9806
imp 9807 89
+ 1239 5
= 9809 9796
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9795 9814
imp 9815 89
imp 9808 9816
imp 9803 9817
all 9818
all 9819
= 1501 539
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 537 9825
imp 9826 89
+ 1501 5
= 9828 539
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 537 9833
imp 9834 89
imp 551 9835
imp 9827 9836
all 9837
all 9838
all 9839
spec 565 589 1673
spec 9840 272 9841
spec 9820 5 9842
spec 9791 1 9843
spec 9761 9763 9844
mp 605 9845 1673
= 8814 9564
imp 9847 89
all 9848
imp 9849 89
* 866 596
s 9851
* 9852 132
s 9853
= 9747 9854
imp 9855 89
all 9856
imp 9857 89
* 9854 5
= 9747 9859
imp 9860 89
all 9861
imp 9862 89
imp 9858 9863
= 9776 17
imp 9865 89
all 9866
imp 9867 89
= 9776 69
imp 9869 89
all 9870
imp 9871 89
imp 9868 9872
all 9873
spec 342 9498 1673
spec 9874 9501 9875
spec 9864 9762 9876
= 7 589
imp 9878 89
all 9879
imp 9880 89
* 6 596
s 9882
* 9883 1
= 9884 9854
imp 9885 89
all 9886
imp 9887 89
imp 9881 9888
spec 9889 5 1673
mp 588 9890 1673
mp 9850 9877 9891
mp 9746 9846 9892
intro 9893
intro 9894
gen 9895
gen 9896
mp 9579 9742 9897
intro 9898
mp 9582 9588 9899
intro 9900
mp 9550 1673 9901
intro 9902
gen 9903
mp 9509 9532 9904
intro 9905
dne 9906
intro 9907
intro 9908
intro 9909
gen 9910
gen 9911
gen 9912
gen 9913
mp 629 9492 9914
intro 9915
mp 537 1673 1673
intro 9917
intro 9918
mp 545 1673 9919
intro 9920
dne 9921
mp 537 1673 9922
mp 543 1673 1673
intro 9924
intro 9925
mp 545 1673 9926
intro 9927
dne 9928
+ 589 17
= 9930 9533
imp 9931 89
all 9932
imp 9933 89
= 8736 17
imp 9935 89
all 9936
+ 596 117
+ 8181 132
= 9938 9939
imp 9940 89
all 9941
imp 9942 89
* 8 8145
+ 9944 117
= 9930 9945
spec 9941 8 1673
* 18 8176
+ 9948 132
= 5019 9949
* 5 8145
+ 9951 117
= 1 596
refl 589
law 9954
subst 9953 589 9952 1673 9955
* 17 8176
+ 9957 132
+ 9958 1
= 9959 9949
* 8176 5
= 1 9961
refl 8736
law 9963
subst 9962 8736 17 1673 9964
subst 1676 17 8736 9965 5567
+ 9958 9961
= 9967 1
* 1 4075
* 5 4075
+ 273 117
+ 9970 9971
+ 5 9972
+ 4066 9973
+ 9969 9974
+ 1 9975
= 1 9949
= 9949 1
+ 9970 273
+ 5 9979
+ 4066 9980
+ 9969 9981
+ 1 9982
+ 9983 117
* 272 589
* 5 9985
* 17 9985
+ 9987 5558
+ 17 9988
+ 927 9989
+ 9986 9990
+ 5 9991
+ 9992 132
= 9993 1
+ 9982 117
+ 1 9995
+ 9991 132
+ 5 9997
= 9998 8
= 9997 1
+ 9981 117
+ 9969 10001
+ 9990 132
+ 9986 10003
+ 9986 1
= 10004 10005
= 10003 1
+ 9980 117
+ 4066 10008
+ 9989 132
+ 927 10010
+ 927 1
= 10011 10012
= 10010 1
+ 9979 117
+ 5 10015
+ 9988 132
+ 17 10017
= 10018 25
+ 9988 1
+ 5558 1
+ 9987 10021
= 10020 10022
* 589 596
* 117 10024
+ 10025 5
+ 10026 1
+ 10025 8
= 10027 10028
all 10029
spec 23 9970 1673
spec 10030 273 10031
spec 10023 117 10032
refl 10016
law 10034
subst 10019 10015 9972 10033 10035
+ 9989 1
+ 17 10020
= 10037 10038
+ 117 8
= 164 10040
all 10041
spec 23 5 1673
spec 10042 9979 10043
spec 10039 117 10044
subst 10014 10016 9973 10036 10045
refl 10009
law 10047
subst 10013 10008 9973 10046 10048
+ 9990 1
+ 927 10037
= 10050 10051
+ 3390 5
+ 10053 1
+ 3390 8
= 10054 10055
all 10056
spec 23 4066 1673
spec 10057 9980 10058
spec 10052 117 10059
subst 10007 10009 9974 10049 10060
refl 10002
law 10062
subst 10006 10001 9974 10061 10063
+ 9991 1
+ 9986 10050
= 10065 10066
* 17 10024
+ 10068 5
+ 10069 1
+ 10068 8
= 10070 10071
all 10072
spec 23 9969 1673
spec 10073 9981 10074
spec 10067 117 10075
subst 10000 10002 9975 10064 10076
refl 9996
law 10078
subst 9999 9995 9975 10077 10079
+ 9992 1
+ 5 10065
= 10081 10082
spec 23 1 1673
spec 22 9982 10084
spec 10083 117 10085
subst 9994 9996 9976 10080 10086
= 9949 8910
= 9948 1
+ 4075 272
+ 51 10090
* 13 10091
+ 5 17
+ 9985 589
+ 51 10094
* 10093 10095
= 10096 1
+ 9969 4066
+ 1 10098
+ 10099 9980
+ 9986 927
+ 5 10101
+ 10102 9989
= 10103 1
+ 10098 9980
+ 1 10105
+ 10101 9989
+ 5 10107
= 10108 8
+ 10101 1
+ 9986 10012
= 10110 10111
spec 10073 4066 10074
spec 10112 9980 10113
refl 10106
law 10115
subst 10109 10105 9982 10114 10116
+ 10102 1
+ 5 10110
= 10118 10119
spec 22 10098 10084
spec 10120 9980 10121
subst 10104 10106 9983 10117 10122
* 1 10091
* 5 10091
+ 10124 10125
* 5 10095
* 17 10095
+ 10127 10128
= 10129 1
+ 10099 10125
+ 10102 10128
= 10132 10118
= 10128 1
* 5 51
* 5 10090
+ 10135 10136
* 17 51
* 17 10094
+ 10138 10139
= 10140 1
+ 5 10136
+ 17 10139
= 10143 25
+ 9985 1
* 17 10145
+ 9987 70
= 10146 10147
* 117 8
+ 153 331
= 10149 10150
all 10151
spec 74 5 1673
spec 10152 4075 10153
spec 10148 272 10154
refl 10142
law 10156
subst 10144 10136 9979 10155 10157
+ 1 10139
= 10140 10159
refl 10137
law 10161
subst 10160 10135 5 4713 10162
subst 10141 10142 9980 10158 10163
* 17 309
+ 10138 70
= 10165 10166
spec 10152 51 10153
spec 10167 10090 10168
subst 10134 10137 9980 10164 10169
refl 10131
law 10171
subst 10133 10125 9980 10170 10172
+ 1 10128
= 10129 10174
= 10127 1
* 1 10090
+ 52 10177
* 5 10094
+ 10135 10179
= 10180 1
+ 1 10177
+ 5 10179
= 10183 8
* 5 10145
+ 9986 59
= 10185 10186
spec 74 1 1673
spec 73 4075 10188
spec 10187 272 10189
refl 10182
law 10191
subst 10184 10177 10098 10190 10192
+ 1 10179
= 10180 10194
spec 53 1 1673
refl 10178
law 10197
subst 10195 52 1 10196 10198
subst 10181 10182 10099 10193 10199
* 5 309
+ 10135 59
= 10201 10202
spec 73 51 10188
spec 10203 10090 10204
subst 10176 10178 10099 10200 10205
refl 10126
law 10207
subst 10175 10124 10099 10206 10208
subst 10130 10131 10100 10173 10209
* 10093 1
+ 59 70
= 10211 10212
spec 80 1 1673
spec 79 5 10214
spec 10213 10091 10215
subst 10097 10126 10100 10210 10216
subst 10097 10100 9983 10123 10217
* 13 8145
* 10093 8176
= 10220 10211
= 8176 1
+ 10090 51
+ 10094 51
= 10224 1
+ 51 272
+ 4075 10226
+ 9985 309
+ 51 10145
= 10228 10229
+ 10024 8
+ 10024 1
+ 5 10232
= 10231 10233
all 10234
spec 34 4075 1673
spec 10235 51 10236
spec 10230 272 10237
+ 4075 5062
+ 589 51
+ 9985 10240
= 10241 10145
+ 1 589
= 1493 10243
spec 15 272 1673
spec 10244 51 10245
refl 10239
law 10247
subst 10242 5062 10226 10246 10248
+ 10094 1
+ 9985 1493
= 10250 10251
+ 10024 5
+ 10253 1
= 10254 10231
all 10255
spec 23 4075 1673
spec 10256 272 10257
spec 10252 51 10258
subst 10225 10239 10227 10249 10259
subst 10225 10227 10091 10238 10260
s 10090
= 1 10224
+ 10090 0
s 10264
+ 10094 0
s 10266
= 10267 198
add0 10090
law 10269
refl 10265
law 10271
subst 10268 10264 10090 10270 10272
addS 10090 0
law 10274
subst 10225 10265 10262 10273 10275
refl 10223
law 10277
subst 10263 10223 10262 10276 10278
= 8176 198
= 8175 1
* 5048 272
* 10226 589
= 10283 1
+ 272 4075
spec 10244 4075 10245
+ 9618 4075
* 51 589
+ 10288 9985
+ 1 9985
= 10289 10290
spec 56 272 1673
refl 10287
law 10293
subst 10291 9618 272 10292 10294
* 10226 1
+ 55 1273
= 10296 10297
+ 51 5
* 10299 1
+ 55 59
= 10300 10301
all 10302
spec 80 51 1673
spec 10303 132 10304
spec 10298 272 10305
subst 10284 10287 10285 10295 10306
subst 10284 10285 10090 10286 10307
= 8175 4799
= 640 1
= 1 5062
= 5062 1
+ 132 0
s 10313
= 4636 198
add0 132
law 10316
refl 10314
law 10318
subst 10315 10313 132 10317 10319
addS 132 0
law 10321
subst 10312 10314 638 10320 10322
refl 5060
law 10324
subst 10311 5060 638 10323 10325
subst 10310 5060 5048 5065 10326
refl 8144
law 10328
subst 10309 638 5048 10327 10329
subst 10281 10282 10090 10308 10330
refl 8145
law 10332
subst 10280 8144 10090 10331 10333
subst 10222 10262 10223 10279 10334
subst 10222 10223 10091 10261 10335
refl 10219
law 10337
subst 10221 8145 10091 10336 10338
= 9948 8181
spec 9474 1 9475
refl 9944
law 10342
subst 10340 8 13 10341 10343
subst 10089 10219 10092 10339 10344
subst 10089 10092 9983 10218 10345
refl 9945
law 10347
subst 10088 9944 9983 10346 10348
subst 9978 9984 9976 10087 10349
subst 9977 9945 9976 10350 10348
+ 9973 10099
+ 5558 132
+ 9987 10353
+ 17 10354
+ 10355 10102
= 10356 1
+ 4066 9972
+ 9969 10358
+ 1 10359
+ 5 10360
+ 927 10354
+ 9986 10362
+ 5 10363
+ 17 10364
= 10365 1
+ 5 10359
+ 1 10367
+ 17 10363
+ 5 10369
= 10370 8
= 10369 1
+ 5 10358
+ 9969 10373
+ 17 10362
+ 9986 10375
= 10376 10005
+ 17 10012
+ 927 25
= 10378 10379
+ 5 118
= 10040 10381
all 10382
spec 34 5 1673
spec 10383 4066 10384
spec 10380 9972 10385
refl 10374
law 10387
subst 10377 10373 9974 10386 10388
+ 17 10005
+ 9986 25
= 10390 10391
spec 10383 9969 10384
spec 10392 10358 10393
subst 10372 10374 9975 10389 10394
refl 10368
law 10396
subst 10371 10367 9975 10395 10397
spec 10383 1 10384
spec 32 10359 10399
subst 10366 10368 9976 10398 10400
+ 9972 10099
+ 5 10402
+ 10354 10102
+ 17 10404
= 10405 25
= 10404 1
+ 4066 9971
+ 9969 10408
+ 1 10409
+ 9970 10410
+ 927 10353
+ 9986 10412
+ 5 10413
+ 9987 10414
= 10415 1
+ 9970 10409
+ 1 10417
+ 9987 10413
+ 5 10419
= 10420 8
= 10419 1
+ 9970 10408
+ 9969 10423
+ 9987 10412
+ 9986 10425
= 10426 10005
+ 9987 10012
+ 9987 1
+ 927 10429
= 10428 10430
+ 10025 1
+ 5 10432
= 10028 10433
all 10434
spec 34 9970 1673
spec 10435 4066 10436
spec 10431 9971 10437
refl 10424
law 10439
subst 10427 10423 10358 10438 10440
+ 9987 10005
+ 9986 10429
= 10442 10443
spec 10435 9969 10436
spec 10444 10408 10445
subst 10422 10424 10359 10441 10446
refl 10418
law 10448
subst 10421 10417 10359 10447 10449
+ 9987 8
+ 5 10429
= 10451 10452
spec 10435 1 10436
spec 10453 10409 10454
subst 10416 10418 10360 10450 10455
+ 9971 10099
+ 9970 10457
+ 10353 10102
+ 9987 10459
= 10460 10429
= 10459 1
+ 4066 117
+ 9969 10463
+ 1 10464
+ 273 10465
+ 927 132
+ 9986 10467
+ 5 10468
+ 5558 10469
= 10470 1
+ 273 10464
+ 1 10472
+ 5558 10468
+ 5 10474
= 10475 8
= 10474 1
+ 273 10463
+ 9969 10478
+ 5558 10467
+ 9986 10480
= 10481 10005
+ 5558 10012
+ 927 10021
= 10483 10484
+ 6375 8
+ 6375 1
+ 5 10487
= 10486 10488
all 10489
spec 34 273 1673
spec 10490 4066 10491
spec 10485 117 10492
refl 10479
law 10494
subst 10482 10478 10408 10493 10495
+ 5558 10005
+ 9986 10021
= 10497 10498
spec 10490 9969 10491
spec 10499 10463 10500
subst 10477 10479 10409 10496 10501
refl 10473
law 10503
subst 10476 10472 10409 10502 10504
+ 5558 8
+ 5 10021
= 10506 10507
spec 10490 1 10491
spec 10508 10464 10509
subst 10471 10473 10410 10505 10510
+ 117 10099
+ 273 10512
+ 132 10102
+ 5558 10514
= 10515 10021
= 10514 1
+ 117 10098
+ 1 10518
+ 132 10101
+ 5 10520
= 10521 8
= 10520 1
+ 117 4066
+ 9969 10524
+ 132 927
+ 9986 10526
= 10527 10005
= 133 8910
spec 15 117 1673
spec 10529 4066 10530
refl 10525
law 10532
subst 10528 10524 10463 10531 10533
+ 132 10005
+ 9986 133
= 10535 10536
+ 272 8
+ 5 1334
= 10538 10539
all 10540
spec 34 117 1673
spec 10541 9969 10542
spec 10537 4066 10543
subst 10523 10525 10464 10534 10544
refl 10519
law 10546
subst 10522 10518 10464 10545 10547
spec 10541 1 10542
spec 5055 10098 10549
subst 10517 10519 10465 10548 10550
refl 10513
law 10552
subst 10516 10512 10465 10551 10553
+ 10353 1
+ 5558 133
= 10555 10556
+ 6375 5
+ 10558 1
= 10559 10486
all 10560
spec 23 273 1673
spec 10561 117 10562
spec 10557 10099 10563
subst 10462 10513 10466 10554 10564
subst 10462 10466 10410 10511 10565
refl 10458
law 10567
subst 10461 10457 10410 10566 10568
+ 10354 1
+ 9987 10555
= 10570 10571
spec 10030 9971 10031
spec 10572 10099 10573
subst 10407 10458 10411 10569 10574
subst 10407 10411 10360 10456 10575
refl 10403
law 10577
subst 10406 10402 10360 10576 10578
+ 10355 1
+ 17 10570
= 10580 10581
spec 10042 9972 10043
spec 10582 10099 10583
subst 10357 10403 10361 10579 10584
subst 10357 10361 9976 10401 10585
+ 9973 8736
+ 10355 9961
= 10588 10580
= 9961 1
* 10091 1
* 10095 5
= 10592 1
* 10090 1
+ 55 10594
* 10094 5
+ 238 10596
= 10597 1
+ 1 10594
+ 5 10596
= 10600 8
= 10596 1
+ 4125 1273
* 9985 5
+ 10604 6298
= 10605 1
+ 9969 1273
+ 9986 6298
= 10608 10005
= 1544 4799
spec 66 272 1673
spec 10610 1 10611
refl 10607
law 10613
subst 10609 1273 4066 10612 10614
+ 1 6298
= 10605 10616
= 10604 1
* 132 4066
* 272 927
= 10620 1
* 2819 272
* 273 1
* 5 1273
= 10623 10624
spec 85 132 4929
spec 10625 272 10626
* 1418 272
* 4106 589
= 10629 4799
spec 4067 1 4068
refl 10628
law 10632
subst 10630 1418 2819 10631 10633
= 1 10629
spec 6302 1 6303
spec 4109 272 10636
subst 10635 10628 10619 10637 10633
subst 10621 10628 10622 10634 10638
subst 10621 10622 9969 10627 10639
* 272 6298
= 10641 1273
refl 4126
law 10643
subst 10642 1273 4066 10612 10644
* 9985 1
* 272 1544
= 10646 10647
spec 6302 272 6303
spec 10648 1 10649
subst 10618 4126 10619 10645 10650
subst 10618 10619 9969 10640 10651
refl 10603
law 10653
subst 10617 4125 9969 10652 10654
subst 10606 10607 10098 10615 10655
* 10094 1
+ 10646 1544
= 10657 10658
* 10253 1
* 10024 1
+ 10661 59
= 10660 10662
all 10663
spec 80 4075 1673
spec 10664 272 10665
spec 10659 1 10666
subst 10602 10603 10098 10656 10667
refl 10599
law 10669
subst 10601 10594 10098 10668 10670
+ 1 10596
= 10597 10672
spec 56 1 1673
refl 10595
law 10675
subst 10673 55 1 10674 10676
subst 10598 10599 10099 10671 10677
* 10095 1
+ 55 10657
= 10679 10680
spec 10303 10090 10304
spec 10681 1 10682
subst 10593 10595 10099 10678 10683
= 9961 64
subst 10685 8145 10091 10336 9964
subst 10590 10591 10099 10684 10686
refl 10587
law 10688
subst 10589 8736 10099 10687 10689
+ 1 9961
= 9967 10691
= 9958 1
= 9958 8910
= 9957 1
= 9957 70
refl 9951
law 10697
subst 10696 8145 10091 10336 10698
subst 10695 10125 9980 10170 10699
refl 9952
law 10701
subst 10694 9951 9980 10700 10702
subst 10693 10008 9973 10046 10703
+ 9952 8736
refl 10705
law 10706
subst 10692 9952 9973 10704 10707
subst 9968 10587 10352 10690 10708
subst 9968 10352 9976 10586 10709
subst 9968 9976 9945 10351 10710
subst 9960 8736 17 9966 10711
subst 9950 9952 589 9956 10712
mp 9946 9947 10713
intro 10714
mp 9943 1673 10715
intro 10716
gen 10717
mp 9937 1673 10718
intro 10719
dne 10720
mp 9934 1673 10721
intro 10722
gen 10723
mp 542 9929 10724
intro 10725
dne 10726
mp 556 9923 10727
intro 10728
intro 10729
intro 10730
gen 10731
gen 10732
gen 10733
gen 10734
gen 10735
mp 566 9916 10736
intro 10737
+ 4060 17
* 743 10739
+ 117 10740
= 10741 1
* 1 4083
* 1 3396
* 117 117
* 17 10745
* 1 10746
+ 17 3396
+ 5 10748
+ 10747 10749
+ 10744 10750
+ 10743 10751
+ 64 10752
* 5 10739
+ 10754 117
* 10755 638
+ 10756 17
= 1 10757
= 10757 1
+ 10747 10748
+ 10744 10760
+ 10743 10761
+ 64 10762
+ 10763 5
* 5 4062
* 132 132
* 117 10766
* 5 10767
+ 117 4071
+ 10768 10769
+ 4072 10770
+ 10765 10771
+ 3163 10772
+ 10773 17
= 10774 1
+ 10762 5
+ 64 10776
+ 10772 17
+ 3163 10778
+ 3163 1
= 10779 10780
= 10778 1
+ 10761 5
+ 10743 10783
+ 10771 17
+ 10765 10785
+ 10765 1
= 10786 10787
= 10785 1
+ 10760 5
+ 10744 10790
+ 10770 17
+ 4072 10792
+ 4072 1
= 10793 10794
= 10792 1
+ 10748 5
+ 10747 10797
+ 10769 17
+ 10768 10799
+ 10768 1
= 10800 10801
= 10799 1
+ 5 3396
+ 17 10804
+ 117 25
+ 17 118
= 10806 10807
spec 5056 5 5057
spec 10808 3396 10809
+ 3396 5
+ 17 10811
+ 4071 17
+ 117 10813
= 10814 118
+ 4071 1
+ 1 4071
= 10816 10817
spec 15 3396 1673
spec 10818 5 10819
refl 10812
law 10821
subst 10815 10811 10804 10820 10822
+ 10769 1
+ 117 10816
= 10824 10825
spec 5075 3396 5076
spec 10826 5 10827
subst 10803 10812 10805 10823 10828
subst 10803 10805 10749 10810 10829
refl 10798
law 10831
subst 10802 10797 10749 10830 10832
+ 10770 1
+ 10768 10824
= 10834 10835
* 272 272
* 132 10837
* 17 10838
+ 10839 5
+ 10840 1
+ 10839 8
= 10841 10842
all 10843
spec 23 10747 1673
spec 10844 10748 10845
spec 10836 5 10846
subst 10796 10798 10750 10833 10847
refl 10791
law 10849
subst 10795 10790 10750 10848 10850
+ 10771 1
+ 4072 10834
= 10852 10853
* 17 4075
+ 10855 5
+ 10856 1
+ 10855 8
= 10857 10858
all 10859
spec 23 10744 1673
spec 10860 10760 10861
spec 10854 5 10862
subst 10789 10791 10751 10851 10863
refl 10784
law 10865
subst 10788 10783 10751 10864 10866
+ 10772 1
+ 10765 10852
= 10868 10869
* 17 874
+ 10871 5
+ 10872 1
+ 10871 8
= 10873 10874
all 10875
spec 23 10743 1673
spec 10876 10761 10877
spec 10870 5 10878
subst 10782 10784 10752 10867 10879
refl 10777
law 10881
subst 10781 10776 10752 10880 10882
+ 10773 1
+ 3163 10868
= 10884 10885
+ 10811 1
+ 3396 8
= 10887 10888
all 10889
spec 23 64 1673
spec 10890 10762 10891
spec 10886 5 10892
subst 10775 10777 10753 10883 10893
= 10757 42
= 10756 1
+ 10744 17
+ 64 10897
* 10898 4992
+ 4072 117
+ 3163 10900
* 10901 5048
= 10902 1
+ 64 10743
+ 10904 10761
+ 3163 10765
+ 10906 1
+ 3163 10787
= 10907 10908
spec 10890 10743 10891
spec 10909 10761 10910
* 64 4992
* 10897 4992
+ 10912 10913
* 3163 5048
* 10900 5048
+ 10915 10916
= 10917 1
+ 10904 10913
+ 10906 10916
= 10920 10907
= 10916 1
+ 10744 10747
+ 10923 10748
+ 4072 10768
+ 10925 1
+ 4072 10801
= 10926 10927
spec 10860 10747 10861
spec 10928 10748 10929
* 10744 4992
* 17 4992
+ 10931 10932
* 4072 5048
* 117 5048
+ 10934 10935
= 10936 1
+ 10923 10932
+ 10925 10935
= 10939 10926
= 10935 1
+ 10138 3396
* 117 51
+ 10943 4071
= 10944 10817
spec 53 17 1673
refl 10942
law 10947
subst 10945 10138 17 10946 10948
* 117 309
+ 10943 331
= 10950 10951
* 132 8
+ 3411 1418
= 10953 10954
all 10955
spec 74 17 1673
spec 10956 51 10957
spec 10952 117 10958
subst 10941 10942 10748 10949 10959
refl 10938
law 10961
subst 10940 10932 10748 10960 10962
+ 1 10935
= 10936 10964
= 10934 1
* 10744 51
* 10744 117
+ 10967 10968
* 4072 51
* 4072 132
+ 10970 10971
= 10972 1
+ 10744 10968
+ 4072 10971
= 10975 10794
= 10971 1
* 3396 117
* 1 10978
* 4071 132
* 5 10980
= 10981 59
* 4071 1
* 117 1418
= 10983 10984
all 4940
spec 86 17 1673
spec 10986 117 10987
spec 10985 117 10988
refl 10979
law 10990
subst 10982 10978 10746 10989 10991
* 4072 1
* 5 10983
= 10993 10994
spec 85 3396 4929
spec 10995 117 10996
subst 10977 10979 10747 10992 10997
refl 10974
law 10999
subst 10976 10968 10747 10998 11000
+ 1 10971
= 10972 11002
spec 53 10744 1673
refl 10969
law 11005
subst 11003 10967 10744 11004 11006
subst 10973 10974 10923 11001 11007
* 4072 309
+ 10970 10993
= 11009 11010
* 10855 8
* 10855 5
* 10855 1
+ 11013 11014
= 11012 11015
all 11016
spec 74 10744 1673
spec 11017 51 11018
spec 11011 117 11019
subst 10966 10969 10923 11008 11020
refl 10933
law 11022
subst 10965 10931 10923 11021 11023
subst 10937 10938 10924 10963 11024
* 10900 1
+ 10993 331
= 11026 11027
* 10856 1
+ 11014 59
= 11029 11030
all 11031
spec 80 10744 1673
spec 11032 17 11033
spec 11028 4992 11034
subst 10922 10933 10924 11025 11035
subst 10922 10924 10761 10930 11036
refl 10919
law 11038
subst 10921 10913 10761 11037 11039
+ 1 10916
= 10917 11041
= 10915 1
* 64 51
* 64 117
+ 11044 11045
* 3163 51
* 3163 132
+ 11047 11048
= 11049 1
+ 64 11045
+ 3163 11048
= 11052 10780
* 3163 1
* 5 70
= 11054 11055
spec 85 5 4929
spec 11056 117 11057
refl 11051
law 11059
subst 11053 11045 10743 11058 11060
+ 1 11048
= 11049 11062
spec 53 64 1673
refl 11046
law 11065
subst 11063 11044 64 11064 11066
subst 11050 11051 10904 11061 11067
* 3163 309
+ 11047 11054
= 11069 11070
* 3396 8
* 3396 5
* 3396 1
+ 11073 11074
= 11072 11075
all 11076
spec 74 64 1673
spec 11077 51 11078
spec 11071 117 11079
subst 11043 11046 10904 11068 11080
refl 10914
law 11082
subst 11042 10912 10904 11081 11083
subst 10918 10919 10905 11040 11084
* 10901 1
+ 11054 11026
= 11086 11087
* 10811 1
+ 11074 59
= 11089 11090
all 11091
spec 80 64 1673
spec 11092 10897 11093
spec 11088 4992 11094
subst 10903 10914 10905 11085 11095
subst 10903 10905 10763 10911 11096
* 10898 376
* 10901 638
= 11099 11086
= 638 1
spec 10529 51 10530
= 1 5060
= 5060 1
= 10314 198
add0 117
law 11106
refl 5027
law 11108
subst 11105 4746 117 11107 11109
addS 117 0
law 11111
subst 11104 5027 376 11110 11112
refl 5023
law 11114
subst 11103 5023 376 11113 11115
subst 11101 5023 4992 11102 11116
refl 11098
law 11118
subst 11100 376 4992 11117 11119
* 1 638
= 10756 11121
= 10755 1
+ 64 10744
+ 11124 17
+ 3163 4072
+ 11126 1
+ 3163 10794
= 11127 11128
spec 10890 10744 10891
spec 11129 17 11130
= 10755 5019
= 10754 1
* 1 10804
* 5 25
+ 3163 59
= 11135 11136
spec 73 5 10188
spec 11137 3396 11138
= 10754 59
= 10739 1
= 10739 42
spec 4097 17 4098
refl 522
law 11144
subst 11142 426 3396 11143 11145
subst 11141 10811 10804 10820 11146
refl 525
law 11148
subst 11140 522 10804 11147 11149
subst 11133 11134 11124 11139 11150
refl 526
law 11152
subst 11132 525 11124 11151 11153
subst 11123 11125 10898 11131 11154
refl 527
law 11156
subst 11122 526 10898 11155 11157
subst 10896 11098 10899 11120 11158
subst 10896 10899 10763 11097 11159
refl 528
law 11161
subst 10895 527 10763 11160 11162
subst 10759 10764 10753 10894 11163
subst 10758 528 10753 11164 11162
+ 10747 10804
+ 10744 11166
+ 10743 11167
+ 64 11168
+ 17 11169
+ 17 4071
+ 10768 11171
+ 4072 11172
+ 10765 11173
+ 3163 11174
+ 117 11175
= 11176 1
+ 17 11168
+ 64 11178
+ 117 11174
+ 3163 11180
= 11181 10780
= 11180 1
+ 17 11167
+ 10743 11184
+ 117 11173
+ 10765 11186
= 11187 10787
= 11186 1
+ 17 11166
+ 10744 11190
+ 117 11172
+ 4072 11192
= 11193 10794
= 11192 1
+ 10747 10805
+ 117 11171
+ 10768 11197
= 11198 10801
refl 11196
law 11200
subst 11199 10805 10749 10810 11201
+ 117 10801
+ 10768 118
= 11203 11204
spec 5056 10747 5057
spec 11205 10804 11206
subst 11195 11196 10750 11202 11207
refl 11191
law 11209
subst 11194 11190 10750 11208 11210
+ 117 10794
+ 4072 118
= 11212 11213
spec 5056 10744 5057
spec 11214 11166 11215
subst 11189 11191 10751 11211 11216
refl 11185
law 11218
subst 11188 11184 10751 11217 11219
+ 117 10787
+ 10765 118
= 11221 11222
spec 5056 10743 5057
spec 11223 11167 11224
subst 11183 11185 10752 11220 11225
refl 11179
law 11227
subst 11182 11178 10752 11226 11228
+ 117 10780
+ 3163 118
= 11230 11231
spec 5056 64 5057
spec 11232 11168 11233
subst 11177 11179 10753 11229 11234
= 10741 118
= 10740 1
+ 1 1048
+ 51 11238
* 11239 10804
+ 5 4078
+ 51 11241
* 11242 11171
= 11243 1
+ 10743 10923
+ 64 11245
+ 10804 11246
+ 10765 10925
+ 3163 11248
+ 11171 11249
= 11250 1
+ 10747 3396
+ 10744 11252
+ 10743 11253
+ 64 11254
+ 5 11255
+ 10768 4071
+ 4072 11257
+ 10765 11258
+ 3163 11259
+ 17 11260
= 11261 1
+ 5 11254
+ 64 11263
+ 17 11259
+ 3163 11265
= 11266 10780
= 11265 1
+ 5 11253
+ 10743 11269
+ 17 11258
+ 10765 11271
= 11272 10787
= 11271 1
+ 5 11252
+ 10744 11275
+ 17 11257
+ 4072 11277
= 11278 10794
+ 17 10801
+ 10768 25
= 11280 11281
spec 10383 10747 10384
spec 11282 3396 11283
refl 11276
law 11285
subst 11279 11275 11166 11284 11286
+ 17 10794
+ 4072 25
= 11288 11289
spec 10383 10744 10384
spec 11290 11252 11291
subst 11274 11276 11167 11287 11292
refl 11270
law 11294
subst 11273 11269 11167 11293 11295
+ 17 10787
+ 10765 25
= 11297 11298
spec 10383 10743 10384
spec 11299 11253 11300
subst 11268 11270 11168 11296 11301
refl 11264
law 11303
subst 11267 11263 11168 11302 11304
+ 17 10780
+ 3163 25
= 11306 11307
spec 10383 64 10384
spec 11308 11254 11309
subst 11262 11264 11169 11305 11310
+ 3396 11246
+ 5 11312
+ 4071 11249
+ 17 11314
= 11315 25
= 11314 1
+ 3396 11245
+ 64 11318
+ 4071 11248
+ 3163 11320
= 11321 10780
= 11320 1
+ 3396 10923
+ 10743 11324
+ 4071 10925
+ 10765 11326
= 11327 10787
= 11326 1
+ 3396 10747
+ 10744 11330
+ 4071 10768
+ 4072 11332
= 11333 10794
spec 10818 10747 10819
refl 11331
law 11336
subst 11334 11330 11252 11335 11337
+ 4071 10794
+ 4072 10816
= 11339 11340
+ 4075 8
+ 4075 1
+ 5 11343
= 11342 11344
all 11345
spec 34 3396 1673
spec 11346 10744 11347
spec 11341 10747 11348
subst 11329 11331 11253 11338 11349
refl 11325
law 11351
subst 11328 11324 11253 11350 11352
+ 4071 10787
+ 10765 10816
= 11354 11355
spec 11346 10743 11347
spec 11356 10923 11357
subst 11323 11325 11254 11353 11358
refl 11319
law 11360
subst 11322 11318 11254 11359 11361
+ 4071 10780
+ 3163 10816
= 11363 11364
spec 11346 64 11347
spec 11365 11245 11366
subst 11317 11319 11255 11362 11367
refl 11313
law 11369
subst 11316 11312 11255 11368 11370
+ 11171 1
+ 17 10816
= 11372 11373
spec 10042 3396 10043
spec 11374 11246 11375
subst 11251 11313 11256 11371 11376
subst 11251 11256 11169 11311 11377
* 51 10804
* 11238 10804
+ 11379 11380
* 51 11171
* 11241 11171
+ 11382 11383
= 11384 1
+ 10804 11380
+ 11171 11383
= 11387 11372
= 11383 1
+ 10743 10747
+ 11124 11390
+ 10765 10768
+ 11126 11392
= 11393 1
+ 10744 11390
+ 64 11395
+ 4072 11392
+ 3163 11397
= 11398 10780
+ 4072 10787
+ 10765 10794
= 11400 11401
+ 10855 1
+ 5 11403
= 10858 11404
all 11405
spec 34 10744 1673
spec 11406 10743 11407
spec 11402 10747 11408
refl 11396
law 11410
subst 11399 11395 11245 11409 11411
spec 11129 11390 11130
subst 11394 11396 11246 11412 11413
* 1048 10804
+ 11134 11415
* 5 11171
* 4078 11171
+ 11417 11418
= 11419 1
+ 11124 11415
+ 11126 11418
= 11422 11127
= 11418 1
* 1048 5
* 1048 3396
+ 11425 11426
* 4078 17
* 4078 4071
+ 11428 11429
= 11430 1
+ 10743 11426
+ 10765 11429
= 11433 10787
= 11429 1
* 117 3396
* 1 11436
* 132 4071
* 5 11438
= 11439 59
= 11438 1
* 426 117
* 4060 132
= 11443 2819
refl 11442
law 11445
subst 11444 426 3396 11143 11446
= 1 11443
* 4060 1
* 132 331
= 11449 11450
spec 4110 17 4111
spec 11451 117 11452
subst 11448 11442 11436 11453 11446
subst 11441 11442 10978 11447 11454
subst 11441 10978 10746 10989 11455
refl 11437
law 11457
subst 11440 11436 10746 11456 11458
spec 4928 3396 4930
subst 11435 11437 10747 11459 11460
refl 11432
law 11462
subst 11434 11426 10747 11461 11463
+ 1 11429
= 11430 11465
= 11428 1
* 1 153
* 5 151
= 11469 59
refl 11468
law 11471
subst 11470 153 4083 4099 11472
spec 4928 5 4930
subst 11467 11468 10743 11473 11474
refl 11427
law 11476
subst 11466 11425 10743 11475 11477
subst 11431 11432 11390 11464 11478
* 4078 25
+ 11428 4926
= 11480 11481
* 4080 8
* 4080 5
* 4080 1
+ 11484 11485
= 11483 11486
all 11487
spec 74 1048 1673
spec 11488 5 11489
spec 11482 3396 11490
subst 11424 11427 11390 11479 11491
refl 11421
law 11493
subst 11423 11415 11390 11492 11494
+ 1 11418
= 11419 11496
refl 11416
law 11498
subst 11497 11134 11124 11139 11499
subst 11420 11421 11391 11495 11500
* 11241 1
+ 59 4926
= 11502 11503
spec 79 1048 10214
spec 11504 10804 11505
subst 11389 11416 11391 11501 11506
subst 11389 11391 11246 11414 11507
refl 11386
law 11509
subst 11388 11380 11246 11508 11510
+ 1 11383
= 11384 11512
= 11382 1
* 51 3396
+ 238 11515
* 51 4071
+ 2204 11517
= 11518 1
+ 5 11515
+ 17 11517
= 11521 25
spec 56 3396 1673
refl 11520
law 11524
subst 11522 11515 3396 11523 11525
+ 1 11517
= 11518 11527
spec 56 5 1673
refl 11516
law 11530
subst 11528 238 5 11529 11531
subst 11519 11520 10804 11526 11532
* 51 25
+ 2204 55
= 11534 11535
* 51 8
+ 238 55
= 11537 11538
all 11539
spec 74 51 1673
spec 11540 5 11541
spec 11536 3396 11542
subst 11514 11516 10804 11533 11543
refl 11381
law 11545
subst 11513 11379 10804 11544 11546
subst 11385 11386 11247 11511 11547
* 11242 1
+ 55 11502
= 11549 11550
spec 10303 11238 10304
spec 11551 10804 11552
subst 11244 11381 11247 11548 11553
subst 11244 11247 11169 11378 11554
* 11239 522
* 11242 10739
= 11557 11549
refl 11556
law 11559
subst 11558 522 10804 11147 11560
* 1 10739
= 10740 11562
= 743 1
+ 11238 51
+ 11241 51
= 11566 1
+ 51 1048
+ 1 11568
+ 5 309
+ 51 8
= 11570 11571
spec 34 1 1673
spec 33 51 11573
spec 11572 1048 11574
+ 1048 51
+ 1 11576
+ 4078 51
+ 5 11578
= 11579 8
+ 4078 1
+ 1 4078
= 11581 11582
spec 15 1048 1673
spec 11583 51 11584
refl 11577
law 11586
subst 11580 11576 11568 11585 11587
+ 11241 1
+ 5 11581
= 11589 11590
spec 22 1048 10084
spec 11591 51 11592
subst 11567 11577 11569 11588 11593
subst 11567 11569 11239 11575 11594
s 11238
= 1 11566
+ 11238 0
s 11598
+ 11241 0
s 11600
= 11601 198
add0 11238
law 11603
refl 11599
law 11605
subst 11602 11598 11238 11604 11606
addS 11238 0
law 11608
subst 11567 11599 11596 11607 11609
refl 11565
law 11611
subst 11597 11565 11596 11610 11612
= 743 198
= 645 1
* 4992 1
* 5048 5
= 11617 1
+ 55 331
+ 238 3411
= 11620 1
+ 1 331
+ 5 3411
= 11623 8
refl 11622
law 11625
subst 11624 331 1048 4933 11626
+ 1 3411
= 11620 11628
refl 11619
law 11630
subst 11629 55 1 10674 11631
subst 11621 11622 11238 11627 11632
* 5048 1
+ 55 1418
= 11634 11635
spec 10303 117 10304
spec 11636 1 11637
subst 11618 11619 11238 11633 11638
= 645 64
refl 381
law 11641
subst 11640 376 4992 11117 11642
subst 11615 11616 11238 11639 11643
refl 521
law 11645
subst 11614 381 11238 11644 11646
subst 11564 11596 11565 11613 11647
subst 11564 11565 11239 11595 11648
refl 523
law 11650
subst 11563 521 11239 11649 11651
subst 11237 11556 11240 11561 11652
subst 11237 11240 11169 11555 11653
refl 524
law 11655
subst 11236 523 11169 11654 11656
subst 10742 11170 10753 11235 11657
subst 10742 10753 528 11165 11658
gen 11659
gen 11660
gen 11661
gen 11662
mp 533 10738 11663
intro 11664
imp 500 9505
all 11666
imp 11667 89
all 11668
imp 11669 89
imp 209 11670
all 11671
spec 11671 1 1673
spec 97 1 1673
mp 97 11673 11674
intro 11675
imp 380 9505
all 11677
imp 11678 89
all 11679
imp 11680 89
imp 456 11681
imp 11671 11682
all 11683
= 7 0
imp 11685 89
all 11686
imp 11687 89
imp 11688 511
all 11689
imp 11690 89
all 11691
imp 11692 89
imp 102 11693
ind 11671
* 6 117
s 11696
* 11697 1
* 258 0
s 11699
= 11698 11700
imp 11701 89
all 11702
imp 11703 89
imp 11688 11704
all 11705
spec 11691 0 1673
spec 186 1 1673
imp 102 191
imp 256 11709
= 742 17
imp 11711 89
all 11712
imp 11713 89
imp 113 5877
imp 11714 11715
all 11716
spec 130 198 1673
spec 11717 0 11718
spec 11710 1 11719
mp 11688 11720 1673
spec 102 1 1673
mp 102 11721 11722
mp 185 11708 11723
intro 11724
dne 11725
intro 11726
gen 11727
mp 11706 11707 11728
intro 11729
intro 11730
mp 11694 11695 11731
spec 8695 5 8696
mp 107 11733 8698
mp 456 11734 1673
mp 209 1673 11735
= 7 638
imp 11737 89
all 11738
imp 11739 89
* 8176 17
s 11741
= 9515 11742
imp 11743 89
all 11744
imp 11745 89
imp 11740 11746
all 11747
imp 11748 89
all 11749
imp 11750 89
* 461 5
= 11752 9711
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
= 118 117
imp 11759 89
all 11760
imp 11761 89
* 591 5
= 11763 9722
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 9496 11770
imp 9650 11771
imp 8174 11772
imp 8171 11773
imp 7729 2289
imp 322 11775
all 11776
* 762 5
s 9747
= 11778 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 456 11786
imp 8301 11787
imp 11777 11788
imp 8220 11789
all 11790
= 309 596
imp 11792 89
all 11793
imp 11794 89
imp 441 2345
imp 322 11796
all 11797
* 795 5
* 7438 1
s 11800
= 11799 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 456 11808
imp 452 11809
imp 11798 11810
imp 11795 11811
all 11812
all 11813
spec 477 117 1673
spec 11814 17 11815
spec 11791 17 11816
spec 11774 5 11817
mp 437 11818 1673
mp 448 11819 1673
spec 97 17 1673
mp 11762 11820 11821
mp 817 11822 1673
= 7 640
imp 11824 89
all 11825
imp 11826 89
* 9852 17
s 11828
= 9884 11829
imp 11830 89
all 11831
imp 11832 89
imp 11827 11833
all 11834
imp 11835 89
all 11836
imp 11837 89
= 7 866
imp 11839 89
all 11840
imp 11841 89
* 8445 1
* 8476 17
s 11844
= 11843 11845
imp 11846 89
all 11847
imp 11848 89
imp 11842 11849
all 11850
imp 11851 89
all 11852
imp 11853 89
* 132 11829
+ 11855 17
* 9852 11856
s 11857
= 9884 11858
imp 11859 89
all 11860
imp 11861 89
imp 11827 11862
all 11863
* 17 9711
+ 11865 1
spec 11852 11866 1673
* 795 1
= 11868 5
imp 11869 89
all 11870
imp 11871 89
s 9961
* 9564 11873
* 117 11873
+ 11875 5
* 8176 11876
s 11877
= 1 11858
* 9852 1
s 11880
* 132 11881
+ 11882 1
* 9852 11883
s 11884
* 9854 11881
= 11885 11886
* 8476 1
s 11888
* 5 11889
+ 11890 1
* 8476 11891
s 11892
* 8476 5
s 11894
* 11895 11889
= 11893 11896
all 11897
spec 488 8176 1673
spec 11898 117 11899
spec 11887 5 11900
refl 11878
law 11902
subst 11879 11878 11874 11901 11903
= 1 132
imp 11905 89
* 9854 11829
= 9884 11907
imp 11908 89
all 11909
imp 11910 89
* 8476 272
s 11912
= 11868 11913
imp 11914 89
all 11915
imp 11916 89
* 11913 5
= 11868 11918
imp 11919 89
all 11920
imp 11921 89
imp 11917 11922
= 9804 17
imp 11924 89
all 11925
imp 11926 89
= 9804 69
imp 11928 89
all 11929
imp 11930 89
imp 11927 11931
all 11932
* 198 589
s 11934
spec 342 11935 1673
spec 11933 9564 11936
spec 11923 11873 11937
= 7 272
imp 11939 89
all 11940
imp 11941 89
= 11843 11913
imp 11943 89
all 11944
imp 11945 89
imp 9881 11946
spec 11947 1 1673
spec 214 132 9448
spec 345 1 1673
spec 344 132 11950
mp 11827 11951 1673
mp 2252 11949 11952
mp 11906 11953 1673
mp 11942 11948 11954
mp 9888 11938 11955
mp 11911 1673 11956
intro 11957
* 8476 117
s 11959
* 11913 11960
= 11843 11961
imp 11962 89
all 11963
imp 11964 89
subst 1634 1 132 1673 4711
* 866 767
s 11967
* 11968 1
= 11969 5
imp 11970 89
all 11971
imp 11972 89
* 11873 9564
= 1 11907
* 9854 1
* 1 9854
= 11976 11977
spec 66 9564 1673
spec 11978 11873 11979
refl 11874
law 11981
subst 11975 11874 11974 11980 11982
* 7408 1
= 11984 11829
imp 11985 89
all 11986
imp 11987 89
= 11969 11960
imp 11989 89
all 11990
imp 11991 89
* 11960 5
= 11969 11993
imp 11994 89
all 11995
imp 11996 89
imp 11992 11997
* 1286 800
s 11999
* 12000 1
= 12001 17
imp 12002 89
all 12003
imp 12004 89
= 12001 69
imp 12006 89
all 12007
imp 12008 89
imp 12005 12009
all 12010
spec 342 7379 1673
spec 12011 11873 12012
spec 11998 9564 12013
* 7379 17
= 12015 11873
spec 11986 17 1673
mp 12016 12017 1673
intro 12018
mp 11988 12014 12019
subst 11973 11974 11874 11983 12020
subst 11965 132 1 11966 12021
mp 11911 1673 12022
intro 12023
mp 11906 11958 12024
intro 12025
dne 12026
subst 11872 11874 11878 11904 12027
intro 12028
gen 12029
mp 11864 11867 12030
intro 12031
mp 11854 1673 12032
intro 12033
gen 12034
mp 11755 1673 12035
intro 12036
dne 12037
mp 11838 1673 12038
intro 12039
gen 12040
mp 11758 11823 12041
intro 12042
dne 12043
mp 11751 1673 12044
intro 12045
gen 12046
mp 11669 11736 12047
intro 12048
dne 12049
intro 12050
intro 12051
gen 12052
mp 11684 11732 12053
mp 11672 11676 12054
intro 12055
intro 12056
gen 12057
gen 12058
mp 520 11665 12059
intro 12060
s 153
* 17 12062
+ 12063 5
* 117 12064
s 12065
= 12066 1
* 17 17
* 5 12068
* 1 12069
+ 1369 3163
+ 12070 12071
+ 51 12072
s 426
* 12074 12062
= 1 12075
= 12075 1
+ 51 3163
+ 51 1369
* 12078 12079
+ 51 3396
+ 51 4083
* 12081 12082
= 12083 1
+ 12070 3163
+ 12079 12085
* 5 10746
+ 12087 3396
+ 12082 12088
= 12089 1
+ 1369 12085
+ 51 12091
+ 4083 12088
+ 51 12093
= 12094 309
+ 12087 1
+ 4083 12096
+ 4083 1
+ 12087 12098
= 12097 12099
+ 4062 8
+ 4062 1
+ 5 12102
= 12101 12103
all 12104
spec 34 1369 1673
spec 12105 12070 12106
spec 12100 3163 12107
refl 12092
law 12109
subst 12095 12091 12072 12108 12110
+ 12082 1
+ 51 12098
= 12112 12113
+ 10299 1
= 12115 11571
all 12116
spec 23 51 1673
spec 12117 1369 12118
spec 12114 12085 12119
subst 12090 12092 12073 12111 12120
* 51 12079
* 3163 12079
+ 12122 12123
* 51 12082
* 3396 12082
+ 12125 12126
= 12127 1
+ 12079 12123
+ 12082 12126
= 12130 12112
= 12126 1
+ 3163 12070
+ 3396 1
+ 1 3396
= 12134 12135
spec 15 3163 1673
spec 12136 12070 12137
* 3163 1369
+ 11047 12139
* 3396 51
* 3396 4083
+ 12141 12142
= 12143 1
+ 3163 12139
+ 3396 12142
= 12146 12134
= 12142 1
* 1 12068
* 5 12149
* 5 10745
* 17 12151
= 12152 1
* 64 12068
spec 11056 12068 11057
* 59 12068
* 69 10745
* 1 10745
= 12157 12158
= 70 1369
spec 66 5 1673
spec 12160 1 12161
refl 12156
law 12163
subst 12159 59 64 12162 12164
= 1 12157
spec 4091 1 4092
spec 84 12068 12167
subst 12166 12156 12150 12168 12164
subst 12153 12156 12154 12165 12169
subst 12153 12154 12070 12155 12170
* 17 1369
* 5 12172
* 117 4083
* 17 12174
= 12175 70
= 12174 1
* 1369 17
* 4083 1
* 5 331
= 12179 12180
spec 85 17 4929
spec 12181 17 12182
* 70 17
* 153 117
= 12185 1048
= 331 1048
spec 66 17 1673
spec 12187 1 12188
refl 12184
law 12190
subst 12186 70 1369 12189 12191
= 1 12185
spec 10986 1 10987
spec 4090 17 12194
subst 12193 12184 12172 12195 12191
subst 12177 12184 12178 12192 12196
subst 12177 12178 12149 12183 12197
refl 12173
law 12199
subst 12176 12172 12149 12198 12200
* 17 331
= 11074 12202
spec 4091 17 4092
spec 12203 1369 12204
subst 12148 12173 12150 12201 12205
subst 12148 12150 12070 12171 12206
refl 12145
law 12208
subst 12147 12139 12070 12207 12209
+ 1 12142
= 12143 12211
spec 53 3163 1673
refl 12140
law 12214
subst 12212 11047 3163 12213 12215
subst 12144 12145 12133 12210 12216
* 3396 309
+ 12141 11074
= 12218 12219
* 4071 8
+ 4074 10983
= 12221 12222
all 12223
spec 74 3163 1673
spec 12224 51 12225
spec 12220 1369 12226
subst 12132 12140 12133 12217 12227
subst 12132 12133 12085 12138 12228
refl 12129
law 12230
subst 12131 12123 12085 12229 12231
+ 1 12126
= 12127 12233
= 12125 1
* 51 51
* 51 1369
+ 12236 12237
* 51 4083
+ 12236 12239
= 12240 1
+ 51 12237
+ 51 12239
= 12243 309
spec 56 1369 1673
refl 12242
law 12246
subst 12244 12237 1369 12245 12247
+ 1 12239
= 12240 12249
spec 56 51 1673
refl 12238
law 12252
subst 12250 12236 51 12251 12253
subst 12241 12242 12079 12248 12254
* 51 309
+ 12236 55
= 12256 12257
spec 11540 51 11541
spec 12258 1369 12259
subst 12235 12238 12079 12255 12260
refl 12124
law 12262
subst 12234 12122 12079 12261 12263
subst 12128 12129 12086 12232 12264
* 12081 1
+ 55 11074
= 12266 12267
spec 10303 3163 10304
spec 12268 12079 12269
subst 12084 12124 12086 12265 12270
subst 12084 12086 12073 12121 12271
* 12078 479
* 12081 12062
= 12274 12266
= 12062 1
+ 1369 51
+ 1 4083
= 12098 12278
spec 15 1369 1673
spec 12279 51 12280
s 1369
+ 4083 51
= 1 12283
= 12283 1
+ 1369 0
s 12286
+ 4083 0
s 12288
= 12289 198
add0 1369
law 12291
refl 12287
law 12293
subst 12290 12286 1369 12292 12294
addS 1369 0
law 12296
subst 12285 12287 12282 12295 12297
refl 12277
law 12299
subst 12284 12277 12282 12298 12300
= 12062 198
refl 479
law 12303
subst 12302 70 1369 12189 12304
subst 12276 12282 12277 12301 12305
subst 12276 12277 12079 12281 12306
refl 12273
law 12308
subst 12275 479 12079 12307 12309
* 1 12062
= 12075 12311
= 12074 1
+ 3163 51
spec 12136 51 12137
s 3163
+ 3396 51
= 1 12317
= 12317 1
+ 3163 0
s 12320
+ 3396 0
s 12322
= 12323 198
add0 3163
law 12325
refl 12321
law 12327
subst 12324 12320 3163 12326 12328
addS 3163 0
law 12330
subst 12319 12321 12316 12329 12331
refl 12314
law 12333
subst 12318 12314 12316 12332 12334
= 12074 198
spec 12187 5 12188
refl 484
law 12338
subst 12336 69 3163 12337 12339
subst 12313 12316 12314 12335 12340
subst 12313 12314 12078 12315 12341
refl 485
law 12343
subst 12312 484 12078 12342 12344
subst 12077 12273 12080 12310 12345
subst 12077 12080 12073 12272 12346
subst 12076 485 12073 12347 12344
+ 12072 51
+ 4083 3396
+ 12087 12350
+ 12351 51
= 12352 1
+ 51 12071
+ 12070 12354
+ 12087 309
+ 51 12096
= 12356 12357
* 17 10767
+ 12359 8
+ 12359 1
+ 5 12361
= 12360 12362
all 12363
spec 34 12070 1673
spec 12364 51 12365
spec 12358 12071 12366
+ 12071 51
+ 12070 12368
+ 12350 51
+ 12087 12370
= 12371 12096
= 12370 1
+ 1369 12078
+ 4083 309
= 12375 12113
spec 12105 51 12106
spec 12376 3163 12377
+ 1369 12314
+ 4083 12317
= 12380 12098
refl 12379
law 12382
subst 12381 12314 12078 12315 12383
+ 12350 1
+ 4083 12134
= 12385 12386
+ 4062 5
+ 12388 1
= 12389 12101
all 12390
spec 23 1369 1673
spec 12391 3163 12392
spec 12387 51 12393
subst 12373 12379 12374 12384 12394
subst 12373 12374 12354 12378 12395
refl 12369
law 12397
subst 12372 12368 12354 12396 12398
+ 12351 1
+ 12087 12385
= 12400 12401
+ 12359 5
+ 12403 1
= 12404 12360
all 12405
spec 23 12070 1673
spec 12406 12071 12407
spec 12402 51 12408
subst 12353 12369 12355 12399 12409
subst 12353 12355 12073 12367 12410
s 12072
= 1 12352
+ 12072 0
s 12414
+ 12351 0
s 12416
= 12417 198
add0 12072
law 12419
refl 12415
law 12421
subst 12418 12414 12072 12420 12422
addS 12072 0
law 12424
subst 12353 12415 12412 12423 12425
refl 12349
law 12427
subst 12413 12349 12412 12426 12428
= 12066 198
= 12065 1
* 1 3163
+ 12432 5
+ 1 12433
* 17 12434
* 5 3396
+ 12436 17
+ 5 12437
* 117 12438
= 12439 1
* 17 12433
+ 70 12441
* 117 12437
+ 153 12443
= 12444 1
+ 1369 12441
+ 4083 12443
= 12447 12098
= 12443 1
* 17 12432
+ 12450 69
* 117 12436
+ 12452 426
= 12453 1
+ 12070 69
+ 12087 426
= 12456 12096
refl 12455
law 12458
subst 12457 69 3163 12337 12459
+ 1 426
= 12453 12461
= 12452 1
* 17 3163
* 1 12464
* 5 11436
= 12466 59
= 11436 1
* 3163 17
spec 12203 17 12204
* 69 17
= 11442 1048
refl 12471
law 12473
subst 12472 69 3163 12337 12474
= 1 11442
* 117 70
= 1225 12477
spec 10986 5 10987
spec 12478 17 12479
subst 12476 12471 12464 12480 12474
subst 12468 12471 12469 12475 12481
subst 12468 12469 12069 12470 12482
refl 12465
law 12484
subst 12467 12464 12069 12483 12485
* 1369 3163
spec 12181 3163 12182
* 70 3163
* 153 3396
= 12490 10744
refl 12489
law 12492
subst 12491 70 1369 12189 12493
= 1 12490
spec 4090 3163 12194
subst 12495 12489 12450 12496 12493
subst 12463 12489 12487 12494 12497
subst 12463 12487 12465 12488 12498
subst 12463 12465 12070 12486 12499
refl 12451
law 12501
subst 12462 12450 12070 12500 12502
subst 12454 12455 12085 12460 12503
+ 12436 1
* 117 12505
+ 12452 331
= 12506 12507
spec 10956 12432 10957
spec 12508 5 12509
subst 12449 12451 12085 12504 12510
refl 12446
law 12512
subst 12448 12441 12085 12511 12513
+ 1 12443
= 12444 12515
refl 12442
law 12517
subst 12516 70 1369 12189 12518
subst 12445 12446 12091 12514 12519
spec 10956 1 10957
spec 10151 12433 12521
subst 12440 12442 12091 12520 12522
subst 12440 12091 12072 12108 12523
= 12065 331
= 12064 1
+ 12433 1
+ 12437 5
= 12528 1
+ 12432 13
+ 12436 8
+ 5 12505
= 12531 12532
* 17 4071
+ 12534 8
+ 12534 1
+ 5 12536
= 12535 12537
all 12538
spec 34 12432 1673
spec 12539 1 12540
spec 12533 5 12541
+ 12432 8
+ 12436 18
= 12544 12505
refl 12543
law 12546
subst 12545 8 13 10341 12547
+ 12437 1
+ 12436 25
= 12549 12550
+ 12534 5
+ 12552 1
= 12553 12535
all 12554
spec 23 12432 1673
spec 12555 5 12556
spec 12551 1 12557
subst 12529 12543 12530 12548 12558
subst 12529 12530 12434 12542 12559
= 12064 13
= 12063 1
* 5 12079
* 17 12082
= 12564 1
+ 5 12432
spec 9474 12432 9475
* 5 1369
+ 10135 12568
* 17 4083
+ 10138 12570
= 12571 1
+ 5 12568
+ 17 12570
= 12574 25
= 12570 1
* 64 17
spec 11056 17 11057
* 59 17
* 69 117
= 12580 1048
refl 12579
law 12582
subst 12581 59 64 12162 12583
= 1 12580
spec 84 17 12167
subst 12585 12579 12568 12586 12583
subst 12576 12579 12577 12584 12587
subst 12576 12577 12432 12578 12588
refl 12573
law 12590
subst 12575 12568 12432 12589 12591
+ 1 12570
= 12571 12593
refl 12569
law 12595
subst 12594 10135 5 4713 12596
subst 12572 12573 12566 12592 12597
spec 10167 1369 10168
subst 12565 12569 12566 12598 12599
subst 12565 12566 12433 12567 12600
= 12063 70
refl 480
law 12603
subst 12602 479 12079 12307 12604
subst 12562 12563 12433 12601 12605
refl 481
law 12607
subst 12561 480 12433 12606 12608
subst 12526 12527 12434 12560 12609
refl 482
law 12611
subst 12525 481 12434 12610 12612
subst 12431 12435 12072 12524 12613
refl 483
law 12615
subst 12430 482 12072 12614 12616
subst 12067 12412 12349 12429 12617
subst 12067 12349 12073 12411 12618
subst 12067 12073 485 12348 12619
gen 12620
gen 12621
gen 12622
mp 489 12061 12623
intro 12624
* 6755 5
* 7379 1
s 12627
= 12626 12628
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
= 58 272
imp 12636 89
all 12637
spec 8173 198 1673
spec 313 1 1673
mp 313 12639 12640
= 118 132
imp 12642 89
all 12643
imp 12644 89
imp 712 191
imp 8024 12646
spec 11717 17 11718
spec 12647 117 12648
+ 198 5
= 12650 17
spec 498 5 1673
+ 6 17
= 12653 1
+ 51 13
+ 173 5
= 1 12656
= 12656 1
+ 4990 5
= 12659 1
+ 51 18
= 12661 309
refl 11571
law 12663
subst 12662 8 13 10341 12664
+ 4990 1
+ 51 25
= 12666 12667
spec 12117 5 12118
spec 12668 1 12669
subst 12660 11571 12655 12665 12670
= 12656 13
= 173 1
+ 5 51
spec 9474 51 9475
= 1 5018
= 5018 1
+ 5 0
s 12678
= 5026 198
add0 5
law 12681
refl 12679
law 12683
subst 12680 12678 5 12682 12684
addS 5 0
law 12686
subst 12677 12679 6 12685 12687
refl 12674
law 12689
subst 12676 12674 6 12688 12690
subst 12673 12674 10299 12675 12691
refl 7
law 12693
subst 12672 6 10299 12692 12694
subst 12658 12115 12655 12671 12695
subst 12657 7 12655 12696 12694
+ 309 5
spec 12117 1 12118
spec 12116 5 12699
= 12653 42
= 6 1
+ 1 51
spec 15 1 1673
spec 14 51 12704
= 1 12674
= 12674 1
+ 1 0
s 12708
= 12679 198
add0 1
law 12711
refl 12709
law 12713
subst 12710 12708 1 12712 12714
addS 1 0
law 12716
subst 12707 12709 198 12715 12717
refl 12703
law 12719
subst 12706 12703 198 12718 12720
subst 12702 12703 309 12705 12721
refl 12650
law 12723
subst 12701 198 309 12722 12724
subst 12654 12698 12655 12700 12725
subst 12654 12655 7 12697 12726
subst 12654 7 17 1673 12727
mp 12651 12652 12728
intro 12729
mp 500 12649 12730
mp 12645 12731 1673
mp 9496 12641 12732
* 8323 5
s 11984
= 12734 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
* 6755 1
* 6754 6754
* 6754 12744
s 12745
= 12743 12746
imp 12747 89
all 12748
= 309 6754
imp 12750 89
all 12751
imp 12752 89
spec 424 457 1673
= 309 645
imp 12755 89
all 12756
imp 12757 89
imp 322 12758
imp 9658 12759
spec 329 173 1673
spec 12760 272 12761
mp 9654 12762 9689
mp 8220 12763 1673
mp 12753 12754 12764
* 640 767
s 12766
* 12767 5
s 11969
= 12768 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
* 638 17
* 638 8322
* 12777 12778
+ 12779 5
* 8323 12780
= 12781 12735
imp 12782 89
all 12783
imp 12784 89
* 376 6754
* 4296 12786
+ 12787 1
spec 12774 12788 1673
* 6755 12788
* 7379 12787
s 12791
= 12790 12792
spec 12783 12787 1673
= 12781 1
* 6755 12787
+ 12796 12743
* 8323 12779
+ 12798 12734
= 12799 1
+ 12796 12746
* 8322 8322
* 8322 12802
s 12803
+ 12798 12804
= 12805 1
* 590 12787
s 12807
+ 12796 12808
* 7317 12779
s 12810
+ 12798 12811
= 12812 1
+ 6755 590
* 12814 12787
s 12815
+ 8323 7317
* 12817 12779
s 12818
* 1 12779
s 12820
= 12819 12821
= 1 7408
= 7408 1
+ 376 173
* 12825 589
s 12826
+ 638 376
* 12828 596
s 12829
= 12830 1
+ 6754 590
s 12832
= 1 12817
+ 8323 1
+ 8322 1
s 12836
= 12835 12837
spec 11 6754 1673
spec 12838 590 12839
refl 12814
law 12841
subst 12834 12814 12833 12840 12842
= 12830 198
* 12828 1
+ 648 381
= 12845 12846
+ 640 5
* 12848 1
+ 8924 59
= 12849 12850
all 12851
spec 80 376 1673
spec 12852 173 12853
spec 12847 589 12854
refl 12827
law 12856
subst 12844 12826 12832 12855 12857
subst 12831 12833 12814 12843 12858
s 4822
= 7408 12860
+ 376 17
s 12862
= 1 12828
addS 376 17
law 12865
refl 12825
law 12867
subst 12864 12825 12863 12866 12868
= 640 198
+ 638 117
= 1 12871
refl 12862
law 12873
subst 12872 12862 132 1673 12874
refl 638
law 12876
subst 12870 132 12862 12875 12877
subst 10310 12863 12825 12869 12878
refl 7379
law 12880
subst 12861 638 12825 12879 12881
subst 12824 12827 12814 12859 12882
subst 12823 7379 12814 12883 12881
refl 12816
law 12885
subst 12822 12814 7379 12884 12886
+ 12796 12807
s 12888
+ 12798 12810
s 12890
= 12891 198
= 1 12818
* 12817 1
* 8323 1
* 7317 1
+ 12895 12896
= 12894 12897
+ 12767 5
* 12899 1
* 12767 1
+ 12901 59
= 12900 12902
all 12903
spec 80 6755 1673
spec 12904 590 12905
spec 12898 12787 12906
refl 12815
law 12908
subst 12893 12815 12888 12907 12909
refl 12889
law 12911
subst 12892 12888 12815 12910 12912
addS 12796 12807
law 12914
subst 12813 12889 12816 12913 12915
subst 12813 12816 12792 12887 12916
+ 12798 198
= 12805 12918
= 1 12810
= 12810 1
* 173 4296
* 589 12786
* 12922 12923
* 596 12778
* 1 12925
= 12926 12803
* 376 12777
= 1 12928
= 12928 1
* 173 5
* 376 12931
* 376 17
* 638 12933
= 12934 648
refl 12932
law 12936
subst 12935 12931 589 1673 12937
+ 12436 4083
+ 3163 12939
+ 5 12940
= 1 12934
= 12934 1
+ 5 3163
* 4992 12944
* 5048 10748
= 12946 1
+ 12944 12939
+ 10748 1
+ 17 12134
= 12949 12950
spec 10042 3163 10043
spec 12951 12939 12952
* 51 12944
* 117 12944
+ 12954 12955
* 51 10748
* 132 10748
+ 12957 12958
= 12959 1
+ 12944 12955
+ 10748 12958
= 12962 12949
= 12958 1
+ 4083 12436
+ 1 4062
= 12102 12966
spec 15 4083 1673
spec 12967 12436 12968
* 117 3163
+ 153 12970
* 132 3396
+ 151 12972
= 12973 1
+ 4083 12970
+ 4062 12972
= 12976 12102
= 12972 1
* 5 426
* 17 4060
= 12980 70
refl 12979
law 12982
subst 12981 426 3396 11143 12983
* 4083 17
spec 4087 17 4093
* 153 17
* 151 117
= 12988 1048
refl 12987
law 12990
subst 12989 153 4083 4099 12991
= 1 12988
spec 4105 17 4112
subst 12993 12987 12970 12994 12991
subst 12978 12987 12985 12992 12995
subst 12978 12985 12979 12986 12996
subst 12978 12979 12436 12984 12997
refl 12975
law 12999
subst 12977 12970 12436 12998 13000
+ 1 12972
= 12973 13002
refl 12971
law 13004
subst 13003 153 4083 4099 13005
subst 12974 12975 12965 13001 13006
* 132 25
+ 151 1418
= 13008 13009
* 272 8
+ 4106 1273
= 13011 13012
all 13013
spec 74 117 1673
spec 13014 5 13015
spec 13010 3163 13016
subst 12964 12971 12965 13007 13017
subst 12964 12965 12939 12969 13018
refl 12961
law 13020
subst 12963 12955 12939 13019 13021
+ 1 12958
= 12959 13023
= 12957 1
* 51 3163
+ 238 13026
+ 2204 11515
= 13028 1
+ 5 13026
+ 17 11515
= 13031 25
spec 56 3163 1673
refl 13030
law 13034
subst 13032 13026 3163 13033 13035
+ 1 11515
= 13028 13037
refl 13027
law 13039
subst 13038 238 5 11529 13040
subst 13029 13030 12944 13036 13041
spec 11536 3163 11542
subst 13025 13027 12944 13042 13043
refl 12956
law 13045
subst 13024 12954 12944 13044 13046
subst 12960 12961 12948 13022 13047
spec 11636 12944 11637
subst 12947 12956 12948 13048 13049
subst 12947 12948 12941 12953 13050
* 4992 12931
* 5048 12933
= 13053 11634
= 12933 1
* 4990 5
* 4992 17
= 13057 1
+ 238 69
+ 2204 426
= 13060 1
+ 5 69
+ 17 426
= 13063 25
refl 13062
law 13065
subst 13064 69 3163 12337 13066
= 13060 12461
refl 13059
law 13069
subst 13068 238 5 11529 13070
subst 13061 13062 12944 13067 13071
= 11616 11619
spec 10303 17 10304
spec 13073 5 13074
subst 13058 13059 12944 13072 13075
= 12933 1369
refl 12931
law 13078
subst 13077 173 4990 5038 13079
subst 13055 13056 12944 13076 13080
refl 13052
law 13082
subst 13054 12931 12944 13081 13083
* 1 12933
= 12934 13085
subst 13086 376 4992 11117 12937
subst 12943 13052 12945 13084 13087
subst 12943 12945 12941 13051 13088
subst 12942 12932 12941 13089 12937
+ 5 4083
* 4990 13091
+ 17 4062
* 4992 13093
= 13094 1
+ 3163 12436
+ 13091 13096
+ 3396 12534
+ 13093 13098
= 13099 1
+ 4083 13096
+ 5 13101
+ 4062 13098
+ 17 13103
= 13104 25
= 13103 1
+ 3163 12965
+ 4062 12534
+ 3396 13108
= 13109 12134
refl 13107
law 13111
subst 13110 12965 12939 12969 13112
+ 4062 12134
+ 3396 12102
= 13114 13115
+ 874 8
+ 874 1
+ 5 13118
= 13117 13119
all 13120
spec 34 4083 1673
spec 13121 3163 13122
spec 13116 12436 13123
subst 13106 13107 12940 13113 13124
refl 13102
law 13126
subst 13105 13101 12940 13125 13127
+ 13093 1
+ 17 12102
= 13129 13130
spec 10042 4083 10043
spec 13131 13096 13132
subst 13100 13102 12941 13128 13133
* 51 13091
* 17 13091
+ 13135 13136
* 51 13093
* 117 13093
+ 13138 13139
= 13140 1
+ 13091 13136
+ 13093 13139
= 13143 13129
= 13139 1
+ 69 12570
* 117 4062
+ 426 13147
= 13148 1
+ 3163 12570
+ 3396 13147
= 13151 12134
= 13147 1
* 3163 117
spec 12203 117 12204
* 426 132
= 13156 2819
refl 12580
law 13158
subst 13157 69 3163 12337 13159
= 1 13156
spec 12478 117 12479
subst 13161 12580 12570 13162 13159
subst 13153 12580 13154 13160 13163
subst 13153 13154 12436 13155 13164
refl 13150
law 13166
subst 13152 12570 12436 13165 13167
+ 1 13147
= 13148 13169
refl 13146
law 13171
subst 13170 69 3163 12337 13172
subst 13149 13150 13096 13168 13173
* 117 25
+ 426 331
= 13175 13176
spec 10956 5 10957
spec 13177 4083 13178
subst 13145 13146 13096 13174 13179
refl 13142
law 13181
subst 13144 13136 13096 13180 13182
+ 1 13139
= 13140 13184
= 13138 1
+ 238 12239
* 51 4062
+ 2204 13188
= 13189 1
+ 5 12239
+ 17 13188
= 13192 25
spec 56 4083 1673
refl 13191
law 13195
subst 13193 12239 4083 13194 13196
+ 1 13188
= 13189 13198
refl 13187
law 13200
subst 13199 238 5 11529 13201
subst 13190 13191 13091 13197 13202
spec 11536 4083 11542
subst 13186 13187 13091 13203 13204
refl 13137
law 13206
subst 13185 13135 13091 13205 13207
subst 13141 13142 13097 13183 13208
spec 13073 13091 13074
subst 13095 13137 13097 13209 13210
subst 13095 13097 12941 13134 13211
* 4990 4296
* 4992 12777
= 13214 11616
= 12777 1
* 4992 5
* 5048 17
= 13218 1
+ 238 153
+ 2204 151
= 13221 1
+ 5 153
+ 17 151
= 13224 25
refl 13223
law 13226
subst 13225 153 4083 4099 13227
+ 1 151
= 13221 13229
refl 13220
law 13231
subst 13230 238 5 11529 13232
subst 13222 13223 13091 13228 13233
spec 11636 5 11637
subst 13219 13220 13091 13234 13235
= 12777 1369
refl 4296
law 13238
subst 13237 376 4992 11117 13239
subst 13216 13217 13091 13236 13240
refl 13213
law 13242
subst 13215 4296 13091 13241 13243
* 1 12777
= 12928 13245
refl 12922
law 13247
subst 13246 173 4990 5038 13248
subst 12930 13213 13092 13244 13249
subst 12930 13092 12941 13212 13250
subst 12930 12941 12932 13090 13251
subst 12930 12932 6754 12938 13252
subst 12929 12922 6754 13253 13248
* 8322 1
= 13255 12803
= 1 12925
= 12925 1
* 589 376
* 13259 6754
* 596 638
* 13261 8322
* 1 8322
= 13262 13263
= 1900 4822
spec 66 589 1673
spec 13265 376 13266
refl 13260
law 13268
subst 13264 13259 6754 13267 13269
= 1 13262
* 13261 1
* 596 648
= 13272 13273
* 767 5
* 13275 1
* 767 59
= 13276 13277
all 13278
spec 86 589 1673
spec 13279 376 13280
spec 13274 6754 13281
subst 13271 13260 12923 13282 13269
subst 13258 13260 12744 13270 13283
refl 12923
law 13285
subst 13257 12923 12744 13284 13286
refl 12745
law 13288
subst 13256 12744 12923 13287 13289
subst 12927 6754 12922 13254 13290
* 12777 1
* 7317 13292
* 12928 1900
= 13293 13294
* 7363 59
* 645 2012
= 13296 13297
all 13298
* 5681 59
* 1021 70
= 13300 13301
all 13302
all 13303
spec 432 173 1673
spec 13304 589 13305
spec 13299 4296 13306
spec 13295 12786 13307
subst 12921 12924 12745 13291 13308
refl 12807
law 13310
subst 12920 12807 12745 13309 13311
refl 12801
law 13313
subst 12919 12745 12807 13312 13314
subst 12806 12809 12792 12917 13315
+ 12798 1
= 12799 13317
refl 12797
law 13319
subst 13318 12743 12746 1673 13320
subst 12800 12801 12792 13316 13321
+ 12779 1
* 8323 13323
+ 12798 12895
= 13324 13325
* 12767 8
+ 12768 12901
= 13327 13328
all 13329
spec 74 6755 1673
spec 13330 12787 13331
spec 13326 1 13332
subst 12795 12797 12792 13322 13333
mp 12793 12794 13334
intro 13335
mp 12785 12789 13336
intro 13337
mp 12776 1673 13338
intro 13339
gen 13340
mp 12749 12765 13341
intro 13342
dne 13343
mp 12742 1673 13344
intro 13345
gen 13346
mp 12638 12733 13347
intro 13348
dne 13349
mp 12635 1673 13350
intro 13351
gen 13352
mp 455 1673 13353
intro 13354
dne 13355
intro 13356
intro 13357
intro 13358
intro 13359
gen 13360
gen 13361
gen 13362
gen 13363
mp 478 12625 13364
intro 13365
* 4060 69
= 13367 1
* 117 83
* 117 69
* 132 13370
= 13371 1
* 117 11055
* 151 153
= 1 13374
spec 4105 70 4112
refl 428
law 13377
subst 13375 428 13373 13376 13378
= 13371 1418
= 13370 1
* 17 153
= 1 13382
= 13382 1
= 13382 70
refl 11055
law 13386
subst 13385 70 1369 12189 13387
subst 13384 12568 12432 12589 13388
subst 13383 11055 12432 13389 13387
* 17 64
= 12970 1
* 1 69
= 12979 59
refl 13393
law 13395
subst 13394 69 3163 12337 13396
* 1369 5
spec 12181 5 12182
* 70 5
= 12987 1369
refl 13400
law 13402
subst 13401 70 1369 12189 13403
= 1 12987
spec 4090 5 12194
subst 13405 13400 13391 13406 13403
subst 13392 13400 13398 13404 13407
subst 13392 13398 13393 13399 13408
subst 13392 13393 12432 13397 13409
= 13370 331
refl 83
law 13412
subst 13411 59 64 12162 13413
subst 13381 13391 12432 13410 13414
subst 13381 12432 11055 13390 13415
refl 13369
law 13417
subst 13380 83 11055 13416 13418
subst 13372 13373 428 13379 13419
spec 11451 59 11452
subst 13368 13369 428 13420 13421
gen 13422
gen 13423
gen 13424
gen 13425
mp 433 13366 13426
intro 13427
spec 415 1 1673
mp 322 13429 1673
* 173 1
* 17 12068
s 13432
= 13431 13433
imp 13434 89
all 13435
imp 13436 89
s 59
* 6 13438
= 13439 419
spec 13435 13438 1673
s 64
* 198 13442
* 1 1
* 1 13444
s 13445
= 13443 13446
subst 1623 5 198 1673 1735
* 6 5
s 13449
* 6996 13450
= 13451 1
+ 13444 13445
+ 13444 13453
+ 13444 13454
+ 1 13455
+ 1 13456
+ 1 13457
+ 51 13458
+ 51 13459
* 198 198
* 198 13461
s 13462
* 6 6
* 6 13464
s 13465
= 1 13466
= 13466 1
+ 13459 51
+ 417 418
+ 417 13470
+ 417 13471
+ 5 13472
+ 5 13473
+ 5 13474
+ 51 13475
+ 13476 51
= 13477 1
+ 13458 51
+ 51 13479
+ 13475 51
+ 51 13481
= 13482 309
= 13481 1
+ 51 13457
+ 1 13485
spec 11572 13457 11574
+ 13457 51
+ 1 13488
+ 13474 51
+ 5 13490
= 13491 8
= 13490 1
+ 51 13456
+ 1 13494
spec 11572 13456 11574
+ 13456 51
+ 1 13497
+ 13473 51
+ 5 13499
= 13500 8
= 13499 1
+ 51 13455
+ 1 13503
spec 11572 13455 11574
+ 13455 51
+ 1 13506
+ 13472 51
+ 5 13508
= 13509 8
= 13508 1
+ 51 13454
+ 13444 13512
+ 417 309
+ 417 1
+ 51 13515
= 13514 13516
+ 12068 8
+ 12068 1
+ 5 13519
= 13518 13520
all 13521
spec 34 13444 1673
spec 13522 51 13523
spec 13517 13454 13524
+ 13454 51
+ 13444 13526
+ 13471 51
+ 417 13528
= 13529 13515
= 13528 1
+ 51 13453
+ 13444 13532
spec 13517 13453 13524
+ 13453 51
+ 13444 13535
+ 13470 51
+ 417 13537
= 13538 13515
= 13537 1
+ 51 13445
+ 13444 13541
spec 13517 13445 13524
+ 13445 51
+ 13444 13544
+ 418 51
+ 417 13546
= 13547 13515
+ 418 1
+ 1 418
= 13549 13550
spec 15 13445 1673
spec 13551 51 13552
refl 13545
law 13554
subst 13548 13544 13541 13553 13555
+ 13470 1
+ 417 13549
= 13557 13558
+ 12068 5
+ 13560 1
= 13561 13518
all 13562
spec 23 13444 1673
spec 13563 13445 13564
spec 13559 51 13565
subst 13540 13545 13542 13556 13566
subst 13540 13542 13532 13543 13567
refl 13536
law 13569
subst 13539 13535 13532 13568 13570
+ 13471 1
+ 417 13557
= 13572 13573
spec 13563 13453 13564
spec 13574 51 13575
subst 13531 13536 13533 13571 13576
subst 13531 13533 13512 13534 13577
refl 13527
law 13579
subst 13530 13526 13512 13578 13580
+ 13472 1
+ 417 13572
= 13582 13583
spec 13563 13454 13564
spec 13584 51 13585
subst 13511 13527 13513 13581 13586
subst 13511 13513 13503 13525 13587
refl 13507
law 13589
subst 13510 13506 13503 13588 13590
+ 13473 1
+ 5 13582
= 13592 13593
spec 22 13455 10084
spec 13594 51 13595
subst 13502 13507 13504 13591 13596
subst 13502 13504 13494 13505 13597
refl 13498
law 13599
subst 13501 13497 13494 13598 13600
+ 13474 1
+ 5 13592
= 13602 13603
spec 22 13456 10084
spec 13604 51 13605
subst 13493 13498 13495 13601 13606
subst 13493 13495 13485 13496 13607
refl 13489
law 13609
subst 13492 13488 13485 13608 13610
+ 13475 1
+ 5 13602
= 13612 13613
spec 22 13457 10084
spec 13614 51 13615
subst 13484 13489 13486 13611 13616
subst 13484 13486 13459 13487 13617
refl 13480
law 13619
subst 13483 13479 13459 13618 13620
+ 13476 1
+ 51 13612
= 13622 13623
spec 12117 13458 12118
spec 13624 51 13625
subst 13478 13480 13460 13621 13626
s 13459
= 1 13477
+ 13459 0
s 13630
+ 13476 0
s 13632
= 13633 198
add0 13459
law 13635
refl 13631
law 13637
subst 13634 13630 13459 13636 13638
addS 13459 0
law 13640
subst 13478 13631 13628 13639 13641
refl 13469
law 13643
subst 13629 13469 13628 13642 13644
= 13466 198
= 13465 1
+ 1 13444
+ 1 13648
+ 51 13649
* 309 13650
+ 5 417
+ 5 13652
+ 51 13653
* 10299 13654
= 13655 1
+ 1 13454
+ 13650 13657
+ 5 13471
+ 13654 13659
= 13660 1
+ 13649 13657
+ 51 13662
+ 13653 13659
+ 51 13664
= 13665 309
= 13664 1
+ 13648 13657
+ 1 13668
+ 13652 13659
+ 5 13670
= 13671 8
= 13670 1
+ 13444 13657
+ 1 13674
+ 417 13659
+ 5 13676
= 13677 8
+ 417 8
+ 5 13515
= 13679 13680
spec 13522 1 13523
spec 13681 13454 13682
refl 13675
law 13684
subst 13678 13674 13456 13683 13685
+ 13652 1
= 13687 13680
spec 22 13444 10084
spec 13688 13657 13689
subst 13673 13675 13457 13686 13690
refl 13669
law 13692
subst 13672 13668 13457 13691 13693
+ 13653 1
+ 5 13687
= 13695 13696
spec 22 13648 10084
spec 13697 13657 13698
subst 13667 13669 13458 13694 13699
refl 13663
law 13701
subst 13666 13662 13458 13700 13702
+ 13654 1
+ 51 13695
= 13704 13705
spec 12117 13649 12118
spec 13706 13657 13707
subst 13661 13663 13459 13703 13708
* 51 13650
* 1 13650
+ 13710 13711
* 51 13654
* 5 13654
+ 13713 13714
= 13715 1
+ 13650 13711
+ 13654 13714
= 13718 13704
= 13714 1
* 1 13649
+ 52 13721
* 5 13653
+ 10135 13723
= 13724 1
+ 1 13721
+ 5 13723
= 13727 8
= 13723 1
* 1 13648
+ 13444 13730
* 5 13652
+ 417 13732
= 13733 13515
* 5 8
+ 417 59
= 13735 13736
spec 73 1 10188
spec 13737 13444 13738
refl 13731
law 13740
subst 13734 13730 13453 13739 13741
spec 13737 13648 13738
subst 13729 13731 13454 13742 13743
refl 13726
law 13745
subst 13728 13721 13454 13744 13746
+ 1 13723
= 13724 13748
refl 13722
law 13750
subst 13749 52 1 10196 13751
subst 13725 13726 13657 13747 13752
spec 10203 13649 10204
subst 13720 13722 13657 13753 13754
refl 13717
law 13756
subst 13719 13711 13657 13755 13757
+ 1 13714
= 13715 13759
= 13713 1
* 51 13649
+ 12236 13762
* 51 13653
+ 12236 13764
= 13765 1
+ 51 13762
+ 51 13764
= 13768 309
= 13764 1
* 51 13648
+ 55 13771
* 51 13652
+ 238 13773
= 13774 1
+ 1 13771
+ 5 13773
= 13777 8
= 13773 1
* 51 13444
+ 55 13780
* 51 417
+ 238 13782
= 13783 1
+ 1 13780
+ 5 13782
= 13786 8
spec 56 13444 1673
refl 13785
law 13789
subst 13787 13780 13444 13788 13790
+ 1 13782
= 13783 13792
refl 13781
law 13794
subst 13793 55 1 10674 13795
subst 13784 13785 13648 13791 13796
spec 11540 1 11541
spec 11539 13444 13798
subst 13779 13781 13648 13797 13799
refl 13776
law 13801
subst 13778 13771 13648 13800 13802
+ 1 13773
= 13774 13804
refl 13772
law 13806
subst 13805 55 1 10674 13807
subst 13775 13776 13649 13803 13808
spec 11539 13648 13798
subst 13770 13772 13649 13809 13810
refl 13767
law 13812
subst 13769 13762 13649 13811 13813
+ 1 13764
= 13765 13815
refl 13763
law 13817
subst 13816 12236 51 12251 13818
subst 13766 13767 13650 13814 13819
spec 12258 13649 12259
subst 13761 13763 13650 13820 13821
refl 13712
law 13823
subst 13760 13710 13650 13822 13824
subst 13716 13717 13658 13758 13825
spec 10303 1 10304
spec 10302 13650 13827
subst 13656 13712 13658 13826 13828
subst 13656 13658 13459 13709 13829
* 309 13461
* 10299 13464
= 13832 10300
= 13464 1
* 309 309
* 10299 10299
= 13836 1
+ 309 13648
spec 12116 13648 12699
* 1 309
+ 12256 13840
* 51 10299
* 5 10299
+ 13842 13843
= 13844 1
+ 309 13840
+ 10299 13843
= 13847 12115
= 13843 1
+ 52 13444
+ 10135 417
+ 1 417
= 13851 13852
refl 13850
law 13854
subst 13853 52 1 10196 13855
spec 10203 1 10204
subst 13849 13850 13648 13856 13857
refl 13846
law 13859
subst 13848 13840 13648 13858 13860
+ 1 13843
= 13844 13862
= 13842 1
+ 12236 238
= 13865 1
+ 51 55
+ 51 238
= 13868 309
refl 13867
law 13870
subst 13869 55 1 10674 13871
+ 1 238
= 13865 13873
refl 12257
law 13875
subst 13874 12236 51 12251 13876
subst 13866 13867 309 13872 13877
spec 12258 1 12259
subst 13864 12257 309 13878 13879
refl 13841
law 13881
subst 13863 12256 309 13880 13882
subst 13845 13846 13838 13861 13883
spec 10302 309 13827
subst 13837 13841 13838 13884 13885
subst 13837 13838 13650 13839 13886
* 309 198
* 10299 6
= 13889 10300
refl 13888
law 13891
subst 13890 198 309 12722 13892
* 1 6
= 13464 13894
refl 13461
law 13896
subst 13895 198 309 12722 13897
subst 13834 13888 13835 13893 13898
subst 13834 13835 13650 13887 13899
refl 13831
law 13901
subst 13833 13461 13650 13900 13902
* 1 13464
= 13465 13904
refl 13462
law 13906
subst 13905 198 309 12722 13907
subst 13647 13831 13651 13903 13908
subst 13647 13651 13459 13830 13909
refl 13463
law 13911
subst 13646 13462 13459 13910 13912
subst 13468 13628 13469 13645 13913
subst 13468 13469 13460 13627 13914
subst 13467 13463 13460 13915 13912
+ 51 309
+ 51 13648
* 13917 13918
+ 51 10299
+ 51 13652
* 13920 13921
= 13922 1
+ 1 13657
+ 51 13924
+ 13918 13925
+ 5 13659
+ 51 13927
+ 13921 13928
= 13929 1
+ 13648 13925
+ 51 13931
+ 13652 13928
+ 51 13933
= 13934 309
= 13933 1
+ 13444 13925
+ 1 13937
+ 417 13928
+ 5 13939
= 13940 8
= 13939 1
+ 13444 13924
+ 51 13943
+ 417 13927
+ 51 13945
= 13946 309
= 13945 1
spec 13681 13657 13682
subst 13948 13675 13457 13686 13949
refl 13944
law 13951
subst 13947 13943 13457 13950 13952
spec 13517 13924 13524
subst 13942 13944 13485 13953 13954
refl 13938
law 13956
subst 13941 13937 13485 13955 13957
spec 13688 13925 13689
subst 13936 13938 13486 13958 13959
subst 13936 13486 13459 13487 13960
refl 13932
law 13962
subst 13935 13931 13459 13961 13963
+ 13921 1
+ 51 13687
= 13965 13966
spec 12117 13648 12118
spec 13967 13925 13968
subst 13930 13932 13460 13964 13969
* 51 13918
* 309 13918
+ 13971 13972
* 51 13921
* 10299 13921
+ 13974 13975
= 13976 1
+ 13918 13972
+ 13921 13975
= 13979 13965
= 13975 1
+ 1 13453
+ 13918 13982
+ 5 13470
+ 13921 13984
= 13985 1
+ 13648 13982
+ 51 13987
+ 13652 13984
+ 51 13989
= 13990 309
= 13989 1
+ 13444 13982
+ 1 13993
+ 417 13984
+ 5 13995
= 13996 8
spec 13681 13453 13682
refl 13994
law 13999
subst 13997 13993 13657 13998 14000
spec 13688 13982 13689
subst 13992 13994 13924 14001 14002
refl 13988
law 14004
subst 13991 13987 13924 14003 14005
spec 13967 13982 13968
subst 13986 13988 13925 14006 14007
* 1 13918
+ 13971 14009
* 5 13921
+ 13974 14011
= 14012 1
+ 13918 14009
+ 13921 14011
= 14015 13965
= 14011 1
+ 52 13730
+ 10135 13732
= 14019 1
+ 1 13730
+ 5 13732
= 14022 8
refl 14021
law 14024
subst 14023 13730 13453 13739 14025
+ 1 13732
= 14019 14027
refl 14018
law 14029
subst 14028 52 1 10196 14030
subst 14020 14021 13982 14026 14031
spec 10203 13648 10204
subst 14017 14018 13982 14032 14033
refl 14014
law 14035
subst 14016 14009 13982 14034 14036
+ 1 14011
= 14012 14038
= 13974 1
+ 12236 13771
+ 12236 13773
= 14042 1
+ 51 13771
+ 51 13773
= 14045 309
refl 14044
law 14047
subst 14046 13771 13648 13800 14048
= 14042 13804
refl 14041
law 14051
subst 14050 12236 51 12251 14052
subst 14043 14044 13918 14049 14053
spec 12258 13648 12259
subst 14040 14041 13918 14054 14055
refl 14010
law 14057
subst 14039 13971 13918 14056 14058
subst 14013 14014 13983 14037 14059
spec 10302 13918 13827
subst 13981 14010 13983 14060 14061
subst 13981 13983 13925 14008 14062
refl 13978
law 14064
subst 13980 13972 13925 14063 14065
+ 1 13975
= 13976 14067
refl 13973
law 14069
subst 14068 13971 13918 14056 14070
subst 13977 13978 13926 14066 14071
* 13920 1
+ 55 10300
= 14073 14074
spec 10303 309 10304
spec 14075 13918 14076
subst 13923 13973 13926 14072 14077
subst 13923 13926 13460 13970 14078
* 198 1
s 14080
* 13917 14081
* 13920 13450
= 14083 14073
= 13450 1
+ 13648 51
+ 13652 51
= 14087 1
+ 51 13444
+ 1 14089
spec 11572 13444 11574
+ 13444 51
+ 1 14092
+ 417 51
+ 5 14094
= 14095 8
= 13515 13852
spec 15 13444 1673
spec 14097 51 14098
refl 14093
law 14100
subst 14096 14092 14089 14099 14101
spec 13688 51 13689
subst 14088 14093 14090 14102 14103
subst 14088 14090 13918 14091 14104
s 13648
= 1 14087
+ 13648 0
s 14108
+ 13652 0
s 14110
= 14111 198
add0 13648
law 14113
refl 14109
law 14115
subst 14112 14108 13648 14114 14116
addS 13648 0
law 14118
subst 14088 14109 14106 14117 14119
refl 14086
law 14121
subst 14107 14086 14106 14120 14122
= 13450 198
= 13449 1
* 309 1
* 10299 5
= 14127 1
+ 55 13444
+ 238 417
= 14130 13852
refl 14129
law 14132
subst 14131 55 1 10674 14133
spec 10302 1 13827
subst 14128 14129 13648 14134 14135
= 13449 64
refl 14080
law 14138
subst 14137 198 309 12722 14139
subst 14125 14126 13648 14136 14140
refl 14081
law 14142
subst 14124 14080 13648 14141 14143
subst 14085 14106 14086 14123 14144
subst 14085 14086 13918 14105 14145
refl 14082
law 14147
subst 14084 14081 13918 14146 14148
* 1 13450
= 13451 14150
s 198
= 6996 1
+ 309 51
+ 10299 51
= 14155 1
+ 51 12703
+ 51 12674
= 14158 309
refl 14157
law 14160
subst 14159 12703 309 12705 14161
spec 12116 51 12699
subst 14156 14157 13917 14162 14163
s 309
= 1 14155
+ 309 0
s 14167
+ 10299 0
s 14169
= 14170 198
add0 309
law 14172
refl 14168
law 14174
subst 14171 14167 309 14173 14175
addS 309 0
law 14177
subst 14156 14168 14165 14176 14178
refl 14154
law 14180
subst 14166 14154 14165 14179 14181
= 6996 198
refl 14152
law 14184
subst 14183 198 309 12722 14185
subst 14153 14165 14154 14182 14186
subst 14153 14154 13917 14164 14187
* 14152 14081
refl 14189
law 14190
subst 14151 14152 13917 14188 14191
subst 13452 14082 13919 14149 14192
subst 13452 13919 13460 14079 14193
subst 13452 13460 13463 13916 14194
subst 13447 198 5 13448 14195
mp 13440 13441 14196
intro 14197
mp 13437 1673 14198
intro 14199
gen 14200
mp 201 13430 14201
intro 14202
dne 14203
intro 14204
gen 14205
mp 425 13428 14206
intro 14207
spec 203 1 1673
= 0 1
imp 14210 89
imp 322 14211
spec 194 0 1673
spec 14212 1 14213
mp 322 14214 1673
subst 1634 1 0 1673 4711
mp 14210 14215 14216
intro 14217
mp 197 14209 14218
intro 14219
gen 14220
mp 416 14208 14221
intro 14222
imp 403 89
all 14224
= 8716 17
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 693 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
* 198 5
spec 393 14236 1673
spec 14235 17 14237
imp 701 89
all 14239
imp 14240 89
spec 14239 1 1673
imp 8723 701
* 458 1
+ 14244 5
= 14245 589
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 6479 14250
imp 14251 89
imp 14252 6488
all 14253
= 396 596
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 262 14259
imp 14260 89
= 596 264
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 262 14266
imp 14267 89
imp 14261 14268
all 14269
all 14270
spec 407 117 1673
spec 14271 17 14272
spec 14254 5 14273
spec 14243 1 14274
mp 403 14275 1673
mp 271 14242 14276
intro 14277
mp 14241 1673 14278
intro 14279
gen 14280
mp 14225 14238 14281
intro 14282
dne 14283
gen 14284
gen 14285
gen 14286
mp 414 14223 14287
intro 14288
mp 402 1673 8862
intro 14290
dne 14291
mp 262 1673 14292
mp 400 1673 1673
intro 14294
intro 14295
mp 402 1673 14296
intro 14297
dne 14298
spec 541 1 1673
= 1 8875
subst 14301 396 132 1673 8886
subst 3422 396 264 8887 14302
mp 265 14300 14303
intro 14304
mp 543 1673 14305
intro 14306
gen 14307
mp 399 14299 14308
intro 14309
dne 14310
mp 268 14293 14311
intro 14312
intro 14313
gen 14314
gen 14315
gen 14316
gen 14317
mp 408 14289 14318
intro 14319
= 382 173
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 380 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
imp 392 14330
all 14331
= 7 173
imp 14333 89
all 14334
imp 14335 89
+ 13431 5
= 14337 0
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 14336 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
ind 392
+ 58 0
= 14349 0
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 313 14354
imp 14355 89
spec 14345 0 1673
mp 313 1673 12640
* 198 0
+ 14359 0
= 14360 0
spec 14351 0 1673
* 6 0
+ 14363 0
= 14364 1
mul0 198
law 14366
add0 14359
law 14368
subst 14365 14359 0 14367 14369
mp 14361 14362 14370
intro 14371
mp 14353 14358 14372
intro 14373
mp 14356 14357 14374
intro 14375
mp 14347 14348 14376
+ 648 5
= 14378 376
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 11740 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
mp 386 1673 1673
intro 14389
intro 14390
mp 388 1673 14391
intro 14392
dne 14393
+ 8924 5
= 14395 638
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 11827 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
= 6 376
imp 14406 89
= 6693 638
imp 14408 89
all 14409
imp 14410 89
+ 648 173
= 14412 376
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 14411 14417
imp 14418 89
spec 14403 6 1673
imp 12673 89
= 6698 5
imp 14422 89
all 14423
imp 14424 89
imp 14421 14425
imp 5877 14426
spec 215 6 1673
spec 14427 376 14428
mp 8045 14429 1673
mp 14407 14430 1673
mp 14411 1673 14431
+ 381 6
= 14433 173
spec 14414 1 1673
+ 645 173
= 14436 1
s 382
s 8908
= 14439 198
refl 14438
law 14441
subst 14440 382 17 1673 14442
addS 381 5
law 14444
subst 14437 14438 173 14443 14445
mp 14434 14435 14446
intro 14447
mp 14416 14432 14448
intro 14449
mp 14419 14420 14450
intro 14451
mp 14405 1673 14452
intro 14453
+ 648 0
= 14455 376
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 9658 14460
imp 14461 89
spec 14403 0 1673
spec 313 117 1673
mp 9658 1673 14464
* 376 198
+ 14466 0
= 14467 173
spec 14457 198 1673
+ 9351 0
= 14470 1
+ 381 376
= 9192 1
+ 64 1
+ 64 173
= 14474 14475
= 1 638
= 1 173
refl 6
law 14479
subst 14478 6 376 1673 14480
refl 376
law 14482
subst 14477 376 6 14481 14483
+ 58 6
refl 14485
law 14486
subst 14476 6 376 14484 14487
subst 14473 14433 173 14446 14488
mulS 376 1
law 14490
add0 14466
law 14492
subst 14471 14466 14472 14491 14493
subst 14471 14472 173 14489 14494
mp 14468 14469 14495
intro 14496
mp 14459 14465 14497
intro 14498
mp 14462 14463 14499
intro 14500
mp 14405 1673 14501
intro 14502
mp 14407 14454 14503
intro 14504
dne 14505
mp 14405 1673 14506
intro 14507
gen 14508
mp 385 14394 14509
intro 14510
dne 14511
intro 14512
mp 388 1673 9082
intro 14514
dne 14515
mp 380 14513 14516
mp 14388 1673 14517
intro 14518
gen 14519
mp 391 1673 14520
intro 14521
dne 14522
intro 14523
gen 14524
mp 14332 14377 14525
gen 14526
mp 394 14320 14527
intro 14528
= 8 376
imp 14530 89
all 14531
imp 14532 89
imp 14533 361
imp 322 14534
all 14535
imp 14536 365
imp 14537 89
imp 14538 89
imp 322 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 373 14544
all 14545
imp 221 89
all 14547
imp 14548 89
imp 14549 361
imp 322 14550
all 14551
imp 14552 205
imp 14553 89
imp 14554 89
imp 322 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
ind 373
= 59 173
imp 14562 89
all 14563
imp 14564 89
imp 14549 14565
imp 322 14566
all 14567
imp 107 89
imp 14568 14569
imp 14570 89
imp 14571 89
imp 313 14572
imp 14573 89
spec 14558 198 1673
= 309 0
imp 14576 89
all 14577
imp 14578 89
spec 186 0 1673
imp 113 322
imp 318 14581
all 14582
spec 130 51 1673
spec 14583 1 14584
spec 14582 0 14585
mp 322 14586 1673
mp 14549 14587 1673
mp 14579 14580 14588
intro 14589
dne 14590
intro 14591
intro 14592
gen 14593
mp 14568 1673 14594
mp 107 14595 8698
intro 14596
mp 14571 14358 14597
intro 14598
mp 14574 14575 14599
intro 14600
mp 14560 14561 14601
= 8 638
imp 14603 89
all 14604
imp 14605 89
imp 14606 361
imp 322 14607
all 14608
imp 712 89
imp 14609 14610
imp 14611 89
imp 14612 89
imp 322 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
* 5 173
= 309 14619
imp 14620 89
all 14621
imp 14622 89
* 17 376
= 59 14624
imp 14625 89
all 14626
imp 14627 89
imp 14533 14628
imp 322 14629
all 14630
= 118 14619
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 14631 14636
imp 14637 89
imp 14638 89
imp 14623 14639
imp 14640 89
spec 14616 13894 1673
= 309 173
imp 14643 89
all 14644
imp 14645 89
spec 329 1 1673
spec 328 6 14647
mp 322 14648 1673
spec 313 5 1673
mp 14646 14649 14650
mp 14623 1673 14651
imp 14478 89
= 70 117
imp 14654 89
all 14655
imp 14656 89
= 70 153
imp 14658 89
all 14659
imp 14660 89
imp 14657 14661
spec 342 1 1673
spec 341 5 14663
spec 14662 173 14664
imp 441 493
imp 322 14666
spec 14667 1 1673
mp 322 14668 1673
spec 344 17 11950
spec 214 173 9448
mp 14533 14671 1673
mp 14653 14672 1673
mp 380 14670 14673
mp 357 14669 14674
mp 361 14665 14675
mp 14628 1673 14676
intro 14677
= 64 14619
spec 14626 5 1673
= 1369 14624
subst 1634 1 173 1673 4711
* 1 376
= 381 14683
spec 66 173 1673
spec 14684 5 14685
subst 14681 173 1 14682 14686
mp 14679 14680 14687
intro 14688
mp 14628 1673 14689
intro 14690
mp 14653 14678 14691
intro 14692
dne 14693
intro 14694
intro 14695
gen 14696
mp 14631 1673 14697
= 8 14619
imp 14699 89
all 14700
imp 14701 89
spec 7834 1 7835
spec 9603 13894 14703
mp 126 14704 1673
spec 352 1 1673
spec 351 6 14706
mp 14646 14707 14650
mp 14702 14705 14708
mp 14635 14698 14709
intro 14710
mp 14638 14652 14711
intro 14712
mp 14641 14642 14713
intro 14714
intro 14715
mp 126 1673 1673
intro 14717
intro 14718
mp 366 1673 14719
intro 14720
dne 14721
mp 126 14716 14722
intro 14723
mp 364 1673 1673
intro 14725
intro 14726
mp 366 1673 14727
intro 14728
dne 14729
mp 364 14724 14730
intro 14731
mp 367 1673 1673
intro 14733
intro 14734
mp 369 1673 14735
intro 14736
dne 14737
mp 367 14732 14738
intro 14739
mp 369 1673 8002
intro 14741
dne 14742
mp 322 14740 14743
intro 14744
mp 370 14745 1673
mp 14618 1673 14746
intro 14747
gen 14748
mp 372 1673 14749
intro 14750
dne 14751
intro 14752
gen 14753
mp 14546 14602 14754
gen 14755
mp 375 14529 14756
intro 14757
+ 10138 1
= 14759 69
imp 14760 89
all 14761
imp 14762 89
= 25 10138
imp 14764 89
all 14765
imp 14766 89
= 118 10943
imp 14768 89
all 14769
imp 14770 89
+ 10943 1
= 14772 5
imp 14773 89
all 14774
imp 14775 89
imp 14776 126
imp 14771 14777
spec 9604 10135 9605
spec 14778 59 14779
= 5 10135
spec 9455 10135 9456
= 1 10138
refl 10135
law 14784
subst 14783 10135 5 4713 14785
mp 14781 14782 14786
mp 14767 14780 14787
= 14772 153
imp 14789 89
all 14790
imp 14791 89
imp 322 14792
imp 11762 14793
= 152 3411
imp 14795 89
all 14796
imp 14797 89
imp 113 14798
imp 9650 14799
all 14800
+ 4118 1
= 14802 153
imp 14803 89
all 14804
imp 14805 89
imp 113 14806
imp 2295 14807
all 14808
all 14809
spec 162 5 1673
spec 14810 5 14811
spec 14801 51 14812
spec 14794 1 14813
mp 8037 14814 8039
mp 322 14815 1673
mp 14763 14788 14816
intro 14817
gen 14818
gen 14819
mp 353 14758 14820
intro 14821
+ 5018 1
= 14823 12674
imp 14824 89
all 14825
imp 14826 89
= 5073 18
imp 14828 89
all 14829
imp 14830 89
imp 14831 1319
all 14832
spec 171 5 1673
spec 14833 1 14834
spec 169 51 14835
= 174 12674
imp 14837 89
all 14838
imp 14839 89
= 14823 173
imp 14841 89
all 14842
imp 14843 89
+ 5023 1
= 14845 376
imp 14846 89
all 14847
imp 14848 89
= 14845 5
imp 14850 89
all 14851
imp 14852 89
imp 5877 14853
imp 14849 14854
+ 5060 1
= 14856 17
imp 14857 89
all 14858
imp 14859 89
= 14856 5
imp 14861 89
all 14862
imp 14863 89
imp 113 14864
imp 14860 14865
all 14866
spec 130 12674 1673
spec 14867 6 14868
spec 14855 12703 14869
= 12674 6
imp 12677 14853
spec 115 12674 1673
spec 14872 6 14873
subst 14478 6 10299 12692 14480
subst 12677 10299 6 14875 12675
mp 14871 14874 14876
mp 14844 14870 14877
= 7 12674
imp 14879 89
all 14880
imp 14881 89
= 742 173
imp 14883 89
all 14884
imp 14885 89
imp 191 5877
imp 14886 14887
spec 5890 198 5891
spec 14888 12703 14889
mp 178 14890 1673
= 198 12703
imp 12702 191
spec 115 198 1673
spec 14893 12703 14894
subst 12706 12703 309 12705 12720
subst 12702 309 12703 14896 12722
mp 14892 14895 14897
mp 14882 14891 14898
mp 14840 14878 14899
mp 14827 14836 14900
intro 14901
gen 14902
gen 14903
mp 346 14822 14904
intro 14905
= 1418 426
imp 14907 89
all 14908
imp 14909 89
* 117 64
= 14911 69
spec 14908 64 1673
* 132 3163
= 14914 1
* 331 5
* 3411 17
= 14917 1369
refl 14916
law 14919
subst 14918 331 17 1673 14920
= 1 14917
spec 4940 5 4941
subst 14922 14916 14911 14923 14920
subst 14915 14916 69 14921 14924
mp 14912 14913 14925
intro 14926
mp 14910 1673 14927
intro 14928
gen 14929
mp 334 1673 14930
intro 14931
dne 14932
intro 14933
gen 14934
gen 14935
gen 14936
mp 343 14906 14937
intro 14938
+ 12236 1
= 14940 69
imp 14941 89
all 14942
imp 14943 89
= 309 12236
imp 14945 89
all 14946
imp 14947 89
= 14940 5
imp 14949 89
all 14950
imp 14951 89
imp 14952 322
imp 14948 14953
spec 14583 12236 14584
spec 14954 59 14955
= 51 12236
imp 1722 322
spec 115 51 1673
spec 14958 12236 14959
= 1 12236
refl 12236
law 14962
subst 14961 12236 51 12251 14963
mp 14957 14960 14964
mp 14948 14956 14965
= 14940 153
imp 14967 89
all 14968
imp 14969 89
imp 322 14970
imp 570 14971
= 9669 3411
imp 14973 89
all 14974
imp 14975 89
imp 113 14976
imp 437 14977
all 14978
spec 9684 5 9685
spec 14979 51 14980
spec 14972 1 14981
mp 318 14982 1673
mp 322 14983 1673
mp 14944 14966 14984
intro 14985
intro 14986
gen 14987
gen 14988
mp 330 14939 14989
intro 14990
imp 102 313
spec 180 0 1673
spec 14992 1 14993
mp 102 14994 11722
gen 14995
mp 314 14991 14996
intro 14997
= 51 245
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 243 15003
imp 15004 89
= 51 264
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 262 15010
imp 15011 89
s 4078
+ 15013 1
= 15014 278
imp 15015 89
all 15016
imp 15017 89
+ 283 4078
= 51 15019
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 15018 15024
imp 15025 89
imp 15012 15026
imp 256 15027
all 15028
all 15029
imp 15005 89
imp 15030 15031
imp 15032 89
imp 15033 89
imp 15005 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
spec 305 51 1673
s 12236
= 237 15041
imp 15042 89
all 15043
imp 15044 89
* 1 15041
+ 15046 51
= 51 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15045 15052
imp 15053 89
* 173 51
s 15055
= 7 15056
imp 15057 89
all 15058
imp 15059 89
* 1 15056
+ 15061 5
= 51 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 15060 15067
imp 15068 89
s 4083
+ 15070 1
* 276 51
s 15072
= 15071 15073
imp 15074 89
all 15075
imp 15076 89
* 1 15073
+ 15078 4083
= 51 15079
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15077 15084
imp 15085 89
imp 15069 15086
imp 256 15087
all 15088
all 15089
imp 15054 89
imp 15090 15091
imp 15092 89
imp 15093 89
imp 15054 15094
imp 15095 89
spec 15037 51 1673
+ 236 0
= 15098 15041
spec 15043 0 1673
= 15098 1
+ 51 51
= 1 15041
= 15041 1
= 1 15102
= 15102 1
+ 51 0
s 15107
= 15108 198
add0 51
law 15110
refl 15108
law 15112
subst 15109 15107 51 15111 15113
addS 51 0
law 15115
subst 15106 15108 236 15114 15116
refl 15102
law 15118
subst 15105 15102 236 15117 15119
= 15041 198
refl 15041
law 15122
subst 15121 12236 51 12251 15123
subst 15104 236 15102 15120 15124
subst 15103 15041 15102 15125 15123
+ 15102 0
add0 15102
law 15128
= 15098 12708
refl 15098
law 15131
subst 15130 236 15102 15120 15132
subst 15101 15127 15102 15129 15133
subst 15101 15102 15041 15126 15134
mp 15099 15100 15135
intro 15136
mp 15045 1673 15137
* 0 15041
+ 15139 51
= 51 15140
spec 15049 0 1673
= 1 15140
= 15140 1
+ 0 51
spec 3 51 1673
= 15140 12703
= 15139 1
* 0 15102
spec 49 15102 1673
= 15139 48
refl 15139
law 15152
subst 15151 15041 15102 15125 15153
subst 15148 15149 0 15150 15154
refl 15140
law 15156
subst 15147 15139 0 15155 15157
subst 15144 15145 51 15146 15158
subst 15143 15140 51 15159 15157
mp 15141 15142 15160
intro 15161
mp 15051 15138 15162
intro 15163
mp 15054 1673 15164
mp 15090 1673 8101
mp 15054 15166 15164
intro 15167
mp 15093 15165 15168
intro 15169
mp 15096 15097 15170
intro 15171
mp 15039 15040 15172
intro 15173
gen 15174
mp 308 14998 15175
intro 15176
imp 122 89
= 226 225
= 225 4045
= 17 117
imp 15180 15181
imp 12645 15182
= 4045 226
imp 15184 1600
imp 1319 15185
all 15186
spec 231 5 1673
spec 15187 17 15188
spec 15183 1 15189
imp 14610 441
spec 211 17 1673
spec 15191 5 15192
mp 15178 15193 1673
mp 452 15190 15194
* 117 6
= 1 15196
refl 225
law 15198
subst 15197 225 226 1673 15199
mp 15179 15195 15200
subst 1623 5 17 15201 1735
mp 37 1673 15202
intro 15203
= 4045 225
imp 15205 5557
imp 137 15206
* 132 198
= 15208 226
imp 15209 1956
imp 2656 15210
all 15211
spec 231 17 1673
spec 15212 5 15213
spec 15207 1 15214
mp 122 15215 1673
mp 227 15216 1673
mp 37 1673 15217
intro 15218
mp 15178 15204 15219
intro 15220
dne 15221
intro 15222
gen 15223
gen 15224
gen 15225
mp 235 15177 15226
intro 15227
= 13894 0
= 132 133
= 1 10313
refl 4746
law 15232
subst 15231 4746 117 11107 15233
subst 15230 0 1 14216 15234
subst 2253 118 17 1673 15235
intro 15236
= 14474 0
= 10780 0
imp 15239 196
spec 223 64 1673
spec 15240 1 15241
+ 3163 5
= 15243 1
= 1 14619
mulS 1 5
law 15246
refl 13894
law 15248
subst 15245 13894 14474 15247 15249
subst 15244 13894 0 1673 15250
mp 15238 15242 15251
mp 196 15237 15252
intro 15253
+ 15196 13894
+ 15196 0
= 15255 15256
+ 1 14619
= 15258 12708
= 14619 0
imp 15259 15260
+ 1 14624
= 15262 13
= 14624 5
imp 15263 15264
all 15265
spec 46 13894 1673
spec 15266 0 15267
spec 15261 15196 15268
* 132 173
+ 15270 14619
= 15271 1
* 118 6
* 5072 173
= 15274 1
* 17 6
* 117 173
= 15277 1
+ 15270 0
= 1 15279
add0 15196
law 15281
refl 15256
law 15283
subst 15280 15256 15196 15282 15284
= 1 15270
refl 15196
law 15287
subst 15286 15196 15276 1673 15288
subst 15278 15196 15256 15285 15289
* 1 173
= 15274 15291
refl 15273
law 15293
subst 15292 118 17 1673 15294
subst 15275 15276 15256 15290 15295
+ 4083 117
+ 64 15297
+ 1 15298
= 1 15274
* 5019 10299
+ 5 132
* 15302 4990
= 15303 1
+ 1 64
+ 15305 15297
+ 12944 1
+ 5 10780
= 15307 15308
spec 22 64 10084
spec 15309 15297 15310
* 1 10299
* 117 10299
+ 15312 15313
* 5 4990
* 132 4990
+ 15315 15316
= 15317 1
+ 15305 15313
+ 12944 15316
= 15320 15307
= 15316 1
+ 117 4083
spec 10529 4083 10530
+ 10943 153
* 132 51
+ 15326 151
= 15327 1
+ 117 153
+ 132 151
= 15330 133
refl 15329
law 15332
subst 15331 153 4083 4099 15333
= 15327 13229
spec 53 117 1673
refl 15325
law 15337
subst 15335 10943 117 15336 15338
subst 15328 15329 15323 15334 15339
* 132 309
+ 15326 1418
= 15341 15342
spec 13014 51 13015
spec 15343 5 15344
subst 15322 15325 15323 15340 15345
subst 15322 15323 15297 15324 15346
refl 15319
law 15348
subst 15321 15313 15297 15347 15349
+ 1 15316
= 15317 15351
= 15315 1
+ 52 64
+ 10135 3163
+ 1 3163
= 15355 15356
refl 15354
law 15358
subst 15357 52 1 10196 15359
spec 10203 5 10204
subst 15353 15354 15305 15360 15361
refl 15314
law 15363
subst 15352 15312 15305 15362 15364
subst 15318 15319 15306 15350 15365
* 15302 1
+ 59 1418
= 15367 15368
spec 79 117 10214
spec 15369 10299 15370
subst 15304 15314 15306 15366 15371
subst 15304 15306 15299 15311 15372
* 5019 6
* 15302 173
= 15375 15367
refl 15374
law 15377
subst 15376 6 10299 12692 15378
spec 10529 1 10530
subst 15292 118 5019 15380 15294
subst 15275 15374 15301 15379 15381
subst 15275 15301 15299 15373 15382
subst 15300 15273 15299 15383 15294
+ 15297 15305
+ 4062 132
+ 15386 12944
= 15387 1
+ 64 117
+ 1 15389
+ 4083 15390
+ 3163 132
+ 5 15392
+ 4062 15393
= 15394 1
+ 4083 15389
+ 1 15396
+ 4062 15392
+ 5 15398
= 15399 8
+ 4062 10780
+ 3163 12102
= 15401 15402
spec 13121 64 13122
spec 15403 117 15404
refl 15397
law 15406
subst 15400 15396 15298 15405 15407
spec 13121 1 13122
spec 12104 15389 15409
subst 15395 15397 15299 15408 15410
+ 117 15305
+ 4083 15412
+ 132 12944
+ 4062 15414
= 15415 12102
= 15414 1
+ 117 64
+ 1 15418
+ 132 3163
+ 5 15420
= 15421 8
spec 10529 64 10530
refl 15419
law 15424
subst 15422 15418 15389 15423 15425
spec 5055 64 10549
subst 15417 15419 15390 15426 15427
refl 15413
law 15429
subst 15416 15412 15390 15428 15430
+ 15386 1
+ 4062 133
= 15432 15433
+ 874 5
+ 15435 1
= 15436 13117
all 15437
spec 23 4083 1673
spec 15438 117 15439
spec 15434 15305 15440
subst 15388 15413 15391 15431 15441
subst 15388 15391 15299 15411 15442
+ 15297 13894
+ 15386 14619
= 15445 15432
= 14619 1
= 14619 59
subst 15448 6 10299 12692 15249
subst 15447 15312 15305 15362 15449
refl 15444
law 15451
subst 15446 13894 15305 15450 15452
= 15271 15258
= 15270 1
= 15270 1418
subst 15456 6 10299 12692 15288
subst 15455 15313 15297 15347 15457
refl 15255
law 15459
subst 15454 15196 15297 15458 15460
subst 15272 15444 15385 15453 15461
subst 15272 15385 15299 15443 15462
subst 15272 15299 15273 15384 15463
subst 15272 15273 15256 15296 15464
mp 15257 15269 15465
mp 15229 15254 15466
mp 5557 1673 15467
intro 15468
gen 15469
mp 121 1673 15470
intro 15471
dne 15472
intro 15473
intro 15474
gen 15475
gen 15476
gen 15477
mp 232 15228 15478
intro 15479
+ 5 198
= 15481 0
= 198 0
imp 15482 15483
imp 222 15484
all 15485
= 12708 0
imp 15487 1458
ind 222
mp 15488 15489 2187
= 9 0
nz 8
law 15492
s 18
= 15494 1
+ 17 6
= 1 15496
addS 5 1
law 15498
refl 15481
law 15500
subst 15497 15481 9 15499 15501
subst 15495 15481 0 1673 15502
mp 15491 15493 15503
intro 15504
dne 15505
intro 15506
intro 15507
gen 15508
mp 15486 15490 15509
gen 15510
mp 224 15480 15511
intro 15512
spec 5890 1 5891
spec 11716 5 15514
spec 6977 1 6978
mp 113 15516 1673
mp 192 15517 1673
mp 191 15515 15518
mp 209 15519 1673
mp 8082 8083 15520
intro 15521
dne 15522
intro 15523
intro 15524
gen 15525
gen 15526
mp 220 15513 15527
intro 15528
mp 197 14209 1673
= 639 117
imp 15531 89
all 15532
imp 15533 89
spec 15532 1 1673
+ 638 5
= 15536 1
= 1 138
refl 140
law 15539
subst 15538 140 17 1673 15540
subst 1676 17 140 15541 5567
= 15536 133
+ 51 5019
+ 117 198
+ 132 6
= 1 15546
= 15546 1
+ 132 10299
= 15549 1
+ 51 5072
= 15551 309
refl 5051
law 15553
subst 15552 118 5019 15380 15554
+ 132 309
+ 51 133
= 15556 15557
spec 10541 51 10542
spec 15558 1 15559
subst 15550 5051 15544 15555 15560
= 15546 133
refl 15545
law 15563
subst 15562 198 309 12722 15564
subst 15548 5050 15544 15561 15565
subst 15547 15545 15544 15566 15564
+ 4992 1
+ 5048 5
= 15569 1
+ 5048 1
= 15571 15557
spec 12117 117 12118
spec 15572 1 15573
subst 15570 5051 15544 15555 15574
= 15536 13
refl 742
law 15577
subst 15576 376 4992 11117 15578
subst 15537 15568 15544 15575 15579
subst 15537 15544 15545 15567 15580
subst 15543 198 5 13448 15581
subst 15537 140 17 15542 15582
mp 11711 15535 15583
intro 15584
mp 15534 1673 15585
intro 15586
gen 15587
mp 201 15530 15588
intro 15589
dne 15590
mp 11714 1673 15591
intro 15592
= 117 118
subst 15594 0 1 14216 4752
subst 6172 25 5 1673 15595
mp 37 1673 15596
intro 15597
dne 15598
mp 11714 1673 15599
intro 15600
mp 197 15593 15601
intro 15602
dne 15603
mp 11714 1673 15604
intro 15605
gen 15606
mp 112 1673 15607
intro 15608
dne 15609
intro 15610
intro 15611
gen 15612
gen 15613
mp 216 15529 15614
intro 15615
imp 191 89
= 8 173
imp 15618 89
all 15619
imp 15620 89
imp 15617 15621
all 15622
imp 211 15623
all 15624
imp 102 89
imp 15626 14549
all 15627
ind 211
mp 102 1673 11722
intro 15630
dne 15631
intro 15632
gen 15633
mp 15628 15629 15634
= 25 376
imp 15636 89
all 15637
imp 15638 89
spec 180 1 1673
spec 179 17 15640
spec 15191 1 1673
= 639 6
imp 15643 89
all 15644
imp 15645 89
imp 712 15646
spec 180 17 1673
spec 15647 1 15648
mp 126 15649 1673
subst 5887 198 5 13448 15650
mp 11714 1673 15651
intro 15652
mp 365 15642 15653
mp 357 15641 15654
subst 14606 198 5 13448 15655
mp 15639 1673 15656
intro 15657
gen 15658
mp 201 15530 15659
intro 15660
dne 15661
mp 15621 1673 15662
intro 15663
spec 102 6 1673
subst 14533 0 1 14216 15665
mp 15621 1673 15666
intro 15667
mp 197 15664 15668
intro 15669
dne 15670
intro 15671
gen 15672
intro 15673
gen 15674
mp 15625 15635 15675
mp 212 15616 15676
intro 15677
imp 15483 89
= 6 198
imp 15680 89
all 15681
imp 15682 89
imp 15679 15683
imp 203 15684
all 15685
= 0 198
imp 15687 89
all 15688
imp 15689 89
imp 1471 15690
ind 203
dne 2947
intro 15693
mp 15691 15692 15694
= 198 198
spec 15681 1 1673
refl 198
law 15698
mp 15696 15697 15699
intro 15700
intro 15701
intro 15702
gen 15703
mp 15686 15695 15704
mp 204 15678 15705
intro 15706
mp 191 15515 1673
spec 115 1 1673
spec 114 5 15709
subst 1623 5 1 1673 1735
mp 1634 15710 15711
mp 209 15708 15712
mp 8082 8083 15713
intro 15714
intro 15715
gen 15716
gen 15717
mp 195 15707 15718
intro 15719
nz 1
law 15721
= 15481 12678
+ 1 6
= 15724 12708
= 6 0
imp 15725 15726
+ 1 173
= 15728 13
= 173 5
imp 15729 15730
all 15731
spec 46 198 1673
spec 15732 0 15733
spec 15727 5 15734
= 15496 1
= 1 4745
refl 12678
law 15738
subst 15737 12678 5 12682 15739
subst 12658 5 12678 15740 1673
+ 17 10299
= 15742 1
+ 17 309
= 15744 12667
spec 10383 51 10384
spec 15745 1 15746
subst 15743 11571 12655 12665 15747
= 15496 25
subst 15749 198 309 12722 15501
subst 15736 11570 12655 15748 15750
subst 15736 12655 7 12697 15751
subst 15736 7 12678 15741 15752
mp 15723 15735 15753
mp 15483 15722 15754
mp 89 1673 15755
intro 15756
gen 15757
mp 184 1673 15758
intro 15759
dne 15760
intro 15761
gen 15762
mp 187 15720 15763
intro 15764
spec 14884 1 1673
+ 376 5
= 15767 198
= 1 140
refl 25
law 15770
subst 15769 25 5 1673 15771
subst 1623 5 25 15772 1735
= 15767 1
+ 51 42
s 25
s 140
= 1 15777
= 15777 1
+ 42 51
+ 5 117
+ 15781 51
= 15782 1
+ 1 4990
spec 11572 17 11574
+ 1 5018
+ 5 5023
= 15787 8
refl 15786
law 15789
subst 15788 5018 4990 5022 15790
+ 15781 1
= 15792 10381
spec 22 17 10084
spec 15793 51 15794
subst 15783 15786 15784 15791 15795
subst 15783 15784 15775 15785 15796
s 42
= 1 15782
+ 42 0
s 15800
+ 15781 0
s 15802
= 15803 198
add0 42
law 15805
refl 15801
law 15807
subst 15804 15800 42 15806 15808
addS 42 0
law 15810
subst 15783 15801 15798 15809 15811
refl 15780
law 15813
subst 15799 15780 15798 15812 15814
= 15777 198
spec 5020 1 5021
refl 15776
law 15818
subst 15816 25 42 15817 15819
subst 15779 15798 15780 15815 15820
subst 15779 15780 15775 15797 15821
subst 15778 15776 15775 15822 15819
+ 4992 5
= 15824 1
+ 51 140
= 15826 309
refl 12667
law 15828
subst 15827 25 42 15817 15829
= 15568 5051
spec 12117 17 12118
spec 15831 1 15832
subst 15825 12667 15775 15830 15833
= 15767 13
refl 174
law 15836
subst 15835 173 4990 5038 15837
subst 15774 12666 15775 15834 15838
subst 15774 15775 15776 15823 15839
subst 15768 25 5 15773 15840
mp 175 15766 15841
intro 15842
mp 14886 1673 15843
intro 15844
gen 15845
mp 112 1673 15846
intro 15847
dne 15848
intro 15849
gen 15850
gen 15851
mp 181 15765 15852
intro 15853
spec 135 1 1673
+ 118 5
= 15856 18
= 5073 118
= 5072 117
imp 15858 15859
= 7533 8
= 7532 5
imp 15861 15862
all 15863
spec 40 118 1673
spec 15864 17 15865
spec 15860 5 15866
+ 5072 17
= 15868 1
+ 1 15781
+ 138 5
= 1 15871
= 15871 1
+ 4985 5
= 15874 1
+ 5 5019
spec 32 117 10399
+ 17 5072
= 15878 25
refl 10381
law 15880
subst 15879 118 5019 15380 15881
+ 4985 1
+ 17 133
= 15883 15884
spec 10042 117 10043
spec 15885 1 15886
subst 15875 10381 15876 15882 15887
subst 15875 15876 15870 15877 15888
= 15871 13
spec 10529 5 10530
refl 164
law 15892
subst 15890 140 15781 15891 15893
subst 15873 15792 15870 15889 15894
subst 15872 164 15870 15895 15893
+ 5019 5
+ 15302 17
= 15898 1
+ 1 140
+ 5 138
= 15901 8
refl 15900
law 15903
subst 15902 140 15781 15891 15904
+ 15302 1
= 15906 5054
spec 22 117 10084
spec 15907 5 15908
subst 15899 15900 15870 15905 15909
= 15868 42
refl 15856
law 15912
subst 15911 118 5019 15380 15913
subst 15869 15897 15870 15910 15914
subst 15869 15870 164 15896 15915
subst 15869 164 18 1673 15916
mp 15857 15867 15917
mp 119 15855 15918
intro 15919
mp 137 1673 15920
intro 15921
gen 15922
mp 167 1673 15923
intro 15924
dne 15925
intro 15926
gen 15927
gen 15928
gen 15929
mp 172 15854 15930
intro 15931
+ 1128 1
= 15933 151
imp 15934 89
all 15935
imp 15936 89
+ 4844 1
= 15938 1128
imp 15939 89
all 15940
imp 15941 89
+ 4083 1418
+ 1128 15943
= 15944 151
spec 15940 15943 1673
+ 4062 64
+ 4844 15947
= 15948 1048
= 1 9930
refl 552
law 15951
subst 15950 552 132 1673 15952
subst 8877 132 552 15953 8879
* 9930 5
+ 4062 15955
+ 4844 15956
* 9930 1
= 15957 15958
= 1 5072
refl 118
law 15961
subst 15960 118 17 1673 15962
subst 1676 17 118 15963 5567
= 15957 1
+ 4083 874
+ 4066 15966
+ 64 15967
* 552 118
* 9930 5072
= 1 15970
= 15970 1
+ 5 272
* 15973 5019
+ 17 589
* 15975 15302
= 15976 1
+ 64 4083
+ 4066 874
+ 15978 15979
+ 3163 4062
+ 927 6422
+ 15981 15982
= 15983 1
+ 4083 15979
+ 64 15985
+ 4062 15982
+ 3163 15987
= 15988 10780
+ 4062 10012
+ 927 12102
= 15990 15991
spec 13121 4066 13122
spec 15992 874 15993
refl 15986
law 15995
subst 15989 15985 15967 15994 15996
+ 15981 1
= 15998 15402
spec 10890 4083 10891
spec 15999 15979 16000
subst 15984 15986 15968 15997 16001
* 5 5019
* 272 5019
+ 16003 16004
* 17 15302
* 589 15302
+ 16006 16007
= 16008 1
+ 15978 16004
+ 15981 16007
= 16011 15998
= 16007 1
+ 1273 1128
+ 6298 4844
= 16015 1
+ 4066 1128
+ 927 4844
= 16018 10012
spec 10610 117 10611
refl 16017
law 16021
subst 16019 1128 874 16020 16022
+ 1 4844
= 16015 16024
refl 16014
law 16026
subst 16025 1273 4066 10612 16027
subst 16016 16017 15979 16023 16028
* 589 8
+ 6298 1544
= 16030 16031
* 596 8
* 596 5
+ 16034 1900
= 16033 16035
all 16036
spec 74 272 1673
spec 16037 1 16038
spec 16032 117 16039
subst 16013 16014 15979 16029 16040
refl 16010
law 16042
subst 16012 16004 15979 16041 16043
+ 1 16007
= 16008 16045
= 16006 1
+ 59 4083
+ 69 4062
= 16049 12966
refl 16048
law 16051
subst 16050 59 64 12162 16052
spec 10152 1 10153
spec 72 117 16054
subst 16047 16048 15978 16053 16055
refl 16005
law 16057
subst 16046 16003 15978 16056 16058
subst 16009 16010 15980 16044 16059
* 15975 1
+ 70 1544
= 16061 16062
* 140 1
+ 331 59
= 16064 16065
all 16066
spec 80 5 1673
spec 16067 272 16068
spec 16063 5019 16069
subst 15977 16005 15980 16060 16070
subst 15977 15980 15968 16002 16071
* 15973 118
* 15975 5072
= 16074 16061
refl 16073
law 16076
subst 16075 118 5019 15380 16077
* 1 5072
= 15970 16079
spec 10244 5 10245
refl 15969
law 16082
subst 16080 552 15973 16081 16083
subst 15972 16073 15974 16078 16084
subst 15972 15974 15968 16072 16085
subst 15971 15969 15968 16086 16083
+ 4066 4083
+ 64 16088
+ 874 16089
+ 927 4062
+ 3163 16091
+ 6422 16092
= 16093 1
+ 874 16088
+ 64 16095
+ 6422 16091
+ 3163 16097
= 16098 10780
= 16097 1
+ 874 4083
+ 4066 16101
+ 6422 4062
+ 927 16103
= 16104 10012
+ 6422 1
+ 1 6422
= 16106 16107
spec 15 874 1673
spec 16108 4083 16109
refl 16102
law 16111
subst 16105 16101 15966 16110 16112
+ 6422 10012
+ 927 16106
= 16114 16115
+ 6449 8
+ 6449 1
+ 5 16118
= 16117 16119
all 16120
spec 34 874 1673
spec 16121 4066 16122
spec 16116 4083 16123
subst 16100 16102 15967 16113 16124
refl 16096
law 16126
subst 16099 16095 15967 16125 16127
+ 6422 10780
+ 3163 16106
= 16129 16130
spec 16121 64 16122
spec 16131 16088 16132
subst 16094 16096 15968 16128 16133
* 552 1
+ 4083 16135
+ 874 16136
+ 6422 15956
= 16138 16106
= 15956 1
+ 64 4066
+ 4083 16141
+ 3163 927
+ 4062 16143
= 16144 1
+ 4083 4066
+ 64 16146
+ 4062 927
+ 3163 16148
= 16149 10780
spec 12967 4066 12968
refl 16147
law 16152
subst 16150 16146 16088 16151 16153
spec 15403 4066 15404
subst 16145 16147 16089 16154 16155
= 15956 12102
= 15955 1
* 15973 1
* 15975 5
= 16160 1
+ 59 1273
+ 69 6298
= 16163 1
+ 64 1273
+ 3163 6298
= 16166 10780
refl 16165
law 16168
subst 16167 1273 4066 10612 16169
= 16163 10616
refl 16162
law 16172
subst 16171 59 64 12162 16173
subst 16164 16165 16141 16170 16174
spec 16063 1 16069
subst 16161 16162 16141 16175 16176
= 15955 64
refl 16135
law 16179
subst 16178 552 15973 16081 16180
subst 16158 16159 16141 16177 16181
refl 16136
law 16183
subst 16157 16135 16141 16182 16184
subst 16140 16142 16089 16156 16185
refl 16137
law 16187
subst 16139 16136 16089 16186 16188
+ 1 15956
= 15957 16190
+ 1128 16136
refl 16192
law 16193
subst 16191 1128 874 16020 16194
subst 15965 16137 16090 16189 16195
subst 15965 16090 15968 16134 16196
subst 15965 15968 15969 16087 16197
subst 15959 118 17 15964 16198
subst 15949 552 132 15954 16199
mp 15945 15946 16200
intro 16201
mp 15942 1673 16202
intro 16203
gen 16204
mp 121 1673 16205
intro 16206
dne 16207
mp 15937 1673 16208
intro 16209
gen 16210
mp 136 1673 16211
intro 16212
dne 16213
intro 16214
intro 16215
gen 16216
gen 16217
gen 16218
gen 16219
mp 163 15932 16220
intro 16221
+ 4982 1
= 16223 138
imp 16224 89
all 16225
imp 16226 89
+ 1131 1
= 16228 4982
imp 16229 89
all 16230
imp 16231 89
+ 4982 8
= 16233 138
spec 16230 8 1673
+ 1131 18
= 16236 5019
+ 9930 1
= 16236 16238
= 16236 1
+ 5 5045
+ 1 16241
+ 552 118
+ 9930 5072
= 1 16244
= 16244 1
+ 15973 5019
+ 15975 15302
= 16248 1
+ 1 5045
+ 5 16250
spec 32 5045 10399
+ 272 5019
+ 5 16253
+ 589 15302
+ 17 16255
= 16256 25
= 16255 1
+ 1 4982
+ 5 1131
= 16260 8
spec 10244 117 10245
refl 16259
law 16263
subst 16261 4982 5045 16262 16264
+ 596 8
+ 5 1828
= 16266 16267
all 16268
spec 34 272 1673
spec 16269 1 16270
spec 5010 117 16271
subst 16258 16259 16250 16265 16272
refl 16254
law 16274
subst 16257 16253 16250 16273 16275
+ 15975 1
+ 17 1493
= 16277 16278
spec 10042 272 10043
spec 16279 5019 16280
subst 16249 16254 16251 16276 16281
subst 16249 16251 16242 16252 16282
+ 15973 118
+ 15975 5072
= 16285 16277
refl 16284
law 16287
subst 16286 118 5019 15380 16288
+ 1 5072
= 16244 16290
refl 16243
law 16292
subst 16291 552 15973 16081 16293
subst 16246 16284 16247 16289 16294
subst 16246 16247 16242 16283 16295
subst 16245 16243 16242 16296 16293
+ 5045 13
+ 132 589
+ 16299 10093
= 16300 1
+ 1 15973
+ 117 16302
+ 5 15975
+ 132 16304
= 16305 1
+ 117 15973
+ 1 16307
+ 132 15975
+ 5 16309
= 16310 8
+ 132 25
= 16312 15884
spec 10541 5 10542
spec 16313 272 16314
refl 16308
law 16316
subst 16311 16307 16241 16315 16317
spec 5055 15973 10549
subst 16306 16308 16242 16318 16319
+ 272 13
+ 117 16321
+ 589 10093
+ 132 16323
= 16324 133
= 16323 1
+ 1 552
+ 5 9930
= 16328 8
refl 16327
law 16330
subst 16329 552 15973 16081 16331
spec 5010 5 16271
subst 16326 16327 16302 16332 16333
refl 16322
law 16335
subst 16325 16321 16302 16334 16336
+ 16299 1
+ 132 1493
= 16338 16339
+ 552 1
= 16341 10538
all 16342
spec 23 117 1673
spec 16343 272 16344
spec 16340 13 16345
subst 16301 16322 16303 16337 16346
subst 16301 16303 16242 16320 16347
+ 5045 8
+ 16299 18
= 16350 16338
refl 16349
law 16352
subst 16351 8 13 10341 16353
+ 1 18
= 16236 16355
refl 16233
law 16357
subst 16356 4982 5045 16262 16358
subst 16240 16349 16298 16354 16359
subst 16240 16298 16242 16348 16360
subst 16240 16242 16243 16297 16361
subst 16239 118 17 15964 16362
subst 16237 552 132 15954 16363
mp 16234 16235 16364
intro 16365
mp 16232 1673 16366
intro 16367
gen 16368
mp 121 1673 16369
intro 16370
dne 16371
mp 16227 1673 16372
intro 16373
gen 16374
mp 136 1673 16375
intro 16376
dne 16377
intro 16378
intro 16379
gen 16380
gen 16381
gen 16382
gen 16383
mp 150 16222 16384
intro 16385
= 5053 17
spec 2293 8 1673
+ 272 18
= 16389 1
= 16389 13
= 1 7532
subst 16392 5072 117 1673 7654
refl 117
law 16394
subst 11905 117 5072 16393 16395
+ 1 15302
+ 7532 5
= 1 16398
= 16398 1
+ 7838 5
= 16401 1
+ 5 8910
spec 32 132 10399
+ 17 552
= 16405 25
spec 4999 1 5000
refl 5054
law 16408
subst 16406 133 8910 16407 16409
+ 7838 1
+ 17 1334
= 16411 16412
spec 10042 132 10043
spec 16413 1 16414
subst 16402 5054 16403 16410 16415
subst 16402 16403 16397 16404 16416
= 16398 13
spec 4999 5 5000
refl 5073
law 16420
subst 16418 5072 15302 16419 16421
subst 16400 15906 16397 16417 16422
subst 16399 5073 16397 16423 16421
+ 132 13
+ 272 10093
= 16426 1
+ 5 7532
= 16428 8
refl 16290
law 16430
subst 16429 5072 15302 16419 16431
spec 5011 1 5012
spec 10540 5 16433
subst 16427 16290 16397 16432 16434
= 16389 1334
refl 5053
law 16437
subst 16436 8 13 10341 16438
subst 16390 16425 16397 16435 16439
subst 16390 16397 5073 16424 16440
subst 16391 5072 117 16396 16441
subst 16390 118 17 15964 16442
mp 16387 16388 16443
intro 16444
mp 2295 1673 16445
intro 16446
gen 16447
mp 121 1673 16448
intro 16449
dne 16450
mp 1319 1673 16451
intro 16452
gen 16453
mp 121 1673 16454
intro 16455
dne 16456
intro 16457
intro 16458
gen 16459
gen 16460
gen 16461
mp 131 16386 16462
intro 16463
= 12678 1
spec 111 0 1673
= 4745 1
subst 16467 5 1 1673 12682
mp 16465 16466 16468
intro 16469
intro 16470
gen 16471
gen 16472
mp 116 16464 16473
intro 16474
= 12703 198
spec 105 51 1673
= 1 6
subst 16478 198 309 12722 15699
subst 12707 309 198 16479 12705
mp 16476 16477 16480
intro 16481
gen 16482
mp 108 16475 16483
intro 16484
spec 100 1 1673
spec 3 1 1673
mp 3 16486 16487
intro 16488
gen 16489
mp 103 16485 16490
intro 16491
= 12708 1
spec 95 0 1673
mp 16493 16494 12712
intro 16495
gen 16496
mp 98 16492 16497
intro 16498
spec 90 51 1673
mp 53 16500 10196
intro 16501
gen 16502
mp 93 16499 16503
intro 16504
* 69 198
* 17 226
= 16506 16507
imp 84 16508
all 16509
* 59 0
* 1 0
* 5 16512
= 16511 16513
ind 84
* 69 0
= 16516 1
* 5 0
* 17 0
= 16519 70
= 1 16518
mul0 1
law 16522
refl 16512
law 16524
subst 16521 16512 0 16523 16525
refl 16518
law 16527
subst 16520 0 16512 16526 16528
= 1 16519
mul0 5
law 16531
subst 16530 16518 0 16532 16528
subst 14210 16518 16513 16529 16533
mul0 59
law 16535
subst 16517 0 16513 16534 16536
mp 16514 16515 16537
* 426 6
= 16539 1
+ 82 69
* 426 5
+ 16542 426
= 16543 1
+ 83 69
+ 13370 426
= 16546 1
+ 59 5
* 17 16548
+ 69 17
* 117 16550
= 16551 331
= 1 15276
mulS 5 1
law 16554
refl 226
law 16556
subst 16553 226 16548 16555 16557
refl 16549
law 16559
subst 16552 16548 226 16558 16560
= 1 16551
+ 69 1
* 117 16563
+ 13370 331
= 16564 16565
spec 10956 59 10957
spec 16566 5 16567
subst 16562 16549 16545 16568 16560
subst 16547 16549 16507 16561 16569
= 16543 12461
refl 16541
law 16572
subst 16571 82 83 1673 16573
subst 16544 16545 16507 16570 16574
mulS 69 1
law 16576
subst 16540 16541 16507 16575 16577
intro 16578
gen 16579
mp 16510 16538 16580
gen 16581
gen 16582
mp 87 16505 16583
intro 16584
+ 117 17
* 16586 5
= 16587 1
* 1 18
* 5 16586
= 16590 1
+ 1369 64
+ 4083 3163
= 16593 1
+ 70 64
+ 153 3163
+ 153 1
= 16596 16597
spec 66 1 1673
spec 65 5 16599
refl 16595
law 16601
subst 16598 64 59 16600 16602
= 16593 15356
spec 65 17 16599
refl 16592
law 16606
subst 16604 1369 70 16605 16607
subst 16594 16595 77 16603 16608
* 5 118
+ 4083 59
= 16610 16611
spec 73 17 10188
spec 16612 5 16613
subst 16591 16592 77 16609 16614
* 16586 1
* 1 16586
= 16616 16617
spec 66 18 1673
spec 16618 1 16619
subst 16588 16589 77 16615 16620
gen 16621
gen 16622
gen 16623
mp 81 16585 16624
intro 16625
* 17 15481
+ 69 225
= 16627 16628
imp 72 16629
all 16630
* 5 12708
+ 59 16518
= 16632 16633
ind 72
* 17 12678
= 16636 1
= 69 1
+ 59 0
+ 69 0
= 16640 16563
refl 16639
law 16642
subst 16641 0 16518 16533 16643
= 1 16640
add0 59
law 16646
subst 16645 16639 59 16647 16643
subst 16638 16639 16633 16644 16648
= 16636 70
refl 16632
law 16651
subst 16650 12708 1 12712 16652
subst 16637 59 16633 16649 16653
mp 16634 16635 16654
* 117 15496
= 16656 1
* 17 9
* 117 15494
= 16659 1
+ 68 17
* 117 18
+ 16662 117
= 16663 1
+ 71 17
+ 426 153
+ 16666 117
= 16667 1
+ 70 17
+ 69 16669
+ 153 117
+ 426 16671
+ 426 1
= 16672 16673
mulS 17 1
law 16675
subst 15197 225 16669 16676 15199
refl 16670
law 16678
subst 16674 16669 225 16677 16679
+ 16666 1
+ 426 16597
= 16681 16682
+ 4060 5
+ 16684 1
+ 4060 8
= 16685 16686
all 16687
spec 23 69 1673
spec 16688 70 16689
spec 16683 17 16690
subst 16668 16670 16628 16680 16691
= 16663 5019
refl 16661
law 16694
subst 16693 68 71 1673 16695
subst 16664 16665 16628 16692 16696
mulS 17 8
law 16698
subst 16660 16661 16628 16697 16699
= 16656 331
refl 16627
law 16702
subst 16701 15481 9 15499 16703
subst 16657 16658 16628 16700 16704
intro 16705
gen 16706
mp 16631 16655 16707
gen 16708
gen 16709
mp 75 16626 16710
intro 16711
= 226 14236
imp 65 16713
all 16714
= 16512 48
ind 65
= 16518 1
* 0 5
= 1 16719
spec 49 1 1673
refl 48
law 16722
subst 16720 48 0 16721 16723
subst 16718 0 48 16724 16523
mp 16716 16717 16725
= 15276 1
= 16550 1
+ 64 5
* 6 17
= 1 16730
spec 62 1 1673
spec 61 5 16732
refl 14236
law 16734
subst 16731 14236 16729 16733 16735
= 16550 42
refl 16548
law 16738
subst 16737 59 64 1673 16739
subst 16728 16729 14236 16736 16740
subst 16727 16548 14236 16741 16555
intro 16742
gen 16743
mp 16715 16726 16744
gen 16745
mp 67 16712 16746
intro 16747
* 6 198
+ 226 198
= 16749 16750
imp 61 16751
all 16752
+ 16512 0
= 14359 16754
ind 61
= 14363 1
+ 16518 0
= 1 16758
add0 16512
law 16760
refl 16754
law 16762
subst 16759 16754 16512 16761 16763
subst 14210 16512 16754 16764 16526
subst 16757 0 16754 16765 14367
mp 16755 16756 16766
* 173 6
= 16768 1
+ 12931 173
= 16770 1
+ 60 6
+ 69 5
+ 16773 173
= 16774 1
+ 60 5
s 16776
+ 16773 17
s 16778
= 16779 1
+ 16548 1
s 16781
+ 16550 5
s 16783
= 16784 1
+ 16548 198
+ 16550 6
= 16787 15724
refl 16786
law 16789
subst 16788 16548 226 16558 16790
= 1 16787
addS 16548 1
law 16793
subst 16792 16786 16782 16794 16790
subst 16785 16786 16750 16791 16795
= 16779 198
+ 16773 1
+ 16563 5
= 16798 16799
+ 522 1
+ 16673 5
= 16801 16802
all 16803
spec 29 59 1673
spec 16804 1 16805
spec 16800 5 16806
refl 16777
law 16808
subst 16797 16776 16781 16807 16809
subst 16780 16782 16750 16796 16810
addS 60 5
law 16812
subst 16775 16777 16750 16811 16813
= 16770 15728
subst 16815 58 60 1673 14487
subst 16771 16772 16750 16814 16816
mulS 6 1
law 16818
subst 16769 14485 16750 16817 16819
intro 16820
gen 16821
mp 16753 16767 16822
gen 16823
mp 63 16748 16824
intro 16825
* 51 198
= 16827 198
imp 56 16828
all 16829
* 51 0
= 16831 0
ind 56
mul0 51
law 16834
mp 16832 16833 16835
* 51 6
= 16837 1
+ 55 51
+ 238 51
= 16840 1
+ 55 0
s 16842
+ 238 0
s 16844
= 16845 1
s 55
= 239 198
refl 16847
law 16849
subst 16848 55 1 1673 16850
= 16845 198
add0 55
law 16853
refl 16843
law 16855
subst 16852 16842 55 16854 16856
subst 16846 16847 198 16851 16857
addS 55 0
law 16859
subst 16841 16843 198 16858 16860
mulS 51 1
law 16862
subst 16838 16839 198 16861 16863
intro 16864
gen 16865
mp 16830 16836 16866
mp 57 16826 16867
intro 16868
= 10135 1
+ 16512 1
+ 16518 5
= 16872 1
= 16872 13
refl 16871
law 16875
subst 16874 16512 0 16523 16876
subst 16873 2 1 16487 16877
mulS 1 0
law 16879
subst 16870 16871 1 16878 16880
gen 16881
mp 54 16869 16882
intro 16883
* 0 198
= 16885 0
imp 49 16886
all 16887
* 0 0
= 16889 0
ind 49
mul0 0
law 16892
mp 16890 16891 16893
* 0 6
= 16895 1
+ 48 0
+ 16719 0
= 16898 1
add0 48
law 16900
subst 16899 48 0 1673 16901
mulS 0 1
law 16903
subst 16896 16897 0 16902 16904
intro 16905
gen 16906
mp 16888 16894 16907
mp 50 16884 16908
intro 16909
= 118 25
imp 16911 5557
= 133 8
imp 16913 1956
all 16914
spec 40 17 1673
spec 16915 5 16916
spec 16912 1 16917
= 140 1
= 15781 1
spec 14 5 12704
subst 16920 13 8 16921 1673
subst 16919 42 8 16922 15817
mp 36 16918 16923
intro 16924
gen 16925
gen 16926
gen 16927
mp 47 16910 16928
intro 16929
+ 17 198
= 16931 15481
imp 16932 37
imp 38 16933
all 16934
= 12678 12708
imp 16936 109
ind 38
subst 16467 12708 1 12712 1673
subst 1683 12678 1 16939 15740
intro 16940
mp 16937 16938 16941
= 15776 9
inj 25 8
law 16944
+ 117 6
= 16946 1
subst 16947 15481 9 15499 1673
= 1 16946
addS 17 1
law 16950
refl 16931
law 16952
subst 16949 16931 15776 16951 16953
subst 15779 16931 9 16948 16954
mp 16943 16945 16955
mp 36 1673 16956
intro 16957
intro 16958
gen 16959
mp 16935 16942 16960
gen 16961
gen 16962
mp 41 16930 16963
intro 16964
+ 117 18
= 16966 1
+ 16586 5
= 16968 1
+ 10093 1
+ 17 117
+ 16971 1
= 16972 10807
spec 10042 17 10043
spec 16973 1 16974
= 16968 13
spec 5020 5 5021
refl 19
law 16978
subst 16976 18 10093 16977 16979
subst 16969 16970 31 16975 16980
= 1 16968
+ 16586 1
= 16983 10806
spec 5075 5 5076
spec 16984 1 16985
subst 16982 19 20 16986 16979
subst 16967 19 31 16981 16987
gen 16988
gen 16989
gen 16990
mp 35 16965 16991
intro 16992
+ 17 13
+ 140 17
= 1 16995
spec 5075 1 5076
spec 10041 5 16997
refl 26
law 16999
subst 16996 26 16994 16998 17000
= 16966 118
refl 20
law 17003
subst 17002 8 13 10341 17004
subst 16967 16994 26 17001 17005
subst 16969 20 26 17006 16986
gen 17007
gen 17008
gen 17009
mp 30 16993 17010
intro 17011
+ 18 198
+ 17 15481
= 17013 17014
imp 21 17015
all 17016
+ 8 0
+ 5 12708
= 17018 17019
ind 21
+ 18 0
= 17022 1
= 18 25
= 1 12678
refl 12708
law 17026
subst 17025 12708 1 12712 17027
refl 8
law 17029
subst 17024 1 12708 17028 17030
add0 8
law 17032
subst 17023 8 17019 17031 17033
mp 17020 17021 17034
+ 16586 6
= 17036 1
s 19
s 16968
= 17039 1
s 20
s 16966
= 17042 1
+ 17 9
+ 117 15494
= 17045 118
refl 17044
law 17047
subst 17046 9 15481 15502 17048
= 1 17045
addS 17 8
law 17051
subst 17050 17044 17041 17052 17048
subst 17043 17044 17014 17049 17053
= 17039 198
refl 17038
law 17056
subst 17055 19 20 1673 17057
subst 17040 17041 17014 17054 17058
addS 18 1
law 17060
subst 17037 17038 17014 17059 17061
intro 17062
gen 17063
mp 17017 17035 17064
gen 17065
gen 17066
mp 24 17012 17067
intro 17068
= 15481 12650
imp 14 17070
all 17071
= 12708 2
ind 14
+ 0 5
= 1 17075
refl 2
law 17077
subst 17076 2 1 16487 17078
subst 16465 1 2 17079 12712
mp 17073 17074 17080
s 13
= 1 12653
spec 11 1 1673
spec 10 5 17084
subst 17083 12650 17082 17085 12724
= 15494 198
refl 9
law 17088
subst 17087 8 13 1673 17089
subst 15495 17082 12650 17086 17090
subst 15736 9 12650 17091 15499
intro 17092
gen 17093
mp 17072 17081 17094
gen 17095
mp 16 17069 17096
intro 17097
+ 6 198
s 15481
= 17099 17100
imp 10 17101
all 17102
+ 198 0
= 17104 12709
ind 10
+ 6 0
= 17107 1
subst 15680 1 12708 17028 15699
add0 198
law 17110
subst 17108 198 12709 17109 17111
mp 17105 17106 17112
+ 173 6
= 17114 1
s 7
s 12656
= 17117 1
s 9
s 15494
= 17120 198
refl 17119
law 17122
subst 17121 9 15481 15502 17123
= 17117 198
refl 17116
law 17126
subst 17125 7 9 1673 17127
subst 17118 17119 17100 17124 17128
addS 6 1
law 17130
subst 17115 17116 17100 17129 17131
intro 17132
gen 17133
mp 17103 17113 17134
gen 17135
mp 12 17098 17136
intro 17137
+ 0 198
= 17139 198
imp 3 17140
all 17141
+ 0 0
= 17143 0
ind 3
add0 0
law 17146
mp 17144 17145 17147
+ 0 6
= 17149 1
s 2
s 17075
= 17152 198
refl 17151
law 17154
subst 17153 2 1 1673 17155
addS 0 1
law 17157
subst 17150 17151 198 17156 17158
intro 17159
gen 17160
mp 17142 17148 17161
mp 4 17138 17162"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = n1) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = n1) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0)))))))) :=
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
