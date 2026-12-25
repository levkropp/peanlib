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
s 1
= 0 2
bot
imp 3 4
v n0
= 6 1
imp 7 4
s 2
+ 9 6
v n1
* 2 11
s 12
= 10 13
imp 14 4
all 15
imp 16 4
* 6 13
+ 18 2
= 0 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 17 24
imp 25 4
s 0
+ 27 6
v n7
= 28 29
imp 30 4
all 31
imp 32 4
s 11
+ 34 6
v n3
* 27 36
s 37
= 35 38
imp 39 4
all 40
imp 41 4
v n4
* 6 38
+ 44 11
= 43 45
imp 46 4
all 47
imp 48 4
imp 49 4
imp 42 50
imp 51 4
v n8
* 11 53
s 54
+ 55 6
s 27
* 57 36
s 58
= 56 59
imp 60 4
all 61
imp 62 4
* 6 59
+ 64 54
= 43 65
imp 66 4
all 67
imp 68 4
imp 69 4
imp 63 70
imp 71 4
imp 52 72
imp 33 73
all 74
all 75
s 36
+ 77 6
v n5
s 79
* 80 11
s 81
= 78 82
imp 83 4
all 84
imp 85 4
* 6 82
+ 87 36
= 0 88
imp 89 4
all 90
imp 91 4
imp 92 4
imp 86 93
imp 94 4
imp 95 4
imp 76 96
imp 97 4
imp 98 4
imp 26 99
imp 100 4
imp 101 4
all 102
imp 103 4
imp 104 4
all 105
imp 106 4
* 11 6
= 108 0
imp 109 4
all 110
imp 111 4
imp 107 112
all 113
+ 79 6
= 115 2
imp 116 4
all 117
imp 118 4
= 11 1
imp 119 120
= 0 1
imp 122 120
v n10
* 11 124
s 125
+ 126 6
= 127 59
imp 128 4
all 129
imp 130 4
+ 64 125
= 43 132
imp 133 4
all 134
imp 135 4
imp 136 4
imp 131 137
imp 138 4
imp 52 139
imp 33 140
all 141
all 142
imp 143 96
imp 144 4
imp 145 4
imp 26 146
imp 147 4
imp 148 4
all 149
imp 150 4
imp 151 4
all 152
imp 153 4
* 6 11
= 155 36
imp 156 4
imp 154 157
imp 158 4
imp 159 4
all 160
imp 161 4
= 10 79
imp 163 4
all 164
imp 165 4
imp 122 4
* 79 6
= 168 11
imp 169 4
all 170
imp 171 4
imp 172 4
imp 167 173
imp 166 174
imp 175 4
imp 162 176
imp 177 4
imp 178 4
imp 123 179
imp 180 4
imp 181 4
imp 121 182
imp 183 4
imp 184 4
all 185
imp 186 4
+ 36 6
= 188 11
imp 189 4
all 190
imp 191 4
imp 187 192
all 193
imp 114 194
imp 194 114
imp 196 4
imp 195 197
imp 198 4
imp 8 199
imp 5 200
all 201
all 202
all 203"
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
= 55 5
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
= 639 117
imp 1446 89
all 1447
imp 1448 89
s 151
+ 1450 1
= 1451 153
imp 1452 89
all 1453
imp 1454 89
imp 113 1455
imp 318 1456
imp 1449 1457
all 1458
all 1459
all 1460
all 1461
imp 1434 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 237 117
imp 1471 89
all 1472
imp 1473 89
imp 1047 361
all 1475
imp 1338 1405
imp 1269 1408
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1224 1278
imp 1238 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 1407 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 126
all 1497
imp 1476 1498
imp 1498 1476
imp 1500 89
imp 1499 1501
imp 1502 89
imp 197 1503
imp 1474 1504
all 1505
all 1506
all 1507
= 48 5
imp 1509 89
all 1510
imp 1511 89
imp 1512 196
all 1513
* 5 0
s 1515
+ 1516 1
= 1517 278
imp 1518 89
all 1519
imp 1520 89
+ 283 1515
= 132 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 271 1529
imp 870 1530
all 1531
all 1532
imp 1533 986
imp 1534 89
imp 1535 89
imp 252 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 196
all 1545
all 1546
imp 221 89
all 1548
imp 1549 89
imp 1550 196
all 1551
imp 1434 1406
all 1553
all 1554
all 1555
all 1556
hyp
imp 1173 1357
imp 1559 89
imp 1560 89
imp 252 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 361
all 1570
+ 589 1
= 1572 51
imp 1573 89
all 1574
imp 1575 89
imp 1576 1405
v n11
* 5 1578
s 1579
+ 1580 1
= 1581 278
imp 1582 89
all 1583
imp 1584 89
+ 283 1579
= 132 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 271 1593
imp 1001 1594
all 1595
all 1596
imp 1597 1036
imp 1598 89
imp 1599 89
imp 252 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 1408
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 237 589
imp 1614 89
all 1615
imp 1616 89
* 589 1
= 1618 5
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1224 1623
imp 1617 1624
imp 1625 89
imp 1613 1626
imp 1627 89
imp 1628 89
imp 1407 1629
imp 1630 89
imp 1631 89
imp 1577 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 712
all 1638
imp 1571 1639
imp 1639 1571
imp 1641 89
imp 1640 1642
imp 1643 89
imp 197 1644
imp 1417 1645
imp 1269 361
all 1647
+ 596 1
= 1649 51
imp 1650 89
all 1651
imp 1652 89
imp 1653 1405
v n12
* 5 1655
s 1656
+ 1657 1
= 1658 278
imp 1659 89
all 1660
imp 1661 89
+ 283 1656
= 132 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 271 1670
imp 1001 1671
all 1672
all 1673
imp 1674 1036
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
imp 1685 1408
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
= 237 596
imp 1691 89
all 1692
imp 1693 89
* 596 1
= 1695 5
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1224 1700
imp 1694 1701
imp 1702 89
imp 1690 1703
imp 1704 89
imp 1705 89
imp 1407 1706
imp 1707 89
imp 1708 89
imp 1654 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 126
all 1715
imp 1648 1716
imp 1716 1648
imp 1718 89
imp 1717 1719
imp 1720 89
imp 197 1721
imp 1238 1722
all 1723
spec 1507 17 1558
spec 1724 5 1725
spec 1646 1 1726
= 51 17
imp 1728 89
= 51 1
imp 1730 89
= 237 5
imp 1732 89
all 1733
imp 1734 89
imp 1731 1735
imp 322 1736
spec 215 51 1558
spec 1737 17 1738
= 0 17
imp 1740 89
= 2 117
imp 1742 89
all 1743
imp 1744 89
= 0 1
imp 1746 89
imp 1747 322
imp 102 1748
spec 215 0 1558
spec 1749 17 1750
spec 102 17 1558
mp 1745 1751 1752
refl 0
law 1754
subst 196 0 17 1558 1755
mp 1223 1558 1756
intro 1757
mp 1741 1753 1758
mp 570 1739 1759
= 17 51
refl 51
law 1762
subst 970 51 17 1558 1763
mp 1761 1558 1764
intro 1765
mp 1729 1760 1766
mp 1474 1727 1767
mp 197 1768 1558
mp 1503 1558 1769
intro 1770
imp 1405 89
= 17 198
imp 1773 89
all 1774
spec 203 5 1558
mp 1772 1776 1558
imp 1569 89
all 1778
imp 760 1255
all 1780
all 1781
imp 1782 854
imp 1783 89
imp 1784 89
imp 252 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
spec 912 117 1558
spec 1796 17 1797
= 48 117
imp 1799 89
all 1800
imp 1801 89
spec 1513 17 1558
= 174 1286
imp 1804 89
all 1805
imp 1806 89
imp 1807 1530
all 1808
all 1809
s 640
* 1811 5
s 1812
= 742 1813
imp 1814 89
all 1815
imp 1816 89
* 1 1813
+ 1818 117
= 17 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1826 89
imp 1810 1827
imp 1828 89
imp 1829 89
imp 252 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 196
spec 1546 5 1558
spec 1839 1 1840
imp 1807 292
all 1842
all 1843
= 639 1813
imp 1845 89
all 1846
imp 1847 89
+ 1818 132
= 17 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 1856 89
imp 1844 1857
imp 1858 89
imp 1859 89
imp 252 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 588 1255
all 1869
all 1870
* 376 5
s 1872
= 639 1873
imp 1874 89
all 1875
imp 1876 89
* 1 1873
+ 1878 132
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1877 1884
imp 1885 89
imp 1886 89
imp 1871 1887
imp 1888 89
imp 1889 89
imp 252 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
subst 1898 117 6 1558 1558
subst 1868 132 0 1558 1899
mp 1544 1841 1900
spec 1314 1 1558
mp 1569 1902 1558
subst 574 1 0 1901 1903
mp 1802 1803 1904
mp 1223 1558 1905
mp 89 1558 1906
intro 1907
gen 1908
mp 1779 1798 1909
intro 1910
dne 1911
mp 89 1558 1912
intro 1913
gen 1914
mp 1775 1777 1915
intro 1916
dne 1917
intro 1918
dne 1919
intro 1920
mp 1499 1558 1921
imp 1496 89
all 1923
imp 1637 89
all 1925
imp 1926 89
spec 1469 17 1558
spec 1927 1 1928
= 133 0
imp 1930 89
all 1931
imp 1932 89
spec 1551 117 1558
= 1334 5
imp 1935 89
all 1936
imp 1937 89
imp 1576 1223
imp 1170 1594
all 1940
all 1941
imp 1942 1357
imp 1943 89
imp 1944 89
imp 252 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
= 64 132
imp 1954 89
imp 1953 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1377 1623
imp 1617 1961
imp 1962 89
imp 1960 1963
imp 1964 89
imp 1965 89
imp 1341 1966
imp 1967 89
imp 1968 89
imp 1939 1969
imp 1970 89
imp 1971 1939
= 132 0
imp 1973 1405
= 64 272
imp 1975 89
imp 1685 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1973 89
imp 1982 1700
imp 1694 1983
imp 1984 89
imp 1981 1985
imp 1986 89
imp 1987 89
imp 1974 1988
imp 1989 89
imp 1990 89
imp 1654 1991
imp 1992 89
imp 1993 1654
all 1994
+ 767 1
= 1996 51
imp 1997 89
all 1998
imp 1999 89
imp 2000 1405
v n13
* 5 2002
s 2003
+ 2004 1
= 2005 278
imp 2006 89
all 2007
imp 2008 89
+ 283 2003
= 132 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 271 2017
imp 1001 2018
all 2019
all 2020
imp 2021 1036
imp 2022 89
imp 2023 89
imp 252 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 1408
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
= 237 767
imp 2038 89
all 2039
imp 2040 89
* 767 1
= 2042 5
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 1224 2047
imp 2041 2048
imp 2049 89
imp 2037 2050
imp 2051 89
imp 2052 89
imp 1407 2053
imp 2054 89
imp 2055 89
imp 2001 2056
imp 2057 89
imp 2058 2001
all 2059
all 2060
spec 1556 132 1558
spec 2061 17 2062
spec 1995 5 2063
spec 1972 1 2064
mp 1493 2065 1558
= 8 51
imp 2067 89
all 2068
imp 2069 89
= 1 272
refl 132
law 2072
subst 2071 132 0 1558 2073
spec 102 51 1558
subst 2070 0 132 2074 2075
mp 1338 2066 2076
imp 1971 89
all 2078
imp 2079 89
imp 1993 89
all 2081
imp 2082 89
imp 2083 1938
spec 2084 5 1558
spec 2078 1 1558
mp 1493 2086 1558
intro 2087
mp 2080 2085 2088
subst 1938 5 0 2077 2089
mp 1933 1934 2090
mp 1340 1558 2091
mp 89 1558 2092
intro 2093
gen 2094
mp 1495 1558 2095
intro 2096
dne 2097
mp 89 1558 2098
intro 2099
gen 2100
mp 1924 1929 2101
intro 2102
dne 2103
intro 2104
dne 2105
intro 2106
mp 1500 1922 2107
intro 2108
mp 1503 1558 2109
intro 2110
= 1 117
refl 17
law 2113
subst 2112 17 0 1558 2114
spec 102 1 1558
subst 209 0 17 2115 2116
intro 2117
gen 2118
intro 2119
mp 1499 1558 2120
= 1 5
imp 256 1017
all 2123
all 2124
imp 2125 958
imp 2126 89
imp 2127 89
imp 252 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 256 1105
all 2137
all 2138
imp 2139 958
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
imp 2150 970
spec 972 117 1558
spec 2151 1 2152
imp 588 1105
all 2154
all 2155
imp 2156 1887
imp 2157 89
imp 2158 89
imp 252 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
subst 2167 17 0 1558 1558
mp 2136 2153 2168
refl 1
law 2170
subst 2122 1 51 2169 2171
spec 92 5 1558
subst 493 51 1 2172 2173
intro 2174
gen 2175
intro 2176
mp 1500 2121 2177
intro 2178
mp 1503 1558 2179
intro 2180
mp 1772 2111 2181
intro 2182
dne 2183
mp 1503 1558 2184
intro 2185
mp 1224 1771 2186
intro 2187
dne 2188
intro 2189
intro 2190
gen 2191
gen 2192
gen 2193
intro 2194
mp 1404 1558 1558
intro 2196
mp 1425 1558 1558
intro 2198
intro 2199
mp 1427 1558 2200
intro 2201
dne 2202
mp 1425 2197 2203
intro 2204
mp 1413 1558 1558
intro 2206
intro 2207
mp 1427 1558 2208
intro 2209
dne 2210
mp 1413 2205 2211
intro 2212
mp 1428 1558 1558
intro 2214
intro 2215
mp 1430 1558 2216
intro 2217
dne 2218
mp 1428 2213 2219
intro 2220
mp 1407 1558 1558
intro 2222
intro 2223
mp 1430 1558 2224
intro 2225
dne 2226
mp 1407 2221 2227
intro 2228
mp 1431 1558 1558
intro 2230
intro 2231
mp 1433 1558 2232
intro 2233
dne 2234
mp 1431 2229 2235
intro 2236
mp 1406 1558 1558
intro 2238
intro 2239
mp 1433 1558 2240
intro 2241
dne 2242
mp 1406 2237 2243
intro 2244
mp 1434 2245 1558
intro 2246
intro 2247
gen 2248
gen 2249
gen 2250
gen 2251
mp 1557 2195 2252
intro 2253
spec 219 1 1558
spec 218 0 2255
mp 1550 2256 1558
mp 102 2257 2116
intro 2258
gen 2259
mp 1552 2254 2260
intro 2261
imp 1001 1530
all 2263
all 2264
imp 2265 1036
imp 2266 89
imp 2267 89
imp 252 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
* 1 0
= 5 2277
imp 2278 89
imp 2276 2279
imp 2280 89
imp 2281 89
all 2282
imp 1170 1530
all 2284
all 2285
imp 2286 1357
imp 2287 89
imp 2288 89
imp 252 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 2279
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 1838 2302
imp 2283 89
imp 1544 2304
all 2305
spec 1058 0 1558
spec 2306 5 2307
spec 2303 1 2308
mp 1544 2309 1558
= 17 1
mul0 1
law 2312
subst 2311 2277 0 2313 1558
intro 2314
mp 2278 1558 1558
intro 2316
intro 2317
mp 2280 1558 2318
intro 2319
dne 2320
mp 2278 2315 2321
intro 2322
mp 2276 1558 1558
intro 2324
intro 2325
mp 2280 1558 2326
intro 2327
dne 2328
mp 2276 2323 2329
intro 2330
mp 2281 2331 1558
mp 1405 1558 2332
intro 2333
gen 2334
mp 2283 2310 2335
intro 2336
dne 2337
intro 2338
gen 2339
gen 2340
mp 1547 2262 2341
intro 2342
spec 49 1 1558
* 0 5
= 1 2345
refl 48
law 2347
subst 2346 48 5 1558 2348
subst 2311 48 0 2344 2349
mp 1405 1558 2350
intro 2351
gen 2352
mp 1511 1558 2353
intro 2354
dne 2355
intro 2356
gen 2357
mp 1514 2343 2358
intro 2359
imp 1953 1954
all 2361
= 174 1239
imp 2363 89
all 2364
imp 2365 89
imp 2366 1594
all 2367
all 2368
s 767
* 2370 5
s 2371
= 742 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 117
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
imp 2385 89
imp 2369 2386
imp 2387 89
imp 2388 89
imp 252 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 445
all 2398
= 1334 117
imp 2400 89
all 2401
imp 2402 89
imp 2399 2403
imp 2403 2399
imp 2405 89
imp 2404 2406
imp 2407 89
imp 1623 2408
imp 2362 2409
imp 1377 2410
imp 1617 2411
imp 1685 1975
all 2413
= 174 1578
imp 2415 89
all 2416
imp 2417 89
imp 2418 1671
all 2419
all 2420
s 800
* 2422 5
s 2423
= 742 2424
imp 2425 89
all 2426
imp 2427 89
* 1 2424
+ 2429 117
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2428 2435
imp 2436 89
imp 2437 89
imp 2421 2438
imp 2439 89
imp 2440 89
imp 252 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
= 59 589
imp 2450 89
all 2451
imp 2452 89
imp 2449 2453
all 2454
= 1572 17
imp 2456 89
all 2457
imp 2458 89
imp 2455 2459
imp 2459 2455
imp 2461 89
imp 2460 2462
imp 2463 89
imp 1700 2464
imp 2414 2465
imp 1982 2466
imp 1694 2467
all 2468
imp 2032 1270
all 2470
= 174 1655
imp 2472 89
all 2473
imp 2474 89
imp 2475 2018
all 2476
all 2477
s 1239
* 2479 5
s 2480
= 742 2481
imp 2482 89
all 2483
imp 2484 89
* 1 2481
+ 2486 117
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2485 2492
imp 2493 89
imp 2494 89
imp 2478 2495
imp 2496 89
imp 2497 89
imp 252 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 574
all 2507
= 1649 17
imp 2509 89
all 2510
imp 2511 89
imp 2508 2512
imp 2512 2508
imp 2514 89
imp 2513 2515
imp 2516 89
imp 2047 2517
imp 2471 2518
imp 1224 2519
imp 2041 2520
all 2521
all 2522
= 237 800
imp 2524 89
all 2525
imp 2526 89
v n14
* 5 2528
s 2529
+ 2530 1
= 2531 278
imp 2532 89
all 2533
imp 2534 89
+ 283 2529
= 132 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2535 2541
imp 2542 89
imp 271 2543
imp 1001 2544
all 2545
all 2546
imp 2547 1036
imp 2548 89
imp 2549 89
imp 252 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 1270
all 2559
* 800 1
= 2561 5
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 1282 2544
all 2567
all 2568
imp 2569 1302
imp 2570 89
imp 2571 89
imp 252 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 574
all 2581
imp 2582 1319
imp 1319 2582
imp 2584 89
imp 2583 2585
imp 2586 89
imp 2566 2587
imp 2560 2588
imp 1224 2589
imp 2527 2590
all 2591
all 2592
all 2593
spec 1332 132 1558
spec 2594 117 2595
spec 2523 17 2596
spec 2469 5 2597
spec 2412 1 2598
mp 1238 2599 1558
mp 1224 2600 1558
imp 1971 2362
imp 1993 2414
all 2603
imp 2058 2471
all 2605
all 2606
spec 1439 132 1558
spec 2607 17 2608
spec 2604 5 2609
spec 2602 1 2610
mp 1493 2611 1558
mp 1272 2601 2612
imp 1971 1962
imp 1993 1984
all 2615
imp 2058 2049
all 2617
all 2618
spec 1444 132 1558
spec 2619 17 2620
spec 2616 5 2621
spec 2614 1 2622
mp 1493 2623 1558
mp 1238 2624 1558
mp 1224 2625 1558
mp 1278 2613 2626
mp 1320 1558 1558
intro 2628
intro 2629
mp 1323 2627 2630
intro 2631
dne 2632
mp 1315 2633 1558
mp 1319 1558 2634
intro 2635
gen 2636
mp 1495 1558 2637
intro 2638
dne 2639
intro 2640
gen 2641
intro 2642
mp 1499 1558 2643
imp 1569 493
all 2645
mp 1321 1558 1558
intro 2647
intro 2648
mp 1323 2627 2649
intro 2650
dne 2651
mp 1319 2652 2089
mp 1315 1558 2653
intro 2654
gen 2655
mp 1495 1558 2656
intro 2657
dne 2658
mp 2646 1558 2659
intro 2660
gen 2661
mp 1924 1929 2662
intro 2663
dne 2664
intro 2665
mp 1500 2644 2666
intro 2667
intro 2668
intro 2669
gen 2670
gen 2671
gen 2672
mp 1508 2360 2673
intro 2674
imp 1924 89
imp 456 2676
all 2677
all 2678
= 7 6
imp 2680 89
all 2681
imp 2682 89
= 7 173
imp 2684 89
all 2685
imp 2686 89
imp 2687 2676
imp 456 1927
all 2689
spec 2690 198 1558
spec 2688 1 2691
spec 97 198 1558
mp 2683 2692 2693
gen 2694
intro 2695
all 2688
imp 2678 2697
all 2698
= 7 0
imp 2700 89
all 2701
imp 2702 89
imp 2703 1468
all 2704
ind 2678
spec 186 1 1558
imp 102 191
imp 256 2708
= 742 17
imp 2710 89
all 2711
imp 2712 89
= 742 5
imp 2714 89
all 2715
imp 2716 89
imp 113 2717
imp 2713 2718
all 2719
spec 130 198 1558
spec 2720 0 2721
spec 2709 1 2722
mp 2703 2723 1558
mp 102 2724 2116
mp 185 2707 2725
intro 2726
dne 2727
intro 2728
gen 2729
mp 2705 2706 2730
= 118 51
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 921 89
= 0 0
imp 1404 2738
imp 1405 2738
= 64 17
imp 2741 89
imp 2150 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 1772 1423
imp 1417 2748
imp 2749 89
imp 2747 2750
imp 2751 89
imp 2752 89
imp 2740 2753
imp 2754 89
imp 2755 89
imp 2739 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
spec 1923 0 1558
imp 2735 2738
imp 196 2738
= 64 5
imp 2765 89
imp 2136 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 197 2737
imp 1474 2772
imp 2773 89
imp 2771 2774
imp 2775 89
imp 2776 89
imp 2764 2777
imp 2778 89
imp 2779 89
imp 2763 2780
imp 2781 89
spec 2759 1 1558
intro 1755
mp 2763 1558 2784
mp 2764 1558 2784
imp 256 850
all 2787
all 2788
imp 2789 296
imp 2790 89
imp 2791 89
imp 252 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 56 89
imp 2800 2801
imp 2802 89
spec 2769 51 1558
spec 307 17 1558
mp 2800 1558 2805
spec 56 1 1558
mp 56 2806 2807
intro 2808
mp 2803 2804 2809
intro 2810
mp 2771 1558 2811
intro 1558
intro 2813
mp 2773 2812 2814
intro 2815
mp 2776 2786 2816
intro 2817
mp 2779 2785 2818
intro 2819
mp 2782 2783 2820
intro 2821
mp 2761 2762 2822
intro 2823
mp 2676 1558 2824
intro 2825
imp 1340 1405
imp 1608 1955
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 1963
imp 2833 89
imp 2834 89
imp 2827 2835
imp 2836 89
imp 2837 89
imp 1577 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 1714 89
all 2847
imp 2848 89
imp 500 2849
spec 2850 1 1558
+ 239 1
= 2852 17
imp 2853 89
all 2854
imp 2855 89
= 7 239
imp 2857 89
all 2858
imp 2859 89
* 51 17
s 2861
= 174 2862
imp 2863 89
all 2864
imp 2865 89
+ 2862 1
= 2867 5
imp 2868 89
all 2869
imp 2870 89
imp 2871 191
imp 2866 2872
s 55
spec 2720 2874 2721
spec 2873 5 2875
= 198 2874
= 6 1
imp 2878 191
spec 115 198 1558
spec 2879 2874 2880
= 1 239
= 239 1
+ 1 51
spec 15 1 1558
spec 14 51 2885
+ 5 51
= 1 2887
= 2887 1
+ 1 0
s 2890
+ 5 0
s 2892
= 2893 198
add0 1
law 2895
refl 2891
law 2897
subst 2894 2890 1 2896 2898
addS 1 0
law 2900
subst 2889 2891 198 2899 2901
refl 2884
law 2903
subst 2888 2884 198 2902 2904
= 239 198
refl 2874
law 2907
subst 2906 55 1 2807 2908
subst 2883 198 2884 2905 2909
subst 2883 2884 309 2886 2910
subst 2882 2874 309 2911 2908
subst 2878 2884 309 2886 2905
subst 2878 309 2874 2912 2913
mp 2877 2881 2914
mp 2860 2876 2915
* 132 5
+ 2917 1
= 2918 17
imp 2919 89
all 2920
imp 2921 89
= 2852 2917
imp 2923 89
all 2924
imp 2925 89
* 272 17
= 2867 2927
imp 2928 89
all 2929
imp 2930 89
+ 2927 1
= 2932 5
imp 2933 89
all 2934
imp 2935 89
imp 2936 2871
imp 2931 2937
* 51 117
s 2939
+ 2940 1
= 2941 17
imp 2942 89
all 2943
imp 2944 89
= 2941 5
imp 2946 89
all 2947
imp 2948 89
imp 113 2949
imp 2945 2950
all 2951
spec 130 2874 1558
spec 2952 331 2953
spec 2938 5 2954
* 272 5
= 2867 2956
imp 2957 89
all 2958
imp 2959 89
imp 113 2960
imp 318 2961
imp 1238 2962
* 589 5
= 2867 2964
imp 2965 89
all 2966
imp 2967 89
imp 113 2968
imp 318 2969
imp 1617 2970
all 2971
= 2867 153
imp 2973 89
all 2974
imp 2975 89
imp 113 2976
imp 318 2977
imp 1474 2978
all 2979
all 2980
spec 1461 51 1558
spec 2981 117 2982
spec 2972 1 2983
spec 2963 1 2984
imp 1404 89
imp 1938 89
= 7 272
imp 2988 89
all 2989
imp 2990 89
imp 2987 2991
spec 636 117 1558
spec 2992 51 2993
mp 2986 2994 1558
mp 1417 2985 2995
spec 1749 1 1750
mp 102 2997 2116
= 1418 0
subst 2122 1 0 1558 2171
mul0 117
law 3001
subst 2999 0 1 3000 3002
= 1 2917
refl 331
law 3005
subst 3004 331 5 1558 3006
subst 2311 331 0 3003 3007
mp 1405 1558 3008
intro 3009
subst 196 0 1 1558 1755
mp 196 3010 3011
intro 3012
mp 1747 2998 3013
mp 322 2996 3014
spec 97 1 1558
mp 97 3015 3016
mp 2926 2955 3017
= 2917 1
imp 3019 2936
spec 115 331 1558
spec 3020 5 3021
mp 918 3022 1558
mp 2922 3018 3023
mp 2856 2916 3024
mp 456 2851 3025
imp 2083 89
all 3027
imp 3028 89
= 272 0
imp 3030 1405
= 64 589
imp 3032 89
imp 2032 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3030 89
imp 3039 2047
imp 2041 3040
imp 3041 89
imp 3038 3042
imp 3043 89
imp 3044 89
imp 3031 3045
imp 3046 89
imp 3047 89
imp 2001 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
+ 800 1
= 3057 51
imp 3058 89
all 3059
imp 3060 89
imp 3061 1405
= 589 0
imp 3063 1405
= 64 596
imp 3065 89
imp 2558 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3063 89
imp 3072 2566
imp 2527 3073
imp 3074 89
imp 3071 3075
imp 3076 89
imp 3077 89
imp 3064 3078
imp 3079 89
imp 3080 89
imp 3062 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
= 376 0
imp 2000 3090
imp 3030 3090
= 174 2422
imp 3093 89
all 3094
imp 3095 89
imp 3096 2018
all 3097
all 3098
s 1286
* 3100 5
s 3101
= 742 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 117
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 3115 89
imp 3099 3116
imp 3117 89
imp 3118 89
imp 252 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 3033
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 3042
imp 3133 89
imp 3134 89
imp 3092 3135
imp 3136 89
imp 3137 89
imp 3091 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
spec 3087 173 1558
= 173 0
imp 1653 3145
imp 1973 3145
= 174 2370
imp 3148 89
all 3149
imp 3150 89
imp 3151 1671
all 3152
all 3153
s 866
* 3155 5
s 3156
= 742 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 117
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
imp 3170 89
imp 3154 3171
imp 3172 89
imp 3173 89
imp 252 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
= 1369 272
imp 3183 89
imp 3182 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
= 1695 17
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 1982 3194
imp 1694 3195
imp 3196 89
imp 3189 3197
imp 3198 89
imp 3199 89
imp 3147 3200
imp 3201 89
imp 3202 89
imp 3146 3203
imp 3204 89
spec 3141 5 1558
mp 1653 1558 1558
intro 3207
dne 3208
intro 3209
mp 3146 1558 3210
mp 1973 1558 1558
intro 3212
dne 3213
intro 3214
mp 3147 1558 3215
imp 1807 1594
all 3217
all 3218
* 117 800
s 3220
+ 3221 1
= 3222 1813
imp 3223 89
all 3224
imp 3225 89
+ 1818 3220
= 17 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
imp 3234 89
imp 3219 3235
imp 3236 89
imp 3237 89
imp 252 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
* 1 589
* 3247 5
= 3248 132
imp 3249 89
imp 3246 3250
imp 3251 89
spec 3187 3247 1558
imp 1170 1671
all 3254
all 3255
imp 3256 1357
imp 3257 89
imp 3258 89
imp 252 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
* 117 1239
s 3268
+ 3269 1
= 3270 3157
imp 3271 89
all 3272
imp 3273 89
+ 3162 3268
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 3154 3283
imp 3284 89
imp 3285 89
imp 252 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3267 3294
imp 760 2018
all 3296
all 3297
imp 3298 854
imp 3299 89
imp 3300 89
imp 252 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 870 2018
all 3310
all 3311
* 117 1578
s 3313
+ 3314 1
= 3315 879
imp 3316 89
all 3317
imp 3318 89
+ 884 3313
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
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
imp 3309 3339
all 3340
spec 907 589 1558
spec 3341 17 3342
spec 3295 1 3343
mp 1608 3344 1558
mp 3246 1558 3345
* 835 17
= 3347 1
* 589 64
* 5 17
* 596 3350
= 3351 1
* 589 117
= 3351 1695
refl 3349
law 3355
subst 3354 64 117 1558 3356
subst 3352 3353 132 1558 3357
* 1 927
= 1 3351
* 1 2964
* 596 17
* 5 3362
= 3363 59
* 1 596
= 1695 3365
spec 66 589 1558
spec 3366 5 3367
refl 3361
law 3369
subst 3364 2964 927 3368 3370
* 835 1
* 5 1695
= 3372 3373
spec 86 1 1558
spec 85 589 3375
spec 3374 5 3376
* 1618 5
* 596 5
* 3379 17
= 3380 1369
spec 3366 1 3367
refl 3378
law 3383
subst 3381 1618 3247 3382 3384
= 1 3380
* 3379 1
* 596 59
= 3387 3388
* 767 5
* 3390 1
* 767 59
= 3391 3392
all 3393
spec 86 589 1558
spec 3394 1 3395
spec 3389 5 3396
subst 3386 3378 3349 3397 3384
subst 3352 3378 3248 3385 3398
subst 3352 3248 3361 3377 3399
subst 3352 3361 3359 3371 3400
subst 3360 3349 3359 3401 3356
subst 3348 3361 3359 3371 3377
subst 3348 3359 3349 3402 3403
subst 3348 3349 132 3358 3404
mp 3249 3346 3405
intro 3406
mp 3252 3253 3407
intro 3408
mp 3189 1558 3409
mp 1694 1558 1558
= 272 1
= 1695 0
= 1 132
refl 117
law 3415
subst 3414 117 0 1558 3416
mul0 589
law 3418
subst 3413 0 117 3417 3419
* 596 132
= 1 3421
refl 3353
law 3423
subst 3422 3353 132 1558 3424
subst 3412 3353 0 3420 3425
mp 1973 1558 3426
intro 3427
mp 1377 3411 3428
intro 3429
intro 3430
mp 3196 3410 3431
intro 3432
mp 3199 3216 3433
intro 3434
mp 3202 3211 3435
intro 3436
mp 3205 3206 3437
intro 3438
mp 3143 3144 3439
intro 3440
intro 3441
mp 1270 1558 1558
intro 3443
intro 3444
mp 1609 1558 3445
intro 3446
dne 3447
mp 1270 3442 3448
intro 3449
mp 1608 1558 1558
intro 3451
intro 3452
mp 1609 1558 3453
intro 3454
dne 3455
mp 1608 3450 3456
intro 3457
mp 1610 3458 1558
mp 3089 1558 3459
intro 3460
gen 3461
mp 1612 1558 3462
intro 3463
dne 3464
intro 3465
mp 1625 1558 1558
intro 3467
intro 3468
mp 1627 1558 3469
intro 3470
dne 3471
mp 1625 3466 3472
intro 3473
mp 1613 1558 1558
intro 3475
intro 3476
mp 1627 1558 3477
intro 3478
dne 3479
mp 1613 3474 3480
intro 3481
mp 1628 1558 1558
intro 3483
intro 3484
mp 1630 1558 3485
intro 3486
dne 3487
mp 1628 3482 3488
intro 3489
mp 1630 1558 2224
intro 3491
dne 3492
mp 1407 3490 3493
intro 3494
mp 1631 1558 1558
intro 3496
intro 3497
mp 1633 1558 3498
intro 3499
dne 3500
mp 1631 3495 3501
intro 3502
mp 1577 1558 1558
intro 3504
intro 3505
mp 1633 1558 3506
intro 3507
dne 3508
mp 1577 3503 3509
intro 3510
mp 1634 3511 1558
mp 3056 1558 3512
intro 3513
gen 3514
mp 1636 1558 3515
intro 3516
dne 3517
mp 3029 1558 3518
intro 3519
gen 3520
mp 1926 3026 3521
intro 3522
dne 3523
mp 2846 1558 3524
intro 3525
gen 3526
mp 920 1558 3527
intro 3528
dne 3529
mp 2676 1558 3530
intro 3531
mp 2737 2826 3532
intro 3533
dne 3534
mp 2676 1558 3535
intro 3536
mp 196 1558 1558
intro 3538
dne 3539
intro 3540
intro 3541
mp 2773 2812 3542
intro 3543
mp 2776 2786 3544
intro 3545
mp 2779 2785 3546
intro 3547
mp 2782 2783 3548
intro 3549
mp 2761 2762 3550
intro 3551
mp 2676 1558 3552
intro 3553
mp 197 3537 3554
intro 3555
dne 3556
mp 2676 1558 3557
intro 3558
= 237 51
imp 3560 89
all 3561
imp 3562 89
spec 186 51 1558
imp 712 1735
imp 1417 3565
= 237 17
imp 3567 89
all 3568
imp 3569 89
imp 113 1735
imp 3570 3571
all 3572
spec 130 236 1558
spec 3573 17 3574
spec 3566 51 3575
mp 1474 3576 1558
mp 2735 3577 1558
mp 3563 3564 3578
intro 3579
dne 3580
intro 3581
intro 3582
mp 2773 2812 3583
intro 3584
mp 2776 2786 3585
intro 3586
mp 2779 2785 3587
intro 3588
mp 2782 2783 3589
intro 3590
mp 2761 2762 3591
intro 3592
mp 2676 1558 3593
intro 3594
mp 2736 3559 3595
intro 3596
dne 3597
intro 3598
= 7 132
imp 3600 89
all 3601
imp 3602 89
imp 3603 2849
spec 3604 1 1558
imp 126 191
imp 817 3606
spec 2720 5 2721
spec 3607 17 3608
mp 456 3609 1558
= 742 6
imp 3611 89
all 3612
imp 3613 89
imp 3614 126
spec 345 5 1558
spec 3615 17 3616
mp 663 3617 1558
mp 452 3610 3618
mp 500 3605 3619
intro 3620
gen 3621
mp 2690 3599 3622
intro 3623
gen 3624
intro 3625
gen 3626
mp 2699 2731 3627
mp 2679 2696 3628
gen 3629
mp 1470 2675 3630
intro 3631
* 638 17
+ 3633 1
= 3634 153
imp 3635 89
all 3636
imp 3637 89
= 1451 3633
imp 3639 89
all 3640
imp 3641 89
* 640 117
= 1130 3643
imp 3644 89
all 3645
imp 3646 89
+ 3643 1
= 3648 5
imp 3649 89
all 3650
imp 3651 89
= 1130 5
imp 3653 89
all 3654
imp 3655 89
imp 3652 3656
imp 3647 3657
* 589 132
s 3659
+ 3660 1
= 3661 17
imp 3662 89
all 3663
imp 3664 89
= 3661 5
imp 3666 89
all 3667
imp 3668 89
imp 113 3669
imp 3665 3670
all 3671
s 153
spec 130 3673 1558
spec 3672 1872 3674
spec 3658 70 3675
+ 151 51
+ 3677 1
= 3678 3633
imp 3679 89
all 3680
imp 3681 89
= 1451 3677
imp 3683 89
all 3684
imp 3685 89
+ 1128 51
= 1130 3687
imp 3688 89
all 3689
imp 3690 89
+ 3687 1
= 3692 5
imp 3693 89
all 3694
imp 3695 89
imp 3696 3656
imp 3691 3697
+ 153 51
spec 3672 3699 3674
spec 3698 1872 3700
= 3673 3699
= 1450 1
imp 3703 3656
spec 115 3673 1558
spec 3704 3699 3705
* 5 117
+ 51 3707
= 1 3677
= 3677 1
+ 3707 51
* 17 132
+ 3712 1
+ 1 3712
= 3713 3714
spec 15 3707 1558
spec 3715 51 3716
= 3677 2884
* 1 132
= 1418 3719
spec 66 117 1558
spec 3720 5 3721
refl 3699
law 3723
subst 3718 153 3707 3722 3724
subst 3710 3711 3708 3717 3725
subst 3709 3699 3708 3726 3724
s 3707
+ 3712 51
= 1 3729
= 3729 1
+ 3707 0
s 3732
+ 3712 0
s 3734
= 3735 198
add0 3707
law 3737
refl 3733
law 3739
subst 3736 3732 3707 3738 3740
addS 3707 0
law 3742
subst 3731 3733 3728 3741 3743
refl 3711
law 3745
subst 3730 3711 3728 3744 3746
= 1450 198
refl 3673
law 3749
subst 3748 153 3707 3722 3750
subst 3703 3728 3711 3747 3751
subst 3703 3711 3708 3717 3752
subst 3703 3708 3699 3727 3753
mp 3702 3706 3754
mp 3686 3701 3755
+ 151 17
+ 3757 1
= 3758 3633
imp 3759 89
all 3760
imp 3761 89
= 3678 3757
imp 3763 89
all 3764
imp 3765 89
+ 1128 117
= 3692 3767
imp 3768 89
all 3769
imp 3770 89
+ 3767 1
= 3772 5
imp 3773 89
all 3774
imp 3775 89
imp 3776 3696
imp 3771 3777
+ 3659 51
+ 3779 1
= 3780 17
imp 3781 89
all 3782
imp 3783 89
= 3780 5
imp 3785 89
all 3786
imp 3787 89
imp 113 3788
imp 3784 3789
all 3790
+ 153 5
spec 130 3699 1558
spec 3791 3792 3793
spec 3778 1872 3794
= 152 151
imp 3796 89
all 3797
imp 3798 89
+ 1128 1
= 3800 1128
imp 3801 89
all 3802
imp 3803 89
+ 1128 5
= 3692 3805
imp 3806 89
all 3807
imp 3808 89
imp 322 3809
imp 3804 3810
+ 3659 1
= 3812 3659
imp 3813 89
all 3814
imp 3815 89
+ 3659 17
+ 3817 1
+ 3659 5
= 3818 3819
imp 3820 89
all 3821
imp 3822 89
imp 113 3823
imp 3816 3824
all 3825
* 596 272
+ 3827 1
= 3828 117
imp 3829 89
all 3830
imp 3831 89
+ 3827 17
+ 3833 1
= 3834 140
imp 3835 89
all 3836
imp 3837 89
imp 113 3838
imp 3832 3839
all 3840
all 3841
spec 149 153 1558
spec 3842 153 3843
spec 3826 51 3844
spec 3811 5 3845
spec 97 153 1558
mp 3799 3846 3847
mp 318 3848 1558
mp 3766 3795 3849
= 3792 1872
= 3757 1
imp 3852 3776
spec 115 3792 1558
spec 3853 1872 3854
+ 5 3707
= 1 3633
= 3633 1
+ 51 117
* 3859 5
+ 51 132
* 3861 17
= 3862 1
+ 238 153
+ 2861 151
= 3865 1
+ 5 153
+ 17 151
= 3868 25
refl 3867
law 3870
subst 3869 153 3707 3722 3871
+ 1 151
= 3865 3873
spec 56 5 1558
refl 3864
law 3876
subst 3874 238 5 3875 3877
subst 3866 3867 3856 3872 3878
* 3861 1
+ 55 1418
= 3880 3881
+ 51 5
* 3883 1
+ 55 59
= 3884 3885
all 3886
spec 80 51 1558
spec 3887 117 3888
spec 3882 5 3889
subst 3863 3864 3856 3879 3890
= 3633 1369
= 638 1
+ 117 51
+ 1 132
= 133 3895
spec 15 117 1558
spec 3896 51 3897
+ 132 51
= 1 3899
= 3899 1
+ 117 0
s 3902
+ 132 0
s 3904
= 3905 198
add0 117
law 3907
refl 3903
law 3909
subst 3906 3902 117 3908 3910
addS 117 0
law 3912
subst 3901 3903 376 3911 3913
refl 3894
law 3915
subst 3900 3894 376 3914 3916
subst 3893 3894 3859 3898 3917
refl 1872
law 3919
subst 3892 376 3859 3918 3920
subst 3858 3860 3856 3891 3921
subst 3857 1872 3856 3922 3920
+ 3707 5
spec 3715 5 3716
= 3757 42
refl 3792
law 3927
subst 3926 153 3707 3722 3928
subst 3852 3924 3856 3925 3929
subst 3852 3856 1872 3923 3930
mp 3851 3855 3931
mp 3762 3850 3932
mp 3682 3756 3933
mp 3642 3676 3934
+ 640 1
= 3936 132
imp 3937 89
all 3938
imp 3939 89
= 3648 2917
imp 3941 89
all 3942
imp 3943 89
imp 126 3944
imp 3940 3945
+ 866 1
= 3947 272
imp 3948 89
all 3949
imp 3950 89
* 866 17
+ 3952 1
= 3953 2956
imp 3954 89
all 3955
imp 3956 89
imp 113 3957
imp 3951 3958
all 3959
+ 1286 1
= 3961 117
imp 3962 89
all 3963
imp 3964 89
* 1286 17
+ 3966 1
= 3967 153
imp 3968 89
all 3969
imp 3970 89
imp 113 3971
imp 3965 3972
all 3973
all 3974
spec 162 376 1558
spec 3975 17 3976
spec 3960 5 3977
spec 3946 1 3978
mp 1449 3979 1558
mp 113 3980 1558
mp 3638 3935 3981
intro 3982
intro 3983
intro 3984
gen 3985
gen 3986
gen 3987
gen 3988
mp 1462 3632 3989
intro 3990
mp 1417 1558 1558
mp 1224 3992 1558
intro 3993
mp 1425 3994 2203
intro 3995
mp 1413 3996 2211
intro 3997
mp 1428 3998 2219
intro 3999
mp 1407 4000 2227
intro 4001
mp 1431 4002 2235
intro 4003
mp 1406 4004 2243
intro 4005
mp 1434 4006 1558
intro 4007
intro 4008
intro 4009
gen 4010
gen 4011
gen 4012
gen 4013
mp 1445 3991 4014
intro 4015
imp 1576 1340
imp 1973 1340
imp 1282 1594
all 4019
all 4020
imp 4021 1302
imp 4022 89
imp 4023 89
imp 252 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
= 1048 272
imp 4033 89
imp 4032 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
= 1618 117
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 1982 4044
imp 1617 4045
imp 4046 89
imp 4039 4047
imp 4048 89
imp 4049 89
imp 4018 4050
imp 4051 89
imp 4052 89
imp 4017 4053
imp 4054 89
imp 1368 1370
imp 4055 4056
imp 1653 1973
imp 3030 1973
imp 2366 1671
all 4060
all 4061
imp 4062 2386
imp 4063 89
imp 4064 89
imp 252 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
= 1369 589
imp 4074 89
imp 4073 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 3039 3194
imp 1694 4081
imp 4082 89
imp 4080 4083
imp 4084 89
imp 4085 89
imp 4059 4086
imp 4087 89
imp 4088 89
imp 4058 4089
imp 4090 89
imp 4032 1975
imp 4091 4092
all 4093
imp 2000 1223
imp 3063 1223
imp 1170 2018
all 4097
all 4098
imp 4099 1357
imp 4100 89
imp 4101 89
imp 252 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
= 1369 596
imp 4111 89
imp 4110 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
= 2042 17
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 3072 4122
imp 2041 4123
imp 4124 89
imp 4117 4125
imp 4126 89
imp 4127 89
imp 4096 4128
imp 4129 89
imp 4130 89
imp 4095 4131
imp 4132 89
imp 1685 3032
imp 4133 4134
all 4135
all 4136
imp 3061 1223
imp 1170 2544
all 4139
all 4140
imp 4141 1357
imp 4142 89
imp 4143 89
imp 252 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 1371
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
= 2561 17
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 1377 4162
imp 2527 4163
imp 4164 89
imp 4157 4165
imp 4166 89
imp 4167 89
imp 1341 4168
imp 4169 89
imp 4170 89
imp 4138 4171
imp 4172 89
imp 4173 2470
all 4174
all 4175
all 4176
spec 1399 132 1558
spec 4177 117 4178
spec 4137 17 4179
spec 4094 5 4180
spec 4057 1 4181
mp 1393 4182 1558
mp 1214 4183 1558
intro 4184
gen 4185
intro 4186
gen 4187
gen 4188
gen 4189
gen 4190
mp 1440 4016 4191
intro 4192
= 3350 132
imp 1344 1189
imp 4195 89
imp 4196 89
imp 252 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
= 639 1288
imp 4206 89
all 4207
imp 4208 89
+ 1293 132
= 17 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 4217 89
imp 4021 4218
imp 4219 89
imp 4220 89
imp 252 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4032 109
imp 4229 4230
= 639 2372
imp 4232 89
all 4233
imp 4234 89
+ 2377 132
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 4062 4244
imp 4245 89
imp 4246 89
imp 252 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4073 109
imp 4255 4256
all 4257
imp 2021 1072
imp 4259 89
imp 4260 89
imp 252 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 2032 109
imp 4269 4270
all 4271
all 4272
spec 1088 272 1558
spec 4273 117 4274
spec 4258 1 4275
spec 4231 5 4276
mp 1368 4277 1558
mp 4205 4278 1558
subst 4033 1 5 4279 1558
intro 4280
mp 1370 1558 1558
intro 4282
intro 4283
mp 1372 1558 4284
intro 4285
dne 4286
mp 1370 4281 4287
intro 4288
mp 1368 1558 1558
intro 4290
intro 4291
mp 1372 1558 4292
intro 4293
dne 4294
mp 1368 4289 4295
intro 4296
mp 1373 4297 1558
mp 4194 1558 4298
intro 4299
gen 4300
mp 1375 1558 4301
intro 4302
dne 4303
intro 4304
mp 1384 1558 1558
intro 4306
intro 4307
mp 1386 1558 4308
intro 4309
dne 4310
mp 1384 4305 4311
intro 4312
mp 1376 1558 1558
intro 4314
intro 4315
mp 1386 1558 4316
intro 4317
dne 4318
mp 1376 4313 4319
intro 4320
mp 1387 1558 1558
intro 4322
intro 4323
mp 1389 1558 4324
intro 4325
dne 4326
mp 1387 4321 4327
intro 4328
mp 1341 1558 1558
intro 4330
intro 4331
mp 1389 1558 4332
intro 4333
dne 4334
mp 1341 4329 4335
intro 4336
mp 1390 1558 1558
intro 4338
intro 4339
mp 1392 1558 4340
intro 4341
dne 4342
mp 1390 4337 4343
intro 4344
mp 1339 1558 1558
intro 4346
intro 4347
mp 1392 1558 4348
intro 4349
dne 4350
mp 1339 4345 4351
intro 4352
mp 1393 4353 1558
intro 4354
intro 4355
gen 4356
gen 4357
gen 4358
gen 4359
gen 4360
mp 1400 4193 4361
intro 4362
imp 1269 89
all 4364
imp 760 1594
all 4366
all 4367
imp 4368 854
imp 4369 89
imp 4370 89
imp 252 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
spec 912 132 1558
spec 4382 5 4383
imp 2397 89
all 4385
imp 760 1671
all 4387
all 4388
imp 4389 854
imp 4390 89
imp 4391 89
imp 252 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
spec 912 272 1558
spec 4403 132 4404
* 17 596
* 4406 1
= 4407 272
imp 4408 89
all 4409
imp 4410 89
= 1695 117
imp 4412 89
all 4413
imp 4414 89
* 17 117
= 4407 4416
imp 4417 89
all 4418
imp 4419 89
* 117 767
* 4421 1
= 4422 153
imp 4423 89
all 4424
imp 4425 89
imp 4426 2046
imp 1224 4427
* 151 1
= 4429 2917
imp 4430 89
all 4431
imp 4432 89
imp 4433 917
imp 1377 4434
all 4435
spec 1233 5 1558
spec 4436 589 4437
spec 4428 17 4438
= 1048 0
= 1 17
refl 5
law 4442
subst 4441 5 0 1558 4443
spec 49 17 1558
subst 4440 0 5 4444 4445
= 1 4416
refl 3350
law 4448
subst 4447 3350 132 1558 4449
subst 3412 3350 0 4446 4450
mp 1973 1558 4451
intro 4452
mp 1772 4439 4453
= 4422 5
imp 4455 89
all 4456
imp 4457 89
subst 4458 132 3350 4450 1558
mp 4420 4454 4459
mp 4415 1558 4460
intro 4461
= 4407 5
imp 4463 89
all 4464
imp 4465 89
= 4422 17
imp 4467 89
all 4468
imp 4469 89
imp 917 4458
imp 4470 4471
* 132 800
* 4473 1
= 4474 17
imp 4475 89
all 4476
imp 4477 89
= 4474 5
imp 4479 89
all 4480
imp 4481 89
imp 917 4482
imp 4478 4483
all 4484
spec 925 927 1558
spec 4485 1 4486
spec 4472 132 4487
imp 3151 1594
all 4489
all 4490
s 4473
+ 4492 1
= 4493 3157
imp 4494 89
all 4495
imp 4496 89
+ 3162 4473
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
imp 4505 89
imp 4491 4506
imp 4507 89
imp 4508 89
imp 252 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
= 639 589
imp 4518 89
all 4519
imp 4520 89
= 3936 596
imp 4522 89
all 4523
imp 4524 89
imp 3096 1671
all 4526
all 4527
* 272 1239
s 4529
+ 4530 1
= 4531 3102
imp 4532 89
all 4533
imp 4534 89
+ 3107 4529
= 17 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 89
imp 4528 4544
imp 4545 89
imp 4546 89
imp 252 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 2449 4458
imp 4555 4556
imp 4525 4557
= 3947 767
imp 4559 89
all 4560
imp 4561 89
= 174 2479
imp 4563 89
all 4564
imp 4565 89
imp 4566 2018
all 4567
all 4568
s 2370
* 4570 5
s 4571
= 639 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 132
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
imp 4569 4586
imp 4587 89
imp 4588 89
imp 252 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 2506 917
imp 4597 4598
imp 4562 4599
all 4600
s 1578
= 174 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 2544
all 4607
all 4608
s 2422
* 4610 5
s 4611
= 639 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 132
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 89
imp 4609 4626
imp 4627 89
imp 4628 89
imp 252 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 2558 917
imp 4637 4638
imp 3965 4639
all 4640
all 4641
v n15
* 5 4643
s 4644
+ 4645 1
= 4646 278
imp 4647 89
all 4648
imp 4649 89
+ 283 4644
= 132 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4650 4656
imp 4657 89
imp 271 4658
imp 1170 4659
all 4660
all 4661
imp 4662 1189
imp 4663 89
imp 4664 89
imp 252 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 1001 4659
all 4674
all 4675
imp 4676 1036
imp 4677 89
imp 4678 89
imp 252 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 917
imp 4673 4688
imp 137 4689
all 4690
all 4691
all 4692
spec 1221 589 1558
spec 4693 376 4694
spec 4642 272 4695
spec 4601 927 4696
spec 4558 1 4697
= 1572 132
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
= 1649 5
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
= 7 596
imp 4709 89
all 4710
imp 4711 89
imp 4708 4712
spec 636 272 1558
spec 4713 117 4714
mp 4703 4715 1558
mp 4521 4698 4716
imp 1942 1189
imp 4718 89
imp 4719 89
imp 252 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 1282 1671
all 4729
all 4730
imp 4731 1302
imp 4732 89
imp 4733 89
imp 252 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
= 3270 3102
imp 4743 89
all 4744
imp 4745 89
+ 3107 3268
= 17 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
imp 4754 89
imp 4528 4755
imp 4756 89
imp 4757 89
imp 252 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4742 4766
spec 3341 117 3342
spec 4767 5 4768
mp 4728 4769 1558
mp 4517 4717 4770
mp 2397 4771 1558
mp 4466 4488 4772
spec 2454 1 1558
mp 2397 4774 1558
mp 445 4773 4775
mp 4411 4462 4776
intro 4777
imp 4742 4033
spec 4779 5 1558
mp 4728 4780 1558
mp 4194 4778 4781
mp 89 1558 4782
intro 4783
gen 4784
mp 4386 4405 4785
intro 4786
dne 4787
mp 89 1558 4788
intro 4789
gen 4790
mp 4365 4384 4791
intro 4792
dne 4793
intro 4794
dne 4795
intro 4796
mp 1320 1558 4797
imp 1953 89
all 4799
spec 4403 17 4404
= 70 272
imp 4802 89
all 4803
imp 4804 89
= 1418 17
imp 4806 89
all 4807
imp 4808 89
imp 917 1422
imp 4809 4810
all 4811
spec 925 5 1558
spec 4812 1 4813
spec 923 132 4814
imp 2369 4244
imp 4816 89
imp 4817 89
imp 252 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
= 1649 272
imp 4827 89
all 4828
imp 4829 89
= 3936 2424
imp 4831 89
all 4832
imp 4833 89
+ 2429 272
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4842 89
imp 2421 4843
imp 4844 89
imp 4845 89
imp 252 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4742 921
imp 4854 4855
imp 4830 4856
= 1996 589
imp 4858 89
all 4859
imp 4860 89
= 639 2481
imp 4862 89
all 4863
imp 4864 89
+ 2486 132
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4865 4871
imp 4872 89
imp 4873 89
imp 2478 4874
imp 4875 89
imp 4876 89
imp 252 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 2366 2018
all 4886
all 4887
imp 4888 2386
imp 4889 89
imp 4890 89
imp 252 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 917
imp 4885 4900
imp 4861 4901
all 4902
= 3057 117
imp 4904 89
all 4905
imp 4906 89
= 174 2002
imp 4908 89
all 4909
imp 4910 89
imp 4911 2544
all 4912
all 4913
* 4602 5
s 4915
= 639 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 132
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
imp 4929 89
imp 4914 4930
imp 4931 89
imp 4932 89
imp 252 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 4638
imp 4907 4942
all 4943
all 4944
spec 4693 272 4694
spec 4945 117 4946
spec 4903 5 4947
spec 4857 1 4948
mp 4702 4949 1558
mp 4826 4950 1558
mp 1953 4951 1558
mp 917 4815 4952
spec 443 17 1558
spec 4779 1 1558
mp 1953 4955 1558
mp 1370 4954 4956
intro 4957
mp 445 4953 4958
mp 4805 1558 4959
intro 4960
gen 4961
mp 4800 4801 4962
intro 4963
dne 4964
intro 4965
gen 4966
intro 4967
mp 1321 4798 4968
intro 4969
intro 4970
intro 4971
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
gen 4977
gen 4978
mp 1333 4363 4979
intro 4980
spec 333 1 1558
= 132 198
imp 4983 89
all 4984
spec 203 117 1558
mp 1377 4986 1558
= 153 17
* 153 198
= 4989 225
* 151 198
* 117 198
= 4991 4992
= 151 117
imp 4993 4994
* 1128 198
= 4996 226
= 1128 5
imp 4997 4998
all 4999
spec 234 153 1558
spec 5000 17 5001
spec 4995 1 5002
= 4429 331
* 151 272
= 5005 1
* 132 117
* 5007 5
* 272 132
* 5009 17
= 5010 1
* 1 272
= 1273 5012
spec 66 132 1558
spec 5013 17 5014
subst 5011 151 3712 5015 1558
* 117 132
* 5 5017
= 1 5010
* 5017 5
* 132 272
* 5021 17
= 5022 1
* 5 132
* 117 5024
* 17 272
* 132 5026
= 5027 1
* 3707 132
* 3712 1
* 17 1418
= 5030 5031
* 153 1
* 117 59
= 5033 5034
all 5035
spec 86 5 1558
spec 5036 117 5037
spec 5032 132 5038
* 153 132
= 5005 5012
refl 5040
law 5042
subst 5041 153 3707 3722 5043
= 1 5005
* 132 70
= 4429 5046
* 2956 1
* 272 59
= 5048 5049
all 5050
spec 86 117 1558
spec 5051 5 5052
spec 5047 132 5053
subst 5045 5040 5025 5054 5043
subst 5028 5040 5029 5044 5055
subst 5028 5029 5018 5039 5056
* 117 2917
* 132 2927
= 5059 1418
spec 5013 5 5014
refl 5058
law 5062
subst 5060 2917 5024 5061 5063
* 5021 1
* 132 1273
= 5065 5066
spec 5051 132 5052
spec 5067 5 5068
subst 5023 5058 5025 5064 5069
subst 5023 5025 5018 5057 5070
= 5010 1369
spec 5013 117 5014
refl 5008
law 5074
subst 5072 5007 5017 5073 5075
subst 5011 5020 5018 5071 5076
subst 5019 5008 5018 5077 5075
subst 5006 5029 5018 5039 5044
subst 5006 5018 5008 5078 5079
subst 5006 5008 3712 5016 5080
subst 5004 132 198 1558 5081
mp 4990 5003 5082
mp 4988 1558 5083
intro 5084
gen 5085
mp 4985 4987 5086
intro 5087
dne 5088
mp 914 4982 5089
intro 5090
mp 335 1558 5091
intro 5092
gen 5093
mp 1228 1558 5094
intro 5095
dne 5096
intro 5097
intro 5098
gen 5099
gen 5100
gen 5101
mp 1234 4981 5102
intro 5103
spec 4403 1 4404
= 1418 117
imp 5106 89
all 5107
imp 5108 89
= 3936 1288
imp 5110 89
all 5111
imp 5112 89
+ 1293 272
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 5121 89
imp 4021 5122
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
s 3353
+ 5134 1
= 5135 1288
imp 5136 89
all 5137
imp 5138 89
+ 1293 3353
= 17 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 5147 89
imp 4021 5148
imp 5149 89
imp 5150 89
imp 252 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
s 3421
+ 5160 1
= 5161 2372
imp 5162 89
all 5163
imp 5164 89
+ 2377 3421
= 17 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5165 5171
imp 5172 89
imp 5173 89
imp 4062 5174
imp 5175 89
imp 5176 89
imp 252 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 4073 3019
imp 5185 5186
imp 2418 2018
all 5188
all 5189
= 639 2424
imp 5191 89
all 5192
imp 5193 89
+ 2429 132
= 17 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 5194 5200
imp 5201 89
imp 5202 89
imp 5190 5203
imp 5204 89
imp 5205 89
imp 252 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5190 2438
imp 5215 89
imp 5216 89
imp 252 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 109
imp 5214 5226
all 5227
imp 2547 1072
imp 5229 89
imp 5230 89
imp 252 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 2558 109
imp 5239 5240
all 5241
all 5242
spec 1088 589 1558
spec 5243 132 5244
spec 5228 331 5245
spec 5187 17 5246
imp 588 1671
all 5248
all 5249
= 5161 1873
imp 5251 89
all 5252
imp 5253 89
+ 1878 3421
= 17 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 89
imp 5250 5263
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
+ 1578 596
= 174 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 1671
all 5280
all 5281
* 596 117
s 5283
+ 5284 1
+ 800 272
s 5286
* 5287 5
s 5288
= 5285 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 5283
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
imp 5302 89
imp 5282 5303
imp 5304 89
imp 5305 89
imp 252 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 1685 5314
+ 1655 589
= 174 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 2018
all 5321
all 5322
* 767 117
s 5324
+ 5325 1
+ 1239 132
s 5327
* 5328 5
s 5329
= 5326 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 5324
= 17 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
imp 5343 89
imp 5323 5344
imp 5345 89
imp 5346 89
imp 252 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 3309 5355
all 5356
= 3947 2372
imp 5358 89
all 5359
imp 5360 89
+ 2377 589
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 5369 89
imp 2369 5370
imp 5371 89
imp 5372 89
imp 252 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 760 2544
all 5382
all 5383
imp 5384 854
imp 5385 89
imp 5386 89
imp 252 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
+ 2002 589
= 174 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 2544
all 5401
all 5402
+ 1578 132
s 5404
* 5405 5
s 5406
= 1130 5407
imp 5408 89
all 5409
imp 5410 89
* 1 5407
+ 5412 1128
= 17 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5411 5418
imp 5419 89
imp 5420 89
imp 5403 5421
imp 5422 89
imp 5423 89
imp 252 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5395 5432
all 5433
all 5434
imp 2449 5435
imp 760 4659
all 5437
all 5438
imp 5439 854
imp 5440 89
imp 5441 89
imp 252 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 1124 4659
all 5451
all 5452
imp 5453 1148
imp 5454 89
imp 5455 89
imp 252 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5450 5464
all 5465
all 5466
imp 3309 5467
all 5468
spec 1165 589 1558
spec 5469 272 5470
spec 5436 117 5471
mp 5381 5472 1558
spec 5357 5 5473
spec 5315 1 5474
mp 4379 5475 1558
subst 5274 552 132 1558 5476
mp 5159 5247 5477
mp 5133 5478 1558
= 331 331
= 1418 2917
imp 5481 89
spec 5482 1 1558
mp 5480 5483 3006
intro 5484
subst 1277 331 17 5479 5485
mp 5109 1558 5486
intro 5487
gen 5488
mp 4381 5105 5489
intro 5490
dne 5491
mp 335 1558 5492
intro 5493
gen 5494
mp 136 1558 5495
intro 5496
dne 5497
intro 5498
intro 5499
intro 5500
gen 5501
gen 5502
gen 5503
gen 5504
gen 5505
mp 1222 5104 5506
intro 5507
imp 870 1105
all 5509
all 5510
imp 5511 986
imp 5512 89
imp 5513 89
imp 252 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
+ 767 866
= 174 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 1105
all 5528
all 5529
+ 589 638
s 5531
* 5532 5
s 5533
= 1130 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 1128
= 17 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5547 89
imp 5530 5548
imp 5549 89
imp 5550 89
imp 252 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5522 5559
all 5560
imp 1161 5561
all 5562
+ 596 0
= 174 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 1017
all 5569
all 5570
s 5007
+ 5572 1
+ 272 0
s 5574
* 5575 5
s 5576
= 5573 5577
imp 5578 89
all 5579
imp 5580 89
* 1 5577
+ 5582 5007
= 17 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5581 5588
imp 5589 89
imp 5590 89
imp 5571 5591
imp 5592 89
imp 5593 89
imp 252 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 2136 5602
all 5603
ind 1161
+ 767 0
= 174 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 1105
all 5611
all 5612
+ 589 0
s 5614
* 5615 5
s 5616
= 742 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 117
= 17 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
imp 5630 89
imp 5613 5631
imp 5632 89
imp 5633 89
imp 252 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 1 69
= 70 17
mp 2136 2153 1558
subst 2122 1 51 5645 2171
spec 53 5 1558
subst 5644 51 1 5646 5647
refl 59
law 5649
subst 5643 59 5 5648 5650
= 3936 1873
imp 5652 89
all 5653
imp 5654 89
+ 1878 272
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
imp 5663 89
imp 2156 5664
imp 5665 89
imp 5666 89
imp 252 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
+ 17 0
= 1 3902
add0 17
law 5678
refl 5676
law 5680
subst 5677 5676 17 5679 5681
subst 5675 17 5676 5682 1558
subst 5642 5 59 5651 5683
intro 5684
gen 5685
mp 5604 5605 5686
= 5 5012
imp 5688 89
imp 1269 5689
imp 5690 89
imp 5691 89
all 5692
imp 1807 1255
all 5694
all 5695
imp 5696 1827
imp 5697 89
imp 5698 89
imp 252 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
= 5 3247
imp 5708 89
imp 1953 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5707 5714
imp 870 1594
all 5716
all 5717
imp 5718 986
imp 5719 89
imp 5720 89
imp 252 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
= 5 3365
imp 5730 89
imp 1685 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5729 5736
all 5737
spec 1058 132 1558
spec 5738 5 5739
spec 5715 1 5740
mp 5522 5741 1558
+ 800 1286
= 174 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 1255
all 5748
all 5749
+ 596 640
s 5751
* 5752 5
s 5753
= 3661 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 3659
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5767 89
imp 5750 5768
imp 5769 89
imp 5770 89
imp 252 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
+ 1239 2370
= 174 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 1594
all 5785
all 5786
s 5523
* 5788 5
s 5789
= 742 5790
imp 5791 89
all 5792
imp 5793 89
* 1 5790
+ 5795 117
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5794 5801
imp 5802 89
imp 5803 89
imp 5787 5804
imp 5805 89
imp 5806 89
imp 252 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
* 331 272
* 2917 589
= 5817 1
* 117 5012
* 132 927
= 5820 1418
subst 4441 5 5012 1558 4443
refl 5819
law 5823
subst 5821 5012 5 5822 5824
* 1 874
= 1 5820
= 5820 1
* 1048 272
* 5024 1
* 5 1418
= 5830 5831
spec 85 117 3375
spec 5832 272 5833
= 5817 3247
spec 3720 1 3721
refl 5816
law 5837
subst 5835 331 1048 5836 5838
= 1 5817
* 2917 1
* 132 59
= 5841 5842
spec 5051 1 5052
spec 5843 272 5844
subst 5840 5816 5819 5845 5838
subst 5828 5816 5829 5839 5846
subst 5828 5829 5826 5834 5847
subst 5827 5819 5826 5848 5824
subst 5818 5829 5826 5834 5839
subst 5818 5826 5819 5849 5850
subst 5818 5819 153 5825 5851
imp 588 1594
all 5853
all 5854
* 3421 800
s 5856
+ 5857 1
= 5858 1873
imp 5859 89
all 5860
imp 5861 89
+ 1878 5856
= 17 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5862 5868
imp 5869 89
imp 5870 89
imp 5855 5871
imp 5872 89
imp 5873 89
imp 252 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
s 138
+ 132 173
+ 272 117
s 5885
= 5886 1
+ 17 132
+ 51 5888
+ 272 376
= 1 5890
= 5890 1
+ 51 17
+ 132 5893
+ 272 3859
= 5895 1
+ 51 138
+ 51 5885
= 5898 309
+ 1 272
= 1334 5900
spec 15 132 1558
spec 5901 17 5902
refl 5897
law 5904
subst 5899 138 5888 5903 5905
+ 272 309
+ 51 1334
= 5907 5908
+ 589 8
+ 5 1572
= 5910 5911
all 5912
spec 34 132 1558
spec 5913 51 5914
spec 5909 17 5915
subst 5896 5897 5889 5906 5916
= 5890 1334
= 376 1
+ 17 51
+ 1 117
= 118 5921
spec 15 17 1558
spec 5922 51 5923
= 1 3894
= 3894 1
s 5676
= 3903 198
refl 5927
law 5929
subst 5928 5676 17 5679 5930
addS 17 0
law 5932
subst 5926 5927 173 5931 5933
refl 5920
law 5935
subst 5925 5920 173 5934 5936
subst 5919 5920 5893 5924 5937
refl 5884
law 5939
subst 5918 173 5893 5938 5940
subst 5892 5894 5889 5917 5941
subst 5891 5884 5889 5942 5940
+ 5888 51
+ 117 272
+ 5945 51
= 5946 1
+ 17 3861
+ 117 309
+ 51 118
= 5949 5950
+ 132 8
+ 5 133
= 5952 5953
all 5954
spec 34 17 1558
spec 5955 51 5956
spec 5951 132 5957
+ 17 3899
+ 272 51
+ 117 5960
= 5961 118
spec 5901 51 5902
refl 5959
law 5964
subst 5962 3899 3861 5963 5965
+ 5945 1
+ 117 1334
= 5967 5968
+ 132 5
+ 5970 1
= 5971 5952
all 5972
spec 23 17 1558
spec 5973 132 5974
spec 5969 51 5975
subst 5947 5959 5948 5966 5976
subst 5947 5948 5889 5958 5977
s 5888
= 1 5946
+ 5888 0
s 5981
+ 5945 0
s 5983
= 5984 198
add0 5888
law 5986
refl 5982
law 5988
subst 5985 5981 5888 5987 5989
addS 5888 0
law 5991
subst 5947 5982 5979 5990 5992
refl 5944
law 5994
subst 5980 5944 5979 5993 5995
= 5886 198
refl 5883
law 5998
subst 5997 138 5888 5903 5999
subst 5887 5979 5944 5996 6000
subst 5887 5944 5889 5978 6001
subst 5887 5889 5884 5943 6002
+ 800 596
= 174 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 1255
all 6009
all 6010
+ 596 272
s 6012
* 6013 5
s 6014
= 5135 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 3353
= 17 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
imp 6028 89
imp 6011 6029
imp 6030 89
imp 6031 89
imp 252 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
+ 1239 767
= 174 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 1594
all 6046
all 6047
s 1120
* 6049 5
s 6050
= 742 6051
imp 6052 89
all 6053
imp 6054 89
* 1 6051
+ 6056 117
= 17 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6055 6062
imp 6063 89
imp 6064 89
imp 6048 6065
imp 6066 89
imp 6067 89
imp 252 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
s 6041
= 174 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 1594
all 6082
all 6083
s 6049
* 6085 5
s 6086
= 3222 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 3220
= 17 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
imp 6100 89
imp 6084 6101
imp 6102 89
imp 6103 89
imp 252 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6076 6112
imp 870 1671
all 6114
all 6115
= 3270 879
imp 6117 89
all 6118
imp 6119 89
+ 884 3268
= 17 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 89
imp 6116 6129
imp 6130 89
imp 6131 89
imp 252 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 4400 6140
all 6141
spec 907 272 1558
spec 6142 138 6143
spec 6113 331 6144
= 5285 6051
imp 6146 89
all 6147
imp 6148 89
+ 6056 5283
= 17 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6157 89
imp 6048 6158
imp 6159 89
imp 6160 89
imp 252 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 1953 6169
spec 6170 1 1558
mp 1269 6171 1558
mp 6040 6145 6172
subst 5882 5883 5884 6003 6173
subst 5815 5816 153 5852 6174
intro 6175
mp 5688 1558 1558
intro 6177
intro 6178
mp 5690 1558 6179
intro 6180
dne 6181
mp 5688 6176 6182
intro 6183
mp 1269 1558 1558
intro 6185
intro 6186
mp 5690 1558 6187
intro 6188
dne 6189
mp 1269 6184 6190
intro 6191
mp 5691 6192 1558
mp 5779 1558 6193
intro 6194
gen 6195
mp 5693 5742 6196
intro 6197
dne 6198
intro 6199
gen 6200
intro 6201
gen 6202
mp 5563 5687 6203
intro 6204
gen 6205
gen 6206
gen 6207
mp 1166 5508 6208
intro 6209
imp 1807 1017
all 6211
all 6212
imp 6213 1857
imp 6214 89
imp 6215 89
imp 252 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6213 1827
imp 6225 89
imp 6226 89
imp 252 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 109
imp 6224 6236
all 6237
all 6238
imp 1087 6239
all 6240
= 639 239
imp 6242 89
all 6243
imp 6244 89
+ 244 132
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 89
imp 2789 6254
imp 6255 89
imp 6256 89
imp 252 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 2789 958
imp 6266 89
imp 6267 89
imp 252 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 109
imp 6265 6277
all 6278
all 6279
ind 1087
imp 2136 970
spec 972 17 1558
spec 6282 1 6283
mp 6276 6284 1558
subst 2122 1 51 6285 2171
spec 6282 5 6283
mp 6265 6287 1558
subst 2311 51 1 6286 6288
intro 6289
intro 6290
gen 6291
gen 6292
mp 6280 6281 6293
= 17 3719
imp 6295 89
imp 1569 6296
imp 6297 89
imp 6298 89
all 6299
imp 3151 1105
all 6301
all 6302
imp 6303 3171
imp 6304 89
imp 6305 89
imp 252 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 1313 5689
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6314 6319
imp 870 1255
all 6321
all 6322
imp 6323 986
imp 6324 89
imp 6325 89
imp 252 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 1608 5709
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6334 6339
all 6340
spec 1058 117 1558
spec 6341 17 6342
spec 6320 5 6343
mp 6224 6344 1558
= 17 5012
imp 6346 89
imp 1313 6347
imp 6348 89
imp 6349 89
all 6350
= 639 3157
imp 6352 89
all 6353
imp 6354 89
+ 3162 132
= 17 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6363 89
imp 6303 6364
imp 6365 89
imp 6366 89
imp 252 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 3096 1255
all 6376
all 6377
imp 6378 3116
imp 6379 89
imp 6380 89
imp 252 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 2397 5709
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6389 6394
spec 5738 117 5739
spec 6395 5 6396
mp 6375 6397 1558
= 117 17
= 132 1
* 17 589
= 6401 1
mp 6346 1558 1558
intro 6403
intro 6404
mp 6348 1558 6405
intro 6406
dne 6407
subst 2112 17 5012 6408 2114
= 6401 3247
imp 1285 4218
imp 6411 89
imp 6412 89
imp 252 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
= 3936 2372
imp 6422 89
all 6423
imp 6424 89
+ 2377 272
= 17 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6425 6431
imp 6432 89
imp 6433 89
imp 2369 6434
imp 6435 89
imp 6436 89
imp 252 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 2397 2311
imp 6445 6446
imp 2421 5203
imp 6448 89
imp 6449 89
imp 252 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 2449 109
imp 6458 6459
all 6460
spec 6461 5 1558
spec 6447 1 6462
= 117 273
imp 6464 89
imp 6421 6465
mp 6421 1558 1558
intro 6467
intro 6468
mp 6466 1558 6469
intro 6470
dne 6471
mp 6421 6463 6472
mp 1313 1558 1558
intro 6474
intro 6475
mp 6348 1558 6476
intro 6477
dne 6478
mp 1313 6473 6479
refl 273
law 6481
subst 6410 5 1 6480 6482
subst 6402 5012 17 6409 6483
mp 6464 1558 1558
intro 6485
intro 6486
mp 6466 1558 6487
intro 6488
dne 6489
subst 6400 273 17 6484 6490
mp 6399 1558 6491
intro 6492
gen 6493
mp 6351 6398 6494
intro 6495
dne 6496
mp 37 1558 6497
intro 6498
gen 6499
mp 6300 6345 6500
intro 6501
dne 6502
intro 6503
intro 6504
gen 6505
gen 6506
intro 6507
gen 6508
mp 6241 6294 6509
gen 6510
mp 1089 6210 6511
intro 6512
imp 6300 89
= 117 5012
imp 6515 89
imp 1313 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
* 640 17
s 6522
= 7 6523
imp 6524 89
all 6525
imp 6526 89
* 1 6523
+ 6528 5
= 117 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6527 6534
imp 6535 89
imp 6536 89
all 6537
= 272 264
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 262 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
all 6548
spec 413 5 1558
spec 6549 1 6550
spec 411 117 6551
= 132 3247
imp 6553 89
imp 2397 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
spec 6557 1 1558
= 132 245
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 243 6565
imp 6566 89
= 589 264
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 262 6572
imp 6573 89
= 589 1097
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 1096 6579
imp 6580 89
imp 6574 6581
imp 1170 6582
all 6583
all 6584
= 174 1175
imp 6586 89
all 6587
imp 6588 89
+ 1180 17
= 132 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6589 6595
imp 6596 89
imp 6597 89
imp 6585 6598
imp 6599 89
imp 6600 89
imp 6567 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
spec 1311 17 1558
= 237 2862
imp 6608 89
all 6609
imp 6610 89
* 1 2862
+ 6612 51
= 117 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
* 276 132
s 6621
= 1004 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 1002
= 272 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
imp 824 6635
imp 1001 6636
all 6637
all 6638
imp 6639 6537
imp 6640 89
imp 6641 89
imp 6620 6642
imp 6643 89
spec 6604 5 1558
mp 6620 1558 1558
= 742 2370
imp 6647 89
all 6648
imp 6649 89
= 7 461
imp 6651 89
all 6652
imp 6653 89
* 1 461
+ 6655 5
= 589 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
s 376
* 6664 272
s 6665
= 1092 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 1090
= 589 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 6663 6679
imp 6650 6680
* 276 589
s 6682
= 1242 6683
imp 6684 89
all 6685
imp 6686 89
* 1 6683
+ 6688 1240
= 596 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6687 6694
imp 6695 89
imp 605 6696
imp 3096 6697
all 6698
spec 6699 5 1558
spec 6681 1 6700
= 1649 1286
imp 6702 89
all 6703
imp 6704 89
= 742 767
imp 6706 89
all 6707
imp 6708 89
= 1996 5
imp 6710 89
all 6711
imp 6712 89
imp 6713 2717
imp 6709 6714
= 639 17
imp 6716 89
all 6717
imp 6718 89
= 639 5
imp 6720 89
all 6721
imp 6722 89
imp 113 6723
imp 6719 6724
all 6725
spec 130 6 1558
spec 6726 589 6727
spec 6715 866 6728
mp 1001 6729 1558
spec 107 589 1558
mp 6705 6730 6731
mp 1807 6701 6732
mp 824 6733 1558
intro 6734
intro 6735
gen 6736
gen 6737
mp 6639 1558 6738
mp 6536 6739 1558
intro 6740
mp 6641 6646 6741
intro 6742
mp 6644 6645 6743
intro 6744
mp 6606 6607 6745
intro 6746
mp 1313 1558 6747
* 1811 17
s 6749
= 929 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 927
= 117 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
= 639 6750
imp 6764 89
all 6765
imp 6766 89
+ 6755 132
= 117 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6767 6773
imp 6774 89
* 3155 117
s 6776
= 3936 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 272
= 132 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
= 7 6777
imp 6791 89
all 6792
imp 6793 89
+ 6782 5
= 132 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 6400
imp 6790 6803
* 3100 132
s 6805
= 174 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 17
= 272 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
= 7 6806
imp 6820 89
all 6821
imp 6822 89
+ 6811 5
= 272 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6823 6829
imp 6830 89
imp 6831 109
imp 6819 6832
all 6833
= 174 461
imp 6835 89
all 6836
imp 6837 89
+ 6655 17
= 589 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
imp 6663 109
imp 6846 6847
all 6848
all 6849
= 596 539
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 537 6855
imp 6856 89
= 596 694
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 693 6862
imp 6863 89
imp 6864 109
imp 6857 6865
all 6866
all 6867
all 6868
spec 707 17 1558
spec 6869 5 6870
spec 6850 638 6871
spec 6834 117 6872
spec 6804 5012 6873
mp 6775 6874 1558
= 3936 640
imp 6876 89
all 6877
imp 6878 89
= 3947 866
imp 6880 89
all 6881
imp 6882 89
* 866 117
s 6884
= 7 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 5
= 132 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
= 837 6777
imp 6899 89
all 6900
imp 6901 89
+ 6782 835
= 132 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
imp 6898 6910
imp 6883 6911
imp 1807 6636
all 6913
spec 6914 132 1558
spec 6912 1 6915
spec 97 638 1558
mp 6879 6916 6917
mp 6536 6918 1558
mp 6763 6875 6919
mp 6515 6748 6920
intro 6921
mp 6518 6560 6922
intro 6923
mp 6559 1558 6924
intro 6925
gen 6926
mp 6538 6552 6927
intro 6928
dne 6929
intro 6930
mp 985 1558 1558
intro 6932
intro 6933
mp 987 1558 6934
intro 6935
dne 6936
mp 985 6931 6937
intro 6938
mp 873 1558 1558
intro 6940
intro 6941
mp 987 1558 6942
intro 6943
dne 6944
mp 873 6939 6945
intro 6946
mp 988 1558 1558
intro 6948
intro 6949
mp 990 1558 6950
intro 6951
dne 6952
mp 988 6947 6953
intro 6954
mp 252 1558 1558
intro 6956
intro 6957
mp 990 1558 6958
intro 6959
dne 6960
mp 252 6955 6961
intro 6962
mp 991 6963 1558
mp 6521 1558 6964
intro 6965
gen 6966
mp 993 1558 6967
intro 6968
dne 6969
mp 6514 1558 6970
intro 6971
gen 6972
mp 996 1558 6973
intro 6974
dne 6975
intro 6976
gen 6977
gen 6978
gen 6979
mp 1059 6513 6980
intro 6981
= 5 51
= 639 2862
imp 6984 89
all 6985
imp 6986 89
+ 6612 132
= 117 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6987 6993
imp 6994 89
= 7 2862
imp 6996 89
all 6997
imp 6998 89
+ 6612 5
= 117 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
= 117 1
imp 7007 7008
imp 6995 7009
= 174 2940
imp 7011 89
all 7012
imp 7013 89
* 1 2940
+ 7015 17
= 132 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
= 7 2940
imp 7024 89
all 7025
imp 7026 89
+ 7015 5
= 132 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7027 7033
imp 7034 89
imp 7035 109
imp 7023 7036
all 7037
= 589 539
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 537 7043
imp 7044 89
= 589 694
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 693 7050
imp 7051 89
imp 7052 109
imp 7045 7053
all 7054
all 7055
all 7056
spec 707 5 1558
spec 7057 1 7058
spec 705 0 7059
spec 7038 17 7060
spec 7010 51 7061
mp 957 7062 1558
mp 252 7063 1558
intro 7064
mp 957 1558 1558
intro 7066
intro 7067
mp 959 1558 7068
intro 7069
dne 7070
mp 957 7065 7071
intro 7072
mp 945 1558 1558
intro 7074
intro 7075
mp 959 1558 7076
intro 7077
dne 7078
mp 945 7073 7079
intro 7080
mp 960 1558 1558
intro 7082
intro 7083
mp 962 1558 7084
intro 7085
dne 7086
mp 960 7081 7087
intro 7088
mp 962 1558 6958
intro 7090
dne 7091
mp 252 7089 7092
intro 7093
mp 963 7094 1558
mp 1761 1558 7095
intro 7096
gen 7097
mp 965 1558 7098
intro 7099
dne 7100
mp 6983 1558 7101
intro 7102
gen 7103
mp 968 1558 7104
intro 7105
dne 7106
intro 7107
gen 7108
gen 7109
mp 973 6982 7110
intro 7111
= 1273 117
imp 7113 89
all 7114
imp 7115 89
= 5842 17
spec 7114 59 1558
* 272 69
= 7119 1
* 2927 5
= 7121 1
= 7121 64
refl 5841
law 7124
subst 7123 2917 117 1558 7125
subst 7122 331 17 1558 7126
= 1 7121
* 2927 1
* 272 70
= 7129 7130
* 2964 1
* 589 59
= 7132 7133
all 7134
spec 86 132 1558
spec 7135 5 7136
spec 7131 1 7137
subst 7128 5841 5842 7138 7125
subst 7120 5841 17 7127 7139
mp 7117 7118 7140
intro 7141
mp 7116 1558 7142
intro 7143
gen 7144
mp 334 1558 7145
intro 7146
dne 7147
mp 4809 1558 7148
intro 7149
gen 7150
mp 334 1558 7151
intro 7152
dne 7153
intro 7154
intro 7155
gen 7156
gen 7157
gen 7158
mp 926 7112 7159
intro 7160
imp 997 89
all 7162
imp 7163 89
imp 911 7164
all 7165
imp 969 89
all 7167
imp 7168 89
ind 911
spec 7167 51 1558
spec 307 1 1558
mp 307 7171 7172
intro 7173
mp 7169 7170 7174
imp 6235 89
all 7176
imp 7177 89
spec 7176 1369 1558
* 117 589
s 7180
+ 7181 1
= 7182 1813
imp 7183 89
all 7184
imp 7185 89
+ 1818 7180
= 17 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
imp 7194 89
imp 6213 7195
imp 7196 89
imp 7197 89
imp 252 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 1047 7206
* 117 596
s 7208
+ 7209 1
= 7210 879
imp 7211 89
all 7212
imp 7213 89
+ 884 7208
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
imp 7222 89
imp 5511 7223
imp 7224 89
imp 7225 89
imp 252 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 1119 7234
all 7235
spec 907 17 1558
spec 7236 5 7237
spec 7207 1 7238
mp 865 7239 1558
mp 904 7179 7240
intro 7241
mp 7178 1558 7242
intro 7243
gen 7244
mp 910 1558 7245
intro 7246
dne 7247
intro 7248
gen 7249
mp 7166 7175 7250
gen 7251
mp 913 7161 7252
intro 7253
* 132 589
s 7255
+ 7256 1
= 7257 1813
imp 7258 89
all 7259
imp 7260 89
+ 1818 7255
= 17 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
imp 7269 89
imp 6213 7270
imp 7271 89
imp 7272 89
imp 252 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
* 272 596
s 7282
+ 7283 1
= 7284 3157
imp 7285 89
all 7286
imp 7287 89
+ 3162 7282
= 17 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7296 89
imp 6303 7297
imp 7298 89
imp 7299 89
imp 252 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
= 7 458
imp 7309 89
all 7310
imp 7311 89
* 1 458
+ 7313 5
= 589 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
imp 7321 271
imp 3151 7322
all 7323
all 7324
imp 7325 89
imp 7296 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 605 271
imp 3096 7334
all 7335
all 7336
imp 7337 89
imp 3115 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
= 800 769
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 766 7351
imp 7352 89
imp 7353 271
imp 760 7354
all 7355
all 7356
imp 7357 89
imp 756 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
all 7366
all 7367
spec 792 5 1558
spec 7368 1 7369
spec 790 376 7370
spec 7346 3712 7371
* 589 767
s 7373
+ 7374 1
= 7375 3102
imp 7376 89
all 7377
imp 7378 89
+ 3107 7373
= 17 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7379 7385
imp 7386 89
imp 7387 89
imp 6378 7388
imp 7389 89
imp 7390 89
imp 252 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 4566 1594
all 7400
all 7401
* 596 800
s 7403
+ 7404 1
= 7405 4572
imp 7406 89
all 7407
imp 7408 89
+ 4577 7403
= 17 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7409 7415
imp 7416 89
imp 7417 89
imp 7402 7418
imp 7419 89
imp 7420 89
imp 252 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
= 117 245
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 243 7434
imp 7435 89
= 272 1247
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 1246 7441
imp 7442 89
imp 6545 7443
imp 3096 7444
all 7445
all 7446
= 117 7380
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 7379 7452
imp 7453 89
imp 7454 89
imp 7447 7455
imp 7456 89
imp 7457 89
imp 7436 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
spec 7427 5 1558
spec 7461 1 1558
= 237 2940
imp 7466 89
all 7467
imp 7468 89
+ 7015 51
= 132 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7469 7475
imp 7476 89
= 309 866
imp 7478 89
all 7479
imp 7480 89
= 309 1286
imp 7482 89
all 7483
imp 7484 89
* 51 132
s 7486
= 7 7487
imp 7488 89
all 7489
imp 7490 89
* 1 7487
+ 7492 5
= 272 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7491 7498
imp 7499 89
imp 7500 7007
imp 7485 7501
spec 7324 0 1558
spec 7502 51 7503
spec 313 272 1558
mp 7481 7504 7505
mp 7477 7506 1558
mp 252 1558 7507
= 5 596
imp 7509 89
* 276 272
s 7511
= 1092 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 1090
= 589 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
+ 276 1
= 7526 2370
imp 7527 89
all 7528
imp 7529 89
+ 6664 1
= 7531 2422
imp 7532 89
all 7533
imp 7534 89
* 6664 589
s 7536
= 7 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 5
= 596 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
* 6664 132
s 7551
= 7 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 5
= 272 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
imp 7550 7565
imp 7535 7566
* 1 767
imp 776 7321
imp 4566 7569
all 7570
spec 7571 6 1558
spec 7567 7568 7572
= 7531 6
imp 7574 89
all 7575
imp 7576 89
imp 2717 7577
spec 180 6 1558
spec 7578 596 7579
mp 1170 7580 1558
mp 7530 7573 7581
= 742 800
imp 7583 89
all 7584
imp 7585 89
* 376 589
s 7587
= 7 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 5
= 596 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
= 1242 7537
imp 7602 89
all 7603
imp 7604 89
+ 7542 1240
= 596 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
imp 7601 7613
imp 7586 7614
* 276 596
s 7616
= 1581 7617
imp 7618 89
all 7619
imp 7620 89
* 1 7617
+ 7622 1579
= 767 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7621 7628
imp 7629 89
imp 776 7630
imp 2366 7631
all 7632
spec 7633 5 1558
spec 7615 1 7634
mp 1170 7635 1558
all 7571
imp 4606 810
all 7638
all 7639
= 742 2422
imp 7641 89
all 7642
imp 7643 89
imp 701 7601
imp 7644 7645
imp 7640 7646
s 1655
= 174 7648
imp 7649 89
all 7650
imp 7651 89
* 173 800
s 7653
= 7 7654
imp 7655 89
all 7656
imp 7657 89
* 1 7654
+ 7659 5
= 1239 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7658 7665
imp 7666 89
imp 7667 776
imp 7652 7668
all 7669
all 7670
imp 7321 776
imp 4566 7672
imp 7671 7673
all 7674
* 173 1239
s 7676
= 7 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 5
= 1578 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
imp 7690 809
imp 588 7691
all 7692
all 7693
imp 605 809
imp 817 7695
imp 7694 7696
all 7697
all 7698
* 173 1578
s 7700
= 7 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 5
= 1655 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
= 1239 598
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 595 7719
imp 7720 89
imp 7714 7721
imp 588 7722
all 7723
all 7724
= 767 720
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 718 7730
imp 7731 89
imp 7732 7667
imp 817 7733
imp 7725 7734
all 7735
all 7736
all 7737
* 173 1655
s 7739
= 7 7740
imp 7741 89
all 7742
imp 7743 89
* 1 7740
+ 7745 5
= 2002 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7744 7751
imp 7752 89
imp 7753 605
imp 588 7754
all 7755
all 7756
imp 824 7690
imp 817 7758
imp 7757 7759
all 7760
all 7761
all 7762
all 7763
= 2528 802
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 799 7769
imp 7770 89
imp 7771 605
imp 588 7772
all 7773
all 7774
= 1655 598
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 595 7780
imp 7781 89
imp 824 7782
imp 817 7783
imp 7775 7784
all 7785
all 7786
all 7787
all 7788
all 7789
spec 833 272 1558
spec 7790 132 7791
spec 7764 117 7792
spec 7738 17 7793
spec 7699 1286 7794
spec 7675 5 7795
spec 7647 1 7796
mp 7637 7797 1558
mp 3151 7798 1558
mp 271 7799 1558
mp 7321 7636 7800
mp 7525 7582 7801
intro 7802
= 25 767
imp 7804 89
all 7805
imp 7806 89
imp 2311 89
imp 7808 2717
imp 126 7809
spec 215 5 1558
spec 7810 596 7811
spec 3615 596 3616
mp 3151 7813 1558
mp 7807 7812 7814
mp 7510 7815 1558
mp 1170 7803 7816
mp 1104 1558 7817
intro 7818
* 17 1239
s 7820
+ 7821 1
s 6
* 7823 132
s 7824
= 7822 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 7820
= 272 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
subst 4441 5 596 1558 4443
* 4610 132
s 7840
= 1242 7841
imp 7842 89
all 7843
imp 7844 89
* 1 7841
+ 7846 1240
= 272 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7845 7852
imp 7853 89
* 2370 117
s 7855
= 7 7856
imp 7857 89
all 7858
imp 7859 89
* 1 7856
+ 7861 5
= 132 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7860 7867
imp 7868 89
= 3961 7856
imp 7870 89
all 7871
imp 7872 89
+ 7861 596
= 132 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
+ 2370 1
* 2422 132
s 7883
= 7882 7884
imp 7885 89
all 7886
imp 7887 89
* 1 7884
+ 7889 767
= 272 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7888 7895
imp 7896 89
= 7 7884
imp 7898 89
all 7899
imp 7900 89
+ 7889 5
= 272 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
= 596 1
imp 7909 7910
imp 7897 7911
* 2479 272
s 7913
= 174 7914
imp 7915 89
all 7916
imp 7917 89
* 1 7914
+ 7919 17
= 589 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7918 7925
imp 7926 89
= 7 7914
imp 7928 89
all 7929
imp 7930 89
+ 7919 5
= 589 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
imp 7939 109
imp 7927 7940
all 7941
= 174 7588
imp 7943 89
all 7944
imp 7945 89
+ 7593 17
= 596 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7946 7952
imp 7953 89
imp 7601 109
imp 7954 7955
all 7956
all 7957
= 767 539
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 537 7963
imp 7964 89
= 767 694
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 693 7970
imp 7971 89
imp 7972 109
imp 7965 7973
all 7974
all 7975
all 7976
spec 707 117 1558
spec 7977 17 7978
spec 7958 596 7979
spec 7942 589 7980
spec 7912 1 7981
* 2370 272
s 7983
= 3961 7984
imp 7985 89
all 7986
imp 7987 89
* 1 7984
+ 7989 596
= 589 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7988 7995
imp 7996 89
= 7882 2370
imp 7998 89
all 7999
imp 8000 89
+ 2422 1
= 8002 2422
imp 8003 89
all 8004
imp 8005 89
* 2422 589
s 8007
= 7 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 5
= 596 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
imp 8021 7909
imp 8006 8022
spec 7571 596 1558
spec 8023 589 8024
spec 97 1286 1558
mp 8001 8025 8026
mp 7997 8027 1558
mp 7881 7982 8028
= 174 502
imp 8030 89
all 8031
imp 8032 89
* 1 502
+ 8034 17
= 272 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
subst 8042 5 596 1558 1558
mp 7869 8029 8043
subst 7854 589 1 8044 1558
subst 7838 596 5 7839 8045
mp 1104 1558 8046
intro 8047
mp 7510 7819 8048
intro 8049
dne 8050
intro 8051
intro 8052
gen 8053
gen 8054
mp 6303 1558 8055
mp 7296 8056 1558
intro 8057
mp 7299 7508 8058
intro 8059
mp 7302 7465 8060
intro 8061
mp 7463 7464 8062
intro 8063
intro 8064
mp 7325 1558 1558
intro 8066
intro 8067
mp 7327 1558 8068
intro 8069
dne 8070
mp 7325 8065 8071
intro 8072
mp 7296 1558 1558
intro 8074
intro 8075
mp 7327 1558 8076
intro 8077
dne 8078
mp 7296 8073 8079
intro 8080
mp 7328 8081 1558
mp 7429 1558 8082
intro 8083
gen 8084
mp 7330 1558 8085
intro 8086
dne 8087
mp 7399 1558 8088
intro 8089
gen 8090
mp 7333 7372 8091
intro 8092
dne 8093
intro 8094
mp 756 1558 1558
intro 8096
intro 8097
mp 855 1558 8098
intro 8099
dne 8100
mp 756 8095 8101
intro 8102
mp 853 1558 1558
intro 8104
intro 8105
mp 855 1558 8106
intro 8107
dne 8108
mp 853 8103 8109
intro 8110
mp 856 1558 1558
intro 8112
intro 8113
mp 858 1558 8114
intro 8115
dne 8116
mp 856 8111 8117
intro 8118
mp 858 1558 6958
intro 8120
dne 8121
mp 252 8119 8122
intro 8123
mp 859 8124 1558
mp 7308 1558 8125
intro 8126
gen 8127
mp 861 1558 8128
intro 8129
dne 8130
mp 7281 1558 8131
intro 8132
gen 8133
mp 864 1558 8134
intro 8135
dne 8136
intro 8137
gen 8138
gen 8139
gen 8140
mp 908 7254 8141
intro 8142
* 376 596
s 8144
= 7 8145
imp 8146 89
all 8147
imp 8148 89
* 1 8145
+ 8150 5
= 767 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8149 8156
imp 8157 89
imp 8158 89
all 8159
imp 809 89
all 8161
imp 8162 89
= 1239 264
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 262 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
all 8173
spec 413 589 1558
spec 8174 272 8175
spec 8163 5 8176
= 174 8145
imp 8178 89
all 8179
imp 8180 89
+ 8150 17
= 767 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8181 8187
imp 8188 89
* 638 767
s 8190
= 7 8191
imp 8192 89
all 8193
imp 8194 89
* 1 8191
+ 8196 5
= 800 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8195 8202
imp 8203 89
* 638 589
s 8205
= 174 8206
imp 8207 89
all 8208
imp 8209 89
* 1 8206
+ 8211 17
= 596 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8210 8217
imp 8218 89
= 7 8206
imp 8220 89
all 8221
imp 8222 89
+ 8211 5
= 596 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8223 8229
imp 8230 89
imp 8231 109
imp 8219 8232
* 640 596
s 8234
= 174 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 17
= 767 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
= 7 8235
imp 8249 89
all 8250
imp 8251 89
+ 8240 5
= 767 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8252 8258
imp 8259 89
imp 8260 109
imp 8248 8261
all 8262
* 376 767
s 8264
= 174 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 17
= 800 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
= 7 8265
imp 8279 89
all 8280
imp 8281 89
+ 8270 5
= 800 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8282 8288
imp 8289 89
imp 8290 109
imp 8278 8291
all 8292
all 8293
= 1239 539
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 537 8299
imp 8300 89
= 1239 694
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 693 8306
imp 8307 89
imp 8308 109
imp 8301 8309
all 8310
all 8311
all 8312
spec 707 272 1558
spec 8313 132 8314
spec 8294 17 8315
spec 8263 1 8316
spec 8233 5 8317
= 742 132
imp 8319 89
all 8320
imp 8321 89
= 639 272
imp 8323 89
all 8324
imp 8325 89
imp 8204 8231
imp 8326 8327
imp 760 7668
all 8329
spec 8330 17 1558
spec 8328 1 8331
mp 8322 8332 1558
mp 8158 8333 1558
mp 6663 8318 8334
mp 6846 8335 1558
subst 8204 1 5 8336 1558
mp 8189 1558 8337
intro 8338
gen 8339
mp 8160 8177 8340
intro 8341
dne 8342
intro 8343
intro 8344
intro 8345
gen 8346
gen 8347
gen 8348
gen 8349
gen 8350
gen 8351
gen 8352
mp 834 8143 8353
intro 8354
imp 441 361
imp 322 8356
all 8357
+ 272 17
+ 8359 1
= 8360 5
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8358 8365
imp 8366 89
imp 8367 89
imp 322 8368
imp 8369 89
imp 8370 89
all 8371
+ 589 117
+ 8373 1
= 8374 5
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 364 8379
imp 8380 89
imp 8381 89
imp 322 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
spec 374 118 1558
spec 8387 5 8388
imp 809 271
imp 1001 8390
all 8391
all 8392
imp 8393 89
imp 1071 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 776 727
imp 760 8403
all 8404
all 8405
imp 8406 89
all 8407
= 8 272
imp 8409 89
all 8410
imp 8411 89
imp 8412 361
imp 322 8413
all 8414
= 1572 5
imp 8416 89
all 8417
imp 8418 89
imp 809 727
imp 1001 8420
all 8421
all 8422
imp 8423 89
all 8424
imp 8425 89
imp 8419 8426
imp 8415 8427
imp 322 8428
imp 7667 727
imp 588 8430
all 8431
all 8432
imp 8433 89
all 8434
imp 8435 89
imp 4707 8436
imp 364 8437
imp 322 8438
all 8439
= 1578 598
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 595 8445
imp 8446 89
imp 8447 727
imp 588 8448
all 8449
all 8450
imp 8451 89
all 8452
imp 8453 89
imp 6713 8454
imp 364 8455
imp 322 8456
all 8457
all 8458
spec 740 132 1558
spec 8459 117 8460
spec 8440 17 8461
spec 8429 1 8462
mp 322 8463 1558
mp 8358 8464 1558
= 1334 8359
imp 8466 89
all 8467
imp 8468 89
= 1572 8373
imp 8470 89
all 8471
imp 8472 89
imp 8378 8419
imp 8473 8474
imp 113 4707
imp 2512 8476
all 8477
spec 130 132 1558
spec 8478 5970 8479
spec 8475 1 8480
= 5970 5970
spec 8467 5 1558
refl 5970
law 8484
mp 8482 8483 8485
intro 8486
mp 8469 8481 8487
mp 8364 8488 1558
mp 1938 8465 8489
= 3936 1175
imp 8491 89
all 8492
imp 8493 89
+ 1180 272
= 17 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8494 8500
imp 8501 89
imp 7667 271
imp 1170 8503
all 8504
all 8505
imp 8506 89
imp 8502 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
s 3643
= 639 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 132
= 5 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
= 132 7314
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 7312 8534
imp 8535 89
= 117 7314
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 7312 8541
imp 8542 89
imp 8536 8543
imp 1001 8544
all 8545
all 8546
imp 8547 89
imp 8529 8548
imp 8549 89
imp 8550 89
all 8551
imp 8412 493
imp 322 8553
all 8554
= 8 589
imp 8556 89
all 8557
imp 8558 89
imp 8559 574
imp 322 8560
all 8561
* 866 132
s 8563
= 174 8564
imp 8565 89
all 8566
imp 8567 89
* 1 8564
+ 8569 17
= 5 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 8568 8575
imp 8576 89
= 272 598
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 595 8582
imp 8583 89
imp 8584 612
imp 1170 8585
all 8586
all 8587
imp 8588 89
imp 8577 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 357 8594
imp 8562 8595
imp 570 8596
imp 357 445
imp 322 8598
all 8599
= 5 6839
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 6838 8605
imp 8606 89
= 589 769
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 766 8612
imp 8613 89
= 117 769
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 766 8619
imp 8620 89
imp 8614 8621
imp 588 8622
all 8623
all 8624
imp 8625 89
imp 8607 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 441 8631
imp 8600 8632
imp 437 8633
all 8634
spec 628 1 1558
spec 627 5 8636
spec 8635 117 8637
spec 8597 17 8638
mp 318 8639 1558
mp 8555 8640 1558
= 8374 17
imp 8642 89
all 8643
imp 8644 89
= 118 8373
imp 8646 89
all 8647
imp 8648 89
+ 596 132
= 133 8650
imp 8651 89
all 8652
imp 8653 89
+ 8650 1
= 8655 5
imp 8656 89
all 8657
imp 8658 89
imp 8659 712
imp 8654 8660
= 1334 17
imp 8662 89
all 8663
imp 8664 89
imp 113 1938
imp 8665 8666
all 8667
spec 130 17 1558
spec 8668 8359 8669
spec 8661 5 8670
+ 17 272
= 8672 8359
spec 8647 272 1558
spec 5922 272 5923
mp 8673 8674 8675
intro 8676
mp 8649 8671 8677
mp 8645 8678 1558
mp 122 8641 8679
= 3947 1288
imp 8681 89
all 8682
imp 8683 89
+ 1293 589
= 17 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8684 8690
imp 8691 89
imp 7690 271
imp 1282 8693
all 8694
all 8695
imp 8696 89
imp 8692 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
spec 8703 1 1558
imp 809 8543
imp 1001 8707
all 8708
all 8709
imp 8710 89
imp 8529 8711
imp 8712 89
spec 8510 17 1558
mp 8529 1558 1558
= 272 7594
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 7592 8720
imp 8721 89
= 132 7594
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 7592 8727
imp 8728 89
imp 8722 8729
imp 6709 8730
= 272 769
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 766 8736
imp 8737 89
imp 8614 8738
imp 1282 8739
all 8740
spec 8741 5 1558
spec 8731 1 8742
mp 1001 8743 1558
* 376 800
s 8745
= 7 8746
imp 8747 89
all 8748
imp 8749 89
* 1 8746
+ 8751 5
= 1239 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8750 8757
imp 8758 89
imp 8759 8722
imp 6709 8760
imp 7690 8614
imp 1282 8762
all 8763
spec 8764 5 1558
spec 8761 1 8765
mp 1001 8766 1558
mp 809 8767 1558
mp 8536 8744 8768
intro 8769
intro 8770
gen 8771
gen 8772
mp 8710 8715 8773
intro 8774
mp 8713 8714 8775
intro 8776
mp 8512 8706 8777
intro 8778
intro 8779
mp 8547 1558 1558
intro 8781
intro 8782
mp 8549 1558 8783
intro 8784
dne 8785
mp 8547 8780 8786
intro 8787
intro 8715
intro 8789
mp 8549 1558 8790
intro 8791
dne 8792
mp 8529 8788 8793
intro 8794
mp 8550 8795 1558
mp 8705 1558 8796
intro 8797
gen 8798
mp 8552 8680 8799
intro 8800
dne 8801
mp 8515 1558 8802
intro 8803
gen 8804
mp 8408 8490 8805
intro 8806
dne 8807
intro 8808
mp 8364 1558 1558
intro 8810
intro 8811
mp 8366 1558 8812
intro 8813
dne 8814
mp 8364 8809 8815
intro 8816
mp 8358 1558 1558
intro 8818
intro 8819
mp 8366 1558 8820
intro 8821
dne 8822
mp 8358 8817 8823
intro 8824
mp 8367 1558 1558
intro 8826
intro 8827
mp 8369 1558 8828
intro 8829
dne 8830
mp 8367 8825 8831
intro 8832
mp 322 1558 1558
intro 8834
intro 8835
mp 8369 1558 8836
intro 8837
dne 8838
mp 322 8833 8839
intro 8840
mp 8370 8841 1558
mp 8402 1558 8842
intro 8843
gen 8844
mp 8372 8389 8845
intro 8846
dne 8847
gen 8848
gen 8849
gen 8850
gen 8851
mp 793 8355 8852
intro 8853
= 174 132
imp 8855 89
all 8856
imp 8857 89
imp 776 8543
imp 8858 8859
all 8860
all 8861
imp 8862 89
all 8863
imp 8864 89
imp 357 8865
all 8866
= 25 17
imp 8868 89
all 8869
imp 8870 89
spec 8866 5 1558
spec 97 5 1558
mp 8871 8872 8873
intro 8874
= 174 638
imp 8876 89
all 8877
imp 8878 89
imp 8879 8859
all 8880
all 8881
imp 8882 89
all 8883
imp 8884 89
imp 500 8885
imp 8866 8886
all 8887
= 2 17
imp 8889 89
all 8890
imp 8891 89
imp 256 728
all 8893
all 8894
imp 8895 89
all 8896
imp 8897 89
imp 8892 8898
ind 8866
= 0 264
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 262 8905
imp 8906 89
imp 7321 8907
imp 256 8908
all 8909
all 8910
spec 8896 0 1558
= 174 17
imp 8913 89
all 8914
imp 8915 89
spec 186 5 1558
= 742 0
imp 8918 89
all 8919
imp 8920 89
imp 102 2717
imp 8921 8922
spec 6726 0 6727
spec 8923 5 8924
mp 256 8925 1558
spec 102 5 1558
mp 8892 8926 8927
mp 8916 8917 8928
intro 8929
dne 8930
intro 8931
intro 8932
gen 8933
gen 8934
mp 8911 8912 8935
intro 8936
intro 8937
mp 8899 8900 8938
mp 357 1558 1558
= 174 640
imp 8941 89
all 8942
imp 8943 89
imp 809 612
imp 8944 8945
all 8946
all 8947
imp 8948 89
all 8949
imp 8950 89
imp 7601 89
all 8952
imp 776 89
all 8954
imp 8955 89
= 800 264
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 262 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
all 8966
spec 413 272 1558
spec 8967 132 8968
spec 8956 5 8969
imp 7667 8621
imp 870 8971
all 8972
all 8973
imp 8974 89
all 8975
imp 8976 89
* 638 272
s 8978
= 174 8979
imp 8980 89
all 8981
imp 8982 89
* 1 8979
+ 8984 17
= 5 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8983 8990
imp 8991 89
imp 8738 8621
imp 760 8993
all 8994
all 8995
imp 8996 89
imp 8992 8997
imp 8998 89
imp 8999 89
all 9000
= 309 272
imp 9002 89
all 9003
imp 9004 89
imp 8412 2453
imp 322 9006
all 9007
* 640 589
s 9009
= 174 9010
imp 9011 89
all 9012
imp 9013 89
* 1 9010
+ 9015 17
= 5 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 9014 9021
imp 9022 89
= 589 802
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 799 9028
imp 9029 89
= 117 802
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 799 9035
imp 9036 89
imp 9030 9037
imp 1001 9038
all 9039
all 9040
imp 9041 89
imp 9023 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 8412 9047
imp 9008 9048
imp 9005 9049
= 309 589
imp 9051 89
all 9052
imp 9053 89
= 59 596
imp 9055 89
all 9056
imp 9057 89
imp 357 9058
imp 322 9059
all 9060
= 5 8182
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 8181 9066
imp 9067 89
= 596 7660
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 7658 9073
imp 9074 89
= 117 7660
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 7658 9080
imp 9081 89
imp 9075 9082
imp 588 9083
all 9084
all 9085
imp 9086 89
imp 9068 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 8559 9092
imp 9061 9093
imp 9054 9094
all 9095
= 767 598
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 595 9101
imp 9102 89
imp 9103 612
imp 588 9104
all 9105
all 9106
imp 9107 89
imp 584 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 357 9113
imp 577 9114
imp 570 9115
all 9116
all 9117
spec 628 5 1558
spec 9118 117 9119
spec 9096 17 9120
spec 9050 1 9121
mp 437 9122 1558
= 8 596
imp 9124 89
all 9125
imp 9126 89
imp 9127 2453
imp 322 9128
spec 9129 1 1558
mp 322 9130 1558
= 133 589
imp 9132 89
all 9133
imp 9134 89
= 25 272
imp 9136 89
all 9137
imp 9138 89
imp 1938 113
imp 9139 9140
spec 130 1 1558
spec 129 117 9142
spec 9141 272 9143
mp 441 9144 1558
mp 9135 9145 1558
mp 8559 9131 9146
intro 9147
intro 9148
gen 9149
mp 448 9123 9150
= 1649 132
imp 9152 89
all 9153
imp 9154 89
imp 6713 113
imp 7807 9156
spec 129 589 9142
spec 9157 117 9158
* 638 596
s 9160
= 7 9161
imp 9162 89
all 9163
imp 9164 89
* 1 9161
+ 9166 5
= 767 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9165 9172
imp 9173 89
= 8 767
imp 9175 89
all 9176
imp 9177 89
imp 9174 9178
= 8 800
imp 9180 89
all 9181
imp 9182 89
imp 809 9183
all 9184
= 8 1239
imp 9186 89
all 9187
imp 9188 89
imp 8170 9189
all 9190
all 9191
spec 633 589 1558
spec 9192 272 9193
spec 9185 17 9194
spec 9179 1 9195
mp 7601 9196 1558
mp 9127 9159 9197
mp 9155 9198 1558
mp 441 9151 9199
imp 7690 9037
imp 1807 9201
all 9202
all 9203
imp 9204 89
all 9205
imp 9206 89
spec 9205 1 1558
= 5 272
imp 9209 89
= 742 596
imp 9211 89
all 9212
imp 9213 89
= 589 8283
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 8282 9219
imp 9220 89
= 132 8283
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 8282 9226
imp 9227 89
imp 9221 9228
imp 9214 9229
= 272 7660
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 7658 9235
imp 9236 89
imp 9075 9237
imp 1170 9238
all 9239
spec 9240 5 1558
spec 9230 1 9241
mp 760 9242 1558
* 376 1239
s 9244
= 7 9245
imp 9246 89
all 9247
imp 9248 89
* 1 9245
+ 9250 5
= 1578 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9249 9256
imp 9257 89
imp 9258 9221
imp 9214 9259
imp 7714 9075
imp 1170 9261
all 9262
spec 9263 5 1558
spec 9260 1 9264
mp 760 9265 1558
mp 7667 9266 1558
mp 8738 9243 9267
intro 9268
= 25 589
imp 9270 89
all 9271
imp 9272 89
spec 7810 272 7811
spec 3615 272 3616
mp 870 9275 1558
mp 9273 9274 9276
mp 9210 9277 1558
mp 760 9269 9278
mp 8621 1558 9279
intro 9280
* 6 767
s 9282
= 174 9283
imp 9284 89
all 9285
imp 9286 89
* 1 9283
+ 9288 17
= 132 9289
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9287 9294
imp 9295 89
subst 4441 5 272 1558 4443
* 866 800
s 9298
= 7 9299
imp 9300 89
all 9301
imp 9302 89
* 1 9299
+ 9304 5
= 1239 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 9303 9310
imp 9311 89
* 1286 767
s 9313
= 7 9314
imp 9315 89
all 9316
imp 9317 89
* 1 9314
+ 9319 5
= 132 9320
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 9318 9325
imp 9326 89
= 639 9299
imp 9328 89
all 9329
imp 9330 89
+ 9304 132
= 1239 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9331 9337
imp 9338 89
* 1286 1239
s 9340
= 3936 9341
imp 9342 89
all 9343
imp 9344 89
* 1 9341
+ 9346 272
= 1578 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9345 9352
imp 9353 89
= 7 9341
imp 9355 89
all 9356
imp 9357 89
+ 9346 5
= 1578 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9358 9364
imp 9365 89
imp 9366 6400
imp 9354 9367
* 2370 1578
s 9369
= 174 9370
imp 9371 89
all 9372
imp 9373 89
* 1 9370
+ 9375 17
= 1655 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9374 9381
imp 9382 89
= 7 9370
imp 9384 89
all 9385
imp 9386 89
+ 9375 5
= 1655 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9387 9393
imp 9394 89
imp 9395 109
imp 9383 9396
all 9397
* 376 1655
s 9399
= 174 9400
imp 9401 89
all 9402
imp 9403 89
* 1 9400
+ 9405 17
= 2002 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9404 9411
imp 9412 89
= 7 9400
imp 9414 89
all 9415
imp 9416 89
+ 9405 5
= 2002 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9417 9423
imp 9424 89
imp 9425 109
imp 9413 9426
all 9427
all 9428
= 2528 539
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 537 9434
imp 9435 89
= 2528 694
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 693 9441
imp 9442 89
imp 9443 109
imp 9436 9444
all 9445
all 9446
all 9447
spec 707 800 1558
spec 9448 767 9449
spec 9429 272 9450
spec 9398 117 9451
spec 9368 1 9452
mp 9339 9453 1558
mp 9312 9454 1558
subst 9327 117 1 9455 1558
intro 9456
* 6 1239
s 9458
= 174 9459
imp 9460 89
all 9461
imp 9462 89
* 1 9459
+ 9464 17
= 1578 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9463 9470
imp 9471 89
= 1 589
refl 272
law 9474
subst 9473 272 5 9297 9475
subst 9472 5 272 9476 1558
mp 9312 9457 9477
subst 9296 272 5 9297 9478
mp 8621 1558 9479
intro 9480
mp 9210 9281 9481
intro 9482
dne 9483
intro 9484
intro 9485
gen 9486
gen 9487
mp 8974 9208 9488
intro 9489
intro 9490
mp 8996 1558 1558
intro 9492
intro 9493
mp 8998 1558 9494
intro 9495
dne 9496
mp 8996 9491 9497
intro 9498
mp 8992 1558 1558
intro 9500
intro 9501
mp 8998 1558 9502
intro 9503
dne 9504
mp 8992 9499 9505
intro 9506
mp 8999 9507 1558
mp 9207 1558 9508
intro 9509
gen 9510
mp 9001 9200 9511
intro 9512
dne 9513
mp 8977 1558 9514
intro 9515
gen 9516
mp 8953 8970 9517
intro 9518
dne 9519
mp 8951 1558 9520
intro 9521
gen 9522
mp 8864 8940 9523
intro 9524
dne 9525
intro 9526
= 25 173
imp 9528 89
all 9529
imp 9530 89
imp 191 113
imp 9531 9532
spec 129 198 9142
spec 9533 17 9534
spec 107 1 1558
mp 107 9535 9536
mp 500 9537 1558
mp 357 9527 9538
intro 9539
intro 9540
gen 9541
mp 8888 8939 9542
mp 8867 8875 9543
intro 9544
intro 9545
intro 9546
gen 9547
gen 9548
gen 9549
gen 9550
mp 741 8854 9551
intro 9552
+ 547 5
= 9554 272
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 693 9559
imp 9560 89
+ 547 17
= 9562 272
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 537 9567
imp 9568 89
= 742 8979
imp 9570 89
all 9571
imp 9572 89
* 8979 1
+ 9574 117
= 9575 589
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
= 7 8979
imp 9583 89
all 9584
imp 9585 89
+ 9574 5
= 9587 589
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9594 2311
imp 9582 9595
* 9010 1
+ 9597 17
= 9598 596
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9014 9603
imp 9604 89
= 7 9010
imp 9606 89
all 9607
imp 9608 89
+ 9597 5
= 9610 596
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9609 9615
imp 9616 89
imp 9617 109
imp 9605 9618
all 9619
= 664 767
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 663 9625
imp 9626 89
= 382 767
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 380 9632
imp 9633 89
imp 9634 109
imp 9627 9635
all 9636
all 9637
spec 683 132 1558
spec 9638 257 9639
spec 9620 5 9640
spec 9596 1 9641
+ 8984 5
= 589 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9586 9648
imp 9649 89
imp 9650 9594
* 591 1
+ 9652 5
= 9653 596
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 595 9658
imp 9659 89
imp 605 9660
all 9661
= 767 264
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 262 9667
imp 9668 89
= 396 767
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 262 9674
imp 9675 89
imp 9669 9676
all 9677
all 9678
spec 688 132 1558
spec 9679 117 9680
spec 9662 17 9681
spec 9651 5 9682
mp 546 9683 1558
mp 9569 9642 9684
spec 9651 1 9682
mp 701 9686 1558
mp 9561 9685 9687
intro 9688
intro 9689
gen 9690
gen 9691
gen 9692
gen 9693
gen 9694
mp 708 9553 9695
intro 9696
mp 262 1558 1558
intro 9698
intro 9699
mp 270 1558 9700
intro 9701
dne 9702
mp 262 1558 9703
mp 268 1558 1558
intro 9705
intro 9706
mp 270 1558 9707
intro 9708
dne 9709
spec 9564 1 1558
* 505 5
+ 9712 17
= 9713 1
subst 2071 132 264 1558 2073
= 9713 42
= 547 538
spec 66 258 1558
spec 9717 1 9718
refl 396
law 9720
subst 9716 395 263 9719 9721
subst 9714 264 132 9715 9722
mp 397 9711 9723
intro 9724
mp 9566 1558 9725
intro 9726
gen 9727
mp 267 9710 9728
intro 9729
dne 9730
mp 400 9704 9731
intro 9732
intro 9733
gen 9734
gen 9735
gen 9736
gen 9737
mp 689 9697 9738
intro 9739
imp 650 89
all 9741
+ 645 17
= 646 9743
= 3895 5921
= 132 117
imp 9745 9746
= 5900 13
= 272 5
imp 9748 9749
all 9750
spec 46 117 1558
spec 9751 17 9752
spec 9747 645 9753
+ 6522 132
= 9755 1
= 589 1
* 640 1
+ 9758 117
+ 6522 117
= 9759 9760
imp 357 2311
imp 126 9762
spec 219 5 1558
spec 9763 1 9764
= 742 640
imp 9766 89
all 9767
imp 9768 89
= 639 866
imp 9770 89
all 9771
imp 9772 89
+ 1021 117
= 9774 589
+ 9758 132
= 9776 589
imp 9777 209
imp 9775 9778
imp 9773 9779
= 3936 1286
imp 9781 89
all 9782
imp 9783 89
+ 1174 132
= 9785 596
* 866 1
+ 9787 272
= 9788 596
imp 9789 209
imp 9786 9790
imp 9784 9791
all 9792
= 3947 2370
imp 9794 89
all 9795
imp 9796 89
+ 1287 272
= 9798 767
* 1286 1
+ 9800 17
= 9801 767
imp 9802 209
imp 9799 9803
imp 9797 9804
all 9805
all 9806
= 639 2422
imp 9808 89
all 9809
imp 9810 89
+ 2371 117
= 9812 800
* 2370 1
+ 9814 17
= 9815 800
imp 9816 209
imp 9813 9817
imp 9811 9818
all 9819
all 9820
all 9821
= 646 1239
= 649 1239
imp 9824 209
imp 9823 9825
imp 644 9826
all 9827
all 9828
all 9829
all 9830
spec 658 272 1558
spec 9831 132 9832
spec 9822 17 9833
spec 9807 117 9834
spec 9793 1 9835
spec 9780 5 9836
mp 9769 9837 1558
mp 650 9838 1558
mp 647 9839 1558
mp 113 9765 9840
= 3936 866
imp 9842 89
all 9843
imp 9844 89
= 9755 589
= 9759 589
imp 9847 357
imp 9846 9848
imp 9845 9849
= 3947 1286
imp 9851 89
all 9852
imp 9853 89
+ 1174 272
= 9855 596
+ 9787 132
= 9857 596
imp 9858 209
imp 9856 9859
imp 9854 9860
all 9861
= 3961 2370
imp 9863 89
all 9864
imp 9865 89
+ 1287 589
= 9867 767
imp 9868 9803
imp 9866 9869
all 9870
all 9871
spec 9822 117 9833
spec 9872 17 9873
spec 9862 5 9874
spec 9850 1 9875
mp 644 9876 1558
mp 647 9877 1558
mp 650 9878 1558
mp 209 9841 9879
subst 4441 5 1 9880 4443
subst 2122 1 5 9881 2171
refl 9743
law 9883
subst 9761 5 1 9882 9884
= 1 9774
refl 649
law 9887
subst 9886 649 272 1558 9888
subst 9757 649 9743 9885 9889
subst 9756 272 9743 9890 1558
mp 9744 9754 9891
mp 6399 1558 9892
intro 9893
gen 9894
mp 9742 1558 9895
intro 9896
dne 9897
mp 37 1558 9898
intro 9899
gen 9900
mp 667 1558 9901
intro 9902
dne 9903
intro 9904
mp 675 1558 1558
intro 9906
intro 9907
mp 677 1558 9908
intro 9909
dne 9910
mp 675 9905 9911
intro 9912
mp 380 1558 1558
intro 9914
intro 9915
mp 677 1558 9916
intro 9917
dne 9918
mp 380 9913 9919
intro 9920
mp 678 9921 1558
intro 9922
mp 668 1558 1558
intro 9924
intro 9925
mp 670 1558 9926
intro 9927
dne 9928
mp 668 9923 9929
intro 9930
mp 663 1558 1558
intro 9932
intro 9933
mp 670 1558 9934
intro 9935
dne 9936
mp 663 9931 9937
intro 9938
mp 671 9939 1558
intro 9940
intro 9941
gen 9942
gen 9943
gen 9944
gen 9945
mp 684 9740 9946
intro 9947
s 9755
+ 9949 1
= 9950 9755
imp 9951 89
all 9952
imp 9953 89
spec 186 646 1558
+ 9774 1
= 9956 9755
imp 9957 89
all 9958
imp 9959 89
= 9950 9774
imp 9961 89
all 9962
imp 9963 89
+ 6884 272
s 9965
+ 9966 1
+ 3952 132
= 9967 9968
imp 9969 89
all 9970
imp 9971 89
+ 9968 1
= 9973 5
imp 9974 89
all 9975
imp 9976 89
= 9967 5
imp 9978 89
all 9979
imp 9980 89
imp 9977 9981
imp 9972 9982
* 1286 132
+ 9984 589
s 9985
+ 9986 1
= 9987 17
imp 9988 89
all 9989
imp 9990 89
= 9987 5
imp 9992 89
all 9993
imp 9994 89
imp 113 9995
imp 9991 9996
all 9997
s 646
spec 130 9999 1558
spec 9998 649 10000
spec 9983 646 10001
+ 6522 640
+ 10003 1
= 10004 9774
imp 10005 89
all 10006
imp 10007 89
= 9950 10003
imp 10009 89
all 10010
imp 10011 89
+ 6884 866
= 9967 10013
imp 10014 89
all 10015
imp 10016 89
+ 10013 1
= 10018 5
imp 10019 89
all 10020
imp 10021 89
imp 10022 9981
imp 10017 10023
+ 645 638
spec 9998 10025 10000
spec 10024 649 10026
+ 6522 638
+ 10028 1
= 10029 10003
imp 10030 89
all 10031
imp 10032 89
= 9950 10028
imp 10034 89
all 10035
imp 10036 89
+ 6884 640
= 9967 10038
imp 10039 89
all 10040
imp 10041 89
+ 10038 1
= 10043 5
imp 10044 89
all 10045
imp 10046 89
imp 10047 9981
imp 10042 10048
+ 645 376
spec 9998 10050 10000
spec 10049 10025 10051
= 9999 10050
= 9949 1
imp 10054 9981
spec 115 9999 1558
spec 10055 10050 10056
= 1 10028
addS 645 117
law 10059
refl 10050
law 10061
subst 10058 10050 9999 10060 10062
mp 10053 10057 10063
mp 10037 10052 10064
+ 6522 1
= 10066 6522
imp 10067 89
all 10068
imp 10069 89
+ 6884 1
= 10071 6884
imp 10072 89
all 10073
imp 10074 89
= 3936 5
imp 10076 89
all 10077
imp 10078 89
+ 6884 5
= 10043 10080
imp 10081 89
all 10082
imp 10083 89
imp 10079 10084
imp 10075 10085
+ 9984 1
= 10087 9984
imp 10088 89
all 10089
imp 10090 89
+ 9984 17
+ 10092 1
+ 9984 5
= 10093 10094
imp 10095 89
all 10096
imp 10097 89
imp 113 10098
imp 10091 10099
all 10100
+ 7983 1
= 10102 117
imp 10103 89
all 10104
imp 10105 89
+ 7983 17
+ 10107 1
= 10108 140
imp 10109 89
all 10110
imp 10111 89
imp 113 10112
imp 10106 10113
all 10114
all 10115
spec 149 645 1558
spec 10116 645 10117
spec 10101 376 10118
spec 10086 638 10119
spec 97 645 1558
mp 10070 10120 10121
mp 644 10122 1558
mp 10033 10065 10123
mp 10012 10027 10124
+ 1021 1
= 10126 9774
imp 10127 89
all 10128
imp 10129 89
= 10004 1021
imp 10131 89
all 10132
imp 10133 89
= 10018 3952
imp 10135 89
all 10136
imp 10137 89
= 3953 5
imp 10139 89
all 10140
imp 10141 89
imp 10142 10022
imp 10138 10143
+ 9984 1286
+ 10145 1
= 10146 17
imp 10147 89
all 10148
imp 10149 89
= 10146 5
imp 10151 89
all 10152
imp 10153 89
imp 113 10154
imp 10150 10155
all 10156
spec 130 10025 1558
spec 10157 648 10158
spec 10144 649 10159
* 640 173
+ 10161 1
= 10162 1021
imp 10163 89
all 10164
imp 10165 89
= 10004 10161
imp 10167 89
all 10168
imp 10169 89
* 866 376
= 10018 10171
imp 10172 89
all 10173
imp 10174 89
+ 10171 1
= 10176 5
imp 10177 89
all 10178
imp 10179 89
imp 10180 10022
imp 10175 10181
* 638 6
spec 10157 10183 10158
spec 10182 648 10184
= 10025 10183
= 10003 1
imp 10187 10022
spec 115 10025 1558
spec 10188 10183 10189
= 1 10161
mulS 638 5
law 10192
refl 10183
law 10194
subst 10191 10183 10025 10193 10195
mp 10186 10190 10196
mp 10170 10185 10197
= 10176 1174
imp 10199 89
all 10200
imp 10201 89
imp 2717 10202
imp 6883 10203
= 3961 1286
imp 10205 89
all 10206
imp 10207 89
= 3967 1287
imp 10209 89
all 10210
imp 10211 89
imp 113 10212
imp 10208 10213
all 10214
= 7882 117
imp 10216 89
all 10217
imp 10218 89
* 2370 17
+ 10220 1
= 10221 153
imp 10222 89
all 10223
imp 10224 89
imp 113 10225
imp 10219 10226
all 10227
all 10228
spec 162 638 1558
spec 10229 638 10230
spec 10215 6 10231
spec 10204 1 10232
mp 6879 10233 6917
mp 191 10234 1558
mp 10166 10198 10235
mp 10134 10160 10236
= 649 649
spec 10128 17 1558
mp 10238 10239 9888
intro 10240
mp 10130 10237 10241
mp 10008 10125 10242
mp 9964 10002 10243
= 649 646
= 9774 1
imp 10246 9977
spec 115 649 1558
spec 10247 646 10248
= 1 9755
refl 646
law 10251
subst 10250 646 272 1558 10252
subst 10246 272 646 10253 1558
mp 10245 10249 10254
mp 9960 10244 10255
mp 9954 9955 10256
intro 10257
imp 209 89
spec 636 1 1558
spec 635 5 10260
mp 10259 10261 1558
mp 191 10258 10262
intro 10263
dne 10264
intro 10265
intro 10266
intro 10267
gen 10268
gen 10269
gen 10270
gen 10271
gen 10272
gen 10273
mp 659 9948 10274
intro 10275
imp 2122 89
spec 215 1 1558
spec 214 5 10278
imp 365 357
spec 211 5 1558
spec 10280 1 10281
mp 205 10282 1558
mp 209 10279 10283
imp 2311 126
spec 115 5 1558
spec 10285 1 10286
subst 2122 1 5 1558 2171
mp 109 10287 10288
mp 113 1558 10289
intro 10290
mp 10277 10284 10291
intro 10292
gen 10293
gen 10294
mp 637 10276 10295
intro 10296
+ 5 263
= 10298 132
spec 9137 263 1558
* 5 505
+ 17 10301
= 10302 1
= 25 42
spec 15 5 1558
spec 10304 263 10305
subst 10303 264 132 9715 10306
mp 10299 10300 10307
intro 10308
mp 9139 1558 10309
intro 10310
gen 10311
mp 267 9710 10312
intro 10313
dne 10314
intro 10315
gen 10316
gen 10317
gen 10318
gen 10319
mp 634 10297 10320
intro 10321
* 6 272
s 10323
* 10324 1
* 8979 17
s 10326
= 10325 10327
imp 10328 89
all 10329
imp 10330 89
imp 3603 10331
all 10332
imp 10333 89
all 10334
imp 209 445
imp 322 10336
all 10337
* 6 589
s 10339
* 10340 1
* 7588 17
s 10342
= 10341 10343
imp 10344 89
all 10345
imp 10346 89
imp 500 10347
all 10348
imp 10349 89
all 10350
imp 10351 89
imp 10338 10352
imp 437 10353
spec 519 17 1558
spec 10354 5 10355
mp 570 10356 1558
mp 577 10357 1558
+ 8984 117
= 5 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 9573 10364
imp 10365 89
imp 776 8621
imp 760 10367
all 10368
all 10369
imp 10370 89
imp 10366 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
s 9712
* 504 272
+ 10378 17
* 10377 10379
+ 272 10380
= 10381 539
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 537 10386
imp 10387 89
* 9010 117
s 10389
* 9009 596
+ 10391 132
* 10390 10392
+ 596 10393
= 10394 598
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 595 10399
imp 10400 89
imp 605 10401
imp 588 10402
all 10403
all 10404
imp 10405 89
imp 10388 10406
imp 10407 89
s 395
* 257 132
+ 10410 5
* 10409 10411
+ 132 10412
spec 10374 10413 1558
= 25 504
imp 10415 89
all 10416
imp 10417 89
imp 126 3614
spec 180 5 1558
spec 10419 257 10420
= 133 504
imp 10422 89
all 10423
imp 10424 89
= 25 132
imp 10426 89
all 10427
imp 10428 89
= 118 272
imp 10430 89
all 10431
imp 10432 89
imp 1938 126
imp 10433 10434
imp 113 712
imp 1319 10436
all 10437
spec 130 5 1558
spec 10438 117 10439
spec 10435 257 10440
mp 10429 10441 1558
+ 7486 1
= 10443 504
imp 10444 89
all 10445
imp 10446 89
= 133 7486
imp 10448 89
all 10449
imp 10450 89
* 51 272
= 1334 10452
imp 10453 89
all 10454
imp 10455 89
+ 10452 1
= 10457 5
imp 10458 89
all 10459
imp 10460 89
imp 10461 1938
imp 10456 10462
imp 113 8419
imp 2459 10464
all 10465
spec 130 117 1558
spec 10466 2939 10467
spec 10463 257 10468
= 117 2939
imp 6400 1938
spec 115 117 1558
spec 10471 2939 10472
= 1 7486
spec 56 117 1558
refl 2939
law 10476
subst 10474 2939 117 10475 10477
mp 10470 10473 10478
mp 10451 10469 10479
= 133 132
imp 10481 89
all 10482
imp 10483 89
= 309 376
imp 10485 89
all 10486
imp 10487 89
= 309 638
imp 10489 89
all 10490
imp 10491 89
= 10457 645
imp 10493 89
all 10494
imp 10495 89
imp 1938 10496
imp 10492 10497
= 309 640
imp 10499 89
all 10500
imp 10501 89
+ 2861 1
= 10503 1021
imp 10504 89
all 10505
imp 10506 89
imp 113 10507
imp 10502 10508
all 10509
= 10503 153
imp 10511 89
all 10512
imp 10513 89
imp 113 10514
imp 570 10515
all 10516
all 10517
spec 162 51 1558
spec 10518 173 10519
spec 10510 117 10520
spec 10498 117 10521
spec 313 17 1558
mp 10488 10522 10523
spec 97 117 1558
mp 10484 10524 10525
mp 10447 10480 10526
mp 10425 10442 10527
mp 10418 10421 10528
mp 537 1558 10529
* 1 10411
+ 10531 132
* 10532 258
+ 10533 5
= 10413 10534
spec 10383 10532 1558
s 547
* 10537 10379
+ 272 10538
* 1 10379
+ 10540 272
* 10541 505
+ 10542 17
= 10539 10543
s 9574
* 8978 589
+ 10546 5
* 10545 10547
+ 589 10548
* 1 10547
+ 10550 589
* 10551 8979
+ 10552 5
= 10549 10553
all 10554
s 9597
* 9009 17
+ 10557 5
* 10556 10558
+ 17 10559
* 1 10558
+ 10561 17
* 10562 9010
+ 10563 5
= 10560 10564
all 10565
all 10566
spec 532 257 1558
spec 10567 132 10568
spec 10555 5 10569
spec 10544 1 10570
mp 10535 10536 10571
intro 10572
mp 10385 10530 10573
intro 10574
mp 10388 1558 10575
= 9652 10393
imp 10577 89
all 10578
imp 10579 89
* 8145 1
= 10581 5
imp 10582 89
all 10583
imp 10584 89
+ 767 5
= 10586 8182
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 8181 10591
imp 10592 89
imp 10585 10593
imp 8189 10594
+ 10546 117
* 10327 10596
= 174 8191
imp 10598 89
all 10599
imp 10600 89
+ 8196 17
= 800 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10601 10607
imp 10608 89
* 8191 1
= 10610 5
imp 10611 89
all 10612
imp 10613 89
+ 800 5
= 10615 10602
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10601 10620
imp 10621 89
imp 10614 10622
imp 10609 10623
all 10624
= 174 8746
imp 10626 89
all 10627
imp 10628 89
+ 8751 17
= 1239 10630
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 10629 10635
imp 10636 89
* 8746 1
= 10638 5
imp 10639 89
all 10640
imp 10641 89
+ 1239 5
= 10643 10630
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 10629 10648
imp 10649 89
imp 10642 10650
imp 10637 10651
all 10652
all 10653
= 1578 539
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 537 10659
imp 10660 89
+ 1578 5
= 10662 539
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 537 10667
imp 10668 89
imp 551 10669
imp 10661 10670
all 10671
all 10672
all 10673
spec 565 589 1558
spec 10674 272 10675
spec 10654 5 10676
spec 10625 1 10677
spec 10595 10597 10678
mp 605 10679 1558
= 9652 10390
imp 10681 89
all 10682
imp 10683 89
* 866 596
s 10685
* 10686 132
s 10687
= 10581 10688
imp 10689 89
all 10690
imp 10691 89
* 10688 5
= 10581 10693
imp 10694 89
all 10695
imp 10696 89
imp 10692 10697
= 10610 17
imp 10699 89
all 10700
imp 10701 89
= 10610 69
imp 10703 89
all 10704
imp 10705 89
imp 10702 10706
all 10707
spec 342 10324 1558
spec 10708 10327 10709
spec 10698 10596 10710
= 7 589
imp 10712 89
all 10713
imp 10714 89
* 6 596
s 10716
* 10717 1
= 10718 10688
imp 10719 89
all 10720
imp 10721 89
imp 10715 10722
spec 10723 5 1558
mp 588 10724 1558
mp 10684 10711 10725
mp 10580 10680 10726
intro 10727
intro 10728
gen 10729
gen 10730
mp 10405 10576 10731
intro 10732
mp 10408 10414 10733
intro 10734
mp 10376 1558 10735
intro 10736
gen 10737
mp 10335 10358 10738
intro 10739
dne 10740
intro 10741
intro 10742
intro 10743
gen 10744
gen 10745
gen 10746
gen 10747
mp 629 10322 10748
intro 10749
mp 537 1558 1558
intro 10751
intro 10752
mp 545 1558 10753
intro 10754
dne 10755
mp 537 1558 10756
mp 543 1558 1558
intro 10758
intro 10759
mp 545 1558 10760
intro 10761
dne 10762
+ 589 17
= 10764 10359
imp 10765 89
all 10766
imp 10767 89
= 9574 17
imp 10769 89
all 10770
+ 596 117
+ 9015 132
= 10772 10773
imp 10774 89
all 10775
imp 10776 89
* 8 8979
+ 10778 117
= 10764 10779
spec 10775 8 1558
* 18 9010
+ 10782 132
= 5921 10783
* 5 8979
+ 10785 117
= 1 596
refl 589
law 10788
subst 10787 589 10786 1558 10789
* 17 9010
+ 10791 132
+ 10792 1
= 10793 10783
* 9010 5
= 1 10795
refl 9574
law 10797
subst 10796 9574 17 1558 10798
subst 2112 17 9574 10799 2114
+ 10792 10795
= 10801 1
* 1 5021
* 5 5021
+ 273 117
+ 10804 10805
+ 5 10806
+ 5012 10807
+ 10803 10808
+ 1 10809
= 1 10783
= 10783 1
+ 10804 273
+ 5 10813
+ 5012 10814
+ 10803 10815
+ 1 10816
+ 10817 117
* 272 589
* 5 10819
* 17 10819
+ 10821 6401
+ 17 10822
+ 927 10823
+ 10820 10824
+ 5 10825
+ 10826 132
= 10827 1
+ 10816 117
+ 1 10829
+ 10825 132
+ 5 10831
= 10832 8
= 10831 1
+ 10815 117
+ 10803 10835
+ 10824 132
+ 10820 10837
+ 10820 1
= 10838 10839
= 10837 1
+ 10814 117
+ 5012 10842
+ 10823 132
+ 927 10844
+ 927 1
= 10845 10846
= 10844 1
+ 10813 117
+ 5 10849
+ 10822 132
+ 17 10851
= 10852 25
+ 10822 1
+ 6401 1
+ 10821 10855
= 10854 10856
* 589 596
* 117 10858
+ 10859 5
+ 10860 1
+ 10859 8
= 10861 10862
all 10863
spec 23 10804 1558
spec 10864 273 10865
spec 10857 117 10866
refl 10850
law 10868
subst 10853 10849 10806 10867 10869
+ 10823 1
+ 17 10854
= 10871 10872
+ 117 8
= 164 10874
all 10875
spec 23 5 1558
spec 10876 10813 10877
spec 10873 117 10878
subst 10848 10850 10807 10870 10879
refl 10843
law 10881
subst 10847 10842 10807 10880 10882
+ 10824 1
+ 927 10871
= 10884 10885
+ 4406 5
+ 10887 1
+ 4406 8
= 10888 10889
all 10890
spec 23 5012 1558
spec 10891 10814 10892
spec 10886 117 10893
subst 10841 10843 10808 10883 10894
refl 10836
law 10896
subst 10840 10835 10808 10895 10897
+ 10825 1
+ 10820 10884
= 10899 10900
* 17 10858
+ 10902 5
+ 10903 1
+ 10902 8
= 10904 10905
all 10906
spec 23 10803 1558
spec 10907 10815 10908
spec 10901 117 10909
subst 10834 10836 10809 10898 10910
refl 10830
law 10912
subst 10833 10829 10809 10911 10913
+ 10826 1
+ 5 10899
= 10915 10916
spec 23 1 1558
spec 22 10816 10918
spec 10917 117 10919
subst 10828 10830 10810 10914 10920
= 10783 3895
= 10782 1
+ 5021 272
+ 51 10924
* 13 10925
+ 5 17
+ 10819 589
+ 51 10928
* 10927 10929
= 10930 1
+ 10803 5012
+ 1 10932
+ 10933 10814
+ 10820 927
+ 5 10935
+ 10936 10823
= 10937 1
+ 10932 10814
+ 1 10939
+ 10935 10823
+ 5 10941
= 10942 8
+ 10935 1
+ 10820 10846
= 10944 10945
spec 10907 5012 10908
spec 10946 10814 10947
refl 10940
law 10949
subst 10943 10939 10816 10948 10950
+ 10936 1
+ 5 10944
= 10952 10953
spec 22 10932 10918
spec 10954 10814 10955
subst 10938 10940 10817 10951 10956
* 1 10925
* 5 10925
+ 10958 10959
* 5 10929
* 17 10929
+ 10961 10962
= 10963 1
+ 10933 10959
+ 10936 10962
= 10966 10952
= 10962 1
* 5 51
* 5 10924
+ 10969 10970
* 17 51
* 17 10928
+ 10972 10973
= 10974 1
+ 5 10970
+ 17 10973
= 10977 25
+ 10819 1
* 17 10979
+ 10821 70
= 10980 10981
* 117 8
+ 153 331
= 10983 10984
all 10985
spec 74 5 1558
spec 10986 5021 10987
spec 10982 272 10988
refl 10976
law 10990
subst 10978 10970 10813 10989 10991
+ 1 10973
= 10974 10993
refl 10971
law 10995
subst 10994 10969 5 5647 10996
subst 10975 10976 10814 10992 10997
* 17 309
+ 10972 70
= 10999 11000
spec 10986 51 10987
spec 11001 10924 11002
subst 10968 10971 10814 10998 11003
refl 10965
law 11005
subst 10967 10959 10814 11004 11006
+ 1 10962
= 10963 11008
= 10961 1
* 1 10924
+ 52 11011
* 5 10928
+ 10969 11013
= 11014 1
+ 1 11011
+ 5 11013
= 11017 8
* 5 10979
+ 10820 59
= 11019 11020
spec 74 1 1558
spec 73 5021 11022
spec 11021 272 11023
refl 11016
law 11025
subst 11018 11011 10932 11024 11026
+ 1 11013
= 11014 11028
spec 53 1 1558
refl 11012
law 11031
subst 11029 52 1 11030 11032
subst 11015 11016 10933 11027 11033
* 5 309
+ 10969 59
= 11035 11036
spec 73 51 11022
spec 11037 10924 11038
subst 11010 11012 10933 11034 11039
refl 10960
law 11041
subst 11009 10958 10933 11040 11042
subst 10964 10965 10934 11007 11043
* 10927 1
+ 59 70
= 11045 11046
spec 80 1 1558
spec 79 5 11048
spec 11047 10925 11049
subst 10931 10960 10934 11044 11050
subst 10931 10934 10817 10957 11051
* 13 8979
* 10927 9010
= 11054 11045
= 9010 1
+ 10924 51
+ 10928 51
= 11058 1
+ 51 272
+ 5021 11060
+ 10819 309
+ 51 10979
= 11062 11063
+ 10858 8
+ 10858 1
+ 5 11066
= 11065 11067
all 11068
spec 34 5021 1558
spec 11069 51 11070
spec 11064 272 11071
+ 5021 5960
+ 589 51
+ 10819 11074
= 11075 10979
+ 1 589
= 1572 11077
spec 15 272 1558
spec 11078 51 11079
refl 11073
law 11081
subst 11076 5960 11060 11080 11082
+ 10928 1
+ 10819 1572
= 11084 11085
+ 10858 5
+ 11087 1
= 11088 11065
all 11089
spec 23 5021 1558
spec 11090 272 11091
spec 11086 51 11092
subst 11059 11073 11061 11083 11093
subst 11059 11061 10925 11072 11094
s 10924
= 1 11058
+ 10924 0
s 11098
+ 10928 0
s 11100
= 11101 198
add0 10924
law 11103
refl 11099
law 11105
subst 11102 11098 10924 11104 11106
addS 10924 0
law 11108
subst 11059 11099 11096 11107 11109
refl 11057
law 11111
subst 11097 11057 11096 11110 11112
= 9010 198
= 9009 1
* 3861 272
* 11060 589
= 11117 1
+ 272 5021
spec 11078 5021 11079
+ 10452 5021
* 51 589
+ 11122 10819
+ 1 10819
= 11123 11124
spec 56 272 1558
refl 11121
law 11127
subst 11125 10452 272 11126 11128
* 11060 1
+ 55 1273
= 11130 11131
spec 3887 132 3888
spec 11132 272 11133
subst 11118 11121 11119 11129 11134
subst 11118 11119 10924 11120 11135
= 9009 3247
= 640 1
= 1 5960
= 5960 1
= 5575 198
add0 132
law 11142
refl 3905
law 11144
subst 11141 3904 132 11143 11145
addS 132 0
law 11147
subst 11140 3905 638 11146 11148
refl 3899
law 11150
subst 11139 3899 638 11149 11151
subst 11138 3899 3861 5963 11152
refl 8978
law 11154
subst 11137 638 3861 11153 11155
subst 11115 11116 10924 11136 11156
refl 8979
law 11158
subst 11114 8978 10924 11157 11159
subst 11056 11096 11057 11113 11160
subst 11056 11057 10925 11095 11161
refl 11053
law 11163
subst 11055 8979 10925 11162 11164
= 10782 9015
spec 10304 1 10305
refl 10778
law 11168
subst 11166 8 13 11167 11169
subst 10923 11053 10926 11165 11170
subst 10923 10926 10817 11052 11171
refl 10779
law 11173
subst 10922 10778 10817 11172 11174
subst 10812 10818 10810 10921 11175
subst 10811 10779 10810 11176 11174
+ 10807 10933
+ 6401 132
+ 10821 11179
+ 17 11180
+ 11181 10936
= 11182 1
+ 5012 10806
+ 10803 11184
+ 1 11185
+ 5 11186
+ 927 11180
+ 10820 11188
+ 5 11189
+ 17 11190
= 11191 1
+ 5 11185
+ 1 11193
+ 17 11189
+ 5 11195
= 11196 8
= 11195 1
+ 5 11184
+ 10803 11199
+ 17 11188
+ 10820 11201
= 11202 10839
+ 17 10846
+ 927 25
= 11204 11205
+ 5 118
= 10874 11207
all 11208
spec 34 5 1558
spec 11209 5012 11210
spec 11206 10806 11211
refl 11200
law 11213
subst 11203 11199 10808 11212 11214
+ 17 10839
+ 10820 25
= 11216 11217
spec 11209 10803 11210
spec 11218 11184 11219
subst 11198 11200 10809 11215 11220
refl 11194
law 11222
subst 11197 11193 10809 11221 11223
spec 11209 1 11210
spec 32 11185 11225
subst 11192 11194 10810 11224 11226
+ 10806 10933
+ 5 11228
+ 11180 10936
+ 17 11230
= 11231 25
= 11230 1
+ 5012 10805
+ 10803 11234
+ 1 11235
+ 10804 11236
+ 927 11179
+ 10820 11238
+ 5 11239
+ 10821 11240
= 11241 1
+ 10804 11235
+ 1 11243
+ 10821 11239
+ 5 11245
= 11246 8
= 11245 1
+ 10804 11234
+ 10803 11249
+ 10821 11238
+ 10820 11251
= 11252 10839
+ 10821 10846
+ 10821 1
+ 927 11255
= 11254 11256
+ 10859 1
+ 5 11258
= 10862 11259
all 11260
spec 34 10804 1558
spec 11261 5012 11262
spec 11257 10805 11263
refl 11250
law 11265
subst 11253 11249 11184 11264 11266
+ 10821 10839
+ 10820 11255
= 11268 11269
spec 11261 10803 11262
spec 11270 11234 11271
subst 11248 11250 11185 11267 11272
refl 11244
law 11274
subst 11247 11243 11185 11273 11275
+ 10821 8
+ 5 11255
= 11277 11278
spec 11261 1 11262
spec 11279 11235 11280
subst 11242 11244 11186 11276 11281
+ 10805 10933
+ 10804 11283
+ 11179 10936
+ 10821 11285
= 11286 11255
= 11285 1
+ 5012 117
+ 10803 11289
+ 1 11290
+ 273 11291
+ 927 132
+ 10820 11293
+ 5 11294
+ 6401 11295
= 11296 1
+ 273 11290
+ 1 11298
+ 6401 11294
+ 5 11300
= 11301 8
= 11300 1
+ 273 11289
+ 10803 11304
+ 6401 11293
+ 10820 11306
= 11307 10839
+ 6401 10846
+ 927 10855
= 11309 11310
+ 7208 8
+ 7208 1
+ 5 11313
= 11312 11314
all 11315
spec 34 273 1558
spec 11316 5012 11317
spec 11311 117 11318
refl 11305
law 11320
subst 11308 11304 11234 11319 11321
+ 6401 10839
+ 10820 10855
= 11323 11324
spec 11316 10803 11317
spec 11325 11289 11326
subst 11303 11305 11235 11322 11327
refl 11299
law 11329
subst 11302 11298 11235 11328 11330
+ 6401 8
+ 5 10855
= 11332 11333
spec 11316 1 11317
spec 11334 11290 11335
subst 11297 11299 11236 11331 11336
+ 117 10933
+ 273 11338
+ 132 10936
+ 6401 11340
= 11341 10855
= 11340 1
+ 117 10932
+ 1 11344
+ 132 10935
+ 5 11346
= 11347 8
= 11346 1
+ 117 5012
+ 10803 11350
+ 132 927
+ 10820 11352
= 11353 10839
spec 3896 5012 3897
refl 11351
law 11356
subst 11354 11350 11289 11355 11357
+ 132 10839
+ 10820 133
= 11359 11360
+ 272 8
+ 5 1334
= 11362 11363
all 11364
spec 34 117 1558
spec 11365 10803 11366
spec 11361 5012 11367
subst 11349 11351 11290 11358 11368
refl 11345
law 11370
subst 11348 11344 11290 11369 11371
spec 11365 1 11366
spec 5954 10932 11373
subst 11343 11345 11291 11372 11374
refl 11339
law 11376
subst 11342 11338 11291 11375 11377
+ 11179 1
+ 6401 133
= 11379 11380
+ 7208 5
+ 11382 1
= 11383 11312
all 11384
spec 23 273 1558
spec 11385 117 11386
spec 11381 10933 11387
subst 11288 11339 11292 11378 11388
subst 11288 11292 11236 11337 11389
refl 11284
law 11391
subst 11287 11283 11236 11390 11392
+ 11180 1
+ 10821 11379
= 11394 11395
spec 10864 10805 10865
spec 11396 10933 11397
subst 11233 11284 11237 11393 11398
subst 11233 11237 11186 11282 11399
refl 11229
law 11401
subst 11232 11228 11186 11400 11402
+ 11181 1
+ 17 11394
= 11404 11405
spec 10876 10806 10877
spec 11406 10933 11407
subst 11183 11229 11187 11403 11408
subst 11183 11187 10810 11227 11409
+ 10807 9574
+ 11181 10795
= 11412 11404
= 10795 1
* 10925 1
* 10929 5
= 11416 1
* 10924 1
+ 55 11418
* 10928 5
+ 238 11420
= 11421 1
+ 1 11418
+ 5 11420
= 11424 8
= 11420 1
+ 5065 1273
* 10819 5
+ 11428 2964
= 11429 1
+ 10803 1273
+ 10820 2964
= 11432 10839
= 1618 3247
spec 66 272 1558
spec 11434 1 11435
refl 11431
law 11437
subst 11433 1273 5012 11436 11438
+ 1 2964
= 11429 11440
= 11428 1
* 132 5012
* 272 927
= 11444 1
* 3719 272
* 273 1
* 5 1273
= 11447 11448
spec 85 132 3375
spec 11449 272 11450
* 1418 272
* 2956 589
= 11453 3247
spec 5013 1 5014
refl 11452
law 11456
subst 11454 1418 3719 11455 11457
= 1 11453
spec 7135 1 7136
spec 5050 272 11460
subst 11459 11452 11443 11461 11457
subst 11445 11452 11446 11458 11462
subst 11445 11446 10803 11451 11463
* 272 2964
= 11465 1273
refl 5066
law 11467
subst 11466 1273 5012 11436 11468
* 10819 1
* 272 1618
= 11470 11471
spec 7135 272 7136
spec 11472 1 11473
subst 11442 5066 11443 11469 11474
subst 11442 11443 10803 11464 11475
refl 11427
law 11477
subst 11441 5065 10803 11476 11478
subst 11430 11431 10932 11439 11479
* 10928 1
+ 11470 1618
= 11481 11482
* 11087 1
* 10858 1
+ 11485 59
= 11484 11486
all 11487
spec 80 5021 1558
spec 11488 272 11489
spec 11483 1 11490
subst 11426 11427 10932 11480 11491
refl 11423
law 11493
subst 11425 11418 10932 11492 11494
+ 1 11420
= 11421 11496
refl 11419
law 11498
subst 11497 55 1 2807 11499
subst 11422 11423 10933 11495 11500
* 10929 1
+ 55 11481
= 11502 11503
spec 3887 10924 3888
spec 11504 1 11505
subst 11417 11419 10933 11501 11506
= 10795 64
subst 11508 8979 10925 11162 10798
subst 11414 11415 10933 11507 11509
refl 11411
law 11511
subst 11413 9574 10933 11510 11512
+ 1 10795
= 10801 11514
= 10792 1
= 10792 3895
= 10791 1
= 10791 70
refl 10785
law 11520
subst 11519 8979 10925 11162 11521
subst 11518 10959 10814 11004 11522
refl 10786
law 11524
subst 11517 10785 10814 11523 11525
subst 11516 10842 10807 10880 11526
+ 10786 9574
refl 11528
law 11529
subst 11515 10786 10807 11527 11530
subst 10802 11411 11178 11513 11531
subst 10802 11178 10810 11410 11532
subst 10802 10810 10779 11177 11533
subst 10794 9574 17 10800 11534
subst 10784 10786 589 10790 11535
mp 10780 10781 11536
intro 11537
mp 10777 1558 11538
intro 11539
gen 11540
mp 10771 1558 11541
intro 11542
dne 11543
mp 10768 1558 11544
intro 11545
gen 11546
mp 542 10763 11547
intro 11548
dne 11549
mp 556 10757 11550
intro 11551
intro 11552
intro 11553
gen 11554
gen 11555
gen 11556
gen 11557
gen 11558
mp 566 10750 11559
intro 11560
+ 5007 17
* 743 11562
+ 117 11563
= 11564 1
* 1 3707
* 1 4416
* 117 117
* 17 11568
* 1 11569
+ 17 4416
+ 5 11571
+ 11570 11572
+ 11567 11573
+ 11566 11574
+ 64 11575
* 5 11562
+ 11577 117
* 11578 638
+ 11579 17
= 1 11580
= 11580 1
+ 11570 11571
+ 11567 11583
+ 11566 11584
+ 64 11585
+ 11586 5
* 5 3712
* 132 132
* 117 11589
* 5 11590
+ 117 5017
+ 11591 11592
+ 5018 11593
+ 11588 11594
+ 3350 11595
+ 11596 17
= 11597 1
+ 11585 5
+ 64 11599
+ 11595 17
+ 3350 11601
+ 3350 1
= 11602 11603
= 11601 1
+ 11584 5
+ 11566 11606
+ 11594 17
+ 11588 11608
+ 11588 1
= 11609 11610
= 11608 1
+ 11583 5
+ 11567 11613
+ 11593 17
+ 5018 11615
+ 5018 1
= 11616 11617
= 11615 1
+ 11571 5
+ 11570 11620
+ 11592 17
+ 11591 11622
+ 11591 1
= 11623 11624
= 11622 1
+ 5 4416
+ 17 11627
+ 117 25
+ 17 118
= 11629 11630
spec 5955 5 5956
spec 11631 4416 11632
+ 4416 5
+ 17 11634
+ 5017 17
+ 117 11636
= 11637 118
+ 5017 1
+ 1 5017
= 11639 11640
spec 15 4416 1558
spec 11641 5 11642
refl 11635
law 11644
subst 11638 11634 11627 11643 11645
+ 11592 1
+ 117 11639
= 11647 11648
spec 5973 4416 5974
spec 11649 5 11650
subst 11626 11635 11628 11646 11651
subst 11626 11628 11572 11633 11652
refl 11621
law 11654
subst 11625 11620 11572 11653 11655
+ 11593 1
+ 11591 11647
= 11657 11658
* 272 272
* 132 11660
* 17 11661
+ 11662 5
+ 11663 1
+ 11662 8
= 11664 11665
all 11666
spec 23 11570 1558
spec 11667 11571 11668
spec 11659 5 11669
subst 11619 11621 11573 11656 11670
refl 11614
law 11672
subst 11618 11613 11573 11671 11673
+ 11594 1
+ 5018 11657
= 11675 11676
* 17 5021
+ 11678 5
+ 11679 1
+ 11678 8
= 11680 11681
all 11682
spec 23 11567 1558
spec 11683 11583 11684
spec 11677 5 11685
subst 11612 11614 11574 11674 11686
refl 11607
law 11688
subst 11611 11606 11574 11687 11689
+ 11595 1
+ 11588 11675
= 11691 11692
* 17 874
+ 11694 5
+ 11695 1
+ 11694 8
= 11696 11697
all 11698
spec 23 11566 1558
spec 11699 11584 11700
spec 11693 5 11701
subst 11605 11607 11575 11690 11702
refl 11600
law 11704
subst 11604 11599 11575 11703 11705
+ 11596 1
+ 3350 11691
= 11707 11708
+ 11634 1
+ 4416 8
= 11710 11711
all 11712
spec 23 64 1558
spec 11713 11585 11714
spec 11709 5 11715
subst 11598 11600 11576 11706 11716
= 11580 42
= 11579 1
+ 11567 17
+ 64 11720
* 11721 3859
+ 5018 117
+ 3350 11723
* 11724 3861
= 11725 1
+ 64 11566
+ 11727 11584
+ 3350 11588
+ 11729 1
+ 3350 11610
= 11730 11731
spec 11713 11566 11714
spec 11732 11584 11733
* 64 3859
* 11720 3859
+ 11735 11736
* 3350 3861
* 11723 3861
+ 11738 11739
= 11740 1
+ 11727 11736
+ 11729 11739
= 11743 11730
= 11739 1
+ 11567 11570
+ 11746 11571
+ 5018 11591
+ 11748 1
+ 5018 11624
= 11749 11750
spec 11683 11570 11684
spec 11751 11571 11752
* 11567 3859
* 17 3859
+ 11754 11755
* 5018 3861
* 117 3861
+ 11757 11758
= 11759 1
+ 11746 11755
+ 11748 11758
= 11762 11749
= 11758 1
+ 10972 4416
* 117 51
+ 11766 5017
= 11767 11640
spec 53 17 1558
refl 11765
law 11770
subst 11768 10972 17 11769 11771
* 117 309
+ 11766 331
= 11773 11774
* 132 8
+ 2917 1418
= 11776 11777
all 11778
spec 74 17 1558
spec 11779 51 11780
spec 11775 117 11781
subst 11764 11765 11571 11772 11782
refl 11761
law 11784
subst 11763 11755 11571 11783 11785
+ 1 11758
= 11759 11787
= 11757 1
* 11567 51
* 11567 117
+ 11790 11791
* 5018 51
* 5018 132
+ 11793 11794
= 11795 1
+ 11567 11791
+ 5018 11794
= 11798 11617
= 11794 1
* 4416 117
* 1 11801
* 5017 132
* 5 11803
= 11804 59
* 5017 1
* 117 1418
= 11806 11807
all 5843
spec 86 17 1558
spec 11809 117 11810
spec 11808 117 11811
refl 11802
law 11813
subst 11805 11801 11569 11812 11814
* 5018 1
* 5 11806
= 11816 11817
spec 85 4416 3375
spec 11818 117 11819
subst 11800 11802 11570 11815 11820
refl 11797
law 11822
subst 11799 11791 11570 11821 11823
+ 1 11794
= 11795 11825
spec 53 11567 1558
refl 11792
law 11828
subst 11826 11790 11567 11827 11829
subst 11796 11797 11746 11824 11830
* 5018 309
+ 11793 11816
= 11832 11833
* 11678 8
* 11678 5
* 11678 1
+ 11836 11837
= 11835 11838
all 11839
spec 74 11567 1558
spec 11840 51 11841
spec 11834 117 11842
subst 11789 11792 11746 11831 11843
refl 11756
law 11845
subst 11788 11754 11746 11844 11846
subst 11760 11761 11747 11786 11847
* 11723 1
+ 11816 331
= 11849 11850
* 11679 1
+ 11837 59
= 11852 11853
all 11854
spec 80 11567 1558
spec 11855 17 11856
spec 11851 3859 11857
subst 11745 11756 11747 11848 11858
subst 11745 11747 11584 11753 11859
refl 11742
law 11861
subst 11744 11736 11584 11860 11862
+ 1 11739
= 11740 11864
= 11738 1
* 64 51
* 64 117
+ 11867 11868
* 3350 51
* 3350 132
+ 11870 11871
= 11872 1
+ 64 11868
+ 3350 11871
= 11875 11603
* 3350 1
* 5 70
= 11877 11878
spec 85 5 3375
spec 11879 117 11880
refl 11874
law 11882
subst 11876 11868 11566 11881 11883
+ 1 11871
= 11872 11885
spec 53 64 1558
refl 11869
law 11888
subst 11886 11867 64 11887 11889
subst 11873 11874 11727 11884 11890
* 3350 309
+ 11870 11877
= 11892 11893
* 4416 8
* 4416 5
* 4416 1
+ 11896 11897
= 11895 11898
all 11899
spec 74 64 1558
spec 11900 51 11901
spec 11894 117 11902
subst 11866 11869 11727 11891 11903
refl 11737
law 11905
subst 11865 11735 11727 11904 11906
subst 11741 11742 11728 11863 11907
* 11724 1
+ 11877 11849
= 11909 11910
* 11634 1
+ 11897 59
= 11912 11913
all 11914
spec 80 64 1558
spec 11915 11720 11916
spec 11911 3859 11917
subst 11726 11737 11728 11908 11918
subst 11726 11728 11586 11734 11919
* 11721 376
* 11724 638
= 11922 11909
refl 11921
law 11924
subst 11923 376 3859 3918 11925
* 1 638
= 11579 11927
= 11578 1
+ 64 11567
+ 11930 17
+ 3350 5018
+ 11932 1
+ 3350 11617
= 11933 11934
spec 11713 11567 11714
spec 11935 17 11936
= 11578 5921
= 11577 1
* 1 11627
* 5 25
+ 3350 59
= 11941 11942
spec 73 5 11022
spec 11943 4416 11944
= 11577 59
= 11562 1
= 11562 42
spec 3720 17 3721
refl 522
law 11950
subst 11948 426 4416 11949 11951
subst 11947 11634 11627 11643 11952
refl 525
law 11954
subst 11946 522 11627 11953 11955
subst 11939 11940 11930 11945 11956
refl 526
law 11958
subst 11938 525 11930 11957 11959
subst 11929 11931 11721 11937 11960
refl 527
law 11962
subst 11928 526 11721 11961 11963
subst 11719 11921 11722 11926 11964
subst 11719 11722 11586 11920 11965
refl 528
law 11967
subst 11718 527 11586 11966 11968
subst 11582 11587 11576 11717 11969
subst 11581 528 11576 11970 11968
+ 11570 11627
+ 11567 11972
+ 11566 11973
+ 64 11974
+ 17 11975
+ 17 5017
+ 11591 11977
+ 5018 11978
+ 11588 11979
+ 3350 11980
+ 117 11981
= 11982 1
+ 17 11974
+ 64 11984
+ 117 11980
+ 3350 11986
= 11987 11603
= 11986 1
+ 17 11973
+ 11566 11990
+ 117 11979
+ 11588 11992
= 11993 11610
= 11992 1
+ 17 11972
+ 11567 11996
+ 117 11978
+ 5018 11998
= 11999 11617
= 11998 1
+ 11570 11628
+ 117 11977
+ 11591 12003
= 12004 11624
refl 12002
law 12006
subst 12005 11628 11572 11633 12007
+ 117 11624
+ 11591 118
= 12009 12010
spec 5955 11570 5956
spec 12011 11627 12012
subst 12001 12002 11573 12008 12013
refl 11997
law 12015
subst 12000 11996 11573 12014 12016
+ 117 11617
+ 5018 118
= 12018 12019
spec 5955 11567 5956
spec 12020 11972 12021
subst 11995 11997 11574 12017 12022
refl 11991
law 12024
subst 11994 11990 11574 12023 12025
+ 117 11610
+ 11588 118
= 12027 12028
spec 5955 11566 5956
spec 12029 11973 12030
subst 11989 11991 11575 12026 12031
refl 11985
law 12033
subst 11988 11984 11575 12032 12034
+ 117 11603
+ 3350 118
= 12036 12037
spec 5955 64 5956
spec 12038 11974 12039
subst 11983 11985 11576 12035 12040
= 11564 118
= 11563 1
+ 1 1048
+ 51 12044
* 12045 11627
+ 5 5024
+ 51 12047
* 12048 11977
= 12049 1
+ 11566 11746
+ 64 12051
+ 11627 12052
+ 11588 11748
+ 3350 12054
+ 11977 12055
= 12056 1
+ 11570 4416
+ 11567 12058
+ 11566 12059
+ 64 12060
+ 5 12061
+ 11591 5017
+ 5018 12063
+ 11588 12064
+ 3350 12065
+ 17 12066
= 12067 1
+ 5 12060
+ 64 12069
+ 17 12065
+ 3350 12071
= 12072 11603
= 12071 1
+ 5 12059
+ 11566 12075
+ 17 12064
+ 11588 12077
= 12078 11610
= 12077 1
+ 5 12058
+ 11567 12081
+ 17 12063
+ 5018 12083
= 12084 11617
+ 17 11624
+ 11591 25
= 12086 12087
spec 11209 11570 11210
spec 12088 4416 12089
refl 12082
law 12091
subst 12085 12081 11972 12090 12092
+ 17 11617
+ 5018 25
= 12094 12095
spec 11209 11567 11210
spec 12096 12058 12097
subst 12080 12082 11973 12093 12098
refl 12076
law 12100
subst 12079 12075 11973 12099 12101
+ 17 11610
+ 11588 25
= 12103 12104
spec 11209 11566 11210
spec 12105 12059 12106
subst 12074 12076 11974 12102 12107
refl 12070
law 12109
subst 12073 12069 11974 12108 12110
+ 17 11603
+ 3350 25
= 12112 12113
spec 11209 64 11210
spec 12114 12060 12115
subst 12068 12070 11975 12111 12116
+ 4416 12052
+ 5 12118
+ 5017 12055
+ 17 12120
= 12121 25
= 12120 1
+ 4416 12051
+ 64 12124
+ 5017 12054
+ 3350 12126
= 12127 11603
= 12126 1
+ 4416 11746
+ 11566 12130
+ 5017 11748
+ 11588 12132
= 12133 11610
= 12132 1
+ 4416 11570
+ 11567 12136
+ 5017 11591
+ 5018 12138
= 12139 11617
spec 11641 11570 11642
refl 12137
law 12142
subst 12140 12136 12058 12141 12143
+ 5017 11617
+ 5018 11639
= 12145 12146
+ 5021 8
+ 5021 1
+ 5 12149
= 12148 12150
all 12151
spec 34 4416 1558
spec 12152 11567 12153
spec 12147 11570 12154
subst 12135 12137 12059 12144 12155
refl 12131
law 12157
subst 12134 12130 12059 12156 12158
+ 5017 11610
+ 11588 11639
= 12160 12161
spec 12152 11566 12153
spec 12162 11746 12163
subst 12129 12131 12060 12159 12164
refl 12125
law 12166
subst 12128 12124 12060 12165 12167
+ 5017 11603
+ 3350 11639
= 12169 12170
spec 12152 64 12153
spec 12171 12051 12172
subst 12123 12125 12061 12168 12173
refl 12119
law 12175
subst 12122 12118 12061 12174 12176
+ 11977 1
+ 17 11639
= 12178 12179
spec 10876 4416 10877
spec 12180 12052 12181
subst 12057 12119 12062 12177 12182
subst 12057 12062 11975 12117 12183
* 51 11627
* 12044 11627
+ 12185 12186
* 51 11977
* 12047 11977
+ 12188 12189
= 12190 1
+ 11627 12186
+ 11977 12189
= 12193 12178
= 12189 1
+ 11566 11570
+ 11930 12196
+ 11588 11591
+ 11932 12198
= 12199 1
+ 11567 12196
+ 64 12201
+ 5018 12198
+ 3350 12203
= 12204 11603
+ 5018 11610
+ 11588 11617
= 12206 12207
+ 11678 1
+ 5 12209
= 11681 12210
all 12211
spec 34 11567 1558
spec 12212 11566 12213
spec 12208 11570 12214
refl 12202
law 12216
subst 12205 12201 12051 12215 12217
spec 11935 12196 11936
subst 12200 12202 12052 12218 12219
* 1048 11627
+ 11940 12221
* 5 11977
* 5024 11977
+ 12223 12224
= 12225 1
+ 11930 12221
+ 11932 12224
= 12228 11933
= 12224 1
* 1048 5
* 1048 4416
+ 12231 12232
* 5024 17
* 5024 5017
+ 12234 12235
= 12236 1
+ 11566 12232
+ 11588 12235
= 12239 11610
= 12235 1
* 117 4416
* 1 12242
* 132 5017
* 5 12244
= 12245 59
= 12244 1
* 426 117
* 5007 132
= 12249 3719
refl 12248
law 12251
subst 12250 426 4416 11949 12252
= 1 12249
* 5007 1
* 132 331
= 12255 12256
spec 5051 17 5052
spec 12257 117 12258
subst 12254 12248 12242 12259 12252
subst 12247 12248 11801 12253 12260
subst 12247 11801 11569 11812 12261
refl 12243
law 12263
subst 12246 12242 11569 12262 12264
spec 5832 4416 5833
subst 12241 12243 11570 12265 12266
refl 12238
law 12268
subst 12240 12232 11570 12267 12269
+ 1 12235
= 12236 12271
= 12234 1
* 1 153
* 5 151
= 12275 59
refl 12274
law 12277
subst 12276 153 3707 3722 12278
spec 5832 5 5833
subst 12273 12274 11566 12279 12280
refl 12233
law 12282
subst 12272 12231 11566 12281 12283
subst 12237 12238 12196 12270 12284
* 5024 25
+ 12234 5830
= 12286 12287
* 5026 8
* 5026 5
* 5026 1
+ 12290 12291
= 12289 12292
all 12293
spec 74 1048 1558
spec 12294 5 12295
spec 12288 4416 12296
subst 12230 12233 12196 12285 12297
refl 12227
law 12299
subst 12229 12221 12196 12298 12300
+ 1 12224
= 12225 12302
refl 12222
law 12304
subst 12303 11940 11930 11945 12305
subst 12226 12227 12197 12301 12306
* 12047 1
+ 59 5830
= 12308 12309
spec 79 1048 11048
spec 12310 11627 12311
subst 12195 12222 12197 12307 12312
subst 12195 12197 12052 12220 12313
refl 12192
law 12315
subst 12194 12186 12052 12314 12316
+ 1 12189
= 12190 12318
= 12188 1
* 51 4416
+ 238 12321
* 51 5017
+ 2861 12323
= 12324 1
+ 5 12321
+ 17 12323
= 12327 25
spec 56 4416 1558
refl 12326
law 12330
subst 12328 12321 4416 12329 12331
+ 1 12323
= 12324 12333
refl 12322
law 12335
subst 12334 238 5 3875 12336
subst 12325 12326 11627 12332 12337
* 51 25
+ 2861 55
= 12339 12340
* 51 8
+ 238 55
= 12342 12343
all 12344
spec 74 51 1558
spec 12345 5 12346
spec 12341 4416 12347
subst 12320 12322 11627 12338 12348
refl 12187
law 12350
subst 12319 12185 11627 12349 12351
subst 12191 12192 12053 12317 12352
* 12048 1
+ 55 12308
= 12354 12355
spec 3887 12044 3888
spec 12356 11627 12357
subst 12050 12187 12053 12353 12358
subst 12050 12053 11975 12184 12359
* 12045 522
* 12048 11562
= 12362 12354
refl 12361
law 12364
subst 12363 522 11627 11953 12365
* 1 11562
= 11563 12367
= 743 1
+ 12044 51
+ 12047 51
= 12371 1
+ 51 1048
+ 1 12373
+ 5 309
+ 51 8
= 12375 12376
spec 34 1 1558
spec 33 51 12378
spec 12377 1048 12379
+ 1048 51
+ 1 12381
+ 5024 51
+ 5 12383
= 12384 8
+ 5024 1
+ 1 5024
= 12386 12387
spec 15 1048 1558
spec 12388 51 12389
refl 12382
law 12391
subst 12385 12381 12373 12390 12392
+ 12047 1
+ 5 12386
= 12394 12395
spec 22 1048 10918
spec 12396 51 12397
subst 12372 12382 12374 12393 12398
subst 12372 12374 12045 12380 12399
s 12044
= 1 12371
+ 12044 0
s 12403
+ 12047 0
s 12405
= 12406 198
add0 12044
law 12408
refl 12404
law 12410
subst 12407 12403 12044 12409 12411
addS 12044 0
law 12413
subst 12372 12404 12401 12412 12414
refl 12370
law 12416
subst 12402 12370 12401 12415 12417
= 743 198
= 645 1
* 3859 1
* 3861 5
= 12422 1
+ 55 331
+ 238 2917
= 12425 1
+ 1 331
+ 5 2917
= 12428 8
refl 12427
law 12430
subst 12429 331 1048 5836 12431
+ 1 2917
= 12425 12433
refl 12424
law 12435
subst 12434 55 1 2807 12436
subst 12426 12427 12044 12432 12437
spec 3882 1 3889
subst 12423 12424 12044 12438 12439
= 645 64
refl 381
law 12442
subst 12441 376 3859 3918 12443
subst 12420 12421 12044 12440 12444
refl 521
law 12446
subst 12419 381 12044 12445 12447
subst 12369 12401 12370 12418 12448
subst 12369 12370 12045 12400 12449
refl 523
law 12451
subst 12368 521 12045 12450 12452
subst 12043 12361 12046 12366 12453
subst 12043 12046 11975 12360 12454
refl 524
law 12456
subst 12042 523 11975 12455 12457
subst 11565 11976 11576 12041 12458
subst 11565 11576 528 11971 12459
gen 12460
gen 12461
gen 12462
gen 12463
mp 533 11561 12464
intro 12465
imp 500 10331
all 12467
imp 12468 89
all 12469
imp 12470 89
imp 209 12471
all 12472
spec 12472 1 1558
mp 97 12474 3016
intro 12475
imp 380 10331
all 12477
imp 12478 89
all 12479
imp 12480 89
imp 456 12481
imp 12472 12482
all 12483
imp 2703 511
all 12485
imp 12486 89
all 12487
imp 12488 89
imp 102 12489
ind 12472
* 6 117
s 12492
* 12493 1
* 258 0
s 12495
= 12494 12496
imp 12497 89
all 12498
imp 12499 89
imp 2703 12500
all 12501
spec 12487 0 1558
mp 12502 12503 2730
intro 12504
intro 12505
mp 12490 12491 12506
spec 9533 5 9534
mp 107 12508 9536
mp 456 12509 1558
mp 209 1558 12510
= 7 638
imp 12512 89
all 12513
imp 12514 89
* 9010 17
s 12516
= 10341 12517
imp 12518 89
all 12519
imp 12520 89
imp 12515 12521
all 12522
imp 12523 89
all 12524
imp 12525 89
* 461 5
= 12527 10545
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
= 118 117
imp 12534 89
all 12535
imp 12536 89
* 591 5
= 12538 10556
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 3603 12545
imp 10484 12546
imp 9008 12547
imp 9005 12548
imp 8559 9058
imp 322 12550
all 12551
* 762 5
s 10581
= 12553 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 456 12561
imp 9139 12562
imp 12552 12563
imp 9054 12564
all 12565
= 309 596
imp 12567 89
all 12568
imp 12569 89
= 59 767
imp 12571 89
all 12572
imp 12573 89
imp 441 12574
imp 322 12575
all 12576
* 795 5
* 8265 1
s 12579
= 12578 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 456 12587
imp 452 12588
imp 12577 12589
imp 12570 12590
all 12591
all 12592
spec 477 117 1558
spec 12593 17 12594
spec 12566 17 12595
spec 12549 5 12596
mp 437 12597 1558
mp 448 12598 1558
spec 97 17 1558
mp 12537 12599 12600
mp 817 12601 1558
= 7 640
imp 12603 89
all 12604
imp 12605 89
* 10686 17
s 12607
= 10718 12608
imp 12609 89
all 12610
imp 12611 89
imp 12606 12612
all 12613
imp 12614 89
all 12615
imp 12616 89
= 7 866
imp 12618 89
all 12619
imp 12620 89
* 9283 1
* 9314 17
s 12623
= 12622 12624
imp 12625 89
all 12626
imp 12627 89
imp 12621 12628
all 12629
imp 12630 89
all 12631
imp 12632 89
* 132 12608
+ 12634 17
* 10686 12635
s 12636
= 10718 12637
imp 12638 89
all 12639
imp 12640 89
imp 12606 12641
all 12642
* 17 10545
+ 12644 1
spec 12631 12645 1558
* 795 1
= 12647 5
imp 12648 89
all 12649
imp 12650 89
s 10795
* 10390 12652
* 117 12652
+ 12654 5
* 9010 12655
s 12656
= 1 12637
* 10686 1
s 12659
* 132 12660
+ 12661 1
* 10686 12662
s 12663
* 10688 12660
= 12664 12665
* 9314 1
s 12667
* 5 12668
+ 12669 1
* 9314 12670
s 12671
* 9314 5
s 12673
* 12674 12668
= 12672 12675
all 12676
spec 488 9010 1558
spec 12677 117 12678
spec 12666 5 12679
refl 12657
law 12681
subst 12658 12657 12653 12680 12682
imp 3414 89
* 10688 12608
= 10718 12685
imp 12686 89
all 12687
imp 12688 89
* 9314 272
s 12690
= 12647 12691
imp 12692 89
all 12693
imp 12694 89
* 12691 5
= 12647 12696
imp 12697 89
all 12698
imp 12699 89
imp 12695 12700
= 10638 17
imp 12702 89
all 12703
imp 12704 89
= 10638 69
imp 12706 89
all 12707
imp 12708 89
imp 12705 12709
all 12710
* 198 589
s 12712
spec 342 12713 1558
spec 12711 10390 12714
spec 12701 12652 12715
= 12622 12691
imp 12717 89
all 12718
imp 12719 89
imp 10715 12720
spec 12721 1 1558
spec 214 132 10278
spec 345 1 1558
spec 344 132 12724
mp 12606 12725 1558
mp 8412 12723 12726
mp 12684 12727 1558
mp 2991 12722 12728
mp 10722 12716 12729
mp 12689 1558 12730
intro 12731
* 9314 117
s 12733
* 12691 12734
= 12622 12735
imp 12736 89
all 12737
imp 12738 89
subst 2122 1 132 1558 2171
* 866 767
s 12741
* 12742 1
= 12743 5
imp 12744 89
all 12745
imp 12746 89
* 12652 10390
= 1 12685
* 10688 1
* 1 10688
= 12750 12751
spec 66 10390 1558
spec 12752 12652 12753
refl 12653
law 12755
subst 12749 12653 12748 12754 12756
* 8235 1
= 12758 12608
imp 12759 89
all 12760
imp 12761 89
= 12743 12734
imp 12763 89
all 12764
imp 12765 89
* 12734 5
= 12743 12767
imp 12768 89
all 12769
imp 12770 89
imp 12766 12771
* 1286 800
s 12773
* 12774 1
= 12775 17
imp 12776 89
all 12777
imp 12778 89
= 12775 69
imp 12780 89
all 12781
imp 12782 89
imp 12779 12783
all 12784
spec 342 8206 1558
spec 12785 12652 12786
spec 12772 10390 12787
* 8206 17
= 12789 12652
spec 12760 17 1558
mp 12790 12791 1558
intro 12792
mp 12762 12788 12793
subst 12747 12748 12653 12757 12794
subst 12739 132 1 12740 12795
mp 12689 1558 12796
intro 12797
mp 12684 12732 12798
intro 12799
dne 12800
subst 12651 12653 12657 12683 12801
intro 12802
gen 12803
mp 12643 12646 12804
intro 12805
mp 12633 1558 12806
intro 12807
gen 12808
mp 12530 1558 12809
intro 12810
dne 12811
mp 12617 1558 12812
intro 12813
gen 12814
mp 12533 12602 12815
intro 12816
dne 12817
mp 12526 1558 12818
intro 12819
gen 12820
mp 12470 12511 12821
intro 12822
dne 12823
intro 12824
intro 12825
gen 12826
mp 12484 12507 12827
mp 12473 12476 12828
intro 12829
intro 12830
gen 12831
gen 12832
mp 520 12466 12833
intro 12834
* 17 3673
+ 12836 5
* 117 12837
s 12838
= 12839 1
* 17 17
* 5 12841
* 1 12842
+ 1369 3350
+ 12843 12844
+ 51 12845
s 426
* 12847 3673
= 1 12848
= 12848 1
+ 51 3350
+ 51 1369
* 12851 12852
+ 51 4416
* 12854 3708
= 12855 1
+ 12843 3350
+ 12852 12857
* 5 11569
+ 12859 4416
+ 3708 12860
= 12861 1
+ 1369 12857
+ 51 12863
+ 3707 12860
+ 51 12865
= 12866 309
+ 12859 1
+ 3707 12868
+ 3707 1
+ 12859 12870
= 12869 12871
+ 3712 8
+ 5 3713
= 12873 12874
all 12875
spec 34 1369 1558
spec 12876 12843 12877
spec 12872 3350 12878
refl 12864
law 12880
subst 12867 12863 12845 12879 12881
+ 3708 1
+ 51 12870
= 12883 12884
+ 3883 1
= 12886 12376
all 12887
spec 23 51 1558
spec 12888 1369 12889
spec 12885 12857 12890
subst 12862 12864 12846 12882 12891
* 51 12852
* 3350 12852
+ 12893 12894
* 51 3708
* 4416 3708
+ 12896 12897
= 12898 1
+ 12852 12894
+ 3708 12897
= 12901 12883
= 12897 1
+ 3350 12843
+ 4416 1
+ 1 4416
= 12905 12906
spec 15 3350 1558
spec 12907 12843 12908
* 3350 1369
+ 11870 12910
* 4416 51
* 4416 3707
+ 12912 12913
= 12914 1
+ 3350 12910
+ 4416 12913
= 12917 12905
= 12913 1
* 1 12841
* 5 12920
* 5 11568
* 17 12922
= 12923 1
* 64 12841
spec 11879 12841 11880
* 59 12841
* 69 11568
* 1 11568
= 12928 12929
= 70 1369
spec 66 5 1558
spec 12931 1 12932
refl 12927
law 12934
subst 12930 59 64 12933 12935
= 1 12928
spec 5036 1 5037
spec 84 12841 12938
subst 12937 12927 12921 12939 12935
subst 12924 12927 12925 12936 12940
subst 12924 12925 12843 12926 12941
* 17 1369
* 5 12943
* 117 3707
* 17 12945
= 12946 70
= 12945 1
* 1369 17
* 3707 1
* 5 331
= 12950 12951
spec 85 17 3375
spec 12952 17 12953
* 70 17
* 153 117
= 12956 1048
= 331 1048
spec 66 17 1558
spec 12958 1 12959
refl 12955
law 12961
subst 12957 70 1369 12960 12962
= 1 12956
spec 11809 1 11810
spec 5035 17 12965
subst 12964 12955 12943 12966 12962
subst 12948 12955 12949 12963 12967
subst 12948 12949 12920 12954 12968
refl 12944
law 12970
subst 12947 12943 12920 12969 12971
* 17 331
= 11897 12973
spec 5036 17 5037
spec 12974 1369 12975
subst 12919 12944 12921 12972 12976
subst 12919 12921 12843 12942 12977
refl 12916
law 12979
subst 12918 12910 12843 12978 12980
+ 1 12913
= 12914 12982
spec 53 3350 1558
refl 12911
law 12985
subst 12983 11870 3350 12984 12986
subst 12915 12916 12904 12981 12987
* 4416 309
+ 12912 11897
= 12989 12990
* 5017 8
+ 5020 11806
= 12992 12993
all 12994
spec 74 3350 1558
spec 12995 51 12996
spec 12991 1369 12997
subst 12903 12911 12904 12988 12998
subst 12903 12904 12857 12909 12999
refl 12900
law 13001
subst 12902 12894 12857 13000 13002
+ 1 12897
= 12898 13004
= 12896 1
* 51 51
* 51 1369
+ 13007 13008
* 51 3707
+ 13007 13010
= 13011 1
+ 51 13008
+ 51 13010
= 13014 309
spec 56 1369 1558
refl 13013
law 13017
subst 13015 13008 1369 13016 13018
+ 1 13010
= 13011 13020
spec 56 51 1558
refl 13009
law 13023
subst 13021 13007 51 13022 13024
subst 13012 13013 12852 13019 13025
* 51 309
+ 13007 55
= 13027 13028
spec 12345 51 12346
spec 13029 1369 13030
subst 13006 13009 12852 13026 13031
refl 12895
law 13033
subst 13005 12893 12852 13032 13034
subst 12899 12900 12858 13003 13035
* 12854 1
+ 55 11897
= 13037 13038
spec 3887 3350 3888
spec 13039 12852 13040
subst 12856 12895 12858 13036 13041
subst 12856 12858 12846 12892 13042
* 12851 479
* 12854 3673
= 13045 13037
= 3673 1
+ 1369 51
+ 1 3707
= 12870 13049
spec 15 1369 1558
spec 13050 51 13051
s 1369
= 1 3711
= 3711 1
+ 1369 0
s 13056
= 3733 198
add0 1369
law 13059
refl 13057
law 13061
subst 13058 13056 1369 13060 13062
addS 1369 0
law 13064
subst 13055 13057 13053 13063 13065
refl 13048
law 13067
subst 13054 13048 13053 13066 13068
= 3673 198
refl 479
law 13071
subst 13070 70 1369 12960 13072
subst 13047 13053 13048 13069 13073
subst 13047 13048 12852 13052 13074
refl 13044
law 13076
subst 13046 479 12852 13075 13077
* 1 3673
= 12848 13079
= 12847 1
+ 3350 51
spec 12907 51 12908
s 3350
+ 4416 51
= 1 13085
= 13085 1
+ 3350 0
s 13088
+ 4416 0
s 13090
= 13091 198
add0 3350
law 13093
refl 13089
law 13095
subst 13092 13088 3350 13094 13096
addS 3350 0
law 13098
subst 13087 13089 13084 13097 13099
refl 13082
law 13101
subst 13086 13082 13084 13100 13102
= 12847 198
spec 12958 5 12959
refl 484
law 13106
subst 13104 69 3350 13105 13107
subst 13081 13084 13082 13103 13108
subst 13081 13082 12851 13083 13109
refl 485
law 13111
subst 13080 484 12851 13110 13112
subst 12850 13044 12853 13078 13113
subst 12850 12853 12846 13043 13114
subst 12849 485 12846 13115 13112
+ 12845 51
+ 3707 4416
+ 12859 13118
+ 13119 51
= 13120 1
+ 51 12844
+ 12843 13122
+ 12859 309
+ 51 12868
= 13124 13125
* 17 11590
+ 13127 8
+ 13127 1
+ 5 13129
= 13128 13130
all 13131
spec 34 12843 1558
spec 13132 51 13133
spec 13126 12844 13134
+ 12844 51
+ 12843 13136
+ 13118 51
+ 12859 13138
= 13139 12868
= 13138 1
+ 1369 12851
+ 3707 309
= 13143 12884
spec 12876 51 12877
spec 13144 3350 13145
+ 1369 13082
+ 3707 13085
= 13148 12870
refl 13147
law 13150
subst 13149 13082 12851 13083 13151
+ 13118 1
+ 3707 12905
= 13153 13154
+ 3712 5
+ 13156 1
= 13157 12873
all 13158
spec 23 1369 1558
spec 13159 3350 13160
spec 13155 51 13161
subst 13141 13147 13142 13152 13162
subst 13141 13142 13122 13146 13163
refl 13137
law 13165
subst 13140 13136 13122 13164 13166
+ 13119 1
+ 12859 13153
= 13168 13169
+ 13127 5
+ 13171 1
= 13172 13128
all 13173
spec 23 12843 1558
spec 13174 12844 13175
spec 13170 51 13176
subst 13121 13137 13123 13167 13177
subst 13121 13123 12846 13135 13178
s 12845
= 1 13120
+ 12845 0
s 13182
+ 13119 0
s 13184
= 13185 198
add0 12845
law 13187
refl 13183
law 13189
subst 13186 13182 12845 13188 13190
addS 12845 0
law 13192
subst 13121 13183 13180 13191 13193
refl 13117
law 13195
subst 13181 13117 13180 13194 13196
= 12839 198
= 12838 1
* 1 3350
+ 13200 5
+ 1 13201
* 17 13202
* 5 4416
+ 13204 17
+ 5 13205
* 117 13206
= 13207 1
* 17 13201
+ 70 13209
* 117 13205
+ 153 13211
= 13212 1
+ 1369 13209
+ 3707 13211
= 13215 12870
= 13211 1
* 17 13200
+ 13218 69
* 117 13204
+ 13220 426
= 13221 1
+ 12843 69
+ 12859 426
= 13224 12868
refl 13223
law 13226
subst 13225 69 3350 13105 13227
+ 1 426
= 13221 13229
= 13220 1
* 17 3350
* 1 13232
* 5 12242
= 13234 59
= 12242 1
* 3350 17
spec 12974 17 12975
* 69 17
= 12248 1048
refl 13239
law 13241
subst 13240 69 3350 13105 13242
= 1 12248
* 117 70
= 1225 13245
spec 11809 5 11810
spec 13246 17 13247
subst 13244 13239 13232 13248 13242
subst 13236 13239 13237 13243 13249
subst 13236 13237 12842 13238 13250
refl 13233
law 13252
subst 13235 13232 12842 13251 13253
* 1369 3350
spec 12952 3350 12953
* 70 3350
* 153 4416
= 13258 11567
refl 13257
law 13260
subst 13259 70 1369 12960 13261
= 1 13258
spec 5035 3350 12965
subst 13263 13257 13218 13264 13261
subst 13231 13257 13255 13262 13265
subst 13231 13255 13233 13256 13266
subst 13231 13233 12843 13254 13267
refl 13219
law 13269
subst 13230 13218 12843 13268 13270
subst 13222 13223 12857 13228 13271
+ 13204 1
* 117 13273
+ 13220 331
= 13274 13275
spec 11779 13200 11780
spec 13276 5 13277
subst 13217 13219 12857 13272 13278
refl 13214
law 13280
subst 13216 13209 12857 13279 13281
+ 1 13211
= 13212 13283
refl 13210
law 13285
subst 13284 70 1369 12960 13286
subst 13213 13214 12863 13282 13287
spec 11779 1 11780
spec 10985 13201 13289
subst 13208 13210 12863 13288 13290
subst 13208 12863 12845 12879 13291
= 12838 331
= 12837 1
+ 13201 1
+ 13205 5
= 13296 1
+ 13200 13
+ 13204 8
+ 5 13273
= 13299 13300
* 17 5017
+ 13302 8
+ 13302 1
+ 5 13304
= 13303 13305
all 13306
spec 34 13200 1558
spec 13307 1 13308
spec 13301 5 13309
+ 13200 8
+ 13204 18
= 13312 13273
refl 13311
law 13314
subst 13313 8 13 11167 13315
+ 13205 1
+ 13204 25
= 13317 13318
+ 13302 5
+ 13320 1
= 13321 13303
all 13322
spec 23 13200 1558
spec 13323 5 13324
spec 13319 1 13325
subst 13297 13311 13298 13316 13326
subst 13297 13298 13202 13310 13327
= 12837 13
= 12836 1
* 5 12852
* 17 3708
= 13332 1
+ 5 13200
spec 10304 13200 10305
* 5 1369
+ 10969 13336
* 17 3707
+ 10972 13338
= 13339 1
+ 5 13336
+ 17 13338
= 13342 25
= 13338 1
* 64 17
spec 11879 17 11880
* 59 17
* 69 117
= 13348 1048
refl 13347
law 13350
subst 13349 59 64 12933 13351
= 1 13348
spec 84 17 12938
subst 13353 13347 13336 13354 13351
subst 13344 13347 13345 13352 13355
subst 13344 13345 13200 13346 13356
refl 13341
law 13358
subst 13343 13336 13200 13357 13359
+ 1 13338
= 13339 13361
refl 13337
law 13363
subst 13362 10969 5 5647 13364
subst 13340 13341 13334 13360 13365
spec 11001 1369 11002
subst 13333 13337 13334 13366 13367
subst 13333 13334 13201 13335 13368
= 12836 70
refl 480
law 13371
subst 13370 479 12852 13075 13372
subst 13330 13331 13201 13369 13373
refl 481
law 13375
subst 13329 480 13201 13374 13376
subst 13294 13295 13202 13328 13377
refl 482
law 13379
subst 13293 481 13202 13378 13380
subst 13199 13203 12845 13292 13381
refl 483
law 13383
subst 13198 482 12845 13382 13384
subst 12840 13180 13117 13197 13385
subst 12840 13117 12846 13179 13386
subst 12840 12846 485 13116 13387
gen 13388
gen 13389
gen 13390
mp 489 12835 13391
intro 13392
* 7588 5
* 8206 1
s 13395
= 13394 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
= 58 272
imp 13404 89
all 13405
spec 9007 198 1558
spec 313 1 1558
mp 313 13407 13408
= 118 132
imp 13410 89
all 13411
imp 13412 89
imp 712 191
imp 8858 13414
spec 2720 17 2721
spec 13415 117 13416
+ 198 5
= 13418 17
spec 498 5 1558
+ 6 17
= 13421 1
+ 51 13
+ 173 5
= 1 13424
= 13424 1
+ 5893 5
= 13427 1
+ 51 18
= 13429 309
refl 12376
law 13431
subst 13430 8 13 11167 13432
+ 5893 1
+ 51 25
= 13434 13435
spec 12888 5 12889
spec 13436 1 13437
subst 13428 12376 13423 13433 13438
= 13424 13
= 173 1
spec 10304 51 10305
= 1 5920
= 5920 1
= 5927 198
add0 5
law 13446
refl 2893
law 13448
subst 13445 2892 5 13447 13449
addS 5 0
law 13451
subst 13444 2893 6 13450 13452
refl 2887
law 13454
subst 13443 2887 6 13453 13455
subst 13441 2887 3883 13442 13456
refl 7
law 13458
subst 13440 6 3883 13457 13459
subst 13426 12886 13423 13439 13460
subst 13425 7 13423 13461 13459
+ 309 5
spec 12888 1 12889
spec 12887 5 13464
= 13421 42
refl 13418
law 13467
subst 13466 198 309 2913 13468
subst 13422 13463 13423 13465 13469
subst 13422 13423 7 13462 13470
subst 13422 7 17 1558 13471
mp 13419 13420 13472
intro 13473
mp 500 13417 13474
mp 13413 13475 1558
mp 3603 13409 13476
* 9161 5
s 12758
= 13478 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
* 7588 1
* 7587 7587
* 7587 13488
s 13489
= 13487 13490
imp 13491 89
all 13492
= 309 7587
imp 13494 89
all 13495
imp 13496 89
spec 424 457 1558
= 309 645
imp 13499 89
all 13500
imp 13501 89
imp 322 13502
imp 10492 13503
spec 329 173 1558
spec 13504 272 13505
mp 10488 13506 10523
mp 9054 13507 1558
mp 13497 13498 13508
* 640 767
s 13510
* 13511 5
s 12743
= 13512 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
* 638 9160
* 3633 13521
+ 13522 5
* 9161 13523
= 13524 13479
imp 13525 89
all 13526
imp 13527 89
* 376 7587
* 1872 13529
+ 13530 1
spec 13518 13531 1558
* 7588 13531
* 8206 13530
s 13534
= 13533 13535
spec 13526 13530 1558
= 13524 1
* 7588 13530
+ 13539 13487
* 9161 13522
+ 13541 13478
= 13542 1
+ 13539 13490
* 9160 9160
* 9160 13545
s 13546
+ 13541 13547
= 13548 1
* 590 13530
s 13550
+ 13539 13551
* 8144 13522
s 13553
+ 13541 13554
= 13555 1
+ 7588 590
* 13557 13530
s 13558
+ 9161 8144
* 13560 13522
s 13561
* 1 13522
s 13563
= 13562 13564
= 1 8235
= 8235 1
+ 376 173
* 13568 589
s 13569
+ 638 376
* 13571 596
s 13572
= 13573 1
+ 7587 590
s 13575
= 1 13560
+ 9161 1
+ 9160 1
s 13579
= 13578 13580
spec 11 7587 1558
spec 13581 590 13582
refl 13557
law 13584
subst 13577 13557 13576 13583 13585
= 13573 198
* 13571 1
+ 648 381
= 13588 13589
+ 640 5
* 13591 1
+ 9758 59
= 13592 13593
all 13594
spec 80 376 1558
spec 13595 173 13596
spec 13590 589 13597
refl 13570
law 13599
subst 13587 13569 13575 13598 13600
subst 13574 13576 13557 13586 13601
s 3365
= 8235 13603
+ 376 17
s 13605
= 1 13571
addS 376 17
law 13608
refl 13568
law 13610
subst 13607 13568 13606 13609 13611
= 640 198
+ 638 117
= 1 13614
refl 13605
law 13616
subst 13615 13605 132 1558 13617
refl 638
law 13619
subst 13613 132 13605 13618 13620
subst 11138 13606 13568 13612 13621
refl 8206
law 13623
subst 13604 638 13568 13622 13624
subst 13567 13570 13557 13602 13625
subst 13566 8206 13557 13626 13624
refl 13559
law 13628
subst 13565 13557 8206 13627 13629
+ 13539 13550
s 13631
+ 13541 13553
s 13633
= 13634 198
= 1 13561
* 13560 1
* 9161 1
* 8144 1
+ 13638 13639
= 13637 13640
+ 13511 5
* 13642 1
* 13511 1
+ 13644 59
= 13643 13645
all 13646
spec 80 7588 1558
spec 13647 590 13648
spec 13641 13530 13649
refl 13558
law 13651
subst 13636 13558 13631 13650 13652
refl 13632
law 13654
subst 13635 13631 13558 13653 13655
addS 13539 13550
law 13657
subst 13556 13632 13559 13656 13658
subst 13556 13559 13535 13630 13659
+ 13541 198
= 13548 13661
= 1 13553
= 13553 1
* 173 1872
* 589 13529
* 13665 13666
* 596 13521
* 1 13668
= 13669 13546
* 376 3633
= 1 13671
= 13671 1
* 173 5
* 376 13674
* 376 17
* 638 13676
= 13677 648
refl 13675
law 13679
subst 13678 13674 589 1558 13680
+ 13204 3707
+ 3350 13682
+ 5 13683
= 1 13677
= 13677 1
+ 5 3350
* 3859 13687
* 3861 11571
= 13689 1
+ 13687 13682
+ 11571 1
+ 17 12905
= 13692 13693
spec 10876 3350 10877
spec 13694 13682 13695
* 51 13687
* 117 13687
+ 13697 13698
* 51 11571
* 132 11571
+ 13700 13701
= 13702 1
+ 13687 13698
+ 11571 13701
= 13705 13692
= 13701 1
+ 3707 13204
spec 3715 13204 3716
* 117 3350
+ 153 13710
* 132 4416
+ 151 13712
= 13713 1
+ 3707 13710
+ 3712 13712
= 13716 3713
= 13712 1
* 5 426
* 17 5007
= 13720 70
refl 13719
law 13722
subst 13721 426 4416 11949 13723
* 3707 17
spec 5032 17 5038
* 153 17
* 151 117
= 13728 1048
refl 13727
law 13730
subst 13729 153 3707 3722 13731
= 1 13728
spec 5047 17 5053
subst 13733 13727 13710 13734 13731
subst 13718 13727 13725 13732 13735
subst 13718 13725 13719 13726 13736
subst 13718 13719 13204 13724 13737
refl 13715
law 13739
subst 13717 13710 13204 13738 13740
+ 1 13712
= 13713 13742
refl 13711
law 13744
subst 13743 153 3707 3722 13745
subst 13714 13715 13708 13741 13746
* 132 25
+ 151 1418
= 13748 13749
* 272 8
+ 2956 1273
= 13751 13752
all 13753
spec 74 117 1558
spec 13754 5 13755
spec 13750 3350 13756
subst 13707 13711 13708 13747 13757
subst 13707 13708 13682 13709 13758
refl 13704
law 13760
subst 13706 13698 13682 13759 13761
+ 1 13701
= 13702 13763
= 13700 1
* 51 3350
+ 238 13766
+ 2861 12321
= 13768 1
+ 5 13766
+ 17 12321
= 13771 25
spec 56 3350 1558
refl 13770
law 13774
subst 13772 13766 3350 13773 13775
+ 1 12321
= 13768 13777
refl 13767
law 13779
subst 13778 238 5 3875 13780
subst 13769 13770 13687 13776 13781
spec 12341 3350 12347
subst 13765 13767 13687 13782 13783
refl 13699
law 13785
subst 13764 13697 13687 13784 13786
subst 13703 13704 13691 13762 13787
spec 3882 13687 3889
subst 13690 13699 13691 13788 13789
subst 13690 13691 13684 13696 13790
* 3859 13674
* 3861 13676
= 13793 3880
= 13676 1
* 5893 5
* 3859 17
= 13797 1
+ 238 69
+ 2861 426
= 13800 1
+ 5 69
+ 17 426
= 13803 25
refl 13802
law 13805
subst 13804 69 3350 13105 13806
= 13800 13229
refl 13799
law 13809
subst 13808 238 5 3875 13810
subst 13801 13802 13687 13807 13811
= 12421 12424
spec 3887 17 3888
spec 13813 5 13814
subst 13798 13799 13687 13812 13815
= 13676 1369
refl 13674
law 13818
subst 13817 173 5893 5938 13819
subst 13795 13796 13687 13816 13820
refl 13792
law 13822
subst 13794 13674 13687 13821 13823
* 1 13676
= 13677 13825
subst 13826 376 3859 3918 13680
subst 13686 13792 13688 13824 13827
subst 13686 13688 13684 13791 13828
subst 13685 13675 13684 13829 13680
* 5893 3856
+ 17 3712
* 3859 13832
= 13833 1
+ 3350 13204
+ 3856 13835
+ 4416 13302
+ 13832 13837
= 13838 1
+ 3707 13835
+ 5 13840
+ 3712 13837
+ 17 13842
= 13843 25
= 13842 1
+ 3350 13708
+ 3712 13302
+ 4416 13847
= 13848 12905
refl 13846
law 13850
subst 13849 13708 13682 13709 13851
+ 3712 12905
+ 4416 3713
= 13853 13854
+ 874 8
+ 874 1
+ 5 13857
= 13856 13858
all 13859
spec 34 3707 1558
spec 13860 3350 13861
spec 13855 13204 13862
subst 13845 13846 13683 13852 13863
refl 13841
law 13865
subst 13844 13840 13683 13864 13866
+ 13832 1
+ 17 3713
= 13868 13869
spec 10876 3707 10877
spec 13870 13835 13871
subst 13839 13841 13684 13867 13872
* 51 3856
* 17 3856
+ 13874 13875
* 51 13832
* 117 13832
+ 13877 13878
= 13879 1
+ 3856 13875
+ 13832 13878
= 13882 13868
= 13878 1
+ 69 13338
* 117 3712
+ 426 13886
= 13887 1
+ 3350 13338
+ 4416 13886
= 13890 12905
= 13886 1
* 3350 117
spec 12974 117 12975
* 426 132
= 13895 3719
refl 13348
law 13897
subst 13896 69 3350 13105 13898
= 1 13895
spec 13246 117 13247
subst 13900 13348 13338 13901 13898
subst 13892 13348 13893 13899 13902
subst 13892 13893 13204 13894 13903
refl 13889
law 13905
subst 13891 13338 13204 13904 13906
+ 1 13886
= 13887 13908
refl 13885
law 13910
subst 13909 69 3350 13105 13911
subst 13888 13889 13835 13907 13912
* 117 25
+ 426 331
= 13914 13915
spec 11779 5 11780
spec 13916 3707 13917
subst 13884 13885 13835 13913 13918
refl 13881
law 13920
subst 13883 13875 13835 13919 13921
+ 1 13878
= 13879 13923
= 13877 1
+ 238 13010
* 51 3712
+ 2861 13927
= 13928 1
+ 5 13010
+ 17 13927
= 13931 25
spec 56 3707 1558
refl 13930
law 13934
subst 13932 13010 3707 13933 13935
+ 1 13927
= 13928 13937
refl 13926
law 13939
subst 13938 238 5 3875 13940
subst 13929 13930 3856 13936 13941
spec 12341 3707 12347
subst 13925 13926 3856 13942 13943
refl 13876
law 13945
subst 13924 13874 3856 13944 13946
subst 13880 13881 13836 13922 13947
spec 13813 3856 13814
subst 13834 13876 13836 13948 13949
subst 13834 13836 13684 13873 13950
* 5893 1872
* 3859 3633
= 13953 12421
refl 13952
law 13955
subst 13954 1872 3856 3922 13956
* 1 3633
= 13671 13958
refl 13665
law 13960
subst 13959 173 5893 5938 13961
subst 13673 13952 13831 13957 13962
subst 13673 13831 13684 13951 13963
subst 13673 13684 13675 13830 13964
subst 13673 13675 7587 13681 13965
subst 13672 13665 7587 13966 13961
* 9160 1
= 13968 13546
= 1 13668
= 13668 1
* 589 376
* 13972 7587
* 596 638
* 13974 9160
* 1 9160
= 13975 13976
spec 3366 376 3367
refl 13973
law 13979
subst 13977 13972 7587 13978 13980
= 1 13975
* 13974 1
* 596 648
= 13983 13984
spec 3394 376 3395
spec 13985 7587 13986
subst 13982 13973 13666 13987 13980
subst 13971 13973 13488 13981 13988
refl 13666
law 13990
subst 13970 13666 13488 13989 13991
refl 13489
law 13993
subst 13969 13488 13666 13992 13994
subst 13670 7587 13665 13967 13995
* 3633 1
* 8144 13997
* 13671 1695
= 13998 13999
* 8190 59
* 645 2042
= 14001 14002
all 14003
* 6522 59
* 1021 70
= 14005 14006
all 14007
all 14008
spec 432 173 1558
spec 14009 589 14010
spec 14004 1872 14011
spec 14000 13529 14012
subst 13664 13667 13489 13996 14013
refl 13550
law 14015
subst 13663 13550 13489 14014 14016
refl 13544
law 14018
subst 13662 13489 13550 14017 14019
subst 13549 13552 13535 13660 14020
+ 13541 1
= 13542 14022
refl 13540
law 14024
subst 14023 13487 13490 1558 14025
subst 13543 13544 13535 14021 14026
+ 13522 1
* 9161 14028
+ 13541 13638
= 14029 14030
* 13511 8
+ 13512 13644
= 14032 14033
all 14034
spec 74 7588 1558
spec 14035 13530 14036
spec 14031 1 14037
subst 13538 13540 13535 14027 14038
mp 13536 13537 14039
intro 14040
mp 13528 13532 14041
intro 14042
mp 13520 1558 14043
intro 14044
gen 14045
mp 13493 13509 14046
intro 14047
dne 14048
mp 13486 1558 14049
intro 14050
gen 14051
mp 13406 13477 14052
intro 14053
dne 14054
mp 13403 1558 14055
intro 14056
gen 14057
mp 455 1558 14058
intro 14059
dne 14060
intro 14061
intro 14062
intro 14063
intro 14064
gen 14065
gen 14066
gen 14067
gen 14068
mp 478 13393 14069
intro 14070
* 5007 69
= 14072 1
* 117 83
* 117 69
* 132 14075
= 14076 1
* 117 11878
* 151 153
= 1 14079
spec 5047 70 5053
refl 428
law 14082
subst 14080 428 14078 14081 14083
= 14076 1418
= 14075 1
* 17 153
= 1 14087
= 14087 1
= 14087 70
refl 11878
law 14091
subst 14090 70 1369 12960 14092
subst 14089 13336 13200 13357 14093
subst 14088 11878 13200 14094 14092
* 17 64
= 13710 1
* 1 69
= 13719 59
refl 14098
law 14100
subst 14099 69 3350 13105 14101
* 1369 5
spec 12952 5 12953
* 70 5
= 13727 1369
refl 14105
law 14107
subst 14106 70 1369 12960 14108
= 1 13727
spec 5035 5 12965
subst 14110 14105 14096 14111 14108
subst 14097 14105 14103 14109 14112
subst 14097 14103 14098 14104 14113
subst 14097 14098 13200 14102 14114
= 14075 331
refl 83
law 14117
subst 14116 59 64 12933 14118
subst 14086 14096 13200 14115 14119
subst 14086 13200 11878 14095 14120
refl 14074
law 14122
subst 14085 83 11878 14121 14123
subst 14077 14078 428 14084 14124
spec 12257 59 12258
subst 14073 14074 428 14125 14126
gen 14127
gen 14128
gen 14129
gen 14130
mp 433 14071 14131
intro 14132
spec 415 1 1558
mp 322 14134 1558
* 173 1
* 17 12841
s 14137
= 14136 14138
imp 14139 89
all 14140
imp 14141 89
s 59
* 6 14143
= 14144 419
spec 14140 14143 1558
s 64
* 198 14147
* 1 1
* 1 14149
s 14150
= 14148 14151
subst 4441 5 198 1558 4443
* 6 5
s 14154
* 7823 14155
= 14156 1
+ 14149 14150
+ 14149 14158
+ 14149 14159
+ 1 14160
+ 1 14161
+ 1 14162
+ 51 14163
+ 51 14164
* 198 198
* 198 14166
s 14167
* 6 6
* 6 14169
s 14170
= 1 14171
= 14171 1
+ 14164 51
+ 417 418
+ 417 14175
+ 417 14176
+ 5 14177
+ 5 14178
+ 5 14179
+ 51 14180
+ 14181 51
= 14182 1
+ 14163 51
+ 51 14184
+ 14180 51
+ 51 14186
= 14187 309
= 14186 1
+ 51 14162
+ 1 14190
spec 12377 14162 12379
+ 14162 51
+ 1 14193
+ 14179 51
+ 5 14195
= 14196 8
= 14195 1
+ 51 14161
+ 1 14199
spec 12377 14161 12379
+ 14161 51
+ 1 14202
+ 14178 51
+ 5 14204
= 14205 8
= 14204 1
+ 51 14160
+ 1 14208
spec 12377 14160 12379
+ 14160 51
+ 1 14211
+ 14177 51
+ 5 14213
= 14214 8
= 14213 1
+ 51 14159
+ 14149 14217
+ 417 309
+ 417 1
+ 51 14220
= 14219 14221
+ 12841 8
+ 12841 1
+ 5 14224
= 14223 14225
all 14226
spec 34 14149 1558
spec 14227 51 14228
spec 14222 14159 14229
+ 14159 51
+ 14149 14231
+ 14176 51
+ 417 14233
= 14234 14220
= 14233 1
+ 51 14158
+ 14149 14237
spec 14222 14158 14229
+ 14158 51
+ 14149 14240
+ 14175 51
+ 417 14242
= 14243 14220
= 14242 1
+ 51 14150
+ 14149 14246
spec 14222 14150 14229
+ 14150 51
+ 14149 14249
+ 418 51
+ 417 14251
= 14252 14220
+ 418 1
+ 1 418
= 14254 14255
spec 15 14150 1558
spec 14256 51 14257
refl 14250
law 14259
subst 14253 14249 14246 14258 14260
+ 14175 1
+ 417 14254
= 14262 14263
+ 12841 5
+ 14265 1
= 14266 14223
all 14267
spec 23 14149 1558
spec 14268 14150 14269
spec 14264 51 14270
subst 14245 14250 14247 14261 14271
subst 14245 14247 14237 14248 14272
refl 14241
law 14274
subst 14244 14240 14237 14273 14275
+ 14176 1
+ 417 14262
= 14277 14278
spec 14268 14158 14269
spec 14279 51 14280
subst 14236 14241 14238 14276 14281
subst 14236 14238 14217 14239 14282
refl 14232
law 14284
subst 14235 14231 14217 14283 14285
+ 14177 1
+ 417 14277
= 14287 14288
spec 14268 14159 14269
spec 14289 51 14290
subst 14216 14232 14218 14286 14291
subst 14216 14218 14208 14230 14292
refl 14212
law 14294
subst 14215 14211 14208 14293 14295
+ 14178 1
+ 5 14287
= 14297 14298
spec 22 14160 10918
spec 14299 51 14300
subst 14207 14212 14209 14296 14301
subst 14207 14209 14199 14210 14302
refl 14203
law 14304
subst 14206 14202 14199 14303 14305
+ 14179 1
+ 5 14297
= 14307 14308
spec 22 14161 10918
spec 14309 51 14310
subst 14198 14203 14200 14306 14311
subst 14198 14200 14190 14201 14312
refl 14194
law 14314
subst 14197 14193 14190 14313 14315
+ 14180 1
+ 5 14307
= 14317 14318
spec 22 14162 10918
spec 14319 51 14320
subst 14189 14194 14191 14316 14321
subst 14189 14191 14164 14192 14322
refl 14185
law 14324
subst 14188 14184 14164 14323 14325
+ 14181 1
+ 51 14317
= 14327 14328
spec 12888 14163 12889
spec 14329 51 14330
subst 14183 14185 14165 14326 14331
s 14164
= 1 14182
+ 14164 0
s 14335
+ 14181 0
s 14337
= 14338 198
add0 14164
law 14340
refl 14336
law 14342
subst 14339 14335 14164 14341 14343
addS 14164 0
law 14345
subst 14183 14336 14333 14344 14346
refl 14174
law 14348
subst 14334 14174 14333 14347 14349
= 14171 198
= 14170 1
+ 1 14149
+ 1 14353
+ 51 14354
* 309 14355
+ 5 417
+ 5 14357
+ 51 14358
* 3883 14359
= 14360 1
+ 1 14159
+ 14355 14362
+ 5 14176
+ 14359 14364
= 14365 1
+ 14354 14362
+ 51 14367
+ 14358 14364
+ 51 14369
= 14370 309
= 14369 1
+ 14353 14362
+ 1 14373
+ 14357 14364
+ 5 14375
= 14376 8
= 14375 1
+ 14149 14362
+ 1 14379
+ 417 14364
+ 5 14381
= 14382 8
+ 417 8
+ 5 14220
= 14384 14385
spec 14227 1 14228
spec 14386 14159 14387
refl 14380
law 14389
subst 14383 14379 14161 14388 14390
+ 14357 1
= 14392 14385
spec 22 14149 10918
spec 14393 14362 14394
subst 14378 14380 14162 14391 14395
refl 14374
law 14397
subst 14377 14373 14162 14396 14398
+ 14358 1
+ 5 14392
= 14400 14401
spec 22 14353 10918
spec 14402 14362 14403
subst 14372 14374 14163 14399 14404
refl 14368
law 14406
subst 14371 14367 14163 14405 14407
+ 14359 1
+ 51 14400
= 14409 14410
spec 12888 14354 12889
spec 14411 14362 14412
subst 14366 14368 14164 14408 14413
* 51 14355
* 1 14355
+ 14415 14416
* 51 14359
* 5 14359
+ 14418 14419
= 14420 1
+ 14355 14416
+ 14359 14419
= 14423 14409
= 14419 1
* 1 14354
+ 52 14426
* 5 14358
+ 10969 14428
= 14429 1
+ 1 14426
+ 5 14428
= 14432 8
= 14428 1
* 1 14353
+ 14149 14435
* 5 14357
+ 417 14437
= 14438 14220
* 5 8
+ 417 59
= 14440 14441
spec 73 1 11022
spec 14442 14149 14443
refl 14436
law 14445
subst 14439 14435 14158 14444 14446
spec 14442 14353 14443
subst 14434 14436 14159 14447 14448
refl 14431
law 14450
subst 14433 14426 14159 14449 14451
+ 1 14428
= 14429 14453
refl 14427
law 14455
subst 14454 52 1 11030 14456
subst 14430 14431 14362 14452 14457
spec 11037 14354 11038
subst 14425 14427 14362 14458 14459
refl 14422
law 14461
subst 14424 14416 14362 14460 14462
+ 1 14419
= 14420 14464
= 14418 1
* 51 14354
+ 13007 14467
* 51 14358
+ 13007 14469
= 14470 1
+ 51 14467
+ 51 14469
= 14473 309
= 14469 1
* 51 14353
+ 55 14476
* 51 14357
+ 238 14478
= 14479 1
+ 1 14476
+ 5 14478
= 14482 8
= 14478 1
* 51 14149
+ 55 14485
* 51 417
+ 238 14487
= 14488 1
+ 1 14485
+ 5 14487
= 14491 8
spec 56 14149 1558
refl 14490
law 14494
subst 14492 14485 14149 14493 14495
+ 1 14487
= 14488 14497
refl 14486
law 14499
subst 14498 55 1 2807 14500
subst 14489 14490 14353 14496 14501
spec 12345 1 12346
spec 12344 14149 14503
subst 14484 14486 14353 14502 14504
refl 14481
law 14506
subst 14483 14476 14353 14505 14507
+ 1 14478
= 14479 14509
refl 14477
law 14511
subst 14510 55 1 2807 14512
subst 14480 14481 14354 14508 14513
spec 12344 14353 14503
subst 14475 14477 14354 14514 14515
refl 14472
law 14517
subst 14474 14467 14354 14516 14518
+ 1 14469
= 14470 14520
refl 14468
law 14522
subst 14521 13007 51 13022 14523
subst 14471 14472 14355 14519 14524
spec 13029 14354 13030
subst 14466 14468 14355 14525 14526
refl 14417
law 14528
subst 14465 14415 14355 14527 14529
subst 14421 14422 14363 14463 14530
spec 3887 1 3888
spec 3886 14355 14532
subst 14361 14417 14363 14531 14533
subst 14361 14363 14164 14414 14534
* 309 14166
* 3883 14169
= 14537 3884
= 14169 1
* 309 309
* 3883 3883
= 14541 1
+ 309 14353
spec 12887 14353 13464
* 1 309
+ 13027 14545
* 51 3883
* 5 3883
+ 14547 14548
= 14549 1
+ 309 14545
+ 3883 14548
= 14552 12886
= 14548 1
+ 52 14149
+ 10969 417
+ 1 417
= 14556 14557
refl 14555
law 14559
subst 14558 52 1 11030 14560
spec 11037 1 11038
subst 14554 14555 14353 14561 14562
refl 14551
law 14564
subst 14553 14545 14353 14563 14565
+ 1 14548
= 14549 14567
= 14547 1
+ 13007 238
= 14570 1
+ 51 55
+ 51 238
= 14573 309
refl 14572
law 14575
subst 14574 55 1 2807 14576
+ 1 238
= 14570 14578
refl 13028
law 14580
subst 14579 13007 51 13022 14581
subst 14571 14572 309 14577 14582
spec 13029 1 13030
subst 14569 13028 309 14583 14584
refl 14546
law 14586
subst 14568 13027 309 14585 14587
subst 14550 14551 14543 14566 14588
spec 3886 309 14532
subst 14542 14546 14543 14589 14590
subst 14542 14543 14355 14544 14591
* 309 198
* 3883 6
= 14594 3884
refl 14593
law 14596
subst 14595 198 309 2913 14597
* 1 6
= 14169 14599
refl 14166
law 14601
subst 14600 198 309 2913 14602
subst 14539 14593 14540 14598 14603
subst 14539 14540 14355 14592 14604
refl 14536
law 14606
subst 14538 14166 14355 14605 14607
* 1 14169
= 14170 14609
refl 14167
law 14611
subst 14610 198 309 2913 14612
subst 14352 14536 14356 14608 14613
subst 14352 14356 14164 14535 14614
refl 14168
law 14616
subst 14351 14167 14164 14615 14617
subst 14173 14333 14174 14350 14618
subst 14173 14174 14165 14332 14619
subst 14172 14168 14165 14620 14617
+ 51 309
+ 51 14353
* 14622 14623
+ 51 3883
+ 51 14357
* 14625 14626
= 14627 1
+ 1 14362
+ 51 14629
+ 14623 14630
+ 5 14364
+ 51 14632
+ 14626 14633
= 14634 1
+ 14353 14630
+ 51 14636
+ 14357 14633
+ 51 14638
= 14639 309
= 14638 1
+ 14149 14630
+ 1 14642
+ 417 14633
+ 5 14644
= 14645 8
= 14644 1
+ 14149 14629
+ 51 14648
+ 417 14632
+ 51 14650
= 14651 309
= 14650 1
spec 14386 14362 14387
subst 14653 14380 14162 14391 14654
refl 14649
law 14656
subst 14652 14648 14162 14655 14657
spec 14222 14629 14229
subst 14647 14649 14190 14658 14659
refl 14643
law 14661
subst 14646 14642 14190 14660 14662
spec 14393 14630 14394
subst 14641 14643 14191 14663 14664
subst 14641 14191 14164 14192 14665
refl 14637
law 14667
subst 14640 14636 14164 14666 14668
+ 14626 1
+ 51 14392
= 14670 14671
spec 12888 14353 12889
spec 14672 14630 14673
subst 14635 14637 14165 14669 14674
* 51 14623
* 309 14623
+ 14676 14677
* 51 14626
* 3883 14626
+ 14679 14680
= 14681 1
+ 14623 14677
+ 14626 14680
= 14684 14670
= 14680 1
+ 1 14158
+ 14623 14687
+ 5 14175
+ 14626 14689
= 14690 1
+ 14353 14687
+ 51 14692
+ 14357 14689
+ 51 14694
= 14695 309
= 14694 1
+ 14149 14687
+ 1 14698
+ 417 14689
+ 5 14700
= 14701 8
spec 14386 14158 14387
refl 14699
law 14704
subst 14702 14698 14362 14703 14705
spec 14393 14687 14394
subst 14697 14699 14629 14706 14707
refl 14693
law 14709
subst 14696 14692 14629 14708 14710
spec 14672 14687 14673
subst 14691 14693 14630 14711 14712
* 1 14623
+ 14676 14714
* 5 14626
+ 14679 14716
= 14717 1
+ 14623 14714
+ 14626 14716
= 14720 14670
= 14716 1
+ 52 14435
+ 10969 14437
= 14724 1
+ 1 14435
+ 5 14437
= 14727 8
refl 14726
law 14729
subst 14728 14435 14158 14444 14730
+ 1 14437
= 14724 14732
refl 14723
law 14734
subst 14733 52 1 11030 14735
subst 14725 14726 14687 14731 14736
spec 11037 14353 11038
subst 14722 14723 14687 14737 14738
refl 14719
law 14740
subst 14721 14714 14687 14739 14741
+ 1 14716
= 14717 14743
= 14679 1
+ 13007 14476
+ 13007 14478
= 14747 1
+ 51 14476
+ 51 14478
= 14750 309
refl 14749
law 14752
subst 14751 14476 14353 14505 14753
= 14747 14509
refl 14746
law 14756
subst 14755 13007 51 13022 14757
subst 14748 14749 14623 14754 14758
spec 13029 14353 13030
subst 14745 14746 14623 14759 14760
refl 14715
law 14762
subst 14744 14676 14623 14761 14763
subst 14718 14719 14688 14742 14764
spec 3886 14623 14532
subst 14686 14715 14688 14765 14766
subst 14686 14688 14630 14713 14767
refl 14683
law 14769
subst 14685 14677 14630 14768 14770
+ 1 14680
= 14681 14772
refl 14678
law 14774
subst 14773 14676 14623 14761 14775
subst 14682 14683 14631 14771 14776
* 14625 1
+ 55 3884
= 14778 14779
spec 3887 309 3888
spec 14780 14623 14781
subst 14628 14678 14631 14777 14782
subst 14628 14631 14165 14675 14783
* 198 1
s 14785
* 14622 14786
* 14625 14155
= 14788 14778
= 14155 1
+ 14353 51
+ 14357 51
= 14792 1
+ 51 14149
+ 1 14794
spec 12377 14149 12379
+ 14149 51
+ 1 14797
+ 417 51
+ 5 14799
= 14800 8
= 14220 14557
spec 15 14149 1558
spec 14802 51 14803
refl 14798
law 14805
subst 14801 14797 14794 14804 14806
spec 14393 51 14394
subst 14793 14798 14795 14807 14808
subst 14793 14795 14623 14796 14809
s 14353
= 1 14792
+ 14353 0
s 14813
+ 14357 0
s 14815
= 14816 198
add0 14353
law 14818
refl 14814
law 14820
subst 14817 14813 14353 14819 14821
addS 14353 0
law 14823
subst 14793 14814 14811 14822 14824
refl 14791
law 14826
subst 14812 14791 14811 14825 14827
= 14155 198
= 14154 1
* 309 1
* 3883 5
= 14832 1
+ 55 14149
+ 238 417
= 14835 14557
refl 14834
law 14837
subst 14836 55 1 2807 14838
spec 3886 1 14532
subst 14833 14834 14353 14839 14840
= 14154 64
refl 14785
law 14843
subst 14842 198 309 2913 14844
subst 14830 14831 14353 14841 14845
refl 14786
law 14847
subst 14829 14785 14353 14846 14848
subst 14790 14811 14791 14828 14849
subst 14790 14791 14623 14810 14850
refl 14787
law 14852
subst 14789 14786 14623 14851 14853
* 1 14155
= 14156 14855
s 198
= 7823 1
+ 309 51
+ 3883 51
= 14860 1
+ 51 2884
+ 51 2887
= 14863 309
refl 14862
law 14865
subst 14864 2884 309 2886 14866
spec 12887 51 13464
subst 14861 14862 14622 14867 14868
s 309
= 1 14860
+ 309 0
s 14872
+ 3883 0
s 14874
= 14875 198
add0 309
law 14877
refl 14873
law 14879
subst 14876 14872 309 14878 14880
addS 309 0
law 14882
subst 14861 14873 14870 14881 14883
refl 14859
law 14885
subst 14871 14859 14870 14884 14886
= 7823 198
refl 14857
law 14889
subst 14888 198 309 2913 14890
subst 14858 14870 14859 14887 14891
subst 14858 14859 14622 14869 14892
* 14857 14786
refl 14894
law 14895
subst 14856 14857 14622 14893 14896
subst 14157 14787 14624 14854 14897
subst 14157 14624 14165 14784 14898
subst 14157 14165 14168 14621 14899
subst 14152 198 5 14153 14900
mp 14145 14146 14901
intro 14902
mp 14142 1558 14903
intro 14904
gen 14905
mp 201 14135 14906
intro 14907
dne 14908
intro 14909
gen 14910
mp 425 14133 14911
intro 14912
spec 203 1 1558
imp 322 1747
spec 194 0 1558
spec 14915 1 14916
mp 322 14917 1558
mp 1746 14918 3000
intro 14919
mp 197 14914 14920
intro 14921
gen 14922
mp 416 14913 14923
intro 14924
imp 403 89
all 14926
= 9554 17
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 693 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
* 198 5
spec 393 14938 1558
spec 14937 17 14939
imp 701 89
all 14941
imp 14942 89
spec 14941 1 1558
imp 9561 701
* 458 1
+ 14946 5
= 14947 589
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 7312 14952
imp 14953 89
imp 14954 7321
all 14955
= 396 596
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 262 14961
imp 14962 89
= 596 264
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
imp 262 14968
imp 14969 89
imp 14963 14970
all 14971
all 14972
spec 407 117 1558
spec 14973 17 14974
spec 14956 5 14975
spec 14945 1 14976
mp 403 14977 1558
mp 271 14944 14978
intro 14979
mp 14943 1558 14980
intro 14981
gen 14982
mp 14927 14940 14983
intro 14984
dne 14985
gen 14986
gen 14987
gen 14988
mp 414 14925 14989
intro 14990
mp 402 1558 9700
intro 14992
dne 14993
mp 262 1558 14994
mp 400 1558 1558
intro 14996
intro 14997
mp 402 1558 14998
intro 14999
dne 15000
spec 541 1 1558
= 1 9713
subst 15003 396 132 1558 9721
subst 3412 396 264 9722 15004
mp 265 15002 15005
intro 15006
mp 543 1558 15007
intro 15008
gen 15009
mp 399 15001 15010
intro 15011
dne 15012
mp 268 14995 15013
intro 15014
intro 15015
gen 15016
gen 15017
gen 15018
gen 15019
mp 408 14991 15020
intro 15021
= 382 173
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 380 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 392 15032
all 15033
+ 14136 5
= 15035 0
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 2687 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
ind 392
+ 58 0
= 15047 0
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 313 15052
imp 15053 89
spec 15043 0 1558
mp 313 1558 13408
* 198 0
+ 15057 0
= 15058 0
spec 15049 0 1558
* 6 0
+ 15061 0
= 15062 1
mul0 198
law 15064
add0 15057
law 15066
subst 15063 15057 0 15065 15067
mp 15059 15060 15068
intro 15069
mp 15051 15056 15070
intro 15071
mp 15054 15055 15072
intro 15073
mp 15045 15046 15074
+ 648 5
= 15076 376
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 12515 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
mp 386 1558 1558
intro 15087
intro 15088
mp 388 1558 15089
intro 15090
dne 15091
+ 9758 5
= 15093 638
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 12606 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
= 6 376
imp 15104 89
= 7526 638
imp 15106 89
all 15107
imp 15108 89
+ 648 173
= 15110 376
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
spec 15101 6 1558
imp 13441 89
= 7531 5
imp 15120 89
all 15121
imp 15122 89
imp 15119 15123
imp 2717 15124
spec 215 6 1558
spec 15125 376 15126
mp 8879 15127 1558
mp 15105 15128 1558
mp 15109 1558 15129
+ 381 6
= 15131 173
spec 15112 1 1558
+ 645 173
= 15134 1
s 382
s 9743
= 15137 198
refl 15136
law 15139
subst 15138 382 17 1558 15140
addS 381 5
law 15142
subst 15135 15136 173 15141 15143
mp 15132 15133 15144
intro 15145
mp 15114 15130 15146
intro 15147
mp 15117 15118 15148
intro 15149
mp 15103 1558 15150
intro 15151
+ 648 0
= 15153 376
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 10492 15158
imp 15159 89
spec 15101 0 1558
spec 313 117 1558
mp 10492 1558 15162
* 376 198
+ 15164 0
= 15165 173
spec 15155 198 1558
+ 10183 0
= 15168 1
+ 381 376
= 10025 1
+ 64 1
+ 64 173
= 15172 15173
= 1 638
= 1 173
refl 6
law 15177
subst 15176 6 376 1558 15178
refl 376
law 15180
subst 15175 376 6 15179 15181
+ 58 6
refl 15183
law 15184
subst 15174 6 376 15182 15185
subst 15171 15131 173 15144 15186
mulS 376 1
law 15188
add0 15164
law 15190
subst 15169 15164 15170 15189 15191
subst 15169 15170 173 15187 15192
mp 15166 15167 15193
intro 15194
mp 15157 15163 15195
intro 15196
mp 15160 15161 15197
intro 15198
mp 15103 1558 15199
intro 15200
mp 15105 15152 15201
intro 15202
dne 15203
mp 15103 1558 15204
intro 15205
gen 15206
mp 385 15092 15207
intro 15208
dne 15209
intro 15210
mp 388 1558 9916
intro 15212
dne 15213
mp 380 15211 15214
mp 15086 1558 15215
intro 15216
gen 15217
mp 391 1558 15218
intro 15219
dne 15220
intro 15221
gen 15222
mp 15034 15075 15223
gen 15224
mp 394 15022 15225
intro 15226
= 8 376
imp 15228 89
all 15229
imp 15230 89
imp 15231 361
imp 322 15232
all 15233
imp 15234 365
imp 15235 89
imp 15236 89
imp 322 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 373 15242
all 15243
imp 1550 361
imp 322 15245
all 15246
imp 15247 205
imp 15248 89
imp 15249 89
imp 322 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
ind 373
= 59 173
imp 15257 89
all 15258
imp 15259 89
imp 1550 15260
imp 322 15261
all 15262
imp 107 89
imp 15263 15264
imp 15265 89
imp 15266 89
imp 313 15267
imp 15268 89
spec 15253 198 1558
= 309 0
imp 15271 89
all 15272
imp 15273 89
spec 186 0 1558
imp 113 322
imp 318 15276
all 15277
spec 130 51 1558
spec 15278 1 15279
spec 15277 0 15280
mp 322 15281 1558
mp 1550 15282 1558
mp 15274 15275 15283
intro 15284
dne 15285
intro 15286
intro 15287
gen 15288
mp 15263 1558 15289
mp 107 15290 9536
intro 15291
mp 15266 15056 15292
intro 15293
mp 15269 15270 15294
intro 15295
mp 15255 15256 15296
= 8 638
imp 15298 89
all 15299
imp 15300 89
imp 15301 361
imp 322 15302
all 15303
imp 712 89
imp 15304 15305
imp 15306 89
imp 15307 89
imp 322 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
* 5 173
= 309 15314
imp 15315 89
all 15316
imp 15317 89
* 17 376
= 59 15319
imp 15320 89
all 15321
imp 15322 89
imp 15231 15323
imp 322 15324
all 15325
= 118 15314
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 15326 15331
imp 15332 89
imp 15333 89
imp 15318 15334
imp 15335 89
spec 15311 14599 1558
= 309 173
imp 15338 89
all 15339
imp 15340 89
spec 329 1 1558
spec 328 6 15342
mp 322 15343 1558
spec 313 5 1558
mp 15341 15344 15345
mp 15318 1558 15346
imp 15176 89
= 70 117
imp 15349 89
all 15350
imp 15351 89
= 70 153
imp 15353 89
all 15354
imp 15355 89
imp 15352 15356
spec 342 1 1558
spec 341 5 15358
spec 15357 173 15359
imp 441 493
imp 322 15361
spec 15362 1 1558
mp 322 15363 1558
spec 344 17 12724
spec 214 173 10278
mp 15231 15366 1558
mp 15348 15367 1558
mp 380 15365 15368
mp 357 15364 15369
mp 361 15360 15370
mp 15323 1558 15371
intro 15372
= 64 15314
spec 15321 5 1558
= 1369 15319
subst 2122 1 173 1558 2171
* 1 376
= 381 15378
spec 66 173 1558
spec 15379 5 15380
subst 15376 173 1 15377 15381
mp 15374 15375 15382
intro 15383
mp 15323 1558 15384
intro 15385
mp 15348 15373 15386
intro 15387
dne 15388
intro 15389
intro 15390
gen 15391
mp 15326 1558 15392
= 8 15314
imp 15394 89
all 15395
imp 15396 89
spec 8668 1 8669
spec 10437 14599 15398
mp 126 15399 1558
spec 352 1 1558
spec 351 6 15401
mp 15341 15402 15345
mp 15397 15400 15403
mp 15330 15393 15404
intro 15405
mp 15333 15347 15406
intro 15407
mp 15336 15337 15408
intro 15409
intro 15410
mp 126 1558 1558
intro 15412
intro 15413
mp 366 1558 15414
intro 15415
dne 15416
mp 126 15411 15417
intro 15418
mp 364 1558 1558
intro 15420
intro 15421
mp 366 1558 15422
intro 15423
dne 15424
mp 364 15419 15425
intro 15426
mp 367 1558 1558
intro 15428
intro 15429
mp 369 1558 15430
intro 15431
dne 15432
mp 367 15427 15433
intro 15434
mp 369 1558 8836
intro 15436
dne 15437
mp 322 15435 15438
intro 15439
mp 370 15440 1558
mp 15313 1558 15441
intro 15442
gen 15443
mp 372 1558 15444
intro 15445
dne 15446
intro 15447
gen 15448
mp 15244 15297 15449
gen 15450
mp 375 15227 15451
intro 15452
+ 10972 1
= 15454 69
imp 15455 89
all 15456
imp 15457 89
= 25 10972
imp 15459 89
all 15460
imp 15461 89
= 118 11766
imp 15463 89
all 15464
imp 15465 89
+ 11766 1
= 15467 5
imp 15468 89
all 15469
imp 15470 89
imp 15471 126
imp 15466 15472
spec 10438 10969 10439
spec 15473 59 15474
= 5 10969
spec 10285 10969 10286
= 1 10972
refl 10969
law 15479
subst 15478 10969 5 5647 15480
mp 15476 15477 15481
mp 15462 15475 15482
= 15467 153
imp 15484 89
all 15485
imp 15486 89
imp 322 15487
imp 12537 15488
= 152 2917
imp 15490 89
all 15491
imp 15492 89
imp 113 15493
imp 10484 15494
all 15495
= 2932 153
imp 15497 89
all 15498
imp 15499 89
imp 113 15500
imp 2403 15501
all 15502
all 15503
spec 162 5 1558
spec 15504 5 15505
spec 15496 51 15506
spec 15489 1 15507
mp 8871 15508 8873
mp 322 15509 1558
mp 15458 15483 15510
intro 15511
gen 15512
gen 15513
mp 353 15453 15514
intro 15515
+ 5920 1
= 15517 2887
imp 15518 89
all 15519
imp 15520 89
= 5971 18
imp 15522 89
all 15523
imp 15524 89
imp 15525 1319
all 15526
spec 171 5 1558
spec 15527 1 15528
spec 169 51 15529
= 174 2887
imp 15531 89
all 15532
imp 15533 89
= 15517 173
imp 15535 89
all 15536
imp 15537 89
+ 3894 1
= 15539 376
imp 15540 89
all 15541
imp 15542 89
= 15539 5
imp 15544 89
all 15545
imp 15546 89
imp 2717 15547
imp 15543 15548
+ 3899 1
= 15550 17
imp 15551 89
all 15552
imp 15553 89
= 15550 5
imp 15555 89
all 15556
imp 15557 89
imp 113 15558
imp 15554 15559
all 15560
spec 130 2887 1558
spec 15561 6 15562
spec 15549 2884 15563
= 2887 6
imp 13444 15547
spec 115 2887 1558
spec 15566 6 15567
subst 15176 6 3883 13457 15178
subst 13444 3883 6 15569 13442
mp 15565 15568 15570
mp 15538 15564 15571
= 7 2887
imp 15573 89
all 15574
imp 15575 89
= 742 173
imp 15577 89
all 15578
imp 15579 89
imp 191 2717
imp 15580 15581
spec 6726 198 6727
spec 15582 2884 15583
mp 178 15584 1558
= 198 2884
spec 2879 2884 2880
subst 2888 2884 309 2886 2904
subst 2878 309 2884 15588 2913
mp 15586 15587 15589
mp 15576 15585 15590
mp 15534 15572 15591
mp 15521 15530 15592
intro 15593
gen 15594
gen 15595
mp 346 15516 15596
intro 15597
= 1418 426
imp 15599 89
all 15600
imp 15601 89
* 117 64
= 15603 69
spec 15600 64 1558
* 132 3350
= 15606 1
* 331 5
* 2917 17
= 15609 1369
refl 15608
law 15611
subst 15610 331 17 1558 15612
= 1 15609
spec 5843 5 5844
subst 15614 15608 15603 15615 15612
subst 15607 15608 69 15613 15616
mp 15604 15605 15617
intro 15618
mp 15602 1558 15619
intro 15620
gen 15621
mp 334 1558 15622
intro 15623
dne 15624
intro 15625
gen 15626
gen 15627
gen 15628
mp 343 15598 15629
intro 15630
+ 13007 1
= 15632 69
imp 15633 89
all 15634
imp 15635 89
= 309 13007
imp 15637 89
all 15638
imp 15639 89
= 15632 5
imp 15641 89
all 15642
imp 15643 89
imp 15644 322
imp 15640 15645
spec 15278 13007 15279
spec 15646 59 15647
= 51 13007
imp 1730 322
spec 115 51 1558
spec 15650 13007 15651
= 1 13007
refl 13007
law 15654
subst 15653 13007 51 13022 15655
mp 15649 15652 15656
mp 15640 15648 15657
= 15632 153
imp 15659 89
all 15660
imp 15661 89
imp 322 15662
imp 570 15663
= 10503 2917
imp 15665 89
all 15666
imp 15667 89
imp 113 15668
imp 437 15669
all 15670
spec 10518 5 10519
spec 15671 51 15672
spec 15664 1 15673
mp 318 15674 1558
mp 322 15675 1558
mp 15636 15658 15676
intro 15677
intro 15678
gen 15679
gen 15680
mp 330 15631 15681
intro 15682
imp 102 313
spec 180 0 1558
spec 15684 1 15685
mp 102 15686 2116
gen 15687
mp 314 15683 15688
intro 15689
= 51 245
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 243 15695
imp 15696 89
= 51 264
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 262 15702
imp 15703 89
s 5024
+ 15705 1
= 15706 278
imp 15707 89
all 15708
imp 15709 89
+ 283 5024
= 51 15711
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 15710 15716
imp 15717 89
imp 15704 15718
imp 256 15719
all 15720
all 15721
imp 15697 89
imp 15722 15723
imp 15724 89
imp 15725 89
imp 15697 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
spec 305 51 1558
s 13007
= 237 15733
imp 15734 89
all 15735
imp 15736 89
* 1 15733
+ 15738 51
= 51 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15737 15744
imp 15745 89
* 173 51
s 15747
= 7 15748
imp 15749 89
all 15750
imp 15751 89
* 1 15748
+ 15753 5
= 51 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15752 15759
imp 15760 89
+ 3728 1
* 276 51
s 15763
= 15762 15764
imp 15765 89
all 15766
imp 15767 89
* 1 15764
+ 15769 3707
= 51 15770
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
imp 15768 15775
imp 15776 89
imp 15761 15777
imp 256 15778
all 15779
all 15780
imp 15746 89
imp 15781 15782
imp 15783 89
imp 15784 89
imp 15746 15785
imp 15786 89
spec 15729 51 1558
+ 236 0
= 15789 15733
spec 15735 0 1558
= 15789 1
+ 51 51
= 1 15733
= 15733 1
= 1 15793
= 15793 1
+ 51 0
s 15798
= 15799 198
add0 51
law 15801
refl 15799
law 15803
subst 15800 15798 51 15802 15804
addS 51 0
law 15806
subst 15797 15799 236 15805 15807
refl 15793
law 15809
subst 15796 15793 236 15808 15810
= 15733 198
refl 15733
law 15813
subst 15812 13007 51 13022 15814
subst 15795 236 15793 15811 15815
subst 15794 15733 15793 15816 15814
+ 15793 0
add0 15793
law 15819
= 15789 2890
refl 15789
law 15822
subst 15821 236 15793 15811 15823
subst 15792 15818 15793 15820 15824
subst 15792 15793 15733 15817 15825
mp 15790 15791 15826
intro 15827
mp 15737 1558 15828
* 0 15733
+ 15830 51
= 51 15831
spec 15741 0 1558
= 1 15831
= 15831 1
+ 0 51
spec 3 51 1558
= 15831 2884
= 15830 1
* 0 15793
spec 49 15793 1558
= 15830 48
refl 15830
law 15843
subst 15842 15733 15793 15816 15844
subst 15839 15840 0 15841 15845
refl 15831
law 15847
subst 15838 15830 0 15846 15848
subst 15835 15836 51 15837 15849
subst 15834 15831 51 15850 15848
mp 15832 15833 15851
intro 15852
mp 15743 15829 15853
intro 15854
mp 15746 1558 15855
mp 15781 1558 8935
mp 15746 15857 15855
intro 15858
mp 15784 15856 15859
intro 15860
mp 15787 15788 15861
intro 15862
mp 15731 15732 15863
intro 15864
gen 15865
mp 308 15690 15866
intro 15867
imp 122 89
= 226 225
= 225 4992
= 17 117
imp 15871 15872
imp 13413 15873
= 4992 226
= 117 5
imp 15875 15876
imp 1319 15877
all 15878
spec 231 5 1558
spec 15879 17 15880
spec 15874 1 15881
imp 15305 441
spec 211 17 1558
spec 15883 5 15884
mp 15869 15885 1558
mp 452 15882 15886
* 117 6
= 1 15888
refl 225
law 15890
subst 15889 225 226 1558 15891
mp 15870 15887 15892
subst 4441 5 17 15893 4443
mp 37 1558 15894
intro 15895
= 4992 225
imp 15897 6399
imp 137 15898
* 132 198
= 15900 226
= 132 5
imp 15901 15902
imp 8665 15903
all 15904
spec 231 17 1558
spec 15905 5 15906
spec 15899 1 15907
mp 122 15908 1558
mp 227 15909 1558
mp 37 1558 15910
intro 15911
mp 15869 15896 15912
intro 15913
dne 15914
intro 15915
gen 15916
gen 15917
gen 15918
mp 235 15868 15919
intro 15920
= 14599 0
= 132 133
= 1 3904
refl 3902
law 15925
subst 15924 3902 117 3908 15926
subst 15923 0 1 3000 15927
subst 6400 118 17 1558 15928
intro 15929
= 15172 0
= 11603 0
imp 15932 196
spec 223 64 1558
spec 15933 1 15934
+ 3350 5
= 15936 1
= 1 15314
mulS 1 5
law 15939
refl 14599
law 15941
subst 15938 14599 15172 15940 15942
subst 15937 14599 0 1558 15943
mp 15931 15935 15944
mp 196 15930 15945
intro 15946
+ 15888 14599
+ 15888 0
= 15948 15949
+ 1 15314
= 15951 2890
= 15314 0
imp 15952 15953
+ 1 15319
= 15955 13
= 15319 5
imp 15956 15957
all 15958
spec 46 14599 1558
spec 15959 0 15960
spec 15954 15888 15961
* 132 173
+ 15963 15314
= 15964 1
* 118 6
* 5970 173
= 15967 1
* 17 6
* 117 173
= 15970 1
+ 15963 0
= 1 15972
add0 15888
law 15974
refl 15949
law 15976
subst 15973 15949 15888 15975 15977
= 1 15963
refl 15888
law 15980
subst 15979 15888 15969 1558 15981
subst 15971 15888 15949 15978 15982
* 1 173
= 15967 15984
refl 15966
law 15986
subst 15985 118 17 1558 15987
subst 15968 15969 15949 15983 15988
+ 3707 117
+ 64 15990
+ 1 15991
= 1 15967
* 5921 3883
+ 5 132
* 15995 5893
= 15996 1
+ 1 64
+ 15998 15990
+ 13687 1
+ 5 11603
= 16000 16001
spec 22 64 10918
spec 16002 15990 16003
* 1 3883
* 117 3883
+ 16005 16006
* 5 5893
* 132 5893
+ 16008 16009
= 16010 1
+ 15998 16006
+ 13687 16009
= 16013 16000
= 16009 1
+ 117 3707
spec 3896 3707 3897
+ 11766 153
* 132 51
+ 16019 151
= 16020 1
+ 117 153
+ 132 151
= 16023 133
refl 16022
law 16025
subst 16024 153 3707 3722 16026
= 16020 3873
spec 53 117 1558
refl 16018
law 16030
subst 16028 11766 117 16029 16031
subst 16021 16022 16016 16027 16032
* 132 309
+ 16019 1418
= 16034 16035
spec 13754 51 13755
spec 16036 5 16037
subst 16015 16018 16016 16033 16038
subst 16015 16016 15990 16017 16039
refl 16012
law 16041
subst 16014 16006 15990 16040 16042
+ 1 16009
= 16010 16044
= 16008 1
+ 52 64
+ 10969 3350
+ 1 3350
= 16048 16049
refl 16047
law 16051
subst 16050 52 1 11030 16052
spec 11037 5 11038
subst 16046 16047 15998 16053 16054
refl 16007
law 16056
subst 16045 16005 15998 16055 16057
subst 16011 16012 15999 16043 16058
* 15995 1
+ 59 1418
= 16060 16061
spec 79 117 11048
spec 16062 3883 16063
subst 15997 16007 15999 16059 16064
subst 15997 15999 15992 16004 16065
* 5921 6
* 15995 173
= 16068 16060
refl 16067
law 16070
subst 16069 6 3883 13457 16071
spec 3896 1 3897
subst 15985 118 5921 16073 15987
subst 15968 16067 15994 16072 16074
subst 15968 15994 15992 16066 16075
subst 15993 15966 15992 16076 15987
+ 15990 15998
+ 3712 132
+ 16079 13687
= 16080 1
+ 64 117
+ 1 16082
+ 3707 16083
+ 3350 132
+ 5 16085
+ 3712 16086
= 16087 1
+ 3707 16082
+ 1 16089
+ 3712 16085
+ 5 16091
= 16092 8
+ 3712 11603
+ 3350 3713
= 16094 16095
spec 13860 64 13861
spec 16096 117 16097
refl 16090
law 16099
subst 16093 16089 15991 16098 16100
spec 13860 1 13861
spec 12875 16082 16102
subst 16088 16090 15992 16101 16103
+ 117 15998
+ 3707 16105
+ 132 13687
+ 3712 16107
= 16108 3713
= 16107 1
+ 117 64
+ 1 16111
+ 132 3350
+ 5 16113
= 16114 8
spec 3896 64 3897
refl 16112
law 16117
subst 16115 16111 16082 16116 16118
spec 5954 64 11373
subst 16110 16112 16083 16119 16120
refl 16106
law 16122
subst 16109 16105 16083 16121 16123
+ 16079 1
+ 3712 133
= 16125 16126
+ 874 5
+ 16128 1
= 16129 13856
all 16130
spec 23 3707 1558
spec 16131 117 16132
spec 16127 15998 16133
subst 16081 16106 16084 16124 16134
subst 16081 16084 15992 16104 16135
+ 15990 14599
+ 16079 15314
= 16138 16125
= 15314 1
= 15314 59
subst 16141 6 3883 13457 15942
subst 16140 16005 15998 16055 16142
refl 16137
law 16144
subst 16139 14599 15998 16143 16145
= 15964 15951
= 15963 1
= 15963 1418
subst 16149 6 3883 13457 15981
subst 16148 16006 15990 16040 16150
refl 15948
law 16152
subst 16147 15888 15990 16151 16153
subst 15965 16137 16078 16146 16154
subst 15965 16078 15992 16136 16155
subst 15965 15992 15966 16077 16156
subst 15965 15966 15949 15989 16157
mp 15950 15962 16158
mp 15922 15947 16159
mp 6399 1558 16160
intro 16161
gen 16162
mp 121 1558 16163
intro 16164
dne 16165
intro 16166
intro 16167
gen 16168
gen 16169
gen 16170
mp 232 15921 16171
intro 16172
+ 5 198
= 16174 0
= 198 0
imp 16175 16176
imp 222 16177
all 16178
= 2890 0
imp 16180 2738
ind 222
mp 16181 16182 2784
= 9 0
nz 8
law 16185
s 18
= 16187 1
+ 17 6
= 1 16189
addS 5 1
law 16191
refl 16174
law 16193
subst 16190 16174 9 16192 16194
subst 16188 16174 0 1558 16195
mp 16184 16186 16196
intro 16197
dne 16198
intro 16199
intro 16200
gen 16201
mp 16179 16183 16202
gen 16203
mp 224 16173 16204
intro 16205
spec 6726 1 6727
spec 2719 5 16207
spec 7810 1 7811
mp 113 16209 1558
mp 192 16210 1558
mp 191 16208 16211
mp 209 16212 1558
mp 8916 8917 16213
intro 16214
dne 16215
intro 16216
intro 16217
gen 16218
gen 16219
mp 220 16206 16220
intro 16221
mp 197 14914 1558
spec 1447 1 1558
+ 638 5
= 16225 1
= 1 138
refl 140
law 16228
subst 16227 140 17 1558 16229
subst 2112 17 140 16230 2114
= 16225 133
+ 51 5921
+ 117 198
+ 132 6
= 1 16235
= 16235 1
+ 132 3883
= 16238 1
+ 51 5970
= 16240 309
refl 5950
law 16242
subst 16241 118 5921 16073 16243
+ 132 309
+ 51 133
= 16245 16246
spec 11365 51 11366
spec 16247 1 16248
subst 16239 5950 16233 16244 16249
= 16235 133
refl 16234
law 16252
subst 16251 198 309 2913 16253
subst 16237 5949 16233 16250 16254
subst 16236 16234 16233 16255 16253
+ 3859 1
+ 3861 5
= 16258 1
+ 3861 1
= 16260 16246
spec 12888 117 12889
spec 16261 1 16262
subst 16259 5950 16233 16244 16263
= 16225 13
refl 742
law 16266
subst 16265 376 3859 3918 16267
subst 16226 16257 16233 16264 16268
subst 16226 16233 16234 16256 16269
subst 16232 198 5 14153 16270
subst 16226 140 17 16231 16271
mp 2710 16224 16272
intro 16273
mp 1449 1558 16274
intro 16275
gen 16276
mp 201 16223 16277
intro 16278
dne 16279
mp 2713 1558 16280
intro 16281
= 117 118
subst 16283 0 1 3000 5682
subst 7008 25 5 1558 16284
mp 37 1558 16285
intro 16286
dne 16287
mp 2713 1558 16288
intro 16289
mp 197 16282 16290
intro 16291
dne 16292
mp 2713 1558 16293
intro 16294
gen 16295
mp 112 1558 16296
intro 16297
dne 16298
intro 16299
intro 16300
gen 16301
gen 16302
mp 216 16222 16303
intro 16304
imp 191 89
= 8 173
imp 16307 89
all 16308
imp 16309 89
imp 16306 16310
all 16311
imp 211 16312
all 16313
imp 102 89
imp 16315 1550
all 16316
ind 211
mp 102 1558 2116
intro 16319
dne 16320
intro 16321
gen 16322
mp 16317 16318 16323
= 25 376
imp 16325 89
all 16326
imp 16327 89
spec 180 1 1558
spec 179 17 16329
spec 15883 1 1558
= 639 6
imp 16332 89
all 16333
imp 16334 89
imp 712 16335
spec 180 17 1558
spec 16336 1 16337
mp 126 16338 1558
subst 6723 198 5 14153 16339
mp 2713 1558 16340
intro 16341
mp 365 16331 16342
mp 357 16330 16343
subst 15301 198 5 14153 16344
mp 16328 1558 16345
intro 16346
gen 16347
mp 201 16223 16348
intro 16349
dne 16350
mp 16310 1558 16351
intro 16352
spec 102 6 1558
subst 15231 0 1 3000 16354
mp 16310 1558 16355
intro 16356
mp 197 16353 16357
intro 16358
dne 16359
intro 16360
gen 16361
intro 16362
gen 16363
mp 16314 16324 16364
mp 212 16305 16365
intro 16366
imp 16176 89
= 6 198
imp 16369 89
all 16370
imp 16371 89
imp 16368 16372
imp 203 16373
all 16374
imp 2738 89
= 0 198
imp 16377 89
all 16378
imp 16379 89
imp 16376 16380
ind 203
mp 2738 1558 1755
intro 16383
dne 16384
intro 16385
mp 16381 16382 16386
= 198 198
spec 16370 1 1558
refl 198
law 16390
mp 16388 16389 16391
intro 16392
intro 16393
intro 16394
gen 16395
mp 16375 16387 16396
mp 204 16367 16397
intro 16398
mp 191 16208 1558
spec 115 1 1558
spec 114 5 16401
subst 4441 5 1 1558 4443
mp 2122 16402 16403
mp 209 16400 16404
mp 8916 8917 16405
intro 16406
intro 16407
gen 16408
gen 16409
mp 195 16399 16410
intro 16411
nz 1
law 16413
= 16174 2892
+ 1 6
= 16416 2890
= 6 0
imp 16417 16418
+ 1 173
= 16420 13
= 173 5
imp 16421 16422
all 16423
spec 46 198 1558
spec 16424 0 16425
spec 16419 5 16426
= 16189 1
= 1 5676
refl 2892
law 16430
subst 16429 2892 5 13447 16431
subst 13426 5 2892 16432 1558
+ 17 3883
= 16434 1
+ 17 309
= 16436 13435
spec 11209 51 11210
spec 16437 1 16438
subst 16435 12376 13423 13433 16439
= 16189 25
subst 16441 198 309 2913 16194
subst 16428 12375 13423 16440 16442
subst 16428 13423 7 13462 16443
subst 16428 7 2892 16433 16444
mp 16415 16427 16445
mp 16176 16414 16446
mp 89 1558 16447
intro 16448
gen 16449
mp 184 1558 16450
intro 16451
dne 16452
intro 16453
gen 16454
mp 187 16412 16455
intro 16456
spec 15578 1 1558
+ 376 5
= 16459 198
= 1 140
refl 25
law 16462
subst 16461 25 5 1558 16463
subst 4441 5 25 16464 4443
= 16459 1
+ 51 42
s 25
s 140
= 1 16469
= 16469 1
+ 42 51
+ 5 117
+ 16473 51
= 16474 1
+ 1 5893
spec 12377 17 12379
+ 1 5920
+ 5 3894
= 16479 8
refl 16478
law 16481
subst 16480 5920 5893 5924 16482
+ 16473 1
= 16484 11207
spec 22 17 10918
spec 16485 51 16486
subst 16475 16478 16476 16483 16487
subst 16475 16476 16467 16477 16488
s 42
= 1 16474
+ 42 0
s 16492
+ 16473 0
s 16494
= 16495 198
add0 42
law 16497
refl 16493
law 16499
subst 16496 16492 42 16498 16500
addS 42 0
law 16502
subst 16475 16493 16490 16501 16503
refl 16472
law 16505
subst 16491 16472 16490 16504 16506
= 16469 198
spec 5922 1 5923
refl 16468
law 16510
subst 16508 25 42 16509 16511
subst 16471 16490 16472 16507 16512
subst 16471 16472 16467 16489 16513
subst 16470 16468 16467 16514 16511
+ 3859 5
= 16516 1
+ 51 140
= 16518 309
refl 13435
law 16520
subst 16519 25 42 16509 16521
= 16257 5950
spec 12888 17 12889
spec 16523 1 16524
subst 16517 13435 16467 16522 16525
= 16459 13
refl 174
law 16528
subst 16527 173 5893 5938 16529
subst 16466 13434 16467 16526 16530
subst 16466 16467 16468 16515 16531
subst 16460 25 5 16465 16532
mp 175 16458 16533
intro 16534
mp 15580 1558 16535
intro 16536
gen 16537
mp 112 1558 16538
intro 16539
dne 16540
intro 16541
gen 16542
gen 16543
mp 181 16457 16544
intro 16545
spec 135 1 1558
+ 118 5
= 16548 18
= 5971 118
= 5970 117
imp 16550 16551
= 8360 8
= 8359 5
imp 16553 16554
all 16555
spec 40 118 1558
spec 16556 17 16557
spec 16552 5 16558
+ 5970 17
= 16560 1
+ 1 16473
+ 138 5
= 1 16563
= 16563 1
+ 5888 5
= 16566 1
+ 5 5921
spec 32 117 11225
+ 17 5970
= 16570 25
refl 11207
law 16572
subst 16571 118 5921 16073 16573
+ 5888 1
+ 17 133
= 16575 16576
spec 10876 117 10877
spec 16577 1 16578
subst 16567 11207 16568 16574 16579
subst 16567 16568 16562 16569 16580
= 16563 13
spec 3896 5 3897
refl 164
law 16584
subst 16582 140 16473 16583 16585
subst 16565 16484 16562 16581 16586
subst 16564 164 16562 16587 16585
+ 5921 5
+ 15995 17
= 16590 1
+ 1 140
+ 5 138
= 16593 8
refl 16592
law 16595
subst 16594 140 16473 16583 16596
+ 15995 1
= 16598 5953
spec 22 117 10918
spec 16599 5 16600
subst 16591 16592 16562 16597 16601
= 16560 42
refl 16548
law 16604
subst 16603 118 5921 16073 16605
subst 16561 16589 16562 16602 16606
subst 16561 16562 164 16588 16607
subst 16561 164 18 1558 16608
mp 16549 16559 16609
mp 119 16547 16610
intro 16611
mp 137 1558 16612
intro 16613
gen 16614
mp 167 1558 16615
intro 16616
dne 16617
intro 16618
gen 16619
gen 16620
gen 16621
mp 172 16546 16622
intro 16623
= 3800 151
imp 16625 89
all 16626
imp 16627 89
= 3812 1128
imp 16629 89
all 16630
imp 16631 89
+ 3707 1418
+ 1128 16633
= 16634 151
spec 16630 16633 1558
+ 3712 64
+ 3659 16637
= 16638 1048
= 1 10764
refl 552
law 16641
subst 16640 552 132 1558 16642
subst 2071 132 552 16643 2073
* 10764 5
+ 3712 16645
+ 3659 16646
* 10764 1
= 16647 16648
= 1 5970
refl 118
law 16651
subst 16650 118 17 1558 16652
subst 2112 17 118 16653 2114
= 16647 1
+ 3707 874
+ 5012 16656
+ 64 16657
* 552 118
* 10764 5970
= 1 16660
= 16660 1
+ 5 272
* 16663 5921
+ 17 589
* 16665 15995
= 16666 1
+ 64 3707
+ 5012 874
+ 16668 16669
+ 3350 3712
+ 927 7255
+ 16671 16672
= 16673 1
+ 3707 16669
+ 64 16675
+ 3712 16672
+ 3350 16677
= 16678 11603
+ 3712 10846
+ 927 3713
= 16680 16681
spec 13860 5012 13861
spec 16682 874 16683
refl 16676
law 16685
subst 16679 16675 16657 16684 16686
+ 16671 1
= 16688 16095
spec 11713 3707 11714
spec 16689 16669 16690
subst 16674 16676 16658 16687 16691
* 5 5921
* 272 5921
+ 16693 16694
* 17 15995
* 589 15995
+ 16696 16697
= 16698 1
+ 16668 16694
+ 16671 16697
= 16701 16688
= 16697 1
+ 1273 1128
+ 2964 3659
= 16705 1
+ 5012 1128
+ 927 3659
= 16708 10846
spec 11434 117 11435
refl 16707
law 16711
subst 16709 1128 874 16710 16712
+ 1 3659
= 16705 16714
refl 16704
law 16716
subst 16715 1273 5012 11436 16717
subst 16706 16707 16669 16713 16718
* 589 8
+ 2964 1618
= 16720 16721
* 596 8
+ 3379 1695
= 16723 16724
all 16725
spec 74 272 1558
spec 16726 1 16727
spec 16722 117 16728
subst 16703 16704 16669 16719 16729
refl 16700
law 16731
subst 16702 16694 16669 16730 16732
+ 1 16697
= 16698 16734
= 16696 1
+ 59 3707
+ 69 3712
= 16738 3714
refl 16737
law 16740
subst 16739 59 64 12933 16741
spec 10986 1 10987
spec 72 117 16743
subst 16736 16737 16668 16742 16744
refl 16695
law 16746
subst 16735 16693 16668 16745 16747
subst 16699 16700 16670 16733 16748
* 16665 1
+ 70 1618
= 16750 16751
* 140 1
+ 331 59
= 16753 16754
all 16755
spec 80 5 1558
spec 16756 272 16757
spec 16752 5921 16758
subst 16667 16695 16670 16749 16759
subst 16667 16670 16658 16692 16760
* 16663 118
* 16665 5970
= 16763 16750
refl 16762
law 16765
subst 16764 118 5921 16073 16766
* 1 5970
= 16660 16768
spec 11078 5 11079
refl 16659
law 16771
subst 16769 552 16663 16770 16772
subst 16662 16762 16664 16767 16773
subst 16662 16664 16658 16761 16774
subst 16661 16659 16658 16775 16772
+ 5012 3707
+ 64 16777
+ 874 16778
+ 927 3712
+ 3350 16780
+ 7255 16781
= 16782 1
+ 874 16777
+ 64 16784
+ 7255 16780
+ 3350 16786
= 16787 11603
= 16786 1
+ 874 3707
+ 5012 16790
+ 7255 3712
+ 927 16792
= 16793 10846
+ 7255 1
+ 1 7255
= 16795 16796
spec 15 874 1558
spec 16797 3707 16798
refl 16791
law 16800
subst 16794 16790 16656 16799 16801
+ 7255 10846
+ 927 16795
= 16803 16804
+ 7282 8
+ 7282 1
+ 5 16807
= 16806 16808
all 16809
spec 34 874 1558
spec 16810 5012 16811
spec 16805 3707 16812
subst 16789 16791 16657 16802 16813
refl 16785
law 16815
subst 16788 16784 16657 16814 16816
+ 7255 11603
+ 3350 16795
= 16818 16819
spec 16810 64 16811
spec 16820 16777 16821
subst 16783 16785 16658 16817 16822
* 552 1
+ 3707 16824
+ 874 16825
+ 7255 16646
= 16827 16795
= 16646 1
+ 64 5012
+ 3707 16830
+ 3350 927
+ 3712 16832
= 16833 1
+ 3707 5012
+ 64 16835
+ 3712 927
+ 3350 16837
= 16838 11603
spec 3715 5012 3716
refl 16836
law 16841
subst 16839 16835 16777 16840 16842
spec 16096 5012 16097
subst 16834 16836 16778 16843 16844
= 16646 3713
= 16645 1
* 16663 1
* 16665 5
= 16849 1
+ 59 1273
+ 69 2964
= 16852 1
+ 64 1273
+ 3350 2964
= 16855 11603
refl 16854
law 16857
subst 16856 1273 5012 11436 16858
= 16852 11440
refl 16851
law 16861
subst 16860 59 64 12933 16862
subst 16853 16854 16830 16859 16863
spec 16752 1 16758
subst 16850 16851 16830 16864 16865
= 16645 64
refl 16824
law 16868
subst 16867 552 16663 16770 16869
subst 16847 16848 16830 16866 16870
refl 16825
law 16872
subst 16846 16824 16830 16871 16873
subst 16829 16831 16778 16845 16874
refl 16826
law 16876
subst 16828 16825 16778 16875 16877
+ 1 16646
= 16647 16879
+ 1128 16825
refl 16881
law 16882
subst 16880 1128 874 16710 16883
subst 16655 16826 16779 16878 16884
subst 16655 16779 16658 16823 16885
subst 16655 16658 16659 16776 16886
subst 16649 118 17 16654 16887
subst 16639 552 132 16644 16888
mp 16635 16636 16889
intro 16890
mp 16632 1558 16891
intro 16892
gen 16893
mp 121 1558 16894
intro 16895
dne 16896
mp 16628 1558 16897
intro 16898
gen 16899
mp 136 1558 16900
intro 16901
dne 16902
intro 16903
intro 16904
gen 16905
gen 16906
gen 16907
gen 16908
mp 163 16624 16909
intro 16910
+ 5885 1
= 16912 138
imp 16913 89
all 16914
imp 16915 89
+ 1131 1
= 16917 5885
imp 16918 89
all 16919
imp 16920 89
+ 5885 8
= 16922 138
spec 16919 8 1558
+ 1131 18
= 16925 5921
+ 10764 1
= 16925 16927
= 16925 1
+ 5 5945
+ 1 16930
+ 552 118
+ 10764 5970
= 1 16933
= 16933 1
+ 16663 5921
+ 16665 15995
= 16937 1
+ 1 5945
+ 5 16939
spec 32 5945 11225
+ 272 5921
+ 5 16942
+ 589 15995
+ 17 16944
= 16945 25
= 16944 1
+ 1 5885
+ 5 1131
= 16949 8
spec 11078 117 11079
refl 16948
law 16952
subst 16950 5885 5945 16951 16953
+ 596 8
+ 5 1649
= 16955 16956
all 16957
spec 34 272 1558
spec 16958 1 16959
spec 5912 117 16960
subst 16947 16948 16939 16954 16961
refl 16943
law 16963
subst 16946 16942 16939 16962 16964
+ 16665 1
+ 17 1572
= 16966 16967
spec 10876 272 10877
spec 16968 5921 16969
subst 16938 16943 16940 16965 16970
subst 16938 16940 16931 16941 16971
+ 16663 118
+ 16665 5970
= 16974 16966
refl 16973
law 16976
subst 16975 118 5921 16073 16977
+ 1 5970
= 16933 16979
refl 16932
law 16981
subst 16980 552 16663 16770 16982
subst 16935 16973 16936 16978 16983
subst 16935 16936 16931 16972 16984
subst 16934 16932 16931 16985 16982
+ 5945 13
+ 132 589
+ 16988 10927
= 16989 1
+ 1 16663
+ 117 16991
+ 5 16665
+ 132 16993
= 16994 1
+ 117 16663
+ 1 16996
+ 132 16665
+ 5 16998
= 16999 8
+ 132 25
= 17001 16576
spec 11365 5 11366
spec 17002 272 17003
refl 16997
law 17005
subst 17000 16996 16930 17004 17006
spec 5954 16663 11373
subst 16995 16997 16931 17007 17008
+ 272 13
+ 117 17010
+ 589 10927
+ 132 17012
= 17013 133
= 17012 1
+ 1 552
+ 5 10764
= 17017 8
refl 17016
law 17019
subst 17018 552 16663 16770 17020
spec 5912 5 16960
subst 17015 17016 16991 17021 17022
refl 17011
law 17024
subst 17014 17010 16991 17023 17025
+ 16988 1
+ 132 1572
= 17027 17028
+ 552 1
= 17030 11362
all 17031
spec 23 117 1558
spec 17032 272 17033
spec 17029 13 17034
subst 16990 17011 16992 17026 17035
subst 16990 16992 16931 17009 17036
+ 5945 8
+ 16988 18
= 17039 17027
refl 17038
law 17041
subst 17040 8 13 11167 17042
+ 1 18
= 16925 17044
refl 16922
law 17046
subst 17045 5885 5945 16951 17047
subst 16929 17038 16987 17043 17048
subst 16929 16987 16931 17037 17049
subst 16929 16931 16932 16986 17050
subst 16928 118 17 16654 17051
subst 16926 552 132 16644 17052
mp 16923 16924 17053
intro 17054
mp 16921 1558 17055
intro 17056
gen 17057
mp 121 1558 17058
intro 17059
dne 17060
mp 16916 1558 17061
intro 17062
gen 17063
mp 136 1558 17064
intro 17065
dne 17066
intro 17067
intro 17068
gen 17069
gen 17070
gen 17071
gen 17072
mp 150 16911 17073
intro 17074
= 5952 17
spec 2401 8 1558
+ 272 18
= 17078 1
= 17078 13
= 1 8359
subst 17081 5970 117 1558 8485
subst 3414 117 5970 17082 3416
+ 1 15995
+ 8359 5
= 1 17085
= 17085 1
+ 8672 5
= 17088 1
+ 5 3895
spec 32 132 11225
+ 17 552
= 17092 25
spec 5901 1 5902
refl 5953
law 17095
subst 17093 133 3895 17094 17096
+ 8672 1
+ 17 1334
= 17098 17099
spec 10876 132 10877
spec 17100 1 17101
subst 17089 5953 17090 17097 17102
subst 17089 17090 17084 17091 17103
= 17085 13
spec 5901 5 5902
refl 5971
law 17107
subst 17105 5970 15995 17106 17108
subst 17087 16598 17084 17104 17109
subst 17086 5971 17084 17110 17108
+ 132 13
+ 272 10927
= 17113 1
+ 5 8359
= 17115 8
refl 16979
law 17117
subst 17116 5970 15995 17106 17118
spec 5913 1 5914
spec 11364 5 17120
subst 17114 16979 17084 17119 17121
= 17078 1334
refl 5952
law 17124
subst 17123 8 13 11167 17125
subst 17079 17112 17084 17122 17126
subst 17079 17084 5971 17111 17127
subst 17080 5970 117 17083 17128
subst 17079 118 17 16654 17129
mp 17076 17077 17130
intro 17131
mp 2403 1558 17132
intro 17133
gen 17134
mp 121 1558 17135
intro 17136
dne 17137
mp 1319 1558 17138
intro 17139
gen 17140
mp 121 1558 17141
intro 17142
dne 17143
intro 17144
intro 17145
gen 17146
gen 17147
gen 17148
mp 131 17075 17149
intro 17150
= 2892 1
spec 111 0 1558
= 5676 1
subst 17154 5 1 1558 13447
mp 17152 17153 17155
intro 17156
intro 17157
gen 17158
gen 17159
mp 116 17151 17160
intro 17161
= 2884 198
spec 105 51 1558
= 1 6
subst 17165 198 309 2913 16391
subst 2889 309 198 17166 2886
mp 17163 17164 17167
intro 17168
gen 17169
mp 108 17162 17170
intro 17171
spec 100 1 1558
spec 3 1 1558
mp 3 17173 17174
intro 17175
gen 17176
mp 103 17172 17177
intro 17178
= 2890 1
spec 95 0 1558
mp 17180 17181 2896
intro 17182
gen 17183
mp 98 17179 17184
intro 17185
spec 90 1 1558
mp 56 17187 2807
intro 17188
gen 17189
mp 93 17186 17190
intro 17191
* 69 198
* 17 226
= 17193 17194
imp 84 17195
all 17196
* 59 0
* 5 2277
= 17198 17199
ind 84
* 69 0
= 17202 1
* 17 0
= 17204 70
= 1 1515
refl 2277
law 17207
subst 17206 2277 0 2313 17208
refl 1515
law 17210
subst 17205 0 2277 17209 17211
= 1 17204
mul0 5
law 17214
subst 17213 1515 0 17215 17211
subst 1746 1515 17199 17212 17216
mul0 59
law 17218
subst 17203 0 17199 17217 17219
mp 17200 17201 17220
* 426 6
= 17222 1
+ 82 69
* 426 5
+ 17225 426
= 17226 1
+ 83 69
+ 14075 426
= 17229 1
+ 59 5
* 17 17231
+ 69 17
* 117 17233
= 17234 331
= 1 15969
mulS 5 1
law 17237
refl 226
law 17239
subst 17236 226 17231 17238 17240
refl 17232
law 17242
subst 17235 17231 226 17241 17243
= 1 17234
+ 69 1
* 117 17246
+ 14075 331
= 17247 17248
spec 11779 59 11780
spec 17249 5 17250
subst 17245 17232 17228 17251 17243
subst 17230 17232 17194 17244 17252
= 17226 13229
refl 17224
law 17255
subst 17254 82 83 1558 17256
subst 17227 17228 17194 17253 17257
mulS 69 1
law 17259
subst 17223 17224 17194 17258 17260
intro 17261
gen 17262
mp 17197 17221 17263
gen 17264
gen 17265
mp 87 17192 17266
intro 17267
+ 117 17
* 17269 5
= 17270 1
* 1 18
* 5 17269
= 17273 1
+ 1369 64
+ 3707 3350
= 17276 1
+ 70 64
+ 153 3350
+ 153 1
= 17279 17280
spec 66 1 1558
spec 65 5 17282
refl 17278
law 17284
subst 17281 64 59 17283 17285
= 17276 16049
spec 65 17 17282
refl 17275
law 17289
subst 17287 1369 70 17288 17290
subst 17277 17278 77 17286 17291
* 5 118
+ 3707 59
= 17293 17294
spec 73 17 11022
spec 17295 5 17296
subst 17274 17275 77 17292 17297
* 17269 1
* 1 17269
= 17299 17300
spec 66 18 1558
spec 17301 1 17302
subst 17271 17272 77 17298 17303
gen 17304
gen 17305
gen 17306
mp 81 17268 17307
intro 17308
* 17 16174
+ 69 225
= 17310 17311
imp 72 17312
all 17313
* 5 2890
+ 59 1515
= 17315 17316
ind 72
* 17 2892
= 17319 1
= 69 1
+ 59 0
+ 69 0
= 17323 17246
refl 17322
law 17325
subst 17324 0 1515 17216 17326
= 1 17323
add0 59
law 17329
subst 17328 17322 59 17330 17326
subst 17321 17322 17316 17327 17331
= 17319 70
refl 17315
law 17334
subst 17333 2890 1 2896 17335
subst 17320 59 17316 17332 17336
mp 17317 17318 17337
* 117 16189
= 17339 1
* 17 9
* 117 16187
= 17342 1
+ 68 17
* 117 18
+ 17345 117
= 17346 1
+ 71 17
+ 426 153
+ 17349 117
= 17350 1
+ 70 17
+ 69 17352
+ 153 117
+ 426 17354
+ 426 1
= 17355 17356
mulS 17 1
law 17358
subst 15889 225 17352 17359 15891
refl 17353
law 17361
subst 17357 17352 225 17360 17362
+ 17349 1
+ 426 17280
= 17364 17365
+ 5007 5
+ 17367 1
+ 5007 8
= 17368 17369
all 17370
spec 23 69 1558
spec 17371 70 17372
spec 17366 17 17373
subst 17351 17353 17311 17363 17374
= 17346 5921
refl 17344
law 17377
subst 17376 68 71 1558 17378
subst 17347 17348 17311 17375 17379
mulS 17 8
law 17381
subst 17343 17344 17311 17380 17382
= 17339 331
refl 17310
law 17385
subst 17384 16174 9 16192 17386
subst 17340 17341 17311 17383 17387
intro 17388
gen 17389
mp 17314 17338 17390
gen 17391
gen 17392
mp 75 17309 17393
intro 17394
= 226 14938
imp 65 17396
all 17397
= 2277 48
ind 65
= 1515 1
subst 2346 48 0 2344 2348
subst 17401 0 48 17402 2313
mp 17399 17400 17403
= 15969 1
= 17233 1
+ 64 5
* 6 17
= 1 17408
spec 62 1 1558
spec 61 5 17410
refl 14938
law 17412
subst 17409 14938 17407 17411 17413
= 17233 42
refl 17231
law 17416
subst 17415 59 64 1558 17417
subst 17406 17407 14938 17414 17418
subst 17405 17231 14938 17419 17238
intro 17420
gen 17421
mp 17398 17404 17422
gen 17423
mp 67 17395 17424
intro 17425
* 6 198
+ 226 198
= 17427 17428
imp 61 17429
all 17430
+ 2277 0
= 15057 17432
ind 61
= 15061 1
+ 1515 0
= 1 17436
add0 2277
law 17438
refl 17432
law 17440
subst 17437 17432 2277 17439 17441
subst 1746 2277 17432 17442 17209
subst 17435 0 17432 17443 15065
mp 17433 17434 17444
* 173 6
= 17446 1
+ 13674 173
= 17448 1
+ 60 6
+ 69 5
+ 17451 173
= 17452 1
+ 60 5
s 17454
+ 17451 17
s 17456
= 17457 1
+ 17231 1
s 17459
+ 17233 5
s 17461
= 17462 1
+ 17231 198
+ 17233 6
= 17465 16416
refl 17464
law 17467
subst 17466 17231 226 17241 17468
= 1 17465
addS 17231 1
law 17471
subst 17470 17464 17460 17472 17468
subst 17463 17464 17428 17469 17473
= 17457 198
+ 17451 1
+ 17246 5
= 17476 17477
+ 522 1
+ 17356 5
= 17479 17480
all 17481
spec 29 59 1558
spec 17482 1 17483
spec 17478 5 17484
refl 17455
law 17486
subst 17475 17454 17459 17485 17487
subst 17458 17460 17428 17474 17488
addS 60 5
law 17490
subst 17453 17455 17428 17489 17491
= 17448 16420
subst 17493 58 60 1558 15185
subst 17449 17450 17428 17492 17494
mulS 6 1
law 17496
subst 17447 15183 17428 17495 17497
intro 17498
gen 17499
mp 17431 17445 17500
gen 17501
mp 63 17426 17502
intro 17503
* 51 198
= 17505 198
imp 56 17506
all 17507
* 51 0
= 17509 0
ind 56
mul0 51
law 17512
mp 17510 17511 17513
* 51 6
= 17515 1
+ 55 51
+ 238 51
= 17518 1
+ 55 0
s 17520
+ 238 0
s 17522
= 17523 1
subst 2906 55 1 1558 2908
= 17523 198
add0 55
law 17527
refl 17521
law 17529
subst 17526 17520 55 17528 17530
subst 17524 2874 198 17525 17531
addS 55 0
law 17533
subst 17519 17521 198 17532 17534
mulS 51 1
law 17536
subst 17516 17517 198 17535 17537
intro 17538
gen 17539
mp 17508 17514 17540
mp 57 17504 17541
intro 17542
= 10969 1
+ 2277 1
+ 1515 5
= 17546 1
= 17546 13
refl 17545
law 17549
subst 17548 2277 0 2313 17550
subst 17547 2 1 17174 17551
mulS 1 0
law 17553
subst 17544 17545 1 17552 17554
gen 17555
mp 54 17543 17556
intro 17557
* 0 198
= 17559 0
imp 49 17560
all 17561
* 0 0
= 17563 0
ind 49
mul0 0
law 17566
mp 17564 17565 17567
* 0 6
= 17569 1
+ 48 0
+ 2345 0
= 17572 1
add0 48
law 17574
subst 17573 48 0 1558 17575
mulS 0 1
law 17577
subst 17570 17571 0 17576 17578
intro 17579
gen 17580
mp 17562 17568 17581
mp 50 17558 17582
intro 17583
= 118 25
imp 17585 6399
= 133 8
imp 17587 15902
all 17588
spec 40 17 1558
spec 17589 5 17590
spec 17586 1 17591
= 140 1
= 16473 1
spec 14 5 2885
subst 17594 13 8 17595 1558
subst 17593 42 8 17596 16509
mp 36 17592 17597
intro 17598
gen 17599
gen 17600
gen 17601
mp 47 17584 17602
intro 17603
+ 17 198
= 17605 16174
imp 17606 37
imp 38 17607
all 17608
= 2892 2890
imp 17610 109
ind 38
subst 17154 2890 1 2896 1558
subst 2311 2892 1 17613 16432
intro 17614
mp 17611 17612 17615
= 16468 9
inj 25 8
law 17618
+ 117 6
= 17620 1
subst 17621 16174 9 16192 1558
= 1 17620
addS 17 1
law 17624
refl 17605
law 17626
subst 17623 17605 16468 17625 17627
subst 16471 17605 9 17622 17628
mp 17617 17619 17629
mp 36 1558 17630
intro 17631
intro 17632
gen 17633
mp 17609 17616 17634
gen 17635
gen 17636
mp 41 17604 17637
intro 17638
+ 117 18
= 17640 1
+ 17269 5
= 17642 1
+ 10927 1
+ 17 117
+ 17645 1
= 17646 11630
spec 10876 17 10877
spec 17647 1 17648
= 17642 13
spec 5922 5 5923
refl 19
law 17652
subst 17650 18 10927 17651 17653
subst 17643 17644 31 17649 17654
= 1 17642
+ 17269 1
= 17657 11629
spec 5973 5 5974
spec 17658 1 17659
subst 17656 19 20 17660 17653
subst 17641 19 31 17655 17661
gen 17662
gen 17663
gen 17664
mp 35 17639 17665
intro 17666
+ 17 13
+ 140 17
= 1 17669
spec 5973 1 5974
spec 10875 5 17671
refl 26
law 17673
subst 17670 26 17668 17672 17674
= 17640 118
refl 20
law 17677
subst 17676 8 13 11167 17678
subst 17641 17668 26 17675 17679
subst 17643 20 26 17680 17660
gen 17681
gen 17682
gen 17683
mp 30 17667 17684
intro 17685
+ 18 198
+ 17 16174
= 17687 17688
imp 21 17689
all 17690
+ 8 0
+ 5 2890
= 17692 17693
ind 21
+ 18 0
= 17696 1
= 18 25
= 1 2892
refl 2890
law 17700
subst 17699 2890 1 2896 17701
refl 8
law 17703
subst 17698 1 2890 17702 17704
add0 8
law 17706
subst 17697 8 17693 17705 17707
mp 17694 17695 17708
+ 17269 6
= 17710 1
s 19
s 17642
= 17713 1
s 20
s 17640
= 17716 1
+ 17 9
+ 117 16187
= 17719 118
refl 17718
law 17721
subst 17720 9 16174 16195 17722
= 1 17719
addS 17 8
law 17725
subst 17724 17718 17715 17726 17722
subst 17717 17718 17688 17723 17727
= 17713 198
refl 17712
law 17730
subst 17729 19 20 1558 17731
subst 17714 17715 17688 17728 17732
addS 18 1
law 17734
subst 17711 17712 17688 17733 17735
intro 17736
gen 17737
mp 17691 17709 17738
gen 17739
gen 17740
mp 24 17686 17741
intro 17742
= 16174 13418
imp 14 17744
all 17745
= 2890 2
ind 14
+ 0 5
= 1 17749
refl 2
law 17751
subst 17750 2 1 17174 17752
subst 17152 1 2 17753 2896
mp 17747 17748 17754
s 13
= 1 13421
spec 11 1 1558
spec 10 5 17758
subst 17757 13418 17756 17759 13468
= 16187 198
refl 9
law 17762
subst 17761 8 13 1558 17763
subst 16188 17756 13418 17760 17764
subst 16428 9 13418 17765 16192
intro 17766
gen 17767
mp 17746 17755 17768
gen 17769
mp 16 17743 17770
intro 17771
+ 6 198
s 16174
= 17773 17774
imp 10 17775
all 17776
+ 198 0
= 17778 2891
ind 10
+ 6 0
= 17781 1
subst 16369 1 2890 17702 16391
add0 198
law 17784
subst 17782 198 2891 17783 17785
mp 17779 17780 17786
+ 173 6
= 17788 1
s 7
s 13424
= 17791 1
s 9
s 16187
= 17794 198
refl 17793
law 17796
subst 17795 9 16174 16195 17797
= 17791 198
refl 17790
law 17800
subst 17799 7 9 1558 17801
subst 17792 17793 17774 17798 17802
addS 6 1
law 17804
subst 17789 17790 17774 17803 17805
intro 17806
gen 17807
mp 17777 17787 17808
gen 17809
mp 12 17772 17810
intro 17811
+ 0 198
= 17813 198
imp 3 17814
all 17815
+ 0 0
= 17817 0
ind 3
add0 0
law 17820
mp 17818 17819 17821
+ 0 6
= 17823 1
s 2
s 17749
= 17826 198
refl 17825
law 17828
subst 17827 2 1 1558 17829
addS 0 1
law 17831
subst 17824 17825 198 17830 17832
intro 17833
gen 17834
mp 17816 17822 17835
mp 4 17812 17836"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n2 = 0) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n2 = 0) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2))))))))))) :=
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
