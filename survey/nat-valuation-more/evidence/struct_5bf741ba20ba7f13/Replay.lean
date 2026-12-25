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
s 1
s 5
v n0
+ 6 7
v n1
* 5 9
s 10
= 8 11
imp 12 3
all 13
imp 14 3
* 7 11
+ 16 5
= 0 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 15 22
imp 23 3
s 0
+ 25 7
v n7
= 26 27
imp 28 3
all 29
imp 30 3
s 9
+ 32 7
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 7 36
+ 42 9
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n9
* 9 51
s 52
+ 53 7
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 7 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 7
v n5
s 77
* 78 9
s 79
= 76 80
imp 81 3
all 82
imp 83 3
* 7 80
+ 85 34
= 0 86
imp 87 3
all 88
imp 89 3
imp 90 3
imp 84 91
imp 92 3
imp 93 3
imp 74 94
imp 95 3
imp 96 3
imp 24 97
imp 98 3
imp 99 3
all 100
imp 101 3
imp 102 3
all 103
imp 104 3
* 7 9
= 106 34
imp 105 107
all 108
* 41 7
= 110 9
imp 111 3
all 112
imp 113 3
imp 114 3
v n6
+ 116 7
= 117 5
imp 118 3
all 119
imp 120 3
= 9 1
imp 121 122
= 41 1
imp 124 122
v n11
* 9 126
s 127
+ 128 7
= 129 57
imp 130 3
all 131
imp 132 3
+ 62 127
= 41 134
imp 135 3
all 136
imp 137 3
imp 138 3
imp 133 139
imp 140 3
imp 50 141
imp 31 142
all 143
all 144
imp 145 94
imp 146 3
imp 147 3
imp 24 148
imp 149 3
imp 150 3
all 151
imp 152 3
imp 153 3
all 154
imp 155 3
= 106 77
imp 157 3
imp 156 158
imp 159 3
imp 160 3
all 161
imp 162 3
= 8 116
imp 164 3
all 165
imp 166 3
imp 124 3
* 116 7
= 169 9
imp 170 3
all 171
imp 172 3
imp 173 3
imp 168 174
imp 167 175
imp 176 3
imp 163 177
imp 178 3
imp 179 3
imp 125 180
imp 181 3
imp 182 3
imp 123 183
imp 184 3
imp 185 3
all 186
imp 187 3
= 7 0
imp 188 189
all 190
= 7 1
imp 121 192
imp 124 192
= 26 116
imp 195 3
all 196
imp 197 3
imp 198 142
all 199
all 200
s 41
* 202 9
s 203
= 76 204
imp 205 3
all 206
imp 207 3
* 7 204
+ 209 34
= 0 210
imp 211 3
all 212
imp 213 3
imp 214 3
imp 208 215
imp 216 3
imp 217 3
imp 201 218
imp 219 3
imp 220 3
imp 24 221
imp 222 3
imp 223 3
all 224
imp 225 3
imp 226 3
all 227
imp 228 3
* 7 0
= 230 77
imp 231 3
imp 229 232
imp 233 3
imp 234 3
all 235
imp 236 3
= 169 0
imp 238 3
all 239
imp 240 3
imp 241 3
imp 168 242
imp 167 243
imp 244 3
imp 237 245
imp 246 3
imp 247 3
imp 194 248
imp 249 3
imp 250 3
imp 193 251
imp 252 3
imp 253 3
all 254
imp 255 3
= 7 9
imp 256 257
all 258
imp 259 3
imp 191 260
imp 261 3
imp 115 262
imp 109 263
imp 4 264
all 265
all 266
all 267
all 268"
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
= 742 879
imp 914 89
all 915
imp 916 89
+ 884 117
= 17 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 917 923
imp 924 89
imp 925 89
imp 873 926
imp 927 89
imp 928 89
imp 252 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
= 174 596
imp 938 89
all 939
imp 940 89
* 5 767
s 942
+ 943 1
= 944 278
imp 945 89
all 946
imp 947 89
+ 283 942
= 132 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 948 954
imp 955 89
imp 271 956
imp 941 957
all 958
all 959
* 640 5
s 961
= 742 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 117
= 17 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 960 976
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
* 1 117
= 5 988
imp 989 89
imp 987 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 937 995
all 996
all 997
all 998
* 5 0
s 1000
+ 1001 1
= 1002 278
imp 1003 89
all 1004
imp 1005 89
+ 283 1000
= 132 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1006 1012
imp 1013 89
imp 271 1014
imp 870 1015
all 1016
all 1017
imp 1018 926
imp 1019 89
imp 1020 89
imp 252 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 196
all 1030
all 1031
= 117 0
imp 1033 89
* 5 800
s 1035
+ 1036 1
= 1037 278
imp 1038 89
all 1039
imp 1040 89
+ 283 1035
= 132 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1041 1047
imp 1048 89
imp 271 1049
imp 941 1050
all 1051
all 1052
imp 1053 976
imp 1054 89
imp 1055 89
imp 252 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
= 64 117
* 272 1
= 1066 17
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
+ 272 1
= 1072 51
imp 1073 89
all 1074
imp 1075 89
= 17 0
imp 1076 1077
imp 1033 1077
= 174 767
imp 1080 89
all 1081
imp 1082 89
v n10
* 5 1084
s 1085
+ 1086 1
= 1087 278
imp 1088 89
all 1089
imp 1090 89
+ 283 1085
= 132 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 271 1099
imp 1083 1100
all 1101
all 1102
* 866 5
s 1104
= 742 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 117
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 1118 89
imp 1103 1119
imp 1120 89
imp 1121 89
imp 252 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
* 1 17
= 1131 132
imp 1132 89
imp 1130 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
= 237 272
imp 1139 89
all 1140
imp 1141 89
imp 1034 1071
imp 1142 1143
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1079 1148
imp 1149 89
imp 1150 89
imp 1078 1151
imp 1152 89
imp 1071 1153
imp 1065 1154
imp 1064 1155
imp 1034 1156
all 1157
all 1158
all 1159
all 1160
all 1161
= 70 5
imp 1163 89
all 1164
imp 1165 89
= 331 5
imp 1167 89
all 1168
imp 1169 89
imp 1166 1170
imp 335 1171
all 1172
all 1173
all 1174
* 5 589
s 1176
+ 1177 1
= 1178 278
imp 1179 89
all 1180
imp 1181 89
+ 283 1176
= 132 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1182 1188
imp 1189 89
imp 271 1190
imp 256 1191
all 1192
all 1193
= 742 239
imp 1195 89
all 1196
imp 1197 89
+ 244 117
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1198 1204
imp 1205 89
imp 1206 89
imp 1194 1207
imp 1208 89
imp 1209 89
imp 252 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
= 1 51
imp 1218 1219
all 1220
all 1221
= 639 962
imp 1223 89
all 1224
imp 1225 89
+ 967 132
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1226 1232
imp 1233 89
imp 1234 89
imp 960 1235
imp 1236 89
imp 1237 89
imp 252 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 987 109
imp 1246 1247
all 1248
all 1249
all 1250
all 1251
imp 760 1050
all 1253
all 1254
imp 1255 854
imp 1256 89
imp 1257 89
imp 252 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
+ 767 589
= 174 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 1050
all 1272
all 1273
* 272 117
s 1275
+ 1276 1
+ 589 132
s 1278
* 1279 5
s 1280
= 1277 1281
imp 1282 89
all 1283
imp 1284 89
* 1 1281
+ 1286 1275
= 17 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1285 1292
imp 1293 89
imp 1294 89
imp 1274 1295
imp 1296 89
imp 1297 89
imp 252 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1266 1306
all 1307
all 1308
imp 865 1309
all 1310
all 1311
all 1312
imp 1083 1050
all 1314
all 1315
= 639 1105
imp 1317 89
all 1318
imp 1319 89
+ 1110 132
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 89
imp 1316 1329
imp 1330 89
imp 1331 89
imp 252 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1064 1166
imp 1340 1341
imp 137 1342
all 1343
all 1344
all 1345
all 1346
all 1347
imp 1077 89
* 426 1
= 1350 153
imp 1351 89
all 1352
imp 1353 89
imp 1354 1166
imp 1349 1355
all 1356
all 1357
all 1358
imp 941 1100
all 1360
all 1361
imp 1362 976
imp 1363 89
imp 1364 89
imp 252 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 1065
all 1374
= 1066 5
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
= 174 800
imp 1381 89
all 1382
imp 1383 89
imp 1384 1100
all 1385
all 1386
s 596
* 1388 5
s 1389
= 742 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 117
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
imp 1403 89
imp 1387 1404
imp 1405 89
imp 1406 89
imp 252 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 574
all 1416
= 133 17
imp 1418 89
all 1419
imp 1420 89
imp 1417 1421
imp 1421 1417
imp 1423 89
imp 1422 1424
imp 1425 89
imp 1380 1426
imp 1375 1427
imp 1349 1428
imp 1142 1429
all 1430
all 1431
all 1432
all 1433
all 1434
imp 1064 1065
imp 1153 1436
all 1437
all 1438
all 1439
all 1440
all 1441
= 133 51
imp 1443 89
all 1444
imp 1445 89
= 5 0
imp 1446 1447
imp 1077 1447
imp 1065 89
imp 1064 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
= 237 132
imp 1456 89
all 1457
imp 1458 89
* 132 1
= 1460 5
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1349 1465
imp 1459 1466
imp 1467 89
imp 1455 1468
imp 1469 89
imp 1470 89
imp 1449 1471
imp 1472 89
imp 1473 89
imp 1448 1474
imp 1475 89
all 1436
imp 1476 1477
all 1478
all 1479
all 1480
all 1481
imp 1476 1467
all 1483
all 1484
all 1485
all 1486
imp 1064 574
all 1488
imp 1476 1489
all 1490
all 1491
all 1492
all 1493
= 118 51
imp 1495 89
all 1496
imp 1497 89
imp 1498 1447
= 0 0
imp 1500 1447
= 64 0
imp 1502 89
imp 987 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
= 237 117
imp 1509 89
all 1510
imp 1511 89
imp 1500 89
imp 1170 89
imp 1513 1514
imp 1512 1515
imp 1516 89
imp 1508 1517
imp 1518 89
imp 1519 89
imp 1501 1520
imp 1521 89
imp 1522 89
imp 1499 1523
imp 1524 89
imp 1525 1447
all 1526
all 1527
all 1528
imp 1476 1448
all 1530
all 1531
all 1532
all 1533
+ 589 1
= 1535 51
imp 1536 89
all 1537
imp 1538 89
imp 1539 1033
= 132 0
imp 1541 1033
v n11
* 5 1543
s 1544
+ 1545 1
= 1546 278
imp 1547 89
all 1548
imp 1549 89
+ 283 1544
= 132 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 271 1558
imp 1384 1559
all 1560
all 1561
imp 1562 1404
imp 1563 89
imp 1564 89
imp 252 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
= 988 272
imp 1574 89
imp 1573 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
= 237 589
imp 1581 89
all 1582
imp 1583 89
imp 1541 89
* 589 1
= 1586 117
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1584 1592
imp 1593 89
imp 1580 1594
imp 1595 89
imp 1596 89
imp 1542 1597
imp 1598 89
imp 1599 89
imp 1540 1600
imp 1601 89
imp 1539 1447
imp 1541 1447
imp 941 1559
all 1605
all 1606
imp 1607 976
imp 1608 89
imp 1609 89
imp 252 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 64 272
imp 1619 89
imp 1618 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
= 1586 5
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1585 1630
imp 1584 1631
imp 1632 89
imp 1625 1633
imp 1634 89
imp 1635 89
imp 1604 1636
imp 1637 89
imp 1638 89
imp 1603 1639
imp 1640 89
= 117 5
imp 1641 1642
imp 1602 1643
all 1644
all 1645
all 1646
all 1647
all 1648
all 1649
imp 1641 89
all 1651
imp 1652 89
= 1 17
imp 1653 1654
all 1655
imp 1476 1656
all 1657
all 1658
all 1659
all 1660
imp 865 322
all 1662
all 1663
imp 322 1664
all 1665
imp 1064 322
imp 1153 1667
all 1668
all 1669
all 1670
all 1671
all 1672
= 17 1
imp 1641 1674
imp 1602 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
imp 1539 196
imp 1541 196
imp 760 1559
all 1685
all 1686
imp 1687 854
imp 1688 89
imp 1689 89
imp 252 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
= 1131 272
imp 1699 89
imp 1698 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
= 1586 17
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1585 1710
imp 1584 1711
imp 1712 89
imp 1705 1713
imp 1714 89
imp 1715 89
imp 1684 1716
imp 1717 89
imp 1718 89
imp 1683 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
= 1 5
imp 1724 1725
all 1726
imp 1476 1727
all 1728
all 1729
all 1730
all 1731
imp 1064 89
all 1733
imp 760 1100
all 1735
all 1736
imp 1737 854
imp 1738 89
imp 1739 89
imp 252 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
hyp
spec 912 117 1752
spec 1751 5 1753
+ 596 1
= 1755 51
imp 1756 89
all 1757
imp 1758 89
imp 1759 1447
= 272 0
imp 1761 1447
v n12
* 5 1763
s 1764
+ 1765 1
= 1766 278
imp 1767 89
all 1768
imp 1769 89
+ 283 1764
= 132 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1770 1776
imp 1777 89
imp 271 1778
imp 941 1779
all 1780
all 1781
imp 1782 976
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
= 64 589
imp 1794 89
imp 1793 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 237 596
imp 1801 89
all 1802
imp 1803 89
imp 1761 89
* 596 1
= 1806 5
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1804 1812
imp 1813 89
imp 1800 1814
imp 1815 89
imp 1816 89
imp 1762 1817
imp 1818 89
imp 1819 89
imp 1760 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
= 1 117
imp 1825 1826
all 1827
imp 1759 196
imp 1761 196
imp 760 1779
all 1831
all 1832
imp 1833 854
imp 1834 89
imp 1835 89
imp 252 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
= 1131 589
imp 1845 89
imp 1844 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
= 1806 17
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1805 1856
imp 1804 1857
imp 1858 89
imp 1851 1859
imp 1860 89
imp 1861 89
imp 1830 1862
imp 1863 89
imp 1864 89
imp 1829 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 1654
all 1871
imp 1872 89
imp 1828 1873
imp 1874 89
imp 1573 1620
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 1633
imp 1881 89
imp 1882 89
imp 1542 1883
imp 1884 89
imp 1885 89
imp 1540 1886
imp 1887 89
+ 767 1
= 1889 51
imp 1890 89
all 1891
imp 1892 89
imp 1893 1447
= 589 0
imp 1895 1447
v n13
* 5 1897
s 1898
+ 1899 1
= 1900 278
imp 1901 89
all 1902
imp 1903 89
+ 283 1898
= 132 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 271 1912
imp 941 1913
all 1914
all 1915
imp 1916 976
imp 1917 89
imp 1918 89
imp 252 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
= 64 596
imp 1928 89
imp 1927 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
= 237 767
imp 1935 89
all 1936
imp 1937 89
imp 1895 89
* 767 1
= 1940 5
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1938 1946
imp 1947 89
imp 1934 1948
imp 1949 89
imp 1950 89
imp 1896 1951
imp 1952 89
imp 1953 89
imp 1894 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
= 1 132
imp 1959 1960
all 1961
imp 1888 1962
+ 800 1
= 1964 51
imp 1965 89
all 1966
imp 1967 89
imp 1968 1447
= 596 0
imp 1970 1447
v n14
* 5 1972
s 1973
+ 1974 1
= 1975 278
imp 1976 89
all 1977
imp 1978 89
+ 283 1973
= 132 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
imp 271 1987
imp 941 1988
all 1989
all 1990
imp 1991 976
imp 1992 89
imp 1993 89
imp 252 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 64 767
imp 2003 89
imp 2002 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
= 237 800
imp 2010 89
all 2011
imp 2012 89
imp 1970 89
* 800 1
= 2015 5
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2013 2021
imp 2022 89
imp 2009 2023
imp 2024 89
imp 2025 89
imp 1971 2026
imp 2027 89
imp 2028 89
imp 1969 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 1654
all 2035
imp 1822 2036
all 2037
imp 1927 1450
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 1349 1945
imp 1938 2044
imp 2045 89
imp 2043 2046
imp 2047 89
imp 2048 89
imp 1449 2049
imp 2050 89
imp 2051 89
imp 1894 2052
imp 2053 89
+ 1084 1
= 2055 51
imp 2056 89
all 2057
imp 2058 89
imp 2059 1447
v n15
* 5 2061
s 2062
+ 2063 1
= 2064 278
imp 2065 89
all 2066
imp 2067 89
+ 283 2062
= 132 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2068 2074
imp 2075 89
imp 271 2076
imp 941 2077
all 2078
all 2079
imp 2080 976
imp 2081 89
imp 2082 89
imp 252 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 1620
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 237 1084
imp 2097 89
all 2098
imp 2099 89
* 1084 1
= 2101 5
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 1585 2106
imp 2100 2107
imp 2108 89
imp 2096 2109
imp 2110 89
imp 2111 89
imp 1604 2112
imp 2113 89
imp 2114 89
imp 2060 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 1654
all 2121
imp 2054 2122
all 2123
all 2124
spec 1660 132 1752
spec 2125 117 2126
spec 2038 17 2127
spec 1963 5 2128
mp 1153 2129 1752
mp 1828 1752 2130
imp 1893 196
imp 1895 196
imp 760 1913
all 2134
all 2135
imp 2136 854
imp 2137 89
imp 2138 89
imp 252 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
= 1131 596
imp 2148 89
imp 2147 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
= 1940 17
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 1939 2159
imp 1938 2160
imp 2161 89
imp 2154 2162
imp 2163 89
imp 2164 89
imp 2133 2165
imp 2166 89
imp 2167 89
imp 2132 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 1725
all 2174
imp 1888 2175
imp 1968 196
imp 1970 196
imp 760 1988
all 2179
all 2180
imp 2181 854
imp 2182 89
imp 2183 89
imp 252 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
= 1131 767
imp 2193 89
imp 2192 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
= 2015 17
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2014 2204
imp 2013 2205
imp 2206 89
imp 2199 2207
imp 2208 89
imp 2209 89
imp 2178 2210
imp 2211 89
imp 2212 89
imp 2177 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 1725
all 2219
imp 1822 2220
all 2221
imp 2059 196
imp 760 2077
all 2224
all 2225
imp 2226 854
imp 2227 89
imp 2228 89
imp 252 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 1700
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
= 2101 17
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 1585 2247
imp 2100 2248
imp 2249 89
imp 2242 2250
imp 2251 89
imp 2252 89
imp 1684 2253
imp 2254 89
imp 2255 89
imp 2223 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 1725
all 2262
imp 2054 2263
all 2264
all 2265
spec 1731 132 1752
spec 2266 117 2267
spec 2222 17 2268
spec 2176 5 2269
mp 1153 2270 1752
mp 1872 2131 2271
intro 2272
intro 2273
imp 1591 1602
imp 1132 2275
imp 1130 2276
imp 1585 2277
imp 1759 1541
imp 1761 1541
= 174 1084
imp 2281 89
all 2282
imp 2283 89
imp 2284 1779
all 2285
all 2286
s 767
* 2288 5
s 2289
= 742 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 117
= 17 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
imp 2303 89
imp 2287 2304
imp 2305 89
imp 2306 89
imp 252 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 1846
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 1859
imp 2321 89
imp 2322 89
imp 2280 2323
imp 2324 89
imp 2325 89
imp 2279 2326
imp 2327 89
imp 1856 2328
imp 1619 2329
imp 1573 2330
imp 1805 2331
all 2332
imp 1893 1077
imp 1895 1077
imp 1083 1913
all 2336
all 2337
imp 2338 1119
imp 2339 89
imp 2340 89
imp 252 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 2149
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 2162
imp 2355 89
imp 2356 89
imp 2335 2357
imp 2358 89
imp 2359 89
imp 2334 2360
imp 2361 89
imp 2159 2362
imp 1794 2363
imp 1793 2364
imp 1939 2365
all 2366
all 2367
imp 1968 1077
imp 1083 1988
all 2370
all 2371
imp 2372 1119
imp 2373 89
imp 2374 89
imp 252 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 1133
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 1034 2204
imp 2013 2389
imp 2390 89
imp 2388 2391
imp 2392 89
imp 2393 89
imp 1079 2394
imp 2395 89
imp 2396 89
imp 2369 2397
imp 2398 89
imp 2204 2399
imp 1065 2400
imp 1927 2401
imp 1034 2402
all 2403
all 2404
all 2405
spec 1161 132 1752
spec 2406 117 2407
spec 2368 17 2408
spec 2333 5 2409
spec 2278 1 2410
mp 1034 2411 1752
mp 1064 2412 1752
imp 1130 1132
spec 2414 1 1752
mp 1064 2415 1752
mp 1065 2413 2416
mp 1071 2417 1752
mp 1153 2274 2418
mp 1875 1752 2419
intro 2420
gen 2421
mp 1734 1754 2422
intro 2423
dne 2424
intro 2425
intro 2426
intro 2427
gen 2428
gen 2429
gen 2430
gen 2431
intro 2432
= 5 17
= 988 589
imp 2435 89
imp 1793 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
= 1806 117
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 1805 2446
imp 1804 2447
imp 2448 89
imp 2441 2449
imp 2450 89
imp 2451 89
imp 1762 2452
imp 2453 89
imp 2454 89
imp 1760 2455
imp 2456 89
imp 2315 1795
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 1814
imp 2463 89
imp 2464 89
imp 2280 2465
imp 2466 89
imp 2467 89
imp 2279 2468
imp 2469 89
imp 2470 1674
imp 2457 2471
* 1 132
= 2473 596
imp 2474 89
imp 2349 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
= 1940 132
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 1939 2485
imp 1938 2486
imp 2487 89
imp 2480 2488
imp 2489 89
imp 2490 89
imp 2335 2491
imp 2492 89
imp 2493 89
imp 2334 2494
imp 2495 89
= 117 1
imp 1956 2497
imp 2496 2498
all 2499
imp 1968 1033
imp 1970 1033
imp 1384 1988
all 2503
all 2504
imp 2505 1404
imp 2506 89
imp 2507 89
imp 252 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
= 988 767
imp 2517 89
imp 2516 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
= 2015 117
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2014 2528
imp 2013 2529
imp 2530 89
imp 2523 2531
imp 2532 89
imp 2533 89
imp 2502 2534
imp 2535 89
imp 2536 89
imp 2501 2537
imp 2538 89
imp 2031 1674
imp 2539 2540
all 2541
all 2542
imp 2059 1033
= 767 0
imp 2545 1033
imp 1384 2077
all 2547
all 2548
imp 2549 1404
imp 2550 89
imp 2551 89
imp 252 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
= 988 800
imp 2561 89
imp 2560 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2545 89
= 2101 117
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2568 2573
imp 2100 2574
imp 2575 89
imp 2567 2576
imp 2577 89
imp 2578 89
imp 2546 2579
imp 2580 89
imp 2581 89
imp 2544 2582
imp 2583 89
imp 2545 1447
= 64 800
imp 2586 89
imp 2091 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2568 2106
imp 2100 2593
imp 2594 89
imp 2592 2595
imp 2596 89
imp 2597 89
imp 2585 2598
imp 2599 89
imp 2600 89
imp 2060 2601
imp 2602 89
imp 2603 1674
imp 2584 2604
all 2605
all 2606
all 2607
+ 1543 1
= 2609 51
imp 2610 89
all 2611
imp 2612 89
imp 2613 1033
v n16
* 5 2615
s 2616
+ 2617 1
= 2618 278
imp 2619 89
all 2620
imp 2621 89
+ 283 2616
= 132 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2622 2628
imp 2629 89
imp 271 2630
imp 1384 2631
all 2632
all 2633
imp 2634 1404
imp 2635 89
imp 2636 89
imp 252 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 1575
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
= 237 1543
imp 2651 89
all 2652
imp 2653 89
* 1543 1
= 2655 117
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 1585 2660
imp 2654 2661
imp 2662 89
imp 2650 2663
imp 2664 89
imp 2665 89
imp 1542 2666
imp 2667 89
imp 2668 89
imp 2614 2669
imp 2670 89
imp 2613 1447
imp 941 2631
all 2673
all 2674
imp 2675 976
imp 2676 89
imp 2677 89
imp 252 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 1620
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 2655 5
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 1585 2696
imp 2654 2697
imp 2698 89
imp 2691 2699
imp 2700 89
imp 2701 89
imp 1604 2702
imp 2703 89
imp 2704 89
imp 2672 2705
imp 2706 89
imp 2707 1674
imp 2671 2708
all 2709
all 2710
all 2711
all 2712
spec 1681 272 1752
spec 2713 132 2714
spec 2608 1 2715
spec 2543 5 2716
spec 2500 117 2717
spec 2472 17 2718
mp 1721 2719 1752
mp 1602 2720 1752
mp 2434 1752 2721
intro 2722
gen 2723
mp 1723 1752 2724
intro 2725
dne 2726
intro 2727
gen 2728
intro 2729
gen 2730
gen 2731
gen 2732
gen 2733
mp 1732 2433 2734
intro 2735
imp 1573 89
all 2737
imp 1844 89
all 2739
imp 2740 89
spec 912 272 1752
spec 2741 117 2742
spec 203 1 1752
= 0 1
imp 2745 89
imp 322 2746
spec 194 0 1752
spec 2747 1 2748
= 2473 589
imp 2750 89
imp 2315 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
= 1806 132
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 1805 2761
imp 1804 2762
imp 2763 89
imp 2756 2764
imp 2765 89
imp 2766 89
imp 2280 2767
imp 2768 89
imp 2769 89
imp 2279 2770
imp 2771 89
imp 1893 1761
imp 1895 1761
= 174 1543
imp 2775 89
all 2776
imp 2777 89
imp 2778 1913
all 2779
all 2780
s 800
* 2782 5
s 2783
= 742 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 117
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2797 89
imp 2781 2798
imp 2799 89
imp 2800 89
imp 252 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
* 1 272
= 2810 596
imp 2811 89
imp 2809 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
= 1940 272
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 1939 2822
imp 1938 2823
imp 2824 89
imp 2817 2825
imp 2826 89
imp 2827 89
imp 2774 2828
imp 2829 89
imp 2830 89
imp 2773 2831
imp 2832 89
imp 2315 322
imp 2833 2834
imp 1968 1895
imp 1970 1895
= 174 1763
imp 2838 89
all 2839
imp 2840 89
imp 2841 1988
all 2842
all 2843
s 1084
* 2845 5
s 2846
= 742 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 117
= 17 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
imp 2860 89
imp 2844 2861
imp 2862 89
imp 2863 89
imp 252 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 2194
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 2207
imp 2878 89
imp 2879 89
imp 2837 2880
imp 2881 89
imp 2882 89
imp 2836 2883
imp 2884 89
imp 2809 322
imp 2885 2886
all 2887
imp 2059 1077
imp 2545 1077
imp 1083 2077
all 2891
all 2892
imp 2893 1119
imp 2894 89
imp 2895 89
imp 252 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
= 1131 800
imp 2905 89
imp 2904 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2568 2247
imp 2100 2912
imp 2913 89
imp 2911 2914
imp 2915 89
imp 2916 89
imp 2890 2917
imp 2918 89
imp 2919 89
imp 2889 2920
imp 2921 89
imp 2002 322
imp 2922 2923
all 2924
all 2925
imp 2613 1077
imp 1083 2631
all 2928
all 2929
imp 2930 1119
imp 2931 89
imp 2932 89
imp 252 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 1133
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
= 2655 17
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 1034 2951
imp 2654 2952
imp 2953 89
imp 2946 2954
imp 2955 89
imp 2956 89
imp 1079 2957
imp 2958 89
imp 2959 89
imp 2927 2960
imp 2961 89
imp 2091 322
imp 2962 2963
all 2964
all 2965
all 2966
spec 1672 589 1752
spec 2967 272 2968
spec 2926 132 2969
spec 2888 117 2970
spec 2835 1 2971
mp 2772 2972 1752
mp 1573 2973 1752
mp 322 2749 2974
refl 1
law 2976
subst 1725 1 0 1752 2977
mp 2745 2975 2978
intro 2979
mp 197 2744 2980
= 132 17
* 132 198
= 2983 225
* 272 198
* 117 198
= 2985 2986
= 272 117
imp 2987 2988
* 589 198
= 2990 226
= 589 5
imp 2991 2992
all 2993
spec 234 132 1752
spec 2994 17 2995
spec 2989 1 2996
= 1066 331
* 272 17
= 2999 1
* 5 132
* 17 272
= 3002 1
= 596 1
* 5 17
= 1 426
= 331 988
spec 66 17 1752
spec 3007 5 3008
refl 69
law 3010
subst 3006 69 3005 3009 3011
* 17 117
= 1 3013
imp 1083 1779
all 3015
all 3016
imp 3017 1329
imp 3018 89
imp 3019 89
imp 252 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 1893 1033
imp 1895 1033
imp 1384 1913
all 3031
all 3032
imp 3033 1404
imp 3034 89
imp 3035 89
imp 252 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
= 988 596
imp 3045 89
imp 3044 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 1940 117
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 1939 3056
imp 1938 3057
imp 3058 89
imp 3051 3059
imp 3060 89
imp 3061 89
imp 3030 3062
imp 3063 89
imp 3064 89
imp 3029 3065
imp 3066 89
imp 1968 1541
imp 1970 1541
imp 2284 1988
all 3070
all 3071
imp 3072 2304
imp 3073 89
imp 3074 89
imp 252 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
= 2473 767
imp 3084 89
imp 3083 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
= 2015 132
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 2014 3095
imp 2013 3096
imp 3097 89
imp 3090 3098
imp 3099 89
imp 3100 89
imp 3069 3101
imp 3102 89
imp 3103 89
imp 3068 3104
imp 3105 89
imp 3044 3045
imp 3106 3107
imp 2059 1761
imp 2545 1761
imp 2778 2077
all 3111
all 3112
imp 3113 2798
imp 3114 89
imp 3115 89
imp 252 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 2906
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 2914
imp 3130 89
imp 3131 89
imp 3110 3132
imp 3133 89
imp 3134 89
imp 3109 3135
imp 3136 89
imp 3083 2003
imp 3137 3138
all 3139
= 800 0
imp 3141 1077
= 1131 1084
imp 3143 89
imp 2941 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3141 89
imp 3150 2951
imp 2654 3151
imp 3152 89
imp 3149 3153
imp 3154 89
imp 3155 89
imp 3142 3156
imp 3157 89
imp 3158 89
imp 2927 3159
imp 3160 89
imp 2091 2586
imp 3161 3162
all 3163
all 3164
+ 1763 1
= 3166 51
imp 3167 89
all 3168
imp 3169 89
imp 3170 1077
v n17
* 5 3172
s 3173
+ 3174 1
= 3175 278
imp 3176 89
all 3177
imp 3178 89
+ 283 3173
= 132 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 271 3187
imp 1083 3188
all 3189
all 3190
imp 3191 1119
imp 3192 89
imp 3193 89
imp 252 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 1133
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
= 237 1763
imp 3208 89
all 3209
imp 3210 89
* 1763 1
= 3212 17
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 1034 3217
imp 3211 3218
imp 3219 89
imp 3207 3220
imp 3221 89
imp 3222 89
imp 1079 3223
imp 3224 89
imp 3225 89
imp 3171 3226
imp 3227 89
imp 2686 1065
imp 3228 3229
all 3230
all 3231
all 3232
spec 1441 596 1752
spec 3233 589 3234
spec 3165 117 3235
spec 3140 17 3236
spec 3108 5 3237
mp 3067 3238 1752
imp 588 1913
all 3240
all 3241
+ 640 1
* 376 5
s 3244
= 3243 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 272
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 3242 3259
imp 3260 89
imp 3261 89
imp 252 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
* 1 589
= 3271 767
imp 3272 89
imp 2872 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
= 2015 589
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 2014 3283
imp 2013 3284
imp 3285 89
imp 3278 3286
imp 3287 89
imp 3288 89
imp 2837 3289
imp 3290 89
imp 3291 89
imp 2836 3292
imp 3293 89
imp 3083 2004
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 2023
imp 3300 89
imp 3301 89
imp 3069 3302
imp 3303 89
imp 3304 89
imp 3068 3305
imp 3306 89
= 589 132
imp 3307 3308
imp 3294 3309
imp 2059 1970
imp 2545 1970
= 174 1897
imp 3313 89
all 3314
imp 3315 89
imp 3316 2077
all 3317
all 3318
s 1543
* 3320 5
s 3321
= 742 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 117
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 89
imp 3319 3336
imp 3337 89
imp 3338 89
imp 252 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
* 1 596
= 3348 800
imp 3349 89
imp 3347 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
= 2101 596
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 2568 3360
imp 2100 3361
imp 3362 89
imp 3355 3363
imp 3364 89
imp 3365 89
imp 3312 3366
imp 3367 89
imp 3368 89
imp 3311 3369
imp 3370 89
= 596 5
imp 2603 3372
imp 3371 3373
all 3374
imp 2613 2545
imp 3141 2545
= 174 1972
imp 3378 89
all 3379
imp 3380 89
imp 3381 2631
all 3382
all 3383
s 1763
* 3385 5
s 3386
= 742 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 117
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
imp 3384 3401
imp 3402 89
imp 3403 89
imp 252 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
= 988 1084
imp 3413 89
imp 3412 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3150 2660
imp 2654 3420
imp 3421 89
imp 3419 3422
imp 3423 89
imp 3424 89
imp 3377 3425
imp 3426 89
imp 3427 89
imp 3376 3428
imp 3429 89
imp 3141 1447
= 64 1084
imp 3432 89
imp 2686 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3150 2696
imp 2654 3439
imp 3440 89
imp 3438 3441
imp 3442 89
imp 3443 89
imp 3431 3444
imp 3445 89
imp 3446 89
imp 2672 3447
imp 3448 89
= 767 5
imp 3449 3450
imp 3430 3451
all 3452
all 3453
imp 3170 1033
= 1084 0
imp 3456 1033
imp 1384 3188
all 3458
all 3459
imp 3460 1404
imp 3461 89
imp 3462 89
imp 252 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
= 988 1543
imp 3472 89
imp 3471 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3456 89
= 3212 117
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3479 3484
imp 3211 3485
imp 3486 89
imp 3478 3487
imp 3488 89
imp 3489 89
imp 3457 3490
imp 3491 89
imp 3492 89
imp 3455 3493
imp 3494 89
imp 3170 1447
imp 3456 1447
imp 941 3188
all 3498
all 3499
imp 3500 976
imp 3501 89
imp 3502 89
imp 252 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 64 1543
imp 3512 89
imp 3511 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
= 3212 5
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3479 3523
imp 3211 3524
imp 3525 89
imp 3518 3526
imp 3527 89
imp 3528 89
imp 3497 3529
imp 3530 89
imp 3531 89
imp 3496 3532
imp 3533 89
imp 3534 1642
imp 3495 3535
all 3536
all 3537
all 3538
+ 1897 1
= 3540 51
imp 3541 89
all 3542
imp 3543 89
imp 3544 1033
v n18
* 5 3546
s 3547
+ 3548 1
= 3549 278
imp 3550 89
all 3551
imp 3552 89
+ 283 3547
= 132 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 271 3561
imp 1384 3562
all 3563
all 3564
imp 3565 1404
imp 3566 89
imp 3567 89
imp 252 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 1575
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
= 237 1897
imp 3582 89
all 3583
imp 3584 89
* 1897 1
= 3586 117
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 1585 3591
imp 3585 3592
imp 3593 89
imp 3581 3594
imp 3595 89
imp 3596 89
imp 1542 3597
imp 3598 89
imp 3599 89
imp 3545 3600
imp 3601 89
imp 3544 1447
imp 941 3562
all 3604
all 3605
imp 3606 976
imp 3607 89
imp 3608 89
imp 252 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 1620
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
= 3586 5
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 1585 3627
imp 3585 3628
imp 3629 89
imp 3622 3630
imp 3631 89
imp 3632 89
imp 1604 3633
imp 3634 89
imp 3635 89
imp 3603 3636
imp 3637 89
imp 3638 1642
imp 3602 3639
all 3640
all 3641
all 3642
all 3643
spec 1649 596 1752
spec 3644 589 3645
spec 3539 272 3646
spec 3454 132 3647
spec 3375 117 3648
spec 3310 17 3649
mp 2833 3650 1752
mp 3067 3651 1752
subst 3270 272 117 3652 1752
mp 3028 3239 3653
refl 3005
law 3655
subst 3014 3005 589 3654 3656
subst 3004 3005 69 3012 3657
= 639 2290
imp 3659 89
all 3660
imp 3661 89
+ 2295 132
= 17 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3662 3668
imp 3669 89
imp 3670 89
imp 2287 3671
imp 3672 89
imp 3673 89
imp 252 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 2809 2811
imp 3294 3683
imp 3347 2906
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 2914
imp 3690 89
imp 3691 89
imp 3312 3692
imp 3693 89
imp 3694 89
imp 3311 3695
imp 3696 89
imp 2872 2003
imp 3697 3698
all 3699
spec 3165 272 3235
spec 3700 132 3701
spec 3684 5 3702
mp 2833 3703 1752
mp 3682 3704 1752
subst 3003 589 69 3658 3705
= 1066 2810
spec 66 132 1752
spec 3707 5 3708
subst 3000 3001 69 3706 3709
subst 2998 5 198 1752 3710
mp 2984 2997 3711
mp 2982 1752 3712
intro 3713
gen 3714
mp 201 2981 3715
intro 3716
dne 3717
mp 1642 1752 3718
intro 3719
gen 3720
mp 2738 2743 3721
intro 3722
dne 3723
intro 3724
intro 3725
gen 3726
gen 3727
gen 3728
gen 3729
gen 3730
gen 3731
mp 1682 2736 3732
intro 3733
imp 1130 322
imp 1698 322
all 3736
= 309 272
imp 3738 89
all 3739
imp 3740 89
spec 1665 132 1752
= 0 132
imp 3743 89
= 2 272
imp 3745 89
all 3746
imp 3747 89
imp 2746 322
imp 102 3749
spec 215 0 1752
spec 3750 132 3751
spec 102 132 1752
mp 3748 3752 3753
refl 0
law 3755
subst 196 0 132 1752 3756
mp 1541 1752 3757
intro 3758
mp 3744 3754 3759
mp 3741 3742 3760
spec 3737 17 3761
spec 3735 1 3762
mp 1064 3763 1752
mp 322 1752 3764
intro 3765
imp 256 1050
all 3767
all 3768
imp 3769 1207
imp 3770 89
imp 3771 89
imp 252 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 256 1100
all 3781
all 3782
imp 3783 1207
imp 3784 89
imp 3785 89
imp 252 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 1219
spec 1221 132 1752
spec 3795 1 3796
imp 588 1100
all 3798
all 3799
= 639 3245
imp 3801 89
all 3802
imp 3803 89
+ 3250 132
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 3800 3813
imp 3814 89
imp 3815 89
imp 252 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 1888 1540
imp 1822 1760
all 3826
imp 2054 1894
all 3828
all 3829
spec 1533 132 1752
spec 3830 117 3831
spec 3827 17 3832
spec 3825 5 3833
mp 1153 3834 1752
= 8 51
imp 3836 89
all 3837
imp 3838 89
= 1 272
refl 132
law 3841
subst 3840 132 0 1752 3842
spec 102 51 1752
subst 3839 0 132 3843 3844
mp 1076 3835 3845
subst 3824 17 0 3846 1752
mp 3780 3797 3847
subst 1725 1 51 3848 2977
spec 313 0 1752
subst 322 51 1 3849 3850
mp 322 1752 3851
intro 3852
mp 1585 3766 3853
intro 3854
dne 3855
intro 3856
intro 3857
gen 3858
gen 3859
gen 3860
gen 3861
gen 3862
mp 1673 3734 3863
intro 3864
imp 937 322
all 3866
imp 1663 3867
all 3868
imp 1218 322
all 3870
ind 1663
imp 256 850
all 3873
all 3874
imp 3875 1207
imp 3876 89
imp 3877 89
imp 252 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 1219
spec 1221 5 1752
spec 3887 1 3888
mp 1218 3889 1752
subst 1725 1 51 3890 2977
spec 97 51 1752
subst 322 51 1 3891 3892
intro 3893
gen 3894
mp 3871 3872 3895
= 174 1388
imp 3897 89
all 3898
imp 3899 89
imp 3900 957
all 3901
all 3902
s 640
* 3904 5
s 3905
= 742 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 117
= 17 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
imp 3919 89
imp 3903 3920
imp 3921 89
imp 3922 89
imp 252 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 1316 1119
imp 3932 89
imp 3933 89
imp 252 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
= 5 2473
imp 3943 89
imp 3942 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3931 3949
imp 870 1050
all 3951
all 3952
imp 3953 926
imp 3954 89
imp 3955 89
imp 252 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
= 5 2810
imp 3965 89
imp 1373 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3964 3971
all 3972
spec 998 17 1752
spec 3973 5 3974
spec 3950 1 3975
mp 937 3976 1752
mp 989 1752 1752
intro 3978
intro 3979
mp 991 1752 3980
intro 3981
dne 3982
refl 5
law 3984
subst 1654 5 988 3983 3985
spec 329 1 1752
spec 328 117 3987
imp 3942 322
spec 3989 1 1752
mp 987 1752 1752
intro 3991
intro 3992
mp 991 1752 3993
intro 3994
dne 3995
mp 987 3990 3996
mp 322 3988 3997
mp 437 3998 1752
subst 322 988 5 3986 3999
mp 318 1752 4000
intro 4001
gen 4002
mp 994 3977 4003
intro 4004
dne 4005
intro 4006
gen 4007
intro 4008
gen 4009
mp 3869 3896 4010
intro 4011
gen 4012
mp 1666 3865 4013
intro 4014
= 5 117
imp 1759 1077
imp 1761 1077
imp 3017 1119
imp 4019 89
imp 4020 89
imp 252 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 1846
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 1859
imp 4035 89
imp 4036 89
imp 4018 4037
imp 4038 89
imp 4039 89
imp 4017 4040
imp 4041 89
= 17 132
imp 2470 4043
imp 4042 4044
imp 1956 1642
imp 3067 4046
all 4047
imp 3083 2518
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 2531
imp 4054 89
imp 4055 89
imp 3069 4056
imp 4057 89
imp 4058 89
imp 3068 4059
imp 4060 89
= 132 5
imp 2031 4062
imp 4061 4063
all 4064
all 4065
imp 2603 1642
imp 2584 4067
all 4068
all 4069
all 4070
imp 2707 1642
imp 2671 4072
all 4073
all 4074
all 4075
all 4076
spec 1649 272 1752
spec 4077 132 4078
spec 4071 5 4079
spec 4066 1 4080
spec 4048 117 4081
spec 4045 17 4082
mp 1641 4083 1752
mp 1602 4084 1752
mp 4016 1752 4085
intro 4086
gen 4087
mp 1652 1752 4088
intro 4089
dne 4090
intro 4091
gen 4092
intro 4093
gen 4094
gen 4095
gen 4096
gen 4097
mp 1661 4015 4098
intro 4099
imp 1539 89
= 25 132
imp 4102 89
all 4103
imp 4104 89
= 1072 5
imp 4106 89
all 4107
imp 4108 89
= 8 272
imp 4110 89
all 4111
imp 4112 89
= 132 1
imp 4113 4114
imp 4109 4115
spec 219 117 1752
spec 4116 5 4117
= 59 589
imp 4119 89
all 4120
imp 4121 89
imp 1573 4122
all 4123
imp 4124 1421
imp 1421 4124
imp 4126 89
imp 4125 4127
imp 1618 1619
all 4129
imp 4029 1794
all 4131
= 59 596
imp 4133 89
all 4134
imp 4135 89
imp 2315 4136
all 4137
= 1072 117
imp 4139 89
all 4140
imp 4141 89
imp 4138 4142
imp 4142 4138
imp 4144 89
imp 4143 4145
imp 4146 89
imp 1811 4147
imp 4132 4148
imp 1805 4149
imp 1804 4150
imp 1927 1928
all 4152
= 59 767
imp 4154 89
all 4155
imp 4156 89
imp 2809 4157
all 4158
= 1535 17
imp 4160 89
all 4161
imp 4162 89
imp 4159 4163
imp 4163 4159
imp 4165 89
imp 4164 4166
imp 4167 89
imp 1945 4168
imp 4153 4169
imp 1939 4170
imp 1938 4171
all 4172
imp 2002 1065
all 4174
imp 2872 574
all 4176
= 1755 17
imp 4178 89
all 4179
imp 4180 89
imp 4177 4181
imp 4181 4177
imp 4183 89
imp 4182 4184
imp 4185 89
imp 2020 4186
imp 4175 4187
imp 1349 4188
imp 2013 4189
all 4190
all 4191
imp 2091 1065
all 4193
imp 2560 574
all 4195
imp 4196 1421
imp 1421 4196
imp 4198 89
imp 4197 4199
imp 4200 89
imp 2106 4201
imp 4194 4202
imp 1349 4203
imp 2100 4204
all 4205
all 4206
all 4207
spec 1434 272 1752
spec 4208 117 4209
spec 4192 132 4210
spec 4173 5 4211
spec 4151 1 4212
= 1755 5
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
= 7 596
imp 4219 89
all 4220
imp 4221 89
imp 4218 4222
spec 636 272 1752
spec 4223 51 4224
mp 4101 4225 1752
mp 1584 4213 4226
mp 1585 4227 1752
imp 4029 1795
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 1814
imp 4234 89
imp 4235 89
imp 4018 4236
imp 4237 89
imp 4238 89
imp 4017 4239
imp 4240 89
imp 4241 4132
imp 1956 4153
all 4243
imp 2002 1450
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 1349 2020
imp 2013 4250
imp 4251 89
imp 4249 4252
imp 4253 89
imp 4254 89
imp 1449 4255
imp 4256 89
imp 4257 89
imp 1969 4258
imp 4259 89
imp 4260 4175
all 4261
all 4262
spec 1481 272 1752
spec 4263 132 4264
spec 4244 5 4265
spec 4242 1 4266
mp 1641 4267 1752
mp 4130 4228 4268
imp 4241 1813
imp 1956 1947
all 4271
imp 4260 4251
all 4273
all 4274
spec 1486 272 1752
spec 4275 132 4276
spec 4272 5 4277
spec 4270 1 4278
mp 1641 4279 1752
mp 1584 4280 4226
mp 1585 4281 1752
mp 1630 4269 4282
mp 4125 1752 1752
intro 4284
intro 4285
mp 4128 4283 4286
intro 4287
dne 4288
imp 2470 4138
imp 1927 4157
all 4291
imp 1956 4292
all 4293
imp 2002 574
all 4295
imp 4260 4296
all 4297
all 4298
spec 1493 272 1752
spec 4299 132 4300
spec 4294 117 4301
spec 4290 17 4302
mp 1602 4303 1752
mp 4124 4289 4304
mp 1421 4118 4305
imp 1618 4122
all 4307
imp 4308 4105
imp 4105 4308
imp 4310 89
imp 4309 4311
imp 1573 1574
all 4313
imp 2315 1794
all 4315
imp 4029 4136
all 4317
= 118 272
imp 4319 89
all 4320
imp 4321 89
imp 4318 4322
imp 4322 4318
imp 4324 89
imp 4323 4325
imp 4326 89
imp 1811 4327
imp 4316 4328
imp 1805 4329
imp 1804 4330
imp 3044 4157
all 4332
imp 4333 1421
imp 1421 4333
imp 4335 89
imp 4334 4336
imp 4337 89
imp 1945 4338
imp 4153 4339
imp 1939 4340
imp 1938 4341
all 4342
imp 3083 574
all 4344
= 1072 17
imp 4346 89
all 4347
imp 4348 89
imp 4345 4349
imp 4349 4345
imp 4351 89
imp 4350 4352
imp 4353 89
imp 2020 4354
imp 4175 4355
imp 1349 4356
imp 2013 4357
all 4358
all 4359
spec 4208 5 4209
spec 4360 132 4361
spec 4343 117 4362
spec 4331 17 4363
mp 1584 4364 4226
mp 1585 4365 1752
imp 2470 4316
spec 4244 117 4265
spec 4367 17 4368
mp 1602 4369 1752
mp 4314 4366 4370
imp 2470 1813
spec 4272 117 4277
spec 4372 17 4373
mp 1602 4374 1752
mp 1584 4375 4226
mp 1585 4376 1752
mp 1591 4371 4377
mp 4309 1752 1752
intro 4379
intro 4380
mp 4312 4378 4381
intro 4382
dne 4383
imp 4241 4318
spec 4294 5 4301
spec 4385 1 4386
mp 1641 4387 1752
mp 4308 4384 4388
mp 4105 4306 4389
mp 1642 1752 4390
intro 4391
imp 1618 1503
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 1513 1630
imp 1584 4398
imp 4399 89
imp 4397 4400
imp 4401 89
imp 4402 89
imp 1501 4403
imp 4404 89
imp 4405 89
imp 1603 4406
imp 4407 89
imp 1500 1077
imp 4029 1503
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 1513 1811
imp 1804 4415
imp 4416 89
imp 4414 4417
imp 4418 89
imp 4419 89
imp 4409 4420
imp 4421 89
imp 4422 89
imp 4017 4423
imp 4424 89
imp 4425 1077
imp 1927 1503
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 1513 1945
imp 1938 4432
imp 4433 89
imp 4431 4434
imp 4435 89
imp 4436 89
imp 1501 4437
imp 4438 89
imp 4439 89
imp 1894 4440
imp 4441 89
imp 4442 1447
all 4443
spec 1528 272 1752
spec 4444 5 4445
spec 4426 1 4446
imp 196 1077
= 1131 5
imp 4449 89
imp 4029 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 197 1856
imp 1804 4456
imp 4457 89
imp 4455 4458
imp 4459 89
imp 4460 89
imp 4448 4461
imp 4462 89
imp 4463 89
imp 4017 4464
imp 4465 89
subst 4466 132 0 1752 1752
mp 4408 4447 4467
subst 1654 5 0 4468 3985
imp 1500 1033
= 988 0
imp 4471 89
imp 1573 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 1513 1591
imp 1584 4478
imp 4479 89
imp 4477 4480
imp 4481 89
imp 4482 89
imp 4470 4483
imp 4484 89
imp 4485 89
imp 1540 4486
imp 4487 89
imp 1500 1541
imp 2315 1503
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 4417
imp 4495 89
imp 4496 89
imp 4489 4497
imp 4498 89
imp 4499 89
imp 2279 4500
imp 4501 89
imp 4502 1541
spec 4444 117 4445
spec 4503 17 4504
imp 196 1541
= 2473 5
imp 4507 89
imp 2315 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 197 2761
imp 1804 4514
imp 4515 89
imp 4513 4516
imp 4517 89
imp 4518 89
imp 4506 4519
imp 4520 89
imp 4521 89
imp 2279 4522
imp 4523 89
subst 4524 132 0 1752 1752
mp 4488 4505 4525
subst 4114 0 5 4469 4526
mp 1642 1752 4527
intro 4528
mp 1585 4392 4529
intro 4530
dne 4531
mp 1642 1752 4532
intro 4533
imp 4241 4017
imp 1956 1894
all 4536
imp 4260 1969
all 4538
all 4539
spec 1533 272 1752
spec 4540 132 4541
spec 4537 5 4542
spec 4535 1 4543
mp 1641 4544 1752
mp 1539 4545 1752
subst 1654 5 0 4546 3985
imp 2470 2279
spec 4537 117 4542
spec 4548 17 4549
mp 1602 4550 1752
mp 1539 4551 1752
subst 4114 0 5 4547 4552
mp 1642 1752 4553
intro 4554
mp 4101 4534 4555
intro 4556
dne 4557
intro 4558
intro 4559
gen 4560
gen 4561
gen 4562
gen 4563
gen 4564
gen 4565
mp 1650 4100 4566
intro 4567
mp 1446 1752 1752
intro 4569
mp 1467 1752 1752
intro 4571
intro 4572
mp 1469 1752 4573
intro 4574
dne 4575
mp 1467 4570 4576
intro 4577
mp 1455 1752 1752
intro 4579
intro 4580
mp 1469 1752 4581
intro 4582
dne 4583
mp 1455 4578 4584
intro 4585
mp 1470 1752 1752
intro 4587
intro 4588
mp 1472 1752 4589
intro 4590
dne 4591
mp 1470 4586 4592
intro 4593
mp 1449 1752 1752
intro 4595
intro 4596
mp 1472 1752 4597
intro 4598
dne 4599
mp 1449 4594 4600
intro 4601
mp 1473 1752 1752
intro 4603
intro 4604
mp 1475 1752 4605
intro 4606
dne 4607
mp 1473 4602 4608
intro 4609
mp 1448 1752 1752
intro 4611
intro 4612
mp 1475 1752 4613
intro 4614
dne 4615
mp 1448 4610 4616
intro 4617
mp 1476 4618 1752
intro 4619
intro 4620
gen 4621
gen 4622
gen 4623
gen 4624
mp 1534 4568 4625
intro 4626
mp 1500 1752 3756
intro 4628
mp 1516 1752 1752
intro 4630
intro 4631
mp 1518 1752 4632
intro 4633
dne 4634
mp 1516 4629 4635
intro 4636
mp 1508 1752 1752
intro 4638
intro 4639
mp 1518 1752 4640
intro 4641
dne 4642
mp 1508 4637 4643
intro 4644
mp 1519 1752 1752
intro 4646
intro 4647
mp 1521 1752 4648
intro 4649
dne 4650
mp 1519 4645 4651
intro 4652
mp 1501 1752 1752
intro 4654
intro 4655
mp 1521 1752 4656
intro 4657
dne 4658
mp 1501 4653 4659
intro 4660
mp 1522 1752 1752
intro 4662
intro 4663
mp 1524 1752 4664
intro 4665
dne 4666
mp 1522 4661 4667
intro 4668
mp 1499 1752 1752
intro 4670
intro 4671
mp 1524 1752 4672
intro 4673
dne 4674
mp 1499 4669 4675
intro 4676
mp 1525 4677 1752
intro 4678
gen 4679
gen 4680
gen 4681
mp 1529 4627 4682
intro 4683
spec 572 5 1752
imp 1602 2414
imp 1573 1619
imp 2328 4687
all 4688
imp 1793 1794
imp 2362 4690
all 4691
all 4692
imp 1927 1065
imp 2399 4694
all 4695
all 4696
all 4697
spec 1441 132 1752
spec 4698 117 4699
spec 4693 17 4700
spec 4689 5 4701
spec 4686 1 4702
mp 1153 4703 1752
mp 1064 4704 1752
mp 1065 4685 4705
intro 4706
intro 4707
gen 4708
intro 4709
gen 4710
gen 4711
gen 4712
gen 4713
mp 1494 4684 4714
intro 4715
mp 1459 1752 1752
mp 1349 4717 1752
intro 4718
mp 1467 4719 4576
intro 4720
mp 1455 4721 4584
intro 4722
mp 1470 4723 4592
intro 4724
mp 1449 4725 4600
intro 4726
mp 1473 4727 4608
intro 4728
mp 1448 4729 4616
intro 4730
mp 1476 4731 1752
intro 4732
intro 4733
intro 4734
gen 4735
gen 4736
gen 4737
gen 4738
mp 1487 4716 4739
intro 4740
intro 4705
gen 4742
intro 4743
gen 4744
gen 4745
gen 4746
gen 4747
mp 1482 4741 4748
intro 4749
= 3005 132
imp 1103 1329
imp 4752 89
imp 4753 89
imp 252 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
= 639 1390
imp 4763 89
all 4764
imp 4765 89
+ 1395 132
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 1562 4775
imp 4776 89
imp 4777 89
imp 252 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 1573 109
imp 4786 4787
imp 2315 109
imp 3682 4789
all 4790
imp 1916 1235
imp 4792 89
imp 4793 89
imp 252 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 1927 109
imp 4802 4803
all 4804
all 4805
spec 1251 272 1752
spec 4806 117 4807
spec 4791 1 4808
spec 4788 5 4809
mp 1130 4810 1752
mp 4762 4811 1752
subst 1574 1 5 4812 1752
intro 4813
mp 1132 1752 1752
intro 4815
intro 4816
mp 1134 1752 4817
intro 4818
dne 4819
mp 1132 4814 4820
intro 4821
mp 1130 1752 1752
intro 4823
intro 4824
mp 1134 1752 4825
intro 4826
dne 4827
mp 1130 4822 4828
intro 4829
mp 1135 4830 1752
mp 4751 1752 4831
intro 4832
gen 4833
mp 1137 1752 4834
intro 4835
dne 4836
intro 4837
mp 1144 1752 1752
intro 4839
intro 4840
mp 1146 1752 4841
intro 4842
dne 4843
mp 1144 4838 4844
intro 4845
mp 1138 1752 1752
intro 4847
intro 4848
mp 1146 1752 4849
intro 4850
dne 4851
mp 1138 4846 4852
intro 4853
mp 1147 1752 1752
intro 4855
intro 4856
mp 1149 1752 4857
intro 4858
dne 4859
mp 1147 4854 4860
intro 4861
mp 1079 1752 1752
intro 4863
intro 4864
mp 1149 1752 4865
intro 4866
dne 4867
mp 1079 4862 4868
intro 4869
mp 1150 1752 1752
intro 4871
intro 4872
mp 1152 1752 4873
intro 4874
dne 4875
mp 1150 4870 4876
intro 4877
mp 1078 1752 1752
intro 4879
intro 4880
mp 1152 1752 4881
intro 4882
dne 4883
mp 1078 4878 4884
intro 4885
mp 1153 4886 1752
intro 4887
intro 4888
gen 4889
gen 4890
gen 4891
gen 4892
gen 4893
mp 1442 4750 4894
intro 4895
imp 1373 89
all 4897
imp 1698 89
all 4899
imp 4900 89
spec 912 132 1752
spec 4901 5 4902
imp 2284 1559
all 4904
all 4905
imp 4906 2304
imp 4907 89
imp 4908 89
imp 252 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
spec 2741 132 2742
* 17 596
* 4921 1
= 4922 272
imp 4923 89
all 4924
imp 4925 89
= 4922 3013
imp 4927 89
all 4928
imp 4929 89
imp 1447 89
* 117 767
* 4932 1
= 4933 153
imp 4934 89
all 4935
imp 4936 89
imp 4937 1944
imp 1349 4938
* 151 1
* 132 5
= 4940 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 1166
imp 1034 4946
all 4947
spec 1358 5 1752
spec 4948 589 4949
spec 4939 17 4950
= 272 1
subst 1654 5 0 1752 3985
spec 49 17 1752
subst 4471 0 5 4953 4954
subst 3014 3005 132 1752 3656
subst 4952 3005 0 4955 4956
mp 1541 1752 4957
intro 4958
mp 4931 4951 4959
= 4933 5
imp 4961 89
all 4962
imp 4963 89
subst 4964 132 3005 4956 1752
mp 4930 4960 4965
mp 2445 1752 4966
intro 4967
= 4922 5
imp 4969 89
all 4970
imp 4971 89
= 4933 17
imp 4973 89
all 4974
imp 4975 89
imp 1166 4964
imp 4976 4977
* 132 800
* 4979 1
= 4980 17
imp 4981 89
all 4982
imp 4983 89
= 4980 5
imp 4985 89
all 4986
imp 4987 89
imp 1166 4988
imp 4984 4989
all 4990
spec 1174 1176 1752
spec 4991 1 4992
spec 4978 132 4993
= 174 2288
imp 4995 89
all 4996
imp 4997 89
imp 4998 1559
all 4999
all 5000
s 4979
+ 5002 1
s 866
* 5004 5
s 5005
= 5003 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 4979
= 17 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
imp 5019 89
imp 5001 5020
imp 5021 89
imp 5022 89
imp 252 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
= 639 589
imp 5032 89
all 5033
imp 5034 89
= 3243 596
imp 5036 89
all 5037
imp 5038 89
= 174 2782
imp 5040 89
all 5041
imp 5042 89
imp 5043 1779
all 5044
all 5045
* 272 1084
s 5047
+ 5048 1
s 1388
* 5050 5
s 5051
= 5049 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 5047
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 89
imp 5046 5066
imp 5067 89
imp 5068 89
imp 252 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 2778 1779
all 5078
all 5079
imp 5080 2798
imp 5081 89
imp 5082 89
imp 252 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 4964
imp 5077 5092
imp 5039 5093
+ 866 1
= 5095 767
imp 5096 89
all 5097
imp 5098 89
= 174 2845
imp 5100 89
all 5101
imp 5102 89
imp 5103 1913
all 5104
all 5105
s 2288
* 5107 5
s 5108
= 639 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 132
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
imp 5122 89
imp 5106 5123
imp 5124 89
imp 5125 89
imp 252 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 2841 1913
all 5135
all 5136
imp 5137 2861
imp 5138 89
imp 5139 89
imp 252 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 1166
imp 5134 5149
imp 5099 5150
all 5151
+ 1388 1
= 5153 117
imp 5154 89
all 5155
imp 5156 89
= 174 3320
imp 5158 89
all 5159
imp 5160 89
imp 5161 1988
all 5162
all 5163
s 2782
* 5165 5
s 5166
= 639 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 132
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 89
imp 5164 5181
imp 5182 89
imp 5183 89
imp 252 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 2002 1166
imp 5192 5193
imp 5157 5194
all 5195
all 5196
imp 2893 1329
imp 5198 89
imp 5199 89
imp 252 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 2091 1166
imp 5208 5209
imp 137 5210
all 5211
all 5212
all 5213
spec 1347 589 1752
spec 5214 376 5215
spec 5197 272 5216
spec 5152 1176 5217
spec 5094 1 5218
= 1535 132
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
spec 4223 117 4224
mp 5224 5225 1752
mp 5035 5219 5226
imp 1083 1559
all 5228
all 5229
imp 5230 1329
imp 5231 89
imp 5232 89
imp 252 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 1384 1779
all 5242
all 5243
imp 5244 1404
imp 5245 89
imp 5246 89
imp 252 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
* 117 1084
s 5256
+ 5257 1
= 5258 5052
imp 5259 89
all 5260
imp 5261 89
+ 5057 5256
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
imp 5270 89
imp 5046 5271
imp 5272 89
imp 5273 89
imp 252 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5255 5282
imp 870 1913
all 5284
all 5285
* 117 1543
s 5287
+ 5288 1
= 5289 879
imp 5290 89
all 5291
imp 5292 89
+ 884 5287
= 17 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5293 5299
imp 5300 89
imp 5301 89
imp 5286 5302
imp 5303 89
imp 5304 89
imp 252 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 2147 5313
all 5314
spec 907 589 1752
spec 5315 117 5316
spec 5283 5 5317
mp 5241 5318 1752
mp 5031 5227 5319
mp 4917 5320 1752
mp 4972 4994 5321
imp 5091 4122
spec 5323 1 1752
mp 4917 5324 1752
mp 445 5322 5325
mp 4926 4968 5326
intro 5327
imp 5255 1574
spec 5329 5 1752
mp 5241 5330 1752
mp 4751 5328 5331
mp 89 1752 5332
intro 5333
gen 5334
mp 4919 4920 5335
intro 5336
dne 5337
mp 89 1752 5338
intro 5339
gen 5340
mp 4898 4903 5341
intro 5342
dne 5343
intro 5344
dne 5345
intro 5346
mp 1422 1752 5347
imp 5230 1119
imp 5349 89
imp 5350 89
imp 252 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
spec 2741 17 2742
= 70 272
imp 5363 89
all 5364
imp 5365 89
= 1460 17
imp 5367 89
all 5368
imp 5369 89
imp 1166 1464
imp 5370 5371
all 5372
spec 1174 5 1752
spec 5373 1 5374
spec 1172 132 5375
imp 4906 3671
imp 5377 89
imp 5378 89
imp 252 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
= 1755 272
imp 5388 89
all 5389
imp 5390 89
= 3243 2784
imp 5392 89
all 5393
imp 5394 89
+ 2789 272
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 89
imp 5080 5404
imp 5405 89
imp 5406 89
imp 252 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5255 1170
imp 5415 5416
imp 5391 5417
= 1889 589
imp 5419 89
all 5420
imp 5421 89
= 639 2847
imp 5423 89
all 5424
imp 5425 89
+ 2852 132
= 17 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5426 5432
imp 5433 89
imp 5434 89
imp 5137 5435
imp 5436 89
imp 5437 89
imp 252 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 2284 1913
all 5447
all 5448
imp 5449 2304
imp 5450 89
imp 5451 89
imp 252 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 1166
imp 5446 5461
imp 5422 5462
all 5463
= 1964 117
imp 5465 89
all 5466
imp 5467 89
imp 3316 1988
all 5469
all 5470
= 639 3322
imp 5472 89
all 5473
imp 5474 89
+ 3327 132
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 89
imp 5471 5484
imp 5485 89
imp 5486 89
imp 252 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 5193
imp 5468 5496
all 5497
all 5498
spec 5214 272 5215
spec 5499 117 5500
spec 5464 5 5501
spec 5418 1 5502
mp 5223 5503 1752
mp 5387 5504 1752
mp 5359 5505 1752
mp 1166 5376 5506
spec 443 17 1752
spec 5329 1 1752
mp 5359 5509 1752
mp 1132 5508 5510
intro 5511
mp 445 5507 5512
mp 5366 1752 5513
intro 5514
gen 5515
mp 5361 5362 5516
intro 5517
dne 5518
intro 5519
gen 5520
intro 5521
mp 1423 5348 5522
intro 5523
intro 5524
intro 5525
intro 5526
intro 5527
gen 5528
gen 5529
gen 5530
gen 5531
gen 5532
mp 1435 4896 5533
intro 5534
spec 333 1 1752
= 132 198
imp 5537 89
all 5538
spec 203 117 1752
mp 1034 5540 1752
= 153 17
* 153 198
= 5543 225
* 151 198
= 5545 2986
= 151 117
imp 5546 5547
* 1275 198
= 5549 226
= 1275 5
imp 5550 5551
all 5552
spec 234 153 1752
spec 5553 17 5554
spec 5548 1 5555
= 4940 331
* 151 272
= 5558 1
* 132 117
* 5560 5
* 17 132
* 272 132
* 5563 17
= 5564 1
spec 3707 17 3708
subst 5565 151 5562 5566 1752
* 117 132
* 5 5568
= 1 5564
* 5568 5
* 132 272
* 5572 17
= 5573 1
* 117 3001
* 132 3002
= 5576 1
* 5 117
* 5578 132
* 5562 1
* 17 1460
= 5580 5581
* 153 1
* 117 59
= 5583 5584
all 5585
spec 86 5 1752
spec 5586 117 5587
spec 5582 132 5588
* 153 132
= 5558 2810
= 1460 2473
spec 66 117 1752
spec 5592 5 5593
refl 5590
law 5595
subst 5591 153 5578 5594 5596
= 1 5558
* 132 70
= 4940 5599
* 272 5
* 5601 1
* 272 59
= 5602 5603
all 5604
spec 86 117 1752
spec 5605 5 5606
spec 5600 132 5607
subst 5598 5590 5575 5608 5596
subst 5577 5590 5579 5597 5609
subst 5577 5579 5569 5589 5610
* 117 4941
* 132 2999
= 5613 1460
refl 5612
law 5615
subst 5614 4941 3001 3709 5616
* 5572 1
* 132 1066
= 5618 5619
spec 5605 132 5606
spec 5620 5 5621
subst 5574 5612 5575 5617 5622
subst 5574 5575 5569 5611 5623
= 5564 1131
spec 3707 117 3708
refl 5561
law 5627
subst 5625 5560 5568 5626 5628
subst 5565 5571 5569 5624 5629
subst 5570 5561 5569 5630 5628
subst 5559 5579 5569 5589 5597
subst 5559 5569 5561 5631 5632
subst 5559 5561 5562 5567 5633
subst 5557 132 198 1752 5634
mp 5544 5556 5635
mp 5542 1752 5636
intro 5637
gen 5638
mp 5539 5541 5639
intro 5640
dne 5641
mp 1163 5536 5642
intro 5643
mp 335 1752 5644
intro 5645
gen 5646
mp 1353 1752 5647
intro 5648
dne 5649
intro 5650
intro 5651
gen 5652
gen 5653
gen 5654
mp 1359 5535 5655
intro 5656
spec 2741 1 2742
= 1460 117
imp 5659 89
all 5660
imp 5661 89
= 3243 1390
imp 5663 89
all 5664
imp 5665 89
+ 1395 272
= 17 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 5674 89
imp 1562 5675
imp 5676 89
imp 5677 89
imp 252 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
* 589 117
s 5687
+ 5688 1
= 5689 1390
imp 5690 89
all 5691
imp 5692 89
+ 1395 5687
= 17 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5693 5699
imp 5700 89
imp 5701 89
imp 1562 5702
imp 5703 89
imp 5704 89
imp 252 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
* 596 132
s 5714
+ 5715 1
= 5716 2290
imp 5717 89
all 5718
imp 5719 89
+ 2295 5714
= 17 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5720 5726
imp 5727 89
imp 5728 89
imp 2287 5729
imp 5730 89
imp 5731 89
imp 252 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
= 4941 1
imp 2315 5741
imp 5740 5742
= 639 2784
imp 5744 89
all 5745
imp 5746 89
+ 2789 132
= 17 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
imp 5755 89
imp 2781 5756
imp 5757 89
imp 5758 89
imp 252 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 2809 109
imp 5767 5768
all 5769
imp 1991 1235
imp 5771 89
imp 5772 89
imp 252 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 2002 109
imp 5781 5782
all 5783
all 5784
spec 1251 589 1752
spec 5785 132 5786
spec 5770 331 5787
spec 5743 17 5788
imp 588 1779
all 5790
all 5791
= 5716 3245
imp 5793 89
all 5794
imp 5795 89
+ 3250 5714
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 89
imp 5792 5805
imp 5806 89
imp 5807 89
imp 252 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
+ 1543 596
= 174 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 1779
all 5822
all 5823
* 596 117
s 5825
+ 5826 1
+ 800 272
s 5828
* 5829 5
s 5830
= 5827 5831
imp 5832 89
all 5833
imp 5834 89
* 1 5831
+ 5836 5825
= 17 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5835 5842
imp 5843 89
imp 5844 89
imp 5824 5845
imp 5846 89
imp 5847 89
imp 252 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 1793 5856
+ 1763 589
= 174 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 1913
all 5863
all 5864
* 767 117
s 5866
+ 5867 1
+ 1084 132
s 5869
* 5870 5
s 5871
= 5868 5872
imp 5873 89
all 5874
imp 5875 89
* 1 5872
+ 5877 5866
= 17 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5876 5883
imp 5884 89
imp 5885 89
imp 5865 5886
imp 5887 89
imp 5888 89
imp 252 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 2147 5897
all 5898
= 5095 2290
imp 5900 89
all 5901
imp 5902 89
+ 2295 589
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 89
imp 4906 5912
imp 5913 89
imp 5914 89
imp 252 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
+ 1897 589
= 174 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 1988
all 5929
all 5930
+ 1543 132
s 5932
* 5933 5
s 5934
= 1277 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 1275
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 5948 89
imp 5931 5949
imp 5950 89
imp 5951 89
imp 252 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 2192 5960
all 5961
all 5962
imp 5091 5963
imp 1271 2077
all 5965
all 5966
imp 5967 1295
imp 5968 89
imp 5969 89
imp 252 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 2237 5978
all 5979
all 5980
imp 2147 5981
all 5982
spec 1312 589 1752
spec 5983 272 5984
spec 5964 117 5985
mp 5923 5986 1752
spec 5899 5 5987
spec 5857 1 5988
mp 1698 5989 1752
subst 5816 552 132 1752 5990
mp 5713 5789 5991
mp 5686 5992 1752
= 331 331
= 1460 4941
imp 5995 89
spec 5996 1 1752
refl 331
law 5998
mp 5994 5997 5999
intro 6000
subst 1379 331 17 5993 6001
mp 5662 1752 6002
intro 6003
gen 6004
mp 4900 5658 6005
intro 6006
dne 6007
mp 335 1752 6008
intro 6009
gen 6010
mp 136 1752 6011
intro 6012
dne 6013
intro 6014
intro 6015
intro 6016
gen 6017
gen 6018
gen 6019
gen 6020
gen 6021
mp 1348 5657 6022
intro 6023
+ 767 866
= 174 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 1050
all 6030
all 6031
+ 589 638
s 6033
* 6034 5
s 6035
= 1277 6036
imp 6037 89
all 6038
imp 6039 89
* 1 6036
+ 6041 1275
= 17 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6040 6047
imp 6048 89
imp 6049 89
imp 6032 6050
imp 6051 89
imp 6052 89
imp 252 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 3964 6061
all 6062
imp 1308 6063
all 6064
imp 256 957
all 6066
all 6067
imp 6068 1207
imp 6069 89
imp 6070 89
imp 252 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
+ 596 0
= 174 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 957
all 6085
all 6086
s 5560
+ 6088 1
+ 272 0
s 6090
* 6091 5
s 6092
= 6089 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 5560
= 17 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
imp 6106 89
imp 6087 6107
imp 6108 89
imp 6109 89
imp 252 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6079 6118
all 6119
ind 1308
+ 767 0
= 174 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 1050
all 6127
all 6128
+ 589 0
s 6130
* 6131 5
s 6132
= 742 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 117
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 89
imp 6129 6147
imp 6148 89
imp 6149 89
imp 252 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
= 1 69
= 70 17
imp 3780 1219
spec 1221 117 1752
spec 6161 1 6162
mp 6079 6163 1752
subst 1725 1 51 6164 2977
spec 53 5 1752
subst 6160 51 1 6165 6166
refl 59
law 6168
subst 6159 59 5 6167 6169
imp 588 1050
all 6171
all 6172
imp 6173 3259
imp 6174 89
imp 6175 89
imp 252 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
+ 17 0
+ 117 0
= 1 6186
add0 17
law 6188
refl 6185
law 6190
subst 6187 6185 17 6189 6191
subst 6184 17 6185 6192 1752
subst 6158 5 59 6170 6193
intro 6194
gen 6195
mp 6120 6121 6196
imp 3900 1100
all 6198
all 6199
imp 6200 3920
imp 6201 89
imp 6202 89
imp 252 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
= 5 3271
imp 6212 89
imp 5359 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6211 6218
imp 870 1559
all 6220
all 6221
imp 6222 926
imp 6223 89
imp 6224 89
imp 252 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
= 5 3348
imp 6234 89
imp 1793 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6233 6240
all 6241
spec 998 132 1752
spec 6242 5 6243
spec 6219 1 6244
mp 3964 6245 1752
+ 800 1388
= 174 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 1100
all 6252
all 6253
* 589 132
s 6255
+ 6256 1
+ 596 640
s 6258
* 6259 5
s 6260
= 6257 6261
imp 6262 89
all 6263
imp 6264 89
* 1 6261
+ 6266 6255
= 17 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6265 6272
imp 6273 89
imp 6274 89
imp 6254 6275
imp 6276 89
imp 6277 89
imp 252 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
+ 1084 2288
= 174 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 1559
all 6292
all 6293
s 6025
* 6295 5
s 6296
= 742 6297
imp 6298 89
all 6299
imp 6300 89
* 1 6297
+ 6302 117
= 17 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6301 6308
imp 6309 89
imp 6310 89
imp 6294 6311
imp 6312 89
imp 6313 89
imp 252 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
* 331 272
* 4941 589
= 6324 1
* 117 2810
* 132 1176
= 6327 1460
subst 1654 5 2810 1752 3985
refl 6326
law 6330
subst 6328 2810 5 6329 6331
* 1 874
= 1 6327
= 6327 1
* 988 272
* 3001 1
* 5 1460
= 6337 6338
spec 86 1 1752
spec 85 117 6340
spec 6339 272 6341
= 6324 3271
spec 5592 1 5593
refl 6323
law 6345
subst 6343 331 988 6344 6346
= 1 6324
* 4941 1
* 132 59
= 6349 6350
spec 5605 1 5606
spec 6351 272 6352
subst 6348 6323 6326 6353 6346
subst 6335 6323 6336 6347 6354
subst 6335 6336 6333 6342 6355
subst 6334 6326 6333 6356 6331
subst 6325 6336 6333 6342 6347
subst 6325 6333 6326 6357 6358
subst 6325 6326 153 6332 6359
imp 588 1559
all 6361
all 6362
* 5714 800
s 6364
+ 6365 1
= 6366 3245
imp 6367 89
all 6368
imp 6369 89
+ 3250 6364
= 17 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
imp 6363 6379
imp 6380 89
imp 6381 89
imp 252 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
s 138
+ 132 173
+ 272 117
s 6393
= 6394 1
+ 17 132
+ 51 6396
+ 272 376
= 1 6398
= 6398 1
+ 51 17
+ 132 6401
+ 51 117
+ 272 6403
= 6404 1
+ 51 138
+ 51 6393
= 6407 309
+ 1 272
= 1072 6409
spec 15 132 1752
spec 6410 17 6411
refl 6406
law 6413
subst 6408 138 6396 6412 6414
+ 272 309
+ 51 1072
= 6416 6417
+ 589 8
+ 5 1535
= 6419 6420
all 6421
spec 34 132 1752
spec 6422 51 6423
spec 6418 17 6424
subst 6405 6406 6397 6415 6425
= 6398 1072
= 376 1
+ 17 51
+ 1 117
= 118 6430
spec 15 17 1752
spec 6431 51 6432
+ 117 51
= 1 6434
= 6434 1
s 6185
s 6186
= 6438 198
refl 6437
law 6440
subst 6439 6185 17 6189 6441
addS 17 0
law 6443
subst 6436 6437 173 6442 6444
refl 6429
law 6446
subst 6435 6429 173 6445 6447
subst 6428 6429 6401 6433 6448
refl 6392
law 6450
subst 6427 173 6401 6449 6451
subst 6400 6402 6397 6426 6452
subst 6399 6392 6397 6453 6451
+ 6396 51
+ 117 272
+ 6456 51
= 6457 1
+ 51 132
+ 17 6459
+ 117 309
+ 51 118
= 6461 6462
+ 132 8
+ 5 133
= 6464 6465
all 6466
spec 34 17 1752
spec 6467 51 6468
spec 6463 132 6469
+ 132 51
+ 17 6471
+ 272 51
+ 117 6473
= 6474 118
spec 6410 51 6411
refl 6472
law 6477
subst 6475 6471 6459 6476 6478
+ 6456 1
+ 117 1072
= 6480 6481
+ 132 5
+ 6483 1
= 6484 6464
all 6485
spec 23 17 1752
spec 6486 132 6487
spec 6482 51 6488
subst 6458 6472 6460 6479 6489
subst 6458 6460 6397 6470 6490
s 6396
= 1 6457
+ 6396 0
s 6494
+ 6456 0
s 6496
= 6497 198
add0 6396
law 6499
refl 6495
law 6501
subst 6498 6494 6396 6500 6502
addS 6396 0
law 6504
subst 6458 6495 6492 6503 6505
refl 6455
law 6507
subst 6493 6455 6492 6506 6508
= 6394 198
refl 6391
law 6511
subst 6510 138 6396 6412 6512
subst 6395 6492 6455 6509 6513
subst 6395 6455 6397 6491 6514
subst 6395 6397 6392 6454 6515
+ 800 596
= 174 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 1100
all 6522
all 6523
+ 596 272
s 6525
* 6526 5
s 6527
= 5689 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 5687
= 17 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
imp 6541 89
imp 6524 6542
imp 6543 89
imp 6544 89
imp 252 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
+ 1084 767
= 174 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 1559
all 6559
all 6560
s 1267
* 6562 5
s 6563
= 742 6564
imp 6565 89
all 6566
imp 6567 89
* 1 6564
+ 6569 117
= 17 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
imp 6577 89
imp 6561 6578
imp 6579 89
imp 6580 89
imp 252 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
s 6554
= 174 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 1559
all 6595
all 6596
* 117 800
s 6598
+ 6599 1
s 6562
* 6601 5
s 6602
= 6600 6603
imp 6604 89
all 6605
imp 6606 89
* 1 6603
+ 6608 6598
= 17 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6607 6614
imp 6615 89
imp 6616 89
imp 6597 6617
imp 6618 89
imp 6619 89
imp 252 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6589 6628
imp 870 1779
all 6630
all 6631
= 5258 879
imp 6633 89
all 6634
imp 6635 89
+ 884 5256
= 17 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6636 6642
imp 6643 89
imp 6644 89
imp 6632 6645
imp 6646 89
imp 6647 89
imp 252 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 1844 6656
all 6657
spec 907 272 1752
spec 6658 138 6659
spec 6629 331 6660
= 5827 6564
imp 6662 89
all 6663
imp 6664 89
+ 6569 5825
= 17 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
imp 6673 89
imp 6561 6674
imp 6675 89
imp 6676 89
imp 252 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 5359 6685
spec 6686 1 1752
mp 1373 6687 1752
mp 6553 6661 6688
subst 6390 6391 6392 6516 6689
subst 6322 6323 153 6360 6690
intro 6691
mp 3965 1752 1752
intro 6693
intro 6694
mp 3967 1752 6695
intro 6696
dne 6697
mp 3965 6692 6698
intro 6699
mp 1373 1752 1752
intro 6701
intro 6702
mp 3967 1752 6703
intro 6704
dne 6705
mp 1373 6700 6706
intro 6707
mp 3968 6708 1752
mp 6286 1752 6709
intro 6710
gen 6711
mp 3970 6246 6712
intro 6713
dne 6714
intro 6715
gen 6716
intro 6717
gen 6718
mp 6065 6197 6719
intro 6720
gen 6721
gen 6722
gen 6723
mp 1313 6024 6724
intro 6725
= 639 3906
imp 6727 89
all 6728
imp 6729 89
+ 3911 132
= 17 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 89
imp 3903 6739
imp 6740 89
imp 6741 89
imp 252 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 3931 109
imp 6750 6751
all 6752
all 6753
imp 1250 6754
all 6755
= 639 239
imp 6757 89
all 6758
imp 6759 89
+ 244 132
= 17 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6760 6766
imp 6767 89
imp 6768 89
imp 3875 6769
imp 6770 89
imp 6771 89
imp 252 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 3886 109
imp 6780 6781
all 6782
all 6783
ind 1250
imp 6079 1219
spec 1221 17 1752
spec 6786 1 6787
mp 3886 6788 1752
subst 1725 1 51 6789 2977
spec 6786 5 6787
mp 6780 6791 1752
subst 1674 51 1 6790 6792
intro 6793
intro 6794
gen 6795
gen 6796
mp 6784 6785 6797
= 17 2473
imp 6799 89
imp 3942 6800
imp 6801 89
imp 6802 89
all 6803
imp 4998 1050
all 6805
all 6806
= 742 5006
imp 6808 89
all 6809
imp 6810 89
+ 5011 117
= 17 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6811 6817
imp 6818 89
imp 6819 89
imp 6807 6820
imp 6821 89
imp 6822 89
imp 252 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 1415 3966
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6831 6836
imp 870 1100
all 6838
all 6839
imp 6840 926
imp 6841 89
imp 6842 89
imp 252 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 1618 6213
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6851 6856
all 6857
spec 998 117 1752
spec 6858 17 6859
spec 6837 5 6860
mp 6750 6861 1752
= 17 2810
imp 6863 89
imp 1415 6864
imp 6865 89
imp 6866 89
all 6867
= 639 5006
imp 6869 89
all 6870
imp 6871 89
+ 5011 132
= 17 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6880 89
imp 6807 6881
imp 6882 89
imp 6883 89
imp 252 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 5043 1100
all 6893
all 6894
= 742 5052
imp 6896 89
all 6897
imp 6898 89
+ 5057 117
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6899 6905
imp 6906 89
imp 6907 89
imp 6895 6908
imp 6909 89
imp 6910 89
imp 252 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 4917 6213
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6919 6924
spec 6242 117 6243
spec 6925 5 6926
mp 6892 6927 1752
= 117 17
* 17 589
= 6930 1
mp 6863 1752 1752
intro 6932
intro 6933
mp 6865 1752 6934
intro 6935
dne 6936
refl 17
law 6938
subst 1826 17 2810 6937 6939
= 6930 3271
imp 1387 4775
imp 6942 89
imp 6943 89
imp 252 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
= 3243 2290
imp 6953 89
all 6954
imp 6955 89
+ 2295 272
= 17 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6956 6962
imp 6963 89
imp 6964 89
imp 4906 6965
imp 6966 89
imp 6967 89
imp 252 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 4917 1674
imp 6976 6977
imp 5080 5756
imp 6979 89
imp 6980 89
imp 252 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 5091 109
imp 6989 6990
all 6991
spec 6992 5 1752
spec 6978 1 6993
= 117 273
imp 6995 89
imp 6952 6996
mp 6952 1752 1752
intro 6998
intro 6999
mp 6997 1752 7000
intro 7001
dne 7002
mp 6952 6994 7003
mp 1415 1752 1752
intro 7005
intro 7006
mp 6865 1752 7007
intro 7008
dne 7009
mp 1415 7004 7010
refl 273
law 7012
subst 6941 5 1 7011 7013
subst 6931 2810 17 6940 7014
mp 6995 1752 1752
intro 7016
intro 7017
mp 6997 1752 7018
intro 7019
dne 7020
subst 4114 273 17 7015 7021
mp 6929 1752 7022
intro 7023
gen 7024
mp 6868 6928 7025
intro 7026
dne 7027
mp 37 1752 7028
intro 7029
gen 7030
mp 6804 6862 7031
intro 7032
dne 7033
intro 7034
intro 7035
gen 7036
gen 7037
intro 7038
gen 7039
mp 6756 6798 7040
gen 7041
mp 1252 6726 7042
intro 7043
= 5 51
= 17 51
* 51 17
s 7047
= 639 7048
imp 7049 89
all 7050
imp 7051 89
* 1 7048
+ 7053 132
= 117 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7052 7059
imp 7060 89
= 7 7048
imp 7062 89
all 7063
imp 7064 89
+ 7053 5
= 117 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
imp 7073 2497
imp 7061 7074
* 51 117
s 7076
= 174 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 17
= 132 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
= 7 7077
imp 7091 89
all 7092
imp 7093 89
+ 7082 5
= 132 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
imp 7102 109
imp 7090 7103
all 7104
= 589 539
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 537 7110
imp 7111 89
= 589 694
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 693 7117
imp 7118 89
imp 7119 109
imp 7112 7120
all 7121
all 7122
all 7123
spec 707 5 1752
spec 7124 1 7125
spec 705 0 7126
spec 7105 17 7127
spec 7075 51 7128
mp 1206 7129 1752
mp 252 7130 1752
intro 7131
mp 1206 1752 1752
intro 7133
intro 7134
mp 1208 1752 7135
intro 7136
dne 7137
mp 1206 7132 7138
intro 7139
mp 1194 1752 1752
intro 7141
intro 7142
mp 1208 1752 7143
intro 7144
dne 7145
mp 1194 7140 7146
intro 7147
mp 1209 1752 1752
intro 7149
intro 7150
mp 1211 1752 7151
intro 7152
dne 7153
mp 1209 7148 7154
intro 7155
mp 252 1752 1752
intro 7157
intro 7158
mp 1211 1752 7159
intro 7160
dne 7161
mp 252 7156 7162
intro 7163
mp 1212 7164 1752
mp 7046 1752 7165
intro 7166
gen 7167
mp 1214 1752 7168
intro 7169
dne 7170
mp 7045 1752 7171
intro 7172
gen 7173
mp 1217 1752 7174
intro 7175
dne 7176
intro 7177
gen 7178
gen 7179
mp 1222 7044 7180
intro 7181
= 1066 117
imp 7183 89
all 7184
imp 7185 89
= 6350 17
spec 7184 59 1752
* 272 69
= 7189 1
* 2999 5
= 7191 1
= 7191 64
refl 6349
law 7194
subst 7193 4941 117 1752 7195
subst 7192 331 17 1752 7196
= 1 7191
* 2999 1
* 272 70
= 7199 7200
* 589 5
* 7202 1
* 589 59
= 7203 7204
all 7205
spec 86 132 1752
spec 7206 5 7207
spec 7201 1 7208
subst 7198 6349 6350 7209 7195
subst 7190 6349 17 7197 7210
mp 7187 7188 7211
intro 7212
mp 7186 1752 7213
intro 7214
gen 7215
mp 334 1752 7216
intro 7217
dne 7218
mp 5370 1752 7219
intro 7220
gen 7221
mp 334 1752 7222
intro 7223
dne 7224
intro 7225
intro 7226
gen 7227
gen 7228
gen 7229
mp 1175 7182 7230
intro 7231
= 1535 5
imp 7233 89
all 7234
imp 7235 89
= 8 589
imp 7237 89
all 7238
imp 7239 89
imp 7240 4952
imp 7236 7241
spec 219 132 1752
spec 7242 51 7243
mp 1076 7244 1752
mp 3741 7245 3760
subst 3840 132 51 7246 3842
spec 92 5 1752
subst 493 51 132 7247 7248
mp 1070 1752 7249
intro 7250
dne 7251
mp 1077 1752 7252
intro 7253
= 117 198
imp 7255 89
all 7256
spec 203 17 1752
mp 1349 7258 1752
= 174 640
imp 7260 89
all 7261
imp 7262 89
imp 7263 1015
all 7264
all 7265
s 376
* 7267 5
s 7268
= 639 7269
imp 7270 89
all 7271
imp 7272 89
* 1 7269
+ 7274 132
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
imp 7282 89
imp 7266 7283
imp 7284 89
imp 7285 89
imp 252 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
spec 1031 1 1752
spec 1030 5 7295
imp 870 292
all 7297
all 7298
= 3243 879
imp 7300 89
all 7301
imp 7302 89
+ 884 272
= 17 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7303 7309
imp 7310 89
imp 7311 89
imp 7299 7312
imp 7313 89
imp 7314 89
imp 252 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 6363 3259
imp 7324 89
imp 7325 89
imp 252 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
subst 7334 117 198 1752 1752
subst 7323 272 0 1752 7335
mp 7294 7296 7336
subst 1654 5 0 7337 3985
subst 4471 0 5 7338 4954
subst 4952 3005 0 7339 4956
mp 1541 1752 7340
mp 89 1752 7341
intro 7342
gen 7343
mp 7257 7259 7344
intro 7345
dne 7346
intro 7347
dne 7348
mp 1077 1752 7349
intro 7350
mp 1077 1752 1752
intro 7352
mp 1349 7351 7353
intro 7354
dne 7355
mp 1077 1752 7356
intro 7357
mp 1585 7254 7358
intro 7359
dne 7360
intro 7361
mp 1078 1752 7362
mp 1033 1752 1752
intro 7364
dne 7365
intro 7366
mp 1079 1752 7367
spec 1136 1 1752
mp 1064 1752 1752
mp 1065 7370 1752
intro 7371
mp 1452 7369 7372
intro 7373
mp 1138 1752 7374
intro 1752
intro 7376
mp 1144 7375 7377
intro 7378
mp 1147 7368 7379
intro 7380
mp 1150 7363 7381
intro 7382
intro 7383
intro 7384
intro 7385
intro 7386
gen 7387
gen 7388
gen 7389
gen 7390
gen 7391
mp 1162 7232 7392
intro 7393
imp 941 1015
all 7395
all 7396
imp 7397 976
imp 7398 89
imp 7399 89
imp 252 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
* 1 0
= 5 7409
imp 7410 89
imp 7408 7411
imp 7412 89
imp 7413 89
all 7414
imp 3900 1015
all 7416
all 7417
imp 7418 3920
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
imp 1083 1015
all 7430
all 7431
imp 7432 1119
imp 7433 89
imp 7434 89
imp 252 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 7411
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7429 7448
imp 7415 89
imp 1029 7450
all 7451
spec 998 0 1752
spec 7452 5 7453
spec 7449 1 7454
mp 1029 7455 1752
mul0 1
law 7457
subst 1674 7409 0 7458 1752
intro 7459
mp 7410 1752 1752
intro 7461
intro 7462
mp 7412 1752 7463
intro 7464
dne 7465
mp 7410 7460 7466
intro 7467
mp 7408 1752 1752
intro 7469
intro 7470
mp 7412 1752 7471
intro 7472
dne 7473
mp 7408 7468 7474
intro 7475
mp 7413 7476 1752
mp 1447 1752 7477
intro 7478
gen 7479
mp 7415 7456 7480
intro 7481
dne 7482
intro 7483
gen 7484
gen 7485
mp 1032 7394 7486
intro 7487
imp 6804 89
= 117 2810
imp 7490 89
imp 1415 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
* 640 17
s 7497
= 7 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 5
= 117 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
imp 7511 89
all 7512
= 272 264
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 262 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
all 7523
spec 413 5 1752
spec 7524 1 7525
spec 411 117 7526
= 132 3271
imp 7528 89
imp 4917 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
spec 7532 1 1752
= 132 245
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 243 7540
imp 7541 89
= 589 264
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 262 7547
imp 7548 89
= 589 1042
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 1041 7554
imp 7555 89
imp 7549 7556
imp 1083 7557
all 7558
all 7559
= 174 1105
imp 7561 89
all 7562
imp 7563 89
+ 1110 17
= 132 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 7564 7570
imp 7571 89
imp 7572 89
imp 7560 7573
imp 7574 89
imp 7575 89
imp 7542 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
spec 1413 17 1752
= 237 7048
imp 7583 89
all 7584
imp 7585 89
+ 7053 51
= 117 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7586 7592
imp 7593 89
* 276 132
s 7595
= 944 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 942
= 272 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
imp 824 7609
imp 941 7610
all 7611
all 7612
imp 7613 7512
imp 7614 89
imp 7615 89
imp 7594 7616
imp 7617 89
spec 7579 5 1752
mp 7594 1752 1752
= 742 2288
imp 7621 89
all 7622
imp 7623 89
= 7 461
imp 7625 89
all 7626
imp 7627 89
* 1 461
+ 7629 5
= 589 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
* 7267 272
s 7638
= 1037 7639
imp 7640 89
all 7641
imp 7642 89
* 1 7639
+ 7644 1035
= 589 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7643 7650
imp 7651 89
imp 7637 7652
imp 7624 7653
* 276 589
s 7655
= 1087 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 1085
= 596 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
imp 605 7669
imp 5043 7670
all 7671
spec 7672 5 1752
spec 7654 1 7673
= 1755 1388
imp 7675 89
all 7676
imp 7677 89
= 742 767
imp 7679 89
all 7680
imp 7681 89
= 1889 5
imp 7683 89
all 7684
imp 7685 89
= 742 5
imp 7687 89
all 7688
imp 7689 89
imp 7686 7690
imp 7682 7691
= 639 17
imp 7693 89
all 7694
imp 7695 89
= 639 5
imp 7697 89
all 7698
imp 7699 89
imp 113 7700
imp 7696 7701
all 7702
spec 130 6 1752
spec 7703 589 7704
spec 7692 866 7705
mp 941 7706 1752
spec 107 589 1752
mp 7678 7707 7708
mp 3900 7674 7709
mp 824 7710 1752
intro 7711
intro 7712
gen 7713
gen 7714
mp 7613 1752 7715
mp 7511 7716 1752
intro 7717
mp 7615 7620 7718
intro 7719
mp 7618 7619 7720
intro 7721
mp 7581 7582 7722
intro 7723
mp 1415 1752 7724
* 3904 17
s 7726
= 1178 7727
imp 7728 89
all 7729
imp 7730 89
* 1 7727
+ 7732 1176
= 117 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7731 7738
imp 7739 89
= 639 7727
imp 7741 89
all 7742
imp 7743 89
+ 7732 132
= 117 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
* 5004 117
s 7753
= 3243 7754
imp 7755 89
all 7756
imp 7757 89
* 1 7754
+ 7759 272
= 132 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7758 7765
imp 7766 89
= 7 7754
imp 7768 89
all 7769
imp 7770 89
+ 7759 5
= 132 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7771 7777
imp 7778 89
imp 7779 4114
imp 7767 7780
* 5050 132
s 7782
= 174 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 17
= 272 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
= 7 7783
imp 7797 89
all 7798
imp 7799 89
+ 7788 5
= 272 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
imp 7808 109
imp 7796 7809
all 7810
= 174 461
imp 7812 89
all 7813
imp 7814 89
+ 7629 17
= 589 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7815 7821
imp 7822 89
imp 7637 109
imp 7823 7824
all 7825
all 7826
= 596 539
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 537 7832
imp 7833 89
= 596 694
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 693 7839
imp 7840 89
imp 7841 109
imp 7834 7842
all 7843
all 7844
all 7845
spec 707 17 1752
spec 7846 5 7847
spec 7827 638 7848
spec 7811 117 7849
spec 7781 2810 7850
mp 7752 7851 1752
= 3243 640
imp 7853 89
all 7854
imp 7855 89
= 5095 866
imp 7857 89
all 7858
imp 7859 89
* 866 117
s 7861
= 7 7862
imp 7863 89
all 7864
imp 7865 89
* 1 7862
+ 7867 5
= 132 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 7866 7873
imp 7874 89
= 837 7754
imp 7876 89
all 7877
imp 7878 89
+ 7759 835
= 132 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7879 7885
imp 7886 89
imp 7875 7887
imp 7860 7888
imp 3900 7610
all 7890
spec 7891 132 1752
spec 7889 1 7892
spec 97 638 1752
mp 7856 7893 7894
mp 7511 7895 1752
mp 7740 7852 7896
mp 7490 7725 7897
intro 7898
mp 7493 7535 7899
intro 7900
mp 7534 1752 7901
intro 7902
gen 7903
mp 7513 7527 7904
intro 7905
dne 7906
intro 7907
mp 925 1752 1752
intro 7909
intro 7910
mp 927 1752 7911
intro 7912
dne 7913
mp 925 7908 7914
intro 7915
mp 873 1752 1752
intro 7917
intro 7918
mp 927 1752 7919
intro 7920
dne 7921
mp 873 7916 7922
intro 7923
mp 928 1752 1752
intro 7925
intro 7926
mp 930 1752 7927
intro 7928
dne 7929
mp 928 7924 7930
intro 7931
mp 930 1752 7159
intro 7933
dne 7934
mp 252 7932 7935
intro 7936
mp 931 7937 1752
mp 7496 1752 7938
intro 7939
gen 7940
mp 933 1752 7941
intro 7942
dne 7943
mp 7489 1752 7944
intro 7945
gen 7946
mp 936 1752 7947
intro 7948
dne 7949
intro 7950
gen 7951
gen 7952
gen 7953
mp 999 7488 7954
intro 7955
imp 937 89
all 7957
imp 7958 89
imp 911 7959
all 7960
imp 1218 89
all 7962
imp 7963 89
ind 911
spec 7962 51 1752
spec 307 1 1752
mp 307 7966 7967
intro 7968
mp 7964 7965 7969
imp 3931 89
all 7971
imp 7972 89
spec 7971 1131 1752
* 117 589
s 7975
+ 7976 1
= 7977 3906
imp 7978 89
all 7979
imp 7980 89
+ 3911 7975
= 17 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
imp 7989 89
imp 3903 7990
imp 7991 89
imp 7992 89
imp 252 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 987 8001
* 117 596
s 8003
+ 8004 1
= 8005 879
imp 8006 89
all 8007
imp 8008 89
+ 884 8003
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8009 8015
imp 8016 89
imp 8017 89
imp 3953 8018
imp 8019 89
imp 8020 89
imp 252 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 1266 8029
all 8030
spec 907 17 1752
spec 8031 5 8032
spec 8002 1 8033
mp 865 8034 1752
mp 904 7974 8035
intro 8036
mp 7973 1752 8037
intro 8038
gen 8039
mp 910 1752 8040
intro 8041
dne 8042
intro 8043
gen 8044
mp 7961 7970 8045
gen 8046
mp 913 7956 8047
intro 8048
* 132 589
s 8050
+ 8051 1
= 8052 3906
imp 8053 89
all 8054
imp 8055 89
+ 3911 8050
= 17 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
imp 8064 89
imp 3903 8065
imp 8066 89
imp 8067 89
imp 252 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
* 272 596
s 8077
+ 8078 1
= 8079 5006
imp 8080 89
all 8081
imp 8082 89
+ 5011 8077
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
imp 6807 8092
imp 8093 89
imp 8094 89
imp 252 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
= 7 458
imp 8104 89
all 8105
imp 8106 89
* 1 458
+ 8108 5
= 589 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8107 8114
imp 8115 89
imp 8116 271
imp 4998 8117
all 8118
all 8119
imp 8120 89
imp 8091 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 605 271
imp 5043 8129
all 8130
all 8131
imp 8132 89
imp 6907 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
= 800 769
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 766 8146
imp 8147 89
imp 8148 271
imp 760 8149
all 8150
all 8151
imp 8152 89
imp 756 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
all 8161
all 8162
spec 792 5 1752
spec 8163 1 8164
spec 790 376 8165
spec 8141 5562 8166
* 589 767
s 8168
+ 8169 1
= 8170 5052
imp 8171 89
all 8172
imp 8173 89
+ 5057 8168
= 17 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8174 8180
imp 8181 89
imp 8182 89
imp 6895 8183
imp 8184 89
imp 8185 89
imp 252 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 5103 1559
all 8195
all 8196
* 596 800
s 8198
+ 8199 1
= 8200 5109
imp 8201 89
all 8202
imp 8203 89
+ 5114 8198
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
imp 8212 89
imp 8197 8213
imp 8214 89
imp 8215 89
imp 252 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 117 245
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 243 8229
imp 8230 89
= 272 1092
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 1091 8236
imp 8237 89
imp 7520 8238
imp 5043 8239
all 8240
all 8241
= 117 8175
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8174 8247
imp 8248 89
imp 8249 89
imp 8242 8250
imp 8251 89
imp 8252 89
imp 8231 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
spec 8222 5 1752
spec 8256 1 1752
= 237 7077
imp 8261 89
all 8262
imp 8263 89
+ 7082 51
= 132 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8264 8270
imp 8271 89
= 309 866
imp 8273 89
all 8274
imp 8275 89
= 309 1388
imp 8277 89
all 8278
imp 8279 89
* 51 132
s 8281
= 7 8282
imp 8283 89
all 8284
imp 8285 89
* 1 8282
+ 8287 5
= 272 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8286 8293
imp 8294 89
imp 8295 7073
imp 8280 8296
spec 8119 0 1752
spec 8297 51 8298
spec 313 272 1752
mp 8276 8299 8300
mp 8272 8301 1752
mp 252 1752 8302
= 5 596
imp 8304 89
* 276 272
s 8306
= 1037 8307
imp 8308 89
all 8309
imp 8310 89
* 1 8307
+ 8312 1035
= 589 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8311 8318
imp 8319 89
+ 276 1
= 8321 2288
imp 8322 89
all 8323
imp 8324 89
+ 7267 1
= 8326 2782
imp 8327 89
all 8328
imp 8329 89
* 7267 589
s 8331
= 7 8332
imp 8333 89
all 8334
imp 8335 89
* 1 8332
+ 8337 5
= 596 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8336 8343
imp 8344 89
* 7267 132
s 8346
= 7 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 5
= 272 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
imp 8345 8360
imp 8330 8361
* 1 767
imp 776 8116
imp 5103 8364
all 8365
spec 8366 6 1752
spec 8362 8363 8367
= 8326 6
imp 8369 89
all 8370
imp 8371 89
imp 7690 8372
spec 180 6 1752
spec 8373 596 8374
mp 1083 8375 1752
mp 8325 8368 8376
= 742 800
imp 8378 89
all 8379
imp 8380 89
* 376 589
s 8382
= 7 8383
imp 8384 89
all 8385
imp 8386 89
* 1 8383
+ 8388 5
= 596 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8387 8394
imp 8395 89
= 1087 8332
imp 8397 89
all 8398
imp 8399 89
+ 8337 1085
= 596 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8400 8406
imp 8407 89
imp 8396 8408
imp 8381 8409
* 276 596
s 8411
= 1546 8412
imp 8413 89
all 8414
imp 8415 89
* 1 8412
+ 8417 1544
= 767 8418
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 8416 8423
imp 8424 89
imp 776 8425
imp 2284 8426
all 8427
spec 8428 5 1752
spec 8410 1 8429
mp 1083 8430 1752
all 8366
imp 5161 810
all 8433
all 8434
= 742 2782
imp 8436 89
all 8437
imp 8438 89
imp 701 8396
imp 8439 8440
imp 8435 8441
= 174 3385
imp 8443 89
all 8444
imp 8445 89
* 173 800
s 8447
= 7 8448
imp 8449 89
all 8450
imp 8451 89
* 1 8448
+ 8453 5
= 1084 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8452 8459
imp 8460 89
imp 8461 776
imp 8446 8462
all 8463
all 8464
imp 8116 776
imp 5103 8466
imp 8465 8467
all 8468
* 173 1084
s 8470
= 7 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 5
= 1543 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
imp 8484 809
imp 588 8485
all 8486
all 8487
imp 605 809
imp 817 8489
imp 8488 8490
all 8491
all 8492
* 173 1543
s 8494
= 7 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 5
= 1763 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
= 1084 598
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 595 8513
imp 8514 89
imp 8508 8515
imp 588 8516
all 8517
all 8518
= 767 720
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 718 8524
imp 8525 89
imp 8526 8461
imp 817 8527
imp 8519 8528
all 8529
all 8530
all 8531
* 173 1763
s 8533
= 7 8534
imp 8535 89
all 8536
imp 8537 89
* 1 8534
+ 8539 5
= 1897 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8538 8545
imp 8546 89
imp 8547 605
imp 588 8548
all 8549
all 8550
imp 824 8484
imp 817 8552
imp 8551 8553
all 8554
all 8555
all 8556
all 8557
= 1972 802
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 799 8563
imp 8564 89
imp 8565 605
imp 588 8566
all 8567
all 8568
= 1763 598
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 595 8574
imp 8575 89
imp 824 8576
imp 817 8577
imp 8569 8578
all 8579
all 8580
all 8581
all 8582
all 8583
spec 833 272 1752
spec 8584 132 8585
spec 8558 117 8586
spec 8532 17 8587
spec 8493 1388 8588
spec 8469 5 8589
spec 8442 1 8590
mp 8432 8591 1752
mp 4998 8592 1752
mp 271 8593 1752
mp 8116 8431 8594
mp 8320 8377 8595
intro 8596
= 25 767
imp 8598 89
all 8599
imp 8600 89
imp 1674 89
imp 8602 7690
imp 126 8603
spec 215 5 1752
spec 8604 596 8605
= 742 6
imp 8607 89
all 8608
imp 8609 89
imp 8610 126
spec 345 5 1752
spec 8611 596 8612
mp 4998 8613 1752
mp 8601 8606 8614
mp 8305 8615 1752
mp 1083 8597 8616
mp 1049 1752 8617
intro 8618
* 17 1084
s 8620
+ 8621 1
s 6
* 8623 132
s 8624
= 8622 8625
imp 8626 89
all 8627
imp 8628 89
* 1 8625
+ 8630 8620
= 272 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8629 8636
imp 8637 89
subst 1654 5 596 1752 3985
* 5165 132
s 8640
= 1087 8641
imp 8642 89
all 8643
imp 8644 89
* 1 8641
+ 8646 1085
= 272 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8645 8652
imp 8653 89
* 2288 117
s 8655
= 7 8656
imp 8657 89
all 8658
imp 8659 89
* 1 8656
+ 8661 5
= 132 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
= 5153 8656
imp 8670 89
all 8671
imp 8672 89
+ 8661 596
= 132 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8673 8679
imp 8680 89
+ 2288 1
* 2782 132
s 8683
= 8682 8684
imp 8685 89
all 8686
imp 8687 89
* 1 8684
+ 8689 767
= 272 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8688 8695
imp 8696 89
= 7 8684
imp 8698 89
all 8699
imp 8700 89
+ 8689 5
= 272 8702
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
imp 8701 8707
imp 8708 89
imp 8709 3004
imp 8697 8710
* 2845 272
s 8712
= 174 8713
imp 8714 89
all 8715
imp 8716 89
* 1 8713
+ 8718 17
= 589 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8717 8724
imp 8725 89
= 7 8713
imp 8727 89
all 8728
imp 8729 89
+ 8718 5
= 589 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8730 8736
imp 8737 89
imp 8738 109
imp 8726 8739
all 8740
= 174 8383
imp 8742 89
all 8743
imp 8744 89
+ 8388 17
= 596 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8745 8751
imp 8752 89
imp 8396 109
imp 8753 8754
all 8755
all 8756
= 767 539
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 537 8762
imp 8763 89
= 767 694
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 693 8769
imp 8770 89
imp 8771 109
imp 8764 8772
all 8773
all 8774
all 8775
spec 707 117 1752
spec 8776 17 8777
spec 8757 596 8778
spec 8741 589 8779
spec 8711 1 8780
* 2288 272
s 8782
= 5153 8783
imp 8784 89
all 8785
imp 8786 89
* 1 8783
+ 8788 596
= 589 8789
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8787 8794
imp 8795 89
= 8682 2288
imp 8797 89
all 8798
imp 8799 89
+ 2782 1
= 8801 2782
imp 8802 89
all 8803
imp 8804 89
* 2782 589
s 8806
= 7 8807
imp 8808 89
all 8809
imp 8810 89
* 1 8807
+ 8812 5
= 596 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8811 8818
imp 8819 89
imp 8820 8709
imp 8805 8821
spec 8366 596 1752
spec 8822 589 8823
spec 97 1388 1752
mp 8800 8824 8825
mp 8796 8826 1752
mp 8681 8781 8827
= 174 502
imp 8829 89
all 8830
imp 8831 89
* 1 502
+ 8833 17
= 272 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8832 8839
imp 8840 89
subst 8841 5 596 1752 1752
mp 8669 8828 8842
subst 8654 589 1 8843 1752
subst 8638 596 5 8639 8844
mp 1049 1752 8845
intro 8846
mp 8305 8619 8847
intro 8848
dne 8849
intro 8850
intro 8851
gen 8852
gen 8853
mp 6807 1752 8854
mp 8091 8855 1752
intro 8856
mp 8094 8303 8857
intro 8858
mp 8097 8260 8859
intro 8860
mp 8258 8259 8861
intro 8862
intro 8863
mp 8120 1752 1752
intro 8865
intro 8866
mp 8122 1752 8867
intro 8868
dne 8869
mp 8120 8864 8870
intro 8871
mp 8091 1752 1752
intro 8873
intro 8874
mp 8122 1752 8875
intro 8876
dne 8877
mp 8091 8872 8878
intro 8879
mp 8123 8880 1752
mp 8224 1752 8881
intro 8882
gen 8883
mp 8125 1752 8884
intro 8885
dne 8886
mp 8194 1752 8887
intro 8888
gen 8889
mp 8128 8167 8890
intro 8891
dne 8892
intro 8893
mp 756 1752 1752
intro 8895
intro 8896
mp 855 1752 8897
intro 8898
dne 8899
mp 756 8894 8900
intro 8901
mp 853 1752 1752
intro 8903
intro 8904
mp 855 1752 8905
intro 8906
dne 8907
mp 853 8902 8908
intro 8909
mp 856 1752 1752
intro 8911
intro 8912
mp 858 1752 8913
intro 8914
dne 8915
mp 856 8910 8916
intro 8917
mp 858 1752 7159
intro 8919
dne 8920
mp 252 8918 8921
intro 8922
mp 859 8923 1752
mp 8103 1752 8924
intro 8925
gen 8926
mp 861 1752 8927
intro 8928
dne 8929
mp 8076 1752 8930
intro 8931
gen 8932
mp 864 1752 8933
intro 8934
dne 8935
intro 8936
gen 8937
gen 8938
gen 8939
mp 908 8049 8940
intro 8941
* 376 596
s 8943
= 7 8944
imp 8945 89
all 8946
imp 8947 89
* 1 8944
+ 8949 5
= 767 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8948 8955
imp 8956 89
imp 8957 89
all 8958
imp 809 89
all 8960
imp 8961 89
= 1084 264
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 262 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
all 8972
spec 413 589 1752
spec 8973 272 8974
spec 8962 5 8975
= 174 8944
imp 8977 89
all 8978
imp 8979 89
+ 8949 17
= 767 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 8980 8986
imp 8987 89
* 638 767
s 8989
= 7 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 5
= 800 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
* 638 589
s 9004
= 174 9005
imp 9006 89
all 9007
imp 9008 89
* 1 9005
+ 9010 17
= 596 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9009 9016
imp 9017 89
= 7 9005
imp 9019 89
all 9020
imp 9021 89
+ 9010 5
= 596 9023
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9022 9028
imp 9029 89
imp 9030 109
imp 9018 9031
* 640 596
s 9033
= 174 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 17
= 767 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
= 7 9034
imp 9048 89
all 9049
imp 9050 89
+ 9039 5
= 767 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
imp 9059 109
imp 9047 9060
all 9061
* 376 767
s 9063
= 174 9064
imp 9065 89
all 9066
imp 9067 89
* 1 9064
+ 9069 17
= 800 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9068 9075
imp 9076 89
= 7 9064
imp 9078 89
all 9079
imp 9080 89
+ 9069 5
= 800 9082
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9081 9087
imp 9088 89
imp 9089 109
imp 9077 9090
all 9091
all 9092
= 1084 539
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 537 9098
imp 9099 89
= 1084 694
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 693 9105
imp 9106 89
imp 9107 109
imp 9100 9108
all 9109
all 9110
all 9111
spec 707 272 1752
spec 9112 132 9113
spec 9093 17 9114
spec 9062 1 9115
spec 9032 5 9116
= 742 132
imp 9118 89
all 9119
imp 9120 89
= 639 272
imp 9122 89
all 9123
imp 9124 89
imp 9003 9030
imp 9125 9126
imp 760 8462
all 9128
spec 9129 17 1752
spec 9127 1 9130
mp 9121 9131 1752
mp 8957 9132 1752
mp 7637 9117 9133
mp 7823 9134 1752
subst 9003 1 5 9135 1752
mp 8988 1752 9136
intro 9137
gen 9138
mp 8959 8976 9139
intro 9140
dne 9141
intro 9142
intro 9143
intro 9144
gen 9145
gen 9146
gen 9147
gen 9148
gen 9149
gen 9150
gen 9151
mp 834 8942 9152
intro 9153
imp 441 361
imp 322 9155
all 9156
+ 272 17
+ 9158 1
= 9159 5
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9157 9164
imp 9165 89
imp 9166 89
imp 322 9167
imp 9168 89
imp 9169 89
all 9170
+ 589 117
+ 9172 1
= 9173 5
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 364 9178
imp 9179 89
imp 9180 89
imp 322 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
spec 374 118 1752
spec 9186 5 9187
imp 809 271
imp 941 9189
all 9190
all 9191
imp 9192 89
imp 1234 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 776 727
imp 760 9202
all 9203
all 9204
imp 9205 89
all 9206
imp 4113 361
imp 322 9208
all 9209
imp 809 727
imp 941 9211
all 9212
all 9213
imp 9214 89
all 9215
imp 9216 89
imp 7236 9217
imp 9210 9218
imp 322 9219
imp 8461 727
imp 588 9221
all 9222
all 9223
imp 9224 89
all 9225
imp 9226 89
imp 4217 9227
imp 364 9228
imp 322 9229
all 9230
= 1543 598
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 595 9236
imp 9237 89
imp 9238 727
imp 588 9239
all 9240
all 9241
imp 9242 89
all 9243
imp 9244 89
imp 7686 9245
imp 364 9246
imp 322 9247
all 9248
all 9249
spec 740 132 1752
spec 9250 117 9251
spec 9231 17 9252
spec 9220 1 9253
mp 322 9254 1752
mp 9157 9255 1752
= 1072 9158
imp 9257 89
all 9258
imp 9259 89
= 1535 9172
imp 9261 89
all 9262
imp 9263 89
imp 9177 7236
imp 9264 9265
imp 113 4217
imp 4181 9267
all 9268
spec 130 132 1752
spec 9269 6483 9270
spec 9266 1 9271
= 6483 6483
spec 9258 5 1752
refl 6483
law 9275
mp 9273 9274 9276
intro 9277
mp 9260 9272 9278
mp 9163 9279 1752
mp 4109 9256 9280
= 3243 1105
imp 9282 89
all 9283
imp 9284 89
+ 1110 272
= 17 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9285 9291
imp 9292 89
imp 8461 271
imp 1083 9294
all 9295
all 9296
imp 9297 89
imp 9293 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
* 640 117
s 9307
= 639 9308
imp 9309 89
all 9310
imp 9311 89
* 1 9308
+ 9313 132
= 5 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9312 9319
imp 9320 89
= 132 8109
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 8107 9326
imp 9327 89
= 117 8109
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 8107 9333
imp 9334 89
imp 9328 9335
imp 941 9336
all 9337
all 9338
imp 9339 89
imp 9321 9340
imp 9341 89
imp 9342 89
all 9343
imp 4113 493
imp 322 9345
all 9346
imp 7240 574
imp 322 9348
all 9349
* 866 132
s 9351
= 174 9352
imp 9353 89
all 9354
imp 9355 89
* 1 9352
+ 9357 17
= 5 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9356 9363
imp 9364 89
= 272 598
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 595 9370
imp 9371 89
imp 9372 612
imp 1083 9373
all 9374
all 9375
imp 9376 89
imp 9365 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 357 9382
imp 9350 9383
imp 570 9384
imp 357 445
imp 322 9386
all 9387
= 5 7816
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 7815 9393
imp 9394 89
= 589 769
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 766 9400
imp 9401 89
= 117 769
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 766 9407
imp 9408 89
imp 9402 9409
imp 588 9410
all 9411
all 9412
imp 9413 89
imp 9395 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 441 9419
imp 9388 9420
imp 437 9421
all 9422
spec 628 1 1752
spec 627 5 9424
spec 9423 117 9425
spec 9385 17 9426
mp 318 9427 1752
mp 9347 9428 1752
= 9173 17
imp 9430 89
all 9431
imp 9432 89
= 118 9172
imp 9434 89
all 9435
imp 9436 89
+ 596 132
= 133 9438
imp 9439 89
all 9440
imp 9441 89
+ 9438 1
= 9443 5
imp 9444 89
all 9445
imp 9446 89
imp 9447 712
imp 9442 9448
imp 113 4109
imp 4349 9450
all 9451
spec 130 17 1752
spec 9452 9158 9453
spec 9449 5 9454
+ 17 272
= 9456 9158
spec 9435 272 1752
spec 6431 272 6432
mp 9457 9458 9459
intro 9460
mp 9437 9455 9461
mp 9433 9462 1752
mp 122 9429 9463
= 5095 1390
imp 9465 89
all 9466
imp 9467 89
+ 1395 589
= 17 9469
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 9468 9474
imp 9475 89
imp 8484 271
imp 1384 9477
all 9478
all 9479
imp 9480 89
imp 9476 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
spec 9487 1 1752
imp 809 9335
imp 941 9491
all 9492
all 9493
imp 9494 89
imp 9321 9495
imp 9496 89
spec 9301 17 1752
mp 9321 1752 1752
= 272 8389
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 8387 9504
imp 9505 89
= 132 8389
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 8387 9511
imp 9512 89
imp 9506 9513
imp 7682 9514
= 272 769
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 766 9520
imp 9521 89
imp 9402 9522
imp 1384 9523
all 9524
spec 9525 5 1752
spec 9515 1 9526
mp 941 9527 1752
* 376 800
s 9529
= 7 9530
imp 9531 89
all 9532
imp 9533 89
* 1 9530
+ 9535 5
= 1084 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9534 9541
imp 9542 89
imp 9543 9506
imp 7682 9544
imp 8484 9402
imp 1384 9546
all 9547
spec 9548 5 1752
spec 9545 1 9549
mp 941 9550 1752
mp 809 9551 1752
mp 9328 9528 9552
intro 9553
intro 9554
gen 9555
gen 9556
mp 9494 9499 9557
intro 9558
mp 9497 9498 9559
intro 9560
mp 9303 9490 9561
intro 9562
intro 9563
mp 9339 1752 1752
intro 9565
intro 9566
mp 9341 1752 9567
intro 9568
dne 9569
mp 9339 9564 9570
intro 9571
intro 9499
intro 9573
mp 9341 1752 9574
intro 9575
dne 9576
mp 9321 9572 9577
intro 9578
mp 9342 9579 1752
mp 9489 1752 9580
intro 9581
gen 9582
mp 9344 9464 9583
intro 9584
dne 9585
mp 9306 1752 9586
intro 9587
gen 9588
mp 9207 9281 9589
intro 9590
dne 9591
intro 9592
mp 9163 1752 1752
intro 9594
intro 9595
mp 9165 1752 9596
intro 9597
dne 9598
mp 9163 9593 9599
intro 9600
mp 9157 1752 1752
intro 9602
intro 9603
mp 9165 1752 9604
intro 9605
dne 9606
mp 9157 9601 9607
intro 9608
mp 9166 1752 1752
intro 9610
intro 9611
mp 9168 1752 9612
intro 9613
dne 9614
mp 9166 9609 9615
intro 9616
mp 322 1752 1752
intro 9618
intro 9619
mp 9168 1752 9620
intro 9621
dne 9622
mp 322 9617 9623
intro 9624
mp 9169 9625 1752
mp 9201 1752 9626
intro 9627
gen 9628
mp 9171 9188 9629
intro 9630
dne 9631
gen 9632
gen 9633
gen 9634
gen 9635
mp 793 9154 9636
intro 9637
= 174 132
imp 9639 89
all 9640
imp 9641 89
imp 776 9335
imp 9642 9643
all 9644
all 9645
imp 9646 89
all 9647
imp 9648 89
imp 357 9649
all 9650
= 25 17
imp 9652 89
all 9653
imp 9654 89
spec 9650 5 1752
spec 97 5 1752
mp 9655 9656 9657
intro 9658
= 174 638
imp 9660 89
all 9661
imp 9662 89
imp 9663 9643
all 9664
all 9665
imp 9666 89
all 9667
imp 9668 89
imp 500 9669
imp 9650 9670
all 9671
= 2 17
imp 9673 89
all 9674
imp 9675 89
imp 256 728
all 9677
all 9678
imp 9679 89
all 9680
imp 9681 89
imp 9676 9682
ind 9650
= 0 264
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 262 9689
imp 9690 89
imp 8116 9691
imp 256 9692
all 9693
all 9694
spec 9680 0 1752
= 174 17
imp 9697 89
all 9698
imp 9699 89
spec 186 5 1752
= 742 0
imp 9702 89
all 9703
imp 9704 89
imp 102 7690
imp 9705 9706
spec 7703 0 7704
spec 9707 5 9708
mp 256 9709 1752
spec 102 5 1752
mp 9676 9710 9711
mp 9700 9701 9712
intro 9713
dne 9714
intro 9715
intro 9716
gen 9717
gen 9718
mp 9695 9696 9719
intro 9720
intro 9721
mp 9683 9684 9722
mp 357 1752 1752
imp 809 612
imp 7263 9725
all 9726
all 9727
imp 9728 89
all 9729
imp 9730 89
imp 8396 89
all 9732
imp 776 89
all 9734
imp 9735 89
= 800 264
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 262 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
all 9746
spec 413 272 1752
spec 9747 132 9748
spec 9736 5 9749
imp 8461 9409
imp 870 9751
all 9752
all 9753
imp 9754 89
all 9755
imp 9756 89
* 638 272
s 9758
= 174 9759
imp 9760 89
all 9761
imp 9762 89
* 1 9759
+ 9764 17
= 5 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
imp 9522 9409
imp 760 9773
all 9774
all 9775
imp 9776 89
imp 9772 9777
imp 9778 89
imp 9779 89
all 9780
imp 4113 4122
imp 322 9782
all 9783
* 640 589
s 9785
= 174 9786
imp 9787 89
all 9788
imp 9789 89
* 1 9786
+ 9791 17
= 5 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9790 9797
imp 9798 89
= 589 802
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 799 9804
imp 9805 89
= 117 802
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 799 9811
imp 9812 89
imp 9806 9813
imp 941 9814
all 9815
all 9816
imp 9817 89
imp 9799 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 4113 9823
imp 9784 9824
imp 3741 9825
= 309 589
imp 9827 89
all 9828
imp 9829 89
imp 357 4136
imp 322 9831
all 9832
= 5 8981
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 8980 9838
imp 9839 89
= 596 8454
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 8452 9845
imp 9846 89
= 117 8454
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 8452 9852
imp 9853 89
imp 9847 9854
imp 588 9855
all 9856
all 9857
imp 9858 89
imp 9840 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 7240 9864
imp 9833 9865
imp 9830 9866
all 9867
= 767 598
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 595 9873
imp 9874 89
imp 9875 612
imp 588 9876
all 9877
all 9878
imp 9879 89
imp 584 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 357 9885
imp 577 9886
imp 570 9887
all 9888
all 9889
spec 628 5 1752
spec 9890 117 9891
spec 9868 17 9892
spec 9826 1 9893
mp 437 9894 1752
= 8 596
imp 9896 89
all 9897
imp 9898 89
imp 9899 4122
imp 322 9900
spec 9901 1 1752
mp 322 9902 1752
= 133 589
imp 9904 89
all 9905
imp 9906 89
= 25 272
imp 9908 89
all 9909
imp 9910 89
imp 4109 113
imp 9911 9912
spec 130 1 1752
spec 129 117 9914
spec 9913 272 9915
mp 441 9916 1752
mp 9907 9917 1752
mp 7240 9903 9918
intro 9919
intro 9920
gen 9921
mp 448 9895 9922
= 1755 132
imp 9924 89
all 9925
imp 9926 89
imp 7686 113
imp 8601 9928
spec 129 589 9914
spec 9929 117 9930
* 638 596
s 9932
= 7 9933
imp 9934 89
all 9935
imp 9936 89
* 1 9933
+ 9938 5
= 767 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
= 8 767
imp 9947 89
all 9948
imp 9949 89
imp 9946 9950
= 8 800
imp 9952 89
all 9953
imp 9954 89
imp 809 9955
all 9956
= 8 1084
imp 9958 89
all 9959
imp 9960 89
imp 8969 9961
all 9962
all 9963
spec 633 589 1752
spec 9964 272 9965
spec 9957 17 9966
spec 9951 1 9967
mp 8396 9968 1752
mp 9899 9931 9969
mp 9927 9970 1752
mp 441 9923 9971
imp 8484 9813
imp 3900 9973
all 9974
all 9975
imp 9976 89
all 9977
imp 9978 89
spec 9977 1 1752
= 5 272
imp 9981 89
= 742 596
imp 9983 89
all 9984
imp 9985 89
= 589 9082
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9081 9991
imp 9992 89
= 132 9082
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9081 9998
imp 9999 89
imp 9993 10000
imp 9986 10001
= 272 8454
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 8452 10007
imp 10008 89
imp 9847 10009
imp 1083 10010
all 10011
spec 10012 5 1752
spec 10002 1 10013
mp 760 10014 1752
* 376 1084
s 10016
= 7 10017
imp 10018 89
all 10019
imp 10020 89
* 1 10017
+ 10022 5
= 1543 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10021 10028
imp 10029 89
imp 10030 9993
imp 9986 10031
imp 8508 9847
imp 1083 10033
all 10034
spec 10035 5 1752
spec 10032 1 10036
mp 760 10037 1752
mp 8461 10038 1752
mp 9522 10015 10039
intro 10040
= 25 589
imp 10042 89
all 10043
imp 10044 89
spec 8604 272 8605
spec 8611 272 8612
mp 870 10047 1752
mp 10045 10046 10048
mp 9982 10049 1752
mp 760 10041 10050
mp 9409 1752 10051
intro 10052
* 6 767
s 10054
= 174 10055
imp 10056 89
all 10057
imp 10058 89
* 1 10055
+ 10060 17
= 132 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10059 10066
imp 10067 89
subst 1654 5 272 1752 3985
* 866 800
s 10070
= 7 10071
imp 10072 89
all 10073
imp 10074 89
* 1 10071
+ 10076 5
= 1084 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10075 10082
imp 10083 89
* 1388 767
s 10085
= 7 10086
imp 10087 89
all 10088
imp 10089 89
* 1 10086
+ 10091 5
= 132 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10090 10097
imp 10098 89
= 639 10071
imp 10100 89
all 10101
imp 10102 89
+ 10076 132
= 1084 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10103 10109
imp 10110 89
* 1388 1084
s 10112
= 3243 10113
imp 10114 89
all 10115
imp 10116 89
* 1 10113
+ 10118 272
= 1543 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10117 10124
imp 10125 89
= 7 10113
imp 10127 89
all 10128
imp 10129 89
+ 10118 5
= 1543 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
imp 10138 4114
imp 10126 10139
* 2288 1543
s 10141
= 174 10142
imp 10143 89
all 10144
imp 10145 89
* 1 10142
+ 10147 17
= 1763 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10146 10153
imp 10154 89
= 7 10142
imp 10156 89
all 10157
imp 10158 89
+ 10147 5
= 1763 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10159 10165
imp 10166 89
imp 10167 109
imp 10155 10168
all 10169
* 376 1763
s 10171
= 174 10172
imp 10173 89
all 10174
imp 10175 89
* 1 10172
+ 10177 17
= 1897 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10176 10183
imp 10184 89
= 7 10172
imp 10186 89
all 10187
imp 10188 89
+ 10177 5
= 1897 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 10197 109
imp 10185 10198
all 10199
all 10200
= 1972 539
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 537 10206
imp 10207 89
= 1972 694
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 693 10213
imp 10214 89
imp 10215 109
imp 10208 10216
all 10217
all 10218
all 10219
spec 707 800 1752
spec 10220 767 10221
spec 10201 272 10222
spec 10170 117 10223
spec 10140 1 10224
mp 10111 10225 1752
mp 10084 10226 1752
subst 10099 117 1 10227 1752
intro 10228
* 6 1084
s 10230
= 174 10231
imp 10232 89
all 10233
imp 10234 89
* 1 10231
+ 10236 17
= 1543 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10235 10242
imp 10243 89
= 1 589
refl 272
law 10246
subst 10245 272 5 10069 10247
subst 10244 5 272 10248 1752
mp 10084 10229 10249
subst 10068 272 5 10069 10250
mp 9409 1752 10251
intro 10252
mp 9982 10053 10253
intro 10254
dne 10255
intro 10256
intro 10257
gen 10258
gen 10259
mp 9754 9980 10260
intro 10261
intro 10262
mp 9776 1752 1752
intro 10264
intro 10265
mp 9778 1752 10266
intro 10267
dne 10268
mp 9776 10263 10269
intro 10270
mp 9772 1752 1752
intro 10272
intro 10273
mp 9778 1752 10274
intro 10275
dne 10276
mp 9772 10271 10277
intro 10278
mp 9779 10279 1752
mp 9979 1752 10280
intro 10281
gen 10282
mp 9781 9972 10283
intro 10284
dne 10285
mp 9757 1752 10286
intro 10287
gen 10288
mp 9733 9750 10289
intro 10290
dne 10291
mp 9731 1752 10292
intro 10293
gen 10294
mp 9648 9724 10295
intro 10296
dne 10297
intro 10298
= 25 173
imp 10300 89
all 10301
imp 10302 89
imp 191 113
imp 10303 10304
spec 129 198 9914
spec 10305 17 10306
spec 107 1 1752
mp 107 10307 10308
mp 500 10309 1752
mp 357 10299 10310
intro 10311
intro 10312
gen 10313
mp 9672 9723 10314
mp 9651 9659 10315
intro 10316
intro 10317
intro 10318
gen 10319
gen 10320
gen 10321
gen 10322
mp 741 9638 10323
intro 10324
+ 547 5
= 10326 272
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 693 10331
imp 10332 89
+ 547 17
= 10334 272
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 537 10339
imp 10340 89
= 742 9759
imp 10342 89
all 10343
imp 10344 89
* 9759 1
+ 10346 117
= 10347 589
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10345 10352
imp 10353 89
= 7 9759
imp 10355 89
all 10356
imp 10357 89
+ 10346 5
= 10359 589
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 10358 10364
imp 10365 89
imp 10366 1674
imp 10354 10367
* 9786 1
+ 10369 17
= 10370 596
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 9790 10375
imp 10376 89
= 7 9786
imp 10378 89
all 10379
imp 10380 89
+ 10369 5
= 10382 596
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10388 89
imp 10389 109
imp 10377 10390
all 10391
= 664 767
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 663 10397
imp 10398 89
= 382 767
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 380 10404
imp 10405 89
imp 10406 109
imp 10399 10407
all 10408
all 10409
spec 683 132 1752
spec 10410 257 10411
spec 10392 5 10412
spec 10368 1 10413
+ 9764 5
= 589 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10358 10420
imp 10421 89
imp 10422 10366
* 591 1
+ 10424 5
= 10425 596
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 595 10430
imp 10431 89
imp 605 10432
all 10433
= 767 264
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 262 10439
imp 10440 89
= 396 767
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 262 10446
imp 10447 89
imp 10441 10448
all 10449
all 10450
spec 688 132 1752
spec 10451 117 10452
spec 10434 17 10453
spec 10423 5 10454
mp 546 10455 1752
mp 10341 10414 10456
spec 10423 1 10454
mp 701 10458 1752
mp 10333 10457 10459
intro 10460
intro 10461
gen 10462
gen 10463
gen 10464
gen 10465
gen 10466
mp 708 10325 10467
intro 10468
mp 262 1752 1752
intro 10470
intro 10471
mp 270 1752 10472
intro 10473
dne 10474
mp 262 1752 10475
mp 268 1752 1752
intro 10477
intro 10478
mp 270 1752 10479
intro 10480
dne 10481
spec 10336 1 1752
* 505 5
+ 10484 17
= 10485 1
subst 3840 132 264 1752 3842
= 10485 42
= 547 538
spec 66 258 1752
spec 10489 1 10490
refl 396
law 10492
subst 10488 395 263 10491 10493
subst 10486 264 132 10487 10494
mp 397 10483 10495
intro 10496
mp 10338 1752 10497
intro 10498
gen 10499
mp 267 10482 10500
intro 10501
dne 10502
mp 400 10476 10503
intro 10504
intro 10505
gen 10506
gen 10507
gen 10508
gen 10509
mp 689 10469 10510
intro 10511
imp 650 89
all 10513
+ 645 17
= 646 10515
+ 1 132
= 10517 6430
= 132 117
imp 10518 10519
= 6409 13
= 272 5
imp 10521 10522
all 10523
spec 46 117 1752
spec 10524 17 10525
spec 10520 645 10526
+ 7497 132
= 10528 1
= 589 1
* 640 1
+ 10531 117
+ 7497 117
= 10532 10533
imp 357 1674
imp 126 10535
spec 219 5 1752
spec 10536 1 10537
= 742 640
imp 10539 89
all 10540
imp 10541 89
= 639 866
imp 10543 89
all 10544
imp 10545 89
+ 961 117
= 10547 589
+ 10531 132
= 10549 589
imp 10550 209
imp 10548 10551
imp 10546 10552
= 3243 1388
imp 10554 89
all 10555
imp 10556 89
+ 1104 132
= 10558 596
* 866 1
+ 10560 272
= 10561 596
imp 10562 209
imp 10559 10563
imp 10557 10564
all 10565
= 5095 2288
imp 10567 89
all 10568
imp 10569 89
+ 1389 272
= 10571 767
* 1388 1
+ 10573 17
= 10574 767
imp 10575 209
imp 10572 10576
imp 10570 10577
all 10578
all 10579
= 639 2782
imp 10581 89
all 10582
imp 10583 89
+ 2289 117
= 10585 800
* 2288 1
+ 10587 17
= 10588 800
imp 10589 209
imp 10586 10590
imp 10584 10591
all 10592
all 10593
all 10594
= 646 1084
= 649 1084
imp 10597 209
imp 10596 10598
imp 644 10599
all 10600
all 10601
all 10602
all 10603
spec 658 272 1752
spec 10604 132 10605
spec 10595 17 10606
spec 10580 117 10607
spec 10566 1 10608
spec 10553 5 10609
mp 10542 10610 1752
mp 650 10611 1752
mp 647 10612 1752
mp 113 10538 10613
= 3243 866
imp 10615 89
all 10616
imp 10617 89
= 10528 589
= 10532 589
imp 10620 357
imp 10619 10621
imp 10618 10622
= 5095 1388
imp 10624 89
all 10625
imp 10626 89
+ 1104 272
= 10628 596
+ 10560 132
= 10630 596
imp 10631 209
imp 10629 10632
imp 10627 10633
all 10634
= 5153 2288
imp 10636 89
all 10637
imp 10638 89
+ 1389 589
= 10640 767
imp 10641 10576
imp 10639 10642
all 10643
all 10644
spec 10595 117 10606
spec 10645 17 10646
spec 10635 5 10647
spec 10623 1 10648
mp 644 10649 1752
mp 647 10650 1752
mp 650 10651 1752
mp 209 10614 10652
subst 1654 5 1 10653 3985
subst 1725 1 5 10654 2977
refl 10515
law 10656
subst 10534 5 1 10655 10657
= 1 10547
refl 649
law 10660
subst 10659 649 272 1752 10661
subst 10530 649 10515 10658 10662
subst 10529 272 10515 10663 1752
mp 10516 10527 10664
mp 6929 1752 10665
intro 10666
gen 10667
mp 10514 1752 10668
intro 10669
dne 10670
mp 37 1752 10671
intro 10672
gen 10673
mp 667 1752 10674
intro 10675
dne 10676
intro 10677
mp 675 1752 1752
intro 10679
intro 10680
mp 677 1752 10681
intro 10682
dne 10683
mp 675 10678 10684
intro 10685
mp 380 1752 1752
intro 10687
intro 10688
mp 677 1752 10689
intro 10690
dne 10691
mp 380 10686 10692
intro 10693
mp 678 10694 1752
intro 10695
mp 668 1752 1752
intro 10697
intro 10698
mp 670 1752 10699
intro 10700
dne 10701
mp 668 10696 10702
intro 10703
mp 663 1752 1752
intro 10705
intro 10706
mp 670 1752 10707
intro 10708
dne 10709
mp 663 10704 10710
intro 10711
mp 671 10712 1752
intro 10713
intro 10714
gen 10715
gen 10716
gen 10717
gen 10718
mp 684 10512 10719
intro 10720
s 10528
+ 10722 1
= 10723 10528
imp 10724 89
all 10725
imp 10726 89
spec 186 646 1752
+ 10547 1
= 10729 10528
imp 10730 89
all 10731
imp 10732 89
= 10723 10547
imp 10734 89
all 10735
imp 10736 89
+ 7861 272
s 10738
+ 10739 1
* 866 17
+ 10741 132
= 10740 10742
imp 10743 89
all 10744
imp 10745 89
+ 10742 1
= 10747 5
imp 10748 89
all 10749
imp 10750 89
= 10740 5
imp 10752 89
all 10753
imp 10754 89
imp 10751 10755
imp 10746 10756
* 1388 132
+ 10758 589
s 10759
+ 10760 1
= 10761 17
imp 10762 89
all 10763
imp 10764 89
= 10761 5
imp 10766 89
all 10767
imp 10768 89
imp 113 10769
imp 10765 10770
all 10771
s 646
spec 130 10773 1752
spec 10772 649 10774
spec 10757 646 10775
+ 7497 640
+ 10777 1
= 10778 10547
imp 10779 89
all 10780
imp 10781 89
= 10723 10777
imp 10783 89
all 10784
imp 10785 89
+ 7861 866
= 10740 10787
imp 10788 89
all 10789
imp 10790 89
+ 10787 1
= 10792 5
imp 10793 89
all 10794
imp 10795 89
imp 10796 10755
imp 10791 10797
+ 645 638
spec 10772 10799 10774
spec 10798 649 10800
+ 7497 638
+ 10802 1
= 10803 10777
imp 10804 89
all 10805
imp 10806 89
= 10723 10802
imp 10808 89
all 10809
imp 10810 89
+ 7861 640
= 10740 10812
imp 10813 89
all 10814
imp 10815 89
+ 10812 1
= 10817 5
imp 10818 89
all 10819
imp 10820 89
imp 10821 10755
imp 10816 10822
+ 645 376
spec 10772 10824 10774
spec 10823 10799 10825
= 10773 10824
= 10722 1
imp 10828 10755
spec 115 10773 1752
spec 10829 10824 10830
= 1 10802
addS 645 117
law 10833
refl 10824
law 10835
subst 10832 10824 10773 10834 10836
mp 10827 10831 10837
mp 10811 10826 10838
+ 7497 1
= 10840 7497
imp 10841 89
all 10842
imp 10843 89
+ 7861 1
= 10845 7861
imp 10846 89
all 10847
imp 10848 89
= 3243 5
imp 10850 89
all 10851
imp 10852 89
+ 7861 5
= 10817 10854
imp 10855 89
all 10856
imp 10857 89
imp 10853 10858
imp 10849 10859
+ 10758 1
= 10861 10758
imp 10862 89
all 10863
imp 10864 89
+ 10758 17
+ 10866 1
+ 10758 5
= 10867 10868
imp 10869 89
all 10870
imp 10871 89
imp 113 10872
imp 10865 10873
all 10874
+ 8782 1
= 10876 117
imp 10877 89
all 10878
imp 10879 89
+ 8782 17
+ 10881 1
= 10882 140
imp 10883 89
all 10884
imp 10885 89
imp 113 10886
imp 10880 10887
all 10888
all 10889
spec 149 645 1752
spec 10890 645 10891
spec 10875 376 10892
spec 10860 638 10893
spec 97 645 1752
mp 10844 10894 10895
mp 644 10896 1752
mp 10807 10839 10897
mp 10786 10801 10898
+ 961 1
= 10900 10547
imp 10901 89
all 10902
imp 10903 89
= 10778 961
imp 10905 89
all 10906
imp 10907 89
= 10792 10741
imp 10909 89
all 10910
imp 10911 89
+ 10741 1
= 10913 5
imp 10914 89
all 10915
imp 10916 89
imp 10917 10796
imp 10912 10918
+ 10758 1388
+ 10920 1
= 10921 17
imp 10922 89
all 10923
imp 10924 89
= 10921 5
imp 10926 89
all 10927
imp 10928 89
imp 113 10929
imp 10925 10930
all 10931
spec 130 10799 1752
spec 10932 648 10933
spec 10919 649 10934
* 640 173
+ 10936 1
= 10937 961
imp 10938 89
all 10939
imp 10940 89
= 10778 10936
imp 10942 89
all 10943
imp 10944 89
* 866 376
= 10792 10946
imp 10947 89
all 10948
imp 10949 89
+ 10946 1
= 10951 5
imp 10952 89
all 10953
imp 10954 89
imp 10955 10796
imp 10950 10956
* 638 6
spec 10932 10958 10933
spec 10957 648 10959
= 10799 10958
= 10777 1
imp 10962 10796
spec 115 10799 1752
spec 10963 10958 10964
= 1 10936
mulS 638 5
law 10967
refl 10958
law 10969
subst 10966 10958 10799 10968 10970
mp 10961 10965 10971
mp 10945 10960 10972
= 10951 1104
imp 10974 89
all 10975
imp 10976 89
imp 7690 10977
imp 7860 10978
= 5153 1388
imp 10980 89
all 10981
imp 10982 89
* 1388 17
+ 10984 1
= 10985 1389
imp 10986 89
all 10987
imp 10988 89
imp 113 10989
imp 10983 10990
all 10991
= 8682 117
imp 10993 89
all 10994
imp 10995 89
* 2288 17
+ 10997 1
= 10998 153
imp 10999 89
all 11000
imp 11001 89
imp 113 11002
imp 10996 11003
all 11004
all 11005
spec 162 638 1752
spec 11006 638 11007
spec 10992 6 11008
spec 10979 1 11009
mp 7856 11010 7894
mp 191 11011 1752
mp 10941 10973 11012
mp 10908 10935 11013
= 649 649
spec 10902 17 1752
mp 11015 11016 10661
intro 11017
mp 10904 11014 11018
mp 10782 10899 11019
mp 10737 10776 11020
= 649 646
= 10547 1
imp 11023 10751
spec 115 649 1752
spec 11024 646 11025
= 1 10528
refl 646
law 11028
subst 11027 646 272 1752 11029
subst 11023 272 646 11030 1752
mp 11022 11026 11031
mp 10733 11021 11032
mp 10727 10728 11033
intro 11034
imp 209 89
spec 636 1 1752
spec 635 5 11037
mp 11036 11038 1752
mp 191 11035 11039
intro 11040
dne 11041
intro 11042
intro 11043
intro 11044
gen 11045
gen 11046
gen 11047
gen 11048
gen 11049
gen 11050
mp 659 10721 11051
intro 11052
imp 1725 89
spec 215 1 1752
spec 214 5 11055
imp 365 357
spec 211 5 1752
spec 11057 1 11058
mp 205 11059 1752
mp 209 11056 11060
imp 1674 126
spec 115 5 1752
spec 11062 1 11063
subst 1725 1 5 1752 2977
mp 109 11064 11065
mp 113 1752 11066
intro 11067
mp 11054 11061 11068
intro 11069
gen 11070
gen 11071
mp 637 11053 11072
intro 11073
+ 5 263
= 11075 132
spec 9909 263 1752
* 5 505
+ 17 11078
= 11079 1
= 25 42
spec 15 5 1752
spec 11081 263 11082
subst 11080 264 132 10487 11083
mp 11076 11077 11084
intro 11085
mp 9911 1752 11086
intro 11087
gen 11088
mp 267 10482 11089
intro 11090
dne 11091
intro 11092
gen 11093
gen 11094
gen 11095
gen 11096
mp 634 11074 11097
intro 11098
= 7 132
imp 11100 89
all 11101
imp 11102 89
* 6 272
s 11104
* 11105 1
* 9759 17
s 11107
= 11106 11108
imp 11109 89
all 11110
imp 11111 89
imp 11103 11112
all 11113
imp 11114 89
all 11115
imp 209 445
imp 322 11117
all 11118
* 6 589
s 11120
* 11121 1
* 8383 17
s 11123
= 11122 11124
imp 11125 89
all 11126
imp 11127 89
imp 500 11128
all 11129
imp 11130 89
all 11131
imp 11132 89
imp 11119 11133
imp 437 11134
spec 519 17 1752
spec 11135 5 11136
mp 570 11137 1752
mp 577 11138 1752
+ 9764 117
= 5 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 10345 11145
imp 11146 89
imp 776 9409
imp 760 11148
all 11149
all 11150
imp 11151 89
imp 11147 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
s 10484
* 504 272
+ 11159 17
* 11158 11160
+ 272 11161
= 11162 539
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 537 11167
imp 11168 89
* 9786 117
s 11170
* 9785 596
+ 11172 132
* 11171 11173
+ 596 11174
= 11175 598
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
imp 595 11180
imp 11181 89
imp 605 11182
imp 588 11183
all 11184
all 11185
imp 11186 89
imp 11169 11187
imp 11188 89
s 395
* 257 132
+ 11191 5
* 11190 11192
+ 132 11193
spec 11155 11194 1752
= 25 504
imp 11196 89
all 11197
imp 11198 89
imp 126 8610
spec 180 5 1752
spec 11200 257 11201
= 133 504
imp 11203 89
all 11204
imp 11205 89
imp 4109 126
imp 4322 11207
imp 113 712
imp 1421 11209
all 11210
spec 130 5 1752
spec 11211 117 11212
spec 11208 257 11213
mp 4105 11214 1752
+ 8281 1
= 11216 504
imp 11217 89
all 11218
imp 11219 89
= 133 8281
imp 11221 89
all 11222
imp 11223 89
* 51 272
= 1072 11225
imp 11226 89
all 11227
imp 11228 89
+ 11225 1
= 11230 5
imp 11231 89
all 11232
imp 11233 89
imp 11234 4109
imp 11229 11235
imp 113 7236
imp 4163 11237
all 11238
spec 130 117 1752
spec 11239 7076 11240
spec 11236 257 11241
= 117 7076
imp 4114 4109
spec 115 117 1752
spec 11244 7076 11245
= 1 8281
spec 56 117 1752
refl 7076
law 11249
subst 11247 7076 117 11248 11250
mp 11243 11246 11251
mp 11224 11242 11252
= 133 132
imp 11254 89
all 11255
imp 11256 89
= 309 376
imp 11258 89
all 11259
imp 11260 89
= 309 638
imp 11262 89
all 11263
imp 11264 89
= 11230 645
imp 11266 89
all 11267
imp 11268 89
imp 4109 11269
imp 11265 11270
= 309 640
imp 11272 89
all 11273
imp 11274 89
+ 7047 1
= 11276 961
imp 11277 89
all 11278
imp 11279 89
imp 113 11280
imp 11275 11281
all 11282
= 11276 153
imp 11284 89
all 11285
imp 11286 89
imp 113 11287
imp 570 11288
all 11289
all 11290
spec 162 51 1752
spec 11291 173 11292
spec 11283 117 11293
spec 11271 117 11294
spec 313 17 1752
mp 11261 11295 11296
spec 97 117 1752
mp 11257 11297 11298
mp 11220 11253 11299
mp 11206 11215 11300
mp 11199 11202 11301
mp 537 1752 11302
* 1 11192
+ 11304 132
* 11305 258
+ 11306 5
= 11194 11307
spec 11164 11305 1752
s 547
* 11310 11160
+ 272 11311
* 1 11160
+ 11313 272
* 11314 505
+ 11315 17
= 11312 11316
s 10346
* 9758 589
+ 11319 5
* 11318 11320
+ 589 11321
* 1 11320
+ 11323 589
* 11324 9759
+ 11325 5
= 11322 11326
all 11327
s 10369
* 9785 17
+ 11330 5
* 11329 11331
+ 17 11332
* 1 11331
+ 11334 17
* 11335 9786
+ 11336 5
= 11333 11337
all 11338
all 11339
spec 532 257 1752
spec 11340 132 11341
spec 11328 5 11342
spec 11317 1 11343
mp 11308 11309 11344
intro 11345
mp 11166 11303 11346
intro 11347
mp 11169 1752 11348
= 10424 11174
imp 11350 89
all 11351
imp 11352 89
* 8944 1
= 11354 5
imp 11355 89
all 11356
imp 11357 89
+ 767 5
= 11359 8981
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 8980 11364
imp 11365 89
imp 11358 11366
imp 8988 11367
+ 11319 117
* 11108 11369
= 174 8990
imp 11371 89
all 11372
imp 11373 89
+ 8995 17
= 800 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11374 11380
imp 11381 89
* 8990 1
= 11383 5
imp 11384 89
all 11385
imp 11386 89
+ 800 5
= 11388 11375
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11374 11393
imp 11394 89
imp 11387 11395
imp 11382 11396
all 11397
= 174 9530
imp 11399 89
all 11400
imp 11401 89
+ 9535 17
= 1084 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
* 9530 1
= 11411 5
imp 11412 89
all 11413
imp 11414 89
+ 1084 5
= 11416 11403
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11402 11421
imp 11422 89
imp 11415 11423
imp 11410 11424
all 11425
all 11426
= 1543 539
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 537 11432
imp 11433 89
+ 1543 5
= 11435 539
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 537 11440
imp 11441 89
imp 551 11442
imp 11434 11443
all 11444
all 11445
all 11446
spec 565 589 1752
spec 11447 272 11448
spec 11427 5 11449
spec 11398 1 11450
spec 11368 11370 11451
mp 605 11452 1752
= 10424 11171
imp 11454 89
all 11455
imp 11456 89
* 866 596
s 11458
* 11459 132
s 11460
= 11354 11461
imp 11462 89
all 11463
imp 11464 89
* 11461 5
= 11354 11466
imp 11467 89
all 11468
imp 11469 89
imp 11465 11470
= 11383 17
imp 11472 89
all 11473
imp 11474 89
= 11383 69
imp 11476 89
all 11477
imp 11478 89
imp 11475 11479
all 11480
spec 342 11105 1752
spec 11481 11108 11482
spec 11471 11369 11483
= 7 589
imp 11485 89
all 11486
imp 11487 89
* 6 596
s 11489
* 11490 1
= 11491 11461
imp 11492 89
all 11493
imp 11494 89
imp 11488 11495
spec 11496 5 1752
mp 588 11497 1752
mp 11457 11484 11498
mp 11353 11453 11499
intro 11500
intro 11501
gen 11502
gen 11503
mp 11186 11349 11504
intro 11505
mp 11189 11195 11506
intro 11507
mp 11157 1752 11508
intro 11509
gen 11510
mp 11116 11139 11511
intro 11512
dne 11513
intro 11514
intro 11515
intro 11516
gen 11517
gen 11518
gen 11519
gen 11520
mp 629 11099 11521
intro 11522
mp 537 1752 1752
intro 11524
intro 11525
mp 545 1752 11526
intro 11527
dne 11528
mp 537 1752 11529
mp 543 1752 1752
intro 11531
intro 11532
mp 545 1752 11533
intro 11534
dne 11535
+ 589 17
= 11537 11140
imp 11538 89
all 11539
imp 11540 89
= 10346 17
imp 11542 89
all 11543
+ 596 117
+ 9791 132
= 11545 11546
imp 11547 89
all 11548
imp 11549 89
* 8 9759
+ 11551 117
= 11537 11552
spec 11548 8 1752
* 18 9786
+ 11555 132
= 6430 11556
* 5 9759
+ 11558 117
= 1 596
refl 589
law 11561
subst 11560 589 11559 1752 11562
* 17 9786
+ 11564 132
+ 11565 1
= 11566 11556
* 9786 5
= 1 11568
refl 10346
law 11570
subst 11569 10346 17 1752 11571
subst 1826 17 10346 11572 6939
+ 11565 11568
= 11574 1
* 1 5572
* 5 5572
+ 273 117
+ 11577 11578
+ 5 11579
+ 2810 11580
+ 11576 11581
+ 1 11582
= 1 11556
= 11556 1
+ 11577 273
+ 5 11586
+ 2810 11587
+ 11576 11588
+ 1 11589
+ 11590 117
* 272 589
* 5 11592
* 17 11592
+ 11594 6930
+ 17 11595
+ 1176 11596
+ 11593 11597
+ 5 11598
+ 11599 132
= 11600 1
+ 11589 117
+ 1 11602
+ 11598 132
+ 5 11604
= 11605 8
= 11604 1
+ 11588 117
+ 11576 11608
+ 11597 132
+ 11593 11610
+ 11593 1
= 11611 11612
= 11610 1
+ 11587 117
+ 2810 11615
+ 11596 132
+ 1176 11617
+ 1176 1
= 11618 11619
= 11617 1
+ 11586 117
+ 5 11622
+ 11595 132
+ 17 11624
= 11625 25
+ 11595 1
+ 6930 1
+ 11594 11628
= 11627 11629
* 589 596
* 117 11631
+ 11632 5
+ 11633 1
+ 11632 8
= 11634 11635
all 11636
spec 23 11577 1752
spec 11637 273 11638
spec 11630 117 11639
refl 11623
law 11641
subst 11626 11622 11579 11640 11642
+ 11596 1
+ 17 11627
= 11644 11645
+ 117 8
= 164 11647
all 11648
spec 23 5 1752
spec 11649 11586 11650
spec 11646 117 11651
subst 11621 11623 11580 11643 11652
refl 11616
law 11654
subst 11620 11615 11580 11653 11655
+ 11597 1
+ 1176 11644
= 11657 11658
+ 4921 5
+ 11660 1
+ 4921 8
= 11661 11662
all 11663
spec 23 2810 1752
spec 11664 11587 11665
spec 11659 117 11666
subst 11614 11616 11581 11656 11667
refl 11609
law 11669
subst 11613 11608 11581 11668 11670
+ 11598 1
+ 11593 11657
= 11672 11673
* 17 11631
+ 11675 5
+ 11676 1
+ 11675 8
= 11677 11678
all 11679
spec 23 11576 1752
spec 11680 11588 11681
spec 11674 117 11682
subst 11607 11609 11582 11671 11683
refl 11603
law 11685
subst 11606 11602 11582 11684 11686
+ 11599 1
+ 5 11672
= 11688 11689
spec 23 1 1752
spec 22 11589 11691
spec 11690 117 11692
subst 11601 11603 11583 11687 11693
= 11556 10517
= 11555 1
+ 5572 272
+ 51 11697
* 13 11698
+ 5 17
+ 11592 589
+ 51 11701
* 11700 11702
= 11703 1
+ 11576 2810
+ 1 11705
+ 11706 11587
+ 11593 1176
+ 5 11708
+ 11709 11596
= 11710 1
+ 11705 11587
+ 1 11712
+ 11708 11596
+ 5 11714
= 11715 8
+ 11708 1
+ 11593 11619
= 11717 11718
spec 11680 2810 11681
spec 11719 11587 11720
refl 11713
law 11722
subst 11716 11712 11589 11721 11723
+ 11709 1
+ 5 11717
= 11725 11726
spec 22 11705 11691
spec 11727 11587 11728
subst 11711 11713 11590 11724 11729
* 1 11698
* 5 11698
+ 11731 11732
* 5 11702
* 17 11702
+ 11734 11735
= 11736 1
+ 11706 11732
+ 11709 11735
= 11739 11725
= 11735 1
* 5 51
* 5 11697
+ 11742 11743
* 17 51
* 17 11701
+ 11745 11746
= 11747 1
+ 5 11743
+ 17 11746
= 11750 25
+ 11592 1
* 17 11752
+ 11594 70
= 11753 11754
* 117 8
+ 153 331
= 11756 11757
all 11758
spec 74 5 1752
spec 11759 5572 11760
spec 11755 272 11761
refl 11749
law 11763
subst 11751 11743 11586 11762 11764
+ 1 11746
= 11747 11766
refl 11744
law 11768
subst 11767 11742 5 6166 11769
subst 11748 11749 11587 11765 11770
* 17 309
+ 11745 70
= 11772 11773
spec 11759 51 11760
spec 11774 11697 11775
subst 11741 11744 11587 11771 11776
refl 11738
law 11778
subst 11740 11732 11587 11777 11779
+ 1 11735
= 11736 11781
= 11734 1
* 1 11697
+ 52 11784
* 5 11701
+ 11742 11786
= 11787 1
+ 1 11784
+ 5 11786
= 11790 8
* 5 11752
+ 11593 59
= 11792 11793
spec 74 1 1752
spec 73 5572 11795
spec 11794 272 11796
refl 11789
law 11798
subst 11791 11784 11705 11797 11799
+ 1 11786
= 11787 11801
spec 53 1 1752
refl 11785
law 11804
subst 11802 52 1 11803 11805
subst 11788 11789 11706 11800 11806
* 5 309
+ 11742 59
= 11808 11809
spec 73 51 11795
spec 11810 11697 11811
subst 11783 11785 11706 11807 11812
refl 11733
law 11814
subst 11782 11731 11706 11813 11815
subst 11737 11738 11707 11780 11816
* 11700 1
+ 59 70
= 11818 11819
spec 80 1 1752
spec 79 5 11821
spec 11820 11698 11822
subst 11704 11733 11707 11817 11823
subst 11704 11707 11590 11730 11824
* 13 9759
* 11700 9786
= 11827 11818
= 9786 1
+ 11697 51
+ 11701 51
= 11831 1
+ 51 272
+ 5572 11833
+ 11592 309
+ 51 11752
= 11835 11836
+ 11631 8
+ 11631 1
+ 5 11839
= 11838 11840
all 11841
spec 34 5572 1752
spec 11842 51 11843
spec 11837 272 11844
+ 5572 6473
+ 589 51
+ 11592 11847
= 11848 11752
+ 1 589
= 1535 11850
spec 15 272 1752
spec 11851 51 11852
refl 11846
law 11854
subst 11849 6473 11833 11853 11855
+ 11701 1
+ 11592 1535
= 11857 11858
+ 11631 5
+ 11860 1
= 11861 11838
all 11862
spec 23 5572 1752
spec 11863 272 11864
spec 11859 51 11865
subst 11832 11846 11834 11856 11866
subst 11832 11834 11698 11845 11867
s 11697
= 1 11831
+ 11697 0
s 11871
+ 11701 0
s 11873
= 11874 198
add0 11697
law 11876
refl 11872
law 11878
subst 11875 11871 11697 11877 11879
addS 11697 0
law 11881
subst 11832 11872 11869 11880 11882
refl 11830
law 11884
subst 11870 11830 11869 11883 11885
= 9786 198
= 9785 1
* 6459 272
* 11833 589
= 11890 1
+ 272 5572
spec 11851 5572 11852
+ 11225 5572
* 51 589
+ 11895 11592
+ 1 11592
= 11896 11897
spec 56 272 1752
refl 11894
law 11900
subst 11898 11225 272 11899 11901
* 11833 1
+ 55 1066
= 11903 11904
+ 51 5
* 11906 1
+ 55 59
= 11907 11908
all 11909
spec 80 51 1752
spec 11910 132 11911
spec 11905 272 11912
subst 11891 11894 11892 11902 11913
subst 11891 11892 11697 11893 11914
= 9785 3271
= 640 1
= 1 6473
= 6473 1
+ 132 0
s 11920
= 6091 198
add0 132
law 11923
refl 11921
law 11925
subst 11922 11920 132 11924 11926
addS 132 0
law 11928
subst 11919 11921 638 11927 11929
refl 6471
law 11931
subst 11918 6471 638 11930 11932
subst 11917 6471 6459 6476 11933
refl 9758
law 11935
subst 11916 638 6459 11934 11936
subst 11888 11889 11697 11915 11937
refl 9759
law 11939
subst 11887 9758 11697 11938 11940
subst 11829 11869 11830 11886 11941
subst 11829 11830 11698 11868 11942
refl 11826
law 11944
subst 11828 9759 11698 11943 11945
= 11555 9791
spec 11081 1 11082
refl 11551
law 11949
subst 11947 8 13 11948 11950
subst 11696 11826 11699 11946 11951
subst 11696 11699 11590 11825 11952
refl 11552
law 11954
subst 11695 11551 11590 11953 11955
subst 11585 11591 11583 11694 11956
subst 11584 11552 11583 11957 11955
+ 11580 11706
+ 6930 132
+ 11594 11960
+ 17 11961
+ 11962 11709
= 11963 1
+ 2810 11579
+ 11576 11965
+ 1 11966
+ 5 11967
+ 1176 11961
+ 11593 11969
+ 5 11970
+ 17 11971
= 11972 1
+ 5 11966
+ 1 11974
+ 17 11970
+ 5 11976
= 11977 8
= 11976 1
+ 5 11965
+ 11576 11980
+ 17 11969
+ 11593 11982
= 11983 11612
+ 17 11619
+ 1176 25
= 11985 11986
+ 5 118
= 11647 11988
all 11989
spec 34 5 1752
spec 11990 2810 11991
spec 11987 11579 11992
refl 11981
law 11994
subst 11984 11980 11581 11993 11995
+ 17 11612
+ 11593 25
= 11997 11998
spec 11990 11576 11991
spec 11999 11965 12000
subst 11979 11981 11582 11996 12001
refl 11975
law 12003
subst 11978 11974 11582 12002 12004
spec 11990 1 11991
spec 32 11966 12006
subst 11973 11975 11583 12005 12007
+ 11579 11706
+ 5 12009
+ 11961 11709
+ 17 12011
= 12012 25
= 12011 1
+ 2810 11578
+ 11576 12015
+ 1 12016
+ 11577 12017
+ 1176 11960
+ 11593 12019
+ 5 12020
+ 11594 12021
= 12022 1
+ 11577 12016
+ 1 12024
+ 11594 12020
+ 5 12026
= 12027 8
= 12026 1
+ 11577 12015
+ 11576 12030
+ 11594 12019
+ 11593 12032
= 12033 11612
+ 11594 11619
+ 11594 1
+ 1176 12036
= 12035 12037
+ 11632 1
+ 5 12039
= 11635 12040
all 12041
spec 34 11577 1752
spec 12042 2810 12043
spec 12038 11578 12044
refl 12031
law 12046
subst 12034 12030 11965 12045 12047
+ 11594 11612
+ 11593 12036
= 12049 12050
spec 12042 11576 12043
spec 12051 12015 12052
subst 12029 12031 11966 12048 12053
refl 12025
law 12055
subst 12028 12024 11966 12054 12056
+ 11594 8
+ 5 12036
= 12058 12059
spec 12042 1 12043
spec 12060 12016 12061
subst 12023 12025 11967 12057 12062
+ 11578 11706
+ 11577 12064
+ 11960 11709
+ 11594 12066
= 12067 12036
= 12066 1
+ 2810 117
+ 11576 12070
+ 1 12071
+ 273 12072
+ 1176 132
+ 11593 12074
+ 5 12075
+ 6930 12076
= 12077 1
+ 273 12071
+ 1 12079
+ 6930 12075
+ 5 12081
= 12082 8
= 12081 1
+ 273 12070
+ 11576 12085
+ 6930 12074
+ 11593 12087
= 12088 11612
+ 6930 11619
+ 1176 11628
= 12090 12091
+ 8003 8
+ 8003 1
+ 5 12094
= 12093 12095
all 12096
spec 34 273 1752
spec 12097 2810 12098
spec 12092 117 12099
refl 12086
law 12101
subst 12089 12085 12015 12100 12102
+ 6930 11612
+ 11593 11628
= 12104 12105
spec 12097 11576 12098
spec 12106 12070 12107
subst 12084 12086 12016 12103 12108
refl 12080
law 12110
subst 12083 12079 12016 12109 12111
+ 6930 8
+ 5 11628
= 12113 12114
spec 12097 1 12098
spec 12115 12071 12116
subst 12078 12080 12017 12112 12117
+ 117 11706
+ 273 12119
+ 132 11709
+ 6930 12121
= 12122 11628
= 12121 1
+ 117 11705
+ 1 12125
+ 132 11708
+ 5 12127
= 12128 8
= 12127 1
+ 117 2810
+ 11576 12131
+ 132 1176
+ 11593 12133
= 12134 11612
= 133 10517
spec 15 117 1752
spec 12136 2810 12137
refl 12132
law 12139
subst 12135 12131 12070 12138 12140
+ 132 11612
+ 11593 133
= 12142 12143
+ 272 8
+ 5 1072
= 12145 12146
all 12147
spec 34 117 1752
spec 12148 11576 12149
spec 12144 2810 12150
subst 12130 12132 12071 12141 12151
refl 12126
law 12153
subst 12129 12125 12071 12152 12154
spec 12148 1 12149
spec 6466 11705 12156
subst 12124 12126 12072 12155 12157
refl 12120
law 12159
subst 12123 12119 12072 12158 12160
+ 11960 1
+ 6930 133
= 12162 12163
+ 8003 5
+ 12165 1
= 12166 12093
all 12167
spec 23 273 1752
spec 12168 117 12169
spec 12164 11706 12170
subst 12069 12120 12073 12161 12171
subst 12069 12073 12017 12118 12172
refl 12065
law 12174
subst 12068 12064 12017 12173 12175
+ 11961 1
+ 11594 12162
= 12177 12178
spec 11637 11578 11638
spec 12179 11706 12180
subst 12014 12065 12018 12176 12181
subst 12014 12018 11967 12063 12182
refl 12010
law 12184
subst 12013 12009 11967 12183 12185
+ 11962 1
+ 17 12177
= 12187 12188
spec 11649 11579 11650
spec 12189 11706 12190
subst 11964 12010 11968 12186 12191
subst 11964 11968 11583 12008 12192
+ 11580 10346
+ 11962 11568
= 12195 12187
= 11568 1
* 11698 1
* 11702 5
= 12199 1
* 11697 1
+ 55 12201
* 11701 5
+ 238 12203
= 12204 1
+ 1 12201
+ 5 12203
= 12207 8
= 12203 1
+ 5618 1066
* 11592 5
+ 12211 7202
= 12212 1
+ 11576 1066
+ 11593 7202
= 12215 11612
= 1586 3271
spec 66 272 1752
spec 12217 1 12218
refl 12214
law 12220
subst 12216 1066 2810 12219 12221
+ 1 7202
= 12212 12223
= 12211 1
* 132 2810
* 272 1176
= 12227 1
* 2473 272
* 273 1
* 5 1066
= 12230 12231
spec 85 132 6340
spec 12232 272 12233
* 1460 272
* 5601 589
= 12236 3271
spec 3707 1 3708
refl 12235
law 12239
subst 12237 1460 2473 12238 12240
= 1 12236
spec 7206 1 7207
spec 5604 272 12243
subst 12242 12235 12226 12244 12240
subst 12228 12235 12229 12241 12245
subst 12228 12229 11576 12234 12246
* 272 7202
= 12248 1066
refl 5619
law 12250
subst 12249 1066 2810 12219 12251
* 11592 1
* 272 1586
= 12253 12254
spec 7206 272 7207
spec 12255 1 12256
subst 12225 5619 12226 12252 12257
subst 12225 12226 11576 12247 12258
refl 12210
law 12260
subst 12224 5618 11576 12259 12261
subst 12213 12214 11705 12222 12262
* 11701 1
+ 12253 1586
= 12264 12265
* 11860 1
* 11631 1
+ 12268 59
= 12267 12269
all 12270
spec 80 5572 1752
spec 12271 272 12272
spec 12266 1 12273
subst 12209 12210 11705 12263 12274
refl 12206
law 12276
subst 12208 12201 11705 12275 12277
+ 1 12203
= 12204 12279
spec 56 1 1752
refl 12202
law 12282
subst 12280 55 1 12281 12283
subst 12205 12206 11706 12278 12284
* 11702 1
+ 55 12264
= 12286 12287
spec 11910 11697 11911
spec 12288 1 12289
subst 12200 12202 11706 12285 12290
= 11568 64
subst 12292 9759 11698 11943 11571
subst 12197 12198 11706 12291 12293
refl 12194
law 12295
subst 12196 10346 11706 12294 12296
+ 1 11568
= 11574 12298
= 11565 1
= 11565 10517
= 11564 1
= 11564 70
refl 11558
law 12304
subst 12303 9759 11698 11943 12305
subst 12302 11732 11587 11777 12306
refl 11559
law 12308
subst 12301 11558 11587 12307 12309
subst 12300 11615 11580 11653 12310
+ 11559 10346
refl 12312
law 12313
subst 12299 11559 11580 12311 12314
subst 11575 12194 11959 12297 12315
subst 11575 11959 11583 12193 12316
subst 11575 11583 11552 11958 12317
subst 11567 10346 17 11573 12318
subst 11557 11559 589 11563 12319
mp 11553 11554 12320
intro 12321
mp 11550 1752 12322
intro 12323
gen 12324
mp 11544 1752 12325
intro 12326
dne 12327
mp 11541 1752 12328
intro 12329
gen 12330
mp 542 11536 12331
intro 12332
dne 12333
mp 556 11530 12334
intro 12335
intro 12336
intro 12337
gen 12338
gen 12339
gen 12340
gen 12341
gen 12342
mp 566 11523 12343
intro 12344
+ 5560 17
* 743 12346
+ 117 12347
= 12348 1
* 1 5578
* 1 3013
* 117 117
* 17 12352
* 1 12353
+ 17 3013
+ 5 12355
+ 12354 12356
+ 12351 12357
+ 12350 12358
+ 64 12359
* 5 12346
+ 12361 117
* 12362 638
+ 12363 17
= 1 12364
= 12364 1
+ 12354 12355
+ 12351 12367
+ 12350 12368
+ 64 12369
+ 12370 5
* 5 5562
* 132 132
* 117 12373
* 5 12374
+ 117 5568
+ 12375 12376
+ 5569 12377
+ 12372 12378
+ 3005 12379
+ 12380 17
= 12381 1
+ 12369 5
+ 64 12383
+ 12379 17
+ 3005 12385
+ 3005 1
= 12386 12387
= 12385 1
+ 12368 5
+ 12350 12390
+ 12378 17
+ 12372 12392
+ 12372 1
= 12393 12394
= 12392 1
+ 12367 5
+ 12351 12397
+ 12377 17
+ 5569 12399
+ 5569 1
= 12400 12401
= 12399 1
+ 12355 5
+ 12354 12404
+ 12376 17
+ 12375 12406
+ 12375 1
= 12407 12408
= 12406 1
+ 5 3013
+ 17 12411
+ 117 25
+ 17 118
= 12413 12414
spec 6467 5 6468
spec 12415 3013 12416
+ 3013 5
+ 17 12418
+ 5568 17
+ 117 12420
= 12421 118
+ 5568 1
+ 1 5568
= 12423 12424
spec 15 3013 1752
spec 12425 5 12426
refl 12419
law 12428
subst 12422 12418 12411 12427 12429
+ 12376 1
+ 117 12423
= 12431 12432
spec 6486 3013 6487
spec 12433 5 12434
subst 12410 12419 12412 12430 12435
subst 12410 12412 12356 12417 12436
refl 12405
law 12438
subst 12409 12404 12356 12437 12439
+ 12377 1
+ 12375 12431
= 12441 12442
* 272 272
* 132 12444
* 17 12445
+ 12446 5
+ 12447 1
+ 12446 8
= 12448 12449
all 12450
spec 23 12354 1752
spec 12451 12355 12452
spec 12443 5 12453
subst 12403 12405 12357 12440 12454
refl 12398
law 12456
subst 12402 12397 12357 12455 12457
+ 12378 1
+ 5569 12441
= 12459 12460
* 17 5572
+ 12462 5
+ 12463 1
+ 12462 8
= 12464 12465
all 12466
spec 23 12351 1752
spec 12467 12367 12468
spec 12461 5 12469
subst 12396 12398 12358 12458 12470
refl 12391
law 12472
subst 12395 12390 12358 12471 12473
+ 12379 1
+ 12372 12459
= 12475 12476
* 17 874
+ 12478 5
+ 12479 1
+ 12478 8
= 12480 12481
all 12482
spec 23 12350 1752
spec 12483 12368 12484
spec 12477 5 12485
subst 12389 12391 12359 12474 12486
refl 12384
law 12488
subst 12388 12383 12359 12487 12489
+ 12380 1
+ 3005 12475
= 12491 12492
+ 12418 1
+ 3013 8
= 12494 12495
all 12496
spec 23 64 1752
spec 12497 12369 12498
spec 12493 5 12499
subst 12382 12384 12360 12490 12500
= 12364 42
= 12363 1
+ 12351 17
+ 64 12504
* 12505 6403
+ 5569 117
+ 3005 12507
* 12508 6459
= 12509 1
+ 64 12350
+ 12511 12368
+ 3005 12372
+ 12513 1
+ 3005 12394
= 12514 12515
spec 12497 12350 12498
spec 12516 12368 12517
* 64 6403
* 12504 6403
+ 12519 12520
* 3005 6459
* 12507 6459
+ 12522 12523
= 12524 1
+ 12511 12520
+ 12513 12523
= 12527 12514
= 12523 1
+ 12351 12354
+ 12530 12355
+ 5569 12375
+ 12532 1
+ 5569 12408
= 12533 12534
spec 12467 12354 12468
spec 12535 12355 12536
* 12351 6403
* 17 6403
+ 12538 12539
* 5569 6459
* 117 6459
+ 12541 12542
= 12543 1
+ 12530 12539
+ 12532 12542
= 12546 12533
= 12542 1
+ 11745 3013
* 117 51
+ 12550 5568
= 12551 12424
spec 53 17 1752
refl 12549
law 12554
subst 12552 11745 17 12553 12555
* 117 309
+ 12550 331
= 12557 12558
* 132 8
+ 4941 1460
= 12560 12561
all 12562
spec 74 17 1752
spec 12563 51 12564
spec 12559 117 12565
subst 12548 12549 12355 12556 12566
refl 12545
law 12568
subst 12547 12539 12355 12567 12569
+ 1 12542
= 12543 12571
= 12541 1
* 12351 51
* 12351 117
+ 12574 12575
* 5569 51
* 5569 132
+ 12577 12578
= 12579 1
+ 12351 12575
+ 5569 12578
= 12582 12401
= 12578 1
* 3013 117
* 1 12585
* 5568 132
* 5 12587
= 12588 59
* 5568 1
* 117 1460
= 12590 12591
all 6351
spec 86 17 1752
spec 12593 117 12594
spec 12592 117 12595
refl 12586
law 12597
subst 12589 12585 12353 12596 12598
* 5569 1
* 5 12590
= 12600 12601
spec 85 3013 6340
spec 12602 117 12603
subst 12584 12586 12354 12599 12604
refl 12581
law 12606
subst 12583 12575 12354 12605 12607
+ 1 12578
= 12579 12609
spec 53 12351 1752
refl 12576
law 12612
subst 12610 12574 12351 12611 12613
subst 12580 12581 12530 12608 12614
* 5569 309
+ 12577 12600
= 12616 12617
* 12462 8
* 12462 5
* 12462 1
+ 12620 12621
= 12619 12622
all 12623
spec 74 12351 1752
spec 12624 51 12625
spec 12618 117 12626
subst 12573 12576 12530 12615 12627
refl 12540
law 12629
subst 12572 12538 12530 12628 12630
subst 12544 12545 12531 12570 12631
* 12507 1
+ 12600 331
= 12633 12634
* 12463 1
+ 12621 59
= 12636 12637
all 12638
spec 80 12351 1752
spec 12639 17 12640
spec 12635 6403 12641
subst 12529 12540 12531 12632 12642
subst 12529 12531 12368 12537 12643
refl 12526
law 12645
subst 12528 12520 12368 12644 12646
+ 1 12523
= 12524 12648
= 12522 1
* 64 51
* 64 117
+ 12651 12652
* 3005 51
* 3005 132
+ 12654 12655
= 12656 1
+ 64 12652
+ 3005 12655
= 12659 12387
* 3005 1
* 5 70
= 12661 12662
spec 85 5 6340
spec 12663 117 12664
refl 12658
law 12666
subst 12660 12652 12350 12665 12667
+ 1 12655
= 12656 12669
spec 53 64 1752
refl 12653
law 12672
subst 12670 12651 64 12671 12673
subst 12657 12658 12511 12668 12674
* 3005 309
+ 12654 12661
= 12676 12677
* 3013 8
* 3013 5
* 3013 1
+ 12680 12681
= 12679 12682
all 12683
spec 74 64 1752
spec 12684 51 12685
spec 12678 117 12686
subst 12650 12653 12511 12675 12687
refl 12521
law 12689
subst 12649 12519 12511 12688 12690
subst 12525 12526 12512 12647 12691
* 12508 1
+ 12661 12633
= 12693 12694
* 12418 1
+ 12681 59
= 12696 12697
all 12698
spec 80 64 1752
spec 12699 12504 12700
spec 12695 6403 12701
subst 12510 12521 12512 12692 12702
subst 12510 12512 12370 12518 12703
* 12505 376
* 12508 638
= 12706 12693
= 638 1
spec 12136 51 12137
= 1 6471
= 6471 1
= 11921 198
add0 117
law 12713
refl 6438
law 12715
subst 12712 6186 117 12714 12716
addS 117 0
law 12718
subst 12711 6438 376 12717 12719
refl 6434
law 12721
subst 12710 6434 376 12720 12722
subst 12708 6434 6403 12709 12723
refl 12705
law 12725
subst 12707 376 6403 12724 12726
* 1 638
= 12363 12728
= 12362 1
+ 64 12351
+ 12731 17
+ 3005 5569
+ 12733 1
+ 3005 12401
= 12734 12735
spec 12497 12351 12498
spec 12736 17 12737
= 12362 6430
= 12361 1
* 1 12411
* 5 25
+ 3005 59
= 12742 12743
spec 73 5 11795
spec 12744 3013 12745
= 12361 59
= 12346 1
= 12346 42
spec 5592 17 5593
refl 522
law 12751
subst 12749 426 3013 12750 12752
subst 12748 12418 12411 12427 12753
refl 525
law 12755
subst 12747 522 12411 12754 12756
subst 12740 12741 12731 12746 12757
refl 526
law 12759
subst 12739 525 12731 12758 12760
subst 12730 12732 12505 12738 12761
refl 527
law 12763
subst 12729 526 12505 12762 12764
subst 12503 12705 12506 12727 12765
subst 12503 12506 12370 12704 12766
refl 528
law 12768
subst 12502 527 12370 12767 12769
subst 12366 12371 12360 12501 12770
subst 12365 528 12360 12771 12769
+ 12354 12411
+ 12351 12773
+ 12350 12774
+ 64 12775
+ 17 12776
+ 17 5568
+ 12375 12778
+ 5569 12779
+ 12372 12780
+ 3005 12781
+ 117 12782
= 12783 1
+ 17 12775
+ 64 12785
+ 117 12781
+ 3005 12787
= 12788 12387
= 12787 1
+ 17 12774
+ 12350 12791
+ 117 12780
+ 12372 12793
= 12794 12394
= 12793 1
+ 17 12773
+ 12351 12797
+ 117 12779
+ 5569 12799
= 12800 12401
= 12799 1
+ 12354 12412
+ 117 12778
+ 12375 12804
= 12805 12408
refl 12803
law 12807
subst 12806 12412 12356 12417 12808
+ 117 12408
+ 12375 118
= 12810 12811
spec 6467 12354 6468
spec 12812 12411 12813
subst 12802 12803 12357 12809 12814
refl 12798
law 12816
subst 12801 12797 12357 12815 12817
+ 117 12401
+ 5569 118
= 12819 12820
spec 6467 12351 6468
spec 12821 12773 12822
subst 12796 12798 12358 12818 12823
refl 12792
law 12825
subst 12795 12791 12358 12824 12826
+ 117 12394
+ 12372 118
= 12828 12829
spec 6467 12350 6468
spec 12830 12774 12831
subst 12790 12792 12359 12827 12832
refl 12786
law 12834
subst 12789 12785 12359 12833 12835
+ 117 12387
+ 3005 118
= 12837 12838
spec 6467 64 6468
spec 12839 12775 12840
subst 12784 12786 12360 12836 12841
= 12348 118
= 12347 1
+ 1 988
+ 51 12845
* 12846 12411
+ 5 3001
+ 51 12848
* 12849 12778
= 12850 1
+ 12350 12530
+ 64 12852
+ 12411 12853
+ 12372 12532
+ 3005 12855
+ 12778 12856
= 12857 1
+ 12354 3013
+ 12351 12859
+ 12350 12860
+ 64 12861
+ 5 12862
+ 12375 5568
+ 5569 12864
+ 12372 12865
+ 3005 12866
+ 17 12867
= 12868 1
+ 5 12861
+ 64 12870
+ 17 12866
+ 3005 12872
= 12873 12387
= 12872 1
+ 5 12860
+ 12350 12876
+ 17 12865
+ 12372 12878
= 12879 12394
= 12878 1
+ 5 12859
+ 12351 12882
+ 17 12864
+ 5569 12884
= 12885 12401
+ 17 12408
+ 12375 25
= 12887 12888
spec 11990 12354 11991
spec 12889 3013 12890
refl 12883
law 12892
subst 12886 12882 12773 12891 12893
+ 17 12401
+ 5569 25
= 12895 12896
spec 11990 12351 11991
spec 12897 12859 12898
subst 12881 12883 12774 12894 12899
refl 12877
law 12901
subst 12880 12876 12774 12900 12902
+ 17 12394
+ 12372 25
= 12904 12905
spec 11990 12350 11991
spec 12906 12860 12907
subst 12875 12877 12775 12903 12908
refl 12871
law 12910
subst 12874 12870 12775 12909 12911
+ 17 12387
+ 3005 25
= 12913 12914
spec 11990 64 11991
spec 12915 12861 12916
subst 12869 12871 12776 12912 12917
+ 3013 12853
+ 5 12919
+ 5568 12856
+ 17 12921
= 12922 25
= 12921 1
+ 3013 12852
+ 64 12925
+ 5568 12855
+ 3005 12927
= 12928 12387
= 12927 1
+ 3013 12530
+ 12350 12931
+ 5568 12532
+ 12372 12933
= 12934 12394
= 12933 1
+ 3013 12354
+ 12351 12937
+ 5568 12375
+ 5569 12939
= 12940 12401
spec 12425 12354 12426
refl 12938
law 12943
subst 12941 12937 12859 12942 12944
+ 5568 12401
+ 5569 12423
= 12946 12947
+ 5572 8
+ 5572 1
+ 5 12950
= 12949 12951
all 12952
spec 34 3013 1752
spec 12953 12351 12954
spec 12948 12354 12955
subst 12936 12938 12860 12945 12956
refl 12932
law 12958
subst 12935 12931 12860 12957 12959
+ 5568 12394
+ 12372 12423
= 12961 12962
spec 12953 12350 12954
spec 12963 12530 12964
subst 12930 12932 12861 12960 12965
refl 12926
law 12967
subst 12929 12925 12861 12966 12968
+ 5568 12387
+ 3005 12423
= 12970 12971
spec 12953 64 12954
spec 12972 12852 12973
subst 12924 12926 12862 12969 12974
refl 12920
law 12976
subst 12923 12919 12862 12975 12977
+ 12778 1
+ 17 12423
= 12979 12980
spec 11649 3013 11650
spec 12981 12853 12982
subst 12858 12920 12863 12978 12983
subst 12858 12863 12776 12918 12984
* 51 12411
* 12845 12411
+ 12986 12987
* 51 12778
* 12848 12778
+ 12989 12990
= 12991 1
+ 12411 12987
+ 12778 12990
= 12994 12979
= 12990 1
+ 12350 12354
+ 12731 12997
+ 12372 12375
+ 12733 12999
= 13000 1
+ 12351 12997
+ 64 13002
+ 5569 12999
+ 3005 13004
= 13005 12387
+ 5569 12394
+ 12372 12401
= 13007 13008
+ 12462 1
+ 5 13010
= 12465 13011
all 13012
spec 34 12351 1752
spec 13013 12350 13014
spec 13009 12354 13015
refl 13003
law 13017
subst 13006 13002 12852 13016 13018
spec 12736 12997 12737
subst 13001 13003 12853 13019 13020
* 988 12411
+ 12741 13022
* 5 12778
* 3001 12778
+ 13024 13025
= 13026 1
+ 12731 13022
+ 12733 13025
= 13029 12734
= 13025 1
* 988 5
* 988 3013
+ 13032 13033
* 3001 17
* 3001 5568
+ 13035 13036
= 13037 1
+ 12350 13033
+ 12372 13036
= 13040 12394
= 13036 1
* 117 3013
* 1 13043
* 132 5568
* 5 13045
= 13046 59
= 13045 1
* 426 117
* 5560 132
= 13050 2473
refl 13049
law 13052
subst 13051 426 3013 12750 13053
= 1 13050
* 5560 1
* 132 331
= 13056 13057
spec 5605 17 5606
spec 13058 117 13059
subst 13055 13049 13043 13060 13053
subst 13048 13049 12585 13054 13061
subst 13048 12585 12353 12596 13062
refl 13044
law 13064
subst 13047 13043 12353 13063 13065
spec 6339 3013 6341
subst 13042 13044 12354 13066 13067
refl 13039
law 13069
subst 13041 13033 12354 13068 13070
+ 1 13036
= 13037 13072
= 13035 1
* 1 153
* 5 151
= 13076 59
refl 13075
law 13078
subst 13077 153 5578 5594 13079
spec 6339 5 6341
subst 13074 13075 12350 13080 13081
refl 13034
law 13083
subst 13073 13032 12350 13082 13084
subst 13038 13039 12997 13071 13085
* 3001 25
+ 13035 6337
= 13087 13088
* 3002 8
* 3002 5
* 3002 1
+ 13091 13092
= 13090 13093
all 13094
spec 74 988 1752
spec 13095 5 13096
spec 13089 3013 13097
subst 13031 13034 12997 13086 13098
refl 13028
law 13100
subst 13030 13022 12997 13099 13101
+ 1 13025
= 13026 13103
refl 13023
law 13105
subst 13104 12741 12731 12746 13106
subst 13027 13028 12998 13102 13107
* 12848 1
+ 59 6337
= 13109 13110
spec 79 988 11821
spec 13111 12411 13112
subst 12996 13023 12998 13108 13113
subst 12996 12998 12853 13021 13114
refl 12993
law 13116
subst 12995 12987 12853 13115 13117
+ 1 12990
= 12991 13119
= 12989 1
* 51 3013
+ 238 13122
* 51 5568
+ 7047 13124
= 13125 1
+ 5 13122
+ 17 13124
= 13128 25
spec 56 3013 1752
refl 13127
law 13131
subst 13129 13122 3013 13130 13132
+ 1 13124
= 13125 13134
spec 56 5 1752
refl 13123
law 13137
subst 13135 238 5 13136 13138
subst 13126 13127 12411 13133 13139
* 51 25
+ 7047 55
= 13141 13142
* 51 8
+ 238 55
= 13144 13145
all 13146
spec 74 51 1752
spec 13147 5 13148
spec 13143 3013 13149
subst 13121 13123 12411 13140 13150
refl 12988
law 13152
subst 13120 12986 12411 13151 13153
subst 12992 12993 12854 13118 13154
* 12849 1
+ 55 13109
= 13156 13157
spec 11910 12845 11911
spec 13158 12411 13159
subst 12851 12988 12854 13155 13160
subst 12851 12854 12776 12985 13161
* 12846 522
* 12849 12346
= 13164 13156
refl 13163
law 13166
subst 13165 522 12411 12754 13167
* 1 12346
= 12347 13169
= 743 1
+ 12845 51
+ 12848 51
= 13173 1
+ 51 988
+ 1 13175
+ 5 309
+ 51 8
= 13177 13178
spec 34 1 1752
spec 33 51 13180
spec 13179 988 13181
+ 988 51
+ 1 13183
+ 3001 51
+ 5 13185
= 13186 8
+ 3001 1
+ 1 3001
= 13188 13189
spec 15 988 1752
spec 13190 51 13191
refl 13184
law 13193
subst 13187 13183 13175 13192 13194
+ 12848 1
+ 5 13188
= 13196 13197
spec 22 988 11691
spec 13198 51 13199
subst 13174 13184 13176 13195 13200
subst 13174 13176 12846 13182 13201
s 12845
= 1 13173
+ 12845 0
s 13205
+ 12848 0
s 13207
= 13208 198
add0 12845
law 13210
refl 13206
law 13212
subst 13209 13205 12845 13211 13213
addS 12845 0
law 13215
subst 13174 13206 13203 13214 13216
refl 13172
law 13218
subst 13204 13172 13203 13217 13219
= 743 198
= 645 1
* 6403 1
* 6459 5
= 13224 1
+ 55 331
+ 238 4941
= 13227 1
+ 1 331
+ 5 4941
= 13230 8
refl 13229
law 13232
subst 13231 331 988 6344 13233
+ 1 4941
= 13227 13235
refl 13226
law 13237
subst 13236 55 1 12281 13238
subst 13228 13229 12845 13234 13239
* 6459 1
+ 55 1460
= 13241 13242
spec 11910 117 11911
spec 13243 1 13244
subst 13225 13226 12845 13240 13245
= 645 64
refl 381
law 13248
subst 13247 376 6403 12724 13249
subst 13222 13223 12845 13246 13250
refl 521
law 13252
subst 13221 381 12845 13251 13253
subst 13171 13203 13172 13220 13254
subst 13171 13172 12846 13202 13255
refl 523
law 13257
subst 13170 521 12846 13256 13258
subst 12844 13163 12847 13168 13259
subst 12844 12847 12776 13162 13260
refl 524
law 13262
subst 12843 523 12776 13261 13263
subst 12349 12777 12360 12842 13264
subst 12349 12360 528 12772 13265
gen 13266
gen 13267
gen 13268
gen 13269
mp 533 12345 13270
intro 13271
imp 500 11112
all 13273
imp 13274 89
all 13275
imp 13276 89
imp 209 13277
all 13278
spec 13278 1 1752
spec 97 1 1752
mp 97 13280 13281
intro 13282
imp 380 11112
all 13284
imp 13285 89
all 13286
imp 13287 89
imp 456 13288
imp 13278 13289
all 13290
= 7 0
imp 13292 89
all 13293
imp 13294 89
imp 13295 511
all 13296
imp 13297 89
all 13298
imp 13299 89
imp 102 13300
ind 13278
* 6 117
s 13303
* 13304 1
* 258 0
s 13306
= 13305 13307
imp 13308 89
all 13309
imp 13310 89
imp 13295 13311
all 13312
spec 13298 0 1752
spec 186 1 1752
imp 102 191
imp 256 13316
= 742 17
imp 13318 89
all 13319
imp 13320 89
imp 113 7690
imp 13321 13322
all 13323
spec 130 198 1752
spec 13324 0 13325
spec 13317 1 13326
mp 13295 13327 1752
spec 102 1 1752
mp 102 13328 13329
mp 185 13315 13330
intro 13331
dne 13332
intro 13333
gen 13334
mp 13313 13314 13335
intro 13336
intro 13337
mp 13301 13302 13338
spec 10305 5 10306
mp 107 13340 10308
mp 456 13341 1752
mp 209 1752 13342
= 7 638
imp 13344 89
all 13345
imp 13346 89
* 9786 17
s 13348
= 11122 13349
imp 13350 89
all 13351
imp 13352 89
imp 13347 13353
all 13354
imp 13355 89
all 13356
imp 13357 89
* 461 5
= 13359 11318
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
= 118 117
imp 13366 89
all 13367
imp 13368 89
* 591 5
= 13370 11329
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 11103 13377
imp 11257 13378
imp 9784 13379
imp 3741 13380
imp 7240 4136
imp 322 13382
all 13383
* 762 5
s 11354
= 13385 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 456 13393
imp 9911 13394
imp 13384 13395
imp 9830 13396
all 13397
= 309 596
imp 13399 89
all 13400
imp 13401 89
imp 441 4157
imp 322 13403
all 13404
* 795 5
* 9064 1
s 13407
= 13406 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 456 13415
imp 452 13416
imp 13405 13417
imp 13402 13418
all 13419
all 13420
spec 477 117 1752
spec 13421 17 13422
spec 13398 17 13423
spec 13381 5 13424
mp 437 13425 1752
mp 448 13426 1752
spec 97 17 1752
mp 13369 13427 13428
mp 817 13429 1752
= 7 640
imp 13431 89
all 13432
imp 13433 89
* 11459 17
s 13435
= 11491 13436
imp 13437 89
all 13438
imp 13439 89
imp 13434 13440
all 13441
imp 13442 89
all 13443
imp 13444 89
= 7 866
imp 13446 89
all 13447
imp 13448 89
* 10055 1
* 10086 17
s 13451
= 13450 13452
imp 13453 89
all 13454
imp 13455 89
imp 13449 13456
all 13457
imp 13458 89
all 13459
imp 13460 89
* 132 13436
+ 13462 17
* 11459 13463
s 13464
= 11491 13465
imp 13466 89
all 13467
imp 13468 89
imp 13434 13469
all 13470
* 17 11318
+ 13472 1
spec 13459 13473 1752
* 795 1
= 13475 5
imp 13476 89
all 13477
imp 13478 89
s 11568
* 11171 13480
* 117 13480
+ 13482 5
* 9786 13483
s 13484
= 1 13465
* 11459 1
s 13487
* 132 13488
+ 13489 1
* 11459 13490
s 13491
* 11461 13488
= 13492 13493
* 10086 1
s 13495
* 5 13496
+ 13497 1
* 10086 13498
s 13499
* 10086 5
s 13501
* 13502 13496
= 13500 13503
all 13504
spec 488 9786 1752
spec 13505 117 13506
spec 13494 5 13507
refl 13485
law 13509
subst 13486 13485 13481 13508 13510
imp 1960 89
* 11461 13436
= 11491 13513
imp 13514 89
all 13515
imp 13516 89
* 10086 272
s 13518
= 13475 13519
imp 13520 89
all 13521
imp 13522 89
* 13519 5
= 13475 13524
imp 13525 89
all 13526
imp 13527 89
imp 13523 13528
= 11411 17
imp 13530 89
all 13531
imp 13532 89
= 11411 69
imp 13534 89
all 13535
imp 13536 89
imp 13533 13537
all 13538
* 198 589
s 13540
spec 342 13541 1752
spec 13539 11171 13542
spec 13529 13480 13543
= 7 272
imp 13545 89
all 13546
imp 13547 89
= 13450 13519
imp 13549 89
all 13550
imp 13551 89
imp 11488 13552
spec 13553 1 1752
spec 214 132 11055
spec 345 1 1752
spec 344 132 13556
mp 13434 13557 1752
mp 4113 13555 13558
mp 13512 13559 1752
mp 13548 13554 13560
mp 11495 13544 13561
mp 13517 1752 13562
intro 13563
* 10086 117
s 13565
* 13519 13566
= 13450 13567
imp 13568 89
all 13569
imp 13570 89
subst 1725 1 132 1752 2977
* 866 767
s 13573
* 13574 1
= 13575 5
imp 13576 89
all 13577
imp 13578 89
* 13480 11171
= 1 13513
* 11461 1
* 1 11461
= 13582 13583
spec 66 11171 1752
spec 13584 13480 13585
refl 13481
law 13587
subst 13581 13481 13580 13586 13588
* 9034 1
= 13590 13436
imp 13591 89
all 13592
imp 13593 89
= 13575 13566
imp 13595 89
all 13596
imp 13597 89
* 13566 5
= 13575 13599
imp 13600 89
all 13601
imp 13602 89
imp 13598 13603
* 1388 800
s 13605
* 13606 1
= 13607 17
imp 13608 89
all 13609
imp 13610 89
= 13607 69
imp 13612 89
all 13613
imp 13614 89
imp 13611 13615
all 13616
spec 342 9005 1752
spec 13617 13480 13618
spec 13604 11171 13619
* 9005 17
= 13621 13480
spec 13592 17 1752
mp 13622 13623 1752
intro 13624
mp 13594 13620 13625
subst 13579 13580 13481 13589 13626
subst 13571 132 1 13572 13627
mp 13517 1752 13628
intro 13629
mp 13512 13564 13630
intro 13631
dne 13632
subst 13479 13481 13485 13511 13633
intro 13634
gen 13635
mp 13471 13474 13636
intro 13637
mp 13461 1752 13638
intro 13639
gen 13640
mp 13362 1752 13641
intro 13642
dne 13643
mp 13445 1752 13644
intro 13645
gen 13646
mp 13365 13430 13647
intro 13648
dne 13649
mp 13358 1752 13650
intro 13651
gen 13652
mp 13276 13343 13653
intro 13654
dne 13655
intro 13656
intro 13657
gen 13658
mp 13291 13339 13659
mp 13279 13283 13660
intro 13661
intro 13662
gen 13663
gen 13664
mp 520 13272 13665
intro 13666
s 153
* 17 13668
+ 13669 5
* 117 13670
s 13671
= 13672 1
* 17 17
* 5 13674
* 1 13675
+ 1131 3005
+ 13676 13677
+ 51 13678
s 426
* 13680 13668
= 1 13681
= 13681 1
+ 51 3005
+ 51 1131
* 13684 13685
+ 51 3013
+ 51 5578
* 13687 13688
= 13689 1
+ 13676 3005
+ 13685 13691
* 5 12353
+ 13693 3013
+ 13688 13694
= 13695 1
+ 1131 13691
+ 51 13697
+ 5578 13694
+ 51 13699
= 13700 309
+ 13693 1
+ 5578 13702
+ 5578 1
+ 13693 13704
= 13703 13705
+ 5562 8
+ 5562 1
+ 5 13708
= 13707 13709
all 13710
spec 34 1131 1752
spec 13711 13676 13712
spec 13706 3005 13713
refl 13698
law 13715
subst 13701 13697 13678 13714 13716
+ 13688 1
+ 51 13704
= 13718 13719
+ 11906 1
= 13721 13178
all 13722
spec 23 51 1752
spec 13723 1131 13724
spec 13720 13691 13725
subst 13696 13698 13679 13717 13726
* 51 13685
* 3005 13685
+ 13728 13729
* 51 13688
* 3013 13688
+ 13731 13732
= 13733 1
+ 13685 13729
+ 13688 13732
= 13736 13718
= 13732 1
+ 3005 13676
+ 3013 1
+ 1 3013
= 13740 13741
spec 15 3005 1752
spec 13742 13676 13743
* 3005 1131
+ 12654 13745
* 3013 51
* 3013 5578
+ 13747 13748
= 13749 1
+ 3005 13745
+ 3013 13748
= 13752 13740
= 13748 1
* 1 13674
* 5 13755
* 5 12352
* 17 13757
= 13758 1
* 64 13674
spec 12663 13674 12664
* 59 13674
* 69 12352
* 1 12352
= 13763 13764
= 70 1131
spec 66 5 1752
spec 13766 1 13767
refl 13762
law 13769
subst 13765 59 64 13768 13770
= 1 13763
spec 5586 1 5587
spec 84 13674 13773
subst 13772 13762 13756 13774 13770
subst 13759 13762 13760 13771 13775
subst 13759 13760 13676 13761 13776
* 17 1131
* 5 13778
* 117 5578
* 17 13780
= 13781 70
= 13780 1
* 1131 17
* 5578 1
* 5 331
= 13785 13786
spec 85 17 6340
spec 13787 17 13788
* 70 17
* 153 117
= 13791 988
spec 3007 1 3008
refl 13790
law 13794
subst 13792 70 1131 13793 13795
= 1 13791
spec 12593 1 12594
spec 5585 17 13798
subst 13797 13790 13778 13799 13795
subst 13783 13790 13784 13796 13800
subst 13783 13784 13755 13789 13801
refl 13779
law 13803
subst 13782 13778 13755 13802 13804
* 17 331
= 12681 13806
spec 5586 17 5587
spec 13807 1131 13808
subst 13754 13779 13756 13805 13809
subst 13754 13756 13676 13777 13810
refl 13751
law 13812
subst 13753 13745 13676 13811 13813
+ 1 13748
= 13749 13815
spec 53 3005 1752
refl 13746
law 13818
subst 13816 12654 3005 13817 13819
subst 13750 13751 13739 13814 13820
* 3013 309
+ 13747 12681
= 13822 13823
* 5568 8
+ 5571 12590
= 13825 13826
all 13827
spec 74 3005 1752
spec 13828 51 13829
spec 13824 1131 13830
subst 13738 13746 13739 13821 13831
subst 13738 13739 13691 13744 13832
refl 13735
law 13834
subst 13737 13729 13691 13833 13835
+ 1 13732
= 13733 13837
= 13731 1
* 51 51
* 51 1131
+ 13840 13841
* 51 5578
+ 13840 13843
= 13844 1
+ 51 13841
+ 51 13843
= 13847 309
spec 56 1131 1752
refl 13846
law 13850
subst 13848 13841 1131 13849 13851
+ 1 13843
= 13844 13853
spec 56 51 1752
refl 13842
law 13856
subst 13854 13840 51 13855 13857
subst 13845 13846 13685 13852 13858
* 51 309
+ 13840 55
= 13860 13861
spec 13147 51 13148
spec 13862 1131 13863
subst 13839 13842 13685 13859 13864
refl 13730
law 13866
subst 13838 13728 13685 13865 13867
subst 13734 13735 13692 13836 13868
* 13687 1
+ 55 12681
= 13870 13871
spec 11910 3005 11911
spec 13872 13685 13873
subst 13690 13730 13692 13869 13874
subst 13690 13692 13679 13727 13875
* 13684 479
* 13687 13668
= 13878 13870
= 13668 1
+ 1131 51
+ 1 5578
= 13704 13882
spec 15 1131 1752
spec 13883 51 13884
s 1131
+ 5578 51
= 1 13887
= 13887 1
+ 1131 0
s 13890
+ 5578 0
s 13892
= 13893 198
add0 1131
law 13895
refl 13891
law 13897
subst 13894 13890 1131 13896 13898
addS 1131 0
law 13900
subst 13889 13891 13886 13899 13901
refl 13881
law 13903
subst 13888 13881 13886 13902 13904
= 13668 198
refl 479
law 13907
subst 13906 70 1131 13793 13908
subst 13880 13886 13881 13905 13909
subst 13880 13881 13685 13885 13910
refl 13877
law 13912
subst 13879 479 13685 13911 13913
* 1 13668
= 13681 13915
= 13680 1
+ 3005 51
spec 13742 51 13743
s 3005
+ 3013 51
= 1 13921
= 13921 1
+ 3005 0
s 13924
+ 3013 0
s 13926
= 13927 198
add0 3005
law 13929
refl 13925
law 13931
subst 13928 13924 3005 13930 13932
addS 3005 0
law 13934
subst 13923 13925 13920 13933 13935
refl 13918
law 13937
subst 13922 13918 13920 13936 13938
= 13680 198
refl 484
law 13941
subst 13940 69 3005 3009 13942
subst 13917 13920 13918 13939 13943
subst 13917 13918 13684 13919 13944
refl 485
law 13946
subst 13916 484 13684 13945 13947
subst 13683 13877 13686 13914 13948
subst 13683 13686 13679 13876 13949
subst 13682 485 13679 13950 13947
+ 13678 51
+ 5578 3013
+ 13693 13953
+ 13954 51
= 13955 1
+ 51 13677
+ 13676 13957
+ 13693 309
+ 51 13702
= 13959 13960
* 17 12374
+ 13962 8
+ 13962 1
+ 5 13964
= 13963 13965
all 13966
spec 34 13676 1752
spec 13967 51 13968
spec 13961 13677 13969
+ 13677 51
+ 13676 13971
+ 13953 51
+ 13693 13973
= 13974 13702
= 13973 1
+ 1131 13684
+ 5578 309
= 13978 13719
spec 13711 51 13712
spec 13979 3005 13980
+ 1131 13918
+ 5578 13921
= 13983 13704
refl 13982
law 13985
subst 13984 13918 13684 13919 13986
+ 13953 1
+ 5578 13740
= 13988 13989
+ 5562 5
+ 13991 1
= 13992 13707
all 13993
spec 23 1131 1752
spec 13994 3005 13995
spec 13990 51 13996
subst 13976 13982 13977 13987 13997
subst 13976 13977 13957 13981 13998
refl 13972
law 14000
subst 13975 13971 13957 13999 14001
+ 13954 1
+ 13693 13988
= 14003 14004
+ 13962 5
+ 14006 1
= 14007 13963
all 14008
spec 23 13676 1752
spec 14009 13677 14010
spec 14005 51 14011
subst 13956 13972 13958 14002 14012
subst 13956 13958 13679 13970 14013
s 13678
= 1 13955
+ 13678 0
s 14017
+ 13954 0
s 14019
= 14020 198
add0 13678
law 14022
refl 14018
law 14024
subst 14021 14017 13678 14023 14025
addS 13678 0
law 14027
subst 13956 14018 14015 14026 14028
refl 13952
law 14030
subst 14016 13952 14015 14029 14031
= 13672 198
= 13671 1
* 1 3005
+ 14035 5
+ 1 14036
* 17 14037
* 5 3013
+ 14039 17
+ 5 14040
* 117 14041
= 14042 1
* 17 14036
+ 70 14044
* 117 14040
+ 153 14046
= 14047 1
+ 1131 14044
+ 5578 14046
= 14050 13704
= 14046 1
* 17 14035
+ 14053 69
* 117 14039
+ 14055 426
= 14056 1
+ 13676 69
+ 13693 426
= 14059 13702
refl 14058
law 14061
subst 14060 69 3005 3009 14062
+ 1 426
= 14056 14064
= 14055 1
* 17 3005
* 1 14067
* 5 13043
= 14069 59
= 13043 1
* 3005 17
spec 13807 17 13808
* 69 17
= 13049 988
refl 14074
law 14076
subst 14075 69 3005 3009 14077
= 1 13049
* 117 70
= 1350 14080
spec 12593 5 12594
spec 14081 17 14082
subst 14079 14074 14067 14083 14077
subst 14071 14074 14072 14078 14084
subst 14071 14072 13675 14073 14085
refl 14068
law 14087
subst 14070 14067 13675 14086 14088
* 1131 3005
spec 13787 3005 13788
* 70 3005
* 153 3013
= 14093 12351
refl 14092
law 14095
subst 14094 70 1131 13793 14096
= 1 14093
spec 5585 3005 13798
subst 14098 14092 14053 14099 14096
subst 14066 14092 14090 14097 14100
subst 14066 14090 14068 14091 14101
subst 14066 14068 13676 14089 14102
refl 14054
law 14104
subst 14065 14053 13676 14103 14105
subst 14057 14058 13691 14063 14106
+ 14039 1
* 117 14108
+ 14055 331
= 14109 14110
spec 12563 14035 12564
spec 14111 5 14112
subst 14052 14054 13691 14107 14113
refl 14049
law 14115
subst 14051 14044 13691 14114 14116
+ 1 14046
= 14047 14118
refl 14045
law 14120
subst 14119 70 1131 13793 14121
subst 14048 14049 13697 14117 14122
spec 12563 1 12564
spec 11758 14036 14124
subst 14043 14045 13697 14123 14125
subst 14043 13697 13678 13714 14126
= 13671 331
= 13670 1
+ 14036 1
+ 14040 5
= 14131 1
+ 14035 13
+ 14039 8
+ 5 14108
= 14134 14135
* 17 5568
+ 14137 8
+ 14137 1
+ 5 14139
= 14138 14140
all 14141
spec 34 14035 1752
spec 14142 1 14143
spec 14136 5 14144
+ 14035 8
+ 14039 18
= 14147 14108
refl 14146
law 14149
subst 14148 8 13 11948 14150
+ 14040 1
+ 14039 25
= 14152 14153
+ 14137 5
+ 14155 1
= 14156 14138
all 14157
spec 23 14035 1752
spec 14158 5 14159
spec 14154 1 14160
subst 14132 14146 14133 14151 14161
subst 14132 14133 14037 14145 14162
= 13670 13
= 13669 1
* 5 13685
* 17 13688
= 14167 1
+ 5 14035
spec 11081 14035 11082
* 5 1131
+ 11742 14171
* 17 5578
+ 11745 14173
= 14174 1
+ 5 14171
+ 17 14173
= 14177 25
= 14173 1
* 64 17
spec 12663 17 12664
* 59 17
* 69 117
= 14183 988
refl 14182
law 14185
subst 14184 59 64 13768 14186
= 1 14183
spec 84 17 13773
subst 14188 14182 14171 14189 14186
subst 14179 14182 14180 14187 14190
subst 14179 14180 14035 14181 14191
refl 14176
law 14193
subst 14178 14171 14035 14192 14194
+ 1 14173
= 14174 14196
refl 14172
law 14198
subst 14197 11742 5 6166 14199
subst 14175 14176 14169 14195 14200
spec 11774 1131 11775
subst 14168 14172 14169 14201 14202
subst 14168 14169 14036 14170 14203
= 13669 70
refl 480
law 14206
subst 14205 479 13685 13911 14207
subst 14165 14166 14036 14204 14208
refl 481
law 14210
subst 14164 480 14036 14209 14211
subst 14129 14130 14037 14163 14212
refl 482
law 14214
subst 14128 481 14037 14213 14215
subst 14034 14038 13678 14127 14216
refl 483
law 14218
subst 14033 482 13678 14217 14219
subst 13673 14015 13952 14032 14220
subst 13673 13952 13679 14014 14221
subst 13673 13679 485 13951 14222
gen 14223
gen 14224
gen 14225
mp 489 13667 14226
intro 14227
* 8383 5
* 9005 1
s 14230
= 14229 14231
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
= 58 272
imp 14239 89
all 14240
spec 9783 198 1752
spec 313 1 1752
mp 313 14242 14243
= 118 132
imp 14245 89
all 14246
imp 14247 89
imp 712 191
imp 9642 14249
spec 13324 17 13325
spec 14250 117 14251
+ 198 5
= 14253 17
spec 498 5 1752
+ 6 17
= 14256 1
+ 51 13
+ 173 5
= 1 14259
= 14259 1
+ 6401 5
= 14262 1
+ 51 18
= 14264 309
refl 13178
law 14266
subst 14265 8 13 11948 14267
+ 6401 1
+ 51 25
= 14269 14270
spec 13723 5 13724
spec 14271 1 14272
subst 14263 13178 14258 14268 14273
= 14259 13
= 173 1
+ 5 51
spec 11081 51 11082
= 1 6429
= 6429 1
+ 5 0
s 14281
= 6437 198
add0 5
law 14284
refl 14282
law 14286
subst 14283 14281 5 14285 14287
addS 5 0
law 14289
subst 14280 14282 6 14288 14290
refl 14277
law 14292
subst 14279 14277 6 14291 14293
subst 14276 14277 11906 14278 14294
refl 7
law 14296
subst 14275 6 11906 14295 14297
subst 14261 13721 14258 14274 14298
subst 14260 7 14258 14299 14297
+ 309 5
spec 13723 1 13724
spec 13722 5 14302
= 14256 42
= 6 1
+ 1 51
spec 15 1 1752
spec 14 51 14307
= 1 14277
= 14277 1
+ 1 0
s 14311
= 14282 198
add0 1
law 14314
refl 14312
law 14316
subst 14313 14311 1 14315 14317
addS 1 0
law 14319
subst 14310 14312 198 14318 14320
refl 14306
law 14322
subst 14309 14306 198 14321 14323
subst 14305 14306 309 14308 14324
refl 14253
law 14326
subst 14304 198 309 14325 14327
subst 14257 14301 14258 14303 14328
subst 14257 14258 7 14300 14329
subst 14257 7 17 1752 14330
mp 14254 14255 14331
intro 14332
mp 500 14252 14333
mp 14248 14334 1752
mp 11103 14244 14335
* 9933 5
s 13590
= 14337 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
* 8383 1
* 8382 8382
* 8382 14347
s 14348
= 14346 14349
imp 14350 89
all 14351
= 309 8382
imp 14353 89
all 14354
imp 14355 89
spec 424 457 1752
= 309 645
imp 14358 89
all 14359
imp 14360 89
imp 322 14361
imp 11265 14362
spec 329 173 1752
spec 14363 272 14364
mp 11261 14365 11296
mp 9830 14366 1752
mp 14356 14357 14367
* 640 767
s 14369
* 14370 5
s 13575
= 14371 14372
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
* 638 17
* 638 9932
* 14380 14381
+ 14382 5
* 9933 14383
= 14384 14338
imp 14385 89
all 14386
imp 14387 89
* 376 8382
* 3244 14389
+ 14390 1
spec 14377 14391 1752
* 8383 14391
* 9005 14390
s 14394
= 14393 14395
spec 14386 14390 1752
= 14384 1
* 8383 14390
+ 14399 14346
* 9933 14382
+ 14401 14337
= 14402 1
+ 14399 14349
* 9932 9932
* 9932 14405
s 14406
+ 14401 14407
= 14408 1
* 590 14390
s 14410
+ 14399 14411
* 8943 14382
s 14413
+ 14401 14414
= 14415 1
+ 8383 590
* 14417 14390
s 14418
+ 9933 8943
* 14420 14382
s 14421
* 1 14382
s 14423
= 14422 14424
= 1 9034
= 9034 1
+ 376 173
* 14428 589
s 14429
+ 638 376
* 14431 596
s 14432
= 14433 1
+ 8382 590
s 14435
= 1 14420
+ 9933 1
+ 9932 1
s 14439
= 14438 14440
spec 11 8382 1752
spec 14441 590 14442
refl 14417
law 14444
subst 14437 14417 14436 14443 14445
= 14433 198
* 14431 1
+ 648 381
= 14448 14449
+ 640 5
* 14451 1
+ 10531 59
= 14452 14453
all 14454
spec 80 376 1752
spec 14455 173 14456
spec 14450 589 14457
refl 14430
law 14459
subst 14447 14429 14435 14458 14460
subst 14434 14436 14417 14446 14461
s 3348
= 9034 14463
+ 376 17
s 14465
= 1 14431
addS 376 17
law 14468
refl 14428
law 14470
subst 14467 14428 14466 14469 14471
= 640 198
+ 638 117
= 1 14474
refl 14465
law 14476
subst 14475 14465 132 1752 14477
refl 638
law 14479
subst 14473 132 14465 14478 14480
subst 11917 14466 14428 14472 14481
refl 9005
law 14483
subst 14464 638 14428 14482 14484
subst 14427 14430 14417 14462 14485
subst 14426 9005 14417 14486 14484
refl 14419
law 14488
subst 14425 14417 9005 14487 14489
+ 14399 14410
s 14491
+ 14401 14413
s 14493
= 14494 198
= 1 14421
* 14420 1
* 9933 1
* 8943 1
+ 14498 14499
= 14497 14500
+ 14370 5
* 14502 1
* 14370 1
+ 14504 59
= 14503 14505
all 14506
spec 80 8383 1752
spec 14507 590 14508
spec 14501 14390 14509
refl 14418
law 14511
subst 14496 14418 14491 14510 14512
refl 14492
law 14514
subst 14495 14491 14418 14513 14515
addS 14399 14410
law 14517
subst 14416 14492 14419 14516 14518
subst 14416 14419 14395 14490 14519
+ 14401 198
= 14408 14521
= 1 14413
= 14413 1
* 173 3244
* 589 14389
* 14525 14526
* 596 14381
* 1 14528
= 14529 14406
* 376 14380
= 1 14531
= 14531 1
* 173 5
* 376 14534
* 376 17
* 638 14536
= 14537 648
refl 14535
law 14539
subst 14538 14534 589 1752 14540
+ 14039 5578
+ 3005 14542
+ 5 14543
= 1 14537
= 14537 1
+ 5 3005
* 6403 14547
* 6459 12355
= 14549 1
+ 14547 14542
+ 12355 1
+ 17 13740
= 14552 14553
spec 11649 3005 11650
spec 14554 14542 14555
* 51 14547
* 117 14547
+ 14557 14558
* 51 12355
* 132 12355
+ 14560 14561
= 14562 1
+ 14547 14558
+ 12355 14561
= 14565 14552
= 14561 1
+ 5578 14039
+ 1 5562
= 13708 14569
spec 15 5578 1752
spec 14570 14039 14571
* 117 3005
+ 153 14573
* 132 3013
+ 151 14575
= 14576 1
+ 5578 14573
+ 5562 14575
= 14579 13708
= 14575 1
* 5 426
* 17 5560
= 14583 70
refl 14582
law 14585
subst 14584 426 3013 12750 14586
* 5578 17
spec 5582 17 5588
* 153 17
* 151 117
= 14591 988
refl 14590
law 14593
subst 14592 153 5578 5594 14594
= 1 14591
spec 5600 17 5607
subst 14596 14590 14573 14597 14594
subst 14581 14590 14588 14595 14598
subst 14581 14588 14582 14589 14599
subst 14581 14582 14039 14587 14600
refl 14578
law 14602
subst 14580 14573 14039 14601 14603
+ 1 14575
= 14576 14605
refl 14574
law 14607
subst 14606 153 5578 5594 14608
subst 14577 14578 14568 14604 14609
* 132 25
+ 151 1460
= 14611 14612
* 272 8
+ 5601 1066
= 14614 14615
all 14616
spec 74 117 1752
spec 14617 5 14618
spec 14613 3005 14619
subst 14567 14574 14568 14610 14620
subst 14567 14568 14542 14572 14621
refl 14564
law 14623
subst 14566 14558 14542 14622 14624
+ 1 14561
= 14562 14626
= 14560 1
* 51 3005
+ 238 14629
+ 7047 13122
= 14631 1
+ 5 14629
+ 17 13122
= 14634 25
spec 56 3005 1752
refl 14633
law 14637
subst 14635 14629 3005 14636 14638
+ 1 13122
= 14631 14640
refl 14630
law 14642
subst 14641 238 5 13136 14643
subst 14632 14633 14547 14639 14644
spec 13143 3005 13149
subst 14628 14630 14547 14645 14646
refl 14559
law 14648
subst 14627 14557 14547 14647 14649
subst 14563 14564 14551 14625 14650
spec 13243 14547 13244
subst 14550 14559 14551 14651 14652
subst 14550 14551 14544 14556 14653
* 6403 14534
* 6459 14536
= 14656 13241
= 14536 1
* 6401 5
* 6403 17
= 14660 1
+ 238 69
+ 7047 426
= 14663 1
+ 5 69
+ 17 426
= 14666 25
refl 14665
law 14668
subst 14667 69 3005 3009 14669
= 14663 14064
refl 14662
law 14672
subst 14671 238 5 13136 14673
subst 14664 14665 14547 14670 14674
= 13223 13226
spec 11910 17 11911
spec 14676 5 14677
subst 14661 14662 14547 14675 14678
= 14536 1131
refl 14534
law 14681
subst 14680 173 6401 6449 14682
subst 14658 14659 14547 14679 14683
refl 14655
law 14685
subst 14657 14534 14547 14684 14686
* 1 14536
= 14537 14688
subst 14689 376 6403 12724 14540
subst 14546 14655 14548 14687 14690
subst 14546 14548 14544 14654 14691
subst 14545 14535 14544 14692 14540
+ 5 5578
* 6401 14694
+ 17 5562
* 6403 14696
= 14697 1
+ 3005 14039
+ 14694 14699
+ 3013 14137
+ 14696 14701
= 14702 1
+ 5578 14699
+ 5 14704
+ 5562 14701
+ 17 14706
= 14707 25
= 14706 1
+ 3005 14568
+ 5562 14137
+ 3013 14711
= 14712 13740
refl 14710
law 14714
subst 14713 14568 14542 14572 14715
+ 5562 13740
+ 3013 13708
= 14717 14718
+ 874 8
+ 874 1
+ 5 14721
= 14720 14722
all 14723
spec 34 5578 1752
spec 14724 3005 14725
spec 14719 14039 14726
subst 14709 14710 14543 14716 14727
refl 14705
law 14729
subst 14708 14704 14543 14728 14730
+ 14696 1
+ 17 13708
= 14732 14733
spec 11649 5578 11650
spec 14734 14699 14735
subst 14703 14705 14544 14731 14736
* 51 14694
* 17 14694
+ 14738 14739
* 51 14696
* 117 14696
+ 14741 14742
= 14743 1
+ 14694 14739
+ 14696 14742
= 14746 14732
= 14742 1
+ 69 14173
* 117 5562
+ 426 14750
= 14751 1
+ 3005 14173
+ 3013 14750
= 14754 13740
= 14750 1
* 3005 117
spec 13807 117 13808
* 426 132
= 14759 2473
refl 14183
law 14761
subst 14760 69 3005 3009 14762
= 1 14759
spec 14081 117 14082
subst 14764 14183 14173 14765 14762
subst 14756 14183 14757 14763 14766
subst 14756 14757 14039 14758 14767
refl 14753
law 14769
subst 14755 14173 14039 14768 14770
+ 1 14750
= 14751 14772
refl 14749
law 14774
subst 14773 69 3005 3009 14775
subst 14752 14753 14699 14771 14776
* 117 25
+ 426 331
= 14778 14779
spec 12563 5 12564
spec 14780 5578 14781
subst 14748 14749 14699 14777 14782
refl 14745
law 14784
subst 14747 14739 14699 14783 14785
+ 1 14742
= 14743 14787
= 14741 1
+ 238 13843
* 51 5562
+ 7047 14791
= 14792 1
+ 5 13843
+ 17 14791
= 14795 25
spec 56 5578 1752
refl 14794
law 14798
subst 14796 13843 5578 14797 14799
+ 1 14791
= 14792 14801
refl 14790
law 14803
subst 14802 238 5 13136 14804
subst 14793 14794 14694 14800 14805
spec 13143 5578 13149
subst 14789 14790 14694 14806 14807
refl 14740
law 14809
subst 14788 14738 14694 14808 14810
subst 14744 14745 14700 14786 14811
spec 14676 14694 14677
subst 14698 14740 14700 14812 14813
subst 14698 14700 14544 14737 14814
* 6401 3244
* 6403 14380
= 14817 13223
= 14380 1
* 6403 5
* 6459 17
= 14821 1
+ 238 153
+ 7047 151
= 14824 1
+ 5 153
+ 17 151
= 14827 25
refl 14826
law 14829
subst 14828 153 5578 5594 14830
+ 1 151
= 14824 14832
refl 14823
law 14834
subst 14833 238 5 13136 14835
subst 14825 14826 14694 14831 14836
spec 13243 5 13244
subst 14822 14823 14694 14837 14838
= 14380 1131
refl 3244
law 14841
subst 14840 376 6403 12724 14842
subst 14819 14820 14694 14839 14843
refl 14816
law 14845
subst 14818 3244 14694 14844 14846
* 1 14380
= 14531 14848
refl 14525
law 14850
subst 14849 173 6401 6449 14851
subst 14533 14816 14695 14847 14852
subst 14533 14695 14544 14815 14853
subst 14533 14544 14535 14693 14854
subst 14533 14535 8382 14541 14855
subst 14532 14525 8382 14856 14851
* 9932 1
= 14858 14406
= 1 14528
= 14528 1
* 589 376
* 14862 8382
* 596 638
* 14864 9932
* 1 9932
= 14865 14866
= 1806 3348
spec 66 589 1752
spec 14868 376 14869
refl 14863
law 14871
subst 14867 14862 8382 14870 14872
= 1 14865
* 14864 1
* 596 648
= 14875 14876
* 767 5
* 14878 1
* 767 59
= 14879 14880
all 14881
spec 86 589 1752
spec 14882 376 14883
spec 14877 8382 14884
subst 14874 14863 14526 14885 14872
subst 14861 14863 14347 14873 14886
refl 14526
law 14888
subst 14860 14526 14347 14887 14889
refl 14348
law 14891
subst 14859 14347 14526 14890 14892
subst 14530 8382 14525 14857 14893
* 14380 1
* 8943 14895
* 14531 1806
= 14896 14897
* 8989 59
* 645 1940
= 14899 14900
all 14901
* 7497 59
* 961 70
= 14903 14904
all 14905
all 14906
spec 432 173 1752
spec 14907 589 14908
spec 14902 3244 14909
spec 14898 14389 14910
subst 14524 14527 14348 14894 14911
refl 14410
law 14913
subst 14523 14410 14348 14912 14914
refl 14404
law 14916
subst 14522 14348 14410 14915 14917
subst 14409 14412 14395 14520 14918
+ 14401 1
= 14402 14920
refl 14400
law 14922
subst 14921 14346 14349 1752 14923
subst 14403 14404 14395 14919 14924
+ 14382 1
* 9933 14926
+ 14401 14498
= 14927 14928
* 14370 8
+ 14371 14504
= 14930 14931
all 14932
spec 74 8383 1752
spec 14933 14390 14934
spec 14929 1 14935
subst 14398 14400 14395 14925 14936
mp 14396 14397 14937
intro 14938
mp 14388 14392 14939
intro 14940
mp 14379 1752 14941
intro 14942
gen 14943
mp 14352 14368 14944
intro 14945
dne 14946
mp 14345 1752 14947
intro 14948
gen 14949
mp 14241 14336 14950
intro 14951
dne 14952
mp 14238 1752 14953
intro 14954
gen 14955
mp 455 1752 14956
intro 14957
dne 14958
intro 14959
intro 14960
intro 14961
intro 14962
gen 14963
gen 14964
gen 14965
gen 14966
mp 478 14228 14967
intro 14968
* 5560 69
= 14970 1
* 117 83
* 117 69
* 132 14973
= 14974 1
* 117 12662
* 151 153
= 1 14977
spec 5600 70 5607
refl 428
law 14980
subst 14978 428 14976 14979 14981
= 14974 1460
= 14973 1
* 17 153
= 1 14985
= 14985 1
= 14985 70
refl 12662
law 14989
subst 14988 70 1131 13793 14990
subst 14987 14171 14035 14192 14991
subst 14986 12662 14035 14992 14990
* 17 64
= 14573 1
* 1 69
= 14582 59
refl 14996
law 14998
subst 14997 69 3005 3009 14999
* 1131 5
spec 13787 5 13788
* 70 5
= 14590 1131
refl 15003
law 15005
subst 15004 70 1131 13793 15006
= 1 14590
spec 5585 5 13798
subst 15008 15003 14994 15009 15006
subst 14995 15003 15001 15007 15010
subst 14995 15001 14996 15002 15011
subst 14995 14996 14035 15000 15012
= 14973 331
refl 83
law 15015
subst 15014 59 64 13768 15016
subst 14984 14994 14035 15013 15017
subst 14984 14035 12662 14993 15018
refl 14972
law 15020
subst 14983 83 12662 15019 15021
subst 14975 14976 428 14982 15022
spec 13058 59 13059
subst 14971 14972 428 15023 15024
gen 15025
gen 15026
gen 15027
gen 15028
mp 433 14969 15029
intro 15030
spec 415 1 1752
mp 322 15032 1752
* 173 1
* 17 13674
s 15035
= 15034 15036
imp 15037 89
all 15038
imp 15039 89
s 59
* 6 15041
= 15042 419
spec 15038 15041 1752
s 64
* 198 15045
* 1 1
* 1 15047
s 15048
= 15046 15049
subst 1654 5 198 1752 3985
* 6 5
s 15052
* 8623 15053
= 15054 1
+ 15047 15048
+ 15047 15056
+ 15047 15057
+ 1 15058
+ 1 15059
+ 1 15060
+ 51 15061
+ 51 15062
* 198 198
* 198 15064
s 15065
* 6 6
* 6 15067
s 15068
= 1 15069
= 15069 1
+ 15062 51
+ 417 418
+ 417 15073
+ 417 15074
+ 5 15075
+ 5 15076
+ 5 15077
+ 51 15078
+ 15079 51
= 15080 1
+ 15061 51
+ 51 15082
+ 15078 51
+ 51 15084
= 15085 309
= 15084 1
+ 51 15060
+ 1 15088
spec 13179 15060 13181
+ 15060 51
+ 1 15091
+ 15077 51
+ 5 15093
= 15094 8
= 15093 1
+ 51 15059
+ 1 15097
spec 13179 15059 13181
+ 15059 51
+ 1 15100
+ 15076 51
+ 5 15102
= 15103 8
= 15102 1
+ 51 15058
+ 1 15106
spec 13179 15058 13181
+ 15058 51
+ 1 15109
+ 15075 51
+ 5 15111
= 15112 8
= 15111 1
+ 51 15057
+ 15047 15115
+ 417 309
+ 417 1
+ 51 15118
= 15117 15119
+ 13674 8
+ 13674 1
+ 5 15122
= 15121 15123
all 15124
spec 34 15047 1752
spec 15125 51 15126
spec 15120 15057 15127
+ 15057 51
+ 15047 15129
+ 15074 51
+ 417 15131
= 15132 15118
= 15131 1
+ 51 15056
+ 15047 15135
spec 15120 15056 15127
+ 15056 51
+ 15047 15138
+ 15073 51
+ 417 15140
= 15141 15118
= 15140 1
+ 51 15048
+ 15047 15144
spec 15120 15048 15127
+ 15048 51
+ 15047 15147
+ 418 51
+ 417 15149
= 15150 15118
+ 418 1
+ 1 418
= 15152 15153
spec 15 15048 1752
spec 15154 51 15155
refl 15148
law 15157
subst 15151 15147 15144 15156 15158
+ 15073 1
+ 417 15152
= 15160 15161
+ 13674 5
+ 15163 1
= 15164 15121
all 15165
spec 23 15047 1752
spec 15166 15048 15167
spec 15162 51 15168
subst 15143 15148 15145 15159 15169
subst 15143 15145 15135 15146 15170
refl 15139
law 15172
subst 15142 15138 15135 15171 15173
+ 15074 1
+ 417 15160
= 15175 15176
spec 15166 15056 15167
spec 15177 51 15178
subst 15134 15139 15136 15174 15179
subst 15134 15136 15115 15137 15180
refl 15130
law 15182
subst 15133 15129 15115 15181 15183
+ 15075 1
+ 417 15175
= 15185 15186
spec 15166 15057 15167
spec 15187 51 15188
subst 15114 15130 15116 15184 15189
subst 15114 15116 15106 15128 15190
refl 15110
law 15192
subst 15113 15109 15106 15191 15193
+ 15076 1
+ 5 15185
= 15195 15196
spec 22 15058 11691
spec 15197 51 15198
subst 15105 15110 15107 15194 15199
subst 15105 15107 15097 15108 15200
refl 15101
law 15202
subst 15104 15100 15097 15201 15203
+ 15077 1
+ 5 15195
= 15205 15206
spec 22 15059 11691
spec 15207 51 15208
subst 15096 15101 15098 15204 15209
subst 15096 15098 15088 15099 15210
refl 15092
law 15212
subst 15095 15091 15088 15211 15213
+ 15078 1
+ 5 15205
= 15215 15216
spec 22 15060 11691
spec 15217 51 15218
subst 15087 15092 15089 15214 15219
subst 15087 15089 15062 15090 15220
refl 15083
law 15222
subst 15086 15082 15062 15221 15223
+ 15079 1
+ 51 15215
= 15225 15226
spec 13723 15061 13724
spec 15227 51 15228
subst 15081 15083 15063 15224 15229
s 15062
= 1 15080
+ 15062 0
s 15233
+ 15079 0
s 15235
= 15236 198
add0 15062
law 15238
refl 15234
law 15240
subst 15237 15233 15062 15239 15241
addS 15062 0
law 15243
subst 15081 15234 15231 15242 15244
refl 15072
law 15246
subst 15232 15072 15231 15245 15247
= 15069 198
= 15068 1
+ 1 15047
+ 1 15251
+ 51 15252
* 309 15253
+ 5 417
+ 5 15255
+ 51 15256
* 11906 15257
= 15258 1
+ 1 15057
+ 15253 15260
+ 5 15074
+ 15257 15262
= 15263 1
+ 15252 15260
+ 51 15265
+ 15256 15262
+ 51 15267
= 15268 309
= 15267 1
+ 15251 15260
+ 1 15271
+ 15255 15262
+ 5 15273
= 15274 8
= 15273 1
+ 15047 15260
+ 1 15277
+ 417 15262
+ 5 15279
= 15280 8
+ 417 8
+ 5 15118
= 15282 15283
spec 15125 1 15126
spec 15284 15057 15285
refl 15278
law 15287
subst 15281 15277 15059 15286 15288
+ 15255 1
= 15290 15283
spec 22 15047 11691
spec 15291 15260 15292
subst 15276 15278 15060 15289 15293
refl 15272
law 15295
subst 15275 15271 15060 15294 15296
+ 15256 1
+ 5 15290
= 15298 15299
spec 22 15251 11691
spec 15300 15260 15301
subst 15270 15272 15061 15297 15302
refl 15266
law 15304
subst 15269 15265 15061 15303 15305
+ 15257 1
+ 51 15298
= 15307 15308
spec 13723 15252 13724
spec 15309 15260 15310
subst 15264 15266 15062 15306 15311
* 51 15253
* 1 15253
+ 15313 15314
* 51 15257
* 5 15257
+ 15316 15317
= 15318 1
+ 15253 15314
+ 15257 15317
= 15321 15307
= 15317 1
* 1 15252
+ 52 15324
* 5 15256
+ 11742 15326
= 15327 1
+ 1 15324
+ 5 15326
= 15330 8
= 15326 1
* 1 15251
+ 15047 15333
* 5 15255
+ 417 15335
= 15336 15118
* 5 8
+ 417 59
= 15338 15339
spec 73 1 11795
spec 15340 15047 15341
refl 15334
law 15343
subst 15337 15333 15056 15342 15344
spec 15340 15251 15341
subst 15332 15334 15057 15345 15346
refl 15329
law 15348
subst 15331 15324 15057 15347 15349
+ 1 15326
= 15327 15351
refl 15325
law 15353
subst 15352 52 1 11803 15354
subst 15328 15329 15260 15350 15355
spec 11810 15252 11811
subst 15323 15325 15260 15356 15357
refl 15320
law 15359
subst 15322 15314 15260 15358 15360
+ 1 15317
= 15318 15362
= 15316 1
* 51 15252
+ 13840 15365
* 51 15256
+ 13840 15367
= 15368 1
+ 51 15365
+ 51 15367
= 15371 309
= 15367 1
* 51 15251
+ 55 15374
* 51 15255
+ 238 15376
= 15377 1
+ 1 15374
+ 5 15376
= 15380 8
= 15376 1
* 51 15047
+ 55 15383
* 51 417
+ 238 15385
= 15386 1
+ 1 15383
+ 5 15385
= 15389 8
spec 56 15047 1752
refl 15388
law 15392
subst 15390 15383 15047 15391 15393
+ 1 15385
= 15386 15395
refl 15384
law 15397
subst 15396 55 1 12281 15398
subst 15387 15388 15251 15394 15399
spec 13147 1 13148
spec 13146 15047 15401
subst 15382 15384 15251 15400 15402
refl 15379
law 15404
subst 15381 15374 15251 15403 15405
+ 1 15376
= 15377 15407
refl 15375
law 15409
subst 15408 55 1 12281 15410
subst 15378 15379 15252 15406 15411
spec 13146 15251 15401
subst 15373 15375 15252 15412 15413
refl 15370
law 15415
subst 15372 15365 15252 15414 15416
+ 1 15367
= 15368 15418
refl 15366
law 15420
subst 15419 13840 51 13855 15421
subst 15369 15370 15253 15417 15422
spec 13862 15252 13863
subst 15364 15366 15253 15423 15424
refl 15315
law 15426
subst 15363 15313 15253 15425 15427
subst 15319 15320 15261 15361 15428
spec 11910 1 11911
spec 11909 15253 15430
subst 15259 15315 15261 15429 15431
subst 15259 15261 15062 15312 15432
* 309 15064
* 11906 15067
= 15435 11907
= 15067 1
* 309 309
* 11906 11906
= 15439 1
+ 309 15251
spec 13722 15251 14302
* 1 309
+ 13860 15443
* 51 11906
* 5 11906
+ 15445 15446
= 15447 1
+ 309 15443
+ 11906 15446
= 15450 13721
= 15446 1
+ 52 15047
+ 11742 417
+ 1 417
= 15454 15455
refl 15453
law 15457
subst 15456 52 1 11803 15458
spec 11810 1 11811
subst 15452 15453 15251 15459 15460
refl 15449
law 15462
subst 15451 15443 15251 15461 15463
+ 1 15446
= 15447 15465
= 15445 1
+ 13840 238
= 15468 1
+ 51 55
+ 51 238
= 15471 309
refl 15470
law 15473
subst 15472 55 1 12281 15474
+ 1 238
= 15468 15476
refl 13861
law 15478
subst 15477 13840 51 13855 15479
subst 15469 15470 309 15475 15480
spec 13862 1 13863
subst 15467 13861 309 15481 15482
refl 15444
law 15484
subst 15466 13860 309 15483 15485
subst 15448 15449 15441 15464 15486
spec 11909 309 15430
subst 15440 15444 15441 15487 15488
subst 15440 15441 15253 15442 15489
* 309 198
* 11906 6
= 15492 11907
refl 15491
law 15494
subst 15493 198 309 14325 15495
* 1 6
= 15067 15497
refl 15064
law 15499
subst 15498 198 309 14325 15500
subst 15437 15491 15438 15496 15501
subst 15437 15438 15253 15490 15502
refl 15434
law 15504
subst 15436 15064 15253 15503 15505
* 1 15067
= 15068 15507
refl 15065
law 15509
subst 15508 198 309 14325 15510
subst 15250 15434 15254 15506 15511
subst 15250 15254 15062 15433 15512
refl 15066
law 15514
subst 15249 15065 15062 15513 15515
subst 15071 15231 15072 15248 15516
subst 15071 15072 15063 15230 15517
subst 15070 15066 15063 15518 15515
+ 51 309
+ 51 15251
* 15520 15521
+ 51 11906
+ 51 15255
* 15523 15524
= 15525 1
+ 1 15260
+ 51 15527
+ 15521 15528
+ 5 15262
+ 51 15530
+ 15524 15531
= 15532 1
+ 15251 15528
+ 51 15534
+ 15255 15531
+ 51 15536
= 15537 309
= 15536 1
+ 15047 15528
+ 1 15540
+ 417 15531
+ 5 15542
= 15543 8
= 15542 1
+ 15047 15527
+ 51 15546
+ 417 15530
+ 51 15548
= 15549 309
= 15548 1
spec 15284 15260 15285
subst 15551 15278 15060 15289 15552
refl 15547
law 15554
subst 15550 15546 15060 15553 15555
spec 15120 15527 15127
subst 15545 15547 15088 15556 15557
refl 15541
law 15559
subst 15544 15540 15088 15558 15560
spec 15291 15528 15292
subst 15539 15541 15089 15561 15562
subst 15539 15089 15062 15090 15563
refl 15535
law 15565
subst 15538 15534 15062 15564 15566
+ 15524 1
+ 51 15290
= 15568 15569
spec 13723 15251 13724
spec 15570 15528 15571
subst 15533 15535 15063 15567 15572
* 51 15521
* 309 15521
+ 15574 15575
* 51 15524
* 11906 15524
+ 15577 15578
= 15579 1
+ 15521 15575
+ 15524 15578
= 15582 15568
= 15578 1
+ 1 15056
+ 15521 15585
+ 5 15073
+ 15524 15587
= 15588 1
+ 15251 15585
+ 51 15590
+ 15255 15587
+ 51 15592
= 15593 309
= 15592 1
+ 15047 15585
+ 1 15596
+ 417 15587
+ 5 15598
= 15599 8
spec 15284 15056 15285
refl 15597
law 15602
subst 15600 15596 15260 15601 15603
spec 15291 15585 15292
subst 15595 15597 15527 15604 15605
refl 15591
law 15607
subst 15594 15590 15527 15606 15608
spec 15570 15585 15571
subst 15589 15591 15528 15609 15610
* 1 15521
+ 15574 15612
* 5 15524
+ 15577 15614
= 15615 1
+ 15521 15612
+ 15524 15614
= 15618 15568
= 15614 1
+ 52 15333
+ 11742 15335
= 15622 1
+ 1 15333
+ 5 15335
= 15625 8
refl 15624
law 15627
subst 15626 15333 15056 15342 15628
+ 1 15335
= 15622 15630
refl 15621
law 15632
subst 15631 52 1 11803 15633
subst 15623 15624 15585 15629 15634
spec 11810 15251 11811
subst 15620 15621 15585 15635 15636
refl 15617
law 15638
subst 15619 15612 15585 15637 15639
+ 1 15614
= 15615 15641
= 15577 1
+ 13840 15374
+ 13840 15376
= 15645 1
+ 51 15374
+ 51 15376
= 15648 309
refl 15647
law 15650
subst 15649 15374 15251 15403 15651
= 15645 15407
refl 15644
law 15654
subst 15653 13840 51 13855 15655
subst 15646 15647 15521 15652 15656
spec 13862 15251 13863
subst 15643 15644 15521 15657 15658
refl 15613
law 15660
subst 15642 15574 15521 15659 15661
subst 15616 15617 15586 15640 15662
spec 11909 15521 15430
subst 15584 15613 15586 15663 15664
subst 15584 15586 15528 15611 15665
refl 15581
law 15667
subst 15583 15575 15528 15666 15668
+ 1 15578
= 15579 15670
refl 15576
law 15672
subst 15671 15574 15521 15659 15673
subst 15580 15581 15529 15669 15674
* 15523 1
+ 55 11907
= 15676 15677
spec 11910 309 11911
spec 15678 15521 15679
subst 15526 15576 15529 15675 15680
subst 15526 15529 15063 15573 15681
* 198 1
s 15683
* 15520 15684
* 15523 15053
= 15686 15676
= 15053 1
+ 15251 51
+ 15255 51
= 15690 1
+ 51 15047
+ 1 15692
spec 13179 15047 13181
+ 15047 51
+ 1 15695
+ 417 51
+ 5 15697
= 15698 8
= 15118 15455
spec 15 15047 1752
spec 15700 51 15701
refl 15696
law 15703
subst 15699 15695 15692 15702 15704
spec 15291 51 15292
subst 15691 15696 15693 15705 15706
subst 15691 15693 15521 15694 15707
s 15251
= 1 15690
+ 15251 0
s 15711
+ 15255 0
s 15713
= 15714 198
add0 15251
law 15716
refl 15712
law 15718
subst 15715 15711 15251 15717 15719
addS 15251 0
law 15721
subst 15691 15712 15709 15720 15722
refl 15689
law 15724
subst 15710 15689 15709 15723 15725
= 15053 198
= 15052 1
* 309 1
* 11906 5
= 15730 1
+ 55 15047
+ 238 417
= 15733 15455
refl 15732
law 15735
subst 15734 55 1 12281 15736
spec 11909 1 15430
subst 15731 15732 15251 15737 15738
= 15052 64
refl 15683
law 15741
subst 15740 198 309 14325 15742
subst 15728 15729 15251 15739 15743
refl 15684
law 15745
subst 15727 15683 15251 15744 15746
subst 15688 15709 15689 15726 15747
subst 15688 15689 15521 15708 15748
refl 15685
law 15750
subst 15687 15684 15521 15749 15751
* 1 15053
= 15054 15753
s 198
= 8623 1
+ 309 51
+ 11906 51
= 15758 1
+ 51 14306
+ 51 14277
= 15761 309
refl 15760
law 15763
subst 15762 14306 309 14308 15764
spec 13722 51 14302
subst 15759 15760 15520 15765 15766
s 309
= 1 15758
+ 309 0
s 15770
+ 11906 0
s 15772
= 15773 198
add0 309
law 15775
refl 15771
law 15777
subst 15774 15770 309 15776 15778
addS 309 0
law 15780
subst 15759 15771 15768 15779 15781
refl 15757
law 15783
subst 15769 15757 15768 15782 15784
= 8623 198
refl 15755
law 15787
subst 15786 198 309 14325 15788
subst 15756 15768 15757 15785 15789
subst 15756 15757 15520 15767 15790
* 15755 15684
refl 15792
law 15793
subst 15754 15755 15520 15791 15794
subst 15055 15685 15522 15752 15795
subst 15055 15522 15063 15682 15796
subst 15055 15063 15066 15519 15797
subst 15050 198 5 15051 15798
mp 15043 15044 15799
intro 15800
mp 15040 1752 15801
intro 15802
gen 15803
mp 201 15033 15804
intro 15805
dne 15806
intro 15807
gen 15808
mp 425 15031 15809
intro 15810
mp 322 2749 1752
mp 2745 15812 2978
intro 15813
mp 197 2744 15814
intro 15815
gen 15816
mp 416 15811 15817
intro 15818
imp 403 89
all 15820
= 10326 17
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 693 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
* 198 5
spec 393 15832 1752
spec 15831 17 15833
imp 701 89
all 15835
imp 15836 89
spec 15835 1 1752
imp 10333 701
* 458 1
+ 15840 5
= 15841 589
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 8107 15846
imp 15847 89
imp 15848 8116
all 15849
= 396 596
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
imp 262 15855
imp 15856 89
= 596 264
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 262 15862
imp 15863 89
imp 15857 15864
all 15865
all 15866
spec 407 117 1752
spec 15867 17 15868
spec 15850 5 15869
spec 15839 1 15870
mp 403 15871 1752
mp 271 15838 15872
intro 15873
mp 15837 1752 15874
intro 15875
gen 15876
mp 15821 15834 15877
intro 15878
dne 15879
gen 15880
gen 15881
gen 15882
mp 414 15819 15883
intro 15884
mp 402 1752 10472
intro 15886
dne 15887
mp 262 1752 15888
mp 400 1752 1752
intro 15890
intro 15891
mp 402 1752 15892
intro 15893
dne 15894
spec 541 1 1752
= 1 10485
subst 15897 396 132 1752 10493
subst 4952 396 264 10494 15898
mp 265 15896 15899
intro 15900
mp 543 1752 15901
intro 15902
gen 15903
mp 399 15895 15904
intro 15905
dne 15906
mp 268 15889 15907
intro 15908
intro 15909
gen 15910
gen 15911
gen 15912
gen 15913
mp 408 15885 15914
intro 15915
= 382 173
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
imp 380 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 392 15926
all 15927
= 7 173
imp 15929 89
all 15930
imp 15931 89
+ 15034 5
= 15933 0
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 15932 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
ind 392
+ 58 0
= 15945 0
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 313 15950
imp 15951 89
spec 15941 0 1752
mp 313 1752 14243
* 198 0
+ 15955 0
= 15956 0
spec 15947 0 1752
* 6 0
+ 15959 0
= 15960 1
mul0 198
law 15962
add0 15955
law 15964
subst 15961 15955 0 15963 15965
mp 15957 15958 15966
intro 15967
mp 15949 15954 15968
intro 15969
mp 15952 15953 15970
intro 15971
mp 15943 15944 15972
+ 648 5
= 15974 376
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 13347 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
mp 386 1752 1752
intro 15985
intro 15986
mp 388 1752 15987
intro 15988
dne 15989
+ 10531 5
= 15991 638
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 13434 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
= 6 376
imp 16002 89
= 8321 638
imp 16004 89
all 16005
imp 16006 89
+ 648 173
= 16008 376
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
imp 16007 16013
imp 16014 89
spec 15999 6 1752
imp 14276 89
= 8326 5
imp 16018 89
all 16019
imp 16020 89
imp 16017 16021
imp 7690 16022
spec 215 6 1752
spec 16023 376 16024
mp 9663 16025 1752
mp 16003 16026 1752
mp 16007 1752 16027
+ 381 6
= 16029 173
spec 16010 1 1752
+ 645 173
= 16032 1
s 382
s 10515
= 16035 198
refl 16034
law 16037
subst 16036 382 17 1752 16038
addS 381 5
law 16040
subst 16033 16034 173 16039 16041
mp 16030 16031 16042
intro 16043
mp 16012 16028 16044
intro 16045
mp 16015 16016 16046
intro 16047
mp 16001 1752 16048
intro 16049
+ 648 0
= 16051 376
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 11265 16056
imp 16057 89
spec 15999 0 1752
spec 313 117 1752
mp 11265 1752 16060
* 376 198
+ 16062 0
= 16063 173
spec 16053 198 1752
+ 10958 0
= 16066 1
+ 381 376
= 10799 1
+ 64 1
+ 64 173
= 16070 16071
= 1 638
= 1 173
refl 6
law 16075
subst 16074 6 376 1752 16076
refl 376
law 16078
subst 16073 376 6 16077 16079
+ 58 6
refl 16081
law 16082
subst 16072 6 376 16080 16083
subst 16069 16029 173 16042 16084
mulS 376 1
law 16086
add0 16062
law 16088
subst 16067 16062 16068 16087 16089
subst 16067 16068 173 16085 16090
mp 16064 16065 16091
intro 16092
mp 16055 16061 16093
intro 16094
mp 16058 16059 16095
intro 16096
mp 16001 1752 16097
intro 16098
mp 16003 16050 16099
intro 16100
dne 16101
mp 16001 1752 16102
intro 16103
gen 16104
mp 385 15990 16105
intro 16106
dne 16107
intro 16108
mp 388 1752 10689
intro 16110
dne 16111
mp 380 16109 16112
mp 15984 1752 16113
intro 16114
gen 16115
mp 391 1752 16116
intro 16117
dne 16118
intro 16119
gen 16120
mp 15928 15973 16121
gen 16122
mp 394 15916 16123
intro 16124
= 8 376
imp 16126 89
all 16127
imp 16128 89
imp 16129 361
imp 322 16130
all 16131
imp 16132 365
imp 16133 89
imp 16134 89
imp 322 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 373 16140
all 16141
imp 221 89
all 16143
imp 16144 89
imp 16145 361
imp 322 16146
all 16147
imp 16148 205
imp 16149 89
imp 16150 89
imp 322 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
ind 373
= 59 173
imp 16158 89
all 16159
imp 16160 89
imp 16145 16161
imp 322 16162
all 16163
imp 107 89
imp 16164 16165
imp 16166 89
imp 16167 89
imp 313 16168
imp 16169 89
spec 16154 198 1752
= 309 0
imp 16172 89
all 16173
imp 16174 89
spec 186 0 1752
imp 113 322
imp 318 16177
all 16178
spec 130 51 1752
spec 16179 1 16180
spec 16178 0 16181
mp 322 16182 1752
mp 16145 16183 1752
mp 16175 16176 16184
intro 16185
dne 16186
intro 16187
intro 16188
gen 16189
mp 16164 1752 16190
mp 107 16191 10308
intro 16192
mp 16167 15954 16193
intro 16194
mp 16170 16171 16195
intro 16196
mp 16156 16157 16197
= 8 638
imp 16199 89
all 16200
imp 16201 89
imp 16202 361
imp 322 16203
all 16204
imp 712 89
imp 16205 16206
imp 16207 89
imp 16208 89
imp 322 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
* 5 173
= 309 16215
imp 16216 89
all 16217
imp 16218 89
* 17 376
= 59 16220
imp 16221 89
all 16222
imp 16223 89
imp 16129 16224
imp 322 16225
all 16226
= 118 16215
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 16227 16232
imp 16233 89
imp 16234 89
imp 16219 16235
imp 16236 89
spec 16212 15497 1752
= 309 173
imp 16239 89
all 16240
imp 16241 89
spec 328 6 3987
mp 322 16243 1752
spec 313 5 1752
mp 16242 16244 16245
mp 16219 1752 16246
imp 16074 89
= 70 117
imp 16249 89
all 16250
imp 16251 89
= 70 153
imp 16253 89
all 16254
imp 16255 89
imp 16252 16256
spec 342 1 1752
spec 341 5 16258
spec 16257 173 16259
imp 441 493
imp 322 16261
spec 16262 1 1752
mp 322 16263 1752
spec 344 17 13556
spec 214 173 11055
mp 16129 16266 1752
mp 16248 16267 1752
mp 380 16265 16268
mp 357 16264 16269
mp 361 16260 16270
mp 16224 1752 16271
intro 16272
= 64 16215
spec 16222 5 1752
= 1131 16220
subst 1725 1 173 1752 2977
* 1 376
= 381 16278
spec 66 173 1752
spec 16279 5 16280
subst 16276 173 1 16277 16281
mp 16274 16275 16282
intro 16283
mp 16224 1752 16284
intro 16285
mp 16248 16273 16286
intro 16287
dne 16288
intro 16289
intro 16290
gen 16291
mp 16227 1752 16292
= 8 16215
imp 16294 89
all 16295
imp 16296 89
spec 9452 1 9453
spec 11210 15497 16298
mp 126 16299 1752
spec 352 1 1752
spec 351 6 16301
mp 16242 16302 16245
mp 16297 16300 16303
mp 16231 16293 16304
intro 16305
mp 16234 16247 16306
intro 16307
mp 16237 16238 16308
intro 16309
intro 16310
mp 126 1752 1752
intro 16312
intro 16313
mp 366 1752 16314
intro 16315
dne 16316
mp 126 16311 16317
intro 16318
mp 364 1752 1752
intro 16320
intro 16321
mp 366 1752 16322
intro 16323
dne 16324
mp 364 16319 16325
intro 16326
mp 367 1752 1752
intro 16328
intro 16329
mp 369 1752 16330
intro 16331
dne 16332
mp 367 16327 16333
intro 16334
mp 369 1752 9620
intro 16336
dne 16337
mp 322 16335 16338
intro 16339
mp 370 16340 1752
mp 16214 1752 16341
intro 16342
gen 16343
mp 372 1752 16344
intro 16345
dne 16346
intro 16347
gen 16348
mp 16142 16198 16349
gen 16350
mp 375 16125 16351
intro 16352
+ 11745 1
= 16354 69
imp 16355 89
all 16356
imp 16357 89
= 25 11745
imp 16359 89
all 16360
imp 16361 89
= 118 12550
imp 16363 89
all 16364
imp 16365 89
+ 12550 1
= 16367 5
imp 16368 89
all 16369
imp 16370 89
imp 16371 126
imp 16366 16372
spec 11211 11742 11212
spec 16373 59 16374
= 5 11742
spec 11062 11742 11063
= 1 11745
refl 11742
law 16379
subst 16378 11742 5 6166 16380
mp 16376 16377 16381
mp 16362 16375 16382
= 16367 153
imp 16384 89
all 16385
imp 16386 89
imp 322 16387
imp 13369 16388
= 152 4941
imp 16390 89
all 16391
imp 16392 89
imp 113 16393
imp 11257 16394
all 16395
+ 2999 1
= 16397 153
imp 16398 89
all 16399
imp 16400 89
imp 113 16401
imp 4142 16402
all 16403
all 16404
spec 162 5 1752
spec 16405 5 16406
spec 16396 51 16407
spec 16389 1 16408
mp 9655 16409 9657
mp 322 16410 1752
mp 16358 16383 16411
intro 16412
gen 16413
gen 16414
mp 353 16353 16415
intro 16416
+ 6429 1
= 16418 14277
imp 16419 89
all 16420
imp 16421 89
= 6484 18
imp 16423 89
all 16424
imp 16425 89
imp 16426 1421
all 16427
spec 171 5 1752
spec 16428 1 16429
spec 169 51 16430
= 174 14277
imp 16432 89
all 16433
imp 16434 89
= 16418 173
imp 16436 89
all 16437
imp 16438 89
+ 6434 1
= 16440 376
imp 16441 89
all 16442
imp 16443 89
= 16440 5
imp 16445 89
all 16446
imp 16447 89
imp 7690 16448
imp 16444 16449
+ 6471 1
= 16451 17
imp 16452 89
all 16453
imp 16454 89
= 16451 5
imp 16456 89
all 16457
imp 16458 89
imp 113 16459
imp 16455 16460
all 16461
spec 130 14277 1752
spec 16462 6 16463
spec 16450 14306 16464
= 14277 6
imp 14280 16448
spec 115 14277 1752
spec 16467 6 16468
subst 16074 6 11906 14295 16076
subst 14280 11906 6 16470 14278
mp 16466 16469 16471
mp 16439 16465 16472
= 7 14277
imp 16474 89
all 16475
imp 16476 89
= 742 173
imp 16478 89
all 16479
imp 16480 89
imp 191 7690
imp 16481 16482
spec 7703 198 7704
spec 16483 14306 16484
mp 178 16485 1752
= 198 14306
imp 14305 191
spec 115 198 1752
spec 16488 14306 16489
subst 14309 14306 309 14308 14323
subst 14305 309 14306 16491 14325
mp 16487 16490 16492
mp 16477 16486 16493
mp 16435 16473 16494
mp 16422 16431 16495
intro 16496
gen 16497
gen 16498
mp 346 16417 16499
intro 16500
= 1460 426
imp 16502 89
all 16503
imp 16504 89
* 117 64
= 16506 69
spec 16503 64 1752
* 132 3005
= 16509 1
* 331 5
* 4941 17
= 16512 1131
refl 16511
law 16514
subst 16513 331 17 1752 16515
= 1 16512
spec 6351 5 6352
subst 16517 16511 16506 16518 16515
subst 16510 16511 69 16516 16519
mp 16507 16508 16520
intro 16521
mp 16505 1752 16522
intro 16523
gen 16524
mp 334 1752 16525
intro 16526
dne 16527
intro 16528
gen 16529
gen 16530
gen 16531
mp 343 16501 16532
intro 16533
+ 13840 1
= 16535 69
imp 16536 89
all 16537
imp 16538 89
= 309 13840
imp 16540 89
all 16541
imp 16542 89
= 16535 5
imp 16544 89
all 16545
imp 16546 89
imp 16547 322
imp 16543 16548
spec 16179 13840 16180
spec 16549 59 16550
= 51 13840
= 51 1
imp 16553 322
spec 115 51 1752
spec 16554 13840 16555
= 1 13840
refl 13840
law 16558
subst 16557 13840 51 13855 16559
mp 16552 16556 16560
mp 16543 16551 16561
= 16535 153
imp 16563 89
all 16564
imp 16565 89
imp 322 16566
imp 570 16567
= 11276 4941
imp 16569 89
all 16570
imp 16571 89
imp 113 16572
imp 437 16573
all 16574
spec 11291 5 11292
spec 16575 51 16576
spec 16568 1 16577
mp 318 16578 1752
mp 322 16579 1752
mp 16539 16562 16580
intro 16581
intro 16582
gen 16583
gen 16584
mp 330 16534 16585
intro 16586
imp 102 313
spec 180 0 1752
spec 16588 1 16589
mp 102 16590 13329
gen 16591
mp 314 16587 16592
intro 16593
= 51 245
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 243 16599
imp 16600 89
= 51 264
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
imp 262 16606
imp 16607 89
s 3001
+ 16609 1
= 16610 278
imp 16611 89
all 16612
imp 16613 89
+ 283 3001
= 51 16615
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
imp 16614 16620
imp 16621 89
imp 16608 16622
imp 256 16623
all 16624
all 16625
imp 16601 89
imp 16626 16627
imp 16628 89
imp 16629 89
imp 16601 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
spec 305 51 1752
s 13840
= 237 16637
imp 16638 89
all 16639
imp 16640 89
* 1 16637
+ 16642 51
= 51 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16641 16648
imp 16649 89
* 173 51
s 16651
= 7 16652
imp 16653 89
all 16654
imp 16655 89
* 1 16652
+ 16657 5
= 51 16658
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
imp 16656 16663
imp 16664 89
s 5578
+ 16666 1
* 276 51
s 16668
= 16667 16669
imp 16670 89
all 16671
imp 16672 89
* 1 16669
+ 16674 5578
= 51 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16673 16680
imp 16681 89
imp 16665 16682
imp 256 16683
all 16684
all 16685
imp 16650 89
imp 16686 16687
imp 16688 89
imp 16689 89
imp 16650 16690
imp 16691 89
spec 16633 51 1752
+ 236 0
= 16694 16637
spec 16639 0 1752
= 16694 1
+ 51 51
= 1 16637
= 16637 1
= 1 16698
= 16698 1
+ 51 0
s 16703
= 16704 198
add0 51
law 16706
refl 16704
law 16708
subst 16705 16703 51 16707 16709
addS 51 0
law 16711
subst 16702 16704 236 16710 16712
refl 16698
law 16714
subst 16701 16698 236 16713 16715
= 16637 198
refl 16637
law 16718
subst 16717 13840 51 13855 16719
subst 16700 236 16698 16716 16720
subst 16699 16637 16698 16721 16719
+ 16698 0
add0 16698
law 16724
= 16694 14311
refl 16694
law 16727
subst 16726 236 16698 16716 16728
subst 16697 16723 16698 16725 16729
subst 16697 16698 16637 16722 16730
mp 16695 16696 16731
intro 16732
mp 16641 1752 16733
* 0 16637
+ 16735 51
= 51 16736
spec 16645 0 1752
= 1 16736
= 16736 1
+ 0 51
spec 3 51 1752
= 16736 14306
= 16735 1
* 0 16698
spec 49 16698 1752
= 16735 48
refl 16735
law 16748
subst 16747 16637 16698 16721 16749
subst 16744 16745 0 16746 16750
refl 16736
law 16752
subst 16743 16735 0 16751 16753
subst 16740 16741 51 16742 16754
subst 16739 16736 51 16755 16753
mp 16737 16738 16756
intro 16757
mp 16647 16734 16758
intro 16759
mp 16650 1752 16760
mp 16686 1752 9719
mp 16650 16762 16760
intro 16763
mp 16689 16761 16764
intro 16765
mp 16692 16693 16766
intro 16767
mp 16635 16636 16768
intro 16769
gen 16770
mp 308 16594 16771
intro 16772
imp 122 89
= 226 225
= 225 2986
= 17 117
imp 16776 16777
imp 14248 16778
= 2986 226
imp 16780 1642
imp 1421 16781
all 16782
spec 231 5 1752
spec 16783 17 16784
spec 16779 1 16785
imp 16206 441
spec 211 17 1752
spec 16787 5 16788
mp 16774 16789 1752
mp 452 16786 16790
* 117 6
= 1 16792
refl 225
law 16794
subst 16793 225 226 1752 16795
mp 16775 16791 16796
subst 1654 5 17 16797 3985
mp 37 1752 16798
intro 16799
= 2986 225
imp 16801 6929
imp 137 16802
= 2983 226
imp 16804 4062
imp 4349 16805
all 16806
spec 231 17 1752
spec 16807 5 16808
spec 16803 1 16809
mp 122 16810 1752
mp 227 16811 1752
mp 37 1752 16812
intro 16813
mp 16774 16800 16814
intro 16815
dne 16816
intro 16817
gen 16818
gen 16819
gen 16820
mp 235 16773 16821
intro 16822
= 15497 0
= 132 133
= 1 11920
refl 6186
law 16827
subst 16826 6186 117 12714 16828
subst 16825 0 1 2978 16829
subst 4114 118 17 1752 16830
intro 16831
= 16070 0
= 12387 0
imp 16834 196
spec 223 64 1752
spec 16835 1 16836
+ 3005 5
= 16838 1
= 1 16215
mulS 1 5
law 16841
refl 15497
law 16843
subst 16840 15497 16070 16842 16844
subst 16839 15497 0 1752 16845
mp 16833 16837 16846
mp 196 16832 16847
intro 16848
+ 16792 15497
+ 16792 0
= 16850 16851
+ 1 16215
= 16853 14311
= 16215 0
imp 16854 16855
+ 1 16220
= 16857 13
= 16220 5
imp 16858 16859
all 16860
spec 46 15497 1752
spec 16861 0 16862
spec 16856 16792 16863
* 132 173
+ 16865 16215
= 16866 1
* 118 6
* 6483 173
= 16869 1
* 17 6
* 117 173
= 16872 1
+ 16865 0
= 1 16874
add0 16792
law 16876
refl 16851
law 16878
subst 16875 16851 16792 16877 16879
= 1 16865
refl 16792
law 16882
subst 16881 16792 16871 1752 16883
subst 16873 16792 16851 16880 16884
* 1 173
= 16869 16886
refl 16868
law 16888
subst 16887 118 17 1752 16889
subst 16870 16871 16851 16885 16890
+ 5578 117
+ 64 16892
+ 1 16893
= 1 16869
* 6430 11906
+ 5 132
* 16897 6401
= 16898 1
+ 1 64
+ 16900 16892
+ 14547 1
+ 5 12387
= 16902 16903
spec 22 64 11691
spec 16904 16892 16905
* 1 11906
* 117 11906
+ 16907 16908
* 5 6401
* 132 6401
+ 16910 16911
= 16912 1
+ 16900 16908
+ 14547 16911
= 16915 16902
= 16911 1
+ 117 5578
spec 12136 5578 12137
+ 12550 153
* 132 51
+ 16921 151
= 16922 1
+ 117 153
+ 132 151
= 16925 133
refl 16924
law 16927
subst 16926 153 5578 5594 16928
= 16922 14832
spec 53 117 1752
refl 16920
law 16932
subst 16930 12550 117 16931 16933
subst 16923 16924 16918 16929 16934
* 132 309
+ 16921 1460
= 16936 16937
spec 14617 51 14618
spec 16938 5 16939
subst 16917 16920 16918 16935 16940
subst 16917 16918 16892 16919 16941
refl 16914
law 16943
subst 16916 16908 16892 16942 16944
+ 1 16911
= 16912 16946
= 16910 1
+ 52 64
+ 11742 3005
+ 1 3005
= 16950 16951
refl 16949
law 16953
subst 16952 52 1 11803 16954
spec 11810 5 11811
subst 16948 16949 16900 16955 16956
refl 16909
law 16958
subst 16947 16907 16900 16957 16959
subst 16913 16914 16901 16945 16960
* 16897 1
+ 59 1460
= 16962 16963
spec 79 117 11821
spec 16964 11906 16965
subst 16899 16909 16901 16961 16966
subst 16899 16901 16894 16906 16967
* 6430 6
* 16897 173
= 16970 16962
refl 16969
law 16972
subst 16971 6 11906 14295 16973
spec 12136 1 12137
subst 16887 118 6430 16975 16889
subst 16870 16969 16896 16974 16976
subst 16870 16896 16894 16968 16977
subst 16895 16868 16894 16978 16889
+ 16892 16900
+ 5562 132
+ 16981 14547
= 16982 1
+ 64 117
+ 1 16984
+ 5578 16985
+ 3005 132
+ 5 16987
+ 5562 16988
= 16989 1
+ 5578 16984
+ 1 16991
+ 5562 16987
+ 5 16993
= 16994 8
+ 5562 12387
+ 3005 13708
= 16996 16997
spec 14724 64 14725
spec 16998 117 16999
refl 16992
law 17001
subst 16995 16991 16893 17000 17002
spec 14724 1 14725
spec 13710 16984 17004
subst 16990 16992 16894 17003 17005
+ 117 16900
+ 5578 17007
+ 132 14547
+ 5562 17009
= 17010 13708
= 17009 1
+ 117 64
+ 1 17013
+ 132 3005
+ 5 17015
= 17016 8
spec 12136 64 12137
refl 17014
law 17019
subst 17017 17013 16984 17018 17020
spec 6466 64 12156
subst 17012 17014 16985 17021 17022
refl 17008
law 17024
subst 17011 17007 16985 17023 17025
+ 16981 1
+ 5562 133
= 17027 17028
+ 874 5
+ 17030 1
= 17031 14720
all 17032
spec 23 5578 1752
spec 17033 117 17034
spec 17029 16900 17035
subst 16983 17008 16986 17026 17036
subst 16983 16986 16894 17006 17037
+ 16892 15497
+ 16981 16215
= 17040 17027
= 16215 1
= 16215 59
subst 17043 6 11906 14295 16844
subst 17042 16907 16900 16957 17044
refl 17039
law 17046
subst 17041 15497 16900 17045 17047
= 16866 16853
= 16865 1
= 16865 1460
subst 17051 6 11906 14295 16883
subst 17050 16908 16892 16942 17052
refl 16850
law 17054
subst 17049 16792 16892 17053 17055
subst 16867 17039 16980 17048 17056
subst 16867 16980 16894 17038 17057
subst 16867 16894 16868 16979 17058
subst 16867 16868 16851 16891 17059
mp 16852 16864 17060
mp 16824 16849 17061
mp 6929 1752 17062
intro 17063
gen 17064
mp 121 1752 17065
intro 17066
dne 17067
intro 17068
intro 17069
gen 17070
gen 17071
gen 17072
mp 232 16823 17073
intro 17074
+ 5 198
= 17076 0
= 198 0
imp 17077 17078
imp 222 17079
all 17080
= 14311 0
imp 17082 1500
ind 222
intro 3756
mp 17083 17084 17085
= 9 0
nz 8
law 17088
s 18
= 17090 1
+ 17 6
= 1 17092
addS 5 1
law 17094
refl 17076
law 17096
subst 17093 17076 9 17095 17097
subst 17091 17076 0 1752 17098
mp 17087 17089 17099
intro 17100
dne 17101
intro 17102
intro 17103
gen 17104
mp 17081 17086 17105
gen 17106
mp 224 17075 17107
intro 17108
spec 7703 1 7704
spec 13323 5 17110
spec 8604 1 8605
mp 113 17112 1752
mp 192 17113 1752
mp 191 17111 17114
mp 209 17115 1752
mp 9700 9701 17116
intro 17117
dne 17118
intro 17119
intro 17120
gen 17121
gen 17122
mp 220 17109 17123
intro 17124
mp 197 2744 1752
= 639 117
imp 17127 89
all 17128
imp 17129 89
spec 17128 1 1752
+ 638 5
= 17132 1
= 1 138
refl 140
law 17135
subst 17134 140 17 1752 17136
subst 1826 17 140 17137 6939
= 17132 133
+ 51 6430
+ 117 198
+ 132 6
= 1 17142
= 17142 1
+ 132 11906
= 17145 1
+ 51 6483
= 17147 309
refl 6462
law 17149
subst 17148 118 6430 16975 17150
+ 132 309
+ 51 133
= 17152 17153
spec 12148 51 12149
spec 17154 1 17155
subst 17146 6462 17140 17151 17156
= 17142 133
refl 17141
law 17159
subst 17158 198 309 14325 17160
subst 17144 6461 17140 17157 17161
subst 17143 17141 17140 17162 17160
+ 6403 1
+ 6459 5
= 17165 1
+ 6459 1
= 17167 17153
spec 13723 117 13724
spec 17168 1 17169
subst 17166 6462 17140 17151 17170
= 17132 13
refl 742
law 17173
subst 17172 376 6403 12724 17174
subst 17133 17164 17140 17171 17175
subst 17133 17140 17141 17163 17176
subst 17139 198 5 15051 17177
subst 17133 140 17 17138 17178
mp 13318 17131 17179
intro 17180
mp 17130 1752 17181
intro 17182
gen 17183
mp 201 17126 17184
intro 17185
dne 17186
mp 13321 1752 17187
intro 17188
= 117 118
subst 17190 0 1 2978 6192
subst 2497 25 5 1752 17191
mp 37 1752 17192
intro 17193
dne 17194
mp 13321 1752 17195
intro 17196
mp 197 17189 17197
intro 17198
dne 17199
mp 13321 1752 17200
intro 17201
gen 17202
mp 112 1752 17203
intro 17204
dne 17205
intro 17206
intro 17207
gen 17208
gen 17209
mp 216 17125 17210
intro 17211
imp 191 89
= 8 173
imp 17214 89
all 17215
imp 17216 89
imp 17213 17217
all 17218
imp 211 17219
all 17220
imp 102 89
imp 17222 16145
all 17223
ind 211
mp 102 1752 13329
intro 17226
dne 17227
intro 17228
gen 17229
mp 17224 17225 17230
= 25 376
imp 17232 89
all 17233
imp 17234 89
spec 180 1 1752
spec 179 17 17236
spec 16787 1 1752
= 639 6
imp 17239 89
all 17240
imp 17241 89
imp 712 17242
spec 180 17 1752
spec 17243 1 17244
mp 126 17245 1752
subst 7700 198 5 15051 17246
mp 13321 1752 17247
intro 17248
mp 365 17238 17249
mp 357 17237 17250
subst 16202 198 5 15051 17251
mp 17235 1752 17252
intro 17253
gen 17254
mp 201 17126 17255
intro 17256
dne 17257
mp 17217 1752 17258
intro 17259
spec 102 6 1752
subst 16129 0 1 2978 17261
mp 17217 1752 17262
intro 17263
mp 197 17260 17264
intro 17265
dne 17266
intro 17267
gen 17268
intro 17269
gen 17270
mp 17221 17231 17271
mp 212 17212 17272
intro 17273
imp 17078 89
= 6 198
imp 17276 89
all 17277
imp 17278 89
imp 17275 17279
imp 203 17280
all 17281
= 0 198
imp 17283 89
all 17284
imp 17285 89
imp 1513 17286
ind 203
dne 4629
intro 17289
mp 17287 17288 17290
= 198 198
spec 17277 1 1752
refl 198
law 17294
mp 17292 17293 17295
intro 17296
intro 17297
intro 17298
gen 17299
mp 17282 17291 17300
mp 204 17274 17301
intro 17302
mp 191 17111 1752
spec 115 1 1752
spec 114 5 17305
subst 1654 5 1 1752 3985
mp 1725 17306 17307
mp 209 17304 17308
mp 9700 9701 17309
intro 17310
intro 17311
gen 17312
gen 17313
mp 195 17303 17314
intro 17315
nz 1
law 17317
= 17076 14281
+ 1 6
= 17320 14311
= 6 0
imp 17321 17322
+ 1 173
= 17324 13
= 173 5
imp 17325 17326
all 17327
spec 46 198 1752
spec 17328 0 17329
spec 17323 5 17330
= 17092 1
= 1 6185
refl 14281
law 17334
subst 17333 14281 5 14285 17335
subst 14261 5 14281 17336 1752
+ 17 11906
= 17338 1
+ 17 309
= 17340 14270
spec 11990 51 11991
spec 17341 1 17342
subst 17339 13178 14258 14268 17343
= 17092 25
subst 17345 198 309 14325 17097
subst 17332 13177 14258 17344 17346
subst 17332 14258 7 14300 17347
subst 17332 7 14281 17337 17348
mp 17319 17331 17349
mp 17078 17318 17350
mp 89 1752 17351
intro 17352
gen 17353
mp 184 1752 17354
intro 17355
dne 17356
intro 17357
gen 17358
mp 187 17316 17359
intro 17360
spec 16479 1 1752
+ 376 5
= 17363 198
= 1 140
refl 25
law 17366
subst 17365 25 5 1752 17367
subst 1654 5 25 17368 3985
= 17363 1
+ 51 42
s 25
s 140
= 1 17373
= 17373 1
+ 42 51
+ 5 117
+ 17377 51
= 17378 1
+ 1 6401
spec 13179 17 13181
+ 1 6429
+ 5 6434
= 17383 8
refl 17382
law 17385
subst 17384 6429 6401 6433 17386
+ 17377 1
= 17388 11988
spec 22 17 11691
spec 17389 51 17390
subst 17379 17382 17380 17387 17391
subst 17379 17380 17371 17381 17392
s 42
= 1 17378
+ 42 0
s 17396
+ 17377 0
s 17398
= 17399 198
add0 42
law 17401
refl 17397
law 17403
subst 17400 17396 42 17402 17404
addS 42 0
law 17406
subst 17379 17397 17394 17405 17407
refl 17376
law 17409
subst 17395 17376 17394 17408 17410
= 17373 198
spec 6431 1 6432
refl 17372
law 17414
subst 17412 25 42 17413 17415
subst 17375 17394 17376 17411 17416
subst 17375 17376 17371 17393 17417
subst 17374 17372 17371 17418 17415
+ 6403 5
= 17420 1
+ 51 140
= 17422 309
refl 14270
law 17424
subst 17423 25 42 17413 17425
= 17164 6462
spec 13723 17 13724
spec 17427 1 17428
subst 17421 14270 17371 17426 17429
= 17363 13
refl 174
law 17432
subst 17431 173 6401 6449 17433
subst 17370 14269 17371 17430 17434
subst 17370 17371 17372 17419 17435
subst 17364 25 5 17369 17436
mp 175 17362 17437
intro 17438
mp 16481 1752 17439
intro 17440
gen 17441
mp 112 1752 17442
intro 17443
dne 17444
intro 17445
gen 17446
gen 17447
mp 181 17361 17448
intro 17449
spec 135 1 1752
+ 118 5
= 17452 18
= 6484 118
= 6483 117
imp 17454 17455
= 9159 8
= 9158 5
imp 17457 17458
all 17459
spec 40 118 1752
spec 17460 17 17461
spec 17456 5 17462
+ 6483 17
= 17464 1
+ 1 17377
+ 138 5
= 1 17467
= 17467 1
+ 6396 5
= 17470 1
+ 5 6430
spec 32 117 12006
+ 17 6483
= 17474 25
refl 11988
law 17476
subst 17475 118 6430 16975 17477
+ 6396 1
+ 17 133
= 17479 17480
spec 11649 117 11650
spec 17481 1 17482
subst 17471 11988 17472 17478 17483
subst 17471 17472 17466 17473 17484
= 17467 13
spec 12136 5 12137
refl 164
law 17488
subst 17486 140 17377 17487 17489
subst 17469 17388 17466 17485 17490
subst 17468 164 17466 17491 17489
+ 6430 5
+ 16897 17
= 17494 1
+ 1 140
+ 5 138
= 17497 8
refl 17496
law 17499
subst 17498 140 17377 17487 17500
+ 16897 1
= 17502 6465
spec 22 117 11691
spec 17503 5 17504
subst 17495 17496 17466 17501 17505
= 17464 42
refl 17452
law 17508
subst 17507 118 6430 16975 17509
subst 17465 17493 17466 17506 17510
subst 17465 17466 164 17492 17511
subst 17465 164 18 1752 17512
mp 17453 17463 17513
mp 119 17451 17514
intro 17515
mp 137 1752 17516
intro 17517
gen 17518
mp 167 1752 17519
intro 17520
dne 17521
intro 17522
gen 17523
gen 17524
gen 17525
mp 172 17450 17526
intro 17527
+ 1275 1
= 17529 151
imp 17530 89
all 17531
imp 17532 89
+ 6255 1
= 17534 1275
imp 17535 89
all 17536
imp 17537 89
+ 5578 1460
+ 1275 17539
= 17540 151
spec 17536 17539 1752
+ 5562 64
+ 6255 17543
= 17544 988
= 1 11537
refl 552
law 17547
subst 17546 552 132 1752 17548
subst 3840 132 552 17549 3842
* 11537 5
+ 5562 17551
+ 6255 17552
* 11537 1
= 17553 17554
= 1 6483
refl 118
law 17557
subst 17556 118 17 1752 17558
subst 1826 17 118 17559 6939
= 17553 1
+ 5578 874
+ 2810 17562
+ 64 17563
* 552 118
* 11537 6483
= 1 17566
= 17566 1
+ 5 272
* 17569 6430
+ 17 589
* 17571 16897
= 17572 1
+ 64 5578
+ 2810 874
+ 17574 17575
+ 3005 5562
+ 1176 8050
+ 17577 17578
= 17579 1
+ 5578 17575
+ 64 17581
+ 5562 17578
+ 3005 17583
= 17584 12387
+ 5562 11619
+ 1176 13708
= 17586 17587
spec 14724 2810 14725
spec 17588 874 17589
refl 17582
law 17591
subst 17585 17581 17563 17590 17592
+ 17577 1
= 17594 16997
spec 12497 5578 12498
spec 17595 17575 17596
subst 17580 17582 17564 17593 17597
* 5 6430
* 272 6430
+ 17599 17600
* 17 16897
* 589 16897
+ 17602 17603
= 17604 1
+ 17574 17600
+ 17577 17603
= 17607 17594
= 17603 1
+ 1066 1275
+ 7202 6255
= 17611 1
+ 2810 1275
+ 1176 6255
= 17614 11619
spec 12217 117 12218
refl 17613
law 17617
subst 17615 1275 874 17616 17618
+ 1 6255
= 17611 17620
refl 17610
law 17622
subst 17621 1066 2810 12219 17623
subst 17612 17613 17575 17619 17624
* 589 8
+ 7202 1586
= 17626 17627
* 596 8
* 596 5
+ 17630 1806
= 17629 17631
all 17632
spec 74 272 1752
spec 17633 1 17634
spec 17628 117 17635
subst 17609 17610 17575 17625 17636
refl 17606
law 17638
subst 17608 17600 17575 17637 17639
+ 1 17603
= 17604 17641
= 17602 1
+ 59 5578
+ 69 5562
= 17645 14569
refl 17644
law 17647
subst 17646 59 64 13768 17648
spec 11759 1 11760
spec 72 117 17650
subst 17643 17644 17574 17649 17651
refl 17601
law 17653
subst 17642 17599 17574 17652 17654
subst 17605 17606 17576 17640 17655
* 17571 1
+ 70 1586
= 17657 17658
* 140 1
+ 331 59
= 17660 17661
all 17662
spec 80 5 1752
spec 17663 272 17664
spec 17659 6430 17665
subst 17573 17601 17576 17656 17666
subst 17573 17576 17564 17598 17667
* 17569 118
* 17571 6483
= 17670 17657
refl 17669
law 17672
subst 17671 118 6430 16975 17673
* 1 6483
= 17566 17675
spec 11851 5 11852
refl 17565
law 17678
subst 17676 552 17569 17677 17679
subst 17568 17669 17570 17674 17680
subst 17568 17570 17564 17668 17681
subst 17567 17565 17564 17682 17679
+ 2810 5578
+ 64 17684
+ 874 17685
+ 1176 5562
+ 3005 17687
+ 8050 17688
= 17689 1
+ 874 17684
+ 64 17691
+ 8050 17687
+ 3005 17693
= 17694 12387
= 17693 1
+ 874 5578
+ 2810 17697
+ 8050 5562
+ 1176 17699
= 17700 11619
+ 8050 1
+ 1 8050
= 17702 17703
spec 15 874 1752
spec 17704 5578 17705
refl 17698
law 17707
subst 17701 17697 17562 17706 17708
+ 8050 11619
+ 1176 17702
= 17710 17711
+ 8077 8
+ 8077 1
+ 5 17714
= 17713 17715
all 17716
spec 34 874 1752
spec 17717 2810 17718
spec 17712 5578 17719
subst 17696 17698 17563 17709 17720
refl 17692
law 17722
subst 17695 17691 17563 17721 17723
+ 8050 12387
+ 3005 17702
= 17725 17726
spec 17717 64 17718
spec 17727 17684 17728
subst 17690 17692 17564 17724 17729
* 552 1
+ 5578 17731
+ 874 17732
+ 8050 17552
= 17734 17702
= 17552 1
+ 64 2810
+ 5578 17737
+ 3005 1176
+ 5562 17739
= 17740 1
+ 5578 2810
+ 64 17742
+ 5562 1176
+ 3005 17744
= 17745 12387
spec 14570 2810 14571
refl 17743
law 17748
subst 17746 17742 17684 17747 17749
spec 16998 2810 16999
subst 17741 17743 17685 17750 17751
= 17552 13708
= 17551 1
* 17569 1
* 17571 5
= 17756 1
+ 59 1066
+ 69 7202
= 17759 1
+ 64 1066
+ 3005 7202
= 17762 12387
refl 17761
law 17764
subst 17763 1066 2810 12219 17765
= 17759 12223
refl 17758
law 17768
subst 17767 59 64 13768 17769
subst 17760 17761 17737 17766 17770
spec 17659 1 17665
subst 17757 17758 17737 17771 17772
= 17551 64
refl 17731
law 17775
subst 17774 552 17569 17677 17776
subst 17754 17755 17737 17773 17777
refl 17732
law 17779
subst 17753 17731 17737 17778 17780
subst 17736 17738 17685 17752 17781
refl 17733
law 17783
subst 17735 17732 17685 17782 17784
+ 1 17552
= 17553 17786
+ 1275 17732
refl 17788
law 17789
subst 17787 1275 874 17616 17790
subst 17561 17733 17686 17785 17791
subst 17561 17686 17564 17730 17792
subst 17561 17564 17565 17683 17793
subst 17555 118 17 17560 17794
subst 17545 552 132 17550 17795
mp 17541 17542 17796
intro 17797
mp 17538 1752 17798
intro 17799
gen 17800
mp 121 1752 17801
intro 17802
dne 17803
mp 17533 1752 17804
intro 17805
gen 17806
mp 136 1752 17807
intro 17808
dne 17809
intro 17810
intro 17811
gen 17812
gen 17813
gen 17814
gen 17815
mp 163 17528 17816
intro 17817
+ 6393 1
= 17819 138
imp 17820 89
all 17821
imp 17822 89
+ 1278 1
= 17824 6393
imp 17825 89
all 17826
imp 17827 89
+ 6393 8
= 17829 138
spec 17826 8 1752
+ 1278 18
= 17832 6430
+ 11537 1
= 17832 17834
= 17832 1
+ 5 6456
+ 1 17837
+ 552 118
+ 11537 6483
= 1 17840
= 17840 1
+ 17569 6430
+ 17571 16897
= 17844 1
+ 1 6456
+ 5 17846
spec 32 6456 12006
+ 272 6430
+ 5 17849
+ 589 16897
+ 17 17851
= 17852 25
= 17851 1
+ 1 6393
+ 5 1278
= 17856 8
spec 11851 117 11852
refl 17855
law 17859
subst 17857 6393 6456 17858 17860
+ 596 8
+ 5 1755
= 17862 17863
all 17864
spec 34 272 1752
spec 17865 1 17866
spec 6421 117 17867
subst 17854 17855 17846 17861 17868
refl 17850
law 17870
subst 17853 17849 17846 17869 17871
+ 17571 1
+ 17 1535
= 17873 17874
spec 11649 272 11650
spec 17875 6430 17876
subst 17845 17850 17847 17872 17877
subst 17845 17847 17838 17848 17878
+ 17569 118
+ 17571 6483
= 17881 17873
refl 17880
law 17883
subst 17882 118 6430 16975 17884
+ 1 6483
= 17840 17886
refl 17839
law 17888
subst 17887 552 17569 17677 17889
subst 17842 17880 17843 17885 17890
subst 17842 17843 17838 17879 17891
subst 17841 17839 17838 17892 17889
+ 6456 13
+ 132 589
+ 17895 11700
= 17896 1
+ 1 17569
+ 117 17898
+ 5 17571
+ 132 17900
= 17901 1
+ 117 17569
+ 1 17903
+ 132 17571
+ 5 17905
= 17906 8
+ 132 25
= 17908 17480
spec 12148 5 12149
spec 17909 272 17910
refl 17904
law 17912
subst 17907 17903 17837 17911 17913
spec 6466 17569 12156
subst 17902 17904 17838 17914 17915
+ 272 13
+ 117 17917
+ 589 11700
+ 132 17919
= 17920 133
= 17919 1
+ 1 552
+ 5 11537
= 17924 8
refl 17923
law 17926
subst 17925 552 17569 17677 17927
spec 6421 5 17867
subst 17922 17923 17898 17928 17929
refl 17918
law 17931
subst 17921 17917 17898 17930 17932
+ 17895 1
+ 132 1535
= 17934 17935
+ 552 1
= 17937 12145
all 17938
spec 23 117 1752
spec 17939 272 17940
spec 17936 13 17941
subst 17897 17918 17899 17933 17942
subst 17897 17899 17838 17916 17943
+ 6456 8
+ 17895 18
= 17946 17934
refl 17945
law 17948
subst 17947 8 13 11948 17949
+ 1 18
= 17832 17951
refl 17829
law 17953
subst 17952 6393 6456 17858 17954
subst 17836 17945 17894 17950 17955
subst 17836 17894 17838 17944 17956
subst 17836 17838 17839 17893 17957
subst 17835 118 17 17560 17958
subst 17833 552 132 17550 17959
mp 17830 17831 17960
intro 17961
mp 17828 1752 17962
intro 17963
gen 17964
mp 121 1752 17965
intro 17966
dne 17967
mp 17823 1752 17968
intro 17969
gen 17970
mp 136 1752 17971
intro 17972
dne 17973
intro 17974
intro 17975
gen 17976
gen 17977
gen 17978
gen 17979
mp 150 17818 17980
intro 17981
= 6464 17
spec 4140 8 1752
+ 272 18
= 17985 1
= 17985 13
= 1 9158
subst 17988 6483 117 1752 9276
refl 117
law 17990
subst 1960 117 6483 17989 17991
+ 1 16897
+ 9158 5
= 1 17994
= 17994 1
+ 9456 5
= 17997 1
+ 5 10517
spec 32 132 12006
+ 17 552
= 18001 25
spec 6410 1 6411
refl 6465
law 18004
subst 18002 133 10517 18003 18005
+ 9456 1
+ 17 1072
= 18007 18008
spec 11649 132 11650
spec 18009 1 18010
subst 17998 6465 17999 18006 18011
subst 17998 17999 17993 18000 18012
= 17994 13
spec 6410 5 6411
refl 6484
law 18016
subst 18014 6483 16897 18015 18017
subst 17996 17502 17993 18013 18018
subst 17995 6484 17993 18019 18017
+ 132 13
+ 272 11700
= 18022 1
+ 5 9158
= 18024 8
refl 17886
law 18026
subst 18025 6483 16897 18015 18027
spec 6422 1 6423
spec 12147 5 18029
subst 18023 17886 17993 18028 18030
= 17985 1072
refl 6464
law 18033
subst 18032 8 13 11948 18034
subst 17986 18021 17993 18031 18035
subst 17986 17993 6484 18020 18036
subst 17987 6483 117 17992 18037
subst 17986 118 17 17560 18038
mp 17983 17984 18039
intro 18040
mp 4142 1752 18041
intro 18042
gen 18043
mp 121 1752 18044
intro 18045
dne 18046
mp 1421 1752 18047
intro 18048
gen 18049
mp 121 1752 18050
intro 18051
dne 18052
intro 18053
intro 18054
gen 18055
gen 18056
gen 18057
mp 131 17982 18058
intro 18059
= 14281 1
spec 111 0 1752
= 6185 1
subst 18063 5 1 1752 14285
mp 18061 18062 18064
intro 18065
intro 18066
gen 18067
gen 18068
mp 116 18060 18069
intro 18070
= 14306 198
spec 105 51 1752
= 1 6
subst 18074 198 309 14325 17295
subst 14310 309 198 18075 14308
mp 18072 18073 18076
intro 18077
gen 18078
mp 108 18071 18079
intro 18080
spec 100 1 1752
spec 3 1 1752
mp 3 18082 18083
intro 18084
gen 18085
mp 103 18081 18086
intro 18087
= 14311 1
spec 95 0 1752
mp 18089 18090 14315
intro 18091
gen 18092
mp 98 18088 18093
intro 18094
spec 90 1 1752
mp 56 18096 12281
intro 18097
gen 18098
mp 93 18095 18099
intro 18100
* 69 198
* 17 226
= 18102 18103
imp 84 18104
all 18105
* 59 0
* 5 7409
= 18107 18108
ind 84
* 69 0
= 18111 1
* 17 0
= 18113 70
= 1 1000
refl 7409
law 18116
subst 18115 7409 0 7458 18117
refl 1000
law 18119
subst 18114 0 7409 18118 18120
= 1 18113
mul0 5
law 18123
subst 18122 1000 0 18124 18120
subst 2745 1000 18108 18121 18125
mul0 59
law 18127
subst 18112 0 18108 18126 18128
mp 18109 18110 18129
* 426 6
= 18131 1
+ 82 69
* 426 5
+ 18134 426
= 18135 1
+ 83 69
+ 14973 426
= 18138 1
+ 59 5
* 17 18140
+ 69 17
* 117 18142
= 18143 331
= 1 16871
mulS 5 1
law 18146
refl 226
law 18148
subst 18145 226 18140 18147 18149
refl 18141
law 18151
subst 18144 18140 226 18150 18152
= 1 18143
+ 69 1
* 117 18155
+ 14973 331
= 18156 18157
spec 12563 59 12564
spec 18158 5 18159
subst 18154 18141 18137 18160 18152
subst 18139 18141 18103 18153 18161
= 18135 14064
refl 18133
law 18164
subst 18163 82 83 1752 18165
subst 18136 18137 18103 18162 18166
mulS 69 1
law 18168
subst 18132 18133 18103 18167 18169
intro 18170
gen 18171
mp 18106 18130 18172
gen 18173
gen 18174
mp 87 18101 18175
intro 18176
+ 117 17
* 18178 5
= 18179 1
* 1 18
* 5 18178
= 18182 1
+ 1131 64
+ 5578 3005
= 18185 1
+ 70 64
+ 153 3005
+ 153 1
= 18188 18189
spec 66 1 1752
spec 65 5 18191
refl 18187
law 18193
subst 18190 64 59 18192 18194
= 18185 16951
spec 65 17 18191
refl 18184
law 18198
subst 18196 1131 70 18197 18199
subst 18186 18187 77 18195 18200
* 5 118
+ 5578 59
= 18202 18203
spec 73 17 11795
spec 18204 5 18205
subst 18183 18184 77 18201 18206
* 18178 1
* 1 18178
= 18208 18209
spec 66 18 1752
spec 18210 1 18211
subst 18180 18181 77 18207 18212
gen 18213
gen 18214
gen 18215
mp 81 18177 18216
intro 18217
* 17 17076
+ 69 225
= 18219 18220
imp 72 18221
all 18222
* 5 14311
+ 59 1000
= 18224 18225
ind 72
* 17 14281
= 18228 1
= 69 1
+ 59 0
+ 69 0
= 18232 18155
refl 18231
law 18234
subst 18233 0 1000 18125 18235
= 1 18232
add0 59
law 18238
subst 18237 18231 59 18239 18235
subst 18230 18231 18225 18236 18240
= 18228 70
refl 18224
law 18243
subst 18242 14311 1 14315 18244
subst 18229 59 18225 18241 18245
mp 18226 18227 18246
* 117 17092
= 18248 1
* 17 9
* 117 17090
= 18251 1
+ 68 17
* 117 18
+ 18254 117
= 18255 1
+ 71 17
+ 426 153
+ 18258 117
= 18259 1
+ 70 17
+ 69 18261
+ 153 117
+ 426 18263
+ 426 1
= 18264 18265
mulS 17 1
law 18267
subst 16793 225 18261 18268 16795
refl 18262
law 18270
subst 18266 18261 225 18269 18271
+ 18258 1
+ 426 18189
= 18273 18274
+ 5560 5
+ 18276 1
+ 5560 8
= 18277 18278
all 18279
spec 23 69 1752
spec 18280 70 18281
spec 18275 17 18282
subst 18260 18262 18220 18272 18283
= 18255 6430
refl 18253
law 18286
subst 18285 68 71 1752 18287
subst 18256 18257 18220 18284 18288
mulS 17 8
law 18290
subst 18252 18253 18220 18289 18291
= 18248 331
refl 18219
law 18294
subst 18293 17076 9 17095 18295
subst 18249 18250 18220 18292 18296
intro 18297
gen 18298
mp 18223 18247 18299
gen 18300
gen 18301
mp 75 18218 18302
intro 18303
= 226 15832
imp 65 18305
all 18306
= 7409 48
ind 65
= 1000 1
* 0 5
= 1 18311
spec 49 1 1752
refl 48
law 18314
subst 18312 48 0 18313 18315
subst 18310 0 48 18316 7458
mp 18308 18309 18317
= 16871 1
= 18142 1
+ 64 5
* 6 17
= 1 18322
spec 62 1 1752
spec 61 5 18324
refl 15832
law 18326
subst 18323 15832 18321 18325 18327
= 18142 42
refl 18140
law 18330
subst 18329 59 64 1752 18331
subst 18320 18321 15832 18328 18332
subst 18319 18140 15832 18333 18147
intro 18334
gen 18335
mp 18307 18318 18336
gen 18337
mp 67 18304 18338
intro 18339
* 6 198
+ 226 198
= 18341 18342
imp 61 18343
all 18344
+ 7409 0
= 15955 18346
ind 61
= 15959 1
+ 1000 0
= 1 18350
add0 7409
law 18352
refl 18346
law 18354
subst 18351 18346 7409 18353 18355
subst 2745 7409 18346 18356 18118
subst 18349 0 18346 18357 15963
mp 18347 18348 18358
* 173 6
= 18360 1
+ 14534 173
= 18362 1
+ 60 6
+ 69 5
+ 18365 173
= 18366 1
+ 60 5
s 18368
+ 18365 17
s 18370
= 18371 1
+ 18140 1
s 18373
+ 18142 5
s 18375
= 18376 1
+ 18140 198
+ 18142 6
= 18379 17320
refl 18378
law 18381
subst 18380 18140 226 18150 18382
= 1 18379
addS 18140 1
law 18385
subst 18384 18378 18374 18386 18382
subst 18377 18378 18342 18383 18387
= 18371 198
+ 18365 1
+ 18155 5
= 18390 18391
+ 522 1
+ 18265 5
= 18393 18394
all 18395
spec 29 59 1752
spec 18396 1 18397
spec 18392 5 18398
refl 18369
law 18400
subst 18389 18368 18373 18399 18401
subst 18372 18374 18342 18388 18402
addS 60 5
law 18404
subst 18367 18369 18342 18403 18405
= 18362 17324
subst 18407 58 60 1752 16083
subst 18363 18364 18342 18406 18408
mulS 6 1
law 18410
subst 18361 16081 18342 18409 18411
intro 18412
gen 18413
mp 18345 18359 18414
gen 18415
mp 63 18340 18416
intro 18417
* 51 198
= 18419 198
imp 56 18420
all 18421
* 51 0
= 18423 0
ind 56
mul0 51
law 18426
mp 18424 18425 18427
* 51 6
= 18429 1
+ 55 51
+ 238 51
= 18432 1
+ 55 0
s 18434
+ 238 0
s 18436
= 18437 1
s 55
= 239 198
refl 18439
law 18441
subst 18440 55 1 1752 18442
= 18437 198
add0 55
law 18445
refl 18435
law 18447
subst 18444 18434 55 18446 18448
subst 18438 18439 198 18443 18449
addS 55 0
law 18451
subst 18433 18435 198 18450 18452
mulS 51 1
law 18454
subst 18430 18431 198 18453 18455
intro 18456
gen 18457
mp 18422 18428 18458
mp 57 18418 18459
intro 18460
= 11742 1
+ 7409 1
+ 1000 5
= 18464 1
= 18464 13
refl 18463
law 18467
subst 18466 7409 0 7458 18468
subst 18465 2 1 18083 18469
mulS 1 0
law 18471
subst 18462 18463 1 18470 18472
gen 18473
mp 54 18461 18474
intro 18475
* 0 198
= 18477 0
imp 49 18478
all 18479
* 0 0
= 18481 0
ind 49
mul0 0
law 18484
mp 18482 18483 18485
* 0 6
= 18487 1
+ 48 0
+ 18311 0
= 18490 1
add0 48
law 18492
subst 18491 48 0 1752 18493
mulS 0 1
law 18495
subst 18488 18489 0 18494 18496
intro 18497
gen 18498
mp 18480 18486 18499
mp 50 18476 18500
intro 18501
= 118 25
imp 18503 6929
= 133 8
imp 18505 4062
all 18506
spec 40 17 1752
spec 18507 5 18508
spec 18504 1 18509
= 140 1
= 17377 1
spec 14 5 14307
subst 18512 13 8 18513 1752
subst 18511 42 8 18514 17413
mp 36 18510 18515
intro 18516
gen 18517
gen 18518
gen 18519
mp 47 18502 18520
intro 18521
+ 17 198
= 18523 17076
imp 18524 37
imp 38 18525
all 18526
= 14281 14311
imp 18528 109
ind 38
subst 18063 14311 1 14315 1752
subst 1674 14281 1 18531 17336
intro 18532
mp 18529 18530 18533
= 17372 9
inj 25 8
law 18536
+ 117 6
= 18538 1
subst 18539 17076 9 17095 1752
= 1 18538
addS 17 1
law 18542
refl 18523
law 18544
subst 18541 18523 17372 18543 18545
subst 17375 18523 9 18540 18546
mp 18535 18537 18547
mp 36 1752 18548
intro 18549
intro 18550
gen 18551
mp 18527 18534 18552
gen 18553
gen 18554
mp 41 18522 18555
intro 18556
+ 117 18
= 18558 1
+ 18178 5
= 18560 1
+ 11700 1
+ 17 117
+ 18563 1
= 18564 12414
spec 11649 17 11650
spec 18565 1 18566
= 18560 13
spec 6431 5 6432
refl 19
law 18570
subst 18568 18 11700 18569 18571
subst 18561 18562 31 18567 18572
= 1 18560
+ 18178 1
= 18575 12413
spec 6486 5 6487
spec 18576 1 18577
subst 18574 19 20 18578 18571
subst 18559 19 31 18573 18579
gen 18580
gen 18581
gen 18582
mp 35 18557 18583
intro 18584
+ 17 13
+ 140 17
= 1 18587
spec 6486 1 6487
spec 11648 5 18589
refl 26
law 18591
subst 18588 26 18586 18590 18592
= 18558 118
refl 20
law 18595
subst 18594 8 13 11948 18596
subst 18559 18586 26 18593 18597
subst 18561 20 26 18598 18578
gen 18599
gen 18600
gen 18601
mp 30 18585 18602
intro 18603
+ 18 198
+ 17 17076
= 18605 18606
imp 21 18607
all 18608
+ 8 0
+ 5 14311
= 18610 18611
ind 21
+ 18 0
= 18614 1
= 18 25
= 1 14281
refl 14311
law 18618
subst 18617 14311 1 14315 18619
refl 8
law 18621
subst 18616 1 14311 18620 18622
add0 8
law 18624
subst 18615 8 18611 18623 18625
mp 18612 18613 18626
+ 18178 6
= 18628 1
s 19
s 18560
= 18631 1
s 20
s 18558
= 18634 1
+ 17 9
+ 117 17090
= 18637 118
refl 18636
law 18639
subst 18638 9 17076 17098 18640
= 1 18637
addS 17 8
law 18643
subst 18642 18636 18633 18644 18640
subst 18635 18636 18606 18641 18645
= 18631 198
refl 18630
law 18648
subst 18647 19 20 1752 18649
subst 18632 18633 18606 18646 18650
addS 18 1
law 18652
subst 18629 18630 18606 18651 18653
intro 18654
gen 18655
mp 18609 18627 18656
gen 18657
gen 18658
mp 24 18604 18659
intro 18660
= 17076 14253
imp 14 18662
all 18663
= 14311 2
ind 14
+ 0 5
= 1 18667
refl 2
law 18669
subst 18668 2 1 18083 18670
subst 18061 1 2 18671 14315
mp 18665 18666 18672
s 13
= 1 14256
spec 11 1 1752
spec 10 5 18676
subst 18675 14253 18674 18677 14327
= 17090 198
refl 9
law 18680
subst 18679 8 13 1752 18681
subst 17091 18674 14253 18678 18682
subst 17332 9 14253 18683 17095
intro 18684
gen 18685
mp 18664 18673 18686
gen 18687
mp 16 18661 18688
intro 18689
+ 6 198
s 17076
= 18691 18692
imp 10 18693
all 18694
+ 198 0
= 18696 14312
ind 10
+ 6 0
= 18699 1
subst 17276 1 14311 18620 17295
add0 198
law 18702
subst 18700 198 14312 18701 18703
mp 18697 18698 18704
+ 173 6
= 18706 1
s 7
s 14259
= 18709 1
s 9
s 17090
= 18712 198
refl 18711
law 18714
subst 18713 9 17076 17098 18715
= 18709 198
refl 18708
law 18718
subst 18717 7 9 1752 18719
subst 18710 18711 18692 18716 18720
addS 6 1
law 18722
subst 18707 18708 18692 18721 18723
intro 18724
gen 18725
mp 18695 18705 18726
gen 18727
mp 12 18690 18728
intro 18729
+ 0 198
= 18731 198
imp 3 18732
all 18733
+ 0 0
= 18735 0
ind 3
add0 0
law 18738
mp 18736 18737 18739
+ 0 6
= 18741 1
s 2
s 18667
= 18744 198
refl 18743
law 18746
subst 18745 2 1 1752 18747
addS 0 1
law 18749
subst 18742 18743 198 18748 18750
intro 18751
gen 18752
mp 18734 18740 18753
mp 4 18730 18754"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 7 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = 0) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 * n3) = n1))) → ((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n2))) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n3))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = 0) → False) → ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → ((n4 * n3) = n1))) → (((∃ n4 : Nat, ((n0 * n4) = n3)) → False) → ((∀ n4 : Nat, ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → (n4 = n2))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((n6 * n4) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n4)) → False))))))) → (n4 = n3))))))))))) :=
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
