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
= 3 1
bot
imp 4 5
all 6
imp 7 5
v n1
= 9 0
imp 8 10
v n2
= 12 0
imp 13 10
s 1
+ 15 2
* 1 9
s 17
= 16 18
imp 19 5
all 20
imp 21 5
* 2 18
+ 23 1
= 12 24
imp 25 5
all 26
imp 27 5
imp 28 5
imp 22 29
imp 30 5
s 12
+ 32 2
v n7
= 33 34
imp 35 5
all 36
imp 37 5
s 9
+ 39 2
v n3
* 32 41
s 42
= 40 43
imp 44 5
all 45
imp 46 5
v n4
* 2 43
+ 49 9
= 48 50
imp 51 5
all 52
imp 53 5
imp 54 5
imp 47 55
imp 56 5
* 9 1
s 58
+ 59 2
s 32
* 61 41
s 62
= 60 63
imp 64 5
all 65
imp 66 5
* 2 63
+ 68 58
= 48 69
imp 70 5
all 71
imp 72 5
imp 73 5
imp 67 74
imp 75 5
imp 57 76
imp 38 77
all 78
all 79
s 41
+ 81 2
v n5
s 83
* 84 9
s 85
= 82 86
imp 87 5
all 88
imp 89 5
* 2 86
+ 91 41
= 12 92
imp 93 5
all 94
imp 95 5
imp 96 5
imp 90 97
imp 98 5
imp 99 5
imp 80 100
imp 101 5
imp 102 5
imp 31 103
imp 104 5
imp 105 5
all 106
imp 107 5
imp 108 5
all 109
imp 110 5
* 2 9
= 112 41
imp 113 5
imp 111 114
imp 115 5
imp 116 5
all 117
imp 118 5
= 16 1
imp 120 5
all 121
imp 122 5
imp 13 5
* 1 2
= 125 9
imp 126 5
all 127
imp 128 5
imp 129 5
imp 124 130
imp 123 131
imp 132 5
imp 119 133
imp 134 5
imp 135 5
imp 14 136
imp 137 5
imp 138 5
imp 11 139
imp 140 5
imp 141 5
all 142
imp 143 5
= 2 0
imp 144 145
all 146
imp 8 145
imp 13 145
v n6
= 33 150
imp 151 5
all 152
imp 153 5
imp 154 77
all 155
all 156
s 48
* 158 9
s 159
= 82 160
imp 161 5
all 162
imp 163 5
* 2 160
+ 165 41
= 12 166
imp 167 5
all 168
imp 169 5
imp 170 5
imp 164 171
imp 172 5
imp 173 5
imp 157 174
imp 175 5
imp 176 5
imp 31 177
imp 178 5
imp 179 5
all 180
imp 181 5
imp 182 5
all 183
imp 184 5
* 2 12
= 186 41
imp 187 5
imp 185 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 125 12
imp 194 5
all 195
imp 196 5
imp 197 5
imp 124 198
imp 123 199
imp 200 5
imp 193 201
imp 202 5
imp 203 5
imp 149 204
imp 205 5
imp 206 5
imp 148 207
imp 208 5
imp 209 5
all 210
imp 211 5
= 2 9
imp 212 213
all 214
imp 215 5
imp 147 216
imp 217 5
all 218"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
= 119 51
imp 195 80
all 196
imp 197 80
= 5 0
imp 198 199
= 17 0
imp 201 199
s 51
+ 203 1
* 51 5
s 205
= 204 206
imp 207 80
all 208
imp 209 80
* 1 206
+ 211 51
= 17 212
imp 213 80
all 214
imp 215 80
imp 216 80
imp 210 217
imp 218 80
v n7
= 151 220
imp 221 80
all 222
imp 223 80
* 150 103
s 225
= 7 226
imp 227 80
all 228
imp 229 80
* 1 226
+ 231 5
= 118 232
imp 233 80
all 234
imp 235 80
imp 236 80
imp 230 237
imp 238 80
v n9
* 5 240
s 241
+ 242 1
s 150
* 244 103
s 245
= 243 246
imp 247 80
all 248
imp 249 80
* 1 246
+ 251 241
= 118 252
imp 253 80
all 254
imp 255 80
imp 256 80
imp 250 257
imp 258 80
imp 239 259
imp 224 260
all 261
all 262
s 103
+ 264 1
v n5
s 266
* 267 5
s 268
= 265 269
imp 270 80
all 271
imp 272 80
* 1 269
+ 274 103
= 17 275
imp 276 80
all 277
imp 278 80
imp 279 80
imp 273 280
imp 281 80
imp 282 80
imp 263 283
imp 284 80
imp 285 80
imp 219 286
imp 287 80
imp 288 80
all 289
imp 290 80
imp 291 80
all 292
imp 293 80
= 61 103
imp 295 80
imp 294 296
imp 297 80
imp 298 80
all 299
imp 300 80
= 204 118
imp 302 80
all 303
imp 304 80
imp 201 80
* 118 1
= 307 5
imp 308 80
all 309
imp 310 80
imp 311 80
imp 306 312
imp 305 313
imp 314 80
imp 301 315
imp 316 80
imp 317 80
imp 202 318
imp 319 80
imp 320 80
imp 200 321
imp 322 80
imp 323 200
all 324
all 325
all 326
all 327
= 25 51
imp 329 80
all 330
imp 331 80
imp 323 80
all 333
imp 334 80
imp 335 165
all 336
imp 332 337
all 338
all 339
= 7 17
imp 341 80
all 342
imp 343 80
imp 174 344
all 345
all 346
s 118
+ 348 1
= 349 267
imp 350 80
all 351
imp 352 80
* 348 5
+ 354 103
= 355 266
* 348 1
+ 357 17
= 358 266
imp 359 178
imp 356 360
imp 353 361
all 362
all 363
all 364
all 365
all 366
all 367
= 151 264
imp 369 80
all 370
imp 371 80
* 264 1
+ 373 17
= 374 118
imp 375 80
all 376
imp 377 80
imp 378 80
imp 372 379
imp 380 80
= 7 264
imp 382 80
all 383
imp 384 80
+ 373 5
= 386 118
imp 387 80
all 388
imp 389 80
imp 390 80
imp 385 391
imp 392 80
imp 393 95
imp 381 394
all 395
all 396
all 397
all 398
* 226 1
+ 400 5
= 401 118
imp 402 80
all 403
imp 404 80
imp 405 80
imp 230 406
imp 407 80
imp 239 408
all 409
all 410
all 411
all 412
* 264 118
s 414
= 151 415
imp 416 80
all 417
imp 418 80
* 1 415
+ 420 17
= 266 421
imp 422 80
all 423
imp 424 80
imp 425 80
imp 419 426
imp 427 80
= 7 415
imp 429 80
all 430
imp 431 80
+ 420 5
= 266 433
imp 434 80
all 435
imp 436 80
imp 437 80
imp 432 438
imp 439 80
imp 440 95
imp 428 441
all 442
all 443
all 444
all 445
all 446
= 151 0
imp 448 80
all 449
imp 450 80
v n6
* 5 452
s 453
+ 454 1
= 455 246
imp 456 80
all 457
imp 458 80
+ 251 453
= 118 460
imp 461 80
all 462
imp 463 80
imp 464 80
imp 459 465
imp 466 80
imp 239 467
imp 451 468
all 469
all 470
= 265 206
imp 472 80
all 473
imp 474 80
+ 211 103
= 17 476
imp 477 80
all 478
imp 479 80
imp 480 80
imp 475 481
imp 482 80
imp 483 80
imp 471 484
imp 485 80
imp 486 80
imp 219 487
imp 488 80
imp 489 80
all 490
imp 491 80
imp 492 80
all 493
imp 494 80
= 1 51
imp 495 496
all 497
all 498
+ 51 1
= 500 6
imp 501 80
all 502
imp 503 80
all 504
= 386 17
imp 506 80
all 507
imp 508 80
imp 509 80
imp 385 510
imp 511 80
imp 512 80
all 513
imp 514 80
all 515
all 516
imp 408 239
all 518
all 519
all 520
all 521
imp 239 80
all 523
imp 524 80
all 525
all 526
all 527
s 452
= 151 529
imp 530 80
all 531
imp 532 80
* 5 220
s 534
+ 535 1
= 536 246
imp 537 80
all 538
imp 539 80
+ 251 534
= 118 541
imp 542 80
all 543
imp 544 80
imp 545 80
imp 540 546
imp 547 80
imp 239 548
imp 533 549
all 550
all 551
s 348
* 553 5
s 554
= 265 555
imp 556 80
all 557
imp 558 80
* 1 555
+ 560 103
= 17 561
imp 562 80
all 563
imp 564 80
imp 565 80
imp 559 566
imp 567 80
imp 568 80
imp 552 569
imp 570 80
imp 571 80
imp 219 572
imp 573 80
imp 574 80
all 575
imp 576 80
imp 577 80
all 578
imp 579 80
v n8
* 5 581
s 582
+ 583 1
= 584 246
imp 585 80
all 586
imp 587 80
+ 251 582
= 118 589
imp 590 80
all 591
imp 592 80
imp 593 80
imp 588 594
imp 595 80
imp 239 596
imp 224 597
all 598
all 599
imp 600 283
imp 601 80
imp 602 80
imp 219 603
imp 604 80
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
* 1 103
= 5 612
imp 613 80
imp 611 614
imp 615 80
imp 616 80
all 617
imp 618 80
imp 580 619
all 620
all 621
all 622
= 349 269
imp 624 80
all 625
imp 626 80
+ 274 118
= 17 628
imp 629 80
all 630
imp 631 80
imp 632 80
imp 627 633
imp 634 80
imp 635 80
imp 600 636
imp 637 80
imp 638 80
imp 219 639
imp 640 80
imp 641 80
all 642
imp 643 80
imp 644 80
all 645
imp 646 80
imp 611 95
imp 647 648
all 649
all 650
all 651
all 652
+ 266 1
= 654 51
imp 655 80
all 656
imp 657 80
imp 658 201
= 103 0
imp 660 201
= 151 581
imp 662 80
all 663
imp 664 80
v n10
* 5 666
s 667
+ 668 1
= 669 246
imp 670 80
all 671
imp 672 80
+ 251 667
= 118 674
imp 675 80
all 676
imp 677 80
imp 678 80
imp 673 679
imp 680 80
imp 239 681
imp 665 682
all 683
all 684
* 529 5
s 686
= 265 687
imp 688 80
all 689
imp 690 80
* 1 687
+ 692 103
= 17 693
imp 694 80
all 695
imp 696 80
imp 697 80
imp 691 698
imp 699 80
imp 700 80
imp 685 701
imp 702 80
imp 703 80
imp 219 704
imp 705 80
imp 706 80
all 707
imp 708 80
imp 709 80
all 710
imp 711 80
* 1 17
= 713 118
imp 714 80
imp 712 715
imp 716 80
imp 717 80
all 718
imp 719 80
= 204 266
imp 721 80
all 722
imp 723 80
imp 660 80
* 266 1
= 726 17
imp 727 80
all 728
imp 729 80
imp 730 80
imp 725 731
imp 724 732
imp 733 80
imp 720 734
imp 735 80
imp 736 80
imp 661 737
imp 738 80
imp 739 80
imp 659 740
imp 741 80
imp 294 295
imp 742 743
all 744
all 745
all 746
all 747
all 748
* 5 266
s 750
+ 751 1
= 752 246
imp 753 80
all 754
imp 755 80
+ 251 750
= 118 757
imp 758 80
all 759
imp 760 80
imp 761 80
imp 756 762
imp 763 80
imp 239 764
imp 451 765
all 766
all 767
imp 219 80
imp 768 769
imp 770 80
imp 771 80
imp 219 772
imp 773 80
imp 774 80
all 775
imp 776 80
imp 777 80
all 778
imp 779 80
all 780
= 1 17
imp 199 782
imp 323 783
all 784
all 785
all 786
all 787
imp 198 165
imp 201 165
= 151 452
imp 791 80
all 792
imp 793 80
imp 794 260
all 795
all 796
s 354
= 265 798
imp 799 80
all 800
imp 801 80
* 1 798
+ 803 103
= 17 804
imp 805 80
all 806
imp 807 80
imp 808 80
imp 802 809
imp 810 80
imp 811 80
imp 797 812
imp 813 80
imp 814 80
imp 219 815
imp 816 80
imp 817 80
all 818
imp 819 80
imp 820 80
all 821
imp 822 80
= 713 103
imp 824 80
imp 823 825
imp 826 80
imp 827 80
all 828
imp 829 80
= 307 17
imp 831 80
all 832
imp 833 80
imp 834 80
imp 306 835
imp 305 836
imp 837 80
imp 830 838
imp 839 80
imp 840 80
imp 790 841
imp 842 80
imp 843 80
imp 789 844
imp 845 80
imp 846 80
all 847
imp 848 80
= 1 5
imp 849 850
all 851
imp 332 852
all 853
all 854
imp 852 80
imp 337 856
imp 857 80
imp 332 858
all 859
all 860
= 500 51
imp 862 80
all 863
imp 864 80
imp 865 199
* 5 51
s 867
+ 868 1
= 869 246
imp 870 80
all 871
imp 872 80
+ 251 867
= 118 874
imp 875 80
all 876
imp 877 80
imp 878 80
imp 873 879
imp 880 80
imp 239 881
imp 224 882
all 883
all 884
imp 885 283
imp 886 80
imp 887 80
imp 219 888
imp 889 80
imp 890 80
all 891
imp 892 80
imp 893 80
all 894
imp 895 80
imp 896 296
imp 897 80
imp 898 80
all 899
imp 900 80
= 204 51
imp 902 80
all 903
imp 904 80
= 52 5
imp 906 80
all 907
imp 908 80
imp 909 80
imp 306 910
imp 905 911
imp 912 80
imp 901 913
imp 914 80
imp 915 80
imp 202 916
imp 917 80
imp 918 80
imp 866 919
imp 920 80
imp 921 80
all 922
imp 923 80
imp 924 165
all 925
imp 865 165
imp 794 882
all 928
all 929
imp 930 812
imp 931 80
imp 932 80
imp 219 933
imp 934 80
imp 935 80
all 936
imp 937 80
imp 938 80
all 939
imp 940 80
imp 941 825
imp 942 80
imp 943 80
all 944
imp 945 80
= 52 17
imp 947 80
all 948
imp 949 80
imp 950 80
imp 306 951
imp 905 952
imp 953 80
imp 946 954
imp 955 80
imp 956 80
imp 790 957
imp 958 80
imp 959 80
imp 927 960
imp 961 80
imp 962 80
all 963
imp 964 80
imp 965 850
all 966
imp 967 80
imp 926 968
imp 969 80
imp 865 970
hyp
spec 860 51 972
spec 971 1 973
spec 83 51 972
mp 865 974 975
gen 976
intro 977
= 104 51
imp 979 80
all 980
imp 981 80
imp 658 199
imp 224 682
all 984
all 985
imp 986 283
imp 987 80
imp 988 80
imp 219 989
imp 990 80
imp 991 80
all 992
imp 993 80
imp 994 80
all 995
imp 996 80
imp 997 296
imp 998 80
imp 999 80
all 1000
imp 1001 80
= 726 5
imp 1003 80
all 1004
imp 1005 80
imp 1006 80
imp 306 1007
imp 724 1008
imp 1009 80
imp 1002 1010
imp 1011 80
imp 1012 80
imp 202 1013
imp 1014 80
imp 1015 80
imp 983 1016
imp 1017 80
imp 1018 80
all 1019
imp 1020 80
imp 1021 165
all 1022
imp 982 1023
spec 339 5 972
spec 1024 1 1025
mp 332 1026 972
mp 337 972 1027
imp 658 165
imp 794 682
all 1030
all 1031
imp 1032 812
imp 1033 80
imp 1034 80
imp 219 1035
imp 1036 80
imp 1037 80
all 1038
imp 1039 80
imp 1040 80
all 1041
imp 1042 80
imp 1043 825
imp 1044 80
imp 1045 80
all 1046
imp 1047 80
imp 306 731
imp 724 1049
imp 1050 80
imp 1048 1051
imp 1052 80
imp 1053 80
imp 790 1054
imp 1055 80
imp 1056 80
imp 1029 1057
imp 1058 80
imp 1059 80
all 1060
imp 1061 80
imp 1062 850
all 1063
imp 982 1064
spec 854 5 972
spec 1065 1 1066
mp 332 1067 972
mp 852 1028 1068
intro 1069
intro 1070
gen 1071
gen 1072
mp 861 978 1073
intro 1074
= 5 17
imp 660 199
= 61 118
imp 1078 80
imp 997 1079
imp 1080 80
imp 1081 80
all 1082
imp 1083 80
imp 725 1007
imp 724 1085
imp 1086 80
imp 1084 1087
imp 1088 80
imp 1089 80
imp 1077 1090
imp 1091 80
imp 1092 80
imp 983 1093
imp 1094 80
= 1 103
imp 199 1096
imp 1095 1097
+ 452 1
= 1099 51
imp 1100 80
all 1101
imp 1102 80
imp 1103 199
= 118 0
imp 1105 199
v n11
* 5 1107
s 1108
+ 1109 1
= 1110 246
imp 1111 80
all 1112
imp 1113 80
+ 251 1108
= 118 1115
imp 1116 80
all 1117
imp 1118 80
imp 1119 80
imp 1114 1120
imp 1121 80
imp 239 1122
imp 224 1123
all 1124
all 1125
imp 1126 283
imp 1127 80
imp 1128 80
imp 219 1129
imp 1130 80
imp 1131 80
all 1132
imp 1133 80
imp 1134 80
all 1135
imp 1136 80
= 61 266
imp 1138 80
imp 1137 1139
imp 1140 80
imp 1141 80
all 1142
imp 1143 80
= 204 452
imp 1145 80
all 1146
imp 1147 80
imp 1105 80
* 452 1
= 1150 5
imp 1151 80
all 1152
imp 1153 80
imp 1154 80
imp 1149 1155
imp 1148 1156
imp 1157 80
imp 1144 1158
imp 1159 80
imp 1160 80
imp 1106 1161
imp 1162 80
imp 1163 80
imp 1104 1164
imp 1165 80
= 1 118
imp 199 1167
imp 1166 1168
all 1169
+ 220 1
= 1171 51
imp 1172 80
all 1173
imp 1174 80
imp 1175 199
v n12
* 5 1177
s 1178
+ 1179 1
= 1180 246
imp 1181 80
all 1182
imp 1183 80
+ 251 1178
= 118 1185
imp 1186 80
all 1187
imp 1188 80
imp 1189 80
imp 1184 1190
imp 1191 80
imp 239 1192
imp 224 1193
all 1194
all 1195
imp 1196 283
imp 1197 80
imp 1198 80
imp 219 1199
imp 1200 80
imp 1201 80
all 1202
imp 1203 80
imp 1204 80
all 1205
imp 1206 80
imp 1207 296
imp 1208 80
imp 1209 80
all 1210
imp 1211 80
= 204 220
imp 1213 80
all 1214
imp 1215 80
* 220 1
= 1217 5
imp 1218 80
all 1219
imp 1220 80
imp 1221 80
imp 306 1222
imp 1216 1223
imp 1224 80
imp 1212 1225
imp 1226 80
imp 1227 80
imp 202 1228
imp 1229 80
imp 1230 80
imp 1176 1231
imp 1232 80
imp 1233 783
all 1234
all 1235
spec 787 103 972
spec 1236 17 1237
spec 1170 1 1238
spec 1098 5 1239
mp 846 1240 972
imp 1095 983
imp 1166 1104
all 1243
imp 1233 1176
all 1245
all 1246
spec 327 103 972
spec 1247 17 1248
spec 1244 1 1249
spec 1242 5 1250
mp 846 1251 972
mp 198 1252 972
mp 165 1241 1253
mp 1076 972 1254
intro 1255
gen 1256
mp 848 972 1257
intro 1258
dne 1259
intro 1260
gen 1261
intro 1262
gen 1263
gen 1264
mp 855 1075 1265
intro 1266
imp 794 597
all 1268
all 1269
= 204 798
imp 1271 80
all 1272
imp 1273 80
+ 803 51
= 17 1275
imp 1276 80
all 1277
imp 1278 80
imp 1279 80
imp 1274 1280
imp 1281 80
imp 1282 80
imp 1270 1283
imp 1284 80
imp 1285 80
imp 219 1286
imp 1287 80
imp 1288 80
all 1289
imp 1290 80
imp 1291 80
all 1292
imp 1293 80
imp 1103 660
imp 1105 660
= 151 240
imp 1297 80
all 1298
imp 1299 80
imp 1300 1123
all 1301
all 1302
s 220
* 1304 5
s 1305
= 265 1306
imp 1307 80
all 1308
imp 1309 80
* 1 1306
+ 1311 103
= 17 1312
imp 1313 80
all 1314
imp 1315 80
imp 1316 80
imp 1310 1317
imp 1318 80
imp 1319 80
imp 1303 1320
imp 1321 80
imp 1322 80
imp 219 1323
imp 1324 80
imp 1325 80
all 1326
imp 1327 80
imp 1328 80
all 1329
imp 1330 80
= 713 266
imp 1332 80
imp 1331 1333
imp 1334 80
imp 1335 80
all 1336
imp 1337 80
= 1150 17
imp 1339 80
all 1340
imp 1341 80
imp 1342 80
imp 1149 1343
imp 1148 1344
imp 1345 80
imp 1338 1346
imp 1347 80
imp 1348 80
imp 1296 1349
imp 1350 80
imp 1351 80
imp 1295 1352
imp 1353 80
imp 712 1078
imp 1354 1355
all 1356
imp 1175 201
= 266 0
imp 1359 201
imp 665 1193
all 1361
all 1362
imp 1363 701
imp 1364 80
imp 1365 80
imp 219 1366
imp 1367 80
imp 1368 80
all 1369
imp 1370 80
imp 1371 80
all 1372
imp 1373 80
= 713 452
imp 1375 80
imp 1374 1376
imp 1377 80
imp 1378 80
all 1379
imp 1380 80
imp 1359 80
= 1217 17
imp 1383 80
all 1384
imp 1385 80
imp 1386 80
imp 1382 1387
imp 1216 1388
imp 1389 80
imp 1381 1390
imp 1391 80
imp 1392 80
imp 1360 1393
imp 1394 80
imp 1395 80
imp 1358 1396
imp 1397 80
imp 1137 1138
imp 1398 1399
all 1400
all 1401
+ 581 1
= 1403 51
imp 1404 80
all 1405
imp 1406 80
imp 1407 201
v n13
* 5 1409
s 1410
+ 1411 1
= 1412 246
imp 1413 80
all 1414
imp 1415 80
+ 251 1410
= 118 1417
imp 1418 80
all 1419
imp 1420 80
imp 1421 80
imp 1416 1422
imp 1423 80
imp 239 1424
imp 665 1425
all 1426
all 1427
imp 1428 701
imp 1429 80
imp 1430 80
imp 219 1431
imp 1432 80
imp 1433 80
all 1434
imp 1435 80
imp 1436 80
all 1437
imp 1438 80
imp 1439 715
imp 1440 80
imp 1441 80
all 1442
imp 1443 80
= 204 581
imp 1445 80
all 1446
imp 1447 80
* 581 1
= 1449 17
imp 1450 80
all 1451
imp 1452 80
imp 1453 80
imp 725 1454
imp 1448 1455
imp 1456 80
imp 1444 1457
imp 1458 80
imp 1459 80
imp 661 1460
imp 1461 80
imp 1462 80
imp 1408 1463
imp 1464 80
imp 1207 295
imp 1465 1466
all 1467
all 1468
all 1469
spec 748 103 972
spec 1470 17 1471
spec 1402 5 1472
spec 1357 1 1473
spec 744 51 1474
mp 323 1475 972
= 151 266
imp 1477 80
all 1478
imp 1479 80
imp 1480 260
all 1481
all 1482
* 264 5
s 1484
= 204 1485
imp 1486 80
all 1487
imp 1488 80
* 1 1485
+ 1490 51
= 17 1491
imp 1492 80
all 1493
imp 1494 80
imp 1495 80
imp 1489 1496
imp 1497 80
imp 1498 80
imp 1483 1499
imp 1500 80
imp 1501 80
imp 219 1502
imp 1503 80
imp 1504 80
all 1505
imp 1506 80
imp 1507 80
all 1508
imp 1509 80
refl 5
law 1511
subst 782 5 0 972 1512
spec 780 103 972
subst 1510 0 5 1513 1514
mp 1294 1476 1515
= 1 205
spec 53 1 972
refl 52
law 1519
subst 1517 52 1 1518 1520
subst 95 52 17 1516 1521
intro 1522
intro 1523
gen 1524
gen 1525
gen 1526
gen 1527
mp 788 1267 1528
intro 1529
= 51 212
imp 1531 80
all 1532
imp 1533 80
imp 1534 80
imp 210 1535
imp 1536 80
= 51 232
imp 1538 80
all 1539
imp 1540 80
imp 1541 80
imp 230 1542
imp 1543 80
* 5 118
s 1545
+ 1546 1
= 1547 246
imp 1548 80
all 1549
imp 1550 80
+ 251 1545
= 51 1552
imp 1553 80
all 1554
imp 1555 80
imp 1556 80
imp 1551 1557
imp 1558 80
imp 1544 1559
imp 451 1560
all 1561
all 1562
imp 1537 80
imp 1563 1564
imp 1565 80
imp 1566 80
imp 1537 1567
imp 1568 80
imp 1569 80
all 1570
imp 1571 80
spec 778 51 972
* 51 51
s 1574
= 204 1575
imp 1576 80
all 1577
imp 1578 80
* 1 1575
+ 1580 51
= 51 1581
imp 1582 80
all 1583
imp 1584 80
imp 1585 80
imp 1579 1586
imp 1587 80
* 150 51
s 1589
= 7 1590
imp 1591 80
all 1592
imp 1593 80
* 1 1590
+ 1595 5
= 51 1596
imp 1597 80
all 1598
imp 1599 80
imp 1600 80
imp 1594 1601
imp 1602 80
* 5 103
s 1604
+ 1605 1
* 244 51
s 1607
= 1606 1608
imp 1609 80
all 1610
imp 1611 80
* 1 1608
+ 1613 1604
= 51 1614
imp 1615 80
all 1616
imp 1617 80
imp 1618 80
imp 1612 1619
imp 1620 80
imp 1603 1621
imp 451 1622
all 1623
all 1624
imp 1588 80
imp 1625 1626
imp 1627 80
imp 1628 80
imp 1588 1629
imp 1630 80
spec 1570 51 972
+ 203 0
= 1633 1575
spec 1577 0 972
= 1633 1
+ 51 51
= 1 1575
= 1575 1
= 1 1637
= 1637 1
+ 51 0
s 1642
= 1643 167
add0 51
law 1645
refl 1643
law 1647
subst 1644 1642 51 1646 1648
addS 51 0
law 1650
subst 1641 1643 203 1649 1651
refl 1637
law 1653
subst 1640 1637 203 1652 1654
= 1575 167
spec 53 51 972
refl 1575
law 1658
subst 1656 1574 51 1657 1659
subst 1639 203 1637 1655 1660
subst 1638 1575 1637 1661 1659
+ 1637 0
add0 1637
law 1664
+ 1 0
= 1633 1666
refl 1633
law 1668
subst 1667 203 1637 1655 1669
subst 1636 1663 1637 1665 1670
subst 1636 1637 1575 1662 1671
mp 1634 1635 1672
intro 1673
mp 1579 972 1674
* 0 1575
+ 1676 51
= 51 1677
spec 1583 0 972
= 1 1677
= 1677 1
+ 0 51
spec 3 51 972
+ 1 51
= 1677 1684
= 1676 1
* 0 1637
spec 49 1637 972
= 1676 48
refl 1676
law 1690
subst 1689 1575 1637 1661 1691
subst 1686 1687 0 1688 1692
refl 1677
law 1694
subst 1685 1676 0 1693 1695
subst 1681 1682 51 1683 1696
subst 1680 1677 51 1697 1695
mp 1678 1679 1698
intro 1699
mp 1585 1675 1700
intro 1701
mp 1588 972 1702
= 151 17
imp 1704 80
all 1705
imp 1706 80
spec 163 5 972
= 2 17
imp 1709 80
all 1710
imp 1711 80
= 265 0
imp 1713 80
all 1714
imp 1715 80
= 265 5
imp 1717 80
all 1718
imp 1719 80
imp 88 1720
imp 1716 1721
= 349 17
imp 1723 80
all 1724
imp 1725 80
= 349 5
imp 1727 80
all 1728
imp 1729 80
imp 99 1730
imp 1726 1731
all 1732
spec 116 6 972
spec 1733 0 1734
spec 1722 5 1735
mp 451 1736 972
spec 88 5 972
mp 1712 1737 1738
mp 1707 1708 1739
intro 1740
dne 1741
intro 1742
intro 1743
gen 1744
gen 1745
mp 1625 972 1746
mp 1588 1747 1702
intro 1748
mp 1628 1703 1749
intro 1750
mp 1631 1632 1751
intro 1752
mp 1572 1573 1753
intro 1754
gen 1755
mp 781 1530 1756
intro 1757
* 5 17
= 1759 118
= 612 266
= 349 687
imp 1762 80
all 1763
imp 1764 80
+ 692 118
= 17 1766
imp 1767 80
all 1768
imp 1769 80
imp 1770 80
imp 1765 1771
imp 1772 80
imp 1773 80
imp 685 1774
imp 1775 80
imp 1776 80
imp 219 1777
imp 1778 80
imp 1779 80
all 1780
imp 1781 80
imp 1782 80
all 1783
imp 1784 80
= 349 1306
imp 1786 80
all 1787
imp 1788 80
+ 1311 118
= 17 1790
imp 1791 80
all 1792
imp 1793 80
imp 1794 80
imp 1789 1795
imp 1796 80
imp 1797 80
imp 1303 1798
imp 1799 80
imp 1800 80
imp 219 1801
imp 1802 80
imp 1803 80
all 1804
imp 1805 80
imp 1806 80
all 1807
imp 1808 80
imp 1331 95
imp 1809 1810
= 151 666
imp 1812 80
all 1813
imp 1814 80
imp 1815 1193
all 1816
all 1817
s 581
* 1819 5
s 1820
= 349 1821
imp 1822 80
all 1823
imp 1824 80
* 1 1821
+ 1826 118
= 17 1827
imp 1828 80
all 1829
imp 1830 80
imp 1831 80
imp 1825 1832
imp 1833 80
imp 1834 80
imp 1818 1835
imp 1836 80
imp 1837 80
imp 219 1838
imp 1839 80
imp 1840 80
all 1841
imp 1842 80
imp 1843 80
all 1844
imp 1845 80
= 265 1821
imp 1847 80
all 1848
imp 1849 80
+ 1826 103
= 17 1851
imp 1852 80
all 1853
imp 1854 80
imp 1855 80
imp 1850 1856
imp 1857 80
imp 1858 80
imp 1818 1859
imp 1860 80
imp 1861 80
imp 219 1862
imp 1863 80
imp 1864 80
all 1865
imp 1866 80
imp 1867 80
all 1868
imp 1869 80
imp 1870 95
imp 1846 1871
all 1872
imp 224 1425
all 1874
all 1875
imp 1876 636
imp 1877 80
imp 1878 80
imp 219 1879
imp 1880 80
imp 1881 80
all 1882
imp 1883 80
imp 1884 80
all 1885
imp 1886 80
imp 1876 283
imp 1888 80
imp 1889 80
imp 219 1890
imp 1891 80
imp 1892 80
all 1893
imp 1894 80
imp 1895 80
all 1896
imp 1897 80
imp 1898 95
imp 1887 1899
all 1900
all 1901
spec 652 266 972
spec 1902 103 1903
spec 1873 1 1904
spec 1811 5 1905
mp 712 1906 972
mp 1785 1907 972
subst 1761 1 5 1908 972
intro 1909
mp 714 972 972
intro 1911
intro 1912
mp 716 972 1913
intro 1914
dne 1915
mp 714 1910 1916
intro 1917
mp 712 972 972
intro 1919
intro 1920
mp 716 972 1921
intro 1922
dne 1923
mp 712 1918 1924
intro 1925
mp 717 1926 972
mp 1760 972 1927
intro 1928
gen 1929
mp 719 972 1930
intro 1931
dne 1932
intro 1933
mp 733 972 972
intro 1935
intro 1936
mp 735 972 1937
intro 1938
dne 1939
mp 733 1934 1940
intro 1941
mp 720 972 972
intro 1943
intro 1944
mp 735 972 1945
intro 1946
dne 1947
mp 720 1942 1948
intro 1949
mp 736 972 972
intro 1951
intro 1952
mp 738 972 1953
intro 1954
dne 1955
mp 736 1950 1956
intro 1957
mp 661 972 972
intro 1959
intro 1960
mp 738 972 1961
intro 1962
dne 1963
mp 661 1958 1964
intro 1965
mp 739 972 972
intro 1967
intro 1968
mp 741 972 1969
intro 1970
dne 1971
mp 739 1966 1972
intro 1973
mp 659 972 972
intro 1975
intro 1976
mp 741 972 1977
intro 1978
dne 1979
mp 659 1974 1980
intro 1981
mp 742 1982 972
intro 1983
intro 1984
gen 1985
gen 1986
gen 1987
gen 1988
gen 1989
mp 749 1758 1990
intro 1991
= 151 1304
imp 1993 80
all 1994
imp 1995 80
imp 1996 597
all 1997
all 1998
s 267
* 2000 5
s 2001
= 349 2002
imp 2003 80
all 2004
imp 2005 80
* 1 2002
+ 2007 118
= 17 2008
imp 2009 80
all 2010
imp 2011 80
imp 2012 80
imp 2006 2013
imp 2014 80
imp 2015 80
imp 1999 2016
imp 2017 80
imp 2018 80
imp 219 2019
imp 2020 80
imp 2021 80
all 2022
imp 2023 80
imp 2024 80
all 2025
imp 2026 80
= 265 2002
imp 2028 80
all 2029
imp 2030 80
+ 2007 103
= 17 2032
imp 2033 80
all 2034
imp 2035 80
imp 2036 80
imp 2031 2037
imp 2038 80
imp 2039 80
imp 1999 2040
imp 2041 80
imp 2042 80
imp 219 2043
imp 2044 80
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
all 2049
imp 2050 80
imp 2051 95
imp 2027 2052
all 2053
all 2054
imp 651 2055
all 2056
imp 451 549
all 2058
all 2059
= 349 206
imp 2061 80
all 2062
imp 2063 80
+ 211 118
= 17 2065
imp 2066 80
all 2067
imp 2068 80
imp 2069 80
imp 2064 2070
imp 2071 80
imp 2072 80
imp 2060 2073
imp 2074 80
imp 2075 80
imp 219 2076
imp 2077 80
imp 2078 80
all 2079
imp 2080 80
imp 2081 80
all 2082
imp 2083 80
imp 2060 484
imp 2085 80
imp 2086 80
imp 219 2087
imp 2088 80
imp 2089 80
all 2090
imp 2091 80
imp 2092 80
all 2093
imp 2094 80
imp 2095 95
imp 2084 2096
all 2097
all 2098
ind 651
= 17 1
imp 451 597
all 2102
all 2103
imp 2104 484
imp 2105 80
imp 2106 80
imp 219 2107
imp 2108 80
imp 2109 80
all 2110
imp 2111 80
imp 2112 80
all 2113
imp 2114 80
imp 2115 496
spec 498 17 972
spec 2116 1 2117
mp 2095 2118 972
refl 1
law 2120
subst 850 1 51 2119 2121
spec 2116 5 2117
mp 2084 2123 972
subst 2101 51 1 2122 2124
intro 2125
intro 2126
gen 2127
gen 2128
mp 2099 2100 2129
imp 665 260
all 2131
all 2132
imp 2133 701
imp 2134 80
imp 2135 80
imp 219 2136
imp 2137 80
imp 2138 80
all 2139
imp 2140 80
imp 2141 80
all 2142
imp 2143 80
* 1 118
= 17 2145
imp 2146 80
imp 2144 2147
imp 2148 80
imp 2149 80
all 2150
= 151 1819
imp 2152 80
all 2153
imp 2154 80
imp 2155 260
all 2156
all 2157
s 529
* 2159 5
s 2160
= 265 2161
imp 2162 80
all 2163
imp 2164 80
* 1 2161
+ 2166 103
= 17 2167
imp 2168 80
all 2169
imp 2170 80
imp 2171 80
imp 2165 2172
imp 2173 80
imp 2174 80
imp 2158 2175
imp 2176 80
imp 2177 80
imp 219 2178
imp 2179 80
imp 2180 80
all 2181
imp 2182 80
imp 2183 80
all 2184
imp 2185 80
imp 1300 682
all 2187
all 2188
imp 2189 1320
imp 2190 80
imp 2191 80
imp 219 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
imp 2197 80
all 2198
imp 2199 80
* 1 266
= 5 2201
imp 2202 80
imp 2200 2203
imp 2204 80
imp 2205 80
all 2206
imp 2207 80
imp 2186 2208
imp 533 682
all 2210
all 2211
imp 2212 569
imp 2213 80
imp 2214 80
imp 219 2215
imp 2216 80
imp 2217 80
all 2218
imp 2219 80
imp 2220 80
all 2221
imp 2222 80
* 1 452
= 5 2224
imp 2225 80
imp 1137 2226
imp 2227 80
imp 2228 80
all 2229
imp 2230 80
imp 2223 2231
all 2232
spec 622 103 972
spec 2233 17 2234
spec 2209 5 2235
mp 2027 2236 972
= 17 2201
imp 2238 80
imp 2200 2239
imp 2240 80
imp 2241 80
all 2242
= 349 2161
imp 2244 80
all 2245
imp 2246 80
+ 2166 118
= 17 2248
imp 2249 80
all 2250
imp 2251 80
imp 2252 80
imp 2247 2253
imp 2254 80
imp 2255 80
imp 2158 2256
imp 2257 80
imp 2258 80
imp 219 2259
imp 2260 80
imp 2261 80
all 2262
imp 2263 80
imp 2264 80
all 2265
imp 2266 80
s 240
= 151 2268
imp 2269 80
all 2270
imp 2271 80
imp 2272 682
all 2273
all 2274
s 1304
* 2276 5
s 2277
= 265 2278
imp 2279 80
all 2280
imp 2281 80
* 1 2278
+ 2283 103
= 17 2284
imp 2285 80
all 2286
imp 2287 80
imp 2288 80
imp 2282 2289
imp 2290 80
imp 2291 80
imp 2275 2292
imp 2293 80
imp 2294 80
imp 219 2295
imp 2296 80
imp 2297 80
all 2298
imp 2299 80
imp 2300 80
all 2301
imp 2302 80
imp 1815 1123
all 2304
all 2305
imp 2306 1859
imp 2307 80
imp 2308 80
imp 219 2309
imp 2310 80
imp 2311 80
all 2312
imp 2313 80
imp 2314 80
all 2315
imp 2316 80
imp 2317 2226
imp 2318 80
imp 2319 80
all 2320
imp 2321 80
imp 2303 2322
imp 533 1123
all 2324
all 2325
imp 2326 569
imp 2327 80
imp 2328 80
imp 219 2329
imp 2330 80
imp 2331 80
all 2332
imp 2333 80
imp 2334 80
all 2335
imp 2336 80
* 1 220
= 5 2338
imp 2339 80
imp 1207 2340
imp 2341 80
imp 2342 80
all 2343
imp 2344 80
imp 2337 2345
all 2346
spec 622 118 972
spec 2347 103 2348
spec 2323 5 2349
mp 2267 2350 972
= 103 17
= 118 1
* 17 452
= 2354 1
mp 2238 972 972
intro 2356
intro 2357
mp 2240 972 2358
intro 2359
dne 2360
refl 17
law 2362
subst 1096 17 2201 2361 2363
= 2354 2224
imp 2189 1798
imp 2366 80
imp 2367 80
imp 219 2368
imp 2369 80
imp 2370 80
all 2371
imp 2372 80
imp 2373 80
all 2374
imp 2375 80
+ 267 1
= 2377 1821
imp 2378 80
all 2379
imp 2380 80
+ 1826 266
= 17 2382
imp 2383 80
all 2384
imp 2385 80
imp 2386 80
imp 2381 2387
imp 2388 80
imp 2389 80
imp 2306 2390
imp 2391 80
imp 2392 80
imp 219 2393
imp 2394 80
imp 2395 80
all 2396
imp 2397 80
imp 2398 80
all 2399
imp 2400 80
imp 2317 2101
imp 2401 2402
= 151 1107
imp 2404 80
all 2405
imp 2406 80
imp 2407 1193
all 2408
all 2409
* 2268 5
s 2411
= 349 2412
imp 2413 80
all 2414
imp 2415 80
* 1 2412
+ 2417 118
= 17 2418
imp 2419 80
all 2420
imp 2421 80
imp 2422 80
imp 2416 2423
imp 2424 80
imp 2425 80
imp 2410 2426
imp 2427 80
imp 2428 80
imp 219 2429
imp 2430 80
imp 2431 80
all 2432
imp 2433 80
imp 2434 80
all 2435
imp 2436 80
= 265 2412
imp 2438 80
all 2439
imp 2440 80
+ 2417 103
= 17 2442
imp 2443 80
all 2444
imp 2445 80
imp 2446 80
imp 2441 2447
imp 2448 80
imp 2449 80
imp 2410 2450
imp 2451 80
imp 2452 80
imp 219 2453
imp 2454 80
imp 2455 80
all 2456
imp 2457 80
imp 2458 80
all 2459
imp 2460 80
imp 2461 95
imp 2437 2462
all 2463
spec 2464 5 972
spec 2403 1 2465
= 103 750
imp 2467 80
imp 2376 2468
mp 2376 972 972
intro 2470
intro 2471
mp 2469 972 2472
intro 2473
dne 2474
mp 2376 2466 2475
mp 2200 972 972
intro 2477
intro 2478
mp 2240 972 2479
intro 2480
dne 2481
mp 2200 2476 2482
refl 750
law 2484
subst 2365 5 1 2483 2485
subst 2355 2201 17 2364 2486
mp 2467 972 972
intro 2488
intro 2489
mp 2469 972 2490
intro 2491
dne 2492
subst 2353 750 17 2487 2493
mp 2352 972 2494
intro 2495
gen 2496
mp 2243 2351 2497
intro 2498
dne 2499
mp 37 972 2500
intro 2501
gen 2502
mp 2151 2237 2503
intro 2504
dne 2505
intro 2506
intro 2507
gen 2508
gen 2509
intro 2510
gen 2511
mp 2057 2130 2512
gen 2513
mp 653 1992 2514
intro 2515
imp 2151 80
= 103 2201
imp 2518 80
imp 2200 2519
imp 2520 80
imp 2521 80
all 2522
imp 2523 80
* 267 17
s 2525
= 7 2526
imp 2527 80
all 2528
imp 2529 80
* 1 2526
+ 2531 5
= 103 2532
imp 2533 80
all 2534
imp 2535 80
imp 2536 80
imp 2530 2537
imp 2538 80
imp 2539 80
all 2540
= 266 232
imp 2542 80
all 2543
imp 2544 80
imp 2545 80
imp 230 2546
imp 2547 80
imp 2548 80
all 2549
imp 2550 80
all 2551
spec 527 5 972
spec 2552 1 2553
spec 525 103 2554
= 118 2224
imp 2556 80
imp 2317 2557
imp 2558 80
imp 2559 80
all 2560
imp 2561 80
spec 2560 1 972
= 118 212
imp 2564 80
all 2565
imp 2566 80
imp 2567 80
imp 210 2568
imp 2569 80
= 452 232
imp 2571 80
all 2572
imp 2573 80
imp 2574 80
imp 230 2575
imp 2576 80
= 452 252
imp 2578 80
all 2579
imp 2580 80
imp 2581 80
imp 250 2582
imp 2583 80
imp 2577 2584
imp 665 2585
all 2586
all 2587
= 151 687
imp 2589 80
all 2590
imp 2591 80
+ 692 17
= 118 2593
imp 2594 80
all 2595
imp 2596 80
imp 2597 80
imp 2592 2598
imp 2599 80
imp 2600 80
imp 2588 2601
imp 2602 80
imp 2603 80
imp 2570 2604
imp 2605 80
imp 2606 80
all 2607
imp 2608 80
spec 2198 17 972
* 51 17
s 2611
= 204 2612
imp 2613 80
all 2614
imp 2615 80
* 1 2612
+ 2617 51
= 103 2618
imp 2619 80
all 2620
imp 2621 80
imp 2622 80
imp 2616 2623
imp 2624 80
* 150 118
s 2626
= 7 2627
imp 2628 80
all 2629
imp 2630 80
* 1 2627
+ 2632 5
= 266 2633
imp 2634 80
all 2635
imp 2636 80
imp 2637 80
imp 2631 2638
imp 2639 80
* 244 118
s 2641
= 584 2642
imp 2643 80
all 2644
imp 2645 80
* 1 2642
+ 2647 582
= 266 2648
imp 2649 80
all 2650
imp 2651 80
imp 2652 80
imp 2646 2653
imp 2654 80
imp 2640 2655
imp 224 2656
all 2657
all 2658
imp 2659 2540
imp 2660 80
imp 2661 80
imp 2625 2662
imp 2663 80
spec 2607 5 972
mp 2625 972 972
= 265 1819
imp 2667 80
all 2668
imp 2669 80
* 264 266
s 2671
= 7 2672
imp 2673 80
all 2674
imp 2675 80
* 1 2672
+ 2677 5
= 452 2678
imp 2679 80
all 2680
imp 2681 80
imp 2682 80
imp 2676 2683
imp 2684 80
s 264
* 2686 266
s 2687
= 243 2688
imp 2689 80
all 2690
imp 2691 80
* 1 2688
+ 2693 241
= 452 2694
imp 2695 80
all 2696
imp 2697 80
imp 2698 80
imp 2692 2699
imp 2700 80
imp 2685 2701
imp 2670 2702
* 150 452
s 2704
= 7 2705
imp 2706 80
all 2707
imp 2708 80
* 1 2705
+ 2710 5
= 220 2711
imp 2712 80
all 2713
imp 2714 80
imp 2715 80
imp 2709 2716
imp 2717 80
* 244 452
s 2719
= 669 2720
imp 2721 80
all 2722
imp 2723 80
* 1 2720
+ 2725 667
= 220 2726
imp 2727 80
all 2728
imp 2729 80
imp 2730 80
imp 2724 2731
imp 2732 80
imp 2718 2733
imp 2272 2734
all 2735
spec 2736 5 972
spec 2703 1 2737
= 1171 1304
imp 2739 80
all 2740
imp 2741 80
= 265 581
imp 2743 80
all 2744
imp 2745 80
= 1403 5
imp 2747 80
all 2748
imp 2749 80
imp 2750 1720
imp 2746 2751
spec 1733 452 1734
spec 2752 529 2753
mp 224 2754 972
spec 93 452 972
mp 2742 2755 2756
mp 1996 2738 2757
mp 2640 2758 972
intro 2759
intro 2760
gen 2761
gen 2762
mp 2659 972 2763
mp 2539 2764 972
intro 2765
mp 2661 2666 2766
intro 2767
mp 2664 2665 2768
intro 2769
mp 2609 2610 2770
intro 2771
mp 2200 972 2772
* 2000 17
s 2774
= 455 2775
imp 2776 80
all 2777
imp 2778 80
* 1 2775
+ 2780 453
= 103 2781
imp 2782 80
all 2783
imp 2784 80
imp 2785 80
imp 2779 2786
imp 2787 80
= 349 2775
imp 2789 80
all 2790
imp 2791 80
+ 2780 118
= 103 2793
imp 2794 80
all 2795
imp 2796 80
imp 2797 80
imp 2792 2798
imp 2799 80
* 2159 103
s 2801
= 2377 2802
imp 2803 80
all 2804
imp 2805 80
* 1 2802
+ 2807 266
= 118 2808
imp 2809 80
all 2810
imp 2811 80
imp 2812 80
imp 2806 2813
imp 2814 80
= 7 2802
imp 2816 80
all 2817
imp 2818 80
+ 2807 5
= 118 2820
imp 2821 80
all 2822
imp 2823 80
imp 2824 80
imp 2819 2825
imp 2826 80
imp 2827 2353
imp 2815 2828
* 2276 118
s 2830
= 151 2831
imp 2832 80
all 2833
imp 2834 80
* 1 2831
+ 2836 17
= 266 2837
imp 2838 80
all 2839
imp 2840 80
imp 2841 80
imp 2835 2842
imp 2843 80
= 7 2831
imp 2845 80
all 2846
imp 2847 80
+ 2836 5
= 266 2849
imp 2850 80
all 2851
imp 2852 80
imp 2853 80
imp 2848 2854
imp 2855 80
imp 2856 95
imp 2844 2857
all 2858
= 151 2672
imp 2860 80
all 2861
imp 2862 80
+ 2677 17
= 452 2864
imp 2865 80
all 2866
imp 2867 80
imp 2868 80
imp 2863 2869
imp 2870 80
imp 2685 95
imp 2871 2872
all 2873
all 2874
= 220 421
imp 2876 80
all 2877
imp 2878 80
imp 2879 80
imp 419 2880
imp 2881 80
= 220 433
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
imp 432 2887
imp 2888 80
imp 2889 95
imp 2882 2890
all 2891
all 2892
all 2893
spec 446 17 972
spec 2894 5 2895
spec 2875 348 2896
spec 2859 103 2897
spec 2829 2201 2898
mp 2800 2899 972
= 2377 267
imp 2901 80
all 2902
imp 2903 80
+ 529 1
= 2905 529
imp 2906 80
all 2907
imp 2908 80
* 529 103
s 2910
= 7 2911
imp 2912 80
all 2913
imp 2914 80
* 1 2911
+ 2916 5
= 118 2917
imp 2918 80
all 2919
imp 2920 80
imp 2921 80
imp 2915 2922
imp 2923 80
= 536 2802
imp 2925 80
all 2926
imp 2927 80
+ 2807 534
= 118 2929
imp 2930 80
all 2931
imp 2932 80
imp 2933 80
imp 2928 2934
imp 2935 80
imp 2924 2936
imp 2909 2937
imp 1996 2656
all 2939
spec 2940 118 972
spec 2938 1 2941
spec 83 348 972
mp 2904 2942 2943
mp 2539 2944 972
mp 2788 2900 2945
mp 2518 2773 2946
intro 2947
mp 2521 2563 2948
intro 2949
mp 2562 972 2950
intro 2951
gen 2952
mp 2541 2555 2953
intro 2954
dne 2955
intro 2956
mp 568 972 972
intro 2958
intro 2959
mp 570 972 2960
intro 2961
dne 2962
mp 568 2957 2963
intro 2964
mp 552 972 972
intro 2966
intro 2967
mp 570 972 2968
intro 2969
dne 2970
mp 552 2965 2971
intro 2972
mp 571 972 972
intro 2974
intro 2975
mp 573 972 2976
intro 2977
dne 2978
mp 571 2973 2979
intro 2980
mp 219 972 972
intro 2982
intro 2983
mp 573 972 2984
intro 2985
dne 2986
mp 219 2981 2987
intro 2988
mp 574 2989 972
mp 2524 972 2990
intro 2991
gen 2992
mp 576 972 2993
intro 2994
dne 2995
mp 2517 972 2996
intro 2997
gen 2998
mp 579 972 2999
intro 3000
dne 3001
intro 3002
gen 3003
gen 3004
gen 3005
mp 623 2516 3006
intro 3007
imp 408 80
all 3009
* 415 1
+ 3011 5
= 3012 17
imp 3013 80
all 3014
imp 3015 80
imp 3016 80
imp 432 3017
imp 3018 80
imp 3019 80
all 3020
imp 3021 80
* 167 5
spec 516 3023 972
spec 3022 17 3024
imp 440 80
all 3026
imp 3027 80
spec 3026 1 972
= 3012 266
imp 3030 80
all 3031
imp 3032 80
imp 3033 80
imp 432 3034
imp 3035 80
imp 3036 440
* 150 266
s 3038
= 7 3039
imp 3040 80
all 3041
imp 3042 80
* 3039 1
+ 3044 5
= 3045 452
imp 3046 80
all 3047
imp 3048 80
imp 3049 80
imp 3043 3050
imp 3051 80
* 1 3039
+ 3053 5
= 452 3054
imp 3055 80
all 3056
imp 3057 80
imp 3058 80
imp 3043 3059
imp 3060 80
imp 3052 3061
all 3062
= 401 220
imp 3064 80
all 3065
imp 3066 80
imp 3067 80
imp 230 3068
imp 3069 80
= 220 232
imp 3071 80
all 3072
imp 3073 80
imp 3074 80
imp 230 3075
imp 3076 80
imp 3070 3077
all 3078
all 3079
spec 521 103 972
spec 3080 17 3081
spec 3063 5 3082
spec 3037 1 3083
mp 408 3084 972
mp 239 3029 3085
intro 3086
mp 3028 972 3087
intro 3088
gen 3089
mp 3010 3025 3090
intro 3091
dne 3092
gen 3093
gen 3094
gen 3095
mp 528 3008 3096
intro 3097
mp 230 972 972
intro 3099
intro 3100
mp 407 972 3101
intro 3102
dne 3103
mp 230 972 3104
mp 405 972 972
intro 3106
intro 3107
mp 407 972 3108
intro 3109
dne 3110
spec 423 1 972
= 266 1
* 415 5
+ 3114 17
= 3115 42
= 3011 420
spec 63 226 972
spec 3117 1 3118
refl 401
law 3120
subst 3116 400 231 3119 3121
= 1 3115
subst 3123 401 118 972 3121
subst 3113 401 232 3122 3124
mp 233 3112 3125
intro 3126
mp 425 972 3127
intro 3128
gen 3129
mp 404 3111 3130
intro 3131
dne 3132
mp 236 3105 3133
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
gen 3139
mp 522 3098 3140
intro 3141
= 386 150
imp 3143 80
all 3144
imp 3145 80
imp 3146 80
imp 385 3147
imp 3148 80
imp 3149 80
all 3150
imp 3151 80
imp 515 3152
all 3153
= 7 150
imp 3155 80
all 3156
imp 3157 80
* 150 1
+ 3159 5
= 3160 0
imp 3161 80
all 3162
imp 3163 80
imp 3164 80
imp 3158 3165
imp 3166 80
imp 3167 80
all 3168
imp 3169 80
ind 515
+ 55 0
= 3172 0
imp 3173 80
all 3174
imp 3175 80
imp 3176 80
imp 504 3177
imp 3178 80
spec 3168 0 972
spec 504 1 972
mp 504 972 3181
* 167 0
+ 3183 0
= 3184 0
spec 3174 0 972
* 6 0
+ 3187 0
= 3188 1
mul0 167
law 3190
add0 3183
law 3192
subst 3189 3183 0 3191 3193
mp 3185 3186 3194
intro 3195
mp 3176 3182 3196
intro 3197
mp 3179 3180 3198
intro 3199
mp 3170 3171 3200
= 7 348
imp 3202 80
all 3203
imp 3204 80
+ 357 5
= 3206 264
imp 3207 80
all 3208
imp 3209 80
imp 3210 80
imp 3205 3211
imp 3212 80
imp 3213 80
all 3214
imp 3215 80
mp 509 972 972
intro 3217
intro 3218
mp 511 972 3219
intro 3220
dne 3221
= 7 267
imp 3223 80
all 3224
imp 3225 80
* 267 1
+ 3227 5
= 3228 348
imp 3229 80
all 3230
imp 3231 80
imp 3232 80
imp 3226 3233
imp 3234 80
imp 3235 80
all 3236
imp 3237 80
= 6 264
imp 3239 80
+ 244 1
= 3241 348
imp 3242 80
all 3243
imp 3244 80
+ 357 150
= 3246 264
imp 3247 80
all 3248
imp 3249 80
imp 3250 80
imp 3245 3251
imp 3252 80
spec 3236 6 972
= 151 348
imp 3255 80
all 3256
imp 3257 80
= 150 1
imp 3259 80
+ 2686 1
= 3261 5
imp 3262 80
all 3263
imp 3264 80
imp 3260 3265
imp 1720 3266
spec 189 6 972
spec 3267 264 3268
mp 3258 3269 972
mp 3240 3270 972
mp 3245 972 3271
+ 373 6
= 3273 150
spec 3248 1 972
+ 354 150
= 3276 1
s 386
+ 354 17
s 3279
= 3280 167
refl 3278
law 3282
subst 3281 386 17 972 3283
addS 373 5
law 3285
subst 3277 3278 150 3284 3286
mp 3274 3275 3287
intro 3288
mp 3250 3272 3289
intro 3290
mp 3253 3254 3291
intro 3292
mp 3238 972 3293
intro 3294
= 500 348
imp 3296 80
all 3297
imp 3298 80
+ 357 0
= 3300 264
imp 3301 80
all 3302
imp 3303 80
imp 3304 80
imp 3299 3305
imp 3306 80
spec 3236 0 972
spec 504 103 972
mp 3299 972 3309
* 264 167
+ 3311 0
= 3312 150
spec 3302 167 972
* 348 6
+ 3315 0
= 3316 1
+ 373 264
+ 354 348
= 3319 1
+ 61 1
+ 61 150
= 3321 3322
= 1 348
= 1 150
refl 6
law 3326
subst 3325 6 264 972 3327
refl 264
law 3329
subst 3324 264 6 3328 3330
+ 55 6
refl 3332
law 3333
subst 3323 6 264 3331 3334
subst 3320 3273 150 3287 3335
mulS 264 1
law 3337
add0 3311
law 3339
subst 3317 3311 3318 3338 3340
subst 3317 3318 150 3336 3341
mp 3313 3314 3342
intro 3343
mp 3304 3310 3344
intro 3345
mp 3307 3308 3346
intro 3347
mp 3238 972 3348
intro 3349
mp 3240 3295 3350
intro 3351
dne 3352
mp 3238 972 3353
intro 3354
gen 3355
mp 508 3222 3356
intro 3357
dne 3358
intro 3359
mp 385 972 972
intro 3361
intro 3362
mp 511 972 3363
intro 3364
dne 3365
mp 385 3360 3366
mp 3216 972 3367
intro 3368
gen 3369
mp 514 972 3370
intro 3371
dne 3372
intro 3373
gen 3374
mp 3154 3201 3375
gen 3376
mp 517 3142 3377
intro 3378
imp 88 504
spec 157 0 972
spec 3380 1 3381
spec 88 1 972
mp 88 3382 3383
gen 3384
mp 505 3379 3385
intro 3386
= 5 51
= 17 51
= 349 2612
imp 3390 80
all 3391
imp 3392 80
+ 2617 118
= 103 3394
imp 3395 80
all 3396
imp 3397 80
imp 3398 80
imp 3393 3399
imp 3400 80
= 7 2612
imp 3402 80
all 3403
imp 3404 80
+ 2617 5
= 103 3406
imp 3407 80
all 3408
imp 3409 80
imp 3410 80
imp 3405 3411
imp 3412 80
= 103 1
imp 3413 3414
imp 3401 3415
* 51 103
s 3417
= 151 3418
imp 3419 80
all 3420
imp 3421 80
* 1 3418
+ 3423 17
= 118 3424
imp 3425 80
all 3426
imp 3427 80
imp 3428 80
imp 3422 3429
imp 3430 80
= 7 3418
imp 3432 80
all 3433
imp 3434 80
+ 3423 5
= 118 3436
imp 3437 80
all 3438
imp 3439 80
imp 3440 80
imp 3435 3441
imp 3442 80
imp 3443 95
imp 3431 3444
all 3445
= 452 421
imp 3447 80
all 3448
imp 3449 80
imp 3450 80
imp 419 3451
imp 3452 80
= 452 433
imp 3454 80
all 3455
imp 3456 80
imp 3457 80
imp 432 3458
imp 3459 80
imp 3460 95
imp 3453 3461
all 3462
all 3463
all 3464
spec 446 5 972
spec 3465 1 3466
spec 444 0 3467
spec 3446 17 3468
spec 3416 51 3469
mp 483 3470 972
mp 219 3471 972
intro 3472
mp 483 972 972
intro 3474
intro 3475
mp 485 972 3476
intro 3477
dne 3478
mp 483 3473 3479
intro 3480
mp 471 972 972
intro 3482
intro 3483
mp 485 972 3484
intro 3485
dne 3486
mp 471 3481 3487
intro 3488
mp 486 972 972
intro 3490
intro 3491
mp 488 972 3492
intro 3493
dne 3494
mp 486 3489 3495
intro 3496
mp 488 972 2984
intro 3498
dne 3499
mp 219 3497 3500
intro 3501
mp 489 3502 972
mp 3389 972 3503
intro 3504
gen 3505
mp 491 972 3506
intro 3507
dne 3508
mp 3388 972 3509
intro 3510
gen 3511
mp 494 972 3512
intro 3513
dne 3514
intro 3515
gen 3516
gen 3517
mp 499 3387 3518
intro 3519
+ 3011 17
= 3521 266
imp 3522 80
all 3523
imp 3524 80
imp 3525 80
imp 419 3526
imp 3527 80
* 348 266
s 3529
= 265 3530
imp 3531 80
all 3532
imp 3533 80
* 3530 1
+ 3535 103
= 3536 452
imp 3537 80
all 3538
imp 3539 80
imp 3540 80
imp 3534 3541
imp 3542 80
= 7 3530
imp 3544 80
all 3545
imp 3546 80
+ 3535 5
= 3548 452
imp 3549 80
all 3550
imp 3551 80
imp 3552 80
imp 3547 3553
imp 3554 80
imp 3555 2101
imp 3543 3556
* 267 452
s 3558
= 151 3559
imp 3560 80
all 3561
imp 3562 80
* 3559 1
+ 3564 17
= 3565 220
imp 3566 80
all 3567
imp 3568 80
imp 3569 80
imp 3563 3570
imp 3571 80
= 7 3559
imp 3573 80
all 3574
imp 3575 80
+ 3564 5
= 3577 220
imp 3578 80
all 3579
imp 3580 80
imp 3581 80
imp 3576 3582
imp 3583 80
imp 3584 95
imp 3572 3585
all 3586
= 374 581
imp 3588 80
all 3589
imp 3590 80
imp 3591 80
imp 372 3592
imp 3593 80
= 386 581
imp 3595 80
all 3596
imp 3597 80
imp 3598 80
imp 385 3599
imp 3600 80
imp 3601 95
imp 3594 3602
all 3603
all 3604
spec 398 118 972
spec 3605 225 3606
spec 3587 5 3607
spec 3557 1 3608
* 1 3530
+ 3610 5
= 452 3611
imp 3612 80
all 3613
imp 3614 80
imp 3615 80
imp 3547 3616
imp 3617 80
imp 3618 3555
* 2705 1
+ 3620 5
= 3621 220
imp 3622 80
all 3623
imp 3624 80
imp 3625 80
imp 2709 3626
imp 3627 80
imp 2718 3628
all 3629
= 581 232
imp 3631 80
all 3632
imp 3633 80
imp 3634 80
imp 230 3635
imp 3636 80
= 401 581
imp 3638 80
all 3639
imp 3640 80
imp 3641 80
imp 230 3642
imp 3643 80
imp 3637 3644
all 3645
all 3646
spec 412 118 972
spec 3647 103 3648
spec 3630 17 3649
spec 3619 5 3650
mp 428 3651 972
mp 3528 3609 3652
spec 3619 1 3650
mp 440 3654 972
mp 3036 3653 3655
intro 3656
intro 3657
gen 3658
gen 3659
gen 3660
gen 3661
gen 3662
mp 447 3520 3663
intro 3664
mp 238 972 3101
intro 3666
dne 3667
mp 230 972 3668
mp 236 972 972
intro 3670
intro 3671
mp 238 972 3672
intro 3673
dne 3674
spec 3523 1 972
= 3115 1
= 1 266
refl 118
law 3679
subst 3678 118 232 972 3680
subst 3677 232 118 3681 3122
mp 402 3676 3682
intro 3683
mp 3525 972 3684
intro 3685
gen 3686
mp 235 3675 3687
intro 3688
dne 3689
mp 405 3669 3690
intro 3691
intro 3692
gen 3693
gen 3694
gen 3695
gen 3696
mp 413 3665 3697
intro 3698
imp 359 80
all 3700
= 355 3279
+ 1 118
+ 1 103
= 3703 3704
= 118 103
imp 3705 3706
+ 1 266
= 3708 13
= 266 5
imp 3709 3710
all 3711
spec 46 103 972
spec 3712 17 3713
spec 3707 354 3714
+ 2525 118
= 3716 1
= 452 1
+ 3227 103
+ 2525 103
= 3719 3720
= 8 103
imp 3722 80
all 3723
imp 3724 80
imp 3725 2101
imp 112 3726
spec 193 5 972
spec 3727 1 3728
= 265 267
imp 3730 80
all 3731
imp 3732 80
= 349 529
imp 3734 80
all 3735
imp 3736 80
+ 268 103
= 3738 452
+ 3227 118
= 3740 452
imp 3741 178
imp 3739 3742
imp 3737 3743
= 2377 1304
imp 3745 80
all 3746
imp 3747 80
+ 686 118
= 3749 220
* 529 1
+ 3751 266
= 3752 220
imp 3753 178
imp 3750 3754
imp 3748 3755
all 3756
= 2905 1819
imp 3758 80
all 3759
imp 3760 80
+ 1305 266
= 3762 581
* 1304 1
+ 3764 17
= 3765 581
imp 3766 178
imp 3763 3767
imp 3761 3768
all 3769
all 3770
= 349 2268
imp 3772 80
all 3773
imp 3774 80
+ 1820 103
= 3776 240
* 1819 1
+ 3778 17
= 3779 240
imp 3780 178
imp 3777 3781
imp 3775 3782
all 3783
all 3784
all 3785
= 355 666
= 358 666
imp 3788 178
imp 3787 3789
imp 353 3790
all 3791
all 3792
all 3793
all 3794
spec 367 266 972
spec 3795 118 3796
spec 3786 17 3797
spec 3771 103 3798
spec 3757 1 3799
spec 3744 5 3800
mp 3733 3801 972
mp 359 3802 972
mp 356 3803 972
mp 99 3729 3804
= 2377 529
imp 3806 80
all 3807
imp 3808 80
= 3716 452
= 3719 452
imp 3811 3725
imp 3810 3812
imp 3809 3813
= 2905 1304
imp 3815 80
all 3816
imp 3817 80
+ 686 266
= 3819 220
+ 3751 118
= 3821 220
imp 3822 178
imp 3820 3823
imp 3818 3824
all 3825
+ 1304 1
= 3827 1819
imp 3828 80
all 3829
imp 3830 80
+ 1305 452
= 3832 581
imp 3833 3767
imp 3831 3834
all 3835
all 3836
spec 3786 103 3797
spec 3837 17 3838
spec 3826 5 3839
spec 3814 1 3840
mp 353 3841 972
mp 356 3842 972
mp 359 3843 972
mp 178 3805 3844
subst 782 5 1 3845 1512
subst 850 1 5 3846 2121
refl 3279
law 3848
subst 3721 5 1 3847 3849
= 1 3738
refl 358
law 3852
subst 3851 358 266 972 3853
subst 3718 358 3279 3850 3854
subst 3717 266 3279 3855 972
mp 3702 3715 3856
mp 2352 972 3857
intro 3858
gen 3859
mp 3701 972 3860
intro 3861
dne 3862
mp 37 972 3863
intro 3864
gen 3865
mp 377 972 3866
intro 3867
dne 3868
intro 3869
mp 390 972 972
intro 3871
intro 3872
mp 392 972 3873
intro 3874
dne 3875
mp 390 3870 3876
intro 3877
mp 392 972 3363
intro 3879
dne 3880
mp 385 3878 3881
intro 3882
mp 393 3883 972
intro 3884
mp 378 972 972
intro 3886
intro 3887
mp 380 972 3888
intro 3889
dne 3890
mp 378 3885 3891
intro 3892
mp 372 972 972
intro 3894
intro 3895
mp 380 972 3896
intro 3897
dne 3898
mp 372 3893 3899
intro 3900
mp 381 3901 972
intro 3902
intro 3903
gen 3904
gen 3905
gen 3906
gen 3907
mp 399 3699 3908
intro 3909
s 3716
+ 3911 1
= 3912 3716
imp 3913 80
all 3914
imp 3915 80
spec 163 355 972
+ 3738 1
= 3918 3716
imp 3919 80
all 3920
imp 3921 80
= 3912 3738
imp 3923 80
all 3924
imp 3925 80
+ 2910 266
s 3927
+ 3928 1
* 529 17
+ 3930 118
= 3929 3931
imp 3932 80
all 3933
imp 3934 80
+ 3931 1
= 3936 5
imp 3937 80
all 3938
imp 3939 80
= 3929 5
imp 3941 80
all 3942
imp 3943 80
imp 3940 3944
imp 3935 3945
* 1304 118
+ 3947 452
s 3948
+ 3949 1
= 3950 17
imp 3951 80
all 3952
imp 3953 80
= 3950 5
imp 3955 80
all 3956
imp 3957 80
imp 99 3958
imp 3954 3959
all 3960
s 355
spec 116 3962 972
spec 3961 358 3963
spec 3946 355 3964
+ 2525 267
+ 3966 1
= 3967 3738
imp 3968 80
all 3969
imp 3970 80
= 3912 3966
imp 3972 80
all 3973
imp 3974 80
+ 2910 529
= 3929 3976
imp 3977 80
all 3978
imp 3979 80
+ 3976 1
= 3981 5
imp 3982 80
all 3983
imp 3984 80
imp 3985 3944
imp 3980 3986
spec 3961 3319 3963
spec 3987 358 3988
+ 2525 348
+ 3990 1
= 3991 3966
imp 3992 80
all 3993
imp 3994 80
= 3912 3990
imp 3996 80
all 3997
imp 3998 80
+ 2910 267
= 3929 4000
imp 4001 80
all 4002
imp 4003 80
+ 4000 1
= 4005 5
imp 4006 80
all 4007
imp 4008 80
imp 4009 3944
imp 4004 4010
+ 354 264
spec 3961 4012 3963
spec 4011 3319 4013
= 3962 4012
= 3911 1
imp 4016 3944
spec 101 3962 972
spec 4017 4012 4018
= 1 3990
addS 354 103
law 4021
refl 4012
law 4023
subst 4020 4012 3962 4022 4024
mp 4015 4019 4025
mp 3999 4014 4026
+ 2525 1
= 4028 2525
imp 4029 80
all 4030
imp 4031 80
+ 2910 1
= 4033 2910
imp 4034 80
all 4035
imp 4036 80
= 2377 5
imp 4038 80
all 4039
imp 4040 80
+ 2910 5
= 4005 4042
imp 4043 80
all 4044
imp 4045 80
imp 4041 4046
imp 4037 4047
+ 3947 1
= 4049 3947
imp 4050 80
all 4051
imp 4052 80
+ 3947 17
+ 4054 1
+ 3947 5
= 4055 4056
imp 4057 80
all 4058
imp 4059 80
imp 99 4060
imp 4053 4061
all 4062
* 1819 266
+ 4064 1
= 4065 103
imp 4066 80
all 4067
imp 4068 80
+ 4064 17
+ 4070 1
= 4071 126
imp 4072 80
all 4073
imp 4074 80
imp 99 4075
imp 4069 4076
all 4077
all 4078
spec 135 354 972
spec 4079 354 4080
spec 4063 264 4081
spec 4048 348 4082
spec 83 354 972
mp 4032 4083 4084
mp 353 4085 972
mp 3995 4027 4086
mp 3975 3989 4087
+ 268 1
= 4089 3738
imp 4090 80
all 4091
imp 4092 80
= 3967 268
imp 4094 80
all 4095
imp 4096 80
= 3981 3930
imp 4098 80
all 4099
imp 4100 80
+ 3930 1
= 4102 5
imp 4103 80
all 4104
imp 4105 80
imp 4106 3985
imp 4101 4107
+ 3947 1304
+ 4109 1
= 4110 17
imp 4111 80
all 4112
imp 4113 80
= 4110 5
imp 4115 80
all 4116
imp 4117 80
imp 99 4118
imp 4114 4119
all 4120
spec 116 3319 972
spec 4121 357 4122
spec 4108 358 4123
* 267 150
+ 4125 1
= 4126 268
imp 4127 80
all 4128
imp 4129 80
= 3967 4125
imp 4131 80
all 4132
imp 4133 80
* 529 264
= 3981 4135
imp 4136 80
all 4137
imp 4138 80
+ 4135 1
= 4140 5
imp 4141 80
all 4142
imp 4143 80
imp 4144 3985
imp 4139 4145
spec 4121 3315 4122
spec 4146 357 4147
= 3319 3315
= 3966 1
imp 4150 3985
spec 101 3319 972
spec 4151 3315 4152
= 1 4125
mulS 348 5
law 4155
refl 3315
law 4157
subst 4154 3315 3319 4156 4158
mp 4149 4153 4159
mp 4134 4148 4160
= 4140 686
imp 4162 80
all 4163
imp 4164 80
imp 1720 4165
imp 2909 4166
= 3827 1304
imp 4168 80
all 4169
imp 4170 80
* 1304 17
+ 4172 1
= 4173 1305
imp 4174 80
all 4175
imp 4176 80
imp 99 4177
imp 4171 4178
all 4179
+ 1819 1
= 4181 103
imp 4182 80
all 4183
imp 4184 80
* 1819 17
+ 4186 1
= 4187 139
imp 4188 80
all 4189
imp 4190 80
imp 99 4191
imp 4185 4192
all 4193
all 4194
spec 148 348 972
spec 4195 348 4196
spec 4180 6 4197
spec 4167 1 4198
mp 2904 4199 2943
mp 186 4200 972
mp 4130 4161 4201
mp 4097 4124 4202
= 358 358
spec 4091 17 972
mp 4204 4205 3853
intro 4206
mp 4093 4203 4207
mp 3971 4088 4208
mp 3926 3965 4209
= 358 355
= 3738 1
imp 4212 3940
spec 101 358 972
spec 4213 355 4214
= 1 3716
refl 355
law 4217
subst 4216 355 266 972 4218
subst 4212 266 355 4219 972
mp 4211 4215 4220
mp 3922 4210 4221
mp 3916 3917 4222
intro 4223
imp 178 80
spec 346 1 972
spec 345 5 4226
mp 4225 4227 972
mp 186 4224 4228
intro 4229
dne 4230
intro 4231
intro 4232
intro 4233
gen 4234
gen 4235
gen 4236
gen 4237
gen 4238
gen 4239
mp 368 3910 4240
intro 4241
imp 850 80
spec 189 1 972
spec 188 5 4244
imp 112 80
imp 4246 3725
spec 180 5 972
spec 4247 1 4248
mp 174 4249 972
mp 178 4245 4250
imp 2101 112
spec 101 5 972
spec 4252 1 4253
subst 850 1 5 972 2121
mp 95 4254 4255
mp 99 972 4256
intro 4257
mp 4243 4251 4258
intro 4259
gen 4260
gen 4261
mp 347 4242 4262
intro 4263
imp 712 1079
imp 4265 80
imp 4266 80
all 4267
imp 4268 80
imp 4269 1087
imp 4270 80
imp 4271 80
imp 661 4272
imp 4273 80
imp 4274 80
imp 659 4275
imp 4276 80
imp 4277 659
spec 1244 5 1249
spec 4278 1 4279
mp 323 4280 972
mp 198 4281 972
mp 199 972 4282
intro 4283
gen 4284
mp 334 972 4285
intro 4286
dne 4287
intro 4288
gen 4289
intro 4290
gen 4291
gen 4292
mp 340 4264 4293
intro 4294
mp 198 972 972
intro 4296
mp 314 972 972
intro 4298
intro 4299
mp 316 972 4300
intro 4301
dne 4302
mp 314 4297 4303
intro 4304
mp 301 972 972
intro 4306
intro 4307
mp 316 972 4308
intro 4309
dne 4310
mp 301 4305 4311
intro 4312
mp 317 972 972
intro 4314
intro 4315
mp 319 972 4316
intro 4317
dne 4318
mp 317 4313 4319
intro 4320
mp 202 972 972
intro 4322
intro 4323
mp 319 972 4324
intro 4325
dne 4326
mp 202 4321 4327
intro 4328
mp 320 972 972
intro 4330
intro 4331
mp 322 972 4332
intro 4333
dne 4334
mp 320 4329 4335
intro 4336
mp 200 972 972
intro 4338
intro 4339
mp 322 972 4340
intro 4341
dne 4342
mp 200 4337 4343
intro 4344
mp 323 4345 972
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 328 4295 4352
intro 4353
= 265 17
imp 4355 80
all 4356
imp 4357 80
imp 99 1720
imp 4358 4359
spec 1733 1 1734
spec 4360 5 4361
imp 2101 80
imp 4363 1720
imp 112 4364
spec 189 5 972
spec 4365 1 4366
mp 99 4367 972
mp 182 4368 972
mp 186 4362 4369
mp 178 4370 972
mp 1707 1708 4371
intro 4372
dne 4373
intro 4374
intro 4375
gen 4376
gen 4377
mp 194 4354 4378
intro 4379
spec 172 1 972
mp 166 4381 972
= 349 103
imp 4383 80
all 4384
imp 4385 80
spec 4384 1 972
+ 348 5
= 4388 1
= 1 124
refl 126
law 4391
subst 4390 126 17 972 4392
subst 1096 17 126 4393 2363
= 4388 119
subst 782 5 167 972 1512
+ 51 3704
+ 103 167
+ 118 6
= 1 4399
= 4399 1
+ 103 500
+ 51 5
+ 118 4403
= 4404 1
+ 51 104
+ 118 5
+ 51 4407
= 4408 500
= 119 3703
spec 15 103 972
spec 4410 1 4411
refl 4406
law 4413
subst 4409 104 3704 4412 4414
+ 118 500
+ 51 119
= 4416 4417
+ 266 8
+ 5 654
= 4419 4420
all 4421
spec 34 103 972
spec 4422 51 4423
spec 4418 1 4424
subst 4405 4406 4397 4415 4425
= 4399 119
= 6 1
spec 15 1 972
spec 14 51 4429
+ 5 51
= 1 4431
= 4431 1
s 1666
+ 5 0
s 4435
= 4436 167
add0 1
law 4438
refl 4434
law 4440
subst 4437 1666 1 4439 4441
addS 1 0
law 4443
subst 4433 4434 167 4442 4444
refl 1684
law 4446
subst 4432 1684 167 4445 4447
subst 4428 1684 500 4430 4448
refl 4398
law 4450
subst 4427 167 500 4449 4451
subst 4401 4402 4397 4426 4452
subst 4400 4398 4397 4453 4451
+ 51 103
+ 4455 1
+ 51 118
+ 4457 5
= 4458 1
+ 4457 1
= 4460 4417
+ 4403 1
+ 51 8
= 4462 4463
all 4464
spec 23 51 972
spec 4465 103 4466
spec 4461 1 4467
subst 4459 4406 4397 4415 4468
= 4388 13
= 348 1
+ 103 51
spec 4410 51 4411
+ 118 51
= 1 4474
= 4474 1
+ 103 0
s 4477
+ 118 0
s 4479
= 4480 167
add0 103
law 4482
refl 4478
law 4484
subst 4481 4477 103 4483 4485
addS 103 0
law 4487
subst 4476 4478 264 4486 4488
refl 4472
law 4490
subst 4475 4472 264 4489 4491
subst 4471 4472 4455 4473 4492
refl 265
law 4494
subst 4470 264 4455 4493 4495
subst 4389 4456 4397 4469 4496
subst 4389 4397 4398 4454 4497
subst 4395 167 5 4396 4498
subst 4389 126 17 4394 4499
mp 4355 4387 4500
intro 4501
mp 4386 972 4502
intro 4503
gen 4504
mp 170 4382 4505
intro 4506
dne 4507
mp 4358 972 4508
intro 4509
= 103 104
subst 850 1 0 972 2121
= 1 4477
+ 17 0
add0 17
law 4515
refl 4514
law 4517
subst 4513 4514 17 4516 4518
subst 4511 0 1 4512 4519
subst 3414 25 5 972 4520
mp 37 972 4521
intro 4522
dne 4523
mp 4358 972 4524
intro 4525
mp 166 4510 4526
intro 4527
dne 4528
mp 4358 972 4529
intro 4530
gen 4531
mp 98 972 4532
intro 4533
dne 4534
intro 4535
intro 4536
gen 4537
gen 4538
mp 190 4380 4539
intro 4540
imp 186 80
= 8 150
imp 4543 80
all 4544
imp 4545 80
imp 4542 4546
all 4547
imp 180 4548
all 4549
imp 88 80
= 8 0
imp 4552 80
all 4553
imp 4554 80
imp 4551 4555
all 4556
ind 180
mp 88 972 3383
intro 4559
dne 4560
intro 4561
gen 4562
mp 4557 4558 4563
= 25 264
imp 4565 80
all 4566
imp 4567 80
= 8 348
imp 4569 80
all 4570
imp 4571 80
spec 157 1 972
spec 156 17 4573
= 119 5
imp 4575 80
all 4576
imp 4577 80
imp 4578 80
= 8 118
imp 4580 80
all 4581
imp 4582 80
imp 4579 4583
spec 4584 1 972
= 349 6
imp 4586 80
all 4587
imp 4588 80
imp 4578 4589
spec 157 17 972
spec 4590 1 4591
mp 112 4592 972
subst 1730 167 5 4396 4593
mp 4358 972 4594
intro 4595
mp 4246 4585 4596
mp 3725 4574 4597
subst 4572 167 5 4396 4598
mp 4568 972 4599
intro 4600
gen 4601
mp 170 4382 4602
intro 4603
dne 4604
mp 4546 972 4605
intro 4606
= 8 264
imp 4608 80
all 4609
imp 4610 80
spec 88 6 972
subst 4611 0 1 4512 4612
mp 4546 972 4613
intro 4614
mp 166 4607 4615
intro 4616
dne 4617
intro 4618
gen 4619
intro 4620
gen 4621
mp 4550 4564 4622
mp 181 4541 4623
intro 4624
= 167 0
imp 4626 80
= 6 167
imp 4628 80
all 4629
imp 4630 80
imp 4627 4631
imp 172 4632
all 4633
= 0 0
imp 4635 80
= 0 167
imp 4637 80
all 4638
imp 4639 80
imp 4636 4640
ind 172
refl 0
law 4643
mp 4635 972 4644
intro 4645
dne 4646
intro 4647
mp 4641 4642 4648
= 167 167
spec 4629 1 972
refl 167
law 4652
mp 4650 4651 4653
intro 4654
intro 4655
intro 4656
gen 4657
mp 4634 4649 4658
mp 173 4625 4659
intro 4660
nz 1
law 4662
+ 5 167
= 4664 4435
+ 1 6
= 4666 1666
= 6 0
imp 4667 4668
+ 1 150
= 4670 13
= 150 5
imp 4671 4672
all 4673
spec 46 167 972
spec 4674 0 4675
spec 4669 5 4676
+ 17 6
= 4678 1
+ 150 5
= 4680 1
= 1 4514
add0 5
law 4683
refl 4435
law 4685
subst 4682 4435 5 4684 4686
subst 4681 5 4435 4687 972
+ 51 13
= 1 4680
+ 51 17
+ 4691 5
= 4692 1
+ 51 18
= 4694 500
= 25 42
spec 15 5 972
spec 4696 1 4697
refl 4463
law 4699
subst 4695 8 13 4698 4700
+ 4691 1
+ 51 25
= 4702 4703
spec 4465 5 4466
spec 4704 1 4705
subst 4693 4463 4689 4701 4706
= 4680 13
spec 4696 51 4697
+ 17 51
= 1 4710
= 4710 1
s 4514
= 4713 167
refl 4436
law 4715
subst 4714 4435 5 4684 4716
addS 5 0
law 4718
subst 4712 4436 6 4717 4719
refl 4431
law 4721
subst 4711 4431 6 4720 4722
subst 3259 4431 4403 4709 4723
refl 7
law 4725
subst 4708 6 4403 4724 4726
subst 4681 4462 4689 4707 4727
subst 4690 7 4689 4728 4726
+ 5 500
+ 17 4403
= 4731 1
+ 17 500
= 4733 4703
+ 103 8
+ 5 104
= 4735 4736
all 4737
spec 34 5 972
spec 4738 51 4739
spec 4734 1 4740
subst 4732 4463 4689 4701 4741
= 4678 25
refl 4664
law 4744
subst 4743 167 500 4449 4745
subst 4679 4730 4689 4742 4746
subst 4679 4689 7 4729 4747
subst 4679 7 4435 4688 4748
mp 4665 4677 4749
mp 4626 4663 4750
mp 80 972 4751
intro 4752
gen 4753
mp 161 972 4754
intro 4755
dne 4756
intro 4757
gen 4758
mp 164 4661 4759
intro 4760
= 265 150
imp 4762 80
all 4763
imp 4764 80
spec 4763 1 972
+ 264 5
= 4767 167
= 1 126
refl 25
law 4770
subst 4769 25 5 972 4771
subst 782 5 25 4772 1512
= 4767 1
+ 51 42
s 25
s 126
= 1 4777
= 4777 1
+ 42 51
+ 5 103
+ 4781 51
= 4782 1
+ 1 4691
= 4730 4463
spec 34 1 972
spec 33 51 4786
spec 4785 17 4787
+ 1 4710
+ 5 4472
= 4790 8
= 104 3704
spec 15 17 972
spec 4792 51 4793
refl 4789
law 4795
subst 4791 4710 4691 4794 4796
+ 4781 1
= 4798 4736
spec 23 1 972
spec 22 17 4800
spec 4799 51 4801
subst 4783 4789 4784 4797 4802
subst 4783 4784 4775 4788 4803
s 42
= 1 4782
+ 42 0
s 4807
+ 4781 0
s 4809
= 4810 167
add0 42
law 4812
refl 4808
law 4814
subst 4811 4807 42 4813 4815
addS 42 0
law 4817
subst 4783 4808 4805 4816 4818
refl 4780
law 4820
subst 4806 4780 4805 4819 4821
= 4777 167
spec 4792 1 4793
refl 4776
law 4825
subst 4823 25 42 4824 4826
subst 4779 4805 4780 4822 4827
subst 4779 4780 4775 4804 4828
subst 4778 4776 4775 4829 4826
+ 4455 5
= 4831 1
+ 51 126
= 4833 500
refl 4703
law 4835
subst 4834 25 42 4824 4836
= 4456 4406
spec 4465 17 4466
spec 4838 1 4839
subst 4832 4703 4775 4837 4840
= 4767 13
= 264 1
= 1 4472
= 4472 1
= 4478 167
refl 4713
law 4847
subst 4846 4514 17 4516 4848
addS 17 0
law 4850
subst 4845 4713 150 4849 4851
refl 4710
law 4853
subst 4844 4710 150 4852 4854
subst 4843 4710 4691 4794 4855
refl 151
law 4857
subst 4842 150 4691 4856 4858
subst 4774 4702 4775 4841 4859
subst 4774 4775 4776 4830 4860
subst 4768 25 5 4773 4861
mp 152 4766 4862
intro 4863
mp 4765 972 4864
intro 4865
gen 4866
mp 98 972 4867
intro 4868
dne 4869
intro 4870
gen 4871
gen 4872
mp 158 4761 4873
intro 4874
* 266 103
+ 4876 1
= 4877 137
imp 4878 80
all 4879
imp 4880 80
* 452 118
+ 4882 1
= 4883 4876
imp 4884 80
all 4885
imp 4886 80
+ 1604 307
+ 4876 4888
= 4889 137
spec 4885 4888 972
* 17 118
+ 4892 61
+ 4882 4893
= 4894 612
+ 266 5
+ 452 17
= 1 4897
refl 4896
law 4899
subst 4898 4896 118 972 4900
subst 3678 118 4896 4901 3680
* 4897 5
+ 4892 4903
+ 4882 4904
* 4897 1
= 4905 4906
= 1 4407
refl 104
law 4909
subst 4908 104 17 972 4910
subst 1096 17 104 4911 2363
= 4905 1
* 103 266
+ 1604 4914
+ 2201 4915
+ 61 4916
* 4896 104
* 4897 4407
= 1 4919
= 4919 1
+ 5 266
* 4922 3704
+ 17 452
+ 5 118
* 4924 4925
= 4926 1
+ 61 1604
+ 2201 4914
+ 4928 4929
+ 1759 4892
* 118 452
+ 453 4932
+ 4931 4933
= 4934 1
+ 1604 4929
+ 61 4936
+ 4892 4933
+ 1759 4938
+ 1759 1
= 4939 4940
+ 453 1
+ 4892 4942
+ 4892 1
+ 453 4944
= 4943 4945
+ 4914 8
+ 4914 1
+ 5 4948
= 4947 4949
all 4950
spec 34 1604 972
spec 4951 2201 4952
spec 4946 4914 4953
refl 4937
law 4955
subst 4941 4936 4916 4954 4956
+ 4931 1
+ 1759 4944
= 4958 4959
* 17 103
+ 4961 5
+ 4962 1
+ 4961 8
= 4963 4964
all 4965
spec 23 61 972
spec 4966 1604 4967
spec 4960 4929 4968
subst 4935 4937 4917 4957 4969
* 5 3704
* 266 3704
+ 4971 4972
* 17 4925
* 452 4925
+ 4974 4975
= 4976 1
+ 4928 4972
+ 4931 4975
= 4979 4958
= 4975 1
+ 726 4876
* 452 5
+ 4983 4882
= 4984 1
+ 2201 4876
+ 453 4882
= 4987 4942
= 1150 2224
spec 63 266 972
spec 4989 103 4990
refl 4986
law 4992
subst 4988 4876 4914 4991 4993
+ 1 4882
= 4984 4995
spec 4989 1 4990
refl 4982
law 4998
subst 4996 726 2201 4997 4999
subst 4985 4986 4929 4994 5000
* 452 8
+ 4983 1150
= 5002 5003
* 220 8
* 220 5
+ 5006 1217
= 5005 5007
all 5008
spec 71 266 972
spec 5009 1 5010
spec 5004 103 5011
subst 4981 4982 4929 5001 5012
refl 4978
law 5014
subst 4980 4972 4929 5013 5015
+ 1 4975
= 4976 5017
= 4974 1
+ 56 1604
+ 66 4892
+ 1 4892
= 5021 5022
= 67 713
spec 63 5 972
spec 5024 1 5025
refl 5020
law 5027
subst 5023 56 61 5026 5028
* 103 8
* 103 1
+ 139 5031
= 5030 5032
all 5033
spec 71 5 972
spec 5034 1 5035
spec 69 103 5036
subst 5019 5020 4928 5029 5037
refl 4973
law 5039
subst 5018 4971 4928 5038 5040
subst 4977 4978 4930 5016 5041
* 4924 1
+ 67 1150
= 5043 5044
* 126 1
+ 5031 56
= 5046 5047
all 5048
spec 77 5 972
spec 5049 266 5050
spec 5045 3704 5051
subst 4927 4973 4930 5042 5052
subst 4927 4930 4917 4970 5053
* 4922 104
* 4924 4407
= 5056 5043
refl 5055
law 5058
subst 5057 104 3704 4412 5059
* 1 4407
= 4919 5061
+ 1 452
= 1099 5063
spec 15 266 972
spec 5064 5 5065
refl 4918
law 5067
subst 5062 4896 4922 5066 5068
subst 4921 5055 4923 5060 5069
subst 4921 4923 4917 5054 5070
subst 4920 4918 4917 5071 5068
+ 2201 1604
+ 61 5073
+ 4914 5074
+ 453 4892
+ 1759 5076
+ 4932 5077
= 5078 1
+ 4914 5073
+ 61 5080
+ 4932 5076
+ 1759 5082
= 5083 4940
= 5082 1
+ 4914 1604
+ 2201 5086
+ 4932 4892
+ 453 5088
= 5089 4942
+ 4932 1
+ 1 4932
= 5091 5092
spec 15 4914 972
spec 5093 1604 5094
refl 5087
law 5096
subst 5090 5086 4915 5095 5097
+ 4932 4942
+ 453 5091
= 5099 5100
* 266 220
+ 5102 8
+ 5102 1
+ 5 5104
= 5103 5105
all 5106
spec 34 4914 972
spec 5107 2201 5108
spec 5101 1604 5109
subst 5085 5087 4916 5098 5110
refl 5081
law 5112
subst 5084 5080 4916 5111 5113
+ 4932 4940
+ 1759 5091
= 5115 5116
spec 5107 61 5108
spec 5117 5073 5118
subst 5079 5081 4917 5114 5119
* 4896 1
+ 1604 5121
+ 4914 5122
+ 4932 4904
= 5124 5091
= 4904 1
+ 61 2201
+ 1604 5127
+ 1759 453
+ 4892 5129
= 5130 1
+ 1604 2201
+ 61 5132
+ 4892 453
+ 1759 5134
= 5135 4940
= 4944 5022
spec 15 1604 972
spec 5137 2201 5138
refl 5133
law 5140
subst 5136 5132 5073 5139 5141
+ 4892 4940
= 5143 4959
spec 4951 61 4952
spec 5144 2201 5145
subst 5131 5133 5074 5142 5146
= 4904 4944
= 4903 1
* 4922 1
* 4924 5
= 5151 1
+ 56 726
+ 66 4983
= 5154 1
+ 61 726
+ 1759 4983
= 5157 4940
refl 5156
law 5159
subst 5158 726 2201 4997 5160
+ 1 4983
= 5154 5162
refl 5153
law 5164
subst 5163 56 61 5026 5165
subst 5155 5156 5127 5161 5166
spec 5045 1 5051
subst 5152 5153 5127 5167 5168
= 4903 61
refl 5121
law 5171
subst 5170 4896 4922 5066 5172
subst 5149 5150 5127 5169 5173
refl 5122
law 5175
subst 5148 5121 5127 5174 5176
subst 5126 5128 5074 5147 5177
refl 5123
law 5179
subst 5125 5122 5074 5178 5180
+ 1 4904
= 4905 5182
+ 4876 5122
refl 5184
law 5185
subst 5183 4876 4914 4991 5186
subst 4913 5123 5075 5181 5187
subst 4913 5075 4917 5120 5188
subst 4913 4917 4918 5072 5189
subst 4907 104 17 4912 5190
subst 4895 4896 118 4902 5191
mp 4890 4891 5192
intro 5193
mp 4887 972 5194
intro 5195
gen 5196
mp 107 972 5197
intro 5198
dne 5199
mp 4881 972 5200
intro 5201
gen 5202
mp 122 972 5203
intro 5204
dne 5205
intro 5206
intro 5207
gen 5208
gen 5209
gen 5210
gen 5211
mp 149 4875 5212
intro 5213
+ 266 103
+ 5215 1
= 5216 124
imp 5217 80
all 5218
imp 5219 80
+ 452 118
+ 5221 1
= 5222 5215
imp 5223 80
all 5224
imp 5225 80
+ 5215 8
= 5227 124
spec 5224 8 972
+ 5221 18
= 5230 3704
+ 4897 1
= 5230 5232
= 5230 1
+ 103 266
+ 5 5235
+ 1 5236
+ 4896 104
+ 4897 4407
= 1 5239
= 5239 1
+ 4922 3704
+ 4924 4925
= 5243 1
+ 1 5235
+ 5 5245
spec 4738 1 4739
spec 32 5235 5247
+ 266 3704
+ 5 5249
+ 452 4925
+ 17 5251
= 5252 25
= 5251 1
+ 1 5215
+ 5 5221
= 5256 8
spec 5064 103 5065
refl 5255
law 5259
subst 5257 5215 5235 5258 5260
+ 452 8
+ 5 1099
= 5262 5263
+ 220 8
+ 5 1171
= 5265 5266
all 5267
spec 34 266 972
spec 5268 1 5269
spec 5264 103 5270
subst 5254 5255 5245 5261 5271
refl 5250
law 5273
subst 5253 5249 5245 5272 5274
+ 4924 1
+ 17 1099
= 5276 5277
+ 126 1
= 5279 4735
all 5280
spec 23 5 972
spec 5281 266 5282
spec 5278 3704 5283
subst 5244 5250 5246 5275 5284
subst 5244 5246 5237 5248 5285
+ 4922 104
+ 4924 4407
= 5288 5276
refl 5287
law 5290
subst 5289 104 3704 4412 5291
+ 1 4407
= 5239 5293
refl 5238
law 5295
subst 5294 4896 4922 5066 5296
subst 5241 5287 5242 5292 5297
subst 5241 5242 5237 5286 5298
subst 5240 5238 5237 5299 5296
+ 5235 13
+ 118 452
+ 5 17
+ 5302 5303
= 5304 1
+ 1 4922
+ 103 5306
+ 5 4924
+ 118 5308
= 5309 1
+ 103 4922
+ 1 5311
+ 118 4924
+ 5 5313
= 5314 8
+ 118 25
+ 17 119
= 5316 5317
spec 4422 5 4423
spec 5318 266 5319
refl 5312
law 5321
subst 5315 5311 5236 5320 5322
+ 118 8
+ 5 119
= 5324 5325
spec 4422 1 4423
spec 5326 4922 5327
subst 5310 5312 5237 5323 5328
+ 266 13
+ 103 5330
+ 452 5303
+ 118 5332
= 5333 119
= 5332 1
+ 1 4896
+ 5 4897
= 5337 8
refl 5336
law 5339
subst 5338 4896 4922 5066 5340
spec 5264 5 5270
subst 5335 5336 5306 5341 5342
refl 5331
law 5344
subst 5334 5330 5306 5343 5345
+ 5302 1
+ 118 1099
= 5347 5348
+ 4896 1
= 5350 4419
all 5351
spec 23 103 972
spec 5352 266 5353
spec 5349 13 5354
subst 5305 5331 5307 5346 5355
subst 5305 5307 5237 5329 5356
+ 5235 8
+ 5302 18
= 5359 5347
refl 5358
law 5361
subst 5360 8 13 4698 5362
+ 1 18
= 5230 5364
refl 5227
law 5366
subst 5365 5215 5235 5258 5367
subst 5234 5358 5301 5363 5368
subst 5234 5301 5237 5357 5369
subst 5234 5237 5238 5300 5370
subst 5233 104 17 4912 5371
subst 5231 4896 118 4902 5372
mp 5228 5229 5373
intro 5374
mp 5226 972 5375
intro 5376
gen 5377
mp 107 972 5378
intro 5379
dne 5380
mp 5220 972 5381
intro 5382
gen 5383
mp 122 972 5384
intro 5385
dne 5386
intro 5387
intro 5388
gen 5389
gen 5390
gen 5391
gen 5392
mp 136 5214 5393
intro 5394
= 119 17
imp 5396 80
all 5397
imp 5398 80
= 654 103
imp 5400 80
all 5401
imp 5402 80
= 5324 17
spec 5401 8 972
+ 266 18
= 5406 1
= 5406 13
+ 266 17
= 1 5409
refl 4407
law 5411
subst 5410 4407 103 972 5412
refl 103
law 5414
subst 1167 103 4407 5413 5415
+ 1 4925
+ 4407 1
+ 5409 5
= 1 5419
= 5419 1
+ 4925 1
+ 17 266
+ 5423 5
= 5424 1
+ 5 3703
spec 32 118 5247
+ 17 4896
= 5428 25
= 654 3708
spec 15 118 972
spec 5430 1 5431
refl 5325
law 5433
subst 5429 119 3703 5432 5434
+ 5423 1
+ 17 654
= 5436 5437
spec 5281 118 5282
spec 5438 1 5439
subst 5425 5325 5426 5435 5440
subst 5425 5426 5417 5427 5441
= 5419 13
spec 5430 5 5431
refl 5418
law 5445
subst 5443 4407 4925 5444 5446
subst 5421 5422 5417 5442 5447
subst 5420 5418 5417 5448 5446
+ 118 13
+ 266 5303
= 5451 1
+ 5 5409
= 5453 8
refl 5293
law 5455
subst 5454 4407 4925 5444 5456
all 5264
spec 34 118 972
spec 5458 1 5459
spec 4421 5 5460
subst 5452 5293 5417 5457 5461
= 5406 654
refl 5324
law 5464
subst 5463 8 13 4698 5465
subst 5407 5450 5417 5462 5466
subst 5407 5417 5418 5449 5467
subst 5408 4407 103 5416 5468
subst 5407 104 17 4912 5469
mp 5404 5405 5470
intro 5471
mp 5403 972 5472
intro 5473
gen 5474
mp 107 972 5475
intro 5476
dne 5477
mp 5399 972 5478
intro 5479
gen 5480
mp 107 972 5481
intro 5482
dne 5483
intro 5484
intro 5485
gen 5486
gen 5487
gen 5488
mp 117 5395 5489
intro 5490
= 4435 1
spec 97 0 972
= 4514 1
subst 5494 5 1 972 4684
mp 5492 5493 5495
intro 5496
intro 5497
gen 5498
gen 5499
mp 102 5491 5500
intro 5501
= 1684 167
spec 91 51 972
= 1 6
subst 5505 167 500 4449 4653
subst 4433 500 167 5506 4430
mp 5503 5504 5507
intro 5508
gen 5509
mp 94 5502 5510
intro 5511
spec 86 1 972
spec 3 1 972
mp 3 5513 5514
intro 5515
gen 5516
mp 89 5512 5517
intro 5518
= 1666 1
spec 81 0 972
mp 5520 5521 4439
intro 5522
gen 5523
mp 84 5519 5524
intro 5525
+ 103 17
* 5527 5
= 5528 1
* 1 18
* 5 5527
= 5531 1
+ 713 61
+ 1604 1759
= 5534 1
+ 67 61
+ 139 1759
+ 139 1
= 5537 5538
spec 63 1 972
spec 62 5 5540
refl 5536
law 5542
subst 5539 61 56 5541 5543
+ 1 1759
= 5534 5545
spec 62 17 5540
refl 5533
law 5548
subst 5546 713 67 5547 5549
subst 5535 5536 74 5544 5550
* 5 104
+ 1604 56
= 5552 5553
spec 71 1 972
spec 70 17 5555
spec 5554 5 5556
subst 5532 5533 74 5551 5557
* 5527 1
* 1 5527
= 5559 5560
spec 63 18 972
spec 5561 1 5562
subst 5529 5530 74 5558 5563
gen 5564
gen 5565
gen 5566
mp 78 5526 5567
intro 5568
* 17 4664
* 17 167
+ 66 5571
= 5570 5572
imp 69 5573
all 5574
* 5 1666
* 5 0
+ 56 5577
= 5576 5578
ind 69
* 17 4435
= 5581 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5585 5586
* 17 0
= 1 5588
mul0 5
law 5590
refl 5577
law 5592
subst 5589 5577 0 5591 5593
refl 5584
law 5595
subst 5587 0 5577 5594 5596
= 1 5585
add0 56
law 5599
subst 5598 5584 56 5600 5596
subst 5583 5584 5578 5597 5601
= 5581 67
refl 5576
law 5604
subst 5603 1666 1 4439 5605
subst 5582 56 5578 5602 5606
mp 5579 5580 5607
* 103 4678
= 5609 1
* 17 9
s 18
* 103 5612
= 5613 1
+ 65 17
* 103 18
+ 5616 103
= 5617 1
+ 68 17
* 103 17
+ 5620 139
+ 5621 103
= 5622 1
+ 67 17
+ 66 5624
+ 139 103
+ 5620 5626
+ 5620 1
= 5627 5628
* 103 6
= 1 5630
mulS 17 1
law 5632
refl 5571
law 5634
subst 5631 5571 5624 5633 5635
refl 5625
law 5637
subst 5629 5624 5571 5636 5638
+ 5621 1
+ 5620 5538
= 5640 5641
* 118 103
+ 5643 5
+ 5644 1
+ 5643 8
= 5645 5646
all 5647
spec 23 66 972
spec 5648 67 5649
spec 5642 17 5650
subst 5623 5625 5572 5639 5651
= 5617 3704
refl 5615
law 5654
subst 5653 65 68 972 5655
subst 5618 5619 5572 5652 5656
mulS 17 8
law 5658
subst 5614 5615 5572 5657 5659
= 5609 5031
addS 5 1
law 5662
refl 5570
law 5664
subst 5661 4664 9 5663 5665
subst 5610 5611 5572 5660 5666
intro 5667
gen 5668
mp 5575 5608 5669
gen 5670
gen 5671
mp 72 5569 5672
intro 5673
* 5 167
= 5675 3023
imp 62 5676
all 5677
* 1 0
= 5679 48
ind 62
= 5577 1
* 0 5
= 1 5683
spec 49 1 972
refl 48
law 5686
subst 5684 48 0 5685 5687
mul0 1
law 5689
subst 5682 0 48 5688 5690
mp 5680 5681 5691
* 17 6
= 5693 1
+ 56 5
+ 66 17
= 5696 1
+ 61 5
* 6 17
= 1 5699
spec 59 1 972
spec 58 5 5701
refl 3023
law 5703
subst 5700 3023 5698 5702 5704
= 5696 42
refl 5695
law 5707
subst 5706 56 61 972 5708
subst 5697 5698 3023 5705 5709
mulS 5 1
law 5711
subst 5694 5695 3023 5710 5712
intro 5713
gen 5714
mp 5678 5692 5715
gen 5716
mp 64 5674 5717
intro 5718
* 6 167
+ 5675 167
= 5720 5721
imp 58 5722
all 5723
+ 5679 0
= 3183 5725
ind 58
= 3187 1
= 0 1
+ 5577 0
= 1 5730
add0 5679
law 5732
refl 5725
law 5734
subst 5731 5725 5679 5733 5735
= 1 5577
refl 5679
law 5738
subst 5737 5679 0 5690 5739
subst 5729 5679 5725 5736 5740
subst 5728 0 5725 5741 3191
mp 5726 5727 5742
* 150 6
= 5744 1
* 150 5
+ 5746 150
= 5747 1
+ 57 6
+ 66 5
+ 5750 150
= 5751 1
+ 57 5
s 5753
+ 5750 17
s 5755
= 5756 1
+ 5695 1
s 5758
+ 5696 5
s 5760
= 5761 1
+ 5695 167
+ 5696 6
= 5764 4666
= 1 5693
refl 5675
law 5767
subst 5766 5675 5695 5712 5768
refl 5763
law 5770
subst 5765 5695 5675 5769 5771
= 1 5764
addS 5695 1
law 5774
subst 5773 5763 5759 5775 5771
subst 5762 5763 5721 5772 5776
= 5756 167
+ 5750 1
+ 5586 5
= 5779 5780
+ 5620 5
+ 5782 1
+ 5628 5
= 5783 5784
all 5785
spec 29 56 972
spec 5786 1 5787
spec 5781 5 5788
refl 5754
law 5790
subst 5778 5753 5758 5789 5791
subst 5757 5759 5721 5777 5792
addS 57 5
law 5794
subst 5752 5754 5721 5793 5795
= 5747 4670
subst 5797 55 57 972 3334
subst 5748 5749 5721 5796 5798
mulS 6 1
law 5800
subst 5745 3332 5721 5799 5801
intro 5802
gen 5803
mp 5724 5743 5804
gen 5805
mp 60 5719 5806
intro 5807
* 51 167
= 5809 167
imp 53 5810
all 5811
* 51 0
= 5813 0
ind 53
mul0 51
law 5816
mp 5814 5815 5817
* 51 6
= 5819 1
+ 52 51
+ 205 51
= 5822 1
+ 52 0
s 5824
+ 205 0
s 5826
= 5827 1
s 52
= 206 167
refl 5829
law 5831
subst 5830 52 1 972 5832
= 5827 167
add0 52
law 5835
refl 5825
law 5837
subst 5834 5824 52 5836 5838
subst 5828 5829 167 5833 5839
addS 52 0
law 5841
subst 5823 5825 167 5840 5842
mulS 51 1
law 5844
subst 5820 5821 167 5843 5845
intro 5846
gen 5847
mp 5812 5818 5848
mp 54 5808 5849
intro 5850
* 0 167
= 5852 0
imp 49 5853
all 5854
* 0 0
= 5856 0
ind 49
mul0 0
law 5859
mp 5857 5858 5860
* 0 6
= 5862 1
+ 48 0
+ 5683 0
= 5865 1
add0 48
law 5867
subst 5866 48 0 972 5868
mulS 0 1
law 5870
subst 5863 5864 0 5869 5871
intro 5872
gen 5873
mp 5855 5861 5874
mp 50 5851 5875
intro 5876
= 104 25
imp 5878 2352
= 119 8
= 118 5
imp 5880 5881
all 5882
spec 40 17 972
spec 5883 5 5884
spec 5879 1 5885
= 126 1
= 4781 1
spec 14 5 4429
subst 5888 13 8 5889 972
subst 5887 42 8 5890 4824
mp 36 5886 5891
intro 5892
gen 5893
gen 5894
gen 5895
mp 47 5877 5896
intro 5897
+ 17 167
= 5899 4664
imp 5900 37
imp 38 5901
all 5902
= 4435 1666
imp 5904 95
ind 38
subst 5494 1666 1 4439 972
subst 2101 4435 1 5907 4687
intro 5908
mp 5905 5906 5909
= 4776 9
inj 25 8
law 5912
+ 103 6
= 5914 1
subst 5915 4664 9 5663 972
= 1 5914
addS 17 1
law 5918
refl 5899
law 5920
subst 5917 5899 4776 5919 5921
subst 4779 5899 9 5916 5922
mp 5911 5913 5923
mp 36 972 5924
intro 5925
intro 5926
gen 5927
mp 5903 5910 5928
gen 5929
gen 5930
mp 41 5898 5931
intro 5932
+ 103 18
= 5934 1
+ 5527 5
= 5936 1
+ 5303 1
+ 17 103
+ 5939 1
+ 17 104
= 5940 5941
spec 5281 17 5282
spec 5942 1 5943
= 5936 13
spec 4792 5 4793
refl 19
law 5947
subst 5945 18 5303 5946 5948
subst 5937 5938 31 5944 5949
= 1 5936
+ 5527 1
+ 103 25
= 5952 5953
= 5418 5324
all 5955
spec 23 17 972
spec 5956 5 5957
spec 5954 1 5958
subst 5951 19 20 5959 5948
subst 5935 19 31 5950 5960
gen 5961
gen 5962
gen 5963
mp 35 5933 5964
intro 5965
+ 17 13
+ 126 17
= 1 5968
spec 5956 1 5957
spec 5280 5 5970
refl 26
law 5972
subst 5969 26 5967 5971 5973
= 5934 104
refl 20
law 5976
subst 5975 8 13 4698 5977
subst 5935 5967 26 5974 5978
subst 5937 20 26 5979 5959
gen 5980
gen 5981
gen 5982
mp 30 5966 5983
intro 5984
+ 18 167
+ 17 4664
= 5986 5987
imp 21 5988
all 5989
+ 8 0
+ 5 1666
= 5991 5992
ind 21
+ 18 0
= 5995 1
= 18 25
= 1 4435
refl 1666
law 5999
subst 5998 1666 1 4439 6000
refl 8
law 6002
subst 5997 1 1666 6001 6003
add0 8
law 6005
subst 5996 8 5992 6004 6006
mp 5993 5994 6007
+ 5527 6
= 6009 1
s 19
s 5936
= 6012 1
s 20
s 5934
= 6015 1
+ 17 9
+ 103 5612
= 6018 104
= 1 4678
subst 6020 4664 9 5663 4745
refl 6017
law 6022
subst 6019 9 4664 6021 6023
= 1 6018
addS 17 8
law 6026
subst 6025 6017 6014 6027 6023
subst 6016 6017 5987 6024 6028
= 6012 167
refl 6011
law 6031
subst 6030 19 20 972 6032
subst 6013 6014 5987 6029 6033
addS 18 1
law 6035
subst 6010 6011 5987 6034 6036
intro 6037
gen 6038
mp 5990 6008 6039
gen 6040
gen 6041
mp 24 5985 6042
intro 6043
+ 167 5
= 4664 6045
imp 14 6046
all 6047
= 1666 2
ind 14
+ 0 5
= 1 6051
refl 2
law 6053
subst 6052 2 1 5514 6054
subst 5492 1 2 6055 4439
mp 6049 6050 6056
= 5612 1
s 13
+ 6 17
= 1 6060
spec 11 1 972
spec 10 5 6062
refl 6045
law 6064
subst 6061 6045 6059 6063 6065
= 5612 167
refl 9
law 6068
subst 6067 8 13 972 6069
subst 6058 6059 6045 6066 6070
subst 4679 9 6045 6071 5663
intro 6072
gen 6073
mp 6048 6057 6074
gen 6075
mp 16 6044 6076
intro 6077
+ 6 167
s 4664
= 6079 6080
imp 10 6081
all 6082
+ 167 0
= 6084 4434
ind 10
+ 6 0
= 6087 1
subst 4628 1 1666 6001 4653
add0 167
law 6090
subst 6088 167 4434 6089 6091
mp 6085 6086 6092
+ 150 6
= 6094 1
s 7
s 4680
= 6097 1
s 9
s 5612
= 6100 167
refl 6099
law 6102
subst 6101 9 4664 6021 6103
= 6097 167
refl 6096
law 6106
subst 6105 7 9 972 6107
subst 6098 6099 6080 6104 6108
addS 6 1
law 6110
subst 6095 6096 6080 6109 6111
intro 6112
gen 6113
mp 6083 6093 6114
gen 6115
mp 12 6078 6116
intro 6117
+ 0 167
= 6119 167
imp 3 6120
all 6121
+ 0 0
= 6123 0
ind 3
add0 0
law 6126
mp 6124 6125 6127
+ 0 6
= 6129 1
s 2
s 6051
= 6132 167
refl 6131
law 6134
subst 6133 2 1 972 6135
addS 0 1
law 6137
subst 6130 6131 167 6136 6138
intro 6139
gen 6140
mp 6122 6128 6141
mp 4 6118 6142"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n1) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (((n0 = 0) → False) → ((∃ n3 : Nat, (((Nat.succ 0) * n3) = n2)) → False))))))) → (n1 = 0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((n3 * n1) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (((n0 = 0) → False) → ((∃ n3 : Nat, (((Nat.succ 0) * n3) = n1)) → False))))))) → (n1 = n0))))) :=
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
