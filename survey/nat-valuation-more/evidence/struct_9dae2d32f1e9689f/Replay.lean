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
  peanis_table% "v n5
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 10 3
imp 9 11
v n3
= 13 3
imp 14 11
s 4
+ 16 1
v n1
* 4 18
s 19
= 17 20
imp 21 6
all 22
imp 23 6
* 1 20
+ 25 4
= 10 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 24 31
imp 32 6
s 10
+ 34 1
v n8
= 35 36
imp 37 6
all 38
imp 39 6
s 18
+ 41 1
* 34 13
s 43
= 42 44
imp 45 6
all 46
imp 47 6
v n4
* 1 44
+ 50 18
= 49 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 48 56
imp 57 6
v n10
* 18 59
s 60
+ 61 1
s 34
* 63 13
s 64
= 62 65
imp 66 6
all 67
imp 68 6
* 1 65
+ 70 60
= 49 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
imp 58 78
imp 40 79
all 80
all 81
s 13
+ 83 1
v n6
s 85
* 86 18
s 87
= 84 88
imp 89 6
all 90
imp 91 6
* 1 88
+ 93 13
= 10 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 92 99
imp 100 6
imp 101 6
imp 82 102
imp 103 6
imp 104 6
imp 33 105
imp 106 6
imp 107 6
all 108
imp 109 6
imp 110 6
all 111
imp 112 6
* 1 18
= 114 49
imp 115 6
imp 113 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 17 0
imp 122 6
all 123
imp 124 6
imp 14 6
* 0 1
= 127 18
imp 128 6
all 129
imp 130 6
imp 131 6
imp 126 132
imp 125 133
imp 134 6
imp 121 135
imp 136 6
imp 137 6
imp 15 138
imp 139 6
imp 140 6
imp 12 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 49 1
= 147 4
imp 148 6
all 149
imp 150 6
= 1 3
imp 151 152
imp 11 152
= 17 49
imp 155 6
all 156
imp 157 6
+ 4 1
= 159 13
imp 160 6
all 161
imp 162 6
= 35 85
imp 164 6
all 165
imp 166 6
v n9
* 18 168
s 169
+ 170 1
= 171 65
imp 172 6
all 173
imp 174 6
+ 70 169
= 49 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 175 181
imp 182 6
imp 58 183
imp 167 184
all 185
all 186
s 49
* 188 18
s 189
= 84 190
imp 191 6
all 192
imp 193 6
* 1 190
+ 195 13
= 10 196
imp 197 6
all 198
imp 199 6
imp 200 6
imp 194 201
imp 202 6
imp 203 6
imp 187 204
imp 205 6
imp 206 6
imp 33 207
imp 208 6
imp 209 6
all 210
imp 211 6
imp 212 6
all 213
imp 214 6
+ 18 1
= 216 49
imp 217 6
all 218
imp 219 6
+ 188 1
* 18 0
= 221 222
imp 223 6
all 224
imp 225 6
imp 226 6
imp 220 227
imp 228 6
imp 229 6
imp 215 230
imp 231 6
imp 232 6
all 233
imp 234 6
imp 163 235
imp 158 236
imp 237 6
imp 154 238
imp 239 6
imp 240 6
imp 153 241
imp 242 6
+ 10 1
= 244 18
imp 245 6
all 246
imp 247 6
imp 243 248
imp 146 249
all 250
all 251
all 252
all 253"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 217 112
imp 898 89
all 899
imp 900 89
= 113 51
imp 902 89
all 903
imp 904 89
imp 905 191
= 5 0
imp 907 191
* 5 747
s 909
+ 910 1
= 911 258
imp 912 89
all 913
imp 914 89
+ 263 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 251 923
imp 740 924
all 925
all 926
imp 927 834
imp 928 89
imp 929 89
imp 232 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
* 5 127
= 722 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 337 944
imp 945 89
imp 946 89
imp 938 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 298 952
imp 901 953
imp 954 89
imp 908 955
imp 956 89
imp 957 89
imp 906 958
imp 959 89
imp 960 952
imp 298 961
imp 901 962
all 963
all 964
all 965
= 70 5
imp 967 89
all 968
imp 969 89
imp 192 108
imp 970 971
all 972
all 973
* 5 569
s 975
+ 976 1
= 977 258
imp 978 89
all 979
imp 980 89
+ 263 975
= 127 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 251 989
imp 236 990
all 991
all 992
= 722 219
imp 994 89
all 995
imp 996 89
+ 224 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 993 1006
imp 1007 89
imp 1008 89
imp 232 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 1 51
imp 1017 1018
all 1019
all 1020
= 722 859
imp 1022 89
all 1023
imp 1024 89
+ 864 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 853 1034
imp 1035 89
imp 1036 89
imp 232 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 169 576
imp 1046 89
all 1047
imp 1048 89
imp 1049 924
all 1050
all 1051
* 620 5
s 1053
= 722 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 232 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 1 112
= 5 1080
imp 1081 89
imp 1079 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1045 1087
all 1088
all 1089
all 1090
= 619 1054
imp 1092 89
all 1093
imp 1094 89
+ 1059 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1052 1104
imp 1105 89
imp 1106 89
imp 232 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1079 104
imp 1115 1116
all 1117
all 1118
all 1119
all 1120
* 5 780
s 1122
+ 1123 1
= 1124 258
imp 1125 89
all 1126
imp 1127 89
+ 263 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 251 1136
imp 740 1137
all 1138
all 1139
imp 1140 834
imp 1141 89
imp 1142 89
imp 232 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
+ 747 569
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 1137
all 1157
all 1158
* 252 112
s 1160
+ 1161 1
+ 569 127
s 1163
* 1164 5
s 1165
= 1162 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 1160
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1159 1180
imp 1181 89
imp 1182 89
imp 232 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1151 1191
all 1192
all 1193
imp 845 1194
all 1195
all 1196
all 1197
= 169 747
imp 1199 89
all 1200
imp 1201 89
imp 1202 1137
all 1203
all 1204
* 846 5
s 1206
= 619 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 232 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1049 1137
all 1233
all 1234
imp 1235 1068
imp 1236 89
imp 1237 89
imp 232 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 970
imp 1232 1247
imp 132 1248
all 1249
all 1250
all 1251
all 1252
all 1253
imp 845 302
all 1255
all 1256
imp 302 1257
all 1258
= 289 252
imp 1260 89
all 1261
imp 1262 89
imp 1246 108
imp 1232 1264
imp 132 1265
imp 1263 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 217 252
imp 1273 89
all 1274
imp 1275 89
+ 252 1
= 1277 51
imp 1278 89
all 1279
imp 1280 89
= 17 0
imp 1281 1282
= 112 0
imp 1284 1282
v n10
* 5 1286
s 1287
+ 1288 1
= 1289 258
imp 1290 89
all 1291
imp 1292 89
+ 263 1287
= 127 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1293 1299
imp 1300 89
imp 251 1301
imp 1202 1302
all 1303
all 1304
= 722 1207
imp 1306 89
all 1307
imp 1308 89
+ 1212 112
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1320 89
imp 232 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 8 252
imp 1330 89
all 1331
imp 1332 89
+ 620 1
= 1334 975
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 417 1347
imp 1276 1348
imp 1349 89
imp 1285 1350
imp 1351 89
imp 1352 89
imp 1283 1353
imp 1354 89
= 722 17
imp 1356 89
all 1357
imp 1358 89
= 619 5
imp 1360 89
all 1361
imp 1362 89
imp 1151 1363
imp 1359 1364
imp 1355 1365
imp 417 1366
imp 1276 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 421 432
imp 1151 1374
imp 1355 1375
imp 1276 1376
all 1377
all 1378
all 1379
all 1380
all 1381
* 1 17
= 1383 127
imp 1384 89
imp 1329 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1284 89
* 252 1
= 1392 17
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1391 1397
imp 1276 1398
imp 1399 89
imp 1390 1400
imp 1401 89
imp 1402 89
imp 1285 1403
imp 1404 89
imp 1405 89
imp 1283 1406
imp 1407 89
= 64 112
imp 1246 1409
imp 1408 1410
all 1411
all 1412
all 1413
all 1414
all 1415
imp 905 907
= 0 0
imp 1418 907
= 64 0
imp 1420 89
imp 1079 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1418 89
= 311 5
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1427 1432
imp 901 1433
imp 1434 89
imp 1426 1435
imp 1436 89
imp 1437 89
imp 1419 1438
imp 1439 89
imp 1440 89
imp 1417 1441
imp 1442 89
imp 1443 907
all 1444
all 1445
all 1446
= 128 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 907
imp 1282 907
imp 1409 89
imp 1246 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
= 217 127
imp 1460 89
all 1461
imp 1462 89
imp 1282 89
* 127 1
= 1465 5
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1464 1470
imp 1463 1471
imp 1472 89
imp 1459 1473
imp 1474 89
imp 1475 89
imp 1453 1476
imp 1477 89
imp 1478 89
imp 1452 1479
imp 1480 89
imp 1481 1452
all 1482
all 1483
all 1484
all 1485
= 64 127
imp 1487 89
imp 1329 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
= 1392 5
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1391 1498
imp 1276 1499
imp 1500 89
imp 1493 1501
imp 1502 89
imp 1503 89
imp 1285 1504
imp 1505 89
imp 1506 89
imp 1283 1507
imp 1508 89
imp 1509 89
all 1510
hyp
imp 1281 89
imp 1329 89
all 1514
v n11
* 5 1516
s 1517
+ 1518 1
= 1519 258
imp 1520 89
all 1521
imp 1522 89
+ 263 1517
= 127 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1523 1529
imp 1530 89
imp 251 1531
imp 740 1532
all 1533
all 1534
imp 1535 834
imp 1536 89
imp 1537 89
imp 232 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
spec 892 127 1512
spec 1549 17 1550
+ 569 1
= 1552 51
imp 1553 89
all 1554
imp 1555 89
imp 1556 1282
= 127 0
imp 1558 1282
= 217 569
imp 1560 89
all 1561
imp 1562 89
imp 1202 1532
all 1564
all 1565
imp 1566 1318
imp 1567 89
imp 1568 89
imp 232 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 8 569
imp 1578 89
all 1579
imp 1580 89
+ 846 1
= 1582 815
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 89
imp 1577 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1263 1595
imp 1563 1596
imp 1597 89
imp 1559 1598
imp 1599 89
imp 1600 89
imp 1557 1601
imp 1602 89
= 217 576
imp 1604 89
all 1605
imp 1606 89
+ 576 1
= 1608 51
imp 1609 89
all 1610
imp 1611 89
imp 1612 1284
= 252 0
imp 1614 1284
= 289 569
imp 1616 89
all 1617
imp 1618 89
= 169 780
imp 1620 89
all 1621
imp 1622 89
v n12
* 5 1624
s 1625
+ 1626 1
= 1627 258
imp 1628 89
all 1629
imp 1630 89
+ 263 1625
= 127 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1631 1637
imp 1638 89
imp 251 1639
imp 1623 1640
all 1641
all 1642
s 576
* 1644 5
s 1645
= 722 1646
imp 1647 89
all 1648
imp 1649 89
* 1 1646
+ 1651 112
= 17 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1650 1657
imp 1658 89
imp 1659 89
imp 1643 1660
imp 1661 89
imp 1662 89
imp 232 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
= 8 576
imp 1672 89
all 1673
imp 1674 89
+ 1644 1
= 1676 909
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1675 1681
imp 1682 89
imp 1683 89
imp 1671 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1619 1689
imp 1607 1690
imp 1691 89
imp 1615 1692
imp 1693 89
imp 1694 89
imp 1613 1695
imp 1696 89
imp 1623 1532
all 1698
all 1699
imp 1700 1660
imp 1701 89
imp 1702 89
imp 232 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
= 1277 127
imp 1712 89
all 1713
imp 1714 89
imp 1581 1715
imp 1711 1716
imp 1697 1717
imp 1607 1718
= 217 747
imp 1720 89
all 1721
imp 1722 89
+ 747 1
= 1724 51
imp 1725 89
all 1726
imp 1727 89
imp 1728 1558
= 569 0
imp 1730 1558
= 289 576
imp 1732 89
all 1733
imp 1734 89
= 169 1286
imp 1736 89
all 1737
imp 1738 89
v n13
* 5 1740
s 1741
+ 1742 1
= 1743 258
imp 1744 89
all 1745
imp 1746 89
+ 263 1741
= 127 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 251 1755
imp 1739 1756
all 1757
all 1758
s 747
* 1760 5
s 1761
= 722 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 112
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 232 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
= 8 747
imp 1788 89
all 1789
imp 1790 89
+ 1760 1
= 1792 1122
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1787 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1735 1805
imp 1723 1806
imp 1807 89
imp 1731 1808
imp 1809 89
imp 1810 89
imp 1729 1811
imp 1812 89
imp 740 1640
all 1814
all 1815
imp 1816 834
imp 1817 89
imp 1818 89
imp 232 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 25 252
imp 1828 89
all 1829
imp 1830 89
imp 1675 1831
imp 1827 1832
imp 1813 1833
imp 1723 1834
all 1835
= 217 780
imp 1837 89
all 1838
imp 1839 89
+ 780 1
= 1841 51
imp 1842 89
all 1843
imp 1844 89
imp 1845 1282
= 576 0
imp 1847 1282
= 289 747
imp 1849 89
all 1850
imp 1851 89
v n14
* 5 1853
s 1854
+ 1855 1
= 1856 258
imp 1857 89
all 1858
imp 1859 89
+ 263 1854
= 127 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 251 1868
imp 1202 1869
all 1870
all 1871
imp 1872 1318
imp 1873 89
imp 1874 89
imp 232 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 8 780
imp 1884 89
all 1885
imp 1886 89
s 780
+ 1888 1
= 1889 1287
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 89
imp 1883 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1852 1902
imp 1840 1903
imp 1904 89
imp 1848 1905
imp 1906 89
imp 1907 89
imp 1846 1908
imp 1909 89
imp 740 1756
all 1911
all 1912
imp 1913 834
imp 1914 89
imp 1915 89
imp 232 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1791 432
imp 1924 1925
imp 1910 1926
imp 1840 1927
all 1928
all 1929
= 217 1286
imp 1931 89
all 1932
imp 1933 89
+ 1286 1
= 1935 51
imp 1936 89
all 1937
imp 1938 89
imp 1939 1282
v n15
* 5 1941
s 1942
+ 1943 1
= 1944 258
imp 1945 89
all 1946
imp 1947 89
+ 263 1942
= 127 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 251 1956
imp 1202 1957
all 1958
all 1959
imp 1960 1318
imp 1961 89
imp 1962 89
imp 232 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
= 1334 1517
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1333 1976
imp 1977 89
imp 1978 89
imp 1971 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 417 1984
imp 1934 1985
imp 1986 89
imp 1285 1987
imp 1988 89
imp 1989 89
imp 1940 1990
imp 1991 89
imp 740 1869
all 1993
all 1994
imp 1995 834
imp 1996 89
imp 1997 89
imp 232 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 1374
imp 1992 2007
imp 1934 2008
all 2009
all 2010
all 2011
spec 1381 252 1512
spec 2012 127 2013
spec 1930 17 2014
spec 1836 112 2015
spec 1719 1 2016
imp 1556 89
= 1608 5
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
= 7 576
imp 2024 89
all 2025
imp 2026 89
imp 2023 2027
spec 616 252 1512
spec 2028 51 2029
mp 2018 2030 1512
mp 1563 2017 2031
mp 1603 2032 1512
mp 1329 2033 1512
imp 1558 89
spec 973 1 1512
spec 972 127 2036
spec 423 5 1512
imp 1556 1284
imp 1558 1284
= 1383 252
imp 2041 89
imp 1711 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
* 569 1
= 2048 17
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2035 2053
imp 1563 2054
imp 2055 89
imp 2047 2056
imp 2057 89
imp 2058 89
imp 2040 2059
imp 2060 89
imp 2061 89
imp 2039 2062
imp 2063 89
imp 1612 1558
imp 1614 1558
imp 1739 1640
all 2067
all 2068
imp 2069 1776
imp 2070 89
imp 2071 89
imp 232 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 1080 569
imp 2081 89
imp 2080 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1614 89
* 576 1
= 2089 112
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 1607 2095
imp 2096 89
imp 2087 2097
imp 2098 89
imp 2099 89
imp 2066 2100
imp 2101 89
imp 2102 89
imp 2065 2103
imp 2104 89
imp 1711 2041
imp 2105 2106
imp 1728 1614
imp 1730 1614
= 169 1516
imp 2110 89
all 2111
imp 2112 89
imp 2113 1756
all 2114
all 2115
* 1888 5
s 2117
= 722 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 112
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
imp 2131 89
imp 2116 2132
imp 2133 89
imp 2134 89
imp 232 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 1383 576
imp 2144 89
imp 2143 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 1730 89
* 747 1
= 2152 17
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 1723 2158
imp 2159 89
imp 2150 2160
imp 2161 89
imp 2162 89
imp 2109 2163
imp 2164 89
imp 2165 89
imp 2108 2166
imp 2167 89
= 64 569
imp 2080 2169
imp 2168 2170
all 2171
= 1383 747
imp 2173 89
imp 1883 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 1847 89
* 780 1
= 2181 17
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 1840 2187
imp 2188 89
imp 2179 2189
imp 2190 89
imp 2191 89
imp 1848 2192
imp 2193 89
imp 2194 89
imp 1846 2195
imp 2196 89
imp 1049 1756
all 2198
all 2199
imp 2200 1068
imp 2201 89
imp 2202 89
imp 232 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
= 64 576
imp 2211 2212
imp 2197 2213
all 2214
all 2215
imp 1971 1385
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
* 1286 1
= 2222 17
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 1391 2227
imp 1934 2228
imp 2229 89
imp 2221 2230
imp 2231 89
imp 2232 89
imp 1285 2233
imp 2234 89
imp 2235 89
imp 1940 2236
imp 2237 89
imp 1049 1869
all 2239
all 2240
imp 2241 1068
imp 2242 89
imp 2243 89
imp 232 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 1409
imp 2238 2253
all 2254
all 2255
all 2256
spec 1415 252 1512
spec 2257 127 2258
spec 2216 112 2259
spec 2172 5 2260
spec 2107 1 2261
mp 2064 2262 1512
mp 1329 2263 1512
mp 1487 2038 2264
intro 2265
mp 425 2037 2266
mp 2035 2267 1512
mp 1333 2034 2268
mp 132 1512 2269
intro 2270
gen 2271
mp 1515 1551 2272
intro 2273
dne 2274
mp 117 1512 2275
intro 2276
= 1 112
imp 1418 1282
imp 1329 1421
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 1427 1498
imp 1276 2285
imp 2286 89
imp 2284 2287
imp 2288 89
imp 2289 89
imp 2279 2290
imp 2291 89
imp 2292 89
imp 1283 2293
imp 2294 89
imp 1418 1284
imp 1711 1421
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
= 2048 5
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 1427 2306
imp 1563 2307
imp 2308 89
imp 2301 2309
imp 2310 89
imp 2311 89
imp 2296 2312
imp 2313 89
imp 2314 89
imp 2039 2315
imp 2316 89
imp 2317 1284
imp 1612 907
imp 1049 1640
all 2320
all 2321
imp 2322 1068
imp 2323 89
imp 2324 89
imp 232 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 1421
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
= 2089 5
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 1427 2343
imp 1607 2344
imp 2345 89
imp 2338 2346
imp 2347 89
imp 2348 89
imp 1419 2349
imp 2350 89
imp 2351 89
imp 2319 2352
imp 2353 89
imp 2354 907
all 2355
spec 1446 127 1512
spec 2356 17 2357
spec 2318 1 2358
imp 191 1284
= 1383 5
imp 2361 89
imp 1711 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 192 2053
imp 1563 2368
imp 2369 89
imp 2367 2370
imp 2371 89
imp 2372 89
imp 2360 2373
imp 2374 89
imp 2375 89
imp 2039 2376
imp 2377 89
subst 2378 112 0 1512 1512
mp 2295 2359 2379
refl 17
law 2381
subst 2278 17 0 2380 2382
spec 97 5 1512
subst 337 0 17 2383 2384
mp 117 1512 2385
intro 2386
mp 1391 2277 2387
intro 2388
dne 2389
mp 117 1512 2390
intro 2391
= 64 252
imp 2393 89
imp 1711 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2035 2306
imp 1563 2400
imp 2401 89
imp 2399 2402
imp 2403 89
imp 2404 89
imp 2040 2405
imp 2406 89
imp 2407 89
imp 2039 2408
imp 2409 89
imp 2410 2039
imp 1614 907
imp 2169 89
imp 2333 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2088 2343
imp 1607 2419
imp 2420 89
imp 2418 2421
imp 2422 89
imp 2423 89
imp 2412 2424
imp 2425 89
imp 2426 89
imp 2319 2427
imp 2428 89
imp 2429 2319
all 2430
imp 1728 907
imp 2211 1454
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
= 2152 5
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 1464 2442
imp 1723 2443
imp 2444 89
imp 2437 2445
imp 2446 89
imp 2447 89
imp 1453 2448
imp 2449 89
imp 2450 89
imp 2432 2451
imp 2452 89
imp 2453 2432
all 2454
all 2455
spec 1485 127 1512
spec 2456 112 2457
spec 2431 17 2458
spec 2411 1 2459
mp 1509 2460 1512
mp 1281 2461 1512
subst 2278 17 0 2462 2382
subst 337 0 17 2463 2384
mp 117 1512 2464
intro 2465
mp 1513 2392 2466
intro 2467
dne 2468
mp 117 1512 2469
intro 2470
gen 2471
mp 1511 1512 2472
intro 2473
dne 2474
intro 2475
intro 2476
gen 2477
gen 2478
gen 2479
gen 2480
intro 2481
mp 1451 1512 1512
intro 2483
mp 1472 1512 1512
intro 2485
intro 2486
mp 1474 1512 2487
intro 2488
dne 2489
mp 1472 2484 2490
intro 2491
mp 1459 1512 1512
intro 2493
intro 2494
mp 1474 1512 2495
intro 2496
dne 2497
mp 1459 2492 2498
intro 2499
mp 1475 1512 1512
intro 2501
intro 2502
mp 1477 1512 2503
intro 2504
dne 2505
mp 1475 2500 2506
intro 2507
mp 1453 1512 1512
intro 2509
intro 2510
mp 1477 1512 2511
intro 2512
dne 2513
mp 1453 2508 2514
intro 2515
mp 1478 1512 1512
intro 2517
intro 2518
mp 1480 1512 2519
intro 2520
dne 2521
mp 1478 2516 2522
intro 2523
mp 1452 1512 1512
intro 2525
intro 2526
mp 1480 1512 2527
intro 2528
dne 2529
mp 1452 2524 2530
intro 2531
mp 1481 2532 1512
intro 2533
intro 2534
gen 2535
gen 2536
gen 2537
gen 2538
mp 1486 2482 2539
intro 2540
refl 0
law 2542
mp 1418 1512 2543
intro 2544
mp 1434 1512 1512
intro 2546
intro 2547
mp 1436 1512 2548
intro 2549
dne 2550
mp 1434 2545 2551
intro 2552
mp 1426 1512 1512
intro 2554
intro 2555
mp 1436 1512 2556
intro 2557
dne 2558
mp 1426 2553 2559
intro 2560
mp 1437 1512 1512
intro 2562
intro 2563
mp 1439 1512 2564
intro 2565
dne 2566
mp 1437 2561 2567
intro 2568
mp 1419 1512 1512
intro 2570
intro 2571
mp 1439 1512 2572
intro 2573
dne 2574
mp 1419 2569 2575
intro 2576
mp 1440 1512 1512
intro 2578
intro 2579
mp 1442 1512 2580
intro 2581
dne 2582
mp 1440 2577 2583
intro 2584
mp 1417 1512 1512
intro 2586
intro 2587
mp 1442 1512 2588
intro 2589
dne 2590
mp 1417 2585 2591
intro 2592
mp 1443 2593 1512
intro 2594
gen 2595
gen 2596
gen 2597
mp 1447 2541 2598
intro 2599
* 5 17
= 2601 127
= 1080 252
imp 1305 1221
imp 2604 89
imp 2605 89
imp 232 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
= 619 1646
imp 2615 89
all 2616
imp 2617 89
+ 1651 127
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2618 2624
imp 2625 89
imp 2626 89
imp 1700 2627
imp 2628 89
imp 2629 89
imp 232 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 1711 104
imp 2638 2639
= 619 1762
imp 2641 89
all 2642
imp 2643 89
+ 1767 127
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2644 2650
imp 2651 89
imp 2652 89
imp 2069 2653
imp 2654 89
imp 2655 89
imp 232 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2080 104
imp 2664 2665
all 2666
imp 2200 1104
imp 2668 89
imp 2669 89
imp 232 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2211 104
imp 2678 2679
all 2680
all 2681
spec 1120 252 1512
spec 2682 112 2683
spec 2667 1 2684
spec 2640 5 2685
mp 1329 2686 1512
mp 2614 2687 1512
subst 2603 1 5 2688 1512
intro 2689
mp 1384 1512 1512
intro 2691
intro 2692
mp 1386 1512 2693
intro 2694
dne 2695
mp 1384 2690 2696
intro 2697
mp 1329 1512 1512
intro 2699
intro 2700
mp 1386 1512 2701
intro 2702
dne 2703
mp 1329 2698 2704
intro 2705
mp 1387 2706 1512
mp 2602 1512 2707
intro 2708
gen 2709
mp 1389 1512 2710
intro 2711
dne 2712
intro 2713
mp 1399 1512 1512
intro 2715
intro 2716
mp 1401 1512 2717
intro 2718
dne 2719
mp 1399 2714 2720
intro 2721
mp 1390 1512 1512
intro 2723
intro 2724
mp 1401 1512 2725
intro 2726
dne 2727
mp 1390 2722 2728
intro 2729
mp 1402 1512 1512
intro 2731
intro 2732
mp 1404 1512 2733
intro 2734
dne 2735
mp 1402 2730 2736
intro 2737
mp 1285 1512 1512
intro 2739
intro 2740
mp 1404 1512 2741
intro 2742
dne 2743
mp 1285 2738 2744
intro 2745
mp 1405 1512 1512
intro 2747
intro 2748
mp 1407 1512 2749
intro 2750
dne 2751
mp 1405 2746 2752
intro 2753
mp 1283 1512 1512
intro 2755
intro 2756
mp 1407 1512 2757
intro 2758
dne 2759
mp 1283 2754 2760
intro 2761
mp 1408 2762 1512
intro 2763
intro 2764
gen 2765
gen 2766
gen 2767
gen 2768
gen 2769
mp 1416 2600 2770
intro 2771
imp 1359 89
imp 1363 89
imp 2774 421
spec 896 17 1512
spec 2775 5 2776
= 619 127
imp 2778 89
all 2779
imp 2780 89
spec 181 112 1512
= 1334 17
imp 2783 89
all 2784
imp 2785 89
= 1334 5
imp 2787 89
all 2788
imp 2789 89
imp 108 2790
imp 2786 2791
= 1582 17
imp 2793 89
all 2794
imp 2795 89
= 1582 5
imp 2797 89
all 2798
imp 2799 89
imp 108 2800
imp 2796 2801
all 2802
spec 125 356 1512
spec 2803 1 2804
spec 2792 112 2805
imp 1711 1590
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 1263 2811
imp 1563 2812
imp 2813 89
imp 2040 2814
imp 2815 89
imp 2816 89
imp 2039 2817
imp 2818 89
= 619 112
imp 2820 89
all 2821
imp 2822 89
imp 1049 1302
all 2824
all 2825
imp 2826 1068
imp 2827 89
imp 2828 89
imp 232 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 2790
imp 2823 2838
imp 2819 2839
imp 1263 2840
imp 1563 2841
imp 2080 1684
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 1619 2847
imp 1607 2848
imp 2849 89
imp 2066 2850
imp 2851 89
imp 2852 89
imp 2065 2853
imp 2854 89
imp 1546 2800
imp 2786 2856
imp 2855 2857
imp 1619 2858
imp 1607 2859
all 2860
imp 1728 1282
imp 1730 1282
imp 1202 1756
all 2864
all 2865
imp 2866 1318
imp 2867 89
imp 2868 89
imp 232 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 1800
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 1735 2882
imp 1723 2883
imp 2884 89
imp 2863 2885
imp 2886 89
imp 2887 89
imp 2862 2888
imp 2889 89
= 1676 5
imp 2891 89
all 2892
imp 2893 89
imp 1827 2894
imp 1359 2895
imp 2890 2896
imp 1735 2897
imp 1723 2898
all 2899
all 2900
= 1334 1287
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 1333 2906
imp 2907 89
imp 2908 89
imp 1883 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 417 2914
imp 1840 2915
imp 2916 89
imp 1285 2917
imp 2918 89
imp 2919 89
imp 1846 2920
imp 2921 89
imp 1924 1363
imp 1359 2923
imp 2922 2924
imp 417 2925
imp 1840 2926
all 2927
all 2928
all 2929
spec 1372 127 1512
spec 2930 112 2931
spec 2901 17 2932
spec 2861 5 2933
spec 2842 1 2934
mp 1276 2935 1512
imp 108 302
imp 298 2937
all 2938
spec 125 51 1512
spec 2939 1 2940
spec 2938 112 2941
imp 2837 302
imp 1546 302
all 2944
spec 1258 127 1512
= 289 216
imp 2947 89
all 2948
imp 2949 89
= 217 5
imp 2951 89
all 2952
imp 2953 89
imp 2954 302
imp 2950 2955
spec 2939 216 2940
spec 2956 127 2957
spec 102 51 1512
mp 2950 2958 2959
mp 1276 2960 1512
mp 1263 2946 2961
spec 2945 5 2962
spec 2943 1 2963
mp 1151 2964 1512
mp 302 2942 2965
mp 421 2966 1512
mp 417 2936 2967
mp 1355 2968 1512
mp 1359 2969 1512
mp 1151 2970 1512
mp 1363 2806 2971
mp 421 2972 1512
mp 2781 2782 2973
intro 2974
mp 2773 2777 2975
intro 2976
intro 2977
intro 2978
intro 2979
gen 2980
gen 2981
gen 2982
gen 2983
gen 2984
mp 1382 2772 2985
intro 2986
imp 1556 191
imp 1558 191
imp 1546 1590
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 1263 2994
imp 1563 2995
imp 2996 89
imp 2989 2997
imp 2998 89
imp 2999 89
imp 2988 3000
imp 3001 89
imp 3002 2994
imp 1263 3003
imp 1563 3004
imp 1612 191
= 722 909
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 337 3011
imp 3012 89
imp 3013 89
imp 1827 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 298 3019
imp 1607 3020
imp 3021 89
imp 908 3022
imp 3023 89
imp 3024 89
imp 3006 3025
imp 3026 89
imp 3027 3019
imp 298 3028
imp 1607 3029
all 3030
spec 965 127 1512
spec 3031 112 3032
spec 3005 17 3033
mp 1276 3034 1512
mp 417 3035 1512
mp 1355 3036 1512
+ 975 1
= 3038 17
imp 3039 89
all 3040
imp 3041 89
* 17 576
= 1582 3043
imp 3044 89
all 3045
imp 3046 89
+ 3043 1
= 3048 5
imp 3049 89
all 3050
imp 3051 89
imp 3052 2800
imp 3047 3053
= 1676 17
imp 3055 89
all 3056
imp 3057 89
imp 108 2894
imp 3058 3059
all 3060
* 1 252
spec 125 618 1512
spec 3061 3062 3063
spec 3054 5 3064
mp 1338 3065 1512
imp 2826 1104
imp 3067 89
imp 3068 89
imp 232 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
= 169 1760
imp 3078 89
all 3079
imp 3080 89
imp 3081 1302
all 3082
all 3083
* 112 747
s 3085
+ 3086 1
s 846
* 3088 5
s 3089
= 3087 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 3085
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 3103 89
imp 3084 3104
imp 3105 89
imp 3106 89
imp 232 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 1334 127
imp 3116 89
all 3117
imp 3118 89
= 169 1888
imp 3120 89
all 3121
imp 3122 89
imp 3123 1532
all 3124
all 3125
* 127 780
s 3127
+ 3128 1
s 1644
* 3130 5
s 3131
= 3129 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 3127
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 89
imp 3126 3146
imp 3147 89
imp 3148 89
imp 232 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 1577 3052
imp 3157 3158
imp 3119 3159
imp 1735 3160
= 1582 252
imp 3162 89
all 3163
imp 3164 89
s 1286
= 169 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 1640
all 3171
all 3172
s 1760
* 3174 5
s 3175
= 619 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 127
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3173 3190
imp 3191 89
imp 3192 89
imp 232 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 1671 108
imp 3201 3202
imp 3165 3203
imp 1852 3204
all 3205
= 289 780
imp 3207 89
all 3208
imp 3209 89
= 1676 112
imp 3211 89
all 3212
imp 3213 89
s 1516
= 169 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 1756
all 3220
all 3221
s 1888
* 3223 5
s 3224
= 619 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 127
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 89
imp 3222 3239
imp 3240 89
imp 3241 89
imp 232 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 2211 108
imp 3250 3251
imp 3214 3252
imp 3210 3253
all 3254
all 3255
= 289 1286
imp 3257 89
all 3258
imp 3259 89
imp 1872 1221
imp 3261 89
imp 3262 89
imp 232 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 2252 108
imp 3271 3272
imp 132 3273
imp 3260 3274
all 3275
all 3276
all 3277
spec 1271 252 1512
spec 3278 356 3279
spec 3256 17 3280
spec 3206 3062 3281
spec 3161 5 3282
spec 2956 252 2957
mp 2950 3284 2959
mp 1563 3285 1512
mp 1619 3283 3286
mp 2823 3287 1512
* 112 780
s 3289
+ 3290 1
= 3291 3132
imp 3292 89
all 3293
imp 3294 89
+ 3137 3289
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3303 89
imp 3126 3304
imp 3305 89
imp 3306 89
imp 232 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 1711 3315
imp 850 1640
all 3317
all 3318
* 112 1286
s 3320
+ 3321 1
= 3322 859
imp 3323 89
all 3324
imp 3325 89
+ 864 3320
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3334 89
imp 3319 3335
imp 3336 89
imp 3337 89
imp 232 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 1827 3346
all 3347
spec 887 252 1512
spec 3348 112 3349
spec 3316 1 3350
mp 1329 3351 1512
mp 3115 3288 3352
mp 3077 3353 1512
mp 3042 3066 3354
intro 3355
mp 1338 1512 1512
intro 3357
intro 3358
mp 1340 1512 3359
intro 3360
dne 3361
mp 1338 3356 3362
intro 3363
mp 1333 1512 1512
intro 3365
intro 3366
mp 1340 1512 3367
intro 3368
dne 3369
mp 1333 3364 3370
intro 3371
mp 1341 1512 1512
intro 3373
intro 3374
mp 1343 1512 3375
intro 3376
dne 3377
mp 1341 3372 3378
intro 3379
mp 1343 1512 2701
intro 3381
dne 3382
mp 1329 3380 3383
intro 3384
mp 1344 3385 1512
mp 2786 1512 3386
intro 3387
gen 3388
mp 1346 3037 3389
intro 3390
dne 3391
intro 3392
intro 3393
intro 3394
intro 3395
intro 3396
gen 3397
gen 3398
gen 3399
gen 3400
gen 3401
mp 1373 2987 3402
intro 3403
imp 192 121
imp 1431 3405
spec 973 5 1512
spec 3406 1 3407
imp 1623 1302
all 3409
all 3410
= 1334 1646
imp 3412 89
all 3413
imp 3414 89
+ 1651 252
= 17 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3415 3421
imp 3422 89
imp 3423 89
imp 3411 3424
imp 3425 89
imp 3426 89
imp 232 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 1329 1431
imp 3435 3436
imp 1715 3437
= 1552 252
imp 3439 89
all 3440
imp 3441 89
imp 1739 1532
all 3443
all 3444
imp 3445 2653
imp 3446 89
imp 3447 89
imp 232 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 1711 970
imp 3456 3457
imp 3442 3458
all 3459
= 1608 112
imp 3461 89
all 3462
imp 3463 89
imp 2113 1640
all 3465
all 3466
= 619 2118
imp 3468 89
all 3469
imp 3470 89
+ 2123 127
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 3467 3480
imp 3481 89
imp 3482 89
imp 232 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 2333 970
imp 3491 3492
imp 3464 3493
all 3494
all 3495
imp 2866 1221
imp 3497 89
imp 3498 89
imp 232 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 2211 970
imp 3507 3508
imp 132 3509
all 3510
all 3511
all 3512
spec 1253 127 1512
spec 3513 112 3514
spec 3496 17 3515
spec 3460 5 3516
spec 3438 1 3517
mp 132 3518 1512
mp 1232 3519 1512
mp 1246 3520 1512
mp 970 3408 3521
= 0 1
imp 3523 89
imp 302 3524
spec 189 0 1512
spec 3525 1 3526
imp 1329 302
mp 1263 2946 1512
spec 2945 17 3529
spec 3528 1 3530
mp 1246 3531 1512
mp 302 3527 3532
= 1 5
refl 1
law 3535
subst 3534 1 0 1512 3536
mp 3523 3533 3537
intro 3538
mp 192 3522 3539
intro 3540
intro 3541
intro 3542
intro 3543
gen 3544
gen 3545
gen 3546
gen 3547
gen 3548
mp 1272 3404 3549
intro 3550
imp 1045 302
all 3552
imp 1256 3553
all 3554
imp 1017 302
all 3556
ind 1256
imp 236 830
all 3559
all 3560
imp 3561 1006
imp 3562 89
imp 3563 89
imp 232 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 1018
spec 1020 5 1512
spec 3573 1 3574
mp 1017 3575 1512
subst 3534 1 51 3576 3536
spec 92 51 1512
subst 302 51 1 3577 3578
intro 3579
gen 3580
mp 3557 3558 3581
= 169 1644
imp 3583 89
all 3584
imp 3585 89
imp 3586 924
all 3587
all 3588
s 620
* 3590 5
s 3591
= 722 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 112
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
imp 3605 89
imp 3589 3606
imp 3607 89
imp 3608 89
imp 232 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 1205 1318
imp 3618 89
imp 3619 89
imp 232 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
* 1 127
= 5 3629
imp 3630 89
imp 3628 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3617 3636
imp 850 1137
all 3638
all 3639
imp 3640 1034
imp 3641 89
imp 3642 89
imp 232 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
= 5 3062
imp 3652 89
imp 2837 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3651 3658
all 3659
spec 1090 17 1512
spec 3660 5 3661
spec 3637 1 3662
mp 1045 3663 1512
= 1 17
mp 1081 1512 1512
intro 3666
intro 3667
mp 1083 1512 3668
intro 3669
dne 3670
refl 5
law 3672
subst 3665 5 1080 3671 3673
spec 309 1 1512
spec 308 112 3675
imp 3628 302
spec 3677 1 1512
mp 1079 1512 1512
intro 3679
intro 3680
mp 1083 1512 3681
intro 3682
dne 3683
mp 1079 3678 3684
mp 302 3676 3685
mp 417 3686 1512
subst 302 1080 5 3674 3687
mp 298 1512 3688
intro 3689
gen 3690
mp 1086 3664 3691
intro 3692
dne 3693
intro 3694
gen 3695
intro 3696
gen 3697
mp 3555 3582 3698
intro 3699
gen 3700
mp 1259 3551 3701
intro 3702
imp 1827 89
all 3704
imp 3705 89
spec 892 252 1512
spec 3706 1 3707
= 1465 112
imp 3709 89
all 3710
imp 3711 89
imp 1700 3424
imp 3713 89
imp 3714 89
imp 232 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
* 569 112
s 3724
+ 3725 1
= 3726 1646
imp 3727 89
all 3728
imp 3729 89
+ 1651 3724
= 17 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
imp 3738 89
imp 1700 3739
imp 3740 89
imp 3741 89
imp 232 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
* 576 127
s 3751
+ 3752 1
= 3753 1762
imp 3754 89
all 3755
imp 3756 89
+ 1767 3751
= 17 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
imp 3765 89
imp 2069 3766
imp 3767 89
imp 3768 89
imp 232 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
* 127 5
= 3778 1
imp 2080 3779
imp 3777 3780
imp 2116 3480
imp 3782 89
imp 3783 89
imp 232 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 2143 104
imp 3792 3793
all 3794
imp 2241 1104
imp 3796 89
imp 3797 89
imp 232 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 2252 104
imp 3806 3807
all 3808
all 3809
spec 1120 569 1512
spec 3810 127 3811
spec 3795 311 3812
spec 3781 17 3813
imp 568 1640
all 3815
all 3816
* 356 5
s 3818
= 3753 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 3751
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
imp 3832 89
imp 3817 3833
imp 3834 89
imp 3835 89
imp 232 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
+ 1516 576
= 169 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 1640
all 3850
all 3851
* 576 112
s 3853
+ 3854 1
+ 780 252
s 3856
* 3857 5
s 3858
= 3855 3859
imp 3860 89
all 3861
imp 3862 89
* 1 3859
+ 3864 3853
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3863 3870
imp 3871 89
imp 3872 89
imp 3852 3873
imp 3874 89
imp 3875 89
imp 232 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 2333 3884
+ 1624 569
= 169 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 1756
all 3891
all 3892
* 747 112
s 3894
+ 3895 1
+ 1286 127
s 3897
* 3898 5
s 3899
= 3896 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 3894
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
imp 3913 89
imp 3893 3914
imp 3915 89
imp 3916 89
imp 232 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 1924 3925
all 3926
= 1582 1762
imp 3928 89
all 3929
imp 3930 89
+ 1767 569
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 89
imp 3445 3940
imp 3941 89
imp 3942 89
imp 232 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3467 2132
imp 3952 89
imp 3953 89
imp 232 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
+ 1740 569
= 169 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 1869
all 3968
all 3969
+ 1516 127
s 3971
* 3972 5
s 3973
= 1162 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 1160
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
imp 3987 89
imp 3970 3988
imp 3989 89
imp 3990 89
imp 232 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 2006 3999
all 4000
all 4001
imp 3962 4002
imp 740 1957
all 4004
all 4005
imp 4006 834
imp 4007 89
imp 4008 89
imp 232 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 1156 1957
all 4018
all 4019
imp 4020 1180
imp 4021 89
imp 4022 89
imp 232 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4017 4031
all 4032
all 4033
imp 1924 4034
all 4035
spec 1197 569 1512
spec 4036 252 4037
spec 4003 112 4038
mp 3951 4039 1512
spec 3927 5 4040
spec 3885 1 4041
mp 1546 4042 1512
subst 3844 532 127 1512 4043
mp 3750 3814 4044
mp 3723 4045 1512
= 311 311
= 1465 3778
imp 4048 89
spec 4049 1 1512
refl 311
law 4051
mp 4047 4050 4052
intro 4053
subst 1497 311 17 4046 4054
mp 3712 1512 4055
intro 4056
gen 4057
mp 1548 3708 4058
intro 4059
dne 4060
mp 315 1512 4061
intro 4062
gen 4063
mp 131 1512 4064
intro 4065
dne 4066
intro 4067
intro 4068
intro 4069
gen 4070
gen 4071
gen 4072
gen 4073
gen 4074
mp 1254 3703 4075
intro 4076
+ 747 846
= 169 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 1137
all 4083
all 4084
+ 569 618
s 4086
* 4087 5
s 4088
= 1162 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 1160
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4102 89
imp 4085 4103
imp 4104 89
imp 4105 89
imp 232 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 3651 4114
all 4115
imp 1193 4116
all 4117
imp 236 924
all 4119
all 4120
imp 4121 1006
imp 4122 89
imp 4123 89
imp 232 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
+ 576 0
= 169 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 924
all 4138
all 4139
* 127 112
s 4141
+ 4142 1
+ 252 0
s 4144
* 4145 5
s 4146
= 4143 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 4141
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
imp 4160 89
imp 4140 4161
imp 4162 89
imp 4163 89
imp 232 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4132 4172
all 4173
ind 1193
+ 747 0
= 169 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 1137
all 4181
all 4182
+ 569 0
s 4184
* 4185 5
s 4186
= 722 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 112
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
imp 4200 89
imp 4183 4201
imp 4202 89
imp 4203 89
imp 232 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 1 69
= 70 17
imp 236 1137
all 4215
all 4216
imp 4217 1006
imp 4218 89
imp 4219 89
imp 232 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 1018
spec 1020 112 1512
spec 4229 1 4230
mp 4132 4231 1512
subst 3534 1 51 4232 3536
spec 53 5 1512
subst 4214 51 1 4233 4234
refl 59
law 4236
subst 4213 59 5 4235 4237
imp 568 1137
all 4239
all 4240
= 1334 3819
imp 4242 89
all 4243
imp 4244 89
+ 3824 252
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 89
imp 4241 4254
imp 4255 89
imp 4256 89
imp 232 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
+ 17 0
+ 112 0
= 1 4267
add0 17
law 4269
refl 4266
law 4271
subst 4268 4266 17 4270 4272
subst 4265 17 4266 4273 1512
subst 4212 5 59 4238 4274
intro 4275
gen 4276
mp 4174 4175 4277
imp 3586 1302
all 4279
all 4280
imp 4281 3606
imp 4282 89
imp 4283 89
imp 232 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
* 1 569
= 5 4293
imp 4294 89
imp 1577 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4292 4300
imp 850 1532
all 4302
all 4303
imp 4304 1034
imp 4305 89
imp 4306 89
imp 232 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
* 1 576
= 5 4316
imp 4317 89
imp 2333 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4315 4323
all 4324
spec 1090 127 1512
spec 4325 5 4326
spec 4301 1 4327
mp 3651 4328 1512
+ 780 1644
= 169 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 1302
all 4335
all 4336
* 569 127
s 4338
+ 4339 1
+ 576 620
s 4341
* 4342 5
s 4343
= 4340 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 4338
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4357 89
imp 4337 4358
imp 4359 89
imp 4360 89
imp 232 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
+ 1286 1760
= 169 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 1532
all 4375
all 4376
s 4078
* 4378 5
s 4379
= 722 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 112
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 4377 4394
imp 4395 89
imp 4396 89
imp 232 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
* 311 252
* 3778 569
= 4407 1
* 112 3062
* 127 975
= 4410 1465
subst 3665 5 3062 1512 3673
refl 4409
law 4413
subst 4411 3062 5 4412 4414
* 1 854
= 1 4410
= 4410 1
* 1080 252
* 939 1
* 5 1465
= 4420 4421
spec 86 1 1512
spec 85 112 4423
spec 4422 252 4424
= 4407 4293
= 1465 3629
spec 66 112 1512
spec 4427 1 4428
refl 4406
law 4430
subst 4426 311 1080 4429 4431
= 1 4407
* 3778 1
* 127 59
= 4434 4435
* 252 5
* 4437 1
* 252 59
= 4438 4439
all 4440
spec 86 112 1512
spec 4441 1 4442
spec 4436 252 4443
subst 4433 4406 4409 4444 4431
subst 4418 4406 4419 4432 4445
subst 4418 4419 4416 4425 4446
subst 4417 4409 4416 4447 4414
subst 4408 4419 4416 4425 4432
subst 4408 4416 4409 4448 4449
subst 4408 4409 148 4415 4450
imp 568 1532
all 4452
all 4453
* 3751 780
s 4455
+ 4456 1
= 4457 3819
imp 4458 89
all 4459
imp 4460 89
+ 3824 4455
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 4469 89
imp 4454 4470
imp 4471 89
imp 4472 89
imp 232 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
s 133
+ 127 168
+ 252 112
s 4484
= 4485 1
+ 17 127
+ 51 4487
+ 252 356
= 1 4489
= 4489 1
+ 51 17
+ 127 4492
+ 51 112
+ 252 4494
= 4495 1
+ 51 133
+ 51 4484
= 4498 289
+ 1 252
= 1277 4500
spec 15 127 1512
spec 4501 17 4502
refl 4497
law 4504
subst 4499 133 4487 4503 4505
+ 252 289
+ 51 1277
= 4507 4508
+ 569 8
+ 5 1552
= 4510 4511
all 4512
spec 34 127 1512
spec 4513 51 4514
spec 4509 17 4515
subst 4496 4497 4488 4506 4516
= 4489 1277
= 356 1
+ 17 51
+ 1 112
= 113 4521
spec 15 17 1512
spec 4522 51 4523
+ 112 51
= 1 4525
= 4525 1
s 4266
s 4267
= 4529 193
refl 4528
law 4531
subst 4530 4266 17 4270 4532
addS 17 0
law 4534
subst 4527 4528 168 4533 4535
refl 4520
law 4537
subst 4526 4520 168 4536 4538
subst 4519 4520 4492 4524 4539
refl 4483
law 4541
subst 4518 168 4492 4540 4542
subst 4491 4493 4488 4517 4543
subst 4490 4483 4488 4544 4542
+ 4487 51
+ 112 252
+ 4547 51
= 4548 1
+ 51 127
+ 17 4550
+ 112 289
+ 51 113
= 4552 4553
+ 127 8
+ 5 128
= 4555 4556
all 4557
spec 34 17 1512
spec 4558 51 4559
spec 4554 127 4560
+ 127 51
+ 17 4562
+ 252 51
+ 112 4564
= 4565 113
spec 4501 51 4502
refl 4563
law 4568
subst 4566 4562 4550 4567 4569
+ 4547 1
+ 112 1277
= 4571 4572
+ 127 5
+ 4574 1
= 4575 4555
all 4576
spec 23 17 1512
spec 4577 127 4578
spec 4573 51 4579
subst 4549 4563 4551 4570 4580
subst 4549 4551 4488 4561 4581
s 4487
= 1 4548
+ 4487 0
s 4585
+ 4547 0
s 4587
= 4588 193
add0 4487
law 4590
refl 4586
law 4592
subst 4589 4585 4487 4591 4593
addS 4487 0
law 4595
subst 4549 4586 4583 4594 4596
refl 4546
law 4598
subst 4584 4546 4583 4597 4599
= 4485 193
refl 4482
law 4602
subst 4601 133 4487 4503 4603
subst 4486 4583 4546 4600 4604
subst 4486 4546 4488 4582 4605
subst 4486 4488 4483 4545 4606
+ 780 576
= 169 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 1302
all 4613
all 4614
+ 576 252
s 4616
* 4617 5
s 4618
= 3726 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 3724
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
imp 4632 89
imp 4615 4633
imp 4634 89
imp 4635 89
imp 232 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
+ 1286 747
= 169 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 1532
all 4650
all 4651
s 1152
* 4653 5
s 4654
= 722 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 112
= 17 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
imp 4668 89
imp 4652 4669
imp 4670 89
imp 4671 89
imp 232 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
s 4645
= 169 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 1532
all 4686
all 4687
s 4653
* 4689 5
s 4690
= 3291 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 3289
= 17 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
imp 4704 89
imp 4688 4705
imp 4706 89
imp 4707 89
imp 232 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4680 4716
spec 3348 133 3349
spec 4717 311 4718
= 3855 4655
imp 4720 89
all 4721
imp 4722 89
+ 4660 3853
= 17 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 89
imp 4652 4732
imp 4733 89
imp 4734 89
imp 232 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 1577 4743
spec 4744 1 1512
mp 2837 4745 1512
mp 4644 4719 4746
subst 4481 4482 4483 4607 4747
subst 4405 4406 148 4451 4748
intro 4749
mp 3652 1512 1512
intro 4751
intro 4752
mp 3654 1512 4753
intro 4754
dne 4755
mp 3652 4750 4756
intro 4757
mp 2837 1512 1512
intro 4759
intro 4760
mp 3654 1512 4761
intro 4762
dne 4763
mp 2837 4758 4764
intro 4765
mp 3655 4766 1512
mp 4369 1512 4767
intro 4768
gen 4769
mp 3657 4329 4770
intro 4771
dne 4772
intro 4773
gen 4774
intro 4775
gen 4776
mp 4118 4278 4777
intro 4778
gen 4779
gen 4780
gen 4781
mp 1198 4077 4782
intro 4783
= 619 3592
imp 4785 89
all 4786
imp 4787 89
+ 3597 127
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 4796 89
imp 3589 4797
imp 4798 89
imp 4799 89
imp 232 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 3617 104
imp 4808 4809
all 4810
all 4811
imp 1119 4812
all 4813
= 619 219
imp 4815 89
all 4816
imp 4817 89
+ 224 127
= 17 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4818 4824
imp 4825 89
imp 4826 89
imp 3561 4827
imp 4828 89
imp 4829 89
imp 232 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 3572 104
imp 4838 4839
all 4840
all 4841
ind 1119
= 17 1
imp 4132 1018
spec 1020 17 1512
spec 4845 1 4846
mp 3572 4847 1512
subst 3534 1 51 4848 3536
spec 4845 5 4846
mp 4838 4850 1512
subst 4844 51 1 4849 4851
intro 4852
intro 4853
gen 4854
gen 4855
mp 4842 4843 4856
= 17 3629
imp 4858 89
imp 3628 4859
imp 4860 89
imp 4861 89
all 4862
imp 3081 1137
all 4864
all 4865
= 722 3090
imp 4867 89
all 4868
imp 4869 89
+ 3095 112
= 17 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4878 89
imp 4866 4879
imp 4880 89
imp 4881 89
imp 232 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 3411 1660
imp 4891 89
imp 4892 89
imp 232 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 3653
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4890 4906
imp 850 1302
all 4908
all 4909
imp 4910 1034
imp 4911 89
imp 4912 89
imp 232 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 1049 1532
all 4922
all 4923
imp 4924 1068
imp 4925 89
imp 4926 89
imp 232 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 4295
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4921 4940
all 4941
spec 1090 112 1512
spec 4942 17 4943
spec 4907 5 4944
mp 4808 4945 1512
= 17 3062
imp 4947 89
imp 4901 4948
imp 4949 89
imp 4950 89
all 4951
= 619 3090
imp 4953 89
all 4954
imp 4955 89
+ 3095 127
= 17 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
imp 4964 89
imp 4866 4965
imp 4966 89
imp 4967 89
imp 232 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 3123 1302
all 4977
all 4978
= 722 3132
imp 4980 89
all 4981
imp 4982 89
+ 3137 112
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 4979 4992
imp 4993 89
imp 4994 89
imp 232 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 3445 1776
imp 5004 89
imp 5005 89
imp 232 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 4295
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5003 5019
spec 4325 112 4326
spec 5020 5 5021
mp 4976 5022 1512
= 112 17
= 127 1
* 17 569
= 5026 1
mp 4947 1512 1512
intro 5028
intro 5029
mp 4949 1512 5030
intro 5031
dne 5032
subst 2278 17 3062 5033 2382
= 5026 4293
imp 3411 2627
imp 5036 89
imp 5037 89
imp 232 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
= 1334 1762
imp 5047 89
all 5048
imp 5049 89
+ 1767 252
= 17 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
imp 5058 89
imp 3445 5059
imp 5060 89
imp 5061 89
imp 232 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5014 4844
imp 5070 5071
imp 3962 104
imp 3491 5073
all 5074
spec 5075 5 1512
spec 5072 1 5076
= 112 253
imp 5078 89
imp 5046 5079
mp 5046 1512 1512
intro 5081
intro 5082
mp 5080 1512 5083
intro 5084
dne 5085
mp 5046 5077 5086
mp 4901 1512 1512
intro 5088
intro 5089
mp 4949 1512 5090
intro 5091
dne 5092
mp 4901 5087 5093
refl 253
law 5095
subst 5035 5 1 5094 5096
subst 5027 3062 17 5034 5097
mp 5078 1512 1512
intro 5099
intro 5100
mp 5080 1512 5101
intro 5102
dne 5103
subst 5025 253 17 5098 5104
mp 5024 1512 5105
intro 5106
gen 5107
mp 4952 5023 5108
intro 5109
dne 5110
mp 37 1512 5111
intro 5112
gen 5113
mp 4863 4946 5114
intro 5115
dne 5116
intro 5117
intro 5118
gen 5119
gen 5120
intro 5121
gen 5122
mp 4814 4857 5123
gen 5124
mp 1121 4784 5125
intro 5126
imp 4863 89
= 112 3062
imp 5129 89
imp 4901 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
* 620 17
s 5136
= 7 5137
imp 5138 89
all 5139
imp 5140 89
* 1 5137
+ 5142 5
= 112 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5141 5148
imp 5149 89
imp 5150 89
all 5151
= 252 244
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 242 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
all 5162
spec 393 5 1512
spec 5163 1 5164
spec 391 112 5165
= 127 4293
imp 5167 89
imp 5014 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
spec 5171 1 1512
= 127 225
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 223 5179
imp 5180 89
= 569 244
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 242 5186
imp 5187 89
= 569 1129
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 1128 5193
imp 5194 89
imp 5188 5195
imp 1202 5196
all 5197
all 5198
= 169 1207
imp 5200 89
all 5201
imp 5202 89
+ 1212 17
= 127 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
imp 5199 5212
imp 5213 89
imp 5214 89
imp 5181 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
spec 4899 17 1512
* 51 17
s 5222
= 217 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 51
= 112 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
* 256 127
s 5237
= 911 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 909
= 252 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
imp 804 5251
imp 1049 5252
all 5253
all 5254
imp 5255 5151
imp 5256 89
imp 5257 89
imp 5236 5258
imp 5259 89
spec 5218 5 1512
mp 5236 1512 1512
= 722 1760
imp 5263 89
all 5264
imp 5265 89
= 7 441
imp 5267 89
all 5268
imp 5269 89
* 1 441
+ 5271 5
= 569 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
s 356
* 5280 252
s 5281
= 1124 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 1122
= 569 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
imp 5279 5295
imp 5266 5296
* 256 569
s 5298
= 1289 5299
imp 5300 89
all 5301
imp 5302 89
* 1 5299
+ 5304 1287
= 576 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5303 5310
imp 5311 89
imp 585 5312
imp 3123 5313
all 5314
spec 5315 5 1512
spec 5297 1 5316
= 1608 1644
imp 5318 89
all 5319
imp 5320 89
= 722 747
imp 5322 89
all 5323
imp 5324 89
= 1724 5
imp 5326 89
all 5327
imp 5328 89
= 722 5
imp 5330 89
all 5331
imp 5332 89
imp 5329 5333
imp 5325 5334
= 619 17
imp 5336 89
all 5337
imp 5338 89
imp 108 1363
imp 5339 5340
all 5341
spec 125 6 1512
spec 5342 569 5343
spec 5335 846 5344
mp 1049 5345 1512
spec 102 569 1512
mp 5321 5346 5347
mp 3586 5317 5348
mp 804 5349 1512
intro 5350
intro 5351
gen 5352
gen 5353
mp 5255 1512 5354
mp 5150 5355 1512
intro 5356
mp 5257 5262 5357
intro 5358
mp 5260 5261 5359
intro 5360
mp 5220 5221 5361
intro 5362
mp 4901 1512 5363
* 3590 17
s 5365
= 977 5366
imp 5367 89
all 5368
imp 5369 89
* 1 5366
+ 5371 975
= 112 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5370 5377
imp 5378 89
= 619 5366
imp 5380 89
all 5381
imp 5382 89
+ 5371 127
= 112 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
* 3088 112
s 5392
= 1334 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 252
= 127 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
= 7 5393
imp 5407 89
all 5408
imp 5409 89
+ 5398 5
= 127 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 5418 5025
imp 5406 5419
* 3130 127
s 5421
= 169 5422
imp 5423 89
all 5424
imp 5425 89
* 1 5422
+ 5427 17
= 252 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5426 5433
imp 5434 89
= 7 5422
imp 5436 89
all 5437
imp 5438 89
+ 5427 5
= 252 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 104
imp 5435 5448
all 5449
= 169 441
imp 5451 89
all 5452
imp 5453 89
+ 5271 17
= 569 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 5279 104
imp 5462 5463
all 5464
all 5465
= 576 519
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 517 5471
imp 5472 89
= 576 674
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 673 5478
imp 5479 89
imp 5480 104
imp 5473 5481
all 5482
all 5483
all 5484
spec 687 17 1512
spec 5485 5 5486
spec 5466 618 5487
spec 5450 112 5488
spec 5420 3062 5489
mp 5391 5490 1512
= 1334 620
imp 5492 89
all 5493
imp 5494 89
= 1582 846
imp 5496 89
all 5497
imp 5498 89
* 846 112
s 5500
= 7 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 5
= 127 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
= 817 5393
imp 5515 89
all 5516
imp 5517 89
+ 5398 815
= 127 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5514 5526
imp 5499 5527
imp 3586 5252
all 5529
spec 5530 127 1512
spec 5528 1 5531
spec 92 618 1512
mp 5495 5532 5533
mp 5150 5534 1512
mp 5379 5491 5535
mp 5129 5364 5536
intro 5537
mp 5132 5174 5538
intro 5539
mp 5173 1512 5540
intro 5541
gen 5542
mp 5152 5166 5543
intro 5544
dne 5545
intro 5546
mp 1033 1512 1512
intro 5548
intro 5549
mp 1035 1512 5550
intro 5551
dne 5552
mp 1033 5547 5553
intro 5554
mp 853 1512 1512
intro 5556
intro 5557
mp 1035 1512 5558
intro 5559
dne 5560
mp 853 5555 5561
intro 5562
mp 1036 1512 1512
intro 5564
intro 5565
mp 1038 1512 5566
intro 5567
dne 5568
mp 1036 5563 5569
intro 5570
mp 232 1512 1512
intro 5572
intro 5573
mp 1038 1512 5574
intro 5575
dne 5576
mp 232 5571 5577
intro 5578
mp 1039 5579 1512
mp 5135 1512 5580
intro 5581
gen 5582
mp 1041 1512 5583
intro 5584
dne 5585
mp 5128 1512 5586
intro 5587
gen 5588
mp 1044 1512 5589
intro 5590
dne 5591
intro 5592
gen 5593
gen 5594
gen 5595
mp 1091 5127 5596
intro 5597
= 5 51
= 17 51
= 619 5223
imp 5601 89
all 5602
imp 5603 89
+ 5228 127
= 112 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5604 5610
imp 5611 89
= 7 5223
imp 5613 89
all 5614
imp 5615 89
+ 5228 5
= 112 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5616 5622
imp 5623 89
= 112 1
imp 5624 5625
imp 5612 5626
* 51 112
s 5628
= 169 5629
imp 5630 89
all 5631
imp 5632 89
* 1 5629
+ 5634 17
= 127 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5633 5640
imp 5641 89
= 7 5629
imp 5643 89
all 5644
imp 5645 89
+ 5634 5
= 127 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5646 5652
imp 5653 89
imp 5654 104
imp 5642 5655
all 5656
= 569 519
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 517 5662
imp 5663 89
= 569 674
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 673 5669
imp 5670 89
imp 5671 104
imp 5664 5672
all 5673
all 5674
all 5675
spec 687 5 1512
spec 5676 1 5677
spec 685 0 5678
spec 5657 17 5679
spec 5627 51 5680
mp 1005 5681 1512
mp 232 5682 1512
intro 5683
mp 1005 1512 1512
intro 5685
intro 5686
mp 1007 1512 5687
intro 5688
dne 5689
mp 1005 5684 5690
intro 5691
mp 993 1512 1512
intro 5693
intro 5694
mp 1007 1512 5695
intro 5696
dne 5697
mp 993 5692 5698
intro 5699
mp 1008 1512 1512
intro 5701
intro 5702
mp 1010 1512 5703
intro 5704
dne 5705
mp 1008 5700 5706
intro 5707
mp 1010 1512 5574
intro 5709
dne 5710
mp 232 5708 5711
intro 5712
mp 1011 5713 1512
mp 5600 1512 5714
intro 5715
gen 5716
mp 1013 1512 5717
intro 5718
dne 5719
mp 5599 1512 5720
intro 5721
gen 5722
mp 1016 1512 5723
intro 5724
dne 5725
intro 5726
gen 5727
gen 5728
mp 1021 5598 5729
intro 5730
+ 148 1
= 5732 17
imp 5733 89
all 5734
imp 5735 89
= 113 148
imp 5737 89
all 5738
imp 5739 89
= 128 146
imp 5741 89
all 5742
imp 5743 89
= 147 5
imp 5745 89
all 5746
imp 5747 89
imp 5748 692
imp 5744 5749
= 1277 17
imp 5751 89
all 5752
imp 5753 89
= 1277 5
imp 5755 89
all 5756
imp 5757 89
imp 108 5758
imp 5754 5759
all 5760
spec 125 17 1512
spec 5761 70 5762
spec 5750 5 5763
= 128 3778
imp 5765 89
all 5766
imp 5767 89
imp 302 5768
spec 332 17 1512
spec 5769 1 5770
imp 3524 302
imp 97 5772
spec 210 0 1512
spec 5773 1 5774
spec 97 1 1512
mp 97 5775 5776
subst 191 0 1 1512 2543
mp 191 1512 5778
intro 5779
mp 3524 5777 5780
mp 302 5771 5781
mp 5740 5764 5782
= 148 1
imp 5784 5748
spec 110 70 1512
spec 5785 5 5786
mp 967 5787 1512
mp 5736 5783 5788
intro 5789
* 17 0
mul0 17
law 5792
= 148 311
refl 70
law 5795
subst 5794 1 0 1512 5796
subst 5784 5791 0 5793 5797
= 1 148
subst 5799 70 5 1512 5796
subst 4844 70 0 5798 5800
mp 907 1512 5801
intro 5802
mp 192 5790 5803
mp 117 1512 5804
intro 5805
gen 5806
mp 969 1512 5807
intro 5808
dne 5809
intro 5810
intro 5811
gen 5812
gen 5813
mp 974 5731 5814
intro 5815
mp 957 1512 1512
intro 5817
intro 5818
mp 959 1512 5819
intro 5820
dne 5821
mp 954 1512 1512
intro 5823
intro 5824
mp 956 5822 5825
intro 5826
dne 5827
mp 901 5828 1512
mp 298 5829 1512
intro 5830
intro 5831
intro 5832
gen 5833
gen 5834
gen 5835
mp 966 5816 5836
intro 5837
imp 204 89
spec 616 1 1512
spec 615 5 5840
mp 5839 5841 1512
mp 186 1512 5842
intro 5843
dne 5844
intro 5845
gen 5846
gen 5847
mp 897 5838 5848
intro 5849
imp 1045 89
all 5851
imp 5852 89
imp 891 5853
all 5854
imp 1017 89
all 5856
imp 5857 89
ind 891
spec 5856 51 1512
spec 287 1 1512
mp 287 5860 5861
intro 5862
mp 5858 5859 5863
imp 3617 89
all 5865
imp 5866 89
spec 5865 1383 1512
* 112 569
s 5869
+ 5870 1
= 5871 3592
imp 5872 89
all 5873
imp 5874 89
+ 3597 5869
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5875 5881
imp 5882 89
imp 5883 89
imp 3589 5884
imp 5885 89
imp 5886 89
imp 232 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 1079 5895
* 112 576
s 5897
+ 5898 1
= 5899 859
imp 5900 89
all 5901
imp 5902 89
+ 864 5897
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 89
imp 3640 5912
imp 5913 89
imp 5914 89
imp 232 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 1151 5923
all 5924
spec 887 17 1512
spec 5925 5 5926
spec 5896 1 5927
mp 845 5928 1512
mp 884 5868 5929
intro 5930
mp 5867 1512 5931
intro 5932
gen 5933
mp 890 1512 5934
intro 5935
dne 5936
intro 5937
gen 5938
mp 5855 5864 5939
gen 5940
mp 893 5850 5941
intro 5942
* 127 569
s 5944
+ 5945 1
= 5946 3592
imp 5947 89
all 5948
imp 5949 89
+ 3597 5944
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 89
imp 3589 5959
imp 5960 89
imp 5961 89
imp 232 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
* 252 576
s 5971
+ 5972 1
= 5973 3090
imp 5974 89
all 5975
imp 5976 89
+ 3095 5971
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5977 5983
imp 5984 89
imp 5985 89
imp 4866 5986
imp 5987 89
imp 5988 89
imp 232 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
= 7 438
imp 5998 89
all 5999
imp 6000 89
* 1 438
+ 6002 5
= 569 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
imp 6010 251
imp 3081 6011
all 6012
all 6013
imp 6014 89
imp 5985 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 585 251
imp 3123 6023
all 6024
all 6025
imp 6026 89
imp 4991 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
* 17 127
= 780 749
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 746 6041
imp 6042 89
imp 6043 251
imp 740 6044
all 6045
all 6046
imp 6047 89
imp 736 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
all 6056
all 6057
spec 772 5 1512
spec 6058 1 6059
spec 770 356 6060
spec 6035 6036 6061
* 569 747
s 6063
+ 6064 1
= 6065 3132
imp 6066 89
all 6067
imp 6068 89
+ 3137 6063
= 17 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6069 6075
imp 6076 89
imp 6077 89
imp 4979 6078
imp 6079 89
imp 6080 89
imp 232 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 3170 1532
all 6090
all 6091
* 576 780
s 6093
+ 6094 1
= 6095 3176
imp 6096 89
all 6097
imp 6098 89
+ 3181 6093
= 17 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 89
imp 6092 6108
imp 6109 89
imp 6110 89
imp 232 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
= 112 225
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 223 6124
imp 6125 89
= 252 1294
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 1293 6131
imp 6132 89
imp 5159 6133
imp 3123 6134
all 6135
all 6136
= 112 6070
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6069 6142
imp 6143 89
imp 6144 89
imp 6137 6145
imp 6146 89
imp 6147 89
imp 6126 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
spec 6117 5 1512
spec 6151 1 1512
= 217 5629
imp 6156 89
all 6157
imp 6158 89
+ 5634 51
= 127 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6159 6165
imp 6166 89
= 289 846
imp 6168 89
all 6169
imp 6170 89
= 289 1644
imp 6172 89
all 6173
imp 6174 89
* 51 127
s 6176
= 7 6177
imp 6178 89
all 6179
imp 6180 89
* 1 6177
+ 6182 5
= 252 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6181 6188
imp 6189 89
imp 6190 5624
imp 6175 6191
spec 6013 0 1512
spec 6192 51 6193
spec 293 252 1512
mp 6171 6194 6195
mp 6167 6196 1512
mp 232 1512 6197
= 5 576
imp 6199 89
* 256 252
s 6201
= 1124 6202
imp 6203 89
all 6204
imp 6205 89
* 1 6202
+ 6207 1122
= 569 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6206 6213
imp 6214 89
+ 256 1
= 6216 1760
imp 6217 89
all 6218
imp 6219 89
+ 5280 1
= 6221 1888
imp 6222 89
all 6223
imp 6224 89
* 5280 569
s 6226
= 7 6227
imp 6228 89
all 6229
imp 6230 89
* 1 6227
+ 6232 5
= 576 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6231 6238
imp 6239 89
* 5280 127
s 6241
= 7 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 5
= 252 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6240 6255
imp 6225 6256
* 1 747
imp 756 6010
imp 3170 6259
all 6260
spec 6261 6 1512
spec 6257 6258 6262
= 6221 6
imp 6264 89
all 6265
imp 6266 89
imp 5333 6267
spec 175 6 1512
spec 6268 576 6269
mp 1202 6270 1512
mp 6220 6263 6271
= 722 780
imp 6273 89
all 6274
imp 6275 89
* 356 569
s 6277
= 7 6278
imp 6279 89
all 6280
imp 6281 89
* 1 6278
+ 6283 5
= 576 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6282 6289
imp 6290 89
= 1289 6227
imp 6292 89
all 6293
imp 6294 89
+ 6232 1287
= 576 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6291 6303
imp 6276 6304
* 256 576
s 6306
= 1519 6307
imp 6308 89
all 6309
imp 6310 89
* 1 6307
+ 6312 1517
= 747 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6311 6318
imp 6319 89
imp 756 6320
imp 1739 6321
all 6322
spec 6323 5 1512
spec 6305 1 6324
mp 1202 6325 1512
all 6261
imp 3219 790
all 6328
all 6329
= 722 1888
imp 6331 89
all 6332
imp 6333 89
imp 681 6291
imp 6334 6335
imp 6330 6336
s 1624
= 169 6338
imp 6339 89
all 6340
imp 6341 89
* 168 780
s 6343
= 7 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 5
= 1286 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 6357 756
imp 6342 6358
all 6359
all 6360
imp 6010 756
imp 3170 6362
imp 6361 6363
all 6364
* 168 1286
s 6366
= 7 6367
imp 6368 89
all 6369
imp 6370 89
* 1 6367
+ 6372 5
= 1516 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6371 6378
imp 6379 89
imp 6380 789
imp 568 6381
all 6382
all 6383
imp 585 789
imp 797 6385
imp 6384 6386
all 6387
all 6388
* 168 1516
s 6390
= 7 6391
imp 6392 89
all 6393
imp 6394 89
* 1 6391
+ 6396 5
= 1624 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6395 6402
imp 6403 89
= 1286 578
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 575 6409
imp 6410 89
imp 6404 6411
imp 568 6412
all 6413
all 6414
= 747 700
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 698 6420
imp 6421 89
imp 6422 6357
imp 797 6423
imp 6415 6424
all 6425
all 6426
all 6427
* 168 1624
s 6429
= 7 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 5
= 1740 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
imp 6443 585
imp 568 6444
all 6445
all 6446
imp 804 6380
imp 797 6448
imp 6447 6449
all 6450
all 6451
all 6452
all 6453
= 1853 782
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 779 6459
imp 6460 89
imp 6461 585
imp 568 6462
all 6463
all 6464
= 1624 578
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 575 6470
imp 6471 89
imp 804 6472
imp 797 6473
imp 6465 6474
all 6475
all 6476
all 6477
all 6478
all 6479
spec 813 252 1512
spec 6480 127 6481
spec 6454 112 6482
spec 6428 17 6483
spec 6389 1644 6484
spec 6365 5 6485
spec 6337 1 6486
mp 6327 6487 1512
mp 3081 6488 1512
mp 251 6489 1512
mp 6010 6326 6490
mp 6215 6272 6491
intro 6492
= 25 747
imp 6494 89
all 6495
imp 6496 89
imp 4844 89
imp 6498 5333
imp 121 6499
spec 210 5 1512
spec 6500 576 6501
= 722 6
imp 6503 89
all 6504
imp 6505 89
imp 6506 121
spec 325 5 1512
spec 6507 576 6508
mp 3081 6509 1512
mp 6497 6502 6510
mp 6200 6511 1512
mp 1202 6493 6512
mp 1136 1512 6513
intro 6514
* 17 1286
s 6516
+ 6517 1
s 6
* 6519 127
s 6520
= 6518 6521
imp 6522 89
all 6523
imp 6524 89
* 1 6521
+ 6526 6516
= 252 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6525 6532
imp 6533 89
subst 3665 5 576 1512 3673
* 3223 127
s 6536
= 1289 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 1287
= 252 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
* 1760 112
s 6551
= 7 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 5
= 127 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
= 1676 6552
imp 6566 89
all 6567
imp 6568 89
+ 6557 576
= 127 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
* 1888 127
s 6578
= 1792 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 747
= 252 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
= 7 6579
imp 6593 89
all 6594
imp 6595 89
+ 6584 5
= 252 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6596 6602
imp 6603 89
= 576 1
imp 6604 6605
imp 6592 6606
* 3166 252
s 6608
= 169 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 17
= 569 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
= 7 6609
imp 6623 89
all 6624
imp 6625 89
+ 6614 5
= 569 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6626 6632
imp 6633 89
imp 6634 104
imp 6622 6635
all 6636
= 169 6278
imp 6638 89
all 6639
imp 6640 89
+ 6283 17
= 576 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6641 6647
imp 6648 89
imp 6291 104
imp 6649 6650
all 6651
all 6652
= 747 519
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 517 6658
imp 6659 89
= 747 674
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 673 6665
imp 6666 89
imp 6667 104
imp 6660 6668
all 6669
all 6670
all 6671
spec 687 112 1512
spec 6672 17 6673
spec 6653 576 6674
spec 6637 569 6675
spec 6607 1 6676
* 1760 252
s 6678
= 1676 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 576
= 569 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
= 1792 1760
imp 6693 89
all 6694
imp 6695 89
= 1889 1888
imp 6697 89
all 6698
imp 6699 89
* 1888 569
s 6701
= 7 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 5
= 576 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
imp 6715 6604
imp 6700 6716
spec 6261 576 1512
spec 6717 569 6718
spec 92 1644 1512
mp 6696 6719 6720
mp 6692 6721 1512
mp 6577 6677 6722
= 169 482
imp 6724 89
all 6725
imp 6726 89
* 1 482
+ 6728 17
= 252 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
subst 6736 5 576 1512 1512
mp 6565 6723 6737
subst 6550 569 1 6738 1512
subst 6534 576 5 6535 6739
mp 1136 1512 6740
intro 6741
mp 6200 6515 6742
intro 6743
dne 6744
intro 6745
intro 6746
gen 6747
gen 6748
mp 4866 1512 6749
mp 5985 6750 1512
intro 6751
mp 5988 6198 6752
intro 6753
mp 5991 6155 6754
intro 6755
mp 6153 6154 6756
intro 6757
intro 6758
mp 6014 1512 1512
intro 6760
intro 6761
mp 6016 1512 6762
intro 6763
dne 6764
mp 6014 6759 6765
intro 6766
mp 5985 1512 1512
intro 6768
intro 6769
mp 6016 1512 6770
intro 6771
dne 6772
mp 5985 6767 6773
intro 6774
mp 6017 6775 1512
mp 6119 1512 6776
intro 6777
gen 6778
mp 6019 1512 6779
intro 6780
dne 6781
mp 6089 1512 6782
intro 6783
gen 6784
mp 6022 6062 6785
intro 6786
dne 6787
intro 6788
mp 736 1512 1512
intro 6790
intro 6791
mp 835 1512 6792
intro 6793
dne 6794
mp 736 6789 6795
intro 6796
mp 833 1512 1512
intro 6798
intro 6799
mp 835 1512 6800
intro 6801
dne 6802
mp 833 6797 6803
intro 6804
mp 836 1512 1512
intro 6806
intro 6807
mp 838 1512 6808
intro 6809
dne 6810
mp 836 6805 6811
intro 6812
mp 838 1512 5574
intro 6814
dne 6815
mp 232 6813 6816
intro 6817
mp 839 6818 1512
mp 5997 1512 6819
intro 6820
gen 6821
mp 841 1512 6822
intro 6823
dne 6824
mp 5970 1512 6825
intro 6826
gen 6827
mp 844 1512 6828
intro 6829
dne 6830
intro 6831
gen 6832
gen 6833
gen 6834
mp 888 5943 6835
intro 6836
* 356 576
s 6838
= 7 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 5
= 747 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
imp 6852 89
all 6853
imp 789 89
all 6855
imp 6856 89
= 1286 244
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 242 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
all 6867
spec 393 569 1512
spec 6868 252 6869
spec 6857 5 6870
= 169 6839
imp 6872 89
all 6873
imp 6874 89
+ 6844 17
= 747 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6875 6881
imp 6882 89
* 618 747
s 6884
= 7 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 5
= 780 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
* 618 569
s 6899
= 169 6900
imp 6901 89
all 6902
imp 6903 89
* 1 6900
+ 6905 17
= 576 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6904 6911
imp 6912 89
= 7 6900
imp 6914 89
all 6915
imp 6916 89
+ 6905 5
= 576 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 104
imp 6913 6926
* 620 576
s 6928
= 169 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 17
= 747 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
= 7 6929
imp 6943 89
all 6944
imp 6945 89
+ 6934 5
= 747 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 6954 104
imp 6942 6955
all 6956
* 356 747
s 6958
= 169 6959
imp 6960 89
all 6961
imp 6962 89
* 1 6959
+ 6964 17
= 780 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6963 6970
imp 6971 89
= 7 6959
imp 6973 89
all 6974
imp 6975 89
+ 6964 5
= 780 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6976 6982
imp 6983 89
imp 6984 104
imp 6972 6985
all 6986
all 6987
= 1286 519
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 517 6993
imp 6994 89
= 1286 674
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 673 7000
imp 7001 89
imp 7002 104
imp 6995 7003
all 7004
all 7005
all 7006
spec 687 252 1512
spec 7007 127 7008
spec 6988 17 7009
spec 6957 1 7010
spec 6927 5 7011
= 722 127
imp 7013 89
all 7014
imp 7015 89
= 619 252
imp 7017 89
all 7018
imp 7019 89
imp 6898 6925
imp 7020 7021
imp 740 6358
all 7023
spec 7024 17 1512
spec 7022 1 7025
mp 7016 7026 1512
mp 6852 7027 1512
mp 5279 7012 7028
mp 5462 7029 1512
subst 6898 1 5 7030 1512
mp 6883 1512 7031
intro 7032
gen 7033
mp 6854 6871 7034
intro 7035
dne 7036
intro 7037
intro 7038
intro 7039
gen 7040
gen 7041
gen 7042
gen 7043
gen 7044
gen 7045
gen 7046
mp 814 6837 7047
intro 7048
imp 421 341
imp 302 7050
all 7051
+ 252 17
+ 7053 1
= 7054 5
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7052 7059
imp 7060 89
imp 7061 89
imp 302 7062
imp 7063 89
imp 7064 89
all 7065
+ 569 112
+ 7067 1
= 7068 5
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 344 7073
imp 7074 89
imp 7075 89
imp 302 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
spec 354 113 1512
spec 7081 5 7082
imp 789 251
imp 1049 7084
all 7085
all 7086
imp 7087 89
imp 1103 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 756 707
imp 740 7097
all 7098
all 7099
imp 7100 89
all 7101
imp 1333 341
imp 302 7103
all 7104
= 1552 5
imp 7106 89
all 7107
imp 7108 89
imp 789 707
imp 1049 7110
all 7111
all 7112
imp 7113 89
all 7114
imp 7115 89
imp 7109 7116
imp 7105 7117
imp 302 7118
imp 6357 707
imp 568 7120
all 7121
all 7122
imp 7123 89
all 7124
imp 7125 89
imp 2022 7126
imp 344 7127
imp 302 7128
all 7129
= 1516 578
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 575 7135
imp 7136 89
imp 7137 707
imp 568 7138
all 7139
all 7140
imp 7141 89
all 7142
imp 7143 89
imp 5329 7144
imp 344 7145
imp 302 7146
all 7147
all 7148
spec 720 127 1512
spec 7149 112 7150
spec 7130 17 7151
spec 7119 1 7152
mp 302 7153 1512
mp 7052 7154 1512
= 1277 7053
imp 7156 89
all 7157
imp 7158 89
= 1552 7067
imp 7160 89
all 7161
imp 7162 89
imp 7072 7109
imp 7163 7164
= 1608 17
imp 7166 89
all 7167
imp 7168 89
imp 108 2022
imp 7169 7170
all 7171
spec 125 127 1512
spec 7172 4574 7173
spec 7165 1 7174
= 4574 4574
spec 7157 5 1512
refl 4574
law 7178
mp 7176 7177 7179
intro 7180
mp 7159 7175 7181
mp 7058 7182 1512
mp 5758 7155 7183
= 1334 1207
imp 7185 89
all 7186
imp 7187 89
+ 1212 252
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 6357 251
imp 1202 7197
all 7198
all 7199
imp 7200 89
imp 7196 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
* 620 112
s 7210
= 619 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 127
= 5 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
= 127 6003
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 6001 7229
imp 7230 89
= 112 6003
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 6001 7236
imp 7237 89
imp 7231 7238
imp 1049 7239
all 7240
all 7241
imp 7242 89
imp 7224 7243
imp 7244 89
imp 7245 89
all 7246
imp 1333 473
imp 302 7248
all 7249
imp 1581 554
imp 302 7251
all 7252
* 846 127
s 7254
= 169 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 17
= 5 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
= 252 578
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 575 7273
imp 7274 89
imp 7275 592
imp 1202 7276
all 7277
all 7278
imp 7279 89
imp 7268 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 337 7285
imp 7253 7286
imp 550 7287
imp 337 425
imp 302 7289
all 7290
= 5 5455
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 5454 7296
imp 7297 89
= 569 749
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 746 7303
imp 7304 89
= 112 749
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 746 7310
imp 7311 89
imp 7305 7312
imp 568 7313
all 7314
all 7315
imp 7316 89
imp 7298 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 421 7322
imp 7291 7323
imp 417 7324
all 7325
spec 608 1 1512
spec 607 5 7327
spec 7326 112 7328
spec 7288 17 7329
mp 298 7330 1512
mp 7250 7331 1512
= 7068 17
imp 7333 89
all 7334
imp 7335 89
= 113 7067
imp 7337 89
all 7338
imp 7339 89
+ 576 127
= 128 7341
imp 7342 89
all 7343
imp 7344 89
+ 7341 1
= 7346 5
imp 7347 89
all 7348
imp 7349 89
imp 7350 692
imp 7345 7351
spec 5761 7053 5762
spec 7352 5 7353
+ 17 252
= 7355 7053
spec 7338 252 1512
spec 4522 252 4523
mp 7356 7357 7358
intro 7359
mp 7340 7354 7360
mp 7336 7361 1512
mp 117 7332 7362
= 1582 1646
imp 7364 89
all 7365
imp 7366 89
+ 1651 569
= 17 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7367 7373
imp 7374 89
imp 6380 251
imp 1623 7376
all 7377
all 7378
imp 7379 89
imp 7375 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
spec 7386 1 1512
imp 789 7238
imp 1049 7390
all 7391
all 7392
imp 7393 89
imp 7224 7394
imp 7395 89
spec 7204 17 1512
mp 7224 1512 1512
= 252 6284
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 6282 7403
imp 7404 89
= 127 6284
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 6282 7410
imp 7411 89
imp 7405 7412
imp 5325 7413
= 252 749
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 746 7419
imp 7420 89
imp 7305 7421
imp 1623 7422
all 7423
spec 7424 5 1512
spec 7414 1 7425
mp 1049 7426 1512
* 356 780
s 7428
= 7 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 5
= 1286 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
imp 7442 7405
imp 5325 7443
imp 6380 7305
imp 1623 7445
all 7446
spec 7447 5 1512
spec 7444 1 7448
mp 1049 7449 1512
mp 789 7450 1512
mp 7231 7427 7451
intro 7452
intro 7453
gen 7454
gen 7455
mp 7393 7398 7456
intro 7457
mp 7396 7397 7458
intro 7459
mp 7206 7389 7460
intro 7461
intro 7462
mp 7242 1512 1512
intro 7464
intro 7465
mp 7244 1512 7466
intro 7467
dne 7468
mp 7242 7463 7469
intro 7470
intro 7398
intro 7472
mp 7244 1512 7473
intro 7474
dne 7475
mp 7224 7471 7476
intro 7477
mp 7245 7478 1512
mp 7388 1512 7479
intro 7480
gen 7481
mp 7247 7363 7482
intro 7483
dne 7484
mp 7209 1512 7485
intro 7486
gen 7487
mp 7102 7184 7488
intro 7489
dne 7490
intro 7491
mp 7058 1512 1512
intro 7493
intro 7494
mp 7060 1512 7495
intro 7496
dne 7497
mp 7058 7492 7498
intro 7499
mp 7052 1512 1512
intro 7501
intro 7502
mp 7060 1512 7503
intro 7504
dne 7505
mp 7052 7500 7506
intro 7507
mp 7061 1512 1512
intro 7509
intro 7510
mp 7063 1512 7511
intro 7512
dne 7513
mp 7061 7508 7514
intro 7515
mp 302 1512 1512
intro 7517
intro 7518
mp 7063 1512 7519
intro 7520
dne 7521
mp 302 7516 7522
intro 7523
mp 7064 7524 1512
mp 7096 1512 7525
intro 7526
gen 7527
mp 7066 7083 7528
intro 7529
dne 7530
gen 7531
gen 7532
gen 7533
gen 7534
mp 773 7049 7535
intro 7536
= 169 127
imp 7538 89
all 7539
imp 7540 89
imp 756 7238
imp 7541 7542
all 7543
all 7544
imp 7545 89
all 7546
imp 7547 89
imp 337 7548
all 7549
= 25 17
imp 7551 89
all 7552
imp 7553 89
spec 7549 5 1512
spec 92 5 1512
mp 7554 7555 7556
intro 7557
= 169 618
imp 7559 89
all 7560
imp 7561 89
imp 7562 7542
all 7563
all 7564
imp 7565 89
all 7566
imp 7567 89
imp 480 7568
imp 7549 7569
all 7570
= 2 17
imp 7572 89
all 7573
imp 7574 89
imp 236 708
all 7576
all 7577
imp 7578 89
all 7579
imp 7580 89
imp 7575 7581
ind 7549
= 0 244
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 242 7588
imp 7589 89
imp 6010 7590
imp 236 7591
all 7592
all 7593
spec 7579 0 1512
= 169 17
imp 7596 89
all 7597
imp 7598 89
spec 181 5 1512
= 722 0
imp 7601 89
all 7602
imp 7603 89
imp 97 5333
imp 7604 7605
spec 5342 0 5343
spec 7606 5 7607
mp 236 7608 1512
mp 7575 7609 2384
mp 7599 7600 7610
intro 7611
dne 7612
intro 7613
intro 7614
gen 7615
gen 7616
mp 7594 7595 7617
intro 7618
intro 7619
mp 7582 7583 7620
mp 337 1512 1512
= 169 620
imp 7623 89
all 7624
imp 7625 89
imp 789 592
imp 7626 7627
all 7628
all 7629
imp 7630 89
all 7631
imp 7632 89
imp 6291 89
all 7634
imp 756 89
all 7636
imp 7637 89
= 780 244
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 242 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
all 7648
spec 393 252 1512
spec 7649 127 7650
spec 7638 5 7651
imp 6357 7312
imp 850 7653
all 7654
all 7655
imp 7656 89
all 7657
imp 7658 89
* 618 252
s 7660
= 169 7661
imp 7662 89
all 7663
imp 7664 89
* 1 7661
+ 7666 17
= 5 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7665 7672
imp 7673 89
imp 7421 7312
imp 740 7675
all 7676
all 7677
imp 7678 89
imp 7674 7679
imp 7680 89
imp 7681 89
all 7682
= 59 569
imp 7684 89
all 7685
imp 7686 89
imp 1333 7687
imp 302 7688
all 7689
* 620 569
s 7691
= 169 7692
imp 7693 89
all 7694
imp 7695 89
* 1 7692
+ 7697 17
= 5 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7696 7703
imp 7704 89
= 569 782
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 779 7710
imp 7711 89
= 112 782
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 779 7717
imp 7718 89
imp 7712 7719
imp 1049 7720
all 7721
all 7722
imp 7723 89
imp 7705 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 1333 7729
imp 7690 7730
imp 1263 7731
= 59 576
imp 7733 89
all 7734
imp 7735 89
imp 337 7736
imp 302 7737
all 7738
= 5 6876
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 6875 7744
imp 7745 89
= 576 6350
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 6348 7751
imp 7752 89
= 112 6350
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 6348 7758
imp 7759 89
imp 7753 7760
imp 568 7761
all 7762
all 7763
imp 7764 89
imp 7746 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 1581 7770
imp 7739 7771
imp 1619 7772
all 7773
= 747 578
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 575 7779
imp 7780 89
imp 7781 592
imp 568 7782
all 7783
all 7784
imp 7785 89
imp 564 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 337 7791
imp 557 7792
imp 550 7793
all 7794
all 7795
spec 608 5 1512
spec 7796 112 7797
spec 7774 17 7798
spec 7732 1 7799
mp 417 7800 1512
imp 1675 7687
imp 302 7802
spec 7803 1 1512
mp 302 7804 1512
= 128 569
imp 7806 89
all 7807
imp 7808 89
imp 5758 108
imp 1831 7810
spec 125 1 1512
spec 124 112 7812
spec 7811 252 7813
mp 421 7814 1512
mp 7809 7815 1512
mp 1581 7805 7816
intro 7817
intro 7818
gen 7819
mp 428 7801 7820
= 1608 127
imp 7822 89
all 7823
imp 7824 89
imp 5329 108
imp 6497 7826
spec 124 569 7812
spec 7827 112 7828
* 618 576
s 7830
= 7 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 5
= 747 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
imp 7844 1791
imp 789 1887
all 7846
= 8 1286
imp 7848 89
all 7849
imp 7850 89
imp 6864 7851
all 7852
all 7853
spec 613 569 1512
spec 7854 252 7855
spec 7847 17 7856
spec 7845 1 7857
mp 6291 7858 1512
mp 1675 7829 7859
mp 7825 7860 1512
mp 421 7821 7861
imp 6380 7719
imp 3586 7863
all 7864
all 7865
imp 7866 89
all 7867
imp 7868 89
spec 7867 1 1512
= 5 252
imp 7871 89
= 722 576
imp 7873 89
all 7874
imp 7875 89
= 569 6977
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 6976 7881
imp 7882 89
= 127 6977
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 6976 7888
imp 7889 89
imp 7883 7890
imp 7876 7891
= 252 6350
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 6348 7897
imp 7898 89
imp 7753 7899
imp 1202 7900
all 7901
spec 7902 5 1512
spec 7892 1 7903
mp 740 7904 1512
* 356 1286
s 7906
= 7 7907
imp 7908 89
all 7909
imp 7910 89
* 1 7907
+ 7912 5
= 1516 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7911 7918
imp 7919 89
imp 7920 7883
imp 7876 7921
imp 6404 7753
imp 1202 7923
all 7924
spec 7925 5 1512
spec 7922 1 7926
mp 740 7927 1512
mp 6357 7928 1512
mp 7421 7905 7929
intro 7930
= 25 569
imp 7932 89
all 7933
imp 7934 89
spec 6500 252 6501
spec 6507 252 6508
mp 850 7937 1512
mp 7935 7936 7938
mp 7872 7939 1512
mp 740 7931 7940
mp 7312 1512 7941
intro 7942
* 6 747
s 7944
= 169 7945
imp 7946 89
all 7947
imp 7948 89
* 1 7945
+ 7950 17
= 127 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7949 7956
imp 7957 89
subst 3665 5 252 1512 3673
* 846 780
s 7960
= 7 7961
imp 7962 89
all 7963
imp 7964 89
* 1 7961
+ 7966 5
= 1286 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7965 7972
imp 7973 89
* 1644 747
s 7975
= 7 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 5
= 127 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
= 619 7961
imp 7990 89
all 7991
imp 7992 89
+ 7966 127
= 1286 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
* 1644 1286
s 8002
= 1334 8003
imp 8004 89
all 8005
imp 8006 89
* 1 8003
+ 8008 252
= 1516 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8007 8014
imp 8015 89
= 7 8003
imp 8017 89
all 8018
imp 8019 89
+ 8008 5
= 1516 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
imp 8028 5025
imp 8016 8029
* 1760 1516
s 8031
= 169 8032
imp 8033 89
all 8034
imp 8035 89
* 1 8032
+ 8037 17
= 1624 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8036 8043
imp 8044 89
= 7 8032
imp 8046 89
all 8047
imp 8048 89
+ 8037 5
= 1624 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8049 8055
imp 8056 89
imp 8057 104
imp 8045 8058
all 8059
* 356 1624
s 8061
= 169 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 17
= 1740 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
= 7 8062
imp 8076 89
all 8077
imp 8078 89
+ 8067 5
= 1740 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8079 8085
imp 8086 89
imp 8087 104
imp 8075 8088
all 8089
all 8090
= 1853 519
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 517 8096
imp 8097 89
= 1853 674
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 673 8103
imp 8104 89
imp 8105 104
imp 8098 8106
all 8107
all 8108
all 8109
spec 687 780 1512
spec 8110 747 8111
spec 8091 252 8112
spec 8060 112 8113
spec 8030 1 8114
mp 8001 8115 1512
mp 7974 8116 1512
subst 7989 112 1 8117 1512
intro 8118
* 6 1286
s 8120
= 169 8121
imp 8122 89
all 8123
imp 8124 89
* 1 8121
+ 8126 17
= 1516 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8125 8132
imp 8133 89
= 1 569
refl 252
law 8136
subst 8135 252 5 7959 8137
subst 8134 5 252 8138 1512
mp 7974 8119 8139
subst 7958 252 5 7959 8140
mp 7312 1512 8141
intro 8142
mp 7872 7943 8143
intro 8144
dne 8145
intro 8146
intro 8147
gen 8148
gen 8149
mp 7656 7870 8150
intro 8151
intro 8152
mp 7678 1512 1512
intro 8154
intro 8155
mp 7680 1512 8156
intro 8157
dne 8158
mp 7678 8153 8159
intro 8160
mp 7674 1512 1512
intro 8162
intro 8163
mp 7680 1512 8164
intro 8165
dne 8166
mp 7674 8161 8167
intro 8168
mp 7681 8169 1512
mp 7869 1512 8170
intro 8171
gen 8172
mp 7683 7862 8173
intro 8174
dne 8175
mp 7659 1512 8176
intro 8177
gen 8178
mp 7635 7652 8179
intro 8180
dne 8181
mp 7633 1512 8182
intro 8183
gen 8184
mp 7547 7622 8185
intro 8186
dne 8187
intro 8188
= 25 168
imp 8190 89
all 8191
imp 8192 89
imp 186 108
imp 8193 8194
spec 124 193 7812
spec 8195 17 8196
spec 102 1 1512
mp 102 8197 8198
mp 480 8199 1512
mp 337 8189 8200
intro 8201
intro 8202
gen 8203
mp 7571 7621 8204
mp 7550 7558 8205
intro 8206
intro 8207
intro 8208
gen 8209
gen 8210
gen 8211
gen 8212
mp 721 7537 8213
intro 8214
+ 527 5
= 8216 252
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 673 8221
imp 8222 89
+ 527 17
= 8224 252
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 517 8229
imp 8230 89
= 722 7661
imp 8232 89
all 8233
imp 8234 89
* 7661 1
+ 8236 112
= 8237 569
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
= 7 7661
imp 8245 89
all 8246
imp 8247 89
+ 8236 5
= 8249 569
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8256 4844
imp 8244 8257
* 7692 1
+ 8259 17
= 8260 576
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 7696 8265
imp 8266 89
= 7 7692
imp 8268 89
all 8269
imp 8270 89
+ 8259 5
= 8272 576
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
imp 8279 104
imp 8267 8280
all 8281
= 644 747
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 643 8287
imp 8288 89
= 362 747
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 360 8294
imp 8295 89
imp 8296 104
imp 8289 8297
all 8298
all 8299
spec 663 127 1512
spec 8300 237 8301
spec 8282 5 8302
spec 8258 1 8303
+ 7666 5
= 569 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8248 8310
imp 8311 89
imp 8312 8256
* 571 1
+ 8314 5
= 8315 576
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 575 8320
imp 8321 89
imp 585 8322
all 8323
= 747 244
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 242 8329
imp 8330 89
= 376 747
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 242 8336
imp 8337 89
imp 8331 8338
all 8339
all 8340
spec 668 127 1512
spec 8341 112 8342
spec 8324 17 8343
spec 8313 5 8344
mp 526 8345 1512
mp 8231 8304 8346
spec 8313 1 8344
mp 681 8348 1512
mp 8223 8347 8349
intro 8350
intro 8351
gen 8352
gen 8353
gen 8354
gen 8355
gen 8356
mp 688 8215 8357
intro 8358
mp 242 1512 1512
intro 8360
intro 8361
mp 250 1512 8362
intro 8363
dne 8364
mp 242 1512 8365
mp 248 1512 1512
intro 8367
intro 8368
mp 250 1512 8369
intro 8370
dne 8371
spec 8226 1 1512
* 485 5
+ 8374 17
= 8375 1
= 1 252
refl 127
law 8378
subst 8377 127 244 1512 8379
= 8375 42
= 527 518
spec 66 238 1512
spec 8382 1 8383
refl 376
law 8385
subst 8381 375 243 8384 8386
subst 8376 244 127 8380 8387
mp 377 8373 8388
intro 8389
mp 8228 1512 8390
intro 8391
gen 8392
mp 247 8372 8393
intro 8394
dne 8395
mp 380 8366 8396
intro 8397
intro 8398
gen 8399
gen 8400
gen 8401
gen 8402
mp 669 8359 8403
intro 8404
imp 630 89
all 8406
+ 625 17
= 626 8408
+ 1 127
= 8410 4521
= 127 112
imp 8411 8412
= 4500 13
= 252 5
imp 8414 8415
all 8416
spec 46 112 1512
spec 8417 17 8418
spec 8413 625 8419
+ 5136 127
= 8421 1
= 569 1
* 620 1
+ 8424 112
+ 5136 112
= 8425 8426
imp 337 4844
imp 121 8428
spec 214 5 1512
spec 8429 1 8430
= 722 620
imp 8432 89
all 8433
imp 8434 89
= 619 846
imp 8436 89
all 8437
imp 8438 89
+ 1053 112
= 8440 569
+ 8424 127
= 8442 569
imp 8443 204
imp 8441 8444
imp 8439 8445
= 1334 1644
imp 8447 89
all 8448
imp 8449 89
+ 1206 127
= 8451 576
* 846 1
+ 8453 252
= 8454 576
imp 8455 204
imp 8452 8456
imp 8450 8457
all 8458
= 1582 1760
imp 8460 89
all 8461
imp 8462 89
+ 1645 252
= 8464 747
* 1644 1
+ 8466 17
= 8467 747
imp 8468 204
imp 8465 8469
imp 8463 8470
all 8471
all 8472
= 619 1888
imp 8474 89
all 8475
imp 8476 89
+ 1761 112
= 8478 780
* 1760 1
+ 8480 17
= 8481 780
imp 8482 204
imp 8479 8483
imp 8477 8484
all 8485
all 8486
all 8487
= 626 1286
= 629 1286
imp 8490 204
imp 8489 8491
imp 624 8492
all 8493
all 8494
all 8495
all 8496
spec 638 252 1512
spec 8497 127 8498
spec 8488 17 8499
spec 8473 112 8500
spec 8459 1 8501
spec 8446 5 8502
mp 8435 8503 1512
mp 630 8504 1512
mp 627 8505 1512
mp 108 8431 8506
= 1334 846
imp 8508 89
all 8509
imp 8510 89
= 8421 569
= 8425 569
imp 8513 337
imp 8512 8514
imp 8511 8515
= 1582 1644
imp 8517 89
all 8518
imp 8519 89
+ 1206 252
= 8521 576
+ 8453 127
= 8523 576
imp 8524 204
imp 8522 8525
imp 8520 8526
all 8527
= 1676 1760
imp 8529 89
all 8530
imp 8531 89
+ 1645 569
= 8533 747
imp 8534 8469
imp 8532 8535
all 8536
all 8537
spec 8488 112 8499
spec 8538 17 8539
spec 8528 5 8540
spec 8516 1 8541
mp 624 8542 1512
mp 627 8543 1512
mp 630 8544 1512
mp 204 8507 8545
subst 3665 5 1 8546 3673
subst 3534 1 5 8547 3536
refl 8408
law 8549
subst 8427 5 1 8548 8550
= 1 8440
refl 629
law 8553
subst 8552 629 252 1512 8554
subst 8423 629 8408 8551 8555
subst 8422 252 8408 8556 1512
mp 8409 8420 8557
mp 5024 1512 8558
intro 8559
gen 8560
mp 8407 1512 8561
intro 8562
dne 8563
mp 37 1512 8564
intro 8565
gen 8566
mp 647 1512 8567
intro 8568
dne 8569
intro 8570
mp 655 1512 1512
intro 8572
intro 8573
mp 657 1512 8574
intro 8575
dne 8576
mp 655 8571 8577
intro 8578
mp 360 1512 1512
intro 8580
intro 8581
mp 657 1512 8582
intro 8583
dne 8584
mp 360 8579 8585
intro 8586
mp 658 8587 1512
intro 8588
mp 648 1512 1512
intro 8590
intro 8591
mp 650 1512 8592
intro 8593
dne 8594
mp 648 8589 8595
intro 8596
mp 643 1512 1512
intro 8598
intro 8599
mp 650 1512 8600
intro 8601
dne 8602
mp 643 8597 8603
intro 8604
mp 651 8605 1512
intro 8606
intro 8607
gen 8608
gen 8609
gen 8610
gen 8611
mp 664 8405 8612
intro 8613
s 8421
+ 8615 1
= 8616 8421
imp 8617 89
all 8618
imp 8619 89
spec 181 626 1512
+ 8440 1
= 8622 8421
imp 8623 89
all 8624
imp 8625 89
= 8616 8440
imp 8627 89
all 8628
imp 8629 89
+ 5500 252
s 8631
+ 8632 1
* 846 17
+ 8634 127
= 8633 8635
imp 8636 89
all 8637
imp 8638 89
+ 8635 1
= 8640 5
imp 8641 89
all 8642
imp 8643 89
= 8633 5
imp 8645 89
all 8646
imp 8647 89
imp 8644 8648
imp 8639 8649
* 1644 127
+ 8651 569
s 8652
+ 8653 1
= 8654 17
imp 8655 89
all 8656
imp 8657 89
= 8654 5
imp 8659 89
all 8660
imp 8661 89
imp 108 8662
imp 8658 8663
all 8664
s 626
spec 125 8666 1512
spec 8665 629 8667
spec 8650 626 8668
+ 5136 620
+ 8670 1
= 8671 8440
imp 8672 89
all 8673
imp 8674 89
= 8616 8670
imp 8676 89
all 8677
imp 8678 89
+ 5500 846
= 8633 8680
imp 8681 89
all 8682
imp 8683 89
+ 8680 1
= 8685 5
imp 8686 89
all 8687
imp 8688 89
imp 8689 8648
imp 8684 8690
+ 625 618
spec 8665 8692 8667
spec 8691 629 8693
+ 5136 618
+ 8695 1
= 8696 8670
imp 8697 89
all 8698
imp 8699 89
= 8616 8695
imp 8701 89
all 8702
imp 8703 89
+ 5500 620
= 8633 8705
imp 8706 89
all 8707
imp 8708 89
+ 8705 1
= 8710 5
imp 8711 89
all 8712
imp 8713 89
imp 8714 8648
imp 8709 8715
+ 625 356
spec 8665 8717 8667
spec 8716 8692 8718
= 8666 8717
= 8615 1
imp 8721 8648
spec 110 8666 1512
spec 8722 8717 8723
= 1 8695
addS 625 112
law 8726
refl 8717
law 8728
subst 8725 8717 8666 8727 8729
mp 8720 8724 8730
mp 8704 8719 8731
+ 5136 1
= 8733 5136
imp 8734 89
all 8735
imp 8736 89
+ 5500 1
= 8738 5500
imp 8739 89
all 8740
imp 8741 89
+ 5500 5
= 8710 8743
imp 8744 89
all 8745
imp 8746 89
imp 2790 8747
imp 8742 8748
+ 8651 1
= 8750 8651
imp 8751 89
all 8752
imp 8753 89
+ 8651 17
+ 8755 1
+ 8651 5
= 8756 8757
imp 8758 89
all 8759
imp 8760 89
imp 108 8761
imp 8754 8762
all 8763
+ 6678 1
= 8765 112
imp 8766 89
all 8767
imp 8768 89
+ 6678 17
+ 8770 1
= 8771 135
imp 8772 89
all 8773
imp 8774 89
imp 108 8775
imp 8769 8776
all 8777
all 8778
spec 144 625 1512
spec 8779 625 8780
spec 8764 356 8781
spec 8749 618 8782
spec 92 625 1512
mp 8737 8783 8784
mp 624 8785 1512
mp 8700 8732 8786
mp 8679 8694 8787
+ 1053 1
= 8789 8440
imp 8790 89
all 8791
imp 8792 89
= 8671 1053
imp 8794 89
all 8795
imp 8796 89
= 8685 8634
imp 8798 89
all 8799
imp 8800 89
+ 8634 1
= 8802 5
imp 8803 89
all 8804
imp 8805 89
imp 8806 8689
imp 8801 8807
+ 8651 1644
+ 8809 1
= 8810 17
imp 8811 89
all 8812
imp 8813 89
= 8810 5
imp 8815 89
all 8816
imp 8817 89
imp 108 8818
imp 8814 8819
all 8820
spec 125 8692 1512
spec 8821 628 8822
spec 8808 629 8823
* 620 168
+ 8825 1
= 8826 1053
imp 8827 89
all 8828
imp 8829 89
= 8671 8825
imp 8831 89
all 8832
imp 8833 89
* 846 356
= 8685 8835
imp 8836 89
all 8837
imp 8838 89
+ 8835 1
= 8840 5
imp 8841 89
all 8842
imp 8843 89
imp 8844 8689
imp 8839 8845
* 618 6
spec 8821 8847 8822
spec 8846 628 8848
= 8692 8847
= 8670 1
imp 8851 8689
spec 110 8692 1512
spec 8852 8847 8853
= 1 8825
mulS 618 5
law 8856
refl 8847
law 8858
subst 8855 8847 8692 8857 8859
mp 8850 8854 8860
mp 8834 8849 8861
= 8840 1206
imp 8863 89
all 8864
imp 8865 89
imp 5333 8866
imp 5499 8867
= 1676 1644
imp 8869 89
all 8870
imp 8871 89
* 1644 17
+ 8873 1
= 8874 1645
imp 8875 89
all 8876
imp 8877 89
imp 108 8878
imp 8872 8879
all 8880
= 1792 112
imp 8882 89
all 8883
imp 8884 89
* 1760 17
+ 8886 1
= 8887 148
imp 8888 89
all 8889
imp 8890 89
imp 108 8891
imp 8885 8892
all 8893
all 8894
spec 157 618 1512
spec 8895 618 8896
spec 8881 6 8897
spec 8868 1 8898
mp 5495 8899 5533
mp 186 8900 1512
mp 8830 8862 8901
mp 8797 8824 8902
= 629 629
spec 8791 17 1512
mp 8904 8905 8554
intro 8906
mp 8793 8903 8907
mp 8675 8788 8908
mp 8630 8669 8909
= 629 626
= 8440 1
imp 8912 8644
spec 110 629 1512
spec 8913 626 8914
= 1 8421
refl 626
law 8917
subst 8916 626 252 1512 8918
subst 8912 252 626 8919 1512
mp 8911 8915 8920
mp 8626 8910 8921
mp 8620 8621 8922
intro 8923
mp 186 8924 5842
intro 8925
dne 8926
intro 8927
intro 8928
intro 8929
gen 8930
gen 8931
gen 8932
gen 8933
gen 8934
gen 8935
mp 639 8614 8936
intro 8937
imp 3534 89
spec 210 1 1512
spec 209 5 8940
imp 345 337
spec 206 5 1512
spec 8942 1 8943
mp 200 8944 1512
mp 204 8941 8945
imp 4844 121
spec 110 5 1512
spec 8947 1 8948
subst 3534 1 5 1512 3536
mp 104 8949 8950
mp 108 1512 8951
intro 8952
mp 8939 8946 8953
intro 8954
gen 8955
gen 8956
mp 617 8938 8957
intro 8958
+ 5 243
= 8960 127
spec 1829 243 1512
* 5 485
+ 17 8963
= 8964 1
= 25 42
spec 15 5 1512
spec 8966 243 8967
subst 8965 244 127 8380 8968
mp 8961 8962 8969
intro 8970
mp 1831 1512 8971
intro 8972
gen 8973
mp 247 8372 8974
intro 8975
dne 8976
intro 8977
gen 8978
gen 8979
gen 8980
gen 8981
mp 614 8959 8982
intro 8983
= 7 127
imp 8985 89
all 8986
imp 8987 89
* 6 252
s 8989
* 8990 1
* 7661 17
s 8992
= 8991 8993
imp 8994 89
all 8995
imp 8996 89
imp 8988 8997
all 8998
imp 8999 89
all 9000
imp 204 425
imp 302 9002
all 9003
* 6 569
s 9005
* 9006 1
* 6278 17
s 9008
= 9007 9009
imp 9010 89
all 9011
imp 9012 89
imp 480 9013
all 9014
imp 9015 89
all 9016
imp 9017 89
imp 9004 9018
imp 417 9019
spec 499 17 1512
spec 9020 5 9021
mp 550 9022 1512
mp 557 9023 1512
+ 7666 112
= 5 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 8235 9030
imp 9031 89
imp 756 7312
imp 740 9033
all 9034
all 9035
imp 9036 89
imp 9032 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
s 8374
* 484 252
+ 9044 17
* 9043 9045
+ 252 9046
= 9047 519
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 517 9052
imp 9053 89
* 7692 112
s 9055
* 7691 576
+ 9057 127
* 9056 9058
+ 576 9059
= 9060 578
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 575 9065
imp 9066 89
imp 585 9067
imp 568 9068
all 9069
all 9070
imp 9071 89
imp 9054 9072
imp 9073 89
s 375
* 237 127
+ 9076 5
* 9075 9077
+ 127 9078
spec 9040 9079 1512
= 25 484
imp 9081 89
all 9082
imp 9083 89
imp 121 6506
spec 175 5 1512
spec 9085 237 9086
= 128 484
imp 9088 89
all 9089
imp 9090 89
= 25 127
imp 9092 89
all 9093
imp 9094 89
= 113 252
imp 9096 89
all 9097
imp 9098 89
imp 5758 121
imp 9099 9100
= 128 17
imp 9102 89
all 9103
imp 9104 89
imp 108 692
imp 9105 9106
all 9107
spec 125 5 1512
spec 9108 112 9109
spec 9101 237 9110
mp 9095 9111 1512
+ 6176 1
= 9113 484
imp 9114 89
all 9115
imp 9116 89
= 128 6176
imp 9118 89
all 9119
imp 9120 89
* 51 252
= 1277 9122
imp 9123 89
all 9124
imp 9125 89
+ 9122 1
= 9127 5
imp 9128 89
all 9129
imp 9130 89
imp 9131 5758
imp 9126 9132
= 1552 17
imp 9134 89
all 9135
imp 9136 89
imp 108 7109
imp 9137 9138
all 9139
spec 125 112 1512
spec 9140 5628 9141
spec 9133 237 9142
= 112 5628
imp 5025 5758
spec 110 112 1512
spec 9145 5628 9146
= 1 6176
spec 56 112 1512
refl 5628
law 9150
subst 9148 5628 112 9149 9151
mp 9144 9147 9152
mp 9121 9143 9153
= 128 127
imp 9155 89
all 9156
imp 9157 89
= 289 356
imp 9159 89
all 9160
imp 9161 89
= 289 618
imp 9163 89
all 9164
imp 9165 89
= 9127 625
imp 9167 89
all 9168
imp 9169 89
imp 5758 9170
imp 9166 9171
= 289 620
imp 9173 89
all 9174
imp 9175 89
+ 5222 1
= 9177 1053
imp 9178 89
all 9179
imp 9180 89
imp 108 9181
imp 9176 9182
all 9183
= 9177 148
imp 9185 89
all 9186
imp 9187 89
imp 108 9188
imp 550 9189
all 9190
all 9191
spec 157 51 1512
spec 9192 168 9193
spec 9184 112 9194
spec 9172 112 9195
spec 293 17 1512
mp 9162 9196 9197
spec 92 112 1512
mp 9158 9198 9199
mp 9117 9154 9200
mp 9091 9112 9201
mp 9084 9087 9202
mp 517 1512 9203
* 1 9077
+ 9205 127
* 9206 238
+ 9207 5
= 9079 9208
spec 9049 9206 1512
s 527
* 9211 9045
+ 252 9212
* 1 9045
+ 9214 252
* 9215 485
+ 9216 17
= 9213 9217
s 8236
* 7660 569
+ 9220 5
* 9219 9221
+ 569 9222
* 1 9221
+ 9224 569
* 9225 7661
+ 9226 5
= 9223 9227
all 9228
s 8259
* 7691 17
+ 9231 5
* 9230 9232
+ 17 9233
* 1 9232
+ 9235 17
* 9236 7692
+ 9237 5
= 9234 9238
all 9239
all 9240
spec 512 237 1512
spec 9241 127 9242
spec 9229 5 9243
spec 9218 1 9244
mp 9209 9210 9245
intro 9246
mp 9051 9204 9247
intro 9248
mp 9054 1512 9249
= 8314 9059
imp 9251 89
all 9252
imp 9253 89
* 6839 1
= 9255 5
imp 9256 89
all 9257
imp 9258 89
+ 747 5
= 9260 6876
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 6875 9265
imp 9266 89
imp 9259 9267
imp 6883 9268
+ 9220 112
* 8993 9270
= 169 6885
imp 9272 89
all 9273
imp 9274 89
+ 6890 17
= 780 9276
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 9275 9281
imp 9282 89
* 6885 1
= 9284 5
imp 9285 89
all 9286
imp 9287 89
+ 780 5
= 9289 9276
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9275 9294
imp 9295 89
imp 9288 9296
imp 9283 9297
all 9298
= 169 7429
imp 9300 89
all 9301
imp 9302 89
+ 7434 17
= 1286 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9303 9309
imp 9310 89
* 7429 1
= 9312 5
imp 9313 89
all 9314
imp 9315 89
+ 1286 5
= 9317 9304
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9303 9322
imp 9323 89
imp 9316 9324
imp 9311 9325
all 9326
all 9327
= 1516 519
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 517 9333
imp 9334 89
+ 1516 5
= 9336 519
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 517 9341
imp 9342 89
imp 531 9343
imp 9335 9344
all 9345
all 9346
all 9347
spec 545 569 1512
spec 9348 252 9349
spec 9328 5 9350
spec 9299 1 9351
spec 9269 9271 9352
mp 585 9353 1512
= 8314 9056
imp 9355 89
all 9356
imp 9357 89
* 846 576
s 9359
* 9360 127
s 9361
= 9255 9362
imp 9363 89
all 9364
imp 9365 89
* 9362 5
= 9255 9367
imp 9368 89
all 9369
imp 9370 89
imp 9366 9371
= 9284 17
imp 9373 89
all 9374
imp 9375 89
= 9284 69
imp 9377 89
all 9378
imp 9379 89
imp 9376 9380
all 9381
spec 322 8990 1512
spec 9382 8993 9383
spec 9372 9270 9384
= 7 569
imp 9386 89
all 9387
imp 9388 89
* 6 576
s 9390
* 9391 1
= 9392 9362
imp 9393 89
all 9394
imp 9395 89
imp 9389 9396
spec 9397 5 1512
mp 568 9398 1512
mp 9358 9385 9399
mp 9254 9354 9400
intro 9401
intro 9402
gen 9403
gen 9404
mp 9071 9250 9405
intro 9406
mp 9074 9080 9407
intro 9408
mp 9042 1512 9409
intro 9410
gen 9411
mp 9001 9024 9412
intro 9413
dne 9414
intro 9415
intro 9416
intro 9417
gen 9418
gen 9419
gen 9420
gen 9421
mp 609 8984 9422
intro 9423
mp 517 1512 1512
intro 9425
intro 9426
mp 525 1512 9427
intro 9428
dne 9429
mp 517 1512 9430
mp 523 1512 1512
intro 9432
intro 9433
mp 525 1512 9434
intro 9435
dne 9436
+ 569 17
= 9438 9025
imp 9439 89
all 9440
imp 9441 89
= 8236 17
imp 9443 89
all 9444
+ 576 112
+ 7697 127
= 9446 9447
imp 9448 89
all 9449
imp 9450 89
* 8 7661
+ 9452 112
= 9438 9453
spec 9449 8 1512
* 18 7692
+ 9456 127
= 4521 9457
* 5 7661
+ 9459 112
= 1 576
refl 569
law 9462
subst 9461 569 9460 1512 9463
* 17 7692
+ 9465 127
+ 9466 1
= 9467 9457
* 7692 5
= 1 9469
refl 8236
law 9471
subst 9470 8236 17 1512 9472
subst 2278 17 8236 9473 2382
+ 9466 9469
= 9475 1
* 127 252
* 1 9477
* 5 9477
+ 253 112
+ 9479 9480
+ 5 9481
+ 3062 9482
+ 9478 9483
+ 1 9484
= 1 9457
= 9457 1
+ 9479 253
+ 5 9488
+ 3062 9489
+ 9478 9490
+ 1 9491
+ 9492 112
* 252 569
* 5 9494
* 17 9494
+ 9496 5026
+ 17 9497
+ 975 9498
+ 9495 9499
+ 5 9500
+ 9501 127
= 9502 1
+ 9491 112
+ 1 9504
+ 9500 127
+ 5 9506
= 9507 8
= 9506 1
+ 9490 112
+ 9478 9510
+ 9499 127
+ 9495 9512
+ 9495 1
= 9513 9514
= 9512 1
+ 9489 112
+ 3062 9517
+ 9498 127
+ 975 9519
= 9520 3038
= 9519 1
+ 9488 112
+ 5 9523
+ 9497 127
+ 17 9525
= 9526 25
+ 9497 1
+ 5026 1
+ 9496 9529
= 9528 9530
* 569 576
* 112 9532
+ 9533 5
+ 9534 1
+ 9533 8
= 9535 9536
all 9537
spec 23 9479 1512
spec 9538 253 9539
spec 9531 112 9540
refl 9524
law 9542
subst 9527 9523 9481 9541 9543
+ 9498 1
+ 17 9528
= 9545 9546
+ 112 8
= 159 9548
all 9549
spec 23 5 1512
spec 9550 9488 9551
spec 9547 112 9552
subst 9522 9524 9482 9544 9553
refl 9518
law 9555
subst 9521 9517 9482 9554 9556
+ 9499 1
+ 975 9545
= 9558 9559
+ 3043 5
+ 9561 1
+ 3043 8
= 9562 9563
all 9564
spec 23 3062 1512
spec 9565 9489 9566
spec 9560 112 9567
subst 9516 9518 9483 9557 9568
refl 9511
law 9570
subst 9515 9510 9483 9569 9571
+ 9500 1
+ 9495 9558
= 9573 9574
* 17 9532
+ 9576 5
+ 9577 1
+ 9576 8
= 9578 9579
all 9580
spec 23 9478 1512
spec 9581 9490 9582
spec 9575 112 9583
subst 9509 9511 9484 9572 9584
refl 9505
law 9586
subst 9508 9504 9484 9585 9587
+ 9501 1
+ 5 9573
= 9589 9590
spec 23 1 1512
spec 22 9491 9592
spec 9591 112 9593
subst 9503 9505 9485 9588 9594
= 9457 8410
= 9456 1
+ 9477 252
+ 51 9598
* 13 9599
+ 5 17
+ 9494 569
+ 51 9602
* 9601 9603
= 9604 1
+ 9478 3062
+ 1 9606
+ 9607 9489
+ 9495 975
+ 5 9609
+ 9610 9498
= 9611 1
+ 9606 9489
+ 1 9613
+ 9609 9498
+ 5 9615
= 9616 8
+ 9609 1
+ 9495 3038
= 9618 9619
spec 9581 3062 9582
spec 9620 9489 9621
refl 9614
law 9623
subst 9617 9613 9491 9622 9624
+ 9610 1
+ 5 9618
= 9626 9627
spec 22 9606 9592
spec 9628 9489 9629
subst 9612 9614 9492 9625 9630
* 1 9599
* 5 9599
+ 9632 9633
* 5 9603
* 17 9603
+ 9635 9636
= 9637 1
+ 9607 9633
+ 9610 9636
= 9640 9626
= 9636 1
* 5 51
* 5 9598
+ 9643 9644
* 17 51
* 17 9602
+ 9646 9647
= 9648 1
+ 5 9644
+ 17 9647
= 9651 25
+ 9494 1
* 17 9653
+ 9496 70
= 9654 9655
* 112 8
+ 148 311
= 9657 9658
all 9659
spec 74 5 1512
spec 9660 9477 9661
spec 9656 252 9662
refl 9650
law 9664
subst 9652 9644 9488 9663 9665
+ 1 9647
= 9648 9667
refl 9645
law 9669
subst 9668 9643 5 4234 9670
subst 9649 9650 9489 9666 9671
* 17 289
+ 9646 70
= 9673 9674
spec 9660 51 9661
spec 9675 9598 9676
subst 9642 9645 9489 9672 9677
refl 9639
law 9679
subst 9641 9633 9489 9678 9680
+ 1 9636
= 9637 9682
= 9635 1
* 1 9598
+ 52 9685
* 5 9602
+ 9643 9687
= 9688 1
+ 1 9685
+ 5 9687
= 9691 8
* 5 9653
+ 9495 59
= 9693 9694
spec 74 1 1512
spec 73 9477 9696
spec 9695 252 9697
refl 9690
law 9699
subst 9692 9685 9606 9698 9700
+ 1 9687
= 9688 9702
spec 53 1 1512
refl 9686
law 9705
subst 9703 52 1 9704 9706
subst 9689 9690 9607 9701 9707
* 5 289
+ 9643 59
= 9709 9710
spec 73 51 9696
spec 9711 9598 9712
subst 9684 9686 9607 9708 9713
refl 9634
law 9715
subst 9683 9632 9607 9714 9716
subst 9638 9639 9608 9681 9717
* 9601 1
+ 59 70
= 9719 9720
spec 80 1 1512
spec 79 5 9722
spec 9721 9599 9723
subst 9605 9634 9608 9718 9724
subst 9605 9608 9492 9631 9725
* 13 7661
* 9601 7692
= 9728 9719
= 7692 1
+ 9598 51
+ 9602 51
= 9732 1
+ 51 252
+ 9477 9734
+ 9494 289
+ 51 9653
= 9736 9737
+ 9532 8
+ 9532 1
+ 5 9740
= 9739 9741
all 9742
spec 34 9477 1512
spec 9743 51 9744
spec 9738 252 9745
+ 9477 4564
+ 569 51
+ 9494 9748
= 9749 9653
+ 1 569
= 1552 9751
spec 15 252 1512
spec 9752 51 9753
refl 9747
law 9755
subst 9750 4564 9734 9754 9756
+ 9602 1
+ 9494 1552
= 9758 9759
+ 9532 5
+ 9761 1
= 9762 9739
all 9763
spec 23 9477 1512
spec 9764 252 9765
spec 9760 51 9766
subst 9733 9747 9735 9757 9767
subst 9733 9735 9599 9746 9768
s 9598
= 1 9732
+ 9598 0
s 9772
+ 9602 0
s 9774
= 9775 193
add0 9598
law 9777
refl 9773
law 9779
subst 9776 9772 9598 9778 9780
addS 9598 0
law 9782
subst 9733 9773 9770 9781 9783
refl 9731
law 9785
subst 9771 9731 9770 9784 9786
= 7692 193
= 7691 1
* 4550 252
* 9734 569
= 9791 1
+ 252 9477
spec 9752 9477 9753
+ 9122 9477
* 51 569
+ 9796 9494
+ 1 9494
= 9797 9798
spec 56 252 1512
refl 9795
law 9801
subst 9799 9122 252 9800 9802
* 9734 1
+ 55 1392
= 9804 9805
+ 51 5
* 9807 1
+ 55 59
= 9808 9809
all 9810
spec 80 51 1512
spec 9811 127 9812
spec 9806 252 9813
subst 9792 9795 9793 9803 9814
subst 9792 9793 9598 9794 9815
= 7691 4293
= 620 1
= 1 4564
= 4564 1
+ 127 0
s 9821
= 4145 193
add0 127
law 9824
refl 9822
law 9826
subst 9823 9821 127 9825 9827
addS 127 0
law 9829
subst 9820 9822 618 9828 9830
refl 4562
law 9832
subst 9819 4562 618 9831 9833
subst 9818 4562 4550 4567 9834
refl 7660
law 9836
subst 9817 618 4550 9835 9837
subst 9789 9790 9598 9816 9838
refl 7661
law 9840
subst 9788 7660 9598 9839 9841
subst 9730 9770 9731 9787 9842
subst 9730 9731 9599 9769 9843
refl 9727
law 9845
subst 9729 7661 9599 9844 9846
= 9456 7697
spec 8966 1 8967
refl 9452
law 9850
subst 9848 8 13 9849 9851
subst 9597 9727 9600 9847 9852
subst 9597 9600 9492 9726 9853
refl 9453
law 9855
subst 9596 9452 9492 9854 9856
subst 9487 9493 9485 9595 9857
subst 9486 9453 9485 9858 9856
+ 9482 9607
+ 5026 127
+ 9496 9861
+ 17 9862
+ 9863 9610
= 9864 1
+ 3062 9481
+ 9478 9866
+ 1 9867
+ 5 9868
+ 975 9862
+ 9495 9870
+ 5 9871
+ 17 9872
= 9873 1
+ 5 9867
+ 1 9875
+ 17 9871
+ 5 9877
= 9878 8
= 9877 1
+ 5 9866
+ 9478 9881
+ 17 9870
+ 9495 9883
= 9884 9514
+ 17 3038
+ 975 25
= 9886 9887
+ 5 113
= 9548 9889
all 9890
spec 34 5 1512
spec 9891 3062 9892
spec 9888 9481 9893
refl 9882
law 9895
subst 9885 9881 9483 9894 9896
+ 17 9514
+ 9495 25
= 9898 9899
spec 9891 9478 9892
spec 9900 9866 9901
subst 9880 9882 9484 9897 9902
refl 9876
law 9904
subst 9879 9875 9484 9903 9905
spec 9891 1 9892
spec 32 9867 9907
subst 9874 9876 9485 9906 9908
+ 9481 9607
+ 5 9910
+ 9862 9610
+ 17 9912
= 9913 25
= 9912 1
+ 3062 9480
+ 9478 9916
+ 1 9917
+ 9479 9918
+ 975 9861
+ 9495 9920
+ 5 9921
+ 9496 9922
= 9923 1
+ 9479 9917
+ 1 9925
+ 9496 9921
+ 5 9927
= 9928 8
= 9927 1
+ 9479 9916
+ 9478 9931
+ 9496 9920
+ 9495 9933
= 9934 9514
+ 9496 3038
+ 9496 1
+ 975 9937
= 9936 9938
+ 9533 1
+ 5 9940
= 9536 9941
all 9942
spec 34 9479 1512
spec 9943 3062 9944
spec 9939 9480 9945
refl 9932
law 9947
subst 9935 9931 9866 9946 9948
+ 9496 9514
+ 9495 9937
= 9950 9951
spec 9943 9478 9944
spec 9952 9916 9953
subst 9930 9932 9867 9949 9954
refl 9926
law 9956
subst 9929 9925 9867 9955 9957
+ 9496 8
+ 5 9937
= 9959 9960
spec 9943 1 9944
spec 9961 9917 9962
subst 9924 9926 9868 9958 9963
+ 9480 9607
+ 9479 9965
+ 9861 9610
+ 9496 9967
= 9968 9937
= 9967 1
+ 3062 112
+ 9478 9971
+ 1 9972
+ 253 9973
+ 975 127
+ 9495 9975
+ 5 9976
+ 5026 9977
= 9978 1
+ 253 9972
+ 1 9980
+ 5026 9976
+ 5 9982
= 9983 8
= 9982 1
+ 253 9971
+ 9478 9986
+ 5026 9975
+ 9495 9988
= 9989 9514
+ 5026 3038
+ 975 9529
= 9991 9992
+ 5897 8
+ 5897 1
+ 5 9995
= 9994 9996
all 9997
spec 34 253 1512
spec 9998 3062 9999
spec 9993 112 10000
refl 9987
law 10002
subst 9990 9986 9916 10001 10003
+ 5026 9514
+ 9495 9529
= 10005 10006
spec 9998 9478 9999
spec 10007 9971 10008
subst 9985 9987 9917 10004 10009
refl 9981
law 10011
subst 9984 9980 9917 10010 10012
+ 5026 8
+ 5 9529
= 10014 10015
spec 9998 1 9999
spec 10016 9972 10017
subst 9979 9981 9918 10013 10018
+ 112 9607
+ 253 10020
+ 127 9610
+ 5026 10022
= 10023 9529
= 10022 1
+ 112 9606
+ 1 10026
+ 127 9609
+ 5 10028
= 10029 8
= 10028 1
+ 112 3062
+ 9478 10032
+ 127 975
+ 9495 10034
= 10035 9514
= 128 8410
spec 15 112 1512
spec 10037 3062 10038
refl 10033
law 10040
subst 10036 10032 9971 10039 10041
+ 127 9514
+ 9495 128
= 10043 10044
+ 252 8
+ 5 1277
= 10046 10047
all 10048
spec 34 112 1512
spec 10049 9478 10050
spec 10045 3062 10051
subst 10031 10033 9972 10042 10052
refl 10027
law 10054
subst 10030 10026 9972 10053 10055
spec 10049 1 10050
spec 4557 9606 10057
subst 10025 10027 9973 10056 10058
refl 10021
law 10060
subst 10024 10020 9973 10059 10061
+ 9861 1
+ 5026 128
= 10063 10064
+ 5897 5
+ 10066 1
= 10067 9994
all 10068
spec 23 253 1512
spec 10069 112 10070
spec 10065 9607 10071
subst 9970 10021 9974 10062 10072
subst 9970 9974 9918 10019 10073
refl 9966
law 10075
subst 9969 9965 9918 10074 10076
+ 9862 1
+ 9496 10063
= 10078 10079
spec 9538 9480 9539
spec 10080 9607 10081
subst 9915 9966 9919 10077 10082
subst 9915 9919 9868 9964 10083
refl 9911
law 10085
subst 9914 9910 9868 10084 10086
+ 9863 1
+ 17 10078
= 10088 10089
spec 9550 9481 9551
spec 10090 9607 10091
subst 9865 9911 9869 10087 10092
subst 9865 9869 9485 9909 10093
+ 9482 8236
+ 9863 9469
= 10096 10088
= 9469 1
* 9599 1
* 9603 5
= 10100 1
* 9598 1
+ 55 10102
* 9602 5
+ 218 10104
= 10105 1
+ 1 10102
+ 5 10104
= 10108 8
= 10104 1
* 9477 1
+ 10111 1392
* 9494 5
* 569 5
+ 10113 10114
= 10115 1
+ 9478 1392
+ 9495 10114
= 10118 9514
= 2048 4293
spec 66 252 1512
spec 10120 1 10121
refl 10117
law 10123
subst 10119 1392 3062 10122 10124
+ 1 10114
= 10115 10126
= 10113 1
* 127 3062
* 252 975
= 10130 1
* 3629 252
* 253 1
* 5 1392
= 10133 10134
spec 85 127 4423
spec 10135 252 10136
* 1465 252
* 4437 569
= 10139 4293
= 1392 3062
spec 66 127 1512
spec 10141 1 10142
refl 10138
law 10144
subst 10140 1465 3629 10143 10145
= 1 10139
* 10114 1
* 569 59
= 10148 10149
all 10150
spec 86 127 1512
spec 10151 1 10152
spec 4440 252 10153
subst 10147 10138 10129 10154 10145
subst 10131 10138 10132 10146 10155
subst 10131 10132 9478 10137 10156
* 127 1392
* 252 10114
= 10159 1392
refl 10158
law 10161
subst 10160 1392 3062 10122 10162
* 9494 1
* 252 2048
= 10164 10165
spec 10151 252 10152
spec 10166 1 10167
subst 10128 10158 10129 10163 10168
subst 10128 10129 9478 10157 10169
refl 10112
law 10171
subst 10127 10111 9478 10170 10172
subst 10116 10117 9606 10125 10173
* 9602 1
+ 10164 2048
= 10175 10176
* 9761 1
* 9532 1
+ 10179 59
= 10178 10180
all 10181
spec 80 9477 1512
spec 10182 252 10183
spec 10177 1 10184
subst 10110 10112 9606 10174 10185
refl 10107
law 10187
subst 10109 10102 9606 10186 10188
+ 1 10104
= 10105 10190
spec 56 1 1512
refl 10103
law 10193
subst 10191 55 1 10192 10194
subst 10106 10107 9607 10189 10195
* 9603 1
+ 55 10175
= 10197 10198
spec 9811 9598 9812
spec 10199 1 10200
subst 10101 10103 9607 10196 10201
= 9469 64
subst 10203 7661 9599 9844 9472
subst 10098 10099 9607 10202 10204
refl 10095
law 10206
subst 10097 8236 9607 10205 10207
+ 1 9469
= 9475 10209
= 9466 1
= 9466 8410
= 9465 1
= 9465 70
refl 9459
law 10215
subst 10214 7661 9599 9844 10216
subst 10213 9633 9489 9678 10217
refl 9460
law 10219
subst 10212 9459 9489 10218 10220
subst 10211 9517 9482 9554 10221
+ 9460 8236
refl 10223
law 10224
subst 10210 9460 9482 10222 10225
subst 9476 10095 9860 10208 10226
subst 9476 9860 9485 10094 10227
subst 9476 9485 9453 9859 10228
subst 9468 8236 17 9474 10229
subst 9458 9460 569 9464 10230
mp 9454 9455 10231
intro 10232
mp 9451 1512 10233
intro 10234
gen 10235
mp 9445 1512 10236
intro 10237
dne 10238
mp 9442 1512 10239
intro 10240
gen 10241
mp 522 9437 10242
intro 10243
dne 10244
mp 536 9431 10245
intro 10246
intro 10247
intro 10248
gen 10249
gen 10250
gen 10251
gen 10252
gen 10253
mp 546 9424 10254
intro 10255
+ 4141 17
* 723 10257
+ 112 10258
= 10259 1
* 5 112
* 1 10261
* 17 112
* 1 10263
* 112 112
* 17 10265
* 1 10266
+ 17 10263
+ 5 10268
+ 10267 10269
+ 10264 10270
+ 10262 10271
+ 64 10272
* 5 10257
+ 10274 112
* 10275 618
+ 10276 17
= 1 10277
= 10277 1
+ 10267 10268
+ 10264 10280
+ 10262 10281
+ 64 10282
+ 10283 5
* 5 6036
* 112 127
* 5 10286
* 127 127
* 112 10288
* 5 10289
+ 112 10286
+ 10290 10291
+ 10287 10292
+ 10285 10293
+ 2601 10294
+ 10295 17
= 10296 1
+ 10282 5
+ 64 10298
+ 10294 17
+ 2601 10300
+ 2601 1
= 10301 10302
= 10300 1
+ 10281 5
+ 10262 10305
+ 10293 17
+ 10285 10307
+ 10285 1
= 10308 10309
= 10307 1
+ 10280 5
+ 10264 10312
+ 10292 17
+ 10287 10314
+ 10287 1
= 10315 10316
= 10314 1
+ 10268 5
+ 10267 10319
+ 10291 17
+ 10290 10321
+ 10290 1
= 10322 10323
= 10321 1
+ 5 10263
+ 17 10326
+ 112 25
+ 17 113
= 10328 10329
spec 4558 5 4559
spec 10330 10263 10331
+ 10263 5
+ 17 10333
+ 10286 17
+ 112 10335
= 10336 113
+ 10286 1
+ 1 10286
= 10338 10339
spec 15 10263 1512
spec 10340 5 10341
refl 10334
law 10343
subst 10337 10333 10326 10342 10344
+ 10291 1
+ 112 10338
= 10346 10347
spec 4577 10263 4578
spec 10348 5 10349
subst 10325 10334 10327 10345 10350
subst 10325 10327 10269 10332 10351
refl 10320
law 10353
subst 10324 10319 10269 10352 10354
+ 10292 1
+ 10290 10346
= 10356 10357
* 252 252
* 127 10359
* 17 10360
+ 10361 5
+ 10362 1
+ 10361 8
= 10363 10364
all 10365
spec 23 10267 1512
spec 10366 10268 10367
spec 10358 5 10368
subst 10318 10320 10270 10355 10369
refl 10313
law 10371
subst 10317 10312 10270 10370 10372
+ 10293 1
+ 10287 10356
= 10374 10375
* 17 9477
+ 10377 5
+ 10378 1
+ 10377 8
= 10379 10380
all 10381
spec 23 10264 1512
spec 10382 10280 10383
spec 10376 5 10384
subst 10311 10313 10271 10373 10385
refl 10306
law 10387
subst 10310 10305 10271 10386 10388
+ 10294 1
+ 10285 10374
= 10390 10391
* 17 854
+ 10393 5
+ 10394 1
+ 10393 8
= 10395 10396
all 10397
spec 23 10262 1512
spec 10398 10281 10399
spec 10392 5 10400
subst 10304 10306 10272 10389 10401
refl 10299
law 10403
subst 10303 10298 10272 10402 10404
+ 10295 1
+ 2601 10390
= 10406 10407
+ 10333 1
+ 10263 8
= 10409 10410
all 10411
spec 23 64 1512
spec 10412 10282 10413
spec 10408 5 10414
subst 10297 10299 10273 10405 10415
= 10277 42
= 10276 1
+ 10264 17
+ 64 10419
* 10420 4494
+ 10287 112
+ 2601 10422
* 10423 4550
= 10424 1
+ 64 10262
+ 10426 10281
+ 2601 10285
+ 10428 1
+ 2601 10309
= 10429 10430
spec 10412 10262 10413
spec 10431 10281 10432
* 64 4494
* 10419 4494
+ 10434 10435
* 2601 4550
* 10422 4550
+ 10437 10438
= 10439 1
+ 10426 10435
+ 10428 10438
= 10442 10429
= 10438 1
+ 10264 10267
+ 10445 10268
+ 10287 10290
+ 10447 1
+ 10287 10323
= 10448 10449
spec 10382 10267 10383
spec 10450 10268 10451
* 10264 4494
* 17 4494
+ 10453 10454
* 10287 4550
* 112 4550
+ 10456 10457
= 10458 1
+ 10445 10454
+ 10447 10457
= 10461 10448
= 10457 1
+ 9646 10263
* 112 51
+ 10465 10286
= 10466 10339
spec 53 17 1512
refl 10464
law 10469
subst 10467 9646 17 10468 10470
* 112 289
+ 10465 311
= 10472 10473
* 127 8
+ 3778 1465
= 10475 10476
all 10477
spec 74 17 1512
spec 10478 51 10479
spec 10474 112 10480
subst 10463 10464 10268 10471 10481
refl 10460
law 10483
subst 10462 10454 10268 10482 10484
+ 1 10457
= 10458 10486
= 10456 1
* 10264 51
* 10264 112
+ 10489 10490
* 10287 51
* 10287 127
+ 10492 10493
= 10494 1
+ 10264 10490
+ 10287 10493
= 10497 10316
= 10493 1
* 10263 112
* 1 10500
* 10286 127
* 5 10502
= 10503 59
* 10286 1
* 112 1465
= 10505 10506
all 4436
spec 86 17 1512
spec 10508 112 10509
spec 10507 112 10510
refl 10501
law 10512
subst 10504 10500 10266 10511 10513
* 10287 1
* 5 10505
= 10515 10516
spec 85 10263 4423
spec 10517 112 10518
subst 10499 10501 10267 10514 10519
refl 10496
law 10521
subst 10498 10490 10267 10520 10522
+ 1 10493
= 10494 10524
spec 53 10264 1512
refl 10491
law 10527
subst 10525 10489 10264 10526 10528
subst 10495 10496 10445 10523 10529
* 10287 289
+ 10492 10515
= 10531 10532
* 10377 8
* 10377 5
* 10377 1
+ 10535 10536
= 10534 10537
all 10538
spec 74 10264 1512
spec 10539 51 10540
spec 10533 112 10541
subst 10488 10491 10445 10530 10542
refl 10455
law 10544
subst 10487 10453 10445 10543 10545
subst 10459 10460 10446 10485 10546
* 10422 1
+ 10515 311
= 10548 10549
* 10378 1
+ 10536 59
= 10551 10552
all 10553
spec 80 10264 1512
spec 10554 17 10555
spec 10550 4494 10556
subst 10444 10455 10446 10547 10557
subst 10444 10446 10281 10452 10558
refl 10441
law 10560
subst 10443 10435 10281 10559 10561
+ 1 10438
= 10439 10563
= 10437 1
* 64 51
* 64 112
+ 10566 10567
* 2601 51
* 2601 127
+ 10569 10570
= 10571 1
+ 64 10567
+ 2601 10570
= 10574 10302
* 2601 1
* 5 70
= 10576 10577
spec 85 5 4423
spec 10578 112 10579
refl 10573
law 10581
subst 10575 10567 10262 10580 10582
+ 1 10570
= 10571 10584
spec 53 64 1512
refl 10568
law 10587
subst 10585 10566 64 10586 10588
subst 10572 10573 10426 10583 10589
* 2601 289
+ 10569 10576
= 10591 10592
* 10263 8
* 10263 5
* 10263 1
+ 10595 10596
= 10594 10597
all 10598
spec 74 64 1512
spec 10599 51 10600
spec 10593 112 10601
subst 10565 10568 10426 10590 10602
refl 10436
law 10604
subst 10564 10434 10426 10603 10605
subst 10440 10441 10427 10562 10606
* 10423 1
+ 10576 10548
= 10608 10609
* 10333 1
+ 10596 59
= 10611 10612
all 10613
spec 80 64 1512
spec 10614 10419 10615
spec 10610 4494 10616
subst 10425 10436 10427 10607 10617
subst 10425 10427 10283 10433 10618
* 10420 356
* 10423 618
= 10621 10608
= 618 1
spec 10037 51 10038
= 1 4562
= 4562 1
= 9822 193
add0 112
law 10628
refl 4529
law 10630
subst 10627 4267 112 10629 10631
addS 112 0
law 10633
subst 10626 4529 356 10632 10634
refl 4525
law 10636
subst 10625 4525 356 10635 10637
subst 10623 4525 4494 10624 10638
refl 10620
law 10640
subst 10622 356 4494 10639 10641
* 1 618
= 10276 10643
= 10275 1
+ 64 10264
+ 10646 17
+ 2601 10287
+ 10648 1
+ 2601 10316
= 10649 10650
spec 10412 10264 10413
spec 10651 17 10652
= 10275 4521
= 10274 1
* 1 10326
* 5 25
+ 2601 59
= 10657 10658
spec 73 5 9696
spec 10659 10263 10660
= 10274 59
= 10257 1
= 10257 42
spec 4427 17 4428
refl 502
law 10666
subst 10664 406 10263 10665 10667
subst 10663 10333 10326 10342 10668
refl 505
law 10670
subst 10662 502 10326 10669 10671
subst 10655 10656 10646 10661 10672
refl 506
law 10674
subst 10654 505 10646 10673 10675
subst 10645 10647 10420 10653 10676
refl 507
law 10678
subst 10644 506 10420 10677 10679
subst 10418 10620 10421 10642 10680
subst 10418 10421 10283 10619 10681
refl 508
law 10683
subst 10417 507 10283 10682 10684
subst 10279 10284 10273 10416 10685
subst 10278 508 10273 10686 10684
+ 10267 10326
+ 10264 10688
+ 10262 10689
+ 64 10690
+ 17 10691
+ 17 10286
+ 10290 10693
+ 10287 10694
+ 10285 10695
+ 2601 10696
+ 112 10697
= 10698 1
+ 17 10690
+ 64 10700
+ 112 10696
+ 2601 10702
= 10703 10302
= 10702 1
+ 17 10689
+ 10262 10706
+ 112 10695
+ 10285 10708
= 10709 10309
= 10708 1
+ 17 10688
+ 10264 10712
+ 112 10694
+ 10287 10714
= 10715 10316
= 10714 1
+ 10267 10327
+ 112 10693
+ 10290 10719
= 10720 10323
refl 10718
law 10722
subst 10721 10327 10269 10332 10723
+ 112 10323
+ 10290 113
= 10725 10726
spec 4558 10267 4559
spec 10727 10326 10728
subst 10717 10718 10270 10724 10729
refl 10713
law 10731
subst 10716 10712 10270 10730 10732
+ 112 10316
+ 10287 113
= 10734 10735
spec 4558 10264 4559
spec 10736 10688 10737
subst 10711 10713 10271 10733 10738
refl 10707
law 10740
subst 10710 10706 10271 10739 10741
+ 112 10309
+ 10285 113
= 10743 10744
spec 4558 10262 4559
spec 10745 10689 10746
subst 10705 10707 10272 10742 10747
refl 10701
law 10749
subst 10704 10700 10272 10748 10750
+ 112 10302
+ 2601 113
= 10752 10753
spec 4558 64 4559
spec 10754 10690 10755
subst 10699 10701 10273 10751 10756
= 10259 113
= 10258 1
+ 1 1080
+ 51 10760
* 10761 10326
+ 5 939
+ 51 10763
* 10764 10693
= 10765 1
+ 10262 10445
+ 64 10767
+ 10326 10768
+ 10285 10447
+ 2601 10770
+ 10693 10771
= 10772 1
+ 10267 10263
+ 10264 10774
+ 10262 10775
+ 64 10776
+ 5 10777
+ 10290 10286
+ 10287 10779
+ 10285 10780
+ 2601 10781
+ 17 10782
= 10783 1
+ 5 10776
+ 64 10785
+ 17 10781
+ 2601 10787
= 10788 10302
= 10787 1
+ 5 10775
+ 10262 10791
+ 17 10780
+ 10285 10793
= 10794 10309
= 10793 1
+ 5 10774
+ 10264 10797
+ 17 10779
+ 10287 10799
= 10800 10316
+ 17 10323
+ 10290 25
= 10802 10803
spec 9891 10267 9892
spec 10804 10263 10805
refl 10798
law 10807
subst 10801 10797 10688 10806 10808
+ 17 10316
+ 10287 25
= 10810 10811
spec 9891 10264 9892
spec 10812 10774 10813
subst 10796 10798 10689 10809 10814
refl 10792
law 10816
subst 10795 10791 10689 10815 10817
+ 17 10309
+ 10285 25
= 10819 10820
spec 9891 10262 9892
spec 10821 10775 10822
subst 10790 10792 10690 10818 10823
refl 10786
law 10825
subst 10789 10785 10690 10824 10826
+ 17 10302
+ 2601 25
= 10828 10829
spec 9891 64 9892
spec 10830 10776 10831
subst 10784 10786 10691 10827 10832
+ 10263 10768
+ 5 10834
+ 10286 10771
+ 17 10836
= 10837 25
= 10836 1
+ 10263 10767
+ 64 10840
+ 10286 10770
+ 2601 10842
= 10843 10302
= 10842 1
+ 10263 10445
+ 10262 10846
+ 10286 10447
+ 10285 10848
= 10849 10309
= 10848 1
+ 10263 10267
+ 10264 10852
+ 10286 10290
+ 10287 10854
= 10855 10316
spec 10340 10267 10341
refl 10853
law 10858
subst 10856 10852 10774 10857 10859
+ 10286 10316
+ 10287 10338
= 10861 10862
+ 9477 8
+ 9477 1
+ 5 10865
= 10864 10866
all 10867
spec 34 10263 1512
spec 10868 10264 10869
spec 10863 10267 10870
subst 10851 10853 10775 10860 10871
refl 10847
law 10873
subst 10850 10846 10775 10872 10874
+ 10286 10309
+ 10285 10338
= 10876 10877
spec 10868 10262 10869
spec 10878 10445 10879
subst 10845 10847 10776 10875 10880
refl 10841
law 10882
subst 10844 10840 10776 10881 10883
+ 10286 10302
+ 2601 10338
= 10885 10886
spec 10868 64 10869
spec 10887 10767 10888
subst 10839 10841 10777 10884 10889
refl 10835
law 10891
subst 10838 10834 10777 10890 10892
+ 10693 1
+ 17 10338
= 10894 10895
spec 9550 10263 9551
spec 10896 10768 10897
subst 10773 10835 10778 10893 10898
subst 10773 10778 10691 10833 10899
* 51 10326
* 10760 10326
+ 10901 10902
* 51 10693
* 10763 10693
+ 10904 10905
= 10906 1
+ 10326 10902
+ 10693 10905
= 10909 10894
= 10905 1
+ 10262 10267
+ 10646 10912
+ 10285 10290
+ 10648 10914
= 10915 1
+ 10264 10912
+ 64 10917
+ 10287 10914
+ 2601 10919
= 10920 10302
+ 10287 10309
+ 10285 10316
= 10922 10923
+ 10377 1
+ 5 10925
= 10380 10926
all 10927
spec 34 10264 1512
spec 10928 10262 10929
spec 10924 10267 10930
refl 10918
law 10932
subst 10921 10917 10767 10931 10933
spec 10651 10912 10652
subst 10916 10918 10768 10934 10935
* 1080 10326
+ 10656 10937
* 5 10693
* 939 10693
+ 10939 10940
= 10941 1
+ 10646 10937
+ 10648 10940
= 10944 10649
= 10940 1
* 1080 5
* 1080 10263
+ 10947 10948
* 939 17
* 939 10286
+ 10950 10951
= 10952 1
+ 10262 10948
+ 10285 10951
= 10955 10309
= 10951 1
* 112 10263
* 1 10958
* 127 10286
* 5 10960
= 10961 59
= 10960 1
* 406 112
* 4141 127
= 10965 3629
refl 10964
law 10967
subst 10966 406 10263 10665 10968
= 1 10965
* 4141 1
* 127 311
= 10971 10972
spec 4441 17 4442
spec 10973 112 10974
subst 10970 10964 10958 10975 10968
subst 10963 10964 10500 10969 10976
subst 10963 10500 10266 10511 10977
refl 10959
law 10979
subst 10962 10958 10266 10978 10980
spec 4422 10263 4424
subst 10957 10959 10267 10981 10982
refl 10954
law 10984
subst 10956 10948 10267 10983 10985
+ 1 10951
= 10952 10987
= 10950 1
* 1 148
* 5 146
= 10991 59
spec 4427 5 4428
refl 10990
law 10994
subst 10992 148 10261 10993 10995
spec 4422 5 4424
subst 10989 10990 10262 10996 10997
refl 10949
law 10999
subst 10988 10947 10262 10998 11000
subst 10953 10954 10912 10986 11001
* 939 25
+ 10950 4420
= 11003 11004
* 17 252
* 11006 8
* 11006 5
* 11006 1
+ 11008 11009
= 11007 11010
all 11011
spec 74 1080 1512
spec 11012 5 11013
spec 11005 10263 11014
subst 10946 10949 10912 11002 11015
refl 10943
law 11017
subst 10945 10937 10912 11016 11018
+ 1 10940
= 10941 11020
refl 10938
law 11022
subst 11021 10656 10646 10661 11023
subst 10942 10943 10913 11019 11024
* 10763 1
+ 59 4420
= 11026 11027
spec 79 1080 9722
spec 11028 10326 11029
subst 10911 10938 10913 11025 11030
subst 10911 10913 10768 10936 11031
refl 10908
law 11033
subst 10910 10902 10768 11032 11034
+ 1 10905
= 10906 11036
= 10904 1
* 51 10263
+ 218 11039
* 51 10286
+ 5222 11041
= 11042 1
+ 5 11039
+ 17 11041
= 11045 25
spec 56 10263 1512
refl 11044
law 11048
subst 11046 11039 10263 11047 11049
+ 1 11041
= 11042 11051
spec 56 5 1512
refl 11040
law 11054
subst 11052 218 5 11053 11055
subst 11043 11044 10326 11050 11056
* 51 25
+ 5222 55
= 11058 11059
* 51 8
+ 218 55
= 11061 11062
all 11063
spec 74 51 1512
spec 11064 5 11065
spec 11060 10263 11066
subst 11038 11040 10326 11057 11067
refl 10903
law 11069
subst 11037 10901 10326 11068 11070
subst 10907 10908 10769 11035 11071
* 10764 1
+ 55 11026
= 11073 11074
spec 9811 10760 9812
spec 11075 10326 11076
subst 10766 10903 10769 11072 11077
subst 10766 10769 10691 10900 11078
* 10761 502
* 10764 10257
= 11081 11073
refl 11080
law 11083
subst 11082 502 10326 10669 11084
* 1 10257
= 10258 11086
= 723 1
+ 10760 51
+ 10763 51
= 11090 1
+ 51 1080
+ 1 11092
+ 5 289
+ 51 8
= 11094 11095
spec 34 1 1512
spec 33 51 11097
spec 11096 1080 11098
+ 1080 51
+ 1 11100
+ 939 51
+ 5 11102
= 11103 8
+ 939 1
+ 1 939
= 11105 11106
spec 15 1080 1512
spec 11107 51 11108
refl 11101
law 11110
subst 11104 11100 11092 11109 11111
+ 10763 1
+ 5 11105
= 11113 11114
spec 22 1080 9592
spec 11115 51 11116
subst 11091 11101 11093 11112 11117
subst 11091 11093 10761 11099 11118
s 10760
= 1 11090
+ 10760 0
s 11122
+ 10763 0
s 11124
= 11125 193
add0 10760
law 11127
refl 11123
law 11129
subst 11126 11122 10760 11128 11130
addS 10760 0
law 11132
subst 11091 11123 11120 11131 11133
refl 11089
law 11135
subst 11121 11089 11120 11134 11136
= 723 193
= 625 1
* 4494 1
* 4550 5
= 11141 1
+ 55 311
+ 218 3778
= 11144 1
+ 1 311
+ 5 3778
= 11147 8
refl 11146
law 11149
subst 11148 311 1080 4429 11150
+ 1 3778
= 11144 11152
refl 11143
law 11154
subst 11153 55 1 10192 11155
subst 11145 11146 10760 11151 11156
* 4550 1
+ 55 1465
= 11158 11159
spec 9811 112 9812
spec 11160 1 11161
subst 11142 11143 10760 11157 11162
= 625 64
refl 361
law 11165
subst 11164 356 4494 10639 11166
subst 11139 11140 10760 11163 11167
refl 501
law 11169
subst 11138 361 10760 11168 11170
subst 11088 11120 11089 11137 11171
subst 11088 11089 10761 11119 11172
refl 503
law 11174
subst 11087 501 10761 11173 11175
subst 10759 11080 10762 11085 11176
subst 10759 10762 10691 11079 11177
refl 504
law 11179
subst 10758 503 10691 11178 11180
subst 10260 10692 10273 10757 11181
subst 10260 10273 508 10687 11182
gen 11183
gen 11184
gen 11185
gen 11186
mp 513 10256 11187
intro 11188
imp 480 8997
all 11190
imp 11191 89
all 11192
imp 11193 89
imp 204 11194
all 11195
spec 11195 1 1512
spec 92 1 1512
mp 92 11197 11198
intro 11199
imp 360 8997
all 11201
imp 11202 89
all 11203
imp 11204 89
imp 436 11205
imp 11195 11206
all 11207
= 7 0
imp 11209 89
all 11210
imp 11211 89
imp 11212 491
all 11213
imp 11214 89
all 11215
imp 11216 89
imp 97 11217
ind 11195
* 6 112
s 11220
* 11221 1
* 238 0
s 11223
= 11222 11224
imp 11225 89
all 11226
imp 11227 89
imp 11212 11228
all 11229
spec 11215 0 1512
spec 181 1 1512
imp 97 186
imp 236 11233
imp 108 5333
imp 1359 11235
all 11236
spec 125 193 1512
spec 11237 0 11238
spec 11234 1 11239
mp 11212 11240 1512
mp 97 11241 5776
mp 180 11232 11242
intro 11243
dne 11244
intro 11245
gen 11246
mp 11230 11231 11247
intro 11248
intro 11249
mp 11218 11219 11250
spec 8195 5 8196
mp 102 11252 8198
mp 436 11253 1512
mp 204 1512 11254
= 7 618
imp 11256 89
all 11257
imp 11258 89
* 7692 17
s 11260
= 9007 11261
imp 11262 89
all 11263
imp 11264 89
imp 11259 11265
all 11266
imp 11267 89
all 11268
imp 11269 89
* 441 5
= 11271 9219
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
= 113 112
imp 11278 89
all 11279
imp 11280 89
* 571 5
= 11282 9230
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 8988 11289
imp 9158 11290
imp 7690 11291
imp 1263 11292
imp 1581 7736
imp 302 11294
all 11295
* 742 5
s 9255
= 11297 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 436 11305
imp 1831 11306
imp 11296 11307
imp 1619 11308
all 11309
= 59 747
imp 11311 89
all 11312
imp 11313 89
imp 421 11314
imp 302 11315
all 11316
* 775 5
* 6959 1
s 11319
= 11318 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 436 11327
imp 432 11328
imp 11317 11329
imp 1735 11330
all 11331
all 11332
spec 457 112 1512
spec 11333 17 11334
spec 11310 17 11335
spec 11293 5 11336
mp 417 11337 1512
mp 428 11338 1512
spec 92 17 1512
mp 11281 11339 11340
mp 797 11341 1512
= 7 620
imp 11343 89
all 11344
imp 11345 89
* 9360 17
s 11347
= 9392 11348
imp 11349 89
all 11350
imp 11351 89
imp 11346 11352
all 11353
imp 11354 89
all 11355
imp 11356 89
= 7 846
imp 11358 89
all 11359
imp 11360 89
* 7945 1
* 7976 17
s 11363
= 11362 11364
imp 11365 89
all 11366
imp 11367 89
imp 11361 11368
all 11369
imp 11370 89
all 11371
imp 11372 89
* 127 11348
+ 11374 17
* 9360 11375
s 11376
= 9392 11377
imp 11378 89
all 11379
imp 11380 89
imp 11346 11381
all 11382
* 17 9219
+ 11384 1
spec 11371 11385 1512
* 775 1
= 11387 5
imp 11388 89
all 11389
imp 11390 89
s 9469
* 9056 11392
* 112 11392
+ 11394 5
* 7692 11395
s 11396
= 1 11377
* 9360 1
s 11399
* 127 11400
+ 11401 1
* 9360 11402
s 11403
* 9362 11400
= 11404 11405
* 7976 1
s 11407
* 5 11408
+ 11409 1
* 7976 11410
s 11411
* 7976 5
s 11413
* 11414 11408
= 11412 11415
all 11416
spec 468 7692 1512
spec 11417 112 11418
spec 11406 5 11419
refl 11397
law 11421
subst 11398 11397 11393 11420 11422
= 1 127
imp 11424 89
* 9362 11348
= 9392 11426
imp 11427 89
all 11428
imp 11429 89
* 7976 252
s 11431
= 11387 11432
imp 11433 89
all 11434
imp 11435 89
* 11432 5
= 11387 11437
imp 11438 89
all 11439
imp 11440 89
imp 11436 11441
= 9312 17
imp 11443 89
all 11444
imp 11445 89
= 9312 69
imp 11447 89
all 11448
imp 11449 89
imp 11446 11450
all 11451
* 193 569
s 11453
spec 322 11454 1512
spec 11452 9056 11455
spec 11442 11392 11456
= 7 252
imp 11458 89
all 11459
imp 11460 89
= 11362 11432
imp 11462 89
all 11463
imp 11464 89
imp 9389 11465
spec 11466 1 1512
spec 209 127 8940
spec 325 1 1512
spec 324 127 11469
mp 11346 11470 1512
mp 1333 11468 11471
mp 11425 11472 1512
mp 11461 11467 11473
mp 9396 11457 11474
mp 11430 1512 11475
intro 11476
* 7976 112
s 11478
* 11432 11479
= 11362 11480
imp 11481 89
all 11482
imp 11483 89
subst 3534 1 127 1512 3536
* 846 747
s 11486
* 11487 1
= 11488 5
imp 11489 89
all 11490
imp 11491 89
* 11392 9056
= 1 11426
* 9362 1
* 1 9362
= 11495 11496
spec 66 9056 1512
spec 11497 11392 11498
refl 11393
law 11500
subst 11494 11393 11493 11499 11501
* 6929 1
= 11503 11348
imp 11504 89
all 11505
imp 11506 89
= 11488 11479
imp 11508 89
all 11509
imp 11510 89
* 11479 5
= 11488 11512
imp 11513 89
all 11514
imp 11515 89
imp 11511 11516
* 1644 780
s 11518
* 11519 1
= 11520 17
imp 11521 89
all 11522
imp 11523 89
= 11520 69
imp 11525 89
all 11526
imp 11527 89
imp 11524 11528
all 11529
spec 322 6900 1512
spec 11530 11392 11531
spec 11517 9056 11532
* 6900 17
= 11534 11392
spec 11505 17 1512
mp 11535 11536 1512
intro 11537
mp 11507 11533 11538
subst 11492 11493 11393 11502 11539
subst 11484 127 1 11485 11540
mp 11430 1512 11541
intro 11542
mp 11425 11477 11543
intro 11544
dne 11545
subst 11391 11393 11397 11423 11546
intro 11547
gen 11548
mp 11383 11386 11549
intro 11550
mp 11373 1512 11551
intro 11552
gen 11553
mp 11274 1512 11554
intro 11555
dne 11556
mp 11357 1512 11557
intro 11558
gen 11559
mp 11277 11342 11560
intro 11561
dne 11562
mp 11270 1512 11563
intro 11564
gen 11565
mp 11193 11255 11566
intro 11567
dne 11568
intro 11569
intro 11570
gen 11571
mp 11208 11251 11572
mp 11196 11200 11573
intro 11574
intro 11575
gen 11576
gen 11577
mp 500 11189 11578
intro 11579
s 148
* 17 11581
+ 11582 5
* 112 11583
s 11584
= 11585 1
* 17 17
* 5 11587
* 1 11588
+ 1383 2601
+ 11589 11590
+ 51 11591
s 406
* 11593 11581
= 1 11594
= 11594 1
+ 51 2601
+ 51 1383
* 11597 11598
+ 51 10263
+ 51 10261
* 11600 11601
= 11602 1
+ 11589 2601
+ 11598 11604
* 5 10266
+ 11606 10263
+ 11601 11607
= 11608 1
+ 1383 11604
+ 51 11610
+ 10261 11607
+ 51 11612
= 11613 289
+ 11606 1
+ 10261 11615
+ 10261 1
+ 11606 11617
= 11616 11618
+ 6036 8
+ 6036 1
+ 5 11621
= 11620 11622
all 11623
spec 34 1383 1512
spec 11624 11589 11625
spec 11619 2601 11626
refl 11611
law 11628
subst 11614 11610 11591 11627 11629
+ 11601 1
+ 51 11617
= 11631 11632
+ 9807 1
= 11634 11095
all 11635
spec 23 51 1512
spec 11636 1383 11637
spec 11633 11604 11638
subst 11609 11611 11592 11630 11639
* 51 11598
* 2601 11598
+ 11641 11642
* 51 11601
* 10263 11601
+ 11644 11645
= 11646 1
+ 11598 11642
+ 11601 11645
= 11649 11631
= 11645 1
+ 2601 11589
+ 10263 1
+ 1 10263
= 11653 11654
spec 15 2601 1512
spec 11655 11589 11656
* 2601 1383
+ 10569 11658
* 10263 51
* 10263 10261
+ 11660 11661
= 11662 1
+ 2601 11658
+ 10263 11661
= 11665 11653
= 11661 1
* 1 11587
* 5 11668
* 5 10265
* 17 11670
= 11671 1
* 64 11587
spec 10578 11587 10579
* 59 11587
* 69 10265
* 1 10265
= 11676 11677
= 70 1383
spec 66 5 1512
spec 11679 1 11680
refl 11675
law 11682
subst 11678 59 64 11681 11683
= 1 11676
* 148 1
* 112 59
= 11686 11687
all 11688
spec 86 5 1512
spec 11689 1 11690
spec 84 11587 11691
subst 11685 11675 11669 11692 11683
subst 11672 11675 11673 11684 11693
subst 11672 11673 11589 11674 11694
* 17 1383
* 5 11696
* 112 10261
* 17 11698
= 11699 70
= 11698 1
* 1383 17
* 10261 1
* 5 311
= 11703 11704
spec 85 17 4423
spec 11705 17 11706
* 70 17
* 148 112
= 11709 1080
= 311 1080
spec 66 17 1512
spec 11711 1 11712
refl 11708
law 11714
subst 11710 70 1383 11713 11715
= 1 11709
spec 10508 1 10509
spec 11688 17 11718
subst 11717 11708 11696 11719 11715
subst 11701 11708 11702 11716 11720
subst 11701 11702 11668 11707 11721
refl 11697
law 11723
subst 11700 11696 11668 11722 11724
* 17 311
= 10596 11726
spec 11689 17 11690
spec 11727 1383 11728
subst 11667 11697 11669 11725 11729
subst 11667 11669 11589 11695 11730
refl 11664
law 11732
subst 11666 11658 11589 11731 11733
+ 1 11661
= 11662 11735
spec 53 2601 1512
refl 11659
law 11738
subst 11736 10569 2601 11737 11739
subst 11663 11664 11652 11734 11740
* 10263 289
+ 11660 10596
= 11742 11743
* 10286 8
* 10286 5
+ 11746 10505
= 11745 11747
all 11748
spec 74 2601 1512
spec 11749 51 11750
spec 11744 1383 11751
subst 11651 11659 11652 11741 11752
subst 11651 11652 11604 11657 11753
refl 11648
law 11755
subst 11650 11642 11604 11754 11756
+ 1 11645
= 11646 11758
= 11644 1
* 51 51
* 51 1383
+ 11761 11762
* 51 10261
+ 11761 11764
= 11765 1
+ 51 11762
+ 51 11764
= 11768 289
spec 56 1383 1512
refl 11767
law 11771
subst 11769 11762 1383 11770 11772
+ 1 11764
= 11765 11774
spec 56 51 1512
refl 11763
law 11777
subst 11775 11761 51 11776 11778
subst 11766 11767 11598 11773 11779
* 51 289
+ 11761 55
= 11781 11782
spec 11064 51 11065
spec 11783 1383 11784
subst 11760 11763 11598 11780 11785
refl 11643
law 11787
subst 11759 11641 11598 11786 11788
subst 11647 11648 11605 11757 11789
* 11600 1
+ 55 10596
= 11791 11792
spec 9811 2601 9812
spec 11793 11598 11794
subst 11603 11643 11605 11790 11795
subst 11603 11605 11592 11640 11796
* 11597 459
* 11600 11581
= 11799 11791
= 11581 1
+ 1383 51
+ 1 10261
= 11617 11803
spec 15 1383 1512
spec 11804 51 11805
s 1383
+ 10261 51
= 1 11808
= 11808 1
+ 1383 0
s 11811
+ 10261 0
s 11813
= 11814 193
add0 1383
law 11816
refl 11812
law 11818
subst 11815 11811 1383 11817 11819
addS 1383 0
law 11821
subst 11810 11812 11807 11820 11822
refl 11802
law 11824
subst 11809 11802 11807 11823 11825
= 11581 193
refl 459
law 11828
subst 11827 70 1383 11713 11829
subst 11801 11807 11802 11826 11830
subst 11801 11802 11598 11806 11831
refl 11798
law 11833
subst 11800 459 11598 11832 11834
* 1 11581
= 11594 11836
= 11593 1
+ 2601 51
spec 11655 51 11656
s 2601
+ 10263 51
= 1 11842
= 11842 1
+ 2601 0
s 11845
+ 10263 0
s 11847
= 11848 193
add0 2601
law 11850
refl 11846
law 11852
subst 11849 11845 2601 11851 11853
addS 2601 0
law 11855
subst 11844 11846 11841 11854 11856
refl 11839
law 11858
subst 11843 11839 11841 11857 11859
= 11593 193
spec 11711 5 11712
refl 464
law 11863
subst 11861 69 2601 11862 11864
subst 11838 11841 11839 11860 11865
subst 11838 11839 11597 11840 11866
refl 465
law 11868
subst 11837 464 11597 11867 11869
subst 11596 11798 11599 11835 11870
subst 11596 11599 11592 11797 11871
subst 11595 465 11592 11872 11869
+ 11591 51
+ 10261 10263
+ 11606 11875
+ 11876 51
= 11877 1
+ 51 11590
+ 11589 11879
+ 11606 289
+ 51 11615
= 11881 11882
* 17 10289
+ 11884 8
+ 11884 1
+ 5 11886
= 11885 11887
all 11888
spec 34 11589 1512
spec 11889 51 11890
spec 11883 11590 11891
+ 11590 51
+ 11589 11893
+ 11875 51
+ 11606 11895
= 11896 11615
= 11895 1
+ 1383 11597
+ 10261 289
= 11900 11632
spec 11624 51 11625
spec 11901 2601 11902
+ 1383 11839
+ 10261 11842
= 11905 11617
refl 11904
law 11907
subst 11906 11839 11597 11840 11908
+ 11875 1
+ 10261 11653
= 11910 11911
+ 6036 5
+ 11913 1
= 11914 11620
all 11915
spec 23 1383 1512
spec 11916 2601 11917
spec 11912 51 11918
subst 11898 11904 11899 11909 11919
subst 11898 11899 11879 11903 11920
refl 11894
law 11922
subst 11897 11893 11879 11921 11923
+ 11876 1
+ 11606 11910
= 11925 11926
+ 11884 5
+ 11928 1
= 11929 11885
all 11930
spec 23 11589 1512
spec 11931 11590 11932
spec 11927 51 11933
subst 11878 11894 11880 11924 11934
subst 11878 11880 11592 11892 11935
s 11591
= 1 11877
+ 11591 0
s 11939
+ 11876 0
s 11941
= 11942 193
add0 11591
law 11944
refl 11940
law 11946
subst 11943 11939 11591 11945 11947
addS 11591 0
law 11949
subst 11878 11940 11937 11948 11950
refl 11874
law 11952
subst 11938 11874 11937 11951 11953
= 11585 193
= 11584 1
* 1 2601
+ 11957 5
+ 1 11958
* 17 11959
* 5 10263
+ 11961 17
+ 5 11962
* 112 11963
= 11964 1
* 17 11958
+ 70 11966
* 112 11962
+ 148 11968
= 11969 1
+ 1383 11966
+ 10261 11968
= 11972 11617
= 11968 1
* 17 11957
+ 11975 69
* 112 11961
+ 11977 406
= 11978 1
+ 11589 69
+ 11606 406
= 11981 11615
refl 11980
law 11983
subst 11982 69 2601 11862 11984
+ 1 406
= 11978 11986
= 11977 1
* 17 2601
* 1 11989
* 5 10958
= 11991 59
= 10958 1
* 2601 17
spec 11727 17 11728
* 69 17
= 10964 1080
refl 11996
law 11998
subst 11997 69 2601 11862 11999
= 1 10964
* 406 1
* 112 70
= 12002 12003
spec 10508 5 10509
spec 12004 17 12005
subst 12001 11996 11989 12006 11999
subst 11993 11996 11994 12000 12007
subst 11993 11994 11588 11995 12008
refl 11990
law 12010
subst 11992 11989 11588 12009 12011
* 1383 2601
spec 11705 2601 11706
* 70 2601
* 148 10263
= 12016 10264
refl 12015
law 12018
subst 12017 70 1383 11713 12019
= 1 12016
spec 11688 2601 11718
subst 12021 12015 11975 12022 12019
subst 11988 12015 12013 12020 12023
subst 11988 12013 11990 12014 12024
subst 11988 11990 11589 12012 12025
refl 11976
law 12027
subst 11987 11975 11589 12026 12028
subst 11979 11980 11604 11985 12029
+ 11961 1
* 112 12031
+ 11977 311
= 12032 12033
spec 10478 11957 10479
spec 12034 5 12035
subst 11974 11976 11604 12030 12036
refl 11971
law 12038
subst 11973 11966 11604 12037 12039
+ 1 11968
= 11969 12041
refl 11967
law 12043
subst 12042 70 1383 11713 12044
subst 11970 11971 11610 12040 12045
spec 10478 1 10479
spec 9659 11958 12047
subst 11965 11967 11610 12046 12048
subst 11965 11610 11591 11627 12049
= 11584 311
= 11583 1
+ 11958 1
+ 11962 5
= 12054 1
+ 11957 13
+ 11961 8
+ 5 12031
= 12057 12058
* 17 10286
+ 12060 8
+ 12060 1
+ 5 12062
= 12061 12063
all 12064
spec 34 11957 1512
spec 12065 1 12066
spec 12059 5 12067
+ 11957 8
+ 11961 18
= 12070 12031
refl 12069
law 12072
subst 12071 8 13 9849 12073
+ 11962 1
+ 11961 25
= 12075 12076
+ 12060 5
+ 12078 1
= 12079 12061
all 12080
spec 23 11957 1512
spec 12081 5 12082
spec 12077 1 12083
subst 12055 12069 12056 12074 12084
subst 12055 12056 11959 12068 12085
= 11583 13
= 11582 1
* 5 11598
* 17 11601
= 12090 1
+ 5 11957
spec 8966 11957 8967
* 5 1383
+ 9643 12094
* 17 10261
+ 9646 12096
= 12097 1
+ 5 12094
+ 17 12096
= 12100 25
= 12096 1
* 64 17
spec 10578 17 10579
* 59 17
* 69 112
= 12106 1080
refl 12105
law 12108
subst 12107 59 64 11681 12109
= 1 12106
spec 84 17 11691
subst 12111 12105 12094 12112 12109
subst 12102 12105 12103 12110 12113
subst 12102 12103 11957 12104 12114
refl 12099
law 12116
subst 12101 12094 11957 12115 12117
+ 1 12096
= 12097 12119
refl 12095
law 12121
subst 12120 9643 5 4234 12122
subst 12098 12099 12092 12118 12123
spec 9675 1383 9676
subst 12091 12095 12092 12124 12125
subst 12091 12092 11958 12093 12126
= 11582 70
refl 460
law 12129
subst 12128 459 11598 11832 12130
subst 12088 12089 11958 12127 12131
refl 461
law 12133
subst 12087 460 11958 12132 12134
subst 12052 12053 11959 12086 12135
refl 462
law 12137
subst 12051 461 11959 12136 12138
subst 11956 11960 11591 12050 12139
refl 463
law 12141
subst 11955 462 11591 12140 12142
subst 11586 11937 11874 11954 12143
subst 11586 11874 11592 11936 12144
subst 11586 11592 465 11873 12145
gen 12146
gen 12147
gen 12148
mp 469 11580 12149
intro 12150
* 6278 5
* 6900 1
s 12153
= 12152 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
= 58 252
imp 12162 89
all 12163
spec 7689 193 1512
spec 293 1 1512
mp 293 12165 12166
= 113 127
imp 12168 89
all 12169
imp 12170 89
imp 692 186
imp 7541 12172
spec 11237 17 11238
spec 12173 112 12174
+ 193 5
= 12176 17
spec 478 5 1512
+ 6 17
= 12179 1
+ 51 13
+ 168 5
= 1 12182
= 12182 1
+ 4492 5
= 12185 1
+ 51 18
= 12187 289
refl 11095
law 12189
subst 12188 8 13 9849 12190
+ 4492 1
+ 51 25
= 12192 12193
spec 11636 5 11637
spec 12194 1 12195
subst 12186 11095 12181 12191 12196
= 12182 13
= 168 1
+ 5 51
spec 8966 51 8967
= 1 4520
= 4520 1
+ 5 0
s 12204
= 4528 193
add0 5
law 12207
refl 12205
law 12209
subst 12206 12204 5 12208 12210
addS 5 0
law 12212
subst 12203 12205 6 12211 12213
refl 12200
law 12215
subst 12202 12200 6 12214 12216
subst 12199 12200 9807 12201 12217
refl 7
law 12219
subst 12198 6 9807 12218 12220
subst 12184 11634 12181 12197 12221
subst 12183 7 12181 12222 12220
+ 289 5
spec 11636 1 11637
spec 11635 5 12225
= 12179 42
= 6 1
+ 1 51
spec 15 1 1512
spec 14 51 12230
= 1 12200
= 12200 1
+ 1 0
s 12234
= 12205 193
add0 1
law 12237
refl 12235
law 12239
subst 12236 12234 1 12238 12240
addS 1 0
law 12242
subst 12233 12235 193 12241 12243
refl 12229
law 12245
subst 12232 12229 193 12244 12246
subst 12228 12229 289 12231 12247
refl 12176
law 12249
subst 12227 193 289 12248 12250
subst 12180 12224 12181 12226 12251
subst 12180 12181 7 12223 12252
subst 12180 7 17 1512 12253
mp 12177 12178 12254
intro 12255
mp 480 12175 12256
mp 12171 12257 1512
mp 8988 12167 12258
* 7831 5
s 11503
= 12260 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
* 6278 1
* 6277 6277
* 6277 12270
s 12271
= 12269 12272
imp 12273 89
all 12274
= 289 6277
imp 12276 89
all 12277
imp 12278 89
spec 404 437 1512
= 289 625
imp 12281 89
all 12282
imp 12283 89
imp 302 12284
imp 9166 12285
spec 309 168 1512
spec 12286 252 12287
mp 9162 12288 9197
mp 1619 12289 1512
mp 12279 12280 12290
* 620 747
s 12292
* 12293 5
s 11488
= 12294 12295
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
* 618 17
* 618 7830
* 12303 12304
+ 12305 5
* 7831 12306
= 12307 12261
imp 12308 89
all 12309
imp 12310 89
* 356 6277
* 3818 12312
+ 12313 1
spec 12300 12314 1512
* 6278 12314
* 6900 12313
s 12317
= 12316 12318
spec 12309 12313 1512
= 12307 1
* 6278 12313
+ 12322 12269
* 7831 12305
+ 12324 12260
= 12325 1
+ 12322 12272
* 7830 7830
* 7830 12328
s 12329
+ 12324 12330
= 12331 1
* 570 12313
s 12333
+ 12322 12334
* 6838 12305
s 12336
+ 12324 12337
= 12338 1
+ 6278 570
* 12340 12313
s 12341
+ 7831 6838
* 12343 12305
s 12344
* 1 12305
s 12346
= 12345 12347
= 1 6929
= 6929 1
+ 356 168
* 12351 569
s 12352
+ 618 356
* 12354 576
s 12355
= 12356 1
+ 6277 570
s 12358
= 1 12343
+ 7831 1
+ 7830 1
s 12362
= 12361 12363
spec 11 6277 1512
spec 12364 570 12365
refl 12340
law 12367
subst 12360 12340 12359 12366 12368
= 12356 193
* 12354 1
+ 628 361
= 12371 12372
+ 620 5
* 12374 1
+ 8424 59
= 12375 12376
all 12377
spec 80 356 1512
spec 12378 168 12379
spec 12373 569 12380
refl 12353
law 12382
subst 12370 12352 12358 12381 12383
subst 12357 12359 12340 12369 12384
s 4316
= 6929 12386
+ 356 17
s 12388
= 1 12354
addS 356 17
law 12391
refl 12351
law 12393
subst 12390 12351 12389 12392 12394
= 620 193
+ 618 112
= 1 12397
refl 12388
law 12399
subst 12398 12388 127 1512 12400
refl 618
law 12402
subst 12396 127 12388 12401 12403
subst 9818 12389 12351 12395 12404
refl 6900
law 12406
subst 12387 618 12351 12405 12407
subst 12350 12353 12340 12385 12408
subst 12349 6900 12340 12409 12407
refl 12342
law 12411
subst 12348 12340 6900 12410 12412
+ 12322 12333
s 12414
+ 12324 12336
s 12416
= 12417 193
= 1 12344
* 12343 1
* 7831 1
* 6838 1
+ 12421 12422
= 12420 12423
+ 12293 5
* 12425 1
* 12293 1
+ 12427 59
= 12426 12428
all 12429
spec 80 6278 1512
spec 12430 570 12431
spec 12424 12313 12432
refl 12341
law 12434
subst 12419 12341 12414 12433 12435
refl 12415
law 12437
subst 12418 12414 12341 12436 12438
addS 12322 12333
law 12440
subst 12339 12415 12342 12439 12441
subst 12339 12342 12318 12413 12442
+ 12324 193
= 12331 12444
= 1 12336
= 12336 1
* 168 3818
* 569 12312
* 12448 12449
* 576 12304
* 1 12451
= 12452 12329
* 356 12303
= 1 12454
= 12454 1
* 168 5
* 356 12457
* 356 17
* 618 12459
= 12460 628
refl 12458
law 12462
subst 12461 12457 569 1512 12463
+ 11961 10261
+ 2601 12465
+ 5 12466
= 1 12460
= 12460 1
+ 5 2601
* 4494 12470
* 4550 10268
= 12472 1
+ 12470 12465
+ 10268 1
+ 17 11653
= 12475 12476
spec 9550 2601 9551
spec 12477 12465 12478
* 51 12470
* 112 12470
+ 12480 12481
* 51 10268
* 127 10268
+ 12483 12484
= 12485 1
+ 12470 12481
+ 10268 12484
= 12488 12475
= 12484 1
+ 10261 11961
+ 1 6036
= 11621 12492
spec 15 10261 1512
spec 12493 11961 12494
* 112 2601
+ 148 12496
* 127 10263
+ 146 12498
= 12499 1
+ 10261 12496
+ 6036 12498
= 12502 11621
= 12498 1
* 5 406
* 17 4141
= 12506 70
refl 12505
law 12508
subst 12507 406 10263 10665 12509
* 10261 17
* 6036 1
* 17 1465
= 12512 12513
spec 11689 112 11690
spec 12514 17 12515
* 148 17
* 146 112
= 12518 1080
refl 12517
law 12520
subst 12519 148 10261 10993 12521
= 1 12518
* 146 1
* 127 70
= 12524 12525
spec 4441 5 4442
spec 12526 17 12527
subst 12523 12517 12496 12528 12521
subst 12504 12517 12511 12522 12529
subst 12504 12511 12505 12516 12530
subst 12504 12505 11961 12510 12531
refl 12501
law 12533
subst 12503 12496 11961 12532 12534
+ 1 12498
= 12499 12536
refl 12497
law 12538
subst 12537 148 10261 10993 12539
subst 12500 12501 12491 12535 12540
* 127 25
+ 146 1465
= 12542 12543
* 252 8
+ 4437 1392
= 12545 12546
all 12547
spec 74 112 1512
spec 12548 5 12549
spec 12544 2601 12550
subst 12490 12497 12491 12541 12551
subst 12490 12491 12465 12495 12552
refl 12487
law 12554
subst 12489 12481 12465 12553 12555
+ 1 12484
= 12485 12557
= 12483 1
* 51 2601
+ 218 12560
+ 5222 11039
= 12562 1
+ 5 12560
+ 17 11039
= 12565 25
spec 56 2601 1512
refl 12564
law 12568
subst 12566 12560 2601 12567 12569
+ 1 11039
= 12562 12571
refl 12561
law 12573
subst 12572 218 5 11053 12574
subst 12563 12564 12470 12570 12575
spec 11060 2601 11066
subst 12559 12561 12470 12576 12577
refl 12482
law 12579
subst 12558 12480 12470 12578 12580
subst 12486 12487 12474 12556 12581
spec 11160 12470 11161
subst 12473 12482 12474 12582 12583
subst 12473 12474 12467 12479 12584
* 4494 12457
* 4550 12459
= 12587 11158
= 12459 1
* 4492 5
* 4494 17
= 12591 1
+ 218 69
+ 5222 406
= 12594 1
+ 5 69
+ 17 406
= 12597 25
refl 12596
law 12599
subst 12598 69 2601 11862 12600
= 12594 11986
refl 12593
law 12603
subst 12602 218 5 11053 12604
subst 12595 12596 12470 12601 12605
= 11140 11143
spec 9811 17 9812
spec 12607 5 12608
subst 12592 12593 12470 12606 12609
= 12459 1383
refl 12457
law 12612
subst 12611 168 4492 4540 12613
subst 12589 12590 12470 12610 12614
refl 12586
law 12616
subst 12588 12457 12470 12615 12617
* 1 12459
= 12460 12619
subst 12620 356 4494 10639 12463
subst 12469 12586 12471 12618 12621
subst 12469 12471 12467 12585 12622
subst 12468 12458 12467 12623 12463
+ 5 10261
* 4492 12625
+ 17 6036
* 4494 12627
= 12628 1
+ 2601 11961
+ 12625 12630
+ 10263 12060
+ 12627 12632
= 12633 1
+ 10261 12630
+ 5 12635
+ 6036 12632
+ 17 12637
= 12638 25
= 12637 1
+ 2601 12491
+ 6036 12060
+ 10263 12642
= 12643 11653
refl 12641
law 12645
subst 12644 12491 12465 12495 12646
+ 6036 11653
+ 10263 11621
= 12648 12649
+ 854 8
+ 854 1
+ 5 12652
= 12651 12653
all 12654
spec 34 10261 1512
spec 12655 2601 12656
spec 12650 11961 12657
subst 12640 12641 12466 12647 12658
refl 12636
law 12660
subst 12639 12635 12466 12659 12661
+ 12627 1
+ 17 11621
= 12663 12664
spec 9550 10261 9551
spec 12665 12630 12666
subst 12634 12636 12467 12662 12667
* 51 12625
* 17 12625
+ 12669 12670
* 51 12627
* 112 12627
+ 12672 12673
= 12674 1
+ 12625 12670
+ 12627 12673
= 12677 12663
= 12673 1
+ 69 12096
* 112 6036
+ 406 12681
= 12682 1
+ 2601 12096
+ 10263 12681
= 12685 11653
= 12681 1
* 2601 112
spec 11727 112 11728
* 406 127
= 12690 3629
refl 12106
law 12692
subst 12691 69 2601 11862 12693
= 1 12690
spec 12004 112 12005
subst 12695 12106 12096 12696 12693
subst 12687 12106 12688 12694 12697
subst 12687 12688 11961 12689 12698
refl 12684
law 12700
subst 12686 12096 11961 12699 12701
+ 1 12681
= 12682 12703
refl 12680
law 12705
subst 12704 69 2601 11862 12706
subst 12683 12684 12630 12702 12707
* 112 25
+ 406 311
= 12709 12710
spec 10478 5 10479
spec 12711 10261 12712
subst 12679 12680 12630 12708 12713
refl 12676
law 12715
subst 12678 12670 12630 12714 12716
+ 1 12673
= 12674 12718
= 12672 1
+ 218 11764
* 51 6036
+ 5222 12722
= 12723 1
+ 5 11764
+ 17 12722
= 12726 25
spec 56 10261 1512
refl 12725
law 12729
subst 12727 11764 10261 12728 12730
+ 1 12722
= 12723 12732
refl 12721
law 12734
subst 12733 218 5 11053 12735
subst 12724 12725 12625 12731 12736
spec 11060 10261 11066
subst 12720 12721 12625 12737 12738
refl 12671
law 12740
subst 12719 12669 12625 12739 12741
subst 12675 12676 12631 12717 12742
spec 12607 12625 12608
subst 12629 12671 12631 12743 12744
subst 12629 12631 12467 12668 12745
* 4492 3818
* 4494 12303
= 12748 11140
= 12303 1
* 4494 5
* 4550 17
= 12752 1
+ 218 148
+ 5222 146
= 12755 1
+ 5 148
+ 17 146
= 12758 25
refl 12757
law 12760
subst 12759 148 10261 10993 12761
+ 1 146
= 12755 12763
refl 12754
law 12765
subst 12764 218 5 11053 12766
subst 12756 12757 12625 12762 12767
spec 11160 5 11161
subst 12753 12754 12625 12768 12769
= 12303 1383
refl 3818
law 12772
subst 12771 356 4494 10639 12773
subst 12750 12751 12625 12770 12774
refl 12747
law 12776
subst 12749 3818 12625 12775 12777
* 1 12303
= 12454 12779
refl 12448
law 12781
subst 12780 168 4492 4540 12782
subst 12456 12747 12626 12778 12783
subst 12456 12626 12467 12746 12784
subst 12456 12467 12458 12624 12785
subst 12456 12458 6277 12464 12786
subst 12455 12448 6277 12787 12782
* 7830 1
= 12789 12329
= 1 12451
= 12451 1
* 569 356
* 12793 6277
* 576 618
* 12795 7830
* 1 7830
= 12796 12797
= 2089 4316
spec 66 569 1512
spec 12799 356 12800
refl 12794
law 12802
subst 12798 12793 6277 12801 12803
= 1 12796
* 12795 1
* 576 628
= 12806 12807
* 747 5
* 12809 1
* 747 59
= 12810 12811
all 12812
spec 86 569 1512
spec 12813 356 12814
spec 12808 6277 12815
subst 12805 12794 12449 12816 12803
subst 12792 12794 12270 12804 12817
refl 12449
law 12819
subst 12791 12449 12270 12818 12820
refl 12271
law 12822
subst 12790 12270 12449 12821 12823
subst 12453 6277 12448 12788 12824
* 12303 1
* 6838 12826
* 12454 2089
= 12827 12828
* 6884 59
* 625 2152
= 12830 12831
all 12832
* 5136 59
* 1053 70
= 12834 12835
all 12836
all 12837
spec 412 168 1512
spec 12838 569 12839
spec 12833 3818 12840
spec 12829 12312 12841
subst 12447 12450 12271 12825 12842
refl 12333
law 12844
subst 12446 12333 12271 12843 12845
refl 12327
law 12847
subst 12445 12271 12333 12846 12848
subst 12332 12335 12318 12443 12849
+ 12324 1
= 12325 12851
refl 12323
law 12853
subst 12852 12269 12272 1512 12854
subst 12326 12327 12318 12850 12855
+ 12305 1
* 7831 12857
+ 12324 12421
= 12858 12859
* 12293 8
+ 12294 12427
= 12861 12862
all 12863
spec 74 6278 1512
spec 12864 12313 12865
spec 12860 1 12866
subst 12321 12323 12318 12856 12867
mp 12319 12320 12868
intro 12869
mp 12311 12315 12870
intro 12871
mp 12302 1512 12872
intro 12873
gen 12874
mp 12275 12291 12875
intro 12876
dne 12877
mp 12268 1512 12878
intro 12879
gen 12880
mp 12164 12259 12881
intro 12882
dne 12883
mp 12161 1512 12884
intro 12885
gen 12886
mp 435 1512 12887
intro 12888
dne 12889
intro 12890
intro 12891
intro 12892
intro 12893
gen 12894
gen 12895
gen 12896
gen 12897
mp 458 12151 12898
intro 12899
* 4141 69
= 12901 1
* 112 83
* 112 69
* 127 12904
= 12905 1
* 112 10577
* 146 148
= 1 12908
spec 12526 70 12527
refl 408
law 12911
subst 12909 408 12907 12910 12912
= 12905 1465
= 12904 1
* 17 148
= 1 12916
= 12916 1
= 12916 70
refl 10577
law 12920
subst 12919 70 1383 11713 12921
subst 12918 12094 11957 12115 12922
subst 12917 10577 11957 12923 12921
* 17 64
= 12496 1
* 1 69
= 12505 59
refl 12927
law 12929
subst 12928 69 2601 11862 12930
* 1383 5
spec 11705 5 11706
* 70 5
= 12517 1383
refl 12934
law 12936
subst 12935 70 1383 11713 12937
= 1 12517
spec 11688 5 11718
subst 12939 12934 12925 12940 12937
subst 12926 12934 12932 12938 12941
subst 12926 12932 12927 12933 12942
subst 12926 12927 11957 12931 12943
= 12904 311
refl 83
law 12946
subst 12945 59 64 11681 12947
subst 12915 12925 11957 12944 12948
subst 12915 11957 10577 12924 12949
refl 12903
law 12951
subst 12914 83 10577 12950 12952
subst 12906 12907 408 12913 12953
spec 10973 59 10974
subst 12902 12903 408 12954 12955
gen 12956
gen 12957
gen 12958
gen 12959
mp 413 12900 12960
intro 12961
spec 395 1 1512
mp 302 12963 1512
* 168 1
* 17 11587
s 12966
= 12965 12967
imp 12968 89
all 12969
imp 12970 89
s 59
* 6 12972
= 12973 399
spec 12969 12972 1512
s 64
* 193 12976
* 1 1
* 1 12978
s 12979
= 12977 12980
subst 3665 5 193 1512 3673
* 6 5
s 12983
* 6519 12984
= 12985 1
+ 12978 12979
+ 12978 12987
+ 12978 12988
+ 1 12989
+ 1 12990
+ 1 12991
+ 51 12992
+ 51 12993
* 193 193
* 193 12995
s 12996
* 6 6
* 6 12998
s 12999
= 1 13000
= 13000 1
+ 12993 51
+ 397 398
+ 397 13004
+ 397 13005
+ 5 13006
+ 5 13007
+ 5 13008
+ 51 13009
+ 13010 51
= 13011 1
+ 12992 51
+ 51 13013
+ 13009 51
+ 51 13015
= 13016 289
= 13015 1
+ 51 12991
+ 1 13019
spec 11096 12991 11098
+ 12991 51
+ 1 13022
+ 13008 51
+ 5 13024
= 13025 8
= 13024 1
+ 51 12990
+ 1 13028
spec 11096 12990 11098
+ 12990 51
+ 1 13031
+ 13007 51
+ 5 13033
= 13034 8
= 13033 1
+ 51 12989
+ 1 13037
spec 11096 12989 11098
+ 12989 51
+ 1 13040
+ 13006 51
+ 5 13042
= 13043 8
= 13042 1
+ 51 12988
+ 12978 13046
+ 397 289
+ 397 1
+ 51 13049
= 13048 13050
+ 11587 8
+ 11587 1
+ 5 13053
= 13052 13054
all 13055
spec 34 12978 1512
spec 13056 51 13057
spec 13051 12988 13058
+ 12988 51
+ 12978 13060
+ 13005 51
+ 397 13062
= 13063 13049
= 13062 1
+ 51 12987
+ 12978 13066
spec 13051 12987 13058
+ 12987 51
+ 12978 13069
+ 13004 51
+ 397 13071
= 13072 13049
= 13071 1
+ 51 12979
+ 12978 13075
spec 13051 12979 13058
+ 12979 51
+ 12978 13078
+ 398 51
+ 397 13080
= 13081 13049
+ 398 1
+ 1 398
= 13083 13084
spec 15 12979 1512
spec 13085 51 13086
refl 13079
law 13088
subst 13082 13078 13075 13087 13089
+ 13004 1
+ 397 13083
= 13091 13092
+ 11587 5
+ 13094 1
= 13095 13052
all 13096
spec 23 12978 1512
spec 13097 12979 13098
spec 13093 51 13099
subst 13074 13079 13076 13090 13100
subst 13074 13076 13066 13077 13101
refl 13070
law 13103
subst 13073 13069 13066 13102 13104
+ 13005 1
+ 397 13091
= 13106 13107
spec 13097 12987 13098
spec 13108 51 13109
subst 13065 13070 13067 13105 13110
subst 13065 13067 13046 13068 13111
refl 13061
law 13113
subst 13064 13060 13046 13112 13114
+ 13006 1
+ 397 13106
= 13116 13117
spec 13097 12988 13098
spec 13118 51 13119
subst 13045 13061 13047 13115 13120
subst 13045 13047 13037 13059 13121
refl 13041
law 13123
subst 13044 13040 13037 13122 13124
+ 13007 1
+ 5 13116
= 13126 13127
spec 22 12989 9592
spec 13128 51 13129
subst 13036 13041 13038 13125 13130
subst 13036 13038 13028 13039 13131
refl 13032
law 13133
subst 13035 13031 13028 13132 13134
+ 13008 1
+ 5 13126
= 13136 13137
spec 22 12990 9592
spec 13138 51 13139
subst 13027 13032 13029 13135 13140
subst 13027 13029 13019 13030 13141
refl 13023
law 13143
subst 13026 13022 13019 13142 13144
+ 13009 1
+ 5 13136
= 13146 13147
spec 22 12991 9592
spec 13148 51 13149
subst 13018 13023 13020 13145 13150
subst 13018 13020 12993 13021 13151
refl 13014
law 13153
subst 13017 13013 12993 13152 13154
+ 13010 1
+ 51 13146
= 13156 13157
spec 11636 12992 11637
spec 13158 51 13159
subst 13012 13014 12994 13155 13160
s 12993
= 1 13011
+ 12993 0
s 13164
+ 13010 0
s 13166
= 13167 193
add0 12993
law 13169
refl 13165
law 13171
subst 13168 13164 12993 13170 13172
addS 12993 0
law 13174
subst 13012 13165 13162 13173 13175
refl 13003
law 13177
subst 13163 13003 13162 13176 13178
= 13000 193
= 12999 1
+ 1 12978
+ 1 13182
+ 51 13183
* 289 13184
+ 5 397
+ 5 13186
+ 51 13187
* 9807 13188
= 13189 1
+ 1 12988
+ 13184 13191
+ 5 13005
+ 13188 13193
= 13194 1
+ 13183 13191
+ 51 13196
+ 13187 13193
+ 51 13198
= 13199 289
= 13198 1
+ 13182 13191
+ 1 13202
+ 13186 13193
+ 5 13204
= 13205 8
= 13204 1
+ 12978 13191
+ 1 13208
+ 397 13193
+ 5 13210
= 13211 8
+ 397 8
+ 5 13049
= 13213 13214
spec 13056 1 13057
spec 13215 12988 13216
refl 13209
law 13218
subst 13212 13208 12990 13217 13219
+ 13186 1
= 13221 13214
spec 22 12978 9592
spec 13222 13191 13223
subst 13207 13209 12991 13220 13224
refl 13203
law 13226
subst 13206 13202 12991 13225 13227
+ 13187 1
+ 5 13221
= 13229 13230
spec 22 13182 9592
spec 13231 13191 13232
subst 13201 13203 12992 13228 13233
refl 13197
law 13235
subst 13200 13196 12992 13234 13236
+ 13188 1
+ 51 13229
= 13238 13239
spec 11636 13183 11637
spec 13240 13191 13241
subst 13195 13197 12993 13237 13242
* 51 13184
* 1 13184
+ 13244 13245
* 51 13188
* 5 13188
+ 13247 13248
= 13249 1
+ 13184 13245
+ 13188 13248
= 13252 13238
= 13248 1
* 1 13183
+ 52 13255
* 5 13187
+ 9643 13257
= 13258 1
+ 1 13255
+ 5 13257
= 13261 8
= 13257 1
* 1 13182
+ 12978 13264
* 5 13186
+ 397 13266
= 13267 13049
* 5 8
+ 397 59
= 13269 13270
spec 73 1 9696
spec 13271 12978 13272
refl 13265
law 13274
subst 13268 13264 12987 13273 13275
spec 13271 13182 13272
subst 13263 13265 12988 13276 13277
refl 13260
law 13279
subst 13262 13255 12988 13278 13280
+ 1 13257
= 13258 13282
refl 13256
law 13284
subst 13283 52 1 9704 13285
subst 13259 13260 13191 13281 13286
spec 9711 13183 9712
subst 13254 13256 13191 13287 13288
refl 13251
law 13290
subst 13253 13245 13191 13289 13291
+ 1 13248
= 13249 13293
= 13247 1
* 51 13183
+ 11761 13296
* 51 13187
+ 11761 13298
= 13299 1
+ 51 13296
+ 51 13298
= 13302 289
= 13298 1
* 51 13182
+ 55 13305
* 51 13186
+ 218 13307
= 13308 1
+ 1 13305
+ 5 13307
= 13311 8
= 13307 1
* 51 12978
+ 55 13314
* 51 397
+ 218 13316
= 13317 1
+ 1 13314
+ 5 13316
= 13320 8
spec 56 12978 1512
refl 13319
law 13323
subst 13321 13314 12978 13322 13324
+ 1 13316
= 13317 13326
refl 13315
law 13328
subst 13327 55 1 10192 13329
subst 13318 13319 13182 13325 13330
spec 11064 1 11065
spec 11063 12978 13332
subst 13313 13315 13182 13331 13333
refl 13310
law 13335
subst 13312 13305 13182 13334 13336
+ 1 13307
= 13308 13338
refl 13306
law 13340
subst 13339 55 1 10192 13341
subst 13309 13310 13183 13337 13342
spec 11063 13182 13332
subst 13304 13306 13183 13343 13344
refl 13301
law 13346
subst 13303 13296 13183 13345 13347
+ 1 13298
= 13299 13349
refl 13297
law 13351
subst 13350 11761 51 11776 13352
subst 13300 13301 13184 13348 13353
spec 11783 13183 11784
subst 13295 13297 13184 13354 13355
refl 13246
law 13357
subst 13294 13244 13184 13356 13358
subst 13250 13251 13192 13292 13359
spec 9811 1 9812
spec 9810 13184 13361
subst 13190 13246 13192 13360 13362
subst 13190 13192 12993 13243 13363
* 289 12995
* 9807 12998
= 13366 9808
= 12998 1
* 289 289
* 9807 9807
= 13370 1
+ 289 13182
spec 11635 13182 12225
* 1 289
+ 11781 13374
* 51 9807
* 5 9807
+ 13376 13377
= 13378 1
+ 289 13374
+ 9807 13377
= 13381 11634
= 13377 1
+ 52 12978
+ 9643 397
+ 1 397
= 13385 13386
refl 13384
law 13388
subst 13387 52 1 9704 13389
spec 9711 1 9712
subst 13383 13384 13182 13390 13391
refl 13380
law 13393
subst 13382 13374 13182 13392 13394
+ 1 13377
= 13378 13396
= 13376 1
+ 11761 218
= 13399 1
+ 51 55
+ 51 218
= 13402 289
refl 13401
law 13404
subst 13403 55 1 10192 13405
+ 1 218
= 13399 13407
refl 11782
law 13409
subst 13408 11761 51 11776 13410
subst 13400 13401 289 13406 13411
spec 11783 1 11784
subst 13398 11782 289 13412 13413
refl 13375
law 13415
subst 13397 11781 289 13414 13416
subst 13379 13380 13372 13395 13417
spec 9810 289 13361
subst 13371 13375 13372 13418 13419
subst 13371 13372 13184 13373 13420
* 289 193
* 9807 6
= 13423 9808
refl 13422
law 13425
subst 13424 193 289 12248 13426
* 1 6
= 12998 13428
refl 12995
law 13430
subst 13429 193 289 12248 13431
subst 13368 13422 13369 13427 13432
subst 13368 13369 13184 13421 13433
refl 13365
law 13435
subst 13367 12995 13184 13434 13436
* 1 12998
= 12999 13438
refl 12996
law 13440
subst 13439 193 289 12248 13441
subst 13181 13365 13185 13437 13442
subst 13181 13185 12993 13364 13443
refl 12997
law 13445
subst 13180 12996 12993 13444 13446
subst 13002 13162 13003 13179 13447
subst 13002 13003 12994 13161 13448
subst 13001 12997 12994 13449 13446
+ 51 289
+ 51 13182
* 13451 13452
+ 51 9807
+ 51 13186
* 13454 13455
= 13456 1
+ 1 13191
+ 51 13458
+ 13452 13459
+ 5 13193
+ 51 13461
+ 13455 13462
= 13463 1
+ 13182 13459
+ 51 13465
+ 13186 13462
+ 51 13467
= 13468 289
= 13467 1
+ 12978 13459
+ 1 13471
+ 397 13462
+ 5 13473
= 13474 8
= 13473 1
+ 12978 13458
+ 51 13477
+ 397 13461
+ 51 13479
= 13480 289
= 13479 1
spec 13215 13191 13216
subst 13482 13209 12991 13220 13483
refl 13478
law 13485
subst 13481 13477 12991 13484 13486
spec 13051 13458 13058
subst 13476 13478 13019 13487 13488
refl 13472
law 13490
subst 13475 13471 13019 13489 13491
spec 13222 13459 13223
subst 13470 13472 13020 13492 13493
subst 13470 13020 12993 13021 13494
refl 13466
law 13496
subst 13469 13465 12993 13495 13497
+ 13455 1
+ 51 13221
= 13499 13500
spec 11636 13182 11637
spec 13501 13459 13502
subst 13464 13466 12994 13498 13503
* 51 13452
* 289 13452
+ 13505 13506
* 51 13455
* 9807 13455
+ 13508 13509
= 13510 1
+ 13452 13506
+ 13455 13509
= 13513 13499
= 13509 1
+ 1 12987
+ 13452 13516
+ 5 13004
+ 13455 13518
= 13519 1
+ 13182 13516
+ 51 13521
+ 13186 13518
+ 51 13523
= 13524 289
= 13523 1
+ 12978 13516
+ 1 13527
+ 397 13518
+ 5 13529
= 13530 8
spec 13215 12987 13216
refl 13528
law 13533
subst 13531 13527 13191 13532 13534
spec 13222 13516 13223
subst 13526 13528 13458 13535 13536
refl 13522
law 13538
subst 13525 13521 13458 13537 13539
spec 13501 13516 13502
subst 13520 13522 13459 13540 13541
* 1 13452
+ 13505 13543
* 5 13455
+ 13508 13545
= 13546 1
+ 13452 13543
+ 13455 13545
= 13549 13499
= 13545 1
+ 52 13264
+ 9643 13266
= 13553 1
+ 1 13264
+ 5 13266
= 13556 8
refl 13555
law 13558
subst 13557 13264 12987 13273 13559
+ 1 13266
= 13553 13561
refl 13552
law 13563
subst 13562 52 1 9704 13564
subst 13554 13555 13516 13560 13565
spec 9711 13182 9712
subst 13551 13552 13516 13566 13567
refl 13548
law 13569
subst 13550 13543 13516 13568 13570
+ 1 13545
= 13546 13572
= 13508 1
+ 11761 13305
+ 11761 13307
= 13576 1
+ 51 13305
+ 51 13307
= 13579 289
refl 13578
law 13581
subst 13580 13305 13182 13334 13582
= 13576 13338
refl 13575
law 13585
subst 13584 11761 51 11776 13586
subst 13577 13578 13452 13583 13587
spec 11783 13182 11784
subst 13574 13575 13452 13588 13589
refl 13544
law 13591
subst 13573 13505 13452 13590 13592
subst 13547 13548 13517 13571 13593
spec 9810 13452 13361
subst 13515 13544 13517 13594 13595
subst 13515 13517 13459 13542 13596
refl 13512
law 13598
subst 13514 13506 13459 13597 13599
+ 1 13509
= 13510 13601
refl 13507
law 13603
subst 13602 13505 13452 13590 13604
subst 13511 13512 13460 13600 13605
* 13454 1
+ 55 9808
= 13607 13608
spec 9811 289 9812
spec 13609 13452 13610
subst 13457 13507 13460 13606 13611
subst 13457 13460 12994 13504 13612
* 193 1
s 13614
* 13451 13615
* 13454 12984
= 13617 13607
= 12984 1
+ 13182 51
+ 13186 51
= 13621 1
+ 51 12978
+ 1 13623
spec 11096 12978 11098
+ 12978 51
+ 1 13626
+ 397 51
+ 5 13628
= 13629 8
= 13049 13386
spec 15 12978 1512
spec 13631 51 13632
refl 13627
law 13634
subst 13630 13626 13623 13633 13635
spec 13222 51 13223
subst 13622 13627 13624 13636 13637
subst 13622 13624 13452 13625 13638
s 13182
= 1 13621
+ 13182 0
s 13642
+ 13186 0
s 13644
= 13645 193
add0 13182
law 13647
refl 13643
law 13649
subst 13646 13642 13182 13648 13650
addS 13182 0
law 13652
subst 13622 13643 13640 13651 13653
refl 13620
law 13655
subst 13641 13620 13640 13654 13656
= 12984 193
= 12983 1
* 289 1
* 9807 5
= 13661 1
+ 55 12978
+ 218 397
= 13664 13386
refl 13663
law 13666
subst 13665 55 1 10192 13667
spec 9810 1 13361
subst 13662 13663 13182 13668 13669
= 12983 64
refl 13614
law 13672
subst 13671 193 289 12248 13673
subst 13659 13660 13182 13670 13674
refl 13615
law 13676
subst 13658 13614 13182 13675 13677
subst 13619 13640 13620 13657 13678
subst 13619 13620 13452 13639 13679
refl 13616
law 13681
subst 13618 13615 13452 13680 13682
* 1 12984
= 12985 13684
s 193
= 6519 1
+ 289 51
+ 9807 51
= 13689 1
+ 51 12229
+ 51 12200
= 13692 289
refl 13691
law 13694
subst 13693 12229 289 12231 13695
spec 11635 51 12225
subst 13690 13691 13451 13696 13697
s 289
= 1 13689
+ 289 0
s 13701
+ 9807 0
s 13703
= 13704 193
add0 289
law 13706
refl 13702
law 13708
subst 13705 13701 289 13707 13709
addS 289 0
law 13711
subst 13690 13702 13699 13710 13712
refl 13688
law 13714
subst 13700 13688 13699 13713 13715
= 6519 193
refl 13686
law 13718
subst 13717 193 289 12248 13719
subst 13687 13699 13688 13716 13720
subst 13687 13688 13451 13698 13721
* 13686 13615
refl 13723
law 13724
subst 13685 13686 13451 13722 13725
subst 12986 13616 13453 13683 13726
subst 12986 13453 12994 13613 13727
subst 12986 12994 12997 13450 13728
subst 12981 193 5 12982 13729
mp 12974 12975 13730
intro 13731
mp 12971 1512 13732
intro 13733
gen 13734
mp 196 12964 13735
intro 13736
dne 13737
intro 13738
gen 13739
mp 405 12962 13740
intro 13741
spec 198 1 1512
mp 302 3527 1512
mp 3523 13744 3537
intro 13745
mp 192 13743 13746
intro 13747
gen 13748
mp 396 13742 13749
intro 13750
imp 383 89
all 13752
= 8216 17
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 673 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
* 193 5
spec 373 13764 1512
spec 13763 17 13765
imp 681 89
all 13767
imp 13768 89
spec 13767 1 1512
imp 8223 681
* 438 1
+ 13772 5
= 13773 569
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 6001 13778
imp 13779 89
imp 13780 6010
all 13781
= 376 576
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 242 13787
imp 13788 89
= 576 244
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 242 13794
imp 13795 89
imp 13789 13796
all 13797
all 13798
spec 387 112 1512
spec 13799 17 13800
spec 13782 5 13801
spec 13771 1 13802
mp 383 13803 1512
mp 251 13770 13804
intro 13805
mp 13769 1512 13806
intro 13807
gen 13808
mp 13753 13766 13809
intro 13810
dne 13811
gen 13812
gen 13813
gen 13814
mp 394 13751 13815
intro 13816
mp 382 1512 8362
intro 13818
dne 13819
mp 242 1512 13820
mp 380 1512 1512
intro 13822
intro 13823
mp 382 1512 13824
intro 13825
dne 13826
spec 521 1 1512
= 252 1
= 1 8375
subst 13830 376 127 1512 8386
subst 13829 376 244 8387 13831
mp 245 13828 13832
intro 13833
mp 523 1512 13834
intro 13835
gen 13836
mp 379 13827 13837
intro 13838
dne 13839
mp 248 13821 13840
intro 13841
intro 13842
gen 13843
gen 13844
gen 13845
gen 13846
mp 388 13817 13847
intro 13848
= 362 168
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 360 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 372 13859
all 13860
= 7 168
imp 13862 89
all 13863
imp 13864 89
+ 12965 5
= 13866 0
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13865 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
ind 372
+ 58 0
= 13878 0
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 293 13883
imp 13884 89
spec 13874 0 1512
mp 293 1512 12166
* 193 0
+ 13888 0
= 13889 0
spec 13880 0 1512
* 6 0
+ 13892 0
= 13893 1
mul0 193
law 13895
add0 13888
law 13897
subst 13894 13888 0 13896 13898
mp 13890 13891 13899
intro 13900
mp 13882 13887 13901
intro 13902
mp 13885 13886 13903
intro 13904
mp 13876 13877 13905
+ 628 5
= 13907 356
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 11259 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
mp 366 1512 1512
intro 13918
intro 13919
mp 368 1512 13920
intro 13921
dne 13922
+ 8424 5
= 13924 618
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 11346 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
= 6 356
imp 13935 89
= 6216 618
imp 13937 89
all 13938
imp 13939 89
+ 628 168
= 13941 356
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 13940 13946
imp 13947 89
spec 13932 6 1512
imp 12199 89
= 6221 5
imp 13951 89
all 13952
imp 13953 89
imp 13950 13954
imp 5333 13955
spec 210 6 1512
spec 13956 356 13957
mp 7562 13958 1512
mp 13936 13959 1512
mp 13940 1512 13960
+ 361 6
= 13962 168
spec 13943 1 1512
+ 625 168
= 13965 1
s 362
s 8408
= 13968 193
refl 13967
law 13970
subst 13969 362 17 1512 13971
addS 361 5
law 13973
subst 13966 13967 168 13972 13974
mp 13963 13964 13975
intro 13976
mp 13945 13961 13977
intro 13978
mp 13948 13949 13979
intro 13980
mp 13934 1512 13981
intro 13982
+ 628 0
= 13984 356
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 9166 13989
imp 13990 89
spec 13932 0 1512
spec 293 112 1512
mp 9166 1512 13993
* 356 193
+ 13995 0
= 13996 168
spec 13986 193 1512
+ 8847 0
= 13999 1
+ 361 356
= 8692 1
+ 64 1
+ 64 168
= 14003 14004
= 1 618
= 1 168
refl 6
law 14008
subst 14007 6 356 1512 14009
refl 356
law 14011
subst 14006 356 6 14010 14012
+ 58 6
refl 14014
law 14015
subst 14005 6 356 14013 14016
subst 14002 13962 168 13975 14017
mulS 356 1
law 14019
add0 13995
law 14021
subst 14000 13995 14001 14020 14022
subst 14000 14001 168 14018 14023
mp 13997 13998 14024
intro 14025
mp 13988 13994 14026
intro 14027
mp 13991 13992 14028
intro 14029
mp 13934 1512 14030
intro 14031
mp 13936 13983 14032
intro 14033
dne 14034
mp 13934 1512 14035
intro 14036
gen 14037
mp 365 13923 14038
intro 14039
dne 14040
intro 14041
mp 368 1512 8582
intro 14043
dne 14044
mp 360 14042 14045
mp 13917 1512 14046
intro 14047
gen 14048
mp 371 1512 14049
intro 14050
dne 14051
intro 14052
gen 14053
mp 13861 13906 14054
gen 14055
mp 374 13849 14056
intro 14057
= 8 356
imp 14059 89
all 14060
imp 14061 89
imp 14062 341
imp 302 14063
all 14064
imp 14065 345
imp 14066 89
imp 14067 89
imp 302 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 353 14073
all 14074
= 8 0
imp 14076 89
all 14077
imp 14078 89
imp 14079 341
imp 302 14080
all 14081
imp 14082 200
imp 14083 89
imp 14084 89
imp 302 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
ind 353
= 59 168
imp 14092 89
all 14093
imp 14094 89
imp 14079 14095
imp 302 14096
all 14097
imp 102 89
imp 14098 14099
imp 14100 89
imp 14101 89
imp 293 14102
imp 14103 89
spec 14088 193 1512
= 289 0
imp 14106 89
all 14107
imp 14108 89
spec 181 0 1512
spec 2938 0 2941
mp 302 14111 1512
mp 14079 14112 1512
mp 14109 14110 14113
intro 14114
dne 14115
intro 14116
intro 14117
gen 14118
mp 14098 1512 14119
mp 102 14120 8198
intro 14121
mp 14101 13887 14122
intro 14123
mp 14104 14105 14124
intro 14125
mp 14090 14091 14126
= 8 618
imp 14128 89
all 14129
imp 14130 89
imp 14131 341
imp 302 14132
all 14133
imp 692 89
imp 14134 14135
imp 14136 89
imp 14137 89
imp 302 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
* 5 168
= 289 14144
imp 14145 89
all 14146
imp 14147 89
* 17 356
= 59 14149
imp 14150 89
all 14151
imp 14152 89
imp 14062 14153
imp 302 14154
all 14155
= 113 14144
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14156 14161
imp 14162 89
imp 14163 89
imp 14148 14164
imp 14165 89
spec 14141 13428 1512
= 289 168
imp 14168 89
all 14169
imp 14170 89
spec 308 6 3675
mp 302 14172 1512
spec 293 5 1512
mp 14171 14173 14174
mp 14148 1512 14175
imp 14007 89
= 70 112
imp 14178 89
all 14179
imp 14180 89
= 70 148
imp 14182 89
all 14183
imp 14184 89
imp 14181 14185
spec 322 1 1512
spec 321 5 14187
spec 14186 168 14188
imp 421 473
imp 302 14190
spec 14191 1 1512
mp 302 14192 1512
spec 324 17 11469
spec 209 168 8940
mp 14062 14195 1512
mp 14177 14196 1512
mp 360 14194 14197
mp 337 14193 14198
mp 341 14189 14199
mp 14153 1512 14200
intro 14201
= 64 14144
spec 14151 5 1512
= 1383 14149
subst 3534 1 168 1512 3536
* 1 356
= 361 14207
spec 66 168 1512
spec 14208 5 14209
subst 14205 168 1 14206 14210
mp 14203 14204 14211
intro 14212
mp 14153 1512 14213
intro 14214
mp 14177 14202 14215
intro 14216
dne 14217
intro 14218
intro 14219
gen 14220
mp 14156 1512 14221
= 8 14144
imp 14223 89
all 14224
imp 14225 89
spec 5761 1 5762
spec 9107 13428 14227
mp 121 14228 1512
spec 332 1 1512
spec 331 6 14230
mp 14171 14231 14174
mp 14226 14229 14232
mp 14160 14222 14233
intro 14234
mp 14163 14176 14235
intro 14236
mp 14166 14167 14237
intro 14238
intro 14239
mp 121 1512 1512
intro 14241
intro 14242
mp 346 1512 14243
intro 14244
dne 14245
mp 121 14240 14246
intro 14247
mp 344 1512 1512
intro 14249
intro 14250
mp 346 1512 14251
intro 14252
dne 14253
mp 344 14248 14254
intro 14255
mp 347 1512 1512
intro 14257
intro 14258
mp 349 1512 14259
intro 14260
dne 14261
mp 347 14256 14262
intro 14263
mp 349 1512 7519
intro 14265
dne 14266
mp 302 14264 14267
intro 14268
mp 350 14269 1512
mp 14143 1512 14270
intro 14271
gen 14272
mp 352 1512 14273
intro 14274
dne 14275
intro 14276
gen 14277
mp 14075 14127 14278
gen 14279
mp 355 14058 14280
intro 14281
+ 9646 1
= 14283 69
imp 14284 89
all 14285
imp 14286 89
= 25 9646
imp 14288 89
all 14289
imp 14290 89
= 113 10465
imp 14292 89
all 14293
imp 14294 89
+ 10465 1
= 14296 5
imp 14297 89
all 14298
imp 14299 89
imp 14300 121
imp 14295 14301
spec 9108 9643 9109
spec 14302 59 14303
= 5 9643
spec 8947 9643 8948
= 1 9646
refl 9643
law 14308
subst 14307 9643 5 4234 14309
mp 14305 14306 14310
mp 14291 14304 14311
= 14296 148
imp 14313 89
all 14314
imp 14315 89
imp 302 14316
imp 11281 14317
= 147 3778
imp 14319 89
all 14320
imp 14321 89
imp 108 14322
imp 9158 14323
all 14324
= 1277 112
imp 14326 89
all 14327
imp 14328 89
* 252 17
+ 14330 1
= 14331 148
imp 14332 89
all 14333
imp 14334 89
imp 108 14335
imp 14329 14336
all 14337
all 14338
spec 157 5 1512
spec 14339 5 14340
spec 14325 51 14341
spec 14318 1 14342
mp 7554 14343 7556
mp 302 14344 1512
mp 14287 14312 14345
intro 14346
gen 14347
gen 14348
mp 333 14282 14349
intro 14350
+ 4520 1
= 14352 12200
imp 14353 89
all 14354
imp 14355 89
= 4575 18
imp 14357 89
all 14358
imp 14359 89
imp 14360 9105
all 14361
spec 166 5 1512
spec 14362 1 14363
spec 164 51 14364
= 169 12200
imp 14366 89
all 14367
imp 14368 89
= 14352 168
imp 14370 89
all 14371
imp 14372 89
+ 4525 1
= 14374 356
imp 14375 89
all 14376
imp 14377 89
= 14374 5
imp 14379 89
all 14380
imp 14381 89
imp 5333 14382
imp 14378 14383
+ 4562 1
= 14385 17
imp 14386 89
all 14387
imp 14388 89
= 14385 5
imp 14390 89
all 14391
imp 14392 89
imp 108 14393
imp 14389 14394
all 14395
spec 125 12200 1512
spec 14396 6 14397
spec 14384 12229 14398
= 12200 6
imp 12203 14382
spec 110 12200 1512
spec 14401 6 14402
subst 14007 6 9807 12218 14009
subst 12203 9807 6 14404 12201
mp 14400 14403 14405
mp 14373 14399 14406
= 7 12200
imp 14408 89
all 14409
imp 14410 89
= 722 168
imp 14412 89
all 14413
imp 14414 89
imp 186 5333
imp 14415 14416
spec 5342 193 5343
spec 14417 12229 14418
mp 173 14419 1512
= 193 12229
imp 12228 186
spec 110 193 1512
spec 14422 12229 14423
subst 12232 12229 289 12231 12246
subst 12228 289 12229 14425 12248
mp 14421 14424 14426
mp 14411 14420 14427
mp 14369 14407 14428
mp 14356 14365 14429
intro 14430
gen 14431
gen 14432
mp 326 14351 14433
intro 14434
= 1465 406
imp 14436 89
all 14437
imp 14438 89
* 112 64
= 14440 69
spec 14437 64 1512
* 127 2601
= 14443 1
* 311 5
* 3778 17
= 14446 1383
refl 14445
law 14448
subst 14447 311 17 1512 14449
= 1 14446
spec 4436 5 4443
subst 14451 14445 14440 14452 14449
subst 14444 14445 69 14450 14453
mp 14441 14442 14454
intro 14455
mp 14439 1512 14456
intro 14457
gen 14458
mp 314 1512 14459
intro 14460
dne 14461
intro 14462
gen 14463
gen 14464
gen 14465
mp 323 14435 14466
intro 14467
+ 11761 1
= 14469 69
imp 14470 89
all 14471
imp 14472 89
= 289 11761
imp 14474 89
all 14475
imp 14476 89
= 14469 5
imp 14478 89
all 14479
imp 14480 89
imp 14481 302
imp 14477 14482
spec 2939 11761 2940
spec 14483 59 14484
= 51 11761
= 51 1
imp 14487 302
spec 110 51 1512
spec 14488 11761 14489
= 1 11761
refl 11761
law 14492
subst 14491 11761 51 11776 14493
mp 14486 14490 14494
mp 14477 14485 14495
= 14469 148
imp 14497 89
all 14498
imp 14499 89
imp 302 14500
imp 550 14501
= 9177 3778
imp 14503 89
all 14504
imp 14505 89
imp 108 14506
imp 417 14507
all 14508
spec 9192 5 9193
spec 14509 51 14510
spec 14502 1 14511
mp 298 14512 1512
mp 302 14513 1512
mp 14473 14496 14514
intro 14515
intro 14516
gen 14517
gen 14518
mp 310 14468 14519
intro 14520
imp 97 293
spec 175 0 1512
spec 14522 1 14523
mp 97 14524 5776
gen 14525
mp 294 14521 14526
intro 14527
= 51 225
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 223 14533
imp 14534 89
= 51 244
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 242 14540
imp 14541 89
s 939
+ 14543 1
= 14544 258
imp 14545 89
all 14546
imp 14547 89
+ 263 939
= 51 14549
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 14548 14554
imp 14555 89
imp 14542 14556
imp 236 14557
all 14558
all 14559
imp 14535 89
imp 14560 14561
imp 14562 89
imp 14563 89
imp 14535 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
spec 285 51 1512
s 11761
= 217 14571
imp 14572 89
all 14573
imp 14574 89
* 1 14571
+ 14576 51
= 51 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14575 14582
imp 14583 89
* 168 51
s 14585
= 7 14586
imp 14587 89
all 14588
imp 14589 89
* 1 14586
+ 14591 5
= 51 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14590 14597
imp 14598 89
s 10261
+ 14600 1
* 256 51
s 14602
= 14601 14603
imp 14604 89
all 14605
imp 14606 89
* 1 14603
+ 14608 10261
= 51 14609
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14607 14614
imp 14615 89
imp 14599 14616
imp 236 14617
all 14618
all 14619
imp 14584 89
imp 14620 14621
imp 14622 89
imp 14623 89
imp 14584 14624
imp 14625 89
spec 14567 51 1512
+ 216 0
= 14628 14571
spec 14573 0 1512
= 14628 1
+ 51 51
= 1 14571
= 14571 1
= 1 14632
= 14632 1
+ 51 0
s 14637
= 14638 193
add0 51
law 14640
refl 14638
law 14642
subst 14639 14637 51 14641 14643
addS 51 0
law 14645
subst 14636 14638 216 14644 14646
refl 14632
law 14648
subst 14635 14632 216 14647 14649
= 14571 193
refl 14571
law 14652
subst 14651 11761 51 11776 14653
subst 14634 216 14632 14650 14654
subst 14633 14571 14632 14655 14653
+ 14632 0
add0 14632
law 14658
= 14628 12234
refl 14628
law 14661
subst 14660 216 14632 14650 14662
subst 14631 14657 14632 14659 14663
subst 14631 14632 14571 14656 14664
mp 14629 14630 14665
intro 14666
mp 14575 1512 14667
* 0 14571
+ 14669 51
= 51 14670
spec 14579 0 1512
= 1 14670
= 14670 1
+ 0 51
spec 3 51 1512
= 14670 12229
= 14669 1
* 0 14632
spec 49 14632 1512
= 14669 48
refl 14669
law 14682
subst 14681 14571 14632 14655 14683
subst 14678 14679 0 14680 14684
refl 14670
law 14686
subst 14677 14669 0 14685 14687
subst 14674 14675 51 14676 14688
subst 14673 14670 51 14689 14687
mp 14671 14672 14690
intro 14691
mp 14581 14668 14692
intro 14693
mp 14584 1512 14694
mp 14620 1512 7617
mp 14584 14696 14694
intro 14697
mp 14623 14695 14698
intro 14699
mp 14626 14627 14700
intro 14701
mp 14569 14570 14702
intro 14703
gen 14704
mp 288 14528 14705
intro 14706
spec 5342 1 5343
spec 11236 5 14708
spec 6500 1 6501
mp 108 14710 1512
mp 187 14711 1512
mp 186 14709 14712
mp 204 14713 1512
mp 7599 7600 14714
intro 14715
dne 14716
intro 14717
intro 14718
gen 14719
gen 14720
mp 215 14707 14721
intro 14722
mp 192 13743 1512
spec 2821 1 1512
+ 618 5
= 14726 1
= 1 133
refl 135
law 14729
subst 14728 135 17 1512 14730
subst 2278 17 135 14731 2382
= 14726 128
+ 51 4521
+ 112 193
+ 127 6
= 1 14736
= 14736 1
+ 127 9807
= 14739 1
+ 51 4574
= 14741 289
spec 10037 1 10038
refl 4553
law 14744
subst 14742 113 4521 14743 14745
+ 127 289
+ 51 128
= 14747 14748
spec 10049 51 10050
spec 14749 1 14750
subst 14740 4553 14734 14746 14751
= 14736 128
refl 14735
law 14754
subst 14753 193 289 12248 14755
subst 14738 4552 14734 14752 14756
subst 14737 14735 14734 14757 14755
+ 4494 1
+ 4550 5
= 14760 1
+ 4550 1
= 14762 14748
spec 11636 112 11637
spec 14763 1 14764
subst 14761 4553 14734 14746 14765
= 14726 13
refl 722
law 14768
subst 14767 356 4494 10639 14769
subst 14727 14759 14734 14766 14770
subst 14727 14734 14735 14758 14771
subst 14733 193 5 12982 14772
subst 14727 135 17 14732 14773
mp 1356 14725 14774
intro 14775
mp 2823 1512 14776
intro 14777
gen 14778
mp 196 14724 14779
intro 14780
dne 14781
mp 1359 1512 14782
intro 14783
= 112 113
subst 14785 0 1 3537 4273
subst 5625 25 5 1512 14786
mp 37 1512 14787
intro 14788
dne 14789
mp 1359 1512 14790
intro 14791
mp 192 14784 14792
intro 14793
dne 14794
mp 1359 1512 14795
intro 14796
gen 14797
mp 107 1512 14798
intro 14799
dne 14800
intro 14801
intro 14802
gen 14803
gen 14804
mp 211 14723 14805
intro 14806
= 8 168
imp 14808 89
all 14809
imp 14810 89
imp 894 14811
all 14812
imp 206 14813
all 14814
imp 97 89
imp 14816 14079
all 14817
ind 206
mp 97 1512 5776
intro 14820
dne 14821
intro 14822
gen 14823
mp 14818 14819 14824
= 25 356
imp 14826 89
all 14827
imp 14828 89
spec 175 1 1512
spec 174 17 14830
imp 14135 421
spec 14832 1 1512
= 619 6
imp 14834 89
all 14835
imp 14836 89
imp 692 14837
spec 175 17 1512
spec 14838 1 14839
mp 121 14840 1512
subst 1363 193 5 12982 14841
mp 1359 1512 14842
intro 14843
mp 345 14833 14844
mp 337 14831 14845
subst 14131 193 5 12982 14846
mp 14829 1512 14847
intro 14848
gen 14849
mp 196 14724 14850
intro 14851
dne 14852
mp 14811 1512 14853
intro 14854
spec 97 6 1512
subst 14062 0 1 3537 14856
mp 14811 1512 14857
intro 14858
mp 192 14855 14859
intro 14860
dne 14861
intro 14862
gen 14863
intro 14864
gen 14865
mp 14815 14825 14866
mp 207 14807 14867
intro 14868
= 193 0
imp 14870 89
= 6 193
imp 14872 89
all 14873
imp 14874 89
imp 14871 14875
imp 198 14876
all 14877
= 0 193
imp 14879 89
all 14880
imp 14881 89
imp 1427 14882
ind 198
dne 2545
intro 14885
mp 14883 14884 14886
= 193 193
spec 14873 1 1512
refl 193
law 14890
mp 14888 14889 14891
intro 14892
intro 14893
intro 14894
gen 14895
mp 14878 14887 14896
mp 199 14869 14897
intro 14898
mp 186 14709 1512
spec 110 1 1512
spec 109 5 14901
subst 3665 5 1 1512 3673
mp 3534 14902 14903
mp 204 14900 14904
mp 7599 7600 14905
intro 14906
intro 14907
gen 14908
gen 14909
mp 190 14899 14910
intro 14911
nz 1
law 14913
+ 5 193
= 14915 12204
+ 1 6
= 14917 12234
= 6 0
imp 14918 14919
+ 1 168
= 14921 13
= 168 5
imp 14922 14923
all 14924
spec 46 193 1512
spec 14925 0 14926
spec 14920 5 14927
+ 17 6
= 14929 1
= 1 4266
refl 12204
law 14932
subst 14931 12204 5 12208 14933
subst 12184 5 12204 14934 1512
+ 17 9807
= 14936 1
+ 17 289
= 14938 12193
spec 9891 51 9892
spec 14939 1 14940
subst 14937 11095 12181 12191 14941
= 14929 25
refl 14915
law 14944
subst 14943 193 289 12248 14945
subst 14930 11094 12181 14942 14946
subst 14930 12181 7 12223 14947
subst 14930 7 12204 14935 14948
mp 14916 14928 14949
mp 14870 14914 14950
mp 89 1512 14951
intro 14952
gen 14953
mp 179 1512 14954
intro 14955
dne 14956
intro 14957
gen 14958
mp 182 14912 14959
intro 14960
spec 14413 1 1512
+ 356 5
= 14963 193
= 1 135
refl 25
law 14966
subst 14965 25 5 1512 14967
subst 3665 5 25 14968 3673
= 14963 1
+ 51 42
s 25
s 135
= 1 14973
= 14973 1
+ 42 51
+ 5 112
+ 14977 51
= 14978 1
+ 1 4492
spec 11096 17 11098
+ 1 4520
+ 5 4525
= 14983 8
refl 14982
law 14985
subst 14984 4520 4492 4524 14986
+ 14977 1
= 14988 9889
spec 22 17 9592
spec 14989 51 14990
subst 14979 14982 14980 14987 14991
subst 14979 14980 14971 14981 14992
s 42
= 1 14978
+ 42 0
s 14996
+ 14977 0
s 14998
= 14999 193
add0 42
law 15001
refl 14997
law 15003
subst 15000 14996 42 15002 15004
addS 42 0
law 15006
subst 14979 14997 14994 15005 15007
refl 14976
law 15009
subst 14995 14976 14994 15008 15010
= 14973 193
spec 4522 1 4523
refl 14972
law 15014
subst 15012 25 42 15013 15015
subst 14975 14994 14976 15011 15016
subst 14975 14976 14971 14993 15017
subst 14974 14972 14971 15018 15015
+ 4494 5
= 15020 1
+ 51 135
= 15022 289
refl 12193
law 15024
subst 15023 25 42 15013 15025
= 14759 4553
spec 11636 17 11637
spec 15027 1 15028
subst 15021 12193 14971 15026 15029
= 14963 13
refl 169
law 15032
subst 15031 168 4492 4540 15033
subst 14970 12192 14971 15030 15034
subst 14970 14971 14972 15019 15035
subst 14964 25 5 14969 15036
mp 170 14962 15037
intro 15038
mp 14415 1512 15039
intro 15040
gen 15041
mp 107 1512 15042
intro 15043
dne 15044
intro 15045
gen 15046
gen 15047
mp 176 14961 15048
intro 15049
spec 130 1 1512
+ 113 5
= 15052 18
= 4575 113
= 4574 112
imp 15054 15055
= 7054 8
= 7053 5
imp 15057 15058
all 15059
spec 40 113 1512
spec 15060 17 15061
spec 15056 5 15062
+ 4574 17
= 15064 1
+ 1 14977
+ 133 5
= 1 15067
= 15067 1
+ 4487 5
= 15070 1
+ 5 4521
spec 32 112 9907
+ 17 4574
= 15074 25
refl 9889
law 15076
subst 15075 113 4521 14743 15077
+ 4487 1
+ 17 128
= 15079 15080
spec 9550 112 9551
spec 15081 1 15082
subst 15071 9889 15072 15078 15083
subst 15071 15072 15066 15073 15084
= 15067 13
spec 10037 5 10038
refl 159
law 15088
subst 15086 135 14977 15087 15089
subst 15069 14988 15066 15085 15090
subst 15068 159 15066 15091 15089
+ 4521 5
+ 5 127
+ 15094 17
= 15095 1
+ 1 135
+ 5 133
= 15098 8
refl 15097
law 15100
subst 15099 135 14977 15087 15101
+ 15094 1
= 15103 4556
spec 22 112 9592
spec 15104 5 15105
subst 15096 15097 15066 15102 15106
= 15064 42
refl 15052
law 15109
subst 15108 113 4521 14743 15110
subst 15065 15093 15066 15107 15111
subst 15065 15066 159 15092 15112
subst 15065 159 18 1512 15113
mp 15053 15063 15114
mp 114 15051 15115
intro 15116
mp 132 1512 15117
intro 15118
gen 15119
mp 162 1512 15120
intro 15121
dne 15122
intro 15123
gen 15124
gen 15125
gen 15126
mp 167 15050 15127
intro 15128
+ 1160 1
= 15130 146
imp 15131 89
all 15132
imp 15133 89
+ 4338 1
= 15135 1160
imp 15136 89
all 15137
imp 15138 89
+ 10261 1465
+ 1160 15140
= 15141 146
spec 15137 15140 1512
+ 6036 64
+ 4338 15144
= 15145 1080
= 1 9438
refl 532
law 15148
subst 15147 532 127 1512 15149
subst 8377 127 532 15150 8379
* 9438 5
+ 6036 15152
+ 4338 15153
* 9438 1
= 15154 15155
= 1 4574
refl 113
law 15158
subst 15157 113 17 1512 15159
subst 2278 17 113 15160 2382
= 15154 1
+ 10261 854
+ 3062 15163
+ 64 15164
* 532 113
* 9438 4574
= 1 15167
= 15167 1
+ 5 252
* 15170 4521
+ 17 569
* 15172 15094
= 15173 1
+ 64 10261
+ 3062 854
+ 15175 15176
+ 2601 6036
+ 975 5944
+ 15178 15179
= 15180 1
+ 10261 15176
+ 64 15182
+ 6036 15179
+ 2601 15184
= 15185 10302
+ 6036 3038
+ 975 11621
= 15187 15188
spec 12655 3062 12656
spec 15189 854 15190
refl 15183
law 15192
subst 15186 15182 15164 15191 15193
+ 15178 1
+ 2601 11621
= 15195 15196
spec 10412 10261 10413
spec 15197 15176 15198
subst 15181 15183 15165 15194 15199
* 5 4521
* 252 4521
+ 15201 15202
* 17 15094
* 569 15094
+ 15204 15205
= 15206 1
+ 15175 15202
+ 15178 15205
= 15209 15195
= 15205 1
+ 1392 1160
+ 10114 4338
= 15213 1
+ 3062 1160
+ 975 4338
= 15216 3038
spec 10120 112 10121
refl 15215
law 15219
subst 15217 1160 854 15218 15220
+ 1 4338
= 15213 15222
refl 15212
law 15224
subst 15223 1392 3062 10122 15225
subst 15214 15215 15176 15221 15226
* 569 8
+ 10114 2048
= 15228 15229
* 576 8
* 576 5
+ 15232 2089
= 15231 15233
all 15234
spec 74 252 1512
spec 15235 1 15236
spec 15230 112 15237
subst 15211 15212 15176 15227 15238
refl 15208
law 15240
subst 15210 15202 15176 15239 15241
+ 1 15205
= 15206 15243
= 15204 1
+ 59 10261
+ 69 6036
= 15247 12492
refl 15246
law 15249
subst 15248 59 64 11681 15250
spec 9660 1 9661
spec 72 112 15252
subst 15245 15246 15175 15251 15253
refl 15203
law 15255
subst 15244 15201 15175 15254 15256
subst 15207 15208 15177 15242 15257
* 15172 1
+ 70 2048
= 15259 15260
* 135 1
+ 311 59
= 15262 15263
all 15264
spec 80 5 1512
spec 15265 252 15266
spec 15261 4521 15267
subst 15174 15203 15177 15258 15268
subst 15174 15177 15165 15200 15269
* 15170 113
* 15172 4574
= 15272 15259
refl 15271
law 15274
subst 15273 113 4521 14743 15275
* 1 4574
= 15167 15277
spec 9752 5 9753
refl 15166
law 15280
subst 15278 532 15170 15279 15281
subst 15169 15271 15171 15276 15282
subst 15169 15171 15165 15270 15283
subst 15168 15166 15165 15284 15281
+ 3062 10261
+ 64 15286
+ 854 15287
+ 975 6036
+ 2601 15289
+ 5944 15290
= 15291 1
+ 854 15286
+ 64 15293
+ 5944 15289
+ 2601 15295
= 15296 10302
= 15295 1
+ 854 10261
+ 3062 15299
+ 5944 6036
+ 975 15301
= 15302 3038
+ 5944 1
+ 1 5944
= 15304 15305
spec 15 854 1512
spec 15306 10261 15307
refl 15300
law 15309
subst 15303 15299 15163 15308 15310
+ 5944 3038
+ 975 15304
= 15312 15313
+ 5971 8
+ 5971 1
+ 5 15316
= 15315 15317
all 15318
spec 34 854 1512
spec 15319 3062 15320
spec 15314 10261 15321
subst 15298 15300 15164 15311 15322
refl 15294
law 15324
subst 15297 15293 15164 15323 15325
+ 5944 10302
+ 2601 15304
= 15327 15328
spec 15319 64 15320
spec 15329 15286 15330
subst 15292 15294 15165 15326 15331
* 532 1
+ 10261 15333
+ 854 15334
+ 5944 15153
= 15336 15304
= 15153 1
+ 64 3062
+ 10261 15339
+ 2601 975
+ 6036 15341
= 15342 1
+ 10261 3062
+ 64 15344
+ 6036 975
+ 2601 15346
= 15347 10302
spec 12493 3062 12494
refl 15345
law 15350
subst 15348 15344 15286 15349 15351
+ 6036 10302
= 15353 15196
spec 12655 64 12656
spec 15354 3062 15355
subst 15343 15345 15287 15352 15356
= 15153 11621
= 15152 1
* 15170 1
* 15172 5
= 15361 1
+ 59 1392
+ 69 10114
= 15364 1
+ 64 1392
+ 2601 10114
= 15367 10302
refl 15366
law 15369
subst 15368 1392 3062 10122 15370
= 15364 10126
refl 15363
law 15373
subst 15372 59 64 11681 15374
subst 15365 15366 15339 15371 15375
spec 15261 1 15267
subst 15362 15363 15339 15376 15377
= 15152 64
refl 15333
law 15380
subst 15379 532 15170 15279 15381
subst 15359 15360 15339 15378 15382
refl 15334
law 15384
subst 15358 15333 15339 15383 15385
subst 15338 15340 15287 15357 15386
refl 15335
law 15388
subst 15337 15334 15287 15387 15389
+ 1 15153
= 15154 15391
+ 1160 15334
refl 15393
law 15394
subst 15392 1160 854 15218 15395
subst 15162 15335 15288 15390 15396
subst 15162 15288 15165 15332 15397
subst 15162 15165 15166 15285 15398
subst 15156 113 17 15161 15399
subst 15146 532 127 15151 15400
mp 15142 15143 15401
intro 15402
mp 15139 1512 15403
intro 15404
gen 15405
mp 116 1512 15406
intro 15407
dne 15408
mp 15134 1512 15409
intro 15410
gen 15411
mp 131 1512 15412
intro 15413
dne 15414
intro 15415
intro 15416
gen 15417
gen 15418
gen 15419
gen 15420
mp 158 15129 15421
intro 15422
+ 4484 1
= 15424 133
imp 15425 89
all 15426
imp 15427 89
+ 1163 1
= 15429 4484
imp 15430 89
all 15431
imp 15432 89
+ 4484 8
= 15434 133
spec 15431 8 1512
+ 1163 18
= 15437 4521
+ 9438 1
= 15437 15439
= 15437 1
+ 5 4547
+ 1 15442
+ 532 113
+ 9438 4574
= 1 15445
= 15445 1
+ 15170 4521
+ 15172 15094
= 15449 1
+ 1 4547
+ 5 15451
spec 32 4547 9907
+ 252 4521
+ 5 15454
+ 569 15094
+ 17 15456
= 15457 25
= 15456 1
+ 1 4484
+ 5 1163
= 15461 8
spec 9752 112 9753
refl 15460
law 15464
subst 15462 4484 4547 15463 15465
+ 576 8
+ 5 1608
= 15467 15468
all 15469
spec 34 252 1512
spec 15470 1 15471
spec 4512 112 15472
subst 15459 15460 15451 15466 15473
refl 15455
law 15475
subst 15458 15454 15451 15474 15476
+ 15172 1
+ 17 1552
= 15478 15479
spec 9550 252 9551
spec 15480 4521 15481
subst 15450 15455 15452 15477 15482
subst 15450 15452 15443 15453 15483
+ 15170 113
+ 15172 4574
= 15486 15478
refl 15485
law 15488
subst 15487 113 4521 14743 15489
+ 1 4574
= 15445 15491
refl 15444
law 15493
subst 15492 532 15170 15279 15494
subst 15447 15485 15448 15490 15495
subst 15447 15448 15443 15484 15496
subst 15446 15444 15443 15497 15494
+ 4547 13
+ 127 569
+ 15500 9601
= 15501 1
+ 1 15170
+ 112 15503
+ 5 15172
+ 127 15505
= 15506 1
+ 112 15170
+ 1 15508
+ 127 15172
+ 5 15510
= 15511 8
+ 127 25
= 15513 15080
spec 10049 5 10050
spec 15514 252 15515
refl 15509
law 15517
subst 15512 15508 15442 15516 15518
spec 4557 15170 10057
subst 15507 15509 15443 15519 15520
+ 252 13
+ 112 15522
+ 569 9601
+ 127 15524
= 15525 128
= 15524 1
+ 1 532
+ 5 9438
= 15529 8
refl 15528
law 15531
subst 15530 532 15170 15279 15532
spec 4512 5 15472
subst 15527 15528 15503 15533 15534
refl 15523
law 15536
subst 15526 15522 15503 15535 15537
+ 15500 1
+ 127 1552
= 15539 15540
+ 532 1
= 15542 10046
all 15543
spec 23 112 1512
spec 15544 252 15545
spec 15541 13 15546
subst 15502 15523 15504 15538 15547
subst 15502 15504 15443 15521 15548
+ 4547 8
+ 15500 18
= 15551 15539
refl 15550
law 15553
subst 15552 8 13 9849 15554
+ 1 18
= 15437 15556
refl 15434
law 15558
subst 15557 4484 4547 15463 15559
subst 15441 15550 15499 15555 15560
subst 15441 15499 15443 15549 15561
subst 15441 15443 15444 15498 15562
subst 15440 113 17 15161 15563
subst 15438 532 127 15151 15564
mp 15435 15436 15565
intro 15566
mp 15433 1512 15567
intro 15568
gen 15569
mp 116 1512 15570
intro 15571
dne 15572
mp 15428 1512 15573
intro 15574
gen 15575
mp 131 1512 15576
intro 15577
dne 15578
intro 15579
intro 15580
gen 15581
gen 15582
gen 15583
gen 15584
mp 145 15423 15585
intro 15586
= 4555 17
spec 14327 8 1512
+ 252 18
= 15590 1
= 15590 13
= 1 7053
subst 15593 4574 112 1512 7179
refl 112
law 15595
subst 11424 112 4574 15594 15596
+ 1 15094
+ 7053 5
= 1 15599
= 15599 1
+ 7355 5
= 15602 1
+ 5 8410
spec 32 127 9907
+ 17 532
= 15606 25
spec 4501 1 4502
refl 4556
law 15609
subst 15607 128 8410 15608 15610
+ 7355 1
+ 17 1277
= 15612 15613
spec 9550 127 9551
spec 15614 1 15615
subst 15603 4556 15604 15611 15616
subst 15603 15604 15598 15605 15617
= 15599 13
spec 4501 5 4502
refl 4575
law 15621
subst 15619 4574 15094 15620 15622
subst 15601 15103 15598 15618 15623
subst 15600 4575 15598 15624 15622
+ 127 13
+ 252 9601
= 15627 1
+ 5 7053
= 15629 8
refl 15491
law 15631
subst 15630 4574 15094 15620 15632
spec 4513 1 4514
spec 10048 5 15634
subst 15628 15491 15598 15633 15635
= 15590 1277
refl 4555
law 15638
subst 15637 8 13 9849 15639
subst 15591 15626 15598 15636 15640
subst 15591 15598 4575 15625 15641
subst 15592 4574 112 15597 15642
subst 15591 113 17 15161 15643
mp 15588 15589 15644
intro 15645
mp 14329 1512 15646
intro 15647
gen 15648
mp 116 1512 15649
intro 15650
dne 15651
mp 9105 1512 15652
intro 15653
gen 15654
mp 116 1512 15655
intro 15656
dne 15657
intro 15658
intro 15659
gen 15660
gen 15661
gen 15662
mp 126 15587 15663
intro 15664
= 12204 1
spec 106 0 1512
= 4266 1
subst 15668 5 1 1512 12208
mp 15666 15667 15669
intro 15670
intro 15671
gen 15672
gen 15673
mp 111 15665 15674
intro 15675
= 12229 193
spec 100 51 1512
= 1 6
subst 15679 193 289 12248 14891
subst 12233 289 193 15680 12231
mp 15677 15678 15681
intro 15682
gen 15683
mp 103 15676 15684
intro 15685
spec 95 1 1512
spec 3 1 1512
mp 3 15687 15688
intro 15689
gen 15690
mp 98 15686 15691
intro 15692
= 12234 1
spec 90 0 1512
mp 15694 15695 12238
intro 15696
gen 15697
mp 93 15693 15698
intro 15699
* 69 193
* 5 193
* 17 15702
= 15701 15703
imp 84 15704
all 15705
* 59 0
* 1 0
* 5 15708
= 15707 15709
ind 84
* 69 0
= 15712 1
* 5 0
= 5791 70
= 1 15714
mul0 1
law 15717
refl 15708
law 15719
subst 15716 15708 0 15718 15720
refl 15714
law 15722
subst 15715 0 15708 15721 15723
= 1 5791
mul0 5
law 15726
subst 15725 15714 0 15727 15723
subst 3523 15714 15709 15724 15728
mul0 59
law 15730
subst 15713 0 15709 15729 15731
mp 15710 15711 15732
* 406 6
= 15734 1
+ 82 69
* 406 5
+ 15737 406
= 15738 1
+ 83 69
+ 12904 406
= 15741 1
+ 59 5
* 17 15743
+ 69 17
* 112 15745
= 15746 311
* 17 6
= 1 15748
mulS 5 1
law 15750
refl 15702
law 15752
subst 15749 15702 15743 15751 15753
refl 15744
law 15755
subst 15747 15743 15702 15754 15756
= 1 15746
+ 69 1
* 112 15759
+ 12904 311
= 15760 15761
spec 10478 59 10479
spec 15762 5 15763
subst 15758 15744 15740 15764 15756
subst 15742 15744 15703 15757 15765
= 15738 11986
refl 15736
law 15768
subst 15767 82 83 1512 15769
subst 15739 15740 15703 15766 15770
mulS 69 1
law 15772
subst 15735 15736 15703 15771 15773
intro 15774
gen 15775
mp 15706 15733 15776
gen 15777
gen 15778
mp 87 15700 15779
intro 15780
+ 112 17
* 15782 5
= 15783 1
* 1 18
* 5 15782
= 15786 1
+ 1383 64
+ 10261 2601
= 15789 1
+ 70 64
+ 148 2601
= 15792 5732
spec 66 1 1512
spec 65 5 15794
refl 15791
law 15796
subst 15793 64 59 15795 15797
+ 1 2601
= 15789 15799
spec 65 17 15794
refl 15788
law 15802
subst 15800 1383 70 15801 15803
subst 15790 15791 77 15798 15804
* 5 113
+ 10261 59
= 15806 15807
spec 73 17 9696
spec 15808 5 15809
subst 15787 15788 77 15805 15810
* 15782 1
* 1 15782
= 15812 15813
spec 66 18 1512
spec 15814 1 15815
subst 15784 15785 77 15811 15816
gen 15817
gen 15818
gen 15819
mp 81 15781 15820
intro 15821
* 17 14915
* 17 193
+ 69 15824
= 15823 15825
imp 72 15826
all 15827
* 5 12234
+ 59 15714
= 15829 15830
ind 72
* 17 12204
= 15833 1
= 69 1
+ 59 0
+ 69 0
= 15837 15759
refl 15836
law 15839
subst 15838 0 15714 15728 15840
= 1 15837
add0 59
law 15843
subst 15842 15836 59 15844 15840
subst 15835 15836 15830 15841 15845
= 15833 70
refl 15829
law 15848
subst 15847 12234 1 12238 15849
subst 15834 59 15830 15846 15850
mp 15831 15832 15851
* 112 14929
= 15853 1
* 17 9
s 18
* 112 15856
= 15857 1
+ 68 17
* 112 18
+ 15860 112
= 15861 1
+ 71 17
+ 406 148
+ 15864 112
= 15865 1
+ 70 17
+ 69 15867
+ 148 112
+ 406 15869
+ 406 1
= 15870 15871
* 112 6
= 1 15873
mulS 17 1
law 15875
refl 15824
law 15877
subst 15874 15824 15867 15876 15878
refl 15868
law 15880
subst 15872 15867 15824 15879 15881
+ 15864 1
+ 406 5732
= 15883 15884
+ 4141 5
+ 15886 1
+ 4141 8
= 15887 15888
all 15889
spec 23 69 1512
spec 15890 70 15891
spec 15885 17 15892
subst 15866 15868 15825 15882 15893
= 15861 4521
refl 15859
law 15896
subst 15895 68 71 1512 15897
subst 15862 15863 15825 15894 15898
mulS 17 8
law 15900
subst 15858 15859 15825 15899 15901
= 15853 311
addS 5 1
law 15904
refl 15823
law 15906
subst 15903 14915 9 15905 15907
subst 15854 15855 15825 15902 15908
intro 15909
gen 15910
mp 15828 15852 15911
gen 15912
gen 15913
mp 75 15822 15914
intro 15915
= 15702 13764
imp 65 15917
all 15918
= 15708 48
ind 65
= 15714 1
* 0 5
= 1 15923
spec 49 1 1512
refl 48
law 15926
subst 15924 48 0 15925 15927
subst 15922 0 48 15928 15718
mp 15920 15921 15929
= 15748 1
= 15745 1
+ 64 5
* 6 17
= 1 15934
spec 62 1 1512
spec 61 5 15936
refl 13764
law 15938
subst 15935 13764 15933 15937 15939
= 15745 42
refl 15743
law 15942
subst 15941 59 64 1512 15943
subst 15932 15933 13764 15940 15944
subst 15931 15743 13764 15945 15751
intro 15946
gen 15947
mp 15919 15930 15948
gen 15949
mp 67 15916 15950
intro 15951
* 6 193
+ 15702 193
= 15953 15954
imp 61 15955
all 15956
+ 15708 0
= 13888 15958
ind 61
= 13892 1
+ 15714 0
= 1 15962
add0 15708
law 15964
refl 15958
law 15966
subst 15963 15958 15708 15965 15967
subst 3523 15708 15958 15968 15721
subst 15961 0 15958 15969 13896
mp 15959 15960 15970
* 168 6
= 15972 1
+ 12457 168
= 15974 1
+ 60 6
+ 69 5
+ 15977 168
= 15978 1
+ 60 5
s 15980
+ 15977 17
s 15982
= 15983 1
+ 15743 1
s 15985
+ 15745 5
s 15987
= 15988 1
+ 15743 193
+ 15745 6
= 15991 14917
refl 15990
law 15993
subst 15992 15743 15702 15754 15994
= 1 15991
addS 15743 1
law 15997
subst 15996 15990 15986 15998 15994
subst 15989 15990 15954 15995 15999
= 15983 193
+ 15977 1
+ 15759 5
= 16002 16003
+ 502 1
+ 15871 5
= 16005 16006
all 16007
spec 29 59 1512
spec 16008 1 16009
spec 16004 5 16010
refl 15981
law 16012
subst 16001 15980 15985 16011 16013
subst 15984 15986 15954 16000 16014
addS 60 5
law 16016
subst 15979 15981 15954 16015 16017
= 15974 14921
subst 16019 58 60 1512 14016
subst 15975 15976 15954 16018 16020
mulS 6 1
law 16022
subst 15973 14014 15954 16021 16023
intro 16024
gen 16025
mp 15957 15971 16026
gen 16027
mp 63 15952 16028
intro 16029
* 51 193
= 16031 193
imp 56 16032
all 16033
* 51 0
= 16035 0
ind 56
mul0 51
law 16038
mp 16036 16037 16039
* 51 6
= 16041 1
+ 55 51
+ 218 51
= 16044 1
+ 55 0
s 16046
+ 218 0
s 16048
= 16049 1
s 55
= 219 193
refl 16051
law 16053
subst 16052 55 1 1512 16054
= 16049 193
add0 55
law 16057
refl 16047
law 16059
subst 16056 16046 55 16058 16060
subst 16050 16051 193 16055 16061
addS 55 0
law 16063
subst 16045 16047 193 16062 16064
mulS 51 1
law 16066
subst 16042 16043 193 16065 16067
intro 16068
gen 16069
mp 16034 16040 16070
mp 57 16030 16071
intro 16072
= 9643 1
+ 15708 1
+ 15714 5
= 16076 1
= 16076 13
refl 16075
law 16079
subst 16078 15708 0 15718 16080
subst 16077 2 1 15688 16081
mulS 1 0
law 16083
subst 16074 16075 1 16082 16084
gen 16085
mp 54 16073 16086
intro 16087
* 0 193
= 16089 0
imp 49 16090
all 16091
* 0 0
= 16093 0
ind 49
mul0 0
law 16096
mp 16094 16095 16097
* 0 6
= 16099 1
+ 48 0
+ 15923 0
= 16102 1
add0 48
law 16104
subst 16103 48 0 1512 16105
mulS 0 1
law 16107
subst 16100 16101 0 16106 16108
intro 16109
gen 16110
mp 16092 16098 16111
mp 50 16088 16112
intro 16113
= 113 25
imp 16115 5024
= 128 8
= 127 5
imp 16117 16118
all 16119
spec 40 17 1512
spec 16120 5 16121
spec 16116 1 16122
= 135 1
= 14977 1
spec 14 5 12230
subst 16125 13 8 16126 1512
subst 16124 42 8 16127 15013
mp 36 16123 16128
intro 16129
gen 16130
gen 16131
gen 16132
mp 47 16114 16133
intro 16134
+ 17 193
= 16136 14915
imp 16137 37
imp 38 16138
all 16139
= 12204 12234
imp 16141 104
ind 38
subst 15668 12234 1 12238 1512
subst 4844 12204 1 16144 14934
intro 16145
mp 16142 16143 16146
= 14972 9
inj 25 8
law 16149
+ 112 6
= 16151 1
subst 16152 14915 9 15905 1512
= 1 16151
addS 17 1
law 16155
refl 16136
law 16157
subst 16154 16136 14972 16156 16158
subst 14975 16136 9 16153 16159
mp 16148 16150 16160
mp 36 1512 16161
intro 16162
intro 16163
gen 16164
mp 16140 16147 16165
gen 16166
gen 16167
mp 41 16135 16168
intro 16169
+ 112 18
= 16171 1
+ 15782 5
= 16173 1
+ 9601 1
+ 17 112
+ 16176 1
= 16177 10329
spec 9550 17 9551
spec 16178 1 16179
= 16173 13
spec 4522 5 4523
refl 19
law 16183
subst 16181 18 9601 16182 16184
subst 16174 16175 31 16180 16185
= 1 16173
+ 15782 1
= 16188 10328
spec 4577 5 4578
spec 16189 1 16190
subst 16187 19 20 16191 16184
subst 16172 19 31 16186 16192
gen 16193
gen 16194
gen 16195
mp 35 16170 16196
intro 16197
+ 17 13
+ 135 17
= 1 16200
spec 4577 1 4578
spec 9549 5 16202
refl 26
law 16204
subst 16201 26 16199 16203 16205
= 16171 113
refl 20
law 16208
subst 16207 8 13 9849 16209
subst 16172 16199 26 16206 16210
subst 16174 20 26 16211 16191
gen 16212
gen 16213
gen 16214
mp 30 16198 16215
intro 16216
+ 18 193
+ 17 14915
= 16218 16219
imp 21 16220
all 16221
+ 8 0
+ 5 12234
= 16223 16224
ind 21
+ 18 0
= 16227 1
= 18 25
= 1 12204
refl 12234
law 16231
subst 16230 12234 1 12238 16232
refl 8
law 16234
subst 16229 1 12234 16233 16235
add0 8
law 16237
subst 16228 8 16224 16236 16238
mp 16225 16226 16239
+ 15782 6
= 16241 1
s 19
s 16173
= 16244 1
s 20
s 16171
= 16247 1
+ 17 9
+ 112 15856
= 16250 113
= 1 14929
subst 16252 14915 9 15905 14945
refl 16249
law 16254
subst 16251 9 14915 16253 16255
= 1 16250
addS 17 8
law 16258
subst 16257 16249 16246 16259 16255
subst 16248 16249 16219 16256 16260
= 16244 193
refl 16243
law 16263
subst 16262 19 20 1512 16264
subst 16245 16246 16219 16261 16265
addS 18 1
law 16267
subst 16242 16243 16219 16266 16268
intro 16269
gen 16270
mp 16222 16240 16271
gen 16272
gen 16273
mp 24 16217 16274
intro 16275
= 14915 12176
imp 14 16277
all 16278
= 12234 2
ind 14
+ 0 5
= 1 16282
refl 2
law 16284
subst 16283 2 1 15688 16285
subst 15666 1 2 16286 12238
mp 16280 16281 16287
= 15856 1
s 13
= 1 12179
spec 11 1 1512
spec 10 5 16292
subst 16291 12176 16290 16293 12250
= 15856 193
refl 9
law 16296
subst 16295 8 13 1512 16297
subst 16289 16290 12176 16294 16298
subst 14930 9 12176 16299 15905
intro 16300
gen 16301
mp 16279 16288 16302
gen 16303
mp 16 16276 16304
intro 16305
+ 6 193
s 14915
= 16307 16308
imp 10 16309
all 16310
+ 193 0
= 16312 12235
ind 10
+ 6 0
= 16315 1
subst 14872 1 12234 16233 14891
add0 193
law 16318
subst 16316 193 12235 16317 16319
mp 16313 16314 16320
+ 168 6
= 16322 1
s 7
s 12182
= 16325 1
s 9
s 15856
= 16328 193
refl 16327
law 16330
subst 16329 9 14915 16253 16331
= 16325 193
refl 16324
law 16334
subst 16333 7 9 1512 16335
subst 16326 16327 16308 16332 16336
addS 6 1
law 16338
subst 16323 16324 16308 16337 16339
intro 16340
gen 16341
mp 16311 16321 16342
gen 16343
mp 12 16306 16344
intro 16345
+ 0 193
= 16347 193
imp 3 16348
all 16349
+ 0 0
= 16351 0
ind 3
add0 0
law 16354
mp 16352 16353 16355
+ 0 6
= 16357 1
s 2
s 16282
= 16360 193
refl 16359
law 16362
subst 16361 2 1 1512 16363
addS 0 1
law 16365
subst 16358 16359 193 16364 16366
intro 16367
gen 16368
mp 16350 16356 16369
mp 4 16346 16370"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
