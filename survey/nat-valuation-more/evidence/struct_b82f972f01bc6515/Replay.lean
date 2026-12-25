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
v n1
= 6 1
imp 7 4
s 2
v n0
+ 9 10
* 2 6
s 12
= 11 13
imp 14 4
all 15
imp 16 4
* 10 13
+ 18 2
= 0 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 17 24
imp 25 4
s 0
+ 27 10
v n6
= 28 29
imp 30 4
all 31
imp 32 4
s 6
+ 34 10
v n3
* 27 36
s 37
= 35 38
imp 39 4
all 40
imp 41 4
v n4
* 10 38
+ 44 6
= 43 45
imp 46 4
all 47
imp 48 4
imp 49 4
imp 42 50
imp 51 4
v n8
* 6 53
s 54
+ 55 10
s 27
* 57 36
s 58
= 56 59
imp 60 4
all 61
imp 62 4
* 10 59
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
+ 77 10
s 43
* 79 6
s 80
= 78 81
imp 82 4
all 83
imp 84 4
* 10 81
+ 86 36
= 0 87
imp 88 4
all 89
imp 90 4
imp 91 4
imp 85 92
imp 93 4
imp 94 4
imp 76 95
imp 96 4
imp 97 4
imp 26 98
imp 99 4
imp 100 4
all 101
imp 102 4
imp 103 4
all 104
imp 105 4
* 6 10
= 107 36
imp 108 4
all 109
imp 110 4
imp 106 111
all 112
v n5
+ 114 10
= 115 2
imp 116 4
all 117
imp 118 4
imp 119 7
= 36 1
imp 121 7
v n7
= 28 123
imp 124 4
all 125
imp 126 4
v n10
* 6 128
s 129
+ 130 10
= 131 59
imp 132 4
all 133
imp 134 4
+ 64 129
= 43 136
imp 137 4
all 138
imp 139 4
imp 140 4
imp 135 141
imp 142 4
imp 52 143
imp 127 144
all 145
all 146
s 114
* 148 6
s 149
= 78 150
imp 151 4
all 152
imp 153 4
* 10 150
+ 155 36
= 0 156
imp 157 4
all 158
imp 159 4
imp 160 4
imp 154 161
imp 162 4
imp 163 4
imp 147 164
imp 165 4
imp 166 4
imp 26 167
imp 168 4
imp 169 4
all 170
imp 171 4
imp 172 4
all 173
imp 174 4
* 10 6
= 176 43
imp 177 4
imp 175 178
imp 179 4
imp 180 4
all 181
imp 182 4
= 11 114
imp 184 4
all 185
imp 186 4
imp 121 4
* 114 10
= 189 6
imp 190 4
all 191
imp 192 4
imp 193 4
imp 188 194
imp 187 195
imp 196 4
imp 183 197
imp 198 4
imp 199 4
imp 122 200
imp 201 4
imp 202 4
imp 120 203
imp 204 4
imp 205 4
all 206
imp 207 4
+ 0 10
= 209 6
imp 210 4
all 211
imp 212 4
imp 208 213
all 214
imp 113 215
imp 215 113
imp 217 4
imp 216 218
imp 219 4
imp 8 220
imp 5 221
all 222
all 223
all 224"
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
= 17 51
imp 1558 89
imp 1559 1504
all 1560
all 1561
all 1562
imp 1405 89
= 117 51
imp 1565 89
imp 1214 361
all 1567
+ 589 1
= 1569 51
imp 1570 89
all 1571
imp 1572 89
imp 1573 1405
v n11
* 5 1575
s 1576
+ 1577 1
= 1578 278
imp 1579 89
all 1580
imp 1581 89
+ 283 1576
= 132 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1582 1588
imp 1589 89
imp 271 1590
imp 1001 1591
all 1592
all 1593
imp 1594 1036
imp 1595 89
imp 1596 89
imp 252 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 1408
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
= 237 589
imp 1611 89
all 1612
imp 1613 89
* 589 1
= 1615 5
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1224 1620
imp 1614 1621
imp 1622 89
imp 1610 1623
imp 1624 89
imp 1625 89
imp 1407 1626
imp 1627 89
imp 1628 89
imp 1574 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 126
all 1635
imp 1568 1636
imp 1636 1568
imp 1638 89
imp 1637 1639
imp 1640 89
imp 197 1641
imp 1566 1642
= 132 51
imp 1644 89
imp 1269 361
all 1646
+ 596 1
= 1648 51
imp 1649 89
all 1650
imp 1651 89
imp 1652 1405
v n12
* 5 1654
s 1655
+ 1656 1
= 1657 278
imp 1658 89
all 1659
imp 1660 89
+ 283 1655
= 132 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1661 1667
imp 1668 89
imp 271 1669
imp 1001 1670
all 1671
all 1672
imp 1673 1036
imp 1674 89
imp 1675 89
imp 252 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 1408
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
= 237 596
imp 1690 89
all 1691
imp 1692 89
* 596 1
= 1694 5
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1224 1699
imp 1693 1700
imp 1701 89
imp 1689 1702
imp 1703 89
imp 1704 89
imp 1407 1705
imp 1706 89
imp 1707 89
imp 1653 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 126
all 1714
imp 1647 1715
imp 1715 1647
imp 1717 89
imp 1716 1718
imp 1719 89
imp 197 1720
imp 1645 1721
all 1722
hyp
spec 1562 17 1724
spec 1723 1 1725
spec 1643 5 1726
mp 1559 1727 1724
mp 1564 1728 1724
intro 1729
intro 1730
gen 1731
gen 1732
gen 1733
intro 1734
imp 1173 1357
imp 1736 89
imp 1737 89
imp 252 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 361
all 1747
imp 1634 712
all 1749
imp 1748 1750
imp 1750 1748
imp 1752 89
imp 1751 1753
imp 1754 89
imp 197 1755
imp 1417 1756
imp 1238 1721
all 1758
spec 1507 17 1724
spec 1759 5 1760
spec 1757 1 1761
= 51 17
imp 1763 89
= 51 1
imp 1765 89
= 237 5
imp 1767 89
all 1768
imp 1769 89
imp 1766 1770
imp 322 1771
spec 215 51 1724
spec 1772 17 1773
= 0 17
imp 1775 89
= 2 117
imp 1777 89
all 1778
imp 1779 89
= 0 1
imp 1781 89
imp 1782 322
imp 102 1783
spec 215 0 1724
spec 1784 17 1785
spec 102 17 1724
mp 1780 1786 1787
refl 0
law 1789
subst 196 0 17 1724 1790
mp 1223 1724 1791
intro 1792
mp 1776 1788 1793
mp 570 1774 1794
refl 51
law 1796
subst 970 51 17 1724 1797
mp 1558 1724 1798
intro 1799
mp 1764 1795 1800
mp 1474 1762 1801
mp 197 1802 1724
mp 1503 1724 1803
intro 1804
= 17 198
imp 1806 89
all 1807
spec 203 5 1724
mp 1564 1809 1724
imp 1746 89
all 1811
imp 760 1255
all 1813
all 1814
imp 1815 854
imp 1816 89
imp 1817 89
imp 252 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
spec 912 117 1724
spec 1829 17 1830
= 48 117
imp 1832 89
all 1833
imp 1834 89
spec 1513 17 1724
= 174 1286
imp 1837 89
all 1838
imp 1839 89
imp 1840 1530
all 1841
all 1842
s 640
* 1844 5
s 1845
= 742 1846
imp 1847 89
all 1848
imp 1849 89
* 1 1846
+ 1851 117
= 17 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
imp 1859 89
imp 1843 1860
imp 1861 89
imp 1862 89
imp 252 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 196
spec 1546 5 1724
spec 1872 1 1873
imp 1840 292
all 1875
all 1876
= 639 1846
imp 1878 89
all 1879
imp 1880 89
+ 1851 132
= 17 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1881 1887
imp 1888 89
imp 1889 89
imp 1877 1890
imp 1891 89
imp 1892 89
imp 252 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 588 1255
all 1902
all 1903
* 376 5
s 1905
= 639 1906
imp 1907 89
all 1908
imp 1909 89
* 1 1906
+ 1911 132
= 17 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
imp 1919 89
imp 1904 1920
imp 1921 89
imp 1922 89
imp 252 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
subst 1931 117 6 1724 1724
subst 1901 132 0 1724 1932
mp 1544 1874 1933
spec 1314 1 1724
mp 1746 1935 1724
subst 574 1 0 1934 1936
mp 1835 1836 1937
mp 1223 1724 1938
mp 89 1724 1939
intro 1940
gen 1941
mp 1812 1831 1942
intro 1943
dne 1944
mp 89 1724 1945
intro 1946
gen 1947
mp 1808 1810 1948
intro 1949
dne 1950
intro 1951
dne 1952
intro 1953
mp 1499 1724 1954
imp 1496 89
all 1956
imp 1634 89
all 1958
imp 1959 89
spec 1469 17 1724
spec 1960 1 1961
= 133 0
imp 1963 89
all 1964
imp 1965 89
spec 1551 117 1724
= 1334 5
imp 1968 89
all 1969
imp 1970 89
imp 1573 1223
imp 1170 1591
all 1973
all 1974
imp 1975 1357
imp 1976 89
imp 1977 89
imp 252 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
= 64 132
imp 1987 89
imp 1986 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1377 1620
imp 1614 1994
imp 1995 89
imp 1993 1996
imp 1997 89
imp 1998 89
imp 1341 1999
imp 2000 89
imp 2001 89
imp 1972 2002
imp 2003 89
imp 2004 1972
= 132 0
imp 2006 1405
= 64 272
imp 2008 89
imp 1684 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2006 89
imp 2015 1699
imp 1693 2016
imp 2017 89
imp 2014 2018
imp 2019 89
imp 2020 89
imp 2007 2021
imp 2022 89
imp 2023 89
imp 1653 2024
imp 2025 89
imp 2026 1653
all 2027
+ 767 1
= 2029 51
imp 2030 89
all 2031
imp 2032 89
imp 2033 1405
v n13
* 5 2035
s 2036
+ 2037 1
= 2038 278
imp 2039 89
all 2040
imp 2041 89
+ 283 2036
= 132 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2042 2048
imp 2049 89
imp 271 2050
imp 1001 2051
all 2052
all 2053
imp 2054 1036
imp 2055 89
imp 2056 89
imp 252 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 1408
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
= 237 767
imp 2071 89
all 2072
imp 2073 89
* 767 1
= 2075 5
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 1224 2080
imp 2074 2081
imp 2082 89
imp 2070 2083
imp 2084 89
imp 2085 89
imp 1407 2086
imp 2087 89
imp 2088 89
imp 2034 2089
imp 2090 89
imp 2091 2034
all 2092
all 2093
spec 1556 132 1724
spec 2094 17 2095
spec 2028 5 2096
spec 2005 1 2097
mp 1493 2098 1724
= 8 51
imp 2100 89
all 2101
imp 2102 89
= 1 272
refl 132
law 2105
subst 2104 132 0 1724 2106
spec 102 51 1724
subst 2103 0 132 2107 2108
mp 1338 2099 2109
imp 2004 89
all 2111
imp 2112 89
imp 2026 89
all 2114
imp 2115 89
imp 2116 1971
spec 2117 5 1724
spec 2111 1 1724
mp 1493 2119 1724
intro 2120
mp 2113 2118 2121
subst 1971 5 0 2110 2122
mp 1966 1967 2123
mp 1340 1724 2124
mp 89 1724 2125
intro 2126
gen 2127
mp 1495 1724 2128
intro 2129
dne 2130
mp 89 1724 2131
intro 2132
gen 2133
mp 1957 1962 2134
intro 2135
dne 2136
intro 2137
dne 2138
intro 2139
mp 1500 1955 2140
intro 2141
mp 1503 1724 2142
intro 2143
= 1 117
refl 17
law 2146
subst 2145 17 0 1724 2147
spec 102 1 1724
subst 209 0 17 2148 2149
intro 2150
gen 2151
intro 2152
mp 1499 1724 2153
= 1 5
imp 256 1017
all 2156
all 2157
imp 2158 958
imp 2159 89
imp 2160 89
imp 252 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 256 1105
all 2170
all 2171
imp 2172 958
imp 2173 89
imp 2174 89
imp 252 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 970
spec 972 117 1724
spec 2184 1 2185
imp 588 1105
all 2187
all 2188
imp 2189 1920
imp 2190 89
imp 2191 89
imp 252 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
subst 2200 17 0 1724 1724
mp 2169 2186 2201
refl 1
law 2203
subst 2155 1 51 2202 2204
spec 92 5 1724
subst 493 51 1 2205 2206
intro 2207
gen 2208
intro 2209
mp 1500 2154 2210
intro 2211
mp 1503 1724 2212
intro 2213
mp 1564 2144 2214
intro 2215
dne 2216
mp 1503 1724 2217
intro 2218
mp 1224 1805 2219
intro 2220
dne 2221
intro 2222
intro 2223
gen 2224
gen 2225
gen 2226
mp 1563 1735 2227
intro 2228
mp 1404 1724 1724
intro 2230
mp 1425 1724 1724
intro 2232
intro 2233
mp 1427 1724 2234
intro 2235
dne 2236
mp 1425 2231 2237
intro 2238
mp 1413 1724 1724
intro 2240
intro 2241
mp 1427 1724 2242
intro 2243
dne 2244
mp 1413 2239 2245
intro 2246
mp 1428 1724 1724
intro 2248
intro 2249
mp 1430 1724 2250
intro 2251
dne 2252
mp 1428 2247 2253
intro 2254
mp 1407 1724 1724
intro 2256
intro 2257
mp 1430 1724 2258
intro 2259
dne 2260
mp 1407 2255 2261
intro 2262
mp 1431 1724 1724
intro 2264
intro 2265
mp 1433 1724 2266
intro 2267
dne 2268
mp 1431 2263 2269
intro 2270
mp 1406 1724 1724
intro 2272
intro 2273
mp 1433 1724 2274
intro 2275
dne 2276
mp 1406 2271 2277
intro 2278
mp 1434 2279 1724
intro 2280
intro 2281
gen 2282
gen 2283
gen 2284
gen 2285
mp 1557 2229 2286
intro 2287
spec 219 1 1724
spec 218 0 2289
mp 1550 2290 1724
mp 102 2291 2149
intro 2292
gen 2293
mp 1552 2288 2294
intro 2295
imp 1001 1530
all 2297
all 2298
imp 2299 1036
imp 2300 89
imp 2301 89
imp 252 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
* 1 0
= 5 2311
imp 2312 89
imp 2310 2313
imp 2314 89
imp 2315 89
all 2316
imp 1170 1530
all 2318
all 2319
imp 2320 1357
imp 2321 89
imp 2322 89
imp 252 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 2313
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 1871 2336
imp 2317 89
imp 1544 2338
all 2339
spec 1058 0 1724
spec 2340 5 2341
spec 2337 1 2342
mp 1544 2343 1724
= 17 1
mul0 1
law 2346
subst 2345 2311 0 2347 1724
intro 2348
mp 2312 1724 1724
intro 2350
intro 2351
mp 2314 1724 2352
intro 2353
dne 2354
mp 2312 2349 2355
intro 2356
mp 2310 1724 1724
intro 2358
intro 2359
mp 2314 1724 2360
intro 2361
dne 2362
mp 2310 2357 2363
intro 2364
mp 2315 2365 1724
mp 1405 1724 2366
intro 2367
gen 2368
mp 2317 2344 2369
intro 2370
dne 2371
intro 2372
gen 2373
gen 2374
mp 1547 2296 2375
intro 2376
spec 49 1 1724
* 0 5
= 1 2379
refl 48
law 2381
subst 2380 48 5 1724 2382
subst 2345 48 0 2378 2383
mp 1405 1724 2384
intro 2385
gen 2386
mp 1511 1724 2387
intro 2388
dne 2389
intro 2390
gen 2391
mp 1514 2377 2392
intro 2393
imp 1986 1987
all 2395
= 174 1239
imp 2397 89
all 2398
imp 2399 89
imp 2400 1591
all 2401
all 2402
s 767
* 2404 5
s 2405
= 742 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 117
= 17 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
imp 2419 89
imp 2403 2420
imp 2421 89
imp 2422 89
imp 252 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 445
all 2432
= 1334 117
imp 2434 89
all 2435
imp 2436 89
imp 2433 2437
imp 2437 2433
imp 2439 89
imp 2438 2440
imp 2441 89
imp 1620 2442
imp 2396 2443
imp 1377 2444
imp 1614 2445
imp 1684 2008
all 2447
= 174 1575
imp 2449 89
all 2450
imp 2451 89
imp 2452 1670
all 2453
all 2454
s 800
* 2456 5
s 2457
= 742 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 117
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 89
imp 2455 2472
imp 2473 89
imp 2474 89
imp 252 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 59 589
imp 2484 89
all 2485
imp 2486 89
imp 2483 2487
all 2488
= 1569 17
imp 2490 89
all 2491
imp 2492 89
imp 2489 2493
imp 2493 2489
imp 2495 89
imp 2494 2496
imp 2497 89
imp 1699 2498
imp 2448 2499
imp 2015 2500
imp 1693 2501
all 2502
imp 2065 1270
all 2504
= 174 1654
imp 2506 89
all 2507
imp 2508 89
imp 2509 2051
all 2510
all 2511
s 1239
* 2513 5
s 2514
= 742 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 117
= 17 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
imp 2528 89
imp 2512 2529
imp 2530 89
imp 2531 89
imp 252 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 574
all 2541
= 1648 17
imp 2543 89
all 2544
imp 2545 89
imp 2542 2546
imp 2546 2542
imp 2548 89
imp 2547 2549
imp 2550 89
imp 2080 2551
imp 2505 2552
imp 1224 2553
imp 2074 2554
all 2555
all 2556
= 237 800
imp 2558 89
all 2559
imp 2560 89
v n14
* 5 2562
s 2563
+ 2564 1
= 2565 278
imp 2566 89
all 2567
imp 2568 89
+ 283 2563
= 132 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 271 2577
imp 1001 2578
all 2579
all 2580
imp 2581 1036
imp 2582 89
imp 2583 89
imp 252 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 1270
all 2593
* 800 1
= 2595 5
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 1282 2578
all 2601
all 2602
imp 2603 1302
imp 2604 89
imp 2605 89
imp 252 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 574
all 2615
imp 2616 1319
imp 1319 2616
imp 2618 89
imp 2617 2619
imp 2620 89
imp 2600 2621
imp 2594 2622
imp 1224 2623
imp 2561 2624
all 2625
all 2626
all 2627
spec 1332 132 1724
spec 2628 117 2629
spec 2557 17 2630
spec 2503 5 2631
spec 2446 1 2632
mp 1238 2633 1724
mp 1224 2634 1724
imp 2004 2396
imp 2026 2448
all 2637
imp 2091 2505
all 2639
all 2640
spec 1439 132 1724
spec 2641 17 2642
spec 2638 5 2643
spec 2636 1 2644
mp 1493 2645 1724
mp 1272 2635 2646
imp 2004 1995
imp 2026 2017
all 2649
imp 2091 2082
all 2651
all 2652
spec 1444 132 1724
spec 2653 17 2654
spec 2650 5 2655
spec 2648 1 2656
mp 1493 2657 1724
mp 1238 2658 1724
mp 1224 2659 1724
mp 1278 2647 2660
mp 1320 1724 1724
intro 2662
intro 2663
mp 1323 2661 2664
intro 2665
dne 2666
mp 1315 2667 1724
mp 1319 1724 2668
intro 2669
gen 2670
mp 1495 1724 2671
intro 2672
dne 2673
intro 2674
gen 2675
intro 2676
mp 1499 1724 2677
imp 1746 493
all 2679
mp 1321 1724 1724
intro 2681
intro 2682
mp 1323 2661 2683
intro 2684
dne 2685
mp 1319 2686 2122
mp 1315 1724 2687
intro 2688
gen 2689
mp 1495 1724 2690
intro 2691
dne 2692
mp 2680 1724 2693
intro 2694
gen 2695
mp 1957 1962 2696
intro 2697
dne 2698
intro 2699
mp 1500 2678 2700
intro 2701
intro 2702
intro 2703
gen 2704
gen 2705
gen 2706
mp 1508 2394 2707
intro 2708
imp 1957 89
imp 456 2710
all 2711
all 2712
= 7 6
imp 2714 89
all 2715
imp 2716 89
= 7 173
imp 2718 89
all 2719
imp 2720 89
imp 2721 2710
imp 456 1960
all 2723
spec 2724 198 1724
spec 2722 1 2725
spec 97 198 1724
mp 2717 2726 2727
gen 2728
intro 2729
all 2722
imp 2712 2731
all 2732
= 7 0
imp 2734 89
all 2735
imp 2736 89
imp 2737 1468
all 2738
ind 2712
spec 186 1 1724
imp 102 191
imp 256 2742
= 742 17
imp 2744 89
all 2745
imp 2746 89
= 742 5
imp 2748 89
all 2749
imp 2750 89
imp 113 2751
imp 2747 2752
all 2753
spec 130 198 1724
spec 2754 0 2755
spec 2743 1 2756
mp 2737 2757 1724
mp 102 2758 2149
mp 185 2741 2759
intro 2760
dne 2761
intro 2762
gen 2763
mp 2739 2740 2764
= 118 51
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 921 89
= 0 0
imp 1404 2772
imp 1405 2772
= 64 17
imp 2775 89
imp 2183 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 1564 1423
imp 1417 2782
imp 2783 89
imp 2781 2784
imp 2785 89
imp 2786 89
imp 2774 2787
imp 2788 89
imp 2789 89
imp 2773 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
spec 1956 0 1724
imp 2769 2772
imp 196 2772
= 64 5
imp 2799 89
imp 2169 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 197 2771
imp 1474 2806
imp 2807 89
imp 2805 2808
imp 2809 89
imp 2810 89
imp 2798 2811
imp 2812 89
imp 2813 89
imp 2797 2814
imp 2815 89
spec 2793 1 1724
intro 1790
mp 2797 1724 2818
mp 2798 1724 2818
imp 256 850
all 2821
all 2822
imp 2823 296
imp 2824 89
imp 2825 89
imp 252 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 56 89
imp 2834 2835
imp 2836 89
spec 2803 51 1724
spec 307 17 1724
mp 2834 1724 2839
spec 56 1 1724
mp 56 2840 2841
intro 2842
mp 2837 2838 2843
intro 2844
mp 2805 1724 2845
intro 1724
intro 2847
mp 2807 2846 2848
intro 2849
mp 2810 2820 2850
intro 2851
mp 2813 2819 2852
intro 2853
mp 2816 2817 2854
intro 2855
mp 2795 2796 2856
intro 2857
mp 2710 1724 2858
intro 2859
imp 1340 1405
imp 1605 1988
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 1996
imp 2867 89
imp 2868 89
imp 2861 2869
imp 2870 89
imp 2871 89
imp 1574 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 1713 89
all 2881
imp 2882 89
imp 500 2883
spec 2884 1 1724
+ 239 1
= 2886 17
imp 2887 89
all 2888
imp 2889 89
= 7 239
imp 2891 89
all 2892
imp 2893 89
* 51 17
s 2895
= 174 2896
imp 2897 89
all 2898
imp 2899 89
+ 2896 1
= 2901 5
imp 2902 89
all 2903
imp 2904 89
imp 2905 191
imp 2900 2906
s 55
spec 2754 2908 2755
spec 2907 5 2909
= 198 2908
= 6 1
imp 2912 191
spec 115 198 1724
spec 2913 2908 2914
= 1 239
= 239 1
+ 1 51
spec 15 1 1724
spec 14 51 2919
+ 5 51
= 1 2921
= 2921 1
+ 1 0
s 2924
+ 5 0
s 2926
= 2927 198
add0 1
law 2929
refl 2925
law 2931
subst 2928 2924 1 2930 2932
addS 1 0
law 2934
subst 2923 2925 198 2933 2935
refl 2918
law 2937
subst 2922 2918 198 2936 2938
= 239 198
refl 2908
law 2941
subst 2940 55 1 2841 2942
subst 2917 198 2918 2939 2943
subst 2917 2918 309 2920 2944
subst 2916 2908 309 2945 2942
subst 2912 2918 309 2920 2939
subst 2912 309 2908 2946 2947
mp 2911 2915 2948
mp 2894 2910 2949
* 132 5
+ 2951 1
= 2952 17
imp 2953 89
all 2954
imp 2955 89
= 2886 2951
imp 2957 89
all 2958
imp 2959 89
* 272 17
= 2901 2961
imp 2962 89
all 2963
imp 2964 89
+ 2961 1
= 2966 5
imp 2967 89
all 2968
imp 2969 89
imp 2970 2905
imp 2965 2971
* 51 117
s 2973
+ 2974 1
= 2975 17
imp 2976 89
all 2977
imp 2978 89
= 2975 5
imp 2980 89
all 2981
imp 2982 89
imp 113 2983
imp 2979 2984
all 2985
spec 130 2908 1724
spec 2986 331 2987
spec 2972 5 2988
* 272 5
= 2901 2990
imp 2991 89
all 2992
imp 2993 89
imp 113 2994
imp 318 2995
imp 1238 2996
* 589 5
= 2901 2998
imp 2999 89
all 3000
imp 3001 89
imp 113 3002
imp 318 3003
imp 1614 3004
all 3005
= 2901 153
imp 3007 89
all 3008
imp 3009 89
imp 113 3010
imp 318 3011
imp 1474 3012
all 3013
all 3014
spec 1461 51 1724
spec 3015 117 3016
spec 3006 1 3017
spec 2997 1 3018
imp 1404 89
imp 1971 89
= 7 272
imp 3022 89
all 3023
imp 3024 89
imp 3021 3025
spec 636 117 1724
spec 3026 51 3027
mp 3020 3028 1724
mp 1417 3019 3029
spec 1784 1 1785
mp 102 3031 2149
= 1418 0
subst 2155 1 0 1724 2204
mul0 117
law 3035
subst 3033 0 1 3034 3036
= 1 2951
refl 331
law 3039
subst 3038 331 5 1724 3040
subst 2345 331 0 3037 3041
mp 1405 1724 3042
intro 3043
subst 196 0 1 1724 1790
mp 196 3044 3045
intro 3046
mp 1782 3032 3047
mp 322 3030 3048
spec 97 1 1724
mp 97 3049 3050
mp 2960 2989 3051
= 2951 1
imp 3053 2970
spec 115 331 1724
spec 3054 5 3055
mp 918 3056 1724
mp 2956 3052 3057
mp 2890 2950 3058
mp 456 2885 3059
imp 2116 89
all 3061
imp 3062 89
= 272 0
imp 3064 1405
= 64 589
imp 3066 89
imp 2065 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3064 89
imp 3073 2080
imp 2074 3074
imp 3075 89
imp 3072 3076
imp 3077 89
imp 3078 89
imp 3065 3079
imp 3080 89
imp 3081 89
imp 2034 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
+ 800 1
= 3091 51
imp 3092 89
all 3093
imp 3094 89
imp 3095 1405
= 589 0
imp 3097 1405
= 64 596
imp 3099 89
imp 2592 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3097 89
imp 3106 2600
imp 2561 3107
imp 3108 89
imp 3105 3109
imp 3110 89
imp 3111 89
imp 3098 3112
imp 3113 89
imp 3114 89
imp 3096 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
= 376 0
imp 2033 3124
imp 3064 3124
= 174 2456
imp 3127 89
all 3128
imp 3129 89
imp 3130 2051
all 3131
all 3132
s 1286
* 3134 5
s 3135
= 742 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 117
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
imp 3149 89
imp 3133 3150
imp 3151 89
imp 3152 89
imp 252 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 3067
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 3076
imp 3167 89
imp 3168 89
imp 3126 3169
imp 3170 89
imp 3171 89
imp 3125 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
spec 3121 173 1724
= 173 0
imp 1652 3179
imp 2006 3179
= 174 2404
imp 3182 89
all 3183
imp 3184 89
imp 3185 1670
all 3186
all 3187
s 866
* 3189 5
s 3190
= 742 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 117
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 89
imp 3188 3205
imp 3206 89
imp 3207 89
imp 252 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
= 1369 272
imp 3217 89
imp 3216 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 1694 17
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 2015 3228
imp 1693 3229
imp 3230 89
imp 3223 3231
imp 3232 89
imp 3233 89
imp 3181 3234
imp 3235 89
imp 3236 89
imp 3180 3237
imp 3238 89
spec 3175 5 1724
mp 1652 1724 1724
intro 3241
dne 3242
intro 3243
mp 3180 1724 3244
mp 2006 1724 1724
intro 3246
dne 3247
intro 3248
mp 3181 1724 3249
imp 1840 1591
all 3251
all 3252
* 117 800
s 3254
+ 3255 1
= 3256 1846
imp 3257 89
all 3258
imp 3259 89
+ 1851 3254
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3260 3266
imp 3267 89
imp 3268 89
imp 3253 3269
imp 3270 89
imp 3271 89
imp 252 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
* 1 589
* 3281 5
= 3282 132
imp 3283 89
imp 3280 3284
imp 3285 89
spec 3221 3281 1724
imp 1170 1670
all 3288
all 3289
imp 3290 1357
imp 3291 89
imp 3292 89
imp 252 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
* 117 1239
s 3302
+ 3303 1
= 3304 3191
imp 3305 89
all 3306
imp 3307 89
+ 3196 3302
= 17 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3308 3314
imp 3315 89
imp 3316 89
imp 3188 3317
imp 3318 89
imp 3319 89
imp 252 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3301 3328
imp 760 2051
all 3330
all 3331
imp 3332 854
imp 3333 89
imp 3334 89
imp 252 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 870 2051
all 3344
all 3345
* 117 1575
s 3347
+ 3348 1
= 3349 879
imp 3350 89
all 3351
imp 3352 89
+ 884 3347
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
imp 3346 3362
imp 3363 89
imp 3364 89
imp 252 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3343 3373
all 3374
spec 907 589 1724
spec 3375 17 3376
spec 3329 1 3377
mp 1605 3378 1724
mp 3280 1724 3379
* 835 17
= 3381 1
* 589 64
* 5 17
* 596 3384
= 3385 1
* 589 117
= 3385 1694
refl 3383
law 3389
subst 3388 64 117 1724 3390
subst 3386 3387 132 1724 3391
* 1 927
= 1 3385
* 1 2998
* 596 17
* 5 3396
= 3397 59
* 1 596
= 1694 3399
spec 66 589 1724
spec 3400 5 3401
refl 3395
law 3403
subst 3398 2998 927 3402 3404
* 835 1
* 5 1694
= 3406 3407
spec 86 1 1724
spec 85 589 3409
spec 3408 5 3410
* 1615 5
* 596 5
* 3413 17
= 3414 1369
spec 3400 1 3401
refl 3412
law 3417
subst 3415 1615 3281 3416 3418
= 1 3414
* 3413 1
* 596 59
= 3421 3422
* 767 5
* 3424 1
* 767 59
= 3425 3426
all 3427
spec 86 589 1724
spec 3428 1 3429
spec 3423 5 3430
subst 3420 3412 3383 3431 3418
subst 3386 3412 3282 3419 3432
subst 3386 3282 3395 3411 3433
subst 3386 3395 3393 3405 3434
subst 3394 3383 3393 3435 3390
subst 3382 3395 3393 3405 3411
subst 3382 3393 3383 3436 3437
subst 3382 3383 132 3392 3438
mp 3283 3380 3439
intro 3440
mp 3286 3287 3441
intro 3442
mp 3223 1724 3443
mp 1693 1724 1724
= 272 1
= 1694 0
= 1 132
refl 117
law 3449
subst 3448 117 0 1724 3450
mul0 589
law 3452
subst 3447 0 117 3451 3453
* 596 132
= 1 3455
refl 3387
law 3457
subst 3456 3387 132 1724 3458
subst 3446 3387 0 3454 3459
mp 2006 1724 3460
intro 3461
mp 1377 3445 3462
intro 3463
intro 3464
mp 3230 3444 3465
intro 3466
mp 3233 3250 3467
intro 3468
mp 3236 3245 3469
intro 3470
mp 3239 3240 3471
intro 3472
mp 3177 3178 3473
intro 3474
intro 3475
mp 1270 1724 1724
intro 3477
intro 3478
mp 1606 1724 3479
intro 3480
dne 3481
mp 1270 3476 3482
intro 3483
mp 1605 1724 1724
intro 3485
intro 3486
mp 1606 1724 3487
intro 3488
dne 3489
mp 1605 3484 3490
intro 3491
mp 1607 3492 1724
mp 3123 1724 3493
intro 3494
gen 3495
mp 1609 1724 3496
intro 3497
dne 3498
intro 3499
mp 1622 1724 1724
intro 3501
intro 3502
mp 1624 1724 3503
intro 3504
dne 3505
mp 1622 3500 3506
intro 3507
mp 1610 1724 1724
intro 3509
intro 3510
mp 1624 1724 3511
intro 3512
dne 3513
mp 1610 3508 3514
intro 3515
mp 1625 1724 1724
intro 3517
intro 3518
mp 1627 1724 3519
intro 3520
dne 3521
mp 1625 3516 3522
intro 3523
mp 1627 1724 2258
intro 3525
dne 3526
mp 1407 3524 3527
intro 3528
mp 1628 1724 1724
intro 3530
intro 3531
mp 1630 1724 3532
intro 3533
dne 3534
mp 1628 3529 3535
intro 3536
mp 1574 1724 1724
intro 3538
intro 3539
mp 1630 1724 3540
intro 3541
dne 3542
mp 1574 3537 3543
intro 3544
mp 1631 3545 1724
mp 3090 1724 3546
intro 3547
gen 3548
mp 1633 1724 3549
intro 3550
dne 3551
mp 3063 1724 3552
intro 3553
gen 3554
mp 1959 3060 3555
intro 3556
dne 3557
mp 2880 1724 3558
intro 3559
gen 3560
mp 920 1724 3561
intro 3562
dne 3563
mp 2710 1724 3564
intro 3565
mp 2771 2860 3566
intro 3567
dne 3568
mp 2710 1724 3569
intro 3570
mp 196 1724 1724
intro 3572
dne 3573
intro 3574
intro 3575
mp 2807 2846 3576
intro 3577
mp 2810 2820 3578
intro 3579
mp 2813 2819 3580
intro 3581
mp 2816 2817 3582
intro 3583
mp 2795 2796 3584
intro 3585
mp 2710 1724 3586
intro 3587
mp 197 3571 3588
intro 3589
dne 3590
mp 2710 1724 3591
intro 3592
= 237 51
imp 3594 89
all 3595
imp 3596 89
spec 186 51 1724
imp 712 1770
imp 1417 3599
= 237 17
imp 3601 89
all 3602
imp 3603 89
imp 113 1770
imp 3604 3605
all 3606
spec 130 236 1724
spec 3607 17 3608
spec 3600 51 3609
mp 1474 3610 1724
mp 2769 3611 1724
mp 3597 3598 3612
intro 3613
dne 3614
intro 3615
intro 3616
mp 2807 2846 3617
intro 3618
mp 2810 2820 3619
intro 3620
mp 2813 2819 3621
intro 3622
mp 2816 2817 3623
intro 3624
mp 2795 2796 3625
intro 3626
mp 2710 1724 3627
intro 3628
mp 2770 3593 3629
intro 3630
dne 3631
intro 3632
= 7 132
imp 3634 89
all 3635
imp 3636 89
imp 3637 2883
spec 3638 1 1724
imp 126 191
imp 817 3640
spec 2754 5 2755
spec 3641 17 3642
mp 456 3643 1724
= 742 6
imp 3645 89
all 3646
imp 3647 89
imp 3648 126
spec 345 5 1724
spec 3649 17 3650
mp 663 3651 1724
mp 452 3644 3652
mp 500 3639 3653
intro 3654
gen 3655
mp 2724 3633 3656
intro 3657
gen 3658
intro 3659
gen 3660
mp 2733 2765 3661
mp 2713 2730 3662
gen 3663
mp 1470 2709 3664
intro 3665
* 638 17
+ 3667 1
= 3668 153
imp 3669 89
all 3670
imp 3671 89
= 1451 3667
imp 3673 89
all 3674
imp 3675 89
* 640 117
= 1130 3677
imp 3678 89
all 3679
imp 3680 89
+ 3677 1
= 3682 5
imp 3683 89
all 3684
imp 3685 89
= 1130 5
imp 3687 89
all 3688
imp 3689 89
imp 3686 3690
imp 3681 3691
* 589 132
s 3693
+ 3694 1
= 3695 17
imp 3696 89
all 3697
imp 3698 89
= 3695 5
imp 3700 89
all 3701
imp 3702 89
imp 113 3703
imp 3699 3704
all 3705
s 153
spec 130 3707 1724
spec 3706 1905 3708
spec 3692 70 3709
+ 151 51
+ 3711 1
= 3712 3667
imp 3713 89
all 3714
imp 3715 89
= 1451 3711
imp 3717 89
all 3718
imp 3719 89
+ 1128 51
= 1130 3721
imp 3722 89
all 3723
imp 3724 89
+ 3721 1
= 3726 5
imp 3727 89
all 3728
imp 3729 89
imp 3730 3690
imp 3725 3731
+ 153 51
spec 3706 3733 3708
spec 3732 1905 3734
= 3707 3733
= 1450 1
imp 3737 3690
spec 115 3707 1724
spec 3738 3733 3739
* 5 117
+ 51 3741
= 1 3711
= 3711 1
+ 3741 51
* 17 132
+ 3746 1
+ 1 3746
= 3747 3748
spec 15 3741 1724
spec 3749 51 3750
= 3711 2918
* 1 132
= 1418 3753
spec 66 117 1724
spec 3754 5 3755
refl 3733
law 3757
subst 3752 153 3741 3756 3758
subst 3744 3745 3742 3751 3759
subst 3743 3733 3742 3760 3758
s 3741
+ 3746 51
= 1 3763
= 3763 1
+ 3741 0
s 3766
+ 3746 0
s 3768
= 3769 198
add0 3741
law 3771
refl 3767
law 3773
subst 3770 3766 3741 3772 3774
addS 3741 0
law 3776
subst 3765 3767 3762 3775 3777
refl 3745
law 3779
subst 3764 3745 3762 3778 3780
= 1450 198
refl 3707
law 3783
subst 3782 153 3741 3756 3784
subst 3737 3762 3745 3781 3785
subst 3737 3745 3742 3751 3786
subst 3737 3742 3733 3761 3787
mp 3736 3740 3788
mp 3720 3735 3789
+ 151 17
+ 3791 1
= 3792 3667
imp 3793 89
all 3794
imp 3795 89
= 3712 3791
imp 3797 89
all 3798
imp 3799 89
+ 1128 117
= 3726 3801
imp 3802 89
all 3803
imp 3804 89
+ 3801 1
= 3806 5
imp 3807 89
all 3808
imp 3809 89
imp 3810 3730
imp 3805 3811
+ 3693 51
+ 3813 1
= 3814 17
imp 3815 89
all 3816
imp 3817 89
= 3814 5
imp 3819 89
all 3820
imp 3821 89
imp 113 3822
imp 3818 3823
all 3824
+ 153 5
spec 130 3733 1724
spec 3825 3826 3827
spec 3812 1905 3828
= 152 151
imp 3830 89
all 3831
imp 3832 89
+ 1128 1
= 3834 1128
imp 3835 89
all 3836
imp 3837 89
+ 1128 5
= 3726 3839
imp 3840 89
all 3841
imp 3842 89
imp 322 3843
imp 3838 3844
+ 3693 1
= 3846 3693
imp 3847 89
all 3848
imp 3849 89
+ 3693 17
+ 3851 1
+ 3693 5
= 3852 3853
imp 3854 89
all 3855
imp 3856 89
imp 113 3857
imp 3850 3858
all 3859
* 596 272
+ 3861 1
= 3862 117
imp 3863 89
all 3864
imp 3865 89
+ 3861 17
+ 3867 1
= 3868 140
imp 3869 89
all 3870
imp 3871 89
imp 113 3872
imp 3866 3873
all 3874
all 3875
spec 149 153 1724
spec 3876 153 3877
spec 3860 51 3878
spec 3845 5 3879
spec 97 153 1724
mp 3833 3880 3881
mp 318 3882 1724
mp 3800 3829 3883
= 3826 1905
= 3791 1
imp 3886 3810
spec 115 3826 1724
spec 3887 1905 3888
+ 5 3741
= 1 3667
= 3667 1
+ 51 117
* 3893 5
+ 51 132
* 3895 17
= 3896 1
+ 238 153
+ 2895 151
= 3899 1
+ 5 153
+ 17 151
= 3902 25
refl 3901
law 3904
subst 3903 153 3741 3756 3905
+ 1 151
= 3899 3907
spec 56 5 1724
refl 3898
law 3910
subst 3908 238 5 3909 3911
subst 3900 3901 3890 3906 3912
* 3895 1
+ 55 1418
= 3914 3915
+ 51 5
* 3917 1
+ 55 59
= 3918 3919
all 3920
spec 80 51 1724
spec 3921 117 3922
spec 3916 5 3923
subst 3897 3898 3890 3913 3924
= 3667 1369
= 638 1
+ 117 51
+ 1 132
= 133 3929
spec 15 117 1724
spec 3930 51 3931
+ 132 51
= 1 3933
= 3933 1
+ 117 0
s 3936
+ 132 0
s 3938
= 3939 198
add0 117
law 3941
refl 3937
law 3943
subst 3940 3936 117 3942 3944
addS 117 0
law 3946
subst 3935 3937 376 3945 3947
refl 3928
law 3949
subst 3934 3928 376 3948 3950
subst 3927 3928 3893 3932 3951
refl 1905
law 3953
subst 3926 376 3893 3952 3954
subst 3892 3894 3890 3925 3955
subst 3891 1905 3890 3956 3954
+ 3741 5
spec 3749 5 3750
= 3791 42
refl 3826
law 3961
subst 3960 153 3741 3756 3962
subst 3886 3958 3890 3959 3963
subst 3886 3890 1905 3957 3964
mp 3885 3889 3965
mp 3796 3884 3966
mp 3716 3790 3967
mp 3676 3710 3968
+ 640 1
= 3970 132
imp 3971 89
all 3972
imp 3973 89
= 3682 2951
imp 3975 89
all 3976
imp 3977 89
imp 126 3978
imp 3974 3979
+ 866 1
= 3981 272
imp 3982 89
all 3983
imp 3984 89
* 866 17
+ 3986 1
= 3987 2990
imp 3988 89
all 3989
imp 3990 89
imp 113 3991
imp 3985 3992
all 3993
+ 1286 1
= 3995 117
imp 3996 89
all 3997
imp 3998 89
* 1286 17
+ 4000 1
= 4001 153
imp 4002 89
all 4003
imp 4004 89
imp 113 4005
imp 3999 4006
all 4007
all 4008
spec 162 376 1724
spec 4009 17 4010
spec 3994 5 4011
spec 3980 1 4012
mp 1449 4013 1724
mp 113 4014 1724
mp 3672 3969 4015
intro 4016
intro 4017
intro 4018
gen 4019
gen 4020
gen 4021
gen 4022
mp 1462 3666 4023
intro 4024
mp 1417 1724 1724
mp 1224 4026 1724
intro 4027
mp 1425 4028 2237
intro 4029
mp 1413 4030 2245
intro 4031
mp 1428 4032 2253
intro 4033
mp 1407 4034 2261
intro 4035
mp 1431 4036 2269
intro 4037
mp 1406 4038 2277
intro 4039
mp 1434 4040 1724
intro 4041
intro 4042
intro 4043
gen 4044
gen 4045
gen 4046
gen 4047
mp 1445 4025 4048
intro 4049
imp 1573 1340
imp 2006 1340
imp 1282 1591
all 4053
all 4054
imp 4055 1302
imp 4056 89
imp 4057 89
imp 252 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
= 1048 272
imp 4067 89
imp 4066 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
= 1615 117
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 2015 4078
imp 1614 4079
imp 4080 89
imp 4073 4081
imp 4082 89
imp 4083 89
imp 4052 4084
imp 4085 89
imp 4086 89
imp 4051 4087
imp 4088 89
imp 1368 1370
imp 4089 4090
imp 1652 2006
imp 3064 2006
imp 2400 1670
all 4094
all 4095
imp 4096 2420
imp 4097 89
imp 4098 89
imp 252 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
= 1369 589
imp 4108 89
imp 4107 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 3073 3228
imp 1693 4115
imp 4116 89
imp 4114 4117
imp 4118 89
imp 4119 89
imp 4093 4120
imp 4121 89
imp 4122 89
imp 4092 4123
imp 4124 89
imp 4066 2008
imp 4125 4126
all 4127
imp 2033 1223
imp 3097 1223
imp 1170 2051
all 4131
all 4132
imp 4133 1357
imp 4134 89
imp 4135 89
imp 252 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
= 1369 596
imp 4145 89
imp 4144 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
= 2075 17
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 3106 4156
imp 2074 4157
imp 4158 89
imp 4151 4159
imp 4160 89
imp 4161 89
imp 4130 4162
imp 4163 89
imp 4164 89
imp 4129 4165
imp 4166 89
imp 1684 3066
imp 4167 4168
all 4169
all 4170
imp 3095 1223
imp 1170 2578
all 4173
all 4174
imp 4175 1357
imp 4176 89
imp 4177 89
imp 252 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 1371
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
= 2595 17
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 1377 4196
imp 2561 4197
imp 4198 89
imp 4191 4199
imp 4200 89
imp 4201 89
imp 1341 4202
imp 4203 89
imp 4204 89
imp 4172 4205
imp 4206 89
imp 4207 2504
all 4208
all 4209
all 4210
spec 1399 132 1724
spec 4211 117 4212
spec 4171 17 4213
spec 4128 5 4214
spec 4091 1 4215
mp 1393 4216 1724
mp 1214 4217 1724
intro 4218
gen 4219
intro 4220
gen 4221
gen 4222
gen 4223
gen 4224
mp 1440 4050 4225
intro 4226
= 3384 132
imp 1344 1189
imp 4229 89
imp 4230 89
imp 252 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
= 639 1288
imp 4240 89
all 4241
imp 4242 89
+ 1293 132
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 4055 4252
imp 4253 89
imp 4254 89
imp 252 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4066 109
imp 4263 4264
= 639 2406
imp 4266 89
all 4267
imp 4268 89
+ 2411 132
= 17 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4269 4275
imp 4276 89
imp 4277 89
imp 4096 4278
imp 4279 89
imp 4280 89
imp 252 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4107 109
imp 4289 4290
all 4291
imp 2054 1072
imp 4293 89
imp 4294 89
imp 252 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 2065 109
imp 4303 4304
all 4305
all 4306
spec 1088 272 1724
spec 4307 117 4308
spec 4292 1 4309
spec 4265 5 4310
mp 1368 4311 1724
mp 4239 4312 1724
subst 4067 1 5 4313 1724
intro 4314
mp 1370 1724 1724
intro 4316
intro 4317
mp 1372 1724 4318
intro 4319
dne 4320
mp 1370 4315 4321
intro 4322
mp 1368 1724 1724
intro 4324
intro 4325
mp 1372 1724 4326
intro 4327
dne 4328
mp 1368 4323 4329
intro 4330
mp 1373 4331 1724
mp 4228 1724 4332
intro 4333
gen 4334
mp 1375 1724 4335
intro 4336
dne 4337
intro 4338
mp 1384 1724 1724
intro 4340
intro 4341
mp 1386 1724 4342
intro 4343
dne 4344
mp 1384 4339 4345
intro 4346
mp 1376 1724 1724
intro 4348
intro 4349
mp 1386 1724 4350
intro 4351
dne 4352
mp 1376 4347 4353
intro 4354
mp 1387 1724 1724
intro 4356
intro 4357
mp 1389 1724 4358
intro 4359
dne 4360
mp 1387 4355 4361
intro 4362
mp 1341 1724 1724
intro 4364
intro 4365
mp 1389 1724 4366
intro 4367
dne 4368
mp 1341 4363 4369
intro 4370
mp 1390 1724 1724
intro 4372
intro 4373
mp 1392 1724 4374
intro 4375
dne 4376
mp 1390 4371 4377
intro 4378
mp 1339 1724 1724
intro 4380
intro 4381
mp 1392 1724 4382
intro 4383
dne 4384
mp 1339 4379 4385
intro 4386
mp 1393 4387 1724
intro 4388
intro 4389
gen 4390
gen 4391
gen 4392
gen 4393
gen 4394
mp 1400 4227 4395
intro 4396
imp 1269 89
all 4398
imp 760 1591
all 4400
all 4401
imp 4402 854
imp 4403 89
imp 4404 89
imp 252 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
spec 912 132 1724
spec 4416 5 4417
imp 2431 89
all 4419
imp 760 1670
all 4421
all 4422
imp 4423 854
imp 4424 89
imp 4425 89
imp 252 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
spec 912 272 1724
spec 4437 132 4438
* 17 596
* 4440 1
= 4441 272
imp 4442 89
all 4443
imp 4444 89
= 1694 117
imp 4446 89
all 4447
imp 4448 89
* 17 117
= 4441 4450
imp 4451 89
all 4452
imp 4453 89
* 117 767
* 4455 1
= 4456 153
imp 4457 89
all 4458
imp 4459 89
imp 4460 2079
imp 1224 4461
* 151 1
= 4463 2951
imp 4464 89
all 4465
imp 4466 89
imp 4467 917
imp 1377 4468
all 4469
spec 1233 5 1724
spec 4470 589 4471
spec 4462 17 4472
= 1048 0
= 1 17
refl 5
law 4476
subst 4475 5 0 1724 4477
spec 49 17 1724
subst 4474 0 5 4478 4479
= 1 4450
refl 3384
law 4482
subst 4481 3384 132 1724 4483
subst 3446 3384 0 4480 4484
mp 2006 1724 4485
intro 4486
mp 1564 4473 4487
= 4456 5
imp 4489 89
all 4490
imp 4491 89
subst 4492 132 3384 4484 1724
mp 4454 4488 4493
mp 4449 1724 4494
intro 4495
= 4441 5
imp 4497 89
all 4498
imp 4499 89
= 4456 17
imp 4501 89
all 4502
imp 4503 89
imp 917 4492
imp 4504 4505
* 132 800
* 4507 1
= 4508 17
imp 4509 89
all 4510
imp 4511 89
= 4508 5
imp 4513 89
all 4514
imp 4515 89
imp 917 4516
imp 4512 4517
all 4518
spec 925 927 1724
spec 4519 1 4520
spec 4506 132 4521
imp 3185 1591
all 4523
all 4524
s 4507
+ 4526 1
= 4527 3191
imp 4528 89
all 4529
imp 4530 89
+ 3196 4507
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
imp 4539 89
imp 4525 4540
imp 4541 89
imp 4542 89
imp 252 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
= 639 589
imp 4552 89
all 4553
imp 4554 89
= 3970 596
imp 4556 89
all 4557
imp 4558 89
imp 3130 1670
all 4560
all 4561
* 272 1239
s 4563
+ 4564 1
= 4565 3136
imp 4566 89
all 4567
imp 4568 89
+ 3141 4563
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 4562 4578
imp 4579 89
imp 4580 89
imp 252 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 2483 4492
imp 4589 4590
imp 4559 4591
= 3981 767
imp 4593 89
all 4594
imp 4595 89
= 174 2513
imp 4597 89
all 4598
imp 4599 89
imp 4600 2051
all 4601
all 4602
s 2404
* 4604 5
s 4605
= 639 4606
imp 4607 89
all 4608
imp 4609 89
* 1 4606
+ 4611 132
= 17 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4610 4617
imp 4618 89
imp 4619 89
imp 4603 4620
imp 4621 89
imp 4622 89
imp 252 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 2540 917
imp 4631 4632
imp 4596 4633
all 4634
s 1575
= 174 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 2578
all 4641
all 4642
s 2456
* 4644 5
s 4645
= 639 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 132
= 17 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 4659 89
imp 4643 4660
imp 4661 89
imp 4662 89
imp 252 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 2592 917
imp 4671 4672
imp 3999 4673
all 4674
all 4675
v n15
* 5 4677
s 4678
+ 4679 1
= 4680 278
imp 4681 89
all 4682
imp 4683 89
+ 283 4678
= 132 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4684 4690
imp 4691 89
imp 271 4692
imp 1170 4693
all 4694
all 4695
imp 4696 1189
imp 4697 89
imp 4698 89
imp 252 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 1001 4693
all 4708
all 4709
imp 4710 1036
imp 4711 89
imp 4712 89
imp 252 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 917
imp 4707 4722
imp 137 4723
all 4724
all 4725
all 4726
spec 1221 589 1724
spec 4727 376 4728
spec 4676 272 4729
spec 4635 927 4730
spec 4592 1 4731
= 1569 132
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
= 1648 5
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
= 7 596
imp 4743 89
all 4744
imp 4745 89
imp 4742 4746
spec 636 272 1724
spec 4747 117 4748
mp 4737 4749 1724
mp 4555 4732 4750
imp 1975 1189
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
imp 1282 1670
all 4763
all 4764
imp 4765 1302
imp 4766 89
imp 4767 89
imp 252 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
= 3304 3136
imp 4777 89
all 4778
imp 4779 89
+ 3141 3302
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 4562 4789
imp 4790 89
imp 4791 89
imp 252 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4776 4800
spec 3375 117 3376
spec 4801 5 4802
mp 4762 4803 1724
mp 4551 4751 4804
mp 2431 4805 1724
mp 4500 4522 4806
spec 2488 1 1724
mp 2431 4808 1724
mp 445 4807 4809
mp 4445 4496 4810
intro 4811
imp 4776 4067
spec 4813 5 1724
mp 4762 4814 1724
mp 4228 4812 4815
mp 89 1724 4816
intro 4817
gen 4818
mp 4420 4439 4819
intro 4820
dne 4821
mp 89 1724 4822
intro 4823
gen 4824
mp 4399 4418 4825
intro 4826
dne 4827
intro 4828
dne 4829
intro 4830
mp 1320 1724 4831
imp 1986 89
all 4833
spec 4437 17 4438
= 70 272
imp 4836 89
all 4837
imp 4838 89
= 1418 17
imp 4840 89
all 4841
imp 4842 89
imp 917 1422
imp 4843 4844
all 4845
spec 925 5 1724
spec 4846 1 4847
spec 923 132 4848
imp 2403 4278
imp 4850 89
imp 4851 89
imp 252 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
= 1648 272
imp 4861 89
all 4862
imp 4863 89
= 3970 2458
imp 4865 89
all 4866
imp 4867 89
+ 2463 272
= 17 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4868 4874
imp 4875 89
imp 4876 89
imp 2455 4877
imp 4878 89
imp 4879 89
imp 252 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4776 921
imp 4888 4889
imp 4864 4890
= 2029 589
imp 4892 89
all 4893
imp 4894 89
= 639 2515
imp 4896 89
all 4897
imp 4898 89
+ 2520 132
= 17 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4899 4905
imp 4906 89
imp 4907 89
imp 2512 4908
imp 4909 89
imp 4910 89
imp 252 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 2400 2051
all 4920
all 4921
imp 4922 2420
imp 4923 89
imp 4924 89
imp 252 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 917
imp 4919 4934
imp 4895 4935
all 4936
= 3091 117
imp 4938 89
all 4939
imp 4940 89
= 174 2035
imp 4942 89
all 4943
imp 4944 89
imp 4945 2578
all 4946
all 4947
* 4636 5
s 4949
= 639 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 132
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
imp 4963 89
imp 4948 4964
imp 4965 89
imp 4966 89
imp 252 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 4672
imp 4941 4976
all 4977
all 4978
spec 4727 272 4728
spec 4979 117 4980
spec 4937 5 4981
spec 4891 1 4982
mp 4736 4983 1724
mp 4860 4984 1724
mp 1986 4985 1724
mp 917 4849 4986
spec 443 17 1724
spec 4813 1 1724
mp 1986 4989 1724
mp 1370 4988 4990
intro 4991
mp 445 4987 4992
mp 4839 1724 4993
intro 4994
gen 4995
mp 4834 4835 4996
intro 4997
dne 4998
intro 4999
gen 5000
intro 5001
mp 1321 4832 5002
intro 5003
intro 5004
intro 5005
intro 5006
intro 5007
gen 5008
gen 5009
gen 5010
gen 5011
gen 5012
mp 1333 4397 5013
intro 5014
spec 333 1 1724
= 132 198
imp 5017 89
all 5018
spec 203 117 1724
mp 1377 5020 1724
= 153 17
* 153 198
= 5023 225
* 151 198
* 117 198
= 5025 5026
= 151 117
imp 5027 5028
* 1128 198
= 5030 226
= 1128 5
imp 5031 5032
all 5033
spec 234 153 1724
spec 5034 17 5035
spec 5029 1 5036
= 4463 331
* 151 272
= 5039 1
* 132 117
* 5041 5
* 272 132
* 5043 17
= 5044 1
* 1 272
= 1273 5046
spec 66 132 1724
spec 5047 17 5048
subst 5045 151 3746 5049 1724
* 117 132
* 5 5051
= 1 5044
* 5051 5
* 132 272
* 5055 17
= 5056 1
* 5 132
* 117 5058
* 17 272
* 132 5060
= 5061 1
* 3741 132
* 3746 1
* 17 1418
= 5064 5065
* 153 1
* 117 59
= 5067 5068
all 5069
spec 86 5 1724
spec 5070 117 5071
spec 5066 132 5072
* 153 132
= 5039 5046
refl 5074
law 5076
subst 5075 153 3741 3756 5077
= 1 5039
* 132 70
= 4463 5080
* 2990 1
* 272 59
= 5082 5083
all 5084
spec 86 117 1724
spec 5085 5 5086
spec 5081 132 5087
subst 5079 5074 5059 5088 5077
subst 5062 5074 5063 5078 5089
subst 5062 5063 5052 5073 5090
* 117 2951
* 132 2961
= 5093 1418
spec 5047 5 5048
refl 5092
law 5096
subst 5094 2951 5058 5095 5097
* 5055 1
* 132 1273
= 5099 5100
spec 5085 132 5086
spec 5101 5 5102
subst 5057 5092 5059 5098 5103
subst 5057 5059 5052 5091 5104
= 5044 1369
spec 5047 117 5048
refl 5042
law 5108
subst 5106 5041 5051 5107 5109
subst 5045 5054 5052 5105 5110
subst 5053 5042 5052 5111 5109
subst 5040 5063 5052 5073 5078
subst 5040 5052 5042 5112 5113
subst 5040 5042 3746 5050 5114
subst 5038 132 198 1724 5115
mp 5024 5037 5116
mp 5022 1724 5117
intro 5118
gen 5119
mp 5019 5021 5120
intro 5121
dne 5122
mp 914 5016 5123
intro 5124
mp 335 1724 5125
intro 5126
gen 5127
mp 1228 1724 5128
intro 5129
dne 5130
intro 5131
intro 5132
gen 5133
gen 5134
gen 5135
mp 1234 5015 5136
intro 5137
spec 4437 1 4438
= 1418 117
imp 5140 89
all 5141
imp 5142 89
= 3970 1288
imp 5144 89
all 5145
imp 5146 89
+ 1293 272
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5147 5153
imp 5154 89
imp 5155 89
imp 4055 5156
imp 5157 89
imp 5158 89
imp 252 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
s 3387
+ 5168 1
= 5169 1288
imp 5170 89
all 5171
imp 5172 89
+ 1293 3387
= 17 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 5181 89
imp 4055 5182
imp 5183 89
imp 5184 89
imp 252 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
s 3455
+ 5194 1
= 5195 2406
imp 5196 89
all 5197
imp 5198 89
+ 2411 3455
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 4096 5208
imp 5209 89
imp 5210 89
imp 252 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 4107 3053
imp 5219 5220
imp 2452 2051
all 5222
all 5223
= 639 2458
imp 5225 89
all 5226
imp 5227 89
+ 2463 132
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 89
imp 5224 5237
imp 5238 89
imp 5239 89
imp 252 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5224 2472
imp 5249 89
imp 5250 89
imp 252 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 109
imp 5248 5260
all 5261
imp 2581 1072
imp 5263 89
imp 5264 89
imp 252 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 2592 109
imp 5273 5274
all 5275
all 5276
spec 1088 589 1724
spec 5277 132 5278
spec 5262 331 5279
spec 5221 17 5280
imp 588 1670
all 5282
all 5283
= 5195 1906
imp 5285 89
all 5286
imp 5287 89
+ 1911 3455
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5288 5294
imp 5295 89
imp 5296 89
imp 5284 5297
imp 5298 89
imp 5299 89
imp 252 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
+ 1575 596
= 174 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 1670
all 5314
all 5315
* 596 117
s 5317
+ 5318 1
+ 800 272
s 5320
* 5321 5
s 5322
= 5319 5323
imp 5324 89
all 5325
imp 5326 89
* 1 5323
+ 5328 5317
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5327 5334
imp 5335 89
imp 5336 89
imp 5316 5337
imp 5338 89
imp 5339 89
imp 252 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 1684 5348
+ 1654 589
= 174 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 2051
all 5355
all 5356
* 767 117
s 5358
+ 5359 1
+ 1239 132
s 5361
* 5362 5
s 5363
= 5360 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 5358
= 17 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
imp 5377 89
imp 5357 5378
imp 5379 89
imp 5380 89
imp 252 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 3343 5389
all 5390
= 3981 2406
imp 5392 89
all 5393
imp 5394 89
+ 2411 589
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 89
imp 2403 5404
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
imp 760 2578
all 5416
all 5417
imp 5418 854
imp 5419 89
imp 5420 89
imp 252 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
+ 2035 589
= 174 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 2578
all 5435
all 5436
+ 1575 132
s 5438
* 5439 5
s 5440
= 1130 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 1128
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
imp 5454 89
imp 5437 5455
imp 5456 89
imp 5457 89
imp 252 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5429 5466
all 5467
all 5468
imp 2483 5469
imp 760 4693
all 5471
all 5472
imp 5473 854
imp 5474 89
imp 5475 89
imp 252 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 1124 4693
all 5485
all 5486
imp 5487 1148
imp 5488 89
imp 5489 89
imp 252 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5484 5498
all 5499
all 5500
imp 3343 5501
all 5502
spec 1165 589 1724
spec 5503 272 5504
spec 5470 117 5505
mp 5415 5506 1724
spec 5391 5 5507
spec 5349 1 5508
mp 4413 5509 1724
subst 5308 552 132 1724 5510
mp 5193 5281 5511
mp 5167 5512 1724
= 331 331
= 1418 2951
imp 5515 89
spec 5516 1 1724
mp 5514 5517 3040
intro 5518
subst 1277 331 17 5513 5519
mp 5143 1724 5520
intro 5521
gen 5522
mp 4415 5139 5523
intro 5524
dne 5525
mp 335 1724 5526
intro 5527
gen 5528
mp 136 1724 5529
intro 5530
dne 5531
intro 5532
intro 5533
intro 5534
gen 5535
gen 5536
gen 5537
gen 5538
gen 5539
mp 1222 5138 5540
intro 5541
imp 870 1105
all 5543
all 5544
imp 5545 986
imp 5546 89
imp 5547 89
imp 252 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
+ 767 866
= 174 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 1105
all 5562
all 5563
+ 589 638
s 5565
* 5566 5
s 5567
= 1130 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 1128
= 17 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
imp 5581 89
imp 5564 5582
imp 5583 89
imp 5584 89
imp 252 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5556 5593
all 5594
imp 1161 5595
all 5596
+ 596 0
= 174 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 1017
all 5603
all 5604
s 5041
+ 5606 1
+ 272 0
s 5608
* 5609 5
s 5610
= 5607 5611
imp 5612 89
all 5613
imp 5614 89
* 1 5611
+ 5616 5041
= 17 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5615 5622
imp 5623 89
imp 5624 89
imp 5605 5625
imp 5626 89
imp 5627 89
imp 252 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 2169 5636
all 5637
ind 1161
+ 767 0
= 174 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 1105
all 5645
all 5646
+ 589 0
s 5648
* 5649 5
s 5650
= 742 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 117
= 17 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5664 89
imp 5647 5665
imp 5666 89
imp 5667 89
imp 252 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
= 1 69
= 70 17
mp 2169 2186 1724
subst 2155 1 51 5679 2204
spec 53 5 1724
subst 5678 51 1 5680 5681
refl 59
law 5683
subst 5677 59 5 5682 5684
= 3970 1906
imp 5686 89
all 5687
imp 5688 89
+ 1911 272
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 89
imp 2189 5698
imp 5699 89
imp 5700 89
imp 252 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
+ 17 0
= 1 3936
add0 17
law 5712
refl 5710
law 5714
subst 5711 5710 17 5713 5715
subst 5709 17 5710 5716 1724
subst 5676 5 59 5685 5717
intro 5718
gen 5719
mp 5638 5639 5720
= 5 5046
imp 5722 89
imp 1269 5723
imp 5724 89
imp 5725 89
all 5726
imp 1840 1255
all 5728
all 5729
imp 5730 1860
imp 5731 89
imp 5732 89
imp 252 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
= 5 3281
imp 5742 89
imp 1986 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5741 5748
imp 870 1591
all 5750
all 5751
imp 5752 986
imp 5753 89
imp 5754 89
imp 252 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
= 5 3399
imp 5764 89
imp 1684 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5763 5770
all 5771
spec 1058 132 1724
spec 5772 5 5773
spec 5749 1 5774
mp 5556 5775 1724
+ 800 1286
= 174 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 1255
all 5782
all 5783
+ 596 640
s 5785
* 5786 5
s 5787
= 3695 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 3693
= 17 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
imp 5801 89
imp 5784 5802
imp 5803 89
imp 5804 89
imp 252 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
+ 1239 2404
= 174 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 1591
all 5819
all 5820
s 5557
* 5822 5
s 5823
= 742 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 117
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 89
imp 5821 5838
imp 5839 89
imp 5840 89
imp 252 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
* 331 272
* 2951 589
= 5851 1
* 117 5046
* 132 927
= 5854 1418
subst 4475 5 5046 1724 4477
refl 5853
law 5857
subst 5855 5046 5 5856 5858
* 1 874
= 1 5854
= 5854 1
* 1048 272
* 5058 1
* 5 1418
= 5864 5865
spec 85 117 3409
spec 5866 272 5867
= 5851 3281
spec 3754 1 3755
refl 5850
law 5871
subst 5869 331 1048 5870 5872
= 1 5851
* 2951 1
* 132 59
= 5875 5876
spec 5085 1 5086
spec 5877 272 5878
subst 5874 5850 5853 5879 5872
subst 5862 5850 5863 5873 5880
subst 5862 5863 5860 5868 5881
subst 5861 5853 5860 5882 5858
subst 5852 5863 5860 5868 5873
subst 5852 5860 5853 5883 5884
subst 5852 5853 153 5859 5885
imp 588 1591
all 5887
all 5888
* 3455 800
s 5890
+ 5891 1
= 5892 1906
imp 5893 89
all 5894
imp 5895 89
+ 1911 5890
= 17 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5896 5902
imp 5903 89
imp 5904 89
imp 5889 5905
imp 5906 89
imp 5907 89
imp 252 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
s 138
+ 132 173
+ 272 117
s 5919
= 5920 1
+ 17 132
+ 51 5922
+ 272 376
= 1 5924
= 5924 1
+ 51 17
+ 132 5927
+ 272 3893
= 5929 1
+ 51 138
+ 51 5919
= 5932 309
+ 1 272
= 1334 5934
spec 15 132 1724
spec 5935 17 5936
refl 5931
law 5938
subst 5933 138 5922 5937 5939
+ 272 309
+ 51 1334
= 5941 5942
+ 589 8
+ 5 1569
= 5944 5945
all 5946
spec 34 132 1724
spec 5947 51 5948
spec 5943 17 5949
subst 5930 5931 5923 5940 5950
= 5924 1334
= 376 1
+ 17 51
+ 1 117
= 118 5955
spec 15 17 1724
spec 5956 51 5957
= 1 3928
= 3928 1
s 5710
= 3937 198
refl 5961
law 5963
subst 5962 5710 17 5713 5964
addS 17 0
law 5966
subst 5960 5961 173 5965 5967
refl 5954
law 5969
subst 5959 5954 173 5968 5970
subst 5953 5954 5927 5958 5971
refl 5918
law 5973
subst 5952 173 5927 5972 5974
subst 5926 5928 5923 5951 5975
subst 5925 5918 5923 5976 5974
+ 5922 51
+ 117 272
+ 5979 51
= 5980 1
+ 17 3895
+ 117 309
+ 51 118
= 5983 5984
+ 132 8
+ 5 133
= 5986 5987
all 5988
spec 34 17 1724
spec 5989 51 5990
spec 5985 132 5991
+ 17 3933
+ 272 51
+ 117 5994
= 5995 118
spec 5935 51 5936
refl 5993
law 5998
subst 5996 3933 3895 5997 5999
+ 5979 1
+ 117 1334
= 6001 6002
+ 132 5
+ 6004 1
= 6005 5986
all 6006
spec 23 17 1724
spec 6007 132 6008
spec 6003 51 6009
subst 5981 5993 5982 6000 6010
subst 5981 5982 5923 5992 6011
s 5922
= 1 5980
+ 5922 0
s 6015
+ 5979 0
s 6017
= 6018 198
add0 5922
law 6020
refl 6016
law 6022
subst 6019 6015 5922 6021 6023
addS 5922 0
law 6025
subst 5981 6016 6013 6024 6026
refl 5978
law 6028
subst 6014 5978 6013 6027 6029
= 5920 198
refl 5917
law 6032
subst 6031 138 5922 5937 6033
subst 5921 6013 5978 6030 6034
subst 5921 5978 5923 6012 6035
subst 5921 5923 5918 5977 6036
+ 800 596
= 174 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 1255
all 6043
all 6044
+ 596 272
s 6046
* 6047 5
s 6048
= 5169 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 3387
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
imp 6062 89
imp 6045 6063
imp 6064 89
imp 6065 89
imp 252 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
+ 1239 767
= 174 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 1591
all 6080
all 6081
s 1120
* 6083 5
s 6084
= 742 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 117
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 89
imp 6082 6099
imp 6100 89
imp 6101 89
imp 252 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
s 6075
= 174 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 1591
all 6116
all 6117
s 6083
* 6119 5
s 6120
= 3256 6121
imp 6122 89
all 6123
imp 6124 89
* 1 6121
+ 6126 3254
= 17 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6125 6132
imp 6133 89
imp 6134 89
imp 6118 6135
imp 6136 89
imp 6137 89
imp 252 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6110 6146
imp 870 1670
all 6148
all 6149
= 3304 879
imp 6151 89
all 6152
imp 6153 89
+ 884 3302
= 17 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
imp 6162 89
imp 6150 6163
imp 6164 89
imp 6165 89
imp 252 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 4434 6174
all 6175
spec 907 272 1724
spec 6176 138 6177
spec 6147 331 6178
= 5319 6085
imp 6180 89
all 6181
imp 6182 89
+ 6090 5317
= 17 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 89
imp 6082 6192
imp 6193 89
imp 6194 89
imp 252 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 1986 6203
spec 6204 1 1724
mp 1269 6205 1724
mp 6074 6179 6206
subst 5916 5917 5918 6037 6207
subst 5849 5850 153 5886 6208
intro 6209
mp 5722 1724 1724
intro 6211
intro 6212
mp 5724 1724 6213
intro 6214
dne 6215
mp 5722 6210 6216
intro 6217
mp 1269 1724 1724
intro 6219
intro 6220
mp 5724 1724 6221
intro 6222
dne 6223
mp 1269 6218 6224
intro 6225
mp 5725 6226 1724
mp 5813 1724 6227
intro 6228
gen 6229
mp 5727 5776 6230
intro 6231
dne 6232
intro 6233
gen 6234
intro 6235
gen 6236
mp 5597 5721 6237
intro 6238
gen 6239
gen 6240
gen 6241
mp 1166 5542 6242
intro 6243
imp 1840 1017
all 6245
all 6246
imp 6247 1890
imp 6248 89
imp 6249 89
imp 252 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6247 1860
imp 6259 89
imp 6260 89
imp 252 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 109
imp 6258 6270
all 6271
all 6272
imp 1087 6273
all 6274
= 639 239
imp 6276 89
all 6277
imp 6278 89
+ 244 132
= 17 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6279 6285
imp 6286 89
imp 6287 89
imp 2823 6288
imp 6289 89
imp 6290 89
imp 252 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 2823 958
imp 6300 89
imp 6301 89
imp 252 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 109
imp 6299 6311
all 6312
all 6313
ind 1087
imp 2169 970
spec 972 17 1724
spec 6316 1 6317
mp 6310 6318 1724
subst 2155 1 51 6319 2204
spec 6316 5 6317
mp 6299 6321 1724
subst 2345 51 1 6320 6322
intro 6323
intro 6324
gen 6325
gen 6326
mp 6314 6315 6327
= 17 3753
imp 6329 89
imp 1746 6330
imp 6331 89
imp 6332 89
all 6333
imp 3185 1105
all 6335
all 6336
imp 6337 3205
imp 6338 89
imp 6339 89
imp 252 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 1313 5723
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6348 6353
imp 870 1255
all 6355
all 6356
imp 6357 986
imp 6358 89
imp 6359 89
imp 252 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 1605 5743
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6368 6373
all 6374
spec 1058 117 1724
spec 6375 17 6376
spec 6354 5 6377
mp 6258 6378 1724
= 17 5046
imp 6380 89
imp 1313 6381
imp 6382 89
imp 6383 89
all 6384
= 639 3191
imp 6386 89
all 6387
imp 6388 89
+ 3196 132
= 17 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6389 6395
imp 6396 89
imp 6397 89
imp 6337 6398
imp 6399 89
imp 6400 89
imp 252 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 3130 1255
all 6410
all 6411
imp 6412 3150
imp 6413 89
imp 6414 89
imp 252 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 2431 5743
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6423 6428
spec 5772 117 5773
spec 6429 5 6430
mp 6409 6431 1724
= 117 17
= 132 1
* 17 589
= 6435 1
mp 6380 1724 1724
intro 6437
intro 6438
mp 6382 1724 6439
intro 6440
dne 6441
subst 2145 17 5046 6442 2147
= 6435 3281
imp 1285 4252
imp 6445 89
imp 6446 89
imp 252 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
= 3970 2406
imp 6456 89
all 6457
imp 6458 89
+ 2411 272
= 17 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
imp 6467 89
imp 2403 6468
imp 6469 89
imp 6470 89
imp 252 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 2431 2345
imp 6479 6480
imp 2455 5237
imp 6482 89
imp 6483 89
imp 252 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 2483 109
imp 6492 6493
all 6494
spec 6495 5 1724
spec 6481 1 6496
= 117 273
imp 6498 89
imp 6455 6499
mp 6455 1724 1724
intro 6501
intro 6502
mp 6500 1724 6503
intro 6504
dne 6505
mp 6455 6497 6506
mp 1313 1724 1724
intro 6508
intro 6509
mp 6382 1724 6510
intro 6511
dne 6512
mp 1313 6507 6513
refl 273
law 6515
subst 6444 5 1 6514 6516
subst 6436 5046 17 6443 6517
mp 6498 1724 1724
intro 6519
intro 6520
mp 6500 1724 6521
intro 6522
dne 6523
subst 6434 273 17 6518 6524
mp 6433 1724 6525
intro 6526
gen 6527
mp 6385 6432 6528
intro 6529
dne 6530
mp 37 1724 6531
intro 6532
gen 6533
mp 6334 6379 6534
intro 6535
dne 6536
intro 6537
intro 6538
gen 6539
gen 6540
intro 6541
gen 6542
mp 6275 6328 6543
gen 6544
mp 1089 6244 6545
intro 6546
imp 6334 89
= 117 5046
imp 6549 89
imp 1313 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
* 640 17
s 6556
= 7 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 5
= 117 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
imp 6570 89
all 6571
= 272 264
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 262 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
all 6582
spec 413 5 1724
spec 6583 1 6584
spec 411 117 6585
= 132 3281
imp 6587 89
imp 2431 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
spec 6591 1 1724
= 132 245
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 243 6599
imp 6600 89
= 589 264
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 262 6606
imp 6607 89
= 589 1097
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 1096 6613
imp 6614 89
imp 6608 6615
imp 1170 6616
all 6617
all 6618
= 174 1175
imp 6620 89
all 6621
imp 6622 89
+ 1180 17
= 132 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6623 6629
imp 6630 89
imp 6631 89
imp 6619 6632
imp 6633 89
imp 6634 89
imp 6601 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
spec 1311 17 1724
= 237 2896
imp 6642 89
all 6643
imp 6644 89
* 1 2896
+ 6646 51
= 117 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6645 6652
imp 6653 89
* 276 132
s 6655
= 1004 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 1002
= 272 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
imp 824 6669
imp 1001 6670
all 6671
all 6672
imp 6673 6571
imp 6674 89
imp 6675 89
imp 6654 6676
imp 6677 89
spec 6638 5 1724
mp 6654 1724 1724
= 742 2404
imp 6681 89
all 6682
imp 6683 89
= 7 461
imp 6685 89
all 6686
imp 6687 89
* 1 461
+ 6689 5
= 589 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
s 376
* 6698 272
s 6699
= 1092 6700
imp 6701 89
all 6702
imp 6703 89
* 1 6700
+ 6705 1090
= 589 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6704 6711
imp 6712 89
imp 6697 6713
imp 6684 6714
* 276 589
s 6716
= 1242 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 1240
= 596 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
imp 605 6730
imp 3130 6731
all 6732
spec 6733 5 1724
spec 6715 1 6734
= 1648 1286
imp 6736 89
all 6737
imp 6738 89
= 742 767
imp 6740 89
all 6741
imp 6742 89
= 2029 5
imp 6744 89
all 6745
imp 6746 89
imp 6747 2751
imp 6743 6748
= 639 17
imp 6750 89
all 6751
imp 6752 89
= 639 5
imp 6754 89
all 6755
imp 6756 89
imp 113 6757
imp 6753 6758
all 6759
spec 130 6 1724
spec 6760 589 6761
spec 6749 866 6762
mp 1001 6763 1724
spec 107 589 1724
mp 6739 6764 6765
mp 1840 6735 6766
mp 824 6767 1724
intro 6768
intro 6769
gen 6770
gen 6771
mp 6673 1724 6772
mp 6570 6773 1724
intro 6774
mp 6675 6680 6775
intro 6776
mp 6678 6679 6777
intro 6778
mp 6640 6641 6779
intro 6780
mp 1313 1724 6781
* 1844 17
s 6783
= 929 6784
imp 6785 89
all 6786
imp 6787 89
* 1 6784
+ 6789 927
= 117 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
= 639 6784
imp 6798 89
all 6799
imp 6800 89
+ 6789 132
= 117 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
* 3189 117
s 6810
= 3970 6811
imp 6812 89
all 6813
imp 6814 89
* 1 6811
+ 6816 272
= 132 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6815 6822
imp 6823 89
= 7 6811
imp 6825 89
all 6826
imp 6827 89
+ 6816 5
= 132 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6828 6834
imp 6835 89
imp 6836 6434
imp 6824 6837
* 3134 132
s 6839
= 174 6840
imp 6841 89
all 6842
imp 6843 89
* 1 6840
+ 6845 17
= 272 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6844 6851
imp 6852 89
= 7 6840
imp 6854 89
all 6855
imp 6856 89
+ 6845 5
= 272 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 109
imp 6853 6866
all 6867
= 174 461
imp 6869 89
all 6870
imp 6871 89
+ 6689 17
= 589 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6697 109
imp 6880 6881
all 6882
all 6883
= 596 539
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 537 6889
imp 6890 89
= 596 694
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 693 6896
imp 6897 89
imp 6898 109
imp 6891 6899
all 6900
all 6901
all 6902
spec 707 17 1724
spec 6903 5 6904
spec 6884 638 6905
spec 6868 117 6906
spec 6838 5046 6907
mp 6809 6908 1724
= 3970 640
imp 6910 89
all 6911
imp 6912 89
= 3981 866
imp 6914 89
all 6915
imp 6916 89
* 866 117
s 6918
= 7 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 5
= 132 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
= 837 6811
imp 6933 89
all 6934
imp 6935 89
+ 6816 835
= 132 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6936 6942
imp 6943 89
imp 6932 6944
imp 6917 6945
imp 1840 6670
all 6947
spec 6948 132 1724
spec 6946 1 6949
spec 97 638 1724
mp 6913 6950 6951
mp 6570 6952 1724
mp 6797 6909 6953
mp 6549 6782 6954
intro 6955
mp 6552 6594 6956
intro 6957
mp 6593 1724 6958
intro 6959
gen 6960
mp 6572 6586 6961
intro 6962
dne 6963
intro 6964
mp 985 1724 1724
intro 6966
intro 6967
mp 987 1724 6968
intro 6969
dne 6970
mp 985 6965 6971
intro 6972
mp 873 1724 1724
intro 6974
intro 6975
mp 987 1724 6976
intro 6977
dne 6978
mp 873 6973 6979
intro 6980
mp 988 1724 1724
intro 6982
intro 6983
mp 990 1724 6984
intro 6985
dne 6986
mp 988 6981 6987
intro 6988
mp 252 1724 1724
intro 6990
intro 6991
mp 990 1724 6992
intro 6993
dne 6994
mp 252 6989 6995
intro 6996
mp 991 6997 1724
mp 6555 1724 6998
intro 6999
gen 7000
mp 993 1724 7001
intro 7002
dne 7003
mp 6548 1724 7004
intro 7005
gen 7006
mp 996 1724 7007
intro 7008
dne 7009
intro 7010
gen 7011
gen 7012
gen 7013
mp 1059 6547 7014
intro 7015
= 5 51
= 639 2896
imp 7018 89
all 7019
imp 7020 89
+ 6646 132
= 117 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7021 7027
imp 7028 89
= 7 2896
imp 7030 89
all 7031
imp 7032 89
+ 6646 5
= 117 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
= 117 1
imp 7041 7042
imp 7029 7043
= 174 2974
imp 7045 89
all 7046
imp 7047 89
* 1 2974
+ 7049 17
= 132 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
= 7 2974
imp 7058 89
all 7059
imp 7060 89
+ 7049 5
= 132 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
imp 7069 109
imp 7057 7070
all 7071
= 589 539
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 537 7077
imp 7078 89
= 589 694
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 693 7084
imp 7085 89
imp 7086 109
imp 7079 7087
all 7088
all 7089
all 7090
spec 707 5 1724
spec 7091 1 7092
spec 705 0 7093
spec 7072 17 7094
spec 7044 51 7095
mp 957 7096 1724
mp 252 7097 1724
intro 7098
mp 957 1724 1724
intro 7100
intro 7101
mp 959 1724 7102
intro 7103
dne 7104
mp 957 7099 7105
intro 7106
mp 945 1724 1724
intro 7108
intro 7109
mp 959 1724 7110
intro 7111
dne 7112
mp 945 7107 7113
intro 7114
mp 960 1724 1724
intro 7116
intro 7117
mp 962 1724 7118
intro 7119
dne 7120
mp 960 7115 7121
intro 7122
mp 962 1724 6992
intro 7124
dne 7125
mp 252 7123 7126
intro 7127
mp 963 7128 1724
mp 1558 1724 7129
intro 7130
gen 7131
mp 965 1724 7132
intro 7133
dne 7134
mp 7017 1724 7135
intro 7136
gen 7137
mp 968 1724 7138
intro 7139
dne 7140
intro 7141
gen 7142
gen 7143
mp 973 7016 7144
intro 7145
= 1273 117
imp 7147 89
all 7148
imp 7149 89
= 5876 17
spec 7148 59 1724
* 272 69
= 7153 1
* 2961 5
= 7155 1
= 7155 64
refl 5875
law 7158
subst 7157 2951 117 1724 7159
subst 7156 331 17 1724 7160
= 1 7155
* 2961 1
* 272 70
= 7163 7164
* 2998 1
* 589 59
= 7166 7167
all 7168
spec 86 132 1724
spec 7169 5 7170
spec 7165 1 7171
subst 7162 5875 5876 7172 7159
subst 7154 5875 17 7161 7173
mp 7151 7152 7174
intro 7175
mp 7150 1724 7176
intro 7177
gen 7178
mp 334 1724 7179
intro 7180
dne 7181
mp 4843 1724 7182
intro 7183
gen 7184
mp 334 1724 7185
intro 7186
dne 7187
intro 7188
intro 7189
gen 7190
gen 7191
gen 7192
mp 926 7146 7193
intro 7194
imp 997 89
all 7196
imp 7197 89
imp 911 7198
all 7199
imp 969 89
all 7201
imp 7202 89
ind 911
spec 7201 51 1724
spec 307 1 1724
mp 307 7205 7206
intro 7207
mp 7203 7204 7208
imp 6269 89
all 7210
imp 7211 89
spec 7210 1369 1724
* 117 589
s 7214
+ 7215 1
= 7216 1846
imp 7217 89
all 7218
imp 7219 89
+ 1851 7214
= 17 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7220 7226
imp 7227 89
imp 7228 89
imp 6247 7229
imp 7230 89
imp 7231 89
imp 252 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 1047 7240
* 117 596
s 7242
+ 7243 1
= 7244 879
imp 7245 89
all 7246
imp 7247 89
+ 884 7242
= 17 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7248 7254
imp 7255 89
imp 7256 89
imp 5545 7257
imp 7258 89
imp 7259 89
imp 252 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 1119 7268
all 7269
spec 907 17 1724
spec 7270 5 7271
spec 7241 1 7272
mp 865 7273 1724
mp 904 7213 7274
intro 7275
mp 7212 1724 7276
intro 7277
gen 7278
mp 910 1724 7279
intro 7280
dne 7281
intro 7282
gen 7283
mp 7200 7209 7284
gen 7285
mp 913 7195 7286
intro 7287
* 132 589
s 7289
+ 7290 1
= 7291 1846
imp 7292 89
all 7293
imp 7294 89
+ 1851 7289
= 17 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7295 7301
imp 7302 89
imp 7303 89
imp 6247 7304
imp 7305 89
imp 7306 89
imp 252 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
* 272 596
s 7316
+ 7317 1
= 7318 3191
imp 7319 89
all 7320
imp 7321 89
+ 3196 7316
= 17 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
imp 7330 89
imp 6337 7331
imp 7332 89
imp 7333 89
imp 252 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
= 7 458
imp 7343 89
all 7344
imp 7345 89
* 1 458
+ 7347 5
= 589 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
imp 7355 271
imp 3185 7356
all 7357
all 7358
imp 7359 89
imp 7330 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 605 271
imp 3130 7368
all 7369
all 7370
imp 7371 89
imp 3149 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
= 800 769
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 766 7385
imp 7386 89
imp 7387 271
imp 760 7388
all 7389
all 7390
imp 7391 89
imp 756 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
all 7400
all 7401
spec 792 5 1724
spec 7402 1 7403
spec 790 376 7404
spec 7380 3746 7405
* 589 767
s 7407
+ 7408 1
= 7409 3136
imp 7410 89
all 7411
imp 7412 89
+ 3141 7407
= 17 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7413 7419
imp 7420 89
imp 7421 89
imp 6412 7422
imp 7423 89
imp 7424 89
imp 252 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 4600 1591
all 7434
all 7435
* 596 800
s 7437
+ 7438 1
= 7439 4606
imp 7440 89
all 7441
imp 7442 89
+ 4611 7437
= 17 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 7451 89
imp 7436 7452
imp 7453 89
imp 7454 89
imp 252 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
= 117 245
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 243 7468
imp 7469 89
= 272 1247
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 1246 7475
imp 7476 89
imp 6579 7477
imp 3130 7478
all 7479
all 7480
= 117 7414
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7413 7486
imp 7487 89
imp 7488 89
imp 7481 7489
imp 7490 89
imp 7491 89
imp 7470 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
spec 7461 5 1724
spec 7495 1 1724
= 237 2974
imp 7500 89
all 7501
imp 7502 89
+ 7049 51
= 132 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
= 309 866
imp 7512 89
all 7513
imp 7514 89
= 309 1286
imp 7516 89
all 7517
imp 7518 89
* 51 132
s 7520
= 7 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 5
= 272 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
imp 7534 7041
imp 7519 7535
spec 7358 0 1724
spec 7536 51 7537
spec 313 272 1724
mp 7515 7538 7539
mp 7511 7540 1724
mp 252 1724 7541
= 5 596
imp 7543 89
* 276 272
s 7545
= 1092 7546
imp 7547 89
all 7548
imp 7549 89
* 1 7546
+ 7551 1090
= 589 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
+ 276 1
= 7560 2404
imp 7561 89
all 7562
imp 7563 89
+ 6698 1
= 7565 2456
imp 7566 89
all 7567
imp 7568 89
* 6698 589
s 7570
= 7 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 5
= 596 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
* 6698 132
s 7585
= 7 7586
imp 7587 89
all 7588
imp 7589 89
* 1 7586
+ 7591 5
= 272 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7590 7597
imp 7598 89
imp 7584 7599
imp 7569 7600
* 1 767
imp 776 7355
imp 4600 7603
all 7604
spec 7605 6 1724
spec 7601 7602 7606
= 7565 6
imp 7608 89
all 7609
imp 7610 89
imp 2751 7611
spec 180 6 1724
spec 7612 596 7613
mp 1170 7614 1724
mp 7564 7607 7615
= 742 800
imp 7617 89
all 7618
imp 7619 89
* 376 589
s 7621
= 7 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 5
= 596 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
= 1242 7571
imp 7636 89
all 7637
imp 7638 89
+ 7576 1240
= 596 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7639 7645
imp 7646 89
imp 7635 7647
imp 7620 7648
* 276 596
s 7650
= 1578 7651
imp 7652 89
all 7653
imp 7654 89
* 1 7651
+ 7656 1576
= 767 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7655 7662
imp 7663 89
imp 776 7664
imp 2400 7665
all 7666
spec 7667 5 1724
spec 7649 1 7668
mp 1170 7669 1724
all 7605
imp 4640 810
all 7672
all 7673
= 742 2456
imp 7675 89
all 7676
imp 7677 89
imp 701 7635
imp 7678 7679
imp 7674 7680
s 1654
= 174 7682
imp 7683 89
all 7684
imp 7685 89
* 173 800
s 7687
= 7 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 5
= 1239 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
imp 7701 776
imp 7686 7702
all 7703
all 7704
imp 7355 776
imp 4600 7706
imp 7705 7707
all 7708
* 173 1239
s 7710
= 7 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 5
= 1575 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
imp 7724 809
imp 588 7725
all 7726
all 7727
imp 605 809
imp 817 7729
imp 7728 7730
all 7731
all 7732
* 173 1575
s 7734
= 7 7735
imp 7736 89
all 7737
imp 7738 89
* 1 7735
+ 7740 5
= 1654 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7739 7746
imp 7747 89
= 1239 598
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 595 7753
imp 7754 89
imp 7748 7755
imp 588 7756
all 7757
all 7758
= 767 720
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 718 7764
imp 7765 89
imp 7766 7701
imp 817 7767
imp 7759 7768
all 7769
all 7770
all 7771
* 173 1654
s 7773
= 7 7774
imp 7775 89
all 7776
imp 7777 89
* 1 7774
+ 7779 5
= 2035 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7778 7785
imp 7786 89
imp 7787 605
imp 588 7788
all 7789
all 7790
imp 824 7724
imp 817 7792
imp 7791 7793
all 7794
all 7795
all 7796
all 7797
= 2562 802
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 799 7803
imp 7804 89
imp 7805 605
imp 588 7806
all 7807
all 7808
= 1654 598
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 595 7814
imp 7815 89
imp 824 7816
imp 817 7817
imp 7809 7818
all 7819
all 7820
all 7821
all 7822
all 7823
spec 833 272 1724
spec 7824 132 7825
spec 7798 117 7826
spec 7772 17 7827
spec 7733 1286 7828
spec 7709 5 7829
spec 7681 1 7830
mp 7671 7831 1724
mp 3185 7832 1724
mp 271 7833 1724
mp 7355 7670 7834
mp 7559 7616 7835
intro 7836
= 25 767
imp 7838 89
all 7839
imp 7840 89
imp 2345 89
imp 7842 2751
imp 126 7843
spec 215 5 1724
spec 7844 596 7845
spec 3649 596 3650
mp 3185 7847 1724
mp 7841 7846 7848
mp 7544 7849 1724
mp 1170 7837 7850
mp 1104 1724 7851
intro 7852
* 17 1239
s 7854
+ 7855 1
s 6
* 7857 132
s 7858
= 7856 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 7854
= 272 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
subst 4475 5 596 1724 4477
* 4644 132
s 7874
= 1242 7875
imp 7876 89
all 7877
imp 7878 89
* 1 7875
+ 7880 1240
= 272 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7879 7886
imp 7887 89
* 2404 117
s 7889
= 7 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 5
= 132 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
= 3995 7890
imp 7904 89
all 7905
imp 7906 89
+ 7895 596
= 132 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7907 7913
imp 7914 89
+ 2404 1
* 2456 132
s 7917
= 7916 7918
imp 7919 89
all 7920
imp 7921 89
* 1 7918
+ 7923 767
= 272 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
= 7 7918
imp 7932 89
all 7933
imp 7934 89
+ 7923 5
= 272 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
= 596 1
imp 7943 7944
imp 7931 7945
* 2513 272
s 7947
= 174 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 17
= 589 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
= 7 7948
imp 7962 89
all 7963
imp 7964 89
+ 7953 5
= 589 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7965 7971
imp 7972 89
imp 7973 109
imp 7961 7974
all 7975
= 174 7622
imp 7977 89
all 7978
imp 7979 89
+ 7627 17
= 596 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7635 109
imp 7988 7989
all 7990
all 7991
= 767 539
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 537 7997
imp 7998 89
= 767 694
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 693 8004
imp 8005 89
imp 8006 109
imp 7999 8007
all 8008
all 8009
all 8010
spec 707 117 1724
spec 8011 17 8012
spec 7992 596 8013
spec 7976 589 8014
spec 7946 1 8015
* 2404 272
s 8017
= 3995 8018
imp 8019 89
all 8020
imp 8021 89
* 1 8018
+ 8023 596
= 589 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8022 8029
imp 8030 89
= 7916 2404
imp 8032 89
all 8033
imp 8034 89
+ 2456 1
= 8036 2456
imp 8037 89
all 8038
imp 8039 89
* 2456 589
s 8041
= 7 8042
imp 8043 89
all 8044
imp 8045 89
* 1 8042
+ 8047 5
= 596 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8046 8053
imp 8054 89
imp 8055 7943
imp 8040 8056
spec 7605 596 1724
spec 8057 589 8058
spec 97 1286 1724
mp 8035 8059 8060
mp 8031 8061 1724
mp 7915 8016 8062
= 174 502
imp 8064 89
all 8065
imp 8066 89
* 1 502
+ 8068 17
= 272 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 8067 8074
imp 8075 89
subst 8076 5 596 1724 1724
mp 7903 8063 8077
subst 7888 589 1 8078 1724
subst 7872 596 5 7873 8079
mp 1104 1724 8080
intro 8081
mp 7544 7853 8082
intro 8083
dne 8084
intro 8085
intro 8086
gen 8087
gen 8088
mp 6337 1724 8089
mp 7330 8090 1724
intro 8091
mp 7333 7542 8092
intro 8093
mp 7336 7499 8094
intro 8095
mp 7497 7498 8096
intro 8097
intro 8098
mp 7359 1724 1724
intro 8100
intro 8101
mp 7361 1724 8102
intro 8103
dne 8104
mp 7359 8099 8105
intro 8106
mp 7330 1724 1724
intro 8108
intro 8109
mp 7361 1724 8110
intro 8111
dne 8112
mp 7330 8107 8113
intro 8114
mp 7362 8115 1724
mp 7463 1724 8116
intro 8117
gen 8118
mp 7364 1724 8119
intro 8120
dne 8121
mp 7433 1724 8122
intro 8123
gen 8124
mp 7367 7406 8125
intro 8126
dne 8127
intro 8128
mp 756 1724 1724
intro 8130
intro 8131
mp 855 1724 8132
intro 8133
dne 8134
mp 756 8129 8135
intro 8136
mp 853 1724 1724
intro 8138
intro 8139
mp 855 1724 8140
intro 8141
dne 8142
mp 853 8137 8143
intro 8144
mp 856 1724 1724
intro 8146
intro 8147
mp 858 1724 8148
intro 8149
dne 8150
mp 856 8145 8151
intro 8152
mp 858 1724 6992
intro 8154
dne 8155
mp 252 8153 8156
intro 8157
mp 859 8158 1724
mp 7342 1724 8159
intro 8160
gen 8161
mp 861 1724 8162
intro 8163
dne 8164
mp 7315 1724 8165
intro 8166
gen 8167
mp 864 1724 8168
intro 8169
dne 8170
intro 8171
gen 8172
gen 8173
gen 8174
mp 908 7288 8175
intro 8176
* 376 596
s 8178
= 7 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 5
= 767 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
imp 8192 89
all 8193
imp 809 89
all 8195
imp 8196 89
= 1239 264
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 262 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
all 8207
spec 413 589 1724
spec 8208 272 8209
spec 8197 5 8210
= 174 8179
imp 8212 89
all 8213
imp 8214 89
+ 8184 17
= 767 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
* 638 767
s 8224
= 7 8225
imp 8226 89
all 8227
imp 8228 89
* 1 8225
+ 8230 5
= 800 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8229 8236
imp 8237 89
* 638 589
s 8239
= 174 8240
imp 8241 89
all 8242
imp 8243 89
* 1 8240
+ 8245 17
= 596 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8244 8251
imp 8252 89
= 7 8240
imp 8254 89
all 8255
imp 8256 89
+ 8245 5
= 596 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8257 8263
imp 8264 89
imp 8265 109
imp 8253 8266
* 640 596
s 8268
= 174 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 17
= 767 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
= 7 8269
imp 8283 89
all 8284
imp 8285 89
+ 8274 5
= 767 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8286 8292
imp 8293 89
imp 8294 109
imp 8282 8295
all 8296
* 376 767
s 8298
= 174 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 17
= 800 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
= 7 8299
imp 8313 89
all 8314
imp 8315 89
+ 8304 5
= 800 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8316 8322
imp 8323 89
imp 8324 109
imp 8312 8325
all 8326
all 8327
= 1239 539
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 537 8333
imp 8334 89
= 1239 694
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 693 8340
imp 8341 89
imp 8342 109
imp 8335 8343
all 8344
all 8345
all 8346
spec 707 272 1724
spec 8347 132 8348
spec 8328 17 8349
spec 8297 1 8350
spec 8267 5 8351
= 742 132
imp 8353 89
all 8354
imp 8355 89
= 639 272
imp 8357 89
all 8358
imp 8359 89
imp 8238 8265
imp 8360 8361
imp 760 7702
all 8363
spec 8364 17 1724
spec 8362 1 8365
mp 8356 8366 1724
mp 8192 8367 1724
mp 6697 8352 8368
mp 6880 8369 1724
subst 8238 1 5 8370 1724
mp 8223 1724 8371
intro 8372
gen 8373
mp 8194 8211 8374
intro 8375
dne 8376
intro 8377
intro 8378
intro 8379
gen 8380
gen 8381
gen 8382
gen 8383
gen 8384
gen 8385
gen 8386
mp 834 8177 8387
intro 8388
imp 441 361
imp 322 8390
all 8391
+ 272 17
+ 8393 1
= 8394 5
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8392 8399
imp 8400 89
imp 8401 89
imp 322 8402
imp 8403 89
imp 8404 89
all 8405
+ 589 117
+ 8407 1
= 8408 5
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 364 8413
imp 8414 89
imp 8415 89
imp 322 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
spec 374 118 1724
spec 8421 5 8422
imp 809 271
imp 1001 8424
all 8425
all 8426
imp 8427 89
imp 1071 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 776 727
imp 760 8437
all 8438
all 8439
imp 8440 89
all 8441
= 8 272
imp 8443 89
all 8444
imp 8445 89
imp 8446 361
imp 322 8447
all 8448
= 1569 5
imp 8450 89
all 8451
imp 8452 89
imp 809 727
imp 1001 8454
all 8455
all 8456
imp 8457 89
all 8458
imp 8459 89
imp 8453 8460
imp 8449 8461
imp 322 8462
imp 7701 727
imp 588 8464
all 8465
all 8466
imp 8467 89
all 8468
imp 8469 89
imp 4741 8470
imp 364 8471
imp 322 8472
all 8473
= 1575 598
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 595 8479
imp 8480 89
imp 8481 727
imp 588 8482
all 8483
all 8484
imp 8485 89
all 8486
imp 8487 89
imp 6747 8488
imp 364 8489
imp 322 8490
all 8491
all 8492
spec 740 132 1724
spec 8493 117 8494
spec 8474 17 8495
spec 8463 1 8496
mp 322 8497 1724
mp 8392 8498 1724
= 1334 8393
imp 8500 89
all 8501
imp 8502 89
= 1569 8407
imp 8504 89
all 8505
imp 8506 89
imp 8412 8453
imp 8507 8508
imp 113 4741
imp 2546 8510
all 8511
spec 130 132 1724
spec 8512 6004 8513
spec 8509 1 8514
= 6004 6004
spec 8501 5 1724
refl 6004
law 8518
mp 8516 8517 8519
intro 8520
mp 8503 8515 8521
mp 8398 8522 1724
mp 1971 8499 8523
= 3970 1175
imp 8525 89
all 8526
imp 8527 89
+ 1180 272
= 17 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8528 8534
imp 8535 89
imp 7701 271
imp 1170 8537
all 8538
all 8539
imp 8540 89
imp 8536 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
s 3677
= 639 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 132
= 5 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
= 132 7348
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 7346 8568
imp 8569 89
= 117 7348
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 7346 8575
imp 8576 89
imp 8570 8577
imp 1001 8578
all 8579
all 8580
imp 8581 89
imp 8563 8582
imp 8583 89
imp 8584 89
all 8585
imp 8446 493
imp 322 8587
all 8588
= 8 589
imp 8590 89
all 8591
imp 8592 89
imp 8593 574
imp 322 8594
all 8595
* 866 132
s 8597
= 174 8598
imp 8599 89
all 8600
imp 8601 89
* 1 8598
+ 8603 17
= 5 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8602 8609
imp 8610 89
= 272 598
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 595 8616
imp 8617 89
imp 8618 612
imp 1170 8619
all 8620
all 8621
imp 8622 89
imp 8611 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 357 8628
imp 8596 8629
imp 570 8630
imp 357 445
imp 322 8632
all 8633
= 5 6873
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 6872 8639
imp 8640 89
= 589 769
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 766 8646
imp 8647 89
= 117 769
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 766 8653
imp 8654 89
imp 8648 8655
imp 588 8656
all 8657
all 8658
imp 8659 89
imp 8641 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 441 8665
imp 8634 8666
imp 437 8667
all 8668
spec 628 1 1724
spec 627 5 8670
spec 8669 117 8671
spec 8631 17 8672
mp 318 8673 1724
mp 8589 8674 1724
= 8408 17
imp 8676 89
all 8677
imp 8678 89
= 118 8407
imp 8680 89
all 8681
imp 8682 89
+ 596 132
= 133 8684
imp 8685 89
all 8686
imp 8687 89
+ 8684 1
= 8689 5
imp 8690 89
all 8691
imp 8692 89
imp 8693 712
imp 8688 8694
= 1334 17
imp 8696 89
all 8697
imp 8698 89
imp 113 1971
imp 8699 8700
all 8701
spec 130 17 1724
spec 8702 8393 8703
spec 8695 5 8704
+ 17 272
= 8706 8393
spec 8681 272 1724
spec 5956 272 5957
mp 8707 8708 8709
intro 8710
mp 8683 8705 8711
mp 8679 8712 1724
mp 122 8675 8713
= 3981 1288
imp 8715 89
all 8716
imp 8717 89
+ 1293 589
= 17 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
imp 7724 271
imp 1282 8727
all 8728
all 8729
imp 8730 89
imp 8726 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
spec 8737 1 1724
imp 809 8577
imp 1001 8741
all 8742
all 8743
imp 8744 89
imp 8563 8745
imp 8746 89
spec 8544 17 1724
mp 8563 1724 1724
= 272 7628
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 7626 8754
imp 8755 89
= 132 7628
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 7626 8761
imp 8762 89
imp 8756 8763
imp 6743 8764
= 272 769
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 766 8770
imp 8771 89
imp 8648 8772
imp 1282 8773
all 8774
spec 8775 5 1724
spec 8765 1 8776
mp 1001 8777 1724
* 376 800
s 8779
= 7 8780
imp 8781 89
all 8782
imp 8783 89
* 1 8780
+ 8785 5
= 1239 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8784 8791
imp 8792 89
imp 8793 8756
imp 6743 8794
imp 7724 8648
imp 1282 8796
all 8797
spec 8798 5 1724
spec 8795 1 8799
mp 1001 8800 1724
mp 809 8801 1724
mp 8570 8778 8802
intro 8803
intro 8804
gen 8805
gen 8806
mp 8744 8749 8807
intro 8808
mp 8747 8748 8809
intro 8810
mp 8546 8740 8811
intro 8812
intro 8813
mp 8581 1724 1724
intro 8815
intro 8816
mp 8583 1724 8817
intro 8818
dne 8819
mp 8581 8814 8820
intro 8821
intro 8749
intro 8823
mp 8583 1724 8824
intro 8825
dne 8826
mp 8563 8822 8827
intro 8828
mp 8584 8829 1724
mp 8739 1724 8830
intro 8831
gen 8832
mp 8586 8714 8833
intro 8834
dne 8835
mp 8549 1724 8836
intro 8837
gen 8838
mp 8442 8524 8839
intro 8840
dne 8841
intro 8842
mp 8398 1724 1724
intro 8844
intro 8845
mp 8400 1724 8846
intro 8847
dne 8848
mp 8398 8843 8849
intro 8850
mp 8392 1724 1724
intro 8852
intro 8853
mp 8400 1724 8854
intro 8855
dne 8856
mp 8392 8851 8857
intro 8858
mp 8401 1724 1724
intro 8860
intro 8861
mp 8403 1724 8862
intro 8863
dne 8864
mp 8401 8859 8865
intro 8866
mp 322 1724 1724
intro 8868
intro 8869
mp 8403 1724 8870
intro 8871
dne 8872
mp 322 8867 8873
intro 8874
mp 8404 8875 1724
mp 8436 1724 8876
intro 8877
gen 8878
mp 8406 8423 8879
intro 8880
dne 8881
gen 8882
gen 8883
gen 8884
gen 8885
mp 793 8389 8886
intro 8887
= 174 132
imp 8889 89
all 8890
imp 8891 89
imp 776 8577
imp 8892 8893
all 8894
all 8895
imp 8896 89
all 8897
imp 8898 89
imp 357 8899
all 8900
= 25 17
imp 8902 89
all 8903
imp 8904 89
spec 8900 5 1724
spec 97 5 1724
mp 8905 8906 8907
intro 8908
= 174 638
imp 8910 89
all 8911
imp 8912 89
imp 8913 8893
all 8914
all 8915
imp 8916 89
all 8917
imp 8918 89
imp 500 8919
imp 8900 8920
all 8921
= 2 17
imp 8923 89
all 8924
imp 8925 89
imp 256 728
all 8927
all 8928
imp 8929 89
all 8930
imp 8931 89
imp 8926 8932
ind 8900
= 0 264
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 262 8939
imp 8940 89
imp 7355 8941
imp 256 8942
all 8943
all 8944
spec 8930 0 1724
= 174 17
imp 8947 89
all 8948
imp 8949 89
spec 186 5 1724
= 742 0
imp 8952 89
all 8953
imp 8954 89
imp 102 2751
imp 8955 8956
spec 6760 0 6761
spec 8957 5 8958
mp 256 8959 1724
spec 102 5 1724
mp 8926 8960 8961
mp 8950 8951 8962
intro 8963
dne 8964
intro 8965
intro 8966
gen 8967
gen 8968
mp 8945 8946 8969
intro 8970
intro 8971
mp 8933 8934 8972
mp 357 1724 1724
= 174 640
imp 8975 89
all 8976
imp 8977 89
imp 809 612
imp 8978 8979
all 8980
all 8981
imp 8982 89
all 8983
imp 8984 89
imp 7635 89
all 8986
imp 776 89
all 8988
imp 8989 89
= 800 264
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 262 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
all 9000
spec 413 272 1724
spec 9001 132 9002
spec 8990 5 9003
imp 7701 8655
imp 870 9005
all 9006
all 9007
imp 9008 89
all 9009
imp 9010 89
* 638 272
s 9012
= 174 9013
imp 9014 89
all 9015
imp 9016 89
* 1 9013
+ 9018 17
= 5 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9017 9024
imp 9025 89
imp 8772 8655
imp 760 9027
all 9028
all 9029
imp 9030 89
imp 9026 9031
imp 9032 89
imp 9033 89
all 9034
= 309 272
imp 9036 89
all 9037
imp 9038 89
imp 8446 2487
imp 322 9040
all 9041
* 640 589
s 9043
= 174 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 17
= 5 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
= 589 802
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 799 9062
imp 9063 89
= 117 802
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 799 9069
imp 9070 89
imp 9064 9071
imp 1001 9072
all 9073
all 9074
imp 9075 89
imp 9057 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 8446 9081
imp 9042 9082
imp 9039 9083
= 309 589
imp 9085 89
all 9086
imp 9087 89
= 59 596
imp 9089 89
all 9090
imp 9091 89
imp 357 9092
imp 322 9093
all 9094
= 5 8216
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 8215 9100
imp 9101 89
= 596 7694
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 7692 9107
imp 9108 89
= 117 7694
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 7692 9114
imp 9115 89
imp 9109 9116
imp 588 9117
all 9118
all 9119
imp 9120 89
imp 9102 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 8593 9126
imp 9095 9127
imp 9088 9128
all 9129
= 767 598
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 595 9135
imp 9136 89
imp 9137 612
imp 588 9138
all 9139
all 9140
imp 9141 89
imp 584 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 357 9147
imp 577 9148
imp 570 9149
all 9150
all 9151
spec 628 5 1724
spec 9152 117 9153
spec 9130 17 9154
spec 9084 1 9155
mp 437 9156 1724
= 8 596
imp 9158 89
all 9159
imp 9160 89
imp 9161 2487
imp 322 9162
spec 9163 1 1724
mp 322 9164 1724
= 133 589
imp 9166 89
all 9167
imp 9168 89
= 25 272
imp 9170 89
all 9171
imp 9172 89
imp 1971 113
imp 9173 9174
spec 130 1 1724
spec 129 117 9176
spec 9175 272 9177
mp 441 9178 1724
mp 9169 9179 1724
mp 8593 9165 9180
intro 9181
intro 9182
gen 9183
mp 448 9157 9184
= 1648 132
imp 9186 89
all 9187
imp 9188 89
imp 6747 113
imp 7841 9190
spec 129 589 9176
spec 9191 117 9192
* 638 596
s 9194
= 7 9195
imp 9196 89
all 9197
imp 9198 89
* 1 9195
+ 9200 5
= 767 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9199 9206
imp 9207 89
= 8 767
imp 9209 89
all 9210
imp 9211 89
imp 9208 9212
= 8 800
imp 9214 89
all 9215
imp 9216 89
imp 809 9217
all 9218
= 8 1239
imp 9220 89
all 9221
imp 9222 89
imp 8204 9223
all 9224
all 9225
spec 633 589 1724
spec 9226 272 9227
spec 9219 17 9228
spec 9213 1 9229
mp 7635 9230 1724
mp 9161 9193 9231
mp 9189 9232 1724
mp 441 9185 9233
imp 7724 9071
imp 1840 9235
all 9236
all 9237
imp 9238 89
all 9239
imp 9240 89
spec 9239 1 1724
= 5 272
imp 9243 89
= 742 596
imp 9245 89
all 9246
imp 9247 89
= 589 8317
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 8316 9253
imp 9254 89
= 132 8317
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 8316 9260
imp 9261 89
imp 9255 9262
imp 9248 9263
= 272 7694
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 7692 9269
imp 9270 89
imp 9109 9271
imp 1170 9272
all 9273
spec 9274 5 1724
spec 9264 1 9275
mp 760 9276 1724
* 376 1239
s 9278
= 7 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 5
= 1575 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
imp 9292 9255
imp 9248 9293
imp 7748 9109
imp 1170 9295
all 9296
spec 9297 5 1724
spec 9294 1 9298
mp 760 9299 1724
mp 7701 9300 1724
mp 8772 9277 9301
intro 9302
= 25 589
imp 9304 89
all 9305
imp 9306 89
spec 7844 272 7845
spec 3649 272 3650
mp 870 9309 1724
mp 9307 9308 9310
mp 9244 9311 1724
mp 760 9303 9312
mp 8655 1724 9313
intro 9314
* 6 767
s 9316
= 174 9317
imp 9318 89
all 9319
imp 9320 89
* 1 9317
+ 9322 17
= 132 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9321 9328
imp 9329 89
subst 4475 5 272 1724 4477
* 866 800
s 9332
= 7 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 5
= 1239 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
* 1286 767
s 9347
= 7 9348
imp 9349 89
all 9350
imp 9351 89
* 1 9348
+ 9353 5
= 132 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9352 9359
imp 9360 89
= 639 9333
imp 9362 89
all 9363
imp 9364 89
+ 9338 132
= 1239 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9365 9371
imp 9372 89
* 1286 1239
s 9374
= 3970 9375
imp 9376 89
all 9377
imp 9378 89
* 1 9375
+ 9380 272
= 1575 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
= 7 9375
imp 9389 89
all 9390
imp 9391 89
+ 9380 5
= 1575 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9392 9398
imp 9399 89
imp 9400 6434
imp 9388 9401
* 2404 1575
s 9403
= 174 9404
imp 9405 89
all 9406
imp 9407 89
* 1 9404
+ 9409 17
= 1654 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9408 9415
imp 9416 89
= 7 9404
imp 9418 89
all 9419
imp 9420 89
+ 9409 5
= 1654 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9421 9427
imp 9428 89
imp 9429 109
imp 9417 9430
all 9431
* 376 1654
s 9433
= 174 9434
imp 9435 89
all 9436
imp 9437 89
* 1 9434
+ 9439 17
= 2035 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9438 9445
imp 9446 89
= 7 9434
imp 9448 89
all 9449
imp 9450 89
+ 9439 5
= 2035 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9451 9457
imp 9458 89
imp 9459 109
imp 9447 9460
all 9461
all 9462
= 2562 539
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 537 9468
imp 9469 89
= 2562 694
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 693 9475
imp 9476 89
imp 9477 109
imp 9470 9478
all 9479
all 9480
all 9481
spec 707 800 1724
spec 9482 767 9483
spec 9463 272 9484
spec 9432 117 9485
spec 9402 1 9486
mp 9373 9487 1724
mp 9346 9488 1724
subst 9361 117 1 9489 1724
intro 9490
* 6 1239
s 9492
= 174 9493
imp 9494 89
all 9495
imp 9496 89
* 1 9493
+ 9498 17
= 1575 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 9497 9504
imp 9505 89
= 1 589
refl 272
law 9508
subst 9507 272 5 9331 9509
subst 9506 5 272 9510 1724
mp 9346 9491 9511
subst 9330 272 5 9331 9512
mp 8655 1724 9513
intro 9514
mp 9244 9315 9515
intro 9516
dne 9517
intro 9518
intro 9519
gen 9520
gen 9521
mp 9008 9242 9522
intro 9523
intro 9524
mp 9030 1724 1724
intro 9526
intro 9527
mp 9032 1724 9528
intro 9529
dne 9530
mp 9030 9525 9531
intro 9532
mp 9026 1724 1724
intro 9534
intro 9535
mp 9032 1724 9536
intro 9537
dne 9538
mp 9026 9533 9539
intro 9540
mp 9033 9541 1724
mp 9241 1724 9542
intro 9543
gen 9544
mp 9035 9234 9545
intro 9546
dne 9547
mp 9011 1724 9548
intro 9549
gen 9550
mp 8987 9004 9551
intro 9552
dne 9553
mp 8985 1724 9554
intro 9555
gen 9556
mp 8898 8974 9557
intro 9558
dne 9559
intro 9560
= 25 173
imp 9562 89
all 9563
imp 9564 89
imp 191 113
imp 9565 9566
spec 129 198 9176
spec 9567 17 9568
spec 107 1 1724
mp 107 9569 9570
mp 500 9571 1724
mp 357 9561 9572
intro 9573
intro 9574
gen 9575
mp 8922 8973 9576
mp 8901 8909 9577
intro 9578
intro 9579
intro 9580
gen 9581
gen 9582
gen 9583
gen 9584
mp 741 8888 9585
intro 9586
+ 547 5
= 9588 272
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 693 9593
imp 9594 89
+ 547 17
= 9596 272
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 537 9601
imp 9602 89
= 742 9013
imp 9604 89
all 9605
imp 9606 89
* 9013 1
+ 9608 117
= 9609 589
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9607 9614
imp 9615 89
= 7 9013
imp 9617 89
all 9618
imp 9619 89
+ 9608 5
= 9621 589
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9620 9626
imp 9627 89
imp 9628 2345
imp 9616 9629
* 9044 1
+ 9631 17
= 9632 596
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9048 9637
imp 9638 89
= 7 9044
imp 9640 89
all 9641
imp 9642 89
+ 9631 5
= 9644 596
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9643 9649
imp 9650 89
imp 9651 109
imp 9639 9652
all 9653
= 664 767
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 663 9659
imp 9660 89
= 382 767
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 380 9666
imp 9667 89
imp 9668 109
imp 9661 9669
all 9670
all 9671
spec 683 132 1724
spec 9672 257 9673
spec 9654 5 9674
spec 9630 1 9675
+ 9018 5
= 589 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9620 9682
imp 9683 89
imp 9684 9628
* 591 1
+ 9686 5
= 9687 596
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 595 9692
imp 9693 89
imp 605 9694
all 9695
= 767 264
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 262 9701
imp 9702 89
= 396 767
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 262 9708
imp 9709 89
imp 9703 9710
all 9711
all 9712
spec 688 132 1724
spec 9713 117 9714
spec 9696 17 9715
spec 9685 5 9716
mp 546 9717 1724
mp 9603 9676 9718
spec 9685 1 9716
mp 701 9720 1724
mp 9595 9719 9721
intro 9722
intro 9723
gen 9724
gen 9725
gen 9726
gen 9727
gen 9728
mp 708 9587 9729
intro 9730
mp 262 1724 1724
intro 9732
intro 9733
mp 270 1724 9734
intro 9735
dne 9736
mp 262 1724 9737
mp 268 1724 1724
intro 9739
intro 9740
mp 270 1724 9741
intro 9742
dne 9743
spec 9598 1 1724
* 505 5
+ 9746 17
= 9747 1
subst 2104 132 264 1724 2106
= 9747 42
= 547 538
spec 66 258 1724
spec 9751 1 9752
refl 396
law 9754
subst 9750 395 263 9753 9755
subst 9748 264 132 9749 9756
mp 397 9745 9757
intro 9758
mp 9600 1724 9759
intro 9760
gen 9761
mp 267 9744 9762
intro 9763
dne 9764
mp 400 9738 9765
intro 9766
intro 9767
gen 9768
gen 9769
gen 9770
gen 9771
mp 689 9731 9772
intro 9773
imp 650 89
all 9775
+ 645 17
= 646 9777
= 3929 5955
= 132 117
imp 9779 9780
= 5934 13
= 272 5
imp 9782 9783
all 9784
spec 46 117 1724
spec 9785 17 9786
spec 9781 645 9787
+ 6556 132
= 9789 1
= 589 1
* 640 1
+ 9792 117
+ 6556 117
= 9793 9794
imp 357 2345
imp 126 9796
spec 219 5 1724
spec 9797 1 9798
= 742 640
imp 9800 89
all 9801
imp 9802 89
= 639 866
imp 9804 89
all 9805
imp 9806 89
+ 1021 117
= 9808 589
+ 9792 132
= 9810 589
imp 9811 209
imp 9809 9812
imp 9807 9813
= 3970 1286
imp 9815 89
all 9816
imp 9817 89
+ 1174 132
= 9819 596
* 866 1
+ 9821 272
= 9822 596
imp 9823 209
imp 9820 9824
imp 9818 9825
all 9826
= 3981 2404
imp 9828 89
all 9829
imp 9830 89
+ 1287 272
= 9832 767
* 1286 1
+ 9834 17
= 9835 767
imp 9836 209
imp 9833 9837
imp 9831 9838
all 9839
all 9840
= 639 2456
imp 9842 89
all 9843
imp 9844 89
+ 2405 117
= 9846 800
* 2404 1
+ 9848 17
= 9849 800
imp 9850 209
imp 9847 9851
imp 9845 9852
all 9853
all 9854
all 9855
= 646 1239
= 649 1239
imp 9858 209
imp 9857 9859
imp 644 9860
all 9861
all 9862
all 9863
all 9864
spec 658 272 1724
spec 9865 132 9866
spec 9856 17 9867
spec 9841 117 9868
spec 9827 1 9869
spec 9814 5 9870
mp 9803 9871 1724
mp 650 9872 1724
mp 647 9873 1724
mp 113 9799 9874
= 3970 866
imp 9876 89
all 9877
imp 9878 89
= 9789 589
= 9793 589
imp 9881 357
imp 9880 9882
imp 9879 9883
= 3981 1286
imp 9885 89
all 9886
imp 9887 89
+ 1174 272
= 9889 596
+ 9821 132
= 9891 596
imp 9892 209
imp 9890 9893
imp 9888 9894
all 9895
= 3995 2404
imp 9897 89
all 9898
imp 9899 89
+ 1287 589
= 9901 767
imp 9902 9837
imp 9900 9903
all 9904
all 9905
spec 9856 117 9867
spec 9906 17 9907
spec 9896 5 9908
spec 9884 1 9909
mp 644 9910 1724
mp 647 9911 1724
mp 650 9912 1724
mp 209 9875 9913
subst 4475 5 1 9914 4477
subst 2155 1 5 9915 2204
refl 9777
law 9917
subst 9795 5 1 9916 9918
= 1 9808
refl 649
law 9921
subst 9920 649 272 1724 9922
subst 9791 649 9777 9919 9923
subst 9790 272 9777 9924 1724
mp 9778 9788 9925
mp 6433 1724 9926
intro 9927
gen 9928
mp 9776 1724 9929
intro 9930
dne 9931
mp 37 1724 9932
intro 9933
gen 9934
mp 667 1724 9935
intro 9936
dne 9937
intro 9938
mp 675 1724 1724
intro 9940
intro 9941
mp 677 1724 9942
intro 9943
dne 9944
mp 675 9939 9945
intro 9946
mp 380 1724 1724
intro 9948
intro 9949
mp 677 1724 9950
intro 9951
dne 9952
mp 380 9947 9953
intro 9954
mp 678 9955 1724
intro 9956
mp 668 1724 1724
intro 9958
intro 9959
mp 670 1724 9960
intro 9961
dne 9962
mp 668 9957 9963
intro 9964
mp 663 1724 1724
intro 9966
intro 9967
mp 670 1724 9968
intro 9969
dne 9970
mp 663 9965 9971
intro 9972
mp 671 9973 1724
intro 9974
intro 9975
gen 9976
gen 9977
gen 9978
gen 9979
mp 684 9774 9980
intro 9981
s 9789
+ 9983 1
= 9984 9789
imp 9985 89
all 9986
imp 9987 89
spec 186 646 1724
+ 9808 1
= 9990 9789
imp 9991 89
all 9992
imp 9993 89
= 9984 9808
imp 9995 89
all 9996
imp 9997 89
+ 6918 272
s 9999
+ 10000 1
+ 3986 132
= 10001 10002
imp 10003 89
all 10004
imp 10005 89
+ 10002 1
= 10007 5
imp 10008 89
all 10009
imp 10010 89
= 10001 5
imp 10012 89
all 10013
imp 10014 89
imp 10011 10015
imp 10006 10016
* 1286 132
+ 10018 589
s 10019
+ 10020 1
= 10021 17
imp 10022 89
all 10023
imp 10024 89
= 10021 5
imp 10026 89
all 10027
imp 10028 89
imp 113 10029
imp 10025 10030
all 10031
s 646
spec 130 10033 1724
spec 10032 649 10034
spec 10017 646 10035
+ 6556 640
+ 10037 1
= 10038 9808
imp 10039 89
all 10040
imp 10041 89
= 9984 10037
imp 10043 89
all 10044
imp 10045 89
+ 6918 866
= 10001 10047
imp 10048 89
all 10049
imp 10050 89
+ 10047 1
= 10052 5
imp 10053 89
all 10054
imp 10055 89
imp 10056 10015
imp 10051 10057
+ 645 638
spec 10032 10059 10034
spec 10058 649 10060
+ 6556 638
+ 10062 1
= 10063 10037
imp 10064 89
all 10065
imp 10066 89
= 9984 10062
imp 10068 89
all 10069
imp 10070 89
+ 6918 640
= 10001 10072
imp 10073 89
all 10074
imp 10075 89
+ 10072 1
= 10077 5
imp 10078 89
all 10079
imp 10080 89
imp 10081 10015
imp 10076 10082
+ 645 376
spec 10032 10084 10034
spec 10083 10059 10085
= 10033 10084
= 9983 1
imp 10088 10015
spec 115 10033 1724
spec 10089 10084 10090
= 1 10062
addS 645 117
law 10093
refl 10084
law 10095
subst 10092 10084 10033 10094 10096
mp 10087 10091 10097
mp 10071 10086 10098
+ 6556 1
= 10100 6556
imp 10101 89
all 10102
imp 10103 89
+ 6918 1
= 10105 6918
imp 10106 89
all 10107
imp 10108 89
= 3970 5
imp 10110 89
all 10111
imp 10112 89
+ 6918 5
= 10077 10114
imp 10115 89
all 10116
imp 10117 89
imp 10113 10118
imp 10109 10119
+ 10018 1
= 10121 10018
imp 10122 89
all 10123
imp 10124 89
+ 10018 17
+ 10126 1
+ 10018 5
= 10127 10128
imp 10129 89
all 10130
imp 10131 89
imp 113 10132
imp 10125 10133
all 10134
+ 8017 1
= 10136 117
imp 10137 89
all 10138
imp 10139 89
+ 8017 17
+ 10141 1
= 10142 140
imp 10143 89
all 10144
imp 10145 89
imp 113 10146
imp 10140 10147
all 10148
all 10149
spec 149 645 1724
spec 10150 645 10151
spec 10135 376 10152
spec 10120 638 10153
spec 97 645 1724
mp 10104 10154 10155
mp 644 10156 1724
mp 10067 10099 10157
mp 10046 10061 10158
+ 1021 1
= 10160 9808
imp 10161 89
all 10162
imp 10163 89
= 10038 1021
imp 10165 89
all 10166
imp 10167 89
= 10052 3986
imp 10169 89
all 10170
imp 10171 89
= 3987 5
imp 10173 89
all 10174
imp 10175 89
imp 10176 10056
imp 10172 10177
+ 10018 1286
+ 10179 1
= 10180 17
imp 10181 89
all 10182
imp 10183 89
= 10180 5
imp 10185 89
all 10186
imp 10187 89
imp 113 10188
imp 10184 10189
all 10190
spec 130 10059 1724
spec 10191 648 10192
spec 10178 649 10193
* 640 173
+ 10195 1
= 10196 1021
imp 10197 89
all 10198
imp 10199 89
= 10038 10195
imp 10201 89
all 10202
imp 10203 89
* 866 376
= 10052 10205
imp 10206 89
all 10207
imp 10208 89
+ 10205 1
= 10210 5
imp 10211 89
all 10212
imp 10213 89
imp 10214 10056
imp 10209 10215
* 638 6
spec 10191 10217 10192
spec 10216 648 10218
= 10059 10217
= 10037 1
imp 10221 10056
spec 115 10059 1724
spec 10222 10217 10223
= 1 10195
mulS 638 5
law 10226
refl 10217
law 10228
subst 10225 10217 10059 10227 10229
mp 10220 10224 10230
mp 10204 10219 10231
= 10210 1174
imp 10233 89
all 10234
imp 10235 89
imp 2751 10236
imp 6917 10237
= 3995 1286
imp 10239 89
all 10240
imp 10241 89
= 4001 1287
imp 10243 89
all 10244
imp 10245 89
imp 113 10246
imp 10242 10247
all 10248
= 7916 117
imp 10250 89
all 10251
imp 10252 89
* 2404 17
+ 10254 1
= 10255 153
imp 10256 89
all 10257
imp 10258 89
imp 113 10259
imp 10253 10260
all 10261
all 10262
spec 162 638 1724
spec 10263 638 10264
spec 10249 6 10265
spec 10238 1 10266
mp 6913 10267 6951
mp 191 10268 1724
mp 10200 10232 10269
mp 10168 10194 10270
= 649 649
spec 10162 17 1724
mp 10272 10273 9922
intro 10274
mp 10164 10271 10275
mp 10042 10159 10276
mp 9998 10036 10277
= 649 646
= 9808 1
imp 10280 10011
spec 115 649 1724
spec 10281 646 10282
= 1 9789
refl 646
law 10285
subst 10284 646 272 1724 10286
subst 10280 272 646 10287 1724
mp 10279 10283 10288
mp 9994 10278 10289
mp 9988 9989 10290
intro 10291
imp 209 89
spec 636 1 1724
spec 635 5 10294
mp 10293 10295 1724
mp 191 10292 10296
intro 10297
dne 10298
intro 10299
intro 10300
intro 10301
gen 10302
gen 10303
gen 10304
gen 10305
gen 10306
gen 10307
mp 659 9982 10308
intro 10309
imp 2155 89
spec 215 1 1724
spec 214 5 10312
imp 365 357
spec 211 5 1724
spec 10314 1 10315
mp 205 10316 1724
mp 209 10313 10317
imp 2345 126
spec 115 5 1724
spec 10319 1 10320
subst 2155 1 5 1724 2204
mp 109 10321 10322
mp 113 1724 10323
intro 10324
mp 10311 10318 10325
intro 10326
gen 10327
gen 10328
mp 637 10310 10329
intro 10330
+ 5 263
= 10332 132
spec 9171 263 1724
* 5 505
+ 17 10335
= 10336 1
= 25 42
spec 15 5 1724
spec 10338 263 10339
subst 10337 264 132 9749 10340
mp 10333 10334 10341
intro 10342
mp 9173 1724 10343
intro 10344
gen 10345
mp 267 9744 10346
intro 10347
dne 10348
intro 10349
gen 10350
gen 10351
gen 10352
gen 10353
mp 634 10331 10354
intro 10355
* 6 272
s 10357
* 10358 1
* 9013 17
s 10360
= 10359 10361
imp 10362 89
all 10363
imp 10364 89
imp 3637 10365
all 10366
imp 10367 89
all 10368
imp 209 445
imp 322 10370
all 10371
* 6 589
s 10373
* 10374 1
* 7622 17
s 10376
= 10375 10377
imp 10378 89
all 10379
imp 10380 89
imp 500 10381
all 10382
imp 10383 89
all 10384
imp 10385 89
imp 10372 10386
imp 437 10387
spec 519 17 1724
spec 10388 5 10389
mp 570 10390 1724
mp 577 10391 1724
+ 9018 117
= 5 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 9607 10398
imp 10399 89
imp 776 8655
imp 760 10401
all 10402
all 10403
imp 10404 89
imp 10400 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
s 9746
* 504 272
+ 10412 17
* 10411 10413
+ 272 10414
= 10415 539
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 537 10420
imp 10421 89
* 9044 117
s 10423
* 9043 596
+ 10425 132
* 10424 10426
+ 596 10427
= 10428 598
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 595 10433
imp 10434 89
imp 605 10435
imp 588 10436
all 10437
all 10438
imp 10439 89
imp 10422 10440
imp 10441 89
s 395
* 257 132
+ 10444 5
* 10443 10445
+ 132 10446
spec 10408 10447 1724
= 25 504
imp 10449 89
all 10450
imp 10451 89
imp 126 3648
spec 180 5 1724
spec 10453 257 10454
= 133 504
imp 10456 89
all 10457
imp 10458 89
= 25 132
imp 10460 89
all 10461
imp 10462 89
= 118 272
imp 10464 89
all 10465
imp 10466 89
imp 1971 126
imp 10467 10468
imp 113 712
imp 1319 10470
all 10471
spec 130 5 1724
spec 10472 117 10473
spec 10469 257 10474
mp 10463 10475 1724
+ 7520 1
= 10477 504
imp 10478 89
all 10479
imp 10480 89
= 133 7520
imp 10482 89
all 10483
imp 10484 89
* 51 272
= 1334 10486
imp 10487 89
all 10488
imp 10489 89
+ 10486 1
= 10491 5
imp 10492 89
all 10493
imp 10494 89
imp 10495 1971
imp 10490 10496
imp 113 8453
imp 2493 10498
all 10499
spec 130 117 1724
spec 10500 2973 10501
spec 10497 257 10502
= 117 2973
imp 6434 1971
spec 115 117 1724
spec 10505 2973 10506
= 1 7520
spec 56 117 1724
refl 2973
law 10510
subst 10508 2973 117 10509 10511
mp 10504 10507 10512
mp 10485 10503 10513
= 133 132
imp 10515 89
all 10516
imp 10517 89
= 309 376
imp 10519 89
all 10520
imp 10521 89
= 309 638
imp 10523 89
all 10524
imp 10525 89
= 10491 645
imp 10527 89
all 10528
imp 10529 89
imp 1971 10530
imp 10526 10531
= 309 640
imp 10533 89
all 10534
imp 10535 89
+ 2895 1
= 10537 1021
imp 10538 89
all 10539
imp 10540 89
imp 113 10541
imp 10536 10542
all 10543
= 10537 153
imp 10545 89
all 10546
imp 10547 89
imp 113 10548
imp 570 10549
all 10550
all 10551
spec 162 51 1724
spec 10552 173 10553
spec 10544 117 10554
spec 10532 117 10555
spec 313 17 1724
mp 10522 10556 10557
spec 97 117 1724
mp 10518 10558 10559
mp 10481 10514 10560
mp 10459 10476 10561
mp 10452 10455 10562
mp 537 1724 10563
* 1 10445
+ 10565 132
* 10566 258
+ 10567 5
= 10447 10568
spec 10417 10566 1724
s 547
* 10571 10413
+ 272 10572
* 1 10413
+ 10574 272
* 10575 505
+ 10576 17
= 10573 10577
s 9608
* 9012 589
+ 10580 5
* 10579 10581
+ 589 10582
* 1 10581
+ 10584 589
* 10585 9013
+ 10586 5
= 10583 10587
all 10588
s 9631
* 9043 17
+ 10591 5
* 10590 10592
+ 17 10593
* 1 10592
+ 10595 17
* 10596 9044
+ 10597 5
= 10594 10598
all 10599
all 10600
spec 532 257 1724
spec 10601 132 10602
spec 10589 5 10603
spec 10578 1 10604
mp 10569 10570 10605
intro 10606
mp 10419 10564 10607
intro 10608
mp 10422 1724 10609
= 9686 10427
imp 10611 89
all 10612
imp 10613 89
* 8179 1
= 10615 5
imp 10616 89
all 10617
imp 10618 89
+ 767 5
= 10620 8216
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 8215 10625
imp 10626 89
imp 10619 10627
imp 8223 10628
+ 10580 117
* 10361 10630
= 174 8225
imp 10632 89
all 10633
imp 10634 89
+ 8230 17
= 800 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10635 10641
imp 10642 89
* 8225 1
= 10644 5
imp 10645 89
all 10646
imp 10647 89
+ 800 5
= 10649 10636
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 10635 10654
imp 10655 89
imp 10648 10656
imp 10643 10657
all 10658
= 174 8780
imp 10660 89
all 10661
imp 10662 89
+ 8785 17
= 1239 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
* 8780 1
= 10672 5
imp 10673 89
all 10674
imp 10675 89
+ 1239 5
= 10677 10664
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10663 10682
imp 10683 89
imp 10676 10684
imp 10671 10685
all 10686
all 10687
= 1575 539
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 537 10693
imp 10694 89
+ 1575 5
= 10696 539
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 537 10701
imp 10702 89
imp 551 10703
imp 10695 10704
all 10705
all 10706
all 10707
spec 565 589 1724
spec 10708 272 10709
spec 10688 5 10710
spec 10659 1 10711
spec 10629 10631 10712
mp 605 10713 1724
= 9686 10424
imp 10715 89
all 10716
imp 10717 89
* 866 596
s 10719
* 10720 132
s 10721
= 10615 10722
imp 10723 89
all 10724
imp 10725 89
* 10722 5
= 10615 10727
imp 10728 89
all 10729
imp 10730 89
imp 10726 10731
= 10644 17
imp 10733 89
all 10734
imp 10735 89
= 10644 69
imp 10737 89
all 10738
imp 10739 89
imp 10736 10740
all 10741
spec 342 10358 1724
spec 10742 10361 10743
spec 10732 10630 10744
= 7 589
imp 10746 89
all 10747
imp 10748 89
* 6 596
s 10750
* 10751 1
= 10752 10722
imp 10753 89
all 10754
imp 10755 89
imp 10749 10756
spec 10757 5 1724
mp 588 10758 1724
mp 10718 10745 10759
mp 10614 10714 10760
intro 10761
intro 10762
gen 10763
gen 10764
mp 10439 10610 10765
intro 10766
mp 10442 10448 10767
intro 10768
mp 10410 1724 10769
intro 10770
gen 10771
mp 10369 10392 10772
intro 10773
dne 10774
intro 10775
intro 10776
intro 10777
gen 10778
gen 10779
gen 10780
gen 10781
mp 629 10356 10782
intro 10783
mp 537 1724 1724
intro 10785
intro 10786
mp 545 1724 10787
intro 10788
dne 10789
mp 537 1724 10790
mp 543 1724 1724
intro 10792
intro 10793
mp 545 1724 10794
intro 10795
dne 10796
+ 589 17
= 10798 10393
imp 10799 89
all 10800
imp 10801 89
= 9608 17
imp 10803 89
all 10804
+ 596 117
+ 9049 132
= 10806 10807
imp 10808 89
all 10809
imp 10810 89
* 8 9013
+ 10812 117
= 10798 10813
spec 10809 8 1724
* 18 9044
+ 10816 132
= 5955 10817
* 5 9013
+ 10819 117
= 1 596
refl 589
law 10822
subst 10821 589 10820 1724 10823
* 17 9044
+ 10825 132
+ 10826 1
= 10827 10817
* 9044 5
= 1 10829
refl 9608
law 10831
subst 10830 9608 17 1724 10832
subst 2145 17 9608 10833 2147
+ 10826 10829
= 10835 1
* 1 5055
* 5 5055
+ 273 117
+ 10838 10839
+ 5 10840
+ 5046 10841
+ 10837 10842
+ 1 10843
= 1 10817
= 10817 1
+ 10838 273
+ 5 10847
+ 5046 10848
+ 10837 10849
+ 1 10850
+ 10851 117
* 272 589
* 5 10853
* 17 10853
+ 10855 6435
+ 17 10856
+ 927 10857
+ 10854 10858
+ 5 10859
+ 10860 132
= 10861 1
+ 10850 117
+ 1 10863
+ 10859 132
+ 5 10865
= 10866 8
= 10865 1
+ 10849 117
+ 10837 10869
+ 10858 132
+ 10854 10871
+ 10854 1
= 10872 10873
= 10871 1
+ 10848 117
+ 5046 10876
+ 10857 132
+ 927 10878
+ 927 1
= 10879 10880
= 10878 1
+ 10847 117
+ 5 10883
+ 10856 132
+ 17 10885
= 10886 25
+ 10856 1
+ 6435 1
+ 10855 10889
= 10888 10890
* 589 596
* 117 10892
+ 10893 5
+ 10894 1
+ 10893 8
= 10895 10896
all 10897
spec 23 10838 1724
spec 10898 273 10899
spec 10891 117 10900
refl 10884
law 10902
subst 10887 10883 10840 10901 10903
+ 10857 1
+ 17 10888
= 10905 10906
+ 117 8
= 164 10908
all 10909
spec 23 5 1724
spec 10910 10847 10911
spec 10907 117 10912
subst 10882 10884 10841 10904 10913
refl 10877
law 10915
subst 10881 10876 10841 10914 10916
+ 10858 1
+ 927 10905
= 10918 10919
+ 4440 5
+ 10921 1
+ 4440 8
= 10922 10923
all 10924
spec 23 5046 1724
spec 10925 10848 10926
spec 10920 117 10927
subst 10875 10877 10842 10917 10928
refl 10870
law 10930
subst 10874 10869 10842 10929 10931
+ 10859 1
+ 10854 10918
= 10933 10934
* 17 10892
+ 10936 5
+ 10937 1
+ 10936 8
= 10938 10939
all 10940
spec 23 10837 1724
spec 10941 10849 10942
spec 10935 117 10943
subst 10868 10870 10843 10932 10944
refl 10864
law 10946
subst 10867 10863 10843 10945 10947
+ 10860 1
+ 5 10933
= 10949 10950
spec 23 1 1724
spec 22 10850 10952
spec 10951 117 10953
subst 10862 10864 10844 10948 10954
= 10817 3929
= 10816 1
+ 5055 272
+ 51 10958
* 13 10959
+ 5 17
+ 10853 589
+ 51 10962
* 10961 10963
= 10964 1
+ 10837 5046
+ 1 10966
+ 10967 10848
+ 10854 927
+ 5 10969
+ 10970 10857
= 10971 1
+ 10966 10848
+ 1 10973
+ 10969 10857
+ 5 10975
= 10976 8
+ 10969 1
+ 10854 10880
= 10978 10979
spec 10941 5046 10942
spec 10980 10848 10981
refl 10974
law 10983
subst 10977 10973 10850 10982 10984
+ 10970 1
+ 5 10978
= 10986 10987
spec 22 10966 10952
spec 10988 10848 10989
subst 10972 10974 10851 10985 10990
* 1 10959
* 5 10959
+ 10992 10993
* 5 10963
* 17 10963
+ 10995 10996
= 10997 1
+ 10967 10993
+ 10970 10996
= 11000 10986
= 10996 1
* 5 51
* 5 10958
+ 11003 11004
* 17 51
* 17 10962
+ 11006 11007
= 11008 1
+ 5 11004
+ 17 11007
= 11011 25
+ 10853 1
* 17 11013
+ 10855 70
= 11014 11015
* 117 8
+ 153 331
= 11017 11018
all 11019
spec 74 5 1724
spec 11020 5055 11021
spec 11016 272 11022
refl 11010
law 11024
subst 11012 11004 10847 11023 11025
+ 1 11007
= 11008 11027
refl 11005
law 11029
subst 11028 11003 5 5681 11030
subst 11009 11010 10848 11026 11031
* 17 309
+ 11006 70
= 11033 11034
spec 11020 51 11021
spec 11035 10958 11036
subst 11002 11005 10848 11032 11037
refl 10999
law 11039
subst 11001 10993 10848 11038 11040
+ 1 10996
= 10997 11042
= 10995 1
* 1 10958
+ 52 11045
* 5 10962
+ 11003 11047
= 11048 1
+ 1 11045
+ 5 11047
= 11051 8
* 5 11013
+ 10854 59
= 11053 11054
spec 74 1 1724
spec 73 5055 11056
spec 11055 272 11057
refl 11050
law 11059
subst 11052 11045 10966 11058 11060
+ 1 11047
= 11048 11062
spec 53 1 1724
refl 11046
law 11065
subst 11063 52 1 11064 11066
subst 11049 11050 10967 11061 11067
* 5 309
+ 11003 59
= 11069 11070
spec 73 51 11056
spec 11071 10958 11072
subst 11044 11046 10967 11068 11073
refl 10994
law 11075
subst 11043 10992 10967 11074 11076
subst 10998 10999 10968 11041 11077
* 10961 1
+ 59 70
= 11079 11080
spec 80 1 1724
spec 79 5 11082
spec 11081 10959 11083
subst 10965 10994 10968 11078 11084
subst 10965 10968 10851 10991 11085
* 13 9013
* 10961 9044
= 11088 11079
= 9044 1
+ 10958 51
+ 10962 51
= 11092 1
+ 51 272
+ 5055 11094
+ 10853 309
+ 51 11013
= 11096 11097
+ 10892 8
+ 10892 1
+ 5 11100
= 11099 11101
all 11102
spec 34 5055 1724
spec 11103 51 11104
spec 11098 272 11105
+ 5055 5994
+ 589 51
+ 10853 11108
= 11109 11013
+ 1 589
= 1569 11111
spec 15 272 1724
spec 11112 51 11113
refl 11107
law 11115
subst 11110 5994 11094 11114 11116
+ 10962 1
+ 10853 1569
= 11118 11119
+ 10892 5
+ 11121 1
= 11122 11099
all 11123
spec 23 5055 1724
spec 11124 272 11125
spec 11120 51 11126
subst 11093 11107 11095 11117 11127
subst 11093 11095 10959 11106 11128
s 10958
= 1 11092
+ 10958 0
s 11132
+ 10962 0
s 11134
= 11135 198
add0 10958
law 11137
refl 11133
law 11139
subst 11136 11132 10958 11138 11140
addS 10958 0
law 11142
subst 11093 11133 11130 11141 11143
refl 11091
law 11145
subst 11131 11091 11130 11144 11146
= 9044 198
= 9043 1
* 3895 272
* 11094 589
= 11151 1
+ 272 5055
spec 11112 5055 11113
+ 10486 5055
* 51 589
+ 11156 10853
+ 1 10853
= 11157 11158
spec 56 272 1724
refl 11155
law 11161
subst 11159 10486 272 11160 11162
* 11094 1
+ 55 1273
= 11164 11165
spec 3921 132 3922
spec 11166 272 11167
subst 11152 11155 11153 11163 11168
subst 11152 11153 10958 11154 11169
= 9043 3281
= 640 1
= 1 5994
= 5994 1
= 5609 198
add0 132
law 11176
refl 3939
law 11178
subst 11175 3938 132 11177 11179
addS 132 0
law 11181
subst 11174 3939 638 11180 11182
refl 3933
law 11184
subst 11173 3933 638 11183 11185
subst 11172 3933 3895 5997 11186
refl 9012
law 11188
subst 11171 638 3895 11187 11189
subst 11149 11150 10958 11170 11190
refl 9013
law 11192
subst 11148 9012 10958 11191 11193
subst 11090 11130 11091 11147 11194
subst 11090 11091 10959 11129 11195
refl 11087
law 11197
subst 11089 9013 10959 11196 11198
= 10816 9049
spec 10338 1 10339
refl 10812
law 11202
subst 11200 8 13 11201 11203
subst 10957 11087 10960 11199 11204
subst 10957 10960 10851 11086 11205
refl 10813
law 11207
subst 10956 10812 10851 11206 11208
subst 10846 10852 10844 10955 11209
subst 10845 10813 10844 11210 11208
+ 10841 10967
+ 6435 132
+ 10855 11213
+ 17 11214
+ 11215 10970
= 11216 1
+ 5046 10840
+ 10837 11218
+ 1 11219
+ 5 11220
+ 927 11214
+ 10854 11222
+ 5 11223
+ 17 11224
= 11225 1
+ 5 11219
+ 1 11227
+ 17 11223
+ 5 11229
= 11230 8
= 11229 1
+ 5 11218
+ 10837 11233
+ 17 11222
+ 10854 11235
= 11236 10873
+ 17 10880
+ 927 25
= 11238 11239
+ 5 118
= 10908 11241
all 11242
spec 34 5 1724
spec 11243 5046 11244
spec 11240 10840 11245
refl 11234
law 11247
subst 11237 11233 10842 11246 11248
+ 17 10873
+ 10854 25
= 11250 11251
spec 11243 10837 11244
spec 11252 11218 11253
subst 11232 11234 10843 11249 11254
refl 11228
law 11256
subst 11231 11227 10843 11255 11257
spec 11243 1 11244
spec 32 11219 11259
subst 11226 11228 10844 11258 11260
+ 10840 10967
+ 5 11262
+ 11214 10970
+ 17 11264
= 11265 25
= 11264 1
+ 5046 10839
+ 10837 11268
+ 1 11269
+ 10838 11270
+ 927 11213
+ 10854 11272
+ 5 11273
+ 10855 11274
= 11275 1
+ 10838 11269
+ 1 11277
+ 10855 11273
+ 5 11279
= 11280 8
= 11279 1
+ 10838 11268
+ 10837 11283
+ 10855 11272
+ 10854 11285
= 11286 10873
+ 10855 10880
+ 10855 1
+ 927 11289
= 11288 11290
+ 10893 1
+ 5 11292
= 10896 11293
all 11294
spec 34 10838 1724
spec 11295 5046 11296
spec 11291 10839 11297
refl 11284
law 11299
subst 11287 11283 11218 11298 11300
+ 10855 10873
+ 10854 11289
= 11302 11303
spec 11295 10837 11296
spec 11304 11268 11305
subst 11282 11284 11219 11301 11306
refl 11278
law 11308
subst 11281 11277 11219 11307 11309
+ 10855 8
+ 5 11289
= 11311 11312
spec 11295 1 11296
spec 11313 11269 11314
subst 11276 11278 11220 11310 11315
+ 10839 10967
+ 10838 11317
+ 11213 10970
+ 10855 11319
= 11320 11289
= 11319 1
+ 5046 117
+ 10837 11323
+ 1 11324
+ 273 11325
+ 927 132
+ 10854 11327
+ 5 11328
+ 6435 11329
= 11330 1
+ 273 11324
+ 1 11332
+ 6435 11328
+ 5 11334
= 11335 8
= 11334 1
+ 273 11323
+ 10837 11338
+ 6435 11327
+ 10854 11340
= 11341 10873
+ 6435 10880
+ 927 10889
= 11343 11344
+ 7242 8
+ 7242 1
+ 5 11347
= 11346 11348
all 11349
spec 34 273 1724
spec 11350 5046 11351
spec 11345 117 11352
refl 11339
law 11354
subst 11342 11338 11268 11353 11355
+ 6435 10873
+ 10854 10889
= 11357 11358
spec 11350 10837 11351
spec 11359 11323 11360
subst 11337 11339 11269 11356 11361
refl 11333
law 11363
subst 11336 11332 11269 11362 11364
+ 6435 8
+ 5 10889
= 11366 11367
spec 11350 1 11351
spec 11368 11324 11369
subst 11331 11333 11270 11365 11370
+ 117 10967
+ 273 11372
+ 132 10970
+ 6435 11374
= 11375 10889
= 11374 1
+ 117 10966
+ 1 11378
+ 132 10969
+ 5 11380
= 11381 8
= 11380 1
+ 117 5046
+ 10837 11384
+ 132 927
+ 10854 11386
= 11387 10873
spec 3930 5046 3931
refl 11385
law 11390
subst 11388 11384 11323 11389 11391
+ 132 10873
+ 10854 133
= 11393 11394
+ 272 8
+ 5 1334
= 11396 11397
all 11398
spec 34 117 1724
spec 11399 10837 11400
spec 11395 5046 11401
subst 11383 11385 11324 11392 11402
refl 11379
law 11404
subst 11382 11378 11324 11403 11405
spec 11399 1 11400
spec 5988 10966 11407
subst 11377 11379 11325 11406 11408
refl 11373
law 11410
subst 11376 11372 11325 11409 11411
+ 11213 1
+ 6435 133
= 11413 11414
+ 7242 5
+ 11416 1
= 11417 11346
all 11418
spec 23 273 1724
spec 11419 117 11420
spec 11415 10967 11421
subst 11322 11373 11326 11412 11422
subst 11322 11326 11270 11371 11423
refl 11318
law 11425
subst 11321 11317 11270 11424 11426
+ 11214 1
+ 10855 11413
= 11428 11429
spec 10898 10839 10899
spec 11430 10967 11431
subst 11267 11318 11271 11427 11432
subst 11267 11271 11220 11316 11433
refl 11263
law 11435
subst 11266 11262 11220 11434 11436
+ 11215 1
+ 17 11428
= 11438 11439
spec 10910 10840 10911
spec 11440 10967 11441
subst 11217 11263 11221 11437 11442
subst 11217 11221 10844 11261 11443
+ 10841 9608
+ 11215 10829
= 11446 11438
= 10829 1
* 10959 1
* 10963 5
= 11450 1
* 10958 1
+ 55 11452
* 10962 5
+ 238 11454
= 11455 1
+ 1 11452
+ 5 11454
= 11458 8
= 11454 1
+ 5099 1273
* 10853 5
+ 11462 2998
= 11463 1
+ 10837 1273
+ 10854 2998
= 11466 10873
= 1615 3281
spec 66 272 1724
spec 11468 1 11469
refl 11465
law 11471
subst 11467 1273 5046 11470 11472
+ 1 2998
= 11463 11474
= 11462 1
* 132 5046
* 272 927
= 11478 1
* 3753 272
* 273 1
* 5 1273
= 11481 11482
spec 85 132 3409
spec 11483 272 11484
* 1418 272
* 2990 589
= 11487 3281
spec 5047 1 5048
refl 11486
law 11490
subst 11488 1418 3753 11489 11491
= 1 11487
spec 7169 1 7170
spec 5084 272 11494
subst 11493 11486 11477 11495 11491
subst 11479 11486 11480 11492 11496
subst 11479 11480 10837 11485 11497
* 272 2998
= 11499 1273
refl 5100
law 11501
subst 11500 1273 5046 11470 11502
* 10853 1
* 272 1615
= 11504 11505
spec 7169 272 7170
spec 11506 1 11507
subst 11476 5100 11477 11503 11508
subst 11476 11477 10837 11498 11509
refl 11461
law 11511
subst 11475 5099 10837 11510 11512
subst 11464 11465 10966 11473 11513
* 10962 1
+ 11504 1615
= 11515 11516
* 11121 1
* 10892 1
+ 11519 59
= 11518 11520
all 11521
spec 80 5055 1724
spec 11522 272 11523
spec 11517 1 11524
subst 11460 11461 10966 11514 11525
refl 11457
law 11527
subst 11459 11452 10966 11526 11528
+ 1 11454
= 11455 11530
refl 11453
law 11532
subst 11531 55 1 2841 11533
subst 11456 11457 10967 11529 11534
* 10963 1
+ 55 11515
= 11536 11537
spec 3921 10958 3922
spec 11538 1 11539
subst 11451 11453 10967 11535 11540
= 10829 64
subst 11542 9013 10959 11196 10832
subst 11448 11449 10967 11541 11543
refl 11445
law 11545
subst 11447 9608 10967 11544 11546
+ 1 10829
= 10835 11548
= 10826 1
= 10826 3929
= 10825 1
= 10825 70
refl 10819
law 11554
subst 11553 9013 10959 11196 11555
subst 11552 10993 10848 11038 11556
refl 10820
law 11558
subst 11551 10819 10848 11557 11559
subst 11550 10876 10841 10914 11560
+ 10820 9608
refl 11562
law 11563
subst 11549 10820 10841 11561 11564
subst 10836 11445 11212 11547 11565
subst 10836 11212 10844 11444 11566
subst 10836 10844 10813 11211 11567
subst 10828 9608 17 10834 11568
subst 10818 10820 589 10824 11569
mp 10814 10815 11570
intro 11571
mp 10811 1724 11572
intro 11573
gen 11574
mp 10805 1724 11575
intro 11576
dne 11577
mp 10802 1724 11578
intro 11579
gen 11580
mp 542 10797 11581
intro 11582
dne 11583
mp 556 10791 11584
intro 11585
intro 11586
intro 11587
gen 11588
gen 11589
gen 11590
gen 11591
gen 11592
mp 566 10784 11593
intro 11594
+ 5041 17
* 743 11596
+ 117 11597
= 11598 1
* 1 3741
* 1 4450
* 117 117
* 17 11602
* 1 11603
+ 17 4450
+ 5 11605
+ 11604 11606
+ 11601 11607
+ 11600 11608
+ 64 11609
* 5 11596
+ 11611 117
* 11612 638
+ 11613 17
= 1 11614
= 11614 1
+ 11604 11605
+ 11601 11617
+ 11600 11618
+ 64 11619
+ 11620 5
* 5 3746
* 132 132
* 117 11623
* 5 11624
+ 117 5051
+ 11625 11626
+ 5052 11627
+ 11622 11628
+ 3384 11629
+ 11630 17
= 11631 1
+ 11619 5
+ 64 11633
+ 11629 17
+ 3384 11635
+ 3384 1
= 11636 11637
= 11635 1
+ 11618 5
+ 11600 11640
+ 11628 17
+ 11622 11642
+ 11622 1
= 11643 11644
= 11642 1
+ 11617 5
+ 11601 11647
+ 11627 17
+ 5052 11649
+ 5052 1
= 11650 11651
= 11649 1
+ 11605 5
+ 11604 11654
+ 11626 17
+ 11625 11656
+ 11625 1
= 11657 11658
= 11656 1
+ 5 4450
+ 17 11661
+ 117 25
+ 17 118
= 11663 11664
spec 5989 5 5990
spec 11665 4450 11666
+ 4450 5
+ 17 11668
+ 5051 17
+ 117 11670
= 11671 118
+ 5051 1
+ 1 5051
= 11673 11674
spec 15 4450 1724
spec 11675 5 11676
refl 11669
law 11678
subst 11672 11668 11661 11677 11679
+ 11626 1
+ 117 11673
= 11681 11682
spec 6007 4450 6008
spec 11683 5 11684
subst 11660 11669 11662 11680 11685
subst 11660 11662 11606 11667 11686
refl 11655
law 11688
subst 11659 11654 11606 11687 11689
+ 11627 1
+ 11625 11681
= 11691 11692
* 272 272
* 132 11694
* 17 11695
+ 11696 5
+ 11697 1
+ 11696 8
= 11698 11699
all 11700
spec 23 11604 1724
spec 11701 11605 11702
spec 11693 5 11703
subst 11653 11655 11607 11690 11704
refl 11648
law 11706
subst 11652 11647 11607 11705 11707
+ 11628 1
+ 5052 11691
= 11709 11710
* 17 5055
+ 11712 5
+ 11713 1
+ 11712 8
= 11714 11715
all 11716
spec 23 11601 1724
spec 11717 11617 11718
spec 11711 5 11719
subst 11646 11648 11608 11708 11720
refl 11641
law 11722
subst 11645 11640 11608 11721 11723
+ 11629 1
+ 11622 11709
= 11725 11726
* 17 874
+ 11728 5
+ 11729 1
+ 11728 8
= 11730 11731
all 11732
spec 23 11600 1724
spec 11733 11618 11734
spec 11727 5 11735
subst 11639 11641 11609 11724 11736
refl 11634
law 11738
subst 11638 11633 11609 11737 11739
+ 11630 1
+ 3384 11725
= 11741 11742
+ 11668 1
+ 4450 8
= 11744 11745
all 11746
spec 23 64 1724
spec 11747 11619 11748
spec 11743 5 11749
subst 11632 11634 11610 11740 11750
= 11614 42
= 11613 1
+ 11601 17
+ 64 11754
* 11755 3893
+ 5052 117
+ 3384 11757
* 11758 3895
= 11759 1
+ 64 11600
+ 11761 11618
+ 3384 11622
+ 11763 1
+ 3384 11644
= 11764 11765
spec 11747 11600 11748
spec 11766 11618 11767
* 64 3893
* 11754 3893
+ 11769 11770
* 3384 3895
* 11757 3895
+ 11772 11773
= 11774 1
+ 11761 11770
+ 11763 11773
= 11777 11764
= 11773 1
+ 11601 11604
+ 11780 11605
+ 5052 11625
+ 11782 1
+ 5052 11658
= 11783 11784
spec 11717 11604 11718
spec 11785 11605 11786
* 11601 3893
* 17 3893
+ 11788 11789
* 5052 3895
* 117 3895
+ 11791 11792
= 11793 1
+ 11780 11789
+ 11782 11792
= 11796 11783
= 11792 1
+ 11006 4450
* 117 51
+ 11800 5051
= 11801 11674
spec 53 17 1724
refl 11799
law 11804
subst 11802 11006 17 11803 11805
* 117 309
+ 11800 331
= 11807 11808
* 132 8
+ 2951 1418
= 11810 11811
all 11812
spec 74 17 1724
spec 11813 51 11814
spec 11809 117 11815
subst 11798 11799 11605 11806 11816
refl 11795
law 11818
subst 11797 11789 11605 11817 11819
+ 1 11792
= 11793 11821
= 11791 1
* 11601 51
* 11601 117
+ 11824 11825
* 5052 51
* 5052 132
+ 11827 11828
= 11829 1
+ 11601 11825
+ 5052 11828
= 11832 11651
= 11828 1
* 4450 117
* 1 11835
* 5051 132
* 5 11837
= 11838 59
* 5051 1
* 117 1418
= 11840 11841
all 5877
spec 86 17 1724
spec 11843 117 11844
spec 11842 117 11845
refl 11836
law 11847
subst 11839 11835 11603 11846 11848
* 5052 1
* 5 11840
= 11850 11851
spec 85 4450 3409
spec 11852 117 11853
subst 11834 11836 11604 11849 11854
refl 11831
law 11856
subst 11833 11825 11604 11855 11857
+ 1 11828
= 11829 11859
spec 53 11601 1724
refl 11826
law 11862
subst 11860 11824 11601 11861 11863
subst 11830 11831 11780 11858 11864
* 5052 309
+ 11827 11850
= 11866 11867
* 11712 8
* 11712 5
* 11712 1
+ 11870 11871
= 11869 11872
all 11873
spec 74 11601 1724
spec 11874 51 11875
spec 11868 117 11876
subst 11823 11826 11780 11865 11877
refl 11790
law 11879
subst 11822 11788 11780 11878 11880
subst 11794 11795 11781 11820 11881
* 11757 1
+ 11850 331
= 11883 11884
* 11713 1
+ 11871 59
= 11886 11887
all 11888
spec 80 11601 1724
spec 11889 17 11890
spec 11885 3893 11891
subst 11779 11790 11781 11882 11892
subst 11779 11781 11618 11787 11893
refl 11776
law 11895
subst 11778 11770 11618 11894 11896
+ 1 11773
= 11774 11898
= 11772 1
* 64 51
* 64 117
+ 11901 11902
* 3384 51
* 3384 132
+ 11904 11905
= 11906 1
+ 64 11902
+ 3384 11905
= 11909 11637
* 3384 1
* 5 70
= 11911 11912
spec 85 5 3409
spec 11913 117 11914
refl 11908
law 11916
subst 11910 11902 11600 11915 11917
+ 1 11905
= 11906 11919
spec 53 64 1724
refl 11903
law 11922
subst 11920 11901 64 11921 11923
subst 11907 11908 11761 11918 11924
* 3384 309
+ 11904 11911
= 11926 11927
* 4450 8
* 4450 5
* 4450 1
+ 11930 11931
= 11929 11932
all 11933
spec 74 64 1724
spec 11934 51 11935
spec 11928 117 11936
subst 11900 11903 11761 11925 11937
refl 11771
law 11939
subst 11899 11769 11761 11938 11940
subst 11775 11776 11762 11897 11941
* 11758 1
+ 11911 11883
= 11943 11944
* 11668 1
+ 11931 59
= 11946 11947
all 11948
spec 80 64 1724
spec 11949 11754 11950
spec 11945 3893 11951
subst 11760 11771 11762 11942 11952
subst 11760 11762 11620 11768 11953
* 11755 376
* 11758 638
= 11956 11943
refl 11955
law 11958
subst 11957 376 3893 3952 11959
* 1 638
= 11613 11961
= 11612 1
+ 64 11601
+ 11964 17
+ 3384 5052
+ 11966 1
+ 3384 11651
= 11967 11968
spec 11747 11601 11748
spec 11969 17 11970
= 11612 5955
= 11611 1
* 1 11661
* 5 25
+ 3384 59
= 11975 11976
spec 73 5 11056
spec 11977 4450 11978
= 11611 59
= 11596 1
= 11596 42
spec 3754 17 3755
refl 522
law 11984
subst 11982 426 4450 11983 11985
subst 11981 11668 11661 11677 11986
refl 525
law 11988
subst 11980 522 11661 11987 11989
subst 11973 11974 11964 11979 11990
refl 526
law 11992
subst 11972 525 11964 11991 11993
subst 11963 11965 11755 11971 11994
refl 527
law 11996
subst 11962 526 11755 11995 11997
subst 11753 11955 11756 11960 11998
subst 11753 11756 11620 11954 11999
refl 528
law 12001
subst 11752 527 11620 12000 12002
subst 11616 11621 11610 11751 12003
subst 11615 528 11610 12004 12002
+ 11604 11661
+ 11601 12006
+ 11600 12007
+ 64 12008
+ 17 12009
+ 17 5051
+ 11625 12011
+ 5052 12012
+ 11622 12013
+ 3384 12014
+ 117 12015
= 12016 1
+ 17 12008
+ 64 12018
+ 117 12014
+ 3384 12020
= 12021 11637
= 12020 1
+ 17 12007
+ 11600 12024
+ 117 12013
+ 11622 12026
= 12027 11644
= 12026 1
+ 17 12006
+ 11601 12030
+ 117 12012
+ 5052 12032
= 12033 11651
= 12032 1
+ 11604 11662
+ 117 12011
+ 11625 12037
= 12038 11658
refl 12036
law 12040
subst 12039 11662 11606 11667 12041
+ 117 11658
+ 11625 118
= 12043 12044
spec 5989 11604 5990
spec 12045 11661 12046
subst 12035 12036 11607 12042 12047
refl 12031
law 12049
subst 12034 12030 11607 12048 12050
+ 117 11651
+ 5052 118
= 12052 12053
spec 5989 11601 5990
spec 12054 12006 12055
subst 12029 12031 11608 12051 12056
refl 12025
law 12058
subst 12028 12024 11608 12057 12059
+ 117 11644
+ 11622 118
= 12061 12062
spec 5989 11600 5990
spec 12063 12007 12064
subst 12023 12025 11609 12060 12065
refl 12019
law 12067
subst 12022 12018 11609 12066 12068
+ 117 11637
+ 3384 118
= 12070 12071
spec 5989 64 5990
spec 12072 12008 12073
subst 12017 12019 11610 12069 12074
= 11598 118
= 11597 1
+ 1 1048
+ 51 12078
* 12079 11661
+ 5 5058
+ 51 12081
* 12082 12011
= 12083 1
+ 11600 11780
+ 64 12085
+ 11661 12086
+ 11622 11782
+ 3384 12088
+ 12011 12089
= 12090 1
+ 11604 4450
+ 11601 12092
+ 11600 12093
+ 64 12094
+ 5 12095
+ 11625 5051
+ 5052 12097
+ 11622 12098
+ 3384 12099
+ 17 12100
= 12101 1
+ 5 12094
+ 64 12103
+ 17 12099
+ 3384 12105
= 12106 11637
= 12105 1
+ 5 12093
+ 11600 12109
+ 17 12098
+ 11622 12111
= 12112 11644
= 12111 1
+ 5 12092
+ 11601 12115
+ 17 12097
+ 5052 12117
= 12118 11651
+ 17 11658
+ 11625 25
= 12120 12121
spec 11243 11604 11244
spec 12122 4450 12123
refl 12116
law 12125
subst 12119 12115 12006 12124 12126
+ 17 11651
+ 5052 25
= 12128 12129
spec 11243 11601 11244
spec 12130 12092 12131
subst 12114 12116 12007 12127 12132
refl 12110
law 12134
subst 12113 12109 12007 12133 12135
+ 17 11644
+ 11622 25
= 12137 12138
spec 11243 11600 11244
spec 12139 12093 12140
subst 12108 12110 12008 12136 12141
refl 12104
law 12143
subst 12107 12103 12008 12142 12144
+ 17 11637
+ 3384 25
= 12146 12147
spec 11243 64 11244
spec 12148 12094 12149
subst 12102 12104 12009 12145 12150
+ 4450 12086
+ 5 12152
+ 5051 12089
+ 17 12154
= 12155 25
= 12154 1
+ 4450 12085
+ 64 12158
+ 5051 12088
+ 3384 12160
= 12161 11637
= 12160 1
+ 4450 11780
+ 11600 12164
+ 5051 11782
+ 11622 12166
= 12167 11644
= 12166 1
+ 4450 11604
+ 11601 12170
+ 5051 11625
+ 5052 12172
= 12173 11651
spec 11675 11604 11676
refl 12171
law 12176
subst 12174 12170 12092 12175 12177
+ 5051 11651
+ 5052 11673
= 12179 12180
+ 5055 8
+ 5055 1
+ 5 12183
= 12182 12184
all 12185
spec 34 4450 1724
spec 12186 11601 12187
spec 12181 11604 12188
subst 12169 12171 12093 12178 12189
refl 12165
law 12191
subst 12168 12164 12093 12190 12192
+ 5051 11644
+ 11622 11673
= 12194 12195
spec 12186 11600 12187
spec 12196 11780 12197
subst 12163 12165 12094 12193 12198
refl 12159
law 12200
subst 12162 12158 12094 12199 12201
+ 5051 11637
+ 3384 11673
= 12203 12204
spec 12186 64 12187
spec 12205 12085 12206
subst 12157 12159 12095 12202 12207
refl 12153
law 12209
subst 12156 12152 12095 12208 12210
+ 12011 1
+ 17 11673
= 12212 12213
spec 10910 4450 10911
spec 12214 12086 12215
subst 12091 12153 12096 12211 12216
subst 12091 12096 12009 12151 12217
* 51 11661
* 12078 11661
+ 12219 12220
* 51 12011
* 12081 12011
+ 12222 12223
= 12224 1
+ 11661 12220
+ 12011 12223
= 12227 12212
= 12223 1
+ 11600 11604
+ 11964 12230
+ 11622 11625
+ 11966 12232
= 12233 1
+ 11601 12230
+ 64 12235
+ 5052 12232
+ 3384 12237
= 12238 11637
+ 5052 11644
+ 11622 11651
= 12240 12241
+ 11712 1
+ 5 12243
= 11715 12244
all 12245
spec 34 11601 1724
spec 12246 11600 12247
spec 12242 11604 12248
refl 12236
law 12250
subst 12239 12235 12085 12249 12251
spec 11969 12230 11970
subst 12234 12236 12086 12252 12253
* 1048 11661
+ 11974 12255
* 5 12011
* 5058 12011
+ 12257 12258
= 12259 1
+ 11964 12255
+ 11966 12258
= 12262 11967
= 12258 1
* 1048 5
* 1048 4450
+ 12265 12266
* 5058 17
* 5058 5051
+ 12268 12269
= 12270 1
+ 11600 12266
+ 11622 12269
= 12273 11644
= 12269 1
* 117 4450
* 1 12276
* 132 5051
* 5 12278
= 12279 59
= 12278 1
* 426 117
* 5041 132
= 12283 3753
refl 12282
law 12285
subst 12284 426 4450 11983 12286
= 1 12283
* 5041 1
* 132 331
= 12289 12290
spec 5085 17 5086
spec 12291 117 12292
subst 12288 12282 12276 12293 12286
subst 12281 12282 11835 12287 12294
subst 12281 11835 11603 11846 12295
refl 12277
law 12297
subst 12280 12276 11603 12296 12298
spec 5866 4450 5867
subst 12275 12277 11604 12299 12300
refl 12272
law 12302
subst 12274 12266 11604 12301 12303
+ 1 12269
= 12270 12305
= 12268 1
* 1 153
* 5 151
= 12309 59
refl 12308
law 12311
subst 12310 153 3741 3756 12312
spec 5866 5 5867
subst 12307 12308 11600 12313 12314
refl 12267
law 12316
subst 12306 12265 11600 12315 12317
subst 12271 12272 12230 12304 12318
* 5058 25
+ 12268 5864
= 12320 12321
* 5060 8
* 5060 5
* 5060 1
+ 12324 12325
= 12323 12326
all 12327
spec 74 1048 1724
spec 12328 5 12329
spec 12322 4450 12330
subst 12264 12267 12230 12319 12331
refl 12261
law 12333
subst 12263 12255 12230 12332 12334
+ 1 12258
= 12259 12336
refl 12256
law 12338
subst 12337 11974 11964 11979 12339
subst 12260 12261 12231 12335 12340
* 12081 1
+ 59 5864
= 12342 12343
spec 79 1048 11082
spec 12344 11661 12345
subst 12229 12256 12231 12341 12346
subst 12229 12231 12086 12254 12347
refl 12226
law 12349
subst 12228 12220 12086 12348 12350
+ 1 12223
= 12224 12352
= 12222 1
* 51 4450
+ 238 12355
* 51 5051
+ 2895 12357
= 12358 1
+ 5 12355
+ 17 12357
= 12361 25
spec 56 4450 1724
refl 12360
law 12364
subst 12362 12355 4450 12363 12365
+ 1 12357
= 12358 12367
refl 12356
law 12369
subst 12368 238 5 3909 12370
subst 12359 12360 11661 12366 12371
* 51 25
+ 2895 55
= 12373 12374
* 51 8
+ 238 55
= 12376 12377
all 12378
spec 74 51 1724
spec 12379 5 12380
spec 12375 4450 12381
subst 12354 12356 11661 12372 12382
refl 12221
law 12384
subst 12353 12219 11661 12383 12385
subst 12225 12226 12087 12351 12386
* 12082 1
+ 55 12342
= 12388 12389
spec 3921 12078 3922
spec 12390 11661 12391
subst 12084 12221 12087 12387 12392
subst 12084 12087 12009 12218 12393
* 12079 522
* 12082 11596
= 12396 12388
refl 12395
law 12398
subst 12397 522 11661 11987 12399
* 1 11596
= 11597 12401
= 743 1
+ 12078 51
+ 12081 51
= 12405 1
+ 51 1048
+ 1 12407
+ 5 309
+ 51 8
= 12409 12410
spec 34 1 1724
spec 33 51 12412
spec 12411 1048 12413
+ 1048 51
+ 1 12415
+ 5058 51
+ 5 12417
= 12418 8
+ 5058 1
+ 1 5058
= 12420 12421
spec 15 1048 1724
spec 12422 51 12423
refl 12416
law 12425
subst 12419 12415 12407 12424 12426
+ 12081 1
+ 5 12420
= 12428 12429
spec 22 1048 10952
spec 12430 51 12431
subst 12406 12416 12408 12427 12432
subst 12406 12408 12079 12414 12433
s 12078
= 1 12405
+ 12078 0
s 12437
+ 12081 0
s 12439
= 12440 198
add0 12078
law 12442
refl 12438
law 12444
subst 12441 12437 12078 12443 12445
addS 12078 0
law 12447
subst 12406 12438 12435 12446 12448
refl 12404
law 12450
subst 12436 12404 12435 12449 12451
= 743 198
= 645 1
* 3893 1
* 3895 5
= 12456 1
+ 55 331
+ 238 2951
= 12459 1
+ 1 331
+ 5 2951
= 12462 8
refl 12461
law 12464
subst 12463 331 1048 5870 12465
+ 1 2951
= 12459 12467
refl 12458
law 12469
subst 12468 55 1 2841 12470
subst 12460 12461 12078 12466 12471
spec 3916 1 3923
subst 12457 12458 12078 12472 12473
= 645 64
refl 381
law 12476
subst 12475 376 3893 3952 12477
subst 12454 12455 12078 12474 12478
refl 521
law 12480
subst 12453 381 12078 12479 12481
subst 12403 12435 12404 12452 12482
subst 12403 12404 12079 12434 12483
refl 523
law 12485
subst 12402 521 12079 12484 12486
subst 12077 12395 12080 12400 12487
subst 12077 12080 12009 12394 12488
refl 524
law 12490
subst 12076 523 12009 12489 12491
subst 11599 12010 11610 12075 12492
subst 11599 11610 528 12005 12493
gen 12494
gen 12495
gen 12496
gen 12497
mp 533 11595 12498
intro 12499
imp 500 10365
all 12501
imp 12502 89
all 12503
imp 12504 89
imp 209 12505
all 12506
spec 12506 1 1724
mp 97 12508 3050
intro 12509
imp 380 10365
all 12511
imp 12512 89
all 12513
imp 12514 89
imp 456 12515
imp 12506 12516
all 12517
imp 2737 511
all 12519
imp 12520 89
all 12521
imp 12522 89
imp 102 12523
ind 12506
* 6 117
s 12526
* 12527 1
* 258 0
s 12529
= 12528 12530
imp 12531 89
all 12532
imp 12533 89
imp 2737 12534
all 12535
spec 12521 0 1724
mp 12536 12537 2764
intro 12538
intro 12539
mp 12524 12525 12540
spec 9567 5 9568
mp 107 12542 9570
mp 456 12543 1724
mp 209 1724 12544
= 7 638
imp 12546 89
all 12547
imp 12548 89
* 9044 17
s 12550
= 10375 12551
imp 12552 89
all 12553
imp 12554 89
imp 12549 12555
all 12556
imp 12557 89
all 12558
imp 12559 89
* 461 5
= 12561 10579
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
= 118 117
imp 12568 89
all 12569
imp 12570 89
* 591 5
= 12572 10590
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 3637 12579
imp 10518 12580
imp 9042 12581
imp 9039 12582
imp 8593 9092
imp 322 12584
all 12585
* 762 5
s 10615
= 12587 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 456 12595
imp 9173 12596
imp 12586 12597
imp 9088 12598
all 12599
= 309 596
imp 12601 89
all 12602
imp 12603 89
= 59 767
imp 12605 89
all 12606
imp 12607 89
imp 441 12608
imp 322 12609
all 12610
* 795 5
* 8299 1
s 12613
= 12612 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 456 12621
imp 452 12622
imp 12611 12623
imp 12604 12624
all 12625
all 12626
spec 477 117 1724
spec 12627 17 12628
spec 12600 17 12629
spec 12583 5 12630
mp 437 12631 1724
mp 448 12632 1724
spec 97 17 1724
mp 12571 12633 12634
mp 817 12635 1724
= 7 640
imp 12637 89
all 12638
imp 12639 89
* 10720 17
s 12641
= 10752 12642
imp 12643 89
all 12644
imp 12645 89
imp 12640 12646
all 12647
imp 12648 89
all 12649
imp 12650 89
= 7 866
imp 12652 89
all 12653
imp 12654 89
* 9317 1
* 9348 17
s 12657
= 12656 12658
imp 12659 89
all 12660
imp 12661 89
imp 12655 12662
all 12663
imp 12664 89
all 12665
imp 12666 89
* 132 12642
+ 12668 17
* 10720 12669
s 12670
= 10752 12671
imp 12672 89
all 12673
imp 12674 89
imp 12640 12675
all 12676
* 17 10579
+ 12678 1
spec 12665 12679 1724
* 795 1
= 12681 5
imp 12682 89
all 12683
imp 12684 89
s 10829
* 10424 12686
* 117 12686
+ 12688 5
* 9044 12689
s 12690
= 1 12671
* 10720 1
s 12693
* 132 12694
+ 12695 1
* 10720 12696
s 12697
* 10722 12694
= 12698 12699
* 9348 1
s 12701
* 5 12702
+ 12703 1
* 9348 12704
s 12705
* 9348 5
s 12707
* 12708 12702
= 12706 12709
all 12710
spec 488 9044 1724
spec 12711 117 12712
spec 12700 5 12713
refl 12691
law 12715
subst 12692 12691 12687 12714 12716
imp 3448 89
* 10722 12642
= 10752 12719
imp 12720 89
all 12721
imp 12722 89
* 9348 272
s 12724
= 12681 12725
imp 12726 89
all 12727
imp 12728 89
* 12725 5
= 12681 12730
imp 12731 89
all 12732
imp 12733 89
imp 12729 12734
= 10672 17
imp 12736 89
all 12737
imp 12738 89
= 10672 69
imp 12740 89
all 12741
imp 12742 89
imp 12739 12743
all 12744
* 198 589
s 12746
spec 342 12747 1724
spec 12745 10424 12748
spec 12735 12686 12749
= 12656 12725
imp 12751 89
all 12752
imp 12753 89
imp 10749 12754
spec 12755 1 1724
spec 214 132 10312
spec 345 1 1724
spec 344 132 12758
mp 12640 12759 1724
mp 8446 12757 12760
mp 12718 12761 1724
mp 3025 12756 12762
mp 10756 12750 12763
mp 12723 1724 12764
intro 12765
* 9348 117
s 12767
* 12725 12768
= 12656 12769
imp 12770 89
all 12771
imp 12772 89
subst 2155 1 132 1724 2204
* 866 767
s 12775
* 12776 1
= 12777 5
imp 12778 89
all 12779
imp 12780 89
* 12686 10424
= 1 12719
* 10722 1
* 1 10722
= 12784 12785
spec 66 10424 1724
spec 12786 12686 12787
refl 12687
law 12789
subst 12783 12687 12782 12788 12790
* 8269 1
= 12792 12642
imp 12793 89
all 12794
imp 12795 89
= 12777 12768
imp 12797 89
all 12798
imp 12799 89
* 12768 5
= 12777 12801
imp 12802 89
all 12803
imp 12804 89
imp 12800 12805
* 1286 800
s 12807
* 12808 1
= 12809 17
imp 12810 89
all 12811
imp 12812 89
= 12809 69
imp 12814 89
all 12815
imp 12816 89
imp 12813 12817
all 12818
spec 342 8240 1724
spec 12819 12686 12820
spec 12806 10424 12821
* 8240 17
= 12823 12686
spec 12794 17 1724
mp 12824 12825 1724
intro 12826
mp 12796 12822 12827
subst 12781 12782 12687 12791 12828
subst 12773 132 1 12774 12829
mp 12723 1724 12830
intro 12831
mp 12718 12766 12832
intro 12833
dne 12834
subst 12685 12687 12691 12717 12835
intro 12836
gen 12837
mp 12677 12680 12838
intro 12839
mp 12667 1724 12840
intro 12841
gen 12842
mp 12564 1724 12843
intro 12844
dne 12845
mp 12651 1724 12846
intro 12847
gen 12848
mp 12567 12636 12849
intro 12850
dne 12851
mp 12560 1724 12852
intro 12853
gen 12854
mp 12504 12545 12855
intro 12856
dne 12857
intro 12858
intro 12859
gen 12860
mp 12518 12541 12861
mp 12507 12510 12862
intro 12863
intro 12864
gen 12865
gen 12866
mp 520 12500 12867
intro 12868
* 17 3707
+ 12870 5
* 117 12871
s 12872
= 12873 1
* 17 17
* 5 12875
* 1 12876
+ 1369 3384
+ 12877 12878
+ 51 12879
s 426
* 12881 3707
= 1 12882
= 12882 1
+ 51 3384
+ 51 1369
* 12885 12886
+ 51 4450
* 12888 3742
= 12889 1
+ 12877 3384
+ 12886 12891
* 5 11603
+ 12893 4450
+ 3742 12894
= 12895 1
+ 1369 12891
+ 51 12897
+ 3741 12894
+ 51 12899
= 12900 309
+ 12893 1
+ 3741 12902
+ 3741 1
+ 12893 12904
= 12903 12905
+ 3746 8
+ 5 3747
= 12907 12908
all 12909
spec 34 1369 1724
spec 12910 12877 12911
spec 12906 3384 12912
refl 12898
law 12914
subst 12901 12897 12879 12913 12915
+ 3742 1
+ 51 12904
= 12917 12918
+ 3917 1
= 12920 12410
all 12921
spec 23 51 1724
spec 12922 1369 12923
spec 12919 12891 12924
subst 12896 12898 12880 12916 12925
* 51 12886
* 3384 12886
+ 12927 12928
* 51 3742
* 4450 3742
+ 12930 12931
= 12932 1
+ 12886 12928
+ 3742 12931
= 12935 12917
= 12931 1
+ 3384 12877
+ 4450 1
+ 1 4450
= 12939 12940
spec 15 3384 1724
spec 12941 12877 12942
* 3384 1369
+ 11904 12944
* 4450 51
* 4450 3741
+ 12946 12947
= 12948 1
+ 3384 12944
+ 4450 12947
= 12951 12939
= 12947 1
* 1 12875
* 5 12954
* 5 11602
* 17 12956
= 12957 1
* 64 12875
spec 11913 12875 11914
* 59 12875
* 69 11602
* 1 11602
= 12962 12963
= 70 1369
spec 66 5 1724
spec 12965 1 12966
refl 12961
law 12968
subst 12964 59 64 12967 12969
= 1 12962
spec 5070 1 5071
spec 84 12875 12972
subst 12971 12961 12955 12973 12969
subst 12958 12961 12959 12970 12974
subst 12958 12959 12877 12960 12975
* 17 1369
* 5 12977
* 117 3741
* 17 12979
= 12980 70
= 12979 1
* 1369 17
* 3741 1
* 5 331
= 12984 12985
spec 85 17 3409
spec 12986 17 12987
* 70 17
* 153 117
= 12990 1048
= 331 1048
spec 66 17 1724
spec 12992 1 12993
refl 12989
law 12995
subst 12991 70 1369 12994 12996
= 1 12990
spec 11843 1 11844
spec 5069 17 12999
subst 12998 12989 12977 13000 12996
subst 12982 12989 12983 12997 13001
subst 12982 12983 12954 12988 13002
refl 12978
law 13004
subst 12981 12977 12954 13003 13005
* 17 331
= 11931 13007
spec 5070 17 5071
spec 13008 1369 13009
subst 12953 12978 12955 13006 13010
subst 12953 12955 12877 12976 13011
refl 12950
law 13013
subst 12952 12944 12877 13012 13014
+ 1 12947
= 12948 13016
spec 53 3384 1724
refl 12945
law 13019
subst 13017 11904 3384 13018 13020
subst 12949 12950 12938 13015 13021
* 4450 309
+ 12946 11931
= 13023 13024
* 5051 8
+ 5054 11840
= 13026 13027
all 13028
spec 74 3384 1724
spec 13029 51 13030
spec 13025 1369 13031
subst 12937 12945 12938 13022 13032
subst 12937 12938 12891 12943 13033
refl 12934
law 13035
subst 12936 12928 12891 13034 13036
+ 1 12931
= 12932 13038
= 12930 1
* 51 51
* 51 1369
+ 13041 13042
* 51 3741
+ 13041 13044
= 13045 1
+ 51 13042
+ 51 13044
= 13048 309
spec 56 1369 1724
refl 13047
law 13051
subst 13049 13042 1369 13050 13052
+ 1 13044
= 13045 13054
spec 56 51 1724
refl 13043
law 13057
subst 13055 13041 51 13056 13058
subst 13046 13047 12886 13053 13059
* 51 309
+ 13041 55
= 13061 13062
spec 12379 51 12380
spec 13063 1369 13064
subst 13040 13043 12886 13060 13065
refl 12929
law 13067
subst 13039 12927 12886 13066 13068
subst 12933 12934 12892 13037 13069
* 12888 1
+ 55 11931
= 13071 13072
spec 3921 3384 3922
spec 13073 12886 13074
subst 12890 12929 12892 13070 13075
subst 12890 12892 12880 12926 13076
* 12885 479
* 12888 3707
= 13079 13071
= 3707 1
+ 1369 51
+ 1 3741
= 12904 13083
spec 15 1369 1724
spec 13084 51 13085
s 1369
= 1 3745
= 3745 1
+ 1369 0
s 13090
= 3767 198
add0 1369
law 13093
refl 13091
law 13095
subst 13092 13090 1369 13094 13096
addS 1369 0
law 13098
subst 13089 13091 13087 13097 13099
refl 13082
law 13101
subst 13088 13082 13087 13100 13102
= 3707 198
refl 479
law 13105
subst 13104 70 1369 12994 13106
subst 13081 13087 13082 13103 13107
subst 13081 13082 12886 13086 13108
refl 13078
law 13110
subst 13080 479 12886 13109 13111
* 1 3707
= 12882 13113
= 12881 1
+ 3384 51
spec 12941 51 12942
s 3384
+ 4450 51
= 1 13119
= 13119 1
+ 3384 0
s 13122
+ 4450 0
s 13124
= 13125 198
add0 3384
law 13127
refl 13123
law 13129
subst 13126 13122 3384 13128 13130
addS 3384 0
law 13132
subst 13121 13123 13118 13131 13133
refl 13116
law 13135
subst 13120 13116 13118 13134 13136
= 12881 198
spec 12992 5 12993
refl 484
law 13140
subst 13138 69 3384 13139 13141
subst 13115 13118 13116 13137 13142
subst 13115 13116 12885 13117 13143
refl 485
law 13145
subst 13114 484 12885 13144 13146
subst 12884 13078 12887 13112 13147
subst 12884 12887 12880 13077 13148
subst 12883 485 12880 13149 13146
+ 12879 51
+ 3741 4450
+ 12893 13152
+ 13153 51
= 13154 1
+ 51 12878
+ 12877 13156
+ 12893 309
+ 51 12902
= 13158 13159
* 17 11624
+ 13161 8
+ 13161 1
+ 5 13163
= 13162 13164
all 13165
spec 34 12877 1724
spec 13166 51 13167
spec 13160 12878 13168
+ 12878 51
+ 12877 13170
+ 13152 51
+ 12893 13172
= 13173 12902
= 13172 1
+ 1369 12885
+ 3741 309
= 13177 12918
spec 12910 51 12911
spec 13178 3384 13179
+ 1369 13116
+ 3741 13119
= 13182 12904
refl 13181
law 13184
subst 13183 13116 12885 13117 13185
+ 13152 1
+ 3741 12939
= 13187 13188
+ 3746 5
+ 13190 1
= 13191 12907
all 13192
spec 23 1369 1724
spec 13193 3384 13194
spec 13189 51 13195
subst 13175 13181 13176 13186 13196
subst 13175 13176 13156 13180 13197
refl 13171
law 13199
subst 13174 13170 13156 13198 13200
+ 13153 1
+ 12893 13187
= 13202 13203
+ 13161 5
+ 13205 1
= 13206 13162
all 13207
spec 23 12877 1724
spec 13208 12878 13209
spec 13204 51 13210
subst 13155 13171 13157 13201 13211
subst 13155 13157 12880 13169 13212
s 12879
= 1 13154
+ 12879 0
s 13216
+ 13153 0
s 13218
= 13219 198
add0 12879
law 13221
refl 13217
law 13223
subst 13220 13216 12879 13222 13224
addS 12879 0
law 13226
subst 13155 13217 13214 13225 13227
refl 13151
law 13229
subst 13215 13151 13214 13228 13230
= 12873 198
= 12872 1
* 1 3384
+ 13234 5
+ 1 13235
* 17 13236
* 5 4450
+ 13238 17
+ 5 13239
* 117 13240
= 13241 1
* 17 13235
+ 70 13243
* 117 13239
+ 153 13245
= 13246 1
+ 1369 13243
+ 3741 13245
= 13249 12904
= 13245 1
* 17 13234
+ 13252 69
* 117 13238
+ 13254 426
= 13255 1
+ 12877 69
+ 12893 426
= 13258 12902
refl 13257
law 13260
subst 13259 69 3384 13139 13261
+ 1 426
= 13255 13263
= 13254 1
* 17 3384
* 1 13266
* 5 12276
= 13268 59
= 12276 1
* 3384 17
spec 13008 17 13009
* 69 17
= 12282 1048
refl 13273
law 13275
subst 13274 69 3384 13139 13276
= 1 12282
* 117 70
= 1225 13279
spec 11843 5 11844
spec 13280 17 13281
subst 13278 13273 13266 13282 13276
subst 13270 13273 13271 13277 13283
subst 13270 13271 12876 13272 13284
refl 13267
law 13286
subst 13269 13266 12876 13285 13287
* 1369 3384
spec 12986 3384 12987
* 70 3384
* 153 4450
= 13292 11601
refl 13291
law 13294
subst 13293 70 1369 12994 13295
= 1 13292
spec 5069 3384 12999
subst 13297 13291 13252 13298 13295
subst 13265 13291 13289 13296 13299
subst 13265 13289 13267 13290 13300
subst 13265 13267 12877 13288 13301
refl 13253
law 13303
subst 13264 13252 12877 13302 13304
subst 13256 13257 12891 13262 13305
+ 13238 1
* 117 13307
+ 13254 331
= 13308 13309
spec 11813 13234 11814
spec 13310 5 13311
subst 13251 13253 12891 13306 13312
refl 13248
law 13314
subst 13250 13243 12891 13313 13315
+ 1 13245
= 13246 13317
refl 13244
law 13319
subst 13318 70 1369 12994 13320
subst 13247 13248 12897 13316 13321
spec 11813 1 11814
spec 11019 13235 13323
subst 13242 13244 12897 13322 13324
subst 13242 12897 12879 12913 13325
= 12872 331
= 12871 1
+ 13235 1
+ 13239 5
= 13330 1
+ 13234 13
+ 13238 8
+ 5 13307
= 13333 13334
* 17 5051
+ 13336 8
+ 13336 1
+ 5 13338
= 13337 13339
all 13340
spec 34 13234 1724
spec 13341 1 13342
spec 13335 5 13343
+ 13234 8
+ 13238 18
= 13346 13307
refl 13345
law 13348
subst 13347 8 13 11201 13349
+ 13239 1
+ 13238 25
= 13351 13352
+ 13336 5
+ 13354 1
= 13355 13337
all 13356
spec 23 13234 1724
spec 13357 5 13358
spec 13353 1 13359
subst 13331 13345 13332 13350 13360
subst 13331 13332 13236 13344 13361
= 12871 13
= 12870 1
* 5 12886
* 17 3742
= 13366 1
+ 5 13234
spec 10338 13234 10339
* 5 1369
+ 11003 13370
* 17 3741
+ 11006 13372
= 13373 1
+ 5 13370
+ 17 13372
= 13376 25
= 13372 1
* 64 17
spec 11913 17 11914
* 59 17
* 69 117
= 13382 1048
refl 13381
law 13384
subst 13383 59 64 12967 13385
= 1 13382
spec 84 17 12972
subst 13387 13381 13370 13388 13385
subst 13378 13381 13379 13386 13389
subst 13378 13379 13234 13380 13390
refl 13375
law 13392
subst 13377 13370 13234 13391 13393
+ 1 13372
= 13373 13395
refl 13371
law 13397
subst 13396 11003 5 5681 13398
subst 13374 13375 13368 13394 13399
spec 11035 1369 11036
subst 13367 13371 13368 13400 13401
subst 13367 13368 13235 13369 13402
= 12870 70
refl 480
law 13405
subst 13404 479 12886 13109 13406
subst 13364 13365 13235 13403 13407
refl 481
law 13409
subst 13363 480 13235 13408 13410
subst 13328 13329 13236 13362 13411
refl 482
law 13413
subst 13327 481 13236 13412 13414
subst 13233 13237 12879 13326 13415
refl 483
law 13417
subst 13232 482 12879 13416 13418
subst 12874 13214 13151 13231 13419
subst 12874 13151 12880 13213 13420
subst 12874 12880 485 13150 13421
gen 13422
gen 13423
gen 13424
mp 489 12869 13425
intro 13426
* 7622 5
* 8240 1
s 13429
= 13428 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
= 58 272
imp 13438 89
all 13439
spec 9041 198 1724
spec 313 1 1724
mp 313 13441 13442
= 118 132
imp 13444 89
all 13445
imp 13446 89
imp 712 191
imp 8892 13448
spec 2754 17 2755
spec 13449 117 13450
+ 198 5
= 13452 17
spec 498 5 1724
+ 6 17
= 13455 1
+ 51 13
+ 173 5
= 1 13458
= 13458 1
+ 5927 5
= 13461 1
+ 51 18
= 13463 309
refl 12410
law 13465
subst 13464 8 13 11201 13466
+ 5927 1
+ 51 25
= 13468 13469
spec 12922 5 12923
spec 13470 1 13471
subst 13462 12410 13457 13467 13472
= 13458 13
= 173 1
spec 10338 51 10339
= 1 5954
= 5954 1
= 5961 198
add0 5
law 13480
refl 2927
law 13482
subst 13479 2926 5 13481 13483
addS 5 0
law 13485
subst 13478 2927 6 13484 13486
refl 2921
law 13488
subst 13477 2921 6 13487 13489
subst 13475 2921 3917 13476 13490
refl 7
law 13492
subst 13474 6 3917 13491 13493
subst 13460 12920 13457 13473 13494
subst 13459 7 13457 13495 13493
+ 309 5
spec 12922 1 12923
spec 12921 5 13498
= 13455 42
refl 13452
law 13501
subst 13500 198 309 2947 13502
subst 13456 13497 13457 13499 13503
subst 13456 13457 7 13496 13504
subst 13456 7 17 1724 13505
mp 13453 13454 13506
intro 13507
mp 500 13451 13508
mp 13447 13509 1724
mp 3637 13443 13510
* 9195 5
s 12792
= 13512 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
* 7622 1
* 7621 7621
* 7621 13522
s 13523
= 13521 13524
imp 13525 89
all 13526
= 309 7621
imp 13528 89
all 13529
imp 13530 89
spec 424 457 1724
= 309 645
imp 13533 89
all 13534
imp 13535 89
imp 322 13536
imp 10526 13537
spec 329 173 1724
spec 13538 272 13539
mp 10522 13540 10557
mp 9088 13541 1724
mp 13531 13532 13542
* 640 767
s 13544
* 13545 5
s 12777
= 13546 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
* 638 9194
* 3667 13555
+ 13556 5
* 9195 13557
= 13558 13513
imp 13559 89
all 13560
imp 13561 89
* 376 7621
* 1905 13563
+ 13564 1
spec 13552 13565 1724
* 7622 13565
* 8240 13564
s 13568
= 13567 13569
spec 13560 13564 1724
= 13558 1
* 7622 13564
+ 13573 13521
* 9195 13556
+ 13575 13512
= 13576 1
+ 13573 13524
* 9194 9194
* 9194 13579
s 13580
+ 13575 13581
= 13582 1
* 590 13564
s 13584
+ 13573 13585
* 8178 13556
s 13587
+ 13575 13588
= 13589 1
+ 7622 590
* 13591 13564
s 13592
+ 9195 8178
* 13594 13556
s 13595
* 1 13556
s 13597
= 13596 13598
= 1 8269
= 8269 1
+ 376 173
* 13602 589
s 13603
+ 638 376
* 13605 596
s 13606
= 13607 1
+ 7621 590
s 13609
= 1 13594
+ 9195 1
+ 9194 1
s 13613
= 13612 13614
spec 11 7621 1724
spec 13615 590 13616
refl 13591
law 13618
subst 13611 13591 13610 13617 13619
= 13607 198
* 13605 1
+ 648 381
= 13622 13623
+ 640 5
* 13625 1
+ 9792 59
= 13626 13627
all 13628
spec 80 376 1724
spec 13629 173 13630
spec 13624 589 13631
refl 13604
law 13633
subst 13621 13603 13609 13632 13634
subst 13608 13610 13591 13620 13635
s 3399
= 8269 13637
+ 376 17
s 13639
= 1 13605
addS 376 17
law 13642
refl 13602
law 13644
subst 13641 13602 13640 13643 13645
= 640 198
+ 638 117
= 1 13648
refl 13639
law 13650
subst 13649 13639 132 1724 13651
refl 638
law 13653
subst 13647 132 13639 13652 13654
subst 11172 13640 13602 13646 13655
refl 8240
law 13657
subst 13638 638 13602 13656 13658
subst 13601 13604 13591 13636 13659
subst 13600 8240 13591 13660 13658
refl 13593
law 13662
subst 13599 13591 8240 13661 13663
+ 13573 13584
s 13665
+ 13575 13587
s 13667
= 13668 198
= 1 13595
* 13594 1
* 9195 1
* 8178 1
+ 13672 13673
= 13671 13674
+ 13545 5
* 13676 1
* 13545 1
+ 13678 59
= 13677 13679
all 13680
spec 80 7622 1724
spec 13681 590 13682
spec 13675 13564 13683
refl 13592
law 13685
subst 13670 13592 13665 13684 13686
refl 13666
law 13688
subst 13669 13665 13592 13687 13689
addS 13573 13584
law 13691
subst 13590 13666 13593 13690 13692
subst 13590 13593 13569 13664 13693
+ 13575 198
= 13582 13695
= 1 13587
= 13587 1
* 173 1905
* 589 13563
* 13699 13700
* 596 13555
* 1 13702
= 13703 13580
* 376 3667
= 1 13705
= 13705 1
* 173 5
* 376 13708
* 376 17
* 638 13710
= 13711 648
refl 13709
law 13713
subst 13712 13708 589 1724 13714
+ 13238 3741
+ 3384 13716
+ 5 13717
= 1 13711
= 13711 1
+ 5 3384
* 3893 13721
* 3895 11605
= 13723 1
+ 13721 13716
+ 11605 1
+ 17 12939
= 13726 13727
spec 10910 3384 10911
spec 13728 13716 13729
* 51 13721
* 117 13721
+ 13731 13732
* 51 11605
* 132 11605
+ 13734 13735
= 13736 1
+ 13721 13732
+ 11605 13735
= 13739 13726
= 13735 1
+ 3741 13238
spec 3749 13238 3750
* 117 3384
+ 153 13744
* 132 4450
+ 151 13746
= 13747 1
+ 3741 13744
+ 3746 13746
= 13750 3747
= 13746 1
* 5 426
* 17 5041
= 13754 70
refl 13753
law 13756
subst 13755 426 4450 11983 13757
* 3741 17
spec 5066 17 5072
* 153 17
* 151 117
= 13762 1048
refl 13761
law 13764
subst 13763 153 3741 3756 13765
= 1 13762
spec 5081 17 5087
subst 13767 13761 13744 13768 13765
subst 13752 13761 13759 13766 13769
subst 13752 13759 13753 13760 13770
subst 13752 13753 13238 13758 13771
refl 13749
law 13773
subst 13751 13744 13238 13772 13774
+ 1 13746
= 13747 13776
refl 13745
law 13778
subst 13777 153 3741 3756 13779
subst 13748 13749 13742 13775 13780
* 132 25
+ 151 1418
= 13782 13783
* 272 8
+ 2990 1273
= 13785 13786
all 13787
spec 74 117 1724
spec 13788 5 13789
spec 13784 3384 13790
subst 13741 13745 13742 13781 13791
subst 13741 13742 13716 13743 13792
refl 13738
law 13794
subst 13740 13732 13716 13793 13795
+ 1 13735
= 13736 13797
= 13734 1
* 51 3384
+ 238 13800
+ 2895 12355
= 13802 1
+ 5 13800
+ 17 12355
= 13805 25
spec 56 3384 1724
refl 13804
law 13808
subst 13806 13800 3384 13807 13809
+ 1 12355
= 13802 13811
refl 13801
law 13813
subst 13812 238 5 3909 13814
subst 13803 13804 13721 13810 13815
spec 12375 3384 12381
subst 13799 13801 13721 13816 13817
refl 13733
law 13819
subst 13798 13731 13721 13818 13820
subst 13737 13738 13725 13796 13821
spec 3916 13721 3923
subst 13724 13733 13725 13822 13823
subst 13724 13725 13718 13730 13824
* 3893 13708
* 3895 13710
= 13827 3914
= 13710 1
* 5927 5
* 3893 17
= 13831 1
+ 238 69
+ 2895 426
= 13834 1
+ 5 69
+ 17 426
= 13837 25
refl 13836
law 13839
subst 13838 69 3384 13139 13840
= 13834 13263
refl 13833
law 13843
subst 13842 238 5 3909 13844
subst 13835 13836 13721 13841 13845
= 12455 12458
spec 3921 17 3922
spec 13847 5 13848
subst 13832 13833 13721 13846 13849
= 13710 1369
refl 13708
law 13852
subst 13851 173 5927 5972 13853
subst 13829 13830 13721 13850 13854
refl 13826
law 13856
subst 13828 13708 13721 13855 13857
* 1 13710
= 13711 13859
subst 13860 376 3893 3952 13714
subst 13720 13826 13722 13858 13861
subst 13720 13722 13718 13825 13862
subst 13719 13709 13718 13863 13714
* 5927 3890
+ 17 3746
* 3893 13866
= 13867 1
+ 3384 13238
+ 3890 13869
+ 4450 13336
+ 13866 13871
= 13872 1
+ 3741 13869
+ 5 13874
+ 3746 13871
+ 17 13876
= 13877 25
= 13876 1
+ 3384 13742
+ 3746 13336
+ 4450 13881
= 13882 12939
refl 13880
law 13884
subst 13883 13742 13716 13743 13885
+ 3746 12939
+ 4450 3747
= 13887 13888
+ 874 8
+ 874 1
+ 5 13891
= 13890 13892
all 13893
spec 34 3741 1724
spec 13894 3384 13895
spec 13889 13238 13896
subst 13879 13880 13717 13886 13897
refl 13875
law 13899
subst 13878 13874 13717 13898 13900
+ 13866 1
+ 17 3747
= 13902 13903
spec 10910 3741 10911
spec 13904 13869 13905
subst 13873 13875 13718 13901 13906
* 51 3890
* 17 3890
+ 13908 13909
* 51 13866
* 117 13866
+ 13911 13912
= 13913 1
+ 3890 13909
+ 13866 13912
= 13916 13902
= 13912 1
+ 69 13372
* 117 3746
+ 426 13920
= 13921 1
+ 3384 13372
+ 4450 13920
= 13924 12939
= 13920 1
* 3384 117
spec 13008 117 13009
* 426 132
= 13929 3753
refl 13382
law 13931
subst 13930 69 3384 13139 13932
= 1 13929
spec 13280 117 13281
subst 13934 13382 13372 13935 13932
subst 13926 13382 13927 13933 13936
subst 13926 13927 13238 13928 13937
refl 13923
law 13939
subst 13925 13372 13238 13938 13940
+ 1 13920
= 13921 13942
refl 13919
law 13944
subst 13943 69 3384 13139 13945
subst 13922 13923 13869 13941 13946
* 117 25
+ 426 331
= 13948 13949
spec 11813 5 11814
spec 13950 3741 13951
subst 13918 13919 13869 13947 13952
refl 13915
law 13954
subst 13917 13909 13869 13953 13955
+ 1 13912
= 13913 13957
= 13911 1
+ 238 13044
* 51 3746
+ 2895 13961
= 13962 1
+ 5 13044
+ 17 13961
= 13965 25
spec 56 3741 1724
refl 13964
law 13968
subst 13966 13044 3741 13967 13969
+ 1 13961
= 13962 13971
refl 13960
law 13973
subst 13972 238 5 3909 13974
subst 13963 13964 3890 13970 13975
spec 12375 3741 12381
subst 13959 13960 3890 13976 13977
refl 13910
law 13979
subst 13958 13908 3890 13978 13980
subst 13914 13915 13870 13956 13981
spec 13847 3890 13848
subst 13868 13910 13870 13982 13983
subst 13868 13870 13718 13907 13984
* 5927 1905
* 3893 3667
= 13987 12455
refl 13986
law 13989
subst 13988 1905 3890 3956 13990
* 1 3667
= 13705 13992
refl 13699
law 13994
subst 13993 173 5927 5972 13995
subst 13707 13986 13865 13991 13996
subst 13707 13865 13718 13985 13997
subst 13707 13718 13709 13864 13998
subst 13707 13709 7621 13715 13999
subst 13706 13699 7621 14000 13995
* 9194 1
= 14002 13580
= 1 13702
= 13702 1
* 589 376
* 14006 7621
* 596 638
* 14008 9194
* 1 9194
= 14009 14010
spec 3400 376 3401
refl 14007
law 14013
subst 14011 14006 7621 14012 14014
= 1 14009
* 14008 1
* 596 648
= 14017 14018
spec 3428 376 3429
spec 14019 7621 14020
subst 14016 14007 13700 14021 14014
subst 14005 14007 13522 14015 14022
refl 13700
law 14024
subst 14004 13700 13522 14023 14025
refl 13523
law 14027
subst 14003 13522 13700 14026 14028
subst 13704 7621 13699 14001 14029
* 3667 1
* 8178 14031
* 13705 1694
= 14032 14033
* 8224 59
* 645 2075
= 14035 14036
all 14037
* 6556 59
* 1021 70
= 14039 14040
all 14041
all 14042
spec 432 173 1724
spec 14043 589 14044
spec 14038 1905 14045
spec 14034 13563 14046
subst 13698 13701 13523 14030 14047
refl 13584
law 14049
subst 13697 13584 13523 14048 14050
refl 13578
law 14052
subst 13696 13523 13584 14051 14053
subst 13583 13586 13569 13694 14054
+ 13575 1
= 13576 14056
refl 13574
law 14058
subst 14057 13521 13524 1724 14059
subst 13577 13578 13569 14055 14060
+ 13556 1
* 9195 14062
+ 13575 13672
= 14063 14064
* 13545 8
+ 13546 13678
= 14066 14067
all 14068
spec 74 7622 1724
spec 14069 13564 14070
spec 14065 1 14071
subst 13572 13574 13569 14061 14072
mp 13570 13571 14073
intro 14074
mp 13562 13566 14075
intro 14076
mp 13554 1724 14077
intro 14078
gen 14079
mp 13527 13543 14080
intro 14081
dne 14082
mp 13520 1724 14083
intro 14084
gen 14085
mp 13440 13511 14086
intro 14087
dne 14088
mp 13437 1724 14089
intro 14090
gen 14091
mp 455 1724 14092
intro 14093
dne 14094
intro 14095
intro 14096
intro 14097
intro 14098
gen 14099
gen 14100
gen 14101
gen 14102
mp 478 13427 14103
intro 14104
* 5041 69
= 14106 1
* 117 83
* 117 69
* 132 14109
= 14110 1
* 117 11912
* 151 153
= 1 14113
spec 5081 70 5087
refl 428
law 14116
subst 14114 428 14112 14115 14117
= 14110 1418
= 14109 1
* 17 153
= 1 14121
= 14121 1
= 14121 70
refl 11912
law 14125
subst 14124 70 1369 12994 14126
subst 14123 13370 13234 13391 14127
subst 14122 11912 13234 14128 14126
* 17 64
= 13744 1
* 1 69
= 13753 59
refl 14132
law 14134
subst 14133 69 3384 13139 14135
* 1369 5
spec 12986 5 12987
* 70 5
= 13761 1369
refl 14139
law 14141
subst 14140 70 1369 12994 14142
= 1 13761
spec 5069 5 12999
subst 14144 14139 14130 14145 14142
subst 14131 14139 14137 14143 14146
subst 14131 14137 14132 14138 14147
subst 14131 14132 13234 14136 14148
= 14109 331
refl 83
law 14151
subst 14150 59 64 12967 14152
subst 14120 14130 13234 14149 14153
subst 14120 13234 11912 14129 14154
refl 14108
law 14156
subst 14119 83 11912 14155 14157
subst 14111 14112 428 14118 14158
spec 12291 59 12292
subst 14107 14108 428 14159 14160
gen 14161
gen 14162
gen 14163
gen 14164
mp 433 14105 14165
intro 14166
spec 415 1 1724
mp 322 14168 1724
* 173 1
* 17 12875
s 14171
= 14170 14172
imp 14173 89
all 14174
imp 14175 89
s 59
* 6 14177
= 14178 419
spec 14174 14177 1724
s 64
* 198 14181
* 1 1
* 1 14183
s 14184
= 14182 14185
subst 4475 5 198 1724 4477
* 6 5
s 14188
* 7857 14189
= 14190 1
+ 14183 14184
+ 14183 14192
+ 14183 14193
+ 1 14194
+ 1 14195
+ 1 14196
+ 51 14197
+ 51 14198
* 198 198
* 198 14200
s 14201
* 6 6
* 6 14203
s 14204
= 1 14205
= 14205 1
+ 14198 51
+ 417 418
+ 417 14209
+ 417 14210
+ 5 14211
+ 5 14212
+ 5 14213
+ 51 14214
+ 14215 51
= 14216 1
+ 14197 51
+ 51 14218
+ 14214 51
+ 51 14220
= 14221 309
= 14220 1
+ 51 14196
+ 1 14224
spec 12411 14196 12413
+ 14196 51
+ 1 14227
+ 14213 51
+ 5 14229
= 14230 8
= 14229 1
+ 51 14195
+ 1 14233
spec 12411 14195 12413
+ 14195 51
+ 1 14236
+ 14212 51
+ 5 14238
= 14239 8
= 14238 1
+ 51 14194
+ 1 14242
spec 12411 14194 12413
+ 14194 51
+ 1 14245
+ 14211 51
+ 5 14247
= 14248 8
= 14247 1
+ 51 14193
+ 14183 14251
+ 417 309
+ 417 1
+ 51 14254
= 14253 14255
+ 12875 8
+ 12875 1
+ 5 14258
= 14257 14259
all 14260
spec 34 14183 1724
spec 14261 51 14262
spec 14256 14193 14263
+ 14193 51
+ 14183 14265
+ 14210 51
+ 417 14267
= 14268 14254
= 14267 1
+ 51 14192
+ 14183 14271
spec 14256 14192 14263
+ 14192 51
+ 14183 14274
+ 14209 51
+ 417 14276
= 14277 14254
= 14276 1
+ 51 14184
+ 14183 14280
spec 14256 14184 14263
+ 14184 51
+ 14183 14283
+ 418 51
+ 417 14285
= 14286 14254
+ 418 1
+ 1 418
= 14288 14289
spec 15 14184 1724
spec 14290 51 14291
refl 14284
law 14293
subst 14287 14283 14280 14292 14294
+ 14209 1
+ 417 14288
= 14296 14297
+ 12875 5
+ 14299 1
= 14300 14257
all 14301
spec 23 14183 1724
spec 14302 14184 14303
spec 14298 51 14304
subst 14279 14284 14281 14295 14305
subst 14279 14281 14271 14282 14306
refl 14275
law 14308
subst 14278 14274 14271 14307 14309
+ 14210 1
+ 417 14296
= 14311 14312
spec 14302 14192 14303
spec 14313 51 14314
subst 14270 14275 14272 14310 14315
subst 14270 14272 14251 14273 14316
refl 14266
law 14318
subst 14269 14265 14251 14317 14319
+ 14211 1
+ 417 14311
= 14321 14322
spec 14302 14193 14303
spec 14323 51 14324
subst 14250 14266 14252 14320 14325
subst 14250 14252 14242 14264 14326
refl 14246
law 14328
subst 14249 14245 14242 14327 14329
+ 14212 1
+ 5 14321
= 14331 14332
spec 22 14194 10952
spec 14333 51 14334
subst 14241 14246 14243 14330 14335
subst 14241 14243 14233 14244 14336
refl 14237
law 14338
subst 14240 14236 14233 14337 14339
+ 14213 1
+ 5 14331
= 14341 14342
spec 22 14195 10952
spec 14343 51 14344
subst 14232 14237 14234 14340 14345
subst 14232 14234 14224 14235 14346
refl 14228
law 14348
subst 14231 14227 14224 14347 14349
+ 14214 1
+ 5 14341
= 14351 14352
spec 22 14196 10952
spec 14353 51 14354
subst 14223 14228 14225 14350 14355
subst 14223 14225 14198 14226 14356
refl 14219
law 14358
subst 14222 14218 14198 14357 14359
+ 14215 1
+ 51 14351
= 14361 14362
spec 12922 14197 12923
spec 14363 51 14364
subst 14217 14219 14199 14360 14365
s 14198
= 1 14216
+ 14198 0
s 14369
+ 14215 0
s 14371
= 14372 198
add0 14198
law 14374
refl 14370
law 14376
subst 14373 14369 14198 14375 14377
addS 14198 0
law 14379
subst 14217 14370 14367 14378 14380
refl 14208
law 14382
subst 14368 14208 14367 14381 14383
= 14205 198
= 14204 1
+ 1 14183
+ 1 14387
+ 51 14388
* 309 14389
+ 5 417
+ 5 14391
+ 51 14392
* 3917 14393
= 14394 1
+ 1 14193
+ 14389 14396
+ 5 14210
+ 14393 14398
= 14399 1
+ 14388 14396
+ 51 14401
+ 14392 14398
+ 51 14403
= 14404 309
= 14403 1
+ 14387 14396
+ 1 14407
+ 14391 14398
+ 5 14409
= 14410 8
= 14409 1
+ 14183 14396
+ 1 14413
+ 417 14398
+ 5 14415
= 14416 8
+ 417 8
+ 5 14254
= 14418 14419
spec 14261 1 14262
spec 14420 14193 14421
refl 14414
law 14423
subst 14417 14413 14195 14422 14424
+ 14391 1
= 14426 14419
spec 22 14183 10952
spec 14427 14396 14428
subst 14412 14414 14196 14425 14429
refl 14408
law 14431
subst 14411 14407 14196 14430 14432
+ 14392 1
+ 5 14426
= 14434 14435
spec 22 14387 10952
spec 14436 14396 14437
subst 14406 14408 14197 14433 14438
refl 14402
law 14440
subst 14405 14401 14197 14439 14441
+ 14393 1
+ 51 14434
= 14443 14444
spec 12922 14388 12923
spec 14445 14396 14446
subst 14400 14402 14198 14442 14447
* 51 14389
* 1 14389
+ 14449 14450
* 51 14393
* 5 14393
+ 14452 14453
= 14454 1
+ 14389 14450
+ 14393 14453
= 14457 14443
= 14453 1
* 1 14388
+ 52 14460
* 5 14392
+ 11003 14462
= 14463 1
+ 1 14460
+ 5 14462
= 14466 8
= 14462 1
* 1 14387
+ 14183 14469
* 5 14391
+ 417 14471
= 14472 14254
* 5 8
+ 417 59
= 14474 14475
spec 73 1 11056
spec 14476 14183 14477
refl 14470
law 14479
subst 14473 14469 14192 14478 14480
spec 14476 14387 14477
subst 14468 14470 14193 14481 14482
refl 14465
law 14484
subst 14467 14460 14193 14483 14485
+ 1 14462
= 14463 14487
refl 14461
law 14489
subst 14488 52 1 11064 14490
subst 14464 14465 14396 14486 14491
spec 11071 14388 11072
subst 14459 14461 14396 14492 14493
refl 14456
law 14495
subst 14458 14450 14396 14494 14496
+ 1 14453
= 14454 14498
= 14452 1
* 51 14388
+ 13041 14501
* 51 14392
+ 13041 14503
= 14504 1
+ 51 14501
+ 51 14503
= 14507 309
= 14503 1
* 51 14387
+ 55 14510
* 51 14391
+ 238 14512
= 14513 1
+ 1 14510
+ 5 14512
= 14516 8
= 14512 1
* 51 14183
+ 55 14519
* 51 417
+ 238 14521
= 14522 1
+ 1 14519
+ 5 14521
= 14525 8
spec 56 14183 1724
refl 14524
law 14528
subst 14526 14519 14183 14527 14529
+ 1 14521
= 14522 14531
refl 14520
law 14533
subst 14532 55 1 2841 14534
subst 14523 14524 14387 14530 14535
spec 12379 1 12380
spec 12378 14183 14537
subst 14518 14520 14387 14536 14538
refl 14515
law 14540
subst 14517 14510 14387 14539 14541
+ 1 14512
= 14513 14543
refl 14511
law 14545
subst 14544 55 1 2841 14546
subst 14514 14515 14388 14542 14547
spec 12378 14387 14537
subst 14509 14511 14388 14548 14549
refl 14506
law 14551
subst 14508 14501 14388 14550 14552
+ 1 14503
= 14504 14554
refl 14502
law 14556
subst 14555 13041 51 13056 14557
subst 14505 14506 14389 14553 14558
spec 13063 14388 13064
subst 14500 14502 14389 14559 14560
refl 14451
law 14562
subst 14499 14449 14389 14561 14563
subst 14455 14456 14397 14497 14564
spec 3921 1 3922
spec 3920 14389 14566
subst 14395 14451 14397 14565 14567
subst 14395 14397 14198 14448 14568
* 309 14200
* 3917 14203
= 14571 3918
= 14203 1
* 309 309
* 3917 3917
= 14575 1
+ 309 14387
spec 12921 14387 13498
* 1 309
+ 13061 14579
* 51 3917
* 5 3917
+ 14581 14582
= 14583 1
+ 309 14579
+ 3917 14582
= 14586 12920
= 14582 1
+ 52 14183
+ 11003 417
+ 1 417
= 14590 14591
refl 14589
law 14593
subst 14592 52 1 11064 14594
spec 11071 1 11072
subst 14588 14589 14387 14595 14596
refl 14585
law 14598
subst 14587 14579 14387 14597 14599
+ 1 14582
= 14583 14601
= 14581 1
+ 13041 238
= 14604 1
+ 51 55
+ 51 238
= 14607 309
refl 14606
law 14609
subst 14608 55 1 2841 14610
+ 1 238
= 14604 14612
refl 13062
law 14614
subst 14613 13041 51 13056 14615
subst 14605 14606 309 14611 14616
spec 13063 1 13064
subst 14603 13062 309 14617 14618
refl 14580
law 14620
subst 14602 13061 309 14619 14621
subst 14584 14585 14577 14600 14622
spec 3920 309 14566
subst 14576 14580 14577 14623 14624
subst 14576 14577 14389 14578 14625
* 309 198
* 3917 6
= 14628 3918
refl 14627
law 14630
subst 14629 198 309 2947 14631
* 1 6
= 14203 14633
refl 14200
law 14635
subst 14634 198 309 2947 14636
subst 14573 14627 14574 14632 14637
subst 14573 14574 14389 14626 14638
refl 14570
law 14640
subst 14572 14200 14389 14639 14641
* 1 14203
= 14204 14643
refl 14201
law 14645
subst 14644 198 309 2947 14646
subst 14386 14570 14390 14642 14647
subst 14386 14390 14198 14569 14648
refl 14202
law 14650
subst 14385 14201 14198 14649 14651
subst 14207 14367 14208 14384 14652
subst 14207 14208 14199 14366 14653
subst 14206 14202 14199 14654 14651
+ 51 309
+ 51 14387
* 14656 14657
+ 51 3917
+ 51 14391
* 14659 14660
= 14661 1
+ 1 14396
+ 51 14663
+ 14657 14664
+ 5 14398
+ 51 14666
+ 14660 14667
= 14668 1
+ 14387 14664
+ 51 14670
+ 14391 14667
+ 51 14672
= 14673 309
= 14672 1
+ 14183 14664
+ 1 14676
+ 417 14667
+ 5 14678
= 14679 8
= 14678 1
+ 14183 14663
+ 51 14682
+ 417 14666
+ 51 14684
= 14685 309
= 14684 1
spec 14420 14396 14421
subst 14687 14414 14196 14425 14688
refl 14683
law 14690
subst 14686 14682 14196 14689 14691
spec 14256 14663 14263
subst 14681 14683 14224 14692 14693
refl 14677
law 14695
subst 14680 14676 14224 14694 14696
spec 14427 14664 14428
subst 14675 14677 14225 14697 14698
subst 14675 14225 14198 14226 14699
refl 14671
law 14701
subst 14674 14670 14198 14700 14702
+ 14660 1
+ 51 14426
= 14704 14705
spec 12922 14387 12923
spec 14706 14664 14707
subst 14669 14671 14199 14703 14708
* 51 14657
* 309 14657
+ 14710 14711
* 51 14660
* 3917 14660
+ 14713 14714
= 14715 1
+ 14657 14711
+ 14660 14714
= 14718 14704
= 14714 1
+ 1 14192
+ 14657 14721
+ 5 14209
+ 14660 14723
= 14724 1
+ 14387 14721
+ 51 14726
+ 14391 14723
+ 51 14728
= 14729 309
= 14728 1
+ 14183 14721
+ 1 14732
+ 417 14723
+ 5 14734
= 14735 8
spec 14420 14192 14421
refl 14733
law 14738
subst 14736 14732 14396 14737 14739
spec 14427 14721 14428
subst 14731 14733 14663 14740 14741
refl 14727
law 14743
subst 14730 14726 14663 14742 14744
spec 14706 14721 14707
subst 14725 14727 14664 14745 14746
* 1 14657
+ 14710 14748
* 5 14660
+ 14713 14750
= 14751 1
+ 14657 14748
+ 14660 14750
= 14754 14704
= 14750 1
+ 52 14469
+ 11003 14471
= 14758 1
+ 1 14469
+ 5 14471
= 14761 8
refl 14760
law 14763
subst 14762 14469 14192 14478 14764
+ 1 14471
= 14758 14766
refl 14757
law 14768
subst 14767 52 1 11064 14769
subst 14759 14760 14721 14765 14770
spec 11071 14387 11072
subst 14756 14757 14721 14771 14772
refl 14753
law 14774
subst 14755 14748 14721 14773 14775
+ 1 14750
= 14751 14777
= 14713 1
+ 13041 14510
+ 13041 14512
= 14781 1
+ 51 14510
+ 51 14512
= 14784 309
refl 14783
law 14786
subst 14785 14510 14387 14539 14787
= 14781 14543
refl 14780
law 14790
subst 14789 13041 51 13056 14791
subst 14782 14783 14657 14788 14792
spec 13063 14387 13064
subst 14779 14780 14657 14793 14794
refl 14749
law 14796
subst 14778 14710 14657 14795 14797
subst 14752 14753 14722 14776 14798
spec 3920 14657 14566
subst 14720 14749 14722 14799 14800
subst 14720 14722 14664 14747 14801
refl 14717
law 14803
subst 14719 14711 14664 14802 14804
+ 1 14714
= 14715 14806
refl 14712
law 14808
subst 14807 14710 14657 14795 14809
subst 14716 14717 14665 14805 14810
* 14659 1
+ 55 3918
= 14812 14813
spec 3921 309 3922
spec 14814 14657 14815
subst 14662 14712 14665 14811 14816
subst 14662 14665 14199 14709 14817
* 198 1
s 14819
* 14656 14820
* 14659 14189
= 14822 14812
= 14189 1
+ 14387 51
+ 14391 51
= 14826 1
+ 51 14183
+ 1 14828
spec 12411 14183 12413
+ 14183 51
+ 1 14831
+ 417 51
+ 5 14833
= 14834 8
= 14254 14591
spec 15 14183 1724
spec 14836 51 14837
refl 14832
law 14839
subst 14835 14831 14828 14838 14840
spec 14427 51 14428
subst 14827 14832 14829 14841 14842
subst 14827 14829 14657 14830 14843
s 14387
= 1 14826
+ 14387 0
s 14847
+ 14391 0
s 14849
= 14850 198
add0 14387
law 14852
refl 14848
law 14854
subst 14851 14847 14387 14853 14855
addS 14387 0
law 14857
subst 14827 14848 14845 14856 14858
refl 14825
law 14860
subst 14846 14825 14845 14859 14861
= 14189 198
= 14188 1
* 309 1
* 3917 5
= 14866 1
+ 55 14183
+ 238 417
= 14869 14591
refl 14868
law 14871
subst 14870 55 1 2841 14872
spec 3920 1 14566
subst 14867 14868 14387 14873 14874
= 14188 64
refl 14819
law 14877
subst 14876 198 309 2947 14878
subst 14864 14865 14387 14875 14879
refl 14820
law 14881
subst 14863 14819 14387 14880 14882
subst 14824 14845 14825 14862 14883
subst 14824 14825 14657 14844 14884
refl 14821
law 14886
subst 14823 14820 14657 14885 14887
* 1 14189
= 14190 14889
s 198
= 7857 1
+ 309 51
+ 3917 51
= 14894 1
+ 51 2918
+ 51 2921
= 14897 309
refl 14896
law 14899
subst 14898 2918 309 2920 14900
spec 12921 51 13498
subst 14895 14896 14656 14901 14902
s 309
= 1 14894
+ 309 0
s 14906
+ 3917 0
s 14908
= 14909 198
add0 309
law 14911
refl 14907
law 14913
subst 14910 14906 309 14912 14914
addS 309 0
law 14916
subst 14895 14907 14904 14915 14917
refl 14893
law 14919
subst 14905 14893 14904 14918 14920
= 7857 198
refl 14891
law 14923
subst 14922 198 309 2947 14924
subst 14892 14904 14893 14921 14925
subst 14892 14893 14656 14903 14926
* 14891 14820
refl 14928
law 14929
subst 14890 14891 14656 14927 14930
subst 14191 14821 14658 14888 14931
subst 14191 14658 14199 14818 14932
subst 14191 14199 14202 14655 14933
subst 14186 198 5 14187 14934
mp 14179 14180 14935
intro 14936
mp 14176 1724 14937
intro 14938
gen 14939
mp 201 14169 14940
intro 14941
dne 14942
intro 14943
gen 14944
mp 425 14167 14945
intro 14946
spec 203 1 1724
imp 322 1782
spec 194 0 1724
spec 14949 1 14950
mp 322 14951 1724
mp 1781 14952 3034
intro 14953
mp 197 14948 14954
intro 14955
gen 14956
mp 416 14947 14957
intro 14958
imp 403 89
all 14960
= 9588 17
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 693 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
* 198 5
spec 393 14972 1724
spec 14971 17 14973
imp 701 89
all 14975
imp 14976 89
spec 14975 1 1724
imp 9595 701
* 458 1
+ 14980 5
= 14981 589
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 7346 14986
imp 14987 89
imp 14988 7355
all 14989
= 396 596
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 262 14995
imp 14996 89
= 596 264
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 262 15002
imp 15003 89
imp 14997 15004
all 15005
all 15006
spec 407 117 1724
spec 15007 17 15008
spec 14990 5 15009
spec 14979 1 15010
mp 403 15011 1724
mp 271 14978 15012
intro 15013
mp 14977 1724 15014
intro 15015
gen 15016
mp 14961 14974 15017
intro 15018
dne 15019
gen 15020
gen 15021
gen 15022
mp 414 14959 15023
intro 15024
mp 402 1724 9734
intro 15026
dne 15027
mp 262 1724 15028
mp 400 1724 1724
intro 15030
intro 15031
mp 402 1724 15032
intro 15033
dne 15034
spec 541 1 1724
= 1 9747
subst 15037 396 132 1724 9755
subst 3446 396 264 9756 15038
mp 265 15036 15039
intro 15040
mp 543 1724 15041
intro 15042
gen 15043
mp 399 15035 15044
intro 15045
dne 15046
mp 268 15029 15047
intro 15048
intro 15049
gen 15050
gen 15051
gen 15052
gen 15053
mp 408 15025 15054
intro 15055
= 382 173
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 380 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 392 15066
all 15067
+ 14170 5
= 15069 0
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 2721 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
ind 392
+ 58 0
= 15081 0
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 313 15086
imp 15087 89
spec 15077 0 1724
mp 313 1724 13442
* 198 0
+ 15091 0
= 15092 0
spec 15083 0 1724
* 6 0
+ 15095 0
= 15096 1
mul0 198
law 15098
add0 15091
law 15100
subst 15097 15091 0 15099 15101
mp 15093 15094 15102
intro 15103
mp 15085 15090 15104
intro 15105
mp 15088 15089 15106
intro 15107
mp 15079 15080 15108
+ 648 5
= 15110 376
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 12549 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
mp 386 1724 1724
intro 15121
intro 15122
mp 388 1724 15123
intro 15124
dne 15125
+ 9792 5
= 15127 638
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 12640 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
= 6 376
imp 15138 89
= 7560 638
imp 15140 89
all 15141
imp 15142 89
+ 648 173
= 15144 376
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15143 15149
imp 15150 89
spec 15135 6 1724
imp 13475 89
= 7565 5
imp 15154 89
all 15155
imp 15156 89
imp 15153 15157
imp 2751 15158
spec 215 6 1724
spec 15159 376 15160
mp 8913 15161 1724
mp 15139 15162 1724
mp 15143 1724 15163
+ 381 6
= 15165 173
spec 15146 1 1724
+ 645 173
= 15168 1
s 382
s 9777
= 15171 198
refl 15170
law 15173
subst 15172 382 17 1724 15174
addS 381 5
law 15176
subst 15169 15170 173 15175 15177
mp 15166 15167 15178
intro 15179
mp 15148 15164 15180
intro 15181
mp 15151 15152 15182
intro 15183
mp 15137 1724 15184
intro 15185
+ 648 0
= 15187 376
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 10526 15192
imp 15193 89
spec 15135 0 1724
spec 313 117 1724
mp 10526 1724 15196
* 376 198
+ 15198 0
= 15199 173
spec 15189 198 1724
+ 10217 0
= 15202 1
+ 381 376
= 10059 1
+ 64 1
+ 64 173
= 15206 15207
= 1 638
= 1 173
refl 6
law 15211
subst 15210 6 376 1724 15212
refl 376
law 15214
subst 15209 376 6 15213 15215
+ 58 6
refl 15217
law 15218
subst 15208 6 376 15216 15219
subst 15205 15165 173 15178 15220
mulS 376 1
law 15222
add0 15198
law 15224
subst 15203 15198 15204 15223 15225
subst 15203 15204 173 15221 15226
mp 15200 15201 15227
intro 15228
mp 15191 15197 15229
intro 15230
mp 15194 15195 15231
intro 15232
mp 15137 1724 15233
intro 15234
mp 15139 15186 15235
intro 15236
dne 15237
mp 15137 1724 15238
intro 15239
gen 15240
mp 385 15126 15241
intro 15242
dne 15243
intro 15244
mp 388 1724 9950
intro 15246
dne 15247
mp 380 15245 15248
mp 15120 1724 15249
intro 15250
gen 15251
mp 391 1724 15252
intro 15253
dne 15254
intro 15255
gen 15256
mp 15068 15109 15257
gen 15258
mp 394 15056 15259
intro 15260
= 8 376
imp 15262 89
all 15263
imp 15264 89
imp 15265 361
imp 322 15266
all 15267
imp 15268 365
imp 15269 89
imp 15270 89
imp 322 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 373 15276
all 15277
imp 1550 361
imp 322 15279
all 15280
imp 15281 205
imp 15282 89
imp 15283 89
imp 322 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
ind 373
= 59 173
imp 15291 89
all 15292
imp 15293 89
imp 1550 15294
imp 322 15295
all 15296
imp 107 89
imp 15297 15298
imp 15299 89
imp 15300 89
imp 313 15301
imp 15302 89
spec 15287 198 1724
= 309 0
imp 15305 89
all 15306
imp 15307 89
spec 186 0 1724
imp 113 322
imp 318 15310
all 15311
spec 130 51 1724
spec 15312 1 15313
spec 15311 0 15314
mp 322 15315 1724
mp 1550 15316 1724
mp 15308 15309 15317
intro 15318
dne 15319
intro 15320
intro 15321
gen 15322
mp 15297 1724 15323
mp 107 15324 9570
intro 15325
mp 15300 15090 15326
intro 15327
mp 15303 15304 15328
intro 15329
mp 15289 15290 15330
= 8 638
imp 15332 89
all 15333
imp 15334 89
imp 15335 361
imp 322 15336
all 15337
imp 712 89
imp 15338 15339
imp 15340 89
imp 15341 89
imp 322 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
* 5 173
= 309 15348
imp 15349 89
all 15350
imp 15351 89
* 17 376
= 59 15353
imp 15354 89
all 15355
imp 15356 89
imp 15265 15357
imp 322 15358
all 15359
= 118 15348
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 15360 15365
imp 15366 89
imp 15367 89
imp 15352 15368
imp 15369 89
spec 15345 14633 1724
= 309 173
imp 15372 89
all 15373
imp 15374 89
spec 329 1 1724
spec 328 6 15376
mp 322 15377 1724
spec 313 5 1724
mp 15375 15378 15379
mp 15352 1724 15380
imp 15210 89
= 70 117
imp 15383 89
all 15384
imp 15385 89
= 70 153
imp 15387 89
all 15388
imp 15389 89
imp 15386 15390
spec 342 1 1724
spec 341 5 15392
spec 15391 173 15393
imp 441 493
imp 322 15395
spec 15396 1 1724
mp 322 15397 1724
spec 344 17 12758
spec 214 173 10312
mp 15265 15400 1724
mp 15382 15401 1724
mp 380 15399 15402
mp 357 15398 15403
mp 361 15394 15404
mp 15357 1724 15405
intro 15406
= 64 15348
spec 15355 5 1724
= 1369 15353
subst 2155 1 173 1724 2204
* 1 376
= 381 15412
spec 66 173 1724
spec 15413 5 15414
subst 15410 173 1 15411 15415
mp 15408 15409 15416
intro 15417
mp 15357 1724 15418
intro 15419
mp 15382 15407 15420
intro 15421
dne 15422
intro 15423
intro 15424
gen 15425
mp 15360 1724 15426
= 8 15348
imp 15428 89
all 15429
imp 15430 89
spec 8702 1 8703
spec 10471 14633 15432
mp 126 15433 1724
spec 352 1 1724
spec 351 6 15435
mp 15375 15436 15379
mp 15431 15434 15437
mp 15364 15427 15438
intro 15439
mp 15367 15381 15440
intro 15441
mp 15370 15371 15442
intro 15443
intro 15444
mp 126 1724 1724
intro 15446
intro 15447
mp 366 1724 15448
intro 15449
dne 15450
mp 126 15445 15451
intro 15452
mp 364 1724 1724
intro 15454
intro 15455
mp 366 1724 15456
intro 15457
dne 15458
mp 364 15453 15459
intro 15460
mp 367 1724 1724
intro 15462
intro 15463
mp 369 1724 15464
intro 15465
dne 15466
mp 367 15461 15467
intro 15468
mp 369 1724 8870
intro 15470
dne 15471
mp 322 15469 15472
intro 15473
mp 370 15474 1724
mp 15347 1724 15475
intro 15476
gen 15477
mp 372 1724 15478
intro 15479
dne 15480
intro 15481
gen 15482
mp 15278 15331 15483
gen 15484
mp 375 15261 15485
intro 15486
+ 11006 1
= 15488 69
imp 15489 89
all 15490
imp 15491 89
= 25 11006
imp 15493 89
all 15494
imp 15495 89
= 118 11800
imp 15497 89
all 15498
imp 15499 89
+ 11800 1
= 15501 5
imp 15502 89
all 15503
imp 15504 89
imp 15505 126
imp 15500 15506
spec 10472 11003 10473
spec 15507 59 15508
= 5 11003
spec 10319 11003 10320
= 1 11006
refl 11003
law 15513
subst 15512 11003 5 5681 15514
mp 15510 15511 15515
mp 15496 15509 15516
= 15501 153
imp 15518 89
all 15519
imp 15520 89
imp 322 15521
imp 12571 15522
= 152 2951
imp 15524 89
all 15525
imp 15526 89
imp 113 15527
imp 10518 15528
all 15529
= 2966 153
imp 15531 89
all 15532
imp 15533 89
imp 113 15534
imp 2437 15535
all 15536
all 15537
spec 162 5 1724
spec 15538 5 15539
spec 15530 51 15540
spec 15523 1 15541
mp 8905 15542 8907
mp 322 15543 1724
mp 15492 15517 15544
intro 15545
gen 15546
gen 15547
mp 353 15487 15548
intro 15549
+ 5954 1
= 15551 2921
imp 15552 89
all 15553
imp 15554 89
= 6005 18
imp 15556 89
all 15557
imp 15558 89
imp 15559 1319
all 15560
spec 171 5 1724
spec 15561 1 15562
spec 169 51 15563
= 174 2921
imp 15565 89
all 15566
imp 15567 89
= 15551 173
imp 15569 89
all 15570
imp 15571 89
+ 3928 1
= 15573 376
imp 15574 89
all 15575
imp 15576 89
= 15573 5
imp 15578 89
all 15579
imp 15580 89
imp 2751 15581
imp 15577 15582
+ 3933 1
= 15584 17
imp 15585 89
all 15586
imp 15587 89
= 15584 5
imp 15589 89
all 15590
imp 15591 89
imp 113 15592
imp 15588 15593
all 15594
spec 130 2921 1724
spec 15595 6 15596
spec 15583 2918 15597
= 2921 6
imp 13478 15581
spec 115 2921 1724
spec 15600 6 15601
subst 15210 6 3917 13491 15212
subst 13478 3917 6 15603 13476
mp 15599 15602 15604
mp 15572 15598 15605
= 7 2921
imp 15607 89
all 15608
imp 15609 89
= 742 173
imp 15611 89
all 15612
imp 15613 89
imp 191 2751
imp 15614 15615
spec 6760 198 6761
spec 15616 2918 15617
mp 178 15618 1724
= 198 2918
spec 2913 2918 2914
subst 2922 2918 309 2920 2938
subst 2912 309 2918 15622 2947
mp 15620 15621 15623
mp 15610 15619 15624
mp 15568 15606 15625
mp 15555 15564 15626
intro 15627
gen 15628
gen 15629
mp 346 15550 15630
intro 15631
= 1418 426
imp 15633 89
all 15634
imp 15635 89
* 117 64
= 15637 69
spec 15634 64 1724
* 132 3384
= 15640 1
* 331 5
* 2951 17
= 15643 1369
refl 15642
law 15645
subst 15644 331 17 1724 15646
= 1 15643
spec 5877 5 5878
subst 15648 15642 15637 15649 15646
subst 15641 15642 69 15647 15650
mp 15638 15639 15651
intro 15652
mp 15636 1724 15653
intro 15654
gen 15655
mp 334 1724 15656
intro 15657
dne 15658
intro 15659
gen 15660
gen 15661
gen 15662
mp 343 15632 15663
intro 15664
+ 13041 1
= 15666 69
imp 15667 89
all 15668
imp 15669 89
= 309 13041
imp 15671 89
all 15672
imp 15673 89
= 15666 5
imp 15675 89
all 15676
imp 15677 89
imp 15678 322
imp 15674 15679
spec 15312 13041 15313
spec 15680 59 15681
= 51 13041
imp 1765 322
spec 115 51 1724
spec 15684 13041 15685
= 1 13041
refl 13041
law 15688
subst 15687 13041 51 13056 15689
mp 15683 15686 15690
mp 15674 15682 15691
= 15666 153
imp 15693 89
all 15694
imp 15695 89
imp 322 15696
imp 570 15697
= 10537 2951
imp 15699 89
all 15700
imp 15701 89
imp 113 15702
imp 437 15703
all 15704
spec 10552 5 10553
spec 15705 51 15706
spec 15698 1 15707
mp 318 15708 1724
mp 322 15709 1724
mp 15670 15692 15710
intro 15711
intro 15712
gen 15713
gen 15714
mp 330 15665 15715
intro 15716
imp 102 313
spec 180 0 1724
spec 15718 1 15719
mp 102 15720 2149
gen 15721
mp 314 15717 15722
intro 15723
= 51 245
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 243 15729
imp 15730 89
= 51 264
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 262 15736
imp 15737 89
s 5058
+ 15739 1
= 15740 278
imp 15741 89
all 15742
imp 15743 89
+ 283 5058
= 51 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 15738 15752
imp 256 15753
all 15754
all 15755
imp 15731 89
imp 15756 15757
imp 15758 89
imp 15759 89
imp 15731 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
spec 305 51 1724
s 13041
= 237 15767
imp 15768 89
all 15769
imp 15770 89
* 1 15767
+ 15772 51
= 51 15773
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15771 15778
imp 15779 89
* 173 51
s 15781
= 7 15782
imp 15783 89
all 15784
imp 15785 89
* 1 15782
+ 15787 5
= 51 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15786 15793
imp 15794 89
+ 3762 1
* 276 51
s 15797
= 15796 15798
imp 15799 89
all 15800
imp 15801 89
* 1 15798
+ 15803 3741
= 51 15804
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 15802 15809
imp 15810 89
imp 15795 15811
imp 256 15812
all 15813
all 15814
imp 15780 89
imp 15815 15816
imp 15817 89
imp 15818 89
imp 15780 15819
imp 15820 89
spec 15763 51 1724
+ 236 0
= 15823 15767
spec 15769 0 1724
= 15823 1
+ 51 51
= 1 15767
= 15767 1
= 1 15827
= 15827 1
+ 51 0
s 15832
= 15833 198
add0 51
law 15835
refl 15833
law 15837
subst 15834 15832 51 15836 15838
addS 51 0
law 15840
subst 15831 15833 236 15839 15841
refl 15827
law 15843
subst 15830 15827 236 15842 15844
= 15767 198
refl 15767
law 15847
subst 15846 13041 51 13056 15848
subst 15829 236 15827 15845 15849
subst 15828 15767 15827 15850 15848
+ 15827 0
add0 15827
law 15853
= 15823 2924
refl 15823
law 15856
subst 15855 236 15827 15845 15857
subst 15826 15852 15827 15854 15858
subst 15826 15827 15767 15851 15859
mp 15824 15825 15860
intro 15861
mp 15771 1724 15862
* 0 15767
+ 15864 51
= 51 15865
spec 15775 0 1724
= 1 15865
= 15865 1
+ 0 51
spec 3 51 1724
= 15865 2918
= 15864 1
* 0 15827
spec 49 15827 1724
= 15864 48
refl 15864
law 15877
subst 15876 15767 15827 15850 15878
subst 15873 15874 0 15875 15879
refl 15865
law 15881
subst 15872 15864 0 15880 15882
subst 15869 15870 51 15871 15883
subst 15868 15865 51 15884 15882
mp 15866 15867 15885
intro 15886
mp 15777 15863 15887
intro 15888
mp 15780 1724 15889
mp 15815 1724 8969
mp 15780 15891 15889
intro 15892
mp 15818 15890 15893
intro 15894
mp 15821 15822 15895
intro 15896
mp 15765 15766 15897
intro 15898
gen 15899
mp 308 15724 15900
intro 15901
imp 122 89
= 226 225
= 225 5026
= 17 117
imp 15905 15906
imp 13447 15907
= 5026 226
= 117 5
imp 15909 15910
imp 1319 15911
all 15912
spec 231 5 1724
spec 15913 17 15914
spec 15908 1 15915
imp 15339 441
spec 211 17 1724
spec 15917 5 15918
mp 15903 15919 1724
mp 452 15916 15920
* 117 6
= 1 15922
refl 225
law 15924
subst 15923 225 226 1724 15925
mp 15904 15921 15926
subst 4475 5 17 15927 4477
mp 37 1724 15928
intro 15929
= 5026 225
imp 15931 6433
imp 137 15932
* 132 198
= 15934 226
= 132 5
imp 15935 15936
imp 8699 15937
all 15938
spec 231 17 1724
spec 15939 5 15940
spec 15933 1 15941
mp 122 15942 1724
mp 227 15943 1724
mp 37 1724 15944
intro 15945
mp 15903 15930 15946
intro 15947
dne 15948
intro 15949
gen 15950
gen 15951
gen 15952
mp 235 15902 15953
intro 15954
= 14633 0
= 132 133
= 1 3938
refl 3936
law 15959
subst 15958 3936 117 3942 15960
subst 15957 0 1 3034 15961
subst 6434 118 17 1724 15962
intro 15963
= 15206 0
= 11637 0
imp 15966 196
spec 223 64 1724
spec 15967 1 15968
+ 3384 5
= 15970 1
= 1 15348
mulS 1 5
law 15973
refl 14633
law 15975
subst 15972 14633 15206 15974 15976
subst 15971 14633 0 1724 15977
mp 15965 15969 15978
mp 196 15964 15979
intro 15980
+ 15922 14633
+ 15922 0
= 15982 15983
+ 1 15348
= 15985 2924
= 15348 0
imp 15986 15987
+ 1 15353
= 15989 13
= 15353 5
imp 15990 15991
all 15992
spec 46 14633 1724
spec 15993 0 15994
spec 15988 15922 15995
* 132 173
+ 15997 15348
= 15998 1
* 118 6
* 6004 173
= 16001 1
* 17 6
* 117 173
= 16004 1
+ 15997 0
= 1 16006
add0 15922
law 16008
refl 15983
law 16010
subst 16007 15983 15922 16009 16011
= 1 15997
refl 15922
law 16014
subst 16013 15922 16003 1724 16015
subst 16005 15922 15983 16012 16016
* 1 173
= 16001 16018
refl 16000
law 16020
subst 16019 118 17 1724 16021
subst 16002 16003 15983 16017 16022
+ 3741 117
+ 64 16024
+ 1 16025
= 1 16001
* 5955 3917
+ 5 132
* 16029 5927
= 16030 1
+ 1 64
+ 16032 16024
+ 13721 1
+ 5 11637
= 16034 16035
spec 22 64 10952
spec 16036 16024 16037
* 1 3917
* 117 3917
+ 16039 16040
* 5 5927
* 132 5927
+ 16042 16043
= 16044 1
+ 16032 16040
+ 13721 16043
= 16047 16034
= 16043 1
+ 117 3741
spec 3930 3741 3931
+ 11800 153
* 132 51
+ 16053 151
= 16054 1
+ 117 153
+ 132 151
= 16057 133
refl 16056
law 16059
subst 16058 153 3741 3756 16060
= 16054 3907
spec 53 117 1724
refl 16052
law 16064
subst 16062 11800 117 16063 16065
subst 16055 16056 16050 16061 16066
* 132 309
+ 16053 1418
= 16068 16069
spec 13788 51 13789
spec 16070 5 16071
subst 16049 16052 16050 16067 16072
subst 16049 16050 16024 16051 16073
refl 16046
law 16075
subst 16048 16040 16024 16074 16076
+ 1 16043
= 16044 16078
= 16042 1
+ 52 64
+ 11003 3384
+ 1 3384
= 16082 16083
refl 16081
law 16085
subst 16084 52 1 11064 16086
spec 11071 5 11072
subst 16080 16081 16032 16087 16088
refl 16041
law 16090
subst 16079 16039 16032 16089 16091
subst 16045 16046 16033 16077 16092
* 16029 1
+ 59 1418
= 16094 16095
spec 79 117 11082
spec 16096 3917 16097
subst 16031 16041 16033 16093 16098
subst 16031 16033 16026 16038 16099
* 5955 6
* 16029 173
= 16102 16094
refl 16101
law 16104
subst 16103 6 3917 13491 16105
spec 3930 1 3931
subst 16019 118 5955 16107 16021
subst 16002 16101 16028 16106 16108
subst 16002 16028 16026 16100 16109
subst 16027 16000 16026 16110 16021
+ 16024 16032
+ 3746 132
+ 16113 13721
= 16114 1
+ 64 117
+ 1 16116
+ 3741 16117
+ 3384 132
+ 5 16119
+ 3746 16120
= 16121 1
+ 3741 16116
+ 1 16123
+ 3746 16119
+ 5 16125
= 16126 8
+ 3746 11637
+ 3384 3747
= 16128 16129
spec 13894 64 13895
spec 16130 117 16131
refl 16124
law 16133
subst 16127 16123 16025 16132 16134
spec 13894 1 13895
spec 12909 16116 16136
subst 16122 16124 16026 16135 16137
+ 117 16032
+ 3741 16139
+ 132 13721
+ 3746 16141
= 16142 3747
= 16141 1
+ 117 64
+ 1 16145
+ 132 3384
+ 5 16147
= 16148 8
spec 3930 64 3931
refl 16146
law 16151
subst 16149 16145 16116 16150 16152
spec 5988 64 11407
subst 16144 16146 16117 16153 16154
refl 16140
law 16156
subst 16143 16139 16117 16155 16157
+ 16113 1
+ 3746 133
= 16159 16160
+ 874 5
+ 16162 1
= 16163 13890
all 16164
spec 23 3741 1724
spec 16165 117 16166
spec 16161 16032 16167
subst 16115 16140 16118 16158 16168
subst 16115 16118 16026 16138 16169
+ 16024 14633
+ 16113 15348
= 16172 16159
= 15348 1
= 15348 59
subst 16175 6 3917 13491 15976
subst 16174 16039 16032 16089 16176
refl 16171
law 16178
subst 16173 14633 16032 16177 16179
= 15998 15985
= 15997 1
= 15997 1418
subst 16183 6 3917 13491 16015
subst 16182 16040 16024 16074 16184
refl 15982
law 16186
subst 16181 15922 16024 16185 16187
subst 15999 16171 16112 16180 16188
subst 15999 16112 16026 16170 16189
subst 15999 16026 16000 16111 16190
subst 15999 16000 15983 16023 16191
mp 15984 15996 16192
mp 15956 15981 16193
mp 6433 1724 16194
intro 16195
gen 16196
mp 121 1724 16197
intro 16198
dne 16199
intro 16200
intro 16201
gen 16202
gen 16203
gen 16204
mp 232 15955 16205
intro 16206
+ 5 198
= 16208 0
= 198 0
imp 16209 16210
imp 222 16211
all 16212
= 2924 0
imp 16214 2772
ind 222
mp 16215 16216 2818
= 9 0
nz 8
law 16219
s 18
= 16221 1
+ 17 6
= 1 16223
addS 5 1
law 16225
refl 16208
law 16227
subst 16224 16208 9 16226 16228
subst 16222 16208 0 1724 16229
mp 16218 16220 16230
intro 16231
dne 16232
intro 16233
intro 16234
gen 16235
mp 16213 16217 16236
gen 16237
mp 224 16207 16238
intro 16239
spec 6760 1 6761
spec 2753 5 16241
spec 7844 1 7845
mp 113 16243 1724
mp 192 16244 1724
mp 191 16242 16245
mp 209 16246 1724
mp 8950 8951 16247
intro 16248
dne 16249
intro 16250
intro 16251
gen 16252
gen 16253
mp 220 16240 16254
intro 16255
mp 197 14948 1724
spec 1447 1 1724
+ 638 5
= 16259 1
= 1 138
refl 140
law 16262
subst 16261 140 17 1724 16263
subst 2145 17 140 16264 2147
= 16259 133
+ 51 5955
+ 117 198
+ 132 6
= 1 16269
= 16269 1
+ 132 3917
= 16272 1
+ 51 6004
= 16274 309
refl 5984
law 16276
subst 16275 118 5955 16107 16277
+ 132 309
+ 51 133
= 16279 16280
spec 11399 51 11400
spec 16281 1 16282
subst 16273 5984 16267 16278 16283
= 16269 133
refl 16268
law 16286
subst 16285 198 309 2947 16287
subst 16271 5983 16267 16284 16288
subst 16270 16268 16267 16289 16287
+ 3893 1
+ 3895 5
= 16292 1
+ 3895 1
= 16294 16280
spec 12922 117 12923
spec 16295 1 16296
subst 16293 5984 16267 16278 16297
= 16259 13
refl 742
law 16300
subst 16299 376 3893 3952 16301
subst 16260 16291 16267 16298 16302
subst 16260 16267 16268 16290 16303
subst 16266 198 5 14187 16304
subst 16260 140 17 16265 16305
mp 2744 16258 16306
intro 16307
mp 1449 1724 16308
intro 16309
gen 16310
mp 201 16257 16311
intro 16312
dne 16313
mp 2747 1724 16314
intro 16315
= 117 118
subst 16317 0 1 3034 5716
subst 7042 25 5 1724 16318
mp 37 1724 16319
intro 16320
dne 16321
mp 2747 1724 16322
intro 16323
mp 197 16316 16324
intro 16325
dne 16326
mp 2747 1724 16327
intro 16328
gen 16329
mp 112 1724 16330
intro 16331
dne 16332
intro 16333
intro 16334
gen 16335
gen 16336
mp 216 16256 16337
intro 16338
imp 191 89
= 8 173
imp 16341 89
all 16342
imp 16343 89
imp 16340 16344
all 16345
imp 211 16346
all 16347
imp 102 89
imp 16349 1550
all 16350
ind 211
mp 102 1724 2149
intro 16353
dne 16354
intro 16355
gen 16356
mp 16351 16352 16357
= 25 376
imp 16359 89
all 16360
imp 16361 89
spec 180 1 1724
spec 179 17 16363
spec 15917 1 1724
= 639 6
imp 16366 89
all 16367
imp 16368 89
imp 712 16369
spec 180 17 1724
spec 16370 1 16371
mp 126 16372 1724
subst 6757 198 5 14187 16373
mp 2747 1724 16374
intro 16375
mp 365 16365 16376
mp 357 16364 16377
subst 15335 198 5 14187 16378
mp 16362 1724 16379
intro 16380
gen 16381
mp 201 16257 16382
intro 16383
dne 16384
mp 16344 1724 16385
intro 16386
spec 102 6 1724
subst 15265 0 1 3034 16388
mp 16344 1724 16389
intro 16390
mp 197 16387 16391
intro 16392
dne 16393
intro 16394
gen 16395
intro 16396
gen 16397
mp 16348 16358 16398
mp 212 16339 16399
intro 16400
imp 16210 89
= 6 198
imp 16403 89
all 16404
imp 16405 89
imp 16402 16406
imp 203 16407
all 16408
imp 2772 89
= 0 198
imp 16411 89
all 16412
imp 16413 89
imp 16410 16414
ind 203
mp 2772 1724 1790
intro 16417
dne 16418
intro 16419
mp 16415 16416 16420
= 198 198
spec 16404 1 1724
refl 198
law 16424
mp 16422 16423 16425
intro 16426
intro 16427
intro 16428
gen 16429
mp 16409 16421 16430
mp 204 16401 16431
intro 16432
mp 191 16242 1724
spec 115 1 1724
spec 114 5 16435
subst 4475 5 1 1724 4477
mp 2155 16436 16437
mp 209 16434 16438
mp 8950 8951 16439
intro 16440
intro 16441
gen 16442
gen 16443
mp 195 16433 16444
intro 16445
nz 1
law 16447
= 16208 2926
+ 1 6
= 16450 2924
= 6 0
imp 16451 16452
+ 1 173
= 16454 13
= 173 5
imp 16455 16456
all 16457
spec 46 198 1724
spec 16458 0 16459
spec 16453 5 16460
= 16223 1
= 1 5710
refl 2926
law 16464
subst 16463 2926 5 13481 16465
subst 13460 5 2926 16466 1724
+ 17 3917
= 16468 1
+ 17 309
= 16470 13469
spec 11243 51 11244
spec 16471 1 16472
subst 16469 12410 13457 13467 16473
= 16223 25
subst 16475 198 309 2947 16228
subst 16462 12409 13457 16474 16476
subst 16462 13457 7 13496 16477
subst 16462 7 2926 16467 16478
mp 16449 16461 16479
mp 16210 16448 16480
mp 89 1724 16481
intro 16482
gen 16483
mp 184 1724 16484
intro 16485
dne 16486
intro 16487
gen 16488
mp 187 16446 16489
intro 16490
spec 15612 1 1724
+ 376 5
= 16493 198
= 1 140
refl 25
law 16496
subst 16495 25 5 1724 16497
subst 4475 5 25 16498 4477
= 16493 1
+ 51 42
s 25
s 140
= 1 16503
= 16503 1
+ 42 51
+ 5 117
+ 16507 51
= 16508 1
+ 1 5927
spec 12411 17 12413
+ 1 5954
+ 5 3928
= 16513 8
refl 16512
law 16515
subst 16514 5954 5927 5958 16516
+ 16507 1
= 16518 11241
spec 22 17 10952
spec 16519 51 16520
subst 16509 16512 16510 16517 16521
subst 16509 16510 16501 16511 16522
s 42
= 1 16508
+ 42 0
s 16526
+ 16507 0
s 16528
= 16529 198
add0 42
law 16531
refl 16527
law 16533
subst 16530 16526 42 16532 16534
addS 42 0
law 16536
subst 16509 16527 16524 16535 16537
refl 16506
law 16539
subst 16525 16506 16524 16538 16540
= 16503 198
spec 5956 1 5957
refl 16502
law 16544
subst 16542 25 42 16543 16545
subst 16505 16524 16506 16541 16546
subst 16505 16506 16501 16523 16547
subst 16504 16502 16501 16548 16545
+ 3893 5
= 16550 1
+ 51 140
= 16552 309
refl 13469
law 16554
subst 16553 25 42 16543 16555
= 16291 5984
spec 12922 17 12923
spec 16557 1 16558
subst 16551 13469 16501 16556 16559
= 16493 13
refl 174
law 16562
subst 16561 173 5927 5972 16563
subst 16500 13468 16501 16560 16564
subst 16500 16501 16502 16549 16565
subst 16494 25 5 16499 16566
mp 175 16492 16567
intro 16568
mp 15614 1724 16569
intro 16570
gen 16571
mp 112 1724 16572
intro 16573
dne 16574
intro 16575
gen 16576
gen 16577
mp 181 16491 16578
intro 16579
spec 135 1 1724
+ 118 5
= 16582 18
= 6005 118
= 6004 117
imp 16584 16585
= 8394 8
= 8393 5
imp 16587 16588
all 16589
spec 40 118 1724
spec 16590 17 16591
spec 16586 5 16592
+ 6004 17
= 16594 1
+ 1 16507
+ 138 5
= 1 16597
= 16597 1
+ 5922 5
= 16600 1
+ 5 5955
spec 32 117 11259
+ 17 6004
= 16604 25
refl 11241
law 16606
subst 16605 118 5955 16107 16607
+ 5922 1
+ 17 133
= 16609 16610
spec 10910 117 10911
spec 16611 1 16612
subst 16601 11241 16602 16608 16613
subst 16601 16602 16596 16603 16614
= 16597 13
spec 3930 5 3931
refl 164
law 16618
subst 16616 140 16507 16617 16619
subst 16599 16518 16596 16615 16620
subst 16598 164 16596 16621 16619
+ 5955 5
+ 16029 17
= 16624 1
+ 1 140
+ 5 138
= 16627 8
refl 16626
law 16629
subst 16628 140 16507 16617 16630
+ 16029 1
= 16632 5987
spec 22 117 10952
spec 16633 5 16634
subst 16625 16626 16596 16631 16635
= 16594 42
refl 16582
law 16638
subst 16637 118 5955 16107 16639
subst 16595 16623 16596 16636 16640
subst 16595 16596 164 16622 16641
subst 16595 164 18 1724 16642
mp 16583 16593 16643
mp 119 16581 16644
intro 16645
mp 137 1724 16646
intro 16647
gen 16648
mp 167 1724 16649
intro 16650
dne 16651
intro 16652
gen 16653
gen 16654
gen 16655
mp 172 16580 16656
intro 16657
= 3834 151
imp 16659 89
all 16660
imp 16661 89
= 3846 1128
imp 16663 89
all 16664
imp 16665 89
+ 3741 1418
+ 1128 16667
= 16668 151
spec 16664 16667 1724
+ 3746 64
+ 3693 16671
= 16672 1048
= 1 10798
refl 552
law 16675
subst 16674 552 132 1724 16676
subst 2104 132 552 16677 2106
* 10798 5
+ 3746 16679
+ 3693 16680
* 10798 1
= 16681 16682
= 1 6004
refl 118
law 16685
subst 16684 118 17 1724 16686
subst 2145 17 118 16687 2147
= 16681 1
+ 3741 874
+ 5046 16690
+ 64 16691
* 552 118
* 10798 6004
= 1 16694
= 16694 1
+ 5 272
* 16697 5955
+ 17 589
* 16699 16029
= 16700 1
+ 64 3741
+ 5046 874
+ 16702 16703
+ 3384 3746
+ 927 7289
+ 16705 16706
= 16707 1
+ 3741 16703
+ 64 16709
+ 3746 16706
+ 3384 16711
= 16712 11637
+ 3746 10880
+ 927 3747
= 16714 16715
spec 13894 5046 13895
spec 16716 874 16717
refl 16710
law 16719
subst 16713 16709 16691 16718 16720
+ 16705 1
= 16722 16129
spec 11747 3741 11748
spec 16723 16703 16724
subst 16708 16710 16692 16721 16725
* 5 5955
* 272 5955
+ 16727 16728
* 17 16029
* 589 16029
+ 16730 16731
= 16732 1
+ 16702 16728
+ 16705 16731
= 16735 16722
= 16731 1
+ 1273 1128
+ 2998 3693
= 16739 1
+ 5046 1128
+ 927 3693
= 16742 10880
spec 11468 117 11469
refl 16741
law 16745
subst 16743 1128 874 16744 16746
+ 1 3693
= 16739 16748
refl 16738
law 16750
subst 16749 1273 5046 11470 16751
subst 16740 16741 16703 16747 16752
* 589 8
+ 2998 1615
= 16754 16755
* 596 8
+ 3413 1694
= 16757 16758
all 16759
spec 74 272 1724
spec 16760 1 16761
spec 16756 117 16762
subst 16737 16738 16703 16753 16763
refl 16734
law 16765
subst 16736 16728 16703 16764 16766
+ 1 16731
= 16732 16768
= 16730 1
+ 59 3741
+ 69 3746
= 16772 3748
refl 16771
law 16774
subst 16773 59 64 12967 16775
spec 11020 1 11021
spec 72 117 16777
subst 16770 16771 16702 16776 16778
refl 16729
law 16780
subst 16769 16727 16702 16779 16781
subst 16733 16734 16704 16767 16782
* 16699 1
+ 70 1615
= 16784 16785
* 140 1
+ 331 59
= 16787 16788
all 16789
spec 80 5 1724
spec 16790 272 16791
spec 16786 5955 16792
subst 16701 16729 16704 16783 16793
subst 16701 16704 16692 16726 16794
* 16697 118
* 16699 6004
= 16797 16784
refl 16796
law 16799
subst 16798 118 5955 16107 16800
* 1 6004
= 16694 16802
spec 11112 5 11113
refl 16693
law 16805
subst 16803 552 16697 16804 16806
subst 16696 16796 16698 16801 16807
subst 16696 16698 16692 16795 16808
subst 16695 16693 16692 16809 16806
+ 5046 3741
+ 64 16811
+ 874 16812
+ 927 3746
+ 3384 16814
+ 7289 16815
= 16816 1
+ 874 16811
+ 64 16818
+ 7289 16814
+ 3384 16820
= 16821 11637
= 16820 1
+ 874 3741
+ 5046 16824
+ 7289 3746
+ 927 16826
= 16827 10880
+ 7289 1
+ 1 7289
= 16829 16830
spec 15 874 1724
spec 16831 3741 16832
refl 16825
law 16834
subst 16828 16824 16690 16833 16835
+ 7289 10880
+ 927 16829
= 16837 16838
+ 7316 8
+ 7316 1
+ 5 16841
= 16840 16842
all 16843
spec 34 874 1724
spec 16844 5046 16845
spec 16839 3741 16846
subst 16823 16825 16691 16836 16847
refl 16819
law 16849
subst 16822 16818 16691 16848 16850
+ 7289 11637
+ 3384 16829
= 16852 16853
spec 16844 64 16845
spec 16854 16811 16855
subst 16817 16819 16692 16851 16856
* 552 1
+ 3741 16858
+ 874 16859
+ 7289 16680
= 16861 16829
= 16680 1
+ 64 5046
+ 3741 16864
+ 3384 927
+ 3746 16866
= 16867 1
+ 3741 5046
+ 64 16869
+ 3746 927
+ 3384 16871
= 16872 11637
spec 3749 5046 3750
refl 16870
law 16875
subst 16873 16869 16811 16874 16876
spec 16130 5046 16131
subst 16868 16870 16812 16877 16878
= 16680 3747
= 16679 1
* 16697 1
* 16699 5
= 16883 1
+ 59 1273
+ 69 2998
= 16886 1
+ 64 1273
+ 3384 2998
= 16889 11637
refl 16888
law 16891
subst 16890 1273 5046 11470 16892
= 16886 11474
refl 16885
law 16895
subst 16894 59 64 12967 16896
subst 16887 16888 16864 16893 16897
spec 16786 1 16792
subst 16884 16885 16864 16898 16899
= 16679 64
refl 16858
law 16902
subst 16901 552 16697 16804 16903
subst 16881 16882 16864 16900 16904
refl 16859
law 16906
subst 16880 16858 16864 16905 16907
subst 16863 16865 16812 16879 16908
refl 16860
law 16910
subst 16862 16859 16812 16909 16911
+ 1 16680
= 16681 16913
+ 1128 16859
refl 16915
law 16916
subst 16914 1128 874 16744 16917
subst 16689 16860 16813 16912 16918
subst 16689 16813 16692 16857 16919
subst 16689 16692 16693 16810 16920
subst 16683 118 17 16688 16921
subst 16673 552 132 16678 16922
mp 16669 16670 16923
intro 16924
mp 16666 1724 16925
intro 16926
gen 16927
mp 121 1724 16928
intro 16929
dne 16930
mp 16662 1724 16931
intro 16932
gen 16933
mp 136 1724 16934
intro 16935
dne 16936
intro 16937
intro 16938
gen 16939
gen 16940
gen 16941
gen 16942
mp 163 16658 16943
intro 16944
+ 5919 1
= 16946 138
imp 16947 89
all 16948
imp 16949 89
+ 1131 1
= 16951 5919
imp 16952 89
all 16953
imp 16954 89
+ 5919 8
= 16956 138
spec 16953 8 1724
+ 1131 18
= 16959 5955
+ 10798 1
= 16959 16961
= 16959 1
+ 5 5979
+ 1 16964
+ 552 118
+ 10798 6004
= 1 16967
= 16967 1
+ 16697 5955
+ 16699 16029
= 16971 1
+ 1 5979
+ 5 16973
spec 32 5979 11259
+ 272 5955
+ 5 16976
+ 589 16029
+ 17 16978
= 16979 25
= 16978 1
+ 1 5919
+ 5 1131
= 16983 8
spec 11112 117 11113
refl 16982
law 16986
subst 16984 5919 5979 16985 16987
+ 596 8
+ 5 1648
= 16989 16990
all 16991
spec 34 272 1724
spec 16992 1 16993
spec 5946 117 16994
subst 16981 16982 16973 16988 16995
refl 16977
law 16997
subst 16980 16976 16973 16996 16998
+ 16699 1
+ 17 1569
= 17000 17001
spec 10910 272 10911
spec 17002 5955 17003
subst 16972 16977 16974 16999 17004
subst 16972 16974 16965 16975 17005
+ 16697 118
+ 16699 6004
= 17008 17000
refl 17007
law 17010
subst 17009 118 5955 16107 17011
+ 1 6004
= 16967 17013
refl 16966
law 17015
subst 17014 552 16697 16804 17016
subst 16969 17007 16970 17012 17017
subst 16969 16970 16965 17006 17018
subst 16968 16966 16965 17019 17016
+ 5979 13
+ 132 589
+ 17022 10961
= 17023 1
+ 1 16697
+ 117 17025
+ 5 16699
+ 132 17027
= 17028 1
+ 117 16697
+ 1 17030
+ 132 16699
+ 5 17032
= 17033 8
+ 132 25
= 17035 16610
spec 11399 5 11400
spec 17036 272 17037
refl 17031
law 17039
subst 17034 17030 16964 17038 17040
spec 5988 16697 11407
subst 17029 17031 16965 17041 17042
+ 272 13
+ 117 17044
+ 589 10961
+ 132 17046
= 17047 133
= 17046 1
+ 1 552
+ 5 10798
= 17051 8
refl 17050
law 17053
subst 17052 552 16697 16804 17054
spec 5946 5 16994
subst 17049 17050 17025 17055 17056
refl 17045
law 17058
subst 17048 17044 17025 17057 17059
+ 17022 1
+ 132 1569
= 17061 17062
+ 552 1
= 17064 11396
all 17065
spec 23 117 1724
spec 17066 272 17067
spec 17063 13 17068
subst 17024 17045 17026 17060 17069
subst 17024 17026 16965 17043 17070
+ 5979 8
+ 17022 18
= 17073 17061
refl 17072
law 17075
subst 17074 8 13 11201 17076
+ 1 18
= 16959 17078
refl 16956
law 17080
subst 17079 5919 5979 16985 17081
subst 16963 17072 17021 17077 17082
subst 16963 17021 16965 17071 17083
subst 16963 16965 16966 17020 17084
subst 16962 118 17 16688 17085
subst 16960 552 132 16678 17086
mp 16957 16958 17087
intro 17088
mp 16955 1724 17089
intro 17090
gen 17091
mp 121 1724 17092
intro 17093
dne 17094
mp 16950 1724 17095
intro 17096
gen 17097
mp 136 1724 17098
intro 17099
dne 17100
intro 17101
intro 17102
gen 17103
gen 17104
gen 17105
gen 17106
mp 150 16945 17107
intro 17108
= 5986 17
spec 2435 8 1724
+ 272 18
= 17112 1
= 17112 13
= 1 8393
subst 17115 6004 117 1724 8519
subst 3448 117 6004 17116 3450
+ 1 16029
+ 8393 5
= 1 17119
= 17119 1
+ 8706 5
= 17122 1
+ 5 3929
spec 32 132 11259
+ 17 552
= 17126 25
spec 5935 1 5936
refl 5987
law 17129
subst 17127 133 3929 17128 17130
+ 8706 1
+ 17 1334
= 17132 17133
spec 10910 132 10911
spec 17134 1 17135
subst 17123 5987 17124 17131 17136
subst 17123 17124 17118 17125 17137
= 17119 13
spec 5935 5 5936
refl 6005
law 17141
subst 17139 6004 16029 17140 17142
subst 17121 16632 17118 17138 17143
subst 17120 6005 17118 17144 17142
+ 132 13
+ 272 10961
= 17147 1
+ 5 8393
= 17149 8
refl 17013
law 17151
subst 17150 6004 16029 17140 17152
spec 5947 1 5948
spec 11398 5 17154
subst 17148 17013 17118 17153 17155
= 17112 1334
refl 5986
law 17158
subst 17157 8 13 11201 17159
subst 17113 17146 17118 17156 17160
subst 17113 17118 6005 17145 17161
subst 17114 6004 117 17117 17162
subst 17113 118 17 16688 17163
mp 17110 17111 17164
intro 17165
mp 2437 1724 17166
intro 17167
gen 17168
mp 121 1724 17169
intro 17170
dne 17171
mp 1319 1724 17172
intro 17173
gen 17174
mp 121 1724 17175
intro 17176
dne 17177
intro 17178
intro 17179
gen 17180
gen 17181
gen 17182
mp 131 17109 17183
intro 17184
= 2926 1
spec 111 0 1724
= 5710 1
subst 17188 5 1 1724 13481
mp 17186 17187 17189
intro 17190
intro 17191
gen 17192
gen 17193
mp 116 17185 17194
intro 17195
= 2918 198
spec 105 51 1724
= 1 6
subst 17199 198 309 2947 16425
subst 2923 309 198 17200 2920
mp 17197 17198 17201
intro 17202
gen 17203
mp 108 17196 17204
intro 17205
spec 100 1 1724
spec 3 1 1724
mp 3 17207 17208
intro 17209
gen 17210
mp 103 17206 17211
intro 17212
= 2924 1
spec 95 0 1724
mp 17214 17215 2930
intro 17216
gen 17217
mp 98 17213 17218
intro 17219
spec 90 1 1724
mp 56 17221 2841
intro 17222
gen 17223
mp 93 17220 17224
intro 17225
* 69 198
* 17 226
= 17227 17228
imp 84 17229
all 17230
* 59 0
* 5 2311
= 17232 17233
ind 84
* 69 0
= 17236 1
* 17 0
= 17238 70
= 1 1515
refl 2311
law 17241
subst 17240 2311 0 2347 17242
refl 1515
law 17244
subst 17239 0 2311 17243 17245
= 1 17238
mul0 5
law 17248
subst 17247 1515 0 17249 17245
subst 1781 1515 17233 17246 17250
mul0 59
law 17252
subst 17237 0 17233 17251 17253
mp 17234 17235 17254
* 426 6
= 17256 1
+ 82 69
* 426 5
+ 17259 426
= 17260 1
+ 83 69
+ 14109 426
= 17263 1
+ 59 5
* 17 17265
+ 69 17
* 117 17267
= 17268 331
= 1 16003
mulS 5 1
law 17271
refl 226
law 17273
subst 17270 226 17265 17272 17274
refl 17266
law 17276
subst 17269 17265 226 17275 17277
= 1 17268
+ 69 1
* 117 17280
+ 14109 331
= 17281 17282
spec 11813 59 11814
spec 17283 5 17284
subst 17279 17266 17262 17285 17277
subst 17264 17266 17228 17278 17286
= 17260 13263
refl 17258
law 17289
subst 17288 82 83 1724 17290
subst 17261 17262 17228 17287 17291
mulS 69 1
law 17293
subst 17257 17258 17228 17292 17294
intro 17295
gen 17296
mp 17231 17255 17297
gen 17298
gen 17299
mp 87 17226 17300
intro 17301
+ 117 17
* 17303 5
= 17304 1
* 1 18
* 5 17303
= 17307 1
+ 1369 64
+ 3741 3384
= 17310 1
+ 70 64
+ 153 3384
+ 153 1
= 17313 17314
spec 66 1 1724
spec 65 5 17316
refl 17312
law 17318
subst 17315 64 59 17317 17319
= 17310 16083
spec 65 17 17316
refl 17309
law 17323
subst 17321 1369 70 17322 17324
subst 17311 17312 77 17320 17325
* 5 118
+ 3741 59
= 17327 17328
spec 73 17 11056
spec 17329 5 17330
subst 17308 17309 77 17326 17331
* 17303 1
* 1 17303
= 17333 17334
spec 66 18 1724
spec 17335 1 17336
subst 17305 17306 77 17332 17337
gen 17338
gen 17339
gen 17340
mp 81 17302 17341
intro 17342
* 17 16208
+ 69 225
= 17344 17345
imp 72 17346
all 17347
* 5 2924
+ 59 1515
= 17349 17350
ind 72
* 17 2926
= 17353 1
= 69 1
+ 59 0
+ 69 0
= 17357 17280
refl 17356
law 17359
subst 17358 0 1515 17250 17360
= 1 17357
add0 59
law 17363
subst 17362 17356 59 17364 17360
subst 17355 17356 17350 17361 17365
= 17353 70
refl 17349
law 17368
subst 17367 2924 1 2930 17369
subst 17354 59 17350 17366 17370
mp 17351 17352 17371
* 117 16223
= 17373 1
* 17 9
* 117 16221
= 17376 1
+ 68 17
* 117 18
+ 17379 117
= 17380 1
+ 71 17
+ 426 153
+ 17383 117
= 17384 1
+ 70 17
+ 69 17386
+ 153 117
+ 426 17388
+ 426 1
= 17389 17390
mulS 17 1
law 17392
subst 15923 225 17386 17393 15925
refl 17387
law 17395
subst 17391 17386 225 17394 17396
+ 17383 1
+ 426 17314
= 17398 17399
+ 5041 5
+ 17401 1
+ 5041 8
= 17402 17403
all 17404
spec 23 69 1724
spec 17405 70 17406
spec 17400 17 17407
subst 17385 17387 17345 17397 17408
= 17380 5955
refl 17378
law 17411
subst 17410 68 71 1724 17412
subst 17381 17382 17345 17409 17413
mulS 17 8
law 17415
subst 17377 17378 17345 17414 17416
= 17373 331
refl 17344
law 17419
subst 17418 16208 9 16226 17420
subst 17374 17375 17345 17417 17421
intro 17422
gen 17423
mp 17348 17372 17424
gen 17425
gen 17426
mp 75 17343 17427
intro 17428
= 226 14972
imp 65 17430
all 17431
= 2311 48
ind 65
= 1515 1
subst 2380 48 0 2378 2382
subst 17435 0 48 17436 2347
mp 17433 17434 17437
= 16003 1
= 17267 1
+ 64 5
* 6 17
= 1 17442
spec 62 1 1724
spec 61 5 17444
refl 14972
law 17446
subst 17443 14972 17441 17445 17447
= 17267 42
refl 17265
law 17450
subst 17449 59 64 1724 17451
subst 17440 17441 14972 17448 17452
subst 17439 17265 14972 17453 17272
intro 17454
gen 17455
mp 17432 17438 17456
gen 17457
mp 67 17429 17458
intro 17459
* 6 198
+ 226 198
= 17461 17462
imp 61 17463
all 17464
+ 2311 0
= 15091 17466
ind 61
= 15095 1
+ 1515 0
= 1 17470
add0 2311
law 17472
refl 17466
law 17474
subst 17471 17466 2311 17473 17475
subst 1781 2311 17466 17476 17243
subst 17469 0 17466 17477 15099
mp 17467 17468 17478
* 173 6
= 17480 1
+ 13708 173
= 17482 1
+ 60 6
+ 69 5
+ 17485 173
= 17486 1
+ 60 5
s 17488
+ 17485 17
s 17490
= 17491 1
+ 17265 1
s 17493
+ 17267 5
s 17495
= 17496 1
+ 17265 198
+ 17267 6
= 17499 16450
refl 17498
law 17501
subst 17500 17265 226 17275 17502
= 1 17499
addS 17265 1
law 17505
subst 17504 17498 17494 17506 17502
subst 17497 17498 17462 17503 17507
= 17491 198
+ 17485 1
+ 17280 5
= 17510 17511
+ 522 1
+ 17390 5
= 17513 17514
all 17515
spec 29 59 1724
spec 17516 1 17517
spec 17512 5 17518
refl 17489
law 17520
subst 17509 17488 17493 17519 17521
subst 17492 17494 17462 17508 17522
addS 60 5
law 17524
subst 17487 17489 17462 17523 17525
= 17482 16454
subst 17527 58 60 1724 15219
subst 17483 17484 17462 17526 17528
mulS 6 1
law 17530
subst 17481 15217 17462 17529 17531
intro 17532
gen 17533
mp 17465 17479 17534
gen 17535
mp 63 17460 17536
intro 17537
* 51 198
= 17539 198
imp 56 17540
all 17541
* 51 0
= 17543 0
ind 56
mul0 51
law 17546
mp 17544 17545 17547
* 51 6
= 17549 1
+ 55 51
+ 238 51
= 17552 1
+ 55 0
s 17554
+ 238 0
s 17556
= 17557 1
subst 2940 55 1 1724 2942
= 17557 198
add0 55
law 17561
refl 17555
law 17563
subst 17560 17554 55 17562 17564
subst 17558 2908 198 17559 17565
addS 55 0
law 17567
subst 17553 17555 198 17566 17568
mulS 51 1
law 17570
subst 17550 17551 198 17569 17571
intro 17572
gen 17573
mp 17542 17548 17574
mp 57 17538 17575
intro 17576
= 11003 1
+ 2311 1
+ 1515 5
= 17580 1
= 17580 13
refl 17579
law 17583
subst 17582 2311 0 2347 17584
subst 17581 2 1 17208 17585
mulS 1 0
law 17587
subst 17578 17579 1 17586 17588
gen 17589
mp 54 17577 17590
intro 17591
* 0 198
= 17593 0
imp 49 17594
all 17595
* 0 0
= 17597 0
ind 49
mul0 0
law 17600
mp 17598 17599 17601
* 0 6
= 17603 1
+ 48 0
+ 2379 0
= 17606 1
add0 48
law 17608
subst 17607 48 0 1724 17609
mulS 0 1
law 17611
subst 17604 17605 0 17610 17612
intro 17613
gen 17614
mp 17596 17602 17615
mp 50 17592 17616
intro 17617
= 118 25
imp 17619 6433
= 133 8
imp 17621 15936
all 17622
spec 40 17 1724
spec 17623 5 17624
spec 17620 1 17625
= 140 1
= 16507 1
spec 14 5 2919
subst 17628 13 8 17629 1724
subst 17627 42 8 17630 16543
mp 36 17626 17631
intro 17632
gen 17633
gen 17634
gen 17635
mp 47 17618 17636
intro 17637
+ 17 198
= 17639 16208
imp 17640 37
imp 38 17641
all 17642
= 2926 2924
imp 17644 109
ind 38
subst 17188 2924 1 2930 1724
subst 2345 2926 1 17647 16466
intro 17648
mp 17645 17646 17649
= 16502 9
inj 25 8
law 17652
+ 117 6
= 17654 1
subst 17655 16208 9 16226 1724
= 1 17654
addS 17 1
law 17658
refl 17639
law 17660
subst 17657 17639 16502 17659 17661
subst 16505 17639 9 17656 17662
mp 17651 17653 17663
mp 36 1724 17664
intro 17665
intro 17666
gen 17667
mp 17643 17650 17668
gen 17669
gen 17670
mp 41 17638 17671
intro 17672
+ 117 18
= 17674 1
+ 17303 5
= 17676 1
+ 10961 1
+ 17 117
+ 17679 1
= 17680 11664
spec 10910 17 10911
spec 17681 1 17682
= 17676 13
spec 5956 5 5957
refl 19
law 17686
subst 17684 18 10961 17685 17687
subst 17677 17678 31 17683 17688
= 1 17676
+ 17303 1
= 17691 11663
spec 6007 5 6008
spec 17692 1 17693
subst 17690 19 20 17694 17687
subst 17675 19 31 17689 17695
gen 17696
gen 17697
gen 17698
mp 35 17673 17699
intro 17700
+ 17 13
+ 140 17
= 1 17703
spec 6007 1 6008
spec 10909 5 17705
refl 26
law 17707
subst 17704 26 17702 17706 17708
= 17674 118
refl 20
law 17711
subst 17710 8 13 11201 17712
subst 17675 17702 26 17709 17713
subst 17677 20 26 17714 17694
gen 17715
gen 17716
gen 17717
mp 30 17701 17718
intro 17719
+ 18 198
+ 17 16208
= 17721 17722
imp 21 17723
all 17724
+ 8 0
+ 5 2924
= 17726 17727
ind 21
+ 18 0
= 17730 1
= 18 25
= 1 2926
refl 2924
law 17734
subst 17733 2924 1 2930 17735
refl 8
law 17737
subst 17732 1 2924 17736 17738
add0 8
law 17740
subst 17731 8 17727 17739 17741
mp 17728 17729 17742
+ 17303 6
= 17744 1
s 19
s 17676
= 17747 1
s 20
s 17674
= 17750 1
+ 17 9
+ 117 16221
= 17753 118
refl 17752
law 17755
subst 17754 9 16208 16229 17756
= 1 17753
addS 17 8
law 17759
subst 17758 17752 17749 17760 17756
subst 17751 17752 17722 17757 17761
= 17747 198
refl 17746
law 17764
subst 17763 19 20 1724 17765
subst 17748 17749 17722 17762 17766
addS 18 1
law 17768
subst 17745 17746 17722 17767 17769
intro 17770
gen 17771
mp 17725 17743 17772
gen 17773
gen 17774
mp 24 17720 17775
intro 17776
= 16208 13452
imp 14 17778
all 17779
= 2924 2
ind 14
+ 0 5
= 1 17783
refl 2
law 17785
subst 17784 2 1 17208 17786
subst 17186 1 2 17787 2930
mp 17781 17782 17788
s 13
= 1 13455
spec 11 1 1724
spec 10 5 17792
subst 17791 13452 17790 17793 13502
= 16221 198
refl 9
law 17796
subst 17795 8 13 1724 17797
subst 16222 17790 13452 17794 17798
subst 16462 9 13452 17799 16226
intro 17800
gen 17801
mp 17780 17789 17802
gen 17803
mp 16 17777 17804
intro 17805
+ 6 198
s 16208
= 17807 17808
imp 10 17809
all 17810
+ 198 0
= 17812 2925
ind 10
+ 6 0
= 17815 1
subst 16403 1 2924 17736 16425
add0 198
law 17818
subst 17816 198 2925 17817 17819
mp 17813 17814 17820
+ 173 6
= 17822 1
s 7
s 13458
= 17825 1
s 9
s 16221
= 17828 198
refl 17827
law 17830
subst 17829 9 16208 16229 17831
= 17825 198
refl 17824
law 17834
subst 17833 7 9 1724 17835
subst 17826 17827 17808 17832 17836
addS 6 1
law 17838
subst 17823 17824 17808 17837 17839
intro 17840
gen 17841
mp 17811 17821 17842
gen 17843
mp 12 17806 17844
intro 17845
+ 0 198
= 17847 198
imp 3 17848
all 17849
+ 0 0
= 17851 0
ind 3
add0 0
law 17854
mp 17852 17853 17855
+ 0 6
= 17857 1
s 2
s 17783
= 17860 198
refl 17859
law 17862
subst 17861 2 1 1724 17863
addS 0 1
law 17865
subst 17858 17859 198 17864 17866
intro 17867
gen 17868
mp 17850 17856 17869
mp 4 17846 17870"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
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
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1))))))))))) :=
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
