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
= 3 0
imp 11 7
v n4
+ 13 3
= 14 1
imp 15 7
all 16
imp 17 7
imp 18 11
= 5 0
imp 20 11
v n1
* 1 22
s 23
= 4 24
imp 25 7
all 26
imp 27 7
* 3 24
+ 29 1
= 5 30
imp 31 7
all 32
imp 33 7
imp 34 7
imp 28 35
imp 36 7
s 5
+ 38 3
v n6
= 39 40
imp 41 7
all 42
imp 43 7
s 22
+ 45 3
v n3
* 38 47
s 48
= 46 49
imp 50 7
all 51
imp 52 7
* 3 49
+ 54 22
= 13 55
imp 56 7
all 57
imp 58 7
imp 59 7
imp 53 60
imp 61 7
v n9
* 22 63
s 64
+ 65 3
s 38
* 67 47
s 68
= 66 69
imp 70 7
all 71
imp 72 7
* 3 69
+ 74 64
= 13 75
imp 76 7
all 77
imp 78 7
imp 79 7
imp 73 80
imp 81 7
imp 62 82
imp 44 83
all 84
all 85
s 47
+ 87 3
s 13
* 89 22
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 47
= 5 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 86 105
imp 106 7
imp 107 7
imp 37 108
imp 109 7
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
* 3 5
= 117 47
imp 118 7
imp 116 119
imp 120 7
imp 121 7
all 122
imp 123 7
= 4 13
imp 125 7
all 126
imp 127 7
imp 20 7
* 13 3
= 130 5
imp 131 7
all 132
imp 133 7
imp 134 7
imp 129 135
imp 128 136
imp 137 7
imp 124 138
imp 139 7
imp 140 7
imp 21 141
imp 142 7
imp 143 7
imp 19 144
imp 145 7
imp 146 7
all 147
imp 148 7
* 47 3
= 150 22
imp 151 7
all 152
imp 153 7
imp 149 154
all 155
imp 156 7
imp 12 157
imp 10 158
all 159
all 160"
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
imp 173 108
all 216
all 217
s 51
+ 219 1
* 51 5
s 221
= 220 222
imp 223 89
all 224
imp 225 89
* 1 222
+ 227 51
= 17 228
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
= 169 0
imp 236 89
all 237
imp 238 89
* 168 112
s 240
= 7 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 5
= 127 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
v n5
* 5 255
s 256
+ 257 1
s 168
* 259 112
s 260
= 258 261
imp 262 89
all 263
imp 264 89
* 1 261
+ 266 256
= 127 267
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
imp 254 274
imp 239 275
all 276
all 277
imp 235 89
imp 278 279
imp 280 89
imp 281 89
imp 235 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
s 127
+ 292 1
= 293 112
imp 294 89
all 295
imp 296 89
+ 51 1
= 298 17
imp 299 89
all 300
imp 301 89
s 146
+ 303 1
= 304 148
imp 305 89
all 306
imp 307 89
imp 108 308
imp 302 309
imp 297 310
all 311
all 312
all 313
all 314
= 7 17
imp 316 89
all 317
imp 318 89
imp 200 319
all 320
all 321
= 298 6
imp 323 89
all 324
imp 325 89
all 326
= 298 5
imp 328 89
all 329
imp 330 89
= 298 69
imp 332 89
all 333
imp 334 89
imp 331 335
imp 302 336
all 337
all 338
* 112 1
= 340 17
imp 341 89
all 342
imp 343 89
= 340 69
imp 345 89
all 346
imp 347 89
imp 344 348
all 349
all 350
all 351
= 25 69
imp 353 89
all 354
imp 355 89
imp 331 356
all 357
all 358
= 8 112
imp 360 89
all 361
imp 362 89
= 59 17
imp 364 89
all 365
imp 366 89
imp 363 367
imp 331 368
all 369
imp 121 89
imp 370 371
imp 372 89
imp 373 89
imp 331 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
s 112
= 7 382
imp 383 89
all 384
imp 385 89
* 382 1
+ 387 5
= 388 17
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 395 89
all 396
imp 397 89
all 398
all 399
* 241 1
+ 401 5
= 402 127
imp 403 89
all 404
imp 405 89
imp 406 89
imp 245 407
imp 408 89
imp 409 254
all 410
all 411
all 412
all 413
imp 254 89
all 415
imp 416 89
all 417
all 418
all 419
imp 331 197
all 421
* 5 5
* 5 423
s 424
= 58 425
imp 426 89
all 427
imp 428 89
imp 331 429
all 430
* 112 17
* 432 59
* 148 70
= 433 434
all 435
all 436
all 437
all 438
= 298 127
imp 440 89
all 441
imp 442 89
= 8 127
imp 444 89
all 445
imp 446 89
= 59 255
imp 448 89
all 449
imp 450 89
imp 447 451
imp 331 452
all 453
= 25 112
imp 455 89
all 456
imp 457 89
* 168 255
s 459
* 460 5
* 382 255
s 462
* 463 1
s 464
= 461 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 319 472
imp 458 473
imp 454 474
imp 443 475
all 476
all 477
all 478
all 479
s 70
* 5 481
+ 482 1
* 17 483
s 484
s 69
* 486 481
= 485 487
all 488
all 489
all 490
= 59 112
imp 492 89
all 493
imp 494 89
imp 204 495
imp 331 496
all 497
= 7 112
imp 499 89
all 500
imp 501 89
* 6 127
s 503
* 504 1
* 382 127
s 506
* 507 17
s 508
= 505 509
imp 510 89
all 511
imp 512 89
imp 502 513
all 514
imp 515 89
all 516
imp 517 89
imp 498 518
imp 302 519
all 520
all 521
s 387
+ 432 5
* 523 524
+ 17 525
* 1 524
+ 527 17
* 528 382
+ 529 5
= 526 530
all 531
all 532
all 533
all 534
= 169 507
imp 536 89
all 537
imp 538 89
* 1 507
+ 540 17
= 255 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
* 507 1
= 549 5
imp 550 89
all 551
imp 552 89
+ 255 5
= 554 541
imp 555 89
all 556
imp 557 89
imp 558 89
imp 539 559
imp 560 89
imp 553 561
imp 548 562
all 563
all 564
all 565
all 566
all 567
= 298 112
imp 569 89
all 570
imp 571 89
= 59 127
imp 573 89
all 574
imp 575 89
imp 363 576
imp 331 577
all 578
= 5 541
imp 580 89
all 581
imp 582 89
imp 583 89
imp 539 584
imp 585 89
= 169 255
imp 587 89
all 588
imp 589 89
v n6
* 168 591
s 592
= 7 593
imp 594 89
all 595
imp 596 89
v n7
* 1 593
+ 599 5
= 598 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 597 605
imp 606 89
= 112 600
imp 608 89
all 609
imp 610 89
imp 611 89
imp 597 612
imp 613 89
imp 607 614
imp 590 615
all 616
all 617
imp 618 89
imp 586 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 363 624
imp 579 625
imp 572 626
all 627
all 628
all 629
all 630
imp 254 447
all 632
all 633
all 634
all 635
s 255
= 293 637
imp 638 89
all 639
imp 640 89
* 292 5
+ 642 112
= 643 255
* 292 1
+ 645 17
= 646 255
imp 647 204
imp 644 648
imp 641 649
all 650
all 651
all 652
all 653
all 654
all 655
= 169 382
imp 657 89
all 658
imp 659 89
+ 387 17
= 661 127
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
= 388 127
imp 669 89
all 670
imp 671 89
imp 672 89
imp 386 673
imp 674 89
imp 675 104
imp 668 676
all 677
all 678
all 679
all 680
imp 254 409
all 682
all 683
all 684
all 685
= 7 507
imp 687 89
all 688
imp 689 89
+ 540 5
= 255 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
imp 698 104
imp 548 699
all 700
all 701
all 702
all 703
all 704
= 128 5
imp 706 89
all 707
imp 708 89
* 168 127
s 710
= 7 711
imp 712 89
all 713
imp 714 89
* 1 711
+ 716 5
= 112 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 715 722
imp 723 89
imp 607 724
imp 590 725
all 726
all 727
imp 728 89
all 729
imp 730 89
imp 709 731
imp 370 732
imp 331 733
all 734
all 735
all 736
all 737
+ 382 1
s 642
= 739 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 112
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 169 591
imp 754 89
all 755
imp 756 89
* 168 598
s 758
= 7 759
imp 760 89
all 761
imp 762 89
v n8
* 1 759
+ 765 5
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 763 771
imp 772 89
imp 773 254
imp 757 774
all 775
all 776
imp 777 89
imp 753 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
all 786
all 787
all 788
all 789
* 168 764
s 791
= 7 792
imp 793 89
all 794
imp 795 89
v n9
* 1 792
+ 798 5
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
imp 806 607
imp 590 807
all 808
all 809
= 169 112
imp 811 89
all 812
imp 813 89
= 255 717
imp 815 89
all 816
imp 817 89
imp 818 89
imp 715 819
imp 820 89
imp 821 607
imp 814 822
imp 810 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
* 5 598
s 832
+ 833 1
= 834 261
imp 835 89
all 836
imp 837 89
+ 266 832
= 127 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 838 844
imp 845 89
imp 254 846
imp 757 847
all 848
all 849
imp 753 89
imp 850 851
imp 852 89
imp 853 89
imp 235 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 591
= 169 863
imp 864 89
all 865
imp 866 89
imp 867 847
all 868
all 869
* 112 255
s 871
+ 872 1
s 292
* 874 5
s 875
= 873 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 871
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 889 89
imp 870 890
imp 891 89
imp 892 89
imp 235 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 862 901
all 902
all 903
all 904
= 128 51
imp 906 89
all 907
imp 908 89
= 5 0
imp 909 910
= 17 0
imp 912 910
= 169 598
imp 914 89
all 915
imp 916 89
* 5 797
s 918
+ 919 1
= 920 261
imp 921 89
all 922
imp 923 89
+ 266 918
= 127 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 254 932
imp 917 933
all 934
all 935
* 637 5
s 937
= 739 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 112
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 89
imp 936 952
imp 953 89
imp 954 89
imp 235 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
= 64 112
imp 964 89
imp 963 965
imp 966 89
imp 967 89
all 968
imp 969 89
= 220 127
imp 971 89
all 972
imp 973 89
imp 912 89
* 127 1
= 976 5
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 974 982
imp 983 89
imp 970 984
imp 985 89
imp 986 89
imp 913 987
imp 988 89
imp 989 89
imp 911 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
all 998
all 999
imp 992 983
all 1001
all 1002
all 1003
all 1004
+ 255 1
= 1006 51
imp 1007 89
all 1008
imp 1009 89
imp 1010 910
v n10
* 5 1012
s 1013
+ 1014 1
= 1015 261
imp 1016 89
all 1017
imp 1018 89
+ 266 1013
= 127 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 254 1027
imp 917 1028
all 1029
all 1030
imp 1031 952
imp 1032 89
imp 1033 89
imp 235 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 965
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
= 220 255
imp 1048 89
all 1049
imp 1050 89
* 255 1
= 1052 5
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 975 1057
imp 1051 1058
imp 1059 89
imp 1047 1060
imp 1061 89
imp 1062 89
imp 913 1063
imp 1064 89
imp 1065 89
imp 1011 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
hyp
spec 999 5 1075
spec 1074 1 1076
imp 1010 912
= 112 0
imp 1079 912
= 169 764
imp 1081 89
all 1082
imp 1083 89
imp 1084 1028
all 1085
all 1086
* 863 5
s 1088
= 739 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 112
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1102 89
imp 1087 1103
imp 1104 89
imp 1105 89
imp 235 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
= 64 127
imp 1115 89
imp 1114 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1079 89
imp 1122 1057
imp 1051 1123
imp 1124 89
imp 1121 1125
imp 1126 89
imp 1127 89
imp 1080 1128
imp 1129 89
imp 1130 89
imp 1078 1131
imp 1132 89
imp 1133 1124
+ 591 1
= 1135 51
imp 1136 89
all 1137
imp 1138 89
imp 1139 910
= 127 0
imp 1141 910
v n11
* 5 1143
s 1144
+ 1145 1
= 1146 261
imp 1147 89
all 1148
imp 1149 89
+ 266 1144
= 127 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
imp 254 1158
imp 917 1159
all 1160
all 1161
imp 1162 952
imp 1163 89
imp 1164 89
imp 235 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
= 64 255
imp 1174 89
imp 1173 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 220 591
imp 1181 89
all 1182
imp 1183 89
imp 1141 89
* 591 1
= 1186 5
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1184 1192
imp 1193 89
imp 1180 1194
imp 1195 89
imp 1196 89
imp 1142 1197
imp 1198 89
imp 1199 89
imp 1140 1200
imp 1201 89
imp 1202 1193
all 1203
+ 598 1
= 1205 51
imp 1206 89
all 1207
imp 1208 89
imp 1209 910
v n12
* 5 1211
s 1212
+ 1213 1
= 1214 261
imp 1215 89
all 1216
imp 1217 89
+ 266 1212
= 127 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 254 1226
imp 917 1227
all 1228
all 1229
imp 1230 952
imp 1231 89
imp 1232 89
imp 235 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 965
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
= 220 598
imp 1247 89
all 1248
imp 1249 89
* 598 1
= 1251 5
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 975 1256
imp 1250 1257
imp 1258 89
imp 1246 1259
imp 1260 89
imp 1261 89
imp 913 1262
imp 1263 89
imp 1264 89
imp 1210 1265
imp 1266 89
imp 1267 1258
all 1268
all 1269
spec 1004 112 1075
spec 1270 17 1271
spec 1204 5 1272
spec 1134 1 1273
mp 992 1274 1075
mp 974 1275 1075
mp 975 1276 1075
imp 1010 191
imp 1079 191
imp 757 1028
all 1280
all 1281
imp 1282 851
imp 1283 89
imp 1284 89
imp 235 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
* 1 17
= 1294 127
imp 1295 89
imp 1293 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
= 1052 17
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1122 1306
imp 1051 1307
imp 1308 89
imp 1301 1309
imp 1310 89
imp 1311 89
imp 1279 1312
imp 1313 89
imp 1314 89
imp 1278 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1139 191
imp 1141 191
imp 757 1159
all 1323
all 1324
imp 1325 851
imp 1326 89
imp 1327 89
imp 235 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 1294 255
imp 1337 89
imp 1336 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
= 1186 17
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1185 1348
imp 1184 1349
imp 1350 89
imp 1343 1351
imp 1352 89
imp 1353 89
imp 1322 1354
imp 1355 89
imp 1356 89
imp 1321 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 1056
spec 1363 1 1075
spec 1318 5 1075
mp 992 1365 1075
intro 1366
mp 1320 1364 1367
mp 980 1277 1368
mp 89 1075 1369
intro 1370
gen 1371
mp 994 1075 1372
intro 1373
dne 1374
mp 89 1075 1375
intro 1376
gen 1377
mp 997 1077 1378
intro 1379
dne 1380
intro 1381
intro 1382
intro 1383
gen 1384
gen 1385
intro 1386
mp 974 1075 1075
mp 975 1388 1075
intro 1389
mp 983 1075 1075
intro 1391
intro 1392
mp 985 1075 1393
intro 1394
dne 1395
mp 983 1390 1396
intro 1397
mp 970 1075 1075
intro 1399
intro 1400
mp 985 1075 1401
intro 1402
dne 1403
mp 970 1398 1404
intro 1405
mp 986 1075 1075
intro 1407
intro 1408
mp 988 1075 1409
intro 1410
dne 1411
mp 986 1406 1412
intro 1413
mp 913 1075 1075
intro 1415
intro 1416
mp 988 1075 1417
intro 1418
dne 1419
mp 913 1414 1420
intro 1421
mp 989 1075 1075
intro 1423
intro 1424
mp 991 1075 1425
intro 1426
dne 1427
mp 989 1422 1428
intro 1429
mp 911 1075 1075
intro 1431
intro 1432
mp 991 1075 1433
intro 1434
dne 1435
mp 911 1430 1436
intro 1437
mp 992 1438 1075
intro 1439
intro 1440
intro 1441
gen 1442
gen 1443
gen 1444
gen 1445
mp 1005 1387 1446
intro 1447
imp 319 1074
all 1449
all 1450
= 7 6
imp 1452 89
all 1453
imp 1454 89
= 7 168
imp 1456 89
all 1457
imp 1458 89
imp 1459 1074
imp 1173 965
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 975 1191
imp 1184 1466
imp 1467 89
imp 1465 1468
imp 1469 89
imp 1470 89
imp 913 1471
imp 1472 89
imp 1473 89
imp 1140 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 319 1482
all 1483
spec 1484 193 1075
spec 1460 1 1485
spec 92 193 1075
mp 1455 1486 1487
gen 1488
intro 1489
all 1460
imp 1450 1491
all 1492
= 7 0
imp 1494 89
all 1495
imp 1496 89
imp 1497 998
all 1498
ind 1450
spec 181 1 1075
imp 97 186
imp 239 1502
= 739 17
imp 1504 89
all 1505
imp 1506 89
= 739 5
imp 1508 89
all 1509
imp 1510 89
imp 108 1511
imp 1507 1512
all 1513
spec 125 193 1075
spec 1514 0 1515
spec 1503 1 1516
mp 1497 1517 1075
spec 97 1 1075
mp 97 1518 1519
mp 180 1501 1520
intro 1521
dne 1522
intro 1523
gen 1524
mp 1499 1500 1525
= 113 51
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
= 340 5
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
= 0 0
imp 909 1537
imp 910 1537
imp 239 933
all 1540
all 1541
= 739 222
imp 1543 89
all 1544
imp 1545 89
+ 227 112
= 17 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 1554 89
imp 1542 1555
imp 1556 89
imp 1557 89
imp 235 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 64 17
imp 1567 89
imp 1566 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 910 89
imp 1574 981
imp 974 1575
imp 1576 89
imp 1573 1577
imp 1578 89
imp 1579 89
imp 1539 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
spec 1072 0 1075
imp 1530 1537
imp 191 1537
* 5 764
s 1592
+ 1593 1
= 1594 261
imp 1595 89
all 1596
imp 1597 89
+ 266 1592
= 127 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1598 1604
imp 1605 89
imp 254 1606
imp 239 1607
all 1608
all 1609
imp 1610 1555
imp 1611 89
imp 1612 89
imp 235 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
= 64 5
imp 1622 89
imp 1621 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
= 220 112
imp 1629 89
all 1630
imp 1631 89
imp 192 1536
imp 1632 1633
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 89
imp 1591 1638
imp 1639 89
imp 1640 89
imp 1590 1641
imp 1642 89
spec 1586 1 1075
refl 0
law 1645
intro 1646
mp 1590 1075 1647
mp 1591 1075 1647
imp 239 847
all 1650
all 1651
imp 1652 279
imp 1653 89
imp 1654 89
imp 235 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 56 89
imp 1663 1664
imp 1665 89
spec 1626 51 1075
spec 290 17 1075
mp 1663 1075 1668
spec 56 1 1075
mp 56 1669 1670
intro 1671
mp 1666 1667 1672
intro 1673
mp 1628 1075 1674
intro 1075
intro 1676
mp 1634 1675 1677
intro 1678
mp 1637 1649 1679
intro 1680
mp 1640 1648 1681
intro 1682
mp 1643 1644 1683
intro 1684
mp 1588 1589 1685
intro 1686
mp 1074 1075 1687
intro 1688
imp 1079 910
imp 1173 1116
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1122 1191
imp 1184 1696
imp 1697 89
imp 1695 1698
imp 1699 89
imp 1700 89
imp 1690 1701
imp 1702 89
imp 1703 89
imp 1140 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1267 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 502 1718
spec 1719 1 1075
+ 222 1
= 1721 17
imp 1722 89
all 1723
imp 1724 89
= 7 222
imp 1726 89
all 1727
imp 1728 89
* 51 17
s 1730
= 169 1731
imp 1732 89
all 1733
imp 1734 89
+ 1731 1
= 1736 5
imp 1737 89
all 1738
imp 1739 89
imp 1740 186
imp 1735 1741
s 55
spec 1514 1743 1515
spec 1742 5 1744
= 193 1743
= 6 1
imp 1747 186
spec 110 193 1075
spec 1748 1743 1749
= 1 222
= 222 1
+ 1 51
spec 15 1 1075
spec 14 51 1754
+ 5 51
= 1 1756
= 1756 1
+ 1 0
s 1759
+ 5 0
s 1761
= 1762 193
add0 1
law 1764
refl 1760
law 1766
subst 1763 1759 1 1765 1767
addS 1 0
law 1769
subst 1758 1760 193 1768 1770
refl 1753
law 1772
subst 1757 1753 193 1771 1773
= 222 193
refl 1743
law 1776
subst 1775 55 1 1670 1777
subst 1752 193 1753 1774 1778
subst 1752 1753 298 1755 1779
subst 1751 1743 298 1780 1777
subst 1747 1753 298 1755 1774
subst 1747 298 1743 1781 1782
mp 1746 1750 1783
mp 1729 1745 1784
* 127 5
+ 1786 1
= 1787 17
imp 1788 89
all 1789
imp 1790 89
= 1721 1786
imp 1792 89
all 1793
imp 1794 89
* 255 17
= 1736 1796
imp 1797 89
all 1798
imp 1799 89
+ 1796 1
= 1801 5
imp 1802 89
all 1803
imp 1804 89
imp 1805 1740
imp 1800 1806
* 51 112
s 1808
+ 1809 1
= 1810 17
imp 1811 89
all 1812
imp 1813 89
= 1810 5
imp 1815 89
all 1816
imp 1817 89
imp 108 1818
imp 1814 1819
all 1820
spec 125 1743 1075
spec 1821 340 1822
spec 1807 5 1823
* 255 5
= 1736 1825
imp 1826 89
all 1827
imp 1828 89
imp 108 1829
imp 302 1830
imp 1051 1831
* 591 5
= 1736 1833
imp 1834 89
all 1835
imp 1836 89
imp 108 1837
imp 302 1838
imp 1184 1839
all 1840
= 1736 148
imp 1842 89
all 1843
imp 1844 89
imp 108 1845
imp 302 1846
imp 1632 1847
all 1848
all 1849
spec 314 51 1075
spec 1850 112 1851
spec 1841 1 1852
spec 1832 1 1853
imp 909 89
= 1006 5
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
= 7 255
imp 1861 89
all 1862
imp 1863 89
imp 1860 1864
spec 321 112 1075
spec 1865 51 1866
mp 1855 1867 1075
mp 974 1854 1868
= 0 1
imp 1870 89
imp 1871 331
imp 97 1872
spec 210 0 1075
spec 1873 1 1874
mp 97 1875 1519
= 17 1
= 976 0
= 1 5
refl 1
law 1880
subst 1879 1 0 1075 1881
mul0 112
law 1883
subst 1878 0 1 1882 1884
= 1 1786
refl 340
law 1887
subst 1886 340 5 1075 1888
subst 1877 340 0 1885 1889
mp 910 1075 1890
intro 1891
subst 191 0 1 1075 1646
mp 191 1892 1893
intro 1894
mp 1871 1876 1895
mp 331 1869 1896
spec 92 1 1075
mp 92 1897 1898
mp 1795 1824 1899
= 1786 1
imp 1901 1805
spec 110 340 1075
spec 1902 5 1903
mp 1532 1904 1075
mp 1791 1900 1905
mp 1725 1785 1906
mp 319 1720 1907
imp 1241 1175
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1185 1256
imp 1250 1914
imp 1915 89
imp 1913 1916
imp 1917 89
imp 1918 89
imp 1142 1919
imp 1920 89
imp 1921 89
imp 1210 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
+ 764 1
= 1931 51
imp 1932 89
all 1933
imp 1934 89
imp 1935 910
= 255 0
imp 1937 910
v n13
* 5 1939
s 1940
+ 1941 1
= 1942 261
imp 1943 89
all 1944
imp 1945 89
+ 266 1940
= 127 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 254 1954
imp 917 1955
all 1956
all 1957
imp 1958 952
imp 1959 89
imp 1960 89
imp 235 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
= 64 591
imp 1970 89
imp 1969 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
= 220 764
imp 1977 89
all 1978
imp 1979 89
imp 1937 89
* 764 1
= 1982 5
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1980 1988
imp 1989 89
imp 1976 1990
imp 1991 89
imp 1992 89
imp 1938 1993
imp 1994 89
imp 1995 89
imp 1936 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
+ 797 1
= 2005 51
imp 2006 89
all 2007
imp 2008 89
imp 2009 910
= 591 0
imp 2011 910
v n14
* 5 2013
s 2014
+ 2015 1
= 2016 261
imp 2017 89
all 2018
imp 2019 89
+ 266 2014
= 127 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 254 2028
imp 917 2029
all 2030
all 2031
imp 2032 952
imp 2033 89
imp 2034 89
imp 235 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
= 64 598
imp 2044 89
imp 2043 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
= 220 797
imp 2051 89
all 2052
imp 2053 89
imp 2011 89
* 797 1
= 2056 5
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2054 2062
imp 2063 89
imp 2050 2064
imp 2065 89
imp 2066 89
imp 2012 2067
imp 2068 89
imp 2069 89
imp 2010 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
= 382 0
imp 1935 2079
imp 1937 2079
s 797
= 169 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 1955
all 2087
all 2088
s 598
s 2090
* 2091 5
s 2092
= 739 2093
imp 2094 89
all 2095
imp 2096 89
* 1 2093
+ 2098 112
= 17 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
imp 2106 89
imp 2089 2107
imp 2108 89
imp 2109 89
imp 235 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 1971
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 1990
imp 2124 89
imp 2125 89
imp 2081 2126
imp 2127 89
imp 2128 89
imp 2080 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
spec 2076 168 1075
= 168 0
imp 1209 2136
imp 1141 2136
s 764
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 1227
all 2144
all 2145
s 863
* 2147 5
s 2148
= 739 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 112
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
imp 2162 89
imp 2146 2163
imp 2164 89
imp 2165 89
imp 235 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1338
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 1251 17
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 1185 2184
imp 1250 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2138 2190
imp 2191 89
imp 2192 89
imp 2137 2193
imp 2194 89
spec 2132 5 1075
mp 1209 1075 1075
intro 2197
dne 2198
intro 2199
mp 2137 1075 2200
mp 1141 1075 1075
intro 2202
dne 2203
intro 2204
mp 2138 1075 2205
= 169 2090
imp 2207 89
all 2208
imp 2209 89
imp 2210 1159
all 2211
all 2212
* 112 797
s 2214
+ 2215 1
s 637
* 2217 5
s 2218
= 2216 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 2214
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2213 2233
imp 2234 89
imp 2235 89
imp 235 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
* 1 591
* 2245 5
= 2246 127
imp 2247 89
imp 2244 2248
imp 2249 89
spec 2177 2245 1075
imp 1084 1227
all 2252
all 2253
imp 2254 1103
imp 2255 89
imp 2256 89
imp 235 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
* 112 1012
s 2266
+ 2267 1
= 2268 2149
imp 2269 89
all 2270
imp 2271 89
+ 2154 2266
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 2146 2281
imp 2282 89
imp 2283 89
imp 235 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2265 2292
imp 757 1955
all 2294
all 2295
imp 2296 851
imp 2297 89
imp 2298 89
imp 235 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 867 1955
all 2308
all 2309
* 112 1143
s 2311
+ 2312 1
= 2313 876
imp 2314 89
all 2315
imp 2316 89
+ 881 2311
= 17 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 2325 89
imp 2310 2326
imp 2327 89
imp 2328 89
imp 235 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2307 2337
all 2338
spec 904 591 1075
spec 2339 17 2340
spec 2293 1 2341
mp 1173 2342 1075
mp 2244 1075 2343
* 832 17
= 2345 1
* 591 64
* 5 17
* 598 2348
= 2349 1
* 591 112
= 2349 1251
refl 2347
law 2353
subst 2352 64 112 1075 2354
subst 2350 2351 127 1075 2355
* 5 591
* 1 2357
= 1 2349
* 1 1833
* 598 17
* 5 2361
= 2362 59
* 1 598
= 1251 2364
spec 66 591 1075
spec 2365 5 2366
refl 2360
law 2368
subst 2363 1833 2357 2367 2369
* 832 1
* 5 1251
= 2371 2372
spec 86 1 1075
spec 85 591 2374
spec 2373 5 2375
* 1186 5
* 598 5
* 2378 17
= 2379 1294
spec 2365 1 2366
refl 2377
law 2382
subst 2380 1186 2245 2381 2383
= 1 2379
* 2378 1
* 598 59
= 2386 2387
* 764 5
* 2389 1
* 764 59
= 2390 2391
all 2392
spec 86 591 1075
spec 2393 1 2394
spec 2388 5 2395
subst 2385 2377 2347 2396 2383
subst 2350 2377 2246 2384 2397
subst 2350 2246 2360 2376 2398
subst 2350 2360 2358 2370 2399
subst 2359 2347 2358 2400 2354
subst 2346 2360 2358 2370 2376
subst 2346 2358 2347 2401 2402
subst 2346 2347 127 2356 2403
mp 2247 2344 2404
intro 2405
mp 2250 2251 2406
intro 2407
mp 2179 1075 2408
mp 1250 1075 1075
= 255 1
= 1251 0
= 1 127
refl 112
law 2414
subst 2413 112 0 1075 2415
mul0 591
law 2417
subst 2412 0 112 2416 2418
* 598 127
= 1 2420
refl 2351
law 2422
subst 2421 2351 127 1075 2423
subst 2411 2351 0 2419 2424
mp 1141 1075 2425
intro 2426
mp 1122 2410 2427
intro 2428
intro 2429
mp 2186 2409 2430
intro 2431
mp 2189 2206 2432
intro 2433
mp 2192 2201 2434
intro 2435
mp 2195 2196 2436
intro 2437
mp 2134 2135 2438
intro 2439
intro 2440
mp 964 1075 1075
intro 2442
intro 2443
mp 1461 1075 2444
intro 2445
dne 2446
mp 964 2441 2447
intro 2448
mp 1173 1075 1075
intro 2450
intro 2451
mp 1461 1075 2452
intro 2453
dne 2454
mp 1173 2449 2455
intro 2456
mp 1462 2457 1075
mp 2078 1075 2458
intro 2459
gen 2460
mp 1464 1075 2461
intro 2462
dne 2463
intro 2464
mp 1467 1075 1075
intro 2466
intro 2467
mp 1469 1075 2468
intro 2469
dne 2470
mp 1467 2465 2471
intro 2472
mp 1465 1075 1075
intro 2474
intro 2475
mp 1469 1075 2476
intro 2477
dne 2478
mp 1465 2473 2479
intro 2480
mp 1470 1075 1075
intro 2482
intro 2483
mp 1472 1075 2484
intro 2485
dne 2486
mp 1470 2481 2487
intro 2488
mp 1472 1075 1417
intro 2490
dne 2491
mp 913 2489 2492
intro 2493
mp 1473 1075 1075
intro 2495
intro 2496
mp 1475 1075 2497
intro 2498
dne 2499
mp 1473 2494 2500
intro 2501
mp 1140 1075 1075
intro 2503
intro 2504
mp 1475 1075 2505
intro 2506
dne 2507
mp 1140 2502 2508
intro 2509
mp 1476 2510 1075
mp 2004 1075 2511
intro 2512
gen 2513
mp 1478 1075 2514
intro 2515
dne 2516
mp 1930 1075 2517
intro 2518
gen 2519
mp 1481 1908 2520
intro 2521
dne 2522
mp 1712 1075 2523
intro 2524
gen 2525
mp 1534 1075 2526
intro 2527
dne 2528
mp 1074 1075 2529
intro 2530
mp 1536 1689 2531
intro 2532
dne 2533
mp 1074 1075 2534
intro 2535
mp 191 1075 1075
intro 2537
dne 2538
intro 2539
intro 2540
mp 1634 1675 2541
intro 2542
mp 1637 1649 2543
intro 2544
mp 1640 1648 2545
intro 2546
mp 1643 1644 2547
intro 2548
mp 1588 1589 2549
intro 2550
mp 1074 1075 2551
intro 2552
mp 192 2536 2553
intro 2554
dne 2555
mp 1074 1075 2556
intro 2557
= 220 51
imp 2559 89
all 2560
imp 2561 89
spec 181 51 1075
= 220 5
imp 2564 89
all 2565
imp 2566 89
imp 709 2567
imp 974 2568
= 220 17
imp 2570 89
all 2571
imp 2572 89
imp 108 2567
imp 2573 2574
all 2575
spec 125 219 1075
spec 2576 17 2577
spec 2569 51 2578
mp 1632 2579 1075
mp 1530 2580 1075
mp 2562 2563 2581
intro 2582
dne 2583
intro 2584
intro 2585
mp 1634 1675 2586
intro 2587
mp 1637 1649 2588
intro 2589
mp 1640 1648 2590
intro 2591
mp 1643 1644 2592
intro 2593
mp 1588 1589 2594
intro 2595
mp 1074 1075 2596
intro 2597
mp 1531 2558 2598
intro 2599
dne 2600
intro 2601
= 7 127
imp 2603 89
all 2604
imp 2605 89
imp 2606 1718
spec 2607 1 1075
imp 121 186
imp 814 2609
spec 1514 5 1515
spec 2610 17 2611
mp 319 2612 1075
= 739 6
imp 2614 89
all 2615
imp 2616 89
imp 2617 121
spec 217 5 1075
spec 2618 17 2619
mp 660 2620 1075
mp 458 2613 2621
mp 502 2608 2622
intro 2623
gen 2624
mp 1484 2602 2625
intro 2626
gen 2627
intro 2628
gen 2629
mp 1493 1526 2630
mp 1451 1490 2631
gen 2632
mp 1000 1448 2633
intro 2634
imp 2210 1607
all 2636
all 2637
* 127 591
s 2639
+ 2640 1
= 2641 2219
imp 2642 89
all 2643
imp 2644 89
+ 2224 2639
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 89
imp 2638 2654
imp 2655 89
imp 2656 89
imp 235 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2143 933
all 2666
all 2667
* 255 598
s 2669
+ 2670 1
= 2671 2149
imp 2672 89
all 2673
imp 2674 89
+ 2154 2669
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2675 2681
imp 2682 89
imp 2683 89
imp 2668 2684
imp 2685 89
imp 2686 89
imp 235 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 7 460
imp 2696 89
all 2697
imp 2698 89
* 1 460
+ 2700 5
= 591 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 254
imp 2143 2709
all 2710
all 2711
imp 2712 89
imp 2683 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 607 254
imp 2086 2721
all 2722
all 2723
imp 2724 89
imp 2106 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
* 17 127
= 797 766
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 763 2739
imp 2740 89
imp 2741 254
imp 757 2742
all 2743
all 2744
imp 2745 89
imp 753 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
all 2754
all 2755
spec 789 5 1075
spec 2756 1 2757
spec 787 382 2758
spec 2733 2734 2759
imp 2086 1028
all 2761
all 2762
* 591 764
s 2764
+ 2765 1
= 2766 2093
imp 2767 89
all 2768
imp 2769 89
+ 2098 2764
= 17 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 2778 89
imp 2763 2779
imp 2780 89
imp 2781 89
imp 235 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
s 1012
= 169 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 1159
all 2796
all 2797
* 598 797
s 2799
+ 2800 1
s 2139
* 2802 5
s 2803
= 2801 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 2799
= 17 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
imp 2817 89
imp 2798 2818
imp 2819 89
imp 2820 89
imp 235 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
= 112 228
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 226 2834
imp 2835 89
= 255 247
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 245 2841
imp 2842 89
= 255 1020
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 1019 2848
imp 2849 89
imp 2843 2850
imp 2086 2851
all 2852
all 2853
= 112 2771
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2770 2859
imp 2860 89
imp 2861 89
imp 2854 2862
imp 2863 89
imp 2864 89
imp 2836 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
spec 2827 5 1075
spec 2868 1 1075
= 220 1809
imp 2873 89
all 2874
imp 2875 89
* 1 1809
+ 2877 51
= 127 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
= 298 863
imp 2886 89
all 2887
imp 2888 89
= 298 2090
imp 2890 89
all 2891
imp 2892 89
* 51 127
s 2894
= 7 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 5
= 255 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
= 7 1731
imp 2909 89
all 2910
imp 2911 89
* 1 1731
+ 2913 5
= 112 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2908 2921
imp 2893 2922
spec 2711 0 1075
spec 2923 51 2924
spec 326 255 1075
mp 2889 2925 2926
mp 2885 2927 1075
mp 235 1075 2928
= 5 598
imp 2930 89
* 259 255
s 2932
= 920 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 918
= 591 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
+ 259 1
= 2947 2139
imp 2948 89
all 2949
imp 2950 89
s 382
+ 2952 1
= 2953 2082
imp 2954 89
all 2955
imp 2956 89
* 2952 591
s 2958
= 7 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 5
= 598 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
* 2952 127
s 2973
= 7 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 5
= 255 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2972 2987
imp 2957 2988
* 1 764
imp 773 2708
imp 2795 2991
all 2992
spec 2993 6 1075
spec 2989 2990 2994
= 2953 6
imp 2996 89
all 2997
imp 2998 89
imp 1511 2999
spec 175 6 1075
spec 3000 598 3001
mp 1084 3002 1075
mp 2951 2995 3003
= 739 797
imp 3005 89
all 3006
imp 3007 89
* 382 591
s 3009
= 7 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 5
= 598 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
= 1015 2959
imp 3024 89
all 3025
imp 3026 89
+ 2964 1013
= 598 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3027 3033
imp 3034 89
imp 3023 3035
imp 3008 3036
= 169 1012
imp 3038 89
all 3039
imp 3040 89
* 259 598
s 3042
= 1146 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 1144
= 764 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
imp 773 3056
imp 3041 3057
all 3058
spec 3059 5 1075
spec 3037 1 3060
mp 1084 3061 1075
all 2993
s 1143
= 169 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 807
all 3069
all 3070
= 739 2082
imp 3072 89
all 3073
imp 3074 89
imp 698 3023
imp 3075 3076
imp 3071 3077
s 1211
= 169 3079
imp 3080 89
all 3081
imp 3082 89
* 168 797
s 3084
= 7 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 5
= 1012 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3098 773
imp 3083 3099
all 3100
all 3101
imp 2708 773
imp 2795 3103
imp 3102 3104
all 3105
* 168 1012
s 3107
= 7 3108
imp 3109 89
all 3110
imp 3111 89
* 1 3108
+ 3113 5
= 1143 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3112 3119
imp 3120 89
imp 3121 806
imp 590 3122
all 3123
all 3124
imp 607 806
imp 814 3126
imp 3125 3127
all 3128
all 3129
* 168 1143
s 3131
= 7 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 5
= 1211 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
= 1012 600
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 597 3150
imp 3151 89
imp 3145 3152
imp 590 3153
all 3154
all 3155
= 764 717
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 715 3161
imp 3162 89
imp 3163 3098
imp 814 3164
imp 3156 3165
all 3166
all 3167
all 3168
* 168 1211
s 3170
= 7 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 5
= 1939 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 607
imp 590 3185
all 3186
all 3187
imp 821 3121
imp 814 3189
imp 3188 3190
all 3191
all 3192
all 3193
all 3194
= 2013 799
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 796 3200
imp 3201 89
imp 3202 607
imp 590 3203
all 3204
all 3205
= 1211 600
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 597 3211
imp 3212 89
imp 821 3213
imp 814 3214
imp 3206 3215
all 3216
all 3217
all 3218
all 3219
all 3220
spec 830 255 1075
spec 3221 127 3222
spec 3195 112 3223
spec 3169 17 3224
spec 3130 2090 3225
spec 3106 5 3226
spec 3078 1 3227
mp 3063 3228 1075
mp 2143 3229 1075
mp 254 3230 1075
mp 2708 3062 3231
mp 2946 3004 3232
intro 3233
= 25 764
imp 3235 89
all 3236
imp 3237 89
imp 1877 89
imp 3239 1511
imp 121 3240
spec 210 5 1075
spec 3241 598 3242
spec 2618 598 2619
mp 2143 3244 1075
mp 3238 3243 3245
mp 2931 3246 1075
mp 1084 3234 3247
mp 932 1075 3248
intro 3249
* 17 1012
s 3251
+ 3252 1
s 6
* 3254 127
s 3255
= 3253 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 3251
= 255 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
= 1 17
refl 5
law 3271
subst 3270 5 598 1075 3272
s 2082
* 3274 127
s 3275
= 1015 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 1013
= 255 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
* 2139 112
s 3290
= 7 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 5
= 127 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
+ 2090 1
= 3305 3291
imp 3306 89
all 3307
imp 3308 89
+ 3296 598
= 127 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3309 3315
imp 3316 89
+ 2139 1
* 2082 127
s 3319
= 3318 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 764
= 255 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
= 7 3320
imp 3334 89
all 3335
imp 3336 89
+ 3325 5
= 255 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3337 3343
imp 3344 89
= 598 1
imp 3345 3346
imp 3333 3347
* 2791 255
s 3349
= 169 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 17
= 591 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
= 7 3350
imp 3364 89
all 3365
imp 3366 89
+ 3355 5
= 591 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 104
imp 3363 3376
all 3377
= 169 3010
imp 3379 89
all 3380
imp 3381 89
+ 3015 17
= 598 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3382 3388
imp 3389 89
imp 3023 104
imp 3390 3391
all 3392
all 3393
= 764 541
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 539 3399
imp 3400 89
= 764 691
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 690 3406
imp 3407 89
imp 3408 104
imp 3401 3409
all 3410
all 3411
all 3412
spec 704 112 1075
spec 3413 17 3414
spec 3394 598 3415
spec 3378 591 3416
spec 3348 1 3417
* 2139 255
s 3419
= 3305 3420
imp 3421 89
all 3422
imp 3423 89
* 1 3420
+ 3425 598
= 591 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3424 3431
imp 3432 89
= 3318 2139
imp 3434 89
all 3435
imp 3436 89
+ 2082 1
= 3438 2082
imp 3439 89
all 3440
imp 3441 89
* 2082 591
s 3443
= 7 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 5
= 598 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 3345
imp 3442 3458
spec 2993 598 1075
spec 3459 591 3460
spec 92 2090 1075
mp 3437 3461 3462
mp 3433 3463 1075
mp 3317 3418 3464
= 169 504
imp 3466 89
all 3467
imp 3468 89
* 1 504
+ 3470 17
= 255 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3469 3476
imp 3477 89
subst 3478 5 598 1075 1075
mp 3304 3465 3479
subst 3289 591 1 3480 1075
subst 3269 598 5 3273 3481
mp 932 1075 3482
intro 3483
mp 2931 3250 3484
intro 3485
dne 3486
intro 3487
intro 3488
gen 3489
gen 3490
mp 2668 1075 3491
mp 2683 3492 1075
intro 3493
mp 2686 2929 3494
intro 3495
mp 2689 2872 3496
intro 3497
mp 2870 2871 3498
intro 3499
intro 3500
mp 2712 1075 1075
intro 3502
intro 3503
mp 2714 1075 3504
intro 3505
dne 3506
mp 2712 3501 3507
intro 3508
mp 2683 1075 1075
intro 3510
intro 3511
mp 2714 1075 3512
intro 3513
dne 3514
mp 2683 3509 3515
intro 3516
mp 2715 3517 1075
mp 2829 1075 3518
intro 3519
gen 3520
mp 2717 1075 3521
intro 3522
dne 3523
mp 2790 1075 3524
intro 3525
gen 3526
mp 2720 2760 3527
intro 3528
dne 3529
intro 3530
mp 753 1075 1075
intro 3532
intro 3533
mp 852 1075 3534
intro 3535
dne 3536
mp 753 3531 3537
intro 3538
mp 850 1075 1075
intro 3540
intro 3541
mp 852 1075 3542
intro 3543
dne 3544
mp 850 3539 3545
intro 3546
mp 853 1075 1075
intro 3548
intro 3549
mp 855 1075 3550
intro 3551
dne 3552
mp 853 3547 3553
intro 3554
mp 235 1075 1075
intro 3556
intro 3557
mp 855 1075 3558
intro 3559
dne 3560
mp 235 3555 3561
intro 3562
mp 856 3563 1075
mp 2695 1075 3564
intro 3565
gen 3566
mp 858 1075 3567
intro 3568
dne 3569
mp 2665 1075 3570
intro 3571
gen 3572
mp 861 1075 3573
intro 3574
dne 3575
intro 3576
gen 3577
gen 3578
gen 3579
mp 905 2635 3580
intro 3581
* 382 598
s 3583
= 7 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 5
= 764 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
imp 3597 89
all 3598
imp 806 89
all 3600
imp 3601 89
= 1012 247
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 245 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
all 3612
spec 419 591 1075
spec 3613 255 3614
spec 3602 5 3615
= 169 3584
imp 3617 89
all 3618
imp 3619 89
+ 3589 17
= 764 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3620 3626
imp 3627 89
* 292 764
s 3629
= 7 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 5
= 797 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
= 169 463
imp 3644 89
all 3645
imp 3646 89
* 1 463
+ 3648 17
= 591 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
= 7 463
imp 3657 89
all 3658
imp 3659 89
+ 3648 5
= 591 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
* 292 591
s 3669
= 169 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 17
= 598 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
= 7 3670
imp 3684 89
all 3685
imp 3686 89
+ 3675 5
= 598 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 3695 104
imp 3683 3696
* 637 598
s 3698
= 169 3699
imp 3700 89
all 3701
imp 3702 89
* 1 3699
+ 3704 17
= 764 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3703 3710
imp 3711 89
= 7 3699
imp 3713 89
all 3714
imp 3715 89
+ 3704 5
= 764 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3716 3722
imp 3723 89
imp 3724 104
imp 3712 3725
all 3726
* 382 764
s 3728
= 169 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 17
= 797 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
= 7 3729
imp 3743 89
all 3744
imp 3745 89
+ 3734 5
= 797 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 3754 104
imp 3742 3755
all 3756
all 3757
= 1012 541
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 539 3763
imp 3764 89
= 1012 691
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 690 3770
imp 3771 89
imp 3772 104
imp 3765 3773
all 3774
all 3775
all 3776
spec 704 255 1075
spec 3777 127 3778
spec 3758 17 3779
spec 3727 1 3780
spec 3697 5 3781
= 739 127
imp 3783 89
all 3784
imp 3785 89
= 293 255
imp 3787 89
all 3788
imp 3789 89
imp 3643 3695
imp 3790 3791
imp 757 3099
all 3793
spec 3794 17 1075
spec 3792 1 3795
mp 3786 3796 1075
mp 3597 3797 1075
mp 3668 3782 3798
mp 3656 3799 1075
subst 3643 1 5 3800 1075
mp 3628 1075 3801
intro 3802
gen 3803
mp 3599 3616 3804
intro 3805
dne 3806
intro 3807
intro 3808
intro 3809
gen 3810
gen 3811
gen 3812
gen 3813
gen 3814
gen 3815
gen 3816
mp 831 3582 3817
intro 3818
imp 447 367
imp 331 3820
all 3821
+ 255 17
+ 3823 1
= 3824 5
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3822 3829
imp 3830 89
imp 3831 89
imp 331 3832
imp 3833 89
imp 3834 89
all 3835
+ 591 112
+ 3837 1
= 3838 5
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 370 3843
imp 3844 89
imp 3845 89
imp 331 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
spec 380 113 1075
spec 3851 5 3852
= 293 938
imp 3854 89
all 3855
imp 3856 89
+ 943 127
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 806 254
imp 917 3866
all 3867
all 3868
imp 3869 89
imp 3865 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 773 724
imp 757 3879
all 3880
all 3881
imp 3882 89
all 3883
= 8 255
imp 3885 89
all 3886
imp 3887 89
imp 3888 367
imp 331 3889
all 3890
= 1135 5
imp 3892 89
all 3893
imp 3894 89
imp 806 724
imp 917 3896
all 3897
all 3898
imp 3899 89
all 3900
imp 3901 89
imp 3895 3902
imp 3891 3903
imp 331 3904
= 1205 5
imp 3906 89
all 3907
imp 3908 89
imp 3098 724
imp 590 3910
all 3911
all 3912
imp 3913 89
all 3914
imp 3915 89
imp 3909 3916
imp 370 3917
imp 331 3918
all 3919
= 1931 5
imp 3921 89
all 3922
imp 3923 89
= 1143 600
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 597 3929
imp 3930 89
imp 3931 724
imp 590 3932
all 3933
all 3934
imp 3935 89
all 3936
imp 3937 89
imp 3924 3938
imp 370 3939
imp 331 3940
all 3941
all 3942
spec 737 127 1075
spec 3943 112 3944
spec 3920 17 3945
spec 3905 1 3946
mp 331 3947 1075
mp 3822 3948 1075
= 1006 3823
imp 3950 89
all 3951
imp 3952 89
= 1135 3837
imp 3954 89
all 3955
imp 3956 89
imp 3842 3895
imp 3957 3958
= 1205 17
imp 3960 89
all 3961
imp 3962 89
imp 108 3909
imp 3963 3964
all 3965
+ 127 5
spec 125 127 1075
spec 3966 3967 3968
spec 3959 1 3969
= 3967 3967
spec 3951 5 1075
refl 3967
law 3973
mp 3971 3972 3974
intro 3975
mp 3953 3970 3976
mp 3828 3977 1075
mp 1859 3949 3978
+ 637 1
= 3980 1089
imp 3981 89
all 3982
imp 3983 89
+ 1094 255
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
imp 3098 254
imp 1084 3993
all 3994
all 3995
imp 3996 89
imp 3992 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
* 637 112
s 4006
= 293 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 127
= 5 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
= 127 2701
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 2699 4025
imp 4026 89
= 112 2701
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 2699 4032
imp 4033 89
imp 4027 4034
imp 917 4035
all 4036
all 4037
imp 4038 89
imp 4020 4039
imp 4040 89
imp 4041 89
all 4042
imp 3888 495
imp 331 4044
all 4045
= 8 591
imp 4047 89
all 4048
imp 4049 89
imp 4050 576
imp 331 4051
all 4052
* 863 127
s 4054
= 169 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 17
= 5 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
= 255 600
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 597 4073
imp 4074 89
imp 4075 614
imp 1084 4076
all 4077
all 4078
imp 4079 89
imp 4068 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 363 4085
imp 4053 4086
imp 572 4087
imp 363 451
imp 331 4089
all 4090
= 5 3649
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 3647 4096
imp 4097 89
= 591 766
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 763 4103
imp 4104 89
= 112 766
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 763 4110
imp 4111 89
imp 4105 4112
imp 590 4113
all 4114
all 4115
imp 4116 89
imp 4098 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 447 4122
imp 4091 4123
imp 443 4124
all 4125
spec 630 1 1075
spec 629 5 4127
spec 4126 112 4128
spec 4088 17 4129
mp 302 4130 1075
mp 4046 4131 1075
= 3838 17
imp 4133 89
all 4134
imp 4135 89
= 113 3837
imp 4137 89
all 4138
imp 4139 89
+ 598 127
= 128 4141
imp 4142 89
all 4143
imp 4144 89
+ 4141 1
= 4146 5
imp 4147 89
all 4148
imp 4149 89
imp 4150 709
imp 4145 4151
= 1006 17
imp 4153 89
all 4154
imp 4155 89
imp 108 1859
imp 4156 4157
all 4158
spec 125 17 1075
spec 4159 3823 4160
spec 4152 5 4161
+ 17 255
= 4163 3823
spec 4138 255 1075
+ 1 112
= 113 4166
spec 15 17 1075
spec 4167 255 4168
mp 4164 4165 4169
intro 4170
mp 4140 4162 4171
mp 4136 4172 1075
mp 117 4132 4173
+ 863 1
* 2090 5
s 4176
= 4175 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 591
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
= 169 797
imp 4191 89
all 4192
imp 4193 89
imp 3121 254
imp 4194 4195
all 4196
all 4197
imp 4198 89
imp 4190 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
spec 4205 1 1075
imp 806 4034
imp 917 4209
all 4210
all 4211
imp 4212 89
imp 4020 4213
imp 4214 89
spec 4000 17 1075
mp 4020 1075 1075
= 739 764
imp 4218 89
all 4219
imp 4220 89
= 255 3016
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 3014 4226
imp 4227 89
= 127 3016
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 3014 4233
imp 4234 89
imp 4228 4235
imp 4221 4236
= 255 766
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 763 4242
imp 4243 89
imp 4105 4244
imp 4194 4245
all 4246
spec 4247 5 1075
spec 4237 1 4248
mp 917 4249 1075
* 382 797
s 4251
= 7 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 5
= 1012 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
imp 4265 4228
imp 4221 4266
imp 3121 4105
imp 4194 4268
all 4269
spec 4270 5 1075
spec 4267 1 4271
mp 917 4272 1075
mp 806 4273 1075
mp 4027 4250 4274
intro 4275
intro 4276
gen 4277
gen 4278
mp 4212 4217 4279
intro 4280
mp 4215 4216 4281
intro 4282
mp 4002 4208 4283
intro 4284
intro 4285
mp 4038 1075 1075
intro 4287
intro 4288
mp 4040 1075 4289
intro 4290
dne 4291
mp 4038 4286 4292
intro 4293
intro 4217
intro 4295
mp 4040 1075 4296
intro 4297
dne 4298
mp 4020 4294 4299
intro 4300
mp 4041 4301 1075
mp 4207 1075 4302
intro 4303
gen 4304
mp 4043 4174 4305
intro 4306
dne 4307
mp 4005 1075 4308
intro 4309
gen 4310
mp 3884 3979 4311
intro 4312
dne 4313
intro 4314
mp 3828 1075 1075
intro 4316
intro 4317
mp 3830 1075 4318
intro 4319
dne 4320
mp 3828 4315 4321
intro 4322
mp 3822 1075 1075
intro 4324
intro 4325
mp 3830 1075 4326
intro 4327
dne 4328
mp 3822 4323 4329
intro 4330
mp 3831 1075 1075
intro 4332
intro 4333
mp 3833 1075 4334
intro 4335
dne 4336
mp 3831 4331 4337
intro 4338
mp 331 1075 1075
intro 4340
intro 4341
mp 3833 1075 4342
intro 4343
dne 4344
mp 331 4339 4345
intro 4346
mp 3834 4347 1075
mp 3878 1075 4348
intro 4349
gen 4350
mp 3836 3853 4351
intro 4352
dne 4353
gen 4354
gen 4355
gen 4356
gen 4357
mp 790 3819 4358
intro 4359
= 169 127
imp 4361 89
all 4362
imp 4363 89
imp 773 4034
imp 4364 4365
all 4366
all 4367
imp 4368 89
all 4369
imp 4370 89
imp 363 4371
all 4372
= 25 17
imp 4374 89
all 4375
imp 4376 89
spec 4372 5 1075
spec 92 5 1075
mp 4377 4378 4379
intro 4380
= 169 292
imp 4382 89
all 4383
imp 4384 89
imp 4385 4365
all 4386
all 4387
imp 4388 89
all 4389
imp 4390 89
imp 502 4391
imp 4372 4392
all 4393
= 2 17
imp 4395 89
all 4396
imp 4397 89
imp 239 725
all 4399
all 4400
imp 4401 89
all 4402
imp 4403 89
imp 4398 4404
ind 4372
= 0 247
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 245 4411
imp 4412 89
imp 2708 4413
imp 239 4414
all 4415
all 4416
spec 4402 0 1075
= 169 17
imp 4419 89
all 4420
imp 4421 89
spec 181 5 1075
= 739 0
imp 4424 89
all 4425
imp 4426 89
imp 97 1511
imp 4427 4428
= 293 17
imp 4430 89
all 4431
imp 4432 89
= 293 5
imp 4434 89
all 4435
imp 4436 89
imp 108 4437
imp 4433 4438
all 4439
spec 125 6 1075
spec 4440 0 4441
spec 4429 5 4442
mp 239 4443 1075
spec 97 5 1075
mp 4398 4444 4445
mp 4422 4423 4446
intro 4447
dne 4448
intro 4449
intro 4450
gen 4451
gen 4452
mp 4417 4418 4453
intro 4454
intro 4455
mp 4405 4406 4456
mp 363 1075 1075
= 169 637
imp 4459 89
all 4460
imp 4461 89
imp 806 614
imp 4462 4463
all 4464
all 4465
imp 4466 89
all 4467
imp 4468 89
imp 3023 89
all 4470
imp 773 89
all 4472
imp 4473 89
= 797 247
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 245 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
all 4484
spec 419 255 1075
spec 4485 127 4486
spec 4474 5 4487
imp 3098 4112
imp 867 4489
all 4490
all 4491
imp 4492 89
all 4493
imp 4494 89
* 292 255
s 4496
= 169 4497
imp 4498 89
all 4499
imp 4500 89
* 1 4497
+ 4502 17
= 5 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4501 4508
imp 4509 89
imp 4244 4112
imp 757 4511
all 4512
all 4513
imp 4514 89
imp 4510 4515
imp 4516 89
imp 4517 89
all 4518
= 298 255
imp 4520 89
all 4521
imp 4522 89
= 59 591
imp 4524 89
all 4525
imp 4526 89
imp 3888 4527
imp 331 4528
all 4529
* 637 591
s 4531
= 169 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 17
= 5 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
= 591 799
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 796 4550
imp 4551 89
= 112 799
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 796 4557
imp 4558 89
imp 4552 4559
imp 917 4560
all 4561
all 4562
imp 4563 89
imp 4545 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 3888 4569
imp 4530 4570
imp 4523 4571
= 298 591
imp 4573 89
all 4574
imp 4575 89
= 59 598
imp 4577 89
all 4578
imp 4579 89
imp 363 4580
imp 331 4581
all 4582
= 5 3621
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 3620 4588
imp 4589 89
= 598 3091
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 3089 4595
imp 4596 89
= 112 3091
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 3089 4602
imp 4603 89
imp 4597 4604
imp 590 4605
all 4606
all 4607
imp 4608 89
imp 4590 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4050 4614
imp 4583 4615
imp 4576 4616
all 4617
= 764 600
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 597 4623
imp 4624 89
imp 4625 614
imp 590 4626
all 4627
all 4628
imp 4629 89
imp 586 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 363 4635
imp 579 4636
imp 572 4637
all 4638
all 4639
spec 630 5 1075
spec 4640 112 4641
spec 4618 17 4642
spec 4572 1 4643
mp 443 4644 1075
= 8 598
imp 4646 89
all 4647
imp 4648 89
imp 4649 4527
imp 331 4650
spec 4651 1 1075
mp 331 4652 1075
= 128 591
imp 4654 89
all 4655
imp 4656 89
= 25 255
imp 4658 89
all 4659
imp 4660 89
imp 1859 108
imp 4661 4662
spec 125 1 1075
spec 124 112 4664
spec 4663 255 4665
mp 447 4666 1075
mp 4657 4667 1075
mp 4050 4653 4668
intro 4669
intro 4670
gen 4671
mp 454 4645 4672
= 1205 127
imp 4674 89
all 4675
imp 4676 89
imp 3924 108
imp 3238 4678
spec 124 591 4664
spec 4679 112 4680
* 292 598
s 4682
= 7 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 5
= 764 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
= 8 764
imp 4697 89
all 4698
imp 4699 89
imp 4696 4700
= 8 797
imp 4702 89
all 4703
imp 4704 89
imp 806 4705
all 4706
= 8 1012
imp 4708 89
all 4709
imp 4710 89
imp 3609 4711
all 4712
all 4713
spec 635 591 1075
spec 4714 255 4715
spec 4707 17 4716
spec 4701 1 4717
mp 3023 4718 1075
mp 4649 4681 4719
mp 4677 4720 1075
mp 447 4673 4721
imp 3121 4559
imp 2210 4723
all 4724
all 4725
imp 4726 89
all 4727
imp 4728 89
spec 4727 1 1075
= 5 255
imp 4731 89
= 739 598
imp 4733 89
all 4734
imp 4735 89
= 591 3747
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 3746 4741
imp 4742 89
= 127 3747
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 3746 4748
imp 4749 89
imp 4743 4750
imp 4736 4751
= 255 3091
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 3089 4757
imp 4758 89
imp 4597 4759
imp 1084 4760
all 4761
spec 4762 5 1075
spec 4752 1 4763
mp 757 4764 1075
* 382 1012
s 4766
= 7 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 5
= 1143 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
imp 4780 4743
imp 4736 4781
imp 3145 4597
imp 1084 4783
all 4784
spec 4785 5 1075
spec 4782 1 4786
mp 757 4787 1075
mp 3098 4788 1075
mp 4244 4765 4789
intro 4790
= 25 591
imp 4792 89
all 4793
imp 4794 89
spec 3241 255 3242
spec 2618 255 2619
mp 867 4797 1075
mp 4795 4796 4798
mp 4732 4799 1075
mp 757 4791 4800
mp 4112 1075 4801
intro 4802
* 6 764
s 4804
= 169 4805
imp 4806 89
all 4807
imp 4808 89
* 1 4805
+ 4810 17
= 127 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
subst 3270 5 255 1075 3272
* 863 797
s 4820
= 7 4821
imp 4822 89
all 4823
imp 4824 89
* 1 4821
+ 4826 5
= 1012 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4825 4832
imp 4833 89
* 2090 764
s 4835
= 7 4836
imp 4837 89
all 4838
imp 4839 89
* 1 4836
+ 4841 5
= 127 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4840 4847
imp 4848 89
= 293 4821
imp 4850 89
all 4851
imp 4852 89
+ 4826 127
= 1012 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
* 2090 1012
s 4862
= 3980 4863
imp 4864 89
all 4865
imp 4866 89
* 1 4863
+ 4868 255
= 1143 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4867 4874
imp 4875 89
= 7 4863
imp 4877 89
all 4878
imp 4879 89
+ 4868 5
= 1143 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4880 4886
imp 4887 89
= 127 1
imp 4888 4889
imp 4876 4890
* 2139 1143
s 4892
= 169 4893
imp 4894 89
all 4895
imp 4896 89
* 1 4893
+ 4898 17
= 1211 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4897 4904
imp 4905 89
= 7 4893
imp 4907 89
all 4908
imp 4909 89
+ 4898 5
= 1211 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 4918 104
imp 4906 4919
all 4920
* 382 1211
s 4922
= 169 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 17
= 1939 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
= 7 4923
imp 4937 89
all 4938
imp 4939 89
+ 4928 5
= 1939 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 4948 104
imp 4936 4949
all 4950
all 4951
= 2013 541
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 539 4957
imp 4958 89
= 2013 691
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 690 4964
imp 4965 89
imp 4966 104
imp 4959 4967
all 4968
all 4969
all 4970
spec 704 797 1075
spec 4971 764 4972
spec 4952 255 4973
spec 4921 112 4974
spec 4891 1 4975
mp 4861 4976 1075
mp 4834 4977 1075
subst 4849 112 1 4978 1075
intro 4979
* 6 1012
s 4981
= 169 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 17
= 1143 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
= 1 591
refl 255
law 4997
subst 4996 255 5 4819 4998
subst 4995 5 255 4999 1075
mp 4834 4980 5000
subst 4818 255 5 4819 5001
mp 4112 1075 5002
intro 5003
mp 4732 4803 5004
intro 5005
dne 5006
intro 5007
intro 5008
gen 5009
gen 5010
mp 4492 4730 5011
intro 5012
intro 5013
mp 4514 1075 1075
intro 5015
intro 5016
mp 4516 1075 5017
intro 5018
dne 5019
mp 4514 5014 5020
intro 5021
mp 4510 1075 1075
intro 5023
intro 5024
mp 4516 1075 5025
intro 5026
dne 5027
mp 4510 5022 5028
intro 5029
mp 4517 5030 1075
mp 4729 1075 5031
intro 5032
gen 5033
mp 4519 4722 5034
intro 5035
dne 5036
mp 4495 1075 5037
intro 5038
gen 5039
mp 4471 4488 5040
intro 5041
dne 5042
mp 4469 1075 5043
intro 5044
gen 5045
mp 4370 4458 5046
intro 5047
dne 5048
intro 5049
= 25 168
imp 5051 89
all 5052
imp 5053 89
imp 186 108
imp 5054 5055
spec 124 193 4664
spec 5056 17 5057
spec 102 1 1075
mp 102 5058 5059
mp 502 5060 1075
mp 363 5050 5061
intro 5062
intro 5063
gen 5064
mp 4394 4457 5065
mp 4373 4381 5066
intro 5067
intro 5068
intro 5069
gen 5070
gen 5071
gen 5072
gen 5073
mp 738 4360 5074
intro 5075
+ 549 5
= 5077 255
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 690 5082
imp 5083 89
+ 549 17
= 5085 255
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 539 5090
imp 5091 89
= 739 4497
imp 5093 89
all 5094
imp 5095 89
* 4497 1
+ 5097 112
= 5098 591
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
= 7 4497
imp 5106 89
all 5107
imp 5108 89
+ 5097 5
= 5110 591
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
imp 5117 1877
imp 5105 5118
* 4532 1
+ 5120 17
= 5121 598
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 4536 5126
imp 5127 89
= 7 4532
imp 5129 89
all 5130
imp 5131 89
+ 5120 5
= 5133 598
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
imp 5140 104
imp 5128 5141
all 5142
= 661 764
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 660 5148
imp 5149 89
= 388 764
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 386 5155
imp 5156 89
imp 5157 104
imp 5150 5158
all 5159
all 5160
spec 680 127 1075
spec 5161 240 5162
spec 5143 5 5163
spec 5119 1 5164
+ 4502 5
= 591 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5109 5171
imp 5172 89
imp 5173 5117
* 593 1
+ 5175 5
= 5176 598
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 597 5181
imp 5182 89
imp 607 5183
all 5184
= 764 247
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 245 5190
imp 5191 89
= 402 764
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 245 5197
imp 5198 89
imp 5192 5199
all 5200
all 5201
spec 685 127 1075
spec 5202 112 5203
spec 5185 17 5204
spec 5174 5 5205
mp 548 5206 1075
mp 5092 5165 5207
spec 5174 1 5205
mp 698 5209 1075
mp 5084 5208 5210
intro 5211
intro 5212
gen 5213
gen 5214
gen 5215
gen 5216
gen 5217
mp 705 5076 5218
intro 5219
mp 245 1075 1075
intro 5221
intro 5222
mp 253 1075 5223
intro 5224
dne 5225
mp 245 1075 5226
mp 251 1075 1075
intro 5228
intro 5229
mp 253 1075 5230
intro 5231
dne 5232
spec 5087 1 1075
* 507 5
+ 5235 17
= 5236 1
= 1 255
refl 127
law 5239
subst 5238 127 247 1075 5240
= 5236 42
= 549 540
spec 66 241 1075
spec 5243 1 5244
refl 402
law 5246
subst 5242 401 246 5245 5247
subst 5237 247 127 5241 5248
mp 403 5234 5249
intro 5250
mp 5089 1075 5251
intro 5252
gen 5253
mp 250 5233 5254
intro 5255
dne 5256
mp 406 5227 5257
intro 5258
intro 5259
gen 5260
gen 5261
gen 5262
gen 5263
mp 686 5220 5264
intro 5265
imp 647 89
all 5267
= 112 17
+ 642 17
= 643 5270
+ 1 127
= 5272 4166
= 127 112
imp 5273 5274
+ 1 255
= 5276 13
= 255 5
imp 5277 5278
all 5279
spec 46 112 1075
spec 5280 17 5281
spec 5275 642 5282
* 637 17
+ 5284 127
= 5285 1
= 591 1
* 637 1
+ 5288 112
+ 5284 112
= 5289 5290
imp 363 1877
imp 121 5292
spec 214 5 1075
spec 5293 1 5294
= 739 637
imp 5296 89
all 5297
imp 5298 89
= 293 863
imp 5300 89
all 5301
imp 5302 89
+ 937 112
= 5304 591
+ 5288 127
= 5306 591
imp 5307 204
imp 5305 5308
imp 5303 5309
= 3980 2090
imp 5311 89
all 5312
imp 5313 89
+ 1088 127
= 5315 598
* 863 1
+ 5317 255
= 5318 598
imp 5319 204
imp 5316 5320
imp 5314 5321
all 5322
= 4175 2139
imp 5324 89
all 5325
imp 5326 89
+ 4176 255
= 5328 764
* 2090 1
+ 5330 17
= 5331 764
imp 5332 204
imp 5329 5333
imp 5327 5334
all 5335
all 5336
= 293 2082
imp 5338 89
all 5339
imp 5340 89
* 2139 5
+ 5342 112
= 5343 797
* 2139 1
+ 5345 17
= 5346 797
imp 5347 204
imp 5344 5348
imp 5341 5349
all 5350
all 5351
all 5352
= 643 1012
= 646 1012
imp 5355 204
imp 5354 5356
imp 641 5357
all 5358
all 5359
all 5360
all 5361
spec 655 255 1075
spec 5362 127 5363
spec 5353 17 5364
spec 5337 112 5365
spec 5323 1 5366
spec 5310 5 5367
mp 5299 5368 1075
mp 647 5369 1075
mp 644 5370 1075
mp 108 5295 5371
= 3980 863
imp 5373 89
all 5374
imp 5375 89
= 5285 591
= 5289 591
imp 5378 363
imp 5377 5379
imp 5376 5380
= 4175 2090
imp 5382 89
all 5383
imp 5384 89
+ 1088 255
= 5386 598
+ 5317 127
= 5388 598
imp 5389 204
imp 5387 5390
imp 5385 5391
all 5392
= 3305 2139
imp 5394 89
all 5395
imp 5396 89
+ 4176 591
= 5398 764
imp 5399 5333
imp 5397 5400
all 5401
all 5402
spec 5353 112 5364
spec 5403 17 5404
spec 5393 5 5405
spec 5381 1 5406
mp 641 5407 1075
mp 644 5408 1075
mp 647 5409 1075
mp 204 5372 5410
subst 3270 5 1 5411 3272
subst 1879 1 5 5412 1881
refl 5270
law 5414
subst 5291 5 1 5413 5415
= 1 5304
refl 646
law 5418
subst 5417 646 255 1075 5419
subst 5287 646 5270 5416 5420
subst 5286 255 5270 5421 1075
mp 5271 5283 5422
mp 5269 1075 5423
intro 5424
gen 5425
mp 5268 1075 5426
intro 5427
dne 5428
mp 37 1075 5429
intro 5430
gen 5431
mp 664 1075 5432
intro 5433
dne 5434
intro 5435
mp 672 1075 1075
intro 5437
intro 5438
mp 674 1075 5439
intro 5440
dne 5441
mp 672 5436 5442
intro 5443
mp 386 1075 1075
intro 5445
intro 5446
mp 674 1075 5447
intro 5448
dne 5449
mp 386 5444 5450
intro 5451
mp 675 5452 1075
intro 5453
mp 665 1075 1075
intro 5455
intro 5456
mp 667 1075 5457
intro 5458
dne 5459
mp 665 5454 5460
intro 5461
mp 660 1075 1075
intro 5463
intro 5464
mp 667 1075 5465
intro 5466
dne 5467
mp 660 5462 5468
intro 5469
mp 668 5470 1075
intro 5471
intro 5472
gen 5473
gen 5474
gen 5475
gen 5476
mp 681 5266 5477
intro 5478
s 5285
+ 5480 1
= 5481 5285
imp 5482 89
all 5483
imp 5484 89
spec 181 643 1075
+ 5304 1
= 5487 5285
imp 5488 89
all 5489
imp 5490 89
= 5481 5304
imp 5492 89
all 5493
imp 5494 89
* 863 112
+ 5496 255
s 5497
+ 5498 1
* 863 17
+ 5500 127
= 5499 5501
imp 5502 89
all 5503
imp 5504 89
+ 5501 1
= 5506 5
imp 5507 89
all 5508
imp 5509 89
= 5499 5
imp 5511 89
all 5512
imp 5513 89
imp 5510 5514
imp 5505 5515
* 2090 127
+ 5517 591
s 5518
+ 5519 1
= 5520 17
imp 5521 89
all 5522
imp 5523 89
= 5520 5
imp 5525 89
all 5526
imp 5527 89
imp 108 5528
imp 5524 5529
all 5530
s 643
spec 125 5532 1075
spec 5531 646 5533
spec 5516 643 5534
+ 5284 637
+ 5536 1
= 5537 5304
imp 5538 89
all 5539
imp 5540 89
= 5481 5536
imp 5542 89
all 5543
imp 5544 89
+ 5496 863
= 5499 5546
imp 5547 89
all 5548
imp 5549 89
+ 5546 1
= 5551 5
imp 5552 89
all 5553
imp 5554 89
imp 5555 5514
imp 5550 5556
+ 642 292
spec 5531 5558 5533
spec 5557 646 5559
+ 5284 292
+ 5561 1
= 5562 5536
imp 5563 89
all 5564
imp 5565 89
= 5481 5561
imp 5567 89
all 5568
imp 5569 89
+ 5496 637
= 5499 5571
imp 5572 89
all 5573
imp 5574 89
+ 5571 1
= 5576 5
imp 5577 89
all 5578
imp 5579 89
imp 5580 5514
imp 5575 5581
+ 642 382
spec 5531 5583 5533
spec 5582 5558 5584
= 5532 5583
= 5480 1
imp 5587 5514
spec 110 5532 1075
spec 5588 5583 5589
= 1 5561
addS 642 112
law 5592
refl 5583
law 5594
subst 5591 5583 5532 5593 5595
mp 5586 5590 5596
mp 5570 5585 5597
+ 5284 1
= 5599 5284
imp 5600 89
all 5601
imp 5602 89
+ 5496 1
= 5604 5496
imp 5605 89
all 5606
imp 5607 89
= 3980 5
imp 5609 89
all 5610
imp 5611 89
+ 5496 5
= 5576 5613
imp 5614 89
all 5615
imp 5616 89
imp 5612 5617
imp 5608 5618
+ 5517 1
= 5620 5517
imp 5621 89
all 5622
imp 5623 89
+ 5517 17
+ 5625 1
+ 5517 5
= 5626 5627
imp 5628 89
all 5629
imp 5630 89
imp 108 5631
imp 5624 5632
all 5633
+ 3419 1
= 5635 112
imp 5636 89
all 5637
imp 5638 89
+ 3419 17
+ 5640 1
= 5641 135
imp 5642 89
all 5643
imp 5644 89
imp 108 5645
imp 5639 5646
all 5647
all 5648
spec 144 642 1075
spec 5649 642 5650
spec 5634 382 5651
spec 5619 292 5652
spec 92 642 1075
mp 5603 5653 5654
mp 641 5655 1075
mp 5566 5598 5656
mp 5545 5560 5657
+ 937 1
= 5659 5304
imp 5660 89
all 5661
imp 5662 89
= 5537 937
imp 5664 89
all 5665
imp 5666 89
= 5551 5500
imp 5668 89
all 5669
imp 5670 89
+ 5500 1
= 5672 5
imp 5673 89
all 5674
imp 5675 89
imp 5676 5555
imp 5671 5677
+ 5517 2090
+ 5679 1
= 5680 17
imp 5681 89
all 5682
imp 5683 89
= 5680 5
imp 5685 89
all 5686
imp 5687 89
imp 108 5688
imp 5684 5689
all 5690
spec 125 5558 1075
spec 5691 645 5692
spec 5678 646 5693
* 637 168
+ 5695 1
= 5696 937
imp 5697 89
all 5698
imp 5699 89
= 5537 5695
imp 5701 89
all 5702
imp 5703 89
* 863 382
= 5551 5705
imp 5706 89
all 5707
imp 5708 89
+ 5705 1
= 5710 5
imp 5711 89
all 5712
imp 5713 89
imp 5714 5555
imp 5709 5715
* 292 6
spec 5691 5717 5692
spec 5716 645 5718
= 5558 5717
= 5536 1
imp 5721 5555
spec 110 5558 1075
spec 5722 5717 5723
= 1 5695
mulS 292 5
law 5726
refl 5717
law 5728
subst 5725 5717 5558 5727 5729
mp 5720 5724 5730
mp 5704 5719 5731
= 3980 637
imp 5733 89
all 5734
imp 5735 89
= 4175 863
imp 5737 89
all 5738
imp 5739 89
= 5710 1088
imp 5741 89
all 5742
imp 5743 89
imp 1511 5744
imp 5740 5745
= 3305 2090
imp 5747 89
all 5748
imp 5749 89
* 2090 17
+ 5751 1
= 5752 4176
imp 5753 89
all 5754
imp 5755 89
imp 108 5756
imp 5750 5757
all 5758
= 3318 112
imp 5760 89
all 5761
imp 5762 89
* 2139 17
+ 5764 1
= 5765 148
imp 5766 89
all 5767
imp 5768 89
imp 108 5769
imp 5763 5770
all 5771
all 5772
spec 157 292 1075
spec 5773 292 5774
spec 5759 6 5775
spec 5746 1 5776
spec 92 292 1075
mp 5736 5777 5778
mp 186 5779 1075
mp 5700 5732 5780
mp 5667 5694 5781
= 646 646
spec 5661 17 1075
mp 5783 5784 5419
intro 5785
mp 5663 5782 5786
mp 5541 5658 5787
mp 5495 5535 5788
= 646 643
= 5304 1
imp 5791 5510
spec 110 646 1075
spec 5792 643 5793
= 1 5285
refl 643
law 5796
subst 5795 643 255 1075 5797
subst 5791 255 643 5798 1075
mp 5790 5794 5799
mp 5491 5789 5800
mp 5485 5486 5801
intro 5802
imp 204 89
spec 321 1 1075
spec 320 5 5805
mp 5804 5806 1075
mp 186 5803 5807
intro 5808
dne 5809
intro 5810
intro 5811
intro 5812
gen 5813
gen 5814
gen 5815
gen 5816
gen 5817
gen 5818
mp 656 5479 5819
intro 5820
+ 5 246
= 5822 127
spec 4659 246 1075
* 5 507
+ 17 5825
= 5826 1
= 25 42
spec 15 5 1075
spec 5828 246 5829
subst 5827 247 127 5241 5830
mp 5823 5824 5831
intro 5832
mp 4661 1075 5833
intro 5834
gen 5835
mp 250 5233 5836
intro 5837
dne 5838
intro 5839
gen 5840
gen 5841
gen 5842
gen 5843
mp 636 5821 5844
intro 5845
* 6 255
s 5847
* 5848 1
* 4497 17
s 5850
= 5849 5851
imp 5852 89
all 5853
imp 5854 89
imp 2606 5855
all 5856
imp 5857 89
all 5858
imp 204 451
imp 331 5860
all 5861
* 6 591
s 5863
* 5864 1
* 3010 17
s 5866
= 5865 5867
imp 5868 89
all 5869
imp 5870 89
imp 502 5871
all 5872
imp 5873 89
all 5874
imp 5875 89
imp 5862 5876
imp 443 5877
spec 521 17 1075
spec 5878 5 5879
mp 572 5880 1075
mp 579 5881 1075
+ 4502 112
= 5 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5096 5888
imp 5889 89
imp 773 4112
imp 757 5891
all 5892
all 5893
imp 5894 89
imp 5890 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
s 5235
* 506 255
+ 5902 17
* 5901 5903
+ 255 5904
= 5905 541
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 539 5910
imp 5911 89
* 4532 112
s 5913
* 4531 598
+ 5915 127
* 5914 5916
+ 598 5917
= 5918 600
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 597 5923
imp 5924 89
imp 607 5925
imp 590 5926
all 5927
all 5928
imp 5929 89
imp 5912 5930
imp 5931 89
s 401
* 240 127
+ 5934 5
* 5933 5935
+ 127 5936
spec 5898 5937 1075
= 25 506
imp 5939 89
all 5940
imp 5941 89
imp 121 2617
spec 175 5 1075
spec 5943 240 5944
= 128 506
imp 5946 89
all 5947
imp 5948 89
= 25 127
imp 5950 89
all 5951
imp 5952 89
= 113 255
imp 5954 89
all 5955
imp 5956 89
imp 1859 121
imp 5957 5958
= 128 17
imp 5960 89
all 5961
imp 5962 89
imp 108 709
imp 5963 5964
all 5965
spec 125 5 1075
spec 5966 112 5967
spec 5959 240 5968
mp 5953 5969 1075
+ 2894 1
= 5971 506
imp 5972 89
all 5973
imp 5974 89
= 128 2894
imp 5976 89
all 5977
imp 5978 89
* 51 255
= 1006 5980
imp 5981 89
all 5982
imp 5983 89
+ 5980 1
= 5985 5
imp 5986 89
all 5987
imp 5988 89
imp 5989 1859
imp 5984 5990
= 1135 17
imp 5992 89
all 5993
imp 5994 89
imp 108 3895
imp 5995 5996
all 5997
spec 125 112 1075
spec 5998 1808 5999
spec 5991 240 6000
= 112 1808
imp 4889 1859
spec 110 112 1075
spec 6003 1808 6004
= 1 2894
spec 56 112 1075
refl 1808
law 6008
subst 6006 1808 112 6007 6009
mp 6002 6005 6010
mp 5979 6001 6011
= 128 127
imp 6013 89
all 6014
imp 6015 89
= 298 382
imp 6017 89
all 6018
imp 6019 89
= 298 292
imp 6021 89
all 6022
imp 6023 89
= 5985 642
imp 6025 89
all 6026
imp 6027 89
imp 1859 6028
imp 6024 6029
= 298 637
imp 6031 89
all 6032
imp 6033 89
+ 1730 1
= 6035 937
imp 6036 89
all 6037
imp 6038 89
imp 108 6039
imp 6034 6040
all 6041
= 6035 148
imp 6043 89
all 6044
imp 6045 89
imp 108 6046
imp 572 6047
all 6048
all 6049
spec 157 51 1075
spec 6050 168 6051
spec 6042 112 6052
spec 6030 112 6053
spec 326 17 1075
mp 6020 6054 6055
spec 92 112 1075
mp 6016 6056 6057
mp 5975 6012 6058
mp 5949 5970 6059
mp 5942 5945 6060
mp 539 1075 6061
* 1 5935
+ 6063 127
* 6064 241
+ 6065 5
= 5937 6066
spec 5907 6064 1075
s 549
* 6069 5903
+ 255 6070
* 1 5903
+ 6072 255
* 6073 507
+ 6074 17
= 6071 6075
s 5097
* 4496 591
+ 6078 5
* 6077 6079
+ 591 6080
* 1 6079
+ 6082 591
* 6083 4497
+ 6084 5
= 6081 6085
all 6086
s 5120
* 4531 17
+ 6089 5
* 6088 6090
+ 17 6091
* 1 6090
+ 6093 17
* 6094 4532
+ 6095 5
= 6092 6096
all 6097
all 6098
spec 534 240 1075
spec 6099 127 6100
spec 6087 5 6101
spec 6076 1 6102
mp 6067 6068 6103
intro 6104
mp 5909 6062 6105
intro 6106
mp 5912 1075 6107
= 5175 5917
imp 6109 89
all 6110
imp 6111 89
* 3584 1
= 6113 5
imp 6114 89
all 6115
imp 6116 89
+ 764 5
= 6118 3621
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 3620 6123
imp 6124 89
imp 6117 6125
imp 3628 6126
+ 6078 112
* 5851 6128
= 169 3630
imp 6130 89
all 6131
imp 6132 89
+ 3635 17
= 797 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6133 6139
imp 6140 89
* 3630 1
= 6142 5
imp 6143 89
all 6144
imp 6145 89
+ 797 5
= 6147 6134
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6133 6152
imp 6153 89
imp 6146 6154
imp 6141 6155
all 6156
= 169 4252
imp 6158 89
all 6159
imp 6160 89
+ 4257 17
= 1012 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6161 6167
imp 6168 89
* 4252 1
= 6170 5
imp 6171 89
all 6172
imp 6173 89
+ 1012 5
= 6175 6162
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6161 6180
imp 6181 89
imp 6174 6182
imp 6169 6183
all 6184
all 6185
= 1143 541
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 539 6191
imp 6192 89
+ 1143 5
= 6194 541
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 539 6199
imp 6200 89
imp 553 6201
imp 6193 6202
all 6203
all 6204
all 6205
spec 567 591 1075
spec 6206 255 6207
spec 6186 5 6208
spec 6157 1 6209
spec 6127 6129 6210
mp 607 6211 1075
= 5175 5914
imp 6213 89
all 6214
imp 6215 89
* 863 598
s 6217
* 6218 127
s 6219
= 6113 6220
imp 6221 89
all 6222
imp 6223 89
* 6220 5
= 6113 6225
imp 6226 89
all 6227
imp 6228 89
imp 6224 6229
= 6142 17
imp 6231 89
all 6232
imp 6233 89
= 6142 69
imp 6235 89
all 6236
imp 6237 89
imp 6234 6238
all 6239
spec 351 5848 1075
spec 6240 5851 6241
spec 6230 6128 6242
= 7 591
imp 6244 89
all 6245
imp 6246 89
* 6 598
s 6248
* 6249 1
= 6250 6220
imp 6251 89
all 6252
imp 6253 89
imp 6247 6254
spec 6255 5 1075
mp 590 6256 1075
mp 6216 6243 6257
mp 6112 6212 6258
intro 6259
intro 6260
gen 6261
gen 6262
mp 5929 6108 6263
intro 6264
mp 5932 5938 6265
intro 6266
mp 5900 1075 6267
intro 6268
gen 6269
mp 5859 5882 6270
intro 6271
dne 6272
intro 6273
intro 6274
intro 6275
gen 6276
gen 6277
gen 6278
gen 6279
mp 631 5846 6280
intro 6281
mp 539 1075 1075
intro 6283
intro 6284
mp 547 1075 6285
intro 6286
dne 6287
mp 539 1075 6288
mp 545 1075 1075
intro 6290
intro 6291
mp 547 1075 6292
intro 6293
dne 6294
+ 591 17
= 6296 5883
imp 6297 89
all 6298
imp 6299 89
= 5097 17
imp 6301 89
all 6302
+ 598 112
+ 4537 127
= 6304 6305
imp 6306 89
all 6307
imp 6308 89
* 8 4497
+ 6310 112
= 6296 6311
spec 6307 8 1075
* 18 4532
+ 6314 127
= 4166 6315
* 5 4497
+ 6317 112
= 1 598
refl 591
law 6320
subst 6319 591 6318 1075 6321
* 17 4532
+ 6323 127
+ 6324 1
= 6325 6315
= 1 112
* 4532 5
= 1 6328
refl 5097
law 6330
subst 6329 5097 17 1075 6331
refl 17
law 6333
subst 6327 17 5097 6332 6334
+ 6324 6328
= 6336 1
* 127 255
* 1 6338
* 1 255
* 5 6338
+ 256 112
+ 6341 6342
+ 5 6343
+ 6340 6344
+ 6339 6345
+ 1 6346
= 1 6315
= 6315 1
+ 6341 256
+ 5 6350
+ 6340 6351
+ 6339 6352
+ 1 6353
+ 6354 112
* 255 591
* 5 6356
* 17 6356
* 17 591
+ 6358 6359
+ 17 6360
+ 2357 6361
+ 6357 6362
+ 5 6363
+ 6364 127
= 6365 1
+ 6353 112
+ 1 6367
+ 6363 127
+ 5 6369
= 6370 8
= 6369 1
+ 6352 112
+ 6339 6373
+ 6362 127
+ 6357 6375
+ 6357 1
= 6376 6377
= 6375 1
+ 6351 112
+ 6340 6380
+ 6361 127
+ 2357 6382
+ 2357 1
= 6383 6384
= 6382 1
+ 6350 112
+ 5 6387
+ 6360 127
+ 17 6389
= 6390 25
+ 6360 1
+ 6359 1
+ 6358 6393
= 6392 6394
* 591 598
* 112 6396
+ 6397 5
+ 6398 1
+ 6397 8
= 6399 6400
all 6401
spec 23 6341 1075
spec 6402 256 6403
spec 6395 112 6404
refl 6388
law 6406
subst 6391 6387 6343 6405 6407
+ 6361 1
+ 17 6392
= 6409 6410
+ 112 8
= 159 6412
all 6413
spec 23 5 1075
spec 6414 6350 6415
spec 6411 112 6416
subst 6386 6388 6344 6408 6417
refl 6381
law 6419
subst 6385 6380 6344 6418 6420
+ 6362 1
+ 2357 6409
= 6422 6423
* 17 598
+ 6425 5
+ 6426 1
+ 6425 8
= 6427 6428
all 6429
spec 23 6340 1075
spec 6430 6351 6431
spec 6424 112 6432
subst 6379 6381 6345 6421 6433
refl 6374
law 6435
subst 6378 6373 6345 6434 6436
+ 6363 1
+ 6357 6422
= 6438 6439
* 17 6396
+ 6441 5
+ 6442 1
+ 6441 8
= 6443 6444
all 6445
spec 23 6339 1075
spec 6446 6352 6447
spec 6440 112 6448
subst 6372 6374 6346 6437 6449
refl 6368
law 6451
subst 6371 6367 6346 6450 6452
+ 6364 1
+ 5 6438
= 6454 6455
spec 23 1 1075
spec 22 6353 6457
spec 6456 112 6458
subst 6366 6368 6347 6453 6459
= 6315 5272
= 6314 1
+ 6338 255
+ 51 6463
* 13 6464
+ 5 17
+ 6356 591
+ 51 6467
* 6466 6468
= 6469 1
+ 6339 6340
+ 1 6471
+ 6472 6351
+ 6357 2357
+ 5 6474
+ 6475 6361
= 6476 1
+ 6471 6351
+ 1 6478
+ 6474 6361
+ 5 6480
= 6481 8
+ 6474 1
+ 6357 6384
= 6483 6484
spec 6446 6340 6447
spec 6485 6351 6486
refl 6479
law 6488
subst 6482 6478 6353 6487 6489
+ 6475 1
+ 5 6483
= 6491 6492
spec 22 6471 6457
spec 6493 6351 6494
subst 6477 6479 6354 6490 6495
* 1 6464
* 5 6464
+ 6497 6498
* 5 6468
* 17 6468
+ 6500 6501
= 6502 1
+ 6472 6498
+ 6475 6501
= 6505 6491
= 6501 1
* 5 51
* 5 6463
+ 6508 6509
* 17 51
* 17 6467
+ 6511 6512
= 6513 1
+ 5 6509
+ 17 6512
= 6516 25
+ 6356 1
* 17 6518
+ 6358 70
= 6519 6520
* 112 8
+ 148 340
= 6522 6523
all 6524
spec 74 5 1075
spec 6525 6338 6526
spec 6521 255 6527
refl 6515
law 6529
subst 6517 6509 6350 6528 6530
+ 1 6512
= 6513 6532
spec 53 5 1075
refl 6510
law 6535
subst 6533 6508 5 6534 6536
subst 6514 6515 6351 6531 6537
* 17 298
+ 6511 70
= 6539 6540
spec 6525 51 6526
spec 6541 6463 6542
subst 6507 6510 6351 6538 6543
refl 6504
law 6545
subst 6506 6498 6351 6544 6546
+ 1 6501
= 6502 6548
= 6500 1
* 1 6463
+ 52 6551
* 5 6467
+ 6508 6553
= 6554 1
+ 1 6551
+ 5 6553
= 6557 8
* 5 6518
+ 6357 59
= 6559 6560
spec 74 1 1075
spec 73 6338 6562
spec 6561 255 6563
refl 6556
law 6565
subst 6558 6551 6471 6564 6566
+ 1 6553
= 6554 6568
spec 53 1 1075
refl 6552
law 6571
subst 6569 52 1 6570 6572
subst 6555 6556 6472 6567 6573
* 5 298
+ 6508 59
= 6575 6576
spec 73 51 6562
spec 6577 6463 6578
subst 6550 6552 6472 6574 6579
refl 6499
law 6581
subst 6549 6497 6472 6580 6582
subst 6503 6504 6473 6547 6583
* 6466 1
+ 59 70
= 6585 6586
spec 80 1 1075
spec 79 5 6588
spec 6587 6464 6589
subst 6470 6499 6473 6584 6590
subst 6470 6473 6354 6496 6591
* 13 4497
* 6466 4532
= 6594 6585
= 4532 1
+ 6463 51
+ 6467 51
= 6598 1
+ 51 255
+ 6338 6600
+ 6356 298
+ 51 6518
= 6602 6603
+ 6396 8
+ 6396 1
+ 5 6606
= 6605 6607
all 6608
spec 34 6338 1075
spec 6609 51 6610
spec 6604 255 6611
+ 255 51
+ 6338 6613
+ 591 51
+ 6356 6615
= 6616 6518
+ 1 591
= 1135 6618
spec 15 255 1075
spec 6619 51 6620
refl 6614
law 6622
subst 6617 6613 6600 6621 6623
+ 6467 1
+ 6356 1135
= 6625 6626
+ 6396 5
+ 6628 1
= 6629 6605
all 6630
spec 23 6338 1075
spec 6631 255 6632
spec 6627 51 6633
subst 6599 6614 6601 6624 6634
subst 6599 6601 6464 6612 6635
s 6463
= 1 6598
+ 6463 0
s 6639
+ 6467 0
s 6641
= 6642 193
add0 6463
law 6644
refl 6640
law 6646
subst 6643 6639 6463 6645 6647
addS 6463 0
law 6649
subst 6599 6640 6637 6648 6650
refl 6597
law 6652
subst 6638 6597 6637 6651 6653
= 4532 193
= 4531 1
+ 51 127
* 6657 255
* 6600 591
= 6659 1
+ 255 6338
spec 6619 6338 6620
+ 5980 6338
* 51 591
+ 6664 6356
+ 1 6356
= 6665 6666
spec 56 255 1075
refl 6663
law 6669
subst 6667 5980 255 6668 6670
* 6600 1
+ 55 1052
= 6672 6673
+ 51 5
* 6675 1
+ 55 59
= 6676 6677
all 6678
spec 80 51 1075
spec 6679 127 6680
spec 6674 255 6681
subst 6660 6663 6661 6671 6682
subst 6660 6661 6463 6662 6683
= 4531 2245
= 637 1
+ 127 51
= 1006 5276
spec 15 127 1075
spec 6688 51 6689
= 1 6613
= 6613 1
+ 127 0
s 6693
+ 255 0
s 6695
= 6696 193
add0 127
law 6698
refl 6694
law 6700
subst 6697 6693 127 6699 6701
addS 127 0
law 6703
subst 6692 6694 292 6702 6704
refl 6687
law 6706
subst 6691 6687 292 6705 6707
subst 6686 6687 6657 6690 6708
refl 4496
law 6710
subst 6685 292 6657 6709 6711
subst 6656 6658 6463 6684 6712
refl 4497
law 6714
subst 6655 4496 6463 6713 6715
subst 6596 6637 6597 6654 6716
subst 6596 6597 6464 6636 6717
refl 6593
law 6719
subst 6595 4497 6464 6718 6720
= 6314 4537
spec 5828 1 5829
refl 6310
law 6724
subst 6722 8 13 6723 6725
subst 6462 6593 6465 6721 6726
subst 6462 6465 6354 6592 6727
refl 6311
law 6729
subst 6461 6310 6354 6728 6730
subst 6349 6355 6347 6460 6731
subst 6348 6311 6347 6732 6730
+ 6344 6472
+ 6359 127
+ 6358 6735
+ 17 6736
+ 6737 6475
= 6738 1
+ 6340 6343
+ 6339 6740
+ 1 6741
+ 5 6742
+ 2357 6736
+ 6357 6744
+ 5 6745
+ 17 6746
= 6747 1
+ 5 6741
+ 1 6749
+ 17 6745
+ 5 6751
= 6752 8
= 6751 1
+ 5 6740
+ 6339 6755
+ 17 6744
+ 6357 6757
= 6758 6377
+ 17 6384
+ 2357 25
= 6760 6761
+ 5 113
= 6412 6763
all 6764
spec 34 5 1075
spec 6765 6340 6766
spec 6762 6343 6767
refl 6756
law 6769
subst 6759 6755 6345 6768 6770
+ 17 6377
+ 6357 25
= 6772 6773
spec 6765 6339 6766
spec 6774 6740 6775
subst 6754 6756 6346 6771 6776
refl 6750
law 6778
subst 6753 6749 6346 6777 6779
spec 6765 1 6766
spec 32 6741 6781
subst 6748 6750 6347 6780 6782
+ 6343 6472
+ 5 6784
+ 6736 6475
+ 17 6786
= 6787 25
= 6786 1
+ 6340 6342
+ 6339 6790
+ 1 6791
+ 6341 6792
+ 2357 6735
+ 6357 6794
+ 5 6795
+ 6358 6796
= 6797 1
+ 6341 6791
+ 1 6799
+ 6358 6795
+ 5 6801
= 6802 8
= 6801 1
+ 6341 6790
+ 6339 6805
+ 6358 6794
+ 6357 6807
= 6808 6377
+ 6358 6384
+ 6358 1
+ 2357 6811
= 6810 6812
+ 6397 1
+ 5 6814
= 6400 6815
all 6816
spec 34 6341 1075
spec 6817 6340 6818
spec 6813 6342 6819
refl 6806
law 6821
subst 6809 6805 6740 6820 6822
+ 6358 6377
+ 6357 6811
= 6824 6825
spec 6817 6339 6818
spec 6826 6790 6827
subst 6804 6806 6741 6823 6828
refl 6800
law 6830
subst 6803 6799 6741 6829 6831
+ 6358 8
+ 5 6811
= 6833 6834
spec 6817 1 6818
spec 6835 6791 6836
subst 6798 6800 6742 6832 6837
+ 6342 6472
+ 6341 6839
+ 6735 6475
+ 6358 6841
= 6842 6811
= 6841 1
+ 6340 112
+ 6339 6845
+ 1 6846
+ 256 6847
+ 2357 127
+ 6357 6849
+ 5 6850
+ 6359 6851
= 6852 1
+ 256 6846
+ 1 6854
+ 6359 6850
+ 5 6856
= 6857 8
= 6856 1
+ 256 6845
+ 6339 6860
+ 6359 6849
+ 6357 6862
= 6863 6377
+ 6359 6384
+ 2357 6393
= 6865 6866
* 112 598
+ 6868 8
+ 6868 1
+ 5 6870
= 6869 6871
all 6872
spec 34 256 1075
spec 6873 6340 6874
spec 6867 112 6875
refl 6861
law 6877
subst 6864 6860 6790 6876 6878
+ 6359 6377
+ 6357 6393
= 6880 6881
spec 6873 6339 6874
spec 6882 6845 6883
subst 6859 6861 6791 6879 6884
refl 6855
law 6886
subst 6858 6854 6791 6885 6887
+ 6359 8
+ 5 6393
= 6889 6890
spec 6873 1 6874
spec 6891 6846 6892
subst 6853 6855 6792 6888 6893
+ 112 6472
+ 256 6895
+ 127 6475
+ 6359 6897
= 6898 6393
= 6897 1
+ 112 6471
+ 1 6901
+ 127 6474
+ 5 6903
= 6904 8
= 6903 1
+ 112 6340
+ 6339 6907
+ 127 2357
+ 6357 6909
= 6910 6377
= 128 5272
spec 15 112 1075
spec 6912 6340 6913
refl 6908
law 6915
subst 6911 6907 6845 6914 6916
+ 127 6377
+ 6357 128
= 6918 6919
+ 255 8
+ 5 1006
= 6921 6922
all 6923
spec 34 112 1075
spec 6924 6339 6925
spec 6920 6340 6926
subst 6906 6908 6846 6917 6927
refl 6902
law 6929
subst 6905 6901 6846 6928 6930
+ 127 8
+ 5 128
= 6932 6933
spec 6924 1 6925
spec 6934 6471 6935
subst 6900 6902 6847 6931 6936
refl 6896
law 6938
subst 6899 6895 6847 6937 6939
+ 6735 1
+ 6359 128
= 6941 6942
+ 6868 5
+ 6944 1
= 6945 6869
all 6946
spec 23 256 1075
spec 6947 112 6948
spec 6943 6472 6949
subst 6844 6896 6848 6940 6950
subst 6844 6848 6792 6894 6951
refl 6840
law 6953
subst 6843 6839 6792 6952 6954
+ 6736 1
+ 6358 6941
= 6956 6957
spec 6402 6342 6403
spec 6958 6472 6959
subst 6789 6840 6793 6955 6960
subst 6789 6793 6742 6838 6961
refl 6785
law 6963
subst 6788 6784 6742 6962 6964
+ 6737 1
+ 17 6956
= 6966 6967
spec 6414 6343 6415
spec 6968 6472 6969
subst 6739 6785 6743 6965 6970
subst 6739 6743 6347 6783 6971
+ 6344 5097
+ 6737 6328
= 6974 6966
= 6328 1
* 6464 1
* 6468 5
= 6978 1
* 6463 1
+ 55 6980
* 6467 5
+ 221 6982
= 6983 1
+ 1 6980
+ 5 6982
= 6986 8
= 6982 1
* 6338 1
+ 6989 1052
* 6356 5
+ 6991 1833
= 6992 1
+ 6339 1052
+ 6357 1833
= 6995 6377
= 1186 2245
spec 66 255 1075
spec 6997 1 6998
refl 6994
law 7000
subst 6996 1052 6340 6999 7001
+ 1 1833
= 6992 7003
= 6991 1
* 127 6340
* 255 2357
= 7007 1
* 1 127
* 7009 255
* 256 1
* 5 1052
= 7011 7012
spec 85 127 2374
spec 7013 255 7014
* 976 255
* 1825 591
= 7017 2245
= 1052 6340
spec 66 127 1075
spec 7019 1 7020
refl 7016
law 7022
subst 7018 976 7009 7021 7023
= 1 7017
* 1825 1
* 255 59
= 7026 7027
* 1833 1
* 591 59
= 7029 7030
all 7031
spec 86 127 1075
spec 7032 1 7033
spec 7028 255 7034
subst 7025 7016 7006 7035 7023
subst 7008 7016 7010 7024 7036
subst 7008 7010 6339 7015 7037
* 127 1052
* 255 1833
= 7040 1052
refl 7039
law 7042
subst 7041 1052 6340 6999 7043
* 6356 1
* 255 1186
= 7045 7046
spec 7032 255 7033
spec 7047 1 7048
subst 7005 7039 7006 7044 7049
subst 7005 7006 6339 7038 7050
refl 6990
law 7052
subst 7004 6989 6339 7051 7053
subst 6993 6994 6471 7002 7054
* 6467 1
+ 7045 1186
= 7056 7057
* 6628 1
* 6396 1
+ 7060 59
= 7059 7061
all 7062
spec 80 6338 1075
spec 7063 255 7064
spec 7058 1 7065
subst 6988 6990 6471 7055 7066
refl 6985
law 7068
subst 6987 6980 6471 7067 7069
+ 1 6982
= 6983 7071
refl 6981
law 7073
subst 7072 55 1 1670 7074
subst 6984 6985 6472 7070 7075
* 6468 1
+ 55 7056
= 7077 7078
spec 6679 6463 6680
spec 7079 1 7080
subst 6979 6981 6472 7076 7081
= 6328 64
subst 7083 4497 6464 6718 6331
subst 6976 6977 6472 7082 7084
refl 6973
law 7086
subst 6975 5097 6472 7085 7087
+ 1 6328
= 6336 7089
= 6324 1
= 6324 5272
= 6323 1
= 6323 70
refl 6317
law 7095
subst 7094 4497 6464 6718 7096
subst 7093 6498 6351 6544 7097
refl 6318
law 7099
subst 7092 6317 6351 7098 7100
subst 7091 6380 6344 6418 7101
+ 6318 5097
refl 7103
law 7104
subst 7090 6318 6344 7102 7105
subst 6337 6973 6734 7088 7106
subst 6337 6734 6347 6972 7107
subst 6337 6347 6311 6733 7108
subst 6326 5097 17 6335 7109
subst 6316 6318 591 6322 7110
mp 6312 6313 7111
intro 7112
mp 6309 1075 7113
intro 7114
gen 7115
mp 6303 1075 7116
intro 7117
dne 7118
mp 6300 1075 7119
intro 7120
gen 7121
mp 544 6295 7122
intro 7123
dne 7124
mp 558 6289 7125
intro 7126
intro 7127
intro 7128
gen 7129
gen 7130
gen 7131
gen 7132
gen 7133
mp 568 6282 7134
intro 7135
* 127 112
+ 7137 17
* 740 7138
+ 112 7139
= 7140 1
* 5 112
* 1 7142
* 17 112
* 1 7144
* 112 112
* 17 7146
* 1 7147
+ 17 7144
+ 5 7149
+ 7148 7150
+ 7145 7151
+ 7143 7152
+ 64 7153
* 5 7138
+ 7155 112
* 7156 292
+ 7157 17
= 1 7158
= 7158 1
+ 7148 7149
+ 7145 7161
+ 7143 7162
+ 64 7163
+ 7164 5
* 5 2734
* 112 127
* 5 7167
* 127 127
* 112 7169
* 5 7170
+ 112 7167
+ 7171 7172
+ 7168 7173
+ 7166 7174
+ 2348 7175
+ 7176 17
= 7177 1
+ 7163 5
+ 64 7179
+ 7175 17
+ 2348 7181
+ 2348 1
= 7182 7183
= 7181 1
+ 7162 5
+ 7143 7186
+ 7174 17
+ 7166 7188
+ 7166 1
= 7189 7190
= 7188 1
+ 7161 5
+ 7145 7193
+ 7173 17
+ 7168 7195
+ 7168 1
= 7196 7197
= 7195 1
+ 7149 5
+ 7148 7200
+ 7172 17
+ 7171 7202
+ 7171 1
= 7203 7204
= 7202 1
+ 5 7144
+ 17 7207
+ 112 25
+ 17 113
= 7209 7210
all 6934
spec 34 17 1075
spec 7212 5 7213
spec 7211 7144 7214
+ 7144 5
+ 17 7216
+ 7167 17
+ 112 7218
= 7219 113
+ 7167 1
+ 1 7167
= 7221 7222
spec 15 7144 1075
spec 7223 5 7224
refl 7217
law 7226
subst 7220 7216 7207 7225 7227
+ 7172 1
+ 112 7221
= 7229 7230
+ 3967 1
= 7232 6932
all 7233
spec 23 17 1075
spec 7234 7144 7235
spec 7231 5 7236
subst 7206 7217 7208 7228 7237
subst 7206 7208 7150 7215 7238
refl 7201
law 7240
subst 7205 7200 7150 7239 7241
+ 7173 1
+ 7171 7229
= 7243 7244
* 255 255
* 127 7246
* 17 7247
+ 7248 5
+ 7249 1
+ 7248 8
= 7250 7251
all 7252
spec 23 7148 1075
spec 7253 7149 7254
spec 7245 5 7255
subst 7199 7201 7151 7242 7256
refl 7194
law 7258
subst 7198 7193 7151 7257 7259
+ 7174 1
+ 7168 7243
= 7261 7262
* 17 6338
+ 7264 5
+ 7265 1
+ 7264 8
= 7266 7267
all 7268
spec 23 7145 1075
spec 7269 7161 7270
spec 7263 5 7271
subst 7192 7194 7152 7260 7272
refl 7187
law 7274
subst 7191 7186 7152 7273 7275
+ 7175 1
+ 7166 7261
= 7277 7278
* 17 871
+ 7280 5
+ 7281 1
+ 7280 8
= 7282 7283
all 7284
spec 23 7143 1075
spec 7285 7162 7286
spec 7279 5 7287
subst 7185 7187 7153 7276 7288
refl 7180
law 7290
subst 7184 7179 7153 7289 7291
+ 7176 1
+ 2348 7277
= 7293 7294
+ 7216 1
+ 7144 8
= 7296 7297
all 7298
spec 23 64 1075
spec 7299 7163 7300
spec 7295 5 7301
subst 7178 7180 7154 7292 7302
= 7158 42
= 7157 1
+ 7145 17
+ 64 7306
+ 51 112
* 7307 7308
+ 7168 112
+ 2348 7310
* 7311 6657
= 7312 1
+ 64 7143
+ 7314 7162
+ 2348 7166
+ 7316 1
+ 2348 7190
= 7317 7318
spec 7299 7143 7300
spec 7319 7162 7320
* 64 7308
* 7306 7308
+ 7322 7323
* 2348 6657
* 7310 6657
+ 7325 7326
= 7327 1
+ 7314 7323
+ 7316 7326
= 7330 7317
= 7326 1
+ 7145 7148
+ 7333 7149
+ 7168 7171
+ 7335 1
+ 7168 7204
= 7336 7337
spec 7269 7148 7270
spec 7338 7149 7339
* 7145 7308
* 17 7308
+ 7341 7342
* 7168 6657
* 112 6657
+ 7344 7345
= 7346 1
+ 7333 7342
+ 7335 7345
= 7349 7336
= 7345 1
+ 6511 7144
* 112 51
+ 7353 7167
= 7354 7222
spec 53 17 1075
refl 7352
law 7357
subst 7355 6511 17 7356 7358
* 112 298
+ 7353 340
= 7360 7361
* 127 8
+ 1786 976
= 7363 7364
all 7365
spec 74 17 1075
spec 7366 51 7367
spec 7362 112 7368
subst 7351 7352 7149 7359 7369
refl 7348
law 7371
subst 7350 7342 7149 7370 7372
+ 1 7345
= 7346 7374
= 7344 1
* 7145 51
* 7145 112
+ 7377 7378
* 7168 51
* 7168 127
+ 7380 7381
= 7382 1
+ 7145 7378
+ 7168 7381
= 7385 7197
= 7381 1
* 7144 112
* 1 7388
* 7167 127
* 5 7390
= 7391 59
* 7167 1
* 112 976
= 7393 7394
* 1786 1
* 127 59
= 7396 7397
all 7398
spec 86 17 1075
spec 7399 112 7400
spec 7395 112 7401
refl 7389
law 7403
subst 7392 7388 7147 7402 7404
* 7168 1
* 5 7393
= 7406 7407
spec 85 7144 2374
spec 7408 112 7409
subst 7387 7389 7148 7405 7410
refl 7384
law 7412
subst 7386 7378 7148 7411 7413
+ 1 7381
= 7382 7415
spec 53 7145 1075
refl 7379
law 7418
subst 7416 7377 7145 7417 7419
subst 7383 7384 7333 7414 7420
* 7168 298
+ 7380 7406
= 7422 7423
* 7264 8
* 7264 5
* 7264 1
+ 7426 7427
= 7425 7428
all 7429
spec 74 7145 1075
spec 7430 51 7431
spec 7424 112 7432
subst 7376 7379 7333 7421 7433
refl 7343
law 7435
subst 7375 7341 7333 7434 7436
subst 7347 7348 7334 7373 7437
* 7310 1
+ 7406 340
= 7439 7440
* 7265 1
+ 7427 59
= 7442 7443
all 7444
spec 80 7145 1075
spec 7445 17 7446
spec 7441 7308 7447
subst 7332 7343 7334 7438 7448
subst 7332 7334 7162 7340 7449
refl 7329
law 7451
subst 7331 7323 7162 7450 7452
+ 1 7326
= 7327 7454
= 7325 1
* 64 51
* 64 112
+ 7457 7458
* 2348 51
* 2348 127
+ 7460 7461
= 7462 1
+ 64 7458
+ 2348 7461
= 7465 7183
* 2348 1
* 5 70
= 7467 7468
spec 85 5 2374
spec 7469 112 7470
refl 7464
law 7472
subst 7466 7458 7143 7471 7473
+ 1 7461
= 7462 7475
spec 53 64 1075
refl 7459
law 7478
subst 7476 7457 64 7477 7479
subst 7463 7464 7314 7474 7480
* 2348 298
+ 7460 7467
= 7482 7483
* 7144 8
* 7144 5
* 7144 1
+ 7486 7487
= 7485 7488
all 7489
spec 74 64 1075
spec 7490 51 7491
spec 7484 112 7492
subst 7456 7459 7314 7481 7493
refl 7324
law 7495
subst 7455 7322 7314 7494 7496
subst 7328 7329 7315 7453 7497
* 7311 1
+ 7467 7439
= 7499 7500
* 7216 1
+ 7487 59
= 7502 7503
all 7504
spec 80 64 1075
spec 7505 7306 7506
spec 7501 7308 7507
subst 7313 7324 7315 7498 7508
subst 7313 7315 7164 7321 7509
* 7307 382
* 7311 292
= 7512 7499
= 292 1
+ 112 51
spec 6912 51 6913
= 1 6687
= 6687 1
+ 112 0
s 7519
= 6694 193
add0 112
law 7522
refl 7520
law 7524
subst 7521 7519 112 7523 7525
addS 112 0
law 7527
subst 7518 7520 382 7526 7528
refl 7515
law 7530
subst 7517 7515 382 7529 7531
subst 7514 7515 7308 7516 7532
refl 7511
law 7534
subst 7513 382 7308 7533 7535
* 1 292
= 7157 7537
= 7156 1
+ 64 7145
+ 7540 17
+ 2348 7168
+ 7542 1
+ 2348 7197
= 7543 7544
spec 7299 7145 7300
spec 7545 17 7546
= 7156 4166
= 7155 1
* 1 7207
* 5 25
+ 2348 59
= 7551 7552
spec 73 5 6562
spec 7553 7144 7554
= 7155 59
= 7138 1
= 7138 42
= 976 7009
spec 66 112 1075
spec 7559 17 7560
refl 524
law 7562
subst 7558 432 7144 7561 7563
subst 7557 7216 7207 7225 7564
refl 527
law 7566
subst 7556 524 7207 7565 7567
subst 7549 7550 7540 7555 7568
refl 528
law 7570
subst 7548 527 7540 7569 7571
subst 7539 7541 7307 7547 7572
refl 529
law 7574
subst 7538 528 7307 7573 7575
subst 7305 7511 7309 7536 7576
subst 7305 7309 7164 7510 7577
refl 530
law 7579
subst 7304 529 7164 7578 7580
subst 7160 7165 7154 7303 7581
subst 7159 530 7154 7582 7580
+ 7148 7207
+ 7145 7584
+ 7143 7585
+ 64 7586
+ 17 7587
+ 17 7167
+ 7171 7589
+ 7168 7590
+ 7166 7591
+ 2348 7592
+ 112 7593
= 7594 1
+ 17 7586
+ 64 7596
+ 112 7592
+ 2348 7598
= 7599 7183
= 7598 1
+ 17 7585
+ 7143 7602
+ 112 7591
+ 7166 7604
= 7605 7190
= 7604 1
+ 17 7584
+ 7145 7608
+ 112 7590
+ 7168 7610
= 7611 7197
= 7610 1
+ 7148 7208
+ 112 7589
+ 7171 7615
= 7616 7204
refl 7614
law 7618
subst 7617 7208 7150 7215 7619
+ 112 7204
+ 7171 113
= 7621 7622
spec 7212 7148 7213
spec 7623 7207 7624
subst 7613 7614 7151 7620 7625
refl 7609
law 7627
subst 7612 7608 7151 7626 7628
+ 112 7197
+ 7168 113
= 7630 7631
spec 7212 7145 7213
spec 7632 7584 7633
subst 7607 7609 7152 7629 7634
refl 7603
law 7636
subst 7606 7602 7152 7635 7637
+ 112 7190
+ 7166 113
= 7639 7640
spec 7212 7143 7213
spec 7641 7585 7642
subst 7601 7603 7153 7638 7643
refl 7597
law 7645
subst 7600 7596 7153 7644 7646
+ 112 7183
+ 2348 113
= 7648 7649
spec 7212 64 7213
spec 7650 7586 7651
subst 7595 7597 7154 7647 7652
= 7140 113
= 7139 1
* 1 112
+ 1 7656
+ 51 7657
* 7658 7207
* 5 127
+ 5 7660
+ 51 7661
* 7662 7589
= 7663 1
+ 7143 7333
+ 64 7665
+ 7207 7666
+ 7166 7335
+ 2348 7668
+ 7589 7669
= 7670 1
+ 7148 7144
+ 7145 7672
+ 7143 7673
+ 64 7674
+ 5 7675
+ 7171 7167
+ 7168 7677
+ 7166 7678
+ 2348 7679
+ 17 7680
= 7681 1
+ 5 7674
+ 64 7683
+ 17 7679
+ 2348 7685
= 7686 7183
= 7685 1
+ 5 7673
+ 7143 7689
+ 17 7678
+ 7166 7691
= 7692 7190
= 7691 1
+ 5 7672
+ 7145 7695
+ 17 7677
+ 7168 7697
= 7698 7197
+ 17 7204
+ 7171 25
= 7700 7701
spec 6765 7148 6766
spec 7702 7144 7703
refl 7696
law 7705
subst 7699 7695 7584 7704 7706
+ 17 7197
+ 7168 25
= 7708 7709
spec 6765 7145 6766
spec 7710 7672 7711
subst 7694 7696 7585 7707 7712
refl 7690
law 7714
subst 7693 7689 7585 7713 7715
+ 17 7190
+ 7166 25
= 7717 7718
spec 6765 7143 6766
spec 7719 7673 7720
subst 7688 7690 7586 7716 7721
refl 7684
law 7723
subst 7687 7683 7586 7722 7724
+ 17 7183
+ 2348 25
= 7726 7727
spec 6765 64 6766
spec 7728 7674 7729
subst 7682 7684 7587 7725 7730
+ 7144 7666
+ 5 7732
+ 7167 7669
+ 17 7734
= 7735 25
= 7734 1
+ 7144 7665
+ 64 7738
+ 7167 7668
+ 2348 7740
= 7741 7183
= 7740 1
+ 7144 7333
+ 7143 7744
+ 7167 7335
+ 7166 7746
= 7747 7190
= 7746 1
+ 7144 7148
+ 7145 7750
+ 7167 7171
+ 7168 7752
= 7753 7197
spec 7223 7148 7224
refl 7751
law 7756
subst 7754 7750 7672 7755 7757
+ 7167 7197
+ 7168 7221
= 7759 7760
+ 6338 8
+ 6338 1
+ 5 7763
= 7762 7764
all 7765
spec 34 7144 1075
spec 7766 7145 7767
spec 7761 7148 7768
subst 7749 7751 7673 7758 7769
refl 7745
law 7771
subst 7748 7744 7673 7770 7772
+ 7167 7190
+ 7166 7221
= 7774 7775
spec 7766 7143 7767
spec 7776 7333 7777
subst 7743 7745 7674 7773 7778
refl 7739
law 7780
subst 7742 7738 7674 7779 7781
+ 7167 7183
+ 2348 7221
= 7783 7784
spec 7766 64 7767
spec 7785 7665 7786
subst 7737 7739 7675 7782 7787
refl 7733
law 7789
subst 7736 7732 7675 7788 7790
+ 7589 1
+ 17 7221
= 7792 7793
spec 6414 7144 6415
spec 7794 7666 7795
subst 7671 7733 7676 7791 7796
subst 7671 7676 7587 7731 7797
* 51 7207
* 7657 7207
+ 7799 7800
* 51 7589
* 7661 7589
+ 7802 7803
= 7804 1
+ 7207 7800
+ 7589 7803
= 7807 7792
= 7803 1
+ 7143 7148
+ 7540 7810
+ 7166 7171
+ 7542 7812
= 7813 1
+ 7145 7810
+ 64 7815
+ 7168 7812
+ 2348 7817
= 7818 7183
+ 7168 7190
+ 7166 7197
= 7820 7821
+ 7264 1
+ 5 7823
= 7267 7824
all 7825
spec 34 7145 1075
spec 7826 7143 7827
spec 7822 7148 7828
refl 7816
law 7830
subst 7819 7815 7665 7829 7831
spec 7545 7810 7546
subst 7814 7816 7666 7832 7833
* 7656 7207
+ 7550 7835
* 5 7589
* 7660 7589
+ 7837 7838
= 7839 1
+ 7540 7835
+ 7542 7838
= 7842 7543
= 7838 1
* 7656 5
* 7656 7144
+ 7845 7846
* 7660 17
* 7660 7167
+ 7848 7849
= 7850 1
+ 7143 7846
+ 7166 7849
= 7853 7190
= 7849 1
* 112 7144
* 1 7856
* 127 7167
* 5 7858
= 7859 59
= 7858 1
* 432 112
* 7137 127
= 7863 7009
refl 7862
law 7865
subst 7864 432 7144 7561 7866
= 1 7863
* 7137 1
* 127 340
= 7869 7870
all 7028
spec 86 112 1075
spec 7872 17 7873
spec 7871 112 7874
subst 7868 7862 7856 7875 7866
subst 7861 7862 7388 7867 7876
subst 7861 7388 7147 7402 7877
refl 7857
law 7879
subst 7860 7856 7147 7878 7880
* 7660 1
* 5 976
= 7882 7883
spec 85 112 2374
spec 7884 7144 7885
subst 7855 7857 7148 7881 7886
refl 7852
law 7888
subst 7854 7846 7148 7887 7889
+ 1 7849
= 7850 7891
= 7848 1
* 1 148
* 5 146
= 7895 59
spec 7559 5 7560
refl 7894
law 7898
subst 7896 148 7142 7897 7899
spec 7884 5 7885
subst 7893 7894 7143 7900 7901
refl 7847
law 7903
subst 7892 7845 7143 7902 7904
subst 7851 7852 7810 7890 7905
* 7660 25
+ 7848 7882
= 7907 7908
* 17 255
* 7910 8
* 7910 5
* 7910 1
+ 7912 7913
= 7911 7914
all 7915
spec 74 7656 1075
spec 7916 5 7917
spec 7909 7144 7918
subst 7844 7847 7810 7906 7919
refl 7841
law 7921
subst 7843 7835 7810 7920 7922
+ 1 7838
= 7839 7924
refl 7836
law 7926
subst 7925 7550 7540 7555 7927
subst 7840 7841 7811 7923 7928
* 7661 1
+ 59 7882
= 7930 7931
spec 79 7656 6588
spec 7932 7207 7933
subst 7809 7836 7811 7929 7934
subst 7809 7811 7666 7834 7935
refl 7806
law 7937
subst 7808 7800 7666 7936 7938
+ 1 7803
= 7804 7940
= 7802 1
* 51 7144
+ 221 7943
* 51 7167
+ 1730 7945
= 7946 1
+ 5 7943
+ 17 7945
= 7949 25
spec 56 7144 1075
refl 7948
law 7952
subst 7950 7943 7144 7951 7953
+ 1 7945
= 7946 7955
spec 56 5 1075
refl 7944
law 7958
subst 7956 221 5 7957 7959
subst 7947 7948 7207 7954 7960
* 51 25
+ 1730 55
= 7962 7963
* 51 8
+ 221 55
= 7965 7966
all 7967
spec 74 51 1075
spec 7968 5 7969
spec 7964 7144 7970
subst 7942 7944 7207 7961 7971
refl 7801
law 7973
subst 7941 7799 7207 7972 7974
subst 7805 7806 7667 7939 7975
* 7662 1
+ 55 7930
= 7977 7978
spec 6679 7657 6680
spec 7979 7207 7980
subst 7664 7801 7667 7976 7981
subst 7664 7667 7587 7798 7982
* 7658 524
* 7662 7138
= 7985 7977
refl 7984
law 7987
subst 7986 524 7207 7565 7988
* 1 7138
= 7139 7990
= 740 1
+ 7657 51
+ 7661 51
= 7994 1
+ 51 7656
+ 1 7996
+ 5 298
+ 51 8
= 7998 7999
spec 34 1 1075
spec 33 51 8001
spec 8000 7656 8002
+ 7656 51
+ 1 8004
+ 7660 51
+ 5 8006
= 8007 8
+ 7660 1
+ 1 7660
= 8009 8010
spec 15 7656 1075
spec 8011 51 8012
refl 8005
law 8014
subst 8008 8004 7996 8013 8015
+ 7661 1
+ 5 8009
= 8017 8018
spec 22 7656 6457
spec 8019 51 8020
subst 7995 8005 7997 8016 8021
subst 7995 7997 7658 8003 8022
s 7657
= 1 7994
+ 7657 0
s 8026
+ 7661 0
s 8028
= 8029 193
add0 7657
law 8031
refl 8027
law 8033
subst 8030 8026 7657 8032 8034
addS 7657 0
law 8036
subst 7995 8027 8024 8035 8037
refl 7993
law 8039
subst 8025 7993 8024 8038 8040
= 740 193
= 642 1
* 7308 1
* 6657 5
= 8045 1
+ 55 340
+ 221 1786
= 8048 1
+ 1 340
+ 5 1786
= 8051 8
spec 7559 1 7560
refl 8050
law 8054
subst 8052 340 7656 8053 8055
+ 1 1786
= 8048 8057
refl 8047
law 8059
subst 8058 55 1 1670 8060
subst 8049 8050 7657 8056 8061
* 6657 1
+ 55 976
= 8063 8064
spec 6679 112 6680
spec 8065 1 8066
subst 8046 8047 7657 8062 8067
= 642 64
refl 387
law 8070
subst 8069 382 7308 7533 8071
subst 8043 8044 7657 8068 8072
refl 523
law 8074
subst 8042 387 7657 8073 8075
subst 7992 8024 7993 8041 8076
subst 7992 7993 7658 8023 8077
refl 525
law 8079
subst 7991 523 7658 8078 8080
subst 7655 7984 7659 7989 8081
subst 7655 7659 7587 7983 8082
refl 526
law 8084
subst 7654 525 7587 8083 8085
subst 7141 7588 7154 7653 8086
subst 7141 7154 530 7583 8087
gen 8088
gen 8089
gen 8090
gen 8091
mp 535 7136 8092
intro 8093
imp 502 5855
all 8095
imp 8096 89
all 8097
imp 8098 89
imp 204 8099
all 8100
spec 8100 1 1075
mp 92 8102 1898
intro 8103
imp 386 5855
all 8105
imp 8106 89
all 8107
imp 8108 89
imp 319 8109
imp 8100 8110
all 8111
imp 1497 513
all 8113
imp 8114 89
all 8115
imp 8116 89
imp 97 8117
ind 8100
* 6 112
s 8120
* 8121 1
* 241 0
s 8123
= 8122 8124
imp 8125 89
all 8126
imp 8127 89
imp 1497 8128
all 8129
spec 8115 0 1075
mp 8130 8131 1525
intro 8132
intro 8133
mp 8118 8119 8134
spec 5056 5 5057
mp 102 8136 5059
mp 319 8137 1075
mp 204 1075 8138
= 7 292
imp 8140 89
all 8141
imp 8142 89
* 4532 17
s 8144
= 5865 8145
imp 8146 89
all 8147
imp 8148 89
imp 8143 8149
all 8150
imp 8151 89
all 8152
imp 8153 89
* 463 5
= 8155 6077
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
= 113 112
imp 8162 89
all 8163
imp 8164 89
* 593 5
= 8166 6088
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 2606 8173
imp 6016 8174
imp 4530 8175
imp 4523 8176
imp 4050 4580
imp 331 8178
all 8179
* 759 5
s 6113
= 8181 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 319 8189
imp 4661 8190
imp 8180 8191
imp 4576 8192
all 8193
= 298 598
imp 8195 89
all 8196
imp 8197 89
= 59 764
imp 8199 89
all 8200
imp 8201 89
imp 447 8202
imp 331 8203
all 8204
* 792 5
* 3729 1
s 8207
= 8206 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 319 8215
imp 458 8216
imp 8205 8217
imp 8198 8218
all 8219
all 8220
spec 479 112 1075
spec 8221 17 8222
spec 8194 17 8223
spec 8177 5 8224
mp 443 8225 1075
mp 454 8226 1075
spec 92 17 1075
mp 8165 8227 8228
mp 814 8229 1075
= 7 637
imp 8231 89
all 8232
imp 8233 89
* 6218 17
s 8235
= 6250 8236
imp 8237 89
all 8238
imp 8239 89
imp 8234 8240
all 8241
imp 8242 89
all 8243
imp 8244 89
= 7 863
imp 8246 89
all 8247
imp 8248 89
* 4805 1
* 4836 17
s 8251
= 8250 8252
imp 8253 89
all 8254
imp 8255 89
imp 8249 8256
all 8257
imp 8258 89
all 8259
imp 8260 89
* 127 8236
+ 8262 17
* 6218 8263
s 8264
= 6250 8265
imp 8266 89
all 8267
imp 8268 89
imp 8234 8269
all 8270
* 17 6077
+ 8272 1
spec 8259 8273 1075
* 792 1
= 8275 5
imp 8276 89
all 8277
imp 8278 89
s 6328
* 5914 8280
* 112 8280
+ 8282 5
* 4532 8283
s 8284
= 1 8265
* 6218 1
s 8287
* 127 8288
+ 8289 1
* 6218 8290
s 8291
* 6220 8288
= 8292 8293
* 4836 1
s 8295
* 5 8296
+ 8297 1
* 4836 8298
s 8299
* 4836 5
s 8301
* 8302 8296
= 8300 8303
all 8304
spec 490 4532 1075
spec 8305 112 8306
spec 8294 5 8307
refl 8285
law 8309
subst 8286 8285 8281 8308 8310
imp 2413 89
* 6220 8236
= 6250 8313
imp 8314 89
all 8315
imp 8316 89
* 4836 255
s 8318
= 8275 8319
imp 8320 89
all 8321
imp 8322 89
* 8319 5
= 8275 8324
imp 8325 89
all 8326
imp 8327 89
imp 8323 8328
= 6170 17
imp 8330 89
all 8331
imp 8332 89
= 6170 69
imp 8334 89
all 8335
imp 8336 89
imp 8333 8337
all 8338
* 193 591
s 8340
spec 351 8341 1075
spec 8339 5914 8342
spec 8329 8280 8343
= 8250 8319
imp 8345 89
all 8346
imp 8347 89
imp 6247 8348
spec 8349 1 1075
spec 210 1 1075
spec 209 127 8351
spec 217 1 1075
spec 216 127 8353
mp 8234 8354 1075
mp 3888 8352 8355
mp 8312 8356 1075
mp 1864 8350 8357
mp 6254 8344 8358
mp 8317 1075 8359
intro 8360
* 4836 112
s 8362
* 8319 8363
= 8250 8364
imp 8365 89
all 8366
imp 8367 89
subst 1879 1 127 1075 1881
* 863 764
s 8370
* 8371 1
= 8372 5
imp 8373 89
all 8374
imp 8375 89
* 8280 5914
= 1 8313
* 6220 1
* 1 6220
= 8379 8380
spec 66 5914 1075
spec 8381 8280 8382
refl 8281
law 8384
subst 8378 8281 8377 8383 8385
* 3699 1
= 8387 8236
imp 8388 89
all 8389
imp 8390 89
= 8372 8363
imp 8392 89
all 8393
imp 8394 89
* 8363 5
= 8372 8396
imp 8397 89
all 8398
imp 8399 89
imp 8395 8400
* 2090 797
s 8402
* 8403 1
= 8404 17
imp 8405 89
all 8406
imp 8407 89
= 8404 69
imp 8409 89
all 8410
imp 8411 89
imp 8408 8412
all 8413
spec 351 3670 1075
spec 8414 8280 8415
spec 8401 5914 8416
* 3670 17
= 8418 8280
spec 8389 17 1075
mp 8419 8420 1075
intro 8421
mp 8391 8417 8422
subst 8376 8377 8281 8386 8423
subst 8368 127 1 8369 8424
mp 8317 1075 8425
intro 8426
mp 8312 8361 8427
intro 8428
dne 8429
subst 8279 8281 8285 8311 8430
intro 8431
gen 8432
mp 8271 8274 8433
intro 8434
mp 8261 1075 8435
intro 8436
gen 8437
mp 8158 1075 8438
intro 8439
dne 8440
mp 8245 1075 8441
intro 8442
gen 8443
mp 8161 8230 8444
intro 8445
dne 8446
mp 8154 1075 8447
intro 8448
gen 8449
mp 8098 8139 8450
intro 8451
dne 8452
intro 8453
intro 8454
gen 8455
mp 8112 8135 8456
mp 8101 8104 8457
intro 8458
intro 8459
gen 8460
gen 8461
mp 522 8094 8462
intro 8463
s 148
* 17 8465
+ 8466 5
* 112 8467
s 8468
= 8469 1
* 17 17
* 5 8471
* 1 8472
+ 1294 2348
+ 8473 8474
+ 51 8475
s 432
* 8477 8465
= 1 8478
= 8478 1
+ 51 2348
+ 51 1294
* 8481 8482
+ 51 7144
+ 51 7142
* 8484 8485
= 8486 1
+ 8473 2348
+ 8482 8488
* 5 7147
+ 8490 7144
+ 8485 8491
= 8492 1
+ 1294 8488
+ 51 8494
+ 7142 8491
+ 51 8496
= 8497 298
+ 8490 1
+ 7142 8499
+ 7142 1
+ 8490 8501
= 8500 8502
+ 2734 8
+ 2734 1
+ 5 8505
= 8504 8506
all 8507
spec 34 1294 1075
spec 8508 8473 8509
spec 8503 2348 8510
refl 8495
law 8512
subst 8498 8494 8475 8511 8513
+ 8485 1
+ 51 8501
= 8515 8516
+ 6675 1
= 8518 7999
all 8519
spec 23 51 1075
spec 8520 1294 8521
spec 8517 8488 8522
subst 8493 8495 8476 8514 8523
* 51 8482
* 2348 8482
+ 8525 8526
* 51 8485
* 7144 8485
+ 8528 8529
= 8530 1
+ 8482 8526
+ 8485 8529
= 8533 8515
= 8529 1
+ 2348 8473
+ 7144 1
+ 1 7144
= 8537 8538
spec 15 2348 1075
spec 8539 8473 8540
* 2348 1294
+ 7460 8542
* 7144 51
* 7144 7142
+ 8544 8545
= 8546 1
+ 2348 8542
+ 7144 8545
= 8549 8537
= 8545 1
* 1 8471
* 5 8552
* 5 7146
* 17 8554
= 8555 1
* 64 8471
spec 7469 8471 7470
* 59 8471
* 69 7146
* 1 7146
= 8560 8561
= 70 1294
spec 66 5 1075
spec 8563 1 8564
refl 8559
law 8566
subst 8562 59 64 8565 8567
= 1 8560
* 148 1
* 112 59
= 8570 8571
all 8572
spec 86 5 1075
spec 8573 1 8574
spec 84 8471 8575
subst 8569 8559 8553 8576 8567
subst 8556 8559 8557 8568 8577
subst 8556 8557 8473 8558 8578
* 17 1294
* 5 8580
* 112 7142
* 17 8582
= 8583 70
= 8582 1
* 1294 17
* 7142 1
* 5 340
= 8587 8588
spec 85 17 2374
spec 8589 17 8590
* 70 17
* 148 112
= 8593 7656
= 340 7656
spec 66 17 1075
spec 8595 1 8596
refl 8592
law 8598
subst 8594 70 1294 8597 8599
= 1 8593
spec 7399 1 7400
spec 8572 17 8602
subst 8601 8592 8580 8603 8599
subst 8585 8592 8586 8600 8604
subst 8585 8586 8552 8591 8605
refl 8581
law 8607
subst 8584 8580 8552 8606 8608
* 17 340
= 7487 8610
spec 8573 17 8574
spec 8611 1294 8612
subst 8551 8581 8553 8609 8613
subst 8551 8553 8473 8579 8614
refl 8548
law 8616
subst 8550 8542 8473 8615 8617
+ 1 8545
= 8546 8619
spec 53 2348 1075
refl 8543
law 8622
subst 8620 7460 2348 8621 8623
subst 8547 8548 8536 8618 8624
* 7144 298
+ 8544 7487
= 8626 8627
* 7167 8
* 7167 5
+ 8630 7393
= 8629 8631
all 8632
spec 74 2348 1075
spec 8633 51 8634
spec 8628 1294 8635
subst 8535 8543 8536 8625 8636
subst 8535 8536 8488 8541 8637
refl 8532
law 8639
subst 8534 8526 8488 8638 8640
+ 1 8529
= 8530 8642
= 8528 1
* 51 51
* 51 1294
+ 8645 8646
* 51 7142
+ 8645 8648
= 8649 1
+ 51 8646
+ 51 8648
= 8652 298
spec 56 1294 1075
refl 8651
law 8655
subst 8653 8646 1294 8654 8656
+ 1 8648
= 8649 8658
spec 56 51 1075
refl 8647
law 8661
subst 8659 8645 51 8660 8662
subst 8650 8651 8482 8657 8663
* 51 298
+ 8645 55
= 8665 8666
spec 7968 51 7969
spec 8667 1294 8668
subst 8644 8647 8482 8664 8669
refl 8527
law 8671
subst 8643 8525 8482 8670 8672
subst 8531 8532 8489 8641 8673
* 8484 1
+ 55 7487
= 8675 8676
spec 6679 2348 6680
spec 8677 8482 8678
subst 8487 8527 8489 8674 8679
subst 8487 8489 8476 8524 8680
* 8481 481
* 8484 8465
= 8683 8675
= 8465 1
+ 1294 51
+ 1 7142
= 8501 8687
spec 15 1294 1075
spec 8688 51 8689
s 1294
+ 7142 51
= 1 8692
= 8692 1
+ 1294 0
s 8695
+ 7142 0
s 8697
= 8698 193
add0 1294
law 8700
refl 8696
law 8702
subst 8699 8695 1294 8701 8703
addS 1294 0
law 8705
subst 8694 8696 8691 8704 8706
refl 8686
law 8708
subst 8693 8686 8691 8707 8709
= 8465 193
refl 481
law 8712
subst 8711 70 1294 8597 8713
subst 8685 8691 8686 8710 8714
subst 8685 8686 8482 8690 8715
refl 8682
law 8717
subst 8684 481 8482 8716 8718
* 1 8465
= 8478 8720
= 8477 1
+ 2348 51
spec 8539 51 8540
s 2348
+ 7144 51
= 1 8726
= 8726 1
+ 2348 0
s 8729
+ 7144 0
s 8731
= 8732 193
add0 2348
law 8734
refl 8730
law 8736
subst 8733 8729 2348 8735 8737
addS 2348 0
law 8739
subst 8728 8730 8725 8738 8740
refl 8723
law 8742
subst 8727 8723 8725 8741 8743
= 8477 193
spec 8595 5 8596
refl 486
law 8747
subst 8745 69 2348 8746 8748
subst 8722 8725 8723 8744 8749
subst 8722 8723 8481 8724 8750
refl 487
law 8752
subst 8721 486 8481 8751 8753
subst 8480 8682 8483 8719 8754
subst 8480 8483 8476 8681 8755
subst 8479 487 8476 8756 8753
+ 8475 51
+ 7142 7144
+ 8490 8759
+ 8760 51
= 8761 1
+ 51 8474
+ 8473 8763
+ 8490 298
+ 51 8499
= 8765 8766
* 17 7170
+ 8768 8
+ 8768 1
+ 5 8770
= 8769 8771
all 8772
spec 34 8473 1075
spec 8773 51 8774
spec 8767 8474 8775
+ 8474 51
+ 8473 8777
+ 8759 51
+ 8490 8779
= 8780 8499
= 8779 1
+ 1294 8481
+ 7142 298
= 8784 8516
spec 8508 51 8509
spec 8785 2348 8786
+ 1294 8723
+ 7142 8726
= 8789 8501
refl 8788
law 8791
subst 8790 8723 8481 8724 8792
+ 8759 1
+ 7142 8537
= 8794 8795
+ 2734 5
+ 8797 1
= 8798 8504
all 8799
spec 23 1294 1075
spec 8800 2348 8801
spec 8796 51 8802
subst 8782 8788 8783 8793 8803
subst 8782 8783 8763 8787 8804
refl 8778
law 8806
subst 8781 8777 8763 8805 8807
+ 8760 1
+ 8490 8794
= 8809 8810
+ 8768 5
+ 8812 1
= 8813 8769
all 8814
spec 23 8473 1075
spec 8815 8474 8816
spec 8811 51 8817
subst 8762 8778 8764 8808 8818
subst 8762 8764 8476 8776 8819
s 8475
= 1 8761
+ 8475 0
s 8823
+ 8760 0
s 8825
= 8826 193
add0 8475
law 8828
refl 8824
law 8830
subst 8827 8823 8475 8829 8831
addS 8475 0
law 8833
subst 8762 8824 8821 8832 8834
refl 8758
law 8836
subst 8822 8758 8821 8835 8837
= 8469 193
= 8468 1
* 1 2348
+ 8841 5
+ 1 8842
* 17 8843
* 5 7144
+ 8845 17
+ 5 8846
* 112 8847
= 8848 1
* 17 8842
+ 70 8850
* 112 8846
+ 148 8852
= 8853 1
+ 1294 8850
+ 7142 8852
= 8856 8501
= 8852 1
* 17 8841
+ 8859 69
* 112 8845
+ 8861 432
= 8862 1
+ 8473 69
+ 8490 432
= 8865 8499
refl 8864
law 8867
subst 8866 69 2348 8746 8868
+ 1 432
= 8862 8870
= 8861 1
* 17 2348
* 1 8873
* 5 7856
= 8875 59
= 7856 1
* 2348 17
spec 8611 17 8612
* 69 17
= 7862 7656
refl 8880
law 8882
subst 8881 69 2348 8746 8883
= 1 7862
* 432 1
* 112 70
= 8886 8887
spec 7399 5 7400
spec 8888 17 8889
subst 8885 8880 8873 8890 8883
subst 8877 8880 8878 8884 8891
subst 8877 8878 8472 8879 8892
refl 8874
law 8894
subst 8876 8873 8472 8893 8895
* 1294 2348
spec 8589 2348 8590
* 70 2348
* 148 7144
= 8900 7145
refl 8899
law 8902
subst 8901 70 1294 8597 8903
= 1 8900
spec 8572 2348 8602
subst 8905 8899 8859 8906 8903
subst 8872 8899 8897 8904 8907
subst 8872 8897 8874 8898 8908
subst 8872 8874 8473 8896 8909
refl 8860
law 8911
subst 8871 8859 8473 8910 8912
subst 8863 8864 8488 8869 8913
+ 8845 1
* 112 8915
+ 8861 340
= 8916 8917
spec 7366 8841 7367
spec 8918 5 8919
subst 8858 8860 8488 8914 8920
refl 8855
law 8922
subst 8857 8850 8488 8921 8923
+ 1 8852
= 8853 8925
refl 8851
law 8927
subst 8926 70 1294 8597 8928
subst 8854 8855 8494 8924 8929
spec 7366 1 7367
spec 6524 8842 8931
subst 8849 8851 8494 8930 8932
subst 8849 8494 8475 8511 8933
= 8468 340
= 8467 1
+ 8842 1
+ 8846 5
= 8938 1
+ 8841 13
+ 8845 8
+ 5 8915
= 8941 8942
* 17 7167
+ 8944 8
+ 8944 1
+ 5 8946
= 8945 8947
all 8948
spec 34 8841 1075
spec 8949 1 8950
spec 8943 5 8951
+ 8841 8
+ 8845 18
= 8954 8915
refl 8953
law 8956
subst 8955 8 13 6723 8957
+ 8846 1
+ 8845 25
= 8959 8960
+ 8944 5
+ 8962 1
= 8963 8945
all 8964
spec 23 8841 1075
spec 8965 5 8966
spec 8961 1 8967
subst 8939 8953 8940 8958 8968
subst 8939 8940 8843 8952 8969
= 8467 13
= 8466 1
* 5 8482
* 17 8485
= 8974 1
+ 5 8841
spec 5828 8841 5829
* 5 1294
+ 6508 8978
* 17 7142
+ 6511 8980
= 8981 1
+ 5 8978
+ 17 8980
= 8984 25
= 8980 1
* 64 17
spec 7469 17 7470
* 59 17
* 69 112
= 8990 7656
refl 8989
law 8992
subst 8991 59 64 8565 8993
= 1 8990
spec 84 17 8575
subst 8995 8989 8978 8996 8993
subst 8986 8989 8987 8994 8997
subst 8986 8987 8841 8988 8998
refl 8983
law 9000
subst 8985 8978 8841 8999 9001
+ 1 8980
= 8981 9003
refl 8979
law 9005
subst 9004 6508 5 6534 9006
subst 8982 8983 8976 9002 9007
spec 6541 1294 6542
subst 8975 8979 8976 9008 9009
subst 8975 8976 8842 8977 9010
= 8466 70
refl 482
law 9013
subst 9012 481 8482 8716 9014
subst 8972 8973 8842 9011 9015
refl 483
law 9017
subst 8971 482 8842 9016 9018
subst 8936 8937 8843 8970 9019
refl 484
law 9021
subst 8935 483 8843 9020 9022
subst 8840 8844 8475 8934 9023
refl 485
law 9025
subst 8839 484 8475 9024 9026
subst 8470 8821 8758 8838 9027
subst 8470 8758 8476 8820 9028
subst 8470 8476 487 8757 9029
gen 9030
gen 9031
gen 9032
mp 491 8464 9033
intro 9034
* 3010 5
* 3670 1
s 9037
= 9036 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
= 58 255
imp 9046 89
all 9047
spec 4529 193 1075
spec 326 1 1075
mp 326 9049 9050
= 113 127
imp 9052 89
all 9053
imp 9054 89
imp 709 186
imp 4364 9056
spec 1514 17 1515
spec 9057 112 9058
+ 193 5
= 9060 17
spec 500 5 1075
+ 6 17
= 9063 1
+ 51 13
+ 168 5
= 1 9066
= 9066 1
+ 51 17
+ 9069 5
= 9070 1
+ 51 18
= 9072 298
refl 7999
law 9074
subst 9073 8 13 6723 9075
+ 9069 1
+ 51 25
= 9077 9078
spec 8520 5 8521
spec 9079 1 9080
subst 9071 7999 9065 9076 9081
= 9066 13
= 168 1
spec 5828 51 5829
+ 17 51
= 1 9086
= 9086 1
+ 17 0
s 9089
= 9090 193
add0 5
law 9092
refl 1762
law 9094
subst 9091 1761 5 9093 9095
addS 5 0
law 9097
subst 9088 1762 6 9096 9098
refl 1756
law 9100
subst 9087 1756 6 9099 9101
subst 9084 1756 6675 9085 9102
refl 7
law 9104
subst 9083 6 6675 9103 9105
subst 9068 8518 9065 9082 9106
subst 9067 7 9065 9107 9105
+ 298 5
spec 8520 1 8521
spec 8519 5 9110
= 9063 42
refl 9060
law 9113
subst 9112 193 298 1782 9114
subst 9064 9109 9065 9111 9115
subst 9064 9065 7 9108 9116
subst 9064 7 17 1075 9117
mp 9061 9062 9118
intro 9119
mp 502 9059 9120
mp 9055 9121 1075
mp 2606 9051 9122
* 4683 5
s 8387
= 9124 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
* 3010 1
* 3009 3009
* 3009 9134
s 9135
= 9133 9136
imp 9137 89
all 9138
= 298 3009
imp 9140 89
all 9141
imp 9142 89
spec 430 459 1075
= 298 642
imp 9145 89
all 9146
imp 9147 89
imp 331 9148
imp 6024 9149
spec 338 168 1075
spec 9150 255 9151
mp 6020 9152 6055
mp 4576 9153 1075
mp 9143 9144 9154
* 637 764
s 9156
* 9157 5
s 8372
= 9158 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
* 292 17
* 292 4682
* 9167 9168
+ 9169 5
* 4683 9170
= 9171 9125
imp 9172 89
all 9173
imp 9174 89
* 382 5
* 382 3009
* 9176 9177
+ 9178 1
spec 9164 9179 1075
* 3010 9179
* 3670 9178
s 9182
= 9181 9183
spec 9173 9178 1075
= 9171 1
* 3010 9178
+ 9187 9133
* 4683 9169
+ 9189 9124
= 9190 1
+ 9187 9136
* 4682 4682
* 4682 9193
s 9194
+ 9189 9195
= 9196 1
* 592 9178
s 9198
+ 9187 9199
* 3583 9169
s 9201
+ 9189 9202
= 9203 1
+ 3010 592
* 9205 9178
s 9206
+ 4683 3583
* 9208 9169
s 9209
* 1 9169
s 9211
= 9210 9212
= 1 3699
= 3699 1
+ 382 168
* 9216 591
s 9217
+ 292 382
* 9219 598
s 9220
= 9221 1
+ 3009 592
s 9223
= 1 9208
+ 4683 1
+ 4682 1
s 9227
= 9226 9228
spec 11 3009 1075
spec 9229 592 9230
refl 9205
law 9232
subst 9225 9205 9224 9231 9233
= 9221 193
* 9219 1
+ 645 387
= 9236 9237
+ 637 5
* 9239 1
+ 5288 59
= 9240 9241
all 9242
spec 80 382 1075
spec 9243 168 9244
spec 9238 591 9245
refl 9218
law 9247
subst 9235 9217 9223 9246 9248
subst 9222 9224 9205 9234 9249
s 2364
= 3699 9251
+ 382 17
s 9253
= 1 9219
addS 382 17
law 9256
refl 9216
law 9258
subst 9255 9216 9254 9257 9259
= 637 193
+ 292 112
= 1 9262
refl 9253
law 9264
subst 9263 9253 127 1075 9265
refl 292
law 9267
subst 9261 127 9253 9266 9268
subst 6686 9254 9216 9260 9269
refl 3670
law 9271
subst 9252 292 9216 9270 9272
subst 9215 9218 9205 9250 9273
subst 9214 3670 9205 9274 9272
refl 9207
law 9276
subst 9213 9205 3670 9275 9277
+ 9187 9198
s 9279
+ 9189 9201
s 9281
= 9282 193
= 1 9209
* 9208 1
* 4683 1
* 3583 1
+ 9286 9287
= 9285 9288
+ 9157 5
* 9290 1
* 9157 1
+ 9292 59
= 9291 9293
all 9294
spec 80 3010 1075
spec 9295 592 9296
spec 9289 9178 9297
refl 9206
law 9299
subst 9284 9206 9279 9298 9300
refl 9280
law 9302
subst 9283 9279 9206 9301 9303
addS 9187 9198
law 9305
subst 9204 9280 9207 9304 9306
subst 9204 9207 9183 9278 9307
+ 9189 193
= 9196 9309
= 1 9201
= 9201 1
* 168 9176
* 591 9177
* 9313 9314
* 598 9168
* 1 9316
= 9317 9194
* 382 9167
= 1 9319
= 9319 1
* 168 5
* 382 9322
* 382 17
* 292 9324
= 9325 645
refl 9323
law 9327
subst 9326 9322 591 1075 9328
+ 8845 7142
+ 2348 9330
+ 5 9331
= 1 9325
= 9325 1
+ 5 2348
* 7308 9335
* 6657 7149
= 9337 1
+ 9335 9330
+ 7149 1
+ 17 8537
= 9340 9341
spec 6414 2348 6415
spec 9342 9330 9343
* 51 9335
* 112 9335
+ 9345 9346
* 51 7149
* 127 7149
+ 9348 9349
= 9350 1
+ 9335 9346
+ 7149 9349
= 9353 9340
= 9349 1
+ 7142 8845
+ 1 2734
= 8505 9357
spec 15 7142 1075
spec 9358 8845 9359
* 112 2348
+ 148 9361
* 127 7144
+ 146 9363
= 9364 1
+ 7142 9361
+ 2734 9363
= 9367 8505
= 9363 1
* 5 432
* 17 7137
= 9371 70
refl 9370
law 9373
subst 9372 432 7144 7561 9374
* 7142 17
* 2734 1
* 17 976
= 9377 9378
spec 8573 112 8574
spec 9379 17 9380
* 148 17
* 146 112
= 9383 7656
refl 9382
law 9385
subst 9384 148 7142 7897 9386
= 1 9383
* 146 1
* 127 70
= 9389 9390
spec 7872 5 7873
spec 9391 17 9392
subst 9388 9382 9361 9393 9386
subst 9369 9382 9376 9387 9394
subst 9369 9376 9370 9381 9395
subst 9369 9370 8845 9375 9396
refl 9366
law 9398
subst 9368 9361 8845 9397 9399
+ 1 9363
= 9364 9401
refl 9362
law 9403
subst 9402 148 7142 7897 9404
subst 9365 9366 9356 9400 9405
* 127 25
+ 146 976
= 9407 9408
* 255 8
+ 1825 1052
= 9410 9411
all 9412
spec 74 112 1075
spec 9413 5 9414
spec 9409 2348 9415
subst 9355 9362 9356 9406 9416
subst 9355 9356 9330 9360 9417
refl 9352
law 9419
subst 9354 9346 9330 9418 9420
+ 1 9349
= 9350 9422
= 9348 1
* 51 2348
+ 221 9425
+ 1730 7943
= 9427 1
+ 5 9425
+ 17 7943
= 9430 25
spec 56 2348 1075
refl 9429
law 9433
subst 9431 9425 2348 9432 9434
+ 1 7943
= 9427 9436
refl 9426
law 9438
subst 9437 221 5 7957 9439
subst 9428 9429 9335 9435 9440
spec 7964 2348 7970
subst 9424 9426 9335 9441 9442
refl 9347
law 9444
subst 9423 9345 9335 9443 9445
subst 9351 9352 9339 9421 9446
spec 8065 9335 8066
subst 9338 9347 9339 9447 9448
subst 9338 9339 9332 9344 9449
* 7308 9322
* 6657 9324
= 9452 8063
= 9324 1
* 9069 5
* 7308 17
= 9456 1
+ 221 69
+ 1730 432
= 9459 1
+ 5 69
+ 17 432
= 9462 25
refl 9461
law 9464
subst 9463 69 2348 8746 9465
= 9459 8870
refl 9458
law 9468
subst 9467 221 5 7957 9469
subst 9460 9461 9335 9466 9470
= 8044 8047
spec 6679 17 6680
spec 9472 5 9473
subst 9457 9458 9335 9471 9474
= 9324 1294
= 382 1
spec 4167 51 4168
= 1 7515
= 7515 1
= 7520 193
add0 17
law 9482
refl 9090
law 9484
subst 9481 9089 17 9483 9485
addS 17 0
law 9487
subst 9480 9090 168 9486 9488
refl 9086
law 9490
subst 9479 9086 168 9489 9491
subst 9477 9086 9069 9478 9492
refl 9322
law 9494
subst 9476 168 9069 9493 9495
subst 9454 9455 9335 9475 9496
refl 9451
law 9498
subst 9453 9322 9335 9497 9499
* 1 9324
= 9325 9501
subst 9502 382 7308 7533 9328
subst 9334 9451 9336 9500 9503
subst 9334 9336 9332 9450 9504
subst 9333 9323 9332 9505 9328
+ 5 7142
* 9069 9507
+ 17 2734
* 7308 9509
= 9510 1
+ 2348 8845
+ 9507 9512
+ 7144 8944
+ 9509 9514
= 9515 1
+ 7142 9512
+ 5 9517
+ 2734 9514
+ 17 9519
= 9520 25
= 9519 1
+ 2348 9356
+ 2734 8944
+ 7144 9524
= 9525 8537
refl 9523
law 9527
subst 9526 9356 9330 9360 9528
+ 2734 8537
+ 7144 8505
= 9530 9531
+ 871 8
+ 871 1
+ 5 9534
= 9533 9535
all 9536
spec 34 7142 1075
spec 9537 2348 9538
spec 9532 8845 9539
subst 9522 9523 9331 9529 9540
refl 9518
law 9542
subst 9521 9517 9331 9541 9543
+ 9509 1
+ 17 8505
= 9545 9546
spec 6414 7142 6415
spec 9547 9512 9548
subst 9516 9518 9332 9544 9549
* 51 9507
* 17 9507
+ 9551 9552
* 51 9509
* 112 9509
+ 9554 9555
= 9556 1
+ 9507 9552
+ 9509 9555
= 9559 9545
= 9555 1
+ 69 8980
* 112 2734
+ 432 9563
= 9564 1
+ 2348 8980
+ 7144 9563
= 9567 8537
= 9563 1
* 2348 112
spec 8611 112 8612
* 432 127
= 9572 7009
refl 8990
law 9574
subst 9573 69 2348 8746 9575
= 1 9572
spec 8888 112 8889
subst 9577 8990 8980 9578 9575
subst 9569 8990 9570 9576 9579
subst 9569 9570 8845 9571 9580
refl 9566
law 9582
subst 9568 8980 8845 9581 9583
+ 1 9563
= 9564 9585
refl 9562
law 9587
subst 9586 69 2348 8746 9588
subst 9565 9566 9512 9584 9589
* 112 25
+ 432 340
= 9591 9592
spec 7366 5 7367
spec 9593 7142 9594
subst 9561 9562 9512 9590 9595
refl 9558
law 9597
subst 9560 9552 9512 9596 9598
+ 1 9555
= 9556 9600
= 9554 1
+ 221 8648
* 51 2734
+ 1730 9604
= 9605 1
+ 5 8648
+ 17 9604
= 9608 25
spec 56 7142 1075
refl 9607
law 9611
subst 9609 8648 7142 9610 9612
+ 1 9604
= 9605 9614
refl 9603
law 9616
subst 9615 221 5 7957 9617
subst 9606 9607 9507 9613 9618
spec 7964 7142 7970
subst 9602 9603 9507 9619 9620
refl 9553
law 9622
subst 9601 9551 9507 9621 9623
subst 9557 9558 9513 9599 9624
spec 9472 9507 9473
subst 9511 9553 9513 9625 9626
subst 9511 9513 9332 9550 9627
* 9069 9176
* 7308 9167
= 9630 8044
= 9167 1
* 7308 5
* 6657 17
= 9634 1
+ 221 148
+ 1730 146
= 9637 1
+ 5 148
+ 17 146
= 9640 25
refl 9639
law 9642
subst 9641 148 7142 7897 9643
+ 1 146
= 9637 9645
refl 9636
law 9647
subst 9646 221 5 7957 9648
subst 9638 9639 9507 9644 9649
spec 8065 5 8066
subst 9635 9636 9507 9650 9651
= 9167 1294
refl 9176
law 9654
subst 9653 382 7308 7533 9655
subst 9632 9633 9507 9652 9656
refl 9629
law 9658
subst 9631 9176 9507 9657 9659
* 1 9167
= 9319 9661
refl 9313
law 9663
subst 9662 168 9069 9493 9664
subst 9321 9629 9508 9660 9665
subst 9321 9508 9332 9628 9666
subst 9321 9332 9323 9506 9667
subst 9321 9323 3009 9329 9668
subst 9320 9313 3009 9669 9664
* 4682 1
= 9671 9194
= 1 9316
= 9316 1
* 591 382
* 9675 3009
* 598 292
* 9677 4682
* 1 4682
= 9678 9679
spec 2365 382 2366
refl 9676
law 9682
subst 9680 9675 3009 9681 9683
= 1 9678
* 9677 1
* 598 645
= 9686 9687
spec 2393 382 2394
spec 9688 3009 9689
subst 9685 9676 9314 9690 9683
subst 9674 9676 9134 9684 9691
refl 9314
law 9693
subst 9673 9314 9134 9692 9694
refl 9135
law 9696
subst 9672 9134 9314 9695 9697
subst 9318 3009 9313 9670 9698
* 9167 1
* 3583 9700
* 9319 1251
= 9701 9702
* 3629 59
* 642 1982
= 9704 9705
all 9706
* 5284 59
* 937 70
= 9708 9709
all 9710
all 9711
spec 438 168 1075
spec 9712 591 9713
spec 9707 9176 9714
spec 9703 9177 9715
subst 9312 9315 9135 9699 9716
refl 9198
law 9718
subst 9311 9198 9135 9717 9719
refl 9192
law 9721
subst 9310 9135 9198 9720 9722
subst 9197 9200 9183 9308 9723
+ 9189 1
= 9190 9725
refl 9188
law 9727
subst 9726 9133 9136 1075 9728
subst 9191 9192 9183 9724 9729
+ 9169 1
* 4683 9731
+ 9189 9286
= 9732 9733
* 9157 8
+ 9158 9292
= 9735 9736
all 9737
spec 74 3010 1075
spec 9738 9178 9739
spec 9734 1 9740
subst 9186 9188 9183 9730 9741
mp 9184 9185 9742
intro 9743
mp 9175 9180 9744
intro 9745
mp 9166 1075 9746
intro 9747
gen 9748
mp 9139 9155 9749
intro 9750
dne 9751
mp 9132 1075 9752
intro 9753
gen 9754
mp 9048 9123 9755
intro 9756
dne 9757
mp 9045 1075 9758
intro 9759
gen 9760
mp 318 1075 9761
intro 9762
dne 9763
intro 9764
intro 9765
intro 9766
intro 9767
gen 9768
gen 9769
gen 9770
gen 9771
mp 480 9035 9772
intro 9773
* 7137 69
= 9775 1
* 112 83
* 112 69
* 127 9778
= 9779 1
* 112 7468
* 146 148
= 1 9782
spec 9391 70 9392
refl 434
law 9785
subst 9783 434 9781 9784 9786
= 9779 976
= 9778 1
* 17 148
= 1 9790
= 9790 1
= 9790 70
refl 7468
law 9794
subst 9793 70 1294 8597 9795
subst 9792 8978 8841 8999 9796
subst 9791 7468 8841 9797 9795
* 17 64
= 9361 1
* 1 69
= 9370 59
refl 9801
law 9803
subst 9802 69 2348 8746 9804
* 1294 5
spec 8589 5 8590
* 70 5
= 9382 1294
refl 9808
law 9810
subst 9809 70 1294 8597 9811
= 1 9382
spec 8572 5 8602
subst 9813 9808 9799 9814 9811
subst 9800 9808 9806 9812 9815
subst 9800 9806 9801 9807 9816
subst 9800 9801 8841 9805 9817
= 9778 340
refl 83
law 9820
subst 9819 59 64 8565 9821
subst 9789 9799 8841 9818 9822
subst 9789 8841 7468 9798 9823
refl 9777
law 9825
subst 9788 83 7468 9824 9826
subst 9780 9781 434 9787 9827
spec 7871 59 7874
subst 9776 9777 434 9828 9829
gen 9830
gen 9831
gen 9832
gen 9833
mp 439 9774 9834
intro 9835
spec 421 1 1075
mp 331 9837 1075
* 168 1
* 17 8471
s 9840
= 9839 9841
imp 9842 89
all 9843
imp 9844 89
s 59
* 6 9846
= 9847 425
spec 9843 9846 1075
s 64
* 193 9850
* 1 1
* 1 9852
s 9853
= 9851 9854
subst 3270 5 193 1075 3272
* 6 5
s 9857
* 3254 9858
= 9859 1
+ 9852 9853
+ 9852 9861
+ 9852 9862
+ 1 9863
+ 1 9864
+ 1 9865
+ 51 9866
+ 51 9867
* 193 193
* 193 9869
s 9870
* 6 6
* 6 9872
s 9873
= 1 9874
= 9874 1
+ 9867 51
+ 423 424
+ 423 9878
+ 423 9879
+ 5 9880
+ 5 9881
+ 5 9882
+ 51 9883
+ 9884 51
= 9885 1
+ 9866 51
+ 51 9887
+ 9883 51
+ 51 9889
= 9890 298
= 9889 1
+ 51 9865
+ 1 9893
spec 8000 9865 8002
+ 9865 51
+ 1 9896
+ 9882 51
+ 5 9898
= 9899 8
= 9898 1
+ 51 9864
+ 1 9902
spec 8000 9864 8002
+ 9864 51
+ 1 9905
+ 9881 51
+ 5 9907
= 9908 8
= 9907 1
+ 51 9863
+ 1 9911
spec 8000 9863 8002
+ 9863 51
+ 1 9914
+ 9880 51
+ 5 9916
= 9917 8
= 9916 1
+ 51 9862
+ 9852 9920
+ 423 298
+ 423 1
+ 51 9923
= 9922 9924
+ 8471 8
+ 8471 1
+ 5 9927
= 9926 9928
all 9929
spec 34 9852 1075
spec 9930 51 9931
spec 9925 9862 9932
+ 9862 51
+ 9852 9934
+ 9879 51
+ 423 9936
= 9937 9923
= 9936 1
+ 51 9861
+ 9852 9940
spec 9925 9861 9932
+ 9861 51
+ 9852 9943
+ 9878 51
+ 423 9945
= 9946 9923
= 9945 1
+ 51 9853
+ 9852 9949
spec 9925 9853 9932
+ 9853 51
+ 9852 9952
+ 424 51
+ 423 9954
= 9955 9923
+ 424 1
+ 1 424
= 9957 9958
spec 15 9853 1075
spec 9959 51 9960
refl 9953
law 9962
subst 9956 9952 9949 9961 9963
+ 9878 1
+ 423 9957
= 9965 9966
+ 8471 5
+ 9968 1
= 9969 9926
all 9970
spec 23 9852 1075
spec 9971 9853 9972
spec 9967 51 9973
subst 9948 9953 9950 9964 9974
subst 9948 9950 9940 9951 9975
refl 9944
law 9977
subst 9947 9943 9940 9976 9978
+ 9879 1
+ 423 9965
= 9980 9981
spec 9971 9861 9972
spec 9982 51 9983
subst 9939 9944 9941 9979 9984
subst 9939 9941 9920 9942 9985
refl 9935
law 9987
subst 9938 9934 9920 9986 9988
+ 9880 1
+ 423 9980
= 9990 9991
spec 9971 9862 9972
spec 9992 51 9993
subst 9919 9935 9921 9989 9994
subst 9919 9921 9911 9933 9995
refl 9915
law 9997
subst 9918 9914 9911 9996 9998
+ 9881 1
+ 5 9990
= 10000 10001
spec 22 9863 6457
spec 10002 51 10003
subst 9910 9915 9912 9999 10004
subst 9910 9912 9902 9913 10005
refl 9906
law 10007
subst 9909 9905 9902 10006 10008
+ 9882 1
+ 5 10000
= 10010 10011
spec 22 9864 6457
spec 10012 51 10013
subst 9901 9906 9903 10009 10014
subst 9901 9903 9893 9904 10015
refl 9897
law 10017
subst 9900 9896 9893 10016 10018
+ 9883 1
+ 5 10010
= 10020 10021
spec 22 9865 6457
spec 10022 51 10023
subst 9892 9897 9894 10019 10024
subst 9892 9894 9867 9895 10025
refl 9888
law 10027
subst 9891 9887 9867 10026 10028
+ 9884 1
+ 51 10020
= 10030 10031
spec 8520 9866 8521
spec 10032 51 10033
subst 9886 9888 9868 10029 10034
s 9867
= 1 9885
+ 9867 0
s 10038
+ 9884 0
s 10040
= 10041 193
add0 9867
law 10043
refl 10039
law 10045
subst 10042 10038 9867 10044 10046
addS 9867 0
law 10048
subst 9886 10039 10036 10047 10049
refl 9877
law 10051
subst 10037 9877 10036 10050 10052
= 9874 193
= 9873 1
+ 1 9852
+ 1 10056
+ 51 10057
* 298 10058
+ 5 423
+ 5 10060
+ 51 10061
* 6675 10062
= 10063 1
+ 1 9862
+ 10058 10065
+ 5 9879
+ 10062 10067
= 10068 1
+ 10057 10065
+ 51 10070
+ 10061 10067
+ 51 10072
= 10073 298
= 10072 1
+ 10056 10065
+ 1 10076
+ 10060 10067
+ 5 10078
= 10079 8
= 10078 1
+ 9852 10065
+ 1 10082
+ 423 10067
+ 5 10084
= 10085 8
+ 423 8
+ 5 9923
= 10087 10088
spec 9930 1 9931
spec 10089 9862 10090
refl 10083
law 10092
subst 10086 10082 9864 10091 10093
+ 10060 1
= 10095 10088
spec 22 9852 6457
spec 10096 10065 10097
subst 10081 10083 9865 10094 10098
refl 10077
law 10100
subst 10080 10076 9865 10099 10101
+ 10061 1
+ 5 10095
= 10103 10104
spec 22 10056 6457
spec 10105 10065 10106
subst 10075 10077 9866 10102 10107
refl 10071
law 10109
subst 10074 10070 9866 10108 10110
+ 10062 1
+ 51 10103
= 10112 10113
spec 8520 10057 8521
spec 10114 10065 10115
subst 10069 10071 9867 10111 10116
* 51 10058
* 1 10058
+ 10118 10119
* 51 10062
* 5 10062
+ 10121 10122
= 10123 1
+ 10058 10119
+ 10062 10122
= 10126 10112
= 10122 1
* 1 10057
+ 52 10129
* 5 10061
+ 6508 10131
= 10132 1
+ 1 10129
+ 5 10131
= 10135 8
= 10131 1
* 1 10056
+ 9852 10138
* 5 10060
+ 423 10140
= 10141 9923
* 5 8
+ 423 59
= 10143 10144
spec 73 1 6562
spec 10145 9852 10146
refl 10139
law 10148
subst 10142 10138 9861 10147 10149
spec 10145 10056 10146
subst 10137 10139 9862 10150 10151
refl 10134
law 10153
subst 10136 10129 9862 10152 10154
+ 1 10131
= 10132 10156
refl 10130
law 10158
subst 10157 52 1 6570 10159
subst 10133 10134 10065 10155 10160
spec 6577 10057 6578
subst 10128 10130 10065 10161 10162
refl 10125
law 10164
subst 10127 10119 10065 10163 10165
+ 1 10122
= 10123 10167
= 10121 1
* 51 10057
+ 8645 10170
* 51 10061
+ 8645 10172
= 10173 1
+ 51 10170
+ 51 10172
= 10176 298
= 10172 1
* 51 10056
+ 55 10179
* 51 10060
+ 221 10181
= 10182 1
+ 1 10179
+ 5 10181
= 10185 8
= 10181 1
* 51 9852
+ 55 10188
* 51 423
+ 221 10190
= 10191 1
+ 1 10188
+ 5 10190
= 10194 8
spec 56 9852 1075
refl 10193
law 10197
subst 10195 10188 9852 10196 10198
+ 1 10190
= 10191 10200
refl 10189
law 10202
subst 10201 55 1 1670 10203
subst 10192 10193 10056 10199 10204
spec 7968 1 7969
spec 7967 9852 10206
subst 10187 10189 10056 10205 10207
refl 10184
law 10209
subst 10186 10179 10056 10208 10210
+ 1 10181
= 10182 10212
refl 10180
law 10214
subst 10213 55 1 1670 10215
subst 10183 10184 10057 10211 10216
spec 7967 10056 10206
subst 10178 10180 10057 10217 10218
refl 10175
law 10220
subst 10177 10170 10057 10219 10221
+ 1 10172
= 10173 10223
refl 10171
law 10225
subst 10224 8645 51 8660 10226
subst 10174 10175 10058 10222 10227
spec 8667 10057 8668
subst 10169 10171 10058 10228 10229
refl 10120
law 10231
subst 10168 10118 10058 10230 10232
subst 10124 10125 10066 10166 10233
spec 6679 1 6680
spec 6678 10058 10235
subst 10064 10120 10066 10234 10236
subst 10064 10066 9867 10117 10237
* 298 9869
* 6675 9872
= 10240 6676
= 9872 1
* 298 298
* 6675 6675
= 10244 1
+ 298 10056
spec 8519 10056 9110
* 1 298
+ 8665 10248
* 51 6675
* 5 6675
+ 10250 10251
= 10252 1
+ 298 10248
+ 6675 10251
= 10255 8518
= 10251 1
+ 52 9852
+ 6508 423
+ 1 423
= 10259 10260
refl 10258
law 10262
subst 10261 52 1 6570 10263
spec 6577 1 6578
subst 10257 10258 10056 10264 10265
refl 10254
law 10267
subst 10256 10248 10056 10266 10268
+ 1 10251
= 10252 10270
= 10250 1
+ 8645 221
= 10273 1
+ 51 55
+ 51 221
= 10276 298
refl 10275
law 10278
subst 10277 55 1 1670 10279
+ 1 221
= 10273 10281
refl 8666
law 10283
subst 10282 8645 51 8660 10284
subst 10274 10275 298 10280 10285
spec 8667 1 8668
subst 10272 8666 298 10286 10287
refl 10249
law 10289
subst 10271 8665 298 10288 10290
subst 10253 10254 10246 10269 10291
spec 6678 298 10235
subst 10245 10249 10246 10292 10293
subst 10245 10246 10058 10247 10294
* 298 193
* 6675 6
= 10297 6676
refl 10296
law 10299
subst 10298 193 298 1782 10300
* 1 6
= 9872 10302
refl 9869
law 10304
subst 10303 193 298 1782 10305
subst 10242 10296 10243 10301 10306
subst 10242 10243 10058 10295 10307
refl 10239
law 10309
subst 10241 9869 10058 10308 10310
* 1 9872
= 9873 10312
refl 9870
law 10314
subst 10313 193 298 1782 10315
subst 10055 10239 10059 10311 10316
subst 10055 10059 9867 10238 10317
refl 9871
law 10319
subst 10054 9870 9867 10318 10320
subst 9876 10036 9877 10053 10321
subst 9876 9877 9868 10035 10322
subst 9875 9871 9868 10323 10320
+ 51 298
+ 51 10056
* 10325 10326
+ 51 6675
+ 51 10060
* 10328 10329
= 10330 1
+ 1 10065
+ 51 10332
+ 10326 10333
+ 5 10067
+ 51 10335
+ 10329 10336
= 10337 1
+ 10056 10333
+ 51 10339
+ 10060 10336
+ 51 10341
= 10342 298
= 10341 1
+ 9852 10333
+ 1 10345
+ 423 10336
+ 5 10347
= 10348 8
= 10347 1
+ 9852 10332
+ 51 10351
+ 423 10335
+ 51 10353
= 10354 298
= 10353 1
spec 10089 10065 10090
subst 10356 10083 9865 10094 10357
refl 10352
law 10359
subst 10355 10351 9865 10358 10360
spec 9925 10332 9932
subst 10350 10352 9893 10361 10362
refl 10346
law 10364
subst 10349 10345 9893 10363 10365
spec 10096 10333 10097
subst 10344 10346 9894 10366 10367
subst 10344 9894 9867 9895 10368
refl 10340
law 10370
subst 10343 10339 9867 10369 10371
+ 10329 1
+ 51 10095
= 10373 10374
spec 8520 10056 8521
spec 10375 10333 10376
subst 10338 10340 9868 10372 10377
* 51 10326
* 298 10326
+ 10379 10380
* 51 10329
* 6675 10329
+ 10382 10383
= 10384 1
+ 10326 10380
+ 10329 10383
= 10387 10373
= 10383 1
+ 1 9861
+ 10326 10390
+ 5 9878
+ 10329 10392
= 10393 1
+ 10056 10390
+ 51 10395
+ 10060 10392
+ 51 10397
= 10398 298
= 10397 1
+ 9852 10390
+ 1 10401
+ 423 10392
+ 5 10403
= 10404 8
spec 10089 9861 10090
refl 10402
law 10407
subst 10405 10401 10065 10406 10408
spec 10096 10390 10097
subst 10400 10402 10332 10409 10410
refl 10396
law 10412
subst 10399 10395 10332 10411 10413
spec 10375 10390 10376
subst 10394 10396 10333 10414 10415
* 1 10326
+ 10379 10417
* 5 10329
+ 10382 10419
= 10420 1
+ 10326 10417
+ 10329 10419
= 10423 10373
= 10419 1
+ 52 10138
+ 6508 10140
= 10427 1
+ 1 10138
+ 5 10140
= 10430 8
refl 10429
law 10432
subst 10431 10138 9861 10147 10433
+ 1 10140
= 10427 10435
refl 10426
law 10437
subst 10436 52 1 6570 10438
subst 10428 10429 10390 10434 10439
spec 6577 10056 6578
subst 10425 10426 10390 10440 10441
refl 10422
law 10443
subst 10424 10417 10390 10442 10444
+ 1 10419
= 10420 10446
= 10382 1
+ 8645 10179
+ 8645 10181
= 10450 1
+ 51 10179
+ 51 10181
= 10453 298
refl 10452
law 10455
subst 10454 10179 10056 10208 10456
= 10450 10212
refl 10449
law 10459
subst 10458 8645 51 8660 10460
subst 10451 10452 10326 10457 10461
spec 8667 10056 8668
subst 10448 10449 10326 10462 10463
refl 10418
law 10465
subst 10447 10379 10326 10464 10466
subst 10421 10422 10391 10445 10467
spec 6678 10326 10235
subst 10389 10418 10391 10468 10469
subst 10389 10391 10333 10416 10470
refl 10386
law 10472
subst 10388 10380 10333 10471 10473
+ 1 10383
= 10384 10475
refl 10381
law 10477
subst 10476 10379 10326 10464 10478
subst 10385 10386 10334 10474 10479
* 10328 1
+ 55 6676
= 10481 10482
spec 6679 298 6680
spec 10483 10326 10484
subst 10331 10381 10334 10480 10485
subst 10331 10334 9868 10378 10486
* 193 1
s 10488
* 10325 10489
* 10328 9858
= 10491 10481
= 9858 1
+ 10056 51
+ 10060 51
= 10495 1
+ 51 9852
+ 1 10497
spec 8000 9852 8002
+ 9852 51
+ 1 10500
+ 423 51
+ 5 10502
= 10503 8
= 9923 10260
spec 15 9852 1075
spec 10505 51 10506
refl 10501
law 10508
subst 10504 10500 10497 10507 10509
spec 10096 51 10097
subst 10496 10501 10498 10510 10511
subst 10496 10498 10326 10499 10512
s 10056
= 1 10495
+ 10056 0
s 10516
+ 10060 0
s 10518
= 10519 193
add0 10056
law 10521
refl 10517
law 10523
subst 10520 10516 10056 10522 10524
addS 10056 0
law 10526
subst 10496 10517 10514 10525 10527
refl 10494
law 10529
subst 10515 10494 10514 10528 10530
= 9858 193
= 9857 1
* 298 1
* 6675 5
= 10535 1
+ 55 9852
+ 221 423
= 10538 10260
refl 10537
law 10540
subst 10539 55 1 1670 10541
spec 6678 1 10235
subst 10536 10537 10056 10542 10543
= 9857 64
refl 10488
law 10546
subst 10545 193 298 1782 10547
subst 10533 10534 10056 10544 10548
refl 10489
law 10550
subst 10532 10488 10056 10549 10551
subst 10493 10514 10494 10531 10552
subst 10493 10494 10326 10513 10553
refl 10490
law 10555
subst 10492 10489 10326 10554 10556
* 1 9858
= 9859 10558
s 193
= 3254 1
+ 298 51
+ 6675 51
= 10563 1
+ 51 1753
+ 51 1756
= 10566 298
refl 10565
law 10568
subst 10567 1753 298 1755 10569
spec 8519 51 9110
subst 10564 10565 10325 10570 10571
s 298
= 1 10563
+ 298 0
s 10575
+ 6675 0
s 10577
= 10578 193
add0 298
law 10580
refl 10576
law 10582
subst 10579 10575 298 10581 10583
addS 298 0
law 10585
subst 10564 10576 10573 10584 10586
refl 10562
law 10588
subst 10574 10562 10573 10587 10589
= 3254 193
refl 10560
law 10592
subst 10591 193 298 1782 10593
subst 10561 10573 10562 10590 10594
subst 10561 10562 10325 10572 10595
* 10560 10489
refl 10597
law 10598
subst 10559 10560 10325 10596 10599
subst 9860 10490 10327 10557 10600
subst 9860 10327 9868 10487 10601
subst 9860 9868 9871 10324 10602
subst 9855 193 5 9856 10603
mp 9848 9849 10604
intro 10605
mp 9845 1075 10606
intro 10607
gen 10608
mp 196 9838 10609
intro 10610
dne 10611
intro 10612
gen 10613
mp 431 9836 10614
intro 10615
spec 198 1 1075
imp 331 1871
spec 189 0 1075
spec 10618 1 10619
mp 331 10620 1075
mp 1870 10621 1882
intro 10622
mp 192 10617 10623
intro 10624
gen 10625
mp 422 10616 10626
intro 10627
imp 409 89
all 10629
= 5077 17
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 690 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
* 193 5
spec 399 10641 1075
spec 10640 17 10642
imp 698 89
all 10644
imp 10645 89
spec 10644 1 1075
imp 5084 698
* 460 1
+ 10649 5
= 10650 591
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 2699 10655
imp 10656 89
imp 10657 2708
all 10658
= 402 598
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 245 10664
imp 10665 89
= 598 247
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 245 10671
imp 10672 89
imp 10666 10673
all 10674
all 10675
spec 413 112 1075
spec 10676 17 10677
spec 10659 5 10678
spec 10648 1 10679
mp 409 10680 1075
mp 254 10647 10681
intro 10682
mp 10646 1075 10683
intro 10684
gen 10685
mp 10630 10643 10686
intro 10687
dne 10688
gen 10689
gen 10690
gen 10691
mp 420 10628 10692
intro 10693
mp 408 1075 5223
intro 10695
dne 10696
mp 245 1075 10697
mp 406 1075 1075
intro 10699
intro 10700
mp 408 1075 10701
intro 10702
dne 10703
spec 543 1 1075
= 1 5236
subst 10706 402 127 1075 5247
subst 2411 402 247 5248 10707
mp 248 10705 10708
intro 10709
mp 545 1075 10710
intro 10711
gen 10712
mp 405 10704 10713
intro 10714
dne 10715
mp 251 10698 10716
intro 10717
intro 10718
gen 10719
gen 10720
gen 10721
gen 10722
mp 414 10694 10723
intro 10724
= 388 168
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 386 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 398 10735
all 10736
+ 9839 5
= 10738 0
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 1459 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
ind 398
+ 58 0
= 10750 0
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 326 10755
imp 10756 89
spec 10746 0 1075
mp 326 1075 9050
* 193 0
+ 10760 0
= 10761 0
spec 10752 0 1075
* 6 0
+ 10764 0
= 10765 1
mul0 193
law 10767
add0 10760
law 10769
subst 10766 10760 0 10768 10770
mp 10762 10763 10771
intro 10772
mp 10754 10759 10773
intro 10774
mp 10757 10758 10775
intro 10776
mp 10748 10749 10777
+ 645 5
= 10779 382
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 8143 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
mp 392 1075 1075
intro 10790
intro 10791
mp 394 1075 10792
intro 10793
dne 10794
+ 5288 5
= 10796 292
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 8234 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
= 6 382
imp 10807 89
= 2947 292
imp 10809 89
all 10810
imp 10811 89
+ 645 168
= 10813 382
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10812 10818
imp 10819 89
spec 10804 6 1075
imp 9084 89
= 2953 5
imp 10823 89
all 10824
imp 10825 89
imp 10822 10826
imp 1511 10827
spec 210 6 1075
spec 10828 382 10829
mp 4385 10830 1075
mp 10808 10831 1075
mp 10812 1075 10832
+ 387 6
= 10834 168
spec 10815 1 1075
+ 642 168
= 10837 1
s 388
s 5270
= 10840 193
refl 10839
law 10842
subst 10841 388 17 1075 10843
addS 387 5
law 10845
subst 10838 10839 168 10844 10846
mp 10835 10836 10847
intro 10848
mp 10817 10833 10849
intro 10850
mp 10820 10821 10851
intro 10852
mp 10806 1075 10853
intro 10854
+ 645 0
= 10856 382
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
imp 6024 10861
imp 10862 89
spec 10804 0 1075
spec 326 112 1075
mp 6024 1075 10865
* 382 193
+ 10867 0
= 10868 168
spec 10858 193 1075
+ 5717 0
= 10871 1
+ 387 382
= 5558 1
+ 64 1
+ 64 168
= 10875 10876
= 1 292
= 1 168
refl 6
law 10880
subst 10879 6 382 1075 10881
refl 382
law 10883
subst 10878 382 6 10882 10884
+ 58 6
refl 10886
law 10887
subst 10877 6 382 10885 10888
subst 10874 10834 168 10847 10889
mulS 382 1
law 10891
add0 10867
law 10893
subst 10872 10867 10873 10892 10894
subst 10872 10873 168 10890 10895
mp 10869 10870 10896
intro 10897
mp 10860 10866 10898
intro 10899
mp 10863 10864 10900
intro 10901
mp 10806 1075 10902
intro 10903
mp 10808 10855 10904
intro 10905
dne 10906
mp 10806 1075 10907
intro 10908
gen 10909
mp 391 10795 10910
intro 10911
dne 10912
intro 10913
mp 394 1075 5447
intro 10915
dne 10916
mp 386 10914 10917
mp 10789 1075 10918
intro 10919
gen 10920
mp 397 1075 10921
intro 10922
dne 10923
intro 10924
gen 10925
mp 10737 10778 10926
gen 10927
mp 400 10725 10928
intro 10929
= 8 382
imp 10931 89
all 10932
imp 10933 89
imp 10934 367
imp 331 10935
all 10936
imp 10937 371
imp 10938 89
imp 10939 89
imp 331 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 379 10945
all 10946
= 8 0
imp 10948 89
all 10949
imp 10950 89
imp 10951 367
imp 331 10952
all 10953
imp 10954 200
imp 10955 89
imp 10956 89
imp 331 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
ind 379
= 59 168
imp 10964 89
all 10965
imp 10966 89
imp 10951 10967
imp 331 10968
all 10969
imp 102 89
imp 10970 10971
imp 10972 89
imp 10973 89
imp 326 10974
imp 10975 89
spec 10960 193 1075
= 298 0
imp 10978 89
all 10979
imp 10980 89
spec 181 0 1075
imp 108 331
imp 302 10983
all 10984
spec 125 51 1075
spec 10985 1 10986
spec 10984 0 10987
mp 331 10988 1075
mp 10951 10989 1075
mp 10981 10982 10990
intro 10991
dne 10992
intro 10993
intro 10994
gen 10995
mp 10970 1075 10996
mp 102 10997 5059
intro 10998
mp 10973 10759 10999
intro 11000
mp 10976 10977 11001
intro 11002
mp 10962 10963 11003
= 8 292
imp 11005 89
all 11006
imp 11007 89
imp 11008 367
imp 331 11009
all 11010
imp 709 89
imp 11011 11012
imp 11013 89
imp 11014 89
imp 331 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
* 5 168
= 298 11021
imp 11022 89
all 11023
imp 11024 89
* 17 382
= 59 11026
imp 11027 89
all 11028
imp 11029 89
imp 10934 11030
imp 331 11031
all 11032
= 113 11021
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11033 11038
imp 11039 89
imp 11040 89
imp 11025 11041
imp 11042 89
spec 11018 10302 1075
= 298 168
imp 11045 89
all 11046
imp 11047 89
spec 338 1 1075
spec 337 6 11049
mp 331 11050 1075
spec 326 5 1075
mp 11048 11051 11052
mp 11025 1075 11053
imp 10879 89
= 70 112
imp 11056 89
all 11057
imp 11058 89
= 70 148
imp 11060 89
all 11061
imp 11062 89
imp 11059 11063
spec 351 1 1075
spec 350 5 11065
spec 11064 168 11066
imp 447 495
imp 331 11068
spec 11069 1 1075
mp 331 11070 1075
spec 216 17 8353
spec 209 168 8351
mp 10934 11073 1075
mp 11055 11074 1075
mp 386 11072 11075
mp 363 11071 11076
mp 367 11067 11077
mp 11030 1075 11078
intro 11079
= 64 11021
spec 11028 5 1075
= 1294 11026
subst 1879 1 168 1075 1881
* 1 382
= 387 11085
spec 66 168 1075
spec 11086 5 11087
subst 11083 168 1 11084 11088
mp 11081 11082 11089
intro 11090
mp 11030 1075 11091
intro 11092
mp 11055 11080 11093
intro 11094
dne 11095
intro 11096
intro 11097
gen 11098
mp 11033 1075 11099
= 8 11021
imp 11101 89
all 11102
imp 11103 89
spec 4159 1 4160
spec 5965 10302 11105
mp 121 11106 1075
spec 358 1 1075
spec 357 6 11108
mp 11048 11109 11052
mp 11104 11107 11110
mp 11037 11100 11111
intro 11112
mp 11040 11054 11113
intro 11114
mp 11043 11044 11115
intro 11116
intro 11117
mp 121 1075 1075
intro 11119
intro 11120
mp 372 1075 11121
intro 11122
dne 11123
mp 121 11118 11124
intro 11125
mp 370 1075 1075
intro 11127
intro 11128
mp 372 1075 11129
intro 11130
dne 11131
mp 370 11126 11132
intro 11133
mp 373 1075 1075
intro 11135
intro 11136
mp 375 1075 11137
intro 11138
dne 11139
mp 373 11134 11140
intro 11141
mp 375 1075 4342
intro 11143
dne 11144
mp 331 11142 11145
intro 11146
mp 376 11147 1075
mp 11020 1075 11148
intro 11149
gen 11150
mp 378 1075 11151
intro 11152
dne 11153
intro 11154
gen 11155
mp 10947 11004 11156
gen 11157
mp 381 10930 11158
intro 11159
+ 6511 1
= 11161 69
imp 11162 89
all 11163
imp 11164 89
= 25 6511
imp 11166 89
all 11167
imp 11168 89
= 113 7353
imp 11170 89
all 11171
imp 11172 89
+ 7353 1
= 11174 5
imp 11175 89
all 11176
imp 11177 89
imp 11178 121
imp 11173 11179
spec 5966 6508 5967
spec 11180 59 11181
= 5 6508
imp 1877 121
spec 110 5 1075
spec 11184 6508 11185
= 1 6511
refl 6508
law 11188
subst 11187 6508 5 6534 11189
mp 11183 11186 11190
mp 11169 11182 11191
= 11174 148
imp 11193 89
all 11194
imp 11195 89
imp 331 11196
imp 8165 11197
= 147 1786
imp 11199 89
all 11200
imp 11201 89
imp 108 11202
imp 6016 11203
all 11204
= 1006 112
imp 11206 89
all 11207
imp 11208 89
= 1801 148
imp 11210 89
all 11211
imp 11212 89
imp 108 11213
imp 11209 11214
all 11215
all 11216
spec 157 5 1075
spec 11217 5 11218
spec 11205 51 11219
spec 11198 1 11220
mp 4377 11221 4379
mp 331 11222 1075
mp 11165 11192 11223
intro 11224
gen 11225
gen 11226
mp 359 11160 11227
intro 11228
= 976 432
imp 11230 89
all 11231
imp 11232 89
* 112 64
= 11234 69
spec 11231 64 1075
* 127 2348
= 11237 1
* 340 5
* 1786 17
= 11240 1294
refl 11239
law 11242
subst 11241 340 17 1075 11243
= 1 11240
spec 7872 1 7873
spec 7398 5 11246
subst 11245 11239 11234 11247 11243
subst 11238 11239 69 11244 11248
mp 11235 11236 11249
intro 11250
mp 11233 1075 11251
intro 11252
gen 11253
mp 343 1075 11254
intro 11255
dne 11256
intro 11257
gen 11258
gen 11259
gen 11260
mp 352 11229 11261
intro 11262
+ 8645 1
= 11264 69
imp 11265 89
all 11266
imp 11267 89
= 298 8645
imp 11269 89
all 11270
imp 11271 89
= 11264 5
imp 11273 89
all 11274
imp 11275 89
imp 11276 331
imp 11272 11277
spec 10985 8645 10986
spec 11278 59 11279
= 51 8645
= 51 1
imp 11282 331
spec 110 51 1075
spec 11283 8645 11284
= 1 8645
refl 8645
law 11287
subst 11286 8645 51 8660 11288
mp 11281 11285 11289
mp 11272 11280 11290
= 11264 148
imp 11292 89
all 11293
imp 11294 89
imp 331 11295
imp 572 11296
= 6035 1786
imp 11298 89
all 11299
imp 11300 89
imp 108 11301
imp 443 11302
all 11303
spec 6050 5 6051
spec 11304 51 11305
spec 11297 1 11306
mp 302 11307 1075
mp 331 11308 1075
mp 11268 11291 11309
intro 11310
intro 11311
gen 11312
gen 11313
mp 339 11263 11314
intro 11315
imp 97 326
spec 175 0 1075
spec 11317 1 11318
mp 97 11319 1519
gen 11320
mp 327 11316 11321
intro 11322
imp 1879 89
spec 209 5 8351
imp 371 363
spec 206 5 1075
spec 11326 1 11327
mp 200 11328 1075
mp 204 11325 11329
spec 11184 1 11185
subst 1879 1 5 1075 1881
mp 104 11331 11332
mp 108 1075 11333
intro 11334
mp 11324 11330 11335
intro 11336
gen 11337
gen 11338
mp 322 11323 11339
intro 11340
+ 9167 1
= 11342 148
imp 11343 89
all 11344
imp 11345 89
= 304 9167
imp 11347 89
all 11348
imp 11349 89
* 255 112
s 11351
+ 11352 1
= 11353 4006
imp 11354 89
all 11355
imp 11356 89
+ 4006 1
= 11358 5
imp 11359 89
all 11360
imp 11361 89
= 11353 5
imp 11363 89
all 11364
imp 11365 89
imp 11362 11366
imp 11357 11367
* 591 127
s 11369
+ 11370 1
= 11371 17
imp 11372 89
all 11373
imp 11374 89
= 11371 5
imp 11376 89
all 11377
imp 11378 89
imp 108 11379
imp 11375 11380
all 11381
spec 125 8465 1075
spec 11382 9176 11383
spec 11368 70 11384
+ 146 51
+ 11386 1
= 11387 9167
imp 11388 89
all 11389
imp 11390 89
= 304 11386
imp 11392 89
all 11393
imp 11394 89
+ 11351 51
= 11353 11396
imp 11397 89
all 11398
imp 11399 89
+ 11396 1
= 11401 5
imp 11402 89
all 11403
imp 11404 89
imp 11405 11366
imp 11400 11406
+ 148 51
spec 11382 11408 11383
spec 11407 9176 11409
= 8465 11408
= 303 1
imp 11412 11366
spec 110 8465 1075
spec 11413 11408 11414
= 1 11386
= 11386 1
spec 9358 51 9359
= 11386 1753
refl 11408
law 11420
subst 11419 148 7142 7897 11421
subst 11417 8692 8485 11418 11422
subst 11416 11408 8485 11423 11421
s 7142
+ 2734 51
= 1 11426
= 11426 1
+ 2734 0
s 11429
= 11430 193
add0 7142
law 11432
refl 8698
law 11434
subst 11431 8697 7142 11433 11435
addS 7142 0
law 11437
subst 11428 8698 11425 11436 11438
refl 8692
law 11440
subst 11427 8692 11425 11439 11441
= 303 193
refl 8465
law 11444
subst 11443 148 7142 7897 11445
subst 11412 11425 8692 11442 11446
subst 11412 8692 8485 11418 11447
subst 11412 8485 11408 11424 11448
mp 11411 11415 11449
mp 11395 11410 11450
+ 146 17
+ 11452 1
= 11453 9167
imp 11454 89
all 11455
imp 11456 89
= 11387 11452
imp 11458 89
all 11459
imp 11460 89
+ 11351 112
= 11401 11462
imp 11463 89
all 11464
imp 11465 89
+ 11462 1
= 11467 5
imp 11468 89
all 11469
imp 11470 89
imp 11471 11405
imp 11466 11472
+ 11369 51
+ 11474 1
= 11475 17
imp 11476 89
all 11477
imp 11478 89
= 11475 5
imp 11480 89
all 11481
imp 11482 89
imp 108 11483
imp 11479 11484
all 11485
+ 148 5
spec 125 11408 1075
spec 11486 11487 11488
spec 11473 9176 11489
= 147 146
imp 11491 89
all 11492
imp 11493 89
+ 11351 1
= 11495 11351
imp 11496 89
all 11497
imp 11498 89
+ 11351 5
= 11401 11500
imp 11501 89
all 11502
imp 11503 89
imp 331 11504
imp 11499 11505
+ 11369 1
= 11507 11369
imp 11508 89
all 11509
imp 11510 89
+ 11369 17
+ 11512 1
+ 11369 5
= 11513 11514
imp 11515 89
all 11516
imp 11517 89
imp 108 11518
imp 11511 11519
all 11520
* 598 255
+ 11522 1
= 11523 112
imp 11524 89
all 11525
imp 11526 89
+ 11522 17
+ 11528 1
= 11529 135
imp 11530 89
all 11531
imp 11532 89
imp 108 11533
imp 11527 11534
all 11535
all 11536
spec 144 148 1075
spec 11537 148 11538
spec 11521 51 11539
spec 11506 5 11540
spec 92 148 1075
mp 11494 11541 11542
mp 302 11543 1075
mp 11461 11490 11544
= 11487 9176
= 11452 1
imp 11547 11471
spec 110 11487 1075
spec 11548 9176 11549
= 1 9167
subst 11551 9176 9507 9657 9655
+ 7142 5
spec 9358 5 9359
= 11452 42
refl 11487
law 11556
subst 11555 148 7142 7897 11557
subst 11547 11553 9507 11554 11558
subst 11547 9507 9176 11552 11559
mp 11546 11550 11560
mp 11457 11545 11561
mp 11391 11451 11562
mp 11350 11385 11563
= 3980 127
imp 11565 89
all 11566
imp 11567 89
= 11358 1786
imp 11569 89
all 11570
imp 11571 89
imp 121 11572
imp 11568 11573
= 4175 255
imp 11575 89
all 11576
imp 11577 89
= 5672 1825
imp 11579 89
all 11580
imp 11581 89
imp 108 11582
imp 11578 11583
all 11584
= 3305 112
imp 11586 89
all 11587
imp 11588 89
= 5752 148
imp 11590 89
all 11591
imp 11592 89
imp 108 11593
imp 11589 11594
all 11595
all 11596
spec 157 382 1075
spec 11597 17 11598
spec 11585 5 11599
spec 11574 1 11600
mp 297 11601 1075
mp 108 11602 1075
mp 11346 11564 11603
intro 11604
intro 11605
intro 11606
gen 11607
gen 11608
gen 11609
gen 11610
mp 315 11341 11611
intro 11612
= 51 228
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 226 11618
imp 11619 89
= 51 247
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 245 11625
imp 11626 89
s 7660
+ 11628 1
= 11629 261
imp 11630 89
all 11631
imp 11632 89
+ 266 7660
= 51 11634
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 11633 11639
imp 11640 89
imp 11627 11641
imp 239 11642
all 11643
all 11644
imp 11620 89
imp 11645 11646
imp 11647 89
imp 11648 89
imp 11620 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
spec 288 51 1075
s 8645
= 220 11656
imp 11657 89
all 11658
imp 11659 89
* 1 11656
+ 11661 51
= 51 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 11660 11667
imp 11668 89
* 168 51
s 11670
= 7 11671
imp 11672 89
all 11673
imp 11674 89
* 1 11671
+ 11676 5
= 51 11677
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
imp 11675 11682
imp 11683 89
+ 11425 1
* 259 51
s 11686
= 11685 11687
imp 11688 89
all 11689
imp 11690 89
* 1 11687
+ 11692 7142
= 51 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 11691 11698
imp 11699 89
imp 11684 11700
imp 239 11701
all 11702
all 11703
imp 11669 89
imp 11704 11705
imp 11706 89
imp 11707 89
imp 11669 11708
imp 11709 89
spec 11652 51 1075
+ 219 0
= 11712 11656
spec 11658 0 1075
= 11712 1
+ 51 51
= 1 11656
= 11656 1
= 1 11716
= 11716 1
+ 51 0
s 11721
= 11722 193
add0 51
law 11724
refl 11722
law 11726
subst 11723 11721 51 11725 11727
addS 51 0
law 11729
subst 11720 11722 219 11728 11730
refl 11716
law 11732
subst 11719 11716 219 11731 11733
= 11656 193
refl 11656
law 11736
subst 11735 8645 51 8660 11737
subst 11718 219 11716 11734 11738
subst 11717 11656 11716 11739 11737
+ 11716 0
add0 11716
law 11742
= 11712 1759
refl 11712
law 11745
subst 11744 219 11716 11734 11746
subst 11715 11741 11716 11743 11747
subst 11715 11716 11656 11740 11748
mp 11713 11714 11749
intro 11750
mp 11660 1075 11751
* 0 11656
+ 11753 51
= 51 11754
spec 11664 0 1075
= 1 11754
= 11754 1
+ 0 51
spec 3 51 1075
= 11754 1753
= 11753 1
* 0 11716
spec 49 11716 1075
= 11753 48
refl 11753
law 11766
subst 11765 11656 11716 11739 11767
subst 11762 11763 0 11764 11768
refl 11754
law 11770
subst 11761 11753 0 11769 11771
subst 11758 11759 51 11760 11772
subst 11757 11754 51 11773 11771
mp 11755 11756 11774
intro 11775
mp 11666 11752 11776
intro 11777
mp 11669 1075 11778
mp 11704 1075 4453
mp 11669 11780 11778
intro 11781
mp 11707 11779 11782
intro 11783
mp 11710 11711 11784
intro 11785
mp 11654 11655 11786
intro 11787
gen 11788
mp 291 11613 11789
intro 11790
+ 9086 1
= 11792 1756
imp 11793 89
all 11794
imp 11795 89
= 7232 18
imp 11797 89
all 11798
imp 11799 89
imp 11800 5963
all 11801
spec 166 5 1075
spec 11802 1 11803
spec 164 51 11804
= 169 1756
imp 11806 89
all 11807
imp 11808 89
= 11792 168
imp 11810 89
all 11811
imp 11812 89
+ 7515 1
= 11814 382
imp 11815 89
all 11816
imp 11817 89
= 11814 5
imp 11819 89
all 11820
imp 11821 89
imp 1511 11822
imp 11818 11823
+ 6687 1
= 11825 17
imp 11826 89
all 11827
imp 11828 89
= 11825 5
imp 11830 89
all 11831
imp 11832 89
imp 108 11833
imp 11829 11834
all 11835
spec 125 1756 1075
spec 11836 6 11837
spec 11824 1753 11838
= 1756 6
imp 9088 11822
spec 110 1756 1075
spec 11841 6 11842
subst 10879 6 6675 9103 10881
subst 9088 6675 6 11844 9085
mp 11840 11843 11845
mp 11813 11839 11846
= 7 1756
imp 11848 89
all 11849
imp 11850 89
= 739 168
imp 11852 89
all 11853
imp 11854 89
imp 186 1511
imp 11855 11856
spec 4440 193 4441
spec 11857 1753 11858
mp 173 11859 1075
= 193 1753
spec 1748 1753 1749
subst 1757 1753 298 1755 1773
subst 1747 298 1753 11863 1782
mp 11861 11862 11864
mp 11851 11860 11865
mp 11809 11847 11866
mp 11796 11805 11867
intro 11868
gen 11869
gen 11870
mp 218 11791 11871
intro 11872
spec 4440 1 4441
spec 1513 5 11874
spec 3241 1 3242
mp 108 11876 1075
mp 187 11877 1075
mp 186 11875 11878
mp 204 11879 1075
mp 4422 4423 11880
intro 11881
dne 11882
intro 11883
intro 11884
gen 11885
gen 11886
mp 215 11873 11887
intro 11888
mp 192 10617 1075
spec 295 1 1075
+ 292 5
= 11892 1
= 1 133
refl 135
law 11895
subst 11894 135 17 1075 11896
subst 6327 17 135 11897 6334
= 11892 128
+ 51 4166
+ 112 193
+ 127 6
= 1 11902
= 11902 1
+ 112 298
+ 127 6675
= 11906 1
+ 51 113
+ 51 3967
= 11909 298
spec 6912 1 6913
refl 11908
law 11912
subst 11910 113 4166 11911 11913
+ 127 298
+ 51 128
= 11915 11916
spec 6924 51 6925
spec 11917 1 11918
subst 11907 11908 11900 11914 11919
= 11902 128
refl 11901
law 11922
subst 11921 193 298 1782 11923
subst 11904 11905 11900 11920 11924
subst 11903 11901 11900 11925 11923
+ 7308 1
+ 6657 5
= 11928 1
+ 6657 1
= 11930 11916
spec 8520 112 8521
spec 11931 1 11932
subst 11929 11908 11900 11914 11933
= 11892 13
refl 739
law 11936
subst 11935 382 7308 7533 11937
subst 11893 11927 11900 11934 11938
subst 11893 11900 11901 11926 11939
subst 11899 193 5 9856 11940
subst 11893 135 17 11898 11941
mp 1504 11891 11942
intro 11943
mp 297 1075 11944
intro 11945
gen 11946
mp 196 11890 11947
intro 11948
dne 11949
mp 1507 1075 11950
intro 11951
= 112 1
= 112 113
= 1 7519
refl 9089
law 11956
subst 11955 9089 17 9483 11957
subst 11954 0 1 1882 11958
subst 11953 25 5 1075 11959
mp 37 1075 11960
intro 11961
dne 11962
mp 1507 1075 11963
intro 11964
mp 192 11952 11965
intro 11966
dne 11967
mp 1507 1075 11968
intro 11969
gen 11970
mp 107 1075 11971
intro 11972
dne 11973
intro 11974
intro 11975
gen 11976
gen 11977
mp 211 11889 11978
intro 11979
imp 186 89
= 8 168
imp 11982 89
all 11983
imp 11984 89
imp 11981 11985
all 11986
imp 206 11987
all 11988
imp 97 89
imp 11990 10951
all 11991
ind 206
mp 97 1075 1519
intro 11994
dne 11995
intro 11996
gen 11997
mp 11992 11993 11998
= 25 382
imp 12000 89
all 12001
imp 12002 89
spec 175 1 1075
spec 174 17 12004
imp 11012 447
spec 12006 1 1075
= 293 6
imp 12008 89
all 12009
imp 12010 89
imp 709 12011
spec 175 17 1075
spec 12012 1 12013
mp 121 12014 1075
subst 4437 193 5 9856 12015
mp 1507 1075 12016
intro 12017
mp 371 12007 12018
mp 363 12005 12019
subst 11008 193 5 9856 12020
mp 12003 1075 12021
intro 12022
gen 12023
mp 196 11890 12024
intro 12025
dne 12026
mp 11985 1075 12027
intro 12028
spec 97 6 1075
subst 10934 0 1 1882 12030
mp 11985 1075 12031
intro 12032
mp 192 12029 12033
intro 12034
dne 12035
intro 12036
gen 12037
intro 12038
gen 12039
mp 11989 11999 12040
mp 207 11980 12041
intro 12042
= 193 0
imp 12044 89
= 6 193
imp 12046 89
all 12047
imp 12048 89
imp 12045 12049
imp 198 12050
all 12051
imp 1537 89
= 0 193
imp 12054 89
all 12055
imp 12056 89
imp 12053 12057
ind 198
mp 1537 1075 1646
intro 12060
dne 12061
intro 12062
mp 12058 12059 12063
= 193 193
spec 12047 1 1075
refl 193
law 12067
mp 12065 12066 12068
intro 12069
intro 12070
intro 12071
gen 12072
mp 12052 12064 12073
mp 199 12043 12074
intro 12075
mp 186 11875 1075
spec 110 1 1075
spec 109 5 12078
subst 3270 5 1 1075 3272
mp 1879 12079 12080
mp 204 12077 12081
mp 4422 4423 12082
intro 12083
intro 12084
gen 12085
gen 12086
mp 190 12076 12087
intro 12088
nz 1
law 12090
+ 5 193
= 12092 1761
+ 1 6
= 12094 1759
= 6 0
imp 12095 12096
+ 1 168
= 12098 13
= 168 5
imp 12099 12100
all 12101
spec 46 193 1075
spec 12102 0 12103
spec 12097 5 12104
+ 17 6
= 12106 1
= 1 9089
refl 1761
law 12109
subst 12108 1761 5 9093 12110
subst 9068 5 1761 12111 1075
+ 17 6675
= 12113 1
+ 17 298
= 12115 9078
spec 6765 51 6766
spec 12116 1 12117
subst 12114 7999 9065 9076 12118
= 12106 25
refl 12092
law 12121
subst 12120 193 298 1782 12122
subst 12107 7998 9065 12119 12123
subst 12107 9065 7 9108 12124
subst 12107 7 1761 12112 12125
mp 12093 12105 12126
mp 12044 12091 12127
mp 89 1075 12128
intro 12129
gen 12130
mp 179 1075 12131
intro 12132
dne 12133
intro 12134
gen 12135
mp 182 12089 12136
intro 12137
spec 11853 1 1075
+ 382 5
= 12140 193
= 1 135
refl 25
law 12143
subst 12142 25 5 1075 12144
subst 3270 5 25 12145 3272
= 12140 1
+ 51 42
s 25
s 135
= 1 12150
= 12150 1
+ 42 51
+ 5 112
+ 12154 51
= 12155 1
+ 1 9069
spec 8000 17 8002
+ 1 9086
+ 5 7515
= 12160 8
refl 12159
law 12162
subst 12161 9086 9069 9478 12163
+ 12154 1
= 12165 6763
spec 22 17 6457
spec 12166 51 12167
subst 12156 12159 12157 12164 12168
subst 12156 12157 12148 12158 12169
s 42
= 1 12155
+ 42 0
s 12173
+ 12154 0
s 12175
= 12176 193
add0 42
law 12178
refl 12174
law 12180
subst 12177 12173 42 12179 12181
addS 42 0
law 12183
subst 12156 12174 12171 12182 12184
refl 12153
law 12186
subst 12172 12153 12171 12185 12187
= 12150 193
spec 4167 1 4168
refl 12149
law 12191
subst 12189 25 42 12190 12192
subst 12152 12171 12153 12188 12193
subst 12152 12153 12148 12170 12194
subst 12151 12149 12148 12195 12192
+ 7308 5
= 12197 1
+ 51 135
= 12199 298
refl 9078
law 12201
subst 12200 25 42 12190 12202
= 11927 11908
spec 8520 17 8521
spec 12204 1 12205
subst 12198 9078 12148 12203 12206
= 12140 13
refl 169
law 12209
subst 12208 168 9069 9493 12210
subst 12147 9077 12148 12207 12211
subst 12147 12148 12149 12196 12212
subst 12141 25 5 12146 12213
mp 170 12139 12214
intro 12215
mp 11855 1075 12216
intro 12217
gen 12218
mp 107 1075 12219
intro 12220
dne 12221
intro 12222
gen 12223
gen 12224
mp 176 12138 12225
intro 12226
spec 130 1 1075
+ 113 5
= 12229 18
= 7232 113
= 3967 112
imp 12231 12232
= 3824 8
= 3823 5
imp 12234 12235
all 12236
spec 40 113 1075
spec 12237 17 12238
spec 12233 5 12239
+ 3967 17
= 12241 1
+ 1 12154
+ 133 5
= 1 12244
= 12244 1
+ 17 127
+ 12247 5
= 12248 1
+ 5 4166
spec 32 112 6781
+ 17 3967
= 12252 25
refl 6763
law 12254
subst 12253 113 4166 11911 12255
+ 12247 1
+ 17 128
= 12257 12258
spec 6414 112 6415
spec 12259 1 12260
subst 12249 6763 12250 12256 12261
subst 12249 12250 12243 12251 12262
= 12244 13
spec 6912 5 6913
refl 159
law 12266
subst 12264 135 12154 12265 12267
subst 12246 12165 12243 12263 12268
subst 12245 159 12243 12269 12267
+ 4166 5
+ 5 127
+ 12272 17
= 12273 1
+ 1 135
+ 5 133
= 12276 8
refl 12275
law 12278
subst 12277 135 12154 12265 12279
+ 12272 1
= 12281 6933
spec 22 112 6457
spec 12282 5 12283
subst 12274 12275 12243 12280 12284
= 12241 42
refl 12229
law 12287
subst 12286 113 4166 11911 12288
subst 12242 12271 12243 12285 12289
subst 12242 12243 159 12270 12290
subst 12242 159 18 1075 12291
mp 12230 12240 12292
mp 114 12228 12293
intro 12294
mp 132 1075 12295
intro 12296
gen 12297
mp 162 1075 12298
intro 12299
dne 12300
intro 12301
gen 12302
gen 12303
gen 12304
mp 167 12227 12305
intro 12306
= 11495 146
imp 12308 89
all 12309
imp 12310 89
= 11507 11351
imp 12312 89
all 12313
imp 12314 89
+ 7142 976
+ 11351 12316
= 12317 146
spec 12313 12316 1075
+ 2734 64
+ 11369 12320
= 12321 7656
= 1 6296
refl 554
law 12324
subst 12323 554 127 1075 12325
subst 5238 127 554 12326 5240
* 6296 5
+ 2734 12328
+ 11369 12329
* 6296 1
= 12330 12331
= 1 3967
refl 113
law 12334
subst 12333 113 17 1075 12335
subst 6327 17 113 12336 6334
= 12330 1
+ 7142 871
+ 6340 12339
+ 64 12340
* 554 113
* 6296 3967
= 1 12343
= 12343 1
+ 5 255
* 12346 4166
+ 17 591
* 12348 12272
= 12349 1
+ 64 7142
+ 6340 871
+ 12351 12352
+ 2348 2734
+ 2357 2639
+ 12354 12355
= 12356 1
+ 7142 12352
+ 64 12358
+ 2734 12355
+ 2348 12360
= 12361 7183
+ 2734 6384
+ 2357 8505
= 12363 12364
spec 9537 6340 9538
spec 12365 871 12366
refl 12359
law 12368
subst 12362 12358 12340 12367 12369
+ 12354 1
+ 2348 8505
= 12371 12372
spec 7299 7142 7300
spec 12373 12352 12374
subst 12357 12359 12341 12370 12375
* 5 4166
* 255 4166
+ 12377 12378
* 17 12272
* 591 12272
+ 12380 12381
= 12382 1
+ 12351 12378
+ 12354 12381
= 12385 12371
= 12381 1
+ 1052 11351
+ 1833 11369
= 12389 1
+ 6340 11351
+ 2357 11369
= 12392 6384
spec 6997 112 6998
refl 12391
law 12395
subst 12393 11351 871 12394 12396
+ 1 11369
= 12389 12398
refl 12388
law 12400
subst 12399 1052 6340 6999 12401
subst 12390 12391 12352 12397 12402
* 591 8
+ 1833 1186
= 12404 12405
* 598 8
+ 2378 1251
= 12407 12408
all 12409
spec 74 255 1075
spec 12410 1 12411
spec 12406 112 12412
subst 12387 12388 12352 12403 12413
refl 12384
law 12415
subst 12386 12378 12352 12414 12416
+ 1 12381
= 12382 12418
= 12380 1
+ 59 7142
+ 69 2734
= 12422 9357
refl 12421
law 12424
subst 12423 59 64 8565 12425
spec 6525 1 6526
spec 72 112 12427
subst 12420 12421 12351 12426 12428
refl 12379
law 12430
subst 12419 12377 12351 12429 12431
subst 12383 12384 12353 12417 12432
* 12348 1
+ 70 1186
= 12434 12435
* 135 1
+ 340 59
= 12437 12438
all 12439
spec 80 5 1075
spec 12440 255 12441
spec 12436 4166 12442
subst 12350 12379 12353 12433 12443
subst 12350 12353 12341 12376 12444
* 12346 113
* 12348 3967
= 12447 12434
refl 12446
law 12449
subst 12448 113 4166 11911 12450
* 1 3967
= 12343 12452
spec 6619 5 6620
refl 12342
law 12455
subst 12453 554 12346 12454 12456
subst 12345 12446 12347 12451 12457
subst 12345 12347 12341 12445 12458
subst 12344 12342 12341 12459 12456
+ 6340 7142
+ 64 12461
+ 871 12462
+ 2357 2734
+ 2348 12464
+ 2639 12465
= 12466 1
+ 871 12461
+ 64 12468
+ 2639 12464
+ 2348 12470
= 12471 7183
= 12470 1
+ 871 7142
+ 6340 12474
+ 2639 2734
+ 2357 12476
= 12477 6384
+ 2639 1
+ 1 2639
= 12479 12480
spec 15 871 1075
spec 12481 7142 12482
refl 12475
law 12484
subst 12478 12474 12339 12483 12485
+ 2639 6384
+ 2357 12479
= 12487 12488
+ 2669 8
+ 2669 1
+ 5 12491
= 12490 12492
all 12493
spec 34 871 1075
spec 12494 6340 12495
spec 12489 7142 12496
subst 12473 12475 12340 12486 12497
refl 12469
law 12499
subst 12472 12468 12340 12498 12500
+ 2639 7183
+ 2348 12479
= 12502 12503
spec 12494 64 12495
spec 12504 12461 12505
subst 12467 12469 12341 12501 12506
* 554 1
+ 7142 12508
+ 871 12509
+ 2639 12329
= 12511 12479
= 12329 1
+ 64 6340
+ 7142 12514
+ 2348 2357
+ 2734 12516
= 12517 1
+ 7142 6340
+ 64 12519
+ 2734 2357
+ 2348 12521
= 12522 7183
spec 9358 6340 9359
refl 12520
law 12525
subst 12523 12519 12461 12524 12526
+ 2734 7183
= 12528 12372
spec 9537 64 9538
spec 12529 6340 12530
subst 12518 12520 12462 12527 12531
= 12329 8505
= 12328 1
* 12346 1
* 12348 5
= 12536 1
+ 59 1052
+ 69 1833
= 12539 1
+ 64 1052
+ 2348 1833
= 12542 7183
refl 12541
law 12544
subst 12543 1052 6340 6999 12545
= 12539 7003
refl 12538
law 12548
subst 12547 59 64 8565 12549
subst 12540 12541 12514 12546 12550
spec 12436 1 12442
subst 12537 12538 12514 12551 12552
= 12328 64
refl 12508
law 12555
subst 12554 554 12346 12454 12556
subst 12534 12535 12514 12553 12557
refl 12509
law 12559
subst 12533 12508 12514 12558 12560
subst 12513 12515 12462 12532 12561
refl 12510
law 12563
subst 12512 12509 12462 12562 12564
+ 1 12329
= 12330 12566
+ 11351 12509
refl 12568
law 12569
subst 12567 11351 871 12394 12570
subst 12338 12510 12463 12565 12571
subst 12338 12463 12341 12507 12572
subst 12338 12341 12342 12460 12573
subst 12332 113 17 12337 12574
subst 12322 554 127 12327 12575
mp 12318 12319 12576
intro 12577
mp 12315 1075 12578
intro 12579
gen 12580
mp 116 1075 12581
intro 12582
dne 12583
mp 12311 1075 12584
intro 12585
gen 12586
mp 131 1075 12587
intro 12588
dne 12589
intro 12590
intro 12591
gen 12592
gen 12593
gen 12594
gen 12595
mp 158 12307 12596
intro 12597
+ 255 112
+ 12599 1
= 12600 133
imp 12601 89
all 12602
imp 12603 89
+ 591 127
+ 12605 1
= 12606 12599
imp 12607 89
all 12608
imp 12609 89
+ 12599 8
= 12611 133
spec 12608 8 1075
+ 12605 18
= 12614 4166
+ 6296 1
= 12614 12616
= 12614 1
+ 112 255
+ 5 12619
+ 1 12620
+ 554 113
+ 6296 3967
= 1 12623
= 12623 1
+ 12346 4166
+ 12348 12272
= 12627 1
+ 1 12619
+ 5 12629
spec 32 12619 6781
+ 255 4166
+ 5 12632
+ 591 12272
+ 17 12634
= 12635 25
= 12634 1
+ 1 12599
+ 5 12605
= 12639 8
spec 6619 112 6620
refl 12638
law 12642
subst 12640 12599 12619 12641 12643
+ 591 8
+ 5 1135
= 12645 12646
+ 598 8
+ 5 1205
= 12648 12649
all 12650
spec 34 255 1075
spec 12651 1 12652
spec 12647 112 12653
subst 12637 12638 12629 12644 12654
refl 12633
law 12656
subst 12636 12632 12629 12655 12657
+ 12348 1
+ 17 1135
= 12659 12660
spec 6414 255 6415
spec 12661 4166 12662
subst 12628 12633 12630 12658 12663
subst 12628 12630 12621 12631 12664
+ 12346 113
+ 12348 3967
= 12667 12659
refl 12666
law 12669
subst 12668 113 4166 11911 12670
+ 1 3967
= 12623 12672
refl 12622
law 12674
subst 12673 554 12346 12454 12675
subst 12625 12666 12626 12671 12676
subst 12625 12626 12621 12665 12677
subst 12624 12622 12621 12678 12675
+ 12619 13
+ 127 591
+ 12681 6466
= 12682 1
+ 1 12346
+ 112 12684
+ 5 12348
+ 127 12686
= 12687 1
+ 112 12346
+ 1 12689
+ 127 12348
+ 5 12691
= 12692 8
+ 127 25
= 12694 12258
spec 6924 5 6925
spec 12695 255 12696
refl 12690
law 12698
subst 12693 12689 12620 12697 12699
spec 6934 12346 6935
subst 12688 12690 12621 12700 12701
+ 255 13
+ 112 12703
+ 591 6466
+ 127 12705
= 12706 128
= 12705 1
+ 1 554
+ 5 6296
= 12710 8
refl 12709
law 12712
subst 12711 554 12346 12454 12713
spec 12647 5 12653
subst 12708 12709 12684 12714 12715
refl 12704
law 12717
subst 12707 12703 12684 12716 12718
+ 12681 1
+ 127 1135
= 12720 12721
+ 554 1
= 12723 6921
all 12724
spec 23 112 1075
spec 12725 255 12726
spec 12722 13 12727
subst 12683 12704 12685 12719 12728
subst 12683 12685 12621 12702 12729
+ 12619 8
+ 12681 18
= 12732 12720
refl 12731
law 12734
subst 12733 8 13 6723 12735
+ 1 18
= 12614 12737
refl 12611
law 12739
subst 12738 12599 12619 12641 12740
subst 12618 12731 12680 12736 12741
subst 12618 12680 12621 12730 12742
subst 12618 12621 12622 12679 12743
subst 12617 113 17 12337 12744
subst 12615 554 127 12327 12745
mp 12612 12613 12746
intro 12747
mp 12610 1075 12748
intro 12749
gen 12750
mp 116 1075 12751
intro 12752
dne 12753
mp 12604 1075 12754
intro 12755
gen 12756
mp 131 1075 12757
intro 12758
dne 12759
intro 12760
intro 12761
gen 12762
gen 12763
gen 12764
gen 12765
mp 145 12598 12766
intro 12767
= 6932 17
spec 11207 8 1075
+ 255 18
= 12771 1
= 12771 13
= 1 3823
subst 12774 3967 112 1075 3974
subst 2413 112 3967 12775 2415
+ 1 12272
+ 3823 5
= 1 12778
= 12778 1
+ 4163 5
= 12781 1
+ 5 5272
spec 32 127 6781
+ 17 554
= 12785 25
spec 6688 1 6689
refl 6933
law 12788
subst 12786 128 5272 12787 12789
+ 4163 1
+ 17 1006
= 12791 12792
spec 6414 127 6415
spec 12793 1 12794
subst 12782 6933 12783 12790 12795
subst 12782 12783 12777 12784 12796
= 12778 13
spec 6688 5 6689
refl 7232
law 12800
subst 12798 3967 12272 12799 12801
subst 12780 12281 12777 12797 12802
subst 12779 7232 12777 12803 12801
+ 127 13
+ 255 6466
= 12806 1
+ 5 3823
= 12808 8
refl 12672
law 12810
subst 12809 3967 12272 12799 12811
all 12647
spec 34 127 1075
spec 12813 1 12814
spec 6923 5 12815
subst 12807 12672 12777 12812 12816
= 12771 1006
refl 6932
law 12819
subst 12818 8 13 6723 12820
subst 12772 12805 12777 12817 12821
subst 12772 12777 7232 12804 12822
subst 12773 3967 112 12776 12823
subst 12772 113 17 12337 12824
mp 12769 12770 12825
intro 12826
mp 11209 1075 12827
intro 12828
gen 12829
mp 116 1075 12830
intro 12831
dne 12832
mp 5963 1075 12833
intro 12834
gen 12835
mp 116 1075 12836
intro 12837
dne 12838
intro 12839
intro 12840
gen 12841
gen 12842
gen 12843
mp 126 12768 12844
intro 12845
= 1761 1
spec 106 0 1075
= 9089 1
subst 12849 5 1 1075 9093
mp 12847 12848 12850
intro 12851
intro 12852
gen 12853
gen 12854
mp 111 12846 12855
intro 12856
= 1753 193
spec 100 51 1075
= 1 6
subst 12860 193 298 1782 12068
subst 1758 298 193 12861 1755
mp 12858 12859 12862
intro 12863
gen 12864
mp 103 12857 12865
intro 12866
spec 95 1 1075
spec 3 1 1075
mp 3 12868 12869
intro 12870
gen 12871
mp 98 12867 12872
intro 12873
= 1759 1
spec 90 0 1075
mp 12875 12876 1765
intro 12877
gen 12878
mp 93 12874 12879
intro 12880
* 69 193
* 5 193
* 17 12883
= 12882 12884
imp 84 12885
all 12886
* 59 0
* 1 0
* 5 12889
= 12888 12890
ind 84
* 69 0
= 12893 1
* 5 0
* 17 0
= 12896 70
= 1 12895
mul0 1
law 12899
refl 12889
law 12901
subst 12898 12889 0 12900 12902
refl 12895
law 12904
subst 12897 0 12889 12903 12905
= 1 12896
mul0 5
law 12908
subst 12907 12895 0 12909 12905
subst 1870 12895 12890 12906 12910
mul0 59
law 12912
subst 12894 0 12890 12911 12913
mp 12891 12892 12914
* 432 6
= 12916 1
+ 82 69
* 432 5
+ 12919 432
= 12920 1
+ 83 69
+ 9778 432
= 12923 1
+ 59 5
* 17 12925
+ 69 17
* 112 12927
= 12928 340
* 17 6
= 1 12930
mulS 5 1
law 12932
refl 12883
law 12934
subst 12931 12883 12925 12933 12935
refl 12926
law 12937
subst 12929 12925 12883 12936 12938
= 1 12928
+ 69 1
* 112 12941
+ 9778 340
= 12942 12943
spec 7366 59 7367
spec 12944 5 12945
subst 12940 12926 12922 12946 12938
subst 12924 12926 12884 12939 12947
= 12920 8870
refl 12918
law 12950
subst 12949 82 83 1075 12951
subst 12921 12922 12884 12948 12952
mulS 69 1
law 12954
subst 12917 12918 12884 12953 12955
intro 12956
gen 12957
mp 12887 12915 12958
gen 12959
gen 12960
mp 87 12881 12961
intro 12962
+ 112 17
* 12964 5
= 12965 1
* 1 18
* 5 12964
= 12968 1
+ 1294 64
+ 7142 2348
= 12971 1
+ 70 64
+ 148 2348
+ 148 1
= 12974 12975
spec 66 1 1075
spec 65 5 12977
refl 12973
law 12979
subst 12976 64 59 12978 12980
+ 1 2348
= 12971 12982
spec 65 17 12977
refl 12970
law 12985
subst 12983 1294 70 12984 12986
subst 12972 12973 77 12981 12987
* 5 113
+ 7142 59
= 12989 12990
spec 73 17 6562
spec 12991 5 12992
subst 12969 12970 77 12988 12993
* 12964 1
* 1 12964
= 12995 12996
spec 66 18 1075
spec 12997 1 12998
subst 12966 12967 77 12994 12999
gen 13000
gen 13001
gen 13002
mp 81 12963 13003
intro 13004
* 17 12092
* 17 193
+ 69 13007
= 13006 13008
imp 72 13009
all 13010
* 5 1759
+ 59 12895
= 13012 13013
ind 72
* 17 1761
= 13016 1
= 69 1
+ 59 0
+ 69 0
= 13020 12941
refl 13019
law 13022
subst 13021 0 12895 12910 13023
= 1 13020
add0 59
law 13026
subst 13025 13019 59 13027 13023
subst 13018 13019 13013 13024 13028
= 13016 70
refl 13012
law 13031
subst 13030 1759 1 1765 13032
subst 13017 59 13013 13029 13033
mp 13014 13015 13034
* 112 12106
= 13036 1
* 17 9
s 18
* 112 13039
= 13040 1
+ 68 17
* 112 18
+ 13043 112
= 13044 1
+ 71 17
+ 432 148
+ 13047 112
= 13048 1
+ 70 17
+ 69 13050
+ 148 112
+ 432 13052
+ 432 1
= 13053 13054
* 112 6
= 1 13056
mulS 17 1
law 13058
refl 13007
law 13060
subst 13057 13007 13050 13059 13061
refl 13051
law 13063
subst 13055 13050 13007 13062 13064
+ 13047 1
+ 432 12975
= 13066 13067
+ 7137 5
+ 13069 1
+ 7137 8
= 13070 13071
all 13072
spec 23 69 1075
spec 13073 70 13074
spec 13068 17 13075
subst 13049 13051 13008 13065 13076
= 13044 4166
refl 13042
law 13079
subst 13078 68 71 1075 13080
subst 13045 13046 13008 13077 13081
mulS 17 8
law 13083
subst 13041 13042 13008 13082 13084
= 13036 340
addS 5 1
law 13087
refl 13006
law 13089
subst 13086 12092 9 13088 13090
subst 13037 13038 13008 13085 13091
intro 13092
gen 13093
mp 13011 13035 13094
gen 13095
gen 13096
mp 75 13005 13097
intro 13098
= 12883 10641
imp 65 13100
all 13101
= 12889 48
ind 65
= 12895 1
* 0 5
= 1 13106
spec 49 1 1075
refl 48
law 13109
subst 13107 48 0 13108 13110
subst 13105 0 48 13111 12900
mp 13103 13104 13112
= 12930 1
= 12927 1
+ 64 5
* 6 17
= 1 13117
spec 62 1 1075
spec 61 5 13119
refl 10641
law 13121
subst 13118 10641 13116 13120 13122
= 12927 42
refl 12925
law 13125
subst 13124 59 64 1075 13126
subst 13115 13116 10641 13123 13127
subst 13114 12925 10641 13128 12933
intro 13129
gen 13130
mp 13102 13113 13131
gen 13132
mp 67 13099 13133
intro 13134
* 6 193
+ 12883 193
= 13136 13137
imp 61 13138
all 13139
+ 12889 0
= 10760 13141
ind 61
= 10764 1
+ 12895 0
= 1 13145
add0 12889
law 13147
refl 13141
law 13149
subst 13146 13141 12889 13148 13150
subst 1870 12889 13141 13151 12903
subst 13144 0 13141 13152 10768
mp 13142 13143 13153
* 168 6
= 13155 1
+ 9322 168
= 13157 1
+ 60 6
+ 69 5
+ 13160 168
= 13161 1
+ 60 5
s 13163
+ 13160 17
s 13165
= 13166 1
+ 12925 1
s 13168
+ 12927 5
s 13170
= 13171 1
+ 12925 193
+ 12927 6
= 13174 12094
refl 13173
law 13176
subst 13175 12925 12883 12936 13177
= 1 13174
addS 12925 1
law 13180
subst 13179 13173 13169 13181 13177
subst 13172 13173 13137 13178 13182
= 13166 193
+ 13160 1
+ 12941 5
= 13185 13186
+ 524 1
+ 13054 5
= 13188 13189
all 13190
spec 29 59 1075
spec 13191 1 13192
spec 13187 5 13193
refl 13164
law 13195
subst 13184 13163 13168 13194 13196
subst 13167 13169 13137 13183 13197
addS 60 5
law 13199
subst 13162 13164 13137 13198 13200
= 13157 12098
subst 13202 58 60 1075 10888
subst 13158 13159 13137 13201 13203
mulS 6 1
law 13205
subst 13156 10886 13137 13204 13206
intro 13207
gen 13208
mp 13140 13154 13209
gen 13210
mp 63 13135 13211
intro 13212
* 51 193
= 13214 193
imp 56 13215
all 13216
* 51 0
= 13218 0
ind 56
mul0 51
law 13221
mp 13219 13220 13222
* 51 6
= 13224 1
+ 55 51
+ 221 51
= 13227 1
+ 55 0
s 13229
+ 221 0
s 13231
= 13232 1
subst 1775 55 1 1075 1777
= 13232 193
add0 55
law 13236
refl 13230
law 13238
subst 13235 13229 55 13237 13239
subst 13233 1743 193 13234 13240
addS 55 0
law 13242
subst 13228 13230 193 13241 13243
mulS 51 1
law 13245
subst 13225 13226 193 13244 13246
intro 13247
gen 13248
mp 13217 13223 13249
mp 57 13213 13250
intro 13251
= 6508 1
+ 12889 1
+ 12895 5
= 13255 1
= 13255 13
refl 13254
law 13258
subst 13257 12889 0 12900 13259
subst 13256 2 1 12869 13260
mulS 1 0
law 13262
subst 13253 13254 1 13261 13263
gen 13264
mp 54 13252 13265
intro 13266
* 0 193
= 13268 0
imp 49 13269
all 13270
* 0 0
= 13272 0
ind 49
mul0 0
law 13275
mp 13273 13274 13276
* 0 6
= 13278 1
+ 48 0
+ 13106 0
= 13281 1
add0 48
law 13283
subst 13282 48 0 1075 13284
mulS 0 1
law 13286
subst 13279 13280 0 13285 13287
intro 13288
gen 13289
mp 13271 13277 13290
mp 50 13267 13291
intro 13292
= 113 25
imp 13294 5269
= 128 8
= 127 5
imp 13296 13297
all 13298
spec 40 17 1075
spec 13299 5 13300
spec 13295 1 13301
= 135 1
= 12154 1
spec 14 5 1754
subst 13304 13 8 13305 1075
subst 13303 42 8 13306 12190
mp 36 13302 13307
intro 13308
gen 13309
gen 13310
gen 13311
mp 47 13293 13312
intro 13313
+ 17 193
= 13315 12092
imp 13316 37
imp 38 13317
all 13318
= 1761 1759
imp 13320 104
ind 38
subst 12849 1759 1 1765 1075
subst 1877 1761 1 13323 12111
intro 13324
mp 13321 13322 13325
= 12149 9
inj 25 8
law 13328
+ 112 6
= 13330 1
subst 13331 12092 9 13088 1075
= 1 13330
addS 17 1
law 13334
refl 13315
law 13336
subst 13333 13315 12149 13335 13337
subst 12152 13315 9 13332 13338
mp 13327 13329 13339
mp 36 1075 13340
intro 13341
intro 13342
gen 13343
mp 13319 13326 13344
gen 13345
gen 13346
mp 41 13314 13347
intro 13348
+ 112 18
= 13350 1
+ 12964 5
= 13352 1
+ 6466 1
+ 17 112
+ 13355 1
= 13356 7210
spec 6414 17 6415
spec 13357 1 13358
= 13352 13
spec 4167 5 4168
refl 19
law 13362
subst 13360 18 6466 13361 13363
subst 13353 13354 31 13359 13364
= 1 13352
+ 12964 1
= 13367 7209
spec 7234 5 7235
spec 13368 1 13369
subst 13366 19 20 13370 13363
subst 13351 19 31 13365 13371
gen 13372
gen 13373
gen 13374
mp 35 13349 13375
intro 13376
+ 17 13
+ 135 17
= 1 13379
spec 7234 1 7235
spec 6413 5 13381
refl 26
law 13383
subst 13380 26 13378 13382 13384
= 13350 113
refl 20
law 13387
subst 13386 8 13 6723 13388
subst 13351 13378 26 13385 13389
subst 13353 20 26 13390 13370
gen 13391
gen 13392
gen 13393
mp 30 13377 13394
intro 13395
+ 18 193
+ 17 12092
= 13397 13398
imp 21 13399
all 13400
+ 8 0
+ 5 1759
= 13402 13403
ind 21
+ 18 0
= 13406 1
= 18 25
= 1 1761
refl 1759
law 13410
subst 13409 1759 1 1765 13411
refl 8
law 13413
subst 13408 1 1759 13412 13414
add0 8
law 13416
subst 13407 8 13403 13415 13417
mp 13404 13405 13418
+ 12964 6
= 13420 1
s 19
s 13352
= 13423 1
s 20
s 13350
= 13426 1
+ 17 9
+ 112 13039
= 13429 113
= 1 12106
subst 13431 12092 9 13088 12122
refl 13428
law 13433
subst 13430 9 12092 13432 13434
= 1 13429
addS 17 8
law 13437
subst 13436 13428 13425 13438 13434
subst 13427 13428 13398 13435 13439
= 13423 193
refl 13422
law 13442
subst 13441 19 20 1075 13443
subst 13424 13425 13398 13440 13444
addS 18 1
law 13446
subst 13421 13422 13398 13445 13447
intro 13448
gen 13449
mp 13401 13419 13450
gen 13451
gen 13452
mp 24 13396 13453
intro 13454
= 12092 9060
imp 14 13456
all 13457
= 1759 2
ind 14
+ 0 5
= 1 13461
refl 2
law 13463
subst 13462 2 1 12869 13464
subst 12847 1 2 13465 1765
mp 13459 13460 13466
= 13039 1
s 13
= 1 9063
spec 11 1 1075
spec 10 5 13471
subst 13470 9060 13469 13472 9114
= 13039 193
refl 9
law 13475
subst 13474 8 13 1075 13476
subst 13468 13469 9060 13473 13477
subst 12107 9 9060 13478 13088
intro 13479
gen 13480
mp 13458 13467 13481
gen 13482
mp 16 13455 13483
intro 13484
+ 6 193
s 12092
= 13486 13487
imp 10 13488
all 13489
+ 193 0
= 13491 1760
ind 10
+ 6 0
= 13494 1
subst 12046 1 1759 13412 12068
add0 193
law 13497
subst 13495 193 1760 13496 13498
mp 13492 13493 13499
+ 168 6
= 13501 1
s 7
s 9066
= 13504 1
s 9
s 13039
= 13507 193
refl 13506
law 13509
subst 13508 9 12092 13432 13510
= 13504 193
refl 13503
law 13513
subst 13512 7 9 1075 13514
subst 13505 13506 13487 13511 13515
addS 6 1
law 13517
subst 13502 13503 13487 13516 13518
intro 13519
gen 13520
mp 13490 13500 13521
gen 13522
mp 12 13485 13523
intro 13524
+ 0 193
= 13526 193
imp 3 13527
all 13528
+ 0 0
= 13530 0
ind 3
add0 0
law 13533
mp 13531 13532 13534
+ 0 6
= 13536 1
s 2
s 13461
= 13539 193
refl 13538
law 13541
subst 13540 2 1 1075 13542
addS 0 1
law 13544
subst 13537 13538 193 13543 13545
intro 13546
gen 13547
mp 13529 13535 13548
mp 4 13525 13549"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n2) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n1 = 0) → False) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((n4 * n2) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n2)) → False))))))) → (∃ n3 : Nat, ((n0 * n3) = n2)))) → False))))) :=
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
