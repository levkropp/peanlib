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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n5
v n0
+ 5 6
s 1
= 7 8
imp 9 3
all 10
imp 11 3
= 6 1
imp 12 13
v n4
v n3
* 15 16
= 17 1
imp 18 13
s 8
+ 20 6
* 8 0
s 22
= 21 23
imp 24 3
all 25
imp 26 3
v n2
* 6 23
+ 29 8
= 28 30
imp 31 3
all 32
imp 33 3
imp 34 3
imp 27 35
imp 36 3
s 28
+ 38 6
v n6
= 39 40
imp 41 3
all 42
imp 43 3
s 0
+ 45 6
* 38 16
s 47
= 46 48
imp 49 3
all 50
imp 51 3
* 6 48
+ 53 0
= 15 54
imp 55 3
all 56
imp 57 3
imp 58 3
imp 52 59
imp 60 3
v n10
* 0 62
s 63
+ 64 6
s 38
* 66 16
s 67
= 65 68
imp 69 3
all 70
imp 71 3
* 6 68
+ 73 63
= 15 74
imp 75 3
all 76
imp 77 3
imp 78 3
imp 72 79
imp 80 3
imp 61 81
imp 44 82
all 83
all 84
s 16
+ 86 6
s 15
* 88 0
s 89
= 87 90
imp 91 3
all 92
imp 93 3
* 6 90
+ 95 16
= 28 96
imp 97 3
all 98
imp 99 3
imp 100 3
imp 94 101
imp 102 3
imp 103 3
imp 85 104
imp 105 3
imp 106 3
imp 37 107
imp 108 3
imp 109 3
all 110
imp 111 3
imp 112 3
all 113
imp 114 3
* 6 16
* 5 15
= 116 117
imp 118 3
imp 115 119
imp 120 3
imp 121 3
all 122
imp 123 3
= 21 5
imp 125 3
all 126
imp 127 3
imp 18 3
* 5 6
= 130 16
imp 131 3
all 132
imp 133 3
imp 134 3
imp 129 135
imp 128 136
imp 137 3
imp 124 138
imp 139 3
imp 140 3
imp 19 141
imp 142 3
imp 143 3
imp 14 144
imp 145 3
imp 146 3
all 147
imp 148 3
= 16 1
imp 150 13
* 6 28
= 152 15
imp 153 3
imp 115 154
imp 155 3
imp 156 3
all 157
imp 158 3
imp 150 3
= 130 28
imp 161 3
all 162
imp 163 3
imp 164 3
imp 160 165
imp 128 166
imp 167 3
imp 159 168
imp 169 3
imp 170 3
imp 151 171
imp 172 3
imp 173 3
imp 14 174
imp 175 3
imp 176 3
all 177
imp 178 3
= 0 6
imp 179 180
imp 149 181
all 182
all 183
imp 4 184
all 185
all 186"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 5 584
s 909
+ 910 1
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
= 737 234
imp 928 89
all 929
imp 930 89
+ 239 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 942 89
imp 247 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 1 51
imp 951 952
all 953
all 954
= 737 874
imp 956 89
all 957
imp 958 89
+ 879 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 868 968
imp 969 89
imp 970 89
imp 247 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 169 591
imp 980 89
all 981
imp 982 89
* 5 762
s 984
+ 985 1
= 986 273
imp 987 89
all 988
imp 989 89
+ 278 984
= 127 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 266 998
imp 983 999
all 1000
all 1001
* 635 5
s 1003
= 737 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 247 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 1 112
= 5 1030
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 979 1037
all 1038
all 1039
all 1040
imp 860 317
all 1042
all 1043
imp 317 1044
all 1045
= 128 51
imp 1047 89
all 1048
imp 1049 89
= 5 0
imp 1050 1051
= 17 0
imp 1053 1051
* 5 795
s 1055
+ 1056 1
= 1057 273
imp 1058 89
all 1059
imp 1060 89
+ 278 1055
= 127 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1061 1067
imp 1068 89
imp 266 1069
imp 983 1070
all 1071
all 1072
imp 1073 1018
imp 1074 89
imp 1075 89
imp 247 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
= 64 112
imp 1085 89
imp 1084 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 232 127
imp 1092 89
all 1093
imp 1094 89
imp 1053 89
* 127 1
= 1097 5
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1095 1103
imp 1104 89
imp 1091 1105
imp 1106 89
imp 1107 89
imp 1054 1108
imp 1109 89
imp 1110 89
imp 1052 1111
imp 1112 89
imp 1113 1052
all 1114
all 1115
all 1116
all 1117
+ 267 1
= 1119 51
imp 1120 89
all 1121
imp 1122 89
imp 1123 1053
= 112 0
imp 1125 1053
= 169 762
imp 1127 89
all 1128
imp 1129 89
v n10
* 5 1131
s 1132
+ 1133 1
= 1134 273
imp 1135 89
all 1136
imp 1137 89
+ 278 1132
= 127 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 266 1146
imp 1130 1147
all 1148
all 1149
* 861 5
s 1151
= 737 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 112
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1150 1166
imp 1167 89
imp 1168 89
imp 247 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 1 17
= 1178 127
imp 1179 89
imp 1177 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 232 267
imp 1186 89
all 1187
imp 1188 89
imp 1125 89
* 267 1
= 1191 17
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1189 1197
imp 1198 89
imp 1185 1199
imp 1200 89
imp 1201 89
imp 1126 1202
imp 1203 89
imp 1204 89
imp 1124 1205
imp 1206 89
imp 1084 317
imp 1207 1208
all 1209
all 1210
all 1211
all 1212
all 1213
= 634 1004
imp 1215 89
all 1216
imp 1217 89
+ 1009 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1002 1227
imp 1228 89
imp 1229 89
imp 247 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1029 104
imp 1238 1239
all 1240
all 1241
all 1242
all 1243
imp 1084 1085
imp 1207 1245
all 1246
all 1247
all 1248
all 1249
all 1250
= 70 5
imp 1252 89
all 1253
imp 1254 89
= 326 5
imp 1256 89
all 1257
imp 1258 89
imp 1255 1259
imp 330 1260
all 1261
all 1262
all 1263
imp 755 1070
all 1265
all 1266
imp 1267 849
imp 1268 89
imp 1269 89
imp 247 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
+ 762 584
= 169 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 1070
all 1284
all 1285
* 267 112
s 1287
+ 1288 1
+ 584 127
s 1290
* 1291 5
s 1292
= 1289 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 1287
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1286 1307
imp 1308 89
imp 1309 89
imp 247 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1278 1318
all 1319
all 1320
imp 860 1321
all 1322
all 1323
all 1324
imp 1130 1070
all 1326
all 1327
= 634 1152
imp 1329 89
all 1330
imp 1331 89
+ 1157 127
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1328 1341
imp 1342 89
imp 1343 89
imp 247 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1084 1255
imp 1352 1353
imp 132 1354
all 1355
all 1356
all 1357
all 1358
all 1359
* 421 1
= 1361 148
imp 1362 89
all 1363
imp 1364 89
imp 1365 1255
imp 1096 1366
all 1367
all 1368
all 1369
imp 983 1147
all 1371
all 1372
imp 1373 1018
imp 1374 89
imp 1375 89
imp 247 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 1085
all 1385
= 1191 5
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
= 169 795
imp 1392 89
all 1393
imp 1394 89
imp 1395 1147
all 1396
all 1397
s 591
* 1399 5
s 1400
= 737 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 112
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 89
imp 1398 1415
imp 1416 89
imp 1417 89
imp 247 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 569
all 1427
= 128 17
imp 1429 89
all 1430
imp 1431 89
imp 1428 1432
imp 1432 1428
imp 1434 89
imp 1433 1435
imp 1436 89
imp 1391 1437
imp 1386 1438
imp 1096 1439
imp 1189 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1245
imp 1113 1447
all 1448
all 1449
all 1450
all 1451
imp 1113 1104
all 1453
all 1454
all 1455
all 1456
imp 1084 569
all 1458
imp 1113 1459
all 1460
all 1461
all 1462
all 1463
= 113 51
imp 1465 89
all 1466
imp 1467 89
imp 1468 1051
= 0 0
imp 1470 1051
= 64 0
imp 1472 89
imp 1029 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 232 112
imp 1479 89
all 1480
imp 1481 89
imp 1470 89
imp 1259 89
imp 1483 1484
imp 1482 1485
imp 1486 89
imp 1478 1487
imp 1488 89
imp 1489 89
imp 1471 1490
imp 1491 89
imp 1492 89
imp 1469 1493
imp 1494 89
imp 1495 1051
all 1496
all 1497
all 1498
+ 584 1
= 1500 51
imp 1501 89
all 1502
imp 1503 89
imp 1504 1125
= 127 0
imp 1506 1125
v n11
* 5 1508
s 1509
+ 1510 1
= 1511 273
imp 1512 89
all 1513
imp 1514 89
+ 278 1509
= 127 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1515 1521
imp 1522 89
imp 266 1523
imp 1395 1524
all 1525
all 1526
imp 1527 1415
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 1030 267
imp 1539 89
imp 1538 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 232 584
imp 1546 89
all 1547
imp 1548 89
imp 1506 89
* 584 1
= 1551 112
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1549 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 1561 89
imp 1507 1562
imp 1563 89
imp 1564 89
imp 1505 1565
imp 1566 89
imp 1504 1051
imp 1506 1051
imp 983 1524
all 1570
all 1571
imp 1572 1018
imp 1573 89
imp 1574 89
imp 247 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 64 267
imp 1584 89
imp 1583 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 1551 5
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1550 1595
imp 1549 1596
imp 1597 89
imp 1590 1598
imp 1599 89
imp 1600 89
imp 1569 1601
imp 1602 89
imp 1603 89
imp 1568 1604
imp 1605 89
= 112 5
imp 1606 1607
imp 1567 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
= 17 1
imp 1606 1616
imp 1567 1617
all 1618
all 1619
all 1620
all 1621
all 1622
all 1623
imp 1504 191
imp 1506 191
imp 755 1524
all 1627
all 1628
imp 1629 849
imp 1630 89
imp 1631 89
imp 247 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
= 1178 267
imp 1641 89
imp 1640 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
= 1551 17
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1550 1652
imp 1549 1653
imp 1654 89
imp 1647 1655
imp 1656 89
imp 1657 89
imp 1626 1658
imp 1659 89
imp 1660 89
imp 1625 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
= 1 5
imp 1666 1667
all 1668
imp 1113 1669
all 1670
all 1671
all 1672
all 1673
imp 755 1147
all 1675
all 1676
imp 1677 849
imp 1678 89
imp 1679 89
imp 247 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
= 135 0
imp 1504 1689
* 1 127
= 1691 0
imp 1692 1689
+ 795 591
= 169 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 1524
all 1699
all 1700
+ 591 267
s 1702
* 1703 5
s 1704
= 737 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 112
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1718 89
imp 1701 1719
imp 1720 89
imp 1721 89
imp 247 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
= 1030 268
imp 1731 89
imp 1730 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1692 89
imp 1738 1556
imp 1549 1739
imp 1740 89
imp 1737 1741
imp 1742 89
imp 1743 89
imp 1693 1744
imp 1745 89
imp 1746 89
imp 1690 1747
imp 1748 89
imp 1688 1749
imp 1567 1750
imp 1550 1751
imp 1549 1752
all 1753
all 1754
all 1755
all 1756
all 1757
all 1758
= 1 17
imp 1051 1760
imp 1113 1761
all 1762
all 1763
all 1764
all 1765
imp 1468 191
imp 1470 191
imp 755 999
all 1769
all 1770
imp 1771 849
imp 1772 89
imp 1773 89
imp 247 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
= 1178 0
imp 1783 89
imp 1782 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 330 89
imp 1483 1790
imp 1482 1791
imp 1792 89
imp 1789 1793
imp 1794 89
imp 1795 89
imp 1768 1796
imp 1797 89
imp 1798 89
imp 1767 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 191
all 1805
all 1806
= 25 51
imp 1808 89
all 1809
imp 1810 89
imp 1050 191
imp 1053 191
= 1178 112
imp 1814 89
imp 1278 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
= 1097 17
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1096 1825
imp 1095 1826
imp 1827 89
imp 1820 1828
imp 1829 89
imp 1830 89
imp 1813 1831
imp 1832 89
imp 1833 89
imp 1812 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 1667
all 1840
imp 1811 1841
all 1842
all 1843
* 5 51
s 1845
+ 1846 1
= 1847 273
imp 1848 89
all 1849
imp 1850 89
+ 278 1845
= 127 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1851 1857
imp 1858 89
imp 266 1859
imp 583 1860
all 1861
all 1862
* 371 5
s 1864
= 232 1865
imp 1866 89
all 1867
imp 1868 89
* 1 1865
+ 1870 51
= 17 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1869 1876
imp 1877 89
imp 1878 89
imp 1863 1879
imp 1880 89
imp 1881 89
imp 247 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
all 1890
+ 635 1
= 1892 1152
imp 1893 89
all 1894
imp 1895 89
+ 1157 267
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 1904 89
imp 1150 1905
imp 1906 89
imp 1907 89
imp 247 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
+ 591 1
= 1917 51
imp 1918 89
all 1919
imp 1920 89
imp 1921 191
= 869 0
imp 1923 191
v n12
* 5 1925
s 1926
+ 1927 1
= 1928 273
imp 1929 89
all 1930
imp 1931 89
+ 278 1926
= 127 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
imp 266 1940
imp 755 1941
all 1942
all 1943
imp 1944 849
imp 1945 89
imp 1946 89
imp 247 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
* 127 584
= 1030 1956
imp 1957 89
imp 1955 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 232 591
imp 1964 89
all 1965
imp 1966 89
imp 1923 89
* 591 1
= 1969 112
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1967 1975
imp 1976 89
imp 1963 1977
imp 1978 89
imp 1979 89
imp 1924 1980
imp 1981 89
imp 1982 89
imp 1922 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
= 267 0
imp 1989 191
= 1178 584
imp 1991 89
imp 1955 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1989 89
= 1969 17
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1998 2003
imp 1967 2004
imp 2005 89
imp 1997 2006
imp 2007 89
imp 2008 89
imp 1990 2009
imp 2010 89
imp 2011 89
imp 1922 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 104
imp 1988 2018
imp 1916 2019
all 2020
all 2021
all 2022
imp 1096 2023
all 2024
all 2025
all 2026
= 169 51
imp 2028 89
all 2029
imp 2030 89
imp 2031 287
all 2032
all 2033
* 231 5
s 2035
= 737 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 112
= 17 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
imp 2049 89
imp 2034 2050
imp 2051 89
imp 2052 89
imp 247 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
all 2061
imp 1123 191
imp 1125 191
imp 1688 1180
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 1199
imp 2070 89
imp 2071 89
imp 2064 2072
imp 2073 89
imp 2074 89
imp 2063 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
* 127 112
= 2081 0
imp 2082 191
* 267 127
= 1030 2084
imp 2085 89
imp 1688 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2082 89
= 1191 112
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2092 2097
imp 1189 2098
imp 2099 89
imp 2091 2100
imp 2101 89
imp 2102 89
imp 2083 2103
imp 2104 89
imp 2105 89
imp 2063 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2031 999
all 2112
all 2113
+ 861 1
= 2115 2036
imp 2116 89
all 2117
imp 2118 89
+ 2041 584
= 17 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
imp 2127 89
imp 2114 2128
imp 2129 89
imp 2130 89
imp 247 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2031 1070
all 2140
all 2141
+ 1399 1
= 2143 2036
imp 2144 89
all 2145
imp 2146 89
+ 2041 591
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 89
imp 2142 2156
imp 2157 89
imp 2158 89
imp 247 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
= 2084 0
imp 2168 191
* 584 267
= 1691 2170
imp 2171 89
imp 1640 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2168 89
= 1551 127
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2178 2183
imp 1549 2184
imp 2185 89
imp 2177 2186
imp 2187 89
imp 2188 89
imp 2169 2189
imp 2190 89
imp 2191 89
imp 1625 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 1666 1616
imp 2197 2198
imp 2167 2199
imp 2031 1147
all 2201
all 2202
s 762
+ 2204 1
= 2205 2036
imp 2206 89
all 2207
imp 2208 89
+ 2041 762
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 2217 89
imp 2203 2218
imp 2219 89
imp 2220 89
imp 247 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
= 2170 0
imp 2230 191
* 591 584
= 1030 2232
imp 2233 89
imp 1955 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2230 89
imp 2240 1974
imp 1967 2241
imp 2242 89
imp 2239 2243
imp 2244 89
imp 2245 89
imp 2231 2246
imp 2247 89
imp 2248 89
imp 1922 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 2018
imp 2229 2255
all 2256
imp 2031 1524
all 2258
all 2259
= 1892 2036
imp 2261 89
all 2262
imp 2263 89
+ 2041 267
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
imp 2272 89
imp 2260 2273
imp 2274 89
imp 2275 89
imp 247 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
+ 762 1
= 2285 51
imp 2286 89
all 2287
imp 2288 89
imp 2289 191
* 112 584
= 2291 0
imp 2292 191
v n13
* 5 2294
s 2295
+ 2296 1
= 2297 273
imp 2298 89
all 2299
imp 2300 89
+ 278 2295
= 127 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
imp 266 2309
imp 755 2310
all 2311
all 2312
imp 2313 849
imp 2314 89
imp 2315 89
imp 247 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
* 127 591
= 1030 2325
imp 2326 89
imp 2324 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
= 232 762
imp 2333 89
all 2334
imp 2335 89
imp 2292 89
* 762 1
= 2338 112
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2336 2344
imp 2345 89
imp 2332 2346
imp 2347 89
imp 2348 89
imp 2293 2349
imp 2350 89
imp 2351 89
imp 2290 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
= 584 0
imp 2358 191
= 1178 591
imp 2360 89
imp 2324 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2358 89
= 2338 17
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2367 2372
imp 2336 2373
imp 2374 89
imp 2366 2375
imp 2376 89
imp 2377 89
imp 2359 2378
imp 2379 89
imp 2380 89
imp 2290 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 104
imp 2357 2387
imp 2284 2388
all 2389
all 2390
imp 1130 1941
all 2392
all 2393
imp 2394 1905
imp 2395 89
imp 2396 89
imp 247 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
+ 795 1
= 2406 51
imp 2407 89
all 2408
imp 2409 89
imp 2410 191
* 112 591
= 2412 0
imp 2413 191
v n14
* 5 2415
s 2416
+ 2417 1
= 2418 273
imp 2419 89
all 2420
imp 2421 89
+ 278 2416
= 127 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 266 2430
imp 755 2431
all 2432
all 2433
imp 2434 849
imp 2435 89
imp 2436 89
imp 247 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
* 127 762
= 1030 2446
imp 2447 89
imp 2445 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 232 795
imp 2454 89
all 2455
imp 2456 89
imp 2413 89
* 795 1
= 2459 112
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2458 2464
imp 2457 2465
imp 2466 89
imp 2453 2467
imp 2468 89
imp 2469 89
imp 2414 2470
imp 2471 89
imp 2472 89
imp 2411 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 591 0
imp 2479 191
= 1178 762
imp 2481 89
imp 2445 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2479 89
= 2459 17
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2488 2493
imp 2457 2494
imp 2495 89
imp 2487 2496
imp 2497 89
imp 2498 89
imp 2480 2499
imp 2500 89
imp 2501 89
imp 2411 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 104
imp 2478 2508
imp 2405 2509
all 2510
all 2511
all 2512
imp 1550 2513
imp 1130 2310
all 2515
all 2516
imp 2517 1905
imp 2518 89
imp 2519 89
imp 247 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
+ 1131 1
= 2529 51
imp 2530 89
all 2531
imp 2532 89
imp 2533 191
v n15
* 5 2535
s 2536
+ 2537 1
= 2538 273
imp 2539 89
all 2540
imp 2541 89
+ 278 2536
= 127 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
imp 266 2550
imp 755 2551
all 2552
all 2553
imp 2554 849
imp 2555 89
imp 2556 89
imp 247 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 1958
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
= 232 1131
imp 2571 89
all 2572
imp 2573 89
* 1131 1
= 2575 112
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 1968 2580
imp 2574 2581
imp 2582 89
imp 2570 2583
imp 2584 89
imp 2585 89
imp 1924 2586
imp 2587 89
imp 2588 89
imp 2534 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2565 1992
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
= 2575 17
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 1998 2604
imp 2574 2605
imp 2606 89
imp 2599 2607
imp 2608 89
imp 2609 89
imp 1990 2610
imp 2611 89
imp 2612 89
imp 2534 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 104
imp 2594 2619
imp 2528 2620
all 2621
all 2622
all 2623
imp 1998 2624
all 2625
hyp
spec 2026 112 2627
spec 2626 17 2628
spec 2514 51 2629
mp 1190 2630 2627
spec 2391 112 2631
spec 2257 5 2632
spec 2200 1 2633
spec 2061 112 2627
mp 2139 2634 2635
mp 2111 2636 2627
mp 2080 2637 2627
intro 2638
intro 2639
gen 2640
gen 2641
intro 2642
gen 2643
gen 2644
intro 2645
imp 2031 924
all 2647
all 2648
imp 2649 2050
imp 2650 89
imp 2651 89
imp 247 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
spec 56 1 2627
* 112 127
s 2662
+ 2663 1
= 2664 2036
imp 2665 89
all 2666
imp 2667 89
+ 2041 2662
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2649 2677
imp 2678 89
imp 2679 89
imp 247 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 951 2688
spec 902 1 2627
spec 901 0 2690
spec 2689 51 2691
spec 302 1 2627
mp 302 2692 2693
subst 2660 55 1 2661 2694
gen 2695
mp 2062 2646 2696
intro 2697
= 267 51
imp 2699 89
= 1956 0
imp 2701 191
* 267 591
= 1691 2703
imp 2704 89
imp 2324 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2701 89
= 2338 127
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2711 2716
imp 2336 2717
imp 2718 89
imp 2710 2719
imp 2720 89
imp 2721 89
imp 2702 2722
imp 2723 89
imp 2724 89
imp 2290 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
= 2703 0
imp 2731 191
* 584 762
= 1178 2733
imp 2734 89
imp 2445 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2731 89
imp 2741 2493
imp 2457 2742
imp 2743 89
imp 2740 2744
imp 2745 89
imp 2746 89
imp 2732 2747
imp 2748 89
imp 2749 89
imp 2411 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 1760
+ 1 127
= 2757 0
imp 1921 2758
imp 1923 2758
+ 584 1131
= 169 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 1941
all 2766
all 2767
+ 127 762
s 2769
* 2770 5
s 2771
= 737 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 112
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 89
imp 2768 2786
imp 2787 89
imp 2788 89
imp 247 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 1178 1956
imp 2798 89
imp 2797 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 1968 2003
imp 1967 2805
imp 2806 89
imp 2804 2807
imp 2808 89
imp 2809 89
imp 2760 2810
imp 2811 89
imp 2812 89
imp 2759 2813
imp 2814 89
+ 5 267
= 2816 0
imp 2289 2817
imp 2701 2817
+ 591 1508
= 169 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 2310
all 2825
all 2826
+ 267 795
s 2828
* 2829 5
s 2830
= 737 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 112
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
imp 2827 2845
imp 2846 89
imp 2847 89
imp 247 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
= 64 2703
imp 2857 89
imp 2856 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
= 2338 5
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2711 2868
imp 2336 2869
imp 2870 89
imp 2863 2871
imp 2872 89
imp 2873 89
imp 2819 2874
imp 2875 89
imp 2876 89
imp 2818 2877
imp 2878 89
= 2733 0
imp 2880 191
* 591 795
= 1178 2882
imp 2883 89
imp 2565 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2880 89
imp 2890 2604
imp 2574 2891
imp 2892 89
imp 2889 2893
imp 2894 89
imp 2895 89
imp 2881 2896
imp 2897 89
imp 2898 89
imp 2534 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 1667
all 2905
imp 2879 2906
imp 2410 1051
imp 2731 1051
imp 983 2431
all 2910
all 2911
imp 2912 1018
imp 2913 89
imp 2914 89
imp 247 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
= 64 2733
imp 2924 89
imp 2923 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
= 2459 5
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2741 2935
imp 2457 2936
imp 2937 89
imp 2930 2938
imp 2939 89
imp 2940 89
imp 2909 2941
imp 2942 89
imp 2943 89
imp 2908 2944
imp 2945 89
+ 1508 1
= 2947 51
imp 2948 89
all 2949
imp 2950 89
imp 2951 191
= 2882 0
imp 2953 191
v n16
* 5 2955
s 2956
+ 2957 1
= 2958 273
imp 2959 89
all 2960
imp 2961 89
+ 278 2956
= 127 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2962 2968
imp 2969 89
imp 266 2970
imp 755 2971
all 2972
all 2973
imp 2974 849
imp 2975 89
imp 2976 89
imp 247 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
* 762 1131
= 1178 2986
imp 2987 89
imp 2985 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
= 232 1508
imp 2994 89
all 2995
imp 2996 89
imp 2953 89
* 1508 1
= 2999 17
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 2997 3005
imp 3006 89
imp 2993 3007
imp 3008 89
imp 3009 89
imp 2954 3010
imp 3011 89
imp 3012 89
imp 2952 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 1667
all 3019
imp 2946 3020
all 3021
imp 2533 1051
imp 983 2551
all 3024
all 3025
imp 3026 1018
imp 3027 89
imp 3028 89
imp 247 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 1086
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 2575 5
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 1096 3047
imp 2574 3048
imp 3049 89
imp 3042 3050
imp 3051 89
imp 3052 89
imp 1054 3053
imp 3054 89
imp 3055 89
imp 3023 3056
imp 3057 89
+ 1925 1
= 3059 51
imp 3060 89
all 3061
imp 3062 89
imp 3063 191
v n17
* 5 3065
s 3066
+ 3067 1
= 3068 273
imp 3069 89
all 3070
imp 3071 89
+ 278 3066
= 127 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3072 3078
imp 3079 89
imp 266 3080
imp 755 3081
all 3082
all 3083
imp 3084 849
imp 3085 89
imp 3086 89
imp 247 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 1642
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
= 232 1925
imp 3101 89
all 3102
imp 3103 89
* 1925 1
= 3105 17
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 1550 3110
imp 3104 3111
imp 3112 89
imp 3100 3113
imp 3114 89
imp 3115 89
imp 1626 3116
imp 3117 89
imp 3118 89
imp 3064 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 1667
all 3125
imp 3058 3126
all 3127
all 3128
spec 1673 584 2627
spec 3129 869 3130
spec 3022 2757 3131
spec 2907 5 3132
= 2115 1401
imp 3134 89
all 3135
imp 3136 89
+ 1406 584
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 3145 89
imp 1527 3146
imp 3147 89
imp 3148 89
imp 247 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 2289 1051
imp 2358 1051
imp 983 2310
all 3160
all 3161
imp 3162 1018
imp 3163 89
imp 3164 89
imp 247 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
= 1030 591
imp 3174 89
imp 3173 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 2367 2343
imp 2336 3181
imp 3182 89
imp 3180 3183
imp 3184 89
imp 3185 89
imp 3159 3186
imp 3187 89
imp 3188 89
imp 3158 3189
imp 3190 89
= 169 1131
imp 3192 89
all 3193
imp 3194 89
imp 3195 1941
all 3196
all 3197
* 2204 5
s 3199
= 737 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 112
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 89
imp 3198 3214
imp 3215 89
imp 3216 89
imp 247 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
* 1 584
= 3226 0
imp 3227 2817
= 1030 830
imp 3229 89
imp 2856 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3227 89
imp 3236 2343
imp 2336 3237
imp 3238 89
imp 3235 3239
imp 3240 89
imp 3241 89
imp 3228 3242
imp 3243 89
imp 3244 89
imp 2818 3245
imp 3246 89
imp 3225 3247
imp 3191 3248
imp 2367 3249
imp 2336 3250
imp 2410 1053
imp 2479 1053
imp 1130 2431
all 3254
all 3255
imp 3256 1166
imp 3257 89
imp 3258 89
imp 247 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
= 1691 762
imp 3268 89
imp 3267 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 2459 127
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 2488 3279
imp 2457 3280
imp 3281 89
imp 3274 3282
imp 3283 89
imp 3284 89
imp 3253 3285
imp 3286 89
imp 3287 89
imp 3252 3288
imp 3289 89
= 18 0
imp 2410 3291
* 1 591
= 3293 0
imp 3294 3291
+ 762 591
= 169 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 2431
all 3301
all 3302
+ 584 267
s 3304
* 3305 5
s 3306
= 737 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 112
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 89
imp 3303 3321
imp 3322 89
imp 3323 89
imp 247 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
= 1691 984
imp 3333 89
imp 3332 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3294 89
imp 3340 3279
imp 2457 3341
imp 3342 89
imp 3339 3343
imp 3344 89
imp 3345 89
imp 3295 3346
imp 3347 89
imp 3348 89
imp 3292 3349
imp 3350 89
imp 2324 3351
imp 3290 3352
imp 2488 3353
imp 2457 3354
all 3355
= 762 0
imp 3357 89
imp 2533 1125
imp 3357 1125
imp 1395 2551
all 3361
all 3362
imp 3363 1415
imp 3364 89
imp 3365 89
imp 247 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
= 1030 795
imp 3375 89
imp 3374 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3358 2580
imp 2574 3382
imp 3383 89
imp 3381 3384
imp 3385 89
imp 3386 89
imp 3360 3387
imp 3388 89
imp 3389 89
imp 3359 3390
imp 3391 89
imp 2533 1689
* 1 762
= 3394 0
imp 3395 1689
imp 1698 2551
all 3397
all 3398
imp 3399 1719
imp 3400 89
imp 3401 89
imp 247 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
= 1030 1055
imp 3411 89
imp 3410 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3395 89
imp 3418 2580
imp 2574 3419
imp 3420 89
imp 3417 3421
imp 3422 89
imp 3423 89
imp 3396 3424
imp 3425 89
imp 3426 89
imp 3393 3427
imp 3428 89
imp 2445 3429
imp 3392 3430
imp 3358 3431
imp 2574 3432
all 3433
all 3434
= 795 0
imp 3436 89
imp 2951 1125
imp 3436 1125
imp 1395 2971
all 3440
all 3441
imp 3442 1415
imp 3443 89
imp 3444 89
imp 247 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 1030 1131
imp 3454 89
imp 3453 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
= 2999 112
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3437 3465
imp 2997 3466
imp 3467 89
imp 3460 3468
imp 3469 89
imp 3470 89
imp 3439 3471
imp 3472 89
imp 3473 89
imp 3438 3474
imp 3475 89
imp 2951 1689
* 1 795
= 3478 0
imp 3479 1689
imp 1698 2971
all 3481
all 3482
imp 3483 1719
imp 3484 89
imp 3485 89
imp 247 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 1030 1132
imp 3495 89
imp 3494 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3479 89
imp 3502 3465
imp 2997 3503
imp 3504 89
imp 3501 3505
imp 3506 89
imp 3507 89
imp 3480 3508
imp 3509 89
imp 3510 89
imp 3477 3511
imp 3512 89
imp 2565 3513
imp 3476 3514
imp 3437 3515
imp 2997 3516
all 3517
all 3518
all 3519
imp 3063 1125
imp 1395 3081
all 3522
all 3523
imp 3524 1415
imp 3525 89
imp 3526 89
imp 247 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 1540
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
= 3105 112
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 1550 3545
imp 3104 3546
imp 3547 89
imp 3540 3548
imp 3549 89
imp 3550 89
imp 1507 3551
imp 3552 89
imp 3553 89
imp 3521 3554
imp 3555 89
imp 3063 1689
imp 1698 3081
all 3558
all 3559
imp 3560 1719
imp 3561 89
imp 3562 89
imp 247 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 1732
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 1738 3545
imp 3104 3577
imp 3578 89
imp 3576 3579
imp 3580 89
imp 3581 89
imp 1693 3582
imp 3583 89
imp 3584 89
imp 3557 3585
imp 3586 89
imp 2985 3587
imp 3556 3588
imp 1550 3589
imp 3104 3590
all 3591
all 3592
all 3593
all 3594
spec 1758 584 2627
spec 3595 267 3596
spec 3520 1 3597
spec 3435 5 3598
spec 3356 127 3599
spec 3251 112 3600
= 51 584
imp 3602 89
= 304 591
imp 3604 89
all 3605
imp 3606 89
= 51 1
imp 3608 89
= 232 5
imp 3610 89
all 3611
imp 3612 89
imp 3609 3613
imp 317 3614
spec 210 51 2627
spec 3615 584 3616
= 0 584
imp 3618 89
= 2 591
imp 3620 89
all 3621
imp 3622 89
= 0 1
imp 3624 89
imp 3625 317
imp 97 3626
spec 210 0 2627
spec 3627 584 3628
spec 97 584 2627
mp 3623 3629 3630
refl 0
law 3632
subst 191 0 584 2627 3633
mp 2358 2627 3634
intro 3635
mp 3619 3631 3636
mp 3607 3617 3637
= 584 51
refl 51
law 3640
subst 952 51 584 2627 3641
mp 3639 2627 3642
intro 3643
mp 3603 3638 3644
mp 1967 3601 3645
mp 1998 3646 2627
mp 2014 3647 2627
mp 3157 3648 2627
mp 2815 3133 3649
spec 2756 17 3650
mp 2730 3651 2627
mp 37 2627 3652
intro 3653
gen 3654
mp 2016 2627 3655
intro 3656
dne 3657
mp 104 2627 3658
intro 3659
imp 1955 1784
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 1483 2003
imp 1967 3666
imp 3667 89
imp 3665 3668
imp 3669 89
imp 3670 89
imp 1768 3671
imp 3672 89
imp 3673 89
imp 1922 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 2324 1784
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 1483 2372
imp 2336 3685
imp 3686 89
imp 3684 3687
imp 3688 89
imp 3689 89
imp 1768 3690
imp 3691 89
imp 3692 89
imp 2290 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 191
spec 1806 267 2627
spec 3699 1 3700
imp 1051 191
= 1030 17
imp 3703 89
imp 2324 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 1051 89
imp 3710 2343
imp 2336 3711
imp 3712 89
imp 3709 3713
imp 3714 89
imp 3715 89
imp 3702 3716
imp 3717 89
imp 3718 89
imp 2290 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
subst 3724 127 0 2627 2627
mp 3679 3701 3725
refl 1
law 3727
subst 1667 1 0 3726 3728
= 1030 0
imp 3730 89
imp 1955 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 1483 1974
imp 1967 3737
imp 3738 89
imp 3736 3739
imp 3740 89
imp 3741 89
imp 1768 3742
imp 3743 89
imp 3744 89
imp 1922 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
spec 3699 5 3700
= 1691 17
imp 3752 89
imp 2324 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3710 2716
imp 2336 3759
imp 3760 89
imp 3758 3761
imp 3762 89
imp 3763 89
imp 3702 3764
imp 3765 89
imp 3766 89
imp 2290 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
* 17 127
= 326 0
= 1 267
refl 127
law 3776
subst 3775 127 0 2627 3777
mul0 17
law 3779
subst 3774 0 127 3778 3780
subst 3772 3773 0 3781 2627
mp 3750 3751 3782
subst 1616 0 1 3729 3783
mp 104 2627 3784
intro 3785
mp 1550 3660 3786
intro 3787
dne 3788
mp 104 2627 3789
intro 3790
= 869 1
imp 2386 3775
imp 2445 1815
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 1096 2493
imp 2457 3799
imp 3800 89
imp 3798 3801
imp 3802 89
imp 3803 89
imp 1813 3804
imp 3805 89
imp 3806 89
imp 2411 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 1667
all 3813
imp 1921 3814
spec 1843 267 2627
spec 3815 127 3816
= 584 1
= 1917 5
imp 3819 89
all 3820
imp 3821 89
imp 3818 3822
spec 110 267 2627
spec 3823 51 3824
mp 2699 3825 2627
mp 1504 3817 3826
spec 3793 1 3827
mp 2017 3828 2627
subst 1667 1 127 3829 3728
* 1 267
= 3831 267
= 1 112
= 232 1152
imp 3834 89
all 3835
imp 3836 89
+ 1157 51
= 17 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3837 3843
imp 3844 89
imp 3845 89
imp 1150 3846
imp 3847 89
imp 3848 89
imp 247 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
= 112 1
imp 1538 3858
imp 3157 3859
= 634 3200
imp 3861 89
all 3862
imp 3863 89
+ 3205 127
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3872 89
imp 3198 3873
imp 3874 89
imp 3875 89
imp 247 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3225 104
imp 3884 3885
all 3886
imp 3162 1227
imp 3888 89
imp 3889 89
imp 247 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3173 104
imp 3898 3899
all 3900
all 3901
spec 1243 267 2627
spec 3902 112 3903
spec 3887 17 3904
spec 3860 51 3905
mp 1916 3906 2627
imp 1395 287
all 3908
all 3909
= 232 1401
imp 3911 89
all 3912
imp 3913 89
+ 1406 51
= 17 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 89
imp 3910 3923
imp 3924 89
imp 3925 89
imp 247 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
= 1 584
refl 267
law 3936
subst 3935 267 51 2627 3937
spec 1890 112 2627
subst 3934 51 267 3938 3939
mp 3857 3907 3940
refl 17
law 3942
subst 3833 17 51 3941 3943
spec 56 127 2627
subst 3832 51 17 3944 3945
subst 3792 127 1 3830 3946
= 1178 2703
imp 3948 89
imp 2324 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 2711 2372
imp 2336 3955
imp 3956 89
imp 3954 3957
imp 3958 89
imp 3959 89
imp 2702 3960
imp 3961 89
imp 3962 89
imp 2290 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
= 1 869
imp 3968 3969
spec 3815 3773 3816
mp 1504 3971 3826
spec 3970 5 3972
mp 1988 3973 2627
subst 1616 3773 1 3947 3974
mp 104 2627 3975
intro 3976
mp 2700 3791 3977
intro 3978
dne 3979
intro 3980
intro 3981
intro 3982
gen 3983
gen 3984
gen 3985
intro 3986
gen 3987
gen 3988
gen 3989
mp 2027 2698 3990
intro 3991
= 169 635
imp 3993 89
all 3994
imp 3995 89
imp 3996 1860
all 3997
all 3998
s 371
* 4000 5
s 4001
= 232 4002
imp 4003 89
all 4004
imp 4005 89
* 1 4002
+ 4007 51
= 17 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4006 4013
imp 4014 89
imp 4015 89
imp 3999 4016
imp 4017 89
imp 4018 89
imp 247 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 1890 4027
all 4028
imp 251 1860
all 4030
all 4031
imp 4032 291
imp 4033 89
imp 4034 89
imp 247 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
ind 1890
spec 302 51 2627
mp 4043 4044 4045
imp 865 1860
all 4047
all 4048
imp 4049 968
imp 4050 89
imp 4051 89
imp 247 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
* 51 51
spec 56 51 2627
imp 755 1860
all 4063
all 4064
imp 4065 849
imp 4066 89
imp 4067 89
imp 247 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
* 112 51
s 4077
+ 4078 1
= 4079 874
imp 4080 89
all 4081
imp 4082 89
+ 879 4077
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4083 4089
imp 4090 89
imp 4091 89
imp 4049 4092
imp 4093 89
imp 4094 89
imp 247 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4076 4103
all 4104
spec 902 51 2627
spec 4105 1 4106
spec 4104 51 4107
mp 1890 4108 2627
subst 4060 4061 51 4062 4109
intro 4110
gen 4111
mp 4029 4046 4112
mp 1891 3992 4113
intro 4114
= 5 17
imp 1123 1051
imp 1125 1051
= 64 127
imp 4119 89
imp 1384 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 1190 1391
imp 1189 4126
imp 4127 89
imp 4125 4128
imp 4129 89
imp 4130 89
imp 4118 4131
imp 4132 89
imp 4133 89
imp 4117 4134
imp 4135 89
imp 1051 3833
imp 4136 4137
= 1 127
imp 1051 4139
imp 1606 4140
all 4141
imp 1921 1051
imp 983 1941
all 4144
all 4145
imp 4146 1018
imp 4147 89
imp 4148 89
imp 247 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 1086
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
= 1969 5
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 1096 4167
imp 1967 4168
imp 4169 89
imp 4162 4170
imp 4171 89
imp 4172 89
imp 1054 4173
imp 4174 89
imp 4175 89
imp 4143 4176
imp 4177 89
imp 4178 1761
all 4179
all 4180
spec 1765 112 2627
spec 4181 17 4182
spec 4142 1 4183
spec 4138 5 4184
mp 1836 4185 2627
imp 4136 4117
imp 1606 1568
all 4188
imp 4178 4143
all 4190
all 4191
spec 1117 112 2627
spec 4192 17 4193
spec 4189 1 4194
spec 4187 5 4195
mp 1836 4196 2627
mp 1050 4197 2627
mp 191 4186 4198
mp 4116 2627 4199
intro 4200
gen 4201
mp 1838 2627 4202
intro 4203
dne 4204
intro 4205
gen 4206
intro 4207
gen 4208
gen 4209
mp 1844 4115 4210
intro 4211
imp 1084 1473
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 1483 1102
imp 1095 4218
imp 4219 89
imp 4217 4220
imp 4221 89
imp 4222 89
imp 1471 4223
imp 4224 89
imp 4225 89
imp 1052 4226
imp 4227 89
imp 4228 3702
imp 1384 1473
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 1483 1391
imp 1189 4235
imp 4236 89
imp 4234 4237
imp 4238 89
imp 4239 89
imp 1471 4240
imp 4241 89
imp 4242 89
imp 4117 4243
imp 4244 89
imp 4245 3702
all 4246
imp 1583 1086
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 1096 1595
imp 1549 4253
imp 4254 89
imp 4252 4255
imp 4256 89
imp 4257 89
imp 1054 4258
imp 4259 89
imp 4260 89
imp 1568 4261
imp 4262 89
imp 4263 1761
all 4264
all 4265
spec 1765 17 2627
spec 4266 0 4267
spec 4247 1 4268
spec 4229 5 4269
mp 1801 4270 2627
imp 4228 1051
imp 4245 1051
all 4273
spec 1498 17 2627
spec 4274 1 4275
spec 4272 5 4276
mp 1801 4277 2627
mp 191 4271 4278
mp 1051 2627 4279
intro 4280
gen 4281
mp 1803 2627 4282
intro 4283
dne 4284
intro 4285
gen 4286
gen 4287
mp 1807 4212 4288
intro 4289
= 232 738
imp 4291 89
all 4292
imp 4293 89
+ 743 51
= 17 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
imp 4302 89
imp 1771 4303
imp 4304 89
imp 4305 89
imp 247 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 1538 1642
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 1655
imp 4320 89
imp 4321 89
imp 1507 4322
imp 4323 89
imp 4324 89
imp 1505 4325
imp 4326 89
imp 1177 4119
imp 4327 4328
all 4329
imp 1921 1053
imp 1989 1053
imp 2394 1166
imp 4333 89
imp 4334 89
imp 247 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 1992
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 2006
imp 4349 89
imp 4350 89
imp 4332 4351
imp 4352 89
imp 4353 89
imp 4331 4354
imp 4355 89
imp 1583 1584
imp 4356 4357
all 4358
all 4359
imp 2289 1053
imp 2517 1166
imp 4362 89
imp 4363 89
imp 247 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 1180
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 1190 2372
imp 2336 4378
imp 4379 89
imp 4377 4380
imp 4381 89
imp 4382 89
imp 1126 4383
imp 4384 89
imp 4385 89
imp 4361 4386
imp 4387 89
imp 4157 1085
imp 4388 4389
all 4390
all 4391
all 4392
spec 1250 112 2627
spec 4393 17 4394
spec 4360 5 4395
spec 4330 1 4396
spec 1246 51 4397
mp 1113 4398 2627
imp 583 1070
all 4400
all 4401
imp 4402 1879
imp 4403 89
imp 4404 89
imp 247 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
refl 5
law 4414
subst 1760 5 0 2627 4415
spec 302 112 2627
subst 4413 0 5 4416 4417
mp 4314 4399 4418
= 1 233
refl 55
law 4421
subst 4420 55 1 2661 4422
subst 104 55 17 4419 4423
intro 4424
intro 4425
gen 4426
gen 4427
gen 4428
gen 4429
mp 1766 4290 4430
intro 4431
= 133 0
imp 1921 4433
= 268 0
imp 4435 4433
+ 1131 762
= 169 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 1941
all 4442
all 4443
s 1279
* 4445 5
s 4446
= 737 4447
imp 4448 89
all 4449
imp 4450 89
* 1 4447
+ 4452 112
= 17 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4451 4458
imp 4459 89
imp 4460 89
imp 4444 4461
imp 4462 89
imp 4463 89
imp 247 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
* 17 584
= 1691 4473
imp 4474 89
imp 4472 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4435 89
= 1969 127
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4481 4486
imp 1967 4487
imp 4488 89
imp 4480 4489
imp 4490 89
imp 4491 89
imp 4436 4492
imp 4493 89
imp 4494 89
imp 4434 4495
imp 4496 89
= 232 51
imp 4498 89
all 4499
imp 4500 89
spec 181 51 2627
= 2285 5
imp 4503 89
all 4504
imp 4505 89
imp 4506 3613
imp 2336 4507
= 232 17
imp 4509 89
all 4510
imp 4511 89
imp 108 3613
imp 4512 4513
all 4514
spec 125 231 2627
spec 4515 584 4516
spec 4508 51 4517
mp 1967 4518 2627
mp 1921 4519 2627
mp 4501 4502 4520
intro 4521
dne 4522
intro 4523
mp 4434 2627 4524
= 0 268
= 304 4473
imp 4527 89
all 4528
imp 4529 89
imp 317 3625
spec 189 0 2627
spec 4531 268 4532
= 304 584
imp 4534 89
all 4535
imp 4536 89
= 304 148
imp 4538 89
all 4539
imp 4540 89
imp 317 4541
imp 565 4542
spec 324 5 2627
spec 4543 267 4544
imp 1572 1227
imp 4546 89
imp 4547 89
imp 247 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4343 317
imp 2324 317
all 4558
spec 1045 584 2627
= 304 231
imp 4561 89
all 4562
imp 4563 89
imp 3613 317
imp 4564 4565
imp 108 317
imp 313 4567
all 4568
spec 125 51 2627
spec 4569 231 4570
spec 4566 584 4571
spec 102 51 2627
mp 4564 4572 4573
mp 1967 4574 2627
mp 3607 4560 4575
spec 4559 17 4576
spec 4557 5 4577
mp 4556 4578 2627
mp 313 4545 4579
= 0 267
imp 4581 89
= 2 584
imp 4583 89
all 4584
imp 4585 89
spec 3627 267 3628
spec 97 267 2627
mp 4586 4587 4588
subst 191 0 267 2627 3633
mp 1989 2627 4590
intro 4591
mp 4582 4589 4592
mp 4537 4580 4593
mp 4530 4533 4594
= 1 4473
refl 268
law 4597
subst 4596 268 0 2627 4598
mp 4526 4595 4599
intro 4600
mp 4435 4601 2627
intro 4602
dne 4603
intro 4604
mp 4436 2627 4605
= 2664 1705
imp 4607 89
all 4608
imp 4609 89
+ 1710 2662
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 89
imp 1701 4619
imp 4620 89
imp 4621 89
imp 247 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
* 64 112
= 4631 268
imp 4632 89
imp 4630 4633
imp 4634 89
spec 4478 64 2627
s 2081
+ 4637 1
= 4638 4447
imp 4639 89
all 4640
imp 4641 89
+ 4452 2081
= 17 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 89
imp 4444 4651
imp 4652 89
imp 4653 89
imp 247 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4343 4662
+ 1508 584
= 169 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 2310
all 4669
all 4670
+ 795 127
s 4672
* 4673 5
s 4674
= 1289 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 1287
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
imp 4688 89
imp 4671 4689
imp 4690 89
imp 4691 89
imp 247 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 2324 4700
all 4701
+ 1925 584
= 169 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 2431
all 4708
all 4709
+ 1131 127
s 4711
* 4712 5
s 4713
= 1289 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 1287
= 17 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 89
imp 4710 4728
imp 4729 89
imp 4730 89
imp 247 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 2445 4739
all 4740
all 4741
imp 3225 4742
imp 1283 2551
all 4744
all 4745
imp 4746 1307
imp 4747 89
imp 4748 89
imp 247 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 2565 4757
all 4758
all 4759
imp 2324 4760
all 4761
spec 1324 584 2627
spec 4762 127 4763
spec 4743 1 4764
mp 1538 4765 2627
spec 4702 17 4766
spec 4663 5 4767
mp 4556 4768 2627
mp 4630 2627 4769
* 5 17
* 4771 127
= 4772 1
* 5 1030
* 5 127
* 17 4775
= 4776 70
refl 4774
law 4778
subst 4777 1030 267 2627 4779
* 5 112
* 1 4781
= 1 4776
= 4776 1
* 4771 1
* 5 70
= 4785 4786
spec 86 1 2627
spec 85 5 4788
spec 4787 112 4789
* 59 112
* 69 127
= 4792 1691
= 70 1178
spec 66 5 2627
spec 4794 1 4795
refl 4791
law 4797
subst 4793 59 64 4796 4798
= 1 4792
* 148 1
* 112 59
= 4801 4802
all 4803
spec 86 5 2627
spec 4804 1 4805
spec 84 112 4806
subst 4800 4791 4774 4807 4798
subst 4784 4791 4631 4799 4808
subst 4784 4631 4782 4790 4809
subst 4783 4774 4782 4810 4779
subst 4773 4782 4774 4811 4790
subst 4773 4774 268 4780 4812
mp 4632 4770 4813
intro 4814
mp 4635 4636 4815
intro 4816
mp 4480 2627 4817
imp 1921 1506
imp 1989 1506
= 1691 584
imp 4821 89
imp 3225 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 1998 4486
imp 1967 4828
imp 4829 89
imp 4827 4830
imp 4831 89
imp 4832 89
imp 4820 4833
imp 4834 89
imp 4835 89
imp 4819 4836
imp 4837 89
imp 2289 1989
imp 2358 1989
= 169 1508
imp 4841 89
all 4842
imp 4843 89
imp 4844 2310
all 4845
all 4846
s 795
* 4848 5
s 4849
= 737 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 112
= 17 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
imp 4863 89
imp 4847 4864
imp 4865 89
imp 4866 89
imp 247 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
= 64 591
imp 4876 89
imp 4875 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 2367 2868
imp 2336 4883
imp 4884 89
imp 4882 4885
imp 4886 89
imp 4887 89
imp 4840 4888
imp 4889 89
imp 4890 89
imp 4839 4891
imp 4892 89
imp 4893 4884
imp 2479 1051
= 64 762
imp 4896 89
imp 2923 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 2488 2935
imp 2457 4903
imp 4904 89
imp 4902 4905
imp 4906 89
imp 4907 89
imp 4895 4908
imp 4909 89
imp 4910 89
imp 2908 4911
imp 4912 89
imp 4913 4904
all 4914
imp 3058 3049
all 4916
all 4917
spec 1456 584 2627
spec 4918 267 4919
spec 4915 127 4920
spec 4894 112 4921
mp 4838 4922 2627
mp 1967 4923 2627
mp 1998 4924 2627
intro 4925
intro 4926
mp 4488 4818 4927
intro 4928
mp 4491 4606 4929
intro 4930
mp 4494 4525 4931
intro 4932
intro 4933
mp 1539 2627 2627
intro 4935
intro 4936
mp 1541 2627 4937
intro 4938
dne 4939
mp 1539 4934 4940
intro 4941
mp 1538 2627 2627
intro 4943
intro 4944
mp 1541 2627 4945
intro 4946
dne 4947
mp 1538 4942 4948
intro 4949
mp 1542 4950 2627
mp 4497 2627 4951
intro 4952
gen 4953
mp 1544 2627 4954
intro 4955
dne 4956
intro 4957
mp 1558 2627 2627
intro 4959
intro 4960
mp 1560 2627 4961
intro 4962
dne 4963
mp 1558 4958 4964
intro 4965
mp 1545 2627 2627
intro 4967
intro 4968
mp 1560 2627 4969
intro 4970
dne 4971
mp 1545 4966 4972
intro 4973
mp 1561 2627 2627
intro 4975
intro 4976
mp 1563 2627 4977
intro 4978
dne 4979
mp 1561 4974 4980
intro 4981
mp 1507 2627 2627
intro 4983
intro 4984
mp 1563 2627 4985
intro 4986
dne 4987
mp 1507 4982 4988
intro 4989
mp 1564 2627 2627
intro 4991
intro 4992
mp 1566 2627 4993
intro 4994
dne 4995
mp 1564 4990 4996
intro 4997
mp 1505 2627 2627
intro 4999
intro 5000
mp 1566 2627 5001
intro 5002
dne 5003
mp 1505 4998 5004
intro 5005
mp 1567 5006 2627
intro 5007
intro 5008
intro 5009
intro 5010
gen 5011
gen 5012
gen 5013
gen 5014
gen 5015
gen 5016
mp 1759 4432 5017
intro 5018
imp 1989 1051
= 1030 584
imp 5021 89
imp 4157 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 1998 1974
imp 1967 5028
imp 5029 89
imp 5027 5030
imp 5031 89
imp 5032 89
imp 5020 5033
imp 5034 89
imp 5035 89
imp 4143 5036
imp 5037 89
= 64 584
imp 5039 89
imp 3225 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 1998 4167
imp 1967 5046
imp 5047 89
imp 5045 5048
imp 5049 89
imp 5050 89
imp 4820 5051
imp 5052 89
imp 5053 89
imp 4819 5054
imp 5055 89
imp 5056 1616
imp 5038 5057
imp 2358 1053
= 1691 591
imp 5060 89
imp 4372 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 2367 2716
imp 2336 5067
imp 5068 89
imp 5066 5069
imp 5070 89
imp 5071 89
imp 5059 5072
imp 5073 89
imp 5074 89
imp 4361 5075
imp 5076 89
imp 3173 4877
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 4885
imp 5083 89
imp 5084 89
imp 3159 5085
imp 5086 89
imp 5087 89
imp 3158 5088
imp 5089 89
imp 5090 3858
imp 5077 5091
all 5092
imp 2410 1125
imp 2479 1125
imp 1395 2431
all 5096
all 5097
imp 5098 1415
imp 5099 89
imp 5100 89
imp 247 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
= 1030 762
imp 5110 89
imp 5109 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 2488 2464
imp 2457 5117
imp 5118 89
imp 5116 5119
imp 5120 89
imp 5121 89
imp 5095 5122
imp 5123 89
imp 5124 89
imp 5094 5125
imp 5126 89
imp 4913 1616
imp 5127 5128
all 5129
all 5130
imp 3357 1051
= 64 795
imp 5133 89
imp 3037 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 3358 3047
imp 2574 5140
imp 5141 89
imp 5139 5142
imp 5143 89
imp 5144 89
imp 5132 5145
imp 5146 89
imp 5147 89
imp 3023 5148
imp 5149 89
imp 5150 1616
imp 3392 5151
all 5152
all 5153
all 5154
imp 3453 1540
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 1550 3465
imp 2997 5161
imp 5162 89
imp 5160 5163
imp 5164 89
imp 5165 89
imp 1507 5166
imp 5167 89
imp 5168 89
imp 3438 5169
imp 5170 89
imp 2951 1051
imp 983 2971
all 5173
all 5174
imp 5175 1018
imp 5176 89
imp 5177 89
imp 247 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 1585
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
= 2999 5
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 1550 5196
imp 2997 5197
imp 5198 89
imp 5191 5199
imp 5200 89
imp 5201 89
imp 1569 5202
imp 5203 89
imp 5204 89
imp 5172 5205
imp 5206 89
imp 5207 1616
imp 5171 5208
all 5209
all 5210
all 5211
all 5212
spec 1623 267 2627
spec 5213 127 5214
spec 5155 1 5215
spec 5131 5 5216
spec 5093 112 5217
spec 5058 17 5218
mp 1663 5219 2627
mp 1567 5220 2627
mp 4116 2627 5221
intro 5222
gen 5223
mp 1665 2627 5224
intro 5225
dne 5226
intro 5227
gen 5228
intro 5229
gen 5230
gen 5231
gen 5232
gen 5233
mp 1674 5019 5234
intro 5235
imp 1538 89
all 5237
imp 1955 89
all 5239
imp 5240 89
spec 907 267 2627
spec 5241 112 5242
spec 198 1 2627
spec 4531 1 4532
= 3831 591
imp 5246 89
imp 4875 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
= 2338 267
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 2367 5257
imp 2336 5258
imp 5259 89
imp 5252 5260
imp 5261 89
imp 5262 89
imp 4840 5263
imp 5264 89
imp 5265 89
imp 4839 5266
imp 5267 89
imp 3225 317
imp 5268 5269
imp 2410 2358
imp 2479 2358
= 169 1925
imp 5273 89
all 5274
imp 5275 89
imp 5276 2431
all 5277
all 5278
s 1131
* 5280 5
s 5281
= 737 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 112
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
imp 5295 89
imp 5279 5296
imp 5297 89
imp 5298 89
imp 247 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 2482
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 2496
imp 5313 89
imp 5314 89
imp 5272 5315
imp 5316 89
imp 5317 89
imp 5271 5318
imp 5319 89
imp 4875 317
imp 5320 5321
all 5322
imp 2533 1053
imp 3357 1053
imp 1130 2551
all 5326
all 5327
imp 5328 1166
imp 5329 89
imp 5330 89
imp 247 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
= 1178 795
imp 5340 89
imp 5339 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 3358 2604
imp 2574 5347
imp 5348 89
imp 5346 5349
imp 5350 89
imp 5351 89
imp 5325 5352
imp 5353 89
imp 5354 89
imp 5324 5355
imp 5356 89
imp 2923 317
imp 5357 5358
all 5359
all 5360
imp 2951 1053
imp 1130 2971
all 5363
all 5364
imp 5365 1166
imp 5366 89
imp 5367 89
imp 247 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 1180
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 1190 3004
imp 2997 5382
imp 5383 89
imp 5381 5384
imp 5385 89
imp 5386 89
imp 1126 5387
imp 5388 89
imp 5389 89
imp 5362 5390
imp 5391 89
imp 3037 317
imp 5392 5393
all 5394
all 5395
all 5396
spec 1213 584 2627
spec 5397 267 5398
spec 5361 127 5399
spec 5323 112 5400
spec 5270 1 5401
mp 4838 5402 2627
mp 1538 5403 2627
mp 317 5245 5404
subst 1667 1 0 2627 3728
mp 3624 5405 5406
intro 5407
mp 192 5244 5408
= 127 17
* 127 193
= 5411 220
* 267 193
* 112 193
= 5413 5414
= 267 112
imp 5415 5416
* 584 193
= 5418 221
= 584 5
imp 5419 5420
all 5421
spec 229 127 2627
spec 5422 17 5423
spec 5417 1 5424
= 1191 326
* 267 17
= 5427 1
* 17 267
= 5429 1
= 591 1
= 1 421
= 326 1030
spec 66 17 2627
spec 5433 5 5434
refl 69
law 5436
subst 5432 69 4771 5435 5437
* 17 112
= 1 5439
imp 2394 1341
imp 5441 89
imp 5442 89
imp 247 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 2289 1125
imp 2358 1125
imp 1395 2310
all 5454
all 5455
imp 5456 1415
imp 5457 89
imp 5458 89
imp 247 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 3175
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 3183
imp 5473 89
imp 5474 89
imp 5453 5475
imp 5476 89
imp 5477 89
imp 5452 5478
imp 5479 89
imp 2410 1506
imp 2479 1506
imp 3195 2431
all 5483
all 5484
imp 5485 3214
imp 5486 89
imp 5487 89
imp 247 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 3269
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 3282
imp 5502 89
imp 5503 89
imp 5482 5504
imp 5505 89
imp 5506 89
imp 5481 5507
imp 5508 89
imp 5467 3174
imp 5509 5510
imp 2533 1989
imp 3357 1989
imp 4844 2551
all 5514
all 5515
imp 5516 4864
imp 5517 89
imp 5518 89
imp 247 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 5341
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 5349
imp 5533 89
imp 5534 89
imp 5513 5535
imp 5536 89
imp 5537 89
imp 5512 5538
imp 5539 89
imp 5496 4896
imp 5540 5541
all 5542
imp 3436 1053
= 1178 1131
imp 5545 89
imp 5376 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 3437 3004
imp 2997 5552
imp 5553 89
imp 5551 5554
imp 5555 89
imp 5556 89
imp 5544 5557
imp 5558 89
imp 5559 89
imp 5362 5560
imp 5561 89
imp 3037 5133
imp 5562 5563
all 5564
all 5565
imp 3063 1053
imp 1130 3081
all 5568
all 5569
imp 5570 1166
imp 5571 89
imp 5572 89
imp 247 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 1180
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 1190 3110
imp 3104 5587
imp 5588 89
imp 5586 5589
imp 5590 89
imp 5591 89
imp 1126 5592
imp 5593 89
imp 5594 89
imp 5567 5595
imp 5596 89
imp 5186 1085
imp 5597 5598
all 5599
all 5600
all 5601
spec 1250 591 2627
spec 5602 584 5603
spec 5566 112 5604
spec 5543 17 5605
spec 5511 5 5606
mp 5480 5607 2627
imp 583 2310
all 5609
all 5610
= 1892 1865
imp 5612 89
all 5613
imp 5614 89
+ 1870 267
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
imp 5623 89
imp 5611 5624
imp 5625 89
imp 5626 89
imp 247 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
= 3226 762
imp 5636 89
imp 5307 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
= 2459 584
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 2488 5647
imp 2457 5648
imp 5649 89
imp 5642 5650
imp 5651 89
imp 5652 89
imp 5272 5653
imp 5654 89
imp 5655 89
imp 5271 5656
imp 5657 89
imp 5496 4897
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 4905
imp 5664 89
imp 5665 89
imp 5482 5666
imp 5667 89
imp 5668 89
imp 5481 5669
imp 5670 89
= 584 127
imp 5671 5672
imp 5658 5673
imp 2533 2479
imp 3357 2479
= 169 2294
imp 5677 89
all 5678
imp 5679 89
imp 5680 2551
all 5681
all 5682
s 1508
* 5684 5
s 5685
= 737 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 112
= 17 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
imp 5699 89
imp 5683 5700
imp 5701 89
imp 5702 89
imp 247 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
= 3293 795
imp 5712 89
imp 5711 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
= 2575 591
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 3358 5723
imp 2574 5724
imp 5725 89
imp 5718 5726
imp 5727 89
imp 5728 89
imp 5676 5729
imp 5730 89
imp 5731 89
imp 5675 5732
imp 5733 89
= 591 5
imp 5150 5735
imp 5734 5736
all 5737
imp 2951 3357
imp 3436 3357
= 169 2415
imp 5741 89
all 5742
imp 5743 89
imp 5744 2971
all 5745
all 5746
s 1925
* 5748 5
s 5749
= 737 5750
imp 5751 89
all 5752
imp 5753 89
* 1 5750
+ 5755 112
= 17 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
imp 5763 89
imp 5747 5764
imp 5765 89
imp 5766 89
imp 247 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 3455
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 3468
imp 5781 89
imp 5782 89
imp 5740 5783
imp 5784 89
imp 5785 89
imp 5739 5786
imp 5787 89
imp 3436 1051
= 64 1131
imp 5790 89
imp 5186 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 3437 5196
imp 2997 5797
imp 5798 89
imp 5796 5799
imp 5800 89
imp 5801 89
imp 5789 5802
imp 5803 89
imp 5804 89
imp 5172 5805
imp 5806 89
= 762 5
imp 5807 5808
imp 5788 5809
all 5810
all 5811
= 1131 0
imp 5813 1125
= 1030 1508
imp 5815 89
imp 3535 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5813 89
imp 5822 3545
imp 3104 5823
imp 5824 89
imp 5821 5825
imp 5826 89
imp 5827 89
imp 5814 5828
imp 5829 89
imp 5830 89
imp 3521 5831
imp 5832 89
imp 3063 1051
imp 5813 1051
imp 983 3081
all 5836
all 5837
imp 5838 1018
imp 5839 89
imp 5840 89
imp 247 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 64 1508
imp 5850 89
imp 5849 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
= 3105 5
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5822 5861
imp 3104 5862
imp 5863 89
imp 5856 5864
imp 5865 89
imp 5866 89
imp 5835 5867
imp 5868 89
imp 5869 89
imp 5834 5870
imp 5871 89
imp 5872 1607
imp 5833 5873
all 5874
all 5875
all 5876
+ 2294 1
= 5878 51
imp 5879 89
all 5880
imp 5881 89
imp 5882 1125
v n18
* 5 5884
s 5885
+ 5886 1
= 5887 273
imp 5888 89
all 5889
imp 5890 89
+ 278 5885
= 127 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
imp 266 5899
imp 1395 5900
all 5901
all 5902
imp 5903 1415
imp 5904 89
imp 5905 89
imp 247 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 1540
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
= 232 2294
imp 5920 89
all 5921
imp 5922 89
* 2294 1
= 5924 112
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 1550 5929
imp 5923 5930
imp 5931 89
imp 5919 5932
imp 5933 89
imp 5934 89
imp 1507 5935
imp 5936 89
imp 5937 89
imp 5883 5938
imp 5939 89
imp 5882 1051
imp 983 5900
all 5942
all 5943
imp 5944 1018
imp 5945 89
imp 5946 89
imp 247 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 1585
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
= 5924 5
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 1550 5965
imp 5923 5966
imp 5967 89
imp 5960 5968
imp 5969 89
imp 5970 89
imp 1569 5971
imp 5972 89
imp 5973 89
imp 5941 5974
imp 5975 89
imp 5976 1607
imp 5940 5977
all 5978
all 5979
all 5980
all 5981
spec 1614 591 2627
spec 5982 584 5983
spec 5877 267 5984
spec 5812 127 5985
spec 5738 112 5986
spec 5674 17 5987
mp 5268 5988 2627
mp 5480 5989 2627
subst 5635 267 112 5990 2627
mp 5451 5608 5991
refl 4771
law 5993
subst 5440 4771 584 5992 5994
subst 5431 4771 69 5438 5995
imp 4875 5246
imp 5658 5997
imp 5711 5341
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 5349
imp 6004 89
imp 6005 89
imp 5676 6006
imp 6007 89
imp 6008 89
imp 5675 6009
imp 6010 89
imp 5307 4896
imp 6011 6012
all 6013
spec 5566 267 5604
spec 6014 127 6015
spec 5998 5 6016
mp 5268 6017 2627
mp 3884 6018 2627
subst 5430 584 69 5996 6019
= 1191 3831
spec 66 127 2627
spec 6021 5 6022
subst 5428 4775 69 6020 6023
subst 5426 5 193 2627 6024
mp 5412 5425 6025
mp 5410 2627 6026
intro 6027
gen 6028
mp 196 5409 6029
intro 6030
dne 6031
mp 1607 2627 6032
intro 6033
gen 6034
mp 5238 5243 6035
intro 6036
dne 6037
intro 6038
intro 6039
gen 6040
gen 6041
gen 6042
gen 6043
gen 6044
gen 6045
mp 1624 5236 6046
intro 6047
imp 1504 89
= 25 127
imp 6050 89
all 6051
imp 6052 89
= 1119 5
imp 6054 89
all 6055
imp 6056 89
= 8 267
imp 6058 89
all 6059
imp 6060 89
= 127 1
imp 6061 6062
imp 6057 6063
spec 214 112 2627
spec 6064 5 6065
= 59 584
imp 6067 89
all 6068
imp 6069 89
imp 1538 6070
all 6071
imp 6072 1432
imp 1432 6072
imp 6074 89
imp 6073 6075
all 4357
imp 4343 5039
all 6078
= 59 591
imp 6080 89
all 6081
imp 6082 89
imp 3225 6083
all 6084
= 1119 112
imp 6086 89
all 6087
imp 6088 89
imp 6085 6089
imp 6089 6085
imp 6091 89
imp 6090 6092
imp 6093 89
imp 4167 6094
imp 6079 6095
imp 1998 6096
imp 1967 6097
imp 3173 4876
all 6099
= 59 762
imp 6101 89
all 6102
imp 6103 89
imp 4875 6104
all 6105
= 1500 17
imp 6107 89
all 6108
imp 6109 89
imp 6106 6110
imp 6110 6106
imp 6112 89
imp 6111 6113
imp 6114 89
imp 2868 6115
imp 6100 6116
imp 2367 6117
imp 2336 6118
all 6119
imp 2923 1085
all 6121
imp 5307 569
all 6123
= 1917 17
imp 6125 89
all 6126
imp 6127 89
imp 6124 6128
imp 6128 6124
imp 6130 89
imp 6129 6131
imp 6132 89
imp 2935 6133
imp 6122 6134
imp 1096 6135
imp 2457 6136
all 6137
all 6138
imp 3037 1085
all 6140
imp 3374 569
all 6142
imp 6143 1432
imp 1432 6143
imp 6145 89
imp 6144 6146
imp 6147 89
imp 3047 6148
imp 6141 6149
imp 1096 6150
imp 2574 6151
all 6152
all 6153
all 6154
spec 1445 267 2627
spec 6155 112 6156
spec 6139 127 6157
spec 6120 5 6158
spec 6098 1 6159
imp 3822 89
= 7 591
imp 6162 89
all 6163
imp 6164 89
imp 6161 6165
spec 631 267 2627
spec 6166 51 6167
mp 6049 6168 2627
mp 1549 6160 6169
mp 1550 6170 2627
imp 4343 5040
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 5048
imp 6177 89
imp 6178 89
imp 4332 6179
imp 6180 89
imp 6181 89
imp 4331 6182
imp 6183 89
imp 6184 6079
imp 5090 6100
all 6186
imp 2923 1086
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 1096 2935
imp 2457 6193
imp 6194 89
imp 6192 6195
imp 6196 89
imp 6197 89
imp 1054 6198
imp 6199 89
imp 6200 89
imp 2908 6201
imp 6202 89
imp 6203 6122
all 6204
all 6205
spec 1451 267 2627
spec 6206 127 6207
spec 6187 5 6208
spec 6185 1 6209
mp 1606 6210 2627
mp 6077 6171 6211
imp 6184 5047
imp 5090 4884
all 6214
imp 6203 6194
all 6216
all 6217
spec 1456 267 2627
spec 6218 127 6219
spec 6215 5 6220
spec 6213 1 6221
mp 1606 6222 2627
mp 1549 6223 6169
mp 1550 6224 2627
mp 1595 6212 6225
mp 6073 2627 2627
intro 6227
intro 6228
mp 6076 6226 6229
intro 6230
dne 6231
imp 5056 6085
imp 3173 6104
all 6234
imp 5090 6235
all 6236
imp 2923 569
all 6238
imp 6203 6239
all 6240
all 6241
spec 1463 267 2627
spec 6242 127 6243
spec 6237 112 6244
spec 6233 17 6245
mp 1567 6246 2627
mp 6072 6232 6247
mp 1432 6066 6248
imp 1583 6070
all 6250
imp 6251 6053
imp 6053 6251
imp 6253 89
imp 6252 6254
imp 1538 1539
all 6256
imp 3225 5039
all 6258
imp 4343 6083
all 6260
= 113 267
imp 6262 89
all 6263
imp 6264 89
imp 6261 6265
imp 6265 6261
imp 6267 89
imp 6266 6268
imp 6269 89
imp 4167 6270
imp 6259 6271
imp 1998 6272
imp 1967 6273
imp 5467 6104
all 6275
imp 6276 1432
imp 1432 6276
imp 6278 89
imp 6277 6279
imp 6280 89
imp 2868 6281
imp 6100 6282
imp 2367 6283
imp 2336 6284
all 6285
imp 5496 569
all 6287
= 1119 17
imp 6289 89
all 6290
imp 6291 89
imp 6288 6292
imp 6292 6288
imp 6294 89
imp 6293 6295
imp 6296 89
imp 2935 6297
imp 6122 6298
imp 1096 6299
imp 2457 6300
all 6301
all 6302
spec 6155 5 6156
spec 6303 127 6304
spec 6286 112 6305
spec 6274 17 6306
mp 1549 6307 6169
mp 1550 6308 2627
imp 5056 6259
spec 6187 112 6208
spec 6310 17 6311
mp 1567 6312 2627
mp 6257 6309 6313
imp 5056 5047
spec 6215 112 6220
spec 6315 17 6316
mp 1567 6317 2627
mp 1549 6318 6169
mp 1550 6319 2627
mp 1556 6314 6320
mp 6252 2627 2627
intro 6322
intro 6323
mp 6255 6321 6324
intro 6325
dne 6326
imp 6184 6261
spec 6237 5 6244
spec 6328 1 6329
mp 1606 6330 2627
mp 6251 6327 6331
mp 6053 6249 6332
mp 1607 2627 6333
intro 6334
imp 1583 1473
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 1483 1595
imp 1549 6341
imp 6342 89
imp 6340 6343
imp 6344 89
imp 6345 89
imp 1471 6346
imp 6347 89
imp 6348 89
imp 1568 6349
imp 6350 89
imp 1470 1053
imp 4343 1473
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 1483 4167
imp 1967 6358
imp 6359 89
imp 6357 6360
imp 6361 89
imp 6362 89
imp 6352 6363
imp 6364 89
imp 6365 89
imp 4331 6366
imp 6367 89
imp 6368 1053
imp 3173 1473
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 1483 2868
imp 2336 6375
imp 6376 89
imp 6374 6377
imp 6378 89
imp 6379 89
imp 1471 6380
imp 6381 89
imp 6382 89
imp 3158 6383
imp 6384 89
imp 6385 1051
all 6386
spec 1498 267 2627
spec 6387 5 6388
spec 6369 1 6389
imp 191 1053
= 1178 5
imp 6392 89
imp 4343 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 192 2003
imp 1967 6399
imp 6400 89
imp 6398 6401
imp 6402 89
imp 6403 89
imp 6391 6404
imp 6405 89
imp 6406 89
imp 4331 6407
imp 6408 89
subst 6409 127 0 2627 2627
mp 6351 6390 6410
subst 1760 5 0 6411 4415
imp 1470 1125
imp 1538 3731
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 1483 1556
imp 1549 6419
imp 6420 89
imp 6418 6421
imp 6422 89
imp 6423 89
imp 6413 6424
imp 6425 89
imp 6426 89
imp 1505 6427
imp 6428 89
imp 1470 1506
imp 3225 1473
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 6360
imp 6436 89
imp 6437 89
imp 6430 6438
imp 6439 89
imp 6440 89
imp 4819 6441
imp 6442 89
imp 6443 1506
spec 6387 112 6388
spec 6444 17 6445
imp 191 1506
= 1691 5
imp 6448 89
imp 3225 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 192 4486
imp 1967 6455
imp 6456 89
imp 6454 6457
imp 6458 89
imp 6459 89
imp 6447 6460
imp 6461 89
imp 6462 89
imp 4819 6463
imp 6464 89
subst 6465 127 0 2627 2627
mp 6429 6446 6466
subst 6062 0 5 6412 6467
mp 1607 2627 6468
intro 6469
mp 1550 6335 6470
intro 6471
dne 6472
mp 1607 2627 6473
intro 6474
imp 6184 4331
imp 5090 3158
all 6477
imp 6203 2908
all 6479
all 6480
spec 1117 267 2627
spec 6481 127 6482
spec 6478 5 6483
spec 6476 1 6484
mp 1606 6485 2627
mp 1504 6486 2627
subst 1760 5 0 6487 4415
imp 5056 4819
spec 6478 112 6483
spec 6489 17 6490
mp 1567 6491 2627
mp 1504 6492 2627
subst 6062 0 5 6488 6493
mp 1607 2627 6494
intro 6495
mp 6049 6475 6496
intro 6497
dne 6498
intro 6499
intro 6500
gen 6501
gen 6502
gen 6503
gen 6504
gen 6505
gen 6506
mp 1615 6048 6507
intro 6508
mp 1470 2627 3633
intro 6510
mp 1486 2627 2627
intro 6512
intro 6513
mp 1488 2627 6514
intro 6515
dne 6516
mp 1486 6511 6517
intro 6518
mp 1478 2627 2627
intro 6520
intro 6521
mp 1488 2627 6522
intro 6523
dne 6524
mp 1478 6519 6525
intro 6526
mp 1489 2627 2627
intro 6528
intro 6529
mp 1491 2627 6530
intro 6531
dne 6532
mp 1489 6527 6533
intro 6534
mp 1471 2627 2627
intro 6536
intro 6537
mp 1491 2627 6538
intro 6539
dne 6540
mp 1471 6535 6541
intro 6542
mp 1492 2627 2627
intro 6544
intro 6545
mp 1494 2627 6546
intro 6547
dne 6548
mp 1492 6543 6549
intro 6550
mp 1469 2627 2627
intro 6552
intro 6553
mp 1494 2627 6554
intro 6555
dne 6556
mp 1469 6551 6557
intro 6558
mp 1495 6559 2627
intro 6560
gen 6561
gen 6562
gen 6563
mp 1499 6509 6564
intro 6565
spec 567 5 2627
imp 1177 1179
imp 1567 6568
imp 3225 1992
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 2006
imp 6575 89
imp 6576 89
imp 4820 6577
imp 6578 89
imp 6579 89
imp 4819 6580
imp 6581 89
imp 1538 1584
imp 6582 6583
all 6584
imp 4372 2361
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 2375
imp 6591 89
imp 6592 89
imp 5059 6593
imp 6594 89
imp 6595 89
imp 4361 6596
imp 6597 89
imp 4157 5039
imp 6598 6599
all 6600
all 6601
imp 3267 1180
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 1190 2493
imp 2457 6608
imp 6609 89
imp 6607 6610
imp 6611 89
imp 6612 89
imp 1126 6613
imp 6614 89
imp 6615 89
imp 3252 6616
imp 6617 89
imp 3173 1085
imp 6618 6619
all 6620
all 6621
all 6622
spec 1250 127 2627
spec 6623 112 6624
spec 6602 17 6625
spec 6585 5 6626
spec 6569 1 6627
mp 1207 6628 2627
mp 1084 6629 2627
mp 1085 6567 6630
intro 6631
intro 6632
gen 6633
intro 6634
gen 6635
gen 6636
gen 6637
gen 6638
mp 1464 6566 6639
intro 6640
mp 1095 2627 2627
mp 1096 6642 2627
intro 6643
mp 1104 2627 2627
intro 6645
intro 6646
mp 1106 2627 6647
intro 6648
dne 6649
mp 1104 6644 6650
intro 6651
mp 1091 2627 2627
intro 6653
intro 6654
mp 1106 2627 6655
intro 6656
dne 6657
mp 1091 6652 6658
intro 6659
mp 1107 2627 2627
intro 6661
intro 6662
mp 1109 2627 6663
intro 6664
dne 6665
mp 1107 6660 6666
intro 6667
mp 1054 2627 2627
intro 6669
intro 6670
mp 1109 2627 6671
intro 6672
dne 6673
mp 1054 6668 6674
intro 6675
mp 1110 2627 2627
intro 6677
intro 6678
mp 1112 2627 6679
intro 6680
dne 6681
mp 1110 6676 6682
intro 6683
mp 1052 2627 2627
intro 6685
intro 6686
mp 1112 2627 6687
intro 6688
dne 6689
mp 1052 6684 6690
intro 6691
mp 1113 6692 2627
intro 6693
intro 6694
intro 6695
gen 6696
gen 6697
gen 6698
gen 6699
mp 1457 6641 6700
intro 6701
intro 6630
gen 6703
intro 6704
gen 6705
gen 6706
gen 6707
gen 6708
mp 1452 6702 6709
intro 6710
imp 1384 89
all 6712
imp 1640 89
all 6714
imp 6715 89
spec 907 127 2627
spec 6716 5 6717
imp 3195 1524
all 6719
all 6720
imp 6721 3214
imp 6722 89
imp 6723 89
imp 247 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
spec 5241 127 5242
= 4771 127
* 17 591
* 6737 1
= 6738 267
imp 6739 89
all 6740
imp 6741 89
= 6738 5439
imp 6743 89
all 6744
imp 6745 89
* 112 762
* 6747 1
= 6748 148
imp 6749 89
all 6750
imp 6751 89
imp 6752 2867
imp 1096 6753
* 146 1
* 127 5
= 6755 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 1255
imp 1190 6761
all 6762
spec 1369 5 2627
spec 6763 584 6764
spec 6754 17 6765
= 267 1
spec 49 17 2627
subst 3730 0 5 4416 6768
subst 5440 4771 127 2627 5994
subst 6767 4771 0 6769 6770
mp 1506 2627 6771
intro 6772
mp 3710 6766 6773
= 6748 5
imp 6775 89
all 6776
imp 6777 89
subst 6778 127 4771 6770 2627
mp 6746 6774 6779
mp 1973 2627 6780
intro 6781
= 6738 5
imp 6783 89
all 6784
imp 6785 89
= 6748 17
imp 6787 89
all 6788
imp 6789 89
imp 1255 6778
imp 6790 6791
* 127 795
* 6793 1
= 6794 17
imp 6795 89
all 6796
imp 6797 89
= 6794 5
imp 6799 89
all 6800
imp 6801 89
imp 1255 6802
imp 6798 6803
all 6804
spec 1263 909 2627
spec 6805 1 6806
spec 6792 127 6807
= 169 2204
imp 6809 89
all 6810
imp 6811 89
imp 6812 1524
all 6813
all 6814
s 6793
+ 6816 1
s 861
* 6818 5
s 6819
= 6817 6820
imp 6821 89
all 6822
imp 6823 89
* 1 6820
+ 6825 6793
= 17 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6824 6831
imp 6832 89
imp 6833 89
imp 6815 6834
imp 6835 89
imp 6836 89
imp 247 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 634 584
imp 6846 89
all 6847
imp 6848 89
= 1892 591
imp 6850 89
all 6851
imp 6852 89
= 169 4848
imp 6854 89
all 6855
imp 6856 89
imp 6857 1941
all 6858
all 6859
* 267 1131
s 6861
+ 6862 1
s 1399
* 6864 5
s 6865
= 6863 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 6861
= 17 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 89
imp 6860 6880
imp 6881 89
imp 6882 89
imp 247 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 4844 1941
all 6892
all 6893
imp 6894 4864
imp 6895 89
imp 6896 89
imp 247 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 6778
imp 6891 6906
imp 6853 6907
= 2115 762
imp 6909 89
all 6910
imp 6911 89
= 169 5280
imp 6913 89
all 6914
imp 6915 89
imp 6916 2310
all 6917
all 6918
s 2204
* 6920 5
s 6921
= 634 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 127
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
imp 6935 89
imp 6919 6936
imp 6937 89
imp 6938 89
imp 247 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 5276 2310
all 6948
all 6949
imp 6950 5296
imp 6951 89
imp 6952 89
imp 247 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 1255
imp 6947 6962
imp 6912 6963
all 6964
= 2143 112
imp 6966 89
all 6967
imp 6968 89
= 169 5684
imp 6970 89
all 6971
imp 6972 89
imp 6973 2431
all 6974
all 6975
s 4848
* 6977 5
s 6978
= 634 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 127
= 17 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
imp 6992 89
imp 6976 6993
imp 6994 89
imp 6995 89
imp 247 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 2923 1255
imp 7004 7005
imp 6969 7006
all 7007
all 7008
imp 5328 1341
imp 7010 89
imp 7011 89
imp 247 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 3037 1255
imp 7020 7021
imp 132 7022
all 7023
all 7024
all 7025
spec 1359 584 2627
spec 7026 371 7027
spec 7009 267 7028
spec 6965 909 7029
spec 6908 1 7030
= 1500 127
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
spec 6166 112 6167
mp 7036 7037 2627
mp 6849 7031 7038
imp 1130 1524
all 7040
all 7041
imp 7042 1341
imp 7043 89
imp 7044 89
imp 247 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 1395 1941
all 7054
all 7055
imp 7056 1415
imp 7057 89
imp 7058 89
imp 247 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
* 112 1131
s 7068
+ 7069 1
= 7070 6866
imp 7071 89
all 7072
imp 7073 89
+ 6871 7068
= 17 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 7082 89
imp 6860 7083
imp 7084 89
imp 7085 89
imp 247 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7067 7094
imp 865 2310
all 7096
all 7097
* 112 1508
s 7099
+ 7100 1
= 7101 874
imp 7102 89
all 7103
imp 7104 89
+ 879 7099
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
imp 7113 89
imp 7098 7114
imp 7115 89
imp 7116 89
imp 247 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 2324 7125
all 7126
spec 902 584 2627
spec 7127 112 7128
spec 7095 5 7129
mp 7053 7130 2627
mp 6845 7039 7131
mp 6732 7132 2627
mp 6786 6808 7133
imp 6905 6070
spec 7135 1 2627
mp 6732 7136 2627
mp 440 7134 7137
mp 6742 6782 7138
intro 7139
imp 7067 1539
spec 7141 5 2627
mp 7053 7142 2627
mp 6736 7140 7143
mp 89 2627 7144
intro 7145
gen 7146
mp 6734 6735 7147
intro 7148
dne 7149
mp 89 2627 7150
intro 7151
gen 7152
mp 6713 6718 7153
intro 7154
dne 7155
intro 7156
dne 7157
intro 7158
mp 1433 2627 7159
imp 7042 1166
imp 7161 89
imp 7162 89
imp 247 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
spec 5241 17 5242
= 70 267
imp 7175 89
all 7176
imp 7177 89
imp 1255 1101
imp 1824 7179
all 7180
spec 1263 5 2627
spec 7181 1 7182
spec 1261 127 7183
imp 6721 3873
imp 7185 89
imp 7186 89
imp 247 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
= 1917 267
imp 7196 89
all 7197
imp 7198 89
= 1892 4850
imp 7200 89
all 7201
imp 7202 89
+ 4855 267
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7211 89
imp 6894 7212
imp 7213 89
imp 7214 89
imp 247 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7067 1259
imp 7223 7224
imp 7199 7225
= 2285 584
imp 7227 89
all 7228
imp 7229 89
= 634 5282
imp 7231 89
all 7232
imp 7233 89
+ 5287 127
= 17 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7234 7240
imp 7241 89
imp 7242 89
imp 6950 7243
imp 7244 89
imp 7245 89
imp 247 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 3195 2310
all 7255
all 7256
imp 7257 3214
imp 7258 89
imp 7259 89
imp 247 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 1255
imp 7254 7269
imp 7230 7270
all 7271
= 2406 112
imp 7273 89
all 7274
imp 7275 89
imp 5680 2431
all 7277
all 7278
= 634 5686
imp 7280 89
all 7281
imp 7282 89
+ 5691 127
= 17 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
imp 7291 89
imp 7279 7292
imp 7293 89
imp 7294 89
imp 247 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 7005
imp 7276 7304
all 7305
all 7306
spec 7026 267 7027
spec 7307 112 7308
spec 7272 5 7309
spec 7226 1 7310
mp 7035 7311 2627
mp 7195 7312 2627
mp 7171 7313 2627
mp 1255 7184 7314
spec 438 17 2627
spec 7141 1 2627
mp 7171 7317 2627
mp 1179 7316 7318
intro 7319
mp 440 7315 7320
mp 7178 2627 7321
intro 7322
gen 7323
mp 7173 7174 7324
intro 7325
dne 7326
intro 7327
gen 7328
intro 7329
mp 1434 7160 7330
intro 7331
intro 7332
intro 7333
intro 7334
intro 7335
gen 7336
gen 7337
gen 7338
gen 7339
gen 7340
mp 1446 6711 7341
intro 7342
spec 328 1 2627
= 127 193
imp 7345 89
all 7346
spec 198 112 2627
mp 1190 7348 2627
= 148 17
* 148 193
= 7351 220
* 146 193
= 7353 5414
= 146 112
imp 7354 7355
* 1287 193
= 7357 221
= 1287 5
imp 7358 7359
all 7360
spec 229 148 2627
spec 7361 17 7362
spec 7356 1 7363
= 6755 326
* 146 267
= 7366 1
* 2081 5
* 2084 17
= 7369 1
spec 6021 17 6022
subst 7370 146 3773 7371 2627
* 5 2662
= 1 7369
* 2662 5
* 127 267
* 7376 17
= 7377 1
* 112 4775
* 127 5429
= 7380 1
* 4781 127
* 3773 1
* 17 1097
= 7383 7384
spec 4804 112 4805
spec 7385 127 7386
* 148 127
= 7366 3831
= 1097 1691
spec 66 112 2627
spec 7390 5 7391
refl 7388
law 7393
subst 7389 148 4781 7392 7394
= 1 7366
* 127 70
= 6755 7397
* 267 5
* 7399 1
* 267 59
= 7400 7401
all 7402
spec 86 112 2627
spec 7403 5 7404
spec 7398 127 7405
subst 7396 7388 7379 7406 7394
subst 7381 7388 7382 7395 7407
subst 7381 7382 7373 7387 7408
* 112 6756
* 127 5427
= 7411 1097
refl 7410
law 7413
subst 7412 6756 4775 6023 7414
* 7376 1
* 127 1191
= 7416 7417
spec 7403 127 7404
spec 7418 5 7419
subst 7378 7410 7379 7415 7420
subst 7378 7379 7373 7409 7421
= 7369 1178
spec 6021 112 6022
refl 7368
law 7425
subst 7423 2081 2662 7424 7426
subst 7370 7375 7373 7422 7427
subst 7374 7368 7373 7428 7426
subst 7367 7382 7373 7387 7395
subst 7367 7373 7368 7429 7430
subst 7367 7368 3773 7372 7431
subst 7365 127 193 2627 7432
mp 7352 7364 7433
mp 7350 2627 7434
intro 7435
gen 7436
mp 7347 7349 7437
intro 7438
dne 7439
mp 1252 7344 7440
intro 7441
mp 330 2627 7442
intro 7443
gen 7444
mp 1364 2627 7445
intro 7446
dne 7447
intro 7448
intro 7449
gen 7450
gen 7451
gen 7452
mp 1370 7343 7453
intro 7454
spec 5241 1 5242
= 1097 112
imp 7457 89
all 7458
imp 7459 89
= 1892 1401
imp 7461 89
all 7462
imp 7463 89
+ 1406 267
= 17 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7464 7470
imp 7471 89
imp 7472 89
imp 1527 7473
imp 7474 89
imp 7475 89
imp 247 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
* 584 112
s 7485
+ 7486 1
= 7487 1401
imp 7488 89
all 7489
imp 7490 89
+ 1406 7485
= 17 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7491 7497
imp 7498 89
imp 7499 89
imp 1527 7500
imp 7501 89
imp 7502 89
imp 247 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
* 591 127
s 7512
+ 7513 1
= 7514 3200
imp 7515 89
all 7516
imp 7517 89
+ 3205 7512
= 17 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7518 7524
imp 7525 89
imp 7526 89
imp 3198 7527
imp 7528 89
imp 7529 89
imp 247 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
= 6756 1
imp 3225 7539
imp 7538 7540
= 634 4850
imp 7542 89
all 7543
imp 7544 89
+ 4855 127
= 17 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7545 7551
imp 7552 89
imp 7553 89
imp 4847 7554
imp 7555 89
imp 7556 89
imp 247 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 4875 104
imp 7565 7566
all 7567
imp 2912 1227
imp 7569 89
imp 7570 89
imp 247 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 2923 104
imp 7579 7580
all 7581
all 7582
spec 1243 584 2627
spec 7583 127 7584
spec 7568 326 7585
spec 7541 17 7586
imp 583 1941
all 7588
all 7589
= 7514 1865
imp 7591 89
all 7592
imp 7593 89
+ 1870 7512
= 17 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
imp 7602 89
imp 7590 7603
imp 7604 89
imp 7605 89
imp 247 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
+ 1508 591
= 169 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 1941
all 7620
all 7621
* 591 112
s 7623
+ 7624 1
+ 795 267
s 7626
* 7627 5
s 7628
= 7625 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 7623
= 17 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
imp 7642 89
imp 7622 7643
imp 7644 89
imp 7645 89
imp 247 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 4157 7654
imp 4707 2310
all 7656
all 7657
* 762 112
s 7659
+ 7660 1
= 7661 4714
imp 7662 89
all 7663
imp 7664 89
+ 4719 7659
= 17 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7665 7671
imp 7672 89
imp 7673 89
imp 7658 7674
imp 7675 89
imp 7676 89
imp 247 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 2324 7685
all 7686
= 2115 3200
imp 7688 89
all 7689
imp 7690 89
+ 3205 584
= 17 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7691 7697
imp 7698 89
imp 7699 89
imp 6721 7700
imp 7701 89
imp 7702 89
imp 247 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
+ 2294 584
= 169 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 2431
all 7717
all 7718
+ 1508 127
s 7720
* 7721 5
s 7722
= 1289 7723
imp 7724 89
all 7725
imp 7726 89
* 1 7723
+ 7728 1287
= 17 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7727 7734
imp 7735 89
imp 7736 89
imp 7719 7737
imp 7738 89
imp 7739 89
imp 247 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 2445 7748
all 7749
all 7750
imp 6905 7751
spec 4762 267 4763
spec 7752 112 7753
mp 7711 7754 2627
spec 7687 5 7755
spec 7655 1 7756
mp 1640 7757 2627
subst 7614 547 127 2627 7758
mp 7511 7587 7759
mp 7484 7760 2627
= 326 326
= 1097 6756
imp 7763 89
spec 7764 1 2627
refl 326
law 7766
mp 7762 7765 7767
intro 7768
subst 1390 326 17 7761 7769
mp 7460 2627 7770
intro 7771
gen 7772
mp 6715 7456 7773
intro 7774
dne 7775
mp 330 2627 7776
intro 7777
gen 7778
mp 131 2627 7779
intro 7780
dne 7781
intro 7782
intro 7783
intro 7784
gen 7785
gen 7786
gen 7787
gen 7788
gen 7789
mp 1360 7455 7790
intro 7791
imp 865 1070
all 7793
all 7794
imp 7795 968
imp 7796 89
imp 7797 89
imp 247 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
+ 762 861
= 169 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 1070
all 7812
all 7813
+ 584 633
s 7815
* 7816 5
s 7817
= 1289 7818
imp 7819 89
all 7820
imp 7821 89
* 1 7818
+ 7823 1287
= 17 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7822 7829
imp 7830 89
imp 7831 89
imp 7814 7832
imp 7833 89
imp 7834 89
imp 247 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7806 7843
all 7844
imp 1320 7845
all 7846
imp 251 999
all 7848
all 7849
imp 7850 940
imp 7851 89
imp 7852 89
imp 247 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
+ 591 0
= 169 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 999
all 7867
all 7868
+ 267 0
s 7870
* 7871 5
s 7872
= 4638 7873
imp 7874 89
all 7875
imp 7876 89
* 1 7873
+ 7878 2081
= 17 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
imp 7886 89
imp 7869 7887
imp 7888 89
imp 7889 89
imp 247 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7861 7898
all 7899
ind 1320
+ 762 0
= 169 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 1070
all 7907
all 7908
+ 584 0
s 7910
* 7911 5
s 7912
= 737 7913
imp 7914 89
all 7915
imp 7916 89
* 1 7913
+ 7918 112
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7917 7924
imp 7925 89
imp 7926 89
imp 7909 7927
imp 7928 89
imp 7929 89
imp 247 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
= 1 69
= 70 17
imp 251 1070
all 7941
all 7942
imp 7943 940
imp 7944 89
imp 7945 89
imp 247 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 952
spec 954 112 2627
spec 7955 1 7956
mp 7861 7957 2627
subst 1667 1 51 7958 3728
spec 53 5 2627
subst 7940 51 1 7959 7960
refl 59
law 7962
subst 7939 59 5 7961 7963
imp 4402 5624
imp 7965 89
imp 7966 89
imp 247 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
+ 17 0
+ 112 0
= 1 7977
add0 17
law 7979
refl 7976
law 7981
subst 7978 7976 17 7980 7982
subst 7975 17 7976 7983 2627
subst 7938 5 59 7964 7984
intro 7985
gen 7986
mp 7900 7901 7987
= 5 3831
imp 7989 89
imp 1384 7990
imp 7991 89
imp 7992 89
all 7993
= 169 1399
imp 7995 89
all 7996
imp 7997 89
imp 7998 1147
all 7999
all 8000
s 635
* 8002 5
s 8003
= 737 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 112
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
imp 8017 89
imp 8001 8018
imp 8019 89
imp 8020 89
imp 247 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
= 5 3226
imp 8030 89
imp 7171 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8029 8036
imp 865 1524
all 8038
all 8039
imp 8040 968
imp 8041 89
imp 8042 89
imp 247 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
= 5 3293
imp 8052 89
imp 4157 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8051 8058
all 8059
spec 1040 127 2627
spec 8060 5 8061
spec 8037 1 8062
mp 7806 8063 2627
+ 795 1399
= 169 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 1147
all 8070
all 8071
* 584 127
s 8073
+ 8074 1
+ 591 635
s 8076
* 8077 5
s 8078
= 8075 8079
imp 8080 89
all 8081
imp 8082 89
* 1 8079
+ 8084 8073
= 17 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8083 8090
imp 8091 89
imp 8092 89
imp 8072 8093
imp 8094 89
imp 8095 89
imp 247 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
+ 1131 2204
= 169 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 1524
all 8110
all 8111
s 7807
* 8113 5
s 8114
= 737 8115
imp 8116 89
all 8117
imp 8118 89
* 1 8115
+ 8120 112
= 17 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8119 8126
imp 8127 89
imp 8128 89
imp 8112 8129
imp 8130 89
imp 8131 89
imp 247 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
* 326 267
* 6756 584
= 8142 1
* 112 3831
* 127 909
= 8145 1097
subst 1760 5 3831 2627 4415
refl 8144
law 8148
subst 8146 3831 5 8147 8149
* 1 869
= 1 8145
= 8145 1
* 1030 267
* 4775 1
* 5 1097
= 8155 8156
spec 85 112 4788
spec 8157 267 8158
= 8142 3226
spec 7390 1 7391
refl 8141
law 8162
subst 8160 326 1030 8161 8163
= 1 8142
* 6756 1
* 127 59
= 8166 8167
spec 7403 1 7404
spec 8168 267 8169
subst 8165 8141 8144 8170 8163
subst 8153 8141 8154 8164 8171
subst 8153 8154 8151 8159 8172
subst 8152 8144 8151 8173 8149
subst 8143 8154 8151 8159 8164
subst 8143 8151 8144 8174 8175
subst 8143 8144 148 8150 8176
imp 583 1524
all 8178
all 8179
* 7512 795
s 8181
+ 8182 1
= 8183 1865
imp 8184 89
all 8185
imp 8186 89
+ 1870 8181
= 17 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
imp 8195 89
imp 8180 8196
imp 8197 89
imp 8198 89
imp 247 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
s 133
+ 127 168
+ 267 112
s 8210
= 8211 1
+ 17 127
+ 51 8213
+ 267 371
= 1 8215
= 8215 1
+ 51 17
+ 127 8218
+ 51 112
+ 267 8220
= 8221 1
+ 51 133
+ 51 8210
= 8224 304
+ 1 267
= 1119 8226
spec 15 127 2627
spec 8227 17 8228
refl 8223
law 8230
subst 8225 133 8213 8229 8231
+ 267 304
+ 51 1119
= 8233 8234
+ 584 8
+ 5 1500
= 8236 8237
all 8238
spec 34 127 2627
spec 8239 51 8240
spec 8235 17 8241
subst 8222 8223 8214 8232 8242
= 8215 1119
= 371 1
+ 17 51
+ 1 112
= 113 8247
spec 15 17 2627
spec 8248 51 8249
+ 112 51
= 1 8251
= 8251 1
s 7976
s 7977
= 8255 193
refl 8254
law 8257
subst 8256 7976 17 7980 8258
addS 17 0
law 8260
subst 8253 8254 168 8259 8261
refl 8246
law 8263
subst 8252 8246 168 8262 8264
subst 8245 8246 8218 8250 8265
refl 8209
law 8267
subst 8244 168 8218 8266 8268
subst 8217 8219 8214 8243 8269
subst 8216 8209 8214 8270 8268
+ 8213 51
+ 112 267
+ 8273 51
= 8274 1
+ 51 127
+ 17 8276
+ 112 304
+ 51 113
= 8278 8279
+ 127 8
+ 5 128
= 8281 8282
all 8283
spec 34 17 2627
spec 8284 51 8285
spec 8280 127 8286
+ 127 51
+ 17 8288
+ 267 51
+ 112 8290
= 8291 113
spec 8227 51 8228
refl 8289
law 8294
subst 8292 8288 8276 8293 8295
+ 8273 1
+ 112 1119
= 8297 8298
+ 127 5
+ 8300 1
= 8301 8281
all 8302
spec 23 17 2627
spec 8303 127 8304
spec 8299 51 8305
subst 8275 8289 8277 8296 8306
subst 8275 8277 8214 8287 8307
s 8213
= 1 8274
+ 8213 0
s 8311
+ 8273 0
s 8313
= 8314 193
add0 8213
law 8316
refl 8312
law 8318
subst 8315 8311 8213 8317 8319
addS 8213 0
law 8321
subst 8275 8312 8309 8320 8322
refl 8272
law 8324
subst 8310 8272 8309 8323 8325
= 8211 193
refl 8208
law 8328
subst 8327 133 8213 8229 8329
subst 8212 8309 8272 8326 8330
subst 8212 8272 8214 8308 8331
subst 8212 8214 8209 8271 8332
imp 1698 1147
all 8334
all 8335
= 7487 1705
imp 8337 89
all 8338
imp 8339 89
+ 1710 7485
= 17 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8340 8346
imp 8347 89
imp 8348 89
imp 8336 8349
imp 8350 89
imp 8351 89
imp 247 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 4441 1524
all 8361
all 8362
imp 8363 4461
imp 8364 89
imp 8365 89
imp 247 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
s 4437
= 169 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 1524
all 8380
all 8381
* 112 795
s 8383
+ 8384 1
s 4445
* 8386 5
s 8387
= 8385 8388
imp 8389 89
all 8390
imp 8391 89
* 1 8388
+ 8393 8383
= 17 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8392 8399
imp 8400 89
imp 8401 89
imp 8382 8402
imp 8403 89
imp 8404 89
imp 247 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8374 8413
imp 865 1941
all 8415
all 8416
= 7070 874
imp 8418 89
all 8419
imp 8420 89
+ 879 7068
= 17 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8421 8427
imp 8428 89
imp 8429 89
imp 8417 8430
imp 8431 89
imp 8432 89
imp 247 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 1955 8441
all 8442
spec 902 267 2627
spec 8443 133 8444
spec 8414 326 8445
= 7625 4447
imp 8447 89
all 8448
imp 8449 89
+ 4452 7623
= 17 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8450 8456
imp 8457 89
imp 8458 89
imp 8363 8459
imp 8460 89
imp 8461 89
imp 247 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 7171 8470
spec 8471 1 2627
mp 1384 8472 2627
mp 8360 8446 8473
subst 8207 8208 8209 8333 8474
subst 8140 8141 148 8177 8475
intro 8476
mp 7989 2627 2627
intro 8478
intro 8479
mp 7991 2627 8480
intro 8481
dne 8482
mp 7989 8477 8483
intro 8484
mp 1384 2627 2627
intro 8486
intro 8487
mp 7991 2627 8488
intro 8489
dne 8490
mp 1384 8485 8491
intro 8492
mp 7992 8493 2627
mp 8104 2627 8494
intro 8495
gen 8496
mp 7994 8064 8497
intro 8498
dne 8499
intro 8500
gen 8501
intro 8502
gen 8503
mp 7847 7988 8504
intro 8505
gen 8506
gen 8507
gen 8508
mp 1325 7792 8509
intro 8510
= 8167 17
spec 2094 59 2627
* 267 69
= 8514 1
* 5427 5
= 8516 1
= 8516 64
refl 8166
law 8519
subst 8518 6756 112 2627 8520
subst 8517 326 17 2627 8521
= 1 8516
* 5427 1
* 267 70
= 8524 8525
* 584 5
* 8527 1
* 584 59
= 8528 8529
all 8530
spec 86 127 2627
spec 8531 5 8532
spec 8526 1 8533
subst 8523 8166 8167 8534 8520
subst 8515 8166 17 8522 8535
mp 8512 8513 8536
intro 8537
mp 2096 2627 8538
intro 8539
gen 8540
mp 329 2627 8541
intro 8542
dne 8543
mp 1824 2627 8544
intro 8545
gen 8546
mp 329 2627 8547
intro 8548
dne 8549
intro 8550
intro 8551
gen 8552
gen 8553
gen 8554
mp 1264 8511 8555
intro 8556
imp 1150 1341
imp 8558 89
imp 8559 89
imp 247 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
= 634 1401
imp 8569 89
all 8570
imp 8571 89
+ 1406 127
= 17 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8572 8578
imp 8579 89
imp 8580 89
imp 1527 8581
imp 8582 89
imp 8583 89
imp 247 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 1538 104
imp 8592 8593
spec 3887 1 3904
spec 8594 5 8595
mp 1177 8596 2627
mp 8568 8597 2627
subst 1539 1 5 8598 2627
intro 8599
mp 1179 2627 2627
intro 8601
intro 8602
mp 1181 2627 8603
intro 8604
dne 8605
mp 1179 8600 8606
intro 8607
mp 1177 2627 2627
intro 8609
intro 8610
mp 1181 2627 8611
intro 8612
dne 8613
mp 1177 8608 8614
intro 8615
mp 1182 8616 2627
mp 6736 2627 8617
intro 8618
gen 8619
mp 1184 2627 8620
intro 8621
dne 8622
intro 8623
mp 1198 2627 2627
intro 8625
intro 8626
mp 1200 2627 8627
intro 8628
dne 8629
mp 1198 8624 8630
intro 8631
mp 1185 2627 2627
intro 8633
intro 8634
mp 1200 2627 8635
intro 8636
dne 8637
mp 1185 8632 8638
intro 8639
mp 1201 2627 2627
intro 8641
intro 8642
mp 1203 2627 8643
intro 8644
dne 8645
mp 1201 8640 8646
intro 8647
mp 1126 2627 2627
intro 8649
intro 8650
mp 1203 2627 8651
intro 8652
dne 8653
mp 1126 8648 8654
intro 8655
mp 1204 2627 2627
intro 8657
intro 8658
mp 1206 2627 8659
intro 8660
dne 8661
mp 1204 8656 8662
intro 8663
mp 1124 2627 2627
intro 8665
intro 8666
mp 1206 2627 8667
intro 8668
dne 8669
mp 1124 8664 8670
intro 8671
mp 1207 8672 2627
intro 8673
intro 8674
gen 8675
gen 8676
gen 8677
gen 8678
gen 8679
mp 1251 8557 8680
intro 8681
imp 7998 999
all 8683
all 8684
= 634 8004
imp 8686 89
all 8687
imp 8688 89
+ 8009 127
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 89
imp 8685 8698
imp 8699 89
imp 8700 89
imp 247 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8685 8018
imp 8710 89
imp 8711 89
imp 247 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 104
imp 8709 8721
all 8722
all 8723
imp 1242 8724
all 8725
imp 251 845
all 8727
all 8728
= 634 234
imp 8730 89
all 8731
imp 8732 89
+ 239 127
= 17 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8733 8739
imp 8740 89
imp 8741 89
imp 8729 8742
imp 8743 89
imp 8744 89
imp 247 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8729 940
imp 8754 89
imp 8755 89
imp 247 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 104
imp 8753 8765
all 8766
all 8767
ind 1242
imp 7861 952
spec 954 17 2627
spec 8770 1 8771
mp 8764 8772 2627
subst 1667 1 51 8773 3728
spec 8770 5 8771
mp 8753 8775 2627
subst 1616 51 1 8774 8776
intro 8777
intro 8778
gen 8779
gen 8780
mp 8768 8769 8781
imp 1328 1166
imp 8783 89
imp 8784 89
imp 247 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
= 17 1691
imp 8794 89
imp 8793 8795
imp 8796 89
imp 8797 89
all 8798
imp 6812 1070
all 8800
all 8801
= 737 6820
imp 8803 89
all 8804
imp 8805 89
+ 6825 112
= 17 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8806 8812
imp 8813 89
imp 8814 89
imp 8802 8815
imp 8816 89
imp 8817 89
imp 247 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 1426 7990
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8826 8831
imp 865 1147
all 8833
all 8834
imp 8835 968
imp 8836 89
imp 8837 89
imp 247 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 1583 8031
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8846 8851
all 8852
spec 1040 112 2627
spec 8853 17 8854
spec 8832 5 8855
mp 8709 8856 2627
= 17 3831
imp 8858 89
imp 1426 8859
imp 8860 89
imp 8861 89
all 8862
= 634 6820
imp 8864 89
all 8865
imp 8866 89
+ 6825 127
= 17 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
imp 8875 89
imp 8802 8876
imp 8877 89
imp 8878 89
imp 247 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 6857 1147
all 8888
all 8889
= 737 6866
imp 8891 89
all 8892
imp 8893 89
+ 6871 112
= 17 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8894 8900
imp 8901 89
imp 8902 89
imp 8890 8903
imp 8904 89
imp 8905 89
imp 247 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 6732 8031
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8914 8919
spec 8060 112 8061
spec 8920 5 8921
mp 8887 8922 2627
= 112 17
= 4473 1
mp 8858 2627 2627
intro 8926
intro 8927
mp 8860 2627 8928
intro 8929
dne 8930
subst 3833 17 3831 8931 3943
= 4473 3226
imp 1398 8581
imp 8934 89
imp 8935 89
imp 247 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
= 1892 3200
imp 8945 89
all 8946
imp 8947 89
+ 3205 267
= 17 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8948 8954
imp 8955 89
imp 8956 89
imp 6721 8957
imp 8958 89
imp 8959 89
imp 247 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 6732 1616
imp 8968 8969
imp 6894 7554
imp 8971 89
imp 8972 89
imp 247 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 6905 104
imp 8981 8982
all 8983
spec 8984 5 2627
spec 8970 1 8985
= 112 268
imp 8987 89
imp 8944 8988
mp 8944 2627 2627
intro 8990
intro 8991
mp 8989 2627 8992
intro 8993
dne 8994
mp 8944 8986 8995
mp 1426 2627 2627
intro 8997
intro 8998
mp 8860 2627 8999
intro 9000
dne 9001
mp 1426 8996 9002
subst 8933 5 1 9003 4598
subst 8925 3831 17 8932 9004
mp 8987 2627 2627
intro 9006
intro 9007
mp 8989 2627 9008
intro 9009
dne 9010
subst 6062 268 17 9005 9011
mp 8924 2627 9012
intro 9013
gen 9014
mp 8863 8923 9015
intro 9016
dne 9017
mp 37 2627 9018
intro 9019
gen 9020
mp 8799 8857 9021
intro 9022
dne 9023
intro 9024
intro 9025
gen 9026
gen 9027
intro 9028
gen 9029
mp 8726 8782 9030
gen 9031
mp 1244 8682 9032
intro 9033
imp 1177 317
imp 1640 317
all 9036
= 304 267
imp 9038 89
all 9039
imp 9040 89
spec 1045 127 2627
= 0 127
imp 9043 89
= 2 267
imp 9045 89
all 9046
imp 9047 89
spec 3627 127 3628
spec 97 127 2627
mp 9048 9049 9050
subst 191 0 127 2627 3633
mp 1506 2627 9052
intro 9053
mp 9044 9051 9054
mp 9041 9042 9055
spec 9037 17 9056
spec 9035 1 9057
mp 1084 9058 2627
mp 317 2627 9059
intro 9060
imp 251 1147
all 9062
all 9063
imp 9064 940
imp 9065 89
imp 9066 89
imp 247 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 952
spec 954 127 2627
spec 9076 1 9077
imp 583 1147
all 9079
all 9080
= 634 1865
imp 9082 89
all 9083
imp 9084 89
+ 1870 127
= 17 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9085 9091
imp 9092 89
imp 9093 89
imp 9081 9094
imp 9095 89
imp 9096 89
imp 247 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 1538 1585
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 1598
imp 9111 89
imp 9112 89
imp 1507 9113
imp 9114 89
imp 9115 89
imp 1505 9116
imp 9117 89
imp 9118 1505
imp 4157 5040
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 5048
imp 9125 89
imp 9126 89
imp 5020 9127
imp 9128 89
imp 9129 89
imp 4143 9130
imp 9131 89
imp 9132 4143
all 9133
imp 3173 1086
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 1096 2868
imp 2336 9140
imp 9141 89
imp 9139 9142
imp 9143 89
imp 9144 89
imp 1054 9145
imp 9146 89
imp 9147 89
imp 3158 9148
imp 9149 89
imp 9150 3158
all 9151
all 9152
spec 1117 127 2627
spec 9153 112 9154
spec 9134 17 9155
spec 9119 5 9156
mp 1207 9157 2627
= 8 51
imp 9159 89
all 9160
imp 9161 89
spec 97 51 2627
subst 9162 0 127 3778 9163
mp 1123 9158 9164
subst 9105 17 0 9165 2627
mp 7954 9078 9166
subst 1667 1 51 9167 3728
spec 308 0 2627
subst 317 51 1 9168 9169
mp 317 2627 9170
intro 9171
mp 1550 9061 9172
intro 9173
dne 9174
intro 9175
intro 9176
gen 9177
gen 9178
gen 9179
gen 9180
gen 9181
mp 1214 9034 9182
intro 9183
mp 1050 2627 2627
intro 9185
mp 1104 9186 6650
intro 9187
mp 1091 9188 6658
intro 9189
mp 1107 9190 6666
intro 9191
mp 1054 9192 6674
intro 9193
mp 1110 9194 6682
intro 9195
mp 1052 9196 6690
intro 9197
mp 1113 9198 2627
intro 9199
intro 9200
gen 9201
gen 9202
gen 9203
gen 9204
mp 1118 9184 9205
intro 9206
imp 979 317
all 9208
imp 1043 9209
all 9210
imp 951 317
all 9212
ind 1043
imp 8764 952
spec 954 5 2627
spec 9215 1 9216
mp 951 9217 2627
subst 1667 1 51 9218 3728
spec 92 51 2627
subst 317 51 1 9219 9220
intro 9221
gen 9222
mp 9213 9214 9223
= 5 1691
imp 9225 89
imp 8793 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 8720 9231
imp 7994 89
imp 7806 9233
all 9234
spec 1040 17 2627
spec 9235 5 9236
spec 9232 1 9237
mp 979 9238 2627
mp 1031 2627 2627
intro 9240
intro 9241
mp 1033 2627 9242
intro 9243
dne 9244
subst 1760 5 1030 9245 4415
spec 324 1 2627
spec 323 112 9247
imp 8793 317
spec 9249 1 2627
mp 1029 2627 2627
intro 9251
intro 9252
mp 1033 2627 9253
intro 9254
dne 9255
mp 1029 9250 9256
mp 317 9248 9257
mp 432 9258 2627
subst 317 1030 5 9246 9259
mp 313 2627 9260
intro 9261
gen 9262
mp 1036 9239 9263
intro 9264
dne 9265
intro 9266
gen 9267
intro 9268
gen 9269
mp 9211 9224 9270
intro 9271
gen 9272
mp 1046 9207 9273
intro 9274
imp 8799 89
= 112 3831
imp 9277 89
imp 1426 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
* 635 17
s 9284
= 7 9285
imp 9286 89
all 9287
imp 9288 89
* 1 9285
+ 9290 5
= 112 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9289 9296
imp 9297 89
imp 9298 89
all 9299
= 267 259
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 257 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
all 9310
spec 408 5 2627
spec 9311 1 9312
spec 406 112 9313
= 127 3226
imp 9315 89
imp 6732 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
spec 9319 1 2627
= 127 240
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 238 9327
imp 9328 89
= 584 259
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 257 9334
imp 9335 89
= 584 1062
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 1061 9341
imp 9342 89
imp 9336 9343
imp 1130 9344
all 9345
all 9346
= 169 1152
imp 9348 89
all 9349
imp 9350 89
+ 1157 17
= 127 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9351 9357
imp 9358 89
imp 9359 89
imp 9347 9360
imp 9361 89
imp 9362 89
imp 9329 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
spec 1424 17 2627
* 51 17
s 9370
= 232 9371
imp 9372 89
all 9373
imp 9374 89
* 1 9371
+ 9376 51
= 112 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9375 9382
imp 9383 89
* 271 127
s 9385
= 986 9386
imp 9387 89
all 9388
imp 9389 89
* 1 9386
+ 9391 984
= 267 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9390 9397
imp 9398 89
imp 819 9399
imp 983 9400
all 9401
all 9402
imp 9403 9299
imp 9404 89
imp 9405 89
imp 9384 9406
imp 9407 89
spec 9366 5 2627
mp 9384 2627 2627
= 737 2204
imp 9411 89
all 9412
imp 9413 89
= 7 456
imp 9415 89
all 9416
imp 9417 89
* 1 456
+ 9419 5
= 584 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9418 9425
imp 9426 89
* 4000 267
s 9428
= 1057 9429
imp 9430 89
all 9431
imp 9432 89
* 1 9429
+ 9434 1055
= 584 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9433 9440
imp 9441 89
imp 9427 9442
imp 9414 9443
* 271 584
s 9445
= 1134 9446
imp 9447 89
all 9448
imp 9449 89
* 1 9446
+ 9451 1132
= 591 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9450 9457
imp 9458 89
imp 600 9459
imp 6857 9460
all 9461
spec 9462 5 2627
spec 9444 1 9463
= 1917 1399
imp 9465 89
all 9466
imp 9467 89
= 737 762
imp 9469 89
all 9470
imp 9471 89
= 737 5
imp 9473 89
all 9474
imp 9475 89
imp 4506 9476
imp 9472 9477
= 634 17
imp 9479 89
all 9480
imp 9481 89
= 634 5
imp 9483 89
all 9484
imp 9485 89
imp 108 9486
imp 9482 9487
all 9488
spec 125 6 2627
spec 9489 584 9490
spec 9478 861 9491
mp 983 9492 2627
spec 102 584 2627
mp 9468 9493 9494
mp 7998 9464 9495
mp 819 9496 2627
intro 9497
intro 9498
gen 9499
gen 9500
mp 9403 2627 9501
mp 9298 9502 2627
intro 9503
mp 9405 9410 9504
intro 9505
mp 9408 9409 9506
intro 9507
mp 9368 9369 9508
intro 9509
mp 1426 2627 9510
* 8002 17
s 9512
= 911 9513
imp 9514 89
all 9515
imp 9516 89
* 1 9513
+ 9518 909
= 112 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9517 9524
imp 9525 89
= 634 9513
imp 9527 89
all 9528
imp 9529 89
+ 9518 127
= 112 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
* 6818 112
s 9539
= 1892 9540
imp 9541 89
all 9542
imp 9543 89
* 1 9540
+ 9545 267
= 127 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9544 9551
imp 9552 89
= 7 9540
imp 9554 89
all 9555
imp 9556 89
+ 9545 5
= 127 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 9565 6062
imp 9553 9566
* 6864 127
s 9568
= 169 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 17
= 267 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
= 7 9569
imp 9583 89
all 9584
imp 9585 89
+ 9574 5
= 267 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9594 104
imp 9582 9595
all 9596
= 169 456
imp 9598 89
all 9599
imp 9600 89
+ 9419 17
= 584 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9601 9607
imp 9608 89
imp 9427 104
imp 9609 9610
all 9611
all 9612
= 591 534
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 532 9618
imp 9619 89
= 591 689
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 688 9625
imp 9626 89
imp 9627 104
imp 9620 9628
all 9629
all 9630
all 9631
spec 702 17 2627
spec 9632 5 9633
spec 9613 633 9634
spec 9597 112 9635
spec 9567 3831 9636
mp 9538 9637 2627
= 1892 635
imp 9639 89
all 9640
imp 9641 89
= 2115 861
imp 9643 89
all 9644
imp 9645 89
* 861 112
s 9647
= 7 9648
imp 9649 89
all 9650
imp 9651 89
* 1 9648
+ 9653 5
= 127 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 9652 9659
imp 9660 89
= 832 9540
imp 9662 89
all 9663
imp 9664 89
+ 9545 830
= 127 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9665 9671
imp 9672 89
imp 9661 9673
imp 9646 9674
imp 7998 9400
all 9676
spec 9677 127 2627
spec 9675 1 9678
spec 92 633 2627
mp 9642 9679 9680
mp 9298 9681 2627
mp 9526 9638 9682
mp 9277 9511 9683
intro 9684
mp 9280 9322 9685
intro 9686
mp 9321 2627 9687
intro 9688
gen 9689
mp 9300 9314 9690
intro 9691
dne 9692
intro 9693
mp 967 2627 2627
intro 9695
intro 9696
mp 969 2627 9697
intro 9698
dne 9699
mp 967 9694 9700
intro 9701
mp 868 2627 2627
intro 9703
intro 9704
mp 969 2627 9705
intro 9706
dne 9707
mp 868 9702 9708
intro 9709
mp 970 2627 2627
intro 9711
intro 9712
mp 972 2627 9713
intro 9714
dne 9715
mp 970 9710 9716
intro 9717
mp 247 2627 2627
intro 9719
intro 9720
mp 972 2627 9721
intro 9722
dne 9723
mp 247 9718 9724
intro 9725
mp 973 9726 2627
mp 9283 2627 9727
intro 9728
gen 9729
mp 975 2627 9730
intro 9731
dne 9732
mp 9276 2627 9733
intro 9734
gen 9735
mp 978 2627 9736
intro 9737
dne 9738
intro 9739
gen 9740
gen 9741
gen 9742
mp 1041 9275 9743
intro 9744
= 5 51
= 17 51
= 634 9371
imp 9748 89
all 9749
imp 9750 89
+ 9376 127
= 112 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
= 7 9371
imp 9760 89
all 9761
imp 9762 89
+ 9376 5
= 112 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9763 9769
imp 9770 89
imp 9771 3858
imp 9759 9772
* 51 112
s 9774
= 169 9775
imp 9776 89
all 9777
imp 9778 89
* 1 9775
+ 9780 17
= 127 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9779 9786
imp 9787 89
= 7 9775
imp 9789 89
all 9790
imp 9791 89
+ 9780 5
= 127 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9792 9798
imp 9799 89
imp 9800 104
imp 9788 9801
all 9802
= 584 534
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 532 9808
imp 9809 89
= 584 689
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 688 9815
imp 9816 89
imp 9817 104
imp 9810 9818
all 9819
all 9820
all 9821
spec 702 5 2627
spec 9822 1 9823
spec 700 0 9824
spec 9803 17 9825
spec 9773 51 9826
mp 939 9827 2627
mp 247 9828 2627
intro 9829
mp 939 2627 2627
intro 9831
intro 9832
mp 941 2627 9833
intro 9834
dne 9835
mp 939 9830 9836
intro 9837
mp 927 2627 2627
intro 9839
intro 9840
mp 941 2627 9841
intro 9842
dne 9843
mp 927 9838 9844
intro 9845
mp 942 2627 2627
intro 9847
intro 9848
mp 944 2627 9849
intro 9850
dne 9851
mp 942 9846 9852
intro 9853
mp 944 2627 9721
intro 9855
dne 9856
mp 247 9854 9857
intro 9858
mp 945 9859 2627
mp 9747 2627 9860
intro 9861
gen 9862
mp 947 2627 9863
intro 9864
dne 9865
mp 9746 2627 9866
intro 9867
gen 9868
mp 950 2627 9869
intro 9870
dne 9871
intro 9872
gen 9873
gen 9874
mp 955 9745 9875
intro 9876
imp 979 89
all 9878
imp 9879 89
imp 906 9880
all 9881
imp 951 89
all 9883
imp 9884 89
ind 906
spec 9883 51 2627
mp 302 9887 2693
intro 9888
mp 9885 9886 9889
imp 8720 89
all 9891
imp 9892 89
spec 9891 1178 2627
s 2291
+ 9895 1
= 9896 8004
imp 9897 89
all 9898
imp 9899 89
+ 8009 2291
= 17 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9900 9906
imp 9907 89
imp 9908 89
imp 8685 9909
imp 9910 89
imp 9911 89
imp 247 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 1029 9920
s 2412
+ 9922 1
= 9923 874
imp 9924 89
all 9925
imp 9926 89
+ 879 2412
= 17 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 89
imp 7795 9936
imp 9937 89
imp 9938 89
imp 247 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 1278 9947
all 9948
spec 902 17 2627
spec 9949 5 9950
spec 9921 1 9951
mp 860 9952 2627
mp 899 9894 9953
intro 9954
mp 9893 2627 9955
intro 9956
gen 9957
mp 905 2627 9958
intro 9959
dne 9960
intro 9961
gen 9962
mp 9882 9890 9963
gen 9964
mp 908 9877 9965
intro 9966
s 1956
+ 9968 1
= 9969 8004
imp 9970 89
all 9971
imp 9972 89
+ 8009 1956
= 17 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9973 9979
imp 9980 89
imp 9981 89
imp 8685 9982
imp 9983 89
imp 9984 89
imp 247 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
s 2703
+ 9994 1
= 9995 6820
imp 9996 89
all 9997
imp 9998 89
+ 6825 2703
= 17 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9999 10005
imp 10006 89
imp 10007 89
imp 8802 10008
imp 10009 89
imp 10010 89
imp 247 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
= 7 453
imp 10020 89
all 10021
imp 10022 89
* 1 453
+ 10024 5
= 584 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 10023 10030
imp 10031 89
imp 10032 266
imp 6812 10033
all 10034
all 10035
imp 10036 89
imp 10007 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 600 266
imp 6857 10045
all 10046
all 10047
imp 10048 89
imp 8902 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
= 795 764
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 761 10062
imp 10063 89
imp 10064 266
imp 755 10065
all 10066
all 10067
imp 10068 89
imp 751 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
all 10077
all 10078
spec 787 5 2627
spec 10079 1 10080
spec 785 371 10081
spec 10057 3773 10082
s 2733
+ 10084 1
= 10085 6866
imp 10086 89
all 10087
imp 10088 89
+ 6871 2733
= 17 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10089 10095
imp 10096 89
imp 10097 89
imp 8890 10098
imp 10099 89
imp 10100 89
imp 247 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 6916 1524
all 10110
all 10111
s 2882
+ 10113 1
= 10114 6922
imp 10115 89
all 10116
imp 10117 89
+ 6927 2882
= 17 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10118 10124
imp 10125 89
imp 10126 89
imp 10112 10127
imp 10128 89
imp 10129 89
imp 247 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
= 112 240
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 238 10143
imp 10144 89
= 267 1139
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 1138 10150
imp 10151 89
imp 9307 10152
imp 6857 10153
all 10154
all 10155
= 112 10090
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10089 10161
imp 10162 89
imp 10163 89
imp 10156 10164
imp 10165 89
imp 10166 89
imp 10145 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
spec 10136 5 2627
spec 10170 1 2627
= 232 9775
imp 10175 89
all 10176
imp 10177 89
+ 9780 51
= 127 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
= 304 861
imp 10187 89
all 10188
imp 10189 89
= 304 1399
imp 10191 89
all 10192
imp 10193 89
* 51 127
s 10195
= 7 10196
imp 10197 89
all 10198
imp 10199 89
* 1 10196
+ 10201 5
= 267 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10200 10207
imp 10208 89
imp 10209 9771
imp 10194 10210
spec 10035 0 2627
spec 10211 51 10212
spec 308 267 2627
mp 10190 10213 10214
mp 10186 10215 2627
mp 247 2627 10216
= 5 591
imp 10218 89
* 271 267
s 10220
= 1057 10221
imp 10222 89
all 10223
imp 10224 89
* 1 10221
+ 10226 1055
= 584 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 10225 10232
imp 10233 89
+ 271 1
= 10235 2204
imp 10236 89
all 10237
imp 10238 89
+ 4000 1
= 10240 4848
imp 10241 89
all 10242
imp 10243 89
* 4000 584
s 10245
= 7 10246
imp 10247 89
all 10248
imp 10249 89
* 1 10246
+ 10251 5
= 591 10252
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10250 10257
imp 10258 89
* 4000 127
s 10260
= 7 10261
imp 10262 89
all 10263
imp 10264 89
* 1 10261
+ 10266 5
= 267 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10265 10272
imp 10273 89
imp 10259 10274
imp 10244 10275
imp 771 10032
imp 6916 10277
all 10278
spec 10279 6 2627
spec 10276 3394 10280
= 10240 6
imp 10282 89
all 10283
imp 10284 89
imp 9476 10285
spec 175 6 2627
spec 10286 591 10287
mp 1130 10288 2627
mp 10239 10281 10289
= 737 795
imp 10291 89
all 10292
imp 10293 89
* 371 584
s 10295
= 7 10296
imp 10297 89
all 10298
imp 10299 89
* 1 10296
+ 10301 5
= 591 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10300 10307
imp 10308 89
= 1134 10246
imp 10310 89
all 10311
imp 10312 89
+ 10251 1132
= 591 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10313 10319
imp 10320 89
imp 10309 10321
imp 10294 10322
* 271 591
s 10324
= 1511 10325
imp 10326 89
all 10327
imp 10328 89
* 1 10325
+ 10330 1509
= 762 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10329 10336
imp 10337 89
imp 771 10338
imp 3195 10339
all 10340
spec 10341 5 2627
spec 10323 1 10342
mp 1130 10343 2627
all 10279
imp 6973 805
all 10346
all 10347
= 737 4848
imp 10349 89
all 10350
imp 10351 89
imp 696 10309
imp 10352 10353
imp 10348 10354
= 169 5748
imp 10356 89
all 10357
imp 10358 89
* 168 795
s 10360
= 7 10361
imp 10362 89
all 10363
imp 10364 89
* 1 10361
+ 10366 5
= 1131 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10365 10372
imp 10373 89
imp 10374 771
imp 10359 10375
all 10376
all 10377
imp 10032 771
imp 6916 10379
imp 10378 10380
all 10381
* 168 1131
s 10383
= 7 10384
imp 10385 89
all 10386
imp 10387 89
* 1 10384
+ 10389 5
= 1508 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10388 10395
imp 10396 89
imp 10397 804
imp 583 10398
all 10399
all 10400
imp 600 804
imp 812 10402
imp 10401 10403
all 10404
all 10405
* 168 1508
s 10407
= 7 10408
imp 10409 89
all 10410
imp 10411 89
* 1 10408
+ 10413 5
= 1925 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10412 10419
imp 10420 89
= 1131 593
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 590 10426
imp 10427 89
imp 10421 10428
imp 583 10429
all 10430
all 10431
= 762 715
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 713 10437
imp 10438 89
imp 10439 10374
imp 812 10440
imp 10432 10441
all 10442
all 10443
all 10444
* 168 1925
s 10446
= 7 10447
imp 10448 89
all 10449
imp 10450 89
* 1 10447
+ 10452 5
= 2294 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10451 10458
imp 10459 89
imp 10460 600
imp 583 10461
all 10462
all 10463
imp 819 10397
imp 812 10465
imp 10464 10466
all 10467
all 10468
all 10469
all 10470
= 2415 797
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 794 10476
imp 10477 89
imp 10478 600
imp 583 10479
all 10480
all 10481
= 1925 593
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 590 10487
imp 10488 89
imp 819 10489
imp 812 10490
imp 10482 10491
all 10492
all 10493
all 10494
all 10495
all 10496
spec 828 267 2627
spec 10497 127 10498
spec 10471 112 10499
spec 10445 17 10500
spec 10406 1399 10501
spec 10382 5 10502
spec 10355 1 10503
mp 10345 10504 2627
mp 6812 10505 2627
mp 266 10506 2627
mp 10032 10344 10507
mp 10234 10290 10508
intro 10509
= 25 762
imp 10511 89
all 10512
imp 10513 89
imp 1616 89
imp 10515 9476
imp 121 10516
spec 210 5 2627
spec 10517 591 10518
= 737 6
imp 10520 89
all 10521
imp 10522 89
imp 10523 121
spec 340 5 2627
spec 10524 591 10525
mp 6812 10526 2627
mp 10514 10519 10527
mp 10219 10528 2627
mp 1130 10510 10529
mp 1069 2627 10530
intro 10531
* 17 1131
s 10533
+ 10534 1
s 6
* 10536 127
s 10537
= 10535 10538
imp 10539 89
all 10540
imp 10541 89
* 1 10538
+ 10543 10533
= 267 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10542 10549
imp 10550 89
subst 1760 5 591 2627 4415
* 6977 127
s 10553
= 1134 10554
imp 10555 89
all 10556
imp 10557 89
* 1 10554
+ 10559 1132
= 267 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10558 10565
imp 10566 89
* 2204 112
s 10568
= 7 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 5
= 127 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
= 2143 10569
imp 10583 89
all 10584
imp 10585 89
+ 10574 591
= 127 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10586 10592
imp 10593 89
* 4848 127
s 10595
= 2205 10596
imp 10597 89
all 10598
imp 10599 89
* 1 10596
+ 10601 762
= 267 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
= 7 10596
imp 10610 89
all 10611
imp 10612 89
+ 10601 5
= 267 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10613 10619
imp 10620 89
imp 10621 5431
imp 10609 10622
* 5280 267
s 10624
= 169 10625
imp 10626 89
all 10627
imp 10628 89
* 1 10625
+ 10630 17
= 584 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10629 10636
imp 10637 89
= 7 10625
imp 10639 89
all 10640
imp 10641 89
+ 10630 5
= 584 10643
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 10642 10648
imp 10649 89
imp 10650 104
imp 10638 10651
all 10652
= 169 10296
imp 10654 89
all 10655
imp 10656 89
+ 10301 17
= 591 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10657 10663
imp 10664 89
imp 10309 104
imp 10665 10666
all 10667
all 10668
= 762 534
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 532 10674
imp 10675 89
= 762 689
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 688 10681
imp 10682 89
imp 10683 104
imp 10676 10684
all 10685
all 10686
all 10687
spec 702 112 2627
spec 10688 17 10689
spec 10669 591 10690
spec 10653 584 10691
spec 10623 1 10692
* 2204 267
s 10694
= 2143 10695
imp 10696 89
all 10697
imp 10698 89
* 1 10695
+ 10700 591
= 584 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 10699 10706
imp 10707 89
= 2205 2204
imp 10709 89
all 10710
imp 10711 89
+ 4848 1
= 10713 4848
imp 10714 89
all 10715
imp 10716 89
* 4848 584
s 10718
= 7 10719
imp 10720 89
all 10721
imp 10722 89
* 1 10719
+ 10724 5
= 591 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10723 10730
imp 10731 89
imp 10732 10621
imp 10717 10733
spec 10279 591 2627
spec 10734 584 10735
spec 92 1399 2627
mp 10712 10736 10737
mp 10708 10738 2627
mp 10594 10693 10739
= 169 497
imp 10741 89
all 10742
imp 10743 89
* 1 497
+ 10745 17
= 267 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10744 10751
imp 10752 89
subst 10753 5 591 2627 2627
mp 10582 10740 10754
subst 10567 584 1 10755 2627
subst 10551 591 5 10552 10756
mp 1069 2627 10757
intro 10758
mp 10219 10532 10759
intro 10760
dne 10761
intro 10762
intro 10763
gen 10764
gen 10765
mp 8802 2627 10766
mp 10007 10767 2627
intro 10768
mp 10010 10217 10769
intro 10770
mp 10013 10174 10771
intro 10772
mp 10172 10173 10773
intro 10774
intro 10775
mp 10036 2627 2627
intro 10777
intro 10778
mp 10038 2627 10779
intro 10780
dne 10781
mp 10036 10776 10782
intro 10783
mp 10007 2627 2627
intro 10785
intro 10786
mp 10038 2627 10787
intro 10788
dne 10789
mp 10007 10784 10790
intro 10791
mp 10039 10792 2627
mp 10138 2627 10793
intro 10794
gen 10795
mp 10041 2627 10796
intro 10797
dne 10798
mp 10109 2627 10799
intro 10800
gen 10801
mp 10044 10083 10802
intro 10803
dne 10804
intro 10805
mp 751 2627 2627
intro 10807
intro 10808
mp 850 2627 10809
intro 10810
dne 10811
mp 751 10806 10812
intro 10813
mp 848 2627 2627
intro 10815
intro 10816
mp 850 2627 10817
intro 10818
dne 10819
mp 848 10814 10820
intro 10821
mp 851 2627 2627
intro 10823
intro 10824
mp 853 2627 10825
intro 10826
dne 10827
mp 851 10822 10828
intro 10829
mp 853 2627 9721
intro 10831
dne 10832
mp 247 10830 10833
intro 10834
mp 854 10835 2627
mp 10019 2627 10836
intro 10837
gen 10838
mp 856 2627 10839
intro 10840
dne 10841
mp 9993 2627 10842
intro 10843
gen 10844
mp 859 2627 10845
intro 10846
dne 10847
intro 10848
gen 10849
gen 10850
gen 10851
mp 903 9967 10852
intro 10853
* 371 591
s 10855
= 7 10856
imp 10857 89
all 10858
imp 10859 89
* 1 10856
+ 10861 5
= 762 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10860 10867
imp 10868 89
imp 10869 89
all 10870
imp 804 89
all 10872
imp 10873 89
= 1131 259
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 257 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
all 10884
spec 408 584 2627
spec 10885 267 10886
spec 10874 5 10887
= 169 10856
imp 10889 89
all 10890
imp 10891 89
+ 10861 17
= 762 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10892 10898
imp 10899 89
* 633 762
s 10901
= 7 10902
imp 10903 89
all 10904
imp 10905 89
* 1 10902
+ 10907 5
= 795 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10906 10913
imp 10914 89
* 633 584
s 10916
= 169 10917
imp 10918 89
all 10919
imp 10920 89
* 1 10917
+ 10922 17
= 591 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10921 10928
imp 10929 89
= 7 10917
imp 10931 89
all 10932
imp 10933 89
+ 10922 5
= 591 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
imp 10942 104
imp 10930 10943
* 635 591
s 10945
= 169 10946
imp 10947 89
all 10948
imp 10949 89
* 1 10946
+ 10951 17
= 762 10952
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10950 10957
imp 10958 89
= 7 10946
imp 10960 89
all 10961
imp 10962 89
+ 10951 5
= 762 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
imp 10971 104
imp 10959 10972
all 10973
* 371 762
s 10975
= 169 10976
imp 10977 89
all 10978
imp 10979 89
* 1 10976
+ 10981 17
= 795 10982
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10980 10987
imp 10988 89
= 7 10976
imp 10990 89
all 10991
imp 10992 89
+ 10981 5
= 795 10994
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 10993 10999
imp 11000 89
imp 11001 104
imp 10989 11002
all 11003
all 11004
= 1131 534
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 532 11010
imp 11011 89
= 1131 689
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 688 11017
imp 11018 89
imp 11019 104
imp 11012 11020
all 11021
all 11022
all 11023
spec 702 267 2627
spec 11024 127 11025
spec 11005 17 11026
spec 10974 1 11027
spec 10944 5 11028
= 737 127
imp 11030 89
all 11031
imp 11032 89
= 634 267
imp 11034 89
all 11035
imp 11036 89
imp 10915 10942
imp 11037 11038
imp 755 10375
all 11040
spec 11041 17 2627
spec 11039 1 11042
mp 11033 11043 2627
mp 10869 11044 2627
mp 9427 11029 11045
mp 9609 11046 2627
subst 10915 1 5 11047 2627
mp 10900 2627 11048
intro 11049
gen 11050
mp 10871 10888 11051
intro 11052
dne 11053
intro 11054
intro 11055
intro 11056
gen 11057
gen 11058
gen 11059
gen 11060
gen 11061
gen 11062
gen 11063
mp 829 10854 11064
intro 11065
imp 436 356
imp 317 11067
all 11068
+ 267 17
+ 11070 1
= 11071 5
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 11069 11076
imp 11077 89
imp 11078 89
imp 317 11079
imp 11080 89
imp 11081 89
all 11082
+ 584 112
+ 11084 1
= 11085 5
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 359 11090
imp 11091 89
imp 11092 89
imp 317 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
spec 369 113 2627
spec 11098 5 11099
imp 804 266
imp 983 11101
all 11102
all 11103
imp 11104 89
imp 1226 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 771 722
imp 755 11114
all 11115
all 11116
imp 11117 89
all 11118
imp 6061 356
imp 317 11120
all 11121
= 1500 5
imp 11123 89
all 11124
imp 11125 89
imp 804 722
imp 983 11127
all 11128
all 11129
imp 11130 89
all 11131
imp 11132 89
imp 11126 11133
imp 11122 11134
imp 317 11135
imp 10374 722
imp 583 11137
all 11138
all 11139
imp 11140 89
all 11141
imp 11142 89
imp 3822 11143
imp 359 11144
imp 317 11145
all 11146
= 1508 593
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 590 11152
imp 11153 89
imp 11154 722
imp 583 11155
all 11156
all 11157
imp 11158 89
all 11159
imp 11160 89
imp 4506 11161
imp 359 11162
imp 317 11163
all 11164
all 11165
spec 735 127 2627
spec 11166 112 11167
spec 11147 17 11168
spec 11136 1 11169
mp 317 11170 2627
mp 11069 11171 2627
= 1119 11070
imp 11173 89
all 11174
imp 11175 89
= 1500 11084
imp 11177 89
all 11178
imp 11179 89
imp 11089 11126
imp 11180 11181
imp 108 3822
imp 6128 11183
all 11184
spec 125 127 2627
spec 11185 8300 11186
spec 11182 1 11187
= 8300 8300
spec 11174 5 2627
refl 8300
law 11191
mp 11189 11190 11192
intro 11193
mp 11176 11188 11194
mp 11075 11195 2627
mp 6057 11172 11196
imp 10374 266
imp 1130 11198
all 11199
all 11200
imp 11201 89
imp 1904 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
* 635 112
s 11211
= 634 11212
imp 11213 89
all 11214
imp 11215 89
* 1 11212
+ 11217 127
= 5 11218
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11216 11223
imp 11224 89
= 127 10025
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 10023 11230
imp 11231 89
= 112 10025
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 10023 11237
imp 11238 89
imp 11232 11239
imp 983 11240
all 11241
all 11242
imp 11243 89
imp 11225 11244
imp 11245 89
imp 11246 89
all 11247
imp 6061 488
imp 317 11249
all 11250
= 8 584
imp 11252 89
all 11253
imp 11254 89
imp 11255 569
imp 317 11256
all 11257
* 861 127
s 11259
= 169 11260
imp 11261 89
all 11262
imp 11263 89
* 1 11260
+ 11265 17
= 5 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11264 11271
imp 11272 89
= 267 593
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 590 11278
imp 11279 89
imp 11280 607
imp 1130 11281
all 11282
all 11283
imp 11284 89
imp 11273 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 352 11290
imp 11258 11291
imp 565 11292
imp 352 440
imp 317 11294
all 11295
= 5 9602
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 9601 11301
imp 11302 89
= 584 764
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 761 11308
imp 11309 89
= 112 764
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 761 11315
imp 11316 89
imp 11310 11317
imp 583 11318
all 11319
all 11320
imp 11321 89
imp 11303 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 436 11327
imp 11296 11328
imp 432 11329
all 11330
spec 623 1 2627
spec 622 5 11332
spec 11331 112 11333
spec 11293 17 11334
mp 313 11335 2627
mp 11251 11336 2627
= 11085 17
imp 11338 89
all 11339
imp 11340 89
= 113 11084
imp 11342 89
all 11343
imp 11344 89
+ 591 127
= 128 11346
imp 11347 89
all 11348
imp 11349 89
+ 11346 1
= 11351 5
imp 11352 89
all 11353
imp 11354 89
imp 11355 707
imp 11350 11356
imp 108 6057
imp 6292 11358
all 11359
spec 125 17 2627
spec 11360 11070 11361
spec 11357 5 11362
+ 17 267
= 11364 11070
spec 11343 267 2627
spec 8248 267 8249
mp 11365 11366 11367
intro 11368
mp 11345 11363 11369
mp 11341 11370 2627
mp 117 11337 11371
imp 10397 266
imp 1395 11373
all 11374
all 11375
imp 11376 89
imp 3145 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
spec 11383 1 2627
imp 804 11239
imp 983 11387
all 11388
all 11389
imp 11390 89
imp 11225 11391
imp 11392 89
spec 11205 17 2627
mp 11225 2627 2627
= 267 10302
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 10300 11400
imp 11401 89
= 127 10302
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 10300 11407
imp 11408 89
imp 11402 11409
imp 9472 11410
= 267 764
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 761 11416
imp 11417 89
imp 11310 11418
imp 1395 11419
all 11420
spec 11421 5 2627
spec 11411 1 11422
mp 983 11423 2627
* 371 795
s 11425
= 7 11426
imp 11427 89
all 11428
imp 11429 89
* 1 11426
+ 11431 5
= 1131 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11430 11437
imp 11438 89
imp 11439 11402
imp 9472 11440
imp 10397 11310
imp 1395 11442
all 11443
spec 11444 5 2627
spec 11441 1 11445
mp 983 11446 2627
mp 804 11447 2627
mp 11232 11424 11448
intro 11449
intro 11450
gen 11451
gen 11452
mp 11390 11395 11453
intro 11454
mp 11393 11394 11455
intro 11456
mp 11207 11386 11457
intro 11458
intro 11459
mp 11243 2627 2627
intro 11461
intro 11462
mp 11245 2627 11463
intro 11464
dne 11465
mp 11243 11460 11466
intro 11467
intro 11395
intro 11469
mp 11245 2627 11470
intro 11471
dne 11472
mp 11225 11468 11473
intro 11474
mp 11246 11475 2627
mp 11385 2627 11476
intro 11477
gen 11478
mp 11248 11372 11479
intro 11480
dne 11481
mp 11210 2627 11482
intro 11483
gen 11484
mp 11119 11197 11485
intro 11486
dne 11487
intro 11488
mp 11075 2627 2627
intro 11490
intro 11491
mp 11077 2627 11492
intro 11493
dne 11494
mp 11075 11489 11495
intro 11496
mp 11069 2627 2627
intro 11498
intro 11499
mp 11077 2627 11500
intro 11501
dne 11502
mp 11069 11497 11503
intro 11504
mp 11078 2627 2627
intro 11506
intro 11507
mp 11080 2627 11508
intro 11509
dne 11510
mp 11078 11505 11511
intro 11512
mp 317 2627 2627
intro 11514
intro 11515
mp 11080 2627 11516
intro 11517
dne 11518
mp 317 11513 11519
intro 11520
mp 11081 11521 2627
mp 11113 2627 11522
intro 11523
gen 11524
mp 11083 11100 11525
intro 11526
dne 11527
gen 11528
gen 11529
gen 11530
gen 11531
mp 788 11066 11532
intro 11533
= 169 127
imp 11535 89
all 11536
imp 11537 89
imp 771 11239
imp 11538 11539
all 11540
all 11541
imp 11542 89
all 11543
imp 11544 89
imp 352 11545
all 11546
= 25 17
imp 11548 89
all 11549
imp 11550 89
spec 11546 5 2627
spec 92 5 2627
mp 11551 11552 11553
intro 11554
= 169 633
imp 11556 89
all 11557
imp 11558 89
imp 11559 11539
all 11560
all 11561
imp 11562 89
all 11563
imp 11564 89
imp 495 11565
imp 11546 11566
all 11567
= 2 17
imp 11569 89
all 11570
imp 11571 89
imp 251 723
all 11573
all 11574
imp 11575 89
all 11576
imp 11577 89
imp 11572 11578
ind 11546
= 0 259
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 257 11585
imp 11586 89
imp 10032 11587
imp 251 11588
all 11589
all 11590
spec 11576 0 2627
= 169 17
imp 11593 89
all 11594
imp 11595 89
spec 181 5 2627
= 737 0
imp 11598 89
all 11599
imp 11600 89
imp 97 9476
imp 11601 11602
spec 9489 0 9490
spec 11603 5 11604
mp 251 11605 2627
spec 97 5 2627
mp 11572 11606 11607
mp 11596 11597 11608
intro 11609
dne 11610
intro 11611
intro 11612
gen 11613
gen 11614
mp 11591 11592 11615
intro 11616
intro 11617
mp 11579 11580 11618
mp 352 2627 2627
imp 804 607
imp 3996 11621
all 11622
all 11623
imp 11624 89
all 11625
imp 11626 89
imp 10309 89
all 11628
imp 771 89
all 11630
imp 11631 89
= 795 259
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 257 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
all 11642
spec 408 267 2627
spec 11643 127 11644
spec 11632 5 11645
imp 10374 11317
imp 865 11647
all 11648
all 11649
imp 11650 89
all 11651
imp 11652 89
* 633 267
s 11654
= 169 11655
imp 11656 89
all 11657
imp 11658 89
* 1 11655
+ 11660 17
= 5 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11659 11666
imp 11667 89
imp 11418 11317
imp 755 11669
all 11670
all 11671
imp 11672 89
imp 11668 11673
imp 11674 89
imp 11675 89
all 11676
imp 6061 6070
imp 317 11678
all 11679
* 635 584
s 11681
= 169 11682
imp 11683 89
all 11684
imp 11685 89
* 1 11682
+ 11687 17
= 5 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 11686 11693
imp 11694 89
= 584 797
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 794 11700
imp 11701 89
= 112 797
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 794 11707
imp 11708 89
imp 11702 11709
imp 983 11710
all 11711
all 11712
imp 11713 89
imp 11695 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 6061 11719
imp 11680 11720
imp 9041 11721
imp 352 6083
imp 317 11723
all 11724
= 5 10893
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 10892 11730
imp 11731 89
= 591 10367
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 10365 11737
imp 11738 89
= 112 10367
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 10365 11744
imp 11745 89
imp 11739 11746
imp 583 11747
all 11748
all 11749
imp 11750 89
imp 11732 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11255 11756
imp 11725 11757
imp 4537 11758
all 11759
= 762 593
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 590 11765
imp 11766 89
imp 11767 607
imp 583 11768
all 11769
all 11770
imp 11771 89
imp 579 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 352 11777
imp 572 11778
imp 565 11779
all 11780
all 11781
spec 623 5 2627
spec 11782 112 11783
spec 11760 17 11784
spec 11722 1 11785
mp 432 11786 2627
= 8 591
imp 11788 89
all 11789
imp 11790 89
imp 11791 6070
imp 317 11792
spec 11793 1 2627
mp 317 11794 2627
= 128 584
imp 11796 89
all 11797
imp 11798 89
= 25 267
imp 11800 89
all 11801
imp 11802 89
imp 6057 108
imp 11803 11804
spec 125 1 2627
spec 124 112 11806
spec 11805 267 11807
mp 436 11808 2627
mp 11799 11809 2627
mp 11255 11795 11810
intro 11811
intro 11812
gen 11813
mp 443 11787 11814
= 1917 127
imp 11816 89
all 11817
imp 11818 89
imp 4506 108
imp 10514 11820
spec 124 584 11806
spec 11821 112 11822
* 633 591
s 11824
= 7 11825
imp 11826 89
all 11827
imp 11828 89
* 1 11825
+ 11830 5
= 762 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11829 11836
imp 11837 89
= 8 762
imp 11839 89
all 11840
imp 11841 89
imp 11838 11842
= 8 795
imp 11844 89
all 11845
imp 11846 89
imp 804 11847
all 11848
= 8 1131
imp 11850 89
all 11851
imp 11852 89
imp 10881 11853
all 11854
all 11855
spec 628 584 2627
spec 11856 267 11857
spec 11849 17 11858
spec 11843 1 11859
mp 10309 11860 2627
mp 11791 11823 11861
mp 11819 11862 2627
mp 436 11815 11863
imp 10397 11709
imp 7998 11865
all 11866
all 11867
imp 11868 89
all 11869
imp 11870 89
spec 11869 1 2627
= 5 267
imp 11873 89
= 737 591
imp 11875 89
all 11876
imp 11877 89
= 584 10994
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 10993 11883
imp 11884 89
= 127 10994
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 10993 11890
imp 11891 89
imp 11885 11892
imp 11878 11893
= 267 10367
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 10365 11899
imp 11900 89
imp 11739 11901
imp 1130 11902
all 11903
spec 11904 5 2627
spec 11894 1 11905
mp 755 11906 2627
* 371 1131
s 11908
= 7 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 5
= 1508 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
imp 11922 11885
imp 11878 11923
imp 10421 11739
imp 1130 11925
all 11926
spec 11927 5 2627
spec 11924 1 11928
mp 755 11929 2627
mp 10374 11930 2627
mp 11418 11907 11931
intro 11932
= 25 584
imp 11934 89
all 11935
imp 11936 89
spec 10517 267 10518
spec 10524 267 10525
mp 865 11939 2627
mp 11937 11938 11940
mp 11874 11941 2627
mp 755 11933 11942
mp 11317 2627 11943
intro 11944
* 6 762
s 11946
= 169 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 17
= 127 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
subst 1760 5 267 2627 4415
* 861 795
s 11962
= 7 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 5
= 1131 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
* 1399 762
s 11977
= 7 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 5
= 127 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
= 634 11963
imp 11992 89
all 11993
imp 11994 89
+ 11968 127
= 1131 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11995 12001
imp 12002 89
* 1399 1131
s 12004
= 1892 12005
imp 12006 89
all 12007
imp 12008 89
* 1 12005
+ 12010 267
= 1508 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12009 12016
imp 12017 89
= 7 12005
imp 12019 89
all 12020
imp 12021 89
+ 12010 5
= 1508 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 12022 12028
imp 12029 89
imp 12030 6062
imp 12018 12031
* 2204 1508
s 12033
= 169 12034
imp 12035 89
all 12036
imp 12037 89
* 1 12034
+ 12039 17
= 1925 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12038 12045
imp 12046 89
= 7 12034
imp 12048 89
all 12049
imp 12050 89
+ 12039 5
= 1925 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 12051 12057
imp 12058 89
imp 12059 104
imp 12047 12060
all 12061
* 371 1925
s 12063
= 169 12064
imp 12065 89
all 12066
imp 12067 89
* 1 12064
+ 12069 17
= 2294 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12068 12075
imp 12076 89
= 7 12064
imp 12078 89
all 12079
imp 12080 89
+ 12069 5
= 2294 12082
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
imp 12081 12087
imp 12088 89
imp 12089 104
imp 12077 12090
all 12091
all 12092
= 2415 534
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 532 12098
imp 12099 89
= 2415 689
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 688 12105
imp 12106 89
imp 12107 104
imp 12100 12108
all 12109
all 12110
all 12111
spec 702 795 2627
spec 12112 762 12113
spec 12093 267 12114
spec 12062 112 12115
spec 12032 1 12116
mp 12003 12117 2627
mp 11976 12118 2627
subst 11991 112 1 12119 2627
intro 12120
* 6 1131
s 12122
= 169 12123
imp 12124 89
all 12125
imp 12126 89
* 1 12123
+ 12128 17
= 1508 12129
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 12127 12134
imp 12135 89
subst 3935 267 5 11961 3937
subst 12136 5 267 12137 2627
mp 11976 12121 12138
subst 11960 267 5 11961 12139
mp 11317 2627 12140
intro 12141
mp 11874 11945 12142
intro 12143
dne 12144
intro 12145
intro 12146
gen 12147
gen 12148
mp 11650 11872 12149
intro 12150
intro 12151
mp 11672 2627 2627
intro 12153
intro 12154
mp 11674 2627 12155
intro 12156
dne 12157
mp 11672 12152 12158
intro 12159
mp 11668 2627 2627
intro 12161
intro 12162
mp 11674 2627 12163
intro 12164
dne 12165
mp 11668 12160 12166
intro 12167
mp 11675 12168 2627
mp 11871 2627 12169
intro 12170
gen 12171
mp 11677 11864 12172
intro 12173
dne 12174
mp 11653 2627 12175
intro 12176
gen 12177
mp 11629 11646 12178
intro 12179
dne 12180
mp 11627 2627 12181
intro 12182
gen 12183
mp 11544 11620 12184
intro 12185
dne 12186
intro 12187
= 25 168
imp 12189 89
all 12190
imp 12191 89
imp 186 108
imp 12192 12193
spec 124 193 11806
spec 12194 17 12195
spec 102 1 2627
mp 102 12196 12197
mp 495 12198 2627
mp 352 12188 12199
intro 12200
intro 12201
gen 12202
mp 11568 11619 12203
mp 11547 11555 12204
intro 12205
intro 12206
intro 12207
gen 12208
gen 12209
gen 12210
gen 12211
mp 736 11534 12212
intro 12213
+ 542 5
= 12215 267
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 688 12220
imp 12221 89
+ 542 17
= 12223 267
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 532 12228
imp 12229 89
= 737 11655
imp 12231 89
all 12232
imp 12233 89
* 11655 1
+ 12235 112
= 12236 584
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12234 12241
imp 12242 89
= 7 11655
imp 12244 89
all 12245
imp 12246 89
+ 12235 5
= 12248 584
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12247 12253
imp 12254 89
imp 12255 1616
imp 12243 12256
* 11682 1
+ 12258 17
= 12259 591
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 11686 12264
imp 12265 89
= 7 11682
imp 12267 89
all 12268
imp 12269 89
+ 12258 5
= 12271 591
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12270 12276
imp 12277 89
imp 12278 104
imp 12266 12279
all 12280
= 659 762
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 658 12286
imp 12287 89
= 377 762
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 375 12293
imp 12294 89
imp 12295 104
imp 12288 12296
all 12297
all 12298
spec 678 127 2627
spec 12299 252 12300
spec 12281 5 12301
spec 12257 1 12302
+ 11660 5
= 584 12304
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
imp 12247 12309
imp 12310 89
imp 12311 12255
* 586 1
+ 12313 5
= 12314 591
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 590 12319
imp 12320 89
imp 600 12321
all 12322
= 762 259
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 257 12328
imp 12329 89
= 391 762
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 257 12335
imp 12336 89
imp 12330 12337
all 12338
all 12339
spec 683 127 2627
spec 12340 112 12341
spec 12323 17 12342
spec 12312 5 12343
mp 541 12344 2627
mp 12230 12303 12345
spec 12312 1 12343
mp 696 12347 2627
mp 12222 12346 12348
intro 12349
intro 12350
gen 12351
gen 12352
gen 12353
gen 12354
gen 12355
mp 703 12214 12356
intro 12357
mp 257 2627 2627
intro 12359
intro 12360
mp 265 2627 12361
intro 12362
dne 12363
mp 257 2627 12364
mp 263 2627 2627
intro 12366
intro 12367
mp 265 2627 12368
intro 12369
dne 12370
spec 12225 1 2627
* 500 5
+ 12373 17
= 12374 1
subst 3775 127 259 2627 3777
= 12374 42
= 542 533
spec 66 253 2627
spec 12378 1 12379
refl 391
law 12381
subst 12377 390 258 12380 12382
subst 12375 259 127 12376 12383
mp 392 12372 12384
intro 12385
mp 12227 2627 12386
intro 12387
gen 12388
mp 262 12371 12389
intro 12390
dne 12391
mp 395 12365 12392
intro 12393
intro 12394
gen 12395
gen 12396
gen 12397
gen 12398
mp 684 12358 12399
intro 12400
imp 645 89
all 12402
+ 640 17
= 641 12404
= 2757 8247
= 127 112
imp 12406 12407
= 8226 13
= 267 5
imp 12409 12410
all 12411
spec 46 112 2627
spec 12412 17 12413
spec 12408 640 12414
+ 9284 127
= 12416 1
* 635 1
+ 12418 112
+ 9284 112
= 12419 12420
imp 352 1616
imp 121 12422
spec 214 5 2627
spec 12423 1 12424
= 737 635
imp 12426 89
all 12427
imp 12428 89
= 634 861
imp 12430 89
all 12431
imp 12432 89
+ 1003 112
= 12434 584
+ 12418 127
= 12436 584
imp 12437 204
imp 12435 12438
imp 12433 12439
= 1892 1399
imp 12441 89
all 12442
imp 12443 89
+ 1151 127
= 12445 591
* 861 1
+ 12447 267
= 12448 591
imp 12449 204
imp 12446 12450
imp 12444 12451
all 12452
= 2115 2204
imp 12454 89
all 12455
imp 12456 89
+ 1400 267
= 12458 762
* 1399 1
+ 12460 17
= 12461 762
imp 12462 204
imp 12459 12463
imp 12457 12464
all 12465
all 12466
= 634 4848
imp 12468 89
all 12469
imp 12470 89
+ 3199 112
= 12472 795
* 2204 1
+ 12474 17
= 12475 795
imp 12476 204
imp 12473 12477
imp 12471 12478
all 12479
all 12480
all 12481
= 641 1131
= 644 1131
imp 12484 204
imp 12483 12485
imp 639 12486
all 12487
all 12488
all 12489
all 12490
spec 653 267 2627
spec 12491 127 12492
spec 12482 17 12493
spec 12467 112 12494
spec 12453 1 12495
spec 12440 5 12496
mp 12429 12497 2627
mp 645 12498 2627
mp 642 12499 2627
mp 108 12425 12500
= 1892 861
imp 12502 89
all 12503
imp 12504 89
= 12416 584
= 12419 584
imp 12507 352
imp 12506 12508
imp 12505 12509
= 2115 1399
imp 12511 89
all 12512
imp 12513 89
+ 1151 267
= 12515 591
+ 12447 127
= 12517 591
imp 12518 204
imp 12516 12519
imp 12514 12520
all 12521
= 2143 2204
imp 12523 89
all 12524
imp 12525 89
+ 1400 584
= 12527 762
imp 12528 12463
imp 12526 12529
all 12530
all 12531
spec 12482 112 12493
spec 12532 17 12533
spec 12522 5 12534
spec 12510 1 12535
mp 639 12536 2627
mp 642 12537 2627
mp 645 12538 2627
mp 204 12501 12539
subst 1760 5 1 12540 4415
subst 1667 1 5 12541 3728
refl 12404
law 12543
subst 12421 5 1 12542 12544
= 1 12434
refl 644
law 12547
subst 12546 644 267 2627 12548
subst 3818 644 12404 12545 12549
subst 12417 267 12404 12550 2627
mp 12405 12415 12551
mp 8924 2627 12552
intro 12553
gen 12554
mp 12403 2627 12555
intro 12556
dne 12557
mp 37 2627 12558
intro 12559
gen 12560
mp 662 2627 12561
intro 12562
dne 12563
intro 12564
mp 670 2627 2627
intro 12566
intro 12567
mp 672 2627 12568
intro 12569
dne 12570
mp 670 12565 12571
intro 12572
mp 375 2627 2627
intro 12574
intro 12575
mp 672 2627 12576
intro 12577
dne 12578
mp 375 12573 12579
intro 12580
mp 673 12581 2627
intro 12582
mp 663 2627 2627
intro 12584
intro 12585
mp 665 2627 12586
intro 12587
dne 12588
mp 663 12583 12589
intro 12590
mp 658 2627 2627
intro 12592
intro 12593
mp 665 2627 12594
intro 12595
dne 12596
mp 658 12591 12597
intro 12598
mp 666 12599 2627
intro 12600
intro 12601
gen 12602
gen 12603
gen 12604
gen 12605
mp 679 12401 12606
intro 12607
s 12416
+ 12609 1
= 12610 12416
imp 12611 89
all 12612
imp 12613 89
spec 181 641 2627
+ 12434 1
= 12616 12416
imp 12617 89
all 12618
imp 12619 89
= 12610 12434
imp 12621 89
all 12622
imp 12623 89
+ 9647 267
s 12625
+ 12626 1
* 861 17
+ 12628 127
= 12627 12629
imp 12630 89
all 12631
imp 12632 89
+ 12629 1
= 12634 5
imp 12635 89
all 12636
imp 12637 89
= 12627 5
imp 12639 89
all 12640
imp 12641 89
imp 12638 12642
imp 12633 12643
* 1399 127
+ 12645 584
s 12646
+ 12647 1
= 12648 17
imp 12649 89
all 12650
imp 12651 89
= 12648 5
imp 12653 89
all 12654
imp 12655 89
imp 108 12656
imp 12652 12657
all 12658
s 641
spec 125 12660 2627
spec 12659 644 12661
spec 12644 641 12662
+ 9284 635
+ 12664 1
= 12665 12434
imp 12666 89
all 12667
imp 12668 89
= 12610 12664
imp 12670 89
all 12671
imp 12672 89
+ 9647 861
= 12627 12674
imp 12675 89
all 12676
imp 12677 89
+ 12674 1
= 12679 5
imp 12680 89
all 12681
imp 12682 89
imp 12683 12642
imp 12678 12684
+ 640 633
spec 12659 12686 12661
spec 12685 644 12687
+ 9284 633
+ 12689 1
= 12690 12664
imp 12691 89
all 12692
imp 12693 89
= 12610 12689
imp 12695 89
all 12696
imp 12697 89
+ 9647 635
= 12627 12699
imp 12700 89
all 12701
imp 12702 89
+ 12699 1
= 12704 5
imp 12705 89
all 12706
imp 12707 89
imp 12708 12642
imp 12703 12709
+ 640 371
spec 12659 12711 12661
spec 12710 12686 12712
= 12660 12711
= 12609 1
imp 12715 12642
spec 110 12660 2627
spec 12716 12711 12717
= 1 12689
addS 640 112
law 12720
refl 12711
law 12722
subst 12719 12711 12660 12721 12723
mp 12714 12718 12724
mp 12698 12713 12725
+ 9284 1
= 12727 9284
imp 12728 89
all 12729
imp 12730 89
+ 9647 1
= 12732 9647
imp 12733 89
all 12734
imp 12735 89
= 1892 5
imp 12737 89
all 12738
imp 12739 89
+ 9647 5
= 12704 12741
imp 12742 89
all 12743
imp 12744 89
imp 12740 12745
imp 12736 12746
+ 12645 1
= 12748 12645
imp 12749 89
all 12750
imp 12751 89
+ 12645 17
+ 12753 1
+ 12645 5
= 12754 12755
imp 12756 89
all 12757
imp 12758 89
imp 108 12759
imp 12752 12760
all 12761
+ 10694 1
= 12763 112
imp 12764 89
all 12765
imp 12766 89
+ 10694 17
+ 12768 1
= 12769 135
imp 12770 89
all 12771
imp 12772 89
imp 108 12773
imp 12767 12774
all 12775
all 12776
spec 144 640 2627
spec 12777 640 12778
spec 12762 371 12779
spec 12747 633 12780
spec 92 640 2627
mp 12731 12781 12782
mp 639 12783 2627
mp 12694 12726 12784
mp 12673 12688 12785
+ 1003 1
= 12787 12434
imp 12788 89
all 12789
imp 12790 89
= 12665 1003
imp 12792 89
all 12793
imp 12794 89
= 12679 12628
imp 12796 89
all 12797
imp 12798 89
+ 12628 1
= 12800 5
imp 12801 89
all 12802
imp 12803 89
imp 12804 12683
imp 12799 12805
+ 12645 1399
+ 12807 1
= 12808 17
imp 12809 89
all 12810
imp 12811 89
= 12808 5
imp 12813 89
all 12814
imp 12815 89
imp 108 12816
imp 12812 12817
all 12818
spec 125 12686 2627
spec 12819 643 12820
spec 12806 644 12821
* 635 168
+ 12823 1
= 12824 1003
imp 12825 89
all 12826
imp 12827 89
= 12665 12823
imp 12829 89
all 12830
imp 12831 89
* 861 371
= 12679 12833
imp 12834 89
all 12835
imp 12836 89
+ 12833 1
= 12838 5
imp 12839 89
all 12840
imp 12841 89
imp 12842 12683
imp 12837 12843
* 633 6
spec 12819 12845 12820
spec 12844 643 12846
= 12686 12845
= 12664 1
imp 12849 12683
spec 110 12686 2627
spec 12850 12845 12851
= 1 12823
mulS 633 5
law 12854
refl 12845
law 12856
subst 12853 12845 12686 12855 12857
mp 12848 12852 12858
mp 12832 12847 12859
= 12838 1151
imp 12861 89
all 12862
imp 12863 89
imp 9476 12864
imp 9646 12865
= 2143 1399
imp 12867 89
all 12868
imp 12869 89
* 1399 17
+ 12871 1
= 12872 1400
imp 12873 89
all 12874
imp 12875 89
imp 108 12876
imp 12870 12877
all 12878
= 2205 112
imp 12880 89
all 12881
imp 12882 89
* 2204 17
+ 12884 1
= 12885 148
imp 12886 89
all 12887
imp 12888 89
imp 108 12889
imp 12883 12890
all 12891
all 12892
spec 157 633 2627
spec 12893 633 12894
spec 12879 6 12895
spec 12866 1 12896
mp 9642 12897 9680
mp 186 12898 2627
mp 12828 12860 12899
mp 12795 12822 12900
= 644 644
spec 12789 17 2627
mp 12902 12903 12548
intro 12904
mp 12791 12901 12905
mp 12669 12786 12906
mp 12624 12663 12907
= 644 641
= 12434 1
imp 12910 12638
spec 110 644 2627
spec 12911 641 12912
= 1 12416
refl 641
law 12915
subst 12914 641 267 2627 12916
subst 12910 267 641 12917 2627
mp 12909 12913 12918
mp 12620 12908 12919
mp 12614 12615 12920
intro 12921
imp 204 89
spec 631 1 2627
spec 630 5 12924
mp 12923 12925 2627
mp 186 12922 12926
intro 12927
dne 12928
intro 12929
intro 12930
intro 12931
gen 12932
gen 12933
gen 12934
gen 12935
gen 12936
gen 12937
mp 654 12608 12938
intro 12939
imp 1667 89
spec 210 1 2627
spec 209 5 12942
imp 360 352
spec 206 5 2627
spec 12944 1 12945
mp 200 12946 2627
mp 204 12943 12947
imp 1616 121
spec 110 5 2627
spec 12949 1 12950
subst 1667 1 5 2627 3728
mp 104 12951 12952
mp 108 2627 12953
intro 12954
mp 12941 12948 12955
intro 12956
gen 12957
gen 12958
mp 632 12940 12959
intro 12960
+ 5 258
= 12962 127
spec 11801 258 2627
* 5 500
+ 17 12965
= 12966 1
= 25 42
spec 15 5 2627
spec 12968 258 12969
subst 12967 259 127 12376 12970
mp 12963 12964 12971
intro 12972
mp 11803 2627 12973
intro 12974
gen 12975
mp 262 12371 12976
intro 12977
dne 12978
intro 12979
gen 12980
gen 12981
gen 12982
gen 12983
mp 629 12961 12984
intro 12985
= 7 127
imp 12987 89
all 12988
imp 12989 89
* 6 267
s 12991
* 12992 1
* 11655 17
s 12994
= 12993 12995
imp 12996 89
all 12997
imp 12998 89
imp 12990 12999
all 13000
imp 13001 89
all 13002
imp 204 440
imp 317 13004
all 13005
* 6 584
s 13007
* 13008 1
* 10296 17
s 13010
= 13009 13011
imp 13012 89
all 13013
imp 13014 89
imp 495 13015
all 13016
imp 13017 89
all 13018
imp 13019 89
imp 13006 13020
imp 432 13021
spec 514 17 2627
spec 13022 5 13023
mp 565 13024 2627
mp 572 13025 2627
+ 11660 112
= 5 13027
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 12234 13032
imp 13033 89
imp 771 11317
imp 755 13035
all 13036
all 13037
imp 13038 89
imp 13034 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
s 12373
* 499 267
+ 13046 17
* 13045 13047
+ 267 13048
= 13049 534
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 532 13054
imp 13055 89
* 11682 112
s 13057
* 11681 591
+ 13059 127
* 13058 13060
+ 591 13061
= 13062 593
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 590 13067
imp 13068 89
imp 600 13069
imp 583 13070
all 13071
all 13072
imp 13073 89
imp 13056 13074
imp 13075 89
s 390
* 252 127
+ 13078 5
* 13077 13079
+ 127 13080
spec 13042 13081 2627
= 25 499
imp 13083 89
all 13084
imp 13085 89
imp 121 10523
spec 175 5 2627
spec 13087 252 13088
= 128 499
imp 13090 89
all 13091
imp 13092 89
imp 6057 121
imp 6265 13094
imp 108 707
imp 1432 13096
all 13097
spec 125 5 2627
spec 13098 112 13099
spec 13095 252 13100
mp 6053 13101 2627
+ 10195 1
= 13103 499
imp 13104 89
all 13105
imp 13106 89
= 128 10195
imp 13108 89
all 13109
imp 13110 89
* 51 267
= 1119 13112
imp 13113 89
all 13114
imp 13115 89
+ 13112 1
= 13117 5
imp 13118 89
all 13119
imp 13120 89
imp 13121 6057
imp 13116 13122
imp 108 11126
imp 6110 13124
all 13125
spec 125 112 2627
spec 13126 9774 13127
spec 13123 252 13128
= 112 9774
imp 6062 6057
spec 110 112 2627
spec 13131 9774 13132
= 1 10195
spec 56 112 2627
refl 9774
law 13136
subst 13134 9774 112 13135 13137
mp 13130 13133 13138
mp 13111 13129 13139
= 128 127
imp 13141 89
all 13142
imp 13143 89
= 304 371
imp 13145 89
all 13146
imp 13147 89
= 304 633
imp 13149 89
all 13150
imp 13151 89
= 13117 640
imp 13153 89
all 13154
imp 13155 89
imp 6057 13156
imp 13152 13157
= 304 635
imp 13159 89
all 13160
imp 13161 89
+ 9370 1
= 13163 1003
imp 13164 89
all 13165
imp 13166 89
imp 108 13167
imp 13162 13168
all 13169
= 13163 148
imp 13171 89
all 13172
imp 13173 89
imp 108 13174
imp 565 13175
all 13176
all 13177
spec 157 51 2627
spec 13178 168 13179
spec 13170 112 13180
spec 13158 112 13181
spec 308 17 2627
mp 13148 13182 13183
spec 92 112 2627
mp 13144 13184 13185
mp 13107 13140 13186
mp 13093 13102 13187
mp 13086 13089 13188
mp 532 2627 13189
* 1 13079
+ 13191 127
* 13192 253
+ 13193 5
= 13081 13194
spec 13051 13192 2627
s 542
* 13197 13047
+ 267 13198
* 1 13047
+ 13200 267
* 13201 500
+ 13202 17
= 13199 13203
s 12235
* 11654 584
+ 13206 5
* 13205 13207
+ 584 13208
* 1 13207
+ 13210 584
* 13211 11655
+ 13212 5
= 13209 13213
all 13214
s 12258
* 11681 17
+ 13217 5
* 13216 13218
+ 17 13219
* 1 13218
+ 13221 17
* 13222 11682
+ 13223 5
= 13220 13224
all 13225
all 13226
spec 527 252 2627
spec 13227 127 13228
spec 13215 5 13229
spec 13204 1 13230
mp 13195 13196 13231
intro 13232
mp 13053 13190 13233
intro 13234
mp 13056 2627 13235
= 12313 13061
imp 13237 89
all 13238
imp 13239 89
* 10856 1
= 13241 5
imp 13242 89
all 13243
imp 13244 89
+ 762 5
= 13246 10893
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 10892 13251
imp 13252 89
imp 13245 13253
imp 10900 13254
+ 13206 112
* 12995 13256
= 169 10902
imp 13258 89
all 13259
imp 13260 89
+ 10907 17
= 795 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 13261 13267
imp 13268 89
* 10902 1
= 13270 5
imp 13271 89
all 13272
imp 13273 89
+ 795 5
= 13275 13262
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13261 13280
imp 13281 89
imp 13274 13282
imp 13269 13283
all 13284
= 169 11426
imp 13286 89
all 13287
imp 13288 89
+ 11431 17
= 1131 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13289 13295
imp 13296 89
* 11426 1
= 13298 5
imp 13299 89
all 13300
imp 13301 89
+ 1131 5
= 13303 13290
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13289 13308
imp 13309 89
imp 13302 13310
imp 13297 13311
all 13312
all 13313
= 1508 534
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 532 13319
imp 13320 89
+ 1508 5
= 13322 534
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 532 13327
imp 13328 89
imp 546 13329
imp 13321 13330
all 13331
all 13332
all 13333
spec 560 584 2627
spec 13334 267 13335
spec 13314 5 13336
spec 13285 1 13337
spec 13255 13257 13338
mp 600 13339 2627
= 12313 13058
imp 13341 89
all 13342
imp 13343 89
* 861 591
s 13345
* 13346 127
s 13347
= 13241 13348
imp 13349 89
all 13350
imp 13351 89
* 13348 5
= 13241 13353
imp 13354 89
all 13355
imp 13356 89
imp 13352 13357
= 13270 17
imp 13359 89
all 13360
imp 13361 89
= 13270 69
imp 13363 89
all 13364
imp 13365 89
imp 13362 13366
all 13367
spec 337 12992 2627
spec 13368 12995 13369
spec 13358 13256 13370
= 7 584
imp 13372 89
all 13373
imp 13374 89
* 6 591
s 13376
* 13377 1
= 13378 13348
imp 13379 89
all 13380
imp 13381 89
imp 13375 13382
spec 13383 5 2627
mp 583 13384 2627
mp 13344 13371 13385
mp 13240 13340 13386
intro 13387
intro 13388
gen 13389
gen 13390
mp 13073 13236 13391
intro 13392
mp 13076 13082 13393
intro 13394
mp 13044 2627 13395
intro 13396
gen 13397
mp 13003 13026 13398
intro 13399
dne 13400
intro 13401
intro 13402
intro 13403
gen 13404
gen 13405
gen 13406
gen 13407
mp 624 12986 13408
intro 13409
mp 532 2627 2627
intro 13411
intro 13412
mp 540 2627 13413
intro 13414
dne 13415
mp 532 2627 13416
mp 538 2627 2627
intro 13418
intro 13419
mp 540 2627 13420
intro 13421
dne 13422
+ 584 17
= 13424 13027
imp 13425 89
all 13426
imp 13427 89
= 12235 17
imp 13429 89
all 13430
+ 591 112
+ 11687 127
= 13432 13433
imp 13434 89
all 13435
imp 13436 89
* 8 11655
+ 13438 112
= 13424 13439
spec 13435 8 2627
* 18 11682
+ 13442 127
= 8247 13443
* 5 11655
+ 13445 112
= 1 591
refl 584
law 13448
subst 13447 584 13446 2627 13449
* 17 11682
+ 13451 127
+ 13452 1
= 13453 13443
* 11682 5
= 1 13455
refl 12235
law 13457
subst 13456 12235 17 2627 13458
subst 3833 17 12235 13459 3943
+ 13452 13455
= 13461 1
* 1 7376
* 5 7376
+ 268 112
+ 13464 13465
+ 5 13466
+ 3831 13467
+ 13463 13468
+ 1 13469
= 1 13443
= 13443 1
+ 13464 268
+ 5 13473
+ 3831 13474
+ 13463 13475
+ 1 13476
+ 13477 112
* 267 584
* 5 13479
* 17 13479
+ 13481 4473
+ 17 13482
+ 909 13483
+ 13480 13484
+ 5 13485
+ 13486 127
= 13487 1
+ 13476 112
+ 1 13489
+ 13485 127
+ 5 13491
= 13492 8
= 13491 1
+ 13475 112
+ 13463 13495
+ 13484 127
+ 13480 13497
+ 13480 1
= 13498 13499
= 13497 1
+ 13474 112
+ 3831 13502
+ 13483 127
+ 909 13504
+ 909 1
= 13505 13506
= 13504 1
+ 13473 112
+ 5 13509
+ 13482 127
+ 17 13511
= 13512 25
+ 13482 1
+ 4473 1
+ 13481 13515
= 13514 13516
* 584 591
* 112 13518
+ 13519 5
+ 13520 1
+ 13519 8
= 13521 13522
all 13523
spec 23 13464 2627
spec 13524 268 13525
spec 13517 112 13526
refl 13510
law 13528
subst 13513 13509 13466 13527 13529
+ 13483 1
+ 17 13514
= 13531 13532
+ 112 8
= 159 13534
all 13535
spec 23 5 2627
spec 13536 13473 13537
spec 13533 112 13538
subst 13508 13510 13467 13530 13539
refl 13503
law 13541
subst 13507 13502 13467 13540 13542
+ 13484 1
+ 909 13531
= 13544 13545
+ 6737 5
+ 13547 1
+ 6737 8
= 13548 13549
all 13550
spec 23 3831 2627
spec 13551 13474 13552
spec 13546 112 13553
subst 13501 13503 13468 13543 13554
refl 13496
law 13556
subst 13500 13495 13468 13555 13557
+ 13485 1
+ 13480 13544
= 13559 13560
* 17 13518
+ 13562 5
+ 13563 1
+ 13562 8
= 13564 13565
all 13566
spec 23 13463 2627
spec 13567 13475 13568
spec 13561 112 13569
subst 13494 13496 13469 13558 13570
refl 13490
law 13572
subst 13493 13489 13469 13571 13573
+ 13486 1
+ 5 13559
= 13575 13576
spec 23 1 2627
spec 22 13476 13578
spec 13577 112 13579
subst 13488 13490 13470 13574 13580
= 13443 2757
= 13442 1
+ 7376 267
+ 51 13584
* 13 13585
+ 5 17
+ 13479 584
+ 51 13588
* 13587 13589
= 13590 1
+ 13463 3831
+ 1 13592
+ 13593 13474
+ 13480 909
+ 5 13595
+ 13596 13483
= 13597 1
+ 13592 13474
+ 1 13599
+ 13595 13483
+ 5 13601
= 13602 8
+ 13595 1
+ 13480 13506
= 13604 13605
spec 13567 3831 13568
spec 13606 13474 13607
refl 13600
law 13609
subst 13603 13599 13476 13608 13610
+ 13596 1
+ 5 13604
= 13612 13613
spec 22 13592 13578
spec 13614 13474 13615
subst 13598 13600 13477 13611 13616
* 1 13585
* 5 13585
+ 13618 13619
* 5 13589
* 17 13589
+ 13621 13622
= 13623 1
+ 13593 13619
+ 13596 13622
= 13626 13612
= 13622 1
* 5 13584
+ 1845 13629
* 17 51
* 17 13588
+ 13631 13632
= 13633 1
+ 5 13629
+ 17 13632
= 13636 25
+ 13479 1
* 17 13638
+ 13481 70
= 13639 13640
* 112 8
+ 148 326
= 13642 13643
all 13644
spec 74 5 2627
spec 13645 7376 13646
spec 13641 267 13647
refl 13635
law 13649
subst 13637 13629 13473 13648 13650
+ 1 13632
= 13633 13652
refl 13630
law 13654
subst 13653 1845 5 7960 13655
subst 13634 13635 13474 13651 13656
* 17 304
+ 13631 70
= 13658 13659
spec 13645 51 13646
spec 13660 13584 13661
subst 13628 13630 13474 13657 13662
refl 13625
law 13664
subst 13627 13619 13474 13663 13665
+ 1 13622
= 13623 13667
= 13621 1
* 1 13584
+ 52 13670
* 5 13588
+ 1845 13672
= 13673 1
+ 1 13670
+ 5 13672
= 13676 8
* 5 13638
+ 13480 59
= 13678 13679
spec 74 1 2627
spec 73 7376 13681
spec 13680 267 13682
refl 13675
law 13684
subst 13677 13670 13592 13683 13685
+ 1 13672
= 13673 13687
spec 53 1 2627
refl 13671
law 13690
subst 13688 52 1 13689 13691
subst 13674 13675 13593 13686 13692
* 5 304
+ 1845 59
= 13694 13695
spec 73 51 13681
spec 13696 13584 13697
subst 13669 13671 13593 13693 13698
refl 13620
law 13700
subst 13668 13618 13593 13699 13701
subst 13624 13625 13594 13666 13702
* 13587 1
+ 59 70
= 13704 13705
spec 80 1 2627
spec 79 5 13707
spec 13706 13585 13708
subst 13591 13620 13594 13703 13709
subst 13591 13594 13477 13617 13710
* 13 11655
* 13587 11682
= 13713 13704
= 11682 1
+ 13584 51
+ 13588 51
= 13717 1
+ 51 267
+ 7376 13719
+ 13479 304
+ 51 13638
= 13721 13722
+ 13518 8
+ 13518 1
+ 5 13725
= 13724 13726
all 13727
spec 34 7376 2627
spec 13728 51 13729
spec 13723 267 13730
+ 7376 8290
+ 584 51
+ 13479 13733
= 13734 13638
+ 1 584
= 1500 13736
spec 15 267 2627
spec 13737 51 13738
refl 13732
law 13740
subst 13735 8290 13719 13739 13741
+ 13588 1
+ 13479 1500
= 13743 13744
+ 13518 5
+ 13746 1
= 13747 13724
all 13748
spec 23 7376 2627
spec 13749 267 13750
spec 13745 51 13751
subst 13718 13732 13720 13742 13752
subst 13718 13720 13585 13731 13753
s 13584
= 1 13717
+ 13584 0
s 13757
+ 13588 0
s 13759
= 13760 193
add0 13584
law 13762
refl 13758
law 13764
subst 13761 13757 13584 13763 13765
addS 13584 0
law 13767
subst 13718 13758 13755 13766 13768
refl 13716
law 13770
subst 13756 13716 13755 13769 13771
= 11682 193
= 11681 1
* 8276 267
* 13719 584
= 13776 1
+ 267 7376
spec 13737 7376 13738
+ 13112 7376
* 51 584
+ 13781 13479
+ 1 13479
= 13782 13783
spec 56 267 2627
refl 13780
law 13786
subst 13784 13112 267 13785 13787
* 13719 1
+ 55 1191
= 13789 13790
+ 51 5
* 13792 1
+ 55 59
= 13793 13794
all 13795
spec 80 51 2627
spec 13796 127 13797
spec 13791 267 13798
subst 13777 13780 13778 13788 13799
subst 13777 13778 13584 13779 13800
= 11681 3226
= 635 1
= 1 8290
= 8290 1
+ 127 0
s 13806
= 7871 193
add0 127
law 13809
refl 13807
law 13811
subst 13808 13806 127 13810 13812
addS 127 0
law 13814
subst 13805 13807 633 13813 13815
refl 8288
law 13817
subst 13804 8288 633 13816 13818
subst 13803 8288 8276 8293 13819
refl 11654
law 13821
subst 13802 633 8276 13820 13822
subst 13774 13775 13584 13801 13823
refl 11655
law 13825
subst 13773 11654 13584 13824 13826
subst 13715 13755 13716 13772 13827
subst 13715 13716 13585 13754 13828
refl 13712
law 13830
subst 13714 11655 13585 13829 13831
= 13442 11687
spec 12968 1 12969
refl 13438
law 13835
subst 13833 8 13 13834 13836
subst 13583 13712 13586 13832 13837
subst 13583 13586 13477 13711 13838
refl 13439
law 13840
subst 13582 13438 13477 13839 13841
subst 13472 13478 13470 13581 13842
subst 13471 13439 13470 13843 13841
+ 13467 13593
+ 4473 127
+ 13481 13846
+ 17 13847
+ 13848 13596
= 13849 1
+ 3831 13466
+ 13463 13851
+ 1 13852
+ 5 13853
+ 909 13847
+ 13480 13855
+ 5 13856
+ 17 13857
= 13858 1
+ 5 13852
+ 1 13860
+ 17 13856
+ 5 13862
= 13863 8
= 13862 1
+ 5 13851
+ 13463 13866
+ 17 13855
+ 13480 13868
= 13869 13499
+ 17 13506
+ 909 25
= 13871 13872
+ 5 113
= 13534 13874
all 13875
spec 34 5 2627
spec 13876 3831 13877
spec 13873 13466 13878
refl 13867
law 13880
subst 13870 13866 13468 13879 13881
+ 17 13499
+ 13480 25
= 13883 13884
spec 13876 13463 13877
spec 13885 13851 13886
subst 13865 13867 13469 13882 13887
refl 13861
law 13889
subst 13864 13860 13469 13888 13890
spec 13876 1 13877
spec 32 13852 13892
subst 13859 13861 13470 13891 13893
+ 13466 13593
+ 5 13895
+ 13847 13596
+ 17 13897
= 13898 25
= 13897 1
+ 3831 13465
+ 13463 13901
+ 1 13902
+ 13464 13903
+ 909 13846
+ 13480 13905
+ 5 13906
+ 13481 13907
= 13908 1
+ 13464 13902
+ 1 13910
+ 13481 13906
+ 5 13912
= 13913 8
= 13912 1
+ 13464 13901
+ 13463 13916
+ 13481 13905
+ 13480 13918
= 13919 13499
+ 13481 13506
+ 13481 1
+ 909 13922
= 13921 13923
+ 13519 1
+ 5 13925
= 13522 13926
all 13927
spec 34 13464 2627
spec 13928 3831 13929
spec 13924 13465 13930
refl 13917
law 13932
subst 13920 13916 13851 13931 13933
+ 13481 13499
+ 13480 13922
= 13935 13936
spec 13928 13463 13929
spec 13937 13901 13938
subst 13915 13917 13852 13934 13939
refl 13911
law 13941
subst 13914 13910 13852 13940 13942
+ 13481 8
+ 5 13922
= 13944 13945
spec 13928 1 13929
spec 13946 13902 13947
subst 13909 13911 13853 13943 13948
+ 13465 13593
+ 13464 13950
+ 13846 13596
+ 13481 13952
= 13953 13922
= 13952 1
+ 3831 112
+ 13463 13956
+ 1 13957
+ 268 13958
+ 909 127
+ 13480 13960
+ 5 13961
+ 4473 13962
= 13963 1
+ 268 13957
+ 1 13965
+ 4473 13961
+ 5 13967
= 13968 8
= 13967 1
+ 268 13956
+ 13463 13971
+ 4473 13960
+ 13480 13973
= 13974 13499
+ 4473 13506
+ 909 13515
= 13976 13977
+ 2412 8
+ 2412 1
+ 5 13980
= 13979 13981
all 13982
spec 34 268 2627
spec 13983 3831 13984
spec 13978 112 13985
refl 13972
law 13987
subst 13975 13971 13901 13986 13988
+ 4473 13499
+ 13480 13515
= 13990 13991
spec 13983 13463 13984
spec 13992 13956 13993
subst 13970 13972 13902 13989 13994
refl 13966
law 13996
subst 13969 13965 13902 13995 13997
+ 4473 8
+ 5 13515
= 13999 14000
spec 13983 1 13984
spec 14001 13957 14002
subst 13964 13966 13903 13998 14003
+ 112 13593
+ 268 14005
+ 127 13596
+ 4473 14007
= 14008 13515
= 14007 1
+ 112 13592
+ 1 14011
+ 127 13595
+ 5 14013
= 14014 8
= 14013 1
+ 112 3831
+ 13463 14017
+ 127 909
+ 13480 14019
= 14020 13499
= 128 2757
spec 15 112 2627
spec 14022 3831 14023
refl 14018
law 14025
subst 14021 14017 13956 14024 14026
+ 127 13499
+ 13480 128
= 14028 14029
+ 267 8
+ 5 1119
= 14031 14032
all 14033
spec 34 112 2627
spec 14034 13463 14035
spec 14030 3831 14036
subst 14016 14018 13957 14027 14037
refl 14012
law 14039
subst 14015 14011 13957 14038 14040
spec 14034 1 14035
spec 8283 13592 14042
subst 14010 14012 13958 14041 14043
refl 14006
law 14045
subst 14009 14005 13958 14044 14046
+ 13846 1
+ 4473 128
= 14048 14049
+ 2412 5
+ 14051 1
= 14052 13979
all 14053
spec 23 268 2627
spec 14054 112 14055
spec 14050 13593 14056
subst 13955 14006 13959 14047 14057
subst 13955 13959 13903 14004 14058
refl 13951
law 14060
subst 13954 13950 13903 14059 14061
+ 13847 1
+ 13481 14048
= 14063 14064
spec 13524 13465 13525
spec 14065 13593 14066
subst 13900 13951 13904 14062 14067
subst 13900 13904 13853 13949 14068
refl 13896
law 14070
subst 13899 13895 13853 14069 14071
+ 13848 1
+ 17 14063
= 14073 14074
spec 13536 13466 13537
spec 14075 13593 14076
subst 13850 13896 13854 14072 14077
subst 13850 13854 13470 13894 14078
+ 13467 12235
+ 13848 13455
= 14081 14073
= 13455 1
* 13585 1
* 13589 5
= 14085 1
* 13584 1
+ 55 14087
* 13588 5
+ 233 14089
= 14090 1
+ 1 14087
+ 5 14089
= 14093 8
= 14089 1
+ 7416 1191
* 13479 5
+ 14097 8527
= 14098 1
+ 13463 1191
+ 13480 8527
= 14101 13499
= 1551 3226
spec 66 267 2627
spec 14103 1 14104
refl 14100
law 14106
subst 14102 1191 3831 14105 14107
+ 1 8527
= 14098 14109
= 14097 1
* 127 3831
* 267 909
= 14113 1
* 1691 267
* 268 1
* 5 1191
= 14116 14117
spec 85 127 4788
spec 14118 267 14119
* 1097 267
* 7399 584
= 14122 3226
spec 6021 1 6022
refl 14121
law 14125
subst 14123 1097 1691 14124 14126
= 1 14122
spec 8531 1 8532
spec 7402 267 14129
subst 14128 14121 14112 14130 14126
subst 14114 14121 14115 14127 14131
subst 14114 14115 13463 14120 14132
* 267 8527
= 14134 1191
refl 7417
law 14136
subst 14135 1191 3831 14105 14137
* 13479 1
* 267 1551
= 14139 14140
spec 8531 267 8532
spec 14141 1 14142
subst 14111 7417 14112 14138 14143
subst 14111 14112 13463 14133 14144
refl 14096
law 14146
subst 14110 7416 13463 14145 14147
subst 14099 14100 13592 14108 14148
* 13588 1
+ 14139 1551
= 14150 14151
* 13746 1
* 13518 1
+ 14154 59
= 14153 14155
all 14156
spec 80 7376 2627
spec 14157 267 14158
spec 14152 1 14159
subst 14095 14096 13592 14149 14160
refl 14092
law 14162
subst 14094 14087 13592 14161 14163
+ 1 14089
= 14090 14165
refl 14088
law 14167
subst 14166 55 1 2661 14168
subst 14091 14092 13593 14164 14169
* 13589 1
+ 55 14150
= 14171 14172
spec 13796 13584 13797
spec 14173 1 14174
subst 14086 14088 13593 14170 14175
= 13455 64
subst 14177 11655 13585 13829 13458
subst 14083 14084 13593 14176 14178
refl 14080
law 14180
subst 14082 12235 13593 14179 14181
+ 1 13455
= 13461 14183
= 13452 1
= 13452 2757
= 13451 1
= 13451 70
refl 13445
law 14189
subst 14188 11655 13585 13829 14190
subst 14187 13619 13474 13663 14191
refl 13446
law 14193
subst 14186 13445 13474 14192 14194
subst 14185 13502 13467 13540 14195
+ 13446 12235
refl 14197
law 14198
subst 14184 13446 13467 14196 14199
subst 13462 14080 13845 14182 14200
subst 13462 13845 13470 14079 14201
subst 13462 13470 13439 13844 14202
subst 13454 12235 17 13460 14203
subst 13444 13446 584 13450 14204
mp 13440 13441 14205
intro 14206
mp 13437 2627 14207
intro 14208
gen 14209
mp 13431 2627 14210
intro 14211
dne 14212
mp 13428 2627 14213
intro 14214
gen 14215
mp 537 13423 14216
intro 14217
dne 14218
mp 551 13417 14219
intro 14220
intro 14221
intro 14222
gen 14223
gen 14224
gen 14225
gen 14226
gen 14227
mp 561 13410 14228
intro 14229
+ 2081 17
* 738 14231
+ 112 14232
= 14233 1
* 1 5439
* 112 112
* 17 14236
* 1 14237
+ 17 5439
+ 5 14239
+ 14238 14240
+ 14235 14241
+ 4782 14242
+ 64 14243
* 5 14231
+ 14245 112
* 14246 633
+ 14247 17
= 1 14248
= 14248 1
+ 14238 14239
+ 14235 14251
+ 4782 14252
+ 64 14253
+ 14254 5
* 5 3773
* 127 127
* 112 14257
* 5 14258
+ 112 2662
+ 14259 14260
+ 7373 14261
+ 14256 14262
+ 4771 14263
+ 14264 17
= 14265 1
+ 14253 5
+ 64 14267
+ 14263 17
+ 4771 14269
+ 4771 1
= 14270 14271
= 14269 1
+ 14252 5
+ 4782 14274
+ 14262 17
+ 14256 14276
+ 14256 1
= 14277 14278
= 14276 1
+ 14251 5
+ 14235 14281
+ 14261 17
+ 7373 14283
+ 7373 1
= 14284 14285
= 14283 1
+ 14239 5
+ 14238 14288
+ 14260 17
+ 14259 14290
+ 14259 1
= 14291 14292
= 14290 1
+ 5 5439
+ 17 14295
+ 112 25
+ 17 113
= 14297 14298
spec 8284 5 8285
spec 14299 5439 14300
+ 5439 5
+ 17 14302
+ 2662 17
+ 112 14304
= 14305 113
+ 2662 1
+ 1 2662
= 14307 14308
spec 15 5439 2627
spec 14309 5 14310
refl 14303
law 14312
subst 14306 14302 14295 14311 14313
+ 14260 1
+ 112 14307
= 14315 14316
spec 8303 5439 8304
spec 14317 5 14318
subst 14294 14303 14296 14314 14319
subst 14294 14296 14240 14301 14320
refl 14289
law 14322
subst 14293 14288 14240 14321 14323
+ 14261 1
+ 14259 14315
= 14325 14326
* 267 267
* 127 14328
* 17 14329
+ 14330 5
+ 14331 1
+ 14330 8
= 14332 14333
all 14334
spec 23 14238 2627
spec 14335 14239 14336
spec 14327 5 14337
subst 14287 14289 14241 14324 14338
refl 14282
law 14340
subst 14286 14281 14241 14339 14341
+ 14262 1
+ 7373 14325
= 14343 14344
* 17 7376
+ 14346 5
+ 14347 1
+ 14346 8
= 14348 14349
all 14350
spec 23 14235 2627
spec 14351 14251 14352
spec 14345 5 14353
subst 14280 14282 14242 14342 14354
refl 14275
law 14356
subst 14279 14274 14242 14355 14357
+ 14263 1
+ 14256 14343
= 14359 14360
* 17 869
+ 14362 5
+ 14363 1
+ 14362 8
= 14364 14365
all 14366
spec 23 4782 2627
spec 14367 14252 14368
spec 14361 5 14369
subst 14273 14275 14243 14358 14370
refl 14268
law 14372
subst 14272 14267 14243 14371 14373
+ 14264 1
+ 4771 14359
= 14375 14376
+ 14302 1
+ 5439 8
= 14378 14379
all 14380
spec 23 64 2627
spec 14381 14253 14382
spec 14377 5 14383
subst 14266 14268 14244 14374 14384
= 14248 42
= 14247 1
+ 14235 17
+ 64 14388
* 14389 8220
+ 7373 112
+ 4771 14391
* 14392 8276
= 14393 1
+ 64 4782
+ 14395 14252
+ 4771 14256
+ 14397 1
+ 4771 14278
= 14398 14399
spec 14381 4782 14382
spec 14400 14252 14401
* 64 8220
* 14388 8220
+ 14403 14404
* 4771 8276
* 14391 8276
+ 14406 14407
= 14408 1
+ 14395 14404
+ 14397 14407
= 14411 14398
= 14407 1
+ 14235 14238
+ 14414 14239
+ 7373 14259
+ 14416 1
+ 7373 14292
= 14417 14418
spec 14351 14238 14352
spec 14419 14239 14420
* 14235 8220
* 17 8220
+ 14422 14423
* 7373 8276
* 112 8276
+ 14425 14426
= 14427 1
+ 14414 14423
+ 14416 14426
= 14430 14417
= 14426 1
+ 13631 5439
+ 4077 2662
= 14434 14308
spec 53 17 2627
refl 14433
law 14437
subst 14435 13631 17 14436 14438
* 112 304
+ 4077 326
= 14440 14441
* 127 8
+ 6756 1097
= 14443 14444
all 14445
spec 74 17 2627
spec 14446 51 14447
spec 14442 112 14448
subst 14432 14433 14239 14439 14449
refl 14429
law 14451
subst 14431 14423 14239 14450 14452
+ 1 14426
= 14427 14454
= 14425 1
* 14235 51
* 14235 112
+ 14457 14458
* 7373 51
* 7373 127
+ 14460 14461
= 14462 1
+ 14235 14458
+ 7373 14461
= 14465 14285
= 14461 1
* 5439 112
* 1 14468
* 2662 127
* 5 14470
= 14471 59
* 2662 1
* 112 1097
= 14473 14474
all 8168
spec 86 17 2627
spec 14476 112 14477
spec 14475 112 14478
refl 14469
law 14480
subst 14472 14468 14237 14479 14481
* 7373 1
* 5 14473
= 14483 14484
spec 85 5439 4788
spec 14485 112 14486
subst 14467 14469 14238 14482 14487
refl 14464
law 14489
subst 14466 14458 14238 14488 14490
+ 1 14461
= 14462 14492
spec 53 14235 2627
refl 14459
law 14495
subst 14493 14457 14235 14494 14496
subst 14463 14464 14414 14491 14497
* 7373 304
+ 14460 14483
= 14499 14500
* 14346 8
* 14346 5
* 14346 1
+ 14503 14504
= 14502 14505
all 14506
spec 74 14235 2627
spec 14507 51 14508
spec 14501 112 14509
subst 14456 14459 14414 14498 14510
refl 14424
law 14512
subst 14455 14422 14414 14511 14513
subst 14428 14429 14415 14453 14514
* 14391 1
+ 14483 326
= 14516 14517
* 14347 1
+ 14504 59
= 14519 14520
all 14521
spec 80 14235 2627
spec 14522 17 14523
spec 14518 8220 14524
subst 14413 14424 14415 14515 14525
subst 14413 14415 14252 14421 14526
refl 14410
law 14528
subst 14412 14404 14252 14527 14529
+ 1 14407
= 14408 14531
= 14406 1
* 64 51
+ 14534 4631
* 4771 51
+ 14536 4772
= 14537 1
+ 64 4631
+ 4771 4772
= 14540 14271
refl 14539
law 14542
subst 14541 4631 4782 4790 14543
+ 1 4772
= 14537 14545
spec 53 64 2627
refl 14535
law 14548
subst 14546 14534 64 14547 14549
subst 14538 14539 14395 14544 14550
* 4771 304
+ 14536 4785
= 14552 14553
* 5439 8
* 5439 5
* 5439 1
+ 14556 14557
= 14555 14558
all 14559
spec 74 64 2627
spec 14560 51 14561
spec 14554 112 14562
subst 14533 14535 14395 14551 14563
refl 14405
law 14565
subst 14532 14403 14395 14564 14566
subst 14409 14410 14396 14530 14567
* 14392 1
+ 4785 14516
= 14569 14570
* 14302 1
+ 14557 59
= 14572 14573
all 14574
spec 80 64 2627
spec 14575 14388 14576
spec 14571 8220 14577
subst 14394 14405 14396 14568 14578
subst 14394 14396 14254 14402 14579
* 14389 371
* 14392 633
= 14582 14569
= 633 1
spec 14022 51 14023
= 1 8288
= 8288 1
= 13807 193
add0 112
law 14589
refl 8255
law 14591
subst 14588 7977 112 14590 14592
addS 112 0
law 14594
subst 14587 8255 371 14593 14595
refl 8251
law 14597
subst 14586 8251 371 14596 14598
subst 14584 8251 8220 14585 14599
refl 14581
law 14601
subst 14583 371 8220 14600 14602
* 1 633
= 14247 14604
= 14246 1
+ 64 14235
+ 14607 17
+ 4771 7373
+ 14609 1
+ 4771 14285
= 14610 14611
spec 14381 14235 14382
spec 14612 17 14613
= 14246 8247
= 14245 1
* 1 14295
* 5 25
+ 4771 59
= 14618 14619
spec 73 5 13681
spec 14620 5439 14621
= 14245 59
= 14231 1
= 14231 42
spec 7390 17 7391
refl 517
law 14627
subst 14625 421 5439 14626 14628
subst 14624 14302 14295 14311 14629
refl 520
law 14631
subst 14623 517 14295 14630 14632
subst 14616 14617 14607 14622 14633
refl 521
law 14635
subst 14615 520 14607 14634 14636
subst 14606 14608 14389 14614 14637
refl 522
law 14639
subst 14605 521 14389 14638 14640
subst 14387 14581 14390 14603 14641
subst 14387 14390 14254 14580 14642
refl 523
law 14644
subst 14386 522 14254 14643 14645
subst 14250 14255 14244 14385 14646
subst 14249 523 14244 14647 14645
+ 14238 14295
+ 14235 14649
+ 4782 14650
+ 64 14651
+ 17 14652
+ 17 2662
+ 14259 14654
+ 7373 14655
+ 14256 14656
+ 4771 14657
+ 112 14658
= 14659 1
+ 17 14651
+ 64 14661
+ 112 14657
+ 4771 14663
= 14664 14271
= 14663 1
+ 17 14650
+ 4782 14667
+ 112 14656
+ 14256 14669
= 14670 14278
= 14669 1
+ 17 14649
+ 14235 14673
+ 112 14655
+ 7373 14675
= 14676 14285
= 14675 1
+ 14238 14296
+ 112 14654
+ 14259 14680
= 14681 14292
refl 14679
law 14683
subst 14682 14296 14240 14301 14684
+ 112 14292
+ 14259 113
= 14686 14687
spec 8284 14238 8285
spec 14688 14295 14689
subst 14678 14679 14241 14685 14690
refl 14674
law 14692
subst 14677 14673 14241 14691 14693
+ 112 14285
+ 7373 113
= 14695 14696
spec 8284 14235 8285
spec 14697 14649 14698
subst 14672 14674 14242 14694 14699
refl 14668
law 14701
subst 14671 14667 14242 14700 14702
+ 112 14278
+ 14256 113
= 14704 14705
spec 8284 4782 8285
spec 14706 14650 14707
subst 14666 14668 14243 14703 14708
refl 14662
law 14710
subst 14665 14661 14243 14709 14711
+ 112 14271
+ 4771 113
= 14713 14714
spec 8284 64 8285
spec 14715 14651 14716
subst 14660 14662 14244 14712 14717
= 14233 113
= 14232 1
+ 1 1030
+ 51 14721
* 14722 14295
+ 5 4775
+ 51 14724
* 14725 14654
= 14726 1
+ 4782 14414
+ 64 14728
+ 14295 14729
+ 14256 14416
+ 4771 14731
+ 14654 14732
= 14733 1
+ 14238 5439
+ 14235 14735
+ 4782 14736
+ 64 14737
+ 5 14738
+ 14259 2662
+ 7373 14740
+ 14256 14741
+ 4771 14742
+ 17 14743
= 14744 1
+ 5 14737
+ 64 14746
+ 17 14742
+ 4771 14748
= 14749 14271
= 14748 1
+ 5 14736
+ 4782 14752
+ 17 14741
+ 14256 14754
= 14755 14278
= 14754 1
+ 5 14735
+ 14235 14758
+ 17 14740
+ 7373 14760
= 14761 14285
+ 17 14292
+ 14259 25
= 14763 14764
spec 13876 14238 13877
spec 14765 5439 14766
refl 14759
law 14768
subst 14762 14758 14649 14767 14769
+ 17 14285
+ 7373 25
= 14771 14772
spec 13876 14235 13877
spec 14773 14735 14774
subst 14757 14759 14650 14770 14775
refl 14753
law 14777
subst 14756 14752 14650 14776 14778
+ 17 14278
+ 14256 25
= 14780 14781
spec 13876 4782 13877
spec 14782 14736 14783
subst 14751 14753 14651 14779 14784
refl 14747
law 14786
subst 14750 14746 14651 14785 14787
+ 17 14271
+ 4771 25
= 14789 14790
spec 13876 64 13877
spec 14791 14737 14792
subst 14745 14747 14652 14788 14793
+ 5439 14729
+ 5 14795
+ 2662 14732
+ 17 14797
= 14798 25
= 14797 1
+ 5439 14728
+ 64 14801
+ 2662 14731
+ 4771 14803
= 14804 14271
= 14803 1
+ 5439 14414
+ 4782 14807
+ 2662 14416
+ 14256 14809
= 14810 14278
= 14809 1
+ 5439 14238
+ 14235 14813
+ 2662 14259
+ 7373 14815
= 14816 14285
spec 14309 14238 14310
refl 14814
law 14819
subst 14817 14813 14735 14818 14820
+ 2662 14285
+ 7373 14307
= 14822 14823
+ 7376 8
+ 7376 1
+ 5 14826
= 14825 14827
all 14828
spec 34 5439 2627
spec 14829 14235 14830
spec 14824 14238 14831
subst 14812 14814 14736 14821 14832
refl 14808
law 14834
subst 14811 14807 14736 14833 14835
+ 2662 14278
+ 14256 14307
= 14837 14838
spec 14829 4782 14830
spec 14839 14414 14840
subst 14806 14808 14737 14836 14841
refl 14802
law 14843
subst 14805 14801 14737 14842 14844
+ 2662 14271
+ 4771 14307
= 14846 14847
spec 14829 64 14830
spec 14848 14728 14849
subst 14800 14802 14738 14845 14850
refl 14796
law 14852
subst 14799 14795 14738 14851 14853
+ 14654 1
+ 17 14307
= 14855 14856
spec 13536 5439 13537
spec 14857 14729 14858
subst 14734 14796 14739 14854 14859
subst 14734 14739 14652 14794 14860
* 51 14295
* 14721 14295
+ 14862 14863
* 51 14654
* 14724 14654
+ 14865 14866
= 14867 1
+ 14295 14863
+ 14654 14866
= 14870 14855
= 14866 1
+ 4782 14238
+ 14607 14873
+ 14256 14259
+ 14609 14875
= 14876 1
+ 14235 14873
+ 64 14878
+ 7373 14875
+ 4771 14880
= 14881 14271
+ 7373 14278
+ 14256 14285
= 14883 14884
+ 14346 1
+ 5 14886
= 14349 14887
all 14888
spec 34 14235 2627
spec 14889 4782 14890
spec 14885 14238 14891
refl 14879
law 14893
subst 14882 14878 14728 14892 14894
spec 14612 14873 14613
subst 14877 14879 14729 14895 14896
* 1030 14295
+ 14617 14898
* 5 14654
* 4775 14654
+ 14900 14901
= 14902 1
+ 14607 14898
+ 14609 14901
= 14905 14610
= 14901 1
* 1030 5
* 1030 5439
+ 14908 14909
* 4775 17
* 4775 2662
+ 14911 14912
= 14913 1
+ 4782 14909
+ 14256 14912
= 14916 14278
= 14912 1
* 112 5439
* 1 14919
* 127 2662
* 5 14921
= 14922 59
= 14921 1
* 421 112
* 2081 127
= 14926 1691
refl 14925
law 14928
subst 14927 421 5439 14626 14929
= 1 14926
* 2081 1
* 127 326
= 14932 14933
spec 7403 17 7404
spec 14934 112 14935
subst 14931 14925 14919 14936 14929
subst 14924 14925 14468 14930 14937
subst 14924 14468 14237 14479 14938
refl 14920
law 14940
subst 14923 14919 14237 14939 14941
spec 8157 5439 8158
subst 14918 14920 14238 14942 14943
refl 14915
law 14945
subst 14917 14909 14238 14944 14946
+ 1 14912
= 14913 14948
= 14911 1
* 1 148
* 5 146
= 14952 59
refl 14951
law 14954
subst 14953 148 4781 7392 14955
spec 8157 5 8158
subst 14950 14951 4782 14956 14957
refl 14910
law 14959
subst 14949 14908 4782 14958 14960
subst 14914 14915 14873 14947 14961
* 4775 25
+ 14911 8155
= 14963 14964
* 5429 8
* 5429 5
* 5429 1
+ 14967 14968
= 14966 14969
all 14970
spec 74 1030 2627
spec 14971 5 14972
spec 14965 5439 14973
subst 14907 14910 14873 14962 14974
refl 14904
law 14976
subst 14906 14898 14873 14975 14977
+ 1 14901
= 14902 14979
refl 14899
law 14981
subst 14980 14617 14607 14622 14982
subst 14903 14904 14874 14978 14983
* 14724 1
+ 59 8155
= 14985 14986
spec 79 1030 13707
spec 14987 14295 14988
subst 14872 14899 14874 14984 14989
subst 14872 14874 14729 14897 14990
refl 14869
law 14992
subst 14871 14863 14729 14991 14993
+ 1 14866
= 14867 14995
= 14865 1
* 51 5439
+ 233 14998
* 51 2662
+ 9370 15000
= 15001 1
+ 5 14998
+ 17 15000
= 15004 25
spec 56 5439 2627
refl 15003
law 15007
subst 15005 14998 5439 15006 15008
+ 1 15000
= 15001 15010
spec 56 5 2627
refl 14999
law 15013
subst 15011 233 5 15012 15014
subst 15002 15003 14295 15009 15015
* 51 25
+ 9370 55
= 15017 15018
* 51 8
+ 233 55
= 15020 15021
all 15022
spec 74 51 2627
spec 15023 5 15024
spec 15019 5439 15025
subst 14997 14999 14295 15016 15026
refl 14864
law 15028
subst 14996 14862 14295 15027 15029
subst 14868 14869 14730 14994 15030
* 14725 1
+ 55 14985
= 15032 15033
spec 13796 14721 13797
spec 15034 14295 15035
subst 14727 14864 14730 15031 15036
subst 14727 14730 14652 14861 15037
* 14722 517
* 14725 14231
= 15040 15032
refl 15039
law 15042
subst 15041 517 14295 14630 15043
* 1 14231
= 14232 15045
= 738 1
+ 14721 51
+ 14724 51
= 15049 1
+ 51 1030
+ 1 15051
+ 5 304
+ 51 8
= 15053 15054
spec 34 1 2627
spec 33 51 15056
spec 15055 1030 15057
+ 1030 51
+ 1 15059
+ 4775 51
+ 5 15061
= 15062 8
+ 4775 1
+ 1 4775
= 15064 15065
spec 15 1030 2627
spec 15066 51 15067
refl 15060
law 15069
subst 15063 15059 15051 15068 15070
+ 14724 1
+ 5 15064
= 15072 15073
spec 22 1030 13578
spec 15074 51 15075
subst 15050 15060 15052 15071 15076
subst 15050 15052 14722 15058 15077
s 14721
= 1 15049
+ 14721 0
s 15081
+ 14724 0
s 15083
= 15084 193
add0 14721
law 15086
refl 15082
law 15088
subst 15085 15081 14721 15087 15089
addS 14721 0
law 15091
subst 15050 15082 15079 15090 15092
refl 15048
law 15094
subst 15080 15048 15079 15093 15095
= 738 193
= 640 1
* 8220 1
* 8276 5
= 15100 1
+ 55 326
+ 233 6756
= 15103 1
+ 1 326
+ 5 6756
= 15106 8
refl 15105
law 15108
subst 15107 326 1030 8161 15109
+ 1 6756
= 15103 15111
refl 15102
law 15113
subst 15112 55 1 2661 15114
subst 15104 15105 14721 15110 15115
* 8276 1
+ 55 1097
= 15117 15118
spec 13796 112 13797
spec 15119 1 15120
subst 15101 15102 14721 15116 15121
= 640 64
refl 376
law 15124
subst 15123 371 8220 14600 15125
subst 15098 15099 14721 15122 15126
refl 516
law 15128
subst 15097 376 14721 15127 15129
subst 15047 15079 15048 15096 15130
subst 15047 15048 14722 15078 15131
refl 518
law 15133
subst 15046 516 14722 15132 15134
subst 14720 15039 14723 15044 15135
subst 14720 14723 14652 15038 15136
refl 519
law 15138
subst 14719 518 14652 15137 15139
subst 14234 14653 14244 14718 15140
subst 14234 14244 523 14648 15141
gen 15142
gen 15143
gen 15144
gen 15145
mp 528 14230 15146
intro 15147
imp 495 12999
all 15149
imp 15150 89
all 15151
imp 15152 89
imp 204 15153
all 15154
spec 15154 1 2627
spec 92 1 2627
mp 92 15156 15157
intro 15158
imp 375 12999
all 15160
imp 15161 89
all 15162
imp 15163 89
imp 451 15164
imp 15154 15165
all 15166
= 7 0
imp 15168 89
all 15169
imp 15170 89
imp 15171 506
all 15172
imp 15173 89
all 15174
imp 15175 89
imp 97 15176
ind 15154
* 6 112
s 15179
* 15180 1
* 253 0
s 15182
= 15181 15183
imp 15184 89
all 15185
imp 15186 89
imp 15171 15187
all 15188
spec 15174 0 2627
spec 181 1 2627
imp 97 186
imp 251 15192
= 737 17
imp 15194 89
all 15195
imp 15196 89
imp 108 9476
imp 15197 15198
all 15199
spec 125 193 2627
spec 15200 0 15201
spec 15193 1 15202
mp 15171 15203 2627
spec 97 1 2627
mp 97 15204 15205
mp 180 15191 15206
intro 15207
dne 15208
intro 15209
gen 15210
mp 15189 15190 15211
intro 15212
intro 15213
mp 15177 15178 15214
spec 12194 5 12195
mp 102 15216 12197
mp 451 15217 2627
mp 204 2627 15218
= 7 633
imp 15220 89
all 15221
imp 15222 89
* 11682 17
s 15224
= 13009 15225
imp 15226 89
all 15227
imp 15228 89
imp 15223 15229
all 15230
imp 15231 89
all 15232
imp 15233 89
* 456 5
= 15235 13205
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
= 113 112
imp 15242 89
all 15243
imp 15244 89
* 586 5
= 15246 13216
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 12990 15253
imp 13144 15254
imp 11680 15255
imp 9041 15256
imp 11255 6083
imp 317 15258
all 15259
* 757 5
s 13241
= 15261 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 451 15269
imp 11803 15270
imp 15260 15271
imp 4537 15272
all 15273
imp 436 6104
imp 317 15275
all 15276
* 790 5
* 10976 1
s 15279
= 15278 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 451 15287
imp 447 15288
imp 15277 15289
imp 3607 15290
all 15291
all 15292
spec 472 112 2627
spec 15293 17 15294
spec 15274 17 15295
spec 15257 5 15296
mp 432 15297 2627
mp 443 15298 2627
spec 92 17 2627
mp 15245 15299 15300
mp 812 15301 2627
= 7 635
imp 15303 89
all 15304
imp 15305 89
* 13346 17
s 15307
= 13378 15308
imp 15309 89
all 15310
imp 15311 89
imp 15306 15312
all 15313
imp 15314 89
all 15315
imp 15316 89
= 7 861
imp 15318 89
all 15319
imp 15320 89
* 11947 1
* 11978 17
s 15323
= 15322 15324
imp 15325 89
all 15326
imp 15327 89
imp 15321 15328
all 15329
imp 15330 89
all 15331
imp 15332 89
* 127 15308
+ 15334 17
* 13346 15335
s 15336
= 13378 15337
imp 15338 89
all 15339
imp 15340 89
imp 15306 15341
all 15342
* 17 13205
+ 15344 1
spec 15331 15345 2627
* 790 1
= 15347 5
imp 15348 89
all 15349
imp 15350 89
s 13455
* 13058 15352
* 112 15352
+ 15354 5
* 11682 15355
s 15356
= 1 15337
* 13346 1
s 15359
* 127 15360
+ 15361 1
* 13346 15362
s 15363
* 13348 15360
= 15364 15365
* 11978 1
s 15367
* 5 15368
+ 15369 1
* 11978 15370
s 15371
* 11978 5
s 15373
* 15374 15368
= 15372 15375
all 15376
spec 483 11682 2627
spec 15377 112 15378
spec 15366 5 15379
refl 15357
law 15381
subst 15358 15357 15353 15380 15382
imp 4139 89
* 13348 15308
= 13378 15385
imp 15386 89
all 15387
imp 15388 89
* 11978 267
s 15390
= 15347 15391
imp 15392 89
all 15393
imp 15394 89
* 15391 5
= 15347 15396
imp 15397 89
all 15398
imp 15399 89
imp 15395 15400
= 13298 17
imp 15402 89
all 15403
imp 15404 89
= 13298 69
imp 15406 89
all 15407
imp 15408 89
imp 15405 15409
all 15410
* 193 584
s 15412
spec 337 15413 2627
spec 15411 13058 15414
spec 15401 15352 15415
= 7 267
imp 15417 89
all 15418
imp 15419 89
= 15322 15391
imp 15421 89
all 15422
imp 15423 89
imp 13375 15424
spec 15425 1 2627
spec 209 127 12942
spec 340 1 2627
spec 339 127 15428
mp 15306 15429 2627
mp 6061 15427 15430
mp 15384 15431 2627
mp 15420 15426 15432
mp 13382 15416 15433
mp 15389 2627 15434
intro 15435
* 11978 112
s 15437
* 15391 15438
= 15322 15439
imp 15440 89
all 15441
imp 15442 89
subst 1667 1 127 2627 3728
* 861 762
s 15445
* 15446 1
= 15447 5
imp 15448 89
all 15449
imp 15450 89
* 15352 13058
= 1 15385
* 13348 1
* 1 13348
= 15454 15455
spec 66 13058 2627
spec 15456 15352 15457
refl 15353
law 15459
subst 15453 15353 15452 15458 15460
* 10946 1
= 15462 15308
imp 15463 89
all 15464
imp 15465 89
= 15447 15438
imp 15467 89
all 15468
imp 15469 89
* 15438 5
= 15447 15471
imp 15472 89
all 15473
imp 15474 89
imp 15470 15475
* 1399 795
s 15477
* 15478 1
= 15479 17
imp 15480 89
all 15481
imp 15482 89
= 15479 69
imp 15484 89
all 15485
imp 15486 89
imp 15483 15487
all 15488
spec 337 10917 2627
spec 15489 15352 15490
spec 15476 13058 15491
* 10917 17
= 15493 15352
spec 15464 17 2627
mp 15494 15495 2627
intro 15496
mp 15466 15492 15497
subst 15451 15452 15353 15461 15498
subst 15443 127 1 15444 15499
mp 15389 2627 15500
intro 15501
mp 15384 15436 15502
intro 15503
dne 15504
subst 15351 15353 15357 15383 15505
intro 15506
gen 15507
mp 15343 15346 15508
intro 15509
mp 15333 2627 15510
intro 15511
gen 15512
mp 15238 2627 15513
intro 15514
dne 15515
mp 15317 2627 15516
intro 15517
gen 15518
mp 15241 15302 15519
intro 15520
dne 15521
mp 15234 2627 15522
intro 15523
gen 15524
mp 15152 15219 15525
intro 15526
dne 15527
intro 15528
intro 15529
gen 15530
mp 15167 15215 15531
mp 15155 15159 15532
intro 15533
intro 15534
gen 15535
gen 15536
mp 515 15148 15537
intro 15538
s 148
* 17 15540
+ 15541 5
* 112 15542
s 15543
= 15544 1
* 17 17
* 5 15546
* 1 15547
+ 1178 4771
+ 15548 15549
+ 51 15550
s 421
* 15552 15540
= 1 15553
= 15553 1
+ 51 4771
+ 51 1178
* 15556 15557
+ 51 5439
+ 51 4781
* 15559 15560
= 15561 1
+ 15548 4771
+ 15557 15563
* 5 14237
+ 15565 5439
+ 15560 15566
= 15567 1
+ 1178 15563
+ 51 15569
+ 4781 15566
+ 51 15571
= 15572 304
+ 15565 1
+ 4781 15574
+ 4781 1
+ 15565 15576
= 15575 15577
+ 3773 8
+ 3773 1
+ 5 15580
= 15579 15581
all 15582
spec 34 1178 2627
spec 15583 15548 15584
spec 15578 4771 15585
refl 15570
law 15587
subst 15573 15569 15550 15586 15588
+ 15560 1
+ 51 15576
= 15590 15591
+ 13792 1
= 15593 15054
all 15594
spec 23 51 2627
spec 15595 1178 15596
spec 15592 15563 15597
subst 15568 15570 15551 15589 15598
* 51 15557
* 4771 15557
+ 15600 15601
* 51 15560
* 5439 15560
+ 15603 15604
= 15605 1
+ 15557 15601
+ 15560 15604
= 15608 15590
= 15604 1
+ 4771 15548
+ 5439 1
+ 1 5439
= 15612 15613
spec 15 4771 2627
spec 15614 15548 15615
* 4771 1178
+ 14536 15617
* 5439 51
* 5439 4781
+ 15619 15620
= 15621 1
+ 4771 15617
+ 5439 15620
= 15624 15612
= 15620 1
* 1 15546
* 5 15627
* 5 14236
* 17 15629
= 15630 1
* 64 15546
spec 4787 15546 4789
* 59 15546
* 69 14236
* 1 14236
= 15635 15636
refl 15634
law 15638
subst 15637 59 64 4796 15639
= 1 15635
spec 84 15546 4806
subst 15641 15634 15628 15642 15639
subst 15631 15634 15632 15640 15643
subst 15631 15632 15548 15633 15644
* 17 1178
* 5 15646
* 112 4781
* 17 15648
= 15649 70
= 15648 1
* 1178 17
* 4781 1
* 5 326
= 15653 15654
spec 85 17 4788
spec 15655 17 15656
* 70 17
* 148 112
= 15659 1030
spec 5433 1 5434
refl 15658
law 15662
subst 15660 70 1178 15661 15663
= 1 15659
spec 14476 1 14477
spec 4803 17 15666
subst 15665 15658 15646 15667 15663
subst 15651 15658 15652 15664 15668
subst 15651 15652 15627 15657 15669
refl 15647
law 15671
subst 15650 15646 15627 15670 15672
* 17 326
= 14557 15674
spec 4804 17 4805
spec 15675 1178 15676
subst 15626 15647 15628 15673 15677
subst 15626 15628 15548 15645 15678
refl 15623
law 15680
subst 15625 15617 15548 15679 15681
+ 1 15620
= 15621 15683
spec 53 4771 2627
refl 15618
law 15686
subst 15684 14536 4771 15685 15687
subst 15622 15623 15611 15682 15688
* 5439 304
+ 15619 14557
= 15690 15691
* 2662 8
+ 7375 14473
= 15693 15694
all 15695
spec 74 4771 2627
spec 15696 51 15697
spec 15692 1178 15698
subst 15610 15618 15611 15689 15699
subst 15610 15611 15563 15616 15700
refl 15607
law 15702
subst 15609 15601 15563 15701 15703
+ 1 15604
= 15605 15705
= 15603 1
* 51 1178
+ 4061 15708
* 51 4781
+ 4061 15710
= 15711 1
+ 51 15708
+ 51 15710
= 15714 304
spec 56 1178 2627
refl 15713
law 15717
subst 15715 15708 1178 15716 15718
+ 1 15710
= 15711 15720
refl 15709
law 15722
subst 15721 4061 51 4062 15723
subst 15712 15713 15557 15719 15724
* 51 304
+ 4061 55
= 15726 15727
spec 15023 51 15024
spec 15728 1178 15729
subst 15707 15709 15557 15725 15730
refl 15602
law 15732
subst 15706 15600 15557 15731 15733
subst 15606 15607 15564 15704 15734
* 15559 1
+ 55 14557
= 15736 15737
spec 13796 4771 13797
spec 15738 15557 15739
subst 15562 15602 15564 15735 15740
subst 15562 15564 15551 15599 15741
* 15556 474
* 15559 15540
= 15744 15736
= 15540 1
+ 1178 51
+ 1 4781
= 15576 15748
spec 15 1178 2627
spec 15749 51 15750
s 1178
+ 4781 51
= 1 15753
= 15753 1
+ 1178 0
s 15756
+ 4781 0
s 15758
= 15759 193
add0 1178
law 15761
refl 15757
law 15763
subst 15760 15756 1178 15762 15764
addS 1178 0
law 15766
subst 15755 15757 15752 15765 15767
refl 15747
law 15769
subst 15754 15747 15752 15768 15770
= 15540 193
refl 474
law 15773
subst 15772 70 1178 15661 15774
subst 15746 15752 15747 15771 15775
subst 15746 15747 15557 15751 15776
refl 15743
law 15778
subst 15745 474 15557 15777 15779
* 1 15540
= 15553 15781
= 15552 1
+ 4771 51
spec 15614 51 15615
s 4771
+ 5439 51
= 1 15787
= 15787 1
+ 4771 0
s 15790
+ 5439 0
s 15792
= 15793 193
add0 4771
law 15795
refl 15791
law 15797
subst 15794 15790 4771 15796 15798
addS 4771 0
law 15800
subst 15789 15791 15786 15799 15801
refl 15784
law 15803
subst 15788 15784 15786 15802 15804
= 15552 193
refl 479
law 15807
subst 15806 69 4771 5435 15808
subst 15783 15786 15784 15805 15809
subst 15783 15784 15556 15785 15810
refl 480
law 15812
subst 15782 479 15556 15811 15813
subst 15555 15743 15558 15780 15814
subst 15555 15558 15551 15742 15815
subst 15554 480 15551 15816 15813
+ 15550 51
+ 4781 5439
+ 15565 15819
+ 15820 51
= 15821 1
+ 51 15549
+ 15548 15823
+ 15565 304
+ 51 15574
= 15825 15826
* 17 14258
+ 15828 8
+ 15828 1
+ 5 15830
= 15829 15831
all 15832
spec 34 15548 2627
spec 15833 51 15834
spec 15827 15549 15835
+ 15549 51
+ 15548 15837
+ 15819 51
+ 15565 15839
= 15840 15574
= 15839 1
+ 1178 15556
+ 4781 304
= 15844 15591
spec 15583 51 15584
spec 15845 4771 15846
+ 1178 15784
+ 4781 15787
= 15849 15576
refl 15848
law 15851
subst 15850 15784 15556 15785 15852
+ 15819 1
+ 4781 15612
= 15854 15855
+ 3773 5
+ 15857 1
= 15858 15579
all 15859
spec 23 1178 2627
spec 15860 4771 15861
spec 15856 51 15862
subst 15842 15848 15843 15853 15863
subst 15842 15843 15823 15847 15864
refl 15838
law 15866
subst 15841 15837 15823 15865 15867
+ 15820 1
+ 15565 15854
= 15869 15870
+ 15828 5
+ 15872 1
= 15873 15829
all 15874
spec 23 15548 2627
spec 15875 15549 15876
spec 15871 51 15877
subst 15822 15838 15824 15868 15878
subst 15822 15824 15551 15836 15879
s 15550
= 1 15821
+ 15550 0
s 15883
+ 15820 0
s 15885
= 15886 193
add0 15550
law 15888
refl 15884
law 15890
subst 15887 15883 15550 15889 15891
addS 15550 0
law 15893
subst 15822 15884 15881 15892 15894
refl 15818
law 15896
subst 15882 15818 15881 15895 15897
= 15544 193
= 15543 1
* 1 4771
+ 15901 5
+ 1 15902
* 17 15903
* 5 5439
+ 15905 17
+ 5 15906
* 112 15907
= 15908 1
* 17 15902
+ 70 15910
* 112 15906
+ 148 15912
= 15913 1
+ 1178 15910
+ 4781 15912
= 15916 15576
= 15912 1
* 17 15901
+ 15919 69
* 112 15905
+ 15921 421
= 15922 1
+ 15548 69
+ 15565 421
= 15925 15574
refl 15924
law 15927
subst 15926 69 4771 5435 15928
+ 1 421
= 15922 15930
= 15921 1
* 17 4771
* 1 15933
* 5 14919
= 15935 59
= 14919 1
* 4771 17
spec 15675 17 15676
* 69 17
= 14925 1030
refl 15940
law 15942
subst 15941 69 4771 5435 15943
= 1 14925
* 112 70
= 1361 15946
spec 14476 5 14477
spec 15947 17 15948
subst 15945 15940 15933 15949 15943
subst 15937 15940 15938 15944 15950
subst 15937 15938 15547 15939 15951
refl 15934
law 15953
subst 15936 15933 15547 15952 15954
* 1178 4771
spec 15655 4771 15656
* 70 4771
* 148 5439
= 15959 14235
refl 15958
law 15961
subst 15960 70 1178 15661 15962
= 1 15959
spec 4803 4771 15666
subst 15964 15958 15919 15965 15962
subst 15932 15958 15956 15963 15966
subst 15932 15956 15934 15957 15967
subst 15932 15934 15548 15955 15968
refl 15920
law 15970
subst 15931 15919 15548 15969 15971
subst 15923 15924 15563 15929 15972
+ 15905 1
* 112 15974
+ 15921 326
= 15975 15976
spec 14446 15901 14447
spec 15977 5 15978
subst 15918 15920 15563 15973 15979
refl 15915
law 15981
subst 15917 15910 15563 15980 15982
+ 1 15912
= 15913 15984
refl 15911
law 15986
subst 15985 70 1178 15661 15987
subst 15914 15915 15569 15983 15988
spec 14446 1 14447
spec 13644 15902 15990
subst 15909 15911 15569 15989 15991
subst 15909 15569 15550 15586 15992
= 15543 326
= 15542 1
+ 15902 1
+ 15906 5
= 15997 1
+ 15901 13
+ 15905 8
+ 5 15974
= 16000 16001
* 17 2662
+ 16003 8
+ 16003 1
+ 5 16005
= 16004 16006
all 16007
spec 34 15901 2627
spec 16008 1 16009
spec 16002 5 16010
+ 15901 8
+ 15905 18
= 16013 15974
refl 16012
law 16015
subst 16014 8 13 13834 16016
+ 15906 1
+ 15905 25
= 16018 16019
+ 16003 5
+ 16021 1
= 16022 16004
all 16023
spec 23 15901 2627
spec 16024 5 16025
spec 16020 1 16026
subst 15998 16012 15999 16017 16027
subst 15998 15999 15903 16011 16028
= 15542 13
= 15541 1
* 5 15557
* 17 15560
= 16033 1
+ 5 15901
spec 12968 15901 12969
* 5 1178
+ 1845 16037
* 17 4781
+ 13631 16039
= 16040 1
+ 5 16037
+ 17 16039
= 16043 25
= 16039 1
* 64 17
spec 4787 17 4789
* 59 17
* 69 112
= 16049 1030
refl 16048
law 16051
subst 16050 59 64 4796 16052
= 1 16049
spec 84 17 4806
subst 16054 16048 16037 16055 16052
subst 16045 16048 16046 16053 16056
subst 16045 16046 15901 16047 16057
refl 16042
law 16059
subst 16044 16037 15901 16058 16060
+ 1 16039
= 16040 16062
refl 16038
law 16064
subst 16063 1845 5 7960 16065
subst 16041 16042 16035 16061 16066
spec 13660 1178 13661
subst 16034 16038 16035 16067 16068
subst 16034 16035 15902 16036 16069
= 15541 70
refl 475
law 16072
subst 16071 474 15557 15777 16073
subst 16031 16032 15902 16070 16074
refl 476
law 16076
subst 16030 475 15902 16075 16077
subst 15995 15996 15903 16029 16078
refl 477
law 16080
subst 15994 476 15903 16079 16081
subst 15900 15904 15550 15993 16082
refl 478
law 16084
subst 15899 477 15550 16083 16085
subst 15545 15881 15818 15898 16086
subst 15545 15818 15551 15880 16087
subst 15545 15551 480 15817 16088
gen 16089
gen 16090
gen 16091
mp 484 15539 16092
intro 16093
* 10296 5
* 10917 1
s 16096
= 16095 16097
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
= 58 267
imp 16105 89
all 16106
spec 11679 193 2627
spec 308 1 2627
mp 308 16108 16109
= 113 127
imp 16111 89
all 16112
imp 16113 89
imp 707 186
imp 11538 16115
spec 15200 17 15201
spec 16116 112 16117
+ 193 5
= 16119 17
spec 493 5 2627
+ 6 17
= 16122 1
+ 51 13
+ 168 5
= 1 16125
= 16125 1
+ 8218 5
= 16128 1
+ 51 18
= 16130 304
refl 15054
law 16132
subst 16131 8 13 13834 16133
+ 8218 1
+ 51 25
= 16135 16136
spec 15595 5 15596
spec 16137 1 16138
subst 16129 15054 16124 16134 16139
= 16125 13
= 168 1
+ 5 51
spec 12968 51 12969
= 1 8246
= 8246 1
+ 5 0
s 16147
= 8254 193
add0 5
law 16150
refl 16148
law 16152
subst 16149 16147 5 16151 16153
addS 5 0
law 16155
subst 16146 16148 6 16154 16156
refl 16143
law 16158
subst 16145 16143 6 16157 16159
subst 16142 16143 13792 16144 16160
refl 7
law 16162
subst 16141 6 13792 16161 16163
subst 16127 15593 16124 16140 16164
subst 16126 7 16124 16165 16163
+ 304 5
spec 15595 1 15596
spec 15594 5 16168
= 16122 42
= 6 1
+ 1 51
spec 15 1 2627
spec 14 51 16173
= 1 16143
= 16143 1
+ 1 0
s 16177
= 16148 193
add0 1
law 16180
refl 16178
law 16182
subst 16179 16177 1 16181 16183
addS 1 0
law 16185
subst 16176 16178 193 16184 16186
refl 16172
law 16188
subst 16175 16172 193 16187 16189
subst 16171 16172 304 16174 16190
refl 16119
law 16192
subst 16170 193 304 16191 16193
subst 16123 16167 16124 16169 16194
subst 16123 16124 7 16166 16195
subst 16123 7 17 2627 16196
mp 16120 16121 16197
intro 16198
mp 495 16118 16199
mp 16114 16200 2627
mp 12990 16110 16201
* 11825 5
s 15462
= 16203 16204
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
* 10296 1
* 10295 10295
* 10295 16213
s 16214
= 16212 16215
imp 16216 89
all 16217
= 304 10295
imp 16219 89
all 16220
imp 16221 89
spec 419 452 2627
= 304 640
imp 16224 89
all 16225
imp 16226 89
imp 317 16227
imp 13152 16228
spec 324 168 2627
spec 16229 267 16230
mp 13148 16231 13183
mp 4537 16232 2627
mp 16222 16223 16233
* 635 762
s 16235
* 16236 5
s 15447
= 16237 16238
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
* 633 17
* 633 11824
* 16246 16247
+ 16248 5
* 11825 16249
= 16250 16204
imp 16251 89
all 16252
imp 16253 89
* 371 10295
* 1864 16255
+ 16256 1
spec 16243 16257 2627
* 10296 16257
* 10917 16256
s 16260
= 16259 16261
spec 16252 16256 2627
= 16250 1
* 10296 16256
+ 16265 16212
* 11825 16248
+ 16267 16203
= 16268 1
+ 16265 16215
* 11824 11824
* 11824 16271
s 16272
+ 16267 16273
= 16274 1
* 585 16256
s 16276
+ 16265 16277
* 10855 16248
s 16279
+ 16267 16280
= 16281 1
+ 10296 585
* 16283 16256
s 16284
+ 11825 10855
* 16286 16248
s 16287
* 1 16248
s 16289
= 16288 16290
= 1 10946
= 10946 1
+ 371 168
* 16294 584
s 16295
+ 633 371
* 16297 591
s 16298
= 16299 1
+ 10295 585
s 16301
= 1 16286
+ 11825 1
+ 11824 1
s 16305
= 16304 16306
spec 11 10295 2627
spec 16307 585 16308
refl 16283
law 16310
subst 16303 16283 16302 16309 16311
= 16299 193
* 16297 1
+ 643 376
= 16314 16315
+ 635 5
* 16317 1
+ 12418 59
= 16318 16319
all 16320
spec 80 371 2627
spec 16321 168 16322
spec 16316 584 16323
refl 16296
law 16325
subst 16313 16295 16301 16324 16326
subst 16300 16302 16283 16312 16327
s 3293
= 10946 16329
+ 371 17
s 16331
= 1 16297
addS 371 17
law 16334
refl 16294
law 16336
subst 16333 16294 16332 16335 16337
= 635 193
+ 633 112
= 1 16340
refl 16331
law 16342
subst 16341 16331 127 2627 16343
refl 633
law 16345
subst 16339 127 16331 16344 16346
subst 13803 16332 16294 16338 16347
refl 10917
law 16349
subst 16330 633 16294 16348 16350
subst 16293 16296 16283 16328 16351
subst 16292 10917 16283 16352 16350
refl 16285
law 16354
subst 16291 16283 10917 16353 16355
+ 16265 16276
s 16357
+ 16267 16279
s 16359
= 16360 193
= 1 16287
* 16286 1
* 11825 1
* 10855 1
+ 16364 16365
= 16363 16366
+ 16236 5
* 16368 1
* 16236 1
+ 16370 59
= 16369 16371
all 16372
spec 80 10296 2627
spec 16373 585 16374
spec 16367 16256 16375
refl 16284
law 16377
subst 16362 16284 16357 16376 16378
refl 16358
law 16380
subst 16361 16357 16284 16379 16381
addS 16265 16276
law 16383
subst 16282 16358 16285 16382 16384
subst 16282 16285 16261 16356 16385
+ 16267 193
= 16274 16387
= 1 16279
= 16279 1
* 168 1864
* 584 16255
* 16391 16392
* 591 16247
* 1 16394
= 16395 16272
* 371 16246
= 1 16397
= 16397 1
* 168 5
* 371 16400
* 371 17
* 633 16402
= 16403 643
refl 16401
law 16405
subst 16404 16400 584 2627 16406
+ 15905 4781
+ 4771 16408
+ 5 16409
= 1 16403
= 16403 1
+ 5 4771
* 8220 16413
* 8276 14239
= 16415 1
+ 16413 16408
+ 14239 1
+ 17 15612
= 16418 16419
spec 13536 4771 13537
spec 16420 16408 16421
* 51 16413
* 112 16413
+ 16423 16424
* 51 14239
* 127 14239
+ 16426 16427
= 16428 1
+ 16413 16424
+ 14239 16427
= 16431 16418
= 16427 1
+ 4781 15905
+ 1 3773
= 15580 16435
spec 15 4781 2627
spec 16436 15905 16437
* 112 4771
+ 148 16439
* 127 5439
+ 146 16441
= 16442 1
+ 4781 16439
+ 3773 16441
= 16445 15580
= 16441 1
* 5 421
* 17 2081
= 16449 70
refl 16448
law 16451
subst 16450 421 5439 14626 16452
* 4781 17
spec 7385 17 7386
* 148 17
* 146 112
= 16457 1030
refl 16456
law 16459
subst 16458 148 4781 7392 16460
= 1 16457
spec 7398 17 7405
subst 16462 16456 16439 16463 16460
subst 16447 16456 16454 16461 16464
subst 16447 16454 16448 16455 16465
subst 16447 16448 15905 16453 16466
refl 16444
law 16468
subst 16446 16439 15905 16467 16469
+ 1 16441
= 16442 16471
refl 16440
law 16473
subst 16472 148 4781 7392 16474
subst 16443 16444 16434 16470 16475
* 127 25
+ 146 1097
= 16477 16478
* 267 8
+ 7399 1191
= 16480 16481
all 16482
spec 74 112 2627
spec 16483 5 16484
spec 16479 4771 16485
subst 16433 16440 16434 16476 16486
subst 16433 16434 16408 16438 16487
refl 16430
law 16489
subst 16432 16424 16408 16488 16490
+ 1 16427
= 16428 16492
= 16426 1
* 51 4771
+ 233 16495
+ 9370 14998
= 16497 1
+ 5 16495
+ 17 14998
= 16500 25
spec 56 4771 2627
refl 16499
law 16503
subst 16501 16495 4771 16502 16504
+ 1 14998
= 16497 16506
refl 16496
law 16508
subst 16507 233 5 15012 16509
subst 16498 16499 16413 16505 16510
spec 15019 4771 15025
subst 16494 16496 16413 16511 16512
refl 16425
law 16514
subst 16493 16423 16413 16513 16515
subst 16429 16430 16417 16491 16516
spec 15119 16413 15120
subst 16416 16425 16417 16517 16518
subst 16416 16417 16410 16422 16519
* 8220 16400
* 8276 16402
= 16522 15117
= 16402 1
* 8218 5
* 8220 17
= 16526 1
+ 233 69
+ 9370 421
= 16529 1
+ 5 69
+ 17 421
= 16532 25
refl 16531
law 16534
subst 16533 69 4771 5435 16535
= 16529 15930
refl 16528
law 16538
subst 16537 233 5 15012 16539
subst 16530 16531 16413 16536 16540
= 15099 15102
spec 13796 17 13797
spec 16542 5 16543
subst 16527 16528 16413 16541 16544
= 16402 1178
refl 16400
law 16547
subst 16546 168 8218 8266 16548
subst 16524 16525 16413 16545 16549
refl 16521
law 16551
subst 16523 16400 16413 16550 16552
* 1 16402
= 16403 16554
subst 16555 371 8220 14600 16406
subst 16412 16521 16414 16553 16556
subst 16412 16414 16410 16520 16557
subst 16411 16401 16410 16558 16406
+ 5 4781
* 8218 16560
+ 17 3773
* 8220 16562
= 16563 1
+ 4771 15905
+ 16560 16565
+ 5439 16003
+ 16562 16567
= 16568 1
+ 4781 16565
+ 5 16570
+ 3773 16567
+ 17 16572
= 16573 25
= 16572 1
+ 4771 16434
+ 3773 16003
+ 5439 16577
= 16578 15612
refl 16576
law 16580
subst 16579 16434 16408 16438 16581
+ 3773 15612
+ 5439 15580
= 16583 16584
+ 869 8
+ 869 1
+ 5 16587
= 16586 16588
all 16589
spec 34 4781 2627
spec 16590 4771 16591
spec 16585 15905 16592
subst 16575 16576 16409 16582 16593
refl 16571
law 16595
subst 16574 16570 16409 16594 16596
+ 16562 1
+ 17 15580
= 16598 16599
spec 13536 4781 13537
spec 16600 16565 16601
subst 16569 16571 16410 16597 16602
* 51 16560
* 17 16560
+ 16604 16605
* 51 16562
* 112 16562
+ 16607 16608
= 16609 1
+ 16560 16605
+ 16562 16608
= 16612 16598
= 16608 1
+ 69 16039
* 112 3773
+ 421 16616
= 16617 1
+ 4771 16039
+ 5439 16616
= 16620 15612
= 16616 1
* 4771 112
spec 15675 112 15676
* 421 127
= 16625 1691
refl 16049
law 16627
subst 16626 69 4771 5435 16628
= 1 16625
spec 15947 112 15948
subst 16630 16049 16039 16631 16628
subst 16622 16049 16623 16629 16632
subst 16622 16623 15905 16624 16633
refl 16619
law 16635
subst 16621 16039 15905 16634 16636
+ 1 16616
= 16617 16638
refl 16615
law 16640
subst 16639 69 4771 5435 16641
subst 16618 16619 16565 16637 16642
* 112 25
+ 421 326
= 16644 16645
spec 14446 5 14447
spec 16646 4781 16647
subst 16614 16615 16565 16643 16648
refl 16611
law 16650
subst 16613 16605 16565 16649 16651
+ 1 16608
= 16609 16653
= 16607 1
+ 233 15710
* 51 3773
+ 9370 16657
= 16658 1
+ 5 15710
+ 17 16657
= 16661 25
spec 56 4781 2627
refl 16660
law 16664
subst 16662 15710 4781 16663 16665
+ 1 16657
= 16658 16667
refl 16656
law 16669
subst 16668 233 5 15012 16670
subst 16659 16660 16560 16666 16671
spec 15019 4781 15025
subst 16655 16656 16560 16672 16673
refl 16606
law 16675
subst 16654 16604 16560 16674 16676
subst 16610 16611 16566 16652 16677
spec 16542 16560 16543
subst 16564 16606 16566 16678 16679
subst 16564 16566 16410 16603 16680
* 8218 1864
* 8220 16246
= 16683 15099
= 16246 1
* 8220 5
* 8276 17
= 16687 1
+ 233 148
+ 9370 146
= 16690 1
+ 5 148
+ 17 146
= 16693 25
refl 16692
law 16695
subst 16694 148 4781 7392 16696
+ 1 146
= 16690 16698
refl 16689
law 16700
subst 16699 233 5 15012 16701
subst 16691 16692 16560 16697 16702
spec 15119 5 15120
subst 16688 16689 16560 16703 16704
= 16246 1178
refl 1864
law 16707
subst 16706 371 8220 14600 16708
subst 16685 16686 16560 16705 16709
refl 16682
law 16711
subst 16684 1864 16560 16710 16712
* 1 16246
= 16397 16714
refl 16391
law 16716
subst 16715 168 8218 8266 16717
subst 16399 16682 16561 16713 16718
subst 16399 16561 16410 16681 16719
subst 16399 16410 16401 16559 16720
subst 16399 16401 10295 16407 16721
subst 16398 16391 10295 16722 16717
* 11824 1
= 16724 16272
= 1 16394
= 16394 1
* 584 371
* 16728 10295
* 591 633
* 16730 11824
* 1 11824
= 16731 16732
= 1969 3293
spec 66 584 2627
spec 16734 371 16735
refl 16729
law 16737
subst 16733 16728 10295 16736 16738
= 1 16731
* 16730 1
* 591 643
= 16741 16742
* 762 5
* 16744 1
* 762 59
= 16745 16746
all 16747
spec 86 584 2627
spec 16748 371 16749
spec 16743 10295 16750
subst 16740 16729 16392 16751 16738
subst 16727 16729 16213 16739 16752
refl 16392
law 16754
subst 16726 16392 16213 16753 16755
refl 16214
law 16757
subst 16725 16213 16392 16756 16758
subst 16396 10295 16391 16723 16759
* 16246 1
* 10855 16761
* 16397 1969
= 16762 16763
* 10901 59
* 640 2338
= 16765 16766
all 16767
* 9284 59
* 1003 70
= 16769 16770
all 16771
all 16772
spec 427 168 2627
spec 16773 584 16774
spec 16768 1864 16775
spec 16764 16255 16776
subst 16390 16393 16214 16760 16777
refl 16276
law 16779
subst 16389 16276 16214 16778 16780
refl 16270
law 16782
subst 16388 16214 16276 16781 16783
subst 16275 16278 16261 16386 16784
+ 16267 1
= 16268 16786
refl 16266
law 16788
subst 16787 16212 16215 2627 16789
subst 16269 16270 16261 16785 16790
+ 16248 1
* 11825 16792
+ 16267 16364
= 16793 16794
* 16236 8
+ 16237 16370
= 16796 16797
all 16798
spec 74 10296 2627
spec 16799 16256 16800
spec 16795 1 16801
subst 16264 16266 16261 16791 16802
mp 16262 16263 16803
intro 16804
mp 16254 16258 16805
intro 16806
mp 16245 2627 16807
intro 16808
gen 16809
mp 16218 16234 16810
intro 16811
dne 16812
mp 16211 2627 16813
intro 16814
gen 16815
mp 16107 16202 16816
intro 16817
dne 16818
mp 16104 2627 16819
intro 16820
gen 16821
mp 450 2627 16822
intro 16823
dne 16824
intro 16825
intro 16826
intro 16827
intro 16828
gen 16829
gen 16830
gen 16831
gen 16832
mp 473 16094 16833
intro 16834
* 2081 69
= 16836 1
* 112 83
* 112 69
* 127 16839
= 16840 1
* 112 4786
* 146 148
= 1 16843
spec 7398 70 7405
refl 423
law 16846
subst 16844 423 16842 16845 16847
= 16840 1097
= 16839 1
* 17 148
= 1 16851
= 16851 1
= 16851 70
refl 4786
law 16855
subst 16854 70 1178 15661 16856
subst 16853 16037 15901 16058 16857
subst 16852 4786 15901 16858 16856
* 17 64
= 16439 1
* 1 69
= 16448 59
refl 16862
law 16864
subst 16863 69 4771 5435 16865
* 1178 5
spec 15655 5 15656
* 70 5
= 16456 1178
refl 16869
law 16871
subst 16870 70 1178 15661 16872
= 1 16456
spec 4803 5 15666
subst 16874 16869 16860 16875 16872
subst 16861 16869 16867 16873 16876
subst 16861 16867 16862 16868 16877
subst 16861 16862 15901 16866 16878
= 16839 326
refl 83
law 16881
subst 16880 59 64 4796 16882
subst 16850 16860 15901 16879 16883
subst 16850 15901 4786 16859 16884
refl 16838
law 16886
subst 16849 83 4786 16885 16887
subst 16841 16842 423 16848 16888
spec 14934 59 14935
subst 16837 16838 423 16889 16890
gen 16891
gen 16892
gen 16893
gen 16894
mp 428 16835 16895
intro 16896
spec 410 1 2627
mp 317 16898 2627
* 168 1
* 17 15546
s 16901
= 16900 16902
imp 16903 89
all 16904
imp 16905 89
s 59
* 6 16907
= 16908 414
spec 16904 16907 2627
s 64
* 193 16911
* 1 1
* 1 16913
s 16914
= 16912 16915
subst 1760 5 193 2627 4415
* 6 5
s 16918
* 10536 16919
= 16920 1
+ 16913 16914
+ 16913 16922
+ 16913 16923
+ 1 16924
+ 1 16925
+ 1 16926
+ 51 16927
+ 51 16928
* 193 193
* 193 16930
s 16931
* 6 6
* 6 16933
s 16934
= 1 16935
= 16935 1
+ 16928 51
+ 412 413
+ 412 16939
+ 412 16940
+ 5 16941
+ 5 16942
+ 5 16943
+ 51 16944
+ 16945 51
= 16946 1
+ 16927 51
+ 51 16948
+ 16944 51
+ 51 16950
= 16951 304
= 16950 1
+ 51 16926
+ 1 16954
spec 15055 16926 15057
+ 16926 51
+ 1 16957
+ 16943 51
+ 5 16959
= 16960 8
= 16959 1
+ 51 16925
+ 1 16963
spec 15055 16925 15057
+ 16925 51
+ 1 16966
+ 16942 51
+ 5 16968
= 16969 8
= 16968 1
+ 51 16924
+ 1 16972
spec 15055 16924 15057
+ 16924 51
+ 1 16975
+ 16941 51
+ 5 16977
= 16978 8
= 16977 1
+ 51 16923
+ 16913 16981
+ 412 304
+ 412 1
+ 51 16984
= 16983 16985
+ 15546 8
+ 15546 1
+ 5 16988
= 16987 16989
all 16990
spec 34 16913 2627
spec 16991 51 16992
spec 16986 16923 16993
+ 16923 51
+ 16913 16995
+ 16940 51
+ 412 16997
= 16998 16984
= 16997 1
+ 51 16922
+ 16913 17001
spec 16986 16922 16993
+ 16922 51
+ 16913 17004
+ 16939 51
+ 412 17006
= 17007 16984
= 17006 1
+ 51 16914
+ 16913 17010
spec 16986 16914 16993
+ 16914 51
+ 16913 17013
+ 413 51
+ 412 17015
= 17016 16984
+ 413 1
+ 1 413
= 17018 17019
spec 15 16914 2627
spec 17020 51 17021
refl 17014
law 17023
subst 17017 17013 17010 17022 17024
+ 16939 1
+ 412 17018
= 17026 17027
+ 15546 5
+ 17029 1
= 17030 16987
all 17031
spec 23 16913 2627
spec 17032 16914 17033
spec 17028 51 17034
subst 17009 17014 17011 17025 17035
subst 17009 17011 17001 17012 17036
refl 17005
law 17038
subst 17008 17004 17001 17037 17039
+ 16940 1
+ 412 17026
= 17041 17042
spec 17032 16922 17033
spec 17043 51 17044
subst 17000 17005 17002 17040 17045
subst 17000 17002 16981 17003 17046
refl 16996
law 17048
subst 16999 16995 16981 17047 17049
+ 16941 1
+ 412 17041
= 17051 17052
spec 17032 16923 17033
spec 17053 51 17054
subst 16980 16996 16982 17050 17055
subst 16980 16982 16972 16994 17056
refl 16976
law 17058
subst 16979 16975 16972 17057 17059
+ 16942 1
+ 5 17051
= 17061 17062
spec 22 16924 13578
spec 17063 51 17064
subst 16971 16976 16973 17060 17065
subst 16971 16973 16963 16974 17066
refl 16967
law 17068
subst 16970 16966 16963 17067 17069
+ 16943 1
+ 5 17061
= 17071 17072
spec 22 16925 13578
spec 17073 51 17074
subst 16962 16967 16964 17070 17075
subst 16962 16964 16954 16965 17076
refl 16958
law 17078
subst 16961 16957 16954 17077 17079
+ 16944 1
+ 5 17071
= 17081 17082
spec 22 16926 13578
spec 17083 51 17084
subst 16953 16958 16955 17080 17085
subst 16953 16955 16928 16956 17086
refl 16949
law 17088
subst 16952 16948 16928 17087 17089
+ 16945 1
+ 51 17081
= 17091 17092
spec 15595 16927 15596
spec 17093 51 17094
subst 16947 16949 16929 17090 17095
s 16928
= 1 16946
+ 16928 0
s 17099
+ 16945 0
s 17101
= 17102 193
add0 16928
law 17104
refl 17100
law 17106
subst 17103 17099 16928 17105 17107
addS 16928 0
law 17109
subst 16947 17100 17097 17108 17110
refl 16938
law 17112
subst 17098 16938 17097 17111 17113
= 16935 193
= 16934 1
+ 1 16913
+ 1 17117
+ 51 17118
* 304 17119
+ 5 412
+ 5 17121
+ 51 17122
* 13792 17123
= 17124 1
+ 1 16923
+ 17119 17126
+ 5 16940
+ 17123 17128
= 17129 1
+ 17118 17126
+ 51 17131
+ 17122 17128
+ 51 17133
= 17134 304
= 17133 1
+ 17117 17126
+ 1 17137
+ 17121 17128
+ 5 17139
= 17140 8
= 17139 1
+ 16913 17126
+ 1 17143
+ 412 17128
+ 5 17145
= 17146 8
+ 412 8
+ 5 16984
= 17148 17149
spec 16991 1 16992
spec 17150 16923 17151
refl 17144
law 17153
subst 17147 17143 16925 17152 17154
+ 17121 1
= 17156 17149
spec 22 16913 13578
spec 17157 17126 17158
subst 17142 17144 16926 17155 17159
refl 17138
law 17161
subst 17141 17137 16926 17160 17162
+ 17122 1
+ 5 17156
= 17164 17165
spec 22 17117 13578
spec 17166 17126 17167
subst 17136 17138 16927 17163 17168
refl 17132
law 17170
subst 17135 17131 16927 17169 17171
+ 17123 1
+ 51 17164
= 17173 17174
spec 15595 17118 15596
spec 17175 17126 17176
subst 17130 17132 16928 17172 17177
* 51 17119
* 1 17119
+ 17179 17180
* 51 17123
* 5 17123
+ 17182 17183
= 17184 1
+ 17119 17180
+ 17123 17183
= 17187 17173
= 17183 1
* 1 17118
+ 52 17190
* 5 17122
+ 1845 17192
= 17193 1
+ 1 17190
+ 5 17192
= 17196 8
= 17192 1
* 1 17117
+ 16913 17199
* 5 17121
+ 412 17201
= 17202 16984
* 5 8
+ 412 59
= 17204 17205
spec 73 1 13681
spec 17206 16913 17207
refl 17200
law 17209
subst 17203 17199 16922 17208 17210
spec 17206 17117 17207
subst 17198 17200 16923 17211 17212
refl 17195
law 17214
subst 17197 17190 16923 17213 17215
+ 1 17192
= 17193 17217
refl 17191
law 17219
subst 17218 52 1 13689 17220
subst 17194 17195 17126 17216 17221
spec 13696 17118 13697
subst 17189 17191 17126 17222 17223
refl 17186
law 17225
subst 17188 17180 17126 17224 17226
+ 1 17183
= 17184 17228
= 17182 1
* 51 17118
+ 4061 17231
* 51 17122
+ 4061 17233
= 17234 1
+ 51 17231
+ 51 17233
= 17237 304
= 17233 1
* 51 17117
+ 55 17240
* 51 17121
+ 233 17242
= 17243 1
+ 1 17240
+ 5 17242
= 17246 8
= 17242 1
* 51 16913
+ 55 17249
* 51 412
+ 233 17251
= 17252 1
+ 1 17249
+ 5 17251
= 17255 8
spec 56 16913 2627
refl 17254
law 17258
subst 17256 17249 16913 17257 17259
+ 1 17251
= 17252 17261
refl 17250
law 17263
subst 17262 55 1 2661 17264
subst 17253 17254 17117 17260 17265
spec 15023 1 15024
spec 15022 16913 17267
subst 17248 17250 17117 17266 17268
refl 17245
law 17270
subst 17247 17240 17117 17269 17271
+ 1 17242
= 17243 17273
refl 17241
law 17275
subst 17274 55 1 2661 17276
subst 17244 17245 17118 17272 17277
spec 15022 17117 17267
subst 17239 17241 17118 17278 17279
refl 17236
law 17281
subst 17238 17231 17118 17280 17282
+ 1 17233
= 17234 17284
refl 17232
law 17286
subst 17285 4061 51 4062 17287
subst 17235 17236 17119 17283 17288
spec 15728 17118 15729
subst 17230 17232 17119 17289 17290
refl 17181
law 17292
subst 17229 17179 17119 17291 17293
subst 17185 17186 17127 17227 17294
spec 13796 1 13797
spec 13795 17119 17296
subst 17125 17181 17127 17295 17297
subst 17125 17127 16928 17178 17298
* 304 16930
* 13792 16933
= 17301 13793
= 16933 1
* 304 304
* 13792 13792
= 17305 1
+ 304 17117
spec 15594 17117 16168
* 1 304
+ 15726 17309
* 51 13792
* 5 13792
+ 17311 17312
= 17313 1
+ 304 17309
+ 13792 17312
= 17316 15593
= 17312 1
+ 52 16913
+ 1845 412
+ 1 412
= 17320 17321
refl 17319
law 17323
subst 17322 52 1 13689 17324
spec 13696 1 13697
subst 17318 17319 17117 17325 17326
refl 17315
law 17328
subst 17317 17309 17117 17327 17329
+ 1 17312
= 17313 17331
= 17311 1
+ 4061 233
= 17334 1
+ 51 55
+ 51 233
= 17337 304
refl 17336
law 17339
subst 17338 55 1 2661 17340
+ 1 233
= 17334 17342
refl 15727
law 17344
subst 17343 4061 51 4062 17345
subst 17335 17336 304 17341 17346
spec 15728 1 15729
subst 17333 15727 304 17347 17348
refl 17310
law 17350
subst 17332 15726 304 17349 17351
subst 17314 17315 17307 17330 17352
spec 13795 304 17296
subst 17306 17310 17307 17353 17354
subst 17306 17307 17119 17308 17355
* 304 193
* 13792 6
= 17358 13793
refl 17357
law 17360
subst 17359 193 304 16191 17361
* 1 6
= 16933 17363
refl 16930
law 17365
subst 17364 193 304 16191 17366
subst 17303 17357 17304 17362 17367
subst 17303 17304 17119 17356 17368
refl 17300
law 17370
subst 17302 16930 17119 17369 17371
* 1 16933
= 16934 17373
refl 16931
law 17375
subst 17374 193 304 16191 17376
subst 17116 17300 17120 17372 17377
subst 17116 17120 16928 17299 17378
refl 16932
law 17380
subst 17115 16931 16928 17379 17381
subst 16937 17097 16938 17114 17382
subst 16937 16938 16929 17096 17383
subst 16936 16932 16929 17384 17381
+ 51 304
+ 51 17117
* 17386 17387
+ 51 13792
+ 51 17121
* 17389 17390
= 17391 1
+ 1 17126
+ 51 17393
+ 17387 17394
+ 5 17128
+ 51 17396
+ 17390 17397
= 17398 1
+ 17117 17394
+ 51 17400
+ 17121 17397
+ 51 17402
= 17403 304
= 17402 1
+ 16913 17394
+ 1 17406
+ 412 17397
+ 5 17408
= 17409 8
= 17408 1
+ 16913 17393
+ 51 17412
+ 412 17396
+ 51 17414
= 17415 304
= 17414 1
spec 17150 17126 17151
subst 17417 17144 16926 17155 17418
refl 17413
law 17420
subst 17416 17412 16926 17419 17421
spec 16986 17393 16993
subst 17411 17413 16954 17422 17423
refl 17407
law 17425
subst 17410 17406 16954 17424 17426
spec 17157 17394 17158
subst 17405 17407 16955 17427 17428
subst 17405 16955 16928 16956 17429
refl 17401
law 17431
subst 17404 17400 16928 17430 17432
+ 17390 1
+ 51 17156
= 17434 17435
spec 15595 17117 15596
spec 17436 17394 17437
subst 17399 17401 16929 17433 17438
* 51 17387
* 304 17387
+ 17440 17441
* 51 17390
* 13792 17390
+ 17443 17444
= 17445 1
+ 17387 17441
+ 17390 17444
= 17448 17434
= 17444 1
+ 1 16922
+ 17387 17451
+ 5 16939
+ 17390 17453
= 17454 1
+ 17117 17451
+ 51 17456
+ 17121 17453
+ 51 17458
= 17459 304
= 17458 1
+ 16913 17451
+ 1 17462
+ 412 17453
+ 5 17464
= 17465 8
spec 17150 16922 17151
refl 17463
law 17468
subst 17466 17462 17126 17467 17469
spec 17157 17451 17158
subst 17461 17463 17393 17470 17471
refl 17457
law 17473
subst 17460 17456 17393 17472 17474
spec 17436 17451 17437
subst 17455 17457 17394 17475 17476
* 1 17387
+ 17440 17478
* 5 17390
+ 17443 17480
= 17481 1
+ 17387 17478
+ 17390 17480
= 17484 17434
= 17480 1
+ 52 17199
+ 1845 17201
= 17488 1
+ 1 17199
+ 5 17201
= 17491 8
refl 17490
law 17493
subst 17492 17199 16922 17208 17494
+ 1 17201
= 17488 17496
refl 17487
law 17498
subst 17497 52 1 13689 17499
subst 17489 17490 17451 17495 17500
spec 13696 17117 13697
subst 17486 17487 17451 17501 17502
refl 17483
law 17504
subst 17485 17478 17451 17503 17505
+ 1 17480
= 17481 17507
= 17443 1
+ 4061 17240
+ 4061 17242
= 17511 1
+ 51 17240
+ 51 17242
= 17514 304
refl 17513
law 17516
subst 17515 17240 17117 17269 17517
= 17511 17273
refl 17510
law 17520
subst 17519 4061 51 4062 17521
subst 17512 17513 17387 17518 17522
spec 15728 17117 15729
subst 17509 17510 17387 17523 17524
refl 17479
law 17526
subst 17508 17440 17387 17525 17527
subst 17482 17483 17452 17506 17528
spec 13795 17387 17296
subst 17450 17479 17452 17529 17530
subst 17450 17452 17394 17477 17531
refl 17447
law 17533
subst 17449 17441 17394 17532 17534
+ 1 17444
= 17445 17536
refl 17442
law 17538
subst 17537 17440 17387 17525 17539
subst 17446 17447 17395 17535 17540
* 17389 1
+ 55 13793
= 17542 17543
spec 13796 304 13797
spec 17544 17387 17545
subst 17392 17442 17395 17541 17546
subst 17392 17395 16929 17439 17547
* 193 1
s 17549
* 17386 17550
* 17389 16919
= 17552 17542
= 16919 1
+ 17117 51
+ 17121 51
= 17556 1
+ 51 16913
+ 1 17558
spec 15055 16913 15057
+ 16913 51
+ 1 17561
+ 412 51
+ 5 17563
= 17564 8
= 16984 17321
spec 15 16913 2627
spec 17566 51 17567
refl 17562
law 17569
subst 17565 17561 17558 17568 17570
spec 17157 51 17158
subst 17557 17562 17559 17571 17572
subst 17557 17559 17387 17560 17573
s 17117
= 1 17556
+ 17117 0
s 17577
+ 17121 0
s 17579
= 17580 193
add0 17117
law 17582
refl 17578
law 17584
subst 17581 17577 17117 17583 17585
addS 17117 0
law 17587
subst 17557 17578 17575 17586 17588
refl 17555
law 17590
subst 17576 17555 17575 17589 17591
= 16919 193
= 16918 1
* 304 1
* 13792 5
= 17596 1
+ 55 16913
+ 233 412
= 17599 17321
refl 17598
law 17601
subst 17600 55 1 2661 17602
spec 13795 1 17296
subst 17597 17598 17117 17603 17604
= 16918 64
refl 17549
law 17607
subst 17606 193 304 16191 17608
subst 17594 17595 17117 17605 17609
refl 17550
law 17611
subst 17593 17549 17117 17610 17612
subst 17554 17575 17555 17592 17613
subst 17554 17555 17387 17574 17614
refl 17551
law 17616
subst 17553 17550 17387 17615 17617
* 1 16919
= 16920 17619
s 193
= 10536 1
+ 304 51
+ 13792 51
= 17624 1
+ 51 16172
+ 51 16143
= 17627 304
refl 17626
law 17629
subst 17628 16172 304 16174 17630
spec 15594 51 16168
subst 17625 17626 17386 17631 17632
s 304
= 1 17624
+ 304 0
s 17636
+ 13792 0
s 17638
= 17639 193
add0 304
law 17641
refl 17637
law 17643
subst 17640 17636 304 17642 17644
addS 304 0
law 17646
subst 17625 17637 17634 17645 17647
refl 17623
law 17649
subst 17635 17623 17634 17648 17650
= 10536 193
refl 17621
law 17653
subst 17652 193 304 16191 17654
subst 17622 17634 17623 17651 17655
subst 17622 17623 17386 17633 17656
* 17621 17550
refl 17658
law 17659
subst 17620 17621 17386 17657 17660
subst 16921 17551 17388 17618 17661
subst 16921 17388 16929 17548 17662
subst 16921 16929 16932 17385 17663
subst 16916 193 5 16917 17664
mp 16909 16910 17665
intro 17666
mp 16906 2627 17667
intro 17668
gen 17669
mp 196 16899 17670
intro 17671
dne 17672
intro 17673
gen 17674
mp 420 16897 17675
intro 17676
mp 317 5245 2627
mp 3624 17678 5406
intro 17679
mp 192 5244 17680
intro 17681
gen 17682
mp 411 17677 17683
intro 17684
imp 398 89
all 17686
= 12215 17
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
imp 688 17692
imp 17693 89
imp 17694 89
all 17695
imp 17696 89
* 193 5
spec 388 17698 2627
spec 17697 17 17699
imp 696 89
all 17701
imp 17702 89
spec 17701 1 2627
imp 12222 696
* 453 1
+ 17706 5
= 17707 584
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
imp 10023 17712
imp 17713 89
imp 17714 10032
all 17715
= 391 591
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
imp 257 17721
imp 17722 89
= 591 259
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
imp 257 17728
imp 17729 89
imp 17723 17730
all 17731
all 17732
spec 402 112 2627
spec 17733 17 17734
spec 17716 5 17735
spec 17705 1 17736
mp 398 17737 2627
mp 266 17704 17738
intro 17739
mp 17703 2627 17740
intro 17741
gen 17742
mp 17687 17700 17743
intro 17744
dne 17745
gen 17746
gen 17747
gen 17748
mp 409 17685 17749
intro 17750
mp 397 2627 12361
intro 17752
dne 17753
mp 257 2627 17754
mp 395 2627 2627
intro 17756
intro 17757
mp 397 2627 17758
intro 17759
dne 17760
spec 536 1 2627
= 1 12374
subst 17763 391 127 2627 12382
subst 6767 391 259 12383 17764
mp 260 17762 17765
intro 17766
mp 538 2627 17767
intro 17768
gen 17769
mp 394 17761 17770
intro 17771
dne 17772
mp 263 17755 17773
intro 17774
intro 17775
gen 17776
gen 17777
gen 17778
gen 17779
mp 403 17751 17780
intro 17781
= 377 168
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 375 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 387 17792
all 17793
= 7 168
imp 17795 89
all 17796
imp 17797 89
+ 16900 5
= 17799 0
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 17798 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
ind 387
+ 58 0
= 17811 0
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
imp 308 17816
imp 17817 89
spec 17807 0 2627
mp 308 2627 16109
* 193 0
+ 17821 0
= 17822 0
spec 17813 0 2627
* 6 0
+ 17825 0
= 17826 1
mul0 193
law 17828
add0 17821
law 17830
subst 17827 17821 0 17829 17831
mp 17823 17824 17832
intro 17833
mp 17815 17820 17834
intro 17835
mp 17818 17819 17836
intro 17837
mp 17809 17810 17838
+ 643 5
= 17840 371
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 15223 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
mp 381 2627 2627
intro 17851
intro 17852
mp 383 2627 17853
intro 17854
dne 17855
+ 12418 5
= 17857 633
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
imp 15306 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
= 6 371
imp 17868 89
= 10235 633
imp 17870 89
all 17871
imp 17872 89
+ 643 168
= 17874 371
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
imp 17873 17879
imp 17880 89
spec 17865 6 2627
imp 16142 89
= 10240 5
imp 17884 89
all 17885
imp 17886 89
imp 17883 17887
imp 9476 17888
spec 210 6 2627
spec 17889 371 17890
mp 11559 17891 2627
mp 17869 17892 2627
mp 17873 2627 17893
+ 376 6
= 17895 168
spec 17876 1 2627
+ 640 168
= 17898 1
s 377
s 12404
= 17901 193
refl 17900
law 17903
subst 17902 377 17 2627 17904
addS 376 5
law 17906
subst 17899 17900 168 17905 17907
mp 17896 17897 17908
intro 17909
mp 17878 17894 17910
intro 17911
mp 17881 17882 17912
intro 17913
mp 17867 2627 17914
intro 17915
+ 643 0
= 17917 371
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 13152 17922
imp 17923 89
spec 17865 0 2627
spec 308 112 2627
mp 13152 2627 17926
* 371 193
+ 17928 0
= 17929 168
spec 17919 193 2627
+ 12845 0
= 17932 1
+ 376 371
= 12686 1
+ 64 1
+ 64 168
= 17936 17937
= 1 633
= 1 168
refl 6
law 17941
subst 17940 6 371 2627 17942
refl 371
law 17944
subst 17939 371 6 17943 17945
+ 58 6
refl 17947
law 17948
subst 17938 6 371 17946 17949
subst 17935 17895 168 17908 17950
mulS 371 1
law 17952
add0 17928
law 17954
subst 17933 17928 17934 17953 17955
subst 17933 17934 168 17951 17956
mp 17930 17931 17957
intro 17958
mp 17921 17927 17959
intro 17960
mp 17924 17925 17961
intro 17962
mp 17867 2627 17963
intro 17964
mp 17869 17916 17965
intro 17966
dne 17967
mp 17867 2627 17968
intro 17969
gen 17970
mp 380 17856 17971
intro 17972
dne 17973
intro 17974
mp 383 2627 12576
intro 17976
dne 17977
mp 375 17975 17978
mp 17850 2627 17979
intro 17980
gen 17981
mp 386 2627 17982
intro 17983
dne 17984
intro 17985
gen 17986
mp 17794 17839 17987
gen 17988
mp 389 17782 17989
intro 17990
= 8 371
imp 17992 89
all 17993
imp 17994 89
imp 17995 356
imp 317 17996
all 17997
imp 17998 360
imp 17999 89
imp 18000 89
imp 317 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 368 18006
all 18007
imp 216 89
all 18009
imp 18010 89
imp 18011 356
imp 317 18012
all 18013
imp 18014 200
imp 18015 89
imp 18016 89
imp 317 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
ind 368
= 59 168
imp 18024 89
all 18025
imp 18026 89
imp 18011 18027
imp 317 18028
all 18029
imp 102 89
imp 18030 18031
imp 18032 89
imp 18033 89
imp 308 18034
imp 18035 89
spec 18020 193 2627
= 304 0
imp 18038 89
all 18039
imp 18040 89
spec 181 0 2627
spec 4569 1 4570
spec 4568 0 18043
mp 317 18044 2627
mp 18011 18045 2627
mp 18041 18042 18046
intro 18047
dne 18048
intro 18049
intro 18050
gen 18051
mp 18030 2627 18052
mp 102 18053 12197
intro 18054
mp 18033 17820 18055
intro 18056
mp 18036 18037 18057
intro 18058
mp 18022 18023 18059
= 8 633
imp 18061 89
all 18062
imp 18063 89
imp 18064 356
imp 317 18065
all 18066
imp 707 89
imp 18067 18068
imp 18069 89
imp 18070 89
imp 317 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
* 5 168
= 304 18077
imp 18078 89
all 18079
imp 18080 89
* 17 371
= 59 18082
imp 18083 89
all 18084
imp 18085 89
imp 17995 18086
imp 317 18087
all 18088
= 113 18077
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18089 18094
imp 18095 89
imp 18096 89
imp 18081 18097
imp 18098 89
spec 18074 17363 2627
= 304 168
imp 18101 89
all 18102
imp 18103 89
spec 323 6 9247
mp 317 18105 2627
spec 308 5 2627
mp 18104 18106 18107
mp 18081 2627 18108
imp 17940 89
= 70 112
imp 18111 89
all 18112
imp 18113 89
= 70 148
imp 18115 89
all 18116
imp 18117 89
imp 18114 18118
spec 337 1 2627
spec 336 5 18120
spec 18119 168 18121
imp 436 488
imp 317 18123
spec 18124 1 2627
mp 317 18125 2627
spec 339 17 15428
spec 209 168 12942
mp 17995 18128 2627
mp 18110 18129 2627
mp 375 18127 18130
mp 352 18126 18131
mp 356 18122 18132
mp 18086 2627 18133
intro 18134
= 64 18077
spec 18084 5 2627
= 1178 18082
subst 1667 1 168 2627 3728
* 1 371
= 376 18140
spec 66 168 2627
spec 18141 5 18142
subst 18138 168 1 18139 18143
mp 18136 18137 18144
intro 18145
mp 18086 2627 18146
intro 18147
mp 18110 18135 18148
intro 18149
dne 18150
intro 18151
intro 18152
gen 18153
mp 18089 2627 18154
= 8 18077
imp 18156 89
all 18157
imp 18158 89
spec 11360 1 11361
spec 13097 17363 18160
mp 121 18161 2627
spec 347 1 2627
spec 346 6 18163
mp 18104 18164 18107
mp 18159 18162 18165
mp 18093 18155 18166
intro 18167
mp 18096 18109 18168
intro 18169
mp 18099 18100 18170
intro 18171
intro 18172
mp 121 2627 2627
intro 18174
intro 18175
mp 361 2627 18176
intro 18177
dne 18178
mp 121 18173 18179
intro 18180
mp 359 2627 2627
intro 18182
intro 18183
mp 361 2627 18184
intro 18185
dne 18186
mp 359 18181 18187
intro 18188
mp 362 2627 2627
intro 18190
intro 18191
mp 364 2627 18192
intro 18193
dne 18194
mp 362 18189 18195
intro 18196
mp 364 2627 11516
intro 18198
dne 18199
mp 317 18197 18200
intro 18201
mp 365 18202 2627
mp 18076 2627 18203
intro 18204
gen 18205
mp 367 2627 18206
intro 18207
dne 18208
intro 18209
gen 18210
mp 18008 18060 18211
gen 18212
mp 370 17991 18213
intro 18214
+ 13631 1
= 18216 69
imp 18217 89
all 18218
imp 18219 89
= 25 13631
imp 18221 89
all 18222
imp 18223 89
= 113 4077
imp 18225 89
all 18226
imp 18227 89
+ 4077 1
= 18229 5
imp 18230 89
all 18231
imp 18232 89
imp 18233 121
imp 18228 18234
spec 13098 1845 13099
spec 18235 59 18236
= 5 1845
spec 12949 1845 12950
= 1 13631
refl 1845
law 18241
subst 18240 1845 5 7960 18242
mp 18238 18239 18243
mp 18224 18237 18244
= 18229 148
imp 18246 89
all 18247
imp 18248 89
imp 317 18249
imp 15245 18250
= 147 6756
imp 18252 89
all 18253
imp 18254 89
imp 108 18255
imp 13144 18256
all 18257
+ 5427 1
= 18259 148
imp 18260 89
all 18261
imp 18262 89
imp 108 18263
imp 6089 18264
all 18265
all 18266
spec 157 5 2627
spec 18267 5 18268
spec 18258 51 18269
spec 18251 1 18270
mp 11551 18271 11553
mp 317 18272 2627
mp 18220 18245 18273
intro 18274
gen 18275
gen 18276
mp 348 18215 18277
intro 18278
+ 8246 1
= 18280 16143
imp 18281 89
all 18282
imp 18283 89
= 8301 18
imp 18285 89
all 18286
imp 18287 89
imp 18288 1432
all 18289
spec 166 5 2627
spec 18290 1 18291
spec 164 51 18292
= 169 16143
imp 18294 89
all 18295
imp 18296 89
= 18280 168
imp 18298 89
all 18299
imp 18300 89
+ 8251 1
= 18302 371
imp 18303 89
all 18304
imp 18305 89
= 18302 5
imp 18307 89
all 18308
imp 18309 89
imp 9476 18310
imp 18306 18311
+ 8288 1
= 18313 17
imp 18314 89
all 18315
imp 18316 89
= 18313 5
imp 18318 89
all 18319
imp 18320 89
imp 108 18321
imp 18317 18322
all 18323
spec 125 16143 2627
spec 18324 6 18325
spec 18312 16172 18326
= 16143 6
imp 16146 18310
spec 110 16143 2627
spec 18329 6 18330
subst 17940 6 13792 16161 17942
subst 16146 13792 6 18332 16144
mp 18328 18331 18333
mp 18301 18327 18334
= 7 16143
imp 18336 89
all 18337
imp 18338 89
= 737 168
imp 18340 89
all 18341
imp 18342 89
imp 186 9476
imp 18343 18344
spec 9489 193 9490
spec 18345 16172 18346
mp 173 18347 2627
= 193 16172
imp 16171 186
spec 110 193 2627
spec 18350 16172 18351
subst 16175 16172 304 16174 16189
subst 16171 304 16172 18353 16191
mp 18349 18352 18354
mp 18339 18348 18355
mp 18297 18335 18356
mp 18284 18293 18357
intro 18358
gen 18359
gen 18360
mp 341 18279 18361
intro 18362
= 1097 421
imp 18364 89
all 18365
imp 18366 89
* 112 64
= 18368 69
spec 18365 64 2627
* 127 4771
= 18371 1
* 326 5
* 6756 17
= 18374 1178
refl 18373
law 18376
subst 18375 326 17 2627 18377
= 1 18374
spec 8168 5 8169
subst 18379 18373 18368 18380 18377
subst 18372 18373 69 18378 18381
mp 18369 18370 18382
intro 18383
mp 18367 2627 18384
intro 18385
gen 18386
mp 329 2627 18387
intro 18388
dne 18389
intro 18390
gen 18391
gen 18392
gen 18393
mp 338 18363 18394
intro 18395
+ 4061 1
= 18397 69
imp 18398 89
all 18399
imp 18400 89
= 304 4061
imp 18402 89
all 18403
imp 18404 89
= 18397 5
imp 18406 89
all 18407
imp 18408 89
imp 18409 317
imp 18405 18410
spec 4569 4061 4570
spec 18411 59 18412
= 51 4061
imp 3608 317
spec 110 51 2627
spec 18415 4061 18416
= 1 4061
refl 4061
law 18419
subst 18418 4061 51 4062 18420
mp 18414 18417 18421
mp 18405 18413 18422
= 18397 148
imp 18424 89
all 18425
imp 18426 89
imp 317 18427
imp 565 18428
= 13163 6756
imp 18430 89
all 18431
imp 18432 89
imp 108 18433
imp 432 18434
all 18435
spec 13178 5 13179
spec 18436 51 18437
spec 18429 1 18438
mp 313 18439 2627
mp 317 18440 2627
mp 18401 18423 18441
intro 18442
intro 18443
gen 18444
gen 18445
mp 325 18396 18446
intro 18447
imp 97 308
spec 175 0 2627
spec 18449 1 18450
mp 97 18451 15205
gen 18452
mp 309 18448 18453
intro 18454
= 51 240
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
imp 238 18460
imp 18461 89
= 51 259
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
imp 257 18467
imp 18468 89
s 4775
+ 18470 1
= 18471 273
imp 18472 89
all 18473
imp 18474 89
+ 278 4775
= 51 18476
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
imp 18475 18481
imp 18482 89
imp 18469 18483
imp 251 18484
all 18485
all 18486
imp 18462 89
imp 18487 18488
imp 18489 89
imp 18490 89
imp 18462 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
spec 300 51 2627
s 4061
= 232 18498
imp 18499 89
all 18500
imp 18501 89
* 1 18498
+ 18503 51
= 51 18504
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 18502 18509
imp 18510 89
* 168 51
s 18512
= 7 18513
imp 18514 89
all 18515
imp 18516 89
* 1 18513
+ 18518 5
= 51 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18517 18524
imp 18525 89
s 4781
+ 18527 1
* 271 51
s 18529
= 18528 18530
imp 18531 89
all 18532
imp 18533 89
* 1 18530
+ 18535 4781
= 51 18536
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 18534 18541
imp 18542 89
imp 18526 18543
imp 251 18544
all 18545
all 18546
imp 18511 89
imp 18547 18548
imp 18549 89
imp 18550 89
imp 18511 18551
imp 18552 89
spec 18494 51 2627
+ 231 0
= 18555 18498
spec 18500 0 2627
= 18555 1
+ 51 51
= 1 18498
= 18498 1
= 1 18559
= 18559 1
+ 51 0
s 18564
= 18565 193
add0 51
law 18567
refl 18565
law 18569
subst 18566 18564 51 18568 18570
addS 51 0
law 18572
subst 18563 18565 231 18571 18573
refl 18559
law 18575
subst 18562 18559 231 18574 18576
= 18498 193
refl 18498
law 18579
subst 18578 4061 51 4062 18580
subst 18561 231 18559 18577 18581
subst 18560 18498 18559 18582 18580
+ 18559 0
add0 18559
law 18585
= 18555 16177
refl 18555
law 18588
subst 18587 231 18559 18577 18589
subst 18558 18584 18559 18586 18590
subst 18558 18559 18498 18583 18591
mp 18556 18557 18592
intro 18593
mp 18502 2627 18594
* 0 18498
+ 18596 51
= 51 18597
spec 18506 0 2627
= 1 18597
= 18597 1
+ 0 51
spec 3 51 2627
= 18597 16172
= 18596 1
* 0 18559
spec 49 18559 2627
= 18596 48
refl 18596
law 18609
subst 18608 18498 18559 18582 18610
subst 18605 18606 0 18607 18611
refl 18597
law 18613
subst 18604 18596 0 18612 18614
subst 18601 18602 51 18603 18615
subst 18600 18597 51 18616 18614
mp 18598 18599 18617
intro 18618
mp 18508 18595 18619
intro 18620
mp 18511 2627 18621
mp 18547 2627 11615
mp 18511 18623 18621
intro 18624
mp 18550 18622 18625
intro 18626
mp 18553 18554 18627
intro 18628
mp 18496 18497 18629
intro 18630
gen 18631
mp 303 18455 18632
intro 18633
imp 117 89
= 221 220
= 220 5414
= 17 112
imp 18637 18638
imp 16114 18639
= 5414 221
imp 18641 1607
imp 1432 18642
all 18643
spec 226 5 2627
spec 18644 17 18645
spec 18640 1 18646
imp 18068 436
spec 206 17 2627
spec 18648 5 18649
mp 18635 18650 2627
mp 447 18647 18651
* 112 6
= 1 18653
refl 220
law 18655
subst 18654 220 221 2627 18656
mp 18636 18652 18657
subst 1760 5 17 18658 4415
mp 37 2627 18659
intro 18660
= 5414 220
imp 18662 8924
imp 132 18663
= 5411 221
= 127 5
imp 18665 18666
imp 6292 18667
all 18668
spec 226 17 2627
spec 18669 5 18670
spec 18664 1 18671
mp 117 18672 2627
mp 222 18673 2627
mp 37 2627 18674
intro 18675
mp 18635 18661 18676
intro 18677
dne 18678
intro 18679
gen 18680
gen 18681
gen 18682
mp 230 18634 18683
intro 18684
= 17363 0
= 127 128
= 1 13806
refl 7977
law 18689
subst 18688 7977 112 14590 18690
subst 18687 0 1 5406 18691
subst 6062 113 17 2627 18692
intro 18693
= 17936 0
= 14271 0
imp 18696 191
spec 218 64 2627
spec 18697 1 18698
+ 4771 5
= 18700 1
= 1 18077
mulS 1 5
law 18703
refl 17363
law 18705
subst 18702 17363 17936 18704 18706
subst 18701 17363 0 2627 18707
mp 18695 18699 18708
mp 191 18694 18709
intro 18710
+ 18653 17363
+ 18653 0
= 18712 18713
+ 1 18077
= 18715 16177
= 18077 0
imp 18716 18717
+ 1 18082
= 18719 13
= 18082 5
imp 18720 18721
all 18722
spec 46 17363 2627
spec 18723 0 18724
spec 18718 18653 18725
* 127 168
+ 18727 18077
= 18728 1
* 113 6
* 8300 168
= 18731 1
* 17 6
* 112 168
= 18734 1
+ 18727 0
= 1 18736
add0 18653
law 18738
refl 18713
law 18740
subst 18737 18713 18653 18739 18741
= 1 18727
refl 18653
law 18744
subst 18743 18653 18733 2627 18745
subst 18735 18653 18713 18742 18746
* 1 168
= 18731 18748
refl 18730
law 18750
subst 18749 113 17 2627 18751
subst 18732 18733 18713 18747 18752
+ 4781 112
+ 64 18754
+ 1 18755
= 1 18731
* 8247 13792
+ 5 127
* 18759 8218
= 18760 1
+ 1 64
+ 18762 18754
+ 16413 1
+ 5 14271
= 18764 18765
spec 22 64 13578
spec 18766 18754 18767
* 1 13792
* 112 13792
+ 18769 18770
* 5 8218
* 127 8218
+ 18772 18773
= 18774 1
+ 18762 18770
+ 16413 18773
= 18777 18764
= 18773 1
+ 112 4781
spec 14022 4781 14023
+ 4077 148
* 127 51
+ 18783 146
= 18784 1
+ 112 148
+ 127 146
= 18787 128
refl 18786
law 18789
subst 18788 148 4781 7392 18790
= 18784 16698
spec 53 112 2627
refl 18782
law 18794
subst 18792 4077 112 18793 18795
subst 18785 18786 18780 18791 18796
* 127 304
+ 18783 1097
= 18798 18799
spec 16483 51 16484
spec 18800 5 18801
subst 18779 18782 18780 18797 18802
subst 18779 18780 18754 18781 18803
refl 18776
law 18805
subst 18778 18770 18754 18804 18806
+ 1 18773
= 18774 18808
= 18772 1
+ 52 64
+ 1845 4771
+ 1 4771
= 18812 18813
refl 18811
law 18815
subst 18814 52 1 13689 18816
spec 13696 5 13697
subst 18810 18811 18762 18817 18818
refl 18771
law 18820
subst 18809 18769 18762 18819 18821
subst 18775 18776 18763 18807 18822
* 18759 1
+ 59 1097
= 18824 18825
spec 79 112 13707
spec 18826 13792 18827
subst 18761 18771 18763 18823 18828
subst 18761 18763 18756 18768 18829
* 8247 6
* 18759 168
= 18832 18824
refl 18831
law 18834
subst 18833 6 13792 16161 18835
spec 14022 1 14023
subst 18749 113 8247 18837 18751
subst 18732 18831 18758 18836 18838
subst 18732 18758 18756 18830 18839
subst 18757 18730 18756 18840 18751
+ 18754 18762
+ 3773 127
+ 18843 16413
= 18844 1
+ 64 112
+ 1 18846
+ 4781 18847
+ 4771 127
+ 5 18849
+ 3773 18850
= 18851 1
+ 4781 18846
+ 1 18853
+ 3773 18849
+ 5 18855
= 18856 8
+ 3773 14271
+ 4771 15580
= 18858 18859
spec 16590 64 16591
spec 18860 112 18861
refl 18854
law 18863
subst 18857 18853 18755 18862 18864
spec 16590 1 16591
spec 15582 18846 18866
subst 18852 18854 18756 18865 18867
+ 112 18762
+ 4781 18869
+ 127 16413
+ 3773 18871
= 18872 15580
= 18871 1
+ 112 64
+ 1 18875
+ 127 4771
+ 5 18877
= 18878 8
spec 14022 64 14023
refl 18876
law 18881
subst 18879 18875 18846 18880 18882
spec 8283 64 14042
subst 18874 18876 18847 18883 18884
refl 18870
law 18886
subst 18873 18869 18847 18885 18887
+ 18843 1
+ 3773 128
= 18889 18890
+ 869 5
+ 18892 1
= 18893 16586
all 18894
spec 23 4781 2627
spec 18895 112 18896
spec 18891 18762 18897
subst 18845 18870 18848 18888 18898
subst 18845 18848 18756 18868 18899
+ 18754 17363
+ 18843 18077
= 18902 18889
= 18077 1
= 18077 59
subst 18905 6 13792 16161 18706
subst 18904 18769 18762 18819 18906
refl 18901
law 18908
subst 18903 17363 18762 18907 18909
= 18728 18715
= 18727 1
= 18727 1097
subst 18913 6 13792 16161 18745
subst 18912 18770 18754 18804 18914
refl 18712
law 18916
subst 18911 18653 18754 18915 18917
subst 18729 18901 18842 18910 18918
subst 18729 18842 18756 18900 18919
subst 18729 18756 18730 18841 18920
subst 18729 18730 18713 18753 18921
mp 18714 18726 18922
mp 18686 18711 18923
mp 8924 2627 18924
intro 18925
gen 18926
mp 116 2627 18927
intro 18928
dne 18929
intro 18930
intro 18931
gen 18932
gen 18933
gen 18934
mp 227 18685 18935
intro 18936
+ 5 193
= 18938 0
= 193 0
imp 18939 18940
imp 217 18941
all 18942
= 16177 0
imp 18944 1470
ind 217
intro 3633
mp 18945 18946 18947
= 9 0
nz 8
law 18950
s 18
= 18952 1
+ 17 6
= 1 18954
addS 5 1
law 18956
refl 18938
law 18958
subst 18955 18938 9 18957 18959
subst 18953 18938 0 2627 18960
mp 18949 18951 18961
intro 18962
dne 18963
intro 18964
intro 18965
gen 18966
mp 18943 18948 18967
gen 18968
mp 219 18937 18969
intro 18970
spec 9489 1 9490
spec 15199 5 18972
spec 10517 1 10518
mp 108 18974 2627
mp 187 18975 2627
mp 186 18973 18976
mp 204 18977 2627
mp 11596 11597 18978
intro 18979
dne 18980
intro 18981
intro 18982
gen 18983
gen 18984
mp 215 18971 18985
intro 18986
mp 192 5244 2627
= 634 112
imp 18989 89
all 18990
imp 18991 89
spec 18990 1 2627
+ 633 5
= 18994 1
= 1 133
refl 135
law 18997
subst 18996 135 17 2627 18998
subst 3833 17 135 18999 3943
= 18994 128
+ 51 8247
+ 112 193
+ 127 6
= 1 19004
= 19004 1
+ 127 13792
= 19007 1
+ 51 8300
= 19009 304
refl 8279
law 19011
subst 19010 113 8247 18837 19012
+ 127 304
+ 51 128
= 19014 19015
spec 14034 51 14035
spec 19016 1 19017
subst 19008 8279 19002 19013 19018
= 19004 128
refl 19003
law 19021
subst 19020 193 304 16191 19022
subst 19006 8278 19002 19019 19023
subst 19005 19003 19002 19024 19022
+ 8220 1
+ 8276 5
= 19027 1
+ 8276 1
= 19029 19015
spec 15595 112 15596
spec 19030 1 19031
subst 19028 8279 19002 19013 19032
= 18994 13
refl 737
law 19035
subst 19034 371 8220 14600 19036
subst 18995 19026 19002 19033 19037
subst 18995 19002 19003 19025 19038
subst 19001 193 5 16917 19039
subst 18995 135 17 19000 19040
mp 15194 18993 19041
intro 19042
mp 18992 2627 19043
intro 19044
gen 19045
mp 196 18988 19046
intro 19047
dne 19048
mp 15197 2627 19049
intro 19050
= 112 113
subst 19052 0 1 5406 7983
subst 3858 25 5 2627 19053
mp 37 2627 19054
intro 19055
dne 19056
mp 15197 2627 19057
intro 19058
mp 192 19051 19059
intro 19060
dne 19061
mp 15197 2627 19062
intro 19063
gen 19064
mp 107 2627 19065
intro 19066
dne 19067
intro 19068
intro 19069
gen 19070
gen 19071
mp 211 18987 19072
intro 19073
imp 186 89
= 8 168
imp 19076 89
all 19077
imp 19078 89
imp 19075 19079
all 19080
imp 206 19081
all 19082
imp 97 89
imp 19084 18011
all 19085
ind 206
mp 97 2627 15205
intro 19088
dne 19089
intro 19090
gen 19091
mp 19086 19087 19092
= 25 371
imp 19094 89
all 19095
imp 19096 89
spec 175 1 2627
spec 174 17 19098
spec 18648 1 2627
= 634 6
imp 19101 89
all 19102
imp 19103 89
imp 707 19104
spec 175 17 2627
spec 19105 1 19106
mp 121 19107 2627
subst 9486 193 5 16917 19108
mp 15197 2627 19109
intro 19110
mp 360 19100 19111
mp 352 19099 19112
subst 18064 193 5 16917 19113
mp 19097 2627 19114
intro 19115
gen 19116
mp 196 18988 19117
intro 19118
dne 19119
mp 19079 2627 19120
intro 19121
spec 97 6 2627
subst 17995 0 1 5406 19123
mp 19079 2627 19124
intro 19125
mp 192 19122 19126
intro 19127
dne 19128
intro 19129
gen 19130
intro 19131
gen 19132
mp 19083 19093 19133
mp 207 19074 19134
intro 19135
imp 18940 89
= 6 193
imp 19138 89
all 19139
imp 19140 89
imp 19137 19141
imp 198 19142
all 19143
= 0 193
imp 19145 89
all 19146
imp 19147 89
imp 1483 19148
ind 198
dne 6511
intro 19151
mp 19149 19150 19152
= 193 193
spec 19139 1 2627
refl 193
law 19156
mp 19154 19155 19157
intro 19158
intro 19159
intro 19160
gen 19161
mp 19144 19153 19162
mp 199 19136 19163
intro 19164
mp 186 18973 2627
spec 110 1 2627
spec 109 5 19167
subst 1760 5 1 2627 4415
mp 1667 19168 19169
mp 204 19166 19170
mp 11596 11597 19171
intro 19172
intro 19173
gen 19174
gen 19175
mp 190 19165 19176
intro 19177
nz 1
law 19179
= 18938 16147
+ 1 6
= 19182 16177
= 6 0
imp 19183 19184
+ 1 168
= 19186 13
= 168 5
imp 19187 19188
all 19189
spec 46 193 2627
spec 19190 0 19191
spec 19185 5 19192
= 18954 1
= 1 7976
refl 16147
law 19196
subst 19195 16147 5 16151 19197
subst 16127 5 16147 19198 2627
+ 17 13792
= 19200 1
+ 17 304
= 19202 16136
spec 13876 51 13877
spec 19203 1 19204
subst 19201 15054 16124 16134 19205
= 18954 25
subst 19207 193 304 16191 18959
subst 19194 15053 16124 19206 19208
subst 19194 16124 7 16166 19209
subst 19194 7 16147 19199 19210
mp 19181 19193 19211
mp 18940 19180 19212
mp 89 2627 19213
intro 19214
gen 19215
mp 179 2627 19216
intro 19217
dne 19218
intro 19219
gen 19220
mp 182 19178 19221
intro 19222
spec 18341 1 2627
+ 371 5
= 19225 193
= 1 135
refl 25
law 19228
subst 19227 25 5 2627 19229
subst 1760 5 25 19230 4415
= 19225 1
+ 51 42
s 25
s 135
= 1 19235
= 19235 1
+ 42 51
+ 5 112
+ 19239 51
= 19240 1
+ 1 8218
spec 15055 17 15057
+ 1 8246
+ 5 8251
= 19245 8
refl 19244
law 19247
subst 19246 8246 8218 8250 19248
+ 19239 1
= 19250 13874
spec 22 17 13578
spec 19251 51 19252
subst 19241 19244 19242 19249 19253
subst 19241 19242 19233 19243 19254
s 42
= 1 19240
+ 42 0
s 19258
+ 19239 0
s 19260
= 19261 193
add0 42
law 19263
refl 19259
law 19265
subst 19262 19258 42 19264 19266
addS 42 0
law 19268
subst 19241 19259 19256 19267 19269
refl 19238
law 19271
subst 19257 19238 19256 19270 19272
= 19235 193
spec 8248 1 8249
refl 19234
law 19276
subst 19274 25 42 19275 19277
subst 19237 19256 19238 19273 19278
subst 19237 19238 19233 19255 19279
subst 19236 19234 19233 19280 19277
+ 8220 5
= 19282 1
+ 51 135
= 19284 304
refl 16136
law 19286
subst 19285 25 42 19275 19287
= 19026 8279
spec 15595 17 15596
spec 19289 1 19290
subst 19283 16136 19233 19288 19291
= 19225 13
refl 169
law 19294
subst 19293 168 8218 8266 19295
subst 19232 16135 19233 19292 19296
subst 19232 19233 19234 19281 19297
subst 19226 25 5 19231 19298
mp 170 19224 19299
intro 19300
mp 18343 2627 19301
intro 19302
gen 19303
mp 107 2627 19304
intro 19305
dne 19306
intro 19307
gen 19308
gen 19309
mp 176 19223 19310
intro 19311
spec 130 1 2627
+ 113 5
= 19314 18
= 8301 113
= 8300 112
imp 19316 19317
= 11071 8
= 11070 5
imp 19319 19320
all 19321
spec 40 113 2627
spec 19322 17 19323
spec 19318 5 19324
+ 8300 17
= 19326 1
+ 1 19239
+ 133 5
= 1 19329
= 19329 1
+ 8213 5
= 19332 1
+ 5 8247
spec 32 112 13892
+ 17 8300
= 19336 25
refl 13874
law 19338
subst 19337 113 8247 18837 19339
+ 8213 1
+ 17 128
= 19341 19342
spec 13536 112 13537
spec 19343 1 19344
subst 19333 13874 19334 19340 19345
subst 19333 19334 19328 19335 19346
= 19329 13
spec 14022 5 14023
refl 159
law 19350
subst 19348 135 19239 19349 19351
subst 19331 19250 19328 19347 19352
subst 19330 159 19328 19353 19351
+ 8247 5
+ 18759 17
= 19356 1
+ 1 135
+ 5 133
= 19359 8
refl 19358
law 19361
subst 19360 135 19239 19349 19362
+ 18759 1
= 19364 8282
spec 22 112 13578
spec 19365 5 19366
subst 19357 19358 19328 19363 19367
= 19326 42
refl 19314
law 19370
subst 19369 113 8247 18837 19371
subst 19327 19355 19328 19368 19372
subst 19327 19328 159 19354 19373
subst 19327 159 18 2627 19374
mp 19315 19325 19375
mp 114 19313 19376
intro 19377
mp 132 2627 19378
intro 19379
gen 19380
mp 162 2627 19381
intro 19382
dne 19383
intro 19384
gen 19385
gen 19386
gen 19387
mp 167 19312 19388
intro 19389
+ 1287 1
= 19391 146
imp 19392 89
all 19393
imp 19394 89
+ 8073 1
= 19396 1287
imp 19397 89
all 19398
imp 19399 89
+ 4781 1097
+ 1287 19401
= 19402 146
spec 19398 19401 2627
+ 3773 64
+ 8073 19405
= 19406 1030
= 1 13424
refl 547
law 19409
subst 19408 547 127 2627 19410
subst 3775 127 547 19411 3777
* 13424 5
+ 3773 19413
+ 8073 19414
* 13424 1
= 19415 19416
= 1 8300
refl 113
law 19419
subst 19418 113 17 2627 19420
subst 3833 17 113 19421 3943
= 19415 1
+ 4781 869
+ 3831 19424
+ 64 19425
* 547 113
* 13424 8300
= 1 19428
= 19428 1
* 2816 8247
+ 17 584
* 19432 18759
= 19433 1
+ 64 4781
+ 3831 869
+ 19435 19436
+ 4771 3773
+ 909 1956
+ 19438 19439
= 19440 1
+ 4781 19436
+ 64 19442
+ 3773 19439
+ 4771 19444
= 19445 14271
+ 3773 13506
+ 909 15580
= 19447 19448
spec 16590 3831 16591
spec 19449 869 19450
refl 19443
law 19452
subst 19446 19442 19425 19451 19453
+ 19438 1
= 19455 18859
spec 14381 4781 14382
spec 19456 19436 19457
subst 19441 19443 19426 19454 19458
* 5 8247
* 267 8247
+ 19460 19461
* 17 18759
* 584 18759
+ 19463 19464
= 19465 1
+ 19435 19461
+ 19438 19464
= 19468 19455
= 19464 1
+ 1191 1287
+ 8527 8073
= 19472 1
+ 3831 1287
+ 909 8073
= 19475 13506
spec 14103 112 14104
refl 19474
law 19478
subst 19476 1287 869 19477 19479
+ 1 8073
= 19472 19481
refl 19471
law 19483
subst 19482 1191 3831 14105 19484
subst 19473 19474 19436 19480 19485
* 584 8
+ 8527 1551
= 19487 19488
* 591 8
* 591 5
+ 19491 1969
= 19490 19492
all 19493
spec 74 267 2627
spec 19494 1 19495
spec 19489 112 19496
subst 19470 19471 19436 19486 19497
refl 19467
law 19499
subst 19469 19461 19436 19498 19500
+ 1 19464
= 19465 19502
= 19463 1
+ 59 4781
+ 69 3773
= 19506 16435
refl 19505
law 19508
subst 19507 59 64 4796 19509
spec 13645 1 13646
spec 72 112 19511
subst 19504 19505 19435 19510 19512
refl 19462
law 19514
subst 19503 19460 19435 19513 19515
subst 19466 19467 19437 19501 19516
* 19432 1
+ 70 1551
= 19518 19519
* 135 1
+ 326 59
= 19521 19522
all 19523
spec 80 5 2627
spec 19524 267 19525
spec 19520 8247 19526
subst 19434 19462 19437 19517 19527
subst 19434 19437 19426 19459 19528
* 2816 113
* 19432 8300
= 19531 19518
refl 19530
law 19533
subst 19532 113 8247 18837 19534
* 1 8300
= 19428 19536
spec 13737 5 13738
refl 19427
law 19539
subst 19537 547 2816 19538 19540
subst 19430 19530 19431 19535 19541
subst 19430 19431 19426 19529 19542
subst 19429 19427 19426 19543 19540
+ 3831 4781
+ 64 19545
+ 869 19546
+ 909 3773
+ 4771 19548
+ 1956 19549
= 19550 1
+ 869 19545
+ 64 19552
+ 1956 19548
+ 4771 19554
= 19555 14271
= 19554 1
+ 869 4781
+ 3831 19558
+ 1956 3773
+ 909 19560
= 19561 13506
+ 1956 1
+ 1 1956
= 19563 19564
spec 15 869 2627
spec 19565 4781 19566
refl 19559
law 19568
subst 19562 19558 19424 19567 19569
+ 1956 13506
+ 909 19563
= 19571 19572
+ 2703 8
+ 2703 1
+ 5 19575
= 19574 19576
all 19577
spec 34 869 2627
spec 19578 3831 19579
spec 19573 4781 19580
subst 19557 19559 19425 19570 19581
refl 19553
law 19583
subst 19556 19552 19425 19582 19584
+ 1956 14271
+ 4771 19563
= 19586 19587
spec 19578 64 19579
spec 19588 19545 19589
subst 19551 19553 19426 19585 19590
* 547 1
+ 4781 19592
+ 869 19593
+ 1956 19414
= 19595 19563
= 19414 1
+ 64 3831
+ 4781 19598
+ 4771 909
+ 3773 19600
= 19601 1
+ 4781 3831
+ 64 19603
+ 3773 909
+ 4771 19605
= 19606 14271
spec 16436 3831 16437
refl 19604
law 19609
subst 19607 19603 19545 19608 19610
spec 18860 3831 18861
subst 19602 19604 19546 19611 19612
= 19414 15580
= 19413 1
* 2816 1
* 19432 5
= 19617 1
+ 59 1191
+ 69 8527
= 19620 1
+ 64 1191
+ 4771 8527
= 19623 14271
refl 19622
law 19625
subst 19624 1191 3831 14105 19626
= 19620 14109
refl 19619
law 19629
subst 19628 59 64 4796 19630
subst 19621 19622 19598 19627 19631
spec 19520 1 19526
subst 19618 19619 19598 19632 19633
= 19413 64
refl 19592
law 19636
subst 19635 547 2816 19538 19637
subst 19615 19616 19598 19634 19638
refl 19593
law 19640
subst 19614 19592 19598 19639 19641
subst 19597 19599 19546 19613 19642
refl 19594
law 19644
subst 19596 19593 19546 19643 19645
+ 1 19414
= 19415 19647
+ 1287 19593
refl 19649
law 19650
subst 19648 1287 869 19477 19651
subst 19423 19594 19547 19646 19652
subst 19423 19547 19426 19591 19653
subst 19423 19426 19427 19544 19654
subst 19417 113 17 19422 19655
subst 19407 547 127 19412 19656
mp 19403 19404 19657
intro 19658
mp 19400 2627 19659
intro 19660
gen 19661
mp 116 2627 19662
intro 19663
dne 19664
mp 19395 2627 19665
intro 19666
gen 19667
mp 131 2627 19668
intro 19669
dne 19670
intro 19671
intro 19672
gen 19673
gen 19674
gen 19675
gen 19676
mp 158 19390 19677
intro 19678
+ 8210 1
= 19680 133
imp 19681 89
all 19682
imp 19683 89
+ 1290 1
= 19685 8210
imp 19686 89
all 19687
imp 19688 89
+ 8210 8
= 19690 133
spec 19687 8 2627
+ 1290 18
= 19693 8247
+ 13424 1
= 19693 19695
= 19693 1
+ 5 8273
+ 1 19698
+ 547 113
+ 13424 8300
= 1 19701
= 19701 1
+ 2816 8247
+ 19432 18759
= 19705 1
+ 1 8273
+ 5 19707
spec 32 8273 13892
+ 267 8247
+ 5 19710
+ 584 18759
+ 17 19712
= 19713 25
= 19712 1
+ 1 8210
+ 5 1290
= 19717 8
spec 13737 112 13738
refl 19716
law 19720
subst 19718 8210 8273 19719 19721
+ 591 8
+ 5 1917
= 19723 19724
all 19725
spec 34 267 2627
spec 19726 1 19727
spec 8238 112 19728
subst 19715 19716 19707 19722 19729
refl 19711
law 19731
subst 19714 19710 19707 19730 19732
+ 19432 1
+ 17 1500
= 19734 19735
spec 13536 267 13537
spec 19736 8247 19737
subst 19706 19711 19708 19733 19738
subst 19706 19708 19699 19709 19739
+ 2816 113
+ 19432 8300
= 19742 19734
refl 19741
law 19744
subst 19743 113 8247 18837 19745
+ 1 8300
= 19701 19747
refl 19700
law 19749
subst 19748 547 2816 19538 19750
subst 19703 19741 19704 19746 19751
subst 19703 19704 19699 19740 19752
subst 19702 19700 19699 19753 19750
+ 8273 13
+ 127 584
+ 19756 13587
= 19757 1
+ 1 2816
+ 112 19759
+ 5 19432
+ 127 19761
= 19762 1
+ 112 2816
+ 1 19764
+ 127 19432
+ 5 19766
= 19767 8
+ 127 25
= 19769 19342
spec 14034 5 14035
spec 19770 267 19771
refl 19765
law 19773
subst 19768 19764 19698 19772 19774
spec 8283 2816 14042
subst 19763 19765 19699 19775 19776
+ 267 13
+ 112 19778
+ 584 13587
+ 127 19780
= 19781 128
= 19780 1
+ 1 547
+ 5 13424
= 19785 8
refl 19784
law 19787
subst 19786 547 2816 19538 19788
spec 8238 5 19728
subst 19783 19784 19759 19789 19790
refl 19779
law 19792
subst 19782 19778 19759 19791 19793
+ 19756 1
+ 127 1500
= 19795 19796
+ 547 1
= 19798 14031
all 19799
spec 23 112 2627
spec 19800 267 19801
spec 19797 13 19802
subst 19758 19779 19760 19794 19803
subst 19758 19760 19699 19777 19804
+ 8273 8
+ 19756 18
= 19807 19795
refl 19806
law 19809
subst 19808 8 13 13834 19810
+ 1 18
= 19693 19812
refl 19690
law 19814
subst 19813 8210 8273 19719 19815
subst 19697 19806 19755 19811 19816
subst 19697 19755 19699 19805 19817
subst 19697 19699 19700 19754 19818
subst 19696 113 17 19422 19819
subst 19694 547 127 19412 19820
mp 19691 19692 19821
intro 19822
mp 19689 2627 19823
intro 19824
gen 19825
mp 116 2627 19826
intro 19827
dne 19828
mp 19684 2627 19829
intro 19830
gen 19831
mp 131 2627 19832
intro 19833
dne 19834
intro 19835
intro 19836
gen 19837
gen 19838
gen 19839
gen 19840
mp 145 19679 19841
intro 19842
= 8281 17
spec 6087 8 2627
+ 267 18
= 19846 1
= 19846 13
= 1 11070
subst 19849 8300 112 2627 11192
refl 112
law 19851
subst 4139 112 8300 19850 19852
+ 1 18759
+ 11070 5
= 1 19855
= 19855 1
+ 11364 5
= 19858 1
+ 5 2757
spec 32 127 13892
+ 17 547
= 19862 25
spec 8227 1 8228
refl 8282
law 19865
subst 19863 128 2757 19864 19866
+ 11364 1
+ 17 1119
= 19868 19869
spec 13536 127 13537
spec 19870 1 19871
subst 19859 8282 19860 19867 19872
subst 19859 19860 19854 19861 19873
= 19855 13
spec 8227 5 8228
refl 8301
law 19877
subst 19875 8300 18759 19876 19878
subst 19857 19364 19854 19874 19879
subst 19856 8301 19854 19880 19878
+ 127 13
+ 267 13587
= 19883 1
+ 5 11070
= 19885 8
refl 19747
law 19887
subst 19886 8300 18759 19876 19888
spec 8239 1 8240
spec 14033 5 19890
subst 19884 19747 19854 19889 19891
= 19846 1119
refl 8281
law 19894
subst 19893 8 13 13834 19895
subst 19847 19882 19854 19892 19896
subst 19847 19854 8301 19881 19897
subst 19848 8300 112 19853 19898
subst 19847 113 17 19422 19899
mp 19844 19845 19900
intro 19901
mp 6089 2627 19902
intro 19903
gen 19904
mp 116 2627 19905
intro 19906
dne 19907
mp 1432 2627 19908
intro 19909
gen 19910
mp 116 2627 19911
intro 19912
dne 19913
intro 19914
intro 19915
gen 19916
gen 19917
gen 19918
mp 126 19843 19919
intro 19920
= 16147 1
spec 106 0 2627
= 7976 1
subst 19924 5 1 2627 16151
mp 19922 19923 19925
intro 19926
intro 19927
gen 19928
gen 19929
mp 111 19921 19930
intro 19931
= 16172 193
spec 100 51 2627
= 1 6
subst 19935 193 304 16191 19157
subst 16176 304 193 19936 16174
mp 19933 19934 19937
intro 19938
gen 19939
mp 103 19932 19940
intro 19941
spec 95 1 2627
spec 3 1 2627
mp 3 19943 19944
intro 19945
gen 19946
mp 98 19942 19947
intro 19948
= 16177 1
spec 90 0 2627
mp 19950 19951 16181
intro 19952
gen 19953
mp 93 19949 19954
intro 19955
* 69 193
* 17 221
= 19957 19958
imp 84 19959
all 19960
* 59 0
* 1 0
* 5 19963
= 19962 19964
ind 84
* 69 0
= 19967 1
* 5 0
* 17 0
= 19970 70
= 1 19969
mul0 1
law 19973
refl 19963
law 19975
subst 19972 19963 0 19974 19976
refl 19969
law 19978
subst 19971 0 19963 19977 19979
= 1 19970
mul0 5
law 19982
subst 19981 19969 0 19983 19979
subst 3624 19969 19964 19980 19984
mul0 59
law 19986
subst 19968 0 19964 19985 19987
mp 19965 19966 19988
* 421 6
= 19990 1
+ 82 69
* 421 5
+ 19993 421
= 19994 1
+ 83 69
+ 16839 421
= 19997 1
+ 59 5
* 17 19999
+ 69 17
* 112 20001
= 20002 326
= 1 18733
mulS 5 1
law 20005
refl 221
law 20007
subst 20004 221 19999 20006 20008
refl 20000
law 20010
subst 20003 19999 221 20009 20011
= 1 20002
+ 69 1
* 112 20014
+ 16839 326
= 20015 20016
spec 14446 59 14447
spec 20017 5 20018
subst 20013 20000 19996 20019 20011
subst 19998 20000 19958 20012 20020
= 19994 15930
refl 19992
law 20023
subst 20022 82 83 2627 20024
subst 19995 19996 19958 20021 20025
mulS 69 1
law 20027
subst 19991 19992 19958 20026 20028
intro 20029
gen 20030
mp 19961 19989 20031
gen 20032
gen 20033
mp 87 19956 20034
intro 20035
+ 112 17
* 20037 5
= 20038 1
* 1 18
* 5 20037
= 20041 1
+ 1178 64
+ 4781 4771
= 20044 1
+ 70 64
+ 148 4771
+ 148 1
= 20047 20048
spec 66 1 2627
spec 65 5 20050
refl 20046
law 20052
subst 20049 64 59 20051 20053
= 20044 18813
spec 65 17 20050
refl 20043
law 20057
subst 20055 1178 70 20056 20058
subst 20045 20046 77 20054 20059
* 5 113
+ 4781 59
= 20061 20062
spec 73 17 13681
spec 20063 5 20064
subst 20042 20043 77 20060 20065
* 20037 1
* 1 20037
= 20067 20068
spec 66 18 2627
spec 20069 1 20070
subst 20039 20040 77 20066 20071
gen 20072
gen 20073
gen 20074
mp 81 20036 20075
intro 20076
* 17 18938
+ 69 220
= 20078 20079
imp 72 20080
all 20081
* 5 16177
+ 59 19969
= 20083 20084
ind 72
* 17 16147
= 20087 1
= 69 1
+ 59 0
+ 69 0
= 20091 20014
refl 20090
law 20093
subst 20092 0 19969 19984 20094
= 1 20091
add0 59
law 20097
subst 20096 20090 59 20098 20094
subst 20089 20090 20084 20095 20099
= 20087 70
refl 20083
law 20102
subst 20101 16177 1 16181 20103
subst 20088 59 20084 20100 20104
mp 20085 20086 20105
* 112 18954
= 20107 1
* 17 9
* 112 18952
= 20110 1
+ 68 17
* 112 18
+ 20113 112
= 20114 1
+ 71 17
+ 421 148
+ 20117 112
= 20118 1
+ 70 17
+ 69 20120
+ 148 112
+ 421 20122
+ 421 1
= 20123 20124
mulS 17 1
law 20126
subst 18654 220 20120 20127 18656
refl 20121
law 20129
subst 20125 20120 220 20128 20130
+ 20117 1
+ 421 20048
= 20132 20133
+ 2081 5
+ 20135 1
+ 2081 8
= 20136 20137
all 20138
spec 23 69 2627
spec 20139 70 20140
spec 20134 17 20141
subst 20119 20121 20079 20131 20142
= 20114 8247
refl 20112
law 20145
subst 20144 68 71 2627 20146
subst 20115 20116 20079 20143 20147
mulS 17 8
law 20149
subst 20111 20112 20079 20148 20150
= 20107 326
refl 20078
law 20153
subst 20152 18938 9 18957 20154
subst 20108 20109 20079 20151 20155
intro 20156
gen 20157
mp 20082 20106 20158
gen 20159
gen 20160
mp 75 20077 20161
intro 20162
= 221 17698
imp 65 20164
all 20165
= 19963 48
ind 65
= 19969 1
* 0 5
= 1 20170
spec 49 1 2627
refl 48
law 20173
subst 20171 48 0 20172 20174
subst 20169 0 48 20175 19974
mp 20167 20168 20176
= 18733 1
= 20001 1
+ 64 5
* 6 17
= 1 20181
spec 62 1 2627
spec 61 5 20183
refl 17698
law 20185
subst 20182 17698 20180 20184 20186
= 20001 42
refl 19999
law 20189
subst 20188 59 64 2627 20190
subst 20179 20180 17698 20187 20191
subst 20178 19999 17698 20192 20006
intro 20193
gen 20194
mp 20166 20177 20195
gen 20196
mp 67 20163 20197
intro 20198
* 6 193
+ 221 193
= 20200 20201
imp 61 20202
all 20203
+ 19963 0
= 17821 20205
ind 61
= 17825 1
+ 19969 0
= 1 20209
add0 19963
law 20211
refl 20205
law 20213
subst 20210 20205 19963 20212 20214
subst 3624 19963 20205 20215 19977
subst 20208 0 20205 20216 17829
mp 20206 20207 20217
* 168 6
= 20219 1
+ 16400 168
= 20221 1
+ 60 6
+ 69 5
+ 20224 168
= 20225 1
+ 60 5
s 20227
+ 20224 17
s 20229
= 20230 1
+ 19999 1
s 20232
+ 20001 5
s 20234
= 20235 1
+ 19999 193
+ 20001 6
= 20238 19182
refl 20237
law 20240
subst 20239 19999 221 20009 20241
= 1 20238
addS 19999 1
law 20244
subst 20243 20237 20233 20245 20241
subst 20236 20237 20201 20242 20246
= 20230 193
+ 20224 1
+ 20014 5
= 20249 20250
+ 517 1
+ 20124 5
= 20252 20253
all 20254
spec 29 59 2627
spec 20255 1 20256
spec 20251 5 20257
refl 20228
law 20259
subst 20248 20227 20232 20258 20260
subst 20231 20233 20201 20247 20261
addS 60 5
law 20263
subst 20226 20228 20201 20262 20264
= 20221 19186
subst 20266 58 60 2627 17949
subst 20222 20223 20201 20265 20267
mulS 6 1
law 20269
subst 20220 17947 20201 20268 20270
intro 20271
gen 20272
mp 20204 20218 20273
gen 20274
mp 63 20199 20275
intro 20276
* 51 193
= 20278 193
imp 56 20279
all 20280
* 51 0
= 20282 0
ind 56
mul0 51
law 20285
mp 20283 20284 20286
* 51 6
= 20288 1
+ 55 51
+ 233 51
= 20291 1
+ 55 0
s 20293
+ 233 0
s 20295
= 20296 1
s 55
= 234 193
refl 20298
law 20300
subst 20299 55 1 2627 20301
= 20296 193
add0 55
law 20304
refl 20294
law 20306
subst 20303 20293 55 20305 20307
subst 20297 20298 193 20302 20308
addS 55 0
law 20310
subst 20292 20294 193 20309 20311
mulS 51 1
law 20313
subst 20289 20290 193 20312 20314
intro 20315
gen 20316
mp 20281 20287 20317
mp 57 20277 20318
intro 20319
= 1845 1
+ 19963 1
+ 19969 5
= 20323 1
= 20323 13
refl 20322
law 20326
subst 20325 19963 0 19974 20327
subst 20324 2 1 19944 20328
mulS 1 0
law 20330
subst 20321 20322 1 20329 20331
gen 20332
mp 54 20320 20333
intro 20334
* 0 193
= 20336 0
imp 49 20337
all 20338
* 0 0
= 20340 0
ind 49
mul0 0
law 20343
mp 20341 20342 20344
* 0 6
= 20346 1
+ 48 0
+ 20170 0
= 20349 1
add0 48
law 20351
subst 20350 48 0 2627 20352
mulS 0 1
law 20354
subst 20347 20348 0 20353 20355
intro 20356
gen 20357
mp 20339 20345 20358
mp 50 20335 20359
intro 20360
= 113 25
imp 20362 8924
= 128 8
imp 20364 18666
all 20365
spec 40 17 2627
spec 20366 5 20367
spec 20363 1 20368
= 135 1
= 19239 1
spec 14 5 16173
subst 20371 13 8 20372 2627
subst 20370 42 8 20373 19275
mp 36 20369 20374
intro 20375
gen 20376
gen 20377
gen 20378
mp 47 20361 20379
intro 20380
+ 17 193
= 20382 18938
imp 20383 37
imp 38 20384
all 20385
= 16147 16177
imp 20387 104
ind 38
subst 19924 16177 1 16181 2627
subst 1616 16147 1 20390 19198
intro 20391
mp 20388 20389 20392
= 19234 9
inj 25 8
law 20395
+ 112 6
= 20397 1
subst 20398 18938 9 18957 2627
= 1 20397
addS 17 1
law 20401
refl 20382
law 20403
subst 20400 20382 19234 20402 20404
subst 19237 20382 9 20399 20405
mp 20394 20396 20406
mp 36 2627 20407
intro 20408
intro 20409
gen 20410
mp 20386 20393 20411
gen 20412
gen 20413
mp 41 20381 20414
intro 20415
+ 112 18
= 20417 1
+ 20037 5
= 20419 1
+ 13587 1
+ 17 112
+ 20422 1
= 20423 14298
spec 13536 17 13537
spec 20424 1 20425
= 20419 13
spec 8248 5 8249
refl 19
law 20429
subst 20427 18 13587 20428 20430
subst 20420 20421 31 20426 20431
= 1 20419
+ 20037 1
= 20434 14297
spec 8303 5 8304
spec 20435 1 20436
subst 20433 19 20 20437 20430
subst 20418 19 31 20432 20438
gen 20439
gen 20440
gen 20441
mp 35 20416 20442
intro 20443
+ 17 13
+ 135 17
= 1 20446
spec 8303 1 8304
spec 13535 5 20448
refl 26
law 20450
subst 20447 26 20445 20449 20451
= 20417 113
refl 20
law 20454
subst 20453 8 13 13834 20455
subst 20418 20445 26 20452 20456
subst 20420 20 26 20457 20437
gen 20458
gen 20459
gen 20460
mp 30 20444 20461
intro 20462
+ 18 193
+ 17 18938
= 20464 20465
imp 21 20466
all 20467
+ 8 0
+ 5 16177
= 20469 20470
ind 21
+ 18 0
= 20473 1
= 18 25
= 1 16147
refl 16177
law 20477
subst 20476 16177 1 16181 20478
refl 8
law 20480
subst 20475 1 16177 20479 20481
add0 8
law 20483
subst 20474 8 20470 20482 20484
mp 20471 20472 20485
+ 20037 6
= 20487 1
s 19
s 20419
= 20490 1
s 20
s 20417
= 20493 1
+ 17 9
+ 112 18952
= 20496 113
refl 20495
law 20498
subst 20497 9 18938 18960 20499
= 1 20496
addS 17 8
law 20502
subst 20501 20495 20492 20503 20499
subst 20494 20495 20465 20500 20504
= 20490 193
refl 20489
law 20507
subst 20506 19 20 2627 20508
subst 20491 20492 20465 20505 20509
addS 18 1
law 20511
subst 20488 20489 20465 20510 20512
intro 20513
gen 20514
mp 20468 20486 20515
gen 20516
gen 20517
mp 24 20463 20518
intro 20519
= 18938 16119
imp 14 20521
all 20522
= 16177 2
ind 14
+ 0 5
= 1 20526
refl 2
law 20528
subst 20527 2 1 19944 20529
subst 19922 1 2 20530 16181
mp 20524 20525 20531
s 13
= 1 16122
spec 11 1 2627
spec 10 5 20535
subst 20534 16119 20533 20536 16193
= 18952 193
refl 9
law 20539
subst 20538 8 13 2627 20540
subst 18953 20533 16119 20537 20541
subst 19194 9 16119 20542 18957
intro 20543
gen 20544
mp 20523 20532 20545
gen 20546
mp 16 20520 20547
intro 20548
+ 6 193
s 18938
= 20550 20551
imp 10 20552
all 20553
+ 193 0
= 20555 16178
ind 10
+ 6 0
= 20558 1
subst 19138 1 16177 20479 19157
add0 193
law 20561
subst 20559 193 16178 20560 20562
mp 20556 20557 20563
+ 168 6
= 20565 1
s 7
s 16125
= 20568 1
s 9
s 18952
= 20571 193
refl 20570
law 20573
subst 20572 9 18938 18960 20574
= 20568 193
refl 20567
law 20577
subst 20576 7 9 2627 20578
subst 20569 20570 20551 20575 20579
addS 6 1
law 20581
subst 20566 20567 20551 20580 20582
intro 20583
gen 20584
mp 20554 20564 20585
gen 20586
mp 12 20549 20587
intro 20588
+ 0 193
= 20590 193
imp 3 20591
all 20592
+ 0 0
= 20594 0
ind 3
add0 0
law 20597
mp 20595 20596 20598
+ 0 6
= 20600 1
s 2
s 20526
= 20603 193
refl 20602
law 20605
subst 20604 2 1 2627 20606
addS 0 1
law 20608
subst 20601 20602 193 20607 20609
intro 20610
gen 20611
mp 20593 20599 20612
mp 4 20589 20613"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n0 * n1) = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n2) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n0 * n1) = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n2) = (n0 * n1)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((n0 * n1) = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n2)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n3) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n3)) → False))))))) → (n2 = n3)))))))) :=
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
