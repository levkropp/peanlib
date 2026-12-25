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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n2
= 13 3
imp 14 11
s 4
+ 16 1
* 4 10
s 18
= 17 19
imp 20 6
all 21
imp 22 6
* 1 19
+ 24 4
= 13 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 23 30
imp 31 6
s 13
+ 33 1
v n7
= 34 35
imp 36 6
all 37
imp 38 6
s 10
+ 40 1
v n3
* 33 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
* 1 44
+ 49 10
= 0 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
v n9
* 10 58
s 59
+ 60 1
s 33
* 62 42
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 0 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 39 78
all 79
all 80
s 42
+ 82 1
v n5
s 84
* 85 10
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 1 87
+ 92 42
= 13 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 32 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
* 1 10
= 113 42
imp 114 6
imp 112 115
imp 116 6
imp 117 6
all 118
imp 119 6
= 17 0
imp 121 6
all 122
imp 123 6
imp 14 6
* 0 1
= 126 10
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 124 132
imp 133 6
imp 120 134
imp 135 6
imp 136 6
imp 15 137
imp 138 6
imp 139 6
imp 12 140
imp 141 6
imp 142 6
all 143
imp 144 6
+ 10 1
= 146 13
imp 147 6
all 148
imp 149 6
imp 145 150
all 151
all 152
all 153"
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
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 619 112
imp 941 89
all 942
imp 943 89
s 146
+ 945 1
= 946 148
imp 947 89
all 948
imp 949 89
imp 108 950
imp 298 951
imp 944 952
all 953
all 954
all 955
all 956
= 722 859
imp 958 89
all 959
imp 960 89
+ 864 112
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 89
imp 853 970
imp 971 89
imp 972 89
imp 232 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
= 169 576
imp 982 89
all 983
imp 984 89
* 5 747
s 986
+ 987 1
= 988 258
imp 989 89
all 990
imp 991 89
+ 263 986
= 127 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 251 1000
imp 985 1001
all 1002
all 1003
* 620 5
s 1005
= 722 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 112
= 17 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
imp 1019 89
imp 1004 1020
imp 1021 89
imp 1022 89
imp 232 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
* 1 112
= 5 1032
imp 1033 89
imp 1031 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 981 1039
all 1040
all 1041
all 1042
imp 845 302
all 1044
all 1045
imp 302 1046
all 1047
= 70 5
imp 1049 89
all 1050
imp 1051 89
imp 192 108
imp 1052 1053
all 1054
all 1055
= 619 1006
imp 1057 89
all 1058
imp 1059 89
+ 1011 127
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 1004 1069
imp 1070 89
imp 1071 89
imp 232 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1031 104
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 780
s 1087
+ 1088 1
= 1089 258
imp 1090 89
all 1091
imp 1092 89
+ 263 1087
= 127 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 251 1101
imp 740 1102
all 1103
all 1104
imp 1105 834
imp 1106 89
imp 1107 89
imp 232 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 747 569
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 252 112
s 1125
+ 1126 1
+ 569 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 232 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 845 1159
all 1160
all 1161
all 1162
= 169 747
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 846 5
s 1171
= 619 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 232 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 985 1102
all 1198
all 1199
imp 1200 1020
imp 1201 89
imp 1202 89
imp 232 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 1052
imp 1197 1212
imp 132 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 289 252
imp 1220 89
all 1221
imp 1222 89
imp 1211 108
imp 1197 1224
imp 132 1225
imp 1223 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 217 252
imp 1233 89
all 1234
imp 1235 89
imp 1211 186
imp 1197 1237
imp 944 1238
imp 1236 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 217 5
imp 1246 89
all 1247
imp 1248 89
imp 845 186
all 1250
all 1251
imp 1249 1252
all 1253
+ 252 1
= 1255 51
imp 1256 89
all 1257
imp 1258 89
= 17 0
imp 1259 1260
= 112 0
imp 1262 1260
v n10
* 5 1264
s 1265
+ 1266 1
= 1267 258
imp 1268 89
all 1269
imp 1270 89
+ 263 1265
= 127 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 251 1279
imp 1167 1280
all 1281
all 1282
= 722 1172
imp 1284 89
all 1285
imp 1286 89
+ 1177 112
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 1283 1296
imp 1297 89
imp 1298 89
imp 232 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
* 1 17
= 1308 127
imp 1309 89
imp 1307 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1262 89
* 252 1
= 1317 17
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1236 1323
imp 1324 89
imp 1315 1325
imp 1326 89
imp 1327 89
imp 1263 1328
imp 1329 89
imp 1330 89
imp 1261 1331
imp 1332 89
= 64 112
imp 1211 1334
imp 1333 1335
all 1336
all 1337
all 1338
all 1339
all 1340
= 128 51
imp 1342 89
all 1343
imp 1344 89
= 5 0
imp 1345 1346
imp 1260 1346
imp 1334 89
imp 1211 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
= 217 127
imp 1355 89
all 1356
imp 1357 89
imp 1260 89
* 127 1
= 1360 5
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1358 1366
imp 1367 89
imp 1354 1368
imp 1369 89
imp 1370 89
imp 1348 1371
imp 1372 89
imp 1373 89
imp 1347 1374
imp 1375 89
imp 1376 1347
all 1377
all 1378
all 1379
all 1380
imp 1376 89
all 1382
imp 1383 89
imp 1384 436
all 1385
imp 192 1386
all 1387
all 1388
= 113 51
imp 1390 89
all 1391
imp 1392 89
imp 1393 1346
= 0 0
imp 1395 1346
= 64 0
imp 1397 89
imp 1031 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 217 112
imp 1404 89
all 1405
imp 1406 89
imp 1395 89
= 311 5
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1408 1413
imp 1407 1414
imp 1415 89
imp 1403 1416
imp 1417 89
imp 1418 89
imp 1396 1419
imp 1420 89
imp 1421 89
imp 1394 1422
imp 1423 89
imp 1424 1346
all 1425
all 1426
all 1427
imp 1424 89
all 1429
imp 1430 89
imp 1431 191
all 1432
all 1433
imp 1346 89
hyp
= 25 168
imp 1437 89
all 1438
imp 1439 89
imp 186 108
imp 1440 1441
spec 125 1 1436
spec 124 193 1443
spec 1442 5 1444
spec 102 1 1436
mp 102 1445 1446
imp 1259 1346
imp 1262 1346
imp 985 1280
all 1450
all 1451
imp 1452 1020
imp 1453 89
imp 1454 89
imp 232 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
= 64 127
imp 1464 89
imp 1463 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
= 1317 5
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1316 1475
imp 1236 1476
imp 1477 89
imp 1470 1478
imp 1479 89
imp 1480 89
imp 1449 1481
imp 1482 89
imp 1483 89
imp 1448 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 480
+ 569 1
= 1491 51
imp 1492 89
all 1493
imp 1494 89
imp 1495 1346
v n11
* 5 1497
s 1498
+ 1499 1
= 1500 258
imp 1501 89
all 1502
imp 1503 89
+ 263 1498
= 127 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
imp 251 1512
imp 985 1513
all 1514
all 1515
imp 1516 1020
imp 1517 89
imp 1518 89
imp 232 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 1349
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
= 217 569
imp 1533 89
all 1534
imp 1535 89
* 569 1
= 1537 5
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1359 1542
imp 1536 1543
imp 1544 89
imp 1532 1545
imp 1546 89
imp 1547 89
imp 1348 1548
imp 1549 89
imp 1550 89
imp 1496 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 436
all 1557
imp 192 1558
spec 1388 17 1436
spec 1559 5 1560
mp 1435 1561 1436
spec 1490 1 1562
mp 1384 1563 1436
mp 436 1447 1564
mp 204 1436 1565
intro 1566
= 1 5
spec 110 1 1436
spec 109 5 1569
= 1 17
refl 5
law 1572
subst 1571 5 0 1436 1573
imp 1211 1398
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1408 1365
imp 1358 1580
imp 1581 89
imp 1579 1582
imp 1583 89
imp 1584 89
imp 1396 1585
imp 1586 89
imp 1587 89
imp 1347 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1463 1398
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1408 1475
imp 1236 1599
imp 1600 89
imp 1598 1601
imp 1602 89
imp 1603 89
imp 1396 1604
imp 1605 89
imp 1606 89
imp 1448 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 191
spec 1433 17 1436
spec 1613 1 1614
imp 1346 1260
= 64 17
imp 1617 89
imp 1307 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1435 1475
imp 1236 1624
imp 1625 89
imp 1623 1626
imp 1627 89
imp 1628 89
imp 1616 1629
imp 1630 89
imp 1631 89
imp 1261 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
subst 1637 5 0 1436 1436
mp 1593 1615 1638
subst 104 0 5 1574 1639
mp 1568 1570 1640
mp 204 1436 1641
intro 1642
mp 1435 1567 1643
intro 1644
dne 1645
intro 1646
gen 1647
gen 1648
gen 1649
intro 1650
imp 1345 1260
imp 1395 1260
imp 1170 1296
imp 1654 89
imp 1655 89
imp 232 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 1398
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 1582
imp 1670 89
imp 1671 89
imp 1653 1672
imp 1673 89
imp 1674 89
imp 1652 1675
imp 1676 89
imp 1677 1260
imp 1609 1346
all 1679
spec 1427 17 1436
spec 1680 5 1681
spec 1678 1 1682
mp 1424 1683 1436
mp 1346 1436 1684
intro 1685
gen 1686
mp 1430 1436 1687
intro 1688
dne 1689
intro 1690
gen 1691
gen 1692
mp 1434 1651 1693
intro 1694
refl 0
law 1696
mp 1395 1436 1697
intro 1698
mp 1415 1436 1436
intro 1700
intro 1701
mp 1417 1436 1702
intro 1703
dne 1704
mp 1415 1699 1705
intro 1706
mp 1403 1436 1436
intro 1708
intro 1709
mp 1417 1436 1710
intro 1711
dne 1712
mp 1403 1707 1713
intro 1714
mp 1418 1436 1436
intro 1716
intro 1717
mp 1420 1436 1718
intro 1719
dne 1720
mp 1418 1715 1721
intro 1722
mp 1396 1436 1436
intro 1724
intro 1725
mp 1420 1436 1726
intro 1727
dne 1728
mp 1396 1723 1729
intro 1730
mp 1421 1436 1436
intro 1732
intro 1733
mp 1423 1436 1734
intro 1735
dne 1736
mp 1421 1731 1737
intro 1738
mp 1394 1436 1436
intro 1740
intro 1741
mp 1423 1436 1742
intro 1743
dne 1744
mp 1394 1739 1745
intro 1746
mp 1424 1747 1436
intro 1748
gen 1749
gen 1750
gen 1751
mp 1428 1695 1752
intro 1753
imp 1345 89
imp 1211 89
all 1756
imp 740 1280
all 1758
all 1759
imp 1760 834
imp 1761 89
imp 1762 89
imp 232 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
spec 892 112 1436
spec 1774 5 1775
= 722 127
imp 1777 89
all 1778
imp 1779 89
= 722 5
imp 1781 89
all 1782
imp 1783 89
= 619 17
imp 1785 89
all 1786
imp 1787 89
= 619 5
imp 1789 89
all 1790
imp 1791 89
imp 108 1792
imp 1788 1793
+ 620 1
= 1795 17
imp 1796 89
all 1797
imp 1798 89
= 1795 5
imp 1800 89
all 1801
imp 1802 89
imp 108 1803
imp 1799 1804
all 1805
spec 125 168 1436
spec 1806 1 1807
spec 1794 112 1808
imp 1307 1792
imp 740 1513
all 1811
all 1812
imp 1813 834
imp 1814 89
imp 1815 89
imp 232 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 186
all 1825
spec 1253 127 1436
imp 1259 89
= 1491 5
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
= 7 569
imp 1834 89
all 1835
imp 1836 89
imp 1833 1837
spec 616 127 1436
spec 1838 51 1839
mp 1828 1840 1436
mp 1236 1827 1841
spec 1826 17 1842
spec 1810 1 1843
mp 1211 1844 1436
mp 1784 1809 1845
spec 1055 1 1436
spec 1054 112 1847
spec 552 5 1436
imp 1495 1262
= 127 0
imp 1851 1262
= 169 780
imp 1853 89
all 1854
imp 1855 89
imp 1856 1513
all 1857
all 1858
s 576
* 1860 5
s 1861
= 722 1862
imp 1863 89
all 1864
imp 1865 89
* 1 1862
+ 1867 112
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
imp 232 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
= 1032 252
imp 1888 89
imp 1887 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1851 89
= 1537 112
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1895 1900
imp 1536 1901
imp 1902 89
imp 1894 1903
imp 1904 89
imp 1905 89
imp 1852 1906
imp 1907 89
imp 1908 89
imp 1850 1909
imp 1910 89
imp 1307 1309
imp 1911 1912
+ 576 1
= 1914 51
imp 1915 89
all 1916
imp 1917 89
imp 1918 1851
= 252 0
imp 1920 1851
= 169 1264
imp 1922 89
all 1923
imp 1924 89
v n12
* 5 1926
s 1927
+ 1928 1
= 1929 258
imp 1930 89
all 1931
imp 1932 89
+ 263 1927
= 127 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 251 1941
imp 1925 1942
all 1943
all 1944
s 747
* 1946 5
s 1947
= 722 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 112
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
imp 1961 89
imp 1945 1962
imp 1963 89
imp 1964 89
imp 232 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
= 1308 569
imp 1974 89
imp 1973 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
= 217 576
imp 1981 89
all 1982
imp 1983 89
imp 1920 89
* 576 1
= 1986 17
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1984 1992
imp 1993 89
imp 1980 1994
imp 1995 89
imp 1996 89
imp 1921 1997
imp 1998 89
imp 1999 89
imp 1919 2000
imp 2001 89
= 64 252
imp 1887 2003
imp 2002 2004
all 2005
+ 747 1
= 2007 51
imp 2008 89
all 2009
imp 2010 89
imp 2011 1260
= 569 0
imp 2013 1260
v n13
* 5 2015
s 2016
+ 2017 1
= 2018 258
imp 2019 89
all 2020
imp 2021 89
+ 263 2016
= 127 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 251 2030
imp 1167 2031
all 2032
all 2033
imp 2034 1296
imp 2035 89
imp 2036 89
imp 232 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
= 1308 576
imp 2046 89
imp 2045 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
= 217 747
imp 2053 89
all 2054
imp 2055 89
imp 2013 89
* 747 1
= 2058 17
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2056 2064
imp 2065 89
imp 2052 2066
imp 2067 89
imp 2068 89
imp 2014 2069
imp 2070 89
imp 2071 89
imp 2012 2072
imp 2073 89
imp 985 1942
all 2075
all 2076
imp 2077 1020
imp 2078 89
imp 2079 89
imp 232 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
= 64 569
imp 2088 2089
imp 2074 2090
all 2091
all 2092
+ 780 1
= 2094 51
imp 2095 89
all 2096
imp 2097 89
imp 2098 1260
v n14
* 5 2100
s 2101
+ 2102 1
= 2103 258
imp 2104 89
all 2105
imp 2106 89
+ 263 2101
= 127 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2107 2113
imp 2114 89
imp 251 2115
imp 1167 2116
all 2117
all 2118
imp 2119 1296
imp 2120 89
imp 2121 89
imp 232 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 1310
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
= 217 780
imp 2136 89
all 2137
imp 2138 89
* 780 1
= 2140 17
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 1316 2145
imp 2139 2146
imp 2147 89
imp 2135 2148
imp 2149 89
imp 2150 89
imp 1263 2151
imp 2152 89
imp 2153 89
imp 2099 2154
imp 2155 89
imp 985 2031
all 2157
all 2158
imp 2159 1020
imp 2160 89
imp 2161 89
imp 232 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 1334
imp 2156 2171
all 2172
all 2173
all 2174
spec 1340 127 1436
spec 2175 112 2176
spec 2093 17 2177
spec 2006 5 2178
spec 1913 1 2179
mp 1333 2180 1436
mp 1211 2181 1436
mp 1334 1849 2182
intro 2183
mp 554 1848 2184
mp 1316 2185 1436
mp 421 1846 2186
mp 1780 1436 2187
intro 2188
gen 2189
mp 1757 1776 2190
intro 2191
dne 2192
mp 797 1436 2193
intro 2194
= 7 127
imp 2196 89
all 2197
imp 2198 89
imp 1307 1465
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 1478
imp 2205 89
imp 2206 89
imp 1263 2207
imp 2208 89
imp 2209 89
imp 1261 2210
imp 2211 89
imp 2212 1261
imp 1851 1346
imp 2003 89
imp 1527 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 1895 1542
imp 1536 2221
imp 2222 89
imp 2220 2223
imp 2224 89
imp 2225 89
imp 2214 2226
imp 2227 89
imp 2228 89
imp 1496 2229
imp 2230 89
imp 2231 1496
all 2232
imp 1918 1346
imp 2088 1349
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
= 1986 5
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 1359 2244
imp 1984 2245
imp 2246 89
imp 2239 2247
imp 2248 89
imp 2249 89
imp 1348 2250
imp 2251 89
imp 2252 89
imp 2234 2253
imp 2254 89
imp 2255 2234
all 2256
all 2257
spec 1380 112 1436
spec 2258 17 2259
spec 2233 5 2260
spec 2213 1 2261
mp 1376 2262 1436
mp 1345 2263 1436
subst 1571 5 0 2264 1573
= 0 17
imp 2266 89
= 2 112
imp 2268 89
all 2269
imp 2270 89
= 0 1
imp 2272 89
imp 2273 302
imp 97 2274
spec 210 0 1436
spec 2275 17 2276
spec 97 17 1436
mp 2271 2277 2278
subst 191 0 17 1436 1697
mp 1260 1436 2280
intro 2281
mp 2267 2279 2282
subst 2199 0 5 2265 2283
mp 797 1436 2284
intro 2285
mp 1755 2195 2286
intro 2287
dne 2288
mp 797 1436 2289
intro 2290
gen 2291
mp 1383 1436 2292
intro 2293
dne 2294
intro 2295
gen 2296
intro 2297
gen 2298
gen 2299
mp 1389 1754 2300
intro 2301
mp 1345 1436 1436
intro 2303
mp 1367 1436 1436
intro 2305
intro 2306
mp 1369 1436 2307
intro 2308
dne 2309
mp 1367 2304 2310
intro 2311
mp 1354 1436 1436
intro 2313
intro 2314
mp 1369 1436 2315
intro 2316
dne 2317
mp 1354 2312 2318
intro 2319
mp 1370 1436 1436
intro 2321
intro 2322
mp 1372 1436 2323
intro 2324
dne 2325
mp 1370 2320 2326
intro 2327
mp 1348 1436 1436
intro 2329
intro 2330
mp 1372 1436 2331
intro 2332
dne 2333
mp 1348 2328 2334
intro 2335
mp 1373 1436 1436
intro 2337
intro 2338
mp 1375 1436 2339
intro 2340
dne 2341
mp 1373 2336 2342
intro 2343
mp 1347 1436 1436
intro 2345
intro 2346
mp 1375 1436 2347
intro 2348
dne 2349
mp 1347 2344 2350
intro 2351
mp 1376 2352 1436
intro 2353
intro 2354
gen 2355
gen 2356
gen 2357
gen 2358
mp 1381 2302 2359
intro 2360
* 5 17
= 2362 127
imp 1283 1186
imp 2364 89
imp 2365 89
imp 232 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
= 619 1862
imp 2375 89
all 2376
imp 2377 89
+ 1867 127
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 2386 89
imp 1859 2387
imp 2388 89
imp 2389 89
imp 232 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 1887 104
imp 2398 2399
= 619 1948
imp 2401 89
all 2402
imp 2403 89
+ 1953 127
= 17 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2404 2410
imp 2411 89
imp 2412 89
imp 1945 2413
imp 2414 89
imp 2415 89
imp 232 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 1973 104
imp 2424 2425
all 2426
imp 2159 1069
imp 2428 89
imp 2429 89
imp 232 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2170 104
imp 2438 2439
all 2440
all 2441
spec 1085 252 1436
spec 2442 112 2443
spec 2427 1 2444
spec 2400 5 2445
mp 1307 2446 1436
mp 2374 2447 1436
subst 1888 1 5 2448 1436
intro 2449
mp 1309 1436 1436
intro 2451
intro 2452
mp 1311 1436 2453
intro 2454
dne 2455
mp 1309 2450 2456
intro 2457
mp 1307 1436 1436
intro 2459
intro 2460
mp 1311 1436 2461
intro 2462
dne 2463
mp 1307 2458 2464
intro 2465
mp 1312 2466 1436
mp 2363 1436 2467
intro 2468
gen 2469
mp 1314 1436 2470
intro 2471
dne 2472
intro 2473
mp 1324 1436 1436
intro 2475
intro 2476
mp 1326 1436 2477
intro 2478
dne 2479
mp 1324 2474 2480
intro 2481
mp 1315 1436 1436
intro 2483
intro 2484
mp 1326 1436 2485
intro 2486
dne 2487
mp 1315 2482 2488
intro 2489
mp 1327 1436 1436
intro 2491
intro 2492
mp 1329 1436 2493
intro 2494
dne 2495
mp 1327 2490 2496
intro 2497
mp 1263 1436 1436
intro 2499
intro 2500
mp 1329 1436 2501
intro 2502
dne 2503
mp 1263 2498 2504
intro 2505
mp 1330 1436 1436
intro 2507
intro 2508
mp 1332 1436 2509
intro 2510
dne 2511
mp 1330 2506 2512
intro 2513
mp 1261 1436 1436
intro 2515
intro 2516
mp 1332 1436 2517
intro 2518
dne 2519
mp 1261 2514 2520
intro 2521
mp 1333 2522 1436
intro 2523
intro 2524
gen 2525
gen 2526
gen 2527
gen 2528
gen 2529
mp 1341 2361 2530
intro 2531
+ 256 1
= 2533 5
imp 2534 89
all 2535
imp 2536 89
imp 981 2537
all 2538
imp 1251 2539
all 2540
imp 936 302
all 2542
ind 1251
imp 236 830
all 2545
all 2546
imp 2547 925
imp 2548 89
imp 2549 89
imp 232 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 937
spec 939 5 1436
spec 2559 1 2560
mp 936 2561 1436
refl 1
law 2563
subst 1568 1 51 2562 2564
spec 92 51 1436
subst 302 51 1 2565 2566
intro 2567
gen 2568
mp 2543 2544 2569
imp 1031 89
all 2571
imp 1116 89
all 2573
imp 2574 89
spec 892 17 1436
spec 2575 5 2576
s 356
+ 2578 1
= 2579 17
imp 2580 89
all 2581
imp 2582 89
= 2579 6
imp 2584 89
all 2585
imp 2586 89
+ 857 1
= 2588 168
imp 2589 89
all 2590
imp 2591 89
= 2588 5
imp 2593 89
all 2594
imp 2595 89
imp 186 2596
imp 2592 2597
s 620
+ 2599 1
= 2600 17
imp 2601 89
all 2602
imp 2603 89
= 2600 5
imp 2605 89
all 2606
imp 2607 89
imp 108 2608
imp 2604 2609
all 2610
spec 125 256 1436
spec 2611 193 2612
spec 2598 5 2613
= 2588 6
imp 2615 89
all 2616
imp 2617 89
imp 1792 2618
spec 175 168 1436
spec 2619 1 2620
imp 1664 1792
spec 2622 1 1436
mp 1031 2623 1436
mp 1784 2621 2624
mp 2587 2614 2625
= 169 1860
imp 2627 89
all 2628
imp 2629 89
imp 2630 1001
all 2631
all 2632
* 2599 5
s 2634
= 619 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 127
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
imp 2648 89
imp 2633 2649
imp 2650 89
imp 2651 89
imp 232 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
= 722 356
imp 2661 89
all 2662
imp 2663 89
= 619 618
imp 2665 89
all 2666
imp 2667 89
= 169 1946
imp 2669 89
all 2670
imp 2671 89
imp 2672 1102
all 2673
all 2674
s 846
* 2676 5
s 2677
= 722 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 112
= 17 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
imp 2691 89
imp 2675 2692
imp 2693 89
imp 2694 89
imp 232 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 186
imp 1197 2704
imp 2668 2705
imp 1236 2706
= 1795 620
imp 2708 89
all 2709
imp 2710 89
imp 1856 1280
all 2712
all 2713
imp 2714 2387
imp 2715 89
imp 2716 89
imp 232 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
s 780
= 169 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 1280
all 2731
all 2732
s 1860
* 2734 5
s 2735
= 722 2736
imp 2737 89
all 2738
imp 2739 89
* 1 2736
+ 2741 112
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
imp 2749 89
imp 2733 2750
imp 2751 89
imp 2752 89
imp 232 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 186
imp 2725 2762
imp 2711 2763
imp 1536 2764
all 2765
+ 846 1
= 2767 112
imp 2768 89
all 2769
imp 2770 89
imp 1925 1513
all 2772
all 2773
imp 2774 2413
imp 2775 89
imp 2776 89
imp 232 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 1527 186
imp 2785 2786
imp 2771 2787
imp 1984 2788
all 2789
all 2790
imp 1167 1942
all 2792
all 2793
imp 2794 1186
imp 2795 89
imp 2796 89
imp 232 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2088 186
imp 2805 2806
imp 944 2807
imp 2056 2808
all 2809
all 2810
all 2811
spec 1244 112 1436
spec 2812 17 2813
spec 2791 168 2814
spec 2766 1 2815
spec 2707 5 2816
mp 1358 2817 1436
spec 92 168 1436
mp 2664 2818 2819
mp 1031 2820 1436
mp 2660 2821 1436
mp 436 2626 2822
mp 2583 1436 2823
intro 2824
gen 2825
mp 2572 2577 2826
intro 2827
dne 2828
intro 2829
gen 2830
intro 2831
gen 2832
mp 2541 2570 2833
intro 2834
gen 2835
mp 1254 2532 2836
intro 2837
* 17 252
+ 2839 1
= 2840 5
imp 2841 89
all 2842
imp 2843 89
= 169 2839
imp 2845 89
all 2846
imp 2847 89
* 112 569
= 722 2849
imp 2850 89
all 2851
imp 2852 89
+ 2849 1
= 2854 5
imp 2855 89
all 2856
imp 2857 89
imp 2858 1784
imp 2853 2859
all 1794
* 5 127
spec 125 6 1436
spec 2861 2862 2863
spec 2860 1 2864
* 51 17
s 2866
+ 2867 1
= 2868 2839
imp 2869 89
all 2870
imp 2871 89
= 169 2867
imp 2873 89
all 2874
imp 2875 89
* 51 112
s 2877
= 722 2878
imp 2879 89
all 2880
imp 2881 89
+ 2878 1
= 2883 5
imp 2884 89
all 2885
imp 2886 89
imp 2887 1784
imp 2882 2888
spec 2861 219 2863
spec 2889 2862 2890
= 6 219
= 168 1
imp 2893 1784
spec 110 6 1436
spec 2894 219 2895
+ 51 5
= 1 2867
= 2867 1
+ 5 51
= 25 42
spec 15 5 1436
spec 2901 51 2902
+ 17 51
= 1 2904
= 2904 1
+ 5 0
s 2907
+ 17 0
s 2909
= 2910 193
add0 5
law 2912
refl 2908
law 2914
subst 2911 2907 5 2913 2915
addS 5 0
law 2917
subst 2906 2908 6 2916 2918
refl 2900
law 2920
subst 2905 2900 6 2919 2921
= 2867 193
spec 56 5 1436
refl 219
law 2925
subst 2923 218 5 2924 2926
subst 2899 6 2900 2922 2927
subst 2899 2900 2897 2903 2928
subst 2898 219 2897 2929 2926
subst 2893 2900 2897 2903 2922
subst 2893 2897 219 2930 2931
mp 2892 2896 2932
mp 2876 2891 2933
* 252 17
+ 2935 1
= 2936 2839
imp 2937 89
all 2938
imp 2939 89
= 2868 2935
imp 2941 89
all 2942
imp 2943 89
* 569 112
= 2883 2945
imp 2946 89
all 2947
imp 2948 89
+ 2945 1
= 2950 5
imp 2951 89
all 2952
imp 2953 89
imp 2954 2887
imp 2949 2955
* 51 127
s 2957
+ 2958 1
= 2959 17
imp 2960 89
all 2961
imp 2962 89
= 2959 5
imp 2964 89
all 2965
imp 2966 89
imp 108 2967
imp 2963 2968
all 2969
* 127 5
spec 125 219 1436
spec 2970 2971 2972
spec 2956 2862 2973
= 25 17
imp 2975 89
all 2976
imp 2977 89
* 569 5
= 2883 2979
imp 2980 89
all 2981
imp 2982 89
imp 121 2983
imp 550 2984
imp 1536 2985
* 576 5
= 2868 2987
imp 2988 89
all 2989
imp 2990 89
imp 108 2991
imp 298 2992
imp 1984 2993
all 2994
= 2868 148
imp 2996 89
all 2997
imp 2998 89
imp 108 2999
imp 298 3000
imp 1407 3001
all 3002
all 3003
spec 956 51 1436
spec 3004 127 3005
spec 2995 5 3006
spec 2986 5 3007
mp 1236 3008 1436
imp 2714 1876
imp 3010 89
imp 3011 89
imp 232 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 302
imp 1824 302
all 3022
spec 1047 127 1436
= 289 216
imp 3025 89
all 3026
imp 3027 89
imp 1249 302
imp 3028 3029
imp 108 302
imp 298 3031
all 3032
spec 125 51 1436
spec 3033 216 3034
spec 3030 127 3035
spec 102 51 1436
mp 3028 3036 3037
mp 1236 3038 1436
mp 1223 3024 3039
spec 3023 112 3040
spec 3021 5 3041
mp 1197 3042 1436
mp 298 3009 3043
spec 92 5 1436
mp 2978 3044 3045
mp 2944 2974 3046
= 2971 2862
= 2935 1
imp 3049 2954
spec 110 2971 1436
spec 3050 2862 3051
* 1 252
= 1317 3053
spec 66 127 1436
spec 3054 5 3055
mp 3048 3052 3056
mp 2940 3047 3057
mp 2872 2934 3058
mp 2848 2865 3059
* 127 576
s 3061
+ 3062 1
= 3063 2678
imp 3064 89
all 3065
imp 3066 89
+ 2683 3061
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
imp 3075 89
imp 2675 3076
imp 3077 89
imp 3078 89
imp 232 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
= 289 569
imp 3088 89
all 3089
imp 3090 89
= 1795 127
imp 3092 89
all 3093
imp 3094 89
* 252 747
s 3096
+ 3097 1
= 3098 2736
imp 3099 89
all 3100
imp 3101 89
+ 2741 3096
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 89
imp 2733 3111
imp 3112 89
imp 3113 89
imp 232 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 1307 2858
imp 3122 3123
imp 3095 3124
imp 3091 3125
= 289 576
imp 3127 89
all 3128
imp 3129 89
= 2767 252
imp 3131 89
all 3132
imp 3133 89
s 1264
= 169 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 1513
all 3140
all 3141
s 1946
* 3143 5
s 3144
= 619 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 127
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 3158 89
imp 3142 3159
imp 3160 89
imp 3161 89
imp 232 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 1887 108
imp 3170 3171
imp 3134 3172
imp 3130 3173
all 3174
= 289 747
imp 3176 89
all 3177
imp 3178 89
+ 1860 1
= 3180 112
imp 3181 89
all 3182
imp 3183 89
s 1497
= 169 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 1942
all 3190
all 3191
s 2726
* 3193 5
s 3194
= 619 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 127
= 17 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
imp 3208 89
imp 3192 3209
imp 3210 89
imp 3211 89
imp 232 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 2088 108
imp 3220 3221
imp 3184 3222
imp 3179 3223
all 3224
all 3225
= 289 780
imp 3227 89
all 3228
imp 3229 89
imp 2034 1186
imp 3231 89
imp 3232 89
imp 232 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 2170 108
imp 3241 3242
imp 132 3243
imp 3230 3244
all 3245
all 3246
all 3247
spec 1231 127 1436
spec 3248 356 3249
spec 3226 17 3250
spec 3175 2862 3251
spec 3126 1 3252
mp 1223 3253 3039
mp 944 3254 1436
* 112 747
s 3256
+ 3257 1
= 3258 2736
imp 3259 89
all 3260
imp 3261 89
+ 2741 3256
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 3270 89
imp 2733 3271
imp 3272 89
imp 3273 89
imp 232 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3020 3282
imp 850 1513
all 3284
all 3285
* 112 780
s 3287
+ 3288 1
= 3289 859
imp 3290 89
all 3291
imp 3292 89
+ 864 3287
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 3286 3302
imp 3303 89
imp 3304 89
imp 232 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 1824 3313
all 3314
spec 887 127 1436
spec 3315 112 3316
spec 3283 5 3317
mp 1197 3318 1436
mp 3087 3255 3319
mp 1211 3320 1436
mp 2844 3060 3321
intro 3322
intro 3323
intro 3324
intro 3325
gen 3326
gen 3327
gen 3328
gen 3329
gen 3330
mp 1245 2838 3331
intro 3332
imp 192 121
imp 1412 3334
spec 1055 5 1436
spec 3335 1 3336
= 1255 127
imp 3338 89
all 3339
imp 3340 89
= 1795 1862
imp 3342 89
all 3343
imp 3344 89
+ 1867 252
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 3353 89
imp 2714 3354
imp 3355 89
imp 3356 89
imp 232 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 1307 1412
imp 3365 3366
imp 3341 3367
= 1491 252
imp 3369 89
all 3370
imp 3371 89
imp 1887 1052
imp 2785 3373
imp 3372 3374
all 3375
= 1914 112
imp 3377 89
all 3378
imp 3379 89
= 169 1497
imp 3381 89
all 3382
imp 3383 89
imp 3384 1942
all 3385
all 3386
* 2726 5
s 3388
= 619 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 127
= 17 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
imp 3402 89
imp 3387 3403
imp 3404 89
imp 3405 89
imp 232 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 2088 1052
imp 3414 3415
imp 3380 3416
all 3417
all 3418
imp 2170 1052
imp 3241 3420
imp 132 3421
all 3422
all 3423
all 3424
spec 1218 127 1436
spec 3425 112 3426
spec 3419 17 3427
spec 3376 5 3428
spec 3368 1 3429
mp 132 3430 1436
mp 1197 3431 1436
mp 1211 3432 1436
mp 1052 3337 3433
imp 302 2273
spec 189 0 1436
spec 3435 1 3436
imp 1307 302
mp 1223 3024 1436
spec 3023 17 3439
spec 3438 1 3440
mp 1211 3441 1436
mp 302 3437 3442
subst 1568 1 0 1436 2564
mp 2272 3443 3444
intro 3445
mp 192 3434 3446
intro 3447
intro 3448
intro 3449
intro 3450
gen 3451
gen 3452
gen 3453
gen 3454
gen 3455
mp 1232 3333 3456
intro 3457
imp 1824 89
all 3459
imp 740 1942
all 3461
all 3462
imp 3463 834
imp 3464 89
imp 3465 89
imp 232 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
spec 892 252 1436
spec 3477 1 3478
= 1360 112
imp 3480 89
all 3481
imp 3482 89
imp 1859 3354
imp 3484 89
imp 3485 89
imp 232 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
s 2945
+ 3495 1
= 3496 1862
imp 3497 89
all 3498
imp 3499 89
+ 1867 2945
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 3508 89
imp 1859 3509
imp 3510 89
imp 3511 89
imp 232 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
* 576 127
s 3521
+ 3522 1
= 3523 1948
imp 3524 89
all 3525
imp 3526 89
+ 1953 3521
= 17 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
imp 3535 89
imp 1945 3536
imp 3537 89
imp 3538 89
imp 232 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
= 2971 1
imp 1973 3548
imp 3547 3549
imp 3384 2031
all 3551
all 3552
imp 3553 3403
imp 3554 89
imp 3555 89
imp 232 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
= 722 3389
imp 3565 89
all 3566
imp 3567 89
+ 3394 112
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3568 3574
imp 3575 89
imp 3576 89
imp 3553 3577
imp 3578 89
imp 3579 89
imp 232 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 104
imp 3564 3589
all 3590
imp 985 2116
all 3592
all 3593
imp 3594 1069
imp 3595 89
imp 3596 89
imp 232 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3594 1020
imp 3606 89
imp 3607 89
imp 232 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 104
imp 3605 3617
all 3618
all 3619
spec 1085 569 1436
spec 3620 127 3621
spec 3591 311 3622
spec 3550 17 3623
imp 568 1942
all 3625
all 3626
* 356 5
s 3628
= 3523 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 3521
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
imp 3642 89
imp 3627 3643
imp 3644 89
imp 3645 89
imp 232 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
+ 1497 576
= 169 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 1942
all 3660
all 3661
* 576 112
s 3663
+ 3664 1
+ 780 252
s 3666
* 3667 5
s 3668
= 3665 3669
imp 3670 89
all 3671
imp 3672 89
* 1 3669
+ 3674 3663
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3673 3680
imp 3681 89
imp 3682 89
imp 3662 3683
imp 3684 89
imp 3685 89
imp 232 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 2088 3694
imp 740 2031
all 3696
all 3697
imp 3698 834
imp 3699 89
imp 3700 89
imp 232 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
+ 1926 569
= 169 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 2031
all 3715
all 3716
* 747 112
s 3718
+ 3719 1
+ 1264 127
s 3721
* 3722 5
s 3723
= 3720 3724
imp 3725 89
all 3726
imp 3727 89
* 1 3724
+ 3729 3718
= 17 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3728 3735
imp 3736 89
imp 3737 89
imp 3717 3738
imp 3739 89
imp 3740 89
imp 232 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3709 3749
all 3750
= 2767 1948
imp 3752 89
all 3753
imp 3754 89
+ 1953 569
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
imp 3763 89
imp 2774 3764
imp 3765 89
imp 3766 89
imp 232 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3387 3577
imp 3776 89
imp 3777 89
imp 232 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 740 2116
all 3787
all 3788
imp 3789 834
imp 3790 89
imp 3791 89
imp 232 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
+ 2015 569
= 169 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 2116
all 3806
all 3807
+ 1497 127
s 3809
* 3810 5
s 3811
= 1127 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 1125
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 89
imp 3808 3826
imp 3827 89
imp 3828 89
imp 232 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3800 3837
all 3838
all 3839
imp 3786 3840
v n15
* 5 3842
s 3843
+ 3844 1
= 3845 258
imp 3846 89
all 3847
imp 3848 89
+ 263 3843
= 127 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
imp 251 3857
imp 740 3858
all 3859
all 3860
imp 3861 834
imp 3862 89
imp 3863 89
imp 232 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 1121 3858
all 3873
all 3874
imp 3875 1145
imp 3876 89
imp 3877 89
imp 232 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3872 3886
all 3887
all 3888
imp 3709 3889
all 3890
spec 1162 569 1436
spec 3891 252 3892
spec 3841 112 3893
mp 3775 3894 1436
spec 3751 5 3895
spec 3695 1 3896
mp 1824 3897 1436
subst 3654 532 127 1436 3898
mp 3520 3624 3899
mp 3494 3900 1436
= 311 311
= 1360 2971
imp 3903 89
spec 3904 1 1436
refl 311
law 3906
mp 3902 3905 3907
intro 3908
subst 1474 311 17 3901 3909
mp 3483 1436 3910
intro 3911
gen 3912
mp 3460 3479 3913
intro 3914
dne 3915
mp 315 1436 3916
intro 3917
gen 3918
mp 131 1436 3919
intro 3920
dne 3921
intro 3922
intro 3923
intro 3924
gen 3925
gen 3926
gen 3927
gen 3928
gen 3929
mp 1219 3458 3930
intro 3931
imp 850 1102
all 3933
all 3934
imp 3935 970
imp 3936 89
imp 3937 89
imp 232 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
+ 747 846
= 169 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 1102
all 3952
all 3953
+ 569 618
s 3955
* 3956 5
s 3957
= 1127 3958
imp 3959 89
all 3960
imp 3961 89
* 1 3958
+ 3963 1125
= 17 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3962 3969
imp 3970 89
imp 3971 89
imp 3954 3972
imp 3973 89
imp 3974 89
imp 232 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3946 3983
all 3984
imp 1158 3985
all 3986
imp 236 1001
all 3988
all 3989
imp 3990 925
imp 3991 89
imp 3992 89
imp 232 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
+ 576 0
= 169 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 1001
all 4007
all 4008
* 127 112
s 4010
+ 4011 1
+ 252 0
s 4013
* 4014 5
s 4015
= 4012 4016
imp 4017 89
all 4018
imp 4019 89
* 1 4016
+ 4021 4010
= 17 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
imp 4029 89
imp 4009 4030
imp 4031 89
imp 4032 89
imp 232 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4001 4041
all 4042
ind 1158
+ 747 0
= 169 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 1102
all 4050
all 4051
+ 569 0
s 4053
* 4054 5
s 4055
= 722 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 112
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
imp 4069 89
imp 4052 4070
imp 4071 89
imp 4072 89
imp 232 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
= 1 69
= 70 17
imp 236 1102
all 4084
all 4085
imp 4086 925
imp 4087 89
imp 4088 89
imp 232 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 937
spec 939 112 1436
spec 4098 1 4099
mp 4001 4100 1436
subst 1568 1 51 4101 2564
spec 53 5 1436
subst 4083 51 1 4102 4103
refl 59
law 4105
subst 4082 59 5 4104 4106
imp 568 1102
all 4108
all 4109
= 1795 3629
imp 4111 89
all 4112
imp 4113 89
+ 3634 252
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4122 89
imp 4110 4123
imp 4124 89
imp 4125 89
imp 232 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
+ 112 0
= 1 4135
add0 17
law 4137
refl 2909
law 4139
subst 4136 2909 17 4138 4140
subst 4134 17 2909 4141 1436
subst 4081 5 59 4107 4142
intro 4143
gen 4144
mp 4043 4044 4145
= 5 3053
imp 4147 89
imp 1463 4148
imp 4149 89
imp 4150 89
all 4151
imp 2630 1280
all 4153
all 4154
= 722 2635
imp 4156 89
all 4157
imp 4158 89
+ 2640 112
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4167 89
imp 4155 4168
imp 4169 89
imp 4170 89
imp 232 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 1167 1513
all 4180
all 4181
imp 4182 1296
imp 4183 89
imp 4184 89
imp 232 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
* 1 569
= 5 4194
imp 4195 89
imp 4193 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4179 4201
imp 3286 970
imp 4203 89
imp 4204 89
imp 232 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
* 1 576
= 5 4214
imp 4215 89
imp 2088 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4213 4221
all 4222
spec 1042 127 1436
spec 4223 5 4224
spec 4202 1 4225
mp 3946 4226 1436
+ 780 1860
= 169 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 1280
all 4233
all 4234
* 569 127
s 4236
+ 4237 1
+ 576 620
s 4239
* 4240 5
s 4241
= 4238 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 4236
= 17 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
imp 4255 89
imp 4235 4256
imp 4257 89
imp 4258 89
imp 232 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
+ 1264 1946
= 169 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 1513
all 4273
all 4274
s 3947
* 4276 5
s 4277
= 722 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 112
= 17 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
imp 4291 89
imp 4275 4292
imp 4293 89
imp 4294 89
imp 232 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
* 311 252
* 2971 569
= 4305 1
* 112 3053
* 127 894
= 4308 1360
subst 1571 5 3053 1436 1573
refl 4307
law 4311
subst 4309 3053 5 4310 4312
* 1 854
= 1 4308
= 4308 1
* 1032 252
* 2862 1
* 5 1360
= 4318 4319
spec 86 1 1436
spec 85 112 4321
spec 4320 252 4322
= 4305 4194
* 1 127
= 1360 4325
spec 66 112 1436
spec 4326 1 4327
refl 4304
law 4329
subst 4324 311 1032 4328 4330
= 1 4305
* 2971 1
* 127 59
= 4333 4334
* 252 5
* 4336 1
* 252 59
= 4337 4338
all 4339
spec 86 112 1436
spec 4340 1 4341
spec 4335 252 4342
subst 4332 4304 4307 4343 4330
subst 4316 4304 4317 4331 4344
subst 4316 4317 4314 4323 4345
subst 4315 4307 4314 4346 4312
subst 4306 4317 4314 4323 4331
subst 4306 4314 4307 4347 4348
subst 4306 4307 148 4313 4349
imp 568 1513
all 4351
all 4352
* 3521 780
s 4354
+ 4355 1
= 4356 3629
imp 4357 89
all 4358
imp 4359 89
+ 3634 4354
= 17 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4360 4366
imp 4367 89
imp 4368 89
imp 4353 4369
imp 4370 89
imp 4371 89
imp 232 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
s 133
+ 127 168
+ 252 112
s 4383
= 4384 1
+ 17 127
+ 51 4386
+ 252 356
= 1 4388
= 4388 1
+ 51 17
+ 127 4391
+ 51 112
+ 252 4393
= 4394 1
+ 51 133
+ 51 4383
= 4397 289
+ 1 252
= 1255 4399
spec 15 127 1436
spec 4400 17 4401
refl 4396
law 4403
subst 4398 133 4386 4402 4404
+ 252 289
+ 51 1255
= 4406 4407
+ 569 8
+ 5 1491
= 4409 4410
all 4411
spec 34 127 1436
spec 4412 51 4413
spec 4408 17 4414
subst 4395 4396 4387 4405 4415
= 4388 1255
= 356 1
+ 1 112
= 113 4419
spec 15 17 1436
spec 4420 51 4421
+ 112 51
= 1 4423
= 4423 1
s 4135
= 4426 193
refl 2910
law 4428
subst 4427 2909 17 4138 4429
addS 17 0
law 4431
subst 4425 2910 168 4430 4432
refl 2904
law 4434
subst 4424 2904 168 4433 4435
subst 4418 2904 4391 4422 4436
refl 4382
law 4438
subst 4417 168 4391 4437 4439
subst 4390 4392 4387 4416 4440
subst 4389 4382 4387 4441 4439
+ 4386 51
+ 112 252
+ 4444 51
= 4445 1
+ 51 127
+ 17 4447
+ 112 289
+ 51 113
= 4449 4450
+ 127 8
+ 5 128
= 4452 4453
all 4454
spec 34 17 1436
spec 4455 51 4456
spec 4451 127 4457
+ 127 51
+ 17 4459
+ 252 51
+ 112 4461
= 4462 113
spec 4400 51 4401
refl 4460
law 4465
subst 4463 4459 4447 4464 4466
+ 4444 1
+ 112 1255
= 4468 4469
+ 127 5
+ 4471 1
= 4472 4452
all 4473
spec 23 17 1436
spec 4474 127 4475
spec 4470 51 4476
subst 4446 4460 4448 4467 4477
subst 4446 4448 4387 4458 4478
s 4386
= 1 4445
+ 4386 0
s 4482
+ 4444 0
s 4484
= 4485 193
add0 4386
law 4487
refl 4483
law 4489
subst 4486 4482 4386 4488 4490
addS 4386 0
law 4492
subst 4446 4483 4480 4491 4493
refl 4443
law 4495
subst 4481 4443 4480 4494 4496
= 4384 193
refl 4381
law 4499
subst 4498 133 4386 4402 4500
subst 4385 4480 4443 4497 4501
subst 4385 4443 4387 4479 4502
subst 4385 4387 4382 4442 4503
+ 780 576
= 169 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 1280
all 4510
all 4511
+ 576 252
s 4513
* 4514 5
s 4515
= 3496 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 2945
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
imp 4529 89
imp 4512 4530
imp 4531 89
imp 4532 89
imp 232 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
+ 1264 747
= 169 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 1513
all 4547
all 4548
s 1117
* 4550 5
s 4551
= 722 4552
imp 4553 89
all 4554
imp 4555 89
* 1 4552
+ 4557 112
= 17 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
imp 4565 89
imp 4549 4566
imp 4567 89
imp 4568 89
imp 232 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
s 4542
= 169 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 1513
all 4583
all 4584
s 4550
* 4586 5
s 4587
= 3289 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 3287
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 89
imp 4585 4602
imp 4603 89
imp 4604 89
imp 232 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4577 4613
imp 850 1942
all 4615
all 4616
* 112 1264
s 4618
+ 4619 1
= 4620 859
imp 4621 89
all 4622
imp 4623 89
+ 864 4618
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 89
imp 4617 4633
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
imp 3474 4644
all 4645
spec 887 252 1436
spec 4646 133 4647
spec 4614 311 4648
= 3665 4552
imp 4650 89
all 4651
imp 4652 89
+ 4557 3663
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 89
imp 4549 4662
imp 4663 89
imp 4664 89
imp 232 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4193 4673
spec 4674 1 1436
mp 1463 4675 1436
mp 4541 4649 4676
subst 4380 4381 4382 4504 4677
subst 4303 4304 148 4350 4678
intro 4679
mp 4147 1436 1436
intro 4681
intro 4682
mp 4149 1436 4683
intro 4684
dne 4685
mp 4147 4680 4686
intro 4687
mp 1463 1436 1436
intro 4689
intro 4690
mp 4149 1436 4691
intro 4692
dne 4693
mp 1463 4688 4694
intro 4695
mp 4150 4696 1436
mp 4267 1436 4697
intro 4698
gen 4699
mp 4152 4227 4700
intro 4701
dne 4702
intro 4703
gen 4704
intro 4705
gen 4706
mp 3987 4146 4707
intro 4708
gen 4709
gen 4710
gen 4711
mp 1163 3932 4712
intro 4713
imp 2633 4168
imp 4715 89
imp 4716 89
imp 232 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 104
imp 2660 4726
all 4727
all 4728
imp 1084 4729
all 4730
= 619 219
imp 4732 89
all 4733
imp 4734 89
+ 224 127
= 17 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
imp 4743 89
imp 2547 4744
imp 4745 89
imp 4746 89
imp 232 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 2558 104
imp 4755 4756
all 4757
all 4758
ind 1084
= 17 1
imp 4001 937
spec 939 17 1436
spec 4762 1 4763
mp 2558 4764 1436
subst 1568 1 51 4765 2564
spec 4762 5 4763
mp 4755 4767 1436
subst 4761 51 1 4766 4768
intro 4769
intro 4770
gen 4771
gen 4772
mp 4759 4760 4773
= 17 4325
imp 4775 89
imp 1664 4776
imp 4777 89
imp 4778 89
all 4779
imp 3020 4148
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 2703 4785
imp 850 1280
all 4787
all 4788
imp 4789 970
imp 4790 89
imp 4791 89
imp 232 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 1527 4196
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4800 4805
all 4806
spec 1042 112 1436
spec 4807 17 4808
spec 4786 5 4809
mp 2660 4810 1436
= 17 3053
imp 4812 89
imp 3020 4813
imp 4814 89
imp 4815 89
all 4816
= 619 2678
imp 4818 89
all 4819
imp 4820 89
+ 2683 127
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 2675 4830
imp 4831 89
imp 4832 89
imp 232 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 2774 1962
imp 4842 89
imp 4843 89
imp 232 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 4196
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 2761 4857
spec 4223 112 4224
spec 4858 5 4859
mp 4841 4860 1436
= 112 17
= 127 1
* 17 569
= 4864 1
= 1 112
mp 4812 1436 1436
intro 4867
intro 4868
mp 4814 1436 4869
intro 4870
dne 4871
refl 17
law 4873
subst 4866 17 3053 4872 4874
= 4864 4194
= 1795 1948
imp 4877 89
all 4878
imp 4879 89
+ 1953 252
= 17 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4880 4886
imp 4887 89
imp 4888 89
imp 2774 4889
imp 4890 89
imp 4891 89
imp 232 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4852 4761
imp 4900 4901
imp 3786 104
imp 3414 4903
all 4904
spec 4905 5 1436
spec 4902 1 4906
= 112 253
imp 4908 89
imp 2725 4909
mp 2725 1436 1436
intro 4911
intro 4912
mp 4910 1436 4913
intro 4914
dne 4915
mp 2725 4907 4916
mp 3020 1436 1436
intro 4918
intro 4919
mp 4814 1436 4920
intro 4921
dne 4922
mp 3020 4917 4923
refl 253
law 4925
subst 4876 5 1 4924 4926
subst 4865 3053 17 4875 4927
mp 4908 1436 1436
intro 4929
intro 4930
mp 4910 1436 4931
intro 4932
dne 4933
subst 4863 253 17 4928 4934
mp 4862 1436 4935
intro 4936
gen 4937
mp 4817 4861 4938
intro 4939
dne 4940
mp 37 1436 4941
intro 4942
gen 4943
mp 4780 4811 4944
intro 4945
dne 4946
intro 4947
intro 4948
gen 4949
gen 4950
intro 4951
gen 4952
mp 4731 4774 4953
gen 4954
mp 1086 4714 4955
intro 4956
+ 148 1
= 4958 17
imp 4959 89
all 4960
imp 4961 89
= 113 148
imp 4963 89
all 4964
imp 4965 89
= 128 146
imp 4967 89
all 4968
imp 4969 89
= 147 5
imp 4971 89
all 4972
imp 4973 89
imp 4974 692
imp 4970 4975
= 1255 17
imp 4977 89
all 4978
imp 4979 89
= 1255 5
imp 4981 89
all 4982
imp 4983 89
imp 108 4984
imp 4980 4985
all 4986
spec 125 17 1436
spec 4987 70 4988
spec 4976 5 4989
= 128 2971
imp 4991 89
all 4992
imp 4993 89
imp 302 4994
spec 332 17 1436
spec 4995 1 4996
spec 2275 1 2276
spec 97 1 1436
mp 97 4998 4999
subst 191 0 1 1436 1697
mp 191 1436 5001
intro 5002
mp 2273 5000 5003
mp 302 4997 5004
mp 4966 4990 5005
= 148 1
imp 5007 4974
spec 110 70 1436
spec 5008 5 5009
mp 1049 5010 1436
mp 4962 5006 5011
intro 5012
* 17 0
mul0 17
law 5015
= 148 311
refl 70
law 5018
subst 5017 1 0 1436 5019
subst 5007 5014 0 5016 5020
= 1 148
subst 5022 70 5 1436 5019
subst 4761 70 0 5021 5023
mp 1346 1436 5024
intro 5025
mp 192 5013 5026
mp 117 1436 5027
intro 5028
gen 5029
mp 1051 1436 5030
intro 5031
dne 5032
intro 5033
intro 5034
gen 5035
gen 5036
mp 1056 4957 5037
intro 5038
imp 981 302
all 5040
imp 1045 5041
all 5042
ind 1045
mp 2543 5044 2569
= 5 4325
imp 5046 89
imp 1664 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 4725 5052
imp 4152 89
imp 3946 5054
all 5055
spec 1042 17 1436
spec 5056 5 5057
spec 5053 1 5058
mp 981 5059 1436
mp 1033 1436 1436
intro 5061
intro 5062
mp 1035 1436 5063
intro 5064
dne 5065
subst 1571 5 1032 5066 1573
spec 309 1 1436
spec 308 112 5068
imp 1664 302
spec 5070 1 1436
mp 1031 1436 1436
intro 5072
intro 5073
mp 1035 1436 5074
intro 5075
dne 5076
mp 1031 5071 5077
mp 302 5069 5078
mp 417 5079 1436
subst 302 1032 5 5067 5080
mp 298 1436 5081
intro 5082
gen 5083
mp 1038 5060 5084
intro 5085
dne 5086
intro 5087
gen 5088
intro 5089
gen 5090
mp 5043 5045 5091
intro 5092
gen 5093
mp 1048 5039 5094
intro 5095
imp 4780 89
= 112 3053
imp 5098 89
imp 3020 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
* 620 17
s 5105
= 7 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 5
= 112 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
imp 5119 89
all 5120
= 252 244
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 242 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
all 5131
spec 393 5 1436
spec 5132 1 5133
spec 391 112 5134
= 127 4194
imp 5136 89
imp 4852 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
spec 5140 1 1436
= 127 225
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 223 5148
imp 5149 89
= 569 244
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 242 5155
imp 5156 89
= 569 1094
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 1093 5162
imp 5163 89
imp 5157 5164
imp 1167 5165
all 5166
all 5167
= 169 1172
imp 5169 89
all 5170
imp 5171 89
+ 1177 17
= 127 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 5168 5181
imp 5182 89
imp 5183 89
imp 5150 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
spec 3018 17 1436
= 217 2867
imp 5191 89
all 5192
imp 5193 89
* 1 2867
+ 5195 51
= 112 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
* 256 127
s 5204
= 988 5205
imp 5206 89
all 5207
imp 5208 89
* 1 5205
+ 5210 986
= 252 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5209 5216
imp 5217 89
imp 804 5218
imp 985 5219
all 5220
all 5221
imp 5222 5120
imp 5223 89
imp 5224 89
imp 5203 5225
imp 5226 89
spec 5187 5 1436
mp 5203 1436 1436
= 722 1946
imp 5230 89
all 5231
imp 5232 89
= 7 441
imp 5234 89
all 5235
imp 5236 89
* 1 441
+ 5238 5
= 569 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
* 2578 252
s 5247
= 1089 5248
imp 5249 89
all 5250
imp 5251 89
* 1 5248
+ 5253 1087
= 569 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5252 5259
imp 5260 89
imp 5246 5261
imp 5233 5262
* 256 569
s 5264
= 1267 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 1265
= 576 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
imp 585 5278
imp 2730 5279
all 5280
spec 5281 5 1436
spec 5263 1 5282
= 1914 1860
imp 5284 89
all 5285
imp 5286 89
= 722 747
imp 5288 89
all 5289
imp 5290 89
= 2007 5
imp 5292 89
all 5293
imp 5294 89
imp 5295 1784
imp 5291 5296
spec 2861 569 2863
spec 5297 846 5298
mp 985 5299 1436
spec 102 569 1436
mp 5287 5300 5301
mp 2630 5283 5302
mp 804 5303 1436
intro 5304
intro 5305
gen 5306
gen 5307
mp 5222 1436 5308
mp 5119 5309 1436
intro 5310
mp 5224 5229 5311
intro 5312
mp 5227 5228 5313
intro 5314
mp 5189 5190 5315
intro 5316
mp 3020 1436 5317
* 2599 17
s 5319
= 896 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 894
= 112 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
= 619 5320
imp 5334 89
all 5335
imp 5336 89
+ 5325 127
= 112 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5337 5343
imp 5344 89
* 2676 112
s 5346
= 1795 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 252
= 127 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
= 7 5347
imp 5361 89
all 5362
imp 5363 89
+ 5352 5
= 127 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 4863
imp 5360 5373
* 2734 127
s 5375
= 169 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 17
= 252 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
= 7 5376
imp 5390 89
all 5391
imp 5392 89
+ 5381 5
= 252 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 104
imp 5389 5402
all 5403
= 169 441
imp 5405 89
all 5406
imp 5407 89
+ 5238 17
= 569 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5408 5414
imp 5415 89
imp 5246 104
imp 5416 5417
all 5418
all 5419
= 576 519
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 517 5425
imp 5426 89
= 576 674
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 673 5432
imp 5433 89
imp 5434 104
imp 5427 5435
all 5436
all 5437
all 5438
spec 687 17 1436
spec 5439 5 5440
spec 5420 618 5441
spec 5404 112 5442
spec 5374 3053 5443
mp 5345 5444 1436
= 2767 846
imp 5446 89
all 5447
imp 5448 89
* 846 112
s 5450
= 7 5451
imp 5452 89
all 5453
imp 5454 89
* 1 5451
+ 5456 5
= 127 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
= 817 5347
imp 5465 89
all 5466
imp 5467 89
+ 5352 815
= 127 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5464 5476
imp 5449 5477
imp 2630 5219
all 5479
spec 5480 127 1436
spec 5478 1 5481
spec 92 618 1436
mp 2711 5482 5483
mp 5119 5484 1436
mp 5333 5445 5485
mp 5098 5318 5486
intro 5487
mp 5101 5143 5488
intro 5489
mp 5142 1436 5490
intro 5491
gen 5492
mp 5121 5135 5493
intro 5494
dne 5495
intro 5496
mp 969 1436 1436
intro 5498
intro 5499
mp 971 1436 5500
intro 5501
dne 5502
mp 969 5497 5503
intro 5504
mp 853 1436 1436
intro 5506
intro 5507
mp 971 1436 5508
intro 5509
dne 5510
mp 853 5505 5511
intro 5512
mp 972 1436 1436
intro 5514
intro 5515
mp 974 1436 5516
intro 5517
dne 5518
mp 972 5513 5519
intro 5520
mp 232 1436 1436
intro 5522
intro 5523
mp 974 1436 5524
intro 5525
dne 5526
mp 232 5521 5527
intro 5528
mp 975 5529 1436
mp 5104 1436 5530
intro 5531
gen 5532
mp 977 1436 5533
intro 5534
dne 5535
mp 5097 1436 5536
intro 5537
gen 5538
mp 980 1436 5539
intro 5540
dne 5541
intro 5542
gen 5543
gen 5544
gen 5545
mp 1043 5096 5546
intro 5547
* 618 17
+ 5549 1
= 5550 148
imp 5551 89
all 5552
imp 5553 89
= 946 5549
imp 5555 89
all 5556
imp 5557 89
* 620 112
= 1127 5559
imp 5560 89
all 5561
imp 5562 89
+ 5559 1
= 5564 5
imp 5565 89
all 5566
imp 5567 89
= 1127 5
imp 5569 89
all 5570
imp 5571 89
imp 5568 5572
imp 5563 5573
= 4238 17
imp 5575 89
all 5576
imp 5577 89
= 4238 5
imp 5579 89
all 5580
imp 5581 89
imp 108 5582
imp 5578 5583
all 5584
s 148
spec 125 5586 1436
spec 5585 3628 5587
spec 5574 70 5588
+ 146 51
+ 5590 1
= 5591 5549
imp 5592 89
all 5593
imp 5594 89
= 946 5590
imp 5596 89
all 5597
imp 5598 89
+ 1125 51
= 1127 5600
imp 5601 89
all 5602
imp 5603 89
+ 5600 1
= 5605 5
imp 5606 89
all 5607
imp 5608 89
imp 5609 5572
imp 5604 5610
+ 148 51
spec 5585 5612 5587
spec 5611 3628 5613
= 5586 5612
= 945 1
imp 5616 5572
spec 110 5586 1436
spec 5617 5612 5618
* 5 112
+ 51 5620
= 1 5590
= 5590 1
+ 5620 51
* 17 127
+ 5625 1
+ 1 5625
= 5626 5627
spec 15 5620 1436
spec 5628 51 5629
+ 1 51
= 5590 5631
spec 4326 5 4327
refl 5612
law 5634
subst 5632 148 5620 5633 5635
subst 5623 5624 5621 5630 5636
subst 5622 5612 5621 5637 5635
s 5620
+ 5625 51
= 1 5640
= 5640 1
+ 5620 0
s 5643
+ 5625 0
s 5645
= 5646 193
add0 5620
law 5648
refl 5644
law 5650
subst 5647 5643 5620 5649 5651
addS 5620 0
law 5653
subst 5642 5644 5639 5652 5654
refl 5624
law 5656
subst 5641 5624 5639 5655 5657
= 945 193
refl 5586
law 5660
subst 5659 148 5620 5633 5661
subst 5616 5639 5624 5658 5662
subst 5616 5624 5621 5630 5663
subst 5616 5621 5612 5638 5664
mp 5615 5619 5665
mp 5599 5614 5666
+ 146 17
+ 5668 1
= 5669 5549
imp 5670 89
all 5671
imp 5672 89
= 5591 5668
imp 5674 89
all 5675
imp 5676 89
+ 1125 112
= 5605 5678
imp 5679 89
all 5680
imp 5681 89
+ 5678 1
= 5683 5
imp 5684 89
all 5685
imp 5686 89
imp 5687 5609
imp 5682 5688
+ 4236 51
+ 5690 1
= 5691 17
imp 5692 89
all 5693
imp 5694 89
= 5691 5
imp 5696 89
all 5697
imp 5698 89
imp 108 5699
imp 5695 5700
all 5701
+ 148 5
spec 125 5612 1436
spec 5702 5703 5704
spec 5689 3628 5705
= 147 146
imp 5707 89
all 5708
imp 5709 89
+ 1125 1
= 5711 1125
imp 5712 89
all 5713
imp 5714 89
+ 1125 5
= 5605 5716
imp 5717 89
all 5718
imp 5719 89
imp 302 5720
imp 5715 5721
+ 4236 1
= 5723 4236
imp 5724 89
all 5725
imp 5726 89
+ 4236 17
+ 5728 1
+ 4236 5
= 5729 5730
imp 5731 89
all 5732
imp 5733 89
imp 108 5734
imp 5727 5735
all 5736
* 576 252
+ 5738 1
= 5739 112
imp 5740 89
all 5741
imp 5742 89
+ 5738 17
+ 5744 1
= 5745 135
imp 5746 89
all 5747
imp 5748 89
imp 108 5749
imp 5743 5750
all 5751
all 5752
spec 144 148 1436
spec 5753 148 5754
spec 5737 51 5755
spec 5722 5 5756
spec 92 148 1436
mp 5710 5757 5758
mp 298 5759 1436
mp 5677 5706 5760
= 5703 3628
= 5668 1
imp 5763 5687
spec 110 5703 1436
spec 5764 3628 5765
+ 5 5620
= 1 5549
= 5549 1
* 4393 5
* 4447 17
= 5771 1
+ 218 148
+ 2866 146
= 5774 1
+ 5 148
+ 17 146
= 5777 25
refl 5776
law 5779
subst 5778 148 5620 5633 5780
+ 1 146
= 5774 5782
refl 5773
law 5784
subst 5783 218 5 2924 5785
subst 5775 5776 5767 5781 5786
* 4447 1
+ 55 1360
= 5788 5789
* 2897 1
+ 55 59
= 5791 5792
all 5793
spec 80 51 1436
spec 5794 112 5795
spec 5790 5 5796
subst 5772 5773 5767 5787 5797
= 5549 1308
= 618 1
+ 1 127
= 128 5801
spec 15 112 1436
spec 5802 51 5803
= 1 4459
= 4459 1
+ 127 0
s 5807
= 5808 193
add0 112
law 5810
refl 4426
law 5812
subst 5809 4135 112 5811 5813
addS 112 0
law 5815
subst 5806 4426 356 5814 5816
refl 4423
law 5818
subst 5805 4423 356 5817 5819
subst 5800 4423 4393 5804 5820
refl 3628
law 5822
subst 5799 356 4393 5821 5823
subst 5769 5770 5767 5798 5824
subst 5768 3628 5767 5825 5823
+ 5620 5
spec 5628 5 5629
= 5668 42
refl 5703
law 5830
subst 5829 148 5620 5633 5831
subst 5763 5827 5767 5828 5832
subst 5763 5767 3628 5826 5833
mp 5762 5766 5834
mp 5673 5761 5835
mp 5595 5667 5836
mp 5558 5589 5837
= 5564 2971
imp 5839 89
all 5840
imp 5841 89
imp 121 5842
imp 3095 5843
* 846 17
+ 5845 1
= 5846 4336
imp 5847 89
all 5848
imp 5849 89
imp 108 5850
imp 3134 5851
all 5852
* 1860 17
+ 5854 1
= 5855 148
imp 5856 89
all 5857
imp 5858 89
imp 108 5859
imp 3184 5860
all 5861
all 5862
spec 157 356 1436
spec 5863 17 5864
spec 5853 5 5865
spec 5844 1 5866
mp 944 5867 1436
mp 108 5868 1436
mp 5554 5838 5869
intro 5870
intro 5871
intro 5872
gen 5873
gen 5874
gen 5875
gen 5876
mp 957 5548 5877
intro 5878
= 5 51
= 17 51
= 619 2867
imp 5882 89
all 5883
imp 5884 89
+ 5195 127
= 112 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
= 7 2867
imp 5894 89
all 5895
imp 5896 89
+ 5195 5
= 112 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
= 112 1
imp 5905 5906
imp 5893 5907
= 169 2878
imp 5909 89
all 5910
imp 5911 89
* 1 2878
+ 5913 17
= 127 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
= 7 2878
imp 5922 89
all 5923
imp 5924 89
+ 5913 5
= 127 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 5933 104
imp 5921 5934
all 5935
= 569 519
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 517 5941
imp 5942 89
= 569 674
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 673 5948
imp 5949 89
imp 5950 104
imp 5943 5951
all 5952
all 5953
all 5954
spec 687 5 1436
spec 5955 1 5956
spec 685 0 5957
spec 5936 17 5958
spec 5908 51 5959
mp 924 5960 1436
mp 232 5961 1436
intro 5962
mp 924 1436 1436
intro 5964
intro 5965
mp 926 1436 5966
intro 5967
dne 5968
mp 924 5963 5969
intro 5970
mp 912 1436 1436
intro 5972
intro 5973
mp 926 1436 5974
intro 5975
dne 5976
mp 912 5971 5977
intro 5978
mp 927 1436 1436
intro 5980
intro 5981
mp 929 1436 5982
intro 5983
dne 5984
mp 927 5979 5985
intro 5986
mp 929 1436 5524
intro 5988
dne 5989
mp 232 5987 5990
intro 5991
mp 930 5992 1436
mp 5881 1436 5993
intro 5994
gen 5995
mp 932 1436 5996
intro 5997
dne 5998
mp 5880 1436 5999
intro 6000
gen 6001
mp 935 1436 6002
intro 6003
dne 6004
intro 6005
gen 6006
gen 6007
mp 940 5879 6008
intro 6009
imp 981 89
all 6011
imp 6012 89
imp 891 6013
all 6014
imp 936 89
all 6016
imp 6017 89
ind 891
spec 6016 51 1436
spec 287 1 1436
mp 287 6020 6021
intro 6022
mp 6018 6019 6023
imp 4725 89
all 6025
imp 6026 89
spec 6025 1308 1436
s 2849
+ 6029 1
= 6030 2635
imp 6031 89
all 6032
imp 6033 89
+ 2640 2849
= 17 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6034 6040
imp 6041 89
imp 6042 89
imp 2633 6043
imp 6044 89
imp 6045 89
imp 232 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 1031 6054
* 112 576
s 6056
+ 6057 1
= 6058 859
imp 6059 89
all 6060
imp 6061 89
+ 864 6056
= 17 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
imp 6070 89
imp 3935 6071
imp 6072 89
imp 6073 89
imp 232 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 1116 6082
all 6083
spec 887 17 1436
spec 6084 5 6085
spec 6055 1 6086
mp 845 6087 1436
mp 884 6028 6088
intro 6089
mp 6027 1436 6090
intro 6091
gen 6092
mp 890 1436 6093
intro 6094
dne 6095
intro 6096
gen 6097
mp 6015 6024 6098
gen 6099
mp 893 6010 6100
intro 6101
* 127 569
s 6103
+ 6104 1
= 6105 2635
imp 6106 89
all 6107
imp 6108 89
+ 2640 6103
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6109 6115
imp 6116 89
imp 6117 89
imp 2633 6118
imp 6119 89
imp 6120 89
imp 232 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
* 252 576
s 6130
+ 6131 1
= 6132 2678
imp 6133 89
all 6134
imp 6135 89
+ 2683 6130
= 17 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 6144 89
imp 2675 6145
imp 6146 89
imp 6147 89
imp 232 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
= 7 438
imp 6157 89
all 6158
imp 6159 89
* 1 438
+ 6161 5
= 569 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
imp 6169 251
imp 2672 6170
all 6171
all 6172
imp 6173 89
imp 6144 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 585 251
imp 2730 6182
all 6183
all 6184
imp 6185 89
imp 2749 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
= 780 749
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 746 6199
imp 6200 89
imp 6201 251
imp 740 6202
all 6203
all 6204
imp 6205 89
imp 736 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
all 6214
all 6215
spec 772 5 1436
spec 6216 1 6217
spec 770 356 6218
spec 6194 5625 6219
* 569 747
s 6221
+ 6222 1
= 6223 2736
imp 6224 89
all 6225
imp 6226 89
+ 2741 6221
= 17 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6227 6233
imp 6234 89
imp 6235 89
imp 2733 6236
imp 6237 89
imp 6238 89
imp 232 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
* 576 780
s 6248
+ 6249 1
= 6250 3145
imp 6251 89
all 6252
imp 6253 89
+ 3150 6248
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
imp 6262 89
imp 3142 6263
imp 6264 89
imp 6265 89
imp 232 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
= 112 225
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 223 6279
imp 6280 89
= 252 1272
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 1271 6286
imp 6287 89
imp 5128 6288
imp 2730 6289
all 6290
all 6291
= 112 6228
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6227 6297
imp 6298 89
imp 6299 89
imp 6292 6300
imp 6301 89
imp 6302 89
imp 6281 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
spec 6272 5 1436
spec 6306 1 1436
= 217 2878
imp 6311 89
all 6312
imp 6313 89
+ 5913 51
= 127 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6314 6320
imp 6321 89
= 289 846
imp 6323 89
all 6324
imp 6325 89
= 289 1860
imp 6327 89
all 6328
imp 6329 89
= 7 2958
imp 6331 89
all 6332
imp 6333 89
* 1 2958
+ 6335 5
= 252 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
imp 6343 5905
imp 6330 6344
spec 6172 0 1436
spec 6345 51 6346
spec 293 252 1436
mp 6326 6347 6348
mp 6322 6349 1436
mp 232 1436 6350
= 5 576
imp 6352 89
* 256 252
s 6354
= 1089 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 1087
= 569 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
= 2533 1946
imp 6369 89
all 6370
imp 6371 89
= 2579 2726
imp 6373 89
all 6374
imp 6375 89
* 2578 569
s 6377
= 7 6378
imp 6379 89
all 6380
imp 6381 89
* 1 6378
+ 6383 5
= 576 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6382 6389
imp 6390 89
* 2578 127
s 6392
= 7 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 5
= 252 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6391 6406
imp 6376 6407
* 1 747
imp 756 6169
imp 3139 6410
all 6411
spec 6412 6 1436
spec 6408 6409 6413
imp 1784 2587
spec 175 6 1436
spec 6415 576 6416
mp 1167 6417 1436
mp 6372 6414 6418
= 722 780
imp 6420 89
all 6421
imp 6422 89
* 356 569
s 6424
= 7 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 5
= 576 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
= 1267 6378
imp 6439 89
all 6440
imp 6441 89
+ 6383 1265
= 576 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
imp 6438 6450
imp 6423 6451
* 256 576
s 6453
= 1500 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 1498
= 747 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 756 6467
imp 1925 6468
all 6469
spec 6470 5 1436
spec 6452 1 6471
mp 1167 6472 1436
all 6412
imp 3189 790
all 6475
all 6476
= 722 2726
imp 6478 89
all 6479
imp 6480 89
imp 681 6438
imp 6481 6482
imp 6477 6483
s 1926
= 169 6485
imp 6486 89
all 6487
imp 6488 89
* 168 780
s 6490
= 7 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 5
= 1264 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 6504 756
imp 6489 6505
all 6506
all 6507
imp 6169 756
imp 3139 6509
imp 6508 6510
all 6511
* 168 1264
s 6513
= 7 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 5
= 1497 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
imp 6527 789
imp 568 6528
all 6529
all 6530
imp 585 789
imp 797 6532
imp 6531 6533
all 6534
all 6535
* 168 1497
s 6537
= 7 6538
imp 6539 89
all 6540
imp 6541 89
* 1 6538
+ 6543 5
= 1926 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6542 6549
imp 6550 89
= 1264 578
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 575 6556
imp 6557 89
imp 6551 6558
imp 568 6559
all 6560
all 6561
= 747 700
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 698 6567
imp 6568 89
imp 6569 6504
imp 797 6570
imp 6562 6571
all 6572
all 6573
all 6574
* 168 1926
s 6576
= 7 6577
imp 6578 89
all 6579
imp 6580 89
* 1 6577
+ 6582 5
= 2015 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6581 6588
imp 6589 89
imp 6590 585
imp 568 6591
all 6592
all 6593
imp 804 6527
imp 797 6595
imp 6594 6596
all 6597
all 6598
all 6599
all 6600
= 2100 782
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 779 6606
imp 6607 89
imp 6608 585
imp 568 6609
all 6610
all 6611
= 1926 578
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 575 6617
imp 6618 89
imp 804 6619
imp 797 6620
imp 6612 6621
all 6622
all 6623
all 6624
all 6625
all 6626
spec 813 252 1436
spec 6627 127 6628
spec 6601 112 6629
spec 6575 17 6630
spec 6536 1860 6631
spec 6512 5 6632
spec 6484 1 6633
mp 6474 6634 1436
mp 2672 6635 1436
mp 251 6636 1436
mp 6169 6473 6637
mp 6368 6419 6638
intro 6639
= 25 747
imp 6641 89
all 6642
imp 6643 89
imp 4761 89
imp 6645 1784
imp 121 6646
spec 210 5 1436
spec 6647 576 6648
= 722 6
imp 6650 89
all 6651
imp 6652 89
imp 6653 121
spec 325 5 1436
spec 6654 576 6655
mp 2672 6656 1436
mp 6644 6649 6657
mp 6353 6658 1436
mp 1167 6640 6659
mp 1101 1436 6660
intro 6661
* 17 1264
s 6663
+ 6664 1
s 6
* 6666 127
s 6667
= 6665 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 6663
= 252 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
subst 1571 5 576 1436 1573
* 3193 127
s 6683
= 1267 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 1265
= 252 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
* 1946 112
s 6698
= 7 6699
imp 6700 89
all 6701
imp 6702 89
* 1 6699
+ 6704 5
= 127 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6703 6710
imp 6711 89
= 3180 6699
imp 6713 89
all 6714
imp 6715 89
+ 6704 576
= 127 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6716 6722
imp 6723 89
+ 1946 1
* 2726 127
s 6726
= 6725 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 747
= 252 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
= 7 6727
imp 6741 89
all 6742
imp 6743 89
+ 6732 5
= 252 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
= 576 1
imp 6752 6753
imp 6740 6754
* 3135 252
s 6756
= 169 6757
imp 6758 89
all 6759
imp 6760 89
* 1 6757
+ 6762 17
= 569 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6761 6768
imp 6769 89
= 7 6757
imp 6771 89
all 6772
imp 6773 89
+ 6762 5
= 569 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6774 6780
imp 6781 89
imp 6782 104
imp 6770 6783
all 6784
= 169 6425
imp 6786 89
all 6787
imp 6788 89
+ 6430 17
= 576 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6789 6795
imp 6796 89
imp 6438 104
imp 6797 6798
all 6799
all 6800
= 747 519
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 517 6806
imp 6807 89
= 747 674
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 673 6813
imp 6814 89
imp 6815 104
imp 6808 6816
all 6817
all 6818
all 6819
spec 687 112 1436
spec 6820 17 6821
spec 6801 576 6822
spec 6785 569 6823
spec 6755 1 6824
* 1946 252
s 6826
= 3180 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 576
= 569 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
= 6725 1946
imp 6841 89
all 6842
imp 6843 89
+ 2726 1
= 6845 2726
imp 6846 89
all 6847
imp 6848 89
* 2726 569
s 6850
= 7 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 5
= 576 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
imp 6864 6752
imp 6849 6865
spec 6412 576 1436
spec 6866 569 6867
spec 92 1860 1436
mp 6844 6868 6869
mp 6840 6870 1436
mp 6724 6825 6871
= 169 482
imp 6873 89
all 6874
imp 6875 89
* 1 482
+ 6877 17
= 252 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6876 6883
imp 6884 89
subst 6885 5 576 1436 1436
mp 6712 6872 6886
subst 6697 569 1 6887 1436
subst 6681 576 5 6682 6888
mp 1101 1436 6889
intro 6890
mp 6353 6662 6891
intro 6892
dne 6893
intro 6894
intro 6895
gen 6896
gen 6897
mp 2675 1436 6898
mp 6144 6899 1436
intro 6900
mp 6147 6351 6901
intro 6902
mp 6150 6310 6903
intro 6904
mp 6308 6309 6905
intro 6906
intro 6907
mp 6173 1436 1436
intro 6909
intro 6910
mp 6175 1436 6911
intro 6912
dne 6913
mp 6173 6908 6914
intro 6915
mp 6144 1436 1436
intro 6917
intro 6918
mp 6175 1436 6919
intro 6920
dne 6921
mp 6144 6916 6922
intro 6923
mp 6176 6924 1436
mp 6274 1436 6925
intro 6926
gen 6927
mp 6178 1436 6928
intro 6929
dne 6930
mp 6247 1436 6931
intro 6932
gen 6933
mp 6181 6220 6934
intro 6935
dne 6936
intro 6937
mp 736 1436 1436
intro 6939
intro 6940
mp 835 1436 6941
intro 6942
dne 6943
mp 736 6938 6944
intro 6945
mp 833 1436 1436
intro 6947
intro 6948
mp 835 1436 6949
intro 6950
dne 6951
mp 833 6946 6952
intro 6953
mp 836 1436 1436
intro 6955
intro 6956
mp 838 1436 6957
intro 6958
dne 6959
mp 836 6954 6960
intro 6961
mp 838 1436 5524
intro 6963
dne 6964
mp 232 6962 6965
intro 6966
mp 839 6967 1436
mp 6156 1436 6968
intro 6969
gen 6970
mp 841 1436 6971
intro 6972
dne 6973
mp 6129 1436 6974
intro 6975
gen 6976
mp 844 1436 6977
intro 6978
dne 6979
intro 6980
gen 6981
gen 6982
gen 6983
mp 888 6102 6984
intro 6985
* 356 576
s 6987
= 7 6988
imp 6989 89
all 6990
imp 6991 89
* 1 6988
+ 6993 5
= 747 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6992 6999
imp 7000 89
imp 7001 89
all 7002
imp 789 89
all 7004
imp 7005 89
= 1264 244
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 242 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
all 7016
spec 393 569 1436
spec 7017 252 7018
spec 7006 5 7019
= 169 6988
imp 7021 89
all 7022
imp 7023 89
+ 6993 17
= 747 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
* 618 747
s 7033
= 7 7034
imp 7035 89
all 7036
imp 7037 89
* 1 7034
+ 7039 5
= 780 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
* 618 569
s 7048
= 169 7049
imp 7050 89
all 7051
imp 7052 89
* 1 7049
+ 7054 17
= 576 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7053 7060
imp 7061 89
= 7 7049
imp 7063 89
all 7064
imp 7065 89
+ 7054 5
= 576 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
imp 7074 104
imp 7062 7075
* 620 576
s 7077
= 169 7078
imp 7079 89
all 7080
imp 7081 89
* 1 7078
+ 7083 17
= 747 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7082 7089
imp 7090 89
= 7 7078
imp 7092 89
all 7093
imp 7094 89
+ 7083 5
= 747 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7095 7101
imp 7102 89
imp 7103 104
imp 7091 7104
all 7105
* 356 747
s 7107
= 169 7108
imp 7109 89
all 7110
imp 7111 89
* 1 7108
+ 7113 17
= 780 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7112 7119
imp 7120 89
= 7 7108
imp 7122 89
all 7123
imp 7124 89
+ 7113 5
= 780 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 104
imp 7121 7134
all 7135
all 7136
= 1264 519
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 517 7142
imp 7143 89
= 1264 674
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 673 7149
imp 7150 89
imp 7151 104
imp 7144 7152
all 7153
all 7154
all 7155
spec 687 252 1436
spec 7156 127 7157
spec 7137 17 7158
spec 7106 1 7159
spec 7076 5 7160
= 619 252
imp 7162 89
all 7163
imp 7164 89
imp 7047 7074
imp 7165 7166
imp 740 6505
all 7168
spec 7169 17 1436
spec 7167 1 7170
mp 1780 7171 1436
mp 7001 7172 1436
mp 5246 7161 7173
mp 5416 7174 1436
subst 7047 1 5 7175 1436
mp 7032 1436 7176
intro 7177
gen 7178
mp 7003 7020 7179
intro 7180
dne 7181
intro 7182
intro 7183
intro 7184
gen 7185
gen 7186
gen 7187
gen 7188
gen 7189
gen 7190
gen 7191
mp 814 6986 7192
intro 7193
imp 421 341
imp 302 7195
all 7196
+ 252 17
+ 7198 1
= 7199 5
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7197 7204
imp 7205 89
imp 7206 89
imp 302 7207
imp 7208 89
imp 7209 89
all 7210
+ 569 112
+ 7212 1
= 7213 5
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
imp 344 7218
imp 7219 89
imp 7220 89
imp 302 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
spec 354 113 1436
spec 7226 5 7227
imp 789 251
imp 985 7229
all 7230
all 7231
imp 7232 89
imp 1068 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 756 707
imp 740 7242
all 7243
all 7244
imp 7245 89
all 7246
= 8 252
imp 7248 89
all 7249
imp 7250 89
imp 7251 341
imp 302 7252
all 7253
imp 789 707
imp 985 7255
all 7256
all 7257
imp 7258 89
all 7259
imp 7260 89
imp 1832 7261
imp 7254 7262
imp 302 7263
= 1914 5
imp 7265 89
all 7266
imp 7267 89
imp 6504 707
imp 568 7269
all 7270
all 7271
imp 7272 89
all 7273
imp 7274 89
imp 7268 7275
imp 344 7276
imp 302 7277
all 7278
= 1497 578
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 575 7284
imp 7285 89
imp 7286 707
imp 568 7287
all 7288
all 7289
imp 7290 89
all 7291
imp 7292 89
imp 5295 7293
imp 344 7294
imp 302 7295
all 7296
all 7297
spec 720 127 1436
spec 7298 112 7299
spec 7279 17 7300
spec 7264 1 7301
mp 302 7302 1436
mp 7197 7303 1436
= 1255 7198
imp 7305 89
all 7306
imp 7307 89
= 1491 7212
imp 7309 89
all 7310
imp 7311 89
imp 7217 1832
imp 7312 7313
= 1914 17
imp 7315 89
all 7316
imp 7317 89
imp 108 7268
imp 7318 7319
all 7320
spec 125 127 1436
spec 7321 4471 7322
spec 7314 1 7323
= 4471 4471
spec 7306 5 1436
refl 4471
law 7327
mp 7325 7326 7328
intro 7329
mp 7308 7324 7330
mp 7203 7331 1436
mp 4984 7304 7332
= 1795 1172
imp 7334 89
all 7335
imp 7336 89
+ 1177 252
= 17 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 6504 251
imp 1167 7346
all 7347
all 7348
imp 7349 89
imp 7345 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
s 5559
= 619 7359
imp 7360 89
all 7361
imp 7362 89
* 1 7359
+ 7364 127
= 5 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
= 127 6162
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 6160 7377
imp 7378 89
= 112 6162
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 6160 7384
imp 7385 89
imp 7379 7386
imp 985 7387
all 7388
all 7389
imp 7390 89
imp 7372 7391
imp 7392 89
imp 7393 89
all 7394
imp 7251 473
imp 302 7396
all 7397
= 8 569
imp 7399 89
all 7400
imp 7401 89
imp 7402 554
imp 302 7403
all 7404
* 846 127
s 7406
= 169 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 17
= 5 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
= 252 578
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 575 7425
imp 7426 89
imp 7427 592
imp 1167 7428
all 7429
all 7430
imp 7431 89
imp 7420 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 337 7437
imp 7405 7438
imp 550 7439
imp 337 425
imp 302 7441
all 7442
= 5 5409
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 5408 7448
imp 7449 89
= 569 749
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 746 7455
imp 7456 89
= 112 749
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 746 7462
imp 7463 89
imp 7457 7464
imp 568 7465
all 7466
all 7467
imp 7468 89
imp 7450 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 421 7474
imp 7443 7475
imp 417 7476
all 7477
spec 608 1 1436
spec 607 5 7479
spec 7478 112 7480
spec 7440 17 7481
mp 298 7482 1436
mp 7398 7483 1436
= 7213 17
imp 7485 89
all 7486
imp 7487 89
= 113 7212
imp 7489 89
all 7490
imp 7491 89
+ 576 127
= 128 7493
imp 7494 89
all 7495
imp 7496 89
+ 7493 1
= 7498 5
imp 7499 89
all 7500
imp 7501 89
imp 7502 692
imp 7497 7503
spec 4987 7198 4988
spec 7504 5 7505
+ 17 252
= 7507 7198
spec 7490 252 1436
spec 4420 252 4421
mp 7508 7509 7510
intro 7511
mp 7492 7506 7512
mp 7488 7513 1436
mp 117 7484 7514
= 2767 1862
imp 7516 89
all 7517
imp 7518 89
+ 1867 569
= 17 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7519 7525
imp 7526 89
imp 6527 251
imp 1856 7528
all 7529
all 7530
imp 7531 89
imp 7527 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
spec 7538 1 1436
imp 789 7386
imp 985 7542
all 7543
all 7544
imp 7545 89
imp 7372 7546
imp 7547 89
spec 7353 17 1436
mp 7372 1436 1436
= 252 6431
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 6429 7555
imp 7556 89
= 127 6431
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 6429 7562
imp 7563 89
imp 7557 7564
imp 5291 7565
= 252 749
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 746 7571
imp 7572 89
imp 7457 7573
imp 1856 7574
all 7575
spec 7576 5 1436
spec 7566 1 7577
mp 985 7578 1436
* 356 780
s 7580
= 7 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 5
= 1264 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
imp 7594 7557
imp 5291 7595
imp 6527 7457
imp 1856 7597
all 7598
spec 7599 5 1436
spec 7596 1 7600
mp 985 7601 1436
mp 789 7602 1436
mp 7379 7579 7603
intro 7604
intro 7605
gen 7606
gen 7607
mp 7545 7550 7608
intro 7609
mp 7548 7549 7610
intro 7611
mp 7355 7541 7612
intro 7613
intro 7614
mp 7390 1436 1436
intro 7616
intro 7617
mp 7392 1436 7618
intro 7619
dne 7620
mp 7390 7615 7621
intro 7622
intro 7550
intro 7624
mp 7392 1436 7625
intro 7626
dne 7627
mp 7372 7623 7628
intro 7629
mp 7393 7630 1436
mp 7540 1436 7631
intro 7632
gen 7633
mp 7395 7515 7634
intro 7635
dne 7636
mp 7358 1436 7637
intro 7638
gen 7639
mp 7247 7333 7640
intro 7641
dne 7642
intro 7643
mp 7203 1436 1436
intro 7645
intro 7646
mp 7205 1436 7647
intro 7648
dne 7649
mp 7203 7644 7650
intro 7651
mp 7197 1436 1436
intro 7653
intro 7654
mp 7205 1436 7655
intro 7656
dne 7657
mp 7197 7652 7658
intro 7659
mp 7206 1436 1436
intro 7661
intro 7662
mp 7208 1436 7663
intro 7664
dne 7665
mp 7206 7660 7666
intro 7667
mp 302 1436 1436
intro 7669
intro 7670
mp 7208 1436 7671
intro 7672
dne 7673
mp 302 7668 7674
intro 7675
mp 7209 7676 1436
mp 7241 1436 7677
intro 7678
gen 7679
mp 7211 7228 7680
intro 7681
dne 7682
gen 7683
gen 7684
gen 7685
gen 7686
mp 773 7194 7687
intro 7688
= 169 127
imp 7690 89
all 7691
imp 7692 89
imp 756 7386
imp 7693 7694
all 7695
all 7696
imp 7697 89
all 7698
imp 7699 89
imp 337 7700
all 7701
spec 7701 5 1436
mp 2978 7703 3045
intro 7704
= 169 618
imp 7706 89
all 7707
imp 7708 89
imp 7709 7694
all 7710
all 7711
imp 7712 89
all 7713
imp 7714 89
imp 480 7715
imp 7701 7716
all 7717
= 2 17
imp 7719 89
all 7720
imp 7721 89
imp 236 708
all 7723
all 7724
imp 7725 89
all 7726
imp 7727 89
imp 7722 7728
ind 7701
= 0 244
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 242 7735
imp 7736 89
imp 6169 7737
imp 236 7738
all 7739
all 7740
spec 7726 0 1436
= 169 17
imp 7743 89
all 7744
imp 7745 89
spec 181 5 1436
= 722 0
imp 7748 89
all 7749
imp 7750 89
imp 97 1784
imp 7751 7752
spec 2861 0 2863
spec 7753 5 7754
mp 236 7755 1436
spec 97 5 1436
mp 7722 7756 7757
mp 7746 7747 7758
intro 7759
dne 7760
intro 7761
intro 7762
gen 7763
gen 7764
mp 7741 7742 7765
intro 7766
intro 7767
mp 7729 7730 7768
mp 337 1436 1436
= 169 620
imp 7771 89
all 7772
imp 7773 89
imp 789 592
imp 7774 7775
all 7776
all 7777
imp 7778 89
all 7779
imp 7780 89
imp 6438 89
all 7782
imp 756 89
all 7784
imp 7785 89
= 780 244
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 242 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
all 7796
spec 393 252 1436
spec 7797 127 7798
spec 7786 5 7799
imp 6504 7464
imp 850 7801
all 7802
all 7803
imp 7804 89
all 7805
imp 7806 89
* 618 252
s 7808
= 169 7809
imp 7810 89
all 7811
imp 7812 89
* 1 7809
+ 7814 17
= 5 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7813 7820
imp 7821 89
imp 7573 7464
imp 740 7823
all 7824
all 7825
imp 7826 89
imp 7822 7827
imp 7828 89
imp 7829 89
all 7830
= 59 569
imp 7832 89
all 7833
imp 7834 89
imp 7251 7835
imp 302 7836
all 7837
* 620 569
s 7839
= 169 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 17
= 5 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
= 569 782
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 779 7858
imp 7859 89
= 112 782
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 779 7865
imp 7866 89
imp 7860 7867
imp 985 7868
all 7869
all 7870
imp 7871 89
imp 7853 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7251 7877
imp 7838 7878
imp 1223 7879
= 59 576
imp 7881 89
all 7882
imp 7883 89
imp 337 7884
imp 302 7885
all 7886
= 5 7025
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7024 7892
imp 7893 89
= 576 6497
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 6495 7899
imp 7900 89
= 112 6497
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 6495 7906
imp 7907 89
imp 7901 7908
imp 568 7909
all 7910
all 7911
imp 7912 89
imp 7894 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7402 7918
imp 7887 7919
imp 3091 7920
all 7921
= 747 578
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 575 7927
imp 7928 89
imp 7929 592
imp 568 7930
all 7931
all 7932
imp 7933 89
imp 564 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 337 7939
imp 557 7940
imp 550 7941
all 7942
all 7943
spec 608 5 1436
spec 7944 112 7945
spec 7922 17 7946
spec 7880 1 7947
mp 417 7948 1436
= 8 576
imp 7950 89
all 7951
imp 7952 89
imp 7953 7835
imp 302 7954
spec 7955 1 1436
mp 302 7956 1436
= 128 569
imp 7958 89
all 7959
imp 7960 89
= 25 252
imp 7962 89
all 7963
imp 7964 89
imp 4984 108
imp 7965 7966
spec 124 112 1443
spec 7967 252 7968
mp 421 7969 1436
mp 7961 7970 1436
mp 7402 7957 7971
intro 7972
intro 7973
gen 7974
mp 428 7949 7975
= 1914 127
imp 7977 89
all 7978
imp 7979 89
imp 5295 108
imp 6644 7981
spec 124 569 1443
spec 7982 112 7983
* 618 576
s 7985
= 7 7986
imp 7987 89
all 7988
imp 7989 89
* 1 7986
+ 7991 5
= 747 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7990 7997
imp 7998 89
= 8 747
imp 8000 89
all 8001
imp 8002 89
imp 7999 8003
= 8 780
imp 8005 89
all 8006
imp 8007 89
imp 789 8008
all 8009
= 8 1264
imp 8011 89
all 8012
imp 8013 89
imp 7013 8014
all 8015
all 8016
spec 613 569 1436
spec 8017 252 8018
spec 8010 17 8019
spec 8004 1 8020
mp 6438 8021 1436
mp 7953 7984 8022
mp 7980 8023 1436
mp 421 7976 8024
imp 6527 7867
imp 2630 8026
all 8027
all 8028
imp 8029 89
all 8030
imp 8031 89
spec 8030 1 1436
= 5 252
imp 8034 89
= 722 576
imp 8036 89
all 8037
imp 8038 89
= 569 7126
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 7125 8044
imp 8045 89
= 127 7126
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 7125 8051
imp 8052 89
imp 8046 8053
imp 8039 8054
= 252 6497
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 6495 8060
imp 8061 89
imp 7901 8062
imp 1167 8063
all 8064
spec 8065 5 1436
spec 8055 1 8066
mp 740 8067 1436
* 356 1264
s 8069
= 7 8070
imp 8071 89
all 8072
imp 8073 89
* 1 8070
+ 8075 5
= 1497 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 8074 8081
imp 8082 89
imp 8083 8046
imp 8039 8084
imp 6551 7901
imp 1167 8086
all 8087
spec 8088 5 1436
spec 8085 1 8089
mp 740 8090 1436
mp 6504 8091 1436
mp 7573 8068 8092
intro 8093
= 25 569
imp 8095 89
all 8096
imp 8097 89
spec 6647 252 6648
spec 6654 252 6655
mp 850 8100 1436
mp 8098 8099 8101
mp 8035 8102 1436
mp 740 8094 8103
mp 7464 1436 8104
intro 8105
* 6 747
s 8107
= 169 8108
imp 8109 89
all 8110
imp 8111 89
* 1 8108
+ 8113 17
= 127 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8112 8119
imp 8120 89
subst 1571 5 252 1436 1573
* 846 780
s 8123
= 7 8124
imp 8125 89
all 8126
imp 8127 89
* 1 8124
+ 8129 5
= 1264 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8128 8135
imp 8136 89
* 1860 747
s 8138
= 7 8139
imp 8140 89
all 8141
imp 8142 89
* 1 8139
+ 8144 5
= 127 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8143 8150
imp 8151 89
= 619 8124
imp 8153 89
all 8154
imp 8155 89
+ 8129 127
= 1264 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
* 1860 1264
s 8165
= 1795 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 252
= 1497 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
= 7 8166
imp 8180 89
all 8181
imp 8182 89
+ 8171 5
= 1497 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8183 8189
imp 8190 89
imp 8191 4863
imp 8179 8192
* 1946 1497
s 8194
= 169 8195
imp 8196 89
all 8197
imp 8198 89
* 1 8195
+ 8200 17
= 1926 8201
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 8199 8206
imp 8207 89
= 7 8195
imp 8209 89
all 8210
imp 8211 89
+ 8200 5
= 1926 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8212 8218
imp 8219 89
imp 8220 104
imp 8208 8221
all 8222
* 356 1926
s 8224
= 169 8225
imp 8226 89
all 8227
imp 8228 89
* 1 8225
+ 8230 17
= 2015 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8229 8236
imp 8237 89
= 7 8225
imp 8239 89
all 8240
imp 8241 89
+ 8230 5
= 2015 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8242 8248
imp 8249 89
imp 8250 104
imp 8238 8251
all 8252
all 8253
= 2100 519
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 517 8259
imp 8260 89
= 2100 674
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 673 8266
imp 8267 89
imp 8268 104
imp 8261 8269
all 8270
all 8271
all 8272
spec 687 780 1436
spec 8273 747 8274
spec 8254 252 8275
spec 8223 112 8276
spec 8193 1 8277
mp 8164 8278 1436
mp 8137 8279 1436
subst 8152 112 1 8280 1436
intro 8281
* 6 1264
s 8283
= 169 8284
imp 8285 89
all 8286
imp 8287 89
* 1 8284
+ 8289 17
= 1497 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8288 8295
imp 8296 89
= 1 569
refl 252
law 8299
subst 8298 252 5 8122 8300
subst 8297 5 252 8301 1436
mp 8137 8282 8302
subst 8121 252 5 8122 8303
mp 7464 1436 8304
intro 8305
mp 8035 8106 8306
intro 8307
dne 8308
intro 8309
intro 8310
gen 8311
gen 8312
mp 7804 8033 8313
intro 8314
intro 8315
mp 7826 1436 1436
intro 8317
intro 8318
mp 7828 1436 8319
intro 8320
dne 8321
mp 7826 8316 8322
intro 8323
mp 7822 1436 1436
intro 8325
intro 8326
mp 7828 1436 8327
intro 8328
dne 8329
mp 7822 8324 8330
intro 8331
mp 7829 8332 1436
mp 8032 1436 8333
intro 8334
gen 8335
mp 7831 8025 8336
intro 8337
dne 8338
mp 7807 1436 8339
intro 8340
gen 8341
mp 7783 7800 8342
intro 8343
dne 8344
mp 7781 1436 8345
intro 8346
gen 8347
mp 7699 7770 8348
intro 8349
dne 8350
intro 8351
spec 1442 17 1444
mp 102 8353 1446
mp 480 8354 1436
mp 337 8352 8355
intro 8356
intro 8357
gen 8358
mp 7718 7769 8359
mp 7702 7705 8360
intro 8361
intro 8362
intro 8363
gen 8364
gen 8365
gen 8366
gen 8367
mp 721 7689 8368
intro 8369
+ 527 5
= 8371 252
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 673 8376
imp 8377 89
+ 527 17
= 8379 252
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 517 8384
imp 8385 89
= 722 7809
imp 8387 89
all 8388
imp 8389 89
* 7809 1
+ 8391 112
= 8392 569
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8390 8397
imp 8398 89
= 7 7809
imp 8400 89
all 8401
imp 8402 89
+ 8391 5
= 8404 569
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8403 8409
imp 8410 89
imp 8411 4761
imp 8399 8412
* 7840 1
+ 8414 17
= 8415 576
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 7844 8420
imp 8421 89
= 7 7840
imp 8423 89
all 8424
imp 8425 89
+ 8414 5
= 8427 576
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 104
imp 8422 8435
all 8436
= 644 747
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 643 8442
imp 8443 89
= 362 747
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 360 8449
imp 8450 89
imp 8451 104
imp 8444 8452
all 8453
all 8454
spec 663 127 1436
spec 8455 237 8456
spec 8437 5 8457
spec 8413 1 8458
+ 7814 5
= 569 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8403 8465
imp 8466 89
imp 8467 8411
* 571 1
+ 8469 5
= 8470 576
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 575 8475
imp 8476 89
imp 585 8477
all 8478
= 747 244
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 242 8484
imp 8485 89
= 376 747
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 242 8491
imp 8492 89
imp 8486 8493
all 8494
all 8495
spec 668 127 1436
spec 8496 112 8497
spec 8479 17 8498
spec 8468 5 8499
mp 526 8500 1436
mp 8386 8459 8501
spec 8468 1 8499
mp 681 8503 1436
mp 8378 8502 8504
intro 8505
intro 8506
gen 8507
gen 8508
gen 8509
gen 8510
gen 8511
mp 688 8370 8512
intro 8513
mp 242 1436 1436
intro 8515
intro 8516
mp 250 1436 8517
intro 8518
dne 8519
mp 242 1436 8520
mp 248 1436 1436
intro 8522
intro 8523
mp 250 1436 8524
intro 8525
dne 8526
spec 8381 1 1436
* 485 5
+ 8529 17
= 8530 1
= 1 252
refl 127
law 8533
subst 8532 127 244 1436 8534
= 8530 42
= 527 518
spec 66 238 1436
spec 8537 1 8538
refl 376
law 8540
subst 8536 375 243 8539 8541
subst 8531 244 127 8535 8542
mp 377 8528 8543
intro 8544
mp 8383 1436 8545
intro 8546
gen 8547
mp 247 8527 8548
intro 8549
dne 8550
mp 380 8521 8551
intro 8552
intro 8553
gen 8554
gen 8555
gen 8556
gen 8557
mp 669 8514 8558
intro 8559
imp 630 89
all 8561
+ 625 17
= 626 8563
= 5801 4419
= 127 112
imp 8565 8566
= 4399 13
= 252 5
imp 8568 8569
all 8570
spec 46 112 1436
spec 8571 17 8572
spec 8567 625 8573
+ 5105 127
= 8575 1
= 569 1
* 620 1
+ 8578 112
+ 5105 112
= 8579 8580
imp 337 4761
imp 121 8582
spec 214 5 1436
spec 8583 1 8584
= 722 620
imp 8586 89
all 8587
imp 8588 89
= 619 846
imp 8590 89
all 8591
imp 8592 89
+ 1005 112
= 8594 569
+ 8578 127
= 8596 569
imp 8597 204
imp 8595 8598
imp 8593 8599
= 1795 1860
imp 8601 89
all 8602
imp 8603 89
+ 1171 127
= 8605 576
* 846 1
+ 8607 252
= 8608 576
imp 8609 204
imp 8606 8610
imp 8604 8611
all 8612
= 2767 1946
imp 8614 89
all 8615
imp 8616 89
+ 1861 252
= 8618 747
* 1860 1
+ 8620 17
= 8621 747
imp 8622 204
imp 8619 8623
imp 8617 8624
all 8625
all 8626
= 619 2726
imp 8628 89
all 8629
imp 8630 89
+ 1947 112
= 8632 780
* 1946 1
+ 8634 17
= 8635 780
imp 8636 204
imp 8633 8637
imp 8631 8638
all 8639
all 8640
all 8641
= 626 1264
= 629 1264
imp 8644 204
imp 8643 8645
imp 624 8646
all 8647
all 8648
all 8649
all 8650
spec 638 252 1436
spec 8651 127 8652
spec 8642 17 8653
spec 8627 112 8654
spec 8613 1 8655
spec 8600 5 8656
mp 8589 8657 1436
mp 630 8658 1436
mp 627 8659 1436
mp 108 8585 8660
= 1795 846
imp 8662 89
all 8663
imp 8664 89
= 8575 569
= 8579 569
imp 8667 337
imp 8666 8668
imp 8665 8669
= 2767 1860
imp 8671 89
all 8672
imp 8673 89
+ 1171 252
= 8675 576
+ 8607 127
= 8677 576
imp 8678 204
imp 8676 8679
imp 8674 8680
all 8681
= 3180 1946
imp 8683 89
all 8684
imp 8685 89
+ 1861 569
= 8687 747
imp 8688 8623
imp 8686 8689
all 8690
all 8691
spec 8642 112 8653
spec 8692 17 8693
spec 8682 5 8694
spec 8670 1 8695
mp 624 8696 1436
mp 627 8697 1436
mp 630 8698 1436
mp 204 8661 8699
subst 1571 5 1 8700 1573
subst 1568 1 5 8701 2564
refl 8563
law 8703
subst 8581 5 1 8702 8704
= 1 8594
refl 629
law 8707
subst 8706 629 252 1436 8708
subst 8577 629 8563 8705 8709
subst 8576 252 8563 8710 1436
mp 8564 8574 8711
mp 4862 1436 8712
intro 8713
gen 8714
mp 8562 1436 8715
intro 8716
dne 8717
mp 37 1436 8718
intro 8719
gen 8720
mp 647 1436 8721
intro 8722
dne 8723
intro 8724
mp 655 1436 1436
intro 8726
intro 8727
mp 657 1436 8728
intro 8729
dne 8730
mp 655 8725 8731
intro 8732
mp 360 1436 1436
intro 8734
intro 8735
mp 657 1436 8736
intro 8737
dne 8738
mp 360 8733 8739
intro 8740
mp 658 8741 1436
intro 8742
mp 648 1436 1436
intro 8744
intro 8745
mp 650 1436 8746
intro 8747
dne 8748
mp 648 8743 8749
intro 8750
mp 643 1436 1436
intro 8752
intro 8753
mp 650 1436 8754
intro 8755
dne 8756
mp 643 8751 8757
intro 8758
mp 651 8759 1436
intro 8760
intro 8761
gen 8762
gen 8763
gen 8764
gen 8765
mp 664 8560 8766
intro 8767
s 8575
+ 8769 1
= 8770 8575
imp 8771 89
all 8772
imp 8773 89
spec 181 626 1436
+ 8594 1
= 8776 8575
imp 8777 89
all 8778
imp 8779 89
= 8770 8594
imp 8781 89
all 8782
imp 8783 89
+ 5450 252
s 8785
+ 8786 1
+ 5845 127
= 8787 8788
imp 8789 89
all 8790
imp 8791 89
+ 8788 1
= 8793 5
imp 8794 89
all 8795
imp 8796 89
= 8787 5
imp 8798 89
all 8799
imp 8800 89
imp 8797 8801
imp 8792 8802
* 1860 127
+ 8804 569
s 8805
+ 8806 1
= 8807 17
imp 8808 89
all 8809
imp 8810 89
= 8807 5
imp 8812 89
all 8813
imp 8814 89
imp 108 8815
imp 8811 8816
all 8817
s 626
spec 125 8819 1436
spec 8818 629 8820
spec 8803 626 8821
+ 5105 620
+ 8823 1
= 8824 8594
imp 8825 89
all 8826
imp 8827 89
= 8770 8823
imp 8829 89
all 8830
imp 8831 89
+ 5450 846
= 8787 8833
imp 8834 89
all 8835
imp 8836 89
+ 8833 1
= 8838 5
imp 8839 89
all 8840
imp 8841 89
imp 8842 8801
imp 8837 8843
+ 625 618
spec 8818 8845 8820
spec 8844 629 8846
+ 5105 618
+ 8848 1
= 8849 8823
imp 8850 89
all 8851
imp 8852 89
= 8770 8848
imp 8854 89
all 8855
imp 8856 89
+ 5450 620
= 8787 8858
imp 8859 89
all 8860
imp 8861 89
+ 8858 1
= 8863 5
imp 8864 89
all 8865
imp 8866 89
imp 8867 8801
imp 8862 8868
+ 625 356
spec 8818 8870 8820
spec 8869 8845 8871
= 8819 8870
= 8769 1
imp 8874 8801
spec 110 8819 1436
spec 8875 8870 8876
= 1 8848
addS 625 112
law 8879
refl 8870
law 8881
subst 8878 8870 8819 8880 8882
mp 8873 8877 8883
mp 8857 8872 8884
+ 5105 1
= 8886 5105
imp 8887 89
all 8888
imp 8889 89
+ 5450 1
= 8891 5450
imp 8892 89
all 8893
imp 8894 89
+ 5450 5
= 8863 8896
imp 8897 89
all 8898
imp 8899 89
imp 1803 8900
imp 8895 8901
+ 8804 1
= 8903 8804
imp 8904 89
all 8905
imp 8906 89
+ 8804 17
+ 8908 1
+ 8804 5
= 8909 8910
imp 8911 89
all 8912
imp 8913 89
imp 108 8914
imp 8907 8915
all 8916
+ 6826 1
= 8918 112
imp 8919 89
all 8920
imp 8921 89
+ 6826 17
+ 8923 1
= 8924 135
imp 8925 89
all 8926
imp 8927 89
imp 108 8928
imp 8922 8929
all 8930
all 8931
spec 144 625 1436
spec 8932 625 8933
spec 8917 356 8934
spec 8902 618 8935
spec 92 625 1436
mp 8890 8936 8937
mp 624 8938 1436
mp 8853 8885 8939
mp 8832 8847 8940
+ 1005 1
= 8942 8594
imp 8943 89
all 8944
imp 8945 89
= 8824 1005
imp 8947 89
all 8948
imp 8949 89
= 8838 5845
imp 8951 89
all 8952
imp 8953 89
= 5846 5
imp 8955 89
all 8956
imp 8957 89
imp 8958 8842
imp 8954 8959
+ 8804 1860
+ 8961 1
= 8962 17
imp 8963 89
all 8964
imp 8965 89
= 8962 5
imp 8967 89
all 8968
imp 8969 89
imp 108 8970
imp 8966 8971
all 8972
spec 125 8845 1436
spec 8973 628 8974
spec 8960 629 8975
* 620 168
+ 8977 1
= 8978 1005
imp 8979 89
all 8980
imp 8981 89
= 8824 8977
imp 8983 89
all 8984
imp 8985 89
* 846 356
= 8838 8987
imp 8988 89
all 8989
imp 8990 89
+ 8987 1
= 8992 5
imp 8993 89
all 8994
imp 8995 89
imp 8996 8842
imp 8991 8997
* 618 6
spec 8973 8999 8974
spec 8998 628 9000
= 8845 8999
= 8823 1
imp 9003 8842
spec 110 8845 1436
spec 9004 8999 9005
= 1 8977
mulS 618 5
law 9008
refl 8999
law 9010
subst 9007 8999 8845 9009 9011
mp 9002 9006 9012
mp 8986 9001 9013
= 8992 1171
imp 9015 89
all 9016
imp 9017 89
imp 1784 9018
imp 5449 9019
= 3180 1860
imp 9021 89
all 9022
imp 9023 89
= 5855 1861
imp 9025 89
all 9026
imp 9027 89
imp 108 9028
imp 9024 9029
all 9030
= 6725 112
imp 9032 89
all 9033
imp 9034 89
* 1946 17
+ 9036 1
= 9037 148
imp 9038 89
all 9039
imp 9040 89
imp 108 9041
imp 9035 9042
all 9043
all 9044
spec 157 618 1436
spec 9045 618 9046
spec 9031 6 9047
spec 9020 1 9048
mp 2711 9049 5483
mp 186 9050 1436
mp 8982 9014 9051
mp 8950 8976 9052
= 629 629
spec 8944 17 1436
mp 9054 9055 8708
intro 9056
mp 8946 9053 9057
mp 8828 8941 9058
mp 8784 8822 9059
= 629 626
= 8594 1
imp 9062 8797
spec 110 629 1436
spec 9063 626 9064
= 1 8575
refl 626
law 9067
subst 9066 626 252 1436 9068
subst 9062 252 626 9069 1436
mp 9061 9065 9070
mp 8780 9060 9071
mp 8774 8775 9072
intro 9073
imp 204 89
spec 616 1 1436
spec 615 5 9076
mp 9075 9077 1436
mp 186 9074 9078
intro 9079
dne 9080
intro 9081
intro 9082
intro 9083
gen 9084
gen 9085
gen 9086
gen 9087
gen 9088
gen 9089
mp 639 8768 9090
intro 9091
imp 1568 89
spec 210 1 1436
spec 209 5 9094
imp 345 337
spec 206 5 1436
spec 9096 1 9097
mp 200 9098 1436
mp 204 9095 9099
imp 4761 121
spec 110 5 1436
spec 9101 1 9102
subst 1568 1 5 1436 2564
mp 104 9103 9104
mp 108 1436 9105
intro 9106
mp 9093 9100 9107
intro 9108
gen 9109
gen 9110
mp 617 9092 9111
intro 9112
+ 5 243
= 9114 127
spec 7963 243 1436
* 5 485
+ 17 9117
= 9118 1
spec 2901 243 2902
subst 9119 244 127 8535 9120
mp 9115 9116 9121
intro 9122
mp 7965 1436 9123
intro 9124
gen 9125
mp 247 8527 9126
intro 9127
dne 9128
intro 9129
gen 9130
gen 9131
gen 9132
gen 9133
mp 614 9113 9134
intro 9135
* 6 252
s 9137
* 9138 1
* 7809 17
s 9140
= 9139 9141
imp 9142 89
all 9143
imp 9144 89
imp 2199 9145
all 9146
imp 9147 89
all 9148
imp 204 425
imp 302 9150
all 9151
* 6 569
s 9153
* 9154 1
* 6425 17
s 9156
= 9155 9157
imp 9158 89
all 9159
imp 9160 89
imp 480 9161
all 9162
imp 9163 89
all 9164
imp 9165 89
imp 9152 9166
imp 417 9167
spec 499 17 1436
spec 9168 5 9169
mp 550 9170 1436
mp 557 9171 1436
+ 7814 112
= 5 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 8390 9178
imp 9179 89
imp 756 7464
imp 740 9181
all 9182
all 9183
imp 9184 89
imp 9180 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
s 8529
* 484 252
+ 9192 17
* 9191 9193
+ 252 9194
= 9195 519
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 517 9200
imp 9201 89
* 7840 112
s 9203
* 7839 576
+ 9205 127
* 9204 9206
+ 576 9207
= 9208 578
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 575 9213
imp 9214 89
imp 585 9215
imp 568 9216
all 9217
all 9218
imp 9219 89
imp 9202 9220
imp 9221 89
s 375
* 237 127
+ 9224 5
* 9223 9225
+ 127 9226
spec 9188 9227 1436
= 25 484
imp 9229 89
all 9230
imp 9231 89
imp 121 6653
spec 175 5 1436
spec 9233 237 9234
= 128 484
imp 9236 89
all 9237
imp 9238 89
= 25 127
imp 9240 89
all 9241
imp 9242 89
= 113 252
imp 9244 89
all 9245
imp 9246 89
imp 4984 121
imp 9247 9248
= 128 17
imp 9250 89
all 9251
imp 9252 89
imp 108 692
imp 9253 9254
all 9255
spec 125 5 1436
spec 9256 112 9257
spec 9249 237 9258
mp 9243 9259 1436
+ 2957 1
= 9261 484
imp 9262 89
all 9263
imp 9264 89
= 128 2957
imp 9266 89
all 9267
imp 9268 89
* 51 252
= 1255 9270
imp 9271 89
all 9272
imp 9273 89
+ 9270 1
= 9275 5
imp 9276 89
all 9277
imp 9278 89
imp 9279 4984
imp 9274 9280
= 1491 17
imp 9282 89
all 9283
imp 9284 89
imp 108 1832
imp 9285 9286
all 9287
spec 125 112 1436
spec 9288 2877 9289
spec 9281 237 9290
= 112 2877
imp 4863 4984
spec 110 112 1436
spec 9293 2877 9294
= 1 2957
spec 56 112 1436
refl 2877
law 9298
subst 9296 2877 112 9297 9299
mp 9292 9295 9300
mp 9269 9291 9301
= 128 127
imp 9303 89
all 9304
imp 9305 89
= 289 356
imp 9307 89
all 9308
imp 9309 89
= 289 618
imp 9311 89
all 9312
imp 9313 89
= 9275 625
imp 9315 89
all 9316
imp 9317 89
imp 4984 9318
imp 9314 9319
= 289 620
imp 9321 89
all 9322
imp 9323 89
+ 2866 1
= 9325 1005
imp 9326 89
all 9327
imp 9328 89
imp 108 9329
imp 9324 9330
all 9331
= 9325 148
imp 9333 89
all 9334
imp 9335 89
imp 108 9336
imp 550 9337
all 9338
all 9339
spec 157 51 1436
spec 9340 168 9341
spec 9332 112 9342
spec 9320 112 9343
spec 293 17 1436
mp 9310 9344 9345
spec 92 112 1436
mp 9306 9346 9347
mp 9265 9302 9348
mp 9239 9260 9349
mp 9232 9235 9350
mp 517 1436 9351
* 1 9225
+ 9353 127
* 9354 238
+ 9355 5
= 9227 9356
spec 9197 9354 1436
s 527
* 9359 9193
+ 252 9360
* 1 9193
+ 9362 252
* 9363 485
+ 9364 17
= 9361 9365
s 8391
* 7808 569
+ 9368 5
* 9367 9369
+ 569 9370
* 1 9369
+ 9372 569
* 9373 7809
+ 9374 5
= 9371 9375
all 9376
s 8414
* 7839 17
+ 9379 5
* 9378 9380
+ 17 9381
* 1 9380
+ 9383 17
* 9384 7840
+ 9385 5
= 9382 9386
all 9387
all 9388
spec 512 237 1436
spec 9389 127 9390
spec 9377 5 9391
spec 9366 1 9392
mp 9357 9358 9393
intro 9394
mp 9199 9352 9395
intro 9396
mp 9202 1436 9397
= 8469 9207
imp 9399 89
all 9400
imp 9401 89
* 6988 1
= 9403 5
imp 9404 89
all 9405
imp 9406 89
+ 747 5
= 9408 7025
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 7024 9413
imp 9414 89
imp 9407 9415
imp 7032 9416
+ 9368 112
* 9141 9418
= 169 7034
imp 9420 89
all 9421
imp 9422 89
+ 7039 17
= 780 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
* 7034 1
= 9432 5
imp 9433 89
all 9434
imp 9435 89
+ 780 5
= 9437 9424
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9423 9442
imp 9443 89
imp 9436 9444
imp 9431 9445
all 9446
= 169 7581
imp 9448 89
all 9449
imp 9450 89
+ 7586 17
= 1264 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9451 9457
imp 9458 89
* 7581 1
= 9460 5
imp 9461 89
all 9462
imp 9463 89
+ 1264 5
= 9465 9452
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9451 9470
imp 9471 89
imp 9464 9472
imp 9459 9473
all 9474
all 9475
= 1497 519
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 517 9481
imp 9482 89
+ 1497 5
= 9484 519
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 517 9489
imp 9490 89
imp 531 9491
imp 9483 9492
all 9493
all 9494
all 9495
spec 545 569 1436
spec 9496 252 9497
spec 9476 5 9498
spec 9447 1 9499
spec 9417 9419 9500
mp 585 9501 1436
= 8469 9204
imp 9503 89
all 9504
imp 9505 89
* 846 576
s 9507
* 9508 127
s 9509
= 9403 9510
imp 9511 89
all 9512
imp 9513 89
* 9510 5
= 9403 9515
imp 9516 89
all 9517
imp 9518 89
imp 9514 9519
= 9432 17
imp 9521 89
all 9522
imp 9523 89
= 9432 69
imp 9525 89
all 9526
imp 9527 89
imp 9524 9528
all 9529
spec 322 9138 1436
spec 9530 9141 9531
spec 9520 9418 9532
* 6 576
s 9534
* 9535 1
= 9536 9510
imp 9537 89
all 9538
imp 9539 89
imp 1837 9540
spec 9541 5 1436
mp 568 9542 1436
mp 9506 9533 9543
mp 9402 9502 9544
intro 9545
intro 9546
gen 9547
gen 9548
mp 9219 9398 9549
intro 9550
mp 9222 9228 9551
intro 9552
mp 9190 1436 9553
intro 9554
gen 9555
mp 9149 9172 9556
intro 9557
dne 9558
intro 9559
intro 9560
intro 9561
gen 9562
gen 9563
gen 9564
gen 9565
mp 609 9136 9566
intro 9567
mp 517 1436 1436
intro 9569
intro 9570
mp 525 1436 9571
intro 9572
dne 9573
mp 517 1436 9574
mp 523 1436 1436
intro 9576
intro 9577
mp 525 1436 9578
intro 9579
dne 9580
+ 569 17
= 9582 9173
imp 9583 89
all 9584
imp 9585 89
= 8391 17
imp 9587 89
all 9588
+ 576 112
+ 7845 127
= 9590 9591
imp 9592 89
all 9593
imp 9594 89
* 8 7809
+ 9596 112
= 9582 9597
spec 9593 8 1436
* 18 7840
+ 9600 127
= 4419 9601
* 5 7809
+ 9603 112
= 1 576
refl 569
law 9606
subst 9605 569 9604 1436 9607
* 17 7840
+ 9609 127
+ 9610 1
= 9611 9601
* 7840 5
= 1 9613
refl 8391
law 9615
subst 9614 8391 17 1436 9616
subst 4866 17 8391 9617 4874
+ 9610 9613
= 9619 1
* 127 252
* 1 9621
* 5 9621
+ 253 112
+ 9623 9624
+ 5 9625
+ 3053 9626
+ 9622 9627
+ 1 9628
= 1 9601
= 9601 1
+ 9623 253
+ 5 9632
+ 3053 9633
+ 9622 9634
+ 1 9635
+ 9636 112
* 252 569
* 5 9638
* 17 9638
+ 9640 4864
+ 17 9641
+ 894 9642
+ 9639 9643
+ 5 9644
+ 9645 127
= 9646 1
+ 9635 112
+ 1 9648
+ 9644 127
+ 5 9650
= 9651 8
= 9650 1
+ 9634 112
+ 9622 9654
+ 9643 127
+ 9639 9656
+ 9639 1
= 9657 9658
= 9656 1
+ 9633 112
+ 3053 9661
+ 9642 127
+ 894 9663
+ 894 1
= 9664 9665
= 9663 1
+ 9632 112
+ 5 9668
+ 9641 127
+ 17 9670
= 9671 25
+ 9641 1
+ 4864 1
+ 9640 9674
= 9673 9675
* 569 576
* 112 9677
+ 9678 5
+ 9679 1
+ 9678 8
= 9680 9681
all 9682
spec 23 9623 1436
spec 9683 253 9684
spec 9676 112 9685
refl 9669
law 9687
subst 9672 9668 9625 9686 9688
+ 9642 1
+ 17 9673
= 9690 9691
+ 112 8
= 159 9693
all 9694
spec 23 5 1436
spec 9695 9632 9696
spec 9692 112 9697
subst 9667 9669 9626 9689 9698
refl 9662
law 9700
subst 9666 9661 9626 9699 9701
+ 9643 1
+ 894 9690
= 9703 9704
* 17 576
+ 9706 5
+ 9707 1
+ 9706 8
= 9708 9709
all 9710
spec 23 3053 1436
spec 9711 9633 9712
spec 9705 112 9713
subst 9660 9662 9627 9702 9714
refl 9655
law 9716
subst 9659 9654 9627 9715 9717
+ 9644 1
+ 9639 9703
= 9719 9720
* 17 9677
+ 9722 5
+ 9723 1
+ 9722 8
= 9724 9725
all 9726
spec 23 9622 1436
spec 9727 9634 9728
spec 9721 112 9729
subst 9653 9655 9628 9718 9730
refl 9649
law 9732
subst 9652 9648 9628 9731 9733
+ 9645 1
+ 5 9719
= 9735 9736
spec 23 1 1436
spec 22 9635 9738
spec 9737 112 9739
subst 9647 9649 9629 9734 9740
= 9601 5801
= 9600 1
+ 9621 252
+ 51 9744
* 13 9745
+ 5 17
+ 9638 569
+ 51 9748
* 9747 9749
= 9750 1
+ 9622 3053
+ 1 9752
+ 9753 9633
+ 9639 894
+ 5 9755
+ 9756 9642
= 9757 1
+ 9752 9633
+ 1 9759
+ 9755 9642
+ 5 9761
= 9762 8
+ 9755 1
+ 9639 9665
= 9764 9765
spec 9727 3053 9728
spec 9766 9633 9767
refl 9760
law 9769
subst 9763 9759 9635 9768 9770
+ 9756 1
+ 5 9764
= 9772 9773
spec 22 9752 9738
spec 9774 9633 9775
subst 9758 9760 9636 9771 9776
* 1 9745
* 5 9745
+ 9778 9779
* 5 9749
* 17 9749
+ 9781 9782
= 9783 1
+ 9753 9779
+ 9756 9782
= 9786 9772
= 9782 1
* 5 51
* 5 9744
+ 9789 9790
* 17 51
* 17 9748
+ 9792 9793
= 9794 1
+ 5 9790
+ 17 9793
= 9797 25
+ 9638 1
* 17 9799
+ 9640 70
= 9800 9801
* 112 8
+ 148 311
= 9803 9804
all 9805
spec 74 5 1436
spec 9806 9621 9807
spec 9802 252 9808
refl 9796
law 9810
subst 9798 9790 9632 9809 9811
+ 1 9793
= 9794 9813
refl 9791
law 9815
subst 9814 9789 5 4103 9816
subst 9795 9796 9633 9812 9817
* 17 289
+ 9792 70
= 9819 9820
spec 9806 51 9807
spec 9821 9744 9822
subst 9788 9791 9633 9818 9823
refl 9785
law 9825
subst 9787 9779 9633 9824 9826
+ 1 9782
= 9783 9828
= 9781 1
* 1 9744
+ 52 9831
* 5 9748
+ 9789 9833
= 9834 1
+ 1 9831
+ 5 9833
= 9837 8
* 5 9799
+ 9639 59
= 9839 9840
spec 74 1 1436
spec 73 9621 9842
spec 9841 252 9843
refl 9836
law 9845
subst 9838 9831 9752 9844 9846
+ 1 9833
= 9834 9848
spec 53 1 1436
refl 9832
law 9851
subst 9849 52 1 9850 9852
subst 9835 9836 9753 9847 9853
* 5 289
+ 9789 59
= 9855 9856
spec 73 51 9842
spec 9857 9744 9858
subst 9830 9832 9753 9854 9859
refl 9780
law 9861
subst 9829 9778 9753 9860 9862
subst 9784 9785 9754 9827 9863
* 9747 1
+ 59 70
= 9865 9866
spec 80 1 1436
spec 79 5 9868
spec 9867 9745 9869
subst 9751 9780 9754 9864 9870
subst 9751 9754 9636 9777 9871
* 13 7809
* 9747 7840
= 9874 9865
= 7840 1
+ 9744 51
+ 9748 51
= 9878 1
+ 51 252
+ 9621 9880
+ 9638 289
+ 51 9799
= 9882 9883
+ 9677 8
+ 9677 1
+ 5 9886
= 9885 9887
all 9888
spec 34 9621 1436
spec 9889 51 9890
spec 9884 252 9891
+ 9621 4461
+ 569 51
+ 9638 9894
= 9895 9799
+ 1 569
= 1491 9897
spec 15 252 1436
spec 9898 51 9899
refl 9893
law 9901
subst 9896 4461 9880 9900 9902
+ 9748 1
+ 9638 1491
= 9904 9905
+ 9677 5
+ 9907 1
= 9908 9885
all 9909
spec 23 9621 1436
spec 9910 252 9911
spec 9906 51 9912
subst 9879 9893 9881 9903 9913
subst 9879 9881 9745 9892 9914
s 9744
= 1 9878
+ 9744 0
s 9918
+ 9748 0
s 9920
= 9921 193
add0 9744
law 9923
refl 9919
law 9925
subst 9922 9918 9744 9924 9926
addS 9744 0
law 9928
subst 9879 9919 9916 9927 9929
refl 9877
law 9931
subst 9917 9877 9916 9930 9932
= 7840 193
= 7839 1
* 4447 252
* 9880 569
= 9937 1
+ 252 9621
spec 9898 9621 9899
+ 9270 9621
* 51 569
+ 9942 9638
+ 1 9638
= 9943 9944
spec 56 252 1436
refl 9941
law 9947
subst 9945 9270 252 9946 9948
* 9880 1
+ 55 1317
= 9950 9951
spec 5794 127 5795
spec 9952 252 9953
subst 9938 9941 9939 9949 9954
subst 9938 9939 9744 9940 9955
= 7839 4194
= 620 1
= 1 4461
= 4461 1
= 4014 193
add0 127
law 9962
refl 5808
law 9964
subst 9961 5807 127 9963 9965
addS 127 0
law 9967
subst 9960 5808 618 9966 9968
refl 4459
law 9970
subst 9959 4459 618 9969 9971
subst 9958 4459 4447 4464 9972
refl 7808
law 9974
subst 9957 618 4447 9973 9975
subst 9935 9936 9744 9956 9976
refl 7809
law 9978
subst 9934 7808 9744 9977 9979
subst 9876 9916 9877 9933 9980
subst 9876 9877 9745 9915 9981
refl 9873
law 9983
subst 9875 7809 9745 9982 9984
= 9600 7845
spec 2901 1 2902
refl 9596
law 9988
subst 9986 8 13 9987 9989
subst 9743 9873 9746 9985 9990
subst 9743 9746 9636 9872 9991
refl 9597
law 9993
subst 9742 9596 9636 9992 9994
subst 9631 9637 9629 9741 9995
subst 9630 9597 9629 9996 9994
+ 9626 9753
+ 4864 127
+ 9640 9999
+ 17 10000
+ 10001 9756
= 10002 1
+ 3053 9625
+ 9622 10004
+ 1 10005
+ 5 10006
+ 894 10000
+ 9639 10008
+ 5 10009
+ 17 10010
= 10011 1
+ 5 10005
+ 1 10013
+ 17 10009
+ 5 10015
= 10016 8
= 10015 1
+ 5 10004
+ 9622 10019
+ 17 10008
+ 9639 10021
= 10022 9658
+ 17 9665
+ 894 25
= 10024 10025
+ 5 113
= 9693 10027
all 10028
spec 34 5 1436
spec 10029 3053 10030
spec 10026 9625 10031
refl 10020
law 10033
subst 10023 10019 9627 10032 10034
+ 17 9658
+ 9639 25
= 10036 10037
spec 10029 9622 10030
spec 10038 10004 10039
subst 10018 10020 9628 10035 10040
refl 10014
law 10042
subst 10017 10013 9628 10041 10043
spec 10029 1 10030
spec 32 10005 10045
subst 10012 10014 9629 10044 10046
+ 9625 9753
+ 5 10048
+ 10000 9756
+ 17 10050
= 10051 25
= 10050 1
+ 3053 9624
+ 9622 10054
+ 1 10055
+ 9623 10056
+ 894 9999
+ 9639 10058
+ 5 10059
+ 9640 10060
= 10061 1
+ 9623 10055
+ 1 10063
+ 9640 10059
+ 5 10065
= 10066 8
= 10065 1
+ 9623 10054
+ 9622 10069
+ 9640 10058
+ 9639 10071
= 10072 9658
+ 9640 9665
+ 9640 1
+ 894 10075
= 10074 10076
+ 9678 1
+ 5 10078
= 9681 10079
all 10080
spec 34 9623 1436
spec 10081 3053 10082
spec 10077 9624 10083
refl 10070
law 10085
subst 10073 10069 10004 10084 10086
+ 9640 9658
+ 9639 10075
= 10088 10089
spec 10081 9622 10082
spec 10090 10054 10091
subst 10068 10070 10005 10087 10092
refl 10064
law 10094
subst 10067 10063 10005 10093 10095
+ 9640 8
+ 5 10075
= 10097 10098
spec 10081 1 10082
spec 10099 10055 10100
subst 10062 10064 10006 10096 10101
+ 9624 9753
+ 9623 10103
+ 9999 9756
+ 9640 10105
= 10106 10075
= 10105 1
+ 3053 112
+ 9622 10109
+ 1 10110
+ 253 10111
+ 894 127
+ 9639 10113
+ 5 10114
+ 4864 10115
= 10116 1
+ 253 10110
+ 1 10118
+ 4864 10114
+ 5 10120
= 10121 8
= 10120 1
+ 253 10109
+ 9622 10124
+ 4864 10113
+ 9639 10126
= 10127 9658
+ 4864 9665
+ 894 9674
= 10129 10130
+ 6056 8
+ 6056 1
+ 5 10133
= 10132 10134
all 10135
spec 34 253 1436
spec 10136 3053 10137
spec 10131 112 10138
refl 10125
law 10140
subst 10128 10124 10054 10139 10141
+ 4864 9658
+ 9639 9674
= 10143 10144
spec 10136 9622 10137
spec 10145 10109 10146
subst 10123 10125 10055 10142 10147
refl 10119
law 10149
subst 10122 10118 10055 10148 10150
+ 4864 8
+ 5 9674
= 10152 10153
spec 10136 1 10137
spec 10154 10110 10155
subst 10117 10119 10056 10151 10156
+ 112 9753
+ 253 10158
+ 127 9756
+ 4864 10160
= 10161 9674
= 10160 1
+ 112 9752
+ 1 10164
+ 127 9755
+ 5 10166
= 10167 8
= 10166 1
+ 112 3053
+ 9622 10170
+ 127 894
+ 9639 10172
= 10173 9658
spec 5802 3053 5803
refl 10171
law 10176
subst 10174 10170 10109 10175 10177
+ 127 9658
+ 9639 128
= 10179 10180
+ 252 8
+ 5 1255
= 10182 10183
all 10184
spec 34 112 1436
spec 10185 9622 10186
spec 10181 3053 10187
subst 10169 10171 10110 10178 10188
refl 10165
law 10190
subst 10168 10164 10110 10189 10191
spec 10185 1 10186
spec 4454 9752 10193
subst 10163 10165 10111 10192 10194
refl 10159
law 10196
subst 10162 10158 10111 10195 10197
+ 9999 1
+ 4864 128
= 10199 10200
+ 6056 5
+ 10202 1
= 10203 10132
all 10204
spec 23 253 1436
spec 10205 112 10206
spec 10201 9753 10207
subst 10108 10159 10112 10198 10208
subst 10108 10112 10056 10157 10209
refl 10104
law 10211
subst 10107 10103 10056 10210 10212
+ 10000 1
+ 9640 10199
= 10214 10215
spec 9683 9624 9684
spec 10216 9753 10217
subst 10053 10104 10057 10213 10218
subst 10053 10057 10006 10102 10219
refl 10049
law 10221
subst 10052 10048 10006 10220 10222
+ 10001 1
+ 17 10214
= 10224 10225
spec 9695 9625 9696
spec 10226 9753 10227
subst 10003 10049 10007 10223 10228
subst 10003 10007 9629 10047 10229
+ 9626 8391
+ 10001 9613
= 10232 10224
= 9613 1
* 9745 1
* 9749 5
= 10236 1
* 9744 1
+ 55 10238
* 9748 5
+ 218 10240
= 10241 1
+ 1 10238
+ 5 10240
= 10244 8
= 10240 1
* 9621 1
+ 10247 1317
* 9638 5
+ 10249 2979
= 10250 1
+ 9622 1317
+ 9639 2979
= 10253 9658
= 1537 4194
spec 66 252 1436
spec 10255 1 10256
refl 10252
law 10258
subst 10254 1317 3053 10257 10259
+ 1 2979
= 10250 10261
= 10249 1
* 127 3053
* 252 894
= 10265 1
* 4325 252
* 253 1
* 5 1317
= 10268 10269
spec 85 127 4321
spec 10270 252 10271
* 1360 252
* 4336 569
= 10274 4194
spec 3054 1 3055
refl 10273
law 10277
subst 10275 1360 4325 10276 10278
= 1 10274
* 2979 1
* 569 59
= 10281 10282
all 10283
spec 86 127 1436
spec 10284 1 10285
spec 4339 252 10286
subst 10280 10273 10264 10287 10278
subst 10266 10273 10267 10279 10288
subst 10266 10267 9622 10272 10289
* 127 1317
* 252 2979
= 10292 1317
refl 10291
law 10294
subst 10293 1317 3053 10257 10295
* 9638 1
* 252 1537
= 10297 10298
spec 10284 252 10285
spec 10299 1 10300
subst 10263 10291 10264 10296 10301
subst 10263 10264 9622 10290 10302
refl 10248
law 10304
subst 10262 10247 9622 10303 10305
subst 10251 10252 9752 10260 10306
* 9748 1
+ 10297 1537
= 10308 10309
* 9907 1
* 9677 1
+ 10312 59
= 10311 10313
all 10314
spec 80 9621 1436
spec 10315 252 10316
spec 10310 1 10317
subst 10246 10248 9752 10307 10318
refl 10243
law 10320
subst 10245 10238 9752 10319 10321
+ 1 10240
= 10241 10323
spec 56 1 1436
refl 10239
law 10326
subst 10324 55 1 10325 10327
subst 10242 10243 9753 10322 10328
* 9749 1
+ 55 10308
= 10330 10331
spec 5794 9744 5795
spec 10332 1 10333
subst 10237 10239 9753 10329 10334
= 9613 64
subst 10336 7809 9745 9982 9616
subst 10234 10235 9753 10335 10337
refl 10231
law 10339
subst 10233 8391 9753 10338 10340
+ 1 9613
= 9619 10342
= 9610 1
= 9610 5801
= 9609 1
= 9609 70
refl 9603
law 10348
subst 10347 7809 9745 9982 10349
subst 10346 9779 9633 9824 10350
refl 9604
law 10352
subst 10345 9603 9633 10351 10353
subst 10344 9661 9626 9699 10354
+ 9604 8391
refl 10356
law 10357
subst 10343 9604 9626 10355 10358
subst 9620 10231 9998 10341 10359
subst 9620 9998 9629 10230 10360
subst 9620 9629 9597 9997 10361
subst 9612 8391 17 9618 10362
subst 9602 9604 569 9608 10363
mp 9598 9599 10364
intro 10365
mp 9595 1436 10366
intro 10367
gen 10368
mp 9589 1436 10369
intro 10370
dne 10371
mp 9586 1436 10372
intro 10373
gen 10374
mp 522 9581 10375
intro 10376
dne 10377
mp 536 9575 10378
intro 10379
intro 10380
intro 10381
gen 10382
gen 10383
gen 10384
gen 10385
gen 10386
mp 546 9568 10387
intro 10388
+ 4010 17
* 723 10390
+ 112 10391
= 10392 1
* 1 5620
* 17 112
* 1 10395
* 112 112
* 17 10397
* 1 10398
+ 17 10395
+ 5 10400
+ 10399 10401
+ 10396 10402
+ 10394 10403
+ 64 10404
* 5 10390
+ 10406 112
* 10407 618
+ 10408 17
= 1 10409
= 10409 1
+ 10399 10400
+ 10396 10412
+ 10394 10413
+ 64 10414
+ 10415 5
* 5 5625
* 112 127
* 5 10418
* 127 127
* 112 10420
* 5 10421
+ 112 10418
+ 10422 10423
+ 10419 10424
+ 10417 10425
+ 2362 10426
+ 10427 17
= 10428 1
+ 10414 5
+ 64 10430
+ 10426 17
+ 2362 10432
+ 2362 1
= 10433 10434
= 10432 1
+ 10413 5
+ 10394 10437
+ 10425 17
+ 10417 10439
+ 10417 1
= 10440 10441
= 10439 1
+ 10412 5
+ 10396 10444
+ 10424 17
+ 10419 10446
+ 10419 1
= 10447 10448
= 10446 1
+ 10400 5
+ 10399 10451
+ 10423 17
+ 10422 10453
+ 10422 1
= 10454 10455
= 10453 1
+ 5 10395
+ 17 10458
+ 112 25
+ 17 113
= 10460 10461
spec 4455 5 4456
spec 10462 10395 10463
+ 10395 5
+ 17 10465
+ 10418 17
+ 112 10467
= 10468 113
+ 10418 1
+ 1 10418
= 10470 10471
spec 15 10395 1436
spec 10472 5 10473
refl 10466
law 10475
subst 10469 10465 10458 10474 10476
+ 10423 1
+ 112 10470
= 10478 10479
spec 4474 10395 4475
spec 10480 5 10481
subst 10457 10466 10459 10477 10482
subst 10457 10459 10401 10464 10483
refl 10452
law 10485
subst 10456 10451 10401 10484 10486
+ 10424 1
+ 10422 10478
= 10488 10489
* 252 252
* 127 10491
* 17 10492
+ 10493 5
+ 10494 1
+ 10493 8
= 10495 10496
all 10497
spec 23 10399 1436
spec 10498 10400 10499
spec 10490 5 10500
subst 10450 10452 10402 10487 10501
refl 10445
law 10503
subst 10449 10444 10402 10502 10504
+ 10425 1
+ 10419 10488
= 10506 10507
* 17 9621
+ 10509 5
+ 10510 1
+ 10509 8
= 10511 10512
all 10513
spec 23 10396 1436
spec 10514 10412 10515
spec 10508 5 10516
subst 10443 10445 10403 10505 10517
refl 10438
law 10519
subst 10442 10437 10403 10518 10520
+ 10426 1
+ 10417 10506
= 10522 10523
* 17 854
+ 10525 5
+ 10526 1
+ 10525 8
= 10527 10528
all 10529
spec 23 10394 1436
spec 10530 10413 10531
spec 10524 5 10532
subst 10436 10438 10404 10521 10533
refl 10431
law 10535
subst 10435 10430 10404 10534 10536
+ 10427 1
+ 2362 10522
= 10538 10539
+ 10465 1
+ 10395 8
= 10541 10542
all 10543
spec 23 64 1436
spec 10544 10414 10545
spec 10540 5 10546
subst 10429 10431 10405 10537 10547
= 10409 42
= 10408 1
+ 10396 17
+ 64 10551
* 10552 4393
+ 10419 112
+ 2362 10554
* 10555 4447
= 10556 1
+ 64 10394
+ 10558 10413
+ 2362 10417
+ 10560 1
+ 2362 10441
= 10561 10562
spec 10544 10394 10545
spec 10563 10413 10564
* 64 4393
* 10551 4393
+ 10566 10567
* 2362 4447
* 10554 4447
+ 10569 10570
= 10571 1
+ 10558 10567
+ 10560 10570
= 10574 10561
= 10570 1
+ 10396 10399
+ 10577 10400
+ 10419 10422
+ 10579 1
+ 10419 10455
= 10580 10581
spec 10514 10399 10515
spec 10582 10400 10583
* 10396 4393
* 17 4393
+ 10585 10586
* 10419 4447
* 112 4447
+ 10588 10589
= 10590 1
+ 10577 10586
+ 10579 10589
= 10593 10580
= 10589 1
+ 9792 10395
* 112 51
+ 10597 10418
= 10598 10471
spec 53 17 1436
refl 10596
law 10601
subst 10599 9792 17 10600 10602
* 112 289
+ 10597 311
= 10604 10605
* 127 8
+ 2971 1360
= 10607 10608
all 10609
spec 74 17 1436
spec 10610 51 10611
spec 10606 112 10612
subst 10595 10596 10400 10603 10613
refl 10592
law 10615
subst 10594 10586 10400 10614 10616
+ 1 10589
= 10590 10618
= 10588 1
* 10396 51
* 10396 112
+ 10621 10622
* 10419 51
* 10419 127
+ 10624 10625
= 10626 1
+ 10396 10622
+ 10419 10625
= 10629 10448
= 10625 1
* 10395 112
* 1 10632
* 10418 127
* 5 10634
= 10635 59
* 10418 1
* 112 1360
= 10637 10638
all 4335
spec 86 17 1436
spec 10640 112 10641
spec 10639 112 10642
refl 10633
law 10644
subst 10636 10632 10398 10643 10645
* 10419 1
* 5 10637
= 10647 10648
spec 85 10395 4321
spec 10649 112 10650
subst 10631 10633 10399 10646 10651
refl 10628
law 10653
subst 10630 10622 10399 10652 10654
+ 1 10625
= 10626 10656
spec 53 10396 1436
refl 10623
law 10659
subst 10657 10621 10396 10658 10660
subst 10627 10628 10577 10655 10661
* 10419 289
+ 10624 10647
= 10663 10664
* 10509 8
* 10509 5
* 10509 1
+ 10667 10668
= 10666 10669
all 10670
spec 74 10396 1436
spec 10671 51 10672
spec 10665 112 10673
subst 10620 10623 10577 10662 10674
refl 10587
law 10676
subst 10619 10585 10577 10675 10677
subst 10591 10592 10578 10617 10678
* 10554 1
+ 10647 311
= 10680 10681
* 10510 1
+ 10668 59
= 10683 10684
all 10685
spec 80 10396 1436
spec 10686 17 10687
spec 10682 4393 10688
subst 10576 10587 10578 10679 10689
subst 10576 10578 10413 10584 10690
refl 10573
law 10692
subst 10575 10567 10413 10691 10693
+ 1 10570
= 10571 10695
= 10569 1
* 64 51
* 64 112
+ 10698 10699
* 2362 51
* 2362 127
+ 10701 10702
= 10703 1
+ 64 10699
+ 2362 10702
= 10706 10434
* 2362 1
* 5 70
= 10708 10709
spec 85 5 4321
spec 10710 112 10711
refl 10705
law 10713
subst 10707 10699 10394 10712 10714
+ 1 10702
= 10703 10716
spec 53 64 1436
refl 10700
law 10719
subst 10717 10698 64 10718 10720
subst 10704 10705 10558 10715 10721
* 2362 289
+ 10701 10708
= 10723 10724
* 10395 8
* 10395 5
* 10395 1
+ 10727 10728
= 10726 10729
all 10730
spec 74 64 1436
spec 10731 51 10732
spec 10725 112 10733
subst 10697 10700 10558 10722 10734
refl 10568
law 10736
subst 10696 10566 10558 10735 10737
subst 10572 10573 10559 10694 10738
* 10555 1
+ 10708 10680
= 10740 10741
* 10465 1
+ 10728 59
= 10743 10744
all 10745
spec 80 64 1436
spec 10746 10551 10747
spec 10742 4393 10748
subst 10557 10568 10559 10739 10749
subst 10557 10559 10415 10565 10750
* 10552 356
* 10555 618
= 10753 10740
refl 10752
law 10755
subst 10754 356 4393 5821 10756
* 1 618
= 10408 10758
= 10407 1
+ 64 10396
+ 10761 17
+ 2362 10419
+ 10763 1
+ 2362 10448
= 10764 10765
spec 10544 10396 10545
spec 10766 17 10767
= 10407 4419
= 10406 1
* 1 10458
* 5 25
+ 2362 59
= 10772 10773
spec 73 5 9842
spec 10774 10395 10775
= 10406 59
= 10390 1
= 10390 42
spec 4326 17 4327
refl 502
law 10781
subst 10779 406 10395 10780 10782
subst 10778 10465 10458 10474 10783
refl 505
law 10785
subst 10777 502 10458 10784 10786
subst 10770 10771 10761 10776 10787
refl 506
law 10789
subst 10769 505 10761 10788 10790
subst 10760 10762 10552 10768 10791
refl 507
law 10793
subst 10759 506 10552 10792 10794
subst 10550 10752 10553 10757 10795
subst 10550 10553 10415 10751 10796
refl 508
law 10798
subst 10549 507 10415 10797 10799
subst 10411 10416 10405 10548 10800
subst 10410 508 10405 10801 10799
+ 10399 10458
+ 10396 10803
+ 10394 10804
+ 64 10805
+ 17 10806
+ 17 10418
+ 10422 10808
+ 10419 10809
+ 10417 10810
+ 2362 10811
+ 112 10812
= 10813 1
+ 17 10805
+ 64 10815
+ 112 10811
+ 2362 10817
= 10818 10434
= 10817 1
+ 17 10804
+ 10394 10821
+ 112 10810
+ 10417 10823
= 10824 10441
= 10823 1
+ 17 10803
+ 10396 10827
+ 112 10809
+ 10419 10829
= 10830 10448
= 10829 1
+ 10399 10459
+ 112 10808
+ 10422 10834
= 10835 10455
refl 10833
law 10837
subst 10836 10459 10401 10464 10838
+ 112 10455
+ 10422 113
= 10840 10841
spec 4455 10399 4456
spec 10842 10458 10843
subst 10832 10833 10402 10839 10844
refl 10828
law 10846
subst 10831 10827 10402 10845 10847
+ 112 10448
+ 10419 113
= 10849 10850
spec 4455 10396 4456
spec 10851 10803 10852
subst 10826 10828 10403 10848 10853
refl 10822
law 10855
subst 10825 10821 10403 10854 10856
+ 112 10441
+ 10417 113
= 10858 10859
spec 4455 10394 4456
spec 10860 10804 10861
subst 10820 10822 10404 10857 10862
refl 10816
law 10864
subst 10819 10815 10404 10863 10865
+ 112 10434
+ 2362 113
= 10867 10868
spec 4455 64 4456
spec 10869 10805 10870
subst 10814 10816 10405 10866 10871
= 10392 113
= 10391 1
+ 1 1032
+ 51 10875
* 10876 10458
+ 5 2862
+ 51 10878
* 10879 10808
= 10880 1
+ 10394 10577
+ 64 10882
+ 10458 10883
+ 10417 10579
+ 2362 10885
+ 10808 10886
= 10887 1
+ 10399 10395
+ 10396 10889
+ 10394 10890
+ 64 10891
+ 5 10892
+ 10422 10418
+ 10419 10894
+ 10417 10895
+ 2362 10896
+ 17 10897
= 10898 1
+ 5 10891
+ 64 10900
+ 17 10896
+ 2362 10902
= 10903 10434
= 10902 1
+ 5 10890
+ 10394 10906
+ 17 10895
+ 10417 10908
= 10909 10441
= 10908 1
+ 5 10889
+ 10396 10912
+ 17 10894
+ 10419 10914
= 10915 10448
+ 17 10455
+ 10422 25
= 10917 10918
spec 10029 10399 10030
spec 10919 10395 10920
refl 10913
law 10922
subst 10916 10912 10803 10921 10923
+ 17 10448
+ 10419 25
= 10925 10926
spec 10029 10396 10030
spec 10927 10889 10928
subst 10911 10913 10804 10924 10929
refl 10907
law 10931
subst 10910 10906 10804 10930 10932
+ 17 10441
+ 10417 25
= 10934 10935
spec 10029 10394 10030
spec 10936 10890 10937
subst 10905 10907 10805 10933 10938
refl 10901
law 10940
subst 10904 10900 10805 10939 10941
+ 17 10434
+ 2362 25
= 10943 10944
spec 10029 64 10030
spec 10945 10891 10946
subst 10899 10901 10806 10942 10947
+ 10395 10883
+ 5 10949
+ 10418 10886
+ 17 10951
= 10952 25
= 10951 1
+ 10395 10882
+ 64 10955
+ 10418 10885
+ 2362 10957
= 10958 10434
= 10957 1
+ 10395 10577
+ 10394 10961
+ 10418 10579
+ 10417 10963
= 10964 10441
= 10963 1
+ 10395 10399
+ 10396 10967
+ 10418 10422
+ 10419 10969
= 10970 10448
spec 10472 10399 10473
refl 10968
law 10973
subst 10971 10967 10889 10972 10974
+ 10418 10448
+ 10419 10470
= 10976 10977
+ 9621 8
+ 9621 1
+ 5 10980
= 10979 10981
all 10982
spec 34 10395 1436
spec 10983 10396 10984
spec 10978 10399 10985
subst 10966 10968 10890 10975 10986
refl 10962
law 10988
subst 10965 10961 10890 10987 10989
+ 10418 10441
+ 10417 10470
= 10991 10992
spec 10983 10394 10984
spec 10993 10577 10994
subst 10960 10962 10891 10990 10995
refl 10956
law 10997
subst 10959 10955 10891 10996 10998
+ 10418 10434
+ 2362 10470
= 11000 11001
spec 10983 64 10984
spec 11002 10882 11003
subst 10954 10956 10892 10999 11004
refl 10950
law 11006
subst 10953 10949 10892 11005 11007
+ 10808 1
+ 17 10470
= 11009 11010
spec 9695 10395 9696
spec 11011 10883 11012
subst 10888 10950 10893 11008 11013
subst 10888 10893 10806 10948 11014
* 51 10458
* 10875 10458
+ 11016 11017
* 51 10808
* 10878 10808
+ 11019 11020
= 11021 1
+ 10458 11017
+ 10808 11020
= 11024 11009
= 11020 1
+ 10394 10399
+ 10761 11027
+ 10417 10422
+ 10763 11029
= 11030 1
+ 10396 11027
+ 64 11032
+ 10419 11029
+ 2362 11034
= 11035 10434
+ 10419 10441
+ 10417 10448
= 11037 11038
+ 10509 1
+ 5 11040
= 10512 11041
all 11042
spec 34 10396 1436
spec 11043 10394 11044
spec 11039 10399 11045
refl 11033
law 11047
subst 11036 11032 10882 11046 11048
spec 10766 11027 10767
subst 11031 11033 10883 11049 11050
* 1032 10458
+ 10771 11052
* 5 10808
* 2862 10808
+ 11054 11055
= 11056 1
+ 10761 11052
+ 10763 11055
= 11059 10764
= 11055 1
* 1032 5
* 1032 10395
+ 11062 11063
* 2862 17
* 2862 10418
+ 11065 11066
= 11067 1
+ 10394 11063
+ 10417 11066
= 11070 10441
= 11066 1
* 112 10395
* 1 11073
* 127 10418
* 5 11075
= 11076 59
= 11075 1
* 406 112
* 4010 127
= 11080 4325
refl 11079
law 11082
subst 11081 406 10395 10780 11083
= 1 11080
* 4010 1
* 127 311
= 11086 11087
spec 4340 17 4341
spec 11088 112 11089
subst 11085 11079 11073 11090 11083
subst 11078 11079 10632 11084 11091
subst 11078 10632 10398 10643 11092
refl 11074
law 11094
subst 11077 11073 10398 11093 11095
spec 4320 10395 4322
subst 11072 11074 10399 11096 11097
refl 11069
law 11099
subst 11071 11063 10399 11098 11100
+ 1 11066
= 11067 11102
= 11065 1
* 1 148
* 5 146
= 11106 59
refl 11105
law 11108
subst 11107 148 5620 5633 11109
spec 4320 5 4322
subst 11104 11105 10394 11110 11111
refl 11064
law 11113
subst 11103 11062 10394 11112 11114
subst 11068 11069 11027 11101 11115
* 2862 25
+ 11065 4318
= 11117 11118
* 2839 8
* 2839 5
* 2839 1
+ 11121 11122
= 11120 11123
all 11124
spec 74 1032 1436
spec 11125 5 11126
spec 11119 10395 11127
subst 11061 11064 11027 11116 11128
refl 11058
law 11130
subst 11060 11052 11027 11129 11131
+ 1 11055
= 11056 11133
refl 11053
law 11135
subst 11134 10771 10761 10776 11136
subst 11057 11058 11028 11132 11137
* 10878 1
+ 59 4318
= 11139 11140
spec 79 1032 9868
spec 11141 10458 11142
subst 11026 11053 11028 11138 11143
subst 11026 11028 10883 11051 11144
refl 11023
law 11146
subst 11025 11017 10883 11145 11147
+ 1 11020
= 11021 11149
= 11019 1
* 51 10395
+ 218 11152
* 51 10418
+ 2866 11154
= 11155 1
+ 5 11152
+ 17 11154
= 11158 25
spec 56 10395 1436
refl 11157
law 11161
subst 11159 11152 10395 11160 11162
+ 1 11154
= 11155 11164
refl 11153
law 11166
subst 11165 218 5 2924 11167
subst 11156 11157 10458 11163 11168
* 51 25
+ 2866 55
= 11170 11171
* 51 8
+ 218 55
= 11173 11174
all 11175
spec 74 51 1436
spec 11176 5 11177
spec 11172 10395 11178
subst 11151 11153 10458 11169 11179
refl 11018
law 11181
subst 11150 11016 10458 11180 11182
subst 11022 11023 10884 11148 11183
* 10879 1
+ 55 11139
= 11185 11186
spec 5794 10875 5795
spec 11187 10458 11188
subst 10881 11018 10884 11184 11189
subst 10881 10884 10806 11015 11190
* 10876 502
* 10879 10390
= 11193 11185
refl 11192
law 11195
subst 11194 502 10458 10784 11196
* 1 10390
= 10391 11198
= 723 1
+ 10875 51
+ 10878 51
= 11202 1
+ 51 1032
+ 1 11204
+ 5 289
+ 51 8
= 11206 11207
spec 34 1 1436
spec 33 51 11209
spec 11208 1032 11210
+ 1032 51
+ 1 11212
+ 2862 51
+ 5 11214
= 11215 8
+ 2862 1
+ 1 2862
= 11217 11218
spec 15 1032 1436
spec 11219 51 11220
refl 11213
law 11222
subst 11216 11212 11204 11221 11223
+ 10878 1
+ 5 11217
= 11225 11226
spec 22 1032 9738
spec 11227 51 11228
subst 11203 11213 11205 11224 11229
subst 11203 11205 10876 11211 11230
s 10875
= 1 11202
+ 10875 0
s 11234
+ 10878 0
s 11236
= 11237 193
add0 10875
law 11239
refl 11235
law 11241
subst 11238 11234 10875 11240 11242
addS 10875 0
law 11244
subst 11203 11235 11232 11243 11245
refl 11201
law 11247
subst 11233 11201 11232 11246 11248
= 723 193
= 625 1
* 4393 1
* 4447 5
= 11253 1
+ 55 311
+ 218 2971
= 11256 1
+ 1 311
+ 5 2971
= 11259 8
refl 11258
law 11261
subst 11260 311 1032 4328 11262
+ 1 2971
= 11256 11264
refl 11255
law 11266
subst 11265 55 1 10325 11267
subst 11257 11258 10875 11263 11268
spec 5790 1 5796
subst 11254 11255 10875 11269 11270
= 625 64
refl 361
law 11273
subst 11272 356 4393 5821 11274
subst 11251 11252 10875 11271 11275
refl 501
law 11277
subst 11250 361 10875 11276 11278
subst 11200 11232 11201 11249 11279
subst 11200 11201 10876 11231 11280
refl 503
law 11282
subst 11199 501 10876 11281 11283
subst 10874 11192 10877 11197 11284
subst 10874 10877 10806 11191 11285
refl 504
law 11287
subst 10873 503 10806 11286 11288
subst 10393 10807 10405 10872 11289
subst 10393 10405 508 10802 11290
gen 11291
gen 11292
gen 11293
gen 11294
mp 513 10389 11295
intro 11296
imp 480 9145
all 11298
imp 11299 89
all 11300
imp 11301 89
imp 204 11302
all 11303
spec 11303 1 1436
spec 92 1 1436
mp 92 11305 11306
intro 11307
imp 360 9145
all 11309
imp 11310 89
all 11311
imp 11312 89
imp 436 11313
imp 11303 11314
all 11315
= 7 0
imp 11317 89
all 11318
imp 11319 89
imp 11320 491
all 11321
imp 11322 89
all 11323
imp 11324 89
imp 97 11325
ind 11303
* 6 112
s 11328
* 11329 1
* 238 0
s 11331
= 11330 11332
imp 11333 89
all 11334
imp 11335 89
imp 11320 11336
all 11337
spec 11323 0 1436
spec 181 1 1436
imp 97 186
imp 236 11341
= 722 17
imp 11343 89
all 11344
imp 11345 89
imp 108 1784
imp 11346 11347
all 11348
spec 125 193 1436
spec 11349 0 11350
spec 11342 1 11351
mp 11320 11352 1436
mp 97 11353 4999
mp 180 11340 11354
intro 11355
dne 11356
intro 11357
gen 11358
mp 11338 11339 11359
intro 11360
intro 11361
mp 11326 11327 11362
mp 436 1447 1436
mp 204 1436 11364
= 7 618
imp 11366 89
all 11367
imp 11368 89
* 7840 17
s 11370
= 9155 11371
imp 11372 89
all 11373
imp 11374 89
imp 11369 11375
all 11376
imp 11377 89
all 11378
imp 11379 89
* 441 5
= 11381 9367
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
= 113 112
imp 11388 89
all 11389
imp 11390 89
* 571 5
= 11392 9378
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 2199 11399
imp 9306 11400
imp 7838 11401
imp 1223 11402
imp 7402 7884
imp 302 11404
all 11405
* 742 5
s 9403
= 11407 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 436 11415
imp 7965 11416
imp 11406 11417
imp 3091 11418
all 11419
= 59 747
imp 11421 89
all 11422
imp 11423 89
imp 421 11424
imp 302 11425
all 11426
* 775 5
* 7108 1
s 11429
= 11428 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 436 11437
imp 432 11438
imp 11427 11439
imp 3130 11440
all 11441
all 11442
spec 457 112 1436
spec 11443 17 11444
spec 11420 17 11445
spec 11403 5 11446
mp 417 11447 1436
mp 428 11448 1436
spec 92 17 1436
mp 11391 11449 11450
mp 797 11451 1436
= 7 620
imp 11453 89
all 11454
imp 11455 89
* 9508 17
s 11457
= 9536 11458
imp 11459 89
all 11460
imp 11461 89
imp 11456 11462
all 11463
imp 11464 89
all 11465
imp 11466 89
= 7 846
imp 11468 89
all 11469
imp 11470 89
* 8108 1
* 8139 17
s 11473
= 11472 11474
imp 11475 89
all 11476
imp 11477 89
imp 11471 11478
all 11479
imp 11480 89
all 11481
imp 11482 89
* 127 11458
+ 11484 17
* 9508 11485
s 11486
= 9536 11487
imp 11488 89
all 11489
imp 11490 89
imp 11456 11491
all 11492
* 17 9367
+ 11494 1
spec 11481 11495 1436
* 775 1
= 11497 5
imp 11498 89
all 11499
imp 11500 89
s 9613
* 9204 11502
* 112 11502
+ 11504 5
* 7840 11505
s 11506
= 1 11487
* 9508 1
s 11509
* 127 11510
+ 11511 1
* 9508 11512
s 11513
* 9510 11510
= 11514 11515
* 8139 1
s 11517
* 5 11518
+ 11519 1
* 8139 11520
s 11521
* 8139 5
s 11523
* 11524 11518
= 11522 11525
all 11526
spec 468 7840 1436
spec 11527 112 11528
spec 11516 5 11529
refl 11507
law 11531
subst 11508 11507 11503 11530 11532
= 1 127
imp 11534 89
* 9510 11458
= 9536 11536
imp 11537 89
all 11538
imp 11539 89
* 8139 252
s 11541
= 11497 11542
imp 11543 89
all 11544
imp 11545 89
* 11542 5
= 11497 11547
imp 11548 89
all 11549
imp 11550 89
imp 11546 11551
= 9460 17
imp 11553 89
all 11554
imp 11555 89
= 9460 69
imp 11557 89
all 11558
imp 11559 89
imp 11556 11560
all 11561
* 193 569
s 11563
spec 322 11564 1436
spec 11562 9204 11565
spec 11552 11502 11566
= 7 252
imp 11568 89
all 11569
imp 11570 89
= 11472 11542
imp 11572 89
all 11573
imp 11574 89
imp 1837 11575
spec 11576 1 1436
spec 209 127 9094
spec 325 1 1436
spec 324 127 11579
mp 11456 11580 1436
mp 7251 11578 11581
mp 11535 11582 1436
mp 11571 11577 11583
mp 9540 11567 11584
mp 11540 1436 11585
intro 11586
* 8139 112
s 11588
* 11542 11589
= 11472 11590
imp 11591 89
all 11592
imp 11593 89
subst 1568 1 127 1436 2564
* 846 747
s 11596
* 11597 1
= 11598 5
imp 11599 89
all 11600
imp 11601 89
* 11502 9204
= 1 11536
* 9510 1
* 1 9510
= 11605 11606
spec 66 9204 1436
spec 11607 11502 11608
refl 11503
law 11610
subst 11604 11503 11603 11609 11611
* 7078 1
= 11613 11458
imp 11614 89
all 11615
imp 11616 89
= 11598 11589
imp 11618 89
all 11619
imp 11620 89
* 11589 5
= 11598 11622
imp 11623 89
all 11624
imp 11625 89
imp 11621 11626
* 1860 780
s 11628
* 11629 1
= 11630 17
imp 11631 89
all 11632
imp 11633 89
= 11630 69
imp 11635 89
all 11636
imp 11637 89
imp 11634 11638
all 11639
spec 322 7049 1436
spec 11640 11502 11641
spec 11627 9204 11642
* 7049 17
= 11644 11502
spec 11615 17 1436
mp 11645 11646 1436
intro 11647
mp 11617 11643 11648
subst 11602 11603 11503 11612 11649
subst 11594 127 1 11595 11650
mp 11540 1436 11651
intro 11652
mp 11535 11587 11653
intro 11654
dne 11655
subst 11501 11503 11507 11533 11656
intro 11657
gen 11658
mp 11493 11496 11659
intro 11660
mp 11483 1436 11661
intro 11662
gen 11663
mp 11384 1436 11664
intro 11665
dne 11666
mp 11467 1436 11667
intro 11668
gen 11669
mp 11387 11452 11670
intro 11671
dne 11672
mp 11380 1436 11673
intro 11674
gen 11675
mp 11301 11365 11676
intro 11677
dne 11678
intro 11679
intro 11680
gen 11681
mp 11316 11363 11682
mp 11304 11308 11683
intro 11684
intro 11685
gen 11686
gen 11687
mp 500 11297 11688
intro 11689
* 17 5586
+ 11691 5
* 112 11692
s 11693
= 11694 1
* 17 17
* 5 11696
* 1 11697
+ 1308 2362
+ 11698 11699
+ 51 11700
s 406
* 11702 5586
= 1 11703
= 11703 1
+ 51 2362
+ 51 1308
* 11706 11707
+ 51 10395
* 11709 5621
= 11710 1
+ 11698 2362
+ 11707 11712
* 5 10398
+ 11714 10395
+ 5621 11715
= 11716 1
+ 1308 11712
+ 51 11718
+ 5620 11715
+ 51 11720
= 11721 289
+ 11714 1
+ 5620 11723
+ 5620 1
+ 11714 11725
= 11724 11726
+ 5625 8
+ 5 5626
= 11728 11729
all 11730
spec 34 1308 1436
spec 11731 11698 11732
spec 11727 2362 11733
refl 11719
law 11735
subst 11722 11718 11700 11734 11736
+ 5621 1
+ 51 11725
= 11738 11739
+ 2897 1
= 11741 11207
all 11742
spec 23 51 1436
spec 11743 1308 11744
spec 11740 11712 11745
subst 11717 11719 11701 11737 11746
* 51 11707
* 2362 11707
+ 11748 11749
* 51 5621
* 10395 5621
+ 11751 11752
= 11753 1
+ 11707 11749
+ 5621 11752
= 11756 11738
= 11752 1
+ 2362 11698
+ 10395 1
+ 1 10395
= 11760 11761
spec 15 2362 1436
spec 11762 11698 11763
* 2362 1308
+ 10701 11765
* 10395 51
* 10395 5620
+ 11767 11768
= 11769 1
+ 2362 11765
+ 10395 11768
= 11772 11760
= 11768 1
* 1 11696
* 5 11775
* 5 10397
* 17 11777
= 11778 1
* 64 11696
spec 10710 11696 10711
* 59 11696
* 69 10397
* 1 10397
= 11783 11784
= 70 1308
spec 66 5 1436
spec 11786 1 11787
refl 11782
law 11789
subst 11785 59 64 11788 11790
= 1 11783
* 148 1
* 112 59
= 11793 11794
all 11795
spec 86 5 1436
spec 11796 1 11797
spec 84 11696 11798
subst 11792 11782 11776 11799 11790
subst 11779 11782 11780 11791 11800
subst 11779 11780 11698 11781 11801
* 17 1308
* 5 11803
* 112 5620
* 17 11805
= 11806 70
= 11805 1
* 1308 17
* 5620 1
* 5 311
= 11810 11811
spec 85 17 4321
spec 11812 17 11813
* 70 17
* 148 112
= 11816 1032
= 311 1032
spec 66 17 1436
spec 11818 1 11819
refl 11815
law 11821
subst 11817 70 1308 11820 11822
= 1 11816
spec 10640 1 10641
spec 11795 17 11825
subst 11824 11815 11803 11826 11822
subst 11808 11815 11809 11823 11827
subst 11808 11809 11775 11814 11828
refl 11804
law 11830
subst 11807 11803 11775 11829 11831
* 17 311
= 10728 11833
spec 11796 17 11797
spec 11834 1308 11835
subst 11774 11804 11776 11832 11836
subst 11774 11776 11698 11802 11837
refl 11771
law 11839
subst 11773 11765 11698 11838 11840
+ 1 11768
= 11769 11842
spec 53 2362 1436
refl 11766
law 11845
subst 11843 10701 2362 11844 11846
subst 11770 11771 11759 11841 11847
* 10395 289
+ 11767 10728
= 11849 11850
* 10418 8
* 10418 5
+ 11853 10637
= 11852 11854
all 11855
spec 74 2362 1436
spec 11856 51 11857
spec 11851 1308 11858
subst 11758 11766 11759 11848 11859
subst 11758 11759 11712 11764 11860
refl 11755
law 11862
subst 11757 11749 11712 11861 11863
+ 1 11752
= 11753 11865
= 11751 1
* 51 51
* 51 1308
+ 11868 11869
* 51 5620
+ 11868 11871
= 11872 1
+ 51 11869
+ 51 11871
= 11875 289
spec 56 1308 1436
refl 11874
law 11878
subst 11876 11869 1308 11877 11879
+ 1 11871
= 11872 11881
spec 56 51 1436
refl 11870
law 11884
subst 11882 11868 51 11883 11885
subst 11873 11874 11707 11880 11886
* 51 289
+ 11868 55
= 11888 11889
spec 11176 51 11177
spec 11890 1308 11891
subst 11867 11870 11707 11887 11892
refl 11750
law 11894
subst 11866 11748 11707 11893 11895
subst 11754 11755 11713 11864 11896
* 11709 1
+ 55 10728
= 11898 11899
spec 5794 2362 5795
spec 11900 11707 11901
subst 11711 11750 11713 11897 11902
subst 11711 11713 11701 11747 11903
* 11706 459
* 11709 5586
= 11906 11898
= 5586 1
+ 1308 51
+ 1 5620
= 11725 11910
spec 15 1308 1436
spec 11911 51 11912
s 1308
= 1 5624
= 5624 1
+ 1308 0
s 11917
= 5644 193
add0 1308
law 11920
refl 11918
law 11922
subst 11919 11917 1308 11921 11923
addS 1308 0
law 11925
subst 11916 11918 11914 11924 11926
refl 11909
law 11928
subst 11915 11909 11914 11927 11929
= 5586 193
refl 459
law 11932
subst 11931 70 1308 11820 11933
subst 11908 11914 11909 11930 11934
subst 11908 11909 11707 11913 11935
refl 11905
law 11937
subst 11907 459 11707 11936 11938
* 1 5586
= 11703 11940
= 11702 1
+ 2362 51
spec 11762 51 11763
s 2362
+ 10395 51
= 1 11946
= 11946 1
+ 2362 0
s 11949
+ 10395 0
s 11951
= 11952 193
add0 2362
law 11954
refl 11950
law 11956
subst 11953 11949 2362 11955 11957
addS 2362 0
law 11959
subst 11948 11950 11945 11958 11960
refl 11943
law 11962
subst 11947 11943 11945 11961 11963
= 11702 193
spec 11818 5 11819
refl 464
law 11967
subst 11965 69 2362 11966 11968
subst 11942 11945 11943 11964 11969
subst 11942 11943 11706 11944 11970
refl 465
law 11972
subst 11941 464 11706 11971 11973
subst 11705 11905 11708 11939 11974
subst 11705 11708 11701 11904 11975
subst 11704 465 11701 11976 11973
+ 11700 51
+ 5620 10395
+ 11714 11979
+ 11980 51
= 11981 1
+ 51 11699
+ 11698 11983
+ 11714 289
+ 51 11723
= 11985 11986
* 17 10421
+ 11988 8
+ 11988 1
+ 5 11990
= 11989 11991
all 11992
spec 34 11698 1436
spec 11993 51 11994
spec 11987 11699 11995
+ 11699 51
+ 11698 11997
+ 11979 51
+ 11714 11999
= 12000 11723
= 11999 1
+ 1308 11706
+ 5620 289
= 12004 11739
spec 11731 51 11732
spec 12005 2362 12006
+ 1308 11943
+ 5620 11946
= 12009 11725
refl 12008
law 12011
subst 12010 11943 11706 11944 12012
+ 11979 1
+ 5620 11760
= 12014 12015
+ 5625 5
+ 12017 1
= 12018 11728
all 12019
spec 23 1308 1436
spec 12020 2362 12021
spec 12016 51 12022
subst 12002 12008 12003 12013 12023
subst 12002 12003 11983 12007 12024
refl 11998
law 12026
subst 12001 11997 11983 12025 12027
+ 11980 1
+ 11714 12014
= 12029 12030
+ 11988 5
+ 12032 1
= 12033 11989
all 12034
spec 23 11698 1436
spec 12035 11699 12036
spec 12031 51 12037
subst 11982 11998 11984 12028 12038
subst 11982 11984 11701 11996 12039
s 11700
= 1 11981
+ 11700 0
s 12043
+ 11980 0
s 12045
= 12046 193
add0 11700
law 12048
refl 12044
law 12050
subst 12047 12043 11700 12049 12051
addS 11700 0
law 12053
subst 11982 12044 12041 12052 12054
refl 11978
law 12056
subst 12042 11978 12041 12055 12057
= 11694 193
= 11693 1
* 1 2362
+ 12061 5
+ 1 12062
* 17 12063
* 5 10395
+ 12065 17
+ 5 12066
* 112 12067
= 12068 1
* 17 12062
+ 70 12070
* 112 12066
+ 148 12072
= 12073 1
+ 1308 12070
+ 5620 12072
= 12076 11725
= 12072 1
* 17 12061
+ 12079 69
* 112 12065
+ 12081 406
= 12082 1
+ 11698 69
+ 11714 406
= 12085 11723
refl 12084
law 12087
subst 12086 69 2362 11966 12088
+ 1 406
= 12082 12090
= 12081 1
* 17 2362
* 1 12093
* 5 11073
= 12095 59
= 11073 1
* 2362 17
spec 11834 17 11835
* 69 17
= 11079 1032
refl 12100
law 12102
subst 12101 69 2362 11966 12103
= 1 11079
* 406 1
* 112 70
= 12106 12107
spec 10640 5 10641
spec 12108 17 12109
subst 12105 12100 12093 12110 12103
subst 12097 12100 12098 12104 12111
subst 12097 12098 11697 12099 12112
refl 12094
law 12114
subst 12096 12093 11697 12113 12115
* 1308 2362
spec 11812 2362 11813
* 70 2362
* 148 10395
= 12120 10396
refl 12119
law 12122
subst 12121 70 1308 11820 12123
= 1 12120
spec 11795 2362 11825
subst 12125 12119 12079 12126 12123
subst 12092 12119 12117 12124 12127
subst 12092 12117 12094 12118 12128
subst 12092 12094 11698 12116 12129
refl 12080
law 12131
subst 12091 12079 11698 12130 12132
subst 12083 12084 11712 12089 12133
+ 12065 1
* 112 12135
+ 12081 311
= 12136 12137
spec 10610 12061 10611
spec 12138 5 12139
subst 12078 12080 11712 12134 12140
refl 12075
law 12142
subst 12077 12070 11712 12141 12143
+ 1 12072
= 12073 12145
refl 12071
law 12147
subst 12146 70 1308 11820 12148
subst 12074 12075 11718 12144 12149
spec 10610 1 10611
spec 9805 12062 12151
subst 12069 12071 11718 12150 12152
subst 12069 11718 11700 11734 12153
= 11693 311
= 11692 1
+ 12062 1
+ 12066 5
= 12158 1
+ 12061 13
+ 12065 8
+ 5 12135
= 12161 12162
* 17 10418
+ 12164 8
+ 12164 1
+ 5 12166
= 12165 12167
all 12168
spec 34 12061 1436
spec 12169 1 12170
spec 12163 5 12171
+ 12061 8
+ 12065 18
= 12174 12135
refl 12173
law 12176
subst 12175 8 13 9987 12177
+ 12066 1
+ 12065 25
= 12179 12180
+ 12164 5
+ 12182 1
= 12183 12165
all 12184
spec 23 12061 1436
spec 12185 5 12186
spec 12181 1 12187
subst 12159 12173 12160 12178 12188
subst 12159 12160 12063 12172 12189
= 11692 13
= 11691 1
* 5 11707
* 17 5621
= 12194 1
+ 5 12061
spec 2901 12061 2902
* 5 1308
+ 9789 12198
* 17 5620
+ 9792 12200
= 12201 1
+ 5 12198
+ 17 12200
= 12204 25
= 12200 1
* 64 17
spec 10710 17 10711
* 59 17
* 69 112
= 12210 1032
refl 12209
law 12212
subst 12211 59 64 11788 12213
= 1 12210
spec 84 17 11798
subst 12215 12209 12198 12216 12213
subst 12206 12209 12207 12214 12217
subst 12206 12207 12061 12208 12218
refl 12203
law 12220
subst 12205 12198 12061 12219 12221
+ 1 12200
= 12201 12223
refl 12199
law 12225
subst 12224 9789 5 4103 12226
subst 12202 12203 12196 12222 12227
spec 9821 1308 9822
subst 12195 12199 12196 12228 12229
subst 12195 12196 12062 12197 12230
= 11691 70
refl 460
law 12233
subst 12232 459 11707 11936 12234
subst 12192 12193 12062 12231 12235
refl 461
law 12237
subst 12191 460 12062 12236 12238
subst 12156 12157 12063 12190 12239
refl 462
law 12241
subst 12155 461 12063 12240 12242
subst 12060 12064 11700 12154 12243
refl 463
law 12245
subst 12059 462 11700 12244 12246
subst 11695 12041 11978 12058 12247
subst 11695 11978 11701 12040 12248
subst 11695 11701 465 11977 12249
gen 12250
gen 12251
gen 12252
mp 469 11690 12253
intro 12254
* 6425 5
* 7049 1
s 12257
= 12256 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
= 58 252
imp 12266 89
all 12267
spec 7837 193 1436
spec 293 1 1436
mp 293 12269 12270
= 113 127
imp 12272 89
all 12273
imp 12274 89
imp 692 186
imp 7693 12276
spec 11349 17 11350
spec 12277 112 12278
+ 193 5
= 12280 17
spec 478 5 1436
+ 6 17
= 12283 1
+ 51 13
+ 168 5
= 1 12286
= 12286 1
+ 4391 5
= 12289 1
+ 51 18
= 12291 289
refl 11207
law 12293
subst 12292 8 13 9987 12294
+ 4391 1
+ 51 25
= 12296 12297
spec 11743 5 11744
spec 12298 1 12299
subst 12290 11207 12285 12295 12300
= 12286 13
refl 7
law 12303
subst 12302 6 2897 2931 12304
subst 12288 11741 12285 12301 12305
subst 12287 7 12285 12306 12304
+ 289 5
spec 11743 1 11744
spec 11742 5 12309
= 12283 42
= 6 1
spec 15 1 1436
spec 14 51 12313
= 1 2900
= 2900 1
+ 1 0
s 12317
= 2908 193
add0 1
law 12320
refl 12318
law 12322
subst 12319 12317 1 12321 12323
addS 1 0
law 12325
subst 12316 12318 193 12324 12326
refl 5631
law 12328
subst 12315 5631 193 12327 12329
subst 12312 5631 289 12314 12330
refl 12280
law 12332
subst 12311 193 289 12331 12333
subst 12284 12308 12285 12310 12334
subst 12284 12285 7 12307 12335
subst 12284 7 17 1436 12336
mp 12281 12282 12337
intro 12338
mp 480 12279 12339
mp 12275 12340 1436
mp 2199 12271 12341
* 7986 5
s 11613
= 12343 12344
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
* 6425 1
* 6424 6424
* 6424 12353
s 12354
= 12352 12355
imp 12356 89
all 12357
= 289 6424
imp 12359 89
all 12360
imp 12361 89
spec 404 437 1436
= 289 625
imp 12364 89
all 12365
imp 12366 89
imp 302 12367
imp 9314 12368
spec 309 168 1436
spec 12369 252 12370
mp 9310 12371 9345
mp 3091 12372 1436
mp 12362 12363 12373
* 620 747
s 12375
* 12376 5
s 11598
= 12377 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
* 618 7985
* 5549 12386
+ 12387 5
* 7986 12388
= 12389 12344
imp 12390 89
all 12391
imp 12392 89
* 356 6424
* 3628 12394
+ 12395 1
spec 12383 12396 1436
* 6425 12396
* 7049 12395
s 12399
= 12398 12400
spec 12391 12395 1436
= 12389 1
* 6425 12395
+ 12404 12352
* 7986 12387
+ 12406 12343
= 12407 1
+ 12404 12355
* 7985 7985
* 7985 12410
s 12411
+ 12406 12412
= 12413 1
* 570 12395
s 12415
+ 12404 12416
* 6987 12387
s 12418
+ 12406 12419
= 12420 1
+ 6425 570
* 12422 12395
s 12423
+ 7986 6987
* 12425 12387
s 12426
* 1 12387
s 12428
= 12427 12429
= 1 7078
= 7078 1
+ 356 168
* 12433 569
s 12434
+ 618 356
* 12436 576
s 12437
= 12438 1
+ 6424 570
s 12440
= 1 12425
+ 7986 1
+ 7985 1
s 12444
= 12443 12445
spec 11 6424 1436
spec 12446 570 12447
refl 12422
law 12449
subst 12442 12422 12441 12448 12450
= 12438 193
* 12436 1
+ 628 361
= 12453 12454
+ 620 5
* 12456 1
+ 8578 59
= 12457 12458
all 12459
spec 80 356 1436
spec 12460 168 12461
spec 12455 569 12462
refl 12435
law 12464
subst 12452 12434 12440 12463 12465
subst 12439 12441 12422 12451 12466
s 4214
= 7078 12468
+ 356 17
s 12470
= 1 12436
addS 356 17
law 12473
refl 12433
law 12475
subst 12472 12433 12471 12474 12476
= 620 193
+ 618 112
= 1 12479
refl 12470
law 12481
subst 12480 12470 127 1436 12482
refl 618
law 12484
subst 12478 127 12470 12483 12485
subst 9958 12471 12433 12477 12486
refl 7049
law 12488
subst 12469 618 12433 12487 12489
subst 12432 12435 12422 12467 12490
subst 12431 7049 12422 12491 12489
refl 12424
law 12493
subst 12430 12422 7049 12492 12494
+ 12404 12415
s 12496
+ 12406 12418
s 12498
= 12499 193
= 1 12426
* 12425 1
* 7986 1
* 6987 1
+ 12503 12504
= 12502 12505
+ 12376 5
* 12507 1
* 12376 1
+ 12509 59
= 12508 12510
all 12511
spec 80 6425 1436
spec 12512 570 12513
spec 12506 12395 12514
refl 12423
law 12516
subst 12501 12423 12496 12515 12517
refl 12497
law 12519
subst 12500 12496 12423 12518 12520
addS 12404 12415
law 12522
subst 12421 12497 12424 12521 12523
subst 12421 12424 12400 12495 12524
+ 12406 193
= 12413 12526
= 1 12418
= 12418 1
* 168 3628
* 569 12394
* 12530 12531
* 576 12386
* 1 12533
= 12534 12411
* 356 5549
= 1 12536
= 12536 1
* 168 5
* 356 12539
* 356 17
* 618 12541
= 12542 628
refl 12540
law 12544
subst 12543 12539 569 1436 12545
+ 12065 5620
+ 2362 12547
+ 5 12548
= 1 12542
= 12542 1
+ 5 2362
* 4393 12552
* 4447 10400
= 12554 1
+ 12552 12547
+ 10400 1
+ 17 11760
= 12557 12558
spec 9695 2362 9696
spec 12559 12547 12560
* 51 12552
* 112 12552
+ 12562 12563
* 51 10400
* 127 10400
+ 12565 12566
= 12567 1
+ 12552 12563
+ 10400 12566
= 12570 12557
= 12566 1
+ 5620 12065
spec 5628 12065 5629
* 112 2362
+ 148 12575
* 127 10395
+ 146 12577
= 12578 1
+ 5620 12575
+ 5625 12577
= 12581 5626
= 12577 1
* 5 406
* 17 4010
= 12585 70
refl 12584
law 12587
subst 12586 406 10395 10780 12588
* 5620 17
* 5625 1
* 17 1360
= 12591 12592
spec 11796 112 11797
spec 12593 17 12594
* 148 17
* 146 112
= 12597 1032
refl 12596
law 12599
subst 12598 148 5620 5633 12600
= 1 12597
* 146 1
* 127 70
= 12603 12604
spec 4340 5 4341
spec 12605 17 12606
subst 12602 12596 12575 12607 12600
subst 12583 12596 12590 12601 12608
subst 12583 12590 12584 12595 12609
subst 12583 12584 12065 12589 12610
refl 12580
law 12612
subst 12582 12575 12065 12611 12613
+ 1 12577
= 12578 12615
refl 12576
law 12617
subst 12616 148 5620 5633 12618
subst 12579 12580 12573 12614 12619
* 127 25
+ 146 1360
= 12621 12622
* 252 8
+ 4336 1317
= 12624 12625
all 12626
spec 74 112 1436
spec 12627 5 12628
spec 12623 2362 12629
subst 12572 12576 12573 12620 12630
subst 12572 12573 12547 12574 12631
refl 12569
law 12633
subst 12571 12563 12547 12632 12634
+ 1 12566
= 12567 12636
= 12565 1
* 51 2362
+ 218 12639
+ 2866 11152
= 12641 1
+ 5 12639
+ 17 11152
= 12644 25
spec 56 2362 1436
refl 12643
law 12647
subst 12645 12639 2362 12646 12648
+ 1 11152
= 12641 12650
refl 12640
law 12652
subst 12651 218 5 2924 12653
subst 12642 12643 12552 12649 12654
spec 11172 2362 11178
subst 12638 12640 12552 12655 12656
refl 12564
law 12658
subst 12637 12562 12552 12657 12659
subst 12568 12569 12556 12635 12660
spec 5790 12552 5796
subst 12555 12564 12556 12661 12662
subst 12555 12556 12549 12561 12663
* 4393 12539
* 4447 12541
= 12666 5788
= 12541 1
* 4391 5
* 4393 17
= 12670 1
+ 218 69
+ 2866 406
= 12673 1
+ 5 69
+ 17 406
= 12676 25
refl 12675
law 12678
subst 12677 69 2362 11966 12679
= 12673 12090
refl 12672
law 12682
subst 12681 218 5 2924 12683
subst 12674 12675 12552 12680 12684
= 11252 11255
spec 5794 17 5795
spec 12686 5 12687
subst 12671 12672 12552 12685 12688
= 12541 1308
refl 12539
law 12691
subst 12690 168 4391 4437 12692
subst 12668 12669 12552 12689 12693
refl 12665
law 12695
subst 12667 12539 12552 12694 12696
* 1 12541
= 12542 12698
subst 12699 356 4393 5821 12545
subst 12551 12665 12553 12697 12700
subst 12551 12553 12549 12664 12701
subst 12550 12540 12549 12702 12545
* 4391 5767
+ 17 5625
* 4393 12705
= 12706 1
+ 2362 12065
+ 5767 12708
+ 10395 12164
+ 12705 12710
= 12711 1
+ 5620 12708
+ 5 12713
+ 5625 12710
+ 17 12715
= 12716 25
= 12715 1
+ 2362 12573
+ 5625 12164
+ 10395 12720
= 12721 11760
refl 12719
law 12723
subst 12722 12573 12547 12574 12724
+ 5625 11760
+ 10395 5626
= 12726 12727
+ 854 8
+ 854 1
+ 5 12730
= 12729 12731
all 12732
spec 34 5620 1436
spec 12733 2362 12734
spec 12728 12065 12735
subst 12718 12719 12548 12725 12736
refl 12714
law 12738
subst 12717 12713 12548 12737 12739
+ 12705 1
+ 17 5626
= 12741 12742
spec 9695 5620 9696
spec 12743 12708 12744
subst 12712 12714 12549 12740 12745
* 51 5767
* 17 5767
+ 12747 12748
* 51 12705
* 112 12705
+ 12750 12751
= 12752 1
+ 5767 12748
+ 12705 12751
= 12755 12741
= 12751 1
+ 69 12200
* 112 5625
+ 406 12759
= 12760 1
+ 2362 12200
+ 10395 12759
= 12763 11760
= 12759 1
* 2362 112
spec 11834 112 11835
* 406 127
= 12768 4325
refl 12210
law 12770
subst 12769 69 2362 11966 12771
= 1 12768
spec 12108 112 12109
subst 12773 12210 12200 12774 12771
subst 12765 12210 12766 12772 12775
subst 12765 12766 12065 12767 12776
refl 12762
law 12778
subst 12764 12200 12065 12777 12779
+ 1 12759
= 12760 12781
refl 12758
law 12783
subst 12782 69 2362 11966 12784
subst 12761 12762 12708 12780 12785
* 112 25
+ 406 311
= 12787 12788
spec 10610 5 10611
spec 12789 5620 12790
subst 12757 12758 12708 12786 12791
refl 12754
law 12793
subst 12756 12748 12708 12792 12794
+ 1 12751
= 12752 12796
= 12750 1
+ 218 11871
* 51 5625
+ 2866 12800
= 12801 1
+ 5 11871
+ 17 12800
= 12804 25
spec 56 5620 1436
refl 12803
law 12807
subst 12805 11871 5620 12806 12808
+ 1 12800
= 12801 12810
refl 12799
law 12812
subst 12811 218 5 2924 12813
subst 12802 12803 5767 12809 12814
spec 11172 5620 11178
subst 12798 12799 5767 12815 12816
refl 12749
law 12818
subst 12797 12747 5767 12817 12819
subst 12753 12754 12709 12795 12820
spec 12686 5767 12687
subst 12707 12749 12709 12821 12822
subst 12707 12709 12549 12746 12823
* 4391 3628
* 4393 5549
= 12826 11252
refl 12825
law 12828
subst 12827 3628 5767 5825 12829
* 1 5549
= 12536 12831
refl 12530
law 12833
subst 12832 168 4391 4437 12834
subst 12538 12825 12704 12830 12835
subst 12538 12704 12549 12824 12836
subst 12538 12549 12540 12703 12837
subst 12538 12540 6424 12546 12838
subst 12537 12530 6424 12839 12834
* 7985 1
= 12841 12411
= 1 12533
= 12533 1
* 569 356
* 12845 6424
* 576 618
* 12847 7985
* 1 7985
= 12848 12849
= 1986 4214
spec 66 569 1436
spec 12851 356 12852
refl 12846
law 12854
subst 12850 12845 6424 12853 12855
= 1 12848
* 12847 1
* 576 628
= 12858 12859
* 747 5
* 12861 1
* 747 59
= 12862 12863
all 12864
spec 86 569 1436
spec 12865 356 12866
spec 12860 6424 12867
subst 12857 12846 12531 12868 12855
subst 12844 12846 12353 12856 12869
refl 12531
law 12871
subst 12843 12531 12353 12870 12872
refl 12354
law 12874
subst 12842 12353 12531 12873 12875
subst 12535 6424 12530 12840 12876
* 5549 1
* 6987 12878
* 12536 1986
= 12879 12880
* 7033 59
* 625 2058
= 12882 12883
all 12884
* 5105 59
* 1005 70
= 12886 12887
all 12888
all 12889
spec 412 168 1436
spec 12890 569 12891
spec 12885 3628 12892
spec 12881 12394 12893
subst 12529 12532 12354 12877 12894
refl 12415
law 12896
subst 12528 12415 12354 12895 12897
refl 12409
law 12899
subst 12527 12354 12415 12898 12900
subst 12414 12417 12400 12525 12901
+ 12406 1
= 12407 12903
refl 12405
law 12905
subst 12904 12352 12355 1436 12906
subst 12408 12409 12400 12902 12907
+ 12387 1
* 7986 12909
+ 12406 12503
= 12910 12911
* 12376 8
+ 12377 12509
= 12913 12914
all 12915
spec 74 6425 1436
spec 12916 12395 12917
spec 12912 1 12918
subst 12403 12405 12400 12908 12919
mp 12401 12402 12920
intro 12921
mp 12393 12397 12922
intro 12923
mp 12385 1436 12924
intro 12925
gen 12926
mp 12358 12374 12927
intro 12928
dne 12929
mp 12351 1436 12930
intro 12931
gen 12932
mp 12268 12342 12933
intro 12934
dne 12935
mp 12265 1436 12936
intro 12937
gen 12938
mp 435 1436 12939
intro 12940
dne 12941
intro 12942
intro 12943
intro 12944
intro 12945
gen 12946
gen 12947
gen 12948
gen 12949
mp 458 12255 12950
intro 12951
* 4010 69
= 12953 1
* 112 83
* 112 69
* 127 12956
= 12957 1
* 112 10709
* 146 148
= 1 12960
spec 12605 70 12606
refl 408
law 12963
subst 12961 408 12959 12962 12964
= 12957 1360
= 12956 1
* 17 148
= 1 12968
= 12968 1
= 12968 70
refl 10709
law 12972
subst 12971 70 1308 11820 12973
subst 12970 12198 12061 12219 12974
subst 12969 10709 12061 12975 12973
* 17 64
= 12575 1
* 1 69
= 12584 59
refl 12979
law 12981
subst 12980 69 2362 11966 12982
* 1308 5
spec 11812 5 11813
* 70 5
= 12596 1308
refl 12986
law 12988
subst 12987 70 1308 11820 12989
= 1 12596
spec 11795 5 11825
subst 12991 12986 12977 12992 12989
subst 12978 12986 12984 12990 12993
subst 12978 12984 12979 12985 12994
subst 12978 12979 12061 12983 12995
= 12956 311
refl 83
law 12998
subst 12997 59 64 11788 12999
subst 12967 12977 12061 12996 13000
subst 12967 12061 10709 12976 13001
refl 12955
law 13003
subst 12966 83 10709 13002 13004
subst 12958 12959 408 12965 13005
spec 11088 59 11089
subst 12954 12955 408 13006 13007
gen 13008
gen 13009
gen 13010
gen 13011
mp 413 12952 13012
intro 13013
spec 395 1 1436
mp 302 13015 1436
* 168 1
* 17 11696
s 13018
= 13017 13019
imp 13020 89
all 13021
imp 13022 89
s 59
* 6 13024
= 13025 399
spec 13021 13024 1436
s 64
* 193 13028
* 1 1
* 1 13030
s 13031
= 13029 13032
subst 1571 5 193 1436 1573
* 6 5
s 13035
* 6666 13036
= 13037 1
+ 13030 13031
+ 13030 13039
+ 13030 13040
+ 1 13041
+ 1 13042
+ 1 13043
+ 51 13044
+ 51 13045
* 193 193
* 193 13047
s 13048
* 6 6
* 6 13050
s 13051
= 1 13052
= 13052 1
+ 13045 51
+ 397 398
+ 397 13056
+ 397 13057
+ 5 13058
+ 5 13059
+ 5 13060
+ 51 13061
+ 13062 51
= 13063 1
+ 13044 51
+ 51 13065
+ 13061 51
+ 51 13067
= 13068 289
= 13067 1
+ 51 13043
+ 1 13071
spec 11208 13043 11210
+ 13043 51
+ 1 13074
+ 13060 51
+ 5 13076
= 13077 8
= 13076 1
+ 51 13042
+ 1 13080
spec 11208 13042 11210
+ 13042 51
+ 1 13083
+ 13059 51
+ 5 13085
= 13086 8
= 13085 1
+ 51 13041
+ 1 13089
spec 11208 13041 11210
+ 13041 51
+ 1 13092
+ 13058 51
+ 5 13094
= 13095 8
= 13094 1
+ 51 13040
+ 13030 13098
+ 397 289
+ 397 1
+ 51 13101
= 13100 13102
+ 11696 8
+ 11696 1
+ 5 13105
= 13104 13106
all 13107
spec 34 13030 1436
spec 13108 51 13109
spec 13103 13040 13110
+ 13040 51
+ 13030 13112
+ 13057 51
+ 397 13114
= 13115 13101
= 13114 1
+ 51 13039
+ 13030 13118
spec 13103 13039 13110
+ 13039 51
+ 13030 13121
+ 13056 51
+ 397 13123
= 13124 13101
= 13123 1
+ 51 13031
+ 13030 13127
spec 13103 13031 13110
+ 13031 51
+ 13030 13130
+ 398 51
+ 397 13132
= 13133 13101
+ 398 1
+ 1 398
= 13135 13136
spec 15 13031 1436
spec 13137 51 13138
refl 13131
law 13140
subst 13134 13130 13127 13139 13141
+ 13056 1
+ 397 13135
= 13143 13144
+ 11696 5
+ 13146 1
= 13147 13104
all 13148
spec 23 13030 1436
spec 13149 13031 13150
spec 13145 51 13151
subst 13126 13131 13128 13142 13152
subst 13126 13128 13118 13129 13153
refl 13122
law 13155
subst 13125 13121 13118 13154 13156
+ 13057 1
+ 397 13143
= 13158 13159
spec 13149 13039 13150
spec 13160 51 13161
subst 13117 13122 13119 13157 13162
subst 13117 13119 13098 13120 13163
refl 13113
law 13165
subst 13116 13112 13098 13164 13166
+ 13058 1
+ 397 13158
= 13168 13169
spec 13149 13040 13150
spec 13170 51 13171
subst 13097 13113 13099 13167 13172
subst 13097 13099 13089 13111 13173
refl 13093
law 13175
subst 13096 13092 13089 13174 13176
+ 13059 1
+ 5 13168
= 13178 13179
spec 22 13041 9738
spec 13180 51 13181
subst 13088 13093 13090 13177 13182
subst 13088 13090 13080 13091 13183
refl 13084
law 13185
subst 13087 13083 13080 13184 13186
+ 13060 1
+ 5 13178
= 13188 13189
spec 22 13042 9738
spec 13190 51 13191
subst 13079 13084 13081 13187 13192
subst 13079 13081 13071 13082 13193
refl 13075
law 13195
subst 13078 13074 13071 13194 13196
+ 13061 1
+ 5 13188
= 13198 13199
spec 22 13043 9738
spec 13200 51 13201
subst 13070 13075 13072 13197 13202
subst 13070 13072 13045 13073 13203
refl 13066
law 13205
subst 13069 13065 13045 13204 13206
+ 13062 1
+ 51 13198
= 13208 13209
spec 11743 13044 11744
spec 13210 51 13211
subst 13064 13066 13046 13207 13212
s 13045
= 1 13063
+ 13045 0
s 13216
+ 13062 0
s 13218
= 13219 193
add0 13045
law 13221
refl 13217
law 13223
subst 13220 13216 13045 13222 13224
addS 13045 0
law 13226
subst 13064 13217 13214 13225 13227
refl 13055
law 13229
subst 13215 13055 13214 13228 13230
= 13052 193
= 13051 1
+ 1 13030
+ 1 13234
+ 51 13235
* 289 13236
+ 5 397
+ 5 13238
+ 51 13239
* 2897 13240
= 13241 1
+ 1 13040
+ 13236 13243
+ 5 13057
+ 13240 13245
= 13246 1
+ 13235 13243
+ 51 13248
+ 13239 13245
+ 51 13250
= 13251 289
= 13250 1
+ 13234 13243
+ 1 13254
+ 13238 13245
+ 5 13256
= 13257 8
= 13256 1
+ 13030 13243
+ 1 13260
+ 397 13245
+ 5 13262
= 13263 8
+ 397 8
+ 5 13101
= 13265 13266
spec 13108 1 13109
spec 13267 13040 13268
refl 13261
law 13270
subst 13264 13260 13042 13269 13271
+ 13238 1
= 13273 13266
spec 22 13030 9738
spec 13274 13243 13275
subst 13259 13261 13043 13272 13276
refl 13255
law 13278
subst 13258 13254 13043 13277 13279
+ 13239 1
+ 5 13273
= 13281 13282
spec 22 13234 9738
spec 13283 13243 13284
subst 13253 13255 13044 13280 13285
refl 13249
law 13287
subst 13252 13248 13044 13286 13288
+ 13240 1
+ 51 13281
= 13290 13291
spec 11743 13235 11744
spec 13292 13243 13293
subst 13247 13249 13045 13289 13294
* 51 13236
* 1 13236
+ 13296 13297
* 51 13240
* 5 13240
+ 13299 13300
= 13301 1
+ 13236 13297
+ 13240 13300
= 13304 13290
= 13300 1
* 1 13235
+ 52 13307
* 5 13239
+ 9789 13309
= 13310 1
+ 1 13307
+ 5 13309
= 13313 8
= 13309 1
* 1 13234
+ 13030 13316
* 5 13238
+ 397 13318
= 13319 13101
* 5 8
+ 397 59
= 13321 13322
spec 73 1 9842
spec 13323 13030 13324
refl 13317
law 13326
subst 13320 13316 13039 13325 13327
spec 13323 13234 13324
subst 13315 13317 13040 13328 13329
refl 13312
law 13331
subst 13314 13307 13040 13330 13332
+ 1 13309
= 13310 13334
refl 13308
law 13336
subst 13335 52 1 9850 13337
subst 13311 13312 13243 13333 13338
spec 9857 13235 9858
subst 13306 13308 13243 13339 13340
refl 13303
law 13342
subst 13305 13297 13243 13341 13343
+ 1 13300
= 13301 13345
= 13299 1
* 51 13235
+ 11868 13348
* 51 13239
+ 11868 13350
= 13351 1
+ 51 13348
+ 51 13350
= 13354 289
= 13350 1
* 51 13234
+ 55 13357
* 51 13238
+ 218 13359
= 13360 1
+ 1 13357
+ 5 13359
= 13363 8
= 13359 1
* 51 13030
+ 55 13366
* 51 397
+ 218 13368
= 13369 1
+ 1 13366
+ 5 13368
= 13372 8
spec 56 13030 1436
refl 13371
law 13375
subst 13373 13366 13030 13374 13376
+ 1 13368
= 13369 13378
refl 13367
law 13380
subst 13379 55 1 10325 13381
subst 13370 13371 13234 13377 13382
spec 11176 1 11177
spec 11175 13030 13384
subst 13365 13367 13234 13383 13385
refl 13362
law 13387
subst 13364 13357 13234 13386 13388
+ 1 13359
= 13360 13390
refl 13358
law 13392
subst 13391 55 1 10325 13393
subst 13361 13362 13235 13389 13394
spec 11175 13234 13384
subst 13356 13358 13235 13395 13396
refl 13353
law 13398
subst 13355 13348 13235 13397 13399
+ 1 13350
= 13351 13401
refl 13349
law 13403
subst 13402 11868 51 11883 13404
subst 13352 13353 13236 13400 13405
spec 11890 13235 11891
subst 13347 13349 13236 13406 13407
refl 13298
law 13409
subst 13346 13296 13236 13408 13410
subst 13302 13303 13244 13344 13411
spec 5794 1 5795
spec 5793 13236 13413
subst 13242 13298 13244 13412 13414
subst 13242 13244 13045 13295 13415
* 289 13047
* 2897 13050
= 13418 5791
= 13050 1
* 289 289
* 2897 2897
= 13422 1
+ 289 13234
spec 11742 13234 12309
* 1 289
+ 11888 13426
* 51 2897
* 5 2897
+ 13428 13429
= 13430 1
+ 289 13426
+ 2897 13429
= 13433 11741
= 13429 1
+ 52 13030
+ 9789 397
+ 1 397
= 13437 13438
refl 13436
law 13440
subst 13439 52 1 9850 13441
spec 9857 1 9858
subst 13435 13436 13234 13442 13443
refl 13432
law 13445
subst 13434 13426 13234 13444 13446
+ 1 13429
= 13430 13448
= 13428 1
+ 11868 218
= 13451 1
+ 51 55
+ 51 218
= 13454 289
refl 13453
law 13456
subst 13455 55 1 10325 13457
+ 1 218
= 13451 13459
refl 11889
law 13461
subst 13460 11868 51 11883 13462
subst 13452 13453 289 13458 13463
spec 11890 1 11891
subst 13450 11889 289 13464 13465
refl 13427
law 13467
subst 13449 11888 289 13466 13468
subst 13431 13432 13424 13447 13469
spec 5793 289 13413
subst 13423 13427 13424 13470 13471
subst 13423 13424 13236 13425 13472
* 289 193
* 2897 6
= 13475 5791
refl 13474
law 13477
subst 13476 193 289 12331 13478
* 1 6
= 13050 13480
refl 13047
law 13482
subst 13481 193 289 12331 13483
subst 13420 13474 13421 13479 13484
subst 13420 13421 13236 13473 13485
refl 13417
law 13487
subst 13419 13047 13236 13486 13488
* 1 13050
= 13051 13490
refl 13048
law 13492
subst 13491 193 289 12331 13493
subst 13233 13417 13237 13489 13494
subst 13233 13237 13045 13416 13495
refl 13049
law 13497
subst 13232 13048 13045 13496 13498
subst 13054 13214 13055 13231 13499
subst 13054 13055 13046 13213 13500
subst 13053 13049 13046 13501 13498
+ 51 289
+ 51 13234
* 13503 13504
+ 51 2897
+ 51 13238
* 13506 13507
= 13508 1
+ 1 13243
+ 51 13510
+ 13504 13511
+ 5 13245
+ 51 13513
+ 13507 13514
= 13515 1
+ 13234 13511
+ 51 13517
+ 13238 13514
+ 51 13519
= 13520 289
= 13519 1
+ 13030 13511
+ 1 13523
+ 397 13514
+ 5 13525
= 13526 8
= 13525 1
+ 13030 13510
+ 51 13529
+ 397 13513
+ 51 13531
= 13532 289
= 13531 1
spec 13267 13243 13268
subst 13534 13261 13043 13272 13535
refl 13530
law 13537
subst 13533 13529 13043 13536 13538
spec 13103 13510 13110
subst 13528 13530 13071 13539 13540
refl 13524
law 13542
subst 13527 13523 13071 13541 13543
spec 13274 13511 13275
subst 13522 13524 13072 13544 13545
subst 13522 13072 13045 13073 13546
refl 13518
law 13548
subst 13521 13517 13045 13547 13549
+ 13507 1
+ 51 13273
= 13551 13552
spec 11743 13234 11744
spec 13553 13511 13554
subst 13516 13518 13046 13550 13555
* 51 13504
* 289 13504
+ 13557 13558
* 51 13507
* 2897 13507
+ 13560 13561
= 13562 1
+ 13504 13558
+ 13507 13561
= 13565 13551
= 13561 1
+ 1 13039
+ 13504 13568
+ 5 13056
+ 13507 13570
= 13571 1
+ 13234 13568
+ 51 13573
+ 13238 13570
+ 51 13575
= 13576 289
= 13575 1
+ 13030 13568
+ 1 13579
+ 397 13570
+ 5 13581
= 13582 8
spec 13267 13039 13268
refl 13580
law 13585
subst 13583 13579 13243 13584 13586
spec 13274 13568 13275
subst 13578 13580 13510 13587 13588
refl 13574
law 13590
subst 13577 13573 13510 13589 13591
spec 13553 13568 13554
subst 13572 13574 13511 13592 13593
* 1 13504
+ 13557 13595
* 5 13507
+ 13560 13597
= 13598 1
+ 13504 13595
+ 13507 13597
= 13601 13551
= 13597 1
+ 52 13316
+ 9789 13318
= 13605 1
+ 1 13316
+ 5 13318
= 13608 8
refl 13607
law 13610
subst 13609 13316 13039 13325 13611
+ 1 13318
= 13605 13613
refl 13604
law 13615
subst 13614 52 1 9850 13616
subst 13606 13607 13568 13612 13617
spec 9857 13234 9858
subst 13603 13604 13568 13618 13619
refl 13600
law 13621
subst 13602 13595 13568 13620 13622
+ 1 13597
= 13598 13624
= 13560 1
+ 11868 13357
+ 11868 13359
= 13628 1
+ 51 13357
+ 51 13359
= 13631 289
refl 13630
law 13633
subst 13632 13357 13234 13386 13634
= 13628 13390
refl 13627
law 13637
subst 13636 11868 51 11883 13638
subst 13629 13630 13504 13635 13639
spec 11890 13234 11891
subst 13626 13627 13504 13640 13641
refl 13596
law 13643
subst 13625 13557 13504 13642 13644
subst 13599 13600 13569 13623 13645
spec 5793 13504 13413
subst 13567 13596 13569 13646 13647
subst 13567 13569 13511 13594 13648
refl 13564
law 13650
subst 13566 13558 13511 13649 13651
+ 1 13561
= 13562 13653
refl 13559
law 13655
subst 13654 13557 13504 13642 13656
subst 13563 13564 13512 13652 13657
* 13506 1
+ 55 5791
= 13659 13660
spec 5794 289 5795
spec 13661 13504 13662
subst 13509 13559 13512 13658 13663
subst 13509 13512 13046 13556 13664
* 193 1
s 13666
* 13503 13667
* 13506 13036
= 13669 13659
= 13036 1
+ 13234 51
+ 13238 51
= 13673 1
+ 51 13030
+ 1 13675
spec 11208 13030 11210
+ 13030 51
+ 1 13678
+ 397 51
+ 5 13680
= 13681 8
= 13101 13438
spec 15 13030 1436
spec 13683 51 13684
refl 13679
law 13686
subst 13682 13678 13675 13685 13687
spec 13274 51 13275
subst 13674 13679 13676 13688 13689
subst 13674 13676 13504 13677 13690
s 13234
= 1 13673
+ 13234 0
s 13694
+ 13238 0
s 13696
= 13697 193
add0 13234
law 13699
refl 13695
law 13701
subst 13698 13694 13234 13700 13702
addS 13234 0
law 13704
subst 13674 13695 13692 13703 13705
refl 13672
law 13707
subst 13693 13672 13692 13706 13708
= 13036 193
= 13035 1
* 289 1
* 2897 5
= 13713 1
+ 55 13030
+ 218 397
= 13716 13438
refl 13715
law 13718
subst 13717 55 1 10325 13719
spec 5793 1 13413
subst 13714 13715 13234 13720 13721
= 13035 64
refl 13666
law 13724
subst 13723 193 289 12331 13725
subst 13711 13712 13234 13722 13726
refl 13667
law 13728
subst 13710 13666 13234 13727 13729
subst 13671 13692 13672 13709 13730
subst 13671 13672 13504 13691 13731
refl 13668
law 13733
subst 13670 13667 13504 13732 13734
* 1 13036
= 13037 13736
s 193
= 6666 1
+ 289 51
+ 2897 51
= 13741 1
+ 51 5631
+ 51 2900
= 13744 289
refl 13743
law 13746
subst 13745 5631 289 12314 13747
spec 11742 51 12309
subst 13742 13743 13503 13748 13749
s 289
= 1 13741
+ 289 0
s 13753
+ 2897 0
s 13755
= 13756 193
add0 289
law 13758
refl 13754
law 13760
subst 13757 13753 289 13759 13761
addS 289 0
law 13763
subst 13742 13754 13751 13762 13764
refl 13740
law 13766
subst 13752 13740 13751 13765 13767
= 6666 193
refl 13738
law 13770
subst 13769 193 289 12331 13771
subst 13739 13751 13740 13768 13772
subst 13739 13740 13503 13750 13773
* 13738 13667
refl 13775
law 13776
subst 13737 13738 13503 13774 13777
subst 13038 13668 13505 13735 13778
subst 13038 13505 13046 13665 13779
subst 13038 13046 13049 13502 13780
subst 13033 193 5 13034 13781
mp 13026 13027 13782
intro 13783
mp 13023 1436 13784
intro 13785
gen 13786
mp 196 13016 13787
intro 13788
dne 13789
intro 13790
gen 13791
mp 405 13014 13792
intro 13793
spec 198 1 1436
mp 302 3437 1436
mp 2272 13796 3444
intro 13797
mp 192 13795 13798
intro 13799
gen 13800
mp 396 13794 13801
intro 13802
imp 383 89
all 13804
= 8371 17
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 673 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
* 193 5
spec 373 13816 1436
spec 13815 17 13817
imp 681 89
all 13819
imp 13820 89
spec 13819 1 1436
imp 8378 681
* 438 1
+ 13824 5
= 13825 569
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 6160 13830
imp 13831 89
imp 13832 6169
all 13833
= 376 576
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 242 13839
imp 13840 89
= 576 244
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 242 13846
imp 13847 89
imp 13841 13848
all 13849
all 13850
spec 387 112 1436
spec 13851 17 13852
spec 13834 5 13853
spec 13823 1 13854
mp 383 13855 1436
mp 251 13822 13856
intro 13857
mp 13821 1436 13858
intro 13859
gen 13860
mp 13805 13818 13861
intro 13862
dne 13863
gen 13864
gen 13865
gen 13866
mp 394 13803 13867
intro 13868
mp 382 1436 8517
intro 13870
dne 13871
mp 242 1436 13872
mp 380 1436 1436
intro 13874
intro 13875
mp 382 1436 13876
intro 13877
dne 13878
spec 521 1 1436
= 252 1
= 1 8530
subst 13882 376 127 1436 8541
subst 13881 376 244 8542 13883
mp 245 13880 13884
intro 13885
mp 523 1436 13886
intro 13887
gen 13888
mp 379 13879 13889
intro 13890
dne 13891
mp 248 13873 13892
intro 13893
intro 13894
gen 13895
gen 13896
gen 13897
gen 13898
mp 388 13869 13899
intro 13900
= 362 168
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 360 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 372 13911
all 13912
= 7 168
imp 13914 89
all 13915
imp 13916 89
+ 13017 5
= 13918 0
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13917 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
ind 372
+ 58 0
= 13930 0
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 293 13935
imp 13936 89
spec 13926 0 1436
mp 293 1436 12270
* 193 0
+ 13940 0
= 13941 0
spec 13932 0 1436
* 6 0
+ 13944 0
= 13945 1
mul0 193
law 13947
add0 13940
law 13949
subst 13946 13940 0 13948 13950
mp 13942 13943 13951
intro 13952
mp 13934 13939 13953
intro 13954
mp 13937 13938 13955
intro 13956
mp 13928 13929 13957
+ 628 5
= 13959 356
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 11369 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
mp 366 1436 1436
intro 13970
intro 13971
mp 368 1436 13972
intro 13973
dne 13974
+ 8578 5
= 13976 618
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 11456 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
= 6 356
imp 13987 89
= 2533 618
imp 13989 89
all 13990
imp 13991 89
+ 628 168
= 13993 356
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
imp 13992 13998
imp 13999 89
spec 13984 6 1436
imp 2893 89
= 2579 5
imp 14003 89
all 14004
imp 14005 89
imp 14002 14006
imp 1784 14007
spec 210 6 1436
spec 14008 356 14009
mp 7709 14010 1436
mp 13988 14011 1436
mp 13992 1436 14012
+ 361 6
= 14014 168
spec 13995 1 1436
+ 625 168
= 14017 1
s 362
s 8563
= 14020 193
refl 14019
law 14022
subst 14021 362 17 1436 14023
addS 361 5
law 14025
subst 14018 14019 168 14024 14026
mp 14015 14016 14027
intro 14028
mp 13997 14013 14029
intro 14030
mp 14000 14001 14031
intro 14032
mp 13986 1436 14033
intro 14034
+ 628 0
= 14036 356
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 9314 14041
imp 14042 89
spec 13984 0 1436
spec 293 112 1436
mp 9314 1436 14045
* 356 193
+ 14047 0
= 14048 168
spec 14038 193 1436
+ 8999 0
= 14051 1
+ 361 356
= 8845 1
+ 64 1
+ 64 168
= 14055 14056
= 1 618
= 1 168
refl 6
law 14060
subst 14059 6 356 1436 14061
refl 356
law 14063
subst 14058 356 6 14062 14064
+ 58 6
refl 14066
law 14067
subst 14057 6 356 14065 14068
subst 14054 14014 168 14027 14069
mulS 356 1
law 14071
add0 14047
law 14073
subst 14052 14047 14053 14072 14074
subst 14052 14053 168 14070 14075
mp 14049 14050 14076
intro 14077
mp 14040 14046 14078
intro 14079
mp 14043 14044 14080
intro 14081
mp 13986 1436 14082
intro 14083
mp 13988 14035 14084
intro 14085
dne 14086
mp 13986 1436 14087
intro 14088
gen 14089
mp 365 13975 14090
intro 14091
dne 14092
intro 14093
mp 368 1436 8736
intro 14095
dne 14096
mp 360 14094 14097
mp 13969 1436 14098
intro 14099
gen 14100
mp 371 1436 14101
intro 14102
dne 14103
intro 14104
gen 14105
mp 13913 13958 14106
gen 14107
mp 374 13901 14108
intro 14109
= 8 356
imp 14111 89
all 14112
imp 14113 89
imp 14114 341
imp 302 14115
all 14116
imp 14117 345
imp 14118 89
imp 14119 89
imp 302 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 353 14125
all 14126
= 8 0
imp 14128 89
all 14129
imp 14130 89
imp 14131 341
imp 302 14132
all 14133
imp 14134 200
imp 14135 89
imp 14136 89
imp 302 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
ind 353
= 59 168
imp 14144 89
all 14145
imp 14146 89
imp 14131 14147
imp 302 14148
all 14149
imp 102 89
imp 14150 14151
imp 14152 89
imp 14153 89
imp 293 14154
imp 14155 89
spec 14140 193 1436
= 289 0
imp 14158 89
all 14159
imp 14160 89
spec 181 0 1436
spec 3033 1 3034
spec 3032 0 14163
mp 302 14164 1436
mp 14131 14165 1436
mp 14161 14162 14166
intro 14167
dne 14168
intro 14169
intro 14170
gen 14171
mp 14150 1436 14172
mp 102 14173 1446
intro 14174
mp 14153 13939 14175
intro 14176
mp 14156 14157 14177
intro 14178
mp 14142 14143 14179
= 8 618
imp 14181 89
all 14182
imp 14183 89
imp 14184 341
imp 302 14185
all 14186
imp 692 89
imp 14187 14188
imp 14189 89
imp 14190 89
imp 302 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
* 5 168
= 289 14197
imp 14198 89
all 14199
imp 14200 89
* 17 356
= 59 14202
imp 14203 89
all 14204
imp 14205 89
imp 14114 14206
imp 302 14207
all 14208
= 113 14197
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14209 14214
imp 14215 89
imp 14216 89
imp 14201 14217
imp 14218 89
spec 14194 13480 1436
= 289 168
imp 14221 89
all 14222
imp 14223 89
spec 308 6 5068
mp 302 14225 1436
spec 293 5 1436
mp 14224 14226 14227
mp 14201 1436 14228
imp 14059 89
= 70 112
imp 14231 89
all 14232
imp 14233 89
= 70 148
imp 14235 89
all 14236
imp 14237 89
imp 14234 14238
spec 322 1 1436
spec 321 5 14240
spec 14239 168 14241
imp 421 473
imp 302 14243
spec 14244 1 1436
mp 302 14245 1436
spec 324 17 11579
spec 209 168 9094
mp 14114 14248 1436
mp 14230 14249 1436
mp 360 14247 14250
mp 337 14246 14251
mp 341 14242 14252
mp 14206 1436 14253
intro 14254
= 64 14197
spec 14204 5 1436
= 1308 14202
subst 1568 1 168 1436 2564
* 1 356
= 361 14260
spec 66 168 1436
spec 14261 5 14262
subst 14258 168 1 14259 14263
mp 14256 14257 14264
intro 14265
mp 14206 1436 14266
intro 14267
mp 14230 14255 14268
intro 14269
dne 14270
intro 14271
intro 14272
gen 14273
mp 14209 1436 14274
= 8 14197
imp 14276 89
all 14277
imp 14278 89
spec 4987 1 4988
spec 9255 13480 14280
mp 121 14281 1436
spec 332 1 1436
spec 331 6 14283
mp 14224 14284 14227
mp 14279 14282 14285
mp 14213 14275 14286
intro 14287
mp 14216 14229 14288
intro 14289
mp 14219 14220 14290
intro 14291
intro 14292
mp 121 1436 1436
intro 14294
intro 14295
mp 346 1436 14296
intro 14297
dne 14298
mp 121 14293 14299
intro 14300
mp 344 1436 1436
intro 14302
intro 14303
mp 346 1436 14304
intro 14305
dne 14306
mp 344 14301 14307
intro 14308
mp 347 1436 1436
intro 14310
intro 14311
mp 349 1436 14312
intro 14313
dne 14314
mp 347 14309 14315
intro 14316
mp 349 1436 7671
intro 14318
dne 14319
mp 302 14317 14320
intro 14321
mp 350 14322 1436
mp 14196 1436 14323
intro 14324
gen 14325
mp 352 1436 14326
intro 14327
dne 14328
intro 14329
gen 14330
mp 14127 14180 14331
gen 14332
mp 355 14110 14333
intro 14334
+ 9792 1
= 14336 69
imp 14337 89
all 14338
imp 14339 89
= 25 9792
imp 14341 89
all 14342
imp 14343 89
= 113 10597
imp 14345 89
all 14346
imp 14347 89
+ 10597 1
= 14349 5
imp 14350 89
all 14351
imp 14352 89
imp 14353 121
imp 14348 14354
spec 9256 9789 9257
spec 14355 59 14356
= 5 9789
spec 9101 9789 9102
= 1 9792
refl 9789
law 14361
subst 14360 9789 5 4103 14362
mp 14358 14359 14363
mp 14344 14357 14364
= 14349 148
imp 14366 89
all 14367
imp 14368 89
imp 302 14369
imp 11391 14370
= 147 2971
imp 14372 89
all 14373
imp 14374 89
imp 108 14375
imp 9306 14376
all 14377
= 1255 112
imp 14379 89
all 14380
imp 14381 89
= 2936 148
imp 14383 89
all 14384
imp 14385 89
imp 108 14386
imp 14382 14387
all 14388
all 14389
spec 157 5 1436
spec 14390 5 14391
spec 14378 51 14392
spec 14371 1 14393
mp 2978 14394 3045
mp 302 14395 1436
mp 14340 14365 14396
intro 14397
gen 14398
gen 14399
mp 333 14335 14400
intro 14401
+ 2904 1
= 14403 2900
imp 14404 89
all 14405
imp 14406 89
= 4472 18
imp 14408 89
all 14409
imp 14410 89
imp 14411 9253
all 14412
spec 166 5 1436
spec 14413 1 14414
spec 164 51 14415
= 169 2900
imp 14417 89
all 14418
imp 14419 89
= 14403 168
imp 14421 89
all 14422
imp 14423 89
+ 4423 1
= 14425 356
imp 14426 89
all 14427
imp 14428 89
= 14425 5
imp 14430 89
all 14431
imp 14432 89
imp 1784 14433
imp 14429 14434
+ 4459 1
= 14436 17
imp 14437 89
all 14438
imp 14439 89
= 14436 5
imp 14441 89
all 14442
imp 14443 89
imp 108 14444
imp 14440 14445
all 14446
spec 125 2900 1436
spec 14447 6 14448
spec 14435 5631 14449
= 2900 6
imp 2906 14433
spec 110 2900 1436
spec 14452 6 14453
subst 14059 6 2897 2931 14061
subst 2906 2897 6 14455 2903
mp 14451 14454 14456
mp 14424 14450 14457
= 7 2900
imp 14459 89
all 14460
imp 14461 89
= 722 168
imp 14463 89
all 14464
imp 14465 89
imp 186 1784
imp 14466 14467
spec 2861 193 2863
spec 14468 5631 14469
mp 173 14470 1436
= 193 5631
imp 12312 186
spec 110 193 1436
spec 14473 5631 14474
subst 12315 5631 289 12314 12329
subst 12312 289 5631 14476 12331
mp 14472 14475 14477
mp 14462 14471 14478
mp 14420 14458 14479
mp 14407 14416 14480
intro 14481
gen 14482
gen 14483
mp 326 14402 14484
intro 14485
= 1360 406
imp 14487 89
all 14488
imp 14489 89
* 112 64
= 14491 69
spec 14488 64 1436
* 127 2362
= 14494 1
* 311 5
* 2971 17
= 14497 1308
refl 14496
law 14499
subst 14498 311 17 1436 14500
= 1 14497
spec 4335 5 4342
subst 14502 14496 14491 14503 14500
subst 14495 14496 69 14501 14504
mp 14492 14493 14505
intro 14506
mp 14490 1436 14507
intro 14508
gen 14509
mp 314 1436 14510
intro 14511
dne 14512
intro 14513
gen 14514
gen 14515
gen 14516
mp 323 14486 14517
intro 14518
+ 11868 1
= 14520 69
imp 14521 89
all 14522
imp 14523 89
= 289 11868
imp 14525 89
all 14526
imp 14527 89
= 14520 5
imp 14529 89
all 14530
imp 14531 89
imp 14532 302
imp 14528 14533
spec 3033 11868 3034
spec 14534 59 14535
= 51 11868
= 51 1
imp 14538 302
spec 110 51 1436
spec 14539 11868 14540
= 1 11868
refl 11868
law 14543
subst 14542 11868 51 11883 14544
mp 14537 14541 14545
mp 14528 14536 14546
= 14520 148
imp 14548 89
all 14549
imp 14550 89
imp 302 14551
imp 550 14552
= 9325 2971
imp 14554 89
all 14555
imp 14556 89
imp 108 14557
imp 417 14558
all 14559
spec 9340 5 9341
spec 14560 51 14561
spec 14553 1 14562
mp 298 14563 1436
mp 302 14564 1436
mp 14524 14547 14565
intro 14566
intro 14567
gen 14568
gen 14569
mp 310 14519 14570
intro 14571
imp 97 293
spec 175 0 1436
spec 14573 1 14574
mp 97 14575 4999
gen 14576
mp 294 14572 14577
intro 14578
= 51 225
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 223 14584
imp 14585 89
= 51 244
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 242 14591
imp 14592 89
s 2862
+ 14594 1
= 14595 258
imp 14596 89
all 14597
imp 14598 89
+ 263 2862
= 51 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14599 14605
imp 14606 89
imp 14593 14607
imp 236 14608
all 14609
all 14610
imp 14586 89
imp 14611 14612
imp 14613 89
imp 14614 89
imp 14586 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
spec 285 51 1436
s 11868
= 217 14622
imp 14623 89
all 14624
imp 14625 89
* 1 14622
+ 14627 51
= 51 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14626 14633
imp 14634 89
* 168 51
s 14636
= 7 14637
imp 14638 89
all 14639
imp 14640 89
* 1 14637
+ 14642 5
= 51 14643
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 14641 14648
imp 14649 89
+ 5639 1
* 256 51
s 14652
= 14651 14653
imp 14654 89
all 14655
imp 14656 89
* 1 14653
+ 14658 5620
= 51 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14657 14664
imp 14665 89
imp 14650 14666
imp 236 14667
all 14668
all 14669
imp 14635 89
imp 14670 14671
imp 14672 89
imp 14673 89
imp 14635 14674
imp 14675 89
spec 14618 51 1436
+ 216 0
= 14678 14622
spec 14624 0 1436
= 14678 1
+ 51 51
= 1 14622
= 14622 1
= 1 14682
= 14682 1
+ 51 0
s 14687
= 14688 193
add0 51
law 14690
refl 14688
law 14692
subst 14689 14687 51 14691 14693
addS 51 0
law 14695
subst 14686 14688 216 14694 14696
refl 14682
law 14698
subst 14685 14682 216 14697 14699
= 14622 193
refl 14622
law 14702
subst 14701 11868 51 11883 14703
subst 14684 216 14682 14700 14704
subst 14683 14622 14682 14705 14703
+ 14682 0
add0 14682
law 14708
= 14678 12317
refl 14678
law 14711
subst 14710 216 14682 14700 14712
subst 14681 14707 14682 14709 14713
subst 14681 14682 14622 14706 14714
mp 14679 14680 14715
intro 14716
mp 14626 1436 14717
* 0 14622
+ 14719 51
= 51 14720
spec 14630 0 1436
= 1 14720
= 14720 1
+ 0 51
spec 3 51 1436
= 14720 5631
= 14719 1
* 0 14682
spec 49 14682 1436
= 14719 48
refl 14719
law 14732
subst 14731 14622 14682 14705 14733
subst 14728 14729 0 14730 14734
refl 14720
law 14736
subst 14727 14719 0 14735 14737
subst 14724 14725 51 14726 14738
subst 14723 14720 51 14739 14737
mp 14721 14722 14740
intro 14741
mp 14632 14718 14742
intro 14743
mp 14635 1436 14744
mp 14670 1436 7765
mp 14635 14746 14744
intro 14747
mp 14673 14745 14748
intro 14749
mp 14676 14677 14750
intro 14751
mp 14620 14621 14752
intro 14753
gen 14754
mp 288 14579 14755
intro 14756
spec 2861 1 2863
spec 11348 5 14758
spec 6647 1 6648
mp 108 14760 1436
mp 187 14761 1436
mp 186 14759 14762
mp 204 14763 1436
mp 7746 7747 14764
intro 14765
dne 14766
intro 14767
intro 14768
gen 14769
gen 14770
mp 215 14757 14771
intro 14772
mp 192 13795 1436
spec 942 1 1436
+ 618 5
= 14776 1
= 1 133
refl 135
law 14779
subst 14778 135 17 1436 14780
subst 4866 17 135 14781 4874
= 14776 128
+ 51 4419
+ 112 193
+ 127 6
= 1 14786
= 14786 1
+ 127 2897
= 14789 1
+ 51 4471
= 14791 289
spec 5802 1 5803
refl 4450
law 14794
subst 14792 113 4419 14793 14795
+ 127 289
+ 51 128
= 14797 14798
spec 10185 51 10186
spec 14799 1 14800
subst 14790 4450 14784 14796 14801
= 14786 128
refl 14785
law 14804
subst 14803 193 289 12331 14805
subst 14788 4449 14784 14802 14806
subst 14787 14785 14784 14807 14805
+ 4393 1
+ 4447 5
= 14810 1
+ 4447 1
= 14812 14798
spec 11743 112 11744
spec 14813 1 14814
subst 14811 4450 14784 14796 14815
= 14776 13
refl 722
law 14818
subst 14817 356 4393 5821 14819
subst 14777 14809 14784 14816 14820
subst 14777 14784 14785 14808 14821
subst 14783 193 5 13034 14822
subst 14777 135 17 14782 14823
mp 11343 14775 14824
intro 14825
mp 944 1436 14826
intro 14827
gen 14828
mp 196 14774 14829
intro 14830
dne 14831
mp 11346 1436 14832
intro 14833
= 112 113
subst 14835 0 1 3444 4141
subst 5906 25 5 1436 14836
mp 37 1436 14837
intro 14838
dne 14839
mp 11346 1436 14840
intro 14841
mp 192 14834 14842
intro 14843
dne 14844
mp 11346 1436 14845
intro 14846
gen 14847
mp 107 1436 14848
intro 14849
dne 14850
intro 14851
intro 14852
gen 14853
gen 14854
mp 211 14773 14855
intro 14856
imp 186 89
= 8 168
imp 14859 89
all 14860
imp 14861 89
imp 14858 14862
all 14863
imp 206 14864
all 14865
imp 97 89
imp 14867 14131
all 14868
ind 206
mp 97 1436 4999
intro 14871
dne 14872
intro 14873
gen 14874
mp 14869 14870 14875
= 25 356
imp 14877 89
all 14878
imp 14879 89
spec 175 1 1436
spec 174 17 14881
imp 14188 421
spec 14883 1 1436
= 619 6
imp 14885 89
all 14886
imp 14887 89
imp 692 14888
spec 175 17 1436
spec 14889 1 14890
mp 121 14891 1436
subst 1792 193 5 13034 14892
mp 11346 1436 14893
intro 14894
mp 345 14884 14895
mp 337 14882 14896
subst 14184 193 5 13034 14897
mp 14880 1436 14898
intro 14899
gen 14900
mp 196 14774 14901
intro 14902
dne 14903
mp 14862 1436 14904
intro 14905
spec 97 6 1436
subst 14114 0 1 3444 14907
mp 14862 1436 14908
intro 14909
mp 192 14906 14910
intro 14911
dne 14912
intro 14913
gen 14914
intro 14915
gen 14916
mp 14866 14876 14917
mp 207 14857 14918
intro 14919
= 193 0
imp 14921 89
= 6 193
imp 14923 89
all 14924
imp 14925 89
imp 14922 14926
imp 198 14927
all 14928
= 0 193
imp 14930 89
all 14931
imp 14932 89
imp 1408 14933
ind 198
dne 1699
intro 14936
mp 14934 14935 14937
= 193 193
spec 14924 1 1436
refl 193
law 14941
mp 14939 14940 14942
intro 14943
intro 14944
intro 14945
gen 14946
mp 14929 14938 14947
mp 199 14920 14948
intro 14949
mp 186 14759 1436
subst 1571 5 1 1436 1573
mp 1568 1570 14952
mp 204 14951 14953
mp 7746 7747 14954
intro 14955
intro 14956
gen 14957
gen 14958
mp 190 14950 14959
intro 14960
nz 1
law 14962
+ 5 193
= 14964 2907
+ 1 6
= 14966 12317
= 6 0
imp 14967 14968
+ 1 168
= 14970 13
= 168 5
imp 14971 14972
all 14973
spec 46 193 1436
spec 14974 0 14975
spec 14969 5 14976
+ 17 6
= 14978 1
= 1 2909
refl 2907
law 14981
subst 14980 2907 5 2913 14982
subst 12288 5 2907 14983 1436
+ 17 2897
= 14985 1
+ 17 289
= 14987 12297
spec 10029 51 10030
spec 14988 1 14989
subst 14986 11207 12285 12295 14990
= 14978 25
refl 14964
law 14993
subst 14992 193 289 12331 14994
subst 14979 11206 12285 14991 14995
subst 14979 12285 7 12307 14996
subst 14979 7 2907 14984 14997
mp 14965 14977 14998
mp 14921 14963 14999
mp 89 1436 15000
intro 15001
gen 15002
mp 179 1436 15003
intro 15004
dne 15005
intro 15006
gen 15007
mp 182 14961 15008
intro 15009
spec 14464 1 1436
+ 356 5
= 15012 193
= 1 135
refl 25
law 15015
subst 15014 25 5 1436 15016
subst 1571 5 25 15017 1573
= 15012 1
+ 51 42
s 25
s 135
= 1 15022
= 15022 1
+ 42 51
+ 5 112
+ 15026 51
= 15027 1
+ 1 4391
spec 11208 17 11210
+ 1 2904
+ 5 4423
= 15032 8
refl 15031
law 15034
subst 15033 2904 4391 4422 15035
+ 15026 1
= 15037 10027
spec 22 17 9738
spec 15038 51 15039
subst 15028 15031 15029 15036 15040
subst 15028 15029 15020 15030 15041
s 42
= 1 15027
+ 42 0
s 15045
+ 15026 0
s 15047
= 15048 193
add0 42
law 15050
refl 15046
law 15052
subst 15049 15045 42 15051 15053
addS 42 0
law 15055
subst 15028 15046 15043 15054 15056
refl 15025
law 15058
subst 15044 15025 15043 15057 15059
= 15022 193
spec 4420 1 4421
refl 15021
law 15063
subst 15061 25 42 15062 15064
subst 15024 15043 15025 15060 15065
subst 15024 15025 15020 15042 15066
subst 15023 15021 15020 15067 15064
+ 4393 5
= 15069 1
+ 51 135
= 15071 289
refl 12297
law 15073
subst 15072 25 42 15062 15074
= 14809 4450
spec 11743 17 11744
spec 15076 1 15077
subst 15070 12297 15020 15075 15078
= 15012 13
refl 169
law 15081
subst 15080 168 4391 4437 15082
subst 15019 12296 15020 15079 15083
subst 15019 15020 15021 15068 15084
subst 15013 25 5 15018 15085
mp 170 15011 15086
intro 15087
mp 14466 1436 15088
intro 15089
gen 15090
mp 107 1436 15091
intro 15092
dne 15093
intro 15094
gen 15095
gen 15096
mp 176 15010 15097
intro 15098
spec 130 1 1436
+ 113 5
= 15101 18
= 4472 113
= 4471 112
imp 15103 15104
= 7199 8
= 7198 5
imp 15106 15107
all 15108
spec 40 113 1436
spec 15109 17 15110
spec 15105 5 15111
+ 4471 17
= 15113 1
+ 1 15026
+ 133 5
= 1 15116
= 15116 1
+ 4386 5
= 15119 1
+ 5 4419
spec 32 112 10045
+ 17 4471
= 15123 25
refl 10027
law 15125
subst 15124 113 4419 14793 15126
+ 4386 1
+ 17 128
= 15128 15129
spec 9695 112 9696
spec 15130 1 15131
subst 15120 10027 15121 15127 15132
subst 15120 15121 15115 15122 15133
= 15116 13
spec 5802 5 5803
refl 159
law 15137
subst 15135 135 15026 15136 15138
subst 15118 15037 15115 15134 15139
subst 15117 159 15115 15140 15138
+ 4419 5
+ 5 127
+ 15143 17
= 15144 1
+ 1 135
+ 5 133
= 15147 8
refl 15146
law 15149
subst 15148 135 15026 15136 15150
+ 15143 1
= 15152 4453
spec 22 112 9738
spec 15153 5 15154
subst 15145 15146 15115 15151 15155
= 15113 42
refl 15101
law 15158
subst 15157 113 4419 14793 15159
subst 15114 15142 15115 15156 15160
subst 15114 15115 159 15141 15161
subst 15114 159 18 1436 15162
mp 15102 15112 15163
mp 114 15100 15164
intro 15165
mp 132 1436 15166
intro 15167
gen 15168
mp 162 1436 15169
intro 15170
dne 15171
intro 15172
gen 15173
gen 15174
gen 15175
mp 167 15099 15176
intro 15177
= 5711 146
imp 15179 89
all 15180
imp 15181 89
= 5723 1125
imp 15183 89
all 15184
imp 15185 89
+ 5620 1360
+ 1125 15187
= 15188 146
spec 15184 15187 1436
+ 5625 64
+ 4236 15191
= 15192 1032
= 1 9582
refl 532
law 15195
subst 15194 532 127 1436 15196
subst 8532 127 532 15197 8534
* 9582 5
+ 5625 15199
+ 4236 15200
* 9582 1
= 15201 15202
= 1 4471
refl 113
law 15205
subst 15204 113 17 1436 15206
subst 4866 17 113 15207 4874
= 15201 1
+ 5620 854
+ 3053 15210
+ 64 15211
* 532 113
* 9582 4471
= 1 15214
= 15214 1
+ 5 252
* 15217 4419
+ 17 569
* 15219 15143
= 15220 1
+ 64 5620
+ 3053 854
+ 15222 15223
+ 2362 5625
+ 894 6103
+ 15225 15226
= 15227 1
+ 5620 15223
+ 64 15229
+ 5625 15226
+ 2362 15231
= 15232 10434
+ 5625 9665
+ 894 5626
= 15234 15235
spec 12733 3053 12734
spec 15236 854 15237
refl 15230
law 15239
subst 15233 15229 15211 15238 15240
+ 15225 1
+ 2362 5626
= 15242 15243
spec 10544 5620 10545
spec 15244 15223 15245
subst 15228 15230 15212 15241 15246
* 5 4419
* 252 4419
+ 15248 15249
* 17 15143
* 569 15143
+ 15251 15252
= 15253 1
+ 15222 15249
+ 15225 15252
= 15256 15242
= 15252 1
+ 1317 1125
+ 2979 4236
= 15260 1
+ 3053 1125
+ 894 4236
= 15263 9665
spec 10255 112 10256
refl 15262
law 15266
subst 15264 1125 854 15265 15267
+ 1 4236
= 15260 15269
refl 15259
law 15271
subst 15270 1317 3053 10257 15272
subst 15261 15262 15223 15268 15273
* 569 8
+ 2979 1537
= 15275 15276
* 576 8
+ 2987 1986
= 15278 15279
all 15280
spec 74 252 1436
spec 15281 1 15282
spec 15277 112 15283
subst 15258 15259 15223 15274 15284
refl 15255
law 15286
subst 15257 15249 15223 15285 15287
+ 1 15252
= 15253 15289
= 15251 1
+ 59 5620
+ 69 5625
= 15293 5627
refl 15292
law 15295
subst 15294 59 64 11788 15296
spec 9806 1 9807
spec 72 112 15298
subst 15291 15292 15222 15297 15299
refl 15250
law 15301
subst 15290 15248 15222 15300 15302
subst 15254 15255 15224 15288 15303
* 15219 1
+ 70 1537
= 15305 15306
* 135 1
+ 311 59
= 15308 15309
all 15310
spec 80 5 1436
spec 15311 252 15312
spec 15307 4419 15313
subst 15221 15250 15224 15304 15314
subst 15221 15224 15212 15247 15315
* 15217 113
* 15219 4471
= 15318 15305
refl 15317
law 15320
subst 15319 113 4419 14793 15321
* 1 4471
= 15214 15323
spec 9898 5 9899
refl 15213
law 15326
subst 15324 532 15217 15325 15327
subst 15216 15317 15218 15322 15328
subst 15216 15218 15212 15316 15329
subst 15215 15213 15212 15330 15327
+ 3053 5620
+ 64 15332
+ 854 15333
+ 894 5625
+ 2362 15335
+ 6103 15336
= 15337 1
+ 854 15332
+ 64 15339
+ 6103 15335
+ 2362 15341
= 15342 10434
= 15341 1
+ 854 5620
+ 3053 15345
+ 6103 5625
+ 894 15347
= 15348 9665
+ 6103 1
+ 1 6103
= 15350 15351
spec 15 854 1436
spec 15352 5620 15353
refl 15346
law 15355
subst 15349 15345 15210 15354 15356
+ 6103 9665
+ 894 15350
= 15358 15359
+ 6130 8
+ 6130 1
+ 5 15362
= 15361 15363
all 15364
spec 34 854 1436
spec 15365 3053 15366
spec 15360 5620 15367
subst 15344 15346 15211 15357 15368
refl 15340
law 15370
subst 15343 15339 15211 15369 15371
+ 6103 10434
+ 2362 15350
= 15373 15374
spec 15365 64 15366
spec 15375 15332 15376
subst 15338 15340 15212 15372 15377
* 532 1
+ 5620 15379
+ 854 15380
+ 6103 15200
= 15382 15350
= 15200 1
+ 64 3053
+ 5620 15385
+ 2362 894
+ 5625 15387
= 15388 1
+ 5620 3053
+ 64 15390
+ 5625 894
+ 2362 15392
= 15393 10434
spec 5628 3053 5629
refl 15391
law 15396
subst 15394 15390 15332 15395 15397
+ 5625 10434
= 15399 15243
spec 12733 64 12734
spec 15400 3053 15401
subst 15389 15391 15333 15398 15402
= 15200 5626
= 15199 1
* 15217 1
* 15219 5
= 15407 1
+ 59 1317
+ 69 2979
= 15410 1
+ 64 1317
+ 2362 2979
= 15413 10434
refl 15412
law 15415
subst 15414 1317 3053 10257 15416
= 15410 10261
refl 15409
law 15419
subst 15418 59 64 11788 15420
subst 15411 15412 15385 15417 15421
spec 15307 1 15313
subst 15408 15409 15385 15422 15423
= 15199 64
refl 15379
law 15426
subst 15425 532 15217 15325 15427
subst 15405 15406 15385 15424 15428
refl 15380
law 15430
subst 15404 15379 15385 15429 15431
subst 15384 15386 15333 15403 15432
refl 15381
law 15434
subst 15383 15380 15333 15433 15435
+ 1 15200
= 15201 15437
+ 1125 15380
refl 15439
law 15440
subst 15438 1125 854 15265 15441
subst 15209 15381 15334 15436 15442
subst 15209 15334 15212 15378 15443
subst 15209 15212 15213 15331 15444
subst 15203 113 17 15208 15445
subst 15193 532 127 15198 15446
mp 15189 15190 15447
intro 15448
mp 15186 1436 15449
intro 15450
gen 15451
mp 116 1436 15452
intro 15453
dne 15454
mp 15182 1436 15455
intro 15456
gen 15457
mp 131 1436 15458
intro 15459
dne 15460
intro 15461
intro 15462
gen 15463
gen 15464
gen 15465
gen 15466
mp 158 15178 15467
intro 15468
+ 4383 1
= 15470 133
imp 15471 89
all 15472
imp 15473 89
+ 1128 1
= 15475 4383
imp 15476 89
all 15477
imp 15478 89
+ 4383 8
= 15480 133
spec 15477 8 1436
+ 1128 18
= 15483 4419
+ 9582 1
= 15483 15485
= 15483 1
+ 5 4444
+ 1 15488
+ 532 113
+ 9582 4471
= 1 15491
= 15491 1
+ 15217 4419
+ 15219 15143
= 15495 1
+ 1 4444
+ 5 15497
spec 32 4444 10045
+ 252 4419
+ 5 15500
+ 569 15143
+ 17 15502
= 15503 25
= 15502 1
+ 1 4383
+ 5 1128
= 15507 8
spec 9898 112 9899
refl 15506
law 15510
subst 15508 4383 4444 15509 15511
+ 576 8
+ 5 1914
= 15513 15514
all 15515
spec 34 252 1436
spec 15516 1 15517
spec 4411 112 15518
subst 15505 15506 15497 15512 15519
refl 15501
law 15521
subst 15504 15500 15497 15520 15522
+ 15219 1
+ 17 1491
= 15524 15525
spec 9695 252 9696
spec 15526 4419 15527
subst 15496 15501 15498 15523 15528
subst 15496 15498 15489 15499 15529
+ 15217 113
+ 15219 4471
= 15532 15524
refl 15531
law 15534
subst 15533 113 4419 14793 15535
+ 1 4471
= 15491 15537
refl 15490
law 15539
subst 15538 532 15217 15325 15540
subst 15493 15531 15494 15536 15541
subst 15493 15494 15489 15530 15542
subst 15492 15490 15489 15543 15540
+ 4444 13
+ 127 569
+ 15546 9747
= 15547 1
+ 1 15217
+ 112 15549
+ 5 15219
+ 127 15551
= 15552 1
+ 112 15217
+ 1 15554
+ 127 15219
+ 5 15556
= 15557 8
+ 127 25
= 15559 15129
spec 10185 5 10186
spec 15560 252 15561
refl 15555
law 15563
subst 15558 15554 15488 15562 15564
spec 4454 15217 10193
subst 15553 15555 15489 15565 15566
+ 252 13
+ 112 15568
+ 569 9747
+ 127 15570
= 15571 128
= 15570 1
+ 1 532
+ 5 9582
= 15575 8
refl 15574
law 15577
subst 15576 532 15217 15325 15578
spec 4411 5 15518
subst 15573 15574 15549 15579 15580
refl 15569
law 15582
subst 15572 15568 15549 15581 15583
+ 15546 1
+ 127 1491
= 15585 15586
+ 532 1
= 15588 10182
all 15589
spec 23 112 1436
spec 15590 252 15591
spec 15587 13 15592
subst 15548 15569 15550 15584 15593
subst 15548 15550 15489 15567 15594
+ 4444 8
+ 15546 18
= 15597 15585
refl 15596
law 15599
subst 15598 8 13 9987 15600
+ 1 18
= 15483 15602
refl 15480
law 15604
subst 15603 4383 4444 15509 15605
subst 15487 15596 15545 15601 15606
subst 15487 15545 15489 15595 15607
subst 15487 15489 15490 15544 15608
subst 15486 113 17 15208 15609
subst 15484 532 127 15198 15610
mp 15481 15482 15611
intro 15612
mp 15479 1436 15613
intro 15614
gen 15615
mp 116 1436 15616
intro 15617
dne 15618
mp 15474 1436 15619
intro 15620
gen 15621
mp 131 1436 15622
intro 15623
dne 15624
intro 15625
intro 15626
gen 15627
gen 15628
gen 15629
gen 15630
mp 145 15469 15631
intro 15632
= 4452 17
spec 14380 8 1436
+ 252 18
= 15636 1
= 15636 13
= 1 7198
subst 15639 4471 112 1436 7328
refl 112
law 15641
subst 11534 112 4471 15640 15642
+ 1 15143
+ 7198 5
= 1 15645
= 15645 1
+ 7507 5
= 15648 1
+ 5 5801
spec 32 127 10045
+ 17 532
= 15652 25
spec 4400 1 4401
refl 4453
law 15655
subst 15653 128 5801 15654 15656
+ 7507 1
+ 17 1255
= 15658 15659
spec 9695 127 9696
spec 15660 1 15661
subst 15649 4453 15650 15657 15662
subst 15649 15650 15644 15651 15663
= 15645 13
spec 4400 5 4401
refl 4472
law 15667
subst 15665 4471 15143 15666 15668
subst 15647 15152 15644 15664 15669
subst 15646 4472 15644 15670 15668
+ 127 13
+ 252 9747
= 15673 1
+ 5 7198
= 15675 8
refl 15537
law 15677
subst 15676 4471 15143 15666 15678
spec 4412 1 4413
spec 10184 5 15680
subst 15674 15537 15644 15679 15681
= 15636 1255
refl 4452
law 15684
subst 15683 8 13 9987 15685
subst 15637 15672 15644 15682 15686
subst 15637 15644 4472 15671 15687
subst 15638 4471 112 15643 15688
subst 15637 113 17 15208 15689
mp 15634 15635 15690
intro 15691
mp 14382 1436 15692
intro 15693
gen 15694
mp 116 1436 15695
intro 15696
dne 15697
mp 9253 1436 15698
intro 15699
gen 15700
mp 116 1436 15701
intro 15702
dne 15703
intro 15704
intro 15705
gen 15706
gen 15707
gen 15708
mp 126 15633 15709
intro 15710
= 2907 1
spec 106 0 1436
= 2909 1
subst 15714 5 1 1436 2913
mp 15712 15713 15715
intro 15716
intro 15717
gen 15718
gen 15719
mp 111 15711 15720
intro 15721
= 5631 193
spec 100 51 1436
= 1 6
subst 15725 193 289 12331 14942
subst 12316 289 193 15726 12314
mp 15723 15724 15727
intro 15728
gen 15729
mp 103 15722 15730
intro 15731
spec 95 1 1436
spec 3 1 1436
mp 3 15733 15734
intro 15735
gen 15736
mp 98 15732 15737
intro 15738
= 12317 1
spec 90 0 1436
mp 15740 15741 12321
intro 15742
gen 15743
mp 93 15739 15744
intro 15745
* 69 193
* 5 193
* 17 15748
= 15747 15749
imp 84 15750
all 15751
* 59 0
* 1 0
* 5 15754
= 15753 15755
ind 84
* 69 0
= 15758 1
* 5 0
= 5014 70
= 1 15760
mul0 1
law 15763
refl 15754
law 15765
subst 15762 15754 0 15764 15766
refl 15760
law 15768
subst 15761 0 15754 15767 15769
= 1 5014
mul0 5
law 15772
subst 15771 15760 0 15773 15769
subst 2272 15760 15755 15770 15774
mul0 59
law 15776
subst 15759 0 15755 15775 15777
mp 15756 15757 15778
* 406 6
= 15780 1
+ 82 69
* 406 5
+ 15783 406
= 15784 1
+ 83 69
+ 12956 406
= 15787 1
+ 59 5
* 17 15789
+ 69 17
* 112 15791
= 15792 311
* 17 6
= 1 15794
mulS 5 1
law 15796
refl 15748
law 15798
subst 15795 15748 15789 15797 15799
refl 15790
law 15801
subst 15793 15789 15748 15800 15802
= 1 15792
+ 69 1
* 112 15805
+ 12956 311
= 15806 15807
spec 10610 59 10611
spec 15808 5 15809
subst 15804 15790 15786 15810 15802
subst 15788 15790 15749 15803 15811
= 15784 12090
refl 15782
law 15814
subst 15813 82 83 1436 15815
subst 15785 15786 15749 15812 15816
mulS 69 1
law 15818
subst 15781 15782 15749 15817 15819
intro 15820
gen 15821
mp 15752 15779 15822
gen 15823
gen 15824
mp 87 15746 15825
intro 15826
+ 112 17
* 15828 5
= 15829 1
* 1 18
* 5 15828
= 15832 1
+ 1308 64
+ 5620 2362
= 15835 1
+ 70 64
+ 148 2362
= 15838 4958
spec 66 1 1436
spec 65 5 15840
refl 15837
law 15842
subst 15839 64 59 15841 15843
+ 1 2362
= 15835 15845
spec 65 17 15840
refl 15834
law 15848
subst 15846 1308 70 15847 15849
subst 15836 15837 77 15844 15850
* 5 113
+ 5620 59
= 15852 15853
spec 73 17 9842
spec 15854 5 15855
subst 15833 15834 77 15851 15856
* 15828 1
* 1 15828
= 15858 15859
spec 66 18 1436
spec 15860 1 15861
subst 15830 15831 77 15857 15862
gen 15863
gen 15864
gen 15865
mp 81 15827 15866
intro 15867
* 17 14964
* 17 193
+ 69 15870
= 15869 15871
imp 72 15872
all 15873
* 5 12317
+ 59 15760
= 15875 15876
ind 72
* 17 2907
= 15879 1
= 69 1
+ 59 0
+ 69 0
= 15883 15805
refl 15882
law 15885
subst 15884 0 15760 15774 15886
= 1 15883
add0 59
law 15889
subst 15888 15882 59 15890 15886
subst 15881 15882 15876 15887 15891
= 15879 70
refl 15875
law 15894
subst 15893 12317 1 12321 15895
subst 15880 59 15876 15892 15896
mp 15877 15878 15897
* 112 14978
= 15899 1
* 17 9
s 18
* 112 15902
= 15903 1
+ 68 17
* 112 18
+ 15906 112
= 15907 1
+ 71 17
+ 406 148
+ 15910 112
= 15911 1
+ 70 17
+ 69 15913
+ 148 112
+ 406 15915
+ 406 1
= 15916 15917
* 112 6
= 1 15919
mulS 17 1
law 15921
refl 15870
law 15923
subst 15920 15870 15913 15922 15924
refl 15914
law 15926
subst 15918 15913 15870 15925 15927
+ 15910 1
+ 406 4958
= 15929 15930
+ 4010 5
+ 15932 1
+ 4010 8
= 15933 15934
all 15935
spec 23 69 1436
spec 15936 70 15937
spec 15931 17 15938
subst 15912 15914 15871 15928 15939
= 15907 4419
refl 15905
law 15942
subst 15941 68 71 1436 15943
subst 15908 15909 15871 15940 15944
mulS 17 8
law 15946
subst 15904 15905 15871 15945 15947
= 15899 311
addS 5 1
law 15950
refl 15869
law 15952
subst 15949 14964 9 15951 15953
subst 15900 15901 15871 15948 15954
intro 15955
gen 15956
mp 15874 15898 15957
gen 15958
gen 15959
mp 75 15868 15960
intro 15961
= 15748 13816
imp 65 15963
all 15964
= 15754 48
ind 65
= 15760 1
* 0 5
= 1 15969
spec 49 1 1436
refl 48
law 15972
subst 15970 48 0 15971 15973
subst 15968 0 48 15974 15764
mp 15966 15967 15975
= 15794 1
= 15791 1
+ 64 5
* 6 17
= 1 15980
spec 62 1 1436
spec 61 5 15982
refl 13816
law 15984
subst 15981 13816 15979 15983 15985
= 15791 42
refl 15789
law 15988
subst 15987 59 64 1436 15989
subst 15978 15979 13816 15986 15990
subst 15977 15789 13816 15991 15797
intro 15992
gen 15993
mp 15965 15976 15994
gen 15995
mp 67 15962 15996
intro 15997
* 6 193
+ 15748 193
= 15999 16000
imp 61 16001
all 16002
+ 15754 0
= 13940 16004
ind 61
= 13944 1
+ 15760 0
= 1 16008
add0 15754
law 16010
refl 16004
law 16012
subst 16009 16004 15754 16011 16013
subst 2272 15754 16004 16014 15767
subst 16007 0 16004 16015 13948
mp 16005 16006 16016
* 168 6
= 16018 1
+ 12539 168
= 16020 1
+ 60 6
+ 69 5
+ 16023 168
= 16024 1
+ 60 5
s 16026
+ 16023 17
s 16028
= 16029 1
+ 15789 1
s 16031
+ 15791 5
s 16033
= 16034 1
+ 15789 193
+ 15791 6
= 16037 14966
refl 16036
law 16039
subst 16038 15789 15748 15800 16040
= 1 16037
addS 15789 1
law 16043
subst 16042 16036 16032 16044 16040
subst 16035 16036 16000 16041 16045
= 16029 193
+ 16023 1
+ 15805 5
= 16048 16049
+ 502 1
+ 15917 5
= 16051 16052
all 16053
spec 29 59 1436
spec 16054 1 16055
spec 16050 5 16056
refl 16027
law 16058
subst 16047 16026 16031 16057 16059
subst 16030 16032 16000 16046 16060
addS 60 5
law 16062
subst 16025 16027 16000 16061 16063
= 16020 14970
subst 16065 58 60 1436 14068
subst 16021 16022 16000 16064 16066
mulS 6 1
law 16068
subst 16019 14066 16000 16067 16069
intro 16070
gen 16071
mp 16003 16017 16072
gen 16073
mp 63 15998 16074
intro 16075
* 51 193
= 16077 193
imp 56 16078
all 16079
* 51 0
= 16081 0
ind 56
mul0 51
law 16084
mp 16082 16083 16085
* 51 6
= 16087 1
+ 55 51
+ 218 51
= 16090 1
+ 55 0
s 16092
+ 218 0
s 16094
= 16095 1
s 55
= 219 193
refl 16097
law 16099
subst 16098 55 1 1436 16100
= 16095 193
add0 55
law 16103
refl 16093
law 16105
subst 16102 16092 55 16104 16106
subst 16096 16097 193 16101 16107
addS 55 0
law 16109
subst 16091 16093 193 16108 16110
mulS 51 1
law 16112
subst 16088 16089 193 16111 16113
intro 16114
gen 16115
mp 16080 16086 16116
mp 57 16076 16117
intro 16118
= 9789 1
+ 15754 1
+ 15760 5
= 16122 1
= 16122 13
refl 16121
law 16125
subst 16124 15754 0 15764 16126
subst 16123 2 1 15734 16127
mulS 1 0
law 16129
subst 16120 16121 1 16128 16130
gen 16131
mp 54 16119 16132
intro 16133
* 0 193
= 16135 0
imp 49 16136
all 16137
* 0 0
= 16139 0
ind 49
mul0 0
law 16142
mp 16140 16141 16143
* 0 6
= 16145 1
+ 48 0
+ 15969 0
= 16148 1
add0 48
law 16150
subst 16149 48 0 1436 16151
mulS 0 1
law 16153
subst 16146 16147 0 16152 16154
intro 16155
gen 16156
mp 16138 16144 16157
mp 50 16134 16158
intro 16159
= 113 25
imp 16161 4862
= 128 8
= 127 5
imp 16163 16164
all 16165
spec 40 17 1436
spec 16166 5 16167
spec 16162 1 16168
= 135 1
= 15026 1
spec 14 5 12313
subst 16171 13 8 16172 1436
subst 16170 42 8 16173 15062
mp 36 16169 16174
intro 16175
gen 16176
gen 16177
gen 16178
mp 47 16160 16179
intro 16180
+ 17 193
= 16182 14964
imp 16183 37
imp 38 16184
all 16185
= 2907 12317
imp 16187 104
ind 38
subst 15714 12317 1 12321 1436
subst 4761 2907 1 16190 14983
intro 16191
mp 16188 16189 16192
= 15021 9
inj 25 8
law 16195
+ 112 6
= 16197 1
subst 16198 14964 9 15951 1436
= 1 16197
addS 17 1
law 16201
refl 16182
law 16203
subst 16200 16182 15021 16202 16204
subst 15024 16182 9 16199 16205
mp 16194 16196 16206
mp 36 1436 16207
intro 16208
intro 16209
gen 16210
mp 16186 16193 16211
gen 16212
gen 16213
mp 41 16181 16214
intro 16215
+ 112 18
= 16217 1
+ 15828 5
= 16219 1
+ 9747 1
+ 17 112
+ 16222 1
= 16223 10461
spec 9695 17 9696
spec 16224 1 16225
= 16219 13
spec 4420 5 4421
refl 19
law 16229
subst 16227 18 9747 16228 16230
subst 16220 16221 31 16226 16231
= 1 16219
+ 15828 1
= 16234 10460
spec 4474 5 4475
spec 16235 1 16236
subst 16233 19 20 16237 16230
subst 16218 19 31 16232 16238
gen 16239
gen 16240
gen 16241
mp 35 16216 16242
intro 16243
+ 17 13
+ 135 17
= 1 16246
spec 4474 1 4475
spec 9694 5 16248
refl 26
law 16250
subst 16247 26 16245 16249 16251
= 16217 113
refl 20
law 16254
subst 16253 8 13 9987 16255
subst 16218 16245 26 16252 16256
subst 16220 20 26 16257 16237
gen 16258
gen 16259
gen 16260
mp 30 16244 16261
intro 16262
+ 18 193
+ 17 14964
= 16264 16265
imp 21 16266
all 16267
+ 8 0
+ 5 12317
= 16269 16270
ind 21
+ 18 0
= 16273 1
= 18 25
= 1 2907
refl 12317
law 16277
subst 16276 12317 1 12321 16278
refl 8
law 16280
subst 16275 1 12317 16279 16281
add0 8
law 16283
subst 16274 8 16270 16282 16284
mp 16271 16272 16285
+ 15828 6
= 16287 1
s 19
s 16219
= 16290 1
s 20
s 16217
= 16293 1
+ 17 9
+ 112 15902
= 16296 113
= 1 14978
subst 16298 14964 9 15951 14994
refl 16295
law 16300
subst 16297 9 14964 16299 16301
= 1 16296
addS 17 8
law 16304
subst 16303 16295 16292 16305 16301
subst 16294 16295 16265 16302 16306
= 16290 193
refl 16289
law 16309
subst 16308 19 20 1436 16310
subst 16291 16292 16265 16307 16311
addS 18 1
law 16313
subst 16288 16289 16265 16312 16314
intro 16315
gen 16316
mp 16268 16286 16317
gen 16318
gen 16319
mp 24 16263 16320
intro 16321
= 14964 12280
imp 14 16323
all 16324
= 12317 2
ind 14
+ 0 5
= 1 16328
refl 2
law 16330
subst 16329 2 1 15734 16331
subst 15712 1 2 16332 12321
mp 16326 16327 16333
= 15902 1
s 13
= 1 12283
spec 11 1 1436
spec 10 5 16338
subst 16337 12280 16336 16339 12333
= 15902 193
refl 9
law 16342
subst 16341 8 13 1436 16343
subst 16335 16336 12280 16340 16344
subst 14979 9 12280 16345 15951
intro 16346
gen 16347
mp 16325 16334 16348
gen 16349
mp 16 16322 16350
intro 16351
+ 6 193
s 14964
= 16353 16354
imp 10 16355
all 16356
+ 193 0
= 16358 12318
ind 10
+ 6 0
= 16361 1
subst 14923 1 12317 16279 14942
add0 193
law 16364
subst 16362 193 12318 16363 16365
mp 16359 16360 16366
+ 168 6
= 16368 1
s 7
s 12286
= 16371 1
s 9
s 15902
= 16374 193
refl 16373
law 16376
subst 16375 9 14964 16299 16377
= 16371 193
refl 16370
law 16380
subst 16379 7 9 1436 16381
subst 16372 16373 16354 16378 16382
addS 6 1
law 16384
subst 16369 16370 16354 16383 16385
intro 16386
gen 16387
mp 16357 16367 16388
gen 16389
mp 12 16352 16390
intro 16391
+ 0 193
= 16393 193
imp 3 16394
all 16395
+ 0 0
= 16397 0
ind 3
add0 0
law 16400
mp 16398 16399 16401
+ 0 6
= 16403 1
s 2
s 16328
= 16406 193
refl 16405
law 16408
subst 16407 2 1 1436 16409
addS 0 1
law 16411
subst 16404 16405 193 16410 16412
intro 16413
gen 16414
mp 16396 16402 16415
mp 4 16392 16416"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))))) :=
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
