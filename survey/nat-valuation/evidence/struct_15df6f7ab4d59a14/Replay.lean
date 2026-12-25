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
  peanis_table% "v n3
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
= 4 3
imp 13 11
s 4
+ 15 1
* 4 10
s 17
= 16 18
imp 19 6
all 20
imp 21 6
v n2
* 1 18
+ 24 4
= 23 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 22 30
imp 31 6
s 23
+ 33 1
v n7
= 34 35
imp 36 6
all 37
imp 38 6
s 10
+ 40 1
* 33 0
s 42
= 41 43
imp 44 6
all 45
imp 46 6
v n4
* 1 43
+ 49 10
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
v n8
* 10 58
s 59
+ 60 1
s 33
* 62 0
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 48 70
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
s 0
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
+ 92 0
= 23 93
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
= 113 4
imp 114 6
imp 112 115
imp 116 6
imp 117 6
all 118
imp 119 6
= 16 0
imp 121 6
all 122
imp 123 6
imp 13 6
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
imp 14 137
imp 138 6
imp 139 6
imp 12 140
imp 141 6
imp 142 6
all 143
imp 144 6
= 1 3
imp 145 146
all 147
all 148"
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
imp 197 113
imp 917 1618
all 1619
all 1620
= 48 5
imp 1622 89
all 1623
imp 1624 89
imp 1625 196
all 1626
imp 361 109
imp 917 1628
all 1629
all 1630
= 59 51
imp 1632 89
all 1633
imp 1634 89
imp 1635 970
all 1636
= 25 51
imp 1638 89
all 1639
imp 1640 89
imp 1641 1614
all 1642
all 1643
= 8 51
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
= 51 0
imp 1650 1405
= 64 51
imp 1652 89
imp 1047 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1650 89
imp 1659 1472
imp 1470 1660
imp 1661 89
imp 1658 1662
imp 1663 89
imp 1664 89
imp 1651 1665
imp 1666 89
imp 1667 89
imp 1457 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 196
all 1674
hyp
imp 1635 89
spec 1616 1 1676
spec 1615 51 1678
spec 115 1 1676
spec 114 51 1680
spec 1636 1 1676
mp 1635 1682 1676
mp 970 1681 1683
mp 1648 1676 1684
intro 1685
mp 1677 1679 1686
mp 1675 1676 1687
intro 1688
spec 1643 1 1676
spec 1642 51 1690
mp 1648 1691 1676
mp 1675 1676 1692
intro 1693
mp 1649 1689 1694
intro 1695
dne 1696
gen 1697
intro 1698
= 64 132
imp 1700 89
imp 1368 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1377 1278
imp 1238 1707
imp 1708 89
imp 1706 1709
imp 1710 89
imp 1711 89
imp 1341 1712
imp 1713 89
imp 1714 89
imp 1339 1715
imp 1716 89
imp 1717 1339
imp 1599 1561
all 1719
+ 596 1
= 1721 51
imp 1722 89
all 1723
imp 1724 89
imp 1725 1405
v n12
* 5 1727
s 1728
+ 1729 1
= 1730 278
imp 1731 89
all 1732
imp 1733 89
+ 283 1728
= 132 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 271 1742
imp 1001 1743
all 1744
all 1745
imp 1746 1036
imp 1747 89
imp 1748 89
imp 252 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 1408
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 237 596
imp 1763 89
all 1764
imp 1765 89
* 596 1
= 1767 5
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1224 1772
imp 1766 1773
imp 1774 89
imp 1762 1775
imp 1776 89
imp 1777 89
imp 1407 1778
imp 1779 89
imp 1780 89
imp 1726 1781
imp 1782 89
imp 1783 1726
all 1784
all 1785
spec 1491 117 1676
spec 1786 17 1787
spec 1720 5 1788
spec 1718 1 1789
mp 1434 1790 1676
mp 1404 1791 1676
mp 1405 1676 1792
intro 1793
gen 1794
mp 1611 1676 1795
intro 1796
dne 1797
intro 1798
gen 1799
intro 1800
gen 1801
gen 1802
mp 1644 1699 1803
intro 1804
spec 1630 1 1676
spec 1629 51 1806
mp 1635 1807 1676
spec 92 1 1676
mp 92 1808 1809
intro 1810
gen 1811
mp 1637 1805 1812
intro 1813
imp 1405 89
= 17 1
imp 357 1816
imp 126 1817
spec 219 5 1676
spec 1818 1 1819
imp 197 126
imp 921 1821
spec 1620 5 1676
spec 1822 1 1823
mp 917 1824 1676
mp 197 1825 1676
mp 113 1820 1826
spec 1620 1 1676
spec 1619 5 1828
mp 361 1829 1676
mp 1815 1830 1676
mp 209 1827 1831
mp 109 1676 1832
intro 1833
= 1 5
= 1 17
refl 5
law 1837
subst 1836 5 0 1676 1838
subst 109 0 5 1839 1676
intro 1840
= 48 17
imp 1842 89
all 1843
imp 1844 89
spec 1626 5 1676
subst 493 1 0 1676 1676
mp 1845 1846 1847
mp 1405 1841 1848
refl 1
law 1850
subst 1835 1 5 1849 1851
mp 109 1676 1852
intro 1853
mp 197 1834 1854
intro 1855
dne 1856
mp 109 1676 1857
intro 1858
subst 1835 1 0 1676 1851
subst 1816 0 1 1860 1676
intro 1861
spec 1626 1 1676
subst 361 5 0 1676 1676
mp 1625 1863 1864
mp 196 1862 1865
mp 109 1676 1866
intro 1867
mp 1815 1859 1868
intro 1869
dne 1870
intro 1871
intro 1872
gen 1873
gen 1874
mp 1631 1814 1875
intro 1876
spec 49 1 1676
* 0 5
= 1 1879
refl 48
law 1881
subst 1880 48 5 1676 1882
subst 1816 48 0 1878 1883
mp 1405 1676 1884
intro 1885
gen 1886
mp 1624 1676 1887
intro 1888
dne 1889
intro 1890
gen 1891
mp 1627 1877 1892
intro 1893
+ 153 1
= 1895 17
imp 1896 89
all 1897
imp 1898 89
= 118 153
imp 1900 89
all 1901
imp 1902 89
= 133 151
imp 1904 89
all 1905
imp 1906 89
= 152 5
imp 1908 89
all 1909
imp 1910 89
imp 1911 712
imp 1907 1912
= 1334 17
imp 1914 89
all 1915
imp 1916 89
= 1334 5
imp 1918 89
all 1919
imp 1920 89
imp 113 1921
imp 1917 1922
all 1923
spec 130 17 1676
spec 1924 70 1925
spec 1913 5 1926
* 132 5
= 133 1928
imp 1929 89
all 1930
imp 1931 89
imp 322 1932
spec 352 17 1676
spec 1933 1 1934
= 0 1
imp 1936 89
imp 1937 322
imp 102 1938
spec 215 0 1676
spec 1939 1 1940
spec 102 1 1676
mp 102 1941 1942
refl 0
law 1944
subst 196 0 1 1676 1945
mp 196 1676 1946
intro 1947
mp 1937 1943 1948
mp 322 1935 1949
mp 1903 1927 1950
= 153 1
imp 1952 1911
spec 115 70 1676
spec 1953 5 1954
mp 914 1955 1676
mp 1899 1951 1956
intro 1957
* 17 0
mul0 17
law 1960
= 153 331
refl 70
law 1963
subst 1962 1 0 1676 1964
subst 1952 1959 0 1961 1965
= 1 153
subst 1967 70 5 1676 1964
subst 1816 70 0 1966 1968
mp 1405 1676 1969
intro 1970
mp 197 1958 1971
mp 122 1676 1972
intro 1973
gen 1974
mp 916 1676 1975
intro 1976
dne 1977
intro 1978
intro 1979
gen 1980
gen 1981
mp 1621 1894 1982
intro 1983
imp 1404 1458
imp 1223 1458
imp 256 1105
all 1987
all 1988
imp 1989 958
imp 1990 89
imp 1991 89
imp 252 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
= 1048 117
imp 2001 89
imp 2000 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 1418 117
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 1224 2012
imp 1417 2013
imp 2014 89
imp 2007 2015
imp 2016 89
imp 2017 89
imp 1986 2018
imp 2019 89
imp 2020 89
imp 1985 2021
imp 2022 89
imp 1338 1458
imp 1340 1458
imp 256 1255
all 2026
all 2027
imp 2028 958
imp 2029 89
imp 2030 89
imp 252 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 1701
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 1709
imp 2045 89
imp 2046 89
imp 2025 2047
imp 2048 89
imp 2049 89
imp 2024 2050
imp 2051 89
imp 2052 1223
imp 1393 2053
imp 1725 1499
= 272 0
imp 2056 1499
= 174 1239
imp 2058 89
all 2059
imp 2060 89
imp 2061 1743
all 2062
all 2063
s 767
* 2065 5
s 2066
= 742 2067
imp 2068 89
all 2069
imp 2070 89
* 1 2067
+ 2072 117
= 17 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2071 2078
imp 2079 89
imp 2080 89
imp 2064 2081
imp 2082 89
imp 2083 89
imp 252 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
= 1048 589
imp 2093 89
imp 2092 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2056 89
= 1767 117
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2100 2105
imp 1766 2106
imp 2107 89
imp 2099 2108
imp 2109 89
imp 2110 89
imp 2057 2111
imp 2112 89
imp 2113 89
imp 2055 2114
imp 2115 89
imp 2056 1405
= 64 589
imp 2118 89
imp 1757 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2100 1772
imp 1766 2125
imp 2126 89
imp 2124 2127
imp 2128 89
imp 2129 89
imp 2117 2130
imp 2131 89
imp 2132 89
imp 1726 2133
imp 2134 89
= 132 5
imp 2135 2136
imp 2116 2137
all 2138
all 2139
+ 767 1
= 2141 51
imp 2142 89
all 2143
imp 2144 89
imp 2145 1340
= 589 0
imp 2147 1340
v n13
* 5 2149
s 2150
+ 2151 1
= 2152 278
imp 2153 89
all 2154
imp 2155 89
+ 283 2150
= 132 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 271 2164
imp 1282 2165
all 2166
all 2167
imp 2168 1302
imp 2169 89
imp 2170 89
imp 252 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 1048 596
imp 2180 89
imp 2179 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
= 237 767
imp 2187 89
all 2188
imp 2189 89
imp 2147 89
* 767 1
= 2192 117
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2190 2198
imp 2199 89
imp 2186 2200
imp 2201 89
imp 2202 89
imp 2148 2203
imp 2204 89
imp 2205 89
imp 2146 2206
imp 2207 89
imp 2145 1405
imp 2147 1405
imp 1001 2165
all 2211
all 2212
imp 2213 1036
imp 2214 89
imp 2215 89
imp 252 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
= 64 596
imp 2225 89
imp 2224 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
= 2192 5
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2191 2236
imp 2190 2237
imp 2238 89
imp 2231 2239
imp 2240 89
imp 2241 89
imp 2210 2242
imp 2243 89
imp 2244 89
imp 2209 2245
imp 2246 89
imp 2247 1600
imp 2208 2248
all 2249
all 2250
all 2251
+ 800 1
= 2253 51
imp 2254 89
all 2255
imp 2256 89
imp 2257 1340
v n14
* 5 2259
s 2260
+ 2261 1
= 2262 278
imp 2263 89
all 2264
imp 2265 89
+ 283 2260
= 132 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 271 2274
imp 1282 2275
all 2276
all 2277
imp 2278 1302
imp 2279 89
imp 2280 89
imp 252 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 1533
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
= 237 800
imp 2295 89
all 2296
imp 2297 89
* 800 1
= 2299 117
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 1543 2304
imp 2298 2305
imp 2306 89
imp 2294 2307
imp 2308 89
imp 2309 89
imp 1500 2310
imp 2311 89
imp 2312 89
imp 2258 2313
imp 2314 89
imp 2257 1405
imp 1001 2275
all 2317
all 2318
imp 2319 1036
imp 2320 89
imp 2321 89
imp 252 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 1578
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
= 2299 5
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 1543 2340
imp 2298 2341
imp 2342 89
imp 2335 2343
imp 2344 89
imp 2345 89
imp 1562 2346
imp 2347 89
imp 2348 89
imp 2316 2349
imp 2350 89
imp 2351 1600
imp 2315 2352
all 2353
all 2354
all 2355
all 2356
spec 1607 117 1676
spec 2357 17 2358
spec 2252 5 2359
spec 2140 1 2360
spec 1603 0 2361
spec 2054 17 2362
mp 1434 2363 1676
intro 1945
mp 1985 1676 2365
mp 1986 1676 2365
imp 256 1017
all 2368
all 2369
imp 2370 296
imp 2371 89
imp 2372 89
imp 252 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
* 51 17
= 2382 17
imp 2383 89
imp 2381 2384
imp 2385 89
spec 2005 51 1676
spec 307 117 1676
mp 2381 1676 2388
spec 56 17 1676
mp 2383 2389 2390
intro 2391
mp 2386 2387 2392
intro 2393
mp 2007 1676 2394
intro 1676
intro 2396
mp 2014 2395 2397
intro 2398
mp 2017 2367 2399
intro 2400
mp 2020 2366 2401
intro 2402
mp 2023 2364 2403
mp 1405 1676 2404
intro 2405
gen 2406
mp 1611 1676 2407
intro 2408
dne 2409
intro 2410
gen 2411
intro 2412
gen 2413
gen 2414
mp 1617 1984 2415
intro 2416
imp 1497 89
= 25 132
imp 2419 89
all 2420
imp 2421 89
= 8 272
imp 2423 89
all 2424
imp 2425 89
= 132 1
imp 2426 2427
imp 1921 2428
spec 219 117 1676
spec 2429 5 2430
= 59 589
imp 2432 89
all 2433
imp 2434 89
imp 1531 2435
all 2436
imp 2437 1319
imp 1319 2437
imp 2439 89
imp 2438 2440
imp 1576 1577
all 2442
imp 1170 1743
all 2444
all 2445
imp 2446 1357
imp 2447 89
imp 2448 89
imp 252 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 2118
all 2458
= 59 596
imp 2460 89
all 2461
imp 2462 89
imp 2092 2463
all 2464
= 1334 117
imp 2466 89
all 2467
imp 2468 89
imp 2465 2469
imp 2469 2465
imp 2471 89
imp 2470 2472
imp 2473 89
imp 1772 2474
imp 2459 2475
imp 2100 2476
imp 1766 2477
imp 2224 2225
all 2479
= 174 1501
imp 2481 89
all 2482
imp 2483 89
imp 2484 2165
all 2485
all 2486
s 800
* 2488 5
s 2489
= 742 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 117
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
imp 2503 89
imp 2487 2504
imp 2505 89
imp 2506 89
imp 252 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
= 59 767
imp 2516 89
all 2517
imp 2518 89
imp 2515 2519
all 2520
= 1493 17
imp 2522 89
all 2523
imp 2524 89
imp 2521 2525
imp 2525 2521
imp 2527 89
imp 2526 2528
imp 2529 89
imp 2236 2530
imp 2480 2531
imp 2191 2532
imp 2190 2533
all 2534
imp 2330 1270
all 2536
= 174 1727
imp 2538 89
all 2539
imp 2540 89
imp 2541 2275
all 2542
all 2543
s 1239
* 2545 5
s 2546
= 742 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 117
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 89
imp 2544 2561
imp 2562 89
imp 2563 89
imp 252 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 574
all 2573
= 1721 17
imp 2575 89
all 2576
imp 2577 89
imp 2574 2578
imp 2578 2574
imp 2580 89
imp 2579 2581
imp 2582 89
imp 2340 2583
imp 2537 2584
imp 1224 2585
imp 2298 2586
all 2587
all 2588
= 237 1239
imp 2590 89
all 2591
imp 2592 89
v n15
* 5 2594
s 2595
+ 2596 1
= 2597 278
imp 2598 89
all 2599
imp 2600 89
+ 283 2595
= 132 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 271 2609
imp 1001 2610
all 2611
all 2612
imp 2613 1036
imp 2614 89
imp 2615 89
imp 252 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 1270
all 2625
* 1239 1
= 2627 5
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 1282 2610
all 2633
all 2634
imp 2635 1302
imp 2636 89
imp 2637 89
imp 252 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 574
all 2647
imp 2648 1319
imp 1319 2648
imp 2650 89
imp 2649 2651
imp 2652 89
imp 2632 2653
imp 2626 2654
imp 1224 2655
imp 2593 2656
all 2657
all 2658
all 2659
spec 1332 272 1676
spec 2660 117 2661
spec 2589 132 2662
spec 2535 5 2663
spec 2478 1 2664
= 1721 5
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
= 7 596
imp 2671 89
all 2672
imp 2673 89
imp 2670 2674
spec 636 272 1676
spec 2675 51 2676
mp 2418 2677 1676
mp 1542 2665 2678
mp 1543 2679 1676
imp 1725 1223
imp 2056 1223
imp 2457 2119
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 2127
imp 2688 89
imp 2689 89
imp 2682 2690
imp 2691 89
imp 2692 89
imp 2681 2693
imp 2694 89
imp 2695 2459
imp 2247 2480
all 2697
imp 2330 1408
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 1224 2340
imp 2298 2704
imp 2705 89
imp 2703 2706
imp 2707 89
imp 2708 89
imp 1407 2709
imp 2710 89
imp 2711 89
imp 2316 2712
imp 2713 89
imp 2714 2537
all 2715
all 2716
spec 1439 272 1676
spec 2717 132 2718
spec 2698 5 2719
spec 2696 1 2720
mp 1599 2721 1676
mp 2443 2680 2722
imp 2695 2126
imp 2247 2238
all 2725
imp 2714 2705
all 2727
all 2728
spec 1444 272 1676
spec 2729 132 2730
spec 2726 5 2731
spec 2724 1 2732
mp 1599 2733 1676
mp 1542 2734 2678
mp 1543 2735 1676
mp 1588 2723 2736
mp 2438 1676 1676
intro 2738
intro 2739
mp 2441 2737 2740
intro 2741
dne 2742
imp 2092 2119
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 2127
imp 2749 89
imp 2750 89
imp 2057 2751
imp 2752 89
imp 2753 89
imp 2055 2754
imp 2755 89
imp 2756 2465
imp 2224 2519
all 2758
imp 2247 2759
all 2760
imp 2330 574
all 2762
imp 2714 2763
all 2764
all 2765
spec 1451 272 1676
spec 2766 132 2767
spec 2761 117 2768
spec 2757 17 2769
mp 1560 2770 1676
mp 2437 2743 2771
mp 1319 2431 2772
imp 1576 2435
all 2774
imp 2775 2422
imp 2422 2775
imp 2777 89
imp 2776 2778
imp 1531 1532
all 2780
imp 2092 2118
all 2782
imp 2457 2463
all 2784
= 118 272
imp 2786 89
all 2787
imp 2788 89
imp 2785 2789
imp 2789 2785
imp 2791 89
imp 2790 2792
imp 2793 89
imp 1772 2794
imp 2783 2795
imp 2100 2796
imp 1766 2797
imp 2179 2519
all 2799
imp 2800 1319
imp 1319 2800
imp 2802 89
imp 2801 2803
imp 2804 89
imp 2236 2805
imp 2480 2806
imp 2191 2807
imp 2190 2808
all 2809
imp 2061 2275
all 2811
all 2812
imp 2813 2081
imp 2814 89
imp 2815 89
imp 252 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 574
all 2825
imp 2826 1917
imp 1917 2826
imp 2828 89
imp 2827 2829
imp 2830 89
imp 2340 2831
imp 2537 2832
imp 1224 2833
imp 2298 2834
all 2835
all 2836
spec 2660 5 2661
spec 2837 132 2838
spec 2810 117 2839
spec 2798 17 2840
mp 1542 2841 2678
mp 1543 2842 1676
imp 2756 2783
spec 2698 117 2719
spec 2844 17 2845
mp 1560 2846 1676
mp 2781 2843 2847
imp 2756 2126
spec 2726 117 2731
spec 2849 17 2850
mp 1560 2851 1676
mp 1542 2852 2678
mp 1543 2853 1676
mp 1549 2848 2854
mp 2776 1676 1676
intro 2856
intro 2857
mp 2779 2855 2858
intro 2859
dne 2860
imp 2695 2785
spec 2761 5 2768
spec 2862 1 2863
mp 1599 2864 1676
mp 2775 2861 2865
mp 2422 2773 2866
mp 1600 1676 2867
intro 2868
imp 1576 1461
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 1471 1588
imp 1542 2875
imp 2876 89
imp 2874 2877
imp 2878 89
imp 2879 89
imp 1459 2880
imp 2881 89
imp 2882 89
imp 1561 2883
imp 2884 89
imp 1458 1223
imp 2457 1461
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 1471 1772
imp 1766 2892
imp 2893 89
imp 2891 2894
imp 2895 89
imp 2896 89
imp 2886 2897
imp 2898 89
imp 2899 89
imp 2681 2900
imp 2901 89
imp 2902 1223
imp 2224 1461
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 1471 2236
imp 2190 2909
imp 2910 89
imp 2908 2911
imp 2912 89
imp 2913 89
imp 1459 2914
imp 2915 89
imp 2916 89
imp 2209 2917
imp 2918 89
imp 2919 1405
all 2920
spec 1486 272 1676
spec 2921 5 2922
spec 2903 1 2923
imp 196 1223
= 1369 5
imp 2926 89
imp 2457 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
= 1767 17
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 197 2937
imp 1766 2938
imp 2939 89
imp 2932 2940
imp 2941 89
imp 2942 89
imp 2925 2943
imp 2944 89
imp 2945 89
imp 2681 2946
imp 2947 89
subst 2948 132 0 1676 1676
mp 2885 2924 2949
subst 1836 5 0 2950 1838
imp 1458 1340
= 1048 0
imp 2953 89
imp 1531 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 1471 1549
imp 1542 2960
imp 2961 89
imp 2959 2962
imp 2963 89
imp 2964 89
imp 2952 2965
imp 2966 89
imp 2967 89
imp 1498 2968
imp 2969 89
imp 1458 1499
imp 2092 1461
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 2894
imp 2977 89
imp 2978 89
imp 2971 2979
imp 2980 89
imp 2981 89
imp 2055 2982
imp 2983 89
imp 2984 1499
spec 2921 117 2922
spec 2985 17 2986
imp 196 1499
* 1 132
= 2989 5
imp 2990 89
imp 2092 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
= 1767 132
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 197 3001
imp 1766 3002
imp 3003 89
imp 2996 3004
imp 3005 89
imp 3006 89
imp 2988 3007
imp 3008 89
imp 3009 89
imp 2055 3010
imp 3011 89
subst 3012 132 0 1676 1676
mp 2970 2987 3013
subst 2427 0 5 2951 3014
mp 1600 1676 3015
intro 3016
mp 1543 2869 3017
intro 3018
dne 3019
mp 1600 1676 3020
intro 3021
imp 2695 2681
imp 2247 2209
all 3024
imp 2714 2316
all 3026
all 3027
spec 1491 272 1676
spec 3028 132 3029
spec 3025 5 3030
spec 3023 1 3031
mp 1599 3032 1676
mp 1497 3033 1676
subst 1836 5 0 3034 1838
imp 2756 2055
spec 3025 117 3030
spec 3036 17 3037
mp 1560 3038 1676
mp 1497 3039 1676
subst 2427 0 5 3035 3040
mp 1600 1676 3041
intro 3042
mp 2418 3022 3043
intro 3044
dne 3045
intro 3046
intro 3047
gen 3048
gen 3049
gen 3050
gen 3051
gen 3052
gen 3053
mp 1608 2417 3054
intro 3055
mp 1404 1676 1676
intro 3057
mp 1425 1676 1676
intro 3059
intro 3060
mp 1427 1676 3061
intro 3062
dne 3063
mp 1425 3058 3064
intro 3065
mp 1413 1676 1676
intro 3067
intro 3068
mp 1427 1676 3069
intro 3070
dne 3071
mp 1413 3066 3072
intro 3073
mp 1428 1676 1676
intro 3075
intro 3076
mp 1430 1676 3077
intro 3078
dne 3079
mp 1428 3074 3080
intro 3081
mp 1407 1676 1676
intro 3083
intro 3084
mp 1430 1676 3085
intro 3086
dne 3087
mp 1407 3082 3088
intro 3089
mp 1431 1676 1676
intro 3091
intro 3092
mp 1433 1676 3093
intro 3094
dne 3095
mp 1431 3090 3096
intro 3097
mp 1406 1676 1676
intro 3099
intro 3100
mp 1433 1676 3101
intro 3102
dne 3103
mp 1406 3098 3104
intro 3105
mp 1434 3106 1676
intro 3107
intro 3108
gen 3109
gen 3110
gen 3111
gen 3112
mp 1492 3056 3113
intro 3114
mp 1458 1676 1945
intro 3116
mp 1474 1676 1676
intro 3118
intro 3119
mp 1476 1676 3120
intro 3121
dne 3122
mp 1474 3117 3123
intro 3124
mp 1466 1676 1676
intro 3126
intro 3127
mp 1476 1676 3128
intro 3129
dne 3130
mp 1466 3125 3131
intro 3132
mp 1477 1676 1676
intro 3134
intro 3135
mp 1479 1676 3136
intro 3137
dne 3138
mp 1477 3133 3139
intro 3140
mp 1459 1676 1676
intro 3142
intro 3143
mp 1479 1676 3144
intro 3145
dne 3146
mp 1459 3141 3147
intro 3148
mp 1480 1676 1676
intro 3150
intro 3151
mp 1482 1676 3152
intro 3153
dne 3154
mp 1480 3149 3155
intro 3156
mp 1457 1676 1676
intro 3158
intro 3159
mp 1482 1676 3160
intro 3161
dne 3162
mp 1457 3157 3163
intro 3164
mp 1483 3165 1676
intro 3166
gen 3167
gen 3168
gen 3169
mp 1487 3115 3170
intro 3171
spec 572 5 1676
imp 1368 1370
imp 1560 3174
= 1369 589
imp 3176 89
imp 2092 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 2100 2937
imp 1766 3183
imp 3184 89
imp 3182 3185
imp 3186 89
imp 3187 89
imp 2057 3188
imp 3189 89
imp 3190 89
imp 2055 3191
imp 3192 89
imp 1531 1577
imp 3193 3194
all 3195
imp 2145 1223
imp 2147 1223
imp 1170 2165
all 3199
all 3200
imp 3201 1357
imp 3202 89
imp 3203 89
imp 252 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
= 1369 596
imp 3213 89
imp 3212 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
= 2192 17
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 2191 3224
imp 2190 3225
imp 3226 89
imp 3219 3227
imp 3228 89
imp 3229 89
imp 3198 3230
imp 3231 89
imp 3232 89
imp 3197 3233
imp 3234 89
imp 1757 2118
imp 3235 3236
all 3237
all 3238
imp 2257 1223
imp 1170 2275
all 3241
all 3242
imp 3243 1357
imp 3244 89
imp 3245 89
imp 252 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 1371
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
= 2299 17
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 1377 3264
imp 2298 3265
imp 3266 89
imp 3259 3267
imp 3268 89
imp 3269 89
imp 1341 3270
imp 3271 89
imp 3272 89
imp 3240 3273
imp 3274 89
imp 2224 1270
imp 3275 3276
all 3277
all 3278
all 3279
spec 1399 132 1676
spec 3280 117 3281
spec 3239 17 3282
spec 3196 5 3283
spec 3175 1 3284
mp 1393 3285 1676
mp 1214 3286 1676
mp 1270 3173 3287
intro 3288
intro 3289
gen 3290
intro 3291
gen 3292
gen 3293
gen 3294
gen 3295
mp 1452 3172 3296
intro 3297
mp 1417 1676 1676
mp 1224 3299 1676
intro 3300
mp 1425 3301 3064
intro 3302
mp 1413 3303 3072
intro 3304
mp 1428 3305 3080
intro 3306
mp 1407 3307 3088
intro 3308
mp 1431 3309 3096
intro 3310
mp 1406 3311 3104
intro 3312
mp 1434 3313 1676
intro 3314
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
gen 3320
mp 1445 3298 3321
intro 3322
intro 3287
gen 3324
intro 3325
gen 3326
gen 3327
gen 3328
gen 3329
mp 1440 3323 3330
intro 3331
* 5 17
= 3333 132
imp 1344 1189
imp 3335 89
imp 3336 89
imp 252 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
= 639 1288
imp 3346 89
all 3347
imp 3348 89
+ 1293 132
= 17 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
imp 3357 89
imp 1520 3358
imp 3359 89
imp 3360 89
imp 252 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 1531 109
imp 3369 3370
= 639 2067
imp 3372 89
all 3373
imp 3374 89
+ 2072 132
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3383 89
imp 2064 3384
imp 3385 89
imp 3386 89
imp 252 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 2092 109
imp 3395 3396
all 3397
imp 2213 1072
imp 3399 89
imp 3400 89
imp 252 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 2224 109
imp 3409 3410
all 3411
all 3412
spec 1088 272 1676
spec 3413 117 3414
spec 3398 1 3415
spec 3371 5 3416
mp 1368 3417 1676
mp 3345 3418 1676
subst 1532 1 5 3419 1676
intro 3420
mp 1370 1676 1676
intro 3422
intro 3423
mp 1372 1676 3424
intro 3425
dne 3426
mp 1370 3421 3427
intro 3428
mp 1368 1676 1676
intro 3430
intro 3431
mp 1372 1676 3432
intro 3433
dne 3434
mp 1368 3429 3435
intro 3436
mp 1373 3437 1676
mp 3334 1676 3438
intro 3439
gen 3440
mp 1375 1676 3441
intro 3442
dne 3443
intro 3444
mp 1384 1676 1676
intro 3446
intro 3447
mp 1386 1676 3448
intro 3449
dne 3450
mp 1384 3445 3451
intro 3452
mp 1376 1676 1676
intro 3454
intro 3455
mp 1386 1676 3456
intro 3457
dne 3458
mp 1376 3453 3459
intro 3460
mp 1387 1676 1676
intro 3462
intro 3463
mp 1389 1676 3464
intro 3465
dne 3466
mp 1387 3461 3467
intro 3468
mp 1341 1676 1676
intro 3470
intro 3471
mp 1389 1676 3472
intro 3473
dne 3474
mp 1341 3469 3475
intro 3476
mp 1390 1676 1676
intro 3478
intro 3479
mp 1392 1676 3480
intro 3481
dne 3482
mp 1390 3477 3483
intro 3484
mp 1339 1676 1676
intro 3486
intro 3487
mp 1392 1676 3488
intro 3489
dne 3490
mp 1339 3485 3491
intro 3492
mp 1393 3493 1676
intro 3494
intro 3495
gen 3496
gen 3497
gen 3498
gen 3499
gen 3500
mp 1400 3332 3501
intro 3502
imp 1269 89
all 3504
imp 760 1517
all 3506
all 3507
imp 3508 854
imp 3509 89
imp 3510 89
imp 252 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
spec 912 132 1676
spec 3522 5 3523
imp 2061 1517
all 3525
all 3526
imp 3527 2081
imp 3528 89
imp 3529 89
imp 252 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 760 1743
all 3541
all 3542
imp 3543 854
imp 3544 89
imp 3545 89
imp 252 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
spec 912 272 1676
spec 3557 132 3558
* 17 596
* 3560 1
= 3561 272
imp 3562 89
all 3563
imp 3564 89
* 17 117
= 3561 3566
imp 3567 89
all 3568
imp 3569 89
* 117 767
* 3571 1
= 3572 153
imp 3573 89
all 3574
imp 3575 89
imp 3576 2235
imp 1224 3577
* 151 1
= 3579 1928
imp 3580 89
all 3581
imp 3582 89
imp 3583 917
imp 1377 3584
all 3585
spec 1233 5 1676
spec 3586 589 3587
spec 3578 17 3588
= 272 1
spec 49 17 1676
subst 2953 0 5 1839 3591
= 1 3566
refl 3333
law 3594
subst 3593 3333 132 1676 3595
subst 3590 3333 0 3592 3596
mp 1499 1676 3597
intro 3598
mp 1815 3589 3599
= 3572 5
imp 3601 89
all 3602
imp 3603 89
subst 3604 132 3333 3596 1676
mp 3570 3600 3605
mp 2104 1676 3606
intro 3607
= 3561 5
imp 3609 89
all 3610
imp 3611 89
= 3572 17
imp 3613 89
all 3614
imp 3615 89
imp 917 3604
imp 3616 3617
* 132 800
* 3619 1
= 3620 17
imp 3621 89
all 3622
imp 3623 89
= 3620 5
imp 3625 89
all 3626
imp 3627 89
imp 917 3628
imp 3624 3629
all 3630
spec 925 927 1676
spec 3631 1 3632
spec 3618 132 3633
= 174 2065
imp 3635 89
all 3636
imp 3637 89
imp 3638 1517
all 3639
all 3640
s 3619
+ 3642 1
s 866
* 3644 5
s 3645
= 3643 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 3619
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
imp 3659 89
imp 3641 3660
imp 3661 89
imp 3662 89
imp 252 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 639 589
imp 3672 89
all 3673
imp 3674 89
+ 640 1
= 3676 596
imp 3677 89
all 3678
imp 3679 89
= 174 2488
imp 3681 89
all 3682
imp 3683 89
imp 3684 1743
all 3685
all 3686
* 272 1239
s 3688
+ 3689 1
s 1286
* 3691 5
s 3692
= 3690 3693
imp 3694 89
all 3695
imp 3696 89
* 1 3693
+ 3698 3688
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3697 3704
imp 3705 89
imp 3706 89
imp 3687 3707
imp 3708 89
imp 3709 89
imp 252 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 2484 1743
all 3719
all 3720
imp 3721 2504
imp 3722 89
imp 3723 89
imp 252 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 3604
imp 3718 3733
imp 3680 3734
+ 866 1
= 3736 767
imp 3737 89
all 3738
imp 3739 89
= 174 2545
imp 3741 89
all 3742
imp 3743 89
imp 3744 2165
all 3745
all 3746
s 2065
* 3748 5
s 3749
= 639 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 132
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 3747 3764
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
imp 2541 2165
all 3776
all 3777
imp 3778 2561
imp 3779 89
imp 3780 89
imp 252 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 917
imp 3775 3790
imp 3740 3791
all 3792
+ 1286 1
= 3794 117
imp 3795 89
all 3796
imp 3797 89
s 1501
= 174 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 2275
all 3804
all 3805
s 2488
* 3807 5
s 3808
= 639 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 132
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3806 3823
imp 3824 89
imp 3825 89
imp 252 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 2330 917
imp 3834 3835
imp 3798 3836
all 3837
all 3838
imp 1170 2610
all 3840
all 3841
imp 3842 1189
imp 3843 89
imp 3844 89
imp 252 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 2624 917
imp 3853 3854
imp 137 3855
all 3856
all 3857
all 3858
spec 1221 589 1676
spec 3859 376 3860
spec 3839 272 3861
spec 3793 927 3862
spec 3735 1 3863
= 1493 132
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
spec 2675 117 2676
mp 3869 3870 1676
mp 3675 3864 3871
imp 1170 1517
all 3873
all 3874
imp 3875 1189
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
imp 1282 1743
all 3887
all 3888
imp 3889 1302
imp 3890 89
imp 3891 89
imp 252 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
* 117 1239
s 3901
+ 3902 1
= 3903 3693
imp 3904 89
all 3905
imp 3906 89
+ 3698 3901
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3907 3913
imp 3914 89
imp 3915 89
imp 3687 3916
imp 3917 89
imp 3918 89
imp 252 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3900 3927
imp 760 2165
all 3929
all 3930
imp 3931 854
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
imp 870 2165
all 3943
all 3944
* 117 1501
s 3946
+ 3947 1
= 3948 879
imp 3949 89
all 3950
imp 3951 89
+ 884 3946
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
imp 3960 89
imp 3945 3961
imp 3962 89
imp 3963 89
imp 252 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3942 3972
all 3973
spec 907 589 1676
spec 3974 117 3975
spec 3928 5 3976
mp 3886 3977 1676
mp 3671 3872 3978
mp 3538 3979 1676
mp 3612 3634 3980
imp 3732 2435
spec 3982 1 1676
mp 3538 3983 1676
mp 445 3981 3984
mp 3565 3608 3985
intro 3986
imp 3900 1532
spec 3988 5 1676
mp 3886 3989 1676
mp 3334 3987 3990
mp 89 1676 3991
intro 3992
gen 3993
mp 3540 3559 3994
intro 3995
dne 3996
mp 89 1676 3997
intro 3998
gen 3999
mp 3505 3524 4000
intro 4001
dne 4002
intro 4003
dne 4004
intro 4005
mp 1320 1676 4006
imp 3875 1357
imp 4008 89
imp 4009 89
imp 252 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
spec 3557 17 3558
= 70 272
imp 4022 89
all 4023
imp 4024 89
= 1418 17
imp 4026 89
all 4027
imp 4028 89
imp 917 1422
imp 4029 4030
all 4031
spec 925 5 1676
spec 4032 1 4033
spec 923 132 4034
imp 3527 3384
imp 4036 89
imp 4037 89
imp 252 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
= 1721 272
imp 4047 89
all 4048
imp 4049 89
= 3676 2490
imp 4051 89
all 4052
imp 4053 89
+ 2495 272
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
imp 4062 89
imp 3721 4063
imp 4064 89
imp 4065 89
imp 252 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 3900 921
imp 4074 4075
imp 4050 4076
= 2141 589
imp 4078 89
all 4079
imp 4080 89
= 639 2547
imp 4082 89
all 4083
imp 4084 89
+ 2552 132
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 89
imp 3778 4094
imp 4095 89
imp 4096 89
imp 252 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 2061 2165
all 4106
all 4107
imp 4108 2081
imp 4109 89
imp 4110 89
imp 252 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 917
imp 4105 4120
imp 4081 4121
all 4122
= 2253 117
imp 4124 89
all 4125
imp 4126 89
= 174 2149
imp 4128 89
all 4129
imp 4130 89
imp 4131 2275
all 4132
all 4133
* 3799 5
s 4135
= 639 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 132
= 17 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
imp 4149 89
imp 4134 4150
imp 4151 89
imp 4152 89
imp 252 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 3835
imp 4127 4162
all 4163
all 4164
spec 3859 272 3860
spec 4165 117 4166
spec 4123 5 4167
spec 4077 1 4168
mp 3868 4169 1676
mp 4046 4170 1676
mp 4018 4171 1676
mp 917 4035 4172
spec 443 17 1676
spec 3988 1 1676
mp 4018 4175 1676
mp 1370 4174 4176
intro 4177
mp 445 4173 4178
mp 4025 1676 4179
intro 4180
gen 4181
mp 4020 4021 4182
intro 4183
dne 4184
intro 4185
gen 4186
intro 4187
mp 1321 4007 4188
intro 4189
intro 4190
intro 4191
intro 4192
intro 4193
gen 4194
gen 4195
gen 4196
gen 4197
gen 4198
mp 1333 3503 4199
intro 4200
spec 333 1 1676
= 132 198
imp 4203 89
all 4204
spec 203 117 1676
mp 1377 4206 1676
= 153 17
* 153 198
= 4209 225
* 151 198
* 117 198
= 4211 4212
= 151 117
imp 4213 4214
* 1128 198
= 4216 226
= 1128 5
imp 4217 4218
all 4219
spec 234 153 1676
spec 4220 17 4221
spec 4215 1 4222
= 3579 331
* 151 272
= 4225 1
* 132 117
* 4227 5
* 17 132
* 272 132
* 4230 17
= 4231 1
* 1 272
= 1273 4233
spec 66 132 1676
spec 4234 17 4235
subst 4232 151 4229 4236 1676
* 117 132
* 5 4238
= 1 4231
* 4238 5
* 132 272
* 4242 17
= 4243 1
* 5 132
* 117 4245
* 17 272
* 132 4247
= 4248 1
* 5 117
* 4250 132
* 4229 1
* 17 1418
= 4252 4253
* 153 1
* 117 59
= 4255 4256
all 4257
spec 86 5 1676
spec 4258 117 4259
spec 4254 132 4260
* 153 132
= 4225 4233
= 1418 2989
spec 66 117 1676
spec 4264 5 4265
refl 4262
law 4267
subst 4263 153 4250 4266 4268
= 1 4225
* 132 70
= 3579 4271
* 272 5
* 4273 1
* 272 59
= 4274 4275
all 4276
spec 86 117 1676
spec 4277 5 4278
spec 4272 132 4279
subst 4270 4262 4246 4280 4268
subst 4249 4262 4251 4269 4281
subst 4249 4251 4239 4261 4282
* 117 1928
* 272 17
* 132 4285
= 4286 1418
spec 4234 5 4235
refl 4284
law 4289
subst 4287 1928 4245 4288 4290
* 4242 1
* 132 1273
= 4292 4293
spec 4277 132 4278
spec 4294 5 4295
subst 4244 4284 4246 4291 4296
subst 4244 4246 4239 4283 4297
= 4231 1369
spec 4234 117 4235
refl 4228
law 4301
subst 4299 4227 4238 4300 4302
subst 4232 4241 4239 4298 4303
subst 4240 4228 4239 4304 4302
subst 4226 4251 4239 4261 4269
subst 4226 4239 4228 4305 4306
subst 4226 4228 4229 4237 4307
subst 4224 132 198 1676 4308
mp 4210 4223 4309
mp 4208 1676 4310
intro 4311
gen 4312
mp 4205 4207 4313
intro 4314
dne 4315
mp 914 4202 4316
intro 4317
mp 335 1676 4318
intro 4319
gen 4320
mp 1228 1676 4321
intro 4322
dne 4323
intro 4324
intro 4325
gen 4326
gen 4327
gen 4328
mp 1234 4201 4329
intro 4330
spec 3557 1 3558
= 3676 1288
imp 4333 89
all 4334
imp 4335 89
+ 1293 272
= 17 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
imp 4344 89
imp 1520 4345
imp 4346 89
imp 4347 89
imp 252 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
* 589 117
s 4357
+ 4358 1
= 4359 1288
imp 4360 89
all 4361
imp 4362 89
+ 1293 4357
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 4371 89
imp 1520 4372
imp 4373 89
imp 4374 89
imp 252 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
* 596 132
s 4384
+ 4385 1
= 4386 2067
imp 4387 89
all 4388
imp 4389 89
+ 2072 4384
= 17 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4390 4396
imp 4397 89
imp 4398 89
imp 2064 4399
imp 4400 89
imp 4401 89
imp 252 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
= 1928 1
imp 2092 4411
imp 4410 4412
= 639 2490
imp 4414 89
all 4415
imp 4416 89
+ 2495 132
= 17 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4417 4423
imp 4424 89
imp 4425 89
imp 2487 4426
imp 4427 89
imp 4428 89
imp 252 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 2515 109
imp 4437 4438
all 4439
imp 2319 1072
imp 4441 89
imp 4442 89
imp 252 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 2330 109
imp 4451 4452
all 4453
all 4454
spec 1088 589 1676
spec 4455 132 4456
spec 4440 331 4457
spec 4413 17 4458
imp 588 1743
all 4460
all 4461
* 376 5
s 4463
= 4386 4464
imp 4465 89
all 4466
imp 4467 89
* 1 4464
+ 4469 4384
= 17 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4468 4475
imp 4476 89
imp 4477 89
imp 4462 4478
imp 4479 89
imp 4480 89
imp 252 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
+ 1501 596
= 174 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 1743
all 4495
all 4496
* 596 117
s 4498
+ 4499 1
+ 800 272
s 4501
* 4502 5
s 4503
= 4500 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 4498
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
imp 4517 89
imp 4497 4518
imp 4519 89
imp 4520 89
imp 252 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 1757 4529
+ 1727 589
= 174 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 2165
all 4536
all 4537
* 767 117
s 4539
+ 4540 1
+ 1239 132
s 4542
* 4543 5
s 4544
= 4541 4545
imp 4546 89
all 4547
imp 4548 89
* 1 4545
+ 4550 4539
= 17 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4549 4556
imp 4557 89
imp 4558 89
imp 4538 4559
imp 4560 89
imp 4561 89
imp 252 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 3942 4570
all 4571
= 3736 2067
imp 4573 89
all 4574
imp 4575 89
+ 2072 589
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 3527 4585
imp 4586 89
imp 4587 89
imp 252 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 760 2275
all 4597
all 4598
imp 4599 854
imp 4600 89
imp 4601 89
imp 252 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
+ 2149 589
= 174 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 2275
all 4616
all 4617
+ 1501 132
s 4619
* 4620 5
s 4621
= 1130 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 1128
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
imp 4635 89
imp 4618 4636
imp 4637 89
imp 4638 89
imp 252 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4610 4647
all 4648
all 4649
imp 3732 4650
imp 760 2610
all 4652
all 4653
imp 4654 854
imp 4655 89
imp 4656 89
imp 252 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 1124 2610
all 4666
all 4667
imp 4668 1148
imp 4669 89
imp 4670 89
imp 252 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4665 4679
all 4680
all 4681
imp 3942 4682
all 4683
spec 1165 589 1676
spec 4684 272 4685
spec 4651 117 4686
mp 4596 4687 1676
spec 4572 5 4688
spec 4530 1 4689
mp 3519 4690 1676
subst 4489 552 132 1676 4691
mp 4383 4459 4692
mp 4356 4693 1676
= 331 331
= 1418 1928
imp 4696 89
spec 4697 1 1676
refl 331
law 4699
mp 4695 4698 4700
intro 4701
subst 1277 331 17 4694 4702
mp 2011 1676 4703
intro 4704
gen 4705
mp 3521 4332 4706
intro 4707
dne 4708
mp 335 1676 4709
intro 4710
gen 4711
mp 136 1676 4712
intro 4713
dne 4714
intro 4715
intro 4716
intro 4717
gen 4718
gen 4719
gen 4720
gen 4721
gen 4722
mp 1222 4331 4723
intro 4724
imp 870 1105
all 4726
all 4727
imp 4728 986
imp 4729 89
imp 4730 89
imp 252 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
+ 767 866
= 174 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 1105
all 4745
all 4746
+ 589 638
s 4748
* 4749 5
s 4750
= 1130 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 1128
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
imp 4764 89
imp 4747 4765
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
imp 4739 4776
all 4777
imp 1161 4778
all 4779
imp 2370 958
imp 4781 89
imp 4782 89
imp 252 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
+ 596 0
= 174 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 1017
all 4797
all 4798
s 4227
+ 4800 1
+ 272 0
s 4802
* 4803 5
s 4804
= 4801 4805
imp 4806 89
all 4807
imp 4808 89
* 1 4805
+ 4810 4227
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
imp 4818 89
imp 4799 4819
imp 4820 89
imp 4821 89
imp 252 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4791 4830
all 4831
ind 1161
+ 767 0
= 174 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 1105
all 4839
all 4840
+ 589 0
s 4842
* 4843 5
s 4844
= 742 4845
imp 4846 89
all 4847
imp 4848 89
* 1 4845
+ 4850 117
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4849 4856
imp 4857 89
imp 4858 89
imp 4841 4859
imp 4860 89
imp 4861 89
imp 252 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
= 1 69
= 70 17
imp 2000 970
spec 972 117 1676
spec 4873 1 4874
mp 4791 4875 1676
subst 1835 1 51 4876 1851
spec 53 5 1676
subst 4872 51 1 4877 4878
refl 59
law 4880
subst 4871 59 5 4879 4881
imp 588 1105
all 4883
all 4884
= 3676 4464
imp 4886 89
all 4887
imp 4888 89
+ 4469 272
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 4897 89
imp 4885 4898
imp 4899 89
imp 4900 89
imp 252 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
+ 17 0
+ 117 0
= 1 4911
add0 17
law 4913
refl 4910
law 4915
subst 4912 4910 17 4914 4916
subst 4909 17 4910 4917 1676
subst 4870 5 59 4882 4918
intro 4919
gen 4920
mp 4832 4833 4921
= 5 4233
imp 4923 89
imp 1269 4924
imp 4925 89
imp 4926 89
all 4927
= 174 1286
imp 4929 89
all 4930
imp 4931 89
imp 4932 1255
all 4933
all 4934
s 640
* 4936 5
s 4937
= 742 4938
imp 4939 89
all 4940
imp 4941 89
* 1 4938
+ 4943 117
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4942 4949
imp 4950 89
imp 4951 89
imp 4935 4952
imp 4953 89
imp 4954 89
imp 252 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
* 1 589
= 5 4964
imp 4965 89
imp 4018 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4963 4971
imp 870 1517
all 4973
all 4974
imp 4975 986
imp 4976 89
imp 4977 89
imp 252 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
* 1 596
= 5 4987
imp 4988 89
imp 1757 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4986 4994
all 4995
spec 1058 132 1676
spec 4996 5 4997
spec 4972 1 4998
mp 4739 4999 1676
+ 800 1286
= 174 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 1255
all 5006
all 5007
* 589 132
s 5009
+ 5010 1
+ 596 640
s 5012
* 5013 5
s 5014
= 5011 5015
imp 5016 89
all 5017
imp 5018 89
* 1 5015
+ 5020 5009
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5019 5026
imp 5027 89
imp 5028 89
imp 5008 5029
imp 5030 89
imp 5031 89
imp 252 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
+ 1239 2065
= 174 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 1517
all 5046
all 5047
s 4740
* 5049 5
s 5050
= 742 5051
imp 5052 89
all 5053
imp 5054 89
* 1 5051
+ 5056 117
= 17 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5055 5062
imp 5063 89
imp 5064 89
imp 5048 5065
imp 5066 89
imp 5067 89
imp 252 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
* 331 272
* 1928 589
= 5078 1
* 117 4233
* 132 927
= 5081 1418
subst 1836 5 4233 1676 1838
refl 5080
law 5084
subst 5082 4233 5 5083 5085
* 1 874
= 1 5081
= 5081 1
* 1048 272
* 4245 1
* 5 1418
= 5091 5092
spec 86 1 1676
spec 85 117 5094
spec 5093 272 5095
= 5078 4964
spec 4264 1 4265
refl 5077
law 5099
subst 5097 331 1048 5098 5100
= 1 5078
* 1928 1
* 132 59
= 5103 5104
spec 4277 1 4278
spec 5105 272 5106
subst 5102 5077 5080 5107 5100
subst 5089 5077 5090 5101 5108
subst 5089 5090 5087 5096 5109
subst 5088 5080 5087 5110 5085
subst 5079 5090 5087 5096 5101
subst 5079 5087 5080 5111 5112
subst 5079 5080 153 5086 5113
imp 588 1517
all 5115
all 5116
* 4384 800
s 5118
+ 5119 1
= 5120 4464
imp 5121 89
all 5122
imp 5123 89
+ 4469 5118
= 17 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5124 5130
imp 5131 89
imp 5132 89
imp 5117 5133
imp 5134 89
imp 5135 89
imp 252 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
s 138
+ 132 173
+ 272 117
s 5147
= 5148 1
+ 17 132
+ 51 5150
+ 272 376
= 1 5152
= 5152 1
+ 51 17
+ 132 5155
+ 51 117
+ 272 5157
= 5158 1
+ 51 138
+ 51 5147
= 5161 309
+ 1 272
= 1334 5163
spec 15 132 1676
spec 5164 17 5165
refl 5160
law 5167
subst 5162 138 5150 5166 5168
+ 272 309
+ 51 1334
= 5170 5171
+ 589 8
+ 5 1493
= 5173 5174
all 5175
spec 34 132 1676
spec 5176 51 5177
spec 5172 17 5178
subst 5159 5160 5151 5169 5179
= 5152 1334
= 376 1
+ 17 51
+ 1 117
= 118 5184
spec 15 17 1676
spec 5185 51 5186
+ 117 51
= 1 5188
= 5188 1
s 4910
s 4911
= 5192 198
refl 5191
law 5194
subst 5193 4910 17 4914 5195
addS 17 0
law 5197
subst 5190 5191 173 5196 5198
refl 5183
law 5200
subst 5189 5183 173 5199 5201
subst 5182 5183 5155 5187 5202
refl 5146
law 5204
subst 5181 173 5155 5203 5205
subst 5154 5156 5151 5180 5206
subst 5153 5146 5151 5207 5205
+ 5150 51
+ 117 272
+ 5210 51
= 5211 1
+ 51 132
+ 17 5213
+ 117 309
+ 51 118
= 5215 5216
+ 132 8
+ 5 133
= 5218 5219
all 5220
spec 34 17 1676
spec 5221 51 5222
spec 5217 132 5223
+ 132 51
+ 17 5225
+ 272 51
+ 117 5227
= 5228 118
spec 5164 51 5165
refl 5226
law 5231
subst 5229 5225 5213 5230 5232
+ 5210 1
+ 117 1334
= 5234 5235
+ 132 5
+ 5237 1
= 5238 5218
all 5239
spec 23 17 1676
spec 5240 132 5241
spec 5236 51 5242
subst 5212 5226 5214 5233 5243
subst 5212 5214 5151 5224 5244
s 5150
= 1 5211
+ 5150 0
s 5248
+ 5210 0
s 5250
= 5251 198
add0 5150
law 5253
refl 5249
law 5255
subst 5252 5248 5150 5254 5256
addS 5150 0
law 5258
subst 5212 5249 5246 5257 5259
refl 5209
law 5261
subst 5247 5209 5246 5260 5262
= 5148 198
refl 5145
law 5265
subst 5264 138 5150 5166 5266
subst 5149 5246 5209 5263 5267
subst 5149 5209 5151 5245 5268
subst 5149 5151 5146 5208 5269
+ 800 596
= 174 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 1255
all 5276
all 5277
+ 596 272
s 5279
* 5280 5
s 5281
= 4359 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 4357
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
imp 5295 89
imp 5278 5296
imp 5297 89
imp 5298 89
imp 252 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
+ 1239 767
= 174 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 1517
all 5313
all 5314
s 1120
* 5316 5
s 5317
= 742 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 117
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
imp 5331 89
imp 5315 5332
imp 5333 89
imp 5334 89
imp 252 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
s 5308
= 174 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 1517
all 5349
all 5350
* 117 800
s 5352
+ 5353 1
s 5316
* 5355 5
s 5356
= 5354 5357
imp 5358 89
all 5359
imp 5360 89
* 1 5357
+ 5362 5352
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 89
imp 5351 5371
imp 5372 89
imp 5373 89
imp 252 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5343 5382
imp 870 1743
all 5384
all 5385
= 3903 879
imp 5387 89
all 5388
imp 5389 89
+ 884 3901
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5390 5396
imp 5397 89
imp 5398 89
imp 5386 5399
imp 5400 89
imp 5401 89
imp 252 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 3554 5410
all 5411
spec 907 272 1676
spec 5412 138 5413
spec 5383 331 5414
= 4500 5318
imp 5416 89
all 5417
imp 5418 89
+ 5323 4498
= 17 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5419 5425
imp 5426 89
imp 5427 89
imp 5315 5428
imp 5429 89
imp 5430 89
imp 252 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 4018 5439
spec 5440 1 1676
mp 1269 5441 1676
mp 5307 5415 5442
subst 5144 5145 5146 5270 5443
subst 5076 5077 153 5114 5444
intro 5445
mp 4923 1676 1676
intro 5447
intro 5448
mp 4925 1676 5449
intro 5450
dne 5451
mp 4923 5446 5452
intro 5453
mp 1269 1676 1676
intro 5455
intro 5456
mp 4925 1676 5457
intro 5458
dne 5459
mp 1269 5454 5460
intro 5461
mp 4926 5462 1676
mp 5040 1676 5463
intro 5464
gen 5465
mp 4928 5000 5466
intro 5467
dne 5468
intro 5469
gen 5470
intro 5471
gen 5472
mp 4780 4922 5473
intro 5474
gen 5475
gen 5476
gen 5477
mp 1166 4725 5478
intro 5479
imp 4932 1017
all 5481
all 5482
= 639 4938
imp 5484 89
all 5485
imp 5486 89
+ 4943 132
= 17 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5487 5493
imp 5494 89
imp 5495 89
imp 5483 5496
imp 5497 89
imp 5498 89
imp 252 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5483 4952
imp 5508 89
imp 5509 89
imp 252 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 109
imp 5507 5519
all 5520
all 5521
imp 1087 5522
all 5523
imp 256 850
all 5525
all 5526
= 639 239
imp 5528 89
all 5529
imp 5530 89
+ 244 132
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 89
imp 5527 5540
imp 5541 89
imp 5542 89
imp 252 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5527 958
imp 5552 89
imp 5553 89
imp 252 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 109
imp 5551 5563
all 5564
all 5565
ind 1087
imp 4791 970
spec 972 17 1676
spec 5568 1 5569
mp 5562 5570 1676
subst 1835 1 51 5571 1851
spec 5568 5 5569
mp 5551 5573 1676
subst 1816 51 1 5572 5574
intro 5575
intro 5576
gen 5577
gen 5578
mp 5566 5567 5579
imp 1173 1357
imp 5581 89
imp 5582 89
imp 252 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
= 17 2989
imp 5592 89
imp 5591 5593
imp 5594 89
imp 5595 89
all 5596
imp 3638 1105
all 5598
all 5599
= 742 3646
imp 5601 89
all 5602
imp 5603 89
+ 3651 117
= 17 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5604 5610
imp 5611 89
imp 5612 89
imp 5600 5613
imp 5614 89
imp 5615 89
imp 252 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 1313 4924
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5624 5629
imp 870 1255
all 5631
all 5632
imp 5633 986
imp 5634 89
imp 5635 89
imp 252 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 1576 4966
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5644 5649
all 5650
spec 1058 117 1676
spec 5651 17 5652
spec 5630 5 5653
mp 5507 5654 1676
= 17 4233
imp 5656 89
imp 1313 5657
imp 5658 89
imp 5659 89
all 5660
= 639 3646
imp 5662 89
all 5663
imp 5664 89
+ 3651 132
= 17 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
imp 5673 89
imp 5600 5674
imp 5675 89
imp 5676 89
imp 252 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 3684 1255
all 5686
all 5687
= 742 3693
imp 5689 89
all 5690
imp 5691 89
+ 3698 117
= 17 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5692 5698
imp 5699 89
imp 5700 89
imp 5688 5701
imp 5702 89
imp 5703 89
imp 252 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 3538 4966
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5712 5717
spec 4996 117 4997
spec 5718 5 5719
mp 5685 5720 1676
= 117 17
* 17 589
= 5723 1
= 1 117
mp 5656 1676 1676
intro 5726
intro 5727
mp 5658 1676 5728
intro 5729
dne 5730
refl 17
law 5732
subst 5725 17 4233 5731 5733
= 5723 4964
imp 1285 3358
imp 5736 89
imp 5737 89
imp 252 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
= 3676 2067
imp 5747 89
all 5748
imp 5749 89
+ 2072 272
= 17 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5750 5756
imp 5757 89
imp 5758 89
imp 3527 5759
imp 5760 89
imp 5761 89
imp 252 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 3538 1816
imp 5770 5771
imp 3721 4426
imp 5773 89
imp 5774 89
imp 252 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 3732 109
imp 5783 5784
all 5785
spec 5786 5 1676
spec 5772 1 5787
= 117 273
imp 5789 89
imp 5746 5790
mp 5746 1676 1676
intro 5792
intro 5793
mp 5791 1676 5794
intro 5795
dne 5796
mp 5746 5788 5797
mp 1313 1676 1676
intro 5799
intro 5800
mp 5658 1676 5801
intro 5802
dne 5803
mp 1313 5798 5804
refl 273
law 5806
subst 5735 5 1 5805 5807
subst 5724 4233 17 5734 5808
mp 5789 1676 1676
intro 5810
intro 5811
mp 5791 1676 5812
intro 5813
dne 5814
subst 2427 273 17 5809 5815
mp 5722 1676 5816
intro 5817
gen 5818
mp 5661 5721 5819
intro 5820
dne 5821
mp 37 1676 5822
intro 5823
gen 5824
mp 5597 5655 5825
intro 5826
dne 5827
intro 5828
intro 5829
gen 5830
gen 5831
intro 5832
gen 5833
mp 5524 5580 5834
gen 5835
mp 1089 5480 5836
intro 5837
imp 5597 89
= 117 4233
imp 5840 89
imp 1313 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
* 640 17
s 5847
= 7 5848
imp 5849 89
all 5850
imp 5851 89
* 1 5848
+ 5853 5
= 117 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5852 5859
imp 5860 89
imp 5861 89
all 5862
= 272 264
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 262 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
all 5873
spec 413 5 1676
spec 5874 1 5875
spec 411 117 5876
= 132 4964
imp 5878 89
imp 3538 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
spec 5882 1 1676
= 132 245
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 243 5890
imp 5891 89
= 589 264
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 262 5897
imp 5898 89
= 589 1097
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 1096 5904
imp 5905 89
imp 5899 5906
imp 1170 5907
all 5908
all 5909
= 174 1175
imp 5911 89
all 5912
imp 5913 89
+ 1180 17
= 132 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5914 5920
imp 5921 89
imp 5922 89
imp 5910 5923
imp 5924 89
imp 5925 89
imp 5892 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
spec 1311 17 1676
s 2382
= 237 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 51
= 117 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
* 276 132
s 5947
= 1004 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 1002
= 272 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
imp 824 5961
imp 1001 5962
all 5963
all 5964
imp 5965 5862
imp 5966 89
imp 5967 89
imp 5946 5968
imp 5969 89
spec 5929 5 1676
mp 5946 1676 1676
= 742 2065
imp 5973 89
all 5974
imp 5975 89
= 7 461
imp 5977 89
all 5978
imp 5979 89
* 1 461
+ 5981 5
= 589 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
s 376
* 5990 272
s 5991
= 1092 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 1090
= 589 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
imp 5989 6005
imp 5976 6006
* 276 589
s 6008
= 1242 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 1240
= 596 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
imp 605 6022
imp 3684 6023
all 6024
spec 6025 5 1676
spec 6007 1 6026
= 1721 1286
imp 6028 89
all 6029
imp 6030 89
= 742 767
imp 6032 89
all 6033
imp 6034 89
= 2141 5
imp 6036 89
all 6037
imp 6038 89
= 742 5
imp 6040 89
all 6041
imp 6042 89
imp 6039 6043
imp 6035 6044
= 639 17
imp 6046 89
all 6047
imp 6048 89
= 639 5
imp 6050 89
all 6051
imp 6052 89
imp 113 6053
imp 6049 6054
all 6055
spec 130 6 1676
spec 6056 589 6057
spec 6045 866 6058
mp 1001 6059 1676
spec 107 589 1676
mp 6031 6060 6061
mp 4932 6027 6062
mp 824 6063 1676
intro 6064
intro 6065
gen 6066
gen 6067
mp 5965 1676 6068
mp 5861 6069 1676
intro 6070
mp 5967 5972 6071
intro 6072
mp 5970 5971 6073
intro 6074
mp 5931 5932 6075
intro 6076
mp 1313 1676 6077
* 4936 17
s 6079
= 929 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 927
= 117 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
= 639 6080
imp 6094 89
all 6095
imp 6096 89
+ 6085 132
= 117 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6097 6103
imp 6104 89
* 3644 117
s 6106
= 3676 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 272
= 132 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
= 7 6107
imp 6121 89
all 6122
imp 6123 89
+ 6112 5
= 132 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 6132 2427
imp 6120 6133
* 3691 132
s 6135
= 174 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 17
= 272 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
= 7 6136
imp 6150 89
all 6151
imp 6152 89
+ 6141 5
= 272 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 6161 109
imp 6149 6162
all 6163
= 174 461
imp 6165 89
all 6166
imp 6167 89
+ 5981 17
= 589 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 5989 109
imp 6176 6177
all 6178
all 6179
= 596 539
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 537 6185
imp 6186 89
= 596 694
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 693 6192
imp 6193 89
imp 6194 109
imp 6187 6195
all 6196
all 6197
all 6198
spec 707 17 1676
spec 6199 5 6200
spec 6180 638 6201
spec 6164 117 6202
spec 6134 4233 6203
mp 6105 6204 1676
= 3676 640
imp 6206 89
all 6207
imp 6208 89
= 3736 866
imp 6210 89
all 6211
imp 6212 89
* 866 117
s 6214
= 7 6215
imp 6216 89
all 6217
imp 6218 89
* 1 6215
+ 6220 5
= 132 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6219 6226
imp 6227 89
= 837 6107
imp 6229 89
all 6230
imp 6231 89
+ 6112 835
= 132 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6232 6238
imp 6239 89
imp 6228 6240
imp 6213 6241
imp 4932 5962
all 6243
spec 6244 132 1676
spec 6242 1 6245
spec 97 638 1676
mp 6209 6246 6247
mp 5861 6248 1676
mp 6093 6205 6249
mp 5840 6078 6250
intro 6251
mp 5843 5885 6252
intro 6253
mp 5884 1676 6254
intro 6255
gen 6256
mp 5863 5877 6257
intro 6258
dne 6259
intro 6260
mp 985 1676 1676
intro 6262
intro 6263
mp 987 1676 6264
intro 6265
dne 6266
mp 985 6261 6267
intro 6268
mp 873 1676 1676
intro 6270
intro 6271
mp 987 1676 6272
intro 6273
dne 6274
mp 873 6269 6275
intro 6276
mp 988 1676 1676
intro 6278
intro 6279
mp 990 1676 6280
intro 6281
dne 6282
mp 988 6277 6283
intro 6284
mp 252 1676 1676
intro 6286
intro 6287
mp 990 1676 6288
intro 6289
dne 6290
mp 252 6285 6291
intro 6292
mp 991 6293 1676
mp 5846 1676 6294
intro 6295
gen 6296
mp 993 1676 6297
intro 6298
dne 6299
mp 5839 1676 6300
intro 6301
gen 6302
mp 996 1676 6303
intro 6304
dne 6305
intro 6306
gen 6307
gen 6308
gen 6309
mp 1059 5838 6310
intro 6311
= 5 51
= 17 51
= 639 5933
imp 6315 89
all 6316
imp 6317 89
+ 5938 132
= 117 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
= 7 5933
imp 6327 89
all 6328
imp 6329 89
+ 5938 5
= 117 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6330 6336
imp 6337 89
= 117 1
imp 6338 6339
imp 6326 6340
* 51 117
s 6342
= 174 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 17
= 132 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
= 7 6343
imp 6357 89
all 6358
imp 6359 89
+ 6348 5
= 132 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
imp 6368 109
imp 6356 6369
all 6370
= 589 539
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 537 6376
imp 6377 89
= 589 694
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 693 6383
imp 6384 89
imp 6385 109
imp 6378 6386
all 6387
all 6388
all 6389
spec 707 5 1676
spec 6390 1 6391
spec 705 0 6392
spec 6371 17 6393
spec 6341 51 6394
mp 957 6395 1676
mp 252 6396 1676
intro 6397
mp 957 1676 1676
intro 6399
intro 6400
mp 959 1676 6401
intro 6402
dne 6403
mp 957 6398 6404
intro 6405
mp 945 1676 1676
intro 6407
intro 6408
mp 959 1676 6409
intro 6410
dne 6411
mp 945 6406 6412
intro 6413
mp 960 1676 1676
intro 6415
intro 6416
mp 962 1676 6417
intro 6418
dne 6419
mp 960 6414 6420
intro 6421
mp 962 1676 6288
intro 6423
dne 6424
mp 252 6422 6425
intro 6426
mp 963 6427 1676
mp 6314 1676 6428
intro 6429
gen 6430
mp 965 1676 6431
intro 6432
dne 6433
mp 6313 1676 6434
intro 6435
gen 6436
mp 968 1676 6437
intro 6438
dne 6439
intro 6440
gen 6441
gen 6442
mp 973 6312 6443
intro 6444
= 1273 117
imp 6446 89
all 6447
imp 6448 89
= 5104 17
spec 6447 59 1676
* 272 69
= 6452 1
* 4285 5
= 6454 1
= 6454 64
refl 5103
law 6457
subst 6456 1928 117 1676 6458
subst 6455 331 17 1676 6459
= 1 6454
* 4285 1
* 272 70
= 6462 6463
* 589 5
* 6465 1
* 589 59
= 6466 6467
all 6468
spec 86 132 1676
spec 6469 5 6470
spec 6464 1 6471
subst 6461 5103 5104 6472 6458
subst 6453 5103 17 6460 6473
mp 6450 6451 6474
intro 6475
mp 6449 1676 6476
intro 6477
gen 6478
mp 334 1676 6479
intro 6480
dne 6481
mp 4029 1676 6482
intro 6483
gen 6484
mp 334 1676 6485
intro 6486
dne 6487
intro 6488
intro 6489
gen 6490
gen 6491
gen 6492
mp 926 6445 6493
intro 6494
imp 997 89
all 6496
imp 6497 89
imp 911 6498
all 6499
imp 969 89
all 6501
imp 6502 89
ind 911
spec 6501 51 1676
spec 307 1 1676
mp 307 6505 6506
intro 6507
mp 6503 6504 6508
imp 5518 89
all 6510
imp 6511 89
spec 6510 1369 1676
* 117 589
s 6514
+ 6515 1
= 6516 4938
imp 6517 89
all 6518
imp 6519 89
+ 4943 6514
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
imp 6528 89
imp 5483 6529
imp 6530 89
imp 6531 89
imp 252 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 1047 6540
* 117 596
s 6542
+ 6543 1
= 6544 879
imp 6545 89
all 6546
imp 6547 89
+ 884 6542
= 17 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6548 6554
imp 6555 89
imp 6556 89
imp 4728 6557
imp 6558 89
imp 6559 89
imp 252 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 1119 6568
all 6569
spec 907 17 1676
spec 6570 5 6571
spec 6541 1 6572
mp 865 6573 1676
mp 904 6513 6574
intro 6575
mp 6512 1676 6576
intro 6577
gen 6578
mp 910 1676 6579
intro 6580
dne 6581
intro 6582
gen 6583
mp 6500 6509 6584
gen 6585
mp 913 6495 6586
intro 6587
* 132 589
s 6589
+ 6590 1
= 6591 4938
imp 6592 89
all 6593
imp 6594 89
+ 4943 6589
= 17 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
imp 6603 89
imp 5483 6604
imp 6605 89
imp 6606 89
imp 252 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
* 272 596
s 6616
+ 6617 1
= 6618 3646
imp 6619 89
all 6620
imp 6621 89
+ 3651 6616
= 17 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 89
imp 5600 6631
imp 6632 89
imp 6633 89
imp 252 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
= 7 458
imp 6643 89
all 6644
imp 6645 89
* 1 458
+ 6647 5
= 589 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6646 6653
imp 6654 89
imp 6655 271
imp 3638 6656
all 6657
all 6658
imp 6659 89
imp 6630 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 605 271
imp 3684 6668
all 6669
all 6670
imp 6671 89
imp 5700 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
= 800 769
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 766 6685
imp 6686 89
imp 6687 271
imp 760 6688
all 6689
all 6690
imp 6691 89
imp 756 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
all 6700
all 6701
spec 792 5 1676
spec 6702 1 6703
spec 790 376 6704
spec 6680 4229 6705
* 589 767
s 6707
+ 6708 1
= 6709 3693
imp 6710 89
all 6711
imp 6712 89
+ 3698 6707
= 17 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6713 6719
imp 6720 89
imp 6721 89
imp 5688 6722
imp 6723 89
imp 6724 89
imp 252 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 3744 1517
all 6734
all 6735
* 596 800
s 6737
+ 6738 1
= 6739 3750
imp 6740 89
all 6741
imp 6742 89
+ 3755 6737
= 17 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6743 6749
imp 6750 89
imp 6751 89
imp 6736 6752
imp 6753 89
imp 6754 89
imp 252 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
= 117 245
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 243 6768
imp 6769 89
= 272 1247
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 1246 6775
imp 6776 89
imp 5870 6777
imp 3684 6778
all 6779
all 6780
= 117 6714
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6713 6786
imp 6787 89
imp 6788 89
imp 6781 6789
imp 6790 89
imp 6791 89
imp 6770 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
spec 6761 5 1676
spec 6795 1 1676
= 237 6343
imp 6800 89
all 6801
imp 6802 89
+ 6348 51
= 132 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6803 6809
imp 6810 89
= 309 866
imp 6812 89
all 6813
imp 6814 89
= 309 1286
imp 6816 89
all 6817
imp 6818 89
* 51 132
s 6820
= 7 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 5
= 272 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
imp 6834 6338
imp 6819 6835
spec 6658 0 1676
spec 6836 51 6837
spec 313 272 1676
mp 6815 6838 6839
mp 6811 6840 1676
mp 252 1676 6841
= 5 596
imp 6843 89
* 276 272
s 6845
= 1092 6846
imp 6847 89
all 6848
imp 6849 89
* 1 6846
+ 6851 1090
= 589 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
+ 276 1
= 6860 2065
imp 6861 89
all 6862
imp 6863 89
+ 5990 1
= 6865 2488
imp 6866 89
all 6867
imp 6868 89
* 5990 589
s 6870
= 7 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 5
= 596 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
* 5990 132
s 6885
= 7 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 5
= 272 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
imp 6884 6899
imp 6869 6900
* 1 767
imp 776 6655
imp 3744 6903
all 6904
spec 6905 6 1676
spec 6901 6902 6906
= 6865 6
imp 6908 89
all 6909
imp 6910 89
imp 6043 6911
spec 180 6 1676
spec 6912 596 6913
mp 1170 6914 1676
mp 6864 6907 6915
= 742 800
imp 6917 89
all 6918
imp 6919 89
* 376 589
s 6921
= 7 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 5
= 596 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
= 1242 6871
imp 6936 89
all 6937
imp 6938 89
+ 6876 1240
= 596 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6939 6945
imp 6946 89
imp 6935 6947
imp 6920 6948
* 276 596
s 6950
= 1504 6951
imp 6952 89
all 6953
imp 6954 89
* 1 6951
+ 6956 1502
= 767 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6955 6962
imp 6963 89
imp 776 6964
imp 2061 6965
all 6966
spec 6967 5 1676
spec 6949 1 6968
mp 1170 6969 1676
all 6905
imp 3803 810
all 6972
all 6973
= 742 2488
imp 6975 89
all 6976
imp 6977 89
imp 701 6935
imp 6978 6979
imp 6974 6980
s 1727
= 174 6982
imp 6983 89
all 6984
imp 6985 89
* 173 800
s 6987
= 7 6988
imp 6989 89
all 6990
imp 6991 89
* 1 6988
+ 6993 5
= 1239 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6992 6999
imp 7000 89
imp 7001 776
imp 6986 7002
all 7003
all 7004
imp 6655 776
imp 3744 7006
imp 7005 7007
all 7008
* 173 1239
s 7010
= 7 7011
imp 7012 89
all 7013
imp 7014 89
* 1 7011
+ 7016 5
= 1501 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7015 7022
imp 7023 89
imp 7024 809
imp 588 7025
all 7026
all 7027
imp 605 809
imp 817 7029
imp 7028 7030
all 7031
all 7032
* 173 1501
s 7034
= 7 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 5
= 1727 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
= 1239 598
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 595 7053
imp 7054 89
imp 7048 7055
imp 588 7056
all 7057
all 7058
= 767 720
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 718 7064
imp 7065 89
imp 7066 7001
imp 817 7067
imp 7059 7068
all 7069
all 7070
all 7071
* 173 1727
s 7073
= 7 7074
imp 7075 89
all 7076
imp 7077 89
* 1 7074
+ 7079 5
= 2149 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7078 7085
imp 7086 89
imp 7087 605
imp 588 7088
all 7089
all 7090
imp 824 7024
imp 817 7092
imp 7091 7093
all 7094
all 7095
all 7096
all 7097
= 2259 802
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 799 7103
imp 7104 89
imp 7105 605
imp 588 7106
all 7107
all 7108
= 1727 598
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 595 7114
imp 7115 89
imp 824 7116
imp 817 7117
imp 7109 7118
all 7119
all 7120
all 7121
all 7122
all 7123
spec 833 272 1676
spec 7124 132 7125
spec 7098 117 7126
spec 7072 17 7127
spec 7033 1286 7128
spec 7009 5 7129
spec 6981 1 7130
mp 6971 7131 1676
mp 3638 7132 1676
mp 271 7133 1676
mp 6655 6970 7134
mp 6859 6916 7135
intro 7136
= 25 767
imp 7138 89
all 7139
imp 7140 89
imp 1816 89
imp 7142 6043
imp 126 7143
spec 215 5 1676
spec 7144 596 7145
= 742 6
imp 7147 89
all 7148
imp 7149 89
imp 7150 126
spec 345 5 1676
spec 7151 596 7152
mp 3638 7153 1676
mp 7141 7146 7154
mp 6844 7155 1676
mp 1170 7137 7156
mp 1104 1676 7157
intro 7158
* 17 1239
s 7160
+ 7161 1
s 6
* 7163 132
s 7164
= 7162 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 7160
= 272 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
subst 1836 5 596 1676 1838
* 3807 132
s 7180
= 1242 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 1240
= 272 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
* 2065 117
s 7195
= 7 7196
imp 7197 89
all 7198
imp 7199 89
* 1 7196
+ 7201 5
= 132 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7200 7207
imp 7208 89
= 3794 7196
imp 7210 89
all 7211
imp 7212 89
+ 7201 596
= 132 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
+ 2065 1
* 2488 132
s 7223
= 7222 7224
imp 7225 89
all 7226
imp 7227 89
* 1 7224
+ 7229 767
= 272 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7228 7235
imp 7236 89
= 7 7224
imp 7238 89
all 7239
imp 7240 89
+ 7229 5
= 272 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7241 7247
imp 7248 89
= 596 1
imp 7249 7250
imp 7237 7251
* 2545 272
s 7253
= 174 7254
imp 7255 89
all 7256
imp 7257 89
* 1 7254
+ 7259 17
= 589 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7258 7265
imp 7266 89
= 7 7254
imp 7268 89
all 7269
imp 7270 89
+ 7259 5
= 589 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7271 7277
imp 7278 89
imp 7279 109
imp 7267 7280
all 7281
= 174 6922
imp 7283 89
all 7284
imp 7285 89
+ 6927 17
= 596 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 6935 109
imp 7294 7295
all 7296
all 7297
= 767 539
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 537 7303
imp 7304 89
= 767 694
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 693 7310
imp 7311 89
imp 7312 109
imp 7305 7313
all 7314
all 7315
all 7316
spec 707 117 1676
spec 7317 17 7318
spec 7298 596 7319
spec 7282 589 7320
spec 7252 1 7321
* 2065 272
s 7323
= 3794 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 596
= 589 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
= 7222 2065
imp 7338 89
all 7339
imp 7340 89
+ 2488 1
= 7342 2488
imp 7343 89
all 7344
imp 7345 89
* 2488 589
s 7347
= 7 7348
imp 7349 89
all 7350
imp 7351 89
* 1 7348
+ 7353 5
= 596 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7352 7359
imp 7360 89
imp 7361 7249
imp 7346 7362
spec 6905 596 1676
spec 7363 589 7364
spec 97 1286 1676
mp 7341 7365 7366
mp 7337 7367 1676
mp 7221 7322 7368
= 174 502
imp 7370 89
all 7371
imp 7372 89
* 1 502
+ 7374 17
= 272 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7373 7380
imp 7381 89
subst 7382 5 596 1676 1676
mp 7209 7369 7383
subst 7194 589 1 7384 1676
subst 7178 596 5 7179 7385
mp 1104 1676 7386
intro 7387
mp 6844 7159 7388
intro 7389
dne 7390
intro 7391
intro 7392
gen 7393
gen 7394
mp 5600 1676 7395
mp 6630 7396 1676
intro 7397
mp 6633 6842 7398
intro 7399
mp 6636 6799 7400
intro 7401
mp 6797 6798 7402
intro 7403
intro 7404
mp 6659 1676 1676
intro 7406
intro 7407
mp 6661 1676 7408
intro 7409
dne 7410
mp 6659 7405 7411
intro 7412
mp 6630 1676 1676
intro 7414
intro 7415
mp 6661 1676 7416
intro 7417
dne 7418
mp 6630 7413 7419
intro 7420
mp 6662 7421 1676
mp 6763 1676 7422
intro 7423
gen 7424
mp 6664 1676 7425
intro 7426
dne 7427
mp 6733 1676 7428
intro 7429
gen 7430
mp 6667 6706 7431
intro 7432
dne 7433
intro 7434
mp 756 1676 1676
intro 7436
intro 7437
mp 855 1676 7438
intro 7439
dne 7440
mp 756 7435 7441
intro 7442
mp 853 1676 1676
intro 7444
intro 7445
mp 855 1676 7446
intro 7447
dne 7448
mp 853 7443 7449
intro 7450
mp 856 1676 1676
intro 7452
intro 7453
mp 858 1676 7454
intro 7455
dne 7456
mp 856 7451 7457
intro 7458
mp 858 1676 6288
intro 7460
dne 7461
mp 252 7459 7462
intro 7463
mp 859 7464 1676
mp 6642 1676 7465
intro 7466
gen 7467
mp 861 1676 7468
intro 7469
dne 7470
mp 6615 1676 7471
intro 7472
gen 7473
mp 864 1676 7474
intro 7475
dne 7476
intro 7477
gen 7478
gen 7479
gen 7480
mp 908 6588 7481
intro 7482
* 376 596
s 7484
= 7 7485
imp 7486 89
all 7487
imp 7488 89
* 1 7485
+ 7490 5
= 767 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7489 7496
imp 7497 89
imp 7498 89
all 7499
imp 809 89
all 7501
imp 7502 89
= 1239 264
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 262 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
all 7513
spec 413 589 1676
spec 7514 272 7515
spec 7503 5 7516
= 174 7485
imp 7518 89
all 7519
imp 7520 89
+ 7490 17
= 767 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
* 638 767
s 7530
= 7 7531
imp 7532 89
all 7533
imp 7534 89
* 1 7531
+ 7536 5
= 800 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
* 638 589
s 7545
= 174 7546
imp 7547 89
all 7548
imp 7549 89
* 1 7546
+ 7551 17
= 596 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
= 7 7546
imp 7560 89
all 7561
imp 7562 89
+ 7551 5
= 596 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
imp 7571 109
imp 7559 7572
* 640 596
s 7574
= 174 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 17
= 767 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
= 7 7575
imp 7589 89
all 7590
imp 7591 89
+ 7580 5
= 767 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7592 7598
imp 7599 89
imp 7600 109
imp 7588 7601
all 7602
* 376 767
s 7604
= 174 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 17
= 800 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
= 7 7605
imp 7619 89
all 7620
imp 7621 89
+ 7610 5
= 800 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 109
imp 7618 7631
all 7632
all 7633
= 1239 539
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 537 7639
imp 7640 89
= 1239 694
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 693 7646
imp 7647 89
imp 7648 109
imp 7641 7649
all 7650
all 7651
all 7652
spec 707 272 1676
spec 7653 132 7654
spec 7634 17 7655
spec 7603 1 7656
spec 7573 5 7657
= 742 132
imp 7659 89
all 7660
imp 7661 89
= 639 272
imp 7663 89
all 7664
imp 7665 89
imp 7544 7571
imp 7666 7667
imp 760 7002
all 7669
spec 7670 17 1676
spec 7668 1 7671
mp 7662 7672 1676
mp 7498 7673 1676
mp 5989 7658 7674
mp 6176 7675 1676
subst 7544 1 5 7676 1676
mp 7529 1676 7677
intro 7678
gen 7679
mp 7500 7517 7680
intro 7681
dne 7682
intro 7683
intro 7684
intro 7685
gen 7686
gen 7687
gen 7688
gen 7689
gen 7690
gen 7691
gen 7692
mp 834 7483 7693
intro 7694
imp 441 361
imp 322 7696
all 7697
+ 272 17
+ 7699 1
= 7700 5
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
imp 7707 89
imp 322 7708
imp 7709 89
imp 7710 89
all 7711
+ 589 117
+ 7713 1
= 7714 5
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 364 7719
imp 7720 89
imp 7721 89
imp 322 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
spec 374 118 1676
spec 7727 5 7728
imp 809 271
imp 1001 7730
all 7731
all 7732
imp 7733 89
imp 1071 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 776 727
imp 760 7743
all 7744
all 7745
imp 7746 89
all 7747
imp 2426 361
imp 322 7749
all 7750
= 1493 5
imp 7752 89
all 7753
imp 7754 89
imp 809 727
imp 1001 7756
all 7757
all 7758
imp 7759 89
all 7760
imp 7761 89
imp 7755 7762
imp 7751 7763
imp 322 7764
imp 7001 727
imp 588 7766
all 7767
all 7768
imp 7769 89
all 7770
imp 7771 89
imp 2669 7772
imp 364 7773
imp 322 7774
all 7775
= 1501 598
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 595 7781
imp 7782 89
imp 7783 727
imp 588 7784
all 7785
all 7786
imp 7787 89
all 7788
imp 7789 89
imp 6039 7790
imp 364 7791
imp 322 7792
all 7793
all 7794
spec 740 132 1676
spec 7795 117 7796
spec 7776 17 7797
spec 7765 1 7798
mp 322 7799 1676
mp 7698 7800 1676
= 1334 7699
imp 7802 89
all 7803
imp 7804 89
= 1493 7713
imp 7806 89
all 7807
imp 7808 89
imp 7718 7755
imp 7809 7810
imp 113 2669
imp 2578 7812
all 7813
spec 130 132 1676
spec 7814 5237 7815
spec 7811 1 7816
= 5237 5237
spec 7803 5 1676
refl 5237
law 7820
mp 7818 7819 7821
intro 7822
mp 7805 7817 7823
mp 7704 7824 1676
mp 1921 7801 7825
= 3676 1175
imp 7827 89
all 7828
imp 7829 89
+ 1180 272
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7830 7836
imp 7837 89
imp 7001 271
imp 1170 7839
all 7840
all 7841
imp 7842 89
imp 7838 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
* 640 117
s 7852
= 639 7853
imp 7854 89
all 7855
imp 7856 89
* 1 7853
+ 7858 132
= 5 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7857 7864
imp 7865 89
= 132 6648
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 6646 7871
imp 7872 89
= 117 6648
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 6646 7878
imp 7879 89
imp 7873 7880
imp 1001 7881
all 7882
all 7883
imp 7884 89
imp 7866 7885
imp 7886 89
imp 7887 89
all 7888
imp 2426 493
imp 322 7890
all 7891
= 8 589
imp 7893 89
all 7894
imp 7895 89
imp 7896 574
imp 322 7897
all 7898
* 866 132
s 7900
= 174 7901
imp 7902 89
all 7903
imp 7904 89
* 1 7901
+ 7906 17
= 5 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 7905 7912
imp 7913 89
= 272 598
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 595 7919
imp 7920 89
imp 7921 612
imp 1170 7922
all 7923
all 7924
imp 7925 89
imp 7914 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 357 7931
imp 7899 7932
imp 570 7933
imp 357 445
imp 322 7935
all 7936
= 5 6169
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 6168 7942
imp 7943 89
= 589 769
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 766 7949
imp 7950 89
= 117 769
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 766 7956
imp 7957 89
imp 7951 7958
imp 588 7959
all 7960
all 7961
imp 7962 89
imp 7944 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 441 7968
imp 7937 7969
imp 437 7970
all 7971
spec 628 1 1676
spec 627 5 7973
spec 7972 117 7974
spec 7934 17 7975
mp 318 7976 1676
mp 7892 7977 1676
= 7714 17
imp 7979 89
all 7980
imp 7981 89
= 118 7713
imp 7983 89
all 7984
imp 7985 89
+ 596 132
= 133 7987
imp 7988 89
all 7989
imp 7990 89
+ 7987 1
= 7992 5
imp 7993 89
all 7994
imp 7995 89
imp 7996 712
imp 7991 7997
spec 1924 7699 1925
spec 7998 5 7999
+ 17 272
= 8001 7699
spec 7984 272 1676
spec 5185 272 5186
mp 8002 8003 8004
intro 8005
mp 7986 8000 8006
mp 7982 8007 1676
mp 122 7978 8008
= 3736 1288
imp 8010 89
all 8011
imp 8012 89
+ 1293 589
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 7024 271
imp 1282 8022
all 8023
all 8024
imp 8025 89
imp 8021 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
spec 8032 1 1676
imp 809 7880
imp 1001 8036
all 8037
all 8038
imp 8039 89
imp 7866 8040
imp 8041 89
spec 7846 17 1676
mp 7866 1676 1676
= 272 6928
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 6926 8049
imp 8050 89
= 132 6928
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 6926 8056
imp 8057 89
imp 8051 8058
imp 6035 8059
= 272 769
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 766 8065
imp 8066 89
imp 7951 8067
imp 1282 8068
all 8069
spec 8070 5 1676
spec 8060 1 8071
mp 1001 8072 1676
* 376 800
s 8074
= 7 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 5
= 1239 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
imp 8088 8051
imp 6035 8089
imp 7024 7951
imp 1282 8091
all 8092
spec 8093 5 1676
spec 8090 1 8094
mp 1001 8095 1676
mp 809 8096 1676
mp 7873 8073 8097
intro 8098
intro 8099
gen 8100
gen 8101
mp 8039 8044 8102
intro 8103
mp 8042 8043 8104
intro 8105
mp 7848 8035 8106
intro 8107
intro 8108
mp 7884 1676 1676
intro 8110
intro 8111
mp 7886 1676 8112
intro 8113
dne 8114
mp 7884 8109 8115
intro 8116
intro 8044
intro 8118
mp 7886 1676 8119
intro 8120
dne 8121
mp 7866 8117 8122
intro 8123
mp 7887 8124 1676
mp 8034 1676 8125
intro 8126
gen 8127
mp 7889 8009 8128
intro 8129
dne 8130
mp 7851 1676 8131
intro 8132
gen 8133
mp 7748 7826 8134
intro 8135
dne 8136
intro 8137
mp 7704 1676 1676
intro 8139
intro 8140
mp 7706 1676 8141
intro 8142
dne 8143
mp 7704 8138 8144
intro 8145
mp 7698 1676 1676
intro 8147
intro 8148
mp 7706 1676 8149
intro 8150
dne 8151
mp 7698 8146 8152
intro 8153
mp 7707 1676 1676
intro 8155
intro 8156
mp 7709 1676 8157
intro 8158
dne 8159
mp 7707 8154 8160
intro 8161
mp 322 1676 1676
intro 8163
intro 8164
mp 7709 1676 8165
intro 8166
dne 8167
mp 322 8162 8168
intro 8169
mp 7710 8170 1676
mp 7742 1676 8171
intro 8172
gen 8173
mp 7712 7729 8174
intro 8175
dne 8176
gen 8177
gen 8178
gen 8179
gen 8180
mp 793 7695 8181
intro 8182
= 174 132
imp 8184 89
all 8185
imp 8186 89
imp 776 7880
imp 8187 8188
all 8189
all 8190
imp 8191 89
all 8192
imp 8193 89
imp 357 8194
all 8195
= 25 17
imp 8197 89
all 8198
imp 8199 89
spec 8195 5 1676
spec 97 5 1676
mp 8200 8201 8202
intro 8203
= 174 638
imp 8205 89
all 8206
imp 8207 89
imp 8208 8188
all 8209
all 8210
imp 8211 89
all 8212
imp 8213 89
imp 500 8214
imp 8195 8215
all 8216
= 2 17
imp 8218 89
all 8219
imp 8220 89
imp 256 728
all 8222
all 8223
imp 8224 89
all 8225
imp 8226 89
imp 8221 8227
ind 8195
= 0 264
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 262 8234
imp 8235 89
imp 6655 8236
imp 256 8237
all 8238
all 8239
spec 8225 0 1676
= 174 17
imp 8242 89
all 8243
imp 8244 89
spec 186 5 1676
= 742 0
imp 8247 89
all 8248
imp 8249 89
imp 102 6043
imp 8250 8251
spec 6056 0 6057
spec 8252 5 8253
mp 256 8254 1676
spec 102 5 1676
mp 8221 8255 8256
mp 8245 8246 8257
intro 8258
dne 8259
intro 8260
intro 8261
gen 8262
gen 8263
mp 8240 8241 8264
intro 8265
intro 8266
mp 8228 8229 8267
mp 357 1676 1676
= 174 640
imp 8270 89
all 8271
imp 8272 89
imp 809 612
imp 8273 8274
all 8275
all 8276
imp 8277 89
all 8278
imp 8279 89
imp 6935 89
all 8281
imp 776 89
all 8283
imp 8284 89
= 800 264
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 262 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
all 8295
spec 413 272 1676
spec 8296 132 8297
spec 8285 5 8298
imp 7001 7958
imp 870 8300
all 8301
all 8302
imp 8303 89
all 8304
imp 8305 89
* 638 272
s 8307
= 174 8308
imp 8309 89
all 8310
imp 8311 89
* 1 8308
+ 8313 17
= 5 8314
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 8312 8319
imp 8320 89
imp 8067 7958
imp 760 8322
all 8323
all 8324
imp 8325 89
imp 8321 8326
imp 8327 89
imp 8328 89
all 8329
= 309 272
imp 8331 89
all 8332
imp 8333 89
imp 2426 2435
imp 322 8335
all 8336
* 640 589
s 8338
= 174 8339
imp 8340 89
all 8341
imp 8342 89
* 1 8339
+ 8344 17
= 5 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
= 589 802
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 799 8357
imp 8358 89
= 117 802
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 799 8364
imp 8365 89
imp 8359 8366
imp 1001 8367
all 8368
all 8369
imp 8370 89
imp 8352 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 2426 8376
imp 8337 8377
imp 8334 8378
= 309 589
imp 8380 89
all 8381
imp 8382 89
imp 357 2463
imp 322 8384
all 8385
= 5 7522
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 7521 8391
imp 8392 89
= 596 6994
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 6992 8398
imp 8399 89
= 117 6994
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 6992 8405
imp 8406 89
imp 8400 8407
imp 588 8408
all 8409
all 8410
imp 8411 89
imp 8393 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 7896 8417
imp 8386 8418
imp 8383 8419
all 8420
= 767 598
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 595 8426
imp 8427 89
imp 8428 612
imp 588 8429
all 8430
all 8431
imp 8432 89
imp 584 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 357 8438
imp 577 8439
imp 570 8440
all 8441
all 8442
spec 628 5 1676
spec 8443 117 8444
spec 8421 17 8445
spec 8379 1 8446
mp 437 8447 1676
= 8 596
imp 8449 89
all 8450
imp 8451 89
imp 8452 2435
imp 322 8453
spec 8454 1 1676
mp 322 8455 1676
= 133 589
imp 8457 89
all 8458
imp 8459 89
= 25 272
imp 8461 89
all 8462
imp 8463 89
imp 1921 113
imp 8464 8465
spec 130 1 1676
spec 129 117 8467
spec 8466 272 8468
mp 441 8469 1676
mp 8460 8470 1676
mp 7896 8456 8471
intro 8472
intro 8473
gen 8474
mp 448 8448 8475
= 1721 132
imp 8477 89
all 8478
imp 8479 89
imp 6039 113
imp 7141 8481
spec 129 589 8467
spec 8482 117 8483
* 638 596
s 8485
= 7 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 5
= 767 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
= 8 767
imp 8500 89
all 8501
imp 8502 89
imp 8499 8503
= 8 800
imp 8505 89
all 8506
imp 8507 89
imp 809 8508
all 8509
= 8 1239
imp 8511 89
all 8512
imp 8513 89
imp 7510 8514
all 8515
all 8516
spec 633 589 1676
spec 8517 272 8518
spec 8510 17 8519
spec 8504 1 8520
mp 6935 8521 1676
mp 8452 8484 8522
mp 8480 8523 1676
mp 441 8476 8524
imp 7024 8366
imp 4932 8526
all 8527
all 8528
imp 8529 89
all 8530
imp 8531 89
spec 8530 1 1676
= 5 272
imp 8534 89
= 742 596
imp 8536 89
all 8537
imp 8538 89
= 589 7623
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 7622 8544
imp 8545 89
= 132 7623
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 7622 8551
imp 8552 89
imp 8546 8553
imp 8539 8554
= 272 6994
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 6992 8560
imp 8561 89
imp 8400 8562
imp 1170 8563
all 8564
spec 8565 5 1676
spec 8555 1 8566
mp 760 8567 1676
* 376 1239
s 8569
= 7 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 5
= 1501 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
imp 8583 8546
imp 8539 8584
imp 7048 8400
imp 1170 8586
all 8587
spec 8588 5 1676
spec 8585 1 8589
mp 760 8590 1676
mp 7001 8591 1676
mp 8067 8568 8592
intro 8593
= 25 589
imp 8595 89
all 8596
imp 8597 89
spec 7144 272 7145
spec 7151 272 7152
mp 870 8600 1676
mp 8598 8599 8601
mp 8535 8602 1676
mp 760 8594 8603
mp 7958 1676 8604
intro 8605
* 6 767
s 8607
= 174 8608
imp 8609 89
all 8610
imp 8611 89
* 1 8608
+ 8613 17
= 132 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
subst 1836 5 272 1676 1838
* 866 800
s 8623
= 7 8624
imp 8625 89
all 8626
imp 8627 89
* 1 8624
+ 8629 5
= 1239 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8628 8635
imp 8636 89
* 1286 767
s 8638
= 7 8639
imp 8640 89
all 8641
imp 8642 89
* 1 8639
+ 8644 5
= 132 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8643 8650
imp 8651 89
= 639 8624
imp 8653 89
all 8654
imp 8655 89
+ 8629 132
= 1239 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8656 8662
imp 8663 89
* 1286 1239
s 8665
= 3676 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 272
= 1501 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
= 7 8666
imp 8680 89
all 8681
imp 8682 89
+ 8671 5
= 1501 8684
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 8683 8689
imp 8690 89
imp 8691 2427
imp 8679 8692
* 2065 1501
s 8694
= 174 8695
imp 8696 89
all 8697
imp 8698 89
* 1 8695
+ 8700 17
= 1727 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8699 8706
imp 8707 89
= 7 8695
imp 8709 89
all 8710
imp 8711 89
+ 8700 5
= 1727 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8712 8718
imp 8719 89
imp 8720 109
imp 8708 8721
all 8722
* 376 1727
s 8724
= 174 8725
imp 8726 89
all 8727
imp 8728 89
* 1 8725
+ 8730 17
= 2149 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8729 8736
imp 8737 89
= 7 8725
imp 8739 89
all 8740
imp 8741 89
+ 8730 5
= 2149 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8742 8748
imp 8749 89
imp 8750 109
imp 8738 8751
all 8752
all 8753
= 2259 539
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 537 8759
imp 8760 89
= 2259 694
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 693 8766
imp 8767 89
imp 8768 109
imp 8761 8769
all 8770
all 8771
all 8772
spec 707 800 1676
spec 8773 767 8774
spec 8754 272 8775
spec 8723 117 8776
spec 8693 1 8777
mp 8664 8778 1676
mp 8637 8779 1676
subst 8652 117 1 8780 1676
intro 8781
* 6 1239
s 8783
= 174 8784
imp 8785 89
all 8786
imp 8787 89
* 1 8784
+ 8789 17
= 1501 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8788 8795
imp 8796 89
= 1 589
refl 272
law 8799
subst 8798 272 5 8622 8800
subst 8797 5 272 8801 1676
mp 8637 8782 8802
subst 8621 272 5 8622 8803
mp 7958 1676 8804
intro 8805
mp 8535 8606 8806
intro 8807
dne 8808
intro 8809
intro 8810
gen 8811
gen 8812
mp 8303 8533 8813
intro 8814
intro 8815
mp 8325 1676 1676
intro 8817
intro 8818
mp 8327 1676 8819
intro 8820
dne 8821
mp 8325 8816 8822
intro 8823
mp 8321 1676 1676
intro 8825
intro 8826
mp 8327 1676 8827
intro 8828
dne 8829
mp 8321 8824 8830
intro 8831
mp 8328 8832 1676
mp 8532 1676 8833
intro 8834
gen 8835
mp 8330 8525 8836
intro 8837
dne 8838
mp 8306 1676 8839
intro 8840
gen 8841
mp 8282 8299 8842
intro 8843
dne 8844
mp 8280 1676 8845
intro 8846
gen 8847
mp 8193 8269 8848
intro 8849
dne 8850
intro 8851
= 25 173
imp 8853 89
all 8854
imp 8855 89
imp 191 113
imp 8856 8857
spec 129 198 8467
spec 8858 17 8859
spec 107 1 1676
mp 107 8860 8861
mp 500 8862 1676
mp 357 8852 8863
intro 8864
intro 8865
gen 8866
mp 8217 8268 8867
mp 8196 8204 8868
intro 8869
intro 8870
intro 8871
gen 8872
gen 8873
gen 8874
gen 8875
mp 741 8183 8876
intro 8877
+ 547 5
= 8879 272
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 693 8884
imp 8885 89
+ 547 17
= 8887 272
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 537 8892
imp 8893 89
= 742 8308
imp 8895 89
all 8896
imp 8897 89
* 8308 1
+ 8899 117
= 8900 589
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8898 8905
imp 8906 89
= 7 8308
imp 8908 89
all 8909
imp 8910 89
+ 8899 5
= 8912 589
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8911 8917
imp 8918 89
imp 8919 1816
imp 8907 8920
* 8339 1
+ 8922 17
= 8923 596
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8343 8928
imp 8929 89
= 7 8339
imp 8931 89
all 8932
imp 8933 89
+ 8922 5
= 8935 596
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8934 8940
imp 8941 89
imp 8942 109
imp 8930 8943
all 8944
= 664 767
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 663 8950
imp 8951 89
= 382 767
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 380 8957
imp 8958 89
imp 8959 109
imp 8952 8960
all 8961
all 8962
spec 683 132 1676
spec 8963 257 8964
spec 8945 5 8965
spec 8921 1 8966
+ 8313 5
= 589 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8911 8973
imp 8974 89
imp 8975 8919
* 591 1
+ 8977 5
= 8978 596
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 595 8983
imp 8984 89
imp 605 8985
all 8986
= 767 264
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 262 8992
imp 8993 89
= 396 767
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 262 8999
imp 9000 89
imp 8994 9001
all 9002
all 9003
spec 688 132 1676
spec 9004 117 9005
spec 8987 17 9006
spec 8976 5 9007
mp 546 9008 1676
mp 8894 8967 9009
spec 8976 1 9007
mp 701 9011 1676
mp 8886 9010 9012
intro 9013
intro 9014
gen 9015
gen 9016
gen 9017
gen 9018
gen 9019
mp 708 8878 9020
intro 9021
mp 262 1676 1676
intro 9023
intro 9024
mp 270 1676 9025
intro 9026
dne 9027
mp 262 1676 9028
mp 268 1676 1676
intro 9030
intro 9031
mp 270 1676 9032
intro 9033
dne 9034
spec 8889 1 1676
* 505 5
+ 9037 17
= 9038 1
= 1 272
refl 132
law 9041
subst 9040 132 264 1676 9042
= 9038 42
= 547 538
spec 66 258 1676
spec 9045 1 9046
refl 396
law 9048
subst 9044 395 263 9047 9049
subst 9039 264 132 9043 9050
mp 397 9036 9051
intro 9052
mp 8891 1676 9053
intro 9054
gen 9055
mp 267 9035 9056
intro 9057
dne 9058
mp 400 9029 9059
intro 9060
intro 9061
gen 9062
gen 9063
gen 9064
gen 9065
mp 689 9022 9066
intro 9067
imp 650 89
all 9069
+ 645 17
= 646 9071
+ 1 132
= 9073 5184
= 132 117
imp 9074 9075
= 5163 13
= 272 5
imp 9077 9078
all 9079
spec 46 117 1676
spec 9080 17 9081
spec 9076 645 9082
+ 5847 132
= 9084 1
= 589 1
* 640 1
+ 9087 117
+ 5847 117
= 9088 9089
= 742 640
imp 9091 89
all 9092
imp 9093 89
= 639 866
imp 9095 89
all 9096
imp 9097 89
+ 1021 117
= 9099 589
+ 9087 132
= 9101 589
imp 9102 209
imp 9100 9103
imp 9098 9104
= 3676 1286
imp 9106 89
all 9107
imp 9108 89
+ 1174 132
= 9110 596
* 866 1
+ 9112 272
= 9113 596
imp 9114 209
imp 9111 9115
imp 9109 9116
all 9117
= 3736 2065
imp 9119 89
all 9120
imp 9121 89
+ 1287 272
= 9123 767
* 1286 1
+ 9125 17
= 9126 767
imp 9127 209
imp 9124 9128
imp 9122 9129
all 9130
all 9131
= 639 2488
imp 9133 89
all 9134
imp 9135 89
+ 2066 117
= 9137 800
* 2065 1
+ 9139 17
= 9140 800
imp 9141 209
imp 9138 9142
imp 9136 9143
all 9144
all 9145
all 9146
= 646 1239
= 649 1239
imp 9149 209
imp 9148 9150
imp 644 9151
all 9152
all 9153
all 9154
all 9155
spec 658 272 1676
spec 9156 132 9157
spec 9147 17 9158
spec 9132 117 9159
spec 9118 1 9160
spec 9105 5 9161
mp 9094 9162 1676
mp 650 9163 1676
mp 647 9164 1676
mp 113 1820 9165
= 3676 866
imp 9167 89
all 9168
imp 9169 89
= 9084 589
= 9088 589
imp 9172 357
imp 9171 9173
imp 9170 9174
= 3736 1286
imp 9176 89
all 9177
imp 9178 89
+ 1174 272
= 9180 596
+ 9112 132
= 9182 596
imp 9183 209
imp 9181 9184
imp 9179 9185
all 9186
= 3794 2065
imp 9188 89
all 9189
imp 9190 89
+ 1287 589
= 9192 767
imp 9193 9128
imp 9191 9194
all 9195
all 9196
spec 9147 117 9158
spec 9197 17 9198
spec 9187 5 9199
spec 9175 1 9200
mp 644 9201 1676
mp 647 9202 1676
mp 650 9203 1676
mp 209 9166 9204
subst 1836 5 1 9205 1838
subst 1835 1 5 9206 1851
refl 9071
law 9208
subst 9090 5 1 9207 9209
= 1 9099
refl 649
law 9212
subst 9211 649 272 1676 9213
subst 9086 649 9071 9210 9214
subst 9085 272 9071 9215 1676
mp 9072 9083 9216
mp 5722 1676 9217
intro 9218
gen 9219
mp 9070 1676 9220
intro 9221
dne 9222
mp 37 1676 9223
intro 9224
gen 9225
mp 667 1676 9226
intro 9227
dne 9228
intro 9229
mp 675 1676 1676
intro 9231
intro 9232
mp 677 1676 9233
intro 9234
dne 9235
mp 675 9230 9236
intro 9237
mp 380 1676 1676
intro 9239
intro 9240
mp 677 1676 9241
intro 9242
dne 9243
mp 380 9238 9244
intro 9245
mp 678 9246 1676
intro 9247
mp 668 1676 1676
intro 9249
intro 9250
mp 670 1676 9251
intro 9252
dne 9253
mp 668 9248 9254
intro 9255
mp 663 1676 1676
intro 9257
intro 9258
mp 670 1676 9259
intro 9260
dne 9261
mp 663 9256 9262
intro 9263
mp 671 9264 1676
intro 9265
intro 9266
gen 9267
gen 9268
gen 9269
gen 9270
mp 684 9068 9271
intro 9272
s 9084
+ 9274 1
= 9275 9084
imp 9276 89
all 9277
imp 9278 89
spec 186 646 1676
+ 9099 1
= 9281 9084
imp 9282 89
all 9283
imp 9284 89
= 9275 9099
imp 9286 89
all 9287
imp 9288 89
+ 6214 272
s 9290
+ 9291 1
* 866 17
+ 9293 132
= 9292 9294
imp 9295 89
all 9296
imp 9297 89
+ 9294 1
= 9299 5
imp 9300 89
all 9301
imp 9302 89
= 9292 5
imp 9304 89
all 9305
imp 9306 89
imp 9303 9307
imp 9298 9308
* 1286 132
+ 9310 589
s 9311
+ 9312 1
= 9313 17
imp 9314 89
all 9315
imp 9316 89
= 9313 5
imp 9318 89
all 9319
imp 9320 89
imp 113 9321
imp 9317 9322
all 9323
s 646
spec 130 9325 1676
spec 9324 649 9326
spec 9309 646 9327
+ 5847 640
+ 9329 1
= 9330 9099
imp 9331 89
all 9332
imp 9333 89
= 9275 9329
imp 9335 89
all 9336
imp 9337 89
+ 6214 866
= 9292 9339
imp 9340 89
all 9341
imp 9342 89
+ 9339 1
= 9344 5
imp 9345 89
all 9346
imp 9347 89
imp 9348 9307
imp 9343 9349
+ 645 638
spec 9324 9351 9326
spec 9350 649 9352
+ 5847 638
+ 9354 1
= 9355 9329
imp 9356 89
all 9357
imp 9358 89
= 9275 9354
imp 9360 89
all 9361
imp 9362 89
+ 6214 640
= 9292 9364
imp 9365 89
all 9366
imp 9367 89
+ 9364 1
= 9369 5
imp 9370 89
all 9371
imp 9372 89
imp 9373 9307
imp 9368 9374
+ 645 376
spec 9324 9376 9326
spec 9375 9351 9377
= 9325 9376
= 9274 1
imp 9380 9307
spec 115 9325 1676
spec 9381 9376 9382
= 1 9354
addS 645 117
law 9385
refl 9376
law 9387
subst 9384 9376 9325 9386 9388
mp 9379 9383 9389
mp 9363 9378 9390
+ 5847 1
= 9392 5847
imp 9393 89
all 9394
imp 9395 89
+ 6214 1
= 9397 6214
imp 9398 89
all 9399
imp 9400 89
= 3676 5
imp 9402 89
all 9403
imp 9404 89
+ 6214 5
= 9369 9406
imp 9407 89
all 9408
imp 9409 89
imp 9405 9410
imp 9401 9411
+ 9310 1
= 9413 9310
imp 9414 89
all 9415
imp 9416 89
+ 9310 17
+ 9418 1
+ 9310 5
= 9419 9420
imp 9421 89
all 9422
imp 9423 89
imp 113 9424
imp 9417 9425
all 9426
+ 7323 1
= 9428 117
imp 9429 89
all 9430
imp 9431 89
+ 7323 17
+ 9433 1
= 9434 140
imp 9435 89
all 9436
imp 9437 89
imp 113 9438
imp 9432 9439
all 9440
all 9441
spec 149 645 1676
spec 9442 645 9443
spec 9427 376 9444
spec 9412 638 9445
spec 97 645 1676
mp 9396 9446 9447
mp 644 9448 1676
mp 9359 9391 9449
mp 9338 9353 9450
+ 1021 1
= 9452 9099
imp 9453 89
all 9454
imp 9455 89
= 9330 1021
imp 9457 89
all 9458
imp 9459 89
= 9344 9293
imp 9461 89
all 9462
imp 9463 89
+ 9293 1
= 9465 5
imp 9466 89
all 9467
imp 9468 89
imp 9469 9348
imp 9464 9470
+ 9310 1286
+ 9472 1
= 9473 17
imp 9474 89
all 9475
imp 9476 89
= 9473 5
imp 9478 89
all 9479
imp 9480 89
imp 113 9481
imp 9477 9482
all 9483
spec 130 9351 1676
spec 9484 648 9485
spec 9471 649 9486
* 640 173
+ 9488 1
= 9489 1021
imp 9490 89
all 9491
imp 9492 89
= 9330 9488
imp 9494 89
all 9495
imp 9496 89
* 866 376
= 9344 9498
imp 9499 89
all 9500
imp 9501 89
+ 9498 1
= 9503 5
imp 9504 89
all 9505
imp 9506 89
imp 9507 9348
imp 9502 9508
* 638 6
spec 9484 9510 9485
spec 9509 648 9511
= 9351 9510
= 9329 1
imp 9514 9348
spec 115 9351 1676
spec 9515 9510 9516
= 1 9488
mulS 638 5
law 9519
refl 9510
law 9521
subst 9518 9510 9351 9520 9522
mp 9513 9517 9523
mp 9497 9512 9524
= 9503 1174
imp 9526 89
all 9527
imp 9528 89
imp 6043 9529
imp 6213 9530
= 3794 1286
imp 9532 89
all 9533
imp 9534 89
* 1286 17
+ 9536 1
= 9537 1287
imp 9538 89
all 9539
imp 9540 89
imp 113 9541
imp 9535 9542
all 9543
= 7222 117
imp 9545 89
all 9546
imp 9547 89
* 2065 17
+ 9549 1
= 9550 153
imp 9551 89
all 9552
imp 9553 89
imp 113 9554
imp 9548 9555
all 9556
all 9557
spec 162 638 1676
spec 9558 638 9559
spec 9544 6 9560
spec 9531 1 9561
mp 6209 9562 6247
mp 191 9563 1676
mp 9493 9525 9564
mp 9460 9487 9565
= 649 649
spec 9454 17 1676
mp 9567 9568 9213
intro 9569
mp 9456 9566 9570
mp 9334 9451 9571
mp 9289 9328 9572
= 649 646
= 9099 1
imp 9575 9303
spec 115 649 1676
spec 9576 646 9577
= 1 9084
refl 646
law 9580
subst 9579 646 272 1676 9581
subst 9575 272 646 9582 1676
mp 9574 9578 9583
mp 9285 9573 9584
mp 9279 9280 9585
intro 9586
imp 209 89
spec 636 1 1676
spec 635 5 9589
mp 9588 9590 1676
mp 191 9587 9591
intro 9592
dne 9593
intro 9594
intro 9595
intro 9596
gen 9597
gen 9598
gen 9599
gen 9600
gen 9601
gen 9602
mp 659 9273 9603
intro 9604
imp 1835 89
spec 215 1 1676
spec 214 5 9607
imp 365 357
spec 211 5 1676
spec 9609 1 9610
mp 205 9611 1676
mp 209 9608 9612
imp 1816 126
spec 115 5 1676
spec 9614 1 9615
subst 1835 1 5 1676 1851
mp 109 9616 9617
mp 113 1676 9618
intro 9619
mp 9606 9613 9620
intro 9621
gen 9622
gen 9623
mp 637 9605 9624
intro 9625
+ 5 263
= 9627 132
spec 8462 263 1676
* 5 505
+ 17 9630
= 9631 1
= 25 42
spec 15 5 1676
spec 9633 263 9634
subst 9632 264 132 9043 9635
mp 9628 9629 9636
intro 9637
mp 8464 1676 9638
intro 9639
gen 9640
mp 267 9035 9641
intro 9642
dne 9643
intro 9644
gen 9645
gen 9646
gen 9647
gen 9648
mp 634 9626 9649
intro 9650
= 7 132
imp 9652 89
all 9653
imp 9654 89
* 6 272
s 9656
* 9657 1
* 8308 17
s 9659
= 9658 9660
imp 9661 89
all 9662
imp 9663 89
imp 9655 9664
all 9665
imp 9666 89
all 9667
imp 209 445
imp 322 9669
all 9670
* 6 589
s 9672
* 9673 1
* 6922 17
s 9675
= 9674 9676
imp 9677 89
all 9678
imp 9679 89
imp 500 9680
all 9681
imp 9682 89
all 9683
imp 9684 89
imp 9671 9685
imp 437 9686
spec 519 17 1676
spec 9687 5 9688
mp 570 9689 1676
mp 577 9690 1676
+ 8313 117
= 5 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 8898 9697
imp 9698 89
imp 776 7958
imp 760 9700
all 9701
all 9702
imp 9703 89
imp 9699 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
s 9037
* 504 272
+ 9711 17
* 9710 9712
+ 272 9713
= 9714 539
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 537 9719
imp 9720 89
* 8339 117
s 9722
* 8338 596
+ 9724 132
* 9723 9725
+ 596 9726
= 9727 598
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 595 9732
imp 9733 89
imp 605 9734
imp 588 9735
all 9736
all 9737
imp 9738 89
imp 9721 9739
imp 9740 89
s 395
* 257 132
+ 9743 5
* 9742 9744
+ 132 9745
spec 9707 9746 1676
= 25 504
imp 9748 89
all 9749
imp 9750 89
imp 126 7150
spec 180 5 1676
spec 9752 257 9753
= 133 504
imp 9755 89
all 9756
imp 9757 89
imp 1921 126
imp 2789 9759
imp 113 712
imp 1319 9761
all 9762
spec 130 5 1676
spec 9763 117 9764
spec 9760 257 9765
mp 2422 9766 1676
+ 6820 1
= 9768 504
imp 9769 89
all 9770
imp 9771 89
= 133 6820
imp 9773 89
all 9774
imp 9775 89
* 51 272
= 1334 9777
imp 9778 89
all 9779
imp 9780 89
+ 9777 1
= 9782 5
imp 9783 89
all 9784
imp 9785 89
imp 9786 1921
imp 9781 9787
imp 113 7755
imp 2525 9789
all 9790
spec 130 117 1676
spec 9791 6342 9792
spec 9788 257 9793
= 117 6342
imp 2427 1921
spec 115 117 1676
spec 9796 6342 9797
= 1 6820
spec 56 117 1676
refl 6342
law 9801
subst 9799 6342 117 9800 9802
mp 9795 9798 9803
mp 9776 9794 9804
= 133 132
imp 9806 89
all 9807
imp 9808 89
= 309 376
imp 9810 89
all 9811
imp 9812 89
= 309 638
imp 9814 89
all 9815
imp 9816 89
= 9782 645
imp 9818 89
all 9819
imp 9820 89
imp 1921 9821
imp 9817 9822
= 309 640
imp 9824 89
all 9825
imp 9826 89
+ 2382 1
= 9828 1021
imp 9829 89
all 9830
imp 9831 89
imp 113 9832
imp 9827 9833
all 9834
= 9828 153
imp 9836 89
all 9837
imp 9838 89
imp 113 9839
imp 570 9840
all 9841
all 9842
spec 162 51 1676
spec 9843 173 9844
spec 9835 117 9845
spec 9823 117 9846
spec 313 17 1676
mp 9813 9847 9848
spec 97 117 1676
mp 9809 9849 9850
mp 9772 9805 9851
mp 9758 9767 9852
mp 9751 9754 9853
mp 537 1676 9854
* 1 9744
+ 9856 132
* 9857 258
+ 9858 5
= 9746 9859
spec 9716 9857 1676
s 547
* 9862 9712
+ 272 9863
* 1 9712
+ 9865 272
* 9866 505
+ 9867 17
= 9864 9868
s 8899
* 8307 589
+ 9871 5
* 9870 9872
+ 589 9873
* 1 9872
+ 9875 589
* 9876 8308
+ 9877 5
= 9874 9878
all 9879
s 8922
* 8338 17
+ 9882 5
* 9881 9883
+ 17 9884
* 1 9883
+ 9886 17
* 9887 8339
+ 9888 5
= 9885 9889
all 9890
all 9891
spec 532 257 1676
spec 9892 132 9893
spec 9880 5 9894
spec 9869 1 9895
mp 9860 9861 9896
intro 9897
mp 9718 9855 9898
intro 9899
mp 9721 1676 9900
= 8977 9726
imp 9902 89
all 9903
imp 9904 89
* 7485 1
= 9906 5
imp 9907 89
all 9908
imp 9909 89
+ 767 5
= 9911 7522
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 7521 9916
imp 9917 89
imp 9910 9918
imp 7529 9919
+ 9871 117
* 9660 9921
= 174 7531
imp 9923 89
all 9924
imp 9925 89
+ 7536 17
= 800 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
* 7531 1
= 9935 5
imp 9936 89
all 9937
imp 9938 89
+ 800 5
= 9940 9927
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9926 9945
imp 9946 89
imp 9939 9947
imp 9934 9948
all 9949
= 174 8075
imp 9951 89
all 9952
imp 9953 89
+ 8080 17
= 1239 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
* 8075 1
= 9963 5
imp 9964 89
all 9965
imp 9966 89
+ 1239 5
= 9968 9955
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9954 9973
imp 9974 89
imp 9967 9975
imp 9962 9976
all 9977
all 9978
= 1501 539
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 537 9984
imp 9985 89
+ 1501 5
= 9987 539
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 537 9992
imp 9993 89
imp 551 9994
imp 9986 9995
all 9996
all 9997
all 9998
spec 565 589 1676
spec 9999 272 10000
spec 9979 5 10001
spec 9950 1 10002
spec 9920 9922 10003
mp 605 10004 1676
= 8977 9723
imp 10006 89
all 10007
imp 10008 89
* 866 596
s 10010
* 10011 132
s 10012
= 9906 10013
imp 10014 89
all 10015
imp 10016 89
* 10013 5
= 9906 10018
imp 10019 89
all 10020
imp 10021 89
imp 10017 10022
= 9935 17
imp 10024 89
all 10025
imp 10026 89
= 9935 69
imp 10028 89
all 10029
imp 10030 89
imp 10027 10031
all 10032
spec 342 9657 1676
spec 10033 9660 10034
spec 10023 9921 10035
= 7 589
imp 10037 89
all 10038
imp 10039 89
* 6 596
s 10041
* 10042 1
= 10043 10013
imp 10044 89
all 10045
imp 10046 89
imp 10040 10047
spec 10048 5 1676
mp 588 10049 1676
mp 10009 10036 10050
mp 9905 10005 10051
intro 10052
intro 10053
gen 10054
gen 10055
mp 9738 9901 10056
intro 10057
mp 9741 9747 10058
intro 10059
mp 9709 1676 10060
intro 10061
gen 10062
mp 9668 9691 10063
intro 10064
dne 10065
intro 10066
intro 10067
intro 10068
gen 10069
gen 10070
gen 10071
gen 10072
mp 629 9651 10073
intro 10074
mp 537 1676 1676
intro 10076
intro 10077
mp 545 1676 10078
intro 10079
dne 10080
mp 537 1676 10081
mp 543 1676 1676
intro 10083
intro 10084
mp 545 1676 10085
intro 10086
dne 10087
+ 589 17
= 10089 9692
imp 10090 89
all 10091
imp 10092 89
= 8899 17
imp 10094 89
all 10095
+ 596 117
+ 8344 132
= 10097 10098
imp 10099 89
all 10100
imp 10101 89
* 8 8308
+ 10103 117
= 10089 10104
spec 10100 8 1676
* 18 8339
+ 10107 132
= 5184 10108
* 5 8308
+ 10110 117
= 1 596
refl 589
law 10113
subst 10112 589 10111 1676 10114
* 17 8339
+ 10116 132
+ 10117 1
= 10118 10108
* 8339 5
= 1 10120
refl 8899
law 10122
subst 10121 8899 17 1676 10123
subst 5725 17 8899 10124 5733
+ 10117 10120
= 10126 1
* 1 4242
* 5 4242
+ 273 117
+ 10129 10130
+ 5 10131
+ 4233 10132
+ 10128 10133
+ 1 10134
= 1 10108
= 10108 1
+ 10129 273
+ 5 10138
+ 4233 10139
+ 10128 10140
+ 1 10141
+ 10142 117
* 272 589
* 5 10144
* 17 10144
+ 10146 5723
+ 17 10147
+ 927 10148
+ 10145 10149
+ 5 10150
+ 10151 132
= 10152 1
+ 10141 117
+ 1 10154
+ 10150 132
+ 5 10156
= 10157 8
= 10156 1
+ 10140 117
+ 10128 10160
+ 10149 132
+ 10145 10162
+ 10145 1
= 10163 10164
= 10162 1
+ 10139 117
+ 4233 10167
+ 10148 132
+ 927 10169
+ 927 1
= 10170 10171
= 10169 1
+ 10138 117
+ 5 10174
+ 10147 132
+ 17 10176
= 10177 25
+ 10147 1
+ 5723 1
+ 10146 10180
= 10179 10181
* 589 596
* 117 10183
+ 10184 5
+ 10185 1
+ 10184 8
= 10186 10187
all 10188
spec 23 10129 1676
spec 10189 273 10190
spec 10182 117 10191
refl 10175
law 10193
subst 10178 10174 10131 10192 10194
+ 10148 1
+ 17 10179
= 10196 10197
+ 117 8
= 164 10199
all 10200
spec 23 5 1676
spec 10201 10138 10202
spec 10198 117 10203
subst 10173 10175 10132 10195 10204
refl 10168
law 10206
subst 10172 10167 10132 10205 10207
+ 10149 1
+ 927 10196
= 10209 10210
+ 3560 5
+ 10212 1
+ 3560 8
= 10213 10214
all 10215
spec 23 4233 1676
spec 10216 10139 10217
spec 10211 117 10218
subst 10166 10168 10133 10208 10219
refl 10161
law 10221
subst 10165 10160 10133 10220 10222
+ 10150 1
+ 10145 10209
= 10224 10225
* 17 10183
+ 10227 5
+ 10228 1
+ 10227 8
= 10229 10230
all 10231
spec 23 10128 1676
spec 10232 10140 10233
spec 10226 117 10234
subst 10159 10161 10134 10223 10235
refl 10155
law 10237
subst 10158 10154 10134 10236 10238
+ 10151 1
+ 5 10224
= 10240 10241
spec 23 1 1676
spec 22 10141 10243
spec 10242 117 10244
subst 10153 10155 10135 10239 10245
= 10108 9073
= 10107 1
+ 4242 272
+ 51 10249
* 13 10250
+ 5 17
+ 10144 589
+ 51 10253
* 10252 10254
= 10255 1
+ 10128 4233
+ 1 10257
+ 10258 10139
+ 10145 927
+ 5 10260
+ 10261 10148
= 10262 1
+ 10257 10139
+ 1 10264
+ 10260 10148
+ 5 10266
= 10267 8
+ 10260 1
+ 10145 10171
= 10269 10270
spec 10232 4233 10233
spec 10271 10139 10272
refl 10265
law 10274
subst 10268 10264 10141 10273 10275
+ 10261 1
+ 5 10269
= 10277 10278
spec 22 10257 10243
spec 10279 10139 10280
subst 10263 10265 10142 10276 10281
* 1 10250
* 5 10250
+ 10283 10284
* 5 10254
* 17 10254
+ 10286 10287
= 10288 1
+ 10258 10284
+ 10261 10287
= 10291 10277
= 10287 1
* 5 51
* 5 10249
+ 10294 10295
* 17 51
* 17 10253
+ 10297 10298
= 10299 1
+ 5 10295
+ 17 10298
= 10302 25
+ 10144 1
* 17 10304
+ 10146 70
= 10305 10306
* 117 8
+ 153 331
= 10308 10309
all 10310
spec 74 5 1676
spec 10311 4242 10312
spec 10307 272 10313
refl 10301
law 10315
subst 10303 10295 10138 10314 10316
+ 1 10298
= 10299 10318
refl 10296
law 10320
subst 10319 10294 5 4878 10321
subst 10300 10301 10139 10317 10322
* 17 309
+ 10297 70
= 10324 10325
spec 10311 51 10312
spec 10326 10249 10327
subst 10293 10296 10139 10323 10328
refl 10290
law 10330
subst 10292 10284 10139 10329 10331
+ 1 10287
= 10288 10333
= 10286 1
* 1 10249
+ 52 10336
* 5 10253
+ 10294 10338
= 10339 1
+ 1 10336
+ 5 10338
= 10342 8
* 5 10304
+ 10145 59
= 10344 10345
spec 74 1 1676
spec 73 4242 10347
spec 10346 272 10348
refl 10341
law 10350
subst 10343 10336 10257 10349 10351
+ 1 10338
= 10339 10353
spec 53 1 1676
refl 10337
law 10356
subst 10354 52 1 10355 10357
subst 10340 10341 10258 10352 10358
* 5 309
+ 10294 59
= 10360 10361
spec 73 51 10347
spec 10362 10249 10363
subst 10335 10337 10258 10359 10364
refl 10285
law 10366
subst 10334 10283 10258 10365 10367
subst 10289 10290 10259 10332 10368
* 10252 1
+ 59 70
= 10370 10371
spec 80 1 1676
spec 79 5 10373
spec 10372 10250 10374
subst 10256 10285 10259 10369 10375
subst 10256 10259 10142 10282 10376
* 13 8308
* 10252 8339
= 10379 10370
= 8339 1
+ 10249 51
+ 10253 51
= 10383 1
+ 51 272
+ 4242 10385
+ 10144 309
+ 51 10304
= 10387 10388
+ 10183 8
+ 10183 1
+ 5 10391
= 10390 10392
all 10393
spec 34 4242 1676
spec 10394 51 10395
spec 10389 272 10396
+ 4242 5227
+ 589 51
+ 10144 10399
= 10400 10304
+ 1 589
= 1493 10402
spec 15 272 1676
spec 10403 51 10404
refl 10398
law 10406
subst 10401 5227 10385 10405 10407
+ 10253 1
+ 10144 1493
= 10409 10410
+ 10183 5
+ 10412 1
= 10413 10390
all 10414
spec 23 4242 1676
spec 10415 272 10416
spec 10411 51 10417
subst 10384 10398 10386 10408 10418
subst 10384 10386 10250 10397 10419
s 10249
= 1 10383
+ 10249 0
s 10423
+ 10253 0
s 10425
= 10426 198
add0 10249
law 10428
refl 10424
law 10430
subst 10427 10423 10249 10429 10431
addS 10249 0
law 10433
subst 10384 10424 10421 10432 10434
refl 10382
law 10436
subst 10422 10382 10421 10435 10437
= 8339 198
= 8338 1
* 5213 272
* 10385 589
= 10442 1
+ 272 4242
spec 10403 4242 10404
+ 9777 4242
* 51 589
+ 10447 10144
+ 1 10144
= 10448 10449
spec 56 272 1676
refl 10446
law 10452
subst 10450 9777 272 10451 10453
* 10385 1
+ 55 1273
= 10455 10456
+ 51 5
* 10458 1
+ 55 59
= 10459 10460
all 10461
spec 80 51 1676
spec 10462 132 10463
spec 10457 272 10464
subst 10443 10446 10444 10454 10465
subst 10443 10444 10249 10445 10466
= 8338 4964
= 640 1
= 1 5227
= 5227 1
+ 132 0
s 10472
= 4803 198
add0 132
law 10475
refl 10473
law 10477
subst 10474 10472 132 10476 10478
addS 132 0
law 10480
subst 10471 10473 638 10479 10481
refl 5225
law 10483
subst 10470 5225 638 10482 10484
subst 10469 5225 5213 5230 10485
refl 8307
law 10487
subst 10468 638 5213 10486 10488
subst 10440 10441 10249 10467 10489
refl 8308
law 10491
subst 10439 8307 10249 10490 10492
subst 10381 10421 10382 10438 10493
subst 10381 10382 10250 10420 10494
refl 10378
law 10496
subst 10380 8308 10250 10495 10497
= 10107 8344
spec 9633 1 9634
refl 10103
law 10501
subst 10499 8 13 10500 10502
subst 10248 10378 10251 10498 10503
subst 10248 10251 10142 10377 10504
refl 10104
law 10506
subst 10247 10103 10142 10505 10507
subst 10137 10143 10135 10246 10508
subst 10136 10104 10135 10509 10507
+ 10132 10258
+ 5723 132
+ 10146 10512
+ 17 10513
+ 10514 10261
= 10515 1
+ 4233 10131
+ 10128 10517
+ 1 10518
+ 5 10519
+ 927 10513
+ 10145 10521
+ 5 10522
+ 17 10523
= 10524 1
+ 5 10518
+ 1 10526
+ 17 10522
+ 5 10528
= 10529 8
= 10528 1
+ 5 10517
+ 10128 10532
+ 17 10521
+ 10145 10534
= 10535 10164
+ 17 10171
+ 927 25
= 10537 10538
+ 5 118
= 10199 10540
all 10541
spec 34 5 1676
spec 10542 4233 10543
spec 10539 10131 10544
refl 10533
law 10546
subst 10536 10532 10133 10545 10547
+ 17 10164
+ 10145 25
= 10549 10550
spec 10542 10128 10543
spec 10551 10517 10552
subst 10531 10533 10134 10548 10553
refl 10527
law 10555
subst 10530 10526 10134 10554 10556
spec 10542 1 10543
spec 32 10518 10558
subst 10525 10527 10135 10557 10559
+ 10131 10258
+ 5 10561
+ 10513 10261
+ 17 10563
= 10564 25
= 10563 1
+ 4233 10130
+ 10128 10567
+ 1 10568
+ 10129 10569
+ 927 10512
+ 10145 10571
+ 5 10572
+ 10146 10573
= 10574 1
+ 10129 10568
+ 1 10576
+ 10146 10572
+ 5 10578
= 10579 8
= 10578 1
+ 10129 10567
+ 10128 10582
+ 10146 10571
+ 10145 10584
= 10585 10164
+ 10146 10171
+ 10146 1
+ 927 10588
= 10587 10589
+ 10184 1
+ 5 10591
= 10187 10592
all 10593
spec 34 10129 1676
spec 10594 4233 10595
spec 10590 10130 10596
refl 10583
law 10598
subst 10586 10582 10517 10597 10599
+ 10146 10164
+ 10145 10588
= 10601 10602
spec 10594 10128 10595
spec 10603 10567 10604
subst 10581 10583 10518 10600 10605
refl 10577
law 10607
subst 10580 10576 10518 10606 10608
+ 10146 8
+ 5 10588
= 10610 10611
spec 10594 1 10595
spec 10612 10568 10613
subst 10575 10577 10519 10609 10614
+ 10130 10258
+ 10129 10616
+ 10512 10261
+ 10146 10618
= 10619 10588
= 10618 1
+ 4233 117
+ 10128 10622
+ 1 10623
+ 273 10624
+ 927 132
+ 10145 10626
+ 5 10627
+ 5723 10628
= 10629 1
+ 273 10623
+ 1 10631
+ 5723 10627
+ 5 10633
= 10634 8
= 10633 1
+ 273 10622
+ 10128 10637
+ 5723 10626
+ 10145 10639
= 10640 10164
+ 5723 10171
+ 927 10180
= 10642 10643
+ 6542 8
+ 6542 1
+ 5 10646
= 10645 10647
all 10648
spec 34 273 1676
spec 10649 4233 10650
spec 10644 117 10651
refl 10638
law 10653
subst 10641 10637 10567 10652 10654
+ 5723 10164
+ 10145 10180
= 10656 10657
spec 10649 10128 10650
spec 10658 10622 10659
subst 10636 10638 10568 10655 10660
refl 10632
law 10662
subst 10635 10631 10568 10661 10663
+ 5723 8
+ 5 10180
= 10665 10666
spec 10649 1 10650
spec 10667 10623 10668
subst 10630 10632 10569 10664 10669
+ 117 10258
+ 273 10671
+ 132 10261
+ 5723 10673
= 10674 10180
= 10673 1
+ 117 10257
+ 1 10677
+ 132 10260
+ 5 10679
= 10680 8
= 10679 1
+ 117 4233
+ 10128 10683
+ 132 927
+ 10145 10685
= 10686 10164
= 133 9073
spec 15 117 1676
spec 10688 4233 10689
refl 10684
law 10691
subst 10687 10683 10622 10690 10692
+ 132 10164
+ 10145 133
= 10694 10695
+ 272 8
+ 5 1334
= 10697 10698
all 10699
spec 34 117 1676
spec 10700 10128 10701
spec 10696 4233 10702
subst 10682 10684 10623 10693 10703
refl 10678
law 10705
subst 10681 10677 10623 10704 10706
spec 10700 1 10701
spec 5220 10257 10708
subst 10676 10678 10624 10707 10709
refl 10672
law 10711
subst 10675 10671 10624 10710 10712
+ 10512 1
+ 5723 133
= 10714 10715
+ 6542 5
+ 10717 1
= 10718 10645
all 10719
spec 23 273 1676
spec 10720 117 10721
spec 10716 10258 10722
subst 10621 10672 10625 10713 10723
subst 10621 10625 10569 10670 10724
refl 10617
law 10726
subst 10620 10616 10569 10725 10727
+ 10513 1
+ 10146 10714
= 10729 10730
spec 10189 10130 10190
spec 10731 10258 10732
subst 10566 10617 10570 10728 10733
subst 10566 10570 10519 10615 10734
refl 10562
law 10736
subst 10565 10561 10519 10735 10737
+ 10514 1
+ 17 10729
= 10739 10740
spec 10201 10131 10202
spec 10741 10258 10742
subst 10516 10562 10520 10738 10743
subst 10516 10520 10135 10560 10744
+ 10132 8899
+ 10514 10120
= 10747 10739
= 10120 1
* 10250 1
* 10254 5
= 10751 1
* 10249 1
+ 55 10753
* 10253 5
+ 238 10755
= 10756 1
+ 1 10753
+ 5 10755
= 10759 8
= 10755 1
+ 4292 1273
* 10144 5
+ 10763 6465
= 10764 1
+ 10128 1273
+ 10145 6465
= 10767 10164
= 1544 4964
spec 66 272 1676
spec 10769 1 10770
refl 10766
law 10772
subst 10768 1273 4233 10771 10773
+ 1 6465
= 10764 10775
= 10763 1
* 132 4233
* 272 927
= 10779 1
* 2989 272
* 273 1
* 5 1273
= 10782 10783
spec 85 132 5094
spec 10784 272 10785
* 1418 272
* 4273 589
= 10788 4964
spec 4234 1 4235
refl 10787
law 10791
subst 10789 1418 2989 10790 10792
= 1 10788
spec 6469 1 6470
spec 4276 272 10795
subst 10794 10787 10778 10796 10792
subst 10780 10787 10781 10793 10797
subst 10780 10781 10128 10786 10798
* 272 6465
= 10800 1273
refl 4293
law 10802
subst 10801 1273 4233 10771 10803
* 10144 1
* 272 1544
= 10805 10806
spec 6469 272 6470
spec 10807 1 10808
subst 10777 4293 10778 10804 10809
subst 10777 10778 10128 10799 10810
refl 10762
law 10812
subst 10776 4292 10128 10811 10813
subst 10765 10766 10257 10774 10814
* 10253 1
+ 10805 1544
= 10816 10817
* 10412 1
* 10183 1
+ 10820 59
= 10819 10821
all 10822
spec 80 4242 1676
spec 10823 272 10824
spec 10818 1 10825
subst 10761 10762 10257 10815 10826
refl 10758
law 10828
subst 10760 10753 10257 10827 10829
+ 1 10755
= 10756 10831
spec 56 1 1676
refl 10754
law 10834
subst 10832 55 1 10833 10835
subst 10757 10758 10258 10830 10836
* 10254 1
+ 55 10816
= 10838 10839
spec 10462 10249 10463
spec 10840 1 10841
subst 10752 10754 10258 10837 10842
= 10120 64
subst 10844 8308 10250 10495 10123
subst 10749 10750 10258 10843 10845
refl 10746
law 10847
subst 10748 8899 10258 10846 10848
+ 1 10120
= 10126 10850
= 10117 1
= 10117 9073
= 10116 1
= 10116 70
refl 10110
law 10856
subst 10855 8308 10250 10495 10857
subst 10854 10284 10139 10329 10858
refl 10111
law 10860
subst 10853 10110 10139 10859 10861
subst 10852 10167 10132 10205 10862
+ 10111 8899
refl 10864
law 10865
subst 10851 10111 10132 10863 10866
subst 10127 10746 10511 10849 10867
subst 10127 10511 10135 10745 10868
subst 10127 10135 10104 10510 10869
subst 10119 8899 17 10125 10870
subst 10109 10111 589 10115 10871
mp 10105 10106 10872
intro 10873
mp 10102 1676 10874
intro 10875
gen 10876
mp 10096 1676 10877
intro 10878
dne 10879
mp 10093 1676 10880
intro 10881
gen 10882
mp 542 10088 10883
intro 10884
dne 10885
mp 556 10082 10886
intro 10887
intro 10888
intro 10889
gen 10890
gen 10891
gen 10892
gen 10893
gen 10894
mp 566 10075 10895
intro 10896
+ 4227 17
* 743 10898
+ 117 10899
= 10900 1
* 1 4250
* 1 3566
* 117 117
* 17 10904
* 1 10905
+ 17 3566
+ 5 10907
+ 10906 10908
+ 10903 10909
+ 10902 10910
+ 64 10911
* 5 10898
+ 10913 117
* 10914 638
+ 10915 17
= 1 10916
= 10916 1
+ 10906 10907
+ 10903 10919
+ 10902 10920
+ 64 10921
+ 10922 5
* 5 4229
* 132 132
* 117 10925
* 5 10926
+ 117 4238
+ 10927 10928
+ 4239 10929
+ 10924 10930
+ 3333 10931
+ 10932 17
= 10933 1
+ 10921 5
+ 64 10935
+ 10931 17
+ 3333 10937
+ 3333 1
= 10938 10939
= 10937 1
+ 10920 5
+ 10902 10942
+ 10930 17
+ 10924 10944
+ 10924 1
= 10945 10946
= 10944 1
+ 10919 5
+ 10903 10949
+ 10929 17
+ 4239 10951
+ 4239 1
= 10952 10953
= 10951 1
+ 10907 5
+ 10906 10956
+ 10928 17
+ 10927 10958
+ 10927 1
= 10959 10960
= 10958 1
+ 5 3566
+ 17 10963
+ 117 25
+ 17 118
= 10965 10966
spec 5221 5 5222
spec 10967 3566 10968
+ 3566 5
+ 17 10970
+ 4238 17
+ 117 10972
= 10973 118
+ 4238 1
+ 1 4238
= 10975 10976
spec 15 3566 1676
spec 10977 5 10978
refl 10971
law 10980
subst 10974 10970 10963 10979 10981
+ 10928 1
+ 117 10975
= 10983 10984
spec 5240 3566 5241
spec 10985 5 10986
subst 10962 10971 10964 10982 10987
subst 10962 10964 10908 10969 10988
refl 10957
law 10990
subst 10961 10956 10908 10989 10991
+ 10929 1
+ 10927 10983
= 10993 10994
* 272 272
* 132 10996
* 17 10997
+ 10998 5
+ 10999 1
+ 10998 8
= 11000 11001
all 11002
spec 23 10906 1676
spec 11003 10907 11004
spec 10995 5 11005
subst 10955 10957 10909 10992 11006
refl 10950
law 11008
subst 10954 10949 10909 11007 11009
+ 10930 1
+ 4239 10993
= 11011 11012
* 17 4242
+ 11014 5
+ 11015 1
+ 11014 8
= 11016 11017
all 11018
spec 23 10903 1676
spec 11019 10919 11020
spec 11013 5 11021
subst 10948 10950 10910 11010 11022
refl 10943
law 11024
subst 10947 10942 10910 11023 11025
+ 10931 1
+ 10924 11011
= 11027 11028
* 17 874
+ 11030 5
+ 11031 1
+ 11030 8
= 11032 11033
all 11034
spec 23 10902 1676
spec 11035 10920 11036
spec 11029 5 11037
subst 10941 10943 10911 11026 11038
refl 10936
law 11040
subst 10940 10935 10911 11039 11041
+ 10932 1
+ 3333 11027
= 11043 11044
+ 10970 1
+ 3566 8
= 11046 11047
all 11048
spec 23 64 1676
spec 11049 10921 11050
spec 11045 5 11051
subst 10934 10936 10912 11042 11052
= 10916 42
= 10915 1
+ 10903 17
+ 64 11056
* 11057 5157
+ 4239 117
+ 3333 11059
* 11060 5213
= 11061 1
+ 64 10902
+ 11063 10920
+ 3333 10924
+ 11065 1
+ 3333 10946
= 11066 11067
spec 11049 10902 11050
spec 11068 10920 11069
* 64 5157
* 11056 5157
+ 11071 11072
* 3333 5213
* 11059 5213
+ 11074 11075
= 11076 1
+ 11063 11072
+ 11065 11075
= 11079 11066
= 11075 1
+ 10903 10906
+ 11082 10907
+ 4239 10927
+ 11084 1
+ 4239 10960
= 11085 11086
spec 11019 10906 11020
spec 11087 10907 11088
* 10903 5157
* 17 5157
+ 11090 11091
* 4239 5213
* 117 5213
+ 11093 11094
= 11095 1
+ 11082 11091
+ 11084 11094
= 11098 11085
= 11094 1
+ 10297 3566
* 117 51
+ 11102 4238
= 11103 10976
spec 53 17 1676
refl 11101
law 11106
subst 11104 10297 17 11105 11107
* 117 309
+ 11102 331
= 11109 11110
* 132 8
+ 1928 1418
= 11112 11113
all 11114
spec 74 17 1676
spec 11115 51 11116
spec 11111 117 11117
subst 11100 11101 10907 11108 11118
refl 11097
law 11120
subst 11099 11091 10907 11119 11121
+ 1 11094
= 11095 11123
= 11093 1
* 10903 51
* 10903 117
+ 11126 11127
* 4239 51
* 4239 132
+ 11129 11130
= 11131 1
+ 10903 11127
+ 4239 11130
= 11134 10953
= 11130 1
* 3566 117
* 1 11137
* 4238 132
* 5 11139
= 11140 59
* 4238 1
* 117 1418
= 11142 11143
all 5105
spec 86 17 1676
spec 11145 117 11146
spec 11144 117 11147
refl 11138
law 11149
subst 11141 11137 10905 11148 11150
* 4239 1
* 5 11142
= 11152 11153
spec 85 3566 5094
spec 11154 117 11155
subst 11136 11138 10906 11151 11156
refl 11133
law 11158
subst 11135 11127 10906 11157 11159
+ 1 11130
= 11131 11161
spec 53 10903 1676
refl 11128
law 11164
subst 11162 11126 10903 11163 11165
subst 11132 11133 11082 11160 11166
* 4239 309
+ 11129 11152
= 11168 11169
* 11014 8
* 11014 5
* 11014 1
+ 11172 11173
= 11171 11174
all 11175
spec 74 10903 1676
spec 11176 51 11177
spec 11170 117 11178
subst 11125 11128 11082 11167 11179
refl 11092
law 11181
subst 11124 11090 11082 11180 11182
subst 11096 11097 11083 11122 11183
* 11059 1
+ 11152 331
= 11185 11186
* 11015 1
+ 11173 59
= 11188 11189
all 11190
spec 80 10903 1676
spec 11191 17 11192
spec 11187 5157 11193
subst 11081 11092 11083 11184 11194
subst 11081 11083 10920 11089 11195
refl 11078
law 11197
subst 11080 11072 10920 11196 11198
+ 1 11075
= 11076 11200
= 11074 1
* 64 51
* 64 117
+ 11203 11204
* 3333 51
* 3333 132
+ 11206 11207
= 11208 1
+ 64 11204
+ 3333 11207
= 11211 10939
* 3333 1
* 5 70
= 11213 11214
spec 85 5 5094
spec 11215 117 11216
refl 11210
law 11218
subst 11212 11204 10902 11217 11219
+ 1 11207
= 11208 11221
spec 53 64 1676
refl 11205
law 11224
subst 11222 11203 64 11223 11225
subst 11209 11210 11063 11220 11226
* 3333 309
+ 11206 11213
= 11228 11229
* 3566 8
* 3566 5
* 3566 1
+ 11232 11233
= 11231 11234
all 11235
spec 74 64 1676
spec 11236 51 11237
spec 11230 117 11238
subst 11202 11205 11063 11227 11239
refl 11073
law 11241
subst 11201 11071 11063 11240 11242
subst 11077 11078 11064 11199 11243
* 11060 1
+ 11213 11185
= 11245 11246
* 10970 1
+ 11233 59
= 11248 11249
all 11250
spec 80 64 1676
spec 11251 11056 11252
spec 11247 5157 11253
subst 11062 11073 11064 11244 11254
subst 11062 11064 10922 11070 11255
* 11057 376
* 11060 638
= 11258 11245
= 638 1
spec 10688 51 10689
= 1 5225
= 5225 1
= 10473 198
add0 117
law 11265
refl 5192
law 11267
subst 11264 4911 117 11266 11268
addS 117 0
law 11270
subst 11263 5192 376 11269 11271
refl 5188
law 11273
subst 11262 5188 376 11272 11274
subst 11260 5188 5157 11261 11275
refl 11257
law 11277
subst 11259 376 5157 11276 11278
* 1 638
= 10915 11280
= 10914 1
+ 64 10903
+ 11283 17
+ 3333 4239
+ 11285 1
+ 3333 10953
= 11286 11287
spec 11049 10903 11050
spec 11288 17 11289
= 10914 5184
= 10913 1
* 1 10963
* 5 25
+ 3333 59
= 11294 11295
spec 73 5 10347
spec 11296 3566 11297
= 10913 59
= 10898 1
= 10898 42
spec 4264 17 4265
refl 522
law 11303
subst 11301 426 3566 11302 11304
subst 11300 10970 10963 10979 11305
refl 525
law 11307
subst 11299 522 10963 11306 11308
subst 11292 11293 11283 11298 11309
refl 526
law 11311
subst 11291 525 11283 11310 11312
subst 11282 11284 11057 11290 11313
refl 527
law 11315
subst 11281 526 11057 11314 11316
subst 11055 11257 11058 11279 11317
subst 11055 11058 10922 11256 11318
refl 528
law 11320
subst 11054 527 10922 11319 11321
subst 10918 10923 10912 11053 11322
subst 10917 528 10912 11323 11321
+ 10906 10963
+ 10903 11325
+ 10902 11326
+ 64 11327
+ 17 11328
+ 17 4238
+ 10927 11330
+ 4239 11331
+ 10924 11332
+ 3333 11333
+ 117 11334
= 11335 1
+ 17 11327
+ 64 11337
+ 117 11333
+ 3333 11339
= 11340 10939
= 11339 1
+ 17 11326
+ 10902 11343
+ 117 11332
+ 10924 11345
= 11346 10946
= 11345 1
+ 17 11325
+ 10903 11349
+ 117 11331
+ 4239 11351
= 11352 10953
= 11351 1
+ 10906 10964
+ 117 11330
+ 10927 11356
= 11357 10960
refl 11355
law 11359
subst 11358 10964 10908 10969 11360
+ 117 10960
+ 10927 118
= 11362 11363
spec 5221 10906 5222
spec 11364 10963 11365
subst 11354 11355 10909 11361 11366
refl 11350
law 11368
subst 11353 11349 10909 11367 11369
+ 117 10953
+ 4239 118
= 11371 11372
spec 5221 10903 5222
spec 11373 11325 11374
subst 11348 11350 10910 11370 11375
refl 11344
law 11377
subst 11347 11343 10910 11376 11378
+ 117 10946
+ 10924 118
= 11380 11381
spec 5221 10902 5222
spec 11382 11326 11383
subst 11342 11344 10911 11379 11384
refl 11338
law 11386
subst 11341 11337 10911 11385 11387
+ 117 10939
+ 3333 118
= 11389 11390
spec 5221 64 5222
spec 11391 11327 11392
subst 11336 11338 10912 11388 11393
= 10900 118
= 10899 1
+ 1 1048
+ 51 11397
* 11398 10963
+ 5 4245
+ 51 11400
* 11401 11330
= 11402 1
+ 10902 11082
+ 64 11404
+ 10963 11405
+ 10924 11084
+ 3333 11407
+ 11330 11408
= 11409 1
+ 10906 3566
+ 10903 11411
+ 10902 11412
+ 64 11413
+ 5 11414
+ 10927 4238
+ 4239 11416
+ 10924 11417
+ 3333 11418
+ 17 11419
= 11420 1
+ 5 11413
+ 64 11422
+ 17 11418
+ 3333 11424
= 11425 10939
= 11424 1
+ 5 11412
+ 10902 11428
+ 17 11417
+ 10924 11430
= 11431 10946
= 11430 1
+ 5 11411
+ 10903 11434
+ 17 11416
+ 4239 11436
= 11437 10953
+ 17 10960
+ 10927 25
= 11439 11440
spec 10542 10906 10543
spec 11441 3566 11442
refl 11435
law 11444
subst 11438 11434 11325 11443 11445
+ 17 10953
+ 4239 25
= 11447 11448
spec 10542 10903 10543
spec 11449 11411 11450
subst 11433 11435 11326 11446 11451
refl 11429
law 11453
subst 11432 11428 11326 11452 11454
+ 17 10946
+ 10924 25
= 11456 11457
spec 10542 10902 10543
spec 11458 11412 11459
subst 11427 11429 11327 11455 11460
refl 11423
law 11462
subst 11426 11422 11327 11461 11463
+ 17 10939
+ 3333 25
= 11465 11466
spec 10542 64 10543
spec 11467 11413 11468
subst 11421 11423 11328 11464 11469
+ 3566 11405
+ 5 11471
+ 4238 11408
+ 17 11473
= 11474 25
= 11473 1
+ 3566 11404
+ 64 11477
+ 4238 11407
+ 3333 11479
= 11480 10939
= 11479 1
+ 3566 11082
+ 10902 11483
+ 4238 11084
+ 10924 11485
= 11486 10946
= 11485 1
+ 3566 10906
+ 10903 11489
+ 4238 10927
+ 4239 11491
= 11492 10953
spec 10977 10906 10978
refl 11490
law 11495
subst 11493 11489 11411 11494 11496
+ 4238 10953
+ 4239 10975
= 11498 11499
+ 4242 8
+ 4242 1
+ 5 11502
= 11501 11503
all 11504
spec 34 3566 1676
spec 11505 10903 11506
spec 11500 10906 11507
subst 11488 11490 11412 11497 11508
refl 11484
law 11510
subst 11487 11483 11412 11509 11511
+ 4238 10946
+ 10924 10975
= 11513 11514
spec 11505 10902 11506
spec 11515 11082 11516
subst 11482 11484 11413 11512 11517
refl 11478
law 11519
subst 11481 11477 11413 11518 11520
+ 4238 10939
+ 3333 10975
= 11522 11523
spec 11505 64 11506
spec 11524 11404 11525
subst 11476 11478 11414 11521 11526
refl 11472
law 11528
subst 11475 11471 11414 11527 11529
+ 11330 1
+ 17 10975
= 11531 11532
spec 10201 3566 10202
spec 11533 11405 11534
subst 11410 11472 11415 11530 11535
subst 11410 11415 11328 11470 11536
* 51 10963
* 11397 10963
+ 11538 11539
* 51 11330
* 11400 11330
+ 11541 11542
= 11543 1
+ 10963 11539
+ 11330 11542
= 11546 11531
= 11542 1
+ 10902 10906
+ 11283 11549
+ 10924 10927
+ 11285 11551
= 11552 1
+ 10903 11549
+ 64 11554
+ 4239 11551
+ 3333 11556
= 11557 10939
+ 4239 10946
+ 10924 10953
= 11559 11560
+ 11014 1
+ 5 11562
= 11017 11563
all 11564
spec 34 10903 1676
spec 11565 10902 11566
spec 11561 10906 11567
refl 11555
law 11569
subst 11558 11554 11404 11568 11570
spec 11288 11549 11289
subst 11553 11555 11405 11571 11572
* 1048 10963
+ 11293 11574
* 5 11330
* 4245 11330
+ 11576 11577
= 11578 1
+ 11283 11574
+ 11285 11577
= 11581 11286
= 11577 1
* 1048 5
* 1048 3566
+ 11584 11585
* 4245 17
* 4245 4238
+ 11587 11588
= 11589 1
+ 10902 11585
+ 10924 11588
= 11592 10946
= 11588 1
* 117 3566
* 1 11595
* 132 4238
* 5 11597
= 11598 59
= 11597 1
* 426 117
* 4227 132
= 11602 2989
refl 11601
law 11604
subst 11603 426 3566 11302 11605
= 1 11602
* 4227 1
* 132 331
= 11608 11609
spec 4277 17 4278
spec 11610 117 11611
subst 11607 11601 11595 11612 11605
subst 11600 11601 11137 11606 11613
subst 11600 11137 10905 11148 11614
refl 11596
law 11616
subst 11599 11595 10905 11615 11617
spec 5093 3566 5095
subst 11594 11596 10906 11618 11619
refl 11591
law 11621
subst 11593 11585 10906 11620 11622
+ 1 11588
= 11589 11624
= 11587 1
* 1 153
* 5 151
= 11628 59
refl 11627
law 11630
subst 11629 153 4250 4266 11631
spec 5093 5 5095
subst 11626 11627 10902 11632 11633
refl 11586
law 11635
subst 11625 11584 10902 11634 11636
subst 11590 11591 11549 11623 11637
* 4245 25
+ 11587 5091
= 11639 11640
* 4247 8
* 4247 5
* 4247 1
+ 11643 11644
= 11642 11645
all 11646
spec 74 1048 1676
spec 11647 5 11648
spec 11641 3566 11649
subst 11583 11586 11549 11638 11650
refl 11580
law 11652
subst 11582 11574 11549 11651 11653
+ 1 11577
= 11578 11655
refl 11575
law 11657
subst 11656 11293 11283 11298 11658
subst 11579 11580 11550 11654 11659
* 11400 1
+ 59 5091
= 11661 11662
spec 79 1048 10373
spec 11663 10963 11664
subst 11548 11575 11550 11660 11665
subst 11548 11550 11405 11573 11666
refl 11545
law 11668
subst 11547 11539 11405 11667 11669
+ 1 11542
= 11543 11671
= 11541 1
* 51 3566
+ 238 11674
* 51 4238
+ 2382 11676
= 11677 1
+ 5 11674
+ 17 11676
= 11680 25
spec 56 3566 1676
refl 11679
law 11683
subst 11681 11674 3566 11682 11684
+ 1 11676
= 11677 11686
spec 56 5 1676
refl 11675
law 11689
subst 11687 238 5 11688 11690
subst 11678 11679 10963 11685 11691
* 51 25
+ 2382 55
= 11693 11694
* 51 8
+ 238 55
= 11696 11697
all 11698
spec 74 51 1676
spec 11699 5 11700
spec 11695 3566 11701
subst 11673 11675 10963 11692 11702
refl 11540
law 11704
subst 11672 11538 10963 11703 11705
subst 11544 11545 11406 11670 11706
* 11401 1
+ 55 11661
= 11708 11709
spec 10462 11397 10463
spec 11710 10963 11711
subst 11403 11540 11406 11707 11712
subst 11403 11406 11328 11537 11713
* 11398 522
* 11401 10898
= 11716 11708
refl 11715
law 11718
subst 11717 522 10963 11306 11719
* 1 10898
= 10899 11721
= 743 1
+ 11397 51
+ 11400 51
= 11725 1
+ 51 1048
+ 1 11727
+ 5 309
+ 51 8
= 11729 11730
spec 34 1 1676
spec 33 51 11732
spec 11731 1048 11733
+ 1048 51
+ 1 11735
+ 4245 51
+ 5 11737
= 11738 8
+ 4245 1
+ 1 4245
= 11740 11741
spec 15 1048 1676
spec 11742 51 11743
refl 11736
law 11745
subst 11739 11735 11727 11744 11746
+ 11400 1
+ 5 11740
= 11748 11749
spec 22 1048 10243
spec 11750 51 11751
subst 11726 11736 11728 11747 11752
subst 11726 11728 11398 11734 11753
s 11397
= 1 11725
+ 11397 0
s 11757
+ 11400 0
s 11759
= 11760 198
add0 11397
law 11762
refl 11758
law 11764
subst 11761 11757 11397 11763 11765
addS 11397 0
law 11767
subst 11726 11758 11755 11766 11768
refl 11724
law 11770
subst 11756 11724 11755 11769 11771
= 743 198
= 645 1
* 5157 1
* 5213 5
= 11776 1
+ 55 331
+ 238 1928
= 11779 1
+ 1 331
+ 5 1928
= 11782 8
refl 11781
law 11784
subst 11783 331 1048 5098 11785
+ 1 1928
= 11779 11787
refl 11778
law 11789
subst 11788 55 1 10833 11790
subst 11780 11781 11397 11786 11791
* 5213 1
+ 55 1418
= 11793 11794
spec 10462 117 10463
spec 11795 1 11796
subst 11777 11778 11397 11792 11797
= 645 64
refl 381
law 11800
subst 11799 376 5157 11276 11801
subst 11774 11775 11397 11798 11802
refl 521
law 11804
subst 11773 381 11397 11803 11805
subst 11723 11755 11724 11772 11806
subst 11723 11724 11398 11754 11807
refl 523
law 11809
subst 11722 521 11398 11808 11810
subst 11396 11715 11399 11720 11811
subst 11396 11399 11328 11714 11812
refl 524
law 11814
subst 11395 523 11328 11813 11815
subst 10901 11329 10912 11394 11816
subst 10901 10912 528 11324 11817
gen 11818
gen 11819
gen 11820
gen 11821
mp 533 10897 11822
intro 11823
imp 500 9664
all 11825
imp 11826 89
all 11827
imp 11828 89
imp 209 11829
all 11830
spec 11830 1 1676
spec 97 1 1676
mp 97 11832 11833
intro 11834
imp 380 9664
all 11836
imp 11837 89
all 11838
imp 11839 89
imp 456 11840
imp 11830 11841
all 11842
= 7 0
imp 11844 89
all 11845
imp 11846 89
imp 11847 511
all 11848
imp 11849 89
all 11850
imp 11851 89
imp 102 11852
ind 11830
* 6 117
s 11855
* 11856 1
* 258 0
s 11858
= 11857 11859
imp 11860 89
all 11861
imp 11862 89
imp 11847 11863
all 11864
spec 11850 0 1676
spec 186 1 1676
imp 102 191
imp 256 11868
= 742 17
imp 11870 89
all 11871
imp 11872 89
imp 113 6043
imp 11873 11874
all 11875
spec 130 198 1676
spec 11876 0 11877
spec 11869 1 11878
mp 11847 11879 1676
mp 102 11880 1942
mp 185 11867 11881
intro 11882
dne 11883
intro 11884
gen 11885
mp 11865 11866 11886
intro 11887
intro 11888
mp 11853 11854 11889
spec 8858 5 8859
mp 107 11891 8861
mp 456 11892 1676
mp 209 1676 11893
= 7 638
imp 11895 89
all 11896
imp 11897 89
* 8339 17
s 11899
= 9674 11900
imp 11901 89
all 11902
imp 11903 89
imp 11898 11904
all 11905
imp 11906 89
all 11907
imp 11908 89
* 461 5
= 11910 9870
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
= 118 117
imp 11917 89
all 11918
imp 11919 89
* 591 5
= 11921 9881
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 9655 11928
imp 9809 11929
imp 8337 11930
imp 8334 11931
imp 7896 2463
imp 322 11933
all 11934
* 762 5
s 9906
= 11936 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 456 11944
imp 8464 11945
imp 11935 11946
imp 8383 11947
all 11948
= 309 596
imp 11950 89
all 11951
imp 11952 89
imp 441 2519
imp 322 11954
all 11955
* 795 5
* 7605 1
s 11958
= 11957 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 456 11966
imp 452 11967
imp 11956 11968
imp 11953 11969
all 11970
all 11971
spec 477 117 1676
spec 11972 17 11973
spec 11949 17 11974
spec 11932 5 11975
mp 437 11976 1676
mp 448 11977 1676
spec 97 17 1676
mp 11920 11978 11979
mp 817 11980 1676
= 7 640
imp 11982 89
all 11983
imp 11984 89
* 10011 17
s 11986
= 10043 11987
imp 11988 89
all 11989
imp 11990 89
imp 11985 11991
all 11992
imp 11993 89
all 11994
imp 11995 89
= 7 866
imp 11997 89
all 11998
imp 11999 89
* 8608 1
* 8639 17
s 12002
= 12001 12003
imp 12004 89
all 12005
imp 12006 89
imp 12000 12007
all 12008
imp 12009 89
all 12010
imp 12011 89
* 132 11987
+ 12013 17
* 10011 12014
s 12015
= 10043 12016
imp 12017 89
all 12018
imp 12019 89
imp 11985 12020
all 12021
* 17 9870
+ 12023 1
spec 12010 12024 1676
* 795 1
= 12026 5
imp 12027 89
all 12028
imp 12029 89
s 10120
* 9723 12031
* 117 12031
+ 12033 5
* 8339 12034
s 12035
= 1 12016
* 10011 1
s 12038
* 132 12039
+ 12040 1
* 10011 12041
s 12042
* 10013 12039
= 12043 12044
* 8639 1
s 12046
* 5 12047
+ 12048 1
* 8639 12049
s 12050
* 8639 5
s 12052
* 12053 12047
= 12051 12054
all 12055
spec 488 8339 1676
spec 12056 117 12057
spec 12045 5 12058
refl 12036
law 12060
subst 12037 12036 12032 12059 12061
= 1 132
imp 12063 89
* 10013 11987
= 10043 12065
imp 12066 89
all 12067
imp 12068 89
* 8639 272
s 12070
= 12026 12071
imp 12072 89
all 12073
imp 12074 89
* 12071 5
= 12026 12076
imp 12077 89
all 12078
imp 12079 89
imp 12075 12080
= 9963 17
imp 12082 89
all 12083
imp 12084 89
= 9963 69
imp 12086 89
all 12087
imp 12088 89
imp 12085 12089
all 12090
* 198 589
s 12092
spec 342 12093 1676
spec 12091 9723 12094
spec 12081 12031 12095
= 7 272
imp 12097 89
all 12098
imp 12099 89
= 12001 12071
imp 12101 89
all 12102
imp 12103 89
imp 10040 12104
spec 12105 1 1676
spec 214 132 9607
spec 345 1 1676
spec 344 132 12108
mp 11985 12109 1676
mp 2426 12107 12110
mp 12064 12111 1676
mp 12100 12106 12112
mp 10047 12096 12113
mp 12069 1676 12114
intro 12115
* 8639 117
s 12117
* 12071 12118
= 12001 12119
imp 12120 89
all 12121
imp 12122 89
subst 1835 1 132 1676 1851
* 866 767
s 12125
* 12126 1
= 12127 5
imp 12128 89
all 12129
imp 12130 89
* 12031 9723
= 1 12065
* 10013 1
* 1 10013
= 12134 12135
spec 66 9723 1676
spec 12136 12031 12137
refl 12032
law 12139
subst 12133 12032 12132 12138 12140
* 7575 1
= 12142 11987
imp 12143 89
all 12144
imp 12145 89
= 12127 12118
imp 12147 89
all 12148
imp 12149 89
* 12118 5
= 12127 12151
imp 12152 89
all 12153
imp 12154 89
imp 12150 12155
* 1286 800
s 12157
* 12158 1
= 12159 17
imp 12160 89
all 12161
imp 12162 89
= 12159 69
imp 12164 89
all 12165
imp 12166 89
imp 12163 12167
all 12168
spec 342 7546 1676
spec 12169 12031 12170
spec 12156 9723 12171
* 7546 17
= 12173 12031
spec 12144 17 1676
mp 12174 12175 1676
intro 12176
mp 12146 12172 12177
subst 12131 12132 12032 12141 12178
subst 12123 132 1 12124 12179
mp 12069 1676 12180
intro 12181
mp 12064 12116 12182
intro 12183
dne 12184
subst 12030 12032 12036 12062 12185
intro 12186
gen 12187
mp 12022 12025 12188
intro 12189
mp 12012 1676 12190
intro 12191
gen 12192
mp 11913 1676 12193
intro 12194
dne 12195
mp 11996 1676 12196
intro 12197
gen 12198
mp 11916 11981 12199
intro 12200
dne 12201
mp 11909 1676 12202
intro 12203
gen 12204
mp 11828 11894 12205
intro 12206
dne 12207
intro 12208
intro 12209
gen 12210
mp 11843 11890 12211
mp 11831 11835 12212
intro 12213
intro 12214
gen 12215
gen 12216
mp 520 11824 12217
intro 12218
s 153
* 17 12220
+ 12221 5
* 117 12222
s 12223
= 12224 1
* 17 17
* 5 12226
* 1 12227
+ 1369 3333
+ 12228 12229
+ 51 12230
s 426
* 12232 12220
= 1 12233
= 12233 1
+ 51 3333
+ 51 1369
* 12236 12237
+ 51 3566
+ 51 4250
* 12239 12240
= 12241 1
+ 12228 3333
+ 12237 12243
* 5 10905
+ 12245 3566
+ 12240 12246
= 12247 1
+ 1369 12243
+ 51 12249
+ 4250 12246
+ 51 12251
= 12252 309
+ 12245 1
+ 4250 12254
+ 4250 1
+ 12245 12256
= 12255 12257
+ 4229 8
+ 4229 1
+ 5 12260
= 12259 12261
all 12262
spec 34 1369 1676
spec 12263 12228 12264
spec 12258 3333 12265
refl 12250
law 12267
subst 12253 12249 12230 12266 12268
+ 12240 1
+ 51 12256
= 12270 12271
+ 10458 1
= 12273 11730
all 12274
spec 23 51 1676
spec 12275 1369 12276
spec 12272 12243 12277
subst 12248 12250 12231 12269 12278
* 51 12237
* 3333 12237
+ 12280 12281
* 51 12240
* 3566 12240
+ 12283 12284
= 12285 1
+ 12237 12281
+ 12240 12284
= 12288 12270
= 12284 1
+ 3333 12228
+ 3566 1
+ 1 3566
= 12292 12293
spec 15 3333 1676
spec 12294 12228 12295
* 3333 1369
+ 11206 12297
* 3566 51
* 3566 4250
+ 12299 12300
= 12301 1
+ 3333 12297
+ 3566 12300
= 12304 12292
= 12300 1
* 1 12226
* 5 12307
* 5 10904
* 17 12309
= 12310 1
* 64 12226
spec 11215 12226 11216
* 59 12226
* 69 10904
* 1 10904
= 12315 12316
= 70 1369
spec 66 5 1676
spec 12318 1 12319
refl 12314
law 12321
subst 12317 59 64 12320 12322
= 1 12315
spec 4258 1 4259
spec 84 12226 12325
subst 12324 12314 12308 12326 12322
subst 12311 12314 12312 12323 12327
subst 12311 12312 12228 12313 12328
* 17 1369
* 5 12330
* 117 4250
* 17 12332
= 12333 70
= 12332 1
* 1369 17
* 4250 1
* 5 331
= 12337 12338
spec 85 17 5094
spec 12339 17 12340
* 70 17
* 153 117
= 12343 1048
= 331 1048
spec 66 17 1676
spec 12345 1 12346
refl 12342
law 12348
subst 12344 70 1369 12347 12349
= 1 12343
spec 11145 1 11146
spec 4257 17 12352
subst 12351 12342 12330 12353 12349
subst 12335 12342 12336 12350 12354
subst 12335 12336 12307 12341 12355
refl 12331
law 12357
subst 12334 12330 12307 12356 12358
* 17 331
= 11233 12360
spec 4258 17 4259
spec 12361 1369 12362
subst 12306 12331 12308 12359 12363
subst 12306 12308 12228 12329 12364
refl 12303
law 12366
subst 12305 12297 12228 12365 12367
+ 1 12300
= 12301 12369
spec 53 3333 1676
refl 12298
law 12372
subst 12370 11206 3333 12371 12373
subst 12302 12303 12291 12368 12374
* 3566 309
+ 12299 11233
= 12376 12377
* 4238 8
+ 4241 11142
= 12379 12380
all 12381
spec 74 3333 1676
spec 12382 51 12383
spec 12378 1369 12384
subst 12290 12298 12291 12375 12385
subst 12290 12291 12243 12296 12386
refl 12287
law 12388
subst 12289 12281 12243 12387 12389
+ 1 12284
= 12285 12391
= 12283 1
* 51 51
* 51 1369
+ 12394 12395
* 51 4250
+ 12394 12397
= 12398 1
+ 51 12395
+ 51 12397
= 12401 309
spec 56 1369 1676
refl 12400
law 12404
subst 12402 12395 1369 12403 12405
+ 1 12397
= 12398 12407
spec 56 51 1676
refl 12396
law 12410
subst 12408 12394 51 12409 12411
subst 12399 12400 12237 12406 12412
* 51 309
+ 12394 55
= 12414 12415
spec 11699 51 11700
spec 12416 1369 12417
subst 12393 12396 12237 12413 12418
refl 12282
law 12420
subst 12392 12280 12237 12419 12421
subst 12286 12287 12244 12390 12422
* 12239 1
+ 55 11233
= 12424 12425
spec 10462 3333 10463
spec 12426 12237 12427
subst 12242 12282 12244 12423 12428
subst 12242 12244 12231 12279 12429
* 12236 479
* 12239 12220
= 12432 12424
= 12220 1
+ 1369 51
+ 1 4250
= 12256 12436
spec 15 1369 1676
spec 12437 51 12438
s 1369
+ 4250 51
= 1 12441
= 12441 1
+ 1369 0
s 12444
+ 4250 0
s 12446
= 12447 198
add0 1369
law 12449
refl 12445
law 12451
subst 12448 12444 1369 12450 12452
addS 1369 0
law 12454
subst 12443 12445 12440 12453 12455
refl 12435
law 12457
subst 12442 12435 12440 12456 12458
= 12220 198
refl 479
law 12461
subst 12460 70 1369 12347 12462
subst 12434 12440 12435 12459 12463
subst 12434 12435 12237 12439 12464
refl 12431
law 12466
subst 12433 479 12237 12465 12467
* 1 12220
= 12233 12469
= 12232 1
+ 3333 51
spec 12294 51 12295
s 3333
+ 3566 51
= 1 12475
= 12475 1
+ 3333 0
s 12478
+ 3566 0
s 12480
= 12481 198
add0 3333
law 12483
refl 12479
law 12485
subst 12482 12478 3333 12484 12486
addS 3333 0
law 12488
subst 12477 12479 12474 12487 12489
refl 12472
law 12491
subst 12476 12472 12474 12490 12492
= 12232 198
spec 12345 5 12346
refl 484
law 12496
subst 12494 69 3333 12495 12497
subst 12471 12474 12472 12493 12498
subst 12471 12472 12236 12473 12499
refl 485
law 12501
subst 12470 484 12236 12500 12502
subst 12235 12431 12238 12468 12503
subst 12235 12238 12231 12430 12504
subst 12234 485 12231 12505 12502
+ 12230 51
+ 4250 3566
+ 12245 12508
+ 12509 51
= 12510 1
+ 51 12229
+ 12228 12512
+ 12245 309
+ 51 12254
= 12514 12515
* 17 10926
+ 12517 8
+ 12517 1
+ 5 12519
= 12518 12520
all 12521
spec 34 12228 1676
spec 12522 51 12523
spec 12516 12229 12524
+ 12229 51
+ 12228 12526
+ 12508 51
+ 12245 12528
= 12529 12254
= 12528 1
+ 1369 12236
+ 4250 309
= 12533 12271
spec 12263 51 12264
spec 12534 3333 12535
+ 1369 12472
+ 4250 12475
= 12538 12256
refl 12537
law 12540
subst 12539 12472 12236 12473 12541
+ 12508 1
+ 4250 12292
= 12543 12544
+ 4229 5
+ 12546 1
= 12547 12259
all 12548
spec 23 1369 1676
spec 12549 3333 12550
spec 12545 51 12551
subst 12531 12537 12532 12542 12552
subst 12531 12532 12512 12536 12553
refl 12527
law 12555
subst 12530 12526 12512 12554 12556
+ 12509 1
+ 12245 12543
= 12558 12559
+ 12517 5
+ 12561 1
= 12562 12518
all 12563
spec 23 12228 1676
spec 12564 12229 12565
spec 12560 51 12566
subst 12511 12527 12513 12557 12567
subst 12511 12513 12231 12525 12568
s 12230
= 1 12510
+ 12230 0
s 12572
+ 12509 0
s 12574
= 12575 198
add0 12230
law 12577
refl 12573
law 12579
subst 12576 12572 12230 12578 12580
addS 12230 0
law 12582
subst 12511 12573 12570 12581 12583
refl 12507
law 12585
subst 12571 12507 12570 12584 12586
= 12224 198
= 12223 1
* 1 3333
+ 12590 5
+ 1 12591
* 17 12592
* 5 3566
+ 12594 17
+ 5 12595
* 117 12596
= 12597 1
* 17 12591
+ 70 12599
* 117 12595
+ 153 12601
= 12602 1
+ 1369 12599
+ 4250 12601
= 12605 12256
= 12601 1
* 17 12590
+ 12608 69
* 117 12594
+ 12610 426
= 12611 1
+ 12228 69
+ 12245 426
= 12614 12254
refl 12613
law 12616
subst 12615 69 3333 12495 12617
+ 1 426
= 12611 12619
= 12610 1
* 17 3333
* 1 12622
* 5 11595
= 12624 59
= 11595 1
* 3333 17
spec 12361 17 12362
* 69 17
= 11601 1048
refl 12629
law 12631
subst 12630 69 3333 12495 12632
= 1 11601
* 117 70
= 1225 12635
spec 11145 5 11146
spec 12636 17 12637
subst 12634 12629 12622 12638 12632
subst 12626 12629 12627 12633 12639
subst 12626 12627 12227 12628 12640
refl 12623
law 12642
subst 12625 12622 12227 12641 12643
* 1369 3333
spec 12339 3333 12340
* 70 3333
* 153 3566
= 12648 10903
refl 12647
law 12650
subst 12649 70 1369 12347 12651
= 1 12648
spec 4257 3333 12352
subst 12653 12647 12608 12654 12651
subst 12621 12647 12645 12652 12655
subst 12621 12645 12623 12646 12656
subst 12621 12623 12228 12644 12657
refl 12609
law 12659
subst 12620 12608 12228 12658 12660
subst 12612 12613 12243 12618 12661
+ 12594 1
* 117 12663
+ 12610 331
= 12664 12665
spec 11115 12590 11116
spec 12666 5 12667
subst 12607 12609 12243 12662 12668
refl 12604
law 12670
subst 12606 12599 12243 12669 12671
+ 1 12601
= 12602 12673
refl 12600
law 12675
subst 12674 70 1369 12347 12676
subst 12603 12604 12249 12672 12677
spec 11115 1 11116
spec 10310 12591 12679
subst 12598 12600 12249 12678 12680
subst 12598 12249 12230 12266 12681
= 12223 331
= 12222 1
+ 12591 1
+ 12595 5
= 12686 1
+ 12590 13
+ 12594 8
+ 5 12663
= 12689 12690
* 17 4238
+ 12692 8
+ 12692 1
+ 5 12694
= 12693 12695
all 12696
spec 34 12590 1676
spec 12697 1 12698
spec 12691 5 12699
+ 12590 8
+ 12594 18
= 12702 12663
refl 12701
law 12704
subst 12703 8 13 10500 12705
+ 12595 1
+ 12594 25
= 12707 12708
+ 12692 5
+ 12710 1
= 12711 12693
all 12712
spec 23 12590 1676
spec 12713 5 12714
spec 12709 1 12715
subst 12687 12701 12688 12706 12716
subst 12687 12688 12592 12700 12717
= 12222 13
= 12221 1
* 5 12237
* 17 12240
= 12722 1
+ 5 12590
spec 9633 12590 9634
* 5 1369
+ 10294 12726
* 17 4250
+ 10297 12728
= 12729 1
+ 5 12726
+ 17 12728
= 12732 25
= 12728 1
* 64 17
spec 11215 17 11216
* 59 17
* 69 117
= 12738 1048
refl 12737
law 12740
subst 12739 59 64 12320 12741
= 1 12738
spec 84 17 12325
subst 12743 12737 12726 12744 12741
subst 12734 12737 12735 12742 12745
subst 12734 12735 12590 12736 12746
refl 12731
law 12748
subst 12733 12726 12590 12747 12749
+ 1 12728
= 12729 12751
refl 12727
law 12753
subst 12752 10294 5 4878 12754
subst 12730 12731 12724 12750 12755
spec 10326 1369 10327
subst 12723 12727 12724 12756 12757
subst 12723 12724 12591 12725 12758
= 12221 70
refl 480
law 12761
subst 12760 479 12237 12465 12762
subst 12720 12721 12591 12759 12763
refl 481
law 12765
subst 12719 480 12591 12764 12766
subst 12684 12685 12592 12718 12767
refl 482
law 12769
subst 12683 481 12592 12768 12770
subst 12589 12593 12230 12682 12771
refl 483
law 12773
subst 12588 482 12230 12772 12774
subst 12225 12570 12507 12587 12775
subst 12225 12507 12231 12569 12776
subst 12225 12231 485 12506 12777
gen 12778
gen 12779
gen 12780
mp 489 12219 12781
intro 12782
* 6922 5
* 7546 1
s 12785
= 12784 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
= 58 272
imp 12794 89
all 12795
spec 8336 198 1676
spec 313 1 1676
mp 313 12797 12798
= 118 132
imp 12800 89
all 12801
imp 12802 89
imp 712 191
imp 8187 12804
spec 11876 17 11877
spec 12805 117 12806
+ 198 5
= 12808 17
spec 498 5 1676
+ 6 17
= 12811 1
+ 51 13
+ 173 5
= 1 12814
= 12814 1
+ 5155 5
= 12817 1
+ 51 18
= 12819 309
refl 11730
law 12821
subst 12820 8 13 10500 12822
+ 5155 1
+ 51 25
= 12824 12825
spec 12275 5 12276
spec 12826 1 12827
subst 12818 11730 12813 12823 12828
= 12814 13
= 173 1
+ 5 51
spec 9633 51 9634
= 1 5183
= 5183 1
+ 5 0
s 12836
= 5191 198
add0 5
law 12839
refl 12837
law 12841
subst 12838 12836 5 12840 12842
addS 5 0
law 12844
subst 12835 12837 6 12843 12845
refl 12832
law 12847
subst 12834 12832 6 12846 12848
subst 12831 12832 10458 12833 12849
refl 7
law 12851
subst 12830 6 10458 12850 12852
subst 12816 12273 12813 12829 12853
subst 12815 7 12813 12854 12852
+ 309 5
spec 12275 1 12276
spec 12274 5 12857
= 12811 42
= 6 1
+ 1 51
spec 15 1 1676
spec 14 51 12862
= 1 12832
= 12832 1
+ 1 0
s 12866
= 12837 198
add0 1
law 12869
refl 12867
law 12871
subst 12868 12866 1 12870 12872
addS 1 0
law 12874
subst 12865 12867 198 12873 12875
refl 12861
law 12877
subst 12864 12861 198 12876 12878
subst 12860 12861 309 12863 12879
refl 12808
law 12881
subst 12859 198 309 12880 12882
subst 12812 12856 12813 12858 12883
subst 12812 12813 7 12855 12884
subst 12812 7 17 1676 12885
mp 12809 12810 12886
intro 12887
mp 500 12807 12888
mp 12803 12889 1676
mp 9655 12799 12890
* 8486 5
s 12142
= 12892 12893
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
* 6922 1
* 6921 6921
* 6921 12902
s 12903
= 12901 12904
imp 12905 89
all 12906
= 309 6921
imp 12908 89
all 12909
imp 12910 89
spec 424 457 1676
= 309 645
imp 12913 89
all 12914
imp 12915 89
imp 322 12916
imp 9817 12917
spec 329 173 1676
spec 12918 272 12919
mp 9813 12920 9848
mp 8383 12921 1676
mp 12911 12912 12922
* 640 767
s 12924
* 12925 5
s 12127
= 12926 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
* 638 17
* 638 8485
* 12935 12936
+ 12937 5
* 8486 12938
= 12939 12893
imp 12940 89
all 12941
imp 12942 89
* 376 6921
* 4463 12944
+ 12945 1
spec 12932 12946 1676
* 6922 12946
* 7546 12945
s 12949
= 12948 12950
spec 12941 12945 1676
= 12939 1
* 6922 12945
+ 12954 12901
* 8486 12937
+ 12956 12892
= 12957 1
+ 12954 12904
* 8485 8485
* 8485 12960
s 12961
+ 12956 12962
= 12963 1
* 590 12945
s 12965
+ 12954 12966
* 7484 12937
s 12968
+ 12956 12969
= 12970 1
+ 6922 590
* 12972 12945
s 12973
+ 8486 7484
* 12975 12937
s 12976
* 1 12937
s 12978
= 12977 12979
= 1 7575
= 7575 1
+ 376 173
* 12983 589
s 12984
+ 638 376
* 12986 596
s 12987
= 12988 1
+ 6921 590
s 12990
= 1 12975
+ 8486 1
+ 8485 1
s 12994
= 12993 12995
spec 11 6921 1676
spec 12996 590 12997
refl 12972
law 12999
subst 12992 12972 12991 12998 13000
= 12988 198
* 12986 1
+ 648 381
= 13003 13004
+ 640 5
* 13006 1
+ 9087 59
= 13007 13008
all 13009
spec 80 376 1676
spec 13010 173 13011
spec 13005 589 13012
refl 12985
law 13014
subst 13002 12984 12990 13013 13015
subst 12989 12991 12972 13001 13016
s 4987
= 7575 13018
+ 376 17
s 13020
= 1 12986
addS 376 17
law 13023
refl 12983
law 13025
subst 13022 12983 13021 13024 13026
= 640 198
+ 638 117
= 1 13029
refl 13020
law 13031
subst 13030 13020 132 1676 13032
refl 638
law 13034
subst 13028 132 13020 13033 13035
subst 10469 13021 12983 13027 13036
refl 7546
law 13038
subst 13019 638 12983 13037 13039
subst 12982 12985 12972 13017 13040
subst 12981 7546 12972 13041 13039
refl 12974
law 13043
subst 12980 12972 7546 13042 13044
+ 12954 12965
s 13046
+ 12956 12968
s 13048
= 13049 198
= 1 12976
* 12975 1
* 8486 1
* 7484 1
+ 13053 13054
= 13052 13055
+ 12925 5
* 13057 1
* 12925 1
+ 13059 59
= 13058 13060
all 13061
spec 80 6922 1676
spec 13062 590 13063
spec 13056 12945 13064
refl 12973
law 13066
subst 13051 12973 13046 13065 13067
refl 13047
law 13069
subst 13050 13046 12973 13068 13070
addS 12954 12965
law 13072
subst 12971 13047 12974 13071 13073
subst 12971 12974 12950 13045 13074
+ 12956 198
= 12963 13076
= 1 12968
= 12968 1
* 173 4463
* 589 12944
* 13080 13081
* 596 12936
* 1 13083
= 13084 12961
* 376 12935
= 1 13086
= 13086 1
* 173 5
* 376 13089
* 376 17
* 638 13091
= 13092 648
refl 13090
law 13094
subst 13093 13089 589 1676 13095
+ 12594 4250
+ 3333 13097
+ 5 13098
= 1 13092
= 13092 1
+ 5 3333
* 5157 13102
* 5213 10907
= 13104 1
+ 13102 13097
+ 10907 1
+ 17 12292
= 13107 13108
spec 10201 3333 10202
spec 13109 13097 13110
* 51 13102
* 117 13102
+ 13112 13113
* 51 10907
* 132 10907
+ 13115 13116
= 13117 1
+ 13102 13113
+ 10907 13116
= 13120 13107
= 13116 1
+ 4250 12594
+ 1 4229
= 12260 13124
spec 15 4250 1676
spec 13125 12594 13126
* 117 3333
+ 153 13128
* 132 3566
+ 151 13130
= 13131 1
+ 4250 13128
+ 4229 13130
= 13134 12260
= 13130 1
* 5 426
* 17 4227
= 13138 70
refl 13137
law 13140
subst 13139 426 3566 11302 13141
* 4250 17
spec 4254 17 4260
* 153 17
* 151 117
= 13146 1048
refl 13145
law 13148
subst 13147 153 4250 4266 13149
= 1 13146
spec 4272 17 4279
subst 13151 13145 13128 13152 13149
subst 13136 13145 13143 13150 13153
subst 13136 13143 13137 13144 13154
subst 13136 13137 12594 13142 13155
refl 13133
law 13157
subst 13135 13128 12594 13156 13158
+ 1 13130
= 13131 13160
refl 13129
law 13162
subst 13161 153 4250 4266 13163
subst 13132 13133 13123 13159 13164
* 132 25
+ 151 1418
= 13166 13167
* 272 8
+ 4273 1273
= 13169 13170
all 13171
spec 74 117 1676
spec 13172 5 13173
spec 13168 3333 13174
subst 13122 13129 13123 13165 13175
subst 13122 13123 13097 13127 13176
refl 13119
law 13178
subst 13121 13113 13097 13177 13179
+ 1 13116
= 13117 13181
= 13115 1
* 51 3333
+ 238 13184
+ 2382 11674
= 13186 1
+ 5 13184
+ 17 11674
= 13189 25
spec 56 3333 1676
refl 13188
law 13192
subst 13190 13184 3333 13191 13193
+ 1 11674
= 13186 13195
refl 13185
law 13197
subst 13196 238 5 11688 13198
subst 13187 13188 13102 13194 13199
spec 11695 3333 11701
subst 13183 13185 13102 13200 13201
refl 13114
law 13203
subst 13182 13112 13102 13202 13204
subst 13118 13119 13106 13180 13205
spec 11795 13102 11796
subst 13105 13114 13106 13206 13207
subst 13105 13106 13099 13111 13208
* 5157 13089
* 5213 13091
= 13211 11793
= 13091 1
* 5155 5
* 5157 17
= 13215 1
+ 238 69
+ 2382 426
= 13218 1
+ 5 69
+ 17 426
= 13221 25
refl 13220
law 13223
subst 13222 69 3333 12495 13224
= 13218 12619
refl 13217
law 13227
subst 13226 238 5 11688 13228
subst 13219 13220 13102 13225 13229
= 11775 11778
spec 10462 17 10463
spec 13231 5 13232
subst 13216 13217 13102 13230 13233
= 13091 1369
refl 13089
law 13236
subst 13235 173 5155 5203 13237
subst 13213 13214 13102 13234 13238
refl 13210
law 13240
subst 13212 13089 13102 13239 13241
* 1 13091
= 13092 13243
subst 13244 376 5157 11276 13095
subst 13101 13210 13103 13242 13245
subst 13101 13103 13099 13209 13246
subst 13100 13090 13099 13247 13095
+ 5 4250
* 5155 13249
+ 17 4229
* 5157 13251
= 13252 1
+ 3333 12594
+ 13249 13254
+ 3566 12692
+ 13251 13256
= 13257 1
+ 4250 13254
+ 5 13259
+ 4229 13256
+ 17 13261
= 13262 25
= 13261 1
+ 3333 13123
+ 4229 12692
+ 3566 13266
= 13267 12292
refl 13265
law 13269
subst 13268 13123 13097 13127 13270
+ 4229 12292
+ 3566 12260
= 13272 13273
+ 874 8
+ 874 1
+ 5 13276
= 13275 13277
all 13278
spec 34 4250 1676
spec 13279 3333 13280
spec 13274 12594 13281
subst 13264 13265 13098 13271 13282
refl 13260
law 13284
subst 13263 13259 13098 13283 13285
+ 13251 1
+ 17 12260
= 13287 13288
spec 10201 4250 10202
spec 13289 13254 13290
subst 13258 13260 13099 13286 13291
* 51 13249
* 17 13249
+ 13293 13294
* 51 13251
* 117 13251
+ 13296 13297
= 13298 1
+ 13249 13294
+ 13251 13297
= 13301 13287
= 13297 1
+ 69 12728
* 117 4229
+ 426 13305
= 13306 1
+ 3333 12728
+ 3566 13305
= 13309 12292
= 13305 1
* 3333 117
spec 12361 117 12362
* 426 132
= 13314 2989
refl 12738
law 13316
subst 13315 69 3333 12495 13317
= 1 13314
spec 12636 117 12637
subst 13319 12738 12728 13320 13317
subst 13311 12738 13312 13318 13321
subst 13311 13312 12594 13313 13322
refl 13308
law 13324
subst 13310 12728 12594 13323 13325
+ 1 13305
= 13306 13327
refl 13304
law 13329
subst 13328 69 3333 12495 13330
subst 13307 13308 13254 13326 13331
* 117 25
+ 426 331
= 13333 13334
spec 11115 5 11116
spec 13335 4250 13336
subst 13303 13304 13254 13332 13337
refl 13300
law 13339
subst 13302 13294 13254 13338 13340
+ 1 13297
= 13298 13342
= 13296 1
+ 238 12397
* 51 4229
+ 2382 13346
= 13347 1
+ 5 12397
+ 17 13346
= 13350 25
spec 56 4250 1676
refl 13349
law 13353
subst 13351 12397 4250 13352 13354
+ 1 13346
= 13347 13356
refl 13345
law 13358
subst 13357 238 5 11688 13359
subst 13348 13349 13249 13355 13360
spec 11695 4250 11701
subst 13344 13345 13249 13361 13362
refl 13295
law 13364
subst 13343 13293 13249 13363 13365
subst 13299 13300 13255 13341 13366
spec 13231 13249 13232
subst 13253 13295 13255 13367 13368
subst 13253 13255 13099 13292 13369
* 5155 4463
* 5157 12935
= 13372 11775
= 12935 1
* 5157 5
* 5213 17
= 13376 1
+ 238 153
+ 2382 151
= 13379 1
+ 5 153
+ 17 151
= 13382 25
refl 13381
law 13384
subst 13383 153 4250 4266 13385
+ 1 151
= 13379 13387
refl 13378
law 13389
subst 13388 238 5 11688 13390
subst 13380 13381 13249 13386 13391
spec 11795 5 11796
subst 13377 13378 13249 13392 13393
= 12935 1369
refl 4463
law 13396
subst 13395 376 5157 11276 13397
subst 13374 13375 13249 13394 13398
refl 13371
law 13400
subst 13373 4463 13249 13399 13401
* 1 12935
= 13086 13403
refl 13080
law 13405
subst 13404 173 5155 5203 13406
subst 13088 13371 13250 13402 13407
subst 13088 13250 13099 13370 13408
subst 13088 13099 13090 13248 13409
subst 13088 13090 6921 13096 13410
subst 13087 13080 6921 13411 13406
* 8485 1
= 13413 12961
= 1 13083
= 13083 1
* 589 376
* 13417 6921
* 596 638
* 13419 8485
* 1 8485
= 13420 13421
= 1767 4987
spec 66 589 1676
spec 13423 376 13424
refl 13418
law 13426
subst 13422 13417 6921 13425 13427
= 1 13420
* 13419 1
* 596 648
= 13430 13431
* 767 5
* 13433 1
* 767 59
= 13434 13435
all 13436
spec 86 589 1676
spec 13437 376 13438
spec 13432 6921 13439
subst 13429 13418 13081 13440 13427
subst 13416 13418 12902 13428 13441
refl 13081
law 13443
subst 13415 13081 12902 13442 13444
refl 12903
law 13446
subst 13414 12902 13081 13445 13447
subst 13085 6921 13080 13412 13448
* 12935 1
* 7484 13450
* 13086 1767
= 13451 13452
* 7530 59
* 645 2192
= 13454 13455
all 13456
* 5847 59
* 1021 70
= 13458 13459
all 13460
all 13461
spec 432 173 1676
spec 13462 589 13463
spec 13457 4463 13464
spec 13453 12944 13465
subst 13079 13082 12903 13449 13466
refl 12965
law 13468
subst 13078 12965 12903 13467 13469
refl 12959
law 13471
subst 13077 12903 12965 13470 13472
subst 12964 12967 12950 13075 13473
+ 12956 1
= 12957 13475
refl 12955
law 13477
subst 13476 12901 12904 1676 13478
subst 12958 12959 12950 13474 13479
+ 12937 1
* 8486 13481
+ 12956 13053
= 13482 13483
* 12925 8
+ 12926 13059
= 13485 13486
all 13487
spec 74 6922 1676
spec 13488 12945 13489
spec 13484 1 13490
subst 12953 12955 12950 13480 13491
mp 12951 12952 13492
intro 13493
mp 12943 12947 13494
intro 13495
mp 12934 1676 13496
intro 13497
gen 13498
mp 12907 12923 13499
intro 13500
dne 13501
mp 12900 1676 13502
intro 13503
gen 13504
mp 12796 12891 13505
intro 13506
dne 13507
mp 12793 1676 13508
intro 13509
gen 13510
mp 455 1676 13511
intro 13512
dne 13513
intro 13514
intro 13515
intro 13516
intro 13517
gen 13518
gen 13519
gen 13520
gen 13521
mp 478 12783 13522
intro 13523
* 4227 69
= 13525 1
* 117 83
* 117 69
* 132 13528
= 13529 1
* 117 11214
* 151 153
= 1 13532
spec 4272 70 4279
refl 428
law 13535
subst 13533 428 13531 13534 13536
= 13529 1418
= 13528 1
* 17 153
= 1 13540
= 13540 1
= 13540 70
refl 11214
law 13544
subst 13543 70 1369 12347 13545
subst 13542 12726 12590 12747 13546
subst 13541 11214 12590 13547 13545
* 17 64
= 13128 1
* 1 69
= 13137 59
refl 13551
law 13553
subst 13552 69 3333 12495 13554
* 1369 5
spec 12339 5 12340
* 70 5
= 13145 1369
refl 13558
law 13560
subst 13559 70 1369 12347 13561
= 1 13145
spec 4257 5 12352
subst 13563 13558 13549 13564 13561
subst 13550 13558 13556 13562 13565
subst 13550 13556 13551 13557 13566
subst 13550 13551 12590 13555 13567
= 13528 331
refl 83
law 13570
subst 13569 59 64 12320 13571
subst 13539 13549 12590 13568 13572
subst 13539 12590 11214 13548 13573
refl 13527
law 13575
subst 13538 83 11214 13574 13576
subst 13530 13531 428 13537 13577
spec 11610 59 11611
subst 13526 13527 428 13578 13579
gen 13580
gen 13581
gen 13582
gen 13583
mp 433 13524 13584
intro 13585
spec 415 1 1676
mp 322 13587 1676
* 173 1
* 17 12226
s 13590
= 13589 13591
imp 13592 89
all 13593
imp 13594 89
s 59
* 6 13596
= 13597 419
spec 13593 13596 1676
s 64
* 198 13600
* 1 1
* 1 13602
s 13603
= 13601 13604
subst 1836 5 198 1676 1838
* 6 5
s 13607
* 7163 13608
= 13609 1
+ 13602 13603
+ 13602 13611
+ 13602 13612
+ 1 13613
+ 1 13614
+ 1 13615
+ 51 13616
+ 51 13617
* 198 198
* 198 13619
s 13620
* 6 6
* 6 13622
s 13623
= 1 13624
= 13624 1
+ 13617 51
+ 417 418
+ 417 13628
+ 417 13629
+ 5 13630
+ 5 13631
+ 5 13632
+ 51 13633
+ 13634 51
= 13635 1
+ 13616 51
+ 51 13637
+ 13633 51
+ 51 13639
= 13640 309
= 13639 1
+ 51 13615
+ 1 13643
spec 11731 13615 11733
+ 13615 51
+ 1 13646
+ 13632 51
+ 5 13648
= 13649 8
= 13648 1
+ 51 13614
+ 1 13652
spec 11731 13614 11733
+ 13614 51
+ 1 13655
+ 13631 51
+ 5 13657
= 13658 8
= 13657 1
+ 51 13613
+ 1 13661
spec 11731 13613 11733
+ 13613 51
+ 1 13664
+ 13630 51
+ 5 13666
= 13667 8
= 13666 1
+ 51 13612
+ 13602 13670
+ 417 309
+ 417 1
+ 51 13673
= 13672 13674
+ 12226 8
+ 12226 1
+ 5 13677
= 13676 13678
all 13679
spec 34 13602 1676
spec 13680 51 13681
spec 13675 13612 13682
+ 13612 51
+ 13602 13684
+ 13629 51
+ 417 13686
= 13687 13673
= 13686 1
+ 51 13611
+ 13602 13690
spec 13675 13611 13682
+ 13611 51
+ 13602 13693
+ 13628 51
+ 417 13695
= 13696 13673
= 13695 1
+ 51 13603
+ 13602 13699
spec 13675 13603 13682
+ 13603 51
+ 13602 13702
+ 418 51
+ 417 13704
= 13705 13673
+ 418 1
+ 1 418
= 13707 13708
spec 15 13603 1676
spec 13709 51 13710
refl 13703
law 13712
subst 13706 13702 13699 13711 13713
+ 13628 1
+ 417 13707
= 13715 13716
+ 12226 5
+ 13718 1
= 13719 13676
all 13720
spec 23 13602 1676
spec 13721 13603 13722
spec 13717 51 13723
subst 13698 13703 13700 13714 13724
subst 13698 13700 13690 13701 13725
refl 13694
law 13727
subst 13697 13693 13690 13726 13728
+ 13629 1
+ 417 13715
= 13730 13731
spec 13721 13611 13722
spec 13732 51 13733
subst 13689 13694 13691 13729 13734
subst 13689 13691 13670 13692 13735
refl 13685
law 13737
subst 13688 13684 13670 13736 13738
+ 13630 1
+ 417 13730
= 13740 13741
spec 13721 13612 13722
spec 13742 51 13743
subst 13669 13685 13671 13739 13744
subst 13669 13671 13661 13683 13745
refl 13665
law 13747
subst 13668 13664 13661 13746 13748
+ 13631 1
+ 5 13740
= 13750 13751
spec 22 13613 10243
spec 13752 51 13753
subst 13660 13665 13662 13749 13754
subst 13660 13662 13652 13663 13755
refl 13656
law 13757
subst 13659 13655 13652 13756 13758
+ 13632 1
+ 5 13750
= 13760 13761
spec 22 13614 10243
spec 13762 51 13763
subst 13651 13656 13653 13759 13764
subst 13651 13653 13643 13654 13765
refl 13647
law 13767
subst 13650 13646 13643 13766 13768
+ 13633 1
+ 5 13760
= 13770 13771
spec 22 13615 10243
spec 13772 51 13773
subst 13642 13647 13644 13769 13774
subst 13642 13644 13617 13645 13775
refl 13638
law 13777
subst 13641 13637 13617 13776 13778
+ 13634 1
+ 51 13770
= 13780 13781
spec 12275 13616 12276
spec 13782 51 13783
subst 13636 13638 13618 13779 13784
s 13617
= 1 13635
+ 13617 0
s 13788
+ 13634 0
s 13790
= 13791 198
add0 13617
law 13793
refl 13789
law 13795
subst 13792 13788 13617 13794 13796
addS 13617 0
law 13798
subst 13636 13789 13786 13797 13799
refl 13627
law 13801
subst 13787 13627 13786 13800 13802
= 13624 198
= 13623 1
+ 1 13602
+ 1 13806
+ 51 13807
* 309 13808
+ 5 417
+ 5 13810
+ 51 13811
* 10458 13812
= 13813 1
+ 1 13612
+ 13808 13815
+ 5 13629
+ 13812 13817
= 13818 1
+ 13807 13815
+ 51 13820
+ 13811 13817
+ 51 13822
= 13823 309
= 13822 1
+ 13806 13815
+ 1 13826
+ 13810 13817
+ 5 13828
= 13829 8
= 13828 1
+ 13602 13815
+ 1 13832
+ 417 13817
+ 5 13834
= 13835 8
+ 417 8
+ 5 13673
= 13837 13838
spec 13680 1 13681
spec 13839 13612 13840
refl 13833
law 13842
subst 13836 13832 13614 13841 13843
+ 13810 1
= 13845 13838
spec 22 13602 10243
spec 13846 13815 13847
subst 13831 13833 13615 13844 13848
refl 13827
law 13850
subst 13830 13826 13615 13849 13851
+ 13811 1
+ 5 13845
= 13853 13854
spec 22 13806 10243
spec 13855 13815 13856
subst 13825 13827 13616 13852 13857
refl 13821
law 13859
subst 13824 13820 13616 13858 13860
+ 13812 1
+ 51 13853
= 13862 13863
spec 12275 13807 12276
spec 13864 13815 13865
subst 13819 13821 13617 13861 13866
* 51 13808
* 1 13808
+ 13868 13869
* 51 13812
* 5 13812
+ 13871 13872
= 13873 1
+ 13808 13869
+ 13812 13872
= 13876 13862
= 13872 1
* 1 13807
+ 52 13879
* 5 13811
+ 10294 13881
= 13882 1
+ 1 13879
+ 5 13881
= 13885 8
= 13881 1
* 1 13806
+ 13602 13888
* 5 13810
+ 417 13890
= 13891 13673
* 5 8
+ 417 59
= 13893 13894
spec 73 1 10347
spec 13895 13602 13896
refl 13889
law 13898
subst 13892 13888 13611 13897 13899
spec 13895 13806 13896
subst 13887 13889 13612 13900 13901
refl 13884
law 13903
subst 13886 13879 13612 13902 13904
+ 1 13881
= 13882 13906
refl 13880
law 13908
subst 13907 52 1 10355 13909
subst 13883 13884 13815 13905 13910
spec 10362 13807 10363
subst 13878 13880 13815 13911 13912
refl 13875
law 13914
subst 13877 13869 13815 13913 13915
+ 1 13872
= 13873 13917
= 13871 1
* 51 13807
+ 12394 13920
* 51 13811
+ 12394 13922
= 13923 1
+ 51 13920
+ 51 13922
= 13926 309
= 13922 1
* 51 13806
+ 55 13929
* 51 13810
+ 238 13931
= 13932 1
+ 1 13929
+ 5 13931
= 13935 8
= 13931 1
* 51 13602
+ 55 13938
* 51 417
+ 238 13940
= 13941 1
+ 1 13938
+ 5 13940
= 13944 8
spec 56 13602 1676
refl 13943
law 13947
subst 13945 13938 13602 13946 13948
+ 1 13940
= 13941 13950
refl 13939
law 13952
subst 13951 55 1 10833 13953
subst 13942 13943 13806 13949 13954
spec 11699 1 11700
spec 11698 13602 13956
subst 13937 13939 13806 13955 13957
refl 13934
law 13959
subst 13936 13929 13806 13958 13960
+ 1 13931
= 13932 13962
refl 13930
law 13964
subst 13963 55 1 10833 13965
subst 13933 13934 13807 13961 13966
spec 11698 13806 13956
subst 13928 13930 13807 13967 13968
refl 13925
law 13970
subst 13927 13920 13807 13969 13971
+ 1 13922
= 13923 13973
refl 13921
law 13975
subst 13974 12394 51 12409 13976
subst 13924 13925 13808 13972 13977
spec 12416 13807 12417
subst 13919 13921 13808 13978 13979
refl 13870
law 13981
subst 13918 13868 13808 13980 13982
subst 13874 13875 13816 13916 13983
spec 10462 1 10463
spec 10461 13808 13985
subst 13814 13870 13816 13984 13986
subst 13814 13816 13617 13867 13987
* 309 13619
* 10458 13622
= 13990 10459
= 13622 1
* 309 309
* 10458 10458
= 13994 1
+ 309 13806
spec 12274 13806 12857
* 1 309
+ 12414 13998
* 51 10458
* 5 10458
+ 14000 14001
= 14002 1
+ 309 13998
+ 10458 14001
= 14005 12273
= 14001 1
+ 52 13602
+ 10294 417
+ 1 417
= 14009 14010
refl 14008
law 14012
subst 14011 52 1 10355 14013
spec 10362 1 10363
subst 14007 14008 13806 14014 14015
refl 14004
law 14017
subst 14006 13998 13806 14016 14018
+ 1 14001
= 14002 14020
= 14000 1
+ 12394 238
= 14023 1
+ 51 55
+ 51 238
= 14026 309
refl 14025
law 14028
subst 14027 55 1 10833 14029
+ 1 238
= 14023 14031
refl 12415
law 14033
subst 14032 12394 51 12409 14034
subst 14024 14025 309 14030 14035
spec 12416 1 12417
subst 14022 12415 309 14036 14037
refl 13999
law 14039
subst 14021 12414 309 14038 14040
subst 14003 14004 13996 14019 14041
spec 10461 309 13985
subst 13995 13999 13996 14042 14043
subst 13995 13996 13808 13997 14044
* 309 198
* 10458 6
= 14047 10459
refl 14046
law 14049
subst 14048 198 309 12880 14050
* 1 6
= 13622 14052
refl 13619
law 14054
subst 14053 198 309 12880 14055
subst 13992 14046 13993 14051 14056
subst 13992 13993 13808 14045 14057
refl 13989
law 14059
subst 13991 13619 13808 14058 14060
* 1 13622
= 13623 14062
refl 13620
law 14064
subst 14063 198 309 12880 14065
subst 13805 13989 13809 14061 14066
subst 13805 13809 13617 13988 14067
refl 13621
law 14069
subst 13804 13620 13617 14068 14070
subst 13626 13786 13627 13803 14071
subst 13626 13627 13618 13785 14072
subst 13625 13621 13618 14073 14070
+ 51 309
+ 51 13806
* 14075 14076
+ 51 10458
+ 51 13810
* 14078 14079
= 14080 1
+ 1 13815
+ 51 14082
+ 14076 14083
+ 5 13817
+ 51 14085
+ 14079 14086
= 14087 1
+ 13806 14083
+ 51 14089
+ 13810 14086
+ 51 14091
= 14092 309
= 14091 1
+ 13602 14083
+ 1 14095
+ 417 14086
+ 5 14097
= 14098 8
= 14097 1
+ 13602 14082
+ 51 14101
+ 417 14085
+ 51 14103
= 14104 309
= 14103 1
spec 13839 13815 13840
subst 14106 13833 13615 13844 14107
refl 14102
law 14109
subst 14105 14101 13615 14108 14110
spec 13675 14082 13682
subst 14100 14102 13643 14111 14112
refl 14096
law 14114
subst 14099 14095 13643 14113 14115
spec 13846 14083 13847
subst 14094 14096 13644 14116 14117
subst 14094 13644 13617 13645 14118
refl 14090
law 14120
subst 14093 14089 13617 14119 14121
+ 14079 1
+ 51 13845
= 14123 14124
spec 12275 13806 12276
spec 14125 14083 14126
subst 14088 14090 13618 14122 14127
* 51 14076
* 309 14076
+ 14129 14130
* 51 14079
* 10458 14079
+ 14132 14133
= 14134 1
+ 14076 14130
+ 14079 14133
= 14137 14123
= 14133 1
+ 1 13611
+ 14076 14140
+ 5 13628
+ 14079 14142
= 14143 1
+ 13806 14140
+ 51 14145
+ 13810 14142
+ 51 14147
= 14148 309
= 14147 1
+ 13602 14140
+ 1 14151
+ 417 14142
+ 5 14153
= 14154 8
spec 13839 13611 13840
refl 14152
law 14157
subst 14155 14151 13815 14156 14158
spec 13846 14140 13847
subst 14150 14152 14082 14159 14160
refl 14146
law 14162
subst 14149 14145 14082 14161 14163
spec 14125 14140 14126
subst 14144 14146 14083 14164 14165
* 1 14076
+ 14129 14167
* 5 14079
+ 14132 14169
= 14170 1
+ 14076 14167
+ 14079 14169
= 14173 14123
= 14169 1
+ 52 13888
+ 10294 13890
= 14177 1
+ 1 13888
+ 5 13890
= 14180 8
refl 14179
law 14182
subst 14181 13888 13611 13897 14183
+ 1 13890
= 14177 14185
refl 14176
law 14187
subst 14186 52 1 10355 14188
subst 14178 14179 14140 14184 14189
spec 10362 13806 10363
subst 14175 14176 14140 14190 14191
refl 14172
law 14193
subst 14174 14167 14140 14192 14194
+ 1 14169
= 14170 14196
= 14132 1
+ 12394 13929
+ 12394 13931
= 14200 1
+ 51 13929
+ 51 13931
= 14203 309
refl 14202
law 14205
subst 14204 13929 13806 13958 14206
= 14200 13962
refl 14199
law 14209
subst 14208 12394 51 12409 14210
subst 14201 14202 14076 14207 14211
spec 12416 13806 12417
subst 14198 14199 14076 14212 14213
refl 14168
law 14215
subst 14197 14129 14076 14214 14216
subst 14171 14172 14141 14195 14217
spec 10461 14076 13985
subst 14139 14168 14141 14218 14219
subst 14139 14141 14083 14166 14220
refl 14136
law 14222
subst 14138 14130 14083 14221 14223
+ 1 14133
= 14134 14225
refl 14131
law 14227
subst 14226 14129 14076 14214 14228
subst 14135 14136 14084 14224 14229
* 14078 1
+ 55 10459
= 14231 14232
spec 10462 309 10463
spec 14233 14076 14234
subst 14081 14131 14084 14230 14235
subst 14081 14084 13618 14128 14236
* 198 1
s 14238
* 14075 14239
* 14078 13608
= 14241 14231
= 13608 1
+ 13806 51
+ 13810 51
= 14245 1
+ 51 13602
+ 1 14247
spec 11731 13602 11733
+ 13602 51
+ 1 14250
+ 417 51
+ 5 14252
= 14253 8
= 13673 14010
spec 15 13602 1676
spec 14255 51 14256
refl 14251
law 14258
subst 14254 14250 14247 14257 14259
spec 13846 51 13847
subst 14246 14251 14248 14260 14261
subst 14246 14248 14076 14249 14262
s 13806
= 1 14245
+ 13806 0
s 14266
+ 13810 0
s 14268
= 14269 198
add0 13806
law 14271
refl 14267
law 14273
subst 14270 14266 13806 14272 14274
addS 13806 0
law 14276
subst 14246 14267 14264 14275 14277
refl 14244
law 14279
subst 14265 14244 14264 14278 14280
= 13608 198
= 13607 1
* 309 1
* 10458 5
= 14285 1
+ 55 13602
+ 238 417
= 14288 14010
refl 14287
law 14290
subst 14289 55 1 10833 14291
spec 10461 1 13985
subst 14286 14287 13806 14292 14293
= 13607 64
refl 14238
law 14296
subst 14295 198 309 12880 14297
subst 14283 14284 13806 14294 14298
refl 14239
law 14300
subst 14282 14238 13806 14299 14301
subst 14243 14264 14244 14281 14302
subst 14243 14244 14076 14263 14303
refl 14240
law 14305
subst 14242 14239 14076 14304 14306
* 1 13608
= 13609 14308
s 198
= 7163 1
+ 309 51
+ 10458 51
= 14313 1
+ 51 12861
+ 51 12832
= 14316 309
refl 14315
law 14318
subst 14317 12861 309 12863 14319
spec 12274 51 12857
subst 14314 14315 14075 14320 14321
s 309
= 1 14313
+ 309 0
s 14325
+ 10458 0
s 14327
= 14328 198
add0 309
law 14330
refl 14326
law 14332
subst 14329 14325 309 14331 14333
addS 309 0
law 14335
subst 14314 14326 14323 14334 14336
refl 14312
law 14338
subst 14324 14312 14323 14337 14339
= 7163 198
refl 14310
law 14342
subst 14341 198 309 12880 14343
subst 14311 14323 14312 14340 14344
subst 14311 14312 14075 14322 14345
* 14310 14239
refl 14347
law 14348
subst 14309 14310 14075 14346 14349
subst 13610 14240 14077 14307 14350
subst 13610 14077 13618 14237 14351
subst 13610 13618 13621 14074 14352
subst 13605 198 5 13606 14353
mp 13598 13599 14354
intro 14355
mp 13595 1676 14356
intro 14357
gen 14358
mp 201 13588 14359
intro 14360
dne 14361
intro 14362
gen 14363
mp 425 13586 14364
intro 14365
spec 203 1 1676
imp 322 1937
spec 194 0 1676
spec 14368 1 14369
mp 322 14370 1676
mp 1936 14371 1860
intro 14372
mp 197 14367 14373
intro 14374
gen 14375
mp 416 14366 14376
intro 14377
imp 403 89
all 14379
= 8879 17
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 693 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
* 198 5
spec 393 14391 1676
spec 14390 17 14392
imp 701 89
all 14394
imp 14395 89
spec 14394 1 1676
imp 8886 701
* 458 1
+ 14399 5
= 14400 589
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 6646 14405
imp 14406 89
imp 14407 6655
all 14408
= 396 596
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 262 14414
imp 14415 89
= 596 264
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 262 14421
imp 14422 89
imp 14416 14423
all 14424
all 14425
spec 407 117 1676
spec 14426 17 14427
spec 14409 5 14428
spec 14398 1 14429
mp 403 14430 1676
mp 271 14397 14431
intro 14432
mp 14396 1676 14433
intro 14434
gen 14435
mp 14380 14393 14436
intro 14437
dne 14438
gen 14439
gen 14440
gen 14441
mp 414 14378 14442
intro 14443
mp 402 1676 9025
intro 14445
dne 14446
mp 262 1676 14447
mp 400 1676 1676
intro 14449
intro 14450
mp 402 1676 14451
intro 14452
dne 14453
spec 541 1 1676
= 1 9038
subst 14456 396 132 1676 9049
subst 3590 396 264 9050 14457
mp 265 14455 14458
intro 14459
mp 543 1676 14460
intro 14461
gen 14462
mp 399 14454 14463
intro 14464
dne 14465
mp 268 14448 14466
intro 14467
intro 14468
gen 14469
gen 14470
gen 14471
gen 14472
mp 408 14444 14473
intro 14474
= 382 173
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 380 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 392 14485
all 14486
= 7 173
imp 14488 89
all 14489
imp 14490 89
+ 13589 5
= 14492 0
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14491 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
ind 392
+ 58 0
= 14504 0
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 313 14509
imp 14510 89
spec 14500 0 1676
mp 313 1676 12798
* 198 0
+ 14514 0
= 14515 0
spec 14506 0 1676
* 6 0
+ 14518 0
= 14519 1
mul0 198
law 14521
add0 14514
law 14523
subst 14520 14514 0 14522 14524
mp 14516 14517 14525
intro 14526
mp 14508 14513 14527
intro 14528
mp 14511 14512 14529
intro 14530
mp 14502 14503 14531
+ 648 5
= 14533 376
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 11898 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
mp 386 1676 1676
intro 14544
intro 14545
mp 388 1676 14546
intro 14547
dne 14548
+ 9087 5
= 14550 638
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 11985 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
= 6 376
imp 14561 89
= 6860 638
imp 14563 89
all 14564
imp 14565 89
+ 648 173
= 14567 376
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14566 14572
imp 14573 89
spec 14558 6 1676
imp 12831 89
= 6865 5
imp 14577 89
all 14578
imp 14579 89
imp 14576 14580
imp 6043 14581
spec 215 6 1676
spec 14582 376 14583
mp 8208 14584 1676
mp 14562 14585 1676
mp 14566 1676 14586
+ 381 6
= 14588 173
spec 14569 1 1676
+ 645 173
= 14591 1
s 382
s 9071
= 14594 198
refl 14593
law 14596
subst 14595 382 17 1676 14597
addS 381 5
law 14599
subst 14592 14593 173 14598 14600
mp 14589 14590 14601
intro 14602
mp 14571 14587 14603
intro 14604
mp 14574 14575 14605
intro 14606
mp 14560 1676 14607
intro 14608
+ 648 0
= 14610 376
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 9817 14615
imp 14616 89
spec 14558 0 1676
spec 313 117 1676
mp 9817 1676 14619
* 376 198
+ 14621 0
= 14622 173
spec 14612 198 1676
+ 9510 0
= 14625 1
+ 381 376
= 9351 1
+ 64 1
+ 64 173
= 14629 14630
= 1 638
= 1 173
refl 6
law 14634
subst 14633 6 376 1676 14635
refl 376
law 14637
subst 14632 376 6 14636 14638
+ 58 6
refl 14640
law 14641
subst 14631 6 376 14639 14642
subst 14628 14588 173 14601 14643
mulS 376 1
law 14645
add0 14621
law 14647
subst 14626 14621 14627 14646 14648
subst 14626 14627 173 14644 14649
mp 14623 14624 14650
intro 14651
mp 14614 14620 14652
intro 14653
mp 14617 14618 14654
intro 14655
mp 14560 1676 14656
intro 14657
mp 14562 14609 14658
intro 14659
dne 14660
mp 14560 1676 14661
intro 14662
gen 14663
mp 385 14549 14664
intro 14665
dne 14666
intro 14667
mp 388 1676 9241
intro 14669
dne 14670
mp 380 14668 14671
mp 14543 1676 14672
intro 14673
gen 14674
mp 391 1676 14675
intro 14676
dne 14677
intro 14678
gen 14679
mp 14487 14532 14680
gen 14681
mp 394 14475 14682
intro 14683
= 8 376
imp 14685 89
all 14686
imp 14687 89
imp 14688 361
imp 322 14689
all 14690
imp 14691 365
imp 14692 89
imp 14693 89
imp 322 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 373 14699
all 14700
imp 221 89
all 14702
imp 14703 89
imp 14704 361
imp 322 14705
all 14706
imp 14707 205
imp 14708 89
imp 14709 89
imp 322 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
ind 373
= 59 173
imp 14717 89
all 14718
imp 14719 89
imp 14704 14720
imp 322 14721
all 14722
imp 107 89
imp 14723 14724
imp 14725 89
imp 14726 89
imp 313 14727
imp 14728 89
spec 14713 198 1676
= 309 0
imp 14731 89
all 14732
imp 14733 89
spec 186 0 1676
imp 113 322
imp 318 14736
all 14737
spec 130 51 1676
spec 14738 1 14739
spec 14737 0 14740
mp 322 14741 1676
mp 14704 14742 1676
mp 14734 14735 14743
intro 14744
dne 14745
intro 14746
intro 14747
gen 14748
mp 14723 1676 14749
mp 107 14750 8861
intro 14751
mp 14726 14513 14752
intro 14753
mp 14729 14730 14754
intro 14755
mp 14715 14716 14756
= 8 638
imp 14758 89
all 14759
imp 14760 89
imp 14761 361
imp 322 14762
all 14763
imp 712 89
imp 14764 14765
imp 14766 89
imp 14767 89
imp 322 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
* 5 173
= 309 14774
imp 14775 89
all 14776
imp 14777 89
* 17 376
= 59 14779
imp 14780 89
all 14781
imp 14782 89
imp 14688 14783
imp 322 14784
all 14785
= 118 14774
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 14786 14791
imp 14792 89
imp 14793 89
imp 14778 14794
imp 14795 89
spec 14771 14052 1676
= 309 173
imp 14798 89
all 14799
imp 14800 89
spec 329 1 1676
spec 328 6 14802
mp 322 14803 1676
spec 313 5 1676
mp 14801 14804 14805
mp 14778 1676 14806
imp 14633 89
= 70 117
imp 14809 89
all 14810
imp 14811 89
= 70 153
imp 14813 89
all 14814
imp 14815 89
imp 14812 14816
spec 342 1 1676
spec 341 5 14818
spec 14817 173 14819
imp 441 493
imp 322 14821
spec 14822 1 1676
mp 322 14823 1676
spec 344 17 12108
spec 214 173 9607
mp 14688 14826 1676
mp 14808 14827 1676
mp 380 14825 14828
mp 357 14824 14829
mp 361 14820 14830
mp 14783 1676 14831
intro 14832
= 64 14774
spec 14781 5 1676
= 1369 14779
subst 1835 1 173 1676 1851
* 1 376
= 381 14838
spec 66 173 1676
spec 14839 5 14840
subst 14836 173 1 14837 14841
mp 14834 14835 14842
intro 14843
mp 14783 1676 14844
intro 14845
mp 14808 14833 14846
intro 14847
dne 14848
intro 14849
intro 14850
gen 14851
mp 14786 1676 14852
= 8 14774
imp 14854 89
all 14855
imp 14856 89
spec 1924 1 1925
spec 9762 14052 14858
mp 126 14859 1676
spec 352 1 1676
spec 351 6 14861
mp 14801 14862 14805
mp 14857 14860 14863
mp 14790 14853 14864
intro 14865
mp 14793 14807 14866
intro 14867
mp 14796 14797 14868
intro 14869
intro 14870
mp 126 1676 1676
intro 14872
intro 14873
mp 366 1676 14874
intro 14875
dne 14876
mp 126 14871 14877
intro 14878
mp 364 1676 1676
intro 14880
intro 14881
mp 366 1676 14882
intro 14883
dne 14884
mp 364 14879 14885
intro 14886
mp 367 1676 1676
intro 14888
intro 14889
mp 369 1676 14890
intro 14891
dne 14892
mp 367 14887 14893
intro 14894
mp 369 1676 8165
intro 14896
dne 14897
mp 322 14895 14898
intro 14899
mp 370 14900 1676
mp 14773 1676 14901
intro 14902
gen 14903
mp 372 1676 14904
intro 14905
dne 14906
intro 14907
gen 14908
mp 14701 14757 14909
gen 14910
mp 375 14684 14911
intro 14912
+ 10297 1
= 14914 69
imp 14915 89
all 14916
imp 14917 89
= 25 10297
imp 14919 89
all 14920
imp 14921 89
= 118 11102
imp 14923 89
all 14924
imp 14925 89
+ 11102 1
= 14927 5
imp 14928 89
all 14929
imp 14930 89
imp 14931 126
imp 14926 14932
spec 9763 10294 9764
spec 14933 59 14934
= 5 10294
spec 9614 10294 9615
= 1 10297
refl 10294
law 14939
subst 14938 10294 5 4878 14940
mp 14936 14937 14941
mp 14922 14935 14942
= 14927 153
imp 14944 89
all 14945
imp 14946 89
imp 322 14947
imp 11920 14948
= 152 1928
imp 14950 89
all 14951
imp 14952 89
imp 113 14953
imp 9809 14954
all 14955
+ 4285 1
= 14957 153
imp 14958 89
all 14959
imp 14960 89
imp 113 14961
imp 2469 14962
all 14963
all 14964
spec 162 5 1676
spec 14965 5 14966
spec 14956 51 14967
spec 14949 1 14968
mp 8200 14969 8202
mp 322 14970 1676
mp 14918 14943 14971
intro 14972
gen 14973
gen 14974
mp 353 14913 14975
intro 14976
+ 5183 1
= 14978 12832
imp 14979 89
all 14980
imp 14981 89
= 5238 18
imp 14983 89
all 14984
imp 14985 89
imp 14986 1319
all 14987
spec 171 5 1676
spec 14988 1 14989
spec 169 51 14990
= 174 12832
imp 14992 89
all 14993
imp 14994 89
= 14978 173
imp 14996 89
all 14997
imp 14998 89
+ 5188 1
= 15000 376
imp 15001 89
all 15002
imp 15003 89
= 15000 5
imp 15005 89
all 15006
imp 15007 89
imp 6043 15008
imp 15004 15009
+ 5225 1
= 15011 17
imp 15012 89
all 15013
imp 15014 89
= 15011 5
imp 15016 89
all 15017
imp 15018 89
imp 113 15019
imp 15015 15020
all 15021
spec 130 12832 1676
spec 15022 6 15023
spec 15010 12861 15024
= 12832 6
imp 12835 15008
spec 115 12832 1676
spec 15027 6 15028
subst 14633 6 10458 12850 14635
subst 12835 10458 6 15030 12833
mp 15026 15029 15031
mp 14999 15025 15032
= 7 12832
imp 15034 89
all 15035
imp 15036 89
= 742 173
imp 15038 89
all 15039
imp 15040 89
imp 191 6043
imp 15041 15042
spec 6056 198 6057
spec 15043 12861 15044
mp 178 15045 1676
= 198 12861
imp 12860 191
spec 115 198 1676
spec 15048 12861 15049
subst 12864 12861 309 12863 12878
subst 12860 309 12861 15051 12880
mp 15047 15050 15052
mp 15037 15046 15053
mp 14995 15033 15054
mp 14982 14991 15055
intro 15056
gen 15057
gen 15058
mp 346 14977 15059
intro 15060
= 1418 426
imp 15062 89
all 15063
imp 15064 89
* 117 64
= 15066 69
spec 15063 64 1676
* 132 3333
= 15069 1
* 331 5
* 1928 17
= 15072 1369
refl 15071
law 15074
subst 15073 331 17 1676 15075
= 1 15072
spec 5105 5 5106
subst 15077 15071 15066 15078 15075
subst 15070 15071 69 15076 15079
mp 15067 15068 15080
intro 15081
mp 15065 1676 15082
intro 15083
gen 15084
mp 334 1676 15085
intro 15086
dne 15087
intro 15088
gen 15089
gen 15090
gen 15091
mp 343 15061 15092
intro 15093
+ 12394 1
= 15095 69
imp 15096 89
all 15097
imp 15098 89
= 309 12394
imp 15100 89
all 15101
imp 15102 89
= 15095 5
imp 15104 89
all 15105
imp 15106 89
imp 15107 322
imp 15103 15108
spec 14738 12394 14739
spec 15109 59 15110
= 51 12394
= 51 1
imp 15113 322
spec 115 51 1676
spec 15114 12394 15115
= 1 12394
refl 12394
law 15118
subst 15117 12394 51 12409 15119
mp 15112 15116 15120
mp 15103 15111 15121
= 15095 153
imp 15123 89
all 15124
imp 15125 89
imp 322 15126
imp 570 15127
= 9828 1928
imp 15129 89
all 15130
imp 15131 89
imp 113 15132
imp 437 15133
all 15134
spec 9843 5 9844
spec 15135 51 15136
spec 15128 1 15137
mp 318 15138 1676
mp 322 15139 1676
mp 15099 15122 15140
intro 15141
intro 15142
gen 15143
gen 15144
mp 330 15094 15145
intro 15146
imp 102 313
spec 180 0 1676
spec 15148 1 15149
mp 102 15150 1942
gen 15151
mp 314 15147 15152
intro 15153
= 51 245
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 243 15159
imp 15160 89
= 51 264
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 262 15166
imp 15167 89
s 4245
+ 15169 1
= 15170 278
imp 15171 89
all 15172
imp 15173 89
+ 283 4245
= 51 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
imp 15168 15182
imp 256 15183
all 15184
all 15185
imp 15161 89
imp 15186 15187
imp 15188 89
imp 15189 89
imp 15161 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
spec 305 51 1676
s 12394
= 237 15197
imp 15198 89
all 15199
imp 15200 89
* 1 15197
+ 15202 51
= 51 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 15201 15208
imp 15209 89
* 173 51
s 15211
= 7 15212
imp 15213 89
all 15214
imp 15215 89
* 1 15212
+ 15217 5
= 51 15218
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
imp 15216 15223
imp 15224 89
s 4250
+ 15226 1
* 276 51
s 15228
= 15227 15229
imp 15230 89
all 15231
imp 15232 89
* 1 15229
+ 15234 4250
= 51 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 15233 15240
imp 15241 89
imp 15225 15242
imp 256 15243
all 15244
all 15245
imp 15210 89
imp 15246 15247
imp 15248 89
imp 15249 89
imp 15210 15250
imp 15251 89
spec 15193 51 1676
+ 236 0
= 15254 15197
spec 15199 0 1676
= 15254 1
+ 51 51
= 1 15197
= 15197 1
= 1 15258
= 15258 1
+ 51 0
s 15263
= 15264 198
add0 51
law 15266
refl 15264
law 15268
subst 15265 15263 51 15267 15269
addS 51 0
law 15271
subst 15262 15264 236 15270 15272
refl 15258
law 15274
subst 15261 15258 236 15273 15275
= 15197 198
refl 15197
law 15278
subst 15277 12394 51 12409 15279
subst 15260 236 15258 15276 15280
subst 15259 15197 15258 15281 15279
+ 15258 0
add0 15258
law 15284
= 15254 12866
refl 15254
law 15287
subst 15286 236 15258 15276 15288
subst 15257 15283 15258 15285 15289
subst 15257 15258 15197 15282 15290
mp 15255 15256 15291
intro 15292
mp 15201 1676 15293
* 0 15197
+ 15295 51
= 51 15296
spec 15205 0 1676
= 1 15296
= 15296 1
+ 0 51
spec 3 51 1676
= 15296 12861
= 15295 1
* 0 15258
spec 49 15258 1676
= 15295 48
refl 15295
law 15308
subst 15307 15197 15258 15281 15309
subst 15304 15305 0 15306 15310
refl 15296
law 15312
subst 15303 15295 0 15311 15313
subst 15300 15301 51 15302 15314
subst 15299 15296 51 15315 15313
mp 15297 15298 15316
intro 15317
mp 15207 15294 15318
intro 15319
mp 15210 1676 15320
mp 15246 1676 8264
mp 15210 15322 15320
intro 15323
mp 15249 15321 15324
intro 15325
mp 15252 15253 15326
intro 15327
mp 15195 15196 15328
intro 15329
gen 15330
mp 308 15154 15331
intro 15332
imp 122 89
= 226 225
= 225 4212
= 17 117
imp 15336 15337
imp 12803 15338
= 4212 226
imp 15340 1600
imp 1319 15341
all 15342
spec 231 5 1676
spec 15343 17 15344
spec 15339 1 15345
imp 14765 441
spec 211 17 1676
spec 15347 5 15348
mp 15334 15349 1676
mp 452 15346 15350
* 117 6
= 1 15352
refl 225
law 15354
subst 15353 225 226 1676 15355
mp 15335 15351 15356
subst 1836 5 17 15357 1838
mp 37 1676 15358
intro 15359
= 4212 225
imp 15361 5722
imp 137 15362
* 132 198
= 15364 226
imp 15365 2136
imp 1917 15366
all 15367
spec 231 17 1676
spec 15368 5 15369
spec 15363 1 15370
mp 122 15371 1676
mp 227 15372 1676
mp 37 1676 15373
intro 15374
mp 15334 15360 15375
intro 15376
dne 15377
intro 15378
gen 15379
gen 15380
gen 15381
mp 235 15333 15382
intro 15383
= 14052 0
= 132 133
= 1 10472
refl 4911
law 15388
subst 15387 4911 117 11266 15389
subst 15386 0 1 1860 15390
subst 2427 118 17 1676 15391
intro 15392
= 14629 0
= 10939 0
imp 15395 196
spec 223 64 1676
spec 15396 1 15397
+ 3333 5
= 15399 1
= 1 14774
mulS 1 5
law 15402
refl 14052
law 15404
subst 15401 14052 14629 15403 15405
subst 15400 14052 0 1676 15406
mp 15394 15398 15407
mp 196 15393 15408
intro 15409
+ 15352 14052
+ 15352 0
= 15411 15412
+ 1 14774
= 15414 12866
= 14774 0
imp 15415 15416
+ 1 14779
= 15418 13
= 14779 5
imp 15419 15420
all 15421
spec 46 14052 1676
spec 15422 0 15423
spec 15417 15352 15424
* 132 173
+ 15426 14774
= 15427 1
* 118 6
* 5237 173
= 15430 1
* 17 6
* 117 173
= 15433 1
+ 15426 0
= 1 15435
add0 15352
law 15437
refl 15412
law 15439
subst 15436 15412 15352 15438 15440
= 1 15426
refl 15352
law 15443
subst 15442 15352 15432 1676 15444
subst 15434 15352 15412 15441 15445
* 1 173
= 15430 15447
refl 15429
law 15449
subst 15448 118 17 1676 15450
subst 15431 15432 15412 15446 15451
+ 4250 117
+ 64 15453
+ 1 15454
= 1 15430
* 5184 10458
+ 5 132
* 15458 5155
= 15459 1
+ 1 64
+ 15461 15453
+ 13102 1
+ 5 10939
= 15463 15464
spec 22 64 10243
spec 15465 15453 15466
* 1 10458
* 117 10458
+ 15468 15469
* 5 5155
* 132 5155
+ 15471 15472
= 15473 1
+ 15461 15469
+ 13102 15472
= 15476 15463
= 15472 1
+ 117 4250
spec 10688 4250 10689
+ 11102 153
* 132 51
+ 15482 151
= 15483 1
+ 117 153
+ 132 151
= 15486 133
refl 15485
law 15488
subst 15487 153 4250 4266 15489
= 15483 13387
spec 53 117 1676
refl 15481
law 15493
subst 15491 11102 117 15492 15494
subst 15484 15485 15479 15490 15495
* 132 309
+ 15482 1418
= 15497 15498
spec 13172 51 13173
spec 15499 5 15500
subst 15478 15481 15479 15496 15501
subst 15478 15479 15453 15480 15502
refl 15475
law 15504
subst 15477 15469 15453 15503 15505
+ 1 15472
= 15473 15507
= 15471 1
+ 52 64
+ 10294 3333
+ 1 3333
= 15511 15512
refl 15510
law 15514
subst 15513 52 1 10355 15515
spec 10362 5 10363
subst 15509 15510 15461 15516 15517
refl 15470
law 15519
subst 15508 15468 15461 15518 15520
subst 15474 15475 15462 15506 15521
* 15458 1
+ 59 1418
= 15523 15524
spec 79 117 10373
spec 15525 10458 15526
subst 15460 15470 15462 15522 15527
subst 15460 15462 15455 15467 15528
* 5184 6
* 15458 173
= 15531 15523
refl 15530
law 15533
subst 15532 6 10458 12850 15534
spec 10688 1 10689
subst 15448 118 5184 15536 15450
subst 15431 15530 15457 15535 15537
subst 15431 15457 15455 15529 15538
subst 15456 15429 15455 15539 15450
+ 15453 15461
+ 4229 132
+ 15542 13102
= 15543 1
+ 64 117
+ 1 15545
+ 4250 15546
+ 3333 132
+ 5 15548
+ 4229 15549
= 15550 1
+ 4250 15545
+ 1 15552
+ 4229 15548
+ 5 15554
= 15555 8
+ 4229 10939
+ 3333 12260
= 15557 15558
spec 13279 64 13280
spec 15559 117 15560
refl 15553
law 15562
subst 15556 15552 15454 15561 15563
spec 13279 1 13280
spec 12262 15545 15565
subst 15551 15553 15455 15564 15566
+ 117 15461
+ 4250 15568
+ 132 13102
+ 4229 15570
= 15571 12260
= 15570 1
+ 117 64
+ 1 15574
+ 132 3333
+ 5 15576
= 15577 8
spec 10688 64 10689
refl 15575
law 15580
subst 15578 15574 15545 15579 15581
spec 5220 64 10708
subst 15573 15575 15546 15582 15583
refl 15569
law 15585
subst 15572 15568 15546 15584 15586
+ 15542 1
+ 4229 133
= 15588 15589
+ 874 5
+ 15591 1
= 15592 13275
all 15593
spec 23 4250 1676
spec 15594 117 15595
spec 15590 15461 15596
subst 15544 15569 15547 15587 15597
subst 15544 15547 15455 15567 15598
+ 15453 14052
+ 15542 14774
= 15601 15588
= 14774 1
= 14774 59
subst 15604 6 10458 12850 15405
subst 15603 15468 15461 15518 15605
refl 15600
law 15607
subst 15602 14052 15461 15606 15608
= 15427 15414
= 15426 1
= 15426 1418
subst 15612 6 10458 12850 15444
subst 15611 15469 15453 15503 15613
refl 15411
law 15615
subst 15610 15352 15453 15614 15616
subst 15428 15600 15541 15609 15617
subst 15428 15541 15455 15599 15618
subst 15428 15455 15429 15540 15619
subst 15428 15429 15412 15452 15620
mp 15413 15425 15621
mp 15385 15410 15622
mp 5722 1676 15623
intro 15624
gen 15625
mp 121 1676 15626
intro 15627
dne 15628
intro 15629
intro 15630
gen 15631
gen 15632
gen 15633
mp 232 15384 15634
intro 15635
+ 5 198
= 15637 0
= 198 0
imp 15638 15639
imp 222 15640
all 15641
= 12866 0
imp 15643 1458
ind 222
mp 15644 15645 2365
= 9 0
nz 8
law 15648
s 18
= 15650 1
+ 17 6
= 1 15652
addS 5 1
law 15654
refl 15637
law 15656
subst 15653 15637 9 15655 15657
subst 15651 15637 0 1676 15658
mp 15647 15649 15659
intro 15660
dne 15661
intro 15662
intro 15663
gen 15664
mp 15642 15646 15665
gen 15666
mp 224 15636 15667
intro 15668
spec 6056 1 6057
spec 11875 5 15670
spec 7144 1 7145
mp 113 15672 1676
mp 192 15673 1676
mp 191 15671 15674
mp 209 15675 1676
mp 8245 8246 15676
intro 15677
dne 15678
intro 15679
intro 15680
gen 15681
gen 15682
mp 220 15669 15683
intro 15684
mp 197 14367 1676
= 639 117
imp 15687 89
all 15688
imp 15689 89
spec 15688 1 1676
+ 638 5
= 15692 1
= 1 138
refl 140
law 15695
subst 15694 140 17 1676 15696
subst 5725 17 140 15697 5733
= 15692 133
+ 51 5184
+ 117 198
+ 132 6
= 1 15702
= 15702 1
+ 132 10458
= 15705 1
+ 51 5237
= 15707 309
refl 5216
law 15709
subst 15708 118 5184 15536 15710
+ 132 309
+ 51 133
= 15712 15713
spec 10700 51 10701
spec 15714 1 15715
subst 15706 5216 15700 15711 15716
= 15702 133
refl 15701
law 15719
subst 15718 198 309 12880 15720
subst 15704 5215 15700 15717 15721
subst 15703 15701 15700 15722 15720
+ 5157 1
+ 5213 5
= 15725 1
+ 5213 1
= 15727 15713
spec 12275 117 12276
spec 15728 1 15729
subst 15726 5216 15700 15711 15730
= 15692 13
refl 742
law 15733
subst 15732 376 5157 11276 15734
subst 15693 15724 15700 15731 15735
subst 15693 15700 15701 15723 15736
subst 15699 198 5 13606 15737
subst 15693 140 17 15698 15738
mp 11870 15691 15739
intro 15740
mp 15690 1676 15741
intro 15742
gen 15743
mp 201 15686 15744
intro 15745
dne 15746
mp 11873 1676 15747
intro 15748
= 117 118
subst 15750 0 1 1860 4917
subst 6339 25 5 1676 15751
mp 37 1676 15752
intro 15753
dne 15754
mp 11873 1676 15755
intro 15756
mp 197 15749 15757
intro 15758
dne 15759
mp 11873 1676 15760
intro 15761
gen 15762
mp 112 1676 15763
intro 15764
dne 15765
intro 15766
intro 15767
gen 15768
gen 15769
mp 216 15685 15770
intro 15771
imp 191 89
= 8 173
imp 15774 89
all 15775
imp 15776 89
imp 15773 15777
all 15778
imp 211 15779
all 15780
imp 102 89
imp 15782 14704
all 15783
ind 211
mp 102 1676 1942
intro 15786
dne 15787
intro 15788
gen 15789
mp 15784 15785 15790
= 25 376
imp 15792 89
all 15793
imp 15794 89
spec 180 1 1676
spec 179 17 15796
spec 15347 1 1676
= 639 6
imp 15799 89
all 15800
imp 15801 89
imp 712 15802
spec 180 17 1676
spec 15803 1 15804
mp 126 15805 1676
subst 6053 198 5 13606 15806
mp 11873 1676 15807
intro 15808
mp 365 15798 15809
mp 357 15797 15810
subst 14761 198 5 13606 15811
mp 15795 1676 15812
intro 15813
gen 15814
mp 201 15686 15815
intro 15816
dne 15817
mp 15777 1676 15818
intro 15819
spec 102 6 1676
subst 14688 0 1 1860 15821
mp 15777 1676 15822
intro 15823
mp 197 15820 15824
intro 15825
dne 15826
intro 15827
gen 15828
intro 15829
gen 15830
mp 15781 15791 15831
mp 212 15772 15832
intro 15833
imp 15639 89
= 6 198
imp 15836 89
all 15837
imp 15838 89
imp 15835 15839
imp 203 15840
all 15841
= 0 198
imp 15843 89
all 15844
imp 15845 89
imp 1471 15846
ind 203
dne 3117
intro 15849
mp 15847 15848 15850
= 198 198
spec 15837 1 1676
refl 198
law 15854
mp 15852 15853 15855
intro 15856
intro 15857
intro 15858
gen 15859
mp 15842 15851 15860
mp 204 15834 15861
intro 15862
mp 191 15671 1676
spec 114 5 1680
subst 1836 5 1 1676 1838
mp 1835 15865 15866
mp 209 15864 15867
mp 8245 8246 15868
intro 15869
intro 15870
gen 15871
gen 15872
mp 195 15863 15873
intro 15874
nz 1
law 15876
= 15637 12836
+ 1 6
= 15879 12866
= 6 0
imp 15880 15881
+ 1 173
= 15883 13
= 173 5
imp 15884 15885
all 15886
spec 46 198 1676
spec 15887 0 15888
spec 15882 5 15889
= 15652 1
= 1 4910
refl 12836
law 15893
subst 15892 12836 5 12840 15894
subst 12816 5 12836 15895 1676
+ 17 10458
= 15897 1
+ 17 309
= 15899 12825
spec 10542 51 10543
spec 15900 1 15901
subst 15898 11730 12813 12823 15902
= 15652 25
subst 15904 198 309 12880 15657
subst 15891 11729 12813 15903 15905
subst 15891 12813 7 12855 15906
subst 15891 7 12836 15896 15907
mp 15878 15890 15908
mp 15639 15877 15909
mp 89 1676 15910
intro 15911
gen 15912
mp 184 1676 15913
intro 15914
dne 15915
intro 15916
gen 15917
mp 187 15875 15918
intro 15919
spec 15039 1 1676
+ 376 5
= 15922 198
= 1 140
refl 25
law 15925
subst 15924 25 5 1676 15926
subst 1836 5 25 15927 1838
= 15922 1
+ 51 42
s 25
s 140
= 1 15932
= 15932 1
+ 42 51
+ 5 117
+ 15936 51
= 15937 1
+ 1 5155
spec 11731 17 11733
+ 1 5183
+ 5 5188
= 15942 8
refl 15941
law 15944
subst 15943 5183 5155 5187 15945
+ 15936 1
= 15947 10540
spec 22 17 10243
spec 15948 51 15949
subst 15938 15941 15939 15946 15950
subst 15938 15939 15930 15940 15951
s 42
= 1 15937
+ 42 0
s 15955
+ 15936 0
s 15957
= 15958 198
add0 42
law 15960
refl 15956
law 15962
subst 15959 15955 42 15961 15963
addS 42 0
law 15965
subst 15938 15956 15953 15964 15966
refl 15935
law 15968
subst 15954 15935 15953 15967 15969
= 15932 198
spec 5185 1 5186
refl 15931
law 15973
subst 15971 25 42 15972 15974
subst 15934 15953 15935 15970 15975
subst 15934 15935 15930 15952 15976
subst 15933 15931 15930 15977 15974
+ 5157 5
= 15979 1
+ 51 140
= 15981 309
refl 12825
law 15983
subst 15982 25 42 15972 15984
= 15724 5216
spec 12275 17 12276
spec 15986 1 15987
subst 15980 12825 15930 15985 15988
= 15922 13
refl 174
law 15991
subst 15990 173 5155 5203 15992
subst 15929 12824 15930 15989 15993
subst 15929 15930 15931 15978 15994
subst 15923 25 5 15928 15995
mp 175 15921 15996
intro 15997
mp 15041 1676 15998
intro 15999
gen 16000
mp 112 1676 16001
intro 16002
dne 16003
intro 16004
gen 16005
gen 16006
mp 181 15920 16007
intro 16008
spec 135 1 1676
+ 118 5
= 16011 18
= 5238 118
= 5237 117
imp 16013 16014
= 7700 8
= 7699 5
imp 16016 16017
all 16018
spec 40 118 1676
spec 16019 17 16020
spec 16015 5 16021
+ 5237 17
= 16023 1
+ 1 15936
+ 138 5
= 1 16026
= 16026 1
+ 5150 5
= 16029 1
+ 5 5184
spec 32 117 10558
+ 17 5237
= 16033 25
refl 10540
law 16035
subst 16034 118 5184 15536 16036
+ 5150 1
+ 17 133
= 16038 16039
spec 10201 117 10202
spec 16040 1 16041
subst 16030 10540 16031 16037 16042
subst 16030 16031 16025 16032 16043
= 16026 13
spec 10688 5 10689
refl 164
law 16047
subst 16045 140 15936 16046 16048
subst 16028 15947 16025 16044 16049
subst 16027 164 16025 16050 16048
+ 5184 5
+ 15458 17
= 16053 1
+ 1 140
+ 5 138
= 16056 8
refl 16055
law 16058
subst 16057 140 15936 16046 16059
+ 15458 1
= 16061 5219
spec 22 117 10243
spec 16062 5 16063
subst 16054 16055 16025 16060 16064
= 16023 42
refl 16011
law 16067
subst 16066 118 5184 15536 16068
subst 16024 16052 16025 16065 16069
subst 16024 16025 164 16051 16070
subst 16024 164 18 1676 16071
mp 16012 16022 16072
mp 119 16010 16073
intro 16074
mp 137 1676 16075
intro 16076
gen 16077
mp 167 1676 16078
intro 16079
dne 16080
intro 16081
gen 16082
gen 16083
gen 16084
mp 172 16009 16085
intro 16086
+ 1128 1
= 16088 151
imp 16089 89
all 16090
imp 16091 89
+ 5009 1
= 16093 1128
imp 16094 89
all 16095
imp 16096 89
+ 4250 1418
+ 1128 16098
= 16099 151
spec 16095 16098 1676
+ 4229 64
+ 5009 16102
= 16103 1048
= 1 10089
refl 552
law 16106
subst 16105 552 132 1676 16107
subst 9040 132 552 16108 9042
* 10089 5
+ 4229 16110
+ 5009 16111
* 10089 1
= 16112 16113
= 1 5237
refl 118
law 16116
subst 16115 118 17 1676 16117
subst 5725 17 118 16118 5733
= 16112 1
+ 4250 874
+ 4233 16121
+ 64 16122
* 552 118
* 10089 5237
= 1 16125
= 16125 1
+ 5 272
* 16128 5184
+ 17 589
* 16130 15458
= 16131 1
+ 64 4250
+ 4233 874
+ 16133 16134
+ 3333 4229
+ 927 6589
+ 16136 16137
= 16138 1
+ 4250 16134
+ 64 16140
+ 4229 16137
+ 3333 16142
= 16143 10939
+ 4229 10171
+ 927 12260
= 16145 16146
spec 13279 4233 13280
spec 16147 874 16148
refl 16141
law 16150
subst 16144 16140 16122 16149 16151
+ 16136 1
= 16153 15558
spec 11049 4250 11050
spec 16154 16134 16155
subst 16139 16141 16123 16152 16156
* 5 5184
* 272 5184
+ 16158 16159
* 17 15458
* 589 15458
+ 16161 16162
= 16163 1
+ 16133 16159
+ 16136 16162
= 16166 16153
= 16162 1
+ 1273 1128
+ 6465 5009
= 16170 1
+ 4233 1128
+ 927 5009
= 16173 10171
spec 10769 117 10770
refl 16172
law 16176
subst 16174 1128 874 16175 16177
+ 1 5009
= 16170 16179
refl 16169
law 16181
subst 16180 1273 4233 10771 16182
subst 16171 16172 16134 16178 16183
* 589 8
+ 6465 1544
= 16185 16186
* 596 8
* 596 5
+ 16189 1767
= 16188 16190
all 16191
spec 74 272 1676
spec 16192 1 16193
spec 16187 117 16194
subst 16168 16169 16134 16184 16195
refl 16165
law 16197
subst 16167 16159 16134 16196 16198
+ 1 16162
= 16163 16200
= 16161 1
+ 59 4250
+ 69 4229
= 16204 13124
refl 16203
law 16206
subst 16205 59 64 12320 16207
spec 10311 1 10312
spec 72 117 16209
subst 16202 16203 16133 16208 16210
refl 16160
law 16212
subst 16201 16158 16133 16211 16213
subst 16164 16165 16135 16199 16214
* 16130 1
+ 70 1544
= 16216 16217
* 140 1
+ 331 59
= 16219 16220
all 16221
spec 80 5 1676
spec 16222 272 16223
spec 16218 5184 16224
subst 16132 16160 16135 16215 16225
subst 16132 16135 16123 16157 16226
* 16128 118
* 16130 5237
= 16229 16216
refl 16228
law 16231
subst 16230 118 5184 15536 16232
* 1 5237
= 16125 16234
spec 10403 5 10404
refl 16124
law 16237
subst 16235 552 16128 16236 16238
subst 16127 16228 16129 16233 16239
subst 16127 16129 16123 16227 16240
subst 16126 16124 16123 16241 16238
+ 4233 4250
+ 64 16243
+ 874 16244
+ 927 4229
+ 3333 16246
+ 6589 16247
= 16248 1
+ 874 16243
+ 64 16250
+ 6589 16246
+ 3333 16252
= 16253 10939
= 16252 1
+ 874 4250
+ 4233 16256
+ 6589 4229
+ 927 16258
= 16259 10171
+ 6589 1
+ 1 6589
= 16261 16262
spec 15 874 1676
spec 16263 4250 16264
refl 16257
law 16266
subst 16260 16256 16121 16265 16267
+ 6589 10171
+ 927 16261
= 16269 16270
+ 6616 8
+ 6616 1
+ 5 16273
= 16272 16274
all 16275
spec 34 874 1676
spec 16276 4233 16277
spec 16271 4250 16278
subst 16255 16257 16122 16268 16279
refl 16251
law 16281
subst 16254 16250 16122 16280 16282
+ 6589 10939
+ 3333 16261
= 16284 16285
spec 16276 64 16277
spec 16286 16243 16287
subst 16249 16251 16123 16283 16288
* 552 1
+ 4250 16290
+ 874 16291
+ 6589 16111
= 16293 16261
= 16111 1
+ 64 4233
+ 4250 16296
+ 3333 927
+ 4229 16298
= 16299 1
+ 4250 4233
+ 64 16301
+ 4229 927
+ 3333 16303
= 16304 10939
spec 13125 4233 13126
refl 16302
law 16307
subst 16305 16301 16243 16306 16308
spec 15559 4233 15560
subst 16300 16302 16244 16309 16310
= 16111 12260
= 16110 1
* 16128 1
* 16130 5
= 16315 1
+ 59 1273
+ 69 6465
= 16318 1
+ 64 1273
+ 3333 6465
= 16321 10939
refl 16320
law 16323
subst 16322 1273 4233 10771 16324
= 16318 10775
refl 16317
law 16327
subst 16326 59 64 12320 16328
subst 16319 16320 16296 16325 16329
spec 16218 1 16224
subst 16316 16317 16296 16330 16331
= 16110 64
refl 16290
law 16334
subst 16333 552 16128 16236 16335
subst 16313 16314 16296 16332 16336
refl 16291
law 16338
subst 16312 16290 16296 16337 16339
subst 16295 16297 16244 16311 16340
refl 16292
law 16342
subst 16294 16291 16244 16341 16343
+ 1 16111
= 16112 16345
+ 1128 16291
refl 16347
law 16348
subst 16346 1128 874 16175 16349
subst 16120 16292 16245 16344 16350
subst 16120 16245 16123 16289 16351
subst 16120 16123 16124 16242 16352
subst 16114 118 17 16119 16353
subst 16104 552 132 16109 16354
mp 16100 16101 16355
intro 16356
mp 16097 1676 16357
intro 16358
gen 16359
mp 121 1676 16360
intro 16361
dne 16362
mp 16092 1676 16363
intro 16364
gen 16365
mp 136 1676 16366
intro 16367
dne 16368
intro 16369
intro 16370
gen 16371
gen 16372
gen 16373
gen 16374
mp 163 16087 16375
intro 16376
+ 5147 1
= 16378 138
imp 16379 89
all 16380
imp 16381 89
+ 1131 1
= 16383 5147
imp 16384 89
all 16385
imp 16386 89
+ 5147 8
= 16388 138
spec 16385 8 1676
+ 1131 18
= 16391 5184
+ 10089 1
= 16391 16393
= 16391 1
+ 5 5210
+ 1 16396
+ 552 118
+ 10089 5237
= 1 16399
= 16399 1
+ 16128 5184
+ 16130 15458
= 16403 1
+ 1 5210
+ 5 16405
spec 32 5210 10558
+ 272 5184
+ 5 16408
+ 589 15458
+ 17 16410
= 16411 25
= 16410 1
+ 1 5147
+ 5 1131
= 16415 8
spec 10403 117 10404
refl 16414
law 16418
subst 16416 5147 5210 16417 16419
+ 596 8
+ 5 1721
= 16421 16422
all 16423
spec 34 272 1676
spec 16424 1 16425
spec 5175 117 16426
subst 16413 16414 16405 16420 16427
refl 16409
law 16429
subst 16412 16408 16405 16428 16430
+ 16130 1
+ 17 1493
= 16432 16433
spec 10201 272 10202
spec 16434 5184 16435
subst 16404 16409 16406 16431 16436
subst 16404 16406 16397 16407 16437
+ 16128 118
+ 16130 5237
= 16440 16432
refl 16439
law 16442
subst 16441 118 5184 15536 16443
+ 1 5237
= 16399 16445
refl 16398
law 16447
subst 16446 552 16128 16236 16448
subst 16401 16439 16402 16444 16449
subst 16401 16402 16397 16438 16450
subst 16400 16398 16397 16451 16448
+ 5210 13
+ 132 589
+ 16454 10252
= 16455 1
+ 1 16128
+ 117 16457
+ 5 16130
+ 132 16459
= 16460 1
+ 117 16128
+ 1 16462
+ 132 16130
+ 5 16464
= 16465 8
+ 132 25
= 16467 16039
spec 10700 5 10701
spec 16468 272 16469
refl 16463
law 16471
subst 16466 16462 16396 16470 16472
spec 5220 16128 10708
subst 16461 16463 16397 16473 16474
+ 272 13
+ 117 16476
+ 589 10252
+ 132 16478
= 16479 133
= 16478 1
+ 1 552
+ 5 10089
= 16483 8
refl 16482
law 16485
subst 16484 552 16128 16236 16486
spec 5175 5 16426
subst 16481 16482 16457 16487 16488
refl 16477
law 16490
subst 16480 16476 16457 16489 16491
+ 16454 1
+ 132 1493
= 16493 16494
+ 552 1
= 16496 10697
all 16497
spec 23 117 1676
spec 16498 272 16499
spec 16495 13 16500
subst 16456 16477 16458 16492 16501
subst 16456 16458 16397 16475 16502
+ 5210 8
+ 16454 18
= 16505 16493
refl 16504
law 16507
subst 16506 8 13 10500 16508
+ 1 18
= 16391 16510
refl 16388
law 16512
subst 16511 5147 5210 16417 16513
subst 16395 16504 16453 16509 16514
subst 16395 16453 16397 16503 16515
subst 16395 16397 16398 16452 16516
subst 16394 118 17 16119 16517
subst 16392 552 132 16109 16518
mp 16389 16390 16519
intro 16520
mp 16387 1676 16521
intro 16522
gen 16523
mp 121 1676 16524
intro 16525
dne 16526
mp 16382 1676 16527
intro 16528
gen 16529
mp 136 1676 16530
intro 16531
dne 16532
intro 16533
intro 16534
gen 16535
gen 16536
gen 16537
gen 16538
mp 150 16377 16539
intro 16540
= 5218 17
spec 2467 8 1676
+ 272 18
= 16544 1
= 16544 13
= 1 7699
subst 16547 5237 117 1676 7821
refl 117
law 16549
subst 12063 117 5237 16548 16550
+ 1 15458
+ 7699 5
= 1 16553
= 16553 1
+ 8001 5
= 16556 1
+ 5 9073
spec 32 132 10558
+ 17 552
= 16560 25
spec 5164 1 5165
refl 5219
law 16563
subst 16561 133 9073 16562 16564
+ 8001 1
+ 17 1334
= 16566 16567
spec 10201 132 10202
spec 16568 1 16569
subst 16557 5219 16558 16565 16570
subst 16557 16558 16552 16559 16571
= 16553 13
spec 5164 5 5165
refl 5238
law 16575
subst 16573 5237 15458 16574 16576
subst 16555 16061 16552 16572 16577
subst 16554 5238 16552 16578 16576
+ 132 13
+ 272 10252
= 16581 1
+ 5 7699
= 16583 8
refl 16445
law 16585
subst 16584 5237 15458 16574 16586
spec 5176 1 5177
spec 10699 5 16588
subst 16582 16445 16552 16587 16589
= 16544 1334
refl 5218
law 16592
subst 16591 8 13 10500 16593
subst 16545 16580 16552 16590 16594
subst 16545 16552 5238 16579 16595
subst 16546 5237 117 16551 16596
subst 16545 118 17 16119 16597
mp 16542 16543 16598
intro 16599
mp 2469 1676 16600
intro 16601
gen 16602
mp 121 1676 16603
intro 16604
dne 16605
mp 1319 1676 16606
intro 16607
gen 16608
mp 121 1676 16609
intro 16610
dne 16611
intro 16612
intro 16613
gen 16614
gen 16615
gen 16616
mp 131 16541 16617
intro 16618
= 12836 1
spec 111 0 1676
= 4910 1
subst 16622 5 1 1676 12840
mp 16620 16621 16623
intro 16624
intro 16625
gen 16626
gen 16627
mp 116 16619 16628
intro 16629
= 12861 198
spec 105 51 1676
= 1 6
subst 16633 198 309 12880 15855
subst 12865 309 198 16634 12863
mp 16631 16632 16635
intro 16636
gen 16637
mp 108 16630 16638
intro 16639
spec 100 1 1676
spec 3 1 1676
mp 3 16641 16642
intro 16643
gen 16644
mp 103 16640 16645
intro 16646
= 12866 1
spec 95 0 1676
mp 16648 16649 12870
intro 16650
gen 16651
mp 98 16647 16652
intro 16653
spec 90 1 1676
mp 56 16655 10833
intro 16656
gen 16657
mp 93 16654 16658
intro 16659
* 69 198
* 17 226
= 16661 16662
imp 84 16663
all 16664
* 59 0
* 1 0
* 5 16667
= 16666 16668
ind 84
* 69 0
= 16671 1
* 5 0
= 1959 70
= 1 16673
mul0 1
law 16676
refl 16667
law 16678
subst 16675 16667 0 16677 16679
refl 16673
law 16681
subst 16674 0 16667 16680 16682
= 1 1959
mul0 5
law 16685
subst 16684 16673 0 16686 16682
subst 1936 16673 16668 16683 16687
mul0 59
law 16689
subst 16672 0 16668 16688 16690
mp 16669 16670 16691
* 426 6
= 16693 1
+ 82 69
* 426 5
+ 16696 426
= 16697 1
+ 83 69
+ 13528 426
= 16700 1
+ 59 5
* 17 16702
+ 69 17
* 117 16704
= 16705 331
= 1 15432
mulS 5 1
law 16708
refl 226
law 16710
subst 16707 226 16702 16709 16711
refl 16703
law 16713
subst 16706 16702 226 16712 16714
= 1 16705
+ 69 1
* 117 16717
+ 13528 331
= 16718 16719
spec 11115 59 11116
spec 16720 5 16721
subst 16716 16703 16699 16722 16714
subst 16701 16703 16662 16715 16723
= 16697 12619
refl 16695
law 16726
subst 16725 82 83 1676 16727
subst 16698 16699 16662 16724 16728
mulS 69 1
law 16730
subst 16694 16695 16662 16729 16731
intro 16732
gen 16733
mp 16665 16692 16734
gen 16735
gen 16736
mp 87 16660 16737
intro 16738
+ 117 17
* 16740 5
= 16741 1
* 1 18
* 5 16740
= 16744 1
+ 1369 64
+ 4250 3333
= 16747 1
+ 70 64
+ 153 3333
= 16750 1895
spec 66 1 1676
spec 65 5 16752
refl 16749
law 16754
subst 16751 64 59 16753 16755
= 16747 15512
spec 65 17 16752
refl 16746
law 16759
subst 16757 1369 70 16758 16760
subst 16748 16749 77 16756 16761
* 5 118
+ 4250 59
= 16763 16764
spec 73 17 10347
spec 16765 5 16766
subst 16745 16746 77 16762 16767
* 16740 1
* 1 16740
= 16769 16770
spec 66 18 1676
spec 16771 1 16772
subst 16742 16743 77 16768 16773
gen 16774
gen 16775
gen 16776
mp 81 16739 16777
intro 16778
* 17 15637
+ 69 225
= 16780 16781
imp 72 16782
all 16783
* 5 12866
+ 59 16673
= 16785 16786
ind 72
* 17 12836
= 16789 1
= 69 1
+ 59 0
+ 69 0
= 16793 16717
refl 16792
law 16795
subst 16794 0 16673 16687 16796
= 1 16793
add0 59
law 16799
subst 16798 16792 59 16800 16796
subst 16791 16792 16786 16797 16801
= 16789 70
refl 16785
law 16804
subst 16803 12866 1 12870 16805
subst 16790 59 16786 16802 16806
mp 16787 16788 16807
* 117 15652
= 16809 1
* 17 9
* 117 15650
= 16812 1
+ 68 17
* 117 18
+ 16815 117
= 16816 1
+ 71 17
+ 426 153
+ 16819 117
= 16820 1
+ 70 17
+ 69 16822
+ 153 117
+ 426 16824
+ 426 1
= 16825 16826
mulS 17 1
law 16828
subst 15353 225 16822 16829 15355
refl 16823
law 16831
subst 16827 16822 225 16830 16832
+ 16819 1
+ 426 1895
= 16834 16835
+ 4227 5
+ 16837 1
+ 4227 8
= 16838 16839
all 16840
spec 23 69 1676
spec 16841 70 16842
spec 16836 17 16843
subst 16821 16823 16781 16833 16844
= 16816 5184
refl 16814
law 16847
subst 16846 68 71 1676 16848
subst 16817 16818 16781 16845 16849
mulS 17 8
law 16851
subst 16813 16814 16781 16850 16852
= 16809 331
refl 16780
law 16855
subst 16854 15637 9 15655 16856
subst 16810 16811 16781 16853 16857
intro 16858
gen 16859
mp 16784 16808 16860
gen 16861
gen 16862
mp 75 16779 16863
intro 16864
= 226 14391
imp 65 16866
all 16867
= 16667 48
ind 65
= 16673 1
subst 1880 48 0 1878 1882
subst 16871 0 48 16872 16677
mp 16869 16870 16873
= 15432 1
= 16704 1
+ 64 5
* 6 17
= 1 16878
spec 62 1 1676
spec 61 5 16880
refl 14391
law 16882
subst 16879 14391 16877 16881 16883
= 16704 42
refl 16702
law 16886
subst 16885 59 64 1676 16887
subst 16876 16877 14391 16884 16888
subst 16875 16702 14391 16889 16709
intro 16890
gen 16891
mp 16868 16874 16892
gen 16893
mp 67 16865 16894
intro 16895
* 6 198
+ 226 198
= 16897 16898
imp 61 16899
all 16900
+ 16667 0
= 14514 16902
ind 61
= 14518 1
+ 16673 0
= 1 16906
add0 16667
law 16908
refl 16902
law 16910
subst 16907 16902 16667 16909 16911
subst 1936 16667 16902 16912 16680
subst 16905 0 16902 16913 14522
mp 16903 16904 16914
* 173 6
= 16916 1
+ 13089 173
= 16918 1
+ 60 6
+ 69 5
+ 16921 173
= 16922 1
+ 60 5
s 16924
+ 16921 17
s 16926
= 16927 1
+ 16702 1
s 16929
+ 16704 5
s 16931
= 16932 1
+ 16702 198
+ 16704 6
= 16935 15879
refl 16934
law 16937
subst 16936 16702 226 16712 16938
= 1 16935
addS 16702 1
law 16941
subst 16940 16934 16930 16942 16938
subst 16933 16934 16898 16939 16943
= 16927 198
+ 16921 1
+ 16717 5
= 16946 16947
+ 522 1
+ 16826 5
= 16949 16950
all 16951
spec 29 59 1676
spec 16952 1 16953
spec 16948 5 16954
refl 16925
law 16956
subst 16945 16924 16929 16955 16957
subst 16928 16930 16898 16944 16958
addS 60 5
law 16960
subst 16923 16925 16898 16959 16961
= 16918 15883
subst 16963 58 60 1676 14642
subst 16919 16920 16898 16962 16964
mulS 6 1
law 16966
subst 16917 14640 16898 16965 16967
intro 16968
gen 16969
mp 16901 16915 16970
gen 16971
mp 63 16896 16972
intro 16973
* 51 198
= 16975 198
imp 56 16976
all 16977
* 51 0
= 16979 0
ind 56
mul0 51
law 16982
mp 16980 16981 16983
* 51 6
= 16985 1
+ 55 51
+ 238 51
= 16988 1
+ 55 0
s 16990
+ 238 0
s 16992
= 16993 1
s 55
= 239 198
refl 16995
law 16997
subst 16996 55 1 1676 16998
= 16993 198
add0 55
law 17001
refl 16991
law 17003
subst 17000 16990 55 17002 17004
subst 16994 16995 198 16999 17005
addS 55 0
law 17007
subst 16989 16991 198 17006 17008
mulS 51 1
law 17010
subst 16986 16987 198 17009 17011
intro 17012
gen 17013
mp 16978 16984 17014
mp 57 16974 17015
intro 17016
= 10294 1
+ 16667 1
+ 16673 5
= 17020 1
= 17020 13
refl 17019
law 17023
subst 17022 16667 0 16677 17024
subst 17021 2 1 16642 17025
mulS 1 0
law 17027
subst 17018 17019 1 17026 17028
gen 17029
mp 54 17017 17030
intro 17031
* 0 198
= 17033 0
imp 49 17034
all 17035
* 0 0
= 17037 0
ind 49
mul0 0
law 17040
mp 17038 17039 17041
* 0 6
= 17043 1
+ 48 0
+ 1879 0
= 17046 1
add0 48
law 17048
subst 17047 48 0 1676 17049
mulS 0 1
law 17051
subst 17044 17045 0 17050 17052
intro 17053
gen 17054
mp 17036 17042 17055
mp 50 17032 17056
intro 17057
= 118 25
imp 17059 5722
= 133 8
imp 17061 2136
all 17062
spec 40 17 1676
spec 17063 5 17064
spec 17060 1 17065
= 140 1
= 15936 1
spec 14 5 12862
subst 17068 13 8 17069 1676
subst 17067 42 8 17070 15972
mp 36 17066 17071
intro 17072
gen 17073
gen 17074
gen 17075
mp 47 17058 17076
intro 17077
+ 17 198
= 17079 15637
imp 17080 37
imp 38 17081
all 17082
= 12836 12866
imp 17084 109
ind 38
subst 16622 12866 1 12870 1676
subst 1816 12836 1 17087 15895
intro 17088
mp 17085 17086 17089
= 15931 9
inj 25 8
law 17092
+ 117 6
= 17094 1
subst 17095 15637 9 15655 1676
= 1 17094
addS 17 1
law 17098
refl 17079
law 17100
subst 17097 17079 15931 17099 17101
subst 15934 17079 9 17096 17102
mp 17091 17093 17103
mp 36 1676 17104
intro 17105
intro 17106
gen 17107
mp 17083 17090 17108
gen 17109
gen 17110
mp 41 17078 17111
intro 17112
+ 117 18
= 17114 1
+ 16740 5
= 17116 1
+ 10252 1
+ 17 117
+ 17119 1
= 17120 10966
spec 10201 17 10202
spec 17121 1 17122
= 17116 13
spec 5185 5 5186
refl 19
law 17126
subst 17124 18 10252 17125 17127
subst 17117 17118 31 17123 17128
= 1 17116
+ 16740 1
= 17131 10965
spec 5240 5 5241
spec 17132 1 17133
subst 17130 19 20 17134 17127
subst 17115 19 31 17129 17135
gen 17136
gen 17137
gen 17138
mp 35 17113 17139
intro 17140
+ 17 13
+ 140 17
= 1 17143
spec 5240 1 5241
spec 10200 5 17145
refl 26
law 17147
subst 17144 26 17142 17146 17148
= 17114 118
refl 20
law 17151
subst 17150 8 13 10500 17152
subst 17115 17142 26 17149 17153
subst 17117 20 26 17154 17134
gen 17155
gen 17156
gen 17157
mp 30 17141 17158
intro 17159
+ 18 198
+ 17 15637
= 17161 17162
imp 21 17163
all 17164
+ 8 0
+ 5 12866
= 17166 17167
ind 21
+ 18 0
= 17170 1
= 18 25
= 1 12836
refl 12866
law 17174
subst 17173 12866 1 12870 17175
refl 8
law 17177
subst 17172 1 12866 17176 17178
add0 8
law 17180
subst 17171 8 17167 17179 17181
mp 17168 17169 17182
+ 16740 6
= 17184 1
s 19
s 17116
= 17187 1
s 20
s 17114
= 17190 1
+ 17 9
+ 117 15650
= 17193 118
refl 17192
law 17195
subst 17194 9 15637 15658 17196
= 1 17193
addS 17 8
law 17199
subst 17198 17192 17189 17200 17196
subst 17191 17192 17162 17197 17201
= 17187 198
refl 17186
law 17204
subst 17203 19 20 1676 17205
subst 17188 17189 17162 17202 17206
addS 18 1
law 17208
subst 17185 17186 17162 17207 17209
intro 17210
gen 17211
mp 17165 17183 17212
gen 17213
gen 17214
mp 24 17160 17215
intro 17216
= 15637 12808
imp 14 17218
all 17219
= 12866 2
ind 14
+ 0 5
= 1 17223
refl 2
law 17225
subst 17224 2 1 16642 17226
subst 16620 1 2 17227 12870
mp 17221 17222 17228
s 13
= 1 12811
spec 11 1 1676
spec 10 5 17232
subst 17231 12808 17230 17233 12882
= 15650 198
refl 9
law 17236
subst 17235 8 13 1676 17237
subst 15651 17230 12808 17234 17238
subst 15891 9 12808 17239 15655
intro 17240
gen 17241
mp 17220 17229 17242
gen 17243
mp 16 17217 17244
intro 17245
+ 6 198
s 15637
= 17247 17248
imp 10 17249
all 17250
+ 198 0
= 17252 12867
ind 10
+ 6 0
= 17255 1
subst 15836 1 12866 17176 15855
add0 198
law 17258
subst 17256 198 12867 17257 17259
mp 17253 17254 17260
+ 173 6
= 17262 1
s 7
s 12814
= 17265 1
s 9
s 15650
= 17268 198
refl 17267
law 17270
subst 17269 9 15637 15658 17271
= 17265 198
refl 17264
law 17274
subst 17273 7 9 1676 17275
subst 17266 17267 17248 17272 17276
addS 6 1
law 17278
subst 17263 17264 17248 17277 17279
intro 17280
gen 17281
mp 17251 17261 17282
gen 17283
mp 12 17246 17284
intro 17285
+ 0 198
= 17287 198
imp 3 17288
all 17289
+ 0 0
= 17291 0
ind 3
add0 0
law 17294
mp 17292 17293 17295
+ 0 6
= 17297 1
s 2
s 17223
= 17300 198
refl 17299
law 17302
subst 17301 2 1 1676 17303
addS 0 1
law 17305
subst 17298 17299 198 17304 17306
intro 17307
gen 17308
mp 17290 17296 17309
mp 4 17286 17310"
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 7 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0)))) :=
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
