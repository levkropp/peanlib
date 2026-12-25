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
  peanis_table% "v n6
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
v n4
= 12 3
imp 13 10
s 4
+ 15 1
v n1
* 4 17
s 18
= 16 19
imp 20 6
all 21
imp 22 6
v n2
* 1 19
+ 25 4
= 24 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 23 31
imp 32 6
s 24
+ 34 1
= 35 0
imp 36 6
all 37
imp 38 6
s 17
+ 40 1
v n3
* 34 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
* 1 44
+ 49 17
= 12 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
v n11
* 17 58
s 59
+ 60 1
s 34
* 62 42
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 12 70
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
s 12
* 84 17
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 1 86
+ 91 42
= 24 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 81 100
imp 101 6
imp 102 6
imp 33 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
* 1 12
v n5
= 112 113
imp 114 6
imp 111 115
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
= 126 12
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
imp 11 140
imp 141 6
imp 142 6
all 143
imp 144 6
= 24 3
imp 9 146
imp 13 146
v n8
= 35 149
imp 150 6
all 151
imp 152 6
imp 153 78
all 154
all 155
s 0
* 157 17
s 158
= 83 159
imp 160 6
all 161
imp 162 6
* 1 159
+ 164 42
= 24 165
imp 166 6
all 167
imp 168 6
imp 169 6
imp 163 170
imp 171 6
imp 172 6
imp 156 173
imp 174 6
imp 175 6
imp 33 176
imp 177 6
imp 178 6
all 179
imp 180 6
imp 181 6
all 182
imp 183 6
* 1 17
= 185 113
imp 186 6
imp 184 187
imp 188 6
imp 189 6
all 190
imp 191 6
= 126 17
imp 193 6
all 194
imp 195 6
imp 196 6
imp 125 197
imp 124 198
imp 199 6
imp 192 200
imp 201 6
imp 202 6
imp 148 203
imp 204 6
imp 205 6
imp 147 206
imp 207 6
imp 208 6
all 209
imp 210 6
v n9
* 17 212
s 213
+ 214 1
= 215 64
imp 216 6
all 217
imp 218 6
+ 69 213
= 12 220
imp 221 6
all 222
imp 223 6
imp 224 6
imp 219 225
imp 226 6
imp 57 227
imp 39 228
all 229
all 230
imp 231 100
imp 232 6
imp 233 6
imp 33 234
imp 235 6
imp 236 6
all 237
imp 238 6
imp 239 6
all 240
imp 241 6
* 24 1
= 243 42
imp 242 244
imp 211 245
imp 145 246
all 247
all 248
all 249
all 250
all 251"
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
imp 1538 1585
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 1598
imp 1630 89
imp 1631 89
imp 1507 1632
imp 1633 89
imp 1634 89
imp 1505 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1073 1227
imp 1641 89
imp 1642 89
imp 247 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1504 191
imp 1506 191
imp 755 1524
all 1654
all 1655
imp 1656 849
imp 1657 89
imp 1658 89
imp 247 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 1178 267
imp 1668 89
imp 1667 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
= 1551 17
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1550 1679
imp 1549 1680
imp 1681 89
imp 1674 1682
imp 1683 89
imp 1684 89
imp 1653 1685
imp 1686 89
imp 1687 89
imp 1652 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 485
imp 1651 1694
imp 1640 1695
all 1696
all 1697
all 1698
all 1699
all 1700
= 148 1
* 1 127
= 1703 267
imp 1704 89
imp 1667 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
= 1551 127
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1550 1715
imp 1549 1716
imp 1717 89
imp 1710 1718
imp 1719 89
imp 1720 89
imp 1653 1721
imp 1722 89
imp 1723 89
imp 1652 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1504 1053
imp 1506 1053
imp 1130 1524
all 1732
all 1733
imp 1734 1166
imp 1735 89
imp 1736 89
imp 247 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 1585
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 1598
imp 1751 89
imp 1752 89
imp 1731 1753
imp 1754 89
imp 1755 89
imp 1730 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
+ 591 1
= 1762 51
imp 1763 89
all 1764
imp 1765 89
imp 1766 1125
= 267 0
imp 1768 1125
v n12
* 5 1770
s 1771
+ 1772 1
= 1773 273
imp 1774 89
all 1775
imp 1776 89
+ 278 1771
= 127 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1777 1783
imp 1784 89
imp 266 1785
imp 1395 1786
all 1787
all 1788
imp 1789 1415
imp 1790 89
imp 1791 89
imp 247 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 64 584
imp 1801 89
imp 1800 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 232 591
imp 1808 89
all 1809
imp 1810 89
imp 1768 89
* 591 1
= 1813 5
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1811 1819
imp 1820 89
imp 1807 1821
imp 1822 89
imp 1823 89
imp 1769 1824
imp 1825 89
imp 1826 89
imp 1767 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1373 1227
imp 1833 89
imp 1834 89
imp 247 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1766 191
imp 1768 191
imp 755 1786
all 1846
all 1847
imp 1848 849
imp 1849 89
imp 1850 89
imp 247 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
= 1178 584
imp 1860 89
imp 1859 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
= 1813 17
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1812 1871
imp 1811 1872
imp 1873 89
imp 1866 1874
imp 1875 89
imp 1876 89
imp 1845 1877
imp 1878 89
imp 1879 89
imp 1844 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 566
imp 1843 1886
imp 1832 1887
+ 762 1
= 1889 51
imp 1890 89
all 1891
imp 1892 89
imp 1893 1506
= 584 0
imp 1895 1506
= 169 1131
imp 1897 89
all 1898
imp 1899 89
v n13
* 5 1901
s 1902
+ 1903 1
= 1904 273
imp 1905 89
all 1906
imp 1907 89
+ 278 1902
= 127 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 266 1916
imp 1900 1917
all 1918
all 1919
s 762
* 1921 5
s 1922
= 737 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 112
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
= 64 591
imp 1949 89
imp 1948 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
= 232 762
imp 1956 89
all 1957
imp 1958 89
imp 1895 89
* 762 1
= 1961 5
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1959 1967
imp 1968 89
imp 1955 1969
imp 1970 89
imp 1971 89
imp 1896 1972
imp 1973 89
imp 1974 89
imp 1894 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1734 1341
imp 1981 89
imp 1982 89
imp 247 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1893 191
imp 1895 191
imp 755 1917
all 1994
all 1995
imp 1996 849
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 1178 591
imp 2008 89
imp 2007 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 1961 17
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 1960 2019
imp 1959 2020
imp 2021 89
imp 2014 2022
imp 2023 89
imp 2024 89
imp 1993 2025
imp 2026 89
imp 2027 89
imp 1992 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 437
imp 1991 2034
imp 1980 2035
all 2036
+ 795 1
= 2038 51
imp 2039 89
all 2040
imp 2041 89
imp 2042 1125
= 591 0
imp 2044 1125
v n14
* 5 2046
s 2047
+ 2048 1
= 2049 273
imp 2050 89
all 2051
imp 2052 89
+ 278 2047
= 127 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 266 2061
imp 1395 2062
all 2063
all 2064
imp 2065 1415
imp 2066 89
imp 2067 89
imp 247 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
= 64 762
imp 2077 89
imp 2076 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
= 232 795
imp 2084 89
all 2085
imp 2086 89
imp 2044 89
* 795 1
= 2089 5
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2087 2095
imp 2096 89
imp 2083 2097
imp 2098 89
imp 2099 89
imp 2045 2100
imp 2101 89
imp 2102 89
imp 2043 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 983 1786
all 2109
all 2110
imp 2111 1227
imp 2112 89
imp 2113 89
imp 247 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2042 191
imp 2044 191
imp 755 2062
all 2125
all 2126
imp 2127 849
imp 2128 89
imp 2129 89
imp 247 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
= 1178 762
imp 2139 89
imp 2138 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
= 2089 17
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2088 2150
imp 2087 2151
imp 2152 89
imp 2145 2153
imp 2154 89
imp 2155 89
imp 2124 2156
imp 2157 89
imp 2158 89
imp 2123 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
= 59 584
imp 2164 2165
imp 2122 2166
imp 2108 2167
all 2168
all 2169
+ 1131 1
= 2171 51
imp 2172 89
all 2173
imp 2174 89
imp 2175 1125
v n15
* 5 2177
s 2178
+ 2179 1
= 2180 273
imp 2181 89
all 2182
imp 2183 89
+ 278 2178
= 127 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 266 2192
imp 1395 2193
all 2194
all 2195
imp 2196 1415
imp 2197 89
imp 2198 89
imp 247 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 1585
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
= 232 1131
imp 2213 89
all 2214
imp 2215 89
* 1131 1
= 2217 5
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 1550 2222
imp 2216 2223
imp 2224 89
imp 2212 2225
imp 2226 89
imp 2227 89
imp 1507 2228
imp 2229 89
imp 2230 89
imp 2176 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 983 1917
all 2237
all 2238
imp 2239 1227
imp 2240 89
imp 2241 89
imp 247 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2175 191
imp 755 2193
all 2252
all 2253
imp 2254 849
imp 2255 89
imp 2256 89
imp 247 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 1669
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
= 2217 17
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 1550 2275
imp 2216 2276
imp 2277 89
imp 2270 2278
imp 2279 89
imp 2280 89
imp 1653 2281
imp 2282 89
imp 2283 89
imp 2251 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 485
imp 2250 2290
imp 2236 2291
all 2292
all 2293
all 2294
hyp
spec 1700 127 2296
spec 2295 112 2297
spec 2170 5 2298
spec 2037 1 2299
spec 1888 17 2300
mp 1761 2301 2296
mp 1278 2302 2296
mp 1729 2303 2296
= 326 1030
spec 66 17 2296
spec 2305 1 2306
subst 1702 1178 112 2304 2307
intro 2308
intro 2309
intro 2310
gen 2311
gen 2312
gen 2313
gen 2314
gen 2315
intro 2316
= 69 127
= 1030 584
imp 2319 89
imp 1859 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
= 1813 112
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 1812 2330
imp 1811 2331
imp 2332 89
imp 2325 2333
imp 2334 89
imp 2335 89
imp 1845 2336
imp 2337 89
imp 2338 89
imp 1844 2339
imp 2340 89
imp 2341 89
all 2342
= 421 267
* 127 112
= 2345 1
+ 861 1
= 2347 1401
imp 2348 89
all 2349
imp 2350 89
+ 1406 584
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 89
imp 1527 2360
imp 2361 89
imp 2362 89
imp 247 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 1766 1506
imp 1768 1506
imp 1900 1786
all 2374
all 2375
imp 2376 1937
imp 2377 89
imp 2378 89
imp 247 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 1861
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 1874
imp 2393 89
imp 2394 89
imp 2373 2395
imp 2396 89
imp 2397 89
imp 2372 2398
imp 2399 89
imp 1893 1768
imp 1895 1768
= 169 1508
imp 2403 89
all 2404
imp 2405 89
imp 2406 1917
all 2407
all 2408
s 795
* 2410 5
s 2411
= 737 2412
imp 2413 89
all 2414
imp 2415 89
* 1 2412
+ 2417 112
= 17 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2416 2423
imp 2424 89
imp 2425 89
imp 2409 2426
imp 2427 89
imp 2428 89
imp 247 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
= 1030 591
imp 2438 89
imp 2437 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
= 1961 112
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 1960 2449
imp 1959 2450
imp 2451 89
imp 2444 2452
imp 2453 89
imp 2454 89
imp 2402 2455
imp 2456 89
imp 2457 89
imp 2401 2458
imp 2459 89
imp 2387 1860
imp 2460 2461
imp 2042 1895
imp 2044 1895
= 169 1770
imp 2465 89
all 2466
imp 2467 89
imp 2468 2062
all 2469
all 2470
s 1131
* 2472 5
s 2473
= 737 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 112
= 17 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
imp 2487 89
imp 2471 2488
imp 2489 89
imp 2490 89
imp 247 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 2140
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 2153
imp 2505 89
imp 2506 89
imp 2464 2507
imp 2508 89
imp 2509 89
imp 2463 2510
imp 2511 89
imp 2437 1949
imp 2512 2513
all 2514
imp 2175 1053
= 762 0
imp 2517 1053
imp 1130 2193
all 2519
all 2520
imp 2521 1166
imp 2522 89
imp 2523 89
imp 247 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
= 1178 795
imp 2533 89
imp 2532 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2517 89
imp 2540 2275
imp 2216 2541
imp 2542 89
imp 2539 2543
imp 2544 89
imp 2545 89
imp 2518 2546
imp 2547 89
imp 2548 89
imp 2516 2549
imp 2550 89
imp 983 2062
all 2552
all 2553
imp 2554 1018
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
imp 2565 2077
imp 2551 2566
all 2567
all 2568
+ 1508 1
= 2570 51
imp 2571 89
all 2572
imp 2573 89
imp 2574 1053
v n16
* 5 2576
s 2577
+ 2578 1
= 2579 273
imp 2580 89
all 2581
imp 2582 89
+ 278 2577
= 127 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 266 2591
imp 1130 2592
all 2593
all 2594
imp 2595 1166
imp 2596 89
imp 2597 89
imp 247 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 1180
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
= 232 1508
imp 2612 89
all 2613
imp 2614 89
* 1508 1
= 2616 17
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 1190 2621
imp 2615 2622
imp 2623 89
imp 2611 2624
imp 2625 89
imp 2626 89
imp 1126 2627
imp 2628 89
imp 2629 89
imp 2575 2630
imp 2631 89
imp 983 2193
all 2633
all 2634
imp 2635 1018
imp 2636 89
imp 2637 89
imp 247 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 1085
imp 2632 2647
all 2648
all 2649
all 2650
spec 1250 584 2296
spec 2651 267 2652
spec 2569 127 2653
spec 2515 5 2654
spec 2462 112 2655
mp 2400 2656 2296
mp 2371 2657 2296
= 2345 1097
= 1 17
imp 1893 1051
imp 1895 1051
imp 2239 1018
imp 2663 89
imp 2664 89
imp 247 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 1950
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 1969
imp 2679 89
imp 2680 89
imp 2662 2681
imp 2682 89
imp 2683 89
imp 2661 2684
imp 2685 89
imp 2686 1616
imp 2460 2687
= 1703 762
imp 2689 89
imp 2499 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 2089 127
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2088 2700
imp 2087 2701
imp 2702 89
imp 2695 2703
imp 2704 89
imp 2705 89
imp 2464 2706
imp 2707 89
imp 2708 89
imp 2463 2709
imp 2710 89
imp 2042 1051
imp 2044 1051
imp 2565 2078
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 2097
imp 2719 89
imp 2720 89
imp 2713 2721
imp 2722 89
imp 2723 89
imp 2712 2724
imp 2725 89
= 112 1
imp 2726 2727
imp 2711 2728
all 2729
imp 2175 2044
imp 2517 2044
= 169 1901
imp 2733 89
all 2734
imp 2735 89
imp 2736 2193
all 2737
all 2738
s 1508
* 2740 5
s 2741
= 737 2742
imp 2743 89
all 2744
imp 2745 89
* 1 2742
+ 2747 112
= 17 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
imp 2755 89
imp 2739 2756
imp 2757 89
imp 2758 89
imp 247 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
= 1030 795
imp 2768 89
imp 2767 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 2217 112
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2540 2779
imp 2216 2780
imp 2781 89
imp 2774 2782
imp 2783 89
imp 2784 89
imp 2732 2785
imp 2786 89
imp 2787 89
imp 2731 2788
imp 2789 89
imp 2175 1051
imp 2517 1051
= 64 795
imp 2793 89
imp 2646 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2540 2222
imp 2216 2800
imp 2801 89
imp 2799 2802
imp 2803 89
imp 2804 89
imp 2792 2805
imp 2806 89
imp 2807 89
imp 2791 2808
imp 2809 89
imp 2810 1616
imp 2790 2811
all 2812
all 2813
imp 2574 1125
= 795 0
imp 2816 1125
imp 1395 2592
all 2818
all 2819
imp 2820 1415
imp 2821 89
imp 2822 89
imp 247 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
= 1030 1131
imp 2832 89
imp 2831 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2816 89
= 2616 112
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2839 2844
imp 2615 2845
imp 2846 89
imp 2838 2847
imp 2848 89
imp 2849 89
imp 2817 2850
imp 2851 89
imp 2852 89
imp 2815 2853
imp 2854 89
imp 2574 1051
imp 2816 1051
imp 983 2592
all 2858
all 2859
imp 2860 1018
imp 2861 89
imp 2862 89
imp 247 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 64 1131
imp 2872 89
imp 2871 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 2616 5
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2839 2883
imp 2615 2884
imp 2885 89
imp 2878 2886
imp 2887 89
imp 2888 89
imp 2857 2889
imp 2890 89
imp 2891 89
imp 2856 2892
imp 2893 89
imp 2894 1616
imp 2855 2895
all 2896
all 2897
all 2898
+ 1770 1
= 2900 51
imp 2901 89
all 2902
imp 2903 89
imp 2904 1125
v n17
* 5 2906
s 2907
+ 2908 1
= 2909 273
imp 2910 89
all 2911
imp 2912 89
+ 278 2907
= 127 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 266 2921
imp 1395 2922
all 2923
all 2924
imp 2925 1415
imp 2926 89
imp 2927 89
imp 247 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 1540
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
= 232 1770
imp 2942 89
all 2943
imp 2944 89
* 1770 1
= 2946 112
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 1550 2951
imp 2945 2952
imp 2953 89
imp 2941 2954
imp 2955 89
imp 2956 89
imp 1507 2957
imp 2958 89
imp 2959 89
imp 2905 2960
imp 2961 89
imp 2904 1051
imp 983 2922
all 2964
all 2965
imp 2966 1018
imp 2967 89
imp 2968 89
imp 247 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 1585
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
= 2946 5
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 1550 2987
imp 2945 2988
imp 2989 89
imp 2982 2990
imp 2991 89
imp 2992 89
imp 1569 2993
imp 2994 89
imp 2995 89
imp 2963 2996
imp 2997 89
imp 2998 1616
imp 2962 2999
all 3000
all 3001
all 3002
all 3003
spec 1623 584 2296
spec 3004 267 3005
spec 2899 127 3006
spec 2814 5 3007
spec 2730 1 3008
spec 2688 17 3009
mp 2400 3010 2296
mp 2341 3011 2296
refl 5
law 3013
subst 2660 5 17 3012 3014
refl 421
law 3016
subst 2659 17 5 3015 3017
subst 2346 148 267 2658 3018
mp 2344 2296 3019
intro 3020
gen 3021
mp 2343 2296 3022
intro 3023
dne 3024
mp 2318 2296 3025
intro 3026
gen 3027
mp 1639 2296 3028
intro 3029
dne 3030
intro 3031
intro 3032
intro 3033
gen 3034
gen 3035
gen 3036
gen 3037
gen 3038
mp 1701 2317 3039
intro 3040
imp 1538 89
all 3042
imp 1859 89
all 3044
imp 3045 89
spec 907 267 2296
spec 3046 112 3047
spec 198 1 2296
= 0 1
imp 3050 89
imp 317 3051
spec 189 0 2296
spec 3052 1 3053
= 1703 584
imp 3055 89
imp 2387 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
= 1813 127
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 1812 3066
imp 1811 3067
imp 3068 89
imp 3061 3069
imp 3070 89
imp 3071 89
imp 2373 3072
imp 3073 89
imp 3074 89
imp 2372 3075
imp 3076 89
* 1 267
= 3078 591
imp 3079 89
imp 2437 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
= 1961 267
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 1960 3090
imp 1959 3091
imp 3092 89
imp 3085 3093
imp 3094 89
imp 3095 89
imp 2402 3096
imp 3097 89
imp 3098 89
imp 2401 3099
imp 3100 89
imp 2387 317
imp 3101 3102
imp 2437 317
imp 2512 3104
all 3105
imp 2565 317
imp 2551 3107
all 3108
all 3109
imp 2646 317
imp 2632 3111
all 3112
all 3113
all 3114
spec 1213 584 2296
spec 3115 267 3116
spec 3110 127 3117
spec 3106 112 3118
spec 3103 1 3119
mp 3077 3120 2296
mp 1538 3121 2296
mp 317 3054 3122
= 1 5
refl 1
law 3125
subst 3124 1 0 2296 3126
mp 3050 3123 3127
intro 3128
mp 192 3049 3129
= 127 17
* 127 193
= 3132 220
* 267 193
* 112 193
= 3134 3135
= 267 112
imp 3136 3137
* 584 193
= 3139 221
= 584 5
imp 3140 3141
all 3142
spec 229 127 2296
spec 3143 17 3144
spec 3138 1 3145
= 1191 326
* 267 17
= 3148 1
* 5 127
* 17 267
= 3151 1
= 591 1
* 5 17
= 1 421
spec 2305 5 2306
refl 69
law 3157
subst 3155 69 3154 3156 3158
* 17 112
= 1 3160
imp 1130 1786
all 3162
all 3163
imp 3164 1341
imp 3165 89
imp 3166 89
imp 247 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 1893 1125
imp 1895 1125
imp 1395 1917
all 3178
all 3179
imp 3180 1415
imp 3181 89
imp 3182 89
imp 247 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 2439
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 2452
imp 3197 89
imp 3198 89
imp 3177 3199
imp 3200 89
imp 3201 89
imp 3176 3202
imp 3203 89
imp 2042 1506
imp 2044 1506
imp 1900 2062
all 3207
all 3208
imp 3209 1937
imp 3210 89
imp 3211 89
imp 247 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 2690
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 2703
imp 3226 89
imp 3227 89
imp 3206 3228
imp 3229 89
imp 3230 89
imp 3205 3231
imp 3232 89
imp 3191 2438
imp 3233 3234
imp 2175 1768
imp 2517 1768
imp 2406 2193
all 3238
all 3239
imp 3240 2426
imp 3241 89
imp 3242 89
imp 247 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 2534
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 2543
imp 3257 89
imp 3258 89
imp 3237 3259
imp 3260 89
imp 3261 89
imp 3236 3262
imp 3263 89
imp 3220 2077
imp 3264 3265
all 3266
imp 2816 1053
= 1178 1131
imp 3269 89
imp 2606 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 2839 2621
imp 2615 3276
imp 3277 89
imp 3275 3278
imp 3279 89
imp 3280 89
imp 3268 3281
imp 3282 89
imp 3283 89
imp 2575 3284
imp 3285 89
imp 2646 2793
imp 3286 3287
all 3288
all 3289
imp 2904 1053
imp 1130 2922
all 3292
all 3293
imp 3294 1166
imp 3295 89
imp 3296 89
imp 247 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 1180
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
= 2946 17
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 1190 3315
imp 2945 3316
imp 3317 89
imp 3310 3318
imp 3319 89
imp 3320 89
imp 1126 3321
imp 3322 89
imp 3323 89
imp 3291 3324
imp 3325 89
imp 2871 1085
imp 3326 3327
all 3328
all 3329
all 3330
spec 1250 591 2296
spec 3331 584 3332
spec 3290 112 3333
spec 3267 17 3334
spec 3235 5 3335
mp 3204 3336 2296
imp 583 1917
all 3338
all 3339
+ 635 1
* 371 5
s 3342
= 3341 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 267
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 89
imp 3340 3357
imp 3358 89
imp 3359 89
imp 247 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
* 1 584
= 3369 762
imp 3370 89
imp 2499 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
= 2089 584
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 2088 3381
imp 2087 3382
imp 3383 89
imp 3376 3384
imp 3385 89
imp 3386 89
imp 2464 3387
imp 3388 89
imp 3389 89
imp 2463 3390
imp 3391 89
imp 3220 2078
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 2097
imp 3398 89
imp 3399 89
imp 3206 3400
imp 3401 89
imp 3402 89
imp 3205 3403
imp 3404 89
= 584 127
imp 3405 3406
imp 3392 3407
* 1 591
= 3409 795
imp 3410 89
imp 2767 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 2217 591
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 2540 3421
imp 2216 3422
imp 3423 89
imp 3416 3424
imp 3425 89
imp 3426 89
imp 2732 3427
imp 3428 89
imp 3429 89
imp 2731 3430
imp 3431 89
= 591 5
imp 2810 3433
imp 3432 3434
all 3435
imp 2574 2517
imp 2816 2517
= 169 2046
imp 3439 89
all 3440
imp 3441 89
imp 3442 2592
all 3443
all 3444
s 1770
* 3446 5
s 3447
= 737 3448
imp 3449 89
all 3450
imp 3451 89
* 1 3448
+ 3453 112
= 17 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3452 3459
imp 3460 89
imp 3461 89
imp 3445 3462
imp 3463 89
imp 3464 89
imp 247 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 2833
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 2847
imp 3479 89
imp 3480 89
imp 3438 3481
imp 3482 89
imp 3483 89
imp 3437 3484
imp 3485 89
= 762 5
imp 2894 3487
imp 3486 3488
all 3489
all 3490
= 1131 0
imp 3492 1125
= 1030 1508
imp 3494 89
imp 2936 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3492 89
imp 3501 2951
imp 2945 3502
imp 3503 89
imp 3500 3504
imp 3505 89
imp 3506 89
imp 3493 3507
imp 3508 89
imp 3509 89
imp 2905 3510
imp 3511 89
imp 3492 1051
= 64 1508
imp 3514 89
imp 2977 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3501 2987
imp 2945 3521
imp 3522 89
imp 3520 3523
imp 3524 89
imp 3525 89
imp 3513 3526
imp 3527 89
imp 3528 89
imp 2963 3529
imp 3530 89
imp 3531 1607
imp 3512 3532
all 3533
all 3534
all 3535
+ 1901 1
= 3537 51
imp 3538 89
all 3539
imp 3540 89
imp 3541 1125
v n18
* 5 3543
s 3544
+ 3545 1
= 3546 273
imp 3547 89
all 3548
imp 3549 89
+ 278 3544
= 127 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 266 3558
imp 1395 3559
all 3560
all 3561
imp 3562 1415
imp 3563 89
imp 3564 89
imp 247 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 1540
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
= 232 1901
imp 3579 89
all 3580
imp 3581 89
* 1901 1
= 3583 112
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 1550 3588
imp 3582 3589
imp 3590 89
imp 3578 3591
imp 3592 89
imp 3593 89
imp 1507 3594
imp 3595 89
imp 3596 89
imp 3542 3597
imp 3598 89
imp 3541 1051
imp 983 3559
all 3601
all 3602
imp 3603 1018
imp 3604 89
imp 3605 89
imp 247 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 1585
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
= 3583 5
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 1550 3624
imp 3582 3625
imp 3626 89
imp 3619 3627
imp 3628 89
imp 3629 89
imp 1569 3630
imp 3631 89
imp 3632 89
imp 3600 3633
imp 3634 89
imp 3635 1607
imp 3599 3636
all 3637
all 3638
all 3639
all 3640
spec 1614 591 2296
spec 3641 584 3642
spec 3536 267 3643
spec 3491 127 3644
spec 3436 112 3645
spec 3408 17 3646
mp 3101 3647 2296
mp 3204 3648 2296
subst 3368 267 112 3649 2296
mp 3175 3337 3650
refl 3154
law 3652
subst 3161 3154 584 3651 3653
subst 3153 3154 69 3159 3654
= 634 1923
imp 3656 89
all 3657
imp 3658 89
+ 1928 127
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 3667 89
imp 2376 3668
imp 3669 89
imp 3670 89
imp 247 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 2437 3079
imp 3392 3680
imp 2767 2534
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 2543
imp 3687 89
imp 3688 89
imp 2732 3689
imp 3690 89
imp 3691 89
imp 2731 3692
imp 3693 89
imp 2499 2077
imp 3694 3695
all 3696
spec 3290 267 3333
spec 3697 127 3698
spec 3681 5 3699
mp 3101 3700 2296
mp 3679 3701 2296
subst 3152 584 69 3655 3702
= 1191 3078
spec 66 127 2296
spec 3704 5 3705
subst 3149 3150 69 3703 3706
subst 3147 5 193 2296 3707
mp 3133 3146 3708
mp 3131 2296 3709
intro 3710
gen 3711
mp 196 3130 3712
intro 3713
dne 3714
mp 1607 2296 3715
intro 3716
gen 3717
mp 3043 3048 3718
intro 3719
dne 3720
intro 3721
intro 3722
gen 3723
gen 3724
gen 3725
gen 3726
gen 3727
gen 3728
mp 1624 3041 3729
intro 3730
imp 1504 89
= 25 127
imp 3733 89
all 3734
imp 3735 89
= 1119 5
imp 3737 89
all 3738
imp 3739 89
= 8 267
imp 3741 89
all 3742
imp 3743 89
= 127 1
imp 3744 3745
imp 3740 3746
spec 214 112 2296
spec 3747 5 3748
imp 2165 89
all 3750
imp 3751 89
imp 1538 3752
all 3753
imp 3754 1432
imp 1432 3754
imp 3756 89
imp 3755 3757
imp 1583 1584
all 3759
imp 3164 1166
imp 3761 89
imp 3762 89
imp 247 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 1801
all 3772
= 59 591
imp 3774 89
all 3775
imp 3776 89
imp 2387 3777
all 3778
= 1119 112
imp 3780 89
all 3781
imp 3782 89
imp 3779 3783
imp 3783 3779
imp 3785 89
imp 3784 3786
imp 3787 89
imp 1818 3788
imp 3773 3789
imp 1812 3790
imp 1811 3791
imp 2673 1949
all 3793
= 59 762
imp 3795 89
all 3796
imp 3797 89
imp 2437 3798
all 3799
= 1500 17
imp 3801 89
all 3802
imp 3803 89
imp 3800 3804
imp 3804 3800
imp 3806 89
imp 3805 3807
imp 3808 89
imp 1966 3809
imp 3794 3810
imp 1960 3811
imp 1959 3812
all 3813
imp 2565 1085
all 3815
imp 2499 569
all 3817
= 1762 17
imp 3819 89
all 3820
imp 3821 89
imp 3818 3822
imp 3822 3818
imp 3824 89
imp 3823 3825
imp 3826 89
imp 2094 3827
imp 3816 3828
imp 1096 3829
imp 2087 3830
all 3831
all 3832
all 2647
imp 2207 569
all 3835
imp 3836 1432
imp 1432 3836
imp 3838 89
imp 3837 3839
imp 3840 89
imp 2222 3841
imp 3834 3842
imp 1096 3843
imp 2216 3844
all 3845
all 3846
all 3847
spec 1445 267 2296
spec 3848 112 3849
spec 3833 127 3850
spec 3814 5 3851
spec 3792 1 3852
= 1762 5
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
= 7 591
imp 3859 89
all 3860
imp 3861 89
imp 3858 3862
spec 631 267 2296
spec 3863 51 3864
mp 3732 3865 2296
mp 1549 3853 3866
mp 1550 3867 2296
imp 1766 1053
imp 1768 1053
imp 3771 1802
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 1821
imp 3876 89
imp 3877 89
imp 3870 3878
imp 3879 89
imp 3880 89
imp 3869 3881
imp 3882 89
imp 3883 3773
imp 2686 3794
all 3885
imp 2565 1086
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 1096 2094
imp 2087 3892
imp 3893 89
imp 3891 3894
imp 3895 89
imp 3896 89
imp 1054 3897
imp 3898 89
imp 3899 89
imp 2712 3900
imp 3901 89
imp 3902 3816
all 3903
all 3904
spec 1451 267 2296
spec 3905 127 3906
spec 3886 5 3907
spec 3884 1 3908
mp 1606 3909 2296
mp 3760 3868 3910
imp 3883 1820
imp 2686 1968
all 3913
imp 3902 3893
all 3915
all 3916
spec 1456 267 2296
spec 3917 127 3918
spec 3914 5 3919
spec 3912 1 3920
mp 1606 3921 2296
mp 1549 3922 3866
mp 1550 3923 2296
mp 1595 3911 3924
mp 3755 2296 2296
intro 3926
intro 3927
mp 3758 3925 3928
intro 3929
dne 3930
imp 2387 1802
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 1821
imp 3937 89
imp 3938 89
imp 2373 3939
imp 3940 89
imp 3941 89
imp 2372 3942
imp 3943 89
imp 3944 3779
imp 2673 3798
all 3946
imp 2686 3947
all 3948
imp 2565 569
all 3950
imp 3902 3951
all 3952
all 3953
spec 1463 267 2296
spec 3954 127 3955
spec 3949 112 3956
spec 3945 17 3957
mp 1567 3958 2296
mp 3754 3931 3959
mp 1432 3749 3960
imp 1583 3752
all 3962
imp 3963 3736
imp 3736 3963
imp 3965 89
imp 3964 3966
imp 1538 1539
all 3968
imp 2387 1801
all 3970
imp 3771 3777
all 3972
= 113 267
imp 3974 89
all 3975
imp 3976 89
imp 3973 3977
imp 3977 3973
imp 3979 89
imp 3978 3980
imp 3981 89
imp 1818 3982
imp 3971 3983
imp 1812 3984
imp 1811 3985
imp 3191 3798
all 3987
imp 3988 1432
imp 1432 3988
imp 3990 89
imp 3989 3991
imp 3992 89
imp 1966 3993
imp 3794 3994
imp 1960 3995
imp 1959 3996
all 3997
imp 3220 569
all 3999
= 1119 17
imp 4001 89
all 4002
imp 4003 89
imp 4000 4004
imp 4004 4000
imp 4006 89
imp 4005 4007
imp 4008 89
imp 2094 4009
imp 3816 4010
imp 1096 4011
imp 2087 4012
all 4013
all 4014
spec 3848 5 3849
spec 4015 127 4016
spec 3998 112 4017
spec 3986 17 4018
mp 1549 4019 3866
mp 1550 4020 2296
imp 3944 3971
spec 3886 112 3907
spec 4022 17 4023
mp 1567 4024 2296
mp 3969 4021 4025
imp 3944 1820
spec 3914 112 3919
spec 4027 17 4028
mp 1567 4029 2296
mp 1549 4030 3866
mp 1550 4031 2296
mp 1556 4026 4032
mp 3964 2296 2296
intro 4034
intro 4035
mp 3967 4033 4036
intro 4037
dne 4038
imp 3883 3973
spec 3949 5 3956
spec 4040 1 4041
mp 1606 4042 2296
mp 3963 4039 4043
mp 3736 3961 4044
mp 1607 2296 4045
intro 4046
imp 1583 1473
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 1483 1595
imp 1549 4053
imp 4054 89
imp 4052 4055
imp 4056 89
imp 4057 89
imp 1471 4058
imp 4059 89
imp 4060 89
imp 1568 4061
imp 4062 89
imp 1470 1053
imp 3771 1473
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 1483 1818
imp 1811 4070
imp 4071 89
imp 4069 4072
imp 4073 89
imp 4074 89
imp 4064 4075
imp 4076 89
imp 4077 89
imp 3869 4078
imp 4079 89
imp 4080 1053
imp 2673 1473
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 1483 1966
imp 1959 4087
imp 4088 89
imp 4086 4089
imp 4090 89
imp 4091 89
imp 1471 4092
imp 4093 89
imp 4094 89
imp 2661 4095
imp 4096 89
imp 4097 1051
all 4098
spec 1498 267 2296
spec 4099 5 4100
spec 4081 1 4101
imp 191 1053
= 1178 5
imp 4104 89
imp 3771 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 192 1871
imp 1811 4111
imp 4112 89
imp 4110 4113
imp 4114 89
imp 4115 89
imp 4103 4116
imp 4117 89
imp 4118 89
imp 3869 4119
imp 4120 89
subst 4121 127 0 2296 2296
mp 4063 4102 4122
subst 2660 5 0 4123 3014
imp 1470 1125
= 1030 0
imp 4126 89
imp 1538 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 1483 1556
imp 1549 4133
imp 4134 89
imp 4132 4135
imp 4136 89
imp 4137 89
imp 4125 4138
imp 4139 89
imp 4140 89
imp 1505 4141
imp 4142 89
imp 1470 1506
imp 2387 1473
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 4072
imp 4150 89
imp 4151 89
imp 4144 4152
imp 4153 89
imp 4154 89
imp 2372 4155
imp 4156 89
imp 4157 1506
spec 4099 112 4100
spec 4158 17 4159
imp 191 1506
= 1703 5
imp 4162 89
imp 2387 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 192 3066
imp 1811 4169
imp 4170 89
imp 4168 4171
imp 4172 89
imp 4173 89
imp 4161 4174
imp 4175 89
imp 4176 89
imp 2372 4177
imp 4178 89
subst 4179 127 0 2296 2296
mp 4143 4160 4180
subst 3745 0 5 4124 4181
mp 1607 2296 4182
intro 4183
mp 1550 4047 4184
intro 4185
dne 4186
mp 1607 2296 4187
intro 4188
imp 3883 3869
imp 2686 2661
all 4191
imp 3902 2712
all 4193
all 4194
spec 1117 267 2296
spec 4195 127 4196
spec 4192 5 4197
spec 4190 1 4198
mp 1606 4199 2296
mp 1504 4200 2296
subst 2660 5 0 4201 3014
imp 3944 2372
spec 4192 112 4197
spec 4203 17 4204
mp 1567 4205 2296
mp 1504 4206 2296
subst 3745 0 5 4202 4207
mp 1607 2296 4208
intro 4209
mp 3732 4189 4210
intro 4211
dne 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
gen 4218
gen 4219
gen 4220
mp 1615 3731 4221
intro 4222
refl 0
law 4224
mp 1470 2296 4225
intro 4226
mp 1486 2296 2296
intro 4228
intro 4229
mp 1488 2296 4230
intro 4231
dne 4232
mp 1486 4227 4233
intro 4234
mp 1478 2296 2296
intro 4236
intro 4237
mp 1488 2296 4238
intro 4239
dne 4240
mp 1478 4235 4241
intro 4242
mp 1489 2296 2296
intro 4244
intro 4245
mp 1491 2296 4246
intro 4247
dne 4248
mp 1489 4243 4249
intro 4250
mp 1471 2296 2296
intro 4252
intro 4253
mp 1491 2296 4254
intro 4255
dne 4256
mp 1471 4251 4257
intro 4258
mp 1492 2296 2296
intro 4260
intro 4261
mp 1494 2296 4262
intro 4263
dne 4264
mp 1492 4259 4265
intro 4266
mp 1469 2296 2296
intro 4268
intro 4269
mp 1494 2296 4270
intro 4271
dne 4272
mp 1469 4267 4273
intro 4274
mp 1495 4275 2296
intro 4276
gen 4277
gen 4278
gen 4279
mp 1499 4223 4280
intro 4281
spec 567 5 2296
imp 1177 1179
imp 1567 4284
imp 1538 1584
imp 2400 4286
all 4287
imp 1893 1053
imp 1895 1053
imp 1130 1917
all 4291
all 4292
imp 4293 1166
imp 4294 89
imp 4295 89
imp 247 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 2009
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 2022
imp 4310 89
imp 4311 89
imp 4290 4312
imp 4313 89
imp 4314 89
imp 4289 4315
imp 4316 89
imp 2111 1018
imp 4318 89
imp 4319 89
imp 247 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 1801
imp 4317 4329
all 4330
all 4331
imp 2042 1053
imp 1130 2062
all 4334
all 4335
imp 4336 1166
imp 4337 89
imp 4338 89
imp 247 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 1180
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 1190 2150
imp 2087 4353
imp 4354 89
imp 4352 4355
imp 4356 89
imp 4357 89
imp 1126 4358
imp 4359 89
imp 4360 89
imp 4333 4361
imp 4362 89
imp 2673 1085
imp 4363 4364
all 4365
all 4366
all 4367
spec 1250 127 2296
spec 4368 112 4369
spec 4332 17 4370
spec 4288 5 4371
spec 4285 1 4372
mp 1207 4373 2296
mp 1084 4374 2296
mp 1085 4283 4375
intro 4376
intro 4377
gen 4378
intro 4379
gen 4380
gen 4381
gen 4382
gen 4383
mp 1464 4282 4384
intro 4385
mp 1095 2296 2296
mp 1096 4387 2296
intro 4388
mp 1104 2296 2296
intro 4390
intro 4391
mp 1106 2296 4392
intro 4393
dne 4394
mp 1104 4389 4395
intro 4396
mp 1091 2296 2296
intro 4398
intro 4399
mp 1106 2296 4400
intro 4401
dne 4402
mp 1091 4397 4403
intro 4404
mp 1107 2296 2296
intro 4406
intro 4407
mp 1109 2296 4408
intro 4409
dne 4410
mp 1107 4405 4411
intro 4412
mp 1054 2296 2296
intro 4414
intro 4415
mp 1109 2296 4416
intro 4417
dne 4418
mp 1054 4413 4419
intro 4420
mp 1110 2296 2296
intro 4422
intro 4423
mp 1112 2296 4424
intro 4425
dne 4426
mp 1110 4421 4427
intro 4428
mp 1052 2296 2296
intro 4430
intro 4431
mp 1112 2296 4432
intro 4433
dne 4434
mp 1052 4429 4435
intro 4436
mp 1113 4437 2296
intro 4438
intro 4439
intro 4440
gen 4441
gen 4442
gen 4443
gen 4444
mp 1457 4386 4445
intro 4446
intro 4375
gen 4448
intro 4449
gen 4450
gen 4451
gen 4452
gen 4453
mp 1452 4447 4454
intro 4455
imp 1384 89
all 4457
imp 1667 89
all 4459
imp 4460 89
spec 907 127 2296
spec 4461 5 4462
imp 1900 1524
all 4464
all 4465
imp 4466 1937
imp 4467 89
imp 4468 89
imp 247 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
spec 3046 127 3047
= 3154 127
* 17 591
* 4482 1
= 4483 267
imp 4484 89
all 4485
imp 4486 89
= 4483 3160
imp 4488 89
all 4489
imp 4490 89
imp 1051 89
* 112 762
* 4493 1
= 4494 148
imp 4495 89
all 4496
imp 4497 89
imp 4498 1965
imp 1096 4499
* 146 1
* 127 5
= 4501 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 1255
imp 1190 4507
all 4508
spec 1369 5 2296
spec 4509 584 4510
spec 4500 17 4511
= 267 1
subst 2660 5 0 2296 3014
spec 49 17 2296
subst 4126 0 5 4514 4515
subst 3161 3154 127 2296 3653
subst 4513 3154 0 4516 4517
mp 1506 2296 4518
intro 4519
mp 4492 4512 4520
= 4494 5
imp 4522 89
all 4523
imp 4524 89
subst 4525 127 3154 4517 2296
mp 4491 4521 4526
mp 2329 2296 4527
intro 4528
= 4483 5
imp 4530 89
all 4531
imp 4532 89
= 4494 17
imp 4534 89
all 4535
imp 4536 89
imp 1255 4525
imp 4537 4538
* 127 795
* 4540 1
= 4541 17
imp 4542 89
all 4543
imp 4544 89
= 4541 5
imp 4546 89
all 4547
imp 4548 89
imp 1255 4549
imp 4545 4550
all 4551
spec 1263 909 2296
spec 4552 1 4553
spec 4539 127 4554
= 169 1921
imp 4556 89
all 4557
imp 4558 89
imp 4559 1524
all 4560
all 4561
s 4540
+ 4563 1
s 861
* 4565 5
s 4566
= 4564 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 4540
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
imp 4580 89
imp 4562 4581
imp 4582 89
imp 4583 89
imp 247 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
= 634 584
imp 4593 89
all 4594
imp 4595 89
= 3341 591
imp 4597 89
all 4598
imp 4599 89
= 169 2410
imp 4601 89
all 4602
imp 4603 89
imp 4604 1786
all 4605
all 4606
* 267 1131
s 4608
+ 4609 1
s 1399
* 4611 5
s 4612
= 4610 4613
imp 4614 89
all 4615
imp 4616 89
* 1 4613
+ 4618 4608
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4617 4624
imp 4625 89
imp 4626 89
imp 4607 4627
imp 4628 89
imp 4629 89
imp 247 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 2406 1786
all 4639
all 4640
imp 4641 2426
imp 4642 89
imp 4643 89
imp 247 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 4525
imp 4638 4653
imp 4600 4654
= 2347 762
imp 4656 89
all 4657
imp 4658 89
= 169 2472
imp 4660 89
all 4661
imp 4662 89
imp 4663 1917
all 4664
all 4665
s 1921
* 4667 5
s 4668
= 634 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 127
= 17 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 4682 89
imp 4666 4683
imp 4684 89
imp 4685 89
imp 247 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 2468 1917
all 4695
all 4696
imp 4697 2488
imp 4698 89
imp 4699 89
imp 247 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 1255
imp 4694 4709
imp 4659 4710
all 4711
+ 1399 1
= 4713 112
imp 4714 89
all 4715
imp 4716 89
= 169 2740
imp 4718 89
all 4719
imp 4720 89
imp 4721 2062
all 4722
all 4723
s 2410
* 4725 5
s 4726
= 634 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 127
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
imp 4740 89
imp 4724 4741
imp 4742 89
imp 4743 89
imp 247 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 2565 1255
imp 4752 4753
imp 4717 4754
all 4755
all 4756
imp 2521 1341
imp 4758 89
imp 4759 89
imp 247 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 2646 1255
imp 4768 4769
imp 132 4770
all 4771
all 4772
all 4773
spec 1359 584 2296
spec 4774 371 4775
spec 4757 267 4776
spec 4712 909 4777
spec 4655 1 4778
= 1500 127
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
spec 3863 112 3864
mp 4784 4785 2296
mp 4596 4779 4786
* 112 1131
s 4788
+ 4789 1
= 4790 4613
imp 4791 89
all 4792
imp 4793 89
+ 4618 4788
= 17 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
imp 4802 89
imp 4607 4803
imp 4804 89
imp 4805 89
imp 247 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 1800 4814
imp 865 1917
all 4816
all 4817
* 112 1508
s 4819
+ 4820 1
= 4821 874
imp 4822 89
all 4823
imp 4824 89
+ 879 4819
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 89
imp 4818 4834
imp 4835 89
imp 4836 89
imp 247 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 2007 4845
all 4846
spec 902 584 2296
spec 4847 112 4848
spec 4815 5 4849
mp 1991 4850 2296
mp 4592 4787 4851
mp 4477 4852 2296
mp 4533 4555 4853
imp 4652 3752
spec 4855 1 2296
mp 4477 4856 2296
mp 440 4854 4857
mp 4487 4529 4858
intro 4859
imp 1800 1539
spec 4861 5 2296
mp 1991 4862 2296
mp 4481 4860 4863
mp 89 2296 4864
intro 4865
gen 4866
mp 4479 4480 4867
intro 4868
dne 4869
mp 89 2296 4870
intro 4871
gen 4872
mp 4458 4463 4873
intro 4874
dne 4875
intro 4876
dne 4877
intro 4878
mp 1433 2296 4879
imp 1745 89
all 4881
spec 3046 17 3047
= 70 267
imp 4884 89
all 4885
imp 4886 89
= 1097 17
imp 4888 89
all 4889
imp 4890 89
imp 1255 1101
imp 4891 4892
all 4893
spec 1263 5 2296
spec 4894 1 4895
spec 1261 127 4896
imp 4466 3668
imp 4898 89
imp 4899 89
imp 247 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
= 1762 267
imp 4909 89
all 4910
imp 4911 89
= 3341 2412
imp 4913 89
all 4914
imp 4915 89
+ 2417 267
= 17 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 4924 89
imp 4641 4925
imp 4926 89
imp 4927 89
imp 247 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 1800 1259
imp 4936 4937
imp 4912 4938
= 1889 584
imp 4940 89
all 4941
imp 4942 89
= 634 2474
imp 4944 89
all 4945
imp 4946 89
+ 2479 127
= 17 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
imp 4955 89
imp 4697 4956
imp 4957 89
imp 4958 89
imp 247 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 1948 1255
imp 4967 4968
imp 4943 4969
all 4970
= 2038 112
imp 4972 89
all 4973
imp 4974 89
imp 2736 2062
all 4976
all 4977
= 634 2742
imp 4979 89
all 4980
imp 4981 89
+ 2747 127
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4982 4988
imp 4989 89
imp 4990 89
imp 4978 4991
imp 4992 89
imp 4993 89
imp 247 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 4753
imp 4975 5003
all 5004
all 5005
spec 4774 267 4775
spec 5006 112 5007
spec 4971 5 5008
spec 4939 1 5009
mp 4783 5010 2296
mp 4908 5011 2296
mp 1745 5012 2296
mp 1255 4897 5013
spec 438 17 2296
spec 4861 1 2296
mp 1745 5016 2296
mp 1179 5015 5017
intro 5018
mp 440 5014 5019
mp 4887 2296 5020
intro 5021
gen 5022
mp 4882 4883 5023
intro 5024
dne 5025
intro 5026
gen 5027
intro 5028
mp 1434 4880 5029
intro 5030
intro 5031
intro 5032
intro 5033
intro 5034
gen 5035
gen 5036
gen 5037
gen 5038
gen 5039
mp 1446 4456 5040
intro 5041
spec 328 1 2296
= 127 193
imp 5044 89
all 5045
spec 198 112 2296
mp 1190 5047 2296
= 148 17
* 148 193
= 5050 220
* 146 193
= 5052 3135
= 146 112
imp 5053 5054
* 1287 193
= 5056 221
= 1287 5
imp 5057 5058
all 5059
spec 229 148 2296
spec 5060 17 5061
spec 5055 1 5062
= 4501 326
* 146 267
= 5065 1
* 2345 5
* 17 127
* 267 127
* 5069 17
= 5070 1
spec 3704 17 3705
subst 5071 146 5068 5072 2296
* 112 127
* 5 5074
= 1 5070
* 5074 5
* 127 267
* 5078 17
= 5079 1
* 112 3150
* 127 3151
= 5082 1
* 5 112
* 5084 127
* 5068 1
* 17 1097
= 5086 5087
* 148 1
* 112 59
= 5089 5090
all 5091
spec 86 5 2296
spec 5092 112 5093
spec 5088 127 5094
* 148 127
= 5065 3078
= 1097 1703
spec 66 112 2296
spec 5098 5 5099
refl 5096
law 5101
subst 5097 148 5084 5100 5102
= 1 5065
* 127 70
= 4501 5105
* 267 5
* 5107 1
* 267 59
= 5108 5109
all 5110
spec 86 112 2296
spec 5111 5 5112
spec 5106 127 5113
subst 5104 5096 5081 5114 5102
subst 5083 5096 5085 5103 5115
subst 5083 5085 5075 5095 5116
* 112 4502
* 127 3148
= 5119 1097
refl 5118
law 5121
subst 5120 4502 3150 3706 5122
* 5078 1
* 127 1191
= 5124 5125
spec 5111 127 5112
spec 5126 5 5127
subst 5080 5118 5081 5123 5128
subst 5080 5081 5075 5117 5129
= 5070 1178
spec 3704 112 3705
refl 5067
law 5133
subst 5131 2345 5074 5132 5134
subst 5071 5077 5075 5130 5135
subst 5076 5067 5075 5136 5134
subst 5066 5085 5075 5095 5103
subst 5066 5075 5067 5137 5138
subst 5066 5067 5068 5073 5139
subst 5064 127 193 2296 5140
mp 5051 5063 5141
mp 5049 2296 5142
intro 5143
gen 5144
mp 5046 5048 5145
intro 5146
dne 5147
mp 1252 5043 5148
intro 5149
mp 330 2296 5150
intro 5151
gen 5152
mp 1364 2296 5153
intro 5154
dne 5155
intro 5156
intro 5157
gen 5158
gen 5159
gen 5160
mp 1370 5042 5161
intro 5162
spec 3046 1 3047
= 1097 112
imp 5165 89
all 5166
imp 5167 89
= 3341 1401
imp 5169 89
all 5170
imp 5171 89
+ 1406 267
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 1527 5181
imp 5182 89
imp 5183 89
imp 247 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
* 584 112
s 5193
+ 5194 1
= 5195 1401
imp 5196 89
all 5197
imp 5198 89
+ 1406 5193
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 1527 5208
imp 5209 89
imp 5210 89
imp 247 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
* 591 127
s 5220
+ 5221 1
= 5222 1923
imp 5223 89
all 5224
imp 5225 89
+ 1928 5220
= 17 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 5226 5232
imp 5233 89
imp 5234 89
imp 2376 5235
imp 5236 89
imp 5237 89
imp 247 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
= 4502 1
imp 2387 5247
imp 5246 5248
= 634 2412
imp 5250 89
all 5251
imp 5252 89
+ 2417 127
= 17 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5253 5259
imp 5260 89
imp 5261 89
imp 2409 5262
imp 5263 89
imp 5264 89
imp 247 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 2437 104
imp 5273 5274
all 5275
imp 2554 1227
imp 5277 89
imp 5278 89
imp 247 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 2565 104
imp 5287 5288
all 5289
all 5290
spec 1243 584 2296
spec 5291 127 5292
spec 5276 326 5293
spec 5249 17 5294
imp 583 1786
all 5296
all 5297
= 5222 3343
imp 5299 89
all 5300
imp 5301 89
+ 3348 5220
= 17 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5302 5308
imp 5309 89
imp 5310 89
imp 5298 5311
imp 5312 89
imp 5313 89
imp 247 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
+ 1508 591
= 169 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 1786
all 5328
all 5329
* 591 112
s 5331
+ 5332 1
+ 795 267
s 5334
* 5335 5
s 5336
= 5333 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 5331
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
imp 5350 89
imp 5330 5351
imp 5352 89
imp 5353 89
imp 247 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 4328 5362
+ 1770 584
= 169 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 1917
all 5369
all 5370
* 762 112
s 5372
+ 5373 1
+ 1131 127
s 5375
* 5376 5
s 5377
= 5374 5378
imp 5379 89
all 5380
imp 5381 89
* 1 5378
+ 5383 5372
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5382 5389
imp 5390 89
imp 5391 89
imp 5371 5392
imp 5393 89
imp 5394 89
imp 247 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 2007 5403
all 5404
= 2347 1923
imp 5406 89
all 5407
imp 5408 89
+ 1928 584
= 17 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
imp 5417 89
imp 4466 5418
imp 5419 89
imp 5420 89
imp 247 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
+ 1901 584
= 169 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 2062
all 5435
all 5436
+ 1508 127
s 5438
* 5439 5
s 5440
= 1289 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 1287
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
imp 247 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 2138 5466
all 5467
all 5468
imp 4652 5469
imp 1283 2193
all 5471
all 5472
imp 5473 1307
imp 5474 89
imp 5475 89
imp 247 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 2265 5484
all 5485
all 5486
imp 2007 5487
all 5488
spec 1324 584 2296
spec 5489 267 5490
spec 5470 112 5491
mp 5429 5492 2296
spec 5405 5 5493
spec 5363 1 5494
mp 1667 5495 2296
subst 5322 547 127 2296 5496
mp 5219 5295 5497
mp 5192 5498 2296
= 326 326
= 1097 4502
imp 5501 89
spec 5502 1 2296
refl 326
law 5504
mp 5500 5503 5505
intro 5506
subst 1390 326 17 5499 5507
mp 5168 2296 5508
intro 5509
gen 5510
mp 4460 5164 5511
intro 5512
dne 5513
mp 330 2296 5514
intro 5515
gen 5516
mp 131 2296 5517
intro 5518
dne 5519
intro 5520
intro 5521
intro 5522
gen 5523
gen 5524
gen 5525
gen 5526
gen 5527
mp 1360 5163 5528
intro 5529
imp 865 1070
all 5531
all 5532
imp 5533 968
imp 5534 89
imp 5535 89
imp 247 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
+ 762 861
= 169 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 1070
all 5550
all 5551
+ 584 633
s 5553
* 5554 5
s 5555
= 1289 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 1287
= 17 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
imp 5569 89
imp 5552 5570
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
imp 5544 5581
all 5582
imp 1320 5583
all 5584
imp 251 999
all 5586
all 5587
imp 5588 940
imp 5589 89
imp 5590 89
imp 247 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
+ 591 0
= 169 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 999
all 5605
all 5606
s 2345
+ 5608 1
+ 267 0
s 5610
* 5611 5
s 5612
= 5609 5613
imp 5614 89
all 5615
imp 5616 89
* 1 5613
+ 5618 2345
= 17 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5617 5624
imp 5625 89
imp 5626 89
imp 5607 5627
imp 5628 89
imp 5629 89
imp 247 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5599 5638
all 5639
ind 1320
+ 762 0
= 169 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 1070
all 5647
all 5648
+ 584 0
s 5650
* 5651 5
s 5652
= 737 5653
imp 5654 89
all 5655
imp 5656 89
* 1 5653
+ 5658 112
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5657 5664
imp 5665 89
imp 5666 89
imp 5649 5667
imp 5668 89
imp 5669 89
imp 247 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
= 1 69
= 70 17
imp 251 1070
all 5681
all 5682
imp 5683 940
imp 5684 89
imp 5685 89
imp 247 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 952
spec 954 112 2296
spec 5695 1 5696
mp 5599 5697 2296
subst 3124 1 51 5698 3126
spec 53 5 2296
subst 5680 51 1 5699 5700
refl 59
law 5702
subst 5679 59 5 5701 5703
imp 583 1070
all 5705
all 5706
imp 5707 3357
imp 5708 89
imp 5709 89
imp 247 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
+ 17 0
+ 112 0
= 1 5720
add0 17
law 5722
refl 5719
law 5724
subst 5721 5719 17 5723 5725
subst 5718 17 5719 5726 2296
subst 5678 5 59 5704 5727
intro 5728
gen 5729
mp 5640 5641 5730
= 5 3078
imp 5732 89
imp 1384 5733
imp 5734 89
imp 5735 89
all 5736
= 169 1399
imp 5738 89
all 5739
imp 5740 89
imp 5741 1147
all 5742
all 5743
s 635
* 5745 5
s 5746
= 737 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 112
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
imp 5760 89
imp 5744 5761
imp 5762 89
imp 5763 89
imp 247 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
= 5 3369
imp 5773 89
imp 1745 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5772 5779
imp 865 1524
all 5781
all 5782
imp 5783 968
imp 5784 89
imp 5785 89
imp 247 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
= 5 3409
imp 5795 89
imp 4328 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5794 5801
all 5802
spec 1040 127 2296
spec 5803 5 5804
spec 5780 1 5805
mp 5544 5806 2296
+ 795 1399
= 169 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 1147
all 5813
all 5814
* 584 127
s 5816
+ 5817 1
+ 591 635
s 5819
* 5820 5
s 5821
= 5818 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 5816
= 17 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
imp 5835 89
imp 5815 5836
imp 5837 89
imp 5838 89
imp 247 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
+ 1131 1921
= 169 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 1524
all 5853
all 5854
s 5545
* 5856 5
s 5857
= 737 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 112
= 17 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 89
imp 5855 5872
imp 5873 89
imp 5874 89
imp 247 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
* 326 267
* 4502 584
= 5885 1
* 112 3078
* 127 909
= 5888 1097
subst 2660 5 3078 2296 3014
refl 5887
law 5891
subst 5889 3078 5 5890 5892
* 1 869
= 1 5888
= 5888 1
* 1030 267
* 3150 1
* 5 1097
= 5898 5899
spec 86 1 2296
spec 85 112 5901
spec 5900 267 5902
= 5885 3369
spec 5098 1 5099
refl 5884
law 5906
subst 5904 326 1030 5905 5907
= 1 5885
* 4502 1
* 127 59
= 5910 5911
spec 5111 1 5112
spec 5912 267 5913
subst 5909 5884 5887 5914 5907
subst 5896 5884 5897 5908 5915
subst 5896 5897 5894 5903 5916
subst 5895 5887 5894 5917 5892
subst 5886 5897 5894 5903 5908
subst 5886 5894 5887 5918 5919
subst 5886 5887 148 5893 5920
imp 583 1524
all 5922
all 5923
* 5220 795
s 5925
+ 5926 1
= 5927 3343
imp 5928 89
all 5929
imp 5930 89
+ 3348 5925
= 17 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5931 5937
imp 5938 89
imp 5939 89
imp 5924 5940
imp 5941 89
imp 5942 89
imp 247 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
s 133
+ 127 168
+ 267 112
s 5954
= 5955 1
+ 17 127
+ 51 5957
+ 267 371
= 1 5959
= 5959 1
+ 51 17
+ 127 5962
+ 51 112
+ 267 5964
= 5965 1
+ 51 133
+ 51 5954
= 5968 304
+ 1 267
= 1119 5970
spec 15 127 2296
spec 5971 17 5972
refl 5967
law 5974
subst 5969 133 5957 5973 5975
+ 267 304
+ 51 1119
= 5977 5978
+ 584 8
+ 5 1500
= 5980 5981
all 5982
spec 34 127 2296
spec 5983 51 5984
spec 5979 17 5985
subst 5966 5967 5958 5976 5986
= 5959 1119
= 371 1
+ 17 51
+ 1 112
= 113 5991
spec 15 17 2296
spec 5992 51 5993
+ 112 51
= 1 5995
= 5995 1
s 5719
s 5720
= 5999 193
refl 5998
law 6001
subst 6000 5719 17 5723 6002
addS 17 0
law 6004
subst 5997 5998 168 6003 6005
refl 5990
law 6007
subst 5996 5990 168 6006 6008
subst 5989 5990 5962 5994 6009
refl 5953
law 6011
subst 5988 168 5962 6010 6012
subst 5961 5963 5958 5987 6013
subst 5960 5953 5958 6014 6012
+ 5957 51
+ 112 267
+ 6017 51
= 6018 1
+ 51 127
+ 17 6020
+ 112 304
+ 51 113
= 6022 6023
+ 127 8
+ 5 128
= 6025 6026
all 6027
spec 34 17 2296
spec 6028 51 6029
spec 6024 127 6030
+ 127 51
+ 17 6032
+ 267 51
+ 112 6034
= 6035 113
spec 5971 51 5972
refl 6033
law 6038
subst 6036 6032 6020 6037 6039
+ 6017 1
+ 112 1119
= 6041 6042
+ 127 5
+ 6044 1
= 6045 6025
all 6046
spec 23 17 2296
spec 6047 127 6048
spec 6043 51 6049
subst 6019 6033 6021 6040 6050
subst 6019 6021 5958 6031 6051
s 5957
= 1 6018
+ 5957 0
s 6055
+ 6017 0
s 6057
= 6058 193
add0 5957
law 6060
refl 6056
law 6062
subst 6059 6055 5957 6061 6063
addS 5957 0
law 6065
subst 6019 6056 6053 6064 6066
refl 6016
law 6068
subst 6054 6016 6053 6067 6069
= 5955 193
refl 5952
law 6072
subst 6071 133 5957 5973 6073
subst 5956 6053 6016 6070 6074
subst 5956 6016 5958 6052 6075
subst 5956 5958 5953 6015 6076
+ 795 591
= 169 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 1147
all 6083
all 6084
+ 591 267
s 6086
* 6087 5
s 6088
= 5195 6089
imp 6090 89
all 6091
imp 6092 89
* 1 6089
+ 6094 5193
= 17 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6093 6100
imp 6101 89
imp 6102 89
imp 6085 6103
imp 6104 89
imp 6105 89
imp 247 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
+ 1131 762
= 169 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 1524
all 6120
all 6121
s 1279
* 6123 5
s 6124
= 737 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 112
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
imp 6138 89
imp 6122 6139
imp 6140 89
imp 6141 89
imp 247 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
s 6115
= 169 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 1524
all 6156
all 6157
* 112 795
s 6159
+ 6160 1
s 6123
* 6162 5
s 6163
= 6161 6164
imp 6165 89
all 6166
imp 6167 89
* 1 6164
+ 6169 6159
= 17 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6168 6175
imp 6176 89
imp 6177 89
imp 6158 6178
imp 6179 89
imp 6180 89
imp 247 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6150 6189
imp 865 1786
all 6191
all 6192
= 4790 874
imp 6194 89
all 6195
imp 6196 89
+ 879 4788
= 17 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6197 6203
imp 6204 89
imp 6205 89
imp 6193 6206
imp 6207 89
imp 6208 89
imp 247 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 1859 6217
all 6218
spec 902 267 2296
spec 6219 133 6220
spec 6190 326 6221
= 5333 6125
imp 6223 89
all 6224
imp 6225 89
+ 6130 5331
= 17 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
imp 6234 89
imp 6122 6235
imp 6236 89
imp 6237 89
imp 247 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 1745 6246
spec 6247 1 2296
mp 1384 6248 2296
mp 6114 6222 6249
subst 5951 5952 5953 6077 6250
subst 5883 5884 148 5921 6251
intro 6252
mp 5732 2296 2296
intro 6254
intro 6255
mp 5734 2296 6256
intro 6257
dne 6258
mp 5732 6253 6259
intro 6260
mp 1384 2296 2296
intro 6262
intro 6263
mp 5734 2296 6264
intro 6265
dne 6266
mp 1384 6261 6267
intro 6268
mp 5735 6269 2296
mp 5847 2296 6270
intro 6271
gen 6272
mp 5737 5807 6273
intro 6274
dne 6275
intro 6276
gen 6277
intro 6278
gen 6279
mp 5585 5731 6280
intro 6281
gen 6282
gen 6283
gen 6284
mp 1325 5530 6285
intro 6286
= 1191 112
imp 6288 89
all 6289
imp 6290 89
= 5911 17
spec 6289 59 2296
* 267 69
= 6294 1
* 3148 5
= 6296 1
= 6296 64
refl 5910
law 6299
subst 6298 4502 112 2296 6300
subst 6297 326 17 2296 6301
= 1 6296
* 3148 1
* 267 70
= 6304 6305
* 584 5
* 6307 1
* 584 59
= 6308 6309
all 6310
spec 86 127 2296
spec 6311 5 6312
spec 6306 1 6313
subst 6303 5910 5911 6314 6300
subst 6295 5910 17 6302 6315
mp 6292 6293 6316
intro 6317
mp 6291 2296 6318
intro 6319
gen 6320
mp 329 2296 6321
intro 6322
dne 6323
mp 4891 2296 6324
intro 6325
gen 6326
mp 329 2296 6327
intro 6328
dne 6329
intro 6330
intro 6331
gen 6332
gen 6333
gen 6334
mp 1264 6287 6335
intro 6336
imp 1150 1341
imp 6338 89
imp 6339 89
imp 247 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
= 634 1401
imp 6349 89
all 6350
imp 6351 89
+ 1406 127
= 17 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6352 6358
imp 6359 89
imp 6360 89
imp 1527 6361
imp 6362 89
imp 6363 89
imp 247 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 1538 104
imp 6372 6373
imp 2387 104
imp 3679 6375
all 6376
imp 2673 104
imp 2250 6378
all 6379
all 6380
spec 1243 267 2296
spec 6381 112 6382
spec 6377 1 6383
spec 6374 5 6384
mp 1177 6385 2296
mp 6348 6386 2296
subst 1539 1 5 6387 2296
intro 6388
mp 1179 2296 2296
intro 6390
intro 6391
mp 1181 2296 6392
intro 6393
dne 6394
mp 1179 6389 6395
intro 6396
mp 1177 2296 2296
intro 6398
intro 6399
mp 1181 2296 6400
intro 6401
dne 6402
mp 1177 6397 6403
intro 6404
mp 1182 6405 2296
mp 4481 2296 6406
intro 6407
gen 6408
mp 1184 2296 6409
intro 6410
dne 6411
intro 6412
mp 1198 2296 2296
intro 6414
intro 6415
mp 1200 2296 6416
intro 6417
dne 6418
mp 1198 6413 6419
intro 6420
mp 1185 2296 2296
intro 6422
intro 6423
mp 1200 2296 6424
intro 6425
dne 6426
mp 1185 6421 6427
intro 6428
mp 1201 2296 2296
intro 6430
intro 6431
mp 1203 2296 6432
intro 6433
dne 6434
mp 1201 6429 6435
intro 6436
mp 1126 2296 2296
intro 6438
intro 6439
mp 1203 2296 6440
intro 6441
dne 6442
mp 1126 6437 6443
intro 6444
mp 1204 2296 2296
intro 6446
intro 6447
mp 1206 2296 6448
intro 6449
dne 6450
mp 1204 6445 6451
intro 6452
mp 1124 2296 2296
intro 6454
intro 6455
mp 1206 2296 6456
intro 6457
dne 6458
mp 1124 6453 6459
intro 6460
mp 1207 6461 2296
intro 6462
intro 6463
gen 6464
gen 6465
gen 6466
gen 6467
gen 6468
mp 1251 6337 6469
intro 6470
imp 5741 999
all 6472
all 6473
= 634 5747
imp 6475 89
all 6476
imp 6477 89
+ 5752 127
= 17 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 89
imp 6474 6487
imp 6488 89
imp 6489 89
imp 247 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6474 5761
imp 6499 89
imp 6500 89
imp 247 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 104
imp 6498 6510
all 6511
all 6512
imp 1242 6513
all 6514
imp 251 845
all 6516
all 6517
= 634 234
imp 6519 89
all 6520
imp 6521 89
+ 239 127
= 17 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6522 6528
imp 6529 89
imp 6530 89
imp 6518 6531
imp 6532 89
imp 6533 89
imp 247 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6518 940
imp 6543 89
imp 6544 89
imp 247 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 104
imp 6542 6554
all 6555
all 6556
ind 1242
imp 5599 952
spec 954 17 2296
spec 6559 1 6560
mp 6553 6561 2296
subst 3124 1 51 6562 3126
spec 6559 5 6560
mp 6542 6564 2296
subst 1616 51 1 6563 6565
intro 6566
intro 6567
gen 6568
gen 6569
mp 6557 6558 6570
imp 1328 1166
imp 6572 89
imp 6573 89
imp 247 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
= 17 1703
imp 6583 89
imp 6582 6584
imp 6585 89
imp 6586 89
all 6587
imp 4559 1070
all 6589
all 6590
= 737 4567
imp 6592 89
all 6593
imp 6594 89
+ 4572 112
= 17 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
imp 6603 89
imp 6591 6604
imp 6605 89
imp 6606 89
imp 247 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 1426 5733
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6615 6620
imp 865 1147
all 6622
all 6623
imp 6624 968
imp 6625 89
imp 6626 89
imp 247 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 1583 5774
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6635 6640
all 6641
spec 1040 112 2296
spec 6642 17 6643
spec 6621 5 6644
mp 6498 6645 2296
= 17 3078
imp 6647 89
imp 1426 6648
imp 6649 89
imp 6650 89
all 6651
= 634 4567
imp 6653 89
all 6654
imp 6655 89
+ 4572 127
= 17 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6656 6662
imp 6663 89
imp 6664 89
imp 6591 6665
imp 6666 89
imp 6667 89
imp 247 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 4604 1147
all 6677
all 6678
= 737 4613
imp 6680 89
all 6681
imp 6682 89
+ 4618 112
= 17 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
imp 6691 89
imp 6679 6692
imp 6693 89
imp 6694 89
imp 247 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 4477 5774
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6703 6708
spec 5803 112 5804
spec 6709 5 6710
mp 6676 6711 2296
= 112 17
* 17 584
= 6714 1
= 1 112
mp 6647 2296 2296
intro 6717
intro 6718
mp 6649 2296 6719
intro 6720
dne 6721
refl 17
law 6723
subst 6716 17 3078 6722 6724
= 6714 3369
imp 1398 6361
imp 6727 89
imp 6728 89
imp 247 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
= 3341 1923
imp 6738 89
all 6739
imp 6740 89
+ 1928 267
= 17 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6741 6747
imp 6748 89
imp 6749 89
imp 4466 6750
imp 6751 89
imp 6752 89
imp 247 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 4477 1616
imp 6761 6762
imp 4641 5262
imp 6764 89
imp 6765 89
imp 247 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 4652 104
imp 6774 6775
all 6776
spec 6777 5 2296
spec 6763 1 6778
= 112 268
imp 6780 89
imp 6737 6781
mp 6737 2296 2296
intro 6783
intro 6784
mp 6782 2296 6785
intro 6786
dne 6787
mp 6737 6779 6788
mp 1426 2296 2296
intro 6790
intro 6791
mp 6649 2296 6792
intro 6793
dne 6794
mp 1426 6789 6795
refl 268
law 6797
subst 6726 5 1 6796 6798
subst 6715 3078 17 6725 6799
mp 6780 2296 2296
intro 6801
intro 6802
mp 6782 2296 6803
intro 6804
dne 6805
subst 3745 268 17 6800 6806
mp 6713 2296 6807
intro 6808
gen 6809
mp 6652 6712 6810
intro 6811
dne 6812
mp 37 2296 6813
intro 6814
gen 6815
mp 6588 6646 6816
intro 6817
dne 6818
intro 6819
intro 6820
gen 6821
gen 6822
intro 6823
gen 6824
mp 6515 6571 6825
gen 6826
mp 1244 6471 6827
intro 6828
imp 1177 317
imp 1667 317
all 6831
= 304 267
imp 6833 89
all 6834
imp 6835 89
spec 1045 127 2296
= 0 127
imp 6838 89
= 2 267
imp 6840 89
all 6841
imp 6842 89
imp 3051 317
imp 97 6844
spec 210 0 2296
spec 6845 127 6846
spec 97 127 2296
mp 6843 6847 6848
subst 191 0 127 2296 4225
mp 1506 2296 6850
intro 6851
mp 6839 6849 6852
mp 6836 6837 6853
spec 6832 17 6854
spec 6830 1 6855
mp 1084 6856 2296
mp 317 2296 6857
intro 6858
imp 251 1147
all 6860
all 6861
imp 6862 940
imp 6863 89
imp 6864 89
imp 247 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 952
spec 954 127 2296
spec 6874 1 6875
imp 583 1147
all 6877
all 6878
= 634 3343
imp 6880 89
all 6881
imp 6882 89
+ 3348 127
= 17 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6883 6889
imp 6890 89
imp 6891 89
imp 6879 6892
imp 6893 89
imp 6894 89
imp 247 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 1637 1505
imp 1766 1051
imp 1768 1051
imp 4328 1802
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 1821
imp 6912 89
imp 6913 89
imp 6906 6914
imp 6915 89
imp 6916 89
imp 6905 6917
imp 6918 89
imp 6919 6905
all 6920
imp 2673 1086
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 1096 1966
imp 1959 6927
imp 6928 89
imp 6926 6929
imp 6930 89
imp 6931 89
imp 1054 6932
imp 6933 89
imp 6934 89
imp 2661 6935
imp 6936 89
imp 6937 2661
all 6938
all 6939
spec 1117 127 2296
spec 6940 112 6941
spec 6921 17 6942
spec 6904 5 6943
mp 1207 6944 2296
= 8 51
imp 6946 89
all 6947
imp 6948 89
= 1 267
refl 127
law 6951
subst 6950 127 0 2296 6952
spec 97 51 2296
subst 6949 0 127 6953 6954
mp 1123 6945 6955
subst 6903 17 0 6956 2296
mp 5694 6876 6957
subst 3124 1 51 6958 3126
spec 308 0 2296
subst 317 51 1 6959 6960
mp 317 2296 6961
intro 6962
mp 1550 6859 6963
intro 6964
dne 6965
intro 6966
intro 6967
gen 6968
gen 6969
gen 6970
gen 6971
gen 6972
mp 1214 6829 6973
intro 6974
mp 1050 2296 2296
intro 6976
mp 1104 6977 4395
intro 6978
mp 1091 6979 4403
intro 6980
mp 1107 6981 4411
intro 6982
mp 1054 6983 4419
intro 6984
mp 1110 6985 4427
intro 6986
mp 1052 6987 4435
intro 6988
mp 1113 6989 2296
intro 6990
intro 6991
gen 6992
gen 6993
gen 6994
gen 6995
mp 1118 6975 6996
intro 6997
imp 979 317
all 6999
imp 1043 7000
all 7001
imp 951 317
all 7003
ind 1043
imp 6553 952
spec 954 5 2296
spec 7006 1 7007
mp 951 7008 2296
subst 3124 1 51 7009 3126
spec 92 51 2296
subst 317 51 1 7010 7011
intro 7012
gen 7013
mp 7004 7005 7014
= 5 1703
imp 7016 89
imp 6582 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 6509 7022
imp 5737 89
imp 5544 7024
all 7025
spec 1040 17 2296
spec 7026 5 7027
spec 7023 1 7028
mp 979 7029 2296
mp 1031 2296 2296
intro 7031
intro 7032
mp 1033 2296 7033
intro 7034
dne 7035
subst 2660 5 1030 7036 3014
spec 324 1 2296
spec 323 112 7038
imp 6582 317
spec 7040 1 2296
mp 1029 2296 2296
intro 7042
intro 7043
mp 1033 2296 7044
intro 7045
dne 7046
mp 1029 7041 7047
mp 317 7039 7048
mp 432 7049 2296
subst 317 1030 5 7037 7050
mp 313 2296 7051
intro 7052
gen 7053
mp 1036 7030 7054
intro 7055
dne 7056
intro 7057
gen 7058
intro 7059
gen 7060
mp 7002 7015 7061
intro 7062
gen 7063
mp 1046 6998 7064
intro 7065
imp 6588 89
= 112 3078
imp 7068 89
imp 1426 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
* 635 17
s 7075
= 7 7076
imp 7077 89
all 7078
imp 7079 89
* 1 7076
+ 7081 5
= 112 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7080 7087
imp 7088 89
imp 7089 89
all 7090
= 267 259
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 257 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
all 7101
spec 408 5 2296
spec 7102 1 7103
spec 406 112 7104
= 127 3369
imp 7106 89
imp 4477 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
spec 7110 1 2296
= 127 240
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 238 7118
imp 7119 89
= 584 259
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 257 7125
imp 7126 89
= 584 1062
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 1061 7132
imp 7133 89
imp 7127 7134
imp 1130 7135
all 7136
all 7137
= 169 1152
imp 7139 89
all 7140
imp 7141 89
+ 1157 17
= 127 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7142 7148
imp 7149 89
imp 7150 89
imp 7138 7151
imp 7152 89
imp 7153 89
imp 7120 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
spec 1424 17 2296
* 51 17
s 7161
= 232 7162
imp 7163 89
all 7164
imp 7165 89
* 1 7162
+ 7167 51
= 112 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7166 7173
imp 7174 89
* 271 127
s 7176
= 986 7177
imp 7178 89
all 7179
imp 7180 89
* 1 7177
+ 7182 984
= 267 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7181 7188
imp 7189 89
imp 819 7190
imp 983 7191
all 7192
all 7193
imp 7194 7090
imp 7195 89
imp 7196 89
imp 7175 7197
imp 7198 89
spec 7157 5 2296
mp 7175 2296 2296
= 737 1921
imp 7202 89
all 7203
imp 7204 89
= 7 456
imp 7206 89
all 7207
imp 7208 89
* 1 456
+ 7210 5
= 584 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
s 371
* 7219 267
s 7220
= 1057 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 1055
= 584 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
imp 7218 7234
imp 7205 7235
* 271 584
s 7237
= 1134 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 1132
= 591 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
imp 600 7251
imp 4604 7252
all 7253
spec 7254 5 2296
spec 7236 1 7255
= 1762 1399
imp 7257 89
all 7258
imp 7259 89
= 737 762
imp 7261 89
all 7262
imp 7263 89
= 1889 5
imp 7265 89
all 7266
imp 7267 89
= 737 5
imp 7269 89
all 7270
imp 7271 89
imp 7268 7272
imp 7264 7273
= 634 17
imp 7275 89
all 7276
imp 7277 89
= 634 5
imp 7279 89
all 7280
imp 7281 89
imp 108 7282
imp 7278 7283
all 7284
spec 125 6 2296
spec 7285 584 7286
spec 7274 861 7287
mp 983 7288 2296
spec 102 584 2296
mp 7260 7289 7290
mp 5741 7256 7291
mp 819 7292 2296
intro 7293
intro 7294
gen 7295
gen 7296
mp 7194 2296 7297
mp 7089 7298 2296
intro 7299
mp 7196 7201 7300
intro 7301
mp 7199 7200 7302
intro 7303
mp 7159 7160 7304
intro 7305
mp 1426 2296 7306
* 5745 17
s 7308
= 911 7309
imp 7310 89
all 7311
imp 7312 89
* 1 7309
+ 7314 909
= 112 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7313 7320
imp 7321 89
= 634 7309
imp 7323 89
all 7324
imp 7325 89
+ 7314 127
= 112 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
* 4565 112
s 7335
= 3341 7336
imp 7337 89
all 7338
imp 7339 89
* 1 7336
+ 7341 267
= 127 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7340 7347
imp 7348 89
= 7 7336
imp 7350 89
all 7351
imp 7352 89
+ 7341 5
= 127 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7353 7359
imp 7360 89
imp 7361 3745
imp 7349 7362
* 4611 127
s 7364
= 169 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 17
= 267 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
= 7 7365
imp 7379 89
all 7380
imp 7381 89
+ 7370 5
= 267 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
imp 7390 104
imp 7378 7391
all 7392
= 169 456
imp 7394 89
all 7395
imp 7396 89
+ 7210 17
= 584 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7397 7403
imp 7404 89
imp 7218 104
imp 7405 7406
all 7407
all 7408
= 591 534
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 532 7414
imp 7415 89
= 591 689
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 688 7421
imp 7422 89
imp 7423 104
imp 7416 7424
all 7425
all 7426
all 7427
spec 702 17 2296
spec 7428 5 7429
spec 7409 633 7430
spec 7393 112 7431
spec 7363 3078 7432
mp 7334 7433 2296
= 3341 635
imp 7435 89
all 7436
imp 7437 89
= 2347 861
imp 7439 89
all 7440
imp 7441 89
* 861 112
s 7443
= 7 7444
imp 7445 89
all 7446
imp 7447 89
* 1 7444
+ 7449 5
= 127 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7448 7455
imp 7456 89
= 832 7336
imp 7458 89
all 7459
imp 7460 89
+ 7341 830
= 127 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 7461 7467
imp 7468 89
imp 7457 7469
imp 7442 7470
imp 5741 7191
all 7472
spec 7473 127 2296
spec 7471 1 7474
spec 92 633 2296
mp 7438 7475 7476
mp 7089 7477 2296
mp 7322 7434 7478
mp 7068 7307 7479
intro 7480
mp 7071 7113 7481
intro 7482
mp 7112 2296 7483
intro 7484
gen 7485
mp 7091 7105 7486
intro 7487
dne 7488
intro 7489
mp 967 2296 2296
intro 7491
intro 7492
mp 969 2296 7493
intro 7494
dne 7495
mp 967 7490 7496
intro 7497
mp 868 2296 2296
intro 7499
intro 7500
mp 969 2296 7501
intro 7502
dne 7503
mp 868 7498 7504
intro 7505
mp 970 2296 2296
intro 7507
intro 7508
mp 972 2296 7509
intro 7510
dne 7511
mp 970 7506 7512
intro 7513
mp 247 2296 2296
intro 7515
intro 7516
mp 972 2296 7517
intro 7518
dne 7519
mp 247 7514 7520
intro 7521
mp 973 7522 2296
mp 7074 2296 7523
intro 7524
gen 7525
mp 975 2296 7526
intro 7527
dne 7528
mp 7067 2296 7529
intro 7530
gen 7531
mp 978 2296 7532
intro 7533
dne 7534
intro 7535
gen 7536
gen 7537
gen 7538
mp 1041 7066 7539
intro 7540
= 5 51
= 17 51
= 634 7162
imp 7544 89
all 7545
imp 7546 89
+ 7167 127
= 112 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
= 7 7162
imp 7556 89
all 7557
imp 7558 89
+ 7167 5
= 112 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7559 7565
imp 7566 89
imp 7567 2727
imp 7555 7568
* 51 112
s 7570
= 169 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 17
= 127 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
= 7 7571
imp 7585 89
all 7586
imp 7587 89
+ 7576 5
= 127 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 104
imp 7584 7597
all 7598
= 584 534
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 532 7604
imp 7605 89
= 584 689
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 688 7611
imp 7612 89
imp 7613 104
imp 7606 7614
all 7615
all 7616
all 7617
spec 702 5 2296
spec 7618 1 7619
spec 700 0 7620
spec 7599 17 7621
spec 7569 51 7622
mp 939 7623 2296
mp 247 7624 2296
intro 7625
mp 939 2296 2296
intro 7627
intro 7628
mp 941 2296 7629
intro 7630
dne 7631
mp 939 7626 7632
intro 7633
mp 927 2296 2296
intro 7635
intro 7636
mp 941 2296 7637
intro 7638
dne 7639
mp 927 7634 7640
intro 7641
mp 942 2296 2296
intro 7643
intro 7644
mp 944 2296 7645
intro 7646
dne 7647
mp 942 7642 7648
intro 7649
mp 944 2296 7517
intro 7651
dne 7652
mp 247 7650 7653
intro 7654
mp 945 7655 2296
mp 7543 2296 7656
intro 7657
gen 7658
mp 947 2296 7659
intro 7660
dne 7661
mp 7542 2296 7662
intro 7663
gen 7664
mp 950 2296 7665
intro 7666
dne 7667
intro 7668
gen 7669
gen 7670
mp 955 7541 7671
intro 7672
imp 979 89
all 7674
imp 7675 89
imp 906 7676
all 7677
imp 951 89
all 7679
imp 7680 89
ind 906
spec 7679 51 2296
spec 302 1 2296
mp 302 7683 7684
intro 7685
mp 7681 7682 7686
imp 6509 89
all 7688
imp 7689 89
spec 7688 1178 2296
* 112 584
s 7692
+ 7693 1
= 7694 5747
imp 7695 89
all 7696
imp 7697 89
+ 5752 7692
= 17 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7698 7704
imp 7705 89
imp 7706 89
imp 6474 7707
imp 7708 89
imp 7709 89
imp 247 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 1029 7718
* 112 591
s 7720
+ 7721 1
= 7722 874
imp 7723 89
all 7724
imp 7725 89
+ 879 7720
= 17 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7726 7732
imp 7733 89
imp 7734 89
imp 5533 7735
imp 7736 89
imp 7737 89
imp 247 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 1278 7746
all 7747
spec 902 17 2296
spec 7748 5 7749
spec 7719 1 7750
mp 860 7751 2296
mp 899 7691 7752
intro 7753
mp 7690 2296 7754
intro 7755
gen 7756
mp 905 2296 7757
intro 7758
dne 7759
intro 7760
gen 7761
mp 7678 7687 7762
gen 7763
mp 908 7673 7764
intro 7765
* 127 584
s 7767
+ 7768 1
= 7769 5747
imp 7770 89
all 7771
imp 7772 89
+ 5752 7767
= 17 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 89
imp 6474 7782
imp 7783 89
imp 7784 89
imp 247 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
* 267 591
s 7794
+ 7795 1
= 7796 4567
imp 7797 89
all 7798
imp 7799 89
+ 4572 7794
= 17 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
imp 7808 89
imp 6591 7809
imp 7810 89
imp 7811 89
imp 247 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
= 7 453
imp 7821 89
all 7822
imp 7823 89
* 1 453
+ 7825 5
= 584 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7824 7831
imp 7832 89
imp 7833 266
imp 4559 7834
all 7835
all 7836
imp 7837 89
imp 7808 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 600 266
imp 4604 7846
all 7847
all 7848
imp 7849 89
imp 6691 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
= 795 764
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 761 7863
imp 7864 89
imp 7865 266
imp 755 7866
all 7867
all 7868
imp 7869 89
imp 751 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
all 7878
all 7879
spec 787 5 2296
spec 7880 1 7881
spec 785 371 7882
spec 7858 5068 7883
* 584 762
s 7885
+ 7886 1
= 7887 4613
imp 7888 89
all 7889
imp 7890 89
+ 4618 7885
= 17 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
imp 7899 89
imp 6679 7900
imp 7901 89
imp 7902 89
imp 247 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 4663 1524
all 7912
all 7913
* 591 795
s 7915
+ 7916 1
= 7917 4669
imp 7918 89
all 7919
imp 7920 89
+ 4674 7915
= 17 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7921 7927
imp 7928 89
imp 7929 89
imp 7914 7930
imp 7931 89
imp 7932 89
imp 247 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
= 112 240
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 238 7946
imp 7947 89
= 267 1139
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 1138 7953
imp 7954 89
imp 7098 7955
imp 4604 7956
all 7957
all 7958
= 112 7892
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7891 7964
imp 7965 89
imp 7966 89
imp 7959 7967
imp 7968 89
imp 7969 89
imp 7948 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
spec 7939 5 2296
spec 7973 1 2296
= 232 7571
imp 7978 89
all 7979
imp 7980 89
+ 7576 51
= 127 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
= 304 861
imp 7990 89
all 7991
imp 7992 89
= 304 1399
imp 7994 89
all 7995
imp 7996 89
* 51 127
s 7998
= 7 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 5
= 267 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
imp 8012 7567
imp 7997 8013
spec 7836 0 2296
spec 8014 51 8015
spec 308 267 2296
mp 7993 8016 8017
mp 7989 8018 2296
mp 247 2296 8019
= 5 591
imp 8021 89
* 271 267
s 8023
= 1057 8024
imp 8025 89
all 8026
imp 8027 89
* 1 8024
+ 8029 1055
= 584 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8028 8035
imp 8036 89
+ 271 1
= 8038 1921
imp 8039 89
all 8040
imp 8041 89
+ 7219 1
= 8043 2410
imp 8044 89
all 8045
imp 8046 89
* 7219 584
s 8048
= 7 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 5
= 591 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
* 7219 127
s 8063
= 7 8064
imp 8065 89
all 8066
imp 8067 89
* 1 8064
+ 8069 5
= 267 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
imp 8062 8077
imp 8047 8078
* 1 762
imp 771 7833
imp 4663 8081
all 8082
spec 8083 6 2296
spec 8079 8080 8084
= 8043 6
imp 8086 89
all 8087
imp 8088 89
imp 7272 8089
spec 175 6 2296
spec 8090 591 8091
mp 1130 8092 2296
mp 8042 8085 8093
= 737 795
imp 8095 89
all 8096
imp 8097 89
* 371 584
s 8099
= 7 8100
imp 8101 89
all 8102
imp 8103 89
* 1 8100
+ 8105 5
= 591 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
= 1134 8049
imp 8114 89
all 8115
imp 8116 89
+ 8054 1132
= 591 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8117 8123
imp 8124 89
imp 8113 8125
imp 8098 8126
* 271 591
s 8128
= 1511 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 1509
= 762 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
imp 771 8142
imp 1900 8143
all 8144
spec 8145 5 2296
spec 8127 1 8146
mp 1130 8147 2296
all 8083
imp 4721 805
all 8150
all 8151
= 737 2410
imp 8153 89
all 8154
imp 8155 89
imp 696 8113
imp 8156 8157
imp 8152 8158
= 169 3446
imp 8160 89
all 8161
imp 8162 89
* 168 795
s 8164
= 7 8165
imp 8166 89
all 8167
imp 8168 89
* 1 8165
+ 8170 5
= 1131 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8169 8176
imp 8177 89
imp 8178 771
imp 8163 8179
all 8180
all 8181
imp 7833 771
imp 4663 8183
imp 8182 8184
all 8185
* 168 1131
s 8187
= 7 8188
imp 8189 89
all 8190
imp 8191 89
* 1 8188
+ 8193 5
= 1508 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8192 8199
imp 8200 89
imp 8201 804
imp 583 8202
all 8203
all 8204
imp 600 804
imp 812 8206
imp 8205 8207
all 8208
all 8209
* 168 1508
s 8211
= 7 8212
imp 8213 89
all 8214
imp 8215 89
* 1 8212
+ 8217 5
= 1770 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8216 8223
imp 8224 89
= 1131 593
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 590 8230
imp 8231 89
imp 8225 8232
imp 583 8233
all 8234
all 8235
= 762 715
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 713 8241
imp 8242 89
imp 8243 8178
imp 812 8244
imp 8236 8245
all 8246
all 8247
all 8248
* 168 1770
s 8250
= 7 8251
imp 8252 89
all 8253
imp 8254 89
* 1 8251
+ 8256 5
= 1901 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 8255 8262
imp 8263 89
imp 8264 600
imp 583 8265
all 8266
all 8267
imp 819 8201
imp 812 8269
imp 8268 8270
all 8271
all 8272
all 8273
all 8274
= 2046 797
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 794 8280
imp 8281 89
imp 8282 600
imp 583 8283
all 8284
all 8285
= 1770 593
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 590 8291
imp 8292 89
imp 819 8293
imp 812 8294
imp 8286 8295
all 8296
all 8297
all 8298
all 8299
all 8300
spec 828 267 2296
spec 8301 127 8302
spec 8275 112 8303
spec 8249 17 8304
spec 8210 1399 8305
spec 8186 5 8306
spec 8159 1 8307
mp 8149 8308 2296
mp 4559 8309 2296
mp 266 8310 2296
mp 7833 8148 8311
mp 8037 8094 8312
intro 8313
= 25 762
imp 8315 89
all 8316
imp 8317 89
imp 1616 89
imp 8319 7272
imp 121 8320
spec 210 5 2296
spec 8321 591 8322
= 737 6
imp 8324 89
all 8325
imp 8326 89
imp 8327 121
spec 340 5 2296
spec 8328 591 8329
mp 4559 8330 2296
mp 8318 8323 8331
mp 8022 8332 2296
mp 1130 8314 8333
mp 1069 2296 8334
intro 8335
* 17 1131
s 8337
+ 8338 1
s 6
* 8340 127
s 8341
= 8339 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 8337
= 267 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
subst 2660 5 591 2296 3014
* 4725 127
s 8357
= 1134 8358
imp 8359 89
all 8360
imp 8361 89
* 1 8358
+ 8363 1132
= 267 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8362 8369
imp 8370 89
* 1921 112
s 8372
= 7 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 5
= 127 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
= 4713 8373
imp 8387 89
all 8388
imp 8389 89
+ 8378 591
= 127 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8390 8396
imp 8397 89
+ 1921 1
* 2410 127
s 8400
= 8399 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 762
= 267 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
= 7 8401
imp 8415 89
all 8416
imp 8417 89
+ 8406 5
= 267 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8418 8424
imp 8425 89
imp 8426 3153
imp 8414 8427
* 2472 267
s 8429
= 169 8430
imp 8431 89
all 8432
imp 8433 89
* 1 8430
+ 8435 17
= 584 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
= 7 8430
imp 8444 89
all 8445
imp 8446 89
+ 8435 5
= 584 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
imp 8455 104
imp 8443 8456
all 8457
= 169 8100
imp 8459 89
all 8460
imp 8461 89
+ 8105 17
= 591 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8462 8468
imp 8469 89
imp 8113 104
imp 8470 8471
all 8472
all 8473
= 762 534
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 532 8479
imp 8480 89
= 762 689
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 688 8486
imp 8487 89
imp 8488 104
imp 8481 8489
all 8490
all 8491
all 8492
spec 702 112 2296
spec 8493 17 8494
spec 8474 591 8495
spec 8458 584 8496
spec 8428 1 8497
* 1921 267
s 8499
= 4713 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 591
= 584 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
= 8399 1921
imp 8514 89
all 8515
imp 8516 89
+ 2410 1
= 8518 2410
imp 8519 89
all 8520
imp 8521 89
* 2410 584
s 8523
= 7 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 5
= 591 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
imp 8537 8426
imp 8522 8538
spec 8083 591 2296
spec 8539 584 8540
spec 92 1399 2296
mp 8517 8541 8542
mp 8513 8543 2296
mp 8398 8498 8544
= 169 497
imp 8546 89
all 8547
imp 8548 89
* 1 497
+ 8550 17
= 267 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8549 8556
imp 8557 89
subst 8558 5 591 2296 2296
mp 8386 8545 8559
subst 8371 584 1 8560 2296
subst 8355 591 5 8356 8561
mp 1069 2296 8562
intro 8563
mp 8022 8336 8564
intro 8565
dne 8566
intro 8567
intro 8568
gen 8569
gen 8570
mp 6591 2296 8571
mp 7808 8572 2296
intro 8573
mp 7811 8020 8574
intro 8575
mp 7814 7977 8576
intro 8577
mp 7975 7976 8578
intro 8579
intro 8580
mp 7837 2296 2296
intro 8582
intro 8583
mp 7839 2296 8584
intro 8585
dne 8586
mp 7837 8581 8587
intro 8588
mp 7808 2296 2296
intro 8590
intro 8591
mp 7839 2296 8592
intro 8593
dne 8594
mp 7808 8589 8595
intro 8596
mp 7840 8597 2296
mp 7941 2296 8598
intro 8599
gen 8600
mp 7842 2296 8601
intro 8602
dne 8603
mp 7911 2296 8604
intro 8605
gen 8606
mp 7845 7884 8607
intro 8608
dne 8609
intro 8610
mp 751 2296 2296
intro 8612
intro 8613
mp 850 2296 8614
intro 8615
dne 8616
mp 751 8611 8617
intro 8618
mp 848 2296 2296
intro 8620
intro 8621
mp 850 2296 8622
intro 8623
dne 8624
mp 848 8619 8625
intro 8626
mp 851 2296 2296
intro 8628
intro 8629
mp 853 2296 8630
intro 8631
dne 8632
mp 851 8627 8633
intro 8634
mp 853 2296 7517
intro 8636
dne 8637
mp 247 8635 8638
intro 8639
mp 854 8640 2296
mp 7820 2296 8641
intro 8642
gen 8643
mp 856 2296 8644
intro 8645
dne 8646
mp 7793 2296 8647
intro 8648
gen 8649
mp 859 2296 8650
intro 8651
dne 8652
intro 8653
gen 8654
gen 8655
gen 8656
mp 903 7766 8657
intro 8658
* 371 591
s 8660
= 7 8661
imp 8662 89
all 8663
imp 8664 89
* 1 8661
+ 8666 5
= 762 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8665 8672
imp 8673 89
imp 8674 89
all 8675
imp 804 89
all 8677
imp 8678 89
= 1131 259
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 257 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
all 8689
spec 408 584 2296
spec 8690 267 8691
spec 8679 5 8692
= 169 8661
imp 8694 89
all 8695
imp 8696 89
+ 8666 17
= 762 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8697 8703
imp 8704 89
* 633 762
s 8706
= 7 8707
imp 8708 89
all 8709
imp 8710 89
* 1 8707
+ 8712 5
= 795 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8711 8718
imp 8719 89
* 633 584
s 8721
= 169 8722
imp 8723 89
all 8724
imp 8725 89
* 1 8722
+ 8727 17
= 591 8728
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 8726 8733
imp 8734 89
= 7 8722
imp 8736 89
all 8737
imp 8738 89
+ 8727 5
= 591 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8739 8745
imp 8746 89
imp 8747 104
imp 8735 8748
* 635 591
s 8750
= 169 8751
imp 8752 89
all 8753
imp 8754 89
* 1 8751
+ 8756 17
= 762 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8755 8762
imp 8763 89
= 7 8751
imp 8765 89
all 8766
imp 8767 89
+ 8756 5
= 762 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
imp 8776 104
imp 8764 8777
all 8778
* 371 762
s 8780
= 169 8781
imp 8782 89
all 8783
imp 8784 89
* 1 8781
+ 8786 17
= 795 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8785 8792
imp 8793 89
= 7 8781
imp 8795 89
all 8796
imp 8797 89
+ 8786 5
= 795 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8806 104
imp 8794 8807
all 8808
all 8809
= 1131 534
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 532 8815
imp 8816 89
= 1131 689
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 688 8822
imp 8823 89
imp 8824 104
imp 8817 8825
all 8826
all 8827
all 8828
spec 702 267 2296
spec 8829 127 8830
spec 8810 17 8831
spec 8779 1 8832
spec 8749 5 8833
= 737 127
imp 8835 89
all 8836
imp 8837 89
= 634 267
imp 8839 89
all 8840
imp 8841 89
imp 8720 8747
imp 8842 8843
imp 755 8179
all 8845
spec 8846 17 2296
spec 8844 1 8847
mp 8838 8848 2296
mp 8674 8849 2296
mp 7218 8834 8850
mp 7405 8851 2296
subst 8720 1 5 8852 2296
mp 8705 2296 8853
intro 8854
gen 8855
mp 8676 8693 8856
intro 8857
dne 8858
intro 8859
intro 8860
intro 8861
gen 8862
gen 8863
gen 8864
gen 8865
gen 8866
gen 8867
gen 8868
mp 829 8659 8869
intro 8870
imp 436 356
imp 317 8872
all 8873
+ 267 17
+ 8875 1
= 8876 5
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
imp 8883 89
imp 317 8884
imp 8885 89
imp 8886 89
all 8887
+ 584 112
+ 8889 1
= 8890 5
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 359 8895
imp 8896 89
imp 8897 89
imp 317 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
spec 369 113 2296
spec 8903 5 8904
imp 804 266
imp 983 8906
all 8907
all 8908
imp 8909 89
imp 1226 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 771 722
imp 755 8919
all 8920
all 8921
imp 8922 89
all 8923
imp 3744 356
imp 317 8925
all 8926
= 1500 5
imp 8928 89
all 8929
imp 8930 89
imp 804 722
imp 983 8932
all 8933
all 8934
imp 8935 89
all 8936
imp 8937 89
imp 8931 8938
imp 8927 8939
imp 317 8940
imp 8178 722
imp 583 8942
all 8943
all 8944
imp 8945 89
all 8946
imp 8947 89
imp 3857 8948
imp 359 8949
imp 317 8950
all 8951
= 1508 593
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 590 8957
imp 8958 89
imp 8959 722
imp 583 8960
all 8961
all 8962
imp 8963 89
all 8964
imp 8965 89
imp 7268 8966
imp 359 8967
imp 317 8968
all 8969
all 8970
spec 735 127 2296
spec 8971 112 8972
spec 8952 17 8973
spec 8941 1 8974
mp 317 8975 2296
mp 8874 8976 2296
= 1119 8875
imp 8978 89
all 8979
imp 8980 89
= 1500 8889
imp 8982 89
all 8983
imp 8984 89
imp 8894 8931
imp 8985 8986
imp 108 3857
imp 3822 8988
all 8989
spec 125 127 2296
spec 8990 6044 8991
spec 8987 1 8992
= 6044 6044
spec 8979 5 2296
refl 6044
law 8996
mp 8994 8995 8997
intro 8998
mp 8981 8993 8999
mp 8880 9000 2296
mp 3740 8977 9001
= 3341 1152
imp 9003 89
all 9004
imp 9005 89
+ 1157 267
= 17 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
imp 8178 266
imp 1130 9015
all 9016
all 9017
imp 9018 89
imp 9014 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
* 635 112
s 9028
= 634 9029
imp 9030 89
all 9031
imp 9032 89
* 1 9029
+ 9034 127
= 5 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9033 9040
imp 9041 89
= 127 7826
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 7824 9047
imp 9048 89
= 112 7826
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
imp 7824 9054
imp 9055 89
imp 9049 9056
imp 983 9057
all 9058
all 9059
imp 9060 89
imp 9042 9061
imp 9062 89
imp 9063 89
all 9064
imp 3744 488
imp 317 9066
all 9067
= 8 584
imp 9069 89
all 9070
imp 9071 89
imp 9072 569
imp 317 9073
all 9074
* 861 127
s 9076
= 169 9077
imp 9078 89
all 9079
imp 9080 89
* 1 9077
+ 9082 17
= 5 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9081 9088
imp 9089 89
= 267 593
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 590 9095
imp 9096 89
imp 9097 607
imp 1130 9098
all 9099
all 9100
imp 9101 89
imp 9090 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 352 9107
imp 9075 9108
imp 565 9109
imp 352 440
imp 317 9111
all 9112
= 5 7398
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 7397 9118
imp 9119 89
= 584 764
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 761 9125
imp 9126 89
= 112 764
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 761 9132
imp 9133 89
imp 9127 9134
imp 583 9135
all 9136
all 9137
imp 9138 89
imp 9120 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 436 9144
imp 9113 9145
imp 432 9146
all 9147
spec 623 1 2296
spec 622 5 9149
spec 9148 112 9150
spec 9110 17 9151
mp 313 9152 2296
mp 9068 9153 2296
= 8890 17
imp 9155 89
all 9156
imp 9157 89
= 113 8889
imp 9159 89
all 9160
imp 9161 89
+ 591 127
= 128 9163
imp 9164 89
all 9165
imp 9166 89
+ 9163 1
= 9168 5
imp 9169 89
all 9170
imp 9171 89
imp 9172 707
imp 9167 9173
imp 108 3740
imp 4004 9175
all 9176
spec 125 17 2296
spec 9177 8875 9178
spec 9174 5 9179
+ 17 267
= 9181 8875
spec 9160 267 2296
spec 5992 267 5993
mp 9182 9183 9184
intro 9185
mp 9162 9180 9186
mp 9158 9187 2296
mp 117 9154 9188
imp 8201 266
imp 1395 9190
all 9191
all 9192
imp 9193 89
imp 2359 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
spec 9200 1 2296
imp 804 9056
imp 983 9204
all 9205
all 9206
imp 9207 89
imp 9042 9208
imp 9209 89
spec 9022 17 2296
mp 9042 2296 2296
= 267 8106
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 8104 9217
imp 9218 89
= 127 8106
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 8104 9224
imp 9225 89
imp 9219 9226
imp 7264 9227
= 267 764
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 761 9233
imp 9234 89
imp 9127 9235
imp 1395 9236
all 9237
spec 9238 5 2296
spec 9228 1 9239
mp 983 9240 2296
* 371 795
s 9242
= 7 9243
imp 9244 89
all 9245
imp 9246 89
* 1 9243
+ 9248 5
= 1131 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9247 9254
imp 9255 89
imp 9256 9219
imp 7264 9257
imp 8201 9127
imp 1395 9259
all 9260
spec 9261 5 2296
spec 9258 1 9262
mp 983 9263 2296
mp 804 9264 2296
mp 9049 9241 9265
intro 9266
intro 9267
gen 9268
gen 9269
mp 9207 9212 9270
intro 9271
mp 9210 9211 9272
intro 9273
mp 9024 9203 9274
intro 9275
intro 9276
mp 9060 2296 2296
intro 9278
intro 9279
mp 9062 2296 9280
intro 9281
dne 9282
mp 9060 9277 9283
intro 9284
intro 9212
intro 9286
mp 9062 2296 9287
intro 9288
dne 9289
mp 9042 9285 9290
intro 9291
mp 9063 9292 2296
mp 9202 2296 9293
intro 9294
gen 9295
mp 9065 9189 9296
intro 9297
dne 9298
mp 9027 2296 9299
intro 9300
gen 9301
mp 8924 9002 9302
intro 9303
dne 9304
intro 9305
mp 8880 2296 2296
intro 9307
intro 9308
mp 8882 2296 9309
intro 9310
dne 9311
mp 8880 9306 9312
intro 9313
mp 8874 2296 2296
intro 9315
intro 9316
mp 8882 2296 9317
intro 9318
dne 9319
mp 8874 9314 9320
intro 9321
mp 8883 2296 2296
intro 9323
intro 9324
mp 8885 2296 9325
intro 9326
dne 9327
mp 8883 9322 9328
intro 9329
mp 317 2296 2296
intro 9331
intro 9332
mp 8885 2296 9333
intro 9334
dne 9335
mp 317 9330 9336
intro 9337
mp 8886 9338 2296
mp 8918 2296 9339
intro 9340
gen 9341
mp 8888 8905 9342
intro 9343
dne 9344
gen 9345
gen 9346
gen 9347
gen 9348
mp 788 8871 9349
intro 9350
= 169 127
imp 9352 89
all 9353
imp 9354 89
imp 771 9056
imp 9355 9356
all 9357
all 9358
imp 9359 89
all 9360
imp 9361 89
imp 352 9362
all 9363
= 25 17
imp 9365 89
all 9366
imp 9367 89
spec 9363 5 2296
spec 92 5 2296
mp 9368 9369 9370
intro 9371
= 169 633
imp 9373 89
all 9374
imp 9375 89
imp 9376 9356
all 9377
all 9378
imp 9379 89
all 9380
imp 9381 89
imp 495 9382
imp 9363 9383
all 9384
= 2 17
imp 9386 89
all 9387
imp 9388 89
imp 251 723
all 9390
all 9391
imp 9392 89
all 9393
imp 9394 89
imp 9389 9395
ind 9363
= 0 259
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 257 9402
imp 9403 89
imp 7833 9404
imp 251 9405
all 9406
all 9407
spec 9393 0 2296
= 169 17
imp 9410 89
all 9411
imp 9412 89
spec 181 5 2296
= 737 0
imp 9415 89
all 9416
imp 9417 89
imp 97 7272
imp 9418 9419
spec 7285 0 7286
spec 9420 5 9421
mp 251 9422 2296
spec 97 5 2296
mp 9389 9423 9424
mp 9413 9414 9425
intro 9426
dne 9427
intro 9428
intro 9429
gen 9430
gen 9431
mp 9408 9409 9432
intro 9433
intro 9434
mp 9396 9397 9435
mp 352 2296 2296
= 169 635
imp 9438 89
all 9439
imp 9440 89
imp 804 607
imp 9441 9442
all 9443
all 9444
imp 9445 89
all 9446
imp 9447 89
imp 8113 89
all 9449
imp 771 89
all 9451
imp 9452 89
= 795 259
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 257 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
all 9463
spec 408 267 2296
spec 9464 127 9465
spec 9453 5 9466
imp 8178 9134
imp 865 9468
all 9469
all 9470
imp 9471 89
all 9472
imp 9473 89
* 633 267
s 9475
= 169 9476
imp 9477 89
all 9478
imp 9479 89
* 1 9476
+ 9481 17
= 5 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9480 9487
imp 9488 89
imp 9235 9134
imp 755 9490
all 9491
all 9492
imp 9493 89
imp 9489 9494
imp 9495 89
imp 9496 89
all 9497
imp 3744 3752
imp 317 9499
all 9500
* 635 584
s 9502
= 169 9503
imp 9504 89
all 9505
imp 9506 89
* 1 9503
+ 9508 17
= 5 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9507 9514
imp 9515 89
= 584 797
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 794 9521
imp 9522 89
= 112 797
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 794 9528
imp 9529 89
imp 9523 9530
imp 983 9531
all 9532
all 9533
imp 9534 89
imp 9516 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 3744 9540
imp 9501 9541
imp 6836 9542
= 304 584
imp 9544 89
all 9545
imp 9546 89
imp 352 3777
imp 317 9548
all 9549
= 5 8698
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 8697 9555
imp 9556 89
= 591 8171
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 8169 9562
imp 9563 89
= 112 8171
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 8169 9569
imp 9570 89
imp 9564 9571
imp 583 9572
all 9573
all 9574
imp 9575 89
imp 9557 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9072 9581
imp 9550 9582
imp 9547 9583
all 9584
= 762 593
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 590 9590
imp 9591 89
imp 9592 607
imp 583 9593
all 9594
all 9595
imp 9596 89
imp 579 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 352 9602
imp 572 9603
imp 565 9604
all 9605
all 9606
spec 623 5 2296
spec 9607 112 9608
spec 9585 17 9609
spec 9543 1 9610
mp 432 9611 2296
= 8 591
imp 9613 89
all 9614
imp 9615 89
imp 9616 3752
imp 317 9617
spec 9618 1 2296
mp 317 9619 2296
= 128 584
imp 9621 89
all 9622
imp 9623 89
= 25 267
imp 9625 89
all 9626
imp 9627 89
imp 3740 108
imp 9628 9629
spec 125 1 2296
spec 124 112 9631
spec 9630 267 9632
mp 436 9633 2296
mp 9624 9634 2296
mp 9072 9620 9635
intro 9636
intro 9637
gen 9638
mp 443 9612 9639
= 1762 127
imp 9641 89
all 9642
imp 9643 89
imp 7268 108
imp 8318 9645
spec 124 584 9631
spec 9646 112 9647
* 633 591
s 9649
= 7 9650
imp 9651 89
all 9652
imp 9653 89
* 1 9650
+ 9655 5
= 762 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9654 9661
imp 9662 89
= 8 762
imp 9664 89
all 9665
imp 9666 89
imp 9663 9667
= 8 795
imp 9669 89
all 9670
imp 9671 89
imp 804 9672
all 9673
= 8 1131
imp 9675 89
all 9676
imp 9677 89
imp 8686 9678
all 9679
all 9680
spec 628 584 2296
spec 9681 267 9682
spec 9674 17 9683
spec 9668 1 9684
mp 8113 9685 2296
mp 9616 9648 9686
mp 9644 9687 2296
mp 436 9640 9688
imp 8201 9530
imp 5741 9690
all 9691
all 9692
imp 9693 89
all 9694
imp 9695 89
spec 9694 1 2296
= 5 267
imp 9698 89
= 737 591
imp 9700 89
all 9701
imp 9702 89
= 584 8799
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 8798 9708
imp 9709 89
= 127 8799
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 8798 9715
imp 9716 89
imp 9710 9717
imp 9703 9718
= 267 8171
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 8169 9724
imp 9725 89
imp 9564 9726
imp 1130 9727
all 9728
spec 9729 5 2296
spec 9719 1 9730
mp 755 9731 2296
* 371 1131
s 9733
= 7 9734
imp 9735 89
all 9736
imp 9737 89
* 1 9734
+ 9739 5
= 1508 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9738 9745
imp 9746 89
imp 9747 9710
imp 9703 9748
imp 8225 9564
imp 1130 9750
all 9751
spec 9752 5 2296
spec 9749 1 9753
mp 755 9754 2296
mp 8178 9755 2296
mp 9235 9732 9756
intro 9757
= 25 584
imp 9759 89
all 9760
imp 9761 89
spec 8321 267 8322
spec 8328 267 8329
mp 865 9764 2296
mp 9762 9763 9765
mp 9699 9766 2296
mp 755 9758 9767
mp 9134 2296 9768
intro 9769
* 6 762
s 9771
= 169 9772
imp 9773 89
all 9774
imp 9775 89
* 1 9772
+ 9777 17
= 127 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9776 9783
imp 9784 89
subst 2660 5 267 2296 3014
* 861 795
s 9787
= 7 9788
imp 9789 89
all 9790
imp 9791 89
* 1 9788
+ 9793 5
= 1131 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9792 9799
imp 9800 89
* 1399 762
s 9802
= 7 9803
imp 9804 89
all 9805
imp 9806 89
* 1 9803
+ 9808 5
= 127 9809
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9807 9814
imp 9815 89
= 634 9788
imp 9817 89
all 9818
imp 9819 89
+ 9793 127
= 1131 9821
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 9820 9826
imp 9827 89
* 1399 1131
s 9829
= 3341 9830
imp 9831 89
all 9832
imp 9833 89
* 1 9830
+ 9835 267
= 1508 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9834 9841
imp 9842 89
= 7 9830
imp 9844 89
all 9845
imp 9846 89
+ 9835 5
= 1508 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9847 9853
imp 9854 89
imp 9855 3745
imp 9843 9856
* 1921 1508
s 9858
= 169 9859
imp 9860 89
all 9861
imp 9862 89
* 1 9859
+ 9864 17
= 1770 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9863 9870
imp 9871 89
= 7 9859
imp 9873 89
all 9874
imp 9875 89
+ 9864 5
= 1770 9877
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 9876 9882
imp 9883 89
imp 9884 104
imp 9872 9885
all 9886
* 371 1770
s 9888
= 169 9889
imp 9890 89
all 9891
imp 9892 89
* 1 9889
+ 9894 17
= 1901 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9893 9900
imp 9901 89
= 7 9889
imp 9903 89
all 9904
imp 9905 89
+ 9894 5
= 1901 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9906 9912
imp 9913 89
imp 9914 104
imp 9902 9915
all 9916
all 9917
= 2046 534
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 532 9923
imp 9924 89
= 2046 689
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 688 9930
imp 9931 89
imp 9932 104
imp 9925 9933
all 9934
all 9935
all 9936
spec 702 795 2296
spec 9937 762 9938
spec 9918 267 9939
spec 9887 112 9940
spec 9857 1 9941
mp 9828 9942 2296
mp 9801 9943 2296
subst 9816 112 1 9944 2296
intro 9945
* 6 1131
s 9947
= 169 9948
imp 9949 89
all 9950
imp 9951 89
* 1 9948
+ 9953 17
= 1508 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9952 9959
imp 9960 89
= 1 584
refl 267
law 9963
subst 9962 267 5 9786 9964
subst 9961 5 267 9965 2296
mp 9801 9946 9966
subst 9785 267 5 9786 9967
mp 9134 2296 9968
intro 9969
mp 9699 9770 9970
intro 9971
dne 9972
intro 9973
intro 9974
gen 9975
gen 9976
mp 9471 9697 9977
intro 9978
intro 9979
mp 9493 2296 2296
intro 9981
intro 9982
mp 9495 2296 9983
intro 9984
dne 9985
mp 9493 9980 9986
intro 9987
mp 9489 2296 2296
intro 9989
intro 9990
mp 9495 2296 9991
intro 9992
dne 9993
mp 9489 9988 9994
intro 9995
mp 9496 9996 2296
mp 9696 2296 9997
intro 9998
gen 9999
mp 9498 9689 10000
intro 10001
dne 10002
mp 9474 2296 10003
intro 10004
gen 10005
mp 9450 9467 10006
intro 10007
dne 10008
mp 9448 2296 10009
intro 10010
gen 10011
mp 9361 9437 10012
intro 10013
dne 10014
intro 10015
= 25 168
imp 10017 89
all 10018
imp 10019 89
imp 186 108
imp 10020 10021
spec 124 193 9631
spec 10022 17 10023
spec 102 1 2296
mp 102 10024 10025
mp 495 10026 2296
mp 352 10016 10027
intro 10028
intro 10029
gen 10030
mp 9385 9436 10031
mp 9364 9372 10032
intro 10033
intro 10034
intro 10035
gen 10036
gen 10037
gen 10038
gen 10039
mp 736 9351 10040
intro 10041
+ 542 5
= 10043 267
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 688 10048
imp 10049 89
+ 542 17
= 10051 267
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 532 10056
imp 10057 89
= 737 9476
imp 10059 89
all 10060
imp 10061 89
* 9476 1
+ 10063 112
= 10064 584
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
imp 10062 10069
imp 10070 89
= 7 9476
imp 10072 89
all 10073
imp 10074 89
+ 10063 5
= 10076 584
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10083 1616
imp 10071 10084
* 9503 1
+ 10086 17
= 10087 591
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 9507 10092
imp 10093 89
= 7 9503
imp 10095 89
all 10096
imp 10097 89
+ 10086 5
= 10099 591
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10098 10104
imp 10105 89
imp 10106 104
imp 10094 10107
all 10108
= 659 762
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 658 10114
imp 10115 89
= 377 762
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 375 10121
imp 10122 89
imp 10123 104
imp 10116 10124
all 10125
all 10126
spec 678 127 2296
spec 10127 252 10128
spec 10109 5 10129
spec 10085 1 10130
+ 9481 5
= 584 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10075 10137
imp 10138 89
imp 10139 10083
* 586 1
+ 10141 5
= 10142 591
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 590 10147
imp 10148 89
imp 600 10149
all 10150
= 762 259
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 257 10156
imp 10157 89
= 391 762
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 257 10163
imp 10164 89
imp 10158 10165
all 10166
all 10167
spec 683 127 2296
spec 10168 112 10169
spec 10151 17 10170
spec 10140 5 10171
mp 541 10172 2296
mp 10058 10131 10173
spec 10140 1 10171
mp 696 10175 2296
mp 10050 10174 10176
intro 10177
intro 10178
gen 10179
gen 10180
gen 10181
gen 10182
gen 10183
mp 703 10042 10184
intro 10185
mp 257 2296 2296
intro 10187
intro 10188
mp 265 2296 10189
intro 10190
dne 10191
mp 257 2296 10192
mp 263 2296 2296
intro 10194
intro 10195
mp 265 2296 10196
intro 10197
dne 10198
spec 10053 1 2296
* 500 5
+ 10201 17
= 10202 1
subst 6950 127 259 2296 6952
= 10202 42
= 542 533
spec 66 253 2296
spec 10206 1 10207
refl 391
law 10209
subst 10205 390 258 10208 10210
subst 10203 259 127 10204 10211
mp 392 10200 10212
intro 10213
mp 10055 2296 10214
intro 10215
gen 10216
mp 262 10199 10217
intro 10218
dne 10219
mp 395 10193 10220
intro 10221
intro 10222
gen 10223
gen 10224
gen 10225
gen 10226
mp 684 10186 10227
intro 10228
imp 645 89
all 10230
+ 640 17
= 641 10232
+ 1 127
= 10234 5991
= 127 112
imp 10235 10236
= 5970 13
= 267 5
imp 10238 10239
all 10240
spec 46 112 2296
spec 10241 17 10242
spec 10237 640 10243
+ 7075 127
= 10245 1
= 584 1
* 635 1
+ 10248 112
+ 7075 112
= 10249 10250
imp 352 1616
imp 121 10252
spec 214 5 2296
spec 10253 1 10254
= 737 635
imp 10256 89
all 10257
imp 10258 89
= 634 861
imp 10260 89
all 10261
imp 10262 89
+ 1003 112
= 10264 584
+ 10248 127
= 10266 584
imp 10267 204
imp 10265 10268
imp 10263 10269
= 3341 1399
imp 10271 89
all 10272
imp 10273 89
+ 1151 127
= 10275 591
* 861 1
+ 10277 267
= 10278 591
imp 10279 204
imp 10276 10280
imp 10274 10281
all 10282
= 2347 1921
imp 10284 89
all 10285
imp 10286 89
+ 1400 267
= 10288 762
* 1399 1
+ 10290 17
= 10291 762
imp 10292 204
imp 10289 10293
imp 10287 10294
all 10295
all 10296
= 634 2410
imp 10298 89
all 10299
imp 10300 89
+ 1922 112
= 10302 795
* 1921 1
+ 10304 17
= 10305 795
imp 10306 204
imp 10303 10307
imp 10301 10308
all 10309
all 10310
all 10311
= 641 1131
= 644 1131
imp 10314 204
imp 10313 10315
imp 639 10316
all 10317
all 10318
all 10319
all 10320
spec 653 267 2296
spec 10321 127 10322
spec 10312 17 10323
spec 10297 112 10324
spec 10283 1 10325
spec 10270 5 10326
mp 10259 10327 2296
mp 645 10328 2296
mp 642 10329 2296
mp 108 10255 10330
= 3341 861
imp 10332 89
all 10333
imp 10334 89
= 10245 584
= 10249 584
imp 10337 352
imp 10336 10338
imp 10335 10339
= 2347 1399
imp 10341 89
all 10342
imp 10343 89
+ 1151 267
= 10345 591
+ 10277 127
= 10347 591
imp 10348 204
imp 10346 10349
imp 10344 10350
all 10351
= 4713 1921
imp 10353 89
all 10354
imp 10355 89
+ 1400 584
= 10357 762
imp 10358 10293
imp 10356 10359
all 10360
all 10361
spec 10312 112 10323
spec 10362 17 10363
spec 10352 5 10364
spec 10340 1 10365
mp 639 10366 2296
mp 642 10367 2296
mp 645 10368 2296
mp 204 10331 10369
subst 2660 5 1 10370 3014
subst 3124 1 5 10371 3126
refl 10232
law 10373
subst 10251 5 1 10372 10374
= 1 10264
refl 644
law 10377
subst 10376 644 267 2296 10378
subst 10247 644 10232 10375 10379
subst 10246 267 10232 10380 2296
mp 10233 10244 10381
mp 6713 2296 10382
intro 10383
gen 10384
mp 10231 2296 10385
intro 10386
dne 10387
mp 37 2296 10388
intro 10389
gen 10390
mp 662 2296 10391
intro 10392
dne 10393
intro 10394
mp 670 2296 2296
intro 10396
intro 10397
mp 672 2296 10398
intro 10399
dne 10400
mp 670 10395 10401
intro 10402
mp 375 2296 2296
intro 10404
intro 10405
mp 672 2296 10406
intro 10407
dne 10408
mp 375 10403 10409
intro 10410
mp 673 10411 2296
intro 10412
mp 663 2296 2296
intro 10414
intro 10415
mp 665 2296 10416
intro 10417
dne 10418
mp 663 10413 10419
intro 10420
mp 658 2296 2296
intro 10422
intro 10423
mp 665 2296 10424
intro 10425
dne 10426
mp 658 10421 10427
intro 10428
mp 666 10429 2296
intro 10430
intro 10431
gen 10432
gen 10433
gen 10434
gen 10435
mp 679 10229 10436
intro 10437
s 10245
+ 10439 1
= 10440 10245
imp 10441 89
all 10442
imp 10443 89
spec 181 641 2296
+ 10264 1
= 10446 10245
imp 10447 89
all 10448
imp 10449 89
= 10440 10264
imp 10451 89
all 10452
imp 10453 89
+ 7443 267
s 10455
+ 10456 1
* 861 17
+ 10458 127
= 10457 10459
imp 10460 89
all 10461
imp 10462 89
+ 10459 1
= 10464 5
imp 10465 89
all 10466
imp 10467 89
= 10457 5
imp 10469 89
all 10470
imp 10471 89
imp 10468 10472
imp 10463 10473
* 1399 127
+ 10475 584
s 10476
+ 10477 1
= 10478 17
imp 10479 89
all 10480
imp 10481 89
= 10478 5
imp 10483 89
all 10484
imp 10485 89
imp 108 10486
imp 10482 10487
all 10488
s 641
spec 125 10490 2296
spec 10489 644 10491
spec 10474 641 10492
+ 7075 635
+ 10494 1
= 10495 10264
imp 10496 89
all 10497
imp 10498 89
= 10440 10494
imp 10500 89
all 10501
imp 10502 89
+ 7443 861
= 10457 10504
imp 10505 89
all 10506
imp 10507 89
+ 10504 1
= 10509 5
imp 10510 89
all 10511
imp 10512 89
imp 10513 10472
imp 10508 10514
+ 640 633
spec 10489 10516 10491
spec 10515 644 10517
+ 7075 633
+ 10519 1
= 10520 10494
imp 10521 89
all 10522
imp 10523 89
= 10440 10519
imp 10525 89
all 10526
imp 10527 89
+ 7443 635
= 10457 10529
imp 10530 89
all 10531
imp 10532 89
+ 10529 1
= 10534 5
imp 10535 89
all 10536
imp 10537 89
imp 10538 10472
imp 10533 10539
+ 640 371
spec 10489 10541 10491
spec 10540 10516 10542
= 10490 10541
= 10439 1
imp 10545 10472
spec 110 10490 2296
spec 10546 10541 10547
= 1 10519
addS 640 112
law 10550
refl 10541
law 10552
subst 10549 10541 10490 10551 10553
mp 10544 10548 10554
mp 10528 10543 10555
+ 7075 1
= 10557 7075
imp 10558 89
all 10559
imp 10560 89
+ 7443 1
= 10562 7443
imp 10563 89
all 10564
imp 10565 89
= 3341 5
imp 10567 89
all 10568
imp 10569 89
+ 7443 5
= 10534 10571
imp 10572 89
all 10573
imp 10574 89
imp 10570 10575
imp 10566 10576
+ 10475 1
= 10578 10475
imp 10579 89
all 10580
imp 10581 89
+ 10475 17
+ 10583 1
+ 10475 5
= 10584 10585
imp 10586 89
all 10587
imp 10588 89
imp 108 10589
imp 10582 10590
all 10591
+ 8499 1
= 10593 112
imp 10594 89
all 10595
imp 10596 89
+ 8499 17
+ 10598 1
= 10599 135
imp 10600 89
all 10601
imp 10602 89
imp 108 10603
imp 10597 10604
all 10605
all 10606
spec 144 640 2296
spec 10607 640 10608
spec 10592 371 10609
spec 10577 633 10610
spec 92 640 2296
mp 10561 10611 10612
mp 639 10613 2296
mp 10524 10556 10614
mp 10503 10518 10615
+ 1003 1
= 10617 10264
imp 10618 89
all 10619
imp 10620 89
= 10495 1003
imp 10622 89
all 10623
imp 10624 89
= 10509 10458
imp 10626 89
all 10627
imp 10628 89
+ 10458 1
= 10630 5
imp 10631 89
all 10632
imp 10633 89
imp 10634 10513
imp 10629 10635
+ 10475 1399
+ 10637 1
= 10638 17
imp 10639 89
all 10640
imp 10641 89
= 10638 5
imp 10643 89
all 10644
imp 10645 89
imp 108 10646
imp 10642 10647
all 10648
spec 125 10516 2296
spec 10649 643 10650
spec 10636 644 10651
* 635 168
+ 10653 1
= 10654 1003
imp 10655 89
all 10656
imp 10657 89
= 10495 10653
imp 10659 89
all 10660
imp 10661 89
* 861 371
= 10509 10663
imp 10664 89
all 10665
imp 10666 89
+ 10663 1
= 10668 5
imp 10669 89
all 10670
imp 10671 89
imp 10672 10513
imp 10667 10673
* 633 6
spec 10649 10675 10650
spec 10674 643 10676
= 10516 10675
= 10494 1
imp 10679 10513
spec 110 10516 2296
spec 10680 10675 10681
= 1 10653
mulS 633 5
law 10684
refl 10675
law 10686
subst 10683 10675 10516 10685 10687
mp 10678 10682 10688
mp 10662 10677 10689
= 10668 1151
imp 10691 89
all 10692
imp 10693 89
imp 7272 10694
imp 7442 10695
= 4713 1399
imp 10697 89
all 10698
imp 10699 89
* 1399 17
+ 10701 1
= 10702 1400
imp 10703 89
all 10704
imp 10705 89
imp 108 10706
imp 10700 10707
all 10708
= 8399 112
imp 10710 89
all 10711
imp 10712 89
* 1921 17
+ 10714 1
= 10715 148
imp 10716 89
all 10717
imp 10718 89
imp 108 10719
imp 10713 10720
all 10721
all 10722
spec 157 633 2296
spec 10723 633 10724
spec 10709 6 10725
spec 10696 1 10726
mp 7438 10727 7476
mp 186 10728 2296
mp 10658 10690 10729
mp 10625 10652 10730
= 644 644
spec 10619 17 2296
mp 10732 10733 10378
intro 10734
mp 10621 10731 10735
mp 10499 10616 10736
mp 10454 10493 10737
= 644 641
= 10264 1
imp 10740 10468
spec 110 644 2296
spec 10741 641 10742
= 1 10245
refl 641
law 10745
subst 10744 641 267 2296 10746
subst 10740 267 641 10747 2296
mp 10739 10743 10748
mp 10450 10738 10749
mp 10444 10445 10750
intro 10751
imp 204 89
spec 631 1 2296
spec 630 5 10754
mp 10753 10755 2296
mp 186 10752 10756
intro 10757
dne 10758
intro 10759
intro 10760
intro 10761
gen 10762
gen 10763
gen 10764
gen 10765
gen 10766
gen 10767
mp 654 10438 10768
intro 10769
imp 3124 89
spec 210 1 2296
spec 209 5 10772
imp 360 352
spec 206 5 2296
spec 10774 1 10775
mp 200 10776 2296
mp 204 10773 10777
imp 1616 121
spec 110 5 2296
spec 10779 1 10780
subst 3124 1 5 2296 3126
mp 104 10781 10782
mp 108 2296 10783
intro 10784
mp 10771 10778 10785
intro 10786
gen 10787
gen 10788
mp 632 10770 10789
intro 10790
+ 5 258
= 10792 127
spec 9626 258 2296
* 5 500
+ 17 10795
= 10796 1
= 25 42
spec 15 5 2296
spec 10798 258 10799
subst 10797 259 127 10204 10800
mp 10793 10794 10801
intro 10802
mp 9628 2296 10803
intro 10804
gen 10805
mp 262 10199 10806
intro 10807
dne 10808
intro 10809
gen 10810
gen 10811
gen 10812
gen 10813
mp 629 10791 10814
intro 10815
= 7 127
imp 10817 89
all 10818
imp 10819 89
* 6 267
s 10821
* 10822 1
* 9476 17
s 10824
= 10823 10825
imp 10826 89
all 10827
imp 10828 89
imp 10820 10829
all 10830
imp 10831 89
all 10832
imp 204 440
imp 317 10834
all 10835
* 6 584
s 10837
* 10838 1
* 8100 17
s 10840
= 10839 10841
imp 10842 89
all 10843
imp 10844 89
imp 495 10845
all 10846
imp 10847 89
all 10848
imp 10849 89
imp 10836 10850
imp 432 10851
spec 514 17 2296
spec 10852 5 10853
mp 565 10854 2296
mp 572 10855 2296
+ 9481 112
= 5 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10062 10862
imp 10863 89
imp 771 9134
imp 755 10865
all 10866
all 10867
imp 10868 89
imp 10864 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
s 10201
* 499 267
+ 10876 17
* 10875 10877
+ 267 10878
= 10879 534
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 532 10884
imp 10885 89
* 9503 112
s 10887
* 9502 591
+ 10889 127
* 10888 10890
+ 591 10891
= 10892 593
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 590 10897
imp 10898 89
imp 600 10899
imp 583 10900
all 10901
all 10902
imp 10903 89
imp 10886 10904
imp 10905 89
s 390
* 252 127
+ 10908 5
* 10907 10909
+ 127 10910
spec 10872 10911 2296
= 25 499
imp 10913 89
all 10914
imp 10915 89
imp 121 8327
spec 175 5 2296
spec 10917 252 10918
= 128 499
imp 10920 89
all 10921
imp 10922 89
imp 3740 121
imp 3977 10924
imp 108 707
imp 1432 10926
all 10927
spec 125 5 2296
spec 10928 112 10929
spec 10925 252 10930
mp 3736 10931 2296
+ 7998 1
= 10933 499
imp 10934 89
all 10935
imp 10936 89
= 128 7998
imp 10938 89
all 10939
imp 10940 89
* 51 267
= 1119 10942
imp 10943 89
all 10944
imp 10945 89
+ 10942 1
= 10947 5
imp 10948 89
all 10949
imp 10950 89
imp 10951 3740
imp 10946 10952
imp 108 8931
imp 3804 10954
all 10955
spec 125 112 2296
spec 10956 7570 10957
spec 10953 252 10958
= 112 7570
imp 3745 3740
spec 110 112 2296
spec 10961 7570 10962
= 1 7998
spec 56 112 2296
refl 7570
law 10966
subst 10964 7570 112 10965 10967
mp 10960 10963 10968
mp 10941 10959 10969
= 128 127
imp 10971 89
all 10972
imp 10973 89
= 304 371
imp 10975 89
all 10976
imp 10977 89
= 304 633
imp 10979 89
all 10980
imp 10981 89
= 10947 640
imp 10983 89
all 10984
imp 10985 89
imp 3740 10986
imp 10982 10987
= 304 635
imp 10989 89
all 10990
imp 10991 89
+ 7161 1
= 10993 1003
imp 10994 89
all 10995
imp 10996 89
imp 108 10997
imp 10992 10998
all 10999
= 10993 148
imp 11001 89
all 11002
imp 11003 89
imp 108 11004
imp 565 11005
all 11006
all 11007
spec 157 51 2296
spec 11008 168 11009
spec 11000 112 11010
spec 10988 112 11011
spec 308 17 2296
mp 10978 11012 11013
spec 92 112 2296
mp 10974 11014 11015
mp 10937 10970 11016
mp 10923 10932 11017
mp 10916 10919 11018
mp 532 2296 11019
* 1 10909
+ 11021 127
* 11022 253
+ 11023 5
= 10911 11024
spec 10881 11022 2296
s 542
* 11027 10877
+ 267 11028
* 1 10877
+ 11030 267
* 11031 500
+ 11032 17
= 11029 11033
s 10063
* 9475 584
+ 11036 5
* 11035 11037
+ 584 11038
* 1 11037
+ 11040 584
* 11041 9476
+ 11042 5
= 11039 11043
all 11044
s 10086
* 9502 17
+ 11047 5
* 11046 11048
+ 17 11049
* 1 11048
+ 11051 17
* 11052 9503
+ 11053 5
= 11050 11054
all 11055
all 11056
spec 527 252 2296
spec 11057 127 11058
spec 11045 5 11059
spec 11034 1 11060
mp 11025 11026 11061
intro 11062
mp 10883 11020 11063
intro 11064
mp 10886 2296 11065
= 10141 10891
imp 11067 89
all 11068
imp 11069 89
* 8661 1
= 11071 5
imp 11072 89
all 11073
imp 11074 89
+ 762 5
= 11076 8698
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 8697 11081
imp 11082 89
imp 11075 11083
imp 8705 11084
+ 11036 112
* 10825 11086
= 169 8707
imp 11088 89
all 11089
imp 11090 89
+ 8712 17
= 795 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11091 11097
imp 11098 89
* 8707 1
= 11100 5
imp 11101 89
all 11102
imp 11103 89
+ 795 5
= 11105 11092
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11091 11110
imp 11111 89
imp 11104 11112
imp 11099 11113
all 11114
= 169 9243
imp 11116 89
all 11117
imp 11118 89
+ 9248 17
= 1131 11120
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 11119 11125
imp 11126 89
* 9243 1
= 11128 5
imp 11129 89
all 11130
imp 11131 89
+ 1131 5
= 11133 11120
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 11119 11138
imp 11139 89
imp 11132 11140
imp 11127 11141
all 11142
all 11143
= 1508 534
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 532 11149
imp 11150 89
+ 1508 5
= 11152 534
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 532 11157
imp 11158 89
imp 546 11159
imp 11151 11160
all 11161
all 11162
all 11163
spec 560 584 2296
spec 11164 267 11165
spec 11144 5 11166
spec 11115 1 11167
spec 11085 11087 11168
mp 600 11169 2296
= 10141 10888
imp 11171 89
all 11172
imp 11173 89
* 861 591
s 11175
* 11176 127
s 11177
= 11071 11178
imp 11179 89
all 11180
imp 11181 89
* 11178 5
= 11071 11183
imp 11184 89
all 11185
imp 11186 89
imp 11182 11187
= 11100 17
imp 11189 89
all 11190
imp 11191 89
= 11100 69
imp 11193 89
all 11194
imp 11195 89
imp 11192 11196
all 11197
spec 337 10822 2296
spec 11198 10825 11199
spec 11188 11086 11200
= 7 584
imp 11202 89
all 11203
imp 11204 89
* 6 591
s 11206
* 11207 1
= 11208 11178
imp 11209 89
all 11210
imp 11211 89
imp 11205 11212
spec 11213 5 2296
mp 583 11214 2296
mp 11174 11201 11215
mp 11070 11170 11216
intro 11217
intro 11218
gen 11219
gen 11220
mp 10903 11066 11221
intro 11222
mp 10906 10912 11223
intro 11224
mp 10874 2296 11225
intro 11226
gen 11227
mp 10833 10856 11228
intro 11229
dne 11230
intro 11231
intro 11232
intro 11233
gen 11234
gen 11235
gen 11236
gen 11237
mp 624 10816 11238
intro 11239
mp 532 2296 2296
intro 11241
intro 11242
mp 540 2296 11243
intro 11244
dne 11245
mp 532 2296 11246
mp 538 2296 2296
intro 11248
intro 11249
mp 540 2296 11250
intro 11251
dne 11252
+ 584 17
= 11254 10857
imp 11255 89
all 11256
imp 11257 89
= 10063 17
imp 11259 89
all 11260
+ 591 112
+ 9508 127
= 11262 11263
imp 11264 89
all 11265
imp 11266 89
* 8 9476
+ 11268 112
= 11254 11269
spec 11265 8 2296
* 18 9503
+ 11272 127
= 5991 11273
* 5 9476
+ 11275 112
= 1 591
refl 584
law 11278
subst 11277 584 11276 2296 11279
* 17 9503
+ 11281 127
+ 11282 1
= 11283 11273
* 9503 5
= 1 11285
refl 10063
law 11287
subst 11286 10063 17 2296 11288
subst 6716 17 10063 11289 6724
+ 11282 11285
= 11291 1
* 1 5078
* 5 5078
+ 268 112
+ 11294 11295
+ 5 11296
+ 3078 11297
+ 11293 11298
+ 1 11299
= 1 11273
= 11273 1
+ 11294 268
+ 5 11303
+ 3078 11304
+ 11293 11305
+ 1 11306
+ 11307 112
* 267 584
* 5 11309
* 17 11309
+ 11311 6714
+ 17 11312
+ 909 11313
+ 11310 11314
+ 5 11315
+ 11316 127
= 11317 1
+ 11306 112
+ 1 11319
+ 11315 127
+ 5 11321
= 11322 8
= 11321 1
+ 11305 112
+ 11293 11325
+ 11314 127
+ 11310 11327
+ 11310 1
= 11328 11329
= 11327 1
+ 11304 112
+ 3078 11332
+ 11313 127
+ 909 11334
+ 909 1
= 11335 11336
= 11334 1
+ 11303 112
+ 5 11339
+ 11312 127
+ 17 11341
= 11342 25
+ 11312 1
+ 6714 1
+ 11311 11345
= 11344 11346
* 584 591
* 112 11348
+ 11349 5
+ 11350 1
+ 11349 8
= 11351 11352
all 11353
spec 23 11294 2296
spec 11354 268 11355
spec 11347 112 11356
refl 11340
law 11358
subst 11343 11339 11296 11357 11359
+ 11313 1
+ 17 11344
= 11361 11362
+ 112 8
= 159 11364
all 11365
spec 23 5 2296
spec 11366 11303 11367
spec 11363 112 11368
subst 11338 11340 11297 11360 11369
refl 11333
law 11371
subst 11337 11332 11297 11370 11372
+ 11314 1
+ 909 11361
= 11374 11375
+ 4482 5
+ 11377 1
+ 4482 8
= 11378 11379
all 11380
spec 23 3078 2296
spec 11381 11304 11382
spec 11376 112 11383
subst 11331 11333 11298 11373 11384
refl 11326
law 11386
subst 11330 11325 11298 11385 11387
+ 11315 1
+ 11310 11374
= 11389 11390
* 17 11348
+ 11392 5
+ 11393 1
+ 11392 8
= 11394 11395
all 11396
spec 23 11293 2296
spec 11397 11305 11398
spec 11391 112 11399
subst 11324 11326 11299 11388 11400
refl 11320
law 11402
subst 11323 11319 11299 11401 11403
+ 11316 1
+ 5 11389
= 11405 11406
spec 23 1 2296
spec 22 11306 11408
spec 11407 112 11409
subst 11318 11320 11300 11404 11410
= 11273 10234
= 11272 1
+ 5078 267
+ 51 11414
* 13 11415
+ 5 17
+ 11309 584
+ 51 11418
* 11417 11419
= 11420 1
+ 11293 3078
+ 1 11422
+ 11423 11304
+ 11310 909
+ 5 11425
+ 11426 11313
= 11427 1
+ 11422 11304
+ 1 11429
+ 11425 11313
+ 5 11431
= 11432 8
+ 11425 1
+ 11310 11336
= 11434 11435
spec 11397 3078 11398
spec 11436 11304 11437
refl 11430
law 11439
subst 11433 11429 11306 11438 11440
+ 11426 1
+ 5 11434
= 11442 11443
spec 22 11422 11408
spec 11444 11304 11445
subst 11428 11430 11307 11441 11446
* 1 11415
* 5 11415
+ 11448 11449
* 5 11419
* 17 11419
+ 11451 11452
= 11453 1
+ 11423 11449
+ 11426 11452
= 11456 11442
= 11452 1
* 5 51
* 5 11414
+ 11459 11460
* 17 51
* 17 11418
+ 11462 11463
= 11464 1
+ 5 11460
+ 17 11463
= 11467 25
+ 11309 1
* 17 11469
+ 11311 70
= 11470 11471
* 112 8
+ 148 326
= 11473 11474
all 11475
spec 74 5 2296
spec 11476 5078 11477
spec 11472 267 11478
refl 11466
law 11480
subst 11468 11460 11303 11479 11481
+ 1 11463
= 11464 11483
refl 11461
law 11485
subst 11484 11459 5 5700 11486
subst 11465 11466 11304 11482 11487
* 17 304
+ 11462 70
= 11489 11490
spec 11476 51 11477
spec 11491 11414 11492
subst 11458 11461 11304 11488 11493
refl 11455
law 11495
subst 11457 11449 11304 11494 11496
+ 1 11452
= 11453 11498
= 11451 1
* 1 11414
+ 52 11501
* 5 11418
+ 11459 11503
= 11504 1
+ 1 11501
+ 5 11503
= 11507 8
* 5 11469
+ 11310 59
= 11509 11510
spec 74 1 2296
spec 73 5078 11512
spec 11511 267 11513
refl 11506
law 11515
subst 11508 11501 11422 11514 11516
+ 1 11503
= 11504 11518
spec 53 1 2296
refl 11502
law 11521
subst 11519 52 1 11520 11522
subst 11505 11506 11423 11517 11523
* 5 304
+ 11459 59
= 11525 11526
spec 73 51 11512
spec 11527 11414 11528
subst 11500 11502 11423 11524 11529
refl 11450
law 11531
subst 11499 11448 11423 11530 11532
subst 11454 11455 11424 11497 11533
* 11417 1
+ 59 70
= 11535 11536
spec 80 1 2296
spec 79 5 11538
spec 11537 11415 11539
subst 11421 11450 11424 11534 11540
subst 11421 11424 11307 11447 11541
* 13 9476
* 11417 9503
= 11544 11535
= 9503 1
+ 11414 51
+ 11418 51
= 11548 1
+ 51 267
+ 5078 11550
+ 11309 304
+ 51 11469
= 11552 11553
+ 11348 8
+ 11348 1
+ 5 11556
= 11555 11557
all 11558
spec 34 5078 2296
spec 11559 51 11560
spec 11554 267 11561
+ 5078 6034
+ 584 51
+ 11309 11564
= 11565 11469
+ 1 584
= 1500 11567
spec 15 267 2296
spec 11568 51 11569
refl 11563
law 11571
subst 11566 6034 11550 11570 11572
+ 11418 1
+ 11309 1500
= 11574 11575
+ 11348 5
+ 11577 1
= 11578 11555
all 11579
spec 23 5078 2296
spec 11580 267 11581
spec 11576 51 11582
subst 11549 11563 11551 11573 11583
subst 11549 11551 11415 11562 11584
s 11414
= 1 11548
+ 11414 0
s 11588
+ 11418 0
s 11590
= 11591 193
add0 11414
law 11593
refl 11589
law 11595
subst 11592 11588 11414 11594 11596
addS 11414 0
law 11598
subst 11549 11589 11586 11597 11599
refl 11547
law 11601
subst 11587 11547 11586 11600 11602
= 9503 193
= 9502 1
* 6020 267
* 11550 584
= 11607 1
+ 267 5078
spec 11568 5078 11569
+ 10942 5078
* 51 584
+ 11612 11309
+ 1 11309
= 11613 11614
spec 56 267 2296
refl 11611
law 11617
subst 11615 10942 267 11616 11618
* 11550 1
+ 55 1191
= 11620 11621
+ 51 5
* 11623 1
+ 55 59
= 11624 11625
all 11626
spec 80 51 2296
spec 11627 127 11628
spec 11622 267 11629
subst 11608 11611 11609 11619 11630
subst 11608 11609 11414 11610 11631
= 9502 3369
= 635 1
= 1 6034
= 6034 1
+ 127 0
s 11637
= 5611 193
add0 127
law 11640
refl 11638
law 11642
subst 11639 11637 127 11641 11643
addS 127 0
law 11645
subst 11636 11638 633 11644 11646
refl 6032
law 11648
subst 11635 6032 633 11647 11649
subst 11634 6032 6020 6037 11650
refl 9475
law 11652
subst 11633 633 6020 11651 11653
subst 11605 11606 11414 11632 11654
refl 9476
law 11656
subst 11604 9475 11414 11655 11657
subst 11546 11586 11547 11603 11658
subst 11546 11547 11415 11585 11659
refl 11543
law 11661
subst 11545 9476 11415 11660 11662
= 11272 9508
spec 10798 1 10799
refl 11268
law 11666
subst 11664 8 13 11665 11667
subst 11413 11543 11416 11663 11668
subst 11413 11416 11307 11542 11669
refl 11269
law 11671
subst 11412 11268 11307 11670 11672
subst 11302 11308 11300 11411 11673
subst 11301 11269 11300 11674 11672
+ 11297 11423
+ 6714 127
+ 11311 11677
+ 17 11678
+ 11679 11426
= 11680 1
+ 3078 11296
+ 11293 11682
+ 1 11683
+ 5 11684
+ 909 11678
+ 11310 11686
+ 5 11687
+ 17 11688
= 11689 1
+ 5 11683
+ 1 11691
+ 17 11687
+ 5 11693
= 11694 8
= 11693 1
+ 5 11682
+ 11293 11697
+ 17 11686
+ 11310 11699
= 11700 11329
+ 17 11336
+ 909 25
= 11702 11703
+ 5 113
= 11364 11705
all 11706
spec 34 5 2296
spec 11707 3078 11708
spec 11704 11296 11709
refl 11698
law 11711
subst 11701 11697 11298 11710 11712
+ 17 11329
+ 11310 25
= 11714 11715
spec 11707 11293 11708
spec 11716 11682 11717
subst 11696 11698 11299 11713 11718
refl 11692
law 11720
subst 11695 11691 11299 11719 11721
spec 11707 1 11708
spec 32 11683 11723
subst 11690 11692 11300 11722 11724
+ 11296 11423
+ 5 11726
+ 11678 11426
+ 17 11728
= 11729 25
= 11728 1
+ 3078 11295
+ 11293 11732
+ 1 11733
+ 11294 11734
+ 909 11677
+ 11310 11736
+ 5 11737
+ 11311 11738
= 11739 1
+ 11294 11733
+ 1 11741
+ 11311 11737
+ 5 11743
= 11744 8
= 11743 1
+ 11294 11732
+ 11293 11747
+ 11311 11736
+ 11310 11749
= 11750 11329
+ 11311 11336
+ 11311 1
+ 909 11753
= 11752 11754
+ 11349 1
+ 5 11756
= 11352 11757
all 11758
spec 34 11294 2296
spec 11759 3078 11760
spec 11755 11295 11761
refl 11748
law 11763
subst 11751 11747 11682 11762 11764
+ 11311 11329
+ 11310 11753
= 11766 11767
spec 11759 11293 11760
spec 11768 11732 11769
subst 11746 11748 11683 11765 11770
refl 11742
law 11772
subst 11745 11741 11683 11771 11773
+ 11311 8
+ 5 11753
= 11775 11776
spec 11759 1 11760
spec 11777 11733 11778
subst 11740 11742 11684 11774 11779
+ 11295 11423
+ 11294 11781
+ 11677 11426
+ 11311 11783
= 11784 11753
= 11783 1
+ 3078 112
+ 11293 11787
+ 1 11788
+ 268 11789
+ 909 127
+ 11310 11791
+ 5 11792
+ 6714 11793
= 11794 1
+ 268 11788
+ 1 11796
+ 6714 11792
+ 5 11798
= 11799 8
= 11798 1
+ 268 11787
+ 11293 11802
+ 6714 11791
+ 11310 11804
= 11805 11329
+ 6714 11336
+ 909 11345
= 11807 11808
+ 7720 8
+ 7720 1
+ 5 11811
= 11810 11812
all 11813
spec 34 268 2296
spec 11814 3078 11815
spec 11809 112 11816
refl 11803
law 11818
subst 11806 11802 11732 11817 11819
+ 6714 11329
+ 11310 11345
= 11821 11822
spec 11814 11293 11815
spec 11823 11787 11824
subst 11801 11803 11733 11820 11825
refl 11797
law 11827
subst 11800 11796 11733 11826 11828
+ 6714 8
+ 5 11345
= 11830 11831
spec 11814 1 11815
spec 11832 11788 11833
subst 11795 11797 11734 11829 11834
+ 112 11423
+ 268 11836
+ 127 11426
+ 6714 11838
= 11839 11345
= 11838 1
+ 112 11422
+ 1 11842
+ 127 11425
+ 5 11844
= 11845 8
= 11844 1
+ 112 3078
+ 11293 11848
+ 127 909
+ 11310 11850
= 11851 11329
= 128 10234
spec 15 112 2296
spec 11853 3078 11854
refl 11849
law 11856
subst 11852 11848 11787 11855 11857
+ 127 11329
+ 11310 128
= 11859 11860
+ 267 8
+ 5 1119
= 11862 11863
all 11864
spec 34 112 2296
spec 11865 11293 11866
spec 11861 3078 11867
subst 11847 11849 11788 11858 11868
refl 11843
law 11870
subst 11846 11842 11788 11869 11871
spec 11865 1 11866
spec 6027 11422 11873
subst 11841 11843 11789 11872 11874
refl 11837
law 11876
subst 11840 11836 11789 11875 11877
+ 11677 1
+ 6714 128
= 11879 11880
+ 7720 5
+ 11882 1
= 11883 11810
all 11884
spec 23 268 2296
spec 11885 112 11886
spec 11881 11423 11887
subst 11786 11837 11790 11878 11888
subst 11786 11790 11734 11835 11889
refl 11782
law 11891
subst 11785 11781 11734 11890 11892
+ 11678 1
+ 11311 11879
= 11894 11895
spec 11354 11295 11355
spec 11896 11423 11897
subst 11731 11782 11735 11893 11898
subst 11731 11735 11684 11780 11899
refl 11727
law 11901
subst 11730 11726 11684 11900 11902
+ 11679 1
+ 17 11894
= 11904 11905
spec 11366 11296 11367
spec 11906 11423 11907
subst 11681 11727 11685 11903 11908
subst 11681 11685 11300 11725 11909
+ 11297 10063
+ 11679 11285
= 11912 11904
= 11285 1
* 11415 1
* 11419 5
= 11916 1
* 11414 1
+ 55 11918
* 11418 5
+ 233 11920
= 11921 1
+ 1 11918
+ 5 11920
= 11924 8
= 11920 1
+ 5124 1191
* 11309 5
+ 11928 6307
= 11929 1
+ 11293 1191
+ 11310 6307
= 11932 11329
= 1551 3369
spec 66 267 2296
spec 11934 1 11935
refl 11931
law 11937
subst 11933 1191 3078 11936 11938
+ 1 6307
= 11929 11940
= 11928 1
* 127 3078
* 267 909
= 11944 1
* 1703 267
* 268 1
* 5 1191
= 11947 11948
spec 85 127 5901
spec 11949 267 11950
* 1097 267
* 5107 584
= 11953 3369
spec 3704 1 3705
refl 11952
law 11956
subst 11954 1097 1703 11955 11957
= 1 11953
spec 6311 1 6312
spec 5110 267 11960
subst 11959 11952 11943 11961 11957
subst 11945 11952 11946 11958 11962
subst 11945 11946 11293 11951 11963
* 267 6307
= 11965 1191
refl 5125
law 11967
subst 11966 1191 3078 11936 11968
* 11309 1
* 267 1551
= 11970 11971
spec 6311 267 6312
spec 11972 1 11973
subst 11942 5125 11943 11969 11974
subst 11942 11943 11293 11964 11975
refl 11927
law 11977
subst 11941 5124 11293 11976 11978
subst 11930 11931 11422 11939 11979
* 11418 1
+ 11970 1551
= 11981 11982
* 11577 1
* 11348 1
+ 11985 59
= 11984 11986
all 11987
spec 80 5078 2296
spec 11988 267 11989
spec 11983 1 11990
subst 11926 11927 11422 11980 11991
refl 11923
law 11993
subst 11925 11918 11422 11992 11994
+ 1 11920
= 11921 11996
spec 56 1 2296
refl 11919
law 11999
subst 11997 55 1 11998 12000
subst 11922 11923 11423 11995 12001
* 11419 1
+ 55 11981
= 12003 12004
spec 11627 11414 11628
spec 12005 1 12006
subst 11917 11919 11423 12002 12007
= 11285 64
subst 12009 9476 11415 11660 11288
subst 11914 11915 11423 12008 12010
refl 11911
law 12012
subst 11913 10063 11423 12011 12013
+ 1 11285
= 11291 12015
= 11282 1
= 11282 10234
= 11281 1
= 11281 70
refl 11275
law 12021
subst 12020 9476 11415 11660 12022
subst 12019 11449 11304 11494 12023
refl 11276
law 12025
subst 12018 11275 11304 12024 12026
subst 12017 11332 11297 11370 12027
+ 11276 10063
refl 12029
law 12030
subst 12016 11276 11297 12028 12031
subst 11292 11911 11676 12014 12032
subst 11292 11676 11300 11910 12033
subst 11292 11300 11269 11675 12034
subst 11284 10063 17 11290 12035
subst 11274 11276 584 11280 12036
mp 11270 11271 12037
intro 12038
mp 11267 2296 12039
intro 12040
gen 12041
mp 11261 2296 12042
intro 12043
dne 12044
mp 11258 2296 12045
intro 12046
gen 12047
mp 537 11253 12048
intro 12049
dne 12050
mp 551 11247 12051
intro 12052
intro 12053
intro 12054
gen 12055
gen 12056
gen 12057
gen 12058
gen 12059
mp 561 11240 12060
intro 12061
+ 2345 17
* 738 12063
+ 112 12064
= 12065 1
* 1 5084
* 1 3160
* 112 112
* 17 12069
* 1 12070
+ 17 3160
+ 5 12072
+ 12071 12073
+ 12068 12074
+ 12067 12075
+ 64 12076
* 5 12063
+ 12078 112
* 12079 633
+ 12080 17
= 1 12081
= 12081 1
+ 12071 12072
+ 12068 12084
+ 12067 12085
+ 64 12086
+ 12087 5
* 5 5068
* 127 127
* 112 12090
* 5 12091
+ 112 5074
+ 12092 12093
+ 5075 12094
+ 12089 12095
+ 3154 12096
+ 12097 17
= 12098 1
+ 12086 5
+ 64 12100
+ 12096 17
+ 3154 12102
+ 3154 1
= 12103 12104
= 12102 1
+ 12085 5
+ 12067 12107
+ 12095 17
+ 12089 12109
+ 12089 1
= 12110 12111
= 12109 1
+ 12084 5
+ 12068 12114
+ 12094 17
+ 5075 12116
+ 5075 1
= 12117 12118
= 12116 1
+ 12072 5
+ 12071 12121
+ 12093 17
+ 12092 12123
+ 12092 1
= 12124 12125
= 12123 1
+ 5 3160
+ 17 12128
+ 112 25
+ 17 113
= 12130 12131
spec 6028 5 6029
spec 12132 3160 12133
+ 3160 5
+ 17 12135
+ 5074 17
+ 112 12137
= 12138 113
+ 5074 1
+ 1 5074
= 12140 12141
spec 15 3160 2296
spec 12142 5 12143
refl 12136
law 12145
subst 12139 12135 12128 12144 12146
+ 12093 1
+ 112 12140
= 12148 12149
spec 6047 3160 6048
spec 12150 5 12151
subst 12127 12136 12129 12147 12152
subst 12127 12129 12073 12134 12153
refl 12122
law 12155
subst 12126 12121 12073 12154 12156
+ 12094 1
+ 12092 12148
= 12158 12159
* 267 267
* 127 12161
* 17 12162
+ 12163 5
+ 12164 1
+ 12163 8
= 12165 12166
all 12167
spec 23 12071 2296
spec 12168 12072 12169
spec 12160 5 12170
subst 12120 12122 12074 12157 12171
refl 12115
law 12173
subst 12119 12114 12074 12172 12174
+ 12095 1
+ 5075 12158
= 12176 12177
* 17 5078
+ 12179 5
+ 12180 1
+ 12179 8
= 12181 12182
all 12183
spec 23 12068 2296
spec 12184 12084 12185
spec 12178 5 12186
subst 12113 12115 12075 12175 12187
refl 12108
law 12189
subst 12112 12107 12075 12188 12190
+ 12096 1
+ 12089 12176
= 12192 12193
* 17 869
+ 12195 5
+ 12196 1
+ 12195 8
= 12197 12198
all 12199
spec 23 12067 2296
spec 12200 12085 12201
spec 12194 5 12202
subst 12106 12108 12076 12191 12203
refl 12101
law 12205
subst 12105 12100 12076 12204 12206
+ 12097 1
+ 3154 12192
= 12208 12209
+ 12135 1
+ 3160 8
= 12211 12212
all 12213
spec 23 64 2296
spec 12214 12086 12215
spec 12210 5 12216
subst 12099 12101 12077 12207 12217
= 12081 42
= 12080 1
+ 12068 17
+ 64 12221
* 12222 5964
+ 5075 112
+ 3154 12224
* 12225 6020
= 12226 1
+ 64 12067
+ 12228 12085
+ 3154 12089
+ 12230 1
+ 3154 12111
= 12231 12232
spec 12214 12067 12215
spec 12233 12085 12234
* 64 5964
* 12221 5964
+ 12236 12237
* 3154 6020
* 12224 6020
+ 12239 12240
= 12241 1
+ 12228 12237
+ 12230 12240
= 12244 12231
= 12240 1
+ 12068 12071
+ 12247 12072
+ 5075 12092
+ 12249 1
+ 5075 12125
= 12250 12251
spec 12184 12071 12185
spec 12252 12072 12253
* 12068 5964
* 17 5964
+ 12255 12256
* 5075 6020
* 112 6020
+ 12258 12259
= 12260 1
+ 12247 12256
+ 12249 12259
= 12263 12250
= 12259 1
+ 11462 3160
* 112 51
+ 12267 5074
= 12268 12141
spec 53 17 2296
refl 12266
law 12271
subst 12269 11462 17 12270 12272
* 112 304
+ 12267 326
= 12274 12275
* 127 8
+ 4502 1097
= 12277 12278
all 12279
spec 74 17 2296
spec 12280 51 12281
spec 12276 112 12282
subst 12265 12266 12072 12273 12283
refl 12262
law 12285
subst 12264 12256 12072 12284 12286
+ 1 12259
= 12260 12288
= 12258 1
* 12068 51
* 12068 112
+ 12291 12292
* 5075 51
* 5075 127
+ 12294 12295
= 12296 1
+ 12068 12292
+ 5075 12295
= 12299 12118
= 12295 1
* 3160 112
* 1 12302
* 5074 127
* 5 12304
= 12305 59
* 5074 1
* 112 1097
= 12307 12308
all 5912
spec 86 17 2296
spec 12310 112 12311
spec 12309 112 12312
refl 12303
law 12314
subst 12306 12302 12070 12313 12315
* 5075 1
* 5 12307
= 12317 12318
spec 85 3160 5901
spec 12319 112 12320
subst 12301 12303 12071 12316 12321
refl 12298
law 12323
subst 12300 12292 12071 12322 12324
+ 1 12295
= 12296 12326
spec 53 12068 2296
refl 12293
law 12329
subst 12327 12291 12068 12328 12330
subst 12297 12298 12247 12325 12331
* 5075 304
+ 12294 12317
= 12333 12334
* 12179 8
* 12179 5
* 12179 1
+ 12337 12338
= 12336 12339
all 12340
spec 74 12068 2296
spec 12341 51 12342
spec 12335 112 12343
subst 12290 12293 12247 12332 12344
refl 12257
law 12346
subst 12289 12255 12247 12345 12347
subst 12261 12262 12248 12287 12348
* 12224 1
+ 12317 326
= 12350 12351
* 12180 1
+ 12338 59
= 12353 12354
all 12355
spec 80 12068 2296
spec 12356 17 12357
spec 12352 5964 12358
subst 12246 12257 12248 12349 12359
subst 12246 12248 12085 12254 12360
refl 12243
law 12362
subst 12245 12237 12085 12361 12363
+ 1 12240
= 12241 12365
= 12239 1
* 64 51
* 64 112
+ 12368 12369
* 3154 51
* 3154 127
+ 12371 12372
= 12373 1
+ 64 12369
+ 3154 12372
= 12376 12104
* 3154 1
* 5 70
= 12378 12379
spec 85 5 5901
spec 12380 112 12381
refl 12375
law 12383
subst 12377 12369 12067 12382 12384
+ 1 12372
= 12373 12386
spec 53 64 2296
refl 12370
law 12389
subst 12387 12368 64 12388 12390
subst 12374 12375 12228 12385 12391
* 3154 304
+ 12371 12378
= 12393 12394
* 3160 8
* 3160 5
* 3160 1
+ 12397 12398
= 12396 12399
all 12400
spec 74 64 2296
spec 12401 51 12402
spec 12395 112 12403
subst 12367 12370 12228 12392 12404
refl 12238
law 12406
subst 12366 12236 12228 12405 12407
subst 12242 12243 12229 12364 12408
* 12225 1
+ 12378 12350
= 12410 12411
* 12135 1
+ 12398 59
= 12413 12414
all 12415
spec 80 64 2296
spec 12416 12221 12417
spec 12412 5964 12418
subst 12227 12238 12229 12409 12419
subst 12227 12229 12087 12235 12420
* 12222 371
* 12225 633
= 12423 12410
= 633 1
spec 11853 51 11854
= 1 6032
= 6032 1
= 11638 193
add0 112
law 12430
refl 5999
law 12432
subst 12429 5720 112 12431 12433
addS 112 0
law 12435
subst 12428 5999 371 12434 12436
refl 5995
law 12438
subst 12427 5995 371 12437 12439
subst 12425 5995 5964 12426 12440
refl 12422
law 12442
subst 12424 371 5964 12441 12443
* 1 633
= 12080 12445
= 12079 1
+ 64 12068
+ 12448 17
+ 3154 5075
+ 12450 1
+ 3154 12118
= 12451 12452
spec 12214 12068 12215
spec 12453 17 12454
= 12079 5991
= 12078 1
* 1 12128
* 5 25
+ 3154 59
= 12459 12460
spec 73 5 11512
spec 12461 3160 12462
= 12078 59
= 12063 1
= 12063 42
spec 5098 17 5099
refl 517
law 12468
subst 12466 421 3160 12467 12469
subst 12465 12135 12128 12144 12470
refl 520
law 12472
subst 12464 517 12128 12471 12473
subst 12457 12458 12448 12463 12474
refl 521
law 12476
subst 12456 520 12448 12475 12477
subst 12447 12449 12222 12455 12478
refl 522
law 12480
subst 12446 521 12222 12479 12481
subst 12220 12422 12223 12444 12482
subst 12220 12223 12087 12421 12483
refl 523
law 12485
subst 12219 522 12087 12484 12486
subst 12083 12088 12077 12218 12487
subst 12082 523 12077 12488 12486
+ 12071 12128
+ 12068 12490
+ 12067 12491
+ 64 12492
+ 17 12493
+ 17 5074
+ 12092 12495
+ 5075 12496
+ 12089 12497
+ 3154 12498
+ 112 12499
= 12500 1
+ 17 12492
+ 64 12502
+ 112 12498
+ 3154 12504
= 12505 12104
= 12504 1
+ 17 12491
+ 12067 12508
+ 112 12497
+ 12089 12510
= 12511 12111
= 12510 1
+ 17 12490
+ 12068 12514
+ 112 12496
+ 5075 12516
= 12517 12118
= 12516 1
+ 12071 12129
+ 112 12495
+ 12092 12521
= 12522 12125
refl 12520
law 12524
subst 12523 12129 12073 12134 12525
+ 112 12125
+ 12092 113
= 12527 12528
spec 6028 12071 6029
spec 12529 12128 12530
subst 12519 12520 12074 12526 12531
refl 12515
law 12533
subst 12518 12514 12074 12532 12534
+ 112 12118
+ 5075 113
= 12536 12537
spec 6028 12068 6029
spec 12538 12490 12539
subst 12513 12515 12075 12535 12540
refl 12509
law 12542
subst 12512 12508 12075 12541 12543
+ 112 12111
+ 12089 113
= 12545 12546
spec 6028 12067 6029
spec 12547 12491 12548
subst 12507 12509 12076 12544 12549
refl 12503
law 12551
subst 12506 12502 12076 12550 12552
+ 112 12104
+ 3154 113
= 12554 12555
spec 6028 64 6029
spec 12556 12492 12557
subst 12501 12503 12077 12553 12558
= 12065 113
= 12064 1
+ 1 1030
+ 51 12562
* 12563 12128
+ 5 3150
+ 51 12565
* 12566 12495
= 12567 1
+ 12067 12247
+ 64 12569
+ 12128 12570
+ 12089 12249
+ 3154 12572
+ 12495 12573
= 12574 1
+ 12071 3160
+ 12068 12576
+ 12067 12577
+ 64 12578
+ 5 12579
+ 12092 5074
+ 5075 12581
+ 12089 12582
+ 3154 12583
+ 17 12584
= 12585 1
+ 5 12578
+ 64 12587
+ 17 12583
+ 3154 12589
= 12590 12104
= 12589 1
+ 5 12577
+ 12067 12593
+ 17 12582
+ 12089 12595
= 12596 12111
= 12595 1
+ 5 12576
+ 12068 12599
+ 17 12581
+ 5075 12601
= 12602 12118
+ 17 12125
+ 12092 25
= 12604 12605
spec 11707 12071 11708
spec 12606 3160 12607
refl 12600
law 12609
subst 12603 12599 12490 12608 12610
+ 17 12118
+ 5075 25
= 12612 12613
spec 11707 12068 11708
spec 12614 12576 12615
subst 12598 12600 12491 12611 12616
refl 12594
law 12618
subst 12597 12593 12491 12617 12619
+ 17 12111
+ 12089 25
= 12621 12622
spec 11707 12067 11708
spec 12623 12577 12624
subst 12592 12594 12492 12620 12625
refl 12588
law 12627
subst 12591 12587 12492 12626 12628
+ 17 12104
+ 3154 25
= 12630 12631
spec 11707 64 11708
spec 12632 12578 12633
subst 12586 12588 12493 12629 12634
+ 3160 12570
+ 5 12636
+ 5074 12573
+ 17 12638
= 12639 25
= 12638 1
+ 3160 12569
+ 64 12642
+ 5074 12572
+ 3154 12644
= 12645 12104
= 12644 1
+ 3160 12247
+ 12067 12648
+ 5074 12249
+ 12089 12650
= 12651 12111
= 12650 1
+ 3160 12071
+ 12068 12654
+ 5074 12092
+ 5075 12656
= 12657 12118
spec 12142 12071 12143
refl 12655
law 12660
subst 12658 12654 12576 12659 12661
+ 5074 12118
+ 5075 12140
= 12663 12664
+ 5078 8
+ 5078 1
+ 5 12667
= 12666 12668
all 12669
spec 34 3160 2296
spec 12670 12068 12671
spec 12665 12071 12672
subst 12653 12655 12577 12662 12673
refl 12649
law 12675
subst 12652 12648 12577 12674 12676
+ 5074 12111
+ 12089 12140
= 12678 12679
spec 12670 12067 12671
spec 12680 12247 12681
subst 12647 12649 12578 12677 12682
refl 12643
law 12684
subst 12646 12642 12578 12683 12685
+ 5074 12104
+ 3154 12140
= 12687 12688
spec 12670 64 12671
spec 12689 12569 12690
subst 12641 12643 12579 12686 12691
refl 12637
law 12693
subst 12640 12636 12579 12692 12694
+ 12495 1
+ 17 12140
= 12696 12697
spec 11366 3160 11367
spec 12698 12570 12699
subst 12575 12637 12580 12695 12700
subst 12575 12580 12493 12635 12701
* 51 12128
* 12562 12128
+ 12703 12704
* 51 12495
* 12565 12495
+ 12706 12707
= 12708 1
+ 12128 12704
+ 12495 12707
= 12711 12696
= 12707 1
+ 12067 12071
+ 12448 12714
+ 12089 12092
+ 12450 12716
= 12717 1
+ 12068 12714
+ 64 12719
+ 5075 12716
+ 3154 12721
= 12722 12104
+ 5075 12111
+ 12089 12118
= 12724 12725
+ 12179 1
+ 5 12727
= 12182 12728
all 12729
spec 34 12068 2296
spec 12730 12067 12731
spec 12726 12071 12732
refl 12720
law 12734
subst 12723 12719 12569 12733 12735
spec 12453 12714 12454
subst 12718 12720 12570 12736 12737
* 1030 12128
+ 12458 12739
* 5 12495
* 3150 12495
+ 12741 12742
= 12743 1
+ 12448 12739
+ 12450 12742
= 12746 12451
= 12742 1
* 1030 5
* 1030 3160
+ 12749 12750
* 3150 17
* 3150 5074
+ 12752 12753
= 12754 1
+ 12067 12750
+ 12089 12753
= 12757 12111
= 12753 1
* 112 3160
* 1 12760
* 127 5074
* 5 12762
= 12763 59
= 12762 1
* 421 112
* 2345 127
= 12767 1703
refl 12766
law 12769
subst 12768 421 3160 12467 12770
= 1 12767
* 2345 1
* 127 326
= 12773 12774
spec 5111 17 5112
spec 12775 112 12776
subst 12772 12766 12760 12777 12770
subst 12765 12766 12302 12771 12778
subst 12765 12302 12070 12313 12779
refl 12761
law 12781
subst 12764 12760 12070 12780 12782
spec 5900 3160 5902
subst 12759 12761 12071 12783 12784
refl 12756
law 12786
subst 12758 12750 12071 12785 12787
+ 1 12753
= 12754 12789
= 12752 1
* 1 148
* 5 146
= 12793 59
refl 12792
law 12795
subst 12794 148 5084 5100 12796
spec 5900 5 5902
subst 12791 12792 12067 12797 12798
refl 12751
law 12800
subst 12790 12749 12067 12799 12801
subst 12755 12756 12714 12788 12802
* 3150 25
+ 12752 5898
= 12804 12805
* 3151 8
* 3151 5
* 3151 1
+ 12808 12809
= 12807 12810
all 12811
spec 74 1030 2296
spec 12812 5 12813
spec 12806 3160 12814
subst 12748 12751 12714 12803 12815
refl 12745
law 12817
subst 12747 12739 12714 12816 12818
+ 1 12742
= 12743 12820
refl 12740
law 12822
subst 12821 12458 12448 12463 12823
subst 12744 12745 12715 12819 12824
* 12565 1
+ 59 5898
= 12826 12827
spec 79 1030 11538
spec 12828 12128 12829
subst 12713 12740 12715 12825 12830
subst 12713 12715 12570 12738 12831
refl 12710
law 12833
subst 12712 12704 12570 12832 12834
+ 1 12707
= 12708 12836
= 12706 1
* 51 3160
+ 233 12839
* 51 5074
+ 7161 12841
= 12842 1
+ 5 12839
+ 17 12841
= 12845 25
spec 56 3160 2296
refl 12844
law 12848
subst 12846 12839 3160 12847 12849
+ 1 12841
= 12842 12851
spec 56 5 2296
refl 12840
law 12854
subst 12852 233 5 12853 12855
subst 12843 12844 12128 12850 12856
* 51 25
+ 7161 55
= 12858 12859
* 51 8
+ 233 55
= 12861 12862
all 12863
spec 74 51 2296
spec 12864 5 12865
spec 12860 3160 12866
subst 12838 12840 12128 12857 12867
refl 12705
law 12869
subst 12837 12703 12128 12868 12870
subst 12709 12710 12571 12835 12871
* 12566 1
+ 55 12826
= 12873 12874
spec 11627 12562 11628
spec 12875 12128 12876
subst 12568 12705 12571 12872 12877
subst 12568 12571 12493 12702 12878
* 12563 517
* 12566 12063
= 12881 12873
refl 12880
law 12883
subst 12882 517 12128 12471 12884
* 1 12063
= 12064 12886
= 738 1
+ 12562 51
+ 12565 51
= 12890 1
+ 51 1030
+ 1 12892
+ 5 304
+ 51 8
= 12894 12895
spec 34 1 2296
spec 33 51 12897
spec 12896 1030 12898
+ 1030 51
+ 1 12900
+ 3150 51
+ 5 12902
= 12903 8
+ 3150 1
+ 1 3150
= 12905 12906
spec 15 1030 2296
spec 12907 51 12908
refl 12901
law 12910
subst 12904 12900 12892 12909 12911
+ 12565 1
+ 5 12905
= 12913 12914
spec 22 1030 11408
spec 12915 51 12916
subst 12891 12901 12893 12912 12917
subst 12891 12893 12563 12899 12918
s 12562
= 1 12890
+ 12562 0
s 12922
+ 12565 0
s 12924
= 12925 193
add0 12562
law 12927
refl 12923
law 12929
subst 12926 12922 12562 12928 12930
addS 12562 0
law 12932
subst 12891 12923 12920 12931 12933
refl 12889
law 12935
subst 12921 12889 12920 12934 12936
= 738 193
= 640 1
* 5964 1
* 6020 5
= 12941 1
+ 55 326
+ 233 4502
= 12944 1
+ 1 326
+ 5 4502
= 12947 8
refl 12946
law 12949
subst 12948 326 1030 5905 12950
+ 1 4502
= 12944 12952
refl 12943
law 12954
subst 12953 55 1 11998 12955
subst 12945 12946 12562 12951 12956
* 6020 1
+ 55 1097
= 12958 12959
spec 11627 112 11628
spec 12960 1 12961
subst 12942 12943 12562 12957 12962
= 640 64
refl 376
law 12965
subst 12964 371 5964 12441 12966
subst 12939 12940 12562 12963 12967
refl 516
law 12969
subst 12938 376 12562 12968 12970
subst 12888 12920 12889 12937 12971
subst 12888 12889 12563 12919 12972
refl 518
law 12974
subst 12887 516 12563 12973 12975
subst 12561 12880 12564 12885 12976
subst 12561 12564 12493 12879 12977
refl 519
law 12979
subst 12560 518 12493 12978 12980
subst 12066 12494 12077 12559 12981
subst 12066 12077 523 12489 12982
gen 12983
gen 12984
gen 12985
gen 12986
mp 528 12062 12987
intro 12988
imp 495 10829
all 12990
imp 12991 89
all 12992
imp 12993 89
imp 204 12994
all 12995
spec 12995 1 2296
spec 92 1 2296
mp 92 12997 12998
intro 12999
imp 375 10829
all 13001
imp 13002 89
all 13003
imp 13004 89
imp 451 13005
imp 12995 13006
all 13007
= 7 0
imp 13009 89
all 13010
imp 13011 89
imp 13012 506
all 13013
imp 13014 89
all 13015
imp 13016 89
imp 97 13017
ind 12995
* 6 112
s 13020
* 13021 1
* 253 0
s 13023
= 13022 13024
imp 13025 89
all 13026
imp 13027 89
imp 13012 13028
all 13029
spec 13015 0 2296
spec 181 1 2296
imp 97 186
imp 251 13033
= 737 17
imp 13035 89
all 13036
imp 13037 89
imp 108 7272
imp 13038 13039
all 13040
spec 125 193 2296
spec 13041 0 13042
spec 13034 1 13043
mp 13012 13044 2296
spec 97 1 2296
mp 97 13045 13046
mp 180 13032 13047
intro 13048
dne 13049
intro 13050
gen 13051
mp 13030 13031 13052
intro 13053
intro 13054
mp 13018 13019 13055
spec 10022 5 10023
mp 102 13057 10025
mp 451 13058 2296
mp 204 2296 13059
= 7 633
imp 13061 89
all 13062
imp 13063 89
* 9503 17
s 13065
= 10839 13066
imp 13067 89
all 13068
imp 13069 89
imp 13064 13070
all 13071
imp 13072 89
all 13073
imp 13074 89
* 456 5
= 13076 11035
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
= 113 112
imp 13083 89
all 13084
imp 13085 89
* 586 5
= 13087 11046
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 10820 13094
imp 10974 13095
imp 9501 13096
imp 6836 13097
imp 9072 3777
imp 317 13099
all 13100
* 757 5
s 11071
= 13102 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 451 13110
imp 9628 13111
imp 13101 13112
imp 9547 13113
all 13114
= 304 591
imp 13116 89
all 13117
imp 13118 89
imp 436 3798
imp 317 13120
all 13121
* 790 5
* 8781 1
s 13124
= 13123 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 451 13132
imp 447 13133
imp 13122 13134
imp 13119 13135
all 13136
all 13137
spec 472 112 2296
spec 13138 17 13139
spec 13115 17 13140
spec 13098 5 13141
mp 432 13142 2296
mp 443 13143 2296
spec 92 17 2296
mp 13086 13144 13145
mp 812 13146 2296
= 7 635
imp 13148 89
all 13149
imp 13150 89
* 11176 17
s 13152
= 11208 13153
imp 13154 89
all 13155
imp 13156 89
imp 13151 13157
all 13158
imp 13159 89
all 13160
imp 13161 89
= 7 861
imp 13163 89
all 13164
imp 13165 89
* 9772 1
* 9803 17
s 13168
= 13167 13169
imp 13170 89
all 13171
imp 13172 89
imp 13166 13173
all 13174
imp 13175 89
all 13176
imp 13177 89
* 127 13153
+ 13179 17
* 11176 13180
s 13181
= 11208 13182
imp 13183 89
all 13184
imp 13185 89
imp 13151 13186
all 13187
* 17 11035
+ 13189 1
spec 13176 13190 2296
* 790 1
= 13192 5
imp 13193 89
all 13194
imp 13195 89
s 11285
* 10888 13197
* 112 13197
+ 13199 5
* 9503 13200
s 13201
= 1 13182
* 11176 1
s 13204
* 127 13205
+ 13206 1
* 11176 13207
s 13208
* 11178 13205
= 13209 13210
* 9803 1
s 13212
* 5 13213
+ 13214 1
* 9803 13215
s 13216
* 9803 5
s 13218
* 13219 13213
= 13217 13220
all 13221
spec 483 9503 2296
spec 13222 112 13223
spec 13211 5 13224
refl 13202
law 13226
subst 13203 13202 13198 13225 13227
= 1 127
imp 13229 89
* 11178 13153
= 11208 13231
imp 13232 89
all 13233
imp 13234 89
* 9803 267
s 13236
= 13192 13237
imp 13238 89
all 13239
imp 13240 89
* 13237 5
= 13192 13242
imp 13243 89
all 13244
imp 13245 89
imp 13241 13246
= 11128 17
imp 13248 89
all 13249
imp 13250 89
= 11128 69
imp 13252 89
all 13253
imp 13254 89
imp 13251 13255
all 13256
* 193 584
s 13258
spec 337 13259 2296
spec 13257 10888 13260
spec 13247 13197 13261
= 7 267
imp 13263 89
all 13264
imp 13265 89
= 13167 13237
imp 13267 89
all 13268
imp 13269 89
imp 11205 13270
spec 13271 1 2296
spec 209 127 10772
spec 340 1 2296
spec 339 127 13274
mp 13151 13275 2296
mp 3744 13273 13276
mp 13230 13277 2296
mp 13266 13272 13278
mp 11212 13262 13279
mp 13235 2296 13280
intro 13281
* 9803 112
s 13283
* 13237 13284
= 13167 13285
imp 13286 89
all 13287
imp 13288 89
subst 3124 1 127 2296 3126
* 861 762
s 13291
* 13292 1
= 13293 5
imp 13294 89
all 13295
imp 13296 89
* 13197 10888
= 1 13231
* 11178 1
* 1 11178
= 13300 13301
spec 66 10888 2296
spec 13302 13197 13303
refl 13198
law 13305
subst 13299 13198 13298 13304 13306
* 8751 1
= 13308 13153
imp 13309 89
all 13310
imp 13311 89
= 13293 13284
imp 13313 89
all 13314
imp 13315 89
* 13284 5
= 13293 13317
imp 13318 89
all 13319
imp 13320 89
imp 13316 13321
* 1399 795
s 13323
* 13324 1
= 13325 17
imp 13326 89
all 13327
imp 13328 89
= 13325 69
imp 13330 89
all 13331
imp 13332 89
imp 13329 13333
all 13334
spec 337 8722 2296
spec 13335 13197 13336
spec 13322 10888 13337
* 8722 17
= 13339 13197
spec 13310 17 2296
mp 13340 13341 2296
intro 13342
mp 13312 13338 13343
subst 13297 13298 13198 13307 13344
subst 13289 127 1 13290 13345
mp 13235 2296 13346
intro 13347
mp 13230 13282 13348
intro 13349
dne 13350
subst 13196 13198 13202 13228 13351
intro 13352
gen 13353
mp 13188 13191 13354
intro 13355
mp 13178 2296 13356
intro 13357
gen 13358
mp 13079 2296 13359
intro 13360
dne 13361
mp 13162 2296 13362
intro 13363
gen 13364
mp 13082 13147 13365
intro 13366
dne 13367
mp 13075 2296 13368
intro 13369
gen 13370
mp 12993 13060 13371
intro 13372
dne 13373
intro 13374
intro 13375
gen 13376
mp 13008 13056 13377
mp 12996 13000 13378
intro 13379
intro 13380
gen 13381
gen 13382
mp 515 12989 13383
intro 13384
s 148
* 17 13386
+ 13387 5
* 112 13388
s 13389
= 13390 1
* 17 17
* 5 13392
* 1 13393
+ 1178 3154
+ 13394 13395
+ 51 13396
s 421
* 13398 13386
= 1 13399
= 13399 1
+ 51 3154
+ 51 1178
* 13402 13403
+ 51 3160
+ 51 5084
* 13405 13406
= 13407 1
+ 13394 3154
+ 13403 13409
* 5 12070
+ 13411 3160
+ 13406 13412
= 13413 1
+ 1178 13409
+ 51 13415
+ 5084 13412
+ 51 13417
= 13418 304
+ 13411 1
+ 5084 13420
+ 5084 1
+ 13411 13422
= 13421 13423
+ 5068 8
+ 5068 1
+ 5 13426
= 13425 13427
all 13428
spec 34 1178 2296
spec 13429 13394 13430
spec 13424 3154 13431
refl 13416
law 13433
subst 13419 13415 13396 13432 13434
+ 13406 1
+ 51 13422
= 13436 13437
+ 11623 1
= 13439 12895
all 13440
spec 23 51 2296
spec 13441 1178 13442
spec 13438 13409 13443
subst 13414 13416 13397 13435 13444
* 51 13403
* 3154 13403
+ 13446 13447
* 51 13406
* 3160 13406
+ 13449 13450
= 13451 1
+ 13403 13447
+ 13406 13450
= 13454 13436
= 13450 1
+ 3154 13394
+ 3160 1
+ 1 3160
= 13458 13459
spec 15 3154 2296
spec 13460 13394 13461
* 3154 1178
+ 12371 13463
* 3160 51
* 3160 5084
+ 13465 13466
= 13467 1
+ 3154 13463
+ 3160 13466
= 13470 13458
= 13466 1
* 1 13392
* 5 13473
* 5 12069
* 17 13475
= 13476 1
* 64 13392
spec 12380 13392 12381
* 59 13392
* 69 12069
* 1 12069
= 13481 13482
= 70 1178
spec 66 5 2296
spec 13484 1 13485
refl 13480
law 13487
subst 13483 59 64 13486 13488
= 1 13481
spec 5092 1 5093
spec 84 13392 13491
subst 13490 13480 13474 13492 13488
subst 13477 13480 13478 13489 13493
subst 13477 13478 13394 13479 13494
* 17 1178
* 5 13496
* 112 5084
* 17 13498
= 13499 70
= 13498 1
* 1178 17
* 5084 1
* 5 326
= 13503 13504
spec 85 17 5901
spec 13505 17 13506
* 70 17
* 148 112
= 13509 1030
refl 13508
law 13511
subst 13510 70 1178 2307 13512
= 1 13509
spec 12310 1 12311
spec 5091 17 13515
subst 13514 13508 13496 13516 13512
subst 13501 13508 13502 13513 13517
subst 13501 13502 13473 13507 13518
refl 13497
law 13520
subst 13500 13496 13473 13519 13521
* 17 326
= 12398 13523
spec 5092 17 5093
spec 13524 1178 13525
subst 13472 13497 13474 13522 13526
subst 13472 13474 13394 13495 13527
refl 13469
law 13529
subst 13471 13463 13394 13528 13530
+ 1 13466
= 13467 13532
spec 53 3154 2296
refl 13464
law 13535
subst 13533 12371 3154 13534 13536
subst 13468 13469 13457 13531 13537
* 3160 304
+ 13465 12398
= 13539 13540
* 5074 8
+ 5077 12307
= 13542 13543
all 13544
spec 74 3154 2296
spec 13545 51 13546
spec 13541 1178 13547
subst 13456 13464 13457 13538 13548
subst 13456 13457 13409 13462 13549
refl 13453
law 13551
subst 13455 13447 13409 13550 13552
+ 1 13450
= 13451 13554
= 13449 1
* 51 51
* 51 1178
+ 13557 13558
* 51 5084
+ 13557 13560
= 13561 1
+ 51 13558
+ 51 13560
= 13564 304
spec 56 1178 2296
refl 13563
law 13567
subst 13565 13558 1178 13566 13568
+ 1 13560
= 13561 13570
spec 56 51 2296
refl 13559
law 13573
subst 13571 13557 51 13572 13574
subst 13562 13563 13403 13569 13575
* 51 304
+ 13557 55
= 13577 13578
spec 12864 51 12865
spec 13579 1178 13580
subst 13556 13559 13403 13576 13581
refl 13448
law 13583
subst 13555 13446 13403 13582 13584
subst 13452 13453 13410 13553 13585
* 13405 1
+ 55 12398
= 13587 13588
spec 11627 3154 11628
spec 13589 13403 13590
subst 13408 13448 13410 13586 13591
subst 13408 13410 13397 13445 13592
* 13402 474
* 13405 13386
= 13595 13587
= 13386 1
+ 1178 51
+ 1 5084
= 13422 13599
spec 15 1178 2296
spec 13600 51 13601
s 1178
+ 5084 51
= 1 13604
= 13604 1
+ 1178 0
s 13607
+ 5084 0
s 13609
= 13610 193
add0 1178
law 13612
refl 13608
law 13614
subst 13611 13607 1178 13613 13615
addS 1178 0
law 13617
subst 13606 13608 13603 13616 13618
refl 13598
law 13620
subst 13605 13598 13603 13619 13621
= 13386 193
refl 474
law 13624
subst 13623 70 1178 2307 13625
subst 13597 13603 13598 13622 13626
subst 13597 13598 13403 13602 13627
refl 13594
law 13629
subst 13596 474 13403 13628 13630
* 1 13386
= 13399 13632
= 13398 1
+ 3154 51
spec 13460 51 13461
s 3154
+ 3160 51
= 1 13638
= 13638 1
+ 3154 0
s 13641
+ 3160 0
s 13643
= 13644 193
add0 3154
law 13646
refl 13642
law 13648
subst 13645 13641 3154 13647 13649
addS 3154 0
law 13651
subst 13640 13642 13637 13650 13652
refl 13635
law 13654
subst 13639 13635 13637 13653 13655
= 13398 193
refl 479
law 13658
subst 13657 69 3154 3156 13659
subst 13634 13637 13635 13656 13660
subst 13634 13635 13402 13636 13661
refl 480
law 13663
subst 13633 479 13402 13662 13664
subst 13401 13594 13404 13631 13665
subst 13401 13404 13397 13593 13666
subst 13400 480 13397 13667 13664
+ 13396 51
+ 5084 3160
+ 13411 13670
+ 13671 51
= 13672 1
+ 51 13395
+ 13394 13674
+ 13411 304
+ 51 13420
= 13676 13677
* 17 12091
+ 13679 8
+ 13679 1
+ 5 13681
= 13680 13682
all 13683
spec 34 13394 2296
spec 13684 51 13685
spec 13678 13395 13686
+ 13395 51
+ 13394 13688
+ 13670 51
+ 13411 13690
= 13691 13420
= 13690 1
+ 1178 13402
+ 5084 304
= 13695 13437
spec 13429 51 13430
spec 13696 3154 13697
+ 1178 13635
+ 5084 13638
= 13700 13422
refl 13699
law 13702
subst 13701 13635 13402 13636 13703
+ 13670 1
+ 5084 13458
= 13705 13706
+ 5068 5
+ 13708 1
= 13709 13425
all 13710
spec 23 1178 2296
spec 13711 3154 13712
spec 13707 51 13713
subst 13693 13699 13694 13704 13714
subst 13693 13694 13674 13698 13715
refl 13689
law 13717
subst 13692 13688 13674 13716 13718
+ 13671 1
+ 13411 13705
= 13720 13721
+ 13679 5
+ 13723 1
= 13724 13680
all 13725
spec 23 13394 2296
spec 13726 13395 13727
spec 13722 51 13728
subst 13673 13689 13675 13719 13729
subst 13673 13675 13397 13687 13730
s 13396
= 1 13672
+ 13396 0
s 13734
+ 13671 0
s 13736
= 13737 193
add0 13396
law 13739
refl 13735
law 13741
subst 13738 13734 13396 13740 13742
addS 13396 0
law 13744
subst 13673 13735 13732 13743 13745
refl 13669
law 13747
subst 13733 13669 13732 13746 13748
= 13390 193
= 13389 1
* 1 3154
+ 13752 5
+ 1 13753
* 17 13754
* 5 3160
+ 13756 17
+ 5 13757
* 112 13758
= 13759 1
* 17 13753
+ 70 13761
* 112 13757
+ 148 13763
= 13764 1
+ 1178 13761
+ 5084 13763
= 13767 13422
= 13763 1
* 17 13752
+ 13770 69
* 112 13756
+ 13772 421
= 13773 1
+ 13394 69
+ 13411 421
= 13776 13420
refl 13775
law 13778
subst 13777 69 3154 3156 13779
+ 1 421
= 13773 13781
= 13772 1
* 17 3154
* 1 13784
* 5 12760
= 13786 59
= 12760 1
* 3154 17
spec 13524 17 13525
* 69 17
= 12766 1030
refl 13791
law 13793
subst 13792 69 3154 3156 13794
= 1 12766
* 112 70
= 1361 13797
spec 12310 5 12311
spec 13798 17 13799
subst 13796 13791 13784 13800 13794
subst 13788 13791 13789 13795 13801
subst 13788 13789 13393 13790 13802
refl 13785
law 13804
subst 13787 13784 13393 13803 13805
* 1178 3154
spec 13505 3154 13506
* 70 3154
* 148 3160
= 13810 12068
refl 13809
law 13812
subst 13811 70 1178 2307 13813
= 1 13810
spec 5091 3154 13515
subst 13815 13809 13770 13816 13813
subst 13783 13809 13807 13814 13817
subst 13783 13807 13785 13808 13818
subst 13783 13785 13394 13806 13819
refl 13771
law 13821
subst 13782 13770 13394 13820 13822
subst 13774 13775 13409 13780 13823
+ 13756 1
* 112 13825
+ 13772 326
= 13826 13827
spec 12280 13752 12281
spec 13828 5 13829
subst 13769 13771 13409 13824 13830
refl 13766
law 13832
subst 13768 13761 13409 13831 13833
+ 1 13763
= 13764 13835
refl 13762
law 13837
subst 13836 70 1178 2307 13838
subst 13765 13766 13415 13834 13839
spec 12280 1 12281
spec 11475 13753 13841
subst 13760 13762 13415 13840 13842
subst 13760 13415 13396 13432 13843
= 13389 326
= 13388 1
+ 13753 1
+ 13757 5
= 13848 1
+ 13752 13
+ 13756 8
+ 5 13825
= 13851 13852
* 17 5074
+ 13854 8
+ 13854 1
+ 5 13856
= 13855 13857
all 13858
spec 34 13752 2296
spec 13859 1 13860
spec 13853 5 13861
+ 13752 8
+ 13756 18
= 13864 13825
refl 13863
law 13866
subst 13865 8 13 11665 13867
+ 13757 1
+ 13756 25
= 13869 13870
+ 13854 5
+ 13872 1
= 13873 13855
all 13874
spec 23 13752 2296
spec 13875 5 13876
spec 13871 1 13877
subst 13849 13863 13850 13868 13878
subst 13849 13850 13754 13862 13879
= 13388 13
= 13387 1
* 5 13403
* 17 13406
= 13884 1
+ 5 13752
spec 10798 13752 10799
* 5 1178
+ 11459 13888
* 17 5084
+ 11462 13890
= 13891 1
+ 5 13888
+ 17 13890
= 13894 25
= 13890 1
* 64 17
spec 12380 17 12381
* 59 17
* 69 112
= 13900 1030
refl 13899
law 13902
subst 13901 59 64 13486 13903
= 1 13900
spec 84 17 13491
subst 13905 13899 13888 13906 13903
subst 13896 13899 13897 13904 13907
subst 13896 13897 13752 13898 13908
refl 13893
law 13910
subst 13895 13888 13752 13909 13911
+ 1 13890
= 13891 13913
refl 13889
law 13915
subst 13914 11459 5 5700 13916
subst 13892 13893 13886 13912 13917
spec 11491 1178 11492
subst 13885 13889 13886 13918 13919
subst 13885 13886 13753 13887 13920
= 13387 70
refl 475
law 13923
subst 13922 474 13403 13628 13924
subst 13882 13883 13753 13921 13925
refl 476
law 13927
subst 13881 475 13753 13926 13928
subst 13846 13847 13754 13880 13929
refl 477
law 13931
subst 13845 476 13754 13930 13932
subst 13751 13755 13396 13844 13933
refl 478
law 13935
subst 13750 477 13396 13934 13936
subst 13391 13732 13669 13749 13937
subst 13391 13669 13397 13731 13938
subst 13391 13397 480 13668 13939
gen 13940
gen 13941
gen 13942
mp 484 13385 13943
intro 13944
* 8100 5
* 8722 1
s 13947
= 13946 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
= 58 267
imp 13956 89
all 13957
spec 9500 193 2296
spec 308 1 2296
mp 308 13959 13960
= 113 127
imp 13962 89
all 13963
imp 13964 89
imp 707 186
imp 9355 13966
spec 13041 17 13042
spec 13967 112 13968
+ 193 5
= 13970 17
spec 493 5 2296
+ 6 17
= 13973 1
+ 51 13
+ 168 5
= 1 13976
= 13976 1
+ 5962 5
= 13979 1
+ 51 18
= 13981 304
refl 12895
law 13983
subst 13982 8 13 11665 13984
+ 5962 1
+ 51 25
= 13986 13987
spec 13441 5 13442
spec 13988 1 13989
subst 13980 12895 13975 13985 13990
= 13976 13
= 168 1
+ 5 51
spec 10798 51 10799
= 1 5990
= 5990 1
+ 5 0
s 13998
= 5998 193
add0 5
law 14001
refl 13999
law 14003
subst 14000 13998 5 14002 14004
addS 5 0
law 14006
subst 13997 13999 6 14005 14007
refl 13994
law 14009
subst 13996 13994 6 14008 14010
subst 13993 13994 11623 13995 14011
refl 7
law 14013
subst 13992 6 11623 14012 14014
subst 13978 13439 13975 13991 14015
subst 13977 7 13975 14016 14014
+ 304 5
spec 13441 1 13442
spec 13440 5 14019
= 13973 42
= 6 1
+ 1 51
spec 15 1 2296
spec 14 51 14024
= 1 13994
= 13994 1
+ 1 0
s 14028
= 13999 193
add0 1
law 14031
refl 14029
law 14033
subst 14030 14028 1 14032 14034
addS 1 0
law 14036
subst 14027 14029 193 14035 14037
refl 14023
law 14039
subst 14026 14023 193 14038 14040
subst 14022 14023 304 14025 14041
refl 13970
law 14043
subst 14021 193 304 14042 14044
subst 13974 14018 13975 14020 14045
subst 13974 13975 7 14017 14046
subst 13974 7 17 2296 14047
mp 13971 13972 14048
intro 14049
mp 495 13969 14050
mp 13965 14051 2296
mp 10820 13961 14052
* 9650 5
s 13308
= 14054 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
* 8100 1
* 8099 8099
* 8099 14064
s 14065
= 14063 14066
imp 14067 89
all 14068
= 304 8099
imp 14070 89
all 14071
imp 14072 89
spec 419 452 2296
= 304 640
imp 14075 89
all 14076
imp 14077 89
imp 317 14078
imp 10982 14079
spec 324 168 2296
spec 14080 267 14081
mp 10978 14082 11013
mp 9547 14083 2296
mp 14073 14074 14084
* 635 762
s 14086
* 14087 5
s 13293
= 14088 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
* 633 17
* 633 9649
* 14097 14098
+ 14099 5
* 9650 14100
= 14101 14055
imp 14102 89
all 14103
imp 14104 89
* 371 8099
* 3342 14106
+ 14107 1
spec 14094 14108 2296
* 8100 14108
* 8722 14107
s 14111
= 14110 14112
spec 14103 14107 2296
= 14101 1
* 8100 14107
+ 14116 14063
* 9650 14099
+ 14118 14054
= 14119 1
+ 14116 14066
* 9649 9649
* 9649 14122
s 14123
+ 14118 14124
= 14125 1
* 585 14107
s 14127
+ 14116 14128
* 8660 14099
s 14130
+ 14118 14131
= 14132 1
+ 8100 585
* 14134 14107
s 14135
+ 9650 8660
* 14137 14099
s 14138
* 1 14099
s 14140
= 14139 14141
= 1 8751
= 8751 1
+ 371 168
* 14145 584
s 14146
+ 633 371
* 14148 591
s 14149
= 14150 1
+ 8099 585
s 14152
= 1 14137
+ 9650 1
+ 9649 1
s 14156
= 14155 14157
spec 11 8099 2296
spec 14158 585 14159
refl 14134
law 14161
subst 14154 14134 14153 14160 14162
= 14150 193
* 14148 1
+ 643 376
= 14165 14166
+ 635 5
* 14168 1
+ 10248 59
= 14169 14170
all 14171
spec 80 371 2296
spec 14172 168 14173
spec 14167 584 14174
refl 14147
law 14176
subst 14164 14146 14152 14175 14177
subst 14151 14153 14134 14163 14178
s 3409
= 8751 14180
+ 371 17
s 14182
= 1 14148
addS 371 17
law 14185
refl 14145
law 14187
subst 14184 14145 14183 14186 14188
= 635 193
+ 633 112
= 1 14191
refl 14182
law 14193
subst 14192 14182 127 2296 14194
refl 633
law 14196
subst 14190 127 14182 14195 14197
subst 11634 14183 14145 14189 14198
refl 8722
law 14200
subst 14181 633 14145 14199 14201
subst 14144 14147 14134 14179 14202
subst 14143 8722 14134 14203 14201
refl 14136
law 14205
subst 14142 14134 8722 14204 14206
+ 14116 14127
s 14208
+ 14118 14130
s 14210
= 14211 193
= 1 14138
* 14137 1
* 9650 1
* 8660 1
+ 14215 14216
= 14214 14217
+ 14087 5
* 14219 1
* 14087 1
+ 14221 59
= 14220 14222
all 14223
spec 80 8100 2296
spec 14224 585 14225
spec 14218 14107 14226
refl 14135
law 14228
subst 14213 14135 14208 14227 14229
refl 14209
law 14231
subst 14212 14208 14135 14230 14232
addS 14116 14127
law 14234
subst 14133 14209 14136 14233 14235
subst 14133 14136 14112 14207 14236
+ 14118 193
= 14125 14238
= 1 14130
= 14130 1
* 168 3342
* 584 14106
* 14242 14243
* 591 14098
* 1 14245
= 14246 14123
* 371 14097
= 1 14248
= 14248 1
* 168 5
* 371 14251
* 371 17
* 633 14253
= 14254 643
refl 14252
law 14256
subst 14255 14251 584 2296 14257
+ 13756 5084
+ 3154 14259
+ 5 14260
= 1 14254
= 14254 1
+ 5 3154
* 5964 14264
* 6020 12072
= 14266 1
+ 14264 14259
+ 12072 1
+ 17 13458
= 14269 14270
spec 11366 3154 11367
spec 14271 14259 14272
* 51 14264
* 112 14264
+ 14274 14275
* 51 12072
* 127 12072
+ 14277 14278
= 14279 1
+ 14264 14275
+ 12072 14278
= 14282 14269
= 14278 1
+ 5084 13756
+ 1 5068
= 13426 14286
spec 15 5084 2296
spec 14287 13756 14288
* 112 3154
+ 148 14290
* 127 3160
+ 146 14292
= 14293 1
+ 5084 14290
+ 5068 14292
= 14296 13426
= 14292 1
* 5 421
* 17 2345
= 14300 70
refl 14299
law 14302
subst 14301 421 3160 12467 14303
* 5084 17
spec 5088 17 5094
* 148 17
* 146 112
= 14308 1030
refl 14307
law 14310
subst 14309 148 5084 5100 14311
= 1 14308
spec 5106 17 5113
subst 14313 14307 14290 14314 14311
subst 14298 14307 14305 14312 14315
subst 14298 14305 14299 14306 14316
subst 14298 14299 13756 14304 14317
refl 14295
law 14319
subst 14297 14290 13756 14318 14320
+ 1 14292
= 14293 14322
refl 14291
law 14324
subst 14323 148 5084 5100 14325
subst 14294 14295 14285 14321 14326
* 127 25
+ 146 1097
= 14328 14329
* 267 8
+ 5107 1191
= 14331 14332
all 14333
spec 74 112 2296
spec 14334 5 14335
spec 14330 3154 14336
subst 14284 14291 14285 14327 14337
subst 14284 14285 14259 14289 14338
refl 14281
law 14340
subst 14283 14275 14259 14339 14341
+ 1 14278
= 14279 14343
= 14277 1
* 51 3154
+ 233 14346
+ 7161 12839
= 14348 1
+ 5 14346
+ 17 12839
= 14351 25
spec 56 3154 2296
refl 14350
law 14354
subst 14352 14346 3154 14353 14355
+ 1 12839
= 14348 14357
refl 14347
law 14359
subst 14358 233 5 12853 14360
subst 14349 14350 14264 14356 14361
spec 12860 3154 12866
subst 14345 14347 14264 14362 14363
refl 14276
law 14365
subst 14344 14274 14264 14364 14366
subst 14280 14281 14268 14342 14367
spec 12960 14264 12961
subst 14267 14276 14268 14368 14369
subst 14267 14268 14261 14273 14370
* 5964 14251
* 6020 14253
= 14373 12958
= 14253 1
* 5962 5
* 5964 17
= 14377 1
+ 233 69
+ 7161 421
= 14380 1
+ 5 69
+ 17 421
= 14383 25
refl 14382
law 14385
subst 14384 69 3154 3156 14386
= 14380 13781
refl 14379
law 14389
subst 14388 233 5 12853 14390
subst 14381 14382 14264 14387 14391
= 12940 12943
spec 11627 17 11628
spec 14393 5 14394
subst 14378 14379 14264 14392 14395
= 14253 1178
refl 14251
law 14398
subst 14397 168 5962 6010 14399
subst 14375 14376 14264 14396 14400
refl 14372
law 14402
subst 14374 14251 14264 14401 14403
* 1 14253
= 14254 14405
subst 14406 371 5964 12441 14257
subst 14263 14372 14265 14404 14407
subst 14263 14265 14261 14371 14408
subst 14262 14252 14261 14409 14257
+ 5 5084
* 5962 14411
+ 17 5068
* 5964 14413
= 14414 1
+ 3154 13756
+ 14411 14416
+ 3160 13854
+ 14413 14418
= 14419 1
+ 5084 14416
+ 5 14421
+ 5068 14418
+ 17 14423
= 14424 25
= 14423 1
+ 3154 14285
+ 5068 13854
+ 3160 14428
= 14429 13458
refl 14427
law 14431
subst 14430 14285 14259 14289 14432
+ 5068 13458
+ 3160 13426
= 14434 14435
+ 869 8
+ 869 1
+ 5 14438
= 14437 14439
all 14440
spec 34 5084 2296
spec 14441 3154 14442
spec 14436 13756 14443
subst 14426 14427 14260 14433 14444
refl 14422
law 14446
subst 14425 14421 14260 14445 14447
+ 14413 1
+ 17 13426
= 14449 14450
spec 11366 5084 11367
spec 14451 14416 14452
subst 14420 14422 14261 14448 14453
* 51 14411
* 17 14411
+ 14455 14456
* 51 14413
* 112 14413
+ 14458 14459
= 14460 1
+ 14411 14456
+ 14413 14459
= 14463 14449
= 14459 1
+ 69 13890
* 112 5068
+ 421 14467
= 14468 1
+ 3154 13890
+ 3160 14467
= 14471 13458
= 14467 1
* 3154 112
spec 13524 112 13525
* 421 127
= 14476 1703
refl 13900
law 14478
subst 14477 69 3154 3156 14479
= 1 14476
spec 13798 112 13799
subst 14481 13900 13890 14482 14479
subst 14473 13900 14474 14480 14483
subst 14473 14474 13756 14475 14484
refl 14470
law 14486
subst 14472 13890 13756 14485 14487
+ 1 14467
= 14468 14489
refl 14466
law 14491
subst 14490 69 3154 3156 14492
subst 14469 14470 14416 14488 14493
* 112 25
+ 421 326
= 14495 14496
spec 12280 5 12281
spec 14497 5084 14498
subst 14465 14466 14416 14494 14499
refl 14462
law 14501
subst 14464 14456 14416 14500 14502
+ 1 14459
= 14460 14504
= 14458 1
+ 233 13560
* 51 5068
+ 7161 14508
= 14509 1
+ 5 13560
+ 17 14508
= 14512 25
spec 56 5084 2296
refl 14511
law 14515
subst 14513 13560 5084 14514 14516
+ 1 14508
= 14509 14518
refl 14507
law 14520
subst 14519 233 5 12853 14521
subst 14510 14511 14411 14517 14522
spec 12860 5084 12866
subst 14506 14507 14411 14523 14524
refl 14457
law 14526
subst 14505 14455 14411 14525 14527
subst 14461 14462 14417 14503 14528
spec 14393 14411 14394
subst 14415 14457 14417 14529 14530
subst 14415 14417 14261 14454 14531
* 5962 3342
* 5964 14097
= 14534 12940
= 14097 1
* 5964 5
* 6020 17
= 14538 1
+ 233 148
+ 7161 146
= 14541 1
+ 5 148
+ 17 146
= 14544 25
refl 14543
law 14546
subst 14545 148 5084 5100 14547
+ 1 146
= 14541 14549
refl 14540
law 14551
subst 14550 233 5 12853 14552
subst 14542 14543 14411 14548 14553
spec 12960 5 12961
subst 14539 14540 14411 14554 14555
= 14097 1178
refl 3342
law 14558
subst 14557 371 5964 12441 14559
subst 14536 14537 14411 14556 14560
refl 14533
law 14562
subst 14535 3342 14411 14561 14563
* 1 14097
= 14248 14565
refl 14242
law 14567
subst 14566 168 5962 6010 14568
subst 14250 14533 14412 14564 14569
subst 14250 14412 14261 14532 14570
subst 14250 14261 14252 14410 14571
subst 14250 14252 8099 14258 14572
subst 14249 14242 8099 14573 14568
* 9649 1
= 14575 14123
= 1 14245
= 14245 1
* 584 371
* 14579 8099
* 591 633
* 14581 9649
* 1 9649
= 14582 14583
= 1813 3409
spec 66 584 2296
spec 14585 371 14586
refl 14580
law 14588
subst 14584 14579 8099 14587 14589
= 1 14582
* 14581 1
* 591 643
= 14592 14593
* 762 5
* 14595 1
* 762 59
= 14596 14597
all 14598
spec 86 584 2296
spec 14599 371 14600
spec 14594 8099 14601
subst 14591 14580 14243 14602 14589
subst 14578 14580 14064 14590 14603
refl 14243
law 14605
subst 14577 14243 14064 14604 14606
refl 14065
law 14608
subst 14576 14064 14243 14607 14609
subst 14247 8099 14242 14574 14610
* 14097 1
* 8660 14612
* 14248 1813
= 14613 14614
* 8706 59
* 640 1961
= 14616 14617
all 14618
* 7075 59
* 1003 70
= 14620 14621
all 14622
all 14623
spec 427 168 2296
spec 14624 584 14625
spec 14619 3342 14626
spec 14615 14106 14627
subst 14241 14244 14065 14611 14628
refl 14127
law 14630
subst 14240 14127 14065 14629 14631
refl 14121
law 14633
subst 14239 14065 14127 14632 14634
subst 14126 14129 14112 14237 14635
+ 14118 1
= 14119 14637
refl 14117
law 14639
subst 14638 14063 14066 2296 14640
subst 14120 14121 14112 14636 14641
+ 14099 1
* 9650 14643
+ 14118 14215
= 14644 14645
* 14087 8
+ 14088 14221
= 14647 14648
all 14649
spec 74 8100 2296
spec 14650 14107 14651
spec 14646 1 14652
subst 14115 14117 14112 14642 14653
mp 14113 14114 14654
intro 14655
mp 14105 14109 14656
intro 14657
mp 14096 2296 14658
intro 14659
gen 14660
mp 14069 14085 14661
intro 14662
dne 14663
mp 14062 2296 14664
intro 14665
gen 14666
mp 13958 14053 14667
intro 14668
dne 14669
mp 13955 2296 14670
intro 14671
gen 14672
mp 450 2296 14673
intro 14674
dne 14675
intro 14676
intro 14677
intro 14678
intro 14679
gen 14680
gen 14681
gen 14682
gen 14683
mp 473 13945 14684
intro 14685
* 2345 69
= 14687 1
* 112 83
* 112 69
* 127 14690
= 14691 1
* 112 12379
* 146 148
= 1 14694
spec 5106 70 5113
refl 423
law 14697
subst 14695 423 14693 14696 14698
= 14691 1097
= 14690 1
* 17 148
= 1 14702
= 14702 1
= 14702 70
refl 12379
law 14706
subst 14705 70 1178 2307 14707
subst 14704 13888 13752 13909 14708
subst 14703 12379 13752 14709 14707
* 17 64
= 14290 1
* 1 69
= 14299 59
refl 14713
law 14715
subst 14714 69 3154 3156 14716
* 1178 5
spec 13505 5 13506
* 70 5
= 14307 1178
refl 14720
law 14722
subst 14721 70 1178 2307 14723
= 1 14307
spec 5091 5 13515
subst 14725 14720 14711 14726 14723
subst 14712 14720 14718 14724 14727
subst 14712 14718 14713 14719 14728
subst 14712 14713 13752 14717 14729
= 14690 326
refl 83
law 14732
subst 14731 59 64 13486 14733
subst 14701 14711 13752 14730 14734
subst 14701 13752 12379 14710 14735
refl 14689
law 14737
subst 14700 83 12379 14736 14738
subst 14692 14693 423 14699 14739
spec 12775 59 12776
subst 14688 14689 423 14740 14741
gen 14742
gen 14743
gen 14744
gen 14745
mp 428 14686 14746
intro 14747
spec 410 1 2296
mp 317 14749 2296
* 168 1
* 17 13392
s 14752
= 14751 14753
imp 14754 89
all 14755
imp 14756 89
s 59
* 6 14758
= 14759 414
spec 14755 14758 2296
s 64
* 193 14762
* 1 1
* 1 14764
s 14765
= 14763 14766
subst 2660 5 193 2296 3014
* 6 5
s 14769
* 8340 14770
= 14771 1
+ 14764 14765
+ 14764 14773
+ 14764 14774
+ 1 14775
+ 1 14776
+ 1 14777
+ 51 14778
+ 51 14779
* 193 193
* 193 14781
s 14782
* 6 6
* 6 14784
s 14785
= 1 14786
= 14786 1
+ 14779 51
+ 412 413
+ 412 14790
+ 412 14791
+ 5 14792
+ 5 14793
+ 5 14794
+ 51 14795
+ 14796 51
= 14797 1
+ 14778 51
+ 51 14799
+ 14795 51
+ 51 14801
= 14802 304
= 14801 1
+ 51 14777
+ 1 14805
spec 12896 14777 12898
+ 14777 51
+ 1 14808
+ 14794 51
+ 5 14810
= 14811 8
= 14810 1
+ 51 14776
+ 1 14814
spec 12896 14776 12898
+ 14776 51
+ 1 14817
+ 14793 51
+ 5 14819
= 14820 8
= 14819 1
+ 51 14775
+ 1 14823
spec 12896 14775 12898
+ 14775 51
+ 1 14826
+ 14792 51
+ 5 14828
= 14829 8
= 14828 1
+ 51 14774
+ 14764 14832
+ 412 304
+ 412 1
+ 51 14835
= 14834 14836
+ 13392 8
+ 13392 1
+ 5 14839
= 14838 14840
all 14841
spec 34 14764 2296
spec 14842 51 14843
spec 14837 14774 14844
+ 14774 51
+ 14764 14846
+ 14791 51
+ 412 14848
= 14849 14835
= 14848 1
+ 51 14773
+ 14764 14852
spec 14837 14773 14844
+ 14773 51
+ 14764 14855
+ 14790 51
+ 412 14857
= 14858 14835
= 14857 1
+ 51 14765
+ 14764 14861
spec 14837 14765 14844
+ 14765 51
+ 14764 14864
+ 413 51
+ 412 14866
= 14867 14835
+ 413 1
+ 1 413
= 14869 14870
spec 15 14765 2296
spec 14871 51 14872
refl 14865
law 14874
subst 14868 14864 14861 14873 14875
+ 14790 1
+ 412 14869
= 14877 14878
+ 13392 5
+ 14880 1
= 14881 14838
all 14882
spec 23 14764 2296
spec 14883 14765 14884
spec 14879 51 14885
subst 14860 14865 14862 14876 14886
subst 14860 14862 14852 14863 14887
refl 14856
law 14889
subst 14859 14855 14852 14888 14890
+ 14791 1
+ 412 14877
= 14892 14893
spec 14883 14773 14884
spec 14894 51 14895
subst 14851 14856 14853 14891 14896
subst 14851 14853 14832 14854 14897
refl 14847
law 14899
subst 14850 14846 14832 14898 14900
+ 14792 1
+ 412 14892
= 14902 14903
spec 14883 14774 14884
spec 14904 51 14905
subst 14831 14847 14833 14901 14906
subst 14831 14833 14823 14845 14907
refl 14827
law 14909
subst 14830 14826 14823 14908 14910
+ 14793 1
+ 5 14902
= 14912 14913
spec 22 14775 11408
spec 14914 51 14915
subst 14822 14827 14824 14911 14916
subst 14822 14824 14814 14825 14917
refl 14818
law 14919
subst 14821 14817 14814 14918 14920
+ 14794 1
+ 5 14912
= 14922 14923
spec 22 14776 11408
spec 14924 51 14925
subst 14813 14818 14815 14921 14926
subst 14813 14815 14805 14816 14927
refl 14809
law 14929
subst 14812 14808 14805 14928 14930
+ 14795 1
+ 5 14922
= 14932 14933
spec 22 14777 11408
spec 14934 51 14935
subst 14804 14809 14806 14931 14936
subst 14804 14806 14779 14807 14937
refl 14800
law 14939
subst 14803 14799 14779 14938 14940
+ 14796 1
+ 51 14932
= 14942 14943
spec 13441 14778 13442
spec 14944 51 14945
subst 14798 14800 14780 14941 14946
s 14779
= 1 14797
+ 14779 0
s 14950
+ 14796 0
s 14952
= 14953 193
add0 14779
law 14955
refl 14951
law 14957
subst 14954 14950 14779 14956 14958
addS 14779 0
law 14960
subst 14798 14951 14948 14959 14961
refl 14789
law 14963
subst 14949 14789 14948 14962 14964
= 14786 193
= 14785 1
+ 1 14764
+ 1 14968
+ 51 14969
* 304 14970
+ 5 412
+ 5 14972
+ 51 14973
* 11623 14974
= 14975 1
+ 1 14774
+ 14970 14977
+ 5 14791
+ 14974 14979
= 14980 1
+ 14969 14977
+ 51 14982
+ 14973 14979
+ 51 14984
= 14985 304
= 14984 1
+ 14968 14977
+ 1 14988
+ 14972 14979
+ 5 14990
= 14991 8
= 14990 1
+ 14764 14977
+ 1 14994
+ 412 14979
+ 5 14996
= 14997 8
+ 412 8
+ 5 14835
= 14999 15000
spec 14842 1 14843
spec 15001 14774 15002
refl 14995
law 15004
subst 14998 14994 14776 15003 15005
+ 14972 1
= 15007 15000
spec 22 14764 11408
spec 15008 14977 15009
subst 14993 14995 14777 15006 15010
refl 14989
law 15012
subst 14992 14988 14777 15011 15013
+ 14973 1
+ 5 15007
= 15015 15016
spec 22 14968 11408
spec 15017 14977 15018
subst 14987 14989 14778 15014 15019
refl 14983
law 15021
subst 14986 14982 14778 15020 15022
+ 14974 1
+ 51 15015
= 15024 15025
spec 13441 14969 13442
spec 15026 14977 15027
subst 14981 14983 14779 15023 15028
* 51 14970
* 1 14970
+ 15030 15031
* 51 14974
* 5 14974
+ 15033 15034
= 15035 1
+ 14970 15031
+ 14974 15034
= 15038 15024
= 15034 1
* 1 14969
+ 52 15041
* 5 14973
+ 11459 15043
= 15044 1
+ 1 15041
+ 5 15043
= 15047 8
= 15043 1
* 1 14968
+ 14764 15050
* 5 14972
+ 412 15052
= 15053 14835
* 5 8
+ 412 59
= 15055 15056
spec 73 1 11512
spec 15057 14764 15058
refl 15051
law 15060
subst 15054 15050 14773 15059 15061
spec 15057 14968 15058
subst 15049 15051 14774 15062 15063
refl 15046
law 15065
subst 15048 15041 14774 15064 15066
+ 1 15043
= 15044 15068
refl 15042
law 15070
subst 15069 52 1 11520 15071
subst 15045 15046 14977 15067 15072
spec 11527 14969 11528
subst 15040 15042 14977 15073 15074
refl 15037
law 15076
subst 15039 15031 14977 15075 15077
+ 1 15034
= 15035 15079
= 15033 1
* 51 14969
+ 13557 15082
* 51 14973
+ 13557 15084
= 15085 1
+ 51 15082
+ 51 15084
= 15088 304
= 15084 1
* 51 14968
+ 55 15091
* 51 14972
+ 233 15093
= 15094 1
+ 1 15091
+ 5 15093
= 15097 8
= 15093 1
* 51 14764
+ 55 15100
* 51 412
+ 233 15102
= 15103 1
+ 1 15100
+ 5 15102
= 15106 8
spec 56 14764 2296
refl 15105
law 15109
subst 15107 15100 14764 15108 15110
+ 1 15102
= 15103 15112
refl 15101
law 15114
subst 15113 55 1 11998 15115
subst 15104 15105 14968 15111 15116
spec 12864 1 12865
spec 12863 14764 15118
subst 15099 15101 14968 15117 15119
refl 15096
law 15121
subst 15098 15091 14968 15120 15122
+ 1 15093
= 15094 15124
refl 15092
law 15126
subst 15125 55 1 11998 15127
subst 15095 15096 14969 15123 15128
spec 12863 14968 15118
subst 15090 15092 14969 15129 15130
refl 15087
law 15132
subst 15089 15082 14969 15131 15133
+ 1 15084
= 15085 15135
refl 15083
law 15137
subst 15136 13557 51 13572 15138
subst 15086 15087 14970 15134 15139
spec 13579 14969 13580
subst 15081 15083 14970 15140 15141
refl 15032
law 15143
subst 15080 15030 14970 15142 15144
subst 15036 15037 14978 15078 15145
spec 11627 1 11628
spec 11626 14970 15147
subst 14976 15032 14978 15146 15148
subst 14976 14978 14779 15029 15149
* 304 14781
* 11623 14784
= 15152 11624
= 14784 1
* 304 304
* 11623 11623
= 15156 1
+ 304 14968
spec 13440 14968 14019
* 1 304
+ 13577 15160
* 51 11623
* 5 11623
+ 15162 15163
= 15164 1
+ 304 15160
+ 11623 15163
= 15167 13439
= 15163 1
+ 52 14764
+ 11459 412
+ 1 412
= 15171 15172
refl 15170
law 15174
subst 15173 52 1 11520 15175
spec 11527 1 11528
subst 15169 15170 14968 15176 15177
refl 15166
law 15179
subst 15168 15160 14968 15178 15180
+ 1 15163
= 15164 15182
= 15162 1
+ 13557 233
= 15185 1
+ 51 55
+ 51 233
= 15188 304
refl 15187
law 15190
subst 15189 55 1 11998 15191
+ 1 233
= 15185 15193
refl 13578
law 15195
subst 15194 13557 51 13572 15196
subst 15186 15187 304 15192 15197
spec 13579 1 13580
subst 15184 13578 304 15198 15199
refl 15161
law 15201
subst 15183 13577 304 15200 15202
subst 15165 15166 15158 15181 15203
spec 11626 304 15147
subst 15157 15161 15158 15204 15205
subst 15157 15158 14970 15159 15206
* 304 193
* 11623 6
= 15209 11624
refl 15208
law 15211
subst 15210 193 304 14042 15212
* 1 6
= 14784 15214
refl 14781
law 15216
subst 15215 193 304 14042 15217
subst 15154 15208 15155 15213 15218
subst 15154 15155 14970 15207 15219
refl 15151
law 15221
subst 15153 14781 14970 15220 15222
* 1 14784
= 14785 15224
refl 14782
law 15226
subst 15225 193 304 14042 15227
subst 14967 15151 14971 15223 15228
subst 14967 14971 14779 15150 15229
refl 14783
law 15231
subst 14966 14782 14779 15230 15232
subst 14788 14948 14789 14965 15233
subst 14788 14789 14780 14947 15234
subst 14787 14783 14780 15235 15232
+ 51 304
+ 51 14968
* 15237 15238
+ 51 11623
+ 51 14972
* 15240 15241
= 15242 1
+ 1 14977
+ 51 15244
+ 15238 15245
+ 5 14979
+ 51 15247
+ 15241 15248
= 15249 1
+ 14968 15245
+ 51 15251
+ 14972 15248
+ 51 15253
= 15254 304
= 15253 1
+ 14764 15245
+ 1 15257
+ 412 15248
+ 5 15259
= 15260 8
= 15259 1
+ 14764 15244
+ 51 15263
+ 412 15247
+ 51 15265
= 15266 304
= 15265 1
spec 15001 14977 15002
subst 15268 14995 14777 15006 15269
refl 15264
law 15271
subst 15267 15263 14777 15270 15272
spec 14837 15244 14844
subst 15262 15264 14805 15273 15274
refl 15258
law 15276
subst 15261 15257 14805 15275 15277
spec 15008 15245 15009
subst 15256 15258 14806 15278 15279
subst 15256 14806 14779 14807 15280
refl 15252
law 15282
subst 15255 15251 14779 15281 15283
+ 15241 1
+ 51 15007
= 15285 15286
spec 13441 14968 13442
spec 15287 15245 15288
subst 15250 15252 14780 15284 15289
* 51 15238
* 304 15238
+ 15291 15292
* 51 15241
* 11623 15241
+ 15294 15295
= 15296 1
+ 15238 15292
+ 15241 15295
= 15299 15285
= 15295 1
+ 1 14773
+ 15238 15302
+ 5 14790
+ 15241 15304
= 15305 1
+ 14968 15302
+ 51 15307
+ 14972 15304
+ 51 15309
= 15310 304
= 15309 1
+ 14764 15302
+ 1 15313
+ 412 15304
+ 5 15315
= 15316 8
spec 15001 14773 15002
refl 15314
law 15319
subst 15317 15313 14977 15318 15320
spec 15008 15302 15009
subst 15312 15314 15244 15321 15322
refl 15308
law 15324
subst 15311 15307 15244 15323 15325
spec 15287 15302 15288
subst 15306 15308 15245 15326 15327
* 1 15238
+ 15291 15329
* 5 15241
+ 15294 15331
= 15332 1
+ 15238 15329
+ 15241 15331
= 15335 15285
= 15331 1
+ 52 15050
+ 11459 15052
= 15339 1
+ 1 15050
+ 5 15052
= 15342 8
refl 15341
law 15344
subst 15343 15050 14773 15059 15345
+ 1 15052
= 15339 15347
refl 15338
law 15349
subst 15348 52 1 11520 15350
subst 15340 15341 15302 15346 15351
spec 11527 14968 11528
subst 15337 15338 15302 15352 15353
refl 15334
law 15355
subst 15336 15329 15302 15354 15356
+ 1 15331
= 15332 15358
= 15294 1
+ 13557 15091
+ 13557 15093
= 15362 1
+ 51 15091
+ 51 15093
= 15365 304
refl 15364
law 15367
subst 15366 15091 14968 15120 15368
= 15362 15124
refl 15361
law 15371
subst 15370 13557 51 13572 15372
subst 15363 15364 15238 15369 15373
spec 13579 14968 13580
subst 15360 15361 15238 15374 15375
refl 15330
law 15377
subst 15359 15291 15238 15376 15378
subst 15333 15334 15303 15357 15379
spec 11626 15238 15147
subst 15301 15330 15303 15380 15381
subst 15301 15303 15245 15328 15382
refl 15298
law 15384
subst 15300 15292 15245 15383 15385
+ 1 15295
= 15296 15387
refl 15293
law 15389
subst 15388 15291 15238 15376 15390
subst 15297 15298 15246 15386 15391
* 15240 1
+ 55 11624
= 15393 15394
spec 11627 304 11628
spec 15395 15238 15396
subst 15243 15293 15246 15392 15397
subst 15243 15246 14780 15290 15398
* 193 1
s 15400
* 15237 15401
* 15240 14770
= 15403 15393
= 14770 1
+ 14968 51
+ 14972 51
= 15407 1
+ 51 14764
+ 1 15409
spec 12896 14764 12898
+ 14764 51
+ 1 15412
+ 412 51
+ 5 15414
= 15415 8
= 14835 15172
spec 15 14764 2296
spec 15417 51 15418
refl 15413
law 15420
subst 15416 15412 15409 15419 15421
spec 15008 51 15009
subst 15408 15413 15410 15422 15423
subst 15408 15410 15238 15411 15424
s 14968
= 1 15407
+ 14968 0
s 15428
+ 14972 0
s 15430
= 15431 193
add0 14968
law 15433
refl 15429
law 15435
subst 15432 15428 14968 15434 15436
addS 14968 0
law 15438
subst 15408 15429 15426 15437 15439
refl 15406
law 15441
subst 15427 15406 15426 15440 15442
= 14770 193
= 14769 1
* 304 1
* 11623 5
= 15447 1
+ 55 14764
+ 233 412
= 15450 15172
refl 15449
law 15452
subst 15451 55 1 11998 15453
spec 11626 1 15147
subst 15448 15449 14968 15454 15455
= 14769 64
refl 15400
law 15458
subst 15457 193 304 14042 15459
subst 15445 15446 14968 15456 15460
refl 15401
law 15462
subst 15444 15400 14968 15461 15463
subst 15405 15426 15406 15443 15464
subst 15405 15406 15238 15425 15465
refl 15402
law 15467
subst 15404 15401 15238 15466 15468
* 1 14770
= 14771 15470
s 193
= 8340 1
+ 304 51
+ 11623 51
= 15475 1
+ 51 14023
+ 51 13994
= 15478 304
refl 15477
law 15480
subst 15479 14023 304 14025 15481
spec 13440 51 14019
subst 15476 15477 15237 15482 15483
s 304
= 1 15475
+ 304 0
s 15487
+ 11623 0
s 15489
= 15490 193
add0 304
law 15492
refl 15488
law 15494
subst 15491 15487 304 15493 15495
addS 304 0
law 15497
subst 15476 15488 15485 15496 15498
refl 15474
law 15500
subst 15486 15474 15485 15499 15501
= 8340 193
refl 15472
law 15504
subst 15503 193 304 14042 15505
subst 15473 15485 15474 15502 15506
subst 15473 15474 15237 15484 15507
* 15472 15401
refl 15509
law 15510
subst 15471 15472 15237 15508 15511
subst 14772 15402 15239 15469 15512
subst 14772 15239 14780 15399 15513
subst 14772 14780 14783 15236 15514
subst 14767 193 5 14768 15515
mp 14760 14761 15516
intro 15517
mp 14757 2296 15518
intro 15519
gen 15520
mp 196 14750 15521
intro 15522
dne 15523
intro 15524
gen 15525
mp 420 14748 15526
intro 15527
mp 317 3054 2296
mp 3050 15529 3127
intro 15530
mp 192 3049 15531
intro 15532
gen 15533
mp 411 15528 15534
intro 15535
imp 398 89
all 15537
= 10043 17
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
imp 688 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
* 193 5
spec 388 15549 2296
spec 15548 17 15550
imp 696 89
all 15552
imp 15553 89
spec 15552 1 2296
imp 10050 696
* 453 1
+ 15557 5
= 15558 584
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 7824 15563
imp 15564 89
imp 15565 7833
all 15566
= 391 591
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 257 15572
imp 15573 89
= 591 259
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 257 15579
imp 15580 89
imp 15574 15581
all 15582
all 15583
spec 402 112 2296
spec 15584 17 15585
spec 15567 5 15586
spec 15556 1 15587
mp 398 15588 2296
mp 266 15555 15589
intro 15590
mp 15554 2296 15591
intro 15592
gen 15593
mp 15538 15551 15594
intro 15595
dne 15596
gen 15597
gen 15598
gen 15599
mp 409 15536 15600
intro 15601
mp 397 2296 10189
intro 15603
dne 15604
mp 257 2296 15605
mp 395 2296 2296
intro 15607
intro 15608
mp 397 2296 15609
intro 15610
dne 15611
spec 536 1 2296
= 1 10202
subst 15614 391 127 2296 10210
subst 4513 391 259 10211 15615
mp 260 15613 15616
intro 15617
mp 538 2296 15618
intro 15619
gen 15620
mp 394 15612 15621
intro 15622
dne 15623
mp 263 15606 15624
intro 15625
intro 15626
gen 15627
gen 15628
gen 15629
gen 15630
mp 403 15602 15631
intro 15632
= 377 168
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 375 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 387 15643
all 15644
= 7 168
imp 15646 89
all 15647
imp 15648 89
+ 14751 5
= 15650 0
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 15649 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
ind 387
+ 58 0
= 15662 0
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 308 15667
imp 15668 89
spec 15658 0 2296
mp 308 2296 13960
* 193 0
+ 15672 0
= 15673 0
spec 15664 0 2296
* 6 0
+ 15676 0
= 15677 1
mul0 193
law 15679
add0 15672
law 15681
subst 15678 15672 0 15680 15682
mp 15674 15675 15683
intro 15684
mp 15666 15671 15685
intro 15686
mp 15669 15670 15687
intro 15688
mp 15660 15661 15689
+ 643 5
= 15691 371
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 13064 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
mp 381 2296 2296
intro 15702
intro 15703
mp 383 2296 15704
intro 15705
dne 15706
+ 10248 5
= 15708 633
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
imp 13151 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
= 6 371
imp 15719 89
= 8038 633
imp 15721 89
all 15722
imp 15723 89
+ 643 168
= 15725 371
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15724 15730
imp 15731 89
spec 15716 6 2296
imp 13993 89
= 8043 5
imp 15735 89
all 15736
imp 15737 89
imp 15734 15738
imp 7272 15739
spec 210 6 2296
spec 15740 371 15741
mp 9376 15742 2296
mp 15720 15743 2296
mp 15724 2296 15744
+ 376 6
= 15746 168
spec 15727 1 2296
+ 640 168
= 15749 1
s 377
s 10232
= 15752 193
refl 15751
law 15754
subst 15753 377 17 2296 15755
addS 376 5
law 15757
subst 15750 15751 168 15756 15758
mp 15747 15748 15759
intro 15760
mp 15729 15745 15761
intro 15762
mp 15732 15733 15763
intro 15764
mp 15718 2296 15765
intro 15766
+ 643 0
= 15768 371
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
imp 10982 15773
imp 15774 89
spec 15716 0 2296
spec 308 112 2296
mp 10982 2296 15777
* 371 193
+ 15779 0
= 15780 168
spec 15770 193 2296
+ 10675 0
= 15783 1
+ 376 371
= 10516 1
+ 64 1
+ 64 168
= 15787 15788
= 1 633
= 1 168
refl 6
law 15792
subst 15791 6 371 2296 15793
refl 371
law 15795
subst 15790 371 6 15794 15796
+ 58 6
refl 15798
law 15799
subst 15789 6 371 15797 15800
subst 15786 15746 168 15759 15801
mulS 371 1
law 15803
add0 15779
law 15805
subst 15784 15779 15785 15804 15806
subst 15784 15785 168 15802 15807
mp 15781 15782 15808
intro 15809
mp 15772 15778 15810
intro 15811
mp 15775 15776 15812
intro 15813
mp 15718 2296 15814
intro 15815
mp 15720 15767 15816
intro 15817
dne 15818
mp 15718 2296 15819
intro 15820
gen 15821
mp 380 15707 15822
intro 15823
dne 15824
intro 15825
mp 383 2296 10406
intro 15827
dne 15828
mp 375 15826 15829
mp 15701 2296 15830
intro 15831
gen 15832
mp 386 2296 15833
intro 15834
dne 15835
intro 15836
gen 15837
mp 15645 15690 15838
gen 15839
mp 389 15633 15840
intro 15841
= 8 371
imp 15843 89
all 15844
imp 15845 89
imp 15846 356
imp 317 15847
all 15848
imp 15849 360
imp 15850 89
imp 15851 89
imp 317 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 368 15857
all 15858
imp 216 89
all 15860
imp 15861 89
imp 15862 356
imp 317 15863
all 15864
imp 15865 200
imp 15866 89
imp 15867 89
imp 317 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
ind 368
= 59 168
imp 15875 89
all 15876
imp 15877 89
imp 15862 15878
imp 317 15879
all 15880
imp 102 89
imp 15881 15882
imp 15883 89
imp 15884 89
imp 308 15885
imp 15886 89
spec 15871 193 2296
= 304 0
imp 15889 89
all 15890
imp 15891 89
spec 181 0 2296
imp 108 317
imp 313 15894
all 15895
spec 125 51 2296
spec 15896 1 15897
spec 15895 0 15898
mp 317 15899 2296
mp 15862 15900 2296
mp 15892 15893 15901
intro 15902
dne 15903
intro 15904
intro 15905
gen 15906
mp 15881 2296 15907
mp 102 15908 10025
intro 15909
mp 15884 15671 15910
intro 15911
mp 15887 15888 15912
intro 15913
mp 15873 15874 15914
= 8 633
imp 15916 89
all 15917
imp 15918 89
imp 15919 356
imp 317 15920
all 15921
imp 707 89
imp 15922 15923
imp 15924 89
imp 15925 89
imp 317 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
* 5 168
= 304 15932
imp 15933 89
all 15934
imp 15935 89
* 17 371
= 59 15937
imp 15938 89
all 15939
imp 15940 89
imp 15846 15941
imp 317 15942
all 15943
= 113 15932
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15944 15949
imp 15950 89
imp 15951 89
imp 15936 15952
imp 15953 89
spec 15929 15214 2296
= 304 168
imp 15956 89
all 15957
imp 15958 89
spec 323 6 7038
mp 317 15960 2296
spec 308 5 2296
mp 15959 15961 15962
mp 15936 2296 15963
imp 15791 89
= 70 112
imp 15966 89
all 15967
imp 15968 89
= 70 148
imp 15970 89
all 15971
imp 15972 89
imp 15969 15973
spec 337 1 2296
spec 336 5 15975
spec 15974 168 15976
imp 436 488
imp 317 15978
spec 15979 1 2296
mp 317 15980 2296
spec 339 17 13274
spec 209 168 10772
mp 15846 15983 2296
mp 15965 15984 2296
mp 375 15982 15985
mp 352 15981 15986
mp 356 15977 15987
mp 15941 2296 15988
intro 15989
= 64 15932
spec 15939 5 2296
= 1178 15937
subst 3124 1 168 2296 3126
* 1 371
= 376 15995
spec 66 168 2296
spec 15996 5 15997
subst 15993 168 1 15994 15998
mp 15991 15992 15999
intro 16000
mp 15941 2296 16001
intro 16002
mp 15965 15990 16003
intro 16004
dne 16005
intro 16006
intro 16007
gen 16008
mp 15944 2296 16009
= 8 15932
imp 16011 89
all 16012
imp 16013 89
spec 9177 1 9178
spec 10927 15214 16015
mp 121 16016 2296
spec 347 1 2296
spec 346 6 16018
mp 15959 16019 15962
mp 16014 16017 16020
mp 15948 16010 16021
intro 16022
mp 15951 15964 16023
intro 16024
mp 15954 15955 16025
intro 16026
intro 16027
mp 121 2296 2296
intro 16029
intro 16030
mp 361 2296 16031
intro 16032
dne 16033
mp 121 16028 16034
intro 16035
mp 359 2296 2296
intro 16037
intro 16038
mp 361 2296 16039
intro 16040
dne 16041
mp 359 16036 16042
intro 16043
mp 362 2296 2296
intro 16045
intro 16046
mp 364 2296 16047
intro 16048
dne 16049
mp 362 16044 16050
intro 16051
mp 364 2296 9333
intro 16053
dne 16054
mp 317 16052 16055
intro 16056
mp 365 16057 2296
mp 15931 2296 16058
intro 16059
gen 16060
mp 367 2296 16061
intro 16062
dne 16063
intro 16064
gen 16065
mp 15859 15915 16066
gen 16067
mp 370 15842 16068
intro 16069
+ 11462 1
= 16071 69
imp 16072 89
all 16073
imp 16074 89
= 25 11462
imp 16076 89
all 16077
imp 16078 89
= 113 12267
imp 16080 89
all 16081
imp 16082 89
+ 12267 1
= 16084 5
imp 16085 89
all 16086
imp 16087 89
imp 16088 121
imp 16083 16089
spec 10928 11459 10929
spec 16090 59 16091
= 5 11459
spec 10779 11459 10780
= 1 11462
refl 11459
law 16096
subst 16095 11459 5 5700 16097
mp 16093 16094 16098
mp 16079 16092 16099
= 16084 148
imp 16101 89
all 16102
imp 16103 89
imp 317 16104
imp 13086 16105
= 147 4502
imp 16107 89
all 16108
imp 16109 89
imp 108 16110
imp 10974 16111
all 16112
+ 3148 1
= 16114 148
imp 16115 89
all 16116
imp 16117 89
imp 108 16118
imp 3783 16119
all 16120
all 16121
spec 157 5 2296
spec 16122 5 16123
spec 16113 51 16124
spec 16106 1 16125
mp 9368 16126 9370
mp 317 16127 2296
mp 16075 16100 16128
intro 16129
gen 16130
gen 16131
mp 348 16070 16132
intro 16133
+ 5990 1
= 16135 13994
imp 16136 89
all 16137
imp 16138 89
= 6045 18
imp 16140 89
all 16141
imp 16142 89
imp 16143 1432
all 16144
spec 166 5 2296
spec 16145 1 16146
spec 164 51 16147
= 169 13994
imp 16149 89
all 16150
imp 16151 89
= 16135 168
imp 16153 89
all 16154
imp 16155 89
+ 5995 1
= 16157 371
imp 16158 89
all 16159
imp 16160 89
= 16157 5
imp 16162 89
all 16163
imp 16164 89
imp 7272 16165
imp 16161 16166
+ 6032 1
= 16168 17
imp 16169 89
all 16170
imp 16171 89
= 16168 5
imp 16173 89
all 16174
imp 16175 89
imp 108 16176
imp 16172 16177
all 16178
spec 125 13994 2296
spec 16179 6 16180
spec 16167 14023 16181
= 13994 6
imp 13997 16165
spec 110 13994 2296
spec 16184 6 16185
subst 15791 6 11623 14012 15793
subst 13997 11623 6 16187 13995
mp 16183 16186 16188
mp 16156 16182 16189
= 7 13994
imp 16191 89
all 16192
imp 16193 89
= 737 168
imp 16195 89
all 16196
imp 16197 89
imp 186 7272
imp 16198 16199
spec 7285 193 7286
spec 16200 14023 16201
mp 173 16202 2296
= 193 14023
imp 14022 186
spec 110 193 2296
spec 16205 14023 16206
subst 14026 14023 304 14025 14040
subst 14022 304 14023 16208 14042
mp 16204 16207 16209
mp 16194 16203 16210
mp 16152 16190 16211
mp 16139 16148 16212
intro 16213
gen 16214
gen 16215
mp 341 16134 16216
intro 16217
= 1097 421
imp 16219 89
all 16220
imp 16221 89
* 112 64
= 16223 69
spec 16220 64 2296
* 127 3154
= 16226 1
* 326 5
* 4502 17
= 16229 1178
refl 16228
law 16231
subst 16230 326 17 2296 16232
= 1 16229
spec 5912 5 5913
subst 16234 16228 16223 16235 16232
subst 16227 16228 69 16233 16236
mp 16224 16225 16237
intro 16238
mp 16222 2296 16239
intro 16240
gen 16241
mp 329 2296 16242
intro 16243
dne 16244
intro 16245
gen 16246
gen 16247
gen 16248
mp 338 16218 16249
intro 16250
+ 13557 1
= 16252 69
imp 16253 89
all 16254
imp 16255 89
= 304 13557
imp 16257 89
all 16258
imp 16259 89
= 16252 5
imp 16261 89
all 16262
imp 16263 89
imp 16264 317
imp 16260 16265
spec 15896 13557 15897
spec 16266 59 16267
= 51 13557
= 51 1
imp 16270 317
spec 110 51 2296
spec 16271 13557 16272
= 1 13557
refl 13557
law 16275
subst 16274 13557 51 13572 16276
mp 16269 16273 16277
mp 16260 16268 16278
= 16252 148
imp 16280 89
all 16281
imp 16282 89
imp 317 16283
imp 565 16284
= 10993 4502
imp 16286 89
all 16287
imp 16288 89
imp 108 16289
imp 432 16290
all 16291
spec 11008 5 11009
spec 16292 51 16293
spec 16285 1 16294
mp 313 16295 2296
mp 317 16296 2296
mp 16256 16279 16297
intro 16298
intro 16299
gen 16300
gen 16301
mp 325 16251 16302
intro 16303
imp 97 308
spec 175 0 2296
spec 16305 1 16306
mp 97 16307 13046
gen 16308
mp 309 16304 16309
intro 16310
= 51 240
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 238 16316
imp 16317 89
= 51 259
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 257 16323
imp 16324 89
s 3150
+ 16326 1
= 16327 273
imp 16328 89
all 16329
imp 16330 89
+ 278 3150
= 51 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 16331 16337
imp 16338 89
imp 16325 16339
imp 251 16340
all 16341
all 16342
imp 16318 89
imp 16343 16344
imp 16345 89
imp 16346 89
imp 16318 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
spec 300 51 2296
s 13557
= 232 16354
imp 16355 89
all 16356
imp 16357 89
* 1 16354
+ 16359 51
= 51 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16358 16365
imp 16366 89
* 168 51
s 16368
= 7 16369
imp 16370 89
all 16371
imp 16372 89
* 1 16369
+ 16374 5
= 51 16375
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 16373 16380
imp 16381 89
s 5084
+ 16383 1
* 271 51
s 16385
= 16384 16386
imp 16387 89
all 16388
imp 16389 89
* 1 16386
+ 16391 5084
= 51 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 16390 16397
imp 16398 89
imp 16382 16399
imp 251 16400
all 16401
all 16402
imp 16367 89
imp 16403 16404
imp 16405 89
imp 16406 89
imp 16367 16407
imp 16408 89
spec 16350 51 2296
+ 231 0
= 16411 16354
spec 16356 0 2296
= 16411 1
+ 51 51
= 1 16354
= 16354 1
= 1 16415
= 16415 1
+ 51 0
s 16420
= 16421 193
add0 51
law 16423
refl 16421
law 16425
subst 16422 16420 51 16424 16426
addS 51 0
law 16428
subst 16419 16421 231 16427 16429
refl 16415
law 16431
subst 16418 16415 231 16430 16432
= 16354 193
refl 16354
law 16435
subst 16434 13557 51 13572 16436
subst 16417 231 16415 16433 16437
subst 16416 16354 16415 16438 16436
+ 16415 0
add0 16415
law 16441
= 16411 14028
refl 16411
law 16444
subst 16443 231 16415 16433 16445
subst 16414 16440 16415 16442 16446
subst 16414 16415 16354 16439 16447
mp 16412 16413 16448
intro 16449
mp 16358 2296 16450
* 0 16354
+ 16452 51
= 51 16453
spec 16362 0 2296
= 1 16453
= 16453 1
+ 0 51
spec 3 51 2296
= 16453 14023
= 16452 1
* 0 16415
spec 49 16415 2296
= 16452 48
refl 16452
law 16465
subst 16464 16354 16415 16438 16466
subst 16461 16462 0 16463 16467
refl 16453
law 16469
subst 16460 16452 0 16468 16470
subst 16457 16458 51 16459 16471
subst 16456 16453 51 16472 16470
mp 16454 16455 16473
intro 16474
mp 16364 16451 16475
intro 16476
mp 16367 2296 16477
mp 16403 2296 9432
mp 16367 16479 16477
intro 16480
mp 16406 16478 16481
intro 16482
mp 16409 16410 16483
intro 16484
mp 16352 16353 16485
intro 16486
gen 16487
mp 303 16311 16488
intro 16489
imp 117 89
= 221 220
= 220 3135
= 17 112
imp 16493 16494
imp 13965 16495
= 3135 221
imp 16497 1607
imp 1432 16498
all 16499
spec 226 5 2296
spec 16500 17 16501
spec 16496 1 16502
imp 15923 436
spec 206 17 2296
spec 16504 5 16505
mp 16491 16506 2296
mp 447 16503 16507
* 112 6
= 1 16509
refl 220
law 16511
subst 16510 220 221 2296 16512
mp 16492 16508 16513
subst 2660 5 17 16514 3014
mp 37 2296 16515
intro 16516
= 3135 220
imp 16518 6713
imp 132 16519
= 3132 221
= 127 5
imp 16521 16522
imp 4004 16523
all 16524
spec 226 17 2296
spec 16525 5 16526
spec 16520 1 16527
mp 117 16528 2296
mp 222 16529 2296
mp 37 2296 16530
intro 16531
mp 16491 16517 16532
intro 16533
dne 16534
intro 16535
gen 16536
gen 16537
gen 16538
mp 230 16490 16539
intro 16540
= 15214 0
= 127 128
= 1 11637
refl 5720
law 16545
subst 16544 5720 112 12431 16546
subst 16543 0 1 3127 16547
subst 3745 113 17 2296 16548
intro 16549
= 15787 0
= 12104 0
imp 16552 191
spec 218 64 2296
spec 16553 1 16554
+ 3154 5
= 16556 1
= 1 15932
mulS 1 5
law 16559
refl 15214
law 16561
subst 16558 15214 15787 16560 16562
subst 16557 15214 0 2296 16563
mp 16551 16555 16564
mp 191 16550 16565
intro 16566
+ 16509 15214
+ 16509 0
= 16568 16569
+ 1 15932
= 16571 14028
= 15932 0
imp 16572 16573
+ 1 15937
= 16575 13
= 15937 5
imp 16576 16577
all 16578
spec 46 15214 2296
spec 16579 0 16580
spec 16574 16509 16581
* 127 168
+ 16583 15932
= 16584 1
* 113 6
* 6044 168
= 16587 1
* 17 6
* 112 168
= 16590 1
+ 16583 0
= 1 16592
add0 16509
law 16594
refl 16569
law 16596
subst 16593 16569 16509 16595 16597
= 1 16583
refl 16509
law 16600
subst 16599 16509 16589 2296 16601
subst 16591 16509 16569 16598 16602
* 1 168
= 16587 16604
refl 16586
law 16606
subst 16605 113 17 2296 16607
subst 16588 16589 16569 16603 16608
+ 5084 112
+ 64 16610
+ 1 16611
= 1 16587
* 5991 11623
+ 5 127
* 16615 5962
= 16616 1
+ 1 64
+ 16618 16610
+ 14264 1
+ 5 12104
= 16620 16621
spec 22 64 11408
spec 16622 16610 16623
* 1 11623
* 112 11623
+ 16625 16626
* 5 5962
* 127 5962
+ 16628 16629
= 16630 1
+ 16618 16626
+ 14264 16629
= 16633 16620
= 16629 1
+ 112 5084
spec 11853 5084 11854
+ 12267 148
* 127 51
+ 16639 146
= 16640 1
+ 112 148
+ 127 146
= 16643 128
refl 16642
law 16645
subst 16644 148 5084 5100 16646
= 16640 14549
spec 53 112 2296
refl 16638
law 16650
subst 16648 12267 112 16649 16651
subst 16641 16642 16636 16647 16652
* 127 304
+ 16639 1097
= 16654 16655
spec 14334 51 14335
spec 16656 5 16657
subst 16635 16638 16636 16653 16658
subst 16635 16636 16610 16637 16659
refl 16632
law 16661
subst 16634 16626 16610 16660 16662
+ 1 16629
= 16630 16664
= 16628 1
+ 52 64
+ 11459 3154
+ 1 3154
= 16668 16669
refl 16667
law 16671
subst 16670 52 1 11520 16672
spec 11527 5 11528
subst 16666 16667 16618 16673 16674
refl 16627
law 16676
subst 16665 16625 16618 16675 16677
subst 16631 16632 16619 16663 16678
* 16615 1
+ 59 1097
= 16680 16681
spec 79 112 11538
spec 16682 11623 16683
subst 16617 16627 16619 16679 16684
subst 16617 16619 16612 16624 16685
* 5991 6
* 16615 168
= 16688 16680
refl 16687
law 16690
subst 16689 6 11623 14012 16691
spec 11853 1 11854
subst 16605 113 5991 16693 16607
subst 16588 16687 16614 16692 16694
subst 16588 16614 16612 16686 16695
subst 16613 16586 16612 16696 16607
+ 16610 16618
+ 5068 127
+ 16699 14264
= 16700 1
+ 64 112
+ 1 16702
+ 5084 16703
+ 3154 127
+ 5 16705
+ 5068 16706
= 16707 1
+ 5084 16702
+ 1 16709
+ 5068 16705
+ 5 16711
= 16712 8
+ 5068 12104
+ 3154 13426
= 16714 16715
spec 14441 64 14442
spec 16716 112 16717
refl 16710
law 16719
subst 16713 16709 16611 16718 16720
spec 14441 1 14442
spec 13428 16702 16722
subst 16708 16710 16612 16721 16723
+ 112 16618
+ 5084 16725
+ 127 14264
+ 5068 16727
= 16728 13426
= 16727 1
+ 112 64
+ 1 16731
+ 127 3154
+ 5 16733
= 16734 8
spec 11853 64 11854
refl 16732
law 16737
subst 16735 16731 16702 16736 16738
spec 6027 64 11873
subst 16730 16732 16703 16739 16740
refl 16726
law 16742
subst 16729 16725 16703 16741 16743
+ 16699 1
+ 5068 128
= 16745 16746
+ 869 5
+ 16748 1
= 16749 14437
all 16750
spec 23 5084 2296
spec 16751 112 16752
spec 16747 16618 16753
subst 16701 16726 16704 16744 16754
subst 16701 16704 16612 16724 16755
+ 16610 15214
+ 16699 15932
= 16758 16745
= 15932 1
= 15932 59
subst 16761 6 11623 14012 16562
subst 16760 16625 16618 16675 16762
refl 16757
law 16764
subst 16759 15214 16618 16763 16765
= 16584 16571
= 16583 1
= 16583 1097
subst 16769 6 11623 14012 16601
subst 16768 16626 16610 16660 16770
refl 16568
law 16772
subst 16767 16509 16610 16771 16773
subst 16585 16757 16698 16766 16774
subst 16585 16698 16612 16756 16775
subst 16585 16612 16586 16697 16776
subst 16585 16586 16569 16609 16777
mp 16570 16582 16778
mp 16542 16567 16779
mp 6713 2296 16780
intro 16781
gen 16782
mp 116 2296 16783
intro 16784
dne 16785
intro 16786
intro 16787
gen 16788
gen 16789
gen 16790
mp 227 16541 16791
intro 16792
+ 5 193
= 16794 0
= 193 0
imp 16795 16796
imp 217 16797
all 16798
= 14028 0
imp 16800 1470
ind 217
intro 4225
mp 16801 16802 16803
= 9 0
nz 8
law 16806
s 18
= 16808 1
+ 17 6
= 1 16810
addS 5 1
law 16812
refl 16794
law 16814
subst 16811 16794 9 16813 16815
subst 16809 16794 0 2296 16816
mp 16805 16807 16817
intro 16818
dne 16819
intro 16820
intro 16821
gen 16822
mp 16799 16804 16823
gen 16824
mp 219 16793 16825
intro 16826
spec 7285 1 7286
spec 13040 5 16828
spec 8321 1 8322
mp 108 16830 2296
mp 187 16831 2296
mp 186 16829 16832
mp 204 16833 2296
mp 9413 9414 16834
intro 16835
dne 16836
intro 16837
intro 16838
gen 16839
gen 16840
mp 215 16827 16841
intro 16842
mp 192 3049 2296
= 634 112
imp 16845 89
all 16846
imp 16847 89
spec 16846 1 2296
+ 633 5
= 16850 1
= 1 133
refl 135
law 16853
subst 16852 135 17 2296 16854
subst 6716 17 135 16855 6724
= 16850 128
+ 51 5991
+ 112 193
+ 127 6
= 1 16860
= 16860 1
+ 127 11623
= 16863 1
+ 51 6044
= 16865 304
refl 6023
law 16867
subst 16866 113 5991 16693 16868
+ 127 304
+ 51 128
= 16870 16871
spec 11865 51 11866
spec 16872 1 16873
subst 16864 6023 16858 16869 16874
= 16860 128
refl 16859
law 16877
subst 16876 193 304 14042 16878
subst 16862 6022 16858 16875 16879
subst 16861 16859 16858 16880 16878
+ 5964 1
+ 6020 5
= 16883 1
+ 6020 1
= 16885 16871
spec 13441 112 13442
spec 16886 1 16887
subst 16884 6023 16858 16869 16888
= 16850 13
refl 737
law 16891
subst 16890 371 5964 12441 16892
subst 16851 16882 16858 16889 16893
subst 16851 16858 16859 16881 16894
subst 16857 193 5 14768 16895
subst 16851 135 17 16856 16896
mp 13035 16849 16897
intro 16898
mp 16848 2296 16899
intro 16900
gen 16901
mp 196 16844 16902
intro 16903
dne 16904
mp 13038 2296 16905
intro 16906
= 112 113
subst 16908 0 1 3127 5726
subst 2727 25 5 2296 16909
mp 37 2296 16910
intro 16911
dne 16912
mp 13038 2296 16913
intro 16914
mp 192 16907 16915
intro 16916
dne 16917
mp 13038 2296 16918
intro 16919
gen 16920
mp 107 2296 16921
intro 16922
dne 16923
intro 16924
intro 16925
gen 16926
gen 16927
mp 211 16843 16928
intro 16929
imp 186 89
= 8 168
imp 16932 89
all 16933
imp 16934 89
imp 16931 16935
all 16936
imp 206 16937
all 16938
imp 97 89
imp 16940 15862
all 16941
ind 206
mp 97 2296 13046
intro 16944
dne 16945
intro 16946
gen 16947
mp 16942 16943 16948
= 25 371
imp 16950 89
all 16951
imp 16952 89
spec 175 1 2296
spec 174 17 16954
spec 16504 1 2296
= 634 6
imp 16957 89
all 16958
imp 16959 89
imp 707 16960
spec 175 17 2296
spec 16961 1 16962
mp 121 16963 2296
subst 7282 193 5 14768 16964
mp 13038 2296 16965
intro 16966
mp 360 16956 16967
mp 352 16955 16968
subst 15919 193 5 14768 16969
mp 16953 2296 16970
intro 16971
gen 16972
mp 196 16844 16973
intro 16974
dne 16975
mp 16935 2296 16976
intro 16977
spec 97 6 2296
subst 15846 0 1 3127 16979
mp 16935 2296 16980
intro 16981
mp 192 16978 16982
intro 16983
dne 16984
intro 16985
gen 16986
intro 16987
gen 16988
mp 16939 16949 16989
mp 207 16930 16990
intro 16991
imp 16796 89
= 6 193
imp 16994 89
all 16995
imp 16996 89
imp 16993 16997
imp 198 16998
all 16999
= 0 193
imp 17001 89
all 17002
imp 17003 89
imp 1483 17004
ind 198
dne 4227
intro 17007
mp 17005 17006 17008
= 193 193
spec 16995 1 2296
refl 193
law 17012
mp 17010 17011 17013
intro 17014
intro 17015
intro 17016
gen 17017
mp 17000 17009 17018
mp 199 16992 17019
intro 17020
mp 186 16829 2296
spec 110 1 2296
spec 109 5 17023
subst 2660 5 1 2296 3014
mp 3124 17024 17025
mp 204 17022 17026
mp 9413 9414 17027
intro 17028
intro 17029
gen 17030
gen 17031
mp 190 17021 17032
intro 17033
nz 1
law 17035
= 16794 13998
+ 1 6
= 17038 14028
= 6 0
imp 17039 17040
+ 1 168
= 17042 13
= 168 5
imp 17043 17044
all 17045
spec 46 193 2296
spec 17046 0 17047
spec 17041 5 17048
= 16810 1
= 1 5719
refl 13998
law 17052
subst 17051 13998 5 14002 17053
subst 13978 5 13998 17054 2296
+ 17 11623
= 17056 1
+ 17 304
= 17058 13987
spec 11707 51 11708
spec 17059 1 17060
subst 17057 12895 13975 13985 17061
= 16810 25
subst 17063 193 304 14042 16815
subst 17050 12894 13975 17062 17064
subst 17050 13975 7 14017 17065
subst 17050 7 13998 17055 17066
mp 17037 17049 17067
mp 16796 17036 17068
mp 89 2296 17069
intro 17070
gen 17071
mp 179 2296 17072
intro 17073
dne 17074
intro 17075
gen 17076
mp 182 17034 17077
intro 17078
spec 16196 1 2296
+ 371 5
= 17081 193
= 1 135
refl 25
law 17084
subst 17083 25 5 2296 17085
subst 2660 5 25 17086 3014
= 17081 1
+ 51 42
s 25
s 135
= 1 17091
= 17091 1
+ 42 51
+ 5 112
+ 17095 51
= 17096 1
+ 1 5962
spec 12896 17 12898
+ 1 5990
+ 5 5995
= 17101 8
refl 17100
law 17103
subst 17102 5990 5962 5994 17104
+ 17095 1
= 17106 11705
spec 22 17 11408
spec 17107 51 17108
subst 17097 17100 17098 17105 17109
subst 17097 17098 17089 17099 17110
s 42
= 1 17096
+ 42 0
s 17114
+ 17095 0
s 17116
= 17117 193
add0 42
law 17119
refl 17115
law 17121
subst 17118 17114 42 17120 17122
addS 42 0
law 17124
subst 17097 17115 17112 17123 17125
refl 17094
law 17127
subst 17113 17094 17112 17126 17128
= 17091 193
spec 5992 1 5993
refl 17090
law 17132
subst 17130 25 42 17131 17133
subst 17093 17112 17094 17129 17134
subst 17093 17094 17089 17111 17135
subst 17092 17090 17089 17136 17133
+ 5964 5
= 17138 1
+ 51 135
= 17140 304
refl 13987
law 17142
subst 17141 25 42 17131 17143
= 16882 6023
spec 13441 17 13442
spec 17145 1 17146
subst 17139 13987 17089 17144 17147
= 17081 13
refl 169
law 17150
subst 17149 168 5962 6010 17151
subst 17088 13986 17089 17148 17152
subst 17088 17089 17090 17137 17153
subst 17082 25 5 17087 17154
mp 170 17080 17155
intro 17156
mp 16198 2296 17157
intro 17158
gen 17159
mp 107 2296 17160
intro 17161
dne 17162
intro 17163
gen 17164
gen 17165
mp 176 17079 17166
intro 17167
spec 130 1 2296
+ 113 5
= 17170 18
= 6045 113
= 6044 112
imp 17172 17173
= 8876 8
= 8875 5
imp 17175 17176
all 17177
spec 40 113 2296
spec 17178 17 17179
spec 17174 5 17180
+ 6044 17
= 17182 1
+ 1 17095
+ 133 5
= 1 17185
= 17185 1
+ 5957 5
= 17188 1
+ 5 5991
spec 32 112 11723
+ 17 6044
= 17192 25
refl 11705
law 17194
subst 17193 113 5991 16693 17195
+ 5957 1
+ 17 128
= 17197 17198
spec 11366 112 11367
spec 17199 1 17200
subst 17189 11705 17190 17196 17201
subst 17189 17190 17184 17191 17202
= 17185 13
spec 11853 5 11854
refl 159
law 17206
subst 17204 135 17095 17205 17207
subst 17187 17106 17184 17203 17208
subst 17186 159 17184 17209 17207
+ 5991 5
+ 16615 17
= 17212 1
+ 1 135
+ 5 133
= 17215 8
refl 17214
law 17217
subst 17216 135 17095 17205 17218
+ 16615 1
= 17220 6026
spec 22 112 11408
spec 17221 5 17222
subst 17213 17214 17184 17219 17223
= 17182 42
refl 17170
law 17226
subst 17225 113 5991 16693 17227
subst 17183 17211 17184 17224 17228
subst 17183 17184 159 17210 17229
subst 17183 159 18 2296 17230
mp 17171 17181 17231
mp 114 17169 17232
intro 17233
mp 132 2296 17234
intro 17235
gen 17236
mp 162 2296 17237
intro 17238
dne 17239
intro 17240
gen 17241
gen 17242
gen 17243
mp 167 17168 17244
intro 17245
+ 1287 1
= 17247 146
imp 17248 89
all 17249
imp 17250 89
+ 5816 1
= 17252 1287
imp 17253 89
all 17254
imp 17255 89
+ 5084 1097
+ 1287 17257
= 17258 146
spec 17254 17257 2296
+ 5068 64
+ 5816 17261
= 17262 1030
= 1 11254
refl 547
law 17265
subst 17264 547 127 2296 17266
subst 6950 127 547 17267 6952
* 11254 5
+ 5068 17269
+ 5816 17270
* 11254 1
= 17271 17272
= 1 6044
refl 113
law 17275
subst 17274 113 17 2296 17276
subst 6716 17 113 17277 6724
= 17271 1
+ 5084 869
+ 3078 17280
+ 64 17281
* 547 113
* 11254 6044
= 1 17284
= 17284 1
+ 5 267
* 17287 5991
+ 17 584
* 17289 16615
= 17290 1
+ 64 5084
+ 3078 869
+ 17292 17293
+ 3154 5068
+ 909 7767
+ 17295 17296
= 17297 1
+ 5084 17293
+ 64 17299
+ 5068 17296
+ 3154 17301
= 17302 12104
+ 5068 11336
+ 909 13426
= 17304 17305
spec 14441 3078 14442
spec 17306 869 17307
refl 17300
law 17309
subst 17303 17299 17281 17308 17310
+ 17295 1
= 17312 16715
spec 12214 5084 12215
spec 17313 17293 17314
subst 17298 17300 17282 17311 17315
* 5 5991
* 267 5991
+ 17317 17318
* 17 16615
* 584 16615
+ 17320 17321
= 17322 1
+ 17292 17318
+ 17295 17321
= 17325 17312
= 17321 1
+ 1191 1287
+ 6307 5816
= 17329 1
+ 3078 1287
+ 909 5816
= 17332 11336
spec 11934 112 11935
refl 17331
law 17335
subst 17333 1287 869 17334 17336
+ 1 5816
= 17329 17338
refl 17328
law 17340
subst 17339 1191 3078 11936 17341
subst 17330 17331 17293 17337 17342
* 584 8
+ 6307 1551
= 17344 17345
* 591 8
* 591 5
+ 17348 1813
= 17347 17349
all 17350
spec 74 267 2296
spec 17351 1 17352
spec 17346 112 17353
subst 17327 17328 17293 17343 17354
refl 17324
law 17356
subst 17326 17318 17293 17355 17357
+ 1 17321
= 17322 17359
= 17320 1
+ 59 5084
+ 69 5068
= 17363 14286
refl 17362
law 17365
subst 17364 59 64 13486 17366
spec 11476 1 11477
spec 72 112 17368
subst 17361 17362 17292 17367 17369
refl 17319
law 17371
subst 17360 17317 17292 17370 17372
subst 17323 17324 17294 17358 17373
* 17289 1
+ 70 1551
= 17375 17376
* 135 1
+ 326 59
= 17378 17379
all 17380
spec 80 5 2296
spec 17381 267 17382
spec 17377 5991 17383
subst 17291 17319 17294 17374 17384
subst 17291 17294 17282 17316 17385
* 17287 113
* 17289 6044
= 17388 17375
refl 17387
law 17390
subst 17389 113 5991 16693 17391
* 1 6044
= 17284 17393
spec 11568 5 11569
refl 17283
law 17396
subst 17394 547 17287 17395 17397
subst 17286 17387 17288 17392 17398
subst 17286 17288 17282 17386 17399
subst 17285 17283 17282 17400 17397
+ 3078 5084
+ 64 17402
+ 869 17403
+ 909 5068
+ 3154 17405
+ 7767 17406
= 17407 1
+ 869 17402
+ 64 17409
+ 7767 17405
+ 3154 17411
= 17412 12104
= 17411 1
+ 869 5084
+ 3078 17415
+ 7767 5068
+ 909 17417
= 17418 11336
+ 7767 1
+ 1 7767
= 17420 17421
spec 15 869 2296
spec 17422 5084 17423
refl 17416
law 17425
subst 17419 17415 17280 17424 17426
+ 7767 11336
+ 909 17420
= 17428 17429
+ 7794 8
+ 7794 1
+ 5 17432
= 17431 17433
all 17434
spec 34 869 2296
spec 17435 3078 17436
spec 17430 5084 17437
subst 17414 17416 17281 17427 17438
refl 17410
law 17440
subst 17413 17409 17281 17439 17441
+ 7767 12104
+ 3154 17420
= 17443 17444
spec 17435 64 17436
spec 17445 17402 17446
subst 17408 17410 17282 17442 17447
* 547 1
+ 5084 17449
+ 869 17450
+ 7767 17270
= 17452 17420
= 17270 1
+ 64 3078
+ 5084 17455
+ 3154 909
+ 5068 17457
= 17458 1
+ 5084 3078
+ 64 17460
+ 5068 909
+ 3154 17462
= 17463 12104
spec 14287 3078 14288
refl 17461
law 17466
subst 17464 17460 17402 17465 17467
spec 16716 3078 16717
subst 17459 17461 17403 17468 17469
= 17270 13426
= 17269 1
* 17287 1
* 17289 5
= 17474 1
+ 59 1191
+ 69 6307
= 17477 1
+ 64 1191
+ 3154 6307
= 17480 12104
refl 17479
law 17482
subst 17481 1191 3078 11936 17483
= 17477 11940
refl 17476
law 17486
subst 17485 59 64 13486 17487
subst 17478 17479 17455 17484 17488
spec 17377 1 17383
subst 17475 17476 17455 17489 17490
= 17269 64
refl 17449
law 17493
subst 17492 547 17287 17395 17494
subst 17472 17473 17455 17491 17495
refl 17450
law 17497
subst 17471 17449 17455 17496 17498
subst 17454 17456 17403 17470 17499
refl 17451
law 17501
subst 17453 17450 17403 17500 17502
+ 1 17270
= 17271 17504
+ 1287 17450
refl 17506
law 17507
subst 17505 1287 869 17334 17508
subst 17279 17451 17404 17503 17509
subst 17279 17404 17282 17448 17510
subst 17279 17282 17283 17401 17511
subst 17273 113 17 17278 17512
subst 17263 547 127 17268 17513
mp 17259 17260 17514
intro 17515
mp 17256 2296 17516
intro 17517
gen 17518
mp 116 2296 17519
intro 17520
dne 17521
mp 17251 2296 17522
intro 17523
gen 17524
mp 131 2296 17525
intro 17526
dne 17527
intro 17528
intro 17529
gen 17530
gen 17531
gen 17532
gen 17533
mp 158 17246 17534
intro 17535
+ 5954 1
= 17537 133
imp 17538 89
all 17539
imp 17540 89
+ 1290 1
= 17542 5954
imp 17543 89
all 17544
imp 17545 89
+ 5954 8
= 17547 133
spec 17544 8 2296
+ 1290 18
= 17550 5991
+ 11254 1
= 17550 17552
= 17550 1
+ 5 6017
+ 1 17555
+ 547 113
+ 11254 6044
= 1 17558
= 17558 1
+ 17287 5991
+ 17289 16615
= 17562 1
+ 1 6017
+ 5 17564
spec 32 6017 11723
+ 267 5991
+ 5 17567
+ 584 16615
+ 17 17569
= 17570 25
= 17569 1
+ 1 5954
+ 5 1290
= 17574 8
spec 11568 112 11569
refl 17573
law 17577
subst 17575 5954 6017 17576 17578
+ 591 8
+ 5 1762
= 17580 17581
all 17582
spec 34 267 2296
spec 17583 1 17584
spec 5982 112 17585
subst 17572 17573 17564 17579 17586
refl 17568
law 17588
subst 17571 17567 17564 17587 17589
+ 17289 1
+ 17 1500
= 17591 17592
spec 11366 267 11367
spec 17593 5991 17594
subst 17563 17568 17565 17590 17595
subst 17563 17565 17556 17566 17596
+ 17287 113
+ 17289 6044
= 17599 17591
refl 17598
law 17601
subst 17600 113 5991 16693 17602
+ 1 6044
= 17558 17604
refl 17557
law 17606
subst 17605 547 17287 17395 17607
subst 17560 17598 17561 17603 17608
subst 17560 17561 17556 17597 17609
subst 17559 17557 17556 17610 17607
+ 6017 13
+ 127 584
+ 17613 11417
= 17614 1
+ 1 17287
+ 112 17616
+ 5 17289
+ 127 17618
= 17619 1
+ 112 17287
+ 1 17621
+ 127 17289
+ 5 17623
= 17624 8
+ 127 25
= 17626 17198
spec 11865 5 11866
spec 17627 267 17628
refl 17622
law 17630
subst 17625 17621 17555 17629 17631
spec 6027 17287 11873
subst 17620 17622 17556 17632 17633
+ 267 13
+ 112 17635
+ 584 11417
+ 127 17637
= 17638 128
= 17637 1
+ 1 547
+ 5 11254
= 17642 8
refl 17641
law 17644
subst 17643 547 17287 17395 17645
spec 5982 5 17585
subst 17640 17641 17616 17646 17647
refl 17636
law 17649
subst 17639 17635 17616 17648 17650
+ 17613 1
+ 127 1500
= 17652 17653
+ 547 1
= 17655 11862
all 17656
spec 23 112 2296
spec 17657 267 17658
spec 17654 13 17659
subst 17615 17636 17617 17651 17660
subst 17615 17617 17556 17634 17661
+ 6017 8
+ 17613 18
= 17664 17652
refl 17663
law 17666
subst 17665 8 13 11665 17667
+ 1 18
= 17550 17669
refl 17547
law 17671
subst 17670 5954 6017 17576 17672
subst 17554 17663 17612 17668 17673
subst 17554 17612 17556 17662 17674
subst 17554 17556 17557 17611 17675
subst 17553 113 17 17278 17676
subst 17551 547 127 17268 17677
mp 17548 17549 17678
intro 17679
mp 17546 2296 17680
intro 17681
gen 17682
mp 116 2296 17683
intro 17684
dne 17685
mp 17541 2296 17686
intro 17687
gen 17688
mp 131 2296 17689
intro 17690
dne 17691
intro 17692
intro 17693
gen 17694
gen 17695
gen 17696
gen 17697
mp 145 17536 17698
intro 17699
= 6025 17
spec 3781 8 2296
+ 267 18
= 17703 1
= 17703 13
= 1 8875
subst 17706 6044 112 2296 8997
refl 112
law 17708
subst 13229 112 6044 17707 17709
+ 1 16615
+ 8875 5
= 1 17712
= 17712 1
+ 9181 5
= 17715 1
+ 5 10234
spec 32 127 11723
+ 17 547
= 17719 25
spec 5971 1 5972
refl 6026
law 17722
subst 17720 128 10234 17721 17723
+ 9181 1
+ 17 1119
= 17725 17726
spec 11366 127 11367
spec 17727 1 17728
subst 17716 6026 17717 17724 17729
subst 17716 17717 17711 17718 17730
= 17712 13
spec 5971 5 5972
refl 6045
law 17734
subst 17732 6044 16615 17733 17735
subst 17714 17220 17711 17731 17736
subst 17713 6045 17711 17737 17735
+ 127 13
+ 267 11417
= 17740 1
+ 5 8875
= 17742 8
refl 17604
law 17744
subst 17743 6044 16615 17733 17745
spec 5983 1 5984
spec 11864 5 17747
subst 17741 17604 17711 17746 17748
= 17703 1119
refl 6025
law 17751
subst 17750 8 13 11665 17752
subst 17704 17739 17711 17749 17753
subst 17704 17711 6045 17738 17754
subst 17705 6044 112 17710 17755
subst 17704 113 17 17278 17756
mp 17701 17702 17757
intro 17758
mp 3783 2296 17759
intro 17760
gen 17761
mp 116 2296 17762
intro 17763
dne 17764
mp 1432 2296 17765
intro 17766
gen 17767
mp 116 2296 17768
intro 17769
dne 17770
intro 17771
intro 17772
gen 17773
gen 17774
gen 17775
mp 126 17700 17776
intro 17777
= 13998 1
spec 106 0 2296
= 5719 1
subst 17781 5 1 2296 14002
mp 17779 17780 17782
intro 17783
intro 17784
gen 17785
gen 17786
mp 111 17778 17787
intro 17788
= 14023 193
spec 100 51 2296
= 1 6
subst 17792 193 304 14042 17013
subst 14027 304 193 17793 14025
mp 17790 17791 17794
intro 17795
gen 17796
mp 103 17789 17797
intro 17798
spec 95 1 2296
spec 3 1 2296
mp 3 17800 17801
intro 17802
gen 17803
mp 98 17799 17804
intro 17805
= 14028 1
spec 90 0 2296
mp 17807 17808 14032
intro 17809
gen 17810
mp 93 17806 17811
intro 17812
* 69 193
* 17 221
= 17814 17815
imp 84 17816
all 17817
* 59 0
* 1 0
* 5 17820
= 17819 17821
ind 84
* 69 0
= 17824 1
* 5 0
* 17 0
= 17827 70
= 1 17826
mul0 1
law 17830
refl 17820
law 17832
subst 17829 17820 0 17831 17833
refl 17826
law 17835
subst 17828 0 17820 17834 17836
= 1 17827
mul0 5
law 17839
subst 17838 17826 0 17840 17836
subst 3050 17826 17821 17837 17841
mul0 59
law 17843
subst 17825 0 17821 17842 17844
mp 17822 17823 17845
* 421 6
= 17847 1
+ 82 69
* 421 5
+ 17850 421
= 17851 1
+ 83 69
+ 14690 421
= 17854 1
+ 59 5
* 17 17856
+ 69 17
* 112 17858
= 17859 326
= 1 16589
mulS 5 1
law 17862
refl 221
law 17864
subst 17861 221 17856 17863 17865
refl 17857
law 17867
subst 17860 17856 221 17866 17868
= 1 17859
+ 69 1
* 112 17871
+ 14690 326
= 17872 17873
spec 12280 59 12281
spec 17874 5 17875
subst 17870 17857 17853 17876 17868
subst 17855 17857 17815 17869 17877
= 17851 13781
refl 17849
law 17880
subst 17879 82 83 2296 17881
subst 17852 17853 17815 17878 17882
mulS 69 1
law 17884
subst 17848 17849 17815 17883 17885
intro 17886
gen 17887
mp 17818 17846 17888
gen 17889
gen 17890
mp 87 17813 17891
intro 17892
+ 112 17
* 17894 5
= 17895 1
* 1 18
* 5 17894
= 17898 1
+ 1178 64
+ 5084 3154
= 17901 1
+ 70 64
+ 148 3154
+ 148 1
= 17904 17905
spec 66 1 2296
spec 65 5 17907
refl 17903
law 17909
subst 17906 64 59 17908 17910
= 17901 16669
spec 65 17 17907
refl 17900
law 17914
subst 17912 1178 70 17913 17915
subst 17902 17903 77 17911 17916
* 5 113
+ 5084 59
= 17918 17919
spec 73 17 11512
spec 17920 5 17921
subst 17899 17900 77 17917 17922
* 17894 1
* 1 17894
= 17924 17925
spec 66 18 2296
spec 17926 1 17927
subst 17896 17897 77 17923 17928
gen 17929
gen 17930
gen 17931
mp 81 17893 17932
intro 17933
* 17 16794
+ 69 220
= 17935 17936
imp 72 17937
all 17938
* 5 14028
+ 59 17826
= 17940 17941
ind 72
* 17 13998
= 17944 1
= 69 1
+ 59 0
+ 69 0
= 17948 17871
refl 17947
law 17950
subst 17949 0 17826 17841 17951
= 1 17948
add0 59
law 17954
subst 17953 17947 59 17955 17951
subst 17946 17947 17941 17952 17956
= 17944 70
refl 17940
law 17959
subst 17958 14028 1 14032 17960
subst 17945 59 17941 17957 17961
mp 17942 17943 17962
* 112 16810
= 17964 1
* 17 9
* 112 16808
= 17967 1
+ 68 17
* 112 18
+ 17970 112
= 17971 1
+ 71 17
+ 421 148
+ 17974 112
= 17975 1
+ 70 17
+ 69 17977
+ 148 112
+ 421 17979
+ 421 1
= 17980 17981
mulS 17 1
law 17983
subst 16510 220 17977 17984 16512
refl 17978
law 17986
subst 17982 17977 220 17985 17987
+ 17974 1
+ 421 17905
= 17989 17990
+ 2345 5
+ 17992 1
+ 2345 8
= 17993 17994
all 17995
spec 23 69 2296
spec 17996 70 17997
spec 17991 17 17998
subst 17976 17978 17936 17988 17999
= 17971 5991
refl 17969
law 18002
subst 18001 68 71 2296 18003
subst 17972 17973 17936 18000 18004
mulS 17 8
law 18006
subst 17968 17969 17936 18005 18007
= 17964 326
refl 17935
law 18010
subst 18009 16794 9 16813 18011
subst 17965 17966 17936 18008 18012
intro 18013
gen 18014
mp 17939 17963 18015
gen 18016
gen 18017
mp 75 17934 18018
intro 18019
= 221 15549
imp 65 18021
all 18022
= 17820 48
ind 65
= 17826 1
* 0 5
= 1 18027
spec 49 1 2296
refl 48
law 18030
subst 18028 48 0 18029 18031
subst 18026 0 48 18032 17831
mp 18024 18025 18033
= 16589 1
= 17858 1
+ 64 5
* 6 17
= 1 18038
spec 62 1 2296
spec 61 5 18040
refl 15549
law 18042
subst 18039 15549 18037 18041 18043
= 17858 42
refl 17856
law 18046
subst 18045 59 64 2296 18047
subst 18036 18037 15549 18044 18048
subst 18035 17856 15549 18049 17863
intro 18050
gen 18051
mp 18023 18034 18052
gen 18053
mp 67 18020 18054
intro 18055
* 6 193
+ 221 193
= 18057 18058
imp 61 18059
all 18060
+ 17820 0
= 15672 18062
ind 61
= 15676 1
+ 17826 0
= 1 18066
add0 17820
law 18068
refl 18062
law 18070
subst 18067 18062 17820 18069 18071
subst 3050 17820 18062 18072 17834
subst 18065 0 18062 18073 15680
mp 18063 18064 18074
* 168 6
= 18076 1
+ 14251 168
= 18078 1
+ 60 6
+ 69 5
+ 18081 168
= 18082 1
+ 60 5
s 18084
+ 18081 17
s 18086
= 18087 1
+ 17856 1
s 18089
+ 17858 5
s 18091
= 18092 1
+ 17856 193
+ 17858 6
= 18095 17038
refl 18094
law 18097
subst 18096 17856 221 17866 18098
= 1 18095
addS 17856 1
law 18101
subst 18100 18094 18090 18102 18098
subst 18093 18094 18058 18099 18103
= 18087 193
+ 18081 1
+ 17871 5
= 18106 18107
+ 517 1
+ 17981 5
= 18109 18110
all 18111
spec 29 59 2296
spec 18112 1 18113
spec 18108 5 18114
refl 18085
law 18116
subst 18105 18084 18089 18115 18117
subst 18088 18090 18058 18104 18118
addS 60 5
law 18120
subst 18083 18085 18058 18119 18121
= 18078 17042
subst 18123 58 60 2296 15800
subst 18079 18080 18058 18122 18124
mulS 6 1
law 18126
subst 18077 15798 18058 18125 18127
intro 18128
gen 18129
mp 18061 18075 18130
gen 18131
mp 63 18056 18132
intro 18133
* 51 193
= 18135 193
imp 56 18136
all 18137
* 51 0
= 18139 0
ind 56
mul0 51
law 18142
mp 18140 18141 18143
* 51 6
= 18145 1
+ 55 51
+ 233 51
= 18148 1
+ 55 0
s 18150
+ 233 0
s 18152
= 18153 1
s 55
= 234 193
refl 18155
law 18157
subst 18156 55 1 2296 18158
= 18153 193
add0 55
law 18161
refl 18151
law 18163
subst 18160 18150 55 18162 18164
subst 18154 18155 193 18159 18165
addS 55 0
law 18167
subst 18149 18151 193 18166 18168
mulS 51 1
law 18170
subst 18146 18147 193 18169 18171
intro 18172
gen 18173
mp 18138 18144 18174
mp 57 18134 18175
intro 18176
= 11459 1
+ 17820 1
+ 17826 5
= 18180 1
= 18180 13
refl 18179
law 18183
subst 18182 17820 0 17831 18184
subst 18181 2 1 17801 18185
mulS 1 0
law 18187
subst 18178 18179 1 18186 18188
gen 18189
mp 54 18177 18190
intro 18191
* 0 193
= 18193 0
imp 49 18194
all 18195
* 0 0
= 18197 0
ind 49
mul0 0
law 18200
mp 18198 18199 18201
* 0 6
= 18203 1
+ 48 0
+ 18027 0
= 18206 1
add0 48
law 18208
subst 18207 48 0 2296 18209
mulS 0 1
law 18211
subst 18204 18205 0 18210 18212
intro 18213
gen 18214
mp 18196 18202 18215
mp 50 18192 18216
intro 18217
= 113 25
imp 18219 6713
= 128 8
imp 18221 16522
all 18222
spec 40 17 2296
spec 18223 5 18224
spec 18220 1 18225
= 135 1
= 17095 1
spec 14 5 14024
subst 18228 13 8 18229 2296
subst 18227 42 8 18230 17131
mp 36 18226 18231
intro 18232
gen 18233
gen 18234
gen 18235
mp 47 18218 18236
intro 18237
+ 17 193
= 18239 16794
imp 18240 37
imp 38 18241
all 18242
= 13998 14028
imp 18244 104
ind 38
subst 17781 14028 1 14032 2296
subst 1616 13998 1 18247 17054
intro 18248
mp 18245 18246 18249
= 17090 9
inj 25 8
law 18252
+ 112 6
= 18254 1
subst 18255 16794 9 16813 2296
= 1 18254
addS 17 1
law 18258
refl 18239
law 18260
subst 18257 18239 17090 18259 18261
subst 17093 18239 9 18256 18262
mp 18251 18253 18263
mp 36 2296 18264
intro 18265
intro 18266
gen 18267
mp 18243 18250 18268
gen 18269
gen 18270
mp 41 18238 18271
intro 18272
+ 112 18
= 18274 1
+ 17894 5
= 18276 1
+ 11417 1
+ 17 112
+ 18279 1
= 18280 12131
spec 11366 17 11367
spec 18281 1 18282
= 18276 13
spec 5992 5 5993
refl 19
law 18286
subst 18284 18 11417 18285 18287
subst 18277 18278 31 18283 18288
= 1 18276
+ 17894 1
= 18291 12130
spec 6047 5 6048
spec 18292 1 18293
subst 18290 19 20 18294 18287
subst 18275 19 31 18289 18295
gen 18296
gen 18297
gen 18298
mp 35 18273 18299
intro 18300
+ 17 13
+ 135 17
= 1 18303
spec 6047 1 6048
spec 11365 5 18305
refl 26
law 18307
subst 18304 26 18302 18306 18308
= 18274 113
refl 20
law 18311
subst 18310 8 13 11665 18312
subst 18275 18302 26 18309 18313
subst 18277 20 26 18314 18294
gen 18315
gen 18316
gen 18317
mp 30 18301 18318
intro 18319
+ 18 193
+ 17 16794
= 18321 18322
imp 21 18323
all 18324
+ 8 0
+ 5 14028
= 18326 18327
ind 21
+ 18 0
= 18330 1
= 18 25
= 1 13998
refl 14028
law 18334
subst 18333 14028 1 14032 18335
refl 8
law 18337
subst 18332 1 14028 18336 18338
add0 8
law 18340
subst 18331 8 18327 18339 18341
mp 18328 18329 18342
+ 17894 6
= 18344 1
s 19
s 18276
= 18347 1
s 20
s 18274
= 18350 1
+ 17 9
+ 112 16808
= 18353 113
refl 18352
law 18355
subst 18354 9 16794 16816 18356
= 1 18353
addS 17 8
law 18359
subst 18358 18352 18349 18360 18356
subst 18351 18352 18322 18357 18361
= 18347 193
refl 18346
law 18364
subst 18363 19 20 2296 18365
subst 18348 18349 18322 18362 18366
addS 18 1
law 18368
subst 18345 18346 18322 18367 18369
intro 18370
gen 18371
mp 18325 18343 18372
gen 18373
gen 18374
mp 24 18320 18375
intro 18376
= 16794 13970
imp 14 18378
all 18379
= 14028 2
ind 14
+ 0 5
= 1 18383
refl 2
law 18385
subst 18384 2 1 17801 18386
subst 17779 1 2 18387 14032
mp 18381 18382 18388
s 13
= 1 13973
spec 11 1 2296
spec 10 5 18392
subst 18391 13970 18390 18393 14044
= 16808 193
refl 9
law 18396
subst 18395 8 13 2296 18397
subst 16809 18390 13970 18394 18398
subst 17050 9 13970 18399 16813
intro 18400
gen 18401
mp 18380 18389 18402
gen 18403
mp 16 18377 18404
intro 18405
+ 6 193
s 16794
= 18407 18408
imp 10 18409
all 18410
+ 193 0
= 18412 14029
ind 10
+ 6 0
= 18415 1
subst 16994 1 14028 18336 17013
add0 193
law 18418
subst 18416 193 14029 18417 18419
mp 18413 18414 18420
+ 168 6
= 18422 1
s 7
s 13976
= 18425 1
s 9
s 16808
= 18428 193
refl 18427
law 18430
subst 18429 9 16794 16816 18431
= 18425 193
refl 18424
law 18434
subst 18433 7 9 2296 18435
subst 18426 18427 18408 18432 18436
addS 6 1
law 18438
subst 18423 18424 18408 18437 18439
intro 18440
gen 18441
mp 18411 18421 18442
gen 18443
mp 12 18406 18444
intro 18445
+ 0 193
= 18447 193
imp 3 18448
all 18449
+ 0 0
= 18451 0
ind 3
add0 0
law 18454
mp 18452 18453 18455
+ 0 6
= 18457 1
s 2
s 18383
= 18460 193
refl 18459
law 18462
subst 18461 2 1 2296 18463
addS 0 1
law 18465
subst 18458 18459 193 18464 18466
intro 18467
gen 18468
mp 18450 18456 18469
mp 4 18446 18470"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n2) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n4) = n1))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((n6 * n2) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n2)) → False))))))) → ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((n2 * n4) = n1))))))))) :=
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
