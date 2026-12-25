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
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
imp 8 5
v n4
+ 10 1
z
s 12
= 11 13
imp 14 5
all 15
imp 16 5
= 3 12
imp 17 18
= 0 12
imp 20 18
s 13
+ 22 1
* 13 3
s 24
= 23 25
imp 26 5
all 27
imp 28 5
* 1 25
+ 30 13
= 0 31
imp 32 5
all 33
imp 34 5
imp 35 5
imp 29 36
imp 37 5
s 0
+ 39 1
v n7
= 40 41
imp 42 5
all 43
imp 44 5
s 3
+ 46 1
v n3
* 39 48
s 49
= 47 50
imp 51 5
all 52
imp 53 5
* 1 50
+ 55 3
= 10 56
imp 57 5
all 58
imp 59 5
imp 60 5
imp 54 61
imp 62 5
v n9
* 3 64
s 65
+ 66 1
s 39
* 68 48
s 69
= 67 70
imp 71 5
all 72
imp 73 5
* 1 70
+ 75 65
= 10 76
imp 77 5
all 78
imp 79 5
imp 80 5
imp 74 81
imp 82 5
imp 63 83
imp 45 84
all 85
all 86
s 48
+ 88 1
v n5
s 90
* 91 3
s 92
= 89 93
imp 94 5
all 95
imp 96 5
* 1 93
+ 98 48
= 0 99
imp 100 5
all 101
imp 102 5
imp 103 5
imp 97 104
imp 105 5
imp 106 5
imp 87 107
imp 108 5
imp 109 5
imp 38 110
imp 111 5
imp 112 5
all 113
imp 114 5
imp 115 5
all 116
imp 117 5
* 1 3
= 119 48
imp 120 5
imp 118 121
imp 122 5
imp 123 5
all 124
imp 125 5
= 23 10
imp 127 5
all 128
imp 129 5
imp 20 5
* 10 1
= 132 3
imp 133 5
all 134
imp 135 5
imp 136 5
imp 131 137
imp 130 138
imp 139 5
imp 126 140
imp 141 5
imp 142 5
imp 21 143
imp 144 5
imp 145 5
imp 19 146
imp 147 5
imp 148 5
all 149
imp 150 5
= 1 12
imp 151 152
all 153
imp 17 152
imp 20 152
v n6
= 40 157
imp 158 5
all 159
imp 160 5
imp 161 84
all 162
all 163
s 10
* 165 3
s 166
= 89 167
imp 168 5
all 169
imp 170 5
* 1 167
+ 172 48
= 0 173
imp 174 5
all 175
imp 176 5
imp 177 5
imp 171 178
imp 179 5
imp 180 5
imp 164 181
imp 182 5
imp 183 5
imp 38 184
imp 185 5
imp 186 5
all 187
imp 188 5
imp 189 5
all 190
imp 191 5
* 1 0
= 193 48
imp 194 5
imp 192 195
imp 196 5
imp 197 5
all 198
imp 199 5
= 132 0
imp 201 5
all 202
imp 203 5
imp 204 5
imp 131 205
imp 130 206
imp 207 5
imp 200 208
imp 209 5
imp 210 5
imp 156 211
imp 212 5
imp 213 5
imp 155 214
imp 215 5
imp 216 5
all 217
imp 218 5
= 1 3
imp 219 220
all 221
imp 222 5
imp 154 223
imp 224 5
imp 9 225
all 226
all 227"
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
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
imp 912 89
imp 1429 89
all 1605
imp 1606 89
imp 1607 191
all 1608
imp 1604 1609
all 1610
all 1611
imp 860 317
all 1613
all 1614
imp 317 1615
all 1616
imp 1209 317
imp 1388 1618
all 1619
all 1620
all 1621
all 1622
all 1623
= 17 1
imp 1594 1625
imp 1555 1626
all 1627
all 1628
all 1629
all 1630
all 1631
all 1632
imp 1399 191
imp 1218 191
= 1364 112
imp 1636 89
imp 1114 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 1413 17
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1219 1647
imp 1412 1648
imp 1649 89
imp 1642 1650
imp 1651 89
imp 1652 89
imp 1635 1653
imp 1654 89
imp 1655 89
imp 1634 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
= 1 5
imp 1661 1662
all 1663
imp 1604 1664
all 1665
all 1666
hyp
imp 1333 1400
imp 1264 1403
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1219 1273
imp 1233 1675
imp 1676 89
imp 1674 1677
imp 1678 89
imp 1679 89
imp 1402 1680
imp 1681 89
imp 1682 89
imp 1669 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 191
all 1689
imp 1467 1690
spec 1611 5 1668
spec 1691 1 1692
mp 1604 1693 1668
mp 1609 1668 1694
imp 1333 191
imp 755 1250
all 1697
all 1698
imp 1699 849
imp 1700 89
imp 1701 89
imp 247 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 1637
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1219 1377
imp 1233 1716
imp 1717 89
imp 1715 1718
imp 1719 89
imp 1720 89
imp 1635 1721
imp 1722 89
imp 1723 89
imp 1696 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 1662
all 1730
imp 1467 1731
spec 1666 5 1668
spec 1732 1 1733
mp 1604 1734 1668
mp 1664 1695 1735
intro 1736
intro 1737
gen 1738
gen 1739
intro 1740
= 5 17
imp 1399 1453
imp 1218 1453
imp 251 1100
all 1745
all 1746
imp 1747 953
imp 1748 89
imp 1749 89
imp 247 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 1043 112
imp 1759 89
imp 1758 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
= 1413 112
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1219 1770
imp 1412 1771
imp 1772 89
imp 1765 1773
imp 1774 89
imp 1775 89
imp 1744 1776
imp 1777 89
imp 1778 89
imp 1743 1779
imp 1780 89
imp 1335 1400
= 1043 127
imp 1783 89
imp 1264 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
= 1268 112
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1372 1794
imp 1233 1795
imp 1796 89
imp 1789 1797
imp 1798 89
imp 1799 89
imp 1782 1800
imp 1801 89
imp 1802 89
imp 1669 1803
imp 1804 89
imp 1333 1453
imp 1335 1453
imp 251 1250
all 1808
all 1809
imp 1810 953
imp 1811 89
imp 1812 89
imp 247 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
= 64 127
imp 1822 89
imp 1821 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1372 1273
imp 1233 1829
imp 1830 89
imp 1828 1831
imp 1832 89
imp 1833 89
imp 1807 1834
imp 1835 89
imp 1836 89
imp 1806 1837
imp 1838 89
imp 1839 1625
imp 1805 1840
imp 1492 1218
imp 1494 1218
imp 1165 1512
all 1844
all 1845
imp 1846 1352
imp 1847 89
imp 1848 89
imp 247 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
* 1 127
= 1858 267
imp 1859 89
imp 1857 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
= 1539 127
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1538 1870
imp 1537 1871
imp 1872 89
imp 1865 1873
imp 1874 89
imp 1875 89
imp 1843 1876
imp 1877 89
imp 1878 89
imp 1842 1879
imp 1880 89
= 112 1
imp 1594 1882
imp 1881 1883
all 1884
+ 591 1
= 1886 51
imp 1887 89
all 1888
imp 1889 89
imp 1890 1335
= 267 0
imp 1892 1335
v n12
* 5 1894
s 1895
+ 1896 1
= 1897 273
imp 1898 89
all 1899
imp 1900 89
+ 278 1895
= 127 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
imp 266 1909
imp 1277 1910
all 1911
all 1912
imp 1913 1297
imp 1914 89
imp 1915 89
imp 247 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
= 1043 584
imp 1925 89
imp 1924 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
= 232 591
imp 1932 89
all 1933
imp 1934 89
imp 1892 89
* 591 1
= 1937 112
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1936 1942
imp 1935 1943
imp 1944 89
imp 1931 1945
imp 1946 89
imp 1947 89
imp 1893 1948
imp 1949 89
imp 1950 89
imp 1891 1951
imp 1952 89
imp 1890 1400
imp 1892 1400
imp 996 1910
all 1956
all 1957
imp 1958 1031
imp 1959 89
imp 1960 89
imp 247 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
= 64 584
imp 1970 89
imp 1969 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
= 1937 5
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1936 1981
imp 1935 1982
imp 1983 89
imp 1976 1984
imp 1985 89
imp 1986 89
imp 1955 1987
imp 1988 89
imp 1989 89
imp 1954 1990
imp 1991 89
imp 1992 1625
imp 1953 1993
all 1994
all 1995
+ 762 1
= 1997 51
imp 1998 89
all 1999
imp 2000 89
imp 2001 1335
= 584 0
imp 2003 1335
v n13
* 5 2005
s 2006
+ 2007 1
= 2008 273
imp 2009 89
all 2010
imp 2011 89
+ 278 2006
= 127 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 266 2020
imp 1277 2021
all 2022
all 2023
imp 2024 1297
imp 2025 89
imp 2026 89
imp 247 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
= 1043 591
imp 2036 89
imp 2035 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 232 762
imp 2043 89
all 2044
imp 2045 89
imp 2003 89
* 762 1
= 2048 112
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2046 2054
imp 2055 89
imp 2042 2056
imp 2057 89
imp 2058 89
imp 2004 2059
imp 2060 89
imp 2061 89
imp 2002 2062
imp 2063 89
imp 2001 1400
imp 2003 1400
imp 996 2021
all 2067
all 2068
imp 2069 1031
imp 2070 89
imp 2071 89
imp 247 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 64 591
imp 2081 89
imp 2080 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
= 2048 5
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2047 2092
imp 2046 2093
imp 2094 89
imp 2087 2095
imp 2096 89
imp 2097 89
imp 2066 2098
imp 2099 89
imp 2100 89
imp 2065 2101
imp 2102 89
imp 2103 1625
imp 2064 2104
all 2105
all 2106
all 2107
+ 795 1
= 2109 51
imp 2110 89
all 2111
imp 2112 89
imp 2113 1335
v n14
* 5 2115
s 2116
+ 2117 1
= 2118 273
imp 2119 89
all 2120
imp 2121 89
+ 278 2116
= 127 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 266 2130
imp 1277 2131
all 2132
all 2133
imp 2134 1297
imp 2135 89
imp 2136 89
imp 247 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 1528
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
= 232 795
imp 2151 89
all 2152
imp 2153 89
* 795 1
= 2155 112
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 1538 2160
imp 2154 2161
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 1495 2166
imp 2167 89
imp 2168 89
imp 2114 2169
imp 2170 89
imp 2113 1400
imp 996 2131
all 2173
all 2174
imp 2175 1031
imp 2176 89
imp 2177 89
imp 247 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 1573
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
= 2155 5
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 1538 2196
imp 2154 2197
imp 2198 89
imp 2191 2199
imp 2200 89
imp 2201 89
imp 1557 2202
imp 2203 89
imp 2204 89
imp 2172 2205
imp 2206 89
imp 2207 1625
imp 2171 2208
all 2209
all 2210
all 2211
all 2212
spec 1632 112 1668
spec 2213 17 2214
spec 2108 1 2215
spec 1996 5 2216
spec 1885 0 2217
spec 1841 17 2218
mp 1658 2219 1668
refl 0
law 2221
intro 2222
mp 1743 1668 2223
mp 1744 1668 2223
imp 251 1012
all 2226
all 2227
imp 2228 291
imp 2229 89
imp 2230 89
imp 247 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
* 51 17
= 2240 17
imp 2241 89
imp 2239 2242
imp 2243 89
spec 1763 51 1668
spec 302 112 1668
mp 2239 1668 2246
spec 56 17 1668
mp 2241 2247 2248
intro 2249
mp 2244 2245 2250
intro 2251
mp 1765 1668 2252
intro 1668
intro 2254
mp 1772 2253 2255
intro 2256
mp 1775 2225 2257
intro 2258
mp 1778 2224 2259
intro 2260
mp 1781 2220 2261
mp 1742 1668 2262
intro 2263
gen 2264
mp 1660 1668 2265
intro 2266
dne 2267
intro 2268
gen 2269
intro 2270
gen 2271
gen 2272
mp 1667 1741 2273
intro 2274
imp 1526 89
all 2276
imp 755 1910
all 2278
all 2279
imp 2280 849
imp 2281 89
imp 2282 89
imp 247 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
spec 907 267 1668
spec 2294 112 2295
spec 198 1 1668
= 0 1
imp 2298 89
imp 317 2299
spec 189 0 1668
spec 2300 1 2301
imp 1890 1494
imp 1892 1494
= 169 1234
imp 2305 89
all 2306
imp 2307 89
imp 2308 1910
all 2309
all 2310
s 762
* 2312 5
s 2313
= 737 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 112
= 17 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
imp 2327 89
imp 2311 2328
imp 2329 89
imp 2330 89
imp 247 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
= 1858 584
imp 2340 89
imp 2339 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
= 1937 127
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 1936 2351
imp 1935 2352
imp 2353 89
imp 2346 2354
imp 2355 89
imp 2356 89
imp 2304 2357
imp 2358 89
imp 2359 89
imp 2303 2360
imp 2361 89
imp 2001 1892
imp 2003 1892
= 169 1496
imp 2365 89
all 2366
imp 2367 89
imp 2368 2021
all 2369
all 2370
s 795
* 2372 5
s 2373
= 737 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 112
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2387 89
imp 2371 2388
imp 2389 89
imp 2390 89
imp 247 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
* 1 267
= 2400 591
imp 2401 89
imp 2399 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
= 2048 267
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2047 2412
imp 2046 2413
imp 2414 89
imp 2407 2415
imp 2416 89
imp 2417 89
imp 2364 2418
imp 2419 89
imp 2420 89
imp 2363 2421
imp 2422 89
imp 2339 317
imp 2423 2424
imp 2113 2003
= 591 0
imp 2427 2003
= 169 1894
imp 2429 89
all 2430
imp 2431 89
imp 2432 2131
all 2433
all 2434
s 1234
* 2436 5
s 2437
= 737 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 112
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2435 2452
imp 2453 89
imp 2454 89
imp 247 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
= 1364 762
imp 2464 89
imp 2463 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2427 89
= 2155 17
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2471 2476
imp 2154 2477
imp 2478 89
imp 2470 2479
imp 2480 89
imp 2481 89
imp 2428 2482
imp 2483 89
imp 2484 89
imp 2426 2485
imp 2486 89
imp 2399 317
imp 2487 2488
all 2489
+ 1234 1
= 2491 51
imp 2492 89
all 2493
imp 2494 89
imp 2495 1218
= 762 0
imp 2497 1218
v n15
* 5 2499
s 2500
+ 2501 1
= 2502 273
imp 2503 89
all 2504
imp 2505 89
+ 278 2500
= 127 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
imp 266 2514
imp 1165 2515
all 2516
all 2517
imp 2518 1352
imp 2519 89
imp 2520 89
imp 247 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
= 1364 795
imp 2530 89
imp 2529 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
= 232 1234
imp 2537 89
all 2538
imp 2539 89
imp 2497 89
* 1234 1
= 2542 17
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2541 2547
imp 2540 2548
imp 2549 89
imp 2536 2550
imp 2551 89
imp 2552 89
imp 2498 2553
imp 2554 89
imp 2555 89
imp 2496 2556
imp 2557 89
imp 2186 317
imp 2558 2559
all 2560
all 2561
+ 1496 1
= 2563 51
imp 2564 89
all 2565
imp 2566 89
imp 2567 1218
v n16
* 5 2569
s 2570
+ 2571 1
= 2572 273
imp 2573 89
all 2574
imp 2575 89
+ 278 2570
= 127 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 266 2584
imp 1165 2585
all 2586
all 2587
imp 2588 1352
imp 2589 89
imp 2590 89
imp 247 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1366
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
= 232 1496
imp 2605 89
all 2606
imp 2607 89
* 1496 1
= 2609 17
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 1372 2614
imp 2608 2615
imp 2616 89
imp 2604 2617
imp 2618 89
imp 2619 89
imp 1336 2620
imp 2621 89
imp 2622 89
imp 2568 2623
imp 2624 89
imp 996 2515
all 2626
all 2627
imp 2628 1031
imp 2629 89
imp 2630 89
imp 247 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 317
imp 2625 2640
all 2641
all 2642
all 2643
spec 1623 584 1668
spec 2644 267 2645
spec 2562 127 2646
spec 2490 112 2647
spec 2425 1 2648
mp 2362 2649 1668
mp 1526 2650 1668
mp 317 2302 2651
refl 1
law 2653
subst 1662 1 0 1668 2654
mp 2298 2652 2655
intro 2656
mp 192 2297 2657
= 127 17
* 127 193
= 2660 220
* 267 193
* 112 193
= 2662 2663
= 267 112
imp 2664 2665
* 584 193
= 2667 221
= 584 5
imp 2668 2669
all 2670
spec 229 127 1668
spec 2671 17 2672
spec 2666 1 2673
= 1268 326
* 267 17
= 2676 1
* 5 127
* 17 267
= 2679 1
= 591 1
* 5 17
= 1 421
= 326 1043
spec 66 17 1668
spec 2684 5 2685
refl 69
law 2687
subst 2683 69 2682 2686 2688
* 17 112
= 1 2690
imp 1165 1910
all 2692
all 2693
imp 2694 1184
imp 2695 89
imp 2696 89
imp 247 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2113 1494
imp 2427 1494
imp 2308 2131
all 2708
all 2709
imp 2710 2328
imp 2711 89
imp 2712 89
imp 247 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 1858 762
imp 2722 89
imp 2721 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
= 2155 127
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2471 2733
imp 2154 2734
imp 2735 89
imp 2728 2736
imp 2737 89
imp 2738 89
imp 2707 2739
imp 2740 89
imp 2741 89
imp 2706 2742
imp 2743 89
imp 2035 2036
imp 2744 2745
imp 2495 1892
imp 2497 1892
imp 2368 2515
all 2749
all 2750
imp 2751 2388
imp 2752 89
imp 2753 89
imp 247 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 2531
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 2550
imp 2768 89
imp 2769 89
imp 2748 2770
imp 2771 89
imp 2772 89
imp 2747 2773
imp 2774 89
= 64 762
imp 2721 2776
imp 2775 2777
all 2778
= 795 0
imp 2780 1218
= 1364 1234
imp 2782 89
imp 2599 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2780 89
imp 2789 2614
imp 2608 2790
imp 2791 89
imp 2788 2792
imp 2793 89
imp 2794 89
imp 2781 2795
imp 2796 89
imp 2797 89
imp 2568 2798
imp 2799 89
= 64 795
imp 2639 2801
imp 2800 2802
all 2803
all 2804
+ 1894 1
= 2806 51
imp 2807 89
all 2808
imp 2809 89
imp 2810 1218
v n17
* 5 2812
s 2813
+ 2814 1
= 2815 273
imp 2816 89
all 2817
imp 2818 89
+ 278 2813
= 127 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
imp 266 2827
imp 1165 2828
all 2829
all 2830
imp 2831 1352
imp 2832 89
imp 2833 89
imp 247 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 1366
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
= 232 1894
imp 2848 89
all 2849
imp 2850 89
* 1894 1
= 2852 17
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 1372 2857
imp 2851 2858
imp 2859 89
imp 2847 2860
imp 2861 89
imp 2862 89
imp 1336 2863
imp 2864 89
imp 2865 89
imp 2811 2866
imp 2867 89
imp 996 2585
all 2869
all 2870
imp 2871 1031
imp 2872 89
imp 2873 89
imp 247 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 1265
imp 2868 2883
all 2884
all 2885
all 2886
spec 1394 591 1668
spec 2887 584 2888
spec 2805 112 2889
spec 2779 17 2890
spec 2746 5 2891
mp 2064 2892 1668
imp 583 2021
all 2894
all 2895
+ 635 1
* 371 5
s 2898
= 2897 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 267
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2896 2913
imp 2914 89
imp 2915 89
imp 247 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
* 1 584
= 2925 762
imp 2926 89
imp 2463 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
= 2155 584
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2471 2937
imp 2154 2938
imp 2939 89
imp 2932 2940
imp 2941 89
imp 2942 89
imp 2428 2943
imp 2944 89
imp 2945 89
imp 2426 2946
imp 2947 89
imp 2776 89
imp 2721 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2471 2196
imp 2154 2955
imp 2956 89
imp 2954 2957
imp 2958 89
imp 2959 89
imp 2707 2960
imp 2961 89
imp 2962 89
imp 2706 2963
imp 2964 89
= 584 127
imp 2965 2966
imp 2948 2967
imp 2495 2427
imp 2497 2427
= 169 2005
imp 2971 89
all 2972
imp 2973 89
imp 2974 2515
all 2975
all 2976
s 1496
* 2978 5
s 2979
= 737 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 112
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
imp 2993 89
imp 2977 2994
imp 2995 89
imp 2996 89
imp 247 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
* 1 591
= 3006 795
imp 3007 89
imp 3005 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 2542 591
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 2541 3018
imp 2540 3019
imp 3020 89
imp 3013 3021
imp 3022 89
imp 3023 89
imp 2970 3024
imp 3025 89
imp 3026 89
imp 2969 3027
imp 3028 89
imp 2495 1400
imp 2497 1400
imp 2801 89
imp 2639 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
= 2542 5
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 2541 3042
imp 2540 3043
imp 3044 89
imp 3037 3045
imp 3046 89
imp 3047 89
imp 3031 3048
imp 3049 89
imp 3050 89
imp 3030 3051
imp 3052 89
= 591 5
imp 3053 3054
imp 3029 3055
all 3056
imp 2567 2497
imp 2780 2497
= 169 2115
imp 3060 89
all 3061
imp 3062 89
imp 3063 2585
all 3064
all 3065
s 1894
* 3067 5
s 3068
= 737 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 112
= 17 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
imp 3082 89
imp 3066 3083
imp 3084 89
imp 3085 89
imp 247 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
= 1043 1234
imp 3095 89
imp 3094 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
= 2609 112
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 2789 3106
imp 2608 3107
imp 3108 89
imp 3101 3109
imp 3110 89
imp 3111 89
imp 3059 3112
imp 3113 89
imp 3114 89
imp 3058 3115
imp 3116 89
imp 2567 1400
imp 2780 1400
= 64 1234
imp 3120 89
imp 2882 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
= 2609 5
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 2789 3131
imp 2608 3132
imp 3133 89
imp 3126 3134
imp 3135 89
imp 3136 89
imp 3119 3137
imp 3138 89
imp 3139 89
imp 3118 3140
imp 3141 89
= 762 5
imp 3142 3143
imp 3117 3144
all 3145
all 3146
imp 2810 1335
= 1234 0
imp 3149 1335
imp 1277 2828
all 3151
all 3152
imp 3153 1297
imp 3154 89
imp 3155 89
imp 247 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
= 1043 1496
imp 3165 89
imp 3164 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3149 89
= 2852 112
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3172 3177
imp 2851 3178
imp 3179 89
imp 3171 3180
imp 3181 89
imp 3182 89
imp 3150 3183
imp 3184 89
imp 3185 89
imp 3148 3186
imp 3187 89
imp 2810 1400
imp 3149 1400
imp 996 2828
all 3191
all 3192
imp 3193 1031
imp 3194 89
imp 3195 89
imp 247 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
= 64 1496
imp 3205 89
imp 3204 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
= 2852 5
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3172 3216
imp 2851 3217
imp 3218 89
imp 3211 3219
imp 3220 89
imp 3221 89
imp 3190 3222
imp 3223 89
imp 3224 89
imp 3189 3225
imp 3226 89
imp 3227 1595
imp 3188 3228
all 3229
all 3230
all 3231
+ 2005 1
= 3233 51
imp 3234 89
all 3235
imp 3236 89
imp 3237 1335
v n18
* 5 3239
s 3240
+ 3241 1
= 3242 273
imp 3243 89
all 3244
imp 3245 89
+ 278 3240
= 127 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3246 3252
imp 3253 89
imp 266 3254
imp 1277 3255
all 3256
all 3257
imp 3258 1297
imp 3259 89
imp 3260 89
imp 247 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 1528
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 232 2005
imp 3275 89
all 3276
imp 3277 89
* 2005 1
= 3279 112
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 1538 3284
imp 3278 3285
imp 3286 89
imp 3274 3287
imp 3288 89
imp 3289 89
imp 1495 3290
imp 3291 89
imp 3292 89
imp 3238 3293
imp 3294 89
imp 3237 1400
imp 996 3255
all 3297
all 3298
imp 3299 1031
imp 3300 89
imp 3301 89
imp 247 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 1573
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
= 3279 5
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 1538 3320
imp 3278 3321
imp 3322 89
imp 3315 3323
imp 3324 89
imp 3325 89
imp 1557 3326
imp 3327 89
imp 3328 89
imp 3296 3329
imp 3330 89
imp 3331 1595
imp 3295 3332
all 3333
all 3334
all 3335
all 3336
spec 1602 591 1668
spec 3337 584 3338
spec 3232 267 3339
spec 3147 127 3340
spec 3057 112 3341
spec 2968 17 3342
mp 2423 3343 1668
mp 2064 3344 1668
subst 2924 267 112 3345 1668
mp 2705 2893 3346
refl 2682
law 3348
subst 2691 2682 584 3347 3349
subst 2681 2682 69 2689 3350
= 634 2314
imp 3352 89
all 3353
imp 3354 89
+ 2319 127
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 89
imp 2311 3364
imp 3365 89
imp 3366 89
imp 247 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 2399 2401
imp 2948 3376
imp 3005 2531
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 2550
imp 3383 89
imp 3384 89
imp 2970 3385
imp 3386 89
imp 3387 89
imp 2969 3388
imp 3389 89
imp 2463 2776
imp 3390 3391
all 3392
spec 2805 267 2889
spec 3393 127 3394
spec 3377 5 3395
mp 2423 3396 1668
mp 3375 3397 1668
subst 2680 584 69 3351 3398
= 1268 2400
spec 66 127 1668
spec 3400 5 3401
subst 2677 2678 69 3399 3402
subst 2675 5 193 1668 3403
mp 2661 2674 3404
mp 2659 1668 3405
intro 3406
gen 3407
mp 196 2658 3408
intro 3409
dne 3410
mp 1595 1668 3411
intro 3412
gen 3413
mp 2277 2296 3414
intro 3415
dne 3416
intro 3417
intro 3418
gen 3419
gen 3420
gen 3421
gen 3422
gen 3423
gen 3424
mp 1633 2275 3425
intro 3426
imp 1363 317
imp 755 1512
all 3429
all 3430
imp 3431 849
imp 3432 89
imp 3433 89
imp 247 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 317
all 3443
= 304 267
imp 3445 89
all 3446
imp 3447 89
spec 1616 127 1668
= 0 127
imp 3450 89
= 2 267
imp 3452 89
all 3453
imp 3454 89
imp 2299 317
imp 97 3456
spec 210 0 1668
spec 3457 127 3458
spec 97 127 1668
mp 3455 3459 3460
subst 191 0 127 1668 2222
mp 1494 1668 3462
intro 3463
mp 3451 3461 3464
mp 3448 3449 3465
spec 3444 17 3466
spec 3428 1 3467
mp 1209 3468 1668
mp 317 1668 3469
intro 3470
imp 1821 965
spec 967 127 1668
spec 3472 1 3473
imp 583 1250
all 3475
all 3476
= 634 2899
imp 3478 89
all 3479
imp 3480 89
+ 2904 127
= 17 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3481 3487
imp 3488 89
imp 3489 89
imp 3477 3490
imp 3491 89
imp 3492 89
imp 247 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 1526 1573
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 1586
imp 3507 89
imp 3508 89
imp 1495 3509
imp 3510 89
imp 3511 89
imp 1493 3512
imp 3513 89
imp 3514 1493
imp 1992 1954
all 3516
imp 2080 1403
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 1219 2092
imp 2046 3523
imp 3524 89
imp 3522 3525
imp 3526 89
imp 3527 89
imp 1402 3528
imp 3529 89
imp 3530 89
imp 2065 3531
imp 3532 89
imp 3533 2065
all 3534
all 3535
spec 1486 127 1668
spec 3536 112 3537
spec 3517 17 3538
spec 3515 5 3539
mp 1388 3540 1668
= 8 51
imp 3542 89
all 3543
imp 3544 89
= 1 267
refl 127
law 3547
subst 3546 127 0 1668 3548
spec 97 51 1668
subst 3545 0 127 3549 3550
mp 1333 3541 3551
subst 3501 17 0 3552 1668
mp 1758 3474 3553
subst 1662 1 51 3554 2654
spec 308 0 1668
subst 317 51 1 3555 3556
mp 317 1668 3557
intro 3558
mp 1538 3471 3559
intro 3560
dne 3561
intro 3562
intro 3563
gen 3564
gen 3565
gen 3566
gen 3567
gen 3568
mp 1624 3427 3569
intro 3570
imp 992 317
all 3572
imp 1614 3573
all 3574
imp 964 317
all 3576
ind 1614
imp 251 845
all 3579
all 3580
imp 3581 953
imp 3582 89
imp 3583 89
imp 247 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 965
spec 967 5 1668
spec 3593 1 3594
mp 964 3595 1668
subst 1662 1 51 3596 2654
spec 92 51 1668
subst 317 51 1 3597 3598
intro 3599
gen 3600
mp 3577 3578 3601
= 169 1281
imp 3603 89
all 3604
imp 3605 89
imp 3606 1012
all 3607
all 3608
s 635
* 3610 5
s 3611
= 737 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 112
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 89
imp 3609 3626
imp 3627 89
imp 3628 89
imp 247 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 1168 1352
imp 3638 89
imp 3639 89
imp 247 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
= 5 1858
imp 3649 89
imp 3648 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3637 3655
imp 865 1100
all 3657
all 3658
imp 3659 981
imp 3660 89
imp 3661 89
imp 247 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 5 2400
imp 3671 89
imp 1264 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3670 3677
all 3678
spec 1053 17 1668
spec 3679 5 3680
spec 3656 1 3681
mp 992 3682 1668
= 1 17
mp 1044 1668 1668
intro 3685
intro 3686
mp 1046 1668 3687
intro 3688
dne 3689
refl 5
law 3691
subst 3684 5 1043 3690 3692
spec 324 1 1668
spec 323 112 3694
imp 3648 317
spec 3696 1 1668
mp 1042 1668 1668
intro 3698
intro 3699
mp 1046 1668 3700
intro 3701
dne 3702
mp 1042 3697 3703
mp 317 3695 3704
mp 432 3705 1668
subst 317 1043 5 3693 3706
mp 313 1668 3707
intro 3708
gen 3709
mp 1049 3683 3710
intro 3711
dne 3712
intro 3713
gen 3714
intro 3715
gen 3716
mp 3575 3602 3717
intro 3718
gen 3719
mp 1617 3571 3720
intro 3721
imp 1839 1218
imp 1388 3723
imp 2339 1926
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 1945
imp 3730 89
imp 3731 89
imp 2304 3732
imp 3733 89
imp 3734 89
imp 2303 3735
imp 3736 89
= 127 5
imp 1992 3738
imp 3737 3739
all 3740
all 3741
imp 2103 1595
imp 2064 3743
all 3744
all 3745
all 3746
imp 2207 1595
imp 2171 3748
all 3749
all 3750
all 3751
all 3752
spec 1602 112 1668
spec 3753 17 3754
spec 3747 5 3755
spec 3742 1 3756
spec 1598 0 3757
spec 3724 17 3758
mp 1429 3759 1668
mp 1781 3760 2261
mp 1400 1668 3761
intro 3762
gen 3763
mp 1606 1668 3764
intro 3765
dne 3766
intro 3767
gen 3768
intro 3769
gen 3770
gen 3771
mp 1612 3722 3772
intro 3773
imp 1492 89
= 25 127
imp 3776 89
all 3777
imp 3778 89
= 1329 5
imp 3780 89
all 3781
imp 3782 89
= 8 267
imp 3784 89
all 3785
imp 3786 89
= 127 1
imp 3787 3788
imp 3783 3789
spec 214 112 1668
spec 3790 5 3791
= 59 584
imp 3793 89
all 3794
imp 3795 89
imp 1526 3796
all 3797
imp 3798 1314
imp 1314 3798
imp 3800 89
imp 3799 3801
imp 1571 1572
all 3803
imp 2694 1352
imp 3805 89
imp 3806 89
imp 247 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 1970
all 3816
= 59 591
imp 3818 89
all 3819
imp 3820 89
imp 2339 3821
all 3822
= 1329 112
imp 3824 89
all 3825
imp 3826 89
imp 3823 3827
imp 3827 3823
imp 3829 89
imp 3828 3830
imp 3831 89
imp 1981 3832
imp 3817 3833
imp 1936 3834
imp 1935 3835
imp 2080 2081
all 3837
= 59 762
imp 3839 89
all 3840
imp 3841 89
imp 2399 3842
all 3843
= 1488 17
imp 3845 89
all 3846
imp 3847 89
imp 3844 3848
imp 3848 3844
imp 3850 89
imp 3849 3851
imp 3852 89
imp 2092 3853
imp 3838 3854
imp 2047 3855
imp 2046 3856
all 3857
imp 2186 1265
all 3859
imp 2463 569
all 3861
= 1886 17
imp 3863 89
all 3864
imp 3865 89
imp 3862 3866
imp 3866 3862
imp 3868 89
imp 3867 3869
imp 3870 89
imp 2196 3871
imp 3860 3872
imp 1219 3873
imp 2154 3874
all 3875
all 3876
imp 2639 1265
all 3878
imp 1277 2515
all 3880
all 3881
imp 3882 1297
imp 3883 89
imp 3884 89
imp 247 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 569
all 3894
imp 3895 1314
imp 1314 3895
imp 3897 89
imp 3896 3898
imp 3899 89
imp 3042 3900
imp 3879 3901
imp 1219 3902
imp 2540 3903
all 3904
all 3905
all 3906
spec 1327 267 1668
spec 3907 112 3908
spec 3877 127 3909
spec 3858 5 3910
spec 3836 1 3911
= 1886 5
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
= 7 591
imp 3918 89
all 3919
imp 3920 89
imp 3917 3921
spec 631 267 1668
spec 3922 51 3923
mp 3775 3924 1668
mp 1537 3912 3925
mp 1538 3926 1668
imp 1890 1218
imp 1892 1218
imp 3815 1971
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 1984
imp 3935 89
imp 3936 89
imp 3929 3937
imp 3938 89
imp 3939 89
imp 3928 3940
imp 3941 89
imp 3942 3817
imp 2103 3838
all 3944
imp 2186 1403
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 1219 2196
imp 2154 3951
imp 3952 89
imp 3950 3953
imp 3954 89
imp 3955 89
imp 1402 3956
imp 3957 89
imp 3958 89
imp 2172 3959
imp 3960 89
imp 3961 3860
all 3962
all 3963
spec 1434 267 1668
spec 3964 127 3965
spec 3945 5 3966
spec 3943 1 3967
mp 1594 3968 1668
mp 3804 3927 3969
imp 3942 1983
imp 2103 2094
all 3972
imp 3961 3952
all 3974
all 3975
spec 1439 267 1668
spec 3976 127 3977
spec 3973 5 3978
spec 3971 1 3979
mp 1594 3980 1668
mp 1537 3981 3925
mp 1538 3982 1668
mp 1583 3970 3983
mp 3799 1668 1668
intro 3985
intro 3986
mp 3802 3984 3987
intro 3988
dne 3989
imp 2339 1971
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 1984
imp 3996 89
imp 3997 89
imp 2304 3998
imp 3999 89
imp 4000 89
imp 2303 4001
imp 4002 89
imp 4003 3823
imp 2080 3842
all 4005
imp 2103 4006
all 4007
imp 2186 569
all 4009
imp 3961 4010
all 4011
all 4012
spec 1446 267 1668
spec 4013 127 4014
spec 4008 112 4015
spec 4004 17 4016
mp 1555 4017 1668
mp 3798 3990 4018
mp 1314 3792 4019
imp 1571 3796
all 4021
imp 4022 3779
imp 3779 4022
imp 4024 89
imp 4023 4025
imp 1526 1527
all 4027
imp 2339 1970
all 4029
imp 3815 3821
all 4031
= 113 267
imp 4033 89
all 4034
imp 4035 89
imp 4032 4036
imp 4036 4032
imp 4038 89
imp 4037 4039
imp 4040 89
imp 1981 4041
imp 4030 4042
imp 1936 4043
imp 1935 4044
imp 2035 3842
all 4046
imp 4047 1314
imp 1314 4047
imp 4049 89
imp 4048 4050
imp 4051 89
imp 2092 4052
imp 3838 4053
imp 2047 4054
imp 2046 4055
all 4056
imp 2721 569
all 4058
= 1329 17
imp 4060 89
all 4061
imp 4062 89
imp 4059 4063
imp 4063 4059
imp 4065 89
imp 4064 4066
imp 4067 89
imp 2196 4068
imp 3860 4069
imp 1219 4070
imp 2154 4071
all 4072
all 4073
spec 3907 5 3908
spec 4074 127 4075
spec 4057 112 4076
spec 4045 17 4077
mp 1537 4078 3925
mp 1538 4079 1668
imp 4003 4030
spec 3945 112 3966
spec 4081 17 4082
mp 1555 4083 1668
mp 4028 4080 4084
imp 4003 1983
spec 3973 112 3978
spec 4086 17 4087
mp 1555 4088 1668
mp 1537 4089 3925
mp 1538 4090 1668
mp 1544 4085 4091
mp 4023 1668 1668
intro 4093
intro 4094
mp 4026 4092 4095
intro 4096
dne 4097
imp 3942 4032
spec 4008 5 4015
spec 4099 1 4100
mp 1594 4101 1668
mp 4022 4098 4102
mp 3779 4020 4103
mp 1595 1668 4104
intro 4105
imp 1571 1456
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 1466 1583
imp 1537 4112
imp 4113 89
imp 4111 4114
imp 4115 89
imp 4116 89
imp 1454 4117
imp 4118 89
imp 4119 89
imp 1556 4120
imp 4121 89
imp 1453 1218
imp 3815 1456
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 1466 1981
imp 1935 4129
imp 4130 89
imp 4128 4131
imp 4132 89
imp 4133 89
imp 4123 4134
imp 4135 89
imp 4136 89
imp 3928 4137
imp 4138 89
imp 4139 1218
imp 2080 1456
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 1466 2092
imp 2046 4146
imp 4147 89
imp 4145 4148
imp 4149 89
imp 4150 89
imp 1454 4151
imp 4152 89
imp 4153 89
imp 2065 4154
imp 4155 89
imp 4156 1400
all 4157
spec 1481 267 1668
spec 4158 5 4159
spec 4140 1 4160
imp 191 1218
= 1364 5
imp 4163 89
imp 3815 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
= 1937 17
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 192 4174
imp 1935 4175
imp 4176 89
imp 4169 4177
imp 4178 89
imp 4179 89
imp 4162 4180
imp 4181 89
imp 4182 89
imp 3928 4183
imp 4184 89
subst 4185 127 0 1668 1668
mp 4122 4161 4186
subst 3684 5 0 4187 3692
imp 1453 1335
= 1043 0
imp 4190 89
imp 1526 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 1466 1544
imp 1537 4197
imp 4198 89
imp 4196 4199
imp 4200 89
imp 4201 89
imp 4189 4202
imp 4203 89
imp 4204 89
imp 1493 4205
imp 4206 89
imp 1453 1494
imp 2339 1456
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 4131
imp 4214 89
imp 4215 89
imp 4208 4216
imp 4217 89
imp 4218 89
imp 2303 4219
imp 4220 89
imp 4221 1494
spec 4158 112 4159
spec 4222 17 4223
imp 191 1494
= 1858 5
imp 4226 89
imp 2339 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 192 2351
imp 1935 4233
imp 4234 89
imp 4232 4235
imp 4236 89
imp 4237 89
imp 4225 4238
imp 4239 89
imp 4240 89
imp 2303 4241
imp 4242 89
subst 4243 127 0 1668 1668
mp 4207 4224 4244
subst 3788 0 5 4188 4245
mp 1595 1668 4246
intro 4247
mp 1538 4106 4248
intro 4249
dne 4250
mp 1595 1668 4251
intro 4252
imp 3942 3928
imp 2103 2065
all 4255
imp 3961 2172
all 4257
all 4258
spec 1486 267 1668
spec 4259 127 4260
spec 4256 5 4261
spec 4254 1 4262
mp 1594 4263 1668
mp 1492 4264 1668
subst 3684 5 0 4265 3692
imp 4003 2303
spec 4256 112 4261
spec 4267 17 4268
mp 1555 4269 1668
mp 1492 4270 1668
subst 3788 0 5 4266 4271
mp 1595 1668 4272
intro 4273
mp 3775 4253 4274
intro 4275
dne 4276
intro 4277
intro 4278
gen 4279
gen 4280
gen 4281
gen 4282
gen 4283
gen 4284
mp 1603 3774 4285
intro 4286
mp 1399 1668 1668
intro 4288
mp 1420 1668 1668
intro 4290
intro 4291
mp 1422 1668 4292
intro 4293
dne 4294
mp 1420 4289 4295
intro 4296
mp 1408 1668 1668
intro 4298
intro 4299
mp 1422 1668 4300
intro 4301
dne 4302
mp 1408 4297 4303
intro 4304
mp 1423 1668 1668
intro 4306
intro 4307
mp 1425 1668 4308
intro 4309
dne 4310
mp 1423 4305 4311
intro 4312
mp 1402 1668 1668
intro 4314
intro 4315
mp 1425 1668 4316
intro 4317
dne 4318
mp 1402 4313 4319
intro 4320
mp 1426 1668 1668
intro 4322
intro 4323
mp 1428 1668 4324
intro 4325
dne 4326
mp 1426 4321 4327
intro 4328
mp 1401 1668 1668
intro 4330
intro 4331
mp 1428 1668 4332
intro 4333
dne 4334
mp 1401 4329 4335
intro 4336
mp 1429 4337 1668
intro 4338
intro 4339
gen 4340
gen 4341
gen 4342
gen 4343
mp 1487 4287 4344
intro 4345
mp 1453 1668 2222
intro 4347
mp 1469 1668 1668
intro 4349
intro 4350
mp 1471 1668 4351
intro 4352
dne 4353
mp 1469 4348 4354
intro 4355
mp 1461 1668 1668
intro 4357
intro 4358
mp 1471 1668 4359
intro 4360
dne 4361
mp 1461 4356 4362
intro 4363
mp 1472 1668 1668
intro 4365
intro 4366
mp 1474 1668 4367
intro 4368
dne 4369
mp 1472 4364 4370
intro 4371
mp 1454 1668 1668
intro 4373
intro 4374
mp 1474 1668 4375
intro 4376
dne 4377
mp 1454 4372 4378
intro 4379
mp 1475 1668 1668
intro 4381
intro 4382
mp 1477 1668 4383
intro 4384
dne 4385
mp 1475 4380 4386
intro 4387
mp 1452 1668 1668
intro 4389
intro 4390
mp 1477 1668 4391
intro 4392
dne 4393
mp 1452 4388 4394
intro 4395
mp 1478 4396 1668
intro 4397
gen 4398
gen 4399
gen 4400
mp 1482 4346 4401
intro 4402
spec 567 5 1668
imp 1363 1365
imp 1555 4405
= 1364 584
imp 4407 89
imp 2339 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 1936 4174
imp 1935 4414
imp 4415 89
imp 4413 4416
imp 4417 89
imp 4418 89
imp 2304 4419
imp 4420 89
imp 4421 89
imp 2303 4422
imp 4423 89
imp 1526 1572
imp 4424 4425
all 4426
imp 2001 1218
imp 2003 1218
imp 1165 2021
all 4430
all 4431
imp 4432 1352
imp 4433 89
imp 4434 89
imp 247 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
= 1364 591
imp 4444 89
imp 4443 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
= 2048 17
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 2047 4455
imp 2046 4456
imp 4457 89
imp 4450 4458
imp 4459 89
imp 4460 89
imp 4429 4461
imp 4462 89
imp 4463 89
imp 4428 4464
imp 4465 89
imp 1969 1970
imp 4466 4467
all 4468
all 4469
imp 2113 1218
imp 1165 2131
all 4472
all 4473
imp 4474 1352
imp 4475 89
imp 4476 89
imp 247 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 1366
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 1372 2476
imp 2154 4491
imp 4492 89
imp 4490 4493
imp 4494 89
imp 4495 89
imp 1336 4496
imp 4497 89
imp 4498 89
imp 4471 4499
imp 4500 89
imp 2080 1265
imp 4501 4502
all 4503
all 4504
all 4505
spec 1394 127 1668
spec 4506 112 4507
spec 4470 17 4508
spec 4427 5 4509
spec 4406 1 4510
mp 1388 4511 1668
mp 1209 4512 1668
mp 1265 4404 4513
intro 4514
intro 4515
gen 4516
intro 4517
gen 4518
gen 4519
gen 4520
gen 4521
mp 1447 4403 4522
intro 4523
mp 1412 1668 1668
mp 1219 4525 1668
intro 4526
mp 1420 4527 4295
intro 4528
mp 1408 4529 4303
intro 4530
mp 1423 4531 4311
intro 4532
mp 1402 4533 4319
intro 4534
mp 1426 4535 4327
intro 4536
mp 1401 4537 4335
intro 4538
mp 1429 4539 1668
intro 4540
intro 4541
intro 4542
gen 4543
gen 4544
gen 4545
gen 4546
mp 1440 4524 4547
intro 4548
intro 4513
gen 4550
intro 4551
gen 4552
gen 4553
gen 4554
gen 4555
mp 1435 4549 4556
intro 4557
= 2682 127
imp 1339 1184
imp 4560 89
imp 4561 89
imp 247 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
= 634 1283
imp 4571 89
all 4572
imp 4573 89
+ 1288 127
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 89
imp 1515 4583
imp 4584 89
imp 4585 89
imp 247 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 1526 104
imp 4594 4595
imp 2339 104
imp 3375 4597
all 4598
imp 2069 1067
imp 4600 89
imp 4601 89
imp 247 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 2080 104
imp 4610 4611
all 4612
all 4613
spec 1083 267 1668
spec 4614 112 4615
spec 4599 1 4616
spec 4596 5 4617
mp 1363 4618 1668
mp 4570 4619 1668
subst 1527 1 5 4620 1668
intro 4621
mp 1365 1668 1668
intro 4623
intro 4624
mp 1367 1668 4625
intro 4626
dne 4627
mp 1365 4622 4628
intro 4629
mp 1363 1668 1668
intro 4631
intro 4632
mp 1367 1668 4633
intro 4634
dne 4635
mp 1363 4630 4636
intro 4637
mp 1368 4638 1668
mp 4559 1668 4639
intro 4640
gen 4641
mp 1370 1668 4642
intro 4643
dne 4644
intro 4645
mp 1379 1668 1668
intro 4647
intro 4648
mp 1381 1668 4649
intro 4650
dne 4651
mp 1379 4646 4652
intro 4653
mp 1371 1668 1668
intro 4655
intro 4656
mp 1381 1668 4657
intro 4658
dne 4659
mp 1371 4654 4660
intro 4661
mp 1382 1668 1668
intro 4663
intro 4664
mp 1384 1668 4665
intro 4666
dne 4667
mp 1382 4662 4668
intro 4669
mp 1336 1668 1668
intro 4671
intro 4672
mp 1384 1668 4673
intro 4674
dne 4675
mp 1336 4670 4676
intro 4677
mp 1385 1668 1668
intro 4679
intro 4680
mp 1387 1668 4681
intro 4682
dne 4683
mp 1385 4678 4684
intro 4685
mp 1334 1668 1668
intro 4687
intro 4688
mp 1387 1668 4689
intro 4690
dne 4691
mp 1334 4686 4692
intro 4693
mp 1388 4694 1668
intro 4695
intro 4696
gen 4697
gen 4698
gen 4699
gen 4700
gen 4701
mp 1395 4558 4702
intro 4703
imp 1264 89
all 4705
imp 3442 89
all 4707
imp 4708 89
spec 907 127 1668
spec 4709 5 4710
imp 2308 1512
all 4712
all 4713
imp 4714 2328
imp 4715 89
imp 4716 89
imp 247 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
spec 2294 127 2295
* 17 591
* 4729 1
= 4730 267
imp 4731 89
all 4732
imp 4733 89
= 4730 2690
imp 4735 89
all 4736
imp 4737 89
imp 1400 89
* 112 762
* 4740 1
= 4741 148
imp 4742 89
all 4743
imp 4744 89
imp 4745 2091
imp 1219 4746
* 146 1
* 127 5
= 4748 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 912
imp 1372 4754
all 4755
spec 1228 5 1668
spec 4756 584 4757
spec 4747 17 4758
= 267 1
subst 3684 5 0 1668 3692
spec 49 17 1668
subst 4190 0 5 4761 4762
subst 2691 2682 127 1668 3349
subst 4760 2682 0 4763 4764
mp 1494 1668 4765
intro 4766
mp 4739 4759 4767
= 4741 5
imp 4769 89
all 4770
imp 4771 89
subst 4772 127 2682 4764 1668
mp 4738 4768 4773
mp 1941 1668 4774
intro 4775
= 4730 5
imp 4777 89
all 4778
imp 4779 89
= 4741 17
imp 4781 89
all 4782
imp 4783 89
imp 912 4772
imp 4784 4785
* 127 795
* 4787 1
= 4788 17
imp 4789 89
all 4790
imp 4791 89
= 4788 5
imp 4793 89
all 4794
imp 4795 89
imp 912 4796
imp 4792 4797
all 4798
spec 920 922 1668
spec 4799 1 4800
spec 4786 127 4801
= 169 2312
imp 4803 89
all 4804
imp 4805 89
imp 4806 1512
all 4807
all 4808
s 4787
+ 4810 1
s 861
* 4812 5
s 4813
= 4811 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 4787
= 17 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
imp 4827 89
imp 4809 4828
imp 4829 89
imp 4830 89
imp 247 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
= 634 584
imp 4840 89
all 4841
imp 4842 89
= 2897 591
imp 4844 89
all 4845
imp 4846 89
= 169 2372
imp 4848 89
all 4849
imp 4850 89
imp 4851 1910
all 4852
all 4853
* 267 1234
s 4855
+ 4856 1
s 1281
* 4858 5
s 4859
= 4857 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 4855
= 17 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
imp 4873 89
imp 4854 4874
imp 4875 89
imp 4876 89
imp 247 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 2368 1910
all 4886
all 4887
imp 4888 2388
imp 4889 89
imp 4890 89
imp 247 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 4772
imp 4885 4900
imp 4847 4901
+ 861 1
= 4903 762
imp 4904 89
all 4905
imp 4906 89
= 169 2436
imp 4908 89
all 4909
imp 4910 89
imp 4911 2021
all 4912
all 4913
s 2312
* 4915 5
s 4916
= 634 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 127
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 4930 89
imp 4914 4931
imp 4932 89
imp 4933 89
imp 247 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 2432 2021
all 4943
all 4944
imp 4945 2452
imp 4946 89
imp 4947 89
imp 247 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 912
imp 4942 4957
imp 4907 4958
all 4959
+ 1281 1
= 4961 112
imp 4962 89
all 4963
imp 4964 89
= 169 2978
imp 4966 89
all 4967
imp 4968 89
imp 4969 2131
all 4970
all 4971
s 2372
* 4973 5
s 4974
= 634 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 127
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4988 89
imp 4972 4989
imp 4990 89
imp 4991 89
imp 247 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 2186 912
imp 5000 5001
imp 4965 5002
all 5003
all 5004
imp 2518 1184
imp 5006 89
imp 5007 89
imp 247 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 2639 912
imp 5016 5017
imp 132 5018
all 5019
all 5020
all 5021
spec 1216 584 1668
spec 5022 371 5023
spec 5005 267 5024
spec 4960 922 5025
spec 4902 1 5026
= 1488 127
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
spec 3922 112 3923
mp 5032 5033 1668
mp 4843 5027 5034
imp 1846 1184
imp 5036 89
imp 5037 89
imp 247 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
* 112 1234
s 5047
+ 5048 1
= 5049 4860
imp 5050 89
all 5051
imp 5052 89
+ 4865 5047
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 5061 89
imp 4854 5062
imp 5063 89
imp 5064 89
imp 247 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 1924 5073
imp 755 2021
all 5075
all 5076
imp 5077 849
imp 5078 89
imp 5079 89
imp 247 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 865 2021
all 5089
all 5090
* 112 1496
s 5092
+ 5093 1
= 5094 874
imp 5095 89
all 5096
imp 5097 89
+ 879 5092
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 89
imp 5091 5107
imp 5108 89
imp 5109 89
imp 247 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5088 5118
all 5119
spec 902 584 1668
spec 5120 112 5121
spec 5074 5 5122
mp 5046 5123 1668
mp 4839 5035 5124
mp 4725 5125 1668
mp 4780 4802 5126
imp 4899 3796
spec 5128 1 1668
mp 4725 5129 1668
mp 440 5127 5130
mp 4734 4776 5131
intro 5132
imp 1924 1527
spec 5134 5 1668
mp 5046 5135 1668
mp 4559 5133 5136
mp 89 1668 5137
intro 5138
gen 5139
mp 4727 4728 5140
intro 5141
dne 5142
mp 89 1668 5143
intro 5144
gen 5145
mp 4706 4711 5146
intro 5147
dne 5148
intro 5149
dne 5150
intro 5151
mp 1315 1668 5152
imp 1857 89
all 5154
spec 2294 17 2295
= 70 267
imp 5157 89
all 5158
imp 5159 89
imp 912 1417
imp 1646 5161
all 5162
spec 920 5 1668
spec 5163 1 5164
spec 918 127 5165
imp 4714 3364
imp 5167 89
imp 5168 89
imp 247 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
= 1886 267
imp 5178 89
all 5179
imp 5180 89
= 2897 2374
imp 5182 89
all 5183
imp 5184 89
+ 2379 267
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 5193 89
imp 4888 5194
imp 5195 89
imp 5196 89
imp 247 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 1924 916
imp 5205 5206
imp 5181 5207
= 1997 584
imp 5209 89
all 5210
imp 5211 89
= 634 2438
imp 5213 89
all 5214
imp 5215 89
+ 2443 127
= 17 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5216 5222
imp 5223 89
imp 5224 89
imp 4945 5225
imp 5226 89
imp 5227 89
imp 247 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 2308 2021
all 5237
all 5238
imp 5239 2328
imp 5240 89
imp 5241 89
imp 247 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 912
imp 5236 5251
imp 5212 5252
all 5253
= 2109 112
imp 5255 89
all 5256
imp 5257 89
imp 2974 2131
all 5259
all 5260
= 634 2980
imp 5262 89
all 5263
imp 5264 89
+ 2985 127
= 17 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5265 5271
imp 5272 89
imp 5273 89
imp 5261 5274
imp 5275 89
imp 5276 89
imp 247 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 5001
imp 5258 5286
all 5287
all 5288
spec 5022 267 5023
spec 5289 112 5290
spec 5254 5 5291
spec 5208 1 5292
mp 5031 5293 1668
mp 5177 5294 1668
mp 1857 5295 1668
mp 912 5166 5296
spec 438 17 1668
spec 5134 1 1668
mp 1857 5299 1668
mp 1365 5298 5300
intro 5301
mp 440 5297 5302
mp 5160 1668 5303
intro 5304
gen 5305
mp 5155 5156 5306
intro 5307
dne 5308
intro 5309
gen 5310
intro 5311
mp 1316 5153 5312
intro 5313
intro 5314
intro 5315
intro 5316
intro 5317
gen 5318
gen 5319
gen 5320
gen 5321
gen 5322
mp 1328 4704 5323
intro 5324
spec 328 1 1668
= 127 193
imp 5327 89
all 5328
spec 198 112 1668
mp 1372 5330 1668
= 148 17
* 148 193
= 5333 220
* 146 193
= 5335 2663
= 146 112
imp 5336 5337
* 1123 193
= 5339 221
= 1123 5
imp 5340 5341
all 5342
spec 229 148 1668
spec 5343 17 5344
spec 5338 1 5345
= 4748 326
* 146 267
= 5348 1
* 127 112
* 5350 5
* 17 127
* 267 127
* 5353 17
= 5354 1
spec 3400 17 3401
subst 5355 146 5352 5356 1668
* 112 127
* 5 5358
= 1 5354
* 5358 5
* 127 267
* 5362 17
= 5363 1
* 112 2678
* 127 2679
= 5366 1
* 5 112
* 5368 127
* 5352 1
* 17 1413
= 5370 5371
* 148 1
* 112 59
= 5373 5374
all 5375
spec 86 5 1668
spec 5376 112 5377
spec 5372 127 5378
* 148 127
= 5348 2400
= 1413 1858
spec 66 112 1668
spec 5382 5 5383
refl 5380
law 5385
subst 5381 148 5368 5384 5386
= 1 5348
* 127 70
= 4748 5389
* 267 5
* 5391 1
* 267 59
= 5392 5393
all 5394
spec 86 112 1668
spec 5395 5 5396
spec 5390 127 5397
subst 5388 5380 5365 5398 5386
subst 5367 5380 5369 5387 5399
subst 5367 5369 5359 5379 5400
* 112 4749
* 127 2676
= 5403 1413
refl 5402
law 5405
subst 5404 4749 2678 3402 5406
* 5362 1
* 127 1268
= 5408 5409
spec 5395 127 5396
spec 5410 5 5411
subst 5364 5402 5365 5407 5412
subst 5364 5365 5359 5401 5413
= 5354 1364
spec 3400 112 3401
refl 5351
law 5417
subst 5415 5350 5358 5416 5418
subst 5355 5361 5359 5414 5419
subst 5360 5351 5359 5420 5418
subst 5349 5369 5359 5379 5387
subst 5349 5359 5351 5421 5422
subst 5349 5351 5352 5357 5423
subst 5347 127 193 1668 5424
mp 5334 5346 5425
mp 5332 1668 5426
intro 5427
gen 5428
mp 5329 5331 5429
intro 5430
dne 5431
mp 909 5326 5432
intro 5433
mp 330 1668 5434
intro 5435
gen 5436
mp 1223 1668 5437
intro 5438
dne 5439
intro 5440
intro 5441
gen 5442
gen 5443
gen 5444
mp 1229 5325 5445
intro 5446
spec 2294 1 2295
= 2897 1283
imp 5449 89
all 5450
imp 5451 89
+ 1288 267
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 5460 89
imp 1515 5461
imp 5462 89
imp 5463 89
imp 247 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
* 584 112
s 5473
+ 5474 1
= 5475 1283
imp 5476 89
all 5477
imp 5478 89
+ 1288 5473
= 17 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5479 5485
imp 5486 89
imp 5487 89
imp 1515 5488
imp 5489 89
imp 5490 89
imp 247 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
* 591 127
s 5500
+ 5501 1
= 5502 2314
imp 5503 89
all 5504
imp 5505 89
+ 2319 5500
= 17 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 89
imp 2311 5515
imp 5516 89
imp 5517 89
imp 247 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
= 4749 1
imp 2339 5527
imp 5526 5528
= 634 2374
imp 5530 89
all 5531
imp 5532 89
+ 2379 127
= 17 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
imp 5541 89
imp 2371 5542
imp 5543 89
imp 5544 89
imp 247 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 2399 104
imp 5553 5554
all 5555
imp 2175 1067
imp 5557 89
imp 5558 89
imp 247 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 2186 104
imp 5567 5568
all 5569
all 5570
spec 1083 584 1668
spec 5571 127 5572
spec 5556 326 5573
spec 5529 17 5574
imp 583 1910
all 5576
all 5577
= 5502 2899
imp 5579 89
all 5580
imp 5581 89
+ 2904 5500
= 17 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5590 89
imp 5578 5591
imp 5592 89
imp 5593 89
imp 247 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
+ 1496 591
= 169 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 1910
all 5608
all 5609
* 591 112
s 5611
+ 5612 1
+ 795 267
s 5614
* 5615 5
s 5616
= 5613 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 5611
= 17 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
imp 5630 89
imp 5610 5631
imp 5632 89
imp 5633 89
imp 247 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 1969 5642
+ 1894 584
= 169 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 2021
all 5649
all 5650
* 762 112
s 5652
+ 5653 1
+ 1234 127
s 5655
* 5656 5
s 5657
= 5654 5658
imp 5659 89
all 5660
imp 5661 89
* 1 5658
+ 5663 5652
= 17 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5662 5669
imp 5670 89
imp 5671 89
imp 5651 5672
imp 5673 89
imp 5674 89
imp 247 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5088 5683
all 5684
= 4903 2314
imp 5686 89
all 5687
imp 5688 89
+ 2319 584
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 89
imp 4714 5698
imp 5699 89
imp 5700 89
imp 247 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 755 2131
all 5710
all 5711
imp 5712 849
imp 5713 89
imp 5714 89
imp 247 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
+ 2005 584
= 169 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 2131
all 5729
all 5730
+ 1496 127
s 5732
* 5733 5
s 5734
= 1125 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 1123
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
imp 5748 89
imp 5731 5749
imp 5750 89
imp 5751 89
imp 247 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5723 5760
all 5761
all 5762
imp 4899 5763
imp 755 2515
all 5765
all 5766
imp 5767 849
imp 5768 89
imp 5769 89
imp 247 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 1119 2515
all 5779
all 5780
imp 5781 1143
imp 5782 89
imp 5783 89
imp 247 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5778 5792
all 5793
all 5794
imp 5088 5795
all 5796
spec 1160 584 1668
spec 5797 267 5798
spec 5764 112 5799
mp 5709 5800 1668
spec 5685 5 5801
spec 5643 1 5802
mp 3442 5803 1668
subst 5602 547 127 1668 5804
mp 5499 5575 5805
mp 5472 5806 1668
= 326 326
= 1413 4749
imp 5809 89
spec 5810 1 1668
refl 326
law 5812
mp 5808 5811 5813
intro 5814
subst 1272 326 17 5807 5815
mp 1769 1668 5816
intro 5817
gen 5818
mp 4708 5448 5819
intro 5820
dne 5821
mp 330 1668 5822
intro 5823
gen 5824
mp 131 1668 5825
intro 5826
dne 5827
intro 5828
intro 5829
intro 5830
gen 5831
gen 5832
gen 5833
gen 5834
gen 5835
mp 1217 5447 5836
intro 5837
+ 762 861
= 169 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 1100
all 5844
all 5845
+ 584 633
s 5847
* 5848 5
s 5849
= 1125 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 1123
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
imp 5863 89
imp 5846 5864
imp 5865 89
imp 5866 89
imp 247 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 3670 5875
all 5876
imp 1156 5877
all 5878
imp 2228 953
imp 5880 89
imp 5881 89
imp 247 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
+ 591 0
= 169 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 1012
all 5896
all 5897
s 5350
+ 5899 1
+ 267 0
s 5901
* 5902 5
s 5903
= 5900 5904
imp 5905 89
all 5906
imp 5907 89
* 1 5904
+ 5909 5350
= 17 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5908 5915
imp 5916 89
imp 5917 89
imp 5898 5918
imp 5919 89
imp 5920 89
imp 247 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5890 5929
all 5930
ind 1156
+ 762 0
= 169 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 1100
all 5938
all 5939
+ 584 0
s 5941
* 5942 5
s 5943
= 737 5944
imp 5945 89
all 5946
imp 5947 89
* 1 5944
+ 5949 112
= 17 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5948 5955
imp 5956 89
imp 5957 89
imp 5940 5958
imp 5959 89
imp 5960 89
imp 247 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
= 1 69
= 70 17
imp 1758 965
spec 967 112 1668
spec 5972 1 5973
mp 5890 5974 1668
subst 1662 1 51 5975 2654
spec 53 5 1668
subst 5971 51 1 5976 5977
refl 59
law 5979
subst 5970 59 5 5978 5980
imp 583 1100
all 5982
all 5983
imp 5984 2913
imp 5985 89
imp 5986 89
imp 247 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
+ 17 0
+ 112 0
= 1 5997
add0 17
law 5999
refl 5996
law 6001
subst 5998 5996 17 6000 6002
subst 5995 17 5996 6003 1668
subst 5969 5 59 5981 6004
intro 6005
gen 6006
mp 5931 5932 6007
imp 3606 1250
all 6009
all 6010
imp 6011 3626
imp 6012 89
imp 6013 89
imp 247 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
= 5 2925
imp 6023 89
imp 1857 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6022 6029
imp 865 1512
all 6031
all 6032
imp 6033 981
imp 6034 89
imp 6035 89
imp 247 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
= 5 3006
imp 6045 89
imp 1969 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6044 6051
all 6052
spec 1053 127 1668
spec 6053 5 6054
spec 6030 1 6055
mp 3670 6056 1668
+ 795 1281
= 169 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 1250
all 6063
all 6064
* 584 127
s 6066
+ 6067 1
+ 591 635
s 6069
* 6070 5
s 6071
= 6068 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 6066
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
imp 6085 89
imp 6065 6086
imp 6087 89
imp 6088 89
imp 247 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
+ 1234 2312
= 169 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 1512
all 6103
all 6104
s 5839
* 6106 5
s 6107
= 737 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 112
= 17 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
imp 6121 89
imp 6105 6122
imp 6123 89
imp 6124 89
imp 247 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
* 326 267
* 4749 584
= 6135 1
* 112 2400
* 127 922
= 6138 1413
subst 3684 5 2400 1668 3692
refl 6137
law 6141
subst 6139 2400 5 6140 6142
* 1 869
= 1 6138
= 6138 1
* 1043 267
* 2678 1
* 5 1413
= 6148 6149
spec 86 1 1668
spec 85 112 6151
spec 6150 267 6152
= 6135 2925
spec 5382 1 5383
refl 6134
law 6156
subst 6154 326 1043 6155 6157
= 1 6135
* 4749 1
* 127 59
= 6160 6161
spec 5395 1 5396
spec 6162 267 6163
subst 6159 6134 6137 6164 6157
subst 6146 6134 6147 6158 6165
subst 6146 6147 6144 6153 6166
subst 6145 6137 6144 6167 6142
subst 6136 6147 6144 6153 6158
subst 6136 6144 6137 6168 6169
subst 6136 6137 148 6143 6170
imp 583 1512
all 6172
all 6173
* 5500 795
s 6175
+ 6176 1
= 6177 2899
imp 6178 89
all 6179
imp 6180 89
+ 2904 6175
= 17 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6181 6187
imp 6188 89
imp 6189 89
imp 6174 6190
imp 6191 89
imp 6192 89
imp 247 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
s 133
+ 127 168
+ 267 112
s 6204
= 6205 1
+ 17 127
+ 51 6207
+ 267 371
= 1 6209
= 6209 1
+ 51 17
+ 127 6212
+ 51 112
+ 267 6214
= 6215 1
+ 51 133
+ 51 6204
= 6218 304
+ 1 267
= 1329 6220
spec 15 127 1668
spec 6221 17 6222
refl 6217
law 6224
subst 6219 133 6207 6223 6225
+ 267 304
+ 51 1329
= 6227 6228
+ 584 8
+ 5 1488
= 6230 6231
all 6232
spec 34 127 1668
spec 6233 51 6234
spec 6229 17 6235
subst 6216 6217 6208 6226 6236
= 6209 1329
= 371 1
+ 17 51
+ 1 112
= 113 6241
spec 15 17 1668
spec 6242 51 6243
+ 112 51
= 1 6245
= 6245 1
s 5996
s 5997
= 6249 193
refl 6248
law 6251
subst 6250 5996 17 6000 6252
addS 17 0
law 6254
subst 6247 6248 168 6253 6255
refl 6240
law 6257
subst 6246 6240 168 6256 6258
subst 6239 6240 6212 6244 6259
refl 6203
law 6261
subst 6238 168 6212 6260 6262
subst 6211 6213 6208 6237 6263
subst 6210 6203 6208 6264 6262
+ 6207 51
+ 112 267
+ 6267 51
= 6268 1
+ 51 127
+ 17 6270
+ 112 304
+ 51 113
= 6272 6273
+ 127 8
+ 5 128
= 6275 6276
all 6277
spec 34 17 1668
spec 6278 51 6279
spec 6274 127 6280
+ 127 51
+ 17 6282
+ 267 51
+ 112 6284
= 6285 113
spec 6221 51 6222
refl 6283
law 6288
subst 6286 6282 6270 6287 6289
+ 6267 1
+ 112 1329
= 6291 6292
+ 127 5
+ 6294 1
= 6295 6275
all 6296
spec 23 17 1668
spec 6297 127 6298
spec 6293 51 6299
subst 6269 6283 6271 6290 6300
subst 6269 6271 6208 6281 6301
s 6207
= 1 6268
+ 6207 0
s 6305
+ 6267 0
s 6307
= 6308 193
add0 6207
law 6310
refl 6306
law 6312
subst 6309 6305 6207 6311 6313
addS 6207 0
law 6315
subst 6269 6306 6303 6314 6316
refl 6266
law 6318
subst 6304 6266 6303 6317 6319
= 6205 193
refl 6202
law 6322
subst 6321 133 6207 6223 6323
subst 6206 6303 6266 6320 6324
subst 6206 6266 6208 6302 6325
subst 6206 6208 6203 6265 6326
+ 795 591
= 169 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 1250
all 6333
all 6334
+ 591 267
s 6336
* 6337 5
s 6338
= 5475 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 5473
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
imp 6352 89
imp 6335 6353
imp 6354 89
imp 6355 89
imp 247 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
+ 1234 762
= 169 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 1512
all 6370
all 6371
s 1115
* 6373 5
s 6374
= 737 6375
imp 6376 89
all 6377
imp 6378 89
* 1 6375
+ 6380 112
= 17 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6379 6386
imp 6387 89
imp 6388 89
imp 6372 6389
imp 6390 89
imp 6391 89
imp 247 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
s 6365
= 169 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 1512
all 6406
all 6407
* 112 795
s 6409
+ 6410 1
s 6373
* 6412 5
s 6413
= 6411 6414
imp 6415 89
all 6416
imp 6417 89
* 1 6414
+ 6419 6409
= 17 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6418 6425
imp 6426 89
imp 6427 89
imp 6408 6428
imp 6429 89
imp 6430 89
imp 247 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6400 6439
imp 865 1910
all 6441
all 6442
= 5049 874
imp 6444 89
all 6445
imp 6446 89
+ 879 5047
= 17 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 89
imp 6443 6456
imp 6457 89
imp 6458 89
imp 247 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 2291 6467
all 6468
spec 902 267 1668
spec 6469 133 6470
spec 6440 326 6471
= 5613 6375
imp 6473 89
all 6474
imp 6475 89
+ 6380 5611
= 17 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
imp 6484 89
imp 6372 6485
imp 6486 89
imp 6487 89
imp 247 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 1857 6496
spec 6497 1 1668
mp 1264 6498 1668
mp 6364 6472 6499
subst 6201 6202 6203 6327 6500
subst 6133 6134 148 6171 6501
intro 6502
mp 3671 1668 1668
intro 6504
intro 6505
mp 3673 1668 6506
intro 6507
dne 6508
mp 3671 6503 6509
intro 6510
mp 1264 1668 1668
intro 6512
intro 6513
mp 3673 1668 6514
intro 6515
dne 6516
mp 1264 6511 6517
intro 6518
mp 3674 6519 1668
mp 6097 1668 6520
intro 6521
gen 6522
mp 3676 6057 6523
intro 6524
dne 6525
intro 6526
gen 6527
intro 6528
gen 6529
mp 5879 6008 6530
intro 6531
gen 6532
gen 6533
gen 6534
mp 1161 5838 6535
intro 6536
= 634 3612
imp 6538 89
all 6539
imp 6540 89
+ 3617 127
= 17 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
imp 6549 89
imp 3609 6550
imp 6551 89
imp 6552 89
imp 247 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 3637 104
imp 6561 6562
all 6563
all 6564
imp 1082 6565
all 6566
= 634 234
imp 6568 89
all 6569
imp 6570 89
+ 239 127
= 17 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6571 6577
imp 6578 89
imp 6579 89
imp 3581 6580
imp 6581 89
imp 6582 89
imp 247 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 3592 104
imp 6591 6592
all 6593
all 6594
ind 1082
imp 5890 965
spec 967 17 1668
spec 6597 1 6598
mp 3592 6599 1668
subst 1662 1 51 6600 2654
spec 6597 5 6598
mp 6591 6602 1668
subst 1625 51 1 6601 6603
intro 6604
intro 6605
gen 6606
gen 6607
mp 6595 6596 6608
= 17 1858
imp 6610 89
imp 3648 6611
imp 6612 89
imp 6613 89
all 6614
imp 4806 1100
all 6616
all 6617
= 737 4814
imp 6619 89
all 6620
imp 6621 89
+ 4819 112
= 17 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 89
imp 6618 6631
imp 6632 89
imp 6633 89
imp 247 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 1308 3672
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6642 6647
imp 865 1250
all 6649
all 6650
imp 6651 981
imp 6652 89
imp 6653 89
imp 247 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 1571 6024
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6662 6667
all 6668
spec 1053 112 1668
spec 6669 17 6670
spec 6648 5 6671
mp 6561 6672 1668
= 17 2400
imp 6674 89
imp 1308 6675
imp 6676 89
imp 6677 89
all 6678
= 634 4814
imp 6680 89
all 6681
imp 6682 89
+ 4819 127
= 17 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
imp 6691 89
imp 6618 6692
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
imp 4851 1250
all 6704
all 6705
= 737 4860
imp 6707 89
all 6708
imp 6709 89
+ 4865 112
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6710 6716
imp 6717 89
imp 6718 89
imp 6706 6719
imp 6720 89
imp 6721 89
imp 247 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 4725 6024
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6730 6735
spec 6053 112 6054
spec 6736 5 6737
mp 6703 6738 1668
= 112 17
* 17 584
= 6741 1
= 1 112
mp 6674 1668 1668
intro 6744
intro 6745
mp 6676 1668 6746
intro 6747
dne 6748
refl 17
law 6750
subst 6743 17 2400 6749 6751
= 6741 2925
imp 1280 4583
imp 6754 89
imp 6755 89
imp 247 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
= 2897 2314
imp 6765 89
all 6766
imp 6767 89
+ 2319 267
= 17 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6768 6774
imp 6775 89
imp 6776 89
imp 4714 6777
imp 6778 89
imp 6779 89
imp 247 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 4725 1625
imp 6788 6789
imp 4888 5542
imp 6791 89
imp 6792 89
imp 247 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 4899 104
imp 6801 6802
all 6803
spec 6804 5 1668
spec 6790 1 6805
= 112 268
imp 6807 89
imp 6764 6808
mp 6764 1668 1668
intro 6810
intro 6811
mp 6809 1668 6812
intro 6813
dne 6814
mp 6764 6806 6815
mp 1308 1668 1668
intro 6817
intro 6818
mp 6676 1668 6819
intro 6820
dne 6821
mp 1308 6816 6822
refl 268
law 6824
subst 6753 5 1 6823 6825
subst 6742 2400 17 6752 6826
mp 6807 1668 1668
intro 6828
intro 6829
mp 6809 1668 6830
intro 6831
dne 6832
subst 3788 268 17 6827 6833
mp 6740 1668 6834
intro 6835
gen 6836
mp 6679 6739 6837
intro 6838
dne 6839
mp 37 1668 6840
intro 6841
gen 6842
mp 6615 6673 6843
intro 6844
dne 6845
intro 6846
intro 6847
gen 6848
gen 6849
intro 6850
gen 6851
mp 6567 6609 6852
gen 6853
mp 1084 6537 6854
intro 6855
imp 6615 89
= 112 2400
imp 6858 89
imp 1308 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
* 635 17
s 6865
= 7 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 5
= 112 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6879 89
all 6880
= 267 259
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 257 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
all 6891
spec 408 5 1668
spec 6892 1 6893
spec 406 112 6894
= 127 2925
imp 6896 89
imp 4725 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
spec 6900 1 1668
= 127 240
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 238 6908
imp 6909 89
= 584 259
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 257 6915
imp 6916 89
= 584 1092
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 1091 6922
imp 6923 89
imp 6917 6924
imp 1165 6925
all 6926
all 6927
= 169 1170
imp 6929 89
all 6930
imp 6931 89
+ 1175 17
= 127 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 6928 6941
imp 6942 89
imp 6943 89
imp 6910 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
spec 1306 17 1668
s 2240
= 232 6951
imp 6952 89
all 6953
imp 6954 89
* 1 6951
+ 6956 51
= 112 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6955 6962
imp 6963 89
* 271 127
s 6965
= 999 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 997
= 267 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
imp 819 6979
imp 996 6980
all 6981
all 6982
imp 6983 6880
imp 6984 89
imp 6985 89
imp 6964 6986
imp 6987 89
spec 6947 5 1668
mp 6964 1668 1668
= 737 2312
imp 6991 89
all 6992
imp 6993 89
= 7 456
imp 6995 89
all 6996
imp 6997 89
* 1 456
+ 6999 5
= 584 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
s 371
* 7008 267
s 7009
= 1087 7010
imp 7011 89
all 7012
imp 7013 89
* 1 7010
+ 7015 1085
= 584 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
imp 7007 7023
imp 6994 7024
* 271 584
s 7026
= 1237 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 1235
= 591 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
imp 600 7040
imp 4851 7041
all 7042
spec 7043 5 1668
spec 7025 1 7044
= 1886 1281
imp 7046 89
all 7047
imp 7048 89
= 737 762
imp 7050 89
all 7051
imp 7052 89
= 1997 5
imp 7054 89
all 7055
imp 7056 89
= 737 5
imp 7058 89
all 7059
imp 7060 89
imp 7057 7061
imp 7053 7062
= 634 17
imp 7064 89
all 7065
imp 7066 89
= 634 5
imp 7068 89
all 7069
imp 7070 89
imp 108 7071
imp 7067 7072
all 7073
spec 125 6 1668
spec 7074 584 7075
spec 7063 861 7076
mp 996 7077 1668
spec 102 584 1668
mp 7049 7078 7079
mp 3606 7045 7080
mp 819 7081 1668
intro 7082
intro 7083
gen 7084
gen 7085
mp 6983 1668 7086
mp 6879 7087 1668
intro 7088
mp 6985 6990 7089
intro 7090
mp 6988 6989 7091
intro 7092
mp 6949 6950 7093
intro 7094
mp 1308 1668 7095
* 3610 17
s 7097
= 924 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 922
= 112 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
= 634 7098
imp 7112 89
all 7113
imp 7114 89
+ 7103 127
= 112 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
* 4812 112
s 7124
= 2897 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 267
= 127 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
= 7 7125
imp 7139 89
all 7140
imp 7141 89
+ 7130 5
= 127 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7142 7148
imp 7149 89
imp 7150 3788
imp 7138 7151
* 4858 127
s 7153
= 169 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 17
= 267 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
= 7 7154
imp 7168 89
all 7169
imp 7170 89
+ 7159 5
= 267 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7171 7177
imp 7178 89
imp 7179 104
imp 7167 7180
all 7181
= 169 456
imp 7183 89
all 7184
imp 7185 89
+ 6999 17
= 584 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
imp 7007 104
imp 7194 7195
all 7196
all 7197
= 591 534
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 532 7203
imp 7204 89
= 591 689
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 688 7210
imp 7211 89
imp 7212 104
imp 7205 7213
all 7214
all 7215
all 7216
spec 702 17 1668
spec 7217 5 7218
spec 7198 633 7219
spec 7182 112 7220
spec 7152 2400 7221
mp 7123 7222 1668
= 2897 635
imp 7224 89
all 7225
imp 7226 89
= 4903 861
imp 7228 89
all 7229
imp 7230 89
* 861 112
s 7232
= 7 7233
imp 7234 89
all 7235
imp 7236 89
* 1 7233
+ 7238 5
= 127 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7237 7244
imp 7245 89
= 832 7125
imp 7247 89
all 7248
imp 7249 89
+ 7130 830
= 127 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
imp 7246 7258
imp 7231 7259
imp 3606 6980
all 7261
spec 7262 127 1668
spec 7260 1 7263
spec 92 633 1668
mp 7227 7264 7265
mp 6879 7266 1668
mp 7111 7223 7267
mp 6858 7096 7268
intro 7269
mp 6861 6903 7270
intro 7271
mp 6902 1668 7272
intro 7273
gen 7274
mp 6881 6895 7275
intro 7276
dne 7277
intro 7278
mp 980 1668 1668
intro 7280
intro 7281
mp 982 1668 7282
intro 7283
dne 7284
mp 980 7279 7285
intro 7286
mp 868 1668 1668
intro 7288
intro 7289
mp 982 1668 7290
intro 7291
dne 7292
mp 868 7287 7293
intro 7294
mp 983 1668 1668
intro 7296
intro 7297
mp 985 1668 7298
intro 7299
dne 7300
mp 983 7295 7301
intro 7302
mp 247 1668 1668
intro 7304
intro 7305
mp 985 1668 7306
intro 7307
dne 7308
mp 247 7303 7309
intro 7310
mp 986 7311 1668
mp 6864 1668 7312
intro 7313
gen 7314
mp 988 1668 7315
intro 7316
dne 7317
mp 6857 1668 7318
intro 7319
gen 7320
mp 991 1668 7321
intro 7322
dne 7323
intro 7324
gen 7325
gen 7326
gen 7327
mp 1054 6856 7328
intro 7329
= 5 51
= 17 51
= 634 6951
imp 7333 89
all 7334
imp 7335 89
+ 6956 127
= 112 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7336 7342
imp 7343 89
= 7 6951
imp 7345 89
all 7346
imp 7347 89
+ 6956 5
= 112 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7348 7354
imp 7355 89
imp 7356 1882
imp 7344 7357
* 51 112
s 7359
= 169 7360
imp 7361 89
all 7362
imp 7363 89
* 1 7360
+ 7365 17
= 127 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7364 7371
imp 7372 89
= 7 7360
imp 7374 89
all 7375
imp 7376 89
+ 7365 5
= 127 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7377 7383
imp 7384 89
imp 7385 104
imp 7373 7386
all 7387
= 584 534
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 532 7393
imp 7394 89
= 584 689
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 688 7400
imp 7401 89
imp 7402 104
imp 7395 7403
all 7404
all 7405
all 7406
spec 702 5 1668
spec 7407 1 7408
spec 700 0 7409
spec 7388 17 7410
spec 7358 51 7411
mp 952 7412 1668
mp 247 7413 1668
intro 7414
mp 952 1668 1668
intro 7416
intro 7417
mp 954 1668 7418
intro 7419
dne 7420
mp 952 7415 7421
intro 7422
mp 940 1668 1668
intro 7424
intro 7425
mp 954 1668 7426
intro 7427
dne 7428
mp 940 7423 7429
intro 7430
mp 955 1668 1668
intro 7432
intro 7433
mp 957 1668 7434
intro 7435
dne 7436
mp 955 7431 7437
intro 7438
mp 957 1668 7306
intro 7440
dne 7441
mp 247 7439 7442
intro 7443
mp 958 7444 1668
mp 7332 1668 7445
intro 7446
gen 7447
mp 960 1668 7448
intro 7449
dne 7450
mp 7331 1668 7451
intro 7452
gen 7453
mp 963 1668 7454
intro 7455
dne 7456
intro 7457
gen 7458
gen 7459
mp 968 7330 7460
intro 7461
= 6161 17
spec 1791 59 1668
* 267 69
= 7465 1
* 2676 5
= 7467 1
= 7467 64
refl 6160
law 7470
subst 7469 4749 112 1668 7471
subst 7468 326 17 1668 7472
= 1 7467
* 2676 1
* 267 70
= 7475 7476
* 584 5
* 7478 1
* 584 59
= 7479 7480
all 7481
spec 86 127 1668
spec 7482 5 7483
spec 7477 1 7484
subst 7474 6160 6161 7485 7471
subst 7466 6160 17 7473 7486
mp 7463 7464 7487
intro 7488
mp 1793 1668 7489
intro 7490
gen 7491
mp 329 1668 7492
intro 7493
dne 7494
mp 1646 1668 7495
intro 7496
gen 7497
mp 329 1668 7498
intro 7499
dne 7500
intro 7501
intro 7502
gen 7503
gen 7504
gen 7505
mp 921 7462 7506
intro 7507
imp 992 89
all 7509
imp 7510 89
imp 906 7511
all 7512
imp 964 89
all 7514
imp 7515 89
ind 906
spec 7514 51 1668
spec 302 1 1668
mp 302 7518 7519
intro 7520
mp 7516 7517 7521
imp 3637 89
all 7523
imp 7524 89
spec 7523 1364 1668
* 112 584
s 7527
+ 7528 1
= 7529 3612
imp 7530 89
all 7531
imp 7532 89
+ 3617 7527
= 17 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7533 7539
imp 7540 89
imp 7541 89
imp 3609 7542
imp 7543 89
imp 7544 89
imp 247 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 1042 7553
* 112 591
s 7555
+ 7556 1
= 7557 874
imp 7558 89
all 7559
imp 7560 89
+ 879 7555
= 17 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7561 7567
imp 7568 89
imp 7569 89
imp 3659 7570
imp 7571 89
imp 7572 89
imp 247 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 1114 7581
all 7582
spec 902 17 1668
spec 7583 5 7584
spec 7554 1 7585
mp 860 7586 1668
mp 899 7526 7587
intro 7588
mp 7525 1668 7589
intro 7590
gen 7591
mp 905 1668 7592
intro 7593
dne 7594
intro 7595
gen 7596
mp 7513 7522 7597
gen 7598
mp 908 7508 7599
intro 7600
* 127 584
s 7602
+ 7603 1
= 7604 3612
imp 7605 89
all 7606
imp 7607 89
+ 3617 7602
= 17 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
imp 7616 89
imp 3609 7617
imp 7618 89
imp 7619 89
imp 247 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
* 267 591
s 7629
+ 7630 1
= 7631 4814
imp 7632 89
all 7633
imp 7634 89
+ 4819 7629
= 17 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 7643 89
imp 6618 7644
imp 7645 89
imp 7646 89
imp 247 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
= 7 453
imp 7656 89
all 7657
imp 7658 89
* 1 453
+ 7660 5
= 584 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 7659 7666
imp 7667 89
imp 7668 266
imp 4806 7669
all 7670
all 7671
imp 7672 89
imp 7643 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 600 266
imp 4851 7681
all 7682
all 7683
imp 7684 89
imp 6718 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
= 795 764
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 761 7698
imp 7699 89
imp 7700 266
imp 755 7701
all 7702
all 7703
imp 7704 89
imp 751 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
all 7713
all 7714
spec 787 5 1668
spec 7715 1 7716
spec 785 371 7717
spec 7693 5352 7718
* 584 762
s 7720
+ 7721 1
= 7722 4860
imp 7723 89
all 7724
imp 7725 89
+ 4865 7720
= 17 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7726 7732
imp 7733 89
imp 7734 89
imp 6706 7735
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
imp 4911 1512
all 7747
all 7748
* 591 795
s 7750
+ 7751 1
= 7752 4917
imp 7753 89
all 7754
imp 7755 89
+ 4922 7750
= 17 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
imp 7764 89
imp 7749 7765
imp 7766 89
imp 7767 89
imp 247 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
= 112 240
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 238 7781
imp 7782 89
= 267 1242
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 1241 7788
imp 7789 89
imp 6888 7790
imp 4851 7791
all 7792
all 7793
= 112 7727
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7726 7799
imp 7800 89
imp 7801 89
imp 7794 7802
imp 7803 89
imp 7804 89
imp 7783 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
spec 7774 5 1668
spec 7808 1 1668
= 232 7360
imp 7813 89
all 7814
imp 7815 89
+ 7365 51
= 127 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7816 7822
imp 7823 89
= 304 861
imp 7825 89
all 7826
imp 7827 89
= 304 1281
imp 7829 89
all 7830
imp 7831 89
* 51 127
s 7833
= 7 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 5
= 267 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
imp 7847 7356
imp 7832 7848
spec 7671 0 1668
spec 7849 51 7850
spec 308 267 1668
mp 7828 7851 7852
mp 7824 7853 1668
mp 247 1668 7854
= 5 591
imp 7856 89
* 271 267
s 7858
= 1087 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 1085
= 584 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
+ 271 1
= 7873 2312
imp 7874 89
all 7875
imp 7876 89
+ 7008 1
= 7878 2372
imp 7879 89
all 7880
imp 7881 89
* 7008 584
s 7883
= 7 7884
imp 7885 89
all 7886
imp 7887 89
* 1 7884
+ 7889 5
= 591 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7888 7895
imp 7896 89
* 7008 127
s 7898
= 7 7899
imp 7900 89
all 7901
imp 7902 89
* 1 7899
+ 7904 5
= 267 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7903 7910
imp 7911 89
imp 7897 7912
imp 7882 7913
* 1 762
imp 771 7668
imp 4911 7916
all 7917
spec 7918 6 1668
spec 7914 7915 7919
= 7878 6
imp 7921 89
all 7922
imp 7923 89
imp 7061 7924
spec 175 6 1668
spec 7925 591 7926
mp 1165 7927 1668
mp 7877 7920 7928
= 737 795
imp 7930 89
all 7931
imp 7932 89
* 371 584
s 7934
= 7 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 5
= 591 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
= 1237 7884
imp 7949 89
all 7950
imp 7951 89
+ 7889 1235
= 591 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7952 7958
imp 7959 89
imp 7948 7960
imp 7933 7961
* 271 591
s 7963
= 1499 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 1497
= 762 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
imp 771 7977
imp 2308 7978
all 7979
spec 7980 5 1668
spec 7962 1 7981
mp 1165 7982 1668
all 7918
imp 4969 805
all 7985
all 7986
= 737 2372
imp 7988 89
all 7989
imp 7990 89
imp 696 7948
imp 7991 7992
imp 7987 7993
= 169 3067
imp 7995 89
all 7996
imp 7997 89
* 168 795
s 7999
= 7 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 5
= 1234 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
imp 8013 771
imp 7998 8014
all 8015
all 8016
imp 7668 771
imp 4911 8018
imp 8017 8019
all 8020
* 168 1234
s 8022
= 7 8023
imp 8024 89
all 8025
imp 8026 89
* 1 8023
+ 8028 5
= 1496 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
imp 8036 804
imp 583 8037
all 8038
all 8039
imp 600 804
imp 812 8041
imp 8040 8042
all 8043
all 8044
* 168 1496
s 8046
= 7 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 5
= 1894 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
= 1234 593
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 590 8065
imp 8066 89
imp 8060 8067
imp 583 8068
all 8069
all 8070
= 762 715
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 713 8076
imp 8077 89
imp 8078 8013
imp 812 8079
imp 8071 8080
all 8081
all 8082
all 8083
* 168 1894
s 8085
= 7 8086
imp 8087 89
all 8088
imp 8089 89
* 1 8086
+ 8091 5
= 2005 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8090 8097
imp 8098 89
imp 8099 600
imp 583 8100
all 8101
all 8102
imp 819 8036
imp 812 8104
imp 8103 8105
all 8106
all 8107
all 8108
all 8109
= 2115 797
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 794 8115
imp 8116 89
imp 8117 600
imp 583 8118
all 8119
all 8120
= 1894 593
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 590 8126
imp 8127 89
imp 819 8128
imp 812 8129
imp 8121 8130
all 8131
all 8132
all 8133
all 8134
all 8135
spec 828 267 1668
spec 8136 127 8137
spec 8110 112 8138
spec 8084 17 8139
spec 8045 1281 8140
spec 8021 5 8141
spec 7994 1 8142
mp 7984 8143 1668
mp 4806 8144 1668
mp 266 8145 1668
mp 7668 7983 8146
mp 7872 7929 8147
intro 8148
= 25 762
imp 8150 89
all 8151
imp 8152 89
imp 1625 89
imp 8154 7061
imp 121 8155
spec 210 5 1668
spec 8156 591 8157
= 737 6
imp 8159 89
all 8160
imp 8161 89
imp 8162 121
spec 340 5 1668
spec 8163 591 8164
mp 4806 8165 1668
mp 8153 8158 8166
mp 7857 8167 1668
mp 1165 8149 8168
mp 1099 1668 8169
intro 8170
* 17 1234
s 8172
+ 8173 1
s 6
* 8175 127
s 8176
= 8174 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 8172
= 267 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
subst 3684 5 591 1668 3692
* 4973 127
s 8192
= 1237 8193
imp 8194 89
all 8195
imp 8196 89
* 1 8193
+ 8198 1235
= 267 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 8197 8204
imp 8205 89
* 2312 112
s 8207
= 7 8208
imp 8209 89
all 8210
imp 8211 89
* 1 8208
+ 8213 5
= 127 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8212 8219
imp 8220 89
= 4961 8208
imp 8222 89
all 8223
imp 8224 89
+ 8213 591
= 127 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
+ 2312 1
* 2372 127
s 8235
= 8234 8236
imp 8237 89
all 8238
imp 8239 89
* 1 8236
+ 8241 762
= 267 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8240 8247
imp 8248 89
= 7 8236
imp 8250 89
all 8251
imp 8252 89
+ 8241 5
= 267 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8253 8259
imp 8260 89
imp 8261 2681
imp 8249 8262
* 2436 267
s 8264
= 169 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 17
= 584 8271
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
= 584 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8282 8288
imp 8289 89
imp 8290 104
imp 8278 8291
all 8292
= 169 7935
imp 8294 89
all 8295
imp 8296 89
+ 7940 17
= 591 8298
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 8297 8303
imp 8304 89
imp 7948 104
imp 8305 8306
all 8307
all 8308
= 762 534
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 532 8314
imp 8315 89
= 762 689
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 688 8321
imp 8322 89
imp 8323 104
imp 8316 8324
all 8325
all 8326
all 8327
spec 702 112 1668
spec 8328 17 8329
spec 8309 591 8330
spec 8293 584 8331
spec 8263 1 8332
* 2312 267
s 8334
= 4961 8335
imp 8336 89
all 8337
imp 8338 89
* 1 8335
+ 8340 591
= 584 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8339 8346
imp 8347 89
= 8234 2312
imp 8349 89
all 8350
imp 8351 89
+ 2372 1
= 8353 2372
imp 8354 89
all 8355
imp 8356 89
* 2372 584
s 8358
= 7 8359
imp 8360 89
all 8361
imp 8362 89
* 1 8359
+ 8364 5
= 591 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8363 8370
imp 8371 89
imp 8372 8261
imp 8357 8373
spec 7918 591 1668
spec 8374 584 8375
spec 92 1281 1668
mp 8352 8376 8377
mp 8348 8378 1668
mp 8233 8333 8379
= 169 497
imp 8381 89
all 8382
imp 8383 89
* 1 497
+ 8385 17
= 267 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 8384 8391
imp 8392 89
subst 8393 5 591 1668 1668
mp 8221 8380 8394
subst 8206 584 1 8395 1668
subst 8190 591 5 8191 8396
mp 1099 1668 8397
intro 8398
mp 7857 8171 8399
intro 8400
dne 8401
intro 8402
intro 8403
gen 8404
gen 8405
mp 6618 1668 8406
mp 7643 8407 1668
intro 8408
mp 7646 7855 8409
intro 8410
mp 7649 7812 8411
intro 8412
mp 7810 7811 8413
intro 8414
intro 8415
mp 7672 1668 1668
intro 8417
intro 8418
mp 7674 1668 8419
intro 8420
dne 8421
mp 7672 8416 8422
intro 8423
mp 7643 1668 1668
intro 8425
intro 8426
mp 7674 1668 8427
intro 8428
dne 8429
mp 7643 8424 8430
intro 8431
mp 7675 8432 1668
mp 7776 1668 8433
intro 8434
gen 8435
mp 7677 1668 8436
intro 8437
dne 8438
mp 7746 1668 8439
intro 8440
gen 8441
mp 7680 7719 8442
intro 8443
dne 8444
intro 8445
mp 751 1668 1668
intro 8447
intro 8448
mp 850 1668 8449
intro 8450
dne 8451
mp 751 8446 8452
intro 8453
mp 848 1668 1668
intro 8455
intro 8456
mp 850 1668 8457
intro 8458
dne 8459
mp 848 8454 8460
intro 8461
mp 851 1668 1668
intro 8463
intro 8464
mp 853 1668 8465
intro 8466
dne 8467
mp 851 8462 8468
intro 8469
mp 853 1668 7306
intro 8471
dne 8472
mp 247 8470 8473
intro 8474
mp 854 8475 1668
mp 7655 1668 8476
intro 8477
gen 8478
mp 856 1668 8479
intro 8480
dne 8481
mp 7628 1668 8482
intro 8483
gen 8484
mp 859 1668 8485
intro 8486
dne 8487
intro 8488
gen 8489
gen 8490
gen 8491
mp 903 7601 8492
intro 8493
* 371 591
s 8495
= 7 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 5
= 762 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
imp 8509 89
all 8510
imp 804 89
all 8512
imp 8513 89
= 1234 259
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 257 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
all 8524
spec 408 584 1668
spec 8525 267 8526
spec 8514 5 8527
= 169 8496
imp 8529 89
all 8530
imp 8531 89
+ 8501 17
= 762 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8532 8538
imp 8539 89
* 633 762
s 8541
= 7 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 5
= 795 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
* 633 584
s 8556
= 169 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 17
= 591 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
= 7 8557
imp 8571 89
all 8572
imp 8573 89
+ 8562 5
= 591 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
imp 8582 104
imp 8570 8583
* 635 591
s 8585
= 169 8586
imp 8587 89
all 8588
imp 8589 89
* 1 8586
+ 8591 17
= 762 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8590 8597
imp 8598 89
= 7 8586
imp 8600 89
all 8601
imp 8602 89
+ 8591 5
= 762 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 104
imp 8599 8612
all 8613
* 371 762
s 8615
= 169 8616
imp 8617 89
all 8618
imp 8619 89
* 1 8616
+ 8621 17
= 795 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8620 8627
imp 8628 89
= 7 8616
imp 8630 89
all 8631
imp 8632 89
+ 8621 5
= 795 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8633 8639
imp 8640 89
imp 8641 104
imp 8629 8642
all 8643
all 8644
= 1234 534
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 532 8650
imp 8651 89
= 1234 689
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 688 8657
imp 8658 89
imp 8659 104
imp 8652 8660
all 8661
all 8662
all 8663
spec 702 267 1668
spec 8664 127 8665
spec 8645 17 8666
spec 8614 1 8667
spec 8584 5 8668
= 737 127
imp 8670 89
all 8671
imp 8672 89
= 634 267
imp 8674 89
all 8675
imp 8676 89
imp 8555 8582
imp 8677 8678
imp 755 8014
all 8680
spec 8681 17 1668
spec 8679 1 8682
mp 8673 8683 1668
mp 8509 8684 1668
mp 7007 8669 8685
mp 7194 8686 1668
subst 8555 1 5 8687 1668
mp 8540 1668 8688
intro 8689
gen 8690
mp 8511 8528 8691
intro 8692
dne 8693
intro 8694
intro 8695
intro 8696
gen 8697
gen 8698
gen 8699
gen 8700
gen 8701
gen 8702
gen 8703
mp 829 8494 8704
intro 8705
imp 436 356
imp 317 8707
all 8708
+ 267 17
+ 8710 1
= 8711 5
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
imp 8718 89
imp 317 8719
imp 8720 89
imp 8721 89
all 8722
+ 584 112
+ 8724 1
= 8725 5
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 359 8730
imp 8731 89
imp 8732 89
imp 317 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
spec 369 113 1668
spec 8738 5 8739
imp 804 266
imp 996 8741
all 8742
all 8743
imp 8744 89
imp 1066 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 771 722
imp 755 8754
all 8755
all 8756
imp 8757 89
all 8758
imp 3787 356
imp 317 8760
all 8761
= 1488 5
imp 8763 89
all 8764
imp 8765 89
imp 804 722
imp 996 8767
all 8768
all 8769
imp 8770 89
all 8771
imp 8772 89
imp 8766 8773
imp 8762 8774
imp 317 8775
imp 8013 722
imp 583 8777
all 8778
all 8779
imp 8780 89
all 8781
imp 8782 89
imp 3916 8783
imp 359 8784
imp 317 8785
all 8786
= 1496 593
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 590 8792
imp 8793 89
imp 8794 722
imp 583 8795
all 8796
all 8797
imp 8798 89
all 8799
imp 8800 89
imp 7057 8801
imp 359 8802
imp 317 8803
all 8804
all 8805
spec 735 127 1668
spec 8806 112 8807
spec 8787 17 8808
spec 8776 1 8809
mp 317 8810 1668
mp 8709 8811 1668
= 1329 8710
imp 8813 89
all 8814
imp 8815 89
= 1488 8724
imp 8817 89
all 8818
imp 8819 89
imp 8729 8766
imp 8820 8821
imp 108 3916
imp 3866 8823
all 8824
spec 125 127 1668
spec 8825 6294 8826
spec 8822 1 8827
= 6294 6294
spec 8814 5 1668
refl 6294
law 8831
mp 8829 8830 8832
intro 8833
mp 8816 8828 8834
mp 8715 8835 1668
mp 3783 8812 8836
= 2897 1170
imp 8838 89
all 8839
imp 8840 89
+ 1175 267
= 17 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8841 8847
imp 8848 89
imp 8013 266
imp 1165 8850
all 8851
all 8852
imp 8853 89
imp 8849 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
* 635 112
s 8863
= 634 8864
imp 8865 89
all 8866
imp 8867 89
* 1 8864
+ 8869 127
= 5 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8868 8875
imp 8876 89
= 127 7661
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 7659 8882
imp 8883 89
= 112 7661
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 7659 8889
imp 8890 89
imp 8884 8891
imp 996 8892
all 8893
all 8894
imp 8895 89
imp 8877 8896
imp 8897 89
imp 8898 89
all 8899
imp 3787 488
imp 317 8901
all 8902
= 8 584
imp 8904 89
all 8905
imp 8906 89
imp 8907 569
imp 317 8908
all 8909
* 861 127
s 8911
= 169 8912
imp 8913 89
all 8914
imp 8915 89
* 1 8912
+ 8917 17
= 5 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
= 267 593
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 590 8930
imp 8931 89
imp 8932 607
imp 1165 8933
all 8934
all 8935
imp 8936 89
imp 8925 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 352 8942
imp 8910 8943
imp 565 8944
imp 352 440
imp 317 8946
all 8947
= 5 7187
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 7186 8953
imp 8954 89
= 584 764
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 761 8960
imp 8961 89
= 112 764
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 761 8967
imp 8968 89
imp 8962 8969
imp 583 8970
all 8971
all 8972
imp 8973 89
imp 8955 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 436 8979
imp 8948 8980
imp 432 8981
all 8982
spec 623 1 1668
spec 622 5 8984
spec 8983 112 8985
spec 8945 17 8986
mp 313 8987 1668
mp 8903 8988 1668
= 8725 17
imp 8990 89
all 8991
imp 8992 89
= 113 8724
imp 8994 89
all 8995
imp 8996 89
+ 591 127
= 128 8998
imp 8999 89
all 9000
imp 9001 89
+ 8998 1
= 9003 5
imp 9004 89
all 9005
imp 9006 89
imp 9007 707
imp 9002 9008
imp 108 3783
imp 4063 9010
all 9011
spec 125 17 1668
spec 9012 8710 9013
spec 9009 5 9014
+ 17 267
= 9016 8710
spec 8995 267 1668
spec 6242 267 6243
mp 9017 9018 9019
intro 9020
mp 8997 9015 9021
mp 8993 9022 1668
mp 117 8989 9023
= 4903 1283
imp 9025 89
all 9026
imp 9027 89
+ 1288 584
= 17 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9028 9034
imp 9035 89
imp 8036 266
imp 1277 9037
all 9038
all 9039
imp 9040 89
imp 9036 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
spec 9047 1 1668
imp 804 8891
imp 996 9051
all 9052
all 9053
imp 9054 89
imp 8877 9055
imp 9056 89
spec 8857 17 1668
mp 8877 1668 1668
= 267 7941
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 7939 9064
imp 9065 89
= 127 7941
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 7939 9071
imp 9072 89
imp 9066 9073
imp 7053 9074
= 267 764
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 761 9080
imp 9081 89
imp 8962 9082
imp 1277 9083
all 9084
spec 9085 5 1668
spec 9075 1 9086
mp 996 9087 1668
* 371 795
s 9089
= 7 9090
imp 9091 89
all 9092
imp 9093 89
* 1 9090
+ 9095 5
= 1234 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 9094 9101
imp 9102 89
imp 9103 9066
imp 7053 9104
imp 8036 8962
imp 1277 9106
all 9107
spec 9108 5 1668
spec 9105 1 9109
mp 996 9110 1668
mp 804 9111 1668
mp 8884 9088 9112
intro 9113
intro 9114
gen 9115
gen 9116
mp 9054 9059 9117
intro 9118
mp 9057 9058 9119
intro 9120
mp 8859 9050 9121
intro 9122
intro 9123
mp 8895 1668 1668
intro 9125
intro 9126
mp 8897 1668 9127
intro 9128
dne 9129
mp 8895 9124 9130
intro 9131
intro 9059
intro 9133
mp 8897 1668 9134
intro 9135
dne 9136
mp 8877 9132 9137
intro 9138
mp 8898 9139 1668
mp 9049 1668 9140
intro 9141
gen 9142
mp 8900 9024 9143
intro 9144
dne 9145
mp 8862 1668 9146
intro 9147
gen 9148
mp 8759 8837 9149
intro 9150
dne 9151
intro 9152
mp 8715 1668 1668
intro 9154
intro 9155
mp 8717 1668 9156
intro 9157
dne 9158
mp 8715 9153 9159
intro 9160
mp 8709 1668 1668
intro 9162
intro 9163
mp 8717 1668 9164
intro 9165
dne 9166
mp 8709 9161 9167
intro 9168
mp 8718 1668 1668
intro 9170
intro 9171
mp 8720 1668 9172
intro 9173
dne 9174
mp 8718 9169 9175
intro 9176
mp 317 1668 1668
intro 9178
intro 9179
mp 8720 1668 9180
intro 9181
dne 9182
mp 317 9177 9183
intro 9184
mp 8721 9185 1668
mp 8753 1668 9186
intro 9187
gen 9188
mp 8723 8740 9189
intro 9190
dne 9191
gen 9192
gen 9193
gen 9194
gen 9195
mp 788 8706 9196
intro 9197
= 169 127
imp 9199 89
all 9200
imp 9201 89
imp 771 8891
imp 9202 9203
all 9204
all 9205
imp 9206 89
all 9207
imp 9208 89
imp 352 9209
all 9210
= 25 17
imp 9212 89
all 9213
imp 9214 89
spec 9210 5 1668
spec 92 5 1668
mp 9215 9216 9217
intro 9218
= 169 633
imp 9220 89
all 9221
imp 9222 89
imp 9223 9203
all 9224
all 9225
imp 9226 89
all 9227
imp 9228 89
imp 495 9229
imp 9210 9230
all 9231
= 2 17
imp 9233 89
all 9234
imp 9235 89
imp 251 723
all 9237
all 9238
imp 9239 89
all 9240
imp 9241 89
imp 9236 9242
ind 9210
= 0 259
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 257 9249
imp 9250 89
imp 7668 9251
imp 251 9252
all 9253
all 9254
spec 9240 0 1668
= 169 17
imp 9257 89
all 9258
imp 9259 89
spec 181 5 1668
= 737 0
imp 9262 89
all 9263
imp 9264 89
imp 97 7061
imp 9265 9266
spec 7074 0 7075
spec 9267 5 9268
mp 251 9269 1668
spec 97 5 1668
mp 9236 9270 9271
mp 9260 9261 9272
intro 9273
dne 9274
intro 9275
intro 9276
gen 9277
gen 9278
mp 9255 9256 9279
intro 9280
intro 9281
mp 9243 9244 9282
mp 352 1668 1668
= 169 635
imp 9285 89
all 9286
imp 9287 89
imp 804 607
imp 9288 9289
all 9290
all 9291
imp 9292 89
all 9293
imp 9294 89
imp 7948 89
all 9296
imp 771 89
all 9298
imp 9299 89
= 795 259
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
spec 408 267 1668
spec 9311 127 9312
spec 9300 5 9313
imp 8013 8969
imp 865 9315
all 9316
all 9317
imp 9318 89
all 9319
imp 9320 89
* 633 267
s 9322
= 169 9323
imp 9324 89
all 9325
imp 9326 89
* 1 9323
+ 9328 17
= 5 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9327 9334
imp 9335 89
imp 9082 8969
imp 755 9337
all 9338
all 9339
imp 9340 89
imp 9336 9341
imp 9342 89
imp 9343 89
all 9344
imp 3787 3796
imp 317 9346
all 9347
* 635 584
s 9349
= 169 9350
imp 9351 89
all 9352
imp 9353 89
* 1 9350
+ 9355 17
= 5 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9354 9361
imp 9362 89
= 584 797
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 794 9368
imp 9369 89
= 112 797
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 794 9375
imp 9376 89
imp 9370 9377
imp 996 9378
all 9379
all 9380
imp 9381 89
imp 9363 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 3787 9387
imp 9348 9388
imp 3448 9389
= 304 584
imp 9391 89
all 9392
imp 9393 89
imp 352 3821
imp 317 9395
all 9396
= 5 8533
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 8532 9402
imp 9403 89
= 591 8006
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 8004 9409
imp 9410 89
= 112 8006
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 8004 9416
imp 9417 89
imp 9411 9418
imp 583 9419
all 9420
all 9421
imp 9422 89
imp 9404 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 8907 9428
imp 9397 9429
imp 9394 9430
all 9431
= 762 593
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 590 9437
imp 9438 89
imp 9439 607
imp 583 9440
all 9441
all 9442
imp 9443 89
imp 579 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 352 9449
imp 572 9450
imp 565 9451
all 9452
all 9453
spec 623 5 1668
spec 9454 112 9455
spec 9432 17 9456
spec 9390 1 9457
mp 432 9458 1668
= 8 591
imp 9460 89
all 9461
imp 9462 89
imp 9463 3796
imp 317 9464
spec 9465 1 1668
mp 317 9466 1668
= 128 584
imp 9468 89
all 9469
imp 9470 89
= 25 267
imp 9472 89
all 9473
imp 9474 89
imp 3783 108
imp 9475 9476
spec 125 1 1668
spec 124 112 9478
spec 9477 267 9479
mp 436 9480 1668
mp 9471 9481 1668
mp 8907 9467 9482
intro 9483
intro 9484
gen 9485
mp 443 9459 9486
= 1886 127
imp 9488 89
all 9489
imp 9490 89
imp 7057 108
imp 8153 9492
spec 124 584 9478
spec 9493 112 9494
* 633 591
s 9496
= 7 9497
imp 9498 89
all 9499
imp 9500 89
* 1 9497
+ 9502 5
= 762 9503
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9501 9508
imp 9509 89
= 8 762
imp 9511 89
all 9512
imp 9513 89
imp 9510 9514
= 8 795
imp 9516 89
all 9517
imp 9518 89
imp 804 9519
all 9520
= 8 1234
imp 9522 89
all 9523
imp 9524 89
imp 8521 9525
all 9526
all 9527
spec 628 584 1668
spec 9528 267 9529
spec 9521 17 9530
spec 9515 1 9531
mp 7948 9532 1668
mp 9463 9495 9533
mp 9491 9534 1668
mp 436 9487 9535
imp 8036 9377
imp 3606 9537
all 9538
all 9539
imp 9540 89
all 9541
imp 9542 89
spec 9541 1 1668
= 5 267
imp 9545 89
= 737 591
imp 9547 89
all 9548
imp 9549 89
= 584 8634
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 8633 9555
imp 9556 89
= 127 8634
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 8633 9562
imp 9563 89
imp 9557 9564
imp 9550 9565
= 267 8006
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 8004 9571
imp 9572 89
imp 9411 9573
imp 1165 9574
all 9575
spec 9576 5 1668
spec 9566 1 9577
mp 755 9578 1668
* 371 1234
s 9580
= 7 9581
imp 9582 89
all 9583
imp 9584 89
* 1 9581
+ 9586 5
= 1496 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9585 9592
imp 9593 89
imp 9594 9557
imp 9550 9595
imp 8060 9411
imp 1165 9597
all 9598
spec 9599 5 1668
spec 9596 1 9600
mp 755 9601 1668
mp 8013 9602 1668
mp 9082 9579 9603
intro 9604
= 25 584
imp 9606 89
all 9607
imp 9608 89
spec 8156 267 8157
spec 8163 267 8164
mp 865 9611 1668
mp 9609 9610 9612
mp 9546 9613 1668
mp 755 9605 9614
mp 8969 1668 9615
intro 9616
* 6 762
s 9618
= 169 9619
imp 9620 89
all 9621
imp 9622 89
* 1 9619
+ 9624 17
= 127 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 9623 9630
imp 9631 89
subst 3684 5 267 1668 3692
* 861 795
s 9634
= 7 9635
imp 9636 89
all 9637
imp 9638 89
* 1 9635
+ 9640 5
= 1234 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9639 9646
imp 9647 89
* 1281 762
s 9649
= 7 9650
imp 9651 89
all 9652
imp 9653 89
* 1 9650
+ 9655 5
= 127 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9654 9661
imp 9662 89
= 634 9635
imp 9664 89
all 9665
imp 9666 89
+ 9640 127
= 1234 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9667 9673
imp 9674 89
* 1281 1234
s 9676
= 2897 9677
imp 9678 89
all 9679
imp 9680 89
* 1 9677
+ 9682 267
= 1496 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9681 9688
imp 9689 89
= 7 9677
imp 9691 89
all 9692
imp 9693 89
+ 9682 5
= 1496 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
imp 9694 9700
imp 9701 89
imp 9702 3788
imp 9690 9703
* 2312 1496
s 9705
= 169 9706
imp 9707 89
all 9708
imp 9709 89
* 1 9706
+ 9711 17
= 1894 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9710 9717
imp 9718 89
= 7 9706
imp 9720 89
all 9721
imp 9722 89
+ 9711 5
= 1894 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9723 9729
imp 9730 89
imp 9731 104
imp 9719 9732
all 9733
* 371 1894
s 9735
= 169 9736
imp 9737 89
all 9738
imp 9739 89
* 1 9736
+ 9741 17
= 2005 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9740 9747
imp 9748 89
= 7 9736
imp 9750 89
all 9751
imp 9752 89
+ 9741 5
= 2005 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9753 9759
imp 9760 89
imp 9761 104
imp 9749 9762
all 9763
all 9764
= 2115 534
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 532 9770
imp 9771 89
= 2115 689
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 688 9777
imp 9778 89
imp 9779 104
imp 9772 9780
all 9781
all 9782
all 9783
spec 702 795 1668
spec 9784 762 9785
spec 9765 267 9786
spec 9734 112 9787
spec 9704 1 9788
mp 9675 9789 1668
mp 9648 9790 1668
subst 9663 112 1 9791 1668
intro 9792
* 6 1234
s 9794
= 169 9795
imp 9796 89
all 9797
imp 9798 89
* 1 9795
+ 9800 17
= 1496 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9799 9806
imp 9807 89
= 1 584
refl 267
law 9810
subst 9809 267 5 9633 9811
subst 9808 5 267 9812 1668
mp 9648 9793 9813
subst 9632 267 5 9633 9814
mp 8969 1668 9815
intro 9816
mp 9546 9617 9817
intro 9818
dne 9819
intro 9820
intro 9821
gen 9822
gen 9823
mp 9318 9544 9824
intro 9825
intro 9826
mp 9340 1668 1668
intro 9828
intro 9829
mp 9342 1668 9830
intro 9831
dne 9832
mp 9340 9827 9833
intro 9834
mp 9336 1668 1668
intro 9836
intro 9837
mp 9342 1668 9838
intro 9839
dne 9840
mp 9336 9835 9841
intro 9842
mp 9343 9843 1668
mp 9543 1668 9844
intro 9845
gen 9846
mp 9345 9536 9847
intro 9848
dne 9849
mp 9321 1668 9850
intro 9851
gen 9852
mp 9297 9314 9853
intro 9854
dne 9855
mp 9295 1668 9856
intro 9857
gen 9858
mp 9208 9284 9859
intro 9860
dne 9861
intro 9862
= 25 168
imp 9864 89
all 9865
imp 9866 89
imp 186 108
imp 9867 9868
spec 124 193 9478
spec 9869 17 9870
spec 102 1 1668
mp 102 9871 9872
mp 495 9873 1668
mp 352 9863 9874
intro 9875
intro 9876
gen 9877
mp 9232 9283 9878
mp 9211 9219 9879
intro 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 736 9198 9887
intro 9888
+ 542 5
= 9890 267
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 688 9895
imp 9896 89
+ 542 17
= 9898 267
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 532 9903
imp 9904 89
= 737 9323
imp 9906 89
all 9907
imp 9908 89
* 9323 1
+ 9910 112
= 9911 584
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
= 7 9323
imp 9919 89
all 9920
imp 9921 89
+ 9910 5
= 9923 584
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
imp 9930 1625
imp 9918 9931
* 9350 1
+ 9933 17
= 9934 591
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9354 9939
imp 9940 89
= 7 9350
imp 9942 89
all 9943
imp 9944 89
+ 9933 5
= 9946 591
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 9945 9951
imp 9952 89
imp 9953 104
imp 9941 9954
all 9955
= 659 762
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 658 9961
imp 9962 89
= 377 762
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 375 9968
imp 9969 89
imp 9970 104
imp 9963 9971
all 9972
all 9973
spec 678 127 1668
spec 9974 252 9975
spec 9956 5 9976
spec 9932 1 9977
+ 9328 5
= 584 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9922 9984
imp 9985 89
imp 9986 9930
* 586 1
+ 9988 5
= 9989 591
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 590 9994
imp 9995 89
imp 600 9996
all 9997
= 762 259
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 257 10003
imp 10004 89
= 391 762
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 257 10010
imp 10011 89
imp 10005 10012
all 10013
all 10014
spec 683 127 1668
spec 10015 112 10016
spec 9998 17 10017
spec 9987 5 10018
mp 541 10019 1668
mp 9905 9978 10020
spec 9987 1 10018
mp 696 10022 1668
mp 9897 10021 10023
intro 10024
intro 10025
gen 10026
gen 10027
gen 10028
gen 10029
gen 10030
mp 703 9889 10031
intro 10032
mp 257 1668 1668
intro 10034
intro 10035
mp 265 1668 10036
intro 10037
dne 10038
mp 257 1668 10039
mp 263 1668 1668
intro 10041
intro 10042
mp 265 1668 10043
intro 10044
dne 10045
spec 9900 1 1668
* 500 5
+ 10048 17
= 10049 1
subst 3546 127 259 1668 3548
= 10049 42
= 542 533
spec 66 253 1668
spec 10053 1 10054
refl 391
law 10056
subst 10052 390 258 10055 10057
subst 10050 259 127 10051 10058
mp 392 10047 10059
intro 10060
mp 9902 1668 10061
intro 10062
gen 10063
mp 262 10046 10064
intro 10065
dne 10066
mp 395 10040 10067
intro 10068
intro 10069
gen 10070
gen 10071
gen 10072
gen 10073
mp 684 10033 10074
intro 10075
imp 645 89
all 10077
+ 640 17
= 641 10079
+ 1 127
= 10081 6241
= 127 112
imp 10082 10083
= 6220 13
= 267 5
imp 10085 10086
all 10087
spec 46 112 1668
spec 10088 17 10089
spec 10084 640 10090
+ 6865 127
= 10092 1
= 584 1
* 635 1
+ 10095 112
+ 6865 112
= 10096 10097
imp 352 1625
imp 121 10099
spec 214 5 1668
spec 10100 1 10101
= 737 635
imp 10103 89
all 10104
imp 10105 89
= 634 861
imp 10107 89
all 10108
imp 10109 89
+ 1016 112
= 10111 584
+ 10095 127
= 10113 584
imp 10114 204
imp 10112 10115
imp 10110 10116
= 2897 1281
imp 10118 89
all 10119
imp 10120 89
+ 1169 127
= 10122 591
* 861 1
+ 10124 267
= 10125 591
imp 10126 204
imp 10123 10127
imp 10121 10128
all 10129
= 4903 2312
imp 10131 89
all 10132
imp 10133 89
+ 1282 267
= 10135 762
* 1281 1
+ 10137 17
= 10138 762
imp 10139 204
imp 10136 10140
imp 10134 10141
all 10142
all 10143
= 634 2372
imp 10145 89
all 10146
imp 10147 89
+ 2313 112
= 10149 795
* 2312 1
+ 10151 17
= 10152 795
imp 10153 204
imp 10150 10154
imp 10148 10155
all 10156
all 10157
all 10158
= 641 1234
= 644 1234
imp 10161 204
imp 10160 10162
imp 639 10163
all 10164
all 10165
all 10166
all 10167
spec 653 267 1668
spec 10168 127 10169
spec 10159 17 10170
spec 10144 112 10171
spec 10130 1 10172
spec 10117 5 10173
mp 10106 10174 1668
mp 645 10175 1668
mp 642 10176 1668
mp 108 10102 10177
= 2897 861
imp 10179 89
all 10180
imp 10181 89
= 10092 584
= 10096 584
imp 10184 352
imp 10183 10185
imp 10182 10186
= 4903 1281
imp 10188 89
all 10189
imp 10190 89
+ 1169 267
= 10192 591
+ 10124 127
= 10194 591
imp 10195 204
imp 10193 10196
imp 10191 10197
all 10198
= 4961 2312
imp 10200 89
all 10201
imp 10202 89
+ 1282 584
= 10204 762
imp 10205 10140
imp 10203 10206
all 10207
all 10208
spec 10159 112 10170
spec 10209 17 10210
spec 10199 5 10211
spec 10187 1 10212
mp 639 10213 1668
mp 642 10214 1668
mp 645 10215 1668
mp 204 10178 10216
subst 3684 5 1 10217 3692
subst 1662 1 5 10218 2654
refl 10079
law 10220
subst 10098 5 1 10219 10221
= 1 10111
refl 644
law 10224
subst 10223 644 267 1668 10225
subst 10094 644 10079 10222 10226
subst 10093 267 10079 10227 1668
mp 10080 10091 10228
mp 6740 1668 10229
intro 10230
gen 10231
mp 10078 1668 10232
intro 10233
dne 10234
mp 37 1668 10235
intro 10236
gen 10237
mp 662 1668 10238
intro 10239
dne 10240
intro 10241
mp 670 1668 1668
intro 10243
intro 10244
mp 672 1668 10245
intro 10246
dne 10247
mp 670 10242 10248
intro 10249
mp 375 1668 1668
intro 10251
intro 10252
mp 672 1668 10253
intro 10254
dne 10255
mp 375 10250 10256
intro 10257
mp 673 10258 1668
intro 10259
mp 663 1668 1668
intro 10261
intro 10262
mp 665 1668 10263
intro 10264
dne 10265
mp 663 10260 10266
intro 10267
mp 658 1668 1668
intro 10269
intro 10270
mp 665 1668 10271
intro 10272
dne 10273
mp 658 10268 10274
intro 10275
mp 666 10276 1668
intro 10277
intro 10278
gen 10279
gen 10280
gen 10281
gen 10282
mp 679 10076 10283
intro 10284
s 10092
+ 10286 1
= 10287 10092
imp 10288 89
all 10289
imp 10290 89
spec 181 641 1668
+ 10111 1
= 10293 10092
imp 10294 89
all 10295
imp 10296 89
= 10287 10111
imp 10298 89
all 10299
imp 10300 89
+ 7232 267
s 10302
+ 10303 1
* 861 17
+ 10305 127
= 10304 10306
imp 10307 89
all 10308
imp 10309 89
+ 10306 1
= 10311 5
imp 10312 89
all 10313
imp 10314 89
= 10304 5
imp 10316 89
all 10317
imp 10318 89
imp 10315 10319
imp 10310 10320
* 1281 127
+ 10322 584
s 10323
+ 10324 1
= 10325 17
imp 10326 89
all 10327
imp 10328 89
= 10325 5
imp 10330 89
all 10331
imp 10332 89
imp 108 10333
imp 10329 10334
all 10335
s 641
spec 125 10337 1668
spec 10336 644 10338
spec 10321 641 10339
+ 6865 635
+ 10341 1
= 10342 10111
imp 10343 89
all 10344
imp 10345 89
= 10287 10341
imp 10347 89
all 10348
imp 10349 89
+ 7232 861
= 10304 10351
imp 10352 89
all 10353
imp 10354 89
+ 10351 1
= 10356 5
imp 10357 89
all 10358
imp 10359 89
imp 10360 10319
imp 10355 10361
+ 640 633
spec 10336 10363 10338
spec 10362 644 10364
+ 6865 633
+ 10366 1
= 10367 10341
imp 10368 89
all 10369
imp 10370 89
= 10287 10366
imp 10372 89
all 10373
imp 10374 89
+ 7232 635
= 10304 10376
imp 10377 89
all 10378
imp 10379 89
+ 10376 1
= 10381 5
imp 10382 89
all 10383
imp 10384 89
imp 10385 10319
imp 10380 10386
+ 640 371
spec 10336 10388 10338
spec 10387 10363 10389
= 10337 10388
= 10286 1
imp 10392 10319
spec 110 10337 1668
spec 10393 10388 10394
= 1 10366
addS 640 112
law 10397
refl 10388
law 10399
subst 10396 10388 10337 10398 10400
mp 10391 10395 10401
mp 10375 10390 10402
+ 6865 1
= 10404 6865
imp 10405 89
all 10406
imp 10407 89
+ 7232 1
= 10409 7232
imp 10410 89
all 10411
imp 10412 89
= 2897 5
imp 10414 89
all 10415
imp 10416 89
+ 7232 5
= 10381 10418
imp 10419 89
all 10420
imp 10421 89
imp 10417 10422
imp 10413 10423
+ 10322 1
= 10425 10322
imp 10426 89
all 10427
imp 10428 89
+ 10322 17
+ 10430 1
+ 10322 5
= 10431 10432
imp 10433 89
all 10434
imp 10435 89
imp 108 10436
imp 10429 10437
all 10438
+ 8334 1
= 10440 112
imp 10441 89
all 10442
imp 10443 89
+ 8334 17
+ 10445 1
= 10446 135
imp 10447 89
all 10448
imp 10449 89
imp 108 10450
imp 10444 10451
all 10452
all 10453
spec 144 640 1668
spec 10454 640 10455
spec 10439 371 10456
spec 10424 633 10457
spec 92 640 1668
mp 10408 10458 10459
mp 639 10460 1668
mp 10371 10403 10461
mp 10350 10365 10462
+ 1016 1
= 10464 10111
imp 10465 89
all 10466
imp 10467 89
= 10342 1016
imp 10469 89
all 10470
imp 10471 89
= 10356 10305
imp 10473 89
all 10474
imp 10475 89
+ 10305 1
= 10477 5
imp 10478 89
all 10479
imp 10480 89
imp 10481 10360
imp 10476 10482
+ 10322 1281
+ 10484 1
= 10485 17
imp 10486 89
all 10487
imp 10488 89
= 10485 5
imp 10490 89
all 10491
imp 10492 89
imp 108 10493
imp 10489 10494
all 10495
spec 125 10363 1668
spec 10496 643 10497
spec 10483 644 10498
* 635 168
+ 10500 1
= 10501 1016
imp 10502 89
all 10503
imp 10504 89
= 10342 10500
imp 10506 89
all 10507
imp 10508 89
* 861 371
= 10356 10510
imp 10511 89
all 10512
imp 10513 89
+ 10510 1
= 10515 5
imp 10516 89
all 10517
imp 10518 89
imp 10519 10360
imp 10514 10520
* 633 6
spec 10496 10522 10497
spec 10521 643 10523
= 10363 10522
= 10341 1
imp 10526 10360
spec 110 10363 1668
spec 10527 10522 10528
= 1 10500
mulS 633 5
law 10531
refl 10522
law 10533
subst 10530 10522 10363 10532 10534
mp 10525 10529 10535
mp 10509 10524 10536
= 10515 1169
imp 10538 89
all 10539
imp 10540 89
imp 7061 10541
imp 7231 10542
= 4961 1281
imp 10544 89
all 10545
imp 10546 89
* 1281 17
+ 10548 1
= 10549 1282
imp 10550 89
all 10551
imp 10552 89
imp 108 10553
imp 10547 10554
all 10555
= 8234 112
imp 10557 89
all 10558
imp 10559 89
* 2312 17
+ 10561 1
= 10562 148
imp 10563 89
all 10564
imp 10565 89
imp 108 10566
imp 10560 10567
all 10568
all 10569
spec 157 633 1668
spec 10570 633 10571
spec 10556 6 10572
spec 10543 1 10573
mp 7227 10574 7265
mp 186 10575 1668
mp 10505 10537 10576
mp 10472 10499 10577
= 644 644
spec 10466 17 1668
mp 10579 10580 10225
intro 10581
mp 10468 10578 10582
mp 10346 10463 10583
mp 10301 10340 10584
= 644 641
= 10111 1
imp 10587 10315
spec 110 644 1668
spec 10588 641 10589
= 1 10092
refl 641
law 10592
subst 10591 641 267 1668 10593
subst 10587 267 641 10594 1668
mp 10586 10590 10595
mp 10297 10585 10596
mp 10291 10292 10597
intro 10598
imp 204 89
spec 631 1 1668
spec 630 5 10601
mp 10600 10602 1668
mp 186 10599 10603
intro 10604
dne 10605
intro 10606
intro 10607
intro 10608
gen 10609
gen 10610
gen 10611
gen 10612
gen 10613
gen 10614
mp 654 10285 10615
intro 10616
imp 1662 89
spec 210 1 1668
spec 209 5 10619
imp 360 352
spec 206 5 1668
spec 10621 1 10622
mp 200 10623 1668
mp 204 10620 10624
imp 1625 121
spec 110 5 1668
spec 10626 1 10627
subst 1662 1 5 1668 2654
mp 104 10628 10629
mp 108 1668 10630
intro 10631
mp 10618 10625 10632
intro 10633
gen 10634
gen 10635
mp 632 10617 10636
intro 10637
+ 5 258
= 10639 127
spec 9473 258 1668
* 5 500
+ 17 10642
= 10643 1
= 25 42
spec 15 5 1668
spec 10645 258 10646
subst 10644 259 127 10051 10647
mp 10640 10641 10648
intro 10649
mp 9475 1668 10650
intro 10651
gen 10652
mp 262 10046 10653
intro 10654
dne 10655
intro 10656
gen 10657
gen 10658
gen 10659
gen 10660
mp 629 10638 10661
intro 10662
= 7 127
imp 10664 89
all 10665
imp 10666 89
* 6 267
s 10668
* 10669 1
* 9323 17
s 10671
= 10670 10672
imp 10673 89
all 10674
imp 10675 89
imp 10667 10676
all 10677
imp 10678 89
all 10679
imp 204 440
imp 317 10681
all 10682
* 6 584
s 10684
* 10685 1
* 7935 17
s 10687
= 10686 10688
imp 10689 89
all 10690
imp 10691 89
imp 495 10692
all 10693
imp 10694 89
all 10695
imp 10696 89
imp 10683 10697
imp 432 10698
spec 514 17 1668
spec 10699 5 10700
mp 565 10701 1668
mp 572 10702 1668
+ 9328 112
= 5 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 9909 10709
imp 10710 89
imp 771 8969
imp 755 10712
all 10713
all 10714
imp 10715 89
imp 10711 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
s 10048
* 499 267
+ 10723 17
* 10722 10724
+ 267 10725
= 10726 534
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 532 10731
imp 10732 89
* 9350 112
s 10734
* 9349 591
+ 10736 127
* 10735 10737
+ 591 10738
= 10739 593
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 590 10744
imp 10745 89
imp 600 10746
imp 583 10747
all 10748
all 10749
imp 10750 89
imp 10733 10751
imp 10752 89
s 390
* 252 127
+ 10755 5
* 10754 10756
+ 127 10757
spec 10719 10758 1668
= 25 499
imp 10760 89
all 10761
imp 10762 89
imp 121 8162
spec 175 5 1668
spec 10764 252 10765
= 128 499
imp 10767 89
all 10768
imp 10769 89
imp 3783 121
imp 4036 10771
imp 108 707
imp 1314 10773
all 10774
spec 125 5 1668
spec 10775 112 10776
spec 10772 252 10777
mp 3779 10778 1668
+ 7833 1
= 10780 499
imp 10781 89
all 10782
imp 10783 89
= 128 7833
imp 10785 89
all 10786
imp 10787 89
* 51 267
= 1329 10789
imp 10790 89
all 10791
imp 10792 89
+ 10789 1
= 10794 5
imp 10795 89
all 10796
imp 10797 89
imp 10798 3783
imp 10793 10799
imp 108 8766
imp 3848 10801
all 10802
spec 125 112 1668
spec 10803 7359 10804
spec 10800 252 10805
= 112 7359
imp 3788 3783
spec 110 112 1668
spec 10808 7359 10809
= 1 7833
spec 56 112 1668
refl 7359
law 10813
subst 10811 7359 112 10812 10814
mp 10807 10810 10815
mp 10788 10806 10816
= 128 127
imp 10818 89
all 10819
imp 10820 89
= 304 371
imp 10822 89
all 10823
imp 10824 89
= 304 633
imp 10826 89
all 10827
imp 10828 89
= 10794 640
imp 10830 89
all 10831
imp 10832 89
imp 3783 10833
imp 10829 10834
= 304 635
imp 10836 89
all 10837
imp 10838 89
+ 2240 1
= 10840 1016
imp 10841 89
all 10842
imp 10843 89
imp 108 10844
imp 10839 10845
all 10846
= 10840 148
imp 10848 89
all 10849
imp 10850 89
imp 108 10851
imp 565 10852
all 10853
all 10854
spec 157 51 1668
spec 10855 168 10856
spec 10847 112 10857
spec 10835 112 10858
spec 308 17 1668
mp 10825 10859 10860
spec 92 112 1668
mp 10821 10861 10862
mp 10784 10817 10863
mp 10770 10779 10864
mp 10763 10766 10865
mp 532 1668 10866
* 1 10756
+ 10868 127
* 10869 253
+ 10870 5
= 10758 10871
spec 10728 10869 1668
s 542
* 10874 10724
+ 267 10875
* 1 10724
+ 10877 267
* 10878 500
+ 10879 17
= 10876 10880
s 9910
* 9322 584
+ 10883 5
* 10882 10884
+ 584 10885
* 1 10884
+ 10887 584
* 10888 9323
+ 10889 5
= 10886 10890
all 10891
s 9933
* 9349 17
+ 10894 5
* 10893 10895
+ 17 10896
* 1 10895
+ 10898 17
* 10899 9350
+ 10900 5
= 10897 10901
all 10902
all 10903
spec 527 252 1668
spec 10904 127 10905
spec 10892 5 10906
spec 10881 1 10907
mp 10872 10873 10908
intro 10909
mp 10730 10867 10910
intro 10911
mp 10733 1668 10912
= 9988 10738
imp 10914 89
all 10915
imp 10916 89
* 8496 1
= 10918 5
imp 10919 89
all 10920
imp 10921 89
+ 762 5
= 10923 8533
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 8532 10928
imp 10929 89
imp 10922 10930
imp 8540 10931
+ 10883 112
* 10672 10933
= 169 8542
imp 10935 89
all 10936
imp 10937 89
+ 8547 17
= 795 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
* 8542 1
= 10947 5
imp 10948 89
all 10949
imp 10950 89
+ 795 5
= 10952 10939
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10938 10957
imp 10958 89
imp 10951 10959
imp 10946 10960
all 10961
= 169 9090
imp 10963 89
all 10964
imp 10965 89
+ 9095 17
= 1234 10967
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 10966 10972
imp 10973 89
* 9090 1
= 10975 5
imp 10976 89
all 10977
imp 10978 89
+ 1234 5
= 10980 10967
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10966 10985
imp 10986 89
imp 10979 10987
imp 10974 10988
all 10989
all 10990
= 1496 534
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 532 10996
imp 10997 89
+ 1496 5
= 10999 534
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 532 11004
imp 11005 89
imp 546 11006
imp 10998 11007
all 11008
all 11009
all 11010
spec 560 584 1668
spec 11011 267 11012
spec 10991 5 11013
spec 10962 1 11014
spec 10932 10934 11015
mp 600 11016 1668
= 9988 10735
imp 11018 89
all 11019
imp 11020 89
* 861 591
s 11022
* 11023 127
s 11024
= 10918 11025
imp 11026 89
all 11027
imp 11028 89
* 11025 5
= 10918 11030
imp 11031 89
all 11032
imp 11033 89
imp 11029 11034
= 10947 17
imp 11036 89
all 11037
imp 11038 89
= 10947 69
imp 11040 89
all 11041
imp 11042 89
imp 11039 11043
all 11044
spec 337 10669 1668
spec 11045 10672 11046
spec 11035 10933 11047
= 7 584
imp 11049 89
all 11050
imp 11051 89
* 6 591
s 11053
* 11054 1
= 11055 11025
imp 11056 89
all 11057
imp 11058 89
imp 11052 11059
spec 11060 5 1668
mp 583 11061 1668
mp 11021 11048 11062
mp 10917 11017 11063
intro 11064
intro 11065
gen 11066
gen 11067
mp 10750 10913 11068
intro 11069
mp 10753 10759 11070
intro 11071
mp 10721 1668 11072
intro 11073
gen 11074
mp 10680 10703 11075
intro 11076
dne 11077
intro 11078
intro 11079
intro 11080
gen 11081
gen 11082
gen 11083
gen 11084
mp 624 10663 11085
intro 11086
mp 532 1668 1668
intro 11088
intro 11089
mp 540 1668 11090
intro 11091
dne 11092
mp 532 1668 11093
mp 538 1668 1668
intro 11095
intro 11096
mp 540 1668 11097
intro 11098
dne 11099
+ 584 17
= 11101 10704
imp 11102 89
all 11103
imp 11104 89
= 9910 17
imp 11106 89
all 11107
+ 591 112
+ 9355 127
= 11109 11110
imp 11111 89
all 11112
imp 11113 89
* 8 9323
+ 11115 112
= 11101 11116
spec 11112 8 1668
* 18 9350
+ 11119 127
= 6241 11120
* 5 9323
+ 11122 112
= 1 591
refl 584
law 11125
subst 11124 584 11123 1668 11126
* 17 9350
+ 11128 127
+ 11129 1
= 11130 11120
* 9350 5
= 1 11132
refl 9910
law 11134
subst 11133 9910 17 1668 11135
subst 6743 17 9910 11136 6751
+ 11129 11132
= 11138 1
* 1 5362
* 5 5362
+ 268 112
+ 11141 11142
+ 5 11143
+ 2400 11144
+ 11140 11145
+ 1 11146
= 1 11120
= 11120 1
+ 11141 268
+ 5 11150
+ 2400 11151
+ 11140 11152
+ 1 11153
+ 11154 112
* 267 584
* 5 11156
* 17 11156
+ 11158 6741
+ 17 11159
+ 922 11160
+ 11157 11161
+ 5 11162
+ 11163 127
= 11164 1
+ 11153 112
+ 1 11166
+ 11162 127
+ 5 11168
= 11169 8
= 11168 1
+ 11152 112
+ 11140 11172
+ 11161 127
+ 11157 11174
+ 11157 1
= 11175 11176
= 11174 1
+ 11151 112
+ 2400 11179
+ 11160 127
+ 922 11181
+ 922 1
= 11182 11183
= 11181 1
+ 11150 112
+ 5 11186
+ 11159 127
+ 17 11188
= 11189 25
+ 11159 1
+ 6741 1
+ 11158 11192
= 11191 11193
* 584 591
* 112 11195
+ 11196 5
+ 11197 1
+ 11196 8
= 11198 11199
all 11200
spec 23 11141 1668
spec 11201 268 11202
spec 11194 112 11203
refl 11187
law 11205
subst 11190 11186 11143 11204 11206
+ 11160 1
+ 17 11191
= 11208 11209
+ 112 8
= 159 11211
all 11212
spec 23 5 1668
spec 11213 11150 11214
spec 11210 112 11215
subst 11185 11187 11144 11207 11216
refl 11180
law 11218
subst 11184 11179 11144 11217 11219
+ 11161 1
+ 922 11208
= 11221 11222
+ 4729 5
+ 11224 1
+ 4729 8
= 11225 11226
all 11227
spec 23 2400 1668
spec 11228 11151 11229
spec 11223 112 11230
subst 11178 11180 11145 11220 11231
refl 11173
law 11233
subst 11177 11172 11145 11232 11234
+ 11162 1
+ 11157 11221
= 11236 11237
* 17 11195
+ 11239 5
+ 11240 1
+ 11239 8
= 11241 11242
all 11243
spec 23 11140 1668
spec 11244 11152 11245
spec 11238 112 11246
subst 11171 11173 11146 11235 11247
refl 11167
law 11249
subst 11170 11166 11146 11248 11250
+ 11163 1
+ 5 11236
= 11252 11253
spec 23 1 1668
spec 22 11153 11255
spec 11254 112 11256
subst 11165 11167 11147 11251 11257
= 11120 10081
= 11119 1
+ 5362 267
+ 51 11261
* 13 11262
+ 5 17
+ 11156 584
+ 51 11265
* 11264 11266
= 11267 1
+ 11140 2400
+ 1 11269
+ 11270 11151
+ 11157 922
+ 5 11272
+ 11273 11160
= 11274 1
+ 11269 11151
+ 1 11276
+ 11272 11160
+ 5 11278
= 11279 8
+ 11272 1
+ 11157 11183
= 11281 11282
spec 11244 2400 11245
spec 11283 11151 11284
refl 11277
law 11286
subst 11280 11276 11153 11285 11287
+ 11273 1
+ 5 11281
= 11289 11290
spec 22 11269 11255
spec 11291 11151 11292
subst 11275 11277 11154 11288 11293
* 1 11262
* 5 11262
+ 11295 11296
* 5 11266
* 17 11266
+ 11298 11299
= 11300 1
+ 11270 11296
+ 11273 11299
= 11303 11289
= 11299 1
* 5 51
* 5 11261
+ 11306 11307
* 17 51
* 17 11265
+ 11309 11310
= 11311 1
+ 5 11307
+ 17 11310
= 11314 25
+ 11156 1
* 17 11316
+ 11158 70
= 11317 11318
* 112 8
+ 148 326
= 11320 11321
all 11322
spec 74 5 1668
spec 11323 5362 11324
spec 11319 267 11325
refl 11313
law 11327
subst 11315 11307 11150 11326 11328
+ 1 11310
= 11311 11330
refl 11308
law 11332
subst 11331 11306 5 5977 11333
subst 11312 11313 11151 11329 11334
* 17 304
+ 11309 70
= 11336 11337
spec 11323 51 11324
spec 11338 11261 11339
subst 11305 11308 11151 11335 11340
refl 11302
law 11342
subst 11304 11296 11151 11341 11343
+ 1 11299
= 11300 11345
= 11298 1
* 1 11261
+ 52 11348
* 5 11265
+ 11306 11350
= 11351 1
+ 1 11348
+ 5 11350
= 11354 8
* 5 11316
+ 11157 59
= 11356 11357
spec 74 1 1668
spec 73 5362 11359
spec 11358 267 11360
refl 11353
law 11362
subst 11355 11348 11269 11361 11363
+ 1 11350
= 11351 11365
spec 53 1 1668
refl 11349
law 11368
subst 11366 52 1 11367 11369
subst 11352 11353 11270 11364 11370
* 5 304
+ 11306 59
= 11372 11373
spec 73 51 11359
spec 11374 11261 11375
subst 11347 11349 11270 11371 11376
refl 11297
law 11378
subst 11346 11295 11270 11377 11379
subst 11301 11302 11271 11344 11380
* 11264 1
+ 59 70
= 11382 11383
spec 80 1 1668
spec 79 5 11385
spec 11384 11262 11386
subst 11268 11297 11271 11381 11387
subst 11268 11271 11154 11294 11388
* 13 9323
* 11264 9350
= 11391 11382
= 9350 1
+ 11261 51
+ 11265 51
= 11395 1
+ 51 267
+ 5362 11397
+ 11156 304
+ 51 11316
= 11399 11400
+ 11195 8
+ 11195 1
+ 5 11403
= 11402 11404
all 11405
spec 34 5362 1668
spec 11406 51 11407
spec 11401 267 11408
+ 5362 6284
+ 584 51
+ 11156 11411
= 11412 11316
+ 1 584
= 1488 11414
spec 15 267 1668
spec 11415 51 11416
refl 11410
law 11418
subst 11413 6284 11397 11417 11419
+ 11265 1
+ 11156 1488
= 11421 11422
+ 11195 5
+ 11424 1
= 11425 11402
all 11426
spec 23 5362 1668
spec 11427 267 11428
spec 11423 51 11429
subst 11396 11410 11398 11420 11430
subst 11396 11398 11262 11409 11431
s 11261
= 1 11395
+ 11261 0
s 11435
+ 11265 0
s 11437
= 11438 193
add0 11261
law 11440
refl 11436
law 11442
subst 11439 11435 11261 11441 11443
addS 11261 0
law 11445
subst 11396 11436 11433 11444 11446
refl 11394
law 11448
subst 11434 11394 11433 11447 11449
= 9350 193
= 9349 1
* 6270 267
* 11397 584
= 11454 1
+ 267 5362
spec 11415 5362 11416
+ 10789 5362
* 51 584
+ 11459 11156
+ 1 11156
= 11460 11461
spec 56 267 1668
refl 11458
law 11464
subst 11462 10789 267 11463 11465
* 11397 1
+ 55 1268
= 11467 11468
+ 51 5
* 11470 1
+ 55 59
= 11471 11472
all 11473
spec 80 51 1668
spec 11474 127 11475
spec 11469 267 11476
subst 11455 11458 11456 11466 11477
subst 11455 11456 11261 11457 11478
= 9349 2925
= 635 1
= 1 6284
= 6284 1
+ 127 0
s 11484
= 5902 193
add0 127
law 11487
refl 11485
law 11489
subst 11486 11484 127 11488 11490
addS 127 0
law 11492
subst 11483 11485 633 11491 11493
refl 6282
law 11495
subst 11482 6282 633 11494 11496
subst 11481 6282 6270 6287 11497
refl 9322
law 11499
subst 11480 633 6270 11498 11500
subst 11452 11453 11261 11479 11501
refl 9323
law 11503
subst 11451 9322 11261 11502 11504
subst 11393 11433 11394 11450 11505
subst 11393 11394 11262 11432 11506
refl 11390
law 11508
subst 11392 9323 11262 11507 11509
= 11119 9355
spec 10645 1 10646
refl 11115
law 11513
subst 11511 8 13 11512 11514
subst 11260 11390 11263 11510 11515
subst 11260 11263 11154 11389 11516
refl 11116
law 11518
subst 11259 11115 11154 11517 11519
subst 11149 11155 11147 11258 11520
subst 11148 11116 11147 11521 11519
+ 11144 11270
+ 6741 127
+ 11158 11524
+ 17 11525
+ 11526 11273
= 11527 1
+ 2400 11143
+ 11140 11529
+ 1 11530
+ 5 11531
+ 922 11525
+ 11157 11533
+ 5 11534
+ 17 11535
= 11536 1
+ 5 11530
+ 1 11538
+ 17 11534
+ 5 11540
= 11541 8
= 11540 1
+ 5 11529
+ 11140 11544
+ 17 11533
+ 11157 11546
= 11547 11176
+ 17 11183
+ 922 25
= 11549 11550
+ 5 113
= 11211 11552
all 11553
spec 34 5 1668
spec 11554 2400 11555
spec 11551 11143 11556
refl 11545
law 11558
subst 11548 11544 11145 11557 11559
+ 17 11176
+ 11157 25
= 11561 11562
spec 11554 11140 11555
spec 11563 11529 11564
subst 11543 11545 11146 11560 11565
refl 11539
law 11567
subst 11542 11538 11146 11566 11568
spec 11554 1 11555
spec 32 11530 11570
subst 11537 11539 11147 11569 11571
+ 11143 11270
+ 5 11573
+ 11525 11273
+ 17 11575
= 11576 25
= 11575 1
+ 2400 11142
+ 11140 11579
+ 1 11580
+ 11141 11581
+ 922 11524
+ 11157 11583
+ 5 11584
+ 11158 11585
= 11586 1
+ 11141 11580
+ 1 11588
+ 11158 11584
+ 5 11590
= 11591 8
= 11590 1
+ 11141 11579
+ 11140 11594
+ 11158 11583
+ 11157 11596
= 11597 11176
+ 11158 11183
+ 11158 1
+ 922 11600
= 11599 11601
+ 11196 1
+ 5 11603
= 11199 11604
all 11605
spec 34 11141 1668
spec 11606 2400 11607
spec 11602 11142 11608
refl 11595
law 11610
subst 11598 11594 11529 11609 11611
+ 11158 11176
+ 11157 11600
= 11613 11614
spec 11606 11140 11607
spec 11615 11579 11616
subst 11593 11595 11530 11612 11617
refl 11589
law 11619
subst 11592 11588 11530 11618 11620
+ 11158 8
+ 5 11600
= 11622 11623
spec 11606 1 11607
spec 11624 11580 11625
subst 11587 11589 11531 11621 11626
+ 11142 11270
+ 11141 11628
+ 11524 11273
+ 11158 11630
= 11631 11600
= 11630 1
+ 2400 112
+ 11140 11634
+ 1 11635
+ 268 11636
+ 922 127
+ 11157 11638
+ 5 11639
+ 6741 11640
= 11641 1
+ 268 11635
+ 1 11643
+ 6741 11639
+ 5 11645
= 11646 8
= 11645 1
+ 268 11634
+ 11140 11649
+ 6741 11638
+ 11157 11651
= 11652 11176
+ 6741 11183
+ 922 11192
= 11654 11655
+ 7555 8
+ 7555 1
+ 5 11658
= 11657 11659
all 11660
spec 34 268 1668
spec 11661 2400 11662
spec 11656 112 11663
refl 11650
law 11665
subst 11653 11649 11579 11664 11666
+ 6741 11176
+ 11157 11192
= 11668 11669
spec 11661 11140 11662
spec 11670 11634 11671
subst 11648 11650 11580 11667 11672
refl 11644
law 11674
subst 11647 11643 11580 11673 11675
+ 6741 8
+ 5 11192
= 11677 11678
spec 11661 1 11662
spec 11679 11635 11680
subst 11642 11644 11581 11676 11681
+ 112 11270
+ 268 11683
+ 127 11273
+ 6741 11685
= 11686 11192
= 11685 1
+ 112 11269
+ 1 11689
+ 127 11272
+ 5 11691
= 11692 8
= 11691 1
+ 112 2400
+ 11140 11695
+ 127 922
+ 11157 11697
= 11698 11176
= 128 10081
spec 15 112 1668
spec 11700 2400 11701
refl 11696
law 11703
subst 11699 11695 11634 11702 11704
+ 127 11176
+ 11157 128
= 11706 11707
+ 267 8
+ 5 1329
= 11709 11710
all 11711
spec 34 112 1668
spec 11712 11140 11713
spec 11708 2400 11714
subst 11694 11696 11635 11705 11715
refl 11690
law 11717
subst 11693 11689 11635 11716 11718
spec 11712 1 11713
spec 6277 11269 11720
subst 11688 11690 11636 11719 11721
refl 11684
law 11723
subst 11687 11683 11636 11722 11724
+ 11524 1
+ 6741 128
= 11726 11727
+ 7555 5
+ 11729 1
= 11730 11657
all 11731
spec 23 268 1668
spec 11732 112 11733
spec 11728 11270 11734
subst 11633 11684 11637 11725 11735
subst 11633 11637 11581 11682 11736
refl 11629
law 11738
subst 11632 11628 11581 11737 11739
+ 11525 1
+ 11158 11726
= 11741 11742
spec 11201 11142 11202
spec 11743 11270 11744
subst 11578 11629 11582 11740 11745
subst 11578 11582 11531 11627 11746
refl 11574
law 11748
subst 11577 11573 11531 11747 11749
+ 11526 1
+ 17 11741
= 11751 11752
spec 11213 11143 11214
spec 11753 11270 11754
subst 11528 11574 11532 11750 11755
subst 11528 11532 11147 11572 11756
+ 11144 9910
+ 11526 11132
= 11759 11751
= 11132 1
* 11262 1
* 11266 5
= 11763 1
* 11261 1
+ 55 11765
* 11265 5
+ 233 11767
= 11768 1
+ 1 11765
+ 5 11767
= 11771 8
= 11767 1
+ 5408 1268
* 11156 5
+ 11775 7478
= 11776 1
+ 11140 1268
+ 11157 7478
= 11779 11176
= 1539 2925
spec 66 267 1668
spec 11781 1 11782
refl 11778
law 11784
subst 11780 1268 2400 11783 11785
+ 1 7478
= 11776 11787
= 11775 1
* 127 2400
* 267 922
= 11791 1
* 1858 267
* 268 1
* 5 1268
= 11794 11795
spec 85 127 6151
spec 11796 267 11797
* 1413 267
* 5391 584
= 11800 2925
spec 3400 1 3401
refl 11799
law 11803
subst 11801 1413 1858 11802 11804
= 1 11800
spec 7482 1 7483
spec 5394 267 11807
subst 11806 11799 11790 11808 11804
subst 11792 11799 11793 11805 11809
subst 11792 11793 11140 11798 11810
* 267 7478
= 11812 1268
refl 5409
law 11814
subst 11813 1268 2400 11783 11815
* 11156 1
* 267 1539
= 11817 11818
spec 7482 267 7483
spec 11819 1 11820
subst 11789 5409 11790 11816 11821
subst 11789 11790 11140 11811 11822
refl 11774
law 11824
subst 11788 5408 11140 11823 11825
subst 11777 11778 11269 11786 11826
* 11265 1
+ 11817 1539
= 11828 11829
* 11424 1
* 11195 1
+ 11832 59
= 11831 11833
all 11834
spec 80 5362 1668
spec 11835 267 11836
spec 11830 1 11837
subst 11773 11774 11269 11827 11838
refl 11770
law 11840
subst 11772 11765 11269 11839 11841
+ 1 11767
= 11768 11843
spec 56 1 1668
refl 11766
law 11846
subst 11844 55 1 11845 11847
subst 11769 11770 11270 11842 11848
* 11266 1
+ 55 11828
= 11850 11851
spec 11474 11261 11475
spec 11852 1 11853
subst 11764 11766 11270 11849 11854
= 11132 64
subst 11856 9323 11262 11507 11135
subst 11761 11762 11270 11855 11857
refl 11758
law 11859
subst 11760 9910 11270 11858 11860
+ 1 11132
= 11138 11862
= 11129 1
= 11129 10081
= 11128 1
= 11128 70
refl 11122
law 11868
subst 11867 9323 11262 11507 11869
subst 11866 11296 11151 11341 11870
refl 11123
law 11872
subst 11865 11122 11151 11871 11873
subst 11864 11179 11144 11217 11874
+ 11123 9910
refl 11876
law 11877
subst 11863 11123 11144 11875 11878
subst 11139 11758 11523 11861 11879
subst 11139 11523 11147 11757 11880
subst 11139 11147 11116 11522 11881
subst 11131 9910 17 11137 11882
subst 11121 11123 584 11127 11883
mp 11117 11118 11884
intro 11885
mp 11114 1668 11886
intro 11887
gen 11888
mp 11108 1668 11889
intro 11890
dne 11891
mp 11105 1668 11892
intro 11893
gen 11894
mp 537 11100 11895
intro 11896
dne 11897
mp 551 11094 11898
intro 11899
intro 11900
intro 11901
gen 11902
gen 11903
gen 11904
gen 11905
gen 11906
mp 561 11087 11907
intro 11908
+ 5350 17
* 738 11910
+ 112 11911
= 11912 1
* 1 5368
* 1 2690
* 112 112
* 17 11916
* 1 11917
+ 17 2690
+ 5 11919
+ 11918 11920
+ 11915 11921
+ 11914 11922
+ 64 11923
* 5 11910
+ 11925 112
* 11926 633
+ 11927 17
= 1 11928
= 11928 1
+ 11918 11919
+ 11915 11931
+ 11914 11932
+ 64 11933
+ 11934 5
* 5 5352
* 127 127
* 112 11937
* 5 11938
+ 112 5358
+ 11939 11940
+ 5359 11941
+ 11936 11942
+ 2682 11943
+ 11944 17
= 11945 1
+ 11933 5
+ 64 11947
+ 11943 17
+ 2682 11949
+ 2682 1
= 11950 11951
= 11949 1
+ 11932 5
+ 11914 11954
+ 11942 17
+ 11936 11956
+ 11936 1
= 11957 11958
= 11956 1
+ 11931 5
+ 11915 11961
+ 11941 17
+ 5359 11963
+ 5359 1
= 11964 11965
= 11963 1
+ 11919 5
+ 11918 11968
+ 11940 17
+ 11939 11970
+ 11939 1
= 11971 11972
= 11970 1
+ 5 2690
+ 17 11975
+ 112 25
+ 17 113
= 11977 11978
spec 6278 5 6279
spec 11979 2690 11980
+ 2690 5
+ 17 11982
+ 5358 17
+ 112 11984
= 11985 113
+ 5358 1
+ 1 5358
= 11987 11988
spec 15 2690 1668
spec 11989 5 11990
refl 11983
law 11992
subst 11986 11982 11975 11991 11993
+ 11940 1
+ 112 11987
= 11995 11996
spec 6297 2690 6298
spec 11997 5 11998
subst 11974 11983 11976 11994 11999
subst 11974 11976 11920 11981 12000
refl 11969
law 12002
subst 11973 11968 11920 12001 12003
+ 11941 1
+ 11939 11995
= 12005 12006
* 267 267
* 127 12008
* 17 12009
+ 12010 5
+ 12011 1
+ 12010 8
= 12012 12013
all 12014
spec 23 11918 1668
spec 12015 11919 12016
spec 12007 5 12017
subst 11967 11969 11921 12004 12018
refl 11962
law 12020
subst 11966 11961 11921 12019 12021
+ 11942 1
+ 5359 12005
= 12023 12024
* 17 5362
+ 12026 5
+ 12027 1
+ 12026 8
= 12028 12029
all 12030
spec 23 11915 1668
spec 12031 11931 12032
spec 12025 5 12033
subst 11960 11962 11922 12022 12034
refl 11955
law 12036
subst 11959 11954 11922 12035 12037
+ 11943 1
+ 11936 12023
= 12039 12040
* 17 869
+ 12042 5
+ 12043 1
+ 12042 8
= 12044 12045
all 12046
spec 23 11914 1668
spec 12047 11932 12048
spec 12041 5 12049
subst 11953 11955 11923 12038 12050
refl 11948
law 12052
subst 11952 11947 11923 12051 12053
+ 11944 1
+ 2682 12039
= 12055 12056
+ 11982 1
+ 2690 8
= 12058 12059
all 12060
spec 23 64 1668
spec 12061 11933 12062
spec 12057 5 12063
subst 11946 11948 11924 12054 12064
= 11928 42
= 11927 1
+ 11915 17
+ 64 12068
* 12069 6214
+ 5359 112
+ 2682 12071
* 12072 6270
= 12073 1
+ 64 11914
+ 12075 11932
+ 2682 11936
+ 12077 1
+ 2682 11958
= 12078 12079
spec 12061 11914 12062
spec 12080 11932 12081
* 64 6214
* 12068 6214
+ 12083 12084
* 2682 6270
* 12071 6270
+ 12086 12087
= 12088 1
+ 12075 12084
+ 12077 12087
= 12091 12078
= 12087 1
+ 11915 11918
+ 12094 11919
+ 5359 11939
+ 12096 1
+ 5359 11972
= 12097 12098
spec 12031 11918 12032
spec 12099 11919 12100
* 11915 6214
* 17 6214
+ 12102 12103
* 5359 6270
* 112 6270
+ 12105 12106
= 12107 1
+ 12094 12103
+ 12096 12106
= 12110 12097
= 12106 1
+ 11309 2690
* 112 51
+ 12114 5358
= 12115 11988
spec 53 17 1668
refl 12113
law 12118
subst 12116 11309 17 12117 12119
* 112 304
+ 12114 326
= 12121 12122
* 127 8
+ 4749 1413
= 12124 12125
all 12126
spec 74 17 1668
spec 12127 51 12128
spec 12123 112 12129
subst 12112 12113 11919 12120 12130
refl 12109
law 12132
subst 12111 12103 11919 12131 12133
+ 1 12106
= 12107 12135
= 12105 1
* 11915 51
* 11915 112
+ 12138 12139
* 5359 51
* 5359 127
+ 12141 12142
= 12143 1
+ 11915 12139
+ 5359 12142
= 12146 11965
= 12142 1
* 2690 112
* 1 12149
* 5358 127
* 5 12151
= 12152 59
* 5358 1
* 112 1413
= 12154 12155
all 6162
spec 86 17 1668
spec 12157 112 12158
spec 12156 112 12159
refl 12150
law 12161
subst 12153 12149 11917 12160 12162
* 5359 1
* 5 12154
= 12164 12165
spec 85 2690 6151
spec 12166 112 12167
subst 12148 12150 11918 12163 12168
refl 12145
law 12170
subst 12147 12139 11918 12169 12171
+ 1 12142
= 12143 12173
spec 53 11915 1668
refl 12140
law 12176
subst 12174 12138 11915 12175 12177
subst 12144 12145 12094 12172 12178
* 5359 304
+ 12141 12164
= 12180 12181
* 12026 8
* 12026 5
* 12026 1
+ 12184 12185
= 12183 12186
all 12187
spec 74 11915 1668
spec 12188 51 12189
spec 12182 112 12190
subst 12137 12140 12094 12179 12191
refl 12104
law 12193
subst 12136 12102 12094 12192 12194
subst 12108 12109 12095 12134 12195
* 12071 1
+ 12164 326
= 12197 12198
* 12027 1
+ 12185 59
= 12200 12201
all 12202
spec 80 11915 1668
spec 12203 17 12204
spec 12199 6214 12205
subst 12093 12104 12095 12196 12206
subst 12093 12095 11932 12101 12207
refl 12090
law 12209
subst 12092 12084 11932 12208 12210
+ 1 12087
= 12088 12212
= 12086 1
* 64 51
* 64 112
+ 12215 12216
* 2682 51
* 2682 127
+ 12218 12219
= 12220 1
+ 64 12216
+ 2682 12219
= 12223 11951
* 2682 1
* 5 70
= 12225 12226
spec 85 5 6151
spec 12227 112 12228
refl 12222
law 12230
subst 12224 12216 11914 12229 12231
+ 1 12219
= 12220 12233
spec 53 64 1668
refl 12217
law 12236
subst 12234 12215 64 12235 12237
subst 12221 12222 12075 12232 12238
* 2682 304
+ 12218 12225
= 12240 12241
* 2690 8
* 2690 5
* 2690 1
+ 12244 12245
= 12243 12246
all 12247
spec 74 64 1668
spec 12248 51 12249
spec 12242 112 12250
subst 12214 12217 12075 12239 12251
refl 12085
law 12253
subst 12213 12083 12075 12252 12254
subst 12089 12090 12076 12211 12255
* 12072 1
+ 12225 12197
= 12257 12258
* 11982 1
+ 12245 59
= 12260 12261
all 12262
spec 80 64 1668
spec 12263 12068 12264
spec 12259 6214 12265
subst 12074 12085 12076 12256 12266
subst 12074 12076 11934 12082 12267
* 12069 371
* 12072 633
= 12270 12257
= 633 1
spec 11700 51 11701
= 1 6282
= 6282 1
= 11485 193
add0 112
law 12277
refl 6249
law 12279
subst 12276 5997 112 12278 12280
addS 112 0
law 12282
subst 12275 6249 371 12281 12283
refl 6245
law 12285
subst 12274 6245 371 12284 12286
subst 12272 6245 6214 12273 12287
refl 12269
law 12289
subst 12271 371 6214 12288 12290
* 1 633
= 11927 12292
= 11926 1
+ 64 11915
+ 12295 17
+ 2682 5359
+ 12297 1
+ 2682 11965
= 12298 12299
spec 12061 11915 12062
spec 12300 17 12301
= 11926 6241
= 11925 1
* 1 11975
* 5 25
+ 2682 59
= 12306 12307
spec 73 5 11359
spec 12308 2690 12309
= 11925 59
= 11910 1
= 11910 42
spec 5382 17 5383
refl 517
law 12315
subst 12313 421 2690 12314 12316
subst 12312 11982 11975 11991 12317
refl 520
law 12319
subst 12311 517 11975 12318 12320
subst 12304 12305 12295 12310 12321
refl 521
law 12323
subst 12303 520 12295 12322 12324
subst 12294 12296 12069 12302 12325
refl 522
law 12327
subst 12293 521 12069 12326 12328
subst 12067 12269 12070 12291 12329
subst 12067 12070 11934 12268 12330
refl 523
law 12332
subst 12066 522 11934 12331 12333
subst 11930 11935 11924 12065 12334
subst 11929 523 11924 12335 12333
+ 11918 11975
+ 11915 12337
+ 11914 12338
+ 64 12339
+ 17 12340
+ 17 5358
+ 11939 12342
+ 5359 12343
+ 11936 12344
+ 2682 12345
+ 112 12346
= 12347 1
+ 17 12339
+ 64 12349
+ 112 12345
+ 2682 12351
= 12352 11951
= 12351 1
+ 17 12338
+ 11914 12355
+ 112 12344
+ 11936 12357
= 12358 11958
= 12357 1
+ 17 12337
+ 11915 12361
+ 112 12343
+ 5359 12363
= 12364 11965
= 12363 1
+ 11918 11976
+ 112 12342
+ 11939 12368
= 12369 11972
refl 12367
law 12371
subst 12370 11976 11920 11981 12372
+ 112 11972
+ 11939 113
= 12374 12375
spec 6278 11918 6279
spec 12376 11975 12377
subst 12366 12367 11921 12373 12378
refl 12362
law 12380
subst 12365 12361 11921 12379 12381
+ 112 11965
+ 5359 113
= 12383 12384
spec 6278 11915 6279
spec 12385 12337 12386
subst 12360 12362 11922 12382 12387
refl 12356
law 12389
subst 12359 12355 11922 12388 12390
+ 112 11958
+ 11936 113
= 12392 12393
spec 6278 11914 6279
spec 12394 12338 12395
subst 12354 12356 11923 12391 12396
refl 12350
law 12398
subst 12353 12349 11923 12397 12399
+ 112 11951
+ 2682 113
= 12401 12402
spec 6278 64 6279
spec 12403 12339 12404
subst 12348 12350 11924 12400 12405
= 11912 113
= 11911 1
+ 1 1043
+ 51 12409
* 12410 11975
+ 5 2678
+ 51 12412
* 12413 12342
= 12414 1
+ 11914 12094
+ 64 12416
+ 11975 12417
+ 11936 12096
+ 2682 12419
+ 12342 12420
= 12421 1
+ 11918 2690
+ 11915 12423
+ 11914 12424
+ 64 12425
+ 5 12426
+ 11939 5358
+ 5359 12428
+ 11936 12429
+ 2682 12430
+ 17 12431
= 12432 1
+ 5 12425
+ 64 12434
+ 17 12430
+ 2682 12436
= 12437 11951
= 12436 1
+ 5 12424
+ 11914 12440
+ 17 12429
+ 11936 12442
= 12443 11958
= 12442 1
+ 5 12423
+ 11915 12446
+ 17 12428
+ 5359 12448
= 12449 11965
+ 17 11972
+ 11939 25
= 12451 12452
spec 11554 11918 11555
spec 12453 2690 12454
refl 12447
law 12456
subst 12450 12446 12337 12455 12457
+ 17 11965
+ 5359 25
= 12459 12460
spec 11554 11915 11555
spec 12461 12423 12462
subst 12445 12447 12338 12458 12463
refl 12441
law 12465
subst 12444 12440 12338 12464 12466
+ 17 11958
+ 11936 25
= 12468 12469
spec 11554 11914 11555
spec 12470 12424 12471
subst 12439 12441 12339 12467 12472
refl 12435
law 12474
subst 12438 12434 12339 12473 12475
+ 17 11951
+ 2682 25
= 12477 12478
spec 11554 64 11555
spec 12479 12425 12480
subst 12433 12435 12340 12476 12481
+ 2690 12417
+ 5 12483
+ 5358 12420
+ 17 12485
= 12486 25
= 12485 1
+ 2690 12416
+ 64 12489
+ 5358 12419
+ 2682 12491
= 12492 11951
= 12491 1
+ 2690 12094
+ 11914 12495
+ 5358 12096
+ 11936 12497
= 12498 11958
= 12497 1
+ 2690 11918
+ 11915 12501
+ 5358 11939
+ 5359 12503
= 12504 11965
spec 11989 11918 11990
refl 12502
law 12507
subst 12505 12501 12423 12506 12508
+ 5358 11965
+ 5359 11987
= 12510 12511
+ 5362 8
+ 5362 1
+ 5 12514
= 12513 12515
all 12516
spec 34 2690 1668
spec 12517 11915 12518
spec 12512 11918 12519
subst 12500 12502 12424 12509 12520
refl 12496
law 12522
subst 12499 12495 12424 12521 12523
+ 5358 11958
+ 11936 11987
= 12525 12526
spec 12517 11914 12518
spec 12527 12094 12528
subst 12494 12496 12425 12524 12529
refl 12490
law 12531
subst 12493 12489 12425 12530 12532
+ 5358 11951
+ 2682 11987
= 12534 12535
spec 12517 64 12518
spec 12536 12416 12537
subst 12488 12490 12426 12533 12538
refl 12484
law 12540
subst 12487 12483 12426 12539 12541
+ 12342 1
+ 17 11987
= 12543 12544
spec 11213 2690 11214
spec 12545 12417 12546
subst 12422 12484 12427 12542 12547
subst 12422 12427 12340 12482 12548
* 51 11975
* 12409 11975
+ 12550 12551
* 51 12342
* 12412 12342
+ 12553 12554
= 12555 1
+ 11975 12551
+ 12342 12554
= 12558 12543
= 12554 1
+ 11914 11918
+ 12295 12561
+ 11936 11939
+ 12297 12563
= 12564 1
+ 11915 12561
+ 64 12566
+ 5359 12563
+ 2682 12568
= 12569 11951
+ 5359 11958
+ 11936 11965
= 12571 12572
+ 12026 1
+ 5 12574
= 12029 12575
all 12576
spec 34 11915 1668
spec 12577 11914 12578
spec 12573 11918 12579
refl 12567
law 12581
subst 12570 12566 12416 12580 12582
spec 12300 12561 12301
subst 12565 12567 12417 12583 12584
* 1043 11975
+ 12305 12586
* 5 12342
* 2678 12342
+ 12588 12589
= 12590 1
+ 12295 12586
+ 12297 12589
= 12593 12298
= 12589 1
* 1043 5
* 1043 2690
+ 12596 12597
* 2678 17
* 2678 5358
+ 12599 12600
= 12601 1
+ 11914 12597
+ 11936 12600
= 12604 11958
= 12600 1
* 112 2690
* 1 12607
* 127 5358
* 5 12609
= 12610 59
= 12609 1
* 421 112
* 5350 127
= 12614 1858
refl 12613
law 12616
subst 12615 421 2690 12314 12617
= 1 12614
* 5350 1
* 127 326
= 12620 12621
spec 5395 17 5396
spec 12622 112 12623
subst 12619 12613 12607 12624 12617
subst 12612 12613 12149 12618 12625
subst 12612 12149 11917 12160 12626
refl 12608
law 12628
subst 12611 12607 11917 12627 12629
spec 6150 2690 6152
subst 12606 12608 11918 12630 12631
refl 12603
law 12633
subst 12605 12597 11918 12632 12634
+ 1 12600
= 12601 12636
= 12599 1
* 1 148
* 5 146
= 12640 59
refl 12639
law 12642
subst 12641 148 5368 5384 12643
spec 6150 5 6152
subst 12638 12639 11914 12644 12645
refl 12598
law 12647
subst 12637 12596 11914 12646 12648
subst 12602 12603 12561 12635 12649
* 2678 25
+ 12599 6148
= 12651 12652
* 2679 8
* 2679 5
* 2679 1
+ 12655 12656
= 12654 12657
all 12658
spec 74 1043 1668
spec 12659 5 12660
spec 12653 2690 12661
subst 12595 12598 12561 12650 12662
refl 12592
law 12664
subst 12594 12586 12561 12663 12665
+ 1 12589
= 12590 12667
refl 12587
law 12669
subst 12668 12305 12295 12310 12670
subst 12591 12592 12562 12666 12671
* 12412 1
+ 59 6148
= 12673 12674
spec 79 1043 11385
spec 12675 11975 12676
subst 12560 12587 12562 12672 12677
subst 12560 12562 12417 12585 12678
refl 12557
law 12680
subst 12559 12551 12417 12679 12681
+ 1 12554
= 12555 12683
= 12553 1
* 51 2690
+ 233 12686
* 51 5358
+ 2240 12688
= 12689 1
+ 5 12686
+ 17 12688
= 12692 25
spec 56 2690 1668
refl 12691
law 12695
subst 12693 12686 2690 12694 12696
+ 1 12688
= 12689 12698
spec 56 5 1668
refl 12687
law 12701
subst 12699 233 5 12700 12702
subst 12690 12691 11975 12697 12703
* 51 25
+ 2240 55
= 12705 12706
* 51 8
+ 233 55
= 12708 12709
all 12710
spec 74 51 1668
spec 12711 5 12712
spec 12707 2690 12713
subst 12685 12687 11975 12704 12714
refl 12552
law 12716
subst 12684 12550 11975 12715 12717
subst 12556 12557 12418 12682 12718
* 12413 1
+ 55 12673
= 12720 12721
spec 11474 12409 11475
spec 12722 11975 12723
subst 12415 12552 12418 12719 12724
subst 12415 12418 12340 12549 12725
* 12410 517
* 12413 11910
= 12728 12720
refl 12727
law 12730
subst 12729 517 11975 12318 12731
* 1 11910
= 11911 12733
= 738 1
+ 12409 51
+ 12412 51
= 12737 1
+ 51 1043
+ 1 12739
+ 5 304
+ 51 8
= 12741 12742
spec 34 1 1668
spec 33 51 12744
spec 12743 1043 12745
+ 1043 51
+ 1 12747
+ 2678 51
+ 5 12749
= 12750 8
+ 2678 1
+ 1 2678
= 12752 12753
spec 15 1043 1668
spec 12754 51 12755
refl 12748
law 12757
subst 12751 12747 12739 12756 12758
+ 12412 1
+ 5 12752
= 12760 12761
spec 22 1043 11255
spec 12762 51 12763
subst 12738 12748 12740 12759 12764
subst 12738 12740 12410 12746 12765
s 12409
= 1 12737
+ 12409 0
s 12769
+ 12412 0
s 12771
= 12772 193
add0 12409
law 12774
refl 12770
law 12776
subst 12773 12769 12409 12775 12777
addS 12409 0
law 12779
subst 12738 12770 12767 12778 12780
refl 12736
law 12782
subst 12768 12736 12767 12781 12783
= 738 193
= 640 1
* 6214 1
* 6270 5
= 12788 1
+ 55 326
+ 233 4749
= 12791 1
+ 1 326
+ 5 4749
= 12794 8
refl 12793
law 12796
subst 12795 326 1043 6155 12797
+ 1 4749
= 12791 12799
refl 12790
law 12801
subst 12800 55 1 11845 12802
subst 12792 12793 12409 12798 12803
* 6270 1
+ 55 1413
= 12805 12806
spec 11474 112 11475
spec 12807 1 12808
subst 12789 12790 12409 12804 12809
= 640 64
refl 376
law 12812
subst 12811 371 6214 12288 12813
subst 12786 12787 12409 12810 12814
refl 516
law 12816
subst 12785 376 12409 12815 12817
subst 12735 12767 12736 12784 12818
subst 12735 12736 12410 12766 12819
refl 518
law 12821
subst 12734 516 12410 12820 12822
subst 12408 12727 12411 12732 12823
subst 12408 12411 12340 12726 12824
refl 519
law 12826
subst 12407 518 12340 12825 12827
subst 11913 12341 11924 12406 12828
subst 11913 11924 523 12336 12829
gen 12830
gen 12831
gen 12832
gen 12833
mp 528 11909 12834
intro 12835
imp 495 10676
all 12837
imp 12838 89
all 12839
imp 12840 89
imp 204 12841
all 12842
spec 12842 1 1668
spec 92 1 1668
mp 92 12844 12845
intro 12846
imp 375 10676
all 12848
imp 12849 89
all 12850
imp 12851 89
imp 451 12852
imp 12842 12853
all 12854
= 7 0
imp 12856 89
all 12857
imp 12858 89
imp 12859 506
all 12860
imp 12861 89
all 12862
imp 12863 89
imp 97 12864
ind 12842
* 6 112
s 12867
* 12868 1
* 253 0
s 12870
= 12869 12871
imp 12872 89
all 12873
imp 12874 89
imp 12859 12875
all 12876
spec 12862 0 1668
spec 181 1 1668
imp 97 186
imp 251 12880
= 737 17
imp 12882 89
all 12883
imp 12884 89
imp 108 7061
imp 12885 12886
all 12887
spec 125 193 1668
spec 12888 0 12889
spec 12881 1 12890
mp 12859 12891 1668
spec 97 1 1668
mp 97 12892 12893
mp 180 12879 12894
intro 12895
dne 12896
intro 12897
gen 12898
mp 12877 12878 12899
intro 12900
intro 12901
mp 12865 12866 12902
spec 9869 5 9870
mp 102 12904 9872
mp 451 12905 1668
mp 204 1668 12906
= 7 633
imp 12908 89
all 12909
imp 12910 89
* 9350 17
s 12912
= 10686 12913
imp 12914 89
all 12915
imp 12916 89
imp 12911 12917
all 12918
imp 12919 89
all 12920
imp 12921 89
* 456 5
= 12923 10882
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
= 113 112
imp 12930 89
all 12931
imp 12932 89
* 586 5
= 12934 10893
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 10667 12941
imp 10821 12942
imp 9348 12943
imp 3448 12944
imp 8907 3821
imp 317 12946
all 12947
* 757 5
s 10918
= 12949 12950
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 451 12957
imp 9475 12958
imp 12948 12959
imp 9394 12960
all 12961
= 304 591
imp 12963 89
all 12964
imp 12965 89
imp 436 3842
imp 317 12967
all 12968
* 790 5
* 8616 1
s 12971
= 12970 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 451 12979
imp 447 12980
imp 12969 12981
imp 12966 12982
all 12983
all 12984
spec 472 112 1668
spec 12985 17 12986
spec 12962 17 12987
spec 12945 5 12988
mp 432 12989 1668
mp 443 12990 1668
spec 92 17 1668
mp 12933 12991 12992
mp 812 12993 1668
= 7 635
imp 12995 89
all 12996
imp 12997 89
* 11023 17
s 12999
= 11055 13000
imp 13001 89
all 13002
imp 13003 89
imp 12998 13004
all 13005
imp 13006 89
all 13007
imp 13008 89
= 7 861
imp 13010 89
all 13011
imp 13012 89
* 9619 1
* 9650 17
s 13015
= 13014 13016
imp 13017 89
all 13018
imp 13019 89
imp 13013 13020
all 13021
imp 13022 89
all 13023
imp 13024 89
* 127 13000
+ 13026 17
* 11023 13027
s 13028
= 11055 13029
imp 13030 89
all 13031
imp 13032 89
imp 12998 13033
all 13034
* 17 10882
+ 13036 1
spec 13023 13037 1668
* 790 1
= 13039 5
imp 13040 89
all 13041
imp 13042 89
s 11132
* 10735 13044
* 112 13044
+ 13046 5
* 9350 13047
s 13048
= 1 13029
* 11023 1
s 13051
* 127 13052
+ 13053 1
* 11023 13054
s 13055
* 11025 13052
= 13056 13057
* 9650 1
s 13059
* 5 13060
+ 13061 1
* 9650 13062
s 13063
* 9650 5
s 13065
* 13066 13060
= 13064 13067
all 13068
spec 483 9350 1668
spec 13069 112 13070
spec 13058 5 13071
refl 13049
law 13073
subst 13050 13049 13045 13072 13074
= 1 127
imp 13076 89
* 11025 13000
= 11055 13078
imp 13079 89
all 13080
imp 13081 89
* 9650 267
s 13083
= 13039 13084
imp 13085 89
all 13086
imp 13087 89
* 13084 5
= 13039 13089
imp 13090 89
all 13091
imp 13092 89
imp 13088 13093
= 10975 17
imp 13095 89
all 13096
imp 13097 89
= 10975 69
imp 13099 89
all 13100
imp 13101 89
imp 13098 13102
all 13103
* 193 584
s 13105
spec 337 13106 1668
spec 13104 10735 13107
spec 13094 13044 13108
= 7 267
imp 13110 89
all 13111
imp 13112 89
= 13014 13084
imp 13114 89
all 13115
imp 13116 89
imp 11052 13117
spec 13118 1 1668
spec 209 127 10619
spec 340 1 1668
spec 339 127 13121
mp 12998 13122 1668
mp 3787 13120 13123
mp 13077 13124 1668
mp 13113 13119 13125
mp 11059 13109 13126
mp 13082 1668 13127
intro 13128
* 9650 112
s 13130
* 13084 13131
= 13014 13132
imp 13133 89
all 13134
imp 13135 89
subst 1662 1 127 1668 2654
* 861 762
s 13138
* 13139 1
= 13140 5
imp 13141 89
all 13142
imp 13143 89
* 13044 10735
= 1 13078
* 11025 1
* 1 11025
= 13147 13148
spec 66 10735 1668
spec 13149 13044 13150
refl 13045
law 13152
subst 13146 13045 13145 13151 13153
* 8586 1
= 13155 13000
imp 13156 89
all 13157
imp 13158 89
= 13140 13131
imp 13160 89
all 13161
imp 13162 89
* 13131 5
= 13140 13164
imp 13165 89
all 13166
imp 13167 89
imp 13163 13168
* 1281 795
s 13170
* 13171 1
= 13172 17
imp 13173 89
all 13174
imp 13175 89
= 13172 69
imp 13177 89
all 13178
imp 13179 89
imp 13176 13180
all 13181
spec 337 8557 1668
spec 13182 13044 13183
spec 13169 10735 13184
* 8557 17
= 13186 13044
spec 13157 17 1668
mp 13187 13188 1668
intro 13189
mp 13159 13185 13190
subst 13144 13145 13045 13154 13191
subst 13136 127 1 13137 13192
mp 13082 1668 13193
intro 13194
mp 13077 13129 13195
intro 13196
dne 13197
subst 13043 13045 13049 13075 13198
intro 13199
gen 13200
mp 13035 13038 13201
intro 13202
mp 13025 1668 13203
intro 13204
gen 13205
mp 12926 1668 13206
intro 13207
dne 13208
mp 13009 1668 13209
intro 13210
gen 13211
mp 12929 12994 13212
intro 13213
dne 13214
mp 12922 1668 13215
intro 13216
gen 13217
mp 12840 12907 13218
intro 13219
dne 13220
intro 13221
intro 13222
gen 13223
mp 12855 12903 13224
mp 12843 12847 13225
intro 13226
intro 13227
gen 13228
gen 13229
mp 515 12836 13230
intro 13231
s 148
* 17 13233
+ 13234 5
* 112 13235
s 13236
= 13237 1
* 17 17
* 5 13239
* 1 13240
+ 1364 2682
+ 13241 13242
+ 51 13243
s 421
* 13245 13233
= 1 13246
= 13246 1
+ 51 2682
+ 51 1364
* 13249 13250
+ 51 2690
+ 51 5368
* 13252 13253
= 13254 1
+ 13241 2682
+ 13250 13256
* 5 11917
+ 13258 2690
+ 13253 13259
= 13260 1
+ 1364 13256
+ 51 13262
+ 5368 13259
+ 51 13264
= 13265 304
+ 13258 1
+ 5368 13267
+ 5368 1
+ 13258 13269
= 13268 13270
+ 5352 8
+ 5352 1
+ 5 13273
= 13272 13274
all 13275
spec 34 1364 1668
spec 13276 13241 13277
spec 13271 2682 13278
refl 13263
law 13280
subst 13266 13262 13243 13279 13281
+ 13253 1
+ 51 13269
= 13283 13284
+ 11470 1
= 13286 12742
all 13287
spec 23 51 1668
spec 13288 1364 13289
spec 13285 13256 13290
subst 13261 13263 13244 13282 13291
* 51 13250
* 2682 13250
+ 13293 13294
* 51 13253
* 2690 13253
+ 13296 13297
= 13298 1
+ 13250 13294
+ 13253 13297
= 13301 13283
= 13297 1
+ 2682 13241
+ 2690 1
+ 1 2690
= 13305 13306
spec 15 2682 1668
spec 13307 13241 13308
* 2682 1364
+ 12218 13310
* 2690 51
* 2690 5368
+ 13312 13313
= 13314 1
+ 2682 13310
+ 2690 13313
= 13317 13305
= 13313 1
* 1 13239
* 5 13320
* 5 11916
* 17 13322
= 13323 1
* 64 13239
spec 12227 13239 12228
* 59 13239
* 69 11916
* 1 11916
= 13328 13329
= 70 1364
spec 66 5 1668
spec 13331 1 13332
refl 13327
law 13334
subst 13330 59 64 13333 13335
= 1 13328
spec 5376 1 5377
spec 84 13239 13338
subst 13337 13327 13321 13339 13335
subst 13324 13327 13325 13336 13340
subst 13324 13325 13241 13326 13341
* 17 1364
* 5 13343
* 112 5368
* 17 13345
= 13346 70
= 13345 1
* 1364 17
* 5368 1
* 5 326
= 13350 13351
spec 85 17 6151
spec 13352 17 13353
* 70 17
* 148 112
= 13356 1043
spec 2684 1 2685
refl 13355
law 13359
subst 13357 70 1364 13358 13360
= 1 13356
spec 12157 1 12158
spec 5375 17 13363
subst 13362 13355 13343 13364 13360
subst 13348 13355 13349 13361 13365
subst 13348 13349 13320 13354 13366
refl 13344
law 13368
subst 13347 13343 13320 13367 13369
* 17 326
= 12245 13371
spec 5376 17 5377
spec 13372 1364 13373
subst 13319 13344 13321 13370 13374
subst 13319 13321 13241 13342 13375
refl 13316
law 13377
subst 13318 13310 13241 13376 13378
+ 1 13313
= 13314 13380
spec 53 2682 1668
refl 13311
law 13383
subst 13381 12218 2682 13382 13384
subst 13315 13316 13304 13379 13385
* 2690 304
+ 13312 12245
= 13387 13388
* 5358 8
+ 5361 12154
= 13390 13391
all 13392
spec 74 2682 1668
spec 13393 51 13394
spec 13389 1364 13395
subst 13303 13311 13304 13386 13396
subst 13303 13304 13256 13309 13397
refl 13300
law 13399
subst 13302 13294 13256 13398 13400
+ 1 13297
= 13298 13402
= 13296 1
* 51 51
* 51 1364
+ 13405 13406
* 51 5368
+ 13405 13408
= 13409 1
+ 51 13406
+ 51 13408
= 13412 304
spec 56 1364 1668
refl 13411
law 13415
subst 13413 13406 1364 13414 13416
+ 1 13408
= 13409 13418
spec 56 51 1668
refl 13407
law 13421
subst 13419 13405 51 13420 13422
subst 13410 13411 13250 13417 13423
* 51 304
+ 13405 55
= 13425 13426
spec 12711 51 12712
spec 13427 1364 13428
subst 13404 13407 13250 13424 13429
refl 13295
law 13431
subst 13403 13293 13250 13430 13432
subst 13299 13300 13257 13401 13433
* 13252 1
+ 55 12245
= 13435 13436
spec 11474 2682 11475
spec 13437 13250 13438
subst 13255 13295 13257 13434 13439
subst 13255 13257 13244 13292 13440
* 13249 474
* 13252 13233
= 13443 13435
= 13233 1
+ 1364 51
+ 1 5368
= 13269 13447
spec 15 1364 1668
spec 13448 51 13449
s 1364
+ 5368 51
= 1 13452
= 13452 1
+ 1364 0
s 13455
+ 5368 0
s 13457
= 13458 193
add0 1364
law 13460
refl 13456
law 13462
subst 13459 13455 1364 13461 13463
addS 1364 0
law 13465
subst 13454 13456 13451 13464 13466
refl 13446
law 13468
subst 13453 13446 13451 13467 13469
= 13233 193
refl 474
law 13472
subst 13471 70 1364 13358 13473
subst 13445 13451 13446 13470 13474
subst 13445 13446 13250 13450 13475
refl 13442
law 13477
subst 13444 474 13250 13476 13478
* 1 13233
= 13246 13480
= 13245 1
+ 2682 51
spec 13307 51 13308
s 2682
+ 2690 51
= 1 13486
= 13486 1
+ 2682 0
s 13489
+ 2690 0
s 13491
= 13492 193
add0 2682
law 13494
refl 13490
law 13496
subst 13493 13489 2682 13495 13497
addS 2682 0
law 13499
subst 13488 13490 13485 13498 13500
refl 13483
law 13502
subst 13487 13483 13485 13501 13503
= 13245 193
refl 479
law 13506
subst 13505 69 2682 2686 13507
subst 13482 13485 13483 13504 13508
subst 13482 13483 13249 13484 13509
refl 480
law 13511
subst 13481 479 13249 13510 13512
subst 13248 13442 13251 13479 13513
subst 13248 13251 13244 13441 13514
subst 13247 480 13244 13515 13512
+ 13243 51
+ 5368 2690
+ 13258 13518
+ 13519 51
= 13520 1
+ 51 13242
+ 13241 13522
+ 13258 304
+ 51 13267
= 13524 13525
* 17 11938
+ 13527 8
+ 13527 1
+ 5 13529
= 13528 13530
all 13531
spec 34 13241 1668
spec 13532 51 13533
spec 13526 13242 13534
+ 13242 51
+ 13241 13536
+ 13518 51
+ 13258 13538
= 13539 13267
= 13538 1
+ 1364 13249
+ 5368 304
= 13543 13284
spec 13276 51 13277
spec 13544 2682 13545
+ 1364 13483
+ 5368 13486
= 13548 13269
refl 13547
law 13550
subst 13549 13483 13249 13484 13551
+ 13518 1
+ 5368 13305
= 13553 13554
+ 5352 5
+ 13556 1
= 13557 13272
all 13558
spec 23 1364 1668
spec 13559 2682 13560
spec 13555 51 13561
subst 13541 13547 13542 13552 13562
subst 13541 13542 13522 13546 13563
refl 13537
law 13565
subst 13540 13536 13522 13564 13566
+ 13519 1
+ 13258 13553
= 13568 13569
+ 13527 5
+ 13571 1
= 13572 13528
all 13573
spec 23 13241 1668
spec 13574 13242 13575
spec 13570 51 13576
subst 13521 13537 13523 13567 13577
subst 13521 13523 13244 13535 13578
s 13243
= 1 13520
+ 13243 0
s 13582
+ 13519 0
s 13584
= 13585 193
add0 13243
law 13587
refl 13583
law 13589
subst 13586 13582 13243 13588 13590
addS 13243 0
law 13592
subst 13521 13583 13580 13591 13593
refl 13517
law 13595
subst 13581 13517 13580 13594 13596
= 13237 193
= 13236 1
* 1 2682
+ 13600 5
+ 1 13601
* 17 13602
* 5 2690
+ 13604 17
+ 5 13605
* 112 13606
= 13607 1
* 17 13601
+ 70 13609
* 112 13605
+ 148 13611
= 13612 1
+ 1364 13609
+ 5368 13611
= 13615 13269
= 13611 1
* 17 13600
+ 13618 69
* 112 13604
+ 13620 421
= 13621 1
+ 13241 69
+ 13258 421
= 13624 13267
refl 13623
law 13626
subst 13625 69 2682 2686 13627
+ 1 421
= 13621 13629
= 13620 1
* 17 2682
* 1 13632
* 5 12607
= 13634 59
= 12607 1
* 2682 17
spec 13372 17 13373
* 69 17
= 12613 1043
refl 13639
law 13641
subst 13640 69 2682 2686 13642
= 1 12613
* 112 70
= 1220 13645
spec 12157 5 12158
spec 13646 17 13647
subst 13644 13639 13632 13648 13642
subst 13636 13639 13637 13643 13649
subst 13636 13637 13240 13638 13650
refl 13633
law 13652
subst 13635 13632 13240 13651 13653
* 1364 2682
spec 13352 2682 13353
* 70 2682
* 148 2690
= 13658 11915
refl 13657
law 13660
subst 13659 70 1364 13358 13661
= 1 13658
spec 5375 2682 13363
subst 13663 13657 13618 13664 13661
subst 13631 13657 13655 13662 13665
subst 13631 13655 13633 13656 13666
subst 13631 13633 13241 13654 13667
refl 13619
law 13669
subst 13630 13618 13241 13668 13670
subst 13622 13623 13256 13628 13671
+ 13604 1
* 112 13673
+ 13620 326
= 13674 13675
spec 12127 13600 12128
spec 13676 5 13677
subst 13617 13619 13256 13672 13678
refl 13614
law 13680
subst 13616 13609 13256 13679 13681
+ 1 13611
= 13612 13683
refl 13610
law 13685
subst 13684 70 1364 13358 13686
subst 13613 13614 13262 13682 13687
spec 12127 1 12128
spec 11322 13601 13689
subst 13608 13610 13262 13688 13690
subst 13608 13262 13243 13279 13691
= 13236 326
= 13235 1
+ 13601 1
+ 13605 5
= 13696 1
+ 13600 13
+ 13604 8
+ 5 13673
= 13699 13700
* 17 5358
+ 13702 8
+ 13702 1
+ 5 13704
= 13703 13705
all 13706
spec 34 13600 1668
spec 13707 1 13708
spec 13701 5 13709
+ 13600 8
+ 13604 18
= 13712 13673
refl 13711
law 13714
subst 13713 8 13 11512 13715
+ 13605 1
+ 13604 25
= 13717 13718
+ 13702 5
+ 13720 1
= 13721 13703
all 13722
spec 23 13600 1668
spec 13723 5 13724
spec 13719 1 13725
subst 13697 13711 13698 13716 13726
subst 13697 13698 13602 13710 13727
= 13235 13
= 13234 1
* 5 13250
* 17 13253
= 13732 1
+ 5 13600
spec 10645 13600 10646
* 5 1364
+ 11306 13736
* 17 5368
+ 11309 13738
= 13739 1
+ 5 13736
+ 17 13738
= 13742 25
= 13738 1
* 64 17
spec 12227 17 12228
* 59 17
* 69 112
= 13748 1043
refl 13747
law 13750
subst 13749 59 64 13333 13751
= 1 13748
spec 84 17 13338
subst 13753 13747 13736 13754 13751
subst 13744 13747 13745 13752 13755
subst 13744 13745 13600 13746 13756
refl 13741
law 13758
subst 13743 13736 13600 13757 13759
+ 1 13738
= 13739 13761
refl 13737
law 13763
subst 13762 11306 5 5977 13764
subst 13740 13741 13734 13760 13765
spec 11338 1364 11339
subst 13733 13737 13734 13766 13767
subst 13733 13734 13601 13735 13768
= 13234 70
refl 475
law 13771
subst 13770 474 13250 13476 13772
subst 13730 13731 13601 13769 13773
refl 476
law 13775
subst 13729 475 13601 13774 13776
subst 13694 13695 13602 13728 13777
refl 477
law 13779
subst 13693 476 13602 13778 13780
subst 13599 13603 13243 13692 13781
refl 478
law 13783
subst 13598 477 13243 13782 13784
subst 13238 13580 13517 13597 13785
subst 13238 13517 13244 13579 13786
subst 13238 13244 480 13516 13787
gen 13788
gen 13789
gen 13790
mp 484 13232 13791
intro 13792
* 7935 5
* 8557 1
s 13795
= 13794 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
= 58 267
imp 13804 89
all 13805
spec 9347 193 1668
spec 308 1 1668
mp 308 13807 13808
= 113 127
imp 13810 89
all 13811
imp 13812 89
imp 707 186
imp 9202 13814
spec 12888 17 12889
spec 13815 112 13816
+ 193 5
= 13818 17
spec 493 5 1668
+ 6 17
= 13821 1
+ 51 13
+ 168 5
= 1 13824
= 13824 1
+ 6212 5
= 13827 1
+ 51 18
= 13829 304
refl 12742
law 13831
subst 13830 8 13 11512 13832
+ 6212 1
+ 51 25
= 13834 13835
spec 13288 5 13289
spec 13836 1 13837
subst 13828 12742 13823 13833 13838
= 13824 13
= 168 1
+ 5 51
spec 10645 51 10646
= 1 6240
= 6240 1
+ 5 0
s 13846
= 6248 193
add0 5
law 13849
refl 13847
law 13851
subst 13848 13846 5 13850 13852
addS 5 0
law 13854
subst 13845 13847 6 13853 13855
refl 13842
law 13857
subst 13844 13842 6 13856 13858
subst 13841 13842 11470 13843 13859
refl 7
law 13861
subst 13840 6 11470 13860 13862
subst 13826 13286 13823 13839 13863
subst 13825 7 13823 13864 13862
+ 304 5
spec 13288 1 13289
spec 13287 5 13867
= 13821 42
= 6 1
+ 1 51
spec 15 1 1668
spec 14 51 13872
= 1 13842
= 13842 1
+ 1 0
s 13876
= 13847 193
add0 1
law 13879
refl 13877
law 13881
subst 13878 13876 1 13880 13882
addS 1 0
law 13884
subst 13875 13877 193 13883 13885
refl 13871
law 13887
subst 13874 13871 193 13886 13888
subst 13870 13871 304 13873 13889
refl 13818
law 13891
subst 13869 193 304 13890 13892
subst 13822 13866 13823 13868 13893
subst 13822 13823 7 13865 13894
subst 13822 7 17 1668 13895
mp 13819 13820 13896
intro 13897
mp 495 13817 13898
mp 13813 13899 1668
mp 10667 13809 13900
* 9497 5
s 13155
= 13902 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
* 7935 1
* 7934 7934
* 7934 13912
s 13913
= 13911 13914
imp 13915 89
all 13916
= 304 7934
imp 13918 89
all 13919
imp 13920 89
spec 419 452 1668
= 304 640
imp 13923 89
all 13924
imp 13925 89
imp 317 13926
imp 10829 13927
spec 324 168 1668
spec 13928 267 13929
mp 10825 13930 10860
mp 9394 13931 1668
mp 13921 13922 13932
* 635 762
s 13934
* 13935 5
s 13140
= 13936 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
* 633 17
* 633 9496
* 13945 13946
+ 13947 5
* 9497 13948
= 13949 13903
imp 13950 89
all 13951
imp 13952 89
* 371 7934
* 2898 13954
+ 13955 1
spec 13942 13956 1668
* 7935 13956
* 8557 13955
s 13959
= 13958 13960
spec 13951 13955 1668
= 13949 1
* 7935 13955
+ 13964 13911
* 9497 13947
+ 13966 13902
= 13967 1
+ 13964 13914
* 9496 9496
* 9496 13970
s 13971
+ 13966 13972
= 13973 1
* 585 13955
s 13975
+ 13964 13976
* 8495 13947
s 13978
+ 13966 13979
= 13980 1
+ 7935 585
* 13982 13955
s 13983
+ 9497 8495
* 13985 13947
s 13986
* 1 13947
s 13988
= 13987 13989
= 1 8586
= 8586 1
+ 371 168
* 13993 584
s 13994
+ 633 371
* 13996 591
s 13997
= 13998 1
+ 7934 585
s 14000
= 1 13985
+ 9497 1
+ 9496 1
s 14004
= 14003 14005
spec 11 7934 1668
spec 14006 585 14007
refl 13982
law 14009
subst 14002 13982 14001 14008 14010
= 13998 193
* 13996 1
+ 643 376
= 14013 14014
+ 635 5
* 14016 1
+ 10095 59
= 14017 14018
all 14019
spec 80 371 1668
spec 14020 168 14021
spec 14015 584 14022
refl 13995
law 14024
subst 14012 13994 14000 14023 14025
subst 13999 14001 13982 14011 14026
s 3006
= 8586 14028
+ 371 17
s 14030
= 1 13996
addS 371 17
law 14033
refl 13993
law 14035
subst 14032 13993 14031 14034 14036
= 635 193
+ 633 112
= 1 14039
refl 14030
law 14041
subst 14040 14030 127 1668 14042
refl 633
law 14044
subst 14038 127 14030 14043 14045
subst 11481 14031 13993 14037 14046
refl 8557
law 14048
subst 14029 633 13993 14047 14049
subst 13992 13995 13982 14027 14050
subst 13991 8557 13982 14051 14049
refl 13984
law 14053
subst 13990 13982 8557 14052 14054
+ 13964 13975
s 14056
+ 13966 13978
s 14058
= 14059 193
= 1 13986
* 13985 1
* 9497 1
* 8495 1
+ 14063 14064
= 14062 14065
+ 13935 5
* 14067 1
* 13935 1
+ 14069 59
= 14068 14070
all 14071
spec 80 7935 1668
spec 14072 585 14073
spec 14066 13955 14074
refl 13983
law 14076
subst 14061 13983 14056 14075 14077
refl 14057
law 14079
subst 14060 14056 13983 14078 14080
addS 13964 13975
law 14082
subst 13981 14057 13984 14081 14083
subst 13981 13984 13960 14055 14084
+ 13966 193
= 13973 14086
= 1 13978
= 13978 1
* 168 2898
* 584 13954
* 14090 14091
* 591 13946
* 1 14093
= 14094 13971
* 371 13945
= 1 14096
= 14096 1
* 168 5
* 371 14099
* 371 17
* 633 14101
= 14102 643
refl 14100
law 14104
subst 14103 14099 584 1668 14105
+ 13604 5368
+ 2682 14107
+ 5 14108
= 1 14102
= 14102 1
+ 5 2682
* 6214 14112
* 6270 11919
= 14114 1
+ 14112 14107
+ 11919 1
+ 17 13305
= 14117 14118
spec 11213 2682 11214
spec 14119 14107 14120
* 51 14112
* 112 14112
+ 14122 14123
* 51 11919
* 127 11919
+ 14125 14126
= 14127 1
+ 14112 14123
+ 11919 14126
= 14130 14117
= 14126 1
+ 5368 13604
+ 1 5352
= 13273 14134
spec 15 5368 1668
spec 14135 13604 14136
* 112 2682
+ 148 14138
* 127 2690
+ 146 14140
= 14141 1
+ 5368 14138
+ 5352 14140
= 14144 13273
= 14140 1
* 5 421
* 17 5350
= 14148 70
refl 14147
law 14150
subst 14149 421 2690 12314 14151
* 5368 17
spec 5372 17 5378
* 148 17
* 146 112
= 14156 1043
refl 14155
law 14158
subst 14157 148 5368 5384 14159
= 1 14156
spec 5390 17 5397
subst 14161 14155 14138 14162 14159
subst 14146 14155 14153 14160 14163
subst 14146 14153 14147 14154 14164
subst 14146 14147 13604 14152 14165
refl 14143
law 14167
subst 14145 14138 13604 14166 14168
+ 1 14140
= 14141 14170
refl 14139
law 14172
subst 14171 148 5368 5384 14173
subst 14142 14143 14133 14169 14174
* 127 25
+ 146 1413
= 14176 14177
* 267 8
+ 5391 1268
= 14179 14180
all 14181
spec 74 112 1668
spec 14182 5 14183
spec 14178 2682 14184
subst 14132 14139 14133 14175 14185
subst 14132 14133 14107 14137 14186
refl 14129
law 14188
subst 14131 14123 14107 14187 14189
+ 1 14126
= 14127 14191
= 14125 1
* 51 2682
+ 233 14194
+ 2240 12686
= 14196 1
+ 5 14194
+ 17 12686
= 14199 25
spec 56 2682 1668
refl 14198
law 14202
subst 14200 14194 2682 14201 14203
+ 1 12686
= 14196 14205
refl 14195
law 14207
subst 14206 233 5 12700 14208
subst 14197 14198 14112 14204 14209
spec 12707 2682 12713
subst 14193 14195 14112 14210 14211
refl 14124
law 14213
subst 14192 14122 14112 14212 14214
subst 14128 14129 14116 14190 14215
spec 12807 14112 12808
subst 14115 14124 14116 14216 14217
subst 14115 14116 14109 14121 14218
* 6214 14099
* 6270 14101
= 14221 12805
= 14101 1
* 6212 5
* 6214 17
= 14225 1
+ 233 69
+ 2240 421
= 14228 1
+ 5 69
+ 17 421
= 14231 25
refl 14230
law 14233
subst 14232 69 2682 2686 14234
= 14228 13629
refl 14227
law 14237
subst 14236 233 5 12700 14238
subst 14229 14230 14112 14235 14239
= 12787 12790
spec 11474 17 11475
spec 14241 5 14242
subst 14226 14227 14112 14240 14243
= 14101 1364
refl 14099
law 14246
subst 14245 168 6212 6260 14247
subst 14223 14224 14112 14244 14248
refl 14220
law 14250
subst 14222 14099 14112 14249 14251
* 1 14101
= 14102 14253
subst 14254 371 6214 12288 14105
subst 14111 14220 14113 14252 14255
subst 14111 14113 14109 14219 14256
subst 14110 14100 14109 14257 14105
+ 5 5368
* 6212 14259
+ 17 5352
* 6214 14261
= 14262 1
+ 2682 13604
+ 14259 14264
+ 2690 13702
+ 14261 14266
= 14267 1
+ 5368 14264
+ 5 14269
+ 5352 14266
+ 17 14271
= 14272 25
= 14271 1
+ 2682 14133
+ 5352 13702
+ 2690 14276
= 14277 13305
refl 14275
law 14279
subst 14278 14133 14107 14137 14280
+ 5352 13305
+ 2690 13273
= 14282 14283
+ 869 8
+ 869 1
+ 5 14286
= 14285 14287
all 14288
spec 34 5368 1668
spec 14289 2682 14290
spec 14284 13604 14291
subst 14274 14275 14108 14281 14292
refl 14270
law 14294
subst 14273 14269 14108 14293 14295
+ 14261 1
+ 17 13273
= 14297 14298
spec 11213 5368 11214
spec 14299 14264 14300
subst 14268 14270 14109 14296 14301
* 51 14259
* 17 14259
+ 14303 14304
* 51 14261
* 112 14261
+ 14306 14307
= 14308 1
+ 14259 14304
+ 14261 14307
= 14311 14297
= 14307 1
+ 69 13738
* 112 5352
+ 421 14315
= 14316 1
+ 2682 13738
+ 2690 14315
= 14319 13305
= 14315 1
* 2682 112
spec 13372 112 13373
* 421 127
= 14324 1858
refl 13748
law 14326
subst 14325 69 2682 2686 14327
= 1 14324
spec 13646 112 13647
subst 14329 13748 13738 14330 14327
subst 14321 13748 14322 14328 14331
subst 14321 14322 13604 14323 14332
refl 14318
law 14334
subst 14320 13738 13604 14333 14335
+ 1 14315
= 14316 14337
refl 14314
law 14339
subst 14338 69 2682 2686 14340
subst 14317 14318 14264 14336 14341
* 112 25
+ 421 326
= 14343 14344
spec 12127 5 12128
spec 14345 5368 14346
subst 14313 14314 14264 14342 14347
refl 14310
law 14349
subst 14312 14304 14264 14348 14350
+ 1 14307
= 14308 14352
= 14306 1
+ 233 13408
* 51 5352
+ 2240 14356
= 14357 1
+ 5 13408
+ 17 14356
= 14360 25
spec 56 5368 1668
refl 14359
law 14363
subst 14361 13408 5368 14362 14364
+ 1 14356
= 14357 14366
refl 14355
law 14368
subst 14367 233 5 12700 14369
subst 14358 14359 14259 14365 14370
spec 12707 5368 12713
subst 14354 14355 14259 14371 14372
refl 14305
law 14374
subst 14353 14303 14259 14373 14375
subst 14309 14310 14265 14351 14376
spec 14241 14259 14242
subst 14263 14305 14265 14377 14378
subst 14263 14265 14109 14302 14379
* 6212 2898
* 6214 13945
= 14382 12787
= 13945 1
* 6214 5
* 6270 17
= 14386 1
+ 233 148
+ 2240 146
= 14389 1
+ 5 148
+ 17 146
= 14392 25
refl 14391
law 14394
subst 14393 148 5368 5384 14395
+ 1 146
= 14389 14397
refl 14388
law 14399
subst 14398 233 5 12700 14400
subst 14390 14391 14259 14396 14401
spec 12807 5 12808
subst 14387 14388 14259 14402 14403
= 13945 1364
refl 2898
law 14406
subst 14405 371 6214 12288 14407
subst 14384 14385 14259 14404 14408
refl 14381
law 14410
subst 14383 2898 14259 14409 14411
* 1 13945
= 14096 14413
refl 14090
law 14415
subst 14414 168 6212 6260 14416
subst 14098 14381 14260 14412 14417
subst 14098 14260 14109 14380 14418
subst 14098 14109 14100 14258 14419
subst 14098 14100 7934 14106 14420
subst 14097 14090 7934 14421 14416
* 9496 1
= 14423 13971
= 1 14093
= 14093 1
* 584 371
* 14427 7934
* 591 633
* 14429 9496
* 1 9496
= 14430 14431
= 1937 3006
spec 66 584 1668
spec 14433 371 14434
refl 14428
law 14436
subst 14432 14427 7934 14435 14437
= 1 14430
* 14429 1
* 591 643
= 14440 14441
* 762 5
* 14443 1
* 762 59
= 14444 14445
all 14446
spec 86 584 1668
spec 14447 371 14448
spec 14442 7934 14449
subst 14439 14428 14091 14450 14437
subst 14426 14428 13912 14438 14451
refl 14091
law 14453
subst 14425 14091 13912 14452 14454
refl 13913
law 14456
subst 14424 13912 14091 14455 14457
subst 14095 7934 14090 14422 14458
* 13945 1
* 8495 14460
* 14096 1937
= 14461 14462
* 8541 59
* 640 2048
= 14464 14465
all 14466
* 6865 59
* 1016 70
= 14468 14469
all 14470
all 14471
spec 427 168 1668
spec 14472 584 14473
spec 14467 2898 14474
spec 14463 13954 14475
subst 14089 14092 13913 14459 14476
refl 13975
law 14478
subst 14088 13975 13913 14477 14479
refl 13969
law 14481
subst 14087 13913 13975 14480 14482
subst 13974 13977 13960 14085 14483
+ 13966 1
= 13967 14485
refl 13965
law 14487
subst 14486 13911 13914 1668 14488
subst 13968 13969 13960 14484 14489
+ 13947 1
* 9497 14491
+ 13966 14063
= 14492 14493
* 13935 8
+ 13936 14069
= 14495 14496
all 14497
spec 74 7935 1668
spec 14498 13955 14499
spec 14494 1 14500
subst 13963 13965 13960 14490 14501
mp 13961 13962 14502
intro 14503
mp 13953 13957 14504
intro 14505
mp 13944 1668 14506
intro 14507
gen 14508
mp 13917 13933 14509
intro 14510
dne 14511
mp 13910 1668 14512
intro 14513
gen 14514
mp 13806 13901 14515
intro 14516
dne 14517
mp 13803 1668 14518
intro 14519
gen 14520
mp 450 1668 14521
intro 14522
dne 14523
intro 14524
intro 14525
intro 14526
intro 14527
gen 14528
gen 14529
gen 14530
gen 14531
mp 473 13793 14532
intro 14533
* 5350 69
= 14535 1
* 112 83
* 112 69
* 127 14538
= 14539 1
* 112 12226
* 146 148
= 1 14542
spec 5390 70 5397
refl 423
law 14545
subst 14543 423 14541 14544 14546
= 14539 1413
= 14538 1
* 17 148
= 1 14550
= 14550 1
= 14550 70
refl 12226
law 14554
subst 14553 70 1364 13358 14555
subst 14552 13736 13600 13757 14556
subst 14551 12226 13600 14557 14555
* 17 64
= 14138 1
* 1 69
= 14147 59
refl 14561
law 14563
subst 14562 69 2682 2686 14564
* 1364 5
spec 13352 5 13353
* 70 5
= 14155 1364
refl 14568
law 14570
subst 14569 70 1364 13358 14571
= 1 14155
spec 5375 5 13363
subst 14573 14568 14559 14574 14571
subst 14560 14568 14566 14572 14575
subst 14560 14566 14561 14567 14576
subst 14560 14561 13600 14565 14577
= 14538 326
refl 83
law 14580
subst 14579 59 64 13333 14581
subst 14549 14559 13600 14578 14582
subst 14549 13600 12226 14558 14583
refl 14537
law 14585
subst 14548 83 12226 14584 14586
subst 14540 14541 423 14547 14587
spec 12622 59 12623
subst 14536 14537 423 14588 14589
gen 14590
gen 14591
gen 14592
gen 14593
mp 428 14534 14594
intro 14595
spec 410 1 1668
mp 317 14597 1668
* 168 1
* 17 13239
s 14600
= 14599 14601
imp 14602 89
all 14603
imp 14604 89
s 59
* 6 14606
= 14607 414
spec 14603 14606 1668
s 64
* 193 14610
* 1 1
* 1 14612
s 14613
= 14611 14614
subst 3684 5 193 1668 3692
* 6 5
s 14617
* 8175 14618
= 14619 1
+ 14612 14613
+ 14612 14621
+ 14612 14622
+ 1 14623
+ 1 14624
+ 1 14625
+ 51 14626
+ 51 14627
* 193 193
* 193 14629
s 14630
* 6 6
* 6 14632
s 14633
= 1 14634
= 14634 1
+ 14627 51
+ 412 413
+ 412 14638
+ 412 14639
+ 5 14640
+ 5 14641
+ 5 14642
+ 51 14643
+ 14644 51
= 14645 1
+ 14626 51
+ 51 14647
+ 14643 51
+ 51 14649
= 14650 304
= 14649 1
+ 51 14625
+ 1 14653
spec 12743 14625 12745
+ 14625 51
+ 1 14656
+ 14642 51
+ 5 14658
= 14659 8
= 14658 1
+ 51 14624
+ 1 14662
spec 12743 14624 12745
+ 14624 51
+ 1 14665
+ 14641 51
+ 5 14667
= 14668 8
= 14667 1
+ 51 14623
+ 1 14671
spec 12743 14623 12745
+ 14623 51
+ 1 14674
+ 14640 51
+ 5 14676
= 14677 8
= 14676 1
+ 51 14622
+ 14612 14680
+ 412 304
+ 412 1
+ 51 14683
= 14682 14684
+ 13239 8
+ 13239 1
+ 5 14687
= 14686 14688
all 14689
spec 34 14612 1668
spec 14690 51 14691
spec 14685 14622 14692
+ 14622 51
+ 14612 14694
+ 14639 51
+ 412 14696
= 14697 14683
= 14696 1
+ 51 14621
+ 14612 14700
spec 14685 14621 14692
+ 14621 51
+ 14612 14703
+ 14638 51
+ 412 14705
= 14706 14683
= 14705 1
+ 51 14613
+ 14612 14709
spec 14685 14613 14692
+ 14613 51
+ 14612 14712
+ 413 51
+ 412 14714
= 14715 14683
+ 413 1
+ 1 413
= 14717 14718
spec 15 14613 1668
spec 14719 51 14720
refl 14713
law 14722
subst 14716 14712 14709 14721 14723
+ 14638 1
+ 412 14717
= 14725 14726
+ 13239 5
+ 14728 1
= 14729 14686
all 14730
spec 23 14612 1668
spec 14731 14613 14732
spec 14727 51 14733
subst 14708 14713 14710 14724 14734
subst 14708 14710 14700 14711 14735
refl 14704
law 14737
subst 14707 14703 14700 14736 14738
+ 14639 1
+ 412 14725
= 14740 14741
spec 14731 14621 14732
spec 14742 51 14743
subst 14699 14704 14701 14739 14744
subst 14699 14701 14680 14702 14745
refl 14695
law 14747
subst 14698 14694 14680 14746 14748
+ 14640 1
+ 412 14740
= 14750 14751
spec 14731 14622 14732
spec 14752 51 14753
subst 14679 14695 14681 14749 14754
subst 14679 14681 14671 14693 14755
refl 14675
law 14757
subst 14678 14674 14671 14756 14758
+ 14641 1
+ 5 14750
= 14760 14761
spec 22 14623 11255
spec 14762 51 14763
subst 14670 14675 14672 14759 14764
subst 14670 14672 14662 14673 14765
refl 14666
law 14767
subst 14669 14665 14662 14766 14768
+ 14642 1
+ 5 14760
= 14770 14771
spec 22 14624 11255
spec 14772 51 14773
subst 14661 14666 14663 14769 14774
subst 14661 14663 14653 14664 14775
refl 14657
law 14777
subst 14660 14656 14653 14776 14778
+ 14643 1
+ 5 14770
= 14780 14781
spec 22 14625 11255
spec 14782 51 14783
subst 14652 14657 14654 14779 14784
subst 14652 14654 14627 14655 14785
refl 14648
law 14787
subst 14651 14647 14627 14786 14788
+ 14644 1
+ 51 14780
= 14790 14791
spec 13288 14626 13289
spec 14792 51 14793
subst 14646 14648 14628 14789 14794
s 14627
= 1 14645
+ 14627 0
s 14798
+ 14644 0
s 14800
= 14801 193
add0 14627
law 14803
refl 14799
law 14805
subst 14802 14798 14627 14804 14806
addS 14627 0
law 14808
subst 14646 14799 14796 14807 14809
refl 14637
law 14811
subst 14797 14637 14796 14810 14812
= 14634 193
= 14633 1
+ 1 14612
+ 1 14816
+ 51 14817
* 304 14818
+ 5 412
+ 5 14820
+ 51 14821
* 11470 14822
= 14823 1
+ 1 14622
+ 14818 14825
+ 5 14639
+ 14822 14827
= 14828 1
+ 14817 14825
+ 51 14830
+ 14821 14827
+ 51 14832
= 14833 304
= 14832 1
+ 14816 14825
+ 1 14836
+ 14820 14827
+ 5 14838
= 14839 8
= 14838 1
+ 14612 14825
+ 1 14842
+ 412 14827
+ 5 14844
= 14845 8
+ 412 8
+ 5 14683
= 14847 14848
spec 14690 1 14691
spec 14849 14622 14850
refl 14843
law 14852
subst 14846 14842 14624 14851 14853
+ 14820 1
= 14855 14848
spec 22 14612 11255
spec 14856 14825 14857
subst 14841 14843 14625 14854 14858
refl 14837
law 14860
subst 14840 14836 14625 14859 14861
+ 14821 1
+ 5 14855
= 14863 14864
spec 22 14816 11255
spec 14865 14825 14866
subst 14835 14837 14626 14862 14867
refl 14831
law 14869
subst 14834 14830 14626 14868 14870
+ 14822 1
+ 51 14863
= 14872 14873
spec 13288 14817 13289
spec 14874 14825 14875
subst 14829 14831 14627 14871 14876
* 51 14818
* 1 14818
+ 14878 14879
* 51 14822
* 5 14822
+ 14881 14882
= 14883 1
+ 14818 14879
+ 14822 14882
= 14886 14872
= 14882 1
* 1 14817
+ 52 14889
* 5 14821
+ 11306 14891
= 14892 1
+ 1 14889
+ 5 14891
= 14895 8
= 14891 1
* 1 14816
+ 14612 14898
* 5 14820
+ 412 14900
= 14901 14683
* 5 8
+ 412 59
= 14903 14904
spec 73 1 11359
spec 14905 14612 14906
refl 14899
law 14908
subst 14902 14898 14621 14907 14909
spec 14905 14816 14906
subst 14897 14899 14622 14910 14911
refl 14894
law 14913
subst 14896 14889 14622 14912 14914
+ 1 14891
= 14892 14916
refl 14890
law 14918
subst 14917 52 1 11367 14919
subst 14893 14894 14825 14915 14920
spec 11374 14817 11375
subst 14888 14890 14825 14921 14922
refl 14885
law 14924
subst 14887 14879 14825 14923 14925
+ 1 14882
= 14883 14927
= 14881 1
* 51 14817
+ 13405 14930
* 51 14821
+ 13405 14932
= 14933 1
+ 51 14930
+ 51 14932
= 14936 304
= 14932 1
* 51 14816
+ 55 14939
* 51 14820
+ 233 14941
= 14942 1
+ 1 14939
+ 5 14941
= 14945 8
= 14941 1
* 51 14612
+ 55 14948
* 51 412
+ 233 14950
= 14951 1
+ 1 14948
+ 5 14950
= 14954 8
spec 56 14612 1668
refl 14953
law 14957
subst 14955 14948 14612 14956 14958
+ 1 14950
= 14951 14960
refl 14949
law 14962
subst 14961 55 1 11845 14963
subst 14952 14953 14816 14959 14964
spec 12711 1 12712
spec 12710 14612 14966
subst 14947 14949 14816 14965 14967
refl 14944
law 14969
subst 14946 14939 14816 14968 14970
+ 1 14941
= 14942 14972
refl 14940
law 14974
subst 14973 55 1 11845 14975
subst 14943 14944 14817 14971 14976
spec 12710 14816 14966
subst 14938 14940 14817 14977 14978
refl 14935
law 14980
subst 14937 14930 14817 14979 14981
+ 1 14932
= 14933 14983
refl 14931
law 14985
subst 14984 13405 51 13420 14986
subst 14934 14935 14818 14982 14987
spec 13427 14817 13428
subst 14929 14931 14818 14988 14989
refl 14880
law 14991
subst 14928 14878 14818 14990 14992
subst 14884 14885 14826 14926 14993
spec 11474 1 11475
spec 11473 14818 14995
subst 14824 14880 14826 14994 14996
subst 14824 14826 14627 14877 14997
* 304 14629
* 11470 14632
= 15000 11471
= 14632 1
* 304 304
* 11470 11470
= 15004 1
+ 304 14816
spec 13287 14816 13867
* 1 304
+ 13425 15008
* 51 11470
* 5 11470
+ 15010 15011
= 15012 1
+ 304 15008
+ 11470 15011
= 15015 13286
= 15011 1
+ 52 14612
+ 11306 412
+ 1 412
= 15019 15020
refl 15018
law 15022
subst 15021 52 1 11367 15023
spec 11374 1 11375
subst 15017 15018 14816 15024 15025
refl 15014
law 15027
subst 15016 15008 14816 15026 15028
+ 1 15011
= 15012 15030
= 15010 1
+ 13405 233
= 15033 1
+ 51 55
+ 51 233
= 15036 304
refl 15035
law 15038
subst 15037 55 1 11845 15039
+ 1 233
= 15033 15041
refl 13426
law 15043
subst 15042 13405 51 13420 15044
subst 15034 15035 304 15040 15045
spec 13427 1 13428
subst 15032 13426 304 15046 15047
refl 15009
law 15049
subst 15031 13425 304 15048 15050
subst 15013 15014 15006 15029 15051
spec 11473 304 14995
subst 15005 15009 15006 15052 15053
subst 15005 15006 14818 15007 15054
* 304 193
* 11470 6
= 15057 11471
refl 15056
law 15059
subst 15058 193 304 13890 15060
* 1 6
= 14632 15062
refl 14629
law 15064
subst 15063 193 304 13890 15065
subst 15002 15056 15003 15061 15066
subst 15002 15003 14818 15055 15067
refl 14999
law 15069
subst 15001 14629 14818 15068 15070
* 1 14632
= 14633 15072
refl 14630
law 15074
subst 15073 193 304 13890 15075
subst 14815 14999 14819 15071 15076
subst 14815 14819 14627 14998 15077
refl 14631
law 15079
subst 14814 14630 14627 15078 15080
subst 14636 14796 14637 14813 15081
subst 14636 14637 14628 14795 15082
subst 14635 14631 14628 15083 15080
+ 51 304
+ 51 14816
* 15085 15086
+ 51 11470
+ 51 14820
* 15088 15089
= 15090 1
+ 1 14825
+ 51 15092
+ 15086 15093
+ 5 14827
+ 51 15095
+ 15089 15096
= 15097 1
+ 14816 15093
+ 51 15099
+ 14820 15096
+ 51 15101
= 15102 304
= 15101 1
+ 14612 15093
+ 1 15105
+ 412 15096
+ 5 15107
= 15108 8
= 15107 1
+ 14612 15092
+ 51 15111
+ 412 15095
+ 51 15113
= 15114 304
= 15113 1
spec 14849 14825 14850
subst 15116 14843 14625 14854 15117
refl 15112
law 15119
subst 15115 15111 14625 15118 15120
spec 14685 15092 14692
subst 15110 15112 14653 15121 15122
refl 15106
law 15124
subst 15109 15105 14653 15123 15125
spec 14856 15093 14857
subst 15104 15106 14654 15126 15127
subst 15104 14654 14627 14655 15128
refl 15100
law 15130
subst 15103 15099 14627 15129 15131
+ 15089 1
+ 51 14855
= 15133 15134
spec 13288 14816 13289
spec 15135 15093 15136
subst 15098 15100 14628 15132 15137
* 51 15086
* 304 15086
+ 15139 15140
* 51 15089
* 11470 15089
+ 15142 15143
= 15144 1
+ 15086 15140
+ 15089 15143
= 15147 15133
= 15143 1
+ 1 14621
+ 15086 15150
+ 5 14638
+ 15089 15152
= 15153 1
+ 14816 15150
+ 51 15155
+ 14820 15152
+ 51 15157
= 15158 304
= 15157 1
+ 14612 15150
+ 1 15161
+ 412 15152
+ 5 15163
= 15164 8
spec 14849 14621 14850
refl 15162
law 15167
subst 15165 15161 14825 15166 15168
spec 14856 15150 14857
subst 15160 15162 15092 15169 15170
refl 15156
law 15172
subst 15159 15155 15092 15171 15173
spec 15135 15150 15136
subst 15154 15156 15093 15174 15175
* 1 15086
+ 15139 15177
* 5 15089
+ 15142 15179
= 15180 1
+ 15086 15177
+ 15089 15179
= 15183 15133
= 15179 1
+ 52 14898
+ 11306 14900
= 15187 1
+ 1 14898
+ 5 14900
= 15190 8
refl 15189
law 15192
subst 15191 14898 14621 14907 15193
+ 1 14900
= 15187 15195
refl 15186
law 15197
subst 15196 52 1 11367 15198
subst 15188 15189 15150 15194 15199
spec 11374 14816 11375
subst 15185 15186 15150 15200 15201
refl 15182
law 15203
subst 15184 15177 15150 15202 15204
+ 1 15179
= 15180 15206
= 15142 1
+ 13405 14939
+ 13405 14941
= 15210 1
+ 51 14939
+ 51 14941
= 15213 304
refl 15212
law 15215
subst 15214 14939 14816 14968 15216
= 15210 14972
refl 15209
law 15219
subst 15218 13405 51 13420 15220
subst 15211 15212 15086 15217 15221
spec 13427 14816 13428
subst 15208 15209 15086 15222 15223
refl 15178
law 15225
subst 15207 15139 15086 15224 15226
subst 15181 15182 15151 15205 15227
spec 11473 15086 14995
subst 15149 15178 15151 15228 15229
subst 15149 15151 15093 15176 15230
refl 15146
law 15232
subst 15148 15140 15093 15231 15233
+ 1 15143
= 15144 15235
refl 15141
law 15237
subst 15236 15139 15086 15224 15238
subst 15145 15146 15094 15234 15239
* 15088 1
+ 55 11471
= 15241 15242
spec 11474 304 11475
spec 15243 15086 15244
subst 15091 15141 15094 15240 15245
subst 15091 15094 14628 15138 15246
* 193 1
s 15248
* 15085 15249
* 15088 14618
= 15251 15241
= 14618 1
+ 14816 51
+ 14820 51
= 15255 1
+ 51 14612
+ 1 15257
spec 12743 14612 12745
+ 14612 51
+ 1 15260
+ 412 51
+ 5 15262
= 15263 8
= 14683 15020
spec 15 14612 1668
spec 15265 51 15266
refl 15261
law 15268
subst 15264 15260 15257 15267 15269
spec 14856 51 14857
subst 15256 15261 15258 15270 15271
subst 15256 15258 15086 15259 15272
s 14816
= 1 15255
+ 14816 0
s 15276
+ 14820 0
s 15278
= 15279 193
add0 14816
law 15281
refl 15277
law 15283
subst 15280 15276 14816 15282 15284
addS 14816 0
law 15286
subst 15256 15277 15274 15285 15287
refl 15254
law 15289
subst 15275 15254 15274 15288 15290
= 14618 193
= 14617 1
* 304 1
* 11470 5
= 15295 1
+ 55 14612
+ 233 412
= 15298 15020
refl 15297
law 15300
subst 15299 55 1 11845 15301
spec 11473 1 14995
subst 15296 15297 14816 15302 15303
= 14617 64
refl 15248
law 15306
subst 15305 193 304 13890 15307
subst 15293 15294 14816 15304 15308
refl 15249
law 15310
subst 15292 15248 14816 15309 15311
subst 15253 15274 15254 15291 15312
subst 15253 15254 15086 15273 15313
refl 15250
law 15315
subst 15252 15249 15086 15314 15316
* 1 14618
= 14619 15318
s 193
= 8175 1
+ 304 51
+ 11470 51
= 15323 1
+ 51 13871
+ 51 13842
= 15326 304
refl 15325
law 15328
subst 15327 13871 304 13873 15329
spec 13287 51 13867
subst 15324 15325 15085 15330 15331
s 304
= 1 15323
+ 304 0
s 15335
+ 11470 0
s 15337
= 15338 193
add0 304
law 15340
refl 15336
law 15342
subst 15339 15335 304 15341 15343
addS 304 0
law 15345
subst 15324 15336 15333 15344 15346
refl 15322
law 15348
subst 15334 15322 15333 15347 15349
= 8175 193
refl 15320
law 15352
subst 15351 193 304 13890 15353
subst 15321 15333 15322 15350 15354
subst 15321 15322 15085 15332 15355
* 15320 15249
refl 15357
law 15358
subst 15319 15320 15085 15356 15359
subst 14620 15250 15087 15317 15360
subst 14620 15087 14628 15247 15361
subst 14620 14628 14631 15084 15362
subst 14615 193 5 14616 15363
mp 14608 14609 15364
intro 15365
mp 14605 1668 15366
intro 15367
gen 15368
mp 196 14598 15369
intro 15370
dne 15371
intro 15372
gen 15373
mp 420 14596 15374
intro 15375
mp 317 2302 1668
mp 2298 15377 2655
intro 15378
mp 192 2297 15379
intro 15380
gen 15381
mp 411 15376 15382
intro 15383
imp 398 89
all 15385
= 9890 17
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 688 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
* 193 5
spec 388 15397 1668
spec 15396 17 15398
imp 696 89
all 15400
imp 15401 89
spec 15400 1 1668
imp 9897 696
* 453 1
+ 15405 5
= 15406 584
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 7659 15411
imp 15412 89
imp 15413 7668
all 15414
= 391 591
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 257 15420
imp 15421 89
= 591 259
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 257 15427
imp 15428 89
imp 15422 15429
all 15430
all 15431
spec 402 112 1668
spec 15432 17 15433
spec 15415 5 15434
spec 15404 1 15435
mp 398 15436 1668
mp 266 15403 15437
intro 15438
mp 15402 1668 15439
intro 15440
gen 15441
mp 15386 15399 15442
intro 15443
dne 15444
gen 15445
gen 15446
gen 15447
mp 409 15384 15448
intro 15449
mp 397 1668 10036
intro 15451
dne 15452
mp 257 1668 15453
mp 395 1668 1668
intro 15455
intro 15456
mp 397 1668 15457
intro 15458
dne 15459
spec 536 1 1668
= 1 10049
subst 15462 391 127 1668 10057
subst 4760 391 259 10058 15463
mp 260 15461 15464
intro 15465
mp 538 1668 15466
intro 15467
gen 15468
mp 394 15460 15469
intro 15470
dne 15471
mp 263 15454 15472
intro 15473
intro 15474
gen 15475
gen 15476
gen 15477
gen 15478
mp 403 15450 15479
intro 15480
= 377 168
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 375 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 387 15491
all 15492
= 7 168
imp 15494 89
all 15495
imp 15496 89
+ 14599 5
= 15498 0
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15497 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
ind 387
+ 58 0
= 15510 0
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 308 15515
imp 15516 89
spec 15506 0 1668
mp 308 1668 13808
* 193 0
+ 15520 0
= 15521 0
spec 15512 0 1668
* 6 0
+ 15524 0
= 15525 1
mul0 193
law 15527
add0 15520
law 15529
subst 15526 15520 0 15528 15530
mp 15522 15523 15531
intro 15532
mp 15514 15519 15533
intro 15534
mp 15517 15518 15535
intro 15536
mp 15508 15509 15537
+ 643 5
= 15539 371
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 12911 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
mp 381 1668 1668
intro 15550
intro 15551
mp 383 1668 15552
intro 15553
dne 15554
+ 10095 5
= 15556 633
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 12998 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
= 6 371
imp 15567 89
= 7873 633
imp 15569 89
all 15570
imp 15571 89
+ 643 168
= 15573 371
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 15572 15578
imp 15579 89
spec 15564 6 1668
imp 13841 89
= 7878 5
imp 15583 89
all 15584
imp 15585 89
imp 15582 15586
imp 7061 15587
spec 210 6 1668
spec 15588 371 15589
mp 9223 15590 1668
mp 15568 15591 1668
mp 15572 1668 15592
+ 376 6
= 15594 168
spec 15575 1 1668
+ 640 168
= 15597 1
s 377
s 10079
= 15600 193
refl 15599
law 15602
subst 15601 377 17 1668 15603
addS 376 5
law 15605
subst 15598 15599 168 15604 15606
mp 15595 15596 15607
intro 15608
mp 15577 15593 15609
intro 15610
mp 15580 15581 15611
intro 15612
mp 15566 1668 15613
intro 15614
+ 643 0
= 15616 371
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 10829 15621
imp 15622 89
spec 15564 0 1668
spec 308 112 1668
mp 10829 1668 15625
* 371 193
+ 15627 0
= 15628 168
spec 15618 193 1668
+ 10522 0
= 15631 1
+ 376 371
= 10363 1
+ 64 1
+ 64 168
= 15635 15636
= 1 633
= 1 168
refl 6
law 15640
subst 15639 6 371 1668 15641
refl 371
law 15643
subst 15638 371 6 15642 15644
+ 58 6
refl 15646
law 15647
subst 15637 6 371 15645 15648
subst 15634 15594 168 15607 15649
mulS 371 1
law 15651
add0 15627
law 15653
subst 15632 15627 15633 15652 15654
subst 15632 15633 168 15650 15655
mp 15629 15630 15656
intro 15657
mp 15620 15626 15658
intro 15659
mp 15623 15624 15660
intro 15661
mp 15566 1668 15662
intro 15663
mp 15568 15615 15664
intro 15665
dne 15666
mp 15566 1668 15667
intro 15668
gen 15669
mp 380 15555 15670
intro 15671
dne 15672
intro 15673
mp 383 1668 10253
intro 15675
dne 15676
mp 375 15674 15677
mp 15549 1668 15678
intro 15679
gen 15680
mp 386 1668 15681
intro 15682
dne 15683
intro 15684
gen 15685
mp 15493 15538 15686
gen 15687
mp 389 15481 15688
intro 15689
= 8 371
imp 15691 89
all 15692
imp 15693 89
imp 15694 356
imp 317 15695
all 15696
imp 15697 360
imp 15698 89
imp 15699 89
imp 317 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 368 15705
all 15706
imp 216 89
all 15708
imp 15709 89
imp 15710 356
imp 317 15711
all 15712
imp 15713 200
imp 15714 89
imp 15715 89
imp 317 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
ind 368
= 59 168
imp 15723 89
all 15724
imp 15725 89
imp 15710 15726
imp 317 15727
all 15728
imp 102 89
imp 15729 15730
imp 15731 89
imp 15732 89
imp 308 15733
imp 15734 89
spec 15719 193 1668
= 304 0
imp 15737 89
all 15738
imp 15739 89
spec 181 0 1668
imp 108 317
imp 313 15742
all 15743
spec 125 51 1668
spec 15744 1 15745
spec 15743 0 15746
mp 317 15747 1668
mp 15710 15748 1668
mp 15740 15741 15749
intro 15750
dne 15751
intro 15752
intro 15753
gen 15754
mp 15729 1668 15755
mp 102 15756 9872
intro 15757
mp 15732 15519 15758
intro 15759
mp 15735 15736 15760
intro 15761
mp 15721 15722 15762
= 8 633
imp 15764 89
all 15765
imp 15766 89
imp 15767 356
imp 317 15768
all 15769
imp 707 89
imp 15770 15771
imp 15772 89
imp 15773 89
imp 317 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
* 5 168
= 304 15780
imp 15781 89
all 15782
imp 15783 89
* 17 371
= 59 15785
imp 15786 89
all 15787
imp 15788 89
imp 15694 15789
imp 317 15790
all 15791
= 113 15780
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 15792 15797
imp 15798 89
imp 15799 89
imp 15784 15800
imp 15801 89
spec 15777 15062 1668
= 304 168
imp 15804 89
all 15805
imp 15806 89
spec 323 6 3694
mp 317 15808 1668
spec 308 5 1668
mp 15807 15809 15810
mp 15784 1668 15811
imp 15639 89
= 70 112
imp 15814 89
all 15815
imp 15816 89
= 70 148
imp 15818 89
all 15819
imp 15820 89
imp 15817 15821
spec 337 1 1668
spec 336 5 15823
spec 15822 168 15824
imp 436 488
imp 317 15826
spec 15827 1 1668
mp 317 15828 1668
spec 339 17 13121
spec 209 168 10619
mp 15694 15831 1668
mp 15813 15832 1668
mp 375 15830 15833
mp 352 15829 15834
mp 356 15825 15835
mp 15789 1668 15836
intro 15837
= 64 15780
spec 15787 5 1668
= 1364 15785
subst 1662 1 168 1668 2654
* 1 371
= 376 15843
spec 66 168 1668
spec 15844 5 15845
subst 15841 168 1 15842 15846
mp 15839 15840 15847
intro 15848
mp 15789 1668 15849
intro 15850
mp 15813 15838 15851
intro 15852
dne 15853
intro 15854
intro 15855
gen 15856
mp 15792 1668 15857
= 8 15780
imp 15859 89
all 15860
imp 15861 89
spec 9012 1 9013
spec 10774 15062 15863
mp 121 15864 1668
spec 347 1 1668
spec 346 6 15866
mp 15807 15867 15810
mp 15862 15865 15868
mp 15796 15858 15869
intro 15870
mp 15799 15812 15871
intro 15872
mp 15802 15803 15873
intro 15874
intro 15875
mp 121 1668 1668
intro 15877
intro 15878
mp 361 1668 15879
intro 15880
dne 15881
mp 121 15876 15882
intro 15883
mp 359 1668 1668
intro 15885
intro 15886
mp 361 1668 15887
intro 15888
dne 15889
mp 359 15884 15890
intro 15891
mp 362 1668 1668
intro 15893
intro 15894
mp 364 1668 15895
intro 15896
dne 15897
mp 362 15892 15898
intro 15899
mp 364 1668 9180
intro 15901
dne 15902
mp 317 15900 15903
intro 15904
mp 365 15905 1668
mp 15779 1668 15906
intro 15907
gen 15908
mp 367 1668 15909
intro 15910
dne 15911
intro 15912
gen 15913
mp 15707 15763 15914
gen 15915
mp 370 15690 15916
intro 15917
+ 11309 1
= 15919 69
imp 15920 89
all 15921
imp 15922 89
= 25 11309
imp 15924 89
all 15925
imp 15926 89
= 113 12114
imp 15928 89
all 15929
imp 15930 89
+ 12114 1
= 15932 5
imp 15933 89
all 15934
imp 15935 89
imp 15936 121
imp 15931 15937
spec 10775 11306 10776
spec 15938 59 15939
= 5 11306
spec 10626 11306 10627
= 1 11309
refl 11306
law 15944
subst 15943 11306 5 5977 15945
mp 15941 15942 15946
mp 15927 15940 15947
= 15932 148
imp 15949 89
all 15950
imp 15951 89
imp 317 15952
imp 12933 15953
= 147 4749
imp 15955 89
all 15956
imp 15957 89
imp 108 15958
imp 10821 15959
all 15960
+ 2676 1
= 15962 148
imp 15963 89
all 15964
imp 15965 89
imp 108 15966
imp 3827 15967
all 15968
all 15969
spec 157 5 1668
spec 15970 5 15971
spec 15961 51 15972
spec 15954 1 15973
mp 9215 15974 9217
mp 317 15975 1668
mp 15923 15948 15976
intro 15977
gen 15978
gen 15979
mp 348 15918 15980
intro 15981
+ 6240 1
= 15983 13842
imp 15984 89
all 15985
imp 15986 89
= 6295 18
imp 15988 89
all 15989
imp 15990 89
imp 15991 1314
all 15992
spec 166 5 1668
spec 15993 1 15994
spec 164 51 15995
= 169 13842
imp 15997 89
all 15998
imp 15999 89
= 15983 168
imp 16001 89
all 16002
imp 16003 89
+ 6245 1
= 16005 371
imp 16006 89
all 16007
imp 16008 89
= 16005 5
imp 16010 89
all 16011
imp 16012 89
imp 7061 16013
imp 16009 16014
+ 6282 1
= 16016 17
imp 16017 89
all 16018
imp 16019 89
= 16016 5
imp 16021 89
all 16022
imp 16023 89
imp 108 16024
imp 16020 16025
all 16026
spec 125 13842 1668
spec 16027 6 16028
spec 16015 13871 16029
= 13842 6
imp 13845 16013
spec 110 13842 1668
spec 16032 6 16033
subst 15639 6 11470 13860 15641
subst 13845 11470 6 16035 13843
mp 16031 16034 16036
mp 16004 16030 16037
= 7 13842
imp 16039 89
all 16040
imp 16041 89
= 737 168
imp 16043 89
all 16044
imp 16045 89
imp 186 7061
imp 16046 16047
spec 7074 193 7075
spec 16048 13871 16049
mp 173 16050 1668
= 193 13871
imp 13870 186
spec 110 193 1668
spec 16053 13871 16054
subst 13874 13871 304 13873 13888
subst 13870 304 13871 16056 13890
mp 16052 16055 16057
mp 16042 16051 16058
mp 16000 16038 16059
mp 15987 15996 16060
intro 16061
gen 16062
gen 16063
mp 341 15982 16064
intro 16065
= 1413 421
imp 16067 89
all 16068
imp 16069 89
* 112 64
= 16071 69
spec 16068 64 1668
* 127 2682
= 16074 1
* 326 5
* 4749 17
= 16077 1364
refl 16076
law 16079
subst 16078 326 17 1668 16080
= 1 16077
spec 6162 5 6163
subst 16082 16076 16071 16083 16080
subst 16075 16076 69 16081 16084
mp 16072 16073 16085
intro 16086
mp 16070 1668 16087
intro 16088
gen 16089
mp 329 1668 16090
intro 16091
dne 16092
intro 16093
gen 16094
gen 16095
gen 16096
mp 338 16066 16097
intro 16098
+ 13405 1
= 16100 69
imp 16101 89
all 16102
imp 16103 89
= 304 13405
imp 16105 89
all 16106
imp 16107 89
= 16100 5
imp 16109 89
all 16110
imp 16111 89
imp 16112 317
imp 16108 16113
spec 15744 13405 15745
spec 16114 59 16115
= 51 13405
= 51 1
imp 16118 317
spec 110 51 1668
spec 16119 13405 16120
= 1 13405
refl 13405
law 16123
subst 16122 13405 51 13420 16124
mp 16117 16121 16125
mp 16108 16116 16126
= 16100 148
imp 16128 89
all 16129
imp 16130 89
imp 317 16131
imp 565 16132
= 10840 4749
imp 16134 89
all 16135
imp 16136 89
imp 108 16137
imp 432 16138
all 16139
spec 10855 5 10856
spec 16140 51 16141
spec 16133 1 16142
mp 313 16143 1668
mp 317 16144 1668
mp 16104 16127 16145
intro 16146
intro 16147
gen 16148
gen 16149
mp 325 16099 16150
intro 16151
imp 97 308
spec 175 0 1668
spec 16153 1 16154
mp 97 16155 12893
gen 16156
mp 309 16152 16157
intro 16158
= 51 240
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 238 16164
imp 16165 89
= 51 259
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 257 16171
imp 16172 89
s 2678
+ 16174 1
= 16175 273
imp 16176 89
all 16177
imp 16178 89
+ 278 2678
= 51 16180
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
imp 16179 16185
imp 16186 89
imp 16173 16187
imp 251 16188
all 16189
all 16190
imp 16166 89
imp 16191 16192
imp 16193 89
imp 16194 89
imp 16166 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
spec 300 51 1668
s 13405
= 232 16202
imp 16203 89
all 16204
imp 16205 89
* 1 16202
+ 16207 51
= 51 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16206 16213
imp 16214 89
* 168 51
s 16216
= 7 16217
imp 16218 89
all 16219
imp 16220 89
* 1 16217
+ 16222 5
= 51 16223
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 16221 16228
imp 16229 89
s 5368
+ 16231 1
* 271 51
s 16233
= 16232 16234
imp 16235 89
all 16236
imp 16237 89
* 1 16234
+ 16239 5368
= 51 16240
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 16238 16245
imp 16246 89
imp 16230 16247
imp 251 16248
all 16249
all 16250
imp 16215 89
imp 16251 16252
imp 16253 89
imp 16254 89
imp 16215 16255
imp 16256 89
spec 16198 51 1668
+ 231 0
= 16259 16202
spec 16204 0 1668
= 16259 1
+ 51 51
= 1 16202
= 16202 1
= 1 16263
= 16263 1
+ 51 0
s 16268
= 16269 193
add0 51
law 16271
refl 16269
law 16273
subst 16270 16268 51 16272 16274
addS 51 0
law 16276
subst 16267 16269 231 16275 16277
refl 16263
law 16279
subst 16266 16263 231 16278 16280
= 16202 193
refl 16202
law 16283
subst 16282 13405 51 13420 16284
subst 16265 231 16263 16281 16285
subst 16264 16202 16263 16286 16284
+ 16263 0
add0 16263
law 16289
= 16259 13876
refl 16259
law 16292
subst 16291 231 16263 16281 16293
subst 16262 16288 16263 16290 16294
subst 16262 16263 16202 16287 16295
mp 16260 16261 16296
intro 16297
mp 16206 1668 16298
* 0 16202
+ 16300 51
= 51 16301
spec 16210 0 1668
= 1 16301
= 16301 1
+ 0 51
spec 3 51 1668
= 16301 13871
= 16300 1
* 0 16263
spec 49 16263 1668
= 16300 48
refl 16300
law 16313
subst 16312 16202 16263 16286 16314
subst 16309 16310 0 16311 16315
refl 16301
law 16317
subst 16308 16300 0 16316 16318
subst 16305 16306 51 16307 16319
subst 16304 16301 51 16320 16318
mp 16302 16303 16321
intro 16322
mp 16212 16299 16323
intro 16324
mp 16215 1668 16325
mp 16251 1668 9279
mp 16215 16327 16325
intro 16328
mp 16254 16326 16329
intro 16330
mp 16257 16258 16331
intro 16332
mp 16200 16201 16333
intro 16334
gen 16335
mp 303 16159 16336
intro 16337
imp 117 89
= 221 220
= 220 2663
= 17 112
imp 16341 16342
imp 13813 16343
= 2663 221
imp 16345 1595
imp 1314 16346
all 16347
spec 226 5 1668
spec 16348 17 16349
spec 16344 1 16350
imp 15771 436
spec 206 17 1668
spec 16352 5 16353
mp 16339 16354 1668
mp 447 16351 16355
* 112 6
= 1 16357
refl 220
law 16359
subst 16358 220 221 1668 16360
mp 16340 16356 16361
subst 3684 5 17 16362 3692
mp 37 1668 16363
intro 16364
= 2663 220
imp 16366 6740
imp 132 16367
= 2660 221
imp 16369 3738
imp 4063 16370
all 16371
spec 226 17 1668
spec 16372 5 16373
spec 16368 1 16374
mp 117 16375 1668
mp 222 16376 1668
mp 37 1668 16377
intro 16378
mp 16339 16365 16379
intro 16380
dne 16381
intro 16382
gen 16383
gen 16384
gen 16385
mp 230 16338 16386
intro 16387
= 15062 0
= 127 128
= 1 11484
refl 5997
law 16392
subst 16391 5997 112 12278 16393
subst 16390 0 1 2655 16394
subst 3788 113 17 1668 16395
intro 16396
= 15635 0
= 11951 0
imp 16399 191
spec 218 64 1668
spec 16400 1 16401
+ 2682 5
= 16403 1
= 1 15780
mulS 1 5
law 16406
refl 15062
law 16408
subst 16405 15062 15635 16407 16409
subst 16404 15062 0 1668 16410
mp 16398 16402 16411
mp 191 16397 16412
intro 16413
+ 16357 15062
+ 16357 0
= 16415 16416
+ 1 15780
= 16418 13876
= 15780 0
imp 16419 16420
+ 1 15785
= 16422 13
= 15785 5
imp 16423 16424
all 16425
spec 46 15062 1668
spec 16426 0 16427
spec 16421 16357 16428
* 127 168
+ 16430 15780
= 16431 1
* 113 6
* 6294 168
= 16434 1
* 17 6
* 112 168
= 16437 1
+ 16430 0
= 1 16439
add0 16357
law 16441
refl 16416
law 16443
subst 16440 16416 16357 16442 16444
= 1 16430
refl 16357
law 16447
subst 16446 16357 16436 1668 16448
subst 16438 16357 16416 16445 16449
* 1 168
= 16434 16451
refl 16433
law 16453
subst 16452 113 17 1668 16454
subst 16435 16436 16416 16450 16455
+ 5368 112
+ 64 16457
+ 1 16458
= 1 16434
* 6241 11470
+ 5 127
* 16462 6212
= 16463 1
+ 1 64
+ 16465 16457
+ 14112 1
+ 5 11951
= 16467 16468
spec 22 64 11255
spec 16469 16457 16470
* 1 11470
* 112 11470
+ 16472 16473
* 5 6212
* 127 6212
+ 16475 16476
= 16477 1
+ 16465 16473
+ 14112 16476
= 16480 16467
= 16476 1
+ 112 5368
spec 11700 5368 11701
+ 12114 148
* 127 51
+ 16486 146
= 16487 1
+ 112 148
+ 127 146
= 16490 128
refl 16489
law 16492
subst 16491 148 5368 5384 16493
= 16487 14397
spec 53 112 1668
refl 16485
law 16497
subst 16495 12114 112 16496 16498
subst 16488 16489 16483 16494 16499
* 127 304
+ 16486 1413
= 16501 16502
spec 14182 51 14183
spec 16503 5 16504
subst 16482 16485 16483 16500 16505
subst 16482 16483 16457 16484 16506
refl 16479
law 16508
subst 16481 16473 16457 16507 16509
+ 1 16476
= 16477 16511
= 16475 1
+ 52 64
+ 11306 2682
+ 1 2682
= 16515 16516
refl 16514
law 16518
subst 16517 52 1 11367 16519
spec 11374 5 11375
subst 16513 16514 16465 16520 16521
refl 16474
law 16523
subst 16512 16472 16465 16522 16524
subst 16478 16479 16466 16510 16525
* 16462 1
+ 59 1413
= 16527 16528
spec 79 112 11385
spec 16529 11470 16530
subst 16464 16474 16466 16526 16531
subst 16464 16466 16459 16471 16532
* 6241 6
* 16462 168
= 16535 16527
refl 16534
law 16537
subst 16536 6 11470 13860 16538
spec 11700 1 11701
subst 16452 113 6241 16540 16454
subst 16435 16534 16461 16539 16541
subst 16435 16461 16459 16533 16542
subst 16460 16433 16459 16543 16454
+ 16457 16465
+ 5352 127
+ 16546 14112
= 16547 1
+ 64 112
+ 1 16549
+ 5368 16550
+ 2682 127
+ 5 16552
+ 5352 16553
= 16554 1
+ 5368 16549
+ 1 16556
+ 5352 16552
+ 5 16558
= 16559 8
+ 5352 11951
+ 2682 13273
= 16561 16562
spec 14289 64 14290
spec 16563 112 16564
refl 16557
law 16566
subst 16560 16556 16458 16565 16567
spec 14289 1 14290
spec 13275 16549 16569
subst 16555 16557 16459 16568 16570
+ 112 16465
+ 5368 16572
+ 127 14112
+ 5352 16574
= 16575 13273
= 16574 1
+ 112 64
+ 1 16578
+ 127 2682
+ 5 16580
= 16581 8
spec 11700 64 11701
refl 16579
law 16584
subst 16582 16578 16549 16583 16585
spec 6277 64 11720
subst 16577 16579 16550 16586 16587
refl 16573
law 16589
subst 16576 16572 16550 16588 16590
+ 16546 1
+ 5352 128
= 16592 16593
+ 869 5
+ 16595 1
= 16596 14285
all 16597
spec 23 5368 1668
spec 16598 112 16599
spec 16594 16465 16600
subst 16548 16573 16551 16591 16601
subst 16548 16551 16459 16571 16602
+ 16457 15062
+ 16546 15780
= 16605 16592
= 15780 1
= 15780 59
subst 16608 6 11470 13860 16409
subst 16607 16472 16465 16522 16609
refl 16604
law 16611
subst 16606 15062 16465 16610 16612
= 16431 16418
= 16430 1
= 16430 1413
subst 16616 6 11470 13860 16448
subst 16615 16473 16457 16507 16617
refl 16415
law 16619
subst 16614 16357 16457 16618 16620
subst 16432 16604 16545 16613 16621
subst 16432 16545 16459 16603 16622
subst 16432 16459 16433 16544 16623
subst 16432 16433 16416 16456 16624
mp 16417 16429 16625
mp 16389 16414 16626
mp 6740 1668 16627
intro 16628
gen 16629
mp 116 1668 16630
intro 16631
dne 16632
intro 16633
intro 16634
gen 16635
gen 16636
gen 16637
mp 227 16388 16638
intro 16639
+ 5 193
= 16641 0
= 193 0
imp 16642 16643
imp 217 16644
all 16645
= 13876 0
imp 16647 1453
ind 217
mp 16648 16649 2223
= 9 0
nz 8
law 16652
s 18
= 16654 1
+ 17 6
= 1 16656
addS 5 1
law 16658
refl 16641
law 16660
subst 16657 16641 9 16659 16661
subst 16655 16641 0 1668 16662
mp 16651 16653 16663
intro 16664
dne 16665
intro 16666
intro 16667
gen 16668
mp 16646 16650 16669
gen 16670
mp 219 16640 16671
intro 16672
spec 7074 1 7075
spec 12887 5 16674
spec 8156 1 8157
mp 108 16676 1668
mp 187 16677 1668
mp 186 16675 16678
mp 204 16679 1668
mp 9260 9261 16680
intro 16681
dne 16682
intro 16683
intro 16684
gen 16685
gen 16686
mp 215 16673 16687
intro 16688
mp 192 2297 1668
= 634 112
imp 16691 89
all 16692
imp 16693 89
spec 16692 1 1668
+ 633 5
= 16696 1
= 1 133
refl 135
law 16699
subst 16698 135 17 1668 16700
subst 6743 17 135 16701 6751
= 16696 128
+ 51 6241
+ 112 193
+ 127 6
= 1 16706
= 16706 1
+ 127 11470
= 16709 1
+ 51 6294
= 16711 304
refl 6273
law 16713
subst 16712 113 6241 16540 16714
+ 127 304
+ 51 128
= 16716 16717
spec 11712 51 11713
spec 16718 1 16719
subst 16710 6273 16704 16715 16720
= 16706 128
refl 16705
law 16723
subst 16722 193 304 13890 16724
subst 16708 6272 16704 16721 16725
subst 16707 16705 16704 16726 16724
+ 6214 1
+ 6270 5
= 16729 1
+ 6270 1
= 16731 16717
spec 13288 112 13289
spec 16732 1 16733
subst 16730 6273 16704 16715 16734
= 16696 13
refl 737
law 16737
subst 16736 371 6214 12288 16738
subst 16697 16728 16704 16735 16739
subst 16697 16704 16705 16727 16740
subst 16703 193 5 14616 16741
subst 16697 135 17 16702 16742
mp 12882 16695 16743
intro 16744
mp 16694 1668 16745
intro 16746
gen 16747
mp 196 16690 16748
intro 16749
dne 16750
mp 12885 1668 16751
intro 16752
= 112 113
subst 16754 0 1 2655 6003
subst 1882 25 5 1668 16755
mp 37 1668 16756
intro 16757
dne 16758
mp 12885 1668 16759
intro 16760
mp 192 16753 16761
intro 16762
dne 16763
mp 12885 1668 16764
intro 16765
gen 16766
mp 107 1668 16767
intro 16768
dne 16769
intro 16770
intro 16771
gen 16772
gen 16773
mp 211 16689 16774
intro 16775
imp 186 89
= 8 168
imp 16778 89
all 16779
imp 16780 89
imp 16777 16781
all 16782
imp 206 16783
all 16784
imp 97 89
imp 16786 15710
all 16787
ind 206
mp 97 1668 12893
intro 16790
dne 16791
intro 16792
gen 16793
mp 16788 16789 16794
= 25 371
imp 16796 89
all 16797
imp 16798 89
spec 175 1 1668
spec 174 17 16800
spec 16352 1 1668
= 634 6
imp 16803 89
all 16804
imp 16805 89
imp 707 16806
spec 175 17 1668
spec 16807 1 16808
mp 121 16809 1668
subst 7071 193 5 14616 16810
mp 12885 1668 16811
intro 16812
mp 360 16802 16813
mp 352 16801 16814
subst 15767 193 5 14616 16815
mp 16799 1668 16816
intro 16817
gen 16818
mp 196 16690 16819
intro 16820
dne 16821
mp 16781 1668 16822
intro 16823
spec 97 6 1668
subst 15694 0 1 2655 16825
mp 16781 1668 16826
intro 16827
mp 192 16824 16828
intro 16829
dne 16830
intro 16831
gen 16832
intro 16833
gen 16834
mp 16785 16795 16835
mp 207 16776 16836
intro 16837
imp 16643 89
= 6 193
imp 16840 89
all 16841
imp 16842 89
imp 16839 16843
imp 198 16844
all 16845
= 0 193
imp 16847 89
all 16848
imp 16849 89
imp 1466 16850
ind 198
dne 4348
intro 16853
mp 16851 16852 16854
= 193 193
spec 16841 1 1668
refl 193
law 16858
mp 16856 16857 16859
intro 16860
intro 16861
intro 16862
gen 16863
mp 16846 16855 16864
mp 199 16838 16865
intro 16866
mp 186 16675 1668
spec 110 1 1668
spec 109 5 16869
subst 3684 5 1 1668 3692
mp 1662 16870 16871
mp 204 16868 16872
mp 9260 9261 16873
intro 16874
intro 16875
gen 16876
gen 16877
mp 190 16867 16878
intro 16879
nz 1
law 16881
= 16641 13846
+ 1 6
= 16884 13876
= 6 0
imp 16885 16886
+ 1 168
= 16888 13
= 168 5
imp 16889 16890
all 16891
spec 46 193 1668
spec 16892 0 16893
spec 16887 5 16894
= 16656 1
= 1 5996
refl 13846
law 16898
subst 16897 13846 5 13850 16899
subst 13826 5 13846 16900 1668
+ 17 11470
= 16902 1
+ 17 304
= 16904 13835
spec 11554 51 11555
spec 16905 1 16906
subst 16903 12742 13823 13833 16907
= 16656 25
subst 16909 193 304 13890 16661
subst 16896 12741 13823 16908 16910
subst 16896 13823 7 13865 16911
subst 16896 7 13846 16901 16912
mp 16883 16895 16913
mp 16643 16882 16914
mp 89 1668 16915
intro 16916
gen 16917
mp 179 1668 16918
intro 16919
dne 16920
intro 16921
gen 16922
mp 182 16880 16923
intro 16924
spec 16044 1 1668
+ 371 5
= 16927 193
= 1 135
refl 25
law 16930
subst 16929 25 5 1668 16931
subst 3684 5 25 16932 3692
= 16927 1
+ 51 42
s 25
s 135
= 1 16937
= 16937 1
+ 42 51
+ 5 112
+ 16941 51
= 16942 1
+ 1 6212
spec 12743 17 12745
+ 1 6240
+ 5 6245
= 16947 8
refl 16946
law 16949
subst 16948 6240 6212 6244 16950
+ 16941 1
= 16952 11552
spec 22 17 11255
spec 16953 51 16954
subst 16943 16946 16944 16951 16955
subst 16943 16944 16935 16945 16956
s 42
= 1 16942
+ 42 0
s 16960
+ 16941 0
s 16962
= 16963 193
add0 42
law 16965
refl 16961
law 16967
subst 16964 16960 42 16966 16968
addS 42 0
law 16970
subst 16943 16961 16958 16969 16971
refl 16940
law 16973
subst 16959 16940 16958 16972 16974
= 16937 193
spec 6242 1 6243
refl 16936
law 16978
subst 16976 25 42 16977 16979
subst 16939 16958 16940 16975 16980
subst 16939 16940 16935 16957 16981
subst 16938 16936 16935 16982 16979
+ 6214 5
= 16984 1
+ 51 135
= 16986 304
refl 13835
law 16988
subst 16987 25 42 16977 16989
= 16728 6273
spec 13288 17 13289
spec 16991 1 16992
subst 16985 13835 16935 16990 16993
= 16927 13
refl 169
law 16996
subst 16995 168 6212 6260 16997
subst 16934 13834 16935 16994 16998
subst 16934 16935 16936 16983 16999
subst 16928 25 5 16933 17000
mp 170 16926 17001
intro 17002
mp 16046 1668 17003
intro 17004
gen 17005
mp 107 1668 17006
intro 17007
dne 17008
intro 17009
gen 17010
gen 17011
mp 176 16925 17012
intro 17013
spec 130 1 1668
+ 113 5
= 17016 18
= 6295 113
= 6294 112
imp 17018 17019
= 8711 8
= 8710 5
imp 17021 17022
all 17023
spec 40 113 1668
spec 17024 17 17025
spec 17020 5 17026
+ 6294 17
= 17028 1
+ 1 16941
+ 133 5
= 1 17031
= 17031 1
+ 6207 5
= 17034 1
+ 5 6241
spec 32 112 11570
+ 17 6294
= 17038 25
refl 11552
law 17040
subst 17039 113 6241 16540 17041
+ 6207 1
+ 17 128
= 17043 17044
spec 11213 112 11214
spec 17045 1 17046
subst 17035 11552 17036 17042 17047
subst 17035 17036 17030 17037 17048
= 17031 13
spec 11700 5 11701
refl 159
law 17052
subst 17050 135 16941 17051 17053
subst 17033 16952 17030 17049 17054
subst 17032 159 17030 17055 17053
+ 6241 5
+ 16462 17
= 17058 1
+ 1 135
+ 5 133
= 17061 8
refl 17060
law 17063
subst 17062 135 16941 17051 17064
+ 16462 1
= 17066 6276
spec 22 112 11255
spec 17067 5 17068
subst 17059 17060 17030 17065 17069
= 17028 42
refl 17016
law 17072
subst 17071 113 6241 16540 17073
subst 17029 17057 17030 17070 17074
subst 17029 17030 159 17056 17075
subst 17029 159 18 1668 17076
mp 17017 17027 17077
mp 114 17015 17078
intro 17079
mp 132 1668 17080
intro 17081
gen 17082
mp 162 1668 17083
intro 17084
dne 17085
intro 17086
gen 17087
gen 17088
gen 17089
mp 167 17014 17090
intro 17091
+ 1123 1
= 17093 146
imp 17094 89
all 17095
imp 17096 89
+ 6066 1
= 17098 1123
imp 17099 89
all 17100
imp 17101 89
+ 5368 1413
+ 1123 17103
= 17104 146
spec 17100 17103 1668
+ 5352 64
+ 6066 17107
= 17108 1043
= 1 11101
refl 547
law 17111
subst 17110 547 127 1668 17112
subst 3546 127 547 17113 3548
* 11101 5
+ 5352 17115
+ 6066 17116
* 11101 1
= 17117 17118
= 1 6294
refl 113
law 17121
subst 17120 113 17 1668 17122
subst 6743 17 113 17123 6751
= 17117 1
+ 5368 869
+ 2400 17126
+ 64 17127
* 547 113
* 11101 6294
= 1 17130
= 17130 1
+ 5 267
* 17133 6241
+ 17 584
* 17135 16462
= 17136 1
+ 64 5368
+ 2400 869
+ 17138 17139
+ 2682 5352
+ 922 7602
+ 17141 17142
= 17143 1
+ 5368 17139
+ 64 17145
+ 5352 17142
+ 2682 17147
= 17148 11951
+ 5352 11183
+ 922 13273
= 17150 17151
spec 14289 2400 14290
spec 17152 869 17153
refl 17146
law 17155
subst 17149 17145 17127 17154 17156
+ 17141 1
= 17158 16562
spec 12061 5368 12062
spec 17159 17139 17160
subst 17144 17146 17128 17157 17161
* 5 6241
* 267 6241
+ 17163 17164
* 17 16462
* 584 16462
+ 17166 17167
= 17168 1
+ 17138 17164
+ 17141 17167
= 17171 17158
= 17167 1
+ 1268 1123
+ 7478 6066
= 17175 1
+ 2400 1123
+ 922 6066
= 17178 11183
spec 11781 112 11782
refl 17177
law 17181
subst 17179 1123 869 17180 17182
+ 1 6066
= 17175 17184
refl 17174
law 17186
subst 17185 1268 2400 11783 17187
subst 17176 17177 17139 17183 17188
* 584 8
+ 7478 1539
= 17190 17191
* 591 8
* 591 5
+ 17194 1937
= 17193 17195
all 17196
spec 74 267 1668
spec 17197 1 17198
spec 17192 112 17199
subst 17173 17174 17139 17189 17200
refl 17170
law 17202
subst 17172 17164 17139 17201 17203
+ 1 17167
= 17168 17205
= 17166 1
+ 59 5368
+ 69 5352
= 17209 14134
refl 17208
law 17211
subst 17210 59 64 13333 17212
spec 11323 1 11324
spec 72 112 17214
subst 17207 17208 17138 17213 17215
refl 17165
law 17217
subst 17206 17163 17138 17216 17218
subst 17169 17170 17140 17204 17219
* 17135 1
+ 70 1539
= 17221 17222
* 135 1
+ 326 59
= 17224 17225
all 17226
spec 80 5 1668
spec 17227 267 17228
spec 17223 6241 17229
subst 17137 17165 17140 17220 17230
subst 17137 17140 17128 17162 17231
* 17133 113
* 17135 6294
= 17234 17221
refl 17233
law 17236
subst 17235 113 6241 16540 17237
* 1 6294
= 17130 17239
spec 11415 5 11416
refl 17129
law 17242
subst 17240 547 17133 17241 17243
subst 17132 17233 17134 17238 17244
subst 17132 17134 17128 17232 17245
subst 17131 17129 17128 17246 17243
+ 2400 5368
+ 64 17248
+ 869 17249
+ 922 5352
+ 2682 17251
+ 7602 17252
= 17253 1
+ 869 17248
+ 64 17255
+ 7602 17251
+ 2682 17257
= 17258 11951
= 17257 1
+ 869 5368
+ 2400 17261
+ 7602 5352
+ 922 17263
= 17264 11183
+ 7602 1
+ 1 7602
= 17266 17267
spec 15 869 1668
spec 17268 5368 17269
refl 17262
law 17271
subst 17265 17261 17126 17270 17272
+ 7602 11183
+ 922 17266
= 17274 17275
+ 7629 8
+ 7629 1
+ 5 17278
= 17277 17279
all 17280
spec 34 869 1668
spec 17281 2400 17282
spec 17276 5368 17283
subst 17260 17262 17127 17273 17284
refl 17256
law 17286
subst 17259 17255 17127 17285 17287
+ 7602 11951
+ 2682 17266
= 17289 17290
spec 17281 64 17282
spec 17291 17248 17292
subst 17254 17256 17128 17288 17293
* 547 1
+ 5368 17295
+ 869 17296
+ 7602 17116
= 17298 17266
= 17116 1
+ 64 2400
+ 5368 17301
+ 2682 922
+ 5352 17303
= 17304 1
+ 5368 2400
+ 64 17306
+ 5352 922
+ 2682 17308
= 17309 11951
spec 14135 2400 14136
refl 17307
law 17312
subst 17310 17306 17248 17311 17313
spec 16563 2400 16564
subst 17305 17307 17249 17314 17315
= 17116 13273
= 17115 1
* 17133 1
* 17135 5
= 17320 1
+ 59 1268
+ 69 7478
= 17323 1
+ 64 1268
+ 2682 7478
= 17326 11951
refl 17325
law 17328
subst 17327 1268 2400 11783 17329
= 17323 11787
refl 17322
law 17332
subst 17331 59 64 13333 17333
subst 17324 17325 17301 17330 17334
spec 17223 1 17229
subst 17321 17322 17301 17335 17336
= 17115 64
refl 17295
law 17339
subst 17338 547 17133 17241 17340
subst 17318 17319 17301 17337 17341
refl 17296
law 17343
subst 17317 17295 17301 17342 17344
subst 17300 17302 17249 17316 17345
refl 17297
law 17347
subst 17299 17296 17249 17346 17348
+ 1 17116
= 17117 17350
+ 1123 17296
refl 17352
law 17353
subst 17351 1123 869 17180 17354
subst 17125 17297 17250 17349 17355
subst 17125 17250 17128 17294 17356
subst 17125 17128 17129 17247 17357
subst 17119 113 17 17124 17358
subst 17109 547 127 17114 17359
mp 17105 17106 17360
intro 17361
mp 17102 1668 17362
intro 17363
gen 17364
mp 116 1668 17365
intro 17366
dne 17367
mp 17097 1668 17368
intro 17369
gen 17370
mp 131 1668 17371
intro 17372
dne 17373
intro 17374
intro 17375
gen 17376
gen 17377
gen 17378
gen 17379
mp 158 17092 17380
intro 17381
+ 6204 1
= 17383 133
imp 17384 89
all 17385
imp 17386 89
+ 1126 1
= 17388 6204
imp 17389 89
all 17390
imp 17391 89
+ 6204 8
= 17393 133
spec 17390 8 1668
+ 1126 18
= 17396 6241
+ 11101 1
= 17396 17398
= 17396 1
+ 5 6267
+ 1 17401
+ 547 113
+ 11101 6294
= 1 17404
= 17404 1
+ 17133 6241
+ 17135 16462
= 17408 1
+ 1 6267
+ 5 17410
spec 32 6267 11570
+ 267 6241
+ 5 17413
+ 584 16462
+ 17 17415
= 17416 25
= 17415 1
+ 1 6204
+ 5 1126
= 17420 8
spec 11415 112 11416
refl 17419
law 17423
subst 17421 6204 6267 17422 17424
+ 591 8
+ 5 1886
= 17426 17427
all 17428
spec 34 267 1668
spec 17429 1 17430
spec 6232 112 17431
subst 17418 17419 17410 17425 17432
refl 17414
law 17434
subst 17417 17413 17410 17433 17435
+ 17135 1
+ 17 1488
= 17437 17438
spec 11213 267 11214
spec 17439 6241 17440
subst 17409 17414 17411 17436 17441
subst 17409 17411 17402 17412 17442
+ 17133 113
+ 17135 6294
= 17445 17437
refl 17444
law 17447
subst 17446 113 6241 16540 17448
+ 1 6294
= 17404 17450
refl 17403
law 17452
subst 17451 547 17133 17241 17453
subst 17406 17444 17407 17449 17454
subst 17406 17407 17402 17443 17455
subst 17405 17403 17402 17456 17453
+ 6267 13
+ 127 584
+ 17459 11264
= 17460 1
+ 1 17133
+ 112 17462
+ 5 17135
+ 127 17464
= 17465 1
+ 112 17133
+ 1 17467
+ 127 17135
+ 5 17469
= 17470 8
+ 127 25
= 17472 17044
spec 11712 5 11713
spec 17473 267 17474
refl 17468
law 17476
subst 17471 17467 17401 17475 17477
spec 6277 17133 11720
subst 17466 17468 17402 17478 17479
+ 267 13
+ 112 17481
+ 584 11264
+ 127 17483
= 17484 128
= 17483 1
+ 1 547
+ 5 11101
= 17488 8
refl 17487
law 17490
subst 17489 547 17133 17241 17491
spec 6232 5 17431
subst 17486 17487 17462 17492 17493
refl 17482
law 17495
subst 17485 17481 17462 17494 17496
+ 17459 1
+ 127 1488
= 17498 17499
+ 547 1
= 17501 11709
all 17502
spec 23 112 1668
spec 17503 267 17504
spec 17500 13 17505
subst 17461 17482 17463 17497 17506
subst 17461 17463 17402 17480 17507
+ 6267 8
+ 17459 18
= 17510 17498
refl 17509
law 17512
subst 17511 8 13 11512 17513
+ 1 18
= 17396 17515
refl 17393
law 17517
subst 17516 6204 6267 17422 17518
subst 17400 17509 17458 17514 17519
subst 17400 17458 17402 17508 17520
subst 17400 17402 17403 17457 17521
subst 17399 113 17 17124 17522
subst 17397 547 127 17114 17523
mp 17394 17395 17524
intro 17525
mp 17392 1668 17526
intro 17527
gen 17528
mp 116 1668 17529
intro 17530
dne 17531
mp 17387 1668 17532
intro 17533
gen 17534
mp 131 1668 17535
intro 17536
dne 17537
intro 17538
intro 17539
gen 17540
gen 17541
gen 17542
gen 17543
mp 145 17382 17544
intro 17545
= 6275 17
spec 3825 8 1668
+ 267 18
= 17549 1
= 17549 13
= 1 8710
subst 17552 6294 112 1668 8832
refl 112
law 17554
subst 13076 112 6294 17553 17555
+ 1 16462
+ 8710 5
= 1 17558
= 17558 1
+ 9016 5
= 17561 1
+ 5 10081
spec 32 127 11570
+ 17 547
= 17565 25
spec 6221 1 6222
refl 6276
law 17568
subst 17566 128 10081 17567 17569
+ 9016 1
+ 17 1329
= 17571 17572
spec 11213 127 11214
spec 17573 1 17574
subst 17562 6276 17563 17570 17575
subst 17562 17563 17557 17564 17576
= 17558 13
spec 6221 5 6222
refl 6295
law 17580
subst 17578 6294 16462 17579 17581
subst 17560 17066 17557 17577 17582
subst 17559 6295 17557 17583 17581
+ 127 13
+ 267 11264
= 17586 1
+ 5 8710
= 17588 8
refl 17450
law 17590
subst 17589 6294 16462 17579 17591
spec 6233 1 6234
spec 11711 5 17593
subst 17587 17450 17557 17592 17594
= 17549 1329
refl 6275
law 17597
subst 17596 8 13 11512 17598
subst 17550 17585 17557 17595 17599
subst 17550 17557 6295 17584 17600
subst 17551 6294 112 17556 17601
subst 17550 113 17 17124 17602
mp 17547 17548 17603
intro 17604
mp 3827 1668 17605
intro 17606
gen 17607
mp 116 1668 17608
intro 17609
dne 17610
mp 1314 1668 17611
intro 17612
gen 17613
mp 116 1668 17614
intro 17615
dne 17616
intro 17617
intro 17618
gen 17619
gen 17620
gen 17621
mp 126 17546 17622
intro 17623
= 13846 1
spec 106 0 1668
= 5996 1
subst 17627 5 1 1668 13850
mp 17625 17626 17628
intro 17629
intro 17630
gen 17631
gen 17632
mp 111 17624 17633
intro 17634
= 13871 193
spec 100 51 1668
= 1 6
subst 17638 193 304 13890 16859
subst 13875 304 193 17639 13873
mp 17636 17637 17640
intro 17641
gen 17642
mp 103 17635 17643
intro 17644
spec 95 1 1668
spec 3 1 1668
mp 3 17646 17647
intro 17648
gen 17649
mp 98 17645 17650
intro 17651
= 13876 1
spec 90 0 1668
mp 17653 17654 13880
intro 17655
gen 17656
mp 93 17652 17657
intro 17658
* 69 193
* 17 221
= 17660 17661
imp 84 17662
all 17663
* 59 0
* 1 0
* 5 17666
= 17665 17667
ind 84
* 69 0
= 17670 1
* 5 0
* 17 0
= 17673 70
= 1 17672
mul0 1
law 17676
refl 17666
law 17678
subst 17675 17666 0 17677 17679
refl 17672
law 17681
subst 17674 0 17666 17680 17682
= 1 17673
mul0 5
law 17685
subst 17684 17672 0 17686 17682
subst 2298 17672 17667 17683 17687
mul0 59
law 17689
subst 17671 0 17667 17688 17690
mp 17668 17669 17691
* 421 6
= 17693 1
+ 82 69
* 421 5
+ 17696 421
= 17697 1
+ 83 69
+ 14538 421
= 17700 1
+ 59 5
* 17 17702
+ 69 17
* 112 17704
= 17705 326
= 1 16436
mulS 5 1
law 17708
refl 221
law 17710
subst 17707 221 17702 17709 17711
refl 17703
law 17713
subst 17706 17702 221 17712 17714
= 1 17705
+ 69 1
* 112 17717
+ 14538 326
= 17718 17719
spec 12127 59 12128
spec 17720 5 17721
subst 17716 17703 17699 17722 17714
subst 17701 17703 17661 17715 17723
= 17697 13629
refl 17695
law 17726
subst 17725 82 83 1668 17727
subst 17698 17699 17661 17724 17728
mulS 69 1
law 17730
subst 17694 17695 17661 17729 17731
intro 17732
gen 17733
mp 17664 17692 17734
gen 17735
gen 17736
mp 87 17659 17737
intro 17738
+ 112 17
* 17740 5
= 17741 1
* 1 18
* 5 17740
= 17744 1
+ 1364 64
+ 5368 2682
= 17747 1
+ 70 64
+ 148 2682
+ 148 1
= 17750 17751
spec 66 1 1668
spec 65 5 17753
refl 17749
law 17755
subst 17752 64 59 17754 17756
= 17747 16516
spec 65 17 17753
refl 17746
law 17760
subst 17758 1364 70 17759 17761
subst 17748 17749 77 17757 17762
* 5 113
+ 5368 59
= 17764 17765
spec 73 17 11359
spec 17766 5 17767
subst 17745 17746 77 17763 17768
* 17740 1
* 1 17740
= 17770 17771
spec 66 18 1668
spec 17772 1 17773
subst 17742 17743 77 17769 17774
gen 17775
gen 17776
gen 17777
mp 81 17739 17778
intro 17779
* 17 16641
+ 69 220
= 17781 17782
imp 72 17783
all 17784
* 5 13876
+ 59 17672
= 17786 17787
ind 72
* 17 13846
= 17790 1
= 69 1
+ 59 0
+ 69 0
= 17794 17717
refl 17793
law 17796
subst 17795 0 17672 17687 17797
= 1 17794
add0 59
law 17800
subst 17799 17793 59 17801 17797
subst 17792 17793 17787 17798 17802
= 17790 70
refl 17786
law 17805
subst 17804 13876 1 13880 17806
subst 17791 59 17787 17803 17807
mp 17788 17789 17808
* 112 16656
= 17810 1
* 17 9
* 112 16654
= 17813 1
+ 68 17
* 112 18
+ 17816 112
= 17817 1
+ 71 17
+ 421 148
+ 17820 112
= 17821 1
+ 70 17
+ 69 17823
+ 148 112
+ 421 17825
+ 421 1
= 17826 17827
mulS 17 1
law 17829
subst 16358 220 17823 17830 16360
refl 17824
law 17832
subst 17828 17823 220 17831 17833
+ 17820 1
+ 421 17751
= 17835 17836
+ 5350 5
+ 17838 1
+ 5350 8
= 17839 17840
all 17841
spec 23 69 1668
spec 17842 70 17843
spec 17837 17 17844
subst 17822 17824 17782 17834 17845
= 17817 6241
refl 17815
law 17848
subst 17847 68 71 1668 17849
subst 17818 17819 17782 17846 17850
mulS 17 8
law 17852
subst 17814 17815 17782 17851 17853
= 17810 326
refl 17781
law 17856
subst 17855 16641 9 16659 17857
subst 17811 17812 17782 17854 17858
intro 17859
gen 17860
mp 17785 17809 17861
gen 17862
gen 17863
mp 75 17780 17864
intro 17865
= 221 15397
imp 65 17867
all 17868
= 17666 48
ind 65
= 17672 1
* 0 5
= 1 17873
spec 49 1 1668
refl 48
law 17876
subst 17874 48 0 17875 17877
subst 17872 0 48 17878 17677
mp 17870 17871 17879
= 16436 1
= 17704 1
+ 64 5
* 6 17
= 1 17884
spec 62 1 1668
spec 61 5 17886
refl 15397
law 17888
subst 17885 15397 17883 17887 17889
= 17704 42
refl 17702
law 17892
subst 17891 59 64 1668 17893
subst 17882 17883 15397 17890 17894
subst 17881 17702 15397 17895 17709
intro 17896
gen 17897
mp 17869 17880 17898
gen 17899
mp 67 17866 17900
intro 17901
* 6 193
+ 221 193
= 17903 17904
imp 61 17905
all 17906
+ 17666 0
= 15520 17908
ind 61
= 15524 1
+ 17672 0
= 1 17912
add0 17666
law 17914
refl 17908
law 17916
subst 17913 17908 17666 17915 17917
subst 2298 17666 17908 17918 17680
subst 17911 0 17908 17919 15528
mp 17909 17910 17920
* 168 6
= 17922 1
+ 14099 168
= 17924 1
+ 60 6
+ 69 5
+ 17927 168
= 17928 1
+ 60 5
s 17930
+ 17927 17
s 17932
= 17933 1
+ 17702 1
s 17935
+ 17704 5
s 17937
= 17938 1
+ 17702 193
+ 17704 6
= 17941 16884
refl 17940
law 17943
subst 17942 17702 221 17712 17944
= 1 17941
addS 17702 1
law 17947
subst 17946 17940 17936 17948 17944
subst 17939 17940 17904 17945 17949
= 17933 193
+ 17927 1
+ 17717 5
= 17952 17953
+ 517 1
+ 17827 5
= 17955 17956
all 17957
spec 29 59 1668
spec 17958 1 17959
spec 17954 5 17960
refl 17931
law 17962
subst 17951 17930 17935 17961 17963
subst 17934 17936 17904 17950 17964
addS 60 5
law 17966
subst 17929 17931 17904 17965 17967
= 17924 16888
subst 17969 58 60 1668 15648
subst 17925 17926 17904 17968 17970
mulS 6 1
law 17972
subst 17923 15646 17904 17971 17973
intro 17974
gen 17975
mp 17907 17921 17976
gen 17977
mp 63 17902 17978
intro 17979
* 51 193
= 17981 193
imp 56 17982
all 17983
* 51 0
= 17985 0
ind 56
mul0 51
law 17988
mp 17986 17987 17989
* 51 6
= 17991 1
+ 55 51
+ 233 51
= 17994 1
+ 55 0
s 17996
+ 233 0
s 17998
= 17999 1
s 55
= 234 193
refl 18001
law 18003
subst 18002 55 1 1668 18004
= 17999 193
add0 55
law 18007
refl 17997
law 18009
subst 18006 17996 55 18008 18010
subst 18000 18001 193 18005 18011
addS 55 0
law 18013
subst 17995 17997 193 18012 18014
mulS 51 1
law 18016
subst 17992 17993 193 18015 18017
intro 18018
gen 18019
mp 17984 17990 18020
mp 57 17980 18021
intro 18022
= 11306 1
+ 17666 1
+ 17672 5
= 18026 1
= 18026 13
refl 18025
law 18029
subst 18028 17666 0 17677 18030
subst 18027 2 1 17647 18031
mulS 1 0
law 18033
subst 18024 18025 1 18032 18034
gen 18035
mp 54 18023 18036
intro 18037
* 0 193
= 18039 0
imp 49 18040
all 18041
* 0 0
= 18043 0
ind 49
mul0 0
law 18046
mp 18044 18045 18047
* 0 6
= 18049 1
+ 48 0
+ 17873 0
= 18052 1
add0 48
law 18054
subst 18053 48 0 1668 18055
mulS 0 1
law 18057
subst 18050 18051 0 18056 18058
intro 18059
gen 18060
mp 18042 18048 18061
mp 50 18038 18062
intro 18063
= 113 25
imp 18065 6740
= 128 8
imp 18067 3738
all 18068
spec 40 17 1668
spec 18069 5 18070
spec 18066 1 18071
= 135 1
= 16941 1
spec 14 5 13872
subst 18074 13 8 18075 1668
subst 18073 42 8 18076 16977
mp 36 18072 18077
intro 18078
gen 18079
gen 18080
gen 18081
mp 47 18064 18082
intro 18083
+ 17 193
= 18085 16641
imp 18086 37
imp 38 18087
all 18088
= 13846 13876
imp 18090 104
ind 38
subst 17627 13876 1 13880 1668
subst 1625 13846 1 18093 16900
intro 18094
mp 18091 18092 18095
= 16936 9
inj 25 8
law 18098
+ 112 6
= 18100 1
subst 18101 16641 9 16659 1668
= 1 18100
addS 17 1
law 18104
refl 18085
law 18106
subst 18103 18085 16936 18105 18107
subst 16939 18085 9 18102 18108
mp 18097 18099 18109
mp 36 1668 18110
intro 18111
intro 18112
gen 18113
mp 18089 18096 18114
gen 18115
gen 18116
mp 41 18084 18117
intro 18118
+ 112 18
= 18120 1
+ 17740 5
= 18122 1
+ 11264 1
+ 17 112
+ 18125 1
= 18126 11978
spec 11213 17 11214
spec 18127 1 18128
= 18122 13
spec 6242 5 6243
refl 19
law 18132
subst 18130 18 11264 18131 18133
subst 18123 18124 31 18129 18134
= 1 18122
+ 17740 1
= 18137 11977
spec 6297 5 6298
spec 18138 1 18139
subst 18136 19 20 18140 18133
subst 18121 19 31 18135 18141
gen 18142
gen 18143
gen 18144
mp 35 18119 18145
intro 18146
+ 17 13
+ 135 17
= 1 18149
spec 6297 1 6298
spec 11212 5 18151
refl 26
law 18153
subst 18150 26 18148 18152 18154
= 18120 113
refl 20
law 18157
subst 18156 8 13 11512 18158
subst 18121 18148 26 18155 18159
subst 18123 20 26 18160 18140
gen 18161
gen 18162
gen 18163
mp 30 18147 18164
intro 18165
+ 18 193
+ 17 16641
= 18167 18168
imp 21 18169
all 18170
+ 8 0
+ 5 13876
= 18172 18173
ind 21
+ 18 0
= 18176 1
= 18 25
= 1 13846
refl 13876
law 18180
subst 18179 13876 1 13880 18181
refl 8
law 18183
subst 18178 1 13876 18182 18184
add0 8
law 18186
subst 18177 8 18173 18185 18187
mp 18174 18175 18188
+ 17740 6
= 18190 1
s 19
s 18122
= 18193 1
s 20
s 18120
= 18196 1
+ 17 9
+ 112 16654
= 18199 113
refl 18198
law 18201
subst 18200 9 16641 16662 18202
= 1 18199
addS 17 8
law 18205
subst 18204 18198 18195 18206 18202
subst 18197 18198 18168 18203 18207
= 18193 193
refl 18192
law 18210
subst 18209 19 20 1668 18211
subst 18194 18195 18168 18208 18212
addS 18 1
law 18214
subst 18191 18192 18168 18213 18215
intro 18216
gen 18217
mp 18171 18189 18218
gen 18219
gen 18220
mp 24 18166 18221
intro 18222
= 16641 13818
imp 14 18224
all 18225
= 13876 2
ind 14
+ 0 5
= 1 18229
refl 2
law 18231
subst 18230 2 1 17647 18232
subst 17625 1 2 18233 13880
mp 18227 18228 18234
s 13
= 1 13821
spec 11 1 1668
spec 10 5 18238
subst 18237 13818 18236 18239 13892
= 16654 193
refl 9
law 18242
subst 18241 8 13 1668 18243
subst 16655 18236 13818 18240 18244
subst 16896 9 13818 18245 16659
intro 18246
gen 18247
mp 18226 18235 18248
gen 18249
mp 16 18223 18250
intro 18251
+ 6 193
s 16641
= 18253 18254
imp 10 18255
all 18256
+ 193 0
= 18258 13877
ind 10
+ 6 0
= 18261 1
subst 16840 1 13876 18182 16859
add0 193
law 18264
subst 18262 193 13877 18263 18265
mp 18259 18260 18266
+ 168 6
= 18268 1
s 7
s 13824
= 18271 1
s 9
s 16654
= 18274 193
refl 18273
law 18276
subst 18275 9 16641 16662 18277
= 18271 193
refl 18270
law 18280
subst 18279 7 9 1668 18281
subst 18272 18273 18254 18278 18282
addS 6 1
law 18284
subst 18269 18270 18254 18283 18285
intro 18286
gen 18287
mp 18257 18267 18288
gen 18289
mp 12 18252 18290
intro 18291
+ 0 193
= 18293 193
imp 3 18294
all 18295
+ 0 0
= 18297 0
ind 3
add0 0
law 18300
mp 18298 18299 18301
+ 0 6
= 18303 1
s 2
s 18229
= 18306 193
refl 18305
law 18308
subst 18307 2 1 1668 18309
addS 0 1
law 18311
subst 18304 18305 193 18310 18312
intro 18313
gen 18314
mp 18296 18302 18315
mp 4 18292 18316"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n2) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n1))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((n4 * n2) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n2)) → False))))))) → (n2 = n1))))))) :=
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
