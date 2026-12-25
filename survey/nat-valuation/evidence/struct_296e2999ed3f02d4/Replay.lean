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
v n1
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
* 3 13
+ 18 1
= 5 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 17 24
imp 25 7
s 5
+ 27 3
v n7
= 28 29
imp 30 7
all 31
imp 32 7
s 11
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 11
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n8
* 11 53
s 54
+ 55 3
s 27
* 57 36
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 33 73
all 74
all 75
s 43
+ 77 3
v n5
s 79
* 80 11
s 81
= 78 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 43
= 5 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 95 7
imp 76 96
imp 97 7
imp 98 7
imp 26 99
imp 100 7
imp 101 7
all 102
imp 103 7
imp 104 7
all 105
imp 106 7
+ 79 3
= 108 1
imp 109 7
all 110
imp 111 7
= 11 0
imp 112 113
= 5 0
imp 115 113
v n10
* 11 117
s 118
+ 119 3
= 120 59
imp 121 7
all 122
imp 123 7
+ 64 118
= 43 125
imp 126 7
all 127
imp 128 7
imp 129 7
imp 124 130
imp 131 7
imp 52 132
imp 33 133
all 134
all 135
s 36
+ 137 3
= 138 82
imp 139 7
all 140
imp 141 7
+ 87 36
= 5 143
imp 144 7
all 145
imp 146 7
imp 147 7
imp 142 148
imp 149 7
imp 150 7
imp 136 151
imp 152 7
imp 153 7
imp 26 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 159 7
all 160
imp 161 7
* 3 11
= 163 36
imp 164 7
imp 162 165
imp 166 7
imp 167 7
all 168
imp 169 7
= 4 79
imp 171 7
all 172
imp 173 7
imp 115 7
* 79 3
= 176 11
imp 177 7
all 178
imp 179 7
imp 180 7
imp 175 181
imp 174 182
imp 183 7
imp 170 184
imp 185 7
imp 186 7
imp 116 187
imp 188 7
imp 189 7
imp 114 190
imp 191 7
imp 192 7
all 193
imp 194 7
= 3 5
imp 195 196
imp 107 197
all 198
all 199
= 3 0
imp 112 201
imp 115 201
v n6
= 28 204
imp 205 7
all 206
imp 207 7
imp 208 133
all 209
all 210
* 77 11
s 212
= 138 213
imp 214 7
all 215
imp 216 7
* 3 213
+ 218 36
= 5 219
imp 220 7
all 221
imp 222 7
imp 223 7
imp 217 224
imp 225 7
imp 226 7
imp 211 227
imp 228 7
imp 229 7
imp 26 230
imp 231 7
imp 232 7
all 233
imp 234 7
imp 235 7
all 236
imp 237 7
* 3 5
= 239 36
imp 240 7
imp 238 241
imp 242 7
imp 243 7
all 244
imp 245 7
= 176 5
imp 247 7
all 248
imp 249 7
imp 250 7
imp 175 251
imp 174 252
imp 253 7
imp 246 254
imp 255 7
imp 256 7
imp 203 257
imp 258 7
imp 259 7
imp 202 260
imp 261 7
imp 262 7
all 263
imp 264 7
= 3 1
imp 265 266
imp 107 267
all 268
all 269
imp 270 7
imp 200 271
imp 272 7
imp 10 273
all 274
all 275"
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
imp 1599 89
all 1609
imp 1610 89
= 1 17
imp 1611 1612
all 1613
imp 1434 1614
all 1615
all 1616
all 1617
all 1618
imp 865 322
all 1620
all 1621
imp 322 1622
all 1623
imp 197 113
imp 917 1625
all 1626
all 1627
= 48 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 196
all 1633
imp 361 109
imp 917 1635
all 1636
all 1637
= 59 51
imp 1639 89
all 1640
imp 1641 89
imp 1642 970
all 1643
imp 196 1405
= 52 5
imp 1646 89
imp 1047 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 331 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 197 1657
imp 1470 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1645 1663
imp 1664 89
imp 1665 89
imp 1457 1666
imp 1667 89
imp 865 1668
imp 1470 1669
all 1670
all 1671
all 1672
= 237 17
imp 1674 89
all 1675
imp 1676 89
imp 1338 1405
imp 1269 1408
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1224 1278
imp 1238 1684
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1407 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1612
imp 1083 1698
all 1699
all 1700
imp 1677 1701
all 1702
all 1703
imp 1214 322
imp 1393 1705
all 1706
all 1707
all 1708
all 1709
all 1710
= 17 1
imp 1599 1712
imp 1560 1713
all 1714
all 1715
all 1716
all 1717
all 1718
all 1719
imp 1497 196
imp 1499 196
imp 760 1517
all 1723
all 1724
imp 1725 854
imp 1726 89
imp 1727 89
imp 252 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 1369 272
imp 1737 89
imp 1736 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 1544 17
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1543 1748
imp 1542 1749
imp 1750 89
imp 1743 1751
imp 1752 89
imp 1753 89
imp 1722 1754
imp 1755 89
imp 1756 89
imp 1721 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1 5
imp 1762 1763
all 1764
imp 1434 1765
all 1766
all 1767
all 1768
all 1769
imp 1405 1612
imp 1434 1771
all 1772
all 1773
all 1774
all 1775
= 25 51
imp 1777 89
all 1778
imp 1779 89
imp 1404 196
imp 1223 196
= 1369 117
imp 1783 89
imp 1119 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
= 1418 17
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1224 1794
imp 1417 1795
imp 1796 89
imp 1789 1797
imp 1798 89
imp 1799 89
imp 1782 1800
imp 1801 89
imp 1802 89
imp 1781 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 1763
all 1809
imp 1780 1810
all 1811
all 1812
* 5 51
s 1814
+ 1815 1
= 1816 278
imp 1817 89
all 1818
imp 1819 89
+ 283 1814
= 132 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 271 1828
imp 588 1829
all 1830
all 1831
* 376 5
s 1833
= 237 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 51
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
imp 1847 89
imp 1832 1848
imp 1849 89
imp 1850 89
imp 252 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
all 1859
imp 1405 89
imp 1338 196
imp 760 1255
all 1863
all 1864
imp 1865 854
imp 1866 89
imp 1867 89
imp 252 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 1784
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1224 1382
imp 1238 1882
imp 1883 89
imp 1881 1884
imp 1885 89
imp 1886 89
imp 1782 1887
imp 1888 89
imp 1889 89
imp 1862 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 970
imp 1083 1896
all 1897
all 1898
imp 1861 1899
all 1900
all 1901
hyp
imp 1203 1072
imp 1904 89
imp 1905 89
imp 252 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1576 1408
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1224 1588
imp 1542 1920
imp 1921 89
imp 1919 1922
imp 1923 89
imp 1924 89
imp 1407 1925
imp 1926 89
imp 1927 89
imp 1561 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 1612
imp 1914 1934
all 1935
all 1936
imp 1470 1937
spec 1703 5 1903
spec 1938 1 1939
mp 1677 1940 1903
mp 1701 1903 1941
imp 1736 1784
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1224 1748
imp 1542 1948
imp 1949 89
imp 1947 1950
imp 1951 89
imp 1952 89
imp 1782 1953
imp 1954 89
imp 1955 89
imp 1721 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 970
imp 1914 1962
all 1963
all 1964
imp 1224 1965
spec 1901 5 1903
spec 1966 1 1967
= 0 5
= 0 1
imp 1970 89
imp 322 1971
spec 194 0 1903
spec 1972 5 1973
= 309 236
imp 1975 89
all 1976
imp 1977 89
= 237 5
imp 1979 89
all 1980
imp 1981 89
imp 1982 322
imp 1978 1983
imp 113 322
imp 318 1985
all 1986
spec 130 51 1903
spec 1987 236 1988
spec 1984 5 1989
spec 107 51 1903
mp 1978 1990 1991
mp 1677 1992 1903
mp 318 1974 1993
refl 5
law 1995
subst 1612 5 0 1903 1996
mp 1969 1994 1997
intro 1998
mp 1861 1968 1999
mp 1899 1942 2000
intro 2001
intro 2002
gen 2003
gen 2004
intro 2005
= 117 51
imp 2007 89
imp 1340 196
imp 1736 1371
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1377 1748
imp 1542 2015
imp 2016 89
imp 2014 2017
imp 2018 89
imp 2019 89
imp 2009 2020
imp 2021 89
imp 2022 89
imp 1721 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 970
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 2032 89
imp 2033 89
imp 252 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 52 17
imp 2043 89
imp 2042 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 1418 51
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 1861 2054
imp 1417 2055
imp 2056 89
imp 2049 2057
imp 2058 89
imp 2059 89
imp 2031 2060
imp 2061 89
imp 2062 89
imp 2030 2063
imp 2064 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 1686
imp 2073 89
imp 2074 89
imp 2067 2075
imp 2076 89
imp 2077 89
imp 2066 2078
imp 2079 89
+ 596 1
= 2081 51
imp 2082 89
all 2083
imp 2084 89
imp 2085 196
v n12
* 5 2087
s 2088
+ 2089 1
= 2090 278
imp 2091 89
all 2092
imp 2093 89
+ 283 2088
= 132 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2094 2100
imp 2101 89
imp 271 2102
imp 760 2103
all 2104
all 2105
imp 2106 854
imp 2107 89
imp 2108 89
imp 252 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 1738
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 237 596
imp 2123 89
all 2124
imp 2125 89
* 596 1
= 2127 17
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 1543 2132
imp 2126 2133
imp 2134 89
imp 2122 2135
imp 2136 89
imp 2137 89
imp 1722 2138
imp 2139 89
imp 2140 89
imp 2086 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 1763
all 2147
imp 2080 2148
imp 1340 1405
= 64 132
imp 2151 89
imp 1576 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 1377 1588
imp 1542 2158
imp 2159 89
imp 2157 2160
imp 2161 89
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 1561 2166
imp 2167 89
+ 767 1
= 2169 51
imp 2170 89
all 2171
imp 2172 89
imp 2173 196
= 272 0
imp 2175 196
v n13
* 5 2177
s 2178
+ 2179 1
= 2180 278
imp 2181 89
all 2182
imp 2183 89
+ 283 2178
= 132 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 271 2192
imp 760 2193
all 2194
all 2195
imp 2196 854
imp 2197 89
imp 2198 89
imp 252 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
= 1369 589
imp 2208 89
imp 2207 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
= 237 767
imp 2215 89
all 2216
imp 2217 89
imp 2175 89
* 767 1
= 2220 17
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2219 2225
imp 2218 2226
imp 2227 89
imp 2214 2228
imp 2229 89
imp 2230 89
imp 2176 2231
imp 2232 89
imp 2233 89
imp 2174 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 1763
all 2240
imp 2168 2241
all 2242
imp 2085 1405
imp 1001 2103
all 2245
all 2246
imp 2247 1036
imp 2248 89
imp 2249 89
imp 252 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 1408
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
= 2127 5
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 1224 2268
imp 2126 2269
imp 2270 89
imp 2263 2271
imp 2272 89
imp 2273 89
imp 1407 2274
imp 2275 89
imp 2276 89
imp 2244 2277
imp 2278 89
+ 800 1
= 2280 51
imp 2281 89
all 2282
imp 2283 89
imp 2284 196
v n14
* 5 2286
s 2287
+ 2288 1
= 2289 278
imp 2290 89
all 2291
imp 2292 89
+ 283 2287
= 132 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2293 2299
imp 2300 89
imp 271 2301
imp 760 2302
all 2303
all 2304
imp 2305 854
imp 2306 89
imp 2307 89
imp 252 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 1738
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
= 237 800
imp 2322 89
all 2323
imp 2324 89
* 800 1
= 2326 17
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 1543 2331
imp 2325 2332
imp 2333 89
imp 2321 2334
imp 2335 89
imp 2336 89
imp 1722 2337
imp 2338 89
imp 2339 89
imp 2285 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 1763
all 2346
imp 2279 2347
all 2348
all 2349
spec 1769 117 1903
spec 2350 5 2351
spec 2243 17 2352
spec 2149 51 2353
imp 196 1340
imp 1313 1647
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
= 1273 51
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 197 2365
imp 1238 2366
imp 2367 89
imp 2360 2368
imp 2369 89
imp 2370 89
imp 2355 2371
imp 2372 89
imp 2373 89
imp 2066 2374
imp 2375 89
imp 2042 2376
imp 1238 2377
imp 1576 1647
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
= 1544 51
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 197 2388
imp 1542 2389
imp 2390 89
imp 2383 2391
imp 2392 89
imp 2393 89
imp 1645 2394
imp 2395 89
imp 2396 89
imp 1561 2397
imp 2398 89
imp 1876 2399
imp 1542 2400
all 2401
spec 1672 117 1903
spec 2402 17 2403
spec 2378 5 2404
= 51 117
imp 2406 89
= 51 1
imp 2408 89
imp 2409 1982
imp 322 2410
spec 215 51 1903
spec 2411 117 2412
= 0 117
imp 2414 89
= 2 132
imp 2416 89
all 2417
imp 2418 89
imp 1971 322
imp 102 2420
spec 215 0 1903
spec 2421 117 2422
spec 102 117 1903
mp 2419 2423 2424
refl 0
law 2426
subst 196 0 117 1903 2427
mp 1340 1903 2428
intro 2429
mp 2415 2425 2430
mp 437 2413 2431
refl 51
law 2433
subst 970 51 117 1903 2434
mp 2007 1903 2435
intro 2436
mp 2407 2432 2437
mp 1417 2405 2438
mp 1083 2439 1903
mp 2065 2354 2440
spec 2029 1 2441
mp 1895 2442 1903
mp 970 1903 2443
intro 2444
= 237 1022
imp 2446 89
all 2447
imp 2448 89
+ 1027 51
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2449 2455
imp 2456 89
imp 2457 89
imp 1020 2458
imp 2459 89
imp 2460 89
imp 252 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
+ 640 1
= 2470 1175
imp 2471 89
all 2472
imp 2473 89
+ 1180 272
= 17 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
imp 2482 89
imp 1173 2483
imp 2484 89
imp 2485 89
imp 252 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2042 1712
imp 2494 2495
= 639 1288
imp 2497 89
all 2498
imp 2499 89
+ 1293 132
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
imp 2508 89
imp 1285 2509
imp 2510 89
imp 2511 89
imp 252 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 1313 109
imp 2520 2521
all 2522
imp 1565 1072
imp 2524 89
imp 2525 89
imp 252 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 1576 109
imp 2534 2535
all 2536
all 2537
spec 1088 117 1903
spec 2538 17 2539
spec 2523 5 2540
spec 2496 51 2541
mp 1083 2542 1903
imp 1170 292
all 2544
all 2545
= 237 1175
imp 2547 89
all 2548
imp 2549 89
+ 1180 51
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 89
imp 2546 2559
imp 2560 89
imp 2561 89
imp 252 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
= 1 132
refl 117
law 2572
subst 2571 117 51 1903 2573
spec 1859 17 1903
subst 2570 51 117 2574 2575
mp 2469 2543 2576
imp 2028 1612
imp 2117 1784
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 1224 2132
imp 2126 2584
imp 2585 89
imp 2583 2586
imp 2587 89
imp 2588 89
imp 1782 2589
imp 2590 89
imp 2591 89
imp 2086 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 1763
all 2598
imp 1338 2599
spec 1812 117 1903
spec 2600 5 2601
= 132 1
= 1334 5
imp 2604 89
all 2605
imp 2606 89
imp 2603 2607
spec 115 117 1903
spec 2608 51 2609
mp 2007 2610 1903
mp 1404 2602 2611
spec 2578 1 2612
mp 1895 2613 1903
subst 109 5 51 2577 2614
mp 970 1903 2615
intro 2616
mp 2008 2445 2617
intro 2618
dne 2619
intro 2620
intro 2621
gen 2622
gen 2623
intro 2624
gen 2625
gen 2626
mp 1902 2006 2627
intro 2628
= 174 640
imp 2630 89
all 2631
imp 2632 89
imp 2633 1829
all 2634
all 2635
s 376
* 2637 5
s 2638
= 237 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 51
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
imp 2636 2653
imp 2654 89
imp 2655 89
imp 252 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 1859 2664
all 2665
imp 256 1829
all 2667
all 2668
imp 2669 296
imp 2670 89
imp 2671 89
imp 252 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
ind 1859
spec 307 51 1903
mp 2680 2681 2682
imp 870 1829
all 2684
all 2685
imp 2686 986
imp 2687 89
imp 2688 89
imp 252 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
* 51 51
spec 56 51 1903
imp 760 1829
all 2700
all 2701
imp 2702 854
imp 2703 89
imp 2704 89
imp 252 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
* 117 51
s 2714
+ 2715 1
= 2716 879
imp 2717 89
all 2718
imp 2719 89
+ 884 2714
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2728 89
imp 2686 2729
imp 2730 89
imp 2731 89
imp 252 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2713 2740
all 2741
spec 907 51 1903
spec 2742 1 2743
spec 2741 51 2744
mp 1859 2745 1903
subst 2697 2698 51 2699 2746
intro 2747
gen 2748
mp 2666 2683 2749
mp 1860 2629 2750
intro 2751
= 5 17
imp 1269 2152
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 1377 1278
imp 1238 2759
imp 2760 89
imp 2758 2761
imp 2762 89
imp 2763 89
imp 2150 2764
imp 2765 89
imp 2766 89
imp 1678 2767
imp 2768 89
= 1 117
imp 1405 2770
imp 2769 2771
imp 1405 2571
imp 1599 2773
all 2774
imp 2279 1771
all 2776
all 2777
spec 1775 117 1903
spec 2778 17 2779
spec 2775 1 2780
spec 2772 5 2781
mp 1805 2782 1903
imp 2769 1678
imp 1599 1561
all 2785
imp 2279 2244
all 2787
all 2788
spec 1491 117 1903
spec 2789 17 2790
spec 2786 1 2791
spec 2784 5 2792
mp 1805 2793 1903
mp 1404 2794 1903
mp 196 2783 2795
mp 2753 1903 2796
intro 2797
gen 2798
mp 1807 1903 2799
intro 2800
dne 2801
intro 2802
gen 2803
intro 2804
gen 2805
gen 2806
mp 1813 2752 2807
intro 2808
imp 760 1017
all 2810
all 2811
= 237 743
imp 2813 89
all 2814
imp 2815 89
+ 748 51
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2824 89
imp 2812 2825
imp 2826 89
imp 2827 89
imp 252 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 1531 1738
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 1751
imp 2842 89
imp 2843 89
imp 1500 2844
imp 2845 89
imp 2846 89
imp 1498 2847
imp 2848 89
imp 1368 2151
imp 2849 2850
all 2851
imp 2085 1223
imp 2175 1223
imp 1170 2103
all 2855
all 2856
imp 2857 1357
imp 2858 89
imp 2859 89
imp 252 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 2209
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2219 2132
imp 2126 2874
imp 2875 89
imp 2873 2876
imp 2877 89
imp 2878 89
imp 2854 2879
imp 2880 89
imp 2881 89
imp 2853 2882
imp 2883 89
imp 1576 1577
imp 2884 2885
all 2886
all 2887
imp 2173 1223
imp 1170 2193
all 2890
all 2891
imp 2892 1357
imp 2893 89
imp 2894 89
imp 252 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 1371
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 1377 2225
imp 2218 2909
imp 2910 89
imp 2908 2911
imp 2912 89
imp 2913 89
imp 1341 2914
imp 2915 89
imp 2916 89
imp 2889 2917
imp 2918 89
imp 2258 1270
imp 2919 2920
all 2921
all 2922
all 2923
spec 1399 117 1903
spec 2924 17 2925
spec 2888 5 2926
spec 2852 1 2927
spec 1395 51 2928
mp 1434 2929 1903
imp 588 1105
all 2931
all 2932
imp 2933 1848
imp 2934 89
imp 2935 89
imp 252 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
spec 307 117 1903
subst 2944 0 5 1997 2945
mp 2836 2930 2946
= 1 238
spec 56 1 1903
refl 55
law 2950
subst 2948 55 1 2949 2951
subst 109 55 17 2947 2952
intro 2953
intro 2954
gen 2955
gen 2956
gen 2957
gen 2958
mp 1776 2809 2959
intro 2960
imp 2175 1405
= 1048 589
imp 2963 89
imp 2258 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
= 2127 117
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2219 2974
imp 2126 2975
imp 2976 89
imp 2969 2977
imp 2978 89
imp 2979 89
imp 2962 2980
imp 2981 89
imp 2982 89
imp 2244 2983
imp 2984 89
imp 2085 1499
imp 2175 1499
= 174 1239
imp 2988 89
all 2989
imp 2990 89
imp 2991 2103
all 2992
all 2993
s 767
* 2995 5
s 2996
= 742 2997
imp 2998 89
all 2999
imp 3000 89
* 1 2997
+ 3002 117
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3001 3008
imp 3009 89
imp 3010 89
imp 2994 3011
imp 3012 89
imp 3013 89
imp 252 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
= 64 589
imp 3023 89
imp 3022 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 2219 2268
imp 2126 3030
imp 3031 89
imp 3029 3032
imp 3033 89
imp 3034 89
imp 2987 3035
imp 3036 89
imp 3037 89
imp 2986 3038
imp 3039 89
imp 3040 1712
imp 2985 3041
= 589 0
imp 3043 1223
* 1 132
= 3045 596
imp 3046 89
imp 2903 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3043 89
= 2220 132
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3053 3058
imp 2218 3059
imp 3060 89
imp 3052 3061
imp 3062 89
imp 3063 89
imp 3044 3064
imp 3065 89
imp 3066 89
imp 2889 3067
imp 3068 89
imp 2173 1405
imp 3043 1405
imp 1001 2193
all 3072
all 3073
imp 3074 1036
imp 3075 89
imp 3076 89
imp 252 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
= 64 596
imp 3086 89
imp 3085 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
= 2220 5
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3053 3097
imp 2218 3098
imp 3099 89
imp 3092 3100
imp 3101 89
imp 3102 89
imp 3071 3103
imp 3104 89
imp 3105 89
imp 3070 3106
imp 3107 89
= 117 1
imp 3108 3109
imp 3069 3110
all 3111
imp 2284 1340
= 596 0
imp 3114 1340
imp 1282 2302
all 3116
all 3117
imp 3118 1302
imp 3119 89
imp 3120 89
imp 252 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 1048 767
imp 3130 89
imp 3129 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3114 89
= 2326 117
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3137 3142
imp 2325 3143
imp 3144 89
imp 3136 3145
imp 3146 89
imp 3147 89
imp 3115 3148
imp 3149 89
imp 3150 89
imp 3113 3151
imp 3152 89
imp 2284 1405
imp 3114 1405
imp 1001 2302
all 3156
all 3157
imp 3158 1036
imp 3159 89
imp 3160 89
imp 252 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
= 64 767
imp 3170 89
imp 3169 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 2326 5
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3137 3181
imp 2325 3182
imp 3183 89
imp 3176 3184
imp 3185 89
imp 3186 89
imp 3155 3187
imp 3188 89
imp 3189 89
imp 3154 3190
imp 3191 89
imp 3192 1712
imp 3153 3193
all 3194
all 3195
+ 1239 1
= 3197 51
imp 3198 89
all 3199
imp 3200 89
imp 3201 1340
= 767 0
imp 3203 1340
v n15
* 5 3205
s 3206
+ 3207 1
= 3208 278
imp 3209 89
all 3210
imp 3211 89
+ 283 3206
= 132 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 271 3220
imp 1282 3221
all 3222
all 3223
imp 3224 1302
imp 3225 89
imp 3226 89
imp 252 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
= 1048 800
imp 3236 89
imp 3235 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
= 237 1239
imp 3243 89
all 3244
imp 3245 89
imp 3203 89
* 1239 1
= 3248 117
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3246 3254
imp 3255 89
imp 3242 3256
imp 3257 89
imp 3258 89
imp 3204 3259
imp 3260 89
imp 3261 89
imp 3202 3262
imp 3263 89
imp 3201 1405
imp 3203 1405
imp 1001 3221
all 3267
all 3268
imp 3269 1036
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
= 64 800
imp 3281 89
imp 3280 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
= 3248 5
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3247 3292
imp 3246 3293
imp 3294 89
imp 3287 3295
imp 3296 89
imp 3297 89
imp 3266 3298
imp 3299 89
imp 3300 89
imp 3265 3301
imp 3302 89
imp 3303 1712
imp 3264 3304
all 3305
all 3306
all 3307
+ 1501 1
= 3309 51
imp 3310 89
all 3311
imp 3312 89
imp 3313 1340
v n16
* 5 3315
s 3316
+ 3317 1
= 3318 278
imp 3319 89
all 3320
imp 3321 89
+ 283 3316
= 132 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3329 89
imp 271 3330
imp 1282 3331
all 3332
all 3333
imp 3334 1302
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
imp 3345 1533
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
= 237 1501
imp 3351 89
all 3352
imp 3353 89
* 1501 1
= 3355 117
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 1543 3360
imp 3354 3361
imp 3362 89
imp 3350 3363
imp 3364 89
imp 3365 89
imp 1500 3366
imp 3367 89
imp 3368 89
imp 3314 3369
imp 3370 89
imp 3313 1405
imp 1001 3331
all 3373
all 3374
imp 3375 1036
imp 3376 89
imp 3377 89
imp 252 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 1578
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
= 3355 5
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 1543 3396
imp 3354 3397
imp 3398 89
imp 3391 3399
imp 3400 89
imp 3401 89
imp 1562 3402
imp 3403 89
imp 3404 89
imp 3372 3405
imp 3406 89
imp 3407 1712
imp 3371 3408
all 3409
all 3410
all 3411
all 3412
spec 1719 272 1903
spec 3413 132 3414
spec 3308 1 3415
spec 3196 5 3416
spec 3112 117 3417
spec 3042 17 3418
mp 1759 3419 1903
mp 1560 3420 1903
mp 2753 1903 3421
intro 3422
gen 3423
mp 1761 1903 3424
intro 3425
dne 3426
intro 3427
gen 3428
intro 3429
gen 3430
gen 3431
gen 3432
gen 3433
mp 1770 2961 3434
intro 3435
imp 1531 89
all 3437
imp 2117 89
all 3439
imp 3440 89
spec 912 272 1903
spec 3441 117 3442
spec 203 1 1903
spec 1972 1 1973
= 3045 589
imp 3446 89
imp 3022 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
= 2127 132
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 2219 3457
imp 2126 3458
imp 3459 89
imp 3452 3460
imp 3461 89
imp 3462 89
imp 2987 3463
imp 3464 89
imp 3465 89
imp 2986 3466
imp 3467 89
imp 2173 2175
imp 3043 2175
= 174 1501
imp 3471 89
all 3472
imp 3473 89
imp 3474 2193
all 3475
all 3476
s 800
* 3478 5
s 3479
= 742 3480
imp 3481 89
all 3482
imp 3483 89
* 1 3480
+ 3485 117
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3484 3491
imp 3492 89
imp 3493 89
imp 3477 3494
imp 3495 89
imp 3496 89
imp 252 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
* 1 272
= 3506 596
imp 3507 89
imp 3505 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
= 2220 272
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3053 3518
imp 2218 3519
imp 3520 89
imp 3513 3521
imp 3522 89
imp 3523 89
imp 3470 3524
imp 3525 89
imp 3526 89
imp 3469 3527
imp 3528 89
imp 3022 322
imp 3529 3530
imp 2284 3043
imp 3114 3043
= 174 2087
imp 3534 89
all 3535
imp 3536 89
imp 3537 2302
all 3538
all 3539
s 1239
* 3541 5
s 3542
= 742 3543
imp 3544 89
all 3545
imp 3546 89
* 1 3543
+ 3548 117
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3547 3554
imp 3555 89
imp 3556 89
imp 3540 3557
imp 3558 89
imp 3559 89
imp 252 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
= 1369 767
imp 3569 89
imp 3568 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3137 2331
imp 2325 3576
imp 3577 89
imp 3575 3578
imp 3579 89
imp 3580 89
imp 3533 3581
imp 3582 89
imp 3583 89
imp 3532 3584
imp 3585 89
imp 3505 322
imp 3586 3587
all 3588
imp 3201 1223
imp 3203 1223
imp 1170 3221
all 3592
all 3593
imp 3594 1357
imp 3595 89
imp 3596 89
imp 252 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 1369 800
imp 3606 89
imp 3605 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
= 3248 17
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3247 3617
imp 3246 3618
imp 3619 89
imp 3612 3620
imp 3621 89
imp 3622 89
imp 3591 3623
imp 3624 89
imp 3625 89
imp 3590 3626
imp 3627 89
imp 3169 322
imp 3628 3629
all 3630
all 3631
imp 3313 1223
imp 1170 3331
all 3634
all 3635
imp 3636 1357
imp 3637 89
imp 3638 89
imp 252 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 1371
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
= 3355 17
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 1377 3657
imp 3354 3658
imp 3659 89
imp 3652 3660
imp 3661 89
imp 3662 89
imp 1341 3663
imp 3664 89
imp 3665 89
imp 3633 3666
imp 3667 89
imp 3280 322
imp 3668 3669
all 3670
all 3671
all 3672
spec 1710 589 1903
spec 3673 272 3674
spec 3632 132 3675
spec 3589 117 3676
spec 3531 1 3677
mp 3468 3678 1903
mp 1531 3679 1903
mp 322 3445 3680
refl 1
law 3682
subst 1763 1 0 1903 3683
mp 1970 3681 3684
intro 3685
mp 197 3444 3686
= 132 17
* 132 198
= 3689 225
* 272 198
* 117 198
= 3691 3692
= 272 117
imp 3693 3694
* 589 198
= 3696 226
= 589 5
imp 3697 3698
all 3699
spec 234 132 1903
spec 3700 17 3701
spec 3695 1 3702
= 1273 331
* 272 17
= 3705 1
* 5 132
* 17 272
= 3708 1
= 596 1
* 5 17
= 1 426
= 331 1048
spec 66 17 1903
spec 3713 5 3714
refl 69
law 3716
subst 3712 69 3711 3715 3717
* 17 117
= 1 3719
imp 2857 1189
imp 3721 89
imp 3722 89
imp 252 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 2173 1340
imp 3043 1340
imp 1282 2193
all 3734
all 3735
imp 3736 1302
imp 3737 89
imp 3738 89
imp 252 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
= 1048 596
imp 3748 89
imp 3747 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
= 2220 117
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3053 3759
imp 2218 3760
imp 3761 89
imp 3754 3762
imp 3763 89
imp 3764 89
imp 3733 3765
imp 3766 89
imp 3767 89
imp 3732 3768
imp 3769 89
imp 2284 1499
imp 3114 1499
imp 2991 2302
all 3773
all 3774
imp 3775 3011
imp 3776 89
imp 3777 89
imp 252 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
= 3045 767
imp 3787 89
imp 3786 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
= 2326 132
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3137 3798
imp 2325 3799
imp 3800 89
imp 3793 3801
imp 3802 89
imp 3803 89
imp 3772 3804
imp 3805 89
imp 3806 89
imp 3771 3807
imp 3808 89
imp 3747 3748
imp 3809 3810
imp 3201 2175
imp 3203 2175
imp 3474 3221
all 3814
all 3815
imp 3816 3494
imp 3817 89
imp 3818 89
imp 252 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 3607
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 3620
imp 3833 89
imp 3834 89
imp 3813 3835
imp 3836 89
imp 3837 89
imp 3812 3838
imp 3839 89
imp 3786 3170
imp 3840 3841
all 3842
= 800 0
imp 3844 1223
= 1369 1239
imp 3846 89
imp 3647 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3844 89
imp 3853 3657
imp 3354 3854
imp 3855 89
imp 3852 3856
imp 3857 89
imp 3858 89
imp 3845 3859
imp 3860 89
imp 3861 89
imp 3633 3862
imp 3863 89
imp 3280 3281
imp 3864 3865
all 3866
all 3867
+ 2087 1
= 3869 51
imp 3870 89
all 3871
imp 3872 89
imp 3873 1223
v n17
* 5 3875
s 3876
+ 3877 1
= 3878 278
imp 3879 89
all 3880
imp 3881 89
+ 283 3876
= 132 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
imp 271 3890
imp 1170 3891
all 3892
all 3893
imp 3894 1357
imp 3895 89
imp 3896 89
imp 252 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 1371
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
= 237 2087
imp 3911 89
all 3912
imp 3913 89
* 2087 1
= 3915 17
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 1377 3920
imp 3914 3921
imp 3922 89
imp 3910 3923
imp 3924 89
imp 3925 89
imp 1341 3926
imp 3927 89
imp 3928 89
imp 3874 3929
imp 3930 89
imp 3386 1270
imp 3931 3932
all 3933
all 3934
all 3935
spec 1399 596 1903
spec 3936 589 3937
spec 3868 117 3938
spec 3843 17 3939
spec 3811 5 3940
mp 3770 3941 1903
imp 588 2193
all 3943
all 3944
= 2470 1834
imp 3946 89
all 3947
imp 3948 89
+ 1839 272
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
imp 3957 89
imp 3945 3958
imp 3959 89
imp 3960 89
imp 252 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
* 1 589
= 3970 767
imp 3971 89
imp 3568 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
= 2326 589
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3137 3982
imp 2325 3983
imp 3984 89
imp 3977 3985
imp 3986 89
imp 3987 89
imp 3533 3988
imp 3989 89
imp 3990 89
imp 3532 3991
imp 3992 89
imp 3786 3171
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 3184
imp 3999 89
imp 4000 89
imp 3772 4001
imp 4002 89
imp 4003 89
imp 3771 4004
imp 4005 89
= 589 132
imp 4006 4007
imp 3993 4008
imp 3201 3114
imp 3203 3114
= 174 2177
imp 4012 89
all 4013
imp 4014 89
imp 4015 3221
all 4016
all 4017
s 1501
* 4019 5
s 4020
= 742 4021
imp 4022 89
all 4023
imp 4024 89
* 1 4021
+ 4026 117
= 17 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
imp 4034 89
imp 4018 4035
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
* 1 596
= 4047 800
imp 4048 89
imp 4046 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
= 3248 596
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 3247 4059
imp 3246 4060
imp 4061 89
imp 4054 4062
imp 4063 89
imp 4064 89
imp 4011 4065
imp 4066 89
imp 4067 89
imp 4010 4068
imp 4069 89
= 596 5
imp 3303 4071
imp 4070 4072
all 4073
imp 3313 3203
imp 3844 3203
= 174 2286
imp 4077 89
all 4078
imp 4079 89
imp 4080 3331
all 4081
all 4082
s 2087
* 4084 5
s 4085
= 742 4086
imp 4087 89
all 4088
imp 4089 89
* 1 4086
+ 4091 117
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4090 4097
imp 4098 89
imp 4099 89
imp 4083 4100
imp 4101 89
imp 4102 89
imp 252 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
= 1048 1239
imp 4112 89
imp 4111 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 3853 3360
imp 3354 4119
imp 4120 89
imp 4118 4121
imp 4122 89
imp 4123 89
imp 4076 4124
imp 4125 89
imp 4126 89
imp 4075 4127
imp 4128 89
imp 3844 1405
= 64 1239
imp 4131 89
imp 3386 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 3853 3396
imp 3354 4138
imp 4139 89
imp 4137 4140
imp 4141 89
imp 4142 89
imp 4130 4143
imp 4144 89
imp 4145 89
imp 3372 4146
imp 4147 89
= 767 5
imp 4148 4149
imp 4129 4150
all 4151
all 4152
imp 3873 1340
= 1239 0
imp 4155 1340
imp 1282 3891
all 4157
all 4158
imp 4159 1302
imp 4160 89
imp 4161 89
imp 252 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
= 1048 1501
imp 4171 89
imp 4170 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4155 89
= 3915 117
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4178 4183
imp 3914 4184
imp 4185 89
imp 4177 4186
imp 4187 89
imp 4188 89
imp 4156 4189
imp 4190 89
imp 4191 89
imp 4154 4192
imp 4193 89
imp 3873 1405
imp 4155 1405
imp 1001 3891
all 4197
all 4198
imp 4199 1036
imp 4200 89
imp 4201 89
imp 252 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
= 64 1501
imp 4211 89
imp 4210 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
= 3915 5
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4178 4222
imp 3914 4223
imp 4224 89
imp 4217 4225
imp 4226 89
imp 4227 89
imp 4196 4228
imp 4229 89
imp 4230 89
imp 4195 4231
imp 4232 89
imp 4233 1600
imp 4194 4234
all 4235
all 4236
all 4237
+ 2177 1
= 4239 51
imp 4240 89
all 4241
imp 4242 89
imp 4243 1340
v n18
* 5 4245
s 4246
+ 4247 1
= 4248 278
imp 4249 89
all 4250
imp 4251 89
+ 283 4246
= 132 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 271 4260
imp 1282 4261
all 4262
all 4263
imp 4264 1302
imp 4265 89
imp 4266 89
imp 252 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 1533
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 237 2177
imp 4281 89
all 4282
imp 4283 89
* 2177 1
= 4285 117
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 1543 4290
imp 4284 4291
imp 4292 89
imp 4280 4293
imp 4294 89
imp 4295 89
imp 1500 4296
imp 4297 89
imp 4298 89
imp 4244 4299
imp 4300 89
imp 4243 1405
imp 1001 4261
all 4303
all 4304
imp 4305 1036
imp 4306 89
imp 4307 89
imp 252 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 1578
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
= 4285 5
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 1543 4326
imp 4284 4327
imp 4328 89
imp 4321 4329
imp 4330 89
imp 4331 89
imp 1562 4332
imp 4333 89
imp 4334 89
imp 4302 4335
imp 4336 89
imp 4337 1600
imp 4301 4338
all 4339
all 4340
all 4341
all 4342
spec 1607 596 1903
spec 4343 589 4344
spec 4238 272 4345
spec 4153 132 4346
spec 4074 117 4347
spec 4009 17 4348
mp 3529 4349 1903
mp 3770 4350 1903
subst 3969 272 117 4351 1903
mp 3731 3942 4352
refl 3711
law 4354
subst 3720 3711 589 4353 4355
subst 3710 3711 69 3718 4356
= 639 2997
imp 4358 89
all 4359
imp 4360 89
+ 3002 132
= 17 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
imp 4369 89
imp 2994 4370
imp 4371 89
imp 4372 89
imp 252 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 3505 3507
imp 3993 4382
imp 4046 3607
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 3620
imp 4389 89
imp 4390 89
imp 4011 4391
imp 4392 89
imp 4393 89
imp 4010 4394
imp 4395 89
imp 3568 3170
imp 4396 4397
all 4398
spec 3868 272 3938
spec 4399 132 4400
spec 4383 5 4401
mp 3529 4402 1903
mp 4381 4403 1903
subst 3709 589 69 4357 4404
= 1273 3506
spec 66 132 1903
spec 4406 5 4407
subst 3706 3707 69 4405 4408
subst 3704 5 198 1903 4409
mp 3690 3703 4410
mp 3688 1903 4411
intro 4412
gen 4413
mp 201 3687 4414
intro 4415
dne 4416
mp 1600 1903 4417
intro 4418
gen 4419
mp 3438 3443 4420
intro 4421
dne 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
gen 4428
gen 4429
gen 4430
mp 1720 3436 4431
intro 4432
imp 1368 322
imp 1736 322
all 4435
= 309 272
imp 4437 89
all 4438
imp 4439 89
spec 1623 132 1903
= 0 132
imp 4442 89
= 2 272
imp 4444 89
all 4445
imp 4446 89
spec 2421 132 2422
spec 102 132 1903
mp 4447 4448 4449
subst 196 0 132 1903 2427
mp 1499 1903 4451
intro 4452
mp 4443 4450 4453
mp 4440 4441 4454
spec 4436 17 4455
spec 4434 1 4456
mp 1214 4457 1903
mp 322 1903 4458
intro 4459
imp 256 1105
all 4461
all 4462
imp 4463 958
imp 4464 89
imp 4465 89
imp 252 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 256 1255
all 4475
all 4476
imp 4477 958
imp 4478 89
imp 4479 89
imp 252 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 970
spec 972 132 1903
spec 4489 1 4490
imp 588 1255
all 4492
all 4493
= 639 1834
imp 4495 89
all 4496
imp 4497 89
+ 1839 132
= 17 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 89
imp 4494 4507
imp 4508 89
imp 4509 89
imp 252 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 1531 1578
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 1591
imp 4524 89
imp 4525 89
imp 1500 4526
imp 4527 89
imp 4528 89
imp 1498 4529
imp 4530 89
imp 4531 1498
imp 2258 3024
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 3032
imp 4538 89
imp 4539 89
imp 2962 4540
imp 4541 89
imp 4542 89
imp 2244 4543
imp 4544 89
imp 4545 2244
all 4546
imp 3085 1408
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 1224 3097
imp 2218 4553
imp 4554 89
imp 4552 4555
imp 4556 89
imp 4557 89
imp 1407 4558
imp 4559 89
imp 4560 89
imp 3070 4561
imp 4562 89
imp 4563 3070
all 4564
all 4565
spec 1491 132 1903
spec 4566 117 4567
spec 4547 17 4568
spec 4532 5 4569
mp 1393 4570 1903
= 8 51
imp 4572 89
all 4573
imp 4574 89
= 1 272
refl 132
law 4577
subst 4576 132 0 1903 4578
spec 102 51 1903
subst 4575 0 132 4579 4580
mp 1338 4571 4581
subst 4518 17 0 4582 1903
mp 4474 4491 4583
subst 1763 1 51 4584 3683
spec 313 0 1903
subst 322 51 1 4585 4586
mp 322 1903 4587
intro 4588
mp 1543 4460 4589
intro 4590
dne 4591
intro 4592
intro 4593
gen 4594
gen 4595
gen 4596
gen 4597
gen 4598
mp 1711 4433 4599
intro 4600
imp 2168 89
all 4602
imp 4603 89
imp 4604 2770
imp 2258 1578
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 1543 2268
imp 2126 4611
imp 4612 89
imp 4610 4613
imp 4614 89
imp 4615 89
imp 1562 4616
imp 4617 89
imp 4618 89
imp 2244 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 2571
all 4625
imp 2080 4626
imp 3085 3024
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 2219 3097
imp 2218 4633
imp 4634 89
imp 4632 4635
imp 4636 89
imp 4637 89
imp 2962 4638
imp 4639 89
imp 4640 89
imp 3070 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 1612
all 4647
imp 2168 4648
all 4649
imp 3169 1578
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 1543 3181
imp 2325 4656
imp 4657 89
imp 4655 4658
imp 4659 89
imp 4660 89
imp 1562 4661
imp 4662 89
imp 4663 89
imp 3154 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 1612
all 4670
imp 2279 4671
all 4672
all 4673
spec 1618 117 1903
spec 4674 5 4675
spec 4650 17 4676
spec 4627 51 4677
mp 1417 2405 1903
mp 1083 4679 1903
mp 2065 4678 4680
spec 4605 1 4681
mp 1697 4682 1903
intro 4683
intro 4684
gen 4685
gen 4686
intro 4687
gen 4688
gen 4689
mp 1704 4601 4690
intro 4691
= 237 51
imp 4693 89
all 4694
imp 4695 89
spec 186 51 1903
imp 712 1982
imp 1417 4698
imp 113 1982
imp 1677 4700
all 4701
spec 130 236 1903
spec 4702 17 4703
spec 4699 51 4704
mp 1470 4705 1903
mp 1456 4706 1903
mp 4696 4697 4707
intro 4708
dne 4709
intro 4710
mp 1457 1903 4711
imp 1047 322
imp 1119 322
all 4714
spec 1623 17 1903
spec 1984 17 1989
mp 1978 4717 1991
mp 1470 4718 1903
mp 570 4716 4719
spec 4715 5 4720
spec 4713 1 4721
mp 865 4722 1903
mp 322 3445 4723
mp 1970 4724 3684
intro 4725
mp 196 4726 1903
intro 4727
dne 4728
intro 4729
mp 1645 1903 4730
imp 53 89
imp 865 4732
imp 4733 89
spec 1650 1 1903
mp 865 1903 1903
spec 53 1 1903
mp 53 4736 4737
intro 4738
mp 4734 4735 4739
intro 4740
mp 1652 1903 4741
= 17 51
= 51 17
imp 1982 2409
spec 194 51 1903
spec 4745 17 4746
mp 1470 4747 1903
refl 17
law 4749
subst 2770 17 51 1903 4750
mp 4744 4748 4751
intro 4752
spec 1643 17 1903
mp 1656 4754 1903
mp 4743 4753 4755
intro 4756
intro 4757
intro 4758
mp 1659 4742 4759
intro 4760
mp 1662 4731 4761
intro 4762
mp 1665 4712 4763
intro 4764
intro 4765
intro 4766
gen 4767
gen 4768
gen 4769
mp 1673 4692 4770
intro 4771
spec 1637 1 1903
spec 1636 51 4773
mp 1642 4774 1903
spec 92 1 1903
mp 92 4775 4776
intro 4777
gen 4778
mp 1644 4772 4779
intro 4780
imp 357 1712
imp 126 4782
spec 219 5 1903
spec 4783 1 4784
imp 197 126
imp 921 4786
spec 1627 5 1903
spec 4787 1 4788
mp 917 4789 1903
mp 197 4790 1903
mp 113 4785 4791
spec 1627 1 1903
spec 1626 5 4793
mp 361 4794 1903
mp 1861 4795 1903
mp 209 4792 4796
mp 109 1903 4797
intro 4798
subst 109 0 5 1997 1903
intro 4800
= 48 17
imp 4802 89
all 4803
imp 4804 89
spec 1633 5 1903
subst 493 1 0 1903 1903
mp 4805 4806 4807
mp 1405 4801 4808
subst 1763 1 5 4809 3683
mp 109 1903 4810
intro 4811
mp 197 4799 4812
intro 4813
dne 4814
mp 109 1903 4815
intro 4816
subst 1712 0 1 3684 1903
intro 4818
spec 1633 1 1903
subst 361 5 0 1903 1903
mp 1632 4820 4821
mp 196 4819 4822
mp 109 1903 4823
intro 4824
mp 1861 4817 4825
intro 4826
dne 4827
intro 4828
intro 4829
gen 4830
gen 4831
mp 1638 4781 4832
intro 4833
spec 49 1 1903
* 0 5
= 1 4836
refl 48
law 4838
subst 4837 48 5 1903 4839
subst 1712 48 0 4835 4840
mp 1405 1903 4841
intro 4842
gen 4843
mp 1631 1903 4844
intro 4845
dne 4846
intro 4847
gen 4848
mp 1634 4834 4849
intro 4850
+ 153 1
= 4852 17
imp 4853 89
all 4854
imp 4855 89
= 118 153
imp 4857 89
all 4858
imp 4859 89
= 133 151
imp 4861 89
all 4862
imp 4863 89
= 152 5
imp 4865 89
all 4866
imp 4867 89
imp 4868 712
imp 4864 4869
= 1334 17
imp 4871 89
all 4872
imp 4873 89
imp 113 2607
imp 4874 4875
all 4876
spec 130 17 1903
spec 4877 70 4878
spec 4870 5 4879
* 132 5
= 133 4881
imp 4882 89
all 4883
imp 4884 89
imp 322 4885
spec 352 17 1903
spec 4886 1 4887
spec 2421 1 2422
spec 102 1 1903
mp 102 4889 4890
subst 196 0 1 1903 2427
mp 196 1903 4892
intro 4893
mp 1971 4891 4894
mp 322 4888 4895
mp 4860 4880 4896
= 153 1
imp 4898 4868
spec 115 70 1903
spec 4899 5 4900
mp 914 4901 1903
mp 4856 4897 4902
intro 4903
* 17 0
mul0 17
law 4906
= 153 331
refl 70
law 4909
subst 4908 1 0 1903 4910
subst 4898 4905 0 4907 4911
= 1 153
subst 4913 70 5 1903 4910
subst 1712 70 0 4912 4914
mp 1405 1903 4915
intro 4916
mp 197 4904 4917
mp 122 1903 4918
intro 4919
gen 4920
mp 916 1903 4921
intro 4922
dne 4923
intro 4924
intro 4925
gen 4926
gen 4927
mp 1628 4851 4928
intro 4929
imp 997 322
all 4931
imp 1621 4932
all 4933
imp 969 322
all 4935
ind 1621
imp 256 850
all 4938
all 4939
imp 4940 958
imp 4941 89
imp 4942 89
imp 252 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 970
spec 972 5 1903
spec 4952 1 4953
mp 969 4954 1903
subst 1763 1 51 4955 3683
spec 97 51 1903
subst 322 51 1 4956 4957
intro 4958
gen 4959
mp 4936 4937 4960
= 174 1286
imp 4962 89
all 4963
imp 4964 89
imp 4965 1017
all 4966
all 4967
s 640
* 4969 5
s 4970
= 742 4971
imp 4972 89
all 4973
imp 4974 89
* 1 4971
+ 4976 117
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4975 4982
imp 4983 89
imp 4984 89
imp 4968 4985
imp 4986 89
imp 4987 89
imp 252 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
= 5 3045
imp 4997 89
imp 2042 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 4996 5003
imp 870 1105
all 5005
all 5006
imp 5007 986
imp 5008 89
imp 5009 89
imp 252 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
= 5 3506
imp 5019 89
imp 1269 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5018 5025
all 5026
spec 1058 17 1903
spec 5027 5 5028
spec 5004 1 5029
mp 997 5030 1903
mp 1049 1903 1903
intro 5032
intro 5033
mp 1051 1903 5034
intro 5035
dne 5036
subst 1612 5 1048 5037 1996
spec 329 1 1903
spec 328 117 5039
imp 2042 322
spec 5041 1 1903
mp 1047 1903 1903
intro 5043
intro 5044
mp 1051 1903 5045
intro 5046
dne 5047
mp 1047 5042 5048
mp 322 5040 5049
mp 437 5050 1903
subst 322 1048 5 5038 5051
mp 318 1903 5052
intro 5053
gen 5054
mp 1054 5031 5055
intro 5056
dne 5057
intro 5058
gen 5059
intro 5060
gen 5061
mp 4934 4961 5062
intro 5063
gen 5064
mp 1624 4930 5065
intro 5066
= 5 117
= 17 132
imp 3040 5069
imp 2884 5070
imp 3108 1600
imp 3770 5072
all 5073
imp 3786 3131
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 3145
imp 5080 89
imp 5081 89
imp 3772 5082
imp 5083 89
imp 5084 89
imp 3771 5085
imp 5086 89
= 132 5
imp 3192 5088
imp 5087 5089
all 5090
all 5091
imp 3303 1600
imp 3264 5093
all 5094
all 5095
all 5096
imp 3407 1600
imp 3371 5098
all 5099
all 5100
all 5101
all 5102
spec 1607 272 1903
spec 5103 132 5104
spec 5097 5 5105
spec 5092 1 5106
spec 5074 117 5107
spec 5071 17 5108
mp 1599 5109 1903
mp 1560 5110 1903
mp 5068 1903 5111
intro 5112
gen 5113
mp 1610 1903 5114
intro 5115
dne 5116
intro 5117
gen 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
mp 1619 5067 5124
intro 5125
imp 1497 89
= 25 132
imp 5128 89
all 5129
imp 5130 89
= 8 272
imp 5132 89
all 5133
imp 5134 89
imp 5135 2603
imp 2607 5136
spec 219 117 1903
spec 5137 5 5138
= 59 589
imp 5140 89
all 5141
imp 5142 89
imp 1531 5143
all 5144
imp 5145 1319
imp 1319 5145
imp 5147 89
imp 5146 5148
all 2885
imp 2868 3023
all 5151
= 59 596
imp 5153 89
all 5154
imp 5155 89
imp 3022 5156
all 5157
= 1334 117
imp 5159 89
all 5160
imp 5161 89
imp 5158 5162
imp 5162 5158
imp 5164 89
imp 5163 5165
imp 5166 89
imp 2268 5167
imp 5152 5168
imp 2219 5169
imp 2126 5170
imp 3085 3086
all 5172
= 59 767
imp 5174 89
all 5175
imp 5176 89
imp 3505 5177
all 5178
= 1493 17
imp 5180 89
all 5181
imp 5182 89
imp 5179 5183
imp 5183 5179
imp 5185 89
imp 5184 5186
imp 5187 89
imp 3097 5188
imp 5173 5189
imp 3053 5190
imp 2218 5191
all 5192
imp 3169 1270
all 5194
imp 3568 574
all 5196
= 2081 17
imp 5198 89
all 5199
imp 5200 89
imp 5197 5201
imp 5201 5197
imp 5203 89
imp 5202 5204
imp 5205 89
imp 3181 5206
imp 5195 5207
imp 1224 5208
imp 2325 5209
all 5210
all 5211
imp 3280 1270
all 5213
imp 3235 574
all 5215
imp 5216 1319
imp 1319 5216
imp 5218 89
imp 5217 5219
imp 5220 89
imp 3292 5221
imp 5214 5222
imp 1224 5223
imp 3246 5224
all 5225
all 5226
all 5227
spec 1332 272 1903
spec 5228 117 5229
spec 5212 132 5230
spec 5193 5 5231
spec 5171 1 5232
= 2081 5
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
= 7 596
imp 5239 89
all 5240
imp 5241 89
imp 5238 5242
spec 636 272 1903
spec 5243 51 5244
mp 5127 5245 1903
mp 1542 5233 5246
mp 1543 5247 1903
imp 2868 3024
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 3032
imp 5254 89
imp 5255 89
imp 2854 5256
imp 5257 89
imp 5258 89
imp 2853 5259
imp 5260 89
imp 5261 5152
imp 3108 5173
all 5263
imp 3169 1408
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 1224 3181
imp 2325 5270
imp 5271 89
imp 5269 5272
imp 5273 89
imp 5274 89
imp 1407 5275
imp 5276 89
imp 5277 89
imp 3154 5278
imp 5279 89
imp 5280 5195
all 5281
all 5282
spec 1439 272 1903
spec 5283 132 5284
spec 5264 5 5285
spec 5262 1 5286
mp 1599 5287 1903
mp 5150 5248 5288
imp 5261 3031
imp 3108 3099
all 5291
imp 5280 5271
all 5293
all 5294
spec 1444 272 1903
spec 5295 132 5296
spec 5292 5 5297
spec 5290 1 5298
mp 1599 5299 1903
mp 1542 5300 5246
mp 1543 5301 1903
mp 1588 5289 5302
mp 5146 1903 1903
intro 5304
intro 5305
mp 5149 5303 5306
intro 5307
dne 5308
imp 3040 5158
imp 3085 5177
all 5311
imp 3108 5312
all 5313
imp 3169 574
all 5315
imp 5280 5316
all 5317
all 5318
spec 1451 272 1903
spec 5319 132 5320
spec 5314 117 5321
spec 5310 17 5322
mp 1560 5323 1903
mp 5145 5309 5324
mp 1319 5139 5325
imp 1576 5143
all 5327
imp 5328 5131
imp 5131 5328
imp 5330 89
imp 5329 5331
imp 1531 1532
all 5333
imp 3022 3023
all 5335
imp 2868 5156
all 5337
= 118 272
imp 5339 89
all 5340
imp 5341 89
imp 5338 5342
imp 5342 5338
imp 5344 89
imp 5343 5345
imp 5346 89
imp 2268 5347
imp 5336 5348
imp 2219 5349
imp 2126 5350
imp 3747 5177
all 5352
imp 5353 1319
imp 1319 5353
imp 5355 89
imp 5354 5356
imp 5357 89
imp 3097 5358
imp 5173 5359
imp 3053 5360
imp 2218 5361
all 5362
imp 3786 574
all 5364
imp 5365 4874
imp 4874 5365
imp 5367 89
imp 5366 5368
imp 5369 89
imp 3181 5370
imp 5195 5371
imp 1224 5372
imp 2325 5373
all 5374
all 5375
spec 5228 5 5229
spec 5376 132 5377
spec 5363 117 5378
spec 5351 17 5379
mp 1542 5380 5246
mp 1543 5381 1903
imp 3040 5336
spec 5264 117 5285
spec 5383 17 5384
mp 1560 5385 1903
mp 5334 5382 5386
imp 3040 3031
spec 5292 117 5297
spec 5388 17 5389
mp 1560 5390 1903
mp 1542 5391 5246
mp 1543 5392 1903
mp 1549 5387 5393
mp 5329 1903 1903
intro 5395
intro 5396
mp 5332 5394 5397
intro 5398
dne 5399
imp 5261 5338
spec 5314 5 5321
spec 5401 1 5402
mp 1599 5403 1903
mp 5328 5400 5404
mp 5131 5326 5405
mp 1600 1903 5406
intro 5407
imp 1576 1461
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 1471 1588
imp 1542 5414
imp 5415 89
imp 5413 5416
imp 5417 89
imp 5418 89
imp 1459 5419
imp 5420 89
imp 5421 89
imp 1561 5422
imp 5423 89
imp 1458 1223
imp 2868 1461
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 1471 2268
imp 2126 5431
imp 5432 89
imp 5430 5433
imp 5434 89
imp 5435 89
imp 5425 5436
imp 5437 89
imp 5438 89
imp 2853 5439
imp 5440 89
imp 5441 1223
imp 3085 1461
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 1471 3097
imp 2218 5448
imp 5449 89
imp 5447 5450
imp 5451 89
imp 5452 89
imp 1459 5453
imp 5454 89
imp 5455 89
imp 3070 5456
imp 5457 89
imp 5458 1405
all 5459
spec 1486 272 1903
spec 5460 5 5461
spec 5442 1 5462
imp 196 1223
= 1369 5
imp 5465 89
imp 2868 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 197 2132
imp 2126 5472
imp 5473 89
imp 5471 5474
imp 5475 89
imp 5476 89
imp 5464 5477
imp 5478 89
imp 5479 89
imp 2853 5480
imp 5481 89
subst 5482 132 0 1903 1903
mp 5424 5463 5483
subst 1612 5 0 5484 1996
imp 1458 1340
= 1048 0
imp 5487 89
imp 1531 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 1471 1549
imp 1542 5494
imp 5495 89
imp 5493 5496
imp 5497 89
imp 5498 89
imp 5486 5499
imp 5500 89
imp 5501 89
imp 1498 5502
imp 5503 89
imp 1458 1499
imp 3022 1461
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 5433
imp 5511 89
imp 5512 89
imp 5505 5513
imp 5514 89
imp 5515 89
imp 2986 5516
imp 5517 89
imp 5518 1499
spec 5460 117 5461
spec 5519 17 5520
imp 196 1499
= 3045 5
imp 5523 89
imp 3022 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 197 3457
imp 2126 5530
imp 5531 89
imp 5529 5532
imp 5533 89
imp 5534 89
imp 5522 5535
imp 5536 89
imp 5537 89
imp 2986 5538
imp 5539 89
subst 5540 132 0 1903 1903
mp 5504 5521 5541
subst 2603 0 5 5485 5542
mp 1600 1903 5543
intro 5544
mp 1543 5408 5545
intro 5546
dne 5547
mp 1600 1903 5548
intro 5549
imp 5261 2853
imp 3108 3070
all 5552
imp 5280 3154
all 5554
all 5555
spec 1491 272 1903
spec 5556 132 5557
spec 5553 5 5558
spec 5551 1 5559
mp 1599 5560 1903
mp 1497 5561 1903
subst 1612 5 0 5562 1996
imp 3040 2986
spec 5553 117 5558
spec 5564 17 5565
mp 1560 5566 1903
mp 1497 5567 1903
subst 2603 0 5 5563 5568
mp 1600 1903 5569
intro 5570
mp 5127 5550 5571
intro 5572
dne 5573
intro 5574
intro 5575
gen 5576
gen 5577
gen 5578
gen 5579
gen 5580
gen 5581
mp 1608 5126 5582
intro 5583
mp 1404 1903 1903
intro 5585
mp 1425 1903 1903
intro 5587
intro 5588
mp 1427 1903 5589
intro 5590
dne 5591
mp 1425 5586 5592
intro 5593
mp 1413 1903 1903
intro 5595
intro 5596
mp 1427 1903 5597
intro 5598
dne 5599
mp 1413 5594 5600
intro 5601
mp 1428 1903 1903
intro 5603
intro 5604
mp 1430 1903 5605
intro 5606
dne 5607
mp 1428 5602 5608
intro 5609
mp 1407 1903 1903
intro 5611
intro 5612
mp 1430 1903 5613
intro 5614
dne 5615
mp 1407 5610 5616
intro 5617
mp 1431 1903 1903
intro 5619
intro 5620
mp 1433 1903 5621
intro 5622
dne 5623
mp 1431 5618 5624
intro 5625
mp 1406 1903 1903
intro 5627
intro 5628
mp 1433 1903 5629
intro 5630
dne 5631
mp 1406 5626 5632
intro 5633
mp 1434 5634 1903
intro 5635
intro 5636
gen 5637
gen 5638
gen 5639
gen 5640
mp 1492 5584 5641
intro 5642
mp 1458 1903 2427
intro 5644
mp 1474 1903 1903
intro 5646
intro 5647
mp 1476 1903 5648
intro 5649
dne 5650
mp 1474 5645 5651
intro 5652
mp 1466 1903 1903
intro 5654
intro 5655
mp 1476 1903 5656
intro 5657
dne 5658
mp 1466 5653 5659
intro 5660
mp 1477 1903 1903
intro 5662
intro 5663
mp 1479 1903 5664
intro 5665
dne 5666
mp 1477 5661 5667
intro 5668
mp 1459 1903 1903
intro 5670
intro 5671
mp 1479 1903 5672
intro 5673
dne 5674
mp 1459 5669 5675
intro 5676
mp 1480 1903 1903
intro 5678
intro 5679
mp 1482 1903 5680
intro 5681
dne 5682
mp 1480 5677 5683
intro 5684
mp 1457 1903 1903
intro 5686
intro 5687
mp 1482 1903 5688
intro 5689
dne 5690
mp 1457 5685 5691
intro 5692
mp 1483 5693 1903
intro 5694
gen 5695
gen 5696
gen 5697
mp 1487 5643 5698
intro 5699
spec 572 5 1903
imp 1368 1370
imp 1560 5702
imp 3022 2209
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 2876
imp 5709 89
imp 5710 89
imp 2987 5711
imp 5712 89
imp 5713 89
imp 2986 5714
imp 5715 89
imp 1531 1577
imp 5716 5717
all 5718
= 1369 596
imp 5720 89
imp 2903 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 3053 2225
imp 2218 5727
imp 5728 89
imp 5726 5729
imp 5730 89
imp 5731 89
imp 3044 5732
imp 5733 89
imp 5734 89
imp 2889 5735
imp 5736 89
imp 2258 3023
imp 5737 5738
all 5739
all 5740
imp 2284 1223
imp 1170 2302
all 5743
all 5744
imp 5745 1357
imp 5746 89
imp 5747 89
imp 252 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 1371
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 1377 2331
imp 2325 5762
imp 5763 89
imp 5761 5764
imp 5765 89
imp 5766 89
imp 1341 5767
imp 5768 89
imp 5769 89
imp 5742 5770
imp 5771 89
imp 3085 1270
imp 5772 5773
all 5774
all 5775
all 5776
spec 1399 132 1903
spec 5777 117 5778
spec 5741 17 5779
spec 5719 5 5780
spec 5703 1 5781
mp 1393 5782 1903
mp 1214 5783 1903
mp 1270 5701 5784
intro 5785
intro 5786
gen 5787
intro 5788
gen 5789
gen 5790
gen 5791
gen 5792
mp 1452 5700 5793
intro 5794
mp 1417 1903 1903
mp 1224 5796 1903
intro 5797
mp 1425 5798 5592
intro 5799
mp 1413 5800 5600
intro 5801
mp 1428 5802 5608
intro 5803
mp 1407 5804 5616
intro 5805
mp 1431 5806 5624
intro 5807
mp 1406 5808 5632
intro 5809
mp 1434 5810 1903
intro 5811
intro 5812
intro 5813
gen 5814
gen 5815
gen 5816
gen 5817
mp 1445 5795 5818
intro 5819
intro 5784
gen 5821
intro 5822
gen 5823
gen 5824
gen 5825
gen 5826
mp 1440 5820 5827
intro 5828
= 3711 132
imp 1344 1189
imp 5831 89
imp 5832 89
imp 252 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 1520 2509
imp 5842 89
imp 5843 89
imp 252 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 1531 109
imp 5852 5853
imp 3022 109
imp 4381 5855
all 5856
imp 3074 1072
imp 5858 89
imp 5859 89
imp 252 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 3085 109
imp 5868 5869
all 5870
all 5871
spec 1088 272 1903
spec 5872 117 5873
spec 5857 1 5874
spec 5854 5 5875
mp 1368 5876 1903
mp 5841 5877 1903
subst 1532 1 5 5878 1903
intro 5879
mp 1370 1903 1903
intro 5881
intro 5882
mp 1372 1903 5883
intro 5884
dne 5885
mp 1370 5880 5886
intro 5887
mp 1368 1903 1903
intro 5889
intro 5890
mp 1372 1903 5891
intro 5892
dne 5893
mp 1368 5888 5894
intro 5895
mp 1373 5896 1903
mp 5830 1903 5897
intro 5898
gen 5899
mp 1375 1903 5900
intro 5901
dne 5902
intro 5903
mp 1384 1903 1903
intro 5905
intro 5906
mp 1386 1903 5907
intro 5908
dne 5909
mp 1384 5904 5910
intro 5911
mp 1376 1903 1903
intro 5913
intro 5914
mp 1386 1903 5915
intro 5916
dne 5917
mp 1376 5912 5918
intro 5919
mp 1387 1903 1903
intro 5921
intro 5922
mp 1389 1903 5923
intro 5924
dne 5925
mp 1387 5920 5926
intro 5927
mp 1341 1903 1903
intro 5929
intro 5930
mp 1389 1903 5931
intro 5932
dne 5933
mp 1341 5928 5934
intro 5935
mp 1390 1903 1903
intro 5937
intro 5938
mp 1392 1903 5939
intro 5940
dne 5941
mp 1390 5936 5942
intro 5943
mp 1339 1903 1903
intro 5945
intro 5946
mp 1392 1903 5947
intro 5948
dne 5949
mp 1339 5944 5950
intro 5951
mp 1393 5952 1903
intro 5953
intro 5954
gen 5955
gen 5956
gen 5957
gen 5958
gen 5959
mp 1400 5829 5960
intro 5961
imp 1269 89
all 5963
imp 1736 89
all 5965
imp 5966 89
spec 912 132 1903
spec 5967 5 5968
imp 2991 1517
all 5970
all 5971
imp 5972 3011
imp 5973 89
imp 5974 89
imp 252 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
spec 3441 132 3442
* 17 596
* 5987 1
= 5988 272
imp 5989 89
all 5990
imp 5991 89
= 5988 3719
imp 5993 89
all 5994
imp 5995 89
* 117 767
* 5997 1
= 5998 153
imp 5999 89
all 6000
imp 6001 89
imp 6002 3096
imp 1224 6003
* 151 1
= 6005 4881
imp 6006 89
all 6007
imp 6008 89
imp 6009 917
imp 1377 6010
all 6011
spec 1233 5 1903
spec 6012 589 6013
spec 6004 17 6014
= 272 1
spec 49 17 1903
subst 5487 0 5 1997 6017
subst 3720 3711 132 1903 4355
subst 6016 3711 0 6018 6019
mp 1499 1903 6020
intro 6021
mp 1861 6015 6022
= 5998 5
imp 6024 89
all 6025
imp 6026 89
subst 6027 132 3711 6019 1903
mp 5996 6023 6028
mp 2973 1903 6029
intro 6030
= 5988 5
imp 6032 89
all 6033
imp 6034 89
= 5998 17
imp 6036 89
all 6037
imp 6038 89
imp 917 6027
imp 6039 6040
* 132 800
* 6042 1
= 6043 17
imp 6044 89
all 6045
imp 6046 89
= 6043 5
imp 6048 89
all 6049
imp 6050 89
imp 917 6051
imp 6047 6052
all 6053
spec 925 927 1903
spec 6054 1 6055
spec 6041 132 6056
= 174 2995
imp 6058 89
all 6059
imp 6060 89
imp 6061 1517
all 6062
all 6063
s 6042
+ 6065 1
s 866
* 6067 5
s 6068
= 6066 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 6042
= 17 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
imp 6082 89
imp 6064 6083
imp 6084 89
imp 6085 89
imp 252 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
= 639 589
imp 6095 89
all 6096
imp 6097 89
= 2470 596
imp 6099 89
all 6100
imp 6101 89
= 174 3478
imp 6103 89
all 6104
imp 6105 89
imp 6106 2103
all 6107
all 6108
* 272 1239
s 6110
+ 6111 1
s 1286
* 6113 5
s 6114
= 6112 6115
imp 6116 89
all 6117
imp 6118 89
* 1 6115
+ 6120 6110
= 17 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6119 6126
imp 6127 89
imp 6128 89
imp 6109 6129
imp 6130 89
imp 6131 89
imp 252 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 3474 2103
all 6141
all 6142
imp 6143 3494
imp 6144 89
imp 6145 89
imp 252 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 6027
imp 6140 6155
imp 6102 6156
+ 866 1
= 6158 767
imp 6159 89
all 6160
imp 6161 89
= 174 3541
imp 6163 89
all 6164
imp 6165 89
imp 6166 2193
all 6167
all 6168
s 2995
* 6170 5
s 6171
= 639 6172
imp 6173 89
all 6174
imp 6175 89
* 1 6172
+ 6177 132
= 17 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6176 6183
imp 6184 89
imp 6185 89
imp 6169 6186
imp 6187 89
imp 6188 89
imp 252 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 3537 2193
all 6198
all 6199
imp 6200 3557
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
imp 6211 917
imp 6197 6212
imp 6162 6213
all 6214
+ 1286 1
= 6216 117
imp 6217 89
all 6218
imp 6219 89
= 174 4019
imp 6221 89
all 6222
imp 6223 89
imp 6224 2302
all 6225
all 6226
s 3478
* 6228 5
s 6229
= 639 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 132
= 17 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
imp 6243 89
imp 6227 6244
imp 6245 89
imp 6246 89
imp 252 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 3169 917
imp 6255 6256
imp 6220 6257
all 6258
all 6259
imp 3594 1189
imp 6261 89
imp 6262 89
imp 252 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 3280 917
imp 6271 6272
imp 137 6273
all 6274
all 6275
all 6276
spec 1221 589 1903
spec 6277 376 6278
spec 6260 272 6279
spec 6215 927 6280
spec 6157 1 6281
= 1493 132
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
spec 5243 117 5244
mp 6287 6288 1903
mp 6098 6282 6289
imp 1170 1517
all 6291
all 6292
imp 6293 1189
imp 6294 89
imp 6295 89
imp 252 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 1282 2103
all 6305
all 6306
imp 6307 1302
imp 6308 89
imp 6309 89
imp 252 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
* 117 1239
s 6319
+ 6320 1
= 6321 6115
imp 6322 89
all 6323
imp 6324 89
+ 6120 6319
= 17 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
imp 6333 89
imp 6109 6334
imp 6335 89
imp 6336 89
imp 252 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6318 6345
imp 870 2193
all 6347
all 6348
* 117 1501
s 6350
+ 6351 1
= 6352 879
imp 6353 89
all 6354
imp 6355 89
+ 884 6350
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 89
imp 6349 6365
imp 6366 89
imp 6367 89
imp 252 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 2207 6376
all 6377
spec 907 589 1903
spec 6378 117 6379
spec 6346 5 6380
mp 6304 6381 1903
mp 6094 6290 6382
mp 5983 6383 1903
mp 6035 6057 6384
imp 6154 5143
spec 6386 1 1903
mp 5983 6387 1903
mp 445 6385 6388
mp 5992 6031 6389
intro 6390
imp 6318 1532
spec 6392 5 1903
mp 6304 6393 1903
mp 5830 6391 6394
mp 89 1903 6395
intro 6396
gen 6397
mp 5985 5986 6398
intro 6399
dne 6400
mp 89 1903 6401
intro 6402
gen 6403
mp 5964 5969 6404
intro 6405
dne 6406
intro 6407
dne 6408
intro 6409
mp 1320 1903 6410
imp 6293 1357
imp 6412 89
imp 6413 89
imp 252 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
spec 3441 17 3442
= 70 272
imp 6426 89
all 6427
imp 6428 89
imp 917 1422
imp 1793 6430
all 6431
spec 925 5 1903
spec 6432 1 6433
spec 923 132 6434
imp 5972 4370
imp 6436 89
imp 6437 89
imp 252 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
= 2081 272
imp 6447 89
all 6448
imp 6449 89
= 2470 3480
imp 6451 89
all 6452
imp 6453 89
+ 3485 272
= 17 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
imp 6462 89
imp 6143 6463
imp 6464 89
imp 6465 89
imp 252 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6318 921
imp 6474 6475
imp 6450 6476
= 2169 589
imp 6478 89
all 6479
imp 6480 89
= 639 3543
imp 6482 89
all 6483
imp 6484 89
+ 3548 132
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6485 6491
imp 6492 89
imp 6493 89
imp 6200 6494
imp 6495 89
imp 6496 89
imp 252 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 2991 2193
all 6506
all 6507
imp 6508 3011
imp 6509 89
imp 6510 89
imp 252 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 917
imp 6505 6520
imp 6481 6521
all 6522
= 2280 117
imp 6524 89
all 6525
imp 6526 89
imp 4015 2302
all 6528
all 6529
= 639 4021
imp 6531 89
all 6532
imp 6533 89
+ 4026 132
= 17 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6534 6540
imp 6541 89
imp 6542 89
imp 6530 6543
imp 6544 89
imp 6545 89
imp 252 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 6256
imp 6527 6555
all 6556
all 6557
spec 6277 272 6278
spec 6558 117 6559
spec 6523 5 6560
spec 6477 1 6561
mp 6286 6562 1903
mp 6446 6563 1903
mp 6422 6564 1903
mp 917 6435 6565
spec 443 17 1903
spec 6392 1 1903
mp 6422 6568 1903
mp 1370 6567 6569
intro 6570
mp 445 6566 6571
mp 6429 1903 6572
intro 6573
gen 6574
mp 6424 6425 6575
intro 6576
dne 6577
intro 6578
gen 6579
intro 6580
mp 1321 6411 6581
intro 6582
intro 6583
intro 6584
intro 6585
intro 6586
gen 6587
gen 6588
gen 6589
gen 6590
gen 6591
mp 1333 5962 6592
intro 6593
spec 333 1 1903
= 132 198
imp 6596 89
all 6597
spec 203 117 1903
mp 1377 6599 1903
= 153 17
* 153 198
= 6602 225
* 151 198
= 6604 3692
= 151 117
imp 6605 6606
* 1128 198
= 6608 226
= 1128 5
imp 6609 6610
all 6611
spec 234 153 1903
spec 6612 17 6613
spec 6607 1 6614
= 6005 331
* 151 272
= 6617 1
* 132 117
* 6619 5
* 17 132
* 272 132
* 6622 17
= 6623 1
spec 4406 17 4407
subst 6624 151 6621 6625 1903
* 117 132
* 5 6627
= 1 6623
* 6627 5
* 132 272
* 6631 17
= 6632 1
* 117 3707
* 132 3708
= 6635 1
* 5 117
* 6637 132
* 6621 1
* 17 1418
= 6639 6640
* 153 1
* 117 59
= 6642 6643
all 6644
spec 86 5 1903
spec 6645 117 6646
spec 6641 132 6647
* 153 132
= 6617 3506
= 1418 3045
spec 66 117 1903
spec 6651 5 6652
refl 6649
law 6654
subst 6650 153 6637 6653 6655
= 1 6617
* 132 70
= 6005 6658
* 272 5
* 6660 1
* 272 59
= 6661 6662
all 6663
spec 86 117 1903
spec 6664 5 6665
spec 6659 132 6666
subst 6657 6649 6634 6667 6655
subst 6636 6649 6638 6656 6668
subst 6636 6638 6628 6648 6669
* 117 4881
* 132 3705
= 6672 1418
refl 6671
law 6674
subst 6673 4881 3707 4408 6675
* 6631 1
* 132 1273
= 6677 6678
spec 6664 132 6665
spec 6679 5 6680
subst 6633 6671 6634 6676 6681
subst 6633 6634 6628 6670 6682
= 6623 1369
spec 4406 117 4407
refl 6620
law 6686
subst 6684 6619 6627 6685 6687
subst 6624 6630 6628 6683 6688
subst 6629 6620 6628 6689 6687
subst 6618 6638 6628 6648 6656
subst 6618 6628 6620 6690 6691
subst 6618 6620 6621 6626 6692
subst 6616 132 198 1903 6693
mp 6603 6615 6694
mp 6601 1903 6695
intro 6696
gen 6697
mp 6598 6600 6698
intro 6699
dne 6700
mp 914 6595 6701
intro 6702
mp 335 1903 6703
intro 6704
gen 6705
mp 1228 1903 6706
intro 6707
dne 6708
intro 6709
intro 6710
gen 6711
gen 6712
gen 6713
mp 1234 6594 6714
intro 6715
spec 3441 1 3442
= 1418 117
imp 6718 89
all 6719
imp 6720 89
= 2470 1288
imp 6722 89
all 6723
imp 6724 89
+ 1293 272
= 17 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6725 6731
imp 6732 89
imp 6733 89
imp 1520 6734
imp 6735 89
imp 6736 89
imp 252 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
* 589 117
s 6746
+ 6747 1
= 6748 1288
imp 6749 89
all 6750
imp 6751 89
+ 1293 6746
= 17 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6752 6758
imp 6759 89
imp 6760 89
imp 1520 6761
imp 6762 89
imp 6763 89
imp 252 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
* 596 132
s 6773
+ 6774 1
= 6775 2997
imp 6776 89
all 6777
imp 6778 89
+ 3002 6773
= 17 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
imp 6787 89
imp 2994 6788
imp 6789 89
imp 6790 89
imp 252 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
= 4881 1
imp 3022 6800
imp 6799 6801
= 639 3480
imp 6803 89
all 6804
imp 6805 89
+ 3485 132
= 17 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
imp 6814 89
imp 3477 6815
imp 6816 89
imp 6817 89
imp 252 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 3505 109
imp 6826 6827
all 6828
imp 3158 1072
imp 6830 89
imp 6831 89
imp 252 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 3169 109
imp 6840 6841
all 6842
all 6843
spec 1088 589 1903
spec 6844 132 6845
spec 6829 331 6846
spec 6802 17 6847
imp 588 2103
all 6849
all 6850
= 6775 1834
imp 6852 89
all 6853
imp 6854 89
+ 1839 6773
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6855 6861
imp 6862 89
imp 6863 89
imp 6851 6864
imp 6865 89
imp 6866 89
imp 252 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
+ 1501 596
= 174 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 2103
all 6881
all 6882
* 596 117
s 6884
+ 6885 1
+ 800 272
s 6887
* 6888 5
s 6889
= 6886 6890
imp 6891 89
all 6892
imp 6893 89
* 1 6890
+ 6895 6884
= 17 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6894 6901
imp 6902 89
imp 6903 89
imp 6883 6904
imp 6905 89
imp 6906 89
imp 252 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 2258 6915
+ 2087 589
= 174 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 2193
all 6922
all 6923
* 767 117
s 6925
+ 6926 1
+ 1239 132
s 6928
* 6929 5
s 6930
= 6927 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 6925
= 17 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
imp 6944 89
imp 6924 6945
imp 6946 89
imp 6947 89
imp 252 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 2207 6956
all 6957
= 6158 2997
imp 6959 89
all 6960
imp 6961 89
+ 3002 589
= 17 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6962 6968
imp 6969 89
imp 6970 89
imp 5972 6971
imp 6972 89
imp 6973 89
imp 252 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
+ 2177 589
= 174 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 2302
all 6988
all 6989
+ 1501 132
s 6991
* 6992 5
s 6993
= 1130 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 1128
= 17 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
imp 7007 89
imp 6990 7008
imp 7009 89
imp 7010 89
imp 252 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 2316 7019
all 7020
all 7021
imp 6154 7022
imp 760 3221
all 7024
all 7025
imp 7026 854
imp 7027 89
imp 7028 89
imp 252 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 1124 3221
all 7038
all 7039
imp 7040 1148
imp 7041 89
imp 7042 89
imp 252 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7037 7051
all 7052
all 7053
imp 2207 7054
all 7055
spec 1165 589 1903
spec 7056 272 7057
spec 7023 117 7058
mp 6982 7059 1903
spec 6958 5 7060
spec 6916 1 7061
mp 1736 7062 1903
subst 6875 552 132 1903 7063
mp 6772 6848 7064
mp 6745 7065 1903
= 331 331
= 1418 4881
imp 7068 89
spec 7069 1 1903
refl 331
law 7071
mp 7067 7070 7072
intro 7073
subst 1277 331 17 7066 7074
mp 6721 1903 7075
intro 7076
gen 7077
mp 5966 6717 7078
intro 7079
dne 7080
mp 335 1903 7081
intro 7082
gen 7083
mp 136 1903 7084
intro 7085
dne 7086
intro 7087
intro 7088
intro 7089
gen 7090
gen 7091
gen 7092
gen 7093
gen 7094
mp 1222 6716 7095
intro 7096
+ 767 866
= 174 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 1105
all 7103
all 7104
+ 589 638
s 7106
* 7107 5
s 7108
= 1130 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 1128
= 17 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
imp 7122 89
imp 7105 7123
imp 7124 89
imp 7125 89
imp 252 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 5018 7134
all 7135
imp 1161 7136
all 7137
imp 256 1017
all 7139
all 7140
imp 7141 958
imp 7142 89
imp 7143 89
imp 252 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
+ 596 0
= 174 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 1017
all 7158
all 7159
s 6619
+ 7161 1
+ 272 0
s 7163
* 7164 5
s 7165
= 7162 7166
imp 7167 89
all 7168
imp 7169 89
* 1 7166
+ 7171 6619
= 17 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7170 7177
imp 7178 89
imp 7179 89
imp 7160 7180
imp 7181 89
imp 7182 89
imp 252 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7152 7191
all 7192
ind 1161
+ 767 0
= 174 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 1105
all 7200
all 7201
+ 589 0
s 7203
* 7204 5
s 7205
= 742 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 117
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
imp 7219 89
imp 7202 7220
imp 7221 89
imp 7222 89
imp 252 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
= 1 69
= 70 17
imp 4474 970
spec 972 117 1903
spec 7234 1 7235
mp 7152 7236 1903
subst 1763 1 51 7237 3683
spec 53 5 1903
subst 7233 51 1 7238 7239
refl 59
law 7241
subst 7232 59 5 7240 7242
imp 2933 3958
imp 7244 89
imp 7245 89
imp 252 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
+ 17 0
+ 117 0
= 1 7256
add0 17
law 7258
refl 7255
law 7260
subst 7257 7255 17 7259 7261
subst 7254 17 7255 7262 1903
subst 7231 5 59 7243 7263
intro 7264
gen 7265
mp 7193 7194 7266
imp 4965 1255
all 7268
all 7269
imp 7270 4985
imp 7271 89
imp 7272 89
imp 252 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
= 5 3970
imp 7282 89
imp 6422 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7281 7288
imp 870 1517
all 7290
all 7291
imp 7292 986
imp 7293 89
imp 7294 89
imp 252 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
= 5 4047
imp 7304 89
imp 2258 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7303 7310
all 7311
spec 1058 132 1903
spec 7312 5 7313
spec 7289 1 7314
mp 5018 7315 1903
+ 800 1286
= 174 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 1255
all 7322
all 7323
* 589 132
s 7325
+ 7326 1
+ 596 640
s 7328
* 7329 5
s 7330
= 7327 7331
imp 7332 89
all 7333
imp 7334 89
* 1 7331
+ 7336 7325
= 17 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7335 7342
imp 7343 89
imp 7344 89
imp 7324 7345
imp 7346 89
imp 7347 89
imp 252 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
+ 1239 2995
= 174 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 1517
all 7362
all 7363
s 7098
* 7365 5
s 7366
= 742 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 117
= 17 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
imp 7380 89
imp 7364 7381
imp 7382 89
imp 7383 89
imp 252 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
* 331 272
* 4881 589
= 7394 1
* 117 3506
* 132 927
= 7397 1418
subst 1612 5 3506 1903 1996
refl 7396
law 7400
subst 7398 3506 5 7399 7401
* 1 874
= 1 7397
= 7397 1
* 1048 272
* 3707 1
* 5 1418
= 7407 7408
spec 86 1 1903
spec 85 117 7410
spec 7409 272 7411
= 7394 3970
spec 6651 1 6652
refl 7393
law 7415
subst 7413 331 1048 7414 7416
= 1 7394
* 4881 1
* 132 59
= 7419 7420
spec 6664 1 6665
spec 7421 272 7422
subst 7418 7393 7396 7423 7416
subst 7405 7393 7406 7417 7424
subst 7405 7406 7403 7412 7425
subst 7404 7396 7403 7426 7401
subst 7395 7406 7403 7412 7417
subst 7395 7403 7396 7427 7428
subst 7395 7396 153 7402 7429
imp 588 1517
all 7431
all 7432
* 6773 800
s 7434
+ 7435 1
= 7436 1834
imp 7437 89
all 7438
imp 7439 89
+ 1839 7434
= 17 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
imp 7448 89
imp 7433 7449
imp 7450 89
imp 7451 89
imp 252 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
s 138
+ 132 173
+ 272 117
s 7463
= 7464 1
+ 17 132
+ 51 7466
+ 272 376
= 1 7468
= 7468 1
+ 51 17
+ 132 7471
+ 51 117
+ 272 7473
= 7474 1
+ 51 138
+ 51 7463
= 7477 309
+ 1 272
= 1334 7479
spec 15 132 1903
spec 7480 17 7481
refl 7476
law 7483
subst 7478 138 7466 7482 7484
+ 272 309
+ 51 1334
= 7486 7487
+ 589 8
+ 5 1493
= 7489 7490
all 7491
spec 34 132 1903
spec 7492 51 7493
spec 7488 17 7494
subst 7475 7476 7467 7485 7495
= 7468 1334
= 376 1
+ 17 51
+ 1 117
= 118 7500
spec 15 17 1903
spec 7501 51 7502
+ 117 51
= 1 7504
= 7504 1
s 7255
s 7256
= 7508 198
refl 7507
law 7510
subst 7509 7255 17 7259 7511
addS 17 0
law 7513
subst 7506 7507 173 7512 7514
refl 7499
law 7516
subst 7505 7499 173 7515 7517
subst 7498 7499 7471 7503 7518
refl 7462
law 7520
subst 7497 173 7471 7519 7521
subst 7470 7472 7467 7496 7522
subst 7469 7462 7467 7523 7521
+ 7466 51
+ 117 272
+ 7526 51
= 7527 1
+ 51 132
+ 17 7529
+ 117 309
+ 51 118
= 7531 7532
+ 132 8
+ 5 133
= 7534 7535
all 7536
spec 34 17 1903
spec 7537 51 7538
spec 7533 132 7539
+ 132 51
+ 17 7541
+ 272 51
+ 117 7543
= 7544 118
spec 7480 51 7481
refl 7542
law 7547
subst 7545 7541 7529 7546 7548
+ 7526 1
+ 117 1334
= 7550 7551
+ 132 5
+ 7553 1
= 7554 7534
all 7555
spec 23 17 1903
spec 7556 132 7557
spec 7552 51 7558
subst 7528 7542 7530 7549 7559
subst 7528 7530 7467 7540 7560
s 7466
= 1 7527
+ 7466 0
s 7564
+ 7526 0
s 7566
= 7567 198
add0 7466
law 7569
refl 7565
law 7571
subst 7568 7564 7466 7570 7572
addS 7466 0
law 7574
subst 7528 7565 7562 7573 7575
refl 7525
law 7577
subst 7563 7525 7562 7576 7578
= 7464 198
refl 7461
law 7581
subst 7580 138 7466 7482 7582
subst 7465 7562 7525 7579 7583
subst 7465 7525 7467 7561 7584
subst 7465 7467 7462 7524 7585
+ 800 596
= 174 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 1255
all 7592
all 7593
+ 596 272
s 7595
* 7596 5
s 7597
= 6748 7598
imp 7599 89
all 7600
imp 7601 89
* 1 7598
+ 7603 6746
= 17 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
imp 7611 89
imp 7594 7612
imp 7613 89
imp 7614 89
imp 252 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
+ 1239 767
= 174 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 1517
all 7629
all 7630
s 1120
* 7632 5
s 7633
= 742 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 117
= 17 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 89
imp 7631 7648
imp 7649 89
imp 7650 89
imp 252 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
s 7624
= 174 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 1517
all 7665
all 7666
* 117 800
s 7668
+ 7669 1
s 7632
* 7671 5
s 7672
= 7670 7673
imp 7674 89
all 7675
imp 7676 89
* 1 7673
+ 7678 7668
= 17 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7677 7684
imp 7685 89
imp 7686 89
imp 7667 7687
imp 7688 89
imp 7689 89
imp 252 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7659 7698
imp 870 2103
all 7700
all 7701
= 6321 879
imp 7703 89
all 7704
imp 7705 89
+ 884 6319
= 17 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7706 7712
imp 7713 89
imp 7714 89
imp 7702 7715
imp 7716 89
imp 7717 89
imp 252 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 2117 7726
all 7727
spec 907 272 1903
spec 7728 138 7729
spec 7699 331 7730
= 6886 7634
imp 7732 89
all 7733
imp 7734 89
+ 7639 6884
= 17 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 89
imp 7631 7744
imp 7745 89
imp 7746 89
imp 252 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 6422 7755
spec 7756 1 1903
mp 1269 7757 1903
mp 7623 7731 7758
subst 7460 7461 7462 7586 7759
subst 7392 7393 153 7430 7760
intro 7761
mp 5019 1903 1903
intro 7763
intro 7764
mp 5021 1903 7765
intro 7766
dne 7767
mp 5019 7762 7768
intro 7769
mp 1269 1903 1903
intro 7771
intro 7772
mp 5021 1903 7773
intro 7774
dne 7775
mp 1269 7770 7776
intro 7777
mp 5022 7778 1903
mp 7356 1903 7779
intro 7780
gen 7781
mp 5024 7316 7782
intro 7783
dne 7784
intro 7785
gen 7786
intro 7787
gen 7788
mp 7138 7267 7789
intro 7790
gen 7791
gen 7792
gen 7793
mp 1166 7097 7794
intro 7795
= 639 4971
imp 7797 89
all 7798
imp 7799 89
+ 4976 132
= 17 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
imp 7808 89
imp 4968 7809
imp 7810 89
imp 7811 89
imp 252 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 4996 109
imp 7820 7821
all 7822
all 7823
imp 1087 7824
all 7825
= 639 239
imp 7827 89
all 7828
imp 7829 89
+ 244 132
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7830 7836
imp 7837 89
imp 7838 89
imp 4940 7839
imp 7840 89
imp 7841 89
imp 252 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 4951 109
imp 7850 7851
all 7852
all 7853
ind 1087
imp 7152 970
spec 972 17 1903
spec 7856 1 7857
mp 4951 7858 1903
subst 1763 1 51 7859 3683
spec 7856 5 7857
mp 7850 7861 1903
subst 1712 51 1 7860 7862
intro 7863
intro 7864
gen 7865
gen 7866
mp 7854 7855 7867
= 17 3045
imp 7869 89
imp 2042 7870
imp 7871 89
imp 7872 89
all 7873
imp 6061 1105
all 7875
all 7876
= 742 6069
imp 7878 89
all 7879
imp 7880 89
+ 6074 117
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 7889 89
imp 7877 7890
imp 7891 89
imp 7892 89
imp 252 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 1313 5020
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7901 7906
imp 870 1255
all 7908
all 7909
imp 7910 986
imp 7911 89
imp 7912 89
imp 252 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 1576 7283
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7921 7926
all 7927
spec 1058 117 1903
spec 7928 17 7929
spec 7907 5 7930
mp 7820 7931 1903
= 17 3506
imp 7933 89
imp 1313 7934
imp 7935 89
imp 7936 89
all 7937
= 639 6069
imp 7939 89
all 7940
imp 7941 89
+ 6074 132
= 17 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7942 7948
imp 7949 89
imp 7950 89
imp 7877 7951
imp 7952 89
imp 7953 89
imp 252 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 6106 1255
all 7963
all 7964
= 742 6115
imp 7966 89
all 7967
imp 7968 89
+ 6120 117
= 17 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7969 7975
imp 7976 89
imp 7977 89
imp 7965 7978
imp 7979 89
imp 7980 89
imp 252 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 5983 7283
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7989 7994
spec 7312 117 7313
spec 7995 5 7996
mp 7962 7997 1903
= 117 17
* 17 589
= 8000 1
mp 7933 1903 1903
intro 8002
intro 8003
mp 7935 1903 8004
intro 8005
dne 8006
subst 2770 17 3506 8007 4750
= 8000 3970
= 2470 2997
imp 8010 89
all 8011
imp 8012 89
+ 3002 272
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 8021 89
imp 5972 8022
imp 8023 89
imp 8024 89
imp 252 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 5983 1712
imp 8033 8034
imp 6143 6815
imp 8036 89
imp 8037 89
imp 252 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 6154 109
imp 8046 8047
all 8048
spec 8049 5 1903
spec 8035 1 8050
= 117 273
imp 8052 89
imp 2520 8053
mp 2520 1903 1903
intro 8055
intro 8056
mp 8054 1903 8057
intro 8058
dne 8059
mp 2520 8051 8060
mp 1313 1903 1903
intro 8062
intro 8063
mp 7935 1903 8064
intro 8065
dne 8066
mp 1313 8061 8067
refl 273
law 8069
subst 8009 5 1 8068 8070
subst 8001 3506 17 8008 8071
mp 8052 1903 1903
intro 8073
intro 8074
mp 8054 1903 8075
intro 8076
dne 8077
subst 2603 273 17 8072 8078
mp 7999 1903 8079
intro 8080
gen 8081
mp 7938 7998 8082
intro 8083
dne 8084
mp 37 1903 8085
intro 8086
gen 8087
mp 7874 7932 8088
intro 8089
dne 8090
intro 8091
intro 8092
gen 8093
gen 8094
intro 8095
gen 8096
mp 7826 7868 8097
gen 8098
mp 1089 7796 8099
intro 8100
imp 7874 89
= 117 3506
imp 8103 89
imp 1313 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
* 640 17
s 8110
= 7 8111
imp 8112 89
all 8113
imp 8114 89
* 1 8111
+ 8116 5
= 117 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8115 8122
imp 8123 89
imp 8124 89
all 8125
= 272 264
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 262 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
all 8136
spec 413 5 1903
spec 8137 1 8138
spec 411 117 8139
= 132 3970
imp 8141 89
imp 5983 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
spec 8145 1 1903
= 132 245
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 243 8153
imp 8154 89
= 589 264
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 262 8160
imp 8161 89
= 589 1097
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 1096 8167
imp 8168 89
imp 8162 8169
imp 1170 8170
all 8171
all 8172
= 174 1175
imp 8174 89
all 8175
imp 8176 89
+ 1180 17
= 132 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
imp 8185 89
imp 8173 8186
imp 8187 89
imp 8188 89
imp 8155 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
spec 1311 17 1903
* 51 17
s 8196
= 237 8197
imp 8198 89
all 8199
imp 8200 89
* 1 8197
+ 8202 51
= 117 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8201 8208
imp 8209 89
* 276 132
s 8211
= 1004 8212
imp 8213 89
all 8214
imp 8215 89
* 1 8212
+ 8217 1002
= 272 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8216 8223
imp 8224 89
imp 824 8225
imp 1001 8226
all 8227
all 8228
imp 8229 8125
imp 8230 89
imp 8231 89
imp 8210 8232
imp 8233 89
spec 8192 5 1903
mp 8210 1903 1903
= 742 2995
imp 8237 89
all 8238
imp 8239 89
= 7 461
imp 8241 89
all 8242
imp 8243 89
* 1 461
+ 8245 5
= 589 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8244 8251
imp 8252 89
* 2637 272
s 8254
= 1092 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 1090
= 589 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
imp 8253 8268
imp 8240 8269
* 276 589
s 8271
= 1242 8272
imp 8273 89
all 8274
imp 8275 89
* 1 8272
+ 8277 1240
= 596 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8276 8283
imp 8284 89
imp 605 8285
imp 6106 8286
all 8287
spec 8288 5 1903
spec 8270 1 8289
= 2081 1286
imp 8291 89
all 8292
imp 8293 89
= 742 767
imp 8295 89
all 8296
imp 8297 89
= 2169 5
imp 8299 89
all 8300
imp 8301 89
= 742 5
imp 8303 89
all 8304
imp 8305 89
imp 8302 8306
imp 8298 8307
= 639 17
imp 8309 89
all 8310
imp 8311 89
= 639 5
imp 8313 89
all 8314
imp 8315 89
imp 113 8316
imp 8312 8317
all 8318
spec 130 6 1903
spec 8319 589 8320
spec 8308 866 8321
mp 1001 8322 1903
spec 107 589 1903
mp 8294 8323 8324
mp 4965 8290 8325
mp 824 8326 1903
intro 8327
intro 8328
gen 8329
gen 8330
mp 8229 1903 8331
mp 8124 8332 1903
intro 8333
mp 8231 8236 8334
intro 8335
mp 8234 8235 8336
intro 8337
mp 8194 8195 8338
intro 8339
mp 1313 1903 8340
* 4969 17
s 8342
= 929 8343
imp 8344 89
all 8345
imp 8346 89
* 1 8343
+ 8348 927
= 117 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8347 8354
imp 8355 89
= 639 8343
imp 8357 89
all 8358
imp 8359 89
+ 8348 132
= 117 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8360 8366
imp 8367 89
* 6067 117
s 8369
= 2470 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 272
= 132 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
= 7 8370
imp 8384 89
all 8385
imp 8386 89
+ 8375 5
= 132 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8387 8393
imp 8394 89
imp 8395 2603
imp 8383 8396
* 6113 132
s 8398
= 174 8399
imp 8400 89
all 8401
imp 8402 89
* 1 8399
+ 8404 17
= 272 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8403 8410
imp 8411 89
= 7 8399
imp 8413 89
all 8414
imp 8415 89
+ 8404 5
= 272 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8416 8422
imp 8423 89
imp 8424 109
imp 8412 8425
all 8426
= 174 461
imp 8428 89
all 8429
imp 8430 89
+ 8245 17
= 589 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8431 8437
imp 8438 89
imp 8253 109
imp 8439 8440
all 8441
all 8442
= 596 539
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 537 8448
imp 8449 89
= 596 694
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 693 8455
imp 8456 89
imp 8457 109
imp 8450 8458
all 8459
all 8460
all 8461
spec 707 17 1903
spec 8462 5 8463
spec 8443 638 8464
spec 8427 117 8465
spec 8397 3506 8466
mp 8368 8467 1903
= 2470 640
imp 8469 89
all 8470
imp 8471 89
= 6158 866
imp 8473 89
all 8474
imp 8475 89
* 866 117
s 8477
= 7 8478
imp 8479 89
all 8480
imp 8481 89
* 1 8478
+ 8483 5
= 132 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8482 8489
imp 8490 89
= 837 8370
imp 8492 89
all 8493
imp 8494 89
+ 8375 835
= 132 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8495 8501
imp 8502 89
imp 8491 8503
imp 8476 8504
imp 4965 8226
all 8506
spec 8507 132 1903
spec 8505 1 8508
spec 97 638 1903
mp 8472 8509 8510
mp 8124 8511 1903
mp 8356 8468 8512
mp 8103 8341 8513
intro 8514
mp 8106 8148 8515
intro 8516
mp 8147 1903 8517
intro 8518
gen 8519
mp 8126 8140 8520
intro 8521
dne 8522
intro 8523
mp 985 1903 1903
intro 8525
intro 8526
mp 987 1903 8527
intro 8528
dne 8529
mp 985 8524 8530
intro 8531
mp 873 1903 1903
intro 8533
intro 8534
mp 987 1903 8535
intro 8536
dne 8537
mp 873 8532 8538
intro 8539
mp 988 1903 1903
intro 8541
intro 8542
mp 990 1903 8543
intro 8544
dne 8545
mp 988 8540 8546
intro 8547
mp 252 1903 1903
intro 8549
intro 8550
mp 990 1903 8551
intro 8552
dne 8553
mp 252 8548 8554
intro 8555
mp 991 8556 1903
mp 8109 1903 8557
intro 8558
gen 8559
mp 993 1903 8560
intro 8561
dne 8562
mp 8102 1903 8563
intro 8564
gen 8565
mp 996 1903 8566
intro 8567
dne 8568
intro 8569
gen 8570
gen 8571
gen 8572
mp 1059 8101 8573
intro 8574
= 5 51
= 639 8197
imp 8577 89
all 8578
imp 8579 89
+ 8202 132
= 117 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
= 7 8197
imp 8589 89
all 8590
imp 8591 89
+ 8202 5
= 117 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8592 8598
imp 8599 89
imp 8600 3109
imp 8588 8601
* 51 117
s 8603
= 174 8604
imp 8605 89
all 8606
imp 8607 89
* 1 8604
+ 8609 17
= 132 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8608 8615
imp 8616 89
= 7 8604
imp 8618 89
all 8619
imp 8620 89
+ 8609 5
= 132 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8621 8627
imp 8628 89
imp 8629 109
imp 8617 8630
all 8631
= 589 539
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 537 8637
imp 8638 89
= 589 694
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 693 8644
imp 8645 89
imp 8646 109
imp 8639 8647
all 8648
all 8649
all 8650
spec 707 5 1903
spec 8651 1 8652
spec 705 0 8653
spec 8632 17 8654
spec 8602 51 8655
mp 957 8656 1903
mp 252 8657 1903
intro 8658
mp 957 1903 1903
intro 8660
intro 8661
mp 959 1903 8662
intro 8663
dne 8664
mp 957 8659 8665
intro 8666
mp 945 1903 1903
intro 8668
intro 8669
mp 959 1903 8670
intro 8671
dne 8672
mp 945 8667 8673
intro 8674
mp 960 1903 1903
intro 8676
intro 8677
mp 962 1903 8678
intro 8679
dne 8680
mp 960 8675 8681
intro 8682
mp 962 1903 8551
intro 8684
dne 8685
mp 252 8683 8686
intro 8687
mp 963 8688 1903
mp 4743 1903 8689
intro 8690
gen 8691
mp 965 1903 8692
intro 8693
dne 8694
mp 8576 1903 8695
intro 8696
gen 8697
mp 968 1903 8698
intro 8699
dne 8700
intro 8701
gen 8702
gen 8703
mp 973 8575 8704
intro 8705
= 1273 117
imp 8707 89
all 8708
imp 8709 89
= 7420 17
spec 8708 59 1903
* 272 69
= 8713 1
* 3705 5
= 8715 1
= 8715 64
refl 7419
law 8718
subst 8717 4881 117 1903 8719
subst 8716 331 17 1903 8720
= 1 8715
* 3705 1
* 272 70
= 8723 8724
* 589 5
* 8726 1
* 589 59
= 8727 8728
all 8729
spec 86 132 1903
spec 8730 5 8731
spec 8725 1 8732
subst 8722 7419 7420 8733 8719
subst 8714 7419 17 8721 8734
mp 8711 8712 8735
intro 8736
mp 8710 1903 8737
intro 8738
gen 8739
mp 334 1903 8740
intro 8741
dne 8742
mp 1793 1903 8743
intro 8744
gen 8745
mp 334 1903 8746
intro 8747
dne 8748
intro 8749
intro 8750
gen 8751
gen 8752
gen 8753
mp 926 8706 8754
intro 8755
imp 997 89
all 8757
imp 8758 89
imp 911 8759
all 8760
imp 969 89
all 8762
imp 8763 89
ind 911
spec 8762 51 1903
spec 307 1 1903
mp 307 8766 8767
intro 8768
mp 8764 8765 8769
imp 4996 89
all 8771
imp 8772 89
spec 8771 1369 1903
* 117 589
s 8775
+ 8776 1
= 8777 4971
imp 8778 89
all 8779
imp 8780 89
+ 4976 8775
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
imp 8789 89
imp 4968 8790
imp 8791 89
imp 8792 89
imp 252 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 1047 8801
* 117 596
s 8803
+ 8804 1
= 8805 879
imp 8806 89
all 8807
imp 8808 89
+ 884 8803
= 17 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8809 8815
imp 8816 89
imp 8817 89
imp 5007 8818
imp 8819 89
imp 8820 89
imp 252 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 1119 8829
all 8830
spec 907 17 1903
spec 8831 5 8832
spec 8802 1 8833
mp 865 8834 1903
mp 904 8774 8835
intro 8836
mp 8773 1903 8837
intro 8838
gen 8839
mp 910 1903 8840
intro 8841
dne 8842
intro 8843
gen 8844
mp 8761 8770 8845
gen 8846
mp 913 8756 8847
intro 8848
* 132 589
s 8850
+ 8851 1
= 8852 4971
imp 8853 89
all 8854
imp 8855 89
+ 4976 8850
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 89
imp 4968 8865
imp 8866 89
imp 8867 89
imp 252 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
* 272 596
s 8877
+ 8878 1
= 8879 6069
imp 8880 89
all 8881
imp 8882 89
+ 6074 8877
= 17 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 8883 8889
imp 8890 89
imp 8891 89
imp 7877 8892
imp 8893 89
imp 8894 89
imp 252 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
= 7 458
imp 8904 89
all 8905
imp 8906 89
* 1 458
+ 8908 5
= 589 8909
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 8907 8914
imp 8915 89
imp 8916 271
imp 6061 8917
all 8918
all 8919
imp 8920 89
imp 8891 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 605 271
imp 6106 8929
all 8930
all 8931
imp 8932 89
imp 7977 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
= 800 769
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 766 8946
imp 8947 89
imp 8948 271
imp 760 8949
all 8950
all 8951
imp 8952 89
imp 756 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
all 8961
all 8962
spec 792 5 1903
spec 8963 1 8964
spec 790 376 8965
spec 8941 6621 8966
* 589 767
s 8968
+ 8969 1
= 8970 6115
imp 8971 89
all 8972
imp 8973 89
+ 6120 8968
= 17 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8974 8980
imp 8981 89
imp 8982 89
imp 7965 8983
imp 8984 89
imp 8985 89
imp 252 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 6166 1517
all 8995
all 8996
* 596 800
s 8998
+ 8999 1
= 9000 6172
imp 9001 89
all 9002
imp 9003 89
+ 6177 8998
= 17 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9004 9010
imp 9011 89
imp 9012 89
imp 8997 9013
imp 9014 89
imp 9015 89
imp 252 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
= 117 245
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 243 9029
imp 9030 89
= 272 1247
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 1246 9036
imp 9037 89
imp 8133 9038
imp 6106 9039
all 9040
all 9041
= 117 8975
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 8974 9047
imp 9048 89
imp 9049 89
imp 9042 9050
imp 9051 89
imp 9052 89
imp 9031 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
spec 9022 5 1903
spec 9056 1 1903
= 237 8604
imp 9061 89
all 9062
imp 9063 89
+ 8609 51
= 132 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9064 9070
imp 9071 89
= 309 866
imp 9073 89
all 9074
imp 9075 89
= 309 1286
imp 9077 89
all 9078
imp 9079 89
* 51 132
s 9081
= 7 9082
imp 9083 89
all 9084
imp 9085 89
* 1 9082
+ 9087 5
= 272 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9086 9093
imp 9094 89
imp 9095 8600
imp 9080 9096
spec 8919 0 1903
spec 9097 51 9098
spec 313 272 1903
mp 9076 9099 9100
mp 9072 9101 1903
mp 252 1903 9102
= 5 596
imp 9104 89
* 276 272
s 9106
= 1092 9107
imp 9108 89
all 9109
imp 9110 89
* 1 9107
+ 9112 1090
= 589 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9111 9118
imp 9119 89
+ 276 1
= 9121 2995
imp 9122 89
all 9123
imp 9124 89
+ 2637 1
= 9126 3478
imp 9127 89
all 9128
imp 9129 89
* 2637 589
s 9131
= 7 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 5
= 596 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
* 2637 132
s 9146
= 7 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 5
= 272 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
imp 9145 9160
imp 9130 9161
* 1 767
imp 776 8916
imp 6166 9164
all 9165
spec 9166 6 1903
spec 9162 9163 9167
= 9126 6
imp 9169 89
all 9170
imp 9171 89
imp 8306 9172
spec 180 6 1903
spec 9173 596 9174
mp 1170 9175 1903
mp 9125 9168 9176
= 742 800
imp 9178 89
all 9179
imp 9180 89
* 376 589
s 9182
= 7 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 5
= 596 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
= 1242 9132
imp 9197 89
all 9198
imp 9199 89
+ 9137 1240
= 596 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9200 9206
imp 9207 89
imp 9196 9208
imp 9181 9209
* 276 596
s 9211
= 1504 9212
imp 9213 89
all 9214
imp 9215 89
* 1 9212
+ 9217 1502
= 767 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9216 9223
imp 9224 89
imp 776 9225
imp 2991 9226
all 9227
spec 9228 5 1903
spec 9210 1 9229
mp 1170 9230 1903
all 9166
imp 6224 810
all 9233
all 9234
= 742 3478
imp 9236 89
all 9237
imp 9238 89
imp 701 9196
imp 9239 9240
imp 9235 9241
= 174 4084
imp 9243 89
all 9244
imp 9245 89
* 173 800
s 9247
= 7 9248
imp 9249 89
all 9250
imp 9251 89
* 1 9248
+ 9253 5
= 1239 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9252 9259
imp 9260 89
imp 9261 776
imp 9246 9262
all 9263
all 9264
imp 8916 776
imp 6166 9266
imp 9265 9267
all 9268
* 173 1239
s 9270
= 7 9271
imp 9272 89
all 9273
imp 9274 89
* 1 9271
+ 9276 5
= 1501 9277
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 9275 9282
imp 9283 89
imp 9284 809
imp 588 9285
all 9286
all 9287
imp 605 809
imp 817 9289
imp 9288 9290
all 9291
all 9292
* 173 1501
s 9294
= 7 9295
imp 9296 89
all 9297
imp 9298 89
* 1 9295
+ 9300 5
= 2087 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9299 9306
imp 9307 89
= 1239 598
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 595 9313
imp 9314 89
imp 9308 9315
imp 588 9316
all 9317
all 9318
= 767 720
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 718 9324
imp 9325 89
imp 9326 9261
imp 817 9327
imp 9319 9328
all 9329
all 9330
all 9331
* 173 2087
s 9333
= 7 9334
imp 9335 89
all 9336
imp 9337 89
* 1 9334
+ 9339 5
= 2177 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9338 9345
imp 9346 89
imp 9347 605
imp 588 9348
all 9349
all 9350
imp 824 9284
imp 817 9352
imp 9351 9353
all 9354
all 9355
all 9356
all 9357
= 2286 802
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 799 9363
imp 9364 89
imp 9365 605
imp 588 9366
all 9367
all 9368
= 2087 598
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 595 9374
imp 9375 89
imp 824 9376
imp 817 9377
imp 9369 9378
all 9379
all 9380
all 9381
all 9382
all 9383
spec 833 272 1903
spec 9384 132 9385
spec 9358 117 9386
spec 9332 17 9387
spec 9293 1286 9388
spec 9269 5 9389
spec 9242 1 9390
mp 9232 9391 1903
mp 6061 9392 1903
mp 271 9393 1903
mp 8916 9231 9394
mp 9120 9177 9395
intro 9396
= 25 767
imp 9398 89
all 9399
imp 9400 89
imp 1712 89
imp 9402 8306
imp 126 9403
spec 215 5 1903
spec 9404 596 9405
= 742 6
imp 9407 89
all 9408
imp 9409 89
imp 9410 126
spec 345 5 1903
spec 9411 596 9412
mp 6061 9413 1903
mp 9401 9406 9414
mp 9105 9415 1903
mp 1170 9397 9416
mp 1104 1903 9417
intro 9418
* 17 1239
s 9420
+ 9421 1
s 6
* 9423 132
s 9424
= 9422 9425
imp 9426 89
all 9427
imp 9428 89
* 1 9425
+ 9430 9420
= 272 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9429 9436
imp 9437 89
subst 1612 5 596 1903 1996
* 6228 132
s 9440
= 1242 9441
imp 9442 89
all 9443
imp 9444 89
* 1 9441
+ 9446 1240
= 272 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
* 2995 117
s 9455
= 7 9456
imp 9457 89
all 9458
imp 9459 89
* 1 9456
+ 9461 5
= 132 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 9460 9467
imp 9468 89
= 6216 9456
imp 9470 89
all 9471
imp 9472 89
+ 9461 596
= 132 9474
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9473 9479
imp 9480 89
+ 2995 1
* 3478 132
s 9483
= 9482 9484
imp 9485 89
all 9486
imp 9487 89
* 1 9484
+ 9489 767
= 272 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9488 9495
imp 9496 89
= 7 9484
imp 9498 89
all 9499
imp 9500 89
+ 9489 5
= 272 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9501 9507
imp 9508 89
imp 9509 3710
imp 9497 9510
* 3541 272
s 9512
= 174 9513
imp 9514 89
all 9515
imp 9516 89
* 1 9513
+ 9518 17
= 589 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9517 9524
imp 9525 89
= 7 9513
imp 9527 89
all 9528
imp 9529 89
+ 9518 5
= 589 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
imp 9538 109
imp 9526 9539
all 9540
= 174 9183
imp 9542 89
all 9543
imp 9544 89
+ 9188 17
= 596 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9545 9551
imp 9552 89
imp 9196 109
imp 9553 9554
all 9555
all 9556
= 767 539
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 537 9562
imp 9563 89
= 767 694
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 693 9569
imp 9570 89
imp 9571 109
imp 9564 9572
all 9573
all 9574
all 9575
spec 707 117 1903
spec 9576 17 9577
spec 9557 596 9578
spec 9541 589 9579
spec 9511 1 9580
* 2995 272
s 9582
= 6216 9583
imp 9584 89
all 9585
imp 9586 89
* 1 9583
+ 9588 596
= 589 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9587 9594
imp 9595 89
= 9482 2995
imp 9597 89
all 9598
imp 9599 89
+ 3478 1
= 9601 3478
imp 9602 89
all 9603
imp 9604 89
* 3478 589
s 9606
= 7 9607
imp 9608 89
all 9609
imp 9610 89
* 1 9607
+ 9612 5
= 596 9613
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9611 9618
imp 9619 89
imp 9620 9509
imp 9605 9621
spec 9166 596 1903
spec 9622 589 9623
spec 97 1286 1903
mp 9600 9624 9625
mp 9596 9626 1903
mp 9481 9581 9627
= 174 502
imp 9629 89
all 9630
imp 9631 89
* 1 502
+ 9633 17
= 272 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9632 9639
imp 9640 89
subst 9641 5 596 1903 1903
mp 9469 9628 9642
subst 9454 589 1 9643 1903
subst 9438 596 5 9439 9644
mp 1104 1903 9645
intro 9646
mp 9105 9419 9647
intro 9648
dne 9649
intro 9650
intro 9651
gen 9652
gen 9653
mp 7877 1903 9654
mp 8891 9655 1903
intro 9656
mp 8894 9103 9657
intro 9658
mp 8897 9060 9659
intro 9660
mp 9058 9059 9661
intro 9662
intro 9663
mp 8920 1903 1903
intro 9665
intro 9666
mp 8922 1903 9667
intro 9668
dne 9669
mp 8920 9664 9670
intro 9671
mp 8891 1903 1903
intro 9673
intro 9674
mp 8922 1903 9675
intro 9676
dne 9677
mp 8891 9672 9678
intro 9679
mp 8923 9680 1903
mp 9024 1903 9681
intro 9682
gen 9683
mp 8925 1903 9684
intro 9685
dne 9686
mp 8994 1903 9687
intro 9688
gen 9689
mp 8928 8967 9690
intro 9691
dne 9692
intro 9693
mp 756 1903 1903
intro 9695
intro 9696
mp 855 1903 9697
intro 9698
dne 9699
mp 756 9694 9700
intro 9701
mp 853 1903 1903
intro 9703
intro 9704
mp 855 1903 9705
intro 9706
dne 9707
mp 853 9702 9708
intro 9709
mp 856 1903 1903
intro 9711
intro 9712
mp 858 1903 9713
intro 9714
dne 9715
mp 856 9710 9716
intro 9717
mp 858 1903 8551
intro 9719
dne 9720
mp 252 9718 9721
intro 9722
mp 859 9723 1903
mp 8903 1903 9724
intro 9725
gen 9726
mp 861 1903 9727
intro 9728
dne 9729
mp 8876 1903 9730
intro 9731
gen 9732
mp 864 1903 9733
intro 9734
dne 9735
intro 9736
gen 9737
gen 9738
gen 9739
mp 908 8849 9740
intro 9741
* 376 596
s 9743
= 7 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 5
= 767 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
imp 9757 89
all 9758
imp 809 89
all 9760
imp 9761 89
= 1239 264
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 262 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
all 9772
spec 413 589 1903
spec 9773 272 9774
spec 9762 5 9775
= 174 9744
imp 9777 89
all 9778
imp 9779 89
+ 9749 17
= 767 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9780 9786
imp 9787 89
* 638 767
s 9789
= 7 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 5
= 800 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
* 638 589
s 9804
= 174 9805
imp 9806 89
all 9807
imp 9808 89
* 1 9805
+ 9810 17
= 596 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9809 9816
imp 9817 89
= 7 9805
imp 9819 89
all 9820
imp 9821 89
+ 9810 5
= 596 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9822 9828
imp 9829 89
imp 9830 109
imp 9818 9831
* 640 596
s 9833
= 174 9834
imp 9835 89
all 9836
imp 9837 89
* 1 9834
+ 9839 17
= 767 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9838 9845
imp 9846 89
= 7 9834
imp 9848 89
all 9849
imp 9850 89
+ 9839 5
= 767 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9851 9857
imp 9858 89
imp 9859 109
imp 9847 9860
all 9861
* 376 767
s 9863
= 174 9864
imp 9865 89
all 9866
imp 9867 89
* 1 9864
+ 9869 17
= 800 9870
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 9868 9875
imp 9876 89
= 7 9864
imp 9878 89
all 9879
imp 9880 89
+ 9869 5
= 800 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9881 9887
imp 9888 89
imp 9889 109
imp 9877 9890
all 9891
all 9892
= 1239 539
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 537 9898
imp 9899 89
= 1239 694
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 693 9905
imp 9906 89
imp 9907 109
imp 9900 9908
all 9909
all 9910
all 9911
spec 707 272 1903
spec 9912 132 9913
spec 9893 17 9914
spec 9862 1 9915
spec 9832 5 9916
= 742 132
imp 9918 89
all 9919
imp 9920 89
= 639 272
imp 9922 89
all 9923
imp 9924 89
imp 9803 9830
imp 9925 9926
imp 760 9262
all 9928
spec 9929 17 1903
spec 9927 1 9930
mp 9921 9931 1903
mp 9757 9932 1903
mp 8253 9917 9933
mp 8439 9934 1903
subst 9803 1 5 9935 1903
mp 9788 1903 9936
intro 9937
gen 9938
mp 9759 9776 9939
intro 9940
dne 9941
intro 9942
intro 9943
intro 9944
gen 9945
gen 9946
gen 9947
gen 9948
gen 9949
gen 9950
gen 9951
mp 834 9742 9952
intro 9953
imp 441 361
imp 322 9955
all 9956
+ 272 17
+ 9958 1
= 9959 5
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9957 9964
imp 9965 89
imp 9966 89
imp 322 9967
imp 9968 89
imp 9969 89
all 9970
+ 589 117
+ 9972 1
= 9973 5
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 364 9978
imp 9979 89
imp 9980 89
imp 322 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
spec 374 118 1903
spec 9986 5 9987
imp 809 271
imp 1001 9989
all 9990
all 9991
imp 9992 89
imp 1071 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 776 727
imp 760 10002
all 10003
all 10004
imp 10005 89
all 10006
imp 5135 361
imp 322 10008
all 10009
= 1493 5
imp 10011 89
all 10012
imp 10013 89
imp 809 727
imp 1001 10015
all 10016
all 10017
imp 10018 89
all 10019
imp 10020 89
imp 10014 10021
imp 10010 10022
imp 322 10023
imp 9261 727
imp 588 10025
all 10026
all 10027
imp 10028 89
all 10029
imp 10030 89
imp 5237 10031
imp 364 10032
imp 322 10033
all 10034
= 1501 598
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 595 10040
imp 10041 89
imp 10042 727
imp 588 10043
all 10044
all 10045
imp 10046 89
all 10047
imp 10048 89
imp 8302 10049
imp 364 10050
imp 322 10051
all 10052
all 10053
spec 740 132 1903
spec 10054 117 10055
spec 10035 17 10056
spec 10024 1 10057
mp 322 10058 1903
mp 9957 10059 1903
= 1334 9958
imp 10061 89
all 10062
imp 10063 89
= 1493 9972
imp 10065 89
all 10066
imp 10067 89
imp 9977 10014
imp 10068 10069
imp 113 5237
imp 5201 10071
all 10072
spec 130 132 1903
spec 10073 7553 10074
spec 10070 1 10075
= 7553 7553
spec 10062 5 1903
refl 7553
law 10079
mp 10077 10078 10080
intro 10081
mp 10064 10076 10082
mp 9963 10083 1903
mp 2607 10060 10084
imp 9261 271
imp 1170 10086
all 10087
all 10088
imp 10089 89
imp 2482 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
* 640 117
s 10099
= 639 10100
imp 10101 89
all 10102
imp 10103 89
* 1 10100
+ 10105 132
= 5 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10104 10111
imp 10112 89
= 132 8909
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 8907 10118
imp 10119 89
= 117 8909
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 8907 10125
imp 10126 89
imp 10120 10127
imp 1001 10128
all 10129
all 10130
imp 10131 89
imp 10113 10132
imp 10133 89
imp 10134 89
all 10135
imp 5135 493
imp 322 10137
all 10138
= 8 589
imp 10140 89
all 10141
imp 10142 89
imp 10143 574
imp 322 10144
all 10145
* 866 132
s 10147
= 174 10148
imp 10149 89
all 10150
imp 10151 89
* 1 10148
+ 10153 17
= 5 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10152 10159
imp 10160 89
= 272 598
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 595 10166
imp 10167 89
imp 10168 612
imp 1170 10169
all 10170
all 10171
imp 10172 89
imp 10161 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 357 10178
imp 10146 10179
imp 570 10180
imp 357 445
imp 322 10182
all 10183
= 5 8432
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 8431 10189
imp 10190 89
= 589 769
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 766 10196
imp 10197 89
= 117 769
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 766 10203
imp 10204 89
imp 10198 10205
imp 588 10206
all 10207
all 10208
imp 10209 89
imp 10191 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 441 10215
imp 10184 10216
imp 437 10217
all 10218
spec 628 1 1903
spec 627 5 10220
spec 10219 117 10221
spec 10181 17 10222
mp 318 10223 1903
mp 10139 10224 1903
= 9973 17
imp 10226 89
all 10227
imp 10228 89
= 118 9972
imp 10230 89
all 10231
imp 10232 89
+ 596 132
= 133 10234
imp 10235 89
all 10236
imp 10237 89
+ 10234 1
= 10239 5
imp 10240 89
all 10241
imp 10242 89
imp 10243 712
imp 10238 10244
spec 4877 9958 4878
spec 10245 5 10246
+ 17 272
= 10248 9958
spec 10231 272 1903
spec 7501 272 7502
mp 10249 10250 10251
intro 10252
mp 10233 10247 10253
mp 10229 10254 1903
mp 122 10225 10255
= 6158 1288
imp 10257 89
all 10258
imp 10259 89
+ 1293 589
= 17 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 10260 10266
imp 10267 89
imp 9284 271
imp 1282 10269
all 10270
all 10271
imp 10272 89
imp 10268 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
spec 10279 1 1903
imp 809 10127
imp 1001 10283
all 10284
all 10285
imp 10286 89
imp 10113 10287
imp 10288 89
spec 10093 17 1903
mp 10113 1903 1903
= 272 9189
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 9187 10296
imp 10297 89
= 132 9189
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 9187 10303
imp 10304 89
imp 10298 10305
imp 8298 10306
= 272 769
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 766 10312
imp 10313 89
imp 10198 10314
imp 1282 10315
all 10316
spec 10317 5 1903
spec 10307 1 10318
mp 1001 10319 1903
* 376 800
s 10321
= 7 10322
imp 10323 89
all 10324
imp 10325 89
* 1 10322
+ 10327 5
= 1239 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 10326 10333
imp 10334 89
imp 10335 10298
imp 8298 10336
imp 9284 10198
imp 1282 10338
all 10339
spec 10340 5 1903
spec 10337 1 10341
mp 1001 10342 1903
mp 809 10343 1903
mp 10120 10320 10344
intro 10345
intro 10346
gen 10347
gen 10348
mp 10286 10291 10349
intro 10350
mp 10289 10290 10351
intro 10352
mp 10095 10282 10353
intro 10354
intro 10355
mp 10131 1903 1903
intro 10357
intro 10358
mp 10133 1903 10359
intro 10360
dne 10361
mp 10131 10356 10362
intro 10363
intro 10291
intro 10365
mp 10133 1903 10366
intro 10367
dne 10368
mp 10113 10364 10369
intro 10370
mp 10134 10371 1903
mp 10281 1903 10372
intro 10373
gen 10374
mp 10136 10256 10375
intro 10376
dne 10377
mp 10098 1903 10378
intro 10379
gen 10380
mp 10007 10085 10381
intro 10382
dne 10383
intro 10384
mp 9963 1903 1903
intro 10386
intro 10387
mp 9965 1903 10388
intro 10389
dne 10390
mp 9963 10385 10391
intro 10392
mp 9957 1903 1903
intro 10394
intro 10395
mp 9965 1903 10396
intro 10397
dne 10398
mp 9957 10393 10399
intro 10400
mp 9966 1903 1903
intro 10402
intro 10403
mp 9968 1903 10404
intro 10405
dne 10406
mp 9966 10401 10407
intro 10408
mp 322 1903 1903
intro 10410
intro 10411
mp 9968 1903 10412
intro 10413
dne 10414
mp 322 10409 10415
intro 10416
mp 9969 10417 1903
mp 10001 1903 10418
intro 10419
gen 10420
mp 9971 9988 10421
intro 10422
dne 10423
gen 10424
gen 10425
gen 10426
gen 10427
mp 793 9954 10428
intro 10429
= 174 132
imp 10431 89
all 10432
imp 10433 89
imp 776 10127
imp 10434 10435
all 10436
all 10437
imp 10438 89
all 10439
imp 10440 89
imp 357 10441
all 10442
= 25 17
imp 10444 89
all 10445
imp 10446 89
spec 10442 5 1903
spec 97 5 1903
mp 10447 10448 10449
intro 10450
= 174 638
imp 10452 89
all 10453
imp 10454 89
imp 10455 10435
all 10456
all 10457
imp 10458 89
all 10459
imp 10460 89
imp 500 10461
imp 10442 10462
all 10463
= 2 17
imp 10465 89
all 10466
imp 10467 89
imp 256 728
all 10469
all 10470
imp 10471 89
all 10472
imp 10473 89
imp 10468 10474
ind 10442
= 0 264
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 262 10481
imp 10482 89
imp 8916 10483
imp 256 10484
all 10485
all 10486
spec 10472 0 1903
= 174 17
imp 10489 89
all 10490
imp 10491 89
spec 186 5 1903
= 742 0
imp 10494 89
all 10495
imp 10496 89
imp 102 8306
imp 10497 10498
spec 8319 0 8320
spec 10499 5 10500
mp 256 10501 1903
spec 102 5 1903
mp 10468 10502 10503
mp 10492 10493 10504
intro 10505
dne 10506
intro 10507
intro 10508
gen 10509
gen 10510
mp 10487 10488 10511
intro 10512
intro 10513
mp 10475 10476 10514
mp 357 1903 1903
imp 809 612
imp 2633 10517
all 10518
all 10519
imp 10520 89
all 10521
imp 10522 89
imp 9196 89
all 10524
imp 776 89
all 10526
imp 10527 89
= 800 264
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 262 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
all 10538
spec 413 272 1903
spec 10539 132 10540
spec 10528 5 10541
imp 9261 10205
imp 870 10543
all 10544
all 10545
imp 10546 89
all 10547
imp 10548 89
* 638 272
s 10550
= 174 10551
imp 10552 89
all 10553
imp 10554 89
* 1 10551
+ 10556 17
= 5 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10555 10562
imp 10563 89
imp 10314 10205
imp 760 10565
all 10566
all 10567
imp 10568 89
imp 10564 10569
imp 10570 89
imp 10571 89
all 10572
imp 5135 5143
imp 322 10574
all 10575
* 640 589
s 10577
= 174 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 17
= 5 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
= 589 802
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 799 10596
imp 10597 89
= 117 802
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 799 10603
imp 10604 89
imp 10598 10605
imp 1001 10606
all 10607
all 10608
imp 10609 89
imp 10591 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 5135 10615
imp 10576 10616
imp 4440 10617
= 309 589
imp 10619 89
all 10620
imp 10621 89
imp 357 5156
imp 322 10623
all 10624
= 5 9781
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 9780 10630
imp 10631 89
= 596 9254
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 9252 10637
imp 10638 89
= 117 9254
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 9252 10644
imp 10645 89
imp 10639 10646
imp 588 10647
all 10648
all 10649
imp 10650 89
imp 10632 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10143 10656
imp 10625 10657
imp 10622 10658
all 10659
= 767 598
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 595 10665
imp 10666 89
imp 10667 612
imp 588 10668
all 10669
all 10670
imp 10671 89
imp 584 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 357 10677
imp 577 10678
imp 570 10679
all 10680
all 10681
spec 628 5 1903
spec 10682 117 10683
spec 10660 17 10684
spec 10618 1 10685
mp 437 10686 1903
= 8 596
imp 10688 89
all 10689
imp 10690 89
imp 10691 5143
imp 322 10692
spec 10693 1 1903
mp 322 10694 1903
= 133 589
imp 10696 89
all 10697
imp 10698 89
= 25 272
imp 10700 89
all 10701
imp 10702 89
imp 2607 113
imp 10703 10704
spec 130 1 1903
spec 129 117 10706
spec 10705 272 10707
mp 441 10708 1903
mp 10699 10709 1903
mp 10143 10695 10710
intro 10711
intro 10712
gen 10713
mp 448 10687 10714
= 2081 132
imp 10716 89
all 10717
imp 10718 89
imp 8302 113
imp 9401 10720
spec 129 589 10706
spec 10721 117 10722
* 638 596
s 10724
= 7 10725
imp 10726 89
all 10727
imp 10728 89
* 1 10725
+ 10730 5
= 767 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10729 10736
imp 10737 89
= 8 767
imp 10739 89
all 10740
imp 10741 89
imp 10738 10742
= 8 800
imp 10744 89
all 10745
imp 10746 89
imp 809 10747
all 10748
= 8 1239
imp 10750 89
all 10751
imp 10752 89
imp 9769 10753
all 10754
all 10755
spec 633 589 1903
spec 10756 272 10757
spec 10749 17 10758
spec 10743 1 10759
mp 9196 10760 1903
mp 10691 10723 10761
mp 10719 10762 1903
mp 441 10715 10763
imp 9284 10605
imp 4965 10765
all 10766
all 10767
imp 10768 89
all 10769
imp 10770 89
spec 10769 1 1903
= 5 272
imp 10773 89
= 742 596
imp 10775 89
all 10776
imp 10777 89
= 589 9882
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 9881 10783
imp 10784 89
= 132 9882
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 9881 10790
imp 10791 89
imp 10785 10792
imp 10778 10793
= 272 9254
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 9252 10799
imp 10800 89
imp 10639 10801
imp 1170 10802
all 10803
spec 10804 5 1903
spec 10794 1 10805
mp 760 10806 1903
* 376 1239
s 10808
= 7 10809
imp 10810 89
all 10811
imp 10812 89
* 1 10809
+ 10814 5
= 1501 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 10813 10820
imp 10821 89
imp 10822 10785
imp 10778 10823
imp 9308 10639
imp 1170 10825
all 10826
spec 10827 5 1903
spec 10824 1 10828
mp 760 10829 1903
mp 9261 10830 1903
mp 10314 10807 10831
intro 10832
= 25 589
imp 10834 89
all 10835
imp 10836 89
spec 9404 272 9405
spec 9411 272 9412
mp 870 10839 1903
mp 10837 10838 10840
mp 10774 10841 1903
mp 760 10833 10842
mp 10205 1903 10843
intro 10844
* 6 767
s 10846
= 174 10847
imp 10848 89
all 10849
imp 10850 89
* 1 10847
+ 10852 17
= 132 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10851 10858
imp 10859 89
subst 1612 5 272 1903 1996
* 866 800
s 10862
= 7 10863
imp 10864 89
all 10865
imp 10866 89
* 1 10863
+ 10868 5
= 1239 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10867 10874
imp 10875 89
* 1286 767
s 10877
= 7 10878
imp 10879 89
all 10880
imp 10881 89
* 1 10878
+ 10883 5
= 132 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10882 10889
imp 10890 89
= 639 10863
imp 10892 89
all 10893
imp 10894 89
+ 10868 132
= 1239 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10895 10901
imp 10902 89
* 1286 1239
s 10904
= 2470 10905
imp 10906 89
all 10907
imp 10908 89
* 1 10905
+ 10910 272
= 1501 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10909 10916
imp 10917 89
= 7 10905
imp 10919 89
all 10920
imp 10921 89
+ 10910 5
= 1501 10923
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 10922 10928
imp 10929 89
imp 10930 2603
imp 10918 10931
* 2995 1501
s 10933
= 174 10934
imp 10935 89
all 10936
imp 10937 89
* 1 10934
+ 10939 17
= 2087 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 10938 10945
imp 10946 89
= 7 10934
imp 10948 89
all 10949
imp 10950 89
+ 10939 5
= 2087 10952
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10951 10957
imp 10958 89
imp 10959 109
imp 10947 10960
all 10961
* 376 2087
s 10963
= 174 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 17
= 2177 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
= 7 10964
imp 10978 89
all 10979
imp 10980 89
+ 10969 5
= 2177 10982
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10981 10987
imp 10988 89
imp 10989 109
imp 10977 10990
all 10991
all 10992
= 2286 539
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 537 10998
imp 10999 89
= 2286 694
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 693 11005
imp 11006 89
imp 11007 109
imp 11000 11008
all 11009
all 11010
all 11011
spec 707 800 1903
spec 11012 767 11013
spec 10993 272 11014
spec 10962 117 11015
spec 10932 1 11016
mp 10903 11017 1903
mp 10876 11018 1903
subst 10891 117 1 11019 1903
intro 11020
* 6 1239
s 11022
= 174 11023
imp 11024 89
all 11025
imp 11026 89
* 1 11023
+ 11028 17
= 1501 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 11027 11034
imp 11035 89
= 1 589
refl 272
law 11038
subst 11037 272 5 10861 11039
subst 11036 5 272 11040 1903
mp 10876 11021 11041
subst 10860 272 5 10861 11042
mp 10205 1903 11043
intro 11044
mp 10774 10845 11045
intro 11046
dne 11047
intro 11048
intro 11049
gen 11050
gen 11051
mp 10546 10772 11052
intro 11053
intro 11054
mp 10568 1903 1903
intro 11056
intro 11057
mp 10570 1903 11058
intro 11059
dne 11060
mp 10568 11055 11061
intro 11062
mp 10564 1903 1903
intro 11064
intro 11065
mp 10570 1903 11066
intro 11067
dne 11068
mp 10564 11063 11069
intro 11070
mp 10571 11071 1903
mp 10771 1903 11072
intro 11073
gen 11074
mp 10573 10764 11075
intro 11076
dne 11077
mp 10549 1903 11078
intro 11079
gen 11080
mp 10525 10542 11081
intro 11082
dne 11083
mp 10523 1903 11084
intro 11085
gen 11086
mp 10440 10516 11087
intro 11088
dne 11089
intro 11090
= 25 173
imp 11092 89
all 11093
imp 11094 89
imp 191 113
imp 11095 11096
spec 129 198 10706
spec 11097 17 11098
spec 107 1 1903
mp 107 11099 11100
mp 500 11101 1903
mp 357 11091 11102
intro 11103
intro 11104
gen 11105
mp 10464 10515 11106
mp 10443 10451 11107
intro 11108
intro 11109
intro 11110
gen 11111
gen 11112
gen 11113
gen 11114
mp 741 10430 11115
intro 11116
+ 547 5
= 11118 272
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 693 11123
imp 11124 89
+ 547 17
= 11126 272
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 537 11131
imp 11132 89
= 742 10551
imp 11134 89
all 11135
imp 11136 89
* 10551 1
+ 11138 117
= 11139 589
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
= 7 10551
imp 11147 89
all 11148
imp 11149 89
+ 11138 5
= 11151 589
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11150 11156
imp 11157 89
imp 11158 1712
imp 11146 11159
* 10578 1
+ 11161 17
= 11162 596
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 10582 11167
imp 11168 89
= 7 10578
imp 11170 89
all 11171
imp 11172 89
+ 11161 5
= 11174 596
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 11173 11179
imp 11180 89
imp 11181 109
imp 11169 11182
all 11183
= 664 767
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 663 11189
imp 11190 89
= 382 767
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 380 11196
imp 11197 89
imp 11198 109
imp 11191 11199
all 11200
all 11201
spec 683 132 1903
spec 11202 257 11203
spec 11184 5 11204
spec 11160 1 11205
+ 10556 5
= 589 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11150 11212
imp 11213 89
imp 11214 11158
* 591 1
+ 11216 5
= 11217 596
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 595 11222
imp 11223 89
imp 605 11224
all 11225
= 767 264
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 262 11231
imp 11232 89
= 396 767
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 262 11238
imp 11239 89
imp 11233 11240
all 11241
all 11242
spec 688 132 1903
spec 11243 117 11244
spec 11226 17 11245
spec 11215 5 11246
mp 546 11247 1903
mp 11133 11206 11248
spec 11215 1 11246
mp 701 11250 1903
mp 11125 11249 11251
intro 11252
intro 11253
gen 11254
gen 11255
gen 11256
gen 11257
gen 11258
mp 708 11117 11259
intro 11260
mp 262 1903 1903
intro 11262
intro 11263
mp 270 1903 11264
intro 11265
dne 11266
mp 262 1903 11267
mp 268 1903 1903
intro 11269
intro 11270
mp 270 1903 11271
intro 11272
dne 11273
spec 11128 1 1903
* 505 5
+ 11276 17
= 11277 1
subst 4576 132 264 1903 4578
= 11277 42
= 547 538
spec 66 258 1903
spec 11281 1 11282
refl 396
law 11284
subst 11280 395 263 11283 11285
subst 11278 264 132 11279 11286
mp 397 11275 11287
intro 11288
mp 11130 1903 11289
intro 11290
gen 11291
mp 267 11274 11292
intro 11293
dne 11294
mp 400 11268 11295
intro 11296
intro 11297
gen 11298
gen 11299
gen 11300
gen 11301
mp 689 11261 11302
intro 11303
imp 650 89
all 11305
+ 645 17
= 646 11307
+ 1 132
= 11309 7500
= 132 117
imp 11310 11311
= 7479 13
= 272 5
imp 11313 11314
all 11315
spec 46 117 1903
spec 11316 17 11317
spec 11312 645 11318
+ 8110 132
= 11320 1
= 589 1
* 640 1
+ 11323 117
+ 8110 117
= 11324 11325
= 742 640
imp 11327 89
all 11328
imp 11329 89
= 639 866
imp 11331 89
all 11332
imp 11333 89
+ 1021 117
= 11335 589
+ 11323 132
= 11337 589
imp 11338 209
imp 11336 11339
imp 11334 11340
= 2470 1286
imp 11342 89
all 11343
imp 11344 89
+ 1174 132
= 11346 596
* 866 1
+ 11348 272
= 11349 596
imp 11350 209
imp 11347 11351
imp 11345 11352
all 11353
= 6158 2995
imp 11355 89
all 11356
imp 11357 89
+ 1287 272
= 11359 767
* 1286 1
+ 11361 17
= 11362 767
imp 11363 209
imp 11360 11364
imp 11358 11365
all 11366
all 11367
= 639 3478
imp 11369 89
all 11370
imp 11371 89
+ 2996 117
= 11373 800
* 2995 1
+ 11375 17
= 11376 800
imp 11377 209
imp 11374 11378
imp 11372 11379
all 11380
all 11381
all 11382
= 646 1239
= 649 1239
imp 11385 209
imp 11384 11386
imp 644 11387
all 11388
all 11389
all 11390
all 11391
spec 658 272 1903
spec 11392 132 11393
spec 11383 17 11394
spec 11368 117 11395
spec 11354 1 11396
spec 11341 5 11397
mp 11330 11398 1903
mp 650 11399 1903
mp 647 11400 1903
mp 113 4785 11401
= 2470 866
imp 11403 89
all 11404
imp 11405 89
= 11320 589
= 11324 589
imp 11408 357
imp 11407 11409
imp 11406 11410
= 6158 1286
imp 11412 89
all 11413
imp 11414 89
+ 1174 272
= 11416 596
+ 11348 132
= 11418 596
imp 11419 209
imp 11417 11420
imp 11415 11421
all 11422
= 6216 2995
imp 11424 89
all 11425
imp 11426 89
+ 1287 589
= 11428 767
imp 11429 11364
imp 11427 11430
all 11431
all 11432
spec 11383 117 11394
spec 11433 17 11434
spec 11423 5 11435
spec 11411 1 11436
mp 644 11437 1903
mp 647 11438 1903
mp 650 11439 1903
mp 209 11402 11440
subst 1612 5 1 11441 1996
subst 1763 1 5 11442 3683
refl 11307
law 11444
subst 11326 5 1 11443 11445
= 1 11335
refl 649
law 11448
subst 11447 649 272 1903 11449
subst 11322 649 11307 11446 11450
subst 11321 272 11307 11451 1903
mp 11308 11319 11452
mp 7999 1903 11453
intro 11454
gen 11455
mp 11306 1903 11456
intro 11457
dne 11458
mp 37 1903 11459
intro 11460
gen 11461
mp 667 1903 11462
intro 11463
dne 11464
intro 11465
mp 675 1903 1903
intro 11467
intro 11468
mp 677 1903 11469
intro 11470
dne 11471
mp 675 11466 11472
intro 11473
mp 380 1903 1903
intro 11475
intro 11476
mp 677 1903 11477
intro 11478
dne 11479
mp 380 11474 11480
intro 11481
mp 678 11482 1903
intro 11483
mp 668 1903 1903
intro 11485
intro 11486
mp 670 1903 11487
intro 11488
dne 11489
mp 668 11484 11490
intro 11491
mp 663 1903 1903
intro 11493
intro 11494
mp 670 1903 11495
intro 11496
dne 11497
mp 663 11492 11498
intro 11499
mp 671 11500 1903
intro 11501
intro 11502
gen 11503
gen 11504
gen 11505
gen 11506
mp 684 11304 11507
intro 11508
s 11320
+ 11510 1
= 11511 11320
imp 11512 89
all 11513
imp 11514 89
spec 186 646 1903
+ 11335 1
= 11517 11320
imp 11518 89
all 11519
imp 11520 89
= 11511 11335
imp 11522 89
all 11523
imp 11524 89
+ 8477 272
s 11526
+ 11527 1
* 866 17
+ 11529 132
= 11528 11530
imp 11531 89
all 11532
imp 11533 89
+ 11530 1
= 11535 5
imp 11536 89
all 11537
imp 11538 89
= 11528 5
imp 11540 89
all 11541
imp 11542 89
imp 11539 11543
imp 11534 11544
* 1286 132
+ 11546 589
s 11547
+ 11548 1
= 11549 17
imp 11550 89
all 11551
imp 11552 89
= 11549 5
imp 11554 89
all 11555
imp 11556 89
imp 113 11557
imp 11553 11558
all 11559
s 646
spec 130 11561 1903
spec 11560 649 11562
spec 11545 646 11563
+ 8110 640
+ 11565 1
= 11566 11335
imp 11567 89
all 11568
imp 11569 89
= 11511 11565
imp 11571 89
all 11572
imp 11573 89
+ 8477 866
= 11528 11575
imp 11576 89
all 11577
imp 11578 89
+ 11575 1
= 11580 5
imp 11581 89
all 11582
imp 11583 89
imp 11584 11543
imp 11579 11585
+ 645 638
spec 11560 11587 11562
spec 11586 649 11588
+ 8110 638
+ 11590 1
= 11591 11565
imp 11592 89
all 11593
imp 11594 89
= 11511 11590
imp 11596 89
all 11597
imp 11598 89
+ 8477 640
= 11528 11600
imp 11601 89
all 11602
imp 11603 89
+ 11600 1
= 11605 5
imp 11606 89
all 11607
imp 11608 89
imp 11609 11543
imp 11604 11610
+ 645 376
spec 11560 11612 11562
spec 11611 11587 11613
= 11561 11612
= 11510 1
imp 11616 11543
spec 115 11561 1903
spec 11617 11612 11618
= 1 11590
addS 645 117
law 11621
refl 11612
law 11623
subst 11620 11612 11561 11622 11624
mp 11615 11619 11625
mp 11599 11614 11626
+ 8110 1
= 11628 8110
imp 11629 89
all 11630
imp 11631 89
+ 8477 1
= 11633 8477
imp 11634 89
all 11635
imp 11636 89
= 2470 5
imp 11638 89
all 11639
imp 11640 89
+ 8477 5
= 11605 11642
imp 11643 89
all 11644
imp 11645 89
imp 11641 11646
imp 11637 11647
+ 11546 1
= 11649 11546
imp 11650 89
all 11651
imp 11652 89
+ 11546 17
+ 11654 1
+ 11546 5
= 11655 11656
imp 11657 89
all 11658
imp 11659 89
imp 113 11660
imp 11653 11661
all 11662
+ 9582 1
= 11664 117
imp 11665 89
all 11666
imp 11667 89
+ 9582 17
+ 11669 1
= 11670 140
imp 11671 89
all 11672
imp 11673 89
imp 113 11674
imp 11668 11675
all 11676
all 11677
spec 149 645 1903
spec 11678 645 11679
spec 11663 376 11680
spec 11648 638 11681
spec 97 645 1903
mp 11632 11682 11683
mp 644 11684 1903
mp 11595 11627 11685
mp 11574 11589 11686
+ 1021 1
= 11688 11335
imp 11689 89
all 11690
imp 11691 89
= 11566 1021
imp 11693 89
all 11694
imp 11695 89
= 11580 11529
imp 11697 89
all 11698
imp 11699 89
+ 11529 1
= 11701 5
imp 11702 89
all 11703
imp 11704 89
imp 11705 11584
imp 11700 11706
+ 11546 1286
+ 11708 1
= 11709 17
imp 11710 89
all 11711
imp 11712 89
= 11709 5
imp 11714 89
all 11715
imp 11716 89
imp 113 11717
imp 11713 11718
all 11719
spec 130 11587 1903
spec 11720 648 11721
spec 11707 649 11722
* 640 173
+ 11724 1
= 11725 1021
imp 11726 89
all 11727
imp 11728 89
= 11566 11724
imp 11730 89
all 11731
imp 11732 89
* 866 376
= 11580 11734
imp 11735 89
all 11736
imp 11737 89
+ 11734 1
= 11739 5
imp 11740 89
all 11741
imp 11742 89
imp 11743 11584
imp 11738 11744
* 638 6
spec 11720 11746 11721
spec 11745 648 11747
= 11587 11746
= 11565 1
imp 11750 11584
spec 115 11587 1903
spec 11751 11746 11752
= 1 11724
mulS 638 5
law 11755
refl 11746
law 11757
subst 11754 11746 11587 11756 11758
mp 11749 11753 11759
mp 11733 11748 11760
= 11739 1174
imp 11762 89
all 11763
imp 11764 89
imp 8306 11765
imp 8476 11766
= 6216 1286
imp 11768 89
all 11769
imp 11770 89
* 1286 17
+ 11772 1
= 11773 1287
imp 11774 89
all 11775
imp 11776 89
imp 113 11777
imp 11771 11778
all 11779
= 9482 117
imp 11781 89
all 11782
imp 11783 89
* 2995 17
+ 11785 1
= 11786 153
imp 11787 89
all 11788
imp 11789 89
imp 113 11790
imp 11784 11791
all 11792
all 11793
spec 162 638 1903
spec 11794 638 11795
spec 11780 6 11796
spec 11767 1 11797
mp 8472 11798 8510
mp 191 11799 1903
mp 11729 11761 11800
mp 11696 11723 11801
= 649 649
spec 11690 17 1903
mp 11803 11804 11449
intro 11805
mp 11692 11802 11806
mp 11570 11687 11807
mp 11525 11564 11808
= 649 646
= 11335 1
imp 11811 11539
spec 115 649 1903
spec 11812 646 11813
= 1 11320
refl 646
law 11816
subst 11815 646 272 1903 11817
subst 11811 272 646 11818 1903
mp 11810 11814 11819
mp 11521 11809 11820
mp 11515 11516 11821
intro 11822
imp 209 89
spec 636 1 1903
spec 635 5 11825
mp 11824 11826 1903
mp 191 11823 11827
intro 11828
dne 11829
intro 11830
intro 11831
intro 11832
gen 11833
gen 11834
gen 11835
gen 11836
gen 11837
gen 11838
mp 659 11509 11839
intro 11840
imp 1763 89
spec 215 1 1903
spec 214 5 11843
imp 365 357
spec 211 5 1903
spec 11845 1 11846
mp 205 11847 1903
mp 209 11844 11848
imp 1712 126
spec 115 5 1903
spec 11850 1 11851
subst 1763 1 5 1903 3683
mp 109 11852 11853
mp 113 1903 11854
intro 11855
mp 11842 11849 11856
intro 11857
gen 11858
gen 11859
mp 637 11841 11860
intro 11861
+ 5 263
= 11863 132
spec 10701 263 1903
* 5 505
+ 17 11866
= 11867 1
= 25 42
spec 15 5 1903
spec 11869 263 11870
subst 11868 264 132 11279 11871
mp 11864 11865 11872
intro 11873
mp 10703 1903 11874
intro 11875
gen 11876
mp 267 11274 11877
intro 11878
dne 11879
intro 11880
gen 11881
gen 11882
gen 11883
gen 11884
mp 634 11862 11885
intro 11886
= 7 132
imp 11888 89
all 11889
imp 11890 89
* 6 272
s 11892
* 11893 1
* 10551 17
s 11895
= 11894 11896
imp 11897 89
all 11898
imp 11899 89
imp 11891 11900
all 11901
imp 11902 89
all 11903
imp 209 445
imp 322 11905
all 11906
* 6 589
s 11908
* 11909 1
* 9183 17
s 11911
= 11910 11912
imp 11913 89
all 11914
imp 11915 89
imp 500 11916
all 11917
imp 11918 89
all 11919
imp 11920 89
imp 11907 11921
imp 437 11922
spec 519 17 1903
spec 11923 5 11924
mp 570 11925 1903
mp 577 11926 1903
+ 10556 117
= 5 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11137 11933
imp 11934 89
imp 776 10205
imp 760 11936
all 11937
all 11938
imp 11939 89
imp 11935 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
s 11276
* 504 272
+ 11947 17
* 11946 11948
+ 272 11949
= 11950 539
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 537 11955
imp 11956 89
* 10578 117
s 11958
* 10577 596
+ 11960 132
* 11959 11961
+ 596 11962
= 11963 598
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 595 11968
imp 11969 89
imp 605 11970
imp 588 11971
all 11972
all 11973
imp 11974 89
imp 11957 11975
imp 11976 89
s 395
* 257 132
+ 11979 5
* 11978 11980
+ 132 11981
spec 11943 11982 1903
= 25 504
imp 11984 89
all 11985
imp 11986 89
imp 126 9410
spec 180 5 1903
spec 11988 257 11989
= 133 504
imp 11991 89
all 11992
imp 11993 89
imp 2607 126
imp 5342 11995
imp 113 712
imp 1319 11997
all 11998
spec 130 5 1903
spec 11999 117 12000
spec 11996 257 12001
mp 5131 12002 1903
+ 9081 1
= 12004 504
imp 12005 89
all 12006
imp 12007 89
= 133 9081
imp 12009 89
all 12010
imp 12011 89
* 51 272
= 1334 12013
imp 12014 89
all 12015
imp 12016 89
+ 12013 1
= 12018 5
imp 12019 89
all 12020
imp 12021 89
imp 12022 2607
imp 12017 12023
imp 113 10014
imp 5183 12025
all 12026
spec 130 117 1903
spec 12027 8603 12028
spec 12024 257 12029
= 117 8603
spec 2608 8603 2609
= 1 9081
spec 56 117 1903
refl 8603
law 12035
subst 12033 8603 117 12034 12036
mp 12031 12032 12037
mp 12012 12030 12038
= 133 132
imp 12040 89
all 12041
imp 12042 89
= 309 376
imp 12044 89
all 12045
imp 12046 89
= 309 638
imp 12048 89
all 12049
imp 12050 89
= 12018 645
imp 12052 89
all 12053
imp 12054 89
imp 2607 12055
imp 12051 12056
= 309 640
imp 12058 89
all 12059
imp 12060 89
+ 8196 1
= 12062 1021
imp 12063 89
all 12064
imp 12065 89
imp 113 12066
imp 12061 12067
all 12068
= 12062 153
imp 12070 89
all 12071
imp 12072 89
imp 113 12073
imp 570 12074
all 12075
all 12076
spec 162 51 1903
spec 12077 173 12078
spec 12069 117 12079
spec 12057 117 12080
spec 313 17 1903
mp 12047 12081 12082
spec 97 117 1903
mp 12043 12083 12084
mp 12008 12039 12085
mp 11994 12003 12086
mp 11987 11990 12087
mp 537 1903 12088
* 1 11980
+ 12090 132
* 12091 258
+ 12092 5
= 11982 12093
spec 11952 12091 1903
s 547
* 12096 11948
+ 272 12097
* 1 11948
+ 12099 272
* 12100 505
+ 12101 17
= 12098 12102
s 11138
* 10550 589
+ 12105 5
* 12104 12106
+ 589 12107
* 1 12106
+ 12109 589
* 12110 10551
+ 12111 5
= 12108 12112
all 12113
s 11161
* 10577 17
+ 12116 5
* 12115 12117
+ 17 12118
* 1 12117
+ 12120 17
* 12121 10578
+ 12122 5
= 12119 12123
all 12124
all 12125
spec 532 257 1903
spec 12126 132 12127
spec 12114 5 12128
spec 12103 1 12129
mp 12094 12095 12130
intro 12131
mp 11954 12089 12132
intro 12133
mp 11957 1903 12134
= 11216 11962
imp 12136 89
all 12137
imp 12138 89
* 9744 1
= 12140 5
imp 12141 89
all 12142
imp 12143 89
+ 767 5
= 12145 9781
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 9780 12150
imp 12151 89
imp 12144 12152
imp 9788 12153
+ 12105 117
* 11896 12155
= 174 9790
imp 12157 89
all 12158
imp 12159 89
+ 9795 17
= 800 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12160 12166
imp 12167 89
* 9790 1
= 12169 5
imp 12170 89
all 12171
imp 12172 89
+ 800 5
= 12174 12161
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 12160 12179
imp 12180 89
imp 12173 12181
imp 12168 12182
all 12183
= 174 10322
imp 12185 89
all 12186
imp 12187 89
+ 10327 17
= 1239 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12188 12194
imp 12195 89
* 10322 1
= 12197 5
imp 12198 89
all 12199
imp 12200 89
+ 1239 5
= 12202 12189
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12188 12207
imp 12208 89
imp 12201 12209
imp 12196 12210
all 12211
all 12212
= 1501 539
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 537 12218
imp 12219 89
+ 1501 5
= 12221 539
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 537 12226
imp 12227 89
imp 551 12228
imp 12220 12229
all 12230
all 12231
all 12232
spec 565 589 1903
spec 12233 272 12234
spec 12213 5 12235
spec 12184 1 12236
spec 12154 12156 12237
mp 605 12238 1903
= 11216 11959
imp 12240 89
all 12241
imp 12242 89
* 866 596
s 12244
* 12245 132
s 12246
= 12140 12247
imp 12248 89
all 12249
imp 12250 89
* 12247 5
= 12140 12252
imp 12253 89
all 12254
imp 12255 89
imp 12251 12256
= 12169 17
imp 12258 89
all 12259
imp 12260 89
= 12169 69
imp 12262 89
all 12263
imp 12264 89
imp 12261 12265
all 12266
spec 342 11893 1903
spec 12267 11896 12268
spec 12257 12155 12269
= 7 589
imp 12271 89
all 12272
imp 12273 89
* 6 596
s 12275
* 12276 1
= 12277 12247
imp 12278 89
all 12279
imp 12280 89
imp 12274 12281
spec 12282 5 1903
mp 588 12283 1903
mp 12243 12270 12284
mp 12139 12239 12285
intro 12286
intro 12287
gen 12288
gen 12289
mp 11974 12135 12290
intro 12291
mp 11977 11983 12292
intro 12293
mp 11945 1903 12294
intro 12295
gen 12296
mp 11904 11927 12297
intro 12298
dne 12299
intro 12300
intro 12301
intro 12302
gen 12303
gen 12304
gen 12305
gen 12306
mp 629 11887 12307
intro 12308
mp 537 1903 1903
intro 12310
intro 12311
mp 545 1903 12312
intro 12313
dne 12314
mp 537 1903 12315
mp 543 1903 1903
intro 12317
intro 12318
mp 545 1903 12319
intro 12320
dne 12321
+ 589 17
= 12323 11928
imp 12324 89
all 12325
imp 12326 89
= 11138 17
imp 12328 89
all 12329
+ 596 117
+ 10583 132
= 12331 12332
imp 12333 89
all 12334
imp 12335 89
* 8 10551
+ 12337 117
= 12323 12338
spec 12334 8 1903
* 18 10578
+ 12341 132
= 7500 12342
* 5 10551
+ 12344 117
= 1 596
refl 589
law 12347
subst 12346 589 12345 1903 12348
* 17 10578
+ 12350 132
+ 12351 1
= 12352 12342
* 10578 5
= 1 12354
refl 11138
law 12356
subst 12355 11138 17 1903 12357
subst 2770 17 11138 12358 4750
+ 12351 12354
= 12360 1
* 1 6631
* 5 6631
+ 273 117
+ 12363 12364
+ 5 12365
+ 3506 12366
+ 12362 12367
+ 1 12368
= 1 12342
= 12342 1
+ 12363 273
+ 5 12372
+ 3506 12373
+ 12362 12374
+ 1 12375
+ 12376 117
* 272 589
* 5 12378
* 17 12378
+ 12380 8000
+ 17 12381
+ 927 12382
+ 12379 12383
+ 5 12384
+ 12385 132
= 12386 1
+ 12375 117
+ 1 12388
+ 12384 132
+ 5 12390
= 12391 8
= 12390 1
+ 12374 117
+ 12362 12394
+ 12383 132
+ 12379 12396
+ 12379 1
= 12397 12398
= 12396 1
+ 12373 117
+ 3506 12401
+ 12382 132
+ 927 12403
+ 927 1
= 12404 12405
= 12403 1
+ 12372 117
+ 5 12408
+ 12381 132
+ 17 12410
= 12411 25
+ 12381 1
+ 8000 1
+ 12380 12414
= 12413 12415
* 589 596
* 117 12417
+ 12418 5
+ 12419 1
+ 12418 8
= 12420 12421
all 12422
spec 23 12363 1903
spec 12423 273 12424
spec 12416 117 12425
refl 12409
law 12427
subst 12412 12408 12365 12426 12428
+ 12382 1
+ 17 12413
= 12430 12431
+ 117 8
= 164 12433
all 12434
spec 23 5 1903
spec 12435 12372 12436
spec 12432 117 12437
subst 12407 12409 12366 12429 12438
refl 12402
law 12440
subst 12406 12401 12366 12439 12441
+ 12383 1
+ 927 12430
= 12443 12444
+ 5987 5
+ 12446 1
+ 5987 8
= 12447 12448
all 12449
spec 23 3506 1903
spec 12450 12373 12451
spec 12445 117 12452
subst 12400 12402 12367 12442 12453
refl 12395
law 12455
subst 12399 12394 12367 12454 12456
+ 12384 1
+ 12379 12443
= 12458 12459
* 17 12417
+ 12461 5
+ 12462 1
+ 12461 8
= 12463 12464
all 12465
spec 23 12362 1903
spec 12466 12374 12467
spec 12460 117 12468
subst 12393 12395 12368 12457 12469
refl 12389
law 12471
subst 12392 12388 12368 12470 12472
+ 12385 1
+ 5 12458
= 12474 12475
spec 23 1 1903
spec 22 12375 12477
spec 12476 117 12478
subst 12387 12389 12369 12473 12479
= 12342 11309
= 12341 1
+ 6631 272
+ 51 12483
* 13 12484
+ 5 17
+ 12378 589
+ 51 12487
* 12486 12488
= 12489 1
+ 12362 3506
+ 1 12491
+ 12492 12373
+ 12379 927
+ 5 12494
+ 12495 12382
= 12496 1
+ 12491 12373
+ 1 12498
+ 12494 12382
+ 5 12500
= 12501 8
+ 12494 1
+ 12379 12405
= 12503 12504
spec 12466 3506 12467
spec 12505 12373 12506
refl 12499
law 12508
subst 12502 12498 12375 12507 12509
+ 12495 1
+ 5 12503
= 12511 12512
spec 22 12491 12477
spec 12513 12373 12514
subst 12497 12499 12376 12510 12515
* 1 12484
* 5 12484
+ 12517 12518
* 5 12488
* 17 12488
+ 12520 12521
= 12522 1
+ 12492 12518
+ 12495 12521
= 12525 12511
= 12521 1
* 5 12483
+ 1814 12528
* 17 51
* 17 12487
+ 12530 12531
= 12532 1
+ 5 12528
+ 17 12531
= 12535 25
+ 12378 1
* 17 12537
+ 12380 70
= 12538 12539
* 117 8
+ 153 331
= 12541 12542
all 12543
spec 74 5 1903
spec 12544 6631 12545
spec 12540 272 12546
refl 12534
law 12548
subst 12536 12528 12372 12547 12549
+ 1 12531
= 12532 12551
refl 12529
law 12553
subst 12552 1814 5 7239 12554
subst 12533 12534 12373 12550 12555
* 17 309
+ 12530 70
= 12557 12558
spec 12544 51 12545
spec 12559 12483 12560
subst 12527 12529 12373 12556 12561
refl 12524
law 12563
subst 12526 12518 12373 12562 12564
+ 1 12521
= 12522 12566
= 12520 1
* 1 12483
+ 52 12569
* 5 12487
+ 1814 12571
= 12572 1
+ 1 12569
+ 5 12571
= 12575 8
* 5 12537
+ 12379 59
= 12577 12578
spec 74 1 1903
spec 73 6631 12580
spec 12579 272 12581
refl 12574
law 12583
subst 12576 12569 12491 12582 12584
+ 1 12571
= 12572 12586
refl 12570
law 12588
subst 12587 52 1 4737 12589
subst 12573 12574 12492 12585 12590
* 5 309
+ 1814 59
= 12592 12593
spec 73 51 12580
spec 12594 12483 12595
subst 12568 12570 12492 12591 12596
refl 12519
law 12598
subst 12567 12517 12492 12597 12599
subst 12523 12524 12493 12565 12600
* 12486 1
+ 59 70
= 12602 12603
spec 80 1 1903
spec 79 5 12605
spec 12604 12484 12606
subst 12490 12519 12493 12601 12607
subst 12490 12493 12376 12516 12608
* 13 10551
* 12486 10578
= 12611 12602
= 10578 1
+ 12483 51
+ 12487 51
= 12615 1
+ 51 272
+ 6631 12617
+ 12378 309
+ 51 12537
= 12619 12620
+ 12417 8
+ 12417 1
+ 5 12623
= 12622 12624
all 12625
spec 34 6631 1903
spec 12626 51 12627
spec 12621 272 12628
+ 6631 7543
+ 589 51
+ 12378 12631
= 12632 12537
+ 1 589
= 1493 12634
spec 15 272 1903
spec 12635 51 12636
refl 12630
law 12638
subst 12633 7543 12617 12637 12639
+ 12487 1
+ 12378 1493
= 12641 12642
+ 12417 5
+ 12644 1
= 12645 12622
all 12646
spec 23 6631 1903
spec 12647 272 12648
spec 12643 51 12649
subst 12616 12630 12618 12640 12650
subst 12616 12618 12484 12629 12651
s 12483
= 1 12615
+ 12483 0
s 12655
+ 12487 0
s 12657
= 12658 198
add0 12483
law 12660
refl 12656
law 12662
subst 12659 12655 12483 12661 12663
addS 12483 0
law 12665
subst 12616 12656 12653 12664 12666
refl 12614
law 12668
subst 12654 12614 12653 12667 12669
= 10578 198
= 10577 1
* 7529 272
* 12617 589
= 12674 1
+ 272 6631
spec 12635 6631 12636
+ 12013 6631
* 51 589
+ 12679 12378
+ 1 12378
= 12680 12681
spec 56 272 1903
refl 12678
law 12684
subst 12682 12013 272 12683 12685
* 12617 1
+ 55 1273
= 12687 12688
+ 51 5
* 12690 1
+ 55 59
= 12691 12692
all 12693
spec 80 51 1903
spec 12694 132 12695
spec 12689 272 12696
subst 12675 12678 12676 12686 12697
subst 12675 12676 12483 12677 12698
= 10577 3970
= 640 1
= 1 7543
= 7543 1
+ 132 0
s 12704
= 7164 198
add0 132
law 12707
refl 12705
law 12709
subst 12706 12704 132 12708 12710
addS 132 0
law 12712
subst 12703 12705 638 12711 12713
refl 7541
law 12715
subst 12702 7541 638 12714 12716
subst 12701 7541 7529 7546 12717
refl 10550
law 12719
subst 12700 638 7529 12718 12720
subst 12672 12673 12483 12699 12721
refl 10551
law 12723
subst 12671 10550 12483 12722 12724
subst 12613 12653 12614 12670 12725
subst 12613 12614 12484 12652 12726
refl 12610
law 12728
subst 12612 10551 12484 12727 12729
= 12341 10583
spec 11869 1 11870
refl 12337
law 12733
subst 12731 8 13 12732 12734
subst 12482 12610 12485 12730 12735
subst 12482 12485 12376 12609 12736
refl 12338
law 12738
subst 12481 12337 12376 12737 12739
subst 12371 12377 12369 12480 12740
subst 12370 12338 12369 12741 12739
+ 12366 12492
+ 8000 132
+ 12380 12744
+ 17 12745
+ 12746 12495
= 12747 1
+ 3506 12365
+ 12362 12749
+ 1 12750
+ 5 12751
+ 927 12745
+ 12379 12753
+ 5 12754
+ 17 12755
= 12756 1
+ 5 12750
+ 1 12758
+ 17 12754
+ 5 12760
= 12761 8
= 12760 1
+ 5 12749
+ 12362 12764
+ 17 12753
+ 12379 12766
= 12767 12398
+ 17 12405
+ 927 25
= 12769 12770
+ 5 118
= 12433 12772
all 12773
spec 34 5 1903
spec 12774 3506 12775
spec 12771 12365 12776
refl 12765
law 12778
subst 12768 12764 12367 12777 12779
+ 17 12398
+ 12379 25
= 12781 12782
spec 12774 12362 12775
spec 12783 12749 12784
subst 12763 12765 12368 12780 12785
refl 12759
law 12787
subst 12762 12758 12368 12786 12788
spec 12774 1 12775
spec 32 12750 12790
subst 12757 12759 12369 12789 12791
+ 12365 12492
+ 5 12793
+ 12745 12495
+ 17 12795
= 12796 25
= 12795 1
+ 3506 12364
+ 12362 12799
+ 1 12800
+ 12363 12801
+ 927 12744
+ 12379 12803
+ 5 12804
+ 12380 12805
= 12806 1
+ 12363 12800
+ 1 12808
+ 12380 12804
+ 5 12810
= 12811 8
= 12810 1
+ 12363 12799
+ 12362 12814
+ 12380 12803
+ 12379 12816
= 12817 12398
+ 12380 12405
+ 12380 1
+ 927 12820
= 12819 12821
+ 12418 1
+ 5 12823
= 12421 12824
all 12825
spec 34 12363 1903
spec 12826 3506 12827
spec 12822 12364 12828
refl 12815
law 12830
subst 12818 12814 12749 12829 12831
+ 12380 12398
+ 12379 12820
= 12833 12834
spec 12826 12362 12827
spec 12835 12799 12836
subst 12813 12815 12750 12832 12837
refl 12809
law 12839
subst 12812 12808 12750 12838 12840
+ 12380 8
+ 5 12820
= 12842 12843
spec 12826 1 12827
spec 12844 12800 12845
subst 12807 12809 12751 12841 12846
+ 12364 12492
+ 12363 12848
+ 12744 12495
+ 12380 12850
= 12851 12820
= 12850 1
+ 3506 117
+ 12362 12854
+ 1 12855
+ 273 12856
+ 927 132
+ 12379 12858
+ 5 12859
+ 8000 12860
= 12861 1
+ 273 12855
+ 1 12863
+ 8000 12859
+ 5 12865
= 12866 8
= 12865 1
+ 273 12854
+ 12362 12869
+ 8000 12858
+ 12379 12871
= 12872 12398
+ 8000 12405
+ 927 12414
= 12874 12875
+ 8803 8
+ 8803 1
+ 5 12878
= 12877 12879
all 12880
spec 34 273 1903
spec 12881 3506 12882
spec 12876 117 12883
refl 12870
law 12885
subst 12873 12869 12799 12884 12886
+ 8000 12398
+ 12379 12414
= 12888 12889
spec 12881 12362 12882
spec 12890 12854 12891
subst 12868 12870 12800 12887 12892
refl 12864
law 12894
subst 12867 12863 12800 12893 12895
+ 8000 8
+ 5 12414
= 12897 12898
spec 12881 1 12882
spec 12899 12855 12900
subst 12862 12864 12801 12896 12901
+ 117 12492
+ 273 12903
+ 132 12495
+ 8000 12905
= 12906 12414
= 12905 1
+ 117 12491
+ 1 12909
+ 132 12494
+ 5 12911
= 12912 8
= 12911 1
+ 117 3506
+ 12362 12915
+ 132 927
+ 12379 12917
= 12918 12398
= 133 11309
spec 15 117 1903
spec 12920 3506 12921
refl 12916
law 12923
subst 12919 12915 12854 12922 12924
+ 132 12398
+ 12379 133
= 12926 12927
+ 272 8
+ 5 1334
= 12929 12930
all 12931
spec 34 117 1903
spec 12932 12362 12933
spec 12928 3506 12934
subst 12914 12916 12855 12925 12935
refl 12910
law 12937
subst 12913 12909 12855 12936 12938
spec 12932 1 12933
spec 7536 12491 12940
subst 12908 12910 12856 12939 12941
refl 12904
law 12943
subst 12907 12903 12856 12942 12944
+ 12744 1
+ 8000 133
= 12946 12947
+ 8803 5
+ 12949 1
= 12950 12877
all 12951
spec 23 273 1903
spec 12952 117 12953
spec 12948 12492 12954
subst 12853 12904 12857 12945 12955
subst 12853 12857 12801 12902 12956
refl 12849
law 12958
subst 12852 12848 12801 12957 12959
+ 12745 1
+ 12380 12946
= 12961 12962
spec 12423 12364 12424
spec 12963 12492 12964
subst 12798 12849 12802 12960 12965
subst 12798 12802 12751 12847 12966
refl 12794
law 12968
subst 12797 12793 12751 12967 12969
+ 12746 1
+ 17 12961
= 12971 12972
spec 12435 12365 12436
spec 12973 12492 12974
subst 12748 12794 12752 12970 12975
subst 12748 12752 12369 12792 12976
+ 12366 11138
+ 12746 12354
= 12979 12971
= 12354 1
* 12484 1
* 12488 5
= 12983 1
* 12483 1
+ 55 12985
* 12487 5
+ 238 12987
= 12988 1
+ 1 12985
+ 5 12987
= 12991 8
= 12987 1
+ 6677 1273
* 12378 5
+ 12995 8726
= 12996 1
+ 12362 1273
+ 12379 8726
= 12999 12398
= 1544 3970
spec 66 272 1903
spec 13001 1 13002
refl 12998
law 13004
subst 13000 1273 3506 13003 13005
+ 1 8726
= 12996 13007
= 12995 1
* 132 3506
* 272 927
= 13011 1
* 3045 272
* 273 1
* 5 1273
= 13014 13015
spec 85 132 7410
spec 13016 272 13017
* 1418 272
* 6660 589
= 13020 3970
spec 4406 1 4407
refl 13019
law 13023
subst 13021 1418 3045 13022 13024
= 1 13020
spec 8730 1 8731
spec 6663 272 13027
subst 13026 13019 13010 13028 13024
subst 13012 13019 13013 13025 13029
subst 13012 13013 12362 13018 13030
* 272 8726
= 13032 1273
refl 6678
law 13034
subst 13033 1273 3506 13003 13035
* 12378 1
* 272 1544
= 13037 13038
spec 8730 272 8731
spec 13039 1 13040
subst 13009 6678 13010 13036 13041
subst 13009 13010 12362 13031 13042
refl 12994
law 13044
subst 13008 6677 12362 13043 13045
subst 12997 12998 12491 13006 13046
* 12487 1
+ 13037 1544
= 13048 13049
* 12644 1
* 12417 1
+ 13052 59
= 13051 13053
all 13054
spec 80 6631 1903
spec 13055 272 13056
spec 13050 1 13057
subst 12993 12994 12491 13047 13058
refl 12990
law 13060
subst 12992 12985 12491 13059 13061
+ 1 12987
= 12988 13063
refl 12986
law 13065
subst 13064 55 1 2949 13066
subst 12989 12990 12492 13062 13067
* 12488 1
+ 55 13048
= 13069 13070
spec 12694 12483 12695
spec 13071 1 13072
subst 12984 12986 12492 13068 13073
= 12354 64
subst 13075 10551 12484 12727 12357
subst 12981 12982 12492 13074 13076
refl 12978
law 13078
subst 12980 11138 12492 13077 13079
+ 1 12354
= 12360 13081
= 12351 1
= 12351 11309
= 12350 1
= 12350 70
refl 12344
law 13087
subst 13086 10551 12484 12727 13088
subst 13085 12518 12373 12562 13089
refl 12345
law 13091
subst 13084 12344 12373 13090 13092
subst 13083 12401 12366 12439 13093
+ 12345 11138
refl 13095
law 13096
subst 13082 12345 12366 13094 13097
subst 12361 12978 12743 13080 13098
subst 12361 12743 12369 12977 13099
subst 12361 12369 12338 12742 13100
subst 12353 11138 17 12359 13101
subst 12343 12345 589 12349 13102
mp 12339 12340 13103
intro 13104
mp 12336 1903 13105
intro 13106
gen 13107
mp 12330 1903 13108
intro 13109
dne 13110
mp 12327 1903 13111
intro 13112
gen 13113
mp 542 12322 13114
intro 13115
dne 13116
mp 556 12316 13117
intro 13118
intro 13119
intro 13120
gen 13121
gen 13122
gen 13123
gen 13124
gen 13125
mp 566 12309 13126
intro 13127
+ 6619 17
* 743 13129
+ 117 13130
= 13131 1
* 1 6637
* 1 3719
* 117 117
* 17 13135
* 1 13136
+ 17 3719
+ 5 13138
+ 13137 13139
+ 13134 13140
+ 13133 13141
+ 64 13142
* 5 13129
+ 13144 117
* 13145 638
+ 13146 17
= 1 13147
= 13147 1
+ 13137 13138
+ 13134 13150
+ 13133 13151
+ 64 13152
+ 13153 5
* 5 6621
* 132 132
* 117 13156
* 5 13157
+ 117 6627
+ 13158 13159
+ 6628 13160
+ 13155 13161
+ 3711 13162
+ 13163 17
= 13164 1
+ 13152 5
+ 64 13166
+ 13162 17
+ 3711 13168
+ 3711 1
= 13169 13170
= 13168 1
+ 13151 5
+ 13133 13173
+ 13161 17
+ 13155 13175
+ 13155 1
= 13176 13177
= 13175 1
+ 13150 5
+ 13134 13180
+ 13160 17
+ 6628 13182
+ 6628 1
= 13183 13184
= 13182 1
+ 13138 5
+ 13137 13187
+ 13159 17
+ 13158 13189
+ 13158 1
= 13190 13191
= 13189 1
+ 5 3719
+ 17 13194
+ 117 25
+ 17 118
= 13196 13197
spec 7537 5 7538
spec 13198 3719 13199
+ 3719 5
+ 17 13201
+ 6627 17
+ 117 13203
= 13204 118
+ 6627 1
+ 1 6627
= 13206 13207
spec 15 3719 1903
spec 13208 5 13209
refl 13202
law 13211
subst 13205 13201 13194 13210 13212
+ 13159 1
+ 117 13206
= 13214 13215
spec 7556 3719 7557
spec 13216 5 13217
subst 13193 13202 13195 13213 13218
subst 13193 13195 13139 13200 13219
refl 13188
law 13221
subst 13192 13187 13139 13220 13222
+ 13160 1
+ 13158 13214
= 13224 13225
* 272 272
* 132 13227
* 17 13228
+ 13229 5
+ 13230 1
+ 13229 8
= 13231 13232
all 13233
spec 23 13137 1903
spec 13234 13138 13235
spec 13226 5 13236
subst 13186 13188 13140 13223 13237
refl 13181
law 13239
subst 13185 13180 13140 13238 13240
+ 13161 1
+ 6628 13224
= 13242 13243
* 17 6631
+ 13245 5
+ 13246 1
+ 13245 8
= 13247 13248
all 13249
spec 23 13134 1903
spec 13250 13150 13251
spec 13244 5 13252
subst 13179 13181 13141 13241 13253
refl 13174
law 13255
subst 13178 13173 13141 13254 13256
+ 13162 1
+ 13155 13242
= 13258 13259
* 17 874
+ 13261 5
+ 13262 1
+ 13261 8
= 13263 13264
all 13265
spec 23 13133 1903
spec 13266 13151 13267
spec 13260 5 13268
subst 13172 13174 13142 13257 13269
refl 13167
law 13271
subst 13171 13166 13142 13270 13272
+ 13163 1
+ 3711 13258
= 13274 13275
+ 13201 1
+ 3719 8
= 13277 13278
all 13279
spec 23 64 1903
spec 13280 13152 13281
spec 13276 5 13282
subst 13165 13167 13143 13273 13283
= 13147 42
= 13146 1
+ 13134 17
+ 64 13287
* 13288 7473
+ 6628 117
+ 3711 13290
* 13291 7529
= 13292 1
+ 64 13133
+ 13294 13151
+ 3711 13155
+ 13296 1
+ 3711 13177
= 13297 13298
spec 13280 13133 13281
spec 13299 13151 13300
* 64 7473
* 13287 7473
+ 13302 13303
* 3711 7529
* 13290 7529
+ 13305 13306
= 13307 1
+ 13294 13303
+ 13296 13306
= 13310 13297
= 13306 1
+ 13134 13137
+ 13313 13138
+ 6628 13158
+ 13315 1
+ 6628 13191
= 13316 13317
spec 13250 13137 13251
spec 13318 13138 13319
* 13134 7473
* 17 7473
+ 13321 13322
* 6628 7529
* 117 7529
+ 13324 13325
= 13326 1
+ 13313 13322
+ 13315 13325
= 13329 13316
= 13325 1
+ 12530 3719
+ 2714 6627
= 13333 13207
spec 53 17 1903
refl 13332
law 13336
subst 13334 12530 17 13335 13337
* 117 309
+ 2714 331
= 13339 13340
* 132 8
+ 4881 1418
= 13342 13343
all 13344
spec 74 17 1903
spec 13345 51 13346
spec 13341 117 13347
subst 13331 13332 13138 13338 13348
refl 13328
law 13350
subst 13330 13322 13138 13349 13351
+ 1 13325
= 13326 13353
= 13324 1
* 13134 51
* 13134 117
+ 13356 13357
* 6628 51
* 6628 132
+ 13359 13360
= 13361 1
+ 13134 13357
+ 6628 13360
= 13364 13184
= 13360 1
* 3719 117
* 1 13367
* 6627 132
* 5 13369
= 13370 59
* 6627 1
* 117 1418
= 13372 13373
all 7421
spec 86 17 1903
spec 13375 117 13376
spec 13374 117 13377
refl 13368
law 13379
subst 13371 13367 13136 13378 13380
* 6628 1
* 5 13372
= 13382 13383
spec 85 3719 7410
spec 13384 117 13385
subst 13366 13368 13137 13381 13386
refl 13363
law 13388
subst 13365 13357 13137 13387 13389
+ 1 13360
= 13361 13391
spec 53 13134 1903
refl 13358
law 13394
subst 13392 13356 13134 13393 13395
subst 13362 13363 13313 13390 13396
* 6628 309
+ 13359 13382
= 13398 13399
* 13245 8
* 13245 5
* 13245 1
+ 13402 13403
= 13401 13404
all 13405
spec 74 13134 1903
spec 13406 51 13407
spec 13400 117 13408
subst 13355 13358 13313 13397 13409
refl 13323
law 13411
subst 13354 13321 13313 13410 13412
subst 13327 13328 13314 13352 13413
* 13290 1
+ 13382 331
= 13415 13416
* 13246 1
+ 13403 59
= 13418 13419
all 13420
spec 80 13134 1903
spec 13421 17 13422
spec 13417 7473 13423
subst 13312 13323 13314 13414 13424
subst 13312 13314 13151 13320 13425
refl 13309
law 13427
subst 13311 13303 13151 13426 13428
+ 1 13306
= 13307 13430
= 13305 1
* 64 51
* 64 117
+ 13433 13434
* 3711 51
* 3711 132
+ 13436 13437
= 13438 1
+ 64 13434
+ 3711 13437
= 13441 13170
* 3711 1
* 5 70
= 13443 13444
spec 85 5 7410
spec 13445 117 13446
refl 13440
law 13448
subst 13442 13434 13133 13447 13449
+ 1 13437
= 13438 13451
spec 53 64 1903
refl 13435
law 13454
subst 13452 13433 64 13453 13455
subst 13439 13440 13294 13450 13456
* 3711 309
+ 13436 13443
= 13458 13459
* 3719 8
* 3719 5
* 3719 1
+ 13462 13463
= 13461 13464
all 13465
spec 74 64 1903
spec 13466 51 13467
spec 13460 117 13468
subst 13432 13435 13294 13457 13469
refl 13304
law 13471
subst 13431 13302 13294 13470 13472
subst 13308 13309 13295 13429 13473
* 13291 1
+ 13443 13415
= 13475 13476
* 13201 1
+ 13463 59
= 13478 13479
all 13480
spec 80 64 1903
spec 13481 13287 13482
spec 13477 7473 13483
subst 13293 13304 13295 13474 13484
subst 13293 13295 13153 13301 13485
* 13288 376
* 13291 638
= 13488 13475
= 638 1
spec 12920 51 12921
= 1 7541
= 7541 1
= 12705 198
add0 117
law 13495
refl 7508
law 13497
subst 13494 7256 117 13496 13498
addS 117 0
law 13500
subst 13493 7508 376 13499 13501
refl 7504
law 13503
subst 13492 7504 376 13502 13504
subst 13490 7504 7473 13491 13505
refl 13487
law 13507
subst 13489 376 7473 13506 13508
* 1 638
= 13146 13510
= 13145 1
+ 64 13134
+ 13513 17
+ 3711 6628
+ 13515 1
+ 3711 13184
= 13516 13517
spec 13280 13134 13281
spec 13518 17 13519
= 13145 7500
= 13144 1
* 1 13194
* 5 25
+ 3711 59
= 13524 13525
spec 73 5 12580
spec 13526 3719 13527
= 13144 59
= 13129 1
= 13129 42
spec 6651 17 6652
refl 522
law 13533
subst 13531 426 3719 13532 13534
subst 13530 13201 13194 13210 13535
refl 525
law 13537
subst 13529 522 13194 13536 13538
subst 13522 13523 13513 13528 13539
refl 526
law 13541
subst 13521 525 13513 13540 13542
subst 13512 13514 13288 13520 13543
refl 527
law 13545
subst 13511 526 13288 13544 13546
subst 13286 13487 13289 13509 13547
subst 13286 13289 13153 13486 13548
refl 528
law 13550
subst 13285 527 13153 13549 13551
subst 13149 13154 13143 13284 13552
subst 13148 528 13143 13553 13551
+ 13137 13194
+ 13134 13555
+ 13133 13556
+ 64 13557
+ 17 13558
+ 17 6627
+ 13158 13560
+ 6628 13561
+ 13155 13562
+ 3711 13563
+ 117 13564
= 13565 1
+ 17 13557
+ 64 13567
+ 117 13563
+ 3711 13569
= 13570 13170
= 13569 1
+ 17 13556
+ 13133 13573
+ 117 13562
+ 13155 13575
= 13576 13177
= 13575 1
+ 17 13555
+ 13134 13579
+ 117 13561
+ 6628 13581
= 13582 13184
= 13581 1
+ 13137 13195
+ 117 13560
+ 13158 13586
= 13587 13191
refl 13585
law 13589
subst 13588 13195 13139 13200 13590
+ 117 13191
+ 13158 118
= 13592 13593
spec 7537 13137 7538
spec 13594 13194 13595
subst 13584 13585 13140 13591 13596
refl 13580
law 13598
subst 13583 13579 13140 13597 13599
+ 117 13184
+ 6628 118
= 13601 13602
spec 7537 13134 7538
spec 13603 13555 13604
subst 13578 13580 13141 13600 13605
refl 13574
law 13607
subst 13577 13573 13141 13606 13608
+ 117 13177
+ 13155 118
= 13610 13611
spec 7537 13133 7538
spec 13612 13556 13613
subst 13572 13574 13142 13609 13614
refl 13568
law 13616
subst 13571 13567 13142 13615 13617
+ 117 13170
+ 3711 118
= 13619 13620
spec 7537 64 7538
spec 13621 13557 13622
subst 13566 13568 13143 13618 13623
= 13131 118
= 13130 1
+ 1 1048
+ 51 13627
* 13628 13194
+ 5 3707
+ 51 13630
* 13631 13560
= 13632 1
+ 13133 13313
+ 64 13634
+ 13194 13635
+ 13155 13315
+ 3711 13637
+ 13560 13638
= 13639 1
+ 13137 3719
+ 13134 13641
+ 13133 13642
+ 64 13643
+ 5 13644
+ 13158 6627
+ 6628 13646
+ 13155 13647
+ 3711 13648
+ 17 13649
= 13650 1
+ 5 13643
+ 64 13652
+ 17 13648
+ 3711 13654
= 13655 13170
= 13654 1
+ 5 13642
+ 13133 13658
+ 17 13647
+ 13155 13660
= 13661 13177
= 13660 1
+ 5 13641
+ 13134 13664
+ 17 13646
+ 6628 13666
= 13667 13184
+ 17 13191
+ 13158 25
= 13669 13670
spec 12774 13137 12775
spec 13671 3719 13672
refl 13665
law 13674
subst 13668 13664 13555 13673 13675
+ 17 13184
+ 6628 25
= 13677 13678
spec 12774 13134 12775
spec 13679 13641 13680
subst 13663 13665 13556 13676 13681
refl 13659
law 13683
subst 13662 13658 13556 13682 13684
+ 17 13177
+ 13155 25
= 13686 13687
spec 12774 13133 12775
spec 13688 13642 13689
subst 13657 13659 13557 13685 13690
refl 13653
law 13692
subst 13656 13652 13557 13691 13693
+ 17 13170
+ 3711 25
= 13695 13696
spec 12774 64 12775
spec 13697 13643 13698
subst 13651 13653 13558 13694 13699
+ 3719 13635
+ 5 13701
+ 6627 13638
+ 17 13703
= 13704 25
= 13703 1
+ 3719 13634
+ 64 13707
+ 6627 13637
+ 3711 13709
= 13710 13170
= 13709 1
+ 3719 13313
+ 13133 13713
+ 6627 13315
+ 13155 13715
= 13716 13177
= 13715 1
+ 3719 13137
+ 13134 13719
+ 6627 13158
+ 6628 13721
= 13722 13184
spec 13208 13137 13209
refl 13720
law 13725
subst 13723 13719 13641 13724 13726
+ 6627 13184
+ 6628 13206
= 13728 13729
+ 6631 8
+ 6631 1
+ 5 13732
= 13731 13733
all 13734
spec 34 3719 1903
spec 13735 13134 13736
spec 13730 13137 13737
subst 13718 13720 13642 13727 13738
refl 13714
law 13740
subst 13717 13713 13642 13739 13741
+ 6627 13177
+ 13155 13206
= 13743 13744
spec 13735 13133 13736
spec 13745 13313 13746
subst 13712 13714 13643 13742 13747
refl 13708
law 13749
subst 13711 13707 13643 13748 13750
+ 6627 13170
+ 3711 13206
= 13752 13753
spec 13735 64 13736
spec 13754 13634 13755
subst 13706 13708 13644 13751 13756
refl 13702
law 13758
subst 13705 13701 13644 13757 13759
+ 13560 1
+ 17 13206
= 13761 13762
spec 12435 3719 12436
spec 13763 13635 13764
subst 13640 13702 13645 13760 13765
subst 13640 13645 13558 13700 13766
* 51 13194
* 13627 13194
+ 13768 13769
* 51 13560
* 13630 13560
+ 13771 13772
= 13773 1
+ 13194 13769
+ 13560 13772
= 13776 13761
= 13772 1
+ 13133 13137
+ 13513 13779
+ 13155 13158
+ 13515 13781
= 13782 1
+ 13134 13779
+ 64 13784
+ 6628 13781
+ 3711 13786
= 13787 13170
+ 6628 13177
+ 13155 13184
= 13789 13790
+ 13245 1
+ 5 13792
= 13248 13793
all 13794
spec 34 13134 1903
spec 13795 13133 13796
spec 13791 13137 13797
refl 13785
law 13799
subst 13788 13784 13634 13798 13800
spec 13518 13779 13519
subst 13783 13785 13635 13801 13802
* 1048 13194
+ 13523 13804
* 5 13560
* 3707 13560
+ 13806 13807
= 13808 1
+ 13513 13804
+ 13515 13807
= 13811 13516
= 13807 1
* 1048 5
* 1048 3719
+ 13814 13815
* 3707 17
* 3707 6627
+ 13817 13818
= 13819 1
+ 13133 13815
+ 13155 13818
= 13822 13177
= 13818 1
* 117 3719
* 1 13825
* 132 6627
* 5 13827
= 13828 59
= 13827 1
* 426 117
* 6619 132
= 13832 3045
refl 13831
law 13834
subst 13833 426 3719 13532 13835
= 1 13832
* 6619 1
* 132 331
= 13838 13839
spec 6664 17 6665
spec 13840 117 13841
subst 13837 13831 13825 13842 13835
subst 13830 13831 13367 13836 13843
subst 13830 13367 13136 13378 13844
refl 13826
law 13846
subst 13829 13825 13136 13845 13847
spec 7409 3719 7411
subst 13824 13826 13137 13848 13849
refl 13821
law 13851
subst 13823 13815 13137 13850 13852
+ 1 13818
= 13819 13854
= 13817 1
* 1 153
* 5 151
= 13858 59
refl 13857
law 13860
subst 13859 153 6637 6653 13861
spec 7409 5 7411
subst 13856 13857 13133 13862 13863
refl 13816
law 13865
subst 13855 13814 13133 13864 13866
subst 13820 13821 13779 13853 13867
* 3707 25
+ 13817 7407
= 13869 13870
* 3708 8
* 3708 5
* 3708 1
+ 13873 13874
= 13872 13875
all 13876
spec 74 1048 1903
spec 13877 5 13878
spec 13871 3719 13879
subst 13813 13816 13779 13868 13880
refl 13810
law 13882
subst 13812 13804 13779 13881 13883
+ 1 13807
= 13808 13885
refl 13805
law 13887
subst 13886 13523 13513 13528 13888
subst 13809 13810 13780 13884 13889
* 13630 1
+ 59 7407
= 13891 13892
spec 79 1048 12605
spec 13893 13194 13894
subst 13778 13805 13780 13890 13895
subst 13778 13780 13635 13803 13896
refl 13775
law 13898
subst 13777 13769 13635 13897 13899
+ 1 13772
= 13773 13901
= 13771 1
* 51 3719
+ 238 13904
* 51 6627
+ 8196 13906
= 13907 1
+ 5 13904
+ 17 13906
= 13910 25
spec 56 3719 1903
refl 13909
law 13913
subst 13911 13904 3719 13912 13914
+ 1 13906
= 13907 13916
spec 56 5 1903
refl 13905
law 13919
subst 13917 238 5 13918 13920
subst 13908 13909 13194 13915 13921
* 51 25
+ 8196 55
= 13923 13924
* 51 8
+ 238 55
= 13926 13927
all 13928
spec 74 51 1903
spec 13929 5 13930
spec 13925 3719 13931
subst 13903 13905 13194 13922 13932
refl 13770
law 13934
subst 13902 13768 13194 13933 13935
subst 13774 13775 13636 13900 13936
* 13631 1
+ 55 13891
= 13938 13939
spec 12694 13627 12695
spec 13940 13194 13941
subst 13633 13770 13636 13937 13942
subst 13633 13636 13558 13767 13943
* 13628 522
* 13631 13129
= 13946 13938
refl 13945
law 13948
subst 13947 522 13194 13536 13949
* 1 13129
= 13130 13951
= 743 1
+ 13627 51
+ 13630 51
= 13955 1
+ 51 1048
+ 1 13957
+ 5 309
+ 51 8
= 13959 13960
spec 34 1 1903
spec 33 51 13962
spec 13961 1048 13963
+ 1048 51
+ 1 13965
+ 3707 51
+ 5 13967
= 13968 8
+ 3707 1
+ 1 3707
= 13970 13971
spec 15 1048 1903
spec 13972 51 13973
refl 13966
law 13975
subst 13969 13965 13957 13974 13976
+ 13630 1
+ 5 13970
= 13978 13979
spec 22 1048 12477
spec 13980 51 13981
subst 13956 13966 13958 13977 13982
subst 13956 13958 13628 13964 13983
s 13627
= 1 13955
+ 13627 0
s 13987
+ 13630 0
s 13989
= 13990 198
add0 13627
law 13992
refl 13988
law 13994
subst 13991 13987 13627 13993 13995
addS 13627 0
law 13997
subst 13956 13988 13985 13996 13998
refl 13954
law 14000
subst 13986 13954 13985 13999 14001
= 743 198
= 645 1
* 7473 1
* 7529 5
= 14006 1
+ 55 331
+ 238 4881
= 14009 1
+ 1 331
+ 5 4881
= 14012 8
refl 14011
law 14014
subst 14013 331 1048 7414 14015
+ 1 4881
= 14009 14017
refl 14008
law 14019
subst 14018 55 1 2949 14020
subst 14010 14011 13627 14016 14021
* 7529 1
+ 55 1418
= 14023 14024
spec 12694 117 12695
spec 14025 1 14026
subst 14007 14008 13627 14022 14027
= 645 64
refl 381
law 14030
subst 14029 376 7473 13506 14031
subst 14004 14005 13627 14028 14032
refl 521
law 14034
subst 14003 381 13627 14033 14035
subst 13953 13985 13954 14002 14036
subst 13953 13954 13628 13984 14037
refl 523
law 14039
subst 13952 521 13628 14038 14040
subst 13626 13945 13629 13950 14041
subst 13626 13629 13558 13944 14042
refl 524
law 14044
subst 13625 523 13558 14043 14045
subst 13132 13559 13143 13624 14046
subst 13132 13143 528 13554 14047
gen 14048
gen 14049
gen 14050
gen 14051
mp 533 13128 14052
intro 14053
imp 500 11900
all 14055
imp 14056 89
all 14057
imp 14058 89
imp 209 14059
all 14060
spec 14060 1 1903
spec 97 1 1903
mp 97 14062 14063
intro 14064
imp 380 11900
all 14066
imp 14067 89
all 14068
imp 14069 89
imp 456 14070
imp 14060 14071
all 14072
= 7 0
imp 14074 89
all 14075
imp 14076 89
imp 14077 511
all 14078
imp 14079 89
all 14080
imp 14081 89
imp 102 14082
ind 14060
* 6 117
s 14085
* 14086 1
* 258 0
s 14088
= 14087 14089
imp 14090 89
all 14091
imp 14092 89
imp 14077 14093
all 14094
spec 14080 0 1903
spec 186 1 1903
imp 102 191
imp 256 14098
= 742 17
imp 14100 89
all 14101
imp 14102 89
imp 113 8306
imp 14103 14104
all 14105
spec 130 198 1903
spec 14106 0 14107
spec 14099 1 14108
mp 14077 14109 1903
mp 102 14110 4890
mp 185 14097 14111
intro 14112
dne 14113
intro 14114
gen 14115
mp 14095 14096 14116
intro 14117
intro 14118
mp 14083 14084 14119
spec 11097 5 11098
mp 107 14121 11100
mp 456 14122 1903
mp 209 1903 14123
= 7 638
imp 14125 89
all 14126
imp 14127 89
* 10578 17
s 14129
= 11910 14130
imp 14131 89
all 14132
imp 14133 89
imp 14128 14134
all 14135
imp 14136 89
all 14137
imp 14138 89
* 461 5
= 14140 12104
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
= 118 117
imp 14147 89
all 14148
imp 14149 89
* 591 5
= 14151 12115
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 11891 14158
imp 12043 14159
imp 10576 14160
imp 4440 14161
imp 10143 5156
imp 322 14163
all 14164
* 762 5
s 12140
= 14166 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 456 14174
imp 10703 14175
imp 14165 14176
imp 10622 14177
all 14178
= 309 596
imp 14180 89
all 14181
imp 14182 89
imp 441 5177
imp 322 14184
all 14185
* 795 5
* 9864 1
s 14188
= 14187 14189
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 456 14196
imp 452 14197
imp 14186 14198
imp 14183 14199
all 14200
all 14201
spec 477 117 1903
spec 14202 17 14203
spec 14179 17 14204
spec 14162 5 14205
mp 437 14206 1903
mp 448 14207 1903
spec 97 17 1903
mp 14150 14208 14209
mp 817 14210 1903
= 7 640
imp 14212 89
all 14213
imp 14214 89
* 12245 17
s 14216
= 12277 14217
imp 14218 89
all 14219
imp 14220 89
imp 14215 14221
all 14222
imp 14223 89
all 14224
imp 14225 89
= 7 866
imp 14227 89
all 14228
imp 14229 89
* 10847 1
* 10878 17
s 14232
= 14231 14233
imp 14234 89
all 14235
imp 14236 89
imp 14230 14237
all 14238
imp 14239 89
all 14240
imp 14241 89
* 132 14217
+ 14243 17
* 12245 14244
s 14245
= 12277 14246
imp 14247 89
all 14248
imp 14249 89
imp 14215 14250
all 14251
* 17 12104
+ 14253 1
spec 14240 14254 1903
* 795 1
= 14256 5
imp 14257 89
all 14258
imp 14259 89
s 12354
* 11959 14261
* 117 14261
+ 14263 5
* 10578 14264
s 14265
= 1 14246
* 12245 1
s 14268
* 132 14269
+ 14270 1
* 12245 14271
s 14272
* 12247 14269
= 14273 14274
* 10878 1
s 14276
* 5 14277
+ 14278 1
* 10878 14279
s 14280
* 10878 5
s 14282
* 14283 14277
= 14281 14284
all 14285
spec 488 10578 1903
spec 14286 117 14287
spec 14275 5 14288
refl 14266
law 14290
subst 14267 14266 14262 14289 14291
imp 2571 89
* 12247 14217
= 12277 14294
imp 14295 89
all 14296
imp 14297 89
* 10878 272
s 14299
= 14256 14300
imp 14301 89
all 14302
imp 14303 89
* 14300 5
= 14256 14305
imp 14306 89
all 14307
imp 14308 89
imp 14304 14309
= 12197 17
imp 14311 89
all 14312
imp 14313 89
= 12197 69
imp 14315 89
all 14316
imp 14317 89
imp 14314 14318
all 14319
* 198 589
s 14321
spec 342 14322 1903
spec 14320 11959 14323
spec 14310 14261 14324
= 7 272
imp 14326 89
all 14327
imp 14328 89
= 14231 14300
imp 14330 89
all 14331
imp 14332 89
imp 12274 14333
spec 14334 1 1903
spec 214 132 11843
spec 345 1 1903
spec 344 132 14337
mp 14215 14338 1903
mp 5135 14336 14339
mp 14293 14340 1903
mp 14329 14335 14341
mp 12281 14325 14342
mp 14298 1903 14343
intro 14344
* 10878 117
s 14346
* 14300 14347
= 14231 14348
imp 14349 89
all 14350
imp 14351 89
subst 1763 1 132 1903 3683
* 866 767
s 14354
* 14355 1
= 14356 5
imp 14357 89
all 14358
imp 14359 89
* 14261 11959
= 1 14294
* 12247 1
* 1 12247
= 14363 14364
spec 66 11959 1903
spec 14365 14261 14366
refl 14262
law 14368
subst 14362 14262 14361 14367 14369
* 9834 1
= 14371 14217
imp 14372 89
all 14373
imp 14374 89
= 14356 14347
imp 14376 89
all 14377
imp 14378 89
* 14347 5
= 14356 14380
imp 14381 89
all 14382
imp 14383 89
imp 14379 14384
* 1286 800
s 14386
* 14387 1
= 14388 17
imp 14389 89
all 14390
imp 14391 89
= 14388 69
imp 14393 89
all 14394
imp 14395 89
imp 14392 14396
all 14397
spec 342 9805 1903
spec 14398 14261 14399
spec 14385 11959 14400
* 9805 17
= 14402 14261
spec 14373 17 1903
mp 14403 14404 1903
intro 14405
mp 14375 14401 14406
subst 14360 14361 14262 14370 14407
subst 14352 132 1 14353 14408
mp 14298 1903 14409
intro 14410
mp 14293 14345 14411
intro 14412
dne 14413
subst 14260 14262 14266 14292 14414
intro 14415
gen 14416
mp 14252 14255 14417
intro 14418
mp 14242 1903 14419
intro 14420
gen 14421
mp 14143 1903 14422
intro 14423
dne 14424
mp 14226 1903 14425
intro 14426
gen 14427
mp 14146 14211 14428
intro 14429
dne 14430
mp 14139 1903 14431
intro 14432
gen 14433
mp 14058 14124 14434
intro 14435
dne 14436
intro 14437
intro 14438
gen 14439
mp 14073 14120 14440
mp 14061 14065 14441
intro 14442
intro 14443
gen 14444
gen 14445
mp 520 14054 14446
intro 14447
s 153
* 17 14449
+ 14450 5
* 117 14451
s 14452
= 14453 1
* 17 17
* 5 14455
* 1 14456
+ 1369 3711
+ 14457 14458
+ 51 14459
s 426
* 14461 14449
= 1 14462
= 14462 1
+ 51 3711
+ 51 1369
* 14465 14466
+ 51 3719
+ 51 6637
* 14468 14469
= 14470 1
+ 14457 3711
+ 14466 14472
* 5 13136
+ 14474 3719
+ 14469 14475
= 14476 1
+ 1369 14472
+ 51 14478
+ 6637 14475
+ 51 14480
= 14481 309
+ 14474 1
+ 6637 14483
+ 6637 1
+ 14474 14485
= 14484 14486
+ 6621 8
+ 6621 1
+ 5 14489
= 14488 14490
all 14491
spec 34 1369 1903
spec 14492 14457 14493
spec 14487 3711 14494
refl 14479
law 14496
subst 14482 14478 14459 14495 14497
+ 14469 1
+ 51 14485
= 14499 14500
+ 12690 1
= 14502 13960
all 14503
spec 23 51 1903
spec 14504 1369 14505
spec 14501 14472 14506
subst 14477 14479 14460 14498 14507
* 51 14466
* 3711 14466
+ 14509 14510
* 51 14469
* 3719 14469
+ 14512 14513
= 14514 1
+ 14466 14510
+ 14469 14513
= 14517 14499
= 14513 1
+ 3711 14457
+ 3719 1
+ 1 3719
= 14521 14522
spec 15 3711 1903
spec 14523 14457 14524
* 3711 1369
+ 13436 14526
* 3719 51
* 3719 6637
+ 14528 14529
= 14530 1
+ 3711 14526
+ 3719 14529
= 14533 14521
= 14529 1
* 1 14455
* 5 14536
* 5 13135
* 17 14538
= 14539 1
* 64 14455
spec 13445 14455 13446
* 59 14455
* 69 13135
* 1 13135
= 14544 14545
= 70 1369
spec 66 5 1903
spec 14547 1 14548
refl 14543
law 14550
subst 14546 59 64 14549 14551
= 1 14544
spec 6645 1 6646
spec 84 14455 14554
subst 14553 14543 14537 14555 14551
subst 14540 14543 14541 14552 14556
subst 14540 14541 14457 14542 14557
* 17 1369
* 5 14559
* 117 6637
* 17 14561
= 14562 70
= 14561 1
* 1369 17
* 6637 1
* 5 331
= 14566 14567
spec 85 17 7410
spec 14568 17 14569
* 70 17
* 153 117
= 14572 1048
spec 3713 1 3714
refl 14571
law 14575
subst 14573 70 1369 14574 14576
= 1 14572
spec 13375 1 13376
spec 6644 17 14579
subst 14578 14571 14559 14580 14576
subst 14564 14571 14565 14577 14581
subst 14564 14565 14536 14570 14582
refl 14560
law 14584
subst 14563 14559 14536 14583 14585
* 17 331
= 13463 14587
spec 6645 17 6646
spec 14588 1369 14589
subst 14535 14560 14537 14586 14590
subst 14535 14537 14457 14558 14591
refl 14532
law 14593
subst 14534 14526 14457 14592 14594
+ 1 14529
= 14530 14596
spec 53 3711 1903
refl 14527
law 14599
subst 14597 13436 3711 14598 14600
subst 14531 14532 14520 14595 14601
* 3719 309
+ 14528 13463
= 14603 14604
* 6627 8
+ 6630 13372
= 14606 14607
all 14608
spec 74 3711 1903
spec 14609 51 14610
spec 14605 1369 14611
subst 14519 14527 14520 14602 14612
subst 14519 14520 14472 14525 14613
refl 14516
law 14615
subst 14518 14510 14472 14614 14616
+ 1 14513
= 14514 14618
= 14512 1
* 51 1369
+ 2698 14621
* 51 6637
+ 2698 14623
= 14624 1
+ 51 14621
+ 51 14623
= 14627 309
spec 56 1369 1903
refl 14626
law 14630
subst 14628 14621 1369 14629 14631
+ 1 14623
= 14624 14633
refl 14622
law 14635
subst 14634 2698 51 2699 14636
subst 14625 14626 14466 14632 14637
* 51 309
+ 2698 55
= 14639 14640
spec 13929 51 13930
spec 14641 1369 14642
subst 14620 14622 14466 14638 14643
refl 14511
law 14645
subst 14619 14509 14466 14644 14646
subst 14515 14516 14473 14617 14647
* 14468 1
+ 55 13463
= 14649 14650
spec 12694 3711 12695
spec 14651 14466 14652
subst 14471 14511 14473 14648 14653
subst 14471 14473 14460 14508 14654
* 14465 479
* 14468 14449
= 14657 14649
= 14449 1
+ 1369 51
+ 1 6637
= 14485 14661
spec 15 1369 1903
spec 14662 51 14663
s 1369
+ 6637 51
= 1 14666
= 14666 1
+ 1369 0
s 14669
+ 6637 0
s 14671
= 14672 198
add0 1369
law 14674
refl 14670
law 14676
subst 14673 14669 1369 14675 14677
addS 1369 0
law 14679
subst 14668 14670 14665 14678 14680
refl 14660
law 14682
subst 14667 14660 14665 14681 14683
= 14449 198
refl 479
law 14686
subst 14685 70 1369 14574 14687
subst 14659 14665 14660 14684 14688
subst 14659 14660 14466 14664 14689
refl 14656
law 14691
subst 14658 479 14466 14690 14692
* 1 14449
= 14462 14694
= 14461 1
+ 3711 51
spec 14523 51 14524
s 3711
+ 3719 51
= 1 14700
= 14700 1
+ 3711 0
s 14703
+ 3719 0
s 14705
= 14706 198
add0 3711
law 14708
refl 14704
law 14710
subst 14707 14703 3711 14709 14711
addS 3711 0
law 14713
subst 14702 14704 14699 14712 14714
refl 14697
law 14716
subst 14701 14697 14699 14715 14717
= 14461 198
refl 484
law 14720
subst 14719 69 3711 3715 14721
subst 14696 14699 14697 14718 14722
subst 14696 14697 14465 14698 14723
refl 485
law 14725
subst 14695 484 14465 14724 14726
subst 14464 14656 14467 14693 14727
subst 14464 14467 14460 14655 14728
subst 14463 485 14460 14729 14726
+ 14459 51
+ 6637 3719
+ 14474 14732
+ 14733 51
= 14734 1
+ 51 14458
+ 14457 14736
+ 14474 309
+ 51 14483
= 14738 14739
* 17 13157
+ 14741 8
+ 14741 1
+ 5 14743
= 14742 14744
all 14745
spec 34 14457 1903
spec 14746 51 14747
spec 14740 14458 14748
+ 14458 51
+ 14457 14750
+ 14732 51
+ 14474 14752
= 14753 14483
= 14752 1
+ 1369 14465
+ 6637 309
= 14757 14500
spec 14492 51 14493
spec 14758 3711 14759
+ 1369 14697
+ 6637 14700
= 14762 14485
refl 14761
law 14764
subst 14763 14697 14465 14698 14765
+ 14732 1
+ 6637 14521
= 14767 14768
+ 6621 5
+ 14770 1
= 14771 14488
all 14772
spec 23 1369 1903
spec 14773 3711 14774
spec 14769 51 14775
subst 14755 14761 14756 14766 14776
subst 14755 14756 14736 14760 14777
refl 14751
law 14779
subst 14754 14750 14736 14778 14780
+ 14733 1
+ 14474 14767
= 14782 14783
+ 14741 5
+ 14785 1
= 14786 14742
all 14787
spec 23 14457 1903
spec 14788 14458 14789
spec 14784 51 14790
subst 14735 14751 14737 14781 14791
subst 14735 14737 14460 14749 14792
s 14459
= 1 14734
+ 14459 0
s 14796
+ 14733 0
s 14798
= 14799 198
add0 14459
law 14801
refl 14797
law 14803
subst 14800 14796 14459 14802 14804
addS 14459 0
law 14806
subst 14735 14797 14794 14805 14807
refl 14731
law 14809
subst 14795 14731 14794 14808 14810
= 14453 198
= 14452 1
* 1 3711
+ 14814 5
+ 1 14815
* 17 14816
* 5 3719
+ 14818 17
+ 5 14819
* 117 14820
= 14821 1
* 17 14815
+ 70 14823
* 117 14819
+ 153 14825
= 14826 1
+ 1369 14823
+ 6637 14825
= 14829 14485
= 14825 1
* 17 14814
+ 14832 69
* 117 14818
+ 14834 426
= 14835 1
+ 14457 69
+ 14474 426
= 14838 14483
refl 14837
law 14840
subst 14839 69 3711 3715 14841
+ 1 426
= 14835 14843
= 14834 1
* 17 3711
* 1 14846
* 5 13825
= 14848 59
= 13825 1
* 3711 17
spec 14588 17 14589
* 69 17
= 13831 1048
refl 14853
law 14855
subst 14854 69 3711 3715 14856
= 1 13831
* 117 70
= 1225 14859
spec 13375 5 13376
spec 14860 17 14861
subst 14858 14853 14846 14862 14856
subst 14850 14853 14851 14857 14863
subst 14850 14851 14456 14852 14864
refl 14847
law 14866
subst 14849 14846 14456 14865 14867
* 1369 3711
spec 14568 3711 14569
* 70 3711
* 153 3719
= 14872 13134
refl 14871
law 14874
subst 14873 70 1369 14574 14875
= 1 14872
spec 6644 3711 14579
subst 14877 14871 14832 14878 14875
subst 14845 14871 14869 14876 14879
subst 14845 14869 14847 14870 14880
subst 14845 14847 14457 14868 14881
refl 14833
law 14883
subst 14844 14832 14457 14882 14884
subst 14836 14837 14472 14842 14885
+ 14818 1
* 117 14887
+ 14834 331
= 14888 14889
spec 13345 14814 13346
spec 14890 5 14891
subst 14831 14833 14472 14886 14892
refl 14828
law 14894
subst 14830 14823 14472 14893 14895
+ 1 14825
= 14826 14897
refl 14824
law 14899
subst 14898 70 1369 14574 14900
subst 14827 14828 14478 14896 14901
spec 13345 1 13346
spec 12543 14815 14903
subst 14822 14824 14478 14902 14904
subst 14822 14478 14459 14495 14905
= 14452 331
= 14451 1
+ 14815 1
+ 14819 5
= 14910 1
+ 14814 13
+ 14818 8
+ 5 14887
= 14913 14914
* 17 6627
+ 14916 8
+ 14916 1
+ 5 14918
= 14917 14919
all 14920
spec 34 14814 1903
spec 14921 1 14922
spec 14915 5 14923
+ 14814 8
+ 14818 18
= 14926 14887
refl 14925
law 14928
subst 14927 8 13 12732 14929
+ 14819 1
+ 14818 25
= 14931 14932
+ 14916 5
+ 14934 1
= 14935 14917
all 14936
spec 23 14814 1903
spec 14937 5 14938
spec 14933 1 14939
subst 14911 14925 14912 14930 14940
subst 14911 14912 14816 14924 14941
= 14451 13
= 14450 1
* 5 14466
* 17 14469
= 14946 1
+ 5 14814
spec 11869 14814 11870
* 5 1369
+ 1814 14950
* 17 6637
+ 12530 14952
= 14953 1
+ 5 14950
+ 17 14952
= 14956 25
= 14952 1
* 64 17
spec 13445 17 13446
* 59 17
* 69 117
= 14962 1048
refl 14961
law 14964
subst 14963 59 64 14549 14965
= 1 14962
spec 84 17 14554
subst 14967 14961 14950 14968 14965
subst 14958 14961 14959 14966 14969
subst 14958 14959 14814 14960 14970
refl 14955
law 14972
subst 14957 14950 14814 14971 14973
+ 1 14952
= 14953 14975
refl 14951
law 14977
subst 14976 1814 5 7239 14978
subst 14954 14955 14948 14974 14979
spec 12559 1369 12560
subst 14947 14951 14948 14980 14981
subst 14947 14948 14815 14949 14982
= 14450 70
refl 480
law 14985
subst 14984 479 14466 14690 14986
subst 14944 14945 14815 14983 14987
refl 481
law 14989
subst 14943 480 14815 14988 14990
subst 14908 14909 14816 14942 14991
refl 482
law 14993
subst 14907 481 14816 14992 14994
subst 14813 14817 14459 14906 14995
refl 483
law 14997
subst 14812 482 14459 14996 14998
subst 14454 14794 14731 14811 14999
subst 14454 14731 14460 14793 15000
subst 14454 14460 485 14730 15001
gen 15002
gen 15003
gen 15004
mp 489 14448 15005
intro 15006
* 9183 5
* 9805 1
s 15009
= 15008 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
= 58 272
imp 15018 89
all 15019
spec 10575 198 1903
spec 313 1 1903
mp 313 15021 15022
= 118 132
imp 15024 89
all 15025
imp 15026 89
imp 712 191
imp 10434 15028
spec 14106 17 14107
spec 15029 117 15030
+ 198 5
= 15032 17
spec 498 5 1903
+ 6 17
= 15035 1
+ 51 13
+ 173 5
= 1 15038
= 15038 1
+ 7471 5
= 15041 1
+ 51 18
= 15043 309
refl 13960
law 15045
subst 15044 8 13 12732 15046
+ 7471 1
+ 51 25
= 15048 15049
spec 14504 5 14505
spec 15050 1 15051
subst 15042 13960 15037 15047 15052
= 15038 13
= 173 1
+ 5 51
spec 11869 51 11870
= 1 7499
= 7499 1
+ 5 0
s 15060
= 7507 198
add0 5
law 15063
refl 15061
law 15065
subst 15062 15060 5 15064 15066
addS 5 0
law 15068
subst 15059 15061 6 15067 15069
refl 15056
law 15071
subst 15058 15056 6 15070 15072
subst 15055 15056 12690 15057 15073
refl 7
law 15075
subst 15054 6 12690 15074 15076
subst 15040 14502 15037 15053 15077
subst 15039 7 15037 15078 15076
+ 309 5
spec 14504 1 14505
spec 14503 5 15081
= 15035 42
= 6 1
+ 1 51
spec 15 1 1903
spec 14 51 15086
= 1 15056
= 15056 1
+ 1 0
s 15090
= 15061 198
add0 1
law 15093
refl 15091
law 15095
subst 15092 15090 1 15094 15096
addS 1 0
law 15098
subst 15089 15091 198 15097 15099
refl 15085
law 15101
subst 15088 15085 198 15100 15102
subst 15084 15085 309 15087 15103
refl 15032
law 15105
subst 15083 198 309 15104 15106
subst 15036 15080 15037 15082 15107
subst 15036 15037 7 15079 15108
subst 15036 7 17 1903 15109
mp 15033 15034 15110
intro 15111
mp 500 15031 15112
mp 15027 15113 1903
mp 11891 15023 15114
* 10725 5
s 14371
= 15116 15117
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
* 9183 1
* 9182 9182
* 9182 15126
s 15127
= 15125 15128
imp 15129 89
all 15130
= 309 9182
imp 15132 89
all 15133
imp 15134 89
spec 424 457 1903
= 309 645
imp 15137 89
all 15138
imp 15139 89
imp 322 15140
imp 12051 15141
spec 329 173 1903
spec 15142 272 15143
mp 12047 15144 12082
mp 10622 15145 1903
mp 15135 15136 15146
* 640 767
s 15148
* 15149 5
s 14356
= 15150 15151
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
* 638 17
* 638 10724
* 15159 15160
+ 15161 5
* 10725 15162
= 15163 15117
imp 15164 89
all 15165
imp 15166 89
* 376 9182
* 1833 15168
+ 15169 1
spec 15156 15170 1903
* 9183 15170
* 9805 15169
s 15173
= 15172 15174
spec 15165 15169 1903
= 15163 1
* 9183 15169
+ 15178 15125
* 10725 15161
+ 15180 15116
= 15181 1
+ 15178 15128
* 10724 10724
* 10724 15184
s 15185
+ 15180 15186
= 15187 1
* 590 15169
s 15189
+ 15178 15190
* 9743 15161
s 15192
+ 15180 15193
= 15194 1
+ 9183 590
* 15196 15169
s 15197
+ 10725 9743
* 15199 15161
s 15200
* 1 15161
s 15202
= 15201 15203
= 1 9834
= 9834 1
+ 376 173
* 15207 589
s 15208
+ 638 376
* 15210 596
s 15211
= 15212 1
+ 9182 590
s 15214
= 1 15199
+ 10725 1
+ 10724 1
s 15218
= 15217 15219
spec 11 9182 1903
spec 15220 590 15221
refl 15196
law 15223
subst 15216 15196 15215 15222 15224
= 15212 198
* 15210 1
+ 648 381
= 15227 15228
+ 640 5
* 15230 1
+ 11323 59
= 15231 15232
all 15233
spec 80 376 1903
spec 15234 173 15235
spec 15229 589 15236
refl 15209
law 15238
subst 15226 15208 15214 15237 15239
subst 15213 15215 15196 15225 15240
s 4047
= 9834 15242
+ 376 17
s 15244
= 1 15210
addS 376 17
law 15247
refl 15207
law 15249
subst 15246 15207 15245 15248 15250
= 640 198
+ 638 117
= 1 15253
refl 15244
law 15255
subst 15254 15244 132 1903 15256
refl 638
law 15258
subst 15252 132 15244 15257 15259
subst 12701 15245 15207 15251 15260
refl 9805
law 15262
subst 15243 638 15207 15261 15263
subst 15206 15209 15196 15241 15264
subst 15205 9805 15196 15265 15263
refl 15198
law 15267
subst 15204 15196 9805 15266 15268
+ 15178 15189
s 15270
+ 15180 15192
s 15272
= 15273 198
= 1 15200
* 15199 1
* 10725 1
* 9743 1
+ 15277 15278
= 15276 15279
+ 15149 5
* 15281 1
* 15149 1
+ 15283 59
= 15282 15284
all 15285
spec 80 9183 1903
spec 15286 590 15287
spec 15280 15169 15288
refl 15197
law 15290
subst 15275 15197 15270 15289 15291
refl 15271
law 15293
subst 15274 15270 15197 15292 15294
addS 15178 15189
law 15296
subst 15195 15271 15198 15295 15297
subst 15195 15198 15174 15269 15298
+ 15180 198
= 15187 15300
= 1 15192
= 15192 1
* 173 1833
* 589 15168
* 15304 15305
* 596 15160
* 1 15307
= 15308 15185
* 376 15159
= 1 15310
= 15310 1
* 173 5
* 376 15313
* 376 17
* 638 15315
= 15316 648
refl 15314
law 15318
subst 15317 15313 589 1903 15319
+ 14818 6637
+ 3711 15321
+ 5 15322
= 1 15316
= 15316 1
+ 5 3711
* 7473 15326
* 7529 13138
= 15328 1
+ 15326 15321
+ 13138 1
+ 17 14521
= 15331 15332
spec 12435 3711 12436
spec 15333 15321 15334
* 51 15326
* 117 15326
+ 15336 15337
* 51 13138
* 132 13138
+ 15339 15340
= 15341 1
+ 15326 15337
+ 13138 15340
= 15344 15331
= 15340 1
+ 6637 14818
+ 1 6621
= 14489 15348
spec 15 6637 1903
spec 15349 14818 15350
* 117 3711
+ 153 15352
* 132 3719
+ 151 15354
= 15355 1
+ 6637 15352
+ 6621 15354
= 15358 14489
= 15354 1
* 5 426
* 17 6619
= 15362 70
refl 15361
law 15364
subst 15363 426 3719 13532 15365
* 6637 17
spec 6641 17 6647
* 153 17
* 151 117
= 15370 1048
refl 15369
law 15372
subst 15371 153 6637 6653 15373
= 1 15370
spec 6659 17 6666
subst 15375 15369 15352 15376 15373
subst 15360 15369 15367 15374 15377
subst 15360 15367 15361 15368 15378
subst 15360 15361 14818 15366 15379
refl 15357
law 15381
subst 15359 15352 14818 15380 15382
+ 1 15354
= 15355 15384
refl 15353
law 15386
subst 15385 153 6637 6653 15387
subst 15356 15357 15347 15383 15388
* 132 25
+ 151 1418
= 15390 15391
* 272 8
+ 6660 1273
= 15393 15394
all 15395
spec 74 117 1903
spec 15396 5 15397
spec 15392 3711 15398
subst 15346 15353 15347 15389 15399
subst 15346 15347 15321 15351 15400
refl 15343
law 15402
subst 15345 15337 15321 15401 15403
+ 1 15340
= 15341 15405
= 15339 1
* 51 3711
+ 238 15408
+ 8196 13904
= 15410 1
+ 5 15408
+ 17 13904
= 15413 25
spec 56 3711 1903
refl 15412
law 15416
subst 15414 15408 3711 15415 15417
+ 1 13904
= 15410 15419
refl 15409
law 15421
subst 15420 238 5 13918 15422
subst 15411 15412 15326 15418 15423
spec 13925 3711 13931
subst 15407 15409 15326 15424 15425
refl 15338
law 15427
subst 15406 15336 15326 15426 15428
subst 15342 15343 15330 15404 15429
spec 14025 15326 14026
subst 15329 15338 15330 15430 15431
subst 15329 15330 15323 15335 15432
* 7473 15313
* 7529 15315
= 15435 14023
= 15315 1
* 7471 5
* 7473 17
= 15439 1
+ 238 69
+ 8196 426
= 15442 1
+ 5 69
+ 17 426
= 15445 25
refl 15444
law 15447
subst 15446 69 3711 3715 15448
= 15442 14843
refl 15441
law 15451
subst 15450 238 5 13918 15452
subst 15443 15444 15326 15449 15453
= 14005 14008
spec 12694 17 12695
spec 15455 5 15456
subst 15440 15441 15326 15454 15457
= 15315 1369
refl 15313
law 15460
subst 15459 173 7471 7519 15461
subst 15437 15438 15326 15458 15462
refl 15434
law 15464
subst 15436 15313 15326 15463 15465
* 1 15315
= 15316 15467
subst 15468 376 7473 13506 15319
subst 15325 15434 15327 15466 15469
subst 15325 15327 15323 15433 15470
subst 15324 15314 15323 15471 15319
+ 5 6637
* 7471 15473
+ 17 6621
* 7473 15475
= 15476 1
+ 3711 14818
+ 15473 15478
+ 3719 14916
+ 15475 15480
= 15481 1
+ 6637 15478
+ 5 15483
+ 6621 15480
+ 17 15485
= 15486 25
= 15485 1
+ 3711 15347
+ 6621 14916
+ 3719 15490
= 15491 14521
refl 15489
law 15493
subst 15492 15347 15321 15351 15494
+ 6621 14521
+ 3719 14489
= 15496 15497
+ 874 8
+ 874 1
+ 5 15500
= 15499 15501
all 15502
spec 34 6637 1903
spec 15503 3711 15504
spec 15498 14818 15505
subst 15488 15489 15322 15495 15506
refl 15484
law 15508
subst 15487 15483 15322 15507 15509
+ 15475 1
+ 17 14489
= 15511 15512
spec 12435 6637 12436
spec 15513 15478 15514
subst 15482 15484 15323 15510 15515
* 51 15473
* 17 15473
+ 15517 15518
* 51 15475
* 117 15475
+ 15520 15521
= 15522 1
+ 15473 15518
+ 15475 15521
= 15525 15511
= 15521 1
+ 69 14952
* 117 6621
+ 426 15529
= 15530 1
+ 3711 14952
+ 3719 15529
= 15533 14521
= 15529 1
* 3711 117
spec 14588 117 14589
* 426 132
= 15538 3045
refl 14962
law 15540
subst 15539 69 3711 3715 15541
= 1 15538
spec 14860 117 14861
subst 15543 14962 14952 15544 15541
subst 15535 14962 15536 15542 15545
subst 15535 15536 14818 15537 15546
refl 15532
law 15548
subst 15534 14952 14818 15547 15549
+ 1 15529
= 15530 15551
refl 15528
law 15553
subst 15552 69 3711 3715 15554
subst 15531 15532 15478 15550 15555
* 117 25
+ 426 331
= 15557 15558
spec 13345 5 13346
spec 15559 6637 15560
subst 15527 15528 15478 15556 15561
refl 15524
law 15563
subst 15526 15518 15478 15562 15564
+ 1 15521
= 15522 15566
= 15520 1
+ 238 14623
* 51 6621
+ 8196 15570
= 15571 1
+ 5 14623
+ 17 15570
= 15574 25
spec 56 6637 1903
refl 15573
law 15577
subst 15575 14623 6637 15576 15578
+ 1 15570
= 15571 15580
refl 15569
law 15582
subst 15581 238 5 13918 15583
subst 15572 15573 15473 15579 15584
spec 13925 6637 13931
subst 15568 15569 15473 15585 15586
refl 15519
law 15588
subst 15567 15517 15473 15587 15589
subst 15523 15524 15479 15565 15590
spec 15455 15473 15456
subst 15477 15519 15479 15591 15592
subst 15477 15479 15323 15516 15593
* 7471 1833
* 7473 15159
= 15596 14005
= 15159 1
* 7473 5
* 7529 17
= 15600 1
+ 238 153
+ 8196 151
= 15603 1
+ 5 153
+ 17 151
= 15606 25
refl 15605
law 15608
subst 15607 153 6637 6653 15609
+ 1 151
= 15603 15611
refl 15602
law 15613
subst 15612 238 5 13918 15614
subst 15604 15605 15473 15610 15615
spec 14025 5 14026
subst 15601 15602 15473 15616 15617
= 15159 1369
refl 1833
law 15620
subst 15619 376 7473 13506 15621
subst 15598 15599 15473 15618 15622
refl 15595
law 15624
subst 15597 1833 15473 15623 15625
* 1 15159
= 15310 15627
refl 15304
law 15629
subst 15628 173 7471 7519 15630
subst 15312 15595 15474 15626 15631
subst 15312 15474 15323 15594 15632
subst 15312 15323 15314 15472 15633
subst 15312 15314 9182 15320 15634
subst 15311 15304 9182 15635 15630
* 10724 1
= 15637 15185
= 1 15307
= 15307 1
* 589 376
* 15641 9182
* 596 638
* 15643 10724
* 1 10724
= 15644 15645
= 2127 4047
spec 66 589 1903
spec 15647 376 15648
refl 15642
law 15650
subst 15646 15641 9182 15649 15651
= 1 15644
* 15643 1
* 596 648
= 15654 15655
* 767 5
* 15657 1
* 767 59
= 15658 15659
all 15660
spec 86 589 1903
spec 15661 376 15662
spec 15656 9182 15663
subst 15653 15642 15305 15664 15651
subst 15640 15642 15126 15652 15665
refl 15305
law 15667
subst 15639 15305 15126 15666 15668
refl 15127
law 15670
subst 15638 15126 15305 15669 15671
subst 15309 9182 15304 15636 15672
* 15159 1
* 9743 15674
* 15310 2127
= 15675 15676
* 9789 59
* 645 2220
= 15678 15679
all 15680
* 8110 59
* 1021 70
= 15682 15683
all 15684
all 15685
spec 432 173 1903
spec 15686 589 15687
spec 15681 1833 15688
spec 15677 15168 15689
subst 15303 15306 15127 15673 15690
refl 15189
law 15692
subst 15302 15189 15127 15691 15693
refl 15183
law 15695
subst 15301 15127 15189 15694 15696
subst 15188 15191 15174 15299 15697
+ 15180 1
= 15181 15699
refl 15179
law 15701
subst 15700 15125 15128 1903 15702
subst 15182 15183 15174 15698 15703
+ 15161 1
* 10725 15705
+ 15180 15277
= 15706 15707
* 15149 8
+ 15150 15283
= 15709 15710
all 15711
spec 74 9183 1903
spec 15712 15169 15713
spec 15708 1 15714
subst 15177 15179 15174 15704 15715
mp 15175 15176 15716
intro 15717
mp 15167 15171 15718
intro 15719
mp 15158 1903 15720
intro 15721
gen 15722
mp 15131 15147 15723
intro 15724
dne 15725
mp 15124 1903 15726
intro 15727
gen 15728
mp 15020 15115 15729
intro 15730
dne 15731
mp 15017 1903 15732
intro 15733
gen 15734
mp 455 1903 15735
intro 15736
dne 15737
intro 15738
intro 15739
intro 15740
intro 15741
gen 15742
gen 15743
gen 15744
gen 15745
mp 478 15007 15746
intro 15747
* 6619 69
= 15749 1
* 117 83
* 117 69
* 132 15752
= 15753 1
* 117 13444
* 151 153
= 1 15756
spec 6659 70 6666
refl 428
law 15759
subst 15757 428 15755 15758 15760
= 15753 1418
= 15752 1
* 17 153
= 1 15764
= 15764 1
= 15764 70
refl 13444
law 15768
subst 15767 70 1369 14574 15769
subst 15766 14950 14814 14971 15770
subst 15765 13444 14814 15771 15769
* 17 64
= 15352 1
* 1 69
= 15361 59
refl 15775
law 15777
subst 15776 69 3711 3715 15778
* 1369 5
spec 14568 5 14569
* 70 5
= 15369 1369
refl 15782
law 15784
subst 15783 70 1369 14574 15785
= 1 15369
spec 6644 5 14579
subst 15787 15782 15773 15788 15785
subst 15774 15782 15780 15786 15789
subst 15774 15780 15775 15781 15790
subst 15774 15775 14814 15779 15791
= 15752 331
refl 83
law 15794
subst 15793 59 64 14549 15795
subst 15763 15773 14814 15792 15796
subst 15763 14814 13444 15772 15797
refl 15751
law 15799
subst 15762 83 13444 15798 15800
subst 15754 15755 428 15761 15801
spec 13840 59 13841
subst 15750 15751 428 15802 15803
gen 15804
gen 15805
gen 15806
gen 15807
mp 433 15748 15808
intro 15809
spec 415 1 1903
mp 322 15811 1903
* 173 1
* 17 14455
s 15814
= 15813 15815
imp 15816 89
all 15817
imp 15818 89
s 59
* 6 15820
= 15821 419
spec 15817 15820 1903
s 64
* 198 15824
* 1 1
* 1 15826
s 15827
= 15825 15828
subst 1612 5 198 1903 1996
* 6 5
s 15831
* 9423 15832
= 15833 1
+ 15826 15827
+ 15826 15835
+ 15826 15836
+ 1 15837
+ 1 15838
+ 1 15839
+ 51 15840
+ 51 15841
* 198 198
* 198 15843
s 15844
* 6 6
* 6 15846
s 15847
= 1 15848
= 15848 1
+ 15841 51
+ 417 418
+ 417 15852
+ 417 15853
+ 5 15854
+ 5 15855
+ 5 15856
+ 51 15857
+ 15858 51
= 15859 1
+ 15840 51
+ 51 15861
+ 15857 51
+ 51 15863
= 15864 309
= 15863 1
+ 51 15839
+ 1 15867
spec 13961 15839 13963
+ 15839 51
+ 1 15870
+ 15856 51
+ 5 15872
= 15873 8
= 15872 1
+ 51 15838
+ 1 15876
spec 13961 15838 13963
+ 15838 51
+ 1 15879
+ 15855 51
+ 5 15881
= 15882 8
= 15881 1
+ 51 15837
+ 1 15885
spec 13961 15837 13963
+ 15837 51
+ 1 15888
+ 15854 51
+ 5 15890
= 15891 8
= 15890 1
+ 51 15836
+ 15826 15894
+ 417 309
+ 417 1
+ 51 15897
= 15896 15898
+ 14455 8
+ 14455 1
+ 5 15901
= 15900 15902
all 15903
spec 34 15826 1903
spec 15904 51 15905
spec 15899 15836 15906
+ 15836 51
+ 15826 15908
+ 15853 51
+ 417 15910
= 15911 15897
= 15910 1
+ 51 15835
+ 15826 15914
spec 15899 15835 15906
+ 15835 51
+ 15826 15917
+ 15852 51
+ 417 15919
= 15920 15897
= 15919 1
+ 51 15827
+ 15826 15923
spec 15899 15827 15906
+ 15827 51
+ 15826 15926
+ 418 51
+ 417 15928
= 15929 15897
+ 418 1
+ 1 418
= 15931 15932
spec 15 15827 1903
spec 15933 51 15934
refl 15927
law 15936
subst 15930 15926 15923 15935 15937
+ 15852 1
+ 417 15931
= 15939 15940
+ 14455 5
+ 15942 1
= 15943 15900
all 15944
spec 23 15826 1903
spec 15945 15827 15946
spec 15941 51 15947
subst 15922 15927 15924 15938 15948
subst 15922 15924 15914 15925 15949
refl 15918
law 15951
subst 15921 15917 15914 15950 15952
+ 15853 1
+ 417 15939
= 15954 15955
spec 15945 15835 15946
spec 15956 51 15957
subst 15913 15918 15915 15953 15958
subst 15913 15915 15894 15916 15959
refl 15909
law 15961
subst 15912 15908 15894 15960 15962
+ 15854 1
+ 417 15954
= 15964 15965
spec 15945 15836 15946
spec 15966 51 15967
subst 15893 15909 15895 15963 15968
subst 15893 15895 15885 15907 15969
refl 15889
law 15971
subst 15892 15888 15885 15970 15972
+ 15855 1
+ 5 15964
= 15974 15975
spec 22 15837 12477
spec 15976 51 15977
subst 15884 15889 15886 15973 15978
subst 15884 15886 15876 15887 15979
refl 15880
law 15981
subst 15883 15879 15876 15980 15982
+ 15856 1
+ 5 15974
= 15984 15985
spec 22 15838 12477
spec 15986 51 15987
subst 15875 15880 15877 15983 15988
subst 15875 15877 15867 15878 15989
refl 15871
law 15991
subst 15874 15870 15867 15990 15992
+ 15857 1
+ 5 15984
= 15994 15995
spec 22 15839 12477
spec 15996 51 15997
subst 15866 15871 15868 15993 15998
subst 15866 15868 15841 15869 15999
refl 15862
law 16001
subst 15865 15861 15841 16000 16002
+ 15858 1
+ 51 15994
= 16004 16005
spec 14504 15840 14505
spec 16006 51 16007
subst 15860 15862 15842 16003 16008
s 15841
= 1 15859
+ 15841 0
s 16012
+ 15858 0
s 16014
= 16015 198
add0 15841
law 16017
refl 16013
law 16019
subst 16016 16012 15841 16018 16020
addS 15841 0
law 16022
subst 15860 16013 16010 16021 16023
refl 15851
law 16025
subst 16011 15851 16010 16024 16026
= 15848 198
= 15847 1
+ 1 15826
+ 1 16030
+ 51 16031
* 309 16032
+ 5 417
+ 5 16034
+ 51 16035
* 12690 16036
= 16037 1
+ 1 15836
+ 16032 16039
+ 5 15853
+ 16036 16041
= 16042 1
+ 16031 16039
+ 51 16044
+ 16035 16041
+ 51 16046
= 16047 309
= 16046 1
+ 16030 16039
+ 1 16050
+ 16034 16041
+ 5 16052
= 16053 8
= 16052 1
+ 15826 16039
+ 1 16056
+ 417 16041
+ 5 16058
= 16059 8
+ 417 8
+ 5 15897
= 16061 16062
spec 15904 1 15905
spec 16063 15836 16064
refl 16057
law 16066
subst 16060 16056 15838 16065 16067
+ 16034 1
= 16069 16062
spec 22 15826 12477
spec 16070 16039 16071
subst 16055 16057 15839 16068 16072
refl 16051
law 16074
subst 16054 16050 15839 16073 16075
+ 16035 1
+ 5 16069
= 16077 16078
spec 22 16030 12477
spec 16079 16039 16080
subst 16049 16051 15840 16076 16081
refl 16045
law 16083
subst 16048 16044 15840 16082 16084
+ 16036 1
+ 51 16077
= 16086 16087
spec 14504 16031 14505
spec 16088 16039 16089
subst 16043 16045 15841 16085 16090
* 51 16032
* 1 16032
+ 16092 16093
* 51 16036
* 5 16036
+ 16095 16096
= 16097 1
+ 16032 16093
+ 16036 16096
= 16100 16086
= 16096 1
* 1 16031
+ 52 16103
* 5 16035
+ 1814 16105
= 16106 1
+ 1 16103
+ 5 16105
= 16109 8
= 16105 1
* 1 16030
+ 15826 16112
* 5 16034
+ 417 16114
= 16115 15897
* 5 8
+ 417 59
= 16117 16118
spec 73 1 12580
spec 16119 15826 16120
refl 16113
law 16122
subst 16116 16112 15835 16121 16123
spec 16119 16030 16120
subst 16111 16113 15836 16124 16125
refl 16108
law 16127
subst 16110 16103 15836 16126 16128
+ 1 16105
= 16106 16130
refl 16104
law 16132
subst 16131 52 1 4737 16133
subst 16107 16108 16039 16129 16134
spec 12594 16031 12595
subst 16102 16104 16039 16135 16136
refl 16099
law 16138
subst 16101 16093 16039 16137 16139
+ 1 16096
= 16097 16141
= 16095 1
* 51 16031
+ 2698 16144
* 51 16035
+ 2698 16146
= 16147 1
+ 51 16144
+ 51 16146
= 16150 309
= 16146 1
* 51 16030
+ 55 16153
* 51 16034
+ 238 16155
= 16156 1
+ 1 16153
+ 5 16155
= 16159 8
= 16155 1
* 51 15826
+ 55 16162
* 51 417
+ 238 16164
= 16165 1
+ 1 16162
+ 5 16164
= 16168 8
spec 56 15826 1903
refl 16167
law 16171
subst 16169 16162 15826 16170 16172
+ 1 16164
= 16165 16174
refl 16163
law 16176
subst 16175 55 1 2949 16177
subst 16166 16167 16030 16173 16178
spec 13929 1 13930
spec 13928 15826 16180
subst 16161 16163 16030 16179 16181
refl 16158
law 16183
subst 16160 16153 16030 16182 16184
+ 1 16155
= 16156 16186
refl 16154
law 16188
subst 16187 55 1 2949 16189
subst 16157 16158 16031 16185 16190
spec 13928 16030 16180
subst 16152 16154 16031 16191 16192
refl 16149
law 16194
subst 16151 16144 16031 16193 16195
+ 1 16146
= 16147 16197
refl 16145
law 16199
subst 16198 2698 51 2699 16200
subst 16148 16149 16032 16196 16201
spec 14641 16031 14642
subst 16143 16145 16032 16202 16203
refl 16094
law 16205
subst 16142 16092 16032 16204 16206
subst 16098 16099 16040 16140 16207
spec 12694 1 12695
spec 12693 16032 16209
subst 16038 16094 16040 16208 16210
subst 16038 16040 15841 16091 16211
* 309 15843
* 12690 15846
= 16214 12691
= 15846 1
* 309 309
* 12690 12690
= 16218 1
+ 309 16030
spec 14503 16030 15081
* 1 309
+ 14639 16222
* 51 12690
* 5 12690
+ 16224 16225
= 16226 1
+ 309 16222
+ 12690 16225
= 16229 14502
= 16225 1
+ 52 15826
+ 1814 417
+ 1 417
= 16233 16234
refl 16232
law 16236
subst 16235 52 1 4737 16237
spec 12594 1 12595
subst 16231 16232 16030 16238 16239
refl 16228
law 16241
subst 16230 16222 16030 16240 16242
+ 1 16225
= 16226 16244
= 16224 1
+ 2698 238
= 16247 1
+ 51 55
+ 51 238
= 16250 309
refl 16249
law 16252
subst 16251 55 1 2949 16253
+ 1 238
= 16247 16255
refl 14640
law 16257
subst 16256 2698 51 2699 16258
subst 16248 16249 309 16254 16259
spec 14641 1 14642
subst 16246 14640 309 16260 16261
refl 16223
law 16263
subst 16245 14639 309 16262 16264
subst 16227 16228 16220 16243 16265
spec 12693 309 16209
subst 16219 16223 16220 16266 16267
subst 16219 16220 16032 16221 16268
* 309 198
* 12690 6
= 16271 12691
refl 16270
law 16273
subst 16272 198 309 15104 16274
* 1 6
= 15846 16276
refl 15843
law 16278
subst 16277 198 309 15104 16279
subst 16216 16270 16217 16275 16280
subst 16216 16217 16032 16269 16281
refl 16213
law 16283
subst 16215 15843 16032 16282 16284
* 1 15846
= 15847 16286
refl 15844
law 16288
subst 16287 198 309 15104 16289
subst 16029 16213 16033 16285 16290
subst 16029 16033 15841 16212 16291
refl 15845
law 16293
subst 16028 15844 15841 16292 16294
subst 15850 16010 15851 16027 16295
subst 15850 15851 15842 16009 16296
subst 15849 15845 15842 16297 16294
+ 51 309
+ 51 16030
* 16299 16300
+ 51 12690
+ 51 16034
* 16302 16303
= 16304 1
+ 1 16039
+ 51 16306
+ 16300 16307
+ 5 16041
+ 51 16309
+ 16303 16310
= 16311 1
+ 16030 16307
+ 51 16313
+ 16034 16310
+ 51 16315
= 16316 309
= 16315 1
+ 15826 16307
+ 1 16319
+ 417 16310
+ 5 16321
= 16322 8
= 16321 1
+ 15826 16306
+ 51 16325
+ 417 16309
+ 51 16327
= 16328 309
= 16327 1
spec 16063 16039 16064
subst 16330 16057 15839 16068 16331
refl 16326
law 16333
subst 16329 16325 15839 16332 16334
spec 15899 16306 15906
subst 16324 16326 15867 16335 16336
refl 16320
law 16338
subst 16323 16319 15867 16337 16339
spec 16070 16307 16071
subst 16318 16320 15868 16340 16341
subst 16318 15868 15841 15869 16342
refl 16314
law 16344
subst 16317 16313 15841 16343 16345
+ 16303 1
+ 51 16069
= 16347 16348
spec 14504 16030 14505
spec 16349 16307 16350
subst 16312 16314 15842 16346 16351
* 51 16300
* 309 16300
+ 16353 16354
* 51 16303
* 12690 16303
+ 16356 16357
= 16358 1
+ 16300 16354
+ 16303 16357
= 16361 16347
= 16357 1
+ 1 15835
+ 16300 16364
+ 5 15852
+ 16303 16366
= 16367 1
+ 16030 16364
+ 51 16369
+ 16034 16366
+ 51 16371
= 16372 309
= 16371 1
+ 15826 16364
+ 1 16375
+ 417 16366
+ 5 16377
= 16378 8
spec 16063 15835 16064
refl 16376
law 16381
subst 16379 16375 16039 16380 16382
spec 16070 16364 16071
subst 16374 16376 16306 16383 16384
refl 16370
law 16386
subst 16373 16369 16306 16385 16387
spec 16349 16364 16350
subst 16368 16370 16307 16388 16389
* 1 16300
+ 16353 16391
* 5 16303
+ 16356 16393
= 16394 1
+ 16300 16391
+ 16303 16393
= 16397 16347
= 16393 1
+ 52 16112
+ 1814 16114
= 16401 1
+ 1 16112
+ 5 16114
= 16404 8
refl 16403
law 16406
subst 16405 16112 15835 16121 16407
+ 1 16114
= 16401 16409
refl 16400
law 16411
subst 16410 52 1 4737 16412
subst 16402 16403 16364 16408 16413
spec 12594 16030 12595
subst 16399 16400 16364 16414 16415
refl 16396
law 16417
subst 16398 16391 16364 16416 16418
+ 1 16393
= 16394 16420
= 16356 1
+ 2698 16153
+ 2698 16155
= 16424 1
+ 51 16153
+ 51 16155
= 16427 309
refl 16426
law 16429
subst 16428 16153 16030 16182 16430
= 16424 16186
refl 16423
law 16433
subst 16432 2698 51 2699 16434
subst 16425 16426 16300 16431 16435
spec 14641 16030 14642
subst 16422 16423 16300 16436 16437
refl 16392
law 16439
subst 16421 16353 16300 16438 16440
subst 16395 16396 16365 16419 16441
spec 12693 16300 16209
subst 16363 16392 16365 16442 16443
subst 16363 16365 16307 16390 16444
refl 16360
law 16446
subst 16362 16354 16307 16445 16447
+ 1 16357
= 16358 16449
refl 16355
law 16451
subst 16450 16353 16300 16438 16452
subst 16359 16360 16308 16448 16453
* 16302 1
+ 55 12691
= 16455 16456
spec 12694 309 12695
spec 16457 16300 16458
subst 16305 16355 16308 16454 16459
subst 16305 16308 15842 16352 16460
* 198 1
s 16462
* 16299 16463
* 16302 15832
= 16465 16455
= 15832 1
+ 16030 51
+ 16034 51
= 16469 1
+ 51 15826
+ 1 16471
spec 13961 15826 13963
+ 15826 51
+ 1 16474
+ 417 51
+ 5 16476
= 16477 8
= 15897 16234
spec 15 15826 1903
spec 16479 51 16480
refl 16475
law 16482
subst 16478 16474 16471 16481 16483
spec 16070 51 16071
subst 16470 16475 16472 16484 16485
subst 16470 16472 16300 16473 16486
s 16030
= 1 16469
+ 16030 0
s 16490
+ 16034 0
s 16492
= 16493 198
add0 16030
law 16495
refl 16491
law 16497
subst 16494 16490 16030 16496 16498
addS 16030 0
law 16500
subst 16470 16491 16488 16499 16501
refl 16468
law 16503
subst 16489 16468 16488 16502 16504
= 15832 198
= 15831 1
* 309 1
* 12690 5
= 16509 1
+ 55 15826
+ 238 417
= 16512 16234
refl 16511
law 16514
subst 16513 55 1 2949 16515
spec 12693 1 16209
subst 16510 16511 16030 16516 16517
= 15831 64
refl 16462
law 16520
subst 16519 198 309 15104 16521
subst 16507 16508 16030 16518 16522
refl 16463
law 16524
subst 16506 16462 16030 16523 16525
subst 16467 16488 16468 16505 16526
subst 16467 16468 16300 16487 16527
refl 16464
law 16529
subst 16466 16463 16300 16528 16530
* 1 15832
= 15833 16532
s 198
= 9423 1
+ 309 51
+ 12690 51
= 16537 1
+ 51 15085
+ 51 15056
= 16540 309
refl 16539
law 16542
subst 16541 15085 309 15087 16543
spec 14503 51 15081
subst 16538 16539 16299 16544 16545
s 309
= 1 16537
+ 309 0
s 16549
+ 12690 0
s 16551
= 16552 198
add0 309
law 16554
refl 16550
law 16556
subst 16553 16549 309 16555 16557
addS 309 0
law 16559
subst 16538 16550 16547 16558 16560
refl 16536
law 16562
subst 16548 16536 16547 16561 16563
= 9423 198
refl 16534
law 16566
subst 16565 198 309 15104 16567
subst 16535 16547 16536 16564 16568
subst 16535 16536 16299 16546 16569
* 16534 16463
refl 16571
law 16572
subst 16533 16534 16299 16570 16573
subst 15834 16464 16301 16531 16574
subst 15834 16301 15842 16461 16575
subst 15834 15842 15845 16298 16576
subst 15829 198 5 15830 16577
mp 15822 15823 16578
intro 16579
mp 15819 1903 16580
intro 16581
gen 16582
mp 201 15812 16583
intro 16584
dne 16585
intro 16586
gen 16587
mp 425 15810 16588
intro 16589
mp 322 3445 1903
mp 1970 16591 3684
intro 16592
mp 197 3444 16593
intro 16594
gen 16595
mp 416 16590 16596
intro 16597
imp 403 89
all 16599
= 11118 17
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 693 16605
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
* 198 5
spec 393 16611 1903
spec 16610 17 16612
imp 701 89
all 16614
imp 16615 89
spec 16614 1 1903
imp 11125 701
* 458 1
+ 16619 5
= 16620 589
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 8907 16625
imp 16626 89
imp 16627 8916
all 16628
= 396 596
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 262 16634
imp 16635 89
= 596 264
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 262 16641
imp 16642 89
imp 16636 16643
all 16644
all 16645
spec 407 117 1903
spec 16646 17 16647
spec 16629 5 16648
spec 16618 1 16649
mp 403 16650 1903
mp 271 16617 16651
intro 16652
mp 16616 1903 16653
intro 16654
gen 16655
mp 16600 16613 16656
intro 16657
dne 16658
gen 16659
gen 16660
gen 16661
mp 414 16598 16662
intro 16663
mp 402 1903 11264
intro 16665
dne 16666
mp 262 1903 16667
mp 400 1903 1903
intro 16669
intro 16670
mp 402 1903 16671
intro 16672
dne 16673
spec 541 1 1903
= 1 11277
subst 16676 396 132 1903 11285
subst 6016 396 264 11286 16677
mp 265 16675 16678
intro 16679
mp 543 1903 16680
intro 16681
gen 16682
mp 399 16674 16683
intro 16684
dne 16685
mp 268 16668 16686
intro 16687
intro 16688
gen 16689
gen 16690
gen 16691
gen 16692
mp 408 16664 16693
intro 16694
= 382 173
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 380 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 392 16705
all 16706
= 7 173
imp 16708 89
all 16709
imp 16710 89
+ 15813 5
= 16712 0
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 16711 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
ind 392
+ 58 0
= 16724 0
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 313 16729
imp 16730 89
spec 16720 0 1903
mp 313 1903 15022
* 198 0
+ 16734 0
= 16735 0
spec 16726 0 1903
* 6 0
+ 16738 0
= 16739 1
mul0 198
law 16741
add0 16734
law 16743
subst 16740 16734 0 16742 16744
mp 16736 16737 16745
intro 16746
mp 16728 16733 16747
intro 16748
mp 16731 16732 16749
intro 16750
mp 16722 16723 16751
+ 648 5
= 16753 376
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 14128 16758
imp 16759 89
imp 16760 89
all 16761
imp 16762 89
mp 386 1903 1903
intro 16764
intro 16765
mp 388 1903 16766
intro 16767
dne 16768
+ 11323 5
= 16770 638
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 14215 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
= 6 376
imp 16781 89
= 9121 638
imp 16783 89
all 16784
imp 16785 89
+ 648 173
= 16787 376
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16786 16792
imp 16793 89
spec 16778 6 1903
imp 15055 89
= 9126 5
imp 16797 89
all 16798
imp 16799 89
imp 16796 16800
imp 8306 16801
spec 215 6 1903
spec 16802 376 16803
mp 10455 16804 1903
mp 16782 16805 1903
mp 16786 1903 16806
+ 381 6
= 16808 173
spec 16789 1 1903
+ 645 173
= 16811 1
s 382
s 11307
= 16814 198
refl 16813
law 16816
subst 16815 382 17 1903 16817
addS 381 5
law 16819
subst 16812 16813 173 16818 16820
mp 16809 16810 16821
intro 16822
mp 16791 16807 16823
intro 16824
mp 16794 16795 16825
intro 16826
mp 16780 1903 16827
intro 16828
+ 648 0
= 16830 376
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 12051 16835
imp 16836 89
spec 16778 0 1903
spec 313 117 1903
mp 12051 1903 16839
* 376 198
+ 16841 0
= 16842 173
spec 16832 198 1903
+ 11746 0
= 16845 1
+ 381 376
= 11587 1
+ 64 1
+ 64 173
= 16849 16850
= 1 638
= 1 173
refl 6
law 16854
subst 16853 6 376 1903 16855
refl 376
law 16857
subst 16852 376 6 16856 16858
+ 58 6
refl 16860
law 16861
subst 16851 6 376 16859 16862
subst 16848 16808 173 16821 16863
mulS 376 1
law 16865
add0 16841
law 16867
subst 16846 16841 16847 16866 16868
subst 16846 16847 173 16864 16869
mp 16843 16844 16870
intro 16871
mp 16834 16840 16872
intro 16873
mp 16837 16838 16874
intro 16875
mp 16780 1903 16876
intro 16877
mp 16782 16829 16878
intro 16879
dne 16880
mp 16780 1903 16881
intro 16882
gen 16883
mp 385 16769 16884
intro 16885
dne 16886
intro 16887
mp 388 1903 11477
intro 16889
dne 16890
mp 380 16888 16891
mp 16763 1903 16892
intro 16893
gen 16894
mp 391 1903 16895
intro 16896
dne 16897
intro 16898
gen 16899
mp 16707 16752 16900
gen 16901
mp 394 16695 16902
intro 16903
= 8 376
imp 16905 89
all 16906
imp 16907 89
imp 16908 361
imp 322 16909
all 16910
imp 16911 365
imp 16912 89
imp 16913 89
imp 322 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 373 16919
all 16920
imp 221 89
all 16922
imp 16923 89
imp 16924 361
imp 322 16925
all 16926
imp 16927 205
imp 16928 89
imp 16929 89
imp 322 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
ind 373
= 59 173
imp 16937 89
all 16938
imp 16939 89
imp 16924 16940
imp 322 16941
all 16942
imp 107 89
imp 16943 16944
imp 16945 89
imp 16946 89
imp 313 16947
imp 16948 89
spec 16933 198 1903
= 309 0
imp 16951 89
all 16952
imp 16953 89
spec 186 0 1903
spec 1987 1 1988
spec 1986 0 16956
mp 322 16957 1903
mp 16924 16958 1903
mp 16954 16955 16959
intro 16960
dne 16961
intro 16962
intro 16963
gen 16964
mp 16943 1903 16965
mp 107 16966 11100
intro 16967
mp 16946 16733 16968
intro 16969
mp 16949 16950 16970
intro 16971
mp 16935 16936 16972
= 8 638
imp 16974 89
all 16975
imp 16976 89
imp 16977 361
imp 322 16978
all 16979
imp 712 89
imp 16980 16981
imp 16982 89
imp 16983 89
imp 322 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
* 5 173
= 309 16990
imp 16991 89
all 16992
imp 16993 89
* 17 376
= 59 16995
imp 16996 89
all 16997
imp 16998 89
imp 16908 16999
imp 322 17000
all 17001
= 118 16990
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17002 17007
imp 17008 89
imp 17009 89
imp 16994 17010
imp 17011 89
spec 16987 16276 1903
= 309 173
imp 17014 89
all 17015
imp 17016 89
spec 328 6 5039
mp 322 17018 1903
spec 313 5 1903
mp 17017 17019 17020
mp 16994 1903 17021
imp 16853 89
= 70 117
imp 17024 89
all 17025
imp 17026 89
= 70 153
imp 17028 89
all 17029
imp 17030 89
imp 17027 17031
spec 342 1 1903
spec 341 5 17033
spec 17032 173 17034
imp 441 493
imp 322 17036
spec 17037 1 1903
mp 322 17038 1903
spec 344 17 14337
spec 214 173 11843
mp 16908 17041 1903
mp 17023 17042 1903
mp 380 17040 17043
mp 357 17039 17044
mp 361 17035 17045
mp 16999 1903 17046
intro 17047
= 64 16990
spec 16997 5 1903
= 1369 16995
subst 1763 1 173 1903 3683
* 1 376
= 381 17053
spec 66 173 1903
spec 17054 5 17055
subst 17051 173 1 17052 17056
mp 17049 17050 17057
intro 17058
mp 16999 1903 17059
intro 17060
mp 17023 17048 17061
intro 17062
dne 17063
intro 17064
intro 17065
gen 17066
mp 17002 1903 17067
= 8 16990
imp 17069 89
all 17070
imp 17071 89
spec 4877 1 4878
spec 11998 16276 17073
mp 126 17074 1903
spec 352 1 1903
spec 351 6 17076
mp 17017 17077 17020
mp 17072 17075 17078
mp 17006 17068 17079
intro 17080
mp 17009 17022 17081
intro 17082
mp 17012 17013 17083
intro 17084
intro 17085
mp 126 1903 1903
intro 17087
intro 17088
mp 366 1903 17089
intro 17090
dne 17091
mp 126 17086 17092
intro 17093
mp 364 1903 1903
intro 17095
intro 17096
mp 366 1903 17097
intro 17098
dne 17099
mp 364 17094 17100
intro 17101
mp 367 1903 1903
intro 17103
intro 17104
mp 369 1903 17105
intro 17106
dne 17107
mp 367 17102 17108
intro 17109
mp 369 1903 10412
intro 17111
dne 17112
mp 322 17110 17113
intro 17114
mp 370 17115 1903
mp 16989 1903 17116
intro 17117
gen 17118
mp 372 1903 17119
intro 17120
dne 17121
intro 17122
gen 17123
mp 16921 16973 17124
gen 17125
mp 375 16904 17126
intro 17127
+ 12530 1
= 17129 69
imp 17130 89
all 17131
imp 17132 89
= 25 12530
imp 17134 89
all 17135
imp 17136 89
= 118 2714
imp 17138 89
all 17139
imp 17140 89
+ 2714 1
= 17142 5
imp 17143 89
all 17144
imp 17145 89
imp 17146 126
imp 17141 17147
spec 11999 1814 12000
spec 17148 59 17149
= 5 1814
spec 11850 1814 11851
= 1 12530
refl 1814
law 17154
subst 17153 1814 5 7239 17155
mp 17151 17152 17156
mp 17137 17150 17157
= 17142 153
imp 17159 89
all 17160
imp 17161 89
imp 322 17162
imp 14150 17163
= 152 4881
imp 17165 89
all 17166
imp 17167 89
imp 113 17168
imp 12043 17169
all 17170
+ 3705 1
= 17172 153
imp 17173 89
all 17174
imp 17175 89
imp 113 17176
imp 5162 17177
all 17178
all 17179
spec 162 5 1903
spec 17180 5 17181
spec 17171 51 17182
spec 17164 1 17183
mp 10447 17184 10449
mp 322 17185 1903
mp 17133 17158 17186
intro 17187
gen 17188
gen 17189
mp 353 17128 17190
intro 17191
+ 7499 1
= 17193 15056
imp 17194 89
all 17195
imp 17196 89
= 7554 18
imp 17198 89
all 17199
imp 17200 89
imp 17201 1319
all 17202
spec 171 5 1903
spec 17203 1 17204
spec 169 51 17205
= 174 15056
imp 17207 89
all 17208
imp 17209 89
= 17193 173
imp 17211 89
all 17212
imp 17213 89
+ 7504 1
= 17215 376
imp 17216 89
all 17217
imp 17218 89
= 17215 5
imp 17220 89
all 17221
imp 17222 89
imp 8306 17223
imp 17219 17224
+ 7541 1
= 17226 17
imp 17227 89
all 17228
imp 17229 89
= 17226 5
imp 17231 89
all 17232
imp 17233 89
imp 113 17234
imp 17230 17235
all 17236
spec 130 15056 1903
spec 17237 6 17238
spec 17225 15085 17239
= 15056 6
imp 15059 17223
spec 115 15056 1903
spec 17242 6 17243
subst 16853 6 12690 15074 16855
subst 15059 12690 6 17245 15057
mp 17241 17244 17246
mp 17214 17240 17247
= 7 15056
imp 17249 89
all 17250
imp 17251 89
= 742 173
imp 17253 89
all 17254
imp 17255 89
imp 191 8306
imp 17256 17257
spec 8319 198 8320
spec 17258 15085 17259
mp 178 17260 1903
= 198 15085
imp 15084 191
spec 115 198 1903
spec 17263 15085 17264
subst 15088 15085 309 15087 15102
subst 15084 309 15085 17266 15104
mp 17262 17265 17267
mp 17252 17261 17268
mp 17210 17248 17269
mp 17197 17206 17270
intro 17271
gen 17272
gen 17273
mp 346 17192 17274
intro 17275
= 1418 426
imp 17277 89
all 17278
imp 17279 89
* 117 64
= 17281 69
spec 17278 64 1903
* 132 3711
= 17284 1
* 331 5
* 4881 17
= 17287 1369
refl 17286
law 17289
subst 17288 331 17 1903 17290
= 1 17287
spec 7421 5 7422
subst 17292 17286 17281 17293 17290
subst 17285 17286 69 17291 17294
mp 17282 17283 17295
intro 17296
mp 17280 1903 17297
intro 17298
gen 17299
mp 334 1903 17300
intro 17301
dne 17302
intro 17303
gen 17304
gen 17305
gen 17306
mp 343 17276 17307
intro 17308
+ 2698 1
= 17310 69
imp 17311 89
all 17312
imp 17313 89
= 309 2698
imp 17315 89
all 17316
imp 17317 89
= 17310 5
imp 17319 89
all 17320
imp 17321 89
imp 17322 322
imp 17318 17323
spec 1987 2698 1988
spec 17324 59 17325
= 51 2698
imp 2408 322
spec 115 51 1903
spec 17328 2698 17329
= 1 2698
refl 2698
law 17332
subst 17331 2698 51 2699 17333
mp 17327 17330 17334
mp 17318 17326 17335
= 17310 153
imp 17337 89
all 17338
imp 17339 89
imp 322 17340
imp 570 17341
= 12062 4881
imp 17343 89
all 17344
imp 17345 89
imp 113 17346
imp 437 17347
all 17348
spec 12077 5 12078
spec 17349 51 17350
spec 17342 1 17351
mp 318 17352 1903
mp 322 17353 1903
mp 17314 17336 17354
intro 17355
intro 17356
gen 17357
gen 17358
mp 330 17309 17359
intro 17360
imp 102 313
spec 180 0 1903
spec 17362 1 17363
mp 102 17364 4890
gen 17365
mp 314 17361 17366
intro 17367
= 51 245
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
imp 243 17373
imp 17374 89
= 51 264
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 262 17380
imp 17381 89
s 3707
+ 17383 1
= 17384 278
imp 17385 89
all 17386
imp 17387 89
+ 283 3707
= 51 17389
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
imp 17388 17394
imp 17395 89
imp 17382 17396
imp 256 17397
all 17398
all 17399
imp 17375 89
imp 17400 17401
imp 17402 89
imp 17403 89
imp 17375 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
spec 305 51 1903
s 2698
= 237 17411
imp 17412 89
all 17413
imp 17414 89
* 1 17411
+ 17416 51
= 51 17417
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 17415 17422
imp 17423 89
* 173 51
s 17425
= 7 17426
imp 17427 89
all 17428
imp 17429 89
* 1 17426
+ 17431 5
= 51 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17430 17437
imp 17438 89
s 6637
+ 17440 1
* 276 51
s 17442
= 17441 17443
imp 17444 89
all 17445
imp 17446 89
* 1 17443
+ 17448 6637
= 51 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 17447 17454
imp 17455 89
imp 17439 17456
imp 256 17457
all 17458
all 17459
imp 17424 89
imp 17460 17461
imp 17462 89
imp 17463 89
imp 17424 17464
imp 17465 89
spec 17407 51 1903
+ 236 0
= 17468 17411
spec 17413 0 1903
= 17468 1
+ 51 51
= 1 17411
= 17411 1
= 1 17472
= 17472 1
+ 51 0
s 17477
= 17478 198
add0 51
law 17480
refl 17478
law 17482
subst 17479 17477 51 17481 17483
addS 51 0
law 17485
subst 17476 17478 236 17484 17486
refl 17472
law 17488
subst 17475 17472 236 17487 17489
= 17411 198
refl 17411
law 17492
subst 17491 2698 51 2699 17493
subst 17474 236 17472 17490 17494
subst 17473 17411 17472 17495 17493
+ 17472 0
add0 17472
law 17498
= 17468 15090
refl 17468
law 17501
subst 17500 236 17472 17490 17502
subst 17471 17497 17472 17499 17503
subst 17471 17472 17411 17496 17504
mp 17469 17470 17505
intro 17506
mp 17415 1903 17507
* 0 17411
+ 17509 51
= 51 17510
spec 17419 0 1903
= 1 17510
= 17510 1
+ 0 51
spec 3 51 1903
= 17510 15085
= 17509 1
* 0 17472
spec 49 17472 1903
= 17509 48
refl 17509
law 17522
subst 17521 17411 17472 17495 17523
subst 17518 17519 0 17520 17524
refl 17510
law 17526
subst 17517 17509 0 17525 17527
subst 17514 17515 51 17516 17528
subst 17513 17510 51 17529 17527
mp 17511 17512 17530
intro 17531
mp 17421 17508 17532
intro 17533
mp 17424 1903 17534
mp 17460 1903 10511
mp 17424 17536 17534
intro 17537
mp 17463 17535 17538
intro 17539
mp 17466 17467 17540
intro 17541
mp 17409 17410 17542
intro 17543
gen 17544
mp 308 17368 17545
intro 17546
imp 122 89
= 226 225
= 225 3692
= 17 117
imp 17550 17551
imp 15027 17552
= 3692 226
imp 17554 1600
imp 1319 17555
all 17556
spec 231 5 1903
spec 17557 17 17558
spec 17553 1 17559
imp 16981 441
spec 211 17 1903
spec 17561 5 17562
mp 17548 17563 1903
mp 452 17560 17564
* 117 6
= 1 17566
refl 225
law 17568
subst 17567 225 226 1903 17569
mp 17549 17565 17570
subst 1612 5 17 17571 1996
mp 37 1903 17572
intro 17573
= 3692 225
imp 17575 7999
imp 137 17576
= 3689 226
imp 17578 5088
imp 4874 17579
all 17580
spec 231 17 1903
spec 17581 5 17582
spec 17577 1 17583
mp 122 17584 1903
mp 227 17585 1903
mp 37 1903 17586
intro 17587
mp 17548 17574 17588
intro 17589
dne 17590
intro 17591
gen 17592
gen 17593
gen 17594
mp 235 17547 17595
intro 17596
= 16276 0
= 132 133
= 1 12704
refl 7256
law 17601
subst 17600 7256 117 13496 17602
subst 17599 0 1 3684 17603
subst 2603 118 17 1903 17604
intro 17605
= 16849 0
= 13170 0
imp 17608 196
spec 223 64 1903
spec 17609 1 17610
+ 3711 5
= 17612 1
= 1 16990
mulS 1 5
law 17615
refl 16276
law 17617
subst 17614 16276 16849 17616 17618
subst 17613 16276 0 1903 17619
mp 17607 17611 17620
mp 196 17606 17621
intro 17622
+ 17566 16276
+ 17566 0
= 17624 17625
+ 1 16990
= 17627 15090
= 16990 0
imp 17628 17629
+ 1 16995
= 17631 13
= 16995 5
imp 17632 17633
all 17634
spec 46 16276 1903
spec 17635 0 17636
spec 17630 17566 17637
* 132 173
+ 17639 16990
= 17640 1
* 118 6
* 7553 173
= 17643 1
* 17 6
* 117 173
= 17646 1
+ 17639 0
= 1 17648
add0 17566
law 17650
refl 17625
law 17652
subst 17649 17625 17566 17651 17653
= 1 17639
refl 17566
law 17656
subst 17655 17566 17645 1903 17657
subst 17647 17566 17625 17654 17658
* 1 173
= 17643 17660
refl 17642
law 17662
subst 17661 118 17 1903 17663
subst 17644 17645 17625 17659 17664
+ 6637 117
+ 64 17666
+ 1 17667
= 1 17643
* 7500 12690
+ 5 132
* 17671 7471
= 17672 1
+ 1 64
+ 17674 17666
+ 15326 1
+ 5 13170
= 17676 17677
spec 22 64 12477
spec 17678 17666 17679
* 1 12690
* 117 12690
+ 17681 17682
* 5 7471
* 132 7471
+ 17684 17685
= 17686 1
+ 17674 17682
+ 15326 17685
= 17689 17676
= 17685 1
+ 117 6637
spec 12920 6637 12921
+ 2714 153
* 132 51
+ 17695 151
= 17696 1
+ 117 153
+ 132 151
= 17699 133
refl 17698
law 17701
subst 17700 153 6637 6653 17702
= 17696 15611
spec 53 117 1903
refl 17694
law 17706
subst 17704 2714 117 17705 17707
subst 17697 17698 17692 17703 17708
* 132 309
+ 17695 1418
= 17710 17711
spec 15396 51 15397
spec 17712 5 17713
subst 17691 17694 17692 17709 17714
subst 17691 17692 17666 17693 17715
refl 17688
law 17717
subst 17690 17682 17666 17716 17718
+ 1 17685
= 17686 17720
= 17684 1
+ 52 64
+ 1814 3711
+ 1 3711
= 17724 17725
refl 17723
law 17727
subst 17726 52 1 4737 17728
spec 12594 5 12595
subst 17722 17723 17674 17729 17730
refl 17683
law 17732
subst 17721 17681 17674 17731 17733
subst 17687 17688 17675 17719 17734
* 17671 1
+ 59 1418
= 17736 17737
spec 79 117 12605
spec 17738 12690 17739
subst 17673 17683 17675 17735 17740
subst 17673 17675 17668 17680 17741
* 7500 6
* 17671 173
= 17744 17736
refl 17743
law 17746
subst 17745 6 12690 15074 17747
spec 12920 1 12921
subst 17661 118 7500 17749 17663
subst 17644 17743 17670 17748 17750
subst 17644 17670 17668 17742 17751
subst 17669 17642 17668 17752 17663
+ 17666 17674
+ 6621 132
+ 17755 15326
= 17756 1
+ 64 117
+ 1 17758
+ 6637 17759
+ 3711 132
+ 5 17761
+ 6621 17762
= 17763 1
+ 6637 17758
+ 1 17765
+ 6621 17761
+ 5 17767
= 17768 8
+ 6621 13170
+ 3711 14489
= 17770 17771
spec 15503 64 15504
spec 17772 117 17773
refl 17766
law 17775
subst 17769 17765 17667 17774 17776
spec 15503 1 15504
spec 14491 17758 17778
subst 17764 17766 17668 17777 17779
+ 117 17674
+ 6637 17781
+ 132 15326
+ 6621 17783
= 17784 14489
= 17783 1
+ 117 64
+ 1 17787
+ 132 3711
+ 5 17789
= 17790 8
spec 12920 64 12921
refl 17788
law 17793
subst 17791 17787 17758 17792 17794
spec 7536 64 12940
subst 17786 17788 17759 17795 17796
refl 17782
law 17798
subst 17785 17781 17759 17797 17799
+ 17755 1
+ 6621 133
= 17801 17802
+ 874 5
+ 17804 1
= 17805 15499
all 17806
spec 23 6637 1903
spec 17807 117 17808
spec 17803 17674 17809
subst 17757 17782 17760 17800 17810
subst 17757 17760 17668 17780 17811
+ 17666 16276
+ 17755 16990
= 17814 17801
= 16990 1
= 16990 59
subst 17817 6 12690 15074 17618
subst 17816 17681 17674 17731 17818
refl 17813
law 17820
subst 17815 16276 17674 17819 17821
= 17640 17627
= 17639 1
= 17639 1418
subst 17825 6 12690 15074 17657
subst 17824 17682 17666 17716 17826
refl 17624
law 17828
subst 17823 17566 17666 17827 17829
subst 17641 17813 17754 17822 17830
subst 17641 17754 17668 17812 17831
subst 17641 17668 17642 17753 17832
subst 17641 17642 17625 17665 17833
mp 17626 17638 17834
mp 17598 17623 17835
mp 7999 1903 17836
intro 17837
gen 17838
mp 121 1903 17839
intro 17840
dne 17841
intro 17842
intro 17843
gen 17844
gen 17845
gen 17846
mp 232 17597 17847
intro 17848
+ 5 198
= 17850 0
= 198 0
imp 17851 17852
imp 222 17853
all 17854
= 15090 0
imp 17856 1458
ind 222
intro 2427
mp 17857 17858 17859
= 9 0
nz 8
law 17862
s 18
= 17864 1
+ 17 6
= 1 17866
addS 5 1
law 17868
refl 17850
law 17870
subst 17867 17850 9 17869 17871
subst 17865 17850 0 1903 17872
mp 17861 17863 17873
intro 17874
dne 17875
intro 17876
intro 17877
gen 17878
mp 17855 17860 17879
gen 17880
mp 224 17849 17881
intro 17882
spec 8319 1 8320
spec 14105 5 17884
spec 9404 1 9405
mp 113 17886 1903
mp 192 17887 1903
mp 191 17885 17888
mp 209 17889 1903
mp 10492 10493 17890
intro 17891
dne 17892
intro 17893
intro 17894
gen 17895
gen 17896
mp 220 17883 17897
intro 17898
mp 197 3444 1903
= 639 117
imp 17901 89
all 17902
imp 17903 89
spec 17902 1 1903
+ 638 5
= 17906 1
= 1 138
refl 140
law 17909
subst 17908 140 17 1903 17910
subst 2770 17 140 17911 4750
= 17906 133
+ 51 7500
+ 117 198
+ 132 6
= 1 17916
= 17916 1
+ 132 12690
= 17919 1
+ 51 7553
= 17921 309
refl 7532
law 17923
subst 17922 118 7500 17749 17924
+ 132 309
+ 51 133
= 17926 17927
spec 12932 51 12933
spec 17928 1 17929
subst 17920 7532 17914 17925 17930
= 17916 133
refl 17915
law 17933
subst 17932 198 309 15104 17934
subst 17918 7531 17914 17931 17935
subst 17917 17915 17914 17936 17934
+ 7473 1
+ 7529 5
= 17939 1
+ 7529 1
= 17941 17927
spec 14504 117 14505
spec 17942 1 17943
subst 17940 7532 17914 17925 17944
= 17906 13
refl 742
law 17947
subst 17946 376 7473 13506 17948
subst 17907 17938 17914 17945 17949
subst 17907 17914 17915 17937 17950
subst 17913 198 5 15830 17951
subst 17907 140 17 17912 17952
mp 14100 17905 17953
intro 17954
mp 17904 1903 17955
intro 17956
gen 17957
mp 201 17900 17958
intro 17959
dne 17960
mp 14103 1903 17961
intro 17962
= 117 118
subst 17964 0 1 3684 7262
subst 3109 25 5 1903 17965
mp 37 1903 17966
intro 17967
dne 17968
mp 14103 1903 17969
intro 17970
mp 197 17963 17971
intro 17972
dne 17973
mp 14103 1903 17974
intro 17975
gen 17976
mp 112 1903 17977
intro 17978
dne 17979
intro 17980
intro 17981
gen 17982
gen 17983
mp 216 17899 17984
intro 17985
imp 191 89
= 8 173
imp 17988 89
all 17989
imp 17990 89
imp 17987 17991
all 17992
imp 211 17993
all 17994
imp 102 89
imp 17996 16924
all 17997
ind 211
mp 102 1903 4890
intro 18000
dne 18001
intro 18002
gen 18003
mp 17998 17999 18004
= 25 376
imp 18006 89
all 18007
imp 18008 89
spec 180 1 1903
spec 179 17 18010
spec 17561 1 1903
= 639 6
imp 18013 89
all 18014
imp 18015 89
imp 712 18016
spec 180 17 1903
spec 18017 1 18018
mp 126 18019 1903
subst 8316 198 5 15830 18020
mp 14103 1903 18021
intro 18022
mp 365 18012 18023
mp 357 18011 18024
subst 16977 198 5 15830 18025
mp 18009 1903 18026
intro 18027
gen 18028
mp 201 17900 18029
intro 18030
dne 18031
mp 17991 1903 18032
intro 18033
spec 102 6 1903
subst 16908 0 1 3684 18035
mp 17991 1903 18036
intro 18037
mp 197 18034 18038
intro 18039
dne 18040
intro 18041
gen 18042
intro 18043
gen 18044
mp 17995 18005 18045
mp 212 17986 18046
intro 18047
imp 17852 89
= 6 198
imp 18050 89
all 18051
imp 18052 89
imp 18049 18053
imp 203 18054
all 18055
= 0 198
imp 18057 89
all 18058
imp 18059 89
imp 1471 18060
ind 203
dne 5645
intro 18063
mp 18061 18062 18064
= 198 198
spec 18051 1 1903
refl 198
law 18068
mp 18066 18067 18069
intro 18070
intro 18071
intro 18072
gen 18073
mp 18056 18065 18074
mp 204 18048 18075
intro 18076
mp 191 17885 1903
spec 115 1 1903
spec 114 5 18079
subst 1612 5 1 1903 1996
mp 1763 18080 18081
mp 209 18078 18082
mp 10492 10493 18083
intro 18084
intro 18085
gen 18086
gen 18087
mp 195 18077 18088
intro 18089
nz 1
law 18091
= 17850 15060
+ 1 6
= 18094 15090
= 6 0
imp 18095 18096
+ 1 173
= 18098 13
= 173 5
imp 18099 18100
all 18101
spec 46 198 1903
spec 18102 0 18103
spec 18097 5 18104
= 17866 1
= 1 7255
refl 15060
law 18108
subst 18107 15060 5 15064 18109
subst 15040 5 15060 18110 1903
+ 17 12690
= 18112 1
+ 17 309
= 18114 15049
spec 12774 51 12775
spec 18115 1 18116
subst 18113 13960 15037 15047 18117
= 17866 25
subst 18119 198 309 15104 17871
subst 18106 13959 15037 18118 18120
subst 18106 15037 7 15079 18121
subst 18106 7 15060 18111 18122
mp 18093 18105 18123
mp 17852 18092 18124
mp 89 1903 18125
intro 18126
gen 18127
mp 184 1903 18128
intro 18129
dne 18130
intro 18131
gen 18132
mp 187 18090 18133
intro 18134
spec 17254 1 1903
+ 376 5
= 18137 198
= 1 140
refl 25
law 18140
subst 18139 25 5 1903 18141
subst 1612 5 25 18142 1996
= 18137 1
+ 51 42
s 25
s 140
= 1 18147
= 18147 1
+ 42 51
+ 5 117
+ 18151 51
= 18152 1
+ 1 7471
spec 13961 17 13963
+ 1 7499
+ 5 7504
= 18157 8
refl 18156
law 18159
subst 18158 7499 7471 7503 18160
+ 18151 1
= 18162 12772
spec 22 17 12477
spec 18163 51 18164
subst 18153 18156 18154 18161 18165
subst 18153 18154 18145 18155 18166
s 42
= 1 18152
+ 42 0
s 18170
+ 18151 0
s 18172
= 18173 198
add0 42
law 18175
refl 18171
law 18177
subst 18174 18170 42 18176 18178
addS 42 0
law 18180
subst 18153 18171 18168 18179 18181
refl 18150
law 18183
subst 18169 18150 18168 18182 18184
= 18147 198
spec 7501 1 7502
refl 18146
law 18188
subst 18186 25 42 18187 18189
subst 18149 18168 18150 18185 18190
subst 18149 18150 18145 18167 18191
subst 18148 18146 18145 18192 18189
+ 7473 5
= 18194 1
+ 51 140
= 18196 309
refl 15049
law 18198
subst 18197 25 42 18187 18199
= 17938 7532
spec 14504 17 14505
spec 18201 1 18202
subst 18195 15049 18145 18200 18203
= 18137 13
refl 174
law 18206
subst 18205 173 7471 7519 18207
subst 18144 15048 18145 18204 18208
subst 18144 18145 18146 18193 18209
subst 18138 25 5 18143 18210
mp 175 18136 18211
intro 18212
mp 17256 1903 18213
intro 18214
gen 18215
mp 112 1903 18216
intro 18217
dne 18218
intro 18219
gen 18220
gen 18221
mp 181 18135 18222
intro 18223
spec 135 1 1903
+ 118 5
= 18226 18
= 7554 118
= 7553 117
imp 18228 18229
= 9959 8
= 9958 5
imp 18231 18232
all 18233
spec 40 118 1903
spec 18234 17 18235
spec 18230 5 18236
+ 7553 17
= 18238 1
+ 1 18151
+ 138 5
= 1 18241
= 18241 1
+ 7466 5
= 18244 1
+ 5 7500
spec 32 117 12790
+ 17 7553
= 18248 25
refl 12772
law 18250
subst 18249 118 7500 17749 18251
+ 7466 1
+ 17 133
= 18253 18254
spec 12435 117 12436
spec 18255 1 18256
subst 18245 12772 18246 18252 18257
subst 18245 18246 18240 18247 18258
= 18241 13
spec 12920 5 12921
refl 164
law 18262
subst 18260 140 18151 18261 18263
subst 18243 18162 18240 18259 18264
subst 18242 164 18240 18265 18263
+ 7500 5
+ 17671 17
= 18268 1
+ 1 140
+ 5 138
= 18271 8
refl 18270
law 18273
subst 18272 140 18151 18261 18274
+ 17671 1
= 18276 7535
spec 22 117 12477
spec 18277 5 18278
subst 18269 18270 18240 18275 18279
= 18238 42
refl 18226
law 18282
subst 18281 118 7500 17749 18283
subst 18239 18267 18240 18280 18284
subst 18239 18240 164 18266 18285
subst 18239 164 18 1903 18286
mp 18227 18237 18287
mp 119 18225 18288
intro 18289
mp 137 1903 18290
intro 18291
gen 18292
mp 167 1903 18293
intro 18294
dne 18295
intro 18296
gen 18297
gen 18298
gen 18299
mp 172 18224 18300
intro 18301
+ 1128 1
= 18303 151
imp 18304 89
all 18305
imp 18306 89
+ 7325 1
= 18308 1128
imp 18309 89
all 18310
imp 18311 89
+ 6637 1418
+ 1128 18313
= 18314 151
spec 18310 18313 1903
+ 6621 64
+ 7325 18317
= 18318 1048
= 1 12323
refl 552
law 18321
subst 18320 552 132 1903 18322
subst 4576 132 552 18323 4578
* 12323 5
+ 6621 18325
+ 7325 18326
* 12323 1
= 18327 18328
= 1 7553
refl 118
law 18331
subst 18330 118 17 1903 18332
subst 2770 17 118 18333 4750
= 18327 1
+ 6637 874
+ 3506 18336
+ 64 18337
* 552 118
* 12323 7553
= 1 18340
= 18340 1
+ 5 272
* 18343 7500
+ 17 589
* 18345 17671
= 18346 1
+ 64 6637
+ 3506 874
+ 18348 18349
+ 3711 6621
+ 927 8850
+ 18351 18352
= 18353 1
+ 6637 18349
+ 64 18355
+ 6621 18352
+ 3711 18357
= 18358 13170
+ 6621 12405
+ 927 14489
= 18360 18361
spec 15503 3506 15504
spec 18362 874 18363
refl 18356
law 18365
subst 18359 18355 18337 18364 18366
+ 18351 1
= 18368 17771
spec 13280 6637 13281
spec 18369 18349 18370
subst 18354 18356 18338 18367 18371
* 5 7500
* 272 7500
+ 18373 18374
* 17 17671
* 589 17671
+ 18376 18377
= 18378 1
+ 18348 18374
+ 18351 18377
= 18381 18368
= 18377 1
+ 1273 1128
+ 8726 7325
= 18385 1
+ 3506 1128
+ 927 7325
= 18388 12405
spec 13001 117 13002
refl 18387
law 18391
subst 18389 1128 874 18390 18392
+ 1 7325
= 18385 18394
refl 18384
law 18396
subst 18395 1273 3506 13003 18397
subst 18386 18387 18349 18393 18398
* 589 8
+ 8726 1544
= 18400 18401
* 596 8
* 596 5
+ 18404 2127
= 18403 18405
all 18406
spec 74 272 1903
spec 18407 1 18408
spec 18402 117 18409
subst 18383 18384 18349 18399 18410
refl 18380
law 18412
subst 18382 18374 18349 18411 18413
+ 1 18377
= 18378 18415
= 18376 1
+ 59 6637
+ 69 6621
= 18419 15348
refl 18418
law 18421
subst 18420 59 64 14549 18422
spec 12544 1 12545
spec 72 117 18424
subst 18417 18418 18348 18423 18425
refl 18375
law 18427
subst 18416 18373 18348 18426 18428
subst 18379 18380 18350 18414 18429
* 18345 1
+ 70 1544
= 18431 18432
* 140 1
+ 331 59
= 18434 18435
all 18436
spec 80 5 1903
spec 18437 272 18438
spec 18433 7500 18439
subst 18347 18375 18350 18430 18440
subst 18347 18350 18338 18372 18441
* 18343 118
* 18345 7553
= 18444 18431
refl 18443
law 18446
subst 18445 118 7500 17749 18447
* 1 7553
= 18340 18449
spec 12635 5 12636
refl 18339
law 18452
subst 18450 552 18343 18451 18453
subst 18342 18443 18344 18448 18454
subst 18342 18344 18338 18442 18455
subst 18341 18339 18338 18456 18453
+ 3506 6637
+ 64 18458
+ 874 18459
+ 927 6621
+ 3711 18461
+ 8850 18462
= 18463 1
+ 874 18458
+ 64 18465
+ 8850 18461
+ 3711 18467
= 18468 13170
= 18467 1
+ 874 6637
+ 3506 18471
+ 8850 6621
+ 927 18473
= 18474 12405
+ 8850 1
+ 1 8850
= 18476 18477
spec 15 874 1903
spec 18478 6637 18479
refl 18472
law 18481
subst 18475 18471 18336 18480 18482
+ 8850 12405
+ 927 18476
= 18484 18485
+ 8877 8
+ 8877 1
+ 5 18488
= 18487 18489
all 18490
spec 34 874 1903
spec 18491 3506 18492
spec 18486 6637 18493
subst 18470 18472 18337 18483 18494
refl 18466
law 18496
subst 18469 18465 18337 18495 18497
+ 8850 13170
+ 3711 18476
= 18499 18500
spec 18491 64 18492
spec 18501 18458 18502
subst 18464 18466 18338 18498 18503
* 552 1
+ 6637 18505
+ 874 18506
+ 8850 18326
= 18508 18476
= 18326 1
+ 64 3506
+ 6637 18511
+ 3711 927
+ 6621 18513
= 18514 1
+ 6637 3506
+ 64 18516
+ 6621 927
+ 3711 18518
= 18519 13170
spec 15349 3506 15350
refl 18517
law 18522
subst 18520 18516 18458 18521 18523
spec 17772 3506 17773
subst 18515 18517 18459 18524 18525
= 18326 14489
= 18325 1
* 18343 1
* 18345 5
= 18530 1
+ 59 1273
+ 69 8726
= 18533 1
+ 64 1273
+ 3711 8726
= 18536 13170
refl 18535
law 18538
subst 18537 1273 3506 13003 18539
= 18533 13007
refl 18532
law 18542
subst 18541 59 64 14549 18543
subst 18534 18535 18511 18540 18544
spec 18433 1 18439
subst 18531 18532 18511 18545 18546
= 18325 64
refl 18505
law 18549
subst 18548 552 18343 18451 18550
subst 18528 18529 18511 18547 18551
refl 18506
law 18553
subst 18527 18505 18511 18552 18554
subst 18510 18512 18459 18526 18555
refl 18507
law 18557
subst 18509 18506 18459 18556 18558
+ 1 18326
= 18327 18560
+ 1128 18506
refl 18562
law 18563
subst 18561 1128 874 18390 18564
subst 18335 18507 18460 18559 18565
subst 18335 18460 18338 18504 18566
subst 18335 18338 18339 18457 18567
subst 18329 118 17 18334 18568
subst 18319 552 132 18324 18569
mp 18315 18316 18570
intro 18571
mp 18312 1903 18572
intro 18573
gen 18574
mp 121 1903 18575
intro 18576
dne 18577
mp 18307 1903 18578
intro 18579
gen 18580
mp 136 1903 18581
intro 18582
dne 18583
intro 18584
intro 18585
gen 18586
gen 18587
gen 18588
gen 18589
mp 163 18302 18590
intro 18591
+ 7463 1
= 18593 138
imp 18594 89
all 18595
imp 18596 89
+ 1131 1
= 18598 7463
imp 18599 89
all 18600
imp 18601 89
+ 7463 8
= 18603 138
spec 18600 8 1903
+ 1131 18
= 18606 7500
+ 12323 1
= 18606 18608
= 18606 1
+ 5 7526
+ 1 18611
+ 552 118
+ 12323 7553
= 1 18614
= 18614 1
+ 18343 7500
+ 18345 17671
= 18618 1
+ 1 7526
+ 5 18620
spec 32 7526 12790
+ 272 7500
+ 5 18623
+ 589 17671
+ 17 18625
= 18626 25
= 18625 1
+ 1 7463
+ 5 1131
= 18630 8
spec 12635 117 12636
refl 18629
law 18633
subst 18631 7463 7526 18632 18634
+ 596 8
+ 5 2081
= 18636 18637
all 18638
spec 34 272 1903
spec 18639 1 18640
spec 7491 117 18641
subst 18628 18629 18620 18635 18642
refl 18624
law 18644
subst 18627 18623 18620 18643 18645
+ 18345 1
+ 17 1493
= 18647 18648
spec 12435 272 12436
spec 18649 7500 18650
subst 18619 18624 18621 18646 18651
subst 18619 18621 18612 18622 18652
+ 18343 118
+ 18345 7553
= 18655 18647
refl 18654
law 18657
subst 18656 118 7500 17749 18658
+ 1 7553
= 18614 18660
refl 18613
law 18662
subst 18661 552 18343 18451 18663
subst 18616 18654 18617 18659 18664
subst 18616 18617 18612 18653 18665
subst 18615 18613 18612 18666 18663
+ 7526 13
+ 132 589
+ 18669 12486
= 18670 1
+ 1 18343
+ 117 18672
+ 5 18345
+ 132 18674
= 18675 1
+ 117 18343
+ 1 18677
+ 132 18345
+ 5 18679
= 18680 8
+ 132 25
= 18682 18254
spec 12932 5 12933
spec 18683 272 18684
refl 18678
law 18686
subst 18681 18677 18611 18685 18687
spec 7536 18343 12940
subst 18676 18678 18612 18688 18689
+ 272 13
+ 117 18691
+ 589 12486
+ 132 18693
= 18694 133
= 18693 1
+ 1 552
+ 5 12323
= 18698 8
refl 18697
law 18700
subst 18699 552 18343 18451 18701
spec 7491 5 18641
subst 18696 18697 18672 18702 18703
refl 18692
law 18705
subst 18695 18691 18672 18704 18706
+ 18669 1
+ 132 1493
= 18708 18709
+ 552 1
= 18711 12929
all 18712
spec 23 117 1903
spec 18713 272 18714
spec 18710 13 18715
subst 18671 18692 18673 18707 18716
subst 18671 18673 18612 18690 18717
+ 7526 8
+ 18669 18
= 18720 18708
refl 18719
law 18722
subst 18721 8 13 12732 18723
+ 1 18
= 18606 18725
refl 18603
law 18727
subst 18726 7463 7526 18632 18728
subst 18610 18719 18668 18724 18729
subst 18610 18668 18612 18718 18730
subst 18610 18612 18613 18667 18731
subst 18609 118 17 18334 18732
subst 18607 552 132 18324 18733
mp 18604 18605 18734
intro 18735
mp 18602 1903 18736
intro 18737
gen 18738
mp 121 1903 18739
intro 18740
dne 18741
mp 18597 1903 18742
intro 18743
gen 18744
mp 136 1903 18745
intro 18746
dne 18747
intro 18748
intro 18749
gen 18750
gen 18751
gen 18752
gen 18753
mp 150 18592 18754
intro 18755
= 7534 17
spec 5160 8 1903
+ 272 18
= 18759 1
= 18759 13
= 1 9958
subst 18762 7553 117 1903 10080
subst 2571 117 7553 18763 2573
+ 1 17671
+ 9958 5
= 1 18766
= 18766 1
+ 10248 5
= 18769 1
+ 5 11309
spec 32 132 12790
+ 17 552
= 18773 25
spec 7480 1 7481
refl 7535
law 18776
subst 18774 133 11309 18775 18777
+ 10248 1
+ 17 1334
= 18779 18780
spec 12435 132 12436
spec 18781 1 18782
subst 18770 7535 18771 18778 18783
subst 18770 18771 18765 18772 18784
= 18766 13
spec 7480 5 7481
refl 7554
law 18788
subst 18786 7553 17671 18787 18789
subst 18768 18276 18765 18785 18790
subst 18767 7554 18765 18791 18789
+ 132 13
+ 272 12486
= 18794 1
+ 5 9958
= 18796 8
refl 18660
law 18798
subst 18797 7553 17671 18787 18799
spec 7492 1 7493
spec 12931 5 18801
subst 18795 18660 18765 18800 18802
= 18759 1334
refl 7534
law 18805
subst 18804 8 13 12732 18806
subst 18760 18793 18765 18803 18807
subst 18760 18765 7554 18792 18808
subst 18761 7553 117 18764 18809
subst 18760 118 17 18334 18810
mp 18757 18758 18811
intro 18812
mp 5162 1903 18813
intro 18814
gen 18815
mp 121 1903 18816
intro 18817
dne 18818
mp 1319 1903 18819
intro 18820
gen 18821
mp 121 1903 18822
intro 18823
dne 18824
intro 18825
intro 18826
gen 18827
gen 18828
gen 18829
mp 131 18756 18830
intro 18831
= 15060 1
spec 111 0 1903
= 7255 1
subst 18835 5 1 1903 15064
mp 18833 18834 18836
intro 18837
intro 18838
gen 18839
gen 18840
mp 116 18832 18841
intro 18842
= 15085 198
spec 105 51 1903
= 1 6
subst 18846 198 309 15104 18069
subst 15089 309 198 18847 15087
mp 18844 18845 18848
intro 18849
gen 18850
mp 108 18843 18851
intro 18852
spec 100 1 1903
spec 3 1 1903
mp 3 18854 18855
intro 18856
gen 18857
mp 103 18853 18858
intro 18859
= 15090 1
spec 95 0 1903
mp 18861 18862 15094
intro 18863
gen 18864
mp 98 18860 18865
intro 18866
spec 90 1 1903
mp 56 18868 2949
intro 18869
gen 18870
mp 93 18867 18871
intro 18872
* 69 198
* 17 226
= 18874 18875
imp 84 18876
all 18877
* 59 0
* 1 0
* 5 18880
= 18879 18881
ind 84
* 69 0
= 18884 1
* 5 0
= 4905 70
= 1 18886
mul0 1
law 18889
refl 18880
law 18891
subst 18888 18880 0 18890 18892
refl 18886
law 18894
subst 18887 0 18880 18893 18895
= 1 4905
mul0 5
law 18898
subst 18897 18886 0 18899 18895
subst 1970 18886 18881 18896 18900
mul0 59
law 18902
subst 18885 0 18881 18901 18903
mp 18882 18883 18904
* 426 6
= 18906 1
+ 82 69
* 426 5
+ 18909 426
= 18910 1
+ 83 69
+ 15752 426
= 18913 1
+ 59 5
* 17 18915
+ 69 17
* 117 18917
= 18918 331
= 1 17645
mulS 5 1
law 18921
refl 226
law 18923
subst 18920 226 18915 18922 18924
refl 18916
law 18926
subst 18919 18915 226 18925 18927
= 1 18918
+ 69 1
* 117 18930
+ 15752 331
= 18931 18932
spec 13345 59 13346
spec 18933 5 18934
subst 18929 18916 18912 18935 18927
subst 18914 18916 18875 18928 18936
= 18910 14843
refl 18908
law 18939
subst 18938 82 83 1903 18940
subst 18911 18912 18875 18937 18941
mulS 69 1
law 18943
subst 18907 18908 18875 18942 18944
intro 18945
gen 18946
mp 18878 18905 18947
gen 18948
gen 18949
mp 87 18873 18950
intro 18951
+ 117 17
* 18953 5
= 18954 1
* 1 18
* 5 18953
= 18957 1
+ 1369 64
+ 6637 3711
= 18960 1
+ 70 64
+ 153 3711
= 18963 4852
spec 66 1 1903
spec 65 5 18965
refl 18962
law 18967
subst 18964 64 59 18966 18968
= 18960 17725
spec 65 17 18965
refl 18959
law 18972
subst 18970 1369 70 18971 18973
subst 18961 18962 77 18969 18974
* 5 118
+ 6637 59
= 18976 18977
spec 73 17 12580
spec 18978 5 18979
subst 18958 18959 77 18975 18980
* 18953 1
* 1 18953
= 18982 18983
spec 66 18 1903
spec 18984 1 18985
subst 18955 18956 77 18981 18986
gen 18987
gen 18988
gen 18989
mp 81 18952 18990
intro 18991
* 17 17850
+ 69 225
= 18993 18994
imp 72 18995
all 18996
* 5 15090
+ 59 18886
= 18998 18999
ind 72
* 17 15060
= 19002 1
= 69 1
+ 59 0
+ 69 0
= 19006 18930
refl 19005
law 19008
subst 19007 0 18886 18900 19009
= 1 19006
add0 59
law 19012
subst 19011 19005 59 19013 19009
subst 19004 19005 18999 19010 19014
= 19002 70
refl 18998
law 19017
subst 19016 15090 1 15094 19018
subst 19003 59 18999 19015 19019
mp 19000 19001 19020
* 117 17866
= 19022 1
* 17 9
* 117 17864
= 19025 1
+ 68 17
* 117 18
+ 19028 117
= 19029 1
+ 71 17
+ 426 153
+ 19032 117
= 19033 1
+ 70 17
+ 69 19035
+ 153 117
+ 426 19037
+ 426 1
= 19038 19039
mulS 17 1
law 19041
subst 17567 225 19035 19042 17569
refl 19036
law 19044
subst 19040 19035 225 19043 19045
+ 19032 1
+ 426 4852
= 19047 19048
+ 6619 5
+ 19050 1
+ 6619 8
= 19051 19052
all 19053
spec 23 69 1903
spec 19054 70 19055
spec 19049 17 19056
subst 19034 19036 18994 19046 19057
= 19029 7500
refl 19027
law 19060
subst 19059 68 71 1903 19061
subst 19030 19031 18994 19058 19062
mulS 17 8
law 19064
subst 19026 19027 18994 19063 19065
= 19022 331
refl 18993
law 19068
subst 19067 17850 9 17869 19069
subst 19023 19024 18994 19066 19070
intro 19071
gen 19072
mp 18997 19021 19073
gen 19074
gen 19075
mp 75 18992 19076
intro 19077
= 226 16611
imp 65 19079
all 19080
= 18880 48
ind 65
= 18886 1
subst 4837 48 0 4835 4839
subst 19084 0 48 19085 18890
mp 19082 19083 19086
= 17645 1
= 18917 1
+ 64 5
* 6 17
= 1 19091
spec 62 1 1903
spec 61 5 19093
refl 16611
law 19095
subst 19092 16611 19090 19094 19096
= 18917 42
refl 18915
law 19099
subst 19098 59 64 1903 19100
subst 19089 19090 16611 19097 19101
subst 19088 18915 16611 19102 18922
intro 19103
gen 19104
mp 19081 19087 19105
gen 19106
mp 67 19078 19107
intro 19108
* 6 198
+ 226 198
= 19110 19111
imp 61 19112
all 19113
+ 18880 0
= 16734 19115
ind 61
= 16738 1
+ 18886 0
= 1 19119
add0 18880
law 19121
refl 19115
law 19123
subst 19120 19115 18880 19122 19124
subst 1970 18880 19115 19125 18893
subst 19118 0 19115 19126 16742
mp 19116 19117 19127
* 173 6
= 19129 1
+ 15313 173
= 19131 1
+ 60 6
+ 69 5
+ 19134 173
= 19135 1
+ 60 5
s 19137
+ 19134 17
s 19139
= 19140 1
+ 18915 1
s 19142
+ 18917 5
s 19144
= 19145 1
+ 18915 198
+ 18917 6
= 19148 18094
refl 19147
law 19150
subst 19149 18915 226 18925 19151
= 1 19148
addS 18915 1
law 19154
subst 19153 19147 19143 19155 19151
subst 19146 19147 19111 19152 19156
= 19140 198
+ 19134 1
+ 18930 5
= 19159 19160
+ 522 1
+ 19039 5
= 19162 19163
all 19164
spec 29 59 1903
spec 19165 1 19166
spec 19161 5 19167
refl 19138
law 19169
subst 19158 19137 19142 19168 19170
subst 19141 19143 19111 19157 19171
addS 60 5
law 19173
subst 19136 19138 19111 19172 19174
= 19131 18098
subst 19176 58 60 1903 16862
subst 19132 19133 19111 19175 19177
mulS 6 1
law 19179
subst 19130 16860 19111 19178 19180
intro 19181
gen 19182
mp 19114 19128 19183
gen 19184
mp 63 19109 19185
intro 19186
* 51 198
= 19188 198
imp 56 19189
all 19190
* 51 0
= 19192 0
ind 56
mul0 51
law 19195
mp 19193 19194 19196
* 51 6
= 19198 1
+ 55 51
+ 238 51
= 19201 1
+ 55 0
s 19203
+ 238 0
s 19205
= 19206 1
s 55
= 239 198
refl 19208
law 19210
subst 19209 55 1 1903 19211
= 19206 198
add0 55
law 19214
refl 19204
law 19216
subst 19213 19203 55 19215 19217
subst 19207 19208 198 19212 19218
addS 55 0
law 19220
subst 19202 19204 198 19219 19221
mulS 51 1
law 19223
subst 19199 19200 198 19222 19224
intro 19225
gen 19226
mp 19191 19197 19227
mp 57 19187 19228
intro 19229
= 1814 1
+ 18880 1
+ 18886 5
= 19233 1
= 19233 13
refl 19232
law 19236
subst 19235 18880 0 18890 19237
subst 19234 2 1 18855 19238
mulS 1 0
law 19240
subst 19231 19232 1 19239 19241
gen 19242
mp 54 19230 19243
intro 19244
* 0 198
= 19246 0
imp 49 19247
all 19248
* 0 0
= 19250 0
ind 49
mul0 0
law 19253
mp 19251 19252 19254
* 0 6
= 19256 1
+ 48 0
+ 4836 0
= 19259 1
add0 48
law 19261
subst 19260 48 0 1903 19262
mulS 0 1
law 19264
subst 19257 19258 0 19263 19265
intro 19266
gen 19267
mp 19249 19255 19268
mp 50 19245 19269
intro 19270
= 118 25
imp 19272 7999
= 133 8
imp 19274 5088
all 19275
spec 40 17 1903
spec 19276 5 19277
spec 19273 1 19278
= 140 1
= 18151 1
spec 14 5 15086
subst 19281 13 8 19282 1903
subst 19280 42 8 19283 18187
mp 36 19279 19284
intro 19285
gen 19286
gen 19287
gen 19288
mp 47 19271 19289
intro 19290
+ 17 198
= 19292 17850
imp 19293 37
imp 38 19294
all 19295
= 15060 15090
imp 19297 109
ind 38
subst 18835 15090 1 15094 1903
subst 1712 15060 1 19300 18110
intro 19301
mp 19298 19299 19302
= 18146 9
inj 25 8
law 19305
+ 117 6
= 19307 1
subst 19308 17850 9 17869 1903
= 1 19307
addS 17 1
law 19311
refl 19292
law 19313
subst 19310 19292 18146 19312 19314
subst 18149 19292 9 19309 19315
mp 19304 19306 19316
mp 36 1903 19317
intro 19318
intro 19319
gen 19320
mp 19296 19303 19321
gen 19322
gen 19323
mp 41 19291 19324
intro 19325
+ 117 18
= 19327 1
+ 18953 5
= 19329 1
+ 12486 1
+ 17 117
+ 19332 1
= 19333 13197
spec 12435 17 12436
spec 19334 1 19335
= 19329 13
spec 7501 5 7502
refl 19
law 19339
subst 19337 18 12486 19338 19340
subst 19330 19331 31 19336 19341
= 1 19329
+ 18953 1
= 19344 13196
spec 7556 5 7557
spec 19345 1 19346
subst 19343 19 20 19347 19340
subst 19328 19 31 19342 19348
gen 19349
gen 19350
gen 19351
mp 35 19326 19352
intro 19353
+ 17 13
+ 140 17
= 1 19356
spec 7556 1 7557
spec 12434 5 19358
refl 26
law 19360
subst 19357 26 19355 19359 19361
= 19327 118
refl 20
law 19364
subst 19363 8 13 12732 19365
subst 19328 19355 26 19362 19366
subst 19330 20 26 19367 19347
gen 19368
gen 19369
gen 19370
mp 30 19354 19371
intro 19372
+ 18 198
+ 17 17850
= 19374 19375
imp 21 19376
all 19377
+ 8 0
+ 5 15090
= 19379 19380
ind 21
+ 18 0
= 19383 1
= 18 25
= 1 15060
refl 15090
law 19387
subst 19386 15090 1 15094 19388
refl 8
law 19390
subst 19385 1 15090 19389 19391
add0 8
law 19393
subst 19384 8 19380 19392 19394
mp 19381 19382 19395
+ 18953 6
= 19397 1
s 19
s 19329
= 19400 1
s 20
s 19327
= 19403 1
+ 17 9
+ 117 17864
= 19406 118
refl 19405
law 19408
subst 19407 9 17850 17872 19409
= 1 19406
addS 17 8
law 19412
subst 19411 19405 19402 19413 19409
subst 19404 19405 19375 19410 19414
= 19400 198
refl 19399
law 19417
subst 19416 19 20 1903 19418
subst 19401 19402 19375 19415 19419
addS 18 1
law 19421
subst 19398 19399 19375 19420 19422
intro 19423
gen 19424
mp 19378 19396 19425
gen 19426
gen 19427
mp 24 19373 19428
intro 19429
= 17850 15032
imp 14 19431
all 19432
= 15090 2
ind 14
+ 0 5
= 1 19436
refl 2
law 19438
subst 19437 2 1 18855 19439
subst 18833 1 2 19440 15094
mp 19434 19435 19441
s 13
= 1 15035
spec 11 1 1903
spec 10 5 19445
subst 19444 15032 19443 19446 15106
= 17864 198
refl 9
law 19449
subst 19448 8 13 1903 19450
subst 17865 19443 15032 19447 19451
subst 18106 9 15032 19452 17869
intro 19453
gen 19454
mp 19433 19442 19455
gen 19456
mp 16 19430 19457
intro 19458
+ 6 198
s 17850
= 19460 19461
imp 10 19462
all 19463
+ 198 0
= 19465 15091
ind 10
+ 6 0
= 19468 1
subst 18050 1 15090 19389 18069
add0 198
law 19471
subst 19469 198 15091 19470 19472
mp 19466 19467 19473
+ 173 6
= 19475 1
s 7
s 15038
= 19478 1
s 9
s 17864
= 19481 198
refl 19480
law 19483
subst 19482 9 17850 17872 19484
= 19478 198
refl 19477
law 19487
subst 19486 7 9 1903 19488
subst 19479 19480 19461 19485 19489
addS 6 1
law 19491
subst 19476 19477 19461 19490 19492
intro 19493
gen 19494
mp 19464 19474 19495
gen 19496
mp 12 19459 19497
intro 19498
+ 0 198
= 19500 198
imp 3 19501
all 19502
+ 0 0
= 19504 0
ind 3
add0 0
law 19507
mp 19505 19506 19508
+ 0 6
= 19510 1
s 2
s 19436
= 19513 198
refl 19512
law 19515
subst 19514 2 1 1903 19516
addS 0 1
law 19518
subst 19511 19512 198 19517 19519
intro 19520
gen 19521
mp 19503 19509 19522
mp 4 19499 19523"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 15
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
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
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 15 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1))))) → ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n3 = n1))))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n3) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n3)) → False))))))) → (n3 = (Nat.succ 0)))))))))) :=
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
