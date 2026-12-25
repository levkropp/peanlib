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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n3
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
= 5 0
imp 16 17
v n2
= 19 0
imp 20 17
* 1 5
s 22
= 4 23
imp 24 7
all 25
imp 26 7
* 3 23
+ 28 1
= 19 29
imp 30 7
all 31
imp 32 7
imp 33 7
imp 27 34
imp 35 7
s 19
+ 37 3
v n7
= 38 39
imp 40 7
all 41
imp 42 7
s 5
+ 44 3
* 37 11
s 46
= 45 47
imp 48 7
all 49
imp 50 7
v n4
* 3 47
+ 53 5
= 52 54
imp 55 7
all 56
imp 57 7
imp 58 7
imp 51 59
imp 60 7
v n8
* 5 62
s 63
+ 64 3
s 37
* 66 11
s 67
= 65 68
imp 69 7
all 70
imp 71 7
* 3 68
+ 73 63
= 52 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
imp 61 81
imp 43 82
all 83
all 84
s 11
+ 86 3
v n5
s 88
* 89 5
s 90
= 87 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 11
= 19 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 85 105
imp 106 7
imp 107 7
imp 36 108
imp 109 7
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
* 3 5
= 117 11
imp 118 7
imp 116 119
imp 120 7
imp 121 7
all 122
imp 123 7
= 4 11
imp 125 7
all 126
imp 127 7
imp 20 7
* 11 3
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
imp 18 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 3 1
imp 149 150
all 151
= 3 0
imp 16 153
imp 20 153
v n6
= 38 156
imp 157 7
all 158
imp 159 7
imp 160 82
all 161
all 162
s 52
* 164 5
s 165
= 87 166
imp 167 7
all 168
imp 169 7
* 3 166
+ 171 11
= 19 172
imp 173 7
all 174
imp 175 7
imp 176 7
imp 170 177
imp 178 7
imp 179 7
imp 163 180
imp 181 7
imp 182 7
imp 36 183
imp 184 7
imp 185 7
all 186
imp 187 7
imp 188 7
all 189
imp 190 7
* 3 19
= 192 11
imp 193 7
imp 191 194
imp 195 7
imp 196 7
all 197
imp 198 7
= 130 19
imp 200 7
all 201
imp 202 7
imp 203 7
imp 129 204
imp 128 205
imp 206 7
imp 199 207
imp 208 7
imp 209 7
imp 155 210
imp 211 7
imp 212 7
imp 154 213
imp 214 7
imp 215 7
all 216
imp 217 7
imp 218 150
all 219
imp 220 7
imp 152 221
imp 222 7
imp 10 223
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
= 174 51
imp 1705 89
all 1706
imp 1707 89
imp 1708 292
all 1709
all 1710
* 236 5
s 1712
= 742 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 117
= 17 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
imp 1726 89
imp 1711 1727
imp 1728 89
imp 1729 89
imp 252 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
all 1738
= 237 5
imp 1740 89
all 1741
imp 1742 89
imp 1047 1408
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1224 1472
imp 1470 1749
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 89
imp 1407 1754
imp 1755 89
imp 1756 89
imp 1457 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 970
all 1763
imp 1743 1764
all 1765
imp 1214 322
imp 1393 1767
all 1768
all 1769
all 1770
all 1771
all 1772
= 17 1
imp 1599 1774
imp 1560 1775
all 1776
all 1777
all 1778
all 1779
all 1780
all 1781
imp 1497 196
imp 1499 196
imp 760 1517
all 1785
all 1786
imp 1787 854
imp 1788 89
imp 1789 89
imp 252 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
= 1369 272
imp 1799 89
imp 1798 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
= 1544 17
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1543 1810
imp 1542 1811
imp 1812 89
imp 1805 1813
imp 1814 89
imp 1815 89
imp 1784 1816
imp 1817 89
imp 1818 89
imp 1783 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
= 1 5
imp 1824 1825
all 1826
imp 1434 1827
all 1828
all 1829
all 1830
all 1831
imp 1405 1612
imp 1434 1833
all 1834
all 1835
all 1836
all 1837
= 25 51
imp 1839 89
all 1840
imp 1841 89
imp 1404 196
imp 1223 196
= 1369 117
imp 1845 89
imp 1119 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
= 1418 17
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1224 1856
imp 1417 1857
imp 1858 89
imp 1851 1859
imp 1860 89
imp 1861 89
imp 1844 1862
imp 1863 89
imp 1864 89
imp 1843 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 1825
all 1871
imp 1842 1872
all 1873
all 1874
* 5 51
s 1876
+ 1877 1
= 1878 278
imp 1879 89
all 1880
imp 1881 89
+ 283 1876
= 132 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 271 1890
imp 588 1891
all 1892
all 1893
* 376 5
s 1895
= 237 1896
imp 1897 89
all 1898
imp 1899 89
* 1 1896
+ 1901 51
= 17 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1900 1907
imp 1908 89
imp 1909 89
imp 1894 1910
imp 1911 89
imp 1912 89
imp 252 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
all 1921
imp 1405 89
imp 1338 196
imp 760 1255
all 1925
all 1926
imp 1927 854
imp 1928 89
imp 1929 89
imp 252 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 1846
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1224 1382
imp 1238 1944
imp 1945 89
imp 1943 1946
imp 1947 89
imp 1948 89
imp 1844 1949
imp 1950 89
imp 1951 89
imp 1924 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 970
imp 1083 1958
all 1959
all 1960
imp 1923 1961
all 1962
all 1963
imp 1456 196
imp 760 1017
all 1966
all 1967
imp 1968 854
imp 1969 89
imp 1970 89
imp 252 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 1846
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 335 89
imp 1224 1985
imp 1470 1986
imp 1987 89
imp 1984 1988
imp 1989 89
imp 1990 89
imp 1844 1991
imp 1992 89
imp 1993 89
imp 1965 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 970
all 2000
imp 197 2001
all 2002
hyp
spec 1765 1 2004
mp 1743 2005 2004
mp 1764 2004 2006
spec 2002 1 2004
= 0 1
imp 2009 89
imp 322 2010
spec 194 0 2004
spec 2011 1 2012
= 309 236
imp 2014 89
all 2015
imp 2016 89
imp 1743 322
imp 2017 2018
imp 113 322
imp 318 2020
all 2021
spec 130 51 2004
spec 2022 236 2023
spec 2019 1 2024
spec 107 51 2004
mp 2017 2025 2026
mp 1743 2027 2004
mp 322 2013 2028
refl 1
law 2030
subst 1825 1 0 2004 2031
mp 2009 2029 2032
intro 2033
mp 197 2008 2034
mp 2001 2007 2035
intro 2036
intro 2037
gen 2038
intro 2039
imp 1708 942
all 2041
all 2042
= 639 1713
imp 2044 89
all 2045
imp 2046 89
+ 1718 132
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 89
imp 2043 2056
imp 2057 89
imp 2058 89
imp 252 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 1708 850
all 2068
all 2069
+ 640 1
= 2071 1713
imp 2072 89
all 2073
imp 2074 89
+ 1718 272
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2083 89
imp 2070 2084
imp 2085 89
imp 2086 89
imp 252 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 1340 196
imp 1119 1371
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 1377 1856
imp 1417 2102
imp 2103 89
imp 2101 2104
imp 2105 89
imp 2106 89
imp 2096 2107
imp 2108 89
imp 2109 89
imp 1843 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 970
imp 2095 2116
imp 1708 1017
all 2118
all 2119
imp 2120 2056
imp 2121 89
imp 2122 89
imp 252 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 1958
all 2132
imp 1203 1072
imp 2134 89
imp 2135 89
imp 252 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 1798 1846
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 1224 1810
imp 1542 2150
imp 2151 89
imp 2149 2152
imp 2153 89
imp 2154 89
imp 1844 2155
imp 2156 89
imp 2157 89
imp 1783 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 970
imp 2144 2164
all 2165
all 2166
imp 1224 2167
spec 1963 5 2004
spec 2168 51 2169
mp 1923 2170 2004
spec 2133 5 2171
spec 2117 1 2172
spec 1738 5 2004
mp 2067 2173 2174
mp 1999 2175 2004
intro 2176
gen 2177
intro 2178
gen 2179
mp 2003 2040 2180
intro 2181
= 117 51
imp 2183 89
imp 1798 1371
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 1377 1810
imp 1542 2190
imp 2191 89
imp 2189 2192
imp 2193 89
imp 2194 89
imp 2096 2195
imp 2196 89
imp 2197 89
imp 1783 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 970
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 2207 89
imp 2208 89
imp 252 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 52 17
imp 2218 89
imp 2217 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
= 1418 51
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 1923 2229
imp 1417 2230
imp 2231 89
imp 2224 2232
imp 2233 89
imp 2234 89
imp 2206 2235
imp 2236 89
imp 2237 89
imp 2205 2238
imp 2239 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 1686
imp 2248 89
imp 2249 89
imp 2242 2250
imp 2251 89
imp 2252 89
imp 2241 2253
imp 2254 89
+ 596 1
= 2256 51
imp 2257 89
all 2258
imp 2259 89
imp 2260 196
v n12
* 5 2262
s 2263
+ 2264 1
= 2265 278
imp 2266 89
all 2267
imp 2268 89
+ 283 2263
= 132 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 271 2277
imp 760 2278
all 2279
all 2280
imp 2281 854
imp 2282 89
imp 2283 89
imp 252 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1800
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
= 237 596
imp 2298 89
all 2299
imp 2300 89
* 596 1
= 2302 17
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 1543 2307
imp 2301 2308
imp 2309 89
imp 2297 2310
imp 2311 89
imp 2312 89
imp 1784 2313
imp 2314 89
imp 2315 89
imp 2261 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 1825
all 2322
imp 2255 2323
imp 1340 1405
= 64 132
imp 2326 89
imp 1576 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 1377 1588
imp 1542 2333
imp 2334 89
imp 2332 2335
imp 2336 89
imp 2337 89
imp 2325 2338
imp 2339 89
imp 2340 89
imp 1561 2341
imp 2342 89
+ 767 1
= 2344 51
imp 2345 89
all 2346
imp 2347 89
imp 2348 196
= 272 0
imp 2350 196
v n13
* 5 2352
s 2353
+ 2354 1
= 2355 278
imp 2356 89
all 2357
imp 2358 89
+ 283 2353
= 132 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2359 2365
imp 2366 89
imp 271 2367
imp 760 2368
all 2369
all 2370
imp 2371 854
imp 2372 89
imp 2373 89
imp 252 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
= 1369 589
imp 2383 89
imp 2382 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
= 237 767
imp 2390 89
all 2391
imp 2392 89
imp 2350 89
* 767 1
= 2395 17
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2393 2401
imp 2402 89
imp 2389 2403
imp 2404 89
imp 2405 89
imp 2351 2406
imp 2407 89
imp 2408 89
imp 2349 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 1825
all 2415
imp 2343 2416
all 2417
imp 2260 1405
imp 1001 2278
all 2420
all 2421
imp 2422 1036
imp 2423 89
imp 2424 89
imp 252 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 1408
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
= 2302 5
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 1224 2443
imp 2301 2444
imp 2445 89
imp 2438 2446
imp 2447 89
imp 2448 89
imp 1407 2449
imp 2450 89
imp 2451 89
imp 2419 2452
imp 2453 89
+ 800 1
= 2455 51
imp 2456 89
all 2457
imp 2458 89
imp 2459 196
v n14
* 5 2461
s 2462
+ 2463 1
= 2464 278
imp 2465 89
all 2466
imp 2467 89
+ 283 2462
= 132 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 271 2476
imp 760 2477
all 2478
all 2479
imp 2480 854
imp 2481 89
imp 2482 89
imp 252 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 1800
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 237 800
imp 2497 89
all 2498
imp 2499 89
* 800 1
= 2501 17
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 1543 2506
imp 2500 2507
imp 2508 89
imp 2496 2509
imp 2510 89
imp 2511 89
imp 1784 2512
imp 2513 89
imp 2514 89
imp 2460 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 1825
all 2521
imp 2454 2522
all 2523
all 2524
spec 1831 117 2004
spec 2525 5 2526
spec 2418 17 2527
spec 2324 51 2528
imp 196 1340
imp 1313 1647
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
= 1273 51
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 197 2540
imp 1238 2541
imp 2542 89
imp 2535 2543
imp 2544 89
imp 2545 89
imp 2530 2546
imp 2547 89
imp 2548 89
imp 2241 2549
imp 2550 89
imp 2217 2551
imp 1238 2552
imp 1576 1647
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
= 1544 51
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 197 2563
imp 1542 2564
imp 2565 89
imp 2558 2566
imp 2567 89
imp 2568 89
imp 1645 2569
imp 2570 89
imp 2571 89
imp 1561 2572
imp 2573 89
imp 1938 2574
imp 1542 2575
all 2576
spec 1672 117 2004
spec 2577 17 2578
spec 2553 5 2579
= 51 117
imp 2581 89
= 51 1
imp 2583 89
imp 2584 1743
imp 322 2585
spec 215 51 2004
spec 2586 117 2587
= 0 117
imp 2589 89
= 2 132
imp 2591 89
all 2592
imp 2593 89
imp 2010 322
imp 102 2595
spec 215 0 2004
spec 2596 117 2597
spec 102 117 2004
mp 2594 2598 2599
refl 0
law 2601
subst 196 0 117 2004 2602
mp 1340 2004 2603
intro 2604
mp 2590 2600 2605
mp 437 2588 2606
refl 51
law 2608
subst 970 51 117 2004 2609
mp 2183 2004 2610
intro 2611
mp 2582 2607 2612
mp 1417 2580 2613
mp 1083 2614 2004
mp 2240 2529 2615
spec 2204 1 2616
mp 1957 2617 2004
mp 970 2004 2618
intro 2619
= 237 1022
imp 2621 89
all 2622
imp 2623 89
+ 1027 51
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2632 89
imp 1020 2633
imp 2634 89
imp 2635 89
imp 252 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
= 2071 1175
imp 2645 89
all 2646
imp 2647 89
+ 1180 272
= 17 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
imp 2656 89
imp 1173 2657
imp 2658 89
imp 2659 89
imp 252 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2217 1774
imp 2668 2669
= 639 1288
imp 2671 89
all 2672
imp 2673 89
+ 1293 132
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 1285 2683
imp 2684 89
imp 2685 89
imp 252 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 1313 109
imp 2694 2695
all 2696
imp 1565 1072
imp 2698 89
imp 2699 89
imp 252 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 1576 109
imp 2708 2709
all 2710
all 2711
spec 1088 117 2004
spec 2712 17 2713
spec 2697 5 2714
spec 2670 51 2715
mp 1083 2716 2004
imp 1170 292
all 2718
all 2719
= 237 1175
imp 2721 89
all 2722
imp 2723 89
+ 1180 51
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 2732 89
imp 2720 2733
imp 2734 89
imp 2735 89
imp 252 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 1 132
refl 117
law 2746
subst 2745 117 51 2004 2747
spec 1921 17 2004
subst 2744 51 117 2748 2749
mp 2644 2717 2750
imp 2203 1612
imp 2292 1846
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 1224 2307
imp 2301 2758
imp 2759 89
imp 2757 2760
imp 2761 89
imp 2762 89
imp 1844 2763
imp 2764 89
imp 2765 89
imp 2261 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 1825
all 2772
imp 1338 2773
spec 1874 117 2004
spec 2774 5 2775
= 132 1
= 1334 5
imp 2778 89
all 2779
imp 2780 89
imp 2777 2781
spec 115 117 2004
spec 2782 51 2783
mp 2183 2784 2004
mp 1404 2776 2785
spec 2752 1 2786
mp 1957 2787 2004
subst 109 5 51 2751 2788
mp 970 2004 2789
intro 2790
mp 2184 2620 2791
intro 2792
dne 2793
intro 2794
intro 2795
gen 2796
gen 2797
intro 2798
gen 2799
gen 2800
mp 1964 2182 2801
intro 2802
= 174 640
imp 2804 89
all 2805
imp 2806 89
imp 2807 1891
all 2808
all 2809
s 376
* 2811 5
s 2812
= 237 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 51
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 89
imp 2810 2827
imp 2828 89
imp 2829 89
imp 252 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 1921 2838
all 2839
imp 256 1891
all 2841
all 2842
imp 2843 296
imp 2844 89
imp 2845 89
imp 252 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
ind 1921
spec 307 51 2004
mp 2854 2855 2856
imp 870 1891
all 2858
all 2859
imp 2860 986
imp 2861 89
imp 2862 89
imp 252 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
* 51 51
spec 56 51 2004
imp 760 1891
all 2874
all 2875
imp 2876 854
imp 2877 89
imp 2878 89
imp 252 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
* 117 51
s 2888
+ 2889 1
= 2890 879
imp 2891 89
all 2892
imp 2893 89
+ 884 2888
= 17 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2894 2900
imp 2901 89
imp 2902 89
imp 2860 2903
imp 2904 89
imp 2905 89
imp 252 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2887 2914
all 2915
spec 907 51 2004
spec 2916 1 2917
spec 2915 51 2918
mp 1921 2919 2004
subst 2871 2872 51 2873 2920
intro 2921
gen 2922
mp 2840 2857 2923
mp 1922 2803 2924
intro 2925
= 5 17
imp 1269 2327
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 1377 1278
imp 1238 2933
imp 2934 89
imp 2932 2935
imp 2936 89
imp 2937 89
imp 2325 2938
imp 2939 89
imp 2940 89
imp 1678 2941
imp 2942 89
= 1 117
imp 1405 2944
imp 2943 2945
imp 1405 2745
imp 1599 2947
all 2948
imp 2454 1833
all 2950
all 2951
spec 1837 117 2004
spec 2952 17 2953
spec 2949 1 2954
spec 2946 5 2955
mp 1867 2956 2004
imp 2943 1678
imp 1599 1561
all 2959
imp 2454 2419
all 2961
all 2962
spec 1491 117 2004
spec 2963 17 2964
spec 2960 1 2965
spec 2958 5 2966
mp 1867 2967 2004
mp 1404 2968 2004
mp 196 2957 2969
mp 2927 2004 2970
intro 2971
gen 2972
mp 1869 2004 2973
intro 2974
dne 2975
intro 2976
gen 2977
intro 2978
gen 2979
gen 2980
mp 1875 2926 2981
intro 2982
= 237 743
imp 2984 89
all 2985
imp 2986 89
+ 748 51
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
imp 2995 89
imp 1968 2996
imp 2997 89
imp 2998 89
imp 252 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 1531 1800
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 1813
imp 3013 89
imp 3014 89
imp 1500 3015
imp 3016 89
imp 3017 89
imp 1498 3018
imp 3019 89
imp 1368 2326
imp 3020 3021
all 3022
imp 2260 1223
imp 2350 1223
imp 1170 2278
all 3026
all 3027
imp 3028 1357
imp 3029 89
imp 3030 89
imp 252 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 2384
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 2394 2307
imp 2301 3045
imp 3046 89
imp 3044 3047
imp 3048 89
imp 3049 89
imp 3025 3050
imp 3051 89
imp 3052 89
imp 3024 3053
imp 3054 89
imp 1576 1577
imp 3055 3056
all 3057
all 3058
imp 2348 1223
imp 1170 2368
all 3061
all 3062
imp 3063 1357
imp 3064 89
imp 3065 89
imp 252 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 1371
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 1377 2400
imp 2393 3080
imp 3081 89
imp 3079 3082
imp 3083 89
imp 3084 89
imp 1341 3085
imp 3086 89
imp 3087 89
imp 3060 3088
imp 3089 89
imp 2433 1270
imp 3090 3091
all 3092
all 3093
all 3094
spec 1399 117 2004
spec 3095 17 3096
spec 3059 5 3097
spec 3023 1 3098
spec 1395 51 3099
mp 1434 3100 2004
imp 588 1105
all 3102
all 3103
imp 3104 1910
imp 3105 89
imp 3106 89
imp 252 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
refl 5
law 3116
subst 1612 5 0 2004 3117
spec 307 117 2004
subst 3115 0 5 3118 3119
mp 3007 3101 3120
= 1 238
spec 56 1 2004
refl 55
law 3124
subst 3122 55 1 3123 3125
subst 109 55 17 3121 3126
intro 3127
intro 3128
gen 3129
gen 3130
gen 3131
gen 3132
mp 1838 2983 3133
intro 3134
imp 2350 1405
= 1048 589
imp 3137 89
imp 2433 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
= 2302 117
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 2394 3148
imp 2301 3149
imp 3150 89
imp 3143 3151
imp 3152 89
imp 3153 89
imp 3136 3154
imp 3155 89
imp 3156 89
imp 2419 3157
imp 3158 89
imp 2260 1499
imp 2350 1499
= 174 1239
imp 3162 89
all 3163
imp 3164 89
imp 3165 2278
all 3166
all 3167
s 767
* 3169 5
s 3170
= 742 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 117
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3168 3185
imp 3186 89
imp 3187 89
imp 252 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
= 64 589
imp 3197 89
imp 3196 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 2394 2443
imp 2301 3204
imp 3205 89
imp 3203 3206
imp 3207 89
imp 3208 89
imp 3161 3209
imp 3210 89
imp 3211 89
imp 3160 3212
imp 3213 89
imp 3214 1774
imp 3159 3215
= 589 0
imp 3217 1223
* 1 132
= 3219 596
imp 3220 89
imp 3074 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3217 89
= 2395 132
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3227 3232
imp 2393 3233
imp 3234 89
imp 3226 3235
imp 3236 89
imp 3237 89
imp 3218 3238
imp 3239 89
imp 3240 89
imp 3060 3241
imp 3242 89
imp 2348 1405
imp 3217 1405
imp 1001 2368
all 3246
all 3247
imp 3248 1036
imp 3249 89
imp 3250 89
imp 252 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
= 64 596
imp 3260 89
imp 3259 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
= 2395 5
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3227 3271
imp 2393 3272
imp 3273 89
imp 3266 3274
imp 3275 89
imp 3276 89
imp 3245 3277
imp 3278 89
imp 3279 89
imp 3244 3280
imp 3281 89
= 117 1
imp 3282 3283
imp 3243 3284
all 3285
imp 2459 1340
= 596 0
imp 3288 1340
imp 1282 2477
all 3290
all 3291
imp 3292 1302
imp 3293 89
imp 3294 89
imp 252 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
= 1048 767
imp 3304 89
imp 3303 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3288 89
= 2501 117
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3311 3316
imp 2500 3317
imp 3318 89
imp 3310 3319
imp 3320 89
imp 3321 89
imp 3289 3322
imp 3323 89
imp 3324 89
imp 3287 3325
imp 3326 89
imp 2459 1405
imp 3288 1405
imp 1001 2477
all 3330
all 3331
imp 3332 1036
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
= 64 767
imp 3344 89
imp 3343 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
= 2501 5
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3311 3355
imp 2500 3356
imp 3357 89
imp 3350 3358
imp 3359 89
imp 3360 89
imp 3329 3361
imp 3362 89
imp 3363 89
imp 3328 3364
imp 3365 89
imp 3366 1774
imp 3327 3367
all 3368
all 3369
+ 1239 1
= 3371 51
imp 3372 89
all 3373
imp 3374 89
imp 3375 1340
= 767 0
imp 3377 1340
v n15
* 5 3379
s 3380
+ 3381 1
= 3382 278
imp 3383 89
all 3384
imp 3385 89
+ 283 3380
= 132 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 271 3394
imp 1282 3395
all 3396
all 3397
imp 3398 1302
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
= 1048 800
imp 3410 89
imp 3409 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 237 1239
imp 3417 89
all 3418
imp 3419 89
imp 3377 89
* 1239 1
= 3422 117
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3421 3427
imp 3420 3428
imp 3429 89
imp 3416 3430
imp 3431 89
imp 3432 89
imp 3378 3433
imp 3434 89
imp 3435 89
imp 3376 3436
imp 3437 89
imp 3375 1405
imp 3377 1405
imp 1001 3395
all 3441
all 3442
imp 3443 1036
imp 3444 89
imp 3445 89
imp 252 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
= 64 800
imp 3455 89
imp 3454 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
= 3422 5
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3421 3466
imp 3420 3467
imp 3468 89
imp 3461 3469
imp 3470 89
imp 3471 89
imp 3440 3472
imp 3473 89
imp 3474 89
imp 3439 3475
imp 3476 89
imp 3477 1774
imp 3438 3478
all 3479
all 3480
all 3481
+ 1501 1
= 3483 51
imp 3484 89
all 3485
imp 3486 89
imp 3487 1340
v n16
* 5 3489
s 3490
+ 3491 1
= 3492 278
imp 3493 89
all 3494
imp 3495 89
+ 283 3490
= 132 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3496 3502
imp 3503 89
imp 271 3504
imp 1282 3505
all 3506
all 3507
imp 3508 1302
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
imp 3519 1533
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
= 237 1501
imp 3525 89
all 3526
imp 3527 89
* 1501 1
= 3529 117
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 1543 3534
imp 3528 3535
imp 3536 89
imp 3524 3537
imp 3538 89
imp 3539 89
imp 1500 3540
imp 3541 89
imp 3542 89
imp 3488 3543
imp 3544 89
imp 3487 1405
imp 1001 3505
all 3547
all 3548
imp 3549 1036
imp 3550 89
imp 3551 89
imp 252 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 1578
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
= 3529 5
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 1543 3570
imp 3528 3571
imp 3572 89
imp 3565 3573
imp 3574 89
imp 3575 89
imp 1562 3576
imp 3577 89
imp 3578 89
imp 3546 3579
imp 3580 89
imp 3581 1774
imp 3545 3582
all 3583
all 3584
all 3585
all 3586
spec 1781 272 2004
spec 3587 132 3588
spec 3482 1 3589
spec 3370 5 3590
spec 3286 117 3591
spec 3216 17 3592
mp 1821 3593 2004
mp 1560 3594 2004
mp 2927 2004 3595
intro 3596
gen 3597
mp 1823 2004 3598
intro 3599
dne 3600
intro 3601
gen 3602
intro 3603
gen 3604
gen 3605
gen 3606
gen 3607
mp 1832 3135 3608
intro 3609
imp 1531 89
all 3611
imp 2292 89
all 3613
imp 3614 89
spec 912 272 2004
spec 3615 117 3616
spec 203 1 2004
= 3219 589
imp 3619 89
imp 3196 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 2302 132
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 2394 3630
imp 2301 3631
imp 3632 89
imp 3625 3633
imp 3634 89
imp 3635 89
imp 3161 3636
imp 3637 89
imp 3638 89
imp 3160 3639
imp 3640 89
imp 2348 2350
imp 3217 2350
= 174 1501
imp 3644 89
all 3645
imp 3646 89
imp 3647 2368
all 3648
all 3649
s 800
* 3651 5
s 3652
= 742 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 117
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3650 3667
imp 3668 89
imp 3669 89
imp 252 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
* 1 272
= 3679 596
imp 3680 89
imp 3678 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
= 2395 272
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3227 3691
imp 2393 3692
imp 3693 89
imp 3686 3694
imp 3695 89
imp 3696 89
imp 3643 3697
imp 3698 89
imp 3699 89
imp 3642 3700
imp 3701 89
imp 3196 322
imp 3702 3703
imp 2459 3217
imp 3288 3217
= 174 2262
imp 3707 89
all 3708
imp 3709 89
imp 3710 2477
all 3711
all 3712
s 1239
* 3714 5
s 3715
= 742 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 117
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 3729 89
imp 3713 3730
imp 3731 89
imp 3732 89
imp 252 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
= 1369 767
imp 3742 89
imp 3741 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3311 2506
imp 2500 3749
imp 3750 89
imp 3748 3751
imp 3752 89
imp 3753 89
imp 3706 3754
imp 3755 89
imp 3756 89
imp 3705 3757
imp 3758 89
imp 3678 322
imp 3759 3760
all 3761
imp 3375 1223
imp 3377 1223
imp 1170 3395
all 3765
all 3766
imp 3767 1357
imp 3768 89
imp 3769 89
imp 252 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
= 1369 800
imp 3779 89
imp 3778 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
= 3422 17
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3421 3790
imp 3420 3791
imp 3792 89
imp 3785 3793
imp 3794 89
imp 3795 89
imp 3764 3796
imp 3797 89
imp 3798 89
imp 3763 3799
imp 3800 89
imp 3343 322
imp 3801 3802
all 3803
all 3804
imp 3487 1223
imp 1170 3505
all 3807
all 3808
imp 3809 1357
imp 3810 89
imp 3811 89
imp 252 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 1371
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
= 3529 17
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 1377 3830
imp 3528 3831
imp 3832 89
imp 3825 3833
imp 3834 89
imp 3835 89
imp 1341 3836
imp 3837 89
imp 3838 89
imp 3806 3839
imp 3840 89
imp 3454 322
imp 3841 3842
all 3843
all 3844
all 3845
spec 1772 589 2004
spec 3846 272 3847
spec 3805 132 3848
spec 3762 117 3849
spec 3704 1 3850
mp 3641 3851 2004
mp 1531 3852 2004
mp 322 2013 3853
mp 2009 3854 2032
intro 3855
mp 197 3618 3856
= 132 17
* 132 198
= 3859 225
* 272 198
* 117 198
= 3861 3862
= 272 117
imp 3863 3864
* 589 198
= 3866 226
= 589 5
imp 3867 3868
all 3869
spec 234 132 2004
spec 3870 17 3871
spec 3865 1 3872
= 1273 331
* 272 17
= 3875 1
* 5 132
* 17 272
= 3878 1
= 596 1
* 5 17
= 1 426
= 331 1048
spec 66 17 2004
spec 3883 5 3884
refl 69
law 3886
subst 3882 69 3881 3885 3887
* 17 117
= 1 3889
imp 3028 1189
imp 3891 89
imp 3892 89
imp 252 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 2348 1340
imp 3217 1340
imp 1282 2368
all 3904
all 3905
imp 3906 1302
imp 3907 89
imp 3908 89
imp 252 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
= 1048 596
imp 3918 89
imp 3917 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
= 2395 117
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3227 3929
imp 2393 3930
imp 3931 89
imp 3924 3932
imp 3933 89
imp 3934 89
imp 3903 3935
imp 3936 89
imp 3937 89
imp 3902 3938
imp 3939 89
imp 2459 1499
imp 3288 1499
imp 3165 2477
all 3943
all 3944
imp 3945 3185
imp 3946 89
imp 3947 89
imp 252 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
= 3219 767
imp 3957 89
imp 3956 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
= 2501 132
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3311 3968
imp 2500 3969
imp 3970 89
imp 3963 3971
imp 3972 89
imp 3973 89
imp 3942 3974
imp 3975 89
imp 3976 89
imp 3941 3977
imp 3978 89
imp 3917 3918
imp 3979 3980
imp 3375 2350
imp 3377 2350
imp 3647 3395
all 3984
all 3985
imp 3986 3667
imp 3987 89
imp 3988 89
imp 252 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 3780
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 3793
imp 4003 89
imp 4004 89
imp 3983 4005
imp 4006 89
imp 4007 89
imp 3982 4008
imp 4009 89
imp 3956 3344
imp 4010 4011
all 4012
= 800 0
imp 4014 1223
= 1369 1239
imp 4016 89
imp 3820 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4014 89
imp 4023 3830
imp 3528 4024
imp 4025 89
imp 4022 4026
imp 4027 89
imp 4028 89
imp 4015 4029
imp 4030 89
imp 4031 89
imp 3806 4032
imp 4033 89
imp 3454 3455
imp 4034 4035
all 4036
all 4037
+ 2262 1
= 4039 51
imp 4040 89
all 4041
imp 4042 89
imp 4043 1223
v n17
* 5 4045
s 4046
+ 4047 1
= 4048 278
imp 4049 89
all 4050
imp 4051 89
+ 283 4046
= 132 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 271 4060
imp 1170 4061
all 4062
all 4063
imp 4064 1357
imp 4065 89
imp 4066 89
imp 252 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 1371
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
= 237 2262
imp 4081 89
all 4082
imp 4083 89
* 2262 1
= 4085 17
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 1377 4090
imp 4084 4091
imp 4092 89
imp 4080 4093
imp 4094 89
imp 4095 89
imp 1341 4096
imp 4097 89
imp 4098 89
imp 4044 4099
imp 4100 89
imp 3560 1270
imp 4101 4102
all 4103
all 4104
all 4105
spec 1399 596 2004
spec 4106 589 4107
spec 4038 117 4108
spec 4013 17 4109
spec 3981 5 4110
mp 3940 4111 2004
imp 588 2368
all 4113
all 4114
= 2071 1896
imp 4116 89
all 4117
imp 4118 89
+ 1901 272
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
imp 4115 4128
imp 4129 89
imp 4130 89
imp 252 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
* 1 589
= 4140 767
imp 4141 89
imp 3741 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
= 2501 589
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 3311 4152
imp 2500 4153
imp 4154 89
imp 4147 4155
imp 4156 89
imp 4157 89
imp 3706 4158
imp 4159 89
imp 4160 89
imp 3705 4161
imp 4162 89
imp 3956 3345
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 3358
imp 4169 89
imp 4170 89
imp 3942 4171
imp 4172 89
imp 4173 89
imp 3941 4174
imp 4175 89
= 589 132
imp 4176 4177
imp 4163 4178
imp 3375 3288
imp 3377 3288
= 174 2352
imp 4182 89
all 4183
imp 4184 89
imp 4185 3395
all 4186
all 4187
s 1501
* 4189 5
s 4190
= 742 4191
imp 4192 89
all 4193
imp 4194 89
* 1 4191
+ 4196 117
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4195 4202
imp 4203 89
imp 4204 89
imp 4188 4205
imp 4206 89
imp 4207 89
imp 252 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
* 1 596
= 4217 800
imp 4218 89
imp 4216 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
= 3422 596
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 3421 4229
imp 3420 4230
imp 4231 89
imp 4224 4232
imp 4233 89
imp 4234 89
imp 4181 4235
imp 4236 89
imp 4237 89
imp 4180 4238
imp 4239 89
= 596 5
imp 3477 4241
imp 4240 4242
all 4243
imp 3487 3377
imp 4014 3377
= 174 2461
imp 4247 89
all 4248
imp 4249 89
imp 4250 3505
all 4251
all 4252
s 2262
* 4254 5
s 4255
= 742 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 117
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
imp 4269 89
imp 4253 4270
imp 4271 89
imp 4272 89
imp 252 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
= 1048 1239
imp 4282 89
imp 4281 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4023 3534
imp 3528 4289
imp 4290 89
imp 4288 4291
imp 4292 89
imp 4293 89
imp 4246 4294
imp 4295 89
imp 4296 89
imp 4245 4297
imp 4298 89
imp 4014 1405
= 64 1239
imp 4301 89
imp 3560 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4023 3570
imp 3528 4308
imp 4309 89
imp 4307 4310
imp 4311 89
imp 4312 89
imp 4300 4313
imp 4314 89
imp 4315 89
imp 3546 4316
imp 4317 89
= 767 5
imp 4318 4319
imp 4299 4320
all 4321
all 4322
imp 4043 1340
= 1239 0
imp 4325 1340
imp 1282 4061
all 4327
all 4328
imp 4329 1302
imp 4330 89
imp 4331 89
imp 252 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
= 1048 1501
imp 4341 89
imp 4340 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4325 89
= 4085 117
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4348 4353
imp 4084 4354
imp 4355 89
imp 4347 4356
imp 4357 89
imp 4358 89
imp 4326 4359
imp 4360 89
imp 4361 89
imp 4324 4362
imp 4363 89
imp 4043 1405
imp 4325 1405
imp 1001 4061
all 4367
all 4368
imp 4369 1036
imp 4370 89
imp 4371 89
imp 252 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
= 64 1501
imp 4381 89
imp 4380 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
= 4085 5
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4348 4392
imp 4084 4393
imp 4394 89
imp 4387 4395
imp 4396 89
imp 4397 89
imp 4366 4398
imp 4399 89
imp 4400 89
imp 4365 4401
imp 4402 89
imp 4403 1600
imp 4364 4404
all 4405
all 4406
all 4407
+ 2352 1
= 4409 51
imp 4410 89
all 4411
imp 4412 89
imp 4413 1340
v n18
* 5 4415
s 4416
+ 4417 1
= 4418 278
imp 4419 89
all 4420
imp 4421 89
+ 283 4416
= 132 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
imp 271 4430
imp 1282 4431
all 4432
all 4433
imp 4434 1302
imp 4435 89
imp 4436 89
imp 252 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 1533
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
= 237 2352
imp 4451 89
all 4452
imp 4453 89
* 2352 1
= 4455 117
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 1543 4460
imp 4454 4461
imp 4462 89
imp 4450 4463
imp 4464 89
imp 4465 89
imp 1500 4466
imp 4467 89
imp 4468 89
imp 4414 4469
imp 4470 89
imp 4413 1405
imp 1001 4431
all 4473
all 4474
imp 4475 1036
imp 4476 89
imp 4477 89
imp 252 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 1578
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
= 4455 5
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 1543 4496
imp 4454 4497
imp 4498 89
imp 4491 4499
imp 4500 89
imp 4501 89
imp 1562 4502
imp 4503 89
imp 4504 89
imp 4472 4505
imp 4506 89
imp 4507 1600
imp 4471 4508
all 4509
all 4510
all 4511
all 4512
spec 1607 596 2004
spec 4513 589 4514
spec 4408 272 4515
spec 4323 132 4516
spec 4244 117 4517
spec 4179 17 4518
mp 3702 4519 2004
mp 3940 4520 2004
subst 4139 272 117 4521 2004
mp 3901 4112 4522
refl 3881
law 4524
subst 3890 3881 589 4523 4525
subst 3880 3881 69 3888 4526
= 639 3171
imp 4528 89
all 4529
imp 4530 89
+ 3176 132
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
imp 4539 89
imp 3168 4540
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
imp 3678 3680
imp 4163 4552
imp 4216 3780
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 3793
imp 4559 89
imp 4560 89
imp 4181 4561
imp 4562 89
imp 4563 89
imp 4180 4564
imp 4565 89
imp 3741 3344
imp 4566 4567
all 4568
spec 4038 272 4108
spec 4569 132 4570
spec 4553 5 4571
mp 3702 4572 2004
mp 4551 4573 2004
subst 3879 589 69 4527 4574
= 1273 3679
spec 66 132 2004
spec 4576 5 4577
subst 3876 3877 69 4575 4578
subst 3874 5 198 2004 4579
mp 3860 3873 4580
mp 3858 2004 4581
intro 4582
gen 4583
mp 201 3857 4584
intro 4585
dne 4586
mp 1600 2004 4587
intro 4588
gen 4589
mp 3612 3617 4590
intro 4591
dne 4592
intro 4593
intro 4594
gen 4595
gen 4596
gen 4597
gen 4598
gen 4599
gen 4600
mp 1782 3610 4601
intro 4602
imp 1368 322
imp 1798 322
all 4605
= 309 272
imp 4607 89
all 4608
imp 4609 89
spec 1623 132 2004
= 0 132
imp 4612 89
= 2 272
imp 4614 89
all 4615
imp 4616 89
spec 2596 132 2597
spec 102 132 2004
mp 4617 4618 4619
subst 196 0 132 2004 2602
mp 1499 2004 4621
intro 4622
mp 4613 4620 4623
mp 4610 4611 4624
spec 4606 17 4625
spec 4604 1 4626
mp 1214 4627 2004
mp 322 2004 4628
intro 4629
imp 256 1105
all 4631
all 4632
imp 4633 958
imp 4634 89
imp 4635 89
imp 252 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 256 1255
all 4645
all 4646
imp 4647 958
imp 4648 89
imp 4649 89
imp 252 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 970
spec 972 132 2004
spec 4659 1 4660
imp 588 1255
all 4662
all 4663
= 639 1896
imp 4665 89
all 4666
imp 4667 89
+ 1901 132
= 17 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
imp 4676 89
imp 4664 4677
imp 4678 89
imp 4679 89
imp 252 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 1531 1578
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 1591
imp 4694 89
imp 4695 89
imp 1500 4696
imp 4697 89
imp 4698 89
imp 1498 4699
imp 4700 89
imp 4701 1498
imp 2433 3198
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 3206
imp 4708 89
imp 4709 89
imp 3136 4710
imp 4711 89
imp 4712 89
imp 2419 4713
imp 4714 89
imp 4715 2419
all 4716
imp 3259 1408
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 1224 3271
imp 2393 4723
imp 4724 89
imp 4722 4725
imp 4726 89
imp 4727 89
imp 1407 4728
imp 4729 89
imp 4730 89
imp 3244 4731
imp 4732 89
imp 4733 3244
all 4734
all 4735
spec 1491 132 2004
spec 4736 117 4737
spec 4717 17 4738
spec 4702 5 4739
mp 1393 4740 2004
= 8 51
imp 4742 89
all 4743
imp 4744 89
= 1 272
refl 132
law 4747
subst 4746 132 0 2004 4748
spec 102 51 2004
subst 4745 0 132 4749 4750
mp 1338 4741 4751
subst 4688 17 0 4752 2004
mp 4644 4661 4753
subst 1825 1 51 4754 2031
spec 313 0 2004
subst 322 51 1 4755 4756
mp 322 2004 4757
intro 4758
mp 1543 4630 4759
intro 4760
dne 4761
intro 4762
intro 4763
gen 4764
gen 4765
gen 4766
gen 4767
gen 4768
mp 1773 4603 4769
intro 4770
imp 1214 2327
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 1377 1423
imp 1417 4777
imp 4778 89
imp 4776 4779
imp 4780 89
imp 4781 89
imp 2325 4782
imp 4783 89
imp 4784 89
imp 1406 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 970
imp 2095 4791
imp 1697 970
imp 2131 4793
all 4794
imp 1576 1408
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 1224 1588
imp 1542 4801
imp 4802 89
imp 4800 4803
imp 4804 89
imp 4805 89
imp 1407 4806
imp 4807 89
imp 4808 89
imp 1561 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 1612
imp 2144 4815
all 4816
all 4817
imp 1470 4818
spec 1703 5 2004
spec 4819 51 4820
mp 1677 4821 2004
spec 4795 5 4822
spec 4792 1 4823
mp 2067 4824 2174
mp 1762 4825 2004
intro 4826
gen 4827
intro 4828
gen 4829
mp 1766 4771 4830
intro 4831
imp 2043 1727
imp 4833 89
imp 4834 89
imp 252 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
* 117 132
s 4844
+ 4845 1
= 4846 1713
imp 4847 89
all 4848
imp 4849 89
+ 1718 4844
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4858 89
imp 2043 4859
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
imp 969 4870
spec 907 1 2004
spec 906 0 4872
spec 4871 51 4873
spec 307 1 2004
mp 307 4874 4875
subst 4843 55 1 3123 4876
gen 4877
mp 1739 4832 4878
intro 4879
imp 2343 89
all 4881
imp 4882 89
imp 4883 2944
imp 2433 1578
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 1543 2443
imp 2301 4890
imp 4891 89
imp 4889 4892
imp 4893 89
imp 4894 89
imp 1562 4895
imp 4896 89
imp 4897 89
imp 2419 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 2745
all 4904
imp 2255 4905
imp 3259 3198
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 2394 3271
imp 2393 4912
imp 4913 89
imp 4911 4914
imp 4915 89
imp 4916 89
imp 3136 4917
imp 4918 89
imp 4919 89
imp 3244 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 1612
all 4926
imp 2343 4927
all 4928
imp 3343 1578
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 1543 3355
imp 2500 4935
imp 4936 89
imp 4934 4937
imp 4938 89
imp 4939 89
imp 1562 4940
imp 4941 89
imp 4942 89
imp 3328 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 1612
all 4949
imp 2454 4950
all 4951
all 4952
spec 1618 117 2004
spec 4953 5 4954
spec 4929 17 4955
spec 4906 51 4956
mp 1417 2580 2004
mp 1083 4958 2004
mp 2240 4957 4959
spec 4884 1 4960
mp 1697 4961 2004
intro 4962
intro 4963
gen 4964
gen 4965
intro 4966
gen 4967
gen 4968
mp 1704 4880 4969
intro 4970
= 237 51
imp 4972 89
all 4973
imp 4974 89
spec 186 51 2004
imp 712 1743
imp 1417 4977
imp 113 1743
imp 1677 4979
all 4980
spec 130 236 2004
spec 4981 17 4982
spec 4978 51 4983
mp 1470 4984 2004
mp 1456 4985 2004
mp 4975 4976 4986
intro 4987
dne 4988
intro 4989
mp 1457 2004 4990
imp 1047 322
imp 1119 322
all 4993
spec 1623 17 2004
spec 2019 17 2024
mp 2017 4996 2026
mp 1470 4997 2004
mp 570 4995 4998
spec 4994 5 4999
spec 4992 1 5000
mp 865 5001 2004
mp 322 2013 5002
mp 2009 5003 2032
intro 5004
mp 196 5005 2004
intro 5006
dne 5007
intro 5008
mp 1645 2004 5009
imp 53 89
imp 865 5011
imp 5012 89
spec 1650 1 2004
mp 865 2004 2004
spec 53 1 2004
mp 53 5015 5016
intro 5017
mp 5013 5014 5018
intro 5019
mp 1652 2004 5020
= 17 51
= 51 17
imp 1743 2584
spec 194 51 2004
spec 5024 17 5025
mp 1470 5026 2004
refl 17
law 5028
subst 2944 17 51 2004 5029
mp 5023 5027 5030
intro 5031
spec 1643 17 2004
mp 1656 5033 2004
mp 5022 5032 5034
intro 5035
intro 5036
intro 5037
mp 1659 5021 5038
intro 5039
mp 1662 5010 5040
intro 5041
mp 1665 4991 5042
intro 5043
intro 5044
intro 5045
gen 5046
gen 5047
gen 5048
mp 1673 4971 5049
intro 5050
spec 1637 1 2004
spec 1636 51 5052
mp 1642 5053 2004
spec 92 1 2004
mp 92 5054 5055
intro 5056
gen 5057
mp 1644 5051 5058
intro 5059
imp 357 1774
imp 126 5061
spec 219 5 2004
spec 5062 1 5063
imp 197 126
imp 921 5065
spec 1627 5 2004
spec 5066 1 5067
mp 917 5068 2004
mp 197 5069 2004
mp 113 5064 5070
spec 1627 1 2004
spec 1626 5 5072
mp 361 5073 2004
mp 1923 5074 2004
mp 209 5071 5075
mp 109 2004 5076
intro 5077
subst 109 0 5 3118 2004
intro 5079
= 48 17
imp 5081 89
all 5082
imp 5083 89
spec 1633 5 2004
subst 493 1 0 2004 2004
mp 5084 5085 5086
mp 1405 5080 5087
subst 1825 1 5 5088 2031
mp 109 2004 5089
intro 5090
mp 197 5078 5091
intro 5092
dne 5093
mp 109 2004 5094
intro 5095
subst 1774 0 1 2032 2004
intro 5097
spec 1633 1 2004
subst 361 5 0 2004 2004
mp 1632 5099 5100
mp 196 5098 5101
mp 109 2004 5102
intro 5103
mp 1923 5096 5104
intro 5105
dne 5106
intro 5107
intro 5108
gen 5109
gen 5110
mp 1638 5060 5111
intro 5112
spec 49 1 2004
* 0 5
= 1 5115
refl 48
law 5117
subst 5116 48 5 2004 5118
subst 1774 48 0 5114 5119
mp 1405 2004 5120
intro 5121
gen 5122
mp 1631 2004 5123
intro 5124
dne 5125
intro 5126
gen 5127
mp 1634 5113 5128
intro 5129
+ 153 1
= 5131 17
imp 5132 89
all 5133
imp 5134 89
= 118 153
imp 5136 89
all 5137
imp 5138 89
= 133 151
imp 5140 89
all 5141
imp 5142 89
= 152 5
imp 5144 89
all 5145
imp 5146 89
imp 5147 712
imp 5143 5148
= 1334 17
imp 5150 89
all 5151
imp 5152 89
imp 113 2781
imp 5153 5154
all 5155
spec 130 17 2004
spec 5156 70 5157
spec 5149 5 5158
* 132 5
= 133 5160
imp 5161 89
all 5162
imp 5163 89
imp 322 5164
spec 352 17 2004
spec 5165 1 5166
spec 2596 1 2597
spec 102 1 2004
mp 102 5168 5169
subst 196 0 1 2004 2602
mp 196 2004 5171
intro 5172
mp 2010 5170 5173
mp 322 5167 5174
mp 5139 5159 5175
= 153 1
imp 5177 5147
spec 115 70 2004
spec 5178 5 5179
mp 914 5180 2004
mp 5135 5176 5181
intro 5182
* 17 0
mul0 17
law 5185
= 153 331
refl 70
law 5188
subst 5187 1 0 2004 5189
subst 5177 5184 0 5186 5190
= 1 153
subst 5192 70 5 2004 5189
subst 1774 70 0 5191 5193
mp 1405 2004 5194
intro 5195
mp 197 5183 5196
mp 122 2004 5197
intro 5198
gen 5199
mp 916 2004 5200
intro 5201
dne 5202
intro 5203
intro 5204
gen 5205
gen 5206
mp 1628 5130 5207
intro 5208
imp 997 322
all 5210
imp 1621 5211
all 5212
imp 969 322
all 5214
ind 1621
imp 256 850
all 5217
all 5218
imp 5219 958
imp 5220 89
imp 5221 89
imp 252 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 970
spec 972 5 2004
spec 5231 1 5232
mp 969 5233 2004
subst 1825 1 51 5234 2031
spec 97 51 2004
subst 322 51 1 5235 5236
intro 5237
gen 5238
mp 5215 5216 5239
= 174 1286
imp 5241 89
all 5242
imp 5243 89
imp 5244 1017
all 5245
all 5246
s 640
* 5248 5
s 5249
= 742 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 117
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
imp 5263 89
imp 5247 5264
imp 5265 89
imp 5266 89
imp 252 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
= 5 3219
imp 5276 89
imp 2217 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5275 5282
imp 870 1105
all 5284
all 5285
imp 5286 986
imp 5287 89
imp 5288 89
imp 252 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
= 5 3679
imp 5298 89
imp 1269 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5297 5304
all 5305
spec 1058 17 2004
spec 5306 5 5307
spec 5283 1 5308
mp 997 5309 2004
mp 1049 2004 2004
intro 5311
intro 5312
mp 1051 2004 5313
intro 5314
dne 5315
subst 1612 5 1048 5316 3117
spec 329 1 2004
spec 328 117 5318
imp 2217 322
spec 5320 1 2004
mp 1047 2004 2004
intro 5322
intro 5323
mp 1051 2004 5324
intro 5325
dne 5326
mp 1047 5321 5327
mp 322 5319 5328
mp 437 5329 2004
subst 322 1048 5 5317 5330
mp 318 2004 5331
intro 5332
gen 5333
mp 1054 5310 5334
intro 5335
dne 5336
intro 5337
gen 5338
intro 5339
gen 5340
mp 5213 5240 5341
intro 5342
gen 5343
mp 1624 5209 5344
intro 5345
= 5 117
= 17 132
imp 3214 5348
imp 3055 5349
imp 3282 1600
imp 3940 5351
all 5352
imp 3956 3305
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 3319
imp 5359 89
imp 5360 89
imp 3942 5361
imp 5362 89
imp 5363 89
imp 3941 5364
imp 5365 89
= 132 5
imp 3366 5367
imp 5366 5368
all 5369
all 5370
imp 3477 1600
imp 3438 5372
all 5373
all 5374
all 5375
imp 3581 1600
imp 3545 5377
all 5378
all 5379
all 5380
all 5381
spec 1607 272 2004
spec 5382 132 5383
spec 5376 5 5384
spec 5371 1 5385
spec 5353 117 5386
spec 5350 17 5387
mp 1599 5388 2004
mp 1560 5389 2004
mp 5347 2004 5390
intro 5391
gen 5392
mp 1610 2004 5393
intro 5394
dne 5395
intro 5396
gen 5397
intro 5398
gen 5399
gen 5400
gen 5401
gen 5402
mp 1619 5346 5403
intro 5404
imp 1497 89
= 25 132
imp 5407 89
all 5408
imp 5409 89
= 8 272
imp 5411 89
all 5412
imp 5413 89
imp 5414 2777
imp 2781 5415
spec 219 117 2004
spec 5416 5 5417
= 59 589
imp 5419 89
all 5420
imp 5421 89
imp 1531 5422
all 5423
imp 5424 1319
imp 1319 5424
imp 5426 89
imp 5425 5427
all 3056
imp 3039 3197
all 5430
= 59 596
imp 5432 89
all 5433
imp 5434 89
imp 3196 5435
all 5436
= 1334 117
imp 5438 89
all 5439
imp 5440 89
imp 5437 5441
imp 5441 5437
imp 5443 89
imp 5442 5444
imp 5445 89
imp 2443 5446
imp 5431 5447
imp 2394 5448
imp 2301 5449
imp 3259 3260
all 5451
= 59 767
imp 5453 89
all 5454
imp 5455 89
imp 3678 5456
all 5457
= 1493 17
imp 5459 89
all 5460
imp 5461 89
imp 5458 5462
imp 5462 5458
imp 5464 89
imp 5463 5465
imp 5466 89
imp 3271 5467
imp 5452 5468
imp 3227 5469
imp 2393 5470
all 5471
imp 3343 1270
all 5473
imp 3741 574
all 5475
= 2256 17
imp 5477 89
all 5478
imp 5479 89
imp 5476 5480
imp 5480 5476
imp 5482 89
imp 5481 5483
imp 5484 89
imp 3355 5485
imp 5474 5486
imp 1224 5487
imp 2500 5488
all 5489
all 5490
imp 3454 1270
all 5492
imp 3409 574
all 5494
imp 5495 1319
imp 1319 5495
imp 5497 89
imp 5496 5498
imp 5499 89
imp 3466 5500
imp 5493 5501
imp 1224 5502
imp 3420 5503
all 5504
all 5505
all 5506
spec 1332 272 2004
spec 5507 117 5508
spec 5491 132 5509
spec 5472 5 5510
spec 5450 1 5511
= 2256 5
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
= 7 596
imp 5518 89
all 5519
imp 5520 89
imp 5517 5521
spec 636 272 2004
spec 5522 51 5523
mp 5406 5524 2004
mp 1542 5512 5525
mp 1543 5526 2004
imp 3039 3198
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 3206
imp 5533 89
imp 5534 89
imp 3025 5535
imp 5536 89
imp 5537 89
imp 3024 5538
imp 5539 89
imp 5540 5431
imp 3282 5452
all 5542
imp 3343 1408
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 1224 3355
imp 2500 5549
imp 5550 89
imp 5548 5551
imp 5552 89
imp 5553 89
imp 1407 5554
imp 5555 89
imp 5556 89
imp 3328 5557
imp 5558 89
imp 5559 5474
all 5560
all 5561
spec 1439 272 2004
spec 5562 132 5563
spec 5543 5 5564
spec 5541 1 5565
mp 1599 5566 2004
mp 5429 5527 5567
imp 5540 3205
imp 3282 3273
all 5570
imp 5559 5550
all 5572
all 5573
spec 1444 272 2004
spec 5574 132 5575
spec 5571 5 5576
spec 5569 1 5577
mp 1599 5578 2004
mp 1542 5579 5525
mp 1543 5580 2004
mp 1588 5568 5581
mp 5425 2004 2004
intro 5583
intro 5584
mp 5428 5582 5585
intro 5586
dne 5587
imp 3214 5437
imp 3259 5456
all 5590
imp 3282 5591
all 5592
imp 3343 574
all 5594
imp 5559 5595
all 5596
all 5597
spec 1451 272 2004
spec 5598 132 5599
spec 5593 117 5600
spec 5589 17 5601
mp 1560 5602 2004
mp 5424 5588 5603
mp 1319 5418 5604
imp 1576 5422
all 5606
imp 5607 5410
imp 5410 5607
imp 5609 89
imp 5608 5610
imp 1531 1532
all 5612
imp 3196 3197
all 5614
imp 3039 5435
all 5616
= 118 272
imp 5618 89
all 5619
imp 5620 89
imp 5617 5621
imp 5621 5617
imp 5623 89
imp 5622 5624
imp 5625 89
imp 2443 5626
imp 5615 5627
imp 2394 5628
imp 2301 5629
imp 3917 5456
all 5631
imp 5632 1319
imp 1319 5632
imp 5634 89
imp 5633 5635
imp 5636 89
imp 3271 5637
imp 5452 5638
imp 3227 5639
imp 2393 5640
all 5641
imp 3956 574
all 5643
imp 5644 5153
imp 5153 5644
imp 5646 89
imp 5645 5647
imp 5648 89
imp 3355 5649
imp 5474 5650
imp 1224 5651
imp 2500 5652
all 5653
all 5654
spec 5507 5 5508
spec 5655 132 5656
spec 5642 117 5657
spec 5630 17 5658
mp 1542 5659 5525
mp 1543 5660 2004
imp 3214 5615
spec 5543 117 5564
spec 5662 17 5663
mp 1560 5664 2004
mp 5613 5661 5665
imp 3214 3205
spec 5571 117 5576
spec 5667 17 5668
mp 1560 5669 2004
mp 1542 5670 5525
mp 1543 5671 2004
mp 1549 5666 5672
mp 5608 2004 2004
intro 5674
intro 5675
mp 5611 5673 5676
intro 5677
dne 5678
imp 5540 5617
spec 5593 5 5600
spec 5680 1 5681
mp 1599 5682 2004
mp 5607 5679 5683
mp 5410 5605 5684
mp 1600 2004 5685
intro 5686
imp 1576 1461
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 1471 1588
imp 1542 5693
imp 5694 89
imp 5692 5695
imp 5696 89
imp 5697 89
imp 1459 5698
imp 5699 89
imp 5700 89
imp 1561 5701
imp 5702 89
imp 1458 1223
imp 3039 1461
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 1471 2443
imp 2301 5710
imp 5711 89
imp 5709 5712
imp 5713 89
imp 5714 89
imp 5704 5715
imp 5716 89
imp 5717 89
imp 3024 5718
imp 5719 89
imp 5720 1223
imp 3259 1461
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 1471 3271
imp 2393 5727
imp 5728 89
imp 5726 5729
imp 5730 89
imp 5731 89
imp 1459 5732
imp 5733 89
imp 5734 89
imp 3244 5735
imp 5736 89
imp 5737 1405
all 5738
spec 1486 272 2004
spec 5739 5 5740
spec 5721 1 5741
imp 196 1223
= 1369 5
imp 5744 89
imp 3039 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 197 2307
imp 2301 5751
imp 5752 89
imp 5750 5753
imp 5754 89
imp 5755 89
imp 5743 5756
imp 5757 89
imp 5758 89
imp 3024 5759
imp 5760 89
subst 5761 132 0 2004 2004
mp 5703 5742 5762
subst 1612 5 0 5763 3117
imp 1458 1340
= 1048 0
imp 5766 89
imp 1531 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 1471 1549
imp 1542 5773
imp 5774 89
imp 5772 5775
imp 5776 89
imp 5777 89
imp 5765 5778
imp 5779 89
imp 5780 89
imp 1498 5781
imp 5782 89
imp 1458 1499
imp 3196 1461
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 5712
imp 5790 89
imp 5791 89
imp 5784 5792
imp 5793 89
imp 5794 89
imp 3160 5795
imp 5796 89
imp 5797 1499
spec 5739 117 5740
spec 5798 17 5799
imp 196 1499
= 3219 5
imp 5802 89
imp 3196 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 197 3630
imp 2301 5809
imp 5810 89
imp 5808 5811
imp 5812 89
imp 5813 89
imp 5801 5814
imp 5815 89
imp 5816 89
imp 3160 5817
imp 5818 89
subst 5819 132 0 2004 2004
mp 5783 5800 5820
subst 2777 0 5 5764 5821
mp 1600 2004 5822
intro 5823
mp 1543 5687 5824
intro 5825
dne 5826
mp 1600 2004 5827
intro 5828
imp 5540 3024
imp 3282 3244
all 5831
imp 5559 3328
all 5833
all 5834
spec 1491 272 2004
spec 5835 132 5836
spec 5832 5 5837
spec 5830 1 5838
mp 1599 5839 2004
mp 1497 5840 2004
subst 1612 5 0 5841 3117
imp 3214 3160
spec 5832 117 5837
spec 5843 17 5844
mp 1560 5845 2004
mp 1497 5846 2004
subst 2777 0 5 5842 5847
mp 1600 2004 5848
intro 5849
mp 5406 5829 5850
intro 5851
dne 5852
intro 5853
intro 5854
gen 5855
gen 5856
gen 5857
gen 5858
gen 5859
gen 5860
mp 1608 5405 5861
intro 5862
mp 1404 2004 2004
intro 5864
mp 1425 2004 2004
intro 5866
intro 5867
mp 1427 2004 5868
intro 5869
dne 5870
mp 1425 5865 5871
intro 5872
mp 1413 2004 2004
intro 5874
intro 5875
mp 1427 2004 5876
intro 5877
dne 5878
mp 1413 5873 5879
intro 5880
mp 1428 2004 2004
intro 5882
intro 5883
mp 1430 2004 5884
intro 5885
dne 5886
mp 1428 5881 5887
intro 5888
mp 1407 2004 2004
intro 5890
intro 5891
mp 1430 2004 5892
intro 5893
dne 5894
mp 1407 5889 5895
intro 5896
mp 1431 2004 2004
intro 5898
intro 5899
mp 1433 2004 5900
intro 5901
dne 5902
mp 1431 5897 5903
intro 5904
mp 1406 2004 2004
intro 5906
intro 5907
mp 1433 2004 5908
intro 5909
dne 5910
mp 1406 5905 5911
intro 5912
mp 1434 5913 2004
intro 5914
intro 5915
gen 5916
gen 5917
gen 5918
gen 5919
mp 1492 5863 5920
intro 5921
mp 1458 2004 2602
intro 5923
mp 1474 2004 2004
intro 5925
intro 5926
mp 1476 2004 5927
intro 5928
dne 5929
mp 1474 5924 5930
intro 5931
mp 1466 2004 2004
intro 5933
intro 5934
mp 1476 2004 5935
intro 5936
dne 5937
mp 1466 5932 5938
intro 5939
mp 1477 2004 2004
intro 5941
intro 5942
mp 1479 2004 5943
intro 5944
dne 5945
mp 1477 5940 5946
intro 5947
mp 1459 2004 2004
intro 5949
intro 5950
mp 1479 2004 5951
intro 5952
dne 5953
mp 1459 5948 5954
intro 5955
mp 1480 2004 2004
intro 5957
intro 5958
mp 1482 2004 5959
intro 5960
dne 5961
mp 1480 5956 5962
intro 5963
mp 1457 2004 2004
intro 5965
intro 5966
mp 1482 2004 5967
intro 5968
dne 5969
mp 1457 5964 5970
intro 5971
mp 1483 5972 2004
intro 5973
gen 5974
gen 5975
gen 5976
mp 1487 5922 5977
intro 5978
spec 572 5 2004
imp 1368 1370
imp 1560 5981
imp 3196 2384
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 3047
imp 5988 89
imp 5989 89
imp 3161 5990
imp 5991 89
imp 5992 89
imp 3160 5993
imp 5994 89
imp 1531 1577
imp 5995 5996
all 5997
= 1369 596
imp 5999 89
imp 3074 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 3227 2400
imp 2393 6006
imp 6007 89
imp 6005 6008
imp 6009 89
imp 6010 89
imp 3218 6011
imp 6012 89
imp 6013 89
imp 3060 6014
imp 6015 89
imp 2433 3197
imp 6016 6017
all 6018
all 6019
imp 2459 1223
imp 1170 2477
all 6022
all 6023
imp 6024 1357
imp 6025 89
imp 6026 89
imp 252 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 1371
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 1377 2506
imp 2500 6041
imp 6042 89
imp 6040 6043
imp 6044 89
imp 6045 89
imp 1341 6046
imp 6047 89
imp 6048 89
imp 6021 6049
imp 6050 89
imp 3259 1270
imp 6051 6052
all 6053
all 6054
all 6055
spec 1399 132 2004
spec 6056 117 6057
spec 6020 17 6058
spec 5998 5 6059
spec 5982 1 6060
mp 1393 6061 2004
mp 1214 6062 2004
mp 1270 5980 6063
intro 6064
intro 6065
gen 6066
intro 6067
gen 6068
gen 6069
gen 6070
gen 6071
mp 1452 5979 6072
intro 6073
mp 1417 2004 2004
mp 1224 6075 2004
intro 6076
mp 1425 6077 5871
intro 6078
mp 1413 6079 5879
intro 6080
mp 1428 6081 5887
intro 6082
mp 1407 6083 5895
intro 6084
mp 1431 6085 5903
intro 6086
mp 1406 6087 5911
intro 6088
mp 1434 6089 2004
intro 6090
intro 6091
intro 6092
gen 6093
gen 6094
gen 6095
gen 6096
mp 1445 6074 6097
intro 6098
intro 6063
gen 6100
intro 6101
gen 6102
gen 6103
gen 6104
gen 6105
mp 1440 6099 6106
intro 6107
= 3881 132
imp 1344 1189
imp 6110 89
imp 6111 89
imp 252 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 1520 2683
imp 6121 89
imp 6122 89
imp 252 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 1531 109
imp 6131 6132
imp 3196 109
imp 4551 6134
all 6135
imp 3248 1072
imp 6137 89
imp 6138 89
imp 252 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 3259 109
imp 6147 6148
all 6149
all 6150
spec 1088 272 2004
spec 6151 117 6152
spec 6136 1 6153
spec 6133 5 6154
mp 1368 6155 2004
mp 6120 6156 2004
subst 1532 1 5 6157 2004
intro 6158
mp 1370 2004 2004
intro 6160
intro 6161
mp 1372 2004 6162
intro 6163
dne 6164
mp 1370 6159 6165
intro 6166
mp 1368 2004 2004
intro 6168
intro 6169
mp 1372 2004 6170
intro 6171
dne 6172
mp 1368 6167 6173
intro 6174
mp 1373 6175 2004
mp 6109 2004 6176
intro 6177
gen 6178
mp 1375 2004 6179
intro 6180
dne 6181
intro 6182
mp 1384 2004 2004
intro 6184
intro 6185
mp 1386 2004 6186
intro 6187
dne 6188
mp 1384 6183 6189
intro 6190
mp 1376 2004 2004
intro 6192
intro 6193
mp 1386 2004 6194
intro 6195
dne 6196
mp 1376 6191 6197
intro 6198
mp 1387 2004 2004
intro 6200
intro 6201
mp 1389 2004 6202
intro 6203
dne 6204
mp 1387 6199 6205
intro 6206
mp 1341 2004 2004
intro 6208
intro 6209
mp 1389 2004 6210
intro 6211
dne 6212
mp 1341 6207 6213
intro 6214
mp 1390 2004 2004
intro 6216
intro 6217
mp 1392 2004 6218
intro 6219
dne 6220
mp 1390 6215 6221
intro 6222
mp 1339 2004 2004
intro 6224
intro 6225
mp 1392 2004 6226
intro 6227
dne 6228
mp 1339 6223 6229
intro 6230
mp 1393 6231 2004
intro 6232
intro 6233
gen 6234
gen 6235
gen 6236
gen 6237
gen 6238
mp 1400 6108 6239
intro 6240
imp 1269 89
all 6242
imp 1798 89
all 6244
imp 6245 89
spec 912 132 2004
spec 6246 5 6247
imp 3165 1517
all 6249
all 6250
imp 6251 3185
imp 6252 89
imp 6253 89
imp 252 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
spec 3615 132 3616
* 17 596
* 6266 1
= 6267 272
imp 6268 89
all 6269
imp 6270 89
= 6267 3889
imp 6272 89
all 6273
imp 6274 89
* 117 767
* 6276 1
= 6277 153
imp 6278 89
all 6279
imp 6280 89
imp 6281 3270
imp 1224 6282
* 151 1
= 6284 5160
imp 6285 89
all 6286
imp 6287 89
imp 6288 917
imp 1377 6289
all 6290
spec 1233 5 2004
spec 6291 589 6292
spec 6283 17 6293
= 272 1
spec 49 17 2004
subst 5766 0 5 3118 6296
subst 3890 3881 132 2004 4525
subst 6295 3881 0 6297 6298
mp 1499 2004 6299
intro 6300
mp 1923 6294 6301
= 6277 5
imp 6303 89
all 6304
imp 6305 89
subst 6306 132 3881 6298 2004
mp 6275 6302 6307
mp 3147 2004 6308
intro 6309
= 6267 5
imp 6311 89
all 6312
imp 6313 89
= 6277 17
imp 6315 89
all 6316
imp 6317 89
imp 917 6306
imp 6318 6319
* 132 800
* 6321 1
= 6322 17
imp 6323 89
all 6324
imp 6325 89
= 6322 5
imp 6327 89
all 6328
imp 6329 89
imp 917 6330
imp 6326 6331
all 6332
spec 925 927 2004
spec 6333 1 6334
spec 6320 132 6335
= 174 3169
imp 6337 89
all 6338
imp 6339 89
imp 6340 1517
all 6341
all 6342
s 6321
+ 6344 1
s 866
* 6346 5
s 6347
= 6345 6348
imp 6349 89
all 6350
imp 6351 89
* 1 6348
+ 6353 6321
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6352 6359
imp 6360 89
imp 6361 89
imp 6343 6362
imp 6363 89
imp 6364 89
imp 252 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
= 639 589
imp 6374 89
all 6375
imp 6376 89
= 2071 596
imp 6378 89
all 6379
imp 6380 89
= 174 3651
imp 6382 89
all 6383
imp 6384 89
imp 6385 2278
all 6386
all 6387
* 272 1239
s 6389
+ 6390 1
s 1286
* 6392 5
s 6393
= 6391 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 6389
= 17 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 6407 89
imp 6388 6408
imp 6409 89
imp 6410 89
imp 252 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 3647 2278
all 6420
all 6421
imp 6422 3667
imp 6423 89
imp 6424 89
imp 252 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 6306
imp 6419 6434
imp 6381 6435
+ 866 1
= 6437 767
imp 6438 89
all 6439
imp 6440 89
= 174 3714
imp 6442 89
all 6443
imp 6444 89
imp 6445 2368
all 6446
all 6447
s 3169
* 6449 5
s 6450
= 639 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 132
= 17 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
imp 6464 89
imp 6448 6465
imp 6466 89
imp 6467 89
imp 252 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 3710 2368
all 6477
all 6478
imp 6479 3730
imp 6480 89
imp 6481 89
imp 252 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 917
imp 6476 6491
imp 6441 6492
all 6493
+ 1286 1
= 6495 117
imp 6496 89
all 6497
imp 6498 89
= 174 4189
imp 6500 89
all 6501
imp 6502 89
imp 6503 2477
all 6504
all 6505
s 3651
* 6507 5
s 6508
= 639 6509
imp 6510 89
all 6511
imp 6512 89
* 1 6509
+ 6514 132
= 17 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6513 6520
imp 6521 89
imp 6522 89
imp 6506 6523
imp 6524 89
imp 6525 89
imp 252 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 3343 917
imp 6534 6535
imp 6499 6536
all 6537
all 6538
imp 3767 1189
imp 6540 89
imp 6541 89
imp 252 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 3454 917
imp 6550 6551
imp 137 6552
all 6553
all 6554
all 6555
spec 1221 589 2004
spec 6556 376 6557
spec 6539 272 6558
spec 6494 927 6559
spec 6436 1 6560
= 1493 132
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
spec 5522 117 5523
mp 6566 6567 2004
mp 6377 6561 6568
imp 1170 1517
all 6570
all 6571
imp 6572 1189
imp 6573 89
imp 6574 89
imp 252 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 1282 2278
all 6584
all 6585
imp 6586 1302
imp 6587 89
imp 6588 89
imp 252 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
* 117 1239
s 6598
+ 6599 1
= 6600 6394
imp 6601 89
all 6602
imp 6603 89
+ 6399 6598
= 17 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6604 6610
imp 6611 89
imp 6612 89
imp 6388 6613
imp 6614 89
imp 6615 89
imp 252 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6597 6624
imp 870 2368
all 6626
all 6627
* 117 1501
s 6629
+ 6630 1
= 6631 879
imp 6632 89
all 6633
imp 6634 89
+ 884 6629
= 17 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 89
imp 6628 6644
imp 6645 89
imp 6646 89
imp 252 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 2382 6655
all 6656
spec 907 589 2004
spec 6657 117 6658
spec 6625 5 6659
mp 6583 6660 2004
mp 6373 6569 6661
mp 6262 6662 2004
mp 6314 6336 6663
imp 6433 5422
spec 6665 1 2004
mp 6262 6666 2004
mp 445 6664 6667
mp 6271 6310 6668
intro 6669
imp 6597 1532
spec 6671 5 2004
mp 6583 6672 2004
mp 6109 6670 6673
mp 89 2004 6674
intro 6675
gen 6676
mp 6264 6265 6677
intro 6678
dne 6679
mp 89 2004 6680
intro 6681
gen 6682
mp 6243 6248 6683
intro 6684
dne 6685
intro 6686
dne 6687
intro 6688
mp 1320 2004 6689
imp 6572 1357
imp 6691 89
imp 6692 89
imp 252 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
spec 3615 17 3616
= 70 272
imp 6705 89
all 6706
imp 6707 89
imp 917 1422
imp 1855 6709
all 6710
spec 925 5 2004
spec 6711 1 6712
spec 923 132 6713
imp 6251 4540
imp 6715 89
imp 6716 89
imp 252 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
= 2256 272
imp 6726 89
all 6727
imp 6728 89
= 2071 3653
imp 6730 89
all 6731
imp 6732 89
+ 3658 272
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6733 6739
imp 6740 89
imp 6741 89
imp 6422 6742
imp 6743 89
imp 6744 89
imp 252 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6597 921
imp 6753 6754
imp 6729 6755
= 2344 589
imp 6757 89
all 6758
imp 6759 89
= 639 3716
imp 6761 89
all 6762
imp 6763 89
+ 3721 132
= 17 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
imp 6772 89
imp 6479 6773
imp 6774 89
imp 6775 89
imp 252 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 3165 2368
all 6785
all 6786
imp 6787 3185
imp 6788 89
imp 6789 89
imp 252 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 917
imp 6784 6799
imp 6760 6800
all 6801
= 2455 117
imp 6803 89
all 6804
imp 6805 89
imp 4185 2477
all 6807
all 6808
= 639 4191
imp 6810 89
all 6811
imp 6812 89
+ 4196 132
= 17 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6813 6819
imp 6820 89
imp 6821 89
imp 6809 6822
imp 6823 89
imp 6824 89
imp 252 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 6535
imp 6806 6834
all 6835
all 6836
spec 6556 272 6557
spec 6837 117 6838
spec 6802 5 6839
spec 6756 1 6840
mp 6565 6841 2004
mp 6725 6842 2004
mp 6701 6843 2004
mp 917 6714 6844
spec 443 17 2004
spec 6671 1 2004
mp 6701 6847 2004
mp 1370 6846 6848
intro 6849
mp 445 6845 6850
mp 6708 2004 6851
intro 6852
gen 6853
mp 6703 6704 6854
intro 6855
dne 6856
intro 6857
gen 6858
intro 6859
mp 1321 6690 6860
intro 6861
intro 6862
intro 6863
intro 6864
intro 6865
gen 6866
gen 6867
gen 6868
gen 6869
gen 6870
mp 1333 6241 6871
intro 6872
spec 333 1 2004
= 132 198
imp 6875 89
all 6876
spec 203 117 2004
mp 1377 6878 2004
= 153 17
* 153 198
= 6881 225
* 151 198
= 6883 3862
= 151 117
imp 6884 6885
* 1128 198
= 6887 226
= 1128 5
imp 6888 6889
all 6890
spec 234 153 2004
spec 6891 17 6892
spec 6886 1 6893
= 6284 331
* 151 272
= 6896 1
* 132 117
* 6898 5
* 17 132
* 272 132
* 6901 17
= 6902 1
spec 4576 17 4577
subst 6903 151 6900 6904 2004
* 5 4844
= 1 6902
* 4844 5
* 132 272
* 6909 17
= 6910 1
* 117 3877
* 132 3878
= 6913 1
* 5 117
* 6915 132
* 6900 1
* 17 1418
= 6917 6918
* 153 1
* 117 59
= 6920 6921
all 6922
spec 86 5 2004
spec 6923 117 6924
spec 6919 132 6925
* 153 132
= 6896 3679
= 1418 3219
spec 66 117 2004
spec 6929 5 6930
refl 6927
law 6932
subst 6928 153 6915 6931 6933
= 1 6896
* 132 70
= 6284 6936
* 272 5
* 6938 1
* 272 59
= 6939 6940
all 6941
spec 86 117 2004
spec 6942 5 6943
spec 6937 132 6944
subst 6935 6927 6912 6945 6933
subst 6914 6927 6916 6934 6946
subst 6914 6916 6906 6926 6947
* 117 5160
* 132 3875
= 6950 1418
refl 6949
law 6952
subst 6951 5160 3877 4578 6953
* 6909 1
* 132 1273
= 6955 6956
spec 6942 132 6943
spec 6957 5 6958
subst 6911 6949 6912 6954 6959
subst 6911 6912 6906 6948 6960
= 6902 1369
spec 4576 117 4577
refl 6899
law 6964
subst 6962 6898 4844 6963 6965
subst 6903 6908 6906 6961 6966
subst 6907 6899 6906 6967 6965
subst 6897 6916 6906 6926 6934
subst 6897 6906 6899 6968 6969
subst 6897 6899 6900 6905 6970
subst 6895 132 198 2004 6971
mp 6882 6894 6972
mp 6880 2004 6973
intro 6974
gen 6975
mp 6877 6879 6976
intro 6977
dne 6978
mp 914 6874 6979
intro 6980
mp 335 2004 6981
intro 6982
gen 6983
mp 1228 2004 6984
intro 6985
dne 6986
intro 6987
intro 6988
gen 6989
gen 6990
gen 6991
mp 1234 6873 6992
intro 6993
spec 3615 1 3616
= 1418 117
imp 6996 89
all 6997
imp 6998 89
= 2071 1288
imp 7000 89
all 7001
imp 7002 89
+ 1293 272
= 17 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
imp 7011 89
imp 1520 7012
imp 7013 89
imp 7014 89
imp 252 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
* 589 117
s 7024
+ 7025 1
= 7026 1288
imp 7027 89
all 7028
imp 7029 89
+ 1293 7024
= 17 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7030 7036
imp 7037 89
imp 7038 89
imp 1520 7039
imp 7040 89
imp 7041 89
imp 252 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
* 596 132
s 7051
+ 7052 1
= 7053 3171
imp 7054 89
all 7055
imp 7056 89
+ 3176 7051
= 17 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7057 7063
imp 7064 89
imp 7065 89
imp 3168 7066
imp 7067 89
imp 7068 89
imp 252 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
= 5160 1
imp 3196 7078
imp 7077 7079
= 639 3653
imp 7081 89
all 7082
imp 7083 89
+ 3658 132
= 17 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7084 7090
imp 7091 89
imp 7092 89
imp 3650 7093
imp 7094 89
imp 7095 89
imp 252 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 3678 109
imp 7104 7105
all 7106
imp 3332 1072
imp 7108 89
imp 7109 89
imp 252 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 3343 109
imp 7118 7119
all 7120
all 7121
spec 1088 589 2004
spec 7122 132 7123
spec 7107 331 7124
spec 7080 17 7125
imp 588 2278
all 7127
all 7128
= 7053 1896
imp 7130 89
all 7131
imp 7132 89
+ 1901 7051
= 17 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7133 7139
imp 7140 89
imp 7141 89
imp 7129 7142
imp 7143 89
imp 7144 89
imp 252 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
+ 1501 596
= 174 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 2278
all 7159
all 7160
* 596 117
s 7162
+ 7163 1
+ 800 272
s 7165
* 7166 5
s 7167
= 7164 7168
imp 7169 89
all 7170
imp 7171 89
* 1 7168
+ 7173 7162
= 17 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7172 7179
imp 7180 89
imp 7181 89
imp 7161 7182
imp 7183 89
imp 7184 89
imp 252 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 2433 7193
+ 2262 589
= 174 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 2368
all 7200
all 7201
* 767 117
s 7203
+ 7204 1
+ 1239 132
s 7206
* 7207 5
s 7208
= 7205 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 7203
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 7202 7223
imp 7224 89
imp 7225 89
imp 252 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 2382 7234
all 7235
= 6437 3171
imp 7237 89
all 7238
imp 7239 89
+ 3176 589
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 7248 89
imp 6251 7249
imp 7250 89
imp 7251 89
imp 252 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
+ 2352 589
= 174 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 2477
all 7266
all 7267
+ 1501 132
s 7269
* 7270 5
s 7271
= 1130 7272
imp 7273 89
all 7274
imp 7275 89
* 1 7272
+ 7277 1128
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7276 7283
imp 7284 89
imp 7285 89
imp 7268 7286
imp 7287 89
imp 7288 89
imp 252 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 2491 7297
all 7298
all 7299
imp 6433 7300
imp 760 3395
all 7302
all 7303
imp 7304 854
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
imp 1124 3395
all 7316
all 7317
imp 7318 1148
imp 7319 89
imp 7320 89
imp 252 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7315 7329
all 7330
all 7331
imp 2382 7332
all 7333
spec 1165 589 2004
spec 7334 272 7335
spec 7301 117 7336
mp 7260 7337 2004
spec 7236 5 7338
spec 7194 1 7339
mp 1798 7340 2004
subst 7153 552 132 2004 7341
mp 7050 7126 7342
mp 7023 7343 2004
= 331 331
= 1418 5160
imp 7346 89
spec 7347 1 2004
refl 331
law 7349
mp 7345 7348 7350
intro 7351
subst 1277 331 17 7344 7352
mp 6999 2004 7353
intro 7354
gen 7355
mp 6245 6995 7356
intro 7357
dne 7358
mp 335 2004 7359
intro 7360
gen 7361
mp 136 2004 7362
intro 7363
dne 7364
intro 7365
intro 7366
intro 7367
gen 7368
gen 7369
gen 7370
gen 7371
gen 7372
mp 1222 6994 7373
intro 7374
+ 767 866
= 174 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 1105
all 7381
all 7382
+ 589 638
s 7384
* 7385 5
s 7386
= 1130 7387
imp 7388 89
all 7389
imp 7390 89
* 1 7387
+ 7392 1128
= 17 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7391 7398
imp 7399 89
imp 7400 89
imp 7383 7401
imp 7402 89
imp 7403 89
imp 252 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 5297 7412
all 7413
imp 1161 7414
all 7415
imp 256 1017
all 7417
all 7418
imp 7419 958
imp 7420 89
imp 7421 89
imp 252 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
+ 596 0
= 174 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 1017
all 7436
all 7437
s 6898
+ 7439 1
+ 272 0
s 7441
* 7442 5
s 7443
= 7440 7444
imp 7445 89
all 7446
imp 7447 89
* 1 7444
+ 7449 6898
= 17 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7448 7455
imp 7456 89
imp 7457 89
imp 7438 7458
imp 7459 89
imp 7460 89
imp 252 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7430 7469
all 7470
ind 1161
+ 767 0
= 174 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 1105
all 7478
all 7479
+ 589 0
s 7481
* 7482 5
s 7483
= 742 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 117
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
imp 7497 89
imp 7480 7498
imp 7499 89
imp 7500 89
imp 252 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
= 1 69
= 70 17
imp 4644 970
spec 972 117 2004
spec 7512 1 7513
mp 7430 7514 2004
subst 1825 1 51 7515 2031
spec 53 5 2004
subst 7511 51 1 7516 7517
refl 59
law 7519
subst 7510 59 5 7518 7520
imp 3104 4128
imp 7522 89
imp 7523 89
imp 252 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
+ 17 0
+ 117 0
= 1 7534
add0 17
law 7536
refl 7533
law 7538
subst 7535 7533 17 7537 7539
subst 7532 17 7533 7540 2004
subst 7509 5 59 7521 7541
intro 7542
gen 7543
mp 7471 7472 7544
imp 5244 1255
all 7546
all 7547
imp 7548 5264
imp 7549 89
imp 7550 89
imp 252 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
= 5 4140
imp 7560 89
imp 6701 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7559 7566
imp 870 1517
all 7568
all 7569
imp 7570 986
imp 7571 89
imp 7572 89
imp 252 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
= 5 4217
imp 7582 89
imp 2433 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7581 7588
all 7589
spec 1058 132 2004
spec 7590 5 7591
spec 7567 1 7592
mp 5297 7593 2004
+ 800 1286
= 174 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 1255
all 7600
all 7601
* 589 132
s 7603
+ 7604 1
+ 596 640
s 7606
* 7607 5
s 7608
= 7605 7609
imp 7610 89
all 7611
imp 7612 89
* 1 7609
+ 7614 7603
= 17 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
imp 7622 89
imp 7602 7623
imp 7624 89
imp 7625 89
imp 252 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
+ 1239 3169
= 174 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 1517
all 7640
all 7641
s 7376
* 7643 5
s 7644
= 742 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 117
= 17 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
imp 7658 89
imp 7642 7659
imp 7660 89
imp 7661 89
imp 252 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
* 331 272
* 5160 589
= 7672 1
* 117 3679
* 132 927
= 7675 1418
subst 1612 5 3679 2004 3117
refl 7674
law 7678
subst 7676 3679 5 7677 7679
* 1 874
= 1 7675
= 7675 1
* 1048 272
* 3877 1
* 5 1418
= 7685 7686
spec 86 1 2004
spec 85 117 7688
spec 7687 272 7689
= 7672 4140
spec 6929 1 6930
refl 7671
law 7693
subst 7691 331 1048 7692 7694
= 1 7672
* 5160 1
* 132 59
= 7697 7698
spec 6942 1 6943
spec 7699 272 7700
subst 7696 7671 7674 7701 7694
subst 7683 7671 7684 7695 7702
subst 7683 7684 7681 7690 7703
subst 7682 7674 7681 7704 7679
subst 7673 7684 7681 7690 7695
subst 7673 7681 7674 7705 7706
subst 7673 7674 153 7680 7707
imp 588 1517
all 7709
all 7710
* 7051 800
s 7712
+ 7713 1
= 7714 1896
imp 7715 89
all 7716
imp 7717 89
+ 1901 7712
= 17 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7726 89
imp 7711 7727
imp 7728 89
imp 7729 89
imp 252 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
s 138
+ 132 173
+ 272 117
s 7741
= 7742 1
+ 17 132
+ 51 7744
+ 272 376
= 1 7746
= 7746 1
+ 51 17
+ 132 7749
+ 51 117
+ 272 7751
= 7752 1
+ 51 138
+ 51 7741
= 7755 309
+ 1 272
= 1334 7757
spec 15 132 2004
spec 7758 17 7759
refl 7754
law 7761
subst 7756 138 7744 7760 7762
+ 272 309
+ 51 1334
= 7764 7765
+ 589 8
+ 5 1493
= 7767 7768
all 7769
spec 34 132 2004
spec 7770 51 7771
spec 7766 17 7772
subst 7753 7754 7745 7763 7773
= 7746 1334
= 376 1
+ 17 51
+ 1 117
= 118 7778
spec 15 17 2004
spec 7779 51 7780
+ 117 51
= 1 7782
= 7782 1
s 7533
s 7534
= 7786 198
refl 7785
law 7788
subst 7787 7533 17 7537 7789
addS 17 0
law 7791
subst 7784 7785 173 7790 7792
refl 7777
law 7794
subst 7783 7777 173 7793 7795
subst 7776 7777 7749 7781 7796
refl 7740
law 7798
subst 7775 173 7749 7797 7799
subst 7748 7750 7745 7774 7800
subst 7747 7740 7745 7801 7799
+ 7744 51
+ 117 272
+ 7804 51
= 7805 1
+ 51 132
+ 17 7807
+ 117 309
+ 51 118
= 7809 7810
+ 132 8
+ 5 133
= 7812 7813
all 7814
spec 34 17 2004
spec 7815 51 7816
spec 7811 132 7817
+ 132 51
+ 17 7819
+ 272 51
+ 117 7821
= 7822 118
spec 7758 51 7759
refl 7820
law 7825
subst 7823 7819 7807 7824 7826
+ 7804 1
+ 117 1334
= 7828 7829
+ 132 5
+ 7831 1
= 7832 7812
all 7833
spec 23 17 2004
spec 7834 132 7835
spec 7830 51 7836
subst 7806 7820 7808 7827 7837
subst 7806 7808 7745 7818 7838
s 7744
= 1 7805
+ 7744 0
s 7842
+ 7804 0
s 7844
= 7845 198
add0 7744
law 7847
refl 7843
law 7849
subst 7846 7842 7744 7848 7850
addS 7744 0
law 7852
subst 7806 7843 7840 7851 7853
refl 7803
law 7855
subst 7841 7803 7840 7854 7856
= 7742 198
refl 7739
law 7859
subst 7858 138 7744 7760 7860
subst 7743 7840 7803 7857 7861
subst 7743 7803 7745 7839 7862
subst 7743 7745 7740 7802 7863
+ 800 596
= 174 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 1255
all 7870
all 7871
+ 596 272
s 7873
* 7874 5
s 7875
= 7026 7876
imp 7877 89
all 7878
imp 7879 89
* 1 7876
+ 7881 7024
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7880 7887
imp 7888 89
imp 7889 89
imp 7872 7890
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
+ 1239 767
= 174 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 1517
all 7907
all 7908
s 1120
* 7910 5
s 7911
= 742 7912
imp 7913 89
all 7914
imp 7915 89
* 1 7912
+ 7917 117
= 17 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7916 7923
imp 7924 89
imp 7925 89
imp 7909 7926
imp 7927 89
imp 7928 89
imp 252 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
s 7902
= 174 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 1517
all 7943
all 7944
* 117 800
s 7946
+ 7947 1
s 7910
* 7949 5
s 7950
= 7948 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 7946
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
imp 7964 89
imp 7945 7965
imp 7966 89
imp 7967 89
imp 252 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7937 7976
imp 870 2278
all 7978
all 7979
= 6600 879
imp 7981 89
all 7982
imp 7983 89
+ 884 6598
= 17 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7984 7990
imp 7991 89
imp 7992 89
imp 7980 7993
imp 7994 89
imp 7995 89
imp 252 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 2292 8004
all 8005
spec 907 272 2004
spec 8006 138 8007
spec 7977 331 8008
= 7164 7912
imp 8010 89
all 8011
imp 8012 89
+ 7917 7162
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 8021 89
imp 7909 8022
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
imp 6701 8033
spec 8034 1 2004
mp 1269 8035 2004
mp 7901 8009 8036
subst 7738 7739 7740 7864 8037
subst 7670 7671 153 7708 8038
intro 8039
mp 5298 2004 2004
intro 8041
intro 8042
mp 5300 2004 8043
intro 8044
dne 8045
mp 5298 8040 8046
intro 8047
mp 1269 2004 2004
intro 8049
intro 8050
mp 5300 2004 8051
intro 8052
dne 8053
mp 1269 8048 8054
intro 8055
mp 5301 8056 2004
mp 7634 2004 8057
intro 8058
gen 8059
mp 5303 7594 8060
intro 8061
dne 8062
intro 8063
gen 8064
intro 8065
gen 8066
mp 7416 7545 8067
intro 8068
gen 8069
gen 8070
gen 8071
mp 1166 7375 8072
intro 8073
= 639 5250
imp 8075 89
all 8076
imp 8077 89
+ 5255 132
= 17 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8078 8084
imp 8085 89
imp 8086 89
imp 5247 8087
imp 8088 89
imp 8089 89
imp 252 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 5275 109
imp 8098 8099
all 8100
all 8101
imp 1087 8102
all 8103
= 639 239
imp 8105 89
all 8106
imp 8107 89
+ 244 132
= 17 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8108 8114
imp 8115 89
imp 8116 89
imp 5219 8117
imp 8118 89
imp 8119 89
imp 252 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 5230 109
imp 8128 8129
all 8130
all 8131
ind 1087
imp 7430 970
spec 972 17 2004
spec 8134 1 8135
mp 5230 8136 2004
subst 1825 1 51 8137 2031
spec 8134 5 8135
mp 8128 8139 2004
subst 1774 51 1 8138 8140
intro 8141
intro 8142
gen 8143
gen 8144
mp 8132 8133 8145
= 17 3219
imp 8147 89
imp 2217 8148
imp 8149 89
imp 8150 89
all 8151
imp 6340 1105
all 8153
all 8154
= 742 6348
imp 8156 89
all 8157
imp 8158 89
+ 6353 117
= 17 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8159 8165
imp 8166 89
imp 8167 89
imp 8155 8168
imp 8169 89
imp 8170 89
imp 252 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 1313 5299
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8179 8184
imp 870 1255
all 8186
all 8187
imp 8188 986
imp 8189 89
imp 8190 89
imp 252 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 1576 7561
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8199 8204
all 8205
spec 1058 117 2004
spec 8206 17 8207
spec 8185 5 8208
mp 8098 8209 2004
= 17 3679
imp 8211 89
imp 1313 8212
imp 8213 89
imp 8214 89
all 8215
= 639 6348
imp 8217 89
all 8218
imp 8219 89
+ 6353 132
= 17 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8220 8226
imp 8227 89
imp 8228 89
imp 8155 8229
imp 8230 89
imp 8231 89
imp 252 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 6385 1255
all 8241
all 8242
= 742 6394
imp 8244 89
all 8245
imp 8246 89
+ 6399 117
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 89
imp 8243 8256
imp 8257 89
imp 8258 89
imp 252 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 6262 7561
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8267 8272
spec 7590 117 7591
spec 8273 5 8274
mp 8240 8275 2004
= 117 17
* 17 589
= 8278 1
mp 8211 2004 2004
intro 8280
intro 8281
mp 8213 2004 8282
intro 8283
dne 8284
subst 2944 17 3679 8285 5029
= 8278 4140
= 2071 3171
imp 8288 89
all 8289
imp 8290 89
+ 3176 272
= 17 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
imp 8299 89
imp 6251 8300
imp 8301 89
imp 8302 89
imp 252 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 6262 1774
imp 8311 8312
imp 6422 7093
imp 8314 89
imp 8315 89
imp 252 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 6433 109
imp 8324 8325
all 8326
spec 8327 5 2004
spec 8313 1 8328
= 117 273
imp 8330 89
imp 2694 8331
mp 2694 2004 2004
intro 8333
intro 8334
mp 8332 2004 8335
intro 8336
dne 8337
mp 2694 8329 8338
mp 1313 2004 2004
intro 8340
intro 8341
mp 8213 2004 8342
intro 8343
dne 8344
mp 1313 8339 8345
refl 273
law 8347
subst 8287 5 1 8346 8348
subst 8279 3679 17 8286 8349
mp 8330 2004 2004
intro 8351
intro 8352
mp 8332 2004 8353
intro 8354
dne 8355
subst 2777 273 17 8350 8356
mp 8277 2004 8357
intro 8358
gen 8359
mp 8216 8276 8360
intro 8361
dne 8362
mp 37 2004 8363
intro 8364
gen 8365
mp 8152 8210 8366
intro 8367
dne 8368
intro 8369
intro 8370
gen 8371
gen 8372
intro 8373
gen 8374
mp 8104 8146 8375
gen 8376
mp 1089 8074 8377
intro 8378
imp 8152 89
= 117 3679
imp 8381 89
imp 1313 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
* 640 17
s 8388
= 7 8389
imp 8390 89
all 8391
imp 8392 89
* 1 8389
+ 8394 5
= 117 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8393 8400
imp 8401 89
imp 8402 89
all 8403
= 272 264
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 262 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
all 8414
spec 413 5 2004
spec 8415 1 8416
spec 411 117 8417
= 132 4140
imp 8419 89
imp 6262 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
spec 8423 1 2004
= 132 245
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 243 8431
imp 8432 89
= 589 264
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 262 8438
imp 8439 89
= 589 1097
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 1096 8445
imp 8446 89
imp 8440 8447
imp 1170 8448
all 8449
all 8450
= 174 1175
imp 8452 89
all 8453
imp 8454 89
+ 1180 17
= 132 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8455 8461
imp 8462 89
imp 8463 89
imp 8451 8464
imp 8465 89
imp 8466 89
imp 8433 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
spec 1311 17 2004
* 51 17
s 8474
= 237 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 51
= 117 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
* 276 132
s 8489
= 1004 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 1002
= 272 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
imp 824 8503
imp 1001 8504
all 8505
all 8506
imp 8507 8403
imp 8508 89
imp 8509 89
imp 8488 8510
imp 8511 89
spec 8470 5 2004
mp 8488 2004 2004
= 742 3169
imp 8515 89
all 8516
imp 8517 89
= 7 461
imp 8519 89
all 8520
imp 8521 89
* 1 461
+ 8523 5
= 589 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
* 2811 272
s 8532
= 1092 8533
imp 8534 89
all 8535
imp 8536 89
* 1 8533
+ 8538 1090
= 589 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8537 8544
imp 8545 89
imp 8531 8546
imp 8518 8547
* 276 589
s 8549
= 1242 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 1240
= 596 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
imp 605 8563
imp 6385 8564
all 8565
spec 8566 5 2004
spec 8548 1 8567
= 2256 1286
imp 8569 89
all 8570
imp 8571 89
= 742 767
imp 8573 89
all 8574
imp 8575 89
= 2344 5
imp 8577 89
all 8578
imp 8579 89
= 742 5
imp 8581 89
all 8582
imp 8583 89
imp 8580 8584
imp 8576 8585
= 639 17
imp 8587 89
all 8588
imp 8589 89
= 639 5
imp 8591 89
all 8592
imp 8593 89
imp 113 8594
imp 8590 8595
all 8596
spec 130 6 2004
spec 8597 589 8598
spec 8586 866 8599
mp 1001 8600 2004
spec 107 589 2004
mp 8572 8601 8602
mp 5244 8568 8603
mp 824 8604 2004
intro 8605
intro 8606
gen 8607
gen 8608
mp 8507 2004 8609
mp 8402 8610 2004
intro 8611
mp 8509 8514 8612
intro 8613
mp 8512 8513 8614
intro 8615
mp 8472 8473 8616
intro 8617
mp 1313 2004 8618
* 5248 17
s 8620
= 929 8621
imp 8622 89
all 8623
imp 8624 89
* 1 8621
+ 8626 927
= 117 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8625 8632
imp 8633 89
= 639 8621
imp 8635 89
all 8636
imp 8637 89
+ 8626 132
= 117 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8638 8644
imp 8645 89
* 6346 117
s 8647
= 2071 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 272
= 132 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
= 7 8648
imp 8662 89
all 8663
imp 8664 89
+ 8653 5
= 132 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8665 8671
imp 8672 89
imp 8673 2777
imp 8661 8674
* 6392 132
s 8676
= 174 8677
imp 8678 89
all 8679
imp 8680 89
* 1 8677
+ 8682 17
= 272 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8681 8688
imp 8689 89
= 7 8677
imp 8691 89
all 8692
imp 8693 89
+ 8682 5
= 272 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8694 8700
imp 8701 89
imp 8702 109
imp 8690 8703
all 8704
= 174 461
imp 8706 89
all 8707
imp 8708 89
+ 8523 17
= 589 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
imp 8531 109
imp 8717 8718
all 8719
all 8720
= 596 539
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 537 8726
imp 8727 89
= 596 694
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 693 8733
imp 8734 89
imp 8735 109
imp 8728 8736
all 8737
all 8738
all 8739
spec 707 17 2004
spec 8740 5 8741
spec 8721 638 8742
spec 8705 117 8743
spec 8675 3679 8744
mp 8646 8745 2004
= 2071 640
imp 8747 89
all 8748
imp 8749 89
= 6437 866
imp 8751 89
all 8752
imp 8753 89
* 866 117
s 8755
= 7 8756
imp 8757 89
all 8758
imp 8759 89
* 1 8756
+ 8761 5
= 132 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8760 8767
imp 8768 89
= 837 8648
imp 8770 89
all 8771
imp 8772 89
+ 8653 835
= 132 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8773 8779
imp 8780 89
imp 8769 8781
imp 8754 8782
imp 5244 8504
all 8784
spec 8785 132 2004
spec 8783 1 8786
spec 97 638 2004
mp 8750 8787 8788
mp 8402 8789 2004
mp 8634 8746 8790
mp 8381 8619 8791
intro 8792
mp 8384 8426 8793
intro 8794
mp 8425 2004 8795
intro 8796
gen 8797
mp 8404 8418 8798
intro 8799
dne 8800
intro 8801
mp 985 2004 2004
intro 8803
intro 8804
mp 987 2004 8805
intro 8806
dne 8807
mp 985 8802 8808
intro 8809
mp 873 2004 2004
intro 8811
intro 8812
mp 987 2004 8813
intro 8814
dne 8815
mp 873 8810 8816
intro 8817
mp 988 2004 2004
intro 8819
intro 8820
mp 990 2004 8821
intro 8822
dne 8823
mp 988 8818 8824
intro 8825
mp 252 2004 2004
intro 8827
intro 8828
mp 990 2004 8829
intro 8830
dne 8831
mp 252 8826 8832
intro 8833
mp 991 8834 2004
mp 8387 2004 8835
intro 8836
gen 8837
mp 993 2004 8838
intro 8839
dne 8840
mp 8380 2004 8841
intro 8842
gen 8843
mp 996 2004 8844
intro 8845
dne 8846
intro 8847
gen 8848
gen 8849
gen 8850
mp 1059 8379 8851
intro 8852
= 5 51
= 639 8475
imp 8855 89
all 8856
imp 8857 89
+ 8480 132
= 117 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8858 8864
imp 8865 89
= 7 8475
imp 8867 89
all 8868
imp 8869 89
+ 8480 5
= 117 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8870 8876
imp 8877 89
imp 8878 3283
imp 8866 8879
* 51 117
s 8881
= 174 8882
imp 8883 89
all 8884
imp 8885 89
* 1 8882
+ 8887 17
= 132 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8886 8893
imp 8894 89
= 7 8882
imp 8896 89
all 8897
imp 8898 89
+ 8887 5
= 132 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 109
imp 8895 8908
all 8909
= 589 539
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 537 8915
imp 8916 89
= 589 694
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 693 8922
imp 8923 89
imp 8924 109
imp 8917 8925
all 8926
all 8927
all 8928
spec 707 5 2004
spec 8929 1 8930
spec 705 0 8931
spec 8910 17 8932
spec 8880 51 8933
mp 957 8934 2004
mp 252 8935 2004
intro 8936
mp 957 2004 2004
intro 8938
intro 8939
mp 959 2004 8940
intro 8941
dne 8942
mp 957 8937 8943
intro 8944
mp 945 2004 2004
intro 8946
intro 8947
mp 959 2004 8948
intro 8949
dne 8950
mp 945 8945 8951
intro 8952
mp 960 2004 2004
intro 8954
intro 8955
mp 962 2004 8956
intro 8957
dne 8958
mp 960 8953 8959
intro 8960
mp 962 2004 8829
intro 8962
dne 8963
mp 252 8961 8964
intro 8965
mp 963 8966 2004
mp 5022 2004 8967
intro 8968
gen 8969
mp 965 2004 8970
intro 8971
dne 8972
mp 8854 2004 8973
intro 8974
gen 8975
mp 968 2004 8976
intro 8977
dne 8978
intro 8979
gen 8980
gen 8981
mp 973 8853 8982
intro 8983
= 1273 117
imp 8985 89
all 8986
imp 8987 89
= 7698 17
spec 8986 59 2004
* 272 69
= 8991 1
* 3875 5
= 8993 1
= 8993 64
refl 7697
law 8996
subst 8995 5160 117 2004 8997
subst 8994 331 17 2004 8998
= 1 8993
* 3875 1
* 272 70
= 9001 9002
* 589 5
* 9004 1
* 589 59
= 9005 9006
all 9007
spec 86 132 2004
spec 9008 5 9009
spec 9003 1 9010
subst 9000 7697 7698 9011 8997
subst 8992 7697 17 8999 9012
mp 8989 8990 9013
intro 9014
mp 8988 2004 9015
intro 9016
gen 9017
mp 334 2004 9018
intro 9019
dne 9020
mp 1855 2004 9021
intro 9022
gen 9023
mp 334 2004 9024
intro 9025
dne 9026
intro 9027
intro 9028
gen 9029
gen 9030
gen 9031
mp 926 8984 9032
intro 9033
imp 997 89
all 9035
imp 9036 89
imp 911 9037
all 9038
imp 969 89
all 9040
imp 9041 89
ind 911
spec 9040 51 2004
mp 307 9044 4875
intro 9045
mp 9042 9043 9046
imp 5275 89
all 9048
imp 9049 89
spec 9048 1369 2004
* 117 589
s 9052
+ 9053 1
= 9054 5250
imp 9055 89
all 9056
imp 9057 89
+ 5255 9052
= 17 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9058 9064
imp 9065 89
imp 9066 89
imp 5247 9067
imp 9068 89
imp 9069 89
imp 252 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 1047 9078
* 117 596
s 9080
+ 9081 1
= 9082 879
imp 9083 89
all 9084
imp 9085 89
+ 884 9080
= 17 9087
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
imp 9086 9092
imp 9093 89
imp 9094 89
imp 5286 9095
imp 9096 89
imp 9097 89
imp 252 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 1119 9106
all 9107
spec 907 17 2004
spec 9108 5 9109
spec 9079 1 9110
mp 865 9111 2004
mp 904 9051 9112
intro 9113
mp 9050 2004 9114
intro 9115
gen 9116
mp 910 2004 9117
intro 9118
dne 9119
intro 9120
gen 9121
mp 9039 9047 9122
gen 9123
mp 913 9034 9124
intro 9125
* 132 589
s 9127
+ 9128 1
= 9129 5250
imp 9130 89
all 9131
imp 9132 89
+ 5255 9127
= 17 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9133 9139
imp 9140 89
imp 9141 89
imp 5247 9142
imp 9143 89
imp 9144 89
imp 252 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
* 272 596
s 9154
+ 9155 1
= 9156 6348
imp 9157 89
all 9158
imp 9159 89
+ 6353 9154
= 17 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9160 9166
imp 9167 89
imp 9168 89
imp 8155 9169
imp 9170 89
imp 9171 89
imp 252 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
= 7 458
imp 9181 89
all 9182
imp 9183 89
* 1 458
+ 9185 5
= 589 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9184 9191
imp 9192 89
imp 9193 271
imp 6340 9194
all 9195
all 9196
imp 9197 89
imp 9168 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 605 271
imp 6385 9206
all 9207
all 9208
imp 9209 89
imp 8255 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
= 800 769
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 766 9223
imp 9224 89
imp 9225 271
imp 760 9226
all 9227
all 9228
imp 9229 89
imp 756 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
all 9238
all 9239
spec 792 5 2004
spec 9240 1 9241
spec 790 376 9242
spec 9218 6900 9243
* 589 767
s 9245
+ 9246 1
= 9247 6394
imp 9248 89
all 9249
imp 9250 89
+ 6399 9245
= 17 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 89
imp 8243 9260
imp 9261 89
imp 9262 89
imp 252 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 6445 1517
all 9272
all 9273
* 596 800
s 9275
+ 9276 1
= 9277 6451
imp 9278 89
all 9279
imp 9280 89
+ 6456 9275
= 17 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9281 9287
imp 9288 89
imp 9289 89
imp 9274 9290
imp 9291 89
imp 9292 89
imp 252 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
= 117 245
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 243 9306
imp 9307 89
= 272 1247
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 1246 9313
imp 9314 89
imp 8411 9315
imp 6385 9316
all 9317
all 9318
= 117 9252
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9251 9324
imp 9325 89
imp 9326 89
imp 9319 9327
imp 9328 89
imp 9329 89
imp 9308 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
spec 9299 5 2004
spec 9333 1 2004
= 237 8882
imp 9338 89
all 9339
imp 9340 89
+ 8887 51
= 132 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9341 9347
imp 9348 89
= 309 866
imp 9350 89
all 9351
imp 9352 89
= 309 1286
imp 9354 89
all 9355
imp 9356 89
* 51 132
s 9358
= 7 9359
imp 9360 89
all 9361
imp 9362 89
* 1 9359
+ 9364 5
= 272 9365
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 9363 9370
imp 9371 89
imp 9372 8878
imp 9357 9373
spec 9196 0 2004
spec 9374 51 9375
spec 313 272 2004
mp 9353 9376 9377
mp 9349 9378 2004
mp 252 2004 9379
= 5 596
imp 9381 89
* 276 272
s 9383
= 1092 9384
imp 9385 89
all 9386
imp 9387 89
* 1 9384
+ 9389 1090
= 589 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9388 9395
imp 9396 89
+ 276 1
= 9398 3169
imp 9399 89
all 9400
imp 9401 89
+ 2811 1
= 9403 3651
imp 9404 89
all 9405
imp 9406 89
* 2811 589
s 9408
= 7 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 5
= 596 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
* 2811 132
s 9423
= 7 9424
imp 9425 89
all 9426
imp 9427 89
* 1 9424
+ 9429 5
= 272 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9428 9435
imp 9436 89
imp 9422 9437
imp 9407 9438
* 1 767
imp 776 9193
imp 6445 9441
all 9442
spec 9443 6 2004
spec 9439 9440 9444
= 9403 6
imp 9446 89
all 9447
imp 9448 89
imp 8584 9449
spec 180 6 2004
spec 9450 596 9451
mp 1170 9452 2004
mp 9402 9445 9453
= 742 800
imp 9455 89
all 9456
imp 9457 89
* 376 589
s 9459
= 7 9460
imp 9461 89
all 9462
imp 9463 89
* 1 9460
+ 9465 5
= 596 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9464 9471
imp 9472 89
= 1242 9409
imp 9474 89
all 9475
imp 9476 89
+ 9414 1240
= 596 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
imp 9473 9485
imp 9458 9486
* 276 596
s 9488
= 1504 9489
imp 9490 89
all 9491
imp 9492 89
* 1 9489
+ 9494 1502
= 767 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9493 9500
imp 9501 89
imp 776 9502
imp 3165 9503
all 9504
spec 9505 5 2004
spec 9487 1 9506
mp 1170 9507 2004
all 9443
imp 6503 810
all 9510
all 9511
= 742 3651
imp 9513 89
all 9514
imp 9515 89
imp 701 9473
imp 9516 9517
imp 9512 9518
= 174 4254
imp 9520 89
all 9521
imp 9522 89
* 173 800
s 9524
= 7 9525
imp 9526 89
all 9527
imp 9528 89
* 1 9525
+ 9530 5
= 1239 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9529 9536
imp 9537 89
imp 9538 776
imp 9523 9539
all 9540
all 9541
imp 9193 776
imp 6445 9543
imp 9542 9544
all 9545
* 173 1239
s 9547
= 7 9548
imp 9549 89
all 9550
imp 9551 89
* 1 9548
+ 9553 5
= 1501 9554
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 9552 9559
imp 9560 89
imp 9561 809
imp 588 9562
all 9563
all 9564
imp 605 809
imp 817 9566
imp 9565 9567
all 9568
all 9569
* 173 1501
s 9571
= 7 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 5
= 2262 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
= 1239 598
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 595 9590
imp 9591 89
imp 9585 9592
imp 588 9593
all 9594
all 9595
= 767 720
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 718 9601
imp 9602 89
imp 9603 9538
imp 817 9604
imp 9596 9605
all 9606
all 9607
all 9608
* 173 2262
s 9610
= 7 9611
imp 9612 89
all 9613
imp 9614 89
* 1 9611
+ 9616 5
= 2352 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9615 9622
imp 9623 89
imp 9624 605
imp 588 9625
all 9626
all 9627
imp 824 9561
imp 817 9629
imp 9628 9630
all 9631
all 9632
all 9633
all 9634
= 2461 802
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 799 9640
imp 9641 89
imp 9642 605
imp 588 9643
all 9644
all 9645
= 2262 598
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 595 9651
imp 9652 89
imp 824 9653
imp 817 9654
imp 9646 9655
all 9656
all 9657
all 9658
all 9659
all 9660
spec 833 272 2004
spec 9661 132 9662
spec 9635 117 9663
spec 9609 17 9664
spec 9570 1286 9665
spec 9546 5 9666
spec 9519 1 9667
mp 9509 9668 2004
mp 6340 9669 2004
mp 271 9670 2004
mp 9193 9508 9671
mp 9397 9454 9672
intro 9673
= 25 767
imp 9675 89
all 9676
imp 9677 89
imp 1774 89
imp 9679 8584
imp 126 9680
spec 215 5 2004
spec 9681 596 9682
= 742 6
imp 9684 89
all 9685
imp 9686 89
imp 9687 126
spec 345 5 2004
spec 9688 596 9689
mp 6340 9690 2004
mp 9678 9683 9691
mp 9382 9692 2004
mp 1170 9674 9693
mp 1104 2004 9694
intro 9695
* 17 1239
s 9697
+ 9698 1
s 6
* 9700 132
s 9701
= 9699 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 9697
= 272 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
subst 1612 5 596 2004 3117
* 6507 132
s 9717
= 1242 9718
imp 9719 89
all 9720
imp 9721 89
* 1 9718
+ 9723 1240
= 272 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9722 9729
imp 9730 89
* 3169 117
s 9732
= 7 9733
imp 9734 89
all 9735
imp 9736 89
* 1 9733
+ 9738 5
= 132 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9737 9744
imp 9745 89
= 6495 9733
imp 9747 89
all 9748
imp 9749 89
+ 9738 596
= 132 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
+ 3169 1
* 3651 132
s 9760
= 9759 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 767
= 272 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
= 7 9761
imp 9775 89
all 9776
imp 9777 89
+ 9766 5
= 272 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 3880
imp 9774 9787
* 3714 272
s 9789
= 174 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 17
= 589 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
= 7 9790
imp 9804 89
all 9805
imp 9806 89
+ 9795 5
= 589 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 109
imp 9803 9816
all 9817
= 174 9460
imp 9819 89
all 9820
imp 9821 89
+ 9465 17
= 596 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9822 9828
imp 9829 89
imp 9473 109
imp 9830 9831
all 9832
all 9833
= 767 539
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 537 9839
imp 9840 89
= 767 694
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 693 9846
imp 9847 89
imp 9848 109
imp 9841 9849
all 9850
all 9851
all 9852
spec 707 117 2004
spec 9853 17 9854
spec 9834 596 9855
spec 9818 589 9856
spec 9788 1 9857
* 3169 272
s 9859
= 6495 9860
imp 9861 89
all 9862
imp 9863 89
* 1 9860
+ 9865 596
= 589 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9864 9871
imp 9872 89
= 9759 3169
imp 9874 89
all 9875
imp 9876 89
+ 3651 1
= 9878 3651
imp 9879 89
all 9880
imp 9881 89
* 3651 589
s 9883
= 7 9884
imp 9885 89
all 9886
imp 9887 89
* 1 9884
+ 9889 5
= 596 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9888 9895
imp 9896 89
imp 9897 9786
imp 9882 9898
spec 9443 596 2004
spec 9899 589 9900
spec 97 1286 2004
mp 9877 9901 9902
mp 9873 9903 2004
mp 9758 9858 9904
= 174 502
imp 9906 89
all 9907
imp 9908 89
* 1 502
+ 9910 17
= 272 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
subst 9918 5 596 2004 2004
mp 9746 9905 9919
subst 9731 589 1 9920 2004
subst 9715 596 5 9716 9921
mp 1104 2004 9922
intro 9923
mp 9382 9696 9924
intro 9925
dne 9926
intro 9927
intro 9928
gen 9929
gen 9930
mp 8155 2004 9931
mp 9168 9932 2004
intro 9933
mp 9171 9380 9934
intro 9935
mp 9174 9337 9936
intro 9937
mp 9335 9336 9938
intro 9939
intro 9940
mp 9197 2004 2004
intro 9942
intro 9943
mp 9199 2004 9944
intro 9945
dne 9946
mp 9197 9941 9947
intro 9948
mp 9168 2004 2004
intro 9950
intro 9951
mp 9199 2004 9952
intro 9953
dne 9954
mp 9168 9949 9955
intro 9956
mp 9200 9957 2004
mp 9301 2004 9958
intro 9959
gen 9960
mp 9202 2004 9961
intro 9962
dne 9963
mp 9271 2004 9964
intro 9965
gen 9966
mp 9205 9244 9967
intro 9968
dne 9969
intro 9970
mp 756 2004 2004
intro 9972
intro 9973
mp 855 2004 9974
intro 9975
dne 9976
mp 756 9971 9977
intro 9978
mp 853 2004 2004
intro 9980
intro 9981
mp 855 2004 9982
intro 9983
dne 9984
mp 853 9979 9985
intro 9986
mp 856 2004 2004
intro 9988
intro 9989
mp 858 2004 9990
intro 9991
dne 9992
mp 856 9987 9993
intro 9994
mp 858 2004 8829
intro 9996
dne 9997
mp 252 9995 9998
intro 9999
mp 859 10000 2004
mp 9180 2004 10001
intro 10002
gen 10003
mp 861 2004 10004
intro 10005
dne 10006
mp 9153 2004 10007
intro 10008
gen 10009
mp 864 2004 10010
intro 10011
dne 10012
intro 10013
gen 10014
gen 10015
gen 10016
mp 908 9126 10017
intro 10018
* 376 596
s 10020
= 7 10021
imp 10022 89
all 10023
imp 10024 89
* 1 10021
+ 10026 5
= 767 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10025 10032
imp 10033 89
imp 10034 89
all 10035
imp 809 89
all 10037
imp 10038 89
= 1239 264
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 262 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
all 10049
spec 413 589 2004
spec 10050 272 10051
spec 10039 5 10052
= 174 10021
imp 10054 89
all 10055
imp 10056 89
+ 10026 17
= 767 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
* 638 767
s 10066
= 7 10067
imp 10068 89
all 10069
imp 10070 89
* 1 10067
+ 10072 5
= 800 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10071 10078
imp 10079 89
* 638 589
s 10081
= 174 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 17
= 596 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
= 7 10082
imp 10096 89
all 10097
imp 10098 89
+ 10087 5
= 596 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
imp 10107 109
imp 10095 10108
* 640 596
s 10110
= 174 10111
imp 10112 89
all 10113
imp 10114 89
* 1 10111
+ 10116 17
= 767 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10115 10122
imp 10123 89
= 7 10111
imp 10125 89
all 10126
imp 10127 89
+ 10116 5
= 767 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10128 10134
imp 10135 89
imp 10136 109
imp 10124 10137
all 10138
* 376 767
s 10140
= 174 10141
imp 10142 89
all 10143
imp 10144 89
* 1 10141
+ 10146 17
= 800 10147
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 10145 10152
imp 10153 89
= 7 10141
imp 10155 89
all 10156
imp 10157 89
+ 10146 5
= 800 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10158 10164
imp 10165 89
imp 10166 109
imp 10154 10167
all 10168
all 10169
= 1239 539
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 537 10175
imp 10176 89
= 1239 694
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 693 10182
imp 10183 89
imp 10184 109
imp 10177 10185
all 10186
all 10187
all 10188
spec 707 272 2004
spec 10189 132 10190
spec 10170 17 10191
spec 10139 1 10192
spec 10109 5 10193
= 742 132
imp 10195 89
all 10196
imp 10197 89
= 639 272
imp 10199 89
all 10200
imp 10201 89
imp 10080 10107
imp 10202 10203
imp 760 9539
all 10205
spec 10206 17 2004
spec 10204 1 10207
mp 10198 10208 2004
mp 10034 10209 2004
mp 8531 10194 10210
mp 8717 10211 2004
subst 10080 1 5 10212 2004
mp 10065 2004 10213
intro 10214
gen 10215
mp 10036 10053 10216
intro 10217
dne 10218
intro 10219
intro 10220
intro 10221
gen 10222
gen 10223
gen 10224
gen 10225
gen 10226
gen 10227
gen 10228
mp 834 10019 10229
intro 10230
imp 441 361
imp 322 10232
all 10233
+ 272 17
+ 10235 1
= 10236 5
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10234 10241
imp 10242 89
imp 10243 89
imp 322 10244
imp 10245 89
imp 10246 89
all 10247
+ 589 117
+ 10249 1
= 10250 5
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 364 10255
imp 10256 89
imp 10257 89
imp 322 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
spec 374 118 2004
spec 10263 5 10264
imp 809 271
imp 1001 10266
all 10267
all 10268
imp 10269 89
imp 1071 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 776 727
imp 760 10279
all 10280
all 10281
imp 10282 89
all 10283
imp 5414 361
imp 322 10285
all 10286
= 1493 5
imp 10288 89
all 10289
imp 10290 89
imp 809 727
imp 1001 10292
all 10293
all 10294
imp 10295 89
all 10296
imp 10297 89
imp 10291 10298
imp 10287 10299
imp 322 10300
imp 9538 727
imp 588 10302
all 10303
all 10304
imp 10305 89
all 10306
imp 10307 89
imp 5516 10308
imp 364 10309
imp 322 10310
all 10311
= 1501 598
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 595 10317
imp 10318 89
imp 10319 727
imp 588 10320
all 10321
all 10322
imp 10323 89
all 10324
imp 10325 89
imp 8580 10326
imp 364 10327
imp 322 10328
all 10329
all 10330
spec 740 132 2004
spec 10331 117 10332
spec 10312 17 10333
spec 10301 1 10334
mp 322 10335 2004
mp 10234 10336 2004
= 1334 10235
imp 10338 89
all 10339
imp 10340 89
= 1493 10249
imp 10342 89
all 10343
imp 10344 89
imp 10254 10291
imp 10345 10346
imp 113 5516
imp 5480 10348
all 10349
spec 130 132 2004
spec 10350 7831 10351
spec 10347 1 10352
= 7831 7831
spec 10339 5 2004
refl 7831
law 10356
mp 10354 10355 10357
intro 10358
mp 10341 10353 10359
mp 10240 10360 2004
mp 2781 10337 10361
imp 9538 271
imp 1170 10363
all 10364
all 10365
imp 10366 89
imp 2656 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
* 640 117
s 10376
= 639 10377
imp 10378 89
all 10379
imp 10380 89
* 1 10377
+ 10382 132
= 5 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10381 10388
imp 10389 89
= 132 9186
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 9184 10395
imp 10396 89
= 117 9186
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 9184 10402
imp 10403 89
imp 10397 10404
imp 1001 10405
all 10406
all 10407
imp 10408 89
imp 10390 10409
imp 10410 89
imp 10411 89
all 10412
imp 5414 493
imp 322 10414
all 10415
= 8 589
imp 10417 89
all 10418
imp 10419 89
imp 10420 574
imp 322 10421
all 10422
* 866 132
s 10424
= 174 10425
imp 10426 89
all 10427
imp 10428 89
* 1 10425
+ 10430 17
= 5 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10429 10436
imp 10437 89
= 272 598
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
imp 595 10443
imp 10444 89
imp 10445 612
imp 1170 10446
all 10447
all 10448
imp 10449 89
imp 10438 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 357 10455
imp 10423 10456
imp 570 10457
imp 357 445
imp 322 10459
all 10460
= 5 8710
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 8709 10466
imp 10467 89
= 589 769
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 766 10473
imp 10474 89
= 117 769
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 766 10480
imp 10481 89
imp 10475 10482
imp 588 10483
all 10484
all 10485
imp 10486 89
imp 10468 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 441 10492
imp 10461 10493
imp 437 10494
all 10495
spec 628 1 2004
spec 627 5 10497
spec 10496 117 10498
spec 10458 17 10499
mp 318 10500 2004
mp 10416 10501 2004
= 10250 17
imp 10503 89
all 10504
imp 10505 89
= 118 10249
imp 10507 89
all 10508
imp 10509 89
+ 596 132
= 133 10511
imp 10512 89
all 10513
imp 10514 89
+ 10511 1
= 10516 5
imp 10517 89
all 10518
imp 10519 89
imp 10520 712
imp 10515 10521
spec 5156 10235 5157
spec 10522 5 10523
+ 17 272
= 10525 10235
spec 10508 272 2004
spec 7779 272 7780
mp 10526 10527 10528
intro 10529
mp 10510 10524 10530
mp 10506 10531 2004
mp 122 10502 10532
= 6437 1288
imp 10534 89
all 10535
imp 10536 89
+ 1293 589
= 17 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10537 10543
imp 10544 89
imp 9561 271
imp 1282 10546
all 10547
all 10548
imp 10549 89
imp 10545 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
spec 10556 1 2004
imp 809 10404
imp 1001 10560
all 10561
all 10562
imp 10563 89
imp 10390 10564
imp 10565 89
spec 10370 17 2004
mp 10390 2004 2004
= 272 9466
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 9464 10573
imp 10574 89
= 132 9466
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 9464 10580
imp 10581 89
imp 10575 10582
imp 8576 10583
= 272 769
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 766 10589
imp 10590 89
imp 10475 10591
imp 1282 10592
all 10593
spec 10594 5 2004
spec 10584 1 10595
mp 1001 10596 2004
* 376 800
s 10598
= 7 10599
imp 10600 89
all 10601
imp 10602 89
* 1 10599
+ 10604 5
= 1239 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 10603 10610
imp 10611 89
imp 10612 10575
imp 8576 10613
imp 9561 10475
imp 1282 10615
all 10616
spec 10617 5 2004
spec 10614 1 10618
mp 1001 10619 2004
mp 809 10620 2004
mp 10397 10597 10621
intro 10622
intro 10623
gen 10624
gen 10625
mp 10563 10568 10626
intro 10627
mp 10566 10567 10628
intro 10629
mp 10372 10559 10630
intro 10631
intro 10632
mp 10408 2004 2004
intro 10634
intro 10635
mp 10410 2004 10636
intro 10637
dne 10638
mp 10408 10633 10639
intro 10640
intro 10568
intro 10642
mp 10410 2004 10643
intro 10644
dne 10645
mp 10390 10641 10646
intro 10647
mp 10411 10648 2004
mp 10558 2004 10649
intro 10650
gen 10651
mp 10413 10533 10652
intro 10653
dne 10654
mp 10375 2004 10655
intro 10656
gen 10657
mp 10284 10362 10658
intro 10659
dne 10660
intro 10661
mp 10240 2004 2004
intro 10663
intro 10664
mp 10242 2004 10665
intro 10666
dne 10667
mp 10240 10662 10668
intro 10669
mp 10234 2004 2004
intro 10671
intro 10672
mp 10242 2004 10673
intro 10674
dne 10675
mp 10234 10670 10676
intro 10677
mp 10243 2004 2004
intro 10679
intro 10680
mp 10245 2004 10681
intro 10682
dne 10683
mp 10243 10678 10684
intro 10685
mp 322 2004 2004
intro 10687
intro 10688
mp 10245 2004 10689
intro 10690
dne 10691
mp 322 10686 10692
intro 10693
mp 10246 10694 2004
mp 10278 2004 10695
intro 10696
gen 10697
mp 10248 10265 10698
intro 10699
dne 10700
gen 10701
gen 10702
gen 10703
gen 10704
mp 793 10231 10705
intro 10706
= 174 132
imp 10708 89
all 10709
imp 10710 89
imp 776 10404
imp 10711 10712
all 10713
all 10714
imp 10715 89
all 10716
imp 10717 89
imp 357 10718
all 10719
= 25 17
imp 10721 89
all 10722
imp 10723 89
spec 10719 5 2004
spec 97 5 2004
mp 10724 10725 10726
intro 10727
= 174 638
imp 10729 89
all 10730
imp 10731 89
imp 10732 10712
all 10733
all 10734
imp 10735 89
all 10736
imp 10737 89
imp 500 10738
imp 10719 10739
all 10740
= 2 17
imp 10742 89
all 10743
imp 10744 89
imp 256 728
all 10746
all 10747
imp 10748 89
all 10749
imp 10750 89
imp 10745 10751
ind 10719
= 0 264
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 262 10758
imp 10759 89
imp 9193 10760
imp 256 10761
all 10762
all 10763
spec 10749 0 2004
= 174 17
imp 10766 89
all 10767
imp 10768 89
spec 186 5 2004
= 742 0
imp 10771 89
all 10772
imp 10773 89
imp 102 8584
imp 10774 10775
spec 8597 0 8598
spec 10776 5 10777
mp 256 10778 2004
spec 102 5 2004
mp 10745 10779 10780
mp 10769 10770 10781
intro 10782
dne 10783
intro 10784
intro 10785
gen 10786
gen 10787
mp 10764 10765 10788
intro 10789
intro 10790
mp 10752 10753 10791
mp 357 2004 2004
imp 809 612
imp 2807 10794
all 10795
all 10796
imp 10797 89
all 10798
imp 10799 89
imp 9473 89
all 10801
imp 776 89
all 10803
imp 10804 89
= 800 264
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 262 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
all 10815
spec 413 272 2004
spec 10816 132 10817
spec 10805 5 10818
imp 9538 10482
imp 870 10820
all 10821
all 10822
imp 10823 89
all 10824
imp 10825 89
* 638 272
s 10827
= 174 10828
imp 10829 89
all 10830
imp 10831 89
* 1 10828
+ 10833 17
= 5 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10832 10839
imp 10840 89
imp 10591 10482
imp 760 10842
all 10843
all 10844
imp 10845 89
imp 10841 10846
imp 10847 89
imp 10848 89
all 10849
imp 5414 5422
imp 322 10851
all 10852
* 640 589
s 10854
= 174 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 17
= 5 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
= 589 802
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 799 10873
imp 10874 89
= 117 802
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 799 10880
imp 10881 89
imp 10875 10882
imp 1001 10883
all 10884
all 10885
imp 10886 89
imp 10868 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 5414 10892
imp 10853 10893
imp 4610 10894
= 309 589
imp 10896 89
all 10897
imp 10898 89
imp 357 5435
imp 322 10900
all 10901
= 5 10058
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10057 10907
imp 10908 89
= 596 9531
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 9529 10914
imp 10915 89
= 117 9531
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 9529 10921
imp 10922 89
imp 10916 10923
imp 588 10924
all 10925
all 10926
imp 10927 89
imp 10909 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10420 10933
imp 10902 10934
imp 10899 10935
all 10936
= 767 598
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 595 10942
imp 10943 89
imp 10944 612
imp 588 10945
all 10946
all 10947
imp 10948 89
imp 584 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 357 10954
imp 577 10955
imp 570 10956
all 10957
all 10958
spec 628 5 2004
spec 10959 117 10960
spec 10937 17 10961
spec 10895 1 10962
mp 437 10963 2004
= 8 596
imp 10965 89
all 10966
imp 10967 89
imp 10968 5422
imp 322 10969
spec 10970 1 2004
mp 322 10971 2004
= 133 589
imp 10973 89
all 10974
imp 10975 89
= 25 272
imp 10977 89
all 10978
imp 10979 89
imp 2781 113
imp 10980 10981
spec 130 1 2004
spec 129 117 10983
spec 10982 272 10984
mp 441 10985 2004
mp 10976 10986 2004
mp 10420 10972 10987
intro 10988
intro 10989
gen 10990
mp 448 10964 10991
= 2256 132
imp 10993 89
all 10994
imp 10995 89
imp 8580 113
imp 9678 10997
spec 129 589 10983
spec 10998 117 10999
* 638 596
s 11001
= 7 11002
imp 11003 89
all 11004
imp 11005 89
* 1 11002
+ 11007 5
= 767 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11006 11013
imp 11014 89
= 8 767
imp 11016 89
all 11017
imp 11018 89
imp 11015 11019
= 8 800
imp 11021 89
all 11022
imp 11023 89
imp 809 11024
all 11025
= 8 1239
imp 11027 89
all 11028
imp 11029 89
imp 10046 11030
all 11031
all 11032
spec 633 589 2004
spec 11033 272 11034
spec 11026 17 11035
spec 11020 1 11036
mp 9473 11037 2004
mp 10968 11000 11038
mp 10996 11039 2004
mp 441 10992 11040
imp 9561 10882
imp 5244 11042
all 11043
all 11044
imp 11045 89
all 11046
imp 11047 89
spec 11046 1 2004
= 5 272
imp 11050 89
= 742 596
imp 11052 89
all 11053
imp 11054 89
= 589 10159
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 10158 11060
imp 11061 89
= 132 10159
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
imp 10158 11067
imp 11068 89
imp 11062 11069
imp 11055 11070
= 272 9531
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 9529 11076
imp 11077 89
imp 10916 11078
imp 1170 11079
all 11080
spec 11081 5 2004
spec 11071 1 11082
mp 760 11083 2004
* 376 1239
s 11085
= 7 11086
imp 11087 89
all 11088
imp 11089 89
* 1 11086
+ 11091 5
= 1501 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11090 11097
imp 11098 89
imp 11099 11062
imp 11055 11100
imp 9585 10916
imp 1170 11102
all 11103
spec 11104 5 2004
spec 11101 1 11105
mp 760 11106 2004
mp 9538 11107 2004
mp 10591 11084 11108
intro 11109
= 25 589
imp 11111 89
all 11112
imp 11113 89
spec 9681 272 9682
spec 9688 272 9689
mp 870 11116 2004
mp 11114 11115 11117
mp 11051 11118 2004
mp 760 11110 11119
mp 10482 2004 11120
intro 11121
* 6 767
s 11123
= 174 11124
imp 11125 89
all 11126
imp 11127 89
* 1 11124
+ 11129 17
= 132 11130
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11128 11135
imp 11136 89
subst 1612 5 272 2004 3117
* 866 800
s 11139
= 7 11140
imp 11141 89
all 11142
imp 11143 89
* 1 11140
+ 11145 5
= 1239 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11144 11151
imp 11152 89
* 1286 767
s 11154
= 7 11155
imp 11156 89
all 11157
imp 11158 89
* 1 11155
+ 11160 5
= 132 11161
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 11159 11166
imp 11167 89
= 639 11140
imp 11169 89
all 11170
imp 11171 89
+ 11145 132
= 1239 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 11172 11178
imp 11179 89
* 1286 1239
s 11181
= 2071 11182
imp 11183 89
all 11184
imp 11185 89
* 1 11182
+ 11187 272
= 1501 11188
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 11186 11193
imp 11194 89
= 7 11182
imp 11196 89
all 11197
imp 11198 89
+ 11187 5
= 1501 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 11199 11205
imp 11206 89
imp 11207 2777
imp 11195 11208
* 3169 1501
s 11210
= 174 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 17
= 2262 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
= 7 11211
imp 11225 89
all 11226
imp 11227 89
+ 11216 5
= 2262 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11228 11234
imp 11235 89
imp 11236 109
imp 11224 11237
all 11238
* 376 2262
s 11240
= 174 11241
imp 11242 89
all 11243
imp 11244 89
* 1 11241
+ 11246 17
= 2352 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11245 11252
imp 11253 89
= 7 11241
imp 11255 89
all 11256
imp 11257 89
+ 11246 5
= 2352 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11258 11264
imp 11265 89
imp 11266 109
imp 11254 11267
all 11268
all 11269
= 2461 539
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 537 11275
imp 11276 89
= 2461 694
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 693 11282
imp 11283 89
imp 11284 109
imp 11277 11285
all 11286
all 11287
all 11288
spec 707 800 2004
spec 11289 767 11290
spec 11270 272 11291
spec 11239 117 11292
spec 11209 1 11293
mp 11180 11294 2004
mp 11153 11295 2004
subst 11168 117 1 11296 2004
intro 11297
* 6 1239
s 11299
= 174 11300
imp 11301 89
all 11302
imp 11303 89
* 1 11300
+ 11305 17
= 1501 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 11304 11311
imp 11312 89
= 1 589
refl 272
law 11315
subst 11314 272 5 11138 11316
subst 11313 5 272 11317 2004
mp 11153 11298 11318
subst 11137 272 5 11138 11319
mp 10482 2004 11320
intro 11321
mp 11051 11122 11322
intro 11323
dne 11324
intro 11325
intro 11326
gen 11327
gen 11328
mp 10823 11049 11329
intro 11330
intro 11331
mp 10845 2004 2004
intro 11333
intro 11334
mp 10847 2004 11335
intro 11336
dne 11337
mp 10845 11332 11338
intro 11339
mp 10841 2004 2004
intro 11341
intro 11342
mp 10847 2004 11343
intro 11344
dne 11345
mp 10841 11340 11346
intro 11347
mp 10848 11348 2004
mp 11048 2004 11349
intro 11350
gen 11351
mp 10850 11041 11352
intro 11353
dne 11354
mp 10826 2004 11355
intro 11356
gen 11357
mp 10802 10819 11358
intro 11359
dne 11360
mp 10800 2004 11361
intro 11362
gen 11363
mp 10717 10793 11364
intro 11365
dne 11366
intro 11367
= 25 173
imp 11369 89
all 11370
imp 11371 89
imp 191 113
imp 11372 11373
spec 129 198 10983
spec 11374 17 11375
spec 107 1 2004
mp 107 11376 11377
mp 500 11378 2004
mp 357 11368 11379
intro 11380
intro 11381
gen 11382
mp 10741 10792 11383
mp 10720 10728 11384
intro 11385
intro 11386
intro 11387
gen 11388
gen 11389
gen 11390
gen 11391
mp 741 10707 11392
intro 11393
+ 547 5
= 11395 272
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 693 11400
imp 11401 89
+ 547 17
= 11403 272
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 537 11408
imp 11409 89
= 742 10828
imp 11411 89
all 11412
imp 11413 89
* 10828 1
+ 11415 117
= 11416 589
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11414 11421
imp 11422 89
= 7 10828
imp 11424 89
all 11425
imp 11426 89
+ 11415 5
= 11428 589
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 1774
imp 11423 11436
* 10855 1
+ 11438 17
= 11439 596
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 10859 11444
imp 11445 89
= 7 10855
imp 11447 89
all 11448
imp 11449 89
+ 11438 5
= 11451 596
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 11458 109
imp 11446 11459
all 11460
= 664 767
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 663 11466
imp 11467 89
= 382 767
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 380 11473
imp 11474 89
imp 11475 109
imp 11468 11476
all 11477
all 11478
spec 683 132 2004
spec 11479 257 11480
spec 11461 5 11481
spec 11437 1 11482
+ 10833 5
= 589 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11427 11489
imp 11490 89
imp 11491 11435
* 591 1
+ 11493 5
= 11494 596
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
imp 595 11499
imp 11500 89
imp 605 11501
all 11502
= 767 264
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
imp 262 11508
imp 11509 89
= 396 767
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 262 11515
imp 11516 89
imp 11510 11517
all 11518
all 11519
spec 688 132 2004
spec 11520 117 11521
spec 11503 17 11522
spec 11492 5 11523
mp 546 11524 2004
mp 11410 11483 11525
spec 11492 1 11523
mp 701 11527 2004
mp 11402 11526 11528
intro 11529
intro 11530
gen 11531
gen 11532
gen 11533
gen 11534
gen 11535
mp 708 11394 11536
intro 11537
mp 262 2004 2004
intro 11539
intro 11540
mp 270 2004 11541
intro 11542
dne 11543
mp 262 2004 11544
mp 268 2004 2004
intro 11546
intro 11547
mp 270 2004 11548
intro 11549
dne 11550
spec 11405 1 2004
* 505 5
+ 11553 17
= 11554 1
subst 4746 132 264 2004 4748
= 11554 42
= 547 538
spec 66 258 2004
spec 11558 1 11559
refl 396
law 11561
subst 11557 395 263 11560 11562
subst 11555 264 132 11556 11563
mp 397 11552 11564
intro 11565
mp 11407 2004 11566
intro 11567
gen 11568
mp 267 11551 11569
intro 11570
dne 11571
mp 400 11545 11572
intro 11573
intro 11574
gen 11575
gen 11576
gen 11577
gen 11578
mp 689 11538 11579
intro 11580
imp 650 89
all 11582
+ 645 17
= 646 11584
+ 1 132
= 11586 7778
= 132 117
imp 11587 11588
= 7757 13
= 272 5
imp 11590 11591
all 11592
spec 46 117 2004
spec 11593 17 11594
spec 11589 645 11595
+ 8388 132
= 11597 1
= 589 1
* 640 1
+ 11600 117
+ 8388 117
= 11601 11602
= 742 640
imp 11604 89
all 11605
imp 11606 89
= 639 866
imp 11608 89
all 11609
imp 11610 89
+ 1021 117
= 11612 589
+ 11600 132
= 11614 589
imp 11615 209
imp 11613 11616
imp 11611 11617
= 2071 1286
imp 11619 89
all 11620
imp 11621 89
+ 1174 132
= 11623 596
* 866 1
+ 11625 272
= 11626 596
imp 11627 209
imp 11624 11628
imp 11622 11629
all 11630
= 6437 3169
imp 11632 89
all 11633
imp 11634 89
+ 1287 272
= 11636 767
* 1286 1
+ 11638 17
= 11639 767
imp 11640 209
imp 11637 11641
imp 11635 11642
all 11643
all 11644
= 639 3651
imp 11646 89
all 11647
imp 11648 89
+ 3170 117
= 11650 800
* 3169 1
+ 11652 17
= 11653 800
imp 11654 209
imp 11651 11655
imp 11649 11656
all 11657
all 11658
all 11659
= 646 1239
= 649 1239
imp 11662 209
imp 11661 11663
imp 644 11664
all 11665
all 11666
all 11667
all 11668
spec 658 272 2004
spec 11669 132 11670
spec 11660 17 11671
spec 11645 117 11672
spec 11631 1 11673
spec 11618 5 11674
mp 11607 11675 2004
mp 650 11676 2004
mp 647 11677 2004
mp 113 5064 11678
= 2071 866
imp 11680 89
all 11681
imp 11682 89
= 11597 589
= 11601 589
imp 11685 357
imp 11684 11686
imp 11683 11687
= 6437 1286
imp 11689 89
all 11690
imp 11691 89
+ 1174 272
= 11693 596
+ 11625 132
= 11695 596
imp 11696 209
imp 11694 11697
imp 11692 11698
all 11699
= 6495 3169
imp 11701 89
all 11702
imp 11703 89
+ 1287 589
= 11705 767
imp 11706 11641
imp 11704 11707
all 11708
all 11709
spec 11660 117 11671
spec 11710 17 11711
spec 11700 5 11712
spec 11688 1 11713
mp 644 11714 2004
mp 647 11715 2004
mp 650 11716 2004
mp 209 11679 11717
subst 1612 5 1 11718 3117
subst 1825 1 5 11719 2031
refl 11584
law 11721
subst 11603 5 1 11720 11722
= 1 11612
refl 649
law 11725
subst 11724 649 272 2004 11726
subst 11599 649 11584 11723 11727
subst 11598 272 11584 11728 2004
mp 11585 11596 11729
mp 8277 2004 11730
intro 11731
gen 11732
mp 11583 2004 11733
intro 11734
dne 11735
mp 37 2004 11736
intro 11737
gen 11738
mp 667 2004 11739
intro 11740
dne 11741
intro 11742
mp 675 2004 2004
intro 11744
intro 11745
mp 677 2004 11746
intro 11747
dne 11748
mp 675 11743 11749
intro 11750
mp 380 2004 2004
intro 11752
intro 11753
mp 677 2004 11754
intro 11755
dne 11756
mp 380 11751 11757
intro 11758
mp 678 11759 2004
intro 11760
mp 668 2004 2004
intro 11762
intro 11763
mp 670 2004 11764
intro 11765
dne 11766
mp 668 11761 11767
intro 11768
mp 663 2004 2004
intro 11770
intro 11771
mp 670 2004 11772
intro 11773
dne 11774
mp 663 11769 11775
intro 11776
mp 671 11777 2004
intro 11778
intro 11779
gen 11780
gen 11781
gen 11782
gen 11783
mp 684 11581 11784
intro 11785
s 11597
+ 11787 1
= 11788 11597
imp 11789 89
all 11790
imp 11791 89
spec 186 646 2004
+ 11612 1
= 11794 11597
imp 11795 89
all 11796
imp 11797 89
= 11788 11612
imp 11799 89
all 11800
imp 11801 89
+ 8755 272
s 11803
+ 11804 1
* 866 17
+ 11806 132
= 11805 11807
imp 11808 89
all 11809
imp 11810 89
+ 11807 1
= 11812 5
imp 11813 89
all 11814
imp 11815 89
= 11805 5
imp 11817 89
all 11818
imp 11819 89
imp 11816 11820
imp 11811 11821
* 1286 132
+ 11823 589
s 11824
+ 11825 1
= 11826 17
imp 11827 89
all 11828
imp 11829 89
= 11826 5
imp 11831 89
all 11832
imp 11833 89
imp 113 11834
imp 11830 11835
all 11836
s 646
spec 130 11838 2004
spec 11837 649 11839
spec 11822 646 11840
+ 8388 640
+ 11842 1
= 11843 11612
imp 11844 89
all 11845
imp 11846 89
= 11788 11842
imp 11848 89
all 11849
imp 11850 89
+ 8755 866
= 11805 11852
imp 11853 89
all 11854
imp 11855 89
+ 11852 1
= 11857 5
imp 11858 89
all 11859
imp 11860 89
imp 11861 11820
imp 11856 11862
+ 645 638
spec 11837 11864 11839
spec 11863 649 11865
+ 8388 638
+ 11867 1
= 11868 11842
imp 11869 89
all 11870
imp 11871 89
= 11788 11867
imp 11873 89
all 11874
imp 11875 89
+ 8755 640
= 11805 11877
imp 11878 89
all 11879
imp 11880 89
+ 11877 1
= 11882 5
imp 11883 89
all 11884
imp 11885 89
imp 11886 11820
imp 11881 11887
+ 645 376
spec 11837 11889 11839
spec 11888 11864 11890
= 11838 11889
= 11787 1
imp 11893 11820
spec 115 11838 2004
spec 11894 11889 11895
= 1 11867
addS 645 117
law 11898
refl 11889
law 11900
subst 11897 11889 11838 11899 11901
mp 11892 11896 11902
mp 11876 11891 11903
+ 8388 1
= 11905 8388
imp 11906 89
all 11907
imp 11908 89
+ 8755 1
= 11910 8755
imp 11911 89
all 11912
imp 11913 89
= 2071 5
imp 11915 89
all 11916
imp 11917 89
+ 8755 5
= 11882 11919
imp 11920 89
all 11921
imp 11922 89
imp 11918 11923
imp 11914 11924
+ 11823 1
= 11926 11823
imp 11927 89
all 11928
imp 11929 89
+ 11823 17
+ 11931 1
+ 11823 5
= 11932 11933
imp 11934 89
all 11935
imp 11936 89
imp 113 11937
imp 11930 11938
all 11939
+ 9859 1
= 11941 117
imp 11942 89
all 11943
imp 11944 89
+ 9859 17
+ 11946 1
= 11947 140
imp 11948 89
all 11949
imp 11950 89
imp 113 11951
imp 11945 11952
all 11953
all 11954
spec 149 645 2004
spec 11955 645 11956
spec 11940 376 11957
spec 11925 638 11958
spec 97 645 2004
mp 11909 11959 11960
mp 644 11961 2004
mp 11872 11904 11962
mp 11851 11866 11963
+ 1021 1
= 11965 11612
imp 11966 89
all 11967
imp 11968 89
= 11843 1021
imp 11970 89
all 11971
imp 11972 89
= 11857 11806
imp 11974 89
all 11975
imp 11976 89
+ 11806 1
= 11978 5
imp 11979 89
all 11980
imp 11981 89
imp 11982 11861
imp 11977 11983
+ 11823 1286
+ 11985 1
= 11986 17
imp 11987 89
all 11988
imp 11989 89
= 11986 5
imp 11991 89
all 11992
imp 11993 89
imp 113 11994
imp 11990 11995
all 11996
spec 130 11864 2004
spec 11997 648 11998
spec 11984 649 11999
* 640 173
+ 12001 1
= 12002 1021
imp 12003 89
all 12004
imp 12005 89
= 11843 12001
imp 12007 89
all 12008
imp 12009 89
* 866 376
= 11857 12011
imp 12012 89
all 12013
imp 12014 89
+ 12011 1
= 12016 5
imp 12017 89
all 12018
imp 12019 89
imp 12020 11861
imp 12015 12021
* 638 6
spec 11997 12023 11998
spec 12022 648 12024
= 11864 12023
= 11842 1
imp 12027 11861
spec 115 11864 2004
spec 12028 12023 12029
= 1 12001
mulS 638 5
law 12032
refl 12023
law 12034
subst 12031 12023 11864 12033 12035
mp 12026 12030 12036
mp 12010 12025 12037
= 12016 1174
imp 12039 89
all 12040
imp 12041 89
imp 8584 12042
imp 8754 12043
= 6495 1286
imp 12045 89
all 12046
imp 12047 89
* 1286 17
+ 12049 1
= 12050 1287
imp 12051 89
all 12052
imp 12053 89
imp 113 12054
imp 12048 12055
all 12056
= 9759 117
imp 12058 89
all 12059
imp 12060 89
* 3169 17
+ 12062 1
= 12063 153
imp 12064 89
all 12065
imp 12066 89
imp 113 12067
imp 12061 12068
all 12069
all 12070
spec 162 638 2004
spec 12071 638 12072
spec 12057 6 12073
spec 12044 1 12074
mp 8750 12075 8788
mp 191 12076 2004
mp 12006 12038 12077
mp 11973 12000 12078
= 649 649
spec 11967 17 2004
mp 12080 12081 11726
intro 12082
mp 11969 12079 12083
mp 11847 11964 12084
mp 11802 11841 12085
= 649 646
= 11612 1
imp 12088 11816
spec 115 649 2004
spec 12089 646 12090
= 1 11597
refl 646
law 12093
subst 12092 646 272 2004 12094
subst 12088 272 646 12095 2004
mp 12087 12091 12096
mp 11798 12086 12097
mp 11792 11793 12098
intro 12099
imp 209 89
spec 636 1 2004
spec 635 5 12102
mp 12101 12103 2004
mp 191 12100 12104
intro 12105
dne 12106
intro 12107
intro 12108
intro 12109
gen 12110
gen 12111
gen 12112
gen 12113
gen 12114
gen 12115
mp 659 11786 12116
intro 12117
imp 1825 89
spec 215 1 2004
spec 214 5 12120
imp 365 357
spec 211 5 2004
spec 12122 1 12123
mp 205 12124 2004
mp 209 12121 12125
imp 1774 126
spec 115 5 2004
spec 12127 1 12128
subst 1825 1 5 2004 2031
mp 109 12129 12130
mp 113 2004 12131
intro 12132
mp 12119 12126 12133
intro 12134
gen 12135
gen 12136
mp 637 12118 12137
intro 12138
+ 5 263
= 12140 132
spec 10978 263 2004
* 5 505
+ 17 12143
= 12144 1
= 25 42
spec 15 5 2004
spec 12146 263 12147
subst 12145 264 132 11556 12148
mp 12141 12142 12149
intro 12150
mp 10980 2004 12151
intro 12152
gen 12153
mp 267 11551 12154
intro 12155
dne 12156
intro 12157
gen 12158
gen 12159
gen 12160
gen 12161
mp 634 12139 12162
intro 12163
= 7 132
imp 12165 89
all 12166
imp 12167 89
* 6 272
s 12169
* 12170 1
* 10828 17
s 12172
= 12171 12173
imp 12174 89
all 12175
imp 12176 89
imp 12168 12177
all 12178
imp 12179 89
all 12180
imp 209 445
imp 322 12182
all 12183
* 6 589
s 12185
* 12186 1
* 9460 17
s 12188
= 12187 12189
imp 12190 89
all 12191
imp 12192 89
imp 500 12193
all 12194
imp 12195 89
all 12196
imp 12197 89
imp 12184 12198
imp 437 12199
spec 519 17 2004
spec 12200 5 12201
mp 570 12202 2004
mp 577 12203 2004
+ 10833 117
= 5 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 11414 12210
imp 12211 89
imp 776 10482
imp 760 12213
all 12214
all 12215
imp 12216 89
imp 12212 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
s 11553
* 504 272
+ 12224 17
* 12223 12225
+ 272 12226
= 12227 539
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 537 12232
imp 12233 89
* 10855 117
s 12235
* 10854 596
+ 12237 132
* 12236 12238
+ 596 12239
= 12240 598
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 595 12245
imp 12246 89
imp 605 12247
imp 588 12248
all 12249
all 12250
imp 12251 89
imp 12234 12252
imp 12253 89
s 395
* 257 132
+ 12256 5
* 12255 12257
+ 132 12258
spec 12220 12259 2004
= 25 504
imp 12261 89
all 12262
imp 12263 89
imp 126 9687
spec 180 5 2004
spec 12265 257 12266
= 133 504
imp 12268 89
all 12269
imp 12270 89
imp 2781 126
imp 5621 12272
imp 113 712
imp 1319 12274
all 12275
spec 130 5 2004
spec 12276 117 12277
spec 12273 257 12278
mp 5410 12279 2004
+ 9358 1
= 12281 504
imp 12282 89
all 12283
imp 12284 89
= 133 9358
imp 12286 89
all 12287
imp 12288 89
* 51 272
= 1334 12290
imp 12291 89
all 12292
imp 12293 89
+ 12290 1
= 12295 5
imp 12296 89
all 12297
imp 12298 89
imp 12299 2781
imp 12294 12300
imp 113 10291
imp 5462 12302
all 12303
spec 130 117 2004
spec 12304 8881 12305
spec 12301 257 12306
= 117 8881
spec 2782 8881 2783
= 1 9358
spec 56 117 2004
refl 8881
law 12312
subst 12310 8881 117 12311 12313
mp 12308 12309 12314
mp 12289 12307 12315
= 133 132
imp 12317 89
all 12318
imp 12319 89
= 309 376
imp 12321 89
all 12322
imp 12323 89
= 309 638
imp 12325 89
all 12326
imp 12327 89
= 12295 645
imp 12329 89
all 12330
imp 12331 89
imp 2781 12332
imp 12328 12333
= 309 640
imp 12335 89
all 12336
imp 12337 89
+ 8474 1
= 12339 1021
imp 12340 89
all 12341
imp 12342 89
imp 113 12343
imp 12338 12344
all 12345
= 12339 153
imp 12347 89
all 12348
imp 12349 89
imp 113 12350
imp 570 12351
all 12352
all 12353
spec 162 51 2004
spec 12354 173 12355
spec 12346 117 12356
spec 12334 117 12357
spec 313 17 2004
mp 12324 12358 12359
spec 97 117 2004
mp 12320 12360 12361
mp 12285 12316 12362
mp 12271 12280 12363
mp 12264 12267 12364
mp 537 2004 12365
* 1 12257
+ 12367 132
* 12368 258
+ 12369 5
= 12259 12370
spec 12229 12368 2004
s 547
* 12373 12225
+ 272 12374
* 1 12225
+ 12376 272
* 12377 505
+ 12378 17
= 12375 12379
s 11415
* 10827 589
+ 12382 5
* 12381 12383
+ 589 12384
* 1 12383
+ 12386 589
* 12387 10828
+ 12388 5
= 12385 12389
all 12390
s 11438
* 10854 17
+ 12393 5
* 12392 12394
+ 17 12395
* 1 12394
+ 12397 17
* 12398 10855
+ 12399 5
= 12396 12400
all 12401
all 12402
spec 532 257 2004
spec 12403 132 12404
spec 12391 5 12405
spec 12380 1 12406
mp 12371 12372 12407
intro 12408
mp 12231 12366 12409
intro 12410
mp 12234 2004 12411
= 11493 12239
imp 12413 89
all 12414
imp 12415 89
* 10021 1
= 12417 5
imp 12418 89
all 12419
imp 12420 89
+ 767 5
= 12422 10058
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 10057 12427
imp 12428 89
imp 12421 12429
imp 10065 12430
+ 12382 117
* 12173 12432
= 174 10067
imp 12434 89
all 12435
imp 12436 89
+ 10072 17
= 800 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12437 12443
imp 12444 89
* 10067 1
= 12446 5
imp 12447 89
all 12448
imp 12449 89
+ 800 5
= 12451 12438
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12437 12456
imp 12457 89
imp 12450 12458
imp 12445 12459
all 12460
= 174 10599
imp 12462 89
all 12463
imp 12464 89
+ 10604 17
= 1239 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 12465 12471
imp 12472 89
* 10599 1
= 12474 5
imp 12475 89
all 12476
imp 12477 89
+ 1239 5
= 12479 12466
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12465 12484
imp 12485 89
imp 12478 12486
imp 12473 12487
all 12488
all 12489
= 1501 539
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
imp 537 12495
imp 12496 89
+ 1501 5
= 12498 539
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 537 12503
imp 12504 89
imp 551 12505
imp 12497 12506
all 12507
all 12508
all 12509
spec 565 589 2004
spec 12510 272 12511
spec 12490 5 12512
spec 12461 1 12513
spec 12431 12433 12514
mp 605 12515 2004
= 11493 12236
imp 12517 89
all 12518
imp 12519 89
* 866 596
s 12521
* 12522 132
s 12523
= 12417 12524
imp 12525 89
all 12526
imp 12527 89
* 12524 5
= 12417 12529
imp 12530 89
all 12531
imp 12532 89
imp 12528 12533
= 12446 17
imp 12535 89
all 12536
imp 12537 89
= 12446 69
imp 12539 89
all 12540
imp 12541 89
imp 12538 12542
all 12543
spec 342 12170 2004
spec 12544 12173 12545
spec 12534 12432 12546
= 7 589
imp 12548 89
all 12549
imp 12550 89
* 6 596
s 12552
* 12553 1
= 12554 12524
imp 12555 89
all 12556
imp 12557 89
imp 12551 12558
spec 12559 5 2004
mp 588 12560 2004
mp 12520 12547 12561
mp 12416 12516 12562
intro 12563
intro 12564
gen 12565
gen 12566
mp 12251 12412 12567
intro 12568
mp 12254 12260 12569
intro 12570
mp 12222 2004 12571
intro 12572
gen 12573
mp 12181 12204 12574
intro 12575
dne 12576
intro 12577
intro 12578
intro 12579
gen 12580
gen 12581
gen 12582
gen 12583
mp 629 12164 12584
intro 12585
mp 537 2004 2004
intro 12587
intro 12588
mp 545 2004 12589
intro 12590
dne 12591
mp 537 2004 12592
mp 543 2004 2004
intro 12594
intro 12595
mp 545 2004 12596
intro 12597
dne 12598
+ 589 17
= 12600 12205
imp 12601 89
all 12602
imp 12603 89
= 11415 17
imp 12605 89
all 12606
+ 596 117
+ 10860 132
= 12608 12609
imp 12610 89
all 12611
imp 12612 89
* 8 10828
+ 12614 117
= 12600 12615
spec 12611 8 2004
* 18 10855
+ 12618 132
= 7778 12619
* 5 10828
+ 12621 117
= 1 596
refl 589
law 12624
subst 12623 589 12622 2004 12625
* 17 10855
+ 12627 132
+ 12628 1
= 12629 12619
* 10855 5
= 1 12631
refl 11415
law 12633
subst 12632 11415 17 2004 12634
subst 2944 17 11415 12635 5029
+ 12628 12631
= 12637 1
* 1 6909
* 5 6909
+ 273 117
+ 12640 12641
+ 5 12642
+ 3679 12643
+ 12639 12644
+ 1 12645
= 1 12619
= 12619 1
+ 12640 273
+ 5 12649
+ 3679 12650
+ 12639 12651
+ 1 12652
+ 12653 117
* 272 589
* 5 12655
* 17 12655
+ 12657 8278
+ 17 12658
+ 927 12659
+ 12656 12660
+ 5 12661
+ 12662 132
= 12663 1
+ 12652 117
+ 1 12665
+ 12661 132
+ 5 12667
= 12668 8
= 12667 1
+ 12651 117
+ 12639 12671
+ 12660 132
+ 12656 12673
+ 12656 1
= 12674 12675
= 12673 1
+ 12650 117
+ 3679 12678
+ 12659 132
+ 927 12680
+ 927 1
= 12681 12682
= 12680 1
+ 12649 117
+ 5 12685
+ 12658 132
+ 17 12687
= 12688 25
+ 12658 1
+ 8278 1
+ 12657 12691
= 12690 12692
* 589 596
* 117 12694
+ 12695 5
+ 12696 1
+ 12695 8
= 12697 12698
all 12699
spec 23 12640 2004
spec 12700 273 12701
spec 12693 117 12702
refl 12686
law 12704
subst 12689 12685 12642 12703 12705
+ 12659 1
+ 17 12690
= 12707 12708
+ 117 8
= 164 12710
all 12711
spec 23 5 2004
spec 12712 12649 12713
spec 12709 117 12714
subst 12684 12686 12643 12706 12715
refl 12679
law 12717
subst 12683 12678 12643 12716 12718
+ 12660 1
+ 927 12707
= 12720 12721
+ 6266 5
+ 12723 1
+ 6266 8
= 12724 12725
all 12726
spec 23 3679 2004
spec 12727 12650 12728
spec 12722 117 12729
subst 12677 12679 12644 12719 12730
refl 12672
law 12732
subst 12676 12671 12644 12731 12733
+ 12661 1
+ 12656 12720
= 12735 12736
* 17 12694
+ 12738 5
+ 12739 1
+ 12738 8
= 12740 12741
all 12742
spec 23 12639 2004
spec 12743 12651 12744
spec 12737 117 12745
subst 12670 12672 12645 12734 12746
refl 12666
law 12748
subst 12669 12665 12645 12747 12749
+ 12662 1
+ 5 12735
= 12751 12752
spec 23 1 2004
spec 22 12652 12754
spec 12753 117 12755
subst 12664 12666 12646 12750 12756
= 12619 11586
= 12618 1
+ 6909 272
+ 51 12760
* 13 12761
+ 5 17
+ 12655 589
+ 51 12764
* 12763 12765
= 12766 1
+ 12639 3679
+ 1 12768
+ 12769 12650
+ 12656 927
+ 5 12771
+ 12772 12659
= 12773 1
+ 12768 12650
+ 1 12775
+ 12771 12659
+ 5 12777
= 12778 8
+ 12771 1
+ 12656 12682
= 12780 12781
spec 12743 3679 12744
spec 12782 12650 12783
refl 12776
law 12785
subst 12779 12775 12652 12784 12786
+ 12772 1
+ 5 12780
= 12788 12789
spec 22 12768 12754
spec 12790 12650 12791
subst 12774 12776 12653 12787 12792
* 1 12761
* 5 12761
+ 12794 12795
* 5 12765
* 17 12765
+ 12797 12798
= 12799 1
+ 12769 12795
+ 12772 12798
= 12802 12788
= 12798 1
* 5 12760
+ 1876 12805
* 17 51
* 17 12764
+ 12807 12808
= 12809 1
+ 5 12805
+ 17 12808
= 12812 25
+ 12655 1
* 17 12814
+ 12657 70
= 12815 12816
* 117 8
+ 153 331
= 12818 12819
all 12820
spec 74 5 2004
spec 12821 6909 12822
spec 12817 272 12823
refl 12811
law 12825
subst 12813 12805 12649 12824 12826
+ 1 12808
= 12809 12828
refl 12806
law 12830
subst 12829 1876 5 7517 12831
subst 12810 12811 12650 12827 12832
* 17 309
+ 12807 70
= 12834 12835
spec 12821 51 12822
spec 12836 12760 12837
subst 12804 12806 12650 12833 12838
refl 12801
law 12840
subst 12803 12795 12650 12839 12841
+ 1 12798
= 12799 12843
= 12797 1
* 1 12760
+ 52 12846
* 5 12764
+ 1876 12848
= 12849 1
+ 1 12846
+ 5 12848
= 12852 8
* 5 12814
+ 12656 59
= 12854 12855
spec 74 1 2004
spec 73 6909 12857
spec 12856 272 12858
refl 12851
law 12860
subst 12853 12846 12768 12859 12861
+ 1 12848
= 12849 12863
refl 12847
law 12865
subst 12864 52 1 5016 12866
subst 12850 12851 12769 12862 12867
* 5 309
+ 1876 59
= 12869 12870
spec 73 51 12857
spec 12871 12760 12872
subst 12845 12847 12769 12868 12873
refl 12796
law 12875
subst 12844 12794 12769 12874 12876
subst 12800 12801 12770 12842 12877
* 12763 1
+ 59 70
= 12879 12880
spec 80 1 2004
spec 79 5 12882
spec 12881 12761 12883
subst 12767 12796 12770 12878 12884
subst 12767 12770 12653 12793 12885
* 13 10828
* 12763 10855
= 12888 12879
= 10855 1
+ 12760 51
+ 12764 51
= 12892 1
+ 51 272
+ 6909 12894
+ 12655 309
+ 51 12814
= 12896 12897
+ 12694 8
+ 12694 1
+ 5 12900
= 12899 12901
all 12902
spec 34 6909 2004
spec 12903 51 12904
spec 12898 272 12905
+ 6909 7821
+ 589 51
+ 12655 12908
= 12909 12814
+ 1 589
= 1493 12911
spec 15 272 2004
spec 12912 51 12913
refl 12907
law 12915
subst 12910 7821 12894 12914 12916
+ 12764 1
+ 12655 1493
= 12918 12919
+ 12694 5
+ 12921 1
= 12922 12899
all 12923
spec 23 6909 2004
spec 12924 272 12925
spec 12920 51 12926
subst 12893 12907 12895 12917 12927
subst 12893 12895 12761 12906 12928
s 12760
= 1 12892
+ 12760 0
s 12932
+ 12764 0
s 12934
= 12935 198
add0 12760
law 12937
refl 12933
law 12939
subst 12936 12932 12760 12938 12940
addS 12760 0
law 12942
subst 12893 12933 12930 12941 12943
refl 12891
law 12945
subst 12931 12891 12930 12944 12946
= 10855 198
= 10854 1
* 7807 272
* 12894 589
= 12951 1
+ 272 6909
spec 12912 6909 12913
+ 12290 6909
* 51 589
+ 12956 12655
+ 1 12655
= 12957 12958
spec 56 272 2004
refl 12955
law 12961
subst 12959 12290 272 12960 12962
* 12894 1
+ 55 1273
= 12964 12965
+ 51 5
* 12967 1
+ 55 59
= 12968 12969
all 12970
spec 80 51 2004
spec 12971 132 12972
spec 12966 272 12973
subst 12952 12955 12953 12963 12974
subst 12952 12953 12760 12954 12975
= 10854 4140
= 640 1
= 1 7821
= 7821 1
+ 132 0
s 12981
= 7442 198
add0 132
law 12984
refl 12982
law 12986
subst 12983 12981 132 12985 12987
addS 132 0
law 12989
subst 12980 12982 638 12988 12990
refl 7819
law 12992
subst 12979 7819 638 12991 12993
subst 12978 7819 7807 7824 12994
refl 10827
law 12996
subst 12977 638 7807 12995 12997
subst 12949 12950 12760 12976 12998
refl 10828
law 13000
subst 12948 10827 12760 12999 13001
subst 12890 12930 12891 12947 13002
subst 12890 12891 12761 12929 13003
refl 12887
law 13005
subst 12889 10828 12761 13004 13006
= 12618 10860
spec 12146 1 12147
refl 12614
law 13010
subst 13008 8 13 13009 13011
subst 12759 12887 12762 13007 13012
subst 12759 12762 12653 12886 13013
refl 12615
law 13015
subst 12758 12614 12653 13014 13016
subst 12648 12654 12646 12757 13017
subst 12647 12615 12646 13018 13016
+ 12643 12769
+ 8278 132
+ 12657 13021
+ 17 13022
+ 13023 12772
= 13024 1
+ 3679 12642
+ 12639 13026
+ 1 13027
+ 5 13028
+ 927 13022
+ 12656 13030
+ 5 13031
+ 17 13032
= 13033 1
+ 5 13027
+ 1 13035
+ 17 13031
+ 5 13037
= 13038 8
= 13037 1
+ 5 13026
+ 12639 13041
+ 17 13030
+ 12656 13043
= 13044 12675
+ 17 12682
+ 927 25
= 13046 13047
+ 5 118
= 12710 13049
all 13050
spec 34 5 2004
spec 13051 3679 13052
spec 13048 12642 13053
refl 13042
law 13055
subst 13045 13041 12644 13054 13056
+ 17 12675
+ 12656 25
= 13058 13059
spec 13051 12639 13052
spec 13060 13026 13061
subst 13040 13042 12645 13057 13062
refl 13036
law 13064
subst 13039 13035 12645 13063 13065
spec 13051 1 13052
spec 32 13027 13067
subst 13034 13036 12646 13066 13068
+ 12642 12769
+ 5 13070
+ 13022 12772
+ 17 13072
= 13073 25
= 13072 1
+ 3679 12641
+ 12639 13076
+ 1 13077
+ 12640 13078
+ 927 13021
+ 12656 13080
+ 5 13081
+ 12657 13082
= 13083 1
+ 12640 13077
+ 1 13085
+ 12657 13081
+ 5 13087
= 13088 8
= 13087 1
+ 12640 13076
+ 12639 13091
+ 12657 13080
+ 12656 13093
= 13094 12675
+ 12657 12682
+ 12657 1
+ 927 13097
= 13096 13098
+ 12695 1
+ 5 13100
= 12698 13101
all 13102
spec 34 12640 2004
spec 13103 3679 13104
spec 13099 12641 13105
refl 13092
law 13107
subst 13095 13091 13026 13106 13108
+ 12657 12675
+ 12656 13097
= 13110 13111
spec 13103 12639 13104
spec 13112 13076 13113
subst 13090 13092 13027 13109 13114
refl 13086
law 13116
subst 13089 13085 13027 13115 13117
+ 12657 8
+ 5 13097
= 13119 13120
spec 13103 1 13104
spec 13121 13077 13122
subst 13084 13086 13028 13118 13123
+ 12641 12769
+ 12640 13125
+ 13021 12772
+ 12657 13127
= 13128 13097
= 13127 1
+ 3679 117
+ 12639 13131
+ 1 13132
+ 273 13133
+ 927 132
+ 12656 13135
+ 5 13136
+ 8278 13137
= 13138 1
+ 273 13132
+ 1 13140
+ 8278 13136
+ 5 13142
= 13143 8
= 13142 1
+ 273 13131
+ 12639 13146
+ 8278 13135
+ 12656 13148
= 13149 12675
+ 8278 12682
+ 927 12691
= 13151 13152
+ 9080 8
+ 9080 1
+ 5 13155
= 13154 13156
all 13157
spec 34 273 2004
spec 13158 3679 13159
spec 13153 117 13160
refl 13147
law 13162
subst 13150 13146 13076 13161 13163
+ 8278 12675
+ 12656 12691
= 13165 13166
spec 13158 12639 13159
spec 13167 13131 13168
subst 13145 13147 13077 13164 13169
refl 13141
law 13171
subst 13144 13140 13077 13170 13172
+ 8278 8
+ 5 12691
= 13174 13175
spec 13158 1 13159
spec 13176 13132 13177
subst 13139 13141 13078 13173 13178
+ 117 12769
+ 273 13180
+ 132 12772
+ 8278 13182
= 13183 12691
= 13182 1
+ 117 12768
+ 1 13186
+ 132 12771
+ 5 13188
= 13189 8
= 13188 1
+ 117 3679
+ 12639 13192
+ 132 927
+ 12656 13194
= 13195 12675
= 133 11586
spec 15 117 2004
spec 13197 3679 13198
refl 13193
law 13200
subst 13196 13192 13131 13199 13201
+ 132 12675
+ 12656 133
= 13203 13204
+ 272 8
+ 5 1334
= 13206 13207
all 13208
spec 34 117 2004
spec 13209 12639 13210
spec 13205 3679 13211
subst 13191 13193 13132 13202 13212
refl 13187
law 13214
subst 13190 13186 13132 13213 13215
spec 13209 1 13210
spec 7814 12768 13217
subst 13185 13187 13133 13216 13218
refl 13181
law 13220
subst 13184 13180 13133 13219 13221
+ 13021 1
+ 8278 133
= 13223 13224
+ 9080 5
+ 13226 1
= 13227 13154
all 13228
spec 23 273 2004
spec 13229 117 13230
spec 13225 12769 13231
subst 13130 13181 13134 13222 13232
subst 13130 13134 13078 13179 13233
refl 13126
law 13235
subst 13129 13125 13078 13234 13236
+ 13022 1
+ 12657 13223
= 13238 13239
spec 12700 12641 12701
spec 13240 12769 13241
subst 13075 13126 13079 13237 13242
subst 13075 13079 13028 13124 13243
refl 13071
law 13245
subst 13074 13070 13028 13244 13246
+ 13023 1
+ 17 13238
= 13248 13249
spec 12712 12642 12713
spec 13250 12769 13251
subst 13025 13071 13029 13247 13252
subst 13025 13029 12646 13069 13253
+ 12643 11415
+ 13023 12631
= 13256 13248
= 12631 1
* 12761 1
* 12765 5
= 13260 1
* 12760 1
+ 55 13262
* 12764 5
+ 238 13264
= 13265 1
+ 1 13262
+ 5 13264
= 13268 8
= 13264 1
+ 6955 1273
* 12655 5
+ 13272 9004
= 13273 1
+ 12639 1273
+ 12656 9004
= 13276 12675
= 1544 4140
spec 66 272 2004
spec 13278 1 13279
refl 13275
law 13281
subst 13277 1273 3679 13280 13282
+ 1 9004
= 13273 13284
= 13272 1
* 132 3679
* 272 927
= 13288 1
* 3219 272
* 273 1
* 5 1273
= 13291 13292
spec 85 132 7688
spec 13293 272 13294
* 1418 272
* 6938 589
= 13297 4140
spec 4576 1 4577
refl 13296
law 13300
subst 13298 1418 3219 13299 13301
= 1 13297
spec 9008 1 9009
spec 6941 272 13304
subst 13303 13296 13287 13305 13301
subst 13289 13296 13290 13302 13306
subst 13289 13290 12639 13295 13307
* 272 9004
= 13309 1273
refl 6956
law 13311
subst 13310 1273 3679 13280 13312
* 12655 1
* 272 1544
= 13314 13315
spec 9008 272 9009
spec 13316 1 13317
subst 13286 6956 13287 13313 13318
subst 13286 13287 12639 13308 13319
refl 13271
law 13321
subst 13285 6955 12639 13320 13322
subst 13274 13275 12768 13283 13323
* 12764 1
+ 13314 1544
= 13325 13326
* 12921 1
* 12694 1
+ 13329 59
= 13328 13330
all 13331
spec 80 6909 2004
spec 13332 272 13333
spec 13327 1 13334
subst 13270 13271 12768 13324 13335
refl 13267
law 13337
subst 13269 13262 12768 13336 13338
+ 1 13264
= 13265 13340
refl 13263
law 13342
subst 13341 55 1 3123 13343
subst 13266 13267 12769 13339 13344
* 12765 1
+ 55 13325
= 13346 13347
spec 12971 12760 12972
spec 13348 1 13349
subst 13261 13263 12769 13345 13350
= 12631 64
subst 13352 10828 12761 13004 12634
subst 13258 13259 12769 13351 13353
refl 13255
law 13355
subst 13257 11415 12769 13354 13356
+ 1 12631
= 12637 13358
= 12628 1
= 12628 11586
= 12627 1
= 12627 70
refl 12621
law 13364
subst 13363 10828 12761 13004 13365
subst 13362 12795 12650 12839 13366
refl 12622
law 13368
subst 13361 12621 12650 13367 13369
subst 13360 12678 12643 12716 13370
+ 12622 11415
refl 13372
law 13373
subst 13359 12622 12643 13371 13374
subst 12638 13255 13020 13357 13375
subst 12638 13020 12646 13254 13376
subst 12638 12646 12615 13019 13377
subst 12630 11415 17 12636 13378
subst 12620 12622 589 12626 13379
mp 12616 12617 13380
intro 13381
mp 12613 2004 13382
intro 13383
gen 13384
mp 12607 2004 13385
intro 13386
dne 13387
mp 12604 2004 13388
intro 13389
gen 13390
mp 542 12599 13391
intro 13392
dne 13393
mp 556 12593 13394
intro 13395
intro 13396
intro 13397
gen 13398
gen 13399
gen 13400
gen 13401
gen 13402
mp 566 12586 13403
intro 13404
+ 6898 17
* 743 13406
+ 117 13407
= 13408 1
* 1 6915
* 1 3889
* 117 117
* 17 13412
* 1 13413
+ 17 3889
+ 5 13415
+ 13414 13416
+ 13411 13417
+ 13410 13418
+ 64 13419
* 5 13406
+ 13421 117
* 13422 638
+ 13423 17
= 1 13424
= 13424 1
+ 13414 13415
+ 13411 13427
+ 13410 13428
+ 64 13429
+ 13430 5
* 5 6900
* 132 132
* 117 13433
* 5 13434
+ 117 4844
+ 13435 13436
+ 6906 13437
+ 13432 13438
+ 3881 13439
+ 13440 17
= 13441 1
+ 13429 5
+ 64 13443
+ 13439 17
+ 3881 13445
+ 3881 1
= 13446 13447
= 13445 1
+ 13428 5
+ 13410 13450
+ 13438 17
+ 13432 13452
+ 13432 1
= 13453 13454
= 13452 1
+ 13427 5
+ 13411 13457
+ 13437 17
+ 6906 13459
+ 6906 1
= 13460 13461
= 13459 1
+ 13415 5
+ 13414 13464
+ 13436 17
+ 13435 13466
+ 13435 1
= 13467 13468
= 13466 1
+ 5 3889
+ 17 13471
+ 117 25
+ 17 118
= 13473 13474
spec 7815 5 7816
spec 13475 3889 13476
+ 3889 5
+ 17 13478
+ 4844 17
+ 117 13480
= 13481 118
+ 4844 1
+ 1 4844
= 13483 13484
spec 15 3889 2004
spec 13485 5 13486
refl 13479
law 13488
subst 13482 13478 13471 13487 13489
+ 13436 1
+ 117 13483
= 13491 13492
spec 7834 3889 7835
spec 13493 5 13494
subst 13470 13479 13472 13490 13495
subst 13470 13472 13416 13477 13496
refl 13465
law 13498
subst 13469 13464 13416 13497 13499
+ 13437 1
+ 13435 13491
= 13501 13502
* 272 272
* 132 13504
* 17 13505
+ 13506 5
+ 13507 1
+ 13506 8
= 13508 13509
all 13510
spec 23 13414 2004
spec 13511 13415 13512
spec 13503 5 13513
subst 13463 13465 13417 13500 13514
refl 13458
law 13516
subst 13462 13457 13417 13515 13517
+ 13438 1
+ 6906 13501
= 13519 13520
* 17 6909
+ 13522 5
+ 13523 1
+ 13522 8
= 13524 13525
all 13526
spec 23 13411 2004
spec 13527 13427 13528
spec 13521 5 13529
subst 13456 13458 13418 13518 13530
refl 13451
law 13532
subst 13455 13450 13418 13531 13533
+ 13439 1
+ 13432 13519
= 13535 13536
* 17 874
+ 13538 5
+ 13539 1
+ 13538 8
= 13540 13541
all 13542
spec 23 13410 2004
spec 13543 13428 13544
spec 13537 5 13545
subst 13449 13451 13419 13534 13546
refl 13444
law 13548
subst 13448 13443 13419 13547 13549
+ 13440 1
+ 3881 13535
= 13551 13552
+ 13478 1
+ 3889 8
= 13554 13555
all 13556
spec 23 64 2004
spec 13557 13429 13558
spec 13553 5 13559
subst 13442 13444 13420 13550 13560
= 13424 42
= 13423 1
+ 13411 17
+ 64 13564
* 13565 7751
+ 6906 117
+ 3881 13567
* 13568 7807
= 13569 1
+ 64 13410
+ 13571 13428
+ 3881 13432
+ 13573 1
+ 3881 13454
= 13574 13575
spec 13557 13410 13558
spec 13576 13428 13577
* 64 7751
* 13564 7751
+ 13579 13580
* 3881 7807
* 13567 7807
+ 13582 13583
= 13584 1
+ 13571 13580
+ 13573 13583
= 13587 13574
= 13583 1
+ 13411 13414
+ 13590 13415
+ 6906 13435
+ 13592 1
+ 6906 13468
= 13593 13594
spec 13527 13414 13528
spec 13595 13415 13596
* 13411 7751
* 17 7751
+ 13598 13599
* 6906 7807
* 117 7807
+ 13601 13602
= 13603 1
+ 13590 13599
+ 13592 13602
= 13606 13593
= 13602 1
+ 12807 3889
+ 2888 4844
= 13610 13484
spec 53 17 2004
refl 13609
law 13613
subst 13611 12807 17 13612 13614
* 117 309
+ 2888 331
= 13616 13617
* 132 8
+ 5160 1418
= 13619 13620
all 13621
spec 74 17 2004
spec 13622 51 13623
spec 13618 117 13624
subst 13608 13609 13415 13615 13625
refl 13605
law 13627
subst 13607 13599 13415 13626 13628
+ 1 13602
= 13603 13630
= 13601 1
* 13411 51
* 13411 117
+ 13633 13634
* 6906 51
* 6906 132
+ 13636 13637
= 13638 1
+ 13411 13634
+ 6906 13637
= 13641 13461
= 13637 1
* 3889 117
* 1 13644
* 4844 132
* 5 13646
= 13647 59
* 4844 1
* 117 1418
= 13649 13650
all 7699
spec 86 17 2004
spec 13652 117 13653
spec 13651 117 13654
refl 13645
law 13656
subst 13648 13644 13413 13655 13657
* 6906 1
* 5 13649
= 13659 13660
spec 85 3889 7688
spec 13661 117 13662
subst 13643 13645 13414 13658 13663
refl 13640
law 13665
subst 13642 13634 13414 13664 13666
+ 1 13637
= 13638 13668
spec 53 13411 2004
refl 13635
law 13671
subst 13669 13633 13411 13670 13672
subst 13639 13640 13590 13667 13673
* 6906 309
+ 13636 13659
= 13675 13676
* 13522 8
* 13522 5
* 13522 1
+ 13679 13680
= 13678 13681
all 13682
spec 74 13411 2004
spec 13683 51 13684
spec 13677 117 13685
subst 13632 13635 13590 13674 13686
refl 13600
law 13688
subst 13631 13598 13590 13687 13689
subst 13604 13605 13591 13629 13690
* 13567 1
+ 13659 331
= 13692 13693
* 13523 1
+ 13680 59
= 13695 13696
all 13697
spec 80 13411 2004
spec 13698 17 13699
spec 13694 7751 13700
subst 13589 13600 13591 13691 13701
subst 13589 13591 13428 13597 13702
refl 13586
law 13704
subst 13588 13580 13428 13703 13705
+ 1 13583
= 13584 13707
= 13582 1
* 64 51
* 64 117
+ 13710 13711
* 3881 51
* 3881 132
+ 13713 13714
= 13715 1
+ 64 13711
+ 3881 13714
= 13718 13447
* 3881 1
* 5 70
= 13720 13721
spec 85 5 7688
spec 13722 117 13723
refl 13717
law 13725
subst 13719 13711 13410 13724 13726
+ 1 13714
= 13715 13728
spec 53 64 2004
refl 13712
law 13731
subst 13729 13710 64 13730 13732
subst 13716 13717 13571 13727 13733
* 3881 309
+ 13713 13720
= 13735 13736
* 3889 8
* 3889 5
* 3889 1
+ 13739 13740
= 13738 13741
all 13742
spec 74 64 2004
spec 13743 51 13744
spec 13737 117 13745
subst 13709 13712 13571 13734 13746
refl 13581
law 13748
subst 13708 13579 13571 13747 13749
subst 13585 13586 13572 13706 13750
* 13568 1
+ 13720 13692
= 13752 13753
* 13478 1
+ 13740 59
= 13755 13756
all 13757
spec 80 64 2004
spec 13758 13564 13759
spec 13754 7751 13760
subst 13570 13581 13572 13751 13761
subst 13570 13572 13430 13578 13762
* 13565 376
* 13568 638
= 13765 13752
= 638 1
spec 13197 51 13198
= 1 7819
= 7819 1
= 12982 198
add0 117
law 13772
refl 7786
law 13774
subst 13771 7534 117 13773 13775
addS 117 0
law 13777
subst 13770 7786 376 13776 13778
refl 7782
law 13780
subst 13769 7782 376 13779 13781
subst 13767 7782 7751 13768 13782
refl 13764
law 13784
subst 13766 376 7751 13783 13785
* 1 638
= 13423 13787
= 13422 1
+ 64 13411
+ 13790 17
+ 3881 6906
+ 13792 1
+ 3881 13461
= 13793 13794
spec 13557 13411 13558
spec 13795 17 13796
= 13422 7778
= 13421 1
* 1 13471
* 5 25
+ 3881 59
= 13801 13802
spec 73 5 12857
spec 13803 3889 13804
= 13421 59
= 13406 1
= 13406 42
spec 6929 17 6930
refl 522
law 13810
subst 13808 426 3889 13809 13811
subst 13807 13478 13471 13487 13812
refl 525
law 13814
subst 13806 522 13471 13813 13815
subst 13799 13800 13790 13805 13816
refl 526
law 13818
subst 13798 525 13790 13817 13819
subst 13789 13791 13565 13797 13820
refl 527
law 13822
subst 13788 526 13565 13821 13823
subst 13563 13764 13566 13786 13824
subst 13563 13566 13430 13763 13825
refl 528
law 13827
subst 13562 527 13430 13826 13828
subst 13426 13431 13420 13561 13829
subst 13425 528 13420 13830 13828
+ 13414 13471
+ 13411 13832
+ 13410 13833
+ 64 13834
+ 17 13835
+ 17 4844
+ 13435 13837
+ 6906 13838
+ 13432 13839
+ 3881 13840
+ 117 13841
= 13842 1
+ 17 13834
+ 64 13844
+ 117 13840
+ 3881 13846
= 13847 13447
= 13846 1
+ 17 13833
+ 13410 13850
+ 117 13839
+ 13432 13852
= 13853 13454
= 13852 1
+ 17 13832
+ 13411 13856
+ 117 13838
+ 6906 13858
= 13859 13461
= 13858 1
+ 13414 13472
+ 117 13837
+ 13435 13863
= 13864 13468
refl 13862
law 13866
subst 13865 13472 13416 13477 13867
+ 117 13468
+ 13435 118
= 13869 13870
spec 7815 13414 7816
spec 13871 13471 13872
subst 13861 13862 13417 13868 13873
refl 13857
law 13875
subst 13860 13856 13417 13874 13876
+ 117 13461
+ 6906 118
= 13878 13879
spec 7815 13411 7816
spec 13880 13832 13881
subst 13855 13857 13418 13877 13882
refl 13851
law 13884
subst 13854 13850 13418 13883 13885
+ 117 13454
+ 13432 118
= 13887 13888
spec 7815 13410 7816
spec 13889 13833 13890
subst 13849 13851 13419 13886 13891
refl 13845
law 13893
subst 13848 13844 13419 13892 13894
+ 117 13447
+ 3881 118
= 13896 13897
spec 7815 64 7816
spec 13898 13834 13899
subst 13843 13845 13420 13895 13900
= 13408 118
= 13407 1
+ 1 1048
+ 51 13904
* 13905 13471
+ 5 3877
+ 51 13907
* 13908 13837
= 13909 1
+ 13410 13590
+ 64 13911
+ 13471 13912
+ 13432 13592
+ 3881 13914
+ 13837 13915
= 13916 1
+ 13414 3889
+ 13411 13918
+ 13410 13919
+ 64 13920
+ 5 13921
+ 13435 4844
+ 6906 13923
+ 13432 13924
+ 3881 13925
+ 17 13926
= 13927 1
+ 5 13920
+ 64 13929
+ 17 13925
+ 3881 13931
= 13932 13447
= 13931 1
+ 5 13919
+ 13410 13935
+ 17 13924
+ 13432 13937
= 13938 13454
= 13937 1
+ 5 13918
+ 13411 13941
+ 17 13923
+ 6906 13943
= 13944 13461
+ 17 13468
+ 13435 25
= 13946 13947
spec 13051 13414 13052
spec 13948 3889 13949
refl 13942
law 13951
subst 13945 13941 13832 13950 13952
+ 17 13461
+ 6906 25
= 13954 13955
spec 13051 13411 13052
spec 13956 13918 13957
subst 13940 13942 13833 13953 13958
refl 13936
law 13960
subst 13939 13935 13833 13959 13961
+ 17 13454
+ 13432 25
= 13963 13964
spec 13051 13410 13052
spec 13965 13919 13966
subst 13934 13936 13834 13962 13967
refl 13930
law 13969
subst 13933 13929 13834 13968 13970
+ 17 13447
+ 3881 25
= 13972 13973
spec 13051 64 13052
spec 13974 13920 13975
subst 13928 13930 13835 13971 13976
+ 3889 13912
+ 5 13978
+ 4844 13915
+ 17 13980
= 13981 25
= 13980 1
+ 3889 13911
+ 64 13984
+ 4844 13914
+ 3881 13986
= 13987 13447
= 13986 1
+ 3889 13590
+ 13410 13990
+ 4844 13592
+ 13432 13992
= 13993 13454
= 13992 1
+ 3889 13414
+ 13411 13996
+ 4844 13435
+ 6906 13998
= 13999 13461
spec 13485 13414 13486
refl 13997
law 14002
subst 14000 13996 13918 14001 14003
+ 4844 13461
+ 6906 13483
= 14005 14006
+ 6909 8
+ 6909 1
+ 5 14009
= 14008 14010
all 14011
spec 34 3889 2004
spec 14012 13411 14013
spec 14007 13414 14014
subst 13995 13997 13919 14004 14015
refl 13991
law 14017
subst 13994 13990 13919 14016 14018
+ 4844 13454
+ 13432 13483
= 14020 14021
spec 14012 13410 14013
spec 14022 13590 14023
subst 13989 13991 13920 14019 14024
refl 13985
law 14026
subst 13988 13984 13920 14025 14027
+ 4844 13447
+ 3881 13483
= 14029 14030
spec 14012 64 14013
spec 14031 13911 14032
subst 13983 13985 13921 14028 14033
refl 13979
law 14035
subst 13982 13978 13921 14034 14036
+ 13837 1
+ 17 13483
= 14038 14039
spec 12712 3889 12713
spec 14040 13912 14041
subst 13917 13979 13922 14037 14042
subst 13917 13922 13835 13977 14043
* 51 13471
* 13904 13471
+ 14045 14046
* 51 13837
* 13907 13837
+ 14048 14049
= 14050 1
+ 13471 14046
+ 13837 14049
= 14053 14038
= 14049 1
+ 13410 13414
+ 13790 14056
+ 13432 13435
+ 13792 14058
= 14059 1
+ 13411 14056
+ 64 14061
+ 6906 14058
+ 3881 14063
= 14064 13447
+ 6906 13454
+ 13432 13461
= 14066 14067
+ 13522 1
+ 5 14069
= 13525 14070
all 14071
spec 34 13411 2004
spec 14072 13410 14073
spec 14068 13414 14074
refl 14062
law 14076
subst 14065 14061 13911 14075 14077
spec 13795 14056 13796
subst 14060 14062 13912 14078 14079
* 1048 13471
+ 13800 14081
* 5 13837
* 3877 13837
+ 14083 14084
= 14085 1
+ 13790 14081
+ 13792 14084
= 14088 13793
= 14084 1
* 1048 5
* 1048 3889
+ 14091 14092
* 3877 17
* 3877 4844
+ 14094 14095
= 14096 1
+ 13410 14092
+ 13432 14095
= 14099 13454
= 14095 1
* 117 3889
* 1 14102
* 132 4844
* 5 14104
= 14105 59
= 14104 1
* 426 117
* 6898 132
= 14109 3219
refl 14108
law 14111
subst 14110 426 3889 13809 14112
= 1 14109
* 6898 1
* 132 331
= 14115 14116
spec 6942 17 6943
spec 14117 117 14118
subst 14114 14108 14102 14119 14112
subst 14107 14108 13644 14113 14120
subst 14107 13644 13413 13655 14121
refl 14103
law 14123
subst 14106 14102 13413 14122 14124
spec 7687 3889 7689
subst 14101 14103 13414 14125 14126
refl 14098
law 14128
subst 14100 14092 13414 14127 14129
+ 1 14095
= 14096 14131
= 14094 1
* 1 153
* 5 151
= 14135 59
refl 14134
law 14137
subst 14136 153 6915 6931 14138
spec 7687 5 7689
subst 14133 14134 13410 14139 14140
refl 14093
law 14142
subst 14132 14091 13410 14141 14143
subst 14097 14098 14056 14130 14144
* 3877 25
+ 14094 7685
= 14146 14147
* 3878 8
* 3878 5
* 3878 1
+ 14150 14151
= 14149 14152
all 14153
spec 74 1048 2004
spec 14154 5 14155
spec 14148 3889 14156
subst 14090 14093 14056 14145 14157
refl 14087
law 14159
subst 14089 14081 14056 14158 14160
+ 1 14084
= 14085 14162
refl 14082
law 14164
subst 14163 13800 13790 13805 14165
subst 14086 14087 14057 14161 14166
* 13907 1
+ 59 7685
= 14168 14169
spec 79 1048 12882
spec 14170 13471 14171
subst 14055 14082 14057 14167 14172
subst 14055 14057 13912 14080 14173
refl 14052
law 14175
subst 14054 14046 13912 14174 14176
+ 1 14049
= 14050 14178
= 14048 1
* 51 3889
+ 238 14181
* 51 4844
+ 8474 14183
= 14184 1
+ 5 14181
+ 17 14183
= 14187 25
spec 56 3889 2004
refl 14186
law 14190
subst 14188 14181 3889 14189 14191
+ 1 14183
= 14184 14193
spec 56 5 2004
refl 14182
law 14196
subst 14194 238 5 14195 14197
subst 14185 14186 13471 14192 14198
* 51 25
+ 8474 55
= 14200 14201
* 51 8
+ 238 55
= 14203 14204
all 14205
spec 74 51 2004
spec 14206 5 14207
spec 14202 3889 14208
subst 14180 14182 13471 14199 14209
refl 14047
law 14211
subst 14179 14045 13471 14210 14212
subst 14051 14052 13913 14177 14213
* 13908 1
+ 55 14168
= 14215 14216
spec 12971 13904 12972
spec 14217 13471 14218
subst 13910 14047 13913 14214 14219
subst 13910 13913 13835 14044 14220
* 13905 522
* 13908 13406
= 14223 14215
refl 14222
law 14225
subst 14224 522 13471 13813 14226
* 1 13406
= 13407 14228
= 743 1
+ 13904 51
+ 13907 51
= 14232 1
+ 51 1048
+ 1 14234
+ 5 309
+ 51 8
= 14236 14237
spec 34 1 2004
spec 33 51 14239
spec 14238 1048 14240
+ 1048 51
+ 1 14242
+ 3877 51
+ 5 14244
= 14245 8
+ 3877 1
+ 1 3877
= 14247 14248
spec 15 1048 2004
spec 14249 51 14250
refl 14243
law 14252
subst 14246 14242 14234 14251 14253
+ 13907 1
+ 5 14247
= 14255 14256
spec 22 1048 12754
spec 14257 51 14258
subst 14233 14243 14235 14254 14259
subst 14233 14235 13905 14241 14260
s 13904
= 1 14232
+ 13904 0
s 14264
+ 13907 0
s 14266
= 14267 198
add0 13904
law 14269
refl 14265
law 14271
subst 14268 14264 13904 14270 14272
addS 13904 0
law 14274
subst 14233 14265 14262 14273 14275
refl 14231
law 14277
subst 14263 14231 14262 14276 14278
= 743 198
= 645 1
* 7751 1
* 7807 5
= 14283 1
+ 55 331
+ 238 5160
= 14286 1
+ 1 331
+ 5 5160
= 14289 8
refl 14288
law 14291
subst 14290 331 1048 7692 14292
+ 1 5160
= 14286 14294
refl 14285
law 14296
subst 14295 55 1 3123 14297
subst 14287 14288 13904 14293 14298
* 7807 1
+ 55 1418
= 14300 14301
spec 12971 117 12972
spec 14302 1 14303
subst 14284 14285 13904 14299 14304
= 645 64
refl 381
law 14307
subst 14306 376 7751 13783 14308
subst 14281 14282 13904 14305 14309
refl 521
law 14311
subst 14280 381 13904 14310 14312
subst 14230 14262 14231 14279 14313
subst 14230 14231 13905 14261 14314
refl 523
law 14316
subst 14229 521 13905 14315 14317
subst 13903 14222 13906 14227 14318
subst 13903 13906 13835 14221 14319
refl 524
law 14321
subst 13902 523 13835 14320 14322
subst 13409 13836 13420 13901 14323
subst 13409 13420 528 13831 14324
gen 14325
gen 14326
gen 14327
gen 14328
mp 533 13405 14329
intro 14330
imp 500 12177
all 14332
imp 14333 89
all 14334
imp 14335 89
imp 209 14336
all 14337
spec 14337 1 2004
spec 97 1 2004
mp 97 14339 14340
intro 14341
imp 380 12177
all 14343
imp 14344 89
all 14345
imp 14346 89
imp 456 14347
imp 14337 14348
all 14349
= 7 0
imp 14351 89
all 14352
imp 14353 89
imp 14354 511
all 14355
imp 14356 89
all 14357
imp 14358 89
imp 102 14359
ind 14337
* 6 117
s 14362
* 14363 1
* 258 0
s 14365
= 14364 14366
imp 14367 89
all 14368
imp 14369 89
imp 14354 14370
all 14371
spec 14357 0 2004
spec 186 1 2004
imp 102 191
imp 256 14375
= 742 17
imp 14377 89
all 14378
imp 14379 89
imp 113 8584
imp 14380 14381
all 14382
spec 130 198 2004
spec 14383 0 14384
spec 14376 1 14385
mp 14354 14386 2004
mp 102 14387 5169
mp 185 14374 14388
intro 14389
dne 14390
intro 14391
gen 14392
mp 14372 14373 14393
intro 14394
intro 14395
mp 14360 14361 14396
spec 11374 5 11375
mp 107 14398 11377
mp 456 14399 2004
mp 209 2004 14400
= 7 638
imp 14402 89
all 14403
imp 14404 89
* 10855 17
s 14406
= 12187 14407
imp 14408 89
all 14409
imp 14410 89
imp 14405 14411
all 14412
imp 14413 89
all 14414
imp 14415 89
* 461 5
= 14417 12381
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
= 118 117
imp 14424 89
all 14425
imp 14426 89
* 591 5
= 14428 12392
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 12168 14435
imp 12320 14436
imp 10853 14437
imp 4610 14438
imp 10420 5435
imp 322 14440
all 14441
* 762 5
s 12417
= 14443 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 456 14451
imp 10980 14452
imp 14442 14453
imp 10899 14454
all 14455
= 309 596
imp 14457 89
all 14458
imp 14459 89
imp 441 5456
imp 322 14461
all 14462
* 795 5
* 10141 1
s 14465
= 14464 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 456 14473
imp 452 14474
imp 14463 14475
imp 14460 14476
all 14477
all 14478
spec 477 117 2004
spec 14479 17 14480
spec 14456 17 14481
spec 14439 5 14482
mp 437 14483 2004
mp 448 14484 2004
spec 97 17 2004
mp 14427 14485 14486
mp 817 14487 2004
= 7 640
imp 14489 89
all 14490
imp 14491 89
* 12522 17
s 14493
= 12554 14494
imp 14495 89
all 14496
imp 14497 89
imp 14492 14498
all 14499
imp 14500 89
all 14501
imp 14502 89
= 7 866
imp 14504 89
all 14505
imp 14506 89
* 11124 1
* 11155 17
s 14509
= 14508 14510
imp 14511 89
all 14512
imp 14513 89
imp 14507 14514
all 14515
imp 14516 89
all 14517
imp 14518 89
* 132 14494
+ 14520 17
* 12522 14521
s 14522
= 12554 14523
imp 14524 89
all 14525
imp 14526 89
imp 14492 14527
all 14528
* 17 12381
+ 14530 1
spec 14517 14531 2004
* 795 1
= 14533 5
imp 14534 89
all 14535
imp 14536 89
s 12631
* 12236 14538
* 117 14538
+ 14540 5
* 10855 14541
s 14542
= 1 14523
* 12522 1
s 14545
* 132 14546
+ 14547 1
* 12522 14548
s 14549
* 12524 14546
= 14550 14551
* 11155 1
s 14553
* 5 14554
+ 14555 1
* 11155 14556
s 14557
* 11155 5
s 14559
* 14560 14554
= 14558 14561
all 14562
spec 488 10855 2004
spec 14563 117 14564
spec 14552 5 14565
refl 14543
law 14567
subst 14544 14543 14539 14566 14568
imp 2745 89
* 12524 14494
= 12554 14571
imp 14572 89
all 14573
imp 14574 89
* 11155 272
s 14576
= 14533 14577
imp 14578 89
all 14579
imp 14580 89
* 14577 5
= 14533 14582
imp 14583 89
all 14584
imp 14585 89
imp 14581 14586
= 12474 17
imp 14588 89
all 14589
imp 14590 89
= 12474 69
imp 14592 89
all 14593
imp 14594 89
imp 14591 14595
all 14596
* 198 589
s 14598
spec 342 14599 2004
spec 14597 12236 14600
spec 14587 14538 14601
= 7 272
imp 14603 89
all 14604
imp 14605 89
= 14508 14577
imp 14607 89
all 14608
imp 14609 89
imp 12551 14610
spec 14611 1 2004
spec 214 132 12120
spec 345 1 2004
spec 344 132 14614
mp 14492 14615 2004
mp 5414 14613 14616
mp 14570 14617 2004
mp 14606 14612 14618
mp 12558 14602 14619
mp 14575 2004 14620
intro 14621
* 11155 117
s 14623
* 14577 14624
= 14508 14625
imp 14626 89
all 14627
imp 14628 89
subst 1825 1 132 2004 2031
* 866 767
s 14631
* 14632 1
= 14633 5
imp 14634 89
all 14635
imp 14636 89
* 14538 12236
= 1 14571
* 12524 1
* 1 12524
= 14640 14641
spec 66 12236 2004
spec 14642 14538 14643
refl 14539
law 14645
subst 14639 14539 14638 14644 14646
* 10111 1
= 14648 14494
imp 14649 89
all 14650
imp 14651 89
= 14633 14624
imp 14653 89
all 14654
imp 14655 89
* 14624 5
= 14633 14657
imp 14658 89
all 14659
imp 14660 89
imp 14656 14661
* 1286 800
s 14663
* 14664 1
= 14665 17
imp 14666 89
all 14667
imp 14668 89
= 14665 69
imp 14670 89
all 14671
imp 14672 89
imp 14669 14673
all 14674
spec 342 10082 2004
spec 14675 14538 14676
spec 14662 12236 14677
* 10082 17
= 14679 14538
spec 14650 17 2004
mp 14680 14681 2004
intro 14682
mp 14652 14678 14683
subst 14637 14638 14539 14647 14684
subst 14629 132 1 14630 14685
mp 14575 2004 14686
intro 14687
mp 14570 14622 14688
intro 14689
dne 14690
subst 14537 14539 14543 14569 14691
intro 14692
gen 14693
mp 14529 14532 14694
intro 14695
mp 14519 2004 14696
intro 14697
gen 14698
mp 14420 2004 14699
intro 14700
dne 14701
mp 14503 2004 14702
intro 14703
gen 14704
mp 14423 14488 14705
intro 14706
dne 14707
mp 14416 2004 14708
intro 14709
gen 14710
mp 14335 14401 14711
intro 14712
dne 14713
intro 14714
intro 14715
gen 14716
mp 14350 14397 14717
mp 14338 14342 14718
intro 14719
intro 14720
gen 14721
gen 14722
mp 520 14331 14723
intro 14724
s 153
* 17 14726
+ 14727 5
* 117 14728
s 14729
= 14730 1
* 17 17
* 5 14732
* 1 14733
+ 1369 3881
+ 14734 14735
+ 51 14736
s 426
* 14738 14726
= 1 14739
= 14739 1
+ 51 3881
+ 51 1369
* 14742 14743
+ 51 3889
+ 51 6915
* 14745 14746
= 14747 1
+ 14734 3881
+ 14743 14749
* 5 13413
+ 14751 3889
+ 14746 14752
= 14753 1
+ 1369 14749
+ 51 14755
+ 6915 14752
+ 51 14757
= 14758 309
+ 14751 1
+ 6915 14760
+ 6915 1
+ 14751 14762
= 14761 14763
+ 6900 8
+ 6900 1
+ 5 14766
= 14765 14767
all 14768
spec 34 1369 2004
spec 14769 14734 14770
spec 14764 3881 14771
refl 14756
law 14773
subst 14759 14755 14736 14772 14774
+ 14746 1
+ 51 14762
= 14776 14777
+ 12967 1
= 14779 14237
all 14780
spec 23 51 2004
spec 14781 1369 14782
spec 14778 14749 14783
subst 14754 14756 14737 14775 14784
* 51 14743
* 3881 14743
+ 14786 14787
* 51 14746
* 3889 14746
+ 14789 14790
= 14791 1
+ 14743 14787
+ 14746 14790
= 14794 14776
= 14790 1
+ 3881 14734
+ 3889 1
+ 1 3889
= 14798 14799
spec 15 3881 2004
spec 14800 14734 14801
* 3881 1369
+ 13713 14803
* 3889 51
* 3889 6915
+ 14805 14806
= 14807 1
+ 3881 14803
+ 3889 14806
= 14810 14798
= 14806 1
* 1 14732
* 5 14813
* 5 13412
* 17 14815
= 14816 1
* 64 14732
spec 13722 14732 13723
* 59 14732
* 69 13412
* 1 13412
= 14821 14822
= 70 1369
spec 66 5 2004
spec 14824 1 14825
refl 14820
law 14827
subst 14823 59 64 14826 14828
= 1 14821
spec 6923 1 6924
spec 84 14732 14831
subst 14830 14820 14814 14832 14828
subst 14817 14820 14818 14829 14833
subst 14817 14818 14734 14819 14834
* 17 1369
* 5 14836
* 117 6915
* 17 14838
= 14839 70
= 14838 1
* 1369 17
* 6915 1
* 5 331
= 14843 14844
spec 85 17 7688
spec 14845 17 14846
* 70 17
* 153 117
= 14849 1048
spec 3883 1 3884
refl 14848
law 14852
subst 14850 70 1369 14851 14853
= 1 14849
spec 13652 1 13653
spec 6922 17 14856
subst 14855 14848 14836 14857 14853
subst 14841 14848 14842 14854 14858
subst 14841 14842 14813 14847 14859
refl 14837
law 14861
subst 14840 14836 14813 14860 14862
* 17 331
= 13740 14864
spec 6923 17 6924
spec 14865 1369 14866
subst 14812 14837 14814 14863 14867
subst 14812 14814 14734 14835 14868
refl 14809
law 14870
subst 14811 14803 14734 14869 14871
+ 1 14806
= 14807 14873
spec 53 3881 2004
refl 14804
law 14876
subst 14874 13713 3881 14875 14877
subst 14808 14809 14797 14872 14878
* 3889 309
+ 14805 13740
= 14880 14881
* 4844 8
+ 6908 13649
= 14883 14884
all 14885
spec 74 3881 2004
spec 14886 51 14887
spec 14882 1369 14888
subst 14796 14804 14797 14879 14889
subst 14796 14797 14749 14802 14890
refl 14793
law 14892
subst 14795 14787 14749 14891 14893
+ 1 14790
= 14791 14895
= 14789 1
* 51 1369
+ 2872 14898
* 51 6915
+ 2872 14900
= 14901 1
+ 51 14898
+ 51 14900
= 14904 309
spec 56 1369 2004
refl 14903
law 14907
subst 14905 14898 1369 14906 14908
+ 1 14900
= 14901 14910
refl 14899
law 14912
subst 14911 2872 51 2873 14913
subst 14902 14903 14743 14909 14914
* 51 309
+ 2872 55
= 14916 14917
spec 14206 51 14207
spec 14918 1369 14919
subst 14897 14899 14743 14915 14920
refl 14788
law 14922
subst 14896 14786 14743 14921 14923
subst 14792 14793 14750 14894 14924
* 14745 1
+ 55 13740
= 14926 14927
spec 12971 3881 12972
spec 14928 14743 14929
subst 14748 14788 14750 14925 14930
subst 14748 14750 14737 14785 14931
* 14742 479
* 14745 14726
= 14934 14926
= 14726 1
+ 1369 51
+ 1 6915
= 14762 14938
spec 15 1369 2004
spec 14939 51 14940
s 1369
+ 6915 51
= 1 14943
= 14943 1
+ 1369 0
s 14946
+ 6915 0
s 14948
= 14949 198
add0 1369
law 14951
refl 14947
law 14953
subst 14950 14946 1369 14952 14954
addS 1369 0
law 14956
subst 14945 14947 14942 14955 14957
refl 14937
law 14959
subst 14944 14937 14942 14958 14960
= 14726 198
refl 479
law 14963
subst 14962 70 1369 14851 14964
subst 14936 14942 14937 14961 14965
subst 14936 14937 14743 14941 14966
refl 14933
law 14968
subst 14935 479 14743 14967 14969
* 1 14726
= 14739 14971
= 14738 1
+ 3881 51
spec 14800 51 14801
s 3881
+ 3889 51
= 1 14977
= 14977 1
+ 3881 0
s 14980
+ 3889 0
s 14982
= 14983 198
add0 3881
law 14985
refl 14981
law 14987
subst 14984 14980 3881 14986 14988
addS 3881 0
law 14990
subst 14979 14981 14976 14989 14991
refl 14974
law 14993
subst 14978 14974 14976 14992 14994
= 14738 198
refl 484
law 14997
subst 14996 69 3881 3885 14998
subst 14973 14976 14974 14995 14999
subst 14973 14974 14742 14975 15000
refl 485
law 15002
subst 14972 484 14742 15001 15003
subst 14741 14933 14744 14970 15004
subst 14741 14744 14737 14932 15005
subst 14740 485 14737 15006 15003
+ 14736 51
+ 6915 3889
+ 14751 15009
+ 15010 51
= 15011 1
+ 51 14735
+ 14734 15013
+ 14751 309
+ 51 14760
= 15015 15016
* 17 13434
+ 15018 8
+ 15018 1
+ 5 15020
= 15019 15021
all 15022
spec 34 14734 2004
spec 15023 51 15024
spec 15017 14735 15025
+ 14735 51
+ 14734 15027
+ 15009 51
+ 14751 15029
= 15030 14760
= 15029 1
+ 1369 14742
+ 6915 309
= 15034 14777
spec 14769 51 14770
spec 15035 3881 15036
+ 1369 14974
+ 6915 14977
= 15039 14762
refl 15038
law 15041
subst 15040 14974 14742 14975 15042
+ 15009 1
+ 6915 14798
= 15044 15045
+ 6900 5
+ 15047 1
= 15048 14765
all 15049
spec 23 1369 2004
spec 15050 3881 15051
spec 15046 51 15052
subst 15032 15038 15033 15043 15053
subst 15032 15033 15013 15037 15054
refl 15028
law 15056
subst 15031 15027 15013 15055 15057
+ 15010 1
+ 14751 15044
= 15059 15060
+ 15018 5
+ 15062 1
= 15063 15019
all 15064
spec 23 14734 2004
spec 15065 14735 15066
spec 15061 51 15067
subst 15012 15028 15014 15058 15068
subst 15012 15014 14737 15026 15069
s 14736
= 1 15011
+ 14736 0
s 15073
+ 15010 0
s 15075
= 15076 198
add0 14736
law 15078
refl 15074
law 15080
subst 15077 15073 14736 15079 15081
addS 14736 0
law 15083
subst 15012 15074 15071 15082 15084
refl 15008
law 15086
subst 15072 15008 15071 15085 15087
= 14730 198
= 14729 1
* 1 3881
+ 15091 5
+ 1 15092
* 17 15093
* 5 3889
+ 15095 17
+ 5 15096
* 117 15097
= 15098 1
* 17 15092
+ 70 15100
* 117 15096
+ 153 15102
= 15103 1
+ 1369 15100
+ 6915 15102
= 15106 14762
= 15102 1
* 17 15091
+ 15109 69
* 117 15095
+ 15111 426
= 15112 1
+ 14734 69
+ 14751 426
= 15115 14760
refl 15114
law 15117
subst 15116 69 3881 3885 15118
+ 1 426
= 15112 15120
= 15111 1
* 17 3881
* 1 15123
* 5 14102
= 15125 59
= 14102 1
* 3881 17
spec 14865 17 14866
* 69 17
= 14108 1048
refl 15130
law 15132
subst 15131 69 3881 3885 15133
= 1 14108
* 117 70
= 1225 15136
spec 13652 5 13653
spec 15137 17 15138
subst 15135 15130 15123 15139 15133
subst 15127 15130 15128 15134 15140
subst 15127 15128 14733 15129 15141
refl 15124
law 15143
subst 15126 15123 14733 15142 15144
* 1369 3881
spec 14845 3881 14846
* 70 3881
* 153 3889
= 15149 13411
refl 15148
law 15151
subst 15150 70 1369 14851 15152
= 1 15149
spec 6922 3881 14856
subst 15154 15148 15109 15155 15152
subst 15122 15148 15146 15153 15156
subst 15122 15146 15124 15147 15157
subst 15122 15124 14734 15145 15158
refl 15110
law 15160
subst 15121 15109 14734 15159 15161
subst 15113 15114 14749 15119 15162
+ 15095 1
* 117 15164
+ 15111 331
= 15165 15166
spec 13622 15091 13623
spec 15167 5 15168
subst 15108 15110 14749 15163 15169
refl 15105
law 15171
subst 15107 15100 14749 15170 15172
+ 1 15102
= 15103 15174
refl 15101
law 15176
subst 15175 70 1369 14851 15177
subst 15104 15105 14755 15173 15178
spec 13622 1 13623
spec 12820 15092 15180
subst 15099 15101 14755 15179 15181
subst 15099 14755 14736 14772 15182
= 14729 331
= 14728 1
+ 15092 1
+ 15096 5
= 15187 1
+ 15091 13
+ 15095 8
+ 5 15164
= 15190 15191
* 17 4844
+ 15193 8
+ 15193 1
+ 5 15195
= 15194 15196
all 15197
spec 34 15091 2004
spec 15198 1 15199
spec 15192 5 15200
+ 15091 8
+ 15095 18
= 15203 15164
refl 15202
law 15205
subst 15204 8 13 13009 15206
+ 15096 1
+ 15095 25
= 15208 15209
+ 15193 5
+ 15211 1
= 15212 15194
all 15213
spec 23 15091 2004
spec 15214 5 15215
spec 15210 1 15216
subst 15188 15202 15189 15207 15217
subst 15188 15189 15093 15201 15218
= 14728 13
= 14727 1
* 5 14743
* 17 14746
= 15223 1
+ 5 15091
spec 12146 15091 12147
* 5 1369
+ 1876 15227
* 17 6915
+ 12807 15229
= 15230 1
+ 5 15227
+ 17 15229
= 15233 25
= 15229 1
* 64 17
spec 13722 17 13723
* 59 17
* 69 117
= 15239 1048
refl 15238
law 15241
subst 15240 59 64 14826 15242
= 1 15239
spec 84 17 14831
subst 15244 15238 15227 15245 15242
subst 15235 15238 15236 15243 15246
subst 15235 15236 15091 15237 15247
refl 15232
law 15249
subst 15234 15227 15091 15248 15250
+ 1 15229
= 15230 15252
refl 15228
law 15254
subst 15253 1876 5 7517 15255
subst 15231 15232 15225 15251 15256
spec 12836 1369 12837
subst 15224 15228 15225 15257 15258
subst 15224 15225 15092 15226 15259
= 14727 70
refl 480
law 15262
subst 15261 479 14743 14967 15263
subst 15221 15222 15092 15260 15264
refl 481
law 15266
subst 15220 480 15092 15265 15267
subst 15185 15186 15093 15219 15268
refl 482
law 15270
subst 15184 481 15093 15269 15271
subst 15090 15094 14736 15183 15272
refl 483
law 15274
subst 15089 482 14736 15273 15275
subst 14731 15071 15008 15088 15276
subst 14731 15008 14737 15070 15277
subst 14731 14737 485 15007 15278
gen 15279
gen 15280
gen 15281
mp 489 14725 15282
intro 15283
* 9460 5
* 10082 1
s 15286
= 15285 15287
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
= 58 272
imp 15295 89
all 15296
spec 10852 198 2004
spec 313 1 2004
mp 313 15298 15299
= 118 132
imp 15301 89
all 15302
imp 15303 89
imp 712 191
imp 10711 15305
spec 14383 17 14384
spec 15306 117 15307
+ 198 5
= 15309 17
spec 498 5 2004
+ 6 17
= 15312 1
+ 51 13
+ 173 5
= 1 15315
= 15315 1
+ 7749 5
= 15318 1
+ 51 18
= 15320 309
refl 14237
law 15322
subst 15321 8 13 13009 15323
+ 7749 1
+ 51 25
= 15325 15326
spec 14781 5 14782
spec 15327 1 15328
subst 15319 14237 15314 15324 15329
= 15315 13
= 173 1
+ 5 51
spec 12146 51 12147
= 1 7777
= 7777 1
+ 5 0
s 15337
= 7785 198
add0 5
law 15340
refl 15338
law 15342
subst 15339 15337 5 15341 15343
addS 5 0
law 15345
subst 15336 15338 6 15344 15346
refl 15333
law 15348
subst 15335 15333 6 15347 15349
subst 15332 15333 12967 15334 15350
refl 7
law 15352
subst 15331 6 12967 15351 15353
subst 15317 14779 15314 15330 15354
subst 15316 7 15314 15355 15353
+ 309 5
spec 14781 1 14782
spec 14780 5 15358
= 15312 42
= 6 1
+ 1 51
spec 15 1 2004
spec 14 51 15363
= 1 15333
= 15333 1
+ 1 0
s 15367
= 15338 198
add0 1
law 15370
refl 15368
law 15372
subst 15369 15367 1 15371 15373
addS 1 0
law 15375
subst 15366 15368 198 15374 15376
refl 15362
law 15378
subst 15365 15362 198 15377 15379
subst 15361 15362 309 15364 15380
refl 15309
law 15382
subst 15360 198 309 15381 15383
subst 15313 15357 15314 15359 15384
subst 15313 15314 7 15356 15385
subst 15313 7 17 2004 15386
mp 15310 15311 15387
intro 15388
mp 500 15308 15389
mp 15304 15390 2004
mp 12168 15300 15391
* 11002 5
s 14648
= 15393 15394
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
* 9460 1
* 9459 9459
* 9459 15403
s 15404
= 15402 15405
imp 15406 89
all 15407
= 309 9459
imp 15409 89
all 15410
imp 15411 89
spec 424 457 2004
= 309 645
imp 15414 89
all 15415
imp 15416 89
imp 322 15417
imp 12328 15418
spec 329 173 2004
spec 15419 272 15420
mp 12324 15421 12359
mp 10899 15422 2004
mp 15412 15413 15423
* 640 767
s 15425
* 15426 5
s 14633
= 15427 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
* 638 17
* 638 11001
* 15436 15437
+ 15438 5
* 11002 15439
= 15440 15394
imp 15441 89
all 15442
imp 15443 89
* 376 9459
* 1895 15445
+ 15446 1
spec 15433 15447 2004
* 9460 15447
* 10082 15446
s 15450
= 15449 15451
spec 15442 15446 2004
= 15440 1
* 9460 15446
+ 15455 15402
* 11002 15438
+ 15457 15393
= 15458 1
+ 15455 15405
* 11001 11001
* 11001 15461
s 15462
+ 15457 15463
= 15464 1
* 590 15446
s 15466
+ 15455 15467
* 10020 15438
s 15469
+ 15457 15470
= 15471 1
+ 9460 590
* 15473 15446
s 15474
+ 11002 10020
* 15476 15438
s 15477
* 1 15438
s 15479
= 15478 15480
= 1 10111
= 10111 1
+ 376 173
* 15484 589
s 15485
+ 638 376
* 15487 596
s 15488
= 15489 1
+ 9459 590
s 15491
= 1 15476
+ 11002 1
+ 11001 1
s 15495
= 15494 15496
spec 11 9459 2004
spec 15497 590 15498
refl 15473
law 15500
subst 15493 15473 15492 15499 15501
= 15489 198
* 15487 1
+ 648 381
= 15504 15505
+ 640 5
* 15507 1
+ 11600 59
= 15508 15509
all 15510
spec 80 376 2004
spec 15511 173 15512
spec 15506 589 15513
refl 15486
law 15515
subst 15503 15485 15491 15514 15516
subst 15490 15492 15473 15502 15517
s 4217
= 10111 15519
+ 376 17
s 15521
= 1 15487
addS 376 17
law 15524
refl 15484
law 15526
subst 15523 15484 15522 15525 15527
= 640 198
+ 638 117
= 1 15530
refl 15521
law 15532
subst 15531 15521 132 2004 15533
refl 638
law 15535
subst 15529 132 15521 15534 15536
subst 12978 15522 15484 15528 15537
refl 10082
law 15539
subst 15520 638 15484 15538 15540
subst 15483 15486 15473 15518 15541
subst 15482 10082 15473 15542 15540
refl 15475
law 15544
subst 15481 15473 10082 15543 15545
+ 15455 15466
s 15547
+ 15457 15469
s 15549
= 15550 198
= 1 15477
* 15476 1
* 11002 1
* 10020 1
+ 15554 15555
= 15553 15556
+ 15426 5
* 15558 1
* 15426 1
+ 15560 59
= 15559 15561
all 15562
spec 80 9460 2004
spec 15563 590 15564
spec 15557 15446 15565
refl 15474
law 15567
subst 15552 15474 15547 15566 15568
refl 15548
law 15570
subst 15551 15547 15474 15569 15571
addS 15455 15466
law 15573
subst 15472 15548 15475 15572 15574
subst 15472 15475 15451 15546 15575
+ 15457 198
= 15464 15577
= 1 15469
= 15469 1
* 173 1895
* 589 15445
* 15581 15582
* 596 15437
* 1 15584
= 15585 15462
* 376 15436
= 1 15587
= 15587 1
* 173 5
* 376 15590
* 376 17
* 638 15592
= 15593 648
refl 15591
law 15595
subst 15594 15590 589 2004 15596
+ 15095 6915
+ 3881 15598
+ 5 15599
= 1 15593
= 15593 1
+ 5 3881
* 7751 15603
* 7807 13415
= 15605 1
+ 15603 15598
+ 13415 1
+ 17 14798
= 15608 15609
spec 12712 3881 12713
spec 15610 15598 15611
* 51 15603
* 117 15603
+ 15613 15614
* 51 13415
* 132 13415
+ 15616 15617
= 15618 1
+ 15603 15614
+ 13415 15617
= 15621 15608
= 15617 1
+ 6915 15095
+ 1 6900
= 14766 15625
spec 15 6915 2004
spec 15626 15095 15627
* 117 3881
+ 153 15629
* 132 3889
+ 151 15631
= 15632 1
+ 6915 15629
+ 6900 15631
= 15635 14766
= 15631 1
* 5 426
* 17 6898
= 15639 70
refl 15638
law 15641
subst 15640 426 3889 13809 15642
* 6915 17
spec 6919 17 6925
* 153 17
* 151 117
= 15647 1048
refl 15646
law 15649
subst 15648 153 6915 6931 15650
= 1 15647
spec 6937 17 6944
subst 15652 15646 15629 15653 15650
subst 15637 15646 15644 15651 15654
subst 15637 15644 15638 15645 15655
subst 15637 15638 15095 15643 15656
refl 15634
law 15658
subst 15636 15629 15095 15657 15659
+ 1 15631
= 15632 15661
refl 15630
law 15663
subst 15662 153 6915 6931 15664
subst 15633 15634 15624 15660 15665
* 132 25
+ 151 1418
= 15667 15668
* 272 8
+ 6938 1273
= 15670 15671
all 15672
spec 74 117 2004
spec 15673 5 15674
spec 15669 3881 15675
subst 15623 15630 15624 15666 15676
subst 15623 15624 15598 15628 15677
refl 15620
law 15679
subst 15622 15614 15598 15678 15680
+ 1 15617
= 15618 15682
= 15616 1
* 51 3881
+ 238 15685
+ 8474 14181
= 15687 1
+ 5 15685
+ 17 14181
= 15690 25
spec 56 3881 2004
refl 15689
law 15693
subst 15691 15685 3881 15692 15694
+ 1 14181
= 15687 15696
refl 15686
law 15698
subst 15697 238 5 14195 15699
subst 15688 15689 15603 15695 15700
spec 14202 3881 14208
subst 15684 15686 15603 15701 15702
refl 15615
law 15704
subst 15683 15613 15603 15703 15705
subst 15619 15620 15607 15681 15706
spec 14302 15603 14303
subst 15606 15615 15607 15707 15708
subst 15606 15607 15600 15612 15709
* 7751 15590
* 7807 15592
= 15712 14300
= 15592 1
* 7749 5
* 7751 17
= 15716 1
+ 238 69
+ 8474 426
= 15719 1
+ 5 69
+ 17 426
= 15722 25
refl 15721
law 15724
subst 15723 69 3881 3885 15725
= 15719 15120
refl 15718
law 15728
subst 15727 238 5 14195 15729
subst 15720 15721 15603 15726 15730
= 14282 14285
spec 12971 17 12972
spec 15732 5 15733
subst 15717 15718 15603 15731 15734
= 15592 1369
refl 15590
law 15737
subst 15736 173 7749 7797 15738
subst 15714 15715 15603 15735 15739
refl 15711
law 15741
subst 15713 15590 15603 15740 15742
* 1 15592
= 15593 15744
subst 15745 376 7751 13783 15596
subst 15602 15711 15604 15743 15746
subst 15602 15604 15600 15710 15747
subst 15601 15591 15600 15748 15596
+ 5 6915
* 7749 15750
+ 17 6900
* 7751 15752
= 15753 1
+ 3881 15095
+ 15750 15755
+ 3889 15193
+ 15752 15757
= 15758 1
+ 6915 15755
+ 5 15760
+ 6900 15757
+ 17 15762
= 15763 25
= 15762 1
+ 3881 15624
+ 6900 15193
+ 3889 15767
= 15768 14798
refl 15766
law 15770
subst 15769 15624 15598 15628 15771
+ 6900 14798
+ 3889 14766
= 15773 15774
+ 874 8
+ 874 1
+ 5 15777
= 15776 15778
all 15779
spec 34 6915 2004
spec 15780 3881 15781
spec 15775 15095 15782
subst 15765 15766 15599 15772 15783
refl 15761
law 15785
subst 15764 15760 15599 15784 15786
+ 15752 1
+ 17 14766
= 15788 15789
spec 12712 6915 12713
spec 15790 15755 15791
subst 15759 15761 15600 15787 15792
* 51 15750
* 17 15750
+ 15794 15795
* 51 15752
* 117 15752
+ 15797 15798
= 15799 1
+ 15750 15795
+ 15752 15798
= 15802 15788
= 15798 1
+ 69 15229
* 117 6900
+ 426 15806
= 15807 1
+ 3881 15229
+ 3889 15806
= 15810 14798
= 15806 1
* 3881 117
spec 14865 117 14866
* 426 132
= 15815 3219
refl 15239
law 15817
subst 15816 69 3881 3885 15818
= 1 15815
spec 15137 117 15138
subst 15820 15239 15229 15821 15818
subst 15812 15239 15813 15819 15822
subst 15812 15813 15095 15814 15823
refl 15809
law 15825
subst 15811 15229 15095 15824 15826
+ 1 15806
= 15807 15828
refl 15805
law 15830
subst 15829 69 3881 3885 15831
subst 15808 15809 15755 15827 15832
* 117 25
+ 426 331
= 15834 15835
spec 13622 5 13623
spec 15836 6915 15837
subst 15804 15805 15755 15833 15838
refl 15801
law 15840
subst 15803 15795 15755 15839 15841
+ 1 15798
= 15799 15843
= 15797 1
+ 238 14900
* 51 6900
+ 8474 15847
= 15848 1
+ 5 14900
+ 17 15847
= 15851 25
spec 56 6915 2004
refl 15850
law 15854
subst 15852 14900 6915 15853 15855
+ 1 15847
= 15848 15857
refl 15846
law 15859
subst 15858 238 5 14195 15860
subst 15849 15850 15750 15856 15861
spec 14202 6915 14208
subst 15845 15846 15750 15862 15863
refl 15796
law 15865
subst 15844 15794 15750 15864 15866
subst 15800 15801 15756 15842 15867
spec 15732 15750 15733
subst 15754 15796 15756 15868 15869
subst 15754 15756 15600 15793 15870
* 7749 1895
* 7751 15436
= 15873 14282
= 15436 1
* 7751 5
* 7807 17
= 15877 1
+ 238 153
+ 8474 151
= 15880 1
+ 5 153
+ 17 151
= 15883 25
refl 15882
law 15885
subst 15884 153 6915 6931 15886
+ 1 151
= 15880 15888
refl 15879
law 15890
subst 15889 238 5 14195 15891
subst 15881 15882 15750 15887 15892
spec 14302 5 14303
subst 15878 15879 15750 15893 15894
= 15436 1369
refl 1895
law 15897
subst 15896 376 7751 13783 15898
subst 15875 15876 15750 15895 15899
refl 15872
law 15901
subst 15874 1895 15750 15900 15902
* 1 15436
= 15587 15904
refl 15581
law 15906
subst 15905 173 7749 7797 15907
subst 15589 15872 15751 15903 15908
subst 15589 15751 15600 15871 15909
subst 15589 15600 15591 15749 15910
subst 15589 15591 9459 15597 15911
subst 15588 15581 9459 15912 15907
* 11001 1
= 15914 15462
= 1 15584
= 15584 1
* 589 376
* 15918 9459
* 596 638
* 15920 11001
* 1 11001
= 15921 15922
= 2302 4217
spec 66 589 2004
spec 15924 376 15925
refl 15919
law 15927
subst 15923 15918 9459 15926 15928
= 1 15921
* 15920 1
* 596 648
= 15931 15932
* 767 5
* 15934 1
* 767 59
= 15935 15936
all 15937
spec 86 589 2004
spec 15938 376 15939
spec 15933 9459 15940
subst 15930 15919 15582 15941 15928
subst 15917 15919 15403 15929 15942
refl 15582
law 15944
subst 15916 15582 15403 15943 15945
refl 15404
law 15947
subst 15915 15403 15582 15946 15948
subst 15586 9459 15581 15913 15949
* 15436 1
* 10020 15951
* 15587 2302
= 15952 15953
* 10066 59
* 645 2395
= 15955 15956
all 15957
* 8388 59
* 1021 70
= 15959 15960
all 15961
all 15962
spec 432 173 2004
spec 15963 589 15964
spec 15958 1895 15965
spec 15954 15445 15966
subst 15580 15583 15404 15950 15967
refl 15466
law 15969
subst 15579 15466 15404 15968 15970
refl 15460
law 15972
subst 15578 15404 15466 15971 15973
subst 15465 15468 15451 15576 15974
+ 15457 1
= 15458 15976
refl 15456
law 15978
subst 15977 15402 15405 2004 15979
subst 15459 15460 15451 15975 15980
+ 15438 1
* 11002 15982
+ 15457 15554
= 15983 15984
* 15426 8
+ 15427 15560
= 15986 15987
all 15988
spec 74 9460 2004
spec 15989 15446 15990
spec 15985 1 15991
subst 15454 15456 15451 15981 15992
mp 15452 15453 15993
intro 15994
mp 15444 15448 15995
intro 15996
mp 15435 2004 15997
intro 15998
gen 15999
mp 15408 15424 16000
intro 16001
dne 16002
mp 15401 2004 16003
intro 16004
gen 16005
mp 15297 15392 16006
intro 16007
dne 16008
mp 15294 2004 16009
intro 16010
gen 16011
mp 455 2004 16012
intro 16013
dne 16014
intro 16015
intro 16016
intro 16017
intro 16018
gen 16019
gen 16020
gen 16021
gen 16022
mp 478 15284 16023
intro 16024
* 6898 69
= 16026 1
* 117 83
* 117 69
* 132 16029
= 16030 1
* 117 13721
* 151 153
= 1 16033
spec 6937 70 6944
refl 428
law 16036
subst 16034 428 16032 16035 16037
= 16030 1418
= 16029 1
* 17 153
= 1 16041
= 16041 1
= 16041 70
refl 13721
law 16045
subst 16044 70 1369 14851 16046
subst 16043 15227 15091 15248 16047
subst 16042 13721 15091 16048 16046
* 17 64
= 15629 1
* 1 69
= 15638 59
refl 16052
law 16054
subst 16053 69 3881 3885 16055
* 1369 5
spec 14845 5 14846
* 70 5
= 15646 1369
refl 16059
law 16061
subst 16060 70 1369 14851 16062
= 1 15646
spec 6922 5 14856
subst 16064 16059 16050 16065 16062
subst 16051 16059 16057 16063 16066
subst 16051 16057 16052 16058 16067
subst 16051 16052 15091 16056 16068
= 16029 331
refl 83
law 16071
subst 16070 59 64 14826 16072
subst 16040 16050 15091 16069 16073
subst 16040 15091 13721 16049 16074
refl 16028
law 16076
subst 16039 83 13721 16075 16077
subst 16031 16032 428 16038 16078
spec 14117 59 14118
subst 16027 16028 428 16079 16080
gen 16081
gen 16082
gen 16083
gen 16084
mp 433 16025 16085
intro 16086
spec 415 1 2004
mp 322 16088 2004
* 173 1
* 17 14732
s 16091
= 16090 16092
imp 16093 89
all 16094
imp 16095 89
s 59
* 6 16097
= 16098 419
spec 16094 16097 2004
s 64
* 198 16101
* 1 1
* 1 16103
s 16104
= 16102 16105
subst 1612 5 198 2004 3117
* 6 5
s 16108
* 9700 16109
= 16110 1
+ 16103 16104
+ 16103 16112
+ 16103 16113
+ 1 16114
+ 1 16115
+ 1 16116
+ 51 16117
+ 51 16118
* 198 198
* 198 16120
s 16121
* 6 6
* 6 16123
s 16124
= 1 16125
= 16125 1
+ 16118 51
+ 417 418
+ 417 16129
+ 417 16130
+ 5 16131
+ 5 16132
+ 5 16133
+ 51 16134
+ 16135 51
= 16136 1
+ 16117 51
+ 51 16138
+ 16134 51
+ 51 16140
= 16141 309
= 16140 1
+ 51 16116
+ 1 16144
spec 14238 16116 14240
+ 16116 51
+ 1 16147
+ 16133 51
+ 5 16149
= 16150 8
= 16149 1
+ 51 16115
+ 1 16153
spec 14238 16115 14240
+ 16115 51
+ 1 16156
+ 16132 51
+ 5 16158
= 16159 8
= 16158 1
+ 51 16114
+ 1 16162
spec 14238 16114 14240
+ 16114 51
+ 1 16165
+ 16131 51
+ 5 16167
= 16168 8
= 16167 1
+ 51 16113
+ 16103 16171
+ 417 309
+ 417 1
+ 51 16174
= 16173 16175
+ 14732 8
+ 14732 1
+ 5 16178
= 16177 16179
all 16180
spec 34 16103 2004
spec 16181 51 16182
spec 16176 16113 16183
+ 16113 51
+ 16103 16185
+ 16130 51
+ 417 16187
= 16188 16174
= 16187 1
+ 51 16112
+ 16103 16191
spec 16176 16112 16183
+ 16112 51
+ 16103 16194
+ 16129 51
+ 417 16196
= 16197 16174
= 16196 1
+ 51 16104
+ 16103 16200
spec 16176 16104 16183
+ 16104 51
+ 16103 16203
+ 418 51
+ 417 16205
= 16206 16174
+ 418 1
+ 1 418
= 16208 16209
spec 15 16104 2004
spec 16210 51 16211
refl 16204
law 16213
subst 16207 16203 16200 16212 16214
+ 16129 1
+ 417 16208
= 16216 16217
+ 14732 5
+ 16219 1
= 16220 16177
all 16221
spec 23 16103 2004
spec 16222 16104 16223
spec 16218 51 16224
subst 16199 16204 16201 16215 16225
subst 16199 16201 16191 16202 16226
refl 16195
law 16228
subst 16198 16194 16191 16227 16229
+ 16130 1
+ 417 16216
= 16231 16232
spec 16222 16112 16223
spec 16233 51 16234
subst 16190 16195 16192 16230 16235
subst 16190 16192 16171 16193 16236
refl 16186
law 16238
subst 16189 16185 16171 16237 16239
+ 16131 1
+ 417 16231
= 16241 16242
spec 16222 16113 16223
spec 16243 51 16244
subst 16170 16186 16172 16240 16245
subst 16170 16172 16162 16184 16246
refl 16166
law 16248
subst 16169 16165 16162 16247 16249
+ 16132 1
+ 5 16241
= 16251 16252
spec 22 16114 12754
spec 16253 51 16254
subst 16161 16166 16163 16250 16255
subst 16161 16163 16153 16164 16256
refl 16157
law 16258
subst 16160 16156 16153 16257 16259
+ 16133 1
+ 5 16251
= 16261 16262
spec 22 16115 12754
spec 16263 51 16264
subst 16152 16157 16154 16260 16265
subst 16152 16154 16144 16155 16266
refl 16148
law 16268
subst 16151 16147 16144 16267 16269
+ 16134 1
+ 5 16261
= 16271 16272
spec 22 16116 12754
spec 16273 51 16274
subst 16143 16148 16145 16270 16275
subst 16143 16145 16118 16146 16276
refl 16139
law 16278
subst 16142 16138 16118 16277 16279
+ 16135 1
+ 51 16271
= 16281 16282
spec 14781 16117 14782
spec 16283 51 16284
subst 16137 16139 16119 16280 16285
s 16118
= 1 16136
+ 16118 0
s 16289
+ 16135 0
s 16291
= 16292 198
add0 16118
law 16294
refl 16290
law 16296
subst 16293 16289 16118 16295 16297
addS 16118 0
law 16299
subst 16137 16290 16287 16298 16300
refl 16128
law 16302
subst 16288 16128 16287 16301 16303
= 16125 198
= 16124 1
+ 1 16103
+ 1 16307
+ 51 16308
* 309 16309
+ 5 417
+ 5 16311
+ 51 16312
* 12967 16313
= 16314 1
+ 1 16113
+ 16309 16316
+ 5 16130
+ 16313 16318
= 16319 1
+ 16308 16316
+ 51 16321
+ 16312 16318
+ 51 16323
= 16324 309
= 16323 1
+ 16307 16316
+ 1 16327
+ 16311 16318
+ 5 16329
= 16330 8
= 16329 1
+ 16103 16316
+ 1 16333
+ 417 16318
+ 5 16335
= 16336 8
+ 417 8
+ 5 16174
= 16338 16339
spec 16181 1 16182
spec 16340 16113 16341
refl 16334
law 16343
subst 16337 16333 16115 16342 16344
+ 16311 1
= 16346 16339
spec 22 16103 12754
spec 16347 16316 16348
subst 16332 16334 16116 16345 16349
refl 16328
law 16351
subst 16331 16327 16116 16350 16352
+ 16312 1
+ 5 16346
= 16354 16355
spec 22 16307 12754
spec 16356 16316 16357
subst 16326 16328 16117 16353 16358
refl 16322
law 16360
subst 16325 16321 16117 16359 16361
+ 16313 1
+ 51 16354
= 16363 16364
spec 14781 16308 14782
spec 16365 16316 16366
subst 16320 16322 16118 16362 16367
* 51 16309
* 1 16309
+ 16369 16370
* 51 16313
* 5 16313
+ 16372 16373
= 16374 1
+ 16309 16370
+ 16313 16373
= 16377 16363
= 16373 1
* 1 16308
+ 52 16380
* 5 16312
+ 1876 16382
= 16383 1
+ 1 16380
+ 5 16382
= 16386 8
= 16382 1
* 1 16307
+ 16103 16389
* 5 16311
+ 417 16391
= 16392 16174
* 5 8
+ 417 59
= 16394 16395
spec 73 1 12857
spec 16396 16103 16397
refl 16390
law 16399
subst 16393 16389 16112 16398 16400
spec 16396 16307 16397
subst 16388 16390 16113 16401 16402
refl 16385
law 16404
subst 16387 16380 16113 16403 16405
+ 1 16382
= 16383 16407
refl 16381
law 16409
subst 16408 52 1 5016 16410
subst 16384 16385 16316 16406 16411
spec 12871 16308 12872
subst 16379 16381 16316 16412 16413
refl 16376
law 16415
subst 16378 16370 16316 16414 16416
+ 1 16373
= 16374 16418
= 16372 1
* 51 16308
+ 2872 16421
* 51 16312
+ 2872 16423
= 16424 1
+ 51 16421
+ 51 16423
= 16427 309
= 16423 1
* 51 16307
+ 55 16430
* 51 16311
+ 238 16432
= 16433 1
+ 1 16430
+ 5 16432
= 16436 8
= 16432 1
* 51 16103
+ 55 16439
* 51 417
+ 238 16441
= 16442 1
+ 1 16439
+ 5 16441
= 16445 8
spec 56 16103 2004
refl 16444
law 16448
subst 16446 16439 16103 16447 16449
+ 1 16441
= 16442 16451
refl 16440
law 16453
subst 16452 55 1 3123 16454
subst 16443 16444 16307 16450 16455
spec 14206 1 14207
spec 14205 16103 16457
subst 16438 16440 16307 16456 16458
refl 16435
law 16460
subst 16437 16430 16307 16459 16461
+ 1 16432
= 16433 16463
refl 16431
law 16465
subst 16464 55 1 3123 16466
subst 16434 16435 16308 16462 16467
spec 14205 16307 16457
subst 16429 16431 16308 16468 16469
refl 16426
law 16471
subst 16428 16421 16308 16470 16472
+ 1 16423
= 16424 16474
refl 16422
law 16476
subst 16475 2872 51 2873 16477
subst 16425 16426 16309 16473 16478
spec 14918 16308 14919
subst 16420 16422 16309 16479 16480
refl 16371
law 16482
subst 16419 16369 16309 16481 16483
subst 16375 16376 16317 16417 16484
spec 12971 1 12972
spec 12970 16309 16486
subst 16315 16371 16317 16485 16487
subst 16315 16317 16118 16368 16488
* 309 16120
* 12967 16123
= 16491 12968
= 16123 1
* 309 309
* 12967 12967
= 16495 1
+ 309 16307
spec 14780 16307 15358
* 1 309
+ 14916 16499
* 51 12967
* 5 12967
+ 16501 16502
= 16503 1
+ 309 16499
+ 12967 16502
= 16506 14779
= 16502 1
+ 52 16103
+ 1876 417
+ 1 417
= 16510 16511
refl 16509
law 16513
subst 16512 52 1 5016 16514
spec 12871 1 12872
subst 16508 16509 16307 16515 16516
refl 16505
law 16518
subst 16507 16499 16307 16517 16519
+ 1 16502
= 16503 16521
= 16501 1
+ 2872 238
= 16524 1
+ 51 55
+ 51 238
= 16527 309
refl 16526
law 16529
subst 16528 55 1 3123 16530
+ 1 238
= 16524 16532
refl 14917
law 16534
subst 16533 2872 51 2873 16535
subst 16525 16526 309 16531 16536
spec 14918 1 14919
subst 16523 14917 309 16537 16538
refl 16500
law 16540
subst 16522 14916 309 16539 16541
subst 16504 16505 16497 16520 16542
spec 12970 309 16486
subst 16496 16500 16497 16543 16544
subst 16496 16497 16309 16498 16545
* 309 198
* 12967 6
= 16548 12968
refl 16547
law 16550
subst 16549 198 309 15381 16551
* 1 6
= 16123 16553
refl 16120
law 16555
subst 16554 198 309 15381 16556
subst 16493 16547 16494 16552 16557
subst 16493 16494 16309 16546 16558
refl 16490
law 16560
subst 16492 16120 16309 16559 16561
* 1 16123
= 16124 16563
refl 16121
law 16565
subst 16564 198 309 15381 16566
subst 16306 16490 16310 16562 16567
subst 16306 16310 16118 16489 16568
refl 16122
law 16570
subst 16305 16121 16118 16569 16571
subst 16127 16287 16128 16304 16572
subst 16127 16128 16119 16286 16573
subst 16126 16122 16119 16574 16571
+ 51 309
+ 51 16307
* 16576 16577
+ 51 12967
+ 51 16311
* 16579 16580
= 16581 1
+ 1 16316
+ 51 16583
+ 16577 16584
+ 5 16318
+ 51 16586
+ 16580 16587
= 16588 1
+ 16307 16584
+ 51 16590
+ 16311 16587
+ 51 16592
= 16593 309
= 16592 1
+ 16103 16584
+ 1 16596
+ 417 16587
+ 5 16598
= 16599 8
= 16598 1
+ 16103 16583
+ 51 16602
+ 417 16586
+ 51 16604
= 16605 309
= 16604 1
spec 16340 16316 16341
subst 16607 16334 16116 16345 16608
refl 16603
law 16610
subst 16606 16602 16116 16609 16611
spec 16176 16583 16183
subst 16601 16603 16144 16612 16613
refl 16597
law 16615
subst 16600 16596 16144 16614 16616
spec 16347 16584 16348
subst 16595 16597 16145 16617 16618
subst 16595 16145 16118 16146 16619
refl 16591
law 16621
subst 16594 16590 16118 16620 16622
+ 16580 1
+ 51 16346
= 16624 16625
spec 14781 16307 14782
spec 16626 16584 16627
subst 16589 16591 16119 16623 16628
* 51 16577
* 309 16577
+ 16630 16631
* 51 16580
* 12967 16580
+ 16633 16634
= 16635 1
+ 16577 16631
+ 16580 16634
= 16638 16624
= 16634 1
+ 1 16112
+ 16577 16641
+ 5 16129
+ 16580 16643
= 16644 1
+ 16307 16641
+ 51 16646
+ 16311 16643
+ 51 16648
= 16649 309
= 16648 1
+ 16103 16641
+ 1 16652
+ 417 16643
+ 5 16654
= 16655 8
spec 16340 16112 16341
refl 16653
law 16658
subst 16656 16652 16316 16657 16659
spec 16347 16641 16348
subst 16651 16653 16583 16660 16661
refl 16647
law 16663
subst 16650 16646 16583 16662 16664
spec 16626 16641 16627
subst 16645 16647 16584 16665 16666
* 1 16577
+ 16630 16668
* 5 16580
+ 16633 16670
= 16671 1
+ 16577 16668
+ 16580 16670
= 16674 16624
= 16670 1
+ 52 16389
+ 1876 16391
= 16678 1
+ 1 16389
+ 5 16391
= 16681 8
refl 16680
law 16683
subst 16682 16389 16112 16398 16684
+ 1 16391
= 16678 16686
refl 16677
law 16688
subst 16687 52 1 5016 16689
subst 16679 16680 16641 16685 16690
spec 12871 16307 12872
subst 16676 16677 16641 16691 16692
refl 16673
law 16694
subst 16675 16668 16641 16693 16695
+ 1 16670
= 16671 16697
= 16633 1
+ 2872 16430
+ 2872 16432
= 16701 1
+ 51 16430
+ 51 16432
= 16704 309
refl 16703
law 16706
subst 16705 16430 16307 16459 16707
= 16701 16463
refl 16700
law 16710
subst 16709 2872 51 2873 16711
subst 16702 16703 16577 16708 16712
spec 14918 16307 14919
subst 16699 16700 16577 16713 16714
refl 16669
law 16716
subst 16698 16630 16577 16715 16717
subst 16672 16673 16642 16696 16718
spec 12970 16577 16486
subst 16640 16669 16642 16719 16720
subst 16640 16642 16584 16667 16721
refl 16637
law 16723
subst 16639 16631 16584 16722 16724
+ 1 16634
= 16635 16726
refl 16632
law 16728
subst 16727 16630 16577 16715 16729
subst 16636 16637 16585 16725 16730
* 16579 1
+ 55 12968
= 16732 16733
spec 12971 309 12972
spec 16734 16577 16735
subst 16582 16632 16585 16731 16736
subst 16582 16585 16119 16629 16737
* 198 1
s 16739
* 16576 16740
* 16579 16109
= 16742 16732
= 16109 1
+ 16307 51
+ 16311 51
= 16746 1
+ 51 16103
+ 1 16748
spec 14238 16103 14240
+ 16103 51
+ 1 16751
+ 417 51
+ 5 16753
= 16754 8
= 16174 16511
spec 15 16103 2004
spec 16756 51 16757
refl 16752
law 16759
subst 16755 16751 16748 16758 16760
spec 16347 51 16348
subst 16747 16752 16749 16761 16762
subst 16747 16749 16577 16750 16763
s 16307
= 1 16746
+ 16307 0
s 16767
+ 16311 0
s 16769
= 16770 198
add0 16307
law 16772
refl 16768
law 16774
subst 16771 16767 16307 16773 16775
addS 16307 0
law 16777
subst 16747 16768 16765 16776 16778
refl 16745
law 16780
subst 16766 16745 16765 16779 16781
= 16109 198
= 16108 1
* 309 1
* 12967 5
= 16786 1
+ 55 16103
+ 238 417
= 16789 16511
refl 16788
law 16791
subst 16790 55 1 3123 16792
spec 12970 1 16486
subst 16787 16788 16307 16793 16794
= 16108 64
refl 16739
law 16797
subst 16796 198 309 15381 16798
subst 16784 16785 16307 16795 16799
refl 16740
law 16801
subst 16783 16739 16307 16800 16802
subst 16744 16765 16745 16782 16803
subst 16744 16745 16577 16764 16804
refl 16741
law 16806
subst 16743 16740 16577 16805 16807
* 1 16109
= 16110 16809
s 198
= 9700 1
+ 309 51
+ 12967 51
= 16814 1
+ 51 15362
+ 51 15333
= 16817 309
refl 16816
law 16819
subst 16818 15362 309 15364 16820
spec 14780 51 15358
subst 16815 16816 16576 16821 16822
s 309
= 1 16814
+ 309 0
s 16826
+ 12967 0
s 16828
= 16829 198
add0 309
law 16831
refl 16827
law 16833
subst 16830 16826 309 16832 16834
addS 309 0
law 16836
subst 16815 16827 16824 16835 16837
refl 16813
law 16839
subst 16825 16813 16824 16838 16840
= 9700 198
refl 16811
law 16843
subst 16842 198 309 15381 16844
subst 16812 16824 16813 16841 16845
subst 16812 16813 16576 16823 16846
* 16811 16740
refl 16848
law 16849
subst 16810 16811 16576 16847 16850
subst 16111 16741 16578 16808 16851
subst 16111 16578 16119 16738 16852
subst 16111 16119 16122 16575 16853
subst 16106 198 5 16107 16854
mp 16099 16100 16855
intro 16856
mp 16096 2004 16857
intro 16858
gen 16859
mp 201 16089 16860
intro 16861
dne 16862
intro 16863
gen 16864
mp 425 16087 16865
intro 16866
mp 322 2013 2004
mp 2009 16868 2032
intro 16869
mp 197 3618 16870
intro 16871
gen 16872
mp 416 16867 16873
intro 16874
imp 403 89
all 16876
= 11395 17
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 693 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
* 198 5
spec 393 16888 2004
spec 16887 17 16889
imp 701 89
all 16891
imp 16892 89
spec 16891 1 2004
imp 11402 701
* 458 1
+ 16896 5
= 16897 589
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
imp 9184 16902
imp 16903 89
imp 16904 9193
all 16905
= 396 596
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 262 16911
imp 16912 89
= 596 264
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 262 16918
imp 16919 89
imp 16913 16920
all 16921
all 16922
spec 407 117 2004
spec 16923 17 16924
spec 16906 5 16925
spec 16895 1 16926
mp 403 16927 2004
mp 271 16894 16928
intro 16929
mp 16893 2004 16930
intro 16931
gen 16932
mp 16877 16890 16933
intro 16934
dne 16935
gen 16936
gen 16937
gen 16938
mp 414 16875 16939
intro 16940
mp 402 2004 11541
intro 16942
dne 16943
mp 262 2004 16944
mp 400 2004 2004
intro 16946
intro 16947
mp 402 2004 16948
intro 16949
dne 16950
spec 541 1 2004
= 1 11554
subst 16953 396 132 2004 11562
subst 6295 396 264 11563 16954
mp 265 16952 16955
intro 16956
mp 543 2004 16957
intro 16958
gen 16959
mp 399 16951 16960
intro 16961
dne 16962
mp 268 16945 16963
intro 16964
intro 16965
gen 16966
gen 16967
gen 16968
gen 16969
mp 408 16941 16970
intro 16971
= 382 173
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 380 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 392 16982
all 16983
= 7 173
imp 16985 89
all 16986
imp 16987 89
+ 16090 5
= 16989 0
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 16988 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
ind 392
+ 58 0
= 17001 0
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
imp 313 17006
imp 17007 89
spec 16997 0 2004
mp 313 2004 15299
* 198 0
+ 17011 0
= 17012 0
spec 17003 0 2004
* 6 0
+ 17015 0
= 17016 1
mul0 198
law 17018
add0 17011
law 17020
subst 17017 17011 0 17019 17021
mp 17013 17014 17022
intro 17023
mp 17005 17010 17024
intro 17025
mp 17008 17009 17026
intro 17027
mp 16999 17000 17028
+ 648 5
= 17030 376
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
imp 14405 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
mp 386 2004 2004
intro 17041
intro 17042
mp 388 2004 17043
intro 17044
dne 17045
+ 11600 5
= 17047 638
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
imp 14492 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
= 6 376
imp 17058 89
= 9398 638
imp 17060 89
all 17061
imp 17062 89
+ 648 173
= 17064 376
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 17063 17069
imp 17070 89
spec 17055 6 2004
imp 15332 89
= 9403 5
imp 17074 89
all 17075
imp 17076 89
imp 17073 17077
imp 8584 17078
spec 215 6 2004
spec 17079 376 17080
mp 10732 17081 2004
mp 17059 17082 2004
mp 17063 2004 17083
+ 381 6
= 17085 173
spec 17066 1 2004
+ 645 173
= 17088 1
s 382
s 11584
= 17091 198
refl 17090
law 17093
subst 17092 382 17 2004 17094
addS 381 5
law 17096
subst 17089 17090 173 17095 17097
mp 17086 17087 17098
intro 17099
mp 17068 17084 17100
intro 17101
mp 17071 17072 17102
intro 17103
mp 17057 2004 17104
intro 17105
+ 648 0
= 17107 376
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 12328 17112
imp 17113 89
spec 17055 0 2004
spec 313 117 2004
mp 12328 2004 17116
* 376 198
+ 17118 0
= 17119 173
spec 17109 198 2004
+ 12023 0
= 17122 1
+ 381 376
= 11864 1
+ 64 1
+ 64 173
= 17126 17127
= 1 638
= 1 173
refl 6
law 17131
subst 17130 6 376 2004 17132
refl 376
law 17134
subst 17129 376 6 17133 17135
+ 58 6
refl 17137
law 17138
subst 17128 6 376 17136 17139
subst 17125 17085 173 17098 17140
mulS 376 1
law 17142
add0 17118
law 17144
subst 17123 17118 17124 17143 17145
subst 17123 17124 173 17141 17146
mp 17120 17121 17147
intro 17148
mp 17111 17117 17149
intro 17150
mp 17114 17115 17151
intro 17152
mp 17057 2004 17153
intro 17154
mp 17059 17106 17155
intro 17156
dne 17157
mp 17057 2004 17158
intro 17159
gen 17160
mp 385 17046 17161
intro 17162
dne 17163
intro 17164
mp 388 2004 11754
intro 17166
dne 17167
mp 380 17165 17168
mp 17040 2004 17169
intro 17170
gen 17171
mp 391 2004 17172
intro 17173
dne 17174
intro 17175
gen 17176
mp 16984 17029 17177
gen 17178
mp 394 16972 17179
intro 17180
= 8 376
imp 17182 89
all 17183
imp 17184 89
imp 17185 361
imp 322 17186
all 17187
imp 17188 365
imp 17189 89
imp 17190 89
imp 322 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 373 17196
all 17197
imp 221 89
all 17199
imp 17200 89
imp 17201 361
imp 322 17202
all 17203
imp 17204 205
imp 17205 89
imp 17206 89
imp 322 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
ind 373
= 59 173
imp 17214 89
all 17215
imp 17216 89
imp 17201 17217
imp 322 17218
all 17219
imp 107 89
imp 17220 17221
imp 17222 89
imp 17223 89
imp 313 17224
imp 17225 89
spec 17210 198 2004
= 309 0
imp 17228 89
all 17229
imp 17230 89
spec 186 0 2004
spec 2022 1 2023
spec 2021 0 17233
mp 322 17234 2004
mp 17201 17235 2004
mp 17231 17232 17236
intro 17237
dne 17238
intro 17239
intro 17240
gen 17241
mp 17220 2004 17242
mp 107 17243 11377
intro 17244
mp 17223 17010 17245
intro 17246
mp 17226 17227 17247
intro 17248
mp 17212 17213 17249
= 8 638
imp 17251 89
all 17252
imp 17253 89
imp 17254 361
imp 322 17255
all 17256
imp 712 89
imp 17257 17258
imp 17259 89
imp 17260 89
imp 322 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
* 5 173
= 309 17267
imp 17268 89
all 17269
imp 17270 89
* 17 376
= 59 17272
imp 17273 89
all 17274
imp 17275 89
imp 17185 17276
imp 322 17277
all 17278
= 118 17267
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
imp 17279 17284
imp 17285 89
imp 17286 89
imp 17271 17287
imp 17288 89
spec 17264 16553 2004
= 309 173
imp 17291 89
all 17292
imp 17293 89
spec 328 6 5318
mp 322 17295 2004
spec 313 5 2004
mp 17294 17296 17297
mp 17271 2004 17298
imp 17130 89
= 70 117
imp 17301 89
all 17302
imp 17303 89
= 70 153
imp 17305 89
all 17306
imp 17307 89
imp 17304 17308
spec 342 1 2004
spec 341 5 17310
spec 17309 173 17311
imp 441 493
imp 322 17313
spec 17314 1 2004
mp 322 17315 2004
spec 344 17 14614
spec 214 173 12120
mp 17185 17318 2004
mp 17300 17319 2004
mp 380 17317 17320
mp 357 17316 17321
mp 361 17312 17322
mp 17276 2004 17323
intro 17324
= 64 17267
spec 17274 5 2004
= 1369 17272
subst 1825 1 173 2004 2031
* 1 376
= 381 17330
spec 66 173 2004
spec 17331 5 17332
subst 17328 173 1 17329 17333
mp 17326 17327 17334
intro 17335
mp 17276 2004 17336
intro 17337
mp 17300 17325 17338
intro 17339
dne 17340
intro 17341
intro 17342
gen 17343
mp 17279 2004 17344
= 8 17267
imp 17346 89
all 17347
imp 17348 89
spec 5156 1 5157
spec 12275 16553 17350
mp 126 17351 2004
spec 352 1 2004
spec 351 6 17353
mp 17294 17354 17297
mp 17349 17352 17355
mp 17283 17345 17356
intro 17357
mp 17286 17299 17358
intro 17359
mp 17289 17290 17360
intro 17361
intro 17362
mp 126 2004 2004
intro 17364
intro 17365
mp 366 2004 17366
intro 17367
dne 17368
mp 126 17363 17369
intro 17370
mp 364 2004 2004
intro 17372
intro 17373
mp 366 2004 17374
intro 17375
dne 17376
mp 364 17371 17377
intro 17378
mp 367 2004 2004
intro 17380
intro 17381
mp 369 2004 17382
intro 17383
dne 17384
mp 367 17379 17385
intro 17386
mp 369 2004 10689
intro 17388
dne 17389
mp 322 17387 17390
intro 17391
mp 370 17392 2004
mp 17266 2004 17393
intro 17394
gen 17395
mp 372 2004 17396
intro 17397
dne 17398
intro 17399
gen 17400
mp 17198 17250 17401
gen 17402
mp 375 17181 17403
intro 17404
+ 12807 1
= 17406 69
imp 17407 89
all 17408
imp 17409 89
= 25 12807
imp 17411 89
all 17412
imp 17413 89
= 118 2888
imp 17415 89
all 17416
imp 17417 89
+ 2888 1
= 17419 5
imp 17420 89
all 17421
imp 17422 89
imp 17423 126
imp 17418 17424
spec 12276 1876 12277
spec 17425 59 17426
= 5 1876
spec 12127 1876 12128
= 1 12807
refl 1876
law 17431
subst 17430 1876 5 7517 17432
mp 17428 17429 17433
mp 17414 17427 17434
= 17419 153
imp 17436 89
all 17437
imp 17438 89
imp 322 17439
imp 14427 17440
= 152 5160
imp 17442 89
all 17443
imp 17444 89
imp 113 17445
imp 12320 17446
all 17447
+ 3875 1
= 17449 153
imp 17450 89
all 17451
imp 17452 89
imp 113 17453
imp 5441 17454
all 17455
all 17456
spec 162 5 2004
spec 17457 5 17458
spec 17448 51 17459
spec 17441 1 17460
mp 10724 17461 10726
mp 322 17462 2004
mp 17410 17435 17463
intro 17464
gen 17465
gen 17466
mp 353 17405 17467
intro 17468
+ 7777 1
= 17470 15333
imp 17471 89
all 17472
imp 17473 89
= 7832 18
imp 17475 89
all 17476
imp 17477 89
imp 17478 1319
all 17479
spec 171 5 2004
spec 17480 1 17481
spec 169 51 17482
= 174 15333
imp 17484 89
all 17485
imp 17486 89
= 17470 173
imp 17488 89
all 17489
imp 17490 89
+ 7782 1
= 17492 376
imp 17493 89
all 17494
imp 17495 89
= 17492 5
imp 17497 89
all 17498
imp 17499 89
imp 8584 17500
imp 17496 17501
+ 7819 1
= 17503 17
imp 17504 89
all 17505
imp 17506 89
= 17503 5
imp 17508 89
all 17509
imp 17510 89
imp 113 17511
imp 17507 17512
all 17513
spec 130 15333 2004
spec 17514 6 17515
spec 17502 15362 17516
= 15333 6
imp 15336 17500
spec 115 15333 2004
spec 17519 6 17520
subst 17130 6 12967 15351 17132
subst 15336 12967 6 17522 15334
mp 17518 17521 17523
mp 17491 17517 17524
= 7 15333
imp 17526 89
all 17527
imp 17528 89
= 742 173
imp 17530 89
all 17531
imp 17532 89
imp 191 8584
imp 17533 17534
spec 8597 198 8598
spec 17535 15362 17536
mp 178 17537 2004
= 198 15362
imp 15361 191
spec 115 198 2004
spec 17540 15362 17541
subst 15365 15362 309 15364 15379
subst 15361 309 15362 17543 15381
mp 17539 17542 17544
mp 17529 17538 17545
mp 17487 17525 17546
mp 17474 17483 17547
intro 17548
gen 17549
gen 17550
mp 346 17469 17551
intro 17552
= 1418 426
imp 17554 89
all 17555
imp 17556 89
* 117 64
= 17558 69
spec 17555 64 2004
* 132 3881
= 17561 1
* 331 5
* 5160 17
= 17564 1369
refl 17563
law 17566
subst 17565 331 17 2004 17567
= 1 17564
spec 7699 5 7700
subst 17569 17563 17558 17570 17567
subst 17562 17563 69 17568 17571
mp 17559 17560 17572
intro 17573
mp 17557 2004 17574
intro 17575
gen 17576
mp 334 2004 17577
intro 17578
dne 17579
intro 17580
gen 17581
gen 17582
gen 17583
mp 343 17553 17584
intro 17585
+ 2872 1
= 17587 69
imp 17588 89
all 17589
imp 17590 89
= 309 2872
imp 17592 89
all 17593
imp 17594 89
= 17587 5
imp 17596 89
all 17597
imp 17598 89
imp 17599 322
imp 17595 17600
spec 2022 2872 2023
spec 17601 59 17602
= 51 2872
imp 2583 322
spec 115 51 2004
spec 17605 2872 17606
= 1 2872
refl 2872
law 17609
subst 17608 2872 51 2873 17610
mp 17604 17607 17611
mp 17595 17603 17612
= 17587 153
imp 17614 89
all 17615
imp 17616 89
imp 322 17617
imp 570 17618
= 12339 5160
imp 17620 89
all 17621
imp 17622 89
imp 113 17623
imp 437 17624
all 17625
spec 12354 5 12355
spec 17626 51 17627
spec 17619 1 17628
mp 318 17629 2004
mp 322 17630 2004
mp 17591 17613 17631
intro 17632
intro 17633
gen 17634
gen 17635
mp 330 17586 17636
intro 17637
imp 102 313
spec 180 0 2004
spec 17639 1 17640
mp 102 17641 5169
gen 17642
mp 314 17638 17643
intro 17644
= 51 245
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 243 17650
imp 17651 89
= 51 264
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 262 17657
imp 17658 89
s 3877
+ 17660 1
= 17661 278
imp 17662 89
all 17663
imp 17664 89
+ 283 3877
= 51 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
imp 17659 17673
imp 256 17674
all 17675
all 17676
imp 17652 89
imp 17677 17678
imp 17679 89
imp 17680 89
imp 17652 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
spec 305 51 2004
s 2872
= 237 17688
imp 17689 89
all 17690
imp 17691 89
* 1 17688
+ 17693 51
= 51 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 17692 17699
imp 17700 89
* 173 51
s 17702
= 7 17703
imp 17704 89
all 17705
imp 17706 89
* 1 17703
+ 17708 5
= 51 17709
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
imp 17707 17714
imp 17715 89
s 6915
+ 17717 1
* 276 51
s 17719
= 17718 17720
imp 17721 89
all 17722
imp 17723 89
* 1 17720
+ 17725 6915
= 51 17726
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
imp 17724 17731
imp 17732 89
imp 17716 17733
imp 256 17734
all 17735
all 17736
imp 17701 89
imp 17737 17738
imp 17739 89
imp 17740 89
imp 17701 17741
imp 17742 89
spec 17684 51 2004
+ 236 0
= 17745 17688
spec 17690 0 2004
= 17745 1
+ 51 51
= 1 17688
= 17688 1
= 1 17749
= 17749 1
+ 51 0
s 17754
= 17755 198
add0 51
law 17757
refl 17755
law 17759
subst 17756 17754 51 17758 17760
addS 51 0
law 17762
subst 17753 17755 236 17761 17763
refl 17749
law 17765
subst 17752 17749 236 17764 17766
= 17688 198
refl 17688
law 17769
subst 17768 2872 51 2873 17770
subst 17751 236 17749 17767 17771
subst 17750 17688 17749 17772 17770
+ 17749 0
add0 17749
law 17775
= 17745 15367
refl 17745
law 17778
subst 17777 236 17749 17767 17779
subst 17748 17774 17749 17776 17780
subst 17748 17749 17688 17773 17781
mp 17746 17747 17782
intro 17783
mp 17692 2004 17784
* 0 17688
+ 17786 51
= 51 17787
spec 17696 0 2004
= 1 17787
= 17787 1
+ 0 51
spec 3 51 2004
= 17787 15362
= 17786 1
* 0 17749
spec 49 17749 2004
= 17786 48
refl 17786
law 17799
subst 17798 17688 17749 17772 17800
subst 17795 17796 0 17797 17801
refl 17787
law 17803
subst 17794 17786 0 17802 17804
subst 17791 17792 51 17793 17805
subst 17790 17787 51 17806 17804
mp 17788 17789 17807
intro 17808
mp 17698 17785 17809
intro 17810
mp 17701 2004 17811
mp 17737 2004 10788
mp 17701 17813 17811
intro 17814
mp 17740 17812 17815
intro 17816
mp 17743 17744 17817
intro 17818
mp 17686 17687 17819
intro 17820
gen 17821
mp 308 17645 17822
intro 17823
imp 122 89
= 226 225
= 225 3862
= 17 117
imp 17827 17828
imp 15304 17829
= 3862 226
imp 17831 1600
imp 1319 17832
all 17833
spec 231 5 2004
spec 17834 17 17835
spec 17830 1 17836
imp 17258 441
spec 211 17 2004
spec 17838 5 17839
mp 17825 17840 2004
mp 452 17837 17841
* 117 6
= 1 17843
refl 225
law 17845
subst 17844 225 226 2004 17846
mp 17826 17842 17847
subst 1612 5 17 17848 3117
mp 37 2004 17849
intro 17850
= 3862 225
imp 17852 8277
imp 137 17853
= 3859 226
imp 17855 5367
imp 5153 17856
all 17857
spec 231 17 2004
spec 17858 5 17859
spec 17854 1 17860
mp 122 17861 2004
mp 227 17862 2004
mp 37 2004 17863
intro 17864
mp 17825 17851 17865
intro 17866
dne 17867
intro 17868
gen 17869
gen 17870
gen 17871
mp 235 17824 17872
intro 17873
= 16553 0
= 132 133
= 1 12981
refl 7534
law 17878
subst 17877 7534 117 13773 17879
subst 17876 0 1 2032 17880
subst 2777 118 17 2004 17881
intro 17882
= 17126 0
= 13447 0
imp 17885 196
spec 223 64 2004
spec 17886 1 17887
+ 3881 5
= 17889 1
= 1 17267
mulS 1 5
law 17892
refl 16553
law 17894
subst 17891 16553 17126 17893 17895
subst 17890 16553 0 2004 17896
mp 17884 17888 17897
mp 196 17883 17898
intro 17899
+ 17843 16553
+ 17843 0
= 17901 17902
+ 1 17267
= 17904 15367
= 17267 0
imp 17905 17906
+ 1 17272
= 17908 13
= 17272 5
imp 17909 17910
all 17911
spec 46 16553 2004
spec 17912 0 17913
spec 17907 17843 17914
* 132 173
+ 17916 17267
= 17917 1
* 118 6
* 7831 173
= 17920 1
* 17 6
* 117 173
= 17923 1
+ 17916 0
= 1 17925
add0 17843
law 17927
refl 17902
law 17929
subst 17926 17902 17843 17928 17930
= 1 17916
refl 17843
law 17933
subst 17932 17843 17922 2004 17934
subst 17924 17843 17902 17931 17935
* 1 173
= 17920 17937
refl 17919
law 17939
subst 17938 118 17 2004 17940
subst 17921 17922 17902 17936 17941
+ 6915 117
+ 64 17943
+ 1 17944
= 1 17920
* 7778 12967
+ 5 132
* 17948 7749
= 17949 1
+ 1 64
+ 17951 17943
+ 15603 1
+ 5 13447
= 17953 17954
spec 22 64 12754
spec 17955 17943 17956
* 1 12967
* 117 12967
+ 17958 17959
* 5 7749
* 132 7749
+ 17961 17962
= 17963 1
+ 17951 17959
+ 15603 17962
= 17966 17953
= 17962 1
+ 117 6915
spec 13197 6915 13198
+ 2888 153
* 132 51
+ 17972 151
= 17973 1
+ 117 153
+ 132 151
= 17976 133
refl 17975
law 17978
subst 17977 153 6915 6931 17979
= 17973 15888
spec 53 117 2004
refl 17971
law 17983
subst 17981 2888 117 17982 17984
subst 17974 17975 17969 17980 17985
* 132 309
+ 17972 1418
= 17987 17988
spec 15673 51 15674
spec 17989 5 17990
subst 17968 17971 17969 17986 17991
subst 17968 17969 17943 17970 17992
refl 17965
law 17994
subst 17967 17959 17943 17993 17995
+ 1 17962
= 17963 17997
= 17961 1
+ 52 64
+ 1876 3881
+ 1 3881
= 18001 18002
refl 18000
law 18004
subst 18003 52 1 5016 18005
spec 12871 5 12872
subst 17999 18000 17951 18006 18007
refl 17960
law 18009
subst 17998 17958 17951 18008 18010
subst 17964 17965 17952 17996 18011
* 17948 1
+ 59 1418
= 18013 18014
spec 79 117 12882
spec 18015 12967 18016
subst 17950 17960 17952 18012 18017
subst 17950 17952 17945 17957 18018
* 7778 6
* 17948 173
= 18021 18013
refl 18020
law 18023
subst 18022 6 12967 15351 18024
spec 13197 1 13198
subst 17938 118 7778 18026 17940
subst 17921 18020 17947 18025 18027
subst 17921 17947 17945 18019 18028
subst 17946 17919 17945 18029 17940
+ 17943 17951
+ 6900 132
+ 18032 15603
= 18033 1
+ 64 117
+ 1 18035
+ 6915 18036
+ 3881 132
+ 5 18038
+ 6900 18039
= 18040 1
+ 6915 18035
+ 1 18042
+ 6900 18038
+ 5 18044
= 18045 8
+ 6900 13447
+ 3881 14766
= 18047 18048
spec 15780 64 15781
spec 18049 117 18050
refl 18043
law 18052
subst 18046 18042 17944 18051 18053
spec 15780 1 15781
spec 14768 18035 18055
subst 18041 18043 17945 18054 18056
+ 117 17951
+ 6915 18058
+ 132 15603
+ 6900 18060
= 18061 14766
= 18060 1
+ 117 64
+ 1 18064
+ 132 3881
+ 5 18066
= 18067 8
spec 13197 64 13198
refl 18065
law 18070
subst 18068 18064 18035 18069 18071
spec 7814 64 13217
subst 18063 18065 18036 18072 18073
refl 18059
law 18075
subst 18062 18058 18036 18074 18076
+ 18032 1
+ 6900 133
= 18078 18079
+ 874 5
+ 18081 1
= 18082 15776
all 18083
spec 23 6915 2004
spec 18084 117 18085
spec 18080 17951 18086
subst 18034 18059 18037 18077 18087
subst 18034 18037 17945 18057 18088
+ 17943 16553
+ 18032 17267
= 18091 18078
= 17267 1
= 17267 59
subst 18094 6 12967 15351 17895
subst 18093 17958 17951 18008 18095
refl 18090
law 18097
subst 18092 16553 17951 18096 18098
= 17917 17904
= 17916 1
= 17916 1418
subst 18102 6 12967 15351 17934
subst 18101 17959 17943 17993 18103
refl 17901
law 18105
subst 18100 17843 17943 18104 18106
subst 17918 18090 18031 18099 18107
subst 17918 18031 17945 18089 18108
subst 17918 17945 17919 18030 18109
subst 17918 17919 17902 17942 18110
mp 17903 17915 18111
mp 17875 17900 18112
mp 8277 2004 18113
intro 18114
gen 18115
mp 121 2004 18116
intro 18117
dne 18118
intro 18119
intro 18120
gen 18121
gen 18122
gen 18123
mp 232 17874 18124
intro 18125
+ 5 198
= 18127 0
= 198 0
imp 18128 18129
imp 222 18130
all 18131
= 15367 0
imp 18133 1458
ind 222
intro 2602
mp 18134 18135 18136
= 9 0
nz 8
law 18139
s 18
= 18141 1
+ 17 6
= 1 18143
addS 5 1
law 18145
refl 18127
law 18147
subst 18144 18127 9 18146 18148
subst 18142 18127 0 2004 18149
mp 18138 18140 18150
intro 18151
dne 18152
intro 18153
intro 18154
gen 18155
mp 18132 18137 18156
gen 18157
mp 224 18126 18158
intro 18159
spec 8597 1 8598
spec 14382 5 18161
spec 9681 1 9682
mp 113 18163 2004
mp 192 18164 2004
mp 191 18162 18165
mp 209 18166 2004
mp 10769 10770 18167
intro 18168
dne 18169
intro 18170
intro 18171
gen 18172
gen 18173
mp 220 18160 18174
intro 18175
mp 197 3618 2004
= 639 117
imp 18178 89
all 18179
imp 18180 89
spec 18179 1 2004
+ 638 5
= 18183 1
= 1 138
refl 140
law 18186
subst 18185 140 17 2004 18187
subst 2944 17 140 18188 5029
= 18183 133
+ 51 7778
+ 117 198
+ 132 6
= 1 18193
= 18193 1
+ 132 12967
= 18196 1
+ 51 7831
= 18198 309
refl 7810
law 18200
subst 18199 118 7778 18026 18201
+ 132 309
+ 51 133
= 18203 18204
spec 13209 51 13210
spec 18205 1 18206
subst 18197 7810 18191 18202 18207
= 18193 133
refl 18192
law 18210
subst 18209 198 309 15381 18211
subst 18195 7809 18191 18208 18212
subst 18194 18192 18191 18213 18211
+ 7751 1
+ 7807 5
= 18216 1
+ 7807 1
= 18218 18204
spec 14781 117 14782
spec 18219 1 18220
subst 18217 7810 18191 18202 18221
= 18183 13
refl 742
law 18224
subst 18223 376 7751 13783 18225
subst 18184 18215 18191 18222 18226
subst 18184 18191 18192 18214 18227
subst 18190 198 5 16107 18228
subst 18184 140 17 18189 18229
mp 14377 18182 18230
intro 18231
mp 18181 2004 18232
intro 18233
gen 18234
mp 201 18177 18235
intro 18236
dne 18237
mp 14380 2004 18238
intro 18239
= 117 118
subst 18241 0 1 2032 7540
subst 3283 25 5 2004 18242
mp 37 2004 18243
intro 18244
dne 18245
mp 14380 2004 18246
intro 18247
mp 197 18240 18248
intro 18249
dne 18250
mp 14380 2004 18251
intro 18252
gen 18253
mp 112 2004 18254
intro 18255
dne 18256
intro 18257
intro 18258
gen 18259
gen 18260
mp 216 18176 18261
intro 18262
imp 191 89
= 8 173
imp 18265 89
all 18266
imp 18267 89
imp 18264 18268
all 18269
imp 211 18270
all 18271
imp 102 89
imp 18273 17201
all 18274
ind 211
mp 102 2004 5169
intro 18277
dne 18278
intro 18279
gen 18280
mp 18275 18276 18281
= 25 376
imp 18283 89
all 18284
imp 18285 89
spec 180 1 2004
spec 179 17 18287
spec 17838 1 2004
= 639 6
imp 18290 89
all 18291
imp 18292 89
imp 712 18293
spec 180 17 2004
spec 18294 1 18295
mp 126 18296 2004
subst 8594 198 5 16107 18297
mp 14380 2004 18298
intro 18299
mp 365 18289 18300
mp 357 18288 18301
subst 17254 198 5 16107 18302
mp 18286 2004 18303
intro 18304
gen 18305
mp 201 18177 18306
intro 18307
dne 18308
mp 18268 2004 18309
intro 18310
spec 102 6 2004
subst 17185 0 1 2032 18312
mp 18268 2004 18313
intro 18314
mp 197 18311 18315
intro 18316
dne 18317
intro 18318
gen 18319
intro 18320
gen 18321
mp 18272 18282 18322
mp 212 18263 18323
intro 18324
imp 18129 89
= 6 198
imp 18327 89
all 18328
imp 18329 89
imp 18326 18330
imp 203 18331
all 18332
= 0 198
imp 18334 89
all 18335
imp 18336 89
imp 1471 18337
ind 203
dne 5924
intro 18340
mp 18338 18339 18341
= 198 198
spec 18328 1 2004
refl 198
law 18345
mp 18343 18344 18346
intro 18347
intro 18348
intro 18349
gen 18350
mp 18333 18342 18351
mp 204 18325 18352
intro 18353
mp 191 18162 2004
spec 115 1 2004
spec 114 5 18356
subst 1612 5 1 2004 3117
mp 1825 18357 18358
mp 209 18355 18359
mp 10769 10770 18360
intro 18361
intro 18362
gen 18363
gen 18364
mp 195 18354 18365
intro 18366
nz 1
law 18368
= 18127 15337
+ 1 6
= 18371 15367
= 6 0
imp 18372 18373
+ 1 173
= 18375 13
= 173 5
imp 18376 18377
all 18378
spec 46 198 2004
spec 18379 0 18380
spec 18374 5 18381
= 18143 1
= 1 7533
refl 15337
law 18385
subst 18384 15337 5 15341 18386
subst 15317 5 15337 18387 2004
+ 17 12967
= 18389 1
+ 17 309
= 18391 15326
spec 13051 51 13052
spec 18392 1 18393
subst 18390 14237 15314 15324 18394
= 18143 25
subst 18396 198 309 15381 18148
subst 18383 14236 15314 18395 18397
subst 18383 15314 7 15356 18398
subst 18383 7 15337 18388 18399
mp 18370 18382 18400
mp 18129 18369 18401
mp 89 2004 18402
intro 18403
gen 18404
mp 184 2004 18405
intro 18406
dne 18407
intro 18408
gen 18409
mp 187 18367 18410
intro 18411
spec 17531 1 2004
+ 376 5
= 18414 198
= 1 140
refl 25
law 18417
subst 18416 25 5 2004 18418
subst 1612 5 25 18419 3117
= 18414 1
+ 51 42
s 25
s 140
= 1 18424
= 18424 1
+ 42 51
+ 5 117
+ 18428 51
= 18429 1
+ 1 7749
spec 14238 17 14240
+ 1 7777
+ 5 7782
= 18434 8
refl 18433
law 18436
subst 18435 7777 7749 7781 18437
+ 18428 1
= 18439 13049
spec 22 17 12754
spec 18440 51 18441
subst 18430 18433 18431 18438 18442
subst 18430 18431 18422 18432 18443
s 42
= 1 18429
+ 42 0
s 18447
+ 18428 0
s 18449
= 18450 198
add0 42
law 18452
refl 18448
law 18454
subst 18451 18447 42 18453 18455
addS 42 0
law 18457
subst 18430 18448 18445 18456 18458
refl 18427
law 18460
subst 18446 18427 18445 18459 18461
= 18424 198
spec 7779 1 7780
refl 18423
law 18465
subst 18463 25 42 18464 18466
subst 18426 18445 18427 18462 18467
subst 18426 18427 18422 18444 18468
subst 18425 18423 18422 18469 18466
+ 7751 5
= 18471 1
+ 51 140
= 18473 309
refl 15326
law 18475
subst 18474 25 42 18464 18476
= 18215 7810
spec 14781 17 14782
spec 18478 1 18479
subst 18472 15326 18422 18477 18480
= 18414 13
refl 174
law 18483
subst 18482 173 7749 7797 18484
subst 18421 15325 18422 18481 18485
subst 18421 18422 18423 18470 18486
subst 18415 25 5 18420 18487
mp 175 18413 18488
intro 18489
mp 17533 2004 18490
intro 18491
gen 18492
mp 112 2004 18493
intro 18494
dne 18495
intro 18496
gen 18497
gen 18498
mp 181 18412 18499
intro 18500
spec 135 1 2004
+ 118 5
= 18503 18
= 7832 118
= 7831 117
imp 18505 18506
= 10236 8
= 10235 5
imp 18508 18509
all 18510
spec 40 118 2004
spec 18511 17 18512
spec 18507 5 18513
+ 7831 17
= 18515 1
+ 1 18428
+ 138 5
= 1 18518
= 18518 1
+ 7744 5
= 18521 1
+ 5 7778
spec 32 117 13067
+ 17 7831
= 18525 25
refl 13049
law 18527
subst 18526 118 7778 18026 18528
+ 7744 1
+ 17 133
= 18530 18531
spec 12712 117 12713
spec 18532 1 18533
subst 18522 13049 18523 18529 18534
subst 18522 18523 18517 18524 18535
= 18518 13
spec 13197 5 13198
refl 164
law 18539
subst 18537 140 18428 18538 18540
subst 18520 18439 18517 18536 18541
subst 18519 164 18517 18542 18540
+ 7778 5
+ 17948 17
= 18545 1
+ 1 140
+ 5 138
= 18548 8
refl 18547
law 18550
subst 18549 140 18428 18538 18551
+ 17948 1
= 18553 7813
spec 22 117 12754
spec 18554 5 18555
subst 18546 18547 18517 18552 18556
= 18515 42
refl 18503
law 18559
subst 18558 118 7778 18026 18560
subst 18516 18544 18517 18557 18561
subst 18516 18517 164 18543 18562
subst 18516 164 18 2004 18563
mp 18504 18514 18564
mp 119 18502 18565
intro 18566
mp 137 2004 18567
intro 18568
gen 18569
mp 167 2004 18570
intro 18571
dne 18572
intro 18573
gen 18574
gen 18575
gen 18576
mp 172 18501 18577
intro 18578
+ 1128 1
= 18580 151
imp 18581 89
all 18582
imp 18583 89
+ 7603 1
= 18585 1128
imp 18586 89
all 18587
imp 18588 89
+ 6915 1418
+ 1128 18590
= 18591 151
spec 18587 18590 2004
+ 6900 64
+ 7603 18594
= 18595 1048
= 1 12600
refl 552
law 18598
subst 18597 552 132 2004 18599
subst 4746 132 552 18600 4748
* 12600 5
+ 6900 18602
+ 7603 18603
* 12600 1
= 18604 18605
= 1 7831
refl 118
law 18608
subst 18607 118 17 2004 18609
subst 2944 17 118 18610 5029
= 18604 1
+ 6915 874
+ 3679 18613
+ 64 18614
* 552 118
* 12600 7831
= 1 18617
= 18617 1
+ 5 272
* 18620 7778
+ 17 589
* 18622 17948
= 18623 1
+ 64 6915
+ 3679 874
+ 18625 18626
+ 3881 6900
+ 927 9127
+ 18628 18629
= 18630 1
+ 6915 18626
+ 64 18632
+ 6900 18629
+ 3881 18634
= 18635 13447
+ 6900 12682
+ 927 14766
= 18637 18638
spec 15780 3679 15781
spec 18639 874 18640
refl 18633
law 18642
subst 18636 18632 18614 18641 18643
+ 18628 1
= 18645 18048
spec 13557 6915 13558
spec 18646 18626 18647
subst 18631 18633 18615 18644 18648
* 5 7778
* 272 7778
+ 18650 18651
* 17 17948
* 589 17948
+ 18653 18654
= 18655 1
+ 18625 18651
+ 18628 18654
= 18658 18645
= 18654 1
+ 1273 1128
+ 9004 7603
= 18662 1
+ 3679 1128
+ 927 7603
= 18665 12682
spec 13278 117 13279
refl 18664
law 18668
subst 18666 1128 874 18667 18669
+ 1 7603
= 18662 18671
refl 18661
law 18673
subst 18672 1273 3679 13280 18674
subst 18663 18664 18626 18670 18675
* 589 8
+ 9004 1544
= 18677 18678
* 596 8
* 596 5
+ 18681 2302
= 18680 18682
all 18683
spec 74 272 2004
spec 18684 1 18685
spec 18679 117 18686
subst 18660 18661 18626 18676 18687
refl 18657
law 18689
subst 18659 18651 18626 18688 18690
+ 1 18654
= 18655 18692
= 18653 1
+ 59 6915
+ 69 6900
= 18696 15625
refl 18695
law 18698
subst 18697 59 64 14826 18699
spec 12821 1 12822
spec 72 117 18701
subst 18694 18695 18625 18700 18702
refl 18652
law 18704
subst 18693 18650 18625 18703 18705
subst 18656 18657 18627 18691 18706
* 18622 1
+ 70 1544
= 18708 18709
* 140 1
+ 331 59
= 18711 18712
all 18713
spec 80 5 2004
spec 18714 272 18715
spec 18710 7778 18716
subst 18624 18652 18627 18707 18717
subst 18624 18627 18615 18649 18718
* 18620 118
* 18622 7831
= 18721 18708
refl 18720
law 18723
subst 18722 118 7778 18026 18724
* 1 7831
= 18617 18726
spec 12912 5 12913
refl 18616
law 18729
subst 18727 552 18620 18728 18730
subst 18619 18720 18621 18725 18731
subst 18619 18621 18615 18719 18732
subst 18618 18616 18615 18733 18730
+ 3679 6915
+ 64 18735
+ 874 18736
+ 927 6900
+ 3881 18738
+ 9127 18739
= 18740 1
+ 874 18735
+ 64 18742
+ 9127 18738
+ 3881 18744
= 18745 13447
= 18744 1
+ 874 6915
+ 3679 18748
+ 9127 6900
+ 927 18750
= 18751 12682
+ 9127 1
+ 1 9127
= 18753 18754
spec 15 874 2004
spec 18755 6915 18756
refl 18749
law 18758
subst 18752 18748 18613 18757 18759
+ 9127 12682
+ 927 18753
= 18761 18762
+ 9154 8
+ 9154 1
+ 5 18765
= 18764 18766
all 18767
spec 34 874 2004
spec 18768 3679 18769
spec 18763 6915 18770
subst 18747 18749 18614 18760 18771
refl 18743
law 18773
subst 18746 18742 18614 18772 18774
+ 9127 13447
+ 3881 18753
= 18776 18777
spec 18768 64 18769
spec 18778 18735 18779
subst 18741 18743 18615 18775 18780
* 552 1
+ 6915 18782
+ 874 18783
+ 9127 18603
= 18785 18753
= 18603 1
+ 64 3679
+ 6915 18788
+ 3881 927
+ 6900 18790
= 18791 1
+ 6915 3679
+ 64 18793
+ 6900 927
+ 3881 18795
= 18796 13447
spec 15626 3679 15627
refl 18794
law 18799
subst 18797 18793 18735 18798 18800
spec 18049 3679 18050
subst 18792 18794 18736 18801 18802
= 18603 14766
= 18602 1
* 18620 1
* 18622 5
= 18807 1
+ 59 1273
+ 69 9004
= 18810 1
+ 64 1273
+ 3881 9004
= 18813 13447
refl 18812
law 18815
subst 18814 1273 3679 13280 18816
= 18810 13284
refl 18809
law 18819
subst 18818 59 64 14826 18820
subst 18811 18812 18788 18817 18821
spec 18710 1 18716
subst 18808 18809 18788 18822 18823
= 18602 64
refl 18782
law 18826
subst 18825 552 18620 18728 18827
subst 18805 18806 18788 18824 18828
refl 18783
law 18830
subst 18804 18782 18788 18829 18831
subst 18787 18789 18736 18803 18832
refl 18784
law 18834
subst 18786 18783 18736 18833 18835
+ 1 18603
= 18604 18837
+ 1128 18783
refl 18839
law 18840
subst 18838 1128 874 18667 18841
subst 18612 18784 18737 18836 18842
subst 18612 18737 18615 18781 18843
subst 18612 18615 18616 18734 18844
subst 18606 118 17 18611 18845
subst 18596 552 132 18601 18846
mp 18592 18593 18847
intro 18848
mp 18589 2004 18849
intro 18850
gen 18851
mp 121 2004 18852
intro 18853
dne 18854
mp 18584 2004 18855
intro 18856
gen 18857
mp 136 2004 18858
intro 18859
dne 18860
intro 18861
intro 18862
gen 18863
gen 18864
gen 18865
gen 18866
mp 163 18579 18867
intro 18868
+ 7741 1
= 18870 138
imp 18871 89
all 18872
imp 18873 89
+ 1131 1
= 18875 7741
imp 18876 89
all 18877
imp 18878 89
+ 7741 8
= 18880 138
spec 18877 8 2004
+ 1131 18
= 18883 7778
+ 12600 1
= 18883 18885
= 18883 1
+ 5 7804
+ 1 18888
+ 552 118
+ 12600 7831
= 1 18891
= 18891 1
+ 18620 7778
+ 18622 17948
= 18895 1
+ 1 7804
+ 5 18897
spec 32 7804 13067
+ 272 7778
+ 5 18900
+ 589 17948
+ 17 18902
= 18903 25
= 18902 1
+ 1 7741
+ 5 1131
= 18907 8
spec 12912 117 12913
refl 18906
law 18910
subst 18908 7741 7804 18909 18911
+ 596 8
+ 5 2256
= 18913 18914
all 18915
spec 34 272 2004
spec 18916 1 18917
spec 7769 117 18918
subst 18905 18906 18897 18912 18919
refl 18901
law 18921
subst 18904 18900 18897 18920 18922
+ 18622 1
+ 17 1493
= 18924 18925
spec 12712 272 12713
spec 18926 7778 18927
subst 18896 18901 18898 18923 18928
subst 18896 18898 18889 18899 18929
+ 18620 118
+ 18622 7831
= 18932 18924
refl 18931
law 18934
subst 18933 118 7778 18026 18935
+ 1 7831
= 18891 18937
refl 18890
law 18939
subst 18938 552 18620 18728 18940
subst 18893 18931 18894 18936 18941
subst 18893 18894 18889 18930 18942
subst 18892 18890 18889 18943 18940
+ 7804 13
+ 132 589
+ 18946 12763
= 18947 1
+ 1 18620
+ 117 18949
+ 5 18622
+ 132 18951
= 18952 1
+ 117 18620
+ 1 18954
+ 132 18622
+ 5 18956
= 18957 8
+ 132 25
= 18959 18531
spec 13209 5 13210
spec 18960 272 18961
refl 18955
law 18963
subst 18958 18954 18888 18962 18964
spec 7814 18620 13217
subst 18953 18955 18889 18965 18966
+ 272 13
+ 117 18968
+ 589 12763
+ 132 18970
= 18971 133
= 18970 1
+ 1 552
+ 5 12600
= 18975 8
refl 18974
law 18977
subst 18976 552 18620 18728 18978
spec 7769 5 18918
subst 18973 18974 18949 18979 18980
refl 18969
law 18982
subst 18972 18968 18949 18981 18983
+ 18946 1
+ 132 1493
= 18985 18986
+ 552 1
= 18988 13206
all 18989
spec 23 117 2004
spec 18990 272 18991
spec 18987 13 18992
subst 18948 18969 18950 18984 18993
subst 18948 18950 18889 18967 18994
+ 7804 8
+ 18946 18
= 18997 18985
refl 18996
law 18999
subst 18998 8 13 13009 19000
+ 1 18
= 18883 19002
refl 18880
law 19004
subst 19003 7741 7804 18909 19005
subst 18887 18996 18945 19001 19006
subst 18887 18945 18889 18995 19007
subst 18887 18889 18890 18944 19008
subst 18886 118 17 18611 19009
subst 18884 552 132 18601 19010
mp 18881 18882 19011
intro 19012
mp 18879 2004 19013
intro 19014
gen 19015
mp 121 2004 19016
intro 19017
dne 19018
mp 18874 2004 19019
intro 19020
gen 19021
mp 136 2004 19022
intro 19023
dne 19024
intro 19025
intro 19026
gen 19027
gen 19028
gen 19029
gen 19030
mp 150 18869 19031
intro 19032
= 7812 17
spec 5439 8 2004
+ 272 18
= 19036 1
= 19036 13
= 1 10235
subst 19039 7831 117 2004 10357
subst 2745 117 7831 19040 2747
+ 1 17948
+ 10235 5
= 1 19043
= 19043 1
+ 10525 5
= 19046 1
+ 5 11586
spec 32 132 13067
+ 17 552
= 19050 25
spec 7758 1 7759
refl 7813
law 19053
subst 19051 133 11586 19052 19054
+ 10525 1
+ 17 1334
= 19056 19057
spec 12712 132 12713
spec 19058 1 19059
subst 19047 7813 19048 19055 19060
subst 19047 19048 19042 19049 19061
= 19043 13
spec 7758 5 7759
refl 7832
law 19065
subst 19063 7831 17948 19064 19066
subst 19045 18553 19042 19062 19067
subst 19044 7832 19042 19068 19066
+ 132 13
+ 272 12763
= 19071 1
+ 5 10235
= 19073 8
refl 18937
law 19075
subst 19074 7831 17948 19064 19076
spec 7770 1 7771
spec 13208 5 19078
subst 19072 18937 19042 19077 19079
= 19036 1334
refl 7812
law 19082
subst 19081 8 13 13009 19083
subst 19037 19070 19042 19080 19084
subst 19037 19042 7832 19069 19085
subst 19038 7831 117 19041 19086
subst 19037 118 17 18611 19087
mp 19034 19035 19088
intro 19089
mp 5441 2004 19090
intro 19091
gen 19092
mp 121 2004 19093
intro 19094
dne 19095
mp 1319 2004 19096
intro 19097
gen 19098
mp 121 2004 19099
intro 19100
dne 19101
intro 19102
intro 19103
gen 19104
gen 19105
gen 19106
mp 131 19033 19107
intro 19108
= 15337 1
spec 111 0 2004
= 7533 1
subst 19112 5 1 2004 15341
mp 19110 19111 19113
intro 19114
intro 19115
gen 19116
gen 19117
mp 116 19109 19118
intro 19119
= 15362 198
spec 105 51 2004
= 1 6
subst 19123 198 309 15381 18346
subst 15366 309 198 19124 15364
mp 19121 19122 19125
intro 19126
gen 19127
mp 108 19120 19128
intro 19129
spec 100 1 2004
spec 3 1 2004
mp 3 19131 19132
intro 19133
gen 19134
mp 103 19130 19135
intro 19136
= 15367 1
spec 95 0 2004
mp 19138 19139 15371
intro 19140
gen 19141
mp 98 19137 19142
intro 19143
spec 90 1 2004
mp 56 19145 3123
intro 19146
gen 19147
mp 93 19144 19148
intro 19149
* 69 198
* 17 226
= 19151 19152
imp 84 19153
all 19154
* 59 0
* 1 0
* 5 19157
= 19156 19158
ind 84
* 69 0
= 19161 1
* 5 0
= 5184 70
= 1 19163
mul0 1
law 19166
refl 19157
law 19168
subst 19165 19157 0 19167 19169
refl 19163
law 19171
subst 19164 0 19157 19170 19172
= 1 5184
mul0 5
law 19175
subst 19174 19163 0 19176 19172
subst 2009 19163 19158 19173 19177
mul0 59
law 19179
subst 19162 0 19158 19178 19180
mp 19159 19160 19181
* 426 6
= 19183 1
+ 82 69
* 426 5
+ 19186 426
= 19187 1
+ 83 69
+ 16029 426
= 19190 1
+ 59 5
* 17 19192
+ 69 17
* 117 19194
= 19195 331
= 1 17922
mulS 5 1
law 19198
refl 226
law 19200
subst 19197 226 19192 19199 19201
refl 19193
law 19203
subst 19196 19192 226 19202 19204
= 1 19195
+ 69 1
* 117 19207
+ 16029 331
= 19208 19209
spec 13622 59 13623
spec 19210 5 19211
subst 19206 19193 19189 19212 19204
subst 19191 19193 19152 19205 19213
= 19187 15120
refl 19185
law 19216
subst 19215 82 83 2004 19217
subst 19188 19189 19152 19214 19218
mulS 69 1
law 19220
subst 19184 19185 19152 19219 19221
intro 19222
gen 19223
mp 19155 19182 19224
gen 19225
gen 19226
mp 87 19150 19227
intro 19228
+ 117 17
* 19230 5
= 19231 1
* 1 18
* 5 19230
= 19234 1
+ 1369 64
+ 6915 3881
= 19237 1
+ 70 64
+ 153 3881
= 19240 5131
spec 66 1 2004
spec 65 5 19242
refl 19239
law 19244
subst 19241 64 59 19243 19245
= 19237 18002
spec 65 17 19242
refl 19236
law 19249
subst 19247 1369 70 19248 19250
subst 19238 19239 77 19246 19251
* 5 118
+ 6915 59
= 19253 19254
spec 73 17 12857
spec 19255 5 19256
subst 19235 19236 77 19252 19257
* 19230 1
* 1 19230
= 19259 19260
spec 66 18 2004
spec 19261 1 19262
subst 19232 19233 77 19258 19263
gen 19264
gen 19265
gen 19266
mp 81 19229 19267
intro 19268
* 17 18127
+ 69 225
= 19270 19271
imp 72 19272
all 19273
* 5 15367
+ 59 19163
= 19275 19276
ind 72
* 17 15337
= 19279 1
= 69 1
+ 59 0
+ 69 0
= 19283 19207
refl 19282
law 19285
subst 19284 0 19163 19177 19286
= 1 19283
add0 59
law 19289
subst 19288 19282 59 19290 19286
subst 19281 19282 19276 19287 19291
= 19279 70
refl 19275
law 19294
subst 19293 15367 1 15371 19295
subst 19280 59 19276 19292 19296
mp 19277 19278 19297
* 117 18143
= 19299 1
* 17 9
* 117 18141
= 19302 1
+ 68 17
* 117 18
+ 19305 117
= 19306 1
+ 71 17
+ 426 153
+ 19309 117
= 19310 1
+ 70 17
+ 69 19312
+ 153 117
+ 426 19314
+ 426 1
= 19315 19316
mulS 17 1
law 19318
subst 17844 225 19312 19319 17846
refl 19313
law 19321
subst 19317 19312 225 19320 19322
+ 19309 1
+ 426 5131
= 19324 19325
+ 6898 5
+ 19327 1
+ 6898 8
= 19328 19329
all 19330
spec 23 69 2004
spec 19331 70 19332
spec 19326 17 19333
subst 19311 19313 19271 19323 19334
= 19306 7778
refl 19304
law 19337
subst 19336 68 71 2004 19338
subst 19307 19308 19271 19335 19339
mulS 17 8
law 19341
subst 19303 19304 19271 19340 19342
= 19299 331
refl 19270
law 19345
subst 19344 18127 9 18146 19346
subst 19300 19301 19271 19343 19347
intro 19348
gen 19349
mp 19274 19298 19350
gen 19351
gen 19352
mp 75 19269 19353
intro 19354
= 226 16888
imp 65 19356
all 19357
= 19157 48
ind 65
= 19163 1
subst 5116 48 0 5114 5118
subst 19361 0 48 19362 19167
mp 19359 19360 19363
= 17922 1
= 19194 1
+ 64 5
* 6 17
= 1 19368
spec 62 1 2004
spec 61 5 19370
refl 16888
law 19372
subst 19369 16888 19367 19371 19373
= 19194 42
refl 19192
law 19376
subst 19375 59 64 2004 19377
subst 19366 19367 16888 19374 19378
subst 19365 19192 16888 19379 19199
intro 19380
gen 19381
mp 19358 19364 19382
gen 19383
mp 67 19355 19384
intro 19385
* 6 198
+ 226 198
= 19387 19388
imp 61 19389
all 19390
+ 19157 0
= 17011 19392
ind 61
= 17015 1
+ 19163 0
= 1 19396
add0 19157
law 19398
refl 19392
law 19400
subst 19397 19392 19157 19399 19401
subst 2009 19157 19392 19402 19170
subst 19395 0 19392 19403 17019
mp 19393 19394 19404
* 173 6
= 19406 1
+ 15590 173
= 19408 1
+ 60 6
+ 69 5
+ 19411 173
= 19412 1
+ 60 5
s 19414
+ 19411 17
s 19416
= 19417 1
+ 19192 1
s 19419
+ 19194 5
s 19421
= 19422 1
+ 19192 198
+ 19194 6
= 19425 18371
refl 19424
law 19427
subst 19426 19192 226 19202 19428
= 1 19425
addS 19192 1
law 19431
subst 19430 19424 19420 19432 19428
subst 19423 19424 19388 19429 19433
= 19417 198
+ 19411 1
+ 19207 5
= 19436 19437
+ 522 1
+ 19316 5
= 19439 19440
all 19441
spec 29 59 2004
spec 19442 1 19443
spec 19438 5 19444
refl 19415
law 19446
subst 19435 19414 19419 19445 19447
subst 19418 19420 19388 19434 19448
addS 60 5
law 19450
subst 19413 19415 19388 19449 19451
= 19408 18375
subst 19453 58 60 2004 17139
subst 19409 19410 19388 19452 19454
mulS 6 1
law 19456
subst 19407 17137 19388 19455 19457
intro 19458
gen 19459
mp 19391 19405 19460
gen 19461
mp 63 19386 19462
intro 19463
* 51 198
= 19465 198
imp 56 19466
all 19467
* 51 0
= 19469 0
ind 56
mul0 51
law 19472
mp 19470 19471 19473
* 51 6
= 19475 1
+ 55 51
+ 238 51
= 19478 1
+ 55 0
s 19480
+ 238 0
s 19482
= 19483 1
s 55
= 239 198
refl 19485
law 19487
subst 19486 55 1 2004 19488
= 19483 198
add0 55
law 19491
refl 19481
law 19493
subst 19490 19480 55 19492 19494
subst 19484 19485 198 19489 19495
addS 55 0
law 19497
subst 19479 19481 198 19496 19498
mulS 51 1
law 19500
subst 19476 19477 198 19499 19501
intro 19502
gen 19503
mp 19468 19474 19504
mp 57 19464 19505
intro 19506
= 1876 1
+ 19157 1
+ 19163 5
= 19510 1
= 19510 13
refl 19509
law 19513
subst 19512 19157 0 19167 19514
subst 19511 2 1 19132 19515
mulS 1 0
law 19517
subst 19508 19509 1 19516 19518
gen 19519
mp 54 19507 19520
intro 19521
* 0 198
= 19523 0
imp 49 19524
all 19525
* 0 0
= 19527 0
ind 49
mul0 0
law 19530
mp 19528 19529 19531
* 0 6
= 19533 1
+ 48 0
+ 5115 0
= 19536 1
add0 48
law 19538
subst 19537 48 0 2004 19539
mulS 0 1
law 19541
subst 19534 19535 0 19540 19542
intro 19543
gen 19544
mp 19526 19532 19545
mp 50 19522 19546
intro 19547
= 118 25
imp 19549 8277
= 133 8
imp 19551 5367
all 19552
spec 40 17 2004
spec 19553 5 19554
spec 19550 1 19555
= 140 1
= 18428 1
spec 14 5 15363
subst 19558 13 8 19559 2004
subst 19557 42 8 19560 18464
mp 36 19556 19561
intro 19562
gen 19563
gen 19564
gen 19565
mp 47 19548 19566
intro 19567
+ 17 198
= 19569 18127
imp 19570 37
imp 38 19571
all 19572
= 15337 15367
imp 19574 109
ind 38
subst 19112 15367 1 15371 2004
subst 1774 15337 1 19577 18387
intro 19578
mp 19575 19576 19579
= 18423 9
inj 25 8
law 19582
+ 117 6
= 19584 1
subst 19585 18127 9 18146 2004
= 1 19584
addS 17 1
law 19588
refl 19569
law 19590
subst 19587 19569 18423 19589 19591
subst 18426 19569 9 19586 19592
mp 19581 19583 19593
mp 36 2004 19594
intro 19595
intro 19596
gen 19597
mp 19573 19580 19598
gen 19599
gen 19600
mp 41 19568 19601
intro 19602
+ 117 18
= 19604 1
+ 19230 5
= 19606 1
+ 12763 1
+ 17 117
+ 19609 1
= 19610 13474
spec 12712 17 12713
spec 19611 1 19612
= 19606 13
spec 7779 5 7780
refl 19
law 19616
subst 19614 18 12763 19615 19617
subst 19607 19608 31 19613 19618
= 1 19606
+ 19230 1
= 19621 13473
spec 7834 5 7835
spec 19622 1 19623
subst 19620 19 20 19624 19617
subst 19605 19 31 19619 19625
gen 19626
gen 19627
gen 19628
mp 35 19603 19629
intro 19630
+ 17 13
+ 140 17
= 1 19633
spec 7834 1 7835
spec 12711 5 19635
refl 26
law 19637
subst 19634 26 19632 19636 19638
= 19604 118
refl 20
law 19641
subst 19640 8 13 13009 19642
subst 19605 19632 26 19639 19643
subst 19607 20 26 19644 19624
gen 19645
gen 19646
gen 19647
mp 30 19631 19648
intro 19649
+ 18 198
+ 17 18127
= 19651 19652
imp 21 19653
all 19654
+ 8 0
+ 5 15367
= 19656 19657
ind 21
+ 18 0
= 19660 1
= 18 25
= 1 15337
refl 15367
law 19664
subst 19663 15367 1 15371 19665
refl 8
law 19667
subst 19662 1 15367 19666 19668
add0 8
law 19670
subst 19661 8 19657 19669 19671
mp 19658 19659 19672
+ 19230 6
= 19674 1
s 19
s 19606
= 19677 1
s 20
s 19604
= 19680 1
+ 17 9
+ 117 18141
= 19683 118
refl 19682
law 19685
subst 19684 9 18127 18149 19686
= 1 19683
addS 17 8
law 19689
subst 19688 19682 19679 19690 19686
subst 19681 19682 19652 19687 19691
= 19677 198
refl 19676
law 19694
subst 19693 19 20 2004 19695
subst 19678 19679 19652 19692 19696
addS 18 1
law 19698
subst 19675 19676 19652 19697 19699
intro 19700
gen 19701
mp 19655 19673 19702
gen 19703
gen 19704
mp 24 19650 19705
intro 19706
= 18127 15309
imp 14 19708
all 19709
= 15367 2
ind 14
+ 0 5
= 1 19713
refl 2
law 19715
subst 19714 2 1 19132 19716
subst 19110 1 2 19717 15371
mp 19711 19712 19718
s 13
= 1 15312
spec 11 1 2004
spec 10 5 19722
subst 19721 15309 19720 19723 15383
= 18141 198
refl 9
law 19726
subst 19725 8 13 2004 19727
subst 18142 19720 15309 19724 19728
subst 18383 9 15309 19729 18146
intro 19730
gen 19731
mp 19710 19719 19732
gen 19733
mp 16 19707 19734
intro 19735
+ 6 198
s 18127
= 19737 19738
imp 10 19739
all 19740
+ 198 0
= 19742 15368
ind 10
+ 6 0
= 19745 1
subst 18327 1 15367 19666 18346
add0 198
law 19748
subst 19746 198 15368 19747 19749
mp 19743 19744 19750
+ 173 6
= 19752 1
s 7
s 15315
= 19755 1
s 9
s 18141
= 19758 198
refl 19757
law 19760
subst 19759 9 18127 18149 19761
= 19755 198
refl 19754
law 19764
subst 19763 7 9 2004 19765
subst 19756 19757 19738 19762 19766
addS 6 1
law 19768
subst 19753 19754 19738 19767 19769
intro 19770
gen 19771
mp 19741 19751 19772
gen 19773
mp 12 19736 19774
intro 19775
+ 0 198
= 19777 198
imp 3 19778
all 19779
+ 0 0
= 19781 0
ind 3
add0 0
law 19784
mp 19782 19783 19785
+ 0 6
= 19787 1
s 2
s 19713
= 19790 198
refl 19789
law 19792
subst 19791 2 1 2004 19793
addS 0 1
law 19795
subst 19788 19789 198 19794 19796
intro 19797
gen 19798
mp 19780 19786 19799
mp 4 19776 19800"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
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
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n1) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = (Nat.succ 0)))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((n3 * n1) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → False))))))) → (n1 = (Nat.succ 0))))))) :=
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
