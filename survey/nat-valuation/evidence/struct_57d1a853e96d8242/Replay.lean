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
= 3 3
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
= 113 3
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
imp 9 146
imp 13 146
v n6
= 34 151
imp 152 6
all 153
imp 154 6
imp 155 78
all 156
all 157
s 48
* 159 10
s 160
= 83 161
imp 162 6
all 163
imp 164 6
* 1 161
+ 166 0
= 23 167
imp 168 6
all 169
imp 170 6
imp 171 6
imp 165 172
imp 173 6
imp 174 6
imp 158 175
imp 176 6
imp 177 6
imp 32 178
imp 179 6
imp 180 6
all 181
imp 182 6
imp 183 6
all 184
imp 185 6
* 1 23
= 187 3
imp 188 6
imp 186 189
imp 190 6
imp 191 6
all 192
imp 193 6
= 126 23
imp 195 6
all 196
imp 197 6
imp 198 6
imp 125 199
imp 124 200
imp 201 6
imp 194 202
imp 203 6
imp 204 6
imp 150 205
imp 206 6
imp 207 6
imp 149 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 146
all 214
imp 215 6
imp 148 216
imp 217 6
all 218"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
= 104 51
imp 195 80
all 196
imp 197 80
= 5 0
imp 198 199
= 0 0
imp 201 199
s 51
+ 203 1
* 51 5
s 205
= 204 206
imp 207 80
all 208
imp 209 80
* 1 206
+ 211 51
= 17 212
imp 213 80
all 214
imp 215 80
imp 216 80
imp 210 217
imp 218 80
v n7
= 151 220
imp 221 80
all 222
imp 223 80
* 150 103
s 225
= 7 226
imp 227 80
all 228
imp 229 80
* 1 226
+ 231 5
= 118 232
imp 233 80
all 234
imp 235 80
imp 236 80
imp 230 237
imp 238 80
v n8
* 5 240
s 241
+ 242 1
s 150
* 244 103
s 245
= 243 246
imp 247 80
all 248
imp 249 80
* 1 246
+ 251 241
= 118 252
imp 253 80
all 254
imp 255 80
imp 256 80
imp 250 257
imp 258 80
imp 239 259
imp 224 260
all 261
all 262
s 103
+ 264 1
v n5
s 266
* 267 5
s 268
= 265 269
imp 270 80
all 271
imp 272 80
* 1 269
+ 274 103
= 17 275
imp 276 80
all 277
imp 278 80
imp 279 80
imp 273 280
imp 281 80
imp 282 80
imp 263 283
imp 284 80
imp 285 80
imp 219 286
imp 287 80
imp 288 80
all 289
imp 290 80
imp 291 80
all 292
imp 293 80
= 61 0
imp 295 80
imp 294 296
imp 297 80
imp 298 80
all 299
imp 300 80
= 204 103
imp 302 80
all 303
imp 304 80
imp 201 80
* 103 1
= 307 5
imp 308 80
all 309
imp 310 80
imp 311 80
imp 306 312
imp 305 313
imp 314 80
imp 301 315
imp 316 80
imp 317 80
imp 202 318
imp 319 80
imp 320 80
imp 200 321
imp 322 80
imp 323 199
all 324
all 325
all 326
imp 323 80
all 328
imp 329 80
imp 330 165
all 331
all 332
= 7 17
imp 334 80
all 335
imp 336 80
imp 174 337
all 338
all 339
s 118
+ 341 1
= 342 267
imp 343 80
all 344
imp 345 80
* 341 5
+ 347 103
= 348 266
* 341 1
+ 350 17
= 351 266
imp 352 178
imp 349 353
imp 346 354
all 355
all 356
all 357
all 358
all 359
all 360
= 151 264
imp 362 80
all 363
imp 364 80
* 264 1
+ 366 17
= 367 118
imp 368 80
all 369
imp 370 80
imp 371 80
imp 365 372
imp 373 80
= 7 264
imp 375 80
all 376
imp 377 80
+ 366 5
= 379 118
imp 380 80
all 381
imp 382 80
imp 383 80
imp 378 384
imp 385 80
imp 386 95
imp 374 387
all 388
all 389
all 390
all 391
* 226 1
+ 393 5
= 394 118
imp 395 80
all 396
imp 397 80
imp 398 80
imp 230 399
imp 400 80
imp 239 401
all 402
all 403
all 404
all 405
* 264 118
s 407
= 151 408
imp 409 80
all 410
imp 411 80
* 1 408
+ 413 17
= 266 414
imp 415 80
all 416
imp 417 80
imp 418 80
imp 412 419
imp 420 80
= 7 408
imp 422 80
all 423
imp 424 80
+ 413 5
= 266 426
imp 427 80
all 428
imp 429 80
imp 430 80
imp 425 431
imp 432 80
imp 433 95
imp 421 434
all 435
all 436
all 437
all 438
all 439
= 151 0
imp 441 80
all 442
imp 443 80
v n6
* 5 445
s 446
+ 447 1
= 448 246
imp 449 80
all 450
imp 451 80
+ 251 446
= 118 453
imp 454 80
all 455
imp 456 80
imp 457 80
imp 452 458
imp 459 80
imp 239 460
imp 444 461
all 462
all 463
= 265 206
imp 465 80
all 466
imp 467 80
+ 211 103
= 17 469
imp 470 80
all 471
imp 472 80
imp 473 80
imp 468 474
imp 475 80
imp 476 80
imp 464 477
imp 478 80
imp 479 80
imp 219 480
imp 481 80
imp 482 80
all 483
imp 484 80
imp 485 80
all 486
imp 487 80
= 1 51
imp 488 489
all 490
all 491
+ 51 1
= 493 6
imp 494 80
all 495
imp 496 80
all 497
= 379 17
imp 499 80
all 500
imp 501 80
imp 502 80
imp 378 503
imp 504 80
imp 505 80
all 506
imp 507 80
all 508
all 509
imp 401 239
all 511
all 512
all 513
all 514
imp 239 80
all 516
imp 517 80
all 518
all 519
all 520
s 445
= 151 522
imp 523 80
all 524
imp 525 80
* 5 220
s 527
+ 528 1
= 529 246
imp 530 80
all 531
imp 532 80
+ 251 527
= 118 534
imp 535 80
all 536
imp 537 80
imp 538 80
imp 533 539
imp 540 80
imp 239 541
imp 526 542
all 543
all 544
s 341
* 546 5
s 547
= 265 548
imp 549 80
all 550
imp 551 80
* 1 548
+ 553 103
= 17 554
imp 555 80
all 556
imp 557 80
imp 558 80
imp 552 559
imp 560 80
imp 561 80
imp 545 562
imp 563 80
imp 564 80
imp 219 565
imp 566 80
imp 567 80
all 568
imp 569 80
imp 570 80
all 571
imp 572 80
* 1 103
= 5 574
imp 575 80
imp 294 576
imp 577 80
imp 578 80
all 579
imp 580 80
imp 573 581
all 582
all 583
all 584
= 342 269
imp 586 80
all 587
imp 588 80
+ 274 118
= 17 590
imp 591 80
all 592
imp 593 80
imp 594 80
imp 589 595
imp 596 80
imp 597 80
imp 263 598
imp 599 80
imp 600 80
imp 219 601
imp 602 80
imp 603 80
all 604
imp 605 80
imp 606 80
all 607
imp 608 80
imp 294 95
imp 609 610
all 611
all 612
all 613
all 614
+ 266 1
= 616 51
imp 617 80
all 618
imp 619 80
= 17 0
imp 620 621
= 103 0
imp 623 621
= 151 240
imp 625 80
all 626
imp 627 80
v n10
* 5 629
s 630
+ 631 1
= 632 246
imp 633 80
all 634
imp 635 80
+ 251 630
= 118 637
imp 638 80
all 639
imp 640 80
imp 641 80
imp 636 642
imp 643 80
imp 239 644
imp 628 645
all 646
all 647
* 522 5
s 649
= 265 650
imp 651 80
all 652
imp 653 80
* 1 650
+ 655 103
= 17 656
imp 657 80
all 658
imp 659 80
imp 660 80
imp 654 661
imp 662 80
imp 663 80
imp 648 664
imp 665 80
imp 666 80
imp 219 667
imp 668 80
imp 669 80
all 670
imp 671 80
imp 672 80
all 673
imp 674 80
* 1 17
= 676 118
imp 677 80
imp 675 678
imp 679 80
imp 680 80
all 681
imp 682 80
= 204 266
imp 684 80
all 685
imp 686 80
imp 623 80
* 266 1
= 689 17
imp 690 80
all 691
imp 692 80
imp 693 80
imp 688 694
imp 687 695
imp 696 80
imp 683 697
imp 698 80
imp 699 80
imp 624 700
imp 701 80
imp 702 80
imp 622 703
imp 704 80
v n9
* 5 706
s 707
+ 708 1
= 709 246
imp 710 80
all 711
imp 712 80
+ 251 707
= 118 714
imp 715 80
all 716
imp 717 80
imp 718 80
imp 713 719
imp 720 80
imp 239 721
imp 224 722
all 723
all 724
imp 725 283
imp 726 80
imp 727 80
imp 219 728
imp 729 80
imp 730 80
all 731
imp 732 80
imp 733 80
all 734
imp 735 80
= 61 103
imp 736 737
imp 705 738
all 739
all 740
all 741
all 742
all 743
* 5 266
s 745
+ 746 1
= 747 246
imp 748 80
all 749
imp 750 80
+ 251 745
= 118 752
imp 753 80
all 754
imp 755 80
imp 756 80
imp 751 757
imp 758 80
imp 239 759
imp 444 760
all 761
all 762
imp 219 80
imp 763 764
imp 765 80
imp 766 80
imp 219 767
imp 768 80
imp 769 80
all 770
imp 771 80
imp 772 80
all 773
imp 774 80
all 775
= 119 51
imp 777 80
all 778
imp 779 80
imp 780 199
imp 621 199
imp 737 80
imp 736 783
imp 784 80
imp 785 80
all 786
imp 787 80
= 204 118
imp 789 80
all 790
imp 791 80
imp 621 80
* 118 1
= 794 5
imp 795 80
all 796
imp 797 80
imp 798 80
imp 793 799
imp 792 800
imp 801 80
imp 788 802
imp 803 80
imp 804 80
imp 782 805
imp 806 80
imp 807 80
imp 781 808
imp 809 80
= 1 17
imp 199 811
imp 810 812
all 813
all 814
all 815
all 816
imp 198 165
imp 201 165
= 151 445
imp 820 80
all 821
imp 822 80
imp 823 260
all 824
all 825
s 347
= 265 827
imp 828 80
all 829
imp 830 80
* 1 827
+ 832 103
= 17 833
imp 834 80
all 835
imp 836 80
imp 837 80
imp 831 838
imp 839 80
imp 840 80
imp 826 841
imp 842 80
imp 843 80
imp 219 844
imp 845 80
imp 846 80
all 847
imp 848 80
imp 849 80
all 850
imp 851 80
= 676 0
imp 853 80
imp 852 854
imp 855 80
imp 856 80
all 857
imp 858 80
= 307 17
imp 860 80
all 861
imp 862 80
imp 863 80
imp 306 864
imp 305 865
imp 866 80
imp 859 867
imp 868 80
imp 869 80
imp 819 870
imp 871 80
imp 872 80
imp 818 873
imp 874 80
imp 875 80
all 876
imp 877 80
imp 878 165
all 879
all 880
hyp
spec 332 1 882
mp 332 882 883
spec 880 1 882
mp 880 884 885
intro 886
gen 887
intro 888
imp 736 296
imp 890 80
imp 891 80
all 892
imp 893 80
imp 306 799
imp 792 895
imp 896 80
imp 894 897
imp 898 80
imp 899 80
imp 202 900
imp 901 80
imp 902 80
imp 781 903
imp 904 80
imp 199 165
imp 905 906
imp 620 199
imp 224 645
all 909
all 910
imp 911 283
imp 912 80
imp 913 80
imp 219 914
imp 915 80
imp 916 80
all 917
imp 918 80
imp 919 80
all 920
imp 921 80
imp 922 296
imp 923 80
imp 924 80
all 925
imp 926 80
= 689 5
imp 928 80
all 929
imp 930 80
imp 931 80
imp 306 932
imp 687 933
imp 934 80
imp 927 935
imp 936 80
imp 937 80
imp 202 938
imp 939 80
imp 940 80
imp 908 941
imp 942 80
imp 943 906
all 944
+ 445 1
= 946 51
imp 947 80
all 948
imp 949 80
imp 950 199
v n11
* 5 952
s 953
+ 954 1
= 955 246
imp 956 80
all 957
imp 958 80
+ 251 953
= 118 960
imp 961 80
all 962
imp 963 80
imp 964 80
imp 959 965
imp 966 80
imp 239 967
imp 224 968
all 969
all 970
imp 971 283
imp 972 80
imp 973 80
imp 219 974
imp 975 80
imp 976 80
all 977
imp 978 80
imp 979 80
all 980
imp 981 80
imp 982 783
imp 983 80
imp 984 80
all 985
imp 986 80
= 204 445
imp 988 80
all 989
imp 990 80
* 445 1
= 992 5
imp 993 80
all 994
imp 995 80
imp 996 80
imp 793 997
imp 991 998
imp 999 80
imp 987 1000
imp 1001 80
imp 1002 80
imp 782 1003
imp 1004 80
imp 1005 80
imp 951 1006
imp 1007 80
imp 1008 812
all 1009
all 1010
spec 816 17 882
spec 1011 0 1012
spec 945 1 1013
spec 907 5 1014
mp 875 1015 882
imp 905 199
imp 943 199
all 1018
spec 326 17 882
spec 1019 1 1020
spec 1017 5 1021
mp 875 1022 882
mp 165 1016 1023
mp 199 882 1024
intro 1025
gen 1026
mp 877 882 1027
intro 1028
dne 1029
intro 1030
gen 1031
gen 1032
mp 881 889 1033
intro 1034
= 204 827
imp 1036 80
all 1037
imp 1038 80
+ 832 51
= 17 1040
imp 1041 80
all 1042
imp 1043 80
imp 1044 80
imp 1039 1045
imp 1046 80
imp 1047 80
imp 826 1048
imp 1049 80
imp 1050 80
imp 219 1051
imp 1052 80
imp 1053 80
all 1054
imp 1055 80
imp 1056 80
all 1057
imp 1058 80
imp 950 623
= 118 0
imp 1061 623
= 151 706
imp 1063 80
all 1064
imp 1065 80
imp 1066 968
all 1067
all 1068
s 220
* 1070 5
s 1071
= 265 1072
imp 1073 80
all 1074
imp 1075 80
* 1 1072
+ 1077 103
= 17 1078
imp 1079 80
all 1080
imp 1081 80
imp 1082 80
imp 1076 1083
imp 1084 80
imp 1085 80
imp 1069 1086
imp 1087 80
imp 1088 80
imp 219 1089
imp 1090 80
imp 1091 80
all 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
= 676 266
imp 1098 80
imp 1097 1099
imp 1100 80
imp 1101 80
all 1102
imp 1103 80
imp 1061 80
= 992 17
imp 1106 80
all 1107
imp 1108 80
imp 1109 80
imp 1105 1110
imp 991 1111
imp 1112 80
imp 1104 1113
imp 1114 80
imp 1115 80
imp 1062 1116
imp 1117 80
imp 1118 80
imp 1060 1119
imp 1120 80
= 61 118
imp 675 1122
imp 1121 1123
all 1124
+ 220 1
= 1126 51
imp 1127 80
all 1128
imp 1129 80
imp 1130 621
= 266 0
imp 1132 621
v n12
* 5 1134
s 1135
+ 1136 1
= 1137 246
imp 1138 80
all 1139
imp 1140 80
+ 251 1135
= 118 1142
imp 1143 80
all 1144
imp 1145 80
imp 1146 80
imp 1141 1147
imp 1148 80
imp 239 1149
imp 628 1150
all 1151
all 1152
imp 1153 664
imp 1154 80
imp 1155 80
imp 219 1156
imp 1157 80
imp 1158 80
all 1159
imp 1160 80
imp 1161 80
all 1162
imp 1163 80
= 676 445
imp 1165 80
imp 1164 1166
imp 1167 80
imp 1168 80
all 1169
imp 1170 80
= 204 220
imp 1172 80
all 1173
imp 1174 80
imp 1132 80
* 220 1
= 1177 17
imp 1178 80
all 1179
imp 1180 80
imp 1181 80
imp 1176 1182
imp 1175 1183
imp 1184 80
imp 1171 1185
imp 1186 80
imp 1187 80
imp 1133 1188
imp 1189 80
imp 1190 80
imp 1131 1191
imp 1192 80
= 61 266
imp 982 1194
imp 1193 1195
all 1196
all 1197
+ 240 1
= 1199 51
imp 1200 80
all 1201
imp 1202 80
imp 1203 621
v n13
* 5 1205
s 1206
+ 1207 1
= 1208 246
imp 1209 80
all 1210
imp 1211 80
+ 251 1206
= 118 1213
imp 1214 80
all 1215
imp 1216 80
imp 1217 80
imp 1212 1218
imp 1219 80
imp 239 1220
imp 628 1221
all 1222
all 1223
imp 1224 664
imp 1225 80
imp 1226 80
imp 219 1227
imp 1228 80
imp 1229 80
all 1230
imp 1231 80
imp 1232 80
all 1233
imp 1234 80
imp 1235 678
imp 1236 80
imp 1237 80
all 1238
imp 1239 80
= 204 240
imp 1241 80
all 1242
imp 1243 80
* 240 1
= 1245 17
imp 1246 80
all 1247
imp 1248 80
imp 1249 80
imp 688 1250
imp 1244 1251
imp 1252 80
imp 1240 1253
imp 1254 80
imp 1255 80
imp 624 1256
imp 1257 80
imp 1258 80
imp 1204 1259
imp 1260 80
imp 224 1150
all 1262
all 1263
imp 1264 283
imp 1265 80
imp 1266 80
imp 219 1267
imp 1268 80
imp 1269 80
all 1270
imp 1271 80
imp 1272 80
all 1273
imp 1274 80
imp 1275 737
imp 1261 1276
all 1277
all 1278
all 1279
spec 743 103 882
spec 1280 17 1281
spec 1198 5 1282
spec 1125 1 1283
spec 739 51 1284
mp 810 1285 882
= 151 266
imp 1287 80
all 1288
imp 1289 80
imp 1290 722
all 1291
all 1292
* 264 5
s 1294
= 204 1295
imp 1296 80
all 1297
imp 1298 80
* 1 1295
+ 1300 51
= 17 1301
imp 1302 80
all 1303
imp 1304 80
imp 1305 80
imp 1299 1306
imp 1307 80
imp 1308 80
imp 1293 1309
imp 1310 80
imp 1311 80
imp 219 1312
imp 1313 80
imp 1314 80
all 1315
imp 1316 80
imp 1317 80
all 1318
imp 1319 80
refl 5
law 1321
subst 811 5 0 882 1322
spec 775 103 882
subst 1320 0 5 1323 1324
mp 1059 1286 1325
= 1 205
spec 53 1 882
refl 52
law 1329
subst 1327 52 1 1328 1330
subst 95 52 17 1326 1331
intro 1332
intro 1333
gen 1334
gen 1335
gen 1336
gen 1337
mp 817 1035 1338
intro 1339
= 51 212
imp 1341 80
all 1342
imp 1343 80
imp 1344 80
imp 210 1345
imp 1346 80
= 51 232
imp 1348 80
all 1349
imp 1350 80
imp 1351 80
imp 230 1352
imp 1353 80
* 5 118
s 1355
+ 1356 1
= 1357 246
imp 1358 80
all 1359
imp 1360 80
+ 251 1355
= 51 1362
imp 1363 80
all 1364
imp 1365 80
imp 1366 80
imp 1361 1367
imp 1368 80
imp 1354 1369
imp 444 1370
all 1371
all 1372
imp 1347 80
imp 1373 1374
imp 1375 80
imp 1376 80
imp 1347 1377
imp 1378 80
imp 1379 80
all 1380
imp 1381 80
spec 773 51 882
* 51 51
s 1384
= 204 1385
imp 1386 80
all 1387
imp 1388 80
* 1 1385
+ 1390 51
= 51 1391
imp 1392 80
all 1393
imp 1394 80
imp 1395 80
imp 1389 1396
imp 1397 80
* 150 51
s 1399
= 7 1400
imp 1401 80
all 1402
imp 1403 80
* 1 1400
+ 1405 5
= 51 1406
imp 1407 80
all 1408
imp 1409 80
imp 1410 80
imp 1404 1411
imp 1412 80
* 5 103
s 1414
+ 1415 1
* 244 51
s 1417
= 1416 1418
imp 1419 80
all 1420
imp 1421 80
* 1 1418
+ 1423 1414
= 51 1424
imp 1425 80
all 1426
imp 1427 80
imp 1428 80
imp 1422 1429
imp 1430 80
imp 1413 1431
imp 444 1432
all 1433
all 1434
imp 1398 80
imp 1435 1436
imp 1437 80
imp 1438 80
imp 1398 1439
imp 1440 80
spec 1380 51 882
+ 203 0
= 1443 1385
spec 1387 0 882
= 1443 1
+ 51 51
= 1 1385
= 1385 1
= 1 1447
= 1447 1
+ 51 0
s 1452
= 1453 167
add0 51
law 1455
refl 1453
law 1457
subst 1454 1452 51 1456 1458
addS 51 0
law 1460
subst 1451 1453 203 1459 1461
refl 1447
law 1463
subst 1450 1447 203 1462 1464
= 1385 167
spec 53 51 882
refl 1385
law 1468
subst 1466 1384 51 1467 1469
subst 1449 203 1447 1465 1470
subst 1448 1385 1447 1471 1469
+ 1447 0
add0 1447
law 1474
+ 1 0
= 1443 1476
refl 1443
law 1478
subst 1477 203 1447 1465 1479
subst 1446 1473 1447 1475 1480
subst 1446 1447 1385 1472 1481
mp 1444 1445 1482
intro 1483
mp 1389 882 1484
* 0 1385
+ 1486 51
= 51 1487
spec 1393 0 882
= 1 1487
= 1487 1
+ 0 51
spec 3 51 882
+ 1 51
= 1487 1494
= 1486 1
* 0 1447
spec 49 1447 882
= 1486 48
refl 1486
law 1500
subst 1499 1385 1447 1471 1501
subst 1496 1497 0 1498 1502
refl 1487
law 1504
subst 1495 1486 0 1503 1505
subst 1491 1492 51 1493 1506
subst 1490 1487 51 1507 1505
mp 1488 1489 1508
intro 1509
mp 1395 1485 1510
intro 1511
mp 1398 882 1512
= 151 17
imp 1514 80
all 1515
imp 1516 80
spec 163 5 882
= 2 17
imp 1519 80
all 1520
imp 1521 80
= 265 0
imp 1523 80
all 1524
imp 1525 80
= 265 5
imp 1527 80
all 1528
imp 1529 80
imp 88 1530
imp 1526 1531
= 342 17
imp 1533 80
all 1534
imp 1535 80
= 342 5
imp 1537 80
all 1538
imp 1539 80
imp 99 1540
imp 1536 1541
all 1542
spec 116 6 882
spec 1543 0 1544
spec 1532 5 1545
mp 444 1546 882
spec 88 5 882
mp 1522 1547 1548
mp 1517 1518 1549
intro 1550
dne 1551
intro 1552
intro 1553
gen 1554
gen 1555
mp 1435 882 1556
mp 1398 1557 1512
intro 1558
mp 1438 1513 1559
intro 1560
mp 1441 1442 1561
intro 1562
mp 1382 1383 1563
intro 1564
gen 1565
mp 776 1340 1566
intro 1567
* 5 17
= 1569 118
= 574 266
= 342 650
imp 1572 80
all 1573
imp 1574 80
+ 655 118
= 17 1576
imp 1577 80
all 1578
imp 1579 80
imp 1580 80
imp 1575 1581
imp 1582 80
imp 1583 80
imp 648 1584
imp 1585 80
imp 1586 80
imp 219 1587
imp 1588 80
imp 1589 80
all 1590
imp 1591 80
imp 1592 80
all 1593
imp 1594 80
= 342 1072
imp 1596 80
all 1597
imp 1598 80
+ 1077 118
= 17 1600
imp 1601 80
all 1602
imp 1603 80
imp 1604 80
imp 1599 1605
imp 1606 80
imp 1607 80
imp 1069 1608
imp 1609 80
imp 1610 80
imp 219 1611
imp 1612 80
imp 1613 80
all 1614
imp 1615 80
imp 1616 80
all 1617
imp 1618 80
imp 1097 95
imp 1619 1620
= 151 629
imp 1622 80
all 1623
imp 1624 80
imp 1625 1150
all 1626
all 1627
s 240
* 1629 5
s 1630
= 342 1631
imp 1632 80
all 1633
imp 1634 80
* 1 1631
+ 1636 118
= 17 1637
imp 1638 80
all 1639
imp 1640 80
imp 1641 80
imp 1635 1642
imp 1643 80
imp 1644 80
imp 1628 1645
imp 1646 80
imp 1647 80
imp 219 1648
imp 1649 80
imp 1650 80
all 1651
imp 1652 80
imp 1653 80
all 1654
imp 1655 80
= 265 1631
imp 1657 80
all 1658
imp 1659 80
+ 1636 103
= 17 1661
imp 1662 80
all 1663
imp 1664 80
imp 1665 80
imp 1660 1666
imp 1667 80
imp 1668 80
imp 1628 1669
imp 1670 80
imp 1671 80
imp 219 1672
imp 1673 80
imp 1674 80
all 1675
imp 1676 80
imp 1677 80
all 1678
imp 1679 80
imp 1680 95
imp 1656 1681
all 1682
imp 224 1221
all 1684
all 1685
imp 1686 598
imp 1687 80
imp 1688 80
imp 219 1689
imp 1690 80
imp 1691 80
all 1692
imp 1693 80
imp 1694 80
all 1695
imp 1696 80
imp 1686 283
imp 1698 80
imp 1699 80
imp 219 1700
imp 1701 80
imp 1702 80
all 1703
imp 1704 80
imp 1705 80
all 1706
imp 1707 80
imp 1708 95
imp 1697 1709
all 1710
all 1711
spec 614 266 882
spec 1712 103 1713
spec 1683 1 1714
spec 1621 5 1715
mp 675 1716 882
mp 1595 1717 882
subst 1571 1 5 1718 882
intro 1719
mp 677 882 882
intro 1721
intro 1722
mp 679 882 1723
intro 1724
dne 1725
mp 677 1720 1726
intro 1727
mp 675 882 882
intro 1729
intro 1730
mp 679 882 1731
intro 1732
dne 1733
mp 675 1728 1734
intro 1735
mp 680 1736 882
mp 1570 882 1737
intro 1738
gen 1739
mp 682 882 1740
intro 1741
dne 1742
intro 1743
mp 696 882 882
intro 1745
intro 1746
mp 698 882 1747
intro 1748
dne 1749
mp 696 1744 1750
intro 1751
mp 683 882 882
intro 1753
intro 1754
mp 698 882 1755
intro 1756
dne 1757
mp 683 1752 1758
intro 1759
mp 699 882 882
intro 1761
intro 1762
mp 701 882 1763
intro 1764
dne 1765
mp 699 1760 1766
intro 1767
mp 624 882 882
intro 1769
intro 1770
mp 701 882 1771
intro 1772
dne 1773
mp 624 1768 1774
intro 1775
mp 702 882 882
intro 1777
intro 1778
mp 704 882 1779
intro 1780
dne 1781
mp 702 1776 1782
intro 1783
mp 622 882 882
intro 1785
intro 1786
mp 704 882 1787
intro 1788
dne 1789
mp 622 1784 1790
intro 1791
mp 705 1792 882
intro 1793
intro 1794
gen 1795
gen 1796
gen 1797
gen 1798
gen 1799
mp 744 1568 1800
intro 1801
= 151 1070
imp 1803 80
all 1804
imp 1805 80
imp 1806 260
all 1807
all 1808
s 267
* 1810 5
s 1811
= 342 1812
imp 1813 80
all 1814
imp 1815 80
* 1 1812
+ 1817 118
= 17 1818
imp 1819 80
all 1820
imp 1821 80
imp 1822 80
imp 1816 1823
imp 1824 80
imp 1825 80
imp 1809 1826
imp 1827 80
imp 1828 80
imp 219 1829
imp 1830 80
imp 1831 80
all 1832
imp 1833 80
imp 1834 80
all 1835
imp 1836 80
= 265 1812
imp 1838 80
all 1839
imp 1840 80
+ 1817 103
= 17 1842
imp 1843 80
all 1844
imp 1845 80
imp 1846 80
imp 1841 1847
imp 1848 80
imp 1849 80
imp 1809 1850
imp 1851 80
imp 1852 80
imp 219 1853
imp 1854 80
imp 1855 80
all 1856
imp 1857 80
imp 1858 80
all 1859
imp 1860 80
imp 1861 95
imp 1837 1862
all 1863
all 1864
imp 613 1865
all 1866
imp 444 542
all 1868
all 1869
= 342 206
imp 1871 80
all 1872
imp 1873 80
+ 211 118
= 17 1875
imp 1876 80
all 1877
imp 1878 80
imp 1879 80
imp 1874 1880
imp 1881 80
imp 1882 80
imp 1870 1883
imp 1884 80
imp 1885 80
imp 219 1886
imp 1887 80
imp 1888 80
all 1889
imp 1890 80
imp 1891 80
all 1892
imp 1893 80
imp 1870 477
imp 1895 80
imp 1896 80
imp 219 1897
imp 1898 80
imp 1899 80
all 1900
imp 1901 80
imp 1902 80
all 1903
imp 1904 80
imp 1905 95
imp 1894 1906
all 1907
all 1908
ind 613
= 17 1
= 1 5
imp 444 260
all 1913
all 1914
imp 1915 477
imp 1916 80
imp 1917 80
imp 219 1918
imp 1919 80
imp 1920 80
all 1921
imp 1922 80
imp 1923 80
all 1924
imp 1925 80
imp 1926 489
spec 491 17 882
spec 1927 1 1928
mp 1905 1929 882
refl 1
law 1931
subst 1912 1 51 1930 1932
spec 1927 5 1928
mp 1894 1934 882
subst 1911 51 1 1933 1935
intro 1936
intro 1937
gen 1938
gen 1939
mp 1909 1910 1940
imp 628 722
all 1942
all 1943
imp 1944 664
imp 1945 80
imp 1946 80
imp 219 1947
imp 1948 80
imp 1949 80
all 1950
imp 1951 80
imp 1952 80
all 1953
imp 1954 80
* 1 118
= 17 1956
imp 1957 80
imp 1955 1958
imp 1959 80
imp 1960 80
all 1961
= 151 1629
imp 1963 80
all 1964
imp 1965 80
imp 1966 722
all 1967
all 1968
s 522
* 1970 5
s 1971
= 265 1972
imp 1973 80
all 1974
imp 1975 80
* 1 1972
+ 1977 103
= 17 1978
imp 1979 80
all 1980
imp 1981 80
imp 1982 80
imp 1976 1983
imp 1984 80
imp 1985 80
imp 1969 1986
imp 1987 80
imp 1988 80
imp 219 1989
imp 1990 80
imp 1991 80
all 1992
imp 1993 80
imp 1994 80
all 1995
imp 1996 80
imp 1066 645
all 1998
all 1999
imp 2000 1086
imp 2001 80
imp 2002 80
imp 219 2003
imp 2004 80
imp 2005 80
all 2006
imp 2007 80
imp 2008 80
all 2009
imp 2010 80
* 1 266
= 5 2012
imp 2013 80
imp 2011 2014
imp 2015 80
imp 2016 80
all 2017
imp 2018 80
imp 1997 2019
imp 526 645
all 2021
all 2022
imp 2023 562
imp 2024 80
imp 2025 80
imp 219 2026
imp 2027 80
imp 2028 80
all 2029
imp 2030 80
imp 2031 80
all 2032
imp 2033 80
* 1 445
= 5 2035
imp 2036 80
imp 982 2037
imp 2038 80
imp 2039 80
all 2040
imp 2041 80
imp 2034 2042
all 2043
spec 584 103 882
spec 2044 17 2045
spec 2020 5 2046
mp 1837 2047 882
= 17 2012
imp 2049 80
imp 2011 2050
imp 2051 80
imp 2052 80
all 2053
= 342 1972
imp 2055 80
all 2056
imp 2057 80
+ 1977 118
= 17 2059
imp 2060 80
all 2061
imp 2062 80
imp 2063 80
imp 2058 2064
imp 2065 80
imp 2066 80
imp 1969 2067
imp 2068 80
imp 2069 80
imp 219 2070
imp 2071 80
imp 2072 80
all 2073
imp 2074 80
imp 2075 80
all 2076
imp 2077 80
s 706
= 151 2079
imp 2080 80
all 2081
imp 2082 80
imp 2083 645
all 2084
all 2085
s 1070
* 2087 5
s 2088
= 265 2089
imp 2090 80
all 2091
imp 2092 80
* 1 2089
+ 2094 103
= 17 2095
imp 2096 80
all 2097
imp 2098 80
imp 2099 80
imp 2093 2100
imp 2101 80
imp 2102 80
imp 2086 2103
imp 2104 80
imp 2105 80
imp 219 2106
imp 2107 80
imp 2108 80
all 2109
imp 2110 80
imp 2111 80
all 2112
imp 2113 80
imp 1625 968
all 2115
all 2116
imp 2117 1669
imp 2118 80
imp 2119 80
imp 219 2120
imp 2121 80
imp 2122 80
all 2123
imp 2124 80
imp 2125 80
all 2126
imp 2127 80
imp 2128 2037
imp 2129 80
imp 2130 80
all 2131
imp 2132 80
imp 2114 2133
imp 526 968
all 2135
all 2136
imp 2137 562
imp 2138 80
imp 2139 80
imp 219 2140
imp 2141 80
imp 2142 80
all 2143
imp 2144 80
imp 2145 80
all 2146
imp 2147 80
* 1 220
= 5 2149
imp 2150 80
imp 1275 2151
imp 2152 80
imp 2153 80
all 2154
imp 2155 80
imp 2148 2156
all 2157
spec 584 118 882
spec 2158 103 2159
spec 2134 5 2160
mp 2078 2161 882
= 103 17
= 118 1
* 17 445
= 2165 1
= 1 103
mp 2049 882 882
intro 2168
intro 2169
mp 2051 882 2170
intro 2171
dne 2172
refl 17
law 2174
subst 2167 17 2012 2173 2175
= 2165 2035
imp 2000 1608
imp 2178 80
imp 2179 80
imp 219 2180
imp 2181 80
imp 2182 80
all 2183
imp 2184 80
imp 2185 80
all 2186
imp 2187 80
+ 267 1
= 2189 1631
imp 2190 80
all 2191
imp 2192 80
+ 1636 266
= 17 2194
imp 2195 80
all 2196
imp 2197 80
imp 2198 80
imp 2193 2199
imp 2200 80
imp 2201 80
imp 2117 2202
imp 2203 80
imp 2204 80
imp 219 2205
imp 2206 80
imp 2207 80
all 2208
imp 2209 80
imp 2210 80
all 2211
imp 2212 80
imp 2128 1911
imp 2213 2214
= 151 952
imp 2216 80
all 2217
imp 2218 80
imp 2219 1150
all 2220
all 2221
* 2079 5
s 2223
= 342 2224
imp 2225 80
all 2226
imp 2227 80
* 1 2224
+ 2229 118
= 17 2230
imp 2231 80
all 2232
imp 2233 80
imp 2234 80
imp 2228 2235
imp 2236 80
imp 2237 80
imp 2222 2238
imp 2239 80
imp 2240 80
imp 219 2241
imp 2242 80
imp 2243 80
all 2244
imp 2245 80
imp 2246 80
all 2247
imp 2248 80
= 265 2224
imp 2250 80
all 2251
imp 2252 80
+ 2229 103
= 17 2254
imp 2255 80
all 2256
imp 2257 80
imp 2258 80
imp 2253 2259
imp 2260 80
imp 2261 80
imp 2222 2262
imp 2263 80
imp 2264 80
imp 219 2265
imp 2266 80
imp 2267 80
all 2268
imp 2269 80
imp 2270 80
all 2271
imp 2272 80
imp 2273 95
imp 2249 2274
all 2275
spec 2276 5 882
spec 2215 1 2277
= 103 745
imp 2279 80
imp 2188 2280
mp 2188 882 882
intro 2282
intro 2283
mp 2281 882 2284
intro 2285
dne 2286
mp 2188 2278 2287
mp 2011 882 882
intro 2289
intro 2290
mp 2051 882 2291
intro 2292
dne 2293
mp 2011 2288 2294
refl 745
law 2296
subst 2177 5 1 2295 2297
subst 2166 2012 17 2176 2298
mp 2279 882 882
intro 2300
intro 2301
mp 2281 882 2302
intro 2303
dne 2304
subst 2164 745 17 2299 2305
mp 2163 882 2306
intro 2307
gen 2308
mp 2054 2162 2309
intro 2310
dne 2311
mp 37 882 2312
intro 2313
gen 2314
mp 1962 2048 2315
intro 2316
dne 2317
intro 2318
intro 2319
gen 2320
gen 2321
intro 2322
gen 2323
mp 1867 1941 2324
gen 2325
mp 615 1802 2326
intro 2327
imp 1962 80
= 103 2012
imp 2330 80
imp 2011 2331
imp 2332 80
imp 2333 80
all 2334
imp 2335 80
* 267 17
s 2337
= 7 2338
imp 2339 80
all 2340
imp 2341 80
* 1 2338
+ 2343 5
= 103 2344
imp 2345 80
all 2346
imp 2347 80
imp 2348 80
imp 2342 2349
imp 2350 80
imp 2351 80
all 2352
= 266 232
imp 2354 80
all 2355
imp 2356 80
imp 2357 80
imp 230 2358
imp 2359 80
imp 2360 80
all 2361
imp 2362 80
all 2363
spec 520 5 882
spec 2364 1 2365
spec 518 103 2366
= 118 2035
imp 2368 80
imp 2128 2369
imp 2370 80
imp 2371 80
all 2372
imp 2373 80
spec 2372 1 882
= 118 212
imp 2376 80
all 2377
imp 2378 80
imp 2379 80
imp 210 2380
imp 2381 80
= 445 232
imp 2383 80
all 2384
imp 2385 80
imp 2386 80
imp 230 2387
imp 2388 80
= 445 714
imp 2390 80
all 2391
imp 2392 80
imp 2393 80
imp 713 2394
imp 2395 80
imp 2389 2396
imp 628 2397
all 2398
all 2399
= 151 650
imp 2401 80
all 2402
imp 2403 80
+ 655 17
= 118 2405
imp 2406 80
all 2407
imp 2408 80
imp 2409 80
imp 2404 2410
imp 2411 80
imp 2412 80
imp 2400 2413
imp 2414 80
imp 2415 80
imp 2382 2416
imp 2417 80
imp 2418 80
all 2419
imp 2420 80
spec 2009 17 882
* 51 17
s 2423
= 204 2424
imp 2425 80
all 2426
imp 2427 80
* 1 2424
+ 2429 51
= 103 2430
imp 2431 80
all 2432
imp 2433 80
imp 2434 80
imp 2428 2435
imp 2436 80
* 150 118
s 2438
= 7 2439
imp 2440 80
all 2441
imp 2442 80
* 1 2439
+ 2444 5
= 266 2445
imp 2446 80
all 2447
imp 2448 80
imp 2449 80
imp 2443 2450
imp 2451 80
* 244 118
s 2453
= 243 2454
imp 2455 80
all 2456
imp 2457 80
* 1 2454
+ 2459 241
= 266 2460
imp 2461 80
all 2462
imp 2463 80
imp 2464 80
imp 2458 2465
imp 2466 80
imp 2452 2467
imp 224 2468
all 2469
all 2470
imp 2471 2352
imp 2472 80
imp 2473 80
imp 2437 2474
imp 2475 80
spec 2419 5 882
mp 2437 882 882
= 265 1629
imp 2479 80
all 2480
imp 2481 80
* 264 266
s 2483
= 7 2484
imp 2485 80
all 2486
imp 2487 80
* 1 2484
+ 2489 5
= 445 2490
imp 2491 80
all 2492
imp 2493 80
imp 2494 80
imp 2488 2495
imp 2496 80
s 264
* 2498 266
s 2499
= 709 2500
imp 2501 80
all 2502
imp 2503 80
* 1 2500
+ 2505 707
= 445 2506
imp 2507 80
all 2508
imp 2509 80
imp 2510 80
imp 2504 2511
imp 2512 80
imp 2497 2513
imp 2482 2514
* 150 445
s 2516
= 7 2517
imp 2518 80
all 2519
imp 2520 80
* 1 2517
+ 2522 5
= 220 2523
imp 2524 80
all 2525
imp 2526 80
imp 2527 80
imp 2521 2528
imp 2529 80
* 244 445
s 2531
= 632 2532
imp 2533 80
all 2534
imp 2535 80
* 1 2532
+ 2537 630
= 220 2538
imp 2539 80
all 2540
imp 2541 80
imp 2542 80
imp 2536 2543
imp 2544 80
imp 2530 2545
imp 2083 2546
all 2547
spec 2548 5 882
spec 2515 1 2549
= 1126 1070
imp 2551 80
all 2552
imp 2553 80
= 265 240
imp 2555 80
all 2556
imp 2557 80
= 1199 5
imp 2559 80
all 2560
imp 2561 80
imp 2562 1530
imp 2558 2563
spec 1543 445 1544
spec 2564 522 2565
mp 224 2566 882
spec 93 445 882
mp 2554 2567 2568
mp 1806 2550 2569
mp 2452 2570 882
intro 2571
intro 2572
gen 2573
gen 2574
mp 2471 882 2575
mp 2351 2576 882
intro 2577
mp 2473 2478 2578
intro 2579
mp 2476 2477 2580
intro 2581
mp 2421 2422 2582
intro 2583
mp 2011 882 2584
* 1810 17
s 2586
= 448 2587
imp 2588 80
all 2589
imp 2590 80
* 1 2587
+ 2592 446
= 103 2593
imp 2594 80
all 2595
imp 2596 80
imp 2597 80
imp 2591 2598
imp 2599 80
= 342 2587
imp 2601 80
all 2602
imp 2603 80
+ 2592 118
= 103 2605
imp 2606 80
all 2607
imp 2608 80
imp 2609 80
imp 2604 2610
imp 2611 80
* 1970 103
s 2613
= 2189 2614
imp 2615 80
all 2616
imp 2617 80
* 1 2614
+ 2619 266
= 118 2620
imp 2621 80
all 2622
imp 2623 80
imp 2624 80
imp 2618 2625
imp 2626 80
= 7 2614
imp 2628 80
all 2629
imp 2630 80
+ 2619 5
= 118 2632
imp 2633 80
all 2634
imp 2635 80
imp 2636 80
imp 2631 2637
imp 2638 80
imp 2639 2164
imp 2627 2640
* 2087 118
s 2642
= 151 2643
imp 2644 80
all 2645
imp 2646 80
* 1 2643
+ 2648 17
= 266 2649
imp 2650 80
all 2651
imp 2652 80
imp 2653 80
imp 2647 2654
imp 2655 80
= 7 2643
imp 2657 80
all 2658
imp 2659 80
+ 2648 5
= 266 2661
imp 2662 80
all 2663
imp 2664 80
imp 2665 80
imp 2660 2666
imp 2667 80
imp 2668 95
imp 2656 2669
all 2670
= 151 2484
imp 2672 80
all 2673
imp 2674 80
+ 2489 17
= 445 2676
imp 2677 80
all 2678
imp 2679 80
imp 2680 80
imp 2675 2681
imp 2682 80
imp 2497 95
imp 2683 2684
all 2685
all 2686
= 220 414
imp 2688 80
all 2689
imp 2690 80
imp 2691 80
imp 412 2692
imp 2693 80
= 220 426
imp 2695 80
all 2696
imp 2697 80
imp 2698 80
imp 425 2699
imp 2700 80
imp 2701 95
imp 2694 2702
all 2703
all 2704
all 2705
spec 439 17 882
spec 2706 5 2707
spec 2687 341 2708
spec 2671 103 2709
spec 2641 2012 2710
mp 2612 2711 882
= 2189 267
imp 2713 80
all 2714
imp 2715 80
+ 522 1
= 2717 522
imp 2718 80
all 2719
imp 2720 80
* 522 103
s 2722
= 7 2723
imp 2724 80
all 2725
imp 2726 80
* 1 2723
+ 2728 5
= 118 2729
imp 2730 80
all 2731
imp 2732 80
imp 2733 80
imp 2727 2734
imp 2735 80
= 529 2614
imp 2737 80
all 2738
imp 2739 80
+ 2619 527
= 118 2741
imp 2742 80
all 2743
imp 2744 80
imp 2745 80
imp 2740 2746
imp 2747 80
imp 2736 2748
imp 2721 2749
imp 1806 2468
all 2751
spec 2752 118 882
spec 2750 1 2753
spec 83 341 882
mp 2716 2754 2755
mp 2351 2756 882
mp 2600 2712 2757
mp 2330 2585 2758
intro 2759
mp 2333 2375 2760
intro 2761
mp 2374 882 2762
intro 2763
gen 2764
mp 2353 2367 2765
intro 2766
dne 2767
intro 2768
mp 561 882 882
intro 2770
intro 2771
mp 563 882 2772
intro 2773
dne 2774
mp 561 2769 2775
intro 2776
mp 545 882 882
intro 2778
intro 2779
mp 563 882 2780
intro 2781
dne 2782
mp 545 2777 2783
intro 2784
mp 564 882 882
intro 2786
intro 2787
mp 566 882 2788
intro 2789
dne 2790
mp 564 2785 2791
intro 2792
mp 219 882 882
intro 2794
intro 2795
mp 566 882 2796
intro 2797
dne 2798
mp 219 2793 2799
intro 2800
mp 567 2801 882
mp 2336 882 2802
intro 2803
gen 2804
mp 569 882 2805
intro 2806
dne 2807
mp 2329 882 2808
intro 2809
gen 2810
mp 572 882 2811
intro 2812
dne 2813
intro 2814
gen 2815
gen 2816
gen 2817
mp 585 2328 2818
intro 2819
imp 401 80
all 2821
* 408 1
+ 2823 5
= 2824 17
imp 2825 80
all 2826
imp 2827 80
imp 2828 80
imp 425 2829
imp 2830 80
imp 2831 80
all 2832
imp 2833 80
* 167 5
spec 509 2835 882
spec 2834 17 2836
imp 433 80
all 2838
imp 2839 80
spec 2838 1 882
= 2824 266
imp 2842 80
all 2843
imp 2844 80
imp 2845 80
imp 425 2846
imp 2847 80
imp 2848 433
* 150 266
s 2850
= 7 2851
imp 2852 80
all 2853
imp 2854 80
* 2851 1
+ 2856 5
= 2857 445
imp 2858 80
all 2859
imp 2860 80
imp 2861 80
imp 2855 2862
imp 2863 80
* 1 2851
+ 2865 5
= 445 2866
imp 2867 80
all 2868
imp 2869 80
imp 2870 80
imp 2855 2871
imp 2872 80
imp 2864 2873
all 2874
= 394 220
imp 2876 80
all 2877
imp 2878 80
imp 2879 80
imp 230 2880
imp 2881 80
= 220 232
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
imp 230 2887
imp 2888 80
imp 2882 2889
all 2890
all 2891
spec 514 103 882
spec 2892 17 2893
spec 2875 5 2894
spec 2849 1 2895
mp 401 2896 882
mp 239 2841 2897
intro 2898
mp 2840 882 2899
intro 2900
gen 2901
mp 2822 2837 2902
intro 2903
dne 2904
gen 2905
gen 2906
gen 2907
mp 521 2820 2908
intro 2909
mp 230 882 882
intro 2911
intro 2912
mp 400 882 2913
intro 2914
dne 2915
mp 230 882 2916
mp 398 882 882
intro 2918
intro 2919
mp 400 882 2920
intro 2921
dne 2922
spec 416 1 882
= 266 1
* 408 5
+ 2926 17
= 2927 42
= 2823 413
spec 63 226 882
spec 2929 1 2930
refl 394
law 2932
subst 2928 393 231 2931 2933
= 1 2927
subst 2935 394 118 882 2933
subst 2925 394 232 2934 2936
mp 233 2924 2937
intro 2938
mp 418 882 2939
intro 2940
gen 2941
mp 397 2923 2942
intro 2943
dne 2944
mp 236 2917 2945
intro 2946
intro 2947
gen 2948
gen 2949
gen 2950
gen 2951
mp 515 2910 2952
intro 2953
= 379 150
imp 2955 80
all 2956
imp 2957 80
imp 2958 80
imp 378 2959
imp 2960 80
imp 2961 80
all 2962
imp 2963 80
imp 508 2964
all 2965
= 7 150
imp 2967 80
all 2968
imp 2969 80
* 150 1
+ 2971 5
= 2972 0
imp 2973 80
all 2974
imp 2975 80
imp 2976 80
imp 2970 2977
imp 2978 80
imp 2979 80
all 2980
imp 2981 80
ind 508
+ 55 0
= 2984 0
imp 2985 80
all 2986
imp 2987 80
imp 2988 80
imp 497 2989
imp 2990 80
spec 2980 0 882
spec 497 1 882
mp 497 882 2993
* 167 0
+ 2995 0
= 2996 0
spec 2986 0 882
* 6 0
+ 2999 0
= 3000 1
mul0 167
law 3002
add0 2995
law 3004
subst 3001 2995 0 3003 3005
mp 2997 2998 3006
intro 3007
mp 2988 2994 3008
intro 3009
mp 2991 2992 3010
intro 3011
mp 2982 2983 3012
= 7 341
imp 3014 80
all 3015
imp 3016 80
+ 350 5
= 3018 264
imp 3019 80
all 3020
imp 3021 80
imp 3022 80
imp 3017 3023
imp 3024 80
imp 3025 80
all 3026
imp 3027 80
mp 502 882 882
intro 3029
intro 3030
mp 504 882 3031
intro 3032
dne 3033
= 7 267
imp 3035 80
all 3036
imp 3037 80
* 267 1
+ 3039 5
= 3040 341
imp 3041 80
all 3042
imp 3043 80
imp 3044 80
imp 3038 3045
imp 3046 80
imp 3047 80
all 3048
imp 3049 80
= 6 264
imp 3051 80
+ 244 1
= 3053 341
imp 3054 80
all 3055
imp 3056 80
+ 350 150
= 3058 264
imp 3059 80
all 3060
imp 3061 80
imp 3062 80
imp 3057 3063
imp 3064 80
spec 3048 6 882
= 151 341
imp 3067 80
all 3068
imp 3069 80
= 150 1
imp 3071 80
+ 2498 1
= 3073 5
imp 3074 80
all 3075
imp 3076 80
imp 3072 3077
imp 1530 3078
spec 189 6 882
spec 3079 264 3080
mp 3070 3081 882
mp 3052 3082 882
mp 3057 882 3083
+ 366 6
= 3085 150
spec 3060 1 882
+ 347 150
= 3088 1
s 379
+ 347 17
s 3091
= 3092 167
refl 3090
law 3094
subst 3093 379 17 882 3095
addS 366 5
law 3097
subst 3089 3090 150 3096 3098
mp 3086 3087 3099
intro 3100
mp 3062 3084 3101
intro 3102
mp 3065 3066 3103
intro 3104
mp 3050 882 3105
intro 3106
= 493 341
imp 3108 80
all 3109
imp 3110 80
+ 350 0
= 3112 264
imp 3113 80
all 3114
imp 3115 80
imp 3116 80
imp 3111 3117
imp 3118 80
spec 3048 0 882
spec 497 103 882
mp 3111 882 3121
* 264 167
+ 3123 0
= 3124 150
spec 3114 167 882
* 341 6
+ 3127 0
= 3128 1
+ 366 264
+ 347 341
= 3131 1
+ 61 1
+ 61 150
= 3133 3134
= 1 341
= 1 150
refl 6
law 3138
subst 3137 6 264 882 3139
refl 264
law 3141
subst 3136 264 6 3140 3142
+ 55 6
refl 3144
law 3145
subst 3135 6 264 3143 3146
subst 3132 3085 150 3099 3147
mulS 264 1
law 3149
add0 3123
law 3151
subst 3129 3123 3130 3150 3152
subst 3129 3130 150 3148 3153
mp 3125 3126 3154
intro 3155
mp 3116 3122 3156
intro 3157
mp 3119 3120 3158
intro 3159
mp 3050 882 3160
intro 3161
mp 3052 3107 3162
intro 3163
dne 3164
mp 3050 882 3165
intro 3166
gen 3167
mp 501 3034 3168
intro 3169
dne 3170
intro 3171
mp 378 882 882
intro 3173
intro 3174
mp 504 882 3175
intro 3176
dne 3177
mp 378 3172 3178
mp 3028 882 3179
intro 3180
gen 3181
mp 507 882 3182
intro 3183
dne 3184
intro 3185
gen 3186
mp 2966 3013 3187
gen 3188
mp 510 2954 3189
intro 3190
imp 88 497
spec 157 0 882
spec 3192 1 3193
spec 88 1 882
mp 88 3194 3195
gen 3196
mp 498 3191 3197
intro 3198
= 5 51
= 17 51
= 342 2424
imp 3202 80
all 3203
imp 3204 80
+ 2429 118
= 103 3206
imp 3207 80
all 3208
imp 3209 80
imp 3210 80
imp 3205 3211
imp 3212 80
= 7 2424
imp 3214 80
all 3215
imp 3216 80
+ 2429 5
= 103 3218
imp 3219 80
all 3220
imp 3221 80
imp 3222 80
imp 3217 3223
imp 3224 80
= 103 1
imp 3225 3226
imp 3213 3227
* 51 103
s 3229
= 151 3230
imp 3231 80
all 3232
imp 3233 80
* 1 3230
+ 3235 17
= 118 3236
imp 3237 80
all 3238
imp 3239 80
imp 3240 80
imp 3234 3241
imp 3242 80
= 7 3230
imp 3244 80
all 3245
imp 3246 80
+ 3235 5
= 118 3248
imp 3249 80
all 3250
imp 3251 80
imp 3252 80
imp 3247 3253
imp 3254 80
imp 3255 95
imp 3243 3256
all 3257
= 445 414
imp 3259 80
all 3260
imp 3261 80
imp 3262 80
imp 412 3263
imp 3264 80
= 445 426
imp 3266 80
all 3267
imp 3268 80
imp 3269 80
imp 425 3270
imp 3271 80
imp 3272 95
imp 3265 3273
all 3274
all 3275
all 3276
spec 439 5 882
spec 3277 1 3278
spec 437 0 3279
spec 3258 17 3280
spec 3228 51 3281
mp 476 3282 882
mp 219 3283 882
intro 3284
mp 476 882 882
intro 3286
intro 3287
mp 478 882 3288
intro 3289
dne 3290
mp 476 3285 3291
intro 3292
mp 464 882 882
intro 3294
intro 3295
mp 478 882 3296
intro 3297
dne 3298
mp 464 3293 3299
intro 3300
mp 479 882 882
intro 3302
intro 3303
mp 481 882 3304
intro 3305
dne 3306
mp 479 3301 3307
intro 3308
mp 481 882 2796
intro 3310
dne 3311
mp 219 3309 3312
intro 3313
mp 482 3314 882
mp 3201 882 3315
intro 3316
gen 3317
mp 484 882 3318
intro 3319
dne 3320
mp 3200 882 3321
intro 3322
gen 3323
mp 487 882 3324
intro 3325
dne 3326
intro 3327
gen 3328
gen 3329
mp 492 3199 3330
intro 3331
+ 2823 17
= 3333 266
imp 3334 80
all 3335
imp 3336 80
imp 3337 80
imp 412 3338
imp 3339 80
* 341 266
s 3341
= 265 3342
imp 3343 80
all 3344
imp 3345 80
* 3342 1
+ 3347 103
= 3348 445
imp 3349 80
all 3350
imp 3351 80
imp 3352 80
imp 3346 3353
imp 3354 80
= 7 3342
imp 3356 80
all 3357
imp 3358 80
+ 3347 5
= 3360 445
imp 3361 80
all 3362
imp 3363 80
imp 3364 80
imp 3359 3365
imp 3366 80
imp 3367 1911
imp 3355 3368
* 267 445
s 3370
= 151 3371
imp 3372 80
all 3373
imp 3374 80
* 3371 1
+ 3376 17
= 3377 220
imp 3378 80
all 3379
imp 3380 80
imp 3381 80
imp 3375 3382
imp 3383 80
= 7 3371
imp 3385 80
all 3386
imp 3387 80
+ 3376 5
= 3389 220
imp 3390 80
all 3391
imp 3392 80
imp 3393 80
imp 3388 3394
imp 3395 80
imp 3396 95
imp 3384 3397
all 3398
= 367 240
imp 3400 80
all 3401
imp 3402 80
imp 3403 80
imp 365 3404
imp 3405 80
= 379 240
imp 3407 80
all 3408
imp 3409 80
imp 3410 80
imp 378 3411
imp 3412 80
imp 3413 95
imp 3406 3414
all 3415
all 3416
spec 391 118 882
spec 3417 225 3418
spec 3399 5 3419
spec 3369 1 3420
* 1 3342
+ 3422 5
= 445 3423
imp 3424 80
all 3425
imp 3426 80
imp 3427 80
imp 3359 3428
imp 3429 80
imp 3430 3367
* 2517 1
+ 3432 5
= 3433 220
imp 3434 80
all 3435
imp 3436 80
imp 3437 80
imp 2521 3438
imp 3439 80
imp 2530 3440
all 3441
= 240 232
imp 3443 80
all 3444
imp 3445 80
imp 3446 80
imp 230 3447
imp 3448 80
= 394 240
imp 3450 80
all 3451
imp 3452 80
imp 3453 80
imp 230 3454
imp 3455 80
imp 3449 3456
all 3457
all 3458
spec 405 118 882
spec 3459 103 3460
spec 3442 17 3461
spec 3431 5 3462
mp 421 3463 882
mp 3340 3421 3464
spec 3431 1 3462
mp 433 3466 882
mp 2848 3465 3467
intro 3468
intro 3469
gen 3470
gen 3471
gen 3472
gen 3473
gen 3474
mp 440 3332 3475
intro 3476
mp 238 882 2913
intro 3478
dne 3479
mp 230 882 3480
mp 236 882 882
intro 3482
intro 3483
mp 238 882 3484
intro 3485
dne 3486
spec 3335 1 882
= 2927 1
= 1 266
refl 118
law 3491
subst 3490 118 232 882 3492
subst 3489 232 118 3493 2934
mp 395 3488 3494
intro 3495
mp 3337 882 3496
intro 3497
gen 3498
mp 235 3487 3499
intro 3500
dne 3501
mp 398 3481 3502
intro 3503
intro 3504
gen 3505
gen 3506
gen 3507
gen 3508
mp 406 3477 3509
intro 3510
imp 352 80
all 3512
= 348 3091
+ 1 118
+ 1 103
= 3515 3516
= 118 103
imp 3517 3518
+ 1 266
= 3520 13
= 266 5
imp 3521 3522
all 3523
spec 46 103 882
spec 3524 17 3525
spec 3519 347 3526
+ 2337 118
= 3528 1
= 445 1
+ 3039 103
+ 2337 103
= 3531 3532
= 8 103
imp 3534 80
all 3535
imp 3536 80
imp 3537 1911
imp 112 3538
spec 193 5 882
spec 3539 1 3540
= 265 267
imp 3542 80
all 3543
imp 3544 80
= 342 522
imp 3546 80
all 3547
imp 3548 80
+ 268 103
= 3550 445
+ 3039 118
= 3552 445
imp 3553 178
imp 3551 3554
imp 3549 3555
= 2189 1070
imp 3557 80
all 3558
imp 3559 80
+ 649 118
= 3561 220
* 522 1
+ 3563 266
= 3564 220
imp 3565 178
imp 3562 3566
imp 3560 3567
all 3568
= 2717 1629
imp 3570 80
all 3571
imp 3572 80
+ 1071 266
= 3574 240
* 1070 1
+ 3576 17
= 3577 240
imp 3578 178
imp 3575 3579
imp 3573 3580
all 3581
all 3582
= 342 2079
imp 3584 80
all 3585
imp 3586 80
+ 1630 103
= 3588 706
* 1629 1
+ 3590 17
= 3591 706
imp 3592 178
imp 3589 3593
imp 3587 3594
all 3595
all 3596
all 3597
= 348 629
= 351 629
imp 3600 178
imp 3599 3601
imp 346 3602
all 3603
all 3604
all 3605
all 3606
spec 360 266 882
spec 3607 118 3608
spec 3598 17 3609
spec 3583 103 3610
spec 3569 1 3611
spec 3556 5 3612
mp 3545 3613 882
mp 352 3614 882
mp 349 3615 882
mp 99 3541 3616
= 2189 522
imp 3618 80
all 3619
imp 3620 80
= 3528 445
= 3531 445
imp 3623 3537
imp 3622 3624
imp 3621 3625
= 2717 1070
imp 3627 80
all 3628
imp 3629 80
+ 649 266
= 3631 220
+ 3563 118
= 3633 220
imp 3634 178
imp 3632 3635
imp 3630 3636
all 3637
+ 1070 1
= 3639 1629
imp 3640 80
all 3641
imp 3642 80
+ 1071 445
= 3644 240
imp 3645 3579
imp 3643 3646
all 3647
all 3648
spec 3598 103 3609
spec 3649 17 3650
spec 3638 5 3651
spec 3626 1 3652
mp 346 3653 882
mp 349 3654 882
mp 352 3655 882
mp 178 3617 3656
subst 811 5 1 3657 1322
subst 1912 1 5 3658 1932
refl 3091
law 3660
subst 3533 5 1 3659 3661
= 1 3550
refl 351
law 3664
subst 3663 351 266 882 3665
subst 3530 351 3091 3662 3666
subst 3529 266 3091 3667 882
mp 3514 3527 3668
mp 2163 882 3669
intro 3670
gen 3671
mp 3513 882 3672
intro 3673
dne 3674
mp 37 882 3675
intro 3676
gen 3677
mp 370 882 3678
intro 3679
dne 3680
intro 3681
mp 383 882 882
intro 3683
intro 3684
mp 385 882 3685
intro 3686
dne 3687
mp 383 3682 3688
intro 3689
mp 385 882 3175
intro 3691
dne 3692
mp 378 3690 3693
intro 3694
mp 386 3695 882
intro 3696
mp 371 882 882
intro 3698
intro 3699
mp 373 882 3700
intro 3701
dne 3702
mp 371 3697 3703
intro 3704
mp 365 882 882
intro 3706
intro 3707
mp 373 882 3708
intro 3709
dne 3710
mp 365 3705 3711
intro 3712
mp 374 3713 882
intro 3714
intro 3715
gen 3716
gen 3717
gen 3718
gen 3719
mp 392 3511 3720
intro 3721
s 3528
+ 3723 1
= 3724 3528
imp 3725 80
all 3726
imp 3727 80
spec 163 348 882
+ 3550 1
= 3730 3528
imp 3731 80
all 3732
imp 3733 80
= 3724 3550
imp 3735 80
all 3736
imp 3737 80
+ 2722 266
s 3739
+ 3740 1
* 522 17
+ 3742 118
= 3741 3743
imp 3744 80
all 3745
imp 3746 80
+ 3743 1
= 3748 5
imp 3749 80
all 3750
imp 3751 80
= 3741 5
imp 3753 80
all 3754
imp 3755 80
imp 3752 3756
imp 3747 3757
* 1070 118
+ 3759 445
s 3760
+ 3761 1
= 3762 17
imp 3763 80
all 3764
imp 3765 80
= 3762 5
imp 3767 80
all 3768
imp 3769 80
imp 99 3770
imp 3766 3771
all 3772
s 348
spec 116 3774 882
spec 3773 351 3775
spec 3758 348 3776
+ 2337 267
+ 3778 1
= 3779 3550
imp 3780 80
all 3781
imp 3782 80
= 3724 3778
imp 3784 80
all 3785
imp 3786 80
+ 2722 522
= 3741 3788
imp 3789 80
all 3790
imp 3791 80
+ 3788 1
= 3793 5
imp 3794 80
all 3795
imp 3796 80
imp 3797 3756
imp 3792 3798
spec 3773 3131 3775
spec 3799 351 3800
+ 2337 341
+ 3802 1
= 3803 3778
imp 3804 80
all 3805
imp 3806 80
= 3724 3802
imp 3808 80
all 3809
imp 3810 80
+ 2722 267
= 3741 3812
imp 3813 80
all 3814
imp 3815 80
+ 3812 1
= 3817 5
imp 3818 80
all 3819
imp 3820 80
imp 3821 3756
imp 3816 3822
+ 347 264
spec 3773 3824 3775
spec 3823 3131 3825
= 3774 3824
= 3723 1
imp 3828 3756
spec 101 3774 882
spec 3829 3824 3830
= 1 3802
addS 347 103
law 3833
refl 3824
law 3835
subst 3832 3824 3774 3834 3836
mp 3827 3831 3837
mp 3811 3826 3838
+ 2337 1
= 3840 2337
imp 3841 80
all 3842
imp 3843 80
+ 2722 1
= 3845 2722
imp 3846 80
all 3847
imp 3848 80
= 2189 5
imp 3850 80
all 3851
imp 3852 80
+ 2722 5
= 3817 3854
imp 3855 80
all 3856
imp 3857 80
imp 3853 3858
imp 3849 3859
+ 3759 1
= 3861 3759
imp 3862 80
all 3863
imp 3864 80
+ 3759 17
+ 3866 1
+ 3759 5
= 3867 3868
imp 3869 80
all 3870
imp 3871 80
imp 99 3872
imp 3865 3873
all 3874
* 1629 266
+ 3876 1
= 3877 103
imp 3878 80
all 3879
imp 3880 80
+ 3876 17
+ 3882 1
= 3883 126
imp 3884 80
all 3885
imp 3886 80
imp 99 3887
imp 3881 3888
all 3889
all 3890
spec 135 347 882
spec 3891 347 3892
spec 3875 264 3893
spec 3860 341 3894
spec 83 347 882
mp 3844 3895 3896
mp 346 3897 882
mp 3807 3839 3898
mp 3787 3801 3899
+ 268 1
= 3901 3550
imp 3902 80
all 3903
imp 3904 80
= 3779 268
imp 3906 80
all 3907
imp 3908 80
= 3793 3742
imp 3910 80
all 3911
imp 3912 80
+ 3742 1
= 3914 5
imp 3915 80
all 3916
imp 3917 80
imp 3918 3797
imp 3913 3919
+ 3759 1070
+ 3921 1
= 3922 17
imp 3923 80
all 3924
imp 3925 80
= 3922 5
imp 3927 80
all 3928
imp 3929 80
imp 99 3930
imp 3926 3931
all 3932
spec 116 3131 882
spec 3933 350 3934
spec 3920 351 3935
* 267 150
+ 3937 1
= 3938 268
imp 3939 80
all 3940
imp 3941 80
= 3779 3937
imp 3943 80
all 3944
imp 3945 80
* 522 264
= 3793 3947
imp 3948 80
all 3949
imp 3950 80
+ 3947 1
= 3952 5
imp 3953 80
all 3954
imp 3955 80
imp 3956 3797
imp 3951 3957
spec 3933 3127 3934
spec 3958 350 3959
= 3131 3127
= 3778 1
imp 3962 3797
spec 101 3131 882
spec 3963 3127 3964
= 1 3937
mulS 341 5
law 3967
refl 3127
law 3969
subst 3966 3127 3131 3968 3970
mp 3961 3965 3971
mp 3946 3960 3972
= 3952 649
imp 3974 80
all 3975
imp 3976 80
imp 1530 3977
imp 2721 3978
= 3639 1070
imp 3980 80
all 3981
imp 3982 80
* 1070 17
+ 3984 1
= 3985 1071
imp 3986 80
all 3987
imp 3988 80
imp 99 3989
imp 3983 3990
all 3991
+ 1629 1
= 3993 103
imp 3994 80
all 3995
imp 3996 80
* 1629 17
+ 3998 1
= 3999 139
imp 4000 80
all 4001
imp 4002 80
imp 99 4003
imp 3997 4004
all 4005
all 4006
spec 148 341 882
spec 4007 341 4008
spec 3992 6 4009
spec 3979 1 4010
mp 2716 4011 2755
mp 186 4012 882
mp 3942 3973 4013
mp 3909 3936 4014
= 351 351
spec 3903 17 882
mp 4016 4017 3665
intro 4018
mp 3905 4015 4019
mp 3783 3900 4020
mp 3738 3777 4021
= 351 348
= 3550 1
imp 4024 3752
spec 101 351 882
spec 4025 348 4026
= 1 3528
refl 348
law 4029
subst 4028 348 266 882 4030
subst 4024 266 348 4031 882
mp 4023 4027 4032
mp 3734 4022 4033
mp 3728 3729 4034
intro 4035
imp 178 80
spec 339 1 882
spec 338 5 4038
mp 4037 4039 882
mp 186 4036 4040
intro 4041
dne 4042
intro 4043
intro 4044
intro 4045
gen 4046
gen 4047
gen 4048
gen 4049
gen 4050
gen 4051
mp 361 3722 4052
intro 4053
imp 1912 80
spec 189 1 882
spec 188 5 4056
imp 112 80
imp 4058 3537
spec 180 5 882
spec 4059 1 4060
mp 174 4061 882
mp 178 4057 4062
imp 1911 112
spec 101 5 882
spec 4064 1 4065
subst 1912 1 5 882 1932
mp 95 4066 4067
mp 99 882 4068
intro 4069
mp 4055 4063 4070
intro 4071
gen 4072
gen 4073
mp 340 4054 4074
intro 4075
imp 780 621
imp 201 621
imp 1955 296
imp 4079 80
imp 4080 80
all 4081
imp 4082 80
imp 4083 897
imp 4084 80
imp 4085 80
imp 4078 4086
imp 4087 80
imp 4088 80
imp 4077 4089
imp 4090 80
imp 4091 621
spec 1019 5 1020
spec 4092 1 4093
mp 323 4094 882
mp 199 882 4095
intro 4096
gen 4097
mp 329 882 4098
intro 4099
dne 4100
intro 4101
gen 4102
gen 4103
mp 333 4076 4104
intro 4105
refl 0
law 4107
mp 201 882 4108
intro 4109
mp 314 882 882
intro 4111
intro 4112
mp 316 882 4113
intro 4114
dne 4115
mp 314 4110 4116
intro 4117
mp 301 882 882
intro 4119
intro 4120
mp 316 882 4121
intro 4122
dne 4123
mp 301 4118 4124
intro 4125
mp 317 882 882
intro 4127
intro 4128
mp 319 882 4129
intro 4130
dne 4131
mp 317 4126 4132
intro 4133
mp 202 882 882
intro 4135
intro 4136
mp 319 882 4137
intro 4138
dne 4139
mp 202 4134 4140
intro 4141
mp 320 882 882
intro 4143
intro 4144
mp 322 882 4145
intro 4146
dne 4147
mp 320 4142 4148
intro 4149
mp 200 882 882
intro 4151
intro 4152
mp 322 882 4153
intro 4154
dne 4155
mp 200 4150 4156
intro 4157
mp 323 4158 882
intro 4159
gen 4160
gen 4161
gen 4162
mp 327 4106 4163
intro 4164
= 265 17
imp 4166 80
all 4167
imp 4168 80
imp 99 1530
imp 4169 4170
spec 1543 1 1544
spec 4171 5 4172
imp 1911 80
imp 4174 1530
imp 112 4175
spec 189 5 882
spec 4176 1 4177
mp 99 4178 882
mp 182 4179 882
mp 186 4173 4180
mp 178 4181 882
mp 1517 1518 4182
intro 4183
dne 4184
intro 4185
intro 4186
gen 4187
gen 4188
mp 194 4165 4189
intro 4190
spec 172 1 882
mp 166 4192 882
= 342 103
imp 4194 80
all 4195
imp 4196 80
spec 4195 1 882
+ 341 5
= 4199 1
= 1 124
refl 126
law 4202
subst 4201 126 17 882 4203
subst 2167 17 126 4204 2175
= 4199 119
subst 811 5 167 882 1322
+ 51 3516
+ 103 167
+ 118 6
= 1 4210
= 4210 1
+ 103 493
+ 51 5
+ 118 4214
= 4215 1
+ 51 104
+ 118 5
+ 51 4218
= 4219 493
= 119 3515
spec 15 103 882
spec 4221 1 4222
refl 4217
law 4224
subst 4220 104 3516 4223 4225
+ 118 493
+ 51 119
= 4227 4228
+ 266 8
+ 5 616
= 4230 4231
all 4232
spec 34 103 882
spec 4233 51 4234
spec 4229 1 4235
subst 4216 4217 4208 4226 4236
= 4210 119
= 6 1
spec 15 1 882
spec 14 51 4240
+ 5 51
= 1 4242
= 4242 1
s 1476
+ 5 0
s 4246
= 4247 167
add0 1
law 4249
refl 4245
law 4251
subst 4248 1476 1 4250 4252
addS 1 0
law 4254
subst 4244 4245 167 4253 4255
refl 1494
law 4257
subst 4243 1494 167 4256 4258
subst 4239 1494 493 4241 4259
refl 4209
law 4261
subst 4238 167 493 4260 4262
subst 4212 4213 4208 4237 4263
subst 4211 4209 4208 4264 4262
+ 51 103
+ 4266 1
+ 51 118
+ 4268 5
= 4269 1
+ 4268 1
= 4271 4228
+ 4214 1
+ 51 8
= 4273 4274
all 4275
spec 23 51 882
spec 4276 103 4277
spec 4272 1 4278
subst 4270 4217 4208 4226 4279
= 4199 13
= 341 1
+ 103 51
spec 4221 51 4222
+ 118 51
= 1 4285
= 4285 1
+ 103 0
s 4288
+ 118 0
s 4290
= 4291 167
add0 103
law 4293
refl 4289
law 4295
subst 4292 4288 103 4294 4296
addS 103 0
law 4298
subst 4287 4289 264 4297 4299
refl 4283
law 4301
subst 4286 4283 264 4300 4302
subst 4282 4283 4266 4284 4303
refl 265
law 4305
subst 4281 264 4266 4304 4306
subst 4200 4267 4208 4280 4307
subst 4200 4208 4209 4265 4308
subst 4206 167 5 4207 4309
subst 4200 126 17 4205 4310
mp 4166 4198 4311
intro 4312
mp 4197 882 4313
intro 4314
gen 4315
mp 170 4193 4316
intro 4317
dne 4318
mp 4169 882 4319
intro 4320
= 103 104
subst 1912 1 0 882 1932
= 1 4288
+ 17 0
add0 17
law 4326
refl 4325
law 4328
subst 4324 4325 17 4327 4329
subst 4322 0 1 4323 4330
subst 3226 25 5 882 4331
mp 37 882 4332
intro 4333
dne 4334
mp 4169 882 4335
intro 4336
mp 166 4321 4337
intro 4338
dne 4339
mp 4169 882 4340
intro 4341
gen 4342
mp 98 882 4343
intro 4344
dne 4345
intro 4346
intro 4347
gen 4348
gen 4349
mp 190 4191 4350
intro 4351
imp 186 80
= 8 150
imp 4354 80
all 4355
imp 4356 80
imp 4353 4357
all 4358
imp 180 4359
all 4360
imp 88 80
= 8 0
imp 4363 80
all 4364
imp 4365 80
imp 4362 4366
all 4367
ind 180
mp 88 882 3195
intro 4370
dne 4371
intro 4372
gen 4373
mp 4368 4369 4374
= 25 264
imp 4376 80
all 4377
imp 4378 80
= 8 341
imp 4380 80
all 4381
imp 4382 80
spec 157 1 882
spec 156 17 4384
= 119 5
imp 4386 80
all 4387
imp 4388 80
imp 4389 80
= 8 118
imp 4391 80
all 4392
imp 4393 80
imp 4390 4394
spec 4395 1 882
= 342 6
imp 4397 80
all 4398
imp 4399 80
imp 4389 4400
spec 157 17 882
spec 4401 1 4402
mp 112 4403 882
subst 1540 167 5 4207 4404
mp 4169 882 4405
intro 4406
mp 4058 4396 4407
mp 3537 4385 4408
subst 4383 167 5 4207 4409
mp 4379 882 4410
intro 4411
gen 4412
mp 170 4193 4413
intro 4414
dne 4415
mp 4357 882 4416
intro 4417
= 8 264
imp 4419 80
all 4420
imp 4421 80
spec 88 6 882
subst 4422 0 1 4323 4423
mp 4357 882 4424
intro 4425
mp 166 4418 4426
intro 4427
dne 4428
intro 4429
gen 4430
intro 4431
gen 4432
mp 4361 4375 4433
mp 181 4352 4434
intro 4435
= 167 0
imp 4437 80
= 6 167
imp 4439 80
all 4440
imp 4441 80
imp 4438 4442
imp 172 4443
all 4444
= 0 167
imp 4446 80
all 4447
imp 4448 80
imp 306 4449
ind 172
dne 4110
intro 4452
mp 4450 4451 4453
= 167 167
spec 4440 1 882
refl 167
law 4457
mp 4455 4456 4458
intro 4459
intro 4460
intro 4461
gen 4462
mp 4445 4454 4463
mp 173 4436 4464
intro 4465
nz 1
law 4467
+ 5 167
= 4469 4246
+ 1 6
= 4471 1476
= 6 0
imp 4472 4473
+ 1 150
= 4475 13
= 150 5
imp 4476 4477
all 4478
spec 46 167 882
spec 4479 0 4480
spec 4474 5 4481
+ 17 6
= 4483 1
+ 150 5
= 4485 1
= 1 4325
add0 5
law 4488
refl 4246
law 4490
subst 4487 4246 5 4489 4491
subst 4486 5 4246 4492 882
+ 51 13
= 1 4485
+ 51 17
+ 4496 5
= 4497 1
+ 51 18
= 4499 493
= 25 42
spec 15 5 882
spec 4501 1 4502
refl 4274
law 4504
subst 4500 8 13 4503 4505
+ 4496 1
+ 51 25
= 4507 4508
spec 4276 5 4277
spec 4509 1 4510
subst 4498 4274 4494 4506 4511
= 4485 13
spec 4501 51 4502
+ 17 51
= 1 4515
= 4515 1
s 4325
= 4518 167
refl 4247
law 4520
subst 4519 4246 5 4489 4521
addS 5 0
law 4523
subst 4517 4247 6 4522 4524
refl 4242
law 4526
subst 4516 4242 6 4525 4527
subst 3071 4242 4214 4514 4528
refl 7
law 4530
subst 4513 6 4214 4529 4531
subst 4486 4273 4494 4512 4532
subst 4495 7 4494 4533 4531
+ 5 493
+ 17 4214
= 4536 1
+ 17 493
= 4538 4508
+ 103 8
+ 5 104
= 4540 4541
all 4542
spec 34 5 882
spec 4543 51 4544
spec 4539 1 4545
subst 4537 4274 4494 4506 4546
= 4483 25
refl 4469
law 4549
subst 4548 167 493 4260 4550
subst 4484 4535 4494 4547 4551
subst 4484 4494 7 4534 4552
subst 4484 7 4246 4493 4553
mp 4470 4482 4554
mp 4437 4468 4555
mp 80 882 4556
intro 4557
gen 4558
mp 161 882 4559
intro 4560
dne 4561
intro 4562
gen 4563
mp 164 4466 4564
intro 4565
= 265 150
imp 4567 80
all 4568
imp 4569 80
spec 4568 1 882
+ 264 5
= 4572 167
= 1 126
refl 25
law 4575
subst 4574 25 5 882 4576
subst 811 5 25 4577 1322
= 4572 1
+ 51 42
s 25
s 126
= 1 4582
= 4582 1
+ 42 51
+ 5 103
+ 4586 51
= 4587 1
+ 1 4496
= 4535 4274
spec 34 1 882
spec 33 51 4591
spec 4590 17 4592
+ 1 4515
+ 5 4283
= 4595 8
= 104 3516
spec 15 17 882
spec 4597 51 4598
refl 4594
law 4600
subst 4596 4515 4496 4599 4601
+ 4586 1
= 4603 4541
spec 23 1 882
spec 22 17 4605
spec 4604 51 4606
subst 4588 4594 4589 4602 4607
subst 4588 4589 4580 4593 4608
s 42
= 1 4587
+ 42 0
s 4612
+ 4586 0
s 4614
= 4615 167
add0 42
law 4617
refl 4613
law 4619
subst 4616 4612 42 4618 4620
addS 42 0
law 4622
subst 4588 4613 4610 4621 4623
refl 4585
law 4625
subst 4611 4585 4610 4624 4626
= 4582 167
spec 4597 1 4598
refl 4581
law 4630
subst 4628 25 42 4629 4631
subst 4584 4610 4585 4627 4632
subst 4584 4585 4580 4609 4633
subst 4583 4581 4580 4634 4631
+ 4266 5
= 4636 1
+ 51 126
= 4638 493
refl 4508
law 4640
subst 4639 25 42 4629 4641
= 4267 4217
spec 4276 17 4277
spec 4643 1 4644
subst 4637 4508 4580 4642 4645
= 4572 13
= 264 1
= 1 4283
= 4283 1
= 4289 167
refl 4518
law 4652
subst 4651 4325 17 4327 4653
addS 17 0
law 4655
subst 4650 4518 150 4654 4656
refl 4515
law 4658
subst 4649 4515 150 4657 4659
subst 4648 4515 4496 4599 4660
refl 151
law 4662
subst 4647 150 4496 4661 4663
subst 4579 4507 4580 4646 4664
subst 4579 4580 4581 4635 4665
subst 4573 25 5 4578 4666
mp 152 4571 4667
intro 4668
mp 4570 882 4669
intro 4670
gen 4671
mp 98 882 4672
intro 4673
dne 4674
intro 4675
gen 4676
gen 4677
mp 158 4566 4678
intro 4679
* 266 103
+ 4681 1
= 4682 137
imp 4683 80
all 4684
imp 4685 80
* 445 118
+ 4687 1
= 4688 4681
imp 4689 80
all 4690
imp 4691 80
+ 1414 794
+ 4681 4693
= 4694 137
spec 4690 4693 882
* 17 118
+ 4697 61
+ 4687 4698
= 4699 574
+ 266 5
+ 445 17
= 1 4702
refl 4701
law 4704
subst 4703 4701 118 882 4705
subst 3490 118 4701 4706 3492
* 4702 5
+ 4697 4708
+ 4687 4709
* 4702 1
= 4710 4711
= 1 4218
refl 104
law 4714
subst 4713 104 17 882 4715
subst 2167 17 104 4716 2175
= 4710 1
* 103 266
+ 1414 4719
+ 2012 4720
+ 61 4721
* 4701 104
* 4702 4218
= 1 4724
= 4724 1
+ 5 266
* 4727 3516
+ 17 445
+ 5 118
* 4729 4730
= 4731 1
+ 61 1414
+ 2012 4719
+ 4733 4734
+ 1569 4697
* 118 445
+ 446 4737
+ 4736 4738
= 4739 1
+ 1414 4734
+ 61 4741
+ 4697 4738
+ 1569 4743
+ 1569 1
= 4744 4745
+ 446 1
+ 4697 4747
+ 4697 1
+ 446 4749
= 4748 4750
+ 4719 8
+ 4719 1
+ 5 4753
= 4752 4754
all 4755
spec 34 1414 882
spec 4756 2012 4757
spec 4751 4719 4758
refl 4742
law 4760
subst 4746 4741 4721 4759 4761
+ 4736 1
+ 1569 4749
= 4763 4764
* 17 103
+ 4766 5
+ 4767 1
+ 4766 8
= 4768 4769
all 4770
spec 23 61 882
spec 4771 1414 4772
spec 4765 4734 4773
subst 4740 4742 4722 4762 4774
* 5 3516
* 266 3516
+ 4776 4777
* 17 4730
* 445 4730
+ 4779 4780
= 4781 1
+ 4733 4777
+ 4736 4780
= 4784 4763
= 4780 1
+ 689 4681
* 445 5
+ 4788 4687
= 4789 1
+ 2012 4681
+ 446 4687
= 4792 4747
= 992 2035
spec 63 266 882
spec 4794 103 4795
refl 4791
law 4797
subst 4793 4681 4719 4796 4798
+ 1 4687
= 4789 4800
spec 4794 1 4795
refl 4787
law 4803
subst 4801 689 2012 4802 4804
subst 4790 4791 4734 4799 4805
* 445 8
+ 4788 992
= 4807 4808
* 220 8
* 220 5
+ 4811 1177
= 4810 4812
all 4813
spec 71 266 882
spec 4814 1 4815
spec 4809 103 4816
subst 4786 4787 4734 4806 4817
refl 4783
law 4819
subst 4785 4777 4734 4818 4820
+ 1 4780
= 4781 4822
= 4779 1
+ 56 1414
+ 66 4697
+ 1 4697
= 4826 4827
= 67 676
spec 63 5 882
spec 4829 1 4830
refl 4825
law 4832
subst 4828 56 61 4831 4833
* 103 8
+ 139 307
= 4835 4836
all 4837
spec 71 5 882
spec 4838 1 4839
spec 69 103 4840
subst 4824 4825 4733 4834 4841
refl 4778
law 4843
subst 4823 4776 4733 4842 4844
subst 4782 4783 4735 4821 4845
* 4729 1
+ 67 992
= 4847 4848
* 126 1
+ 307 56
= 4850 4851
all 4852
spec 77 5 882
spec 4853 266 4854
spec 4849 3516 4855
subst 4732 4778 4735 4846 4856
subst 4732 4735 4722 4775 4857
* 4727 104
* 4729 4218
= 4860 4847
refl 4859
law 4862
subst 4861 104 3516 4223 4863
* 1 4218
= 4724 4865
+ 1 445
= 946 4867
spec 15 266 882
spec 4868 5 4869
refl 4723
law 4871
subst 4866 4701 4727 4870 4872
subst 4726 4859 4728 4864 4873
subst 4726 4728 4722 4858 4874
subst 4725 4723 4722 4875 4872
+ 2012 1414
+ 61 4877
+ 4719 4878
+ 446 4697
+ 1569 4880
+ 4737 4881
= 4882 1
+ 4719 4877
+ 61 4884
+ 4737 4880
+ 1569 4886
= 4887 4745
= 4886 1
+ 4719 1414
+ 2012 4890
+ 4737 4697
+ 446 4892
= 4893 4747
+ 4737 1
+ 1 4737
= 4895 4896
spec 15 4719 882
spec 4897 1414 4898
refl 4891
law 4900
subst 4894 4890 4720 4899 4901
+ 4737 4747
+ 446 4895
= 4903 4904
* 266 220
+ 4906 8
+ 4906 1
+ 5 4908
= 4907 4909
all 4910
spec 34 4719 882
spec 4911 2012 4912
spec 4905 1414 4913
subst 4889 4891 4721 4902 4914
refl 4885
law 4916
subst 4888 4884 4721 4915 4917
+ 4737 4745
+ 1569 4895
= 4919 4920
spec 4911 61 4912
spec 4921 4877 4922
subst 4883 4885 4722 4918 4923
* 4701 1
+ 1414 4925
+ 4719 4926
+ 4737 4709
= 4928 4895
= 4709 1
+ 61 2012
+ 1414 4931
+ 1569 446
+ 4697 4933
= 4934 1
+ 1414 2012
+ 61 4936
+ 4697 446
+ 1569 4938
= 4939 4745
= 4749 4827
spec 15 1414 882
spec 4941 2012 4942
refl 4937
law 4944
subst 4940 4936 4877 4943 4945
+ 4697 4745
= 4947 4764
spec 4756 61 4757
spec 4948 2012 4949
subst 4935 4937 4878 4946 4950
= 4709 4749
= 4708 1
* 4727 1
* 4729 5
= 4955 1
+ 56 689
+ 66 4788
= 4958 1
+ 61 689
+ 1569 4788
= 4961 4745
refl 4960
law 4963
subst 4962 689 2012 4802 4964
+ 1 4788
= 4958 4966
refl 4957
law 4968
subst 4967 56 61 4831 4969
subst 4959 4960 4931 4965 4970
spec 4849 1 4855
subst 4956 4957 4931 4971 4972
= 4708 61
refl 4925
law 4975
subst 4974 4701 4727 4870 4976
subst 4953 4954 4931 4973 4977
refl 4926
law 4979
subst 4952 4925 4931 4978 4980
subst 4930 4932 4878 4951 4981
refl 4927
law 4983
subst 4929 4926 4878 4982 4984
+ 1 4709
= 4710 4986
+ 4681 4926
refl 4988
law 4989
subst 4987 4681 4719 4796 4990
subst 4718 4927 4879 4985 4991
subst 4718 4879 4722 4924 4992
subst 4718 4722 4723 4876 4993
subst 4712 104 17 4717 4994
subst 4700 4701 118 4707 4995
mp 4695 4696 4996
intro 4997
mp 4692 882 4998
intro 4999
gen 5000
mp 107 882 5001
intro 5002
dne 5003
mp 4686 882 5004
intro 5005
gen 5006
mp 122 882 5007
intro 5008
dne 5009
intro 5010
intro 5011
gen 5012
gen 5013
gen 5014
gen 5015
mp 149 4680 5016
intro 5017
+ 266 103
+ 5019 1
= 5020 124
imp 5021 80
all 5022
imp 5023 80
+ 445 118
+ 5025 1
= 5026 5019
imp 5027 80
all 5028
imp 5029 80
+ 5019 8
= 5031 124
spec 5028 8 882
+ 5025 18
= 5034 3516
+ 4702 1
= 5034 5036
= 5034 1
+ 103 266
+ 5 5039
+ 1 5040
+ 4701 104
+ 4702 4218
= 1 5043
= 5043 1
+ 4727 3516
+ 4729 4730
= 5047 1
+ 1 5039
+ 5 5049
spec 4543 1 4544
spec 32 5039 5051
+ 266 3516
+ 5 5053
+ 445 4730
+ 17 5055
= 5056 25
= 5055 1
+ 1 5019
+ 5 5025
= 5060 8
spec 4868 103 4869
refl 5059
law 5063
subst 5061 5019 5039 5062 5064
+ 445 8
+ 5 946
= 5066 5067
+ 220 8
+ 5 1126
= 5069 5070
all 5071
spec 34 266 882
spec 5072 1 5073
spec 5068 103 5074
subst 5058 5059 5049 5065 5075
refl 5054
law 5077
subst 5057 5053 5049 5076 5078
+ 4729 1
+ 17 946
= 5080 5081
+ 126 1
= 5083 4540
all 5084
spec 23 5 882
spec 5085 266 5086
spec 5082 3516 5087
subst 5048 5054 5050 5079 5088
subst 5048 5050 5041 5052 5089
+ 4727 104
+ 4729 4218
= 5092 5080
refl 5091
law 5094
subst 5093 104 3516 4223 5095
+ 1 4218
= 5043 5097
refl 5042
law 5099
subst 5098 4701 4727 4870 5100
subst 5045 5091 5046 5096 5101
subst 5045 5046 5041 5090 5102
subst 5044 5042 5041 5103 5100
+ 5039 13
+ 118 445
+ 5 17
+ 5106 5107
= 5108 1
+ 1 4727
+ 103 5110
+ 5 4729
+ 118 5112
= 5113 1
+ 103 4727
+ 1 5115
+ 118 4729
+ 5 5117
= 5118 8
+ 118 25
+ 17 119
= 5120 5121
spec 4233 5 4234
spec 5122 266 5123
refl 5116
law 5125
subst 5119 5115 5040 5124 5126
+ 118 8
+ 5 119
= 5128 5129
spec 4233 1 4234
spec 5130 4727 5131
subst 5114 5116 5041 5127 5132
+ 266 13
+ 103 5134
+ 445 5107
+ 118 5136
= 5137 119
= 5136 1
+ 1 4701
+ 5 4702
= 5141 8
refl 5140
law 5143
subst 5142 4701 4727 4870 5144
spec 5068 5 5074
subst 5139 5140 5110 5145 5146
refl 5135
law 5148
subst 5138 5134 5110 5147 5149
+ 5106 1
+ 118 946
= 5151 5152
+ 4701 1
= 5154 4230
all 5155
spec 23 103 882
spec 5156 266 5157
spec 5153 13 5158
subst 5109 5135 5111 5150 5159
subst 5109 5111 5041 5133 5160
+ 5039 8
+ 5106 18
= 5163 5151
refl 5162
law 5165
subst 5164 8 13 4503 5166
+ 1 18
= 5034 5168
refl 5031
law 5170
subst 5169 5019 5039 5062 5171
subst 5038 5162 5105 5167 5172
subst 5038 5105 5041 5161 5173
subst 5038 5041 5042 5104 5174
subst 5037 104 17 4717 5175
subst 5035 4701 118 4707 5176
mp 5032 5033 5177
intro 5178
mp 5030 882 5179
intro 5180
gen 5181
mp 107 882 5182
intro 5183
dne 5184
mp 5024 882 5185
intro 5186
gen 5187
mp 122 882 5188
intro 5189
dne 5190
intro 5191
intro 5192
gen 5193
gen 5194
gen 5195
gen 5196
mp 136 5018 5197
intro 5198
= 119 17
imp 5200 80
all 5201
imp 5202 80
= 616 103
imp 5204 80
all 5205
imp 5206 80
= 5128 17
spec 5205 8 882
+ 266 18
= 5210 1
= 5210 13
= 1 118
+ 266 17
= 1 5214
refl 4218
law 5216
subst 5215 4218 103 882 5217
refl 103
law 5219
subst 5213 103 4218 5218 5220
+ 1 4730
+ 4218 1
+ 5214 5
= 1 5224
= 5224 1
+ 4730 1
+ 17 266
+ 5228 5
= 5229 1
+ 5 3515
spec 32 118 5051
+ 17 4701
= 5233 25
= 616 3520
spec 15 118 882
spec 5235 1 5236
refl 5129
law 5238
subst 5234 119 3515 5237 5239
+ 5228 1
+ 17 616
= 5241 5242
spec 5085 118 5086
spec 5243 1 5244
subst 5230 5129 5231 5240 5245
subst 5230 5231 5222 5232 5246
= 5224 13
spec 5235 5 5236
refl 5223
law 5250
subst 5248 4218 4730 5249 5251
subst 5226 5227 5222 5247 5252
subst 5225 5223 5222 5253 5251
+ 118 13
+ 266 5107
= 5256 1
+ 5 5214
= 5258 8
refl 5097
law 5260
subst 5259 4218 4730 5249 5261
all 5068
spec 34 118 882
spec 5263 1 5264
spec 4232 5 5265
subst 5257 5097 5222 5262 5266
= 5210 616
refl 5128
law 5269
subst 5268 8 13 4503 5270
subst 5211 5255 5222 5267 5271
subst 5211 5222 5223 5254 5272
subst 5212 4218 103 5221 5273
subst 5211 104 17 4717 5274
mp 5208 5209 5275
intro 5276
mp 5207 882 5277
intro 5278
gen 5279
mp 107 882 5280
intro 5281
dne 5282
mp 5203 882 5283
intro 5284
gen 5285
mp 107 882 5286
intro 5287
dne 5288
intro 5289
intro 5290
gen 5291
gen 5292
gen 5293
mp 117 5199 5294
intro 5295
= 4246 1
spec 97 0 882
= 4325 1
subst 5299 5 1 882 4489
mp 5297 5298 5300
intro 5301
intro 5302
gen 5303
gen 5304
mp 102 5296 5305
intro 5306
= 1494 167
spec 91 51 882
= 1 6
subst 5310 167 493 4260 4458
subst 4244 493 167 5311 4241
mp 5308 5309 5312
intro 5313
gen 5314
mp 94 5307 5315
intro 5316
spec 86 1 882
spec 3 1 882
mp 3 5318 5319
intro 5320
gen 5321
mp 89 5317 5322
intro 5323
= 1476 1
spec 81 0 882
mp 5325 5326 4250
intro 5327
gen 5328
mp 84 5324 5329
intro 5330
+ 103 17
* 5332 5
= 5333 1
* 1 18
* 5 5332
= 5336 1
+ 676 61
+ 1414 1569
= 5339 1
+ 67 61
+ 139 1569
+ 139 1
= 5342 5343
spec 63 1 882
spec 62 5 5345
refl 5341
law 5347
subst 5344 61 56 5346 5348
+ 1 1569
= 5339 5350
spec 62 17 5345
refl 5338
law 5353
subst 5351 676 67 5352 5354
subst 5340 5341 74 5349 5355
* 5 104
+ 1414 56
= 5357 5358
spec 71 1 882
spec 70 17 5360
spec 5359 5 5361
subst 5337 5338 74 5356 5362
* 5332 1
* 1 5332
= 5364 5365
spec 63 18 882
spec 5366 1 5367
subst 5334 5335 74 5363 5368
gen 5369
gen 5370
gen 5371
mp 78 5331 5372
intro 5373
* 17 4469
* 17 167
+ 66 5376
= 5375 5377
imp 69 5378
all 5379
* 5 1476
* 5 0
+ 56 5382
= 5381 5383
ind 69
* 17 4246
= 5386 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5390 5391
* 17 0
= 1 5393
mul0 5
law 5395
refl 5382
law 5397
subst 5394 5382 0 5396 5398
refl 5389
law 5400
subst 5392 0 5382 5399 5401
= 1 5390
add0 56
law 5404
subst 5403 5389 56 5405 5401
subst 5388 5389 5383 5402 5406
= 5386 67
refl 5381
law 5409
subst 5408 1476 1 4250 5410
subst 5387 56 5383 5407 5411
mp 5384 5385 5412
* 103 4483
= 5414 1
* 17 9
s 18
* 103 5417
= 5418 1
+ 65 17
* 103 18
+ 5421 103
= 5422 1
+ 68 17
* 103 17
+ 5425 139
+ 5426 103
= 5427 1
+ 67 17
+ 66 5429
+ 139 103
+ 5425 5431
+ 5425 1
= 5432 5433
* 103 6
= 1 5435
mulS 17 1
law 5437
refl 5376
law 5439
subst 5436 5376 5429 5438 5440
refl 5430
law 5442
subst 5434 5429 5376 5441 5443
+ 5426 1
+ 5425 5343
= 5445 5446
* 118 103
+ 5448 5
+ 5449 1
+ 5448 8
= 5450 5451
all 5452
spec 23 66 882
spec 5453 67 5454
spec 5447 17 5455
subst 5428 5430 5377 5444 5456
= 5422 3516
refl 5420
law 5459
subst 5458 65 68 882 5460
subst 5423 5424 5377 5457 5461
mulS 17 8
law 5463
subst 5419 5420 5377 5462 5464
= 5414 307
addS 5 1
law 5467
refl 5375
law 5469
subst 5466 4469 9 5468 5470
subst 5415 5416 5377 5465 5471
intro 5472
gen 5473
mp 5380 5413 5474
gen 5475
gen 5476
mp 72 5374 5477
intro 5478
* 5 167
= 5480 2835
imp 62 5481
all 5482
* 1 0
= 5484 48
ind 62
= 5382 1
* 0 5
= 1 5488
spec 49 1 882
refl 48
law 5491
subst 5489 48 0 5490 5492
mul0 1
law 5494
subst 5487 0 48 5493 5495
mp 5485 5486 5496
* 17 6
= 5498 1
+ 56 5
+ 66 17
= 5501 1
+ 61 5
* 6 17
= 1 5504
spec 59 1 882
spec 58 5 5506
refl 2835
law 5508
subst 5505 2835 5503 5507 5509
= 5501 42
refl 5500
law 5512
subst 5511 56 61 882 5513
subst 5502 5503 2835 5510 5514
mulS 5 1
law 5516
subst 5499 5500 2835 5515 5517
intro 5518
gen 5519
mp 5483 5497 5520
gen 5521
mp 64 5479 5522
intro 5523
* 6 167
+ 5480 167
= 5525 5526
imp 58 5527
all 5528
+ 5484 0
= 2995 5530
ind 58
= 2999 1
= 0 1
+ 5382 0
= 1 5535
add0 5484
law 5537
refl 5530
law 5539
subst 5536 5530 5484 5538 5540
= 1 5382
refl 5484
law 5543
subst 5542 5484 0 5495 5544
subst 5534 5484 5530 5541 5545
subst 5533 0 5530 5546 3003
mp 5531 5532 5547
* 150 6
= 5549 1
* 150 5
+ 5551 150
= 5552 1
+ 57 6
+ 66 5
+ 5555 150
= 5556 1
+ 57 5
s 5558
+ 5555 17
s 5560
= 5561 1
+ 5500 1
s 5563
+ 5501 5
s 5565
= 5566 1
+ 5500 167
+ 5501 6
= 5569 4471
= 1 5498
refl 5480
law 5572
subst 5571 5480 5500 5517 5573
refl 5568
law 5575
subst 5570 5500 5480 5574 5576
= 1 5569
addS 5500 1
law 5579
subst 5578 5568 5564 5580 5576
subst 5567 5568 5526 5577 5581
= 5561 167
+ 5555 1
+ 5391 5
= 5584 5585
+ 5425 5
+ 5587 1
+ 5433 5
= 5588 5589
all 5590
spec 29 56 882
spec 5591 1 5592
spec 5586 5 5593
refl 5559
law 5595
subst 5583 5558 5563 5594 5596
subst 5562 5564 5526 5582 5597
addS 57 5
law 5599
subst 5557 5559 5526 5598 5600
= 5552 4475
subst 5602 55 57 882 3146
subst 5553 5554 5526 5601 5603
mulS 6 1
law 5605
subst 5550 3144 5526 5604 5606
intro 5607
gen 5608
mp 5529 5548 5609
gen 5610
mp 60 5524 5611
intro 5612
* 51 167
= 5614 167
imp 53 5615
all 5616
* 51 0
= 5618 0
ind 53
mul0 51
law 5621
mp 5619 5620 5622
* 51 6
= 5624 1
+ 52 51
+ 205 51
= 5627 1
+ 52 0
s 5629
+ 205 0
s 5631
= 5632 1
s 52
= 206 167
refl 5634
law 5636
subst 5635 52 1 882 5637
= 5632 167
add0 52
law 5640
refl 5630
law 5642
subst 5639 5629 52 5641 5643
subst 5633 5634 167 5638 5644
addS 52 0
law 5646
subst 5628 5630 167 5645 5647
mulS 51 1
law 5649
subst 5625 5626 167 5648 5650
intro 5651
gen 5652
mp 5617 5623 5653
mp 54 5613 5654
intro 5655
* 0 167
= 5657 0
imp 49 5658
all 5659
* 0 0
= 5661 0
ind 49
mul0 0
law 5664
mp 5662 5663 5665
* 0 6
= 5667 1
+ 48 0
+ 5488 0
= 5670 1
add0 48
law 5672
subst 5671 48 0 882 5673
mulS 0 1
law 5675
subst 5668 5669 0 5674 5676
intro 5677
gen 5678
mp 5660 5666 5679
mp 50 5656 5680
intro 5681
= 104 25
imp 5683 2163
= 119 8
= 118 5
imp 5685 5686
all 5687
spec 40 17 882
spec 5688 5 5689
spec 5684 1 5690
= 126 1
= 4586 1
spec 14 5 4240
subst 5693 13 8 5694 882
subst 5692 42 8 5695 4629
mp 36 5691 5696
intro 5697
gen 5698
gen 5699
gen 5700
mp 47 5682 5701
intro 5702
+ 17 167
= 5704 4469
imp 5705 37
imp 38 5706
all 5707
= 4246 1476
imp 5709 95
ind 38
subst 5299 1476 1 4250 882
subst 1911 4246 1 5712 4492
intro 5713
mp 5710 5711 5714
= 4581 9
inj 25 8
law 5717
+ 103 6
= 5719 1
subst 5720 4469 9 5468 882
= 1 5719
addS 17 1
law 5723
refl 5704
law 5725
subst 5722 5704 4581 5724 5726
subst 4584 5704 9 5721 5727
mp 5716 5718 5728
mp 36 882 5729
intro 5730
intro 5731
gen 5732
mp 5708 5715 5733
gen 5734
gen 5735
mp 41 5703 5736
intro 5737
+ 103 18
= 5739 1
+ 5332 5
= 5741 1
+ 5107 1
+ 17 103
+ 5744 1
+ 17 104
= 5745 5746
spec 5085 17 5086
spec 5747 1 5748
= 5741 13
spec 4597 5 4598
refl 19
law 5752
subst 5750 18 5107 5751 5753
subst 5742 5743 31 5749 5754
= 1 5741
+ 5332 1
+ 103 25
= 5757 5758
= 5223 5128
all 5760
spec 23 17 882
spec 5761 5 5762
spec 5759 1 5763
subst 5756 19 20 5764 5753
subst 5740 19 31 5755 5765
gen 5766
gen 5767
gen 5768
mp 35 5738 5769
intro 5770
+ 17 13
+ 126 17
= 1 5773
spec 5761 1 5762
spec 5084 5 5775
refl 26
law 5777
subst 5774 26 5772 5776 5778
= 5739 104
refl 20
law 5781
subst 5780 8 13 4503 5782
subst 5740 5772 26 5779 5783
subst 5742 20 26 5784 5764
gen 5785
gen 5786
gen 5787
mp 30 5771 5788
intro 5789
+ 18 167
+ 17 4469
= 5791 5792
imp 21 5793
all 5794
+ 8 0
+ 5 1476
= 5796 5797
ind 21
+ 18 0
= 5800 1
= 18 25
= 1 4246
refl 1476
law 5804
subst 5803 1476 1 4250 5805
refl 8
law 5807
subst 5802 1 1476 5806 5808
add0 8
law 5810
subst 5801 8 5797 5809 5811
mp 5798 5799 5812
+ 5332 6
= 5814 1
s 19
s 5741
= 5817 1
s 20
s 5739
= 5820 1
+ 17 9
+ 103 5417
= 5823 104
= 1 4483
subst 5825 4469 9 5468 4550
refl 5822
law 5827
subst 5824 9 4469 5826 5828
= 1 5823
addS 17 8
law 5831
subst 5830 5822 5819 5832 5828
subst 5821 5822 5792 5829 5833
= 5817 167
refl 5816
law 5836
subst 5835 19 20 882 5837
subst 5818 5819 5792 5834 5838
addS 18 1
law 5840
subst 5815 5816 5792 5839 5841
intro 5842
gen 5843
mp 5795 5813 5844
gen 5845
gen 5846
mp 24 5790 5847
intro 5848
+ 167 5
= 4469 5850
imp 14 5851
all 5852
= 1476 2
ind 14
+ 0 5
= 1 5856
refl 2
law 5858
subst 5857 2 1 5319 5859
subst 5297 1 2 5860 4250
mp 5854 5855 5861
= 5417 1
s 13
+ 6 17
= 1 5865
spec 11 1 882
spec 10 5 5867
refl 5850
law 5869
subst 5866 5850 5864 5868 5870
= 5417 167
refl 9
law 5873
subst 5872 8 13 882 5874
subst 5863 5864 5850 5871 5875
subst 4484 9 5850 5876 5468
intro 5877
gen 5878
mp 5853 5862 5879
gen 5880
mp 16 5849 5881
intro 5882
+ 6 167
s 4469
= 5884 5885
imp 10 5886
all 5887
+ 167 0
= 5889 4245
ind 10
+ 6 0
= 5892 1
subst 4439 1 1476 5806 4458
add0 167
law 5895
subst 5893 167 4245 5894 5896
mp 5890 5891 5897
+ 150 6
= 5899 1
s 7
s 4485
= 5902 1
s 9
s 5417
= 5905 167
refl 5904
law 5907
subst 5906 9 4469 5826 5908
= 5902 167
refl 5901
law 5911
subst 5910 7 9 882 5912
subst 5903 5904 5885 5909 5913
addS 6 1
law 5915
subst 5900 5901 5885 5914 5916
intro 5917
gen 5918
mp 5888 5898 5919
gen 5920
mp 12 5883 5921
intro 5922
+ 0 167
= 5924 167
imp 3 5925
all 5926
+ 0 0
= 5928 0
ind 3
add0 0
law 5931
mp 5929 5930 5932
+ 0 6
= 5934 1
s 2
s 5856
= 5937 167
refl 5936
law 5939
subst 5938 2 1 882 5940
addS 0 1
law 5942
subst 5935 5936 167 5941 5943
intro 5944
gen 5945
mp 5927 5933 5946
mp 4 5923 5947"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = 0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((0 = 0) → (n2 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n1) = 0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = 0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((n3 * n1) = 0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → False))))))) → (n1 = 0))))) :=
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
