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
= 1 3
imp 9 10
= 4 3
imp 12 10
s 4
+ 14 1
v n1
* 4 16
s 17
= 15 18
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
v n6
= 34 35
imp 36 6
all 37
imp 38 6
s 16
+ 40 1
* 33 0
s 42
= 41 43
imp 44 6
all 45
imp 46 6
v n4
* 1 43
+ 49 16
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
v n8
* 16 58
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
s 48
* 84 16
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 1 86
+ 91 0
= 23 92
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
imp 32 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
* 1 23
= 112 4
imp 113 6
imp 111 114
imp 115 6
imp 116 6
all 117
imp 118 6
= 15 0
imp 120 6
all 121
imp 122 6
imp 12 6
* 0 1
= 125 23
imp 126 6
all 127
imp 128 6
imp 129 6
imp 124 130
imp 123 131
imp 132 6
imp 119 133
imp 134 6
imp 135 6
imp 13 136
imp 137 6
imp 138 6
imp 11 139
imp 140 6
imp 141 6
all 142
imp 143 6
= 1 4
imp 144 145
all 146
all 147"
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
* 5 589
s 914
+ 915 1
= 916 278
imp 917 89
all 918
imp 919 89
+ 283 914
= 132 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 271 928
imp 256 929
all 930
all 931
= 742 239
imp 933 89
all 934
imp 935 89
+ 244 117
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 932 945
imp 946 89
imp 947 89
imp 252 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
= 1 51
imp 956 957
all 958
all 959
= 742 879
imp 961 89
all 962
imp 963 89
+ 884 117
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 972 89
imp 873 973
imp 974 89
imp 975 89
imp 252 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
= 174 596
imp 985 89
all 986
imp 987 89
* 5 767
s 989
+ 990 1
= 991 278
imp 992 89
all 993
imp 994 89
+ 283 989
= 132 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 271 1003
imp 988 1004
all 1005
all 1006
* 640 5
s 1008
= 742 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 117
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
imp 1022 89
imp 1007 1023
imp 1024 89
imp 1025 89
imp 252 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
* 1 117
= 5 1035
imp 1036 89
imp 1034 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 984 1042
all 1043
all 1044
all 1045
imp 865 322
all 1047
all 1048
imp 322 1049
all 1050
= 133 51
imp 1052 89
all 1053
imp 1054 89
= 5 0
imp 1055 1056
= 17 0
imp 1058 1056
* 5 800
s 1060
+ 1061 1
= 1062 278
imp 1063 89
all 1064
imp 1065 89
+ 283 1060
= 132 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1066 1072
imp 1073 89
imp 271 1074
imp 988 1075
all 1076
all 1077
imp 1078 1023
imp 1079 89
imp 1080 89
imp 252 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
= 64 117
imp 1090 89
imp 1089 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
= 237 132
imp 1097 89
all 1098
imp 1099 89
imp 1058 89
* 132 1
= 1102 5
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1100 1108
imp 1109 89
imp 1096 1110
imp 1111 89
imp 1112 89
imp 1059 1113
imp 1114 89
imp 1115 89
imp 1057 1116
imp 1117 89
imp 1118 1057
all 1119
all 1120
all 1121
all 1122
+ 272 1
= 1124 51
imp 1125 89
all 1126
imp 1127 89
imp 1128 1058
= 117 0
imp 1130 1058
= 174 767
imp 1132 89
all 1133
imp 1134 89
v n10
* 5 1136
s 1137
+ 1138 1
= 1139 278
imp 1140 89
all 1141
imp 1142 89
+ 283 1137
= 132 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1143 1149
imp 1150 89
imp 271 1151
imp 1135 1152
all 1153
all 1154
* 866 5
s 1156
= 742 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 117
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
imp 1170 89
imp 1155 1171
imp 1172 89
imp 1173 89
imp 252 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
* 1 17
= 1183 132
imp 1184 89
imp 1182 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
= 237 272
imp 1191 89
all 1192
imp 1193 89
imp 1130 89
* 272 1
= 1196 17
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1194 1202
imp 1203 89
imp 1190 1204
imp 1205 89
imp 1206 89
imp 1131 1207
imp 1208 89
imp 1209 89
imp 1129 1210
imp 1211 89
imp 1089 322
imp 1212 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 639 1009
imp 1220 89
all 1221
imp 1222 89
+ 1014 132
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 1007 1232
imp 1233 89
imp 1234 89
imp 252 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1034 109
imp 1243 1244
all 1245
all 1246
all 1247
all 1248
imp 1089 1090
imp 1212 1250
all 1251
all 1252
all 1253
all 1254
all 1255
= 70 5
imp 1257 89
all 1258
imp 1259 89
= 331 5
imp 1261 89
all 1262
imp 1263 89
imp 1260 1264
imp 335 1265
all 1266
all 1267
all 1268
imp 760 1075
all 1270
all 1271
imp 1272 854
imp 1273 89
imp 1274 89
imp 252 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
+ 767 589
= 174 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 1075
all 1289
all 1290
* 272 117
s 1292
+ 1293 1
+ 589 132
s 1295
* 1296 5
s 1297
= 1294 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 1292
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1291 1312
imp 1313 89
imp 1314 89
imp 252 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1283 1323
all 1324
all 1325
imp 865 1326
all 1327
all 1328
all 1329
imp 1135 1075
all 1331
all 1332
= 639 1157
imp 1334 89
all 1335
imp 1336 89
+ 1162 132
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1333 1346
imp 1347 89
imp 1348 89
imp 252 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1089 1260
imp 1357 1358
imp 137 1359
all 1360
all 1361
all 1362
all 1363
all 1364
* 426 1
= 1366 153
imp 1367 89
all 1368
imp 1369 89
imp 1370 1260
imp 1101 1371
all 1372
all 1373
all 1374
imp 988 1152
all 1376
all 1377
imp 1378 1023
imp 1379 89
imp 1380 89
imp 252 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 1090
all 1390
= 1196 5
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
= 174 800
imp 1397 89
all 1398
imp 1399 89
imp 1400 1152
all 1401
all 1402
s 596
* 1404 5
s 1405
= 742 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 117
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 89
imp 1403 1420
imp 1421 89
imp 1422 89
imp 252 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 574
all 1432
= 133 17
imp 1434 89
all 1435
imp 1436 89
imp 1433 1437
imp 1437 1433
imp 1439 89
imp 1438 1440
imp 1441 89
imp 1396 1442
imp 1391 1443
imp 1101 1444
imp 1194 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1250
imp 1118 1452
all 1453
all 1454
all 1455
all 1456
imp 1118 1109
all 1458
all 1459
all 1460
all 1461
imp 1089 574
all 1463
imp 1118 1464
all 1465
all 1466
all 1467
all 1468
= 118 51
imp 1470 89
all 1471
imp 1472 89
imp 1473 1056
= 0 0
imp 1475 1056
= 64 0
imp 1477 89
imp 1034 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 237 117
imp 1484 89
all 1485
imp 1486 89
imp 1475 89
imp 1264 89
imp 1488 1489
imp 1487 1490
imp 1491 89
imp 1483 1492
imp 1493 89
imp 1494 89
imp 1476 1495
imp 1496 89
imp 1497 89
imp 1474 1498
imp 1499 89
imp 1500 1056
all 1501
all 1502
all 1503
+ 589 1
= 1505 51
imp 1506 89
all 1507
imp 1508 89
imp 1509 1130
= 132 0
imp 1511 1130
v n11
* 5 1513
s 1514
+ 1515 1
= 1516 278
imp 1517 89
all 1518
imp 1519 89
+ 283 1514
= 132 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 271 1528
imp 1400 1529
all 1530
all 1531
imp 1532 1420
imp 1533 89
imp 1534 89
imp 252 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 1035 272
imp 1544 89
imp 1543 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
= 237 589
imp 1551 89
all 1552
imp 1553 89
imp 1511 89
* 589 1
= 1556 117
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1554 1562
imp 1563 89
imp 1550 1564
imp 1565 89
imp 1566 89
imp 1512 1567
imp 1568 89
imp 1569 89
imp 1510 1570
imp 1571 89
imp 1509 1056
imp 1511 1056
imp 988 1529
all 1575
all 1576
imp 1577 1023
imp 1578 89
imp 1579 89
imp 252 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 64 272
imp 1589 89
imp 1588 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
= 1556 5
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1555 1600
imp 1554 1601
imp 1602 89
imp 1595 1603
imp 1604 89
imp 1605 89
imp 1574 1606
imp 1607 89
imp 1608 89
imp 1573 1609
imp 1610 89
= 117 5
imp 1611 1612
imp 1572 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
= 17 1
imp 1611 1621
imp 1572 1622
all 1623
all 1624
all 1625
all 1626
all 1627
all 1628
imp 1260 89
imp 1055 196
imp 1058 196
= 1183 117
imp 1633 89
imp 1283 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
= 1102 17
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1101 1644
imp 1100 1645
imp 1646 89
imp 1639 1647
imp 1648 89
imp 1649 89
imp 1632 1650
imp 1651 89
imp 1652 89
imp 1631 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
= 1 5
imp 1658 1659
all 1660
imp 1630 1661
all 1662
all 1663
imp 197 113
imp 1260 1665
all 1666
all 1667
= 48 5
imp 1669 89
all 1670
imp 1671 89
imp 1672 196
all 1673
imp 361 109
imp 1260 1675
all 1676
all 1677
= 59 51
imp 1679 89
all 1680
imp 1681 89
imp 1682 957
all 1683
= 1 17
imp 1056 1685
imp 1118 1686
all 1687
all 1688
all 1689
all 1690
= 25 51
imp 1692 89
all 1693
imp 1694 89
imp 1695 1661
all 1696
all 1697
= 8 51
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1473 196
= 51 0
imp 1705 196
imp 760 1004
all 1707
all 1708
imp 1709 854
imp 1710 89
imp 1711 89
imp 252 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 1183 51
imp 1721 89
imp 1720 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1705 89
imp 335 89
imp 1728 1729
imp 1487 1730
imp 1731 89
imp 1727 1732
imp 1733 89
imp 1734 89
imp 1706 1735
imp 1736 89
imp 1737 89
imp 1704 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 957
all 1744
hyp
imp 1682 89
spec 1663 1 1746
spec 1662 51 1748
spec 115 1 1746
spec 114 51 1750
spec 1683 1 1746
mp 1682 1752 1746
mp 957 1751 1753
mp 1702 1746 1754
intro 1755
mp 1747 1749 1756
mp 1745 1746 1757
intro 1758
spec 1697 1 1746
spec 1696 51 1760
mp 1702 1761 1746
mp 1745 1746 1762
intro 1763
mp 1703 1759 1764
intro 1765
dne 1766
gen 1767
intro 1768
= 5 17
imp 1128 1056
imp 1130 1056
= 64 132
imp 1773 89
imp 1389 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1195 1396
imp 1194 1780
imp 1781 89
imp 1779 1782
imp 1783 89
imp 1784 89
imp 1772 1785
imp 1786 89
imp 1787 89
imp 1771 1788
imp 1789 89
= 1 117
imp 1056 1791
imp 1790 1792
= 1 132
imp 1056 1794
imp 1611 1795
all 1796
+ 596 1
= 1798 51
imp 1799 89
all 1800
imp 1801 89
imp 1802 1056
v n12
* 5 1804
s 1805
+ 1806 1
= 1807 278
imp 1808 89
all 1809
imp 1810 89
+ 283 1805
= 132 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 271 1819
imp 988 1820
all 1821
all 1822
imp 1823 1023
imp 1824 89
imp 1825 89
imp 252 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 1091
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
= 237 596
imp 1840 89
all 1841
imp 1842 89
* 596 1
= 1844 5
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1101 1849
imp 1843 1850
imp 1851 89
imp 1839 1852
imp 1853 89
imp 1854 89
imp 1059 1855
imp 1856 89
imp 1857 89
imp 1803 1858
imp 1859 89
imp 1860 1686
all 1861
all 1862
spec 1690 117 1746
spec 1863 17 1864
spec 1797 1 1865
spec 1793 5 1866
mp 1655 1867 1746
imp 1790 1771
imp 1611 1573
all 1870
imp 1860 1803
all 1872
all 1873
spec 1122 117 1746
spec 1874 17 1875
spec 1871 1 1876
spec 1869 5 1877
mp 1655 1878 1746
mp 1055 1879 1746
mp 196 1868 1880
mp 1770 1746 1881
intro 1882
gen 1883
mp 1657 1746 1884
intro 1885
dne 1886
intro 1887
gen 1888
intro 1889
gen 1890
gen 1891
mp 1698 1769 1892
intro 1893
= 237 743
imp 1895 89
all 1896
imp 1897 89
+ 748 51
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1906 89
imp 1709 1907
imp 1908 89
imp 1909 89
imp 252 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
= 1183 272
imp 1919 89
imp 1543 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
= 1556 17
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1555 1930
imp 1554 1931
imp 1932 89
imp 1925 1933
imp 1934 89
imp 1935 89
imp 1512 1936
imp 1937 89
imp 1938 89
imp 1510 1939
imp 1940 89
imp 1182 1773
imp 1941 1942
all 1943
imp 1802 1058
= 272 0
imp 1946 1058
imp 1135 1820
all 1948
all 1949
imp 1950 1171
imp 1951 89
imp 1952 89
imp 252 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 1183 589
imp 1962 89
imp 1961 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1946 89
= 1844 17
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1969 1974
imp 1843 1975
imp 1976 89
imp 1968 1977
imp 1978 89
imp 1979 89
imp 1947 1980
imp 1981 89
imp 1982 89
imp 1945 1983
imp 1984 89
imp 1588 1589
imp 1985 1986
all 1987
all 1988
+ 767 1
= 1990 51
imp 1991 89
all 1992
imp 1993 89
imp 1994 1058
v n13
* 5 1996
s 1997
+ 1998 1
= 1999 278
imp 2000 89
all 2001
imp 2002 89
+ 283 1997
= 132 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
imp 271 2011
imp 1135 2012
all 2013
all 2014
imp 2015 1171
imp 2016 89
imp 2017 89
imp 252 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 1185
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
= 237 767
imp 2032 89
all 2033
imp 2034 89
* 767 1
= 2036 17
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 1195 2041
imp 2035 2042
imp 2043 89
imp 2031 2044
imp 2045 89
imp 2046 89
imp 1131 2047
imp 2048 89
imp 2049 89
imp 1995 2050
imp 2051 89
imp 1834 1090
imp 2052 2053
all 2054
all 2055
all 2056
spec 1255 117 1746
spec 2057 17 2058
spec 1989 5 2059
spec 1944 1 2060
spec 1251 51 2061
mp 1118 2062 1746
imp 588 1075
all 2064
all 2065
* 376 5
s 2067
= 237 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 51
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2066 2082
imp 2083 89
imp 2084 89
imp 252 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
refl 5
law 2094
subst 1685 5 0 1746 2095
spec 307 117 1746
subst 2093 0 5 2096 2097
mp 1918 2063 2098
= 1 238
spec 56 1 1746
refl 55
law 2102
subst 2100 55 1 2101 2103
subst 109 55 17 2099 2104
intro 2105
intro 2106
gen 2107
gen 2108
gen 2109
gen 2110
mp 1691 1894 2111
intro 2112
spec 1677 1 1746
spec 1676 51 2114
mp 1682 2115 1746
spec 92 1 1746
mp 92 2116 2117
intro 2118
gen 2119
mp 1684 2113 2120
intro 2121
imp 1056 89
imp 357 1621
imp 126 2124
spec 219 5 1746
spec 2125 1 2126
imp 197 126
imp 1264 2128
spec 1667 5 1746
spec 2129 1 2130
mp 1260 2131 1746
mp 197 2132 1746
mp 113 2127 2133
spec 1667 1 1746
spec 1666 5 2135
mp 361 2136 1746
mp 2123 2137 1746
mp 209 2134 2138
mp 109 1746 2139
intro 2140
subst 109 0 5 2096 1746
intro 2142
= 48 17
imp 2144 89
all 2145
imp 2146 89
spec 1673 5 1746
subst 493 1 0 1746 1746
mp 2147 2148 2149
mp 1056 2143 2150
refl 1
law 2152
subst 1659 1 5 2151 2153
mp 109 1746 2154
intro 2155
mp 197 2141 2156
intro 2157
dne 2158
mp 109 1746 2159
intro 2160
subst 1659 1 0 1746 2153
subst 1621 0 1 2162 1746
intro 2163
spec 1673 1 1746
subst 361 5 0 1746 1746
mp 1672 2165 2166
mp 196 2164 2167
mp 109 1746 2168
intro 2169
mp 2123 2161 2170
intro 2171
dne 2172
intro 2173
intro 2174
gen 2175
gen 2176
mp 1678 2122 2177
intro 2178
spec 49 1 1746
* 0 5
= 1 2181
refl 48
law 2183
subst 2182 48 5 1746 2184
subst 1621 48 0 2180 2185
mp 1056 1746 2186
intro 2187
gen 2188
mp 1671 1746 2189
intro 2190
dne 2191
intro 2192
gen 2193
mp 1674 2179 2194
intro 2195
+ 153 1
= 2197 17
imp 2198 89
all 2199
imp 2200 89
= 118 153
imp 2202 89
all 2203
imp 2204 89
= 133 151
imp 2206 89
all 2207
imp 2208 89
= 152 5
imp 2210 89
all 2211
imp 2212 89
imp 2213 712
imp 2209 2214
= 1124 17
imp 2216 89
all 2217
imp 2218 89
= 1124 5
imp 2220 89
all 2221
imp 2222 89
imp 113 2223
imp 2219 2224
all 2225
spec 130 17 1746
spec 2226 70 2227
spec 2215 5 2228
* 132 5
= 133 2230
imp 2231 89
all 2232
imp 2233 89
imp 322 2234
spec 352 17 1746
spec 2235 1 2236
= 0 1
imp 2238 89
imp 2239 322
imp 102 2240
spec 215 0 1746
spec 2241 1 2242
spec 102 1 1746
mp 102 2243 2244
refl 0
law 2246
subst 196 0 1 1746 2247
mp 196 1746 2248
intro 2249
mp 2239 2245 2250
mp 322 2237 2251
mp 2205 2229 2252
= 153 1
imp 2254 2213
spec 115 70 1746
spec 2255 5 2256
mp 1257 2257 1746
mp 2201 2253 2258
intro 2259
* 17 0
mul0 17
law 2262
= 153 331
refl 70
law 2265
subst 2264 1 0 1746 2266
subst 2254 2261 0 2263 2267
= 1 153
subst 2269 70 5 1746 2266
subst 1621 70 0 2268 2270
mp 1056 1746 2271
intro 2272
mp 197 2260 2273
mp 122 1746 2274
intro 2275
gen 2276
mp 1259 1746 2277
intro 2278
dne 2279
intro 2280
intro 2281
gen 2282
gen 2283
mp 1668 2196 2284
intro 2285
imp 1055 1475
imp 1058 1475
imp 256 1075
all 2289
all 2290
imp 2291 945
imp 2292 89
imp 2293 89
imp 252 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 1035 117
imp 2303 89
imp 2302 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 1102 117
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 1101 2314
imp 1100 2315
imp 2316 89
imp 2309 2317
imp 2318 89
imp 2319 89
imp 2288 2320
imp 2321 89
imp 2322 89
imp 2287 2323
imp 2324 89
= 1035 132
imp 2326 89
imp 1389 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
= 1196 117
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 1195 2337
imp 1194 2338
imp 2339 89
imp 2332 2340
imp 2341 89
imp 2342 89
imp 1772 2343
imp 2344 89
imp 2345 89
imp 1771 2346
imp 2347 89
imp 1128 1475
imp 1130 1475
imp 256 1152
all 2351
all 2352
imp 2353 945
imp 2354 89
imp 2355 89
imp 252 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 1774
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 1782
imp 2370 89
imp 2371 89
imp 2350 2372
imp 2373 89
imp 2374 89
imp 2349 2375
imp 2376 89
imp 2377 1621
imp 2348 2378
imp 1509 1058
imp 1511 1058
imp 1135 1529
all 2382
all 2383
imp 2384 1171
imp 2385 89
imp 2386 89
imp 252 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
* 1 132
= 2396 272
imp 2397 89
imp 2395 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
= 1556 132
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 1555 2408
imp 1554 2409
imp 2410 89
imp 2403 2411
imp 2412 89
imp 2413 89
imp 2381 2414
imp 2415 89
imp 2416 89
imp 2380 2417
imp 2418 89
= 117 1
imp 1611 2420
imp 2419 2421
all 2422
imp 1802 1130
imp 1946 1130
imp 1400 1820
all 2426
all 2427
imp 2428 1420
imp 2429 89
imp 2430 89
imp 252 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
= 1035 589
imp 2440 89
imp 2439 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
= 1844 117
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 1969 2451
imp 1843 2452
imp 2453 89
imp 2446 2454
imp 2455 89
imp 2456 89
imp 2425 2457
imp 2458 89
imp 2459 89
imp 2424 2460
imp 2461 89
imp 1946 1056
= 64 589
imp 2464 89
imp 1834 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 1969 1849
imp 1843 2471
imp 2472 89
imp 2470 2473
imp 2474 89
imp 2475 89
imp 2463 2476
imp 2477 89
imp 2478 89
imp 1803 2479
imp 2480 89
imp 2481 1621
imp 2462 2482
all 2483
all 2484
imp 1994 1130
= 589 0
imp 2487 1130
imp 1400 2012
all 2489
all 2490
imp 2491 1420
imp 2492 89
imp 2493 89
imp 252 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
= 1035 596
imp 2503 89
imp 2502 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2487 89
= 2036 117
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2510 2515
imp 2035 2516
imp 2517 89
imp 2509 2518
imp 2519 89
imp 2520 89
imp 2488 2521
imp 2522 89
imp 2523 89
imp 2486 2524
imp 2525 89
imp 1994 1056
imp 2487 1056
imp 988 2012
all 2529
all 2530
imp 2531 1023
imp 2532 89
imp 2533 89
imp 252 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
= 64 596
imp 2543 89
imp 2542 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
= 2036 5
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2510 2554
imp 2035 2555
imp 2556 89
imp 2549 2557
imp 2558 89
imp 2559 89
imp 2528 2560
imp 2561 89
imp 2562 89
imp 2527 2563
imp 2564 89
imp 2565 1621
imp 2526 2566
all 2567
all 2568
all 2569
+ 800 1
= 2571 51
imp 2572 89
all 2573
imp 2574 89
imp 2575 1130
v n14
* 5 2577
s 2578
+ 2579 1
= 2580 278
imp 2581 89
all 2582
imp 2583 89
+ 283 2578
= 132 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2584 2590
imp 2591 89
imp 271 2592
imp 1400 2593
all 2594
all 2595
imp 2596 1420
imp 2597 89
imp 2598 89
imp 252 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 1545
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
= 237 800
imp 2613 89
all 2614
imp 2615 89
* 800 1
= 2617 117
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 1555 2622
imp 2616 2623
imp 2624 89
imp 2612 2625
imp 2626 89
imp 2627 89
imp 1512 2628
imp 2629 89
imp 2630 89
imp 2576 2631
imp 2632 89
imp 2575 1056
imp 988 2593
all 2635
all 2636
imp 2637 1023
imp 2638 89
imp 2639 89
imp 252 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 1590
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
= 2617 5
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 1555 2658
imp 2616 2659
imp 2660 89
imp 2653 2661
imp 2662 89
imp 2663 89
imp 1574 2664
imp 2665 89
imp 2666 89
imp 2634 2667
imp 2668 89
imp 2669 1621
imp 2633 2670
all 2671
all 2672
all 2673
all 2674
spec 1628 117 1746
spec 2675 17 2676
spec 2570 1 2677
spec 2485 5 2678
spec 2423 0 2679
spec 2379 17 2680
mp 1655 2681 1746
intro 2247
mp 2287 1746 2683
mp 2288 1746 2683
imp 256 1004
all 2686
all 2687
imp 2688 296
imp 2689 89
imp 2690 89
imp 252 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
* 51 17
= 2700 17
imp 2701 89
imp 2699 2702
imp 2703 89
spec 2307 51 1746
mp 2699 1746 2097
spec 56 17 1746
mp 2701 2706 2707
intro 2708
mp 2704 2705 2709
intro 2710
mp 2309 1746 2711
intro 1746
intro 2713
mp 2316 2712 2714
intro 2715
mp 2319 2685 2716
intro 2717
mp 2322 2684 2718
intro 2719
mp 2325 2682 2720
mp 1770 1746 2721
intro 2722
gen 2723
mp 1657 1746 2724
intro 2725
dne 2726
intro 2727
gen 2728
intro 2729
gen 2730
gen 2731
mp 1664 2286 2732
intro 2733
imp 1543 89
all 2735
imp 760 1820
all 2737
all 2738
imp 2739 854
imp 2740 89
imp 2741 89
imp 252 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
spec 912 272 1746
spec 2753 117 2754
spec 203 1 1746
imp 322 2239
spec 194 0 1746
spec 2757 1 2758
imp 1802 1511
imp 1946 1511
= 174 1136
imp 2762 89
all 2763
imp 2764 89
imp 2765 1820
all 2766
all 2767
s 767
* 2769 5
s 2770
= 742 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 117
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 89
imp 2768 2785
imp 2786 89
imp 2787 89
imp 252 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
= 2396 589
imp 2797 89
imp 2796 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
= 1844 132
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 1969 2808
imp 1843 2809
imp 2810 89
imp 2803 2811
imp 2812 89
imp 2813 89
imp 2761 2814
imp 2815 89
imp 2816 89
imp 2760 2817
imp 2818 89
imp 1994 1946
imp 2487 1946
= 174 1513
imp 2822 89
all 2823
imp 2824 89
imp 2825 2012
all 2826
all 2827
s 800
* 2829 5
s 2830
= 742 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 117
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
imp 2828 2845
imp 2846 89
imp 2847 89
imp 252 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
* 1 272
= 2857 596
imp 2858 89
imp 2856 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
= 2036 272
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2510 2869
imp 2035 2870
imp 2871 89
imp 2864 2872
imp 2873 89
imp 2874 89
imp 2821 2875
imp 2876 89
imp 2877 89
imp 2820 2878
imp 2879 89
imp 2796 322
imp 2880 2881
imp 2575 2487
= 596 0
imp 2884 2487
= 174 1804
imp 2886 89
all 2887
imp 2888 89
imp 2889 2593
all 2890
all 2891
s 1136
* 2893 5
s 2894
= 742 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 117
= 17 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
imp 2908 89
imp 2892 2909
imp 2910 89
imp 2911 89
imp 252 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
= 1183 767
imp 2921 89
imp 2920 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2884 89
= 2617 17
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2928 2933
imp 2616 2934
imp 2935 89
imp 2927 2936
imp 2937 89
imp 2938 89
imp 2885 2939
imp 2940 89
imp 2941 89
imp 2883 2942
imp 2943 89
imp 2856 322
imp 2944 2945
all 2946
+ 1136 1
= 2948 51
imp 2949 89
all 2950
imp 2951 89
imp 2952 1058
= 767 0
imp 2954 1058
v n15
* 5 2956
s 2957
+ 2958 1
= 2959 278
imp 2960 89
all 2961
imp 2962 89
+ 283 2957
= 132 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 271 2971
imp 1135 2972
all 2973
all 2974
imp 2975 1171
imp 2976 89
imp 2977 89
imp 252 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
= 1183 800
imp 2987 89
imp 2986 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
= 237 1136
imp 2994 89
all 2995
imp 2996 89
imp 2954 89
* 1136 1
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
imp 2955 3010
imp 3011 89
imp 3012 89
imp 2953 3013
imp 3014 89
imp 2648 322
imp 3015 3016
all 3017
all 3018
+ 1513 1
= 3020 51
imp 3021 89
all 3022
imp 3023 89
imp 3024 1058
v n16
* 5 3026
s 3027
+ 3028 1
= 3029 278
imp 3030 89
all 3031
imp 3032 89
+ 283 3027
= 132 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 271 3041
imp 1135 3042
all 3043
all 3044
imp 3045 1171
imp 3046 89
imp 3047 89
imp 252 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 1185
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
= 237 1513
imp 3062 89
all 3063
imp 3064 89
* 1513 1
= 3066 17
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 1195 3071
imp 3065 3072
imp 3073 89
imp 3061 3074
imp 3075 89
imp 3076 89
imp 1131 3077
imp 3078 89
imp 3079 89
imp 3025 3080
imp 3081 89
imp 988 2972
all 3083
all 3084
imp 3085 1023
imp 3086 89
imp 3087 89
imp 252 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 322
imp 3082 3097
all 3098
all 3099
all 3100
spec 1218 589 1746
spec 3101 272 3102
spec 3019 132 3103
spec 2947 117 3104
spec 2882 1 3105
mp 2819 3106 1746
mp 1543 3107 1746
mp 322 2759 3108
mp 2238 3109 2162
intro 3110
mp 197 2756 3111
= 132 17
* 132 198
= 3114 225
* 272 198
* 117 198
= 3116 3117
= 272 117
imp 3118 3119
* 589 198
= 3121 226
= 589 5
imp 3122 3123
all 3124
spec 234 132 1746
spec 3125 17 3126
spec 3120 1 3127
= 1196 331
* 272 17
= 3130 1
* 5 132
* 17 272
= 3133 1
= 596 1
* 5 17
= 1 426
= 331 1035
spec 66 17 1746
spec 3138 5 3139
refl 69
law 3141
subst 3137 69 3136 3140 3142
* 17 117
= 1 3144
imp 1950 1346
imp 3146 89
imp 3147 89
imp 252 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 2575 1511
imp 2884 1511
imp 2765 2593
all 3159
all 3160
imp 3161 2785
imp 3162 89
imp 3163 89
imp 252 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
= 2396 767
imp 3173 89
imp 3172 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 2617 132
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 2928 3184
imp 2616 3185
imp 3186 89
imp 3179 3187
imp 3188 89
imp 3189 89
imp 3158 3190
imp 3191 89
imp 3192 89
imp 3157 3193
imp 3194 89
imp 2502 2503
imp 3195 3196
imp 2952 1946
imp 2954 1946
imp 2825 2972
all 3200
all 3201
imp 3202 2845
imp 3203 89
imp 3204 89
imp 252 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 2988
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 3007
imp 3219 89
imp 3220 89
imp 3199 3221
imp 3222 89
imp 3223 89
imp 3198 3224
imp 3225 89
= 64 767
imp 3172 3227
imp 3226 3228
all 3229
= 800 0
imp 3231 1058
= 1183 1136
imp 3233 89
imp 3056 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3231 89
imp 3240 3071
imp 3065 3241
imp 3242 89
imp 3239 3243
imp 3244 89
imp 3245 89
imp 3232 3246
imp 3247 89
imp 3248 89
imp 3025 3249
imp 3250 89
= 64 800
imp 3096 3252
imp 3251 3253
all 3254
all 3255
+ 1804 1
= 3257 51
imp 3258 89
all 3259
imp 3260 89
imp 3261 1058
v n17
* 5 3263
s 3264
+ 3265 1
= 3266 278
imp 3267 89
all 3268
imp 3269 89
+ 283 3264
= 132 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
imp 271 3278
imp 1135 3279
all 3280
all 3281
imp 3282 1171
imp 3283 89
imp 3284 89
imp 252 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 1185
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
= 237 1804
imp 3299 89
all 3300
imp 3301 89
* 1804 1
= 3303 17
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 1195 3308
imp 3302 3309
imp 3310 89
imp 3298 3311
imp 3312 89
imp 3313 89
imp 1131 3314
imp 3315 89
imp 3316 89
imp 3262 3317
imp 3318 89
imp 988 3042
all 3320
all 3321
imp 3322 1023
imp 3323 89
imp 3324 89
imp 252 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 1090
imp 3319 3334
all 3335
all 3336
all 3337
spec 1255 596 1746
spec 3338 589 3339
spec 3256 117 3340
spec 3230 17 3341
spec 3197 5 3342
mp 2526 3343 1746
imp 588 2012
all 3345
all 3346
+ 640 1
= 3348 2068
imp 3349 89
all 3350
imp 3351 89
+ 2073 272
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3352 3358
imp 3359 89
imp 3360 89
imp 3347 3361
imp 3362 89
imp 3363 89
imp 252 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
* 1 589
= 3373 767
imp 3374 89
imp 2920 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
= 2617 589
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 2928 3385
imp 2616 3386
imp 3387 89
imp 3380 3388
imp 3389 89
imp 3390 89
imp 2885 3391
imp 3392 89
imp 3393 89
imp 2883 3394
imp 3395 89
imp 3227 89
imp 3172 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 2928 2658
imp 2616 3403
imp 3404 89
imp 3402 3405
imp 3406 89
imp 3407 89
imp 3158 3408
imp 3409 89
imp 3410 89
imp 3157 3411
imp 3412 89
= 589 132
imp 3413 3414
imp 3396 3415
imp 2952 2884
imp 2954 2884
= 174 1996
imp 3419 89
all 3420
imp 3421 89
imp 3422 2972
all 3423
all 3424
s 1513
* 3426 5
s 3427
= 742 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 117
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 89
imp 3425 3442
imp 3443 89
imp 3444 89
imp 252 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
* 1 596
= 3454 800
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
= 2999 596
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 2998 3466
imp 2997 3467
imp 3468 89
imp 3461 3469
imp 3470 89
imp 3471 89
imp 3418 3472
imp 3473 89
imp 3474 89
imp 3417 3475
imp 3476 89
imp 2952 1056
imp 2954 1056
imp 3252 89
imp 3096 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
= 2999 5
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 2998 3490
imp 2997 3491
imp 3492 89
imp 3485 3493
imp 3494 89
imp 3495 89
imp 3479 3496
imp 3497 89
imp 3498 89
imp 3478 3499
imp 3500 89
= 596 5
imp 3501 3502
imp 3477 3503
all 3504
imp 3024 2954
imp 3231 2954
= 174 2577
imp 3508 89
all 3509
imp 3510 89
imp 3511 3042
all 3512
all 3513
s 1804
* 3515 5
s 3516
= 742 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 117
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3514 3531
imp 3532 89
imp 3533 89
imp 252 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
= 1035 1136
imp 3543 89
imp 3542 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
= 3066 117
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3240 3554
imp 3065 3555
imp 3556 89
imp 3549 3557
imp 3558 89
imp 3559 89
imp 3507 3560
imp 3561 89
imp 3562 89
imp 3506 3563
imp 3564 89
imp 3024 1056
imp 3231 1056
= 64 1136
imp 3568 89
imp 3333 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
= 3066 5
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3240 3579
imp 3065 3580
imp 3581 89
imp 3574 3582
imp 3583 89
imp 3584 89
imp 3567 3585
imp 3586 89
imp 3587 89
imp 3566 3588
imp 3589 89
= 767 5
imp 3590 3591
imp 3565 3592
all 3593
all 3594
imp 3261 1130
= 1136 0
imp 3597 1130
imp 1400 3279
all 3599
all 3600
imp 3601 1420
imp 3602 89
imp 3603 89
imp 252 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
= 1035 1513
imp 3613 89
imp 3612 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3597 89
= 3303 117
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3620 3625
imp 3302 3626
imp 3627 89
imp 3619 3628
imp 3629 89
imp 3630 89
imp 3598 3631
imp 3632 89
imp 3633 89
imp 3596 3634
imp 3635 89
imp 3261 1056
imp 3597 1056
imp 988 3279
all 3639
all 3640
imp 3641 1023
imp 3642 89
imp 3643 89
imp 252 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
= 64 1513
imp 3653 89
imp 3652 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 3303 5
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3620 3664
imp 3302 3665
imp 3666 89
imp 3659 3667
imp 3668 89
imp 3669 89
imp 3638 3670
imp 3671 89
imp 3672 89
imp 3637 3673
imp 3674 89
imp 3675 1612
imp 3636 3676
all 3677
all 3678
all 3679
+ 1996 1
= 3681 51
imp 3682 89
all 3683
imp 3684 89
imp 3685 1130
v n18
* 5 3687
s 3688
+ 3689 1
= 3690 278
imp 3691 89
all 3692
imp 3693 89
+ 283 3688
= 132 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 271 3702
imp 1400 3703
all 3704
all 3705
imp 3706 1420
imp 3707 89
imp 3708 89
imp 252 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 1545
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
= 237 1996
imp 3723 89
all 3724
imp 3725 89
* 1996 1
= 3727 117
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 1555 3732
imp 3726 3733
imp 3734 89
imp 3722 3735
imp 3736 89
imp 3737 89
imp 1512 3738
imp 3739 89
imp 3740 89
imp 3686 3741
imp 3742 89
imp 3685 1056
imp 988 3703
all 3745
all 3746
imp 3747 1023
imp 3748 89
imp 3749 89
imp 252 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 1590
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
= 3727 5
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 1555 3768
imp 3726 3769
imp 3770 89
imp 3763 3771
imp 3772 89
imp 3773 89
imp 1574 3774
imp 3775 89
imp 3776 89
imp 3744 3777
imp 3778 89
imp 3779 1612
imp 3743 3780
all 3781
all 3782
all 3783
all 3784
spec 1619 596 1746
spec 3785 589 3786
spec 3680 272 3787
spec 3595 132 3788
spec 3505 117 3789
spec 3416 17 3790
mp 2880 3791 1746
mp 2526 3792 1746
subst 3372 272 117 3793 1746
mp 3156 3344 3794
refl 3136
law 3796
subst 3145 3136 589 3795 3797
subst 3135 3136 69 3143 3798
= 639 2771
imp 3800 89
all 3801
imp 3802 89
+ 2776 132
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
imp 3811 89
imp 2768 3812
imp 3813 89
imp 3814 89
imp 252 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 2856 2858
imp 3396 3824
imp 3453 2988
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 3007
imp 3831 89
imp 3832 89
imp 3418 3833
imp 3834 89
imp 3835 89
imp 3417 3836
imp 3837 89
imp 2920 3227
imp 3838 3839
all 3840
spec 3256 272 3340
spec 3841 132 3842
spec 3825 5 3843
mp 2880 3844 1746
mp 3823 3845 1746
subst 3134 589 69 3799 3846
= 1196 2857
spec 66 132 1746
spec 3848 5 3849
subst 3131 3132 69 3847 3850
subst 3129 5 198 1746 3851
mp 3115 3128 3852
mp 3113 1746 3853
intro 3854
gen 3855
mp 201 3112 3856
intro 3857
dne 3858
mp 1612 1746 3859
intro 3860
gen 3861
mp 2736 2755 3862
intro 3863
dne 3864
intro 3865
intro 3866
gen 3867
gen 3868
gen 3869
gen 3870
gen 3871
gen 3872
mp 1629 2734 3873
intro 3874
imp 1509 89
= 25 132
imp 3877 89
all 3878
imp 3879 89
= 8 272
imp 3881 89
all 3882
imp 3883 89
= 132 1
imp 3884 3885
imp 2223 3886
spec 219 117 1746
spec 3887 5 3888
= 59 589
imp 3890 89
all 3891
imp 3892 89
imp 1543 3893
all 3894
imp 3895 1437
imp 1437 3895
imp 3897 89
imp 3896 3898
all 1986
imp 1961 2464
all 3901
= 59 596
imp 3903 89
all 3904
imp 3905 89
imp 2796 3906
all 3907
= 1124 117
imp 3909 89
all 3910
imp 3911 89
imp 3908 3912
imp 3912 3908
imp 3914 89
imp 3913 3915
imp 3916 89
imp 1849 3917
imp 3902 3918
imp 1969 3919
imp 1843 3920
imp 2542 2543
all 3922
= 59 767
imp 3924 89
all 3925
imp 3926 89
imp 2856 3927
all 3928
= 1505 17
imp 3930 89
all 3931
imp 3932 89
imp 3929 3933
imp 3933 3929
imp 3935 89
imp 3934 3936
imp 3937 89
imp 2554 3938
imp 3923 3939
imp 2510 3940
imp 2035 3941
all 3942
imp 2648 1090
all 3944
imp 2920 574
all 3946
= 1798 17
imp 3948 89
all 3949
imp 3950 89
imp 3947 3951
imp 3951 3947
imp 3953 89
imp 3952 3954
imp 3955 89
imp 2658 3956
imp 3945 3957
imp 1101 3958
imp 2616 3959
all 3960
all 3961
imp 3096 1090
all 3963
imp 1400 2972
all 3965
all 3966
imp 3967 1420
imp 3968 89
imp 3969 89
imp 252 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 574
all 3979
imp 3980 1437
imp 1437 3980
imp 3982 89
imp 3981 3983
imp 3984 89
imp 3490 3985
imp 3964 3986
imp 1101 3987
imp 2997 3988
all 3989
all 3990
all 3991
spec 1450 272 1746
spec 3992 117 3993
spec 3962 132 3994
spec 3943 5 3995
spec 3921 1 3996
= 1798 5
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
= 7 596
imp 4003 89
all 4004
imp 4005 89
imp 4002 4006
spec 636 272 1746
spec 4007 51 4008
mp 3876 4009 1746
mp 1554 3997 4010
mp 1555 4011 1746
imp 1961 2465
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 2473
imp 4018 89
imp 4019 89
imp 1947 4020
imp 4021 89
imp 4022 89
imp 1945 4023
imp 4024 89
imp 4025 3902
imp 2565 3923
all 4027
imp 2648 1091
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 1101 2658
imp 2616 4034
imp 4035 89
imp 4033 4036
imp 4037 89
imp 4038 89
imp 1059 4039
imp 4040 89
imp 4041 89
imp 2634 4042
imp 4043 89
imp 4044 3945
all 4045
all 4046
spec 1456 272 1746
spec 4047 132 4048
spec 4028 5 4049
spec 4026 1 4050
mp 1611 4051 1746
mp 3900 4012 4052
imp 4025 2472
imp 2565 2556
all 4055
imp 4044 4035
all 4057
all 4058
spec 1461 272 1746
spec 4059 132 4060
spec 4056 5 4061
spec 4054 1 4062
mp 1611 4063 1746
mp 1554 4064 4010
mp 1555 4065 1746
mp 1600 4053 4066
mp 3896 1746 1746
intro 4068
intro 4069
mp 3899 4067 4070
intro 4071
dne 4072
imp 2796 2465
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 2473
imp 4079 89
imp 4080 89
imp 2761 4081
imp 4082 89
imp 4083 89
imp 2760 4084
imp 4085 89
imp 4086 3908
imp 2542 3927
all 4088
imp 2565 4089
all 4090
imp 2648 574
all 4092
imp 4044 4093
all 4094
all 4095
spec 1468 272 1746
spec 4096 132 4097
spec 4091 117 4098
spec 4087 17 4099
mp 1572 4100 1746
mp 3895 4073 4101
mp 1437 3889 4102
imp 1588 3893
all 4104
imp 4105 3880
imp 3880 4105
imp 4107 89
imp 4106 4108
imp 1543 1544
all 4110
imp 2796 2464
all 4112
imp 1961 3906
all 4114
= 118 272
imp 4116 89
all 4117
imp 4118 89
imp 4115 4119
imp 4119 4115
imp 4121 89
imp 4120 4122
imp 4123 89
imp 1849 4124
imp 4113 4125
imp 1969 4126
imp 1843 4127
imp 2502 3927
all 4129
imp 4130 1437
imp 1437 4130
imp 4132 89
imp 4131 4133
imp 4134 89
imp 2554 4135
imp 3923 4136
imp 2510 4137
imp 2035 4138
all 4139
imp 3172 574
all 4141
imp 4142 2219
imp 2219 4142
imp 4144 89
imp 4143 4145
imp 4146 89
imp 2658 4147
imp 3945 4148
imp 1101 4149
imp 2616 4150
all 4151
all 4152
spec 3992 5 3993
spec 4153 132 4154
spec 4140 117 4155
spec 4128 17 4156
mp 1554 4157 4010
mp 1555 4158 1746
imp 4086 4113
spec 4028 117 4049
spec 4160 17 4161
mp 1572 4162 1746
mp 4111 4159 4163
imp 4086 2472
spec 4056 117 4061
spec 4165 17 4166
mp 1572 4167 1746
mp 1554 4168 4010
mp 1555 4169 1746
mp 1561 4164 4170
mp 4106 1746 1746
intro 4172
intro 4173
mp 4109 4171 4174
intro 4175
dne 4176
imp 4025 4115
spec 4091 5 4098
spec 4178 1 4179
mp 1611 4180 1746
mp 4105 4177 4181
mp 3880 4103 4182
mp 1612 1746 4183
intro 4184
imp 1588 1478
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 1488 1600
imp 1554 4191
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
imp 1476 4196
imp 4197 89
imp 4198 89
imp 1573 4199
imp 4200 89
imp 1475 1058
imp 1961 1478
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 1488 1849
imp 1843 4208
imp 4209 89
imp 4207 4210
imp 4211 89
imp 4212 89
imp 4202 4213
imp 4214 89
imp 4215 89
imp 1945 4216
imp 4217 89
imp 4218 1058
imp 2542 1478
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 1488 2554
imp 2035 4225
imp 4226 89
imp 4224 4227
imp 4228 89
imp 4229 89
imp 1476 4230
imp 4231 89
imp 4232 89
imp 2527 4233
imp 4234 89
imp 4235 1056
all 4236
spec 1503 272 1746
spec 4237 5 4238
spec 4219 1 4239
imp 196 1058
= 1183 5
imp 4242 89
imp 1961 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 197 1974
imp 1843 4249
imp 4250 89
imp 4248 4251
imp 4252 89
imp 4253 89
imp 4241 4254
imp 4255 89
imp 4256 89
imp 1945 4257
imp 4258 89
subst 4259 132 0 1746 1746
mp 4201 4240 4260
subst 1685 5 0 4261 2095
imp 1475 1130
= 1035 0
imp 4264 89
imp 1543 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 1488 1561
imp 1554 4271
imp 4272 89
imp 4270 4273
imp 4274 89
imp 4275 89
imp 4263 4276
imp 4277 89
imp 4278 89
imp 1510 4279
imp 4280 89
imp 1475 1511
imp 2796 1478
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 4210
imp 4288 89
imp 4289 89
imp 4282 4290
imp 4291 89
imp 4292 89
imp 2760 4293
imp 4294 89
imp 4295 1511
spec 4237 117 4238
spec 4296 17 4297
imp 196 1511
= 2396 5
imp 4300 89
imp 2796 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 197 2808
imp 1843 4307
imp 4308 89
imp 4306 4309
imp 4310 89
imp 4311 89
imp 4299 4312
imp 4313 89
imp 4314 89
imp 2760 4315
imp 4316 89
subst 4317 132 0 1746 1746
mp 4281 4298 4318
subst 3885 0 5 4262 4319
mp 1612 1746 4320
intro 4321
mp 1555 4185 4322
intro 4323
dne 4324
mp 1612 1746 4325
intro 4326
imp 4025 1945
imp 2565 2527
all 4329
imp 4044 2634
all 4331
all 4332
spec 1122 272 1746
spec 4333 132 4334
spec 4330 5 4335
spec 4328 1 4336
mp 1611 4337 1746
mp 1509 4338 1746
subst 1685 5 0 4339 2095
imp 4086 2760
spec 4330 117 4335
spec 4341 17 4342
mp 1572 4343 1746
mp 1509 4344 1746
subst 3885 0 5 4340 4345
mp 1612 1746 4346
intro 4347
mp 3876 4327 4348
intro 4349
dne 4350
intro 4351
intro 4352
gen 4353
gen 4354
gen 4355
gen 4356
gen 4357
gen 4358
mp 1620 3875 4359
intro 4360
mp 1475 1746 2247
intro 4362
mp 1491 1746 1746
intro 4364
intro 4365
mp 1493 1746 4366
intro 4367
dne 4368
mp 1491 4363 4369
intro 4370
mp 1483 1746 1746
intro 4372
intro 4373
mp 1493 1746 4374
intro 4375
dne 4376
mp 1483 4371 4377
intro 4378
mp 1494 1746 1746
intro 4380
intro 4381
mp 1496 1746 4382
intro 4383
dne 4384
mp 1494 4379 4385
intro 4386
mp 1476 1746 1746
intro 4388
intro 4389
mp 1496 1746 4390
intro 4391
dne 4392
mp 1476 4387 4393
intro 4394
mp 1497 1746 1746
intro 4396
intro 4397
mp 1499 1746 4398
intro 4399
dne 4400
mp 1497 4395 4401
intro 4402
mp 1474 1746 1746
intro 4404
intro 4405
mp 1499 1746 4406
intro 4407
dne 4408
mp 1474 4403 4409
intro 4410
mp 1500 4411 1746
intro 4412
gen 4413
gen 4414
gen 4415
mp 1504 4361 4416
intro 4417
spec 572 5 1746
imp 1182 1184
imp 1572 4420
imp 2796 1963
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 1977
imp 4427 89
imp 4428 89
imp 2761 4429
imp 4430 89
imp 4431 89
imp 2760 4432
imp 4433 89
imp 1543 1589
imp 4434 4435
all 4436
imp 2487 1058
= 1183 596
imp 4439 89
imp 2026 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 2510 2041
imp 2035 4446
imp 4447 89
imp 4445 4448
imp 4449 89
imp 4450 89
imp 4438 4451
imp 4452 89
imp 4453 89
imp 1995 4454
imp 4455 89
imp 1834 2464
imp 4456 4457
all 4458
all 4459
imp 2575 1058
imp 1135 2593
all 4462
all 4463
imp 4464 1171
imp 4465 89
imp 4466 89
imp 252 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 1185
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 1195 2933
imp 2616 4481
imp 4482 89
imp 4480 4483
imp 4484 89
imp 4485 89
imp 1131 4486
imp 4487 89
imp 4488 89
imp 4461 4489
imp 4490 89
imp 2542 1090
imp 4491 4492
all 4493
all 4494
all 4495
spec 1255 132 1746
spec 4496 117 4497
spec 4460 17 4498
spec 4437 5 4499
spec 4421 1 4500
mp 1212 4501 1746
mp 1089 4502 1746
mp 1090 4419 4503
intro 4504
intro 4505
gen 4506
intro 4507
gen 4508
gen 4509
gen 4510
gen 4511
mp 1469 4418 4512
intro 4513
mp 1100 1746 1746
mp 1101 4515 1746
intro 4516
mp 1109 1746 1746
intro 4518
intro 4519
mp 1111 1746 4520
intro 4521
dne 4522
mp 1109 4517 4523
intro 4524
mp 1096 1746 1746
intro 4526
intro 4527
mp 1111 1746 4528
intro 4529
dne 4530
mp 1096 4525 4531
intro 4532
mp 1112 1746 1746
intro 4534
intro 4535
mp 1114 1746 4536
intro 4537
dne 4538
mp 1112 4533 4539
intro 4540
mp 1059 1746 1746
intro 4542
intro 4543
mp 1114 1746 4544
intro 4545
dne 4546
mp 1059 4541 4547
intro 4548
mp 1115 1746 1746
intro 4550
intro 4551
mp 1117 1746 4552
intro 4553
dne 4554
mp 1115 4549 4555
intro 4556
mp 1057 1746 1746
intro 4558
intro 4559
mp 1117 1746 4560
intro 4561
dne 4562
mp 1057 4557 4563
intro 4564
mp 1118 4565 1746
intro 4566
intro 4567
intro 4568
gen 4569
gen 4570
gen 4571
gen 4572
mp 1462 4514 4573
intro 4574
intro 4503
gen 4576
intro 4577
gen 4578
gen 4579
gen 4580
gen 4581
mp 1457 4575 4582
intro 4583
imp 1389 89
all 4585
imp 760 1529
all 4587
all 4588
imp 4589 854
imp 4590 89
imp 4591 89
imp 252 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
spec 912 132 1746
spec 4603 5 4604
imp 2765 1529
all 4606
all 4607
imp 4608 2785
imp 4609 89
imp 4610 89
imp 252 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
spec 2753 132 2754
= 3136 132
* 17 596
* 4624 1
= 4625 272
imp 4626 89
all 4627
imp 4628 89
= 4625 3144
imp 4630 89
all 4631
imp 4632 89
* 117 767
* 4634 1
= 4635 153
imp 4636 89
all 4637
imp 4638 89
imp 4639 2553
imp 1101 4640
* 151 1
= 4642 2230
imp 4643 89
all 4644
imp 4645 89
imp 4646 1260
imp 1195 4647
all 4648
spec 1374 5 1746
spec 4649 589 4650
spec 4641 17 4651
= 272 1
spec 49 17 1746
subst 4264 0 5 2096 4654
subst 3145 3136 132 1746 3797
subst 4653 3136 0 4655 4656
mp 1511 1746 4657
intro 4658
mp 2123 4652 4659
= 4635 5
imp 4661 89
all 4662
imp 4663 89
subst 4664 132 3136 4656 1746
mp 4633 4660 4665
mp 2450 1746 4666
intro 4667
= 4625 5
imp 4669 89
all 4670
imp 4671 89
= 4635 17
imp 4673 89
all 4674
imp 4675 89
imp 1260 4664
imp 4676 4677
* 132 800
* 4679 1
= 4680 17
imp 4681 89
all 4682
imp 4683 89
= 4680 5
imp 4685 89
all 4686
imp 4687 89
imp 1260 4688
imp 4684 4689
all 4690
spec 1268 914 1746
spec 4691 1 4692
spec 4678 132 4693
= 174 2769
imp 4695 89
all 4696
imp 4697 89
imp 4698 1529
all 4699
all 4700
s 4679
+ 4702 1
s 866
* 4704 5
s 4705
= 4703 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 4679
= 17 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
imp 4719 89
imp 4701 4720
imp 4721 89
imp 4722 89
imp 252 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
= 639 589
imp 4732 89
all 4733
imp 4734 89
= 3348 596
imp 4736 89
all 4737
imp 4738 89
= 174 2829
imp 4740 89
all 4741
imp 4742 89
imp 4743 1820
all 4744
all 4745
* 272 1136
s 4747
+ 4748 1
s 1404
* 4750 5
s 4751
= 4749 4752
imp 4753 89
all 4754
imp 4755 89
* 1 4752
+ 4757 4747
= 17 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4756 4763
imp 4764 89
imp 4765 89
imp 4746 4766
imp 4767 89
imp 4768 89
imp 252 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 2825 1820
all 4778
all 4779
imp 4780 2845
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
imp 4791 4664
imp 4777 4792
imp 4739 4793
+ 866 1
= 4795 767
imp 4796 89
all 4797
imp 4798 89
= 174 2893
imp 4800 89
all 4801
imp 4802 89
imp 4803 2012
all 4804
all 4805
s 2769
* 4807 5
s 4808
= 639 4809
imp 4810 89
all 4811
imp 4812 89
* 1 4809
+ 4814 132
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4813 4820
imp 4821 89
imp 4822 89
imp 4806 4823
imp 4824 89
imp 4825 89
imp 252 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 2889 2012
all 4835
all 4836
imp 4837 2909
imp 4838 89
imp 4839 89
imp 252 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 1260
imp 4834 4849
imp 4799 4850
all 4851
+ 1404 1
= 4853 117
imp 4854 89
all 4855
imp 4856 89
= 174 3426
imp 4858 89
all 4859
imp 4860 89
imp 4861 2593
all 4862
all 4863
s 2829
* 4865 5
s 4866
= 639 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 132
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
imp 4880 89
imp 4864 4881
imp 4882 89
imp 4883 89
imp 252 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 2648 1260
imp 4892 4893
imp 4857 4894
all 4895
all 4896
imp 2975 1346
imp 4898 89
imp 4899 89
imp 252 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 3096 1260
imp 4908 4909
imp 137 4910
all 4911
all 4912
all 4913
spec 1364 589 1746
spec 4914 376 4915
spec 4897 272 4916
spec 4852 914 4917
spec 4794 1 4918
= 1505 132
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
spec 4007 117 4008
mp 4924 4925 1746
mp 4735 4919 4926
imp 2384 1346
imp 4928 89
imp 4929 89
imp 252 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
* 117 1136
s 4939
+ 4940 1
= 4941 4752
imp 4942 89
all 4943
imp 4944 89
+ 4757 4939
= 17 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
imp 4953 89
imp 4746 4954
imp 4955 89
imp 4956 89
imp 252 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 2439 4965
imp 760 2012
all 4967
all 4968
imp 4969 854
imp 4970 89
imp 4971 89
imp 252 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 870 2012
all 4981
all 4982
* 117 1513
s 4984
+ 4985 1
= 4986 879
imp 4987 89
all 4988
imp 4989 89
+ 884 4984
= 17 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 89
imp 4983 4999
imp 5000 89
imp 5001 89
imp 252 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 4980 5010
all 5011
spec 907 589 1746
spec 5012 117 5013
spec 4966 5 5014
mp 4938 5015 1746
mp 4731 4927 5016
mp 4619 5017 1746
mp 4672 4694 5018
imp 4791 3893
spec 5020 1 1746
mp 4619 5021 1746
mp 445 5019 5022
mp 4629 4668 5023
intro 5024
imp 2439 1544
spec 5026 5 1746
mp 4938 5027 1746
mp 4623 5025 5028
mp 89 1746 5029
intro 5030
gen 5031
mp 4621 4622 5032
intro 5033
dne 5034
mp 89 1746 5035
intro 5036
gen 5037
mp 4586 4605 5038
intro 5039
dne 5040
intro 5041
dne 5042
intro 5043
mp 1438 1746 5044
imp 2395 89
all 5046
spec 2753 17 2754
= 70 272
imp 5049 89
all 5050
imp 5051 89
imp 1260 1106
imp 1643 5053
all 5054
spec 1268 5 1746
spec 5055 1 5056
spec 1266 132 5057
imp 4608 3812
imp 5059 89
imp 5060 89
imp 252 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
= 1798 272
imp 5070 89
all 5071
imp 5072 89
= 3348 2831
imp 5074 89
all 5075
imp 5076 89
+ 2836 272
= 17 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
imp 5085 89
imp 4780 5086
imp 5087 89
imp 5088 89
imp 252 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 2439 1264
imp 5097 5098
imp 5073 5099
= 1990 589
imp 5101 89
all 5102
imp 5103 89
= 639 2895
imp 5105 89
all 5106
imp 5107 89
+ 2900 132
= 17 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
imp 5116 89
imp 4837 5117
imp 5118 89
imp 5119 89
imp 252 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 2765 2012
all 5129
all 5130
imp 5131 2785
imp 5132 89
imp 5133 89
imp 252 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 1260
imp 5128 5143
imp 5104 5144
all 5145
= 2571 117
imp 5147 89
all 5148
imp 5149 89
imp 3422 2593
all 5151
all 5152
= 639 3428
imp 5154 89
all 5155
imp 5156 89
+ 3433 132
= 17 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5157 5163
imp 5164 89
imp 5165 89
imp 5153 5166
imp 5167 89
imp 5168 89
imp 252 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 4893
imp 5150 5178
all 5179
all 5180
spec 4914 272 4915
spec 5181 117 5182
spec 5146 5 5183
spec 5100 1 5184
mp 4923 5185 1746
mp 5069 5186 1746
mp 2395 5187 1746
mp 1260 5058 5188
spec 443 17 1746
spec 5026 1 1746
mp 2395 5191 1746
mp 1184 5190 5192
intro 5193
mp 445 5189 5194
mp 5052 1746 5195
intro 5196
gen 5197
mp 5047 5048 5198
intro 5199
dne 5200
intro 5201
gen 5202
intro 5203
mp 1439 5045 5204
intro 5205
intro 5206
intro 5207
intro 5208
intro 5209
gen 5210
gen 5211
gen 5212
gen 5213
gen 5214
mp 1451 4584 5215
intro 5216
spec 333 1 1746
= 132 198
imp 5219 89
all 5220
spec 203 117 1746
mp 1195 5222 1746
= 153 17
* 153 198
= 5225 225
* 151 198
= 5227 3117
= 151 117
imp 5228 5229
* 1292 198
= 5231 226
= 1292 5
imp 5232 5233
all 5234
spec 234 153 1746
spec 5235 17 5236
spec 5230 1 5237
= 4642 331
* 151 272
= 5240 1
* 132 117
* 5242 5
* 17 132
* 272 132
* 5245 17
= 5246 1
spec 3848 17 3849
subst 5247 151 5244 5248 1746
* 117 132
* 5 5250
= 1 5246
* 5250 5
* 132 272
* 5254 17
= 5255 1
* 117 3132
* 132 3133
= 5258 1
* 5 117
* 5260 132
* 5244 1
* 17 1102
= 5262 5263
* 153 1
* 117 59
= 5265 5266
all 5267
spec 86 5 1746
spec 5268 117 5269
spec 5264 132 5270
* 153 132
= 5240 2857
= 1102 2396
spec 66 117 1746
spec 5274 5 5275
refl 5272
law 5277
subst 5273 153 5260 5276 5278
= 1 5240
* 132 70
= 4642 5281
* 272 5
* 5283 1
* 272 59
= 5284 5285
all 5286
spec 86 117 1746
spec 5287 5 5288
spec 5282 132 5289
subst 5280 5272 5257 5290 5278
subst 5259 5272 5261 5279 5291
subst 5259 5261 5251 5271 5292
* 117 2230
* 132 3130
= 5295 1102
refl 5294
law 5297
subst 5296 2230 3132 3850 5298
* 5254 1
* 132 1196
= 5300 5301
spec 5287 132 5288
spec 5302 5 5303
subst 5256 5294 5257 5299 5304
subst 5256 5257 5251 5293 5305
= 5246 1183
spec 3848 117 3849
refl 5243
law 5309
subst 5307 5242 5250 5308 5310
subst 5247 5253 5251 5306 5311
subst 5252 5243 5251 5312 5310
subst 5241 5261 5251 5271 5279
subst 5241 5251 5243 5313 5314
subst 5241 5243 5244 5249 5315
subst 5239 132 198 1746 5316
mp 5226 5238 5317
mp 5224 1746 5318
intro 5319
gen 5320
mp 5221 5223 5321
intro 5322
dne 5323
mp 1257 5218 5324
intro 5325
mp 335 1746 5326
intro 5327
gen 5328
mp 1369 1746 5329
intro 5330
dne 5331
intro 5332
intro 5333
gen 5334
gen 5335
gen 5336
mp 1375 5217 5337
intro 5338
spec 2753 1 2754
= 3348 1406
imp 5341 89
all 5342
imp 5343 89
+ 1411 272
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 5352 89
imp 1532 5353
imp 5354 89
imp 5355 89
imp 252 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
* 589 117
s 5365
+ 5366 1
= 5367 1406
imp 5368 89
all 5369
imp 5370 89
+ 1411 5365
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5379 89
imp 1532 5380
imp 5381 89
imp 5382 89
imp 252 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
* 596 132
s 5392
+ 5393 1
= 5394 2771
imp 5395 89
all 5396
imp 5397 89
+ 2776 5392
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5398 5404
imp 5405 89
imp 5406 89
imp 2768 5407
imp 5408 89
imp 5409 89
imp 252 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
= 2230 1
imp 2796 5419
imp 5418 5420
= 639 2831
imp 5422 89
all 5423
imp 5424 89
+ 2836 132
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 2828 5434
imp 5435 89
imp 5436 89
imp 252 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 2856 109
imp 5445 5446
all 5447
imp 2637 1232
imp 5449 89
imp 5450 89
imp 252 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 2648 109
imp 5459 5460
all 5461
all 5462
spec 1248 589 1746
spec 5463 132 5464
spec 5448 331 5465
spec 5421 17 5466
imp 588 1820
all 5468
all 5469
= 5394 2068
imp 5471 89
all 5472
imp 5473 89
+ 2073 5392
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5474 5480
imp 5481 89
imp 5482 89
imp 5470 5483
imp 5484 89
imp 5485 89
imp 252 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
+ 1513 596
= 174 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 1820
all 5500
all 5501
* 596 117
s 5503
+ 5504 1
+ 800 272
s 5506
* 5507 5
s 5508
= 5505 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 5503
= 17 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
imp 5522 89
imp 5502 5523
imp 5524 89
imp 5525 89
imp 252 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 1834 5534
+ 1804 589
= 174 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 2012
all 5541
all 5542
* 767 117
s 5544
+ 5545 1
+ 1136 132
s 5547
* 5548 5
s 5549
= 5546 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 5544
= 17 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
imp 5563 89
imp 5543 5564
imp 5565 89
imp 5566 89
imp 252 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 4980 5575
all 5576
= 4795 2771
imp 5578 89
all 5579
imp 5580 89
+ 2776 589
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
imp 5589 89
imp 4608 5590
imp 5591 89
imp 5592 89
imp 252 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 760 2593
all 5602
all 5603
imp 5604 854
imp 5605 89
imp 5606 89
imp 252 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
+ 1996 589
= 174 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 2593
all 5621
all 5622
+ 1513 132
s 5624
* 5625 5
s 5626
= 1294 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 1292
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
imp 5640 89
imp 5623 5641
imp 5642 89
imp 5643 89
imp 252 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5615 5652
all 5653
all 5654
imp 4791 5655
imp 760 2972
all 5657
all 5658
imp 5659 854
imp 5660 89
imp 5661 89
imp 252 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 1288 2972
all 5671
all 5672
imp 5673 1312
imp 5674 89
imp 5675 89
imp 252 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5670 5684
all 5685
all 5686
imp 4980 5687
all 5688
spec 1329 589 1746
spec 5689 272 5690
spec 5656 117 5691
mp 5601 5692 1746
spec 5577 5 5693
spec 5535 1 5694
mp 4600 5695 1746
subst 5494 552 132 1746 5696
mp 5391 5467 5697
mp 5364 5698 1746
= 331 331
= 1102 2230
imp 5701 89
spec 5702 1 1746
refl 331
law 5704
mp 5700 5703 5705
intro 5706
subst 1395 331 17 5699 5707
mp 2313 1746 5708
intro 5709
gen 5710
mp 4602 5340 5711
intro 5712
dne 5713
mp 335 1746 5714
intro 5715
gen 5716
mp 136 1746 5717
intro 5718
dne 5719
intro 5720
intro 5721
intro 5722
gen 5723
gen 5724
gen 5725
gen 5726
gen 5727
mp 1365 5339 5728
intro 5729
imp 870 1075
all 5731
all 5732
imp 5733 973
imp 5734 89
imp 5735 89
imp 252 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
+ 767 866
= 174 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 1075
all 5750
all 5751
+ 589 638
s 5753
* 5754 5
s 5755
= 1294 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 1292
= 17 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
imp 5769 89
imp 5752 5770
imp 5771 89
imp 5772 89
imp 252 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5744 5781
all 5782
imp 1325 5783
all 5784
imp 2688 945
imp 5786 89
imp 5787 89
imp 252 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
+ 596 0
= 174 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 1004
all 5802
all 5803
s 5242
+ 5805 1
+ 272 0
s 5807
* 5808 5
s 5809
= 5806 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 5242
= 17 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5823 89
imp 5804 5824
imp 5825 89
imp 5826 89
imp 252 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5796 5835
all 5836
ind 1325
+ 767 0
= 174 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 1075
all 5844
all 5845
+ 589 0
s 5847
* 5848 5
s 5849
= 742 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 117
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
imp 252 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
= 1 69
= 70 17
imp 2302 957
spec 959 117 1746
spec 5878 1 5879
mp 5796 5880 1746
subst 1659 1 51 5881 2153
spec 53 5 1746
subst 5877 51 1 5882 5883
refl 59
law 5885
subst 5876 59 5 5884 5886
imp 2066 3361
imp 5888 89
imp 5889 89
imp 252 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
+ 17 0
+ 117 0
= 1 5900
add0 17
law 5902
refl 5899
law 5904
subst 5901 5899 17 5903 5905
subst 5898 17 5899 5906 1746
subst 5875 5 59 5887 5907
intro 5908
gen 5909
mp 5837 5838 5910
= 5 2857
imp 5912 89
imp 1389 5913
imp 5914 89
imp 5915 89
all 5916
= 174 1404
imp 5918 89
all 5919
imp 5920 89
imp 5921 1152
all 5922
all 5923
s 640
* 5925 5
s 5926
= 742 5927
imp 5928 89
all 5929
imp 5930 89
* 1 5927
+ 5932 117
= 17 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5931 5938
imp 5939 89
imp 5940 89
imp 5924 5941
imp 5942 89
imp 5943 89
imp 252 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
= 5 3373
imp 5953 89
imp 2395 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5952 5959
imp 870 1529
all 5961
all 5962
imp 5963 973
imp 5964 89
imp 5965 89
imp 252 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
= 5 3454
imp 5975 89
imp 1834 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5974 5981
all 5982
spec 1045 132 1746
spec 5983 5 5984
spec 5960 1 5985
mp 5744 5986 1746
+ 800 1404
= 174 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 1152
all 5993
all 5994
* 589 132
s 5996
+ 5997 1
+ 596 640
s 5999
* 6000 5
s 6001
= 5998 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 5996
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
imp 6015 89
imp 5995 6016
imp 6017 89
imp 6018 89
imp 252 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
+ 1136 2769
= 174 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 1529
all 6033
all 6034
s 5745
* 6036 5
s 6037
= 742 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 117
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
imp 6051 89
imp 6035 6052
imp 6053 89
imp 6054 89
imp 252 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
* 331 272
* 2230 589
= 6065 1
* 117 2857
* 132 914
= 6068 1102
subst 1685 5 2857 1746 2095
refl 6067
law 6071
subst 6069 2857 5 6070 6072
* 1 874
= 1 6068
= 6068 1
* 1035 272
* 3132 1
* 5 1102
= 6078 6079
spec 86 1 1746
spec 85 117 6081
spec 6080 272 6082
= 6065 3373
spec 5274 1 5275
refl 6064
law 6086
subst 6084 331 1035 6085 6087
= 1 6065
* 2230 1
* 132 59
= 6090 6091
spec 5287 1 5288
spec 6092 272 6093
subst 6089 6064 6067 6094 6087
subst 6076 6064 6077 6088 6095
subst 6076 6077 6074 6083 6096
subst 6075 6067 6074 6097 6072
subst 6066 6077 6074 6083 6088
subst 6066 6074 6067 6098 6099
subst 6066 6067 153 6073 6100
imp 588 1529
all 6102
all 6103
* 5392 800
s 6105
+ 6106 1
= 6107 2068
imp 6108 89
all 6109
imp 6110 89
+ 2073 6105
= 17 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6111 6117
imp 6118 89
imp 6119 89
imp 6104 6120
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
s 138
+ 132 173
+ 272 117
s 6134
= 6135 1
+ 17 132
+ 51 6137
+ 272 376
= 1 6139
= 6139 1
+ 51 17
+ 132 6142
+ 51 117
+ 272 6144
= 6145 1
+ 51 138
+ 51 6134
= 6148 309
+ 1 272
= 1124 6150
spec 15 132 1746
spec 6151 17 6152
refl 6147
law 6154
subst 6149 138 6137 6153 6155
+ 272 309
+ 51 1124
= 6157 6158
+ 589 8
+ 5 1505
= 6160 6161
all 6162
spec 34 132 1746
spec 6163 51 6164
spec 6159 17 6165
subst 6146 6147 6138 6156 6166
= 6139 1124
= 376 1
+ 17 51
+ 1 117
= 118 6171
spec 15 17 1746
spec 6172 51 6173
+ 117 51
= 1 6175
= 6175 1
s 5899
s 5900
= 6179 198
refl 6178
law 6181
subst 6180 5899 17 5903 6182
addS 17 0
law 6184
subst 6177 6178 173 6183 6185
refl 6170
law 6187
subst 6176 6170 173 6186 6188
subst 6169 6170 6142 6174 6189
refl 6133
law 6191
subst 6168 173 6142 6190 6192
subst 6141 6143 6138 6167 6193
subst 6140 6133 6138 6194 6192
+ 6137 51
+ 117 272
+ 6197 51
= 6198 1
+ 51 132
+ 17 6200
+ 117 309
+ 51 118
= 6202 6203
+ 132 8
+ 5 133
= 6205 6206
all 6207
spec 34 17 1746
spec 6208 51 6209
spec 6204 132 6210
+ 132 51
+ 17 6212
+ 272 51
+ 117 6214
= 6215 118
spec 6151 51 6152
refl 6213
law 6218
subst 6216 6212 6200 6217 6219
+ 6197 1
+ 117 1124
= 6221 6222
+ 132 5
+ 6224 1
= 6225 6205
all 6226
spec 23 17 1746
spec 6227 132 6228
spec 6223 51 6229
subst 6199 6213 6201 6220 6230
subst 6199 6201 6138 6211 6231
s 6137
= 1 6198
+ 6137 0
s 6235
+ 6197 0
s 6237
= 6238 198
add0 6137
law 6240
refl 6236
law 6242
subst 6239 6235 6137 6241 6243
addS 6137 0
law 6245
subst 6199 6236 6233 6244 6246
refl 6196
law 6248
subst 6234 6196 6233 6247 6249
= 6135 198
refl 6132
law 6252
subst 6251 138 6137 6153 6253
subst 6136 6233 6196 6250 6254
subst 6136 6196 6138 6232 6255
subst 6136 6138 6133 6195 6256
+ 800 596
= 174 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 1152
all 6263
all 6264
+ 596 272
s 6266
* 6267 5
s 6268
= 5367 6269
imp 6270 89
all 6271
imp 6272 89
* 1 6269
+ 6274 5365
= 17 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6273 6280
imp 6281 89
imp 6282 89
imp 6265 6283
imp 6284 89
imp 6285 89
imp 252 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
+ 1136 767
= 174 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 1529
all 6300
all 6301
s 1284
* 6303 5
s 6304
= 742 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 117
= 17 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6318 89
imp 6302 6319
imp 6320 89
imp 6321 89
imp 252 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
s 6295
= 174 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 1529
all 6336
all 6337
* 117 800
s 6339
+ 6340 1
s 6303
* 6342 5
s 6343
= 6341 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 6339
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 6357 89
imp 6338 6358
imp 6359 89
imp 6360 89
imp 252 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6330 6369
imp 870 1820
all 6371
all 6372
= 4941 879
imp 6374 89
all 6375
imp 6376 89
+ 884 4939
= 17 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
imp 6385 89
imp 6373 6386
imp 6387 89
imp 6388 89
imp 252 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 2750 6397
all 6398
spec 907 272 1746
spec 6399 138 6400
spec 6370 331 6401
= 5505 6305
imp 6403 89
all 6404
imp 6405 89
+ 6310 5503
= 17 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6406 6412
imp 6413 89
imp 6414 89
imp 6302 6415
imp 6416 89
imp 6417 89
imp 252 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 2395 6426
spec 6427 1 1746
mp 1389 6428 1746
mp 6294 6402 6429
subst 6131 6132 6133 6257 6430
subst 6063 6064 153 6101 6431
intro 6432
mp 5912 1746 1746
intro 6434
intro 6435
mp 5914 1746 6436
intro 6437
dne 6438
mp 5912 6433 6439
intro 6440
mp 1389 1746 1746
intro 6442
intro 6443
mp 5914 1746 6444
intro 6445
dne 6446
mp 1389 6441 6447
intro 6448
mp 5915 6449 1746
mp 6027 1746 6450
intro 6451
gen 6452
mp 5917 5987 6453
intro 6454
dne 6455
intro 6456
gen 6457
intro 6458
gen 6459
mp 5785 5911 6460
intro 6461
gen 6462
gen 6463
gen 6464
mp 1330 5730 6465
intro 6466
= 6091 17
spec 2334 59 1746
* 272 69
= 6470 1
* 3130 5
= 6472 1
= 6472 64
refl 6090
law 6475
subst 6474 2230 117 1746 6476
subst 6473 331 17 1746 6477
= 1 6472
* 3130 1
* 272 70
= 6480 6481
* 589 5
* 6483 1
* 589 59
= 6484 6485
all 6486
spec 86 132 1746
spec 6487 5 6488
spec 6482 1 6489
subst 6479 6090 6091 6490 6476
subst 6471 6090 17 6478 6491
mp 6468 6469 6492
intro 6493
mp 2336 1746 6494
intro 6495
gen 6496
mp 334 1746 6497
intro 6498
dne 6499
mp 1643 1746 6500
intro 6501
gen 6502
mp 334 1746 6503
intro 6504
dne 6505
intro 6506
intro 6507
gen 6508
gen 6509
gen 6510
mp 1269 6467 6511
intro 6512
imp 1155 1346
imp 6514 89
imp 6515 89
imp 252 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
= 639 1406
imp 6525 89
all 6526
imp 6527 89
+ 1411 132
= 17 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6528 6534
imp 6535 89
imp 6536 89
imp 1532 6537
imp 6538 89
imp 6539 89
imp 252 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 1543 109
imp 6548 6549
imp 2796 109
imp 3823 6551
all 6552
imp 2531 1232
imp 6554 89
imp 6555 89
imp 252 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 2542 109
imp 6564 6565
all 6566
all 6567
spec 1248 272 1746
spec 6568 117 6569
spec 6553 1 6570
spec 6550 5 6571
mp 1182 6572 1746
mp 6524 6573 1746
subst 1544 1 5 6574 1746
intro 6575
mp 1184 1746 1746
intro 6577
intro 6578
mp 1186 1746 6579
intro 6580
dne 6581
mp 1184 6576 6582
intro 6583
mp 1182 1746 1746
intro 6585
intro 6586
mp 1186 1746 6587
intro 6588
dne 6589
mp 1182 6584 6590
intro 6591
mp 1187 6592 1746
mp 4623 1746 6593
intro 6594
gen 6595
mp 1189 1746 6596
intro 6597
dne 6598
intro 6599
mp 1203 1746 1746
intro 6601
intro 6602
mp 1205 1746 6603
intro 6604
dne 6605
mp 1203 6600 6606
intro 6607
mp 1190 1746 1746
intro 6609
intro 6610
mp 1205 1746 6611
intro 6612
dne 6613
mp 1190 6608 6614
intro 6615
mp 1206 1746 1746
intro 6617
intro 6618
mp 1208 1746 6619
intro 6620
dne 6621
mp 1206 6616 6622
intro 6623
mp 1131 1746 1746
intro 6625
intro 6626
mp 1208 1746 6627
intro 6628
dne 6629
mp 1131 6624 6630
intro 6631
mp 1209 1746 1746
intro 6633
intro 6634
mp 1211 1746 6635
intro 6636
dne 6637
mp 1209 6632 6638
intro 6639
mp 1129 1746 1746
intro 6641
intro 6642
mp 1211 1746 6643
intro 6644
dne 6645
mp 1129 6640 6646
intro 6647
mp 1212 6648 1746
intro 6649
intro 6650
gen 6651
gen 6652
gen 6653
gen 6654
gen 6655
mp 1256 6513 6656
intro 6657
imp 5921 1004
all 6659
all 6660
= 639 5927
imp 6662 89
all 6663
imp 6664 89
+ 5932 132
= 17 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
imp 6673 89
imp 6661 6674
imp 6675 89
imp 6676 89
imp 252 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6661 5941
imp 6686 89
imp 6687 89
imp 252 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 109
imp 6685 6697
all 6698
all 6699
imp 1247 6700
all 6701
imp 256 850
all 6703
all 6704
= 639 239
imp 6706 89
all 6707
imp 6708 89
+ 244 132
= 17 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
imp 6717 89
imp 6705 6718
imp 6719 89
imp 6720 89
imp 252 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6705 945
imp 6730 89
imp 6731 89
imp 252 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 109
imp 6729 6741
all 6742
all 6743
ind 1247
imp 5796 957
spec 959 17 1746
spec 6746 1 6747
mp 6740 6748 1746
subst 1659 1 51 6749 2153
spec 6746 5 6747
mp 6729 6751 1746
subst 1621 51 1 6750 6752
intro 6753
intro 6754
gen 6755
gen 6756
mp 6744 6745 6757
imp 1333 1171
imp 6759 89
imp 6760 89
imp 252 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
= 17 2396
imp 6770 89
imp 6769 6771
imp 6772 89
imp 6773 89
all 6774
imp 4698 1075
all 6776
all 6777
= 742 4706
imp 6779 89
all 6780
imp 6781 89
+ 4711 117
= 17 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 6790 89
imp 6778 6791
imp 6792 89
imp 6793 89
imp 252 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 1431 5913
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6802 6807
imp 870 1152
all 6809
all 6810
imp 6811 973
imp 6812 89
imp 6813 89
imp 252 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 1588 5954
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6822 6827
all 6828
spec 1045 117 1746
spec 6829 17 6830
spec 6808 5 6831
mp 6685 6832 1746
= 17 2857
imp 6834 89
imp 1431 6835
imp 6836 89
imp 6837 89
all 6838
= 639 4706
imp 6840 89
all 6841
imp 6842 89
+ 4711 132
= 17 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6843 6849
imp 6850 89
imp 6851 89
imp 6778 6852
imp 6853 89
imp 6854 89
imp 252 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 4743 1152
all 6864
all 6865
= 742 4752
imp 6867 89
all 6868
imp 6869 89
+ 4757 117
= 17 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6870 6876
imp 6877 89
imp 6878 89
imp 6866 6879
imp 6880 89
imp 6881 89
imp 252 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 4619 5954
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6890 6895
spec 5983 117 5984
spec 6896 5 6897
mp 6863 6898 1746
= 117 17
* 17 589
= 6901 1
mp 6834 1746 1746
intro 6903
intro 6904
mp 6836 1746 6905
intro 6906
dne 6907
refl 17
law 6909
subst 1791 17 2857 6908 6910
= 6901 3373
imp 1403 6537
imp 6913 89
imp 6914 89
imp 252 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
= 3348 2771
imp 6924 89
all 6925
imp 6926 89
+ 2776 272
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
imp 6935 89
imp 4608 6936
imp 6937 89
imp 6938 89
imp 252 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 4619 1621
imp 6947 6948
imp 4780 5434
imp 6950 89
imp 6951 89
imp 252 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 4791 109
imp 6960 6961
all 6962
spec 6963 5 1746
spec 6949 1 6964
= 117 273
imp 6966 89
imp 6923 6967
mp 6923 1746 1746
intro 6969
intro 6970
mp 6968 1746 6971
intro 6972
dne 6973
mp 6923 6965 6974
mp 1431 1746 1746
intro 6976
intro 6977
mp 6836 1746 6978
intro 6979
dne 6980
mp 1431 6975 6981
refl 273
law 6983
subst 6912 5 1 6982 6984
subst 6902 2857 17 6911 6985
mp 6966 1746 1746
intro 6987
intro 6988
mp 6968 1746 6989
intro 6990
dne 6991
subst 3885 273 17 6986 6992
mp 6900 1746 6993
intro 6994
gen 6995
mp 6839 6899 6996
intro 6997
dne 6998
mp 37 1746 6999
intro 7000
gen 7001
mp 6775 6833 7002
intro 7003
dne 7004
intro 7005
intro 7006
gen 7007
gen 7008
intro 7009
gen 7010
mp 6702 6758 7011
gen 7012
mp 1249 6658 7013
intro 7014
imp 1182 322
imp 4600 322
all 7017
= 309 272
imp 7019 89
all 7020
imp 7021 89
spec 1050 132 1746
= 0 132
imp 7024 89
= 2 272
imp 7026 89
all 7027
imp 7028 89
spec 2241 132 2242
spec 102 132 1746
mp 7029 7030 7031
subst 196 0 132 1746 2247
mp 1511 1746 7033
intro 7034
mp 7025 7032 7035
mp 7022 7023 7036
spec 7018 17 7037
spec 7016 1 7038
mp 1089 7039 1746
mp 322 1746 7040
intro 7041
imp 2364 957
spec 959 132 1746
spec 7043 1 7044
imp 588 1152
all 7046
all 7047
= 639 2068
imp 7049 89
all 7050
imp 7051 89
+ 2073 132
= 17 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7052 7058
imp 7059 89
imp 7060 89
imp 7048 7061
imp 7062 89
imp 7063 89
imp 252 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 1543 1590
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 1603
imp 7078 89
imp 7079 89
imp 1512 7080
imp 7081 89
imp 7082 89
imp 1510 7083
imp 7084 89
imp 7085 1510
imp 2481 1803
all 7087
imp 2542 1091
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 1101 2554
imp 2035 7094
imp 7095 89
imp 7093 7096
imp 7097 89
imp 7098 89
imp 1059 7099
imp 7100 89
imp 7101 89
imp 2527 7102
imp 7103 89
imp 7104 2527
all 7105
all 7106
spec 1122 132 1746
spec 7107 117 7108
spec 7088 17 7109
spec 7086 5 7110
mp 1212 7111 1746
= 1 272
refl 132
law 7114
subst 7113 132 0 1746 7115
spec 102 51 1746
subst 1702 0 132 7116 7117
mp 1128 7112 7118
subst 7072 17 0 7119 1746
mp 2302 7045 7120
subst 1659 1 51 7121 2153
spec 313 0 1746
subst 322 51 1 7122 7123
mp 322 1746 7124
intro 7125
mp 1555 7042 7126
intro 7127
dne 7128
intro 7129
intro 7130
gen 7131
gen 7132
gen 7133
gen 7134
gen 7135
mp 1219 7015 7136
intro 7137
mp 1055 1746 1746
intro 7139
mp 1109 7140 4523
intro 7141
mp 1096 7142 4531
intro 7143
mp 1112 7144 4539
intro 7145
mp 1059 7146 4547
intro 7147
mp 1115 7148 4555
intro 7149
mp 1057 7150 4563
intro 7151
mp 1118 7152 1746
intro 7153
intro 7154
gen 7155
gen 7156
gen 7157
gen 7158
mp 1123 7138 7159
intro 7160
imp 984 322
all 7162
imp 1048 7163
all 7164
imp 956 322
all 7166
ind 1048
imp 6740 957
spec 959 5 1746
spec 7169 1 7170
mp 956 7171 1746
subst 1659 1 51 7172 2153
spec 97 51 1746
subst 322 51 1 7173 7174
intro 7175
gen 7176
mp 7167 7168 7177
= 5 2396
imp 7179 89
imp 6769 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 6696 7185
imp 5917 89
imp 5744 7187
all 7188
spec 1045 17 1746
spec 7189 5 7190
spec 7186 1 7191
mp 984 7192 1746
mp 1036 1746 1746
intro 7194
intro 7195
mp 1038 1746 7196
intro 7197
dne 7198
subst 1685 5 1035 7199 2095
spec 329 1 1746
spec 328 117 7201
imp 6769 322
spec 7203 1 1746
mp 1034 1746 1746
intro 7205
intro 7206
mp 1038 1746 7207
intro 7208
dne 7209
mp 1034 7204 7210
mp 322 7202 7211
mp 437 7212 1746
subst 322 1035 5 7200 7213
mp 318 1746 7214
intro 7215
gen 7216
mp 1041 7193 7217
intro 7218
dne 7219
intro 7220
gen 7221
intro 7222
gen 7223
mp 7165 7178 7224
intro 7225
gen 7226
mp 1051 7161 7227
intro 7228
imp 6775 89
= 117 2857
imp 7231 89
imp 1431 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
* 640 17
s 7238
= 7 7239
imp 7240 89
all 7241
imp 7242 89
* 1 7239
+ 7244 5
= 117 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7243 7250
imp 7251 89
imp 7252 89
all 7253
= 272 264
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 262 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
all 7264
spec 413 5 1746
spec 7265 1 7266
spec 411 117 7267
= 132 3373
imp 7269 89
imp 4619 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
spec 7273 1 1746
= 132 245
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 243 7281
imp 7282 89
= 589 264
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 262 7288
imp 7289 89
= 589 1067
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 1066 7295
imp 7296 89
imp 7290 7297
imp 1135 7298
all 7299
all 7300
= 174 1157
imp 7302 89
all 7303
imp 7304 89
+ 1162 17
= 132 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7313 89
imp 7301 7314
imp 7315 89
imp 7316 89
imp 7283 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
spec 1429 17 1746
s 2700
= 237 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 51
= 117 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
* 276 132
s 7338
= 991 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 989
= 272 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 824 7352
imp 988 7353
all 7354
all 7355
imp 7356 7253
imp 7357 89
imp 7358 89
imp 7337 7359
imp 7360 89
spec 7320 5 1746
mp 7337 1746 1746
= 742 2769
imp 7364 89
all 7365
imp 7366 89
= 7 461
imp 7368 89
all 7369
imp 7370 89
* 1 461
+ 7372 5
= 589 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
s 376
* 7381 272
s 7382
= 1062 7383
imp 7384 89
all 7385
imp 7386 89
* 1 7383
+ 7388 1060
= 589 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7387 7394
imp 7395 89
imp 7380 7396
imp 7367 7397
* 276 589
s 7399
= 1139 7400
imp 7401 89
all 7402
imp 7403 89
* 1 7400
+ 7405 1137
= 596 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 7404 7411
imp 7412 89
imp 605 7413
imp 4743 7414
all 7415
spec 7416 5 1746
spec 7398 1 7417
= 1798 1404
imp 7419 89
all 7420
imp 7421 89
= 742 767
imp 7423 89
all 7424
imp 7425 89
= 1990 5
imp 7427 89
all 7428
imp 7429 89
= 742 5
imp 7431 89
all 7432
imp 7433 89
imp 7430 7434
imp 7426 7435
= 639 17
imp 7437 89
all 7438
imp 7439 89
= 639 5
imp 7441 89
all 7442
imp 7443 89
imp 113 7444
imp 7440 7445
all 7446
spec 130 6 1746
spec 7447 589 7448
spec 7436 866 7449
mp 988 7450 1746
spec 107 589 1746
mp 7422 7451 7452
mp 5921 7418 7453
mp 824 7454 1746
intro 7455
intro 7456
gen 7457
gen 7458
mp 7356 1746 7459
mp 7252 7460 1746
intro 7461
mp 7358 7363 7462
intro 7463
mp 7361 7362 7464
intro 7465
mp 7322 7323 7466
intro 7467
mp 1431 1746 7468
* 5925 17
s 7470
= 916 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 914
= 117 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
= 639 7471
imp 7485 89
all 7486
imp 7487 89
+ 7476 132
= 117 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7488 7494
imp 7495 89
* 4704 117
s 7497
= 3348 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 272
= 132 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
= 7 7498
imp 7512 89
all 7513
imp 7514 89
+ 7503 5
= 132 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7515 7521
imp 7522 89
imp 7523 3885
imp 7511 7524
* 4750 132
s 7526
= 174 7527
imp 7528 89
all 7529
imp 7530 89
* 1 7527
+ 7532 17
= 272 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
= 7 7527
imp 7541 89
all 7542
imp 7543 89
+ 7532 5
= 272 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7544 7550
imp 7551 89
imp 7552 109
imp 7540 7553
all 7554
= 174 461
imp 7556 89
all 7557
imp 7558 89
+ 7372 17
= 589 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7559 7565
imp 7566 89
imp 7380 109
imp 7567 7568
all 7569
all 7570
= 596 539
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 537 7576
imp 7577 89
= 596 694
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 693 7583
imp 7584 89
imp 7585 109
imp 7578 7586
all 7587
all 7588
all 7589
spec 707 17 1746
spec 7590 5 7591
spec 7571 638 7592
spec 7555 117 7593
spec 7525 2857 7594
mp 7496 7595 1746
= 3348 640
imp 7597 89
all 7598
imp 7599 89
= 4795 866
imp 7601 89
all 7602
imp 7603 89
* 866 117
s 7605
= 7 7606
imp 7607 89
all 7608
imp 7609 89
* 1 7606
+ 7611 5
= 132 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7610 7617
imp 7618 89
= 837 7498
imp 7620 89
all 7621
imp 7622 89
+ 7503 835
= 132 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
imp 7619 7631
imp 7604 7632
imp 5921 7353
all 7634
spec 7635 132 1746
spec 7633 1 7636
spec 97 638 1746
mp 7600 7637 7638
mp 7252 7639 1746
mp 7484 7596 7640
mp 7231 7469 7641
intro 7642
mp 7234 7276 7643
intro 7644
mp 7275 1746 7645
intro 7646
gen 7647
mp 7254 7268 7648
intro 7649
dne 7650
intro 7651
mp 972 1746 1746
intro 7653
intro 7654
mp 974 1746 7655
intro 7656
dne 7657
mp 972 7652 7658
intro 7659
mp 873 1746 1746
intro 7661
intro 7662
mp 974 1746 7663
intro 7664
dne 7665
mp 873 7660 7666
intro 7667
mp 975 1746 1746
intro 7669
intro 7670
mp 977 1746 7671
intro 7672
dne 7673
mp 975 7668 7674
intro 7675
mp 252 1746 1746
intro 7677
intro 7678
mp 977 1746 7679
intro 7680
dne 7681
mp 252 7676 7682
intro 7683
mp 978 7684 1746
mp 7237 1746 7685
intro 7686
gen 7687
mp 980 1746 7688
intro 7689
dne 7690
mp 7230 1746 7691
intro 7692
gen 7693
mp 983 1746 7694
intro 7695
dne 7696
intro 7697
gen 7698
gen 7699
gen 7700
mp 1046 7229 7701
intro 7702
= 5 51
= 17 51
= 639 7324
imp 7706 89
all 7707
imp 7708 89
+ 7329 132
= 117 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 7709 7715
imp 7716 89
= 7 7324
imp 7718 89
all 7719
imp 7720 89
+ 7329 5
= 117 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7721 7727
imp 7728 89
imp 7729 2420
imp 7717 7730
* 51 117
s 7732
= 174 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 17
= 132 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
= 7 7733
imp 7747 89
all 7748
imp 7749 89
+ 7738 5
= 132 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7750 7756
imp 7757 89
imp 7758 109
imp 7746 7759
all 7760
= 589 539
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 537 7766
imp 7767 89
= 589 694
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 693 7773
imp 7774 89
imp 7775 109
imp 7768 7776
all 7777
all 7778
all 7779
spec 707 5 1746
spec 7780 1 7781
spec 705 0 7782
spec 7761 17 7783
spec 7731 51 7784
mp 944 7785 1746
mp 252 7786 1746
intro 7787
mp 944 1746 1746
intro 7789
intro 7790
mp 946 1746 7791
intro 7792
dne 7793
mp 944 7788 7794
intro 7795
mp 932 1746 1746
intro 7797
intro 7798
mp 946 1746 7799
intro 7800
dne 7801
mp 932 7796 7802
intro 7803
mp 947 1746 1746
intro 7805
intro 7806
mp 949 1746 7807
intro 7808
dne 7809
mp 947 7804 7810
intro 7811
mp 949 1746 7679
intro 7813
dne 7814
mp 252 7812 7815
intro 7816
mp 950 7817 1746
mp 7705 1746 7818
intro 7819
gen 7820
mp 952 1746 7821
intro 7822
dne 7823
mp 7704 1746 7824
intro 7825
gen 7826
mp 955 1746 7827
intro 7828
dne 7829
intro 7830
gen 7831
gen 7832
mp 960 7703 7833
intro 7834
imp 984 89
all 7836
imp 7837 89
imp 911 7838
all 7839
imp 956 89
all 7841
imp 7842 89
ind 911
spec 7841 51 1746
spec 307 1 1746
mp 307 7845 7846
intro 7847
mp 7843 7844 7848
imp 6696 89
all 7850
imp 7851 89
spec 7850 1183 1746
* 117 589
s 7854
+ 7855 1
= 7856 5927
imp 7857 89
all 7858
imp 7859 89
+ 5932 7854
= 17 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7860 7866
imp 7867 89
imp 7868 89
imp 6661 7869
imp 7870 89
imp 7871 89
imp 252 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 1034 7880
* 117 596
s 7882
+ 7883 1
= 7884 879
imp 7885 89
all 7886
imp 7887 89
+ 884 7882
= 17 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7888 7894
imp 7895 89
imp 7896 89
imp 5733 7897
imp 7898 89
imp 7899 89
imp 252 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 1283 7908
all 7909
spec 907 17 1746
spec 7910 5 7911
spec 7881 1 7912
mp 865 7913 1746
mp 904 7853 7914
intro 7915
mp 7852 1746 7916
intro 7917
gen 7918
mp 910 1746 7919
intro 7920
dne 7921
intro 7922
gen 7923
mp 7840 7849 7924
gen 7925
mp 913 7835 7926
intro 7927
* 132 589
s 7929
+ 7930 1
= 7931 5927
imp 7932 89
all 7933
imp 7934 89
+ 5932 7929
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
imp 7943 89
imp 6661 7944
imp 7945 89
imp 7946 89
imp 252 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
* 272 596
s 7956
+ 7957 1
= 7958 4706
imp 7959 89
all 7960
imp 7961 89
+ 4711 7956
= 17 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7962 7968
imp 7969 89
imp 7970 89
imp 6778 7971
imp 7972 89
imp 7973 89
imp 252 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
= 7 458
imp 7983 89
all 7984
imp 7985 89
* 1 458
+ 7987 5
= 589 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7986 7993
imp 7994 89
imp 7995 271
imp 4698 7996
all 7997
all 7998
imp 7999 89
imp 7970 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 605 271
imp 4743 8008
all 8009
all 8010
imp 8011 89
imp 6878 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
= 800 769
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 766 8025
imp 8026 89
imp 8027 271
imp 760 8028
all 8029
all 8030
imp 8031 89
imp 756 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
all 8040
all 8041
spec 792 5 1746
spec 8042 1 8043
spec 790 376 8044
spec 8020 5244 8045
* 589 767
s 8047
+ 8048 1
= 8049 4752
imp 8050 89
all 8051
imp 8052 89
+ 4757 8047
= 17 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
imp 8061 89
imp 6866 8062
imp 8063 89
imp 8064 89
imp 252 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 4803 1529
all 8074
all 8075
* 596 800
s 8077
+ 8078 1
= 8079 4809
imp 8080 89
all 8081
imp 8082 89
+ 4814 8077
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
imp 8076 8092
imp 8093 89
imp 8094 89
imp 252 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
= 117 245
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 243 8108
imp 8109 89
= 272 1144
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 1143 8115
imp 8116 89
imp 7261 8117
imp 4743 8118
all 8119
all 8120
= 117 8054
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8053 8126
imp 8127 89
imp 8128 89
imp 8121 8129
imp 8130 89
imp 8131 89
imp 8110 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
spec 8101 5 1746
spec 8135 1 1746
= 237 7733
imp 8140 89
all 8141
imp 8142 89
+ 7738 51
= 132 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
= 309 866
imp 8152 89
all 8153
imp 8154 89
= 309 1404
imp 8156 89
all 8157
imp 8158 89
* 51 132
s 8160
= 7 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 5
= 272 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
imp 8174 7729
imp 8159 8175
spec 7998 0 1746
spec 8176 51 8177
spec 313 272 1746
mp 8155 8178 8179
mp 8151 8180 1746
mp 252 1746 8181
= 5 596
imp 8183 89
* 276 272
s 8185
= 1062 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 1060
= 589 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
+ 276 1
= 8200 2769
imp 8201 89
all 8202
imp 8203 89
+ 7381 1
= 8205 2829
imp 8206 89
all 8207
imp 8208 89
* 7381 589
s 8210
= 7 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 5
= 596 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
* 7381 132
s 8225
= 7 8226
imp 8227 89
all 8228
imp 8229 89
* 1 8226
+ 8231 5
= 272 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8230 8237
imp 8238 89
imp 8224 8239
imp 8209 8240
* 1 767
imp 776 7995
imp 4803 8243
all 8244
spec 8245 6 1746
spec 8241 8242 8246
= 8205 6
imp 8248 89
all 8249
imp 8250 89
imp 7434 8251
spec 180 6 1746
spec 8252 596 8253
mp 1135 8254 1746
mp 8204 8247 8255
= 742 800
imp 8257 89
all 8258
imp 8259 89
* 376 589
s 8261
= 7 8262
imp 8263 89
all 8264
imp 8265 89
* 1 8262
+ 8267 5
= 596 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8266 8273
imp 8274 89
= 1139 8211
imp 8276 89
all 8277
imp 8278 89
+ 8216 1137
= 596 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8279 8285
imp 8286 89
imp 8275 8287
imp 8260 8288
* 276 596
s 8290
= 1516 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 1514
= 767 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
imp 776 8304
imp 2765 8305
all 8306
spec 8307 5 1746
spec 8289 1 8308
mp 1135 8309 1746
all 8245
imp 4861 810
all 8312
all 8313
= 742 2829
imp 8315 89
all 8316
imp 8317 89
imp 701 8275
imp 8318 8319
imp 8314 8320
= 174 3515
imp 8322 89
all 8323
imp 8324 89
* 173 800
s 8326
= 7 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 5
= 1136 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
imp 8340 776
imp 8325 8341
all 8342
all 8343
imp 7995 776
imp 4803 8345
imp 8344 8346
all 8347
* 173 1136
s 8349
= 7 8350
imp 8351 89
all 8352
imp 8353 89
* 1 8350
+ 8355 5
= 1513 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8354 8361
imp 8362 89
imp 8363 809
imp 588 8364
all 8365
all 8366
imp 605 809
imp 817 8368
imp 8367 8369
all 8370
all 8371
* 173 1513
s 8373
= 7 8374
imp 8375 89
all 8376
imp 8377 89
* 1 8374
+ 8379 5
= 1804 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8378 8385
imp 8386 89
= 1136 598
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 595 8392
imp 8393 89
imp 8387 8394
imp 588 8395
all 8396
all 8397
= 767 720
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 718 8403
imp 8404 89
imp 8405 8340
imp 817 8406
imp 8398 8407
all 8408
all 8409
all 8410
* 173 1804
s 8412
= 7 8413
imp 8414 89
all 8415
imp 8416 89
* 1 8413
+ 8418 5
= 1996 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8417 8424
imp 8425 89
imp 8426 605
imp 588 8427
all 8428
all 8429
imp 824 8363
imp 817 8431
imp 8430 8432
all 8433
all 8434
all 8435
all 8436
= 2577 802
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 799 8442
imp 8443 89
imp 8444 605
imp 588 8445
all 8446
all 8447
= 1804 598
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 595 8453
imp 8454 89
imp 824 8455
imp 817 8456
imp 8448 8457
all 8458
all 8459
all 8460
all 8461
all 8462
spec 833 272 1746
spec 8463 132 8464
spec 8437 117 8465
spec 8411 17 8466
spec 8372 1404 8467
spec 8348 5 8468
spec 8321 1 8469
mp 8311 8470 1746
mp 4698 8471 1746
mp 271 8472 1746
mp 7995 8310 8473
mp 8199 8256 8474
intro 8475
= 25 767
imp 8477 89
all 8478
imp 8479 89
imp 1621 89
imp 8481 7434
imp 126 8482
spec 215 5 1746
spec 8483 596 8484
= 742 6
imp 8486 89
all 8487
imp 8488 89
imp 8489 126
spec 345 5 1746
spec 8490 596 8491
mp 4698 8492 1746
mp 8480 8485 8493
mp 8184 8494 1746
mp 1135 8476 8495
mp 1074 1746 8496
intro 8497
* 17 1136
s 8499
+ 8500 1
s 6
* 8502 132
s 8503
= 8501 8504
imp 8505 89
all 8506
imp 8507 89
* 1 8504
+ 8509 8499
= 272 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
subst 1685 5 596 1746 2095
* 4865 132
s 8519
= 1139 8520
imp 8521 89
all 8522
imp 8523 89
* 1 8520
+ 8525 1137
= 272 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8524 8531
imp 8532 89
* 2769 117
s 8534
= 7 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 5
= 132 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
= 4853 8535
imp 8549 89
all 8550
imp 8551 89
+ 8540 596
= 132 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
+ 2769 1
* 2829 132
s 8562
= 8561 8563
imp 8564 89
all 8565
imp 8566 89
* 1 8563
+ 8568 767
= 272 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
= 7 8563
imp 8577 89
all 8578
imp 8579 89
+ 8568 5
= 272 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 3135
imp 8576 8589
* 2893 272
s 8591
= 174 8592
imp 8593 89
all 8594
imp 8595 89
* 1 8592
+ 8597 17
= 589 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8596 8603
imp 8604 89
= 7 8592
imp 8606 89
all 8607
imp 8608 89
+ 8597 5
= 589 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 109
imp 8605 8618
all 8619
= 174 8262
imp 8621 89
all 8622
imp 8623 89
+ 8267 17
= 596 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8275 109
imp 8632 8633
all 8634
all 8635
= 767 539
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 537 8641
imp 8642 89
= 767 694
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 693 8648
imp 8649 89
imp 8650 109
imp 8643 8651
all 8652
all 8653
all 8654
spec 707 117 1746
spec 8655 17 8656
spec 8636 596 8657
spec 8620 589 8658
spec 8590 1 8659
* 2769 272
s 8661
= 4853 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 596
= 589 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
= 8561 2769
imp 8676 89
all 8677
imp 8678 89
+ 2829 1
= 8680 2829
imp 8681 89
all 8682
imp 8683 89
* 2829 589
s 8685
= 7 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 5
= 596 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
imp 8699 8588
imp 8684 8700
spec 8245 596 1746
spec 8701 589 8702
spec 97 1404 1746
mp 8679 8703 8704
mp 8675 8705 1746
mp 8560 8660 8706
= 174 502
imp 8708 89
all 8709
imp 8710 89
* 1 502
+ 8712 17
= 272 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8711 8718
imp 8719 89
subst 8720 5 596 1746 1746
mp 8548 8707 8721
subst 8533 589 1 8722 1746
subst 8517 596 5 8518 8723
mp 1074 1746 8724
intro 8725
mp 8184 8498 8726
intro 8727
dne 8728
intro 8729
intro 8730
gen 8731
gen 8732
mp 6778 1746 8733
mp 7970 8734 1746
intro 8735
mp 7973 8182 8736
intro 8737
mp 7976 8139 8738
intro 8739
mp 8137 8138 8740
intro 8741
intro 8742
mp 7999 1746 1746
intro 8744
intro 8745
mp 8001 1746 8746
intro 8747
dne 8748
mp 7999 8743 8749
intro 8750
mp 7970 1746 1746
intro 8752
intro 8753
mp 8001 1746 8754
intro 8755
dne 8756
mp 7970 8751 8757
intro 8758
mp 8002 8759 1746
mp 8103 1746 8760
intro 8761
gen 8762
mp 8004 1746 8763
intro 8764
dne 8765
mp 8073 1746 8766
intro 8767
gen 8768
mp 8007 8046 8769
intro 8770
dne 8771
intro 8772
mp 756 1746 1746
intro 8774
intro 8775
mp 855 1746 8776
intro 8777
dne 8778
mp 756 8773 8779
intro 8780
mp 853 1746 1746
intro 8782
intro 8783
mp 855 1746 8784
intro 8785
dne 8786
mp 853 8781 8787
intro 8788
mp 856 1746 1746
intro 8790
intro 8791
mp 858 1746 8792
intro 8793
dne 8794
mp 856 8789 8795
intro 8796
mp 858 1746 7679
intro 8798
dne 8799
mp 252 8797 8800
intro 8801
mp 859 8802 1746
mp 7982 1746 8803
intro 8804
gen 8805
mp 861 1746 8806
intro 8807
dne 8808
mp 7955 1746 8809
intro 8810
gen 8811
mp 864 1746 8812
intro 8813
dne 8814
intro 8815
gen 8816
gen 8817
gen 8818
mp 908 7928 8819
intro 8820
* 376 596
s 8822
= 7 8823
imp 8824 89
all 8825
imp 8826 89
* 1 8823
+ 8828 5
= 767 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8827 8834
imp 8835 89
imp 8836 89
all 8837
imp 809 89
all 8839
imp 8840 89
= 1136 264
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 262 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
all 8851
spec 413 589 1746
spec 8852 272 8853
spec 8841 5 8854
= 174 8823
imp 8856 89
all 8857
imp 8858 89
+ 8828 17
= 767 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8859 8865
imp 8866 89
* 638 767
s 8868
= 7 8869
imp 8870 89
all 8871
imp 8872 89
* 1 8869
+ 8874 5
= 800 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8873 8880
imp 8881 89
* 638 589
s 8883
= 174 8884
imp 8885 89
all 8886
imp 8887 89
* 1 8884
+ 8889 17
= 596 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8888 8895
imp 8896 89
= 7 8884
imp 8898 89
all 8899
imp 8900 89
+ 8889 5
= 596 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8901 8907
imp 8908 89
imp 8909 109
imp 8897 8910
* 640 596
s 8912
= 174 8913
imp 8914 89
all 8915
imp 8916 89
* 1 8913
+ 8918 17
= 767 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8917 8924
imp 8925 89
= 7 8913
imp 8927 89
all 8928
imp 8929 89
+ 8918 5
= 767 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8930 8936
imp 8937 89
imp 8938 109
imp 8926 8939
all 8940
* 376 767
s 8942
= 174 8943
imp 8944 89
all 8945
imp 8946 89
* 1 8943
+ 8948 17
= 800 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8947 8954
imp 8955 89
= 7 8943
imp 8957 89
all 8958
imp 8959 89
+ 8948 5
= 800 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8960 8966
imp 8967 89
imp 8968 109
imp 8956 8969
all 8970
all 8971
= 1136 539
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 537 8977
imp 8978 89
= 1136 694
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 693 8984
imp 8985 89
imp 8986 109
imp 8979 8987
all 8988
all 8989
all 8990
spec 707 272 1746
spec 8991 132 8992
spec 8972 17 8993
spec 8941 1 8994
spec 8911 5 8995
= 742 132
imp 8997 89
all 8998
imp 8999 89
= 639 272
imp 9001 89
all 9002
imp 9003 89
imp 8882 8909
imp 9004 9005
imp 760 8341
all 9007
spec 9008 17 1746
spec 9006 1 9009
mp 9000 9010 1746
mp 8836 9011 1746
mp 7380 8996 9012
mp 7567 9013 1746
subst 8882 1 5 9014 1746
mp 8867 1746 9015
intro 9016
gen 9017
mp 8838 8855 9018
intro 9019
dne 9020
intro 9021
intro 9022
intro 9023
gen 9024
gen 9025
gen 9026
gen 9027
gen 9028
gen 9029
gen 9030
mp 834 8821 9031
intro 9032
imp 441 361
imp 322 9034
all 9035
+ 272 17
+ 9037 1
= 9038 5
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9036 9043
imp 9044 89
imp 9045 89
imp 322 9046
imp 9047 89
imp 9048 89
all 9049
+ 589 117
+ 9051 1
= 9052 5
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 364 9057
imp 9058 89
imp 9059 89
imp 322 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
spec 374 118 1746
spec 9065 5 9066
imp 809 271
imp 988 9068
all 9069
all 9070
imp 9071 89
imp 1231 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 776 727
imp 760 9081
all 9082
all 9083
imp 9084 89
all 9085
imp 3884 361
imp 322 9087
all 9088
= 1505 5
imp 9090 89
all 9091
imp 9092 89
imp 809 727
imp 988 9094
all 9095
all 9096
imp 9097 89
all 9098
imp 9099 89
imp 9093 9100
imp 9089 9101
imp 322 9102
imp 8340 727
imp 588 9104
all 9105
all 9106
imp 9107 89
all 9108
imp 9109 89
imp 4001 9110
imp 364 9111
imp 322 9112
all 9113
= 1513 598
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 595 9119
imp 9120 89
imp 9121 727
imp 588 9122
all 9123
all 9124
imp 9125 89
all 9126
imp 9127 89
imp 7430 9128
imp 364 9129
imp 322 9130
all 9131
all 9132
spec 740 132 1746
spec 9133 117 9134
spec 9114 17 9135
spec 9103 1 9136
mp 322 9137 1746
mp 9036 9138 1746
= 1124 9037
imp 9140 89
all 9141
imp 9142 89
= 1505 9051
imp 9144 89
all 9145
imp 9146 89
imp 9056 9093
imp 9147 9148
imp 113 4001
imp 3951 9150
all 9151
spec 130 132 1746
spec 9152 6224 9153
spec 9149 1 9154
= 6224 6224
spec 9141 5 1746
refl 6224
law 9158
mp 9156 9157 9159
intro 9160
mp 9143 9155 9161
mp 9042 9162 1746
mp 2223 9139 9163
= 3348 1157
imp 9165 89
all 9166
imp 9167 89
+ 1162 272
= 17 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9168 9174
imp 9175 89
imp 8340 271
imp 1135 9177
all 9178
all 9179
imp 9180 89
imp 9176 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
* 640 117
s 9190
= 639 9191
imp 9192 89
all 9193
imp 9194 89
* 1 9191
+ 9196 132
= 5 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9195 9202
imp 9203 89
= 132 7988
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 7986 9209
imp 9210 89
= 117 7988
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 7986 9216
imp 9217 89
imp 9211 9218
imp 988 9219
all 9220
all 9221
imp 9222 89
imp 9204 9223
imp 9224 89
imp 9225 89
all 9226
imp 3884 493
imp 322 9228
all 9229
= 8 589
imp 9231 89
all 9232
imp 9233 89
imp 9234 574
imp 322 9235
all 9236
* 866 132
s 9238
= 174 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 17
= 5 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
= 272 598
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 595 9257
imp 9258 89
imp 9259 612
imp 1135 9260
all 9261
all 9262
imp 9263 89
imp 9252 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 357 9269
imp 9237 9270
imp 570 9271
imp 357 445
imp 322 9273
all 9274
= 5 7560
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 7559 9280
imp 9281 89
= 589 769
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 766 9287
imp 9288 89
= 117 769
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 766 9294
imp 9295 89
imp 9289 9296
imp 588 9297
all 9298
all 9299
imp 9300 89
imp 9282 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 441 9306
imp 9275 9307
imp 437 9308
all 9309
spec 628 1 1746
spec 627 5 9311
spec 9310 117 9312
spec 9272 17 9313
mp 318 9314 1746
mp 9230 9315 1746
= 9052 17
imp 9317 89
all 9318
imp 9319 89
= 118 9051
imp 9321 89
all 9322
imp 9323 89
+ 596 132
= 133 9325
imp 9326 89
all 9327
imp 9328 89
+ 9325 1
= 9330 5
imp 9331 89
all 9332
imp 9333 89
imp 9334 712
imp 9329 9335
spec 2226 9037 2227
spec 9336 5 9337
+ 17 272
= 9339 9037
spec 9322 272 1746
spec 6172 272 6173
mp 9340 9341 9342
intro 9343
mp 9324 9338 9344
mp 9320 9345 1746
mp 122 9316 9346
= 4795 1406
imp 9348 89
all 9349
imp 9350 89
+ 1411 589
= 17 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9351 9357
imp 9358 89
imp 8363 271
imp 1400 9360
all 9361
all 9362
imp 9363 89
imp 9359 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
spec 9370 1 1746
imp 809 9218
imp 988 9374
all 9375
all 9376
imp 9377 89
imp 9204 9378
imp 9379 89
spec 9184 17 1746
mp 9204 1746 1746
= 272 8268
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 8266 9387
imp 9388 89
= 132 8268
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 8266 9394
imp 9395 89
imp 9389 9396
imp 7426 9397
= 272 769
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 766 9403
imp 9404 89
imp 9289 9405
imp 1400 9406
all 9407
spec 9408 5 1746
spec 9398 1 9409
mp 988 9410 1746
* 376 800
s 9412
= 7 9413
imp 9414 89
all 9415
imp 9416 89
* 1 9413
+ 9418 5
= 1136 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9417 9424
imp 9425 89
imp 9426 9389
imp 7426 9427
imp 8363 9289
imp 1400 9429
all 9430
spec 9431 5 1746
spec 9428 1 9432
mp 988 9433 1746
mp 809 9434 1746
mp 9211 9411 9435
intro 9436
intro 9437
gen 9438
gen 9439
mp 9377 9382 9440
intro 9441
mp 9380 9381 9442
intro 9443
mp 9186 9373 9444
intro 9445
intro 9446
mp 9222 1746 1746
intro 9448
intro 9449
mp 9224 1746 9450
intro 9451
dne 9452
mp 9222 9447 9453
intro 9454
intro 9382
intro 9456
mp 9224 1746 9457
intro 9458
dne 9459
mp 9204 9455 9460
intro 9461
mp 9225 9462 1746
mp 9372 1746 9463
intro 9464
gen 9465
mp 9227 9347 9466
intro 9467
dne 9468
mp 9189 1746 9469
intro 9470
gen 9471
mp 9086 9164 9472
intro 9473
dne 9474
intro 9475
mp 9042 1746 1746
intro 9477
intro 9478
mp 9044 1746 9479
intro 9480
dne 9481
mp 9042 9476 9482
intro 9483
mp 9036 1746 1746
intro 9485
intro 9486
mp 9044 1746 9487
intro 9488
dne 9489
mp 9036 9484 9490
intro 9491
mp 9045 1746 1746
intro 9493
intro 9494
mp 9047 1746 9495
intro 9496
dne 9497
mp 9045 9492 9498
intro 9499
mp 322 1746 1746
intro 9501
intro 9502
mp 9047 1746 9503
intro 9504
dne 9505
mp 322 9500 9506
intro 9507
mp 9048 9508 1746
mp 9080 1746 9509
intro 9510
gen 9511
mp 9050 9067 9512
intro 9513
dne 9514
gen 9515
gen 9516
gen 9517
gen 9518
mp 793 9033 9519
intro 9520
= 174 132
imp 9522 89
all 9523
imp 9524 89
imp 776 9218
imp 9525 9526
all 9527
all 9528
imp 9529 89
all 9530
imp 9531 89
imp 357 9532
all 9533
= 25 17
imp 9535 89
all 9536
imp 9537 89
spec 9533 5 1746
spec 97 5 1746
mp 9538 9539 9540
intro 9541
= 174 638
imp 9543 89
all 9544
imp 9545 89
imp 9546 9526
all 9547
all 9548
imp 9549 89
all 9550
imp 9551 89
imp 500 9552
imp 9533 9553
all 9554
= 2 17
imp 9556 89
all 9557
imp 9558 89
imp 256 728
all 9560
all 9561
imp 9562 89
all 9563
imp 9564 89
imp 9559 9565
ind 9533
= 0 264
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 262 9572
imp 9573 89
imp 7995 9574
imp 256 9575
all 9576
all 9577
spec 9563 0 1746
= 174 17
imp 9580 89
all 9581
imp 9582 89
spec 186 5 1746
= 742 0
imp 9585 89
all 9586
imp 9587 89
imp 102 7434
imp 9588 9589
spec 7447 0 7448
spec 9590 5 9591
mp 256 9592 1746
spec 102 5 1746
mp 9559 9593 9594
mp 9583 9584 9595
intro 9596
dne 9597
intro 9598
intro 9599
gen 9600
gen 9601
mp 9578 9579 9602
intro 9603
intro 9604
mp 9566 9567 9605
mp 357 1746 1746
= 174 640
imp 9608 89
all 9609
imp 9610 89
imp 809 612
imp 9611 9612
all 9613
all 9614
imp 9615 89
all 9616
imp 9617 89
imp 8275 89
all 9619
imp 776 89
all 9621
imp 9622 89
= 800 264
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 262 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
all 9633
spec 413 272 1746
spec 9634 132 9635
spec 9623 5 9636
imp 8340 9296
imp 870 9638
all 9639
all 9640
imp 9641 89
all 9642
imp 9643 89
* 638 272
s 9645
= 174 9646
imp 9647 89
all 9648
imp 9649 89
* 1 9646
+ 9651 17
= 5 9652
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 9650 9657
imp 9658 89
imp 9405 9296
imp 760 9660
all 9661
all 9662
imp 9663 89
imp 9659 9664
imp 9665 89
imp 9666 89
all 9667
imp 3884 3893
imp 322 9669
all 9670
* 640 589
s 9672
= 174 9673
imp 9674 89
all 9675
imp 9676 89
* 1 9673
+ 9678 17
= 5 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
= 589 802
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 799 9691
imp 9692 89
= 117 802
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 799 9698
imp 9699 89
imp 9693 9700
imp 988 9701
all 9702
all 9703
imp 9704 89
imp 9686 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 3884 9710
imp 9671 9711
imp 7022 9712
= 309 589
imp 9714 89
all 9715
imp 9716 89
imp 357 3906
imp 322 9718
all 9719
= 5 8860
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 8859 9725
imp 9726 89
= 596 8333
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 8331 9732
imp 9733 89
= 117 8333
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 8331 9739
imp 9740 89
imp 9734 9741
imp 588 9742
all 9743
all 9744
imp 9745 89
imp 9727 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9234 9751
imp 9720 9752
imp 9717 9753
all 9754
= 767 598
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 595 9760
imp 9761 89
imp 9762 612
imp 588 9763
all 9764
all 9765
imp 9766 89
imp 584 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 357 9772
imp 577 9773
imp 570 9774
all 9775
all 9776
spec 628 5 1746
spec 9777 117 9778
spec 9755 17 9779
spec 9713 1 9780
mp 437 9781 1746
= 8 596
imp 9783 89
all 9784
imp 9785 89
imp 9786 3893
imp 322 9787
spec 9788 1 1746
mp 322 9789 1746
= 133 589
imp 9791 89
all 9792
imp 9793 89
= 25 272
imp 9795 89
all 9796
imp 9797 89
imp 2223 113
imp 9798 9799
spec 130 1 1746
spec 129 117 9801
spec 9800 272 9802
mp 441 9803 1746
mp 9794 9804 1746
mp 9234 9790 9805
intro 9806
intro 9807
gen 9808
mp 448 9782 9809
= 1798 132
imp 9811 89
all 9812
imp 9813 89
imp 7430 113
imp 8480 9815
spec 129 589 9801
spec 9816 117 9817
* 638 596
s 9819
= 7 9820
imp 9821 89
all 9822
imp 9823 89
* 1 9820
+ 9825 5
= 767 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9824 9831
imp 9832 89
= 8 767
imp 9834 89
all 9835
imp 9836 89
imp 9833 9837
= 8 800
imp 9839 89
all 9840
imp 9841 89
imp 809 9842
all 9843
= 8 1136
imp 9845 89
all 9846
imp 9847 89
imp 8848 9848
all 9849
all 9850
spec 633 589 1746
spec 9851 272 9852
spec 9844 17 9853
spec 9838 1 9854
mp 8275 9855 1746
mp 9786 9818 9856
mp 9814 9857 1746
mp 441 9810 9858
imp 8363 9700
imp 5921 9860
all 9861
all 9862
imp 9863 89
all 9864
imp 9865 89
spec 9864 1 1746
= 5 272
imp 9868 89
= 742 596
imp 9870 89
all 9871
imp 9872 89
= 589 8961
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 8960 9878
imp 9879 89
= 132 8961
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 8960 9885
imp 9886 89
imp 9880 9887
imp 9873 9888
= 272 8333
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 8331 9894
imp 9895 89
imp 9734 9896
imp 1135 9897
all 9898
spec 9899 5 1746
spec 9889 1 9900
mp 760 9901 1746
* 376 1136
s 9903
= 7 9904
imp 9905 89
all 9906
imp 9907 89
* 1 9904
+ 9909 5
= 1513 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9908 9915
imp 9916 89
imp 9917 9880
imp 9873 9918
imp 8387 9734
imp 1135 9920
all 9921
spec 9922 5 1746
spec 9919 1 9923
mp 760 9924 1746
mp 8340 9925 1746
mp 9405 9902 9926
intro 9927
= 25 589
imp 9929 89
all 9930
imp 9931 89
spec 8483 272 8484
spec 8490 272 8491
mp 870 9934 1746
mp 9932 9933 9935
mp 9869 9936 1746
mp 760 9928 9937
mp 9296 1746 9938
intro 9939
* 6 767
s 9941
= 174 9942
imp 9943 89
all 9944
imp 9945 89
* 1 9942
+ 9947 17
= 132 9948
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 9946 9953
imp 9954 89
subst 1685 5 272 1746 2095
* 866 800
s 9957
= 7 9958
imp 9959 89
all 9960
imp 9961 89
* 1 9958
+ 9963 5
= 1136 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9962 9969
imp 9970 89
* 1404 767
s 9972
= 7 9973
imp 9974 89
all 9975
imp 9976 89
* 1 9973
+ 9978 5
= 132 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9977 9984
imp 9985 89
= 639 9958
imp 9987 89
all 9988
imp 9989 89
+ 9963 132
= 1136 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9990 9996
imp 9997 89
* 1404 1136
s 9999
= 3348 10000
imp 10001 89
all 10002
imp 10003 89
* 1 10000
+ 10005 272
= 1513 10006
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 10004 10011
imp 10012 89
= 7 10000
imp 10014 89
all 10015
imp 10016 89
+ 10005 5
= 1513 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10017 10023
imp 10024 89
imp 10025 3885
imp 10013 10026
* 2769 1513
s 10028
= 174 10029
imp 10030 89
all 10031
imp 10032 89
* 1 10029
+ 10034 17
= 1804 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 10033 10040
imp 10041 89
= 7 10029
imp 10043 89
all 10044
imp 10045 89
+ 10034 5
= 1804 10047
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
imp 10046 10052
imp 10053 89
imp 10054 109
imp 10042 10055
all 10056
* 376 1804
s 10058
= 174 10059
imp 10060 89
all 10061
imp 10062 89
* 1 10059
+ 10064 17
= 1996 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10063 10070
imp 10071 89
= 7 10059
imp 10073 89
all 10074
imp 10075 89
+ 10064 5
= 1996 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
imp 10084 109
imp 10072 10085
all 10086
all 10087
= 2577 539
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 537 10093
imp 10094 89
= 2577 694
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 693 10100
imp 10101 89
imp 10102 109
imp 10095 10103
all 10104
all 10105
all 10106
spec 707 800 1746
spec 10107 767 10108
spec 10088 272 10109
spec 10057 117 10110
spec 10027 1 10111
mp 9998 10112 1746
mp 9971 10113 1746
subst 9986 117 1 10114 1746
intro 10115
* 6 1136
s 10117
= 174 10118
imp 10119 89
all 10120
imp 10121 89
* 1 10118
+ 10123 17
= 1513 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10122 10129
imp 10130 89
= 1 589
refl 272
law 10133
subst 10132 272 5 9956 10134
subst 10131 5 272 10135 1746
mp 9971 10116 10136
subst 9955 272 5 9956 10137
mp 9296 1746 10138
intro 10139
mp 9869 9940 10140
intro 10141
dne 10142
intro 10143
intro 10144
gen 10145
gen 10146
mp 9641 9867 10147
intro 10148
intro 10149
mp 9663 1746 1746
intro 10151
intro 10152
mp 9665 1746 10153
intro 10154
dne 10155
mp 9663 10150 10156
intro 10157
mp 9659 1746 1746
intro 10159
intro 10160
mp 9665 1746 10161
intro 10162
dne 10163
mp 9659 10158 10164
intro 10165
mp 9666 10166 1746
mp 9866 1746 10167
intro 10168
gen 10169
mp 9668 9859 10170
intro 10171
dne 10172
mp 9644 1746 10173
intro 10174
gen 10175
mp 9620 9637 10176
intro 10177
dne 10178
mp 9618 1746 10179
intro 10180
gen 10181
mp 9531 9607 10182
intro 10183
dne 10184
intro 10185
= 25 173
imp 10187 89
all 10188
imp 10189 89
imp 191 113
imp 10190 10191
spec 129 198 9801
spec 10192 17 10193
spec 107 1 1746
mp 107 10194 10195
mp 500 10196 1746
mp 357 10186 10197
intro 10198
intro 10199
gen 10200
mp 9555 9606 10201
mp 9534 9542 10202
intro 10203
intro 10204
intro 10205
gen 10206
gen 10207
gen 10208
gen 10209
mp 741 9521 10210
intro 10211
+ 547 5
= 10213 272
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 693 10218
imp 10219 89
+ 547 17
= 10221 272
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 537 10226
imp 10227 89
= 742 9646
imp 10229 89
all 10230
imp 10231 89
* 9646 1
+ 10233 117
= 10234 589
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10232 10239
imp 10240 89
= 7 9646
imp 10242 89
all 10243
imp 10244 89
+ 10233 5
= 10246 589
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10245 10251
imp 10252 89
imp 10253 1621
imp 10241 10254
* 9673 1
+ 10256 17
= 10257 596
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 9677 10262
imp 10263 89
= 7 9673
imp 10265 89
all 10266
imp 10267 89
+ 10256 5
= 10269 596
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10268 10274
imp 10275 89
imp 10276 109
imp 10264 10277
all 10278
= 664 767
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 663 10284
imp 10285 89
= 382 767
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 380 10291
imp 10292 89
imp 10293 109
imp 10286 10294
all 10295
all 10296
spec 683 132 1746
spec 10297 257 10298
spec 10279 5 10299
spec 10255 1 10300
+ 9651 5
= 589 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10245 10307
imp 10308 89
imp 10309 10253
* 591 1
+ 10311 5
= 10312 596
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 595 10317
imp 10318 89
imp 605 10319
all 10320
= 767 264
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 262 10326
imp 10327 89
= 396 767
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 262 10333
imp 10334 89
imp 10328 10335
all 10336
all 10337
spec 688 132 1746
spec 10338 117 10339
spec 10321 17 10340
spec 10310 5 10341
mp 546 10342 1746
mp 10228 10301 10343
spec 10310 1 10341
mp 701 10345 1746
mp 10220 10344 10346
intro 10347
intro 10348
gen 10349
gen 10350
gen 10351
gen 10352
gen 10353
mp 708 10212 10354
intro 10355
mp 262 1746 1746
intro 10357
intro 10358
mp 270 1746 10359
intro 10360
dne 10361
mp 262 1746 10362
mp 268 1746 1746
intro 10364
intro 10365
mp 270 1746 10366
intro 10367
dne 10368
spec 10223 1 1746
* 505 5
+ 10371 17
= 10372 1
subst 7113 132 264 1746 7115
= 10372 42
= 547 538
spec 66 258 1746
spec 10376 1 10377
refl 396
law 10379
subst 10375 395 263 10378 10380
subst 10373 264 132 10374 10381
mp 397 10370 10382
intro 10383
mp 10225 1746 10384
intro 10385
gen 10386
mp 267 10369 10387
intro 10388
dne 10389
mp 400 10363 10390
intro 10391
intro 10392
gen 10393
gen 10394
gen 10395
gen 10396
mp 689 10356 10397
intro 10398
imp 650 89
all 10400
+ 645 17
= 646 10402
+ 1 132
= 10404 6171
= 132 117
imp 10405 10406
= 6150 13
= 272 5
imp 10408 10409
all 10410
spec 46 117 1746
spec 10411 17 10412
spec 10407 645 10413
+ 7238 132
= 10415 1
= 589 1
* 640 1
+ 10418 117
+ 7238 117
= 10419 10420
= 742 640
imp 10422 89
all 10423
imp 10424 89
= 639 866
imp 10426 89
all 10427
imp 10428 89
+ 1008 117
= 10430 589
+ 10418 132
= 10432 589
imp 10433 209
imp 10431 10434
imp 10429 10435
= 3348 1404
imp 10437 89
all 10438
imp 10439 89
+ 1156 132
= 10441 596
* 866 1
+ 10443 272
= 10444 596
imp 10445 209
imp 10442 10446
imp 10440 10447
all 10448
= 4795 2769
imp 10450 89
all 10451
imp 10452 89
+ 1405 272
= 10454 767
* 1404 1
+ 10456 17
= 10457 767
imp 10458 209
imp 10455 10459
imp 10453 10460
all 10461
all 10462
= 639 2829
imp 10464 89
all 10465
imp 10466 89
+ 2770 117
= 10468 800
* 2769 1
+ 10470 17
= 10471 800
imp 10472 209
imp 10469 10473
imp 10467 10474
all 10475
all 10476
all 10477
= 646 1136
= 649 1136
imp 10480 209
imp 10479 10481
imp 644 10482
all 10483
all 10484
all 10485
all 10486
spec 658 272 1746
spec 10487 132 10488
spec 10478 17 10489
spec 10463 117 10490
spec 10449 1 10491
spec 10436 5 10492
mp 10425 10493 1746
mp 650 10494 1746
mp 647 10495 1746
mp 113 2127 10496
= 3348 866
imp 10498 89
all 10499
imp 10500 89
= 10415 589
= 10419 589
imp 10503 357
imp 10502 10504
imp 10501 10505
= 4795 1404
imp 10507 89
all 10508
imp 10509 89
+ 1156 272
= 10511 596
+ 10443 132
= 10513 596
imp 10514 209
imp 10512 10515
imp 10510 10516
all 10517
= 4853 2769
imp 10519 89
all 10520
imp 10521 89
+ 1405 589
= 10523 767
imp 10524 10459
imp 10522 10525
all 10526
all 10527
spec 10478 117 10489
spec 10528 17 10529
spec 10518 5 10530
spec 10506 1 10531
mp 644 10532 1746
mp 647 10533 1746
mp 650 10534 1746
mp 209 10497 10535
subst 1685 5 1 10536 2095
subst 1659 1 5 10537 2153
refl 10402
law 10539
subst 10421 5 1 10538 10540
= 1 10430
refl 649
law 10543
subst 10542 649 272 1746 10544
subst 10417 649 10402 10541 10545
subst 10416 272 10402 10546 1746
mp 10403 10414 10547
mp 6900 1746 10548
intro 10549
gen 10550
mp 10401 1746 10551
intro 10552
dne 10553
mp 37 1746 10554
intro 10555
gen 10556
mp 667 1746 10557
intro 10558
dne 10559
intro 10560
mp 675 1746 1746
intro 10562
intro 10563
mp 677 1746 10564
intro 10565
dne 10566
mp 675 10561 10567
intro 10568
mp 380 1746 1746
intro 10570
intro 10571
mp 677 1746 10572
intro 10573
dne 10574
mp 380 10569 10575
intro 10576
mp 678 10577 1746
intro 10578
mp 668 1746 1746
intro 10580
intro 10581
mp 670 1746 10582
intro 10583
dne 10584
mp 668 10579 10585
intro 10586
mp 663 1746 1746
intro 10588
intro 10589
mp 670 1746 10590
intro 10591
dne 10592
mp 663 10587 10593
intro 10594
mp 671 10595 1746
intro 10596
intro 10597
gen 10598
gen 10599
gen 10600
gen 10601
mp 684 10399 10602
intro 10603
s 10415
+ 10605 1
= 10606 10415
imp 10607 89
all 10608
imp 10609 89
spec 186 646 1746
+ 10430 1
= 10612 10415
imp 10613 89
all 10614
imp 10615 89
= 10606 10430
imp 10617 89
all 10618
imp 10619 89
+ 7605 272
s 10621
+ 10622 1
* 866 17
+ 10624 132
= 10623 10625
imp 10626 89
all 10627
imp 10628 89
+ 10625 1
= 10630 5
imp 10631 89
all 10632
imp 10633 89
= 10623 5
imp 10635 89
all 10636
imp 10637 89
imp 10634 10638
imp 10629 10639
* 1404 132
+ 10641 589
s 10642
+ 10643 1
= 10644 17
imp 10645 89
all 10646
imp 10647 89
= 10644 5
imp 10649 89
all 10650
imp 10651 89
imp 113 10652
imp 10648 10653
all 10654
s 646
spec 130 10656 1746
spec 10655 649 10657
spec 10640 646 10658
+ 7238 640
+ 10660 1
= 10661 10430
imp 10662 89
all 10663
imp 10664 89
= 10606 10660
imp 10666 89
all 10667
imp 10668 89
+ 7605 866
= 10623 10670
imp 10671 89
all 10672
imp 10673 89
+ 10670 1
= 10675 5
imp 10676 89
all 10677
imp 10678 89
imp 10679 10638
imp 10674 10680
+ 645 638
spec 10655 10682 10657
spec 10681 649 10683
+ 7238 638
+ 10685 1
= 10686 10660
imp 10687 89
all 10688
imp 10689 89
= 10606 10685
imp 10691 89
all 10692
imp 10693 89
+ 7605 640
= 10623 10695
imp 10696 89
all 10697
imp 10698 89
+ 10695 1
= 10700 5
imp 10701 89
all 10702
imp 10703 89
imp 10704 10638
imp 10699 10705
+ 645 376
spec 10655 10707 10657
spec 10706 10682 10708
= 10656 10707
= 10605 1
imp 10711 10638
spec 115 10656 1746
spec 10712 10707 10713
= 1 10685
addS 645 117
law 10716
refl 10707
law 10718
subst 10715 10707 10656 10717 10719
mp 10710 10714 10720
mp 10694 10709 10721
+ 7238 1
= 10723 7238
imp 10724 89
all 10725
imp 10726 89
+ 7605 1
= 10728 7605
imp 10729 89
all 10730
imp 10731 89
= 3348 5
imp 10733 89
all 10734
imp 10735 89
+ 7605 5
= 10700 10737
imp 10738 89
all 10739
imp 10740 89
imp 10736 10741
imp 10732 10742
+ 10641 1
= 10744 10641
imp 10745 89
all 10746
imp 10747 89
+ 10641 17
+ 10749 1
+ 10641 5
= 10750 10751
imp 10752 89
all 10753
imp 10754 89
imp 113 10755
imp 10748 10756
all 10757
+ 8661 1
= 10759 117
imp 10760 89
all 10761
imp 10762 89
+ 8661 17
+ 10764 1
= 10765 140
imp 10766 89
all 10767
imp 10768 89
imp 113 10769
imp 10763 10770
all 10771
all 10772
spec 149 645 1746
spec 10773 645 10774
spec 10758 376 10775
spec 10743 638 10776
spec 97 645 1746
mp 10727 10777 10778
mp 644 10779 1746
mp 10690 10722 10780
mp 10669 10684 10781
+ 1008 1
= 10783 10430
imp 10784 89
all 10785
imp 10786 89
= 10661 1008
imp 10788 89
all 10789
imp 10790 89
= 10675 10624
imp 10792 89
all 10793
imp 10794 89
+ 10624 1
= 10796 5
imp 10797 89
all 10798
imp 10799 89
imp 10800 10679
imp 10795 10801
+ 10641 1404
+ 10803 1
= 10804 17
imp 10805 89
all 10806
imp 10807 89
= 10804 5
imp 10809 89
all 10810
imp 10811 89
imp 113 10812
imp 10808 10813
all 10814
spec 130 10682 1746
spec 10815 648 10816
spec 10802 649 10817
* 640 173
+ 10819 1
= 10820 1008
imp 10821 89
all 10822
imp 10823 89
= 10661 10819
imp 10825 89
all 10826
imp 10827 89
* 866 376
= 10675 10829
imp 10830 89
all 10831
imp 10832 89
+ 10829 1
= 10834 5
imp 10835 89
all 10836
imp 10837 89
imp 10838 10679
imp 10833 10839
* 638 6
spec 10815 10841 10816
spec 10840 648 10842
= 10682 10841
= 10660 1
imp 10845 10679
spec 115 10682 1746
spec 10846 10841 10847
= 1 10819
mulS 638 5
law 10850
refl 10841
law 10852
subst 10849 10841 10682 10851 10853
mp 10844 10848 10854
mp 10828 10843 10855
= 10834 1156
imp 10857 89
all 10858
imp 10859 89
imp 7434 10860
imp 7604 10861
= 4853 1404
imp 10863 89
all 10864
imp 10865 89
* 1404 17
+ 10867 1
= 10868 1405
imp 10869 89
all 10870
imp 10871 89
imp 113 10872
imp 10866 10873
all 10874
= 8561 117
imp 10876 89
all 10877
imp 10878 89
* 2769 17
+ 10880 1
= 10881 153
imp 10882 89
all 10883
imp 10884 89
imp 113 10885
imp 10879 10886
all 10887
all 10888
spec 162 638 1746
spec 10889 638 10890
spec 10875 6 10891
spec 10862 1 10892
mp 7600 10893 7638
mp 191 10894 1746
mp 10824 10856 10895
mp 10791 10818 10896
= 649 649
spec 10785 17 1746
mp 10898 10899 10544
intro 10900
mp 10787 10897 10901
mp 10665 10782 10902
mp 10620 10659 10903
= 649 646
= 10430 1
imp 10906 10634
spec 115 649 1746
spec 10907 646 10908
= 1 10415
refl 646
law 10911
subst 10910 646 272 1746 10912
subst 10906 272 646 10913 1746
mp 10905 10909 10914
mp 10616 10904 10915
mp 10610 10611 10916
intro 10917
imp 209 89
spec 636 1 1746
spec 635 5 10920
mp 10919 10921 1746
mp 191 10918 10922
intro 10923
dne 10924
intro 10925
intro 10926
intro 10927
gen 10928
gen 10929
gen 10930
gen 10931
gen 10932
gen 10933
mp 659 10604 10934
intro 10935
imp 1659 89
spec 215 1 1746
spec 214 5 10938
imp 365 357
spec 211 5 1746
spec 10940 1 10941
mp 205 10942 1746
mp 209 10939 10943
imp 1621 126
spec 115 5 1746
spec 10945 1 10946
subst 1659 1 5 1746 2153
mp 109 10947 10948
mp 113 1746 10949
intro 10950
mp 10937 10944 10951
intro 10952
gen 10953
gen 10954
mp 637 10936 10955
intro 10956
+ 5 263
= 10958 132
spec 9796 263 1746
* 5 505
+ 17 10961
= 10962 1
= 25 42
spec 15 5 1746
spec 10964 263 10965
subst 10963 264 132 10374 10966
mp 10959 10960 10967
intro 10968
mp 9798 1746 10969
intro 10970
gen 10971
mp 267 10369 10972
intro 10973
dne 10974
intro 10975
gen 10976
gen 10977
gen 10978
gen 10979
mp 634 10957 10980
intro 10981
= 7 132
imp 10983 89
all 10984
imp 10985 89
* 6 272
s 10987
* 10988 1
* 9646 17
s 10990
= 10989 10991
imp 10992 89
all 10993
imp 10994 89
imp 10986 10995
all 10996
imp 10997 89
all 10998
imp 209 445
imp 322 11000
all 11001
* 6 589
s 11003
* 11004 1
* 8262 17
s 11006
= 11005 11007
imp 11008 89
all 11009
imp 11010 89
imp 500 11011
all 11012
imp 11013 89
all 11014
imp 11015 89
imp 11002 11016
imp 437 11017
spec 519 17 1746
spec 11018 5 11019
mp 570 11020 1746
mp 577 11021 1746
+ 9651 117
= 5 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 10232 11028
imp 11029 89
imp 776 9296
imp 760 11031
all 11032
all 11033
imp 11034 89
imp 11030 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
s 10371
* 504 272
+ 11042 17
* 11041 11043
+ 272 11044
= 11045 539
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 537 11050
imp 11051 89
* 9673 117
s 11053
* 9672 596
+ 11055 132
* 11054 11056
+ 596 11057
= 11058 598
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 595 11063
imp 11064 89
imp 605 11065
imp 588 11066
all 11067
all 11068
imp 11069 89
imp 11052 11070
imp 11071 89
s 395
* 257 132
+ 11074 5
* 11073 11075
+ 132 11076
spec 11038 11077 1746
= 25 504
imp 11079 89
all 11080
imp 11081 89
imp 126 8489
spec 180 5 1746
spec 11083 257 11084
= 133 504
imp 11086 89
all 11087
imp 11088 89
imp 2223 126
imp 4119 11090
imp 113 712
imp 1437 11092
all 11093
spec 130 5 1746
spec 11094 117 11095
spec 11091 257 11096
mp 3880 11097 1746
+ 8160 1
= 11099 504
imp 11100 89
all 11101
imp 11102 89
= 133 8160
imp 11104 89
all 11105
imp 11106 89
* 51 272
= 1124 11108
imp 11109 89
all 11110
imp 11111 89
+ 11108 1
= 11113 5
imp 11114 89
all 11115
imp 11116 89
imp 11117 2223
imp 11112 11118
imp 113 9093
imp 3933 11120
all 11121
spec 130 117 1746
spec 11122 7732 11123
spec 11119 257 11124
= 117 7732
imp 3885 2223
spec 115 117 1746
spec 11127 7732 11128
= 1 8160
spec 56 117 1746
refl 7732
law 11132
subst 11130 7732 117 11131 11133
mp 11126 11129 11134
mp 11107 11125 11135
= 133 132
imp 11137 89
all 11138
imp 11139 89
= 309 376
imp 11141 89
all 11142
imp 11143 89
= 309 638
imp 11145 89
all 11146
imp 11147 89
= 11113 645
imp 11149 89
all 11150
imp 11151 89
imp 2223 11152
imp 11148 11153
= 309 640
imp 11155 89
all 11156
imp 11157 89
+ 2700 1
= 11159 1008
imp 11160 89
all 11161
imp 11162 89
imp 113 11163
imp 11158 11164
all 11165
= 11159 153
imp 11167 89
all 11168
imp 11169 89
imp 113 11170
imp 570 11171
all 11172
all 11173
spec 162 51 1746
spec 11174 173 11175
spec 11166 117 11176
spec 11154 117 11177
spec 313 17 1746
mp 11144 11178 11179
spec 97 117 1746
mp 11140 11180 11181
mp 11103 11136 11182
mp 11089 11098 11183
mp 11082 11085 11184
mp 537 1746 11185
* 1 11075
+ 11187 132
* 11188 258
+ 11189 5
= 11077 11190
spec 11047 11188 1746
s 547
* 11193 11043
+ 272 11194
* 1 11043
+ 11196 272
* 11197 505
+ 11198 17
= 11195 11199
s 10233
* 9645 589
+ 11202 5
* 11201 11203
+ 589 11204
* 1 11203
+ 11206 589
* 11207 9646
+ 11208 5
= 11205 11209
all 11210
s 10256
* 9672 17
+ 11213 5
* 11212 11214
+ 17 11215
* 1 11214
+ 11217 17
* 11218 9673
+ 11219 5
= 11216 11220
all 11221
all 11222
spec 532 257 1746
spec 11223 132 11224
spec 11211 5 11225
spec 11200 1 11226
mp 11191 11192 11227
intro 11228
mp 11049 11186 11229
intro 11230
mp 11052 1746 11231
= 10311 11057
imp 11233 89
all 11234
imp 11235 89
* 8823 1
= 11237 5
imp 11238 89
all 11239
imp 11240 89
+ 767 5
= 11242 8860
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 8859 11247
imp 11248 89
imp 11241 11249
imp 8867 11250
+ 11202 117
* 10991 11252
= 174 8869
imp 11254 89
all 11255
imp 11256 89
+ 8874 17
= 800 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
* 8869 1
= 11266 5
imp 11267 89
all 11268
imp 11269 89
+ 800 5
= 11271 11258
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11257 11276
imp 11277 89
imp 11270 11278
imp 11265 11279
all 11280
= 174 9413
imp 11282 89
all 11283
imp 11284 89
+ 9418 17
= 1136 11286
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
imp 11285 11291
imp 11292 89
* 9413 1
= 11294 5
imp 11295 89
all 11296
imp 11297 89
+ 1136 5
= 11299 11286
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11285 11304
imp 11305 89
imp 11298 11306
imp 11293 11307
all 11308
all 11309
= 1513 539
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 537 11315
imp 11316 89
+ 1513 5
= 11318 539
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 537 11323
imp 11324 89
imp 551 11325
imp 11317 11326
all 11327
all 11328
all 11329
spec 565 589 1746
spec 11330 272 11331
spec 11310 5 11332
spec 11281 1 11333
spec 11251 11253 11334
mp 605 11335 1746
= 10311 11054
imp 11337 89
all 11338
imp 11339 89
* 866 596
s 11341
* 11342 132
s 11343
= 11237 11344
imp 11345 89
all 11346
imp 11347 89
* 11344 5
= 11237 11349
imp 11350 89
all 11351
imp 11352 89
imp 11348 11353
= 11266 17
imp 11355 89
all 11356
imp 11357 89
= 11266 69
imp 11359 89
all 11360
imp 11361 89
imp 11358 11362
all 11363
spec 342 10988 1746
spec 11364 10991 11365
spec 11354 11252 11366
= 7 589
imp 11368 89
all 11369
imp 11370 89
* 6 596
s 11372
* 11373 1
= 11374 11344
imp 11375 89
all 11376
imp 11377 89
imp 11371 11378
spec 11379 5 1746
mp 588 11380 1746
mp 11340 11367 11381
mp 11236 11336 11382
intro 11383
intro 11384
gen 11385
gen 11386
mp 11069 11232 11387
intro 11388
mp 11072 11078 11389
intro 11390
mp 11040 1746 11391
intro 11392
gen 11393
mp 10999 11022 11394
intro 11395
dne 11396
intro 11397
intro 11398
intro 11399
gen 11400
gen 11401
gen 11402
gen 11403
mp 629 10982 11404
intro 11405
mp 537 1746 1746
intro 11407
intro 11408
mp 545 1746 11409
intro 11410
dne 11411
mp 537 1746 11412
mp 543 1746 1746
intro 11414
intro 11415
mp 545 1746 11416
intro 11417
dne 11418
+ 589 17
= 11420 11023
imp 11421 89
all 11422
imp 11423 89
= 10233 17
imp 11425 89
all 11426
+ 596 117
+ 9678 132
= 11428 11429
imp 11430 89
all 11431
imp 11432 89
* 8 9646
+ 11434 117
= 11420 11435
spec 11431 8 1746
* 18 9673
+ 11438 132
= 6171 11439
* 5 9646
+ 11441 117
= 1 596
refl 589
law 11444
subst 11443 589 11442 1746 11445
* 17 9673
+ 11447 132
+ 11448 1
= 11449 11439
* 9673 5
= 1 11451
refl 10233
law 11453
subst 11452 10233 17 1746 11454
subst 1791 17 10233 11455 6910
+ 11448 11451
= 11457 1
* 1 5254
* 5 5254
+ 273 117
+ 11460 11461
+ 5 11462
+ 2857 11463
+ 11459 11464
+ 1 11465
= 1 11439
= 11439 1
+ 11460 273
+ 5 11469
+ 2857 11470
+ 11459 11471
+ 1 11472
+ 11473 117
* 272 589
* 5 11475
* 17 11475
+ 11477 6901
+ 17 11478
+ 914 11479
+ 11476 11480
+ 5 11481
+ 11482 132
= 11483 1
+ 11472 117
+ 1 11485
+ 11481 132
+ 5 11487
= 11488 8
= 11487 1
+ 11471 117
+ 11459 11491
+ 11480 132
+ 11476 11493
+ 11476 1
= 11494 11495
= 11493 1
+ 11470 117
+ 2857 11498
+ 11479 132
+ 914 11500
+ 914 1
= 11501 11502
= 11500 1
+ 11469 117
+ 5 11505
+ 11478 132
+ 17 11507
= 11508 25
+ 11478 1
+ 6901 1
+ 11477 11511
= 11510 11512
* 589 596
* 117 11514
+ 11515 5
+ 11516 1
+ 11515 8
= 11517 11518
all 11519
spec 23 11460 1746
spec 11520 273 11521
spec 11513 117 11522
refl 11506
law 11524
subst 11509 11505 11462 11523 11525
+ 11479 1
+ 17 11510
= 11527 11528
+ 117 8
= 164 11530
all 11531
spec 23 5 1746
spec 11532 11469 11533
spec 11529 117 11534
subst 11504 11506 11463 11526 11535
refl 11499
law 11537
subst 11503 11498 11463 11536 11538
+ 11480 1
+ 914 11527
= 11540 11541
+ 4624 5
+ 11543 1
+ 4624 8
= 11544 11545
all 11546
spec 23 2857 1746
spec 11547 11470 11548
spec 11542 117 11549
subst 11497 11499 11464 11539 11550
refl 11492
law 11552
subst 11496 11491 11464 11551 11553
+ 11481 1
+ 11476 11540
= 11555 11556
* 17 11514
+ 11558 5
+ 11559 1
+ 11558 8
= 11560 11561
all 11562
spec 23 11459 1746
spec 11563 11471 11564
spec 11557 117 11565
subst 11490 11492 11465 11554 11566
refl 11486
law 11568
subst 11489 11485 11465 11567 11569
+ 11482 1
+ 5 11555
= 11571 11572
spec 23 1 1746
spec 22 11472 11574
spec 11573 117 11575
subst 11484 11486 11466 11570 11576
= 11439 10404
= 11438 1
+ 5254 272
+ 51 11580
* 13 11581
+ 5 17
+ 11475 589
+ 51 11584
* 11583 11585
= 11586 1
+ 11459 2857
+ 1 11588
+ 11589 11470
+ 11476 914
+ 5 11591
+ 11592 11479
= 11593 1
+ 11588 11470
+ 1 11595
+ 11591 11479
+ 5 11597
= 11598 8
+ 11591 1
+ 11476 11502
= 11600 11601
spec 11563 2857 11564
spec 11602 11470 11603
refl 11596
law 11605
subst 11599 11595 11472 11604 11606
+ 11592 1
+ 5 11600
= 11608 11609
spec 22 11588 11574
spec 11610 11470 11611
subst 11594 11596 11473 11607 11612
* 1 11581
* 5 11581
+ 11614 11615
* 5 11585
* 17 11585
+ 11617 11618
= 11619 1
+ 11589 11615
+ 11592 11618
= 11622 11608
= 11618 1
* 5 51
* 5 11580
+ 11625 11626
* 17 51
* 17 11584
+ 11628 11629
= 11630 1
+ 5 11626
+ 17 11629
= 11633 25
+ 11475 1
* 17 11635
+ 11477 70
= 11636 11637
* 117 8
+ 153 331
= 11639 11640
all 11641
spec 74 5 1746
spec 11642 5254 11643
spec 11638 272 11644
refl 11632
law 11646
subst 11634 11626 11469 11645 11647
+ 1 11629
= 11630 11649
refl 11627
law 11651
subst 11650 11625 5 5883 11652
subst 11631 11632 11470 11648 11653
* 17 309
+ 11628 70
= 11655 11656
spec 11642 51 11643
spec 11657 11580 11658
subst 11624 11627 11470 11654 11659
refl 11621
law 11661
subst 11623 11615 11470 11660 11662
+ 1 11618
= 11619 11664
= 11617 1
* 1 11580
+ 52 11667
* 5 11584
+ 11625 11669
= 11670 1
+ 1 11667
+ 5 11669
= 11673 8
* 5 11635
+ 11476 59
= 11675 11676
spec 74 1 1746
spec 73 5254 11678
spec 11677 272 11679
refl 11672
law 11681
subst 11674 11667 11588 11680 11682
+ 1 11669
= 11670 11684
spec 53 1 1746
refl 11668
law 11687
subst 11685 52 1 11686 11688
subst 11671 11672 11589 11683 11689
* 5 309
+ 11625 59
= 11691 11692
spec 73 51 11678
spec 11693 11580 11694
subst 11666 11668 11589 11690 11695
refl 11616
law 11697
subst 11665 11614 11589 11696 11698
subst 11620 11621 11590 11663 11699
* 11583 1
+ 59 70
= 11701 11702
spec 80 1 1746
spec 79 5 11704
spec 11703 11581 11705
subst 11587 11616 11590 11700 11706
subst 11587 11590 11473 11613 11707
* 13 9646
* 11583 9673
= 11710 11701
= 9673 1
+ 11580 51
+ 11584 51
= 11714 1
+ 51 272
+ 5254 11716
+ 11475 309
+ 51 11635
= 11718 11719
+ 11514 8
+ 11514 1
+ 5 11722
= 11721 11723
all 11724
spec 34 5254 1746
spec 11725 51 11726
spec 11720 272 11727
+ 5254 6214
+ 589 51
+ 11475 11730
= 11731 11635
+ 1 589
= 1505 11733
spec 15 272 1746
spec 11734 51 11735
refl 11729
law 11737
subst 11732 6214 11716 11736 11738
+ 11584 1
+ 11475 1505
= 11740 11741
+ 11514 5
+ 11743 1
= 11744 11721
all 11745
spec 23 5254 1746
spec 11746 272 11747
spec 11742 51 11748
subst 11715 11729 11717 11739 11749
subst 11715 11717 11581 11728 11750
s 11580
= 1 11714
+ 11580 0
s 11754
+ 11584 0
s 11756
= 11757 198
add0 11580
law 11759
refl 11755
law 11761
subst 11758 11754 11580 11760 11762
addS 11580 0
law 11764
subst 11715 11755 11752 11763 11765
refl 11713
law 11767
subst 11753 11713 11752 11766 11768
= 9673 198
= 9672 1
* 6200 272
* 11716 589
= 11773 1
+ 272 5254
spec 11734 5254 11735
+ 11108 5254
* 51 589
+ 11778 11475
+ 1 11475
= 11779 11780
spec 56 272 1746
refl 11777
law 11783
subst 11781 11108 272 11782 11784
* 11716 1
+ 55 1196
= 11786 11787
+ 51 5
* 11789 1
+ 55 59
= 11790 11791
all 11792
spec 80 51 1746
spec 11793 132 11794
spec 11788 272 11795
subst 11774 11777 11775 11785 11796
subst 11774 11775 11580 11776 11797
= 9672 3373
= 640 1
= 1 6214
= 6214 1
+ 132 0
s 11803
= 5808 198
add0 132
law 11806
refl 11804
law 11808
subst 11805 11803 132 11807 11809
addS 132 0
law 11811
subst 11802 11804 638 11810 11812
refl 6212
law 11814
subst 11801 6212 638 11813 11815
subst 11800 6212 6200 6217 11816
refl 9645
law 11818
subst 11799 638 6200 11817 11819
subst 11771 11772 11580 11798 11820
refl 9646
law 11822
subst 11770 9645 11580 11821 11823
subst 11712 11752 11713 11769 11824
subst 11712 11713 11581 11751 11825
refl 11709
law 11827
subst 11711 9646 11581 11826 11828
= 11438 9678
spec 10964 1 10965
refl 11434
law 11832
subst 11830 8 13 11831 11833
subst 11579 11709 11582 11829 11834
subst 11579 11582 11473 11708 11835
refl 11435
law 11837
subst 11578 11434 11473 11836 11838
subst 11468 11474 11466 11577 11839
subst 11467 11435 11466 11840 11838
+ 11463 11589
+ 6901 132
+ 11477 11843
+ 17 11844
+ 11845 11592
= 11846 1
+ 2857 11462
+ 11459 11848
+ 1 11849
+ 5 11850
+ 914 11844
+ 11476 11852
+ 5 11853
+ 17 11854
= 11855 1
+ 5 11849
+ 1 11857
+ 17 11853
+ 5 11859
= 11860 8
= 11859 1
+ 5 11848
+ 11459 11863
+ 17 11852
+ 11476 11865
= 11866 11495
+ 17 11502
+ 914 25
= 11868 11869
+ 5 118
= 11530 11871
all 11872
spec 34 5 1746
spec 11873 2857 11874
spec 11870 11462 11875
refl 11864
law 11877
subst 11867 11863 11464 11876 11878
+ 17 11495
+ 11476 25
= 11880 11881
spec 11873 11459 11874
spec 11882 11848 11883
subst 11862 11864 11465 11879 11884
refl 11858
law 11886
subst 11861 11857 11465 11885 11887
spec 11873 1 11874
spec 32 11849 11889
subst 11856 11858 11466 11888 11890
+ 11462 11589
+ 5 11892
+ 11844 11592
+ 17 11894
= 11895 25
= 11894 1
+ 2857 11461
+ 11459 11898
+ 1 11899
+ 11460 11900
+ 914 11843
+ 11476 11902
+ 5 11903
+ 11477 11904
= 11905 1
+ 11460 11899
+ 1 11907
+ 11477 11903
+ 5 11909
= 11910 8
= 11909 1
+ 11460 11898
+ 11459 11913
+ 11477 11902
+ 11476 11915
= 11916 11495
+ 11477 11502
+ 11477 1
+ 914 11919
= 11918 11920
+ 11515 1
+ 5 11922
= 11518 11923
all 11924
spec 34 11460 1746
spec 11925 2857 11926
spec 11921 11461 11927
refl 11914
law 11929
subst 11917 11913 11848 11928 11930
+ 11477 11495
+ 11476 11919
= 11932 11933
spec 11925 11459 11926
spec 11934 11898 11935
subst 11912 11914 11849 11931 11936
refl 11908
law 11938
subst 11911 11907 11849 11937 11939
+ 11477 8
+ 5 11919
= 11941 11942
spec 11925 1 11926
spec 11943 11899 11944
subst 11906 11908 11850 11940 11945
+ 11461 11589
+ 11460 11947
+ 11843 11592
+ 11477 11949
= 11950 11919
= 11949 1
+ 2857 117
+ 11459 11953
+ 1 11954
+ 273 11955
+ 914 132
+ 11476 11957
+ 5 11958
+ 6901 11959
= 11960 1
+ 273 11954
+ 1 11962
+ 6901 11958
+ 5 11964
= 11965 8
= 11964 1
+ 273 11953
+ 11459 11968
+ 6901 11957
+ 11476 11970
= 11971 11495
+ 6901 11502
+ 914 11511
= 11973 11974
+ 7882 8
+ 7882 1
+ 5 11977
= 11976 11978
all 11979
spec 34 273 1746
spec 11980 2857 11981
spec 11975 117 11982
refl 11969
law 11984
subst 11972 11968 11898 11983 11985
+ 6901 11495
+ 11476 11511
= 11987 11988
spec 11980 11459 11981
spec 11989 11953 11990
subst 11967 11969 11899 11986 11991
refl 11963
law 11993
subst 11966 11962 11899 11992 11994
+ 6901 8
+ 5 11511
= 11996 11997
spec 11980 1 11981
spec 11998 11954 11999
subst 11961 11963 11900 11995 12000
+ 117 11589
+ 273 12002
+ 132 11592
+ 6901 12004
= 12005 11511
= 12004 1
+ 117 11588
+ 1 12008
+ 132 11591
+ 5 12010
= 12011 8
= 12010 1
+ 117 2857
+ 11459 12014
+ 132 914
+ 11476 12016
= 12017 11495
= 133 10404
spec 15 117 1746
spec 12019 2857 12020
refl 12015
law 12022
subst 12018 12014 11953 12021 12023
+ 132 11495
+ 11476 133
= 12025 12026
+ 272 8
+ 5 1124
= 12028 12029
all 12030
spec 34 117 1746
spec 12031 11459 12032
spec 12027 2857 12033
subst 12013 12015 11954 12024 12034
refl 12009
law 12036
subst 12012 12008 11954 12035 12037
spec 12031 1 12032
spec 6207 11588 12039
subst 12007 12009 11955 12038 12040
refl 12003
law 12042
subst 12006 12002 11955 12041 12043
+ 11843 1
+ 6901 133
= 12045 12046
+ 7882 5
+ 12048 1
= 12049 11976
all 12050
spec 23 273 1746
spec 12051 117 12052
spec 12047 11589 12053
subst 11952 12003 11956 12044 12054
subst 11952 11956 11900 12001 12055
refl 11948
law 12057
subst 11951 11947 11900 12056 12058
+ 11844 1
+ 11477 12045
= 12060 12061
spec 11520 11461 11521
spec 12062 11589 12063
subst 11897 11948 11901 12059 12064
subst 11897 11901 11850 11946 12065
refl 11893
law 12067
subst 11896 11892 11850 12066 12068
+ 11845 1
+ 17 12060
= 12070 12071
spec 11532 11462 11533
spec 12072 11589 12073
subst 11847 11893 11851 12069 12074
subst 11847 11851 11466 11891 12075
+ 11463 10233
+ 11845 11451
= 12078 12070
= 11451 1
* 11581 1
* 11585 5
= 12082 1
* 11580 1
+ 55 12084
* 11584 5
+ 238 12086
= 12087 1
+ 1 12084
+ 5 12086
= 12090 8
= 12086 1
+ 5300 1196
* 11475 5
+ 12094 6483
= 12095 1
+ 11459 1196
+ 11476 6483
= 12098 11495
= 1556 3373
spec 66 272 1746
spec 12100 1 12101
refl 12097
law 12103
subst 12099 1196 2857 12102 12104
+ 1 6483
= 12095 12106
= 12094 1
* 132 2857
* 272 914
= 12110 1
* 2396 272
* 273 1
* 5 1196
= 12113 12114
spec 85 132 6081
spec 12115 272 12116
* 1102 272
* 5283 589
= 12119 3373
spec 3848 1 3849
refl 12118
law 12122
subst 12120 1102 2396 12121 12123
= 1 12119
spec 6487 1 6488
spec 5286 272 12126
subst 12125 12118 12109 12127 12123
subst 12111 12118 12112 12124 12128
subst 12111 12112 11459 12117 12129
* 272 6483
= 12131 1196
refl 5301
law 12133
subst 12132 1196 2857 12102 12134
* 11475 1
* 272 1556
= 12136 12137
spec 6487 272 6488
spec 12138 1 12139
subst 12108 5301 12109 12135 12140
subst 12108 12109 11459 12130 12141
refl 12093
law 12143
subst 12107 5300 11459 12142 12144
subst 12096 12097 11588 12105 12145
* 11584 1
+ 12136 1556
= 12147 12148
* 11743 1
* 11514 1
+ 12151 59
= 12150 12152
all 12153
spec 80 5254 1746
spec 12154 272 12155
spec 12149 1 12156
subst 12092 12093 11588 12146 12157
refl 12089
law 12159
subst 12091 12084 11588 12158 12160
+ 1 12086
= 12087 12162
refl 12085
law 12164
subst 12163 55 1 2101 12165
subst 12088 12089 11589 12161 12166
* 11585 1
+ 55 12147
= 12168 12169
spec 11793 11580 11794
spec 12170 1 12171
subst 12083 12085 11589 12167 12172
= 11451 64
subst 12174 9646 11581 11826 11454
subst 12080 12081 11589 12173 12175
refl 12077
law 12177
subst 12079 10233 11589 12176 12178
+ 1 11451
= 11457 12180
= 11448 1
= 11448 10404
= 11447 1
= 11447 70
refl 11441
law 12186
subst 12185 9646 11581 11826 12187
subst 12184 11615 11470 11660 12188
refl 11442
law 12190
subst 12183 11441 11470 12189 12191
subst 12182 11498 11463 11536 12192
+ 11442 10233
refl 12194
law 12195
subst 12181 11442 11463 12193 12196
subst 11458 12077 11842 12179 12197
subst 11458 11842 11466 12076 12198
subst 11458 11466 11435 11841 12199
subst 11450 10233 17 11456 12200
subst 11440 11442 589 11446 12201
mp 11436 11437 12202
intro 12203
mp 11433 1746 12204
intro 12205
gen 12206
mp 11427 1746 12207
intro 12208
dne 12209
mp 11424 1746 12210
intro 12211
gen 12212
mp 542 11419 12213
intro 12214
dne 12215
mp 556 11413 12216
intro 12217
intro 12218
intro 12219
gen 12220
gen 12221
gen 12222
gen 12223
gen 12224
mp 566 11406 12225
intro 12226
+ 5242 17
* 743 12228
+ 117 12229
= 12230 1
* 1 5260
* 1 3144
* 117 117
* 17 12234
* 1 12235
+ 17 3144
+ 5 12237
+ 12236 12238
+ 12233 12239
+ 12232 12240
+ 64 12241
* 5 12228
+ 12243 117
* 12244 638
+ 12245 17
= 1 12246
= 12246 1
+ 12236 12237
+ 12233 12249
+ 12232 12250
+ 64 12251
+ 12252 5
* 5 5244
* 132 132
* 117 12255
* 5 12256
+ 117 5250
+ 12257 12258
+ 5251 12259
+ 12254 12260
+ 3136 12261
+ 12262 17
= 12263 1
+ 12251 5
+ 64 12265
+ 12261 17
+ 3136 12267
+ 3136 1
= 12268 12269
= 12267 1
+ 12250 5
+ 12232 12272
+ 12260 17
+ 12254 12274
+ 12254 1
= 12275 12276
= 12274 1
+ 12249 5
+ 12233 12279
+ 12259 17
+ 5251 12281
+ 5251 1
= 12282 12283
= 12281 1
+ 12237 5
+ 12236 12286
+ 12258 17
+ 12257 12288
+ 12257 1
= 12289 12290
= 12288 1
+ 5 3144
+ 17 12293
+ 117 25
+ 17 118
= 12295 12296
spec 6208 5 6209
spec 12297 3144 12298
+ 3144 5
+ 17 12300
+ 5250 17
+ 117 12302
= 12303 118
+ 5250 1
+ 1 5250
= 12305 12306
spec 15 3144 1746
spec 12307 5 12308
refl 12301
law 12310
subst 12304 12300 12293 12309 12311
+ 12258 1
+ 117 12305
= 12313 12314
spec 6227 3144 6228
spec 12315 5 12316
subst 12292 12301 12294 12312 12317
subst 12292 12294 12238 12299 12318
refl 12287
law 12320
subst 12291 12286 12238 12319 12321
+ 12259 1
+ 12257 12313
= 12323 12324
* 272 272
* 132 12326
* 17 12327
+ 12328 5
+ 12329 1
+ 12328 8
= 12330 12331
all 12332
spec 23 12236 1746
spec 12333 12237 12334
spec 12325 5 12335
subst 12285 12287 12239 12322 12336
refl 12280
law 12338
subst 12284 12279 12239 12337 12339
+ 12260 1
+ 5251 12323
= 12341 12342
* 17 5254
+ 12344 5
+ 12345 1
+ 12344 8
= 12346 12347
all 12348
spec 23 12233 1746
spec 12349 12249 12350
spec 12343 5 12351
subst 12278 12280 12240 12340 12352
refl 12273
law 12354
subst 12277 12272 12240 12353 12355
+ 12261 1
+ 12254 12341
= 12357 12358
* 17 874
+ 12360 5
+ 12361 1
+ 12360 8
= 12362 12363
all 12364
spec 23 12232 1746
spec 12365 12250 12366
spec 12359 5 12367
subst 12271 12273 12241 12356 12368
refl 12266
law 12370
subst 12270 12265 12241 12369 12371
+ 12262 1
+ 3136 12357
= 12373 12374
+ 12300 1
+ 3144 8
= 12376 12377
all 12378
spec 23 64 1746
spec 12379 12251 12380
spec 12375 5 12381
subst 12264 12266 12242 12372 12382
= 12246 42
= 12245 1
+ 12233 17
+ 64 12386
* 12387 6144
+ 5251 117
+ 3136 12389
* 12390 6200
= 12391 1
+ 64 12232
+ 12393 12250
+ 3136 12254
+ 12395 1
+ 3136 12276
= 12396 12397
spec 12379 12232 12380
spec 12398 12250 12399
* 64 6144
* 12386 6144
+ 12401 12402
* 3136 6200
* 12389 6200
+ 12404 12405
= 12406 1
+ 12393 12402
+ 12395 12405
= 12409 12396
= 12405 1
+ 12233 12236
+ 12412 12237
+ 5251 12257
+ 12414 1
+ 5251 12290
= 12415 12416
spec 12349 12236 12350
spec 12417 12237 12418
* 12233 6144
* 17 6144
+ 12420 12421
* 5251 6200
* 117 6200
+ 12423 12424
= 12425 1
+ 12412 12421
+ 12414 12424
= 12428 12415
= 12424 1
+ 11628 3144
* 117 51
+ 12432 5250
= 12433 12306
spec 53 17 1746
refl 12431
law 12436
subst 12434 11628 17 12435 12437
* 117 309
+ 12432 331
= 12439 12440
* 132 8
+ 2230 1102
= 12442 12443
all 12444
spec 74 17 1746
spec 12445 51 12446
spec 12441 117 12447
subst 12430 12431 12237 12438 12448
refl 12427
law 12450
subst 12429 12421 12237 12449 12451
+ 1 12424
= 12425 12453
= 12423 1
* 12233 51
* 12233 117
+ 12456 12457
* 5251 51
* 5251 132
+ 12459 12460
= 12461 1
+ 12233 12457
+ 5251 12460
= 12464 12283
= 12460 1
* 3144 117
* 1 12467
* 5250 132
* 5 12469
= 12470 59
* 5250 1
* 117 1102
= 12472 12473
all 6092
spec 86 17 1746
spec 12475 117 12476
spec 12474 117 12477
refl 12468
law 12479
subst 12471 12467 12235 12478 12480
* 5251 1
* 5 12472
= 12482 12483
spec 85 3144 6081
spec 12484 117 12485
subst 12466 12468 12236 12481 12486
refl 12463
law 12488
subst 12465 12457 12236 12487 12489
+ 1 12460
= 12461 12491
spec 53 12233 1746
refl 12458
law 12494
subst 12492 12456 12233 12493 12495
subst 12462 12463 12412 12490 12496
* 5251 309
+ 12459 12482
= 12498 12499
* 12344 8
* 12344 5
* 12344 1
+ 12502 12503
= 12501 12504
all 12505
spec 74 12233 1746
spec 12506 51 12507
spec 12500 117 12508
subst 12455 12458 12412 12497 12509
refl 12422
law 12511
subst 12454 12420 12412 12510 12512
subst 12426 12427 12413 12452 12513
* 12389 1
+ 12482 331
= 12515 12516
* 12345 1
+ 12503 59
= 12518 12519
all 12520
spec 80 12233 1746
spec 12521 17 12522
spec 12517 6144 12523
subst 12411 12422 12413 12514 12524
subst 12411 12413 12250 12419 12525
refl 12408
law 12527
subst 12410 12402 12250 12526 12528
+ 1 12405
= 12406 12530
= 12404 1
* 64 51
* 64 117
+ 12533 12534
* 3136 51
* 3136 132
+ 12536 12537
= 12538 1
+ 64 12534
+ 3136 12537
= 12541 12269
* 3136 1
* 5 70
= 12543 12544
spec 85 5 6081
spec 12545 117 12546
refl 12540
law 12548
subst 12542 12534 12232 12547 12549
+ 1 12537
= 12538 12551
spec 53 64 1746
refl 12535
law 12554
subst 12552 12533 64 12553 12555
subst 12539 12540 12393 12550 12556
* 3136 309
+ 12536 12543
= 12558 12559
* 3144 8
* 3144 5
* 3144 1
+ 12562 12563
= 12561 12564
all 12565
spec 74 64 1746
spec 12566 51 12567
spec 12560 117 12568
subst 12532 12535 12393 12557 12569
refl 12403
law 12571
subst 12531 12401 12393 12570 12572
subst 12407 12408 12394 12529 12573
* 12390 1
+ 12543 12515
= 12575 12576
* 12300 1
+ 12563 59
= 12578 12579
all 12580
spec 80 64 1746
spec 12581 12386 12582
spec 12577 6144 12583
subst 12392 12403 12394 12574 12584
subst 12392 12394 12252 12400 12585
* 12387 376
* 12390 638
= 12588 12575
= 638 1
spec 12019 51 12020
= 1 6212
= 6212 1
= 11804 198
add0 117
law 12595
refl 6179
law 12597
subst 12594 5900 117 12596 12598
addS 117 0
law 12600
subst 12593 6179 376 12599 12601
refl 6175
law 12603
subst 12592 6175 376 12602 12604
subst 12590 6175 6144 12591 12605
refl 12587
law 12607
subst 12589 376 6144 12606 12608
* 1 638
= 12245 12610
= 12244 1
+ 64 12233
+ 12613 17
+ 3136 5251
+ 12615 1
+ 3136 12283
= 12616 12617
spec 12379 12233 12380
spec 12618 17 12619
= 12244 6171
= 12243 1
* 1 12293
* 5 25
+ 3136 59
= 12624 12625
spec 73 5 11678
spec 12626 3144 12627
= 12243 59
= 12228 1
= 12228 42
spec 5274 17 5275
refl 522
law 12633
subst 12631 426 3144 12632 12634
subst 12630 12300 12293 12309 12635
refl 525
law 12637
subst 12629 522 12293 12636 12638
subst 12622 12623 12613 12628 12639
refl 526
law 12641
subst 12621 525 12613 12640 12642
subst 12612 12614 12387 12620 12643
refl 527
law 12645
subst 12611 526 12387 12644 12646
subst 12385 12587 12388 12609 12647
subst 12385 12388 12252 12586 12648
refl 528
law 12650
subst 12384 527 12252 12649 12651
subst 12248 12253 12242 12383 12652
subst 12247 528 12242 12653 12651
+ 12236 12293
+ 12233 12655
+ 12232 12656
+ 64 12657
+ 17 12658
+ 17 5250
+ 12257 12660
+ 5251 12661
+ 12254 12662
+ 3136 12663
+ 117 12664
= 12665 1
+ 17 12657
+ 64 12667
+ 117 12663
+ 3136 12669
= 12670 12269
= 12669 1
+ 17 12656
+ 12232 12673
+ 117 12662
+ 12254 12675
= 12676 12276
= 12675 1
+ 17 12655
+ 12233 12679
+ 117 12661
+ 5251 12681
= 12682 12283
= 12681 1
+ 12236 12294
+ 117 12660
+ 12257 12686
= 12687 12290
refl 12685
law 12689
subst 12688 12294 12238 12299 12690
+ 117 12290
+ 12257 118
= 12692 12693
spec 6208 12236 6209
spec 12694 12293 12695
subst 12684 12685 12239 12691 12696
refl 12680
law 12698
subst 12683 12679 12239 12697 12699
+ 117 12283
+ 5251 118
= 12701 12702
spec 6208 12233 6209
spec 12703 12655 12704
subst 12678 12680 12240 12700 12705
refl 12674
law 12707
subst 12677 12673 12240 12706 12708
+ 117 12276
+ 12254 118
= 12710 12711
spec 6208 12232 6209
spec 12712 12656 12713
subst 12672 12674 12241 12709 12714
refl 12668
law 12716
subst 12671 12667 12241 12715 12717
+ 117 12269
+ 3136 118
= 12719 12720
spec 6208 64 6209
spec 12721 12657 12722
subst 12666 12668 12242 12718 12723
= 12230 118
= 12229 1
+ 1 1035
+ 51 12727
* 12728 12293
+ 5 3132
+ 51 12730
* 12731 12660
= 12732 1
+ 12232 12412
+ 64 12734
+ 12293 12735
+ 12254 12414
+ 3136 12737
+ 12660 12738
= 12739 1
+ 12236 3144
+ 12233 12741
+ 12232 12742
+ 64 12743
+ 5 12744
+ 12257 5250
+ 5251 12746
+ 12254 12747
+ 3136 12748
+ 17 12749
= 12750 1
+ 5 12743
+ 64 12752
+ 17 12748
+ 3136 12754
= 12755 12269
= 12754 1
+ 5 12742
+ 12232 12758
+ 17 12747
+ 12254 12760
= 12761 12276
= 12760 1
+ 5 12741
+ 12233 12764
+ 17 12746
+ 5251 12766
= 12767 12283
+ 17 12290
+ 12257 25
= 12769 12770
spec 11873 12236 11874
spec 12771 3144 12772
refl 12765
law 12774
subst 12768 12764 12655 12773 12775
+ 17 12283
+ 5251 25
= 12777 12778
spec 11873 12233 11874
spec 12779 12741 12780
subst 12763 12765 12656 12776 12781
refl 12759
law 12783
subst 12762 12758 12656 12782 12784
+ 17 12276
+ 12254 25
= 12786 12787
spec 11873 12232 11874
spec 12788 12742 12789
subst 12757 12759 12657 12785 12790
refl 12753
law 12792
subst 12756 12752 12657 12791 12793
+ 17 12269
+ 3136 25
= 12795 12796
spec 11873 64 11874
spec 12797 12743 12798
subst 12751 12753 12658 12794 12799
+ 3144 12735
+ 5 12801
+ 5250 12738
+ 17 12803
= 12804 25
= 12803 1
+ 3144 12734
+ 64 12807
+ 5250 12737
+ 3136 12809
= 12810 12269
= 12809 1
+ 3144 12412
+ 12232 12813
+ 5250 12414
+ 12254 12815
= 12816 12276
= 12815 1
+ 3144 12236
+ 12233 12819
+ 5250 12257
+ 5251 12821
= 12822 12283
spec 12307 12236 12308
refl 12820
law 12825
subst 12823 12819 12741 12824 12826
+ 5250 12283
+ 5251 12305
= 12828 12829
+ 5254 8
+ 5254 1
+ 5 12832
= 12831 12833
all 12834
spec 34 3144 1746
spec 12835 12233 12836
spec 12830 12236 12837
subst 12818 12820 12742 12827 12838
refl 12814
law 12840
subst 12817 12813 12742 12839 12841
+ 5250 12276
+ 12254 12305
= 12843 12844
spec 12835 12232 12836
spec 12845 12412 12846
subst 12812 12814 12743 12842 12847
refl 12808
law 12849
subst 12811 12807 12743 12848 12850
+ 5250 12269
+ 3136 12305
= 12852 12853
spec 12835 64 12836
spec 12854 12734 12855
subst 12806 12808 12744 12851 12856
refl 12802
law 12858
subst 12805 12801 12744 12857 12859
+ 12660 1
+ 17 12305
= 12861 12862
spec 11532 3144 11533
spec 12863 12735 12864
subst 12740 12802 12745 12860 12865
subst 12740 12745 12658 12800 12866
* 51 12293
* 12727 12293
+ 12868 12869
* 51 12660
* 12730 12660
+ 12871 12872
= 12873 1
+ 12293 12869
+ 12660 12872
= 12876 12861
= 12872 1
+ 12232 12236
+ 12613 12879
+ 12254 12257
+ 12615 12881
= 12882 1
+ 12233 12879
+ 64 12884
+ 5251 12881
+ 3136 12886
= 12887 12269
+ 5251 12276
+ 12254 12283
= 12889 12890
+ 12344 1
+ 5 12892
= 12347 12893
all 12894
spec 34 12233 1746
spec 12895 12232 12896
spec 12891 12236 12897
refl 12885
law 12899
subst 12888 12884 12734 12898 12900
spec 12618 12879 12619
subst 12883 12885 12735 12901 12902
* 1035 12293
+ 12623 12904
* 5 12660
* 3132 12660
+ 12906 12907
= 12908 1
+ 12613 12904
+ 12615 12907
= 12911 12616
= 12907 1
* 1035 5
* 1035 3144
+ 12914 12915
* 3132 17
* 3132 5250
+ 12917 12918
= 12919 1
+ 12232 12915
+ 12254 12918
= 12922 12276
= 12918 1
* 117 3144
* 1 12925
* 132 5250
* 5 12927
= 12928 59
= 12927 1
* 426 117
* 5242 132
= 12932 2396
refl 12931
law 12934
subst 12933 426 3144 12632 12935
= 1 12932
* 5242 1
* 132 331
= 12938 12939
spec 5287 17 5288
spec 12940 117 12941
subst 12937 12931 12925 12942 12935
subst 12930 12931 12467 12936 12943
subst 12930 12467 12235 12478 12944
refl 12926
law 12946
subst 12929 12925 12235 12945 12947
spec 6080 3144 6082
subst 12924 12926 12236 12948 12949
refl 12921
law 12951
subst 12923 12915 12236 12950 12952
+ 1 12918
= 12919 12954
= 12917 1
* 1 153
* 5 151
= 12958 59
refl 12957
law 12960
subst 12959 153 5260 5276 12961
spec 6080 5 6082
subst 12956 12957 12232 12962 12963
refl 12916
law 12965
subst 12955 12914 12232 12964 12966
subst 12920 12921 12879 12953 12967
* 3132 25
+ 12917 6078
= 12969 12970
* 3133 8
* 3133 5
* 3133 1
+ 12973 12974
= 12972 12975
all 12976
spec 74 1035 1746
spec 12977 5 12978
spec 12971 3144 12979
subst 12913 12916 12879 12968 12980
refl 12910
law 12982
subst 12912 12904 12879 12981 12983
+ 1 12907
= 12908 12985
refl 12905
law 12987
subst 12986 12623 12613 12628 12988
subst 12909 12910 12880 12984 12989
* 12730 1
+ 59 6078
= 12991 12992
spec 79 1035 11704
spec 12993 12293 12994
subst 12878 12905 12880 12990 12995
subst 12878 12880 12735 12903 12996
refl 12875
law 12998
subst 12877 12869 12735 12997 12999
+ 1 12872
= 12873 13001
= 12871 1
* 51 3144
+ 238 13004
* 51 5250
+ 2700 13006
= 13007 1
+ 5 13004
+ 17 13006
= 13010 25
spec 56 3144 1746
refl 13009
law 13013
subst 13011 13004 3144 13012 13014
+ 1 13006
= 13007 13016
spec 56 5 1746
refl 13005
law 13019
subst 13017 238 5 13018 13020
subst 13008 13009 12293 13015 13021
* 51 25
+ 2700 55
= 13023 13024
* 51 8
+ 238 55
= 13026 13027
all 13028
spec 74 51 1746
spec 13029 5 13030
spec 13025 3144 13031
subst 13003 13005 12293 13022 13032
refl 12870
law 13034
subst 13002 12868 12293 13033 13035
subst 12874 12875 12736 13000 13036
* 12731 1
+ 55 12991
= 13038 13039
spec 11793 12727 11794
spec 13040 12293 13041
subst 12733 12870 12736 13037 13042
subst 12733 12736 12658 12867 13043
* 12728 522
* 12731 12228
= 13046 13038
refl 13045
law 13048
subst 13047 522 12293 12636 13049
* 1 12228
= 12229 13051
= 743 1
+ 12727 51
+ 12730 51
= 13055 1
+ 51 1035
+ 1 13057
+ 5 309
+ 51 8
= 13059 13060
spec 34 1 1746
spec 33 51 13062
spec 13061 1035 13063
+ 1035 51
+ 1 13065
+ 3132 51
+ 5 13067
= 13068 8
+ 3132 1
+ 1 3132
= 13070 13071
spec 15 1035 1746
spec 13072 51 13073
refl 13066
law 13075
subst 13069 13065 13057 13074 13076
+ 12730 1
+ 5 13070
= 13078 13079
spec 22 1035 11574
spec 13080 51 13081
subst 13056 13066 13058 13077 13082
subst 13056 13058 12728 13064 13083
s 12727
= 1 13055
+ 12727 0
s 13087
+ 12730 0
s 13089
= 13090 198
add0 12727
law 13092
refl 13088
law 13094
subst 13091 13087 12727 13093 13095
addS 12727 0
law 13097
subst 13056 13088 13085 13096 13098
refl 13054
law 13100
subst 13086 13054 13085 13099 13101
= 743 198
= 645 1
* 6144 1
* 6200 5
= 13106 1
+ 55 331
+ 238 2230
= 13109 1
+ 1 331
+ 5 2230
= 13112 8
refl 13111
law 13114
subst 13113 331 1035 6085 13115
+ 1 2230
= 13109 13117
refl 13108
law 13119
subst 13118 55 1 2101 13120
subst 13110 13111 12727 13116 13121
* 6200 1
+ 55 1102
= 13123 13124
spec 11793 117 11794
spec 13125 1 13126
subst 13107 13108 12727 13122 13127
= 645 64
refl 381
law 13130
subst 13129 376 6144 12606 13131
subst 13104 13105 12727 13128 13132
refl 521
law 13134
subst 13103 381 12727 13133 13135
subst 13053 13085 13054 13102 13136
subst 13053 13054 12728 13084 13137
refl 523
law 13139
subst 13052 521 12728 13138 13140
subst 12726 13045 12729 13050 13141
subst 12726 12729 12658 13044 13142
refl 524
law 13144
subst 12725 523 12658 13143 13145
subst 12231 12659 12242 12724 13146
subst 12231 12242 528 12654 13147
gen 13148
gen 13149
gen 13150
gen 13151
mp 533 12227 13152
intro 13153
imp 500 10995
all 13155
imp 13156 89
all 13157
imp 13158 89
imp 209 13159
all 13160
spec 13160 1 1746
spec 97 1 1746
mp 97 13162 13163
intro 13164
imp 380 10995
all 13166
imp 13167 89
all 13168
imp 13169 89
imp 456 13170
imp 13160 13171
all 13172
= 7 0
imp 13174 89
all 13175
imp 13176 89
imp 13177 511
all 13178
imp 13179 89
all 13180
imp 13181 89
imp 102 13182
ind 13160
* 6 117
s 13185
* 13186 1
* 258 0
s 13188
= 13187 13189
imp 13190 89
all 13191
imp 13192 89
imp 13177 13193
all 13194
spec 13180 0 1746
spec 186 1 1746
imp 102 191
imp 256 13198
= 742 17
imp 13200 89
all 13201
imp 13202 89
imp 113 7434
imp 13203 13204
all 13205
spec 130 198 1746
spec 13206 0 13207
spec 13199 1 13208
mp 13177 13209 1746
mp 102 13210 2244
mp 185 13197 13211
intro 13212
dne 13213
intro 13214
gen 13215
mp 13195 13196 13216
intro 13217
intro 13218
mp 13183 13184 13219
spec 10192 5 10193
mp 107 13221 10195
mp 456 13222 1746
mp 209 1746 13223
= 7 638
imp 13225 89
all 13226
imp 13227 89
* 9673 17
s 13229
= 11005 13230
imp 13231 89
all 13232
imp 13233 89
imp 13228 13234
all 13235
imp 13236 89
all 13237
imp 13238 89
* 461 5
= 13240 11201
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
= 118 117
imp 13247 89
all 13248
imp 13249 89
* 591 5
= 13251 11212
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 10986 13258
imp 11140 13259
imp 9671 13260
imp 7022 13261
imp 9234 3906
imp 322 13263
all 13264
* 762 5
s 11237
= 13266 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 456 13274
imp 9798 13275
imp 13265 13276
imp 9717 13277
all 13278
= 309 596
imp 13280 89
all 13281
imp 13282 89
imp 441 3927
imp 322 13284
all 13285
* 795 5
* 8943 1
s 13288
= 13287 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 456 13296
imp 452 13297
imp 13286 13298
imp 13283 13299
all 13300
all 13301
spec 477 117 1746
spec 13302 17 13303
spec 13279 17 13304
spec 13262 5 13305
mp 437 13306 1746
mp 448 13307 1746
spec 97 17 1746
mp 13250 13308 13309
mp 817 13310 1746
= 7 640
imp 13312 89
all 13313
imp 13314 89
* 11342 17
s 13316
= 11374 13317
imp 13318 89
all 13319
imp 13320 89
imp 13315 13321
all 13322
imp 13323 89
all 13324
imp 13325 89
= 7 866
imp 13327 89
all 13328
imp 13329 89
* 9942 1
* 9973 17
s 13332
= 13331 13333
imp 13334 89
all 13335
imp 13336 89
imp 13330 13337
all 13338
imp 13339 89
all 13340
imp 13341 89
* 132 13317
+ 13343 17
* 11342 13344
s 13345
= 11374 13346
imp 13347 89
all 13348
imp 13349 89
imp 13315 13350
all 13351
* 17 11201
+ 13353 1
spec 13340 13354 1746
* 795 1
= 13356 5
imp 13357 89
all 13358
imp 13359 89
s 11451
* 11054 13361
* 117 13361
+ 13363 5
* 9673 13364
s 13365
= 1 13346
* 11342 1
s 13368
* 132 13369
+ 13370 1
* 11342 13371
s 13372
* 11344 13369
= 13373 13374
* 9973 1
s 13376
* 5 13377
+ 13378 1
* 9973 13379
s 13380
* 9973 5
s 13382
* 13383 13377
= 13381 13384
all 13385
spec 488 9673 1746
spec 13386 117 13387
spec 13375 5 13388
refl 13366
law 13390
subst 13367 13366 13362 13389 13391
imp 1794 89
* 11344 13317
= 11374 13394
imp 13395 89
all 13396
imp 13397 89
* 9973 272
s 13399
= 13356 13400
imp 13401 89
all 13402
imp 13403 89
* 13400 5
= 13356 13405
imp 13406 89
all 13407
imp 13408 89
imp 13404 13409
= 11294 17
imp 13411 89
all 13412
imp 13413 89
= 11294 69
imp 13415 89
all 13416
imp 13417 89
imp 13414 13418
all 13419
* 198 589
s 13421
spec 342 13422 1746
spec 13420 11054 13423
spec 13410 13361 13424
= 7 272
imp 13426 89
all 13427
imp 13428 89
= 13331 13400
imp 13430 89
all 13431
imp 13432 89
imp 11371 13433
spec 13434 1 1746
spec 214 132 10938
spec 345 1 1746
spec 344 132 13437
mp 13315 13438 1746
mp 3884 13436 13439
mp 13393 13440 1746
mp 13429 13435 13441
mp 11378 13425 13442
mp 13398 1746 13443
intro 13444
* 9973 117
s 13446
* 13400 13447
= 13331 13448
imp 13449 89
all 13450
imp 13451 89
subst 1659 1 132 1746 2153
* 866 767
s 13454
* 13455 1
= 13456 5
imp 13457 89
all 13458
imp 13459 89
* 13361 11054
= 1 13394
* 11344 1
* 1 11344
= 13463 13464
spec 66 11054 1746
spec 13465 13361 13466
refl 13362
law 13468
subst 13462 13362 13461 13467 13469
* 8913 1
= 13471 13317
imp 13472 89
all 13473
imp 13474 89
= 13456 13447
imp 13476 89
all 13477
imp 13478 89
* 13447 5
= 13456 13480
imp 13481 89
all 13482
imp 13483 89
imp 13479 13484
* 1404 800
s 13486
* 13487 1
= 13488 17
imp 13489 89
all 13490
imp 13491 89
= 13488 69
imp 13493 89
all 13494
imp 13495 89
imp 13492 13496
all 13497
spec 342 8884 1746
spec 13498 13361 13499
spec 13485 11054 13500
* 8884 17
= 13502 13361
spec 13473 17 1746
mp 13503 13504 1746
intro 13505
mp 13475 13501 13506
subst 13460 13461 13362 13470 13507
subst 13452 132 1 13453 13508
mp 13398 1746 13509
intro 13510
mp 13393 13445 13511
intro 13512
dne 13513
subst 13360 13362 13366 13392 13514
intro 13515
gen 13516
mp 13352 13355 13517
intro 13518
mp 13342 1746 13519
intro 13520
gen 13521
mp 13243 1746 13522
intro 13523
dne 13524
mp 13326 1746 13525
intro 13526
gen 13527
mp 13246 13311 13528
intro 13529
dne 13530
mp 13239 1746 13531
intro 13532
gen 13533
mp 13158 13224 13534
intro 13535
dne 13536
intro 13537
intro 13538
gen 13539
mp 13173 13220 13540
mp 13161 13165 13541
intro 13542
intro 13543
gen 13544
gen 13545
mp 520 13154 13546
intro 13547
s 153
* 17 13549
+ 13550 5
* 117 13551
s 13552
= 13553 1
* 17 17
* 5 13555
* 1 13556
+ 1183 3136
+ 13557 13558
+ 51 13559
s 426
* 13561 13549
= 1 13562
= 13562 1
+ 51 3136
+ 51 1183
* 13565 13566
+ 51 3144
+ 51 5260
* 13568 13569
= 13570 1
+ 13557 3136
+ 13566 13572
* 5 12235
+ 13574 3144
+ 13569 13575
= 13576 1
+ 1183 13572
+ 51 13578
+ 5260 13575
+ 51 13580
= 13581 309
+ 13574 1
+ 5260 13583
+ 5260 1
+ 13574 13585
= 13584 13586
+ 5244 8
+ 5244 1
+ 5 13589
= 13588 13590
all 13591
spec 34 1183 1746
spec 13592 13557 13593
spec 13587 3136 13594
refl 13579
law 13596
subst 13582 13578 13559 13595 13597
+ 13569 1
+ 51 13585
= 13599 13600
+ 11789 1
= 13602 13060
all 13603
spec 23 51 1746
spec 13604 1183 13605
spec 13601 13572 13606
subst 13577 13579 13560 13598 13607
* 51 13566
* 3136 13566
+ 13609 13610
* 51 13569
* 3144 13569
+ 13612 13613
= 13614 1
+ 13566 13610
+ 13569 13613
= 13617 13599
= 13613 1
+ 3136 13557
+ 3144 1
+ 1 3144
= 13621 13622
spec 15 3136 1746
spec 13623 13557 13624
* 3136 1183
+ 12536 13626
* 3144 51
* 3144 5260
+ 13628 13629
= 13630 1
+ 3136 13626
+ 3144 13629
= 13633 13621
= 13629 1
* 1 13555
* 5 13636
* 5 12234
* 17 13638
= 13639 1
* 64 13555
spec 12545 13555 12546
* 59 13555
* 69 12234
* 1 12234
= 13644 13645
= 70 1183
spec 66 5 1746
spec 13647 1 13648
refl 13643
law 13650
subst 13646 59 64 13649 13651
= 1 13644
spec 5268 1 5269
spec 84 13555 13654
subst 13653 13643 13637 13655 13651
subst 13640 13643 13641 13652 13656
subst 13640 13641 13557 13642 13657
* 17 1183
* 5 13659
* 117 5260
* 17 13661
= 13662 70
= 13661 1
* 1183 17
* 5260 1
* 5 331
= 13666 13667
spec 85 17 6081
spec 13668 17 13669
* 70 17
* 153 117
= 13672 1035
spec 3138 1 3139
refl 13671
law 13675
subst 13673 70 1183 13674 13676
= 1 13672
spec 12475 1 12476
spec 5267 17 13679
subst 13678 13671 13659 13680 13676
subst 13664 13671 13665 13677 13681
subst 13664 13665 13636 13670 13682
refl 13660
law 13684
subst 13663 13659 13636 13683 13685
* 17 331
= 12563 13687
spec 5268 17 5269
spec 13688 1183 13689
subst 13635 13660 13637 13686 13690
subst 13635 13637 13557 13658 13691
refl 13632
law 13693
subst 13634 13626 13557 13692 13694
+ 1 13629
= 13630 13696
spec 53 3136 1746
refl 13627
law 13699
subst 13697 12536 3136 13698 13700
subst 13631 13632 13620 13695 13701
* 3144 309
+ 13628 12563
= 13703 13704
* 5250 8
+ 5253 12472
= 13706 13707
all 13708
spec 74 3136 1746
spec 13709 51 13710
spec 13705 1183 13711
subst 13619 13627 13620 13702 13712
subst 13619 13620 13572 13625 13713
refl 13616
law 13715
subst 13618 13610 13572 13714 13716
+ 1 13613
= 13614 13718
= 13612 1
* 51 51
* 51 1183
+ 13721 13722
* 51 5260
+ 13721 13724
= 13725 1
+ 51 13722
+ 51 13724
= 13728 309
spec 56 1183 1746
refl 13727
law 13731
subst 13729 13722 1183 13730 13732
+ 1 13724
= 13725 13734
spec 56 51 1746
refl 13723
law 13737
subst 13735 13721 51 13736 13738
subst 13726 13727 13566 13733 13739
* 51 309
+ 13721 55
= 13741 13742
spec 13029 51 13030
spec 13743 1183 13744
subst 13720 13723 13566 13740 13745
refl 13611
law 13747
subst 13719 13609 13566 13746 13748
subst 13615 13616 13573 13717 13749
* 13568 1
+ 55 12563
= 13751 13752
spec 11793 3136 11794
spec 13753 13566 13754
subst 13571 13611 13573 13750 13755
subst 13571 13573 13560 13608 13756
* 13565 479
* 13568 13549
= 13759 13751
= 13549 1
+ 1183 51
+ 1 5260
= 13585 13763
spec 15 1183 1746
spec 13764 51 13765
s 1183
+ 5260 51
= 1 13768
= 13768 1
+ 1183 0
s 13771
+ 5260 0
s 13773
= 13774 198
add0 1183
law 13776
refl 13772
law 13778
subst 13775 13771 1183 13777 13779
addS 1183 0
law 13781
subst 13770 13772 13767 13780 13782
refl 13762
law 13784
subst 13769 13762 13767 13783 13785
= 13549 198
refl 479
law 13788
subst 13787 70 1183 13674 13789
subst 13761 13767 13762 13786 13790
subst 13761 13762 13566 13766 13791
refl 13758
law 13793
subst 13760 479 13566 13792 13794
* 1 13549
= 13562 13796
= 13561 1
+ 3136 51
spec 13623 51 13624
s 3136
+ 3144 51
= 1 13802
= 13802 1
+ 3136 0
s 13805
+ 3144 0
s 13807
= 13808 198
add0 3136
law 13810
refl 13806
law 13812
subst 13809 13805 3136 13811 13813
addS 3136 0
law 13815
subst 13804 13806 13801 13814 13816
refl 13799
law 13818
subst 13803 13799 13801 13817 13819
= 13561 198
refl 484
law 13822
subst 13821 69 3136 3140 13823
subst 13798 13801 13799 13820 13824
subst 13798 13799 13565 13800 13825
refl 485
law 13827
subst 13797 484 13565 13826 13828
subst 13564 13758 13567 13795 13829
subst 13564 13567 13560 13757 13830
subst 13563 485 13560 13831 13828
+ 13559 51
+ 5260 3144
+ 13574 13834
+ 13835 51
= 13836 1
+ 51 13558
+ 13557 13838
+ 13574 309
+ 51 13583
= 13840 13841
* 17 12256
+ 13843 8
+ 13843 1
+ 5 13845
= 13844 13846
all 13847
spec 34 13557 1746
spec 13848 51 13849
spec 13842 13558 13850
+ 13558 51
+ 13557 13852
+ 13834 51
+ 13574 13854
= 13855 13583
= 13854 1
+ 1183 13565
+ 5260 309
= 13859 13600
spec 13592 51 13593
spec 13860 3136 13861
+ 1183 13799
+ 5260 13802
= 13864 13585
refl 13863
law 13866
subst 13865 13799 13565 13800 13867
+ 13834 1
+ 5260 13621
= 13869 13870
+ 5244 5
+ 13872 1
= 13873 13588
all 13874
spec 23 1183 1746
spec 13875 3136 13876
spec 13871 51 13877
subst 13857 13863 13858 13868 13878
subst 13857 13858 13838 13862 13879
refl 13853
law 13881
subst 13856 13852 13838 13880 13882
+ 13835 1
+ 13574 13869
= 13884 13885
+ 13843 5
+ 13887 1
= 13888 13844
all 13889
spec 23 13557 1746
spec 13890 13558 13891
spec 13886 51 13892
subst 13837 13853 13839 13883 13893
subst 13837 13839 13560 13851 13894
s 13559
= 1 13836
+ 13559 0
s 13898
+ 13835 0
s 13900
= 13901 198
add0 13559
law 13903
refl 13899
law 13905
subst 13902 13898 13559 13904 13906
addS 13559 0
law 13908
subst 13837 13899 13896 13907 13909
refl 13833
law 13911
subst 13897 13833 13896 13910 13912
= 13553 198
= 13552 1
* 1 3136
+ 13916 5
+ 1 13917
* 17 13918
* 5 3144
+ 13920 17
+ 5 13921
* 117 13922
= 13923 1
* 17 13917
+ 70 13925
* 117 13921
+ 153 13927
= 13928 1
+ 1183 13925
+ 5260 13927
= 13931 13585
= 13927 1
* 17 13916
+ 13934 69
* 117 13920
+ 13936 426
= 13937 1
+ 13557 69
+ 13574 426
= 13940 13583
refl 13939
law 13942
subst 13941 69 3136 3140 13943
+ 1 426
= 13937 13945
= 13936 1
* 17 3136
* 1 13948
* 5 12925
= 13950 59
= 12925 1
* 3136 17
spec 13688 17 13689
* 69 17
= 12931 1035
refl 13955
law 13957
subst 13956 69 3136 3140 13958
= 1 12931
* 117 70
= 1366 13961
spec 12475 5 12476
spec 13962 17 13963
subst 13960 13955 13948 13964 13958
subst 13952 13955 13953 13959 13965
subst 13952 13953 13556 13954 13966
refl 13949
law 13968
subst 13951 13948 13556 13967 13969
* 1183 3136
spec 13668 3136 13669
* 70 3136
* 153 3144
= 13974 12233
refl 13973
law 13976
subst 13975 70 1183 13674 13977
= 1 13974
spec 5267 3136 13679
subst 13979 13973 13934 13980 13977
subst 13947 13973 13971 13978 13981
subst 13947 13971 13949 13972 13982
subst 13947 13949 13557 13970 13983
refl 13935
law 13985
subst 13946 13934 13557 13984 13986
subst 13938 13939 13572 13944 13987
+ 13920 1
* 117 13989
+ 13936 331
= 13990 13991
spec 12445 13916 12446
spec 13992 5 13993
subst 13933 13935 13572 13988 13994
refl 13930
law 13996
subst 13932 13925 13572 13995 13997
+ 1 13927
= 13928 13999
refl 13926
law 14001
subst 14000 70 1183 13674 14002
subst 13929 13930 13578 13998 14003
spec 12445 1 12446
spec 11641 13917 14005
subst 13924 13926 13578 14004 14006
subst 13924 13578 13559 13595 14007
= 13552 331
= 13551 1
+ 13917 1
+ 13921 5
= 14012 1
+ 13916 13
+ 13920 8
+ 5 13989
= 14015 14016
* 17 5250
+ 14018 8
+ 14018 1
+ 5 14020
= 14019 14021
all 14022
spec 34 13916 1746
spec 14023 1 14024
spec 14017 5 14025
+ 13916 8
+ 13920 18
= 14028 13989
refl 14027
law 14030
subst 14029 8 13 11831 14031
+ 13921 1
+ 13920 25
= 14033 14034
+ 14018 5
+ 14036 1
= 14037 14019
all 14038
spec 23 13916 1746
spec 14039 5 14040
spec 14035 1 14041
subst 14013 14027 14014 14032 14042
subst 14013 14014 13918 14026 14043
= 13551 13
= 13550 1
* 5 13566
* 17 13569
= 14048 1
+ 5 13916
spec 10964 13916 10965
* 5 1183
+ 11625 14052
* 17 5260
+ 11628 14054
= 14055 1
+ 5 14052
+ 17 14054
= 14058 25
= 14054 1
* 64 17
spec 12545 17 12546
* 59 17
* 69 117
= 14064 1035
refl 14063
law 14066
subst 14065 59 64 13649 14067
= 1 14064
spec 84 17 13654
subst 14069 14063 14052 14070 14067
subst 14060 14063 14061 14068 14071
subst 14060 14061 13916 14062 14072
refl 14057
law 14074
subst 14059 14052 13916 14073 14075
+ 1 14054
= 14055 14077
refl 14053
law 14079
subst 14078 11625 5 5883 14080
subst 14056 14057 14050 14076 14081
spec 11657 1183 11658
subst 14049 14053 14050 14082 14083
subst 14049 14050 13917 14051 14084
= 13550 70
refl 480
law 14087
subst 14086 479 13566 13792 14088
subst 14046 14047 13917 14085 14089
refl 481
law 14091
subst 14045 480 13917 14090 14092
subst 14010 14011 13918 14044 14093
refl 482
law 14095
subst 14009 481 13918 14094 14096
subst 13915 13919 13559 14008 14097
refl 483
law 14099
subst 13914 482 13559 14098 14100
subst 13554 13896 13833 13913 14101
subst 13554 13833 13560 13895 14102
subst 13554 13560 485 13832 14103
gen 14104
gen 14105
gen 14106
mp 489 13548 14107
intro 14108
* 8262 5
* 8884 1
s 14111
= 14110 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
= 58 272
imp 14120 89
all 14121
spec 9670 198 1746
spec 313 1 1746
mp 313 14123 14124
= 118 132
imp 14126 89
all 14127
imp 14128 89
imp 712 191
imp 9525 14130
spec 13206 17 13207
spec 14131 117 14132
+ 198 5
= 14134 17
spec 498 5 1746
+ 6 17
= 14137 1
+ 51 13
+ 173 5
= 1 14140
= 14140 1
+ 6142 5
= 14143 1
+ 51 18
= 14145 309
refl 13060
law 14147
subst 14146 8 13 11831 14148
+ 6142 1
+ 51 25
= 14150 14151
spec 13604 5 13605
spec 14152 1 14153
subst 14144 13060 14139 14149 14154
= 14140 13
= 173 1
+ 5 51
spec 10964 51 10965
= 1 6170
= 6170 1
+ 5 0
s 14162
= 6178 198
add0 5
law 14165
refl 14163
law 14167
subst 14164 14162 5 14166 14168
addS 5 0
law 14170
subst 14161 14163 6 14169 14171
refl 14158
law 14173
subst 14160 14158 6 14172 14174
subst 14157 14158 11789 14159 14175
refl 7
law 14177
subst 14156 6 11789 14176 14178
subst 14142 13602 14139 14155 14179
subst 14141 7 14139 14180 14178
+ 309 5
spec 13604 1 13605
spec 13603 5 14183
= 14137 42
= 6 1
+ 1 51
spec 15 1 1746
spec 14 51 14188
= 1 14158
= 14158 1
+ 1 0
s 14192
= 14163 198
add0 1
law 14195
refl 14193
law 14197
subst 14194 14192 1 14196 14198
addS 1 0
law 14200
subst 14191 14193 198 14199 14201
refl 14187
law 14203
subst 14190 14187 198 14202 14204
subst 14186 14187 309 14189 14205
refl 14134
law 14207
subst 14185 198 309 14206 14208
subst 14138 14182 14139 14184 14209
subst 14138 14139 7 14181 14210
subst 14138 7 17 1746 14211
mp 14135 14136 14212
intro 14213
mp 500 14133 14214
mp 14129 14215 1746
mp 10986 14125 14216
* 9820 5
s 13471
= 14218 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
* 8262 1
* 8261 8261
* 8261 14228
s 14229
= 14227 14230
imp 14231 89
all 14232
= 309 8261
imp 14234 89
all 14235
imp 14236 89
spec 424 457 1746
= 309 645
imp 14239 89
all 14240
imp 14241 89
imp 322 14242
imp 11148 14243
spec 329 173 1746
spec 14244 272 14245
mp 11144 14246 11179
mp 9717 14247 1746
mp 14237 14238 14248
* 640 767
s 14250
* 14251 5
s 13456
= 14252 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
* 638 17
* 638 9819
* 14261 14262
+ 14263 5
* 9820 14264
= 14265 14219
imp 14266 89
all 14267
imp 14268 89
* 376 8261
* 2067 14270
+ 14271 1
spec 14258 14272 1746
* 8262 14272
* 8884 14271
s 14275
= 14274 14276
spec 14267 14271 1746
= 14265 1
* 8262 14271
+ 14280 14227
* 9820 14263
+ 14282 14218
= 14283 1
+ 14280 14230
* 9819 9819
* 9819 14286
s 14287
+ 14282 14288
= 14289 1
* 590 14271
s 14291
+ 14280 14292
* 8822 14263
s 14294
+ 14282 14295
= 14296 1
+ 8262 590
* 14298 14271
s 14299
+ 9820 8822
* 14301 14263
s 14302
* 1 14263
s 14304
= 14303 14305
= 1 8913
= 8913 1
+ 376 173
* 14309 589
s 14310
+ 638 376
* 14312 596
s 14313
= 14314 1
+ 8261 590
s 14316
= 1 14301
+ 9820 1
+ 9819 1
s 14320
= 14319 14321
spec 11 8261 1746
spec 14322 590 14323
refl 14298
law 14325
subst 14318 14298 14317 14324 14326
= 14314 198
* 14312 1
+ 648 381
= 14329 14330
+ 640 5
* 14332 1
+ 10418 59
= 14333 14334
all 14335
spec 80 376 1746
spec 14336 173 14337
spec 14331 589 14338
refl 14311
law 14340
subst 14328 14310 14316 14339 14341
subst 14315 14317 14298 14327 14342
s 3454
= 8913 14344
+ 376 17
s 14346
= 1 14312
addS 376 17
law 14349
refl 14309
law 14351
subst 14348 14309 14347 14350 14352
= 640 198
+ 638 117
= 1 14355
refl 14346
law 14357
subst 14356 14346 132 1746 14358
refl 638
law 14360
subst 14354 132 14346 14359 14361
subst 11800 14347 14309 14353 14362
refl 8884
law 14364
subst 14345 638 14309 14363 14365
subst 14308 14311 14298 14343 14366
subst 14307 8884 14298 14367 14365
refl 14300
law 14369
subst 14306 14298 8884 14368 14370
+ 14280 14291
s 14372
+ 14282 14294
s 14374
= 14375 198
= 1 14302
* 14301 1
* 9820 1
* 8822 1
+ 14379 14380
= 14378 14381
+ 14251 5
* 14383 1
* 14251 1
+ 14385 59
= 14384 14386
all 14387
spec 80 8262 1746
spec 14388 590 14389
spec 14382 14271 14390
refl 14299
law 14392
subst 14377 14299 14372 14391 14393
refl 14373
law 14395
subst 14376 14372 14299 14394 14396
addS 14280 14291
law 14398
subst 14297 14373 14300 14397 14399
subst 14297 14300 14276 14371 14400
+ 14282 198
= 14289 14402
= 1 14294
= 14294 1
* 173 2067
* 589 14270
* 14406 14407
* 596 14262
* 1 14409
= 14410 14287
* 376 14261
= 1 14412
= 14412 1
* 173 5
* 376 14415
* 376 17
* 638 14417
= 14418 648
refl 14416
law 14420
subst 14419 14415 589 1746 14421
+ 13920 5260
+ 3136 14423
+ 5 14424
= 1 14418
= 14418 1
+ 5 3136
* 6144 14428
* 6200 12237
= 14430 1
+ 14428 14423
+ 12237 1
+ 17 13621
= 14433 14434
spec 11532 3136 11533
spec 14435 14423 14436
* 51 14428
* 117 14428
+ 14438 14439
* 51 12237
* 132 12237
+ 14441 14442
= 14443 1
+ 14428 14439
+ 12237 14442
= 14446 14433
= 14442 1
+ 5260 13920
+ 1 5244
= 13589 14450
spec 15 5260 1746
spec 14451 13920 14452
* 117 3136
+ 153 14454
* 132 3144
+ 151 14456
= 14457 1
+ 5260 14454
+ 5244 14456
= 14460 13589
= 14456 1
* 5 426
* 17 5242
= 14464 70
refl 14463
law 14466
subst 14465 426 3144 12632 14467
* 5260 17
spec 5264 17 5270
* 153 17
* 151 117
= 14472 1035
refl 14471
law 14474
subst 14473 153 5260 5276 14475
= 1 14472
spec 5282 17 5289
subst 14477 14471 14454 14478 14475
subst 14462 14471 14469 14476 14479
subst 14462 14469 14463 14470 14480
subst 14462 14463 13920 14468 14481
refl 14459
law 14483
subst 14461 14454 13920 14482 14484
+ 1 14456
= 14457 14486
refl 14455
law 14488
subst 14487 153 5260 5276 14489
subst 14458 14459 14449 14485 14490
* 132 25
+ 151 1102
= 14492 14493
* 272 8
+ 5283 1196
= 14495 14496
all 14497
spec 74 117 1746
spec 14498 5 14499
spec 14494 3136 14500
subst 14448 14455 14449 14491 14501
subst 14448 14449 14423 14453 14502
refl 14445
law 14504
subst 14447 14439 14423 14503 14505
+ 1 14442
= 14443 14507
= 14441 1
* 51 3136
+ 238 14510
+ 2700 13004
= 14512 1
+ 5 14510
+ 17 13004
= 14515 25
spec 56 3136 1746
refl 14514
law 14518
subst 14516 14510 3136 14517 14519
+ 1 13004
= 14512 14521
refl 14511
law 14523
subst 14522 238 5 13018 14524
subst 14513 14514 14428 14520 14525
spec 13025 3136 13031
subst 14509 14511 14428 14526 14527
refl 14440
law 14529
subst 14508 14438 14428 14528 14530
subst 14444 14445 14432 14506 14531
spec 13125 14428 13126
subst 14431 14440 14432 14532 14533
subst 14431 14432 14425 14437 14534
* 6144 14415
* 6200 14417
= 14537 13123
= 14417 1
* 6142 5
* 6144 17
= 14541 1
+ 238 69
+ 2700 426
= 14544 1
+ 5 69
+ 17 426
= 14547 25
refl 14546
law 14549
subst 14548 69 3136 3140 14550
= 14544 13945
refl 14543
law 14553
subst 14552 238 5 13018 14554
subst 14545 14546 14428 14551 14555
= 13105 13108
spec 11793 17 11794
spec 14557 5 14558
subst 14542 14543 14428 14556 14559
= 14417 1183
refl 14415
law 14562
subst 14561 173 6142 6190 14563
subst 14539 14540 14428 14560 14564
refl 14536
law 14566
subst 14538 14415 14428 14565 14567
* 1 14417
= 14418 14569
subst 14570 376 6144 12606 14421
subst 14427 14536 14429 14568 14571
subst 14427 14429 14425 14535 14572
subst 14426 14416 14425 14573 14421
+ 5 5260
* 6142 14575
+ 17 5244
* 6144 14577
= 14578 1
+ 3136 13920
+ 14575 14580
+ 3144 14018
+ 14577 14582
= 14583 1
+ 5260 14580
+ 5 14585
+ 5244 14582
+ 17 14587
= 14588 25
= 14587 1
+ 3136 14449
+ 5244 14018
+ 3144 14592
= 14593 13621
refl 14591
law 14595
subst 14594 14449 14423 14453 14596
+ 5244 13621
+ 3144 13589
= 14598 14599
+ 874 8
+ 874 1
+ 5 14602
= 14601 14603
all 14604
spec 34 5260 1746
spec 14605 3136 14606
spec 14600 13920 14607
subst 14590 14591 14424 14597 14608
refl 14586
law 14610
subst 14589 14585 14424 14609 14611
+ 14577 1
+ 17 13589
= 14613 14614
spec 11532 5260 11533
spec 14615 14580 14616
subst 14584 14586 14425 14612 14617
* 51 14575
* 17 14575
+ 14619 14620
* 51 14577
* 117 14577
+ 14622 14623
= 14624 1
+ 14575 14620
+ 14577 14623
= 14627 14613
= 14623 1
+ 69 14054
* 117 5244
+ 426 14631
= 14632 1
+ 3136 14054
+ 3144 14631
= 14635 13621
= 14631 1
* 3136 117
spec 13688 117 13689
* 426 132
= 14640 2396
refl 14064
law 14642
subst 14641 69 3136 3140 14643
= 1 14640
spec 13962 117 13963
subst 14645 14064 14054 14646 14643
subst 14637 14064 14638 14644 14647
subst 14637 14638 13920 14639 14648
refl 14634
law 14650
subst 14636 14054 13920 14649 14651
+ 1 14631
= 14632 14653
refl 14630
law 14655
subst 14654 69 3136 3140 14656
subst 14633 14634 14580 14652 14657
* 117 25
+ 426 331
= 14659 14660
spec 12445 5 12446
spec 14661 5260 14662
subst 14629 14630 14580 14658 14663
refl 14626
law 14665
subst 14628 14620 14580 14664 14666
+ 1 14623
= 14624 14668
= 14622 1
+ 238 13724
* 51 5244
+ 2700 14672
= 14673 1
+ 5 13724
+ 17 14672
= 14676 25
spec 56 5260 1746
refl 14675
law 14679
subst 14677 13724 5260 14678 14680
+ 1 14672
= 14673 14682
refl 14671
law 14684
subst 14683 238 5 13018 14685
subst 14674 14675 14575 14681 14686
spec 13025 5260 13031
subst 14670 14671 14575 14687 14688
refl 14621
law 14690
subst 14669 14619 14575 14689 14691
subst 14625 14626 14581 14667 14692
spec 14557 14575 14558
subst 14579 14621 14581 14693 14694
subst 14579 14581 14425 14618 14695
* 6142 2067
* 6144 14261
= 14698 13105
= 14261 1
* 6144 5
* 6200 17
= 14702 1
+ 238 153
+ 2700 151
= 14705 1
+ 5 153
+ 17 151
= 14708 25
refl 14707
law 14710
subst 14709 153 5260 5276 14711
+ 1 151
= 14705 14713
refl 14704
law 14715
subst 14714 238 5 13018 14716
subst 14706 14707 14575 14712 14717
spec 13125 5 13126
subst 14703 14704 14575 14718 14719
= 14261 1183
refl 2067
law 14722
subst 14721 376 6144 12606 14723
subst 14700 14701 14575 14720 14724
refl 14697
law 14726
subst 14699 2067 14575 14725 14727
* 1 14261
= 14412 14729
refl 14406
law 14731
subst 14730 173 6142 6190 14732
subst 14414 14697 14576 14728 14733
subst 14414 14576 14425 14696 14734
subst 14414 14425 14416 14574 14735
subst 14414 14416 8261 14422 14736
subst 14413 14406 8261 14737 14732
* 9819 1
= 14739 14287
= 1 14409
= 14409 1
* 589 376
* 14743 8261
* 596 638
* 14745 9819
* 1 9819
= 14746 14747
= 1844 3454
spec 66 589 1746
spec 14749 376 14750
refl 14744
law 14752
subst 14748 14743 8261 14751 14753
= 1 14746
* 14745 1
* 596 648
= 14756 14757
* 767 5
* 14759 1
* 767 59
= 14760 14761
all 14762
spec 86 589 1746
spec 14763 376 14764
spec 14758 8261 14765
subst 14755 14744 14407 14766 14753
subst 14742 14744 14228 14754 14767
refl 14407
law 14769
subst 14741 14407 14228 14768 14770
refl 14229
law 14772
subst 14740 14228 14407 14771 14773
subst 14411 8261 14406 14738 14774
* 14261 1
* 8822 14776
* 14412 1844
= 14777 14778
* 8868 59
* 645 2036
= 14780 14781
all 14782
* 7238 59
* 1008 70
= 14784 14785
all 14786
all 14787
spec 432 173 1746
spec 14788 589 14789
spec 14783 2067 14790
spec 14779 14270 14791
subst 14405 14408 14229 14775 14792
refl 14291
law 14794
subst 14404 14291 14229 14793 14795
refl 14285
law 14797
subst 14403 14229 14291 14796 14798
subst 14290 14293 14276 14401 14799
+ 14282 1
= 14283 14801
refl 14281
law 14803
subst 14802 14227 14230 1746 14804
subst 14284 14285 14276 14800 14805
+ 14263 1
* 9820 14807
+ 14282 14379
= 14808 14809
* 14251 8
+ 14252 14385
= 14811 14812
all 14813
spec 74 8262 1746
spec 14814 14271 14815
spec 14810 1 14816
subst 14279 14281 14276 14806 14817
mp 14277 14278 14818
intro 14819
mp 14269 14273 14820
intro 14821
mp 14260 1746 14822
intro 14823
gen 14824
mp 14233 14249 14825
intro 14826
dne 14827
mp 14226 1746 14828
intro 14829
gen 14830
mp 14122 14217 14831
intro 14832
dne 14833
mp 14119 1746 14834
intro 14835
gen 14836
mp 455 1746 14837
intro 14838
dne 14839
intro 14840
intro 14841
intro 14842
intro 14843
gen 14844
gen 14845
gen 14846
gen 14847
mp 478 14109 14848
intro 14849
* 5242 69
= 14851 1
* 117 83
* 117 69
* 132 14854
= 14855 1
* 117 12544
* 151 153
= 1 14858
spec 5282 70 5289
refl 428
law 14861
subst 14859 428 14857 14860 14862
= 14855 1102
= 14854 1
* 17 153
= 1 14866
= 14866 1
= 14866 70
refl 12544
law 14870
subst 14869 70 1183 13674 14871
subst 14868 14052 13916 14073 14872
subst 14867 12544 13916 14873 14871
* 17 64
= 14454 1
* 1 69
= 14463 59
refl 14877
law 14879
subst 14878 69 3136 3140 14880
* 1183 5
spec 13668 5 13669
* 70 5
= 14471 1183
refl 14884
law 14886
subst 14885 70 1183 13674 14887
= 1 14471
spec 5267 5 13679
subst 14889 14884 14875 14890 14887
subst 14876 14884 14882 14888 14891
subst 14876 14882 14877 14883 14892
subst 14876 14877 13916 14881 14893
= 14854 331
refl 83
law 14896
subst 14895 59 64 13649 14897
subst 14865 14875 13916 14894 14898
subst 14865 13916 12544 14874 14899
refl 14853
law 14901
subst 14864 83 12544 14900 14902
subst 14856 14857 428 14863 14903
spec 12940 59 12941
subst 14852 14853 428 14904 14905
gen 14906
gen 14907
gen 14908
gen 14909
mp 433 14850 14910
intro 14911
spec 415 1 1746
mp 322 14913 1746
* 173 1
* 17 13555
s 14916
= 14915 14917
imp 14918 89
all 14919
imp 14920 89
s 59
* 6 14922
= 14923 419
spec 14919 14922 1746
s 64
* 198 14926
* 1 1
* 1 14928
s 14929
= 14927 14930
subst 1685 5 198 1746 2095
* 6 5
s 14933
* 8502 14934
= 14935 1
+ 14928 14929
+ 14928 14937
+ 14928 14938
+ 1 14939
+ 1 14940
+ 1 14941
+ 51 14942
+ 51 14943
* 198 198
* 198 14945
s 14946
* 6 6
* 6 14948
s 14949
= 1 14950
= 14950 1
+ 14943 51
+ 417 418
+ 417 14954
+ 417 14955
+ 5 14956
+ 5 14957
+ 5 14958
+ 51 14959
+ 14960 51
= 14961 1
+ 14942 51
+ 51 14963
+ 14959 51
+ 51 14965
= 14966 309
= 14965 1
+ 51 14941
+ 1 14969
spec 13061 14941 13063
+ 14941 51
+ 1 14972
+ 14958 51
+ 5 14974
= 14975 8
= 14974 1
+ 51 14940
+ 1 14978
spec 13061 14940 13063
+ 14940 51
+ 1 14981
+ 14957 51
+ 5 14983
= 14984 8
= 14983 1
+ 51 14939
+ 1 14987
spec 13061 14939 13063
+ 14939 51
+ 1 14990
+ 14956 51
+ 5 14992
= 14993 8
= 14992 1
+ 51 14938
+ 14928 14996
+ 417 309
+ 417 1
+ 51 14999
= 14998 15000
+ 13555 8
+ 13555 1
+ 5 15003
= 15002 15004
all 15005
spec 34 14928 1746
spec 15006 51 15007
spec 15001 14938 15008
+ 14938 51
+ 14928 15010
+ 14955 51
+ 417 15012
= 15013 14999
= 15012 1
+ 51 14937
+ 14928 15016
spec 15001 14937 15008
+ 14937 51
+ 14928 15019
+ 14954 51
+ 417 15021
= 15022 14999
= 15021 1
+ 51 14929
+ 14928 15025
spec 15001 14929 15008
+ 14929 51
+ 14928 15028
+ 418 51
+ 417 15030
= 15031 14999
+ 418 1
+ 1 418
= 15033 15034
spec 15 14929 1746
spec 15035 51 15036
refl 15029
law 15038
subst 15032 15028 15025 15037 15039
+ 14954 1
+ 417 15033
= 15041 15042
+ 13555 5
+ 15044 1
= 15045 15002
all 15046
spec 23 14928 1746
spec 15047 14929 15048
spec 15043 51 15049
subst 15024 15029 15026 15040 15050
subst 15024 15026 15016 15027 15051
refl 15020
law 15053
subst 15023 15019 15016 15052 15054
+ 14955 1
+ 417 15041
= 15056 15057
spec 15047 14937 15048
spec 15058 51 15059
subst 15015 15020 15017 15055 15060
subst 15015 15017 14996 15018 15061
refl 15011
law 15063
subst 15014 15010 14996 15062 15064
+ 14956 1
+ 417 15056
= 15066 15067
spec 15047 14938 15048
spec 15068 51 15069
subst 14995 15011 14997 15065 15070
subst 14995 14997 14987 15009 15071
refl 14991
law 15073
subst 14994 14990 14987 15072 15074
+ 14957 1
+ 5 15066
= 15076 15077
spec 22 14939 11574
spec 15078 51 15079
subst 14986 14991 14988 15075 15080
subst 14986 14988 14978 14989 15081
refl 14982
law 15083
subst 14985 14981 14978 15082 15084
+ 14958 1
+ 5 15076
= 15086 15087
spec 22 14940 11574
spec 15088 51 15089
subst 14977 14982 14979 15085 15090
subst 14977 14979 14969 14980 15091
refl 14973
law 15093
subst 14976 14972 14969 15092 15094
+ 14959 1
+ 5 15086
= 15096 15097
spec 22 14941 11574
spec 15098 51 15099
subst 14968 14973 14970 15095 15100
subst 14968 14970 14943 14971 15101
refl 14964
law 15103
subst 14967 14963 14943 15102 15104
+ 14960 1
+ 51 15096
= 15106 15107
spec 13604 14942 13605
spec 15108 51 15109
subst 14962 14964 14944 15105 15110
s 14943
= 1 14961
+ 14943 0
s 15114
+ 14960 0
s 15116
= 15117 198
add0 14943
law 15119
refl 15115
law 15121
subst 15118 15114 14943 15120 15122
addS 14943 0
law 15124
subst 14962 15115 15112 15123 15125
refl 14953
law 15127
subst 15113 14953 15112 15126 15128
= 14950 198
= 14949 1
+ 1 14928
+ 1 15132
+ 51 15133
* 309 15134
+ 5 417
+ 5 15136
+ 51 15137
* 11789 15138
= 15139 1
+ 1 14938
+ 15134 15141
+ 5 14955
+ 15138 15143
= 15144 1
+ 15133 15141
+ 51 15146
+ 15137 15143
+ 51 15148
= 15149 309
= 15148 1
+ 15132 15141
+ 1 15152
+ 15136 15143
+ 5 15154
= 15155 8
= 15154 1
+ 14928 15141
+ 1 15158
+ 417 15143
+ 5 15160
= 15161 8
+ 417 8
+ 5 14999
= 15163 15164
spec 15006 1 15007
spec 15165 14938 15166
refl 15159
law 15168
subst 15162 15158 14940 15167 15169
+ 15136 1
= 15171 15164
spec 22 14928 11574
spec 15172 15141 15173
subst 15157 15159 14941 15170 15174
refl 15153
law 15176
subst 15156 15152 14941 15175 15177
+ 15137 1
+ 5 15171
= 15179 15180
spec 22 15132 11574
spec 15181 15141 15182
subst 15151 15153 14942 15178 15183
refl 15147
law 15185
subst 15150 15146 14942 15184 15186
+ 15138 1
+ 51 15179
= 15188 15189
spec 13604 15133 13605
spec 15190 15141 15191
subst 15145 15147 14943 15187 15192
* 51 15134
* 1 15134
+ 15194 15195
* 51 15138
* 5 15138
+ 15197 15198
= 15199 1
+ 15134 15195
+ 15138 15198
= 15202 15188
= 15198 1
* 1 15133
+ 52 15205
* 5 15137
+ 11625 15207
= 15208 1
+ 1 15205
+ 5 15207
= 15211 8
= 15207 1
* 1 15132
+ 14928 15214
* 5 15136
+ 417 15216
= 15217 14999
* 5 8
+ 417 59
= 15219 15220
spec 73 1 11678
spec 15221 14928 15222
refl 15215
law 15224
subst 15218 15214 14937 15223 15225
spec 15221 15132 15222
subst 15213 15215 14938 15226 15227
refl 15210
law 15229
subst 15212 15205 14938 15228 15230
+ 1 15207
= 15208 15232
refl 15206
law 15234
subst 15233 52 1 11686 15235
subst 15209 15210 15141 15231 15236
spec 11693 15133 11694
subst 15204 15206 15141 15237 15238
refl 15201
law 15240
subst 15203 15195 15141 15239 15241
+ 1 15198
= 15199 15243
= 15197 1
* 51 15133
+ 13721 15246
* 51 15137
+ 13721 15248
= 15249 1
+ 51 15246
+ 51 15248
= 15252 309
= 15248 1
* 51 15132
+ 55 15255
* 51 15136
+ 238 15257
= 15258 1
+ 1 15255
+ 5 15257
= 15261 8
= 15257 1
* 51 14928
+ 55 15264
* 51 417
+ 238 15266
= 15267 1
+ 1 15264
+ 5 15266
= 15270 8
spec 56 14928 1746
refl 15269
law 15273
subst 15271 15264 14928 15272 15274
+ 1 15266
= 15267 15276
refl 15265
law 15278
subst 15277 55 1 2101 15279
subst 15268 15269 15132 15275 15280
spec 13029 1 13030
spec 13028 14928 15282
subst 15263 15265 15132 15281 15283
refl 15260
law 15285
subst 15262 15255 15132 15284 15286
+ 1 15257
= 15258 15288
refl 15256
law 15290
subst 15289 55 1 2101 15291
subst 15259 15260 15133 15287 15292
spec 13028 15132 15282
subst 15254 15256 15133 15293 15294
refl 15251
law 15296
subst 15253 15246 15133 15295 15297
+ 1 15248
= 15249 15299
refl 15247
law 15301
subst 15300 13721 51 13736 15302
subst 15250 15251 15134 15298 15303
spec 13743 15133 13744
subst 15245 15247 15134 15304 15305
refl 15196
law 15307
subst 15244 15194 15134 15306 15308
subst 15200 15201 15142 15242 15309
spec 11793 1 11794
spec 11792 15134 15311
subst 15140 15196 15142 15310 15312
subst 15140 15142 14943 15193 15313
* 309 14945
* 11789 14948
= 15316 11790
= 14948 1
* 309 309
* 11789 11789
= 15320 1
+ 309 15132
spec 13603 15132 14183
* 1 309
+ 13741 15324
* 51 11789
* 5 11789
+ 15326 15327
= 15328 1
+ 309 15324
+ 11789 15327
= 15331 13602
= 15327 1
+ 52 14928
+ 11625 417
+ 1 417
= 15335 15336
refl 15334
law 15338
subst 15337 52 1 11686 15339
spec 11693 1 11694
subst 15333 15334 15132 15340 15341
refl 15330
law 15343
subst 15332 15324 15132 15342 15344
+ 1 15327
= 15328 15346
= 15326 1
+ 13721 238
= 15349 1
+ 51 55
+ 51 238
= 15352 309
refl 15351
law 15354
subst 15353 55 1 2101 15355
+ 1 238
= 15349 15357
refl 13742
law 15359
subst 15358 13721 51 13736 15360
subst 15350 15351 309 15356 15361
spec 13743 1 13744
subst 15348 13742 309 15362 15363
refl 15325
law 15365
subst 15347 13741 309 15364 15366
subst 15329 15330 15322 15345 15367
spec 11792 309 15311
subst 15321 15325 15322 15368 15369
subst 15321 15322 15134 15323 15370
* 309 198
* 11789 6
= 15373 11790
refl 15372
law 15375
subst 15374 198 309 14206 15376
* 1 6
= 14948 15378
refl 14945
law 15380
subst 15379 198 309 14206 15381
subst 15318 15372 15319 15377 15382
subst 15318 15319 15134 15371 15383
refl 15315
law 15385
subst 15317 14945 15134 15384 15386
* 1 14948
= 14949 15388
refl 14946
law 15390
subst 15389 198 309 14206 15391
subst 15131 15315 15135 15387 15392
subst 15131 15135 14943 15314 15393
refl 14947
law 15395
subst 15130 14946 14943 15394 15396
subst 14952 15112 14953 15129 15397
subst 14952 14953 14944 15111 15398
subst 14951 14947 14944 15399 15396
+ 51 309
+ 51 15132
* 15401 15402
+ 51 11789
+ 51 15136
* 15404 15405
= 15406 1
+ 1 15141
+ 51 15408
+ 15402 15409
+ 5 15143
+ 51 15411
+ 15405 15412
= 15413 1
+ 15132 15409
+ 51 15415
+ 15136 15412
+ 51 15417
= 15418 309
= 15417 1
+ 14928 15409
+ 1 15421
+ 417 15412
+ 5 15423
= 15424 8
= 15423 1
+ 14928 15408
+ 51 15427
+ 417 15411
+ 51 15429
= 15430 309
= 15429 1
spec 15165 15141 15166
subst 15432 15159 14941 15170 15433
refl 15428
law 15435
subst 15431 15427 14941 15434 15436
spec 15001 15408 15008
subst 15426 15428 14969 15437 15438
refl 15422
law 15440
subst 15425 15421 14969 15439 15441
spec 15172 15409 15173
subst 15420 15422 14970 15442 15443
subst 15420 14970 14943 14971 15444
refl 15416
law 15446
subst 15419 15415 14943 15445 15447
+ 15405 1
+ 51 15171
= 15449 15450
spec 13604 15132 13605
spec 15451 15409 15452
subst 15414 15416 14944 15448 15453
* 51 15402
* 309 15402
+ 15455 15456
* 51 15405
* 11789 15405
+ 15458 15459
= 15460 1
+ 15402 15456
+ 15405 15459
= 15463 15449
= 15459 1
+ 1 14937
+ 15402 15466
+ 5 14954
+ 15405 15468
= 15469 1
+ 15132 15466
+ 51 15471
+ 15136 15468
+ 51 15473
= 15474 309
= 15473 1
+ 14928 15466
+ 1 15477
+ 417 15468
+ 5 15479
= 15480 8
spec 15165 14937 15166
refl 15478
law 15483
subst 15481 15477 15141 15482 15484
spec 15172 15466 15173
subst 15476 15478 15408 15485 15486
refl 15472
law 15488
subst 15475 15471 15408 15487 15489
spec 15451 15466 15452
subst 15470 15472 15409 15490 15491
* 1 15402
+ 15455 15493
* 5 15405
+ 15458 15495
= 15496 1
+ 15402 15493
+ 15405 15495
= 15499 15449
= 15495 1
+ 52 15214
+ 11625 15216
= 15503 1
+ 1 15214
+ 5 15216
= 15506 8
refl 15505
law 15508
subst 15507 15214 14937 15223 15509
+ 1 15216
= 15503 15511
refl 15502
law 15513
subst 15512 52 1 11686 15514
subst 15504 15505 15466 15510 15515
spec 11693 15132 11694
subst 15501 15502 15466 15516 15517
refl 15498
law 15519
subst 15500 15493 15466 15518 15520
+ 1 15495
= 15496 15522
= 15458 1
+ 13721 15255
+ 13721 15257
= 15526 1
+ 51 15255
+ 51 15257
= 15529 309
refl 15528
law 15531
subst 15530 15255 15132 15284 15532
= 15526 15288
refl 15525
law 15535
subst 15534 13721 51 13736 15536
subst 15527 15528 15402 15533 15537
spec 13743 15132 13744
subst 15524 15525 15402 15538 15539
refl 15494
law 15541
subst 15523 15455 15402 15540 15542
subst 15497 15498 15467 15521 15543
spec 11792 15402 15311
subst 15465 15494 15467 15544 15545
subst 15465 15467 15409 15492 15546
refl 15462
law 15548
subst 15464 15456 15409 15547 15549
+ 1 15459
= 15460 15551
refl 15457
law 15553
subst 15552 15455 15402 15540 15554
subst 15461 15462 15410 15550 15555
* 15404 1
+ 55 11790
= 15557 15558
spec 11793 309 11794
spec 15559 15402 15560
subst 15407 15457 15410 15556 15561
subst 15407 15410 14944 15454 15562
* 198 1
s 15564
* 15401 15565
* 15404 14934
= 15567 15557
= 14934 1
+ 15132 51
+ 15136 51
= 15571 1
+ 51 14928
+ 1 15573
spec 13061 14928 13063
+ 14928 51
+ 1 15576
+ 417 51
+ 5 15578
= 15579 8
= 14999 15336
spec 15 14928 1746
spec 15581 51 15582
refl 15577
law 15584
subst 15580 15576 15573 15583 15585
spec 15172 51 15173
subst 15572 15577 15574 15586 15587
subst 15572 15574 15402 15575 15588
s 15132
= 1 15571
+ 15132 0
s 15592
+ 15136 0
s 15594
= 15595 198
add0 15132
law 15597
refl 15593
law 15599
subst 15596 15592 15132 15598 15600
addS 15132 0
law 15602
subst 15572 15593 15590 15601 15603
refl 15570
law 15605
subst 15591 15570 15590 15604 15606
= 14934 198
= 14933 1
* 309 1
* 11789 5
= 15611 1
+ 55 14928
+ 238 417
= 15614 15336
refl 15613
law 15616
subst 15615 55 1 2101 15617
spec 11792 1 15311
subst 15612 15613 15132 15618 15619
= 14933 64
refl 15564
law 15622
subst 15621 198 309 14206 15623
subst 15609 15610 15132 15620 15624
refl 15565
law 15626
subst 15608 15564 15132 15625 15627
subst 15569 15590 15570 15607 15628
subst 15569 15570 15402 15589 15629
refl 15566
law 15631
subst 15568 15565 15402 15630 15632
* 1 14934
= 14935 15634
s 198
= 8502 1
+ 309 51
+ 11789 51
= 15639 1
+ 51 14187
+ 51 14158
= 15642 309
refl 15641
law 15644
subst 15643 14187 309 14189 15645
spec 13603 51 14183
subst 15640 15641 15401 15646 15647
s 309
= 1 15639
+ 309 0
s 15651
+ 11789 0
s 15653
= 15654 198
add0 309
law 15656
refl 15652
law 15658
subst 15655 15651 309 15657 15659
addS 309 0
law 15661
subst 15640 15652 15649 15660 15662
refl 15638
law 15664
subst 15650 15638 15649 15663 15665
= 8502 198
refl 15636
law 15668
subst 15667 198 309 14206 15669
subst 15637 15649 15638 15666 15670
subst 15637 15638 15401 15648 15671
* 15636 15565
refl 15673
law 15674
subst 15635 15636 15401 15672 15675
subst 14936 15566 15403 15633 15676
subst 14936 15403 14944 15563 15677
subst 14936 14944 14947 15400 15678
subst 14931 198 5 14932 15679
mp 14924 14925 15680
intro 15681
mp 14921 1746 15682
intro 15683
gen 15684
mp 201 14914 15685
intro 15686
dne 15687
intro 15688
gen 15689
mp 425 14912 15690
intro 15691
mp 322 2759 1746
mp 2238 15693 2162
intro 15694
mp 197 2756 15695
intro 15696
gen 15697
mp 416 15692 15698
intro 15699
imp 403 89
all 15701
= 10213 17
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 693 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
* 198 5
spec 393 15713 1746
spec 15712 17 15714
imp 701 89
all 15716
imp 15717 89
spec 15716 1 1746
imp 10220 701
* 458 1
+ 15721 5
= 15722 589
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 7986 15727
imp 15728 89
imp 15729 7995
all 15730
= 396 596
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 262 15736
imp 15737 89
= 596 264
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 262 15743
imp 15744 89
imp 15738 15745
all 15746
all 15747
spec 407 117 1746
spec 15748 17 15749
spec 15731 5 15750
spec 15720 1 15751
mp 403 15752 1746
mp 271 15719 15753
intro 15754
mp 15718 1746 15755
intro 15756
gen 15757
mp 15702 15715 15758
intro 15759
dne 15760
gen 15761
gen 15762
gen 15763
mp 414 15700 15764
intro 15765
mp 402 1746 10359
intro 15767
dne 15768
mp 262 1746 15769
mp 400 1746 1746
intro 15771
intro 15772
mp 402 1746 15773
intro 15774
dne 15775
spec 541 1 1746
= 1 10372
subst 15778 396 132 1746 10380
subst 4653 396 264 10381 15779
mp 265 15777 15780
intro 15781
mp 543 1746 15782
intro 15783
gen 15784
mp 399 15776 15785
intro 15786
dne 15787
mp 268 15770 15788
intro 15789
intro 15790
gen 15791
gen 15792
gen 15793
gen 15794
mp 408 15766 15795
intro 15796
= 382 173
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 380 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 392 15807
all 15808
= 7 173
imp 15810 89
all 15811
imp 15812 89
+ 14915 5
= 15814 0
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 15813 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
ind 392
+ 58 0
= 15826 0
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 313 15831
imp 15832 89
spec 15822 0 1746
mp 313 1746 14124
* 198 0
+ 15836 0
= 15837 0
spec 15828 0 1746
* 6 0
+ 15840 0
= 15841 1
mul0 198
law 15843
add0 15836
law 15845
subst 15842 15836 0 15844 15846
mp 15838 15839 15847
intro 15848
mp 15830 15835 15849
intro 15850
mp 15833 15834 15851
intro 15852
mp 15824 15825 15853
+ 648 5
= 15855 376
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 13228 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
mp 386 1746 1746
intro 15866
intro 15867
mp 388 1746 15868
intro 15869
dne 15870
+ 10418 5
= 15872 638
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 13315 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
= 6 376
imp 15883 89
= 8200 638
imp 15885 89
all 15886
imp 15887 89
+ 648 173
= 15889 376
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 15888 15894
imp 15895 89
spec 15880 6 1746
imp 14157 89
= 8205 5
imp 15899 89
all 15900
imp 15901 89
imp 15898 15902
imp 7434 15903
spec 215 6 1746
spec 15904 376 15905
mp 9546 15906 1746
mp 15884 15907 1746
mp 15888 1746 15908
+ 381 6
= 15910 173
spec 15891 1 1746
+ 645 173
= 15913 1
s 382
s 10402
= 15916 198
refl 15915
law 15918
subst 15917 382 17 1746 15919
addS 381 5
law 15921
subst 15914 15915 173 15920 15922
mp 15911 15912 15923
intro 15924
mp 15893 15909 15925
intro 15926
mp 15896 15897 15927
intro 15928
mp 15882 1746 15929
intro 15930
+ 648 0
= 15932 376
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 11148 15937
imp 15938 89
spec 15880 0 1746
spec 313 117 1746
mp 11148 1746 15941
* 376 198
+ 15943 0
= 15944 173
spec 15934 198 1746
+ 10841 0
= 15947 1
+ 381 376
= 10682 1
+ 64 1
+ 64 173
= 15951 15952
= 1 638
= 1 173
refl 6
law 15956
subst 15955 6 376 1746 15957
refl 376
law 15959
subst 15954 376 6 15958 15960
+ 58 6
refl 15962
law 15963
subst 15953 6 376 15961 15964
subst 15950 15910 173 15923 15965
mulS 376 1
law 15967
add0 15943
law 15969
subst 15948 15943 15949 15968 15970
subst 15948 15949 173 15966 15971
mp 15945 15946 15972
intro 15973
mp 15936 15942 15974
intro 15975
mp 15939 15940 15976
intro 15977
mp 15882 1746 15978
intro 15979
mp 15884 15931 15980
intro 15981
dne 15982
mp 15882 1746 15983
intro 15984
gen 15985
mp 385 15871 15986
intro 15987
dne 15988
intro 15989
mp 388 1746 10572
intro 15991
dne 15992
mp 380 15990 15993
mp 15865 1746 15994
intro 15995
gen 15996
mp 391 1746 15997
intro 15998
dne 15999
intro 16000
gen 16001
mp 15809 15854 16002
gen 16003
mp 394 15797 16004
intro 16005
= 8 376
imp 16007 89
all 16008
imp 16009 89
imp 16010 361
imp 322 16011
all 16012
imp 16013 365
imp 16014 89
imp 16015 89
imp 322 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 373 16021
all 16022
imp 221 89
all 16024
imp 16025 89
imp 16026 361
imp 322 16027
all 16028
imp 16029 205
imp 16030 89
imp 16031 89
imp 322 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
ind 373
= 59 173
imp 16039 89
all 16040
imp 16041 89
imp 16026 16042
imp 322 16043
all 16044
imp 107 89
imp 16045 16046
imp 16047 89
imp 16048 89
imp 313 16049
imp 16050 89
spec 16035 198 1746
= 309 0
imp 16053 89
all 16054
imp 16055 89
spec 186 0 1746
imp 113 322
imp 318 16058
all 16059
spec 130 51 1746
spec 16060 1 16061
spec 16059 0 16062
mp 322 16063 1746
mp 16026 16064 1746
mp 16056 16057 16065
intro 16066
dne 16067
intro 16068
intro 16069
gen 16070
mp 16045 1746 16071
mp 107 16072 10195
intro 16073
mp 16048 15835 16074
intro 16075
mp 16051 16052 16076
intro 16077
mp 16037 16038 16078
= 8 638
imp 16080 89
all 16081
imp 16082 89
imp 16083 361
imp 322 16084
all 16085
imp 712 89
imp 16086 16087
imp 16088 89
imp 16089 89
imp 322 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
* 5 173
= 309 16096
imp 16097 89
all 16098
imp 16099 89
* 17 376
= 59 16101
imp 16102 89
all 16103
imp 16104 89
imp 16010 16105
imp 322 16106
all 16107
= 118 16096
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 16108 16113
imp 16114 89
imp 16115 89
imp 16100 16116
imp 16117 89
spec 16093 15378 1746
= 309 173
imp 16120 89
all 16121
imp 16122 89
spec 328 6 7201
mp 322 16124 1746
spec 313 5 1746
mp 16123 16125 16126
mp 16100 1746 16127
imp 15955 89
= 70 117
imp 16130 89
all 16131
imp 16132 89
= 70 153
imp 16134 89
all 16135
imp 16136 89
imp 16133 16137
spec 342 1 1746
spec 341 5 16139
spec 16138 173 16140
imp 441 493
imp 322 16142
spec 16143 1 1746
mp 322 16144 1746
spec 344 17 13437
spec 214 173 10938
mp 16010 16147 1746
mp 16129 16148 1746
mp 380 16146 16149
mp 357 16145 16150
mp 361 16141 16151
mp 16105 1746 16152
intro 16153
= 64 16096
spec 16103 5 1746
= 1183 16101
subst 1659 1 173 1746 2153
* 1 376
= 381 16159
spec 66 173 1746
spec 16160 5 16161
subst 16157 173 1 16158 16162
mp 16155 16156 16163
intro 16164
mp 16105 1746 16165
intro 16166
mp 16129 16154 16167
intro 16168
dne 16169
intro 16170
intro 16171
gen 16172
mp 16108 1746 16173
= 8 16096
imp 16175 89
all 16176
imp 16177 89
spec 2226 1 2227
spec 11093 15378 16179
mp 126 16180 1746
spec 352 1 1746
spec 351 6 16182
mp 16123 16183 16126
mp 16178 16181 16184
mp 16112 16174 16185
intro 16186
mp 16115 16128 16187
intro 16188
mp 16118 16119 16189
intro 16190
intro 16191
mp 126 1746 1746
intro 16193
intro 16194
mp 366 1746 16195
intro 16196
dne 16197
mp 126 16192 16198
intro 16199
mp 364 1746 1746
intro 16201
intro 16202
mp 366 1746 16203
intro 16204
dne 16205
mp 364 16200 16206
intro 16207
mp 367 1746 1746
intro 16209
intro 16210
mp 369 1746 16211
intro 16212
dne 16213
mp 367 16208 16214
intro 16215
mp 369 1746 9503
intro 16217
dne 16218
mp 322 16216 16219
intro 16220
mp 370 16221 1746
mp 16095 1746 16222
intro 16223
gen 16224
mp 372 1746 16225
intro 16226
dne 16227
intro 16228
gen 16229
mp 16023 16079 16230
gen 16231
mp 375 16006 16232
intro 16233
+ 11628 1
= 16235 69
imp 16236 89
all 16237
imp 16238 89
= 25 11628
imp 16240 89
all 16241
imp 16242 89
= 118 12432
imp 16244 89
all 16245
imp 16246 89
+ 12432 1
= 16248 5
imp 16249 89
all 16250
imp 16251 89
imp 16252 126
imp 16247 16253
spec 11094 11625 11095
spec 16254 59 16255
= 5 11625
spec 10945 11625 10946
= 1 11628
refl 11625
law 16260
subst 16259 11625 5 5883 16261
mp 16257 16258 16262
mp 16243 16256 16263
= 16248 153
imp 16265 89
all 16266
imp 16267 89
imp 322 16268
imp 13250 16269
= 152 2230
imp 16271 89
all 16272
imp 16273 89
imp 113 16274
imp 11140 16275
all 16276
+ 3130 1
= 16278 153
imp 16279 89
all 16280
imp 16281 89
imp 113 16282
imp 3912 16283
all 16284
all 16285
spec 162 5 1746
spec 16286 5 16287
spec 16277 51 16288
spec 16270 1 16289
mp 9538 16290 9540
mp 322 16291 1746
mp 16239 16264 16292
intro 16293
gen 16294
gen 16295
mp 353 16234 16296
intro 16297
+ 6170 1
= 16299 14158
imp 16300 89
all 16301
imp 16302 89
= 6225 18
imp 16304 89
all 16305
imp 16306 89
imp 16307 1437
all 16308
spec 171 5 1746
spec 16309 1 16310
spec 169 51 16311
= 174 14158
imp 16313 89
all 16314
imp 16315 89
= 16299 173
imp 16317 89
all 16318
imp 16319 89
+ 6175 1
= 16321 376
imp 16322 89
all 16323
imp 16324 89
= 16321 5
imp 16326 89
all 16327
imp 16328 89
imp 7434 16329
imp 16325 16330
+ 6212 1
= 16332 17
imp 16333 89
all 16334
imp 16335 89
= 16332 5
imp 16337 89
all 16338
imp 16339 89
imp 113 16340
imp 16336 16341
all 16342
spec 130 14158 1746
spec 16343 6 16344
spec 16331 14187 16345
= 14158 6
imp 14161 16329
spec 115 14158 1746
spec 16348 6 16349
subst 15955 6 11789 14176 15957
subst 14161 11789 6 16351 14159
mp 16347 16350 16352
mp 16320 16346 16353
= 7 14158
imp 16355 89
all 16356
imp 16357 89
= 742 173
imp 16359 89
all 16360
imp 16361 89
imp 191 7434
imp 16362 16363
spec 7447 198 7448
spec 16364 14187 16365
mp 178 16366 1746
= 198 14187
imp 14186 191
spec 115 198 1746
spec 16369 14187 16370
subst 14190 14187 309 14189 14204
subst 14186 309 14187 16372 14206
mp 16368 16371 16373
mp 16358 16367 16374
mp 16316 16354 16375
mp 16303 16312 16376
intro 16377
gen 16378
gen 16379
mp 346 16298 16380
intro 16381
= 1102 426
imp 16383 89
all 16384
imp 16385 89
* 117 64
= 16387 69
spec 16384 64 1746
* 132 3136
= 16390 1
* 331 5
* 2230 17
= 16393 1183
refl 16392
law 16395
subst 16394 331 17 1746 16396
= 1 16393
spec 6092 5 6093
subst 16398 16392 16387 16399 16396
subst 16391 16392 69 16397 16400
mp 16388 16389 16401
intro 16402
mp 16386 1746 16403
intro 16404
gen 16405
mp 334 1746 16406
intro 16407
dne 16408
intro 16409
gen 16410
gen 16411
gen 16412
mp 343 16382 16413
intro 16414
+ 13721 1
= 16416 69
imp 16417 89
all 16418
imp 16419 89
= 309 13721
imp 16421 89
all 16422
imp 16423 89
= 16416 5
imp 16425 89
all 16426
imp 16427 89
imp 16428 322
imp 16424 16429
spec 16060 13721 16061
spec 16430 59 16431
= 51 13721
= 51 1
imp 16434 322
spec 115 51 1746
spec 16435 13721 16436
= 1 13721
refl 13721
law 16439
subst 16438 13721 51 13736 16440
mp 16433 16437 16441
mp 16424 16432 16442
= 16416 153
imp 16444 89
all 16445
imp 16446 89
imp 322 16447
imp 570 16448
= 11159 2230
imp 16450 89
all 16451
imp 16452 89
imp 113 16453
imp 437 16454
all 16455
spec 11174 5 11175
spec 16456 51 16457
spec 16449 1 16458
mp 318 16459 1746
mp 322 16460 1746
mp 16420 16443 16461
intro 16462
intro 16463
gen 16464
gen 16465
mp 330 16415 16466
intro 16467
imp 102 313
spec 180 0 1746
spec 16469 1 16470
mp 102 16471 2244
gen 16472
mp 314 16468 16473
intro 16474
= 51 245
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 243 16480
imp 16481 89
= 51 264
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 262 16487
imp 16488 89
s 3132
+ 16490 1
= 16491 278
imp 16492 89
all 16493
imp 16494 89
+ 283 3132
= 51 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16495 16501
imp 16502 89
imp 16489 16503
imp 256 16504
all 16505
all 16506
imp 16482 89
imp 16507 16508
imp 16509 89
imp 16510 89
imp 16482 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
spec 305 51 1746
s 13721
= 237 16518
imp 16519 89
all 16520
imp 16521 89
* 1 16518
+ 16523 51
= 51 16524
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 16522 16529
imp 16530 89
* 173 51
s 16532
= 7 16533
imp 16534 89
all 16535
imp 16536 89
* 1 16533
+ 16538 5
= 51 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16537 16544
imp 16545 89
s 5260
+ 16547 1
* 276 51
s 16549
= 16548 16550
imp 16551 89
all 16552
imp 16553 89
* 1 16550
+ 16555 5260
= 51 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16554 16561
imp 16562 89
imp 16546 16563
imp 256 16564
all 16565
all 16566
imp 16531 89
imp 16567 16568
imp 16569 89
imp 16570 89
imp 16531 16571
imp 16572 89
spec 16514 51 1746
+ 236 0
= 16575 16518
spec 16520 0 1746
= 16575 1
+ 51 51
= 1 16518
= 16518 1
= 1 16579
= 16579 1
+ 51 0
s 16584
= 16585 198
add0 51
law 16587
refl 16585
law 16589
subst 16586 16584 51 16588 16590
addS 51 0
law 16592
subst 16583 16585 236 16591 16593
refl 16579
law 16595
subst 16582 16579 236 16594 16596
= 16518 198
refl 16518
law 16599
subst 16598 13721 51 13736 16600
subst 16581 236 16579 16597 16601
subst 16580 16518 16579 16602 16600
+ 16579 0
add0 16579
law 16605
= 16575 14192
refl 16575
law 16608
subst 16607 236 16579 16597 16609
subst 16578 16604 16579 16606 16610
subst 16578 16579 16518 16603 16611
mp 16576 16577 16612
intro 16613
mp 16522 1746 16614
* 0 16518
+ 16616 51
= 51 16617
spec 16526 0 1746
= 1 16617
= 16617 1
+ 0 51
spec 3 51 1746
= 16617 14187
= 16616 1
* 0 16579
spec 49 16579 1746
= 16616 48
refl 16616
law 16629
subst 16628 16518 16579 16602 16630
subst 16625 16626 0 16627 16631
refl 16617
law 16633
subst 16624 16616 0 16632 16634
subst 16621 16622 51 16623 16635
subst 16620 16617 51 16636 16634
mp 16618 16619 16637
intro 16638
mp 16528 16615 16639
intro 16640
mp 16531 1746 16641
mp 16567 1746 9602
mp 16531 16643 16641
intro 16644
mp 16570 16642 16645
intro 16646
mp 16573 16574 16647
intro 16648
mp 16516 16517 16649
intro 16650
gen 16651
mp 308 16475 16652
intro 16653
imp 122 89
= 226 225
= 225 3117
= 17 117
imp 16657 16658
imp 14129 16659
= 3117 226
imp 16661 1612
imp 1437 16662
all 16663
spec 231 5 1746
spec 16664 17 16665
spec 16660 1 16666
imp 16087 441
spec 211 17 1746
spec 16668 5 16669
mp 16655 16670 1746
mp 452 16667 16671
* 117 6
= 1 16673
refl 225
law 16675
subst 16674 225 226 1746 16676
mp 16656 16672 16677
subst 1685 5 17 16678 2095
mp 37 1746 16679
intro 16680
= 3117 225
imp 16682 6900
imp 137 16683
= 3114 226
= 132 5
imp 16685 16686
imp 2219 16687
all 16688
spec 231 17 1746
spec 16689 5 16690
spec 16684 1 16691
mp 122 16692 1746
mp 227 16693 1746
mp 37 1746 16694
intro 16695
mp 16655 16681 16696
intro 16697
dne 16698
intro 16699
gen 16700
gen 16701
gen 16702
mp 235 16654 16703
intro 16704
= 15378 0
= 132 133
= 1 11803
refl 5900
law 16709
subst 16708 5900 117 12596 16710
subst 16707 0 1 2162 16711
subst 3885 118 17 1746 16712
intro 16713
= 15951 0
= 12269 0
imp 16716 196
spec 223 64 1746
spec 16717 1 16718
+ 3136 5
= 16720 1
= 1 16096
mulS 1 5
law 16723
refl 15378
law 16725
subst 16722 15378 15951 16724 16726
subst 16721 15378 0 1746 16727
mp 16715 16719 16728
mp 196 16714 16729
intro 16730
+ 16673 15378
+ 16673 0
= 16732 16733
+ 1 16096
= 16735 14192
= 16096 0
imp 16736 16737
+ 1 16101
= 16739 13
= 16101 5
imp 16740 16741
all 16742
spec 46 15378 1746
spec 16743 0 16744
spec 16738 16673 16745
* 132 173
+ 16747 16096
= 16748 1
* 118 6
* 6224 173
= 16751 1
* 17 6
* 117 173
= 16754 1
+ 16747 0
= 1 16756
add0 16673
law 16758
refl 16733
law 16760
subst 16757 16733 16673 16759 16761
= 1 16747
refl 16673
law 16764
subst 16763 16673 16753 1746 16765
subst 16755 16673 16733 16762 16766
* 1 173
= 16751 16768
refl 16750
law 16770
subst 16769 118 17 1746 16771
subst 16752 16753 16733 16767 16772
+ 5260 117
+ 64 16774
+ 1 16775
= 1 16751
* 6171 11789
+ 5 132
* 16779 6142
= 16780 1
+ 1 64
+ 16782 16774
+ 14428 1
+ 5 12269
= 16784 16785
spec 22 64 11574
spec 16786 16774 16787
* 1 11789
* 117 11789
+ 16789 16790
* 5 6142
* 132 6142
+ 16792 16793
= 16794 1
+ 16782 16790
+ 14428 16793
= 16797 16784
= 16793 1
+ 117 5260
spec 12019 5260 12020
+ 12432 153
* 132 51
+ 16803 151
= 16804 1
+ 117 153
+ 132 151
= 16807 133
refl 16806
law 16809
subst 16808 153 5260 5276 16810
= 16804 14713
spec 53 117 1746
refl 16802
law 16814
subst 16812 12432 117 16813 16815
subst 16805 16806 16800 16811 16816
* 132 309
+ 16803 1102
= 16818 16819
spec 14498 51 14499
spec 16820 5 16821
subst 16799 16802 16800 16817 16822
subst 16799 16800 16774 16801 16823
refl 16796
law 16825
subst 16798 16790 16774 16824 16826
+ 1 16793
= 16794 16828
= 16792 1
+ 52 64
+ 11625 3136
+ 1 3136
= 16832 16833
refl 16831
law 16835
subst 16834 52 1 11686 16836
spec 11693 5 11694
subst 16830 16831 16782 16837 16838
refl 16791
law 16840
subst 16829 16789 16782 16839 16841
subst 16795 16796 16783 16827 16842
* 16779 1
+ 59 1102
= 16844 16845
spec 79 117 11704
spec 16846 11789 16847
subst 16781 16791 16783 16843 16848
subst 16781 16783 16776 16788 16849
* 6171 6
* 16779 173
= 16852 16844
refl 16851
law 16854
subst 16853 6 11789 14176 16855
spec 12019 1 12020
subst 16769 118 6171 16857 16771
subst 16752 16851 16778 16856 16858
subst 16752 16778 16776 16850 16859
subst 16777 16750 16776 16860 16771
+ 16774 16782
+ 5244 132
+ 16863 14428
= 16864 1
+ 64 117
+ 1 16866
+ 5260 16867
+ 3136 132
+ 5 16869
+ 5244 16870
= 16871 1
+ 5260 16866
+ 1 16873
+ 5244 16869
+ 5 16875
= 16876 8
+ 5244 12269
+ 3136 13589
= 16878 16879
spec 14605 64 14606
spec 16880 117 16881
refl 16874
law 16883
subst 16877 16873 16775 16882 16884
spec 14605 1 14606
spec 13591 16866 16886
subst 16872 16874 16776 16885 16887
+ 117 16782
+ 5260 16889
+ 132 14428
+ 5244 16891
= 16892 13589
= 16891 1
+ 117 64
+ 1 16895
+ 132 3136
+ 5 16897
= 16898 8
spec 12019 64 12020
refl 16896
law 16901
subst 16899 16895 16866 16900 16902
spec 6207 64 12039
subst 16894 16896 16867 16903 16904
refl 16890
law 16906
subst 16893 16889 16867 16905 16907
+ 16863 1
+ 5244 133
= 16909 16910
+ 874 5
+ 16912 1
= 16913 14601
all 16914
spec 23 5260 1746
spec 16915 117 16916
spec 16911 16782 16917
subst 16865 16890 16868 16908 16918
subst 16865 16868 16776 16888 16919
+ 16774 15378
+ 16863 16096
= 16922 16909
= 16096 1
= 16096 59
subst 16925 6 11789 14176 16726
subst 16924 16789 16782 16839 16926
refl 16921
law 16928
subst 16923 15378 16782 16927 16929
= 16748 16735
= 16747 1
= 16747 1102
subst 16933 6 11789 14176 16765
subst 16932 16790 16774 16824 16934
refl 16732
law 16936
subst 16931 16673 16774 16935 16937
subst 16749 16921 16862 16930 16938
subst 16749 16862 16776 16920 16939
subst 16749 16776 16750 16861 16940
subst 16749 16750 16733 16773 16941
mp 16734 16746 16942
mp 16706 16731 16943
mp 6900 1746 16944
intro 16945
gen 16946
mp 121 1746 16947
intro 16948
dne 16949
intro 16950
intro 16951
gen 16952
gen 16953
gen 16954
mp 232 16705 16955
intro 16956
+ 5 198
= 16958 0
= 198 0
imp 16959 16960
imp 222 16961
all 16962
= 14192 0
imp 16964 1475
ind 222
mp 16965 16966 2683
= 9 0
nz 8
law 16969
s 18
= 16971 1
+ 17 6
= 1 16973
addS 5 1
law 16975
refl 16958
law 16977
subst 16974 16958 9 16976 16978
subst 16972 16958 0 1746 16979
mp 16968 16970 16980
intro 16981
dne 16982
intro 16983
intro 16984
gen 16985
mp 16963 16967 16986
gen 16987
mp 224 16957 16988
intro 16989
spec 7447 1 7448
spec 13205 5 16991
spec 8483 1 8484
mp 113 16993 1746
mp 192 16994 1746
mp 191 16992 16995
mp 209 16996 1746
mp 9583 9584 16997
intro 16998
dne 16999
intro 17000
intro 17001
gen 17002
gen 17003
mp 220 16990 17004
intro 17005
mp 197 2756 1746
= 639 117
imp 17008 89
all 17009
imp 17010 89
spec 17009 1 1746
+ 638 5
= 17013 1
= 1 138
refl 140
law 17016
subst 17015 140 17 1746 17017
subst 1791 17 140 17018 6910
= 17013 133
+ 51 6171
+ 117 198
+ 132 6
= 1 17023
= 17023 1
+ 132 11789
= 17026 1
+ 51 6224
= 17028 309
refl 6203
law 17030
subst 17029 118 6171 16857 17031
+ 132 309
+ 51 133
= 17033 17034
spec 12031 51 12032
spec 17035 1 17036
subst 17027 6203 17021 17032 17037
= 17023 133
refl 17022
law 17040
subst 17039 198 309 14206 17041
subst 17025 6202 17021 17038 17042
subst 17024 17022 17021 17043 17041
+ 6144 1
+ 6200 5
= 17046 1
+ 6200 1
= 17048 17034
spec 13604 117 13605
spec 17049 1 17050
subst 17047 6203 17021 17032 17051
= 17013 13
refl 742
law 17054
subst 17053 376 6144 12606 17055
subst 17014 17045 17021 17052 17056
subst 17014 17021 17022 17044 17057
subst 17020 198 5 14932 17058
subst 17014 140 17 17019 17059
mp 13200 17012 17060
intro 17061
mp 17011 1746 17062
intro 17063
gen 17064
mp 201 17007 17065
intro 17066
dne 17067
mp 13203 1746 17068
intro 17069
= 117 118
subst 17071 0 1 2162 5906
subst 2420 25 5 1746 17072
mp 37 1746 17073
intro 17074
dne 17075
mp 13203 1746 17076
intro 17077
mp 197 17070 17078
intro 17079
dne 17080
mp 13203 1746 17081
intro 17082
gen 17083
mp 112 1746 17084
intro 17085
dne 17086
intro 17087
intro 17088
gen 17089
gen 17090
mp 216 17006 17091
intro 17092
imp 191 89
= 8 173
imp 17095 89
all 17096
imp 17097 89
imp 17094 17098
all 17099
imp 211 17100
all 17101
imp 102 89
imp 17103 16026
all 17104
ind 211
mp 102 1746 2244
intro 17107
dne 17108
intro 17109
gen 17110
mp 17105 17106 17111
= 25 376
imp 17113 89
all 17114
imp 17115 89
spec 180 1 1746
spec 179 17 17117
spec 16668 1 1746
= 639 6
imp 17120 89
all 17121
imp 17122 89
imp 712 17123
spec 180 17 1746
spec 17124 1 17125
mp 126 17126 1746
subst 7444 198 5 14932 17127
mp 13203 1746 17128
intro 17129
mp 365 17119 17130
mp 357 17118 17131
subst 16083 198 5 14932 17132
mp 17116 1746 17133
intro 17134
gen 17135
mp 201 17007 17136
intro 17137
dne 17138
mp 17098 1746 17139
intro 17140
spec 102 6 1746
subst 16010 0 1 2162 17142
mp 17098 1746 17143
intro 17144
mp 197 17141 17145
intro 17146
dne 17147
intro 17148
gen 17149
intro 17150
gen 17151
mp 17102 17112 17152
mp 212 17093 17153
intro 17154
imp 16960 89
= 6 198
imp 17157 89
all 17158
imp 17159 89
imp 17156 17160
imp 203 17161
all 17162
= 0 198
imp 17164 89
all 17165
imp 17166 89
imp 1488 17167
ind 203
dne 4363
intro 17170
mp 17168 17169 17171
= 198 198
spec 17158 1 1746
refl 198
law 17175
mp 17173 17174 17176
intro 17177
intro 17178
intro 17179
gen 17180
mp 17163 17172 17181
mp 204 17155 17182
intro 17183
mp 191 16992 1746
spec 114 5 1750
subst 1685 5 1 1746 2095
mp 1659 17186 17187
mp 209 17185 17188
mp 9583 9584 17189
intro 17190
intro 17191
gen 17192
gen 17193
mp 195 17184 17194
intro 17195
nz 1
law 17197
= 16958 14162
+ 1 6
= 17200 14192
= 6 0
imp 17201 17202
+ 1 173
= 17204 13
= 173 5
imp 17205 17206
all 17207
spec 46 198 1746
spec 17208 0 17209
spec 17203 5 17210
= 16973 1
= 1 5899
refl 14162
law 17214
subst 17213 14162 5 14166 17215
subst 14142 5 14162 17216 1746
+ 17 11789
= 17218 1
+ 17 309
= 17220 14151
spec 11873 51 11874
spec 17221 1 17222
subst 17219 13060 14139 14149 17223
= 16973 25
subst 17225 198 309 14206 16978
subst 17212 13059 14139 17224 17226
subst 17212 14139 7 14181 17227
subst 17212 7 14162 17217 17228
mp 17199 17211 17229
mp 16960 17198 17230
mp 89 1746 17231
intro 17232
gen 17233
mp 184 1746 17234
intro 17235
dne 17236
intro 17237
gen 17238
mp 187 17196 17239
intro 17240
spec 16360 1 1746
+ 376 5
= 17243 198
= 1 140
refl 25
law 17246
subst 17245 25 5 1746 17247
subst 1685 5 25 17248 2095
= 17243 1
+ 51 42
s 25
s 140
= 1 17253
= 17253 1
+ 42 51
+ 5 117
+ 17257 51
= 17258 1
+ 1 6142
spec 13061 17 13063
+ 1 6170
+ 5 6175
= 17263 8
refl 17262
law 17265
subst 17264 6170 6142 6174 17266
+ 17257 1
= 17268 11871
spec 22 17 11574
spec 17269 51 17270
subst 17259 17262 17260 17267 17271
subst 17259 17260 17251 17261 17272
s 42
= 1 17258
+ 42 0
s 17276
+ 17257 0
s 17278
= 17279 198
add0 42
law 17281
refl 17277
law 17283
subst 17280 17276 42 17282 17284
addS 42 0
law 17286
subst 17259 17277 17274 17285 17287
refl 17256
law 17289
subst 17275 17256 17274 17288 17290
= 17253 198
spec 6172 1 6173
refl 17252
law 17294
subst 17292 25 42 17293 17295
subst 17255 17274 17256 17291 17296
subst 17255 17256 17251 17273 17297
subst 17254 17252 17251 17298 17295
+ 6144 5
= 17300 1
+ 51 140
= 17302 309
refl 14151
law 17304
subst 17303 25 42 17293 17305
= 17045 6203
spec 13604 17 13605
spec 17307 1 17308
subst 17301 14151 17251 17306 17309
= 17243 13
refl 174
law 17312
subst 17311 173 6142 6190 17313
subst 17250 14150 17251 17310 17314
subst 17250 17251 17252 17299 17315
subst 17244 25 5 17249 17316
mp 175 17242 17317
intro 17318
mp 16362 1746 17319
intro 17320
gen 17321
mp 112 1746 17322
intro 17323
dne 17324
intro 17325
gen 17326
gen 17327
mp 181 17241 17328
intro 17329
spec 135 1 1746
+ 118 5
= 17332 18
= 6225 118
= 6224 117
imp 17334 17335
= 9038 8
= 9037 5
imp 17337 17338
all 17339
spec 40 118 1746
spec 17340 17 17341
spec 17336 5 17342
+ 6224 17
= 17344 1
+ 1 17257
+ 138 5
= 1 17347
= 17347 1
+ 6137 5
= 17350 1
+ 5 6171
spec 32 117 11889
+ 17 6224
= 17354 25
refl 11871
law 17356
subst 17355 118 6171 16857 17357
+ 6137 1
+ 17 133
= 17359 17360
spec 11532 117 11533
spec 17361 1 17362
subst 17351 11871 17352 17358 17363
subst 17351 17352 17346 17353 17364
= 17347 13
spec 12019 5 12020
refl 164
law 17368
subst 17366 140 17257 17367 17369
subst 17349 17268 17346 17365 17370
subst 17348 164 17346 17371 17369
+ 6171 5
+ 16779 17
= 17374 1
+ 1 140
+ 5 138
= 17377 8
refl 17376
law 17379
subst 17378 140 17257 17367 17380
+ 16779 1
= 17382 6206
spec 22 117 11574
spec 17383 5 17384
subst 17375 17376 17346 17381 17385
= 17344 42
refl 17332
law 17388
subst 17387 118 6171 16857 17389
subst 17345 17373 17346 17386 17390
subst 17345 17346 164 17372 17391
subst 17345 164 18 1746 17392
mp 17333 17343 17393
mp 119 17331 17394
intro 17395
mp 137 1746 17396
intro 17397
gen 17398
mp 167 1746 17399
intro 17400
dne 17401
intro 17402
gen 17403
gen 17404
gen 17405
mp 172 17330 17406
intro 17407
+ 1292 1
= 17409 151
imp 17410 89
all 17411
imp 17412 89
+ 5996 1
= 17414 1292
imp 17415 89
all 17416
imp 17417 89
+ 5260 1102
+ 1292 17419
= 17420 151
spec 17416 17419 1746
+ 5244 64
+ 5996 17423
= 17424 1035
= 1 11420
refl 552
law 17427
subst 17426 552 132 1746 17428
subst 7113 132 552 17429 7115
* 11420 5
+ 5244 17431
+ 5996 17432
* 11420 1
= 17433 17434
= 1 6224
refl 118
law 17437
subst 17436 118 17 1746 17438
subst 1791 17 118 17439 6910
= 17433 1
+ 5260 874
+ 2857 17442
+ 64 17443
* 552 118
* 11420 6224
= 1 17446
= 17446 1
+ 5 272
* 17449 6171
+ 17 589
* 17451 16779
= 17452 1
+ 64 5260
+ 2857 874
+ 17454 17455
+ 3136 5244
+ 914 7929
+ 17457 17458
= 17459 1
+ 5260 17455
+ 64 17461
+ 5244 17458
+ 3136 17463
= 17464 12269
+ 5244 11502
+ 914 13589
= 17466 17467
spec 14605 2857 14606
spec 17468 874 17469
refl 17462
law 17471
subst 17465 17461 17443 17470 17472
+ 17457 1
= 17474 16879
spec 12379 5260 12380
spec 17475 17455 17476
subst 17460 17462 17444 17473 17477
* 5 6171
* 272 6171
+ 17479 17480
* 17 16779
* 589 16779
+ 17482 17483
= 17484 1
+ 17454 17480
+ 17457 17483
= 17487 17474
= 17483 1
+ 1196 1292
+ 6483 5996
= 17491 1
+ 2857 1292
+ 914 5996
= 17494 11502
spec 12100 117 12101
refl 17493
law 17497
subst 17495 1292 874 17496 17498
+ 1 5996
= 17491 17500
refl 17490
law 17502
subst 17501 1196 2857 12102 17503
subst 17492 17493 17455 17499 17504
* 589 8
+ 6483 1556
= 17506 17507
* 596 8
* 596 5
+ 17510 1844
= 17509 17511
all 17512
spec 74 272 1746
spec 17513 1 17514
spec 17508 117 17515
subst 17489 17490 17455 17505 17516
refl 17486
law 17518
subst 17488 17480 17455 17517 17519
+ 1 17483
= 17484 17521
= 17482 1
+ 59 5260
+ 69 5244
= 17525 14450
refl 17524
law 17527
subst 17526 59 64 13649 17528
spec 11642 1 11643
spec 72 117 17530
subst 17523 17524 17454 17529 17531
refl 17481
law 17533
subst 17522 17479 17454 17532 17534
subst 17485 17486 17456 17520 17535
* 17451 1
+ 70 1556
= 17537 17538
* 140 1
+ 331 59
= 17540 17541
all 17542
spec 80 5 1746
spec 17543 272 17544
spec 17539 6171 17545
subst 17453 17481 17456 17536 17546
subst 17453 17456 17444 17478 17547
* 17449 118
* 17451 6224
= 17550 17537
refl 17549
law 17552
subst 17551 118 6171 16857 17553
* 1 6224
= 17446 17555
spec 11734 5 11735
refl 17445
law 17558
subst 17556 552 17449 17557 17559
subst 17448 17549 17450 17554 17560
subst 17448 17450 17444 17548 17561
subst 17447 17445 17444 17562 17559
+ 2857 5260
+ 64 17564
+ 874 17565
+ 914 5244
+ 3136 17567
+ 7929 17568
= 17569 1
+ 874 17564
+ 64 17571
+ 7929 17567
+ 3136 17573
= 17574 12269
= 17573 1
+ 874 5260
+ 2857 17577
+ 7929 5244
+ 914 17579
= 17580 11502
+ 7929 1
+ 1 7929
= 17582 17583
spec 15 874 1746
spec 17584 5260 17585
refl 17578
law 17587
subst 17581 17577 17442 17586 17588
+ 7929 11502
+ 914 17582
= 17590 17591
+ 7956 8
+ 7956 1
+ 5 17594
= 17593 17595
all 17596
spec 34 874 1746
spec 17597 2857 17598
spec 17592 5260 17599
subst 17576 17578 17443 17589 17600
refl 17572
law 17602
subst 17575 17571 17443 17601 17603
+ 7929 12269
+ 3136 17582
= 17605 17606
spec 17597 64 17598
spec 17607 17564 17608
subst 17570 17572 17444 17604 17609
* 552 1
+ 5260 17611
+ 874 17612
+ 7929 17432
= 17614 17582
= 17432 1
+ 64 2857
+ 5260 17617
+ 3136 914
+ 5244 17619
= 17620 1
+ 5260 2857
+ 64 17622
+ 5244 914
+ 3136 17624
= 17625 12269
spec 14451 2857 14452
refl 17623
law 17628
subst 17626 17622 17564 17627 17629
spec 16880 2857 16881
subst 17621 17623 17565 17630 17631
= 17432 13589
= 17431 1
* 17449 1
* 17451 5
= 17636 1
+ 59 1196
+ 69 6483
= 17639 1
+ 64 1196
+ 3136 6483
= 17642 12269
refl 17641
law 17644
subst 17643 1196 2857 12102 17645
= 17639 12106
refl 17638
law 17648
subst 17647 59 64 13649 17649
subst 17640 17641 17617 17646 17650
spec 17539 1 17545
subst 17637 17638 17617 17651 17652
= 17431 64
refl 17611
law 17655
subst 17654 552 17449 17557 17656
subst 17634 17635 17617 17653 17657
refl 17612
law 17659
subst 17633 17611 17617 17658 17660
subst 17616 17618 17565 17632 17661
refl 17613
law 17663
subst 17615 17612 17565 17662 17664
+ 1 17432
= 17433 17666
+ 1292 17612
refl 17668
law 17669
subst 17667 1292 874 17496 17670
subst 17441 17613 17566 17665 17671
subst 17441 17566 17444 17610 17672
subst 17441 17444 17445 17563 17673
subst 17435 118 17 17440 17674
subst 17425 552 132 17430 17675
mp 17421 17422 17676
intro 17677
mp 17418 1746 17678
intro 17679
gen 17680
mp 121 1746 17681
intro 17682
dne 17683
mp 17413 1746 17684
intro 17685
gen 17686
mp 136 1746 17687
intro 17688
dne 17689
intro 17690
intro 17691
gen 17692
gen 17693
gen 17694
gen 17695
mp 163 17408 17696
intro 17697
+ 6134 1
= 17699 138
imp 17700 89
all 17701
imp 17702 89
+ 1295 1
= 17704 6134
imp 17705 89
all 17706
imp 17707 89
+ 6134 8
= 17709 138
spec 17706 8 1746
+ 1295 18
= 17712 6171
+ 11420 1
= 17712 17714
= 17712 1
+ 5 6197
+ 1 17717
+ 552 118
+ 11420 6224
= 1 17720
= 17720 1
+ 17449 6171
+ 17451 16779
= 17724 1
+ 1 6197
+ 5 17726
spec 32 6197 11889
+ 272 6171
+ 5 17729
+ 589 16779
+ 17 17731
= 17732 25
= 17731 1
+ 1 6134
+ 5 1295
= 17736 8
spec 11734 117 11735
refl 17735
law 17739
subst 17737 6134 6197 17738 17740
+ 596 8
+ 5 1798
= 17742 17743
all 17744
spec 34 272 1746
spec 17745 1 17746
spec 6162 117 17747
subst 17734 17735 17726 17741 17748
refl 17730
law 17750
subst 17733 17729 17726 17749 17751
+ 17451 1
+ 17 1505
= 17753 17754
spec 11532 272 11533
spec 17755 6171 17756
subst 17725 17730 17727 17752 17757
subst 17725 17727 17718 17728 17758
+ 17449 118
+ 17451 6224
= 17761 17753
refl 17760
law 17763
subst 17762 118 6171 16857 17764
+ 1 6224
= 17720 17766
refl 17719
law 17768
subst 17767 552 17449 17557 17769
subst 17722 17760 17723 17765 17770
subst 17722 17723 17718 17759 17771
subst 17721 17719 17718 17772 17769
+ 6197 13
+ 132 589
+ 17775 11583
= 17776 1
+ 1 17449
+ 117 17778
+ 5 17451
+ 132 17780
= 17781 1
+ 117 17449
+ 1 17783
+ 132 17451
+ 5 17785
= 17786 8
+ 132 25
= 17788 17360
spec 12031 5 12032
spec 17789 272 17790
refl 17784
law 17792
subst 17787 17783 17717 17791 17793
spec 6207 17449 12039
subst 17782 17784 17718 17794 17795
+ 272 13
+ 117 17797
+ 589 11583
+ 132 17799
= 17800 133
= 17799 1
+ 1 552
+ 5 11420
= 17804 8
refl 17803
law 17806
subst 17805 552 17449 17557 17807
spec 6162 5 17747
subst 17802 17803 17778 17808 17809
refl 17798
law 17811
subst 17801 17797 17778 17810 17812
+ 17775 1
+ 132 1505
= 17814 17815
+ 552 1
= 17817 12028
all 17818
spec 23 117 1746
spec 17819 272 17820
spec 17816 13 17821
subst 17777 17798 17779 17813 17822
subst 17777 17779 17718 17796 17823
+ 6197 8
+ 17775 18
= 17826 17814
refl 17825
law 17828
subst 17827 8 13 11831 17829
+ 1 18
= 17712 17831
refl 17709
law 17833
subst 17832 6134 6197 17738 17834
subst 17716 17825 17774 17830 17835
subst 17716 17774 17718 17824 17836
subst 17716 17718 17719 17773 17837
subst 17715 118 17 17440 17838
subst 17713 552 132 17430 17839
mp 17710 17711 17840
intro 17841
mp 17708 1746 17842
intro 17843
gen 17844
mp 121 1746 17845
intro 17846
dne 17847
mp 17703 1746 17848
intro 17849
gen 17850
mp 136 1746 17851
intro 17852
dne 17853
intro 17854
intro 17855
gen 17856
gen 17857
gen 17858
gen 17859
mp 150 17698 17860
intro 17861
= 6205 17
spec 3910 8 1746
+ 272 18
= 17865 1
= 17865 13
= 1 9037
subst 17868 6224 117 1746 9159
refl 117
law 17870
subst 1794 117 6224 17869 17871
+ 1 16779
+ 9037 5
= 1 17874
= 17874 1
+ 9339 5
= 17877 1
+ 5 10404
spec 32 132 11889
+ 17 552
= 17881 25
spec 6151 1 6152
refl 6206
law 17884
subst 17882 133 10404 17883 17885
+ 9339 1
+ 17 1124
= 17887 17888
spec 11532 132 11533
spec 17889 1 17890
subst 17878 6206 17879 17886 17891
subst 17878 17879 17873 17880 17892
= 17874 13
spec 6151 5 6152
refl 6225
law 17896
subst 17894 6224 16779 17895 17897
subst 17876 17382 17873 17893 17898
subst 17875 6225 17873 17899 17897
+ 132 13
+ 272 11583
= 17902 1
+ 5 9037
= 17904 8
refl 17766
law 17906
subst 17905 6224 16779 17895 17907
spec 6163 1 6164
spec 12030 5 17909
subst 17903 17766 17873 17908 17910
= 17865 1124
refl 6205
law 17913
subst 17912 8 13 11831 17914
subst 17866 17901 17873 17911 17915
subst 17866 17873 6225 17900 17916
subst 17867 6224 117 17872 17917
subst 17866 118 17 17440 17918
mp 17863 17864 17919
intro 17920
mp 3912 1746 17921
intro 17922
gen 17923
mp 121 1746 17924
intro 17925
dne 17926
mp 1437 1746 17927
intro 17928
gen 17929
mp 121 1746 17930
intro 17931
dne 17932
intro 17933
intro 17934
gen 17935
gen 17936
gen 17937
mp 131 17862 17938
intro 17939
= 14162 1
spec 111 0 1746
= 5899 1
subst 17943 5 1 1746 14166
mp 17941 17942 17944
intro 17945
intro 17946
gen 17947
gen 17948
mp 116 17940 17949
intro 17950
= 14187 198
spec 105 51 1746
= 1 6
subst 17954 198 309 14206 17176
subst 14191 309 198 17955 14189
mp 17952 17953 17956
intro 17957
gen 17958
mp 108 17951 17959
intro 17960
spec 100 1 1746
spec 3 1 1746
mp 3 17962 17963
intro 17964
gen 17965
mp 103 17961 17966
intro 17967
= 14192 1
spec 95 0 1746
mp 17969 17970 14196
intro 17971
gen 17972
mp 98 17968 17973
intro 17974
spec 90 1 1746
mp 56 17976 2101
intro 17977
gen 17978
mp 93 17975 17979
intro 17980
* 69 198
* 17 226
= 17982 17983
imp 84 17984
all 17985
* 59 0
* 1 0
* 5 17988
= 17987 17989
ind 84
* 69 0
= 17992 1
* 5 0
= 2261 70
= 1 17994
mul0 1
law 17997
refl 17988
law 17999
subst 17996 17988 0 17998 18000
refl 17994
law 18002
subst 17995 0 17988 18001 18003
= 1 2261
mul0 5
law 18006
subst 18005 17994 0 18007 18003
subst 2238 17994 17989 18004 18008
mul0 59
law 18010
subst 17993 0 17989 18009 18011
mp 17990 17991 18012
* 426 6
= 18014 1
+ 82 69
* 426 5
+ 18017 426
= 18018 1
+ 83 69
+ 14854 426
= 18021 1
+ 59 5
* 17 18023
+ 69 17
* 117 18025
= 18026 331
= 1 16753
mulS 5 1
law 18029
refl 226
law 18031
subst 18028 226 18023 18030 18032
refl 18024
law 18034
subst 18027 18023 226 18033 18035
= 1 18026
+ 69 1
* 117 18038
+ 14854 331
= 18039 18040
spec 12445 59 12446
spec 18041 5 18042
subst 18037 18024 18020 18043 18035
subst 18022 18024 17983 18036 18044
= 18018 13945
refl 18016
law 18047
subst 18046 82 83 1746 18048
subst 18019 18020 17983 18045 18049
mulS 69 1
law 18051
subst 18015 18016 17983 18050 18052
intro 18053
gen 18054
mp 17986 18013 18055
gen 18056
gen 18057
mp 87 17981 18058
intro 18059
+ 117 17
* 18061 5
= 18062 1
* 1 18
* 5 18061
= 18065 1
+ 1183 64
+ 5260 3136
= 18068 1
+ 70 64
+ 153 3136
= 18071 2197
spec 66 1 1746
spec 65 5 18073
refl 18070
law 18075
subst 18072 64 59 18074 18076
= 18068 16833
spec 65 17 18073
refl 18067
law 18080
subst 18078 1183 70 18079 18081
subst 18069 18070 77 18077 18082
* 5 118
+ 5260 59
= 18084 18085
spec 73 17 11678
spec 18086 5 18087
subst 18066 18067 77 18083 18088
* 18061 1
* 1 18061
= 18090 18091
spec 66 18 1746
spec 18092 1 18093
subst 18063 18064 77 18089 18094
gen 18095
gen 18096
gen 18097
mp 81 18060 18098
intro 18099
* 17 16958
+ 69 225
= 18101 18102
imp 72 18103
all 18104
* 5 14192
+ 59 17994
= 18106 18107
ind 72
* 17 14162
= 18110 1
= 69 1
+ 59 0
+ 69 0
= 18114 18038
refl 18113
law 18116
subst 18115 0 17994 18008 18117
= 1 18114
add0 59
law 18120
subst 18119 18113 59 18121 18117
subst 18112 18113 18107 18118 18122
= 18110 70
refl 18106
law 18125
subst 18124 14192 1 14196 18126
subst 18111 59 18107 18123 18127
mp 18108 18109 18128
* 117 16973
= 18130 1
* 17 9
* 117 16971
= 18133 1
+ 68 17
* 117 18
+ 18136 117
= 18137 1
+ 71 17
+ 426 153
+ 18140 117
= 18141 1
+ 70 17
+ 69 18143
+ 153 117
+ 426 18145
+ 426 1
= 18146 18147
mulS 17 1
law 18149
subst 16674 225 18143 18150 16676
refl 18144
law 18152
subst 18148 18143 225 18151 18153
+ 18140 1
+ 426 2197
= 18155 18156
+ 5242 5
+ 18158 1
+ 5242 8
= 18159 18160
all 18161
spec 23 69 1746
spec 18162 70 18163
spec 18157 17 18164
subst 18142 18144 18102 18154 18165
= 18137 6171
refl 18135
law 18168
subst 18167 68 71 1746 18169
subst 18138 18139 18102 18166 18170
mulS 17 8
law 18172
subst 18134 18135 18102 18171 18173
= 18130 331
refl 18101
law 18176
subst 18175 16958 9 16976 18177
subst 18131 18132 18102 18174 18178
intro 18179
gen 18180
mp 18105 18129 18181
gen 18182
gen 18183
mp 75 18100 18184
intro 18185
= 226 15713
imp 65 18187
all 18188
= 17988 48
ind 65
= 17994 1
subst 2182 48 0 2180 2184
subst 18192 0 48 18193 17998
mp 18190 18191 18194
= 16753 1
= 18025 1
+ 64 5
* 6 17
= 1 18199
spec 62 1 1746
spec 61 5 18201
refl 15713
law 18203
subst 18200 15713 18198 18202 18204
= 18025 42
refl 18023
law 18207
subst 18206 59 64 1746 18208
subst 18197 18198 15713 18205 18209
subst 18196 18023 15713 18210 18030
intro 18211
gen 18212
mp 18189 18195 18213
gen 18214
mp 67 18186 18215
intro 18216
* 6 198
+ 226 198
= 18218 18219
imp 61 18220
all 18221
+ 17988 0
= 15836 18223
ind 61
= 15840 1
+ 17994 0
= 1 18227
add0 17988
law 18229
refl 18223
law 18231
subst 18228 18223 17988 18230 18232
subst 2238 17988 18223 18233 18001
subst 18226 0 18223 18234 15844
mp 18224 18225 18235
* 173 6
= 18237 1
+ 14415 173
= 18239 1
+ 60 6
+ 69 5
+ 18242 173
= 18243 1
+ 60 5
s 18245
+ 18242 17
s 18247
= 18248 1
+ 18023 1
s 18250
+ 18025 5
s 18252
= 18253 1
+ 18023 198
+ 18025 6
= 18256 17200
refl 18255
law 18258
subst 18257 18023 226 18033 18259
= 1 18256
addS 18023 1
law 18262
subst 18261 18255 18251 18263 18259
subst 18254 18255 18219 18260 18264
= 18248 198
+ 18242 1
+ 18038 5
= 18267 18268
+ 522 1
+ 18147 5
= 18270 18271
all 18272
spec 29 59 1746
spec 18273 1 18274
spec 18269 5 18275
refl 18246
law 18277
subst 18266 18245 18250 18276 18278
subst 18249 18251 18219 18265 18279
addS 60 5
law 18281
subst 18244 18246 18219 18280 18282
= 18239 17204
subst 18284 58 60 1746 15964
subst 18240 18241 18219 18283 18285
mulS 6 1
law 18287
subst 18238 15962 18219 18286 18288
intro 18289
gen 18290
mp 18222 18236 18291
gen 18292
mp 63 18217 18293
intro 18294
* 51 198
= 18296 198
imp 56 18297
all 18298
* 51 0
= 18300 0
ind 56
mul0 51
law 18303
mp 18301 18302 18304
* 51 6
= 18306 1
+ 55 51
+ 238 51
= 18309 1
+ 55 0
s 18311
+ 238 0
s 18313
= 18314 1
s 55
= 239 198
refl 18316
law 18318
subst 18317 55 1 1746 18319
= 18314 198
add0 55
law 18322
refl 18312
law 18324
subst 18321 18311 55 18323 18325
subst 18315 18316 198 18320 18326
addS 55 0
law 18328
subst 18310 18312 198 18327 18329
mulS 51 1
law 18331
subst 18307 18308 198 18330 18332
intro 18333
gen 18334
mp 18299 18305 18335
mp 57 18295 18336
intro 18337
= 11625 1
+ 17988 1
+ 17994 5
= 18341 1
= 18341 13
refl 18340
law 18344
subst 18343 17988 0 17998 18345
subst 18342 2 1 17963 18346
mulS 1 0
law 18348
subst 18339 18340 1 18347 18349
gen 18350
mp 54 18338 18351
intro 18352
* 0 198
= 18354 0
imp 49 18355
all 18356
* 0 0
= 18358 0
ind 49
mul0 0
law 18361
mp 18359 18360 18362
* 0 6
= 18364 1
+ 48 0
+ 2181 0
= 18367 1
add0 48
law 18369
subst 18368 48 0 1746 18370
mulS 0 1
law 18372
subst 18365 18366 0 18371 18373
intro 18374
gen 18375
mp 18357 18363 18376
mp 50 18353 18377
intro 18378
= 118 25
imp 18380 6900
= 133 8
imp 18382 16686
all 18383
spec 40 17 1746
spec 18384 5 18385
spec 18381 1 18386
= 140 1
= 17257 1
spec 14 5 14188
subst 18389 13 8 18390 1746
subst 18388 42 8 18391 17293
mp 36 18387 18392
intro 18393
gen 18394
gen 18395
gen 18396
mp 47 18379 18397
intro 18398
+ 17 198
= 18400 16958
imp 18401 37
imp 38 18402
all 18403
= 14162 14192
imp 18405 109
ind 38
subst 17943 14192 1 14196 1746
subst 1621 14162 1 18408 17216
intro 18409
mp 18406 18407 18410
= 17252 9
inj 25 8
law 18413
+ 117 6
= 18415 1
subst 18416 16958 9 16976 1746
= 1 18415
addS 17 1
law 18419
refl 18400
law 18421
subst 18418 18400 17252 18420 18422
subst 17255 18400 9 18417 18423
mp 18412 18414 18424
mp 36 1746 18425
intro 18426
intro 18427
gen 18428
mp 18404 18411 18429
gen 18430
gen 18431
mp 41 18399 18432
intro 18433
+ 117 18
= 18435 1
+ 18061 5
= 18437 1
+ 11583 1
+ 17 117
+ 18440 1
= 18441 12296
spec 11532 17 11533
spec 18442 1 18443
= 18437 13
spec 6172 5 6173
refl 19
law 18447
subst 18445 18 11583 18446 18448
subst 18438 18439 31 18444 18449
= 1 18437
+ 18061 1
= 18452 12295
spec 6227 5 6228
spec 18453 1 18454
subst 18451 19 20 18455 18448
subst 18436 19 31 18450 18456
gen 18457
gen 18458
gen 18459
mp 35 18434 18460
intro 18461
+ 17 13
+ 140 17
= 1 18464
spec 6227 1 6228
spec 11531 5 18466
refl 26
law 18468
subst 18465 26 18463 18467 18469
= 18435 118
refl 20
law 18472
subst 18471 8 13 11831 18473
subst 18436 18463 26 18470 18474
subst 18438 20 26 18475 18455
gen 18476
gen 18477
gen 18478
mp 30 18462 18479
intro 18480
+ 18 198
+ 17 16958
= 18482 18483
imp 21 18484
all 18485
+ 8 0
+ 5 14192
= 18487 18488
ind 21
+ 18 0
= 18491 1
= 18 25
= 1 14162
refl 14192
law 18495
subst 18494 14192 1 14196 18496
refl 8
law 18498
subst 18493 1 14192 18497 18499
add0 8
law 18501
subst 18492 8 18488 18500 18502
mp 18489 18490 18503
+ 18061 6
= 18505 1
s 19
s 18437
= 18508 1
s 20
s 18435
= 18511 1
+ 17 9
+ 117 16971
= 18514 118
refl 18513
law 18516
subst 18515 9 16958 16979 18517
= 1 18514
addS 17 8
law 18520
subst 18519 18513 18510 18521 18517
subst 18512 18513 18483 18518 18522
= 18508 198
refl 18507
law 18525
subst 18524 19 20 1746 18526
subst 18509 18510 18483 18523 18527
addS 18 1
law 18529
subst 18506 18507 18483 18528 18530
intro 18531
gen 18532
mp 18486 18504 18533
gen 18534
gen 18535
mp 24 18481 18536
intro 18537
= 16958 14134
imp 14 18539
all 18540
= 14192 2
ind 14
+ 0 5
= 1 18544
refl 2
law 18546
subst 18545 2 1 17963 18547
subst 17941 1 2 18548 14196
mp 18542 18543 18549
s 13
= 1 14137
spec 11 1 1746
spec 10 5 18553
subst 18552 14134 18551 18554 14208
= 16971 198
refl 9
law 18557
subst 18556 8 13 1746 18558
subst 16972 18551 14134 18555 18559
subst 17212 9 14134 18560 16976
intro 18561
gen 18562
mp 18541 18550 18563
gen 18564
mp 16 18538 18565
intro 18566
+ 6 198
s 16958
= 18568 18569
imp 10 18570
all 18571
+ 198 0
= 18573 14193
ind 10
+ 6 0
= 18576 1
subst 17157 1 14192 18497 17176
add0 198
law 18579
subst 18577 198 14193 18578 18580
mp 18574 18575 18581
+ 173 6
= 18583 1
s 7
s 14140
= 18586 1
s 9
s 16971
= 18589 198
refl 18588
law 18591
subst 18590 9 16958 16979 18592
= 18586 198
refl 18585
law 18595
subst 18594 7 9 1746 18596
subst 18587 18588 18569 18593 18597
addS 6 1
law 18599
subst 18584 18585 18569 18598 18600
intro 18601
gen 18602
mp 18572 18582 18603
gen 18604
mp 12 18567 18605
intro 18606
+ 0 198
= 18608 198
imp 3 18609
all 18610
+ 0 0
= 18612 0
ind 3
add0 0
law 18615
mp 18613 18614 18616
+ 0 6
= 18618 1
s 2
s 18544
= 18621 198
refl 18620
law 18623
subst 18622 2 1 1746 18624
addS 0 1
law 18626
subst 18619 18620 198 18625 18627
intro 18628
gen 18629
mp 18611 18617 18630
mp 4 18607 18631"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 10 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((Nat.succ 0) = 0) → (n2 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n1) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((Nat.succ 0) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((n3 * n1) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → False))))))) → (n1 = (Nat.succ 0))))) :=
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
