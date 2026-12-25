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
z
= 0 1
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
v n1
* 5 9
s 10
= 8 11
imp 12 3
all 13
imp 14 3
* 7 11
+ 16 5
= 0 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 15 22
imp 23 3
s 0
+ 25 7
v n8
= 26 27
imp 28 3
all 29
imp 30 3
s 9
+ 32 7
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 7 36
+ 42 9
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
v n10
* 9 51
s 52
+ 53 7
s 25
* 55 34
s 56
= 54 57
imp 58 3
all 59
imp 60 3
* 7 57
+ 62 52
= 41 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
imp 50 70
imp 31 71
all 72
all 73
v n5
s 75
+ 76 7
v n6
s 78
* 79 9
s 80
= 77 81
imp 82 3
all 83
imp 84 3
* 7 81
+ 86 75
= 0 87
imp 88 3
all 89
imp 90 3
imp 91 3
imp 85 92
imp 93 3
imp 94 3
imp 74 95
imp 96 3
imp 97 3
imp 24 98
imp 99 3
imp 100 3
all 101
imp 102 3
imp 103 3
all 104
imp 105 3
v n7
+ 107 7
= 108 5
imp 109 3
all 110
imp 111 3
= 7 1
imp 112 113
* 34 75
= 115 1
imp 116 113
= 26 78
imp 118 3
all 119
imp 120 3
v n12
* 9 122
s 123
+ 124 7
= 125 57
imp 126 3
all 127
imp 128 3
+ 62 123
= 41 130
imp 131 3
all 132
imp 133 3
imp 134 3
imp 129 135
imp 136 3
imp 50 137
imp 121 138
all 139
all 140
s 34
+ 142 7
s 41
* 144 9
s 145
= 143 146
imp 147 3
all 148
imp 149 3
* 7 146
+ 151 34
= 0 152
imp 153 3
all 154
imp 155 3
imp 156 3
imp 150 157
imp 158 3
imp 159 3
imp 141 160
imp 161 3
imp 162 3
imp 24 163
imp 164 3
imp 165 3
all 166
imp 167 3
imp 168 3
all 169
imp 170 3
* 7 34
* 41 78
= 172 173
imp 174 3
imp 171 175
imp 176 3
imp 177 3
all 178
imp 179 3
= 8 107
imp 181 3
all 182
imp 183 3
imp 116 3
* 107 7
= 186 34
imp 187 3
all 188
imp 189 3
imp 190 3
imp 185 191
imp 184 192
imp 193 3
imp 180 194
imp 195 3
imp 196 3
imp 117 197
imp 198 3
imp 199 3
imp 114 200
imp 201 3
imp 202 3
all 203
imp 204 3
= 75 1
imp 206 113
* 7 0
= 208 78
imp 209 3
imp 171 210
imp 211 3
imp 212 3
all 213
imp 214 3
imp 206 3
= 186 0
imp 217 3
all 218
imp 219 3
imp 220 3
imp 216 221
imp 184 222
imp 223 3
imp 215 224
imp 225 3
imp 226 3
imp 207 227
imp 228 3
imp 229 3
imp 114 230
imp 231 3
imp 232 3
all 233
imp 234 3
= 9 7
imp 235 236
imp 205 237
imp 106 238
all 239
all 240
all 241
imp 4 242
all 243
all 244
all 245"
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
= 267 51
imp 1892 89
hyp
+ 591 1
= 1895 51
imp 1896 89
all 1897
imp 1898 89
imp 1899 191
= 267 0
imp 1901 191
v n12
* 5 1903
s 1904
+ 1905 1
= 1906 273
imp 1907 89
all 1908
imp 1909 89
+ 278 1904
= 127 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 266 1918
imp 755 1919
all 1920
all 1921
imp 1922 849
imp 1923 89
imp 1924 89
imp 247 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
= 1178 584
imp 1934 89
imp 1933 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
= 232 591
imp 1941 89
all 1942
imp 1943 89
imp 1901 89
* 591 1
= 1946 17
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1944 1952
imp 1953 89
imp 1940 1954
imp 1955 89
imp 1956 89
imp 1902 1957
imp 1958 89
imp 1959 89
imp 1900 1960
imp 1961 89
imp 1962 89
all 1963
+ 762 1
= 1965 51
imp 1966 89
all 1967
imp 1968 89
imp 1969 191
* 127 584
= 1971 0
imp 1972 191
v n13
* 5 1974
s 1975
+ 1976 1
= 1977 273
imp 1978 89
all 1979
imp 1980 89
+ 278 1975
= 127 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1988 89
imp 266 1989
imp 755 1990
all 1991
all 1992
imp 1993 849
imp 1994 89
imp 1995 89
imp 247 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
* 267 591
= 1691 2005
imp 2006 89
imp 2004 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
= 232 762
imp 2013 89
all 2014
imp 2015 89
imp 1972 89
* 762 1
= 2018 127
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2016 2024
imp 2025 89
imp 2012 2026
imp 2027 89
imp 2028 89
imp 1973 2029
imp 2030 89
imp 2031 89
imp 1970 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
+ 795 1
= 2038 51
imp 2039 89
all 2040
imp 2041 89
imp 2042 191
= 2005 0
imp 2044 191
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
imp 755 2062
all 2063
all 2064
imp 2065 849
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
* 584 762
= 1178 2077
imp 2078 89
imp 2076 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
= 232 795
imp 2085 89
all 2086
imp 2087 89
imp 2044 89
* 795 1
= 2090 17
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2088 2096
imp 2097 89
imp 2084 2098
imp 2099 89
imp 2100 89
imp 2045 2101
imp 2102 89
imp 2103 89
imp 2043 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 1760
+ 1 127
= 2111 0
imp 1899 2112
= 869 0
imp 2114 2112
+ 584 1131
= 169 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 1919
all 2121
all 2122
+ 127 762
s 2124
* 2125 5
s 2126
= 737 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 112
= 17 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
imp 2140 89
imp 2123 2141
imp 2142 89
imp 2143 89
imp 247 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
= 1178 1971
imp 2153 89
imp 2152 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2114 89
imp 2160 1951
imp 1944 2161
imp 2162 89
imp 2159 2163
imp 2164 89
imp 2165 89
imp 2115 2166
imp 2167 89
imp 2168 89
imp 2113 2169
imp 2170 89
+ 5 267
= 2172 0
imp 1969 2173
imp 1972 2173
+ 591 1508
= 169 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 1990
all 2181
all 2182
+ 267 795
s 2184
* 2185 5
s 2186
= 737 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 112
= 17 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
imp 2200 89
imp 2183 2201
imp 2202 89
imp 2203 89
imp 247 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
= 64 2005
imp 2213 89
imp 2212 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
= 2018 5
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2017 2224
imp 2016 2225
imp 2226 89
imp 2219 2227
imp 2228 89
imp 2229 89
imp 2175 2230
imp 2231 89
imp 2232 89
imp 2174 2233
imp 2234 89
+ 1131 1
= 2236 51
imp 2237 89
all 2238
imp 2239 89
imp 2240 191
= 2077 0
imp 2242 191
v n15
* 5 2244
s 2245
+ 2246 1
= 2247 273
imp 2248 89
all 2249
imp 2250 89
+ 278 2245
= 127 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 266 2259
imp 755 2260
all 2261
all 2262
imp 2263 849
imp 2264 89
imp 2265 89
imp 247 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
* 591 795
= 1178 2275
imp 2276 89
imp 2274 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
= 232 1131
imp 2283 89
all 2284
imp 2285 89
imp 2242 89
* 1131 1
= 2288 17
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2286 2294
imp 2295 89
imp 2282 2296
imp 2297 89
imp 2298 89
imp 2243 2299
imp 2300 89
imp 2301 89
imp 2241 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 1667
all 2308
imp 2235 2309
imp 2042 1051
imp 2044 1051
imp 983 2062
all 2313
all 2314
imp 2315 1018
imp 2316 89
imp 2317 89
imp 247 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
= 64 2077
imp 2327 89
imp 2326 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
= 2090 5
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2089 2338
imp 2088 2339
imp 2340 89
imp 2333 2341
imp 2342 89
imp 2343 89
imp 2312 2344
imp 2345 89
imp 2346 89
imp 2311 2347
imp 2348 89
+ 1508 1
= 2350 51
imp 2351 89
all 2352
imp 2353 89
imp 2354 191
= 2275 0
imp 2356 191
v n16
* 5 2358
s 2359
+ 2360 1
= 2361 273
imp 2362 89
all 2363
imp 2364 89
+ 278 2359
= 127 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 266 2373
imp 755 2374
all 2375
all 2376
imp 2377 849
imp 2378 89
imp 2379 89
imp 247 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
* 762 1131
= 1178 2389
imp 2390 89
imp 2388 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
= 232 1508
imp 2397 89
all 2398
imp 2399 89
imp 2356 89
* 1508 1
= 2402 17
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2400 2408
imp 2409 89
imp 2396 2410
imp 2411 89
imp 2412 89
imp 2357 2413
imp 2414 89
imp 2415 89
imp 2355 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 1667
all 2422
imp 2349 2423
all 2424
imp 2240 1051
imp 983 2260
all 2427
all 2428
imp 2429 1018
imp 2430 89
imp 2431 89
imp 247 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 1086
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
= 2288 5
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 1096 2450
imp 2286 2451
imp 2452 89
imp 2445 2453
imp 2454 89
imp 2455 89
imp 1054 2456
imp 2457 89
imp 2458 89
imp 2426 2459
imp 2460 89
+ 1903 1
= 2462 51
imp 2463 89
all 2464
imp 2465 89
imp 2466 191
v n17
* 5 2468
s 2469
+ 2470 1
= 2471 273
imp 2472 89
all 2473
imp 2474 89
+ 278 2469
= 127 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 266 2483
imp 755 2484
all 2485
all 2486
imp 2487 849
imp 2488 89
imp 2489 89
imp 247 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 1642
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
= 232 1903
imp 2504 89
all 2505
imp 2506 89
* 1903 1
= 2508 17
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 1550 2513
imp 2507 2514
imp 2515 89
imp 2503 2516
imp 2517 89
imp 2518 89
imp 1626 2519
imp 2520 89
imp 2521 89
imp 2467 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 1667
all 2528
imp 2461 2529
all 2530
all 2531
spec 1673 584 1894
spec 2532 869 2533
spec 2425 2111 2534
spec 2310 5 2535
+ 861 1
= 2537 1401
imp 2538 89
all 2539
imp 2540 89
+ 1406 584
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2541 2547
imp 2548 89
imp 2549 89
imp 1527 2550
imp 2551 89
imp 2552 89
imp 247 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 584 0
imp 2562 89
imp 1969 1051
imp 2562 1051
imp 983 1990
all 2566
all 2567
imp 2568 1018
imp 2569 89
imp 2570 89
imp 247 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
= 1030 591
imp 2580 89
imp 2579 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
= 2018 112
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2563 2591
imp 2016 2592
imp 2593 89
imp 2586 2594
imp 2595 89
imp 2596 89
imp 2565 2597
imp 2598 89
imp 2599 89
imp 2564 2600
imp 2601 89
= 169 1131
imp 2603 89
all 2604
imp 2605 89
imp 2606 1919
all 2607
all 2608
s 762
* 2610 5
s 2611
= 737 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 112
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 2625 89
imp 2609 2626
imp 2627 89
imp 2628 89
imp 247 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
* 1 584
= 2638 0
imp 2639 2173
= 1030 830
imp 2641 89
imp 2212 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2639 89
imp 2648 2591
imp 2016 2649
imp 2650 89
imp 2647 2651
imp 2652 89
imp 2653 89
imp 2640 2654
imp 2655 89
imp 2656 89
imp 2174 2657
imp 2658 89
imp 2637 2659
imp 2602 2660
imp 2563 2661
imp 2016 2662
= 591 0
imp 2664 89
imp 2042 1053
imp 2664 1053
imp 1130 2062
all 2668
all 2669
imp 2670 1166
imp 2671 89
imp 2672 89
imp 247 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
= 1691 762
imp 2682 89
imp 2681 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
= 2090 127
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2665 2693
imp 2088 2694
imp 2695 89
imp 2688 2696
imp 2697 89
imp 2698 89
imp 2667 2699
imp 2700 89
imp 2701 89
imp 2666 2702
imp 2703 89
= 18 0
imp 2042 2705
* 1 591
= 2707 0
imp 2708 2705
+ 762 591
= 169 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 2062
all 2715
all 2716
+ 584 267
s 2718
* 2719 5
s 2720
= 737 2721
imp 2722 89
all 2723
imp 2724 89
* 1 2721
+ 2726 112
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2725 2732
imp 2733 89
imp 2734 89
imp 2717 2735
imp 2736 89
imp 2737 89
imp 247 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
= 1691 984
imp 2747 89
imp 2746 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2708 89
imp 2754 2693
imp 2088 2755
imp 2756 89
imp 2753 2757
imp 2758 89
imp 2759 89
imp 2709 2760
imp 2761 89
imp 2762 89
imp 2706 2763
imp 2764 89
imp 2004 2765
imp 2704 2766
imp 2665 2767
imp 2088 2768
all 2769
= 762 0
imp 2771 89
imp 2240 1125
imp 2771 1125
imp 1395 2260
all 2775
all 2776
imp 2777 1415
imp 2778 89
imp 2779 89
imp 247 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
= 1030 795
imp 2789 89
imp 2788 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
= 2288 112
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2772 2800
imp 2286 2801
imp 2802 89
imp 2795 2803
imp 2804 89
imp 2805 89
imp 2774 2806
imp 2807 89
imp 2808 89
imp 2773 2809
imp 2810 89
imp 2240 1689
* 1 762
= 2813 0
imp 2814 1689
imp 1698 2260
all 2816
all 2817
imp 2818 1719
imp 2819 89
imp 2820 89
imp 247 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
= 1030 1055
imp 2830 89
imp 2829 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2814 89
imp 2837 2800
imp 2286 2838
imp 2839 89
imp 2836 2840
imp 2841 89
imp 2842 89
imp 2815 2843
imp 2844 89
imp 2845 89
imp 2812 2846
imp 2847 89
imp 2076 2848
imp 2811 2849
imp 2772 2850
imp 2286 2851
all 2852
all 2853
= 795 0
imp 2855 89
imp 2354 1125
imp 2855 1125
imp 1395 2374
all 2859
all 2860
imp 2861 1415
imp 2862 89
imp 2863 89
imp 247 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
= 1030 1131
imp 2873 89
imp 2872 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 2402 112
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2856 2884
imp 2400 2885
imp 2886 89
imp 2879 2887
imp 2888 89
imp 2889 89
imp 2858 2890
imp 2891 89
imp 2892 89
imp 2857 2893
imp 2894 89
imp 2354 1689
* 1 795
= 2897 0
imp 2898 1689
imp 1698 2374
all 2900
all 2901
imp 2902 1719
imp 2903 89
imp 2904 89
imp 247 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
= 1030 1132
imp 2914 89
imp 2913 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2898 89
imp 2921 2884
imp 2400 2922
imp 2923 89
imp 2920 2924
imp 2925 89
imp 2926 89
imp 2899 2927
imp 2928 89
imp 2929 89
imp 2896 2930
imp 2931 89
imp 2274 2932
imp 2895 2933
imp 2856 2934
imp 2400 2935
all 2936
all 2937
all 2938
imp 2466 1125
imp 1395 2484
all 2941
all 2942
imp 2943 1415
imp 2944 89
imp 2945 89
imp 247 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 1540
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
= 2508 112
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 1550 2964
imp 2507 2965
imp 2966 89
imp 2959 2967
imp 2968 89
imp 2969 89
imp 1507 2970
imp 2971 89
imp 2972 89
imp 2940 2973
imp 2974 89
imp 2466 1689
imp 1698 2484
all 2977
all 2978
imp 2979 1719
imp 2980 89
imp 2981 89
imp 247 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 1732
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 1738 2964
imp 2507 2996
imp 2997 89
imp 2995 2998
imp 2999 89
imp 3000 89
imp 1693 3001
imp 3002 89
imp 3003 89
imp 2976 3004
imp 3005 89
imp 2388 3006
imp 2975 3007
imp 1550 3008
imp 2507 3009
all 3010
all 3011
all 3012
all 3013
spec 1758 584 1894
spec 3014 267 3015
spec 2939 1 3016
spec 2854 5 3017
spec 2770 127 3018
spec 2663 112 3019
= 51 584
imp 3021 89
= 304 591
imp 3023 89
all 3024
imp 3025 89
= 51 1
imp 3027 89
= 232 5
imp 3029 89
all 3030
imp 3031 89
imp 3028 3032
imp 317 3033
spec 210 51 1894
spec 3034 584 3035
= 0 584
imp 3037 89
= 2 591
imp 3039 89
all 3040
imp 3041 89
= 0 1
imp 3043 89
imp 3044 317
imp 97 3045
spec 210 0 1894
spec 3046 584 3047
spec 97 584 1894
mp 3042 3048 3049
refl 0
law 3051
subst 191 0 584 1894 3052
mp 2562 1894 3053
intro 3054
mp 3038 3050 3055
mp 3026 3036 3056
= 584 51
refl 51
law 3059
subst 952 51 584 1894 3060
mp 3058 1894 3061
intro 3062
mp 3022 3057 3063
mp 1944 3020 3064
mp 1945 3065 1894
mp 1962 3066 1894
mp 2561 3067 1894
mp 2171 2536 3068
spec 2110 17 3069
mp 2037 3070 1894
mp 37 1894 3071
intro 3072
gen 3073
mp 1964 1894 3074
intro 3075
dne 3076
mp 104 1894 3077
intro 3078
imp 1933 1784
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 1483 1951
imp 1944 3085
imp 3086 89
imp 3084 3087
imp 3088 89
imp 3089 89
imp 1768 3090
imp 3091 89
imp 3092 89
imp 1900 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 2004 1784
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
= 2018 17
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 1483 3108
imp 2016 3109
imp 3110 89
imp 3103 3111
imp 3112 89
imp 3113 89
imp 1768 3114
imp 3115 89
imp 3116 89
imp 1970 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 191
spec 1806 267 1894
spec 3123 1 3124
imp 1051 191
= 1030 17
imp 3127 89
imp 2004 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 1051 89
imp 3134 2591
imp 2016 3135
imp 3136 89
imp 3133 3137
imp 3138 89
imp 3139 89
imp 3126 3140
imp 3141 89
imp 3142 89
imp 1970 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
subst 3148 127 0 1894 1894
mp 3098 3125 3149
refl 1
law 3151
subst 1667 1 0 3150 3152
= 1030 0
imp 3154 89
imp 1933 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 1946 112
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 1483 3165
imp 1944 3166
imp 3167 89
imp 3160 3168
imp 3169 89
imp 3170 89
imp 1768 3171
imp 3172 89
imp 3173 89
imp 1900 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
spec 3123 5 3124
= 1691 17
imp 3181 89
imp 2004 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3134 2023
imp 2016 3188
imp 3189 89
imp 3187 3190
imp 3191 89
imp 3192 89
imp 3126 3193
imp 3194 89
imp 3195 89
imp 1970 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
* 17 127
= 326 0
= 1 267
refl 127
law 3205
subst 3204 127 0 1894 3206
mul0 17
law 3208
subst 3203 0 127 3207 3209
subst 3201 3202 0 3210 1894
mp 3179 3180 3211
subst 1616 0 1 3153 3212
mp 104 1894 3213
intro 3214
mp 1550 3079 3215
intro 3216
dne 3217
mp 104 1894 3218
intro 3219
= 869 1
imp 1964 89
imp 2562 191
= 1178 591
imp 3224 89
imp 2004 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 2563 3108
imp 2016 3231
imp 3232 89
imp 3230 3233
imp 3234 89
imp 3235 89
imp 3223 3236
imp 3237 89
imp 3238 89
imp 1970 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 3204
imp 2076 1815
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 1096 2095
imp 2088 3251
imp 3252 89
imp 3250 3253
imp 3254 89
imp 3255 89
imp 1813 3256
imp 3257 89
imp 3258 89
imp 2043 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 1667
all 3265
imp 1899 3266
spec 1843 267 1894
spec 3267 127 3268
= 584 1
= 1895 5
imp 3271 89
all 3272
imp 3273 89
imp 3270 3274
spec 110 267 1894
spec 3275 51 3276
mp 1892 3277 1894
mp 1504 3269 3278
spec 3245 1 3279
mp 3222 3280 1894
subst 1667 1 127 3281 3152
* 1 267
= 3283 267
= 1 112
= 232 1152
imp 3286 89
all 3287
imp 3288 89
+ 1157 51
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 3297 89
imp 1150 3298
imp 3299 89
imp 3300 89
imp 247 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
+ 635 1
= 3310 1152
imp 3311 89
all 3312
imp 3313 89
+ 1157 267
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 3322 89
imp 1150 3323
imp 3324 89
imp 3325 89
imp 247 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
= 112 1
imp 1538 3335
imp 2561 3336
= 634 2612
imp 3338 89
all 3339
imp 3340 89
+ 2617 127
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 2609 3350
imp 3351 89
imp 3352 89
imp 247 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 2637 104
imp 3361 3362
all 3363
imp 2568 1227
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
imp 2579 104
imp 3375 3376
all 3377
all 3378
spec 1243 267 1894
spec 3379 112 3380
spec 3364 17 3381
spec 3337 51 3382
mp 3334 3383 1894
imp 1395 287
all 3385
all 3386
= 232 1401
imp 3388 89
all 3389
imp 3390 89
+ 1406 51
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3391 3397
imp 3398 89
imp 3399 89
imp 3387 3400
imp 3401 89
imp 3402 89
imp 247 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
= 1 584
refl 267
law 3413
subst 3412 267 51 1894 3414
spec 1890 112 1894
subst 3411 51 267 3415 3416
mp 3309 3384 3417
refl 17
law 3419
subst 3285 17 51 3418 3420
spec 56 127 1894
subst 3284 51 17 3421 3422
subst 3221 127 1 3282 3423
imp 2114 191
= 1030 1971
imp 3426 89
imp 1933 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 2160 3165
imp 1944 3433
imp 3434 89
imp 3432 3435
imp 3436 89
imp 3437 89
imp 3425 3438
imp 3439 89
imp 3440 89
imp 1900 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
= 1178 2005
imp 3447 89
imp 2004 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 2017 3108
imp 2016 3454
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3458 89
imp 1973 3459
imp 3460 89
imp 3461 89
imp 1970 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
= 1 869
imp 3467 3468
spec 3267 3202 3268
mp 1504 3470 3278
spec 3469 5 3471
mp 3446 3472 1894
subst 1616 3202 1 3424 3473
mp 104 1894 3474
intro 3475
mp 1893 3220 3476
intro 3477
dne 3478
intro 3479
intro 3480
intro 3481
gen 3482
gen 3483
gen 3484
intro 3485
gen 3486
gen 3487
gen 3488
intro 3489
= 169 635
imp 3491 89
all 3492
imp 3493 89
imp 3494 1860
all 3495
all 3496
s 371
* 3498 5
s 3499
= 232 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 51
= 17 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
imp 3513 89
imp 3497 3514
imp 3515 89
imp 3516 89
imp 247 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 1890 3525
all 3526
imp 251 1860
all 3528
all 3529
imp 3530 291
imp 3531 89
imp 3532 89
imp 247 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
ind 1890
spec 302 51 1894
mp 3541 3542 3543
imp 865 1860
all 3545
all 3546
imp 3547 968
imp 3548 89
imp 3549 89
imp 247 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
* 51 51
spec 56 51 1894
imp 755 1860
all 3561
all 3562
imp 3563 849
imp 3564 89
imp 3565 89
imp 247 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
* 112 51
s 3575
+ 3576 1
= 3577 874
imp 3578 89
all 3579
imp 3580 89
+ 879 3575
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 3589 89
imp 3547 3590
imp 3591 89
imp 3592 89
imp 247 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3574 3601
all 3602
spec 902 51 1894
spec 3603 1 3604
spec 3602 51 3605
mp 1890 3606 1894
subst 3558 3559 51 3560 3607
intro 3608
gen 3609
mp 3527 3544 3610
mp 1891 3490 3611
intro 3612
= 5 17
imp 1123 1051
imp 1125 1051
= 64 127
imp 3617 89
imp 1384 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 1190 1391
imp 1189 3624
imp 3625 89
imp 3623 3626
imp 3627 89
imp 3628 89
imp 3616 3629
imp 3630 89
imp 3631 89
imp 3615 3632
imp 3633 89
imp 1051 3285
imp 3634 3635
= 1 127
imp 1051 3637
imp 1606 3638
all 3639
imp 1899 1051
imp 983 1919
all 3642
all 3643
imp 3644 1018
imp 3645 89
imp 3646 89
imp 247 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 1086
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
= 1946 5
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 1096 3665
imp 1944 3666
imp 3667 89
imp 3660 3668
imp 3669 89
imp 3670 89
imp 1054 3671
imp 3672 89
imp 3673 89
imp 3641 3674
imp 3675 89
imp 3676 1761
all 3677
all 3678
spec 1765 112 1894
spec 3679 17 3680
spec 3640 1 3681
spec 3636 5 3682
mp 1836 3683 1894
imp 3634 3615
imp 1606 1568
all 3686
imp 3676 3641
all 3688
all 3689
spec 1117 112 1894
spec 3690 17 3691
spec 3687 1 3692
spec 3685 5 3693
mp 1836 3694 1894
mp 1050 3695 1894
mp 191 3684 3696
mp 3614 1894 3697
intro 3698
gen 3699
mp 1838 1894 3700
intro 3701
dne 3702
intro 3703
gen 3704
intro 3705
gen 3706
gen 3707
mp 1844 3613 3708
intro 3709
imp 1084 1473
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 1483 1102
imp 1095 3716
imp 3717 89
imp 3715 3718
imp 3719 89
imp 3720 89
imp 1471 3721
imp 3722 89
imp 3723 89
imp 1052 3724
imp 3725 89
imp 3726 3126
imp 1384 1473
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 1483 1391
imp 1189 3733
imp 3734 89
imp 3732 3735
imp 3736 89
imp 3737 89
imp 1471 3738
imp 3739 89
imp 3740 89
imp 3615 3741
imp 3742 89
imp 3743 3126
all 3744
imp 1583 1086
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 1096 1595
imp 1549 3751
imp 3752 89
imp 3750 3753
imp 3754 89
imp 3755 89
imp 1054 3756
imp 3757 89
imp 3758 89
imp 1568 3759
imp 3760 89
imp 3761 1761
all 3762
all 3763
spec 1765 17 1894
spec 3764 0 3765
spec 3745 1 3766
spec 3727 5 3767
mp 1801 3768 1894
imp 3726 1051
imp 3743 1051
all 3771
spec 1498 17 1894
spec 3772 1 3773
spec 3770 5 3774
mp 1801 3775 1894
mp 191 3769 3776
mp 1051 1894 3777
intro 3778
gen 3779
mp 1803 1894 3780
intro 3781
dne 3782
intro 3783
gen 3784
gen 3785
mp 1807 3710 3786
intro 3787
= 232 738
imp 3789 89
all 3790
imp 3791 89
+ 743 51
= 17 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3792 3798
imp 3799 89
imp 3800 89
imp 1771 3801
imp 3802 89
imp 3803 89
imp 247 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 1538 1642
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 1655
imp 3818 89
imp 3819 89
imp 1507 3820
imp 3821 89
imp 3822 89
imp 1505 3823
imp 3824 89
imp 1177 3617
imp 3825 3826
all 3827
imp 1899 1053
imp 1901 1053
imp 1130 1919
all 3831
all 3832
imp 3833 1166
imp 3834 89
imp 3835 89
imp 247 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 1935
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 1954
imp 3850 89
imp 3851 89
imp 3830 3852
imp 3853 89
imp 3854 89
imp 3829 3855
imp 3856 89
imp 1583 1584
imp 3857 3858
all 3859
all 3860
imp 1969 1053
imp 1130 1990
all 3863
all 3864
imp 3865 1166
imp 3866 89
imp 3867 89
imp 247 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 1180
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 1190 3108
imp 2016 3882
imp 3883 89
imp 3881 3884
imp 3885 89
imp 3886 89
imp 1126 3887
imp 3888 89
imp 3889 89
imp 3862 3890
imp 3891 89
imp 3655 1085
imp 3892 3893
all 3894
all 3895
all 3896
spec 1250 112 1894
spec 3897 17 3898
spec 3861 5 3899
spec 3828 1 3900
spec 1246 51 3901
mp 1113 3902 1894
imp 583 1070
all 3904
all 3905
imp 3906 1879
imp 3907 89
imp 3908 89
imp 247 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
refl 5
law 3918
subst 1760 5 0 1894 3919
spec 302 112 1894
subst 3917 0 5 3920 3921
mp 3812 3903 3922
= 1 233
spec 56 1 1894
refl 55
law 3926
subst 3924 55 1 3925 3927
subst 104 55 17 3923 3928
intro 3929
intro 3930
gen 3931
gen 3932
gen 3933
gen 3934
mp 1766 3788 3935
intro 3936
= 133 0
imp 1899 3938
= 268 0
imp 3940 3938
+ 1131 762
= 169 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 1919
all 3947
all 3948
s 1279
* 3950 5
s 3951
= 737 3952
imp 3953 89
all 3954
imp 3955 89
* 1 3952
+ 3957 112
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3956 3963
imp 3964 89
imp 3965 89
imp 3949 3966
imp 3967 89
imp 3968 89
imp 247 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
* 17 584
= 1691 3978
imp 3979 89
imp 3977 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3940 89
= 1946 127
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3986 3991
imp 1944 3992
imp 3993 89
imp 3985 3994
imp 3995 89
imp 3996 89
imp 3941 3997
imp 3998 89
imp 3999 89
imp 3939 4000
imp 4001 89
= 232 51
imp 4003 89
all 4004
imp 4005 89
spec 181 51 1894
= 1965 5
imp 4008 89
all 4009
imp 4010 89
imp 4011 3032
imp 2016 4012
= 232 17
imp 4014 89
all 4015
imp 4016 89
imp 108 3032
imp 4017 4018
all 4019
spec 125 231 1894
spec 4020 584 4021
spec 4013 51 4022
mp 1944 4023 1894
mp 1899 4024 1894
mp 4006 4007 4025
intro 4026
dne 4027
intro 4028
mp 3939 1894 4029
= 0 268
= 304 3978
imp 4032 89
all 4033
imp 4034 89
imp 317 3044
spec 189 0 1894
spec 4036 268 4037
= 304 584
imp 4039 89
all 4040
imp 4041 89
= 304 148
imp 4043 89
all 4044
imp 4045 89
imp 317 4046
imp 565 4047
spec 324 5 1894
spec 4048 267 4049
imp 1572 1227
imp 4051 89
imp 4052 89
imp 247 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 3844 317
imp 2004 317
all 4063
spec 1045 584 1894
= 304 231
imp 4066 89
all 4067
imp 4068 89
imp 3032 317
imp 4069 4070
imp 108 317
imp 313 4072
all 4073
spec 125 51 1894
spec 4074 231 4075
spec 4071 584 4076
spec 102 51 1894
mp 4069 4077 4078
mp 1944 4079 1894
mp 3026 4065 4080
spec 4064 17 4081
spec 4062 5 4082
mp 4061 4083 1894
mp 313 4050 4084
= 0 267
imp 4086 89
= 2 584
imp 4088 89
all 4089
imp 4090 89
spec 3046 267 3047
spec 97 267 1894
mp 4091 4092 4093
subst 191 0 267 1894 3052
mp 1901 1894 4095
intro 4096
mp 4087 4094 4097
mp 4042 4085 4098
mp 4035 4038 4099
= 1 3978
refl 268
law 4102
subst 4101 268 0 1894 4103
mp 4031 4100 4104
intro 4105
mp 3940 4106 1894
intro 4107
dne 4108
intro 4109
mp 3941 1894 4110
* 112 127
s 4112
+ 4113 1
= 4114 1705
imp 4115 89
all 4116
imp 4117 89
+ 1710 4112
= 17 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4118 4124
imp 4125 89
imp 4126 89
imp 1701 4127
imp 4128 89
imp 4129 89
imp 247 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
* 64 112
= 4139 268
imp 4140 89
imp 4138 4141
imp 4142 89
spec 3983 64 1894
* 127 112
s 4145
+ 4146 1
= 4147 3952
imp 4148 89
all 4149
imp 4150 89
+ 3957 4145
= 17 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4151 4157
imp 4158 89
imp 4159 89
imp 3949 4160
imp 4161 89
imp 4162 89
imp 247 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 3844 4171
+ 1508 584
= 169 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 1990
all 4178
all 4179
+ 795 127
s 4181
* 4182 5
s 4183
= 1289 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 1287
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4197 89
imp 4180 4198
imp 4199 89
imp 4200 89
imp 247 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 2004 4209
all 4210
+ 1903 584
= 169 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 2062
all 4217
all 4218
+ 1131 127
s 4220
* 4221 5
s 4222
= 1289 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 1287
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 89
imp 4219 4237
imp 4238 89
imp 4239 89
imp 247 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 2076 4248
all 4249
all 4250
imp 2637 4251
imp 1283 2260
all 4253
all 4254
imp 4255 1307
imp 4256 89
imp 4257 89
imp 247 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 2274 4266
all 4267
all 4268
imp 2004 4269
all 4270
spec 1324 584 1894
spec 4271 127 4272
spec 4252 1 4273
mp 1538 4274 1894
spec 4211 17 4275
spec 4172 5 4276
mp 4061 4277 1894
mp 4138 1894 4278
* 5 17
* 4280 127
= 4281 1
* 5 1030
* 5 127
* 17 4284
= 4285 70
refl 4283
law 4287
subst 4286 1030 267 1894 4288
* 5 112
* 1 4290
= 1 4285
= 4285 1
* 4280 1
* 5 70
= 4294 4295
spec 86 1 1894
spec 85 5 4297
spec 4296 112 4298
* 59 112
* 69 127
= 4301 1691
= 70 1178
spec 66 5 1894
spec 4303 1 4304
refl 4300
law 4306
subst 4302 59 64 4305 4307
= 1 4301
* 148 1
* 112 59
= 4310 4311
all 4312
spec 86 5 1894
spec 4313 1 4314
spec 84 112 4315
subst 4309 4300 4283 4316 4307
subst 4293 4300 4139 4308 4317
subst 4293 4139 4291 4299 4318
subst 4292 4283 4291 4319 4288
subst 4282 4291 4283 4320 4299
subst 4282 4283 268 4289 4321
mp 4140 4279 4322
intro 4323
mp 4143 4144 4324
intro 4325
mp 3985 1894 4326
imp 1899 1506
imp 1901 1506
= 1691 584
imp 4330 89
imp 2637 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 1945 3991
imp 1944 4337
imp 4338 89
imp 4336 4339
imp 4340 89
imp 4341 89
imp 4329 4342
imp 4343 89
imp 4344 89
imp 4328 4345
imp 4346 89
imp 1969 1901
imp 2562 1901
= 169 1508
imp 4350 89
all 4351
imp 4352 89
imp 4353 1990
all 4354
all 4355
s 795
* 4357 5
s 4358
= 737 4359
imp 4360 89
all 4361
imp 4362 89
* 1 4359
+ 4364 112
= 17 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4363 4370
imp 4371 89
imp 4372 89
imp 4356 4373
imp 4374 89
imp 4375 89
imp 247 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
= 64 591
imp 4385 89
imp 4384 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 2563 2224
imp 2016 4392
imp 4393 89
imp 4391 4394
imp 4395 89
imp 4396 89
imp 4349 4397
imp 4398 89
imp 4399 89
imp 4348 4400
imp 4401 89
imp 4402 4393
imp 2664 1051
= 64 762
imp 4405 89
imp 2326 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 2665 2338
imp 2088 4412
imp 4413 89
imp 4411 4414
imp 4415 89
imp 4416 89
imp 4404 4417
imp 4418 89
imp 4419 89
imp 2311 4420
imp 4421 89
imp 4422 4413
all 4423
imp 2461 2452
all 4425
all 4426
spec 1456 584 1894
spec 4427 267 4428
spec 4424 127 4429
spec 4403 112 4430
mp 4347 4431 1894
mp 1944 4432 1894
mp 1945 4433 1894
intro 4434
intro 4435
mp 3993 4327 4436
intro 4437
mp 3996 4111 4438
intro 4439
mp 3999 4030 4440
intro 4441
intro 4442
mp 1539 1894 1894
intro 4444
intro 4445
mp 1541 1894 4446
intro 4447
dne 4448
mp 1539 4443 4449
intro 4450
mp 1538 1894 1894
intro 4452
intro 4453
mp 1541 1894 4454
intro 4455
dne 4456
mp 1538 4451 4457
intro 4458
mp 1542 4459 1894
mp 4002 1894 4460
intro 4461
gen 4462
mp 1544 1894 4463
intro 4464
dne 4465
intro 4466
mp 1558 1894 1894
intro 4468
intro 4469
mp 1560 1894 4470
intro 4471
dne 4472
mp 1558 4467 4473
intro 4474
mp 1545 1894 1894
intro 4476
intro 4477
mp 1560 1894 4478
intro 4479
dne 4480
mp 1545 4475 4481
intro 4482
mp 1561 1894 1894
intro 4484
intro 4485
mp 1563 1894 4486
intro 4487
dne 4488
mp 1561 4483 4489
intro 4490
mp 1507 1894 1894
intro 4492
intro 4493
mp 1563 1894 4494
intro 4495
dne 4496
mp 1507 4491 4497
intro 4498
mp 1564 1894 1894
intro 4500
intro 4501
mp 1566 1894 4502
intro 4503
dne 4504
mp 1564 4499 4505
intro 4506
mp 1505 1894 1894
intro 4508
intro 4509
mp 1566 1894 4510
intro 4511
dne 4512
mp 1505 4507 4513
intro 4514
mp 1567 4515 1894
intro 4516
intro 4517
intro 4518
intro 4519
gen 4520
gen 4521
gen 4522
gen 4523
gen 4524
gen 4525
mp 1759 3937 4526
intro 4527
imp 1901 1051
= 1030 584
imp 4530 89
imp 3655 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 1945 3165
imp 1944 4537
imp 4538 89
imp 4536 4539
imp 4540 89
imp 4541 89
imp 4529 4542
imp 4543 89
imp 4544 89
imp 3641 4545
imp 4546 89
= 64 584
imp 4548 89
imp 2637 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 1945 3665
imp 1944 4555
imp 4556 89
imp 4554 4557
imp 4558 89
imp 4559 89
imp 4329 4560
imp 4561 89
imp 4562 89
imp 4328 4563
imp 4564 89
imp 4565 1616
imp 4547 4566
imp 2562 1053
= 1691 591
imp 4569 89
imp 3876 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 2563 2023
imp 2016 4576
imp 4577 89
imp 4575 4578
imp 4579 89
imp 4580 89
imp 4568 4581
imp 4582 89
imp 4583 89
imp 3862 4584
imp 4585 89
imp 2579 4386
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 4394
imp 4592 89
imp 4593 89
imp 2565 4594
imp 4595 89
imp 4596 89
imp 2564 4597
imp 4598 89
imp 4599 3335
imp 4586 4600
all 4601
imp 2042 1125
imp 2664 1125
imp 1395 2062
all 4605
all 4606
imp 4607 1415
imp 4608 89
imp 4609 89
imp 247 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
= 1030 762
imp 4619 89
imp 4618 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
= 2090 112
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 2665 4630
imp 2088 4631
imp 4632 89
imp 4625 4633
imp 4634 89
imp 4635 89
imp 4604 4636
imp 4637 89
imp 4638 89
imp 4603 4639
imp 4640 89
imp 4422 1616
imp 4641 4642
all 4643
all 4644
imp 2771 1051
= 64 795
imp 4647 89
imp 2440 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 2772 2450
imp 2286 4654
imp 4655 89
imp 4653 4656
imp 4657 89
imp 4658 89
imp 4646 4659
imp 4660 89
imp 4661 89
imp 2426 4662
imp 4663 89
imp 4664 1616
imp 2811 4665
all 4666
all 4667
all 4668
imp 2872 1540
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 1550 2884
imp 2400 4675
imp 4676 89
imp 4674 4677
imp 4678 89
imp 4679 89
imp 1507 4680
imp 4681 89
imp 4682 89
imp 2857 4683
imp 4684 89
imp 2354 1051
imp 983 2374
all 4687
all 4688
imp 4689 1018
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
imp 4700 1585
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
= 2402 5
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 1550 4710
imp 2400 4711
imp 4712 89
imp 4705 4713
imp 4714 89
imp 4715 89
imp 1569 4716
imp 4717 89
imp 4718 89
imp 4686 4719
imp 4720 89
imp 4721 1616
imp 4685 4722
all 4723
all 4724
all 4725
all 4726
spec 1623 267 1894
spec 4727 127 4728
spec 4669 1 4729
spec 4645 5 4730
spec 4602 112 4731
spec 4567 17 4732
mp 1663 4733 1894
mp 1567 4734 1894
mp 3614 1894 4735
intro 4736
gen 4737
mp 1665 1894 4738
intro 4739
dne 4740
intro 4741
gen 4742
intro 4743
gen 4744
gen 4745
gen 4746
gen 4747
mp 1674 4528 4748
intro 4749
imp 1538 89
all 4751
imp 1933 89
all 4753
imp 4754 89
spec 907 267 1894
spec 4755 112 4756
spec 198 1 1894
spec 4036 1 4037
= 3283 591
imp 4760 89
imp 4384 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
= 2018 267
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 2563 4771
imp 2016 4772
imp 4773 89
imp 4766 4774
imp 4775 89
imp 4776 89
imp 4349 4777
imp 4778 89
imp 4779 89
imp 4348 4780
imp 4781 89
imp 2637 317
imp 4782 4783
imp 2042 2562
imp 2664 2562
= 169 1903
imp 4787 89
all 4788
imp 4789 89
imp 4790 2062
all 4791
all 4792
s 1131
* 4794 5
s 4795
= 737 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 112
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
imp 4809 89
imp 4793 4810
imp 4811 89
imp 4812 89
imp 247 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
= 1178 762
imp 4822 89
imp 4821 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 2665 2095
imp 2088 4829
imp 4830 89
imp 4828 4831
imp 4832 89
imp 4833 89
imp 4786 4834
imp 4835 89
imp 4836 89
imp 4785 4837
imp 4838 89
imp 4384 317
imp 4839 4840
all 4841
imp 2240 1053
imp 2771 1053
imp 1130 2260
all 4845
all 4846
imp 4847 1166
imp 4848 89
imp 4849 89
imp 247 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 1178 795
imp 4859 89
imp 4858 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 2772 2293
imp 2286 4866
imp 4867 89
imp 4865 4868
imp 4869 89
imp 4870 89
imp 4844 4871
imp 4872 89
imp 4873 89
imp 4843 4874
imp 4875 89
imp 2326 317
imp 4876 4877
all 4878
all 4879
imp 2354 1053
imp 1130 2374
all 4882
all 4883
imp 4884 1166
imp 4885 89
imp 4886 89
imp 247 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 1180
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 1190 2407
imp 2400 4901
imp 4902 89
imp 4900 4903
imp 4904 89
imp 4905 89
imp 1126 4906
imp 4907 89
imp 4908 89
imp 4881 4909
imp 4910 89
imp 2440 317
imp 4911 4912
all 4913
all 4914
all 4915
spec 1213 584 1894
spec 4916 267 4917
spec 4880 127 4918
spec 4842 112 4919
spec 4784 1 4920
mp 4347 4921 1894
mp 1538 4922 1894
mp 317 4759 4923
subst 1667 1 0 1894 3152
mp 3043 4924 4925
intro 4926
mp 192 4758 4927
= 127 17
* 127 193
= 4930 220
* 267 193
* 112 193
= 4932 4933
= 267 112
imp 4934 4935
* 584 193
= 4937 221
= 584 5
imp 4938 4939
all 4940
spec 229 127 1894
spec 4941 17 4942
spec 4936 1 4943
= 1191 326
* 267 17
= 4946 1
* 17 267
= 4948 1
= 591 1
= 1 421
= 326 1030
spec 66 17 1894
spec 4952 5 4953
refl 69
law 4955
subst 4951 69 4280 4954 4956
* 17 112
= 1 4958
imp 3833 1341
imp 4960 89
imp 4961 89
imp 247 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 1969 1125
imp 2562 1125
imp 1395 1990
all 4973
all 4974
imp 4975 1415
imp 4976 89
imp 4977 89
imp 247 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 2581
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 2594
imp 4992 89
imp 4993 89
imp 4972 4994
imp 4995 89
imp 4996 89
imp 4971 4997
imp 4998 89
imp 2042 1506
imp 2664 1506
imp 2606 2062
all 5002
all 5003
imp 5004 2626
imp 5005 89
imp 5006 89
imp 247 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 2683
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 2696
imp 5021 89
imp 5022 89
imp 5001 5023
imp 5024 89
imp 5025 89
imp 5000 5026
imp 5027 89
imp 4986 2580
imp 5028 5029
imp 2240 1901
imp 2771 1901
imp 4353 2260
all 5033
all 5034
imp 5035 4373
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
imp 5046 4860
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 4868
imp 5052 89
imp 5053 89
imp 5032 5054
imp 5055 89
imp 5056 89
imp 5031 5057
imp 5058 89
imp 5015 4405
imp 5059 5060
all 5061
imp 2855 1053
= 1178 1131
imp 5064 89
imp 4895 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 2856 2407
imp 2400 5071
imp 5072 89
imp 5070 5073
imp 5074 89
imp 5075 89
imp 5063 5076
imp 5077 89
imp 5078 89
imp 4881 5079
imp 5080 89
imp 2440 4647
imp 5081 5082
all 5083
all 5084
imp 2466 1053
imp 1130 2484
all 5087
all 5088
imp 5089 1166
imp 5090 89
imp 5091 89
imp 247 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 1180
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 1190 2513
imp 2507 5106
imp 5107 89
imp 5105 5108
imp 5109 89
imp 5110 89
imp 1126 5111
imp 5112 89
imp 5113 89
imp 5086 5114
imp 5115 89
imp 4700 1085
imp 5116 5117
all 5118
all 5119
all 5120
spec 1250 591 1894
spec 5121 584 5122
spec 5085 112 5123
spec 5062 17 5124
spec 5030 5 5125
mp 4999 5126 1894
imp 583 1990
all 5128
all 5129
= 3310 1865
imp 5131 89
all 5132
imp 5133 89
+ 1870 267
= 17 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
imp 5142 89
imp 5130 5143
imp 5144 89
imp 5145 89
imp 247 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
= 2638 762
imp 5155 89
imp 4821 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
= 2090 584
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 2665 5166
imp 2088 5167
imp 5168 89
imp 5161 5169
imp 5170 89
imp 5171 89
imp 4786 5172
imp 5173 89
imp 5174 89
imp 4785 5175
imp 5176 89
imp 5015 4406
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 4414
imp 5183 89
imp 5184 89
imp 5001 5185
imp 5186 89
imp 5187 89
imp 5000 5188
imp 5189 89
= 584 127
imp 5190 5191
imp 5177 5192
imp 2240 2664
imp 2771 2664
= 169 1974
imp 5196 89
all 5197
imp 5198 89
imp 5199 2260
all 5200
all 5201
s 1508
* 5203 5
s 5204
= 737 5205
imp 5206 89
all 5207
imp 5208 89
* 1 5205
+ 5210 112
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5209 5216
imp 5217 89
imp 5218 89
imp 5202 5219
imp 5220 89
imp 5221 89
imp 247 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
= 2707 795
imp 5231 89
imp 5230 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
= 2288 591
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 2772 5242
imp 2286 5243
imp 5244 89
imp 5237 5245
imp 5246 89
imp 5247 89
imp 5195 5248
imp 5249 89
imp 5250 89
imp 5194 5251
imp 5252 89
= 591 5
imp 4664 5254
imp 5253 5255
all 5256
imp 2354 2771
imp 2855 2771
= 169 2046
imp 5260 89
all 5261
imp 5262 89
imp 5263 2374
all 5264
all 5265
s 1903
* 5267 5
s 5268
= 737 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 112
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
imp 5282 89
imp 5266 5283
imp 5284 89
imp 5285 89
imp 247 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 2874
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 2887
imp 5300 89
imp 5301 89
imp 5259 5302
imp 5303 89
imp 5304 89
imp 5258 5305
imp 5306 89
imp 2855 1051
= 64 1131
imp 5309 89
imp 4700 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 2856 4710
imp 2400 5316
imp 5317 89
imp 5315 5318
imp 5319 89
imp 5320 89
imp 5308 5321
imp 5322 89
imp 5323 89
imp 4686 5324
imp 5325 89
= 762 5
imp 5326 5327
imp 5307 5328
all 5329
all 5330
= 1131 0
imp 5332 1125
= 1030 1508
imp 5334 89
imp 2954 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5332 89
imp 5341 2964
imp 2507 5342
imp 5343 89
imp 5340 5344
imp 5345 89
imp 5346 89
imp 5333 5347
imp 5348 89
imp 5349 89
imp 2940 5350
imp 5351 89
imp 2466 1051
imp 5332 1051
imp 983 2484
all 5355
all 5356
imp 5357 1018
imp 5358 89
imp 5359 89
imp 247 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
= 64 1508
imp 5369 89
imp 5368 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
= 2508 5
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5341 5380
imp 2507 5381
imp 5382 89
imp 5375 5383
imp 5384 89
imp 5385 89
imp 5354 5386
imp 5387 89
imp 5388 89
imp 5353 5389
imp 5390 89
imp 5391 1607
imp 5352 5392
all 5393
all 5394
all 5395
+ 1974 1
= 5397 51
imp 5398 89
all 5399
imp 5400 89
imp 5401 1125
v n18
* 5 5403
s 5404
+ 5405 1
= 5406 273
imp 5407 89
all 5408
imp 5409 89
+ 278 5404
= 127 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 266 5418
imp 1395 5419
all 5420
all 5421
imp 5422 1415
imp 5423 89
imp 5424 89
imp 247 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 1540
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 232 1974
imp 5439 89
all 5440
imp 5441 89
* 1974 1
= 5443 112
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 1550 5448
imp 5442 5449
imp 5450 89
imp 5438 5451
imp 5452 89
imp 5453 89
imp 1507 5454
imp 5455 89
imp 5456 89
imp 5402 5457
imp 5458 89
imp 5401 1051
imp 983 5419
all 5461
all 5462
imp 5463 1018
imp 5464 89
imp 5465 89
imp 247 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 1585
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
= 5443 5
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 1550 5484
imp 5442 5485
imp 5486 89
imp 5479 5487
imp 5488 89
imp 5489 89
imp 1569 5490
imp 5491 89
imp 5492 89
imp 5460 5493
imp 5494 89
imp 5495 1607
imp 5459 5496
all 5497
all 5498
all 5499
all 5500
spec 1614 591 1894
spec 5501 584 5502
spec 5396 267 5503
spec 5331 127 5504
spec 5257 112 5505
spec 5193 17 5506
mp 4782 5507 1894
mp 4999 5508 1894
subst 5154 267 112 5509 1894
mp 4970 5127 5510
refl 4280
law 5512
subst 4959 4280 584 5511 5513
subst 4950 4280 69 4957 5514
imp 4384 4760
imp 5177 5516
imp 5230 4860
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 4868
imp 5523 89
imp 5524 89
imp 5195 5525
imp 5526 89
imp 5527 89
imp 5194 5528
imp 5529 89
imp 4821 4405
imp 5530 5531
all 5532
spec 5085 267 5123
spec 5533 127 5534
spec 5517 5 5535
mp 4782 5536 1894
mp 3361 5537 1894
subst 4949 584 69 5515 5538
= 1191 3283
spec 66 127 1894
spec 5540 5 5541
subst 4947 4284 69 5539 5542
subst 4945 5 193 1894 5543
mp 4931 4944 5544
mp 4929 1894 5545
intro 5546
gen 5547
mp 196 4928 5548
intro 5549
dne 5550
mp 1607 1894 5551
intro 5552
gen 5553
mp 4752 4757 5554
intro 5555
dne 5556
intro 5557
intro 5558
gen 5559
gen 5560
gen 5561
gen 5562
gen 5563
gen 5564
mp 1624 4750 5565
intro 5566
imp 1504 89
= 25 127
imp 5569 89
all 5570
imp 5571 89
= 1119 5
imp 5573 89
all 5574
imp 5575 89
= 8 267
imp 5577 89
all 5578
imp 5579 89
= 127 1
imp 5580 5581
imp 5576 5582
spec 214 112 1894
spec 5583 5 5584
= 59 584
imp 5586 89
all 5587
imp 5588 89
imp 1538 5589
all 5590
imp 5591 1432
imp 1432 5591
imp 5593 89
imp 5592 5594
all 3858
imp 3844 4548
all 5597
= 59 591
imp 5599 89
all 5600
imp 5601 89
imp 2637 5602
all 5603
= 1119 112
imp 5605 89
all 5606
imp 5607 89
imp 5604 5608
imp 5608 5604
imp 5610 89
imp 5609 5611
imp 5612 89
imp 3665 5613
imp 5598 5614
imp 1945 5615
imp 1944 5616
imp 2579 4385
all 5618
= 59 762
imp 5620 89
all 5621
imp 5622 89
imp 4384 5623
all 5624
= 1500 17
imp 5626 89
all 5627
imp 5628 89
imp 5625 5629
imp 5629 5625
imp 5631 89
imp 5630 5632
imp 5633 89
imp 2224 5634
imp 5619 5635
imp 2563 5636
imp 2016 5637
all 5638
imp 2326 1085
all 5640
imp 4821 569
all 5642
= 1895 17
imp 5644 89
all 5645
imp 5646 89
imp 5643 5647
imp 5647 5643
imp 5649 89
imp 5648 5650
imp 5651 89
imp 2338 5652
imp 5641 5653
imp 1096 5654
imp 2088 5655
all 5656
all 5657
imp 2440 1085
all 5659
imp 2788 569
all 5661
imp 5662 1432
imp 1432 5662
imp 5664 89
imp 5663 5665
imp 5666 89
imp 2450 5667
imp 5660 5668
imp 1096 5669
imp 2286 5670
all 5671
all 5672
all 5673
spec 1445 267 1894
spec 5674 112 5675
spec 5658 127 5676
spec 5639 5 5677
spec 5617 1 5678
imp 3274 89
= 7 591
imp 5681 89
all 5682
imp 5683 89
imp 5680 5684
spec 631 267 1894
spec 5685 51 5686
mp 5568 5687 1894
mp 1549 5679 5688
mp 1550 5689 1894
imp 3844 4549
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 4557
imp 5696 89
imp 5697 89
imp 3830 5698
imp 5699 89
imp 5700 89
imp 3829 5701
imp 5702 89
imp 5703 5598
imp 4599 5619
all 5705
imp 2326 1086
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 1096 2338
imp 2088 5712
imp 5713 89
imp 5711 5714
imp 5715 89
imp 5716 89
imp 1054 5717
imp 5718 89
imp 5719 89
imp 2311 5720
imp 5721 89
imp 5722 5641
all 5723
all 5724
spec 1451 267 1894
spec 5725 127 5726
spec 5706 5 5727
spec 5704 1 5728
mp 1606 5729 1894
mp 5596 5690 5730
imp 5703 4556
imp 4599 4393
all 5733
imp 5722 5713
all 5735
all 5736
spec 1456 267 1894
spec 5737 127 5738
spec 5734 5 5739
spec 5732 1 5740
mp 1606 5741 1894
mp 1549 5742 5688
mp 1550 5743 1894
mp 1595 5731 5744
mp 5592 1894 1894
intro 5746
intro 5747
mp 5595 5745 5748
intro 5749
dne 5750
imp 4565 5604
imp 2579 5623
all 5753
imp 4599 5754
all 5755
imp 2326 569
all 5757
imp 5722 5758
all 5759
all 5760
spec 1463 267 1894
spec 5761 127 5762
spec 5756 112 5763
spec 5752 17 5764
mp 1567 5765 1894
mp 5591 5751 5766
mp 1432 5585 5767
imp 1583 5589
all 5769
imp 5770 5572
imp 5572 5770
imp 5772 89
imp 5771 5773
imp 1538 1539
all 5775
imp 2637 4548
all 5777
imp 3844 5602
all 5779
= 113 267
imp 5781 89
all 5782
imp 5783 89
imp 5780 5784
imp 5784 5780
imp 5786 89
imp 5785 5787
imp 5788 89
imp 3665 5789
imp 5778 5790
imp 1945 5791
imp 1944 5792
imp 4986 5623
all 5794
imp 5795 1432
imp 1432 5795
imp 5797 89
imp 5796 5798
imp 5799 89
imp 2224 5800
imp 5619 5801
imp 2563 5802
imp 2016 5803
all 5804
imp 5015 569
all 5806
= 1119 17
imp 5808 89
all 5809
imp 5810 89
imp 5807 5811
imp 5811 5807
imp 5813 89
imp 5812 5814
imp 5815 89
imp 2338 5816
imp 5641 5817
imp 1096 5818
imp 2088 5819
all 5820
all 5821
spec 5674 5 5675
spec 5822 127 5823
spec 5805 112 5824
spec 5793 17 5825
mp 1549 5826 5688
mp 1550 5827 1894
imp 4565 5778
spec 5706 112 5727
spec 5829 17 5830
mp 1567 5831 1894
mp 5776 5828 5832
imp 4565 4556
spec 5734 112 5739
spec 5834 17 5835
mp 1567 5836 1894
mp 1549 5837 5688
mp 1550 5838 1894
mp 1556 5833 5839
mp 5771 1894 1894
intro 5841
intro 5842
mp 5774 5840 5843
intro 5844
dne 5845
imp 5703 5780
spec 5756 5 5763
spec 5847 1 5848
mp 1606 5849 1894
mp 5770 5846 5850
mp 5572 5768 5851
mp 1607 1894 5852
intro 5853
imp 1583 1473
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 1483 1595
imp 1549 5860
imp 5861 89
imp 5859 5862
imp 5863 89
imp 5864 89
imp 1471 5865
imp 5866 89
imp 5867 89
imp 1568 5868
imp 5869 89
imp 1470 1053
imp 3844 1473
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 1483 3665
imp 1944 5877
imp 5878 89
imp 5876 5879
imp 5880 89
imp 5881 89
imp 5871 5882
imp 5883 89
imp 5884 89
imp 3829 5885
imp 5886 89
imp 5887 1053
imp 2579 1473
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 1483 2224
imp 2016 5894
imp 5895 89
imp 5893 5896
imp 5897 89
imp 5898 89
imp 1471 5899
imp 5900 89
imp 5901 89
imp 2564 5902
imp 5903 89
imp 5904 1051
all 5905
spec 1498 267 1894
spec 5906 5 5907
spec 5888 1 5908
imp 191 1053
= 1178 5
imp 5911 89
imp 3844 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 192 1951
imp 1944 5918
imp 5919 89
imp 5917 5920
imp 5921 89
imp 5922 89
imp 5910 5923
imp 5924 89
imp 5925 89
imp 3829 5926
imp 5927 89
subst 5928 127 0 1894 1894
mp 5870 5909 5929
subst 1760 5 0 5930 3919
imp 1470 1125
imp 1538 3155
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 1483 1556
imp 1549 5938
imp 5939 89
imp 5937 5940
imp 5941 89
imp 5942 89
imp 5932 5943
imp 5944 89
imp 5945 89
imp 1505 5946
imp 5947 89
imp 1470 1506
imp 2637 1473
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 5879
imp 5955 89
imp 5956 89
imp 5949 5957
imp 5958 89
imp 5959 89
imp 4328 5960
imp 5961 89
imp 5962 1506
spec 5906 112 5907
spec 5963 17 5964
imp 191 1506
= 1691 5
imp 5967 89
imp 2637 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 192 3991
imp 1944 5974
imp 5975 89
imp 5973 5976
imp 5977 89
imp 5978 89
imp 5966 5979
imp 5980 89
imp 5981 89
imp 4328 5982
imp 5983 89
subst 5984 127 0 1894 1894
mp 5948 5965 5985
subst 5581 0 5 5931 5986
mp 1607 1894 5987
intro 5988
mp 1550 5854 5989
intro 5990
dne 5991
mp 1607 1894 5992
intro 5993
imp 5703 3829
imp 4599 2564
all 5996
imp 5722 2311
all 5998
all 5999
spec 1117 267 1894
spec 6000 127 6001
spec 5997 5 6002
spec 5995 1 6003
mp 1606 6004 1894
mp 1504 6005 1894
subst 1760 5 0 6006 3919
imp 4565 4328
spec 5997 112 6002
spec 6008 17 6009
mp 1567 6010 1894
mp 1504 6011 1894
subst 5581 0 5 6007 6012
mp 1607 1894 6013
intro 6014
mp 5568 5994 6015
intro 6016
dne 6017
intro 6018
intro 6019
gen 6020
gen 6021
gen 6022
gen 6023
gen 6024
gen 6025
mp 1615 5567 6026
intro 6027
mp 1470 1894 3052
intro 6029
mp 1486 1894 1894
intro 6031
intro 6032
mp 1488 1894 6033
intro 6034
dne 6035
mp 1486 6030 6036
intro 6037
mp 1478 1894 1894
intro 6039
intro 6040
mp 1488 1894 6041
intro 6042
dne 6043
mp 1478 6038 6044
intro 6045
mp 1489 1894 1894
intro 6047
intro 6048
mp 1491 1894 6049
intro 6050
dne 6051
mp 1489 6046 6052
intro 6053
mp 1471 1894 1894
intro 6055
intro 6056
mp 1491 1894 6057
intro 6058
dne 6059
mp 1471 6054 6060
intro 6061
mp 1492 1894 1894
intro 6063
intro 6064
mp 1494 1894 6065
intro 6066
dne 6067
mp 1492 6062 6068
intro 6069
mp 1469 1894 1894
intro 6071
intro 6072
mp 1494 1894 6073
intro 6074
dne 6075
mp 1469 6070 6076
intro 6077
mp 1495 6078 1894
intro 6079
gen 6080
gen 6081
gen 6082
mp 1499 6028 6083
intro 6084
spec 567 5 1894
imp 1177 1179
imp 1567 6087
imp 2637 1935
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 1954
imp 6094 89
imp 6095 89
imp 4329 6096
imp 6097 89
imp 6098 89
imp 4328 6099
imp 6100 89
imp 1538 1584
imp 6101 6102
all 6103
imp 3876 3225
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 3233
imp 6110 89
imp 6111 89
imp 4568 6112
imp 6113 89
imp 6114 89
imp 3862 6115
imp 6116 89
imp 3655 4548
imp 6117 6118
all 6119
all 6120
imp 2681 1180
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 1190 2095
imp 2088 6127
imp 6128 89
imp 6126 6129
imp 6130 89
imp 6131 89
imp 1126 6132
imp 6133 89
imp 6134 89
imp 2666 6135
imp 6136 89
imp 2579 1085
imp 6137 6138
all 6139
all 6140
all 6141
spec 1250 127 1894
spec 6142 112 6143
spec 6121 17 6144
spec 6104 5 6145
spec 6088 1 6146
mp 1207 6147 1894
mp 1084 6148 1894
mp 1085 6086 6149
intro 6150
intro 6151
gen 6152
intro 6153
gen 6154
gen 6155
gen 6156
gen 6157
mp 1464 6085 6158
intro 6159
mp 1095 1894 1894
mp 1096 6161 1894
intro 6162
mp 1104 1894 1894
intro 6164
intro 6165
mp 1106 1894 6166
intro 6167
dne 6168
mp 1104 6163 6169
intro 6170
mp 1091 1894 1894
intro 6172
intro 6173
mp 1106 1894 6174
intro 6175
dne 6176
mp 1091 6171 6177
intro 6178
mp 1107 1894 1894
intro 6180
intro 6181
mp 1109 1894 6182
intro 6183
dne 6184
mp 1107 6179 6185
intro 6186
mp 1054 1894 1894
intro 6188
intro 6189
mp 1109 1894 6190
intro 6191
dne 6192
mp 1054 6187 6193
intro 6194
mp 1110 1894 1894
intro 6196
intro 6197
mp 1112 1894 6198
intro 6199
dne 6200
mp 1110 6195 6201
intro 6202
mp 1052 1894 1894
intro 6204
intro 6205
mp 1112 1894 6206
intro 6207
dne 6208
mp 1052 6203 6209
intro 6210
mp 1113 6211 1894
intro 6212
intro 6213
intro 6214
gen 6215
gen 6216
gen 6217
gen 6218
mp 1457 6160 6219
intro 6220
intro 6149
gen 6222
intro 6223
gen 6224
gen 6225
gen 6226
gen 6227
mp 1452 6221 6228
intro 6229
imp 1384 89
all 6231
imp 1640 89
all 6233
imp 6234 89
spec 907 127 1894
spec 6235 5 6236
imp 2606 1524
all 6238
all 6239
imp 6240 2626
imp 6241 89
imp 6242 89
imp 247 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
spec 4755 127 4756
= 4280 127
* 17 591
* 6256 1
= 6257 267
imp 6258 89
all 6259
imp 6260 89
= 6257 4958
imp 6262 89
all 6263
imp 6264 89
* 112 762
* 6266 1
= 6267 148
imp 6268 89
all 6269
imp 6270 89
imp 6271 2223
imp 1096 6272
* 146 1
* 127 5
= 6274 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 1255
imp 1190 6280
all 6281
spec 1369 5 1894
spec 6282 584 6283
spec 6273 17 6284
= 267 1
spec 49 17 1894
subst 3154 0 5 3920 6287
subst 4959 4280 127 1894 5513
subst 6286 4280 0 6288 6289
mp 1506 1894 6290
intro 6291
mp 3134 6285 6292
= 6267 5
imp 6294 89
all 6295
imp 6296 89
subst 6297 127 4280 6289 1894
mp 6265 6293 6298
mp 3164 1894 6299
intro 6300
= 6257 5
imp 6302 89
all 6303
imp 6304 89
= 6267 17
imp 6306 89
all 6307
imp 6308 89
imp 1255 6297
imp 6309 6310
* 127 795
* 6312 1
= 6313 17
imp 6314 89
all 6315
imp 6316 89
= 6313 5
imp 6318 89
all 6319
imp 6320 89
imp 1255 6321
imp 6317 6322
all 6323
spec 1263 909 1894
spec 6324 1 6325
spec 6311 127 6326
= 169 2610
imp 6328 89
all 6329
imp 6330 89
imp 6331 1524
all 6332
all 6333
s 6312
+ 6335 1
s 861
* 6337 5
s 6338
= 6336 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 6312
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
imp 6352 89
imp 6334 6353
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
= 634 584
imp 6365 89
all 6366
imp 6367 89
= 3310 591
imp 6369 89
all 6370
imp 6371 89
= 169 4357
imp 6373 89
all 6374
imp 6375 89
imp 6376 1919
all 6377
all 6378
* 267 1131
s 6380
+ 6381 1
s 1399
* 6383 5
s 6384
= 6382 6385
imp 6386 89
all 6387
imp 6388 89
* 1 6385
+ 6390 6380
= 17 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
imp 6398 89
imp 6379 6399
imp 6400 89
imp 6401 89
imp 247 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 4353 1919
all 6411
all 6412
imp 6413 4373
imp 6414 89
imp 6415 89
imp 247 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 6297
imp 6410 6425
imp 6372 6426
= 2537 762
imp 6428 89
all 6429
imp 6430 89
= 169 4794
imp 6432 89
all 6433
imp 6434 89
imp 6435 1990
all 6436
all 6437
s 2610
* 6439 5
s 6440
= 634 6441
imp 6442 89
all 6443
imp 6444 89
* 1 6441
+ 6446 127
= 17 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6445 6452
imp 6453 89
imp 6454 89
imp 6438 6455
imp 6456 89
imp 6457 89
imp 247 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 4790 1990
all 6467
all 6468
imp 6469 4810
imp 6470 89
imp 6471 89
imp 247 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 1255
imp 6466 6481
imp 6431 6482
all 6483
+ 1399 1
= 6485 112
imp 6486 89
all 6487
imp 6488 89
= 169 5203
imp 6490 89
all 6491
imp 6492 89
imp 6493 2062
all 6494
all 6495
s 4357
* 6497 5
s 6498
= 634 6499
imp 6500 89
all 6501
imp 6502 89
* 1 6499
+ 6504 127
= 17 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6503 6510
imp 6511 89
imp 6512 89
imp 6496 6513
imp 6514 89
imp 6515 89
imp 247 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 2326 1255
imp 6524 6525
imp 6489 6526
all 6527
all 6528
imp 4847 1341
imp 6530 89
imp 6531 89
imp 247 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 2440 1255
imp 6540 6541
imp 132 6542
all 6543
all 6544
all 6545
spec 1359 584 1894
spec 6546 371 6547
spec 6529 267 6548
spec 6484 909 6549
spec 6427 1 6550
= 1500 127
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
spec 5685 112 5686
mp 6556 6557 1894
mp 6368 6551 6558
imp 1130 1524
all 6560
all 6561
imp 6562 1341
imp 6563 89
imp 6564 89
imp 247 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 1395 1919
all 6574
all 6575
imp 6576 1415
imp 6577 89
imp 6578 89
imp 247 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
* 112 1131
s 6588
+ 6589 1
= 6590 6385
imp 6591 89
all 6592
imp 6593 89
+ 6390 6588
= 17 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6594 6600
imp 6601 89
imp 6602 89
imp 6379 6603
imp 6604 89
imp 6605 89
imp 247 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6587 6614
imp 865 1990
all 6616
all 6617
* 112 1508
s 6619
+ 6620 1
= 6621 874
imp 6622 89
all 6623
imp 6624 89
+ 879 6619
= 17 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 89
imp 6618 6634
imp 6635 89
imp 6636 89
imp 247 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 2004 6645
all 6646
spec 902 584 1894
spec 6647 112 6648
spec 6615 5 6649
mp 6573 6650 1894
mp 6364 6559 6651
mp 6251 6652 1894
mp 6305 6327 6653
imp 6424 5589
spec 6655 1 1894
mp 6251 6656 1894
mp 440 6654 6657
mp 6261 6301 6658
intro 6659
imp 6587 1539
spec 6661 5 1894
mp 6573 6662 1894
mp 6255 6660 6663
mp 89 1894 6664
intro 6665
gen 6666
mp 6253 6254 6667
intro 6668
dne 6669
mp 89 1894 6670
intro 6671
gen 6672
mp 6232 6237 6673
intro 6674
dne 6675
intro 6676
dne 6677
intro 6678
mp 1433 1894 6679
imp 6562 1166
imp 6681 89
imp 6682 89
imp 247 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
spec 4755 17 4756
= 70 267
imp 6695 89
all 6696
imp 6697 89
imp 1255 1101
imp 1824 6699
all 6700
spec 1263 5 1894
spec 6701 1 6702
spec 1261 127 6703
imp 6240 3350
imp 6705 89
imp 6706 89
imp 247 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
= 1895 267
imp 6716 89
all 6717
imp 6718 89
= 3310 4359
imp 6720 89
all 6721
imp 6722 89
+ 4364 267
= 17 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6723 6729
imp 6730 89
imp 6731 89
imp 6413 6732
imp 6733 89
imp 6734 89
imp 247 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6587 1259
imp 6743 6744
imp 6719 6745
= 1965 584
imp 6747 89
all 6748
imp 6749 89
= 634 4796
imp 6751 89
all 6752
imp 6753 89
+ 4801 127
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 89
imp 6469 6763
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
imp 2606 1990
all 6775
all 6776
imp 6777 2626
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
imp 6788 1255
imp 6774 6789
imp 6750 6790
all 6791
= 2038 112
imp 6793 89
all 6794
imp 6795 89
imp 5199 2062
all 6797
all 6798
= 634 5205
imp 6800 89
all 6801
imp 6802 89
+ 5210 127
= 17 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6803 6809
imp 6810 89
imp 6811 89
imp 6799 6812
imp 6813 89
imp 6814 89
imp 247 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 6525
imp 6796 6824
all 6825
all 6826
spec 6546 267 6547
spec 6827 112 6828
spec 6792 5 6829
spec 6746 1 6830
mp 6555 6831 1894
mp 6715 6832 1894
mp 6691 6833 1894
mp 1255 6704 6834
spec 438 17 1894
spec 6661 1 1894
mp 6691 6837 1894
mp 1179 6836 6838
intro 6839
mp 440 6835 6840
mp 6698 1894 6841
intro 6842
gen 6843
mp 6693 6694 6844
intro 6845
dne 6846
intro 6847
gen 6848
intro 6849
mp 1434 6680 6850
intro 6851
intro 6852
intro 6853
intro 6854
intro 6855
gen 6856
gen 6857
gen 6858
gen 6859
gen 6860
mp 1446 6230 6861
intro 6862
spec 328 1 1894
= 127 193
imp 6865 89
all 6866
spec 198 112 1894
mp 1190 6868 1894
= 148 17
* 148 193
= 6871 220
* 146 193
= 6873 4933
= 146 112
imp 6874 6875
* 1287 193
= 6877 221
= 1287 5
imp 6878 6879
all 6880
spec 229 148 1894
spec 6881 17 6882
spec 6876 1 6883
= 6274 326
* 146 267
= 6886 1
* 4145 5
* 267 127
* 6889 17
= 6890 1
spec 5540 17 5541
subst 6891 146 3202 6892 1894
* 5 4112
= 1 6890
* 4112 5
* 127 267
* 6897 17
= 6898 1
* 112 4284
* 127 4948
= 6901 1
* 4290 127
* 3202 1
* 17 1097
= 6904 6905
spec 4313 112 4314
spec 6906 127 6907
* 148 127
= 6886 3283
= 1097 1691
spec 66 112 1894
spec 6911 5 6912
refl 6909
law 6914
subst 6910 148 4290 6913 6915
= 1 6886
* 127 70
= 6274 6918
* 267 5
* 6920 1
* 267 59
= 6921 6922
all 6923
spec 86 112 1894
spec 6924 5 6925
spec 6919 127 6926
subst 6917 6909 6900 6927 6915
subst 6902 6909 6903 6916 6928
subst 6902 6903 6894 6908 6929
* 112 6275
* 127 4946
= 6932 1097
refl 6931
law 6934
subst 6933 6275 4284 5542 6935
* 6897 1
* 127 1191
= 6937 6938
spec 6924 127 6925
spec 6939 5 6940
subst 6899 6931 6900 6936 6941
subst 6899 6900 6894 6930 6942
= 6890 1178
spec 5540 112 5541
refl 6888
law 6946
subst 6944 4145 4112 6945 6947
subst 6891 6896 6894 6943 6948
subst 6895 6888 6894 6949 6947
subst 6887 6903 6894 6908 6916
subst 6887 6894 6888 6950 6951
subst 6887 6888 3202 6893 6952
subst 6885 127 193 1894 6953
mp 6872 6884 6954
mp 6870 1894 6955
intro 6956
gen 6957
mp 6867 6869 6958
intro 6959
dne 6960
mp 1252 6864 6961
intro 6962
mp 330 1894 6963
intro 6964
gen 6965
mp 1364 1894 6966
intro 6967
dne 6968
intro 6969
intro 6970
gen 6971
gen 6972
gen 6973
mp 1370 6863 6974
intro 6975
spec 4755 1 4756
= 1097 112
imp 6978 89
all 6979
imp 6980 89
= 3310 1401
imp 6982 89
all 6983
imp 6984 89
+ 1406 267
= 17 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6985 6991
imp 6992 89
imp 6993 89
imp 1527 6994
imp 6995 89
imp 6996 89
imp 247 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
* 584 112
s 7006
+ 7007 1
= 7008 1401
imp 7009 89
all 7010
imp 7011 89
+ 1406 7006
= 17 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7012 7018
imp 7019 89
imp 7020 89
imp 1527 7021
imp 7022 89
imp 7023 89
imp 247 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
* 591 127
s 7033
+ 7034 1
= 7035 2612
imp 7036 89
all 7037
imp 7038 89
+ 2617 7033
= 17 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7039 7045
imp 7046 89
imp 7047 89
imp 2609 7048
imp 7049 89
imp 7050 89
imp 247 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
= 6275 1
imp 2637 7060
imp 7059 7061
= 634 4359
imp 7063 89
all 7064
imp 7065 89
+ 4364 127
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
imp 7074 89
imp 4356 7075
imp 7076 89
imp 7077 89
imp 247 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 4384 104
imp 7086 7087
all 7088
imp 2315 1227
imp 7090 89
imp 7091 89
imp 247 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 2326 104
imp 7100 7101
all 7102
all 7103
spec 1243 584 1894
spec 7104 127 7105
spec 7089 326 7106
spec 7062 17 7107
imp 583 1919
all 7109
all 7110
= 7035 1865
imp 7112 89
all 7113
imp 7114 89
+ 1870 7033
= 17 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
imp 7123 89
imp 7111 7124
imp 7125 89
imp 7126 89
imp 247 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
+ 1508 591
= 169 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 1919
all 7141
all 7142
* 591 112
s 7144
+ 7145 1
+ 795 267
s 7147
* 7148 5
s 7149
= 7146 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 7144
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 89
imp 7143 7164
imp 7165 89
imp 7166 89
imp 247 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 3655 7175
imp 4216 1990
all 7177
all 7178
* 762 112
s 7180
+ 7181 1
= 7182 4223
imp 7183 89
all 7184
imp 7185 89
+ 4228 7180
= 17 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
imp 7194 89
imp 7179 7195
imp 7196 89
imp 7197 89
imp 247 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 2004 7206
all 7207
= 2537 2612
imp 7209 89
all 7210
imp 7211 89
+ 2617 584
= 17 7213
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
imp 7212 7218
imp 7219 89
imp 7220 89
imp 6240 7221
imp 7222 89
imp 7223 89
imp 247 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
+ 1974 584
= 169 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 2062
all 7238
all 7239
+ 1508 127
s 7241
* 7242 5
s 7243
= 1289 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 1287
= 17 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
imp 7257 89
imp 7240 7258
imp 7259 89
imp 7260 89
imp 247 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 2076 7269
all 7270
all 7271
imp 6424 7272
spec 4271 267 4272
spec 7273 112 7274
mp 7232 7275 1894
spec 7208 5 7276
spec 7176 1 7277
mp 1640 7278 1894
subst 7135 547 127 1894 7279
mp 7032 7108 7280
mp 7005 7281 1894
= 326 326
= 1097 6275
imp 7284 89
spec 7285 1 1894
refl 326
law 7287
mp 7283 7286 7288
intro 7289
subst 1390 326 17 7282 7290
mp 6981 1894 7291
intro 7292
gen 7293
mp 6234 6977 7294
intro 7295
dne 7296
mp 330 1894 7297
intro 7298
gen 7299
mp 131 1894 7300
intro 7301
dne 7302
intro 7303
intro 7304
intro 7305
gen 7306
gen 7307
gen 7308
gen 7309
gen 7310
mp 1360 6976 7311
intro 7312
imp 865 1070
all 7314
all 7315
imp 7316 968
imp 7317 89
imp 7318 89
imp 247 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
+ 762 861
= 169 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 1070
all 7333
all 7334
+ 584 633
s 7336
* 7337 5
s 7338
= 1289 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 1287
= 17 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 7352 89
imp 7335 7353
imp 7354 89
imp 7355 89
imp 247 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7327 7364
all 7365
imp 1320 7366
all 7367
imp 251 999
all 7369
all 7370
imp 7371 940
imp 7372 89
imp 7373 89
imp 247 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
+ 591 0
= 169 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 999
all 7388
all 7389
+ 267 0
s 7391
* 7392 5
s 7393
= 4147 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 4145
= 17 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
imp 7407 89
imp 7390 7408
imp 7409 89
imp 7410 89
imp 247 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7382 7419
all 7420
ind 1320
+ 762 0
= 169 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 1070
all 7428
all 7429
+ 584 0
s 7431
* 7432 5
s 7433
= 737 7434
imp 7435 89
all 7436
imp 7437 89
* 1 7434
+ 7439 112
= 17 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7438 7445
imp 7446 89
imp 7447 89
imp 7430 7448
imp 7449 89
imp 7450 89
imp 247 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
= 1 69
= 70 17
imp 251 1070
all 7462
all 7463
imp 7464 940
imp 7465 89
imp 7466 89
imp 247 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 952
spec 954 112 1894
spec 7476 1 7477
mp 7382 7478 1894
subst 1667 1 51 7479 3152
spec 53 5 1894
subst 7461 51 1 7480 7481
refl 59
law 7483
subst 7460 59 5 7482 7484
imp 3906 5143
imp 7486 89
imp 7487 89
imp 247 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
+ 17 0
+ 112 0
= 1 7498
add0 17
law 7500
refl 7497
law 7502
subst 7499 7497 17 7501 7503
subst 7496 17 7497 7504 1894
subst 7459 5 59 7485 7505
intro 7506
gen 7507
mp 7421 7422 7508
= 5 3283
imp 7510 89
imp 1384 7511
imp 7512 89
imp 7513 89
all 7514
= 169 1399
imp 7516 89
all 7517
imp 7518 89
imp 7519 1147
all 7520
all 7521
s 635
* 7523 5
s 7524
= 737 7525
imp 7526 89
all 7527
imp 7528 89
* 1 7525
+ 7530 112
= 17 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7529 7536
imp 7537 89
imp 7538 89
imp 7522 7539
imp 7540 89
imp 7541 89
imp 247 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
= 5 2638
imp 7551 89
imp 6691 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7550 7557
imp 865 1524
all 7559
all 7560
imp 7561 968
imp 7562 89
imp 7563 89
imp 247 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
= 5 2707
imp 7573 89
imp 3655 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7572 7579
all 7580
spec 1040 127 1894
spec 7581 5 7582
spec 7558 1 7583
mp 7327 7584 1894
+ 795 1399
= 169 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 1147
all 7591
all 7592
* 584 127
s 7594
+ 7595 1
+ 591 635
s 7597
* 7598 5
s 7599
= 7596 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 7594
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
imp 7613 89
imp 7593 7614
imp 7615 89
imp 7616 89
imp 247 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
+ 1131 2610
= 169 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 1524
all 7631
all 7632
s 7328
* 7634 5
s 7635
= 737 7636
imp 7637 89
all 7638
imp 7639 89
* 1 7636
+ 7641 112
= 17 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7640 7647
imp 7648 89
imp 7649 89
imp 7633 7650
imp 7651 89
imp 7652 89
imp 247 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
* 326 267
* 6275 584
= 7663 1
* 112 3283
* 127 909
= 7666 1097
subst 1760 5 3283 1894 3919
refl 7665
law 7669
subst 7667 3283 5 7668 7670
* 1 869
= 1 7666
= 7666 1
* 1030 267
* 4284 1
* 5 1097
= 7676 7677
spec 85 112 4297
spec 7678 267 7679
= 7663 2638
spec 6911 1 6912
refl 7662
law 7683
subst 7681 326 1030 7682 7684
= 1 7663
* 6275 1
* 127 59
= 7687 7688
spec 6924 1 6925
spec 7689 267 7690
subst 7686 7662 7665 7691 7684
subst 7674 7662 7675 7685 7692
subst 7674 7675 7672 7680 7693
subst 7673 7665 7672 7694 7670
subst 7664 7675 7672 7680 7685
subst 7664 7672 7665 7695 7696
subst 7664 7665 148 7671 7697
imp 583 1524
all 7699
all 7700
* 7033 795
s 7702
+ 7703 1
= 7704 1865
imp 7705 89
all 7706
imp 7707 89
+ 1870 7702
= 17 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
imp 7716 89
imp 7701 7717
imp 7718 89
imp 7719 89
imp 247 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
s 133
+ 127 168
+ 267 112
s 7731
= 7732 1
+ 17 127
+ 51 7734
+ 267 371
= 1 7736
= 7736 1
+ 51 17
+ 127 7739
+ 51 112
+ 267 7741
= 7742 1
+ 51 133
+ 51 7731
= 7745 304
+ 1 267
= 1119 7747
spec 15 127 1894
spec 7748 17 7749
refl 7744
law 7751
subst 7746 133 7734 7750 7752
+ 267 304
+ 51 1119
= 7754 7755
+ 584 8
+ 5 1500
= 7757 7758
all 7759
spec 34 127 1894
spec 7760 51 7761
spec 7756 17 7762
subst 7743 7744 7735 7753 7763
= 7736 1119
= 371 1
+ 17 51
+ 1 112
= 113 7768
spec 15 17 1894
spec 7769 51 7770
+ 112 51
= 1 7772
= 7772 1
s 7497
s 7498
= 7776 193
refl 7775
law 7778
subst 7777 7497 17 7501 7779
addS 17 0
law 7781
subst 7774 7775 168 7780 7782
refl 7767
law 7784
subst 7773 7767 168 7783 7785
subst 7766 7767 7739 7771 7786
refl 7730
law 7788
subst 7765 168 7739 7787 7789
subst 7738 7740 7735 7764 7790
subst 7737 7730 7735 7791 7789
+ 7734 51
+ 112 267
+ 7794 51
= 7795 1
+ 51 127
+ 17 7797
+ 112 304
+ 51 113
= 7799 7800
+ 127 8
+ 5 128
= 7802 7803
all 7804
spec 34 17 1894
spec 7805 51 7806
spec 7801 127 7807
+ 127 51
+ 17 7809
+ 267 51
+ 112 7811
= 7812 113
spec 7748 51 7749
refl 7810
law 7815
subst 7813 7809 7797 7814 7816
+ 7794 1
+ 112 1119
= 7818 7819
+ 127 5
+ 7821 1
= 7822 7802
all 7823
spec 23 17 1894
spec 7824 127 7825
spec 7820 51 7826
subst 7796 7810 7798 7817 7827
subst 7796 7798 7735 7808 7828
s 7734
= 1 7795
+ 7734 0
s 7832
+ 7794 0
s 7834
= 7835 193
add0 7734
law 7837
refl 7833
law 7839
subst 7836 7832 7734 7838 7840
addS 7734 0
law 7842
subst 7796 7833 7830 7841 7843
refl 7793
law 7845
subst 7831 7793 7830 7844 7846
= 7732 193
refl 7729
law 7849
subst 7848 133 7734 7750 7850
subst 7733 7830 7793 7847 7851
subst 7733 7793 7735 7829 7852
subst 7733 7735 7730 7792 7853
imp 1698 1147
all 7855
all 7856
= 7008 1705
imp 7858 89
all 7859
imp 7860 89
+ 1710 7006
= 17 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
imp 7869 89
imp 7857 7870
imp 7871 89
imp 7872 89
imp 247 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 3946 1524
all 7882
all 7883
imp 7884 3966
imp 7885 89
imp 7886 89
imp 247 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
s 3942
= 169 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 1524
all 7901
all 7902
* 112 795
s 7904
+ 7905 1
s 3950
* 7907 5
s 7908
= 7906 7909
imp 7910 89
all 7911
imp 7912 89
* 1 7909
+ 7914 7904
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
imp 7922 89
imp 7903 7923
imp 7924 89
imp 7925 89
imp 247 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7895 7934
imp 865 1919
all 7936
all 7937
= 6590 874
imp 7939 89
all 7940
imp 7941 89
+ 879 6588
= 17 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7942 7948
imp 7949 89
imp 7950 89
imp 7938 7951
imp 7952 89
imp 7953 89
imp 247 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 1933 7962
all 7963
spec 902 267 1894
spec 7964 133 7965
spec 7935 326 7966
= 7146 3952
imp 7968 89
all 7969
imp 7970 89
+ 3957 7144
= 17 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7971 7977
imp 7978 89
imp 7979 89
imp 7884 7980
imp 7981 89
imp 7982 89
imp 247 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 6691 7991
spec 7992 1 1894
mp 1384 7993 1894
mp 7881 7967 7994
subst 7728 7729 7730 7854 7995
subst 7661 7662 148 7698 7996
intro 7997
mp 7510 1894 1894
intro 7999
intro 8000
mp 7512 1894 8001
intro 8002
dne 8003
mp 7510 7998 8004
intro 8005
mp 1384 1894 1894
intro 8007
intro 8008
mp 7512 1894 8009
intro 8010
dne 8011
mp 1384 8006 8012
intro 8013
mp 7513 8014 1894
mp 7625 1894 8015
intro 8016
gen 8017
mp 7515 7585 8018
intro 8019
dne 8020
intro 8021
gen 8022
intro 8023
gen 8024
mp 7368 7509 8025
intro 8026
gen 8027
gen 8028
gen 8029
mp 1325 7313 8030
intro 8031
= 1191 112
imp 8033 89
all 8034
imp 8035 89
= 7688 17
spec 8034 59 1894
* 267 69
= 8039 1
* 4946 5
= 8041 1
= 8041 64
refl 7687
law 8044
subst 8043 6275 112 1894 8045
subst 8042 326 17 1894 8046
= 1 8041
* 4946 1
* 267 70
= 8049 8050
* 584 5
* 8052 1
* 584 59
= 8053 8054
all 8055
spec 86 127 1894
spec 8056 5 8057
spec 8051 1 8058
subst 8048 7687 7688 8059 8045
subst 8040 7687 17 8047 8060
mp 8037 8038 8061
intro 8062
mp 8036 1894 8063
intro 8064
gen 8065
mp 329 1894 8066
intro 8067
dne 8068
mp 1824 1894 8069
intro 8070
gen 8071
mp 329 1894 8072
intro 8073
dne 8074
intro 8075
intro 8076
gen 8077
gen 8078
gen 8079
mp 1264 8032 8080
intro 8081
imp 1150 1341
imp 8083 89
imp 8084 89
imp 247 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
= 634 1401
imp 8094 89
all 8095
imp 8096 89
+ 1406 127
= 17 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8097 8103
imp 8104 89
imp 8105 89
imp 1527 8106
imp 8107 89
imp 8108 89
imp 247 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 1538 104
imp 8117 8118
spec 3364 1 3381
spec 8119 5 8120
mp 1177 8121 1894
mp 8093 8122 1894
subst 1539 1 5 8123 1894
intro 8124
mp 1179 1894 1894
intro 8126
intro 8127
mp 1181 1894 8128
intro 8129
dne 8130
mp 1179 8125 8131
intro 8132
mp 1177 1894 1894
intro 8134
intro 8135
mp 1181 1894 8136
intro 8137
dne 8138
mp 1177 8133 8139
intro 8140
mp 1182 8141 1894
mp 6255 1894 8142
intro 8143
gen 8144
mp 1184 1894 8145
intro 8146
dne 8147
intro 8148
mp 1198 1894 1894
intro 8150
intro 8151
mp 1200 1894 8152
intro 8153
dne 8154
mp 1198 8149 8155
intro 8156
mp 1185 1894 1894
intro 8158
intro 8159
mp 1200 1894 8160
intro 8161
dne 8162
mp 1185 8157 8163
intro 8164
mp 1201 1894 1894
intro 8166
intro 8167
mp 1203 1894 8168
intro 8169
dne 8170
mp 1201 8165 8171
intro 8172
mp 1126 1894 1894
intro 8174
intro 8175
mp 1203 1894 8176
intro 8177
dne 8178
mp 1126 8173 8179
intro 8180
mp 1204 1894 1894
intro 8182
intro 8183
mp 1206 1894 8184
intro 8185
dne 8186
mp 1204 8181 8187
intro 8188
mp 1124 1894 1894
intro 8190
intro 8191
mp 1206 1894 8192
intro 8193
dne 8194
mp 1124 8189 8195
intro 8196
mp 1207 8197 1894
intro 8198
intro 8199
gen 8200
gen 8201
gen 8202
gen 8203
gen 8204
mp 1251 8082 8205
intro 8206
imp 7519 999
all 8208
all 8209
= 634 7525
imp 8211 89
all 8212
imp 8213 89
+ 7530 127
= 17 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 8222 89
imp 8210 8223
imp 8224 89
imp 8225 89
imp 247 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8210 7539
imp 8235 89
imp 8236 89
imp 247 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 104
imp 8234 8246
all 8247
all 8248
imp 1242 8249
all 8250
imp 251 845
all 8252
all 8253
= 634 234
imp 8255 89
all 8256
imp 8257 89
+ 239 127
= 17 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 89
imp 8254 8267
imp 8268 89
imp 8269 89
imp 247 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8254 940
imp 8279 89
imp 8280 89
imp 247 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 104
imp 8278 8290
all 8291
all 8292
ind 1242
imp 7382 952
spec 954 17 1894
spec 8295 1 8296
mp 8289 8297 1894
subst 1667 1 51 8298 3152
spec 8295 5 8296
mp 8278 8300 1894
subst 1616 51 1 8299 8301
intro 8302
intro 8303
gen 8304
gen 8305
mp 8293 8294 8306
imp 1328 1166
imp 8308 89
imp 8309 89
imp 247 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
= 17 1691
imp 8319 89
imp 8318 8320
imp 8321 89
imp 8322 89
all 8323
imp 6331 1070
all 8325
all 8326
= 737 6339
imp 8328 89
all 8329
imp 8330 89
+ 6344 112
= 17 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8331 8337
imp 8338 89
imp 8339 89
imp 8327 8340
imp 8341 89
imp 8342 89
imp 247 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 1426 7511
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8351 8356
imp 865 1147
all 8358
all 8359
imp 8360 968
imp 8361 89
imp 8362 89
imp 247 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 1583 7552
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8371 8376
all 8377
spec 1040 112 1894
spec 8378 17 8379
spec 8357 5 8380
mp 8234 8381 1894
= 17 3283
imp 8383 89
imp 1426 8384
imp 8385 89
imp 8386 89
all 8387
= 634 6339
imp 8389 89
all 8390
imp 8391 89
+ 6344 127
= 17 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8392 8398
imp 8399 89
imp 8400 89
imp 8327 8401
imp 8402 89
imp 8403 89
imp 247 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 6376 1147
all 8413
all 8414
= 737 6385
imp 8416 89
all 8417
imp 8418 89
+ 6390 112
= 17 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8419 8425
imp 8426 89
imp 8427 89
imp 8415 8428
imp 8429 89
imp 8430 89
imp 247 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 6251 7552
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8439 8444
spec 7581 112 7582
spec 8445 5 8446
mp 8412 8447 1894
= 112 17
= 3978 1
mp 8383 1894 1894
intro 8451
intro 8452
mp 8385 1894 8453
intro 8454
dne 8455
subst 3285 17 3283 8456 3420
= 3978 2638
imp 1398 8106
imp 8459 89
imp 8460 89
imp 247 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
= 3310 2612
imp 8470 89
all 8471
imp 8472 89
+ 2617 267
= 17 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8473 8479
imp 8480 89
imp 8481 89
imp 6240 8482
imp 8483 89
imp 8484 89
imp 247 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 6251 1616
imp 8493 8494
imp 6413 7075
imp 8496 89
imp 8497 89
imp 247 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 6424 104
imp 8506 8507
all 8508
spec 8509 5 1894
spec 8495 1 8510
= 112 268
imp 8512 89
imp 8469 8513
mp 8469 1894 1894
intro 8515
intro 8516
mp 8514 1894 8517
intro 8518
dne 8519
mp 8469 8511 8520
mp 1426 1894 1894
intro 8522
intro 8523
mp 8385 1894 8524
intro 8525
dne 8526
mp 1426 8521 8527
subst 8458 5 1 8528 4103
subst 8450 3283 17 8457 8529
mp 8512 1894 1894
intro 8531
intro 8532
mp 8514 1894 8533
intro 8534
dne 8535
subst 5581 268 17 8530 8536
mp 8449 1894 8537
intro 8538
gen 8539
mp 8388 8448 8540
intro 8541
dne 8542
mp 37 1894 8543
intro 8544
gen 8545
mp 8324 8382 8546
intro 8547
dne 8548
intro 8549
intro 8550
gen 8551
gen 8552
intro 8553
gen 8554
mp 8251 8307 8555
gen 8556
mp 1244 8207 8557
intro 8558
imp 1177 317
imp 1640 317
all 8561
= 304 267
imp 8563 89
all 8564
imp 8565 89
spec 1045 127 1894
= 0 127
imp 8568 89
= 2 267
imp 8570 89
all 8571
imp 8572 89
spec 3046 127 3047
spec 97 127 1894
mp 8573 8574 8575
subst 191 0 127 1894 3052
mp 1506 1894 8577
intro 8578
mp 8569 8576 8579
mp 8566 8567 8580
spec 8562 17 8581
spec 8560 1 8582
mp 1084 8583 1894
mp 317 1894 8584
intro 8585
imp 251 1147
all 8587
all 8588
imp 8589 940
imp 8590 89
imp 8591 89
imp 247 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 952
spec 954 127 1894
spec 8601 1 8602
imp 583 1147
all 8604
all 8605
= 634 1865
imp 8607 89
all 8608
imp 8609 89
+ 1870 127
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8610 8616
imp 8617 89
imp 8618 89
imp 8606 8619
imp 8620 89
imp 8621 89
imp 247 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 1538 1585
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 1598
imp 8636 89
imp 8637 89
imp 1507 8638
imp 8639 89
imp 8640 89
imp 1505 8641
imp 8642 89
imp 8643 1505
imp 3655 4549
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 4557
imp 8650 89
imp 8651 89
imp 4529 8652
imp 8653 89
imp 8654 89
imp 3641 8655
imp 8656 89
imp 8657 3641
all 8658
imp 2579 1086
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 1096 2224
imp 2016 8665
imp 8666 89
imp 8664 8667
imp 8668 89
imp 8669 89
imp 1054 8670
imp 8671 89
imp 8672 89
imp 2564 8673
imp 8674 89
imp 8675 2564
all 8676
all 8677
spec 1117 127 1894
spec 8678 112 8679
spec 8659 17 8680
spec 8644 5 8681
mp 1207 8682 1894
= 8 51
imp 8684 89
all 8685
imp 8686 89
spec 97 51 1894
subst 8687 0 127 3207 8688
mp 1123 8683 8689
subst 8630 17 0 8690 1894
mp 7475 8603 8691
subst 1667 1 51 8692 3152
spec 308 0 1894
subst 317 51 1 8693 8694
mp 317 1894 8695
intro 8696
mp 1550 8586 8697
intro 8698
dne 8699
intro 8700
intro 8701
gen 8702
gen 8703
gen 8704
gen 8705
gen 8706
mp 1214 8559 8707
intro 8708
mp 1050 1894 1894
intro 8710
mp 1104 8711 6169
intro 8712
mp 1091 8713 6177
intro 8714
mp 1107 8715 6185
intro 8716
mp 1054 8717 6193
intro 8718
mp 1110 8719 6201
intro 8720
mp 1052 8721 6209
intro 8722
mp 1113 8723 1894
intro 8724
intro 8725
gen 8726
gen 8727
gen 8728
gen 8729
mp 1118 8709 8730
intro 8731
imp 979 317
all 8733
imp 1043 8734
all 8735
imp 951 317
all 8737
ind 1043
imp 8289 952
spec 954 5 1894
spec 8740 1 8741
mp 951 8742 1894
subst 1667 1 51 8743 3152
spec 92 51 1894
subst 317 51 1 8744 8745
intro 8746
gen 8747
mp 8738 8739 8748
= 5 1691
imp 8750 89
imp 8318 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8245 8756
imp 7515 89
imp 7327 8758
all 8759
spec 1040 17 1894
spec 8760 5 8761
spec 8757 1 8762
mp 979 8763 1894
mp 1031 1894 1894
intro 8765
intro 8766
mp 1033 1894 8767
intro 8768
dne 8769
subst 1760 5 1030 8770 3919
spec 324 1 1894
spec 323 112 8772
imp 8318 317
spec 8774 1 1894
mp 1029 1894 1894
intro 8776
intro 8777
mp 1033 1894 8778
intro 8779
dne 8780
mp 1029 8775 8781
mp 317 8773 8782
mp 432 8783 1894
subst 317 1030 5 8771 8784
mp 313 1894 8785
intro 8786
gen 8787
mp 1036 8764 8788
intro 8789
dne 8790
intro 8791
gen 8792
intro 8793
gen 8794
mp 8736 8749 8795
intro 8796
gen 8797
mp 1046 8732 8798
intro 8799
imp 8324 89
= 112 3283
imp 8802 89
imp 1426 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
* 635 17
s 8809
= 7 8810
imp 8811 89
all 8812
imp 8813 89
* 1 8810
+ 8815 5
= 112 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8814 8821
imp 8822 89
imp 8823 89
all 8824
= 267 259
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 257 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
all 8835
spec 408 5 1894
spec 8836 1 8837
spec 406 112 8838
= 127 2638
imp 8840 89
imp 6251 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
spec 8844 1 1894
= 127 240
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 238 8852
imp 8853 89
= 584 259
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 257 8859
imp 8860 89
= 584 1062
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 1061 8866
imp 8867 89
imp 8861 8868
imp 1130 8869
all 8870
all 8871
= 169 1152
imp 8873 89
all 8874
imp 8875 89
+ 1157 17
= 127 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 8872 8885
imp 8886 89
imp 8887 89
imp 8854 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
spec 1424 17 1894
* 51 17
s 8895
= 232 8896
imp 8897 89
all 8898
imp 8899 89
* 1 8896
+ 8901 51
= 112 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8900 8907
imp 8908 89
* 271 127
s 8910
= 986 8911
imp 8912 89
all 8913
imp 8914 89
* 1 8911
+ 8916 984
= 267 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 8915 8922
imp 8923 89
imp 819 8924
imp 983 8925
all 8926
all 8927
imp 8928 8824
imp 8929 89
imp 8930 89
imp 8909 8931
imp 8932 89
spec 8891 5 1894
mp 8909 1894 1894
= 737 2610
imp 8936 89
all 8937
imp 8938 89
= 7 456
imp 8940 89
all 8941
imp 8942 89
* 1 456
+ 8944 5
= 584 8945
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 8943 8950
imp 8951 89
* 3498 267
s 8953
= 1057 8954
imp 8955 89
all 8956
imp 8957 89
* 1 8954
+ 8959 1055
= 584 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8958 8965
imp 8966 89
imp 8952 8967
imp 8939 8968
* 271 584
s 8970
= 1134 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 1132
= 591 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
imp 600 8984
imp 6376 8985
all 8986
spec 8987 5 1894
spec 8969 1 8988
= 1895 1399
imp 8990 89
all 8991
imp 8992 89
= 737 762
imp 8994 89
all 8995
imp 8996 89
= 737 5
imp 8998 89
all 8999
imp 9000 89
imp 4011 9001
imp 8997 9002
= 634 17
imp 9004 89
all 9005
imp 9006 89
= 634 5
imp 9008 89
all 9009
imp 9010 89
imp 108 9011
imp 9007 9012
all 9013
spec 125 6 1894
spec 9014 584 9015
spec 9003 861 9016
mp 983 9017 1894
spec 102 584 1894
mp 8993 9018 9019
mp 7519 8989 9020
mp 819 9021 1894
intro 9022
intro 9023
gen 9024
gen 9025
mp 8928 1894 9026
mp 8823 9027 1894
intro 9028
mp 8930 8935 9029
intro 9030
mp 8933 8934 9031
intro 9032
mp 8893 8894 9033
intro 9034
mp 1426 1894 9035
* 7523 17
s 9037
= 911 9038
imp 9039 89
all 9040
imp 9041 89
* 1 9038
+ 9043 909
= 112 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 9042 9049
imp 9050 89
= 634 9038
imp 9052 89
all 9053
imp 9054 89
+ 9043 127
= 112 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9055 9061
imp 9062 89
* 6337 112
s 9064
= 3310 9065
imp 9066 89
all 9067
imp 9068 89
* 1 9065
+ 9070 267
= 127 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9069 9076
imp 9077 89
= 7 9065
imp 9079 89
all 9080
imp 9081 89
+ 9070 5
= 127 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9082 9088
imp 9089 89
imp 9090 5581
imp 9078 9091
* 6383 127
s 9093
= 169 9094
imp 9095 89
all 9096
imp 9097 89
* 1 9094
+ 9099 17
= 267 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9098 9105
imp 9106 89
= 7 9094
imp 9108 89
all 9109
imp 9110 89
+ 9099 5
= 267 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9111 9117
imp 9118 89
imp 9119 104
imp 9107 9120
all 9121
= 169 456
imp 9123 89
all 9124
imp 9125 89
+ 8944 17
= 584 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9126 9132
imp 9133 89
imp 8952 104
imp 9134 9135
all 9136
all 9137
= 591 534
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 532 9143
imp 9144 89
= 591 689
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 688 9150
imp 9151 89
imp 9152 104
imp 9145 9153
all 9154
all 9155
all 9156
spec 702 17 1894
spec 9157 5 9158
spec 9138 633 9159
spec 9122 112 9160
spec 9092 3283 9161
mp 9063 9162 1894
= 3310 635
imp 9164 89
all 9165
imp 9166 89
= 2537 861
imp 9168 89
all 9169
imp 9170 89
* 861 112
s 9172
= 7 9173
imp 9174 89
all 9175
imp 9176 89
* 1 9173
+ 9178 5
= 127 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 9177 9184
imp 9185 89
= 832 9065
imp 9187 89
all 9188
imp 9189 89
+ 9070 830
= 127 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9190 9196
imp 9197 89
imp 9186 9198
imp 9171 9199
imp 7519 8925
all 9201
spec 9202 127 1894
spec 9200 1 9203
spec 92 633 1894
mp 9167 9204 9205
mp 8823 9206 1894
mp 9051 9163 9207
mp 8802 9036 9208
intro 9209
mp 8805 8847 9210
intro 9211
mp 8846 1894 9212
intro 9213
gen 9214
mp 8825 8839 9215
intro 9216
dne 9217
intro 9218
mp 967 1894 1894
intro 9220
intro 9221
mp 969 1894 9222
intro 9223
dne 9224
mp 967 9219 9225
intro 9226
mp 868 1894 1894
intro 9228
intro 9229
mp 969 1894 9230
intro 9231
dne 9232
mp 868 9227 9233
intro 9234
mp 970 1894 1894
intro 9236
intro 9237
mp 972 1894 9238
intro 9239
dne 9240
mp 970 9235 9241
intro 9242
mp 247 1894 1894
intro 9244
intro 9245
mp 972 1894 9246
intro 9247
dne 9248
mp 247 9243 9249
intro 9250
mp 973 9251 1894
mp 8808 1894 9252
intro 9253
gen 9254
mp 975 1894 9255
intro 9256
dne 9257
mp 8801 1894 9258
intro 9259
gen 9260
mp 978 1894 9261
intro 9262
dne 9263
intro 9264
gen 9265
gen 9266
gen 9267
mp 1041 8800 9268
intro 9269
= 5 51
= 17 51
= 634 8896
imp 9273 89
all 9274
imp 9275 89
+ 8901 127
= 112 9277
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 9276 9282
imp 9283 89
= 7 8896
imp 9285 89
all 9286
imp 9287 89
+ 8901 5
= 112 9289
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9288 9294
imp 9295 89
imp 9296 3335
imp 9284 9297
* 51 112
s 9299
= 169 9300
imp 9301 89
all 9302
imp 9303 89
* 1 9300
+ 9305 17
= 127 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9304 9311
imp 9312 89
= 7 9300
imp 9314 89
all 9315
imp 9316 89
+ 9305 5
= 127 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9317 9323
imp 9324 89
imp 9325 104
imp 9313 9326
all 9327
= 584 534
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 532 9333
imp 9334 89
= 584 689
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 688 9340
imp 9341 89
imp 9342 104
imp 9335 9343
all 9344
all 9345
all 9346
spec 702 5 1894
spec 9347 1 9348
spec 700 0 9349
spec 9328 17 9350
spec 9298 51 9351
mp 939 9352 1894
mp 247 9353 1894
intro 9354
mp 939 1894 1894
intro 9356
intro 9357
mp 941 1894 9358
intro 9359
dne 9360
mp 939 9355 9361
intro 9362
mp 927 1894 1894
intro 9364
intro 9365
mp 941 1894 9366
intro 9367
dne 9368
mp 927 9363 9369
intro 9370
mp 942 1894 1894
intro 9372
intro 9373
mp 944 1894 9374
intro 9375
dne 9376
mp 942 9371 9377
intro 9378
mp 944 1894 9246
intro 9380
dne 9381
mp 247 9379 9382
intro 9383
mp 945 9384 1894
mp 9272 1894 9385
intro 9386
gen 9387
mp 947 1894 9388
intro 9389
dne 9390
mp 9271 1894 9391
intro 9392
gen 9393
mp 950 1894 9394
intro 9395
dne 9396
intro 9397
gen 9398
gen 9399
mp 955 9270 9400
intro 9401
imp 979 89
all 9403
imp 9404 89
imp 906 9405
all 9406
imp 951 89
all 9408
imp 9409 89
ind 906
spec 9408 51 1894
spec 302 1 1894
mp 302 9412 9413
intro 9414
mp 9410 9411 9415
imp 8245 89
all 9417
imp 9418 89
spec 9417 1178 1894
* 112 584
s 9421
+ 9422 1
= 9423 7525
imp 9424 89
all 9425
imp 9426 89
+ 7530 9421
= 17 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 9427 9433
imp 9434 89
imp 9435 89
imp 8210 9436
imp 9437 89
imp 9438 89
imp 247 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 1029 9447
* 112 591
s 9449
+ 9450 1
= 9451 874
imp 9452 89
all 9453
imp 9454 89
+ 879 9449
= 17 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 9455 9461
imp 9462 89
imp 9463 89
imp 7316 9464
imp 9465 89
imp 9466 89
imp 247 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 1278 9475
all 9476
spec 902 17 1894
spec 9477 5 9478
spec 9448 1 9479
mp 860 9480 1894
mp 899 9420 9481
intro 9482
mp 9419 1894 9483
intro 9484
gen 9485
mp 905 1894 9486
intro 9487
dne 9488
intro 9489
gen 9490
mp 9407 9416 9491
gen 9492
mp 908 9402 9493
intro 9494
s 1971
+ 9496 1
= 9497 7525
imp 9498 89
all 9499
imp 9500 89
+ 7530 1971
= 17 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9501 9507
imp 9508 89
imp 9509 89
imp 8210 9510
imp 9511 89
imp 9512 89
imp 247 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
s 2005
+ 9522 1
= 9523 6339
imp 9524 89
all 9525
imp 9526 89
+ 6344 2005
= 17 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9527 9533
imp 9534 89
imp 9535 89
imp 8327 9536
imp 9537 89
imp 9538 89
imp 247 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
= 7 453
imp 9548 89
all 9549
imp 9550 89
* 1 453
+ 9552 5
= 584 9553
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9551 9558
imp 9559 89
imp 9560 266
imp 6331 9561
all 9562
all 9563
imp 9564 89
imp 9535 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 600 266
imp 6376 9573
all 9574
all 9575
imp 9576 89
imp 8427 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 795 764
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 761 9590
imp 9591 89
imp 9592 266
imp 755 9593
all 9594
all 9595
imp 9596 89
imp 751 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
all 9605
all 9606
spec 787 5 1894
spec 9607 1 9608
spec 785 371 9609
spec 9585 3202 9610
s 2077
+ 9612 1
= 9613 6385
imp 9614 89
all 9615
imp 9616 89
+ 6390 2077
= 17 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
imp 9625 89
imp 8415 9626
imp 9627 89
imp 9628 89
imp 247 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 6435 1524
all 9638
all 9639
s 2275
+ 9641 1
= 9642 6441
imp 9643 89
all 9644
imp 9645 89
+ 6446 2275
= 17 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9646 9652
imp 9653 89
imp 9654 89
imp 9640 9655
imp 9656 89
imp 9657 89
imp 247 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
= 112 240
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 238 9671
imp 9672 89
= 267 1139
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 1138 9678
imp 9679 89
imp 8832 9680
imp 6376 9681
all 9682
all 9683
= 112 9618
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9617 9689
imp 9690 89
imp 9691 89
imp 9684 9692
imp 9693 89
imp 9694 89
imp 9673 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
spec 9664 5 1894
spec 9698 1 1894
= 232 9300
imp 9703 89
all 9704
imp 9705 89
+ 9305 51
= 127 9707
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
imp 9706 9712
imp 9713 89
= 304 861
imp 9715 89
all 9716
imp 9717 89
= 304 1399
imp 9719 89
all 9720
imp 9721 89
* 51 127
s 9723
= 7 9724
imp 9725 89
all 9726
imp 9727 89
* 1 9724
+ 9729 5
= 267 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 9728 9735
imp 9736 89
imp 9737 9296
imp 9722 9738
spec 9563 0 1894
spec 9739 51 9740
spec 308 267 1894
mp 9718 9741 9742
mp 9714 9743 1894
mp 247 1894 9744
= 5 591
imp 9746 89
* 271 267
s 9748
= 1057 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 1055
= 584 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
+ 271 1
= 9763 2610
imp 9764 89
all 9765
imp 9766 89
+ 3498 1
= 9768 4357
imp 9769 89
all 9770
imp 9771 89
* 3498 584
s 9773
= 7 9774
imp 9775 89
all 9776
imp 9777 89
* 1 9774
+ 9779 5
= 591 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9778 9785
imp 9786 89
* 3498 127
s 9788
= 7 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 5
= 267 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
imp 9787 9802
imp 9772 9803
imp 771 9560
imp 6435 9805
all 9806
spec 9807 6 1894
spec 9804 2813 9808
= 9768 6
imp 9810 89
all 9811
imp 9812 89
imp 9001 9813
spec 175 6 1894
spec 9814 591 9815
mp 1130 9816 1894
mp 9767 9809 9817
= 737 795
imp 9819 89
all 9820
imp 9821 89
* 371 584
s 9823
= 7 9824
imp 9825 89
all 9826
imp 9827 89
* 1 9824
+ 9829 5
= 591 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9828 9835
imp 9836 89
= 1134 9774
imp 9838 89
all 9839
imp 9840 89
+ 9779 1132
= 591 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9841 9847
imp 9848 89
imp 9837 9849
imp 9822 9850
* 271 591
s 9852
= 1511 9853
imp 9854 89
all 9855
imp 9856 89
* 1 9853
+ 9858 1509
= 762 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9857 9864
imp 9865 89
imp 771 9866
imp 2606 9867
all 9868
spec 9869 5 1894
spec 9851 1 9870
mp 1130 9871 1894
all 9807
imp 6493 805
all 9874
all 9875
= 737 4357
imp 9877 89
all 9878
imp 9879 89
imp 696 9837
imp 9880 9881
imp 9876 9882
= 169 5267
imp 9884 89
all 9885
imp 9886 89
* 168 795
s 9888
= 7 9889
imp 9890 89
all 9891
imp 9892 89
* 1 9889
+ 9894 5
= 1131 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9893 9900
imp 9901 89
imp 9902 771
imp 9887 9903
all 9904
all 9905
imp 9560 771
imp 6435 9907
imp 9906 9908
all 9909
* 168 1131
s 9911
= 7 9912
imp 9913 89
all 9914
imp 9915 89
* 1 9912
+ 9917 5
= 1508 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9916 9923
imp 9924 89
imp 9925 804
imp 583 9926
all 9927
all 9928
imp 600 804
imp 812 9930
imp 9929 9931
all 9932
all 9933
* 168 1508
s 9935
= 7 9936
imp 9937 89
all 9938
imp 9939 89
* 1 9936
+ 9941 5
= 1903 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9940 9947
imp 9948 89
= 1131 593
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 590 9954
imp 9955 89
imp 9949 9956
imp 583 9957
all 9958
all 9959
= 762 715
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 713 9965
imp 9966 89
imp 9967 9902
imp 812 9968
imp 9960 9969
all 9970
all 9971
all 9972
* 168 1903
s 9974
= 7 9975
imp 9976 89
all 9977
imp 9978 89
* 1 9975
+ 9980 5
= 1974 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9979 9986
imp 9987 89
imp 9988 600
imp 583 9989
all 9990
all 9991
imp 819 9925
imp 812 9993
imp 9992 9994
all 9995
all 9996
all 9997
all 9998
= 2046 797
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 794 10004
imp 10005 89
imp 10006 600
imp 583 10007
all 10008
all 10009
= 1903 593
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 590 10015
imp 10016 89
imp 819 10017
imp 812 10018
imp 10010 10019
all 10020
all 10021
all 10022
all 10023
all 10024
spec 828 267 1894
spec 10025 127 10026
spec 9999 112 10027
spec 9973 17 10028
spec 9934 1399 10029
spec 9910 5 10030
spec 9883 1 10031
mp 9873 10032 1894
mp 6331 10033 1894
mp 266 10034 1894
mp 9560 9872 10035
mp 9762 9818 10036
intro 10037
= 25 762
imp 10039 89
all 10040
imp 10041 89
imp 1616 89
imp 10043 9001
imp 121 10044
spec 210 5 1894
spec 10045 591 10046
= 737 6
imp 10048 89
all 10049
imp 10050 89
imp 10051 121
spec 340 5 1894
spec 10052 591 10053
mp 6331 10054 1894
mp 10042 10047 10055
mp 9747 10056 1894
mp 1130 10038 10057
mp 1069 1894 10058
intro 10059
* 17 1131
s 10061
+ 10062 1
s 6
* 10064 127
s 10065
= 10063 10066
imp 10067 89
all 10068
imp 10069 89
* 1 10066
+ 10071 10061
= 267 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10070 10077
imp 10078 89
subst 1760 5 591 1894 3919
* 6497 127
s 10081
= 1134 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 1132
= 267 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
* 2610 112
s 10096
= 7 10097
imp 10098 89
all 10099
imp 10100 89
* 1 10097
+ 10102 5
= 127 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10101 10108
imp 10109 89
= 6485 10097
imp 10111 89
all 10112
imp 10113 89
+ 10102 591
= 127 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10114 10120
imp 10121 89
+ 2610 1
* 4357 127
s 10124
= 10123 10125
imp 10126 89
all 10127
imp 10128 89
* 1 10125
+ 10130 762
= 267 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10129 10136
imp 10137 89
= 7 10125
imp 10139 89
all 10140
imp 10141 89
+ 10130 5
= 267 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10142 10148
imp 10149 89
imp 10150 4950
imp 10138 10151
* 4794 267
s 10153
= 169 10154
imp 10155 89
all 10156
imp 10157 89
* 1 10154
+ 10159 17
= 584 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10158 10165
imp 10166 89
= 7 10154
imp 10168 89
all 10169
imp 10170 89
+ 10159 5
= 584 10172
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 10171 10177
imp 10178 89
imp 10179 104
imp 10167 10180
all 10181
= 169 9824
imp 10183 89
all 10184
imp 10185 89
+ 9829 17
= 591 10187
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 10186 10192
imp 10193 89
imp 9837 104
imp 10194 10195
all 10196
all 10197
= 762 534
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 532 10203
imp 10204 89
= 762 689
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 688 10210
imp 10211 89
imp 10212 104
imp 10205 10213
all 10214
all 10215
all 10216
spec 702 112 1894
spec 10217 17 10218
spec 10198 591 10219
spec 10182 584 10220
spec 10152 1 10221
* 2610 267
s 10223
= 6485 10224
imp 10225 89
all 10226
imp 10227 89
* 1 10224
+ 10229 591
= 584 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
= 10123 2610
imp 10238 89
all 10239
imp 10240 89
+ 4357 1
= 10242 4357
imp 10243 89
all 10244
imp 10245 89
* 4357 584
s 10247
= 7 10248
imp 10249 89
all 10250
imp 10251 89
* 1 10248
+ 10253 5
= 591 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10252 10259
imp 10260 89
imp 10261 10150
imp 10246 10262
spec 9807 591 1894
spec 10263 584 10264
spec 92 1399 1894
mp 10241 10265 10266
mp 10237 10267 1894
mp 10122 10222 10268
= 169 497
imp 10270 89
all 10271
imp 10272 89
* 1 497
+ 10274 17
= 267 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10273 10280
imp 10281 89
subst 10282 5 591 1894 1894
mp 10110 10269 10283
subst 10095 584 1 10284 1894
subst 10079 591 5 10080 10285
mp 1069 1894 10286
intro 10287
mp 9747 10060 10288
intro 10289
dne 10290
intro 10291
intro 10292
gen 10293
gen 10294
mp 8327 1894 10295
mp 9535 10296 1894
intro 10297
mp 9538 9745 10298
intro 10299
mp 9541 9702 10300
intro 10301
mp 9700 9701 10302
intro 10303
intro 10304
mp 9564 1894 1894
intro 10306
intro 10307
mp 9566 1894 10308
intro 10309
dne 10310
mp 9564 10305 10311
intro 10312
mp 9535 1894 1894
intro 10314
intro 10315
mp 9566 1894 10316
intro 10317
dne 10318
mp 9535 10313 10319
intro 10320
mp 9567 10321 1894
mp 9666 1894 10322
intro 10323
gen 10324
mp 9569 1894 10325
intro 10326
dne 10327
mp 9637 1894 10328
intro 10329
gen 10330
mp 9572 9611 10331
intro 10332
dne 10333
intro 10334
mp 751 1894 1894
intro 10336
intro 10337
mp 850 1894 10338
intro 10339
dne 10340
mp 751 10335 10341
intro 10342
mp 848 1894 1894
intro 10344
intro 10345
mp 850 1894 10346
intro 10347
dne 10348
mp 848 10343 10349
intro 10350
mp 851 1894 1894
intro 10352
intro 10353
mp 853 1894 10354
intro 10355
dne 10356
mp 851 10351 10357
intro 10358
mp 853 1894 9246
intro 10360
dne 10361
mp 247 10359 10362
intro 10363
mp 854 10364 1894
mp 9547 1894 10365
intro 10366
gen 10367
mp 856 1894 10368
intro 10369
dne 10370
mp 9521 1894 10371
intro 10372
gen 10373
mp 859 1894 10374
intro 10375
dne 10376
intro 10377
gen 10378
gen 10379
gen 10380
mp 903 9495 10381
intro 10382
* 371 591
s 10384
= 7 10385
imp 10386 89
all 10387
imp 10388 89
* 1 10385
+ 10390 5
= 762 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10389 10396
imp 10397 89
imp 10398 89
all 10399
imp 804 89
all 10401
imp 10402 89
= 1131 259
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 257 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
all 10413
spec 408 584 1894
spec 10414 267 10415
spec 10403 5 10416
= 169 10385
imp 10418 89
all 10419
imp 10420 89
+ 10390 17
= 762 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10421 10427
imp 10428 89
* 633 762
s 10430
= 7 10431
imp 10432 89
all 10433
imp 10434 89
* 1 10431
+ 10436 5
= 795 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10435 10442
imp 10443 89
* 633 584
s 10445
= 169 10446
imp 10447 89
all 10448
imp 10449 89
* 1 10446
+ 10451 17
= 591 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10450 10457
imp 10458 89
= 7 10446
imp 10460 89
all 10461
imp 10462 89
+ 10451 5
= 591 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10463 10469
imp 10470 89
imp 10471 104
imp 10459 10472
* 635 591
s 10474
= 169 10475
imp 10476 89
all 10477
imp 10478 89
* 1 10475
+ 10480 17
= 762 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10479 10486
imp 10487 89
= 7 10475
imp 10489 89
all 10490
imp 10491 89
+ 10480 5
= 762 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10492 10498
imp 10499 89
imp 10500 104
imp 10488 10501
all 10502
* 371 762
s 10504
= 169 10505
imp 10506 89
all 10507
imp 10508 89
* 1 10505
+ 10510 17
= 795 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10509 10516
imp 10517 89
= 7 10505
imp 10519 89
all 10520
imp 10521 89
+ 10510 5
= 795 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10522 10528
imp 10529 89
imp 10530 104
imp 10518 10531
all 10532
all 10533
= 1131 534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 532 10539
imp 10540 89
= 1131 689
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 688 10546
imp 10547 89
imp 10548 104
imp 10541 10549
all 10550
all 10551
all 10552
spec 702 267 1894
spec 10553 127 10554
spec 10534 17 10555
spec 10503 1 10556
spec 10473 5 10557
= 737 127
imp 10559 89
all 10560
imp 10561 89
= 634 267
imp 10563 89
all 10564
imp 10565 89
imp 10444 10471
imp 10566 10567
imp 755 9903
all 10569
spec 10570 17 1894
spec 10568 1 10571
mp 10562 10572 1894
mp 10398 10573 1894
mp 8952 10558 10574
mp 9134 10575 1894
subst 10444 1 5 10576 1894
mp 10429 1894 10577
intro 10578
gen 10579
mp 10400 10417 10580
intro 10581
dne 10582
intro 10583
intro 10584
intro 10585
gen 10586
gen 10587
gen 10588
gen 10589
gen 10590
gen 10591
gen 10592
mp 829 10383 10593
intro 10594
imp 436 356
imp 317 10596
all 10597
+ 267 17
+ 10599 1
= 10600 5
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 10598 10605
imp 10606 89
imp 10607 89
imp 317 10608
imp 10609 89
imp 10610 89
all 10611
+ 584 112
+ 10613 1
= 10614 5
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 359 10619
imp 10620 89
imp 10621 89
imp 317 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
spec 369 113 1894
spec 10627 5 10628
imp 804 266
imp 983 10630
all 10631
all 10632
imp 10633 89
imp 1226 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 771 722
imp 755 10643
all 10644
all 10645
imp 10646 89
all 10647
imp 5580 356
imp 317 10649
all 10650
= 1500 5
imp 10652 89
all 10653
imp 10654 89
imp 804 722
imp 983 10656
all 10657
all 10658
imp 10659 89
all 10660
imp 10661 89
imp 10655 10662
imp 10651 10663
imp 317 10664
imp 9902 722
imp 583 10666
all 10667
all 10668
imp 10669 89
all 10670
imp 10671 89
imp 3274 10672
imp 359 10673
imp 317 10674
all 10675
= 1508 593
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 590 10681
imp 10682 89
imp 10683 722
imp 583 10684
all 10685
all 10686
imp 10687 89
all 10688
imp 10689 89
imp 4011 10690
imp 359 10691
imp 317 10692
all 10693
all 10694
spec 735 127 1894
spec 10695 112 10696
spec 10676 17 10697
spec 10665 1 10698
mp 317 10699 1894
mp 10598 10700 1894
= 1119 10599
imp 10702 89
all 10703
imp 10704 89
= 1500 10613
imp 10706 89
all 10707
imp 10708 89
imp 10618 10655
imp 10709 10710
imp 108 3274
imp 5647 10712
all 10713
spec 125 127 1894
spec 10714 7821 10715
spec 10711 1 10716
= 7821 7821
spec 10703 5 1894
refl 7821
law 10720
mp 10718 10719 10721
intro 10722
mp 10705 10717 10723
mp 10604 10724 1894
mp 5576 10701 10725
imp 9902 266
imp 1130 10727
all 10728
all 10729
imp 10730 89
imp 3322 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
* 635 112
s 10740
= 634 10741
imp 10742 89
all 10743
imp 10744 89
* 1 10741
+ 10746 127
= 5 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10745 10752
imp 10753 89
= 127 9553
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 9551 10759
imp 10760 89
= 112 9553
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 9551 10766
imp 10767 89
imp 10761 10768
imp 983 10769
all 10770
all 10771
imp 10772 89
imp 10754 10773
imp 10774 89
imp 10775 89
all 10776
imp 5580 488
imp 317 10778
all 10779
= 8 584
imp 10781 89
all 10782
imp 10783 89
imp 10784 569
imp 317 10785
all 10786
* 861 127
s 10788
= 169 10789
imp 10790 89
all 10791
imp 10792 89
* 1 10789
+ 10794 17
= 5 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 10793 10800
imp 10801 89
= 267 593
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 590 10807
imp 10808 89
imp 10809 607
imp 1130 10810
all 10811
all 10812
imp 10813 89
imp 10802 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 352 10819
imp 10787 10820
imp 565 10821
imp 352 440
imp 317 10823
all 10824
= 5 9127
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 9126 10830
imp 10831 89
= 584 764
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 761 10837
imp 10838 89
= 112 764
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 761 10844
imp 10845 89
imp 10839 10846
imp 583 10847
all 10848
all 10849
imp 10850 89
imp 10832 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 436 10856
imp 10825 10857
imp 432 10858
all 10859
spec 623 1 1894
spec 622 5 10861
spec 10860 112 10862
spec 10822 17 10863
mp 313 10864 1894
mp 10780 10865 1894
= 10614 17
imp 10867 89
all 10868
imp 10869 89
= 113 10613
imp 10871 89
all 10872
imp 10873 89
+ 591 127
= 128 10875
imp 10876 89
all 10877
imp 10878 89
+ 10875 1
= 10880 5
imp 10881 89
all 10882
imp 10883 89
imp 10884 707
imp 10879 10885
imp 108 5576
imp 5811 10887
all 10888
spec 125 17 1894
spec 10889 10599 10890
spec 10886 5 10891
+ 17 267
= 10893 10599
spec 10872 267 1894
spec 7769 267 7770
mp 10894 10895 10896
intro 10897
mp 10874 10892 10898
mp 10870 10899 1894
mp 117 10866 10900
imp 9925 266
imp 1395 10902
all 10903
all 10904
imp 10905 89
imp 2549 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
spec 10912 1 1894
imp 804 10768
imp 983 10916
all 10917
all 10918
imp 10919 89
imp 10754 10920
imp 10921 89
spec 10734 17 1894
mp 10754 1894 1894
= 267 9830
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 9828 10929
imp 10930 89
= 127 9830
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 9828 10936
imp 10937 89
imp 10931 10938
imp 8997 10939
= 267 764
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 761 10945
imp 10946 89
imp 10839 10947
imp 1395 10948
all 10949
spec 10950 5 1894
spec 10940 1 10951
mp 983 10952 1894
* 371 795
s 10954
= 7 10955
imp 10956 89
all 10957
imp 10958 89
* 1 10955
+ 10960 5
= 1131 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10959 10966
imp 10967 89
imp 10968 10931
imp 8997 10969
imp 9925 10839
imp 1395 10971
all 10972
spec 10973 5 1894
spec 10970 1 10974
mp 983 10975 1894
mp 804 10976 1894
mp 10761 10953 10977
intro 10978
intro 10979
gen 10980
gen 10981
mp 10919 10924 10982
intro 10983
mp 10922 10923 10984
intro 10985
mp 10736 10915 10986
intro 10987
intro 10988
mp 10772 1894 1894
intro 10990
intro 10991
mp 10774 1894 10992
intro 10993
dne 10994
mp 10772 10989 10995
intro 10996
intro 10924
intro 10998
mp 10774 1894 10999
intro 11000
dne 11001
mp 10754 10997 11002
intro 11003
mp 10775 11004 1894
mp 10914 1894 11005
intro 11006
gen 11007
mp 10777 10901 11008
intro 11009
dne 11010
mp 10739 1894 11011
intro 11012
gen 11013
mp 10648 10726 11014
intro 11015
dne 11016
intro 11017
mp 10604 1894 1894
intro 11019
intro 11020
mp 10606 1894 11021
intro 11022
dne 11023
mp 10604 11018 11024
intro 11025
mp 10598 1894 1894
intro 11027
intro 11028
mp 10606 1894 11029
intro 11030
dne 11031
mp 10598 11026 11032
intro 11033
mp 10607 1894 1894
intro 11035
intro 11036
mp 10609 1894 11037
intro 11038
dne 11039
mp 10607 11034 11040
intro 11041
mp 317 1894 1894
intro 11043
intro 11044
mp 10609 1894 11045
intro 11046
dne 11047
mp 317 11042 11048
intro 11049
mp 10610 11050 1894
mp 10642 1894 11051
intro 11052
gen 11053
mp 10612 10629 11054
intro 11055
dne 11056
gen 11057
gen 11058
gen 11059
gen 11060
mp 788 10595 11061
intro 11062
= 169 127
imp 11064 89
all 11065
imp 11066 89
imp 771 10768
imp 11067 11068
all 11069
all 11070
imp 11071 89
all 11072
imp 11073 89
imp 352 11074
all 11075
= 25 17
imp 11077 89
all 11078
imp 11079 89
spec 11075 5 1894
spec 92 5 1894
mp 11080 11081 11082
intro 11083
= 169 633
imp 11085 89
all 11086
imp 11087 89
imp 11088 11068
all 11089
all 11090
imp 11091 89
all 11092
imp 11093 89
imp 495 11094
imp 11075 11095
all 11096
= 2 17
imp 11098 89
all 11099
imp 11100 89
imp 251 723
all 11102
all 11103
imp 11104 89
all 11105
imp 11106 89
imp 11101 11107
ind 11075
= 0 259
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 257 11114
imp 11115 89
imp 9560 11116
imp 251 11117
all 11118
all 11119
spec 11105 0 1894
= 169 17
imp 11122 89
all 11123
imp 11124 89
spec 181 5 1894
= 737 0
imp 11127 89
all 11128
imp 11129 89
imp 97 9001
imp 11130 11131
spec 9014 0 9015
spec 11132 5 11133
mp 251 11134 1894
spec 97 5 1894
mp 11101 11135 11136
mp 11125 11126 11137
intro 11138
dne 11139
intro 11140
intro 11141
gen 11142
gen 11143
mp 11120 11121 11144
intro 11145
intro 11146
mp 11108 11109 11147
mp 352 1894 1894
imp 804 607
imp 3494 11150
all 11151
all 11152
imp 11153 89
all 11154
imp 11155 89
imp 9837 89
all 11157
imp 771 89
all 11159
imp 11160 89
= 795 259
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 257 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
all 11171
spec 408 267 1894
spec 11172 127 11173
spec 11161 5 11174
imp 9902 10846
imp 865 11176
all 11177
all 11178
imp 11179 89
all 11180
imp 11181 89
* 633 267
s 11183
= 169 11184
imp 11185 89
all 11186
imp 11187 89
* 1 11184
+ 11189 17
= 5 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11188 11195
imp 11196 89
imp 10947 10846
imp 755 11198
all 11199
all 11200
imp 11201 89
imp 11197 11202
imp 11203 89
imp 11204 89
all 11205
imp 5580 5589
imp 317 11207
all 11208
* 635 584
s 11210
= 169 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 17
= 5 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
= 584 797
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 794 11229
imp 11230 89
= 112 797
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 794 11236
imp 11237 89
imp 11231 11238
imp 983 11239
all 11240
all 11241
imp 11242 89
imp 11224 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 5580 11248
imp 11209 11249
imp 8566 11250
imp 352 5602
imp 317 11252
all 11253
= 5 10422
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 10421 11259
imp 11260 89
= 591 9895
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 9893 11266
imp 11267 89
= 112 9895
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 9893 11273
imp 11274 89
imp 11268 11275
imp 583 11276
all 11277
all 11278
imp 11279 89
imp 11261 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 10784 11285
imp 11254 11286
imp 4042 11287
all 11288
= 762 593
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
imp 590 11294
imp 11295 89
imp 11296 607
imp 583 11297
all 11298
all 11299
imp 11300 89
imp 579 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 352 11306
imp 572 11307
imp 565 11308
all 11309
all 11310
spec 623 5 1894
spec 11311 112 11312
spec 11289 17 11313
spec 11251 1 11314
mp 432 11315 1894
= 8 591
imp 11317 89
all 11318
imp 11319 89
imp 11320 5589
imp 317 11321
spec 11322 1 1894
mp 317 11323 1894
= 128 584
imp 11325 89
all 11326
imp 11327 89
= 25 267
imp 11329 89
all 11330
imp 11331 89
imp 5576 108
imp 11332 11333
spec 125 1 1894
spec 124 112 11335
spec 11334 267 11336
mp 436 11337 1894
mp 11328 11338 1894
mp 10784 11324 11339
intro 11340
intro 11341
gen 11342
mp 443 11316 11343
= 1895 127
imp 11345 89
all 11346
imp 11347 89
imp 4011 108
imp 10042 11349
spec 124 584 11335
spec 11350 112 11351
* 633 591
s 11353
= 7 11354
imp 11355 89
all 11356
imp 11357 89
* 1 11354
+ 11359 5
= 762 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11358 11365
imp 11366 89
= 8 762
imp 11368 89
all 11369
imp 11370 89
imp 11367 11371
= 8 795
imp 11373 89
all 11374
imp 11375 89
imp 804 11376
all 11377
= 8 1131
imp 11379 89
all 11380
imp 11381 89
imp 10410 11382
all 11383
all 11384
spec 628 584 1894
spec 11385 267 11386
spec 11378 17 11387
spec 11372 1 11388
mp 9837 11389 1894
mp 11320 11352 11390
mp 11348 11391 1894
mp 436 11344 11392
imp 9925 11238
imp 7519 11394
all 11395
all 11396
imp 11397 89
all 11398
imp 11399 89
spec 11398 1 1894
= 5 267
imp 11402 89
= 737 591
imp 11404 89
all 11405
imp 11406 89
= 584 10523
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 10522 11412
imp 11413 89
= 127 10523
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 10522 11419
imp 11420 89
imp 11414 11421
imp 11407 11422
= 267 9895
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 9893 11428
imp 11429 89
imp 11268 11430
imp 1130 11431
all 11432
spec 11433 5 1894
spec 11423 1 11434
mp 755 11435 1894
* 371 1131
s 11437
= 7 11438
imp 11439 89
all 11440
imp 11441 89
* 1 11438
+ 11443 5
= 1508 11444
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11442 11449
imp 11450 89
imp 11451 11414
imp 11407 11452
imp 9949 11268
imp 1130 11454
all 11455
spec 11456 5 1894
spec 11453 1 11457
mp 755 11458 1894
mp 9902 11459 1894
mp 10947 11436 11460
intro 11461
= 25 584
imp 11463 89
all 11464
imp 11465 89
spec 10045 267 10046
spec 10052 267 10053
mp 865 11468 1894
mp 11466 11467 11469
mp 11403 11470 1894
mp 755 11462 11471
mp 10846 1894 11472
intro 11473
* 6 762
s 11475
= 169 11476
imp 11477 89
all 11478
imp 11479 89
* 1 11476
+ 11481 17
= 127 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11480 11487
imp 11488 89
subst 1760 5 267 1894 3919
* 861 795
s 11491
= 7 11492
imp 11493 89
all 11494
imp 11495 89
* 1 11492
+ 11497 5
= 1131 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11496 11503
imp 11504 89
* 1399 762
s 11506
= 7 11507
imp 11508 89
all 11509
imp 11510 89
* 1 11507
+ 11512 5
= 127 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11511 11518
imp 11519 89
= 634 11492
imp 11521 89
all 11522
imp 11523 89
+ 11497 127
= 1131 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
* 1399 1131
s 11533
= 3310 11534
imp 11535 89
all 11536
imp 11537 89
* 1 11534
+ 11539 267
= 1508 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11538 11545
imp 11546 89
= 7 11534
imp 11548 89
all 11549
imp 11550 89
+ 11539 5
= 1508 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
imp 11559 5581
imp 11547 11560
* 2610 1508
s 11562
= 169 11563
imp 11564 89
all 11565
imp 11566 89
* 1 11563
+ 11568 17
= 1903 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11567 11574
imp 11575 89
= 7 11563
imp 11577 89
all 11578
imp 11579 89
+ 11568 5
= 1903 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 11580 11586
imp 11587 89
imp 11588 104
imp 11576 11589
all 11590
* 371 1903
s 11592
= 169 11593
imp 11594 89
all 11595
imp 11596 89
* 1 11593
+ 11598 17
= 1974 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11597 11604
imp 11605 89
= 7 11593
imp 11607 89
all 11608
imp 11609 89
+ 11598 5
= 1974 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11610 11616
imp 11617 89
imp 11618 104
imp 11606 11619
all 11620
all 11621
= 2046 534
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 532 11627
imp 11628 89
= 2046 689
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 688 11634
imp 11635 89
imp 11636 104
imp 11629 11637
all 11638
all 11639
all 11640
spec 702 795 1894
spec 11641 762 11642
spec 11622 267 11643
spec 11591 112 11644
spec 11561 1 11645
mp 11532 11646 1894
mp 11505 11647 1894
subst 11520 112 1 11648 1894
intro 11649
* 6 1131
s 11651
= 169 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 17
= 1508 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
subst 3412 267 5 11490 3414
subst 11665 5 267 11666 1894
mp 11505 11650 11667
subst 11489 267 5 11490 11668
mp 10846 1894 11669
intro 11670
mp 11403 11474 11671
intro 11672
dne 11673
intro 11674
intro 11675
gen 11676
gen 11677
mp 11179 11401 11678
intro 11679
intro 11680
mp 11201 1894 1894
intro 11682
intro 11683
mp 11203 1894 11684
intro 11685
dne 11686
mp 11201 11681 11687
intro 11688
mp 11197 1894 1894
intro 11690
intro 11691
mp 11203 1894 11692
intro 11693
dne 11694
mp 11197 11689 11695
intro 11696
mp 11204 11697 1894
mp 11400 1894 11698
intro 11699
gen 11700
mp 11206 11393 11701
intro 11702
dne 11703
mp 11182 1894 11704
intro 11705
gen 11706
mp 11158 11175 11707
intro 11708
dne 11709
mp 11156 1894 11710
intro 11711
gen 11712
mp 11073 11149 11713
intro 11714
dne 11715
intro 11716
= 25 168
imp 11718 89
all 11719
imp 11720 89
imp 186 108
imp 11721 11722
spec 124 193 11335
spec 11723 17 11724
spec 102 1 1894
mp 102 11725 11726
mp 495 11727 1894
mp 352 11717 11728
intro 11729
intro 11730
gen 11731
mp 11097 11148 11732
mp 11076 11084 11733
intro 11734
intro 11735
intro 11736
gen 11737
gen 11738
gen 11739
gen 11740
mp 736 11063 11741
intro 11742
+ 542 5
= 11744 267
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 688 11749
imp 11750 89
+ 542 17
= 11752 267
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 532 11757
imp 11758 89
= 737 11184
imp 11760 89
all 11761
imp 11762 89
* 11184 1
+ 11764 112
= 11765 584
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
= 7 11184
imp 11773 89
all 11774
imp 11775 89
+ 11764 5
= 11777 584
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11776 11782
imp 11783 89
imp 11784 1616
imp 11772 11785
* 11211 1
+ 11787 17
= 11788 591
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 11215 11793
imp 11794 89
= 7 11211
imp 11796 89
all 11797
imp 11798 89
+ 11787 5
= 11800 591
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
imp 11799 11805
imp 11806 89
imp 11807 104
imp 11795 11808
all 11809
= 659 762
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 658 11815
imp 11816 89
= 377 762
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 375 11822
imp 11823 89
imp 11824 104
imp 11817 11825
all 11826
all 11827
spec 678 127 1894
spec 11828 252 11829
spec 11810 5 11830
spec 11786 1 11831
+ 11189 5
= 584 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 11776 11838
imp 11839 89
imp 11840 11784
* 586 1
+ 11842 5
= 11843 591
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 590 11848
imp 11849 89
imp 600 11850
all 11851
= 762 259
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 257 11857
imp 11858 89
= 391 762
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 257 11864
imp 11865 89
imp 11859 11866
all 11867
all 11868
spec 683 127 1894
spec 11869 112 11870
spec 11852 17 11871
spec 11841 5 11872
mp 541 11873 1894
mp 11759 11832 11874
spec 11841 1 11872
mp 696 11876 1894
mp 11751 11875 11877
intro 11878
intro 11879
gen 11880
gen 11881
gen 11882
gen 11883
gen 11884
mp 703 11743 11885
intro 11886
mp 257 1894 1894
intro 11888
intro 11889
mp 265 1894 11890
intro 11891
dne 11892
mp 257 1894 11893
mp 263 1894 1894
intro 11895
intro 11896
mp 265 1894 11897
intro 11898
dne 11899
spec 11754 1 1894
* 500 5
+ 11902 17
= 11903 1
subst 3204 127 259 1894 3206
= 11903 42
= 542 533
spec 66 253 1894
spec 11907 1 11908
refl 391
law 11910
subst 11906 390 258 11909 11911
subst 11904 259 127 11905 11912
mp 392 11901 11913
intro 11914
mp 11756 1894 11915
intro 11916
gen 11917
mp 262 11900 11918
intro 11919
dne 11920
mp 395 11894 11921
intro 11922
intro 11923
gen 11924
gen 11925
gen 11926
gen 11927
mp 684 11887 11928
intro 11929
imp 645 89
all 11931
+ 640 17
= 641 11933
= 2111 7768
= 127 112
imp 11935 11936
= 7747 13
= 267 5
imp 11938 11939
all 11940
spec 46 112 1894
spec 11941 17 11942
spec 11937 640 11943
+ 8809 127
= 11945 1
* 635 1
+ 11947 112
+ 8809 112
= 11948 11949
imp 352 1616
imp 121 11951
spec 214 5 1894
spec 11952 1 11953
= 737 635
imp 11955 89
all 11956
imp 11957 89
= 634 861
imp 11959 89
all 11960
imp 11961 89
+ 1003 112
= 11963 584
+ 11947 127
= 11965 584
imp 11966 204
imp 11964 11967
imp 11962 11968
= 3310 1399
imp 11970 89
all 11971
imp 11972 89
+ 1151 127
= 11974 591
* 861 1
+ 11976 267
= 11977 591
imp 11978 204
imp 11975 11979
imp 11973 11980
all 11981
= 2537 2610
imp 11983 89
all 11984
imp 11985 89
+ 1400 267
= 11987 762
* 1399 1
+ 11989 17
= 11990 762
imp 11991 204
imp 11988 11992
imp 11986 11993
all 11994
all 11995
= 634 4357
imp 11997 89
all 11998
imp 11999 89
+ 2611 112
= 12001 795
* 2610 1
+ 12003 17
= 12004 795
imp 12005 204
imp 12002 12006
imp 12000 12007
all 12008
all 12009
all 12010
= 641 1131
= 644 1131
imp 12013 204
imp 12012 12014
imp 639 12015
all 12016
all 12017
all 12018
all 12019
spec 653 267 1894
spec 12020 127 12021
spec 12011 17 12022
spec 11996 112 12023
spec 11982 1 12024
spec 11969 5 12025
mp 11958 12026 1894
mp 645 12027 1894
mp 642 12028 1894
mp 108 11954 12029
= 3310 861
imp 12031 89
all 12032
imp 12033 89
= 11945 584
= 11948 584
imp 12036 352
imp 12035 12037
imp 12034 12038
= 2537 1399
imp 12040 89
all 12041
imp 12042 89
+ 1151 267
= 12044 591
+ 11976 127
= 12046 591
imp 12047 204
imp 12045 12048
imp 12043 12049
all 12050
= 6485 2610
imp 12052 89
all 12053
imp 12054 89
+ 1400 584
= 12056 762
imp 12057 11992
imp 12055 12058
all 12059
all 12060
spec 12011 112 12022
spec 12061 17 12062
spec 12051 5 12063
spec 12039 1 12064
mp 639 12065 1894
mp 642 12066 1894
mp 645 12067 1894
mp 204 12030 12068
subst 1760 5 1 12069 3919
subst 1667 1 5 12070 3152
refl 11933
law 12072
subst 11950 5 1 12071 12073
= 1 11963
refl 644
law 12076
subst 12075 644 267 1894 12077
subst 3270 644 11933 12074 12078
subst 11946 267 11933 12079 1894
mp 11934 11944 12080
mp 8449 1894 12081
intro 12082
gen 12083
mp 11932 1894 12084
intro 12085
dne 12086
mp 37 1894 12087
intro 12088
gen 12089
mp 662 1894 12090
intro 12091
dne 12092
intro 12093
mp 670 1894 1894
intro 12095
intro 12096
mp 672 1894 12097
intro 12098
dne 12099
mp 670 12094 12100
intro 12101
mp 375 1894 1894
intro 12103
intro 12104
mp 672 1894 12105
intro 12106
dne 12107
mp 375 12102 12108
intro 12109
mp 673 12110 1894
intro 12111
mp 663 1894 1894
intro 12113
intro 12114
mp 665 1894 12115
intro 12116
dne 12117
mp 663 12112 12118
intro 12119
mp 658 1894 1894
intro 12121
intro 12122
mp 665 1894 12123
intro 12124
dne 12125
mp 658 12120 12126
intro 12127
mp 666 12128 1894
intro 12129
intro 12130
gen 12131
gen 12132
gen 12133
gen 12134
mp 679 11930 12135
intro 12136
s 11945
+ 12138 1
= 12139 11945
imp 12140 89
all 12141
imp 12142 89
spec 181 641 1894
+ 11963 1
= 12145 11945
imp 12146 89
all 12147
imp 12148 89
= 12139 11963
imp 12150 89
all 12151
imp 12152 89
+ 9172 267
s 12154
+ 12155 1
* 861 17
+ 12157 127
= 12156 12158
imp 12159 89
all 12160
imp 12161 89
+ 12158 1
= 12163 5
imp 12164 89
all 12165
imp 12166 89
= 12156 5
imp 12168 89
all 12169
imp 12170 89
imp 12167 12171
imp 12162 12172
* 1399 127
+ 12174 584
s 12175
+ 12176 1
= 12177 17
imp 12178 89
all 12179
imp 12180 89
= 12177 5
imp 12182 89
all 12183
imp 12184 89
imp 108 12185
imp 12181 12186
all 12187
s 641
spec 125 12189 1894
spec 12188 644 12190
spec 12173 641 12191
+ 8809 635
+ 12193 1
= 12194 11963
imp 12195 89
all 12196
imp 12197 89
= 12139 12193
imp 12199 89
all 12200
imp 12201 89
+ 9172 861
= 12156 12203
imp 12204 89
all 12205
imp 12206 89
+ 12203 1
= 12208 5
imp 12209 89
all 12210
imp 12211 89
imp 12212 12171
imp 12207 12213
+ 640 633
spec 12188 12215 12190
spec 12214 644 12216
+ 8809 633
+ 12218 1
= 12219 12193
imp 12220 89
all 12221
imp 12222 89
= 12139 12218
imp 12224 89
all 12225
imp 12226 89
+ 9172 635
= 12156 12228
imp 12229 89
all 12230
imp 12231 89
+ 12228 1
= 12233 5
imp 12234 89
all 12235
imp 12236 89
imp 12237 12171
imp 12232 12238
+ 640 371
spec 12188 12240 12190
spec 12239 12215 12241
= 12189 12240
= 12138 1
imp 12244 12171
spec 110 12189 1894
spec 12245 12240 12246
= 1 12218
addS 640 112
law 12249
refl 12240
law 12251
subst 12248 12240 12189 12250 12252
mp 12243 12247 12253
mp 12227 12242 12254
+ 8809 1
= 12256 8809
imp 12257 89
all 12258
imp 12259 89
+ 9172 1
= 12261 9172
imp 12262 89
all 12263
imp 12264 89
= 3310 5
imp 12266 89
all 12267
imp 12268 89
+ 9172 5
= 12233 12270
imp 12271 89
all 12272
imp 12273 89
imp 12269 12274
imp 12265 12275
+ 12174 1
= 12277 12174
imp 12278 89
all 12279
imp 12280 89
+ 12174 17
+ 12282 1
+ 12174 5
= 12283 12284
imp 12285 89
all 12286
imp 12287 89
imp 108 12288
imp 12281 12289
all 12290
+ 10223 1
= 12292 112
imp 12293 89
all 12294
imp 12295 89
+ 10223 17
+ 12297 1
= 12298 135
imp 12299 89
all 12300
imp 12301 89
imp 108 12302
imp 12296 12303
all 12304
all 12305
spec 144 640 1894
spec 12306 640 12307
spec 12291 371 12308
spec 12276 633 12309
spec 92 640 1894
mp 12260 12310 12311
mp 639 12312 1894
mp 12223 12255 12313
mp 12202 12217 12314
+ 1003 1
= 12316 11963
imp 12317 89
all 12318
imp 12319 89
= 12194 1003
imp 12321 89
all 12322
imp 12323 89
= 12208 12157
imp 12325 89
all 12326
imp 12327 89
+ 12157 1
= 12329 5
imp 12330 89
all 12331
imp 12332 89
imp 12333 12212
imp 12328 12334
+ 12174 1399
+ 12336 1
= 12337 17
imp 12338 89
all 12339
imp 12340 89
= 12337 5
imp 12342 89
all 12343
imp 12344 89
imp 108 12345
imp 12341 12346
all 12347
spec 125 12215 1894
spec 12348 643 12349
spec 12335 644 12350
* 635 168
+ 12352 1
= 12353 1003
imp 12354 89
all 12355
imp 12356 89
= 12194 12352
imp 12358 89
all 12359
imp 12360 89
* 861 371
= 12208 12362
imp 12363 89
all 12364
imp 12365 89
+ 12362 1
= 12367 5
imp 12368 89
all 12369
imp 12370 89
imp 12371 12212
imp 12366 12372
* 633 6
spec 12348 12374 12349
spec 12373 643 12375
= 12215 12374
= 12193 1
imp 12378 12212
spec 110 12215 1894
spec 12379 12374 12380
= 1 12352
mulS 633 5
law 12383
refl 12374
law 12385
subst 12382 12374 12215 12384 12386
mp 12377 12381 12387
mp 12361 12376 12388
= 12367 1151
imp 12390 89
all 12391
imp 12392 89
imp 9001 12393
imp 9171 12394
= 6485 1399
imp 12396 89
all 12397
imp 12398 89
* 1399 17
+ 12400 1
= 12401 1400
imp 12402 89
all 12403
imp 12404 89
imp 108 12405
imp 12399 12406
all 12407
= 10123 112
imp 12409 89
all 12410
imp 12411 89
* 2610 17
+ 12413 1
= 12414 148
imp 12415 89
all 12416
imp 12417 89
imp 108 12418
imp 12412 12419
all 12420
all 12421
spec 157 633 1894
spec 12422 633 12423
spec 12408 6 12424
spec 12395 1 12425
mp 9167 12426 9205
mp 186 12427 1894
mp 12357 12389 12428
mp 12324 12351 12429
= 644 644
spec 12318 17 1894
mp 12431 12432 12077
intro 12433
mp 12320 12430 12434
mp 12198 12315 12435
mp 12153 12192 12436
= 644 641
= 11963 1
imp 12439 12167
spec 110 644 1894
spec 12440 641 12441
= 1 11945
refl 641
law 12444
subst 12443 641 267 1894 12445
subst 12439 267 641 12446 1894
mp 12438 12442 12447
mp 12149 12437 12448
mp 12143 12144 12449
intro 12450
imp 204 89
spec 631 1 1894
spec 630 5 12453
mp 12452 12454 1894
mp 186 12451 12455
intro 12456
dne 12457
intro 12458
intro 12459
intro 12460
gen 12461
gen 12462
gen 12463
gen 12464
gen 12465
gen 12466
mp 654 12137 12467
intro 12468
imp 1667 89
spec 210 1 1894
spec 209 5 12471
imp 360 352
spec 206 5 1894
spec 12473 1 12474
mp 200 12475 1894
mp 204 12472 12476
imp 1616 121
spec 110 5 1894
spec 12478 1 12479
subst 1667 1 5 1894 3152
mp 104 12480 12481
mp 108 1894 12482
intro 12483
mp 12470 12477 12484
intro 12485
gen 12486
gen 12487
mp 632 12469 12488
intro 12489
+ 5 258
= 12491 127
spec 11330 258 1894
* 5 500
+ 17 12494
= 12495 1
= 25 42
spec 15 5 1894
spec 12497 258 12498
subst 12496 259 127 11905 12499
mp 12492 12493 12500
intro 12501
mp 11332 1894 12502
intro 12503
gen 12504
mp 262 11900 12505
intro 12506
dne 12507
intro 12508
gen 12509
gen 12510
gen 12511
gen 12512
mp 629 12490 12513
intro 12514
= 7 127
imp 12516 89
all 12517
imp 12518 89
* 6 267
s 12520
* 12521 1
* 11184 17
s 12523
= 12522 12524
imp 12525 89
all 12526
imp 12527 89
imp 12519 12528
all 12529
imp 12530 89
all 12531
imp 204 440
imp 317 12533
all 12534
* 6 584
s 12536
* 12537 1
* 9824 17
s 12539
= 12538 12540
imp 12541 89
all 12542
imp 12543 89
imp 495 12544
all 12545
imp 12546 89
all 12547
imp 12548 89
imp 12535 12549
imp 432 12550
spec 514 17 1894
spec 12551 5 12552
mp 565 12553 1894
mp 572 12554 1894
+ 11189 112
= 5 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 11763 12561
imp 12562 89
imp 771 10846
imp 755 12564
all 12565
all 12566
imp 12567 89
imp 12563 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
s 11902
* 499 267
+ 12575 17
* 12574 12576
+ 267 12577
= 12578 534
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 532 12583
imp 12584 89
* 11211 112
s 12586
* 11210 591
+ 12588 127
* 12587 12589
+ 591 12590
= 12591 593
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
imp 590 12596
imp 12597 89
imp 600 12598
imp 583 12599
all 12600
all 12601
imp 12602 89
imp 12585 12603
imp 12604 89
s 390
* 252 127
+ 12607 5
* 12606 12608
+ 127 12609
spec 12571 12610 1894
= 25 499
imp 12612 89
all 12613
imp 12614 89
imp 121 10051
spec 175 5 1894
spec 12616 252 12617
= 128 499
imp 12619 89
all 12620
imp 12621 89
imp 5576 121
imp 5784 12623
imp 108 707
imp 1432 12625
all 12626
spec 125 5 1894
spec 12627 112 12628
spec 12624 252 12629
mp 5572 12630 1894
+ 9723 1
= 12632 499
imp 12633 89
all 12634
imp 12635 89
= 128 9723
imp 12637 89
all 12638
imp 12639 89
* 51 267
= 1119 12641
imp 12642 89
all 12643
imp 12644 89
+ 12641 1
= 12646 5
imp 12647 89
all 12648
imp 12649 89
imp 12650 5576
imp 12645 12651
imp 108 10655
imp 5629 12653
all 12654
spec 125 112 1894
spec 12655 9299 12656
spec 12652 252 12657
= 112 9299
imp 5581 5576
spec 110 112 1894
spec 12660 9299 12661
= 1 9723
spec 56 112 1894
refl 9299
law 12665
subst 12663 9299 112 12664 12666
mp 12659 12662 12667
mp 12640 12658 12668
= 128 127
imp 12670 89
all 12671
imp 12672 89
= 304 371
imp 12674 89
all 12675
imp 12676 89
= 304 633
imp 12678 89
all 12679
imp 12680 89
= 12646 640
imp 12682 89
all 12683
imp 12684 89
imp 5576 12685
imp 12681 12686
= 304 635
imp 12688 89
all 12689
imp 12690 89
+ 8895 1
= 12692 1003
imp 12693 89
all 12694
imp 12695 89
imp 108 12696
imp 12691 12697
all 12698
= 12692 148
imp 12700 89
all 12701
imp 12702 89
imp 108 12703
imp 565 12704
all 12705
all 12706
spec 157 51 1894
spec 12707 168 12708
spec 12699 112 12709
spec 12687 112 12710
spec 308 17 1894
mp 12677 12711 12712
spec 92 112 1894
mp 12673 12713 12714
mp 12636 12669 12715
mp 12622 12631 12716
mp 12615 12618 12717
mp 532 1894 12718
* 1 12608
+ 12720 127
* 12721 253
+ 12722 5
= 12610 12723
spec 12580 12721 1894
s 542
* 12726 12576
+ 267 12727
* 1 12576
+ 12729 267
* 12730 500
+ 12731 17
= 12728 12732
s 11764
* 11183 584
+ 12735 5
* 12734 12736
+ 584 12737
* 1 12736
+ 12739 584
* 12740 11184
+ 12741 5
= 12738 12742
all 12743
s 11787
* 11210 17
+ 12746 5
* 12745 12747
+ 17 12748
* 1 12747
+ 12750 17
* 12751 11211
+ 12752 5
= 12749 12753
all 12754
all 12755
spec 527 252 1894
spec 12756 127 12757
spec 12744 5 12758
spec 12733 1 12759
mp 12724 12725 12760
intro 12761
mp 12582 12719 12762
intro 12763
mp 12585 1894 12764
= 11842 12590
imp 12766 89
all 12767
imp 12768 89
* 10385 1
= 12770 5
imp 12771 89
all 12772
imp 12773 89
+ 762 5
= 12775 10422
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 10421 12780
imp 12781 89
imp 12774 12782
imp 10429 12783
+ 12735 112
* 12524 12785
= 169 10431
imp 12787 89
all 12788
imp 12789 89
+ 10436 17
= 795 12791
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 12790 12796
imp 12797 89
* 10431 1
= 12799 5
imp 12800 89
all 12801
imp 12802 89
+ 795 5
= 12804 12791
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
imp 12790 12809
imp 12810 89
imp 12803 12811
imp 12798 12812
all 12813
= 169 10955
imp 12815 89
all 12816
imp 12817 89
+ 10960 17
= 1131 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12818 12824
imp 12825 89
* 10955 1
= 12827 5
imp 12828 89
all 12829
imp 12830 89
+ 1131 5
= 12832 12819
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12818 12837
imp 12838 89
imp 12831 12839
imp 12826 12840
all 12841
all 12842
= 1508 534
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 532 12848
imp 12849 89
+ 1508 5
= 12851 534
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 532 12856
imp 12857 89
imp 546 12858
imp 12850 12859
all 12860
all 12861
all 12862
spec 560 584 1894
spec 12863 267 12864
spec 12843 5 12865
spec 12814 1 12866
spec 12784 12786 12867
mp 600 12868 1894
= 11842 12587
imp 12870 89
all 12871
imp 12872 89
* 861 591
s 12874
* 12875 127
s 12876
= 12770 12877
imp 12878 89
all 12879
imp 12880 89
* 12877 5
= 12770 12882
imp 12883 89
all 12884
imp 12885 89
imp 12881 12886
= 12799 17
imp 12888 89
all 12889
imp 12890 89
= 12799 69
imp 12892 89
all 12893
imp 12894 89
imp 12891 12895
all 12896
spec 337 12521 1894
spec 12897 12524 12898
spec 12887 12785 12899
= 7 584
imp 12901 89
all 12902
imp 12903 89
* 6 591
s 12905
* 12906 1
= 12907 12877
imp 12908 89
all 12909
imp 12910 89
imp 12904 12911
spec 12912 5 1894
mp 583 12913 1894
mp 12873 12900 12914
mp 12769 12869 12915
intro 12916
intro 12917
gen 12918
gen 12919
mp 12602 12765 12920
intro 12921
mp 12605 12611 12922
intro 12923
mp 12573 1894 12924
intro 12925
gen 12926
mp 12532 12555 12927
intro 12928
dne 12929
intro 12930
intro 12931
intro 12932
gen 12933
gen 12934
gen 12935
gen 12936
mp 624 12515 12937
intro 12938
mp 532 1894 1894
intro 12940
intro 12941
mp 540 1894 12942
intro 12943
dne 12944
mp 532 1894 12945
mp 538 1894 1894
intro 12947
intro 12948
mp 540 1894 12949
intro 12950
dne 12951
+ 584 17
= 12953 12556
imp 12954 89
all 12955
imp 12956 89
= 11764 17
imp 12958 89
all 12959
+ 591 112
+ 11216 127
= 12961 12962
imp 12963 89
all 12964
imp 12965 89
* 8 11184
+ 12967 112
= 12953 12968
spec 12964 8 1894
* 18 11211
+ 12971 127
= 7768 12972
* 5 11184
+ 12974 112
= 1 591
refl 584
law 12977
subst 12976 584 12975 1894 12978
* 17 11211
+ 12980 127
+ 12981 1
= 12982 12972
* 11211 5
= 1 12984
refl 11764
law 12986
subst 12985 11764 17 1894 12987
subst 3285 17 11764 12988 3420
+ 12981 12984
= 12990 1
* 1 6897
* 5 6897
+ 268 112
+ 12993 12994
+ 5 12995
+ 3283 12996
+ 12992 12997
+ 1 12998
= 1 12972
= 12972 1
+ 12993 268
+ 5 13002
+ 3283 13003
+ 12992 13004
+ 1 13005
+ 13006 112
* 267 584
* 5 13008
* 17 13008
+ 13010 3978
+ 17 13011
+ 909 13012
+ 13009 13013
+ 5 13014
+ 13015 127
= 13016 1
+ 13005 112
+ 1 13018
+ 13014 127
+ 5 13020
= 13021 8
= 13020 1
+ 13004 112
+ 12992 13024
+ 13013 127
+ 13009 13026
+ 13009 1
= 13027 13028
= 13026 1
+ 13003 112
+ 3283 13031
+ 13012 127
+ 909 13033
+ 909 1
= 13034 13035
= 13033 1
+ 13002 112
+ 5 13038
+ 13011 127
+ 17 13040
= 13041 25
+ 13011 1
+ 3978 1
+ 13010 13044
= 13043 13045
* 584 591
* 112 13047
+ 13048 5
+ 13049 1
+ 13048 8
= 13050 13051
all 13052
spec 23 12993 1894
spec 13053 268 13054
spec 13046 112 13055
refl 13039
law 13057
subst 13042 13038 12995 13056 13058
+ 13012 1
+ 17 13043
= 13060 13061
+ 112 8
= 159 13063
all 13064
spec 23 5 1894
spec 13065 13002 13066
spec 13062 112 13067
subst 13037 13039 12996 13059 13068
refl 13032
law 13070
subst 13036 13031 12996 13069 13071
+ 13013 1
+ 909 13060
= 13073 13074
+ 6256 5
+ 13076 1
+ 6256 8
= 13077 13078
all 13079
spec 23 3283 1894
spec 13080 13003 13081
spec 13075 112 13082
subst 13030 13032 12997 13072 13083
refl 13025
law 13085
subst 13029 13024 12997 13084 13086
+ 13014 1
+ 13009 13073
= 13088 13089
* 17 13047
+ 13091 5
+ 13092 1
+ 13091 8
= 13093 13094
all 13095
spec 23 12992 1894
spec 13096 13004 13097
spec 13090 112 13098
subst 13023 13025 12998 13087 13099
refl 13019
law 13101
subst 13022 13018 12998 13100 13102
+ 13015 1
+ 5 13088
= 13104 13105
spec 23 1 1894
spec 22 13005 13107
spec 13106 112 13108
subst 13017 13019 12999 13103 13109
= 12972 2111
= 12971 1
+ 6897 267
+ 51 13113
* 13 13114
+ 5 17
+ 13008 584
+ 51 13117
* 13116 13118
= 13119 1
+ 12992 3283
+ 1 13121
+ 13122 13003
+ 13009 909
+ 5 13124
+ 13125 13012
= 13126 1
+ 13121 13003
+ 1 13128
+ 13124 13012
+ 5 13130
= 13131 8
+ 13124 1
+ 13009 13035
= 13133 13134
spec 13096 3283 13097
spec 13135 13003 13136
refl 13129
law 13138
subst 13132 13128 13005 13137 13139
+ 13125 1
+ 5 13133
= 13141 13142
spec 22 13121 13107
spec 13143 13003 13144
subst 13127 13129 13006 13140 13145
* 1 13114
* 5 13114
+ 13147 13148
* 5 13118
* 17 13118
+ 13150 13151
= 13152 1
+ 13122 13148
+ 13125 13151
= 13155 13141
= 13151 1
* 5 13113
+ 1845 13158
* 17 51
* 17 13117
+ 13160 13161
= 13162 1
+ 5 13158
+ 17 13161
= 13165 25
+ 13008 1
* 17 13167
+ 13010 70
= 13168 13169
* 112 8
+ 148 326
= 13171 13172
all 13173
spec 74 5 1894
spec 13174 6897 13175
spec 13170 267 13176
refl 13164
law 13178
subst 13166 13158 13002 13177 13179
+ 1 13161
= 13162 13181
refl 13159
law 13183
subst 13182 1845 5 7481 13184
subst 13163 13164 13003 13180 13185
* 17 304
+ 13160 70
= 13187 13188
spec 13174 51 13175
spec 13189 13113 13190
subst 13157 13159 13003 13186 13191
refl 13154
law 13193
subst 13156 13148 13003 13192 13194
+ 1 13151
= 13152 13196
= 13150 1
* 1 13113
+ 52 13199
* 5 13117
+ 1845 13201
= 13202 1
+ 1 13199
+ 5 13201
= 13205 8
* 5 13167
+ 13009 59
= 13207 13208
spec 74 1 1894
spec 73 6897 13210
spec 13209 267 13211
refl 13204
law 13213
subst 13206 13199 13121 13212 13214
+ 1 13201
= 13202 13216
spec 53 1 1894
refl 13200
law 13219
subst 13217 52 1 13218 13220
subst 13203 13204 13122 13215 13221
* 5 304
+ 1845 59
= 13223 13224
spec 73 51 13210
spec 13225 13113 13226
subst 13198 13200 13122 13222 13227
refl 13149
law 13229
subst 13197 13147 13122 13228 13230
subst 13153 13154 13123 13195 13231
* 13116 1
+ 59 70
= 13233 13234
spec 80 1 1894
spec 79 5 13236
spec 13235 13114 13237
subst 13120 13149 13123 13232 13238
subst 13120 13123 13006 13146 13239
* 13 11184
* 13116 11211
= 13242 13233
= 11211 1
+ 13113 51
+ 13117 51
= 13246 1
+ 51 267
+ 6897 13248
+ 13008 304
+ 51 13167
= 13250 13251
+ 13047 8
+ 13047 1
+ 5 13254
= 13253 13255
all 13256
spec 34 6897 1894
spec 13257 51 13258
spec 13252 267 13259
+ 6897 7811
+ 584 51
+ 13008 13262
= 13263 13167
+ 1 584
= 1500 13265
spec 15 267 1894
spec 13266 51 13267
refl 13261
law 13269
subst 13264 7811 13248 13268 13270
+ 13117 1
+ 13008 1500
= 13272 13273
+ 13047 5
+ 13275 1
= 13276 13253
all 13277
spec 23 6897 1894
spec 13278 267 13279
spec 13274 51 13280
subst 13247 13261 13249 13271 13281
subst 13247 13249 13114 13260 13282
s 13113
= 1 13246
+ 13113 0
s 13286
+ 13117 0
s 13288
= 13289 193
add0 13113
law 13291
refl 13287
law 13293
subst 13290 13286 13113 13292 13294
addS 13113 0
law 13296
subst 13247 13287 13284 13295 13297
refl 13245
law 13299
subst 13285 13245 13284 13298 13300
= 11211 193
= 11210 1
* 7797 267
* 13248 584
= 13305 1
+ 267 6897
spec 13266 6897 13267
+ 12641 6897
* 51 584
+ 13310 13008
+ 1 13008
= 13311 13312
spec 56 267 1894
refl 13309
law 13315
subst 13313 12641 267 13314 13316
* 13248 1
+ 55 1191
= 13318 13319
+ 51 5
* 13321 1
+ 55 59
= 13322 13323
all 13324
spec 80 51 1894
spec 13325 127 13326
spec 13320 267 13327
subst 13306 13309 13307 13317 13328
subst 13306 13307 13113 13308 13329
= 11210 2638
= 635 1
= 1 7811
= 7811 1
+ 127 0
s 13335
= 7392 193
add0 127
law 13338
refl 13336
law 13340
subst 13337 13335 127 13339 13341
addS 127 0
law 13343
subst 13334 13336 633 13342 13344
refl 7809
law 13346
subst 13333 7809 633 13345 13347
subst 13332 7809 7797 7814 13348
refl 11183
law 13350
subst 13331 633 7797 13349 13351
subst 13303 13304 13113 13330 13352
refl 11184
law 13354
subst 13302 11183 13113 13353 13355
subst 13244 13284 13245 13301 13356
subst 13244 13245 13114 13283 13357
refl 13241
law 13359
subst 13243 11184 13114 13358 13360
= 12971 11216
spec 12497 1 12498
refl 12967
law 13364
subst 13362 8 13 13363 13365
subst 13112 13241 13115 13361 13366
subst 13112 13115 13006 13240 13367
refl 12968
law 13369
subst 13111 12967 13006 13368 13370
subst 13001 13007 12999 13110 13371
subst 13000 12968 12999 13372 13370
+ 12996 13122
+ 3978 127
+ 13010 13375
+ 17 13376
+ 13377 13125
= 13378 1
+ 3283 12995
+ 12992 13380
+ 1 13381
+ 5 13382
+ 909 13376
+ 13009 13384
+ 5 13385
+ 17 13386
= 13387 1
+ 5 13381
+ 1 13389
+ 17 13385
+ 5 13391
= 13392 8
= 13391 1
+ 5 13380
+ 12992 13395
+ 17 13384
+ 13009 13397
= 13398 13028
+ 17 13035
+ 909 25
= 13400 13401
+ 5 113
= 13063 13403
all 13404
spec 34 5 1894
spec 13405 3283 13406
spec 13402 12995 13407
refl 13396
law 13409
subst 13399 13395 12997 13408 13410
+ 17 13028
+ 13009 25
= 13412 13413
spec 13405 12992 13406
spec 13414 13380 13415
subst 13394 13396 12998 13411 13416
refl 13390
law 13418
subst 13393 13389 12998 13417 13419
spec 13405 1 13406
spec 32 13381 13421
subst 13388 13390 12999 13420 13422
+ 12995 13122
+ 5 13424
+ 13376 13125
+ 17 13426
= 13427 25
= 13426 1
+ 3283 12994
+ 12992 13430
+ 1 13431
+ 12993 13432
+ 909 13375
+ 13009 13434
+ 5 13435
+ 13010 13436
= 13437 1
+ 12993 13431
+ 1 13439
+ 13010 13435
+ 5 13441
= 13442 8
= 13441 1
+ 12993 13430
+ 12992 13445
+ 13010 13434
+ 13009 13447
= 13448 13028
+ 13010 13035
+ 13010 1
+ 909 13451
= 13450 13452
+ 13048 1
+ 5 13454
= 13051 13455
all 13456
spec 34 12993 1894
spec 13457 3283 13458
spec 13453 12994 13459
refl 13446
law 13461
subst 13449 13445 13380 13460 13462
+ 13010 13028
+ 13009 13451
= 13464 13465
spec 13457 12992 13458
spec 13466 13430 13467
subst 13444 13446 13381 13463 13468
refl 13440
law 13470
subst 13443 13439 13381 13469 13471
+ 13010 8
+ 5 13451
= 13473 13474
spec 13457 1 13458
spec 13475 13431 13476
subst 13438 13440 13382 13472 13477
+ 12994 13122
+ 12993 13479
+ 13375 13125
+ 13010 13481
= 13482 13451
= 13481 1
+ 3283 112
+ 12992 13485
+ 1 13486
+ 268 13487
+ 909 127
+ 13009 13489
+ 5 13490
+ 3978 13491
= 13492 1
+ 268 13486
+ 1 13494
+ 3978 13490
+ 5 13496
= 13497 8
= 13496 1
+ 268 13485
+ 12992 13500
+ 3978 13489
+ 13009 13502
= 13503 13028
+ 3978 13035
+ 909 13044
= 13505 13506
+ 9449 8
+ 9449 1
+ 5 13509
= 13508 13510
all 13511
spec 34 268 1894
spec 13512 3283 13513
spec 13507 112 13514
refl 13501
law 13516
subst 13504 13500 13430 13515 13517
+ 3978 13028
+ 13009 13044
= 13519 13520
spec 13512 12992 13513
spec 13521 13485 13522
subst 13499 13501 13431 13518 13523
refl 13495
law 13525
subst 13498 13494 13431 13524 13526
+ 3978 8
+ 5 13044
= 13528 13529
spec 13512 1 13513
spec 13530 13486 13531
subst 13493 13495 13432 13527 13532
+ 112 13122
+ 268 13534
+ 127 13125
+ 3978 13536
= 13537 13044
= 13536 1
+ 112 13121
+ 1 13540
+ 127 13124
+ 5 13542
= 13543 8
= 13542 1
+ 112 3283
+ 12992 13546
+ 127 909
+ 13009 13548
= 13549 13028
= 128 2111
spec 15 112 1894
spec 13551 3283 13552
refl 13547
law 13554
subst 13550 13546 13485 13553 13555
+ 127 13028
+ 13009 128
= 13557 13558
+ 267 8
+ 5 1119
= 13560 13561
all 13562
spec 34 112 1894
spec 13563 12992 13564
spec 13559 3283 13565
subst 13545 13547 13486 13556 13566
refl 13541
law 13568
subst 13544 13540 13486 13567 13569
spec 13563 1 13564
spec 7804 13121 13571
subst 13539 13541 13487 13570 13572
refl 13535
law 13574
subst 13538 13534 13487 13573 13575
+ 13375 1
+ 3978 128
= 13577 13578
+ 9449 5
+ 13580 1
= 13581 13508
all 13582
spec 23 268 1894
spec 13583 112 13584
spec 13579 13122 13585
subst 13484 13535 13488 13576 13586
subst 13484 13488 13432 13533 13587
refl 13480
law 13589
subst 13483 13479 13432 13588 13590
+ 13376 1
+ 13010 13577
= 13592 13593
spec 13053 12994 13054
spec 13594 13122 13595
subst 13429 13480 13433 13591 13596
subst 13429 13433 13382 13478 13597
refl 13425
law 13599
subst 13428 13424 13382 13598 13600
+ 13377 1
+ 17 13592
= 13602 13603
spec 13065 12995 13066
spec 13604 13122 13605
subst 13379 13425 13383 13601 13606
subst 13379 13383 12999 13423 13607
+ 12996 11764
+ 13377 12984
= 13610 13602
= 12984 1
* 13114 1
* 13118 5
= 13614 1
* 13113 1
+ 55 13616
* 13117 5
+ 233 13618
= 13619 1
+ 1 13616
+ 5 13618
= 13622 8
= 13618 1
+ 6937 1191
* 13008 5
+ 13626 8052
= 13627 1
+ 12992 1191
+ 13009 8052
= 13630 13028
= 1551 2638
spec 66 267 1894
spec 13632 1 13633
refl 13629
law 13635
subst 13631 1191 3283 13634 13636
+ 1 8052
= 13627 13638
= 13626 1
* 127 3283
* 267 909
= 13642 1
* 1691 267
* 268 1
* 5 1191
= 13645 13646
spec 85 127 4297
spec 13647 267 13648
* 1097 267
* 6920 584
= 13651 2638
spec 5540 1 5541
refl 13650
law 13654
subst 13652 1097 1691 13653 13655
= 1 13651
spec 8056 1 8057
spec 6923 267 13658
subst 13657 13650 13641 13659 13655
subst 13643 13650 13644 13656 13660
subst 13643 13644 12992 13649 13661
* 267 8052
= 13663 1191
refl 6938
law 13665
subst 13664 1191 3283 13634 13666
* 13008 1
* 267 1551
= 13668 13669
spec 8056 267 8057
spec 13670 1 13671
subst 13640 6938 13641 13667 13672
subst 13640 13641 12992 13662 13673
refl 13625
law 13675
subst 13639 6937 12992 13674 13676
subst 13628 13629 13121 13637 13677
* 13117 1
+ 13668 1551
= 13679 13680
* 13275 1
* 13047 1
+ 13683 59
= 13682 13684
all 13685
spec 80 6897 1894
spec 13686 267 13687
spec 13681 1 13688
subst 13624 13625 13121 13678 13689
refl 13621
law 13691
subst 13623 13616 13121 13690 13692
+ 1 13618
= 13619 13694
refl 13617
law 13696
subst 13695 55 1 3925 13697
subst 13620 13621 13122 13693 13698
* 13118 1
+ 55 13679
= 13700 13701
spec 13325 13113 13326
spec 13702 1 13703
subst 13615 13617 13122 13699 13704
= 12984 64
subst 13706 11184 13114 13358 12987
subst 13612 13613 13122 13705 13707
refl 13609
law 13709
subst 13611 11764 13122 13708 13710
+ 1 12984
= 12990 13712
= 12981 1
= 12981 2111
= 12980 1
= 12980 70
refl 12974
law 13718
subst 13717 11184 13114 13358 13719
subst 13716 13148 13003 13192 13720
refl 12975
law 13722
subst 13715 12974 13003 13721 13723
subst 13714 13031 12996 13069 13724
+ 12975 11764
refl 13726
law 13727
subst 13713 12975 12996 13725 13728
subst 12991 13609 13374 13711 13729
subst 12991 13374 12999 13608 13730
subst 12991 12999 12968 13373 13731
subst 12983 11764 17 12989 13732
subst 12973 12975 584 12979 13733
mp 12969 12970 13734
intro 13735
mp 12966 1894 13736
intro 13737
gen 13738
mp 12960 1894 13739
intro 13740
dne 13741
mp 12957 1894 13742
intro 13743
gen 13744
mp 537 12952 13745
intro 13746
dne 13747
mp 551 12946 13748
intro 13749
intro 13750
intro 13751
gen 13752
gen 13753
gen 13754
gen 13755
gen 13756
mp 561 12939 13757
intro 13758
+ 4145 17
* 738 13760
+ 112 13761
= 13762 1
* 1 4958
* 112 112
* 17 13765
* 1 13766
+ 17 4958
+ 5 13768
+ 13767 13769
+ 13764 13770
+ 4291 13771
+ 64 13772
* 5 13760
+ 13774 112
* 13775 633
+ 13776 17
= 1 13777
= 13777 1
+ 13767 13768
+ 13764 13780
+ 4291 13781
+ 64 13782
+ 13783 5
* 5 3202
* 127 127
* 112 13786
* 5 13787
+ 112 4112
+ 13788 13789
+ 6894 13790
+ 13785 13791
+ 4280 13792
+ 13793 17
= 13794 1
+ 13782 5
+ 64 13796
+ 13792 17
+ 4280 13798
+ 4280 1
= 13799 13800
= 13798 1
+ 13781 5
+ 4291 13803
+ 13791 17
+ 13785 13805
+ 13785 1
= 13806 13807
= 13805 1
+ 13780 5
+ 13764 13810
+ 13790 17
+ 6894 13812
+ 6894 1
= 13813 13814
= 13812 1
+ 13768 5
+ 13767 13817
+ 13789 17
+ 13788 13819
+ 13788 1
= 13820 13821
= 13819 1
+ 5 4958
+ 17 13824
+ 112 25
+ 17 113
= 13826 13827
spec 7805 5 7806
spec 13828 4958 13829
+ 4958 5
+ 17 13831
+ 4112 17
+ 112 13833
= 13834 113
+ 4112 1
+ 1 4112
= 13836 13837
spec 15 4958 1894
spec 13838 5 13839
refl 13832
law 13841
subst 13835 13831 13824 13840 13842
+ 13789 1
+ 112 13836
= 13844 13845
spec 7824 4958 7825
spec 13846 5 13847
subst 13823 13832 13825 13843 13848
subst 13823 13825 13769 13830 13849
refl 13818
law 13851
subst 13822 13817 13769 13850 13852
+ 13790 1
+ 13788 13844
= 13854 13855
* 267 267
* 127 13857
* 17 13858
+ 13859 5
+ 13860 1
+ 13859 8
= 13861 13862
all 13863
spec 23 13767 1894
spec 13864 13768 13865
spec 13856 5 13866
subst 13816 13818 13770 13853 13867
refl 13811
law 13869
subst 13815 13810 13770 13868 13870
+ 13791 1
+ 6894 13854
= 13872 13873
* 17 6897
+ 13875 5
+ 13876 1
+ 13875 8
= 13877 13878
all 13879
spec 23 13764 1894
spec 13880 13780 13881
spec 13874 5 13882
subst 13809 13811 13771 13871 13883
refl 13804
law 13885
subst 13808 13803 13771 13884 13886
+ 13792 1
+ 13785 13872
= 13888 13889
* 17 869
+ 13891 5
+ 13892 1
+ 13891 8
= 13893 13894
all 13895
spec 23 4291 1894
spec 13896 13781 13897
spec 13890 5 13898
subst 13802 13804 13772 13887 13899
refl 13797
law 13901
subst 13801 13796 13772 13900 13902
+ 13793 1
+ 4280 13888
= 13904 13905
+ 13831 1
+ 4958 8
= 13907 13908
all 13909
spec 23 64 1894
spec 13910 13782 13911
spec 13906 5 13912
subst 13795 13797 13773 13903 13913
= 13777 42
= 13776 1
+ 13764 17
+ 64 13917
* 13918 7741
+ 6894 112
+ 4280 13920
* 13921 7797
= 13922 1
+ 64 4291
+ 13924 13781
+ 4280 13785
+ 13926 1
+ 4280 13807
= 13927 13928
spec 13910 4291 13911
spec 13929 13781 13930
* 64 7741
* 13917 7741
+ 13932 13933
* 4280 7797
* 13920 7797
+ 13935 13936
= 13937 1
+ 13924 13933
+ 13926 13936
= 13940 13927
= 13936 1
+ 13764 13767
+ 13943 13768
+ 6894 13788
+ 13945 1
+ 6894 13821
= 13946 13947
spec 13880 13767 13881
spec 13948 13768 13949
* 13764 7741
* 17 7741
+ 13951 13952
* 6894 7797
* 112 7797
+ 13954 13955
= 13956 1
+ 13943 13952
+ 13945 13955
= 13959 13946
= 13955 1
+ 13160 4958
+ 3575 4112
= 13963 13837
spec 53 17 1894
refl 13962
law 13966
subst 13964 13160 17 13965 13967
* 112 304
+ 3575 326
= 13969 13970
* 127 8
+ 6275 1097
= 13972 13973
all 13974
spec 74 17 1894
spec 13975 51 13976
spec 13971 112 13977
subst 13961 13962 13768 13968 13978
refl 13958
law 13980
subst 13960 13952 13768 13979 13981
+ 1 13955
= 13956 13983
= 13954 1
* 13764 51
* 13764 112
+ 13986 13987
* 6894 51
* 6894 127
+ 13989 13990
= 13991 1
+ 13764 13987
+ 6894 13990
= 13994 13814
= 13990 1
* 4958 112
* 1 13997
* 4112 127
* 5 13999
= 14000 59
* 4112 1
* 112 1097
= 14002 14003
all 7689
spec 86 17 1894
spec 14005 112 14006
spec 14004 112 14007
refl 13998
law 14009
subst 14001 13997 13766 14008 14010
* 6894 1
* 5 14002
= 14012 14013
spec 85 4958 4297
spec 14014 112 14015
subst 13996 13998 13767 14011 14016
refl 13993
law 14018
subst 13995 13987 13767 14017 14019
+ 1 13990
= 13991 14021
spec 53 13764 1894
refl 13988
law 14024
subst 14022 13986 13764 14023 14025
subst 13992 13993 13943 14020 14026
* 6894 304
+ 13989 14012
= 14028 14029
* 13875 8
* 13875 5
* 13875 1
+ 14032 14033
= 14031 14034
all 14035
spec 74 13764 1894
spec 14036 51 14037
spec 14030 112 14038
subst 13985 13988 13943 14027 14039
refl 13953
law 14041
subst 13984 13951 13943 14040 14042
subst 13957 13958 13944 13982 14043
* 13920 1
+ 14012 326
= 14045 14046
* 13876 1
+ 14033 59
= 14048 14049
all 14050
spec 80 13764 1894
spec 14051 17 14052
spec 14047 7741 14053
subst 13942 13953 13944 14044 14054
subst 13942 13944 13781 13950 14055
refl 13939
law 14057
subst 13941 13933 13781 14056 14058
+ 1 13936
= 13937 14060
= 13935 1
* 64 51
+ 14063 4139
* 4280 51
+ 14065 4281
= 14066 1
+ 64 4139
+ 4280 4281
= 14069 13800
refl 14068
law 14071
subst 14070 4139 4291 4299 14072
+ 1 4281
= 14066 14074
spec 53 64 1894
refl 14064
law 14077
subst 14075 14063 64 14076 14078
subst 14067 14068 13924 14073 14079
* 4280 304
+ 14065 4294
= 14081 14082
* 4958 8
* 4958 5
* 4958 1
+ 14085 14086
= 14084 14087
all 14088
spec 74 64 1894
spec 14089 51 14090
spec 14083 112 14091
subst 14062 14064 13924 14080 14092
refl 13934
law 14094
subst 14061 13932 13924 14093 14095
subst 13938 13939 13925 14059 14096
* 13921 1
+ 4294 14045
= 14098 14099
* 13831 1
+ 14086 59
= 14101 14102
all 14103
spec 80 64 1894
spec 14104 13917 14105
spec 14100 7741 14106
subst 13923 13934 13925 14097 14107
subst 13923 13925 13783 13931 14108
* 13918 371
* 13921 633
= 14111 14098
= 633 1
spec 13551 51 13552
= 1 7809
= 7809 1
= 13336 193
add0 112
law 14118
refl 7776
law 14120
subst 14117 7498 112 14119 14121
addS 112 0
law 14123
subst 14116 7776 371 14122 14124
refl 7772
law 14126
subst 14115 7772 371 14125 14127
subst 14113 7772 7741 14114 14128
refl 14110
law 14130
subst 14112 371 7741 14129 14131
* 1 633
= 13776 14133
= 13775 1
+ 64 13764
+ 14136 17
+ 4280 6894
+ 14138 1
+ 4280 13814
= 14139 14140
spec 13910 13764 13911
spec 14141 17 14142
= 13775 7768
= 13774 1
* 1 13824
* 5 25
+ 4280 59
= 14147 14148
spec 73 5 13210
spec 14149 4958 14150
= 13774 59
= 13760 1
= 13760 42
spec 6911 17 6912
refl 517
law 14156
subst 14154 421 4958 14155 14157
subst 14153 13831 13824 13840 14158
refl 520
law 14160
subst 14152 517 13824 14159 14161
subst 14145 14146 14136 14151 14162
refl 521
law 14164
subst 14144 520 14136 14163 14165
subst 14135 14137 13918 14143 14166
refl 522
law 14168
subst 14134 521 13918 14167 14169
subst 13916 14110 13919 14132 14170
subst 13916 13919 13783 14109 14171
refl 523
law 14173
subst 13915 522 13783 14172 14174
subst 13779 13784 13773 13914 14175
subst 13778 523 13773 14176 14174
+ 13767 13824
+ 13764 14178
+ 4291 14179
+ 64 14180
+ 17 14181
+ 17 4112
+ 13788 14183
+ 6894 14184
+ 13785 14185
+ 4280 14186
+ 112 14187
= 14188 1
+ 17 14180
+ 64 14190
+ 112 14186
+ 4280 14192
= 14193 13800
= 14192 1
+ 17 14179
+ 4291 14196
+ 112 14185
+ 13785 14198
= 14199 13807
= 14198 1
+ 17 14178
+ 13764 14202
+ 112 14184
+ 6894 14204
= 14205 13814
= 14204 1
+ 13767 13825
+ 112 14183
+ 13788 14209
= 14210 13821
refl 14208
law 14212
subst 14211 13825 13769 13830 14213
+ 112 13821
+ 13788 113
= 14215 14216
spec 7805 13767 7806
spec 14217 13824 14218
subst 14207 14208 13770 14214 14219
refl 14203
law 14221
subst 14206 14202 13770 14220 14222
+ 112 13814
+ 6894 113
= 14224 14225
spec 7805 13764 7806
spec 14226 14178 14227
subst 14201 14203 13771 14223 14228
refl 14197
law 14230
subst 14200 14196 13771 14229 14231
+ 112 13807
+ 13785 113
= 14233 14234
spec 7805 4291 7806
spec 14235 14179 14236
subst 14195 14197 13772 14232 14237
refl 14191
law 14239
subst 14194 14190 13772 14238 14240
+ 112 13800
+ 4280 113
= 14242 14243
spec 7805 64 7806
spec 14244 14180 14245
subst 14189 14191 13773 14241 14246
= 13762 113
= 13761 1
+ 1 1030
+ 51 14250
* 14251 13824
+ 5 4284
+ 51 14253
* 14254 14183
= 14255 1
+ 4291 13943
+ 64 14257
+ 13824 14258
+ 13785 13945
+ 4280 14260
+ 14183 14261
= 14262 1
+ 13767 4958
+ 13764 14264
+ 4291 14265
+ 64 14266
+ 5 14267
+ 13788 4112
+ 6894 14269
+ 13785 14270
+ 4280 14271
+ 17 14272
= 14273 1
+ 5 14266
+ 64 14275
+ 17 14271
+ 4280 14277
= 14278 13800
= 14277 1
+ 5 14265
+ 4291 14281
+ 17 14270
+ 13785 14283
= 14284 13807
= 14283 1
+ 5 14264
+ 13764 14287
+ 17 14269
+ 6894 14289
= 14290 13814
+ 17 13821
+ 13788 25
= 14292 14293
spec 13405 13767 13406
spec 14294 4958 14295
refl 14288
law 14297
subst 14291 14287 14178 14296 14298
+ 17 13814
+ 6894 25
= 14300 14301
spec 13405 13764 13406
spec 14302 14264 14303
subst 14286 14288 14179 14299 14304
refl 14282
law 14306
subst 14285 14281 14179 14305 14307
+ 17 13807
+ 13785 25
= 14309 14310
spec 13405 4291 13406
spec 14311 14265 14312
subst 14280 14282 14180 14308 14313
refl 14276
law 14315
subst 14279 14275 14180 14314 14316
+ 17 13800
+ 4280 25
= 14318 14319
spec 13405 64 13406
spec 14320 14266 14321
subst 14274 14276 14181 14317 14322
+ 4958 14258
+ 5 14324
+ 4112 14261
+ 17 14326
= 14327 25
= 14326 1
+ 4958 14257
+ 64 14330
+ 4112 14260
+ 4280 14332
= 14333 13800
= 14332 1
+ 4958 13943
+ 4291 14336
+ 4112 13945
+ 13785 14338
= 14339 13807
= 14338 1
+ 4958 13767
+ 13764 14342
+ 4112 13788
+ 6894 14344
= 14345 13814
spec 13838 13767 13839
refl 14343
law 14348
subst 14346 14342 14264 14347 14349
+ 4112 13814
+ 6894 13836
= 14351 14352
+ 6897 8
+ 6897 1
+ 5 14355
= 14354 14356
all 14357
spec 34 4958 1894
spec 14358 13764 14359
spec 14353 13767 14360
subst 14341 14343 14265 14350 14361
refl 14337
law 14363
subst 14340 14336 14265 14362 14364
+ 4112 13807
+ 13785 13836
= 14366 14367
spec 14358 4291 14359
spec 14368 13943 14369
subst 14335 14337 14266 14365 14370
refl 14331
law 14372
subst 14334 14330 14266 14371 14373
+ 4112 13800
+ 4280 13836
= 14375 14376
spec 14358 64 14359
spec 14377 14257 14378
subst 14329 14331 14267 14374 14379
refl 14325
law 14381
subst 14328 14324 14267 14380 14382
+ 14183 1
+ 17 13836
= 14384 14385
spec 13065 4958 13066
spec 14386 14258 14387
subst 14263 14325 14268 14383 14388
subst 14263 14268 14181 14323 14389
* 51 13824
* 14250 13824
+ 14391 14392
* 51 14183
* 14253 14183
+ 14394 14395
= 14396 1
+ 13824 14392
+ 14183 14395
= 14399 14384
= 14395 1
+ 4291 13767
+ 14136 14402
+ 13785 13788
+ 14138 14404
= 14405 1
+ 13764 14402
+ 64 14407
+ 6894 14404
+ 4280 14409
= 14410 13800
+ 6894 13807
+ 13785 13814
= 14412 14413
+ 13875 1
+ 5 14415
= 13878 14416
all 14417
spec 34 13764 1894
spec 14418 4291 14419
spec 14414 13767 14420
refl 14408
law 14422
subst 14411 14407 14257 14421 14423
spec 14141 14402 14142
subst 14406 14408 14258 14424 14425
* 1030 13824
+ 14146 14427
* 5 14183
* 4284 14183
+ 14429 14430
= 14431 1
+ 14136 14427
+ 14138 14430
= 14434 14139
= 14430 1
* 1030 5
* 1030 4958
+ 14437 14438
* 4284 17
* 4284 4112
+ 14440 14441
= 14442 1
+ 4291 14438
+ 13785 14441
= 14445 13807
= 14441 1
* 112 4958
* 1 14448
* 127 4112
* 5 14450
= 14451 59
= 14450 1
* 421 112
* 4145 127
= 14455 1691
refl 14454
law 14457
subst 14456 421 4958 14155 14458
= 1 14455
* 4145 1
* 127 326
= 14461 14462
spec 6924 17 6925
spec 14463 112 14464
subst 14460 14454 14448 14465 14458
subst 14453 14454 13997 14459 14466
subst 14453 13997 13766 14008 14467
refl 14449
law 14469
subst 14452 14448 13766 14468 14470
spec 7678 4958 7679
subst 14447 14449 13767 14471 14472
refl 14444
law 14474
subst 14446 14438 13767 14473 14475
+ 1 14441
= 14442 14477
= 14440 1
* 1 148
* 5 146
= 14481 59
refl 14480
law 14483
subst 14482 148 4290 6913 14484
spec 7678 5 7679
subst 14479 14480 4291 14485 14486
refl 14439
law 14488
subst 14478 14437 4291 14487 14489
subst 14443 14444 14402 14476 14490
* 4284 25
+ 14440 7676
= 14492 14493
* 4948 8
* 4948 5
* 4948 1
+ 14496 14497
= 14495 14498
all 14499
spec 74 1030 1894
spec 14500 5 14501
spec 14494 4958 14502
subst 14436 14439 14402 14491 14503
refl 14433
law 14505
subst 14435 14427 14402 14504 14506
+ 1 14430
= 14431 14508
refl 14428
law 14510
subst 14509 14146 14136 14151 14511
subst 14432 14433 14403 14507 14512
* 14253 1
+ 59 7676
= 14514 14515
spec 79 1030 13236
spec 14516 13824 14517
subst 14401 14428 14403 14513 14518
subst 14401 14403 14258 14426 14519
refl 14398
law 14521
subst 14400 14392 14258 14520 14522
+ 1 14395
= 14396 14524
= 14394 1
* 51 4958
+ 233 14527
* 51 4112
+ 8895 14529
= 14530 1
+ 5 14527
+ 17 14529
= 14533 25
spec 56 4958 1894
refl 14532
law 14536
subst 14534 14527 4958 14535 14537
+ 1 14529
= 14530 14539
spec 56 5 1894
refl 14528
law 14542
subst 14540 233 5 14541 14543
subst 14531 14532 13824 14538 14544
* 51 25
+ 8895 55
= 14546 14547
* 51 8
+ 233 55
= 14549 14550
all 14551
spec 74 51 1894
spec 14552 5 14553
spec 14548 4958 14554
subst 14526 14528 13824 14545 14555
refl 14393
law 14557
subst 14525 14391 13824 14556 14558
subst 14397 14398 14259 14523 14559
* 14254 1
+ 55 14514
= 14561 14562
spec 13325 14250 13326
spec 14563 13824 14564
subst 14256 14393 14259 14560 14565
subst 14256 14259 14181 14390 14566
* 14251 517
* 14254 13760
= 14569 14561
refl 14568
law 14571
subst 14570 517 13824 14159 14572
* 1 13760
= 13761 14574
= 738 1
+ 14250 51
+ 14253 51
= 14578 1
+ 51 1030
+ 1 14580
+ 5 304
+ 51 8
= 14582 14583
spec 34 1 1894
spec 33 51 14585
spec 14584 1030 14586
+ 1030 51
+ 1 14588
+ 4284 51
+ 5 14590
= 14591 8
+ 4284 1
+ 1 4284
= 14593 14594
spec 15 1030 1894
spec 14595 51 14596
refl 14589
law 14598
subst 14592 14588 14580 14597 14599
+ 14253 1
+ 5 14593
= 14601 14602
spec 22 1030 13107
spec 14603 51 14604
subst 14579 14589 14581 14600 14605
subst 14579 14581 14251 14587 14606
s 14250
= 1 14578
+ 14250 0
s 14610
+ 14253 0
s 14612
= 14613 193
add0 14250
law 14615
refl 14611
law 14617
subst 14614 14610 14250 14616 14618
addS 14250 0
law 14620
subst 14579 14611 14608 14619 14621
refl 14577
law 14623
subst 14609 14577 14608 14622 14624
= 738 193
= 640 1
* 7741 1
* 7797 5
= 14629 1
+ 55 326
+ 233 6275
= 14632 1
+ 1 326
+ 5 6275
= 14635 8
refl 14634
law 14637
subst 14636 326 1030 7682 14638
+ 1 6275
= 14632 14640
refl 14631
law 14642
subst 14641 55 1 3925 14643
subst 14633 14634 14250 14639 14644
* 7797 1
+ 55 1097
= 14646 14647
spec 13325 112 13326
spec 14648 1 14649
subst 14630 14631 14250 14645 14650
= 640 64
refl 376
law 14653
subst 14652 371 7741 14129 14654
subst 14627 14628 14250 14651 14655
refl 516
law 14657
subst 14626 376 14250 14656 14658
subst 14576 14608 14577 14625 14659
subst 14576 14577 14251 14607 14660
refl 518
law 14662
subst 14575 516 14251 14661 14663
subst 14249 14568 14252 14573 14664
subst 14249 14252 14181 14567 14665
refl 519
law 14667
subst 14248 518 14181 14666 14668
subst 13763 14182 13773 14247 14669
subst 13763 13773 523 14177 14670
gen 14671
gen 14672
gen 14673
gen 14674
mp 528 13759 14675
intro 14676
imp 495 12528
all 14678
imp 14679 89
all 14680
imp 14681 89
imp 204 14682
all 14683
spec 14683 1 1894
spec 92 1 1894
mp 92 14685 14686
intro 14687
imp 375 12528
all 14689
imp 14690 89
all 14691
imp 14692 89
imp 451 14693
imp 14683 14694
all 14695
= 7 0
imp 14697 89
all 14698
imp 14699 89
imp 14700 506
all 14701
imp 14702 89
all 14703
imp 14704 89
imp 97 14705
ind 14683
* 6 112
s 14708
* 14709 1
* 253 0
s 14711
= 14710 14712
imp 14713 89
all 14714
imp 14715 89
imp 14700 14716
all 14717
spec 14703 0 1894
spec 181 1 1894
imp 97 186
imp 251 14721
= 737 17
imp 14723 89
all 14724
imp 14725 89
imp 108 9001
imp 14726 14727
all 14728
spec 125 193 1894
spec 14729 0 14730
spec 14722 1 14731
mp 14700 14732 1894
spec 97 1 1894
mp 97 14733 14734
mp 180 14720 14735
intro 14736
dne 14737
intro 14738
gen 14739
mp 14718 14719 14740
intro 14741
intro 14742
mp 14706 14707 14743
spec 11723 5 11724
mp 102 14745 11726
mp 451 14746 1894
mp 204 1894 14747
= 7 633
imp 14749 89
all 14750
imp 14751 89
* 11211 17
s 14753
= 12538 14754
imp 14755 89
all 14756
imp 14757 89
imp 14752 14758
all 14759
imp 14760 89
all 14761
imp 14762 89
* 456 5
= 14764 12734
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
= 113 112
imp 14771 89
all 14772
imp 14773 89
* 586 5
= 14775 12745
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 12519 14782
imp 12673 14783
imp 11209 14784
imp 8566 14785
imp 10784 5602
imp 317 14787
all 14788
* 757 5
s 12770
= 14790 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 451 14798
imp 11332 14799
imp 14789 14800
imp 4042 14801
all 14802
imp 436 5623
imp 317 14804
all 14805
* 790 5
* 10505 1
s 14808
= 14807 14809
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 451 14816
imp 447 14817
imp 14806 14818
imp 3026 14819
all 14820
all 14821
spec 472 112 1894
spec 14822 17 14823
spec 14803 17 14824
spec 14786 5 14825
mp 432 14826 1894
mp 443 14827 1894
spec 92 17 1894
mp 14774 14828 14829
mp 812 14830 1894
= 7 635
imp 14832 89
all 14833
imp 14834 89
* 12875 17
s 14836
= 12907 14837
imp 14838 89
all 14839
imp 14840 89
imp 14835 14841
all 14842
imp 14843 89
all 14844
imp 14845 89
= 7 861
imp 14847 89
all 14848
imp 14849 89
* 11476 1
* 11507 17
s 14852
= 14851 14853
imp 14854 89
all 14855
imp 14856 89
imp 14850 14857
all 14858
imp 14859 89
all 14860
imp 14861 89
* 127 14837
+ 14863 17
* 12875 14864
s 14865
= 12907 14866
imp 14867 89
all 14868
imp 14869 89
imp 14835 14870
all 14871
* 17 12734
+ 14873 1
spec 14860 14874 1894
* 790 1
= 14876 5
imp 14877 89
all 14878
imp 14879 89
s 12984
* 12587 14881
* 112 14881
+ 14883 5
* 11211 14884
s 14885
= 1 14866
* 12875 1
s 14888
* 127 14889
+ 14890 1
* 12875 14891
s 14892
* 12877 14889
= 14893 14894
* 11507 1
s 14896
* 5 14897
+ 14898 1
* 11507 14899
s 14900
* 11507 5
s 14902
* 14903 14897
= 14901 14904
all 14905
spec 483 11211 1894
spec 14906 112 14907
spec 14895 5 14908
refl 14886
law 14910
subst 14887 14886 14882 14909 14911
imp 3637 89
* 12877 14837
= 12907 14914
imp 14915 89
all 14916
imp 14917 89
* 11507 267
s 14919
= 14876 14920
imp 14921 89
all 14922
imp 14923 89
* 14920 5
= 14876 14925
imp 14926 89
all 14927
imp 14928 89
imp 14924 14929
= 12827 17
imp 14931 89
all 14932
imp 14933 89
= 12827 69
imp 14935 89
all 14936
imp 14937 89
imp 14934 14938
all 14939
* 193 584
s 14941
spec 337 14942 1894
spec 14940 12587 14943
spec 14930 14881 14944
= 7 267
imp 14946 89
all 14947
imp 14948 89
= 14851 14920
imp 14950 89
all 14951
imp 14952 89
imp 12904 14953
spec 14954 1 1894
spec 209 127 12471
spec 340 1 1894
spec 339 127 14957
mp 14835 14958 1894
mp 5580 14956 14959
mp 14913 14960 1894
mp 14949 14955 14961
mp 12911 14945 14962
mp 14918 1894 14963
intro 14964
* 11507 112
s 14966
* 14920 14967
= 14851 14968
imp 14969 89
all 14970
imp 14971 89
subst 1667 1 127 1894 3152
* 861 762
s 14974
* 14975 1
= 14976 5
imp 14977 89
all 14978
imp 14979 89
* 14881 12587
= 1 14914
* 12877 1
* 1 12877
= 14983 14984
spec 66 12587 1894
spec 14985 14881 14986
refl 14882
law 14988
subst 14982 14882 14981 14987 14989
* 10475 1
= 14991 14837
imp 14992 89
all 14993
imp 14994 89
= 14976 14967
imp 14996 89
all 14997
imp 14998 89
* 14967 5
= 14976 15000
imp 15001 89
all 15002
imp 15003 89
imp 14999 15004
* 1399 795
s 15006
* 15007 1
= 15008 17
imp 15009 89
all 15010
imp 15011 89
= 15008 69
imp 15013 89
all 15014
imp 15015 89
imp 15012 15016
all 15017
spec 337 10446 1894
spec 15018 14881 15019
spec 15005 12587 15020
* 10446 17
= 15022 14881
spec 14993 17 1894
mp 15023 15024 1894
intro 15025
mp 14995 15021 15026
subst 14980 14981 14882 14990 15027
subst 14972 127 1 14973 15028
mp 14918 1894 15029
intro 15030
mp 14913 14965 15031
intro 15032
dne 15033
subst 14880 14882 14886 14912 15034
intro 15035
gen 15036
mp 14872 14875 15037
intro 15038
mp 14862 1894 15039
intro 15040
gen 15041
mp 14767 1894 15042
intro 15043
dne 15044
mp 14846 1894 15045
intro 15046
gen 15047
mp 14770 14831 15048
intro 15049
dne 15050
mp 14763 1894 15051
intro 15052
gen 15053
mp 14681 14748 15054
intro 15055
dne 15056
intro 15057
intro 15058
gen 15059
mp 14696 14744 15060
mp 14684 14688 15061
intro 15062
intro 15063
gen 15064
gen 15065
mp 515 14677 15066
intro 15067
s 148
* 17 15069
+ 15070 5
* 112 15071
s 15072
= 15073 1
* 17 17
* 5 15075
* 1 15076
+ 1178 4280
+ 15077 15078
+ 51 15079
s 421
* 15081 15069
= 1 15082
= 15082 1
+ 51 4280
+ 51 1178
* 15085 15086
+ 51 4958
+ 51 4290
* 15088 15089
= 15090 1
+ 15077 4280
+ 15086 15092
* 5 13766
+ 15094 4958
+ 15089 15095
= 15096 1
+ 1178 15092
+ 51 15098
+ 4290 15095
+ 51 15100
= 15101 304
+ 15094 1
+ 4290 15103
+ 4290 1
+ 15094 15105
= 15104 15106
+ 3202 8
+ 3202 1
+ 5 15109
= 15108 15110
all 15111
spec 34 1178 1894
spec 15112 15077 15113
spec 15107 4280 15114
refl 15099
law 15116
subst 15102 15098 15079 15115 15117
+ 15089 1
+ 51 15105
= 15119 15120
+ 13321 1
= 15122 14583
all 15123
spec 23 51 1894
spec 15124 1178 15125
spec 15121 15092 15126
subst 15097 15099 15080 15118 15127
* 51 15086
* 4280 15086
+ 15129 15130
* 51 15089
* 4958 15089
+ 15132 15133
= 15134 1
+ 15086 15130
+ 15089 15133
= 15137 15119
= 15133 1
+ 4280 15077
+ 4958 1
+ 1 4958
= 15141 15142
spec 15 4280 1894
spec 15143 15077 15144
* 4280 1178
+ 14065 15146
* 4958 51
* 4958 4290
+ 15148 15149
= 15150 1
+ 4280 15146
+ 4958 15149
= 15153 15141
= 15149 1
* 1 15075
* 5 15156
* 5 13765
* 17 15158
= 15159 1
* 64 15075
spec 4296 15075 4298
* 59 15075
* 69 13765
* 1 13765
= 15164 15165
refl 15163
law 15167
subst 15166 59 64 4305 15168
= 1 15164
spec 84 15075 4315
subst 15170 15163 15157 15171 15168
subst 15160 15163 15161 15169 15172
subst 15160 15161 15077 15162 15173
* 17 1178
* 5 15175
* 112 4290
* 17 15177
= 15178 70
= 15177 1
* 1178 17
* 4290 1
* 5 326
= 15182 15183
spec 85 17 4297
spec 15184 17 15185
* 70 17
* 148 112
= 15188 1030
spec 4952 1 4953
refl 15187
law 15191
subst 15189 70 1178 15190 15192
= 1 15188
spec 14005 1 14006
spec 4312 17 15195
subst 15194 15187 15175 15196 15192
subst 15180 15187 15181 15193 15197
subst 15180 15181 15156 15186 15198
refl 15176
law 15200
subst 15179 15175 15156 15199 15201
* 17 326
= 14086 15203
spec 4313 17 4314
spec 15204 1178 15205
subst 15155 15176 15157 15202 15206
subst 15155 15157 15077 15174 15207
refl 15152
law 15209
subst 15154 15146 15077 15208 15210
+ 1 15149
= 15150 15212
spec 53 4280 1894
refl 15147
law 15215
subst 15213 14065 4280 15214 15216
subst 15151 15152 15140 15211 15217
* 4958 304
+ 15148 14086
= 15219 15220
* 4112 8
+ 6896 14002
= 15222 15223
all 15224
spec 74 4280 1894
spec 15225 51 15226
spec 15221 1178 15227
subst 15139 15147 15140 15218 15228
subst 15139 15140 15092 15145 15229
refl 15136
law 15231
subst 15138 15130 15092 15230 15232
+ 1 15133
= 15134 15234
= 15132 1
* 51 1178
+ 3559 15237
* 51 4290
+ 3559 15239
= 15240 1
+ 51 15237
+ 51 15239
= 15243 304
spec 56 1178 1894
refl 15242
law 15246
subst 15244 15237 1178 15245 15247
+ 1 15239
= 15240 15249
refl 15238
law 15251
subst 15250 3559 51 3560 15252
subst 15241 15242 15086 15248 15253
* 51 304
+ 3559 55
= 15255 15256
spec 14552 51 14553
spec 15257 1178 15258
subst 15236 15238 15086 15254 15259
refl 15131
law 15261
subst 15235 15129 15086 15260 15262
subst 15135 15136 15093 15233 15263
* 15088 1
+ 55 14086
= 15265 15266
spec 13325 4280 13326
spec 15267 15086 15268
subst 15091 15131 15093 15264 15269
subst 15091 15093 15080 15128 15270
* 15085 474
* 15088 15069
= 15273 15265
= 15069 1
+ 1178 51
+ 1 4290
= 15105 15277
spec 15 1178 1894
spec 15278 51 15279
s 1178
+ 4290 51
= 1 15282
= 15282 1
+ 1178 0
s 15285
+ 4290 0
s 15287
= 15288 193
add0 1178
law 15290
refl 15286
law 15292
subst 15289 15285 1178 15291 15293
addS 1178 0
law 15295
subst 15284 15286 15281 15294 15296
refl 15276
law 15298
subst 15283 15276 15281 15297 15299
= 15069 193
refl 474
law 15302
subst 15301 70 1178 15190 15303
subst 15275 15281 15276 15300 15304
subst 15275 15276 15086 15280 15305
refl 15272
law 15307
subst 15274 474 15086 15306 15308
* 1 15069
= 15082 15310
= 15081 1
+ 4280 51
spec 15143 51 15144
s 4280
+ 4958 51
= 1 15316
= 15316 1
+ 4280 0
s 15319
+ 4958 0
s 15321
= 15322 193
add0 4280
law 15324
refl 15320
law 15326
subst 15323 15319 4280 15325 15327
addS 4280 0
law 15329
subst 15318 15320 15315 15328 15330
refl 15313
law 15332
subst 15317 15313 15315 15331 15333
= 15081 193
refl 479
law 15336
subst 15335 69 4280 4954 15337
subst 15312 15315 15313 15334 15338
subst 15312 15313 15085 15314 15339
refl 480
law 15341
subst 15311 479 15085 15340 15342
subst 15084 15272 15087 15309 15343
subst 15084 15087 15080 15271 15344
subst 15083 480 15080 15345 15342
+ 15079 51
+ 4290 4958
+ 15094 15348
+ 15349 51
= 15350 1
+ 51 15078
+ 15077 15352
+ 15094 304
+ 51 15103
= 15354 15355
* 17 13787
+ 15357 8
+ 15357 1
+ 5 15359
= 15358 15360
all 15361
spec 34 15077 1894
spec 15362 51 15363
spec 15356 15078 15364
+ 15078 51
+ 15077 15366
+ 15348 51
+ 15094 15368
= 15369 15103
= 15368 1
+ 1178 15085
+ 4290 304
= 15373 15120
spec 15112 51 15113
spec 15374 4280 15375
+ 1178 15313
+ 4290 15316
= 15378 15105
refl 15377
law 15380
subst 15379 15313 15085 15314 15381
+ 15348 1
+ 4290 15141
= 15383 15384
+ 3202 5
+ 15386 1
= 15387 15108
all 15388
spec 23 1178 1894
spec 15389 4280 15390
spec 15385 51 15391
subst 15371 15377 15372 15382 15392
subst 15371 15372 15352 15376 15393
refl 15367
law 15395
subst 15370 15366 15352 15394 15396
+ 15349 1
+ 15094 15383
= 15398 15399
+ 15357 5
+ 15401 1
= 15402 15358
all 15403
spec 23 15077 1894
spec 15404 15078 15405
spec 15400 51 15406
subst 15351 15367 15353 15397 15407
subst 15351 15353 15080 15365 15408
s 15079
= 1 15350
+ 15079 0
s 15412
+ 15349 0
s 15414
= 15415 193
add0 15079
law 15417
refl 15413
law 15419
subst 15416 15412 15079 15418 15420
addS 15079 0
law 15422
subst 15351 15413 15410 15421 15423
refl 15347
law 15425
subst 15411 15347 15410 15424 15426
= 15073 193
= 15072 1
* 1 4280
+ 15430 5
+ 1 15431
* 17 15432
* 5 4958
+ 15434 17
+ 5 15435
* 112 15436
= 15437 1
* 17 15431
+ 70 15439
* 112 15435
+ 148 15441
= 15442 1
+ 1178 15439
+ 4290 15441
= 15445 15105
= 15441 1
* 17 15430
+ 15448 69
* 112 15434
+ 15450 421
= 15451 1
+ 15077 69
+ 15094 421
= 15454 15103
refl 15453
law 15456
subst 15455 69 4280 4954 15457
+ 1 421
= 15451 15459
= 15450 1
* 17 4280
* 1 15462
* 5 14448
= 15464 59
= 14448 1
* 4280 17
spec 15204 17 15205
* 69 17
= 14454 1030
refl 15469
law 15471
subst 15470 69 4280 4954 15472
= 1 14454
* 112 70
= 1361 15475
spec 14005 5 14006
spec 15476 17 15477
subst 15474 15469 15462 15478 15472
subst 15466 15469 15467 15473 15479
subst 15466 15467 15076 15468 15480
refl 15463
law 15482
subst 15465 15462 15076 15481 15483
* 1178 4280
spec 15184 4280 15185
* 70 4280
* 148 4958
= 15488 13764
refl 15487
law 15490
subst 15489 70 1178 15190 15491
= 1 15488
spec 4312 4280 15195
subst 15493 15487 15448 15494 15491
subst 15461 15487 15485 15492 15495
subst 15461 15485 15463 15486 15496
subst 15461 15463 15077 15484 15497
refl 15449
law 15499
subst 15460 15448 15077 15498 15500
subst 15452 15453 15092 15458 15501
+ 15434 1
* 112 15503
+ 15450 326
= 15504 15505
spec 13975 15430 13976
spec 15506 5 15507
subst 15447 15449 15092 15502 15508
refl 15444
law 15510
subst 15446 15439 15092 15509 15511
+ 1 15441
= 15442 15513
refl 15440
law 15515
subst 15514 70 1178 15190 15516
subst 15443 15444 15098 15512 15517
spec 13975 1 13976
spec 13173 15431 15519
subst 15438 15440 15098 15518 15520
subst 15438 15098 15079 15115 15521
= 15072 326
= 15071 1
+ 15431 1
+ 15435 5
= 15526 1
+ 15430 13
+ 15434 8
+ 5 15503
= 15529 15530
* 17 4112
+ 15532 8
+ 15532 1
+ 5 15534
= 15533 15535
all 15536
spec 34 15430 1894
spec 15537 1 15538
spec 15531 5 15539
+ 15430 8
+ 15434 18
= 15542 15503
refl 15541
law 15544
subst 15543 8 13 13363 15545
+ 15435 1
+ 15434 25
= 15547 15548
+ 15532 5
+ 15550 1
= 15551 15533
all 15552
spec 23 15430 1894
spec 15553 5 15554
spec 15549 1 15555
subst 15527 15541 15528 15546 15556
subst 15527 15528 15432 15540 15557
= 15071 13
= 15070 1
* 5 15086
* 17 15089
= 15562 1
+ 5 15430
spec 12497 15430 12498
* 5 1178
+ 1845 15566
* 17 4290
+ 13160 15568
= 15569 1
+ 5 15566
+ 17 15568
= 15572 25
= 15568 1
* 64 17
spec 4296 17 4298
* 59 17
* 69 112
= 15578 1030
refl 15577
law 15580
subst 15579 59 64 4305 15581
= 1 15578
spec 84 17 4315
subst 15583 15577 15566 15584 15581
subst 15574 15577 15575 15582 15585
subst 15574 15575 15430 15576 15586
refl 15571
law 15588
subst 15573 15566 15430 15587 15589
+ 1 15568
= 15569 15591
refl 15567
law 15593
subst 15592 1845 5 7481 15594
subst 15570 15571 15564 15590 15595
spec 13189 1178 13190
subst 15563 15567 15564 15596 15597
subst 15563 15564 15431 15565 15598
= 15070 70
refl 475
law 15601
subst 15600 474 15086 15306 15602
subst 15560 15561 15431 15599 15603
refl 476
law 15605
subst 15559 475 15431 15604 15606
subst 15524 15525 15432 15558 15607
refl 477
law 15609
subst 15523 476 15432 15608 15610
subst 15429 15433 15079 15522 15611
refl 478
law 15613
subst 15428 477 15079 15612 15614
subst 15074 15410 15347 15427 15615
subst 15074 15347 15080 15409 15616
subst 15074 15080 480 15346 15617
gen 15618
gen 15619
gen 15620
mp 484 15068 15621
intro 15622
* 9824 5
* 10446 1
s 15625
= 15624 15626
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
= 58 267
imp 15634 89
all 15635
spec 11208 193 1894
spec 308 1 1894
mp 308 15637 15638
= 113 127
imp 15640 89
all 15641
imp 15642 89
imp 707 186
imp 11067 15644
spec 14729 17 14730
spec 15645 112 15646
+ 193 5
= 15648 17
spec 493 5 1894
+ 6 17
= 15651 1
+ 51 13
+ 168 5
= 1 15654
= 15654 1
+ 7739 5
= 15657 1
+ 51 18
= 15659 304
refl 14583
law 15661
subst 15660 8 13 13363 15662
+ 7739 1
+ 51 25
= 15664 15665
spec 15124 5 15125
spec 15666 1 15667
subst 15658 14583 15653 15663 15668
= 15654 13
= 168 1
+ 5 51
spec 12497 51 12498
= 1 7767
= 7767 1
+ 5 0
s 15676
= 7775 193
add0 5
law 15679
refl 15677
law 15681
subst 15678 15676 5 15680 15682
addS 5 0
law 15684
subst 15675 15677 6 15683 15685
refl 15672
law 15687
subst 15674 15672 6 15686 15688
subst 15671 15672 13321 15673 15689
refl 7
law 15691
subst 15670 6 13321 15690 15692
subst 15656 15122 15653 15669 15693
subst 15655 7 15653 15694 15692
+ 304 5
spec 15124 1 15125
spec 15123 5 15697
= 15651 42
= 6 1
+ 1 51
spec 15 1 1894
spec 14 51 15702
= 1 15672
= 15672 1
+ 1 0
s 15706
= 15677 193
add0 1
law 15709
refl 15707
law 15711
subst 15708 15706 1 15710 15712
addS 1 0
law 15714
subst 15705 15707 193 15713 15715
refl 15701
law 15717
subst 15704 15701 193 15716 15718
subst 15700 15701 304 15703 15719
refl 15648
law 15721
subst 15699 193 304 15720 15722
subst 15652 15696 15653 15698 15723
subst 15652 15653 7 15695 15724
subst 15652 7 17 1894 15725
mp 15649 15650 15726
intro 15727
mp 495 15647 15728
mp 15643 15729 1894
mp 12519 15639 15730
* 11354 5
s 14991
= 15732 15733
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
* 9824 1
* 9823 9823
* 9823 15742
s 15743
= 15741 15744
imp 15745 89
all 15746
= 304 9823
imp 15748 89
all 15749
imp 15750 89
spec 419 452 1894
= 304 640
imp 15753 89
all 15754
imp 15755 89
imp 317 15756
imp 12681 15757
spec 324 168 1894
spec 15758 267 15759
mp 12677 15760 12712
mp 4042 15761 1894
mp 15751 15752 15762
* 635 762
s 15764
* 15765 5
s 14976
= 15766 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
* 633 17
* 633 11353
* 15775 15776
+ 15777 5
* 11354 15778
= 15779 15733
imp 15780 89
all 15781
imp 15782 89
* 371 9823
* 1864 15784
+ 15785 1
spec 15772 15786 1894
* 9824 15786
* 10446 15785
s 15789
= 15788 15790
spec 15781 15785 1894
= 15779 1
* 9824 15785
+ 15794 15741
* 11354 15777
+ 15796 15732
= 15797 1
+ 15794 15744
* 11353 11353
* 11353 15800
s 15801
+ 15796 15802
= 15803 1
* 585 15785
s 15805
+ 15794 15806
* 10384 15777
s 15808
+ 15796 15809
= 15810 1
+ 9824 585
* 15812 15785
s 15813
+ 11354 10384
* 15815 15777
s 15816
* 1 15777
s 15818
= 15817 15819
= 1 10475
= 10475 1
+ 371 168
* 15823 584
s 15824
+ 633 371
* 15826 591
s 15827
= 15828 1
+ 9823 585
s 15830
= 1 15815
+ 11354 1
+ 11353 1
s 15834
= 15833 15835
spec 11 9823 1894
spec 15836 585 15837
refl 15812
law 15839
subst 15832 15812 15831 15838 15840
= 15828 193
* 15826 1
+ 643 376
= 15843 15844
+ 635 5
* 15846 1
+ 11947 59
= 15847 15848
all 15849
spec 80 371 1894
spec 15850 168 15851
spec 15845 584 15852
refl 15825
law 15854
subst 15842 15824 15830 15853 15855
subst 15829 15831 15812 15841 15856
s 2707
= 10475 15858
+ 371 17
s 15860
= 1 15826
addS 371 17
law 15863
refl 15823
law 15865
subst 15862 15823 15861 15864 15866
= 635 193
+ 633 112
= 1 15869
refl 15860
law 15871
subst 15870 15860 127 1894 15872
refl 633
law 15874
subst 15868 127 15860 15873 15875
subst 13332 15861 15823 15867 15876
refl 10446
law 15878
subst 15859 633 15823 15877 15879
subst 15822 15825 15812 15857 15880
subst 15821 10446 15812 15881 15879
refl 15814
law 15883
subst 15820 15812 10446 15882 15884
+ 15794 15805
s 15886
+ 15796 15808
s 15888
= 15889 193
= 1 15816
* 15815 1
* 11354 1
* 10384 1
+ 15893 15894
= 15892 15895
+ 15765 5
* 15897 1
* 15765 1
+ 15899 59
= 15898 15900
all 15901
spec 80 9824 1894
spec 15902 585 15903
spec 15896 15785 15904
refl 15813
law 15906
subst 15891 15813 15886 15905 15907
refl 15887
law 15909
subst 15890 15886 15813 15908 15910
addS 15794 15805
law 15912
subst 15811 15887 15814 15911 15913
subst 15811 15814 15790 15885 15914
+ 15796 193
= 15803 15916
= 1 15808
= 15808 1
* 168 1864
* 584 15784
* 15920 15921
* 591 15776
* 1 15923
= 15924 15801
* 371 15775
= 1 15926
= 15926 1
* 168 5
* 371 15929
* 371 17
* 633 15931
= 15932 643
refl 15930
law 15934
subst 15933 15929 584 1894 15935
+ 15434 4290
+ 4280 15937
+ 5 15938
= 1 15932
= 15932 1
+ 5 4280
* 7741 15942
* 7797 13768
= 15944 1
+ 15942 15937
+ 13768 1
+ 17 15141
= 15947 15948
spec 13065 4280 13066
spec 15949 15937 15950
* 51 15942
* 112 15942
+ 15952 15953
* 51 13768
* 127 13768
+ 15955 15956
= 15957 1
+ 15942 15953
+ 13768 15956
= 15960 15947
= 15956 1
+ 4290 15434
+ 1 3202
= 15109 15964
spec 15 4290 1894
spec 15965 15434 15966
* 112 4280
+ 148 15968
* 127 4958
+ 146 15970
= 15971 1
+ 4290 15968
+ 3202 15970
= 15974 15109
= 15970 1
* 5 421
* 17 4145
= 15978 70
refl 15977
law 15980
subst 15979 421 4958 14155 15981
* 4290 17
spec 6906 17 6907
* 148 17
* 146 112
= 15986 1030
refl 15985
law 15988
subst 15987 148 4290 6913 15989
= 1 15986
spec 6919 17 6926
subst 15991 15985 15968 15992 15989
subst 15976 15985 15983 15990 15993
subst 15976 15983 15977 15984 15994
subst 15976 15977 15434 15982 15995
refl 15973
law 15997
subst 15975 15968 15434 15996 15998
+ 1 15970
= 15971 16000
refl 15969
law 16002
subst 16001 148 4290 6913 16003
subst 15972 15973 15963 15999 16004
* 127 25
+ 146 1097
= 16006 16007
* 267 8
+ 6920 1191
= 16009 16010
all 16011
spec 74 112 1894
spec 16012 5 16013
spec 16008 4280 16014
subst 15962 15969 15963 16005 16015
subst 15962 15963 15937 15967 16016
refl 15959
law 16018
subst 15961 15953 15937 16017 16019
+ 1 15956
= 15957 16021
= 15955 1
* 51 4280
+ 233 16024
+ 8895 14527
= 16026 1
+ 5 16024
+ 17 14527
= 16029 25
spec 56 4280 1894
refl 16028
law 16032
subst 16030 16024 4280 16031 16033
+ 1 14527
= 16026 16035
refl 16025
law 16037
subst 16036 233 5 14541 16038
subst 16027 16028 15942 16034 16039
spec 14548 4280 14554
subst 16023 16025 15942 16040 16041
refl 15954
law 16043
subst 16022 15952 15942 16042 16044
subst 15958 15959 15946 16020 16045
spec 14648 15942 14649
subst 15945 15954 15946 16046 16047
subst 15945 15946 15939 15951 16048
* 7741 15929
* 7797 15931
= 16051 14646
= 15931 1
* 7739 5
* 7741 17
= 16055 1
+ 233 69
+ 8895 421
= 16058 1
+ 5 69
+ 17 421
= 16061 25
refl 16060
law 16063
subst 16062 69 4280 4954 16064
= 16058 15459
refl 16057
law 16067
subst 16066 233 5 14541 16068
subst 16059 16060 15942 16065 16069
= 14628 14631
spec 13325 17 13326
spec 16071 5 16072
subst 16056 16057 15942 16070 16073
= 15931 1178
refl 15929
law 16076
subst 16075 168 7739 7787 16077
subst 16053 16054 15942 16074 16078
refl 16050
law 16080
subst 16052 15929 15942 16079 16081
* 1 15931
= 15932 16083
subst 16084 371 7741 14129 15935
subst 15941 16050 15943 16082 16085
subst 15941 15943 15939 16049 16086
subst 15940 15930 15939 16087 15935
+ 5 4290
* 7739 16089
+ 17 3202
* 7741 16091
= 16092 1
+ 4280 15434
+ 16089 16094
+ 4958 15532
+ 16091 16096
= 16097 1
+ 4290 16094
+ 5 16099
+ 3202 16096
+ 17 16101
= 16102 25
= 16101 1
+ 4280 15963
+ 3202 15532
+ 4958 16106
= 16107 15141
refl 16105
law 16109
subst 16108 15963 15937 15967 16110
+ 3202 15141
+ 4958 15109
= 16112 16113
+ 869 8
+ 869 1
+ 5 16116
= 16115 16117
all 16118
spec 34 4290 1894
spec 16119 4280 16120
spec 16114 15434 16121
subst 16104 16105 15938 16111 16122
refl 16100
law 16124
subst 16103 16099 15938 16123 16125
+ 16091 1
+ 17 15109
= 16127 16128
spec 13065 4290 13066
spec 16129 16094 16130
subst 16098 16100 15939 16126 16131
* 51 16089
* 17 16089
+ 16133 16134
* 51 16091
* 112 16091
+ 16136 16137
= 16138 1
+ 16089 16134
+ 16091 16137
= 16141 16127
= 16137 1
+ 69 15568
* 112 3202
+ 421 16145
= 16146 1
+ 4280 15568
+ 4958 16145
= 16149 15141
= 16145 1
* 4280 112
spec 15204 112 15205
* 421 127
= 16154 1691
refl 15578
law 16156
subst 16155 69 4280 4954 16157
= 1 16154
spec 15476 112 15477
subst 16159 15578 15568 16160 16157
subst 16151 15578 16152 16158 16161
subst 16151 16152 15434 16153 16162
refl 16148
law 16164
subst 16150 15568 15434 16163 16165
+ 1 16145
= 16146 16167
refl 16144
law 16169
subst 16168 69 4280 4954 16170
subst 16147 16148 16094 16166 16171
* 112 25
+ 421 326
= 16173 16174
spec 13975 5 13976
spec 16175 4290 16176
subst 16143 16144 16094 16172 16177
refl 16140
law 16179
subst 16142 16134 16094 16178 16180
+ 1 16137
= 16138 16182
= 16136 1
+ 233 15239
* 51 3202
+ 8895 16186
= 16187 1
+ 5 15239
+ 17 16186
= 16190 25
spec 56 4290 1894
refl 16189
law 16193
subst 16191 15239 4290 16192 16194
+ 1 16186
= 16187 16196
refl 16185
law 16198
subst 16197 233 5 14541 16199
subst 16188 16189 16089 16195 16200
spec 14548 4290 14554
subst 16184 16185 16089 16201 16202
refl 16135
law 16204
subst 16183 16133 16089 16203 16205
subst 16139 16140 16095 16181 16206
spec 16071 16089 16072
subst 16093 16135 16095 16207 16208
subst 16093 16095 15939 16132 16209
* 7739 1864
* 7741 15775
= 16212 14628
= 15775 1
* 7741 5
* 7797 17
= 16216 1
+ 233 148
+ 8895 146
= 16219 1
+ 5 148
+ 17 146
= 16222 25
refl 16221
law 16224
subst 16223 148 4290 6913 16225
+ 1 146
= 16219 16227
refl 16218
law 16229
subst 16228 233 5 14541 16230
subst 16220 16221 16089 16226 16231
spec 14648 5 14649
subst 16217 16218 16089 16232 16233
= 15775 1178
refl 1864
law 16236
subst 16235 371 7741 14129 16237
subst 16214 16215 16089 16234 16238
refl 16211
law 16240
subst 16213 1864 16089 16239 16241
* 1 15775
= 15926 16243
refl 15920
law 16245
subst 16244 168 7739 7787 16246
subst 15928 16211 16090 16242 16247
subst 15928 16090 15939 16210 16248
subst 15928 15939 15930 16088 16249
subst 15928 15930 9823 15936 16250
subst 15927 15920 9823 16251 16246
* 11353 1
= 16253 15801
= 1 15923
= 15923 1
* 584 371
* 16257 9823
* 591 633
* 16259 11353
* 1 11353
= 16260 16261
= 1946 2707
spec 66 584 1894
spec 16263 371 16264
refl 16258
law 16266
subst 16262 16257 9823 16265 16267
= 1 16260
* 16259 1
* 591 643
= 16270 16271
* 762 5
* 16273 1
* 762 59
= 16274 16275
all 16276
spec 86 584 1894
spec 16277 371 16278
spec 16272 9823 16279
subst 16269 16258 15921 16280 16267
subst 16256 16258 15742 16268 16281
refl 15921
law 16283
subst 16255 15921 15742 16282 16284
refl 15743
law 16286
subst 16254 15742 15921 16285 16287
subst 15925 9823 15920 16252 16288
* 15775 1
* 10384 16290
* 15926 1946
= 16291 16292
* 10430 59
* 640 2018
= 16294 16295
all 16296
* 8809 59
* 1003 70
= 16298 16299
all 16300
all 16301
spec 427 168 1894
spec 16302 584 16303
spec 16297 1864 16304
spec 16293 15784 16305
subst 15919 15922 15743 16289 16306
refl 15805
law 16308
subst 15918 15805 15743 16307 16309
refl 15799
law 16311
subst 15917 15743 15805 16310 16312
subst 15804 15807 15790 15915 16313
+ 15796 1
= 15797 16315
refl 15795
law 16317
subst 16316 15741 15744 1894 16318
subst 15798 15799 15790 16314 16319
+ 15777 1
* 11354 16321
+ 15796 15893
= 16322 16323
* 15765 8
+ 15766 15899
= 16325 16326
all 16327
spec 74 9824 1894
spec 16328 15785 16329
spec 16324 1 16330
subst 15793 15795 15790 16320 16331
mp 15791 15792 16332
intro 16333
mp 15783 15787 16334
intro 16335
mp 15774 1894 16336
intro 16337
gen 16338
mp 15747 15763 16339
intro 16340
dne 16341
mp 15740 1894 16342
intro 16343
gen 16344
mp 15636 15731 16345
intro 16346
dne 16347
mp 15633 1894 16348
intro 16349
gen 16350
mp 450 1894 16351
intro 16352
dne 16353
intro 16354
intro 16355
intro 16356
intro 16357
gen 16358
gen 16359
gen 16360
gen 16361
mp 473 15623 16362
intro 16363
* 4145 69
= 16365 1
* 112 83
* 112 69
* 127 16368
= 16369 1
* 112 4295
* 146 148
= 1 16372
spec 6919 70 6926
refl 423
law 16375
subst 16373 423 16371 16374 16376
= 16369 1097
= 16368 1
* 17 148
= 1 16380
= 16380 1
= 16380 70
refl 4295
law 16384
subst 16383 70 1178 15190 16385
subst 16382 15566 15430 15587 16386
subst 16381 4295 15430 16387 16385
* 17 64
= 15968 1
* 1 69
= 15977 59
refl 16391
law 16393
subst 16392 69 4280 4954 16394
* 1178 5
spec 15184 5 15185
* 70 5
= 15985 1178
refl 16398
law 16400
subst 16399 70 1178 15190 16401
= 1 15985
spec 4312 5 15195
subst 16403 16398 16389 16404 16401
subst 16390 16398 16396 16402 16405
subst 16390 16396 16391 16397 16406
subst 16390 16391 15430 16395 16407
= 16368 326
refl 83
law 16410
subst 16409 59 64 4305 16411
subst 16379 16389 15430 16408 16412
subst 16379 15430 4295 16388 16413
refl 16367
law 16415
subst 16378 83 4295 16414 16416
subst 16370 16371 423 16377 16417
spec 14463 59 14464
subst 16366 16367 423 16418 16419
gen 16420
gen 16421
gen 16422
gen 16423
mp 428 16364 16424
intro 16425
spec 410 1 1894
mp 317 16427 1894
* 168 1
* 17 15075
s 16430
= 16429 16431
imp 16432 89
all 16433
imp 16434 89
s 59
* 6 16436
= 16437 414
spec 16433 16436 1894
s 64
* 193 16440
* 1 1
* 1 16442
s 16443
= 16441 16444
subst 1760 5 193 1894 3919
* 6 5
s 16447
* 10064 16448
= 16449 1
+ 16442 16443
+ 16442 16451
+ 16442 16452
+ 1 16453
+ 1 16454
+ 1 16455
+ 51 16456
+ 51 16457
* 193 193
* 193 16459
s 16460
* 6 6
* 6 16462
s 16463
= 1 16464
= 16464 1
+ 16457 51
+ 412 413
+ 412 16468
+ 412 16469
+ 5 16470
+ 5 16471
+ 5 16472
+ 51 16473
+ 16474 51
= 16475 1
+ 16456 51
+ 51 16477
+ 16473 51
+ 51 16479
= 16480 304
= 16479 1
+ 51 16455
+ 1 16483
spec 14584 16455 14586
+ 16455 51
+ 1 16486
+ 16472 51
+ 5 16488
= 16489 8
= 16488 1
+ 51 16454
+ 1 16492
spec 14584 16454 14586
+ 16454 51
+ 1 16495
+ 16471 51
+ 5 16497
= 16498 8
= 16497 1
+ 51 16453
+ 1 16501
spec 14584 16453 14586
+ 16453 51
+ 1 16504
+ 16470 51
+ 5 16506
= 16507 8
= 16506 1
+ 51 16452
+ 16442 16510
+ 412 304
+ 412 1
+ 51 16513
= 16512 16514
+ 15075 8
+ 15075 1
+ 5 16517
= 16516 16518
all 16519
spec 34 16442 1894
spec 16520 51 16521
spec 16515 16452 16522
+ 16452 51
+ 16442 16524
+ 16469 51
+ 412 16526
= 16527 16513
= 16526 1
+ 51 16451
+ 16442 16530
spec 16515 16451 16522
+ 16451 51
+ 16442 16533
+ 16468 51
+ 412 16535
= 16536 16513
= 16535 1
+ 51 16443
+ 16442 16539
spec 16515 16443 16522
+ 16443 51
+ 16442 16542
+ 413 51
+ 412 16544
= 16545 16513
+ 413 1
+ 1 413
= 16547 16548
spec 15 16443 1894
spec 16549 51 16550
refl 16543
law 16552
subst 16546 16542 16539 16551 16553
+ 16468 1
+ 412 16547
= 16555 16556
+ 15075 5
+ 16558 1
= 16559 16516
all 16560
spec 23 16442 1894
spec 16561 16443 16562
spec 16557 51 16563
subst 16538 16543 16540 16554 16564
subst 16538 16540 16530 16541 16565
refl 16534
law 16567
subst 16537 16533 16530 16566 16568
+ 16469 1
+ 412 16555
= 16570 16571
spec 16561 16451 16562
spec 16572 51 16573
subst 16529 16534 16531 16569 16574
subst 16529 16531 16510 16532 16575
refl 16525
law 16577
subst 16528 16524 16510 16576 16578
+ 16470 1
+ 412 16570
= 16580 16581
spec 16561 16452 16562
spec 16582 51 16583
subst 16509 16525 16511 16579 16584
subst 16509 16511 16501 16523 16585
refl 16505
law 16587
subst 16508 16504 16501 16586 16588
+ 16471 1
+ 5 16580
= 16590 16591
spec 22 16453 13107
spec 16592 51 16593
subst 16500 16505 16502 16589 16594
subst 16500 16502 16492 16503 16595
refl 16496
law 16597
subst 16499 16495 16492 16596 16598
+ 16472 1
+ 5 16590
= 16600 16601
spec 22 16454 13107
spec 16602 51 16603
subst 16491 16496 16493 16599 16604
subst 16491 16493 16483 16494 16605
refl 16487
law 16607
subst 16490 16486 16483 16606 16608
+ 16473 1
+ 5 16600
= 16610 16611
spec 22 16455 13107
spec 16612 51 16613
subst 16482 16487 16484 16609 16614
subst 16482 16484 16457 16485 16615
refl 16478
law 16617
subst 16481 16477 16457 16616 16618
+ 16474 1
+ 51 16610
= 16620 16621
spec 15124 16456 15125
spec 16622 51 16623
subst 16476 16478 16458 16619 16624
s 16457
= 1 16475
+ 16457 0
s 16628
+ 16474 0
s 16630
= 16631 193
add0 16457
law 16633
refl 16629
law 16635
subst 16632 16628 16457 16634 16636
addS 16457 0
law 16638
subst 16476 16629 16626 16637 16639
refl 16467
law 16641
subst 16627 16467 16626 16640 16642
= 16464 193
= 16463 1
+ 1 16442
+ 1 16646
+ 51 16647
* 304 16648
+ 5 412
+ 5 16650
+ 51 16651
* 13321 16652
= 16653 1
+ 1 16452
+ 16648 16655
+ 5 16469
+ 16652 16657
= 16658 1
+ 16647 16655
+ 51 16660
+ 16651 16657
+ 51 16662
= 16663 304
= 16662 1
+ 16646 16655
+ 1 16666
+ 16650 16657
+ 5 16668
= 16669 8
= 16668 1
+ 16442 16655
+ 1 16672
+ 412 16657
+ 5 16674
= 16675 8
+ 412 8
+ 5 16513
= 16677 16678
spec 16520 1 16521
spec 16679 16452 16680
refl 16673
law 16682
subst 16676 16672 16454 16681 16683
+ 16650 1
= 16685 16678
spec 22 16442 13107
spec 16686 16655 16687
subst 16671 16673 16455 16684 16688
refl 16667
law 16690
subst 16670 16666 16455 16689 16691
+ 16651 1
+ 5 16685
= 16693 16694
spec 22 16646 13107
spec 16695 16655 16696
subst 16665 16667 16456 16692 16697
refl 16661
law 16699
subst 16664 16660 16456 16698 16700
+ 16652 1
+ 51 16693
= 16702 16703
spec 15124 16647 15125
spec 16704 16655 16705
subst 16659 16661 16457 16701 16706
* 51 16648
* 1 16648
+ 16708 16709
* 51 16652
* 5 16652
+ 16711 16712
= 16713 1
+ 16648 16709
+ 16652 16712
= 16716 16702
= 16712 1
* 1 16647
+ 52 16719
* 5 16651
+ 1845 16721
= 16722 1
+ 1 16719
+ 5 16721
= 16725 8
= 16721 1
* 1 16646
+ 16442 16728
* 5 16650
+ 412 16730
= 16731 16513
* 5 8
+ 412 59
= 16733 16734
spec 73 1 13210
spec 16735 16442 16736
refl 16729
law 16738
subst 16732 16728 16451 16737 16739
spec 16735 16646 16736
subst 16727 16729 16452 16740 16741
refl 16724
law 16743
subst 16726 16719 16452 16742 16744
+ 1 16721
= 16722 16746
refl 16720
law 16748
subst 16747 52 1 13218 16749
subst 16723 16724 16655 16745 16750
spec 13225 16647 13226
subst 16718 16720 16655 16751 16752
refl 16715
law 16754
subst 16717 16709 16655 16753 16755
+ 1 16712
= 16713 16757
= 16711 1
* 51 16647
+ 3559 16760
* 51 16651
+ 3559 16762
= 16763 1
+ 51 16760
+ 51 16762
= 16766 304
= 16762 1
* 51 16646
+ 55 16769
* 51 16650
+ 233 16771
= 16772 1
+ 1 16769
+ 5 16771
= 16775 8
= 16771 1
* 51 16442
+ 55 16778
* 51 412
+ 233 16780
= 16781 1
+ 1 16778
+ 5 16780
= 16784 8
spec 56 16442 1894
refl 16783
law 16787
subst 16785 16778 16442 16786 16788
+ 1 16780
= 16781 16790
refl 16779
law 16792
subst 16791 55 1 3925 16793
subst 16782 16783 16646 16789 16794
spec 14552 1 14553
spec 14551 16442 16796
subst 16777 16779 16646 16795 16797
refl 16774
law 16799
subst 16776 16769 16646 16798 16800
+ 1 16771
= 16772 16802
refl 16770
law 16804
subst 16803 55 1 3925 16805
subst 16773 16774 16647 16801 16806
spec 14551 16646 16796
subst 16768 16770 16647 16807 16808
refl 16765
law 16810
subst 16767 16760 16647 16809 16811
+ 1 16762
= 16763 16813
refl 16761
law 16815
subst 16814 3559 51 3560 16816
subst 16764 16765 16648 16812 16817
spec 15257 16647 15258
subst 16759 16761 16648 16818 16819
refl 16710
law 16821
subst 16758 16708 16648 16820 16822
subst 16714 16715 16656 16756 16823
spec 13325 1 13326
spec 13324 16648 16825
subst 16654 16710 16656 16824 16826
subst 16654 16656 16457 16707 16827
* 304 16459
* 13321 16462
= 16830 13322
= 16462 1
* 304 304
* 13321 13321
= 16834 1
+ 304 16646
spec 15123 16646 15697
* 1 304
+ 15255 16838
* 51 13321
* 5 13321
+ 16840 16841
= 16842 1
+ 304 16838
+ 13321 16841
= 16845 15122
= 16841 1
+ 52 16442
+ 1845 412
+ 1 412
= 16849 16850
refl 16848
law 16852
subst 16851 52 1 13218 16853
spec 13225 1 13226
subst 16847 16848 16646 16854 16855
refl 16844
law 16857
subst 16846 16838 16646 16856 16858
+ 1 16841
= 16842 16860
= 16840 1
+ 3559 233
= 16863 1
+ 51 55
+ 51 233
= 16866 304
refl 16865
law 16868
subst 16867 55 1 3925 16869
+ 1 233
= 16863 16871
refl 15256
law 16873
subst 16872 3559 51 3560 16874
subst 16864 16865 304 16870 16875
spec 15257 1 15258
subst 16862 15256 304 16876 16877
refl 16839
law 16879
subst 16861 15255 304 16878 16880
subst 16843 16844 16836 16859 16881
spec 13324 304 16825
subst 16835 16839 16836 16882 16883
subst 16835 16836 16648 16837 16884
* 304 193
* 13321 6
= 16887 13322
refl 16886
law 16889
subst 16888 193 304 15720 16890
* 1 6
= 16462 16892
refl 16459
law 16894
subst 16893 193 304 15720 16895
subst 16832 16886 16833 16891 16896
subst 16832 16833 16648 16885 16897
refl 16829
law 16899
subst 16831 16459 16648 16898 16900
* 1 16462
= 16463 16902
refl 16460
law 16904
subst 16903 193 304 15720 16905
subst 16645 16829 16649 16901 16906
subst 16645 16649 16457 16828 16907
refl 16461
law 16909
subst 16644 16460 16457 16908 16910
subst 16466 16626 16467 16643 16911
subst 16466 16467 16458 16625 16912
subst 16465 16461 16458 16913 16910
+ 51 304
+ 51 16646
* 16915 16916
+ 51 13321
+ 51 16650
* 16918 16919
= 16920 1
+ 1 16655
+ 51 16922
+ 16916 16923
+ 5 16657
+ 51 16925
+ 16919 16926
= 16927 1
+ 16646 16923
+ 51 16929
+ 16650 16926
+ 51 16931
= 16932 304
= 16931 1
+ 16442 16923
+ 1 16935
+ 412 16926
+ 5 16937
= 16938 8
= 16937 1
+ 16442 16922
+ 51 16941
+ 412 16925
+ 51 16943
= 16944 304
= 16943 1
spec 16679 16655 16680
subst 16946 16673 16455 16684 16947
refl 16942
law 16949
subst 16945 16941 16455 16948 16950
spec 16515 16922 16522
subst 16940 16942 16483 16951 16952
refl 16936
law 16954
subst 16939 16935 16483 16953 16955
spec 16686 16923 16687
subst 16934 16936 16484 16956 16957
subst 16934 16484 16457 16485 16958
refl 16930
law 16960
subst 16933 16929 16457 16959 16961
+ 16919 1
+ 51 16685
= 16963 16964
spec 15124 16646 15125
spec 16965 16923 16966
subst 16928 16930 16458 16962 16967
* 51 16916
* 304 16916
+ 16969 16970
* 51 16919
* 13321 16919
+ 16972 16973
= 16974 1
+ 16916 16970
+ 16919 16973
= 16977 16963
= 16973 1
+ 1 16451
+ 16916 16980
+ 5 16468
+ 16919 16982
= 16983 1
+ 16646 16980
+ 51 16985
+ 16650 16982
+ 51 16987
= 16988 304
= 16987 1
+ 16442 16980
+ 1 16991
+ 412 16982
+ 5 16993
= 16994 8
spec 16679 16451 16680
refl 16992
law 16997
subst 16995 16991 16655 16996 16998
spec 16686 16980 16687
subst 16990 16992 16922 16999 17000
refl 16986
law 17002
subst 16989 16985 16922 17001 17003
spec 16965 16980 16966
subst 16984 16986 16923 17004 17005
* 1 16916
+ 16969 17007
* 5 16919
+ 16972 17009
= 17010 1
+ 16916 17007
+ 16919 17009
= 17013 16963
= 17009 1
+ 52 16728
+ 1845 16730
= 17017 1
+ 1 16728
+ 5 16730
= 17020 8
refl 17019
law 17022
subst 17021 16728 16451 16737 17023
+ 1 16730
= 17017 17025
refl 17016
law 17027
subst 17026 52 1 13218 17028
subst 17018 17019 16980 17024 17029
spec 13225 16646 13226
subst 17015 17016 16980 17030 17031
refl 17012
law 17033
subst 17014 17007 16980 17032 17034
+ 1 17009
= 17010 17036
= 16972 1
+ 3559 16769
+ 3559 16771
= 17040 1
+ 51 16769
+ 51 16771
= 17043 304
refl 17042
law 17045
subst 17044 16769 16646 16798 17046
= 17040 16802
refl 17039
law 17049
subst 17048 3559 51 3560 17050
subst 17041 17042 16916 17047 17051
spec 15257 16646 15258
subst 17038 17039 16916 17052 17053
refl 17008
law 17055
subst 17037 16969 16916 17054 17056
subst 17011 17012 16981 17035 17057
spec 13324 16916 16825
subst 16979 17008 16981 17058 17059
subst 16979 16981 16923 17006 17060
refl 16976
law 17062
subst 16978 16970 16923 17061 17063
+ 1 16973
= 16974 17065
refl 16971
law 17067
subst 17066 16969 16916 17054 17068
subst 16975 16976 16924 17064 17069
* 16918 1
+ 55 13322
= 17071 17072
spec 13325 304 13326
spec 17073 16916 17074
subst 16921 16971 16924 17070 17075
subst 16921 16924 16458 16968 17076
* 193 1
s 17078
* 16915 17079
* 16918 16448
= 17081 17071
= 16448 1
+ 16646 51
+ 16650 51
= 17085 1
+ 51 16442
+ 1 17087
spec 14584 16442 14586
+ 16442 51
+ 1 17090
+ 412 51
+ 5 17092
= 17093 8
= 16513 16850
spec 15 16442 1894
spec 17095 51 17096
refl 17091
law 17098
subst 17094 17090 17087 17097 17099
spec 16686 51 16687
subst 17086 17091 17088 17100 17101
subst 17086 17088 16916 17089 17102
s 16646
= 1 17085
+ 16646 0
s 17106
+ 16650 0
s 17108
= 17109 193
add0 16646
law 17111
refl 17107
law 17113
subst 17110 17106 16646 17112 17114
addS 16646 0
law 17116
subst 17086 17107 17104 17115 17117
refl 17084
law 17119
subst 17105 17084 17104 17118 17120
= 16448 193
= 16447 1
* 304 1
* 13321 5
= 17125 1
+ 55 16442
+ 233 412
= 17128 16850
refl 17127
law 17130
subst 17129 55 1 3925 17131
spec 13324 1 16825
subst 17126 17127 16646 17132 17133
= 16447 64
refl 17078
law 17136
subst 17135 193 304 15720 17137
subst 17123 17124 16646 17134 17138
refl 17079
law 17140
subst 17122 17078 16646 17139 17141
subst 17083 17104 17084 17121 17142
subst 17083 17084 16916 17103 17143
refl 17080
law 17145
subst 17082 17079 16916 17144 17146
* 1 16448
= 16449 17148
s 193
= 10064 1
+ 304 51
+ 13321 51
= 17153 1
+ 51 15701
+ 51 15672
= 17156 304
refl 17155
law 17158
subst 17157 15701 304 15703 17159
spec 15123 51 15697
subst 17154 17155 16915 17160 17161
s 304
= 1 17153
+ 304 0
s 17165
+ 13321 0
s 17167
= 17168 193
add0 304
law 17170
refl 17166
law 17172
subst 17169 17165 304 17171 17173
addS 304 0
law 17175
subst 17154 17166 17163 17174 17176
refl 17152
law 17178
subst 17164 17152 17163 17177 17179
= 10064 193
refl 17150
law 17182
subst 17181 193 304 15720 17183
subst 17151 17163 17152 17180 17184
subst 17151 17152 16915 17162 17185
* 17150 17079
refl 17187
law 17188
subst 17149 17150 16915 17186 17189
subst 16450 17080 16917 17147 17190
subst 16450 16917 16458 17077 17191
subst 16450 16458 16461 16914 17192
subst 16445 193 5 16446 17193
mp 16438 16439 17194
intro 17195
mp 16435 1894 17196
intro 17197
gen 17198
mp 196 16428 17199
intro 17200
dne 17201
intro 17202
gen 17203
mp 420 16426 17204
intro 17205
mp 317 4759 1894
mp 3043 17207 4925
intro 17208
mp 192 4758 17209
intro 17210
gen 17211
mp 411 17206 17212
intro 17213
imp 398 89
all 17215
= 11744 17
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
imp 688 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
* 193 5
spec 388 17227 1894
spec 17226 17 17228
imp 696 89
all 17230
imp 17231 89
spec 17230 1 1894
imp 11751 696
* 453 1
+ 17235 5
= 17236 584
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
imp 9551 17241
imp 17242 89
imp 17243 9560
all 17244
= 391 591
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 257 17250
imp 17251 89
= 591 259
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 257 17257
imp 17258 89
imp 17252 17259
all 17260
all 17261
spec 402 112 1894
spec 17262 17 17263
spec 17245 5 17264
spec 17234 1 17265
mp 398 17266 1894
mp 266 17233 17267
intro 17268
mp 17232 1894 17269
intro 17270
gen 17271
mp 17216 17229 17272
intro 17273
dne 17274
gen 17275
gen 17276
gen 17277
mp 409 17214 17278
intro 17279
mp 397 1894 11890
intro 17281
dne 17282
mp 257 1894 17283
mp 395 1894 1894
intro 17285
intro 17286
mp 397 1894 17287
intro 17288
dne 17289
spec 536 1 1894
= 1 11903
subst 17292 391 127 1894 11911
subst 6286 391 259 11912 17293
mp 260 17291 17294
intro 17295
mp 538 1894 17296
intro 17297
gen 17298
mp 394 17290 17299
intro 17300
dne 17301
mp 263 17284 17302
intro 17303
intro 17304
gen 17305
gen 17306
gen 17307
gen 17308
mp 403 17280 17309
intro 17310
= 377 168
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 375 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 387 17321
all 17322
= 7 168
imp 17324 89
all 17325
imp 17326 89
+ 16429 5
= 17328 0
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17327 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
ind 387
+ 58 0
= 17340 0
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 308 17345
imp 17346 89
spec 17336 0 1894
mp 308 1894 15638
* 193 0
+ 17350 0
= 17351 0
spec 17342 0 1894
* 6 0
+ 17354 0
= 17355 1
mul0 193
law 17357
add0 17350
law 17359
subst 17356 17350 0 17358 17360
mp 17352 17353 17361
intro 17362
mp 17344 17349 17363
intro 17364
mp 17347 17348 17365
intro 17366
mp 17338 17339 17367
+ 643 5
= 17369 371
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 14752 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
mp 381 1894 1894
intro 17380
intro 17381
mp 383 1894 17382
intro 17383
dne 17384
+ 11947 5
= 17386 633
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 14835 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
= 6 371
imp 17397 89
= 9763 633
imp 17399 89
all 17400
imp 17401 89
+ 643 168
= 17403 371
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 17402 17408
imp 17409 89
spec 17394 6 1894
imp 15671 89
= 9768 5
imp 17413 89
all 17414
imp 17415 89
imp 17412 17416
imp 9001 17417
spec 210 6 1894
spec 17418 371 17419
mp 11088 17420 1894
mp 17398 17421 1894
mp 17402 1894 17422
+ 376 6
= 17424 168
spec 17405 1 1894
+ 640 168
= 17427 1
s 377
s 11933
= 17430 193
refl 17429
law 17432
subst 17431 377 17 1894 17433
addS 376 5
law 17435
subst 17428 17429 168 17434 17436
mp 17425 17426 17437
intro 17438
mp 17407 17423 17439
intro 17440
mp 17410 17411 17441
intro 17442
mp 17396 1894 17443
intro 17444
+ 643 0
= 17446 371
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 12681 17451
imp 17452 89
spec 17394 0 1894
spec 308 112 1894
mp 12681 1894 17455
* 371 193
+ 17457 0
= 17458 168
spec 17448 193 1894
+ 12374 0
= 17461 1
+ 376 371
= 12215 1
+ 64 1
+ 64 168
= 17465 17466
= 1 633
= 1 168
refl 6
law 17470
subst 17469 6 371 1894 17471
refl 371
law 17473
subst 17468 371 6 17472 17474
+ 58 6
refl 17476
law 17477
subst 17467 6 371 17475 17478
subst 17464 17424 168 17437 17479
mulS 371 1
law 17481
add0 17457
law 17483
subst 17462 17457 17463 17482 17484
subst 17462 17463 168 17480 17485
mp 17459 17460 17486
intro 17487
mp 17450 17456 17488
intro 17489
mp 17453 17454 17490
intro 17491
mp 17396 1894 17492
intro 17493
mp 17398 17445 17494
intro 17495
dne 17496
mp 17396 1894 17497
intro 17498
gen 17499
mp 380 17385 17500
intro 17501
dne 17502
intro 17503
mp 383 1894 12105
intro 17505
dne 17506
mp 375 17504 17507
mp 17379 1894 17508
intro 17509
gen 17510
mp 386 1894 17511
intro 17512
dne 17513
intro 17514
gen 17515
mp 17323 17368 17516
gen 17517
mp 389 17311 17518
intro 17519
= 8 371
imp 17521 89
all 17522
imp 17523 89
imp 17524 356
imp 317 17525
all 17526
imp 17527 360
imp 17528 89
imp 17529 89
imp 317 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 368 17535
all 17536
imp 216 89
all 17538
imp 17539 89
imp 17540 356
imp 317 17541
all 17542
imp 17543 200
imp 17544 89
imp 17545 89
imp 317 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
ind 368
= 59 168
imp 17553 89
all 17554
imp 17555 89
imp 17540 17556
imp 317 17557
all 17558
imp 102 89
imp 17559 17560
imp 17561 89
imp 17562 89
imp 308 17563
imp 17564 89
spec 17549 193 1894
= 304 0
imp 17567 89
all 17568
imp 17569 89
spec 181 0 1894
spec 4074 1 4075
spec 4073 0 17572
mp 317 17573 1894
mp 17540 17574 1894
mp 17570 17571 17575
intro 17576
dne 17577
intro 17578
intro 17579
gen 17580
mp 17559 1894 17581
mp 102 17582 11726
intro 17583
mp 17562 17349 17584
intro 17585
mp 17565 17566 17586
intro 17587
mp 17551 17552 17588
= 8 633
imp 17590 89
all 17591
imp 17592 89
imp 17593 356
imp 317 17594
all 17595
imp 707 89
imp 17596 17597
imp 17598 89
imp 17599 89
imp 317 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
* 5 168
= 304 17606
imp 17607 89
all 17608
imp 17609 89
* 17 371
= 59 17611
imp 17612 89
all 17613
imp 17614 89
imp 17524 17615
imp 317 17616
all 17617
= 113 17606
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 17618 17623
imp 17624 89
imp 17625 89
imp 17610 17626
imp 17627 89
spec 17603 16892 1894
= 304 168
imp 17630 89
all 17631
imp 17632 89
spec 323 6 8772
mp 317 17634 1894
spec 308 5 1894
mp 17633 17635 17636
mp 17610 1894 17637
imp 17469 89
= 70 112
imp 17640 89
all 17641
imp 17642 89
= 70 148
imp 17644 89
all 17645
imp 17646 89
imp 17643 17647
spec 337 1 1894
spec 336 5 17649
spec 17648 168 17650
imp 436 488
imp 317 17652
spec 17653 1 1894
mp 317 17654 1894
spec 339 17 14957
spec 209 168 12471
mp 17524 17657 1894
mp 17639 17658 1894
mp 375 17656 17659
mp 352 17655 17660
mp 356 17651 17661
mp 17615 1894 17662
intro 17663
= 64 17606
spec 17613 5 1894
= 1178 17611
subst 1667 1 168 1894 3152
* 1 371
= 376 17669
spec 66 168 1894
spec 17670 5 17671
subst 17667 168 1 17668 17672
mp 17665 17666 17673
intro 17674
mp 17615 1894 17675
intro 17676
mp 17639 17664 17677
intro 17678
dne 17679
intro 17680
intro 17681
gen 17682
mp 17618 1894 17683
= 8 17606
imp 17685 89
all 17686
imp 17687 89
spec 10889 1 10890
spec 12626 16892 17689
mp 121 17690 1894
spec 347 1 1894
spec 346 6 17692
mp 17633 17693 17636
mp 17688 17691 17694
mp 17622 17684 17695
intro 17696
mp 17625 17638 17697
intro 17698
mp 17628 17629 17699
intro 17700
intro 17701
mp 121 1894 1894
intro 17703
intro 17704
mp 361 1894 17705
intro 17706
dne 17707
mp 121 17702 17708
intro 17709
mp 359 1894 1894
intro 17711
intro 17712
mp 361 1894 17713
intro 17714
dne 17715
mp 359 17710 17716
intro 17717
mp 362 1894 1894
intro 17719
intro 17720
mp 364 1894 17721
intro 17722
dne 17723
mp 362 17718 17724
intro 17725
mp 364 1894 11045
intro 17727
dne 17728
mp 317 17726 17729
intro 17730
mp 365 17731 1894
mp 17605 1894 17732
intro 17733
gen 17734
mp 367 1894 17735
intro 17736
dne 17737
intro 17738
gen 17739
mp 17537 17589 17740
gen 17741
mp 370 17520 17742
intro 17743
+ 13160 1
= 17745 69
imp 17746 89
all 17747
imp 17748 89
= 25 13160
imp 17750 89
all 17751
imp 17752 89
= 113 3575
imp 17754 89
all 17755
imp 17756 89
+ 3575 1
= 17758 5
imp 17759 89
all 17760
imp 17761 89
imp 17762 121
imp 17757 17763
spec 12627 1845 12628
spec 17764 59 17765
= 5 1845
spec 12478 1845 12479
= 1 13160
refl 1845
law 17770
subst 17769 1845 5 7481 17771
mp 17767 17768 17772
mp 17753 17766 17773
= 17758 148
imp 17775 89
all 17776
imp 17777 89
imp 317 17778
imp 14774 17779
= 147 6275
imp 17781 89
all 17782
imp 17783 89
imp 108 17784
imp 12673 17785
all 17786
+ 4946 1
= 17788 148
imp 17789 89
all 17790
imp 17791 89
imp 108 17792
imp 5608 17793
all 17794
all 17795
spec 157 5 1894
spec 17796 5 17797
spec 17787 51 17798
spec 17780 1 17799
mp 11080 17800 11082
mp 317 17801 1894
mp 17749 17774 17802
intro 17803
gen 17804
gen 17805
mp 348 17744 17806
intro 17807
+ 7767 1
= 17809 15672
imp 17810 89
all 17811
imp 17812 89
= 7822 18
imp 17814 89
all 17815
imp 17816 89
imp 17817 1432
all 17818
spec 166 5 1894
spec 17819 1 17820
spec 164 51 17821
= 169 15672
imp 17823 89
all 17824
imp 17825 89
= 17809 168
imp 17827 89
all 17828
imp 17829 89
+ 7772 1
= 17831 371
imp 17832 89
all 17833
imp 17834 89
= 17831 5
imp 17836 89
all 17837
imp 17838 89
imp 9001 17839
imp 17835 17840
+ 7809 1
= 17842 17
imp 17843 89
all 17844
imp 17845 89
= 17842 5
imp 17847 89
all 17848
imp 17849 89
imp 108 17850
imp 17846 17851
all 17852
spec 125 15672 1894
spec 17853 6 17854
spec 17841 15701 17855
= 15672 6
imp 15675 17839
spec 110 15672 1894
spec 17858 6 17859
subst 17469 6 13321 15690 17471
subst 15675 13321 6 17861 15673
mp 17857 17860 17862
mp 17830 17856 17863
= 7 15672
imp 17865 89
all 17866
imp 17867 89
= 737 168
imp 17869 89
all 17870
imp 17871 89
imp 186 9001
imp 17872 17873
spec 9014 193 9015
spec 17874 15701 17875
mp 173 17876 1894
= 193 15701
imp 15700 186
spec 110 193 1894
spec 17879 15701 17880
subst 15704 15701 304 15703 15718
subst 15700 304 15701 17882 15720
mp 17878 17881 17883
mp 17868 17877 17884
mp 17826 17864 17885
mp 17813 17822 17886
intro 17887
gen 17888
gen 17889
mp 341 17808 17890
intro 17891
= 1097 421
imp 17893 89
all 17894
imp 17895 89
* 112 64
= 17897 69
spec 17894 64 1894
* 127 4280
= 17900 1
* 326 5
* 6275 17
= 17903 1178
refl 17902
law 17905
subst 17904 326 17 1894 17906
= 1 17903
spec 7689 5 7690
subst 17908 17902 17897 17909 17906
subst 17901 17902 69 17907 17910
mp 17898 17899 17911
intro 17912
mp 17896 1894 17913
intro 17914
gen 17915
mp 329 1894 17916
intro 17917
dne 17918
intro 17919
gen 17920
gen 17921
gen 17922
mp 338 17892 17923
intro 17924
+ 3559 1
= 17926 69
imp 17927 89
all 17928
imp 17929 89
= 304 3559
imp 17931 89
all 17932
imp 17933 89
= 17926 5
imp 17935 89
all 17936
imp 17937 89
imp 17938 317
imp 17934 17939
spec 4074 3559 4075
spec 17940 59 17941
= 51 3559
imp 3027 317
spec 110 51 1894
spec 17944 3559 17945
= 1 3559
refl 3559
law 17948
subst 17947 3559 51 3560 17949
mp 17943 17946 17950
mp 17934 17942 17951
= 17926 148
imp 17953 89
all 17954
imp 17955 89
imp 317 17956
imp 565 17957
= 12692 6275
imp 17959 89
all 17960
imp 17961 89
imp 108 17962
imp 432 17963
all 17964
spec 12707 5 12708
spec 17965 51 17966
spec 17958 1 17967
mp 313 17968 1894
mp 317 17969 1894
mp 17930 17952 17970
intro 17971
intro 17972
gen 17973
gen 17974
mp 325 17925 17975
intro 17976
imp 97 308
spec 175 0 1894
spec 17978 1 17979
mp 97 17980 14734
gen 17981
mp 309 17977 17982
intro 17983
= 51 240
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 238 17989
imp 17990 89
= 51 259
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 257 17996
imp 17997 89
s 4284
+ 17999 1
= 18000 273
imp 18001 89
all 18002
imp 18003 89
+ 278 4284
= 51 18005
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 18004 18010
imp 18011 89
imp 17998 18012
imp 251 18013
all 18014
all 18015
imp 17991 89
imp 18016 18017
imp 18018 89
imp 18019 89
imp 17991 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
spec 300 51 1894
s 3559
= 232 18027
imp 18028 89
all 18029
imp 18030 89
* 1 18027
+ 18032 51
= 51 18033
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 18031 18038
imp 18039 89
* 168 51
s 18041
= 7 18042
imp 18043 89
all 18044
imp 18045 89
* 1 18042
+ 18047 5
= 51 18048
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
imp 18046 18053
imp 18054 89
s 4290
+ 18056 1
* 271 51
s 18058
= 18057 18059
imp 18060 89
all 18061
imp 18062 89
* 1 18059
+ 18064 4290
= 51 18065
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
imp 18063 18070
imp 18071 89
imp 18055 18072
imp 251 18073
all 18074
all 18075
imp 18040 89
imp 18076 18077
imp 18078 89
imp 18079 89
imp 18040 18080
imp 18081 89
spec 18023 51 1894
+ 231 0
= 18084 18027
spec 18029 0 1894
= 18084 1
+ 51 51
= 1 18027
= 18027 1
= 1 18088
= 18088 1
+ 51 0
s 18093
= 18094 193
add0 51
law 18096
refl 18094
law 18098
subst 18095 18093 51 18097 18099
addS 51 0
law 18101
subst 18092 18094 231 18100 18102
refl 18088
law 18104
subst 18091 18088 231 18103 18105
= 18027 193
refl 18027
law 18108
subst 18107 3559 51 3560 18109
subst 18090 231 18088 18106 18110
subst 18089 18027 18088 18111 18109
+ 18088 0
add0 18088
law 18114
= 18084 15706
refl 18084
law 18117
subst 18116 231 18088 18106 18118
subst 18087 18113 18088 18115 18119
subst 18087 18088 18027 18112 18120
mp 18085 18086 18121
intro 18122
mp 18031 1894 18123
* 0 18027
+ 18125 51
= 51 18126
spec 18035 0 1894
= 1 18126
= 18126 1
+ 0 51
spec 3 51 1894
= 18126 15701
= 18125 1
* 0 18088
spec 49 18088 1894
= 18125 48
refl 18125
law 18138
subst 18137 18027 18088 18111 18139
subst 18134 18135 0 18136 18140
refl 18126
law 18142
subst 18133 18125 0 18141 18143
subst 18130 18131 51 18132 18144
subst 18129 18126 51 18145 18143
mp 18127 18128 18146
intro 18147
mp 18037 18124 18148
intro 18149
mp 18040 1894 18150
mp 18076 1894 11144
mp 18040 18152 18150
intro 18153
mp 18079 18151 18154
intro 18155
mp 18082 18083 18156
intro 18157
mp 18025 18026 18158
intro 18159
gen 18160
mp 303 17984 18161
intro 18162
imp 117 89
= 221 220
= 220 4933
= 17 112
imp 18166 18167
imp 15643 18168
= 4933 221
imp 18170 1607
imp 1432 18171
all 18172
spec 226 5 1894
spec 18173 17 18174
spec 18169 1 18175
imp 17597 436
spec 206 17 1894
spec 18177 5 18178
mp 18164 18179 1894
mp 447 18176 18180
* 112 6
= 1 18182
refl 220
law 18184
subst 18183 220 221 1894 18185
mp 18165 18181 18186
subst 1760 5 17 18187 3919
mp 37 1894 18188
intro 18189
= 4933 220
imp 18191 8449
imp 132 18192
= 4930 221
= 127 5
imp 18194 18195
imp 5811 18196
all 18197
spec 226 17 1894
spec 18198 5 18199
spec 18193 1 18200
mp 117 18201 1894
mp 222 18202 1894
mp 37 1894 18203
intro 18204
mp 18164 18190 18205
intro 18206
dne 18207
intro 18208
gen 18209
gen 18210
gen 18211
mp 230 18163 18212
intro 18213
= 16892 0
= 127 128
= 1 13335
refl 7498
law 18218
subst 18217 7498 112 14119 18219
subst 18216 0 1 4925 18220
subst 5581 113 17 1894 18221
intro 18222
= 17465 0
= 13800 0
imp 18225 191
spec 218 64 1894
spec 18226 1 18227
+ 4280 5
= 18229 1
= 1 17606
mulS 1 5
law 18232
refl 16892
law 18234
subst 18231 16892 17465 18233 18235
subst 18230 16892 0 1894 18236
mp 18224 18228 18237
mp 191 18223 18238
intro 18239
+ 18182 16892
+ 18182 0
= 18241 18242
+ 1 17606
= 18244 15706
= 17606 0
imp 18245 18246
+ 1 17611
= 18248 13
= 17611 5
imp 18249 18250
all 18251
spec 46 16892 1894
spec 18252 0 18253
spec 18247 18182 18254
* 127 168
+ 18256 17606
= 18257 1
* 113 6
* 7821 168
= 18260 1
* 17 6
* 112 168
= 18263 1
+ 18256 0
= 1 18265
add0 18182
law 18267
refl 18242
law 18269
subst 18266 18242 18182 18268 18270
= 1 18256
refl 18182
law 18273
subst 18272 18182 18262 1894 18274
subst 18264 18182 18242 18271 18275
* 1 168
= 18260 18277
refl 18259
law 18279
subst 18278 113 17 1894 18280
subst 18261 18262 18242 18276 18281
+ 4290 112
+ 64 18283
+ 1 18284
= 1 18260
* 7768 13321
+ 5 127
* 18288 7739
= 18289 1
+ 1 64
+ 18291 18283
+ 15942 1
+ 5 13800
= 18293 18294
spec 22 64 13107
spec 18295 18283 18296
* 1 13321
* 112 13321
+ 18298 18299
* 5 7739
* 127 7739
+ 18301 18302
= 18303 1
+ 18291 18299
+ 15942 18302
= 18306 18293
= 18302 1
+ 112 4290
spec 13551 4290 13552
+ 3575 148
* 127 51
+ 18312 146
= 18313 1
+ 112 148
+ 127 146
= 18316 128
refl 18315
law 18318
subst 18317 148 4290 6913 18319
= 18313 16227
spec 53 112 1894
refl 18311
law 18323
subst 18321 3575 112 18322 18324
subst 18314 18315 18309 18320 18325
* 127 304
+ 18312 1097
= 18327 18328
spec 16012 51 16013
spec 18329 5 18330
subst 18308 18311 18309 18326 18331
subst 18308 18309 18283 18310 18332
refl 18305
law 18334
subst 18307 18299 18283 18333 18335
+ 1 18302
= 18303 18337
= 18301 1
+ 52 64
+ 1845 4280
+ 1 4280
= 18341 18342
refl 18340
law 18344
subst 18343 52 1 13218 18345
spec 13225 5 13226
subst 18339 18340 18291 18346 18347
refl 18300
law 18349
subst 18338 18298 18291 18348 18350
subst 18304 18305 18292 18336 18351
* 18288 1
+ 59 1097
= 18353 18354
spec 79 112 13236
spec 18355 13321 18356
subst 18290 18300 18292 18352 18357
subst 18290 18292 18285 18297 18358
* 7768 6
* 18288 168
= 18361 18353
refl 18360
law 18363
subst 18362 6 13321 15690 18364
spec 13551 1 13552
subst 18278 113 7768 18366 18280
subst 18261 18360 18287 18365 18367
subst 18261 18287 18285 18359 18368
subst 18286 18259 18285 18369 18280
+ 18283 18291
+ 3202 127
+ 18372 15942
= 18373 1
+ 64 112
+ 1 18375
+ 4290 18376
+ 4280 127
+ 5 18378
+ 3202 18379
= 18380 1
+ 4290 18375
+ 1 18382
+ 3202 18378
+ 5 18384
= 18385 8
+ 3202 13800
+ 4280 15109
= 18387 18388
spec 16119 64 16120
spec 18389 112 18390
refl 18383
law 18392
subst 18386 18382 18284 18391 18393
spec 16119 1 16120
spec 15111 18375 18395
subst 18381 18383 18285 18394 18396
+ 112 18291
+ 4290 18398
+ 127 15942
+ 3202 18400
= 18401 15109
= 18400 1
+ 112 64
+ 1 18404
+ 127 4280
+ 5 18406
= 18407 8
spec 13551 64 13552
refl 18405
law 18410
subst 18408 18404 18375 18409 18411
spec 7804 64 13571
subst 18403 18405 18376 18412 18413
refl 18399
law 18415
subst 18402 18398 18376 18414 18416
+ 18372 1
+ 3202 128
= 18418 18419
+ 869 5
+ 18421 1
= 18422 16115
all 18423
spec 23 4290 1894
spec 18424 112 18425
spec 18420 18291 18426
subst 18374 18399 18377 18417 18427
subst 18374 18377 18285 18397 18428
+ 18283 16892
+ 18372 17606
= 18431 18418
= 17606 1
= 17606 59
subst 18434 6 13321 15690 18235
subst 18433 18298 18291 18348 18435
refl 18430
law 18437
subst 18432 16892 18291 18436 18438
= 18257 18244
= 18256 1
= 18256 1097
subst 18442 6 13321 15690 18274
subst 18441 18299 18283 18333 18443
refl 18241
law 18445
subst 18440 18182 18283 18444 18446
subst 18258 18430 18371 18439 18447
subst 18258 18371 18285 18429 18448
subst 18258 18285 18259 18370 18449
subst 18258 18259 18242 18282 18450
mp 18243 18255 18451
mp 18215 18240 18452
mp 8449 1894 18453
intro 18454
gen 18455
mp 116 1894 18456
intro 18457
dne 18458
intro 18459
intro 18460
gen 18461
gen 18462
gen 18463
mp 227 18214 18464
intro 18465
+ 5 193
= 18467 0
= 193 0
imp 18468 18469
imp 217 18470
all 18471
= 15706 0
imp 18473 1470
ind 217
intro 3052
mp 18474 18475 18476
= 9 0
nz 8
law 18479
s 18
= 18481 1
+ 17 6
= 1 18483
addS 5 1
law 18485
refl 18467
law 18487
subst 18484 18467 9 18486 18488
subst 18482 18467 0 1894 18489
mp 18478 18480 18490
intro 18491
dne 18492
intro 18493
intro 18494
gen 18495
mp 18472 18477 18496
gen 18497
mp 219 18466 18498
intro 18499
spec 9014 1 9015
spec 14728 5 18501
spec 10045 1 10046
mp 108 18503 1894
mp 187 18504 1894
mp 186 18502 18505
mp 204 18506 1894
mp 11125 11126 18507
intro 18508
dne 18509
intro 18510
intro 18511
gen 18512
gen 18513
mp 215 18500 18514
intro 18515
mp 192 4758 1894
= 634 112
imp 18518 89
all 18519
imp 18520 89
spec 18519 1 1894
+ 633 5
= 18523 1
= 1 133
refl 135
law 18526
subst 18525 135 17 1894 18527
subst 3285 17 135 18528 3420
= 18523 128
+ 51 7768
+ 112 193
+ 127 6
= 1 18533
= 18533 1
+ 127 13321
= 18536 1
+ 51 7821
= 18538 304
refl 7800
law 18540
subst 18539 113 7768 18366 18541
+ 127 304
+ 51 128
= 18543 18544
spec 13563 51 13564
spec 18545 1 18546
subst 18537 7800 18531 18542 18547
= 18533 128
refl 18532
law 18550
subst 18549 193 304 15720 18551
subst 18535 7799 18531 18548 18552
subst 18534 18532 18531 18553 18551
+ 7741 1
+ 7797 5
= 18556 1
+ 7797 1
= 18558 18544
spec 15124 112 15125
spec 18559 1 18560
subst 18557 7800 18531 18542 18561
= 18523 13
refl 737
law 18564
subst 18563 371 7741 14129 18565
subst 18524 18555 18531 18562 18566
subst 18524 18531 18532 18554 18567
subst 18530 193 5 16446 18568
subst 18524 135 17 18529 18569
mp 14723 18522 18570
intro 18571
mp 18521 1894 18572
intro 18573
gen 18574
mp 196 18517 18575
intro 18576
dne 18577
mp 14726 1894 18578
intro 18579
= 112 113
subst 18581 0 1 4925 7504
subst 3335 25 5 1894 18582
mp 37 1894 18583
intro 18584
dne 18585
mp 14726 1894 18586
intro 18587
mp 192 18580 18588
intro 18589
dne 18590
mp 14726 1894 18591
intro 18592
gen 18593
mp 107 1894 18594
intro 18595
dne 18596
intro 18597
intro 18598
gen 18599
gen 18600
mp 211 18516 18601
intro 18602
imp 186 89
= 8 168
imp 18605 89
all 18606
imp 18607 89
imp 18604 18608
all 18609
imp 206 18610
all 18611
imp 97 89
imp 18613 17540
all 18614
ind 206
mp 97 1894 14734
intro 18617
dne 18618
intro 18619
gen 18620
mp 18615 18616 18621
= 25 371
imp 18623 89
all 18624
imp 18625 89
spec 175 1 1894
spec 174 17 18627
spec 18177 1 1894
= 634 6
imp 18630 89
all 18631
imp 18632 89
imp 707 18633
spec 175 17 1894
spec 18634 1 18635
mp 121 18636 1894
subst 9011 193 5 16446 18637
mp 14726 1894 18638
intro 18639
mp 360 18629 18640
mp 352 18628 18641
subst 17593 193 5 16446 18642
mp 18626 1894 18643
intro 18644
gen 18645
mp 196 18517 18646
intro 18647
dne 18648
mp 18608 1894 18649
intro 18650
spec 97 6 1894
subst 17524 0 1 4925 18652
mp 18608 1894 18653
intro 18654
mp 192 18651 18655
intro 18656
dne 18657
intro 18658
gen 18659
intro 18660
gen 18661
mp 18612 18622 18662
mp 207 18603 18663
intro 18664
imp 18469 89
= 6 193
imp 18667 89
all 18668
imp 18669 89
imp 18666 18670
imp 198 18671
all 18672
= 0 193
imp 18674 89
all 18675
imp 18676 89
imp 1483 18677
ind 198
dne 6030
intro 18680
mp 18678 18679 18681
= 193 193
spec 18668 1 1894
refl 193
law 18685
mp 18683 18684 18686
intro 18687
intro 18688
intro 18689
gen 18690
mp 18673 18682 18691
mp 199 18665 18692
intro 18693
mp 186 18502 1894
spec 110 1 1894
spec 109 5 18696
subst 1760 5 1 1894 3919
mp 1667 18697 18698
mp 204 18695 18699
mp 11125 11126 18700
intro 18701
intro 18702
gen 18703
gen 18704
mp 190 18694 18705
intro 18706
nz 1
law 18708
= 18467 15676
+ 1 6
= 18711 15706
= 6 0
imp 18712 18713
+ 1 168
= 18715 13
= 168 5
imp 18716 18717
all 18718
spec 46 193 1894
spec 18719 0 18720
spec 18714 5 18721
= 18483 1
= 1 7497
refl 15676
law 18725
subst 18724 15676 5 15680 18726
subst 15656 5 15676 18727 1894
+ 17 13321
= 18729 1
+ 17 304
= 18731 15665
spec 13405 51 13406
spec 18732 1 18733
subst 18730 14583 15653 15663 18734
= 18483 25
subst 18736 193 304 15720 18488
subst 18723 14582 15653 18735 18737
subst 18723 15653 7 15695 18738
subst 18723 7 15676 18728 18739
mp 18710 18722 18740
mp 18469 18709 18741
mp 89 1894 18742
intro 18743
gen 18744
mp 179 1894 18745
intro 18746
dne 18747
intro 18748
gen 18749
mp 182 18707 18750
intro 18751
spec 17870 1 1894
+ 371 5
= 18754 193
= 1 135
refl 25
law 18757
subst 18756 25 5 1894 18758
subst 1760 5 25 18759 3919
= 18754 1
+ 51 42
s 25
s 135
= 1 18764
= 18764 1
+ 42 51
+ 5 112
+ 18768 51
= 18769 1
+ 1 7739
spec 14584 17 14586
+ 1 7767
+ 5 7772
= 18774 8
refl 18773
law 18776
subst 18775 7767 7739 7771 18777
+ 18768 1
= 18779 13403
spec 22 17 13107
spec 18780 51 18781
subst 18770 18773 18771 18778 18782
subst 18770 18771 18762 18772 18783
s 42
= 1 18769
+ 42 0
s 18787
+ 18768 0
s 18789
= 18790 193
add0 42
law 18792
refl 18788
law 18794
subst 18791 18787 42 18793 18795
addS 42 0
law 18797
subst 18770 18788 18785 18796 18798
refl 18767
law 18800
subst 18786 18767 18785 18799 18801
= 18764 193
spec 7769 1 7770
refl 18763
law 18805
subst 18803 25 42 18804 18806
subst 18766 18785 18767 18802 18807
subst 18766 18767 18762 18784 18808
subst 18765 18763 18762 18809 18806
+ 7741 5
= 18811 1
+ 51 135
= 18813 304
refl 15665
law 18815
subst 18814 25 42 18804 18816
= 18555 7800
spec 15124 17 15125
spec 18818 1 18819
subst 18812 15665 18762 18817 18820
= 18754 13
refl 169
law 18823
subst 18822 168 7739 7787 18824
subst 18761 15664 18762 18821 18825
subst 18761 18762 18763 18810 18826
subst 18755 25 5 18760 18827
mp 170 18753 18828
intro 18829
mp 17872 1894 18830
intro 18831
gen 18832
mp 107 1894 18833
intro 18834
dne 18835
intro 18836
gen 18837
gen 18838
mp 176 18752 18839
intro 18840
spec 130 1 1894
+ 113 5
= 18843 18
= 7822 113
= 7821 112
imp 18845 18846
= 10600 8
= 10599 5
imp 18848 18849
all 18850
spec 40 113 1894
spec 18851 17 18852
spec 18847 5 18853
+ 7821 17
= 18855 1
+ 1 18768
+ 133 5
= 1 18858
= 18858 1
+ 7734 5
= 18861 1
+ 5 7768
spec 32 112 13421
+ 17 7821
= 18865 25
refl 13403
law 18867
subst 18866 113 7768 18366 18868
+ 7734 1
+ 17 128
= 18870 18871
spec 13065 112 13066
spec 18872 1 18873
subst 18862 13403 18863 18869 18874
subst 18862 18863 18857 18864 18875
= 18858 13
spec 13551 5 13552
refl 159
law 18879
subst 18877 135 18768 18878 18880
subst 18860 18779 18857 18876 18881
subst 18859 159 18857 18882 18880
+ 7768 5
+ 18288 17
= 18885 1
+ 1 135
+ 5 133
= 18888 8
refl 18887
law 18890
subst 18889 135 18768 18878 18891
+ 18288 1
= 18893 7803
spec 22 112 13107
spec 18894 5 18895
subst 18886 18887 18857 18892 18896
= 18855 42
refl 18843
law 18899
subst 18898 113 7768 18366 18900
subst 18856 18884 18857 18897 18901
subst 18856 18857 159 18883 18902
subst 18856 159 18 1894 18903
mp 18844 18854 18904
mp 114 18842 18905
intro 18906
mp 132 1894 18907
intro 18908
gen 18909
mp 162 1894 18910
intro 18911
dne 18912
intro 18913
gen 18914
gen 18915
gen 18916
mp 167 18841 18917
intro 18918
+ 1287 1
= 18920 146
imp 18921 89
all 18922
imp 18923 89
+ 7594 1
= 18925 1287
imp 18926 89
all 18927
imp 18928 89
+ 4290 1097
+ 1287 18930
= 18931 146
spec 18927 18930 1894
+ 3202 64
+ 7594 18934
= 18935 1030
= 1 12953
refl 547
law 18938
subst 18937 547 127 1894 18939
subst 3204 127 547 18940 3206
* 12953 5
+ 3202 18942
+ 7594 18943
* 12953 1
= 18944 18945
= 1 7821
refl 113
law 18948
subst 18947 113 17 1894 18949
subst 3285 17 113 18950 3420
= 18944 1
+ 4290 869
+ 3283 18953
+ 64 18954
* 547 113
* 12953 7821
= 1 18957
= 18957 1
* 2172 7768
+ 17 584
* 18961 18288
= 18962 1
+ 64 4290
+ 3283 869
+ 18964 18965
+ 4280 3202
+ 909 1971
+ 18967 18968
= 18969 1
+ 4290 18965
+ 64 18971
+ 3202 18968
+ 4280 18973
= 18974 13800
+ 3202 13035
+ 909 15109
= 18976 18977
spec 16119 3283 16120
spec 18978 869 18979
refl 18972
law 18981
subst 18975 18971 18954 18980 18982
+ 18967 1
= 18984 18388
spec 13910 4290 13911
spec 18985 18965 18986
subst 18970 18972 18955 18983 18987
* 5 7768
* 267 7768
+ 18989 18990
* 17 18288
* 584 18288
+ 18992 18993
= 18994 1
+ 18964 18990
+ 18967 18993
= 18997 18984
= 18993 1
+ 1191 1287
+ 8052 7594
= 19001 1
+ 3283 1287
+ 909 7594
= 19004 13035
spec 13632 112 13633
refl 19003
law 19007
subst 19005 1287 869 19006 19008
+ 1 7594
= 19001 19010
refl 19000
law 19012
subst 19011 1191 3283 13634 19013
subst 19002 19003 18965 19009 19014
* 584 8
+ 8052 1551
= 19016 19017
* 591 8
* 591 5
+ 19020 1946
= 19019 19021
all 19022
spec 74 267 1894
spec 19023 1 19024
spec 19018 112 19025
subst 18999 19000 18965 19015 19026
refl 18996
law 19028
subst 18998 18990 18965 19027 19029
+ 1 18993
= 18994 19031
= 18992 1
+ 59 4290
+ 69 3202
= 19035 15964
refl 19034
law 19037
subst 19036 59 64 4305 19038
spec 13174 1 13175
spec 72 112 19040
subst 19033 19034 18964 19039 19041
refl 18991
law 19043
subst 19032 18989 18964 19042 19044
subst 18995 18996 18966 19030 19045
* 18961 1
+ 70 1551
= 19047 19048
* 135 1
+ 326 59
= 19050 19051
all 19052
spec 80 5 1894
spec 19053 267 19054
spec 19049 7768 19055
subst 18963 18991 18966 19046 19056
subst 18963 18966 18955 18988 19057
* 2172 113
* 18961 7821
= 19060 19047
refl 19059
law 19062
subst 19061 113 7768 18366 19063
* 1 7821
= 18957 19065
spec 13266 5 13267
refl 18956
law 19068
subst 19066 547 2172 19067 19069
subst 18959 19059 18960 19064 19070
subst 18959 18960 18955 19058 19071
subst 18958 18956 18955 19072 19069
+ 3283 4290
+ 64 19074
+ 869 19075
+ 909 3202
+ 4280 19077
+ 1971 19078
= 19079 1
+ 869 19074
+ 64 19081
+ 1971 19077
+ 4280 19083
= 19084 13800
= 19083 1
+ 869 4290
+ 3283 19087
+ 1971 3202
+ 909 19089
= 19090 13035
+ 1971 1
+ 1 1971
= 19092 19093
spec 15 869 1894
spec 19094 4290 19095
refl 19088
law 19097
subst 19091 19087 18953 19096 19098
+ 1971 13035
+ 909 19092
= 19100 19101
+ 2005 8
+ 2005 1
+ 5 19104
= 19103 19105
all 19106
spec 34 869 1894
spec 19107 3283 19108
spec 19102 4290 19109
subst 19086 19088 18954 19099 19110
refl 19082
law 19112
subst 19085 19081 18954 19111 19113
+ 1971 13800
+ 4280 19092
= 19115 19116
spec 19107 64 19108
spec 19117 19074 19118
subst 19080 19082 18955 19114 19119
* 547 1
+ 4290 19121
+ 869 19122
+ 1971 18943
= 19124 19092
= 18943 1
+ 64 3283
+ 4290 19127
+ 4280 909
+ 3202 19129
= 19130 1
+ 4290 3283
+ 64 19132
+ 3202 909
+ 4280 19134
= 19135 13800
spec 15965 3283 15966
refl 19133
law 19138
subst 19136 19132 19074 19137 19139
spec 18389 3283 18390
subst 19131 19133 19075 19140 19141
= 18943 15109
= 18942 1
* 2172 1
* 18961 5
= 19146 1
+ 59 1191
+ 69 8052
= 19149 1
+ 64 1191
+ 4280 8052
= 19152 13800
refl 19151
law 19154
subst 19153 1191 3283 13634 19155
= 19149 13638
refl 19148
law 19158
subst 19157 59 64 4305 19159
subst 19150 19151 19127 19156 19160
spec 19049 1 19055
subst 19147 19148 19127 19161 19162
= 18942 64
refl 19121
law 19165
subst 19164 547 2172 19067 19166
subst 19144 19145 19127 19163 19167
refl 19122
law 19169
subst 19143 19121 19127 19168 19170
subst 19126 19128 19075 19142 19171
refl 19123
law 19173
subst 19125 19122 19075 19172 19174
+ 1 18943
= 18944 19176
+ 1287 19122
refl 19178
law 19179
subst 19177 1287 869 19006 19180
subst 18952 19123 19076 19175 19181
subst 18952 19076 18955 19120 19182
subst 18952 18955 18956 19073 19183
subst 18946 113 17 18951 19184
subst 18936 547 127 18941 19185
mp 18932 18933 19186
intro 19187
mp 18929 1894 19188
intro 19189
gen 19190
mp 116 1894 19191
intro 19192
dne 19193
mp 18924 1894 19194
intro 19195
gen 19196
mp 131 1894 19197
intro 19198
dne 19199
intro 19200
intro 19201
gen 19202
gen 19203
gen 19204
gen 19205
mp 158 18919 19206
intro 19207
+ 7731 1
= 19209 133
imp 19210 89
all 19211
imp 19212 89
+ 1290 1
= 19214 7731
imp 19215 89
all 19216
imp 19217 89
+ 7731 8
= 19219 133
spec 19216 8 1894
+ 1290 18
= 19222 7768
+ 12953 1
= 19222 19224
= 19222 1
+ 5 7794
+ 1 19227
+ 547 113
+ 12953 7821
= 1 19230
= 19230 1
+ 2172 7768
+ 18961 18288
= 19234 1
+ 1 7794
+ 5 19236
spec 32 7794 13421
+ 267 7768
+ 5 19239
+ 584 18288
+ 17 19241
= 19242 25
= 19241 1
+ 1 7731
+ 5 1290
= 19246 8
spec 13266 112 13267
refl 19245
law 19249
subst 19247 7731 7794 19248 19250
+ 591 8
+ 5 1895
= 19252 19253
all 19254
spec 34 267 1894
spec 19255 1 19256
spec 7759 112 19257
subst 19244 19245 19236 19251 19258
refl 19240
law 19260
subst 19243 19239 19236 19259 19261
+ 18961 1
+ 17 1500
= 19263 19264
spec 13065 267 13066
spec 19265 7768 19266
subst 19235 19240 19237 19262 19267
subst 19235 19237 19228 19238 19268
+ 2172 113
+ 18961 7821
= 19271 19263
refl 19270
law 19273
subst 19272 113 7768 18366 19274
+ 1 7821
= 19230 19276
refl 19229
law 19278
subst 19277 547 2172 19067 19279
subst 19232 19270 19233 19275 19280
subst 19232 19233 19228 19269 19281
subst 19231 19229 19228 19282 19279
+ 7794 13
+ 127 584
+ 19285 13116
= 19286 1
+ 1 2172
+ 112 19288
+ 5 18961
+ 127 19290
= 19291 1
+ 112 2172
+ 1 19293
+ 127 18961
+ 5 19295
= 19296 8
+ 127 25
= 19298 18871
spec 13563 5 13564
spec 19299 267 19300
refl 19294
law 19302
subst 19297 19293 19227 19301 19303
spec 7804 2172 13571
subst 19292 19294 19228 19304 19305
+ 267 13
+ 112 19307
+ 584 13116
+ 127 19309
= 19310 128
= 19309 1
+ 1 547
+ 5 12953
= 19314 8
refl 19313
law 19316
subst 19315 547 2172 19067 19317
spec 7759 5 19257
subst 19312 19313 19288 19318 19319
refl 19308
law 19321
subst 19311 19307 19288 19320 19322
+ 19285 1
+ 127 1500
= 19324 19325
+ 547 1
= 19327 13560
all 19328
spec 23 112 1894
spec 19329 267 19330
spec 19326 13 19331
subst 19287 19308 19289 19323 19332
subst 19287 19289 19228 19306 19333
+ 7794 8
+ 19285 18
= 19336 19324
refl 19335
law 19338
subst 19337 8 13 13363 19339
+ 1 18
= 19222 19341
refl 19219
law 19343
subst 19342 7731 7794 19248 19344
subst 19226 19335 19284 19340 19345
subst 19226 19284 19228 19334 19346
subst 19226 19228 19229 19283 19347
subst 19225 113 17 18951 19348
subst 19223 547 127 18941 19349
mp 19220 19221 19350
intro 19351
mp 19218 1894 19352
intro 19353
gen 19354
mp 116 1894 19355
intro 19356
dne 19357
mp 19213 1894 19358
intro 19359
gen 19360
mp 131 1894 19361
intro 19362
dne 19363
intro 19364
intro 19365
gen 19366
gen 19367
gen 19368
gen 19369
mp 145 19208 19370
intro 19371
= 7802 17
spec 5606 8 1894
+ 267 18
= 19375 1
= 19375 13
= 1 10599
subst 19378 7821 112 1894 10721
refl 112
law 19380
subst 3637 112 7821 19379 19381
+ 1 18288
+ 10599 5
= 1 19384
= 19384 1
+ 10893 5
= 19387 1
+ 5 2111
spec 32 127 13421
+ 17 547
= 19391 25
spec 7748 1 7749
refl 7803
law 19394
subst 19392 128 2111 19393 19395
+ 10893 1
+ 17 1119
= 19397 19398
spec 13065 127 13066
spec 19399 1 19400
subst 19388 7803 19389 19396 19401
subst 19388 19389 19383 19390 19402
= 19384 13
spec 7748 5 7749
refl 7822
law 19406
subst 19404 7821 18288 19405 19407
subst 19386 18893 19383 19403 19408
subst 19385 7822 19383 19409 19407
+ 127 13
+ 267 13116
= 19412 1
+ 5 10599
= 19414 8
refl 19276
law 19416
subst 19415 7821 18288 19405 19417
spec 7760 1 7761
spec 13562 5 19419
subst 19413 19276 19383 19418 19420
= 19375 1119
refl 7802
law 19423
subst 19422 8 13 13363 19424
subst 19376 19411 19383 19421 19425
subst 19376 19383 7822 19410 19426
subst 19377 7821 112 19382 19427
subst 19376 113 17 18951 19428
mp 19373 19374 19429
intro 19430
mp 5608 1894 19431
intro 19432
gen 19433
mp 116 1894 19434
intro 19435
dne 19436
mp 1432 1894 19437
intro 19438
gen 19439
mp 116 1894 19440
intro 19441
dne 19442
intro 19443
intro 19444
gen 19445
gen 19446
gen 19447
mp 126 19372 19448
intro 19449
= 15676 1
spec 106 0 1894
= 7497 1
subst 19453 5 1 1894 15680
mp 19451 19452 19454
intro 19455
intro 19456
gen 19457
gen 19458
mp 111 19450 19459
intro 19460
= 15701 193
spec 100 51 1894
= 1 6
subst 19464 193 304 15720 18686
subst 15705 304 193 19465 15703
mp 19462 19463 19466
intro 19467
gen 19468
mp 103 19461 19469
intro 19470
spec 95 1 1894
spec 3 1 1894
mp 3 19472 19473
intro 19474
gen 19475
mp 98 19471 19476
intro 19477
= 15706 1
spec 90 0 1894
mp 19479 19480 15710
intro 19481
gen 19482
mp 93 19478 19483
intro 19484
* 69 193
* 17 221
= 19486 19487
imp 84 19488
all 19489
* 59 0
* 1 0
* 5 19492
= 19491 19493
ind 84
* 69 0
= 19496 1
* 5 0
* 17 0
= 19499 70
= 1 19498
mul0 1
law 19502
refl 19492
law 19504
subst 19501 19492 0 19503 19505
refl 19498
law 19507
subst 19500 0 19492 19506 19508
= 1 19499
mul0 5
law 19511
subst 19510 19498 0 19512 19508
subst 3043 19498 19493 19509 19513
mul0 59
law 19515
subst 19497 0 19493 19514 19516
mp 19494 19495 19517
* 421 6
= 19519 1
+ 82 69
* 421 5
+ 19522 421
= 19523 1
+ 83 69
+ 16368 421
= 19526 1
+ 59 5
* 17 19528
+ 69 17
* 112 19530
= 19531 326
= 1 18262
mulS 5 1
law 19534
refl 221
law 19536
subst 19533 221 19528 19535 19537
refl 19529
law 19539
subst 19532 19528 221 19538 19540
= 1 19531
+ 69 1
* 112 19543
+ 16368 326
= 19544 19545
spec 13975 59 13976
spec 19546 5 19547
subst 19542 19529 19525 19548 19540
subst 19527 19529 19487 19541 19549
= 19523 15459
refl 19521
law 19552
subst 19551 82 83 1894 19553
subst 19524 19525 19487 19550 19554
mulS 69 1
law 19556
subst 19520 19521 19487 19555 19557
intro 19558
gen 19559
mp 19490 19518 19560
gen 19561
gen 19562
mp 87 19485 19563
intro 19564
+ 112 17
* 19566 5
= 19567 1
* 1 18
* 5 19566
= 19570 1
+ 1178 64
+ 4290 4280
= 19573 1
+ 70 64
+ 148 4280
+ 148 1
= 19576 19577
spec 66 1 1894
spec 65 5 19579
refl 19575
law 19581
subst 19578 64 59 19580 19582
= 19573 18342
spec 65 17 19579
refl 19572
law 19586
subst 19584 1178 70 19585 19587
subst 19574 19575 77 19583 19588
* 5 113
+ 4290 59
= 19590 19591
spec 73 17 13210
spec 19592 5 19593
subst 19571 19572 77 19589 19594
* 19566 1
* 1 19566
= 19596 19597
spec 66 18 1894
spec 19598 1 19599
subst 19568 19569 77 19595 19600
gen 19601
gen 19602
gen 19603
mp 81 19565 19604
intro 19605
* 17 18467
+ 69 220
= 19607 19608
imp 72 19609
all 19610
* 5 15706
+ 59 19498
= 19612 19613
ind 72
* 17 15676
= 19616 1
= 69 1
+ 59 0
+ 69 0
= 19620 19543
refl 19619
law 19622
subst 19621 0 19498 19513 19623
= 1 19620
add0 59
law 19626
subst 19625 19619 59 19627 19623
subst 19618 19619 19613 19624 19628
= 19616 70
refl 19612
law 19631
subst 19630 15706 1 15710 19632
subst 19617 59 19613 19629 19633
mp 19614 19615 19634
* 112 18483
= 19636 1
* 17 9
* 112 18481
= 19639 1
+ 68 17
* 112 18
+ 19642 112
= 19643 1
+ 71 17
+ 421 148
+ 19646 112
= 19647 1
+ 70 17
+ 69 19649
+ 148 112
+ 421 19651
+ 421 1
= 19652 19653
mulS 17 1
law 19655
subst 18183 220 19649 19656 18185
refl 19650
law 19658
subst 19654 19649 220 19657 19659
+ 19646 1
+ 421 19577
= 19661 19662
+ 4145 5
+ 19664 1
+ 4145 8
= 19665 19666
all 19667
spec 23 69 1894
spec 19668 70 19669
spec 19663 17 19670
subst 19648 19650 19608 19660 19671
= 19643 7768
refl 19641
law 19674
subst 19673 68 71 1894 19675
subst 19644 19645 19608 19672 19676
mulS 17 8
law 19678
subst 19640 19641 19608 19677 19679
= 19636 326
refl 19607
law 19682
subst 19681 18467 9 18486 19683
subst 19637 19638 19608 19680 19684
intro 19685
gen 19686
mp 19611 19635 19687
gen 19688
gen 19689
mp 75 19606 19690
intro 19691
= 221 17227
imp 65 19693
all 19694
= 19492 48
ind 65
= 19498 1
* 0 5
= 1 19699
spec 49 1 1894
refl 48
law 19702
subst 19700 48 0 19701 19703
subst 19698 0 48 19704 19503
mp 19696 19697 19705
= 18262 1
= 19530 1
+ 64 5
* 6 17
= 1 19710
spec 62 1 1894
spec 61 5 19712
refl 17227
law 19714
subst 19711 17227 19709 19713 19715
= 19530 42
refl 19528
law 19718
subst 19717 59 64 1894 19719
subst 19708 19709 17227 19716 19720
subst 19707 19528 17227 19721 19535
intro 19722
gen 19723
mp 19695 19706 19724
gen 19725
mp 67 19692 19726
intro 19727
* 6 193
+ 221 193
= 19729 19730
imp 61 19731
all 19732
+ 19492 0
= 17350 19734
ind 61
= 17354 1
+ 19498 0
= 1 19738
add0 19492
law 19740
refl 19734
law 19742
subst 19739 19734 19492 19741 19743
subst 3043 19492 19734 19744 19506
subst 19737 0 19734 19745 17358
mp 19735 19736 19746
* 168 6
= 19748 1
+ 15929 168
= 19750 1
+ 60 6
+ 69 5
+ 19753 168
= 19754 1
+ 60 5
s 19756
+ 19753 17
s 19758
= 19759 1
+ 19528 1
s 19761
+ 19530 5
s 19763
= 19764 1
+ 19528 193
+ 19530 6
= 19767 18711
refl 19766
law 19769
subst 19768 19528 221 19538 19770
= 1 19767
addS 19528 1
law 19773
subst 19772 19766 19762 19774 19770
subst 19765 19766 19730 19771 19775
= 19759 193
+ 19753 1
+ 19543 5
= 19778 19779
+ 517 1
+ 19653 5
= 19781 19782
all 19783
spec 29 59 1894
spec 19784 1 19785
spec 19780 5 19786
refl 19757
law 19788
subst 19777 19756 19761 19787 19789
subst 19760 19762 19730 19776 19790
addS 60 5
law 19792
subst 19755 19757 19730 19791 19793
= 19750 18715
subst 19795 58 60 1894 17478
subst 19751 19752 19730 19794 19796
mulS 6 1
law 19798
subst 19749 17476 19730 19797 19799
intro 19800
gen 19801
mp 19733 19747 19802
gen 19803
mp 63 19728 19804
intro 19805
* 51 193
= 19807 193
imp 56 19808
all 19809
* 51 0
= 19811 0
ind 56
mul0 51
law 19814
mp 19812 19813 19815
* 51 6
= 19817 1
+ 55 51
+ 233 51
= 19820 1
+ 55 0
s 19822
+ 233 0
s 19824
= 19825 1
s 55
= 234 193
refl 19827
law 19829
subst 19828 55 1 1894 19830
= 19825 193
add0 55
law 19833
refl 19823
law 19835
subst 19832 19822 55 19834 19836
subst 19826 19827 193 19831 19837
addS 55 0
law 19839
subst 19821 19823 193 19838 19840
mulS 51 1
law 19842
subst 19818 19819 193 19841 19843
intro 19844
gen 19845
mp 19810 19816 19846
mp 57 19806 19847
intro 19848
= 1845 1
+ 19492 1
+ 19498 5
= 19852 1
= 19852 13
refl 19851
law 19855
subst 19854 19492 0 19503 19856
subst 19853 2 1 19473 19857
mulS 1 0
law 19859
subst 19850 19851 1 19858 19860
gen 19861
mp 54 19849 19862
intro 19863
* 0 193
= 19865 0
imp 49 19866
all 19867
* 0 0
= 19869 0
ind 49
mul0 0
law 19872
mp 19870 19871 19873
* 0 6
= 19875 1
+ 48 0
+ 19699 0
= 19878 1
add0 48
law 19880
subst 19879 48 0 1894 19881
mulS 0 1
law 19883
subst 19876 19877 0 19882 19884
intro 19885
gen 19886
mp 19868 19874 19887
mp 50 19864 19888
intro 19889
= 113 25
imp 19891 8449
= 128 8
imp 19893 18195
all 19894
spec 40 17 1894
spec 19895 5 19896
spec 19892 1 19897
= 135 1
= 18768 1
spec 14 5 15702
subst 19900 13 8 19901 1894
subst 19899 42 8 19902 18804
mp 36 19898 19903
intro 19904
gen 19905
gen 19906
gen 19907
mp 47 19890 19908
intro 19909
+ 17 193
= 19911 18467
imp 19912 37
imp 38 19913
all 19914
= 15676 15706
imp 19916 104
ind 38
subst 19453 15706 1 15710 1894
subst 1616 15676 1 19919 18727
intro 19920
mp 19917 19918 19921
= 18763 9
inj 25 8
law 19924
+ 112 6
= 19926 1
subst 19927 18467 9 18486 1894
= 1 19926
addS 17 1
law 19930
refl 19911
law 19932
subst 19929 19911 18763 19931 19933
subst 18766 19911 9 19928 19934
mp 19923 19925 19935
mp 36 1894 19936
intro 19937
intro 19938
gen 19939
mp 19915 19922 19940
gen 19941
gen 19942
mp 41 19910 19943
intro 19944
+ 112 18
= 19946 1
+ 19566 5
= 19948 1
+ 13116 1
+ 17 112
+ 19951 1
= 19952 13827
spec 13065 17 13066
spec 19953 1 19954
= 19948 13
spec 7769 5 7770
refl 19
law 19958
subst 19956 18 13116 19957 19959
subst 19949 19950 31 19955 19960
= 1 19948
+ 19566 1
= 19963 13826
spec 7824 5 7825
spec 19964 1 19965
subst 19962 19 20 19966 19959
subst 19947 19 31 19961 19967
gen 19968
gen 19969
gen 19970
mp 35 19945 19971
intro 19972
+ 17 13
+ 135 17
= 1 19975
spec 7824 1 7825
spec 13064 5 19977
refl 26
law 19979
subst 19976 26 19974 19978 19980
= 19946 113
refl 20
law 19983
subst 19982 8 13 13363 19984
subst 19947 19974 26 19981 19985
subst 19949 20 26 19986 19966
gen 19987
gen 19988
gen 19989
mp 30 19973 19990
intro 19991
+ 18 193
+ 17 18467
= 19993 19994
imp 21 19995
all 19996
+ 8 0
+ 5 15706
= 19998 19999
ind 21
+ 18 0
= 20002 1
= 18 25
= 1 15676
refl 15706
law 20006
subst 20005 15706 1 15710 20007
refl 8
law 20009
subst 20004 1 15706 20008 20010
add0 8
law 20012
subst 20003 8 19999 20011 20013
mp 20000 20001 20014
+ 19566 6
= 20016 1
s 19
s 19948
= 20019 1
s 20
s 19946
= 20022 1
+ 17 9
+ 112 18481
= 20025 113
refl 20024
law 20027
subst 20026 9 18467 18489 20028
= 1 20025
addS 17 8
law 20031
subst 20030 20024 20021 20032 20028
subst 20023 20024 19994 20029 20033
= 20019 193
refl 20018
law 20036
subst 20035 19 20 1894 20037
subst 20020 20021 19994 20034 20038
addS 18 1
law 20040
subst 20017 20018 19994 20039 20041
intro 20042
gen 20043
mp 19997 20015 20044
gen 20045
gen 20046
mp 24 19992 20047
intro 20048
= 18467 15648
imp 14 20050
all 20051
= 15706 2
ind 14
+ 0 5
= 1 20055
refl 2
law 20057
subst 20056 2 1 19473 20058
subst 19451 1 2 20059 15710
mp 20053 20054 20060
s 13
= 1 15651
spec 11 1 1894
spec 10 5 20064
subst 20063 15648 20062 20065 15722
= 18481 193
refl 9
law 20068
subst 20067 8 13 1894 20069
subst 18482 20062 15648 20066 20070
subst 18723 9 15648 20071 18486
intro 20072
gen 20073
mp 20052 20061 20074
gen 20075
mp 16 20049 20076
intro 20077
+ 6 193
s 18467
= 20079 20080
imp 10 20081
all 20082
+ 193 0
= 20084 15707
ind 10
+ 6 0
= 20087 1
subst 18667 1 15706 20008 18686
add0 193
law 20090
subst 20088 193 15707 20089 20091
mp 20085 20086 20092
+ 168 6
= 20094 1
s 7
s 15654
= 20097 1
s 9
s 18481
= 20100 193
refl 20099
law 20102
subst 20101 9 18467 18489 20103
= 20097 193
refl 20096
law 20106
subst 20105 7 9 1894 20107
subst 20098 20099 20080 20104 20108
addS 6 1
law 20110
subst 20095 20096 20080 20109 20111
intro 20112
gen 20113
mp 20083 20093 20114
gen 20115
mp 12 20078 20116
intro 20117
+ 0 193
= 20119 193
imp 3 20120
all 20121
+ 0 0
= 20123 0
ind 3
add0 0
law 20126
mp 20124 20125 20127
+ 0 6
= 20129 1
s 2
s 20055
= 20132 193
refl 20131
law 20134
subst 20133 2 1 1894 20135
addS 0 1
law 20137
subst 20130 20131 193 20136 20138
intro 20139
gen 20140
mp 20122 20128 20141
mp 4 20118 20142"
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
    (link Peanis.Theory.pa target part9.rest 9 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n3 * n1) = 0) → (n6 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n4) = (n3 * n1)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n3 * n1) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n1 = 0) → (n6 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n3 * n1) = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((n7 * n4) = (n3 * n1)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n3 * n1) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n4)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n1 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((n7 * n5) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n5)) → False))))))) → (n4 = n5))))))))))) :=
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
