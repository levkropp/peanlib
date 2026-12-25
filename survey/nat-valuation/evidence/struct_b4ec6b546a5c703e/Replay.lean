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
imp 9 154
all 155
all 156"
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
imp 1429 89
all 1604
hyp
imp 1399 1453
imp 1218 1453
imp 251 1100
all 1609
all 1610
imp 1611 953
imp 1612 89
imp 1613 89
imp 247 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
= 1043 112
imp 1623 89
imp 1622 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
= 1413 112
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1219 1634
imp 1412 1635
imp 1636 89
imp 1629 1637
imp 1638 89
imp 1639 89
imp 1608 1640
imp 1641 89
imp 1642 89
imp 1607 1643
imp 1644 89
imp 1333 1453
imp 1335 1453
imp 251 1250
all 1648
all 1649
imp 1650 953
imp 1651 89
imp 1652 89
imp 247 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
= 64 127
imp 1662 89
imp 1661 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1372 1273
imp 1233 1669
imp 1670 89
imp 1668 1671
imp 1672 89
imp 1673 89
imp 1647 1674
imp 1675 89
imp 1676 89
imp 1646 1677
imp 1678 89
imp 1679 1218
imp 1388 1680
+ 591 1
= 1682 51
imp 1683 89
all 1684
imp 1685 89
imp 1686 1494
= 267 0
imp 1688 1494
= 169 1234
imp 1690 89
all 1691
imp 1692 89
v n12
* 5 1694
s 1695
+ 1696 1
= 1697 273
imp 1698 89
all 1699
imp 1700 89
+ 278 1695
= 127 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 266 1709
imp 1693 1710
all 1711
all 1712
s 762
* 1714 5
s 1715
= 737 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 112
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1713 1730
imp 1731 89
imp 1732 89
imp 247 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
= 1043 584
imp 1742 89
imp 1741 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
= 232 591
imp 1749 89
all 1750
imp 1751 89
imp 1688 89
* 591 1
= 1754 112
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1752 1760
imp 1761 89
imp 1748 1762
imp 1763 89
imp 1764 89
imp 1689 1765
imp 1766 89
imp 1767 89
imp 1687 1768
imp 1769 89
imp 1686 1400
imp 1688 1400
imp 996 1710
all 1773
all 1774
imp 1775 1031
imp 1776 89
imp 1777 89
imp 247 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
= 64 584
imp 1787 89
imp 1786 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
= 1754 5
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1753 1798
imp 1752 1799
imp 1800 89
imp 1793 1801
imp 1802 89
imp 1803 89
imp 1772 1804
imp 1805 89
imp 1806 89
imp 1771 1807
imp 1808 89
= 127 5
imp 1809 1810
imp 1770 1811
all 1812
all 1813
+ 762 1
= 1815 51
imp 1816 89
all 1817
imp 1818 89
imp 1819 1335
= 584 0
imp 1821 1335
v n13
* 5 1823
s 1824
+ 1825 1
= 1826 273
imp 1827 89
all 1828
imp 1829 89
+ 278 1824
= 127 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
imp 266 1838
imp 1277 1839
all 1840
all 1841
imp 1842 1297
imp 1843 89
imp 1844 89
imp 247 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
= 1043 591
imp 1854 89
imp 1853 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
= 232 762
imp 1861 89
all 1862
imp 1863 89
imp 1821 89
* 762 1
= 1866 112
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1864 1872
imp 1873 89
imp 1860 1874
imp 1875 89
imp 1876 89
imp 1822 1877
imp 1878 89
imp 1879 89
imp 1820 1880
imp 1881 89
imp 1819 1400
imp 1821 1400
imp 996 1839
all 1885
all 1886
imp 1887 1031
imp 1888 89
imp 1889 89
imp 247 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
= 64 591
imp 1899 89
imp 1898 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
= 1866 5
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1865 1910
imp 1864 1911
imp 1912 89
imp 1905 1913
imp 1914 89
imp 1915 89
imp 1884 1916
imp 1917 89
imp 1918 89
imp 1883 1919
imp 1920 89
imp 1921 1595
imp 1882 1922
all 1923
all 1924
all 1925
+ 795 1
= 1927 51
imp 1928 89
all 1929
imp 1930 89
imp 1931 1335
v n14
* 5 1933
s 1934
+ 1935 1
= 1936 273
imp 1937 89
all 1938
imp 1939 89
+ 278 1934
= 127 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
imp 266 1948
imp 1277 1949
all 1950
all 1951
imp 1952 1297
imp 1953 89
imp 1954 89
imp 247 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 1528
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
= 232 795
imp 1969 89
all 1970
imp 1971 89
* 795 1
= 1973 112
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1538 1978
imp 1972 1979
imp 1980 89
imp 1968 1981
imp 1982 89
imp 1983 89
imp 1495 1984
imp 1985 89
imp 1986 89
imp 1932 1987
imp 1988 89
imp 1931 1400
imp 996 1949
all 1991
all 1992
imp 1993 1031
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
imp 2004 1573
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
= 1973 5
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 1538 2014
imp 1972 2015
imp 2016 89
imp 2009 2017
imp 2018 89
imp 2019 89
imp 1557 2020
imp 2021 89
imp 2022 89
imp 1990 2023
imp 2024 89
imp 2025 1595
imp 1989 2026
all 2027
all 2028
all 2029
all 2030
spec 1602 112 1606
spec 2031 17 2032
spec 1926 5 2033
spec 1814 1 2034
spec 1598 0 2035
spec 1681 17 2036
mp 1429 2037 1606
refl 0
law 2039
intro 2040
mp 1607 1606 2041
mp 1608 1606 2041
imp 251 1012
all 2044
all 2045
imp 2046 291
imp 2047 89
imp 2048 89
imp 247 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
* 51 17
= 2058 17
imp 2059 89
imp 2057 2060
imp 2061 89
spec 1627 51 1606
spec 302 112 1606
mp 2057 1606 2064
spec 56 17 1606
mp 2059 2065 2066
intro 2067
mp 2062 2063 2068
intro 2069
mp 1629 1606 2070
intro 1606
intro 2072
mp 1636 2071 2073
intro 2074
mp 1639 2043 2075
intro 2076
mp 1642 2042 2077
intro 2078
mp 1645 2038 2079
mp 1400 1606 2080
intro 2081
gen 2082
mp 1605 1606 2083
intro 2084
dne 2085
intro 2086
gen 2087
intro 2088
gen 2089
gen 2090
intro 2091
imp 1492 89
= 25 127
imp 2094 89
all 2095
imp 2096 89
= 1329 5
imp 2098 89
all 2099
imp 2100 89
= 8 267
imp 2102 89
all 2103
imp 2104 89
= 127 1
imp 2105 2106
imp 2101 2107
spec 214 112 1606
spec 2108 5 2109
= 59 584
imp 2111 89
all 2112
imp 2113 89
imp 1526 2114
all 2115
imp 2116 1314
imp 1314 2116
imp 2118 89
imp 2117 2119
imp 1571 1572
all 2121
imp 1165 1710
all 2123
all 2124
imp 2125 1352
imp 2126 89
imp 2127 89
imp 247 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 1787
all 2137
= 59 591
imp 2139 89
all 2140
imp 2141 89
imp 1741 2142
all 2143
= 1329 112
imp 2145 89
all 2146
imp 2147 89
imp 2144 2148
imp 2148 2144
imp 2150 89
imp 2149 2151
imp 2152 89
imp 1798 2153
imp 2138 2154
imp 1753 2155
imp 1752 2156
imp 1898 1899
all 2158
= 169 1496
imp 2160 89
all 2161
imp 2162 89
imp 2163 1839
all 2164
all 2165
s 795
* 2167 5
s 2168
= 737 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 112
= 17 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
imp 2166 2183
imp 2184 89
imp 2185 89
imp 247 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
= 59 762
imp 2195 89
all 2196
imp 2197 89
imp 2194 2198
all 2199
= 1488 17
imp 2201 89
all 2202
imp 2203 89
imp 2200 2204
imp 2204 2200
imp 2206 89
imp 2205 2207
imp 2208 89
imp 1910 2209
imp 2159 2210
imp 1865 2211
imp 1864 2212
all 2213
imp 2004 1265
all 2215
= 169 1694
imp 2217 89
all 2218
imp 2219 89
imp 2220 1949
all 2221
all 2222
s 1234
* 2224 5
s 2225
= 737 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 112
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
imp 2239 89
imp 2223 2240
imp 2241 89
imp 2242 89
imp 247 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 569
all 2252
= 1682 17
imp 2254 89
all 2255
imp 2256 89
imp 2253 2257
imp 2257 2253
imp 2259 89
imp 2258 2260
imp 2261 89
imp 2014 2262
imp 2216 2263
imp 1219 2264
imp 1972 2265
all 2266
all 2267
= 232 1234
imp 2269 89
all 2270
imp 2271 89
v n15
* 5 2273
s 2274
+ 2275 1
= 2276 273
imp 2277 89
all 2278
imp 2279 89
+ 278 2274
= 127 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
imp 266 2288
imp 996 2289
all 2290
all 2291
imp 2292 1031
imp 2293 89
imp 2294 89
imp 247 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 1265
all 2304
* 1234 1
= 2306 5
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 1277 2289
all 2312
all 2313
imp 2314 1297
imp 2315 89
imp 2316 89
imp 247 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 569
all 2326
imp 2327 1314
imp 1314 2327
imp 2329 89
imp 2328 2330
imp 2331 89
imp 2311 2332
imp 2305 2333
imp 1219 2334
imp 2272 2335
all 2336
all 2337
all 2338
spec 1327 267 1606
spec 2339 112 2340
spec 2268 127 2341
spec 2214 5 2342
spec 2157 1 2343
= 1682 5
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
= 7 591
imp 2350 89
all 2351
imp 2352 89
imp 2349 2353
spec 631 267 1606
spec 2354 51 2355
mp 2093 2356 1606
mp 1537 2344 2357
mp 1538 2358 1606
imp 1686 1218
imp 1688 1218
imp 2136 1788
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 1801
imp 2367 89
imp 2368 89
imp 2361 2369
imp 2370 89
imp 2371 89
imp 2360 2372
imp 2373 89
imp 2374 2138
imp 1921 2159
all 2376
imp 2004 1403
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 1219 2014
imp 1972 2383
imp 2384 89
imp 2382 2385
imp 2386 89
imp 2387 89
imp 1402 2388
imp 2389 89
imp 2390 89
imp 1990 2391
imp 2392 89
imp 2393 2216
all 2394
all 2395
spec 1434 267 1606
spec 2396 127 2397
spec 2377 5 2398
spec 2375 1 2399
mp 1594 2400 1606
mp 2122 2359 2401
imp 2374 1800
imp 1921 1912
all 2404
imp 2393 2384
all 2406
all 2407
spec 1439 267 1606
spec 2408 127 2409
spec 2405 5 2410
spec 2403 1 2411
mp 1594 2412 1606
mp 1537 2413 2357
mp 1538 2414 1606
mp 1583 2402 2415
mp 2117 1606 1606
intro 2417
intro 2418
mp 2120 2416 2419
intro 2420
dne 2421
imp 1741 1788
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 1801
imp 2428 89
imp 2429 89
imp 1689 2430
imp 2431 89
imp 2432 89
imp 1687 2433
imp 2434 89
imp 2435 2144
imp 1898 2198
all 2437
imp 1921 2438
all 2439
imp 2004 569
all 2441
imp 2393 2442
all 2443
all 2444
spec 1446 267 1606
spec 2445 127 2446
spec 2440 112 2447
spec 2436 17 2448
mp 1555 2449 1606
mp 2116 2422 2450
mp 1314 2110 2451
imp 1571 2114
all 2453
imp 2454 2097
imp 2097 2454
imp 2456 89
imp 2455 2457
imp 1526 1527
all 2459
imp 1741 1787
all 2461
imp 2136 2142
all 2463
= 113 267
imp 2465 89
all 2466
imp 2467 89
imp 2464 2468
imp 2468 2464
imp 2470 89
imp 2469 2471
imp 2472 89
imp 1798 2473
imp 2462 2474
imp 1753 2475
imp 1752 2476
imp 1853 2198
all 2478
imp 2479 1314
imp 1314 2479
imp 2481 89
imp 2480 2482
imp 2483 89
imp 1910 2484
imp 2159 2485
imp 1865 2486
imp 1864 2487
all 2488
imp 1693 1949
all 2490
all 2491
imp 2492 1730
imp 2493 89
imp 2494 89
imp 247 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 569
all 2504
= 1329 17
imp 2506 89
all 2507
imp 2508 89
imp 2505 2509
imp 2509 2505
imp 2511 89
imp 2510 2512
imp 2513 89
imp 2014 2514
imp 2216 2515
imp 1219 2516
imp 1972 2517
all 2518
all 2519
spec 2339 5 2340
spec 2520 127 2521
spec 2489 112 2522
spec 2477 17 2523
mp 1537 2524 2357
mp 1538 2525 1606
imp 2435 2462
spec 2377 112 2398
spec 2527 17 2528
mp 1555 2529 1606
mp 2460 2526 2530
imp 2435 1800
spec 2405 112 2410
spec 2532 17 2533
mp 1555 2534 1606
mp 1537 2535 2357
mp 1538 2536 1606
mp 1544 2531 2537
mp 2455 1606 1606
intro 2539
intro 2540
mp 2458 2538 2541
intro 2542
dne 2543
imp 2374 2464
spec 2440 5 2447
spec 2545 1 2546
mp 1594 2547 1606
mp 2454 2544 2548
mp 2097 2452 2549
mp 1595 1606 2550
intro 2551
= 1 17
imp 1571 1456
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 1466 1583
imp 1537 2559
imp 2560 89
imp 2558 2561
imp 2562 89
imp 2563 89
imp 1454 2564
imp 2565 89
imp 2566 89
imp 1556 2567
imp 2568 89
imp 1453 1218
imp 2136 1456
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 1466 1798
imp 1752 2576
imp 2577 89
imp 2575 2578
imp 2579 89
imp 2580 89
imp 2570 2581
imp 2582 89
imp 2583 89
imp 2360 2584
imp 2585 89
imp 2586 1218
imp 1898 1456
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 1466 1910
imp 1864 2593
imp 2594 89
imp 2592 2595
imp 2596 89
imp 2597 89
imp 1454 2598
imp 2599 89
imp 2600 89
imp 1883 2601
imp 2602 89
imp 2603 1400
all 2604
spec 1481 267 1606
spec 2605 5 2606
spec 2587 1 2607
imp 191 1218
= 1364 5
imp 2610 89
imp 2136 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
= 1754 17
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 192 2621
imp 1752 2622
imp 2623 89
imp 2616 2624
imp 2625 89
imp 2626 89
imp 2609 2627
imp 2628 89
imp 2629 89
imp 2360 2630
imp 2631 89
subst 2632 127 0 1606 1606
mp 2569 2608 2633
refl 5
law 2635
subst 2553 5 0 2634 2636
imp 1453 1335
= 1043 0
imp 2639 89
imp 1526 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 1466 1544
imp 1537 2646
imp 2647 89
imp 2645 2648
imp 2649 89
imp 2650 89
imp 2638 2651
imp 2652 89
imp 2653 89
imp 1493 2654
imp 2655 89
imp 1453 1494
imp 1741 1456
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 2578
imp 2663 89
imp 2664 89
imp 2657 2665
imp 2666 89
imp 2667 89
imp 1687 2668
imp 2669 89
imp 2670 1494
spec 2605 112 2606
spec 2671 17 2672
imp 191 1494
* 1 127
= 2675 5
imp 2676 89
imp 1741 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
= 1754 127
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 192 2687
imp 1752 2688
imp 2689 89
imp 2682 2690
imp 2691 89
imp 2692 89
imp 2674 2693
imp 2694 89
imp 2695 89
imp 1687 2696
imp 2697 89
subst 2698 127 0 1606 1606
mp 2656 2673 2699
subst 2106 0 5 2637 2700
mp 1595 1606 2701
intro 2702
mp 1538 2552 2703
intro 2704
dne 2705
mp 1595 1606 2706
intro 2707
imp 2374 2360
imp 1921 1883
all 2710
imp 2393 1990
all 2712
all 2713
spec 1486 267 1606
spec 2714 127 2715
spec 2711 5 2716
spec 2709 1 2717
mp 1594 2718 1606
mp 1492 2719 1606
subst 2553 5 0 2720 2636
imp 2435 1687
spec 2711 112 2716
spec 2722 17 2723
mp 1555 2724 1606
mp 1492 2725 1606
subst 2106 0 5 2721 2726
mp 1595 1606 2727
intro 2728
mp 2093 2708 2729
intro 2730
dne 2731
intro 2732
intro 2733
gen 2734
gen 2735
gen 2736
gen 2737
gen 2738
gen 2739
mp 1603 2092 2740
intro 2741
mp 1399 1606 1606
intro 2743
mp 1420 1606 1606
intro 2745
intro 2746
mp 1422 1606 2747
intro 2748
dne 2749
mp 1420 2744 2750
intro 2751
mp 1408 1606 1606
intro 2753
intro 2754
mp 1422 1606 2755
intro 2756
dne 2757
mp 1408 2752 2758
intro 2759
mp 1423 1606 1606
intro 2761
intro 2762
mp 1425 1606 2763
intro 2764
dne 2765
mp 1423 2760 2766
intro 2767
mp 1402 1606 1606
intro 2769
intro 2770
mp 1425 1606 2771
intro 2772
dne 2773
mp 1402 2768 2774
intro 2775
mp 1426 1606 1606
intro 2777
intro 2778
mp 1428 1606 2779
intro 2780
dne 2781
mp 1426 2776 2782
intro 2783
mp 1401 1606 1606
intro 2785
intro 2786
mp 1428 1606 2787
intro 2788
dne 2789
mp 1401 2784 2790
intro 2791
mp 1429 2792 1606
intro 2793
intro 2794
gen 2795
gen 2796
gen 2797
gen 2798
mp 1487 2742 2799
intro 2800
mp 1453 1606 2040
intro 2802
mp 1469 1606 1606
intro 2804
intro 2805
mp 1471 1606 2806
intro 2807
dne 2808
mp 1469 2803 2809
intro 2810
mp 1461 1606 1606
intro 2812
intro 2813
mp 1471 1606 2814
intro 2815
dne 2816
mp 1461 2811 2817
intro 2818
mp 1472 1606 1606
intro 2820
intro 2821
mp 1474 1606 2822
intro 2823
dne 2824
mp 1472 2819 2825
intro 2826
mp 1454 1606 1606
intro 2828
intro 2829
mp 1474 1606 2830
intro 2831
dne 2832
mp 1454 2827 2833
intro 2834
mp 1475 1606 1606
intro 2836
intro 2837
mp 1477 1606 2838
intro 2839
dne 2840
mp 1475 2835 2841
intro 2842
mp 1452 1606 1606
intro 2844
intro 2845
mp 1477 1606 2846
intro 2847
dne 2848
mp 1452 2843 2849
intro 2850
mp 1478 2851 1606
intro 2852
gen 2853
gen 2854
gen 2855
mp 1482 2801 2856
intro 2857
spec 567 5 1606
imp 1363 1365
imp 1555 2860
= 1364 584
imp 2862 89
imp 1741 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 1753 2621
imp 1752 2869
imp 2870 89
imp 2868 2871
imp 2872 89
imp 2873 89
imp 1689 2874
imp 2875 89
imp 2876 89
imp 1687 2877
imp 2878 89
imp 1526 1572
imp 2879 2880
all 2881
imp 1819 1218
imp 1821 1218
imp 1165 1839
all 2885
all 2886
imp 2887 1352
imp 2888 89
imp 2889 89
imp 247 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 1364 591
imp 2899 89
imp 2898 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
= 1866 17
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 1865 2910
imp 1864 2911
imp 2912 89
imp 2905 2913
imp 2914 89
imp 2915 89
imp 2884 2916
imp 2917 89
imp 2918 89
imp 2883 2919
imp 2920 89
imp 1786 1787
imp 2921 2922
all 2923
all 2924
imp 1931 1218
imp 1165 1949
all 2927
all 2928
imp 2929 1352
imp 2930 89
imp 2931 89
imp 247 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 1366
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
= 1973 17
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 1372 2950
imp 1972 2951
imp 2952 89
imp 2945 2953
imp 2954 89
imp 2955 89
imp 1336 2956
imp 2957 89
imp 2958 89
imp 2926 2959
imp 2960 89
imp 1898 1265
imp 2961 2962
all 2963
all 2964
all 2965
spec 1394 127 1606
spec 2966 112 2967
spec 2925 17 2968
spec 2882 5 2969
spec 2861 1 2970
mp 1388 2971 1606
mp 1209 2972 1606
mp 1265 2859 2973
intro 2974
intro 2975
gen 2976
intro 2977
gen 2978
gen 2979
gen 2980
gen 2981
mp 1447 2858 2982
intro 2983
mp 1412 1606 1606
mp 1219 2985 1606
intro 2986
mp 1420 2987 2750
intro 2988
mp 1408 2989 2758
intro 2990
mp 1423 2991 2766
intro 2992
mp 1402 2993 2774
intro 2994
mp 1426 2995 2782
intro 2996
mp 1401 2997 2790
intro 2998
mp 1429 2999 1606
intro 3000
intro 3001
intro 3002
gen 3003
gen 3004
gen 3005
gen 3006
mp 1440 2984 3007
intro 3008
intro 2973
gen 3010
intro 3011
gen 3012
gen 3013
gen 3014
gen 3015
mp 1435 3009 3016
intro 3017
* 5 17
= 3019 127
imp 1339 1184
imp 3021 89
imp 3022 89
imp 247 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
= 634 1283
imp 3032 89
all 3033
imp 3034 89
+ 1288 127
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 89
imp 1515 3044
imp 3045 89
imp 3046 89
imp 247 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 1526 104
imp 3055 3056
= 634 1716
imp 3058 89
all 3059
imp 3060 89
+ 1721 127
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 89
imp 1713 3070
imp 3071 89
imp 3072 89
imp 247 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 1741 104
imp 3081 3082
all 3083
imp 1887 1067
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
imp 1898 104
imp 3095 3096
all 3097
all 3098
spec 1083 267 1606
spec 3099 112 3100
spec 3084 1 3101
spec 3057 5 3102
mp 1363 3103 1606
mp 3031 3104 1606
subst 1527 1 5 3105 1606
intro 3106
mp 1365 1606 1606
intro 3108
intro 3109
mp 1367 1606 3110
intro 3111
dne 3112
mp 1365 3107 3113
intro 3114
mp 1363 1606 1606
intro 3116
intro 3117
mp 1367 1606 3118
intro 3119
dne 3120
mp 1363 3115 3121
intro 3122
mp 1368 3123 1606
mp 3020 1606 3124
intro 3125
gen 3126
mp 1370 1606 3127
intro 3128
dne 3129
intro 3130
mp 1379 1606 1606
intro 3132
intro 3133
mp 1381 1606 3134
intro 3135
dne 3136
mp 1379 3131 3137
intro 3138
mp 1371 1606 1606
intro 3140
intro 3141
mp 1381 1606 3142
intro 3143
dne 3144
mp 1371 3139 3145
intro 3146
mp 1382 1606 1606
intro 3148
intro 3149
mp 1384 1606 3150
intro 3151
dne 3152
mp 1382 3147 3153
intro 3154
mp 1336 1606 1606
intro 3156
intro 3157
mp 1384 1606 3158
intro 3159
dne 3160
mp 1336 3155 3161
intro 3162
mp 1385 1606 1606
intro 3164
intro 3165
mp 1387 1606 3166
intro 3167
dne 3168
mp 1385 3163 3169
intro 3170
mp 1334 1606 1606
intro 3172
intro 3173
mp 1387 1606 3174
intro 3175
dne 3176
mp 1334 3171 3177
intro 3178
mp 1388 3179 1606
intro 3180
intro 3181
gen 3182
gen 3183
gen 3184
gen 3185
gen 3186
mp 1395 3018 3187
intro 3188
imp 1264 89
all 3190
imp 755 1512
all 3192
all 3193
imp 3194 849
imp 3195 89
imp 3196 89
imp 247 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
spec 907 127 1606
spec 3208 5 3209
imp 1693 1512
all 3211
all 3212
imp 3213 1730
imp 3214 89
imp 3215 89
imp 247 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 755 1710
all 3227
all 3228
imp 3229 849
imp 3230 89
imp 3231 89
imp 247 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
spec 907 267 1606
spec 3243 127 3244
* 17 591
* 3246 1
= 3247 267
imp 3248 89
all 3249
imp 3250 89
* 17 112
= 3247 3252
imp 3253 89
all 3254
imp 3255 89
imp 1400 89
* 112 762
* 3258 1
= 3259 148
imp 3260 89
all 3261
imp 3262 89
imp 3263 1909
imp 1219 3264
* 146 1
* 127 5
= 3266 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 912
imp 1372 3272
all 3273
spec 1228 5 1606
spec 3274 584 3275
spec 3265 17 3276
= 267 1
subst 2553 5 0 1606 2636
spec 49 17 1606
subst 2639 0 5 3279 3280
= 1 3252
refl 3019
law 3283
subst 3282 3019 127 1606 3284
subst 3278 3019 0 3281 3285
mp 1494 1606 3286
intro 3287
mp 3257 3277 3288
= 3259 5
imp 3290 89
all 3291
imp 3292 89
subst 3293 127 3019 3285 1606
mp 3256 3289 3294
mp 1758 1606 3295
intro 3296
= 3247 5
imp 3298 89
all 3299
imp 3300 89
= 3259 17
imp 3302 89
all 3303
imp 3304 89
imp 912 3293
imp 3305 3306
* 127 795
* 3308 1
= 3309 17
imp 3310 89
all 3311
imp 3312 89
= 3309 5
imp 3314 89
all 3315
imp 3316 89
imp 912 3317
imp 3313 3318
all 3319
spec 920 922 1606
spec 3320 1 3321
spec 3307 127 3322
= 169 1714
imp 3324 89
all 3325
imp 3326 89
imp 3327 1512
all 3328
all 3329
s 3308
+ 3331 1
s 861
* 3333 5
s 3334
= 3332 3335
imp 3336 89
all 3337
imp 3338 89
* 1 3335
+ 3340 3308
= 17 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3339 3346
imp 3347 89
imp 3348 89
imp 3330 3349
imp 3350 89
imp 3351 89
imp 247 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
= 634 584
imp 3361 89
all 3362
imp 3363 89
+ 635 1
= 3365 591
imp 3366 89
all 3367
imp 3368 89
= 169 2167
imp 3370 89
all 3371
imp 3372 89
imp 3373 1710
all 3374
all 3375
* 267 1234
s 3377
+ 3378 1
s 1281
* 3380 5
s 3381
= 3379 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 3377
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
imp 3395 89
imp 3376 3396
imp 3397 89
imp 3398 89
imp 247 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 2163 1710
all 3408
all 3409
imp 3410 2183
imp 3411 89
imp 3412 89
imp 247 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 3293
imp 3407 3422
imp 3369 3423
+ 861 1
= 3425 762
imp 3426 89
all 3427
imp 3428 89
= 169 2224
imp 3430 89
all 3431
imp 3432 89
imp 3433 1839
all 3434
all 3435
s 1714
* 3437 5
s 3438
= 634 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 127
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
imp 3452 89
imp 3436 3453
imp 3454 89
imp 3455 89
imp 247 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 2220 1839
all 3465
all 3466
imp 3467 2240
imp 3468 89
imp 3469 89
imp 247 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 912
imp 3464 3479
imp 3429 3480
all 3481
+ 1281 1
= 3483 112
imp 3484 89
all 3485
imp 3486 89
s 1496
= 169 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 1949
all 3493
all 3494
s 2167
* 3496 5
s 3497
= 634 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 127
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 247 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 2004 912
imp 3523 3524
imp 3487 3525
all 3526
all 3527
imp 1165 2289
all 3529
all 3530
imp 3531 1184
imp 3532 89
imp 3533 89
imp 247 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 2303 912
imp 3542 3543
imp 132 3544
all 3545
all 3546
all 3547
spec 1216 584 1606
spec 3548 371 3549
spec 3528 267 3550
spec 3482 922 3551
spec 3424 1 3552
= 1488 127
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
spec 2354 112 2355
mp 3558 3559 1606
mp 3364 3553 3560
imp 1165 1512
all 3562
all 3563
imp 3564 1184
imp 3565 89
imp 3566 89
imp 247 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 1277 1710
all 3576
all 3577
imp 3578 1297
imp 3579 89
imp 3580 89
imp 247 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
* 112 1234
s 3590
+ 3591 1
= 3592 3382
imp 3593 89
all 3594
imp 3595 89
+ 3387 3590
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 89
imp 3376 3605
imp 3606 89
imp 3607 89
imp 247 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3589 3616
imp 755 1839
all 3618
all 3619
imp 3620 849
imp 3621 89
imp 3622 89
imp 247 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 865 1839
all 3632
all 3633
* 112 1496
s 3635
+ 3636 1
= 3637 874
imp 3638 89
all 3639
imp 3640 89
+ 879 3635
= 17 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3641 3647
imp 3648 89
imp 3649 89
imp 3634 3650
imp 3651 89
imp 3652 89
imp 247 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3631 3661
all 3662
spec 902 584 1606
spec 3663 112 3664
spec 3617 5 3665
mp 3575 3666 1606
mp 3360 3561 3667
mp 3224 3668 1606
mp 3301 3323 3669
imp 3421 2114
spec 3671 1 1606
mp 3224 3672 1606
mp 440 3670 3673
mp 3251 3297 3674
intro 3675
imp 3589 1527
spec 3677 5 1606
mp 3575 3678 1606
mp 3020 3676 3679
mp 89 1606 3680
intro 3681
gen 3682
mp 3226 3245 3683
intro 3684
dne 3685
mp 89 1606 3686
intro 3687
gen 3688
mp 3191 3210 3689
intro 3690
dne 3691
intro 3692
dne 3693
intro 3694
mp 1315 1606 3695
imp 3564 1352
imp 3697 89
imp 3698 89
imp 247 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
spec 3243 17 3244
= 70 267
imp 3711 89
all 3712
imp 3713 89
= 1413 17
imp 3715 89
all 3716
imp 3717 89
imp 912 1417
imp 3718 3719
all 3720
spec 920 5 1606
spec 3721 1 3722
spec 918 127 3723
imp 3213 3070
imp 3725 89
imp 3726 89
imp 247 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
= 1682 267
imp 3736 89
all 3737
imp 3738 89
= 3365 2169
imp 3740 89
all 3741
imp 3742 89
+ 2174 267
= 17 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3743 3749
imp 3750 89
imp 3751 89
imp 3410 3752
imp 3753 89
imp 3754 89
imp 247 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3589 916
imp 3763 3764
imp 3739 3765
= 1815 584
imp 3767 89
all 3768
imp 3769 89
= 634 2226
imp 3771 89
all 3772
imp 3773 89
+ 2231 127
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3782 89
imp 3467 3783
imp 3784 89
imp 3785 89
imp 247 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 1693 1839
all 3795
all 3796
imp 3797 1730
imp 3798 89
imp 3799 89
imp 247 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 912
imp 3794 3809
imp 3770 3810
all 3811
= 1927 112
imp 3813 89
all 3814
imp 3815 89
= 169 1823
imp 3817 89
all 3818
imp 3819 89
imp 3820 1949
all 3821
all 3822
* 3488 5
s 3824
= 634 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 127
= 17 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
imp 3838 89
imp 3823 3839
imp 3840 89
imp 3841 89
imp 247 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 3524
imp 3816 3851
all 3852
all 3853
spec 3548 267 3549
spec 3854 112 3855
spec 3812 5 3856
spec 3766 1 3857
mp 3557 3858 1606
mp 3735 3859 1606
mp 3707 3860 1606
mp 912 3724 3861
spec 438 17 1606
spec 3677 1 1606
mp 3707 3864 1606
mp 1365 3863 3865
intro 3866
mp 440 3862 3867
mp 3714 1606 3868
intro 3869
gen 3870
mp 3709 3710 3871
intro 3872
dne 3873
intro 3874
gen 3875
intro 3876
mp 1316 3696 3877
intro 3878
intro 3879
intro 3880
intro 3881
intro 3882
gen 3883
gen 3884
gen 3885
gen 3886
gen 3887
mp 1328 3189 3888
intro 3889
spec 328 1 1606
= 127 193
imp 3892 89
all 3893
spec 198 112 1606
mp 1372 3895 1606
= 148 17
* 148 193
= 3898 220
* 146 193
* 112 193
= 3900 3901
= 146 112
imp 3902 3903
* 1123 193
= 3905 221
= 1123 5
imp 3906 3907
all 3908
spec 229 148 1606
spec 3909 17 3910
spec 3904 1 3911
= 3266 326
* 146 267
= 3914 1
* 127 112
* 3916 5
* 17 127
* 267 127
* 3919 17
= 3920 1
* 1 267
= 1268 3922
spec 66 127 1606
spec 3923 17 3924
subst 3921 146 3918 3925 1606
* 112 127
* 5 3927
= 1 3920
* 3927 5
* 127 267
* 3931 17
= 3932 1
* 5 127
* 112 3934
* 17 267
* 127 3936
= 3937 1
* 5 112
* 3939 127
* 3918 1
* 17 1413
= 3941 3942
* 148 1
* 112 59
= 3944 3945
all 3946
spec 86 5 1606
spec 3947 112 3948
spec 3943 127 3949
* 148 127
= 3914 3922
= 1413 2675
spec 66 112 1606
spec 3953 5 3954
refl 3951
law 3956
subst 3952 148 3939 3955 3957
= 1 3914
* 127 70
= 3266 3960
* 267 5
* 3962 1
* 267 59
= 3963 3964
all 3965
spec 86 112 1606
spec 3966 5 3967
spec 3961 127 3968
subst 3959 3951 3935 3969 3957
subst 3938 3951 3940 3958 3970
subst 3938 3940 3928 3950 3971
* 112 3267
* 267 17
* 127 3974
= 3975 1413
spec 3923 5 3924
refl 3973
law 3978
subst 3976 3267 3934 3977 3979
* 3931 1
* 127 1268
= 3981 3982
spec 3966 127 3967
spec 3983 5 3984
subst 3933 3973 3935 3980 3985
subst 3933 3935 3928 3972 3986
= 3920 1364
spec 3923 112 3924
refl 3917
law 3990
subst 3988 3916 3927 3989 3991
subst 3921 3930 3928 3987 3992
subst 3929 3917 3928 3993 3991
subst 3915 3940 3928 3950 3958
subst 3915 3928 3917 3994 3995
subst 3915 3917 3918 3926 3996
subst 3913 127 193 1606 3997
mp 3899 3912 3998
mp 3897 1606 3999
intro 4000
gen 4001
mp 3894 3896 4002
intro 4003
dne 4004
mp 909 3891 4005
intro 4006
mp 330 1606 4007
intro 4008
gen 4009
mp 1223 1606 4010
intro 4011
dne 4012
intro 4013
intro 4014
gen 4015
gen 4016
gen 4017
mp 1229 3890 4018
intro 4019
spec 3243 1 3244
= 3365 1283
imp 4022 89
all 4023
imp 4024 89
+ 1288 267
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4025 4031
imp 4032 89
imp 4033 89
imp 1515 4034
imp 4035 89
imp 4036 89
imp 247 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
* 584 112
s 4046
+ 4047 1
= 4048 1283
imp 4049 89
all 4050
imp 4051 89
+ 1288 4046
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 4060 89
imp 1515 4061
imp 4062 89
imp 4063 89
imp 247 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
* 591 127
s 4073
+ 4074 1
= 4075 1716
imp 4076 89
all 4077
imp 4078 89
+ 1721 4073
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
imp 4087 89
imp 1713 4088
imp 4089 89
imp 4090 89
imp 247 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
= 3267 1
imp 1741 4100
imp 4099 4101
= 634 2169
imp 4103 89
all 4104
imp 4105 89
+ 2174 127
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 89
imp 2166 4115
imp 4116 89
imp 4117 89
imp 247 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 2194 104
imp 4126 4127
all 4128
imp 1993 1067
imp 4130 89
imp 4131 89
imp 247 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 2004 104
imp 4140 4141
all 4142
all 4143
spec 1083 584 1606
spec 4144 127 4145
spec 4129 326 4146
spec 4102 17 4147
imp 583 1710
all 4149
all 4150
* 371 5
s 4152
= 4075 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 4073
= 17 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
imp 4166 89
imp 4151 4167
imp 4168 89
imp 4169 89
imp 247 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
+ 1496 591
= 169 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 1710
all 4184
all 4185
* 591 112
s 4187
+ 4188 1
+ 795 267
s 4190
* 4191 5
s 4192
= 4189 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 4187
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
imp 4206 89
imp 4186 4207
imp 4208 89
imp 4209 89
imp 247 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 1786 4218
+ 1694 584
= 169 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 1839
all 4225
all 4226
* 762 112
s 4228
+ 4229 1
+ 1234 127
s 4231
* 4232 5
s 4233
= 4230 4234
imp 4235 89
all 4236
imp 4237 89
* 1 4234
+ 4239 4228
= 17 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4238 4245
imp 4246 89
imp 4247 89
imp 4227 4248
imp 4249 89
imp 4250 89
imp 247 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 3631 4259
all 4260
= 3425 1716
imp 4262 89
all 4263
imp 4264 89
+ 1721 584
= 17 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 4273 89
imp 3213 4274
imp 4275 89
imp 4276 89
imp 247 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 755 1949
all 4286
all 4287
imp 4288 849
imp 4289 89
imp 4290 89
imp 247 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
+ 1823 584
= 169 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 1949
all 4305
all 4306
+ 1496 127
s 4308
* 4309 5
s 4310
= 1125 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 1123
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4307 4325
imp 4326 89
imp 4327 89
imp 247 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4299 4336
all 4337
all 4338
imp 3421 4339
imp 755 2289
all 4341
all 4342
imp 4343 849
imp 4344 89
imp 4345 89
imp 247 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 1119 2289
all 4355
all 4356
imp 4357 1143
imp 4358 89
imp 4359 89
imp 247 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4354 4368
all 4369
all 4370
imp 3631 4371
all 4372
spec 1160 584 1606
spec 4373 267 4374
spec 4340 112 4375
mp 4285 4376 1606
spec 4261 5 4377
spec 4219 1 4378
mp 3205 4379 1606
subst 4178 547 127 1606 4380
mp 4072 4148 4381
mp 4045 4382 1606
= 326 326
= 1413 3267
imp 4385 89
spec 4386 1 1606
refl 326
law 4388
mp 4384 4387 4389
intro 4390
subst 1272 326 17 4383 4391
mp 1633 1606 4392
intro 4393
gen 4394
mp 3207 4021 4395
intro 4396
dne 4397
mp 330 1606 4398
intro 4399
gen 4400
mp 131 1606 4401
intro 4402
dne 4403
intro 4404
intro 4405
intro 4406
gen 4407
gen 4408
gen 4409
gen 4410
gen 4411
mp 1217 4020 4412
intro 4413
imp 865 1100
all 4415
all 4416
imp 4417 981
imp 4418 89
imp 4419 89
imp 247 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
+ 762 861
= 169 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 1100
all 4434
all 4435
+ 584 633
s 4437
* 4438 5
s 4439
= 1125 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 1123
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
imp 4453 89
imp 4436 4454
imp 4455 89
imp 4456 89
imp 247 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4428 4465
all 4466
imp 1156 4467
all 4468
imp 2046 953
imp 4470 89
imp 4471 89
imp 247 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
+ 591 0
= 169 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 1012
all 4486
all 4487
s 3916
+ 4489 1
+ 267 0
s 4491
* 4492 5
s 4493
= 4490 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 3916
= 17 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
imp 4507 89
imp 4488 4508
imp 4509 89
imp 4510 89
imp 247 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4480 4519
all 4520
ind 1156
+ 762 0
= 169 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 1100
all 4528
all 4529
+ 584 0
s 4531
* 4532 5
s 4533
= 737 4534
imp 4535 89
all 4536
imp 4537 89
* 1 4534
+ 4539 112
= 17 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4538 4545
imp 4546 89
imp 4547 89
imp 4530 4548
imp 4549 89
imp 4550 89
imp 247 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
= 1 69
= 70 17
= 1 5
imp 1622 965
spec 967 112 1606
spec 4563 1 4564
mp 4480 4565 1606
refl 1
law 4567
subst 4562 1 51 4566 4568
spec 53 5 1606
subst 4561 51 1 4569 4570
refl 59
law 4572
subst 4560 59 5 4571 4573
imp 583 1100
all 4575
all 4576
= 3365 4153
imp 4578 89
all 4579
imp 4580 89
+ 4158 267
= 17 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4581 4587
imp 4588 89
imp 4589 89
imp 4577 4590
imp 4591 89
imp 4592 89
imp 247 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
+ 17 0
+ 112 0
= 1 4603
add0 17
law 4605
refl 4602
law 4607
subst 4604 4602 17 4606 4608
subst 4601 17 4602 4609 1606
subst 4559 5 59 4574 4610
intro 4611
gen 4612
mp 4521 4522 4613
= 5 3922
imp 4615 89
imp 1264 4616
imp 4617 89
imp 4618 89
all 4619
= 169 1281
imp 4621 89
all 4622
imp 4623 89
imp 4624 1250
all 4625
all 4626
s 635
* 4628 5
s 4629
= 737 4630
imp 4631 89
all 4632
imp 4633 89
* 1 4630
+ 4635 112
= 17 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4634 4641
imp 4642 89
imp 4643 89
imp 4627 4644
imp 4645 89
imp 4646 89
imp 247 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
* 1 584
= 5 4656
imp 4657 89
imp 3707 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4655 4663
imp 865 1512
all 4665
all 4666
imp 4667 981
imp 4668 89
imp 4669 89
imp 247 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
* 1 591
= 5 4679
imp 4680 89
imp 1786 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4678 4686
all 4687
spec 1053 127 1606
spec 4688 5 4689
spec 4664 1 4690
mp 4428 4691 1606
+ 795 1281
= 169 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 1250
all 4698
all 4699
* 584 127
s 4701
+ 4702 1
+ 591 635
s 4704
* 4705 5
s 4706
= 4703 4707
imp 4708 89
all 4709
imp 4710 89
* 1 4707
+ 4712 4701
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4711 4718
imp 4719 89
imp 4720 89
imp 4700 4721
imp 4722 89
imp 4723 89
imp 247 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
+ 1234 1714
= 169 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 1512
all 4738
all 4739
s 4429
* 4741 5
s 4742
= 737 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 112
= 17 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
imp 4756 89
imp 4740 4757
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
* 326 267
* 3267 584
= 4770 1
* 112 3922
* 127 922
= 4773 1413
subst 2553 5 3922 1606 2636
refl 4772
law 4776
subst 4774 3922 5 4775 4777
* 1 869
= 1 4773
= 4773 1
* 1043 267
* 3934 1
* 5 1413
= 4783 4784
spec 86 1 1606
spec 85 112 4786
spec 4785 267 4787
= 4770 4656
spec 3953 1 3954
refl 4769
law 4791
subst 4789 326 1043 4790 4792
= 1 4770
* 3267 1
* 127 59
= 4795 4796
spec 3966 1 3967
spec 4797 267 4798
subst 4794 4769 4772 4799 4792
subst 4781 4769 4782 4793 4800
subst 4781 4782 4779 4788 4801
subst 4780 4772 4779 4802 4777
subst 4771 4782 4779 4788 4793
subst 4771 4779 4772 4803 4804
subst 4771 4772 148 4778 4805
imp 583 1512
all 4807
all 4808
* 4073 795
s 4810
+ 4811 1
= 4812 4153
imp 4813 89
all 4814
imp 4815 89
+ 4158 4810
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
imp 4809 4825
imp 4826 89
imp 4827 89
imp 247 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
s 133
+ 127 168
+ 267 112
s 4839
= 4840 1
+ 17 127
+ 51 4842
+ 267 371
= 1 4844
= 4844 1
+ 51 17
+ 127 4847
+ 51 112
+ 267 4849
= 4850 1
+ 51 133
+ 51 4839
= 4853 304
+ 1 267
= 1329 4855
spec 15 127 1606
spec 4856 17 4857
refl 4852
law 4859
subst 4854 133 4842 4858 4860
+ 267 304
+ 51 1329
= 4862 4863
+ 584 8
+ 5 1488
= 4865 4866
all 4867
spec 34 127 1606
spec 4868 51 4869
spec 4864 17 4870
subst 4851 4852 4843 4861 4871
= 4844 1329
= 371 1
+ 17 51
+ 1 112
= 113 4876
spec 15 17 1606
spec 4877 51 4878
+ 112 51
= 1 4880
= 4880 1
s 4602
s 4603
= 4884 193
refl 4883
law 4886
subst 4885 4602 17 4606 4887
addS 17 0
law 4889
subst 4882 4883 168 4888 4890
refl 4875
law 4892
subst 4881 4875 168 4891 4893
subst 4874 4875 4847 4879 4894
refl 4838
law 4896
subst 4873 168 4847 4895 4897
subst 4846 4848 4843 4872 4898
subst 4845 4838 4843 4899 4897
+ 4842 51
+ 112 267
+ 4902 51
= 4903 1
+ 51 127
+ 17 4905
+ 112 304
+ 51 113
= 4907 4908
+ 127 8
+ 5 128
= 4910 4911
all 4912
spec 34 17 1606
spec 4913 51 4914
spec 4909 127 4915
+ 127 51
+ 17 4917
+ 267 51
+ 112 4919
= 4920 113
spec 4856 51 4857
refl 4918
law 4923
subst 4921 4917 4905 4922 4924
+ 4902 1
+ 112 1329
= 4926 4927
+ 127 5
+ 4929 1
= 4930 4910
all 4931
spec 23 17 1606
spec 4932 127 4933
spec 4928 51 4934
subst 4904 4918 4906 4925 4935
subst 4904 4906 4843 4916 4936
s 4842
= 1 4903
+ 4842 0
s 4940
+ 4902 0
s 4942
= 4943 193
add0 4842
law 4945
refl 4941
law 4947
subst 4944 4940 4842 4946 4948
addS 4842 0
law 4950
subst 4904 4941 4938 4949 4951
refl 4901
law 4953
subst 4939 4901 4938 4952 4954
= 4840 193
refl 4837
law 4957
subst 4956 133 4842 4858 4958
subst 4841 4938 4901 4955 4959
subst 4841 4901 4843 4937 4960
subst 4841 4843 4838 4900 4961
+ 795 591
= 169 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 1250
all 4968
all 4969
+ 591 267
s 4971
* 4972 5
s 4973
= 4048 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 4046
= 17 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
imp 4987 89
imp 4970 4988
imp 4989 89
imp 4990 89
imp 247 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
+ 1234 762
= 169 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 1512
all 5005
all 5006
s 1115
* 5008 5
s 5009
= 737 5010
imp 5011 89
all 5012
imp 5013 89
* 1 5010
+ 5015 112
= 17 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5014 5021
imp 5022 89
imp 5023 89
imp 5007 5024
imp 5025 89
imp 5026 89
imp 247 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
s 5000
= 169 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 1512
all 5041
all 5042
* 112 795
s 5044
+ 5045 1
s 5008
* 5047 5
s 5048
= 5046 5049
imp 5050 89
all 5051
imp 5052 89
* 1 5049
+ 5054 5044
= 17 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5053 5060
imp 5061 89
imp 5062 89
imp 5043 5063
imp 5064 89
imp 5065 89
imp 247 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5035 5074
imp 865 1710
all 5076
all 5077
= 3592 874
imp 5079 89
all 5080
imp 5081 89
+ 879 3590
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 5090 89
imp 5078 5091
imp 5092 89
imp 5093 89
imp 247 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 3240 5102
all 5103
spec 902 267 1606
spec 5104 133 5105
spec 5075 326 5106
= 4189 5010
imp 5108 89
all 5109
imp 5110 89
+ 5015 4187
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
imp 5119 89
imp 5007 5120
imp 5121 89
imp 5122 89
imp 247 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 3707 5131
spec 5132 1 1606
mp 1264 5133 1606
mp 4999 5107 5134
subst 4836 4837 4838 4962 5135
subst 4768 4769 148 4806 5136
intro 5137
mp 4615 1606 1606
intro 5139
intro 5140
mp 4617 1606 5141
intro 5142
dne 5143
mp 4615 5138 5144
intro 5145
mp 1264 1606 1606
intro 5147
intro 5148
mp 4617 1606 5149
intro 5150
dne 5151
mp 1264 5146 5152
intro 5153
mp 4618 5154 1606
mp 4732 1606 5155
intro 5156
gen 5157
mp 4620 4692 5158
intro 5159
dne 5160
intro 5161
gen 5162
intro 5163
gen 5164
mp 4469 4614 5165
intro 5166
gen 5167
gen 5168
gen 5169
mp 1161 4414 5170
intro 5171
imp 4624 1012
all 5173
all 5174
= 634 4630
imp 5176 89
all 5177
imp 5178 89
+ 4635 127
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5179 5185
imp 5186 89
imp 5187 89
imp 5175 5188
imp 5189 89
imp 5190 89
imp 247 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5175 4644
imp 5200 89
imp 5201 89
imp 247 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 104
imp 5199 5211
all 5212
all 5213
imp 1082 5214
all 5215
imp 251 845
all 5217
all 5218
= 634 234
imp 5220 89
all 5221
imp 5222 89
+ 239 127
= 17 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
imp 5231 89
imp 5219 5232
imp 5233 89
imp 5234 89
imp 247 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5219 953
imp 5244 89
imp 5245 89
imp 247 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 104
imp 5243 5255
all 5256
all 5257
ind 1082
= 17 1
imp 4480 965
spec 967 17 1606
spec 5261 1 5262
mp 5254 5263 1606
subst 4562 1 51 5264 4568
spec 5261 5 5262
mp 5243 5266 1606
subst 5260 51 1 5265 5267
intro 5268
intro 5269
gen 5270
gen 5271
mp 5258 5259 5272
imp 1168 1352
imp 5274 89
imp 5275 89
imp 247 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
= 17 2675
imp 5285 89
imp 5284 5286
imp 5287 89
imp 5288 89
all 5289
imp 3327 1100
all 5291
all 5292
= 737 3335
imp 5294 89
all 5295
imp 5296 89
+ 3340 112
= 17 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 89
imp 5293 5306
imp 5307 89
imp 5308 89
imp 247 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 1308 4616
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5317 5322
imp 865 1250
all 5324
all 5325
imp 5326 981
imp 5327 89
imp 5328 89
imp 247 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 1571 4658
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5337 5342
all 5343
spec 1053 112 1606
spec 5344 17 5345
spec 5323 5 5346
mp 5199 5347 1606
= 17 3922
imp 5349 89
imp 1308 5350
imp 5351 89
imp 5352 89
all 5353
= 634 3335
imp 5355 89
all 5356
imp 5357 89
+ 3340 127
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 89
imp 5293 5367
imp 5368 89
imp 5369 89
imp 247 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 3373 1250
all 5379
all 5380
= 737 3382
imp 5382 89
all 5383
imp 5384 89
+ 3387 112
= 17 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5385 5391
imp 5392 89
imp 5393 89
imp 5381 5394
imp 5395 89
imp 5396 89
imp 247 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 3224 4658
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5405 5410
spec 4688 112 4689
spec 5411 5 5412
mp 5378 5413 1606
= 112 17
* 17 584
= 5416 1
= 1 112
mp 5349 1606 1606
intro 5419
intro 5420
mp 5351 1606 5421
intro 5422
dne 5423
refl 17
law 5425
subst 5418 17 3922 5424 5426
= 5416 4656
imp 1280 3044
imp 5429 89
imp 5430 89
imp 247 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
= 3365 1716
imp 5440 89
all 5441
imp 5442 89
+ 1721 267
= 17 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5443 5449
imp 5450 89
imp 5451 89
imp 3213 5452
imp 5453 89
imp 5454 89
imp 247 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 3224 5260
imp 5463 5464
imp 3410 4115
imp 5466 89
imp 5467 89
imp 247 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 3421 104
imp 5476 5477
all 5478
spec 5479 5 1606
spec 5465 1 5480
= 112 268
imp 5482 89
imp 5439 5483
mp 5439 1606 1606
intro 5485
intro 5486
mp 5484 1606 5487
intro 5488
dne 5489
mp 5439 5481 5490
mp 1308 1606 1606
intro 5492
intro 5493
mp 5351 1606 5494
intro 5495
dne 5496
mp 1308 5491 5497
refl 268
law 5499
subst 5428 5 1 5498 5500
subst 5417 3922 17 5427 5501
mp 5482 1606 1606
intro 5503
intro 5504
mp 5484 1606 5505
intro 5506
dne 5507
subst 2106 268 17 5502 5508
mp 5415 1606 5509
intro 5510
gen 5511
mp 5354 5414 5512
intro 5513
dne 5514
mp 37 1606 5515
intro 5516
gen 5517
mp 5290 5348 5518
intro 5519
dne 5520
intro 5521
intro 5522
gen 5523
gen 5524
intro 5525
gen 5526
mp 5216 5273 5527
gen 5528
mp 1084 5172 5529
intro 5530
imp 5290 89
= 112 3922
imp 5533 89
imp 1308 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
* 635 17
s 5540
= 7 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 5
= 112 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5554 89
all 5555
= 267 259
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 257 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
all 5566
spec 408 5 1606
spec 5567 1 5568
spec 406 112 5569
= 127 4656
imp 5571 89
imp 3224 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
spec 5575 1 1606
= 127 240
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 238 5583
imp 5584 89
= 584 259
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 257 5590
imp 5591 89
= 584 1092
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 1091 5597
imp 5598 89
imp 5592 5599
imp 1165 5600
all 5601
all 5602
= 169 1170
imp 5604 89
all 5605
imp 5606 89
+ 1175 17
= 127 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
imp 5615 89
imp 5603 5616
imp 5617 89
imp 5618 89
imp 5585 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
spec 1306 17 1606
s 2058
= 232 5626
imp 5627 89
all 5628
imp 5629 89
* 1 5626
+ 5631 51
= 112 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5630 5637
imp 5638 89
* 271 127
s 5640
= 999 5641
imp 5642 89
all 5643
imp 5644 89
* 1 5641
+ 5646 997
= 267 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
imp 819 5654
imp 996 5655
all 5656
all 5657
imp 5658 5555
imp 5659 89
imp 5660 89
imp 5639 5661
imp 5662 89
spec 5622 5 1606
mp 5639 1606 1606
= 737 1714
imp 5666 89
all 5667
imp 5668 89
= 7 456
imp 5670 89
all 5671
imp 5672 89
* 1 456
+ 5674 5
= 584 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
s 371
* 5683 267
s 5684
= 1087 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 1085
= 584 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 5682 5698
imp 5669 5699
* 271 584
s 5701
= 1237 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 1235
= 591 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
imp 600 5715
imp 3373 5716
all 5717
spec 5718 5 1606
spec 5700 1 5719
= 1682 1281
imp 5721 89
all 5722
imp 5723 89
= 737 762
imp 5725 89
all 5726
imp 5727 89
= 1815 5
imp 5729 89
all 5730
imp 5731 89
= 737 5
imp 5733 89
all 5734
imp 5735 89
imp 5732 5736
imp 5728 5737
= 634 17
imp 5739 89
all 5740
imp 5741 89
= 634 5
imp 5743 89
all 5744
imp 5745 89
imp 108 5746
imp 5742 5747
all 5748
spec 125 6 1606
spec 5749 584 5750
spec 5738 861 5751
mp 996 5752 1606
spec 102 584 1606
mp 5724 5753 5754
mp 4624 5720 5755
mp 819 5756 1606
intro 5757
intro 5758
gen 5759
gen 5760
mp 5658 1606 5761
mp 5554 5762 1606
intro 5763
mp 5660 5665 5764
intro 5765
mp 5663 5664 5766
intro 5767
mp 5624 5625 5768
intro 5769
mp 1308 1606 5770
* 4628 17
s 5772
= 924 5773
imp 5774 89
all 5775
imp 5776 89
* 1 5773
+ 5778 922
= 112 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5777 5784
imp 5785 89
= 634 5773
imp 5787 89
all 5788
imp 5789 89
+ 5778 127
= 112 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
* 3333 112
s 5799
= 3365 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 267
= 127 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
= 7 5800
imp 5814 89
all 5815
imp 5816 89
+ 5805 5
= 127 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5817 5823
imp 5824 89
imp 5825 2106
imp 5813 5826
* 3380 127
s 5828
= 169 5829
imp 5830 89
all 5831
imp 5832 89
* 1 5829
+ 5834 17
= 267 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
= 7 5829
imp 5843 89
all 5844
imp 5845 89
+ 5834 5
= 267 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5846 5852
imp 5853 89
imp 5854 104
imp 5842 5855
all 5856
= 169 456
imp 5858 89
all 5859
imp 5860 89
+ 5674 17
= 584 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5861 5867
imp 5868 89
imp 5682 104
imp 5869 5870
all 5871
all 5872
= 591 534
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 532 5878
imp 5879 89
= 591 689
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 688 5885
imp 5886 89
imp 5887 104
imp 5880 5888
all 5889
all 5890
all 5891
spec 702 17 1606
spec 5892 5 5893
spec 5873 633 5894
spec 5857 112 5895
spec 5827 3922 5896
mp 5798 5897 1606
= 3365 635
imp 5899 89
all 5900
imp 5901 89
= 3425 861
imp 5903 89
all 5904
imp 5905 89
* 861 112
s 5907
= 7 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 5
= 127 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
= 832 5800
imp 5922 89
all 5923
imp 5924 89
+ 5805 830
= 127 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 5921 5933
imp 5906 5934
imp 4624 5655
all 5936
spec 5937 127 1606
spec 5935 1 5938
spec 92 633 1606
mp 5902 5939 5940
mp 5554 5941 1606
mp 5786 5898 5942
mp 5533 5771 5943
intro 5944
mp 5536 5578 5945
intro 5946
mp 5577 1606 5947
intro 5948
gen 5949
mp 5556 5570 5950
intro 5951
dne 5952
intro 5953
mp 980 1606 1606
intro 5955
intro 5956
mp 982 1606 5957
intro 5958
dne 5959
mp 980 5954 5960
intro 5961
mp 868 1606 1606
intro 5963
intro 5964
mp 982 1606 5965
intro 5966
dne 5967
mp 868 5962 5968
intro 5969
mp 983 1606 1606
intro 5971
intro 5972
mp 985 1606 5973
intro 5974
dne 5975
mp 983 5970 5976
intro 5977
mp 247 1606 1606
intro 5979
intro 5980
mp 985 1606 5981
intro 5982
dne 5983
mp 247 5978 5984
intro 5985
mp 986 5986 1606
mp 5539 1606 5987
intro 5988
gen 5989
mp 988 1606 5990
intro 5991
dne 5992
mp 5532 1606 5993
intro 5994
gen 5995
mp 991 1606 5996
intro 5997
dne 5998
intro 5999
gen 6000
gen 6001
gen 6002
mp 1054 5531 6003
intro 6004
= 5 51
= 17 51
= 634 5626
imp 6008 89
all 6009
imp 6010 89
+ 5631 127
= 112 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6011 6017
imp 6018 89
= 7 5626
imp 6020 89
all 6021
imp 6022 89
+ 5631 5
= 112 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
= 112 1
imp 6031 6032
imp 6019 6033
* 51 112
s 6035
= 169 6036
imp 6037 89
all 6038
imp 6039 89
* 1 6036
+ 6041 17
= 127 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6040 6047
imp 6048 89
= 7 6036
imp 6050 89
all 6051
imp 6052 89
+ 6041 5
= 127 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6053 6059
imp 6060 89
imp 6061 104
imp 6049 6062
all 6063
= 584 534
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 532 6069
imp 6070 89
= 584 689
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 688 6076
imp 6077 89
imp 6078 104
imp 6071 6079
all 6080
all 6081
all 6082
spec 702 5 1606
spec 6083 1 6084
spec 700 0 6085
spec 6064 17 6086
spec 6034 51 6087
mp 952 6088 1606
mp 247 6089 1606
intro 6090
mp 952 1606 1606
intro 6092
intro 6093
mp 954 1606 6094
intro 6095
dne 6096
mp 952 6091 6097
intro 6098
mp 940 1606 1606
intro 6100
intro 6101
mp 954 1606 6102
intro 6103
dne 6104
mp 940 6099 6105
intro 6106
mp 955 1606 1606
intro 6108
intro 6109
mp 957 1606 6110
intro 6111
dne 6112
mp 955 6107 6113
intro 6114
mp 957 1606 5981
intro 6116
dne 6117
mp 247 6115 6118
intro 6119
mp 958 6120 1606
mp 6007 1606 6121
intro 6122
gen 6123
mp 960 1606 6124
intro 6125
dne 6126
mp 6006 1606 6127
intro 6128
gen 6129
mp 963 1606 6130
intro 6131
dne 6132
intro 6133
gen 6134
gen 6135
mp 968 6005 6136
intro 6137
= 1268 112
imp 6139 89
all 6140
imp 6141 89
= 4796 17
spec 6140 59 1606
* 267 69
= 6145 1
* 3974 5
= 6147 1
= 6147 64
refl 4795
law 6150
subst 6149 3267 112 1606 6151
subst 6148 326 17 1606 6152
= 1 6147
* 3974 1
* 267 70
= 6155 6156
* 584 5
* 6158 1
* 584 59
= 6159 6160
all 6161
spec 86 127 1606
spec 6162 5 6163
spec 6157 1 6164
subst 6154 4795 4796 6165 6151
subst 6146 4795 17 6153 6166
mp 6143 6144 6167
intro 6168
mp 6142 1606 6169
intro 6170
gen 6171
mp 329 1606 6172
intro 6173
dne 6174
mp 3718 1606 6175
intro 6176
gen 6177
mp 329 1606 6178
intro 6179
dne 6180
intro 6181
intro 6182
gen 6183
gen 6184
gen 6185
mp 921 6138 6186
intro 6187
imp 992 89
all 6189
imp 6190 89
imp 906 6191
all 6192
imp 964 89
all 6194
imp 6195 89
ind 906
spec 6194 51 1606
spec 302 1 1606
mp 302 6198 6199
intro 6200
mp 6196 6197 6201
imp 5210 89
all 6203
imp 6204 89
spec 6203 1364 1606
* 112 584
s 6207
+ 6208 1
= 6209 4630
imp 6210 89
all 6211
imp 6212 89
+ 4635 6207
= 17 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 6221 89
imp 5175 6222
imp 6223 89
imp 6224 89
imp 247 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 1042 6233
* 112 591
s 6235
+ 6236 1
= 6237 874
imp 6238 89
all 6239
imp 6240 89
+ 879 6235
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6241 6247
imp 6248 89
imp 6249 89
imp 4417 6250
imp 6251 89
imp 6252 89
imp 247 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 1114 6261
all 6262
spec 902 17 1606
spec 6263 5 6264
spec 6234 1 6265
mp 860 6266 1606
mp 899 6206 6267
intro 6268
mp 6205 1606 6269
intro 6270
gen 6271
mp 905 1606 6272
intro 6273
dne 6274
intro 6275
gen 6276
mp 6193 6202 6277
gen 6278
mp 908 6188 6279
intro 6280
* 127 584
s 6282
+ 6283 1
= 6284 4630
imp 6285 89
all 6286
imp 6287 89
+ 4635 6282
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
imp 5175 6297
imp 6298 89
imp 6299 89
imp 247 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
* 267 591
s 6309
+ 6310 1
= 6311 3335
imp 6312 89
all 6313
imp 6314 89
+ 3340 6309
= 17 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6315 6321
imp 6322 89
imp 6323 89
imp 5293 6324
imp 6325 89
imp 6326 89
imp 247 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
= 7 453
imp 6336 89
all 6337
imp 6338 89
* 1 453
+ 6340 5
= 584 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
imp 6348 266
imp 3327 6349
all 6350
all 6351
imp 6352 89
imp 6323 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 600 266
imp 3373 6361
all 6362
all 6363
imp 6364 89
imp 5393 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
= 795 764
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 761 6378
imp 6379 89
imp 6380 266
imp 755 6381
all 6382
all 6383
imp 6384 89
imp 751 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
all 6393
all 6394
spec 787 5 1606
spec 6395 1 6396
spec 785 371 6397
spec 6373 3918 6398
* 584 762
s 6400
+ 6401 1
= 6402 3382
imp 6403 89
all 6404
imp 6405 89
+ 3387 6400
= 17 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6406 6412
imp 6413 89
imp 6414 89
imp 5381 6415
imp 6416 89
imp 6417 89
imp 247 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 3433 1512
all 6427
all 6428
* 591 795
s 6430
+ 6431 1
= 6432 3439
imp 6433 89
all 6434
imp 6435 89
+ 3444 6430
= 17 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6436 6442
imp 6443 89
imp 6444 89
imp 6429 6445
imp 6446 89
imp 6447 89
imp 247 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
= 112 240
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 238 6461
imp 6462 89
= 267 1242
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 1241 6468
imp 6469 89
imp 5563 6470
imp 3373 6471
all 6472
all 6473
= 112 6407
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6406 6479
imp 6480 89
imp 6481 89
imp 6474 6482
imp 6483 89
imp 6484 89
imp 6463 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
spec 6454 5 1606
spec 6488 1 1606
= 232 6036
imp 6493 89
all 6494
imp 6495 89
+ 6041 51
= 127 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
= 304 861
imp 6505 89
all 6506
imp 6507 89
= 304 1281
imp 6509 89
all 6510
imp 6511 89
* 51 127
s 6513
= 7 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 5
= 267 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
imp 6527 6031
imp 6512 6528
spec 6351 0 1606
spec 6529 51 6530
spec 308 267 1606
mp 6508 6531 6532
mp 6504 6533 1606
mp 247 1606 6534
= 5 591
imp 6536 89
* 271 267
s 6538
= 1087 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 1085
= 584 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
+ 271 1
= 6553 1714
imp 6554 89
all 6555
imp 6556 89
+ 5683 1
= 6558 2167
imp 6559 89
all 6560
imp 6561 89
* 5683 584
s 6563
= 7 6564
imp 6565 89
all 6566
imp 6567 89
* 1 6564
+ 6569 5
= 591 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
* 5683 127
s 6578
= 7 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 5
= 267 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
imp 6577 6592
imp 6562 6593
* 1 762
imp 771 6348
imp 3433 6596
all 6597
spec 6598 6 1606
spec 6594 6595 6599
= 6558 6
imp 6601 89
all 6602
imp 6603 89
imp 5736 6604
spec 175 6 1606
spec 6605 591 6606
mp 1165 6607 1606
mp 6557 6600 6608
= 737 795
imp 6610 89
all 6611
imp 6612 89
* 371 584
s 6614
= 7 6615
imp 6616 89
all 6617
imp 6618 89
* 1 6615
+ 6620 5
= 591 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6619 6626
imp 6627 89
= 1237 6564
imp 6629 89
all 6630
imp 6631 89
+ 6569 1235
= 591 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6632 6638
imp 6639 89
imp 6628 6640
imp 6613 6641
* 271 591
s 6643
= 1499 6644
imp 6645 89
all 6646
imp 6647 89
* 1 6644
+ 6649 1497
= 762 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6648 6655
imp 6656 89
imp 771 6657
imp 1693 6658
all 6659
spec 6660 5 1606
spec 6642 1 6661
mp 1165 6662 1606
all 6598
imp 3492 805
all 6665
all 6666
= 737 2167
imp 6668 89
all 6669
imp 6670 89
imp 696 6628
imp 6671 6672
imp 6667 6673
s 1694
= 169 6675
imp 6676 89
all 6677
imp 6678 89
* 168 795
s 6680
= 7 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 5
= 1234 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
imp 6694 771
imp 6679 6695
all 6696
all 6697
imp 6348 771
imp 3433 6699
imp 6698 6700
all 6701
* 168 1234
s 6703
= 7 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 5
= 1496 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
imp 6717 804
imp 583 6718
all 6719
all 6720
imp 600 804
imp 812 6722
imp 6721 6723
all 6724
all 6725
* 168 1496
s 6727
= 7 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 5
= 1694 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
= 1234 593
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 590 6746
imp 6747 89
imp 6741 6748
imp 583 6749
all 6750
all 6751
= 762 715
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 713 6757
imp 6758 89
imp 6759 6694
imp 812 6760
imp 6752 6761
all 6762
all 6763
all 6764
* 168 1694
s 6766
= 7 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 5
= 1823 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
imp 6780 600
imp 583 6781
all 6782
all 6783
imp 819 6717
imp 812 6785
imp 6784 6786
all 6787
all 6788
all 6789
all 6790
= 1933 797
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 794 6796
imp 6797 89
imp 6798 600
imp 583 6799
all 6800
all 6801
= 1694 593
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 590 6807
imp 6808 89
imp 819 6809
imp 812 6810
imp 6802 6811
all 6812
all 6813
all 6814
all 6815
all 6816
spec 828 267 1606
spec 6817 127 6818
spec 6791 112 6819
spec 6765 17 6820
spec 6726 1281 6821
spec 6702 5 6822
spec 6674 1 6823
mp 6664 6824 1606
mp 3327 6825 1606
mp 266 6826 1606
mp 6348 6663 6827
mp 6552 6609 6828
intro 6829
= 25 762
imp 6831 89
all 6832
imp 6833 89
imp 5260 89
imp 6835 5736
imp 121 6836
spec 210 5 1606
spec 6837 591 6838
= 737 6
imp 6840 89
all 6841
imp 6842 89
imp 6843 121
spec 340 5 1606
spec 6844 591 6845
mp 3327 6846 1606
mp 6834 6839 6847
mp 6537 6848 1606
mp 1165 6830 6849
mp 1099 1606 6850
intro 6851
* 17 1234
s 6853
+ 6854 1
s 6
* 6856 127
s 6857
= 6855 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 6853
= 267 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
subst 2553 5 591 1606 2636
* 3496 127
s 6873
= 1237 6874
imp 6875 89
all 6876
imp 6877 89
* 1 6874
+ 6879 1235
= 267 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6878 6885
imp 6886 89
* 1714 112
s 6888
= 7 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 5
= 127 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
= 3483 6889
imp 6903 89
all 6904
imp 6905 89
+ 6894 591
= 127 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
+ 1714 1
* 2167 127
s 6916
= 6915 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 762
= 267 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
= 7 6917
imp 6931 89
all 6932
imp 6933 89
+ 6922 5
= 267 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
= 591 1
imp 6942 6943
imp 6930 6944
* 2224 267
s 6946
= 169 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 17
= 584 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
= 7 6947
imp 6961 89
all 6962
imp 6963 89
+ 6952 5
= 584 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 104
imp 6960 6973
all 6974
= 169 6615
imp 6976 89
all 6977
imp 6978 89
+ 6620 17
= 591 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6979 6985
imp 6986 89
imp 6628 104
imp 6987 6988
all 6989
all 6990
= 762 534
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 532 6996
imp 6997 89
= 762 689
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 688 7003
imp 7004 89
imp 7005 104
imp 6998 7006
all 7007
all 7008
all 7009
spec 702 112 1606
spec 7010 17 7011
spec 6991 591 7012
spec 6975 584 7013
spec 6945 1 7014
* 1714 267
s 7016
= 3483 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 591
= 584 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
= 6915 1714
imp 7031 89
all 7032
imp 7033 89
+ 2167 1
= 7035 2167
imp 7036 89
all 7037
imp 7038 89
* 2167 584
s 7040
= 7 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 5
= 591 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
imp 7054 6942
imp 7039 7055
spec 6598 591 1606
spec 7056 584 7057
spec 92 1281 1606
mp 7034 7058 7059
mp 7030 7060 1606
mp 6914 7015 7061
= 169 497
imp 7063 89
all 7064
imp 7065 89
* 1 497
+ 7067 17
= 267 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
subst 7075 5 591 1606 1606
mp 6902 7062 7076
subst 6887 584 1 7077 1606
subst 6871 591 5 6872 7078
mp 1099 1606 7079
intro 7080
mp 6537 6852 7081
intro 7082
dne 7083
intro 7084
intro 7085
gen 7086
gen 7087
mp 5293 1606 7088
mp 6323 7089 1606
intro 7090
mp 6326 6535 7091
intro 7092
mp 6329 6492 7093
intro 7094
mp 6490 6491 7095
intro 7096
intro 7097
mp 6352 1606 1606
intro 7099
intro 7100
mp 6354 1606 7101
intro 7102
dne 7103
mp 6352 7098 7104
intro 7105
mp 6323 1606 1606
intro 7107
intro 7108
mp 6354 1606 7109
intro 7110
dne 7111
mp 6323 7106 7112
intro 7113
mp 6355 7114 1606
mp 6456 1606 7115
intro 7116
gen 7117
mp 6357 1606 7118
intro 7119
dne 7120
mp 6426 1606 7121
intro 7122
gen 7123
mp 6360 6399 7124
intro 7125
dne 7126
intro 7127
mp 751 1606 1606
intro 7129
intro 7130
mp 850 1606 7131
intro 7132
dne 7133
mp 751 7128 7134
intro 7135
mp 848 1606 1606
intro 7137
intro 7138
mp 850 1606 7139
intro 7140
dne 7141
mp 848 7136 7142
intro 7143
mp 851 1606 1606
intro 7145
intro 7146
mp 853 1606 7147
intro 7148
dne 7149
mp 851 7144 7150
intro 7151
mp 853 1606 5981
intro 7153
dne 7154
mp 247 7152 7155
intro 7156
mp 854 7157 1606
mp 6335 1606 7158
intro 7159
gen 7160
mp 856 1606 7161
intro 7162
dne 7163
mp 6308 1606 7164
intro 7165
gen 7166
mp 859 1606 7167
intro 7168
dne 7169
intro 7170
gen 7171
gen 7172
gen 7173
mp 903 6281 7174
intro 7175
* 371 591
s 7177
= 7 7178
imp 7179 89
all 7180
imp 7181 89
* 1 7178
+ 7183 5
= 762 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7182 7189
imp 7190 89
imp 7191 89
all 7192
imp 804 89
all 7194
imp 7195 89
= 1234 259
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 257 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
all 7206
spec 408 584 1606
spec 7207 267 7208
spec 7196 5 7209
= 169 7178
imp 7211 89
all 7212
imp 7213 89
+ 7183 17
= 762 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
* 633 762
s 7223
= 7 7224
imp 7225 89
all 7226
imp 7227 89
* 1 7224
+ 7229 5
= 795 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7228 7235
imp 7236 89
* 633 584
s 7238
= 169 7239
imp 7240 89
all 7241
imp 7242 89
* 1 7239
+ 7244 17
= 591 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7243 7250
imp 7251 89
= 7 7239
imp 7253 89
all 7254
imp 7255 89
+ 7244 5
= 591 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 7264 104
imp 7252 7265
* 635 591
s 7267
= 169 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 17
= 762 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
= 7 7268
imp 7282 89
all 7283
imp 7284 89
+ 7273 5
= 762 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7285 7291
imp 7292 89
imp 7293 104
imp 7281 7294
all 7295
* 371 762
s 7297
= 169 7298
imp 7299 89
all 7300
imp 7301 89
* 1 7298
+ 7303 17
= 795 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7302 7309
imp 7310 89
= 7 7298
imp 7312 89
all 7313
imp 7314 89
+ 7303 5
= 795 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 104
imp 7311 7324
all 7325
all 7326
= 1234 534
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 532 7332
imp 7333 89
= 1234 689
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 688 7339
imp 7340 89
imp 7341 104
imp 7334 7342
all 7343
all 7344
all 7345
spec 702 267 1606
spec 7346 127 7347
spec 7327 17 7348
spec 7296 1 7349
spec 7266 5 7350
= 737 127
imp 7352 89
all 7353
imp 7354 89
= 634 267
imp 7356 89
all 7357
imp 7358 89
imp 7237 7264
imp 7359 7360
imp 755 6695
all 7362
spec 7363 17 1606
spec 7361 1 7364
mp 7355 7365 1606
mp 7191 7366 1606
mp 5682 7351 7367
mp 5869 7368 1606
subst 7237 1 5 7369 1606
mp 7222 1606 7370
intro 7371
gen 7372
mp 7193 7210 7373
intro 7374
dne 7375
intro 7376
intro 7377
intro 7378
gen 7379
gen 7380
gen 7381
gen 7382
gen 7383
gen 7384
gen 7385
mp 829 7176 7386
intro 7387
imp 436 356
imp 317 7389
all 7390
+ 267 17
+ 7392 1
= 7393 5
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7391 7398
imp 7399 89
imp 7400 89
imp 317 7401
imp 7402 89
imp 7403 89
all 7404
+ 584 112
+ 7406 1
= 7407 5
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 359 7412
imp 7413 89
imp 7414 89
imp 317 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
spec 369 113 1606
spec 7420 5 7421
imp 804 266
imp 996 7423
all 7424
all 7425
imp 7426 89
imp 1066 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 771 722
imp 755 7436
all 7437
all 7438
imp 7439 89
all 7440
imp 2105 356
imp 317 7442
all 7443
= 1488 5
imp 7445 89
all 7446
imp 7447 89
imp 804 722
imp 996 7449
all 7450
all 7451
imp 7452 89
all 7453
imp 7454 89
imp 7448 7455
imp 7444 7456
imp 317 7457
imp 6694 722
imp 583 7459
all 7460
all 7461
imp 7462 89
all 7463
imp 7464 89
imp 2348 7465
imp 359 7466
imp 317 7467
all 7468
= 1496 593
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 590 7474
imp 7475 89
imp 7476 722
imp 583 7477
all 7478
all 7479
imp 7480 89
all 7481
imp 7482 89
imp 5732 7483
imp 359 7484
imp 317 7485
all 7486
all 7487
spec 735 127 1606
spec 7488 112 7489
spec 7469 17 7490
spec 7458 1 7491
mp 317 7492 1606
mp 7391 7493 1606
= 1329 7392
imp 7495 89
all 7496
imp 7497 89
= 1488 7406
imp 7499 89
all 7500
imp 7501 89
imp 7411 7448
imp 7502 7503
imp 108 2348
imp 2257 7505
all 7506
spec 125 127 1606
spec 7507 4929 7508
spec 7504 1 7509
= 4929 4929
spec 7496 5 1606
refl 4929
law 7513
mp 7511 7512 7514
intro 7515
mp 7498 7510 7516
mp 7397 7517 1606
mp 2101 7494 7518
= 3365 1170
imp 7520 89
all 7521
imp 7522 89
+ 1175 267
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 6694 266
imp 1165 7532
all 7533
all 7534
imp 7535 89
imp 7531 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
* 635 112
s 7545
= 634 7546
imp 7547 89
all 7548
imp 7549 89
* 1 7546
+ 7551 127
= 5 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7550 7557
imp 7558 89
= 127 6341
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 6339 7564
imp 7565 89
= 112 6341
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 6339 7571
imp 7572 89
imp 7566 7573
imp 996 7574
all 7575
all 7576
imp 7577 89
imp 7559 7578
imp 7579 89
imp 7580 89
all 7581
imp 2105 488
imp 317 7583
all 7584
= 8 584
imp 7586 89
all 7587
imp 7588 89
imp 7589 569
imp 317 7590
all 7591
* 861 127
s 7593
= 169 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 17
= 5 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
= 267 593
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 590 7612
imp 7613 89
imp 7614 607
imp 1165 7615
all 7616
all 7617
imp 7618 89
imp 7607 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 352 7624
imp 7592 7625
imp 565 7626
imp 352 440
imp 317 7628
all 7629
= 5 5862
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 5861 7635
imp 7636 89
= 584 764
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 761 7642
imp 7643 89
= 112 764
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 761 7649
imp 7650 89
imp 7644 7651
imp 583 7652
all 7653
all 7654
imp 7655 89
imp 7637 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 436 7661
imp 7630 7662
imp 432 7663
all 7664
spec 623 1 1606
spec 622 5 7666
spec 7665 112 7667
spec 7627 17 7668
mp 313 7669 1606
mp 7585 7670 1606
= 7407 17
imp 7672 89
all 7673
imp 7674 89
= 113 7406
imp 7676 89
all 7677
imp 7678 89
+ 591 127
= 128 7680
imp 7681 89
all 7682
imp 7683 89
+ 7680 1
= 7685 5
imp 7686 89
all 7687
imp 7688 89
imp 7689 707
imp 7684 7690
imp 108 2101
imp 2509 7692
all 7693
spec 125 17 1606
spec 7694 7392 7695
spec 7691 5 7696
+ 17 267
= 7698 7392
spec 7677 267 1606
spec 4877 267 4878
mp 7699 7700 7701
intro 7702
mp 7679 7697 7703
mp 7675 7704 1606
mp 117 7671 7705
= 3425 1283
imp 7707 89
all 7708
imp 7709 89
+ 1288 584
= 17 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 7710 7716
imp 7717 89
imp 6717 266
imp 1277 7719
all 7720
all 7721
imp 7722 89
imp 7718 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
spec 7729 1 1606
imp 804 7573
imp 996 7733
all 7734
all 7735
imp 7736 89
imp 7559 7737
imp 7738 89
spec 7539 17 1606
mp 7559 1606 1606
= 267 6621
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 6619 7746
imp 7747 89
= 127 6621
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 6619 7753
imp 7754 89
imp 7748 7755
imp 5728 7756
= 267 764
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 761 7762
imp 7763 89
imp 7644 7764
imp 1277 7765
all 7766
spec 7767 5 1606
spec 7757 1 7768
mp 996 7769 1606
* 371 795
s 7771
= 7 7772
imp 7773 89
all 7774
imp 7775 89
* 1 7772
+ 7777 5
= 1234 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
imp 7785 7748
imp 5728 7786
imp 6717 7644
imp 1277 7788
all 7789
spec 7790 5 1606
spec 7787 1 7791
mp 996 7792 1606
mp 804 7793 1606
mp 7566 7770 7794
intro 7795
intro 7796
gen 7797
gen 7798
mp 7736 7741 7799
intro 7800
mp 7739 7740 7801
intro 7802
mp 7541 7732 7803
intro 7804
intro 7805
mp 7577 1606 1606
intro 7807
intro 7808
mp 7579 1606 7809
intro 7810
dne 7811
mp 7577 7806 7812
intro 7813
intro 7741
intro 7815
mp 7579 1606 7816
intro 7817
dne 7818
mp 7559 7814 7819
intro 7820
mp 7580 7821 1606
mp 7731 1606 7822
intro 7823
gen 7824
mp 7582 7706 7825
intro 7826
dne 7827
mp 7544 1606 7828
intro 7829
gen 7830
mp 7441 7519 7831
intro 7832
dne 7833
intro 7834
mp 7397 1606 1606
intro 7836
intro 7837
mp 7399 1606 7838
intro 7839
dne 7840
mp 7397 7835 7841
intro 7842
mp 7391 1606 1606
intro 7844
intro 7845
mp 7399 1606 7846
intro 7847
dne 7848
mp 7391 7843 7849
intro 7850
mp 7400 1606 1606
intro 7852
intro 7853
mp 7402 1606 7854
intro 7855
dne 7856
mp 7400 7851 7857
intro 7858
mp 317 1606 1606
intro 7860
intro 7861
mp 7402 1606 7862
intro 7863
dne 7864
mp 317 7859 7865
intro 7866
mp 7403 7867 1606
mp 7435 1606 7868
intro 7869
gen 7870
mp 7405 7422 7871
intro 7872
dne 7873
gen 7874
gen 7875
gen 7876
gen 7877
mp 788 7388 7878
intro 7879
= 169 127
imp 7881 89
all 7882
imp 7883 89
imp 771 7573
imp 7884 7885
all 7886
all 7887
imp 7888 89
all 7889
imp 7890 89
imp 352 7891
all 7892
= 25 17
imp 7894 89
all 7895
imp 7896 89
spec 7892 5 1606
spec 92 5 1606
mp 7897 7898 7899
intro 7900
= 169 633
imp 7902 89
all 7903
imp 7904 89
imp 7905 7885
all 7906
all 7907
imp 7908 89
all 7909
imp 7910 89
imp 495 7911
imp 7892 7912
all 7913
= 2 17
imp 7915 89
all 7916
imp 7917 89
imp 251 723
all 7919
all 7920
imp 7921 89
all 7922
imp 7923 89
imp 7918 7924
ind 7892
= 0 259
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 257 7931
imp 7932 89
imp 6348 7933
imp 251 7934
all 7935
all 7936
spec 7922 0 1606
= 169 17
imp 7939 89
all 7940
imp 7941 89
spec 181 5 1606
= 737 0
imp 7944 89
all 7945
imp 7946 89
imp 97 5736
imp 7947 7948
spec 5749 0 5750
spec 7949 5 7950
mp 251 7951 1606
spec 97 5 1606
mp 7918 7952 7953
mp 7942 7943 7954
intro 7955
dne 7956
intro 7957
intro 7958
gen 7959
gen 7960
mp 7937 7938 7961
intro 7962
intro 7963
mp 7925 7926 7964
mp 352 1606 1606
= 169 635
imp 7967 89
all 7968
imp 7969 89
imp 804 607
imp 7970 7971
all 7972
all 7973
imp 7974 89
all 7975
imp 7976 89
imp 6628 89
all 7978
imp 771 89
all 7980
imp 7981 89
= 795 259
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 257 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
all 7992
spec 408 267 1606
spec 7993 127 7994
spec 7982 5 7995
imp 6694 7651
imp 865 7997
all 7998
all 7999
imp 8000 89
all 8001
imp 8002 89
* 633 267
s 8004
= 169 8005
imp 8006 89
all 8007
imp 8008 89
* 1 8005
+ 8010 17
= 5 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8009 8016
imp 8017 89
imp 7764 7651
imp 755 8019
all 8020
all 8021
imp 8022 89
imp 8018 8023
imp 8024 89
imp 8025 89
all 8026
= 304 267
imp 8028 89
all 8029
imp 8030 89
imp 2105 2114
imp 317 8032
all 8033
* 635 584
s 8035
= 169 8036
imp 8037 89
all 8038
imp 8039 89
* 1 8036
+ 8041 17
= 5 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8040 8047
imp 8048 89
= 584 797
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 794 8054
imp 8055 89
= 112 797
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 794 8061
imp 8062 89
imp 8056 8063
imp 996 8064
all 8065
all 8066
imp 8067 89
imp 8049 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 2105 8073
imp 8034 8074
imp 8031 8075
= 304 584
imp 8077 89
all 8078
imp 8079 89
imp 352 2142
imp 317 8081
all 8082
= 5 7215
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 7214 8088
imp 8089 89
= 591 6687
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 6685 8095
imp 8096 89
= 112 6687
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 6685 8102
imp 8103 89
imp 8097 8104
imp 583 8105
all 8106
all 8107
imp 8108 89
imp 8090 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 7589 8114
imp 8083 8115
imp 8080 8116
all 8117
= 762 593
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 590 8123
imp 8124 89
imp 8125 607
imp 583 8126
all 8127
all 8128
imp 8129 89
imp 579 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 352 8135
imp 572 8136
imp 565 8137
all 8138
all 8139
spec 623 5 1606
spec 8140 112 8141
spec 8118 17 8142
spec 8076 1 8143
mp 432 8144 1606
= 8 591
imp 8146 89
all 8147
imp 8148 89
imp 8149 2114
imp 317 8150
spec 8151 1 1606
mp 317 8152 1606
= 128 584
imp 8154 89
all 8155
imp 8156 89
= 25 267
imp 8158 89
all 8159
imp 8160 89
imp 2101 108
imp 8161 8162
spec 125 1 1606
spec 124 112 8164
spec 8163 267 8165
mp 436 8166 1606
mp 8157 8167 1606
mp 7589 8153 8168
intro 8169
intro 8170
gen 8171
mp 443 8145 8172
= 1682 127
imp 8174 89
all 8175
imp 8176 89
imp 5732 108
imp 6834 8178
spec 124 584 8164
spec 8179 112 8180
* 633 591
s 8182
= 7 8183
imp 8184 89
all 8185
imp 8186 89
* 1 8183
+ 8188 5
= 762 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8187 8194
imp 8195 89
= 8 762
imp 8197 89
all 8198
imp 8199 89
imp 8196 8200
= 8 795
imp 8202 89
all 8203
imp 8204 89
imp 804 8205
all 8206
= 8 1234
imp 8208 89
all 8209
imp 8210 89
imp 7203 8211
all 8212
all 8213
spec 628 584 1606
spec 8214 267 8215
spec 8207 17 8216
spec 8201 1 8217
mp 6628 8218 1606
mp 8149 8181 8219
mp 8177 8220 1606
mp 436 8173 8221
imp 6717 8063
imp 4624 8223
all 8224
all 8225
imp 8226 89
all 8227
imp 8228 89
spec 8227 1 1606
= 5 267
imp 8231 89
= 737 591
imp 8233 89
all 8234
imp 8235 89
= 584 7316
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 7315 8241
imp 8242 89
= 127 7316
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 7315 8248
imp 8249 89
imp 8243 8250
imp 8236 8251
= 267 6687
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 6685 8257
imp 8258 89
imp 8097 8259
imp 1165 8260
all 8261
spec 8262 5 1606
spec 8252 1 8263
mp 755 8264 1606
* 371 1234
s 8266
= 7 8267
imp 8268 89
all 8269
imp 8270 89
* 1 8267
+ 8272 5
= 1496 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8271 8278
imp 8279 89
imp 8280 8243
imp 8236 8281
imp 6741 8097
imp 1165 8283
all 8284
spec 8285 5 1606
spec 8282 1 8286
mp 755 8287 1606
mp 6694 8288 1606
mp 7764 8265 8289
intro 8290
= 25 584
imp 8292 89
all 8293
imp 8294 89
spec 6837 267 6838
spec 6844 267 6845
mp 865 8297 1606
mp 8295 8296 8298
mp 8232 8299 1606
mp 755 8291 8300
mp 7651 1606 8301
intro 8302
* 6 762
s 8304
= 169 8305
imp 8306 89
all 8307
imp 8308 89
* 1 8305
+ 8310 17
= 127 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8309 8316
imp 8317 89
subst 2553 5 267 1606 2636
* 861 795
s 8320
= 7 8321
imp 8322 89
all 8323
imp 8324 89
* 1 8321
+ 8326 5
= 1234 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 8325 8332
imp 8333 89
* 1281 762
s 8335
= 7 8336
imp 8337 89
all 8338
imp 8339 89
* 1 8336
+ 8341 5
= 127 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8340 8347
imp 8348 89
= 634 8321
imp 8350 89
all 8351
imp 8352 89
+ 8326 127
= 1234 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8353 8359
imp 8360 89
* 1281 1234
s 8362
= 3365 8363
imp 8364 89
all 8365
imp 8366 89
* 1 8363
+ 8368 267
= 1496 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8367 8374
imp 8375 89
= 7 8363
imp 8377 89
all 8378
imp 8379 89
+ 8368 5
= 1496 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8380 8386
imp 8387 89
imp 8388 2106
imp 8376 8389
* 1714 1496
s 8391
= 169 8392
imp 8393 89
all 8394
imp 8395 89
* 1 8392
+ 8397 17
= 1694 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8396 8403
imp 8404 89
= 7 8392
imp 8406 89
all 8407
imp 8408 89
+ 8397 5
= 1694 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 8409 8415
imp 8416 89
imp 8417 104
imp 8405 8418
all 8419
* 371 1694
s 8421
= 169 8422
imp 8423 89
all 8424
imp 8425 89
* 1 8422
+ 8427 17
= 1823 8428
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 8426 8433
imp 8434 89
= 7 8422
imp 8436 89
all 8437
imp 8438 89
+ 8427 5
= 1823 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8439 8445
imp 8446 89
imp 8447 104
imp 8435 8448
all 8449
all 8450
= 1933 534
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 532 8456
imp 8457 89
= 1933 689
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 688 8463
imp 8464 89
imp 8465 104
imp 8458 8466
all 8467
all 8468
all 8469
spec 702 795 1606
spec 8470 762 8471
spec 8451 267 8472
spec 8420 112 8473
spec 8390 1 8474
mp 8361 8475 1606
mp 8334 8476 1606
subst 8349 112 1 8477 1606
intro 8478
* 6 1234
s 8480
= 169 8481
imp 8482 89
all 8483
imp 8484 89
* 1 8481
+ 8486 17
= 1496 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8485 8492
imp 8493 89
= 1 584
refl 267
law 8496
subst 8495 267 5 8319 8497
subst 8494 5 267 8498 1606
mp 8334 8479 8499
subst 8318 267 5 8319 8500
mp 7651 1606 8501
intro 8502
mp 8232 8303 8503
intro 8504
dne 8505
intro 8506
intro 8507
gen 8508
gen 8509
mp 8000 8230 8510
intro 8511
intro 8512
mp 8022 1606 1606
intro 8514
intro 8515
mp 8024 1606 8516
intro 8517
dne 8518
mp 8022 8513 8519
intro 8520
mp 8018 1606 1606
intro 8522
intro 8523
mp 8024 1606 8524
intro 8525
dne 8526
mp 8018 8521 8527
intro 8528
mp 8025 8529 1606
mp 8229 1606 8530
intro 8531
gen 8532
mp 8027 8222 8533
intro 8534
dne 8535
mp 8003 1606 8536
intro 8537
gen 8538
mp 7979 7996 8539
intro 8540
dne 8541
mp 7977 1606 8542
intro 8543
gen 8544
mp 7890 7966 8545
intro 8546
dne 8547
intro 8548
= 25 168
imp 8550 89
all 8551
imp 8552 89
imp 186 108
imp 8553 8554
spec 124 193 8164
spec 8555 17 8556
spec 102 1 1606
mp 102 8557 8558
mp 495 8559 1606
mp 352 8549 8560
intro 8561
intro 8562
gen 8563
mp 7914 7965 8564
mp 7893 7901 8565
intro 8566
intro 8567
intro 8568
gen 8569
gen 8570
gen 8571
gen 8572
mp 736 7880 8573
intro 8574
+ 542 5
= 8576 267
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 688 8581
imp 8582 89
+ 542 17
= 8584 267
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 532 8589
imp 8590 89
= 737 8005
imp 8592 89
all 8593
imp 8594 89
* 8005 1
+ 8596 112
= 8597 584
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8595 8602
imp 8603 89
= 7 8005
imp 8605 89
all 8606
imp 8607 89
+ 8596 5
= 8609 584
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8608 8614
imp 8615 89
imp 8616 5260
imp 8604 8617
* 8036 1
+ 8619 17
= 8620 591
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 8040 8625
imp 8626 89
= 7 8036
imp 8628 89
all 8629
imp 8630 89
+ 8619 5
= 8632 591
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8631 8637
imp 8638 89
imp 8639 104
imp 8627 8640
all 8641
= 659 762
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 658 8647
imp 8648 89
= 377 762
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 375 8654
imp 8655 89
imp 8656 104
imp 8649 8657
all 8658
all 8659
spec 678 127 1606
spec 8660 252 8661
spec 8642 5 8662
spec 8618 1 8663
+ 8010 5
= 584 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8608 8670
imp 8671 89
imp 8672 8616
* 586 1
+ 8674 5
= 8675 591
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 590 8680
imp 8681 89
imp 600 8682
all 8683
= 762 259
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 257 8689
imp 8690 89
= 391 762
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 257 8696
imp 8697 89
imp 8691 8698
all 8699
all 8700
spec 683 127 1606
spec 8701 112 8702
spec 8684 17 8703
spec 8673 5 8704
mp 541 8705 1606
mp 8591 8664 8706
spec 8673 1 8704
mp 696 8708 1606
mp 8583 8707 8709
intro 8710
intro 8711
gen 8712
gen 8713
gen 8714
gen 8715
gen 8716
mp 703 8575 8717
intro 8718
mp 257 1606 1606
intro 8720
intro 8721
mp 265 1606 8722
intro 8723
dne 8724
mp 257 1606 8725
mp 263 1606 1606
intro 8727
intro 8728
mp 265 1606 8729
intro 8730
dne 8731
spec 8586 1 1606
* 500 5
+ 8734 17
= 8735 1
= 1 267
refl 127
law 8738
subst 8737 127 259 1606 8739
= 8735 42
= 542 533
spec 66 253 1606
spec 8742 1 8743
refl 391
law 8745
subst 8741 390 258 8744 8746
subst 8736 259 127 8740 8747
mp 392 8733 8748
intro 8749
mp 8588 1606 8750
intro 8751
gen 8752
mp 262 8732 8753
intro 8754
dne 8755
mp 395 8726 8756
intro 8757
intro 8758
gen 8759
gen 8760
gen 8761
gen 8762
mp 684 8719 8763
intro 8764
imp 645 89
all 8766
+ 640 17
= 641 8768
+ 1 127
= 8770 4876
= 127 112
imp 8771 8772
= 4855 13
= 267 5
imp 8774 8775
all 8776
spec 46 112 1606
spec 8777 17 8778
spec 8773 640 8779
+ 5540 127
= 8781 1
= 584 1
* 635 1
+ 8784 112
+ 5540 112
= 8785 8786
imp 352 5260
imp 121 8788
spec 214 5 1606
spec 8789 1 8790
= 737 635
imp 8792 89
all 8793
imp 8794 89
= 634 861
imp 8796 89
all 8797
imp 8798 89
+ 1016 112
= 8800 584
+ 8784 127
= 8802 584
imp 8803 204
imp 8801 8804
imp 8799 8805
= 3365 1281
imp 8807 89
all 8808
imp 8809 89
+ 1169 127
= 8811 591
* 861 1
+ 8813 267
= 8814 591
imp 8815 204
imp 8812 8816
imp 8810 8817
all 8818
= 3425 1714
imp 8820 89
all 8821
imp 8822 89
+ 1282 267
= 8824 762
* 1281 1
+ 8826 17
= 8827 762
imp 8828 204
imp 8825 8829
imp 8823 8830
all 8831
all 8832
= 634 2167
imp 8834 89
all 8835
imp 8836 89
+ 1715 112
= 8838 795
* 1714 1
+ 8840 17
= 8841 795
imp 8842 204
imp 8839 8843
imp 8837 8844
all 8845
all 8846
all 8847
= 641 1234
= 644 1234
imp 8850 204
imp 8849 8851
imp 639 8852
all 8853
all 8854
all 8855
all 8856
spec 653 267 1606
spec 8857 127 8858
spec 8848 17 8859
spec 8833 112 8860
spec 8819 1 8861
spec 8806 5 8862
mp 8795 8863 1606
mp 645 8864 1606
mp 642 8865 1606
mp 108 8791 8866
= 3365 861
imp 8868 89
all 8869
imp 8870 89
= 8781 584
= 8785 584
imp 8873 352
imp 8872 8874
imp 8871 8875
= 3425 1281
imp 8877 89
all 8878
imp 8879 89
+ 1169 267
= 8881 591
+ 8813 127
= 8883 591
imp 8884 204
imp 8882 8885
imp 8880 8886
all 8887
= 3483 1714
imp 8889 89
all 8890
imp 8891 89
+ 1282 584
= 8893 762
imp 8894 8829
imp 8892 8895
all 8896
all 8897
spec 8848 112 8859
spec 8898 17 8899
spec 8888 5 8900
spec 8876 1 8901
mp 639 8902 1606
mp 642 8903 1606
mp 645 8904 1606
mp 204 8867 8905
subst 2553 5 1 8906 2636
subst 4562 1 5 8907 4568
refl 8768
law 8909
subst 8787 5 1 8908 8910
= 1 8800
refl 644
law 8913
subst 8912 644 267 1606 8914
subst 8783 644 8768 8911 8915
subst 8782 267 8768 8916 1606
mp 8769 8780 8917
mp 5415 1606 8918
intro 8919
gen 8920
mp 8767 1606 8921
intro 8922
dne 8923
mp 37 1606 8924
intro 8925
gen 8926
mp 662 1606 8927
intro 8928
dne 8929
intro 8930
mp 670 1606 1606
intro 8932
intro 8933
mp 672 1606 8934
intro 8935
dne 8936
mp 670 8931 8937
intro 8938
mp 375 1606 1606
intro 8940
intro 8941
mp 672 1606 8942
intro 8943
dne 8944
mp 375 8939 8945
intro 8946
mp 673 8947 1606
intro 8948
mp 663 1606 1606
intro 8950
intro 8951
mp 665 1606 8952
intro 8953
dne 8954
mp 663 8949 8955
intro 8956
mp 658 1606 1606
intro 8958
intro 8959
mp 665 1606 8960
intro 8961
dne 8962
mp 658 8957 8963
intro 8964
mp 666 8965 1606
intro 8966
intro 8967
gen 8968
gen 8969
gen 8970
gen 8971
mp 679 8765 8972
intro 8973
s 8781
+ 8975 1
= 8976 8781
imp 8977 89
all 8978
imp 8979 89
spec 181 641 1606
+ 8800 1
= 8982 8781
imp 8983 89
all 8984
imp 8985 89
= 8976 8800
imp 8987 89
all 8988
imp 8989 89
+ 5907 267
s 8991
+ 8992 1
* 861 17
+ 8994 127
= 8993 8995
imp 8996 89
all 8997
imp 8998 89
+ 8995 1
= 9000 5
imp 9001 89
all 9002
imp 9003 89
= 8993 5
imp 9005 89
all 9006
imp 9007 89
imp 9004 9008
imp 8999 9009
* 1281 127
+ 9011 584
s 9012
+ 9013 1
= 9014 17
imp 9015 89
all 9016
imp 9017 89
= 9014 5
imp 9019 89
all 9020
imp 9021 89
imp 108 9022
imp 9018 9023
all 9024
s 641
spec 125 9026 1606
spec 9025 644 9027
spec 9010 641 9028
+ 5540 635
+ 9030 1
= 9031 8800
imp 9032 89
all 9033
imp 9034 89
= 8976 9030
imp 9036 89
all 9037
imp 9038 89
+ 5907 861
= 8993 9040
imp 9041 89
all 9042
imp 9043 89
+ 9040 1
= 9045 5
imp 9046 89
all 9047
imp 9048 89
imp 9049 9008
imp 9044 9050
+ 640 633
spec 9025 9052 9027
spec 9051 644 9053
+ 5540 633
+ 9055 1
= 9056 9030
imp 9057 89
all 9058
imp 9059 89
= 8976 9055
imp 9061 89
all 9062
imp 9063 89
+ 5907 635
= 8993 9065
imp 9066 89
all 9067
imp 9068 89
+ 9065 1
= 9070 5
imp 9071 89
all 9072
imp 9073 89
imp 9074 9008
imp 9069 9075
+ 640 371
spec 9025 9077 9027
spec 9076 9052 9078
= 9026 9077
= 8975 1
imp 9081 9008
spec 110 9026 1606
spec 9082 9077 9083
= 1 9055
addS 640 112
law 9086
refl 9077
law 9088
subst 9085 9077 9026 9087 9089
mp 9080 9084 9090
mp 9064 9079 9091
+ 5540 1
= 9093 5540
imp 9094 89
all 9095
imp 9096 89
+ 5907 1
= 9098 5907
imp 9099 89
all 9100
imp 9101 89
= 3365 5
imp 9103 89
all 9104
imp 9105 89
+ 5907 5
= 9070 9107
imp 9108 89
all 9109
imp 9110 89
imp 9106 9111
imp 9102 9112
+ 9011 1
= 9114 9011
imp 9115 89
all 9116
imp 9117 89
+ 9011 17
+ 9119 1
+ 9011 5
= 9120 9121
imp 9122 89
all 9123
imp 9124 89
imp 108 9125
imp 9118 9126
all 9127
+ 7016 1
= 9129 112
imp 9130 89
all 9131
imp 9132 89
+ 7016 17
+ 9134 1
= 9135 135
imp 9136 89
all 9137
imp 9138 89
imp 108 9139
imp 9133 9140
all 9141
all 9142
spec 144 640 1606
spec 9143 640 9144
spec 9128 371 9145
spec 9113 633 9146
spec 92 640 1606
mp 9097 9147 9148
mp 639 9149 1606
mp 9060 9092 9150
mp 9039 9054 9151
+ 1016 1
= 9153 8800
imp 9154 89
all 9155
imp 9156 89
= 9031 1016
imp 9158 89
all 9159
imp 9160 89
= 9045 8994
imp 9162 89
all 9163
imp 9164 89
+ 8994 1
= 9166 5
imp 9167 89
all 9168
imp 9169 89
imp 9170 9049
imp 9165 9171
+ 9011 1281
+ 9173 1
= 9174 17
imp 9175 89
all 9176
imp 9177 89
= 9174 5
imp 9179 89
all 9180
imp 9181 89
imp 108 9182
imp 9178 9183
all 9184
spec 125 9052 1606
spec 9185 643 9186
spec 9172 644 9187
* 635 168
+ 9189 1
= 9190 1016
imp 9191 89
all 9192
imp 9193 89
= 9031 9189
imp 9195 89
all 9196
imp 9197 89
* 861 371
= 9045 9199
imp 9200 89
all 9201
imp 9202 89
+ 9199 1
= 9204 5
imp 9205 89
all 9206
imp 9207 89
imp 9208 9049
imp 9203 9209
* 633 6
spec 9185 9211 9186
spec 9210 643 9212
= 9052 9211
= 9030 1
imp 9215 9049
spec 110 9052 1606
spec 9216 9211 9217
= 1 9189
mulS 633 5
law 9220
refl 9211
law 9222
subst 9219 9211 9052 9221 9223
mp 9214 9218 9224
mp 9198 9213 9225
= 9204 1169
imp 9227 89
all 9228
imp 9229 89
imp 5736 9230
imp 5906 9231
= 3483 1281
imp 9233 89
all 9234
imp 9235 89
* 1281 17
+ 9237 1
= 9238 1282
imp 9239 89
all 9240
imp 9241 89
imp 108 9242
imp 9236 9243
all 9244
= 6915 112
imp 9246 89
all 9247
imp 9248 89
* 1714 17
+ 9250 1
= 9251 148
imp 9252 89
all 9253
imp 9254 89
imp 108 9255
imp 9249 9256
all 9257
all 9258
spec 157 633 1606
spec 9259 633 9260
spec 9245 6 9261
spec 9232 1 9262
mp 5902 9263 5940
mp 186 9264 1606
mp 9194 9226 9265
mp 9161 9188 9266
= 644 644
spec 9155 17 1606
mp 9268 9269 8914
intro 9270
mp 9157 9267 9271
mp 9035 9152 9272
mp 8990 9029 9273
= 644 641
= 8800 1
imp 9276 9004
spec 110 644 1606
spec 9277 641 9278
= 1 8781
refl 641
law 9281
subst 9280 641 267 1606 9282
subst 9276 267 641 9283 1606
mp 9275 9279 9284
mp 8986 9274 9285
mp 8980 8981 9286
intro 9287
imp 204 89
spec 631 1 1606
spec 630 5 9290
mp 9289 9291 1606
mp 186 9288 9292
intro 9293
dne 9294
intro 9295
intro 9296
intro 9297
gen 9298
gen 9299
gen 9300
gen 9301
gen 9302
gen 9303
mp 654 8974 9304
intro 9305
imp 4562 89
spec 210 1 1606
spec 209 5 9308
imp 360 352
spec 206 5 1606
spec 9310 1 9311
mp 200 9312 1606
mp 204 9309 9313
imp 5260 121
spec 110 5 1606
spec 9315 1 9316
subst 4562 1 5 1606 4568
mp 104 9317 9318
mp 108 1606 9319
intro 9320
mp 9307 9314 9321
intro 9322
gen 9323
gen 9324
mp 632 9306 9325
intro 9326
+ 5 258
= 9328 127
spec 8159 258 1606
* 5 500
+ 17 9331
= 9332 1
= 25 42
spec 15 5 1606
spec 9334 258 9335
subst 9333 259 127 8740 9336
mp 9329 9330 9337
intro 9338
mp 8161 1606 9339
intro 9340
gen 9341
mp 262 8732 9342
intro 9343
dne 9344
intro 9345
gen 9346
gen 9347
gen 9348
gen 9349
mp 629 9327 9350
intro 9351
= 7 127
imp 9353 89
all 9354
imp 9355 89
* 6 267
s 9357
* 9358 1
* 8005 17
s 9360
= 9359 9361
imp 9362 89
all 9363
imp 9364 89
imp 9356 9365
all 9366
imp 9367 89
all 9368
imp 204 440
imp 317 9370
all 9371
* 6 584
s 9373
* 9374 1
* 6615 17
s 9376
= 9375 9377
imp 9378 89
all 9379
imp 9380 89
imp 495 9381
all 9382
imp 9383 89
all 9384
imp 9385 89
imp 9372 9386
imp 432 9387
spec 514 17 1606
spec 9388 5 9389
mp 565 9390 1606
mp 572 9391 1606
+ 8010 112
= 5 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 8595 9398
imp 9399 89
imp 771 7651
imp 755 9401
all 9402
all 9403
imp 9404 89
imp 9400 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
s 8734
* 499 267
+ 9412 17
* 9411 9413
+ 267 9414
= 9415 534
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 532 9420
imp 9421 89
* 8036 112
s 9423
* 8035 591
+ 9425 127
* 9424 9426
+ 591 9427
= 9428 593
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 590 9433
imp 9434 89
imp 600 9435
imp 583 9436
all 9437
all 9438
imp 9439 89
imp 9422 9440
imp 9441 89
s 390
* 252 127
+ 9444 5
* 9443 9445
+ 127 9446
spec 9408 9447 1606
= 25 499
imp 9449 89
all 9450
imp 9451 89
imp 121 6843
spec 175 5 1606
spec 9453 252 9454
= 128 499
imp 9456 89
all 9457
imp 9458 89
imp 2101 121
imp 2468 9460
imp 108 707
imp 1314 9462
all 9463
spec 125 5 1606
spec 9464 112 9465
spec 9461 252 9466
mp 2097 9467 1606
+ 6513 1
= 9469 499
imp 9470 89
all 9471
imp 9472 89
= 128 6513
imp 9474 89
all 9475
imp 9476 89
* 51 267
= 1329 9478
imp 9479 89
all 9480
imp 9481 89
+ 9478 1
= 9483 5
imp 9484 89
all 9485
imp 9486 89
imp 9487 2101
imp 9482 9488
imp 108 7448
imp 2204 9490
all 9491
spec 125 112 1606
spec 9492 6035 9493
spec 9489 252 9494
= 112 6035
imp 2106 2101
spec 110 112 1606
spec 9497 6035 9498
= 1 6513
spec 56 112 1606
refl 6035
law 9502
subst 9500 6035 112 9501 9503
mp 9496 9499 9504
mp 9477 9495 9505
= 128 127
imp 9507 89
all 9508
imp 9509 89
= 304 371
imp 9511 89
all 9512
imp 9513 89
= 304 633
imp 9515 89
all 9516
imp 9517 89
= 9483 640
imp 9519 89
all 9520
imp 9521 89
imp 2101 9522
imp 9518 9523
= 304 635
imp 9525 89
all 9526
imp 9527 89
+ 2058 1
= 9529 1016
imp 9530 89
all 9531
imp 9532 89
imp 108 9533
imp 9528 9534
all 9535
= 9529 148
imp 9537 89
all 9538
imp 9539 89
imp 108 9540
imp 565 9541
all 9542
all 9543
spec 157 51 1606
spec 9544 168 9545
spec 9536 112 9546
spec 9524 112 9547
spec 308 17 1606
mp 9514 9548 9549
spec 92 112 1606
mp 9510 9550 9551
mp 9473 9506 9552
mp 9459 9468 9553
mp 9452 9455 9554
mp 532 1606 9555
* 1 9445
+ 9557 127
* 9558 253
+ 9559 5
= 9447 9560
spec 9417 9558 1606
s 542
* 9563 9413
+ 267 9564
* 1 9413
+ 9566 267
* 9567 500
+ 9568 17
= 9565 9569
s 8596
* 8004 584
+ 9572 5
* 9571 9573
+ 584 9574
* 1 9573
+ 9576 584
* 9577 8005
+ 9578 5
= 9575 9579
all 9580
s 8619
* 8035 17
+ 9583 5
* 9582 9584
+ 17 9585
* 1 9584
+ 9587 17
* 9588 8036
+ 9589 5
= 9586 9590
all 9591
all 9592
spec 527 252 1606
spec 9593 127 9594
spec 9581 5 9595
spec 9570 1 9596
mp 9561 9562 9597
intro 9598
mp 9419 9556 9599
intro 9600
mp 9422 1606 9601
= 8674 9427
imp 9603 89
all 9604
imp 9605 89
* 7178 1
= 9607 5
imp 9608 89
all 9609
imp 9610 89
+ 762 5
= 9612 7215
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 7214 9617
imp 9618 89
imp 9611 9619
imp 7222 9620
+ 9572 112
* 9361 9622
= 169 7224
imp 9624 89
all 9625
imp 9626 89
+ 7229 17
= 795 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9627 9633
imp 9634 89
* 7224 1
= 9636 5
imp 9637 89
all 9638
imp 9639 89
+ 795 5
= 9641 9628
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9627 9646
imp 9647 89
imp 9640 9648
imp 9635 9649
all 9650
= 169 7772
imp 9652 89
all 9653
imp 9654 89
+ 7777 17
= 1234 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9655 9661
imp 9662 89
* 7772 1
= 9664 5
imp 9665 89
all 9666
imp 9667 89
+ 1234 5
= 9669 9656
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9655 9674
imp 9675 89
imp 9668 9676
imp 9663 9677
all 9678
all 9679
= 1496 534
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 532 9685
imp 9686 89
+ 1496 5
= 9688 534
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 532 9693
imp 9694 89
imp 546 9695
imp 9687 9696
all 9697
all 9698
all 9699
spec 560 584 1606
spec 9700 267 9701
spec 9680 5 9702
spec 9651 1 9703
spec 9621 9623 9704
mp 600 9705 1606
= 8674 9424
imp 9707 89
all 9708
imp 9709 89
* 861 591
s 9711
* 9712 127
s 9713
= 9607 9714
imp 9715 89
all 9716
imp 9717 89
* 9714 5
= 9607 9719
imp 9720 89
all 9721
imp 9722 89
imp 9718 9723
= 9636 17
imp 9725 89
all 9726
imp 9727 89
= 9636 69
imp 9729 89
all 9730
imp 9731 89
imp 9728 9732
all 9733
spec 337 9358 1606
spec 9734 9361 9735
spec 9724 9622 9736
= 7 584
imp 9738 89
all 9739
imp 9740 89
* 6 591
s 9742
* 9743 1
= 9744 9714
imp 9745 89
all 9746
imp 9747 89
imp 9741 9748
spec 9749 5 1606
mp 583 9750 1606
mp 9710 9737 9751
mp 9606 9706 9752
intro 9753
intro 9754
gen 9755
gen 9756
mp 9439 9602 9757
intro 9758
mp 9442 9448 9759
intro 9760
mp 9410 1606 9761
intro 9762
gen 9763
mp 9369 9392 9764
intro 9765
dne 9766
intro 9767
intro 9768
intro 9769
gen 9770
gen 9771
gen 9772
gen 9773
mp 624 9352 9774
intro 9775
mp 532 1606 1606
intro 9777
intro 9778
mp 540 1606 9779
intro 9780
dne 9781
mp 532 1606 9782
mp 538 1606 1606
intro 9784
intro 9785
mp 540 1606 9786
intro 9787
dne 9788
+ 584 17
= 9790 9393
imp 9791 89
all 9792
imp 9793 89
= 8596 17
imp 9795 89
all 9796
+ 591 112
+ 8041 127
= 9798 9799
imp 9800 89
all 9801
imp 9802 89
* 8 8005
+ 9804 112
= 9790 9805
spec 9801 8 1606
* 18 8036
+ 9808 127
= 4876 9809
* 5 8005
+ 9811 112
= 1 591
refl 584
law 9814
subst 9813 584 9812 1606 9815
* 17 8036
+ 9817 127
+ 9818 1
= 9819 9809
* 8036 5
= 1 9821
refl 8596
law 9823
subst 9822 8596 17 1606 9824
subst 5418 17 8596 9825 5426
+ 9818 9821
= 9827 1
* 1 3931
* 5 3931
+ 268 112
+ 9830 9831
+ 5 9832
+ 3922 9833
+ 9829 9834
+ 1 9835
= 1 9809
= 9809 1
+ 9830 268
+ 5 9839
+ 3922 9840
+ 9829 9841
+ 1 9842
+ 9843 112
* 267 584
* 5 9845
* 17 9845
+ 9847 5416
+ 17 9848
+ 922 9849
+ 9846 9850
+ 5 9851
+ 9852 127
= 9853 1
+ 9842 112
+ 1 9855
+ 9851 127
+ 5 9857
= 9858 8
= 9857 1
+ 9841 112
+ 9829 9861
+ 9850 127
+ 9846 9863
+ 9846 1
= 9864 9865
= 9863 1
+ 9840 112
+ 3922 9868
+ 9849 127
+ 922 9870
+ 922 1
= 9871 9872
= 9870 1
+ 9839 112
+ 5 9875
+ 9848 127
+ 17 9877
= 9878 25
+ 9848 1
+ 5416 1
+ 9847 9881
= 9880 9882
* 584 591
* 112 9884
+ 9885 5
+ 9886 1
+ 9885 8
= 9887 9888
all 9889
spec 23 9830 1606
spec 9890 268 9891
spec 9883 112 9892
refl 9876
law 9894
subst 9879 9875 9832 9893 9895
+ 9849 1
+ 17 9880
= 9897 9898
+ 112 8
= 159 9900
all 9901
spec 23 5 1606
spec 9902 9839 9903
spec 9899 112 9904
subst 9874 9876 9833 9896 9905
refl 9869
law 9907
subst 9873 9868 9833 9906 9908
+ 9850 1
+ 922 9897
= 9910 9911
+ 3246 5
+ 9913 1
+ 3246 8
= 9914 9915
all 9916
spec 23 3922 1606
spec 9917 9840 9918
spec 9912 112 9919
subst 9867 9869 9834 9909 9920
refl 9862
law 9922
subst 9866 9861 9834 9921 9923
+ 9851 1
+ 9846 9910
= 9925 9926
* 17 9884
+ 9928 5
+ 9929 1
+ 9928 8
= 9930 9931
all 9932
spec 23 9829 1606
spec 9933 9841 9934
spec 9927 112 9935
subst 9860 9862 9835 9924 9936
refl 9856
law 9938
subst 9859 9855 9835 9937 9939
+ 9852 1
+ 5 9925
= 9941 9942
spec 23 1 1606
spec 22 9842 9944
spec 9943 112 9945
subst 9854 9856 9836 9940 9946
= 9809 8770
= 9808 1
+ 3931 267
+ 51 9950
* 13 9951
+ 5 17
+ 9845 584
+ 51 9954
* 9953 9955
= 9956 1
+ 9829 3922
+ 1 9958
+ 9959 9840
+ 9846 922
+ 5 9961
+ 9962 9849
= 9963 1
+ 9958 9840
+ 1 9965
+ 9961 9849
+ 5 9967
= 9968 8
+ 9961 1
+ 9846 9872
= 9970 9971
spec 9933 3922 9934
spec 9972 9840 9973
refl 9966
law 9975
subst 9969 9965 9842 9974 9976
+ 9962 1
+ 5 9970
= 9978 9979
spec 22 9958 9944
spec 9980 9840 9981
subst 9964 9966 9843 9977 9982
* 1 9951
* 5 9951
+ 9984 9985
* 5 9955
* 17 9955
+ 9987 9988
= 9989 1
+ 9959 9985
+ 9962 9988
= 9992 9978
= 9988 1
* 5 51
* 5 9950
+ 9995 9996
* 17 51
* 17 9954
+ 9998 9999
= 10000 1
+ 5 9996
+ 17 9999
= 10003 25
+ 9845 1
* 17 10005
+ 9847 70
= 10006 10007
* 112 8
+ 148 326
= 10009 10010
all 10011
spec 74 5 1606
spec 10012 3931 10013
spec 10008 267 10014
refl 10002
law 10016
subst 10004 9996 9839 10015 10017
+ 1 9999
= 10000 10019
refl 9997
law 10021
subst 10020 9995 5 4570 10022
subst 10001 10002 9840 10018 10023
* 17 304
+ 9998 70
= 10025 10026
spec 10012 51 10013
spec 10027 9950 10028
subst 9994 9997 9840 10024 10029
refl 9991
law 10031
subst 9993 9985 9840 10030 10032
+ 1 9988
= 9989 10034
= 9987 1
* 1 9950
+ 52 10037
* 5 9954
+ 9995 10039
= 10040 1
+ 1 10037
+ 5 10039
= 10043 8
* 5 10005
+ 9846 59
= 10045 10046
spec 74 1 1606
spec 73 3931 10048
spec 10047 267 10049
refl 10042
law 10051
subst 10044 10037 9958 10050 10052
+ 1 10039
= 10040 10054
spec 53 1 1606
refl 10038
law 10057
subst 10055 52 1 10056 10058
subst 10041 10042 9959 10053 10059
* 5 304
+ 9995 59
= 10061 10062
spec 73 51 10048
spec 10063 9950 10064
subst 10036 10038 9959 10060 10065
refl 9986
law 10067
subst 10035 9984 9959 10066 10068
subst 9990 9991 9960 10033 10069
* 9953 1
+ 59 70
= 10071 10072
spec 80 1 1606
spec 79 5 10074
spec 10073 9951 10075
subst 9957 9986 9960 10070 10076
subst 9957 9960 9843 9983 10077
* 13 8005
* 9953 8036
= 10080 10071
= 8036 1
+ 9950 51
+ 9954 51
= 10084 1
+ 51 267
+ 3931 10086
+ 9845 304
+ 51 10005
= 10088 10089
+ 9884 8
+ 9884 1
+ 5 10092
= 10091 10093
all 10094
spec 34 3931 1606
spec 10095 51 10096
spec 10090 267 10097
+ 3931 4919
+ 584 51
+ 9845 10100
= 10101 10005
+ 1 584
= 1488 10103
spec 15 267 1606
spec 10104 51 10105
refl 10099
law 10107
subst 10102 4919 10086 10106 10108
+ 9954 1
+ 9845 1488
= 10110 10111
+ 9884 5
+ 10113 1
= 10114 10091
all 10115
spec 23 3931 1606
spec 10116 267 10117
spec 10112 51 10118
subst 10085 10099 10087 10109 10119
subst 10085 10087 9951 10098 10120
s 9950
= 1 10084
+ 9950 0
s 10124
+ 9954 0
s 10126
= 10127 193
add0 9950
law 10129
refl 10125
law 10131
subst 10128 10124 9950 10130 10132
addS 9950 0
law 10134
subst 10085 10125 10122 10133 10135
refl 10083
law 10137
subst 10123 10083 10122 10136 10138
= 8036 193
= 8035 1
* 4905 267
* 10086 584
= 10143 1
+ 267 3931
spec 10104 3931 10105
+ 9478 3931
* 51 584
+ 10148 9845
+ 1 9845
= 10149 10150
spec 56 267 1606
refl 10147
law 10153
subst 10151 9478 267 10152 10154
* 10086 1
+ 55 1268
= 10156 10157
+ 51 5
* 10159 1
+ 55 59
= 10160 10161
all 10162
spec 80 51 1606
spec 10163 127 10164
spec 10158 267 10165
subst 10144 10147 10145 10155 10166
subst 10144 10145 9950 10146 10167
= 8035 4656
= 635 1
= 1 4919
= 4919 1
+ 127 0
s 10173
= 4492 193
add0 127
law 10176
refl 10174
law 10178
subst 10175 10173 127 10177 10179
addS 127 0
law 10181
subst 10172 10174 633 10180 10182
refl 4917
law 10184
subst 10171 4917 633 10183 10185
subst 10170 4917 4905 4922 10186
refl 8004
law 10188
subst 10169 633 4905 10187 10189
subst 10141 10142 9950 10168 10190
refl 8005
law 10192
subst 10140 8004 9950 10191 10193
subst 10082 10122 10083 10139 10194
subst 10082 10083 9951 10121 10195
refl 10079
law 10197
subst 10081 8005 9951 10196 10198
= 9808 8041
spec 9334 1 9335
refl 9804
law 10202
subst 10200 8 13 10201 10203
subst 9949 10079 9952 10199 10204
subst 9949 9952 9843 10078 10205
refl 9805
law 10207
subst 9948 9804 9843 10206 10208
subst 9838 9844 9836 9947 10209
subst 9837 9805 9836 10210 10208
+ 9833 9959
+ 5416 127
+ 9847 10213
+ 17 10214
+ 10215 9962
= 10216 1
+ 3922 9832
+ 9829 10218
+ 1 10219
+ 5 10220
+ 922 10214
+ 9846 10222
+ 5 10223
+ 17 10224
= 10225 1
+ 5 10219
+ 1 10227
+ 17 10223
+ 5 10229
= 10230 8
= 10229 1
+ 5 10218
+ 9829 10233
+ 17 10222
+ 9846 10235
= 10236 9865
+ 17 9872
+ 922 25
= 10238 10239
+ 5 113
= 9900 10241
all 10242
spec 34 5 1606
spec 10243 3922 10244
spec 10240 9832 10245
refl 10234
law 10247
subst 10237 10233 9834 10246 10248
+ 17 9865
+ 9846 25
= 10250 10251
spec 10243 9829 10244
spec 10252 10218 10253
subst 10232 10234 9835 10249 10254
refl 10228
law 10256
subst 10231 10227 9835 10255 10257
spec 10243 1 10244
spec 32 10219 10259
subst 10226 10228 9836 10258 10260
+ 9832 9959
+ 5 10262
+ 10214 9962
+ 17 10264
= 10265 25
= 10264 1
+ 3922 9831
+ 9829 10268
+ 1 10269
+ 9830 10270
+ 922 10213
+ 9846 10272
+ 5 10273
+ 9847 10274
= 10275 1
+ 9830 10269
+ 1 10277
+ 9847 10273
+ 5 10279
= 10280 8
= 10279 1
+ 9830 10268
+ 9829 10283
+ 9847 10272
+ 9846 10285
= 10286 9865
+ 9847 9872
+ 9847 1
+ 922 10289
= 10288 10290
+ 9885 1
+ 5 10292
= 9888 10293
all 10294
spec 34 9830 1606
spec 10295 3922 10296
spec 10291 9831 10297
refl 10284
law 10299
subst 10287 10283 10218 10298 10300
+ 9847 9865
+ 9846 10289
= 10302 10303
spec 10295 9829 10296
spec 10304 10268 10305
subst 10282 10284 10219 10301 10306
refl 10278
law 10308
subst 10281 10277 10219 10307 10309
+ 9847 8
+ 5 10289
= 10311 10312
spec 10295 1 10296
spec 10313 10269 10314
subst 10276 10278 10220 10310 10315
+ 9831 9959
+ 9830 10317
+ 10213 9962
+ 9847 10319
= 10320 10289
= 10319 1
+ 3922 112
+ 9829 10323
+ 1 10324
+ 268 10325
+ 922 127
+ 9846 10327
+ 5 10328
+ 5416 10329
= 10330 1
+ 268 10324
+ 1 10332
+ 5416 10328
+ 5 10334
= 10335 8
= 10334 1
+ 268 10323
+ 9829 10338
+ 5416 10327
+ 9846 10340
= 10341 9865
+ 5416 9872
+ 922 9881
= 10343 10344
+ 6235 8
+ 6235 1
+ 5 10347
= 10346 10348
all 10349
spec 34 268 1606
spec 10350 3922 10351
spec 10345 112 10352
refl 10339
law 10354
subst 10342 10338 10268 10353 10355
+ 5416 9865
+ 9846 9881
= 10357 10358
spec 10350 9829 10351
spec 10359 10323 10360
subst 10337 10339 10269 10356 10361
refl 10333
law 10363
subst 10336 10332 10269 10362 10364
+ 5416 8
+ 5 9881
= 10366 10367
spec 10350 1 10351
spec 10368 10324 10369
subst 10331 10333 10270 10365 10370
+ 112 9959
+ 268 10372
+ 127 9962
+ 5416 10374
= 10375 9881
= 10374 1
+ 112 9958
+ 1 10378
+ 127 9961
+ 5 10380
= 10381 8
= 10380 1
+ 112 3922
+ 9829 10384
+ 127 922
+ 9846 10386
= 10387 9865
= 128 8770
spec 15 112 1606
spec 10389 3922 10390
refl 10385
law 10392
subst 10388 10384 10323 10391 10393
+ 127 9865
+ 9846 128
= 10395 10396
+ 267 8
+ 5 1329
= 10398 10399
all 10400
spec 34 112 1606
spec 10401 9829 10402
spec 10397 3922 10403
subst 10383 10385 10324 10394 10404
refl 10379
law 10406
subst 10382 10378 10324 10405 10407
spec 10401 1 10402
spec 4912 9958 10409
subst 10377 10379 10325 10408 10410
refl 10373
law 10412
subst 10376 10372 10325 10411 10413
+ 10213 1
+ 5416 128
= 10415 10416
+ 6235 5
+ 10418 1
= 10419 10346
all 10420
spec 23 268 1606
spec 10421 112 10422
spec 10417 9959 10423
subst 10322 10373 10326 10414 10424
subst 10322 10326 10270 10371 10425
refl 10318
law 10427
subst 10321 10317 10270 10426 10428
+ 10214 1
+ 9847 10415
= 10430 10431
spec 9890 9831 9891
spec 10432 9959 10433
subst 10267 10318 10271 10429 10434
subst 10267 10271 10220 10316 10435
refl 10263
law 10437
subst 10266 10262 10220 10436 10438
+ 10215 1
+ 17 10430
= 10440 10441
spec 9902 9832 9903
spec 10442 9959 10443
subst 10217 10263 10221 10439 10444
subst 10217 10221 9836 10261 10445
+ 9833 8596
+ 10215 9821
= 10448 10440
= 9821 1
* 9951 1
* 9955 5
= 10452 1
* 9950 1
+ 55 10454
* 9954 5
+ 233 10456
= 10457 1
+ 1 10454
+ 5 10456
= 10460 8
= 10456 1
+ 3981 1268
* 9845 5
+ 10464 6158
= 10465 1
+ 9829 1268
+ 9846 6158
= 10468 9865
= 1539 4656
spec 66 267 1606
spec 10470 1 10471
refl 10467
law 10473
subst 10469 1268 3922 10472 10474
+ 1 6158
= 10465 10476
= 10464 1
* 127 3922
* 267 922
= 10480 1
* 2675 267
* 268 1
* 5 1268
= 10483 10484
spec 85 127 4786
spec 10485 267 10486
* 1413 267
* 3962 584
= 10489 4656
spec 3923 1 3924
refl 10488
law 10492
subst 10490 1413 2675 10491 10493
= 1 10489
spec 6162 1 6163
spec 3965 267 10496
subst 10495 10488 10479 10497 10493
subst 10481 10488 10482 10494 10498
subst 10481 10482 9829 10487 10499
* 267 6158
= 10501 1268
refl 3982
law 10503
subst 10502 1268 3922 10472 10504
* 9845 1
* 267 1539
= 10506 10507
spec 6162 267 6163
spec 10508 1 10509
subst 10478 3982 10479 10505 10510
subst 10478 10479 9829 10500 10511
refl 10463
law 10513
subst 10477 3981 9829 10512 10514
subst 10466 10467 9958 10475 10515
* 9954 1
+ 10506 1539
= 10517 10518
* 10113 1
* 9884 1
+ 10521 59
= 10520 10522
all 10523
spec 80 3931 1606
spec 10524 267 10525
spec 10519 1 10526
subst 10462 10463 9958 10516 10527
refl 10459
law 10529
subst 10461 10454 9958 10528 10530
+ 1 10456
= 10457 10532
spec 56 1 1606
refl 10455
law 10535
subst 10533 55 1 10534 10536
subst 10458 10459 9959 10531 10537
* 9955 1
+ 55 10517
= 10539 10540
spec 10163 9950 10164
spec 10541 1 10542
subst 10453 10455 9959 10538 10543
= 9821 64
subst 10545 8005 9951 10196 9824
subst 10450 10451 9959 10544 10546
refl 10447
law 10548
subst 10449 8596 9959 10547 10549
+ 1 9821
= 9827 10551
= 9818 1
= 9818 8770
= 9817 1
= 9817 70
refl 9811
law 10557
subst 10556 8005 9951 10196 10558
subst 10555 9985 9840 10030 10559
refl 9812
law 10561
subst 10554 9811 9840 10560 10562
subst 10553 9868 9833 9906 10563
+ 9812 8596
refl 10565
law 10566
subst 10552 9812 9833 10564 10567
subst 9828 10447 10212 10550 10568
subst 9828 10212 9836 10446 10569
subst 9828 9836 9805 10211 10570
subst 9820 8596 17 9826 10571
subst 9810 9812 584 9816 10572
mp 9806 9807 10573
intro 10574
mp 9803 1606 10575
intro 10576
gen 10577
mp 9797 1606 10578
intro 10579
dne 10580
mp 9794 1606 10581
intro 10582
gen 10583
mp 537 9789 10584
intro 10585
dne 10586
mp 551 9783 10587
intro 10588
intro 10589
intro 10590
gen 10591
gen 10592
gen 10593
gen 10594
gen 10595
mp 561 9776 10596
intro 10597
+ 3916 17
* 738 10599
+ 112 10600
= 10601 1
* 1 3939
* 1 3252
* 112 112
* 17 10605
* 1 10606
+ 17 3252
+ 5 10608
+ 10607 10609
+ 10604 10610
+ 10603 10611
+ 64 10612
* 5 10599
+ 10614 112
* 10615 633
+ 10616 17
= 1 10617
= 10617 1
+ 10607 10608
+ 10604 10620
+ 10603 10621
+ 64 10622
+ 10623 5
* 5 3918
* 127 127
* 112 10626
* 5 10627
+ 112 3927
+ 10628 10629
+ 3928 10630
+ 10625 10631
+ 3019 10632
+ 10633 17
= 10634 1
+ 10622 5
+ 64 10636
+ 10632 17
+ 3019 10638
+ 3019 1
= 10639 10640
= 10638 1
+ 10621 5
+ 10603 10643
+ 10631 17
+ 10625 10645
+ 10625 1
= 10646 10647
= 10645 1
+ 10620 5
+ 10604 10650
+ 10630 17
+ 3928 10652
+ 3928 1
= 10653 10654
= 10652 1
+ 10608 5
+ 10607 10657
+ 10629 17
+ 10628 10659
+ 10628 1
= 10660 10661
= 10659 1
+ 5 3252
+ 17 10664
+ 112 25
+ 17 113
= 10666 10667
spec 4913 5 4914
spec 10668 3252 10669
+ 3252 5
+ 17 10671
+ 3927 17
+ 112 10673
= 10674 113
+ 3927 1
+ 1 3927
= 10676 10677
spec 15 3252 1606
spec 10678 5 10679
refl 10672
law 10681
subst 10675 10671 10664 10680 10682
+ 10629 1
+ 112 10676
= 10684 10685
spec 4932 3252 4933
spec 10686 5 10687
subst 10663 10672 10665 10683 10688
subst 10663 10665 10609 10670 10689
refl 10658
law 10691
subst 10662 10657 10609 10690 10692
+ 10630 1
+ 10628 10684
= 10694 10695
* 267 267
* 127 10697
* 17 10698
+ 10699 5
+ 10700 1
+ 10699 8
= 10701 10702
all 10703
spec 23 10607 1606
spec 10704 10608 10705
spec 10696 5 10706
subst 10656 10658 10610 10693 10707
refl 10651
law 10709
subst 10655 10650 10610 10708 10710
+ 10631 1
+ 3928 10694
= 10712 10713
* 17 3931
+ 10715 5
+ 10716 1
+ 10715 8
= 10717 10718
all 10719
spec 23 10604 1606
spec 10720 10620 10721
spec 10714 5 10722
subst 10649 10651 10611 10711 10723
refl 10644
law 10725
subst 10648 10643 10611 10724 10726
+ 10632 1
+ 10625 10712
= 10728 10729
* 17 869
+ 10731 5
+ 10732 1
+ 10731 8
= 10733 10734
all 10735
spec 23 10603 1606
spec 10736 10621 10737
spec 10730 5 10738
subst 10642 10644 10612 10727 10739
refl 10637
law 10741
subst 10641 10636 10612 10740 10742
+ 10633 1
+ 3019 10728
= 10744 10745
+ 10671 1
+ 3252 8
= 10747 10748
all 10749
spec 23 64 1606
spec 10750 10622 10751
spec 10746 5 10752
subst 10635 10637 10613 10743 10753
= 10617 42
= 10616 1
+ 10604 17
+ 64 10757
* 10758 4849
+ 3928 112
+ 3019 10760
* 10761 4905
= 10762 1
+ 64 10603
+ 10764 10621
+ 3019 10625
+ 10766 1
+ 3019 10647
= 10767 10768
spec 10750 10603 10751
spec 10769 10621 10770
* 64 4849
* 10757 4849
+ 10772 10773
* 3019 4905
* 10760 4905
+ 10775 10776
= 10777 1
+ 10764 10773
+ 10766 10776
= 10780 10767
= 10776 1
+ 10604 10607
+ 10783 10608
+ 3928 10628
+ 10785 1
+ 3928 10661
= 10786 10787
spec 10720 10607 10721
spec 10788 10608 10789
* 10604 4849
* 17 4849
+ 10791 10792
* 3928 4905
* 112 4905
+ 10794 10795
= 10796 1
+ 10783 10792
+ 10785 10795
= 10799 10786
= 10795 1
+ 9998 3252
* 112 51
+ 10803 3927
= 10804 10677
spec 53 17 1606
refl 10802
law 10807
subst 10805 9998 17 10806 10808
* 112 304
+ 10803 326
= 10810 10811
* 127 8
+ 3267 1413
= 10813 10814
all 10815
spec 74 17 1606
spec 10816 51 10817
spec 10812 112 10818
subst 10801 10802 10608 10809 10819
refl 10798
law 10821
subst 10800 10792 10608 10820 10822
+ 1 10795
= 10796 10824
= 10794 1
* 10604 51
* 10604 112
+ 10827 10828
* 3928 51
* 3928 127
+ 10830 10831
= 10832 1
+ 10604 10828
+ 3928 10831
= 10835 10654
= 10831 1
* 3252 112
* 1 10838
* 3927 127
* 5 10840
= 10841 59
* 3927 1
* 112 1413
= 10843 10844
all 4797
spec 86 17 1606
spec 10846 112 10847
spec 10845 112 10848
refl 10839
law 10850
subst 10842 10838 10606 10849 10851
* 3928 1
* 5 10843
= 10853 10854
spec 85 3252 4786
spec 10855 112 10856
subst 10837 10839 10607 10852 10857
refl 10834
law 10859
subst 10836 10828 10607 10858 10860
+ 1 10831
= 10832 10862
spec 53 10604 1606
refl 10829
law 10865
subst 10863 10827 10604 10864 10866
subst 10833 10834 10783 10861 10867
* 3928 304
+ 10830 10853
= 10869 10870
* 10715 8
* 10715 5
* 10715 1
+ 10873 10874
= 10872 10875
all 10876
spec 74 10604 1606
spec 10877 51 10878
spec 10871 112 10879
subst 10826 10829 10783 10868 10880
refl 10793
law 10882
subst 10825 10791 10783 10881 10883
subst 10797 10798 10784 10823 10884
* 10760 1
+ 10853 326
= 10886 10887
* 10716 1
+ 10874 59
= 10889 10890
all 10891
spec 80 10604 1606
spec 10892 17 10893
spec 10888 4849 10894
subst 10782 10793 10784 10885 10895
subst 10782 10784 10621 10790 10896
refl 10779
law 10898
subst 10781 10773 10621 10897 10899
+ 1 10776
= 10777 10901
= 10775 1
* 64 51
* 64 112
+ 10904 10905
* 3019 51
* 3019 127
+ 10907 10908
= 10909 1
+ 64 10905
+ 3019 10908
= 10912 10640
* 3019 1
* 5 70
= 10914 10915
spec 85 5 4786
spec 10916 112 10917
refl 10911
law 10919
subst 10913 10905 10603 10918 10920
+ 1 10908
= 10909 10922
spec 53 64 1606
refl 10906
law 10925
subst 10923 10904 64 10924 10926
subst 10910 10911 10764 10921 10927
* 3019 304
+ 10907 10914
= 10929 10930
* 3252 8
* 3252 5
* 3252 1
+ 10933 10934
= 10932 10935
all 10936
spec 74 64 1606
spec 10937 51 10938
spec 10931 112 10939
subst 10903 10906 10764 10928 10940
refl 10774
law 10942
subst 10902 10772 10764 10941 10943
subst 10778 10779 10765 10900 10944
* 10761 1
+ 10914 10886
= 10946 10947
* 10671 1
+ 10934 59
= 10949 10950
all 10951
spec 80 64 1606
spec 10952 10757 10953
spec 10948 4849 10954
subst 10763 10774 10765 10945 10955
subst 10763 10765 10623 10771 10956
* 10758 371
* 10761 633
= 10959 10946
= 633 1
spec 10389 51 10390
= 1 4917
= 4917 1
= 10174 193
add0 112
law 10966
refl 4884
law 10968
subst 10965 4603 112 10967 10969
addS 112 0
law 10971
subst 10964 4884 371 10970 10972
refl 4880
law 10974
subst 10963 4880 371 10973 10975
subst 10961 4880 4849 10962 10976
refl 10958
law 10978
subst 10960 371 4849 10977 10979
* 1 633
= 10616 10981
= 10615 1
+ 64 10604
+ 10984 17
+ 3019 3928
+ 10986 1
+ 3019 10654
= 10987 10988
spec 10750 10604 10751
spec 10989 17 10990
= 10615 4876
= 10614 1
* 1 10664
* 5 25
+ 3019 59
= 10995 10996
spec 73 5 10048
spec 10997 3252 10998
= 10614 59
= 10599 1
= 10599 42
spec 3953 17 3954
refl 517
law 11004
subst 11002 421 3252 11003 11005
subst 11001 10671 10664 10680 11006
refl 520
law 11008
subst 11000 517 10664 11007 11009
subst 10993 10994 10984 10999 11010
refl 521
law 11012
subst 10992 520 10984 11011 11013
subst 10983 10985 10758 10991 11014
refl 522
law 11016
subst 10982 521 10758 11015 11017
subst 10756 10958 10759 10980 11018
subst 10756 10759 10623 10957 11019
refl 523
law 11021
subst 10755 522 10623 11020 11022
subst 10619 10624 10613 10754 11023
subst 10618 523 10613 11024 11022
+ 10607 10664
+ 10604 11026
+ 10603 11027
+ 64 11028
+ 17 11029
+ 17 3927
+ 10628 11031
+ 3928 11032
+ 10625 11033
+ 3019 11034
+ 112 11035
= 11036 1
+ 17 11028
+ 64 11038
+ 112 11034
+ 3019 11040
= 11041 10640
= 11040 1
+ 17 11027
+ 10603 11044
+ 112 11033
+ 10625 11046
= 11047 10647
= 11046 1
+ 17 11026
+ 10604 11050
+ 112 11032
+ 3928 11052
= 11053 10654
= 11052 1
+ 10607 10665
+ 112 11031
+ 10628 11057
= 11058 10661
refl 11056
law 11060
subst 11059 10665 10609 10670 11061
+ 112 10661
+ 10628 113
= 11063 11064
spec 4913 10607 4914
spec 11065 10664 11066
subst 11055 11056 10610 11062 11067
refl 11051
law 11069
subst 11054 11050 10610 11068 11070
+ 112 10654
+ 3928 113
= 11072 11073
spec 4913 10604 4914
spec 11074 11026 11075
subst 11049 11051 10611 11071 11076
refl 11045
law 11078
subst 11048 11044 10611 11077 11079
+ 112 10647
+ 10625 113
= 11081 11082
spec 4913 10603 4914
spec 11083 11027 11084
subst 11043 11045 10612 11080 11085
refl 11039
law 11087
subst 11042 11038 10612 11086 11088
+ 112 10640
+ 3019 113
= 11090 11091
spec 4913 64 4914
spec 11092 11028 11093
subst 11037 11039 10613 11089 11094
= 10601 113
= 10600 1
+ 1 1043
+ 51 11098
* 11099 10664
+ 5 3934
+ 51 11101
* 11102 11031
= 11103 1
+ 10603 10783
+ 64 11105
+ 10664 11106
+ 10625 10785
+ 3019 11108
+ 11031 11109
= 11110 1
+ 10607 3252
+ 10604 11112
+ 10603 11113
+ 64 11114
+ 5 11115
+ 10628 3927
+ 3928 11117
+ 10625 11118
+ 3019 11119
+ 17 11120
= 11121 1
+ 5 11114
+ 64 11123
+ 17 11119
+ 3019 11125
= 11126 10640
= 11125 1
+ 5 11113
+ 10603 11129
+ 17 11118
+ 10625 11131
= 11132 10647
= 11131 1
+ 5 11112
+ 10604 11135
+ 17 11117
+ 3928 11137
= 11138 10654
+ 17 10661
+ 10628 25
= 11140 11141
spec 10243 10607 10244
spec 11142 3252 11143
refl 11136
law 11145
subst 11139 11135 11026 11144 11146
+ 17 10654
+ 3928 25
= 11148 11149
spec 10243 10604 10244
spec 11150 11112 11151
subst 11134 11136 11027 11147 11152
refl 11130
law 11154
subst 11133 11129 11027 11153 11155
+ 17 10647
+ 10625 25
= 11157 11158
spec 10243 10603 10244
spec 11159 11113 11160
subst 11128 11130 11028 11156 11161
refl 11124
law 11163
subst 11127 11123 11028 11162 11164
+ 17 10640
+ 3019 25
= 11166 11167
spec 10243 64 10244
spec 11168 11114 11169
subst 11122 11124 11029 11165 11170
+ 3252 11106
+ 5 11172
+ 3927 11109
+ 17 11174
= 11175 25
= 11174 1
+ 3252 11105
+ 64 11178
+ 3927 11108
+ 3019 11180
= 11181 10640
= 11180 1
+ 3252 10783
+ 10603 11184
+ 3927 10785
+ 10625 11186
= 11187 10647
= 11186 1
+ 3252 10607
+ 10604 11190
+ 3927 10628
+ 3928 11192
= 11193 10654
spec 10678 10607 10679
refl 11191
law 11196
subst 11194 11190 11112 11195 11197
+ 3927 10654
+ 3928 10676
= 11199 11200
+ 3931 8
+ 3931 1
+ 5 11203
= 11202 11204
all 11205
spec 34 3252 1606
spec 11206 10604 11207
spec 11201 10607 11208
subst 11189 11191 11113 11198 11209
refl 11185
law 11211
subst 11188 11184 11113 11210 11212
+ 3927 10647
+ 10625 10676
= 11214 11215
spec 11206 10603 11207
spec 11216 10783 11217
subst 11183 11185 11114 11213 11218
refl 11179
law 11220
subst 11182 11178 11114 11219 11221
+ 3927 10640
+ 3019 10676
= 11223 11224
spec 11206 64 11207
spec 11225 11105 11226
subst 11177 11179 11115 11222 11227
refl 11173
law 11229
subst 11176 11172 11115 11228 11230
+ 11031 1
+ 17 10676
= 11232 11233
spec 9902 3252 9903
spec 11234 11106 11235
subst 11111 11173 11116 11231 11236
subst 11111 11116 11029 11171 11237
* 51 10664
* 11098 10664
+ 11239 11240
* 51 11031
* 11101 11031
+ 11242 11243
= 11244 1
+ 10664 11240
+ 11031 11243
= 11247 11232
= 11243 1
+ 10603 10607
+ 10984 11250
+ 10625 10628
+ 10986 11252
= 11253 1
+ 10604 11250
+ 64 11255
+ 3928 11252
+ 3019 11257
= 11258 10640
+ 3928 10647
+ 10625 10654
= 11260 11261
+ 10715 1
+ 5 11263
= 10718 11264
all 11265
spec 34 10604 1606
spec 11266 10603 11267
spec 11262 10607 11268
refl 11256
law 11270
subst 11259 11255 11105 11269 11271
spec 10989 11250 10990
subst 11254 11256 11106 11272 11273
* 1043 10664
+ 10994 11275
* 5 11031
* 3934 11031
+ 11277 11278
= 11279 1
+ 10984 11275
+ 10986 11278
= 11282 10987
= 11278 1
* 1043 5
* 1043 3252
+ 11285 11286
* 3934 17
* 3934 3927
+ 11288 11289
= 11290 1
+ 10603 11286
+ 10625 11289
= 11293 10647
= 11289 1
* 112 3252
* 1 11296
* 127 3927
* 5 11298
= 11299 59
= 11298 1
* 421 112
* 3916 127
= 11303 2675
refl 11302
law 11305
subst 11304 421 3252 11003 11306
= 1 11303
* 3916 1
* 127 326
= 11309 11310
spec 3966 17 3967
spec 11311 112 11312
subst 11308 11302 11296 11313 11306
subst 11301 11302 10838 11307 11314
subst 11301 10838 10606 10849 11315
refl 11297
law 11317
subst 11300 11296 10606 11316 11318
spec 4785 3252 4787
subst 11295 11297 10607 11319 11320
refl 11292
law 11322
subst 11294 11286 10607 11321 11323
+ 1 11289
= 11290 11325
= 11288 1
* 1 148
* 5 146
= 11329 59
refl 11328
law 11331
subst 11330 148 3939 3955 11332
spec 4785 5 4787
subst 11327 11328 10603 11333 11334
refl 11287
law 11336
subst 11326 11285 10603 11335 11337
subst 11291 11292 11250 11324 11338
* 3934 25
+ 11288 4783
= 11340 11341
* 3936 8
* 3936 5
* 3936 1
+ 11344 11345
= 11343 11346
all 11347
spec 74 1043 1606
spec 11348 5 11349
spec 11342 3252 11350
subst 11284 11287 11250 11339 11351
refl 11281
law 11353
subst 11283 11275 11250 11352 11354
+ 1 11278
= 11279 11356
refl 11276
law 11358
subst 11357 10994 10984 10999 11359
subst 11280 11281 11251 11355 11360
* 11101 1
+ 59 4783
= 11362 11363
spec 79 1043 10074
spec 11364 10664 11365
subst 11249 11276 11251 11361 11366
subst 11249 11251 11106 11274 11367
refl 11246
law 11369
subst 11248 11240 11106 11368 11370
+ 1 11243
= 11244 11372
= 11242 1
* 51 3252
+ 233 11375
* 51 3927
+ 2058 11377
= 11378 1
+ 5 11375
+ 17 11377
= 11381 25
spec 56 3252 1606
refl 11380
law 11384
subst 11382 11375 3252 11383 11385
+ 1 11377
= 11378 11387
spec 56 5 1606
refl 11376
law 11390
subst 11388 233 5 11389 11391
subst 11379 11380 10664 11386 11392
* 51 25
+ 2058 55
= 11394 11395
* 51 8
+ 233 55
= 11397 11398
all 11399
spec 74 51 1606
spec 11400 5 11401
spec 11396 3252 11402
subst 11374 11376 10664 11393 11403
refl 11241
law 11405
subst 11373 11239 10664 11404 11406
subst 11245 11246 11107 11371 11407
* 11102 1
+ 55 11362
= 11409 11410
spec 10163 11098 10164
spec 11411 10664 11412
subst 11104 11241 11107 11408 11413
subst 11104 11107 11029 11238 11414
* 11099 517
* 11102 10599
= 11417 11409
refl 11416
law 11419
subst 11418 517 10664 11007 11420
* 1 10599
= 10600 11422
= 738 1
+ 11098 51
+ 11101 51
= 11426 1
+ 51 1043
+ 1 11428
+ 5 304
+ 51 8
= 11430 11431
spec 34 1 1606
spec 33 51 11433
spec 11432 1043 11434
+ 1043 51
+ 1 11436
+ 3934 51
+ 5 11438
= 11439 8
+ 3934 1
+ 1 3934
= 11441 11442
spec 15 1043 1606
spec 11443 51 11444
refl 11437
law 11446
subst 11440 11436 11428 11445 11447
+ 11101 1
+ 5 11441
= 11449 11450
spec 22 1043 9944
spec 11451 51 11452
subst 11427 11437 11429 11448 11453
subst 11427 11429 11099 11435 11454
s 11098
= 1 11426
+ 11098 0
s 11458
+ 11101 0
s 11460
= 11461 193
add0 11098
law 11463
refl 11459
law 11465
subst 11462 11458 11098 11464 11466
addS 11098 0
law 11468
subst 11427 11459 11456 11467 11469
refl 11425
law 11471
subst 11457 11425 11456 11470 11472
= 738 193
= 640 1
* 4849 1
* 4905 5
= 11477 1
+ 55 326
+ 233 3267
= 11480 1
+ 1 326
+ 5 3267
= 11483 8
refl 11482
law 11485
subst 11484 326 1043 4790 11486
+ 1 3267
= 11480 11488
refl 11479
law 11490
subst 11489 55 1 10534 11491
subst 11481 11482 11098 11487 11492
* 4905 1
+ 55 1413
= 11494 11495
spec 10163 112 10164
spec 11496 1 11497
subst 11478 11479 11098 11493 11498
= 640 64
refl 376
law 11501
subst 11500 371 4849 10977 11502
subst 11475 11476 11098 11499 11503
refl 516
law 11505
subst 11474 376 11098 11504 11506
subst 11424 11456 11425 11473 11507
subst 11424 11425 11099 11455 11508
refl 518
law 11510
subst 11423 516 11099 11509 11511
subst 11097 11416 11100 11421 11512
subst 11097 11100 11029 11415 11513
refl 519
law 11515
subst 11096 518 11029 11514 11516
subst 10602 11030 10613 11095 11517
subst 10602 10613 523 11025 11518
gen 11519
gen 11520
gen 11521
gen 11522
mp 528 10598 11523
intro 11524
imp 495 9365
all 11526
imp 11527 89
all 11528
imp 11529 89
imp 204 11530
all 11531
spec 11531 1 1606
spec 92 1 1606
mp 92 11533 11534
intro 11535
imp 375 9365
all 11537
imp 11538 89
all 11539
imp 11540 89
imp 451 11541
imp 11531 11542
all 11543
= 7 0
imp 11545 89
all 11546
imp 11547 89
imp 11548 506
all 11549
imp 11550 89
all 11551
imp 11552 89
imp 97 11553
ind 11531
* 6 112
s 11556
* 11557 1
* 253 0
s 11559
= 11558 11560
imp 11561 89
all 11562
imp 11563 89
imp 11548 11564
all 11565
spec 11551 0 1606
spec 181 1 1606
imp 97 186
imp 251 11569
= 737 17
imp 11571 89
all 11572
imp 11573 89
imp 108 5736
imp 11574 11575
all 11576
spec 125 193 1606
spec 11577 0 11578
spec 11570 1 11579
mp 11548 11580 1606
spec 97 1 1606
mp 97 11581 11582
mp 180 11568 11583
intro 11584
dne 11585
intro 11586
gen 11587
mp 11566 11567 11588
intro 11589
intro 11590
mp 11554 11555 11591
spec 8555 5 8556
mp 102 11593 8558
mp 451 11594 1606
mp 204 1606 11595
= 7 633
imp 11597 89
all 11598
imp 11599 89
* 8036 17
s 11601
= 9375 11602
imp 11603 89
all 11604
imp 11605 89
imp 11600 11606
all 11607
imp 11608 89
all 11609
imp 11610 89
* 456 5
= 11612 9571
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
= 113 112
imp 11619 89
all 11620
imp 11621 89
* 586 5
= 11623 9582
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 9356 11630
imp 9510 11631
imp 8034 11632
imp 8031 11633
imp 7589 2142
imp 317 11635
all 11636
* 757 5
s 9607
= 11638 11639
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 451 11646
imp 8161 11647
imp 11637 11648
imp 8080 11649
all 11650
= 304 591
imp 11652 89
all 11653
imp 11654 89
imp 436 2198
imp 317 11656
all 11657
* 790 5
* 7298 1
s 11660
= 11659 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 451 11668
imp 447 11669
imp 11658 11670
imp 11655 11671
all 11672
all 11673
spec 472 112 1606
spec 11674 17 11675
spec 11651 17 11676
spec 11634 5 11677
mp 432 11678 1606
mp 443 11679 1606
spec 92 17 1606
mp 11622 11680 11681
mp 812 11682 1606
= 7 635
imp 11684 89
all 11685
imp 11686 89
* 9712 17
s 11688
= 9744 11689
imp 11690 89
all 11691
imp 11692 89
imp 11687 11693
all 11694
imp 11695 89
all 11696
imp 11697 89
= 7 861
imp 11699 89
all 11700
imp 11701 89
* 8305 1
* 8336 17
s 11704
= 11703 11705
imp 11706 89
all 11707
imp 11708 89
imp 11702 11709
all 11710
imp 11711 89
all 11712
imp 11713 89
* 127 11689
+ 11715 17
* 9712 11716
s 11717
= 9744 11718
imp 11719 89
all 11720
imp 11721 89
imp 11687 11722
all 11723
* 17 9571
+ 11725 1
spec 11712 11726 1606
* 790 1
= 11728 5
imp 11729 89
all 11730
imp 11731 89
s 9821
* 9424 11733
* 112 11733
+ 11735 5
* 8036 11736
s 11737
= 1 11718
* 9712 1
s 11740
* 127 11741
+ 11742 1
* 9712 11743
s 11744
* 9714 11741
= 11745 11746
* 8336 1
s 11748
* 5 11749
+ 11750 1
* 8336 11751
s 11752
* 8336 5
s 11754
* 11755 11749
= 11753 11756
all 11757
spec 483 8036 1606
spec 11758 112 11759
spec 11747 5 11760
refl 11738
law 11762
subst 11739 11738 11734 11761 11763
= 1 127
imp 11765 89
* 9714 11689
= 9744 11767
imp 11768 89
all 11769
imp 11770 89
* 8336 267
s 11772
= 11728 11773
imp 11774 89
all 11775
imp 11776 89
* 11773 5
= 11728 11778
imp 11779 89
all 11780
imp 11781 89
imp 11777 11782
= 9664 17
imp 11784 89
all 11785
imp 11786 89
= 9664 69
imp 11788 89
all 11789
imp 11790 89
imp 11787 11791
all 11792
* 193 584
s 11794
spec 337 11795 1606
spec 11793 9424 11796
spec 11783 11733 11797
= 7 267
imp 11799 89
all 11800
imp 11801 89
= 11703 11773
imp 11803 89
all 11804
imp 11805 89
imp 9741 11806
spec 11807 1 1606
spec 209 127 9308
spec 340 1 1606
spec 339 127 11810
mp 11687 11811 1606
mp 2105 11809 11812
mp 11766 11813 1606
mp 11802 11808 11814
mp 9748 11798 11815
mp 11771 1606 11816
intro 11817
* 8336 112
s 11819
* 11773 11820
= 11703 11821
imp 11822 89
all 11823
imp 11824 89
subst 4562 1 127 1606 4568
* 861 762
s 11827
* 11828 1
= 11829 5
imp 11830 89
all 11831
imp 11832 89
* 11733 9424
= 1 11767
* 9714 1
* 1 9714
= 11836 11837
spec 66 9424 1606
spec 11838 11733 11839
refl 11734
law 11841
subst 11835 11734 11834 11840 11842
* 7268 1
= 11844 11689
imp 11845 89
all 11846
imp 11847 89
= 11829 11820
imp 11849 89
all 11850
imp 11851 89
* 11820 5
= 11829 11853
imp 11854 89
all 11855
imp 11856 89
imp 11852 11857
* 1281 795
s 11859
* 11860 1
= 11861 17
imp 11862 89
all 11863
imp 11864 89
= 11861 69
imp 11866 89
all 11867
imp 11868 89
imp 11865 11869
all 11870
spec 337 7239 1606
spec 11871 11733 11872
spec 11858 9424 11873
* 7239 17
= 11875 11733
spec 11846 17 1606
mp 11876 11877 1606
intro 11878
mp 11848 11874 11879
subst 11833 11834 11734 11843 11880
subst 11825 127 1 11826 11881
mp 11771 1606 11882
intro 11883
mp 11766 11818 11884
intro 11885
dne 11886
subst 11732 11734 11738 11764 11887
intro 11888
gen 11889
mp 11724 11727 11890
intro 11891
mp 11714 1606 11892
intro 11893
gen 11894
mp 11615 1606 11895
intro 11896
dne 11897
mp 11698 1606 11898
intro 11899
gen 11900
mp 11618 11683 11901
intro 11902
dne 11903
mp 11611 1606 11904
intro 11905
gen 11906
mp 11529 11596 11907
intro 11908
dne 11909
intro 11910
intro 11911
gen 11912
mp 11544 11592 11913
mp 11532 11536 11914
intro 11915
intro 11916
gen 11917
gen 11918
mp 515 11525 11919
intro 11920
s 148
* 17 11922
+ 11923 5
* 112 11924
s 11925
= 11926 1
* 17 17
* 5 11928
* 1 11929
+ 1364 3019
+ 11930 11931
+ 51 11932
s 421
* 11934 11922
= 1 11935
= 11935 1
+ 51 3019
+ 51 1364
* 11938 11939
+ 51 3252
+ 51 3939
* 11941 11942
= 11943 1
+ 11930 3019
+ 11939 11945
* 5 10606
+ 11947 3252
+ 11942 11948
= 11949 1
+ 1364 11945
+ 51 11951
+ 3939 11948
+ 51 11953
= 11954 304
+ 11947 1
+ 3939 11956
+ 3939 1
+ 11947 11958
= 11957 11959
+ 3918 8
+ 3918 1
+ 5 11962
= 11961 11963
all 11964
spec 34 1364 1606
spec 11965 11930 11966
spec 11960 3019 11967
refl 11952
law 11969
subst 11955 11951 11932 11968 11970
+ 11942 1
+ 51 11958
= 11972 11973
+ 10159 1
= 11975 11431
all 11976
spec 23 51 1606
spec 11977 1364 11978
spec 11974 11945 11979
subst 11950 11952 11933 11971 11980
* 51 11939
* 3019 11939
+ 11982 11983
* 51 11942
* 3252 11942
+ 11985 11986
= 11987 1
+ 11939 11983
+ 11942 11986
= 11990 11972
= 11986 1
+ 3019 11930
+ 3252 1
+ 1 3252
= 11994 11995
spec 15 3019 1606
spec 11996 11930 11997
* 3019 1364
+ 10907 11999
* 3252 51
* 3252 3939
+ 12001 12002
= 12003 1
+ 3019 11999
+ 3252 12002
= 12006 11994
= 12002 1
* 1 11928
* 5 12009
* 5 10605
* 17 12011
= 12012 1
* 64 11928
spec 10916 11928 10917
* 59 11928
* 69 10605
* 1 10605
= 12017 12018
= 70 1364
spec 66 5 1606
spec 12020 1 12021
refl 12016
law 12023
subst 12019 59 64 12022 12024
= 1 12017
spec 3947 1 3948
spec 84 11928 12027
subst 12026 12016 12010 12028 12024
subst 12013 12016 12014 12025 12029
subst 12013 12014 11930 12015 12030
* 17 1364
* 5 12032
* 112 3939
* 17 12034
= 12035 70
= 12034 1
* 1364 17
* 3939 1
* 5 326
= 12039 12040
spec 85 17 4786
spec 12041 17 12042
* 70 17
* 148 112
= 12045 1043
= 326 1043
spec 66 17 1606
spec 12047 1 12048
refl 12044
law 12050
subst 12046 70 1364 12049 12051
= 1 12045
spec 10846 1 10847
spec 3946 17 12054
subst 12053 12044 12032 12055 12051
subst 12037 12044 12038 12052 12056
subst 12037 12038 12009 12043 12057
refl 12033
law 12059
subst 12036 12032 12009 12058 12060
* 17 326
= 10934 12062
spec 3947 17 3948
spec 12063 1364 12064
subst 12008 12033 12010 12061 12065
subst 12008 12010 11930 12031 12066
refl 12005
law 12068
subst 12007 11999 11930 12067 12069
+ 1 12002
= 12003 12071
spec 53 3019 1606
refl 12000
law 12074
subst 12072 10907 3019 12073 12075
subst 12004 12005 11993 12070 12076
* 3252 304
+ 12001 10934
= 12078 12079
* 3927 8
+ 3930 10843
= 12081 12082
all 12083
spec 74 3019 1606
spec 12084 51 12085
spec 12080 1364 12086
subst 11992 12000 11993 12077 12087
subst 11992 11993 11945 11998 12088
refl 11989
law 12090
subst 11991 11983 11945 12089 12091
+ 1 11986
= 11987 12093
= 11985 1
* 51 51
* 51 1364
+ 12096 12097
* 51 3939
+ 12096 12099
= 12100 1
+ 51 12097
+ 51 12099
= 12103 304
spec 56 1364 1606
refl 12102
law 12106
subst 12104 12097 1364 12105 12107
+ 1 12099
= 12100 12109
spec 56 51 1606
refl 12098
law 12112
subst 12110 12096 51 12111 12113
subst 12101 12102 11939 12108 12114
* 51 304
+ 12096 55
= 12116 12117
spec 11400 51 11401
spec 12118 1364 12119
subst 12095 12098 11939 12115 12120
refl 11984
law 12122
subst 12094 11982 11939 12121 12123
subst 11988 11989 11946 12092 12124
* 11941 1
+ 55 10934
= 12126 12127
spec 10163 3019 10164
spec 12128 11939 12129
subst 11944 11984 11946 12125 12130
subst 11944 11946 11933 11981 12131
* 11938 474
* 11941 11922
= 12134 12126
= 11922 1
+ 1364 51
+ 1 3939
= 11958 12138
spec 15 1364 1606
spec 12139 51 12140
s 1364
+ 3939 51
= 1 12143
= 12143 1
+ 1364 0
s 12146
+ 3939 0
s 12148
= 12149 193
add0 1364
law 12151
refl 12147
law 12153
subst 12150 12146 1364 12152 12154
addS 1364 0
law 12156
subst 12145 12147 12142 12155 12157
refl 12137
law 12159
subst 12144 12137 12142 12158 12160
= 11922 193
refl 474
law 12163
subst 12162 70 1364 12049 12164
subst 12136 12142 12137 12161 12165
subst 12136 12137 11939 12141 12166
refl 12133
law 12168
subst 12135 474 11939 12167 12169
* 1 11922
= 11935 12171
= 11934 1
+ 3019 51
spec 11996 51 11997
s 3019
+ 3252 51
= 1 12177
= 12177 1
+ 3019 0
s 12180
+ 3252 0
s 12182
= 12183 193
add0 3019
law 12185
refl 12181
law 12187
subst 12184 12180 3019 12186 12188
addS 3019 0
law 12190
subst 12179 12181 12176 12189 12191
refl 12174
law 12193
subst 12178 12174 12176 12192 12194
= 11934 193
spec 12047 5 12048
refl 479
law 12198
subst 12196 69 3019 12197 12199
subst 12173 12176 12174 12195 12200
subst 12173 12174 11938 12175 12201
refl 480
law 12203
subst 12172 479 11938 12202 12204
subst 11937 12133 11940 12170 12205
subst 11937 11940 11933 12132 12206
subst 11936 480 11933 12207 12204
+ 11932 51
+ 3939 3252
+ 11947 12210
+ 12211 51
= 12212 1
+ 51 11931
+ 11930 12214
+ 11947 304
+ 51 11956
= 12216 12217
* 17 10627
+ 12219 8
+ 12219 1
+ 5 12221
= 12220 12222
all 12223
spec 34 11930 1606
spec 12224 51 12225
spec 12218 11931 12226
+ 11931 51
+ 11930 12228
+ 12210 51
+ 11947 12230
= 12231 11956
= 12230 1
+ 1364 11938
+ 3939 304
= 12235 11973
spec 11965 51 11966
spec 12236 3019 12237
+ 1364 12174
+ 3939 12177
= 12240 11958
refl 12239
law 12242
subst 12241 12174 11938 12175 12243
+ 12210 1
+ 3939 11994
= 12245 12246
+ 3918 5
+ 12248 1
= 12249 11961
all 12250
spec 23 1364 1606
spec 12251 3019 12252
spec 12247 51 12253
subst 12233 12239 12234 12244 12254
subst 12233 12234 12214 12238 12255
refl 12229
law 12257
subst 12232 12228 12214 12256 12258
+ 12211 1
+ 11947 12245
= 12260 12261
+ 12219 5
+ 12263 1
= 12264 12220
all 12265
spec 23 11930 1606
spec 12266 11931 12267
spec 12262 51 12268
subst 12213 12229 12215 12259 12269
subst 12213 12215 11933 12227 12270
s 11932
= 1 12212
+ 11932 0
s 12274
+ 12211 0
s 12276
= 12277 193
add0 11932
law 12279
refl 12275
law 12281
subst 12278 12274 11932 12280 12282
addS 11932 0
law 12284
subst 12213 12275 12272 12283 12285
refl 12209
law 12287
subst 12273 12209 12272 12286 12288
= 11926 193
= 11925 1
* 1 3019
+ 12292 5
+ 1 12293
* 17 12294
* 5 3252
+ 12296 17
+ 5 12297
* 112 12298
= 12299 1
* 17 12293
+ 70 12301
* 112 12297
+ 148 12303
= 12304 1
+ 1364 12301
+ 3939 12303
= 12307 11958
= 12303 1
* 17 12292
+ 12310 69
* 112 12296
+ 12312 421
= 12313 1
+ 11930 69
+ 11947 421
= 12316 11956
refl 12315
law 12318
subst 12317 69 3019 12197 12319
+ 1 421
= 12313 12321
= 12312 1
* 17 3019
* 1 12324
* 5 11296
= 12326 59
= 11296 1
* 3019 17
spec 12063 17 12064
* 69 17
= 11302 1043
refl 12331
law 12333
subst 12332 69 3019 12197 12334
= 1 11302
* 112 70
= 1220 12337
spec 10846 5 10847
spec 12338 17 12339
subst 12336 12331 12324 12340 12334
subst 12328 12331 12329 12335 12341
subst 12328 12329 11929 12330 12342
refl 12325
law 12344
subst 12327 12324 11929 12343 12345
* 1364 3019
spec 12041 3019 12042
* 70 3019
* 148 3252
= 12350 10604
refl 12349
law 12352
subst 12351 70 1364 12049 12353
= 1 12350
spec 3946 3019 12054
subst 12355 12349 12310 12356 12353
subst 12323 12349 12347 12354 12357
subst 12323 12347 12325 12348 12358
subst 12323 12325 11930 12346 12359
refl 12311
law 12361
subst 12322 12310 11930 12360 12362
subst 12314 12315 11945 12320 12363
+ 12296 1
* 112 12365
+ 12312 326
= 12366 12367
spec 10816 12292 10817
spec 12368 5 12369
subst 12309 12311 11945 12364 12370
refl 12306
law 12372
subst 12308 12301 11945 12371 12373
+ 1 12303
= 12304 12375
refl 12302
law 12377
subst 12376 70 1364 12049 12378
subst 12305 12306 11951 12374 12379
spec 10816 1 10817
spec 10011 12293 12381
subst 12300 12302 11951 12380 12382
subst 12300 11951 11932 11968 12383
= 11925 326
= 11924 1
+ 12293 1
+ 12297 5
= 12388 1
+ 12292 13
+ 12296 8
+ 5 12365
= 12391 12392
* 17 3927
+ 12394 8
+ 12394 1
+ 5 12396
= 12395 12397
all 12398
spec 34 12292 1606
spec 12399 1 12400
spec 12393 5 12401
+ 12292 8
+ 12296 18
= 12404 12365
refl 12403
law 12406
subst 12405 8 13 10201 12407
+ 12297 1
+ 12296 25
= 12409 12410
+ 12394 5
+ 12412 1
= 12413 12395
all 12414
spec 23 12292 1606
spec 12415 5 12416
spec 12411 1 12417
subst 12389 12403 12390 12408 12418
subst 12389 12390 12294 12402 12419
= 11924 13
= 11923 1
* 5 11939
* 17 11942
= 12424 1
+ 5 12292
spec 9334 12292 9335
* 5 1364
+ 9995 12428
* 17 3939
+ 9998 12430
= 12431 1
+ 5 12428
+ 17 12430
= 12434 25
= 12430 1
* 64 17
spec 10916 17 10917
* 59 17
* 69 112
= 12440 1043
refl 12439
law 12442
subst 12441 59 64 12022 12443
= 1 12440
spec 84 17 12027
subst 12445 12439 12428 12446 12443
subst 12436 12439 12437 12444 12447
subst 12436 12437 12292 12438 12448
refl 12433
law 12450
subst 12435 12428 12292 12449 12451
+ 1 12430
= 12431 12453
refl 12429
law 12455
subst 12454 9995 5 4570 12456
subst 12432 12433 12426 12452 12457
spec 10027 1364 10028
subst 12425 12429 12426 12458 12459
subst 12425 12426 12293 12427 12460
= 11923 70
refl 475
law 12463
subst 12462 474 11939 12167 12464
subst 12422 12423 12293 12461 12465
refl 476
law 12467
subst 12421 475 12293 12466 12468
subst 12386 12387 12294 12420 12469
refl 477
law 12471
subst 12385 476 12294 12470 12472
subst 12291 12295 11932 12384 12473
refl 478
law 12475
subst 12290 477 11932 12474 12476
subst 11927 12272 12209 12289 12477
subst 11927 12209 11933 12271 12478
subst 11927 11933 480 12208 12479
gen 12480
gen 12481
gen 12482
mp 484 11921 12483
intro 12484
* 6615 5
* 7239 1
s 12487
= 12486 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
= 58 267
imp 12496 89
all 12497
spec 8033 193 1606
spec 308 1 1606
mp 308 12499 12500
= 113 127
imp 12502 89
all 12503
imp 12504 89
imp 707 186
imp 7884 12506
spec 11577 17 11578
spec 12507 112 12508
+ 193 5
= 12510 17
spec 493 5 1606
+ 6 17
= 12513 1
+ 51 13
+ 168 5
= 1 12516
= 12516 1
+ 4847 5
= 12519 1
+ 51 18
= 12521 304
refl 11431
law 12523
subst 12522 8 13 10201 12524
+ 4847 1
+ 51 25
= 12526 12527
spec 11977 5 11978
spec 12528 1 12529
subst 12520 11431 12515 12525 12530
= 12516 13
= 168 1
+ 5 51
spec 9334 51 9335
= 1 4875
= 4875 1
+ 5 0
s 12538
= 4883 193
add0 5
law 12541
refl 12539
law 12543
subst 12540 12538 5 12542 12544
addS 5 0
law 12546
subst 12537 12539 6 12545 12547
refl 12534
law 12549
subst 12536 12534 6 12548 12550
subst 12533 12534 10159 12535 12551
refl 7
law 12553
subst 12532 6 10159 12552 12554
subst 12518 11975 12515 12531 12555
subst 12517 7 12515 12556 12554
+ 304 5
spec 11977 1 11978
spec 11976 5 12559
= 12513 42
= 6 1
+ 1 51
spec 15 1 1606
spec 14 51 12564
= 1 12534
= 12534 1
+ 1 0
s 12568
= 12539 193
add0 1
law 12571
refl 12569
law 12573
subst 12570 12568 1 12572 12574
addS 1 0
law 12576
subst 12567 12569 193 12575 12577
refl 12563
law 12579
subst 12566 12563 193 12578 12580
subst 12562 12563 304 12565 12581
refl 12510
law 12583
subst 12561 193 304 12582 12584
subst 12514 12558 12515 12560 12585
subst 12514 12515 7 12557 12586
subst 12514 7 17 1606 12587
mp 12511 12512 12588
intro 12589
mp 495 12509 12590
mp 12505 12591 1606
mp 9356 12501 12592
* 8183 5
s 11844
= 12594 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
* 6615 1
* 6614 6614
* 6614 12604
s 12605
= 12603 12606
imp 12607 89
all 12608
= 304 6614
imp 12610 89
all 12611
imp 12612 89
spec 419 452 1606
= 304 640
imp 12615 89
all 12616
imp 12617 89
imp 317 12618
imp 9518 12619
spec 324 168 1606
spec 12620 267 12621
mp 9514 12622 9549
mp 8080 12623 1606
mp 12613 12614 12624
* 635 762
s 12626
* 12627 5
s 11829
= 12628 12629
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
* 633 17
* 633 8182
* 12637 12638
+ 12639 5
* 8183 12640
= 12641 12595
imp 12642 89
all 12643
imp 12644 89
* 371 6614
* 4152 12646
+ 12647 1
spec 12634 12648 1606
* 6615 12648
* 7239 12647
s 12651
= 12650 12652
spec 12643 12647 1606
= 12641 1
* 6615 12647
+ 12656 12603
* 8183 12639
+ 12658 12594
= 12659 1
+ 12656 12606
* 8182 8182
* 8182 12662
s 12663
+ 12658 12664
= 12665 1
* 585 12647
s 12667
+ 12656 12668
* 7177 12639
s 12670
+ 12658 12671
= 12672 1
+ 6615 585
* 12674 12647
s 12675
+ 8183 7177
* 12677 12639
s 12678
* 1 12639
s 12680
= 12679 12681
= 1 7268
= 7268 1
+ 371 168
* 12685 584
s 12686
+ 633 371
* 12688 591
s 12689
= 12690 1
+ 6614 585
s 12692
= 1 12677
+ 8183 1
+ 8182 1
s 12696
= 12695 12697
spec 11 6614 1606
spec 12698 585 12699
refl 12674
law 12701
subst 12694 12674 12693 12700 12702
= 12690 193
* 12688 1
+ 643 376
= 12705 12706
+ 635 5
* 12708 1
+ 8784 59
= 12709 12710
all 12711
spec 80 371 1606
spec 12712 168 12713
spec 12707 584 12714
refl 12687
law 12716
subst 12704 12686 12692 12715 12717
subst 12691 12693 12674 12703 12718
s 4679
= 7268 12720
+ 371 17
s 12722
= 1 12688
addS 371 17
law 12725
refl 12685
law 12727
subst 12724 12685 12723 12726 12728
= 635 193
+ 633 112
= 1 12731
refl 12722
law 12733
subst 12732 12722 127 1606 12734
refl 633
law 12736
subst 12730 127 12722 12735 12737
subst 10170 12723 12685 12729 12738
refl 7239
law 12740
subst 12721 633 12685 12739 12741
subst 12684 12687 12674 12719 12742
subst 12683 7239 12674 12743 12741
refl 12676
law 12745
subst 12682 12674 7239 12744 12746
+ 12656 12667
s 12748
+ 12658 12670
s 12750
= 12751 193
= 1 12678
* 12677 1
* 8183 1
* 7177 1
+ 12755 12756
= 12754 12757
+ 12627 5
* 12759 1
* 12627 1
+ 12761 59
= 12760 12762
all 12763
spec 80 6615 1606
spec 12764 585 12765
spec 12758 12647 12766
refl 12675
law 12768
subst 12753 12675 12748 12767 12769
refl 12749
law 12771
subst 12752 12748 12675 12770 12772
addS 12656 12667
law 12774
subst 12673 12749 12676 12773 12775
subst 12673 12676 12652 12747 12776
+ 12658 193
= 12665 12778
= 1 12670
= 12670 1
* 168 4152
* 584 12646
* 12782 12783
* 591 12638
* 1 12785
= 12786 12663
* 371 12637
= 1 12788
= 12788 1
* 168 5
* 371 12791
* 371 17
* 633 12793
= 12794 643
refl 12792
law 12796
subst 12795 12791 584 1606 12797
+ 12296 3939
+ 3019 12799
+ 5 12800
= 1 12794
= 12794 1
+ 5 3019
* 4849 12804
* 4905 10608
= 12806 1
+ 12804 12799
+ 10608 1
+ 17 11994
= 12809 12810
spec 9902 3019 9903
spec 12811 12799 12812
* 51 12804
* 112 12804
+ 12814 12815
* 51 10608
* 127 10608
+ 12817 12818
= 12819 1
+ 12804 12815
+ 10608 12818
= 12822 12809
= 12818 1
+ 3939 12296
+ 1 3918
= 11962 12826
spec 15 3939 1606
spec 12827 12296 12828
* 112 3019
+ 148 12830
* 127 3252
+ 146 12832
= 12833 1
+ 3939 12830
+ 3918 12832
= 12836 11962
= 12832 1
* 5 421
* 17 3916
= 12840 70
refl 12839
law 12842
subst 12841 421 3252 11003 12843
* 3939 17
spec 3943 17 3949
* 148 17
* 146 112
= 12848 1043
refl 12847
law 12850
subst 12849 148 3939 3955 12851
= 1 12848
spec 3961 17 3968
subst 12853 12847 12830 12854 12851
subst 12838 12847 12845 12852 12855
subst 12838 12845 12839 12846 12856
subst 12838 12839 12296 12844 12857
refl 12835
law 12859
subst 12837 12830 12296 12858 12860
+ 1 12832
= 12833 12862
refl 12831
law 12864
subst 12863 148 3939 3955 12865
subst 12834 12835 12825 12861 12866
* 127 25
+ 146 1413
= 12868 12869
* 267 8
+ 3962 1268
= 12871 12872
all 12873
spec 74 112 1606
spec 12874 5 12875
spec 12870 3019 12876
subst 12824 12831 12825 12867 12877
subst 12824 12825 12799 12829 12878
refl 12821
law 12880
subst 12823 12815 12799 12879 12881
+ 1 12818
= 12819 12883
= 12817 1
* 51 3019
+ 233 12886
+ 2058 11375
= 12888 1
+ 5 12886
+ 17 11375
= 12891 25
spec 56 3019 1606
refl 12890
law 12894
subst 12892 12886 3019 12893 12895
+ 1 11375
= 12888 12897
refl 12887
law 12899
subst 12898 233 5 11389 12900
subst 12889 12890 12804 12896 12901
spec 11396 3019 11402
subst 12885 12887 12804 12902 12903
refl 12816
law 12905
subst 12884 12814 12804 12904 12906
subst 12820 12821 12808 12882 12907
spec 11496 12804 11497
subst 12807 12816 12808 12908 12909
subst 12807 12808 12801 12813 12910
* 4849 12791
* 4905 12793
= 12913 11494
= 12793 1
* 4847 5
* 4849 17
= 12917 1
+ 233 69
+ 2058 421
= 12920 1
+ 5 69
+ 17 421
= 12923 25
refl 12922
law 12925
subst 12924 69 3019 12197 12926
= 12920 12321
refl 12919
law 12929
subst 12928 233 5 11389 12930
subst 12921 12922 12804 12927 12931
= 11476 11479
spec 10163 17 10164
spec 12933 5 12934
subst 12918 12919 12804 12932 12935
= 12793 1364
refl 12791
law 12938
subst 12937 168 4847 4895 12939
subst 12915 12916 12804 12936 12940
refl 12912
law 12942
subst 12914 12791 12804 12941 12943
* 1 12793
= 12794 12945
subst 12946 371 4849 10977 12797
subst 12803 12912 12805 12944 12947
subst 12803 12805 12801 12911 12948
subst 12802 12792 12801 12949 12797
+ 5 3939
* 4847 12951
+ 17 3918
* 4849 12953
= 12954 1
+ 3019 12296
+ 12951 12956
+ 3252 12394
+ 12953 12958
= 12959 1
+ 3939 12956
+ 5 12961
+ 3918 12958
+ 17 12963
= 12964 25
= 12963 1
+ 3019 12825
+ 3918 12394
+ 3252 12968
= 12969 11994
refl 12967
law 12971
subst 12970 12825 12799 12829 12972
+ 3918 11994
+ 3252 11962
= 12974 12975
+ 869 8
+ 869 1
+ 5 12978
= 12977 12979
all 12980
spec 34 3939 1606
spec 12981 3019 12982
spec 12976 12296 12983
subst 12966 12967 12800 12973 12984
refl 12962
law 12986
subst 12965 12961 12800 12985 12987
+ 12953 1
+ 17 11962
= 12989 12990
spec 9902 3939 9903
spec 12991 12956 12992
subst 12960 12962 12801 12988 12993
* 51 12951
* 17 12951
+ 12995 12996
* 51 12953
* 112 12953
+ 12998 12999
= 13000 1
+ 12951 12996
+ 12953 12999
= 13003 12989
= 12999 1
+ 69 12430
* 112 3918
+ 421 13007
= 13008 1
+ 3019 12430
+ 3252 13007
= 13011 11994
= 13007 1
* 3019 112
spec 12063 112 12064
* 421 127
= 13016 2675
refl 12440
law 13018
subst 13017 69 3019 12197 13019
= 1 13016
spec 12338 112 12339
subst 13021 12440 12430 13022 13019
subst 13013 12440 13014 13020 13023
subst 13013 13014 12296 13015 13024
refl 13010
law 13026
subst 13012 12430 12296 13025 13027
+ 1 13007
= 13008 13029
refl 13006
law 13031
subst 13030 69 3019 12197 13032
subst 13009 13010 12956 13028 13033
* 112 25
+ 421 326
= 13035 13036
spec 10816 5 10817
spec 13037 3939 13038
subst 13005 13006 12956 13034 13039
refl 13002
law 13041
subst 13004 12996 12956 13040 13042
+ 1 12999
= 13000 13044
= 12998 1
+ 233 12099
* 51 3918
+ 2058 13048
= 13049 1
+ 5 12099
+ 17 13048
= 13052 25
spec 56 3939 1606
refl 13051
law 13055
subst 13053 12099 3939 13054 13056
+ 1 13048
= 13049 13058
refl 13047
law 13060
subst 13059 233 5 11389 13061
subst 13050 13051 12951 13057 13062
spec 11396 3939 11402
subst 13046 13047 12951 13063 13064
refl 12997
law 13066
subst 13045 12995 12951 13065 13067
subst 13001 13002 12957 13043 13068
spec 12933 12951 12934
subst 12955 12997 12957 13069 13070
subst 12955 12957 12801 12994 13071
* 4847 4152
* 4849 12637
= 13074 11476
= 12637 1
* 4849 5
* 4905 17
= 13078 1
+ 233 148
+ 2058 146
= 13081 1
+ 5 148
+ 17 146
= 13084 25
refl 13083
law 13086
subst 13085 148 3939 3955 13087
+ 1 146
= 13081 13089
refl 13080
law 13091
subst 13090 233 5 11389 13092
subst 13082 13083 12951 13088 13093
spec 11496 5 11497
subst 13079 13080 12951 13094 13095
= 12637 1364
refl 4152
law 13098
subst 13097 371 4849 10977 13099
subst 13076 13077 12951 13096 13100
refl 13073
law 13102
subst 13075 4152 12951 13101 13103
* 1 12637
= 12788 13105
refl 12782
law 13107
subst 13106 168 4847 4895 13108
subst 12790 13073 12952 13104 13109
subst 12790 12952 12801 13072 13110
subst 12790 12801 12792 12950 13111
subst 12790 12792 6614 12798 13112
subst 12789 12782 6614 13113 13108
* 8182 1
= 13115 12663
= 1 12785
= 12785 1
* 584 371
* 13119 6614
* 591 633
* 13121 8182
* 1 8182
= 13122 13123
= 1754 4679
spec 66 584 1606
spec 13125 371 13126
refl 13120
law 13128
subst 13124 13119 6614 13127 13129
= 1 13122
* 13121 1
* 591 643
= 13132 13133
* 762 5
* 13135 1
* 762 59
= 13136 13137
all 13138
spec 86 584 1606
spec 13139 371 13140
spec 13134 6614 13141
subst 13131 13120 12783 13142 13129
subst 13118 13120 12604 13130 13143
refl 12783
law 13145
subst 13117 12783 12604 13144 13146
refl 12605
law 13148
subst 13116 12604 12783 13147 13149
subst 12787 6614 12782 13114 13150
* 12637 1
* 7177 13152
* 12788 1754
= 13153 13154
* 7223 59
* 640 1866
= 13156 13157
all 13158
* 5540 59
* 1016 70
= 13160 13161
all 13162
all 13163
spec 427 168 1606
spec 13164 584 13165
spec 13159 4152 13166
spec 13155 12646 13167
subst 12781 12784 12605 13151 13168
refl 12667
law 13170
subst 12780 12667 12605 13169 13171
refl 12661
law 13173
subst 12779 12605 12667 13172 13174
subst 12666 12669 12652 12777 13175
+ 12658 1
= 12659 13177
refl 12657
law 13179
subst 13178 12603 12606 1606 13180
subst 12660 12661 12652 13176 13181
+ 12639 1
* 8183 13183
+ 12658 12755
= 13184 13185
* 12627 8
+ 12628 12761
= 13187 13188
all 13189
spec 74 6615 1606
spec 13190 12647 13191
spec 13186 1 13192
subst 12655 12657 12652 13182 13193
mp 12653 12654 13194
intro 13195
mp 12645 12649 13196
intro 13197
mp 12636 1606 13198
intro 13199
gen 13200
mp 12609 12625 13201
intro 13202
dne 13203
mp 12602 1606 13204
intro 13205
gen 13206
mp 12498 12593 13207
intro 13208
dne 13209
mp 12495 1606 13210
intro 13211
gen 13212
mp 450 1606 13213
intro 13214
dne 13215
intro 13216
intro 13217
intro 13218
intro 13219
gen 13220
gen 13221
gen 13222
gen 13223
mp 473 12485 13224
intro 13225
* 3916 69
= 13227 1
* 112 83
* 112 69
* 127 13230
= 13231 1
* 112 10915
* 146 148
= 1 13234
spec 3961 70 3968
refl 423
law 13237
subst 13235 423 13233 13236 13238
= 13231 1413
= 13230 1
* 17 148
= 1 13242
= 13242 1
= 13242 70
refl 10915
law 13246
subst 13245 70 1364 12049 13247
subst 13244 12428 12292 12449 13248
subst 13243 10915 12292 13249 13247
* 17 64
= 12830 1
* 1 69
= 12839 59
refl 13253
law 13255
subst 13254 69 3019 12197 13256
* 1364 5
spec 12041 5 12042
* 70 5
= 12847 1364
refl 13260
law 13262
subst 13261 70 1364 12049 13263
= 1 12847
spec 3946 5 12054
subst 13265 13260 13251 13266 13263
subst 13252 13260 13258 13264 13267
subst 13252 13258 13253 13259 13268
subst 13252 13253 12292 13257 13269
= 13230 326
refl 83
law 13272
subst 13271 59 64 12022 13273
subst 13241 13251 12292 13270 13274
subst 13241 12292 10915 13250 13275
refl 13229
law 13277
subst 13240 83 10915 13276 13278
subst 13232 13233 423 13239 13279
spec 11311 59 11312
subst 13228 13229 423 13280 13281
gen 13282
gen 13283
gen 13284
gen 13285
mp 428 13226 13286
intro 13287
spec 410 1 1606
mp 317 13289 1606
* 168 1
* 17 11928
s 13292
= 13291 13293
imp 13294 89
all 13295
imp 13296 89
s 59
* 6 13298
= 13299 414
spec 13295 13298 1606
s 64
* 193 13302
* 1 1
* 1 13304
s 13305
= 13303 13306
subst 2553 5 193 1606 2636
* 6 5
s 13309
* 6856 13310
= 13311 1
+ 13304 13305
+ 13304 13313
+ 13304 13314
+ 1 13315
+ 1 13316
+ 1 13317
+ 51 13318
+ 51 13319
* 193 193
* 193 13321
s 13322
* 6 6
* 6 13324
s 13325
= 1 13326
= 13326 1
+ 13319 51
+ 412 413
+ 412 13330
+ 412 13331
+ 5 13332
+ 5 13333
+ 5 13334
+ 51 13335
+ 13336 51
= 13337 1
+ 13318 51
+ 51 13339
+ 13335 51
+ 51 13341
= 13342 304
= 13341 1
+ 51 13317
+ 1 13345
spec 11432 13317 11434
+ 13317 51
+ 1 13348
+ 13334 51
+ 5 13350
= 13351 8
= 13350 1
+ 51 13316
+ 1 13354
spec 11432 13316 11434
+ 13316 51
+ 1 13357
+ 13333 51
+ 5 13359
= 13360 8
= 13359 1
+ 51 13315
+ 1 13363
spec 11432 13315 11434
+ 13315 51
+ 1 13366
+ 13332 51
+ 5 13368
= 13369 8
= 13368 1
+ 51 13314
+ 13304 13372
+ 412 304
+ 412 1
+ 51 13375
= 13374 13376
+ 11928 8
+ 11928 1
+ 5 13379
= 13378 13380
all 13381
spec 34 13304 1606
spec 13382 51 13383
spec 13377 13314 13384
+ 13314 51
+ 13304 13386
+ 13331 51
+ 412 13388
= 13389 13375
= 13388 1
+ 51 13313
+ 13304 13392
spec 13377 13313 13384
+ 13313 51
+ 13304 13395
+ 13330 51
+ 412 13397
= 13398 13375
= 13397 1
+ 51 13305
+ 13304 13401
spec 13377 13305 13384
+ 13305 51
+ 13304 13404
+ 413 51
+ 412 13406
= 13407 13375
+ 413 1
+ 1 413
= 13409 13410
spec 15 13305 1606
spec 13411 51 13412
refl 13405
law 13414
subst 13408 13404 13401 13413 13415
+ 13330 1
+ 412 13409
= 13417 13418
+ 11928 5
+ 13420 1
= 13421 13378
all 13422
spec 23 13304 1606
spec 13423 13305 13424
spec 13419 51 13425
subst 13400 13405 13402 13416 13426
subst 13400 13402 13392 13403 13427
refl 13396
law 13429
subst 13399 13395 13392 13428 13430
+ 13331 1
+ 412 13417
= 13432 13433
spec 13423 13313 13424
spec 13434 51 13435
subst 13391 13396 13393 13431 13436
subst 13391 13393 13372 13394 13437
refl 13387
law 13439
subst 13390 13386 13372 13438 13440
+ 13332 1
+ 412 13432
= 13442 13443
spec 13423 13314 13424
spec 13444 51 13445
subst 13371 13387 13373 13441 13446
subst 13371 13373 13363 13385 13447
refl 13367
law 13449
subst 13370 13366 13363 13448 13450
+ 13333 1
+ 5 13442
= 13452 13453
spec 22 13315 9944
spec 13454 51 13455
subst 13362 13367 13364 13451 13456
subst 13362 13364 13354 13365 13457
refl 13358
law 13459
subst 13361 13357 13354 13458 13460
+ 13334 1
+ 5 13452
= 13462 13463
spec 22 13316 9944
spec 13464 51 13465
subst 13353 13358 13355 13461 13466
subst 13353 13355 13345 13356 13467
refl 13349
law 13469
subst 13352 13348 13345 13468 13470
+ 13335 1
+ 5 13462
= 13472 13473
spec 22 13317 9944
spec 13474 51 13475
subst 13344 13349 13346 13471 13476
subst 13344 13346 13319 13347 13477
refl 13340
law 13479
subst 13343 13339 13319 13478 13480
+ 13336 1
+ 51 13472
= 13482 13483
spec 11977 13318 11978
spec 13484 51 13485
subst 13338 13340 13320 13481 13486
s 13319
= 1 13337
+ 13319 0
s 13490
+ 13336 0
s 13492
= 13493 193
add0 13319
law 13495
refl 13491
law 13497
subst 13494 13490 13319 13496 13498
addS 13319 0
law 13500
subst 13338 13491 13488 13499 13501
refl 13329
law 13503
subst 13489 13329 13488 13502 13504
= 13326 193
= 13325 1
+ 1 13304
+ 1 13508
+ 51 13509
* 304 13510
+ 5 412
+ 5 13512
+ 51 13513
* 10159 13514
= 13515 1
+ 1 13314
+ 13510 13517
+ 5 13331
+ 13514 13519
= 13520 1
+ 13509 13517
+ 51 13522
+ 13513 13519
+ 51 13524
= 13525 304
= 13524 1
+ 13508 13517
+ 1 13528
+ 13512 13519
+ 5 13530
= 13531 8
= 13530 1
+ 13304 13517
+ 1 13534
+ 412 13519
+ 5 13536
= 13537 8
+ 412 8
+ 5 13375
= 13539 13540
spec 13382 1 13383
spec 13541 13314 13542
refl 13535
law 13544
subst 13538 13534 13316 13543 13545
+ 13512 1
= 13547 13540
spec 22 13304 9944
spec 13548 13517 13549
subst 13533 13535 13317 13546 13550
refl 13529
law 13552
subst 13532 13528 13317 13551 13553
+ 13513 1
+ 5 13547
= 13555 13556
spec 22 13508 9944
spec 13557 13517 13558
subst 13527 13529 13318 13554 13559
refl 13523
law 13561
subst 13526 13522 13318 13560 13562
+ 13514 1
+ 51 13555
= 13564 13565
spec 11977 13509 11978
spec 13566 13517 13567
subst 13521 13523 13319 13563 13568
* 51 13510
* 1 13510
+ 13570 13571
* 51 13514
* 5 13514
+ 13573 13574
= 13575 1
+ 13510 13571
+ 13514 13574
= 13578 13564
= 13574 1
* 1 13509
+ 52 13581
* 5 13513
+ 9995 13583
= 13584 1
+ 1 13581
+ 5 13583
= 13587 8
= 13583 1
* 1 13508
+ 13304 13590
* 5 13512
+ 412 13592
= 13593 13375
* 5 8
+ 412 59
= 13595 13596
spec 73 1 10048
spec 13597 13304 13598
refl 13591
law 13600
subst 13594 13590 13313 13599 13601
spec 13597 13508 13598
subst 13589 13591 13314 13602 13603
refl 13586
law 13605
subst 13588 13581 13314 13604 13606
+ 1 13583
= 13584 13608
refl 13582
law 13610
subst 13609 52 1 10056 13611
subst 13585 13586 13517 13607 13612
spec 10063 13509 10064
subst 13580 13582 13517 13613 13614
refl 13577
law 13616
subst 13579 13571 13517 13615 13617
+ 1 13574
= 13575 13619
= 13573 1
* 51 13509
+ 12096 13622
* 51 13513
+ 12096 13624
= 13625 1
+ 51 13622
+ 51 13624
= 13628 304
= 13624 1
* 51 13508
+ 55 13631
* 51 13512
+ 233 13633
= 13634 1
+ 1 13631
+ 5 13633
= 13637 8
= 13633 1
* 51 13304
+ 55 13640
* 51 412
+ 233 13642
= 13643 1
+ 1 13640
+ 5 13642
= 13646 8
spec 56 13304 1606
refl 13645
law 13649
subst 13647 13640 13304 13648 13650
+ 1 13642
= 13643 13652
refl 13641
law 13654
subst 13653 55 1 10534 13655
subst 13644 13645 13508 13651 13656
spec 11400 1 11401
spec 11399 13304 13658
subst 13639 13641 13508 13657 13659
refl 13636
law 13661
subst 13638 13631 13508 13660 13662
+ 1 13633
= 13634 13664
refl 13632
law 13666
subst 13665 55 1 10534 13667
subst 13635 13636 13509 13663 13668
spec 11399 13508 13658
subst 13630 13632 13509 13669 13670
refl 13627
law 13672
subst 13629 13622 13509 13671 13673
+ 1 13624
= 13625 13675
refl 13623
law 13677
subst 13676 12096 51 12111 13678
subst 13626 13627 13510 13674 13679
spec 12118 13509 12119
subst 13621 13623 13510 13680 13681
refl 13572
law 13683
subst 13620 13570 13510 13682 13684
subst 13576 13577 13518 13618 13685
spec 10163 1 10164
spec 10162 13510 13687
subst 13516 13572 13518 13686 13688
subst 13516 13518 13319 13569 13689
* 304 13321
* 10159 13324
= 13692 10160
= 13324 1
* 304 304
* 10159 10159
= 13696 1
+ 304 13508
spec 11976 13508 12559
* 1 304
+ 12116 13700
* 51 10159
* 5 10159
+ 13702 13703
= 13704 1
+ 304 13700
+ 10159 13703
= 13707 11975
= 13703 1
+ 52 13304
+ 9995 412
+ 1 412
= 13711 13712
refl 13710
law 13714
subst 13713 52 1 10056 13715
spec 10063 1 10064
subst 13709 13710 13508 13716 13717
refl 13706
law 13719
subst 13708 13700 13508 13718 13720
+ 1 13703
= 13704 13722
= 13702 1
+ 12096 233
= 13725 1
+ 51 55
+ 51 233
= 13728 304
refl 13727
law 13730
subst 13729 55 1 10534 13731
+ 1 233
= 13725 13733
refl 12117
law 13735
subst 13734 12096 51 12111 13736
subst 13726 13727 304 13732 13737
spec 12118 1 12119
subst 13724 12117 304 13738 13739
refl 13701
law 13741
subst 13723 12116 304 13740 13742
subst 13705 13706 13698 13721 13743
spec 10162 304 13687
subst 13697 13701 13698 13744 13745
subst 13697 13698 13510 13699 13746
* 304 193
* 10159 6
= 13749 10160
refl 13748
law 13751
subst 13750 193 304 12582 13752
* 1 6
= 13324 13754
refl 13321
law 13756
subst 13755 193 304 12582 13757
subst 13694 13748 13695 13753 13758
subst 13694 13695 13510 13747 13759
refl 13691
law 13761
subst 13693 13321 13510 13760 13762
* 1 13324
= 13325 13764
refl 13322
law 13766
subst 13765 193 304 12582 13767
subst 13507 13691 13511 13763 13768
subst 13507 13511 13319 13690 13769
refl 13323
law 13771
subst 13506 13322 13319 13770 13772
subst 13328 13488 13329 13505 13773
subst 13328 13329 13320 13487 13774
subst 13327 13323 13320 13775 13772
+ 51 304
+ 51 13508
* 13777 13778
+ 51 10159
+ 51 13512
* 13780 13781
= 13782 1
+ 1 13517
+ 51 13784
+ 13778 13785
+ 5 13519
+ 51 13787
+ 13781 13788
= 13789 1
+ 13508 13785
+ 51 13791
+ 13512 13788
+ 51 13793
= 13794 304
= 13793 1
+ 13304 13785
+ 1 13797
+ 412 13788
+ 5 13799
= 13800 8
= 13799 1
+ 13304 13784
+ 51 13803
+ 412 13787
+ 51 13805
= 13806 304
= 13805 1
spec 13541 13517 13542
subst 13808 13535 13317 13546 13809
refl 13804
law 13811
subst 13807 13803 13317 13810 13812
spec 13377 13784 13384
subst 13802 13804 13345 13813 13814
refl 13798
law 13816
subst 13801 13797 13345 13815 13817
spec 13548 13785 13549
subst 13796 13798 13346 13818 13819
subst 13796 13346 13319 13347 13820
refl 13792
law 13822
subst 13795 13791 13319 13821 13823
+ 13781 1
+ 51 13547
= 13825 13826
spec 11977 13508 11978
spec 13827 13785 13828
subst 13790 13792 13320 13824 13829
* 51 13778
* 304 13778
+ 13831 13832
* 51 13781
* 10159 13781
+ 13834 13835
= 13836 1
+ 13778 13832
+ 13781 13835
= 13839 13825
= 13835 1
+ 1 13313
+ 13778 13842
+ 5 13330
+ 13781 13844
= 13845 1
+ 13508 13842
+ 51 13847
+ 13512 13844
+ 51 13849
= 13850 304
= 13849 1
+ 13304 13842
+ 1 13853
+ 412 13844
+ 5 13855
= 13856 8
spec 13541 13313 13542
refl 13854
law 13859
subst 13857 13853 13517 13858 13860
spec 13548 13842 13549
subst 13852 13854 13784 13861 13862
refl 13848
law 13864
subst 13851 13847 13784 13863 13865
spec 13827 13842 13828
subst 13846 13848 13785 13866 13867
* 1 13778
+ 13831 13869
* 5 13781
+ 13834 13871
= 13872 1
+ 13778 13869
+ 13781 13871
= 13875 13825
= 13871 1
+ 52 13590
+ 9995 13592
= 13879 1
+ 1 13590
+ 5 13592
= 13882 8
refl 13881
law 13884
subst 13883 13590 13313 13599 13885
+ 1 13592
= 13879 13887
refl 13878
law 13889
subst 13888 52 1 10056 13890
subst 13880 13881 13842 13886 13891
spec 10063 13508 10064
subst 13877 13878 13842 13892 13893
refl 13874
law 13895
subst 13876 13869 13842 13894 13896
+ 1 13871
= 13872 13898
= 13834 1
+ 12096 13631
+ 12096 13633
= 13902 1
+ 51 13631
+ 51 13633
= 13905 304
refl 13904
law 13907
subst 13906 13631 13508 13660 13908
= 13902 13664
refl 13901
law 13911
subst 13910 12096 51 12111 13912
subst 13903 13904 13778 13909 13913
spec 12118 13508 12119
subst 13900 13901 13778 13914 13915
refl 13870
law 13917
subst 13899 13831 13778 13916 13918
subst 13873 13874 13843 13897 13919
spec 10162 13778 13687
subst 13841 13870 13843 13920 13921
subst 13841 13843 13785 13868 13922
refl 13838
law 13924
subst 13840 13832 13785 13923 13925
+ 1 13835
= 13836 13927
refl 13833
law 13929
subst 13928 13831 13778 13916 13930
subst 13837 13838 13786 13926 13931
* 13780 1
+ 55 10160
= 13933 13934
spec 10163 304 10164
spec 13935 13778 13936
subst 13783 13833 13786 13932 13937
subst 13783 13786 13320 13830 13938
* 193 1
s 13940
* 13777 13941
* 13780 13310
= 13943 13933
= 13310 1
+ 13508 51
+ 13512 51
= 13947 1
+ 51 13304
+ 1 13949
spec 11432 13304 11434
+ 13304 51
+ 1 13952
+ 412 51
+ 5 13954
= 13955 8
= 13375 13712
spec 15 13304 1606
spec 13957 51 13958
refl 13953
law 13960
subst 13956 13952 13949 13959 13961
spec 13548 51 13549
subst 13948 13953 13950 13962 13963
subst 13948 13950 13778 13951 13964
s 13508
= 1 13947
+ 13508 0
s 13968
+ 13512 0
s 13970
= 13971 193
add0 13508
law 13973
refl 13969
law 13975
subst 13972 13968 13508 13974 13976
addS 13508 0
law 13978
subst 13948 13969 13966 13977 13979
refl 13946
law 13981
subst 13967 13946 13966 13980 13982
= 13310 193
= 13309 1
* 304 1
* 10159 5
= 13987 1
+ 55 13304
+ 233 412
= 13990 13712
refl 13989
law 13992
subst 13991 55 1 10534 13993
spec 10162 1 13687
subst 13988 13989 13508 13994 13995
= 13309 64
refl 13940
law 13998
subst 13997 193 304 12582 13999
subst 13985 13986 13508 13996 14000
refl 13941
law 14002
subst 13984 13940 13508 14001 14003
subst 13945 13966 13946 13983 14004
subst 13945 13946 13778 13965 14005
refl 13942
law 14007
subst 13944 13941 13778 14006 14008
* 1 13310
= 13311 14010
s 193
= 6856 1
+ 304 51
+ 10159 51
= 14015 1
+ 51 12563
+ 51 12534
= 14018 304
refl 14017
law 14020
subst 14019 12563 304 12565 14021
spec 11976 51 12559
subst 14016 14017 13777 14022 14023
s 304
= 1 14015
+ 304 0
s 14027
+ 10159 0
s 14029
= 14030 193
add0 304
law 14032
refl 14028
law 14034
subst 14031 14027 304 14033 14035
addS 304 0
law 14037
subst 14016 14028 14025 14036 14038
refl 14014
law 14040
subst 14026 14014 14025 14039 14041
= 6856 193
refl 14012
law 14044
subst 14043 193 304 12582 14045
subst 14013 14025 14014 14042 14046
subst 14013 14014 13777 14024 14047
* 14012 13941
refl 14049
law 14050
subst 14011 14012 13777 14048 14051
subst 13312 13942 13779 14009 14052
subst 13312 13779 13320 13939 14053
subst 13312 13320 13323 13776 14054
subst 13307 193 5 13308 14055
mp 13300 13301 14056
intro 14057
mp 13297 1606 14058
intro 14059
gen 14060
mp 196 13290 14061
intro 14062
dne 14063
intro 14064
gen 14065
mp 420 13288 14066
intro 14067
spec 198 1 1606
= 0 1
imp 14070 89
imp 317 14071
spec 189 0 1606
spec 14072 1 14073
mp 317 14074 1606
subst 4562 1 0 1606 4568
mp 14070 14075 14076
intro 14077
mp 192 14069 14078
intro 14079
gen 14080
mp 411 14068 14081
intro 14082
imp 398 89
all 14084
= 8576 17
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 688 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
* 193 5
spec 388 14096 1606
spec 14095 17 14097
imp 696 89
all 14099
imp 14100 89
spec 14099 1 1606
imp 8583 696
* 453 1
+ 14104 5
= 14105 584
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 6339 14110
imp 14111 89
imp 14112 6348
all 14113
= 391 591
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 257 14119
imp 14120 89
= 591 259
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 257 14126
imp 14127 89
imp 14121 14128
all 14129
all 14130
spec 402 112 1606
spec 14131 17 14132
spec 14114 5 14133
spec 14103 1 14134
mp 398 14135 1606
mp 266 14102 14136
intro 14137
mp 14101 1606 14138
intro 14139
gen 14140
mp 14085 14098 14141
intro 14142
dne 14143
gen 14144
gen 14145
gen 14146
mp 409 14083 14147
intro 14148
mp 397 1606 8722
intro 14150
dne 14151
mp 257 1606 14152
mp 395 1606 1606
intro 14154
intro 14155
mp 397 1606 14156
intro 14157
dne 14158
spec 536 1 1606
= 1 8735
subst 14161 391 127 1606 8746
subst 3278 391 259 8747 14162
mp 260 14160 14163
intro 14164
mp 538 1606 14165
intro 14166
gen 14167
mp 394 14159 14168
intro 14169
dne 14170
mp 263 14153 14171
intro 14172
intro 14173
gen 14174
gen 14175
gen 14176
gen 14177
mp 403 14149 14178
intro 14179
= 377 168
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 375 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 387 14190
all 14191
= 7 168
imp 14193 89
all 14194
imp 14195 89
+ 13291 5
= 14197 0
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 14196 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
ind 387
+ 58 0
= 14209 0
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 308 14214
imp 14215 89
spec 14205 0 1606
mp 308 1606 12500
* 193 0
+ 14219 0
= 14220 0
spec 14211 0 1606
* 6 0
+ 14223 0
= 14224 1
mul0 193
law 14226
add0 14219
law 14228
subst 14225 14219 0 14227 14229
mp 14221 14222 14230
intro 14231
mp 14213 14218 14232
intro 14233
mp 14216 14217 14234
intro 14235
mp 14207 14208 14236
+ 643 5
= 14238 371
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 11600 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
mp 381 1606 1606
intro 14249
intro 14250
mp 383 1606 14251
intro 14252
dne 14253
+ 8784 5
= 14255 633
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 11687 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
= 6 371
imp 14266 89
= 6553 633
imp 14268 89
all 14269
imp 14270 89
+ 643 168
= 14272 371
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
spec 14263 6 1606
imp 12533 89
= 6558 5
imp 14282 89
all 14283
imp 14284 89
imp 14281 14285
imp 5736 14286
spec 210 6 1606
spec 14287 371 14288
mp 7905 14289 1606
mp 14267 14290 1606
mp 14271 1606 14291
+ 376 6
= 14293 168
spec 14274 1 1606
+ 640 168
= 14296 1
s 377
s 8768
= 14299 193
refl 14298
law 14301
subst 14300 377 17 1606 14302
addS 376 5
law 14304
subst 14297 14298 168 14303 14305
mp 14294 14295 14306
intro 14307
mp 14276 14292 14308
intro 14309
mp 14279 14280 14310
intro 14311
mp 14265 1606 14312
intro 14313
+ 643 0
= 14315 371
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 9518 14320
imp 14321 89
spec 14263 0 1606
spec 308 112 1606
mp 9518 1606 14324
* 371 193
+ 14326 0
= 14327 168
spec 14317 193 1606
+ 9211 0
= 14330 1
+ 376 371
= 9052 1
+ 64 1
+ 64 168
= 14334 14335
= 1 633
= 1 168
refl 6
law 14339
subst 14338 6 371 1606 14340
refl 371
law 14342
subst 14337 371 6 14341 14343
+ 58 6
refl 14345
law 14346
subst 14336 6 371 14344 14347
subst 14333 14293 168 14306 14348
mulS 371 1
law 14350
add0 14326
law 14352
subst 14331 14326 14332 14351 14353
subst 14331 14332 168 14349 14354
mp 14328 14329 14355
intro 14356
mp 14319 14325 14357
intro 14358
mp 14322 14323 14359
intro 14360
mp 14265 1606 14361
intro 14362
mp 14267 14314 14363
intro 14364
dne 14365
mp 14265 1606 14366
intro 14367
gen 14368
mp 380 14254 14369
intro 14370
dne 14371
intro 14372
mp 383 1606 8942
intro 14374
dne 14375
mp 375 14373 14376
mp 14248 1606 14377
intro 14378
gen 14379
mp 386 1606 14380
intro 14381
dne 14382
intro 14383
gen 14384
mp 14192 14237 14385
gen 14386
mp 389 14180 14387
intro 14388
= 8 371
imp 14390 89
all 14391
imp 14392 89
imp 14393 356
imp 317 14394
all 14395
imp 14396 360
imp 14397 89
imp 14398 89
imp 317 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 368 14404
all 14405
imp 216 89
all 14407
imp 14408 89
imp 14409 356
imp 317 14410
all 14411
imp 14412 200
imp 14413 89
imp 14414 89
imp 317 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
ind 368
= 59 168
imp 14422 89
all 14423
imp 14424 89
imp 14409 14425
imp 317 14426
all 14427
imp 102 89
imp 14428 14429
imp 14430 89
imp 14431 89
imp 308 14432
imp 14433 89
spec 14418 193 1606
= 304 0
imp 14436 89
all 14437
imp 14438 89
spec 181 0 1606
imp 108 317
imp 313 14441
all 14442
spec 125 51 1606
spec 14443 1 14444
spec 14442 0 14445
mp 317 14446 1606
mp 14409 14447 1606
mp 14439 14440 14448
intro 14449
dne 14450
intro 14451
intro 14452
gen 14453
mp 14428 1606 14454
mp 102 14455 8558
intro 14456
mp 14431 14218 14457
intro 14458
mp 14434 14435 14459
intro 14460
mp 14420 14421 14461
= 8 633
imp 14463 89
all 14464
imp 14465 89
imp 14466 356
imp 317 14467
all 14468
imp 707 89
imp 14469 14470
imp 14471 89
imp 14472 89
imp 317 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
* 5 168
= 304 14479
imp 14480 89
all 14481
imp 14482 89
* 17 371
= 59 14484
imp 14485 89
all 14486
imp 14487 89
imp 14393 14488
imp 317 14489
all 14490
= 113 14479
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14491 14496
imp 14497 89
imp 14498 89
imp 14483 14499
imp 14500 89
spec 14476 13754 1606
= 304 168
imp 14503 89
all 14504
imp 14505 89
spec 324 1 1606
spec 323 6 14507
mp 317 14508 1606
spec 308 5 1606
mp 14506 14509 14510
mp 14483 1606 14511
imp 14338 89
= 70 112
imp 14514 89
all 14515
imp 14516 89
= 70 148
imp 14518 89
all 14519
imp 14520 89
imp 14517 14521
spec 337 1 1606
spec 336 5 14523
spec 14522 168 14524
imp 436 488
imp 317 14526
spec 14527 1 1606
mp 317 14528 1606
spec 339 17 11810
spec 209 168 9308
mp 14393 14531 1606
mp 14513 14532 1606
mp 375 14530 14533
mp 352 14529 14534
mp 356 14525 14535
mp 14488 1606 14536
intro 14537
= 64 14479
spec 14486 5 1606
= 1364 14484
subst 4562 1 168 1606 4568
* 1 371
= 376 14543
spec 66 168 1606
spec 14544 5 14545
subst 14541 168 1 14542 14546
mp 14539 14540 14547
intro 14548
mp 14488 1606 14549
intro 14550
mp 14513 14538 14551
intro 14552
dne 14553
intro 14554
intro 14555
gen 14556
mp 14491 1606 14557
= 8 14479
imp 14559 89
all 14560
imp 14561 89
spec 7694 1 7695
spec 9463 13754 14563
mp 121 14564 1606
spec 347 1 1606
spec 346 6 14566
mp 14506 14567 14510
mp 14562 14565 14568
mp 14495 14558 14569
intro 14570
mp 14498 14512 14571
intro 14572
mp 14501 14502 14573
intro 14574
intro 14575
mp 121 1606 1606
intro 14577
intro 14578
mp 361 1606 14579
intro 14580
dne 14581
mp 121 14576 14582
intro 14583
mp 359 1606 1606
intro 14585
intro 14586
mp 361 1606 14587
intro 14588
dne 14589
mp 359 14584 14590
intro 14591
mp 362 1606 1606
intro 14593
intro 14594
mp 364 1606 14595
intro 14596
dne 14597
mp 362 14592 14598
intro 14599
mp 364 1606 7862
intro 14601
dne 14602
mp 317 14600 14603
intro 14604
mp 365 14605 1606
mp 14478 1606 14606
intro 14607
gen 14608
mp 367 1606 14609
intro 14610
dne 14611
intro 14612
gen 14613
mp 14406 14462 14614
gen 14615
mp 370 14389 14616
intro 14617
+ 9998 1
= 14619 69
imp 14620 89
all 14621
imp 14622 89
= 25 9998
imp 14624 89
all 14625
imp 14626 89
= 113 10803
imp 14628 89
all 14629
imp 14630 89
+ 10803 1
= 14632 5
imp 14633 89
all 14634
imp 14635 89
imp 14636 121
imp 14631 14637
spec 9464 9995 9465
spec 14638 59 14639
= 5 9995
spec 9315 9995 9316
= 1 9998
refl 9995
law 14644
subst 14643 9995 5 4570 14645
mp 14641 14642 14646
mp 14627 14640 14647
= 14632 148
imp 14649 89
all 14650
imp 14651 89
imp 317 14652
imp 11622 14653
= 147 3267
imp 14655 89
all 14656
imp 14657 89
imp 108 14658
imp 9510 14659
all 14660
+ 3974 1
= 14662 148
imp 14663 89
all 14664
imp 14665 89
imp 108 14666
imp 2148 14667
all 14668
all 14669
spec 157 5 1606
spec 14670 5 14671
spec 14661 51 14672
spec 14654 1 14673
mp 7897 14674 7899
mp 317 14675 1606
mp 14623 14648 14676
intro 14677
gen 14678
gen 14679
mp 348 14618 14680
intro 14681
+ 4875 1
= 14683 12534
imp 14684 89
all 14685
imp 14686 89
= 4930 18
imp 14688 89
all 14689
imp 14690 89
imp 14691 1314
all 14692
spec 166 5 1606
spec 14693 1 14694
spec 164 51 14695
= 169 12534
imp 14697 89
all 14698
imp 14699 89
= 14683 168
imp 14701 89
all 14702
imp 14703 89
+ 4880 1
= 14705 371
imp 14706 89
all 14707
imp 14708 89
= 14705 5
imp 14710 89
all 14711
imp 14712 89
imp 5736 14713
imp 14709 14714
+ 4917 1
= 14716 17
imp 14717 89
all 14718
imp 14719 89
= 14716 5
imp 14721 89
all 14722
imp 14723 89
imp 108 14724
imp 14720 14725
all 14726
spec 125 12534 1606
spec 14727 6 14728
spec 14715 12563 14729
= 12534 6
imp 12537 14713
spec 110 12534 1606
spec 14732 6 14733
subst 14338 6 10159 12552 14340
subst 12537 10159 6 14735 12535
mp 14731 14734 14736
mp 14704 14730 14737
= 7 12534
imp 14739 89
all 14740
imp 14741 89
= 737 168
imp 14743 89
all 14744
imp 14745 89
imp 186 5736
imp 14746 14747
spec 5749 193 5750
spec 14748 12563 14749
mp 173 14750 1606
= 193 12563
imp 12562 186
spec 110 193 1606
spec 14753 12563 14754
subst 12566 12563 304 12565 12580
subst 12562 304 12563 14756 12582
mp 14752 14755 14757
mp 14742 14751 14758
mp 14700 14738 14759
mp 14687 14696 14760
intro 14761
gen 14762
gen 14763
mp 341 14682 14764
intro 14765
= 1413 421
imp 14767 89
all 14768
imp 14769 89
* 112 64
= 14771 69
spec 14768 64 1606
* 127 3019
= 14774 1
* 326 5
* 3267 17
= 14777 1364
refl 14776
law 14779
subst 14778 326 17 1606 14780
= 1 14777
spec 4797 5 4798
subst 14782 14776 14771 14783 14780
subst 14775 14776 69 14781 14784
mp 14772 14773 14785
intro 14786
mp 14770 1606 14787
intro 14788
gen 14789
mp 329 1606 14790
intro 14791
dne 14792
intro 14793
gen 14794
gen 14795
gen 14796
mp 338 14766 14797
intro 14798
+ 12096 1
= 14800 69
imp 14801 89
all 14802
imp 14803 89
= 304 12096
imp 14805 89
all 14806
imp 14807 89
= 14800 5
imp 14809 89
all 14810
imp 14811 89
imp 14812 317
imp 14808 14813
spec 14443 12096 14444
spec 14814 59 14815
= 51 12096
= 51 1
imp 14818 317
spec 110 51 1606
spec 14819 12096 14820
= 1 12096
refl 12096
law 14823
subst 14822 12096 51 12111 14824
mp 14817 14821 14825
mp 14808 14816 14826
= 14800 148
imp 14828 89
all 14829
imp 14830 89
imp 317 14831
imp 565 14832
= 9529 3267
imp 14834 89
all 14835
imp 14836 89
imp 108 14837
imp 432 14838
all 14839
spec 9544 5 9545
spec 14840 51 14841
spec 14833 1 14842
mp 313 14843 1606
mp 317 14844 1606
mp 14804 14827 14845
intro 14846
intro 14847
gen 14848
gen 14849
mp 325 14799 14850
intro 14851
imp 97 308
spec 175 0 1606
spec 14853 1 14854
mp 97 14855 11582
gen 14856
mp 309 14852 14857
intro 14858
= 51 240
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 238 14864
imp 14865 89
= 51 259
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 257 14871
imp 14872 89
s 3934
+ 14874 1
= 14875 273
imp 14876 89
all 14877
imp 14878 89
+ 278 3934
= 51 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 14879 14885
imp 14886 89
imp 14873 14887
imp 251 14888
all 14889
all 14890
imp 14866 89
imp 14891 14892
imp 14893 89
imp 14894 89
imp 14866 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
spec 300 51 1606
s 12096
= 232 14902
imp 14903 89
all 14904
imp 14905 89
* 1 14902
+ 14907 51
= 51 14908
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
imp 14906 14913
imp 14914 89
* 168 51
s 14916
= 7 14917
imp 14918 89
all 14919
imp 14920 89
* 1 14917
+ 14922 5
= 51 14923
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 14921 14928
imp 14929 89
s 3939
+ 14931 1
* 271 51
s 14933
= 14932 14934
imp 14935 89
all 14936
imp 14937 89
* 1 14934
+ 14939 3939
= 51 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14938 14945
imp 14946 89
imp 14930 14947
imp 251 14948
all 14949
all 14950
imp 14915 89
imp 14951 14952
imp 14953 89
imp 14954 89
imp 14915 14955
imp 14956 89
spec 14898 51 1606
+ 231 0
= 14959 14902
spec 14904 0 1606
= 14959 1
+ 51 51
= 1 14902
= 14902 1
= 1 14963
= 14963 1
+ 51 0
s 14968
= 14969 193
add0 51
law 14971
refl 14969
law 14973
subst 14970 14968 51 14972 14974
addS 51 0
law 14976
subst 14967 14969 231 14975 14977
refl 14963
law 14979
subst 14966 14963 231 14978 14980
= 14902 193
refl 14902
law 14983
subst 14982 12096 51 12111 14984
subst 14965 231 14963 14981 14985
subst 14964 14902 14963 14986 14984
+ 14963 0
add0 14963
law 14989
= 14959 12568
refl 14959
law 14992
subst 14991 231 14963 14981 14993
subst 14962 14988 14963 14990 14994
subst 14962 14963 14902 14987 14995
mp 14960 14961 14996
intro 14997
mp 14906 1606 14998
* 0 14902
+ 15000 51
= 51 15001
spec 14910 0 1606
= 1 15001
= 15001 1
+ 0 51
spec 3 51 1606
= 15001 12563
= 15000 1
* 0 14963
spec 49 14963 1606
= 15000 48
refl 15000
law 15013
subst 15012 14902 14963 14986 15014
subst 15009 15010 0 15011 15015
refl 15001
law 15017
subst 15008 15000 0 15016 15018
subst 15005 15006 51 15007 15019
subst 15004 15001 51 15020 15018
mp 15002 15003 15021
intro 15022
mp 14912 14999 15023
intro 15024
mp 14915 1606 15025
mp 14951 1606 7961
mp 14915 15027 15025
intro 15028
mp 14954 15026 15029
intro 15030
mp 14957 14958 15031
intro 15032
mp 14900 14901 15033
intro 15034
gen 15035
mp 303 14859 15036
intro 15037
imp 117 89
= 221 220
= 220 3901
= 17 112
imp 15041 15042
imp 12505 15043
= 3901 221
imp 15045 1595
imp 1314 15046
all 15047
spec 226 5 1606
spec 15048 17 15049
spec 15044 1 15050
imp 14470 436
spec 206 17 1606
spec 15052 5 15053
mp 15039 15054 1606
mp 447 15051 15055
* 112 6
= 1 15057
refl 220
law 15059
subst 15058 220 221 1606 15060
mp 15040 15056 15061
subst 2553 5 17 15062 2636
mp 37 1606 15063
intro 15064
= 3901 220
imp 15066 5415
imp 132 15067
* 127 193
= 15069 221
imp 15070 1810
imp 2509 15071
all 15072
spec 226 17 1606
spec 15073 5 15074
spec 15068 1 15075
mp 117 15076 1606
mp 222 15077 1606
mp 37 1606 15078
intro 15079
mp 15039 15065 15080
intro 15081
dne 15082
intro 15083
gen 15084
gen 15085
gen 15086
mp 230 15038 15087
intro 15088
= 13754 0
= 127 128
= 1 10173
refl 4603
law 15093
subst 15092 4603 112 10967 15094
subst 15091 0 1 14076 15095
subst 2106 113 17 1606 15096
intro 15097
= 14334 0
= 10640 0
imp 15100 191
spec 218 64 1606
spec 15101 1 15102
+ 3019 5
= 15104 1
= 1 14479
mulS 1 5
law 15107
refl 13754
law 15109
subst 15106 13754 14334 15108 15110
subst 15105 13754 0 1606 15111
mp 15099 15103 15112
mp 191 15098 15113
intro 15114
+ 15057 13754
+ 15057 0
= 15116 15117
+ 1 14479
= 15119 12568
= 14479 0
imp 15120 15121
+ 1 14484
= 15123 13
= 14484 5
imp 15124 15125
all 15126
spec 46 13754 1606
spec 15127 0 15128
spec 15122 15057 15129
* 127 168
+ 15131 14479
= 15132 1
* 113 6
* 4929 168
= 15135 1
* 17 6
* 112 168
= 15138 1
+ 15131 0
= 1 15140
add0 15057
law 15142
refl 15117
law 15144
subst 15141 15117 15057 15143 15145
= 1 15131
refl 15057
law 15148
subst 15147 15057 15137 1606 15149
subst 15139 15057 15117 15146 15150
* 1 168
= 15135 15152
refl 15134
law 15154
subst 15153 113 17 1606 15155
subst 15136 15137 15117 15151 15156
+ 3939 112
+ 64 15158
+ 1 15159
= 1 15135
* 4876 10159
+ 5 127
* 15163 4847
= 15164 1
+ 1 64
+ 15166 15158
+ 12804 1
+ 5 10640
= 15168 15169
spec 22 64 9944
spec 15170 15158 15171
* 1 10159
* 112 10159
+ 15173 15174
* 5 4847
* 127 4847
+ 15176 15177
= 15178 1
+ 15166 15174
+ 12804 15177
= 15181 15168
= 15177 1
+ 112 3939
spec 10389 3939 10390
+ 10803 148
* 127 51
+ 15187 146
= 15188 1
+ 112 148
+ 127 146
= 15191 128
refl 15190
law 15193
subst 15192 148 3939 3955 15194
= 15188 13089
spec 53 112 1606
refl 15186
law 15198
subst 15196 10803 112 15197 15199
subst 15189 15190 15184 15195 15200
* 127 304
+ 15187 1413
= 15202 15203
spec 12874 51 12875
spec 15204 5 15205
subst 15183 15186 15184 15201 15206
subst 15183 15184 15158 15185 15207
refl 15180
law 15209
subst 15182 15174 15158 15208 15210
+ 1 15177
= 15178 15212
= 15176 1
+ 52 64
+ 9995 3019
+ 1 3019
= 15216 15217
refl 15215
law 15219
subst 15218 52 1 10056 15220
spec 10063 5 10064
subst 15214 15215 15166 15221 15222
refl 15175
law 15224
subst 15213 15173 15166 15223 15225
subst 15179 15180 15167 15211 15226
* 15163 1
+ 59 1413
= 15228 15229
spec 79 112 10074
spec 15230 10159 15231
subst 15165 15175 15167 15227 15232
subst 15165 15167 15160 15172 15233
* 4876 6
* 15163 168
= 15236 15228
refl 15235
law 15238
subst 15237 6 10159 12552 15239
spec 10389 1 10390
subst 15153 113 4876 15241 15155
subst 15136 15235 15162 15240 15242
subst 15136 15162 15160 15234 15243
subst 15161 15134 15160 15244 15155
+ 15158 15166
+ 3918 127
+ 15247 12804
= 15248 1
+ 64 112
+ 1 15250
+ 3939 15251
+ 3019 127
+ 5 15253
+ 3918 15254
= 15255 1
+ 3939 15250
+ 1 15257
+ 3918 15253
+ 5 15259
= 15260 8
+ 3918 10640
+ 3019 11962
= 15262 15263
spec 12981 64 12982
spec 15264 112 15265
refl 15258
law 15267
subst 15261 15257 15159 15266 15268
spec 12981 1 12982
spec 11964 15250 15270
subst 15256 15258 15160 15269 15271
+ 112 15166
+ 3939 15273
+ 127 12804
+ 3918 15275
= 15276 11962
= 15275 1
+ 112 64
+ 1 15279
+ 127 3019
+ 5 15281
= 15282 8
spec 10389 64 10390
refl 15280
law 15285
subst 15283 15279 15250 15284 15286
spec 4912 64 10409
subst 15278 15280 15251 15287 15288
refl 15274
law 15290
subst 15277 15273 15251 15289 15291
+ 15247 1
+ 3918 128
= 15293 15294
+ 869 5
+ 15296 1
= 15297 12977
all 15298
spec 23 3939 1606
spec 15299 112 15300
spec 15295 15166 15301
subst 15249 15274 15252 15292 15302
subst 15249 15252 15160 15272 15303
+ 15158 13754
+ 15247 14479
= 15306 15293
= 14479 1
= 14479 59
subst 15309 6 10159 12552 15110
subst 15308 15173 15166 15223 15310
refl 15305
law 15312
subst 15307 13754 15166 15311 15313
= 15132 15119
= 15131 1
= 15131 1413
subst 15317 6 10159 12552 15149
subst 15316 15174 15158 15208 15318
refl 15116
law 15320
subst 15315 15057 15158 15319 15321
subst 15133 15305 15246 15314 15322
subst 15133 15246 15160 15304 15323
subst 15133 15160 15134 15245 15324
subst 15133 15134 15117 15157 15325
mp 15118 15130 15326
mp 15090 15115 15327
mp 5415 1606 15328
intro 15329
gen 15330
mp 116 1606 15331
intro 15332
dne 15333
intro 15334
intro 15335
gen 15336
gen 15337
gen 15338
mp 227 15089 15339
intro 15340
+ 5 193
= 15342 0
= 193 0
imp 15343 15344
imp 217 15345
all 15346
= 12568 0
imp 15348 1453
ind 217
mp 15349 15350 2041
= 9 0
nz 8
law 15353
s 18
= 15355 1
+ 17 6
= 1 15357
addS 5 1
law 15359
refl 15342
law 15361
subst 15358 15342 9 15360 15362
subst 15356 15342 0 1606 15363
mp 15352 15354 15364
intro 15365
dne 15366
intro 15367
intro 15368
gen 15369
mp 15347 15351 15370
gen 15371
mp 219 15341 15372
intro 15373
spec 5749 1 5750
spec 11576 5 15375
spec 6837 1 6838
mp 108 15377 1606
mp 187 15378 1606
mp 186 15376 15379
mp 204 15380 1606
mp 7942 7943 15381
intro 15382
dne 15383
intro 15384
intro 15385
gen 15386
gen 15387
mp 215 15374 15388
intro 15389
mp 192 14069 1606
= 634 112
imp 15392 89
all 15393
imp 15394 89
spec 15393 1 1606
+ 633 5
= 15397 1
= 1 133
refl 135
law 15400
subst 15399 135 17 1606 15401
subst 5418 17 135 15402 5426
= 15397 128
+ 51 4876
+ 112 193
+ 127 6
= 1 15407
= 15407 1
+ 127 10159
= 15410 1
+ 51 4929
= 15412 304
refl 4908
law 15414
subst 15413 113 4876 15241 15415
+ 127 304
+ 51 128
= 15417 15418
spec 10401 51 10402
spec 15419 1 15420
subst 15411 4908 15405 15416 15421
= 15407 128
refl 15406
law 15424
subst 15423 193 304 12582 15425
subst 15409 4907 15405 15422 15426
subst 15408 15406 15405 15427 15425
+ 4849 1
+ 4905 5
= 15430 1
+ 4905 1
= 15432 15418
spec 11977 112 11978
spec 15433 1 15434
subst 15431 4908 15405 15416 15435
= 15397 13
refl 737
law 15438
subst 15437 371 4849 10977 15439
subst 15398 15429 15405 15436 15440
subst 15398 15405 15406 15428 15441
subst 15404 193 5 13308 15442
subst 15398 135 17 15403 15443
mp 11571 15396 15444
intro 15445
mp 15395 1606 15446
intro 15447
gen 15448
mp 196 15391 15449
intro 15450
dne 15451
mp 11574 1606 15452
intro 15453
= 112 113
subst 15455 0 1 14076 4609
subst 6032 25 5 1606 15456
mp 37 1606 15457
intro 15458
dne 15459
mp 11574 1606 15460
intro 15461
mp 192 15454 15462
intro 15463
dne 15464
mp 11574 1606 15465
intro 15466
gen 15467
mp 107 1606 15468
intro 15469
dne 15470
intro 15471
intro 15472
gen 15473
gen 15474
mp 211 15390 15475
intro 15476
imp 186 89
= 8 168
imp 15479 89
all 15480
imp 15481 89
imp 15478 15482
all 15483
imp 206 15484
all 15485
imp 97 89
imp 15487 14409
all 15488
ind 206
mp 97 1606 11582
intro 15491
dne 15492
intro 15493
gen 15494
mp 15489 15490 15495
= 25 371
imp 15497 89
all 15498
imp 15499 89
spec 175 1 1606
spec 174 17 15501
spec 15052 1 1606
= 634 6
imp 15504 89
all 15505
imp 15506 89
imp 707 15507
spec 175 17 1606
spec 15508 1 15509
mp 121 15510 1606
subst 5746 193 5 13308 15511
mp 11574 1606 15512
intro 15513
mp 360 15503 15514
mp 352 15502 15515
subst 14466 193 5 13308 15516
mp 15500 1606 15517
intro 15518
gen 15519
mp 196 15391 15520
intro 15521
dne 15522
mp 15482 1606 15523
intro 15524
spec 97 6 1606
subst 14393 0 1 14076 15526
mp 15482 1606 15527
intro 15528
mp 192 15525 15529
intro 15530
dne 15531
intro 15532
gen 15533
intro 15534
gen 15535
mp 15486 15496 15536
mp 207 15477 15537
intro 15538
imp 15344 89
= 6 193
imp 15541 89
all 15542
imp 15543 89
imp 15540 15544
imp 198 15545
all 15546
= 0 193
imp 15548 89
all 15549
imp 15550 89
imp 1466 15551
ind 198
dne 2803
intro 15554
mp 15552 15553 15555
= 193 193
spec 15542 1 1606
refl 193
law 15559
mp 15557 15558 15560
intro 15561
intro 15562
intro 15563
gen 15564
mp 15547 15556 15565
mp 199 15539 15566
intro 15567
mp 186 15376 1606
spec 110 1 1606
spec 109 5 15570
subst 2553 5 1 1606 2636
mp 4562 15571 15572
mp 204 15569 15573
mp 7942 7943 15574
intro 15575
intro 15576
gen 15577
gen 15578
mp 190 15568 15579
intro 15580
nz 1
law 15582
= 15342 12538
+ 1 6
= 15585 12568
= 6 0
imp 15586 15587
+ 1 168
= 15589 13
= 168 5
imp 15590 15591
all 15592
spec 46 193 1606
spec 15593 0 15594
spec 15588 5 15595
= 15357 1
= 1 4602
refl 12538
law 15599
subst 15598 12538 5 12542 15600
subst 12518 5 12538 15601 1606
+ 17 10159
= 15603 1
+ 17 304
= 15605 12527
spec 10243 51 10244
spec 15606 1 15607
subst 15604 11431 12515 12525 15608
= 15357 25
subst 15610 193 304 12582 15362
subst 15597 11430 12515 15609 15611
subst 15597 12515 7 12557 15612
subst 15597 7 12538 15602 15613
mp 15584 15596 15614
mp 15344 15583 15615
mp 89 1606 15616
intro 15617
gen 15618
mp 179 1606 15619
intro 15620
dne 15621
intro 15622
gen 15623
mp 182 15581 15624
intro 15625
spec 14744 1 1606
+ 371 5
= 15628 193
= 1 135
refl 25
law 15631
subst 15630 25 5 1606 15632
subst 2553 5 25 15633 2636
= 15628 1
+ 51 42
s 25
s 135
= 1 15638
= 15638 1
+ 42 51
+ 5 112
+ 15642 51
= 15643 1
+ 1 4847
spec 11432 17 11434
+ 1 4875
+ 5 4880
= 15648 8
refl 15647
law 15650
subst 15649 4875 4847 4879 15651
+ 15642 1
= 15653 10241
spec 22 17 9944
spec 15654 51 15655
subst 15644 15647 15645 15652 15656
subst 15644 15645 15636 15646 15657
s 42
= 1 15643
+ 42 0
s 15661
+ 15642 0
s 15663
= 15664 193
add0 42
law 15666
refl 15662
law 15668
subst 15665 15661 42 15667 15669
addS 42 0
law 15671
subst 15644 15662 15659 15670 15672
refl 15641
law 15674
subst 15660 15641 15659 15673 15675
= 15638 193
spec 4877 1 4878
refl 15637
law 15679
subst 15677 25 42 15678 15680
subst 15640 15659 15641 15676 15681
subst 15640 15641 15636 15658 15682
subst 15639 15637 15636 15683 15680
+ 4849 5
= 15685 1
+ 51 135
= 15687 304
refl 12527
law 15689
subst 15688 25 42 15678 15690
= 15429 4908
spec 11977 17 11978
spec 15692 1 15693
subst 15686 12527 15636 15691 15694
= 15628 13
refl 169
law 15697
subst 15696 168 4847 4895 15698
subst 15635 12526 15636 15695 15699
subst 15635 15636 15637 15684 15700
subst 15629 25 5 15634 15701
mp 170 15627 15702
intro 15703
mp 14746 1606 15704
intro 15705
gen 15706
mp 107 1606 15707
intro 15708
dne 15709
intro 15710
gen 15711
gen 15712
mp 176 15626 15713
intro 15714
spec 130 1 1606
+ 113 5
= 15717 18
= 4930 113
= 4929 112
imp 15719 15720
= 7393 8
= 7392 5
imp 15722 15723
all 15724
spec 40 113 1606
spec 15725 17 15726
spec 15721 5 15727
+ 4929 17
= 15729 1
+ 1 15642
+ 133 5
= 1 15732
= 15732 1
+ 4842 5
= 15735 1
+ 5 4876
spec 32 112 10259
+ 17 4929
= 15739 25
refl 10241
law 15741
subst 15740 113 4876 15241 15742
+ 4842 1
+ 17 128
= 15744 15745
spec 9902 112 9903
spec 15746 1 15747
subst 15736 10241 15737 15743 15748
subst 15736 15737 15731 15738 15749
= 15732 13
spec 10389 5 10390
refl 159
law 15753
subst 15751 135 15642 15752 15754
subst 15734 15653 15731 15750 15755
subst 15733 159 15731 15756 15754
+ 4876 5
+ 15163 17
= 15759 1
+ 1 135
+ 5 133
= 15762 8
refl 15761
law 15764
subst 15763 135 15642 15752 15765
+ 15163 1
= 15767 4911
spec 22 112 9944
spec 15768 5 15769
subst 15760 15761 15731 15766 15770
= 15729 42
refl 15717
law 15773
subst 15772 113 4876 15241 15774
subst 15730 15758 15731 15771 15775
subst 15730 15731 159 15757 15776
subst 15730 159 18 1606 15777
mp 15718 15728 15778
mp 114 15716 15779
intro 15780
mp 132 1606 15781
intro 15782
gen 15783
mp 162 1606 15784
intro 15785
dne 15786
intro 15787
gen 15788
gen 15789
gen 15790
mp 167 15715 15791
intro 15792
+ 1123 1
= 15794 146
imp 15795 89
all 15796
imp 15797 89
+ 4701 1
= 15799 1123
imp 15800 89
all 15801
imp 15802 89
+ 3939 1413
+ 1123 15804
= 15805 146
spec 15801 15804 1606
+ 3918 64
+ 4701 15808
= 15809 1043
= 1 9790
refl 547
law 15812
subst 15811 547 127 1606 15813
subst 8737 127 547 15814 8739
* 9790 5
+ 3918 15816
+ 4701 15817
* 9790 1
= 15818 15819
= 1 4929
refl 113
law 15822
subst 15821 113 17 1606 15823
subst 5418 17 113 15824 5426
= 15818 1
+ 3939 869
+ 3922 15827
+ 64 15828
* 547 113
* 9790 4929
= 1 15831
= 15831 1
+ 5 267
* 15834 4876
+ 17 584
* 15836 15163
= 15837 1
+ 64 3939
+ 3922 869
+ 15839 15840
+ 3019 3918
+ 922 6282
+ 15842 15843
= 15844 1
+ 3939 15840
+ 64 15846
+ 3918 15843
+ 3019 15848
= 15849 10640
+ 3918 9872
+ 922 11962
= 15851 15852
spec 12981 3922 12982
spec 15853 869 15854
refl 15847
law 15856
subst 15850 15846 15828 15855 15857
+ 15842 1
= 15859 15263
spec 10750 3939 10751
spec 15860 15840 15861
subst 15845 15847 15829 15858 15862
* 5 4876
* 267 4876
+ 15864 15865
* 17 15163
* 584 15163
+ 15867 15868
= 15869 1
+ 15839 15865
+ 15842 15868
= 15872 15859
= 15868 1
+ 1268 1123
+ 6158 4701
= 15876 1
+ 3922 1123
+ 922 4701
= 15879 9872
spec 10470 112 10471
refl 15878
law 15882
subst 15880 1123 869 15881 15883
+ 1 4701
= 15876 15885
refl 15875
law 15887
subst 15886 1268 3922 10472 15888
subst 15877 15878 15840 15884 15889
* 584 8
+ 6158 1539
= 15891 15892
* 591 8
* 591 5
+ 15895 1754
= 15894 15896
all 15897
spec 74 267 1606
spec 15898 1 15899
spec 15893 112 15900
subst 15874 15875 15840 15890 15901
refl 15871
law 15903
subst 15873 15865 15840 15902 15904
+ 1 15868
= 15869 15906
= 15867 1
+ 59 3939
+ 69 3918
= 15910 12826
refl 15909
law 15912
subst 15911 59 64 12022 15913
spec 10012 1 10013
spec 72 112 15915
subst 15908 15909 15839 15914 15916
refl 15866
law 15918
subst 15907 15864 15839 15917 15919
subst 15870 15871 15841 15905 15920
* 15836 1
+ 70 1539
= 15922 15923
* 135 1
+ 326 59
= 15925 15926
all 15927
spec 80 5 1606
spec 15928 267 15929
spec 15924 4876 15930
subst 15838 15866 15841 15921 15931
subst 15838 15841 15829 15863 15932
* 15834 113
* 15836 4929
= 15935 15922
refl 15934
law 15937
subst 15936 113 4876 15241 15938
* 1 4929
= 15831 15940
spec 10104 5 10105
refl 15830
law 15943
subst 15941 547 15834 15942 15944
subst 15833 15934 15835 15939 15945
subst 15833 15835 15829 15933 15946
subst 15832 15830 15829 15947 15944
+ 3922 3939
+ 64 15949
+ 869 15950
+ 922 3918
+ 3019 15952
+ 6282 15953
= 15954 1
+ 869 15949
+ 64 15956
+ 6282 15952
+ 3019 15958
= 15959 10640
= 15958 1
+ 869 3939
+ 3922 15962
+ 6282 3918
+ 922 15964
= 15965 9872
+ 6282 1
+ 1 6282
= 15967 15968
spec 15 869 1606
spec 15969 3939 15970
refl 15963
law 15972
subst 15966 15962 15827 15971 15973
+ 6282 9872
+ 922 15967
= 15975 15976
+ 6309 8
+ 6309 1
+ 5 15979
= 15978 15980
all 15981
spec 34 869 1606
spec 15982 3922 15983
spec 15977 3939 15984
subst 15961 15963 15828 15974 15985
refl 15957
law 15987
subst 15960 15956 15828 15986 15988
+ 6282 10640
+ 3019 15967
= 15990 15991
spec 15982 64 15983
spec 15992 15949 15993
subst 15955 15957 15829 15989 15994
* 547 1
+ 3939 15996
+ 869 15997
+ 6282 15817
= 15999 15967
= 15817 1
+ 64 3922
+ 3939 16002
+ 3019 922
+ 3918 16004
= 16005 1
+ 3939 3922
+ 64 16007
+ 3918 922
+ 3019 16009
= 16010 10640
spec 12827 3922 12828
refl 16008
law 16013
subst 16011 16007 15949 16012 16014
spec 15264 3922 15265
subst 16006 16008 15950 16015 16016
= 15817 11962
= 15816 1
* 15834 1
* 15836 5
= 16021 1
+ 59 1268
+ 69 6158
= 16024 1
+ 64 1268
+ 3019 6158
= 16027 10640
refl 16026
law 16029
subst 16028 1268 3922 10472 16030
= 16024 10476
refl 16023
law 16033
subst 16032 59 64 12022 16034
subst 16025 16026 16002 16031 16035
spec 15924 1 15930
subst 16022 16023 16002 16036 16037
= 15816 64
refl 15996
law 16040
subst 16039 547 15834 15942 16041
subst 16019 16020 16002 16038 16042
refl 15997
law 16044
subst 16018 15996 16002 16043 16045
subst 16001 16003 15950 16017 16046
refl 15998
law 16048
subst 16000 15997 15950 16047 16049
+ 1 15817
= 15818 16051
+ 1123 15997
refl 16053
law 16054
subst 16052 1123 869 15881 16055
subst 15826 15998 15951 16050 16056
subst 15826 15951 15829 15995 16057
subst 15826 15829 15830 15948 16058
subst 15820 113 17 15825 16059
subst 15810 547 127 15815 16060
mp 15806 15807 16061
intro 16062
mp 15803 1606 16063
intro 16064
gen 16065
mp 116 1606 16066
intro 16067
dne 16068
mp 15798 1606 16069
intro 16070
gen 16071
mp 131 1606 16072
intro 16073
dne 16074
intro 16075
intro 16076
gen 16077
gen 16078
gen 16079
gen 16080
mp 158 15793 16081
intro 16082
+ 4839 1
= 16084 133
imp 16085 89
all 16086
imp 16087 89
+ 1126 1
= 16089 4839
imp 16090 89
all 16091
imp 16092 89
+ 4839 8
= 16094 133
spec 16091 8 1606
+ 1126 18
= 16097 4876
+ 9790 1
= 16097 16099
= 16097 1
+ 5 4902
+ 1 16102
+ 547 113
+ 9790 4929
= 1 16105
= 16105 1
+ 15834 4876
+ 15836 15163
= 16109 1
+ 1 4902
+ 5 16111
spec 32 4902 10259
+ 267 4876
+ 5 16114
+ 584 15163
+ 17 16116
= 16117 25
= 16116 1
+ 1 4839
+ 5 1126
= 16121 8
spec 10104 112 10105
refl 16120
law 16124
subst 16122 4839 4902 16123 16125
+ 591 8
+ 5 1682
= 16127 16128
all 16129
spec 34 267 1606
spec 16130 1 16131
spec 4867 112 16132
subst 16119 16120 16111 16126 16133
refl 16115
law 16135
subst 16118 16114 16111 16134 16136
+ 15836 1
+ 17 1488
= 16138 16139
spec 9902 267 9903
spec 16140 4876 16141
subst 16110 16115 16112 16137 16142
subst 16110 16112 16103 16113 16143
+ 15834 113
+ 15836 4929
= 16146 16138
refl 16145
law 16148
subst 16147 113 4876 15241 16149
+ 1 4929
= 16105 16151
refl 16104
law 16153
subst 16152 547 15834 15942 16154
subst 16107 16145 16108 16150 16155
subst 16107 16108 16103 16144 16156
subst 16106 16104 16103 16157 16154
+ 4902 13
+ 127 584
+ 16160 9953
= 16161 1
+ 1 15834
+ 112 16163
+ 5 15836
+ 127 16165
= 16166 1
+ 112 15834
+ 1 16168
+ 127 15836
+ 5 16170
= 16171 8
+ 127 25
= 16173 15745
spec 10401 5 10402
spec 16174 267 16175
refl 16169
law 16177
subst 16172 16168 16102 16176 16178
spec 4912 15834 10409
subst 16167 16169 16103 16179 16180
+ 267 13
+ 112 16182
+ 584 9953
+ 127 16184
= 16185 128
= 16184 1
+ 1 547
+ 5 9790
= 16189 8
refl 16188
law 16191
subst 16190 547 15834 15942 16192
spec 4867 5 16132
subst 16187 16188 16163 16193 16194
refl 16183
law 16196
subst 16186 16182 16163 16195 16197
+ 16160 1
+ 127 1488
= 16199 16200
+ 547 1
= 16202 10398
all 16203
spec 23 112 1606
spec 16204 267 16205
spec 16201 13 16206
subst 16162 16183 16164 16198 16207
subst 16162 16164 16103 16181 16208
+ 4902 8
+ 16160 18
= 16211 16199
refl 16210
law 16213
subst 16212 8 13 10201 16214
+ 1 18
= 16097 16216
refl 16094
law 16218
subst 16217 4839 4902 16123 16219
subst 16101 16210 16159 16215 16220
subst 16101 16159 16103 16209 16221
subst 16101 16103 16104 16158 16222
subst 16100 113 17 15825 16223
subst 16098 547 127 15815 16224
mp 16095 16096 16225
intro 16226
mp 16093 1606 16227
intro 16228
gen 16229
mp 116 1606 16230
intro 16231
dne 16232
mp 16088 1606 16233
intro 16234
gen 16235
mp 131 1606 16236
intro 16237
dne 16238
intro 16239
intro 16240
gen 16241
gen 16242
gen 16243
gen 16244
mp 145 16083 16245
intro 16246
= 4910 17
spec 2146 8 1606
+ 267 18
= 16250 1
= 16250 13
= 1 7392
subst 16253 4929 112 1606 7514
refl 112
law 16255
subst 11765 112 4929 16254 16256
+ 1 15163
+ 7392 5
= 1 16259
= 16259 1
+ 7698 5
= 16262 1
+ 5 8770
spec 32 127 10259
+ 17 547
= 16266 25
spec 4856 1 4857
refl 4911
law 16269
subst 16267 128 8770 16268 16270
+ 7698 1
+ 17 1329
= 16272 16273
spec 9902 127 9903
spec 16274 1 16275
subst 16263 4911 16264 16271 16276
subst 16263 16264 16258 16265 16277
= 16259 13
spec 4856 5 4857
refl 4930
law 16281
subst 16279 4929 15163 16280 16282
subst 16261 15767 16258 16278 16283
subst 16260 4930 16258 16284 16282
+ 127 13
+ 267 9953
= 16287 1
+ 5 7392
= 16289 8
refl 16151
law 16291
subst 16290 4929 15163 16280 16292
spec 4868 1 4869
spec 10400 5 16294
subst 16288 16151 16258 16293 16295
= 16250 1329
refl 4910
law 16298
subst 16297 8 13 10201 16299
subst 16251 16286 16258 16296 16300
subst 16251 16258 4930 16285 16301
subst 16252 4929 112 16257 16302
subst 16251 113 17 15825 16303
mp 16248 16249 16304
intro 16305
mp 2148 1606 16306
intro 16307
gen 16308
mp 116 1606 16309
intro 16310
dne 16311
mp 1314 1606 16312
intro 16313
gen 16314
mp 116 1606 16315
intro 16316
dne 16317
intro 16318
intro 16319
gen 16320
gen 16321
gen 16322
mp 126 16247 16323
intro 16324
= 12538 1
spec 106 0 1606
= 4602 1
subst 16328 5 1 1606 12542
mp 16326 16327 16329
intro 16330
intro 16331
gen 16332
gen 16333
mp 111 16325 16334
intro 16335
= 12563 193
spec 100 51 1606
= 1 6
subst 16339 193 304 12582 15560
subst 12567 304 193 16340 12565
mp 16337 16338 16341
intro 16342
gen 16343
mp 103 16336 16344
intro 16345
spec 95 1 1606
spec 3 1 1606
mp 3 16347 16348
intro 16349
gen 16350
mp 98 16346 16351
intro 16352
= 12568 1
spec 90 0 1606
mp 16354 16355 12572
intro 16356
gen 16357
mp 93 16353 16358
intro 16359
* 69 193
* 17 221
= 16361 16362
imp 84 16363
all 16364
* 59 0
* 1 0
* 5 16367
= 16366 16368
ind 84
* 69 0
= 16371 1
* 5 0
* 17 0
= 16374 70
= 1 16373
mul0 1
law 16377
refl 16367
law 16379
subst 16376 16367 0 16378 16380
refl 16373
law 16382
subst 16375 0 16367 16381 16383
= 1 16374
mul0 5
law 16386
subst 16385 16373 0 16387 16383
subst 14070 16373 16368 16384 16388
mul0 59
law 16390
subst 16372 0 16368 16389 16391
mp 16369 16370 16392
* 421 6
= 16394 1
+ 82 69
* 421 5
+ 16397 421
= 16398 1
+ 83 69
+ 13230 421
= 16401 1
+ 59 5
* 17 16403
+ 69 17
* 112 16405
= 16406 326
= 1 15137
mulS 5 1
law 16409
refl 221
law 16411
subst 16408 221 16403 16410 16412
refl 16404
law 16414
subst 16407 16403 221 16413 16415
= 1 16406
+ 69 1
* 112 16418
+ 13230 326
= 16419 16420
spec 10816 59 10817
spec 16421 5 16422
subst 16417 16404 16400 16423 16415
subst 16402 16404 16362 16416 16424
= 16398 12321
refl 16396
law 16427
subst 16426 82 83 1606 16428
subst 16399 16400 16362 16425 16429
mulS 69 1
law 16431
subst 16395 16396 16362 16430 16432
intro 16433
gen 16434
mp 16365 16393 16435
gen 16436
gen 16437
mp 87 16360 16438
intro 16439
+ 112 17
* 16441 5
= 16442 1
* 1 18
* 5 16441
= 16445 1
+ 1364 64
+ 3939 3019
= 16448 1
+ 70 64
+ 148 3019
+ 148 1
= 16451 16452
spec 66 1 1606
spec 65 5 16454
refl 16450
law 16456
subst 16453 64 59 16455 16457
= 16448 15217
spec 65 17 16454
refl 16447
law 16461
subst 16459 1364 70 16460 16462
subst 16449 16450 77 16458 16463
* 5 113
+ 3939 59
= 16465 16466
spec 73 17 10048
spec 16467 5 16468
subst 16446 16447 77 16464 16469
* 16441 1
* 1 16441
= 16471 16472
spec 66 18 1606
spec 16473 1 16474
subst 16443 16444 77 16470 16475
gen 16476
gen 16477
gen 16478
mp 81 16440 16479
intro 16480
* 17 15342
+ 69 220
= 16482 16483
imp 72 16484
all 16485
* 5 12568
+ 59 16373
= 16487 16488
ind 72
* 17 12538
= 16491 1
= 69 1
+ 59 0
+ 69 0
= 16495 16418
refl 16494
law 16497
subst 16496 0 16373 16388 16498
= 1 16495
add0 59
law 16501
subst 16500 16494 59 16502 16498
subst 16493 16494 16488 16499 16503
= 16491 70
refl 16487
law 16506
subst 16505 12568 1 12572 16507
subst 16492 59 16488 16504 16508
mp 16489 16490 16509
* 112 15357
= 16511 1
* 17 9
* 112 15355
= 16514 1
+ 68 17
* 112 18
+ 16517 112
= 16518 1
+ 71 17
+ 421 148
+ 16521 112
= 16522 1
+ 70 17
+ 69 16524
+ 148 112
+ 421 16526
+ 421 1
= 16527 16528
mulS 17 1
law 16530
subst 15058 220 16524 16531 15060
refl 16525
law 16533
subst 16529 16524 220 16532 16534
+ 16521 1
+ 421 16452
= 16536 16537
+ 3916 5
+ 16539 1
+ 3916 8
= 16540 16541
all 16542
spec 23 69 1606
spec 16543 70 16544
spec 16538 17 16545
subst 16523 16525 16483 16535 16546
= 16518 4876
refl 16516
law 16549
subst 16548 68 71 1606 16550
subst 16519 16520 16483 16547 16551
mulS 17 8
law 16553
subst 16515 16516 16483 16552 16554
= 16511 326
refl 16482
law 16557
subst 16556 15342 9 15360 16558
subst 16512 16513 16483 16555 16559
intro 16560
gen 16561
mp 16486 16510 16562
gen 16563
gen 16564
mp 75 16481 16565
intro 16566
= 221 14096
imp 65 16568
all 16569
= 16367 48
ind 65
= 16373 1
* 0 5
= 1 16574
spec 49 1 1606
refl 48
law 16577
subst 16575 48 0 16576 16578
subst 16573 0 48 16579 16378
mp 16571 16572 16580
= 15137 1
= 16405 1
+ 64 5
* 6 17
= 1 16585
spec 62 1 1606
spec 61 5 16587
refl 14096
law 16589
subst 16586 14096 16584 16588 16590
= 16405 42
refl 16403
law 16593
subst 16592 59 64 1606 16594
subst 16583 16584 14096 16591 16595
subst 16582 16403 14096 16596 16410
intro 16597
gen 16598
mp 16570 16581 16599
gen 16600
mp 67 16567 16601
intro 16602
* 6 193
+ 221 193
= 16604 16605
imp 61 16606
all 16607
+ 16367 0
= 14219 16609
ind 61
= 14223 1
+ 16373 0
= 1 16613
add0 16367
law 16615
refl 16609
law 16617
subst 16614 16609 16367 16616 16618
subst 14070 16367 16609 16619 16381
subst 16612 0 16609 16620 14227
mp 16610 16611 16621
* 168 6
= 16623 1
+ 12791 168
= 16625 1
+ 60 6
+ 69 5
+ 16628 168
= 16629 1
+ 60 5
s 16631
+ 16628 17
s 16633
= 16634 1
+ 16403 1
s 16636
+ 16405 5
s 16638
= 16639 1
+ 16403 193
+ 16405 6
= 16642 15585
refl 16641
law 16644
subst 16643 16403 221 16413 16645
= 1 16642
addS 16403 1
law 16648
subst 16647 16641 16637 16649 16645
subst 16640 16641 16605 16646 16650
= 16634 193
+ 16628 1
+ 16418 5
= 16653 16654
+ 517 1
+ 16528 5
= 16656 16657
all 16658
spec 29 59 1606
spec 16659 1 16660
spec 16655 5 16661
refl 16632
law 16663
subst 16652 16631 16636 16662 16664
subst 16635 16637 16605 16651 16665
addS 60 5
law 16667
subst 16630 16632 16605 16666 16668
= 16625 15589
subst 16670 58 60 1606 14347
subst 16626 16627 16605 16669 16671
mulS 6 1
law 16673
subst 16624 14345 16605 16672 16674
intro 16675
gen 16676
mp 16608 16622 16677
gen 16678
mp 63 16603 16679
intro 16680
* 51 193
= 16682 193
imp 56 16683
all 16684
* 51 0
= 16686 0
ind 56
mul0 51
law 16689
mp 16687 16688 16690
* 51 6
= 16692 1
+ 55 51
+ 233 51
= 16695 1
+ 55 0
s 16697
+ 233 0
s 16699
= 16700 1
s 55
= 234 193
refl 16702
law 16704
subst 16703 55 1 1606 16705
= 16700 193
add0 55
law 16708
refl 16698
law 16710
subst 16707 16697 55 16709 16711
subst 16701 16702 193 16706 16712
addS 55 0
law 16714
subst 16696 16698 193 16713 16715
mulS 51 1
law 16717
subst 16693 16694 193 16716 16718
intro 16719
gen 16720
mp 16685 16691 16721
mp 57 16681 16722
intro 16723
= 9995 1
+ 16367 1
+ 16373 5
= 16727 1
= 16727 13
refl 16726
law 16730
subst 16729 16367 0 16378 16731
subst 16728 2 1 16348 16732
mulS 1 0
law 16734
subst 16725 16726 1 16733 16735
gen 16736
mp 54 16724 16737
intro 16738
* 0 193
= 16740 0
imp 49 16741
all 16742
* 0 0
= 16744 0
ind 49
mul0 0
law 16747
mp 16745 16746 16748
* 0 6
= 16750 1
+ 48 0
+ 16574 0
= 16753 1
add0 48
law 16755
subst 16754 48 0 1606 16756
mulS 0 1
law 16758
subst 16751 16752 0 16757 16759
intro 16760
gen 16761
mp 16743 16749 16762
mp 50 16739 16763
intro 16764
= 113 25
imp 16766 5415
= 128 8
imp 16768 1810
all 16769
spec 40 17 1606
spec 16770 5 16771
spec 16767 1 16772
= 135 1
= 15642 1
spec 14 5 12564
subst 16775 13 8 16776 1606
subst 16774 42 8 16777 15678
mp 36 16773 16778
intro 16779
gen 16780
gen 16781
gen 16782
mp 47 16765 16783
intro 16784
+ 17 193
= 16786 15342
imp 16787 37
imp 38 16788
all 16789
= 12538 12568
imp 16791 104
ind 38
subst 16328 12568 1 12572 1606
subst 5260 12538 1 16794 15601
intro 16795
mp 16792 16793 16796
= 15637 9
inj 25 8
law 16799
+ 112 6
= 16801 1
subst 16802 15342 9 15360 1606
= 1 16801
addS 17 1
law 16805
refl 16786
law 16807
subst 16804 16786 15637 16806 16808
subst 15640 16786 9 16803 16809
mp 16798 16800 16810
mp 36 1606 16811
intro 16812
intro 16813
gen 16814
mp 16790 16797 16815
gen 16816
gen 16817
mp 41 16785 16818
intro 16819
+ 112 18
= 16821 1
+ 16441 5
= 16823 1
+ 9953 1
+ 17 112
+ 16826 1
= 16827 10667
spec 9902 17 9903
spec 16828 1 16829
= 16823 13
spec 4877 5 4878
refl 19
law 16833
subst 16831 18 9953 16832 16834
subst 16824 16825 31 16830 16835
= 1 16823
+ 16441 1
= 16838 10666
spec 4932 5 4933
spec 16839 1 16840
subst 16837 19 20 16841 16834
subst 16822 19 31 16836 16842
gen 16843
gen 16844
gen 16845
mp 35 16820 16846
intro 16847
+ 17 13
+ 135 17
= 1 16850
spec 4932 1 4933
spec 9901 5 16852
refl 26
law 16854
subst 16851 26 16849 16853 16855
= 16821 113
refl 20
law 16858
subst 16857 8 13 10201 16859
subst 16822 16849 26 16856 16860
subst 16824 20 26 16861 16841
gen 16862
gen 16863
gen 16864
mp 30 16848 16865
intro 16866
+ 18 193
+ 17 15342
= 16868 16869
imp 21 16870
all 16871
+ 8 0
+ 5 12568
= 16873 16874
ind 21
+ 18 0
= 16877 1
= 18 25
= 1 12538
refl 12568
law 16881
subst 16880 12568 1 12572 16882
refl 8
law 16884
subst 16879 1 12568 16883 16885
add0 8
law 16887
subst 16878 8 16874 16886 16888
mp 16875 16876 16889
+ 16441 6
= 16891 1
s 19
s 16823
= 16894 1
s 20
s 16821
= 16897 1
+ 17 9
+ 112 15355
= 16900 113
refl 16899
law 16902
subst 16901 9 15342 15363 16903
= 1 16900
addS 17 8
law 16906
subst 16905 16899 16896 16907 16903
subst 16898 16899 16869 16904 16908
= 16894 193
refl 16893
law 16911
subst 16910 19 20 1606 16912
subst 16895 16896 16869 16909 16913
addS 18 1
law 16915
subst 16892 16893 16869 16914 16916
intro 16917
gen 16918
mp 16872 16890 16919
gen 16920
gen 16921
mp 24 16867 16922
intro 16923
= 15342 12510
imp 14 16925
all 16926
= 12568 2
ind 14
+ 0 5
= 1 16930
refl 2
law 16932
subst 16931 2 1 16348 16933
subst 16326 1 2 16934 12572
mp 16928 16929 16935
s 13
= 1 12513
spec 11 1 1606
spec 10 5 16939
subst 16938 12510 16937 16940 12584
= 15355 193
refl 9
law 16943
subst 16942 8 13 1606 16944
subst 15356 16937 12510 16941 16945
subst 15597 9 12510 16946 15360
intro 16947
gen 16948
mp 16927 16936 16949
gen 16950
mp 16 16924 16951
intro 16952
+ 6 193
s 15342
= 16954 16955
imp 10 16956
all 16957
+ 193 0
= 16959 12569
ind 10
+ 6 0
= 16962 1
subst 15541 1 12568 16883 15560
add0 193
law 16965
subst 16963 193 12569 16964 16966
mp 16960 16961 16967
+ 168 6
= 16969 1
s 7
s 12516
= 16972 1
s 9
s 15355
= 16975 193
refl 16974
law 16977
subst 16976 9 15342 15363 16978
= 16972 193
refl 16971
law 16981
subst 16980 7 9 1606 16982
subst 16973 16974 16955 16979 16983
addS 6 1
law 16985
subst 16970 16971 16955 16984 16986
intro 16987
gen 16988
mp 16958 16968 16989
gen 16990
mp 12 16953 16991
intro 16992
+ 0 193
= 16994 193
imp 3 16995
all 16996
+ 0 0
= 16998 0
ind 3
add0 0
law 17001
mp 16999 17000 17002
+ 0 6
= 17004 1
s 2
s 16930
= 17007 193
refl 17006
law 17009
subst 17008 2 1 1606 17010
addS 0 1
law 17012
subst 17005 17006 193 17011 17013
intro 17014
gen 17015
mp 16997 17003 17016
mp 4 16993 17017"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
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
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0)))))) :=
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
