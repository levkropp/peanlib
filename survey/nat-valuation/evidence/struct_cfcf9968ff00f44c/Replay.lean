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
= 187 4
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
= 1 4
imp 213 214
all 215
imp 216 6
imp 148 217
imp 218 6
all 219"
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
= 51 0
imp 1645 1405
= 64 51
imp 1647 89
imp 1047 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1645 89
imp 1654 1472
imp 1470 1655
imp 1656 89
imp 1653 1657
imp 1658 89
imp 1659 89
imp 1646 1660
imp 1661 89
imp 1662 89
imp 1457 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 196
all 1669
all 1670
imp 865 322
all 1672
all 1673
imp 322 1674
all 1675
imp 1214 322
imp 1393 1677
all 1678
all 1679
all 1680
all 1681
all 1682
= 17 1
imp 1599 1684
imp 1560 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
imp 1404 196
imp 1223 196
= 1369 117
imp 1695 89
imp 1119 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
= 1418 17
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1224 1706
imp 1417 1707
imp 1708 89
imp 1701 1709
imp 1710 89
imp 1711 89
imp 1694 1712
imp 1713 89
imp 1714 89
imp 1693 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 1 5
imp 1720 1721
all 1722
imp 1609 1723
all 1724
all 1725
= 1 17
imp 1405 1727
imp 1434 1728
all 1729
all 1730
all 1731
all 1732
imp 1641 1723
all 1734
all 1735
imp 1456 196
imp 1645 196
imp 760 1017
all 1739
all 1740
imp 1741 854
imp 1742 89
imp 1743 89
imp 252 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
= 1369 51
imp 1753 89
imp 1752 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 335 89
imp 1654 1760
imp 1470 1761
imp 1762 89
imp 1759 1763
imp 1764 89
imp 1765 89
imp 1738 1766
imp 1767 89
imp 1768 89
imp 1737 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 970
all 1775
all 1776
hyp
spec 1670 1 1778
mp 1670 1778 1779
spec 1776 1 1778
mp 1776 1780 1781
intro 1782
gen 1783
intro 1784
= 8 51
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1635 89
spec 1725 1 1778
spec 1724 51 1792
spec 115 1 1778
spec 114 51 1794
spec 1636 1 1778
mp 1635 1796 1778
mp 970 1795 1797
mp 1789 1778 1798
intro 1799
mp 1791 1793 1800
mp 1776 1778 1801
intro 1802
spec 1735 1 1778
spec 1734 51 1804
mp 1789 1805 1778
mp 1776 1778 1806
intro 1807
mp 1790 1803 1808
intro 1809
dne 1810
gen 1811
mp 1777 1785 1812
intro 1813
= 5 17
imp 1338 1405
imp 1340 1405
= 64 132
imp 1818 89
imp 1269 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1377 1278
imp 1238 1825
imp 1826 89
imp 1824 1827
imp 1828 89
imp 1829 89
imp 1817 1830
imp 1831 89
imp 1832 89
imp 1816 1833
imp 1834 89
= 1 117
imp 1405 1836
imp 1835 1837
= 1 132
imp 1405 1839
imp 1599 1840
all 1841
+ 596 1
= 1843 51
imp 1844 89
all 1845
imp 1846 89
imp 1847 1405
v n12
* 5 1849
s 1850
+ 1851 1
= 1852 278
imp 1853 89
all 1854
imp 1855 89
+ 283 1850
= 132 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 271 1864
imp 1001 1865
all 1866
all 1867
imp 1868 1036
imp 1869 89
imp 1870 89
imp 252 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 1408
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
= 237 596
imp 1885 89
all 1886
imp 1887 89
* 596 1
= 1889 5
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1224 1894
imp 1888 1895
imp 1896 89
imp 1884 1897
imp 1898 89
imp 1899 89
imp 1407 1900
imp 1901 89
imp 1902 89
imp 1848 1903
imp 1904 89
imp 1905 1728
all 1906
all 1907
spec 1732 117 1778
spec 1908 17 1909
spec 1842 1 1910
spec 1838 5 1911
mp 1717 1912 1778
imp 1835 1816
imp 1599 1561
all 1915
imp 1905 1848
all 1917
all 1918
spec 1491 117 1778
spec 1919 17 1920
spec 1916 1 1921
spec 1914 5 1922
mp 1717 1923 1778
mp 1404 1924 1778
mp 196 1913 1925
mp 1815 1778 1926
intro 1927
gen 1928
mp 1719 1778 1929
intro 1930
dne 1931
intro 1932
gen 1933
intro 1934
gen 1935
gen 1936
mp 1736 1814 1937
intro 1938
= 237 743
imp 1940 89
all 1941
imp 1942 89
+ 748 51
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1951 89
imp 1741 1952
imp 1953 89
imp 1954 89
imp 252 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 1369 272
imp 1964 89
imp 1531 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 1544 17
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1543 1975
imp 1542 1976
imp 1977 89
imp 1970 1978
imp 1979 89
imp 1980 89
imp 1500 1981
imp 1982 89
imp 1983 89
imp 1498 1984
imp 1985 89
imp 1368 1818
imp 1986 1987
all 1988
imp 1847 1223
= 272 0
imp 1991 1223
imp 1170 1865
all 1993
all 1994
imp 1995 1357
imp 1996 89
imp 1997 89
imp 252 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
= 1369 589
imp 2007 89
imp 2006 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 1991 89
= 1889 17
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2014 2019
imp 1888 2020
imp 2021 89
imp 2013 2022
imp 2023 89
imp 2024 89
imp 1992 2025
imp 2026 89
imp 2027 89
imp 1990 2028
imp 2029 89
imp 1576 1577
imp 2030 2031
all 2032
all 2033
+ 767 1
= 2035 51
imp 2036 89
all 2037
imp 2038 89
imp 2039 1223
v n13
* 5 2041
s 2042
+ 2043 1
= 2044 278
imp 2045 89
all 2046
imp 2047 89
+ 283 2042
= 132 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 271 2056
imp 1170 2057
all 2058
all 2059
imp 2060 1357
imp 2061 89
imp 2062 89
imp 252 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 1371
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
= 237 767
imp 2077 89
all 2078
imp 2079 89
* 767 1
= 2081 17
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 1377 2086
imp 2080 2087
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 1341 2092
imp 2093 89
imp 2094 89
imp 2040 2095
imp 2096 89
imp 1879 1270
imp 2097 2098
all 2099
all 2100
all 2101
spec 1399 117 1778
spec 2102 17 2103
spec 2034 5 2104
spec 1989 1 2105
spec 1395 51 2106
mp 1434 2107 1778
imp 588 1105
all 2109
all 2110
* 376 5
s 2112
= 237 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 51
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 2111 2127
imp 2128 89
imp 2129 89
imp 252 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
refl 5
law 2139
subst 1727 5 0 1778 2140
spec 307 117 1778
subst 2138 0 5 2141 2142
mp 1963 2108 2143
= 1 238
spec 56 1 1778
refl 55
law 2147
subst 2145 55 1 2146 2148
subst 109 55 17 2144 2149
intro 2150
intro 2151
gen 2152
gen 2153
gen 2154
gen 2155
mp 1733 1939 2156
intro 2157
imp 1404 1458
imp 1223 1458
imp 256 1105
all 2161
all 2162
imp 2163 958
imp 2164 89
imp 2165 89
imp 252 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
= 1048 117
imp 2175 89
imp 2174 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
= 1418 117
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 1224 2186
imp 1417 2187
imp 2188 89
imp 2181 2189
imp 2190 89
imp 2191 89
imp 2160 2192
imp 2193 89
imp 2194 89
imp 2159 2195
imp 2196 89
= 1048 132
imp 2198 89
imp 1269 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
= 1273 117
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 1377 2209
imp 1238 2210
imp 2211 89
imp 2204 2212
imp 2213 89
imp 2214 89
imp 1817 2215
imp 2216 89
imp 2217 89
imp 1816 2218
imp 2219 89
imp 1338 1458
imp 1340 1458
imp 256 1255
all 2223
all 2224
imp 2225 958
imp 2226 89
imp 2227 89
imp 252 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 1819
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 1827
imp 2242 89
imp 2243 89
imp 2222 2244
imp 2245 89
imp 2246 89
imp 2221 2247
imp 2248 89
imp 2249 1684
imp 2220 2250
imp 1497 1223
imp 1499 1223
imp 1170 1517
all 2254
all 2255
imp 2256 1357
imp 2257 89
imp 2258 89
imp 252 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
* 1 132
= 2268 272
imp 2269 89
imp 2267 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 1544 132
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 1543 2280
imp 1542 2281
imp 2282 89
imp 2275 2283
imp 2284 89
imp 2285 89
imp 2253 2286
imp 2287 89
imp 2288 89
imp 2252 2289
imp 2290 89
= 117 1
imp 1599 2292
imp 2291 2293
all 2294
imp 1847 1340
imp 1991 1340
imp 1282 1865
all 2298
all 2299
imp 2300 1302
imp 2301 89
imp 2302 89
imp 252 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 1048 589
imp 2312 89
imp 2311 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
= 1889 117
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2014 2323
imp 1888 2324
imp 2325 89
imp 2318 2326
imp 2327 89
imp 2328 89
imp 2297 2329
imp 2330 89
imp 2331 89
imp 2296 2332
imp 2333 89
imp 1991 1405
= 64 589
imp 2336 89
imp 1879 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2014 1894
imp 1888 2343
imp 2344 89
imp 2342 2345
imp 2346 89
imp 2347 89
imp 2335 2348
imp 2349 89
imp 2350 89
imp 1848 2351
imp 2352 89
imp 2353 1684
imp 2334 2354
all 2355
all 2356
imp 2039 1340
= 589 0
imp 2359 1340
imp 1282 2057
all 2361
all 2362
imp 2363 1302
imp 2364 89
imp 2365 89
imp 252 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
= 1048 596
imp 2375 89
imp 2374 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2359 89
= 2081 117
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2382 2387
imp 2080 2388
imp 2389 89
imp 2381 2390
imp 2391 89
imp 2392 89
imp 2360 2393
imp 2394 89
imp 2395 89
imp 2358 2396
imp 2397 89
imp 2039 1405
imp 2359 1405
imp 1001 2057
all 2401
all 2402
imp 2403 1036
imp 2404 89
imp 2405 89
imp 252 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
= 64 596
imp 2415 89
imp 2414 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
= 2081 5
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2382 2426
imp 2080 2427
imp 2428 89
imp 2421 2429
imp 2430 89
imp 2431 89
imp 2400 2432
imp 2433 89
imp 2434 89
imp 2399 2435
imp 2436 89
imp 2437 1684
imp 2398 2438
all 2439
all 2440
all 2441
+ 800 1
= 2443 51
imp 2444 89
all 2445
imp 2446 89
imp 2447 1340
v n14
* 5 2449
s 2450
+ 2451 1
= 2452 278
imp 2453 89
all 2454
imp 2455 89
+ 283 2450
= 132 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 271 2464
imp 1282 2465
all 2466
all 2467
imp 2468 1302
imp 2469 89
imp 2470 89
imp 252 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 1533
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 237 800
imp 2485 89
all 2486
imp 2487 89
* 800 1
= 2489 117
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 1543 2494
imp 2488 2495
imp 2496 89
imp 2484 2497
imp 2498 89
imp 2499 89
imp 1500 2500
imp 2501 89
imp 2502 89
imp 2448 2503
imp 2504 89
imp 2447 1405
imp 1001 2465
all 2507
all 2508
imp 2509 1036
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
imp 2520 1578
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
= 2489 5
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 1543 2530
imp 2488 2531
imp 2532 89
imp 2525 2533
imp 2534 89
imp 2535 89
imp 1562 2536
imp 2537 89
imp 2538 89
imp 2506 2539
imp 2540 89
imp 2541 1684
imp 2505 2542
all 2543
all 2544
all 2545
all 2546
spec 1691 117 1778
spec 2547 17 2548
spec 2442 1 2549
spec 2357 5 2550
spec 2295 0 2551
spec 2251 17 2552
mp 1717 2553 1778
refl 0
law 2555
intro 2556
mp 2159 1778 2557
mp 2160 1778 2557
imp 256 1017
all 2560
all 2561
imp 2562 296
imp 2563 89
imp 2564 89
imp 252 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
* 51 17
= 2574 17
imp 2575 89
imp 2573 2576
imp 2577 89
spec 2179 51 1778
mp 2573 1778 2142
spec 56 17 1778
mp 2575 2580 2581
intro 2582
mp 2578 2579 2583
intro 2584
mp 2181 1778 2585
intro 1778
intro 2587
mp 2188 2586 2588
intro 2589
mp 2191 2559 2590
intro 2591
mp 2194 2558 2592
intro 2593
mp 2197 2554 2594
mp 1815 1778 2595
intro 2596
gen 2597
mp 1719 1778 2598
intro 2599
dne 2600
intro 2601
gen 2602
intro 2603
gen 2604
gen 2605
mp 1726 2158 2606
intro 2607
imp 1531 89
all 2609
imp 760 1865
all 2611
all 2612
imp 2613 854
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
imp 2624 89
all 2625
imp 2626 89
spec 912 272 1778
spec 2627 117 2628
spec 203 1 1778
= 0 1
imp 2631 89
imp 322 2632
spec 194 0 1778
spec 2633 1 2634
imp 1847 1499
imp 1991 1499
= 174 1239
imp 2638 89
all 2639
imp 2640 89
imp 2641 1865
all 2642
all 2643
s 767
* 2645 5
s 2646
= 742 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 117
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2644 2661
imp 2662 89
imp 2663 89
imp 252 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
= 2268 589
imp 2673 89
imp 2672 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
= 1889 132
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2014 2684
imp 1888 2685
imp 2686 89
imp 2679 2687
imp 2688 89
imp 2689 89
imp 2637 2690
imp 2691 89
imp 2692 89
imp 2636 2693
imp 2694 89
imp 2039 1991
imp 2359 1991
= 174 1501
imp 2698 89
all 2699
imp 2700 89
imp 2701 2057
all 2702
all 2703
s 800
* 2705 5
s 2706
= 742 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 117
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
imp 2720 89
imp 2704 2721
imp 2722 89
imp 2723 89
imp 252 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
* 1 272
= 2733 596
imp 2734 89
imp 2732 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
= 2081 272
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2382 2745
imp 2080 2746
imp 2747 89
imp 2740 2748
imp 2749 89
imp 2750 89
imp 2697 2751
imp 2752 89
imp 2753 89
imp 2696 2754
imp 2755 89
imp 2672 322
imp 2756 2757
imp 2447 2359
= 596 0
imp 2760 2359
= 174 1849
imp 2762 89
all 2763
imp 2764 89
imp 2765 2465
all 2766
all 2767
s 1239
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
= 1369 767
imp 2797 89
imp 2796 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2760 89
= 2489 17
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2804 2809
imp 2488 2810
imp 2811 89
imp 2803 2812
imp 2813 89
imp 2814 89
imp 2761 2815
imp 2816 89
imp 2817 89
imp 2759 2818
imp 2819 89
imp 2732 322
imp 2820 2821
all 2822
+ 1239 1
= 2824 51
imp 2825 89
all 2826
imp 2827 89
imp 2828 1223
= 767 0
imp 2830 1223
v n15
* 5 2832
s 2833
+ 2834 1
= 2835 278
imp 2836 89
all 2837
imp 2838 89
+ 283 2833
= 132 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
imp 271 2847
imp 1170 2848
all 2849
all 2850
imp 2851 1357
imp 2852 89
imp 2853 89
imp 252 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
= 1369 800
imp 2863 89
imp 2862 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
= 237 1239
imp 2870 89
all 2871
imp 2872 89
imp 2830 89
* 1239 1
= 2875 17
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2874 2880
imp 2873 2881
imp 2882 89
imp 2869 2883
imp 2884 89
imp 2885 89
imp 2831 2886
imp 2887 89
imp 2888 89
imp 2829 2889
imp 2890 89
imp 2520 322
imp 2891 2892
all 2893
all 2894
+ 1501 1
= 2896 51
imp 2897 89
all 2898
imp 2899 89
imp 2900 1223
v n16
* 5 2902
s 2903
+ 2904 1
= 2905 278
imp 2906 89
all 2907
imp 2908 89
+ 283 2903
= 132 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 271 2917
imp 1170 2918
all 2919
all 2920
imp 2921 1357
imp 2922 89
imp 2923 89
imp 252 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 1371
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
= 237 1501
imp 2938 89
all 2939
imp 2940 89
* 1501 1
= 2942 17
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 1377 2947
imp 2941 2948
imp 2949 89
imp 2937 2950
imp 2951 89
imp 2952 89
imp 1341 2953
imp 2954 89
imp 2955 89
imp 2901 2956
imp 2957 89
imp 1001 2848
all 2959
all 2960
imp 2961 1036
imp 2962 89
imp 2963 89
imp 252 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 322
imp 2958 2973
all 2974
all 2975
all 2976
spec 1682 589 1778
spec 2977 272 2978
spec 2895 132 2979
spec 2823 117 2980
spec 2758 1 2981
mp 2695 2982 1778
mp 1531 2983 1778
mp 322 2635 2984
refl 1
law 2986
subst 1721 1 0 1778 2987
mp 2631 2985 2988
intro 2989
mp 197 2630 2990
= 132 17
* 132 198
= 2993 225
* 272 198
* 117 198
= 2995 2996
= 272 117
imp 2997 2998
* 589 198
= 3000 226
= 589 5
imp 3001 3002
all 3003
spec 234 132 1778
spec 3004 17 3005
spec 2999 1 3006
= 1273 331
* 272 17
= 3009 1
* 5 132
* 17 272
= 3012 1
= 596 1
* 5 17
= 1 426
= 331 1048
spec 66 17 1778
spec 3017 5 3018
refl 69
law 3020
subst 3016 69 3015 3019 3021
* 17 117
= 1 3023
imp 1995 1189
imp 3025 89
imp 3026 89
imp 252 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2447 1499
imp 2760 1499
imp 2641 2465
all 3038
all 3039
imp 3040 2661
imp 3041 89
imp 3042 89
imp 252 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 2268 767
imp 3052 89
imp 3051 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
= 2489 132
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 2804 3063
imp 2488 3064
imp 3065 89
imp 3058 3066
imp 3067 89
imp 3068 89
imp 3037 3069
imp 3070 89
imp 3071 89
imp 3036 3072
imp 3073 89
imp 2374 2375
imp 3074 3075
imp 2828 1991
imp 2830 1991
imp 2701 2848
all 3079
all 3080
imp 3081 2721
imp 3082 89
imp 3083 89
imp 252 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 2864
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 2883
imp 3098 89
imp 3099 89
imp 3078 3100
imp 3101 89
imp 3102 89
imp 3077 3103
imp 3104 89
= 64 767
imp 3051 3106
imp 3105 3107
all 3108
= 800 0
imp 3110 1223
= 1369 1239
imp 3112 89
imp 2932 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3110 89
imp 3119 2947
imp 2941 3120
imp 3121 89
imp 3118 3122
imp 3123 89
imp 3124 89
imp 3111 3125
imp 3126 89
imp 3127 89
imp 2901 3128
imp 3129 89
= 64 800
imp 2972 3131
imp 3130 3132
all 3133
all 3134
+ 1849 1
= 3136 51
imp 3137 89
all 3138
imp 3139 89
imp 3140 1223
v n17
* 5 3142
s 3143
+ 3144 1
= 3145 278
imp 3146 89
all 3147
imp 3148 89
+ 283 3143
= 132 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 271 3157
imp 1170 3158
all 3159
all 3160
imp 3161 1357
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
imp 3172 1371
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
= 237 1849
imp 3178 89
all 3179
imp 3180 89
* 1849 1
= 3182 17
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 1377 3187
imp 3181 3188
imp 3189 89
imp 3177 3190
imp 3191 89
imp 3192 89
imp 1341 3193
imp 3194 89
imp 3195 89
imp 3141 3196
imp 3197 89
imp 1001 2918
all 3199
all 3200
imp 3201 1036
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
imp 3212 1270
imp 3198 3213
all 3214
all 3215
all 3216
spec 1399 596 1778
spec 3217 589 3218
spec 3135 117 3219
spec 3109 17 3220
spec 3076 5 3221
mp 2398 3222 1778
imp 588 2057
all 3224
all 3225
+ 640 1
= 3227 2113
imp 3228 89
all 3229
imp 3230 89
+ 2118 272
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 3226 3240
imp 3241 89
imp 3242 89
imp 252 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
* 1 589
= 3252 767
imp 3253 89
imp 2796 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
= 2489 589
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 2804 3264
imp 2488 3265
imp 3266 89
imp 3259 3267
imp 3268 89
imp 3269 89
imp 2761 3270
imp 3271 89
imp 3272 89
imp 2759 3273
imp 3274 89
imp 3106 89
imp 3051 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 2804 2530
imp 2488 3282
imp 3283 89
imp 3281 3284
imp 3285 89
imp 3286 89
imp 3037 3287
imp 3288 89
imp 3289 89
imp 3036 3290
imp 3291 89
= 589 132
imp 3292 3293
imp 3275 3294
imp 2828 2760
imp 2830 2760
= 174 2041
imp 3298 89
all 3299
imp 3300 89
imp 3301 2848
all 3302
all 3303
s 1501
* 3305 5
s 3306
= 742 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 117
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 89
imp 3304 3321
imp 3322 89
imp 3323 89
imp 252 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
* 1 596
= 3333 800
imp 3334 89
imp 3332 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
= 2875 596
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 2874 3345
imp 2873 3346
imp 3347 89
imp 3340 3348
imp 3349 89
imp 3350 89
imp 3297 3351
imp 3352 89
imp 3353 89
imp 3296 3354
imp 3355 89
imp 2828 1405
imp 2830 1405
imp 3131 89
imp 2972 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
= 2875 5
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 2874 3369
imp 2873 3370
imp 3371 89
imp 3364 3372
imp 3373 89
imp 3374 89
imp 3358 3375
imp 3376 89
imp 3377 89
imp 3357 3378
imp 3379 89
= 596 5
imp 3380 3381
imp 3356 3382
all 3383
imp 2900 2830
imp 3110 2830
= 174 2449
imp 3387 89
all 3388
imp 3389 89
imp 3390 2918
all 3391
all 3392
s 1849
* 3394 5
s 3395
= 742 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 117
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
imp 3409 89
imp 3393 3410
imp 3411 89
imp 3412 89
imp 252 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
= 1048 1239
imp 3422 89
imp 3421 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
= 2942 117
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3119 3433
imp 2941 3434
imp 3435 89
imp 3428 3436
imp 3437 89
imp 3438 89
imp 3386 3439
imp 3440 89
imp 3441 89
imp 3385 3442
imp 3443 89
imp 2900 1405
imp 3110 1405
= 64 1239
imp 3447 89
imp 3212 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 2942 5
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3119 3458
imp 2941 3459
imp 3460 89
imp 3453 3461
imp 3462 89
imp 3463 89
imp 3446 3464
imp 3465 89
imp 3466 89
imp 3445 3467
imp 3468 89
= 767 5
imp 3469 3470
imp 3444 3471
all 3472
all 3473
imp 3140 1340
= 1239 0
imp 3476 1340
imp 1282 3158
all 3478
all 3479
imp 3480 1302
imp 3481 89
imp 3482 89
imp 252 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
= 1048 1501
imp 3492 89
imp 3491 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3476 89
= 3182 117
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3499 3504
imp 3181 3505
imp 3506 89
imp 3498 3507
imp 3508 89
imp 3509 89
imp 3477 3510
imp 3511 89
imp 3512 89
imp 3475 3513
imp 3514 89
imp 3140 1405
imp 3476 1405
imp 1001 3158
all 3518
all 3519
imp 3520 1036
imp 3521 89
imp 3522 89
imp 252 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
= 64 1501
imp 3532 89
imp 3531 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 3182 5
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3499 3543
imp 3181 3544
imp 3545 89
imp 3538 3546
imp 3547 89
imp 3548 89
imp 3517 3549
imp 3550 89
imp 3551 89
imp 3516 3552
imp 3553 89
imp 3554 1600
imp 3515 3555
all 3556
all 3557
all 3558
+ 2041 1
= 3560 51
imp 3561 89
all 3562
imp 3563 89
imp 3564 1340
v n18
* 5 3566
s 3567
+ 3568 1
= 3569 278
imp 3570 89
all 3571
imp 3572 89
+ 283 3567
= 132 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3573 3579
imp 3580 89
imp 271 3581
imp 1282 3582
all 3583
all 3584
imp 3585 1302
imp 3586 89
imp 3587 89
imp 252 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 1533
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
= 237 2041
imp 3602 89
all 3603
imp 3604 89
* 2041 1
= 3606 117
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 1543 3611
imp 3605 3612
imp 3613 89
imp 3601 3614
imp 3615 89
imp 3616 89
imp 1500 3617
imp 3618 89
imp 3619 89
imp 3565 3620
imp 3621 89
imp 3564 1405
imp 1001 3582
all 3624
all 3625
imp 3626 1036
imp 3627 89
imp 3628 89
imp 252 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 1578
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 3606 5
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 1543 3647
imp 3605 3648
imp 3649 89
imp 3642 3650
imp 3651 89
imp 3652 89
imp 1562 3653
imp 3654 89
imp 3655 89
imp 3623 3656
imp 3657 89
imp 3658 1600
imp 3622 3659
all 3660
all 3661
all 3662
all 3663
spec 1607 596 1778
spec 3664 589 3665
spec 3559 272 3666
spec 3474 132 3667
spec 3384 117 3668
spec 3295 17 3669
mp 2756 3670 1778
mp 2398 3671 1778
subst 3251 272 117 3672 1778
mp 3035 3223 3673
refl 3015
law 3675
subst 3024 3015 589 3674 3676
subst 3014 3015 69 3022 3677
= 639 2647
imp 3679 89
all 3680
imp 3681 89
+ 2652 132
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3682 3688
imp 3689 89
imp 3690 89
imp 2644 3691
imp 3692 89
imp 3693 89
imp 252 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 2732 2734
imp 3275 3703
imp 3332 2864
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 2883
imp 3710 89
imp 3711 89
imp 3297 3712
imp 3713 89
imp 3714 89
imp 3296 3715
imp 3716 89
imp 2796 3106
imp 3717 3718
all 3719
spec 3135 272 3219
spec 3720 132 3721
spec 3704 5 3722
mp 2756 3723 1778
mp 3702 3724 1778
subst 3013 589 69 3678 3725
= 1273 2733
spec 66 132 1778
spec 3727 5 3728
subst 3010 3011 69 3726 3729
subst 3008 5 198 1778 3730
mp 2994 3007 3731
mp 2992 1778 3732
intro 3733
gen 3734
mp 201 2991 3735
intro 3736
dne 3737
mp 1600 1778 3738
intro 3739
gen 3740
mp 2610 2629 3741
intro 3742
dne 3743
intro 3744
intro 3745
gen 3746
gen 3747
gen 3748
gen 3749
gen 3750
gen 3751
mp 1692 2608 3752
intro 3753
imp 1368 322
imp 760 1517
all 3756
all 3757
imp 3758 854
imp 3759 89
imp 3760 89
imp 252 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 322
all 3770
= 309 272
imp 3772 89
all 3773
imp 3774 89
spec 1675 132 1778
= 0 132
imp 3777 89
= 2 272
imp 3779 89
all 3780
imp 3781 89
imp 2632 322
imp 102 3783
spec 215 0 1778
spec 3784 132 3785
spec 102 132 1778
mp 3782 3786 3787
subst 196 0 132 1778 2556
mp 1499 1778 3789
intro 3790
mp 3778 3788 3791
mp 3775 3776 3792
spec 3771 17 3793
spec 3755 1 3794
mp 1214 3795 1778
mp 322 1778 3796
intro 3797
imp 2236 970
spec 972 132 1778
spec 3799 1 3800
imp 588 1255
all 3802
all 3803
= 639 2113
imp 3805 89
all 3806
imp 3807 89
+ 2118 132
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3816 89
imp 3804 3817
imp 3818 89
imp 3819 89
imp 252 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 1531 1578
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 1591
imp 3834 89
imp 3835 89
imp 1500 3836
imp 3837 89
imp 3838 89
imp 1498 3839
imp 3840 89
imp 3841 1498
imp 2353 1848
all 3843
imp 2414 1408
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 1224 2426
imp 2080 3850
imp 3851 89
imp 3849 3852
imp 3853 89
imp 3854 89
imp 1407 3855
imp 3856 89
imp 3857 89
imp 2399 3858
imp 3859 89
imp 3860 2399
all 3861
all 3862
spec 1491 132 1778
spec 3863 117 3864
spec 3844 17 3865
spec 3842 5 3866
mp 1393 3867 1778
= 1 272
refl 132
law 3870
subst 3869 132 0 1778 3871
spec 102 51 1778
subst 1789 0 132 3872 3873
mp 1338 3868 3874
subst 3828 17 0 3875 1778
mp 2174 3801 3876
subst 1721 1 51 3877 2987
spec 313 0 1778
subst 322 51 1 3878 3879
mp 322 1778 3880
intro 3881
mp 1543 3798 3882
intro 3883
dne 3884
intro 3885
intro 3886
gen 3887
gen 3888
gen 3889
gen 3890
gen 3891
mp 1683 3754 3892
intro 3893
imp 997 322
all 3895
imp 1673 3896
all 3897
imp 969 322
all 3899
ind 1673
imp 256 850
all 3902
all 3903
imp 3904 958
imp 3905 89
imp 3906 89
imp 252 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 970
spec 972 5 1778
spec 3916 1 3917
mp 969 3918 1778
subst 1721 1 51 3919 2987
spec 97 51 1778
subst 322 51 1 3920 3921
intro 3922
gen 3923
mp 3900 3901 3924
= 174 1286
imp 3926 89
all 3927
imp 3928 89
imp 3929 1017
all 3930
all 3931
s 640
* 3933 5
s 3934
= 742 3935
imp 3936 89
all 3937
imp 3938 89
* 1 3935
+ 3940 117
= 17 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3939 3946
imp 3947 89
imp 3948 89
imp 3932 3949
imp 3950 89
imp 3951 89
imp 252 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 1173 1357
imp 3961 89
imp 3962 89
imp 252 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
= 5 2268
imp 3972 89
imp 3971 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3960 3978
imp 870 1105
all 3980
all 3981
imp 3982 986
imp 3983 89
imp 3984 89
imp 252 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
= 5 2733
imp 3994 89
imp 1269 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 3993 4000
all 4001
spec 1058 17 1778
spec 4002 5 4003
spec 3979 1 4004
mp 997 4005 1778
mp 1049 1778 1778
intro 4007
intro 4008
mp 1051 1778 4009
intro 4010
dne 4011
subst 1727 5 1048 4012 2140
spec 329 1 1778
spec 328 117 4014
imp 3971 322
spec 4016 1 1778
mp 1047 1778 1778
intro 4018
intro 4019
mp 1051 1778 4020
intro 4021
dne 4022
mp 1047 4017 4023
mp 322 4015 4024
mp 437 4025 1778
subst 322 1048 5 4013 4026
mp 318 1778 4027
intro 4028
gen 4029
mp 1054 4006 4030
intro 4031
dne 4032
intro 4033
gen 4034
intro 4035
gen 4036
mp 3898 3925 4037
intro 4038
gen 4039
mp 1676 3894 4040
intro 4041
spec 1616 1 1778
spec 1615 51 4043
mp 1791 4044 1800
mp 1670 1778 4045
intro 4046
spec 1643 1 1778
spec 1642 51 4048
mp 1789 4049 1778
mp 1670 1778 4050
intro 4051
mp 1790 4047 4052
intro 4053
dne 4054
gen 4055
mp 1671 4042 4056
intro 4057
imp 1368 1819
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 1827
imp 4064 89
imp 4065 89
imp 1341 4066
imp 4067 89
imp 4068 89
imp 1339 4069
imp 4070 89
imp 4071 1339
spec 1916 5 1921
spec 4072 1 4073
mp 1434 4074 1778
mp 1404 4075 1778
mp 1405 1778 4076
intro 4077
gen 4078
mp 1611 1778 4079
intro 4080
dne 4081
intro 4082
gen 4083
intro 4084
gen 4085
gen 4086
mp 1644 4058 4087
intro 4088
spec 1630 1 1778
spec 1629 51 4090
mp 1635 4091 1778
spec 92 1 1778
mp 92 4092 4093
intro 4094
gen 4095
mp 1637 4089 4096
intro 4097
imp 1405 89
imp 357 1684
imp 126 4100
spec 219 5 1778
spec 4101 1 4102
imp 197 126
imp 921 4104
spec 1620 5 1778
spec 4105 1 4106
mp 917 4107 1778
mp 197 4108 1778
mp 113 4103 4109
spec 1620 1 1778
spec 1619 5 4111
mp 361 4112 1778
mp 4099 4113 1778
mp 209 4110 4114
mp 109 1778 4115
intro 4116
subst 109 0 5 2141 1778
intro 4118
= 48 17
imp 4120 89
all 4121
imp 4122 89
spec 1626 5 1778
subst 493 1 0 1778 1778
mp 4123 4124 4125
mp 1405 4119 4126
subst 1721 1 5 4127 2987
mp 109 1778 4128
intro 4129
mp 197 4117 4130
intro 4131
dne 4132
mp 109 1778 4133
intro 4134
subst 1684 0 1 2988 1778
intro 4136
spec 1626 1 1778
subst 361 5 0 1778 1778
mp 1625 4138 4139
mp 196 4137 4140
mp 109 1778 4141
intro 4142
mp 4099 4135 4143
intro 4144
dne 4145
intro 4146
intro 4147
gen 4148
gen 4149
mp 1631 4098 4150
intro 4151
spec 49 1 1778
* 0 5
= 1 4154
refl 48
law 4156
subst 4155 48 5 1778 4157
subst 1684 48 0 4153 4158
mp 1405 1778 4159
intro 4160
gen 4161
mp 1624 1778 4162
intro 4163
dne 4164
intro 4165
gen 4166
mp 1627 4152 4167
intro 4168
+ 153 1
= 4170 17
imp 4171 89
all 4172
imp 4173 89
= 118 153
imp 4175 89
all 4176
imp 4177 89
= 133 151
imp 4179 89
all 4180
imp 4181 89
= 152 5
imp 4183 89
all 4184
imp 4185 89
imp 4186 712
imp 4182 4187
= 1334 17
imp 4189 89
all 4190
imp 4191 89
= 1334 5
imp 4193 89
all 4194
imp 4195 89
imp 113 4196
imp 4192 4197
all 4198
spec 130 17 1778
spec 4199 70 4200
spec 4188 5 4201
* 132 5
= 133 4203
imp 4204 89
all 4205
imp 4206 89
imp 322 4207
spec 352 17 1778
spec 4208 1 4209
spec 3784 1 3785
spec 102 1 1778
mp 102 4211 4212
subst 196 0 1 1778 2556
mp 196 1778 4214
intro 4215
mp 2632 4213 4216
mp 322 4210 4217
mp 4178 4202 4218
= 153 1
imp 4220 4186
spec 115 70 1778
spec 4221 5 4222
mp 914 4223 1778
mp 4174 4219 4224
intro 4225
* 17 0
mul0 17
law 4228
= 153 331
refl 70
law 4231
subst 4230 1 0 1778 4232
subst 4220 4227 0 4229 4233
= 1 153
subst 4235 70 5 1778 4232
subst 1684 70 0 4234 4236
mp 1405 1778 4237
intro 4238
mp 197 4226 4239
mp 122 1778 4240
intro 4241
gen 4242
mp 916 1778 4243
intro 4244
dne 4245
intro 4246
intro 4247
gen 4248
gen 4249
mp 1621 4169 4250
intro 4251
imp 2249 1223
imp 1393 4253
imp 2672 2313
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 2326
imp 4260 89
imp 4261 89
imp 2637 4262
imp 4263 89
imp 4264 89
imp 2636 4265
imp 4266 89
= 132 5
imp 2353 4268
imp 4267 4269
all 4270
all 4271
imp 2437 1600
imp 2398 4273
all 4274
all 4275
all 4276
imp 2541 1600
imp 2505 4278
all 4279
all 4280
all 4281
all 4282
spec 1607 117 1778
spec 4283 17 4284
spec 4277 5 4285
spec 4272 1 4286
spec 1603 0 4287
spec 4254 17 4288
mp 1434 4289 1778
mp 2197 4290 2594
mp 1405 1778 4291
intro 4292
gen 4293
mp 1611 1778 4294
intro 4295
dne 4296
intro 4297
gen 4298
intro 4299
gen 4300
gen 4301
mp 1617 4252 4302
intro 4303
imp 1497 89
= 25 132
imp 4306 89
all 4307
imp 4308 89
= 8 272
imp 4310 89
all 4311
imp 4312 89
= 132 1
imp 4313 4314
imp 4196 4315
spec 219 117 1778
spec 4316 5 4317
= 59 589
imp 4319 89
all 4320
imp 4321 89
imp 1531 4322
all 4323
imp 4324 1319
imp 1319 4324
imp 4326 89
imp 4325 4327
all 2031
imp 2006 2336
all 4330
= 59 596
imp 4332 89
all 4333
imp 4334 89
imp 2672 4335
all 4336
= 1334 117
imp 4338 89
all 4339
imp 4340 89
imp 4337 4341
imp 4341 4337
imp 4343 89
imp 4342 4344
imp 4345 89
imp 1894 4346
imp 4331 4347
imp 2014 4348
imp 1888 4349
imp 2414 2415
all 4351
= 59 767
imp 4353 89
all 4354
imp 4355 89
imp 2732 4356
all 4357
= 1493 17
imp 4359 89
all 4360
imp 4361 89
imp 4358 4362
imp 4362 4358
imp 4364 89
imp 4363 4365
imp 4366 89
imp 2426 4367
imp 4352 4368
imp 2382 4369
imp 2080 4370
all 4371
imp 2520 1270
all 4373
imp 2796 574
all 4375
= 1843 17
imp 4377 89
all 4378
imp 4379 89
imp 4376 4380
imp 4380 4376
imp 4382 89
imp 4381 4383
imp 4384 89
imp 2530 4385
imp 4374 4386
imp 1224 4387
imp 2488 4388
all 4389
all 4390
imp 2972 1270
all 4392
imp 1282 2848
all 4394
all 4395
imp 4396 1302
imp 4397 89
imp 4398 89
imp 252 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 574
all 4408
imp 4409 1319
imp 1319 4409
imp 4411 89
imp 4410 4412
imp 4413 89
imp 3369 4414
imp 4393 4415
imp 1224 4416
imp 2873 4417
all 4418
all 4419
all 4420
spec 1332 272 1778
spec 4421 117 4422
spec 4391 132 4423
spec 4372 5 4424
spec 4350 1 4425
= 1843 5
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
= 7 596
imp 4432 89
all 4433
imp 4434 89
imp 4431 4435
spec 636 272 1778
spec 4436 51 4437
mp 4305 4438 1778
mp 1542 4426 4439
mp 1543 4440 1778
imp 2006 2337
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 2345
imp 4447 89
imp 4448 89
imp 1992 4449
imp 4450 89
imp 4451 89
imp 1990 4452
imp 4453 89
imp 4454 4331
imp 2437 4352
all 4456
imp 2520 1408
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 1224 2530
imp 2488 4463
imp 4464 89
imp 4462 4465
imp 4466 89
imp 4467 89
imp 1407 4468
imp 4469 89
imp 4470 89
imp 2506 4471
imp 4472 89
imp 4473 4374
all 4474
all 4475
spec 1439 272 1778
spec 4476 132 4477
spec 4457 5 4478
spec 4455 1 4479
mp 1599 4480 1778
mp 4329 4441 4481
imp 4454 2344
imp 2437 2428
all 4484
imp 4473 4464
all 4486
all 4487
spec 1444 272 1778
spec 4488 132 4489
spec 4485 5 4490
spec 4483 1 4491
mp 1599 4492 1778
mp 1542 4493 4439
mp 1543 4494 1778
mp 1588 4482 4495
mp 4325 1778 1778
intro 4497
intro 4498
mp 4328 4496 4499
intro 4500
dne 4501
imp 2672 2337
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 2345
imp 4508 89
imp 4509 89
imp 2637 4510
imp 4511 89
imp 4512 89
imp 2636 4513
imp 4514 89
imp 4515 4337
imp 2414 4356
all 4517
imp 2437 4518
all 4519
imp 2520 574
all 4521
imp 4473 4522
all 4523
all 4524
spec 1451 272 1778
spec 4525 132 4526
spec 4520 117 4527
spec 4516 17 4528
mp 1560 4529 1778
mp 4324 4502 4530
mp 1319 4318 4531
imp 1576 4322
all 4533
imp 4534 4309
imp 4309 4534
imp 4536 89
imp 4535 4537
imp 1531 1532
all 4539
imp 2672 2336
all 4541
imp 2006 4335
all 4543
= 118 272
imp 4545 89
all 4546
imp 4547 89
imp 4544 4548
imp 4548 4544
imp 4550 89
imp 4549 4551
imp 4552 89
imp 1894 4553
imp 4542 4554
imp 2014 4555
imp 1888 4556
imp 2374 4356
all 4558
imp 4559 1319
imp 1319 4559
imp 4561 89
imp 4560 4562
imp 4563 89
imp 2426 4564
imp 4352 4565
imp 2382 4566
imp 2080 4567
all 4568
imp 3051 574
all 4570
imp 4571 4192
imp 4192 4571
imp 4573 89
imp 4572 4574
imp 4575 89
imp 2530 4576
imp 4374 4577
imp 1224 4578
imp 2488 4579
all 4580
all 4581
spec 4421 5 4422
spec 4582 132 4583
spec 4569 117 4584
spec 4557 17 4585
mp 1542 4586 4439
mp 1543 4587 1778
imp 4515 4542
spec 4457 117 4478
spec 4589 17 4590
mp 1560 4591 1778
mp 4540 4588 4592
imp 4515 2344
spec 4485 117 4490
spec 4594 17 4595
mp 1560 4596 1778
mp 1542 4597 4439
mp 1543 4598 1778
mp 1549 4593 4599
mp 4535 1778 1778
intro 4601
intro 4602
mp 4538 4600 4603
intro 4604
dne 4605
imp 4454 4544
spec 4520 5 4527
spec 4607 1 4608
mp 1599 4609 1778
mp 4534 4606 4610
mp 4309 4532 4611
mp 1600 1778 4612
intro 4613
imp 1576 1461
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 1471 1588
imp 1542 4620
imp 4621 89
imp 4619 4622
imp 4623 89
imp 4624 89
imp 1459 4625
imp 4626 89
imp 4627 89
imp 1561 4628
imp 4629 89
imp 1458 1223
imp 2006 1461
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 1471 1894
imp 1888 4637
imp 4638 89
imp 4636 4639
imp 4640 89
imp 4641 89
imp 4631 4642
imp 4643 89
imp 4644 89
imp 1990 4645
imp 4646 89
imp 4647 1223
imp 2414 1461
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 1471 2426
imp 2080 4654
imp 4655 89
imp 4653 4656
imp 4657 89
imp 4658 89
imp 1459 4659
imp 4660 89
imp 4661 89
imp 2399 4662
imp 4663 89
imp 4664 1405
all 4665
spec 1486 272 1778
spec 4666 5 4667
spec 4648 1 4668
imp 196 1223
= 1369 5
imp 4671 89
imp 2006 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 197 2019
imp 1888 4678
imp 4679 89
imp 4677 4680
imp 4681 89
imp 4682 89
imp 4670 4683
imp 4684 89
imp 4685 89
imp 1990 4686
imp 4687 89
subst 4688 132 0 1778 1778
mp 4630 4669 4689
subst 1727 5 0 4690 2140
imp 1458 1340
= 1048 0
imp 4693 89
imp 1531 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 1471 1549
imp 1542 4700
imp 4701 89
imp 4699 4702
imp 4703 89
imp 4704 89
imp 4692 4705
imp 4706 89
imp 4707 89
imp 1498 4708
imp 4709 89
imp 1458 1499
imp 2672 1461
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 4639
imp 4717 89
imp 4718 89
imp 4711 4719
imp 4720 89
imp 4721 89
imp 2636 4722
imp 4723 89
imp 4724 1499
spec 4666 117 4667
spec 4725 17 4726
imp 196 1499
= 2268 5
imp 4729 89
imp 2672 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 197 2684
imp 1888 4736
imp 4737 89
imp 4735 4738
imp 4739 89
imp 4740 89
imp 4728 4741
imp 4742 89
imp 4743 89
imp 2636 4744
imp 4745 89
subst 4746 132 0 1778 1778
mp 4710 4727 4747
subst 4314 0 5 4691 4748
mp 1600 1778 4749
intro 4750
mp 1543 4614 4751
intro 4752
dne 4753
mp 1600 1778 4754
intro 4755
imp 4454 1990
imp 2437 2399
all 4758
imp 4473 2506
all 4760
all 4761
spec 1491 272 1778
spec 4762 132 4763
spec 4759 5 4764
spec 4757 1 4765
mp 1599 4766 1778
mp 1497 4767 1778
subst 1727 5 0 4768 2140
imp 4515 2636
spec 4759 117 4764
spec 4770 17 4771
mp 1560 4772 1778
mp 1497 4773 1778
subst 4314 0 5 4769 4774
mp 1600 1778 4775
intro 4776
mp 4305 4756 4777
intro 4778
dne 4779
intro 4780
intro 4781
gen 4782
gen 4783
gen 4784
gen 4785
gen 4786
gen 4787
mp 1608 4304 4788
intro 4789
mp 1404 1778 1778
intro 4791
mp 1425 1778 1778
intro 4793
intro 4794
mp 1427 1778 4795
intro 4796
dne 4797
mp 1425 4792 4798
intro 4799
mp 1413 1778 1778
intro 4801
intro 4802
mp 1427 1778 4803
intro 4804
dne 4805
mp 1413 4800 4806
intro 4807
mp 1428 1778 1778
intro 4809
intro 4810
mp 1430 1778 4811
intro 4812
dne 4813
mp 1428 4808 4814
intro 4815
mp 1407 1778 1778
intro 4817
intro 4818
mp 1430 1778 4819
intro 4820
dne 4821
mp 1407 4816 4822
intro 4823
mp 1431 1778 1778
intro 4825
intro 4826
mp 1433 1778 4827
intro 4828
dne 4829
mp 1431 4824 4830
intro 4831
mp 1406 1778 1778
intro 4833
intro 4834
mp 1433 1778 4835
intro 4836
dne 4837
mp 1406 4832 4838
intro 4839
mp 1434 4840 1778
intro 4841
intro 4842
gen 4843
gen 4844
gen 4845
gen 4846
mp 1492 4790 4847
intro 4848
mp 1458 1778 2556
intro 4850
mp 1474 1778 1778
intro 4852
intro 4853
mp 1476 1778 4854
intro 4855
dne 4856
mp 1474 4851 4857
intro 4858
mp 1466 1778 1778
intro 4860
intro 4861
mp 1476 1778 4862
intro 4863
dne 4864
mp 1466 4859 4865
intro 4866
mp 1477 1778 1778
intro 4868
intro 4869
mp 1479 1778 4870
intro 4871
dne 4872
mp 1477 4867 4873
intro 4874
mp 1459 1778 1778
intro 4876
intro 4877
mp 1479 1778 4878
intro 4879
dne 4880
mp 1459 4875 4881
intro 4882
mp 1480 1778 1778
intro 4884
intro 4885
mp 1482 1778 4886
intro 4887
dne 4888
mp 1480 4883 4889
intro 4890
mp 1457 1778 1778
intro 4892
intro 4893
mp 1482 1778 4894
intro 4895
dne 4896
mp 1457 4891 4897
intro 4898
mp 1483 4899 1778
intro 4900
gen 4901
gen 4902
gen 4903
mp 1487 4849 4904
intro 4905
spec 572 5 1778
imp 1368 1370
imp 1560 4908
imp 2672 2008
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 2022
imp 4915 89
imp 4916 89
imp 2637 4917
imp 4918 89
imp 4919 89
imp 2636 4920
imp 4921 89
imp 1531 1577
imp 4922 4923
all 4924
imp 2359 1223
= 1369 596
imp 4927 89
imp 2071 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 2382 2086
imp 2080 4934
imp 4935 89
imp 4933 4936
imp 4937 89
imp 4938 89
imp 4926 4939
imp 4940 89
imp 4941 89
imp 2040 4942
imp 4943 89
imp 1879 2336
imp 4944 4945
all 4946
all 4947
imp 2447 1223
imp 1170 2465
all 4950
all 4951
imp 4952 1357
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
imp 4963 1371
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 1377 2809
imp 2488 4969
imp 4970 89
imp 4968 4971
imp 4972 89
imp 4973 89
imp 1341 4974
imp 4975 89
imp 4976 89
imp 4949 4977
imp 4978 89
imp 2414 1270
imp 4979 4980
all 4981
all 4982
all 4983
spec 1399 132 1778
spec 4984 117 4985
spec 4948 17 4986
spec 4925 5 4987
spec 4909 1 4988
mp 1393 4989 1778
mp 1214 4990 1778
mp 1270 4907 4991
intro 4992
intro 4993
gen 4994
intro 4995
gen 4996
gen 4997
gen 4998
gen 4999
mp 1452 4906 5000
intro 5001
mp 1417 1778 1778
mp 1224 5003 1778
intro 5004
mp 1425 5005 4798
intro 5006
mp 1413 5007 4806
intro 5008
mp 1428 5009 4814
intro 5010
mp 1407 5011 4822
intro 5012
mp 1431 5013 4830
intro 5014
mp 1406 5015 4838
intro 5016
mp 1434 5017 1778
intro 5018
intro 5019
intro 5020
gen 5021
gen 5022
gen 5023
gen 5024
mp 1445 5002 5025
intro 5026
intro 4991
gen 5028
intro 5029
gen 5030
gen 5031
gen 5032
gen 5033
mp 1440 5027 5034
intro 5035
= 3015 132
imp 1344 1189
imp 5038 89
imp 5039 89
imp 252 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
= 639 1288
imp 5049 89
all 5050
imp 5051 89
+ 1293 132
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 5060 89
imp 1520 5061
imp 5062 89
imp 5063 89
imp 252 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 1531 109
imp 5072 5073
imp 2672 109
imp 3702 5075
all 5076
imp 2403 1072
imp 5078 89
imp 5079 89
imp 252 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 2414 109
imp 5088 5089
all 5090
all 5091
spec 1088 272 1778
spec 5092 117 5093
spec 5077 1 5094
spec 5074 5 5095
mp 1368 5096 1778
mp 5048 5097 1778
subst 1532 1 5 5098 1778
intro 5099
mp 1370 1778 1778
intro 5101
intro 5102
mp 1372 1778 5103
intro 5104
dne 5105
mp 1370 5100 5106
intro 5107
mp 1368 1778 1778
intro 5109
intro 5110
mp 1372 1778 5111
intro 5112
dne 5113
mp 1368 5108 5114
intro 5115
mp 1373 5116 1778
mp 5037 1778 5117
intro 5118
gen 5119
mp 1375 1778 5120
intro 5121
dne 5122
intro 5123
mp 1384 1778 1778
intro 5125
intro 5126
mp 1386 1778 5127
intro 5128
dne 5129
mp 1384 5124 5130
intro 5131
mp 1376 1778 1778
intro 5133
intro 5134
mp 1386 1778 5135
intro 5136
dne 5137
mp 1376 5132 5138
intro 5139
mp 1387 1778 1778
intro 5141
intro 5142
mp 1389 1778 5143
intro 5144
dne 5145
mp 1387 5140 5146
intro 5147
mp 1341 1778 1778
intro 5149
intro 5150
mp 1389 1778 5151
intro 5152
dne 5153
mp 1341 5148 5154
intro 5155
mp 1390 1778 1778
intro 5157
intro 5158
mp 1392 1778 5159
intro 5160
dne 5161
mp 1390 5156 5162
intro 5163
mp 1339 1778 1778
intro 5165
intro 5166
mp 1392 1778 5167
intro 5168
dne 5169
mp 1339 5164 5170
intro 5171
mp 1393 5172 1778
intro 5173
intro 5174
gen 5175
gen 5176
gen 5177
gen 5178
gen 5179
mp 1400 5036 5180
intro 5181
imp 1269 89
all 5183
imp 3769 89
all 5185
imp 5186 89
spec 912 132 1778
spec 5187 5 5188
imp 2641 1517
all 5190
all 5191
imp 5192 2661
imp 5193 89
imp 5194 89
imp 252 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
spec 2627 132 2628
* 17 596
* 5207 1
= 5208 272
imp 5209 89
all 5210
imp 5211 89
= 5208 3023
imp 5213 89
all 5214
imp 5215 89
* 117 767
* 5217 1
= 5218 153
imp 5219 89
all 5220
imp 5221 89
imp 5222 2425
imp 1224 5223
* 151 1
= 5225 4203
imp 5226 89
all 5227
imp 5228 89
imp 5229 917
imp 1377 5230
all 5231
spec 1233 5 1778
spec 5232 589 5233
spec 5224 17 5234
= 272 1
spec 49 17 1778
subst 4693 0 5 2141 5237
subst 3024 3015 132 1778 3676
subst 5236 3015 0 5238 5239
mp 1499 1778 5240
intro 5241
mp 4099 5235 5242
= 5218 5
imp 5244 89
all 5245
imp 5246 89
subst 5247 132 3015 5239 1778
mp 5216 5243 5248
mp 2322 1778 5249
intro 5250
= 5208 5
imp 5252 89
all 5253
imp 5254 89
= 5218 17
imp 5256 89
all 5257
imp 5258 89
imp 917 5247
imp 5259 5260
* 132 800
* 5262 1
= 5263 17
imp 5264 89
all 5265
imp 5266 89
= 5263 5
imp 5268 89
all 5269
imp 5270 89
imp 917 5271
imp 5267 5272
all 5273
spec 925 927 1778
spec 5274 1 5275
spec 5261 132 5276
= 174 2645
imp 5278 89
all 5279
imp 5280 89
imp 5281 1517
all 5282
all 5283
s 5262
+ 5285 1
s 866
* 5287 5
s 5288
= 5286 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 5262
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
imp 5302 89
imp 5284 5303
imp 5304 89
imp 5305 89
imp 252 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
= 639 589
imp 5315 89
all 5316
imp 5317 89
= 3227 596
imp 5319 89
all 5320
imp 5321 89
= 174 2705
imp 5323 89
all 5324
imp 5325 89
imp 5326 1865
all 5327
all 5328
* 272 1239
s 5330
+ 5331 1
s 1286
* 5333 5
s 5334
= 5332 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5330
= 17 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
imp 5348 89
imp 5329 5349
imp 5350 89
imp 5351 89
imp 252 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 2701 1865
all 5361
all 5362
imp 5363 2721
imp 5364 89
imp 5365 89
imp 252 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 5247
imp 5360 5375
imp 5322 5376
+ 866 1
= 5378 767
imp 5379 89
all 5380
imp 5381 89
= 174 2769
imp 5383 89
all 5384
imp 5385 89
imp 5386 2057
all 5387
all 5388
s 2645
* 5390 5
s 5391
= 639 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 132
= 17 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 5405 89
imp 5389 5406
imp 5407 89
imp 5408 89
imp 252 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 2765 2057
all 5418
all 5419
imp 5420 2785
imp 5421 89
imp 5422 89
imp 252 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 917
imp 5417 5432
imp 5382 5433
all 5434
+ 1286 1
= 5436 117
imp 5437 89
all 5438
imp 5439 89
= 174 3305
imp 5441 89
all 5442
imp 5443 89
imp 5444 2465
all 5445
all 5446
s 2705
* 5448 5
s 5449
= 639 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 132
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 89
imp 5447 5464
imp 5465 89
imp 5466 89
imp 252 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 2520 917
imp 5475 5476
imp 5440 5477
all 5478
all 5479
imp 2851 1189
imp 5481 89
imp 5482 89
imp 252 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 2972 917
imp 5491 5492
imp 137 5493
all 5494
all 5495
all 5496
spec 1221 589 1778
spec 5497 376 5498
spec 5480 272 5499
spec 5435 927 5500
spec 5377 1 5501
= 1493 132
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
spec 4436 117 4437
mp 5507 5508 1778
mp 5318 5502 5509
imp 2256 1189
imp 5511 89
imp 5512 89
imp 252 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
* 117 1239
s 5522
+ 5523 1
= 5524 5335
imp 5525 89
all 5526
imp 5527 89
+ 5340 5522
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
imp 5536 89
imp 5329 5537
imp 5538 89
imp 5539 89
imp 252 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 2311 5548
imp 760 2057
all 5550
all 5551
imp 5552 854
imp 5553 89
imp 5554 89
imp 252 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 870 2057
all 5564
all 5565
* 117 1501
s 5567
+ 5568 1
= 5569 879
imp 5570 89
all 5571
imp 5572 89
+ 884 5567
= 17 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5573 5579
imp 5580 89
imp 5581 89
imp 5566 5582
imp 5583 89
imp 5584 89
imp 252 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5563 5593
all 5594
spec 907 589 1778
spec 5595 117 5596
spec 5549 5 5597
mp 5521 5598 1778
mp 5314 5510 5599
mp 5203 5600 1778
mp 5255 5277 5601
imp 5374 4322
spec 5603 1 1778
mp 5203 5604 1778
mp 445 5602 5605
mp 5212 5251 5606
intro 5607
imp 2311 1532
spec 5609 5 1778
mp 5521 5610 1778
mp 5037 5608 5611
mp 89 1778 5612
intro 5613
gen 5614
mp 5205 5206 5615
intro 5616
dne 5617
mp 89 1778 5618
intro 5619
gen 5620
mp 5184 5189 5621
intro 5622
dne 5623
intro 5624
dne 5625
intro 5626
mp 1320 1778 5627
imp 2267 89
all 5629
spec 2627 17 2628
= 70 272
imp 5632 89
all 5633
imp 5634 89
imp 917 1422
imp 1705 5636
all 5637
spec 925 5 1778
spec 5638 1 5639
spec 923 132 5640
imp 5192 3691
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
= 1843 272
imp 5653 89
all 5654
imp 5655 89
= 3227 2707
imp 5657 89
all 5658
imp 5659 89
+ 2712 272
= 17 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
imp 5668 89
imp 5363 5669
imp 5670 89
imp 5671 89
imp 252 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 2311 921
imp 5680 5681
imp 5656 5682
= 2035 589
imp 5684 89
all 5685
imp 5686 89
= 639 2771
imp 5688 89
all 5689
imp 5690 89
+ 2776 132
= 17 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
imp 5699 89
imp 5420 5700
imp 5701 89
imp 5702 89
imp 252 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 2641 2057
all 5712
all 5713
imp 5714 2661
imp 5715 89
imp 5716 89
imp 252 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 917
imp 5711 5726
imp 5687 5727
all 5728
= 2443 117
imp 5730 89
all 5731
imp 5732 89
imp 3301 2465
all 5734
all 5735
= 639 3307
imp 5737 89
all 5738
imp 5739 89
+ 3312 132
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
imp 5748 89
imp 5736 5749
imp 5750 89
imp 5751 89
imp 252 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 5476
imp 5733 5761
all 5762
all 5763
spec 5497 272 5498
spec 5764 117 5765
spec 5729 5 5766
spec 5683 1 5767
mp 5506 5768 1778
mp 5652 5769 1778
mp 2267 5770 1778
mp 917 5641 5771
spec 443 17 1778
spec 5609 1 1778
mp 2267 5774 1778
mp 1370 5773 5775
intro 5776
mp 445 5772 5777
mp 5635 1778 5778
intro 5779
gen 5780
mp 5630 5631 5781
intro 5782
dne 5783
intro 5784
gen 5785
intro 5786
mp 1321 5628 5787
intro 5788
intro 5789
intro 5790
intro 5791
intro 5792
gen 5793
gen 5794
gen 5795
gen 5796
gen 5797
mp 1333 5182 5798
intro 5799
spec 333 1 1778
= 132 198
imp 5802 89
all 5803
spec 203 117 1778
mp 1377 5805 1778
= 153 17
* 153 198
= 5808 225
* 151 198
= 5810 2996
= 151 117
imp 5811 5812
* 1128 198
= 5814 226
= 1128 5
imp 5815 5816
all 5817
spec 234 153 1778
spec 5818 17 5819
spec 5813 1 5820
= 5225 331
* 151 272
= 5823 1
* 132 117
* 5825 5
* 17 132
* 272 132
* 5828 17
= 5829 1
spec 3727 17 3728
subst 5830 151 5827 5831 1778
* 117 132
* 5 5833
= 1 5829
* 5833 5
* 132 272
* 5837 17
= 5838 1
* 117 3011
* 132 3012
= 5841 1
* 5 117
* 5843 132
* 5827 1
* 17 1418
= 5845 5846
* 153 1
* 117 59
= 5848 5849
all 5850
spec 86 5 1778
spec 5851 117 5852
spec 5847 132 5853
* 153 132
= 5823 2733
= 1418 2268
spec 66 117 1778
spec 5857 5 5858
refl 5855
law 5860
subst 5856 153 5843 5859 5861
= 1 5823
* 132 70
= 5225 5864
* 272 5
* 5866 1
* 272 59
= 5867 5868
all 5869
spec 86 117 1778
spec 5870 5 5871
spec 5865 132 5872
subst 5863 5855 5840 5873 5861
subst 5842 5855 5844 5862 5874
subst 5842 5844 5834 5854 5875
* 117 4203
* 132 3009
= 5878 1418
refl 5877
law 5880
subst 5879 4203 3011 3729 5881
* 5837 1
* 132 1273
= 5883 5884
spec 5870 132 5871
spec 5885 5 5886
subst 5839 5877 5840 5882 5887
subst 5839 5840 5834 5876 5888
= 5829 1369
spec 3727 117 3728
refl 5826
law 5892
subst 5890 5825 5833 5891 5893
subst 5830 5836 5834 5889 5894
subst 5835 5826 5834 5895 5893
subst 5824 5844 5834 5854 5862
subst 5824 5834 5826 5896 5897
subst 5824 5826 5827 5832 5898
subst 5822 132 198 1778 5899
mp 5809 5821 5900
mp 5807 1778 5901
intro 5902
gen 5903
mp 5804 5806 5904
intro 5905
dne 5906
mp 914 5801 5907
intro 5908
mp 335 1778 5909
intro 5910
gen 5911
mp 1228 1778 5912
intro 5913
dne 5914
intro 5915
intro 5916
gen 5917
gen 5918
gen 5919
mp 1234 5800 5920
intro 5921
spec 2627 1 2628
= 3227 1288
imp 5924 89
all 5925
imp 5926 89
+ 1293 272
= 17 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5927 5933
imp 5934 89
imp 5935 89
imp 1520 5936
imp 5937 89
imp 5938 89
imp 252 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
* 589 117
s 5948
+ 5949 1
= 5950 1288
imp 5951 89
all 5952
imp 5953 89
+ 1293 5948
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 89
imp 1520 5963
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
* 596 132
s 5975
+ 5976 1
= 5977 2647
imp 5978 89
all 5979
imp 5980 89
+ 2652 5975
= 17 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 89
imp 2644 5990
imp 5991 89
imp 5992 89
imp 252 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 4203 1
imp 2672 6002
imp 6001 6003
= 639 2707
imp 6005 89
all 6006
imp 6007 89
+ 2712 132
= 17 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6008 6014
imp 6015 89
imp 6016 89
imp 2704 6017
imp 6018 89
imp 6019 89
imp 252 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 2732 109
imp 6028 6029
all 6030
imp 2509 1072
imp 6032 89
imp 6033 89
imp 252 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 2520 109
imp 6042 6043
all 6044
all 6045
spec 1088 589 1778
spec 6046 132 6047
spec 6031 331 6048
spec 6004 17 6049
imp 588 1865
all 6051
all 6052
= 5977 2113
imp 6054 89
all 6055
imp 6056 89
+ 2118 5975
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6057 6063
imp 6064 89
imp 6065 89
imp 6053 6066
imp 6067 89
imp 6068 89
imp 252 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
+ 1501 596
= 174 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 1865
all 6083
all 6084
* 596 117
s 6086
+ 6087 1
+ 800 272
s 6089
* 6090 5
s 6091
= 6088 6092
imp 6093 89
all 6094
imp 6095 89
* 1 6092
+ 6097 6086
= 17 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
imp 6105 89
imp 6085 6106
imp 6107 89
imp 6108 89
imp 252 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 1879 6117
+ 1849 589
= 174 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 2057
all 6124
all 6125
* 767 117
s 6127
+ 6128 1
+ 1239 132
s 6130
* 6131 5
s 6132
= 6129 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 6127
= 17 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
imp 6146 89
imp 6126 6147
imp 6148 89
imp 6149 89
imp 252 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 5563 6158
all 6159
= 5378 2647
imp 6161 89
all 6162
imp 6163 89
+ 2652 589
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 89
imp 5192 6173
imp 6174 89
imp 6175 89
imp 252 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 760 2465
all 6185
all 6186
imp 6187 854
imp 6188 89
imp 6189 89
imp 252 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
+ 2041 589
= 174 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 2465
all 6204
all 6205
+ 1501 132
s 6207
* 6208 5
s 6209
= 1130 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 1128
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6223 89
imp 6206 6224
imp 6225 89
imp 6226 89
imp 252 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6198 6235
all 6236
all 6237
imp 5374 6238
imp 760 2848
all 6240
all 6241
imp 6242 854
imp 6243 89
imp 6244 89
imp 252 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 1124 2848
all 6254
all 6255
imp 6256 1148
imp 6257 89
imp 6258 89
imp 252 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6253 6267
all 6268
all 6269
imp 5563 6270
all 6271
spec 1165 589 1778
spec 6272 272 6273
spec 6239 117 6274
mp 6184 6275 1778
spec 6160 5 6276
spec 6118 1 6277
mp 3769 6278 1778
subst 6077 552 132 1778 6279
mp 5974 6050 6280
mp 5947 6281 1778
= 331 331
= 1418 4203
imp 6284 89
spec 6285 1 1778
refl 331
law 6287
mp 6283 6286 6288
intro 6289
subst 1277 331 17 6282 6290
mp 2185 1778 6291
intro 6292
gen 6293
mp 5186 5923 6294
intro 6295
dne 6296
mp 335 1778 6297
intro 6298
gen 6299
mp 136 1778 6300
intro 6301
dne 6302
intro 6303
intro 6304
intro 6305
gen 6306
gen 6307
gen 6308
gen 6309
gen 6310
mp 1222 5922 6311
intro 6312
+ 767 866
= 174 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 1105
all 6319
all 6320
+ 589 638
s 6322
* 6323 5
s 6324
= 1130 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 1128
= 17 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
imp 6338 89
imp 6321 6339
imp 6340 89
imp 6341 89
imp 252 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 3993 6350
all 6351
imp 1161 6352
all 6353
imp 2562 958
imp 6355 89
imp 6356 89
imp 252 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
+ 596 0
= 174 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 1017
all 6371
all 6372
s 5825
+ 6374 1
+ 272 0
s 6376
* 6377 5
s 6378
= 6375 6379
imp 6380 89
all 6381
imp 6382 89
* 1 6379
+ 6384 5825
= 17 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
imp 6392 89
imp 6373 6393
imp 6394 89
imp 6395 89
imp 252 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6365 6404
all 6405
ind 1161
+ 767 0
= 174 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 1105
all 6413
all 6414
+ 589 0
s 6416
* 6417 5
s 6418
= 742 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 117
= 17 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
imp 6432 89
imp 6415 6433
imp 6434 89
imp 6435 89
imp 252 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
= 1 69
= 70 17
imp 2174 970
spec 972 117 1778
spec 6447 1 6448
mp 6365 6449 1778
subst 1721 1 51 6450 2987
spec 53 5 1778
subst 6446 51 1 6451 6452
refl 59
law 6454
subst 6445 59 5 6453 6455
imp 2111 3240
imp 6457 89
imp 6458 89
imp 252 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
+ 17 0
+ 117 0
= 1 6469
add0 17
law 6471
refl 6468
law 6473
subst 6470 6468 17 6472 6474
subst 6467 17 6468 6475 1778
subst 6444 5 59 6456 6476
intro 6477
gen 6478
mp 6406 6407 6479
imp 3929 1255
all 6481
all 6482
imp 6483 3949
imp 6484 89
imp 6485 89
imp 252 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
= 5 3252
imp 6495 89
imp 2267 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6494 6501
imp 870 1517
all 6503
all 6504
imp 6505 986
imp 6506 89
imp 6507 89
imp 252 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
= 5 3333
imp 6517 89
imp 1879 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6516 6523
all 6524
spec 1058 132 1778
spec 6525 5 6526
spec 6502 1 6527
mp 3993 6528 1778
+ 800 1286
= 174 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 1255
all 6535
all 6536
* 589 132
s 6538
+ 6539 1
+ 596 640
s 6541
* 6542 5
s 6543
= 6540 6544
imp 6545 89
all 6546
imp 6547 89
* 1 6544
+ 6549 6538
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6548 6555
imp 6556 89
imp 6557 89
imp 6537 6558
imp 6559 89
imp 6560 89
imp 252 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
+ 1239 2645
= 174 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 1517
all 6575
all 6576
s 6314
* 6578 5
s 6579
= 742 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 117
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
imp 6593 89
imp 6577 6594
imp 6595 89
imp 6596 89
imp 252 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
* 331 272
* 4203 589
= 6607 1
* 117 2733
* 132 927
= 6610 1418
subst 1727 5 2733 1778 2140
refl 6609
law 6613
subst 6611 2733 5 6612 6614
* 1 874
= 1 6610
= 6610 1
* 1048 272
* 3011 1
* 5 1418
= 6620 6621
spec 86 1 1778
spec 85 117 6623
spec 6622 272 6624
= 6607 3252
spec 5857 1 5858
refl 6606
law 6628
subst 6626 331 1048 6627 6629
= 1 6607
* 4203 1
* 132 59
= 6632 6633
spec 5870 1 5871
spec 6634 272 6635
subst 6631 6606 6609 6636 6629
subst 6618 6606 6619 6630 6637
subst 6618 6619 6616 6625 6638
subst 6617 6609 6616 6639 6614
subst 6608 6619 6616 6625 6630
subst 6608 6616 6609 6640 6641
subst 6608 6609 153 6615 6642
imp 588 1517
all 6644
all 6645
* 5975 800
s 6647
+ 6648 1
= 6649 2113
imp 6650 89
all 6651
imp 6652 89
+ 2118 6647
= 17 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6661 89
imp 6646 6662
imp 6663 89
imp 6664 89
imp 252 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
s 138
+ 132 173
+ 272 117
s 6676
= 6677 1
+ 17 132
+ 51 6679
+ 272 376
= 1 6681
= 6681 1
+ 51 17
+ 132 6684
+ 51 117
+ 272 6686
= 6687 1
+ 51 138
+ 51 6676
= 6690 309
+ 1 272
= 1334 6692
spec 15 132 1778
spec 6693 17 6694
refl 6689
law 6696
subst 6691 138 6679 6695 6697
+ 272 309
+ 51 1334
= 6699 6700
+ 589 8
+ 5 1493
= 6702 6703
all 6704
spec 34 132 1778
spec 6705 51 6706
spec 6701 17 6707
subst 6688 6689 6680 6698 6708
= 6681 1334
= 376 1
+ 17 51
+ 1 117
= 118 6713
spec 15 17 1778
spec 6714 51 6715
+ 117 51
= 1 6717
= 6717 1
s 6468
s 6469
= 6721 198
refl 6720
law 6723
subst 6722 6468 17 6472 6724
addS 17 0
law 6726
subst 6719 6720 173 6725 6727
refl 6712
law 6729
subst 6718 6712 173 6728 6730
subst 6711 6712 6684 6716 6731
refl 6675
law 6733
subst 6710 173 6684 6732 6734
subst 6683 6685 6680 6709 6735
subst 6682 6675 6680 6736 6734
+ 6679 51
+ 117 272
+ 6739 51
= 6740 1
+ 51 132
+ 17 6742
+ 117 309
+ 51 118
= 6744 6745
+ 132 8
+ 5 133
= 6747 6748
all 6749
spec 34 17 1778
spec 6750 51 6751
spec 6746 132 6752
+ 132 51
+ 17 6754
+ 272 51
+ 117 6756
= 6757 118
spec 6693 51 6694
refl 6755
law 6760
subst 6758 6754 6742 6759 6761
+ 6739 1
+ 117 1334
= 6763 6764
+ 132 5
+ 6766 1
= 6767 6747
all 6768
spec 23 17 1778
spec 6769 132 6770
spec 6765 51 6771
subst 6741 6755 6743 6762 6772
subst 6741 6743 6680 6753 6773
s 6679
= 1 6740
+ 6679 0
s 6777
+ 6739 0
s 6779
= 6780 198
add0 6679
law 6782
refl 6778
law 6784
subst 6781 6777 6679 6783 6785
addS 6679 0
law 6787
subst 6741 6778 6775 6786 6788
refl 6738
law 6790
subst 6776 6738 6775 6789 6791
= 6677 198
refl 6674
law 6794
subst 6793 138 6679 6695 6795
subst 6678 6775 6738 6792 6796
subst 6678 6738 6680 6774 6797
subst 6678 6680 6675 6737 6798
+ 800 596
= 174 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 1255
all 6805
all 6806
+ 596 272
s 6808
* 6809 5
s 6810
= 5950 6811
imp 6812 89
all 6813
imp 6814 89
* 1 6811
+ 6816 5948
= 17 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6815 6822
imp 6823 89
imp 6824 89
imp 6807 6825
imp 6826 89
imp 6827 89
imp 252 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
+ 1239 767
= 174 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 1517
all 6842
all 6843
s 1120
* 6845 5
s 6846
= 742 6847
imp 6848 89
all 6849
imp 6850 89
* 1 6847
+ 6852 117
= 17 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6851 6858
imp 6859 89
imp 6860 89
imp 6844 6861
imp 6862 89
imp 6863 89
imp 252 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
s 6837
= 174 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 1517
all 6878
all 6879
* 117 800
s 6881
+ 6882 1
s 6845
* 6884 5
s 6885
= 6883 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 6881
= 17 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
imp 6899 89
imp 6880 6900
imp 6901 89
imp 6902 89
imp 252 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6872 6911
imp 870 1865
all 6913
all 6914
= 5524 879
imp 6916 89
all 6917
imp 6918 89
+ 884 5522
= 17 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6919 6925
imp 6926 89
imp 6927 89
imp 6915 6928
imp 6929 89
imp 6930 89
imp 252 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 2624 6939
all 6940
spec 907 272 1778
spec 6941 138 6942
spec 6912 331 6943
= 6088 6847
imp 6945 89
all 6946
imp 6947 89
+ 6852 6086
= 17 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
imp 6956 89
imp 6844 6957
imp 6958 89
imp 6959 89
imp 252 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 2267 6968
spec 6969 1 1778
mp 1269 6970 1778
mp 6836 6944 6971
subst 6673 6674 6675 6799 6972
subst 6605 6606 153 6643 6973
intro 6974
mp 3994 1778 1778
intro 6976
intro 6977
mp 3996 1778 6978
intro 6979
dne 6980
mp 3994 6975 6981
intro 6982
mp 1269 1778 1778
intro 6984
intro 6985
mp 3996 1778 6986
intro 6987
dne 6988
mp 1269 6983 6989
intro 6990
mp 3997 6991 1778
mp 6569 1778 6992
intro 6993
gen 6994
mp 3999 6529 6995
intro 6996
dne 6997
intro 6998
gen 6999
intro 7000
gen 7001
mp 6354 6480 7002
intro 7003
gen 7004
gen 7005
gen 7006
mp 1166 6313 7007
intro 7008
= 639 3935
imp 7010 89
all 7011
imp 7012 89
+ 3940 132
= 17 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7013 7019
imp 7020 89
imp 7021 89
imp 3932 7022
imp 7023 89
imp 7024 89
imp 252 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 3960 109
imp 7033 7034
all 7035
all 7036
imp 1087 7037
all 7038
= 639 239
imp 7040 89
all 7041
imp 7042 89
+ 244 132
= 17 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
imp 7051 89
imp 3904 7052
imp 7053 89
imp 7054 89
imp 252 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 3915 109
imp 7063 7064
all 7065
all 7066
ind 1087
imp 6365 970
spec 972 17 1778
spec 7069 1 7070
mp 3915 7071 1778
subst 1721 1 51 7072 2987
spec 7069 5 7070
mp 7063 7074 1778
subst 1684 51 1 7073 7075
intro 7076
intro 7077
gen 7078
gen 7079
mp 7067 7068 7080
= 17 2268
imp 7082 89
imp 3971 7083
imp 7084 89
imp 7085 89
all 7086
imp 5281 1105
all 7088
all 7089
= 742 5289
imp 7091 89
all 7092
imp 7093 89
+ 5294 117
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
imp 7102 89
imp 7090 7103
imp 7104 89
imp 7105 89
imp 252 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 1313 3995
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7114 7119
imp 870 1255
all 7121
all 7122
imp 7123 986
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
imp 1576 6496
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7134 7139
all 7140
spec 1058 117 1778
spec 7141 17 7142
spec 7120 5 7143
mp 7033 7144 1778
= 17 2733
imp 7146 89
imp 1313 7147
imp 7148 89
imp 7149 89
all 7150
= 639 5289
imp 7152 89
all 7153
imp 7154 89
+ 5294 132
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 89
imp 7090 7164
imp 7165 89
imp 7166 89
imp 252 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 5326 1255
all 7176
all 7177
= 742 5335
imp 7179 89
all 7180
imp 7181 89
+ 5340 117
= 17 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7182 7188
imp 7189 89
imp 7190 89
imp 7178 7191
imp 7192 89
imp 7193 89
imp 252 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 5203 6496
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7202 7207
spec 6525 117 6526
spec 7208 5 7209
mp 7175 7210 1778
= 117 17
* 17 589
= 7213 1
mp 7146 1778 1778
intro 7215
intro 7216
mp 7148 1778 7217
intro 7218
dne 7219
refl 17
law 7221
subst 1836 17 2733 7220 7222
= 7213 3252
imp 1285 5061
imp 7225 89
imp 7226 89
imp 252 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
= 3227 2647
imp 7236 89
all 7237
imp 7238 89
+ 2652 272
= 17 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
imp 7247 89
imp 5192 7248
imp 7249 89
imp 7250 89
imp 252 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 5203 1684
imp 7259 7260
imp 5363 6017
imp 7262 89
imp 7263 89
imp 252 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 5374 109
imp 7272 7273
all 7274
spec 7275 5 1778
spec 7261 1 7276
= 117 273
imp 7278 89
imp 7235 7279
mp 7235 1778 1778
intro 7281
intro 7282
mp 7280 1778 7283
intro 7284
dne 7285
mp 7235 7277 7286
mp 1313 1778 1778
intro 7288
intro 7289
mp 7148 1778 7290
intro 7291
dne 7292
mp 1313 7287 7293
refl 273
law 7295
subst 7224 5 1 7294 7296
subst 7214 2733 17 7223 7297
mp 7278 1778 1778
intro 7299
intro 7300
mp 7280 1778 7301
intro 7302
dne 7303
subst 4314 273 17 7298 7304
mp 7212 1778 7305
intro 7306
gen 7307
mp 7151 7211 7308
intro 7309
dne 7310
mp 37 1778 7311
intro 7312
gen 7313
mp 7087 7145 7314
intro 7315
dne 7316
intro 7317
intro 7318
gen 7319
gen 7320
intro 7321
gen 7322
mp 7039 7081 7323
gen 7324
mp 1089 7009 7325
intro 7326
imp 7087 89
= 117 2733
imp 7329 89
imp 1313 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
* 640 17
s 7336
= 7 7337
imp 7338 89
all 7339
imp 7340 89
* 1 7337
+ 7342 5
= 117 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7341 7348
imp 7349 89
imp 7350 89
all 7351
= 272 264
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 262 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
all 7362
spec 413 5 1778
spec 7363 1 7364
spec 411 117 7365
= 132 3252
imp 7367 89
imp 5203 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
spec 7371 1 1778
= 132 245
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 243 7379
imp 7380 89
= 589 264
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 262 7386
imp 7387 89
= 589 1097
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 1096 7393
imp 7394 89
imp 7388 7395
imp 1170 7396
all 7397
all 7398
= 174 1175
imp 7400 89
all 7401
imp 7402 89
+ 1180 17
= 132 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7403 7409
imp 7410 89
imp 7411 89
imp 7399 7412
imp 7413 89
imp 7414 89
imp 7381 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
spec 1311 17 1778
s 2574
= 237 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 51
= 117 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
* 276 132
s 7436
= 1004 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 1002
= 272 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
imp 824 7450
imp 1001 7451
all 7452
all 7453
imp 7454 7351
imp 7455 89
imp 7456 89
imp 7435 7457
imp 7458 89
spec 7418 5 1778
mp 7435 1778 1778
= 742 2645
imp 7462 89
all 7463
imp 7464 89
= 7 461
imp 7466 89
all 7467
imp 7468 89
* 1 461
+ 7470 5
= 589 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
s 376
* 7479 272
s 7480
= 1092 7481
imp 7482 89
all 7483
imp 7484 89
* 1 7481
+ 7486 1090
= 589 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7485 7492
imp 7493 89
imp 7478 7494
imp 7465 7495
* 276 589
s 7497
= 1242 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 1240
= 596 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
imp 605 7511
imp 5326 7512
all 7513
spec 7514 5 1778
spec 7496 1 7515
= 1843 1286
imp 7517 89
all 7518
imp 7519 89
= 742 767
imp 7521 89
all 7522
imp 7523 89
= 2035 5
imp 7525 89
all 7526
imp 7527 89
= 742 5
imp 7529 89
all 7530
imp 7531 89
imp 7528 7532
imp 7524 7533
= 639 17
imp 7535 89
all 7536
imp 7537 89
= 639 5
imp 7539 89
all 7540
imp 7541 89
imp 113 7542
imp 7538 7543
all 7544
spec 130 6 1778
spec 7545 589 7546
spec 7534 866 7547
mp 1001 7548 1778
spec 107 589 1778
mp 7520 7549 7550
mp 3929 7516 7551
mp 824 7552 1778
intro 7553
intro 7554
gen 7555
gen 7556
mp 7454 1778 7557
mp 7350 7558 1778
intro 7559
mp 7456 7461 7560
intro 7561
mp 7459 7460 7562
intro 7563
mp 7420 7421 7564
intro 7565
mp 1313 1778 7566
* 3933 17
s 7568
= 929 7569
imp 7570 89
all 7571
imp 7572 89
* 1 7569
+ 7574 927
= 117 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7573 7580
imp 7581 89
= 639 7569
imp 7583 89
all 7584
imp 7585 89
+ 7574 132
= 117 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7586 7592
imp 7593 89
* 5287 117
s 7595
= 3227 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 272
= 132 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
= 7 7596
imp 7610 89
all 7611
imp 7612 89
+ 7601 5
= 132 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7613 7619
imp 7620 89
imp 7621 4314
imp 7609 7622
* 5333 132
s 7624
= 174 7625
imp 7626 89
all 7627
imp 7628 89
* 1 7625
+ 7630 17
= 272 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7629 7636
imp 7637 89
= 7 7625
imp 7639 89
all 7640
imp 7641 89
+ 7630 5
= 272 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 109
imp 7638 7651
all 7652
= 174 461
imp 7654 89
all 7655
imp 7656 89
+ 7470 17
= 589 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7657 7663
imp 7664 89
imp 7478 109
imp 7665 7666
all 7667
all 7668
= 596 539
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 537 7674
imp 7675 89
= 596 694
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 693 7681
imp 7682 89
imp 7683 109
imp 7676 7684
all 7685
all 7686
all 7687
spec 707 17 1778
spec 7688 5 7689
spec 7669 638 7690
spec 7653 117 7691
spec 7623 2733 7692
mp 7594 7693 1778
= 3227 640
imp 7695 89
all 7696
imp 7697 89
= 5378 866
imp 7699 89
all 7700
imp 7701 89
* 866 117
s 7703
= 7 7704
imp 7705 89
all 7706
imp 7707 89
* 1 7704
+ 7709 5
= 132 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 7708 7715
imp 7716 89
= 837 7596
imp 7718 89
all 7719
imp 7720 89
+ 7601 835
= 132 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7721 7727
imp 7728 89
imp 7717 7729
imp 7702 7730
imp 3929 7451
all 7732
spec 7733 132 1778
spec 7731 1 7734
spec 97 638 1778
mp 7698 7735 7736
mp 7350 7737 1778
mp 7582 7694 7738
mp 7329 7567 7739
intro 7740
mp 7332 7374 7741
intro 7742
mp 7373 1778 7743
intro 7744
gen 7745
mp 7352 7366 7746
intro 7747
dne 7748
intro 7749
mp 985 1778 1778
intro 7751
intro 7752
mp 987 1778 7753
intro 7754
dne 7755
mp 985 7750 7756
intro 7757
mp 873 1778 1778
intro 7759
intro 7760
mp 987 1778 7761
intro 7762
dne 7763
mp 873 7758 7764
intro 7765
mp 988 1778 1778
intro 7767
intro 7768
mp 990 1778 7769
intro 7770
dne 7771
mp 988 7766 7772
intro 7773
mp 252 1778 1778
intro 7775
intro 7776
mp 990 1778 7777
intro 7778
dne 7779
mp 252 7774 7780
intro 7781
mp 991 7782 1778
mp 7335 1778 7783
intro 7784
gen 7785
mp 993 1778 7786
intro 7787
dne 7788
mp 7328 1778 7789
intro 7790
gen 7791
mp 996 1778 7792
intro 7793
dne 7794
intro 7795
gen 7796
gen 7797
gen 7798
mp 1059 7327 7799
intro 7800
= 5 51
= 17 51
= 639 7422
imp 7804 89
all 7805
imp 7806 89
+ 7427 132
= 117 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7807 7813
imp 7814 89
= 7 7422
imp 7816 89
all 7817
imp 7818 89
+ 7427 5
= 117 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 7827 2292
imp 7815 7828
* 51 117
s 7830
= 174 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 17
= 132 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
= 7 7831
imp 7845 89
all 7846
imp 7847 89
+ 7836 5
= 132 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7848 7854
imp 7855 89
imp 7856 109
imp 7844 7857
all 7858
= 589 539
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 537 7864
imp 7865 89
= 589 694
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 693 7871
imp 7872 89
imp 7873 109
imp 7866 7874
all 7875
all 7876
all 7877
spec 707 5 1778
spec 7878 1 7879
spec 705 0 7880
spec 7859 17 7881
spec 7829 51 7882
mp 957 7883 1778
mp 252 7884 1778
intro 7885
mp 957 1778 1778
intro 7887
intro 7888
mp 959 1778 7889
intro 7890
dne 7891
mp 957 7886 7892
intro 7893
mp 945 1778 1778
intro 7895
intro 7896
mp 959 1778 7897
intro 7898
dne 7899
mp 945 7894 7900
intro 7901
mp 960 1778 1778
intro 7903
intro 7904
mp 962 1778 7905
intro 7906
dne 7907
mp 960 7902 7908
intro 7909
mp 962 1778 7777
intro 7911
dne 7912
mp 252 7910 7913
intro 7914
mp 963 7915 1778
mp 7803 1778 7916
intro 7917
gen 7918
mp 965 1778 7919
intro 7920
dne 7921
mp 7802 1778 7922
intro 7923
gen 7924
mp 968 1778 7925
intro 7926
dne 7927
intro 7928
gen 7929
gen 7930
mp 973 7801 7931
intro 7932
= 6633 17
spec 2206 59 1778
* 272 69
= 7936 1
* 3009 5
= 7938 1
= 7938 64
refl 6632
law 7941
subst 7940 4203 117 1778 7942
subst 7939 331 17 1778 7943
= 1 7938
* 3009 1
* 272 70
= 7946 7947
* 589 5
* 7949 1
* 589 59
= 7950 7951
all 7952
spec 86 132 1778
spec 7953 5 7954
spec 7948 1 7955
subst 7945 6632 6633 7956 7942
subst 7937 6632 17 7944 7957
mp 7934 7935 7958
intro 7959
mp 2208 1778 7960
intro 7961
gen 7962
mp 334 1778 7963
intro 7964
dne 7965
mp 1705 1778 7966
intro 7967
gen 7968
mp 334 1778 7969
intro 7970
dne 7971
intro 7972
intro 7973
gen 7974
gen 7975
gen 7976
mp 926 7933 7977
intro 7978
imp 997 89
all 7980
imp 7981 89
imp 911 7982
all 7983
imp 969 89
all 7985
imp 7986 89
ind 911
spec 7985 51 1778
spec 307 1 1778
mp 307 7989 7990
intro 7991
mp 7987 7988 7992
imp 3960 89
all 7994
imp 7995 89
spec 7994 1369 1778
* 117 589
s 7998
+ 7999 1
= 8000 3935
imp 8001 89
all 8002
imp 8003 89
+ 3940 7998
= 17 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
imp 8012 89
imp 3932 8013
imp 8014 89
imp 8015 89
imp 252 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 1047 8024
* 117 596
s 8026
+ 8027 1
= 8028 879
imp 8029 89
all 8030
imp 8031 89
+ 884 8026
= 17 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
imp 8040 89
imp 3982 8041
imp 8042 89
imp 8043 89
imp 252 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 1119 8052
all 8053
spec 907 17 1778
spec 8054 5 8055
spec 8025 1 8056
mp 865 8057 1778
mp 904 7997 8058
intro 8059
mp 7996 1778 8060
intro 8061
gen 8062
mp 910 1778 8063
intro 8064
dne 8065
intro 8066
gen 8067
mp 7984 7993 8068
gen 8069
mp 913 7979 8070
intro 8071
* 132 589
s 8073
+ 8074 1
= 8075 3935
imp 8076 89
all 8077
imp 8078 89
+ 3940 8073
= 17 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8079 8085
imp 8086 89
imp 8087 89
imp 3932 8088
imp 8089 89
imp 8090 89
imp 252 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
* 272 596
s 8100
+ 8101 1
= 8102 5289
imp 8103 89
all 8104
imp 8105 89
+ 5294 8100
= 17 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
imp 8114 89
imp 7090 8115
imp 8116 89
imp 8117 89
imp 252 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
= 7 458
imp 8127 89
all 8128
imp 8129 89
* 1 458
+ 8131 5
= 589 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
imp 8139 271
imp 5281 8140
all 8141
all 8142
imp 8143 89
imp 8114 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 605 271
imp 5326 8152
all 8153
all 8154
imp 8155 89
imp 7190 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
= 800 769
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 766 8169
imp 8170 89
imp 8171 271
imp 760 8172
all 8173
all 8174
imp 8175 89
imp 756 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
all 8184
all 8185
spec 792 5 1778
spec 8186 1 8187
spec 790 376 8188
spec 8164 5827 8189
* 589 767
s 8191
+ 8192 1
= 8193 5335
imp 8194 89
all 8195
imp 8196 89
+ 5340 8191
= 17 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8197 8203
imp 8204 89
imp 8205 89
imp 7178 8206
imp 8207 89
imp 8208 89
imp 252 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 5386 1517
all 8218
all 8219
* 596 800
s 8221
+ 8222 1
= 8223 5392
imp 8224 89
all 8225
imp 8226 89
+ 5397 8221
= 17 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8227 8233
imp 8234 89
imp 8235 89
imp 8220 8236
imp 8237 89
imp 8238 89
imp 252 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
= 117 245
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 243 8252
imp 8253 89
= 272 1247
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 1246 8259
imp 8260 89
imp 7359 8261
imp 5326 8262
all 8263
all 8264
= 117 8198
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8197 8270
imp 8271 89
imp 8272 89
imp 8265 8273
imp 8274 89
imp 8275 89
imp 8254 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
spec 8245 5 1778
spec 8279 1 1778
= 237 7831
imp 8284 89
all 8285
imp 8286 89
+ 7836 51
= 132 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
= 309 866
imp 8296 89
all 8297
imp 8298 89
= 309 1286
imp 8300 89
all 8301
imp 8302 89
* 51 132
s 8304
= 7 8305
imp 8306 89
all 8307
imp 8308 89
* 1 8305
+ 8310 5
= 272 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8309 8316
imp 8317 89
imp 8318 7827
imp 8303 8319
spec 8142 0 1778
spec 8320 51 8321
spec 313 272 1778
mp 8299 8322 8323
mp 8295 8324 1778
mp 252 1778 8325
= 5 596
imp 8327 89
* 276 272
s 8329
= 1092 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 1090
= 589 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
+ 276 1
= 8344 2645
imp 8345 89
all 8346
imp 8347 89
+ 7479 1
= 8349 2705
imp 8350 89
all 8351
imp 8352 89
* 7479 589
s 8354
= 7 8355
imp 8356 89
all 8357
imp 8358 89
* 1 8355
+ 8360 5
= 596 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8359 8366
imp 8367 89
* 7479 132
s 8369
= 7 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 5
= 272 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
imp 8368 8383
imp 8353 8384
* 1 767
imp 776 8139
imp 5386 8387
all 8388
spec 8389 6 1778
spec 8385 8386 8390
= 8349 6
imp 8392 89
all 8393
imp 8394 89
imp 7532 8395
spec 180 6 1778
spec 8396 596 8397
mp 1170 8398 1778
mp 8348 8391 8399
= 742 800
imp 8401 89
all 8402
imp 8403 89
* 376 589
s 8405
= 7 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 5
= 596 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
= 1242 8355
imp 8420 89
all 8421
imp 8422 89
+ 8360 1240
= 596 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8423 8429
imp 8430 89
imp 8419 8431
imp 8404 8432
* 276 596
s 8434
= 1504 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 1502
= 767 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
imp 776 8448
imp 2641 8449
all 8450
spec 8451 5 1778
spec 8433 1 8452
mp 1170 8453 1778
all 8389
imp 5444 810
all 8456
all 8457
= 742 2705
imp 8459 89
all 8460
imp 8461 89
imp 701 8419
imp 8462 8463
imp 8458 8464
= 174 3394
imp 8466 89
all 8467
imp 8468 89
* 173 800
s 8470
= 7 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 5
= 1239 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
imp 8484 776
imp 8469 8485
all 8486
all 8487
imp 8139 776
imp 5386 8489
imp 8488 8490
all 8491
* 173 1239
s 8493
= 7 8494
imp 8495 89
all 8496
imp 8497 89
* 1 8494
+ 8499 5
= 1501 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8498 8505
imp 8506 89
imp 8507 809
imp 588 8508
all 8509
all 8510
imp 605 809
imp 817 8512
imp 8511 8513
all 8514
all 8515
* 173 1501
s 8517
= 7 8518
imp 8519 89
all 8520
imp 8521 89
* 1 8518
+ 8523 5
= 1849 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
= 1239 598
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 595 8536
imp 8537 89
imp 8531 8538
imp 588 8539
all 8540
all 8541
= 767 720
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 718 8547
imp 8548 89
imp 8549 8484
imp 817 8550
imp 8542 8551
all 8552
all 8553
all 8554
* 173 1849
s 8556
= 7 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 5
= 2041 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
imp 8570 605
imp 588 8571
all 8572
all 8573
imp 824 8507
imp 817 8575
imp 8574 8576
all 8577
all 8578
all 8579
all 8580
= 2449 802
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 799 8586
imp 8587 89
imp 8588 605
imp 588 8589
all 8590
all 8591
= 1849 598
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 595 8597
imp 8598 89
imp 824 8599
imp 817 8600
imp 8592 8601
all 8602
all 8603
all 8604
all 8605
all 8606
spec 833 272 1778
spec 8607 132 8608
spec 8581 117 8609
spec 8555 17 8610
spec 8516 1286 8611
spec 8492 5 8612
spec 8465 1 8613
mp 8455 8614 1778
mp 5281 8615 1778
mp 271 8616 1778
mp 8139 8454 8617
mp 8343 8400 8618
intro 8619
= 25 767
imp 8621 89
all 8622
imp 8623 89
imp 1684 89
imp 8625 7532
imp 126 8626
spec 215 5 1778
spec 8627 596 8628
= 742 6
imp 8630 89
all 8631
imp 8632 89
imp 8633 126
spec 345 5 1778
spec 8634 596 8635
mp 5281 8636 1778
mp 8624 8629 8637
mp 8328 8638 1778
mp 1170 8620 8639
mp 1104 1778 8640
intro 8641
* 17 1239
s 8643
+ 8644 1
s 6
* 8646 132
s 8647
= 8645 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 8643
= 272 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
subst 1727 5 596 1778 2140
* 5448 132
s 8663
= 1242 8664
imp 8665 89
all 8666
imp 8667 89
* 1 8664
+ 8669 1240
= 272 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8668 8675
imp 8676 89
* 2645 117
s 8678
= 7 8679
imp 8680 89
all 8681
imp 8682 89
* 1 8679
+ 8684 5
= 132 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8683 8690
imp 8691 89
= 5436 8679
imp 8693 89
all 8694
imp 8695 89
+ 8684 596
= 132 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
+ 2645 1
* 2705 132
s 8706
= 8705 8707
imp 8708 89
all 8709
imp 8710 89
* 1 8707
+ 8712 767
= 272 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8711 8718
imp 8719 89
= 7 8707
imp 8721 89
all 8722
imp 8723 89
+ 8712 5
= 272 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8724 8730
imp 8731 89
imp 8732 3014
imp 8720 8733
* 2769 272
s 8735
= 174 8736
imp 8737 89
all 8738
imp 8739 89
* 1 8736
+ 8741 17
= 589 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8740 8747
imp 8748 89
= 7 8736
imp 8750 89
all 8751
imp 8752 89
+ 8741 5
= 589 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8753 8759
imp 8760 89
imp 8761 109
imp 8749 8762
all 8763
= 174 8406
imp 8765 89
all 8766
imp 8767 89
+ 8411 17
= 596 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
imp 8419 109
imp 8776 8777
all 8778
all 8779
= 767 539
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 537 8785
imp 8786 89
= 767 694
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 693 8792
imp 8793 89
imp 8794 109
imp 8787 8795
all 8796
all 8797
all 8798
spec 707 117 1778
spec 8799 17 8800
spec 8780 596 8801
spec 8764 589 8802
spec 8734 1 8803
* 2645 272
s 8805
= 5436 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 596
= 589 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
= 8705 2645
imp 8820 89
all 8821
imp 8822 89
+ 2705 1
= 8824 2705
imp 8825 89
all 8826
imp 8827 89
* 2705 589
s 8829
= 7 8830
imp 8831 89
all 8832
imp 8833 89
* 1 8830
+ 8835 5
= 596 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8834 8841
imp 8842 89
imp 8843 8732
imp 8828 8844
spec 8389 596 1778
spec 8845 589 8846
spec 97 1286 1778
mp 8823 8847 8848
mp 8819 8849 1778
mp 8704 8804 8850
= 174 502
imp 8852 89
all 8853
imp 8854 89
* 1 502
+ 8856 17
= 272 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8855 8862
imp 8863 89
subst 8864 5 596 1778 1778
mp 8692 8851 8865
subst 8677 589 1 8866 1778
subst 8661 596 5 8662 8867
mp 1104 1778 8868
intro 8869
mp 8328 8642 8870
intro 8871
dne 8872
intro 8873
intro 8874
gen 8875
gen 8876
mp 7090 1778 8877
mp 8114 8878 1778
intro 8879
mp 8117 8326 8880
intro 8881
mp 8120 8283 8882
intro 8883
mp 8281 8282 8884
intro 8885
intro 8886
mp 8143 1778 1778
intro 8888
intro 8889
mp 8145 1778 8890
intro 8891
dne 8892
mp 8143 8887 8893
intro 8894
mp 8114 1778 1778
intro 8896
intro 8897
mp 8145 1778 8898
intro 8899
dne 8900
mp 8114 8895 8901
intro 8902
mp 8146 8903 1778
mp 8247 1778 8904
intro 8905
gen 8906
mp 8148 1778 8907
intro 8908
dne 8909
mp 8217 1778 8910
intro 8911
gen 8912
mp 8151 8190 8913
intro 8914
dne 8915
intro 8916
mp 756 1778 1778
intro 8918
intro 8919
mp 855 1778 8920
intro 8921
dne 8922
mp 756 8917 8923
intro 8924
mp 853 1778 1778
intro 8926
intro 8927
mp 855 1778 8928
intro 8929
dne 8930
mp 853 8925 8931
intro 8932
mp 856 1778 1778
intro 8934
intro 8935
mp 858 1778 8936
intro 8937
dne 8938
mp 856 8933 8939
intro 8940
mp 858 1778 7777
intro 8942
dne 8943
mp 252 8941 8944
intro 8945
mp 859 8946 1778
mp 8126 1778 8947
intro 8948
gen 8949
mp 861 1778 8950
intro 8951
dne 8952
mp 8099 1778 8953
intro 8954
gen 8955
mp 864 1778 8956
intro 8957
dne 8958
intro 8959
gen 8960
gen 8961
gen 8962
mp 908 8072 8963
intro 8964
* 376 596
s 8966
= 7 8967
imp 8968 89
all 8969
imp 8970 89
* 1 8967
+ 8972 5
= 767 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8971 8978
imp 8979 89
imp 8980 89
all 8981
imp 809 89
all 8983
imp 8984 89
= 1239 264
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 262 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
all 8995
spec 413 589 1778
spec 8996 272 8997
spec 8985 5 8998
= 174 8967
imp 9000 89
all 9001
imp 9002 89
+ 8972 17
= 767 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
* 638 767
s 9012
= 7 9013
imp 9014 89
all 9015
imp 9016 89
* 1 9013
+ 9018 5
= 800 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9017 9024
imp 9025 89
* 638 589
s 9027
= 174 9028
imp 9029 89
all 9030
imp 9031 89
* 1 9028
+ 9033 17
= 596 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9032 9039
imp 9040 89
= 7 9028
imp 9042 89
all 9043
imp 9044 89
+ 9033 5
= 596 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9045 9051
imp 9052 89
imp 9053 109
imp 9041 9054
* 640 596
s 9056
= 174 9057
imp 9058 89
all 9059
imp 9060 89
* 1 9057
+ 9062 17
= 767 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 9061 9068
imp 9069 89
= 7 9057
imp 9071 89
all 9072
imp 9073 89
+ 9062 5
= 767 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 9074 9080
imp 9081 89
imp 9082 109
imp 9070 9083
all 9084
* 376 767
s 9086
= 174 9087
imp 9088 89
all 9089
imp 9090 89
* 1 9087
+ 9092 17
= 800 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9091 9098
imp 9099 89
= 7 9087
imp 9101 89
all 9102
imp 9103 89
+ 9092 5
= 800 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9104 9110
imp 9111 89
imp 9112 109
imp 9100 9113
all 9114
all 9115
= 1239 539
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 537 9121
imp 9122 89
= 1239 694
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 693 9128
imp 9129 89
imp 9130 109
imp 9123 9131
all 9132
all 9133
all 9134
spec 707 272 1778
spec 9135 132 9136
spec 9116 17 9137
spec 9085 1 9138
spec 9055 5 9139
= 742 132
imp 9141 89
all 9142
imp 9143 89
= 639 272
imp 9145 89
all 9146
imp 9147 89
imp 9026 9053
imp 9148 9149
imp 760 8485
all 9151
spec 9152 17 1778
spec 9150 1 9153
mp 9144 9154 1778
mp 8980 9155 1778
mp 7478 9140 9156
mp 7665 9157 1778
subst 9026 1 5 9158 1778
mp 9011 1778 9159
intro 9160
gen 9161
mp 8982 8999 9162
intro 9163
dne 9164
intro 9165
intro 9166
intro 9167
gen 9168
gen 9169
gen 9170
gen 9171
gen 9172
gen 9173
gen 9174
mp 834 8965 9175
intro 9176
imp 441 361
imp 322 9178
all 9179
+ 272 17
+ 9181 1
= 9182 5
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 9189 89
imp 322 9190
imp 9191 89
imp 9192 89
all 9193
+ 589 117
+ 9195 1
= 9196 5
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 364 9201
imp 9202 89
imp 9203 89
imp 322 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
spec 374 118 1778
spec 9209 5 9210
imp 809 271
imp 1001 9212
all 9213
all 9214
imp 9215 89
imp 1071 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 776 727
imp 760 9225
all 9226
all 9227
imp 9228 89
all 9229
imp 4313 361
imp 322 9231
all 9232
= 1493 5
imp 9234 89
all 9235
imp 9236 89
imp 809 727
imp 1001 9238
all 9239
all 9240
imp 9241 89
all 9242
imp 9243 89
imp 9237 9244
imp 9233 9245
imp 322 9246
imp 8484 727
imp 588 9248
all 9249
all 9250
imp 9251 89
all 9252
imp 9253 89
imp 4430 9254
imp 364 9255
imp 322 9256
all 9257
= 1501 598
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 595 9263
imp 9264 89
imp 9265 727
imp 588 9266
all 9267
all 9268
imp 9269 89
all 9270
imp 9271 89
imp 7528 9272
imp 364 9273
imp 322 9274
all 9275
all 9276
spec 740 132 1778
spec 9277 117 9278
spec 9258 17 9279
spec 9247 1 9280
mp 322 9281 1778
mp 9180 9282 1778
= 1334 9181
imp 9284 89
all 9285
imp 9286 89
= 1493 9195
imp 9288 89
all 9289
imp 9290 89
imp 9200 9237
imp 9291 9292
imp 113 4430
imp 4380 9294
all 9295
spec 130 132 1778
spec 9296 6766 9297
spec 9293 1 9298
= 6766 6766
spec 9285 5 1778
refl 6766
law 9302
mp 9300 9301 9303
intro 9304
mp 9287 9299 9305
mp 9186 9306 1778
mp 4196 9283 9307
= 3227 1175
imp 9309 89
all 9310
imp 9311 89
+ 1180 272
= 17 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
imp 8484 271
imp 1170 9321
all 9322
all 9323
imp 9324 89
imp 9320 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
* 640 117
s 9334
= 639 9335
imp 9336 89
all 9337
imp 9338 89
* 1 9335
+ 9340 132
= 5 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9339 9346
imp 9347 89
= 132 8132
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 8130 9353
imp 9354 89
= 117 8132
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 8130 9360
imp 9361 89
imp 9355 9362
imp 1001 9363
all 9364
all 9365
imp 9366 89
imp 9348 9367
imp 9368 89
imp 9369 89
all 9370
imp 4313 493
imp 322 9372
all 9373
= 8 589
imp 9375 89
all 9376
imp 9377 89
imp 9378 574
imp 322 9379
all 9380
* 866 132
s 9382
= 174 9383
imp 9384 89
all 9385
imp 9386 89
* 1 9383
+ 9388 17
= 5 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9387 9394
imp 9395 89
= 272 598
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 595 9401
imp 9402 89
imp 9403 612
imp 1170 9404
all 9405
all 9406
imp 9407 89
imp 9396 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 357 9413
imp 9381 9414
imp 570 9415
imp 357 445
imp 322 9417
all 9418
= 5 7658
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 7657 9424
imp 9425 89
= 589 769
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 766 9431
imp 9432 89
= 117 769
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 766 9438
imp 9439 89
imp 9433 9440
imp 588 9441
all 9442
all 9443
imp 9444 89
imp 9426 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 441 9450
imp 9419 9451
imp 437 9452
all 9453
spec 628 1 1778
spec 627 5 9455
spec 9454 117 9456
spec 9416 17 9457
mp 318 9458 1778
mp 9374 9459 1778
= 9196 17
imp 9461 89
all 9462
imp 9463 89
= 118 9195
imp 9465 89
all 9466
imp 9467 89
+ 596 132
= 133 9469
imp 9470 89
all 9471
imp 9472 89
+ 9469 1
= 9474 5
imp 9475 89
all 9476
imp 9477 89
imp 9478 712
imp 9473 9479
spec 4199 9181 4200
spec 9480 5 9481
+ 17 272
= 9483 9181
spec 9466 272 1778
spec 6714 272 6715
mp 9484 9485 9486
intro 9487
mp 9468 9482 9488
mp 9464 9489 1778
mp 122 9460 9490
= 5378 1288
imp 9492 89
all 9493
imp 9494 89
+ 1293 589
= 17 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9495 9501
imp 9502 89
imp 8507 271
imp 1282 9504
all 9505
all 9506
imp 9507 89
imp 9503 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
spec 9514 1 1778
imp 809 9362
imp 1001 9518
all 9519
all 9520
imp 9521 89
imp 9348 9522
imp 9523 89
spec 9328 17 1778
mp 9348 1778 1778
= 272 8412
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 8410 9531
imp 9532 89
= 132 8412
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 8410 9538
imp 9539 89
imp 9533 9540
imp 7524 9541
= 272 769
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 766 9547
imp 9548 89
imp 9433 9549
imp 1282 9550
all 9551
spec 9552 5 1778
spec 9542 1 9553
mp 1001 9554 1778
* 376 800
s 9556
= 7 9557
imp 9558 89
all 9559
imp 9560 89
* 1 9557
+ 9562 5
= 1239 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9561 9568
imp 9569 89
imp 9570 9533
imp 7524 9571
imp 8507 9433
imp 1282 9573
all 9574
spec 9575 5 1778
spec 9572 1 9576
mp 1001 9577 1778
mp 809 9578 1778
mp 9355 9555 9579
intro 9580
intro 9581
gen 9582
gen 9583
mp 9521 9526 9584
intro 9585
mp 9524 9525 9586
intro 9587
mp 9330 9517 9588
intro 9589
intro 9590
mp 9366 1778 1778
intro 9592
intro 9593
mp 9368 1778 9594
intro 9595
dne 9596
mp 9366 9591 9597
intro 9598
intro 9526
intro 9600
mp 9368 1778 9601
intro 9602
dne 9603
mp 9348 9599 9604
intro 9605
mp 9369 9606 1778
mp 9516 1778 9607
intro 9608
gen 9609
mp 9371 9491 9610
intro 9611
dne 9612
mp 9333 1778 9613
intro 9614
gen 9615
mp 9230 9308 9616
intro 9617
dne 9618
intro 9619
mp 9186 1778 1778
intro 9621
intro 9622
mp 9188 1778 9623
intro 9624
dne 9625
mp 9186 9620 9626
intro 9627
mp 9180 1778 1778
intro 9629
intro 9630
mp 9188 1778 9631
intro 9632
dne 9633
mp 9180 9628 9634
intro 9635
mp 9189 1778 1778
intro 9637
intro 9638
mp 9191 1778 9639
intro 9640
dne 9641
mp 9189 9636 9642
intro 9643
mp 322 1778 1778
intro 9645
intro 9646
mp 9191 1778 9647
intro 9648
dne 9649
mp 322 9644 9650
intro 9651
mp 9192 9652 1778
mp 9224 1778 9653
intro 9654
gen 9655
mp 9194 9211 9656
intro 9657
dne 9658
gen 9659
gen 9660
gen 9661
gen 9662
mp 793 9177 9663
intro 9664
= 174 132
imp 9666 89
all 9667
imp 9668 89
imp 776 9362
imp 9669 9670
all 9671
all 9672
imp 9673 89
all 9674
imp 9675 89
imp 357 9676
all 9677
= 25 17
imp 9679 89
all 9680
imp 9681 89
spec 9677 5 1778
spec 97 5 1778
mp 9682 9683 9684
intro 9685
= 174 638
imp 9687 89
all 9688
imp 9689 89
imp 9690 9670
all 9691
all 9692
imp 9693 89
all 9694
imp 9695 89
imp 500 9696
imp 9677 9697
all 9698
= 2 17
imp 9700 89
all 9701
imp 9702 89
imp 256 728
all 9704
all 9705
imp 9706 89
all 9707
imp 9708 89
imp 9703 9709
ind 9677
= 0 264
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 262 9716
imp 9717 89
imp 8139 9718
imp 256 9719
all 9720
all 9721
spec 9707 0 1778
= 174 17
imp 9724 89
all 9725
imp 9726 89
spec 186 5 1778
= 742 0
imp 9729 89
all 9730
imp 9731 89
imp 102 7532
imp 9732 9733
spec 7545 0 7546
spec 9734 5 9735
mp 256 9736 1778
spec 102 5 1778
mp 9703 9737 9738
mp 9727 9728 9739
intro 9740
dne 9741
intro 9742
intro 9743
gen 9744
gen 9745
mp 9722 9723 9746
intro 9747
intro 9748
mp 9710 9711 9749
mp 357 1778 1778
= 174 640
imp 9752 89
all 9753
imp 9754 89
imp 809 612
imp 9755 9756
all 9757
all 9758
imp 9759 89
all 9760
imp 9761 89
imp 8419 89
all 9763
imp 776 89
all 9765
imp 9766 89
= 800 264
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 262 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
all 9777
spec 413 272 1778
spec 9778 132 9779
spec 9767 5 9780
imp 8484 9440
imp 870 9782
all 9783
all 9784
imp 9785 89
all 9786
imp 9787 89
* 638 272
s 9789
= 174 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 17
= 5 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
imp 9549 9440
imp 760 9804
all 9805
all 9806
imp 9807 89
imp 9803 9808
imp 9809 89
imp 9810 89
all 9811
imp 4313 4322
imp 322 9813
all 9814
* 640 589
s 9816
= 174 9817
imp 9818 89
all 9819
imp 9820 89
* 1 9817
+ 9822 17
= 5 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9821 9828
imp 9829 89
= 589 802
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 799 9835
imp 9836 89
= 117 802
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 799 9842
imp 9843 89
imp 9837 9844
imp 1001 9845
all 9846
all 9847
imp 9848 89
imp 9830 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 4313 9854
imp 9815 9855
imp 3775 9856
= 309 589
imp 9858 89
all 9859
imp 9860 89
imp 357 4335
imp 322 9862
all 9863
= 5 9004
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9003 9869
imp 9870 89
= 596 8477
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 8475 9876
imp 9877 89
= 117 8477
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 8475 9883
imp 9884 89
imp 9878 9885
imp 588 9886
all 9887
all 9888
imp 9889 89
imp 9871 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9378 9895
imp 9864 9896
imp 9861 9897
all 9898
= 767 598
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 595 9904
imp 9905 89
imp 9906 612
imp 588 9907
all 9908
all 9909
imp 9910 89
imp 584 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 357 9916
imp 577 9917
imp 570 9918
all 9919
all 9920
spec 628 5 1778
spec 9921 117 9922
spec 9899 17 9923
spec 9857 1 9924
mp 437 9925 1778
= 8 596
imp 9927 89
all 9928
imp 9929 89
imp 9930 4322
imp 322 9931
spec 9932 1 1778
mp 322 9933 1778
= 133 589
imp 9935 89
all 9936
imp 9937 89
= 25 272
imp 9939 89
all 9940
imp 9941 89
imp 4196 113
imp 9942 9943
spec 130 1 1778
spec 129 117 9945
spec 9944 272 9946
mp 441 9947 1778
mp 9938 9948 1778
mp 9378 9934 9949
intro 9950
intro 9951
gen 9952
mp 448 9926 9953
= 1843 132
imp 9955 89
all 9956
imp 9957 89
imp 7528 113
imp 8624 9959
spec 129 589 9945
spec 9960 117 9961
* 638 596
s 9963
= 7 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 5
= 767 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
= 8 767
imp 9978 89
all 9979
imp 9980 89
imp 9977 9981
= 8 800
imp 9983 89
all 9984
imp 9985 89
imp 809 9986
all 9987
= 8 1239
imp 9989 89
all 9990
imp 9991 89
imp 8992 9992
all 9993
all 9994
spec 633 589 1778
spec 9995 272 9996
spec 9988 17 9997
spec 9982 1 9998
mp 8419 9999 1778
mp 9930 9962 10000
mp 9958 10001 1778
mp 441 9954 10002
imp 8507 9844
imp 3929 10004
all 10005
all 10006
imp 10007 89
all 10008
imp 10009 89
spec 10008 1 1778
= 5 272
imp 10012 89
= 742 596
imp 10014 89
all 10015
imp 10016 89
= 589 9105
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 9104 10022
imp 10023 89
= 132 9105
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 9104 10029
imp 10030 89
imp 10024 10031
imp 10017 10032
= 272 8477
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 8475 10038
imp 10039 89
imp 9878 10040
imp 1170 10041
all 10042
spec 10043 5 1778
spec 10033 1 10044
mp 760 10045 1778
* 376 1239
s 10047
= 7 10048
imp 10049 89
all 10050
imp 10051 89
* 1 10048
+ 10053 5
= 1501 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 10052 10059
imp 10060 89
imp 10061 10024
imp 10017 10062
imp 8531 9878
imp 1170 10064
all 10065
spec 10066 5 1778
spec 10063 1 10067
mp 760 10068 1778
mp 8484 10069 1778
mp 9549 10046 10070
intro 10071
= 25 589
imp 10073 89
all 10074
imp 10075 89
spec 8627 272 8628
spec 8634 272 8635
mp 870 10078 1778
mp 10076 10077 10079
mp 10013 10080 1778
mp 760 10072 10081
mp 9440 1778 10082
intro 10083
* 6 767
s 10085
= 174 10086
imp 10087 89
all 10088
imp 10089 89
* 1 10086
+ 10091 17
= 132 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10090 10097
imp 10098 89
subst 1727 5 272 1778 2140
* 866 800
s 10101
= 7 10102
imp 10103 89
all 10104
imp 10105 89
* 1 10102
+ 10107 5
= 1239 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10106 10113
imp 10114 89
* 1286 767
s 10116
= 7 10117
imp 10118 89
all 10119
imp 10120 89
* 1 10117
+ 10122 5
= 132 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10121 10128
imp 10129 89
= 639 10102
imp 10131 89
all 10132
imp 10133 89
+ 10107 132
= 1239 10135
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 10134 10140
imp 10141 89
* 1286 1239
s 10143
= 3227 10144
imp 10145 89
all 10146
imp 10147 89
* 1 10144
+ 10149 272
= 1501 10150
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
imp 10148 10155
imp 10156 89
= 7 10144
imp 10158 89
all 10159
imp 10160 89
+ 10149 5
= 1501 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 10161 10167
imp 10168 89
imp 10169 4314
imp 10157 10170
* 2645 1501
s 10172
= 174 10173
imp 10174 89
all 10175
imp 10176 89
* 1 10173
+ 10178 17
= 1849 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10177 10184
imp 10185 89
= 7 10173
imp 10187 89
all 10188
imp 10189 89
+ 10178 5
= 1849 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10190 10196
imp 10197 89
imp 10198 109
imp 10186 10199
all 10200
* 376 1849
s 10202
= 174 10203
imp 10204 89
all 10205
imp 10206 89
* 1 10203
+ 10208 17
= 2041 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10207 10214
imp 10215 89
= 7 10203
imp 10217 89
all 10218
imp 10219 89
+ 10208 5
= 2041 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10220 10226
imp 10227 89
imp 10228 109
imp 10216 10229
all 10230
all 10231
= 2449 539
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 537 10237
imp 10238 89
= 2449 694
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 693 10244
imp 10245 89
imp 10246 109
imp 10239 10247
all 10248
all 10249
all 10250
spec 707 800 1778
spec 10251 767 10252
spec 10232 272 10253
spec 10201 117 10254
spec 10171 1 10255
mp 10142 10256 1778
mp 10115 10257 1778
subst 10130 117 1 10258 1778
intro 10259
* 6 1239
s 10261
= 174 10262
imp 10263 89
all 10264
imp 10265 89
* 1 10262
+ 10267 17
= 1501 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10266 10273
imp 10274 89
= 1 589
refl 272
law 10277
subst 10276 272 5 10100 10278
subst 10275 5 272 10279 1778
mp 10115 10260 10280
subst 10099 272 5 10100 10281
mp 9440 1778 10282
intro 10283
mp 10013 10084 10284
intro 10285
dne 10286
intro 10287
intro 10288
gen 10289
gen 10290
mp 9785 10011 10291
intro 10292
intro 10293
mp 9807 1778 1778
intro 10295
intro 10296
mp 9809 1778 10297
intro 10298
dne 10299
mp 9807 10294 10300
intro 10301
mp 9803 1778 1778
intro 10303
intro 10304
mp 9809 1778 10305
intro 10306
dne 10307
mp 9803 10302 10308
intro 10309
mp 9810 10310 1778
mp 10010 1778 10311
intro 10312
gen 10313
mp 9812 10003 10314
intro 10315
dne 10316
mp 9788 1778 10317
intro 10318
gen 10319
mp 9764 9781 10320
intro 10321
dne 10322
mp 9762 1778 10323
intro 10324
gen 10325
mp 9675 9751 10326
intro 10327
dne 10328
intro 10329
= 25 173
imp 10331 89
all 10332
imp 10333 89
imp 191 113
imp 10334 10335
spec 129 198 9945
spec 10336 17 10337
spec 107 1 1778
mp 107 10338 10339
mp 500 10340 1778
mp 357 10330 10341
intro 10342
intro 10343
gen 10344
mp 9699 9750 10345
mp 9678 9686 10346
intro 10347
intro 10348
intro 10349
gen 10350
gen 10351
gen 10352
gen 10353
mp 741 9665 10354
intro 10355
+ 547 5
= 10357 272
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 693 10362
imp 10363 89
+ 547 17
= 10365 272
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 537 10370
imp 10371 89
= 742 9790
imp 10373 89
all 10374
imp 10375 89
* 9790 1
+ 10377 117
= 10378 589
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10376 10383
imp 10384 89
= 7 9790
imp 10386 89
all 10387
imp 10388 89
+ 10377 5
= 10390 589
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10389 10395
imp 10396 89
imp 10397 1684
imp 10385 10398
* 9817 1
+ 10400 17
= 10401 596
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 9821 10406
imp 10407 89
= 7 9817
imp 10409 89
all 10410
imp 10411 89
+ 10400 5
= 10413 596
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
imp 10412 10418
imp 10419 89
imp 10420 109
imp 10408 10421
all 10422
= 664 767
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 663 10428
imp 10429 89
= 382 767
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 380 10435
imp 10436 89
imp 10437 109
imp 10430 10438
all 10439
all 10440
spec 683 132 1778
spec 10441 257 10442
spec 10423 5 10443
spec 10399 1 10444
+ 9795 5
= 589 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10389 10451
imp 10452 89
imp 10453 10397
* 591 1
+ 10455 5
= 10456 596
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 595 10461
imp 10462 89
imp 605 10463
all 10464
= 767 264
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 262 10470
imp 10471 89
= 396 767
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 262 10477
imp 10478 89
imp 10472 10479
all 10480
all 10481
spec 688 132 1778
spec 10482 117 10483
spec 10465 17 10484
spec 10454 5 10485
mp 546 10486 1778
mp 10372 10445 10487
spec 10454 1 10485
mp 701 10489 1778
mp 10364 10488 10490
intro 10491
intro 10492
gen 10493
gen 10494
gen 10495
gen 10496
gen 10497
mp 708 10356 10498
intro 10499
mp 262 1778 1778
intro 10501
intro 10502
mp 270 1778 10503
intro 10504
dne 10505
mp 262 1778 10506
mp 268 1778 1778
intro 10508
intro 10509
mp 270 1778 10510
intro 10511
dne 10512
spec 10367 1 1778
* 505 5
+ 10515 17
= 10516 1
subst 3869 132 264 1778 3871
= 10516 42
= 547 538
spec 66 258 1778
spec 10520 1 10521
refl 396
law 10523
subst 10519 395 263 10522 10524
subst 10517 264 132 10518 10525
mp 397 10514 10526
intro 10527
mp 10369 1778 10528
intro 10529
gen 10530
mp 267 10513 10531
intro 10532
dne 10533
mp 400 10507 10534
intro 10535
intro 10536
gen 10537
gen 10538
gen 10539
gen 10540
mp 689 10500 10541
intro 10542
imp 650 89
all 10544
+ 645 17
= 646 10546
+ 1 132
= 10548 6713
= 132 117
imp 10549 10550
= 6692 13
= 272 5
imp 10552 10553
all 10554
spec 46 117 1778
spec 10555 17 10556
spec 10551 645 10557
+ 7336 132
= 10559 1
= 589 1
* 640 1
+ 10562 117
+ 7336 117
= 10563 10564
= 742 640
imp 10566 89
all 10567
imp 10568 89
= 639 866
imp 10570 89
all 10571
imp 10572 89
+ 1021 117
= 10574 589
+ 10562 132
= 10576 589
imp 10577 209
imp 10575 10578
imp 10573 10579
= 3227 1286
imp 10581 89
all 10582
imp 10583 89
+ 1174 132
= 10585 596
* 866 1
+ 10587 272
= 10588 596
imp 10589 209
imp 10586 10590
imp 10584 10591
all 10592
= 5378 2645
imp 10594 89
all 10595
imp 10596 89
+ 1287 272
= 10598 767
* 1286 1
+ 10600 17
= 10601 767
imp 10602 209
imp 10599 10603
imp 10597 10604
all 10605
all 10606
= 639 2705
imp 10608 89
all 10609
imp 10610 89
+ 2646 117
= 10612 800
* 2645 1
+ 10614 17
= 10615 800
imp 10616 209
imp 10613 10617
imp 10611 10618
all 10619
all 10620
all 10621
= 646 1239
= 649 1239
imp 10624 209
imp 10623 10625
imp 644 10626
all 10627
all 10628
all 10629
all 10630
spec 658 272 1778
spec 10631 132 10632
spec 10622 17 10633
spec 10607 117 10634
spec 10593 1 10635
spec 10580 5 10636
mp 10569 10637 1778
mp 650 10638 1778
mp 647 10639 1778
mp 113 4103 10640
= 3227 866
imp 10642 89
all 10643
imp 10644 89
= 10559 589
= 10563 589
imp 10647 357
imp 10646 10648
imp 10645 10649
= 5378 1286
imp 10651 89
all 10652
imp 10653 89
+ 1174 272
= 10655 596
+ 10587 132
= 10657 596
imp 10658 209
imp 10656 10659
imp 10654 10660
all 10661
= 5436 2645
imp 10663 89
all 10664
imp 10665 89
+ 1287 589
= 10667 767
imp 10668 10603
imp 10666 10669
all 10670
all 10671
spec 10622 117 10633
spec 10672 17 10673
spec 10662 5 10674
spec 10650 1 10675
mp 644 10676 1778
mp 647 10677 1778
mp 650 10678 1778
mp 209 10641 10679
subst 1727 5 1 10680 2140
subst 1721 1 5 10681 2987
refl 10546
law 10683
subst 10565 5 1 10682 10684
= 1 10574
refl 649
law 10687
subst 10686 649 272 1778 10688
subst 10561 649 10546 10685 10689
subst 10560 272 10546 10690 1778
mp 10547 10558 10691
mp 7212 1778 10692
intro 10693
gen 10694
mp 10545 1778 10695
intro 10696
dne 10697
mp 37 1778 10698
intro 10699
gen 10700
mp 667 1778 10701
intro 10702
dne 10703
intro 10704
mp 675 1778 1778
intro 10706
intro 10707
mp 677 1778 10708
intro 10709
dne 10710
mp 675 10705 10711
intro 10712
mp 380 1778 1778
intro 10714
intro 10715
mp 677 1778 10716
intro 10717
dne 10718
mp 380 10713 10719
intro 10720
mp 678 10721 1778
intro 10722
mp 668 1778 1778
intro 10724
intro 10725
mp 670 1778 10726
intro 10727
dne 10728
mp 668 10723 10729
intro 10730
mp 663 1778 1778
intro 10732
intro 10733
mp 670 1778 10734
intro 10735
dne 10736
mp 663 10731 10737
intro 10738
mp 671 10739 1778
intro 10740
intro 10741
gen 10742
gen 10743
gen 10744
gen 10745
mp 684 10543 10746
intro 10747
s 10559
+ 10749 1
= 10750 10559
imp 10751 89
all 10752
imp 10753 89
spec 186 646 1778
+ 10574 1
= 10756 10559
imp 10757 89
all 10758
imp 10759 89
= 10750 10574
imp 10761 89
all 10762
imp 10763 89
+ 7703 272
s 10765
+ 10766 1
* 866 17
+ 10768 132
= 10767 10769
imp 10770 89
all 10771
imp 10772 89
+ 10769 1
= 10774 5
imp 10775 89
all 10776
imp 10777 89
= 10767 5
imp 10779 89
all 10780
imp 10781 89
imp 10778 10782
imp 10773 10783
* 1286 132
+ 10785 589
s 10786
+ 10787 1
= 10788 17
imp 10789 89
all 10790
imp 10791 89
= 10788 5
imp 10793 89
all 10794
imp 10795 89
imp 113 10796
imp 10792 10797
all 10798
s 646
spec 130 10800 1778
spec 10799 649 10801
spec 10784 646 10802
+ 7336 640
+ 10804 1
= 10805 10574
imp 10806 89
all 10807
imp 10808 89
= 10750 10804
imp 10810 89
all 10811
imp 10812 89
+ 7703 866
= 10767 10814
imp 10815 89
all 10816
imp 10817 89
+ 10814 1
= 10819 5
imp 10820 89
all 10821
imp 10822 89
imp 10823 10782
imp 10818 10824
+ 645 638
spec 10799 10826 10801
spec 10825 649 10827
+ 7336 638
+ 10829 1
= 10830 10804
imp 10831 89
all 10832
imp 10833 89
= 10750 10829
imp 10835 89
all 10836
imp 10837 89
+ 7703 640
= 10767 10839
imp 10840 89
all 10841
imp 10842 89
+ 10839 1
= 10844 5
imp 10845 89
all 10846
imp 10847 89
imp 10848 10782
imp 10843 10849
+ 645 376
spec 10799 10851 10801
spec 10850 10826 10852
= 10800 10851
= 10749 1
imp 10855 10782
spec 115 10800 1778
spec 10856 10851 10857
= 1 10829
addS 645 117
law 10860
refl 10851
law 10862
subst 10859 10851 10800 10861 10863
mp 10854 10858 10864
mp 10838 10853 10865
+ 7336 1
= 10867 7336
imp 10868 89
all 10869
imp 10870 89
+ 7703 1
= 10872 7703
imp 10873 89
all 10874
imp 10875 89
= 3227 5
imp 10877 89
all 10878
imp 10879 89
+ 7703 5
= 10844 10881
imp 10882 89
all 10883
imp 10884 89
imp 10880 10885
imp 10876 10886
+ 10785 1
= 10888 10785
imp 10889 89
all 10890
imp 10891 89
+ 10785 17
+ 10893 1
+ 10785 5
= 10894 10895
imp 10896 89
all 10897
imp 10898 89
imp 113 10899
imp 10892 10900
all 10901
+ 8805 1
= 10903 117
imp 10904 89
all 10905
imp 10906 89
+ 8805 17
+ 10908 1
= 10909 140
imp 10910 89
all 10911
imp 10912 89
imp 113 10913
imp 10907 10914
all 10915
all 10916
spec 149 645 1778
spec 10917 645 10918
spec 10902 376 10919
spec 10887 638 10920
spec 97 645 1778
mp 10871 10921 10922
mp 644 10923 1778
mp 10834 10866 10924
mp 10813 10828 10925
+ 1021 1
= 10927 10574
imp 10928 89
all 10929
imp 10930 89
= 10805 1021
imp 10932 89
all 10933
imp 10934 89
= 10819 10768
imp 10936 89
all 10937
imp 10938 89
+ 10768 1
= 10940 5
imp 10941 89
all 10942
imp 10943 89
imp 10944 10823
imp 10939 10945
+ 10785 1286
+ 10947 1
= 10948 17
imp 10949 89
all 10950
imp 10951 89
= 10948 5
imp 10953 89
all 10954
imp 10955 89
imp 113 10956
imp 10952 10957
all 10958
spec 130 10826 1778
spec 10959 648 10960
spec 10946 649 10961
* 640 173
+ 10963 1
= 10964 1021
imp 10965 89
all 10966
imp 10967 89
= 10805 10963
imp 10969 89
all 10970
imp 10971 89
* 866 376
= 10819 10973
imp 10974 89
all 10975
imp 10976 89
+ 10973 1
= 10978 5
imp 10979 89
all 10980
imp 10981 89
imp 10982 10823
imp 10977 10983
* 638 6
spec 10959 10985 10960
spec 10984 648 10986
= 10826 10985
= 10804 1
imp 10989 10823
spec 115 10826 1778
spec 10990 10985 10991
= 1 10963
mulS 638 5
law 10994
refl 10985
law 10996
subst 10993 10985 10826 10995 10997
mp 10988 10992 10998
mp 10972 10987 10999
= 10978 1174
imp 11001 89
all 11002
imp 11003 89
imp 7532 11004
imp 7702 11005
= 5436 1286
imp 11007 89
all 11008
imp 11009 89
* 1286 17
+ 11011 1
= 11012 1287
imp 11013 89
all 11014
imp 11015 89
imp 113 11016
imp 11010 11017
all 11018
= 8705 117
imp 11020 89
all 11021
imp 11022 89
* 2645 17
+ 11024 1
= 11025 153
imp 11026 89
all 11027
imp 11028 89
imp 113 11029
imp 11023 11030
all 11031
all 11032
spec 162 638 1778
spec 11033 638 11034
spec 11019 6 11035
spec 11006 1 11036
mp 7698 11037 7736
mp 191 11038 1778
mp 10968 11000 11039
mp 10935 10962 11040
= 649 649
spec 10929 17 1778
mp 11042 11043 10688
intro 11044
mp 10931 11041 11045
mp 10809 10926 11046
mp 10764 10803 11047
= 649 646
= 10574 1
imp 11050 10778
spec 115 649 1778
spec 11051 646 11052
= 1 10559
refl 646
law 11055
subst 11054 646 272 1778 11056
subst 11050 272 646 11057 1778
mp 11049 11053 11058
mp 10760 11048 11059
mp 10754 10755 11060
intro 11061
imp 209 89
spec 636 1 1778
spec 635 5 11064
mp 11063 11065 1778
mp 191 11062 11066
intro 11067
dne 11068
intro 11069
intro 11070
intro 11071
gen 11072
gen 11073
gen 11074
gen 11075
gen 11076
gen 11077
mp 659 10748 11078
intro 11079
imp 1721 89
spec 215 1 1778
spec 214 5 11082
imp 365 357
spec 211 5 1778
spec 11084 1 11085
mp 205 11086 1778
mp 209 11083 11087
imp 1684 126
spec 115 5 1778
spec 11089 1 11090
subst 1721 1 5 1778 2987
mp 109 11091 11092
mp 113 1778 11093
intro 11094
mp 11081 11088 11095
intro 11096
gen 11097
gen 11098
mp 637 11080 11099
intro 11100
+ 5 263
= 11102 132
spec 9940 263 1778
* 5 505
+ 17 11105
= 11106 1
= 25 42
spec 15 5 1778
spec 11108 263 11109
subst 11107 264 132 10518 11110
mp 11103 11104 11111
intro 11112
mp 9942 1778 11113
intro 11114
gen 11115
mp 267 10513 11116
intro 11117
dne 11118
intro 11119
gen 11120
gen 11121
gen 11122
gen 11123
mp 634 11101 11124
intro 11125
= 7 132
imp 11127 89
all 11128
imp 11129 89
* 6 272
s 11131
* 11132 1
* 9790 17
s 11134
= 11133 11135
imp 11136 89
all 11137
imp 11138 89
imp 11130 11139
all 11140
imp 11141 89
all 11142
imp 209 445
imp 322 11144
all 11145
* 6 589
s 11147
* 11148 1
* 8406 17
s 11150
= 11149 11151
imp 11152 89
all 11153
imp 11154 89
imp 500 11155
all 11156
imp 11157 89
all 11158
imp 11159 89
imp 11146 11160
imp 437 11161
spec 519 17 1778
spec 11162 5 11163
mp 570 11164 1778
mp 577 11165 1778
+ 9795 117
= 5 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 10376 11172
imp 11173 89
imp 776 9440
imp 760 11175
all 11176
all 11177
imp 11178 89
imp 11174 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
s 10515
* 504 272
+ 11186 17
* 11185 11187
+ 272 11188
= 11189 539
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 537 11194
imp 11195 89
* 9817 117
s 11197
* 9816 596
+ 11199 132
* 11198 11200
+ 596 11201
= 11202 598
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 595 11207
imp 11208 89
imp 605 11209
imp 588 11210
all 11211
all 11212
imp 11213 89
imp 11196 11214
imp 11215 89
s 395
* 257 132
+ 11218 5
* 11217 11219
+ 132 11220
spec 11182 11221 1778
= 25 504
imp 11223 89
all 11224
imp 11225 89
imp 126 8633
spec 180 5 1778
spec 11227 257 11228
= 133 504
imp 11230 89
all 11231
imp 11232 89
imp 4196 126
imp 4548 11234
imp 113 712
imp 1319 11236
all 11237
spec 130 5 1778
spec 11238 117 11239
spec 11235 257 11240
mp 4309 11241 1778
+ 8304 1
= 11243 504
imp 11244 89
all 11245
imp 11246 89
= 133 8304
imp 11248 89
all 11249
imp 11250 89
* 51 272
= 1334 11252
imp 11253 89
all 11254
imp 11255 89
+ 11252 1
= 11257 5
imp 11258 89
all 11259
imp 11260 89
imp 11261 4196
imp 11256 11262
imp 113 9237
imp 4362 11264
all 11265
spec 130 117 1778
spec 11266 7830 11267
spec 11263 257 11268
= 117 7830
imp 4314 4196
spec 115 117 1778
spec 11271 7830 11272
= 1 8304
spec 56 117 1778
refl 7830
law 11276
subst 11274 7830 117 11275 11277
mp 11270 11273 11278
mp 11251 11269 11279
= 133 132
imp 11281 89
all 11282
imp 11283 89
= 309 376
imp 11285 89
all 11286
imp 11287 89
= 309 638
imp 11289 89
all 11290
imp 11291 89
= 11257 645
imp 11293 89
all 11294
imp 11295 89
imp 4196 11296
imp 11292 11297
= 309 640
imp 11299 89
all 11300
imp 11301 89
+ 2574 1
= 11303 1021
imp 11304 89
all 11305
imp 11306 89
imp 113 11307
imp 11302 11308
all 11309
= 11303 153
imp 11311 89
all 11312
imp 11313 89
imp 113 11314
imp 570 11315
all 11316
all 11317
spec 162 51 1778
spec 11318 173 11319
spec 11310 117 11320
spec 11298 117 11321
spec 313 17 1778
mp 11288 11322 11323
spec 97 117 1778
mp 11284 11324 11325
mp 11247 11280 11326
mp 11233 11242 11327
mp 11226 11229 11328
mp 537 1778 11329
* 1 11219
+ 11331 132
* 11332 258
+ 11333 5
= 11221 11334
spec 11191 11332 1778
s 547
* 11337 11187
+ 272 11338
* 1 11187
+ 11340 272
* 11341 505
+ 11342 17
= 11339 11343
s 10377
* 9789 589
+ 11346 5
* 11345 11347
+ 589 11348
* 1 11347
+ 11350 589
* 11351 9790
+ 11352 5
= 11349 11353
all 11354
s 10400
* 9816 17
+ 11357 5
* 11356 11358
+ 17 11359
* 1 11358
+ 11361 17
* 11362 9817
+ 11363 5
= 11360 11364
all 11365
all 11366
spec 532 257 1778
spec 11367 132 11368
spec 11355 5 11369
spec 11344 1 11370
mp 11335 11336 11371
intro 11372
mp 11193 11330 11373
intro 11374
mp 11196 1778 11375
= 10455 11201
imp 11377 89
all 11378
imp 11379 89
* 8967 1
= 11381 5
imp 11382 89
all 11383
imp 11384 89
+ 767 5
= 11386 9004
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 9003 11391
imp 11392 89
imp 11385 11393
imp 9011 11394
+ 11346 117
* 11135 11396
= 174 9013
imp 11398 89
all 11399
imp 11400 89
+ 9018 17
= 800 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 11401 11407
imp 11408 89
* 9013 1
= 11410 5
imp 11411 89
all 11412
imp 11413 89
+ 800 5
= 11415 11402
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 11401 11420
imp 11421 89
imp 11414 11422
imp 11409 11423
all 11424
= 174 9557
imp 11426 89
all 11427
imp 11428 89
+ 9562 17
= 1239 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11429 11435
imp 11436 89
* 9557 1
= 11438 5
imp 11439 89
all 11440
imp 11441 89
+ 1239 5
= 11443 11430
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11429 11448
imp 11449 89
imp 11442 11450
imp 11437 11451
all 11452
all 11453
= 1501 539
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 537 11459
imp 11460 89
+ 1501 5
= 11462 539
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 537 11467
imp 11468 89
imp 551 11469
imp 11461 11470
all 11471
all 11472
all 11473
spec 565 589 1778
spec 11474 272 11475
spec 11454 5 11476
spec 11425 1 11477
spec 11395 11397 11478
mp 605 11479 1778
= 10455 11198
imp 11481 89
all 11482
imp 11483 89
* 866 596
s 11485
* 11486 132
s 11487
= 11381 11488
imp 11489 89
all 11490
imp 11491 89
* 11488 5
= 11381 11493
imp 11494 89
all 11495
imp 11496 89
imp 11492 11497
= 11410 17
imp 11499 89
all 11500
imp 11501 89
= 11410 69
imp 11503 89
all 11504
imp 11505 89
imp 11502 11506
all 11507
spec 342 11132 1778
spec 11508 11135 11509
spec 11498 11396 11510
= 7 589
imp 11512 89
all 11513
imp 11514 89
* 6 596
s 11516
* 11517 1
= 11518 11488
imp 11519 89
all 11520
imp 11521 89
imp 11515 11522
spec 11523 5 1778
mp 588 11524 1778
mp 11484 11511 11525
mp 11380 11480 11526
intro 11527
intro 11528
gen 11529
gen 11530
mp 11213 11376 11531
intro 11532
mp 11216 11222 11533
intro 11534
mp 11184 1778 11535
intro 11536
gen 11537
mp 11143 11166 11538
intro 11539
dne 11540
intro 11541
intro 11542
intro 11543
gen 11544
gen 11545
gen 11546
gen 11547
mp 629 11126 11548
intro 11549
mp 537 1778 1778
intro 11551
intro 11552
mp 545 1778 11553
intro 11554
dne 11555
mp 537 1778 11556
mp 543 1778 1778
intro 11558
intro 11559
mp 545 1778 11560
intro 11561
dne 11562
+ 589 17
= 11564 11167
imp 11565 89
all 11566
imp 11567 89
= 10377 17
imp 11569 89
all 11570
+ 596 117
+ 9822 132
= 11572 11573
imp 11574 89
all 11575
imp 11576 89
* 8 9790
+ 11578 117
= 11564 11579
spec 11575 8 1778
* 18 9817
+ 11582 132
= 6713 11583
* 5 9790
+ 11585 117
= 1 596
refl 589
law 11588
subst 11587 589 11586 1778 11589
* 17 9817
+ 11591 132
+ 11592 1
= 11593 11583
* 9817 5
= 1 11595
refl 10377
law 11597
subst 11596 10377 17 1778 11598
subst 1836 17 10377 11599 7222
+ 11592 11595
= 11601 1
* 1 5837
* 5 5837
+ 273 117
+ 11604 11605
+ 5 11606
+ 2733 11607
+ 11603 11608
+ 1 11609
= 1 11583
= 11583 1
+ 11604 273
+ 5 11613
+ 2733 11614
+ 11603 11615
+ 1 11616
+ 11617 117
* 272 589
* 5 11619
* 17 11619
+ 11621 7213
+ 17 11622
+ 927 11623
+ 11620 11624
+ 5 11625
+ 11626 132
= 11627 1
+ 11616 117
+ 1 11629
+ 11625 132
+ 5 11631
= 11632 8
= 11631 1
+ 11615 117
+ 11603 11635
+ 11624 132
+ 11620 11637
+ 11620 1
= 11638 11639
= 11637 1
+ 11614 117
+ 2733 11642
+ 11623 132
+ 927 11644
+ 927 1
= 11645 11646
= 11644 1
+ 11613 117
+ 5 11649
+ 11622 132
+ 17 11651
= 11652 25
+ 11622 1
+ 7213 1
+ 11621 11655
= 11654 11656
* 589 596
* 117 11658
+ 11659 5
+ 11660 1
+ 11659 8
= 11661 11662
all 11663
spec 23 11604 1778
spec 11664 273 11665
spec 11657 117 11666
refl 11650
law 11668
subst 11653 11649 11606 11667 11669
+ 11623 1
+ 17 11654
= 11671 11672
+ 117 8
= 164 11674
all 11675
spec 23 5 1778
spec 11676 11613 11677
spec 11673 117 11678
subst 11648 11650 11607 11670 11679
refl 11643
law 11681
subst 11647 11642 11607 11680 11682
+ 11624 1
+ 927 11671
= 11684 11685
+ 5207 5
+ 11687 1
+ 5207 8
= 11688 11689
all 11690
spec 23 2733 1778
spec 11691 11614 11692
spec 11686 117 11693
subst 11641 11643 11608 11683 11694
refl 11636
law 11696
subst 11640 11635 11608 11695 11697
+ 11625 1
+ 11620 11684
= 11699 11700
* 17 11658
+ 11702 5
+ 11703 1
+ 11702 8
= 11704 11705
all 11706
spec 23 11603 1778
spec 11707 11615 11708
spec 11701 117 11709
subst 11634 11636 11609 11698 11710
refl 11630
law 11712
subst 11633 11629 11609 11711 11713
+ 11626 1
+ 5 11699
= 11715 11716
spec 23 1 1778
spec 22 11616 11718
spec 11717 117 11719
subst 11628 11630 11610 11714 11720
= 11583 10548
= 11582 1
+ 5837 272
+ 51 11724
* 13 11725
+ 5 17
+ 11619 589
+ 51 11728
* 11727 11729
= 11730 1
+ 11603 2733
+ 1 11732
+ 11733 11614
+ 11620 927
+ 5 11735
+ 11736 11623
= 11737 1
+ 11732 11614
+ 1 11739
+ 11735 11623
+ 5 11741
= 11742 8
+ 11735 1
+ 11620 11646
= 11744 11745
spec 11707 2733 11708
spec 11746 11614 11747
refl 11740
law 11749
subst 11743 11739 11616 11748 11750
+ 11736 1
+ 5 11744
= 11752 11753
spec 22 11732 11718
spec 11754 11614 11755
subst 11738 11740 11617 11751 11756
* 1 11725
* 5 11725
+ 11758 11759
* 5 11729
* 17 11729
+ 11761 11762
= 11763 1
+ 11733 11759
+ 11736 11762
= 11766 11752
= 11762 1
* 5 51
* 5 11724
+ 11769 11770
* 17 51
* 17 11728
+ 11772 11773
= 11774 1
+ 5 11770
+ 17 11773
= 11777 25
+ 11619 1
* 17 11779
+ 11621 70
= 11780 11781
* 117 8
+ 153 331
= 11783 11784
all 11785
spec 74 5 1778
spec 11786 5837 11787
spec 11782 272 11788
refl 11776
law 11790
subst 11778 11770 11613 11789 11791
+ 1 11773
= 11774 11793
refl 11771
law 11795
subst 11794 11769 5 6452 11796
subst 11775 11776 11614 11792 11797
* 17 309
+ 11772 70
= 11799 11800
spec 11786 51 11787
spec 11801 11724 11802
subst 11768 11771 11614 11798 11803
refl 11765
law 11805
subst 11767 11759 11614 11804 11806
+ 1 11762
= 11763 11808
= 11761 1
* 1 11724
+ 52 11811
* 5 11728
+ 11769 11813
= 11814 1
+ 1 11811
+ 5 11813
= 11817 8
* 5 11779
+ 11620 59
= 11819 11820
spec 74 1 1778
spec 73 5837 11822
spec 11821 272 11823
refl 11816
law 11825
subst 11818 11811 11732 11824 11826
+ 1 11813
= 11814 11828
spec 53 1 1778
refl 11812
law 11831
subst 11829 52 1 11830 11832
subst 11815 11816 11733 11827 11833
* 5 309
+ 11769 59
= 11835 11836
spec 73 51 11822
spec 11837 11724 11838
subst 11810 11812 11733 11834 11839
refl 11760
law 11841
subst 11809 11758 11733 11840 11842
subst 11764 11765 11734 11807 11843
* 11727 1
+ 59 70
= 11845 11846
spec 80 1 1778
spec 79 5 11848
spec 11847 11725 11849
subst 11731 11760 11734 11844 11850
subst 11731 11734 11617 11757 11851
* 13 9790
* 11727 9817
= 11854 11845
= 9817 1
+ 11724 51
+ 11728 51
= 11858 1
+ 51 272
+ 5837 11860
+ 11619 309
+ 51 11779
= 11862 11863
+ 11658 8
+ 11658 1
+ 5 11866
= 11865 11867
all 11868
spec 34 5837 1778
spec 11869 51 11870
spec 11864 272 11871
+ 5837 6756
+ 589 51
+ 11619 11874
= 11875 11779
+ 1 589
= 1493 11877
spec 15 272 1778
spec 11878 51 11879
refl 11873
law 11881
subst 11876 6756 11860 11880 11882
+ 11728 1
+ 11619 1493
= 11884 11885
+ 11658 5
+ 11887 1
= 11888 11865
all 11889
spec 23 5837 1778
spec 11890 272 11891
spec 11886 51 11892
subst 11859 11873 11861 11883 11893
subst 11859 11861 11725 11872 11894
s 11724
= 1 11858
+ 11724 0
s 11898
+ 11728 0
s 11900
= 11901 198
add0 11724
law 11903
refl 11899
law 11905
subst 11902 11898 11724 11904 11906
addS 11724 0
law 11908
subst 11859 11899 11896 11907 11909
refl 11857
law 11911
subst 11897 11857 11896 11910 11912
= 9817 198
= 9816 1
* 6742 272
* 11860 589
= 11917 1
+ 272 5837
spec 11878 5837 11879
+ 11252 5837
* 51 589
+ 11922 11619
+ 1 11619
= 11923 11924
spec 56 272 1778
refl 11921
law 11927
subst 11925 11252 272 11926 11928
* 11860 1
+ 55 1273
= 11930 11931
+ 51 5
* 11933 1
+ 55 59
= 11934 11935
all 11936
spec 80 51 1778
spec 11937 132 11938
spec 11932 272 11939
subst 11918 11921 11919 11929 11940
subst 11918 11919 11724 11920 11941
= 9816 3252
= 640 1
= 1 6756
= 6756 1
+ 132 0
s 11947
= 6377 198
add0 132
law 11950
refl 11948
law 11952
subst 11949 11947 132 11951 11953
addS 132 0
law 11955
subst 11946 11948 638 11954 11956
refl 6754
law 11958
subst 11945 6754 638 11957 11959
subst 11944 6754 6742 6759 11960
refl 9789
law 11962
subst 11943 638 6742 11961 11963
subst 11915 11916 11724 11942 11964
refl 9790
law 11966
subst 11914 9789 11724 11965 11967
subst 11856 11896 11857 11913 11968
subst 11856 11857 11725 11895 11969
refl 11853
law 11971
subst 11855 9790 11725 11970 11972
= 11582 9822
spec 11108 1 11109
refl 11578
law 11976
subst 11974 8 13 11975 11977
subst 11723 11853 11726 11973 11978
subst 11723 11726 11617 11852 11979
refl 11579
law 11981
subst 11722 11578 11617 11980 11982
subst 11612 11618 11610 11721 11983
subst 11611 11579 11610 11984 11982
+ 11607 11733
+ 7213 132
+ 11621 11987
+ 17 11988
+ 11989 11736
= 11990 1
+ 2733 11606
+ 11603 11992
+ 1 11993
+ 5 11994
+ 927 11988
+ 11620 11996
+ 5 11997
+ 17 11998
= 11999 1
+ 5 11993
+ 1 12001
+ 17 11997
+ 5 12003
= 12004 8
= 12003 1
+ 5 11992
+ 11603 12007
+ 17 11996
+ 11620 12009
= 12010 11639
+ 17 11646
+ 927 25
= 12012 12013
+ 5 118
= 11674 12015
all 12016
spec 34 5 1778
spec 12017 2733 12018
spec 12014 11606 12019
refl 12008
law 12021
subst 12011 12007 11608 12020 12022
+ 17 11639
+ 11620 25
= 12024 12025
spec 12017 11603 12018
spec 12026 11992 12027
subst 12006 12008 11609 12023 12028
refl 12002
law 12030
subst 12005 12001 11609 12029 12031
spec 12017 1 12018
spec 32 11993 12033
subst 12000 12002 11610 12032 12034
+ 11606 11733
+ 5 12036
+ 11988 11736
+ 17 12038
= 12039 25
= 12038 1
+ 2733 11605
+ 11603 12042
+ 1 12043
+ 11604 12044
+ 927 11987
+ 11620 12046
+ 5 12047
+ 11621 12048
= 12049 1
+ 11604 12043
+ 1 12051
+ 11621 12047
+ 5 12053
= 12054 8
= 12053 1
+ 11604 12042
+ 11603 12057
+ 11621 12046
+ 11620 12059
= 12060 11639
+ 11621 11646
+ 11621 1
+ 927 12063
= 12062 12064
+ 11659 1
+ 5 12066
= 11662 12067
all 12068
spec 34 11604 1778
spec 12069 2733 12070
spec 12065 11605 12071
refl 12058
law 12073
subst 12061 12057 11992 12072 12074
+ 11621 11639
+ 11620 12063
= 12076 12077
spec 12069 11603 12070
spec 12078 12042 12079
subst 12056 12058 11993 12075 12080
refl 12052
law 12082
subst 12055 12051 11993 12081 12083
+ 11621 8
+ 5 12063
= 12085 12086
spec 12069 1 12070
spec 12087 12043 12088
subst 12050 12052 11994 12084 12089
+ 11605 11733
+ 11604 12091
+ 11987 11736
+ 11621 12093
= 12094 12063
= 12093 1
+ 2733 117
+ 11603 12097
+ 1 12098
+ 273 12099
+ 927 132
+ 11620 12101
+ 5 12102
+ 7213 12103
= 12104 1
+ 273 12098
+ 1 12106
+ 7213 12102
+ 5 12108
= 12109 8
= 12108 1
+ 273 12097
+ 11603 12112
+ 7213 12101
+ 11620 12114
= 12115 11639
+ 7213 11646
+ 927 11655
= 12117 12118
+ 8026 8
+ 8026 1
+ 5 12121
= 12120 12122
all 12123
spec 34 273 1778
spec 12124 2733 12125
spec 12119 117 12126
refl 12113
law 12128
subst 12116 12112 12042 12127 12129
+ 7213 11639
+ 11620 11655
= 12131 12132
spec 12124 11603 12125
spec 12133 12097 12134
subst 12111 12113 12043 12130 12135
refl 12107
law 12137
subst 12110 12106 12043 12136 12138
+ 7213 8
+ 5 11655
= 12140 12141
spec 12124 1 12125
spec 12142 12098 12143
subst 12105 12107 12044 12139 12144
+ 117 11733
+ 273 12146
+ 132 11736
+ 7213 12148
= 12149 11655
= 12148 1
+ 117 11732
+ 1 12152
+ 132 11735
+ 5 12154
= 12155 8
= 12154 1
+ 117 2733
+ 11603 12158
+ 132 927
+ 11620 12160
= 12161 11639
= 133 10548
spec 15 117 1778
spec 12163 2733 12164
refl 12159
law 12166
subst 12162 12158 12097 12165 12167
+ 132 11639
+ 11620 133
= 12169 12170
+ 272 8
+ 5 1334
= 12172 12173
all 12174
spec 34 117 1778
spec 12175 11603 12176
spec 12171 2733 12177
subst 12157 12159 12098 12168 12178
refl 12153
law 12180
subst 12156 12152 12098 12179 12181
spec 12175 1 12176
spec 6749 11732 12183
subst 12151 12153 12099 12182 12184
refl 12147
law 12186
subst 12150 12146 12099 12185 12187
+ 11987 1
+ 7213 133
= 12189 12190
+ 8026 5
+ 12192 1
= 12193 12120
all 12194
spec 23 273 1778
spec 12195 117 12196
spec 12191 11733 12197
subst 12096 12147 12100 12188 12198
subst 12096 12100 12044 12145 12199
refl 12092
law 12201
subst 12095 12091 12044 12200 12202
+ 11988 1
+ 11621 12189
= 12204 12205
spec 11664 11605 11665
spec 12206 11733 12207
subst 12041 12092 12045 12203 12208
subst 12041 12045 11994 12090 12209
refl 12037
law 12211
subst 12040 12036 11994 12210 12212
+ 11989 1
+ 17 12204
= 12214 12215
spec 11676 11606 11677
spec 12216 11733 12217
subst 11991 12037 11995 12213 12218
subst 11991 11995 11610 12035 12219
+ 11607 10377
+ 11989 11595
= 12222 12214
= 11595 1
* 11725 1
* 11729 5
= 12226 1
* 11724 1
+ 55 12228
* 11728 5
+ 238 12230
= 12231 1
+ 1 12228
+ 5 12230
= 12234 8
= 12230 1
+ 5883 1273
* 11619 5
+ 12238 7949
= 12239 1
+ 11603 1273
+ 11620 7949
= 12242 11639
= 1544 3252
spec 66 272 1778
spec 12244 1 12245
refl 12241
law 12247
subst 12243 1273 2733 12246 12248
+ 1 7949
= 12239 12250
= 12238 1
* 132 2733
* 272 927
= 12254 1
* 2268 272
* 273 1
* 5 1273
= 12257 12258
spec 85 132 6623
spec 12259 272 12260
* 1418 272
* 5866 589
= 12263 3252
spec 3727 1 3728
refl 12262
law 12266
subst 12264 1418 2268 12265 12267
= 1 12263
spec 7953 1 7954
spec 5869 272 12270
subst 12269 12262 12253 12271 12267
subst 12255 12262 12256 12268 12272
subst 12255 12256 11603 12261 12273
* 272 7949
= 12275 1273
refl 5884
law 12277
subst 12276 1273 2733 12246 12278
* 11619 1
* 272 1544
= 12280 12281
spec 7953 272 7954
spec 12282 1 12283
subst 12252 5884 12253 12279 12284
subst 12252 12253 11603 12274 12285
refl 12237
law 12287
subst 12251 5883 11603 12286 12288
subst 12240 12241 11732 12249 12289
* 11728 1
+ 12280 1544
= 12291 12292
* 11887 1
* 11658 1
+ 12295 59
= 12294 12296
all 12297
spec 80 5837 1778
spec 12298 272 12299
spec 12293 1 12300
subst 12236 12237 11732 12290 12301
refl 12233
law 12303
subst 12235 12228 11732 12302 12304
+ 1 12230
= 12231 12306
refl 12229
law 12308
subst 12307 55 1 2146 12309
subst 12232 12233 11733 12305 12310
* 11729 1
+ 55 12291
= 12312 12313
spec 11937 11724 11938
spec 12314 1 12315
subst 12227 12229 11733 12311 12316
= 11595 64
subst 12318 9790 11725 11970 11598
subst 12224 12225 11733 12317 12319
refl 12221
law 12321
subst 12223 10377 11733 12320 12322
+ 1 11595
= 11601 12324
= 11592 1
= 11592 10548
= 11591 1
= 11591 70
refl 11585
law 12330
subst 12329 9790 11725 11970 12331
subst 12328 11759 11614 11804 12332
refl 11586
law 12334
subst 12327 11585 11614 12333 12335
subst 12326 11642 11607 11680 12336
+ 11586 10377
refl 12338
law 12339
subst 12325 11586 11607 12337 12340
subst 11602 12221 11986 12323 12341
subst 11602 11986 11610 12220 12342
subst 11602 11610 11579 11985 12343
subst 11594 10377 17 11600 12344
subst 11584 11586 589 11590 12345
mp 11580 11581 12346
intro 12347
mp 11577 1778 12348
intro 12349
gen 12350
mp 11571 1778 12351
intro 12352
dne 12353
mp 11568 1778 12354
intro 12355
gen 12356
mp 542 11563 12357
intro 12358
dne 12359
mp 556 11557 12360
intro 12361
intro 12362
intro 12363
gen 12364
gen 12365
gen 12366
gen 12367
gen 12368
mp 566 11550 12369
intro 12370
+ 5825 17
* 743 12372
+ 117 12373
= 12374 1
* 1 5843
* 1 3023
* 117 117
* 17 12378
* 1 12379
+ 17 3023
+ 5 12381
+ 12380 12382
+ 12377 12383
+ 12376 12384
+ 64 12385
* 5 12372
+ 12387 117
* 12388 638
+ 12389 17
= 1 12390
= 12390 1
+ 12380 12381
+ 12377 12393
+ 12376 12394
+ 64 12395
+ 12396 5
* 5 5827
* 132 132
* 117 12399
* 5 12400
+ 117 5833
+ 12401 12402
+ 5834 12403
+ 12398 12404
+ 3015 12405
+ 12406 17
= 12407 1
+ 12395 5
+ 64 12409
+ 12405 17
+ 3015 12411
+ 3015 1
= 12412 12413
= 12411 1
+ 12394 5
+ 12376 12416
+ 12404 17
+ 12398 12418
+ 12398 1
= 12419 12420
= 12418 1
+ 12393 5
+ 12377 12423
+ 12403 17
+ 5834 12425
+ 5834 1
= 12426 12427
= 12425 1
+ 12381 5
+ 12380 12430
+ 12402 17
+ 12401 12432
+ 12401 1
= 12433 12434
= 12432 1
+ 5 3023
+ 17 12437
+ 117 25
+ 17 118
= 12439 12440
spec 6750 5 6751
spec 12441 3023 12442
+ 3023 5
+ 17 12444
+ 5833 17
+ 117 12446
= 12447 118
+ 5833 1
+ 1 5833
= 12449 12450
spec 15 3023 1778
spec 12451 5 12452
refl 12445
law 12454
subst 12448 12444 12437 12453 12455
+ 12402 1
+ 117 12449
= 12457 12458
spec 6769 3023 6770
spec 12459 5 12460
subst 12436 12445 12438 12456 12461
subst 12436 12438 12382 12443 12462
refl 12431
law 12464
subst 12435 12430 12382 12463 12465
+ 12403 1
+ 12401 12457
= 12467 12468
* 272 272
* 132 12470
* 17 12471
+ 12472 5
+ 12473 1
+ 12472 8
= 12474 12475
all 12476
spec 23 12380 1778
spec 12477 12381 12478
spec 12469 5 12479
subst 12429 12431 12383 12466 12480
refl 12424
law 12482
subst 12428 12423 12383 12481 12483
+ 12404 1
+ 5834 12467
= 12485 12486
* 17 5837
+ 12488 5
+ 12489 1
+ 12488 8
= 12490 12491
all 12492
spec 23 12377 1778
spec 12493 12393 12494
spec 12487 5 12495
subst 12422 12424 12384 12484 12496
refl 12417
law 12498
subst 12421 12416 12384 12497 12499
+ 12405 1
+ 12398 12485
= 12501 12502
* 17 874
+ 12504 5
+ 12505 1
+ 12504 8
= 12506 12507
all 12508
spec 23 12376 1778
spec 12509 12394 12510
spec 12503 5 12511
subst 12415 12417 12385 12500 12512
refl 12410
law 12514
subst 12414 12409 12385 12513 12515
+ 12406 1
+ 3015 12501
= 12517 12518
+ 12444 1
+ 3023 8
= 12520 12521
all 12522
spec 23 64 1778
spec 12523 12395 12524
spec 12519 5 12525
subst 12408 12410 12386 12516 12526
= 12390 42
= 12389 1
+ 12377 17
+ 64 12530
* 12531 6686
+ 5834 117
+ 3015 12533
* 12534 6742
= 12535 1
+ 64 12376
+ 12537 12394
+ 3015 12398
+ 12539 1
+ 3015 12420
= 12540 12541
spec 12523 12376 12524
spec 12542 12394 12543
* 64 6686
* 12530 6686
+ 12545 12546
* 3015 6742
* 12533 6742
+ 12548 12549
= 12550 1
+ 12537 12546
+ 12539 12549
= 12553 12540
= 12549 1
+ 12377 12380
+ 12556 12381
+ 5834 12401
+ 12558 1
+ 5834 12434
= 12559 12560
spec 12493 12380 12494
spec 12561 12381 12562
* 12377 6686
* 17 6686
+ 12564 12565
* 5834 6742
* 117 6742
+ 12567 12568
= 12569 1
+ 12556 12565
+ 12558 12568
= 12572 12559
= 12568 1
+ 11772 3023
* 117 51
+ 12576 5833
= 12577 12450
spec 53 17 1778
refl 12575
law 12580
subst 12578 11772 17 12579 12581
* 117 309
+ 12576 331
= 12583 12584
* 132 8
+ 4203 1418
= 12586 12587
all 12588
spec 74 17 1778
spec 12589 51 12590
spec 12585 117 12591
subst 12574 12575 12381 12582 12592
refl 12571
law 12594
subst 12573 12565 12381 12593 12595
+ 1 12568
= 12569 12597
= 12567 1
* 12377 51
* 12377 117
+ 12600 12601
* 5834 51
* 5834 132
+ 12603 12604
= 12605 1
+ 12377 12601
+ 5834 12604
= 12608 12427
= 12604 1
* 3023 117
* 1 12611
* 5833 132
* 5 12613
= 12614 59
* 5833 1
* 117 1418
= 12616 12617
all 6634
spec 86 17 1778
spec 12619 117 12620
spec 12618 117 12621
refl 12612
law 12623
subst 12615 12611 12379 12622 12624
* 5834 1
* 5 12616
= 12626 12627
spec 85 3023 6623
spec 12628 117 12629
subst 12610 12612 12380 12625 12630
refl 12607
law 12632
subst 12609 12601 12380 12631 12633
+ 1 12604
= 12605 12635
spec 53 12377 1778
refl 12602
law 12638
subst 12636 12600 12377 12637 12639
subst 12606 12607 12556 12634 12640
* 5834 309
+ 12603 12626
= 12642 12643
* 12488 8
* 12488 5
* 12488 1
+ 12646 12647
= 12645 12648
all 12649
spec 74 12377 1778
spec 12650 51 12651
spec 12644 117 12652
subst 12599 12602 12556 12641 12653
refl 12566
law 12655
subst 12598 12564 12556 12654 12656
subst 12570 12571 12557 12596 12657
* 12533 1
+ 12626 331
= 12659 12660
* 12489 1
+ 12647 59
= 12662 12663
all 12664
spec 80 12377 1778
spec 12665 17 12666
spec 12661 6686 12667
subst 12555 12566 12557 12658 12668
subst 12555 12557 12394 12563 12669
refl 12552
law 12671
subst 12554 12546 12394 12670 12672
+ 1 12549
= 12550 12674
= 12548 1
* 64 51
* 64 117
+ 12677 12678
* 3015 51
* 3015 132
+ 12680 12681
= 12682 1
+ 64 12678
+ 3015 12681
= 12685 12413
* 3015 1
* 5 70
= 12687 12688
spec 85 5 6623
spec 12689 117 12690
refl 12684
law 12692
subst 12686 12678 12376 12691 12693
+ 1 12681
= 12682 12695
spec 53 64 1778
refl 12679
law 12698
subst 12696 12677 64 12697 12699
subst 12683 12684 12537 12694 12700
* 3015 309
+ 12680 12687
= 12702 12703
* 3023 8
* 3023 5
* 3023 1
+ 12706 12707
= 12705 12708
all 12709
spec 74 64 1778
spec 12710 51 12711
spec 12704 117 12712
subst 12676 12679 12537 12701 12713
refl 12547
law 12715
subst 12675 12545 12537 12714 12716
subst 12551 12552 12538 12673 12717
* 12534 1
+ 12687 12659
= 12719 12720
* 12444 1
+ 12707 59
= 12722 12723
all 12724
spec 80 64 1778
spec 12725 12530 12726
spec 12721 6686 12727
subst 12536 12547 12538 12718 12728
subst 12536 12538 12396 12544 12729
* 12531 376
* 12534 638
= 12732 12719
= 638 1
spec 12163 51 12164
= 1 6754
= 6754 1
= 11948 198
add0 117
law 12739
refl 6721
law 12741
subst 12738 6469 117 12740 12742
addS 117 0
law 12744
subst 12737 6721 376 12743 12745
refl 6717
law 12747
subst 12736 6717 376 12746 12748
subst 12734 6717 6686 12735 12749
refl 12731
law 12751
subst 12733 376 6686 12750 12752
* 1 638
= 12389 12754
= 12388 1
+ 64 12377
+ 12757 17
+ 3015 5834
+ 12759 1
+ 3015 12427
= 12760 12761
spec 12523 12377 12524
spec 12762 17 12763
= 12388 6713
= 12387 1
* 1 12437
* 5 25
+ 3015 59
= 12768 12769
spec 73 5 11822
spec 12770 3023 12771
= 12387 59
= 12372 1
= 12372 42
spec 5857 17 5858
refl 522
law 12777
subst 12775 426 3023 12776 12778
subst 12774 12444 12437 12453 12779
refl 525
law 12781
subst 12773 522 12437 12780 12782
subst 12766 12767 12757 12772 12783
refl 526
law 12785
subst 12765 525 12757 12784 12786
subst 12756 12758 12531 12764 12787
refl 527
law 12789
subst 12755 526 12531 12788 12790
subst 12529 12731 12532 12753 12791
subst 12529 12532 12396 12730 12792
refl 528
law 12794
subst 12528 527 12396 12793 12795
subst 12392 12397 12386 12527 12796
subst 12391 528 12386 12797 12795
+ 12380 12437
+ 12377 12799
+ 12376 12800
+ 64 12801
+ 17 12802
+ 17 5833
+ 12401 12804
+ 5834 12805
+ 12398 12806
+ 3015 12807
+ 117 12808
= 12809 1
+ 17 12801
+ 64 12811
+ 117 12807
+ 3015 12813
= 12814 12413
= 12813 1
+ 17 12800
+ 12376 12817
+ 117 12806
+ 12398 12819
= 12820 12420
= 12819 1
+ 17 12799
+ 12377 12823
+ 117 12805
+ 5834 12825
= 12826 12427
= 12825 1
+ 12380 12438
+ 117 12804
+ 12401 12830
= 12831 12434
refl 12829
law 12833
subst 12832 12438 12382 12443 12834
+ 117 12434
+ 12401 118
= 12836 12837
spec 6750 12380 6751
spec 12838 12437 12839
subst 12828 12829 12383 12835 12840
refl 12824
law 12842
subst 12827 12823 12383 12841 12843
+ 117 12427
+ 5834 118
= 12845 12846
spec 6750 12377 6751
spec 12847 12799 12848
subst 12822 12824 12384 12844 12849
refl 12818
law 12851
subst 12821 12817 12384 12850 12852
+ 117 12420
+ 12398 118
= 12854 12855
spec 6750 12376 6751
spec 12856 12800 12857
subst 12816 12818 12385 12853 12858
refl 12812
law 12860
subst 12815 12811 12385 12859 12861
+ 117 12413
+ 3015 118
= 12863 12864
spec 6750 64 6751
spec 12865 12801 12866
subst 12810 12812 12386 12862 12867
= 12374 118
= 12373 1
+ 1 1048
+ 51 12871
* 12872 12437
+ 5 3011
+ 51 12874
* 12875 12804
= 12876 1
+ 12376 12556
+ 64 12878
+ 12437 12879
+ 12398 12558
+ 3015 12881
+ 12804 12882
= 12883 1
+ 12380 3023
+ 12377 12885
+ 12376 12886
+ 64 12887
+ 5 12888
+ 12401 5833
+ 5834 12890
+ 12398 12891
+ 3015 12892
+ 17 12893
= 12894 1
+ 5 12887
+ 64 12896
+ 17 12892
+ 3015 12898
= 12899 12413
= 12898 1
+ 5 12886
+ 12376 12902
+ 17 12891
+ 12398 12904
= 12905 12420
= 12904 1
+ 5 12885
+ 12377 12908
+ 17 12890
+ 5834 12910
= 12911 12427
+ 17 12434
+ 12401 25
= 12913 12914
spec 12017 12380 12018
spec 12915 3023 12916
refl 12909
law 12918
subst 12912 12908 12799 12917 12919
+ 17 12427
+ 5834 25
= 12921 12922
spec 12017 12377 12018
spec 12923 12885 12924
subst 12907 12909 12800 12920 12925
refl 12903
law 12927
subst 12906 12902 12800 12926 12928
+ 17 12420
+ 12398 25
= 12930 12931
spec 12017 12376 12018
spec 12932 12886 12933
subst 12901 12903 12801 12929 12934
refl 12897
law 12936
subst 12900 12896 12801 12935 12937
+ 17 12413
+ 3015 25
= 12939 12940
spec 12017 64 12018
spec 12941 12887 12942
subst 12895 12897 12802 12938 12943
+ 3023 12879
+ 5 12945
+ 5833 12882
+ 17 12947
= 12948 25
= 12947 1
+ 3023 12878
+ 64 12951
+ 5833 12881
+ 3015 12953
= 12954 12413
= 12953 1
+ 3023 12556
+ 12376 12957
+ 5833 12558
+ 12398 12959
= 12960 12420
= 12959 1
+ 3023 12380
+ 12377 12963
+ 5833 12401
+ 5834 12965
= 12966 12427
spec 12451 12380 12452
refl 12964
law 12969
subst 12967 12963 12885 12968 12970
+ 5833 12427
+ 5834 12449
= 12972 12973
+ 5837 8
+ 5837 1
+ 5 12976
= 12975 12977
all 12978
spec 34 3023 1778
spec 12979 12377 12980
spec 12974 12380 12981
subst 12962 12964 12886 12971 12982
refl 12958
law 12984
subst 12961 12957 12886 12983 12985
+ 5833 12420
+ 12398 12449
= 12987 12988
spec 12979 12376 12980
spec 12989 12556 12990
subst 12956 12958 12887 12986 12991
refl 12952
law 12993
subst 12955 12951 12887 12992 12994
+ 5833 12413
+ 3015 12449
= 12996 12997
spec 12979 64 12980
spec 12998 12878 12999
subst 12950 12952 12888 12995 13000
refl 12946
law 13002
subst 12949 12945 12888 13001 13003
+ 12804 1
+ 17 12449
= 13005 13006
spec 11676 3023 11677
spec 13007 12879 13008
subst 12884 12946 12889 13004 13009
subst 12884 12889 12802 12944 13010
* 51 12437
* 12871 12437
+ 13012 13013
* 51 12804
* 12874 12804
+ 13015 13016
= 13017 1
+ 12437 13013
+ 12804 13016
= 13020 13005
= 13016 1
+ 12376 12380
+ 12757 13023
+ 12398 12401
+ 12759 13025
= 13026 1
+ 12377 13023
+ 64 13028
+ 5834 13025
+ 3015 13030
= 13031 12413
+ 5834 12420
+ 12398 12427
= 13033 13034
+ 12488 1
+ 5 13036
= 12491 13037
all 13038
spec 34 12377 1778
spec 13039 12376 13040
spec 13035 12380 13041
refl 13029
law 13043
subst 13032 13028 12878 13042 13044
spec 12762 13023 12763
subst 13027 13029 12879 13045 13046
* 1048 12437
+ 12767 13048
* 5 12804
* 3011 12804
+ 13050 13051
= 13052 1
+ 12757 13048
+ 12759 13051
= 13055 12760
= 13051 1
* 1048 5
* 1048 3023
+ 13058 13059
* 3011 17
* 3011 5833
+ 13061 13062
= 13063 1
+ 12376 13059
+ 12398 13062
= 13066 12420
= 13062 1
* 117 3023
* 1 13069
* 132 5833
* 5 13071
= 13072 59
= 13071 1
* 426 117
* 5825 132
= 13076 2268
refl 13075
law 13078
subst 13077 426 3023 12776 13079
= 1 13076
* 5825 1
* 132 331
= 13082 13083
spec 5870 17 5871
spec 13084 117 13085
subst 13081 13075 13069 13086 13079
subst 13074 13075 12611 13080 13087
subst 13074 12611 12379 12622 13088
refl 13070
law 13090
subst 13073 13069 12379 13089 13091
spec 6622 3023 6624
subst 13068 13070 12380 13092 13093
refl 13065
law 13095
subst 13067 13059 12380 13094 13096
+ 1 13062
= 13063 13098
= 13061 1
* 1 153
* 5 151
= 13102 59
refl 13101
law 13104
subst 13103 153 5843 5859 13105
spec 6622 5 6624
subst 13100 13101 12376 13106 13107
refl 13060
law 13109
subst 13099 13058 12376 13108 13110
subst 13064 13065 13023 13097 13111
* 3011 25
+ 13061 6620
= 13113 13114
* 3012 8
* 3012 5
* 3012 1
+ 13117 13118
= 13116 13119
all 13120
spec 74 1048 1778
spec 13121 5 13122
spec 13115 3023 13123
subst 13057 13060 13023 13112 13124
refl 13054
law 13126
subst 13056 13048 13023 13125 13127
+ 1 13051
= 13052 13129
refl 13049
law 13131
subst 13130 12767 12757 12772 13132
subst 13053 13054 13024 13128 13133
* 12874 1
+ 59 6620
= 13135 13136
spec 79 1048 11848
spec 13137 12437 13138
subst 13022 13049 13024 13134 13139
subst 13022 13024 12879 13047 13140
refl 13019
law 13142
subst 13021 13013 12879 13141 13143
+ 1 13016
= 13017 13145
= 13015 1
* 51 3023
+ 238 13148
* 51 5833
+ 2574 13150
= 13151 1
+ 5 13148
+ 17 13150
= 13154 25
spec 56 3023 1778
refl 13153
law 13157
subst 13155 13148 3023 13156 13158
+ 1 13150
= 13151 13160
spec 56 5 1778
refl 13149
law 13163
subst 13161 238 5 13162 13164
subst 13152 13153 12437 13159 13165
* 51 25
+ 2574 55
= 13167 13168
* 51 8
+ 238 55
= 13170 13171
all 13172
spec 74 51 1778
spec 13173 5 13174
spec 13169 3023 13175
subst 13147 13149 12437 13166 13176
refl 13014
law 13178
subst 13146 13012 12437 13177 13179
subst 13018 13019 12880 13144 13180
* 12875 1
+ 55 13135
= 13182 13183
spec 11937 12871 11938
spec 13184 12437 13185
subst 12877 13014 12880 13181 13186
subst 12877 12880 12802 13011 13187
* 12872 522
* 12875 12372
= 13190 13182
refl 13189
law 13192
subst 13191 522 12437 12780 13193
* 1 12372
= 12373 13195
= 743 1
+ 12871 51
+ 12874 51
= 13199 1
+ 51 1048
+ 1 13201
+ 5 309
+ 51 8
= 13203 13204
spec 34 1 1778
spec 33 51 13206
spec 13205 1048 13207
+ 1048 51
+ 1 13209
+ 3011 51
+ 5 13211
= 13212 8
+ 3011 1
+ 1 3011
= 13214 13215
spec 15 1048 1778
spec 13216 51 13217
refl 13210
law 13219
subst 13213 13209 13201 13218 13220
+ 12874 1
+ 5 13214
= 13222 13223
spec 22 1048 11718
spec 13224 51 13225
subst 13200 13210 13202 13221 13226
subst 13200 13202 12872 13208 13227
s 12871
= 1 13199
+ 12871 0
s 13231
+ 12874 0
s 13233
= 13234 198
add0 12871
law 13236
refl 13232
law 13238
subst 13235 13231 12871 13237 13239
addS 12871 0
law 13241
subst 13200 13232 13229 13240 13242
refl 13198
law 13244
subst 13230 13198 13229 13243 13245
= 743 198
= 645 1
* 6686 1
* 6742 5
= 13250 1
+ 55 331
+ 238 4203
= 13253 1
+ 1 331
+ 5 4203
= 13256 8
refl 13255
law 13258
subst 13257 331 1048 6627 13259
+ 1 4203
= 13253 13261
refl 13252
law 13263
subst 13262 55 1 2146 13264
subst 13254 13255 12871 13260 13265
* 6742 1
+ 55 1418
= 13267 13268
spec 11937 117 11938
spec 13269 1 13270
subst 13251 13252 12871 13266 13271
= 645 64
refl 381
law 13274
subst 13273 376 6686 12750 13275
subst 13248 13249 12871 13272 13276
refl 521
law 13278
subst 13247 381 12871 13277 13279
subst 13197 13229 13198 13246 13280
subst 13197 13198 12872 13228 13281
refl 523
law 13283
subst 13196 521 12872 13282 13284
subst 12870 13189 12873 13194 13285
subst 12870 12873 12802 13188 13286
refl 524
law 13288
subst 12869 523 12802 13287 13289
subst 12375 12803 12386 12868 13290
subst 12375 12386 528 12798 13291
gen 13292
gen 13293
gen 13294
gen 13295
mp 533 12371 13296
intro 13297
imp 500 11139
all 13299
imp 13300 89
all 13301
imp 13302 89
imp 209 13303
all 13304
spec 13304 1 1778
spec 97 1 1778
mp 97 13306 13307
intro 13308
imp 380 11139
all 13310
imp 13311 89
all 13312
imp 13313 89
imp 456 13314
imp 13304 13315
all 13316
= 7 0
imp 13318 89
all 13319
imp 13320 89
imp 13321 511
all 13322
imp 13323 89
all 13324
imp 13325 89
imp 102 13326
ind 13304
* 6 117
s 13329
* 13330 1
* 258 0
s 13332
= 13331 13333
imp 13334 89
all 13335
imp 13336 89
imp 13321 13337
all 13338
spec 13324 0 1778
spec 186 1 1778
imp 102 191
imp 256 13342
= 742 17
imp 13344 89
all 13345
imp 13346 89
imp 113 7532
imp 13347 13348
all 13349
spec 130 198 1778
spec 13350 0 13351
spec 13343 1 13352
mp 13321 13353 1778
mp 102 13354 4212
mp 185 13341 13355
intro 13356
dne 13357
intro 13358
gen 13359
mp 13339 13340 13360
intro 13361
intro 13362
mp 13327 13328 13363
spec 10336 5 10337
mp 107 13365 10339
mp 456 13366 1778
mp 209 1778 13367
= 7 638
imp 13369 89
all 13370
imp 13371 89
* 9817 17
s 13373
= 11149 13374
imp 13375 89
all 13376
imp 13377 89
imp 13372 13378
all 13379
imp 13380 89
all 13381
imp 13382 89
* 461 5
= 13384 11345
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
= 118 117
imp 13391 89
all 13392
imp 13393 89
* 591 5
= 13395 11356
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 11130 13402
imp 11284 13403
imp 9815 13404
imp 3775 13405
imp 9378 4335
imp 322 13407
all 13408
* 762 5
s 11381
= 13410 13411
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 456 13418
imp 9942 13419
imp 13409 13420
imp 9861 13421
all 13422
= 309 596
imp 13424 89
all 13425
imp 13426 89
imp 441 4356
imp 322 13428
all 13429
* 795 5
* 9087 1
s 13432
= 13431 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 456 13440
imp 452 13441
imp 13430 13442
imp 13427 13443
all 13444
all 13445
spec 477 117 1778
spec 13446 17 13447
spec 13423 17 13448
spec 13406 5 13449
mp 437 13450 1778
mp 448 13451 1778
spec 97 17 1778
mp 13394 13452 13453
mp 817 13454 1778
= 7 640
imp 13456 89
all 13457
imp 13458 89
* 11486 17
s 13460
= 11518 13461
imp 13462 89
all 13463
imp 13464 89
imp 13459 13465
all 13466
imp 13467 89
all 13468
imp 13469 89
= 7 866
imp 13471 89
all 13472
imp 13473 89
* 10086 1
* 10117 17
s 13476
= 13475 13477
imp 13478 89
all 13479
imp 13480 89
imp 13474 13481
all 13482
imp 13483 89
all 13484
imp 13485 89
* 132 13461
+ 13487 17
* 11486 13488
s 13489
= 11518 13490
imp 13491 89
all 13492
imp 13493 89
imp 13459 13494
all 13495
* 17 11345
+ 13497 1
spec 13484 13498 1778
* 795 1
= 13500 5
imp 13501 89
all 13502
imp 13503 89
s 11595
* 11198 13505
* 117 13505
+ 13507 5
* 9817 13508
s 13509
= 1 13490
* 11486 1
s 13512
* 132 13513
+ 13514 1
* 11486 13515
s 13516
* 11488 13513
= 13517 13518
* 10117 1
s 13520
* 5 13521
+ 13522 1
* 10117 13523
s 13524
* 10117 5
s 13526
* 13527 13521
= 13525 13528
all 13529
spec 488 9817 1778
spec 13530 117 13531
spec 13519 5 13532
refl 13510
law 13534
subst 13511 13510 13506 13533 13535
imp 1839 89
* 11488 13461
= 11518 13538
imp 13539 89
all 13540
imp 13541 89
* 10117 272
s 13543
= 13500 13544
imp 13545 89
all 13546
imp 13547 89
* 13544 5
= 13500 13549
imp 13550 89
all 13551
imp 13552 89
imp 13548 13553
= 11438 17
imp 13555 89
all 13556
imp 13557 89
= 11438 69
imp 13559 89
all 13560
imp 13561 89
imp 13558 13562
all 13563
* 198 589
s 13565
spec 342 13566 1778
spec 13564 11198 13567
spec 13554 13505 13568
= 7 272
imp 13570 89
all 13571
imp 13572 89
= 13475 13544
imp 13574 89
all 13575
imp 13576 89
imp 11515 13577
spec 13578 1 1778
spec 214 132 11082
spec 345 1 1778
spec 344 132 13581
mp 13459 13582 1778
mp 4313 13580 13583
mp 13537 13584 1778
mp 13573 13579 13585
mp 11522 13569 13586
mp 13542 1778 13587
intro 13588
* 10117 117
s 13590
* 13544 13591
= 13475 13592
imp 13593 89
all 13594
imp 13595 89
subst 1721 1 132 1778 2987
* 866 767
s 13598
* 13599 1
= 13600 5
imp 13601 89
all 13602
imp 13603 89
* 13505 11198
= 1 13538
* 11488 1
* 1 11488
= 13607 13608
spec 66 11198 1778
spec 13609 13505 13610
refl 13506
law 13612
subst 13606 13506 13605 13611 13613
* 9057 1
= 13615 13461
imp 13616 89
all 13617
imp 13618 89
= 13600 13591
imp 13620 89
all 13621
imp 13622 89
* 13591 5
= 13600 13624
imp 13625 89
all 13626
imp 13627 89
imp 13623 13628
* 1286 800
s 13630
* 13631 1
= 13632 17
imp 13633 89
all 13634
imp 13635 89
= 13632 69
imp 13637 89
all 13638
imp 13639 89
imp 13636 13640
all 13641
spec 342 9028 1778
spec 13642 13505 13643
spec 13629 11198 13644
* 9028 17
= 13646 13505
spec 13617 17 1778
mp 13647 13648 1778
intro 13649
mp 13619 13645 13650
subst 13604 13605 13506 13614 13651
subst 13596 132 1 13597 13652
mp 13542 1778 13653
intro 13654
mp 13537 13589 13655
intro 13656
dne 13657
subst 13504 13506 13510 13536 13658
intro 13659
gen 13660
mp 13496 13499 13661
intro 13662
mp 13486 1778 13663
intro 13664
gen 13665
mp 13387 1778 13666
intro 13667
dne 13668
mp 13470 1778 13669
intro 13670
gen 13671
mp 13390 13455 13672
intro 13673
dne 13674
mp 13383 1778 13675
intro 13676
gen 13677
mp 13302 13368 13678
intro 13679
dne 13680
intro 13681
intro 13682
gen 13683
mp 13317 13364 13684
mp 13305 13309 13685
intro 13686
intro 13687
gen 13688
gen 13689
mp 520 13298 13690
intro 13691
s 153
* 17 13693
+ 13694 5
* 117 13695
s 13696
= 13697 1
* 17 17
* 5 13699
* 1 13700
+ 1369 3015
+ 13701 13702
+ 51 13703
s 426
* 13705 13693
= 1 13706
= 13706 1
+ 51 3015
+ 51 1369
* 13709 13710
+ 51 3023
+ 51 5843
* 13712 13713
= 13714 1
+ 13701 3015
+ 13710 13716
* 5 12379
+ 13718 3023
+ 13713 13719
= 13720 1
+ 1369 13716
+ 51 13722
+ 5843 13719
+ 51 13724
= 13725 309
+ 13718 1
+ 5843 13727
+ 5843 1
+ 13718 13729
= 13728 13730
+ 5827 8
+ 5827 1
+ 5 13733
= 13732 13734
all 13735
spec 34 1369 1778
spec 13736 13701 13737
spec 13731 3015 13738
refl 13723
law 13740
subst 13726 13722 13703 13739 13741
+ 13713 1
+ 51 13729
= 13743 13744
+ 11933 1
= 13746 13204
all 13747
spec 23 51 1778
spec 13748 1369 13749
spec 13745 13716 13750
subst 13721 13723 13704 13742 13751
* 51 13710
* 3015 13710
+ 13753 13754
* 51 13713
* 3023 13713
+ 13756 13757
= 13758 1
+ 13710 13754
+ 13713 13757
= 13761 13743
= 13757 1
+ 3015 13701
+ 3023 1
+ 1 3023
= 13765 13766
spec 15 3015 1778
spec 13767 13701 13768
* 3015 1369
+ 12680 13770
* 3023 51
* 3023 5843
+ 13772 13773
= 13774 1
+ 3015 13770
+ 3023 13773
= 13777 13765
= 13773 1
* 1 13699
* 5 13780
* 5 12378
* 17 13782
= 13783 1
* 64 13699
spec 12689 13699 12690
* 59 13699
* 69 12378
* 1 12378
= 13788 13789
= 70 1369
spec 66 5 1778
spec 13791 1 13792
refl 13787
law 13794
subst 13790 59 64 13793 13795
= 1 13788
spec 5851 1 5852
spec 84 13699 13798
subst 13797 13787 13781 13799 13795
subst 13784 13787 13785 13796 13800
subst 13784 13785 13701 13786 13801
* 17 1369
* 5 13803
* 117 5843
* 17 13805
= 13806 70
= 13805 1
* 1369 17
* 5843 1
* 5 331
= 13810 13811
spec 85 17 6623
spec 13812 17 13813
* 70 17
* 153 117
= 13816 1048
spec 3017 1 3018
refl 13815
law 13819
subst 13817 70 1369 13818 13820
= 1 13816
spec 12619 1 12620
spec 5850 17 13823
subst 13822 13815 13803 13824 13820
subst 13808 13815 13809 13821 13825
subst 13808 13809 13780 13814 13826
refl 13804
law 13828
subst 13807 13803 13780 13827 13829
* 17 331
= 12707 13831
spec 5851 17 5852
spec 13832 1369 13833
subst 13779 13804 13781 13830 13834
subst 13779 13781 13701 13802 13835
refl 13776
law 13837
subst 13778 13770 13701 13836 13838
+ 1 13773
= 13774 13840
spec 53 3015 1778
refl 13771
law 13843
subst 13841 12680 3015 13842 13844
subst 13775 13776 13764 13839 13845
* 3023 309
+ 13772 12707
= 13847 13848
* 5833 8
+ 5836 12616
= 13850 13851
all 13852
spec 74 3015 1778
spec 13853 51 13854
spec 13849 1369 13855
subst 13763 13771 13764 13846 13856
subst 13763 13764 13716 13769 13857
refl 13760
law 13859
subst 13762 13754 13716 13858 13860
+ 1 13757
= 13758 13862
= 13756 1
* 51 51
* 51 1369
+ 13865 13866
* 51 5843
+ 13865 13868
= 13869 1
+ 51 13866
+ 51 13868
= 13872 309
spec 56 1369 1778
refl 13871
law 13875
subst 13873 13866 1369 13874 13876
+ 1 13868
= 13869 13878
spec 56 51 1778
refl 13867
law 13881
subst 13879 13865 51 13880 13882
subst 13870 13871 13710 13877 13883
* 51 309
+ 13865 55
= 13885 13886
spec 13173 51 13174
spec 13887 1369 13888
subst 13864 13867 13710 13884 13889
refl 13755
law 13891
subst 13863 13753 13710 13890 13892
subst 13759 13760 13717 13861 13893
* 13712 1
+ 55 12707
= 13895 13896
spec 11937 3015 11938
spec 13897 13710 13898
subst 13715 13755 13717 13894 13899
subst 13715 13717 13704 13752 13900
* 13709 479
* 13712 13693
= 13903 13895
= 13693 1
+ 1369 51
+ 1 5843
= 13729 13907
spec 15 1369 1778
spec 13908 51 13909
s 1369
+ 5843 51
= 1 13912
= 13912 1
+ 1369 0
s 13915
+ 5843 0
s 13917
= 13918 198
add0 1369
law 13920
refl 13916
law 13922
subst 13919 13915 1369 13921 13923
addS 1369 0
law 13925
subst 13914 13916 13911 13924 13926
refl 13906
law 13928
subst 13913 13906 13911 13927 13929
= 13693 198
refl 479
law 13932
subst 13931 70 1369 13818 13933
subst 13905 13911 13906 13930 13934
subst 13905 13906 13710 13910 13935
refl 13902
law 13937
subst 13904 479 13710 13936 13938
* 1 13693
= 13706 13940
= 13705 1
+ 3015 51
spec 13767 51 13768
s 3015
+ 3023 51
= 1 13946
= 13946 1
+ 3015 0
s 13949
+ 3023 0
s 13951
= 13952 198
add0 3015
law 13954
refl 13950
law 13956
subst 13953 13949 3015 13955 13957
addS 3015 0
law 13959
subst 13948 13950 13945 13958 13960
refl 13943
law 13962
subst 13947 13943 13945 13961 13963
= 13705 198
refl 484
law 13966
subst 13965 69 3015 3019 13967
subst 13942 13945 13943 13964 13968
subst 13942 13943 13709 13944 13969
refl 485
law 13971
subst 13941 484 13709 13970 13972
subst 13708 13902 13711 13939 13973
subst 13708 13711 13704 13901 13974
subst 13707 485 13704 13975 13972
+ 13703 51
+ 5843 3023
+ 13718 13978
+ 13979 51
= 13980 1
+ 51 13702
+ 13701 13982
+ 13718 309
+ 51 13727
= 13984 13985
* 17 12400
+ 13987 8
+ 13987 1
+ 5 13989
= 13988 13990
all 13991
spec 34 13701 1778
spec 13992 51 13993
spec 13986 13702 13994
+ 13702 51
+ 13701 13996
+ 13978 51
+ 13718 13998
= 13999 13727
= 13998 1
+ 1369 13709
+ 5843 309
= 14003 13744
spec 13736 51 13737
spec 14004 3015 14005
+ 1369 13943
+ 5843 13946
= 14008 13729
refl 14007
law 14010
subst 14009 13943 13709 13944 14011
+ 13978 1
+ 5843 13765
= 14013 14014
+ 5827 5
+ 14016 1
= 14017 13732
all 14018
spec 23 1369 1778
spec 14019 3015 14020
spec 14015 51 14021
subst 14001 14007 14002 14012 14022
subst 14001 14002 13982 14006 14023
refl 13997
law 14025
subst 14000 13996 13982 14024 14026
+ 13979 1
+ 13718 14013
= 14028 14029
+ 13987 5
+ 14031 1
= 14032 13988
all 14033
spec 23 13701 1778
spec 14034 13702 14035
spec 14030 51 14036
subst 13981 13997 13983 14027 14037
subst 13981 13983 13704 13995 14038
s 13703
= 1 13980
+ 13703 0
s 14042
+ 13979 0
s 14044
= 14045 198
add0 13703
law 14047
refl 14043
law 14049
subst 14046 14042 13703 14048 14050
addS 13703 0
law 14052
subst 13981 14043 14040 14051 14053
refl 13977
law 14055
subst 14041 13977 14040 14054 14056
= 13697 198
= 13696 1
* 1 3015
+ 14060 5
+ 1 14061
* 17 14062
* 5 3023
+ 14064 17
+ 5 14065
* 117 14066
= 14067 1
* 17 14061
+ 70 14069
* 117 14065
+ 153 14071
= 14072 1
+ 1369 14069
+ 5843 14071
= 14075 13729
= 14071 1
* 17 14060
+ 14078 69
* 117 14064
+ 14080 426
= 14081 1
+ 13701 69
+ 13718 426
= 14084 13727
refl 14083
law 14086
subst 14085 69 3015 3019 14087
+ 1 426
= 14081 14089
= 14080 1
* 17 3015
* 1 14092
* 5 13069
= 14094 59
= 13069 1
* 3015 17
spec 13832 17 13833
* 69 17
= 13075 1048
refl 14099
law 14101
subst 14100 69 3015 3019 14102
= 1 13075
* 117 70
= 1225 14105
spec 12619 5 12620
spec 14106 17 14107
subst 14104 14099 14092 14108 14102
subst 14096 14099 14097 14103 14109
subst 14096 14097 13700 14098 14110
refl 14093
law 14112
subst 14095 14092 13700 14111 14113
* 1369 3015
spec 13812 3015 13813
* 70 3015
* 153 3023
= 14118 12377
refl 14117
law 14120
subst 14119 70 1369 13818 14121
= 1 14118
spec 5850 3015 13823
subst 14123 14117 14078 14124 14121
subst 14091 14117 14115 14122 14125
subst 14091 14115 14093 14116 14126
subst 14091 14093 13701 14114 14127
refl 14079
law 14129
subst 14090 14078 13701 14128 14130
subst 14082 14083 13716 14088 14131
+ 14064 1
* 117 14133
+ 14080 331
= 14134 14135
spec 12589 14060 12590
spec 14136 5 14137
subst 14077 14079 13716 14132 14138
refl 14074
law 14140
subst 14076 14069 13716 14139 14141
+ 1 14071
= 14072 14143
refl 14070
law 14145
subst 14144 70 1369 13818 14146
subst 14073 14074 13722 14142 14147
spec 12589 1 12590
spec 11785 14061 14149
subst 14068 14070 13722 14148 14150
subst 14068 13722 13703 13739 14151
= 13696 331
= 13695 1
+ 14061 1
+ 14065 5
= 14156 1
+ 14060 13
+ 14064 8
+ 5 14133
= 14159 14160
* 17 5833
+ 14162 8
+ 14162 1
+ 5 14164
= 14163 14165
all 14166
spec 34 14060 1778
spec 14167 1 14168
spec 14161 5 14169
+ 14060 8
+ 14064 18
= 14172 14133
refl 14171
law 14174
subst 14173 8 13 11975 14175
+ 14065 1
+ 14064 25
= 14177 14178
+ 14162 5
+ 14180 1
= 14181 14163
all 14182
spec 23 14060 1778
spec 14183 5 14184
spec 14179 1 14185
subst 14157 14171 14158 14176 14186
subst 14157 14158 14062 14170 14187
= 13695 13
= 13694 1
* 5 13710
* 17 13713
= 14192 1
+ 5 14060
spec 11108 14060 11109
* 5 1369
+ 11769 14196
* 17 5843
+ 11772 14198
= 14199 1
+ 5 14196
+ 17 14198
= 14202 25
= 14198 1
* 64 17
spec 12689 17 12690
* 59 17
* 69 117
= 14208 1048
refl 14207
law 14210
subst 14209 59 64 13793 14211
= 1 14208
spec 84 17 13798
subst 14213 14207 14196 14214 14211
subst 14204 14207 14205 14212 14215
subst 14204 14205 14060 14206 14216
refl 14201
law 14218
subst 14203 14196 14060 14217 14219
+ 1 14198
= 14199 14221
refl 14197
law 14223
subst 14222 11769 5 6452 14224
subst 14200 14201 14194 14220 14225
spec 11801 1369 11802
subst 14193 14197 14194 14226 14227
subst 14193 14194 14061 14195 14228
= 13694 70
refl 480
law 14231
subst 14230 479 13710 13936 14232
subst 14190 14191 14061 14229 14233
refl 481
law 14235
subst 14189 480 14061 14234 14236
subst 14154 14155 14062 14188 14237
refl 482
law 14239
subst 14153 481 14062 14238 14240
subst 14059 14063 13703 14152 14241
refl 483
law 14243
subst 14058 482 13703 14242 14244
subst 13698 14040 13977 14057 14245
subst 13698 13977 13704 14039 14246
subst 13698 13704 485 13976 14247
gen 14248
gen 14249
gen 14250
mp 489 13692 14251
intro 14252
* 8406 5
* 9028 1
s 14255
= 14254 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
= 58 272
imp 14264 89
all 14265
spec 9814 198 1778
spec 313 1 1778
mp 313 14267 14268
= 118 132
imp 14270 89
all 14271
imp 14272 89
imp 712 191
imp 9669 14274
spec 13350 17 13351
spec 14275 117 14276
+ 198 5
= 14278 17
spec 498 5 1778
+ 6 17
= 14281 1
+ 51 13
+ 173 5
= 1 14284
= 14284 1
+ 6684 5
= 14287 1
+ 51 18
= 14289 309
refl 13204
law 14291
subst 14290 8 13 11975 14292
+ 6684 1
+ 51 25
= 14294 14295
spec 13748 5 13749
spec 14296 1 14297
subst 14288 13204 14283 14293 14298
= 14284 13
= 173 1
+ 5 51
spec 11108 51 11109
= 1 6712
= 6712 1
+ 5 0
s 14306
= 6720 198
add0 5
law 14309
refl 14307
law 14311
subst 14308 14306 5 14310 14312
addS 5 0
law 14314
subst 14305 14307 6 14313 14315
refl 14302
law 14317
subst 14304 14302 6 14316 14318
subst 14301 14302 11933 14303 14319
refl 7
law 14321
subst 14300 6 11933 14320 14322
subst 14286 13746 14283 14299 14323
subst 14285 7 14283 14324 14322
+ 309 5
spec 13748 1 13749
spec 13747 5 14327
= 14281 42
= 6 1
+ 1 51
spec 15 1 1778
spec 14 51 14332
= 1 14302
= 14302 1
+ 1 0
s 14336
= 14307 198
add0 1
law 14339
refl 14337
law 14341
subst 14338 14336 1 14340 14342
addS 1 0
law 14344
subst 14335 14337 198 14343 14345
refl 14331
law 14347
subst 14334 14331 198 14346 14348
subst 14330 14331 309 14333 14349
refl 14278
law 14351
subst 14329 198 309 14350 14352
subst 14282 14326 14283 14328 14353
subst 14282 14283 7 14325 14354
subst 14282 7 17 1778 14355
mp 14279 14280 14356
intro 14357
mp 500 14277 14358
mp 14273 14359 1778
mp 11130 14269 14360
* 9964 5
s 13615
= 14362 14363
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
* 8406 1
* 8405 8405
* 8405 14372
s 14373
= 14371 14374
imp 14375 89
all 14376
= 309 8405
imp 14378 89
all 14379
imp 14380 89
spec 424 457 1778
= 309 645
imp 14383 89
all 14384
imp 14385 89
imp 322 14386
imp 11292 14387
spec 329 173 1778
spec 14388 272 14389
mp 11288 14390 11323
mp 9861 14391 1778
mp 14381 14382 14392
* 640 767
s 14394
* 14395 5
s 13600
= 14396 14397
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
* 638 17
* 638 9963
* 14405 14406
+ 14407 5
* 9964 14408
= 14409 14363
imp 14410 89
all 14411
imp 14412 89
* 376 8405
* 2112 14414
+ 14415 1
spec 14402 14416 1778
* 8406 14416
* 9028 14415
s 14419
= 14418 14420
spec 14411 14415 1778
= 14409 1
* 8406 14415
+ 14424 14371
* 9964 14407
+ 14426 14362
= 14427 1
+ 14424 14374
* 9963 9963
* 9963 14430
s 14431
+ 14426 14432
= 14433 1
* 590 14415
s 14435
+ 14424 14436
* 8966 14407
s 14438
+ 14426 14439
= 14440 1
+ 8406 590
* 14442 14415
s 14443
+ 9964 8966
* 14445 14407
s 14446
* 1 14407
s 14448
= 14447 14449
= 1 9057
= 9057 1
+ 376 173
* 14453 589
s 14454
+ 638 376
* 14456 596
s 14457
= 14458 1
+ 8405 590
s 14460
= 1 14445
+ 9964 1
+ 9963 1
s 14464
= 14463 14465
spec 11 8405 1778
spec 14466 590 14467
refl 14442
law 14469
subst 14462 14442 14461 14468 14470
= 14458 198
* 14456 1
+ 648 381
= 14473 14474
+ 640 5
* 14476 1
+ 10562 59
= 14477 14478
all 14479
spec 80 376 1778
spec 14480 173 14481
spec 14475 589 14482
refl 14455
law 14484
subst 14472 14454 14460 14483 14485
subst 14459 14461 14442 14471 14486
s 3333
= 9057 14488
+ 376 17
s 14490
= 1 14456
addS 376 17
law 14493
refl 14453
law 14495
subst 14492 14453 14491 14494 14496
= 640 198
+ 638 117
= 1 14499
refl 14490
law 14501
subst 14500 14490 132 1778 14502
refl 638
law 14504
subst 14498 132 14490 14503 14505
subst 11944 14491 14453 14497 14506
refl 9028
law 14508
subst 14489 638 14453 14507 14509
subst 14452 14455 14442 14487 14510
subst 14451 9028 14442 14511 14509
refl 14444
law 14513
subst 14450 14442 9028 14512 14514
+ 14424 14435
s 14516
+ 14426 14438
s 14518
= 14519 198
= 1 14446
* 14445 1
* 9964 1
* 8966 1
+ 14523 14524
= 14522 14525
+ 14395 5
* 14527 1
* 14395 1
+ 14529 59
= 14528 14530
all 14531
spec 80 8406 1778
spec 14532 590 14533
spec 14526 14415 14534
refl 14443
law 14536
subst 14521 14443 14516 14535 14537
refl 14517
law 14539
subst 14520 14516 14443 14538 14540
addS 14424 14435
law 14542
subst 14441 14517 14444 14541 14543
subst 14441 14444 14420 14515 14544
+ 14426 198
= 14433 14546
= 1 14438
= 14438 1
* 173 2112
* 589 14414
* 14550 14551
* 596 14406
* 1 14553
= 14554 14431
* 376 14405
= 1 14556
= 14556 1
* 173 5
* 376 14559
* 376 17
* 638 14561
= 14562 648
refl 14560
law 14564
subst 14563 14559 589 1778 14565
+ 14064 5843
+ 3015 14567
+ 5 14568
= 1 14562
= 14562 1
+ 5 3015
* 6686 14572
* 6742 12381
= 14574 1
+ 14572 14567
+ 12381 1
+ 17 13765
= 14577 14578
spec 11676 3015 11677
spec 14579 14567 14580
* 51 14572
* 117 14572
+ 14582 14583
* 51 12381
* 132 12381
+ 14585 14586
= 14587 1
+ 14572 14583
+ 12381 14586
= 14590 14577
= 14586 1
+ 5843 14064
+ 1 5827
= 13733 14594
spec 15 5843 1778
spec 14595 14064 14596
* 117 3015
+ 153 14598
* 132 3023
+ 151 14600
= 14601 1
+ 5843 14598
+ 5827 14600
= 14604 13733
= 14600 1
* 5 426
* 17 5825
= 14608 70
refl 14607
law 14610
subst 14609 426 3023 12776 14611
* 5843 17
spec 5847 17 5853
* 153 17
* 151 117
= 14616 1048
refl 14615
law 14618
subst 14617 153 5843 5859 14619
= 1 14616
spec 5865 17 5872
subst 14621 14615 14598 14622 14619
subst 14606 14615 14613 14620 14623
subst 14606 14613 14607 14614 14624
subst 14606 14607 14064 14612 14625
refl 14603
law 14627
subst 14605 14598 14064 14626 14628
+ 1 14600
= 14601 14630
refl 14599
law 14632
subst 14631 153 5843 5859 14633
subst 14602 14603 14593 14629 14634
* 132 25
+ 151 1418
= 14636 14637
* 272 8
+ 5866 1273
= 14639 14640
all 14641
spec 74 117 1778
spec 14642 5 14643
spec 14638 3015 14644
subst 14592 14599 14593 14635 14645
subst 14592 14593 14567 14597 14646
refl 14589
law 14648
subst 14591 14583 14567 14647 14649
+ 1 14586
= 14587 14651
= 14585 1
* 51 3015
+ 238 14654
+ 2574 13148
= 14656 1
+ 5 14654
+ 17 13148
= 14659 25
spec 56 3015 1778
refl 14658
law 14662
subst 14660 14654 3015 14661 14663
+ 1 13148
= 14656 14665
refl 14655
law 14667
subst 14666 238 5 13162 14668
subst 14657 14658 14572 14664 14669
spec 13169 3015 13175
subst 14653 14655 14572 14670 14671
refl 14584
law 14673
subst 14652 14582 14572 14672 14674
subst 14588 14589 14576 14650 14675
spec 13269 14572 13270
subst 14575 14584 14576 14676 14677
subst 14575 14576 14569 14581 14678
* 6686 14559
* 6742 14561
= 14681 13267
= 14561 1
* 6684 5
* 6686 17
= 14685 1
+ 238 69
+ 2574 426
= 14688 1
+ 5 69
+ 17 426
= 14691 25
refl 14690
law 14693
subst 14692 69 3015 3019 14694
= 14688 14089
refl 14687
law 14697
subst 14696 238 5 13162 14698
subst 14689 14690 14572 14695 14699
= 13249 13252
spec 11937 17 11938
spec 14701 5 14702
subst 14686 14687 14572 14700 14703
= 14561 1369
refl 14559
law 14706
subst 14705 173 6684 6732 14707
subst 14683 14684 14572 14704 14708
refl 14680
law 14710
subst 14682 14559 14572 14709 14711
* 1 14561
= 14562 14713
subst 14714 376 6686 12750 14565
subst 14571 14680 14573 14712 14715
subst 14571 14573 14569 14679 14716
subst 14570 14560 14569 14717 14565
+ 5 5843
* 6684 14719
+ 17 5827
* 6686 14721
= 14722 1
+ 3015 14064
+ 14719 14724
+ 3023 14162
+ 14721 14726
= 14727 1
+ 5843 14724
+ 5 14729
+ 5827 14726
+ 17 14731
= 14732 25
= 14731 1
+ 3015 14593
+ 5827 14162
+ 3023 14736
= 14737 13765
refl 14735
law 14739
subst 14738 14593 14567 14597 14740
+ 5827 13765
+ 3023 13733
= 14742 14743
+ 874 8
+ 874 1
+ 5 14746
= 14745 14747
all 14748
spec 34 5843 1778
spec 14749 3015 14750
spec 14744 14064 14751
subst 14734 14735 14568 14741 14752
refl 14730
law 14754
subst 14733 14729 14568 14753 14755
+ 14721 1
+ 17 13733
= 14757 14758
spec 11676 5843 11677
spec 14759 14724 14760
subst 14728 14730 14569 14756 14761
* 51 14719
* 17 14719
+ 14763 14764
* 51 14721
* 117 14721
+ 14766 14767
= 14768 1
+ 14719 14764
+ 14721 14767
= 14771 14757
= 14767 1
+ 69 14198
* 117 5827
+ 426 14775
= 14776 1
+ 3015 14198
+ 3023 14775
= 14779 13765
= 14775 1
* 3015 117
spec 13832 117 13833
* 426 132
= 14784 2268
refl 14208
law 14786
subst 14785 69 3015 3019 14787
= 1 14784
spec 14106 117 14107
subst 14789 14208 14198 14790 14787
subst 14781 14208 14782 14788 14791
subst 14781 14782 14064 14783 14792
refl 14778
law 14794
subst 14780 14198 14064 14793 14795
+ 1 14775
= 14776 14797
refl 14774
law 14799
subst 14798 69 3015 3019 14800
subst 14777 14778 14724 14796 14801
* 117 25
+ 426 331
= 14803 14804
spec 12589 5 12590
spec 14805 5843 14806
subst 14773 14774 14724 14802 14807
refl 14770
law 14809
subst 14772 14764 14724 14808 14810
+ 1 14767
= 14768 14812
= 14766 1
+ 238 13868
* 51 5827
+ 2574 14816
= 14817 1
+ 5 13868
+ 17 14816
= 14820 25
spec 56 5843 1778
refl 14819
law 14823
subst 14821 13868 5843 14822 14824
+ 1 14816
= 14817 14826
refl 14815
law 14828
subst 14827 238 5 13162 14829
subst 14818 14819 14719 14825 14830
spec 13169 5843 13175
subst 14814 14815 14719 14831 14832
refl 14765
law 14834
subst 14813 14763 14719 14833 14835
subst 14769 14770 14725 14811 14836
spec 14701 14719 14702
subst 14723 14765 14725 14837 14838
subst 14723 14725 14569 14762 14839
* 6684 2112
* 6686 14405
= 14842 13249
= 14405 1
* 6686 5
* 6742 17
= 14846 1
+ 238 153
+ 2574 151
= 14849 1
+ 5 153
+ 17 151
= 14852 25
refl 14851
law 14854
subst 14853 153 5843 5859 14855
+ 1 151
= 14849 14857
refl 14848
law 14859
subst 14858 238 5 13162 14860
subst 14850 14851 14719 14856 14861
spec 13269 5 13270
subst 14847 14848 14719 14862 14863
= 14405 1369
refl 2112
law 14866
subst 14865 376 6686 12750 14867
subst 14844 14845 14719 14864 14868
refl 14841
law 14870
subst 14843 2112 14719 14869 14871
* 1 14405
= 14556 14873
refl 14550
law 14875
subst 14874 173 6684 6732 14876
subst 14558 14841 14720 14872 14877
subst 14558 14720 14569 14840 14878
subst 14558 14569 14560 14718 14879
subst 14558 14560 8405 14566 14880
subst 14557 14550 8405 14881 14876
* 9963 1
= 14883 14431
= 1 14553
= 14553 1
* 589 376
* 14887 8405
* 596 638
* 14889 9963
* 1 9963
= 14890 14891
= 1889 3333
spec 66 589 1778
spec 14893 376 14894
refl 14888
law 14896
subst 14892 14887 8405 14895 14897
= 1 14890
* 14889 1
* 596 648
= 14900 14901
* 767 5
* 14903 1
* 767 59
= 14904 14905
all 14906
spec 86 589 1778
spec 14907 376 14908
spec 14902 8405 14909
subst 14899 14888 14551 14910 14897
subst 14886 14888 14372 14898 14911
refl 14551
law 14913
subst 14885 14551 14372 14912 14914
refl 14373
law 14916
subst 14884 14372 14551 14915 14917
subst 14555 8405 14550 14882 14918
* 14405 1
* 8966 14920
* 14556 1889
= 14921 14922
* 9012 59
* 645 2081
= 14924 14925
all 14926
* 7336 59
* 1021 70
= 14928 14929
all 14930
all 14931
spec 432 173 1778
spec 14932 589 14933
spec 14927 2112 14934
spec 14923 14414 14935
subst 14549 14552 14373 14919 14936
refl 14435
law 14938
subst 14548 14435 14373 14937 14939
refl 14429
law 14941
subst 14547 14373 14435 14940 14942
subst 14434 14437 14420 14545 14943
+ 14426 1
= 14427 14945
refl 14425
law 14947
subst 14946 14371 14374 1778 14948
subst 14428 14429 14420 14944 14949
+ 14407 1
* 9964 14951
+ 14426 14523
= 14952 14953
* 14395 8
+ 14396 14529
= 14955 14956
all 14957
spec 74 8406 1778
spec 14958 14415 14959
spec 14954 1 14960
subst 14423 14425 14420 14950 14961
mp 14421 14422 14962
intro 14963
mp 14413 14417 14964
intro 14965
mp 14404 1778 14966
intro 14967
gen 14968
mp 14377 14393 14969
intro 14970
dne 14971
mp 14370 1778 14972
intro 14973
gen 14974
mp 14266 14361 14975
intro 14976
dne 14977
mp 14263 1778 14978
intro 14979
gen 14980
mp 455 1778 14981
intro 14982
dne 14983
intro 14984
intro 14985
intro 14986
intro 14987
gen 14988
gen 14989
gen 14990
gen 14991
mp 478 14253 14992
intro 14993
* 5825 69
= 14995 1
* 117 83
* 117 69
* 132 14998
= 14999 1
* 117 12688
* 151 153
= 1 15002
spec 5865 70 5872
refl 428
law 15005
subst 15003 428 15001 15004 15006
= 14999 1418
= 14998 1
* 17 153
= 1 15010
= 15010 1
= 15010 70
refl 12688
law 15014
subst 15013 70 1369 13818 15015
subst 15012 14196 14060 14217 15016
subst 15011 12688 14060 15017 15015
* 17 64
= 14598 1
* 1 69
= 14607 59
refl 15021
law 15023
subst 15022 69 3015 3019 15024
* 1369 5
spec 13812 5 13813
* 70 5
= 14615 1369
refl 15028
law 15030
subst 15029 70 1369 13818 15031
= 1 14615
spec 5850 5 13823
subst 15033 15028 15019 15034 15031
subst 15020 15028 15026 15032 15035
subst 15020 15026 15021 15027 15036
subst 15020 15021 14060 15025 15037
= 14998 331
refl 83
law 15040
subst 15039 59 64 13793 15041
subst 15009 15019 14060 15038 15042
subst 15009 14060 12688 15018 15043
refl 14997
law 15045
subst 15008 83 12688 15044 15046
subst 15000 15001 428 15007 15047
spec 13084 59 13085
subst 14996 14997 428 15048 15049
gen 15050
gen 15051
gen 15052
gen 15053
mp 433 14994 15054
intro 15055
spec 415 1 1778
mp 322 15057 1778
* 173 1
* 17 13699
s 15060
= 15059 15061
imp 15062 89
all 15063
imp 15064 89
s 59
* 6 15066
= 15067 419
spec 15063 15066 1778
s 64
* 198 15070
* 1 1
* 1 15072
s 15073
= 15071 15074
subst 1727 5 198 1778 2140
* 6 5
s 15077
* 8646 15078
= 15079 1
+ 15072 15073
+ 15072 15081
+ 15072 15082
+ 1 15083
+ 1 15084
+ 1 15085
+ 51 15086
+ 51 15087
* 198 198
* 198 15089
s 15090
* 6 6
* 6 15092
s 15093
= 1 15094
= 15094 1
+ 15087 51
+ 417 418
+ 417 15098
+ 417 15099
+ 5 15100
+ 5 15101
+ 5 15102
+ 51 15103
+ 15104 51
= 15105 1
+ 15086 51
+ 51 15107
+ 15103 51
+ 51 15109
= 15110 309
= 15109 1
+ 51 15085
+ 1 15113
spec 13205 15085 13207
+ 15085 51
+ 1 15116
+ 15102 51
+ 5 15118
= 15119 8
= 15118 1
+ 51 15084
+ 1 15122
spec 13205 15084 13207
+ 15084 51
+ 1 15125
+ 15101 51
+ 5 15127
= 15128 8
= 15127 1
+ 51 15083
+ 1 15131
spec 13205 15083 13207
+ 15083 51
+ 1 15134
+ 15100 51
+ 5 15136
= 15137 8
= 15136 1
+ 51 15082
+ 15072 15140
+ 417 309
+ 417 1
+ 51 15143
= 15142 15144
+ 13699 8
+ 13699 1
+ 5 15147
= 15146 15148
all 15149
spec 34 15072 1778
spec 15150 51 15151
spec 15145 15082 15152
+ 15082 51
+ 15072 15154
+ 15099 51
+ 417 15156
= 15157 15143
= 15156 1
+ 51 15081
+ 15072 15160
spec 15145 15081 15152
+ 15081 51
+ 15072 15163
+ 15098 51
+ 417 15165
= 15166 15143
= 15165 1
+ 51 15073
+ 15072 15169
spec 15145 15073 15152
+ 15073 51
+ 15072 15172
+ 418 51
+ 417 15174
= 15175 15143
+ 418 1
+ 1 418
= 15177 15178
spec 15 15073 1778
spec 15179 51 15180
refl 15173
law 15182
subst 15176 15172 15169 15181 15183
+ 15098 1
+ 417 15177
= 15185 15186
+ 13699 5
+ 15188 1
= 15189 15146
all 15190
spec 23 15072 1778
spec 15191 15073 15192
spec 15187 51 15193
subst 15168 15173 15170 15184 15194
subst 15168 15170 15160 15171 15195
refl 15164
law 15197
subst 15167 15163 15160 15196 15198
+ 15099 1
+ 417 15185
= 15200 15201
spec 15191 15081 15192
spec 15202 51 15203
subst 15159 15164 15161 15199 15204
subst 15159 15161 15140 15162 15205
refl 15155
law 15207
subst 15158 15154 15140 15206 15208
+ 15100 1
+ 417 15200
= 15210 15211
spec 15191 15082 15192
spec 15212 51 15213
subst 15139 15155 15141 15209 15214
subst 15139 15141 15131 15153 15215
refl 15135
law 15217
subst 15138 15134 15131 15216 15218
+ 15101 1
+ 5 15210
= 15220 15221
spec 22 15083 11718
spec 15222 51 15223
subst 15130 15135 15132 15219 15224
subst 15130 15132 15122 15133 15225
refl 15126
law 15227
subst 15129 15125 15122 15226 15228
+ 15102 1
+ 5 15220
= 15230 15231
spec 22 15084 11718
spec 15232 51 15233
subst 15121 15126 15123 15229 15234
subst 15121 15123 15113 15124 15235
refl 15117
law 15237
subst 15120 15116 15113 15236 15238
+ 15103 1
+ 5 15230
= 15240 15241
spec 22 15085 11718
spec 15242 51 15243
subst 15112 15117 15114 15239 15244
subst 15112 15114 15087 15115 15245
refl 15108
law 15247
subst 15111 15107 15087 15246 15248
+ 15104 1
+ 51 15240
= 15250 15251
spec 13748 15086 13749
spec 15252 51 15253
subst 15106 15108 15088 15249 15254
s 15087
= 1 15105
+ 15087 0
s 15258
+ 15104 0
s 15260
= 15261 198
add0 15087
law 15263
refl 15259
law 15265
subst 15262 15258 15087 15264 15266
addS 15087 0
law 15268
subst 15106 15259 15256 15267 15269
refl 15097
law 15271
subst 15257 15097 15256 15270 15272
= 15094 198
= 15093 1
+ 1 15072
+ 1 15276
+ 51 15277
* 309 15278
+ 5 417
+ 5 15280
+ 51 15281
* 11933 15282
= 15283 1
+ 1 15082
+ 15278 15285
+ 5 15099
+ 15282 15287
= 15288 1
+ 15277 15285
+ 51 15290
+ 15281 15287
+ 51 15292
= 15293 309
= 15292 1
+ 15276 15285
+ 1 15296
+ 15280 15287
+ 5 15298
= 15299 8
= 15298 1
+ 15072 15285
+ 1 15302
+ 417 15287
+ 5 15304
= 15305 8
+ 417 8
+ 5 15143
= 15307 15308
spec 15150 1 15151
spec 15309 15082 15310
refl 15303
law 15312
subst 15306 15302 15084 15311 15313
+ 15280 1
= 15315 15308
spec 22 15072 11718
spec 15316 15285 15317
subst 15301 15303 15085 15314 15318
refl 15297
law 15320
subst 15300 15296 15085 15319 15321
+ 15281 1
+ 5 15315
= 15323 15324
spec 22 15276 11718
spec 15325 15285 15326
subst 15295 15297 15086 15322 15327
refl 15291
law 15329
subst 15294 15290 15086 15328 15330
+ 15282 1
+ 51 15323
= 15332 15333
spec 13748 15277 13749
spec 15334 15285 15335
subst 15289 15291 15087 15331 15336
* 51 15278
* 1 15278
+ 15338 15339
* 51 15282
* 5 15282
+ 15341 15342
= 15343 1
+ 15278 15339
+ 15282 15342
= 15346 15332
= 15342 1
* 1 15277
+ 52 15349
* 5 15281
+ 11769 15351
= 15352 1
+ 1 15349
+ 5 15351
= 15355 8
= 15351 1
* 1 15276
+ 15072 15358
* 5 15280
+ 417 15360
= 15361 15143
* 5 8
+ 417 59
= 15363 15364
spec 73 1 11822
spec 15365 15072 15366
refl 15359
law 15368
subst 15362 15358 15081 15367 15369
spec 15365 15276 15366
subst 15357 15359 15082 15370 15371
refl 15354
law 15373
subst 15356 15349 15082 15372 15374
+ 1 15351
= 15352 15376
refl 15350
law 15378
subst 15377 52 1 11830 15379
subst 15353 15354 15285 15375 15380
spec 11837 15277 11838
subst 15348 15350 15285 15381 15382
refl 15345
law 15384
subst 15347 15339 15285 15383 15385
+ 1 15342
= 15343 15387
= 15341 1
* 51 15277
+ 13865 15390
* 51 15281
+ 13865 15392
= 15393 1
+ 51 15390
+ 51 15392
= 15396 309
= 15392 1
* 51 15276
+ 55 15399
* 51 15280
+ 238 15401
= 15402 1
+ 1 15399
+ 5 15401
= 15405 8
= 15401 1
* 51 15072
+ 55 15408
* 51 417
+ 238 15410
= 15411 1
+ 1 15408
+ 5 15410
= 15414 8
spec 56 15072 1778
refl 15413
law 15417
subst 15415 15408 15072 15416 15418
+ 1 15410
= 15411 15420
refl 15409
law 15422
subst 15421 55 1 2146 15423
subst 15412 15413 15276 15419 15424
spec 13173 1 13174
spec 13172 15072 15426
subst 15407 15409 15276 15425 15427
refl 15404
law 15429
subst 15406 15399 15276 15428 15430
+ 1 15401
= 15402 15432
refl 15400
law 15434
subst 15433 55 1 2146 15435
subst 15403 15404 15277 15431 15436
spec 13172 15276 15426
subst 15398 15400 15277 15437 15438
refl 15395
law 15440
subst 15397 15390 15277 15439 15441
+ 1 15392
= 15393 15443
refl 15391
law 15445
subst 15444 13865 51 13880 15446
subst 15394 15395 15278 15442 15447
spec 13887 15277 13888
subst 15389 15391 15278 15448 15449
refl 15340
law 15451
subst 15388 15338 15278 15450 15452
subst 15344 15345 15286 15386 15453
spec 11937 1 11938
spec 11936 15278 15455
subst 15284 15340 15286 15454 15456
subst 15284 15286 15087 15337 15457
* 309 15089
* 11933 15092
= 15460 11934
= 15092 1
* 309 309
* 11933 11933
= 15464 1
+ 309 15276
spec 13747 15276 14327
* 1 309
+ 13885 15468
* 51 11933
* 5 11933
+ 15470 15471
= 15472 1
+ 309 15468
+ 11933 15471
= 15475 13746
= 15471 1
+ 52 15072
+ 11769 417
+ 1 417
= 15479 15480
refl 15478
law 15482
subst 15481 52 1 11830 15483
spec 11837 1 11838
subst 15477 15478 15276 15484 15485
refl 15474
law 15487
subst 15476 15468 15276 15486 15488
+ 1 15471
= 15472 15490
= 15470 1
+ 13865 238
= 15493 1
+ 51 55
+ 51 238
= 15496 309
refl 15495
law 15498
subst 15497 55 1 2146 15499
+ 1 238
= 15493 15501
refl 13886
law 15503
subst 15502 13865 51 13880 15504
subst 15494 15495 309 15500 15505
spec 13887 1 13888
subst 15492 13886 309 15506 15507
refl 15469
law 15509
subst 15491 13885 309 15508 15510
subst 15473 15474 15466 15489 15511
spec 11936 309 15455
subst 15465 15469 15466 15512 15513
subst 15465 15466 15278 15467 15514
* 309 198
* 11933 6
= 15517 11934
refl 15516
law 15519
subst 15518 198 309 14350 15520
* 1 6
= 15092 15522
refl 15089
law 15524
subst 15523 198 309 14350 15525
subst 15462 15516 15463 15521 15526
subst 15462 15463 15278 15515 15527
refl 15459
law 15529
subst 15461 15089 15278 15528 15530
* 1 15092
= 15093 15532
refl 15090
law 15534
subst 15533 198 309 14350 15535
subst 15275 15459 15279 15531 15536
subst 15275 15279 15087 15458 15537
refl 15091
law 15539
subst 15274 15090 15087 15538 15540
subst 15096 15256 15097 15273 15541
subst 15096 15097 15088 15255 15542
subst 15095 15091 15088 15543 15540
+ 51 309
+ 51 15276
* 15545 15546
+ 51 11933
+ 51 15280
* 15548 15549
= 15550 1
+ 1 15285
+ 51 15552
+ 15546 15553
+ 5 15287
+ 51 15555
+ 15549 15556
= 15557 1
+ 15276 15553
+ 51 15559
+ 15280 15556
+ 51 15561
= 15562 309
= 15561 1
+ 15072 15553
+ 1 15565
+ 417 15556
+ 5 15567
= 15568 8
= 15567 1
+ 15072 15552
+ 51 15571
+ 417 15555
+ 51 15573
= 15574 309
= 15573 1
spec 15309 15285 15310
subst 15576 15303 15085 15314 15577
refl 15572
law 15579
subst 15575 15571 15085 15578 15580
spec 15145 15552 15152
subst 15570 15572 15113 15581 15582
refl 15566
law 15584
subst 15569 15565 15113 15583 15585
spec 15316 15553 15317
subst 15564 15566 15114 15586 15587
subst 15564 15114 15087 15115 15588
refl 15560
law 15590
subst 15563 15559 15087 15589 15591
+ 15549 1
+ 51 15315
= 15593 15594
spec 13748 15276 13749
spec 15595 15553 15596
subst 15558 15560 15088 15592 15597
* 51 15546
* 309 15546
+ 15599 15600
* 51 15549
* 11933 15549
+ 15602 15603
= 15604 1
+ 15546 15600
+ 15549 15603
= 15607 15593
= 15603 1
+ 1 15081
+ 15546 15610
+ 5 15098
+ 15549 15612
= 15613 1
+ 15276 15610
+ 51 15615
+ 15280 15612
+ 51 15617
= 15618 309
= 15617 1
+ 15072 15610
+ 1 15621
+ 417 15612
+ 5 15623
= 15624 8
spec 15309 15081 15310
refl 15622
law 15627
subst 15625 15621 15285 15626 15628
spec 15316 15610 15317
subst 15620 15622 15552 15629 15630
refl 15616
law 15632
subst 15619 15615 15552 15631 15633
spec 15595 15610 15596
subst 15614 15616 15553 15634 15635
* 1 15546
+ 15599 15637
* 5 15549
+ 15602 15639
= 15640 1
+ 15546 15637
+ 15549 15639
= 15643 15593
= 15639 1
+ 52 15358
+ 11769 15360
= 15647 1
+ 1 15358
+ 5 15360
= 15650 8
refl 15649
law 15652
subst 15651 15358 15081 15367 15653
+ 1 15360
= 15647 15655
refl 15646
law 15657
subst 15656 52 1 11830 15658
subst 15648 15649 15610 15654 15659
spec 11837 15276 11838
subst 15645 15646 15610 15660 15661
refl 15642
law 15663
subst 15644 15637 15610 15662 15664
+ 1 15639
= 15640 15666
= 15602 1
+ 13865 15399
+ 13865 15401
= 15670 1
+ 51 15399
+ 51 15401
= 15673 309
refl 15672
law 15675
subst 15674 15399 15276 15428 15676
= 15670 15432
refl 15669
law 15679
subst 15678 13865 51 13880 15680
subst 15671 15672 15546 15677 15681
spec 13887 15276 13888
subst 15668 15669 15546 15682 15683
refl 15638
law 15685
subst 15667 15599 15546 15684 15686
subst 15641 15642 15611 15665 15687
spec 11936 15546 15455
subst 15609 15638 15611 15688 15689
subst 15609 15611 15553 15636 15690
refl 15606
law 15692
subst 15608 15600 15553 15691 15693
+ 1 15603
= 15604 15695
refl 15601
law 15697
subst 15696 15599 15546 15684 15698
subst 15605 15606 15554 15694 15699
* 15548 1
+ 55 11934
= 15701 15702
spec 11937 309 11938
spec 15703 15546 15704
subst 15551 15601 15554 15700 15705
subst 15551 15554 15088 15598 15706
* 198 1
s 15708
* 15545 15709
* 15548 15078
= 15711 15701
= 15078 1
+ 15276 51
+ 15280 51
= 15715 1
+ 51 15072
+ 1 15717
spec 13205 15072 13207
+ 15072 51
+ 1 15720
+ 417 51
+ 5 15722
= 15723 8
= 15143 15480
spec 15 15072 1778
spec 15725 51 15726
refl 15721
law 15728
subst 15724 15720 15717 15727 15729
spec 15316 51 15317
subst 15716 15721 15718 15730 15731
subst 15716 15718 15546 15719 15732
s 15276
= 1 15715
+ 15276 0
s 15736
+ 15280 0
s 15738
= 15739 198
add0 15276
law 15741
refl 15737
law 15743
subst 15740 15736 15276 15742 15744
addS 15276 0
law 15746
subst 15716 15737 15734 15745 15747
refl 15714
law 15749
subst 15735 15714 15734 15748 15750
= 15078 198
= 15077 1
* 309 1
* 11933 5
= 15755 1
+ 55 15072
+ 238 417
= 15758 15480
refl 15757
law 15760
subst 15759 55 1 2146 15761
spec 11936 1 15455
subst 15756 15757 15276 15762 15763
= 15077 64
refl 15708
law 15766
subst 15765 198 309 14350 15767
subst 15753 15754 15276 15764 15768
refl 15709
law 15770
subst 15752 15708 15276 15769 15771
subst 15713 15734 15714 15751 15772
subst 15713 15714 15546 15733 15773
refl 15710
law 15775
subst 15712 15709 15546 15774 15776
* 1 15078
= 15079 15778
s 198
= 8646 1
+ 309 51
+ 11933 51
= 15783 1
+ 51 14331
+ 51 14302
= 15786 309
refl 15785
law 15788
subst 15787 14331 309 14333 15789
spec 13747 51 14327
subst 15784 15785 15545 15790 15791
s 309
= 1 15783
+ 309 0
s 15795
+ 11933 0
s 15797
= 15798 198
add0 309
law 15800
refl 15796
law 15802
subst 15799 15795 309 15801 15803
addS 309 0
law 15805
subst 15784 15796 15793 15804 15806
refl 15782
law 15808
subst 15794 15782 15793 15807 15809
= 8646 198
refl 15780
law 15812
subst 15811 198 309 14350 15813
subst 15781 15793 15782 15810 15814
subst 15781 15782 15545 15792 15815
* 15780 15709
refl 15817
law 15818
subst 15779 15780 15545 15816 15819
subst 15080 15710 15547 15777 15820
subst 15080 15547 15088 15707 15821
subst 15080 15088 15091 15544 15822
subst 15075 198 5 15076 15823
mp 15068 15069 15824
intro 15825
mp 15065 1778 15826
intro 15827
gen 15828
mp 201 15058 15829
intro 15830
dne 15831
intro 15832
gen 15833
mp 425 15056 15834
intro 15835
mp 322 2635 1778
mp 2631 15837 2988
intro 15838
mp 197 2630 15839
intro 15840
gen 15841
mp 416 15836 15842
intro 15843
imp 403 89
all 15845
= 10357 17
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 693 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
* 198 5
spec 393 15857 1778
spec 15856 17 15858
imp 701 89
all 15860
imp 15861 89
spec 15860 1 1778
imp 10364 701
* 458 1
+ 15865 5
= 15866 589
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 8130 15871
imp 15872 89
imp 15873 8139
all 15874
= 396 596
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 262 15880
imp 15881 89
= 596 264
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 262 15887
imp 15888 89
imp 15882 15889
all 15890
all 15891
spec 407 117 1778
spec 15892 17 15893
spec 15875 5 15894
spec 15864 1 15895
mp 403 15896 1778
mp 271 15863 15897
intro 15898
mp 15862 1778 15899
intro 15900
gen 15901
mp 15846 15859 15902
intro 15903
dne 15904
gen 15905
gen 15906
gen 15907
mp 414 15844 15908
intro 15909
mp 402 1778 10503
intro 15911
dne 15912
mp 262 1778 15913
mp 400 1778 1778
intro 15915
intro 15916
mp 402 1778 15917
intro 15918
dne 15919
spec 541 1 1778
= 1 10516
subst 15922 396 132 1778 10524
subst 5236 396 264 10525 15923
mp 265 15921 15924
intro 15925
mp 543 1778 15926
intro 15927
gen 15928
mp 399 15920 15929
intro 15930
dne 15931
mp 268 15914 15932
intro 15933
intro 15934
gen 15935
gen 15936
gen 15937
gen 15938
mp 408 15910 15939
intro 15940
= 382 173
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 380 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 392 15951
all 15952
= 7 173
imp 15954 89
all 15955
imp 15956 89
+ 15059 5
= 15958 0
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15957 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
ind 392
+ 58 0
= 15970 0
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
imp 313 15975
imp 15976 89
spec 15966 0 1778
mp 313 1778 14268
* 198 0
+ 15980 0
= 15981 0
spec 15972 0 1778
* 6 0
+ 15984 0
= 15985 1
mul0 198
law 15987
add0 15980
law 15989
subst 15986 15980 0 15988 15990
mp 15982 15983 15991
intro 15992
mp 15974 15979 15993
intro 15994
mp 15977 15978 15995
intro 15996
mp 15968 15969 15997
+ 648 5
= 15999 376
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 13372 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
mp 386 1778 1778
intro 16010
intro 16011
mp 388 1778 16012
intro 16013
dne 16014
+ 10562 5
= 16016 638
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 13459 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
= 6 376
imp 16027 89
= 8344 638
imp 16029 89
all 16030
imp 16031 89
+ 648 173
= 16033 376
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16032 16038
imp 16039 89
spec 16024 6 1778
imp 14301 89
= 8349 5
imp 16043 89
all 16044
imp 16045 89
imp 16042 16046
imp 7532 16047
spec 215 6 1778
spec 16048 376 16049
mp 9690 16050 1778
mp 16028 16051 1778
mp 16032 1778 16052
+ 381 6
= 16054 173
spec 16035 1 1778
+ 645 173
= 16057 1
s 382
s 10546
= 16060 198
refl 16059
law 16062
subst 16061 382 17 1778 16063
addS 381 5
law 16065
subst 16058 16059 173 16064 16066
mp 16055 16056 16067
intro 16068
mp 16037 16053 16069
intro 16070
mp 16040 16041 16071
intro 16072
mp 16026 1778 16073
intro 16074
+ 648 0
= 16076 376
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
imp 11292 16081
imp 16082 89
spec 16024 0 1778
spec 313 117 1778
mp 11292 1778 16085
* 376 198
+ 16087 0
= 16088 173
spec 16078 198 1778
+ 10985 0
= 16091 1
+ 381 376
= 10826 1
+ 64 1
+ 64 173
= 16095 16096
= 1 638
= 1 173
refl 6
law 16100
subst 16099 6 376 1778 16101
refl 376
law 16103
subst 16098 376 6 16102 16104
+ 58 6
refl 16106
law 16107
subst 16097 6 376 16105 16108
subst 16094 16054 173 16067 16109
mulS 376 1
law 16111
add0 16087
law 16113
subst 16092 16087 16093 16112 16114
subst 16092 16093 173 16110 16115
mp 16089 16090 16116
intro 16117
mp 16080 16086 16118
intro 16119
mp 16083 16084 16120
intro 16121
mp 16026 1778 16122
intro 16123
mp 16028 16075 16124
intro 16125
dne 16126
mp 16026 1778 16127
intro 16128
gen 16129
mp 385 16015 16130
intro 16131
dne 16132
intro 16133
mp 388 1778 10716
intro 16135
dne 16136
mp 380 16134 16137
mp 16009 1778 16138
intro 16139
gen 16140
mp 391 1778 16141
intro 16142
dne 16143
intro 16144
gen 16145
mp 15953 15998 16146
gen 16147
mp 394 15941 16148
intro 16149
= 8 376
imp 16151 89
all 16152
imp 16153 89
imp 16154 361
imp 322 16155
all 16156
imp 16157 365
imp 16158 89
imp 16159 89
imp 322 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 373 16165
all 16166
imp 221 89
all 16168
imp 16169 89
imp 16170 361
imp 322 16171
all 16172
imp 16173 205
imp 16174 89
imp 16175 89
imp 322 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
ind 373
= 59 173
imp 16183 89
all 16184
imp 16185 89
imp 16170 16186
imp 322 16187
all 16188
imp 107 89
imp 16189 16190
imp 16191 89
imp 16192 89
imp 313 16193
imp 16194 89
spec 16179 198 1778
= 309 0
imp 16197 89
all 16198
imp 16199 89
spec 186 0 1778
imp 113 322
imp 318 16202
all 16203
spec 130 51 1778
spec 16204 1 16205
spec 16203 0 16206
mp 322 16207 1778
mp 16170 16208 1778
mp 16200 16201 16209
intro 16210
dne 16211
intro 16212
intro 16213
gen 16214
mp 16189 1778 16215
mp 107 16216 10339
intro 16217
mp 16192 15979 16218
intro 16219
mp 16195 16196 16220
intro 16221
mp 16181 16182 16222
= 8 638
imp 16224 89
all 16225
imp 16226 89
imp 16227 361
imp 322 16228
all 16229
imp 712 89
imp 16230 16231
imp 16232 89
imp 16233 89
imp 322 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
* 5 173
= 309 16240
imp 16241 89
all 16242
imp 16243 89
* 17 376
= 59 16245
imp 16246 89
all 16247
imp 16248 89
imp 16154 16249
imp 322 16250
all 16251
= 118 16240
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
imp 16252 16257
imp 16258 89
imp 16259 89
imp 16244 16260
imp 16261 89
spec 16237 15522 1778
= 309 173
imp 16264 89
all 16265
imp 16266 89
spec 328 6 4014
mp 322 16268 1778
spec 313 5 1778
mp 16267 16269 16270
mp 16244 1778 16271
imp 16099 89
= 70 117
imp 16274 89
all 16275
imp 16276 89
= 70 153
imp 16278 89
all 16279
imp 16280 89
imp 16277 16281
spec 342 1 1778
spec 341 5 16283
spec 16282 173 16284
imp 441 493
imp 322 16286
spec 16287 1 1778
mp 322 16288 1778
spec 344 17 13581
spec 214 173 11082
mp 16154 16291 1778
mp 16273 16292 1778
mp 380 16290 16293
mp 357 16289 16294
mp 361 16285 16295
mp 16249 1778 16296
intro 16297
= 64 16240
spec 16247 5 1778
= 1369 16245
subst 1721 1 173 1778 2987
* 1 376
= 381 16303
spec 66 173 1778
spec 16304 5 16305
subst 16301 173 1 16302 16306
mp 16299 16300 16307
intro 16308
mp 16249 1778 16309
intro 16310
mp 16273 16298 16311
intro 16312
dne 16313
intro 16314
intro 16315
gen 16316
mp 16252 1778 16317
= 8 16240
imp 16319 89
all 16320
imp 16321 89
spec 4199 1 4200
spec 11237 15522 16323
mp 126 16324 1778
spec 352 1 1778
spec 351 6 16326
mp 16267 16327 16270
mp 16322 16325 16328
mp 16256 16318 16329
intro 16330
mp 16259 16272 16331
intro 16332
mp 16262 16263 16333
intro 16334
intro 16335
mp 126 1778 1778
intro 16337
intro 16338
mp 366 1778 16339
intro 16340
dne 16341
mp 126 16336 16342
intro 16343
mp 364 1778 1778
intro 16345
intro 16346
mp 366 1778 16347
intro 16348
dne 16349
mp 364 16344 16350
intro 16351
mp 367 1778 1778
intro 16353
intro 16354
mp 369 1778 16355
intro 16356
dne 16357
mp 367 16352 16358
intro 16359
mp 369 1778 9647
intro 16361
dne 16362
mp 322 16360 16363
intro 16364
mp 370 16365 1778
mp 16239 1778 16366
intro 16367
gen 16368
mp 372 1778 16369
intro 16370
dne 16371
intro 16372
gen 16373
mp 16167 16223 16374
gen 16375
mp 375 16150 16376
intro 16377
+ 11772 1
= 16379 69
imp 16380 89
all 16381
imp 16382 89
= 25 11772
imp 16384 89
all 16385
imp 16386 89
= 118 12576
imp 16388 89
all 16389
imp 16390 89
+ 12576 1
= 16392 5
imp 16393 89
all 16394
imp 16395 89
imp 16396 126
imp 16391 16397
spec 11238 11769 11239
spec 16398 59 16399
= 5 11769
spec 11089 11769 11090
= 1 11772
refl 11769
law 16404
subst 16403 11769 5 6452 16405
mp 16401 16402 16406
mp 16387 16400 16407
= 16392 153
imp 16409 89
all 16410
imp 16411 89
imp 322 16412
imp 13394 16413
= 152 4203
imp 16415 89
all 16416
imp 16417 89
imp 113 16418
imp 11284 16419
all 16420
+ 3009 1
= 16422 153
imp 16423 89
all 16424
imp 16425 89
imp 113 16426
imp 4341 16427
all 16428
all 16429
spec 162 5 1778
spec 16430 5 16431
spec 16421 51 16432
spec 16414 1 16433
mp 9682 16434 9684
mp 322 16435 1778
mp 16383 16408 16436
intro 16437
gen 16438
gen 16439
mp 353 16378 16440
intro 16441
+ 6712 1
= 16443 14302
imp 16444 89
all 16445
imp 16446 89
= 6767 18
imp 16448 89
all 16449
imp 16450 89
imp 16451 1319
all 16452
spec 171 5 1778
spec 16453 1 16454
spec 169 51 16455
= 174 14302
imp 16457 89
all 16458
imp 16459 89
= 16443 173
imp 16461 89
all 16462
imp 16463 89
+ 6717 1
= 16465 376
imp 16466 89
all 16467
imp 16468 89
= 16465 5
imp 16470 89
all 16471
imp 16472 89
imp 7532 16473
imp 16469 16474
+ 6754 1
= 16476 17
imp 16477 89
all 16478
imp 16479 89
= 16476 5
imp 16481 89
all 16482
imp 16483 89
imp 113 16484
imp 16480 16485
all 16486
spec 130 14302 1778
spec 16487 6 16488
spec 16475 14331 16489
= 14302 6
imp 14305 16473
spec 115 14302 1778
spec 16492 6 16493
subst 16099 6 11933 14320 16101
subst 14305 11933 6 16495 14303
mp 16491 16494 16496
mp 16464 16490 16497
= 7 14302
imp 16499 89
all 16500
imp 16501 89
= 742 173
imp 16503 89
all 16504
imp 16505 89
imp 191 7532
imp 16506 16507
spec 7545 198 7546
spec 16508 14331 16509
mp 178 16510 1778
= 198 14331
imp 14330 191
spec 115 198 1778
spec 16513 14331 16514
subst 14334 14331 309 14333 14348
subst 14330 309 14331 16516 14350
mp 16512 16515 16517
mp 16502 16511 16518
mp 16460 16498 16519
mp 16447 16456 16520
intro 16521
gen 16522
gen 16523
mp 346 16442 16524
intro 16525
= 1418 426
imp 16527 89
all 16528
imp 16529 89
* 117 64
= 16531 69
spec 16528 64 1778
* 132 3015
= 16534 1
* 331 5
* 4203 17
= 16537 1369
refl 16536
law 16539
subst 16538 331 17 1778 16540
= 1 16537
spec 6634 5 6635
subst 16542 16536 16531 16543 16540
subst 16535 16536 69 16541 16544
mp 16532 16533 16545
intro 16546
mp 16530 1778 16547
intro 16548
gen 16549
mp 334 1778 16550
intro 16551
dne 16552
intro 16553
gen 16554
gen 16555
gen 16556
mp 343 16526 16557
intro 16558
+ 13865 1
= 16560 69
imp 16561 89
all 16562
imp 16563 89
= 309 13865
imp 16565 89
all 16566
imp 16567 89
= 16560 5
imp 16569 89
all 16570
imp 16571 89
imp 16572 322
imp 16568 16573
spec 16204 13865 16205
spec 16574 59 16575
= 51 13865
= 51 1
imp 16578 322
spec 115 51 1778
spec 16579 13865 16580
= 1 13865
refl 13865
law 16583
subst 16582 13865 51 13880 16584
mp 16577 16581 16585
mp 16568 16576 16586
= 16560 153
imp 16588 89
all 16589
imp 16590 89
imp 322 16591
imp 570 16592
= 11303 4203
imp 16594 89
all 16595
imp 16596 89
imp 113 16597
imp 437 16598
all 16599
spec 11318 5 11319
spec 16600 51 16601
spec 16593 1 16602
mp 318 16603 1778
mp 322 16604 1778
mp 16564 16587 16605
intro 16606
intro 16607
gen 16608
gen 16609
mp 330 16559 16610
intro 16611
imp 102 313
spec 180 0 1778
spec 16613 1 16614
mp 102 16615 4212
gen 16616
mp 314 16612 16617
intro 16618
= 51 245
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
imp 243 16624
imp 16625 89
= 51 264
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
imp 262 16631
imp 16632 89
s 3011
+ 16634 1
= 16635 278
imp 16636 89
all 16637
imp 16638 89
+ 283 3011
= 51 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16639 16645
imp 16646 89
imp 16633 16647
imp 256 16648
all 16649
all 16650
imp 16626 89
imp 16651 16652
imp 16653 89
imp 16654 89
imp 16626 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
spec 305 51 1778
s 13865
= 237 16662
imp 16663 89
all 16664
imp 16665 89
* 1 16662
+ 16667 51
= 51 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16666 16673
imp 16674 89
* 173 51
s 16676
= 7 16677
imp 16678 89
all 16679
imp 16680 89
* 1 16677
+ 16682 5
= 51 16683
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16681 16688
imp 16689 89
s 5843
+ 16691 1
* 276 51
s 16693
= 16692 16694
imp 16695 89
all 16696
imp 16697 89
* 1 16694
+ 16699 5843
= 51 16700
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
imp 16698 16705
imp 16706 89
imp 16690 16707
imp 256 16708
all 16709
all 16710
imp 16675 89
imp 16711 16712
imp 16713 89
imp 16714 89
imp 16675 16715
imp 16716 89
spec 16658 51 1778
+ 236 0
= 16719 16662
spec 16664 0 1778
= 16719 1
+ 51 51
= 1 16662
= 16662 1
= 1 16723
= 16723 1
+ 51 0
s 16728
= 16729 198
add0 51
law 16731
refl 16729
law 16733
subst 16730 16728 51 16732 16734
addS 51 0
law 16736
subst 16727 16729 236 16735 16737
refl 16723
law 16739
subst 16726 16723 236 16738 16740
= 16662 198
refl 16662
law 16743
subst 16742 13865 51 13880 16744
subst 16725 236 16723 16741 16745
subst 16724 16662 16723 16746 16744
+ 16723 0
add0 16723
law 16749
= 16719 14336
refl 16719
law 16752
subst 16751 236 16723 16741 16753
subst 16722 16748 16723 16750 16754
subst 16722 16723 16662 16747 16755
mp 16720 16721 16756
intro 16757
mp 16666 1778 16758
* 0 16662
+ 16760 51
= 51 16761
spec 16670 0 1778
= 1 16761
= 16761 1
+ 0 51
spec 3 51 1778
= 16761 14331
= 16760 1
* 0 16723
spec 49 16723 1778
= 16760 48
refl 16760
law 16773
subst 16772 16662 16723 16746 16774
subst 16769 16770 0 16771 16775
refl 16761
law 16777
subst 16768 16760 0 16776 16778
subst 16765 16766 51 16767 16779
subst 16764 16761 51 16780 16778
mp 16762 16763 16781
intro 16782
mp 16672 16759 16783
intro 16784
mp 16675 1778 16785
mp 16711 1778 9746
mp 16675 16787 16785
intro 16788
mp 16714 16786 16789
intro 16790
mp 16717 16718 16791
intro 16792
mp 16660 16661 16793
intro 16794
gen 16795
mp 308 16619 16796
intro 16797
imp 122 89
= 226 225
= 225 2996
= 17 117
imp 16801 16802
imp 14273 16803
= 2996 226
imp 16805 1600
imp 1319 16806
all 16807
spec 231 5 1778
spec 16808 17 16809
spec 16804 1 16810
imp 16231 441
spec 211 17 1778
spec 16812 5 16813
mp 16799 16814 1778
mp 452 16811 16815
* 117 6
= 1 16817
refl 225
law 16819
subst 16818 225 226 1778 16820
mp 16800 16816 16821
subst 1727 5 17 16822 2140
mp 37 1778 16823
intro 16824
= 2996 225
imp 16826 7212
imp 137 16827
= 2993 226
imp 16829 4268
imp 4192 16830
all 16831
spec 231 17 1778
spec 16832 5 16833
spec 16828 1 16834
mp 122 16835 1778
mp 227 16836 1778
mp 37 1778 16837
intro 16838
mp 16799 16825 16839
intro 16840
dne 16841
intro 16842
gen 16843
gen 16844
gen 16845
mp 235 16798 16846
intro 16847
= 15522 0
= 132 133
= 1 11947
refl 6469
law 16852
subst 16851 6469 117 12740 16853
subst 16850 0 1 2988 16854
subst 4314 118 17 1778 16855
intro 16856
= 16095 0
= 12413 0
imp 16859 196
spec 223 64 1778
spec 16860 1 16861
+ 3015 5
= 16863 1
= 1 16240
mulS 1 5
law 16866
refl 15522
law 16868
subst 16865 15522 16095 16867 16869
subst 16864 15522 0 1778 16870
mp 16858 16862 16871
mp 196 16857 16872
intro 16873
+ 16817 15522
+ 16817 0
= 16875 16876
+ 1 16240
= 16878 14336
= 16240 0
imp 16879 16880
+ 1 16245
= 16882 13
= 16245 5
imp 16883 16884
all 16885
spec 46 15522 1778
spec 16886 0 16887
spec 16881 16817 16888
* 132 173
+ 16890 16240
= 16891 1
* 118 6
* 6766 173
= 16894 1
* 17 6
* 117 173
= 16897 1
+ 16890 0
= 1 16899
add0 16817
law 16901
refl 16876
law 16903
subst 16900 16876 16817 16902 16904
= 1 16890
refl 16817
law 16907
subst 16906 16817 16896 1778 16908
subst 16898 16817 16876 16905 16909
* 1 173
= 16894 16911
refl 16893
law 16913
subst 16912 118 17 1778 16914
subst 16895 16896 16876 16910 16915
+ 5843 117
+ 64 16917
+ 1 16918
= 1 16894
* 6713 11933
+ 5 132
* 16922 6684
= 16923 1
+ 1 64
+ 16925 16917
+ 14572 1
+ 5 12413
= 16927 16928
spec 22 64 11718
spec 16929 16917 16930
* 1 11933
* 117 11933
+ 16932 16933
* 5 6684
* 132 6684
+ 16935 16936
= 16937 1
+ 16925 16933
+ 14572 16936
= 16940 16927
= 16936 1
+ 117 5843
spec 12163 5843 12164
+ 12576 153
* 132 51
+ 16946 151
= 16947 1
+ 117 153
+ 132 151
= 16950 133
refl 16949
law 16952
subst 16951 153 5843 5859 16953
= 16947 14857
spec 53 117 1778
refl 16945
law 16957
subst 16955 12576 117 16956 16958
subst 16948 16949 16943 16954 16959
* 132 309
+ 16946 1418
= 16961 16962
spec 14642 51 14643
spec 16963 5 16964
subst 16942 16945 16943 16960 16965
subst 16942 16943 16917 16944 16966
refl 16939
law 16968
subst 16941 16933 16917 16967 16969
+ 1 16936
= 16937 16971
= 16935 1
+ 52 64
+ 11769 3015
+ 1 3015
= 16975 16976
refl 16974
law 16978
subst 16977 52 1 11830 16979
spec 11837 5 11838
subst 16973 16974 16925 16980 16981
refl 16934
law 16983
subst 16972 16932 16925 16982 16984
subst 16938 16939 16926 16970 16985
* 16922 1
+ 59 1418
= 16987 16988
spec 79 117 11848
spec 16989 11933 16990
subst 16924 16934 16926 16986 16991
subst 16924 16926 16919 16931 16992
* 6713 6
* 16922 173
= 16995 16987
refl 16994
law 16997
subst 16996 6 11933 14320 16998
spec 12163 1 12164
subst 16912 118 6713 17000 16914
subst 16895 16994 16921 16999 17001
subst 16895 16921 16919 16993 17002
subst 16920 16893 16919 17003 16914
+ 16917 16925
+ 5827 132
+ 17006 14572
= 17007 1
+ 64 117
+ 1 17009
+ 5843 17010
+ 3015 132
+ 5 17012
+ 5827 17013
= 17014 1
+ 5843 17009
+ 1 17016
+ 5827 17012
+ 5 17018
= 17019 8
+ 5827 12413
+ 3015 13733
= 17021 17022
spec 14749 64 14750
spec 17023 117 17024
refl 17017
law 17026
subst 17020 17016 16918 17025 17027
spec 14749 1 14750
spec 13735 17009 17029
subst 17015 17017 16919 17028 17030
+ 117 16925
+ 5843 17032
+ 132 14572
+ 5827 17034
= 17035 13733
= 17034 1
+ 117 64
+ 1 17038
+ 132 3015
+ 5 17040
= 17041 8
spec 12163 64 12164
refl 17039
law 17044
subst 17042 17038 17009 17043 17045
spec 6749 64 12183
subst 17037 17039 17010 17046 17047
refl 17033
law 17049
subst 17036 17032 17010 17048 17050
+ 17006 1
+ 5827 133
= 17052 17053
+ 874 5
+ 17055 1
= 17056 14745
all 17057
spec 23 5843 1778
spec 17058 117 17059
spec 17054 16925 17060
subst 17008 17033 17011 17051 17061
subst 17008 17011 16919 17031 17062
+ 16917 15522
+ 17006 16240
= 17065 17052
= 16240 1
= 16240 59
subst 17068 6 11933 14320 16869
subst 17067 16932 16925 16982 17069
refl 17064
law 17071
subst 17066 15522 16925 17070 17072
= 16891 16878
= 16890 1
= 16890 1418
subst 17076 6 11933 14320 16908
subst 17075 16933 16917 16967 17077
refl 16875
law 17079
subst 17074 16817 16917 17078 17080
subst 16892 17064 17005 17073 17081
subst 16892 17005 16919 17063 17082
subst 16892 16919 16893 17004 17083
subst 16892 16893 16876 16916 17084
mp 16877 16889 17085
mp 16849 16874 17086
mp 7212 1778 17087
intro 17088
gen 17089
mp 121 1778 17090
intro 17091
dne 17092
intro 17093
intro 17094
gen 17095
gen 17096
gen 17097
mp 232 16848 17098
intro 17099
+ 5 198
= 17101 0
= 198 0
imp 17102 17103
imp 222 17104
all 17105
= 14336 0
imp 17107 1458
ind 222
mp 17108 17109 2557
= 9 0
nz 8
law 17112
s 18
= 17114 1
+ 17 6
= 1 17116
addS 5 1
law 17118
refl 17101
law 17120
subst 17117 17101 9 17119 17121
subst 17115 17101 0 1778 17122
mp 17111 17113 17123
intro 17124
dne 17125
intro 17126
intro 17127
gen 17128
mp 17106 17110 17129
gen 17130
mp 224 17100 17131
intro 17132
spec 7545 1 7546
spec 13349 5 17134
spec 8627 1 8628
mp 113 17136 1778
mp 192 17137 1778
mp 191 17135 17138
mp 209 17139 1778
mp 9727 9728 17140
intro 17141
dne 17142
intro 17143
intro 17144
gen 17145
gen 17146
mp 220 17133 17147
intro 17148
mp 197 2630 1778
= 639 117
imp 17151 89
all 17152
imp 17153 89
spec 17152 1 1778
+ 638 5
= 17156 1
= 1 138
refl 140
law 17159
subst 17158 140 17 1778 17160
subst 1836 17 140 17161 7222
= 17156 133
+ 51 6713
+ 117 198
+ 132 6
= 1 17166
= 17166 1
+ 132 11933
= 17169 1
+ 51 6766
= 17171 309
refl 6745
law 17173
subst 17172 118 6713 17000 17174
+ 132 309
+ 51 133
= 17176 17177
spec 12175 51 12176
spec 17178 1 17179
subst 17170 6745 17164 17175 17180
= 17166 133
refl 17165
law 17183
subst 17182 198 309 14350 17184
subst 17168 6744 17164 17181 17185
subst 17167 17165 17164 17186 17184
+ 6686 1
+ 6742 5
= 17189 1
+ 6742 1
= 17191 17177
spec 13748 117 13749
spec 17192 1 17193
subst 17190 6745 17164 17175 17194
= 17156 13
refl 742
law 17197
subst 17196 376 6686 12750 17198
subst 17157 17188 17164 17195 17199
subst 17157 17164 17165 17187 17200
subst 17163 198 5 15076 17201
subst 17157 140 17 17162 17202
mp 13344 17155 17203
intro 17204
mp 17154 1778 17205
intro 17206
gen 17207
mp 201 17150 17208
intro 17209
dne 17210
mp 13347 1778 17211
intro 17212
= 117 118
subst 17214 0 1 2988 6475
subst 2292 25 5 1778 17215
mp 37 1778 17216
intro 17217
dne 17218
mp 13347 1778 17219
intro 17220
mp 197 17213 17221
intro 17222
dne 17223
mp 13347 1778 17224
intro 17225
gen 17226
mp 112 1778 17227
intro 17228
dne 17229
intro 17230
intro 17231
gen 17232
gen 17233
mp 216 17149 17234
intro 17235
imp 191 89
= 8 173
imp 17238 89
all 17239
imp 17240 89
imp 17237 17241
all 17242
imp 211 17243
all 17244
imp 102 89
imp 17246 16170
all 17247
ind 211
mp 102 1778 4212
intro 17250
dne 17251
intro 17252
gen 17253
mp 17248 17249 17254
= 25 376
imp 17256 89
all 17257
imp 17258 89
spec 180 1 1778
spec 179 17 17260
spec 16812 1 1778
= 639 6
imp 17263 89
all 17264
imp 17265 89
imp 712 17266
spec 180 17 1778
spec 17267 1 17268
mp 126 17269 1778
subst 7542 198 5 15076 17270
mp 13347 1778 17271
intro 17272
mp 365 17262 17273
mp 357 17261 17274
subst 16227 198 5 15076 17275
mp 17259 1778 17276
intro 17277
gen 17278
mp 201 17150 17279
intro 17280
dne 17281
mp 17241 1778 17282
intro 17283
spec 102 6 1778
subst 16154 0 1 2988 17285
mp 17241 1778 17286
intro 17287
mp 197 17284 17288
intro 17289
dne 17290
intro 17291
gen 17292
intro 17293
gen 17294
mp 17245 17255 17295
mp 212 17236 17296
intro 17297
imp 17103 89
= 6 198
imp 17300 89
all 17301
imp 17302 89
imp 17299 17303
imp 203 17304
all 17305
= 0 198
imp 17307 89
all 17308
imp 17309 89
imp 1471 17310
ind 203
dne 4851
intro 17313
mp 17311 17312 17314
= 198 198
spec 17301 1 1778
refl 198
law 17318
mp 17316 17317 17319
intro 17320
intro 17321
intro 17322
gen 17323
mp 17306 17315 17324
mp 204 17298 17325
intro 17326
mp 191 17135 1778
spec 114 5 1794
subst 1727 5 1 1778 2140
mp 1721 17329 17330
mp 209 17328 17331
mp 9727 9728 17332
intro 17333
intro 17334
gen 17335
gen 17336
mp 195 17327 17337
intro 17338
nz 1
law 17340
= 17101 14306
+ 1 6
= 17343 14336
= 6 0
imp 17344 17345
+ 1 173
= 17347 13
= 173 5
imp 17348 17349
all 17350
spec 46 198 1778
spec 17351 0 17352
spec 17346 5 17353
= 17116 1
= 1 6468
refl 14306
law 17357
subst 17356 14306 5 14310 17358
subst 14286 5 14306 17359 1778
+ 17 11933
= 17361 1
+ 17 309
= 17363 14295
spec 12017 51 12018
spec 17364 1 17365
subst 17362 13204 14283 14293 17366
= 17116 25
subst 17368 198 309 14350 17121
subst 17355 13203 14283 17367 17369
subst 17355 14283 7 14325 17370
subst 17355 7 14306 17360 17371
mp 17342 17354 17372
mp 17103 17341 17373
mp 89 1778 17374
intro 17375
gen 17376
mp 184 1778 17377
intro 17378
dne 17379
intro 17380
gen 17381
mp 187 17339 17382
intro 17383
spec 16504 1 1778
+ 376 5
= 17386 198
= 1 140
refl 25
law 17389
subst 17388 25 5 1778 17390
subst 1727 5 25 17391 2140
= 17386 1
+ 51 42
s 25
s 140
= 1 17396
= 17396 1
+ 42 51
+ 5 117
+ 17400 51
= 17401 1
+ 1 6684
spec 13205 17 13207
+ 1 6712
+ 5 6717
= 17406 8
refl 17405
law 17408
subst 17407 6712 6684 6716 17409
+ 17400 1
= 17411 12015
spec 22 17 11718
spec 17412 51 17413
subst 17402 17405 17403 17410 17414
subst 17402 17403 17394 17404 17415
s 42
= 1 17401
+ 42 0
s 17419
+ 17400 0
s 17421
= 17422 198
add0 42
law 17424
refl 17420
law 17426
subst 17423 17419 42 17425 17427
addS 42 0
law 17429
subst 17402 17420 17417 17428 17430
refl 17399
law 17432
subst 17418 17399 17417 17431 17433
= 17396 198
spec 6714 1 6715
refl 17395
law 17437
subst 17435 25 42 17436 17438
subst 17398 17417 17399 17434 17439
subst 17398 17399 17394 17416 17440
subst 17397 17395 17394 17441 17438
+ 6686 5
= 17443 1
+ 51 140
= 17445 309
refl 14295
law 17447
subst 17446 25 42 17436 17448
= 17188 6745
spec 13748 17 13749
spec 17450 1 17451
subst 17444 14295 17394 17449 17452
= 17386 13
refl 174
law 17455
subst 17454 173 6684 6732 17456
subst 17393 14294 17394 17453 17457
subst 17393 17394 17395 17442 17458
subst 17387 25 5 17392 17459
mp 175 17385 17460
intro 17461
mp 16506 1778 17462
intro 17463
gen 17464
mp 112 1778 17465
intro 17466
dne 17467
intro 17468
gen 17469
gen 17470
mp 181 17384 17471
intro 17472
spec 135 1 1778
+ 118 5
= 17475 18
= 6767 118
= 6766 117
imp 17477 17478
= 9182 8
= 9181 5
imp 17480 17481
all 17482
spec 40 118 1778
spec 17483 17 17484
spec 17479 5 17485
+ 6766 17
= 17487 1
+ 1 17400
+ 138 5
= 1 17490
= 17490 1
+ 6679 5
= 17493 1
+ 5 6713
spec 32 117 12033
+ 17 6766
= 17497 25
refl 12015
law 17499
subst 17498 118 6713 17000 17500
+ 6679 1
+ 17 133
= 17502 17503
spec 11676 117 11677
spec 17504 1 17505
subst 17494 12015 17495 17501 17506
subst 17494 17495 17489 17496 17507
= 17490 13
spec 12163 5 12164
refl 164
law 17511
subst 17509 140 17400 17510 17512
subst 17492 17411 17489 17508 17513
subst 17491 164 17489 17514 17512
+ 6713 5
+ 16922 17
= 17517 1
+ 1 140
+ 5 138
= 17520 8
refl 17519
law 17522
subst 17521 140 17400 17510 17523
+ 16922 1
= 17525 6748
spec 22 117 11718
spec 17526 5 17527
subst 17518 17519 17489 17524 17528
= 17487 42
refl 17475
law 17531
subst 17530 118 6713 17000 17532
subst 17488 17516 17489 17529 17533
subst 17488 17489 164 17515 17534
subst 17488 164 18 1778 17535
mp 17476 17486 17536
mp 119 17474 17537
intro 17538
mp 137 1778 17539
intro 17540
gen 17541
mp 167 1778 17542
intro 17543
dne 17544
intro 17545
gen 17546
gen 17547
gen 17548
mp 172 17473 17549
intro 17550
+ 1128 1
= 17552 151
imp 17553 89
all 17554
imp 17555 89
+ 6538 1
= 17557 1128
imp 17558 89
all 17559
imp 17560 89
+ 5843 1418
+ 1128 17562
= 17563 151
spec 17559 17562 1778
+ 5827 64
+ 6538 17566
= 17567 1048
= 1 11564
refl 552
law 17570
subst 17569 552 132 1778 17571
subst 3869 132 552 17572 3871
* 11564 5
+ 5827 17574
+ 6538 17575
* 11564 1
= 17576 17577
= 1 6766
refl 118
law 17580
subst 17579 118 17 1778 17581
subst 1836 17 118 17582 7222
= 17576 1
+ 5843 874
+ 2733 17585
+ 64 17586
* 552 118
* 11564 6766
= 1 17589
= 17589 1
+ 5 272
* 17592 6713
+ 17 589
* 17594 16922
= 17595 1
+ 64 5843
+ 2733 874
+ 17597 17598
+ 3015 5827
+ 927 8073
+ 17600 17601
= 17602 1
+ 5843 17598
+ 64 17604
+ 5827 17601
+ 3015 17606
= 17607 12413
+ 5827 11646
+ 927 13733
= 17609 17610
spec 14749 2733 14750
spec 17611 874 17612
refl 17605
law 17614
subst 17608 17604 17586 17613 17615
+ 17600 1
= 17617 17022
spec 12523 5843 12524
spec 17618 17598 17619
subst 17603 17605 17587 17616 17620
* 5 6713
* 272 6713
+ 17622 17623
* 17 16922
* 589 16922
+ 17625 17626
= 17627 1
+ 17597 17623
+ 17600 17626
= 17630 17617
= 17626 1
+ 1273 1128
+ 7949 6538
= 17634 1
+ 2733 1128
+ 927 6538
= 17637 11646
spec 12244 117 12245
refl 17636
law 17640
subst 17638 1128 874 17639 17641
+ 1 6538
= 17634 17643
refl 17633
law 17645
subst 17644 1273 2733 12246 17646
subst 17635 17636 17598 17642 17647
* 589 8
+ 7949 1544
= 17649 17650
* 596 8
* 596 5
+ 17653 1889
= 17652 17654
all 17655
spec 74 272 1778
spec 17656 1 17657
spec 17651 117 17658
subst 17632 17633 17598 17648 17659
refl 17629
law 17661
subst 17631 17623 17598 17660 17662
+ 1 17626
= 17627 17664
= 17625 1
+ 59 5843
+ 69 5827
= 17668 14594
refl 17667
law 17670
subst 17669 59 64 13793 17671
spec 11786 1 11787
spec 72 117 17673
subst 17666 17667 17597 17672 17674
refl 17624
law 17676
subst 17665 17622 17597 17675 17677
subst 17628 17629 17599 17663 17678
* 17594 1
+ 70 1544
= 17680 17681
* 140 1
+ 331 59
= 17683 17684
all 17685
spec 80 5 1778
spec 17686 272 17687
spec 17682 6713 17688
subst 17596 17624 17599 17679 17689
subst 17596 17599 17587 17621 17690
* 17592 118
* 17594 6766
= 17693 17680
refl 17692
law 17695
subst 17694 118 6713 17000 17696
* 1 6766
= 17589 17698
spec 11878 5 11879
refl 17588
law 17701
subst 17699 552 17592 17700 17702
subst 17591 17692 17593 17697 17703
subst 17591 17593 17587 17691 17704
subst 17590 17588 17587 17705 17702
+ 2733 5843
+ 64 17707
+ 874 17708
+ 927 5827
+ 3015 17710
+ 8073 17711
= 17712 1
+ 874 17707
+ 64 17714
+ 8073 17710
+ 3015 17716
= 17717 12413
= 17716 1
+ 874 5843
+ 2733 17720
+ 8073 5827
+ 927 17722
= 17723 11646
+ 8073 1
+ 1 8073
= 17725 17726
spec 15 874 1778
spec 17727 5843 17728
refl 17721
law 17730
subst 17724 17720 17585 17729 17731
+ 8073 11646
+ 927 17725
= 17733 17734
+ 8100 8
+ 8100 1
+ 5 17737
= 17736 17738
all 17739
spec 34 874 1778
spec 17740 2733 17741
spec 17735 5843 17742
subst 17719 17721 17586 17732 17743
refl 17715
law 17745
subst 17718 17714 17586 17744 17746
+ 8073 12413
+ 3015 17725
= 17748 17749
spec 17740 64 17741
spec 17750 17707 17751
subst 17713 17715 17587 17747 17752
* 552 1
+ 5843 17754
+ 874 17755
+ 8073 17575
= 17757 17725
= 17575 1
+ 64 2733
+ 5843 17760
+ 3015 927
+ 5827 17762
= 17763 1
+ 5843 2733
+ 64 17765
+ 5827 927
+ 3015 17767
= 17768 12413
spec 14595 2733 14596
refl 17766
law 17771
subst 17769 17765 17707 17770 17772
spec 17023 2733 17024
subst 17764 17766 17708 17773 17774
= 17575 13733
= 17574 1
* 17592 1
* 17594 5
= 17779 1
+ 59 1273
+ 69 7949
= 17782 1
+ 64 1273
+ 3015 7949
= 17785 12413
refl 17784
law 17787
subst 17786 1273 2733 12246 17788
= 17782 12250
refl 17781
law 17791
subst 17790 59 64 13793 17792
subst 17783 17784 17760 17789 17793
spec 17682 1 17688
subst 17780 17781 17760 17794 17795
= 17574 64
refl 17754
law 17798
subst 17797 552 17592 17700 17799
subst 17777 17778 17760 17796 17800
refl 17755
law 17802
subst 17776 17754 17760 17801 17803
subst 17759 17761 17708 17775 17804
refl 17756
law 17806
subst 17758 17755 17708 17805 17807
+ 1 17575
= 17576 17809
+ 1128 17755
refl 17811
law 17812
subst 17810 1128 874 17639 17813
subst 17584 17756 17709 17808 17814
subst 17584 17709 17587 17753 17815
subst 17584 17587 17588 17706 17816
subst 17578 118 17 17583 17817
subst 17568 552 132 17573 17818
mp 17564 17565 17819
intro 17820
mp 17561 1778 17821
intro 17822
gen 17823
mp 121 1778 17824
intro 17825
dne 17826
mp 17556 1778 17827
intro 17828
gen 17829
mp 136 1778 17830
intro 17831
dne 17832
intro 17833
intro 17834
gen 17835
gen 17836
gen 17837
gen 17838
mp 163 17551 17839
intro 17840
+ 6676 1
= 17842 138
imp 17843 89
all 17844
imp 17845 89
+ 1131 1
= 17847 6676
imp 17848 89
all 17849
imp 17850 89
+ 6676 8
= 17852 138
spec 17849 8 1778
+ 1131 18
= 17855 6713
+ 11564 1
= 17855 17857
= 17855 1
+ 5 6739
+ 1 17860
+ 552 118
+ 11564 6766
= 1 17863
= 17863 1
+ 17592 6713
+ 17594 16922
= 17867 1
+ 1 6739
+ 5 17869
spec 32 6739 12033
+ 272 6713
+ 5 17872
+ 589 16922
+ 17 17874
= 17875 25
= 17874 1
+ 1 6676
+ 5 1131
= 17879 8
spec 11878 117 11879
refl 17878
law 17882
subst 17880 6676 6739 17881 17883
+ 596 8
+ 5 1843
= 17885 17886
all 17887
spec 34 272 1778
spec 17888 1 17889
spec 6704 117 17890
subst 17877 17878 17869 17884 17891
refl 17873
law 17893
subst 17876 17872 17869 17892 17894
+ 17594 1
+ 17 1493
= 17896 17897
spec 11676 272 11677
spec 17898 6713 17899
subst 17868 17873 17870 17895 17900
subst 17868 17870 17861 17871 17901
+ 17592 118
+ 17594 6766
= 17904 17896
refl 17903
law 17906
subst 17905 118 6713 17000 17907
+ 1 6766
= 17863 17909
refl 17862
law 17911
subst 17910 552 17592 17700 17912
subst 17865 17903 17866 17908 17913
subst 17865 17866 17861 17902 17914
subst 17864 17862 17861 17915 17912
+ 6739 13
+ 132 589
+ 17918 11727
= 17919 1
+ 1 17592
+ 117 17921
+ 5 17594
+ 132 17923
= 17924 1
+ 117 17592
+ 1 17926
+ 132 17594
+ 5 17928
= 17929 8
+ 132 25
= 17931 17503
spec 12175 5 12176
spec 17932 272 17933
refl 17927
law 17935
subst 17930 17926 17860 17934 17936
spec 6749 17592 12183
subst 17925 17927 17861 17937 17938
+ 272 13
+ 117 17940
+ 589 11727
+ 132 17942
= 17943 133
= 17942 1
+ 1 552
+ 5 11564
= 17947 8
refl 17946
law 17949
subst 17948 552 17592 17700 17950
spec 6704 5 17890
subst 17945 17946 17921 17951 17952
refl 17941
law 17954
subst 17944 17940 17921 17953 17955
+ 17918 1
+ 132 1493
= 17957 17958
+ 552 1
= 17960 12172
all 17961
spec 23 117 1778
spec 17962 272 17963
spec 17959 13 17964
subst 17920 17941 17922 17956 17965
subst 17920 17922 17861 17939 17966
+ 6739 8
+ 17918 18
= 17969 17957
refl 17968
law 17971
subst 17970 8 13 11975 17972
+ 1 18
= 17855 17974
refl 17852
law 17976
subst 17975 6676 6739 17881 17977
subst 17859 17968 17917 17973 17978
subst 17859 17917 17861 17967 17979
subst 17859 17861 17862 17916 17980
subst 17858 118 17 17583 17981
subst 17856 552 132 17573 17982
mp 17853 17854 17983
intro 17984
mp 17851 1778 17985
intro 17986
gen 17987
mp 121 1778 17988
intro 17989
dne 17990
mp 17846 1778 17991
intro 17992
gen 17993
mp 136 1778 17994
intro 17995
dne 17996
intro 17997
intro 17998
gen 17999
gen 18000
gen 18001
gen 18002
mp 150 17841 18003
intro 18004
= 6747 17
spec 4339 8 1778
+ 272 18
= 18008 1
= 18008 13
= 1 9181
subst 18011 6766 117 1778 9303
refl 117
law 18013
subst 1839 117 6766 18012 18014
+ 1 16922
+ 9181 5
= 1 18017
= 18017 1
+ 9483 5
= 18020 1
+ 5 10548
spec 32 132 12033
+ 17 552
= 18024 25
spec 6693 1 6694
refl 6748
law 18027
subst 18025 133 10548 18026 18028
+ 9483 1
+ 17 1334
= 18030 18031
spec 11676 132 11677
spec 18032 1 18033
subst 18021 6748 18022 18029 18034
subst 18021 18022 18016 18023 18035
= 18017 13
spec 6693 5 6694
refl 6767
law 18039
subst 18037 6766 16922 18038 18040
subst 18019 17525 18016 18036 18041
subst 18018 6767 18016 18042 18040
+ 132 13
+ 272 11727
= 18045 1
+ 5 9181
= 18047 8
refl 17909
law 18049
subst 18048 6766 16922 18038 18050
spec 6705 1 6706
spec 12174 5 18052
subst 18046 17909 18016 18051 18053
= 18008 1334
refl 6747
law 18056
subst 18055 8 13 11975 18057
subst 18009 18044 18016 18054 18058
subst 18009 18016 6767 18043 18059
subst 18010 6766 117 18015 18060
subst 18009 118 17 17583 18061
mp 18006 18007 18062
intro 18063
mp 4341 1778 18064
intro 18065
gen 18066
mp 121 1778 18067
intro 18068
dne 18069
mp 1319 1778 18070
intro 18071
gen 18072
mp 121 1778 18073
intro 18074
dne 18075
intro 18076
intro 18077
gen 18078
gen 18079
gen 18080
mp 131 18005 18081
intro 18082
= 14306 1
spec 111 0 1778
= 6468 1
subst 18086 5 1 1778 14310
mp 18084 18085 18087
intro 18088
intro 18089
gen 18090
gen 18091
mp 116 18083 18092
intro 18093
= 14331 198
spec 105 51 1778
= 1 6
subst 18097 198 309 14350 17319
subst 14335 309 198 18098 14333
mp 18095 18096 18099
intro 18100
gen 18101
mp 108 18094 18102
intro 18103
spec 100 1 1778
spec 3 1 1778
mp 3 18105 18106
intro 18107
gen 18108
mp 103 18104 18109
intro 18110
= 14336 1
spec 95 0 1778
mp 18112 18113 14340
intro 18114
gen 18115
mp 98 18111 18116
intro 18117
spec 90 1 1778
mp 56 18119 2146
intro 18120
gen 18121
mp 93 18118 18122
intro 18123
* 69 198
* 17 226
= 18125 18126
imp 84 18127
all 18128
* 59 0
* 1 0
* 5 18131
= 18130 18132
ind 84
* 69 0
= 18135 1
* 5 0
= 4227 70
= 1 18137
mul0 1
law 18140
refl 18131
law 18142
subst 18139 18131 0 18141 18143
refl 18137
law 18145
subst 18138 0 18131 18144 18146
= 1 4227
mul0 5
law 18149
subst 18148 18137 0 18150 18146
subst 2631 18137 18132 18147 18151
mul0 59
law 18153
subst 18136 0 18132 18152 18154
mp 18133 18134 18155
* 426 6
= 18157 1
+ 82 69
* 426 5
+ 18160 426
= 18161 1
+ 83 69
+ 14998 426
= 18164 1
+ 59 5
* 17 18166
+ 69 17
* 117 18168
= 18169 331
= 1 16896
mulS 5 1
law 18172
refl 226
law 18174
subst 18171 226 18166 18173 18175
refl 18167
law 18177
subst 18170 18166 226 18176 18178
= 1 18169
+ 69 1
* 117 18181
+ 14998 331
= 18182 18183
spec 12589 59 12590
spec 18184 5 18185
subst 18180 18167 18163 18186 18178
subst 18165 18167 18126 18179 18187
= 18161 14089
refl 18159
law 18190
subst 18189 82 83 1778 18191
subst 18162 18163 18126 18188 18192
mulS 69 1
law 18194
subst 18158 18159 18126 18193 18195
intro 18196
gen 18197
mp 18129 18156 18198
gen 18199
gen 18200
mp 87 18124 18201
intro 18202
+ 117 17
* 18204 5
= 18205 1
* 1 18
* 5 18204
= 18208 1
+ 1369 64
+ 5843 3015
= 18211 1
+ 70 64
+ 153 3015
= 18214 4170
spec 66 1 1778
spec 65 5 18216
refl 18213
law 18218
subst 18215 64 59 18217 18219
= 18211 16976
spec 65 17 18216
refl 18210
law 18223
subst 18221 1369 70 18222 18224
subst 18212 18213 77 18220 18225
* 5 118
+ 5843 59
= 18227 18228
spec 73 17 11822
spec 18229 5 18230
subst 18209 18210 77 18226 18231
* 18204 1
* 1 18204
= 18233 18234
spec 66 18 1778
spec 18235 1 18236
subst 18206 18207 77 18232 18237
gen 18238
gen 18239
gen 18240
mp 81 18203 18241
intro 18242
* 17 17101
+ 69 225
= 18244 18245
imp 72 18246
all 18247
* 5 14336
+ 59 18137
= 18249 18250
ind 72
* 17 14306
= 18253 1
= 69 1
+ 59 0
+ 69 0
= 18257 18181
refl 18256
law 18259
subst 18258 0 18137 18151 18260
= 1 18257
add0 59
law 18263
subst 18262 18256 59 18264 18260
subst 18255 18256 18250 18261 18265
= 18253 70
refl 18249
law 18268
subst 18267 14336 1 14340 18269
subst 18254 59 18250 18266 18270
mp 18251 18252 18271
* 117 17116
= 18273 1
* 17 9
* 117 17114
= 18276 1
+ 68 17
* 117 18
+ 18279 117
= 18280 1
+ 71 17
+ 426 153
+ 18283 117
= 18284 1
+ 70 17
+ 69 18286
+ 153 117
+ 426 18288
+ 426 1
= 18289 18290
mulS 17 1
law 18292
subst 16818 225 18286 18293 16820
refl 18287
law 18295
subst 18291 18286 225 18294 18296
+ 18283 1
+ 426 4170
= 18298 18299
+ 5825 5
+ 18301 1
+ 5825 8
= 18302 18303
all 18304
spec 23 69 1778
spec 18305 70 18306
spec 18300 17 18307
subst 18285 18287 18245 18297 18308
= 18280 6713
refl 18278
law 18311
subst 18310 68 71 1778 18312
subst 18281 18282 18245 18309 18313
mulS 17 8
law 18315
subst 18277 18278 18245 18314 18316
= 18273 331
refl 18244
law 18319
subst 18318 17101 9 17119 18320
subst 18274 18275 18245 18317 18321
intro 18322
gen 18323
mp 18248 18272 18324
gen 18325
gen 18326
mp 75 18243 18327
intro 18328
= 226 15857
imp 65 18330
all 18331
= 18131 48
ind 65
= 18137 1
subst 4155 48 0 4153 4157
subst 18335 0 48 18336 18141
mp 18333 18334 18337
= 16896 1
= 18168 1
+ 64 5
* 6 17
= 1 18342
spec 62 1 1778
spec 61 5 18344
refl 15857
law 18346
subst 18343 15857 18341 18345 18347
= 18168 42
refl 18166
law 18350
subst 18349 59 64 1778 18351
subst 18340 18341 15857 18348 18352
subst 18339 18166 15857 18353 18173
intro 18354
gen 18355
mp 18332 18338 18356
gen 18357
mp 67 18329 18358
intro 18359
* 6 198
+ 226 198
= 18361 18362
imp 61 18363
all 18364
+ 18131 0
= 15980 18366
ind 61
= 15984 1
+ 18137 0
= 1 18370
add0 18131
law 18372
refl 18366
law 18374
subst 18371 18366 18131 18373 18375
subst 2631 18131 18366 18376 18144
subst 18369 0 18366 18377 15988
mp 18367 18368 18378
* 173 6
= 18380 1
+ 14559 173
= 18382 1
+ 60 6
+ 69 5
+ 18385 173
= 18386 1
+ 60 5
s 18388
+ 18385 17
s 18390
= 18391 1
+ 18166 1
s 18393
+ 18168 5
s 18395
= 18396 1
+ 18166 198
+ 18168 6
= 18399 17343
refl 18398
law 18401
subst 18400 18166 226 18176 18402
= 1 18399
addS 18166 1
law 18405
subst 18404 18398 18394 18406 18402
subst 18397 18398 18362 18403 18407
= 18391 198
+ 18385 1
+ 18181 5
= 18410 18411
+ 522 1
+ 18290 5
= 18413 18414
all 18415
spec 29 59 1778
spec 18416 1 18417
spec 18412 5 18418
refl 18389
law 18420
subst 18409 18388 18393 18419 18421
subst 18392 18394 18362 18408 18422
addS 60 5
law 18424
subst 18387 18389 18362 18423 18425
= 18382 17347
subst 18427 58 60 1778 16108
subst 18383 18384 18362 18426 18428
mulS 6 1
law 18430
subst 18381 16106 18362 18429 18431
intro 18432
gen 18433
mp 18365 18379 18434
gen 18435
mp 63 18360 18436
intro 18437
* 51 198
= 18439 198
imp 56 18440
all 18441
* 51 0
= 18443 0
ind 56
mul0 51
law 18446
mp 18444 18445 18447
* 51 6
= 18449 1
+ 55 51
+ 238 51
= 18452 1
+ 55 0
s 18454
+ 238 0
s 18456
= 18457 1
s 55
= 239 198
refl 18459
law 18461
subst 18460 55 1 1778 18462
= 18457 198
add0 55
law 18465
refl 18455
law 18467
subst 18464 18454 55 18466 18468
subst 18458 18459 198 18463 18469
addS 55 0
law 18471
subst 18453 18455 198 18470 18472
mulS 51 1
law 18474
subst 18450 18451 198 18473 18475
intro 18476
gen 18477
mp 18442 18448 18478
mp 57 18438 18479
intro 18480
= 11769 1
+ 18131 1
+ 18137 5
= 18484 1
= 18484 13
refl 18483
law 18487
subst 18486 18131 0 18141 18488
subst 18485 2 1 18106 18489
mulS 1 0
law 18491
subst 18482 18483 1 18490 18492
gen 18493
mp 54 18481 18494
intro 18495
* 0 198
= 18497 0
imp 49 18498
all 18499
* 0 0
= 18501 0
ind 49
mul0 0
law 18504
mp 18502 18503 18505
* 0 6
= 18507 1
+ 48 0
+ 4154 0
= 18510 1
add0 48
law 18512
subst 18511 48 0 1778 18513
mulS 0 1
law 18515
subst 18508 18509 0 18514 18516
intro 18517
gen 18518
mp 18500 18506 18519
mp 50 18496 18520
intro 18521
= 118 25
imp 18523 7212
= 133 8
imp 18525 4268
all 18526
spec 40 17 1778
spec 18527 5 18528
spec 18524 1 18529
= 140 1
= 17400 1
spec 14 5 14332
subst 18532 13 8 18533 1778
subst 18531 42 8 18534 17436
mp 36 18530 18535
intro 18536
gen 18537
gen 18538
gen 18539
mp 47 18522 18540
intro 18541
+ 17 198
= 18543 17101
imp 18544 37
imp 38 18545
all 18546
= 14306 14336
imp 18548 109
ind 38
subst 18086 14336 1 14340 1778
subst 1684 14306 1 18551 17359
intro 18552
mp 18549 18550 18553
= 17395 9
inj 25 8
law 18556
+ 117 6
= 18558 1
subst 18559 17101 9 17119 1778
= 1 18558
addS 17 1
law 18562
refl 18543
law 18564
subst 18561 18543 17395 18563 18565
subst 17398 18543 9 18560 18566
mp 18555 18557 18567
mp 36 1778 18568
intro 18569
intro 18570
gen 18571
mp 18547 18554 18572
gen 18573
gen 18574
mp 41 18542 18575
intro 18576
+ 117 18
= 18578 1
+ 18204 5
= 18580 1
+ 11727 1
+ 17 117
+ 18583 1
= 18584 12440
spec 11676 17 11677
spec 18585 1 18586
= 18580 13
spec 6714 5 6715
refl 19
law 18590
subst 18588 18 11727 18589 18591
subst 18581 18582 31 18587 18592
= 1 18580
+ 18204 1
= 18595 12439
spec 6769 5 6770
spec 18596 1 18597
subst 18594 19 20 18598 18591
subst 18579 19 31 18593 18599
gen 18600
gen 18601
gen 18602
mp 35 18577 18603
intro 18604
+ 17 13
+ 140 17
= 1 18607
spec 6769 1 6770
spec 11675 5 18609
refl 26
law 18611
subst 18608 26 18606 18610 18612
= 18578 118
refl 20
law 18615
subst 18614 8 13 11975 18616
subst 18579 18606 26 18613 18617
subst 18581 20 26 18618 18598
gen 18619
gen 18620
gen 18621
mp 30 18605 18622
intro 18623
+ 18 198
+ 17 17101
= 18625 18626
imp 21 18627
all 18628
+ 8 0
+ 5 14336
= 18630 18631
ind 21
+ 18 0
= 18634 1
= 18 25
= 1 14306
refl 14336
law 18638
subst 18637 14336 1 14340 18639
refl 8
law 18641
subst 18636 1 14336 18640 18642
add0 8
law 18644
subst 18635 8 18631 18643 18645
mp 18632 18633 18646
+ 18204 6
= 18648 1
s 19
s 18580
= 18651 1
s 20
s 18578
= 18654 1
+ 17 9
+ 117 17114
= 18657 118
refl 18656
law 18659
subst 18658 9 17101 17122 18660
= 1 18657
addS 17 8
law 18663
subst 18662 18656 18653 18664 18660
subst 18655 18656 18626 18661 18665
= 18651 198
refl 18650
law 18668
subst 18667 19 20 1778 18669
subst 18652 18653 18626 18666 18670
addS 18 1
law 18672
subst 18649 18650 18626 18671 18673
intro 18674
gen 18675
mp 18629 18647 18676
gen 18677
gen 18678
mp 24 18624 18679
intro 18680
= 17101 14278
imp 14 18682
all 18683
= 14336 2
ind 14
+ 0 5
= 1 18687
refl 2
law 18689
subst 18688 2 1 18106 18690
subst 18084 1 2 18691 14340
mp 18685 18686 18692
s 13
= 1 14281
spec 11 1 1778
spec 10 5 18696
subst 18695 14278 18694 18697 14352
= 17114 198
refl 9
law 18700
subst 18699 8 13 1778 18701
subst 17115 18694 14278 18698 18702
subst 17355 9 14278 18703 17119
intro 18704
gen 18705
mp 18684 18693 18706
gen 18707
mp 16 18681 18708
intro 18709
+ 6 198
s 17101
= 18711 18712
imp 10 18713
all 18714
+ 198 0
= 18716 14337
ind 10
+ 6 0
= 18719 1
subst 17300 1 14336 18640 17319
add0 198
law 18722
subst 18720 198 14337 18721 18723
mp 18717 18718 18724
+ 173 6
= 18726 1
s 7
s 14284
= 18729 1
s 9
s 17114
= 18732 198
refl 18731
law 18734
subst 18733 9 17101 17122 18735
= 18729 198
refl 18728
law 18738
subst 18737 7 9 1778 18739
subst 18730 18731 18712 18736 18740
addS 6 1
law 18742
subst 18727 18728 18712 18741 18743
intro 18744
gen 18745
mp 18715 18725 18746
gen 18747
mp 12 18710 18748
intro 18749
+ 0 198
= 18751 198
imp 3 18752
all 18753
+ 0 0
= 18755 0
ind 3
add0 0
law 18758
mp 18756 18757 18759
+ 0 6
= 18761 1
s 2
s 18687
= 18764 198
refl 18763
law 18766
subst 18765 2 1 1778 18767
addS 0 1
law 18769
subst 18762 18763 198 18768 18770
intro 18771
gen 18772
mp 18754 18760 18773
mp 4 18750 18774"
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
    (link Peanis.Theory.pa target part9.rest 15 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((Nat.succ 0) = 0) → (n2 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n1) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = 0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((Nat.succ 0) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((n3 * n1) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → False))))))) → (n1 = (Nat.succ 0)))))) :=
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
