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
imp 10 152
all 153"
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
imp 1047 1408
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1224 1472
imp 1470 1745
imp 1746 89
imp 1744 1747
imp 1748 89
imp 1749 89
imp 1407 1750
imp 1751 89
imp 1752 89
imp 1457 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1708 942
all 1759
all 1760
= 639 1713
imp 1762 89
all 1763
imp 1764 89
+ 1718 132
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1765 1771
imp 1772 89
imp 1773 89
imp 1761 1774
imp 1775 89
imp 1776 89
imp 252 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1708 850
all 1786
all 1787
+ 640 1
= 1789 1713
imp 1790 89
all 1791
imp 1792 89
+ 1718 272
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 89
imp 1788 1802
imp 1803 89
imp 1804 89
imp 252 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1340 1405
= 64 132
imp 1815 89
imp 1214 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1377 1423
imp 1417 1822
imp 1823 89
imp 1821 1824
imp 1825 89
imp 1826 89
imp 1814 1827
imp 1828 89
imp 1829 89
imp 1406 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 970
imp 1813 1836
imp 1708 1017
all 1838
all 1839
imp 1840 1774
imp 1841 89
imp 1842 89
imp 252 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1697 970
imp 1851 1852
all 1853
imp 1203 1072
imp 1855 89
imp 1856 89
imp 252 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1576 1408
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1224 1588
imp 1542 1871
imp 1872 89
imp 1870 1873
imp 1874 89
imp 1875 89
imp 1407 1876
imp 1877 89
imp 1878 89
imp 1561 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 1612
imp 1865 1885
all 1886
all 1887
imp 1470 1888
hyp
spec 1703 5 1890
spec 1889 51 1891
mp 1677 1892 1890
spec 1854 5 1893
spec 1837 1 1894
spec 1738 5 1890
mp 1785 1895 1896
mp 1758 1897 1890
intro 1898
gen 1899
intro 1900
gen 1901
intro 1902
imp 1761 1727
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
spec 56 1 1890
* 117 132
s 1916
+ 1917 1
= 1918 1713
imp 1919 89
all 1920
imp 1921 89
+ 1718 1916
= 17 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 1930 89
imp 1761 1931
imp 1932 89
imp 1933 89
imp 252 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 969 1942
spec 907 1 1890
spec 906 0 1944
spec 1943 51 1945
spec 307 1 1890
mp 307 1946 1947
subst 1914 55 1 1915 1948
gen 1949
mp 1739 1903 1950
intro 1951
imp 1576 1816
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1377 1588
imp 1542 1958
imp 1959 89
imp 1957 1960
imp 1961 89
imp 1962 89
imp 1814 1963
imp 1964 89
imp 1965 89
imp 1561 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
= 1 117
imp 1971 1972
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 1976 89
imp 1977 89
imp 252 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
= 52 17
imp 1987 89
imp 1986 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1405 89
= 1418 51
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1994 1999
imp 1417 2000
imp 2001 89
imp 1993 2002
imp 2003 89
imp 2004 89
imp 1975 2005
imp 2006 89
imp 2007 89
imp 1974 2008
imp 2009 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 1686
imp 2018 89
imp 2019 89
imp 2012 2020
imp 2021 89
imp 2022 89
imp 2011 2023
imp 2024 89
+ 596 1
= 2026 51
imp 2027 89
all 2028
imp 2029 89
imp 2030 1405
v n12
* 5 2032
s 2033
+ 2034 1
= 2035 278
imp 2036 89
all 2037
imp 2038 89
+ 283 2033
= 132 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 271 2047
imp 1001 2048
all 2049
all 2050
imp 2051 1036
imp 2052 89
imp 2053 89
imp 252 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 1578
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
= 237 596
imp 2068 89
all 2069
imp 2070 89
* 596 1
= 2072 5
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 1543 2077
imp 2071 2078
imp 2079 89
imp 2067 2080
imp 2081 89
imp 2082 89
imp 1562 2083
imp 2084 89
imp 2085 89
imp 2031 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
= 1 132
imp 2091 2092
all 2093
imp 2025 2094
+ 767 1
= 2096 51
imp 2097 89
all 2098
imp 2099 89
imp 2100 1405
= 272 0
imp 2102 1405
v n13
* 5 2104
s 2105
+ 2106 1
= 2107 278
imp 2108 89
all 2109
imp 2110 89
+ 283 2105
= 132 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 271 2119
imp 1001 2120
all 2121
all 2122
imp 2123 1036
imp 2124 89
imp 2125 89
imp 252 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 64 589
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
= 237 767
imp 2142 89
all 2143
imp 2144 89
imp 2102 89
* 767 1
= 2147 5
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2145 2153
imp 2154 89
imp 2141 2155
imp 2156 89
imp 2157 89
imp 2103 2158
imp 2159 89
imp 2160 89
imp 2101 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 1612
all 2167
imp 1968 2168
all 2169
imp 2062 1408
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 1224 2077
imp 2071 2176
imp 2177 89
imp 2175 2178
imp 2179 89
imp 2180 89
imp 1407 2181
imp 2182 89
imp 2183 89
imp 2031 2184
imp 2185 89
+ 800 1
= 2187 51
imp 2188 89
all 2189
imp 2190 89
imp 2191 1405
v n14
* 5 2193
s 2194
+ 2195 1
= 2196 278
imp 2197 89
all 2198
imp 2199 89
+ 283 2194
= 132 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 271 2208
imp 1001 2209
all 2210
all 2211
imp 2212 1036
imp 2213 89
imp 2214 89
imp 252 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 1578
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 237 800
imp 2229 89
all 2230
imp 2231 89
* 800 1
= 2233 5
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 1543 2238
imp 2232 2239
imp 2240 89
imp 2228 2241
imp 2242 89
imp 2243 89
imp 1562 2244
imp 2245 89
imp 2246 89
imp 2192 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 1612
all 2253
imp 2186 2254
all 2255
all 2256
spec 1618 117 1890
spec 2257 5 2258
spec 2170 17 2259
spec 2095 51 2260
imp 196 1340
imp 1313 1647
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
= 1273 51
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 197 2272
imp 1238 2273
imp 2274 89
imp 2267 2275
imp 2276 89
imp 2277 89
imp 2262 2278
imp 2279 89
imp 2280 89
imp 2011 2281
imp 2282 89
imp 1986 2283
imp 1238 2284
imp 760 1255
all 2286
all 2287
imp 2288 854
imp 2289 89
imp 2290 89
imp 252 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 1576 1647
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
= 1544 51
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 197 2309
imp 1542 2310
imp 2311 89
imp 2304 2312
imp 2313 89
imp 2314 89
imp 1645 2315
imp 2316 89
imp 2317 89
imp 1561 2318
imp 2319 89
imp 2299 2320
imp 1542 2321
all 2322
spec 1672 117 1890
spec 2323 17 2324
spec 2285 5 2325
mp 1417 2326 1890
mp 1083 2327 1890
mp 2010 2261 2328
spec 1973 1 2329
mp 1697 2330 1890
intro 2331
intro 2332
gen 2333
gen 2334
intro 2335
gen 2336
gen 2337
mp 1704 1952 2338
intro 2339
= 237 51
imp 2341 89
all 2342
imp 2343 89
spec 186 51 1890
= 237 5
imp 2346 89
all 2347
imp 2348 89
imp 712 2349
imp 1417 2350
imp 113 2349
imp 1677 2352
all 2353
spec 130 236 1890
spec 2354 17 2355
spec 2351 51 2356
mp 1470 2357 1890
mp 1456 2358 1890
mp 2344 2345 2359
intro 2360
dne 2361
intro 2362
mp 1457 1890 2363
= 0 1
imp 2365 89
imp 322 2366
spec 194 0 1890
spec 2367 1 2368
imp 1047 322
imp 1119 322
all 2371
spec 1623 17 1890
= 309 236
imp 2374 89
all 2375
imp 2376 89
imp 2349 322
imp 2377 2378
imp 113 322
imp 318 2380
all 2381
spec 130 51 1890
spec 2382 236 2383
spec 2379 17 2384
spec 107 51 1890
mp 2377 2385 2386
mp 1470 2387 1890
mp 570 2373 2388
spec 2372 5 2389
spec 2370 1 2390
mp 865 2391 1890
mp 322 2369 2392
= 1 5
refl 1
law 2395
subst 2394 1 0 1890 2396
mp 2365 2393 2397
intro 2398
mp 196 2399 1890
intro 2400
dne 2401
intro 2402
mp 1645 1890 2403
imp 53 89
imp 865 2405
imp 2406 89
spec 1650 1 1890
mp 865 1890 1890
spec 53 1 1890
mp 53 2409 2410
intro 2411
mp 2407 2408 2412
intro 2413
mp 1652 1890 2414
= 17 51
= 51 17
= 51 1
imp 2418 89
imp 2349 2419
spec 194 51 1890
spec 2420 17 2421
mp 1470 2422 1890
refl 17
law 2424
subst 1972 17 51 1890 2425
mp 2417 2423 2426
intro 2427
spec 1643 17 1890
mp 1656 2429 1890
mp 2416 2428 2430
intro 2431
intro 2432
intro 2433
mp 1659 2415 2434
intro 2435
mp 1662 2404 2436
intro 2437
mp 1665 2364 2438
intro 2439
intro 2440
intro 2441
gen 2442
gen 2443
gen 2444
mp 1673 2340 2445
intro 2446
spec 1637 1 1890
spec 1636 51 2448
mp 1642 2449 1890
spec 92 1 1890
mp 92 2450 2451
intro 2452
gen 2453
mp 1644 2447 2454
intro 2455
= 17 1
imp 357 2457
imp 126 2458
spec 219 5 1890
spec 2459 1 2460
imp 197 126
imp 921 2462
spec 1627 5 1890
spec 2463 1 2464
mp 917 2465 1890
mp 197 2466 1890
mp 113 2461 2467
spec 1627 1 1890
spec 1626 5 2469
mp 361 2470 1890
mp 1994 2471 1890
mp 209 2468 2472
mp 109 1890 2473
intro 2474
refl 5
law 2476
subst 1612 5 0 1890 2477
subst 109 0 5 2478 1890
intro 2479
= 48 17
imp 2481 89
all 2482
imp 2483 89
spec 1633 5 1890
subst 493 1 0 1890 1890
mp 2484 2485 2486
mp 1405 2480 2487
subst 2394 1 5 2488 2396
mp 109 1890 2489
intro 2490
mp 197 2475 2491
intro 2492
dne 2493
mp 109 1890 2494
intro 2495
subst 2457 0 1 2397 1890
intro 2497
spec 1633 1 1890
subst 361 5 0 1890 1890
mp 1632 2499 2500
mp 196 2498 2501
mp 109 1890 2502
intro 2503
mp 1994 2496 2504
intro 2505
dne 2506
intro 2507
intro 2508
gen 2509
gen 2510
mp 1638 2456 2511
intro 2512
spec 49 1 1890
* 0 5
= 1 2515
refl 48
law 2517
subst 2516 48 5 1890 2518
subst 2457 48 0 2514 2519
mp 1405 1890 2520
intro 2521
gen 2522
mp 1631 1890 2523
intro 2524
dne 2525
intro 2526
gen 2527
mp 1634 2513 2528
intro 2529
+ 153 1
= 2531 17
imp 2532 89
all 2533
imp 2534 89
= 118 153
imp 2536 89
all 2537
imp 2538 89
= 133 151
imp 2540 89
all 2541
imp 2542 89
= 152 5
imp 2544 89
all 2545
imp 2546 89
imp 2547 712
imp 2543 2548
= 1334 17
imp 2550 89
all 2551
imp 2552 89
= 1334 5
imp 2554 89
all 2555
imp 2556 89
imp 113 2557
imp 2553 2558
all 2559
spec 130 17 1890
spec 2560 70 2561
spec 2549 5 2562
* 132 5
= 133 2564
imp 2565 89
all 2566
imp 2567 89
imp 322 2568
spec 352 17 1890
spec 2569 1 2570
imp 2366 322
imp 102 2572
spec 215 0 1890
spec 2573 1 2574
spec 102 1 1890
mp 102 2575 2576
refl 0
law 2578
subst 196 0 1 1890 2579
mp 196 1890 2580
intro 2581
mp 2366 2577 2582
mp 322 2571 2583
mp 2539 2563 2584
= 153 1
imp 2586 2547
spec 115 70 1890
spec 2587 5 2588
mp 914 2589 1890
mp 2535 2585 2590
intro 2591
* 17 0
mul0 17
law 2594
= 153 331
refl 70
law 2597
subst 2596 1 0 1890 2598
subst 2586 2593 0 2595 2599
= 1 153
subst 2601 70 5 1890 2598
subst 2457 70 0 2600 2602
mp 1405 1890 2603
intro 2604
mp 197 2592 2605
mp 122 1890 2606
intro 2607
gen 2608
mp 916 1890 2609
intro 2610
dne 2611
intro 2612
intro 2613
gen 2614
gen 2615
mp 1628 2530 2616
intro 2617
imp 997 322
all 2619
imp 1621 2620
all 2621
imp 969 322
all 2623
ind 1621
imp 256 850
all 2626
all 2627
imp 2628 958
imp 2629 89
imp 2630 89
imp 252 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 970
spec 972 5 1890
spec 2640 1 2641
mp 969 2642 1890
subst 2394 1 51 2643 2396
spec 97 51 1890
subst 322 51 1 2644 2645
intro 2646
gen 2647
mp 2624 2625 2648
= 174 1286
imp 2650 89
all 2651
imp 2652 89
imp 2653 1017
all 2654
all 2655
s 640
* 2657 5
s 2658
= 742 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 117
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2656 2673
imp 2674 89
imp 2675 89
imp 252 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
* 1 132
= 5 2685
imp 2686 89
imp 1986 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2684 2692
imp 870 1105
all 2694
all 2695
imp 2696 986
imp 2697 89
imp 2698 89
imp 252 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
* 1 272
= 5 2708
imp 2709 89
imp 1269 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2707 2715
all 2716
spec 1058 17 1890
spec 2717 5 2718
spec 2693 1 2719
mp 997 2720 1890
mp 1049 1890 1890
intro 2722
intro 2723
mp 1051 1890 2724
intro 2725
dne 2726
subst 1612 5 1048 2727 2477
spec 329 1 1890
spec 328 117 2729
imp 1986 322
spec 2731 1 1890
mp 1047 1890 1890
intro 2733
intro 2734
mp 1051 1890 2735
intro 2736
dne 2737
mp 1047 2732 2738
mp 322 2730 2739
mp 437 2740 1890
subst 322 1048 5 2728 2741
mp 318 1890 2742
intro 2743
gen 2744
mp 1054 2721 2745
intro 2746
dne 2747
intro 2748
gen 2749
intro 2750
gen 2751
mp 2622 2649 2752
intro 2753
gen 2754
mp 1624 2618 2755
intro 2756
= 5 117
imp 2030 1223
imp 2102 1223
imp 1170 2048
all 2761
all 2762
imp 2763 1357
imp 2764 89
imp 2765 89
imp 252 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 1369 589
imp 2775 89
imp 2774 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
= 2072 17
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2146 2786
imp 2071 2787
imp 2788 89
imp 2781 2789
imp 2790 89
imp 2791 89
imp 2760 2792
imp 2793 89
imp 2794 89
imp 2759 2795
imp 2796 89
imp 2030 1499
imp 2102 1499
= 174 1239
imp 2800 89
all 2801
imp 2802 89
imp 2803 2048
all 2804
all 2805
s 767
* 2807 5
s 2808
= 742 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 117
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2806 2823
imp 2824 89
imp 2825 89
imp 252 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 2136
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2146 2077
imp 2071 2840
imp 2841 89
imp 2839 2842
imp 2843 89
imp 2844 89
imp 2799 2845
imp 2846 89
imp 2847 89
imp 2798 2848
imp 2849 89
= 17 132
imp 2850 2851
imp 2797 2852
imp 2100 1340
= 589 0
imp 2855 1340
imp 1282 2120
all 2857
all 2858
imp 2859 1302
imp 2860 89
imp 2861 89
imp 252 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
= 1048 596
imp 2871 89
imp 2870 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2855 89
= 2147 117
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2878 2883
imp 2145 2884
imp 2885 89
imp 2877 2886
imp 2887 89
imp 2888 89
imp 2856 2889
imp 2890 89
imp 2891 89
imp 2854 2892
imp 2893 89
imp 2855 1405
= 64 596
imp 2896 89
imp 2134 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2878 2152
imp 2145 2903
imp 2904 89
imp 2902 2905
imp 2906 89
imp 2907 89
imp 2895 2908
imp 2909 89
imp 2910 89
imp 2101 2911
imp 2912 89
imp 2913 1600
imp 2894 2914
all 2915
imp 2191 1499
= 596 0
imp 2918 1499
imp 2803 2209
all 2920
all 2921
imp 2922 2823
imp 2923 89
imp 2924 89
imp 252 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
= 1048 767
imp 2934 89
imp 2933 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2918 89
= 2233 117
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2941 2946
imp 2232 2947
imp 2948 89
imp 2940 2949
imp 2950 89
imp 2951 89
imp 2919 2952
imp 2953 89
imp 2954 89
imp 2917 2955
imp 2956 89
imp 2918 1405
= 64 767
imp 2959 89
imp 2223 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2941 2238
imp 2232 2966
imp 2967 89
imp 2965 2968
imp 2969 89
imp 2970 89
imp 2958 2971
imp 2972 89
imp 2973 89
imp 2192 2974
imp 2975 89
= 132 5
imp 2976 2977
imp 2957 2978
all 2979
all 2980
+ 1239 1
= 2982 51
imp 2983 89
all 2984
imp 2985 89
imp 2986 1340
= 767 0
imp 2988 1340
v n15
* 5 2990
s 2991
+ 2992 1
= 2993 278
imp 2994 89
all 2995
imp 2996 89
+ 283 2991
= 132 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 271 3005
imp 1282 3006
all 3007
all 3008
imp 3009 1302
imp 3010 89
imp 3011 89
imp 252 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
= 1048 800
imp 3021 89
imp 3020 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
= 237 1239
imp 3028 89
all 3029
imp 3030 89
imp 2988 89
* 1239 1
= 3033 117
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3032 3038
imp 3031 3039
imp 3040 89
imp 3027 3041
imp 3042 89
imp 3043 89
imp 2989 3044
imp 3045 89
imp 3046 89
imp 2987 3047
imp 3048 89
imp 2986 1405
imp 2988 1405
imp 1001 3006
all 3052
all 3053
imp 3054 1036
imp 3055 89
imp 3056 89
imp 252 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
= 64 800
imp 3066 89
imp 3065 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
= 3033 5
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3032 3077
imp 3031 3078
imp 3079 89
imp 3072 3080
imp 3081 89
imp 3082 89
imp 3051 3083
imp 3084 89
imp 3085 89
imp 3050 3086
imp 3087 89
imp 3088 1600
imp 3049 3089
all 3090
all 3091
all 3092
+ 1501 1
= 3094 51
imp 3095 89
all 3096
imp 3097 89
imp 3098 1340
v n16
* 5 3100
s 3101
+ 3102 1
= 3103 278
imp 3104 89
all 3105
imp 3106 89
+ 283 3101
= 132 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 271 3115
imp 1282 3116
all 3117
all 3118
imp 3119 1302
imp 3120 89
imp 3121 89
imp 252 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 1533
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
= 237 1501
imp 3136 89
all 3137
imp 3138 89
* 1501 1
= 3140 117
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 1543 3145
imp 3139 3146
imp 3147 89
imp 3135 3148
imp 3149 89
imp 3150 89
imp 1500 3151
imp 3152 89
imp 3153 89
imp 3099 3154
imp 3155 89
imp 3098 1405
imp 1001 3116
all 3158
all 3159
imp 3160 1036
imp 3161 89
imp 3162 89
imp 252 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 1578
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 3140 5
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 1543 3181
imp 3139 3182
imp 3183 89
imp 3176 3184
imp 3185 89
imp 3186 89
imp 1562 3187
imp 3188 89
imp 3189 89
imp 3157 3190
imp 3191 89
imp 3192 1600
imp 3156 3193
all 3194
all 3195
all 3196
all 3197
spec 1607 272 1890
spec 3198 132 3199
spec 3093 5 3200
spec 2981 1 3201
spec 2916 117 3202
spec 2853 17 3203
mp 1599 3204 1890
mp 1560 3205 1890
mp 2758 1890 3206
intro 3207
gen 3208
mp 1610 1890 3209
intro 3210
dne 3211
intro 3212
gen 3213
intro 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 1619 2757 3219
intro 3220
imp 1497 89
= 25 132
imp 3223 89
all 3224
imp 3225 89
= 8 272
imp 3227 89
all 3228
imp 3229 89
= 132 1
imp 3230 3231
imp 2557 3232
spec 219 117 1890
spec 3233 5 3234
= 59 589
imp 3236 89
all 3237
imp 3238 89
imp 1531 3239
all 3240
imp 3241 1319
imp 1319 3241
imp 3243 89
imp 3242 3244
imp 1576 1577
all 3246
imp 2774 2135
all 3248
= 59 596
imp 3250 89
all 3251
imp 3252 89
imp 2834 3253
all 3254
= 1334 117
imp 3256 89
all 3257
imp 3258 89
imp 3255 3259
imp 3259 3255
imp 3261 89
imp 3260 3262
imp 3263 89
imp 2077 3264
imp 3249 3265
imp 2146 3266
imp 2071 3267
imp 2134 2896
all 3269
= 174 1501
imp 3271 89
all 3272
imp 3273 89
imp 3274 2120
all 3275
all 3276
s 800
* 3278 5
s 3279
= 742 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 117
= 17 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 89
imp 3277 3294
imp 3295 89
imp 3296 89
imp 252 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
= 59 767
imp 3306 89
all 3307
imp 3308 89
imp 3305 3309
all 3310
= 1493 17
imp 3312 89
all 3313
imp 3314 89
imp 3311 3315
imp 3315 3311
imp 3317 89
imp 3316 3318
imp 3319 89
imp 2152 3320
imp 3270 3321
imp 2878 3322
imp 2145 3323
all 3324
imp 2223 1270
all 3326
= 174 2032
imp 3328 89
all 3329
imp 3330 89
imp 3331 2209
all 3332
all 3333
s 1239
* 3335 5
s 3336
= 742 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 117
= 17 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
imp 3350 89
imp 3334 3351
imp 3352 89
imp 3353 89
imp 252 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 574
all 3363
= 2026 17
imp 3365 89
all 3366
imp 3367 89
imp 3364 3368
imp 3368 3364
imp 3370 89
imp 3369 3371
imp 3372 89
imp 2238 3373
imp 3327 3374
imp 1224 3375
imp 2232 3376
all 3377
all 3378
imp 3065 1270
all 3380
imp 3020 574
all 3382
imp 3383 1319
imp 1319 3383
imp 3385 89
imp 3384 3386
imp 3387 89
imp 3077 3388
imp 3381 3389
imp 1224 3390
imp 3031 3391
all 3392
all 3393
all 3394
spec 1332 272 1890
spec 3395 117 3396
spec 3379 132 3397
spec 3325 5 3398
spec 3268 1 3399
= 2026 5
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
= 7 596
imp 3406 89
all 3407
imp 3408 89
imp 3405 3409
spec 636 272 1890
spec 3410 51 3411
mp 3222 3412 1890
mp 1542 3400 3413
mp 1543 3414 1890
imp 2774 2136
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 2842
imp 3421 89
imp 3422 89
imp 2760 3423
imp 3424 89
imp 3425 89
imp 2759 3426
imp 3427 89
imp 3428 3249
imp 2913 3270
all 3430
imp 2223 1408
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 1224 2238
imp 2232 3437
imp 3438 89
imp 3436 3439
imp 3440 89
imp 3441 89
imp 1407 3442
imp 3443 89
imp 3444 89
imp 2192 3445
imp 3446 89
imp 3447 3327
all 3448
all 3449
spec 1439 272 1890
spec 3450 132 3451
spec 3431 5 3452
spec 3429 1 3453
mp 1599 3454 1890
mp 3247 3415 3455
imp 3428 2841
imp 2913 2904
all 3458
imp 3447 3438
all 3460
all 3461
spec 1444 272 1890
spec 3462 132 3463
spec 3459 5 3464
spec 3457 1 3465
mp 1599 3466 1890
mp 1542 3467 3413
mp 1543 3468 1890
mp 1588 3456 3469
mp 3242 1890 1890
intro 3471
intro 3472
mp 3245 3470 3473
intro 3474
dne 3475
imp 2850 3255
imp 2134 3309
all 3478
imp 2913 3479
all 3480
imp 2223 574
all 3482
imp 3447 3483
all 3484
all 3485
spec 1451 272 1890
spec 3486 132 3487
spec 3481 117 3488
spec 3477 17 3489
mp 1560 3490 1890
mp 3241 3476 3491
mp 1319 3235 3492
imp 1576 3239
all 3494
imp 3495 3226
imp 3226 3495
imp 3497 89
imp 3496 3498
imp 1531 1532
all 3500
imp 2834 2135
all 3502
imp 2774 3253
all 3504
= 118 272
imp 3506 89
all 3507
imp 3508 89
imp 3505 3509
imp 3509 3505
imp 3511 89
imp 3510 3512
imp 3513 89
imp 2077 3514
imp 3503 3515
imp 2146 3516
imp 2071 3517
imp 2870 3309
all 3519
imp 3520 1319
imp 1319 3520
imp 3522 89
imp 3521 3523
imp 3524 89
imp 2152 3525
imp 3270 3526
imp 2878 3527
imp 2145 3528
all 3529
imp 2933 574
all 3531
imp 3532 2553
imp 2553 3532
imp 3534 89
imp 3533 3535
imp 3536 89
imp 2238 3537
imp 3327 3538
imp 1224 3539
imp 2232 3540
all 3541
all 3542
spec 3395 5 3396
spec 3543 132 3544
spec 3530 117 3545
spec 3518 17 3546
mp 1542 3547 3413
mp 1543 3548 1890
imp 2850 3503
spec 3431 117 3452
spec 3550 17 3551
mp 1560 3552 1890
mp 3501 3549 3553
imp 2850 2841
spec 3459 117 3464
spec 3555 17 3556
mp 1560 3557 1890
mp 1542 3558 3413
mp 1543 3559 1890
mp 1549 3554 3560
mp 3496 1890 1890
intro 3562
intro 3563
mp 3499 3561 3564
intro 3565
dne 3566
imp 3428 3505
spec 3481 5 3488
spec 3568 1 3569
mp 1599 3570 1890
mp 3495 3567 3571
mp 3226 3493 3572
mp 1600 1890 3573
intro 3574
imp 1576 1461
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 1471 1588
imp 1542 3581
imp 3582 89
imp 3580 3583
imp 3584 89
imp 3585 89
imp 1459 3586
imp 3587 89
imp 3588 89
imp 1561 3589
imp 3590 89
imp 1458 1223
imp 2774 1461
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 1471 2077
imp 2071 3598
imp 3599 89
imp 3597 3600
imp 3601 89
imp 3602 89
imp 3592 3603
imp 3604 89
imp 3605 89
imp 2759 3606
imp 3607 89
imp 3608 1223
imp 2134 1461
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 1471 2152
imp 2145 3615
imp 3616 89
imp 3614 3617
imp 3618 89
imp 3619 89
imp 1459 3620
imp 3621 89
imp 3622 89
imp 2101 3623
imp 3624 89
imp 3625 1405
all 3626
spec 1486 272 1890
spec 3627 5 3628
spec 3609 1 3629
imp 196 1223
= 1369 5
imp 3632 89
imp 2774 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 197 2786
imp 2071 3639
imp 3640 89
imp 3638 3641
imp 3642 89
imp 3643 89
imp 3631 3644
imp 3645 89
imp 3646 89
imp 2759 3647
imp 3648 89
subst 3649 132 0 1890 1890
mp 3591 3630 3650
subst 1612 5 0 3651 2477
imp 1458 1340
= 1048 0
imp 3654 89
imp 1531 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 1471 1549
imp 1542 3661
imp 3662 89
imp 3660 3663
imp 3664 89
imp 3665 89
imp 3653 3666
imp 3667 89
imp 3668 89
imp 1498 3669
imp 3670 89
imp 1458 1499
imp 2834 1461
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 3600
imp 3678 89
imp 3679 89
imp 3672 3680
imp 3681 89
imp 3682 89
imp 2798 3683
imp 3684 89
imp 3685 1499
spec 3627 117 3628
spec 3686 17 3687
imp 196 1499
= 2685 5
imp 3690 89
imp 2834 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
= 2072 132
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 197 3701
imp 2071 3702
imp 3703 89
imp 3696 3704
imp 3705 89
imp 3706 89
imp 3689 3707
imp 3708 89
imp 3709 89
imp 2798 3710
imp 3711 89
subst 3712 132 0 1890 1890
mp 3671 3688 3713
subst 3231 0 5 3652 3714
mp 1600 1890 3715
intro 3716
mp 1543 3575 3717
intro 3718
dne 3719
mp 1600 1890 3720
intro 3721
imp 3428 2759
imp 2913 2101
all 3724
imp 3447 2192
all 3726
all 3727
spec 1491 272 1890
spec 3728 132 3729
spec 3725 5 3730
spec 3723 1 3731
mp 1599 3732 1890
mp 1497 3733 1890
subst 1612 5 0 3734 2477
imp 2850 2798
spec 3725 117 3730
spec 3736 17 3737
mp 1560 3738 1890
mp 1497 3739 1890
subst 3231 0 5 3735 3740
mp 1600 1890 3741
intro 3742
mp 3222 3722 3743
intro 3744
dne 3745
intro 3746
intro 3747
gen 3748
gen 3749
gen 3750
gen 3751
gen 3752
gen 3753
mp 1608 3221 3754
intro 3755
mp 1404 1890 1890
intro 3757
mp 1425 1890 1890
intro 3759
intro 3760
mp 1427 1890 3761
intro 3762
dne 3763
mp 1425 3758 3764
intro 3765
mp 1413 1890 1890
intro 3767
intro 3768
mp 1427 1890 3769
intro 3770
dne 3771
mp 1413 3766 3772
intro 3773
mp 1428 1890 1890
intro 3775
intro 3776
mp 1430 1890 3777
intro 3778
dne 3779
mp 1428 3774 3780
intro 3781
mp 1407 1890 1890
intro 3783
intro 3784
mp 1430 1890 3785
intro 3786
dne 3787
mp 1407 3782 3788
intro 3789
mp 1431 1890 1890
intro 3791
intro 3792
mp 1433 1890 3793
intro 3794
dne 3795
mp 1431 3790 3796
intro 3797
mp 1406 1890 1890
intro 3799
intro 3800
mp 1433 1890 3801
intro 3802
dne 3803
mp 1406 3798 3804
intro 3805
mp 1434 3806 1890
intro 3807
intro 3808
gen 3809
gen 3810
gen 3811
gen 3812
mp 1492 3756 3813
intro 3814
mp 1458 1890 2579
intro 3816
mp 1474 1890 1890
intro 3818
intro 3819
mp 1476 1890 3820
intro 3821
dne 3822
mp 1474 3817 3823
intro 3824
mp 1466 1890 1890
intro 3826
intro 3827
mp 1476 1890 3828
intro 3829
dne 3830
mp 1466 3825 3831
intro 3832
mp 1477 1890 1890
intro 3834
intro 3835
mp 1479 1890 3836
intro 3837
dne 3838
mp 1477 3833 3839
intro 3840
mp 1459 1890 1890
intro 3842
intro 3843
mp 1479 1890 3844
intro 3845
dne 3846
mp 1459 3841 3847
intro 3848
mp 1480 1890 1890
intro 3850
intro 3851
mp 1482 1890 3852
intro 3853
dne 3854
mp 1480 3849 3855
intro 3856
mp 1457 1890 1890
intro 3858
intro 3859
mp 1482 1890 3860
intro 3861
dne 3862
mp 1457 3857 3863
intro 3864
mp 1483 3865 1890
intro 3866
gen 3867
gen 3868
gen 3869
mp 1487 3815 3870
intro 3871
spec 572 5 1890
imp 1368 1370
imp 1560 3874
imp 2834 2776
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 2789
imp 3881 89
imp 3882 89
imp 2799 3883
imp 3884 89
imp 3885 89
imp 2798 3886
imp 3887 89
imp 1531 1577
imp 3888 3889
all 3890
imp 2100 1223
imp 2855 1223
imp 1170 2120
all 3894
all 3895
imp 3896 1357
imp 3897 89
imp 3898 89
imp 252 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
= 1369 596
imp 3908 89
imp 3907 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
= 2147 17
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 2878 3919
imp 2145 3920
imp 3921 89
imp 3914 3922
imp 3923 89
imp 3924 89
imp 3893 3925
imp 3926 89
imp 3927 89
imp 3892 3928
imp 3929 89
imp 2062 2135
imp 3930 3931
all 3932
all 3933
imp 2191 1223
imp 1170 2209
all 3936
all 3937
imp 3938 1357
imp 3939 89
imp 3940 89
imp 252 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 1371
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
= 2233 17
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 1377 3959
imp 2232 3960
imp 3961 89
imp 3954 3962
imp 3963 89
imp 3964 89
imp 1341 3965
imp 3966 89
imp 3967 89
imp 3935 3968
imp 3969 89
imp 2134 1270
imp 3970 3971
all 3972
all 3973
all 3974
spec 1399 132 1890
spec 3975 117 3976
spec 3934 17 3977
spec 3891 5 3978
spec 3875 1 3979
mp 1393 3980 1890
mp 1214 3981 1890
mp 1270 3873 3982
intro 3983
intro 3984
gen 3985
intro 3986
gen 3987
gen 3988
gen 3989
gen 3990
mp 1452 3872 3991
intro 3992
mp 1417 1890 1890
mp 1224 3994 1890
intro 3995
mp 1425 3996 3764
intro 3997
mp 1413 3998 3772
intro 3999
mp 1428 4000 3780
intro 4001
mp 1407 4002 3788
intro 4003
mp 1431 4004 3796
intro 4005
mp 1406 4006 3804
intro 4007
mp 1434 4008 1890
intro 4009
intro 4010
intro 4011
gen 4012
gen 4013
gen 4014
gen 4015
mp 1445 3993 4016
intro 4017
intro 3982
gen 4019
intro 4020
gen 4021
gen 4022
gen 4023
gen 4024
mp 1440 4018 4025
intro 4026
* 5 17
= 4028 132
imp 1344 1189
imp 4030 89
imp 4031 89
imp 252 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 639 1288
imp 4041 89
all 4042
imp 4043 89
+ 1293 132
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 1520 4053
imp 4054 89
imp 4055 89
imp 252 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 1531 109
imp 4064 4065
= 639 2809
imp 4067 89
all 4068
imp 4069 89
+ 2814 132
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4070 4076
imp 4077 89
imp 4078 89
imp 2806 4079
imp 4080 89
imp 4081 89
imp 252 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 2834 109
imp 4090 4091
all 4092
imp 2123 1072
imp 4094 89
imp 4095 89
imp 252 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 2134 109
imp 4104 4105
all 4106
all 4107
spec 1088 272 1890
spec 4108 117 4109
spec 4093 1 4110
spec 4066 5 4111
mp 1368 4112 1890
mp 4040 4113 1890
subst 1532 1 5 4114 1890
intro 4115
mp 1370 1890 1890
intro 4117
intro 4118
mp 1372 1890 4119
intro 4120
dne 4121
mp 1370 4116 4122
intro 4123
mp 1368 1890 1890
intro 4125
intro 4126
mp 1372 1890 4127
intro 4128
dne 4129
mp 1368 4124 4130
intro 4131
mp 1373 4132 1890
mp 4029 1890 4133
intro 4134
gen 4135
mp 1375 1890 4136
intro 4137
dne 4138
intro 4139
mp 1384 1890 1890
intro 4141
intro 4142
mp 1386 1890 4143
intro 4144
dne 4145
mp 1384 4140 4146
intro 4147
mp 1376 1890 1890
intro 4149
intro 4150
mp 1386 1890 4151
intro 4152
dne 4153
mp 1376 4148 4154
intro 4155
mp 1387 1890 1890
intro 4157
intro 4158
mp 1389 1890 4159
intro 4160
dne 4161
mp 1387 4156 4162
intro 4163
mp 1341 1890 1890
intro 4165
intro 4166
mp 1389 1890 4167
intro 4168
dne 4169
mp 1341 4164 4170
intro 4171
mp 1390 1890 1890
intro 4173
intro 4174
mp 1392 1890 4175
intro 4176
dne 4177
mp 1390 4172 4178
intro 4179
mp 1339 1890 1890
intro 4181
intro 4182
mp 1392 1890 4183
intro 4184
dne 4185
mp 1339 4180 4186
intro 4187
mp 1393 4188 1890
intro 4189
intro 4190
gen 4191
gen 4192
gen 4193
gen 4194
gen 4195
mp 1400 4027 4196
intro 4197
imp 1269 89
all 4199
imp 760 1517
all 4201
all 4202
imp 4203 854
imp 4204 89
imp 4205 89
imp 252 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
spec 912 132 1890
spec 4217 5 4218
imp 2803 1517
all 4220
all 4221
imp 4222 2823
imp 4223 89
imp 4224 89
imp 252 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 760 2048
all 4236
all 4237
imp 4238 854
imp 4239 89
imp 4240 89
imp 252 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
spec 912 272 1890
spec 4252 132 4253
* 17 596
* 4255 1
= 4256 272
imp 4257 89
all 4258
imp 4259 89
= 2072 117
imp 4261 89
all 4262
imp 4263 89
* 17 117
= 4256 4265
imp 4266 89
all 4267
imp 4268 89
* 117 767
* 4270 1
= 4271 153
imp 4272 89
all 4273
imp 4274 89
imp 4275 2151
imp 1224 4276
* 151 1
= 4278 2564
imp 4279 89
all 4280
imp 4281 89
imp 4282 917
imp 1377 4283
all 4284
spec 1233 5 1890
spec 4285 589 4286
spec 4277 17 4287
= 272 1
spec 49 17 1890
subst 3654 0 5 2478 4290
= 1 4265
refl 4028
law 4293
subst 4292 4028 132 1890 4294
subst 4289 4028 0 4291 4295
mp 1499 1890 4296
intro 4297
mp 1994 4288 4298
= 4271 5
imp 4300 89
all 4301
imp 4302 89
subst 4303 132 4028 4295 1890
mp 4269 4299 4304
mp 4264 1890 4305
intro 4306
= 4256 5
imp 4308 89
all 4309
imp 4310 89
= 4271 17
imp 4312 89
all 4313
imp 4314 89
imp 917 4303
imp 4315 4316
* 132 800
* 4318 1
= 4319 17
imp 4320 89
all 4321
imp 4322 89
= 4319 5
imp 4324 89
all 4325
imp 4326 89
imp 917 4327
imp 4323 4328
all 4329
spec 925 927 1890
spec 4330 1 4331
spec 4317 132 4332
= 174 2807
imp 4334 89
all 4335
imp 4336 89
imp 4337 1517
all 4338
all 4339
s 4318
+ 4341 1
s 866
* 4343 5
s 4344
= 4342 4345
imp 4346 89
all 4347
imp 4348 89
* 1 4345
+ 4350 4318
= 17 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4349 4356
imp 4357 89
imp 4358 89
imp 4340 4359
imp 4360 89
imp 4361 89
imp 252 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
= 639 589
imp 4371 89
all 4372
imp 4373 89
= 1789 596
imp 4375 89
all 4376
imp 4377 89
= 174 3278
imp 4379 89
all 4380
imp 4381 89
imp 4382 2048
all 4383
all 4384
* 272 1239
s 4386
+ 4387 1
s 1286
* 4389 5
s 4390
= 4388 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 4386
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
imp 4404 89
imp 4385 4405
imp 4406 89
imp 4407 89
imp 252 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 3274 2048
all 4417
all 4418
imp 4419 3294
imp 4420 89
imp 4421 89
imp 252 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 4303
imp 4416 4431
imp 4378 4432
+ 866 1
= 4434 767
imp 4435 89
all 4436
imp 4437 89
= 174 3335
imp 4439 89
all 4440
imp 4441 89
imp 4442 2120
all 4443
all 4444
s 2807
* 4446 5
s 4447
= 639 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 132
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 4445 4462
imp 4463 89
imp 4464 89
imp 252 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 3331 2120
all 4474
all 4475
imp 4476 3351
imp 4477 89
imp 4478 89
imp 252 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 917
imp 4473 4488
imp 4438 4489
all 4490
+ 1286 1
= 4492 117
imp 4493 89
all 4494
imp 4495 89
s 1501
= 174 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 2209
all 4502
all 4503
s 3278
* 4505 5
s 4506
= 639 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 132
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
imp 4520 89
imp 4504 4521
imp 4522 89
imp 4523 89
imp 252 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 2223 917
imp 4532 4533
imp 4496 4534
all 4535
all 4536
imp 1170 3006
all 4538
all 4539
imp 4540 1189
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
imp 3065 917
imp 4551 4552
imp 137 4553
all 4554
all 4555
all 4556
spec 1221 589 1890
spec 4557 376 4558
spec 4537 272 4559
spec 4491 927 4560
spec 4433 1 4561
= 1493 132
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
spec 3410 117 3411
mp 4567 4568 1890
mp 4374 4562 4569
imp 1170 1517
all 4571
all 4572
imp 4573 1189
imp 4574 89
imp 4575 89
imp 252 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 1282 2048
all 4585
all 4586
imp 4587 1302
imp 4588 89
imp 4589 89
imp 252 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
* 117 1239
s 4599
+ 4600 1
= 4601 4391
imp 4602 89
all 4603
imp 4604 89
+ 4396 4599
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 4385 4614
imp 4615 89
imp 4616 89
imp 252 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4598 4625
imp 760 2120
all 4627
all 4628
imp 4629 854
imp 4630 89
imp 4631 89
imp 252 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 870 2120
all 4641
all 4642
* 117 1501
s 4644
+ 4645 1
= 4646 879
imp 4647 89
all 4648
imp 4649 89
+ 884 4644
= 17 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4650 4656
imp 4657 89
imp 4658 89
imp 4643 4659
imp 4660 89
imp 4661 89
imp 252 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4640 4670
all 4671
spec 907 589 1890
spec 4672 117 4673
spec 4626 5 4674
mp 4584 4675 1890
mp 4370 4570 4676
mp 4233 4677 1890
mp 4311 4333 4678
imp 4430 3239
spec 4680 1 1890
mp 4233 4681 1890
mp 445 4679 4682
mp 4260 4307 4683
intro 4684
imp 4598 1532
spec 4686 5 1890
mp 4584 4687 1890
mp 4029 4685 4688
mp 89 1890 4689
intro 4690
gen 4691
mp 4235 4254 4692
intro 4693
dne 4694
mp 89 1890 4695
intro 4696
gen 4697
mp 4200 4219 4698
intro 4699
dne 4700
intro 4701
dne 4702
intro 4703
mp 1320 1890 4704
imp 4573 1357
imp 4706 89
imp 4707 89
imp 252 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
spec 4252 17 4253
= 70 272
imp 4720 89
all 4721
imp 4722 89
= 1418 17
imp 4724 89
all 4725
imp 4726 89
imp 917 1422
imp 4727 4728
all 4729
spec 925 5 1890
spec 4730 1 4731
spec 923 132 4732
imp 4222 4079
imp 4734 89
imp 4735 89
imp 252 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
= 2026 272
imp 4745 89
all 4746
imp 4747 89
= 1789 3280
imp 4749 89
all 4750
imp 4751 89
+ 3285 272
= 17 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4752 4758
imp 4759 89
imp 4760 89
imp 4419 4761
imp 4762 89
imp 4763 89
imp 252 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4598 921
imp 4772 4773
imp 4748 4774
= 2096 589
imp 4776 89
all 4777
imp 4778 89
= 639 3337
imp 4780 89
all 4781
imp 4782 89
+ 3342 132
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4783 4789
imp 4790 89
imp 4791 89
imp 4476 4792
imp 4793 89
imp 4794 89
imp 252 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 2803 2120
all 4804
all 4805
imp 4806 2823
imp 4807 89
imp 4808 89
imp 252 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 917
imp 4803 4818
imp 4779 4819
all 4820
= 2187 117
imp 4822 89
all 4823
imp 4824 89
= 174 2104
imp 4826 89
all 4827
imp 4828 89
imp 4829 2209
all 4830
all 4831
* 4497 5
s 4833
= 639 4834
imp 4835 89
all 4836
imp 4837 89
* 1 4834
+ 4839 132
= 17 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
imp 4847 89
imp 4832 4848
imp 4849 89
imp 4850 89
imp 252 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 4533
imp 4825 4860
all 4861
all 4862
spec 4557 272 4558
spec 4863 117 4864
spec 4821 5 4865
spec 4775 1 4866
mp 4566 4867 1890
mp 4744 4868 1890
mp 4716 4869 1890
mp 917 4733 4870
spec 443 17 1890
spec 4686 1 1890
mp 4716 4873 1890
mp 1370 4872 4874
intro 4875
mp 445 4871 4876
mp 4723 1890 4877
intro 4878
gen 4879
mp 4718 4719 4880
intro 4881
dne 4882
intro 4883
gen 4884
intro 4885
mp 1321 4705 4886
intro 4887
intro 4888
intro 4889
intro 4890
intro 4891
gen 4892
gen 4893
gen 4894
gen 4895
gen 4896
mp 1333 4198 4897
intro 4898
spec 333 1 1890
= 132 198
imp 4901 89
all 4902
spec 203 117 1890
mp 1377 4904 1890
= 153 17
* 153 198
= 4907 225
* 151 198
* 117 198
= 4909 4910
= 151 117
imp 4911 4912
* 1128 198
= 4914 226
= 1128 5
imp 4915 4916
all 4917
spec 234 153 1890
spec 4918 17 4919
spec 4913 1 4920
= 4278 331
* 151 272
= 4923 1
* 132 117
* 4925 5
* 17 132
* 272 132
* 4928 17
= 4929 1
= 1273 2708
spec 66 132 1890
spec 4931 17 4932
subst 4930 151 4927 4933 1890
* 5 1916
= 1 4929
* 1916 5
* 132 272
* 4938 17
= 4939 1
* 5 132
* 117 4941
* 17 272
* 132 4943
= 4944 1
* 5 117
* 4946 132
* 4927 1
* 17 1418
= 4948 4949
* 153 1
* 117 59
= 4951 4952
all 4953
spec 86 5 1890
spec 4954 117 4955
spec 4950 132 4956
* 153 132
= 4923 2708
= 1418 2685
spec 66 117 1890
spec 4960 5 4961
refl 4958
law 4963
subst 4959 153 4946 4962 4964
= 1 4923
* 132 70
= 4278 4967
* 272 5
* 4969 1
* 272 59
= 4970 4971
all 4972
spec 86 117 1890
spec 4973 5 4974
spec 4968 132 4975
subst 4966 4958 4942 4976 4964
subst 4945 4958 4947 4965 4977
subst 4945 4947 4935 4957 4978
* 117 2564
* 272 17
* 132 4981
= 4982 1418
spec 4931 5 4932
refl 4980
law 4985
subst 4983 2564 4941 4984 4986
* 4938 1
* 132 1273
= 4988 4989
spec 4973 132 4974
spec 4990 5 4991
subst 4940 4980 4942 4987 4992
subst 4940 4942 4935 4979 4993
= 4929 1369
spec 4931 117 4932
refl 4926
law 4997
subst 4995 4925 1916 4996 4998
subst 4930 4937 4935 4994 4999
subst 4936 4926 4935 5000 4998
subst 4924 4947 4935 4957 4965
subst 4924 4935 4926 5001 5002
subst 4924 4926 4927 4934 5003
subst 4922 132 198 1890 5004
mp 4908 4921 5005
mp 4906 1890 5006
intro 5007
gen 5008
mp 4903 4905 5009
intro 5010
dne 5011
mp 914 4900 5012
intro 5013
mp 335 1890 5014
intro 5015
gen 5016
mp 1228 1890 5017
intro 5018
dne 5019
intro 5020
intro 5021
gen 5022
gen 5023
gen 5024
mp 1234 4899 5025
intro 5026
spec 4252 1 4253
= 1418 117
imp 5029 89
all 5030
imp 5031 89
= 1789 1288
imp 5033 89
all 5034
imp 5035 89
+ 1293 272
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
imp 5044 89
imp 1520 5045
imp 5046 89
imp 5047 89
imp 252 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
* 589 117
s 5057
+ 5058 1
= 5059 1288
imp 5060 89
all 5061
imp 5062 89
+ 1293 5057
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
imp 1520 5072
imp 5073 89
imp 5074 89
imp 252 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
* 596 132
s 5084
+ 5085 1
= 5086 2809
imp 5087 89
all 5088
imp 5089 89
+ 2814 5084
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5090 5096
imp 5097 89
imp 5098 89
imp 2806 5099
imp 5100 89
imp 5101 89
imp 252 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
= 2564 1
imp 2834 5111
imp 5110 5112
= 639 3280
imp 5114 89
all 5115
imp 5116 89
+ 3285 132
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 89
imp 3277 5126
imp 5127 89
imp 5128 89
imp 252 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 3305 109
imp 5137 5138
all 5139
imp 2212 1072
imp 5141 89
imp 5142 89
imp 252 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 2223 109
imp 5151 5152
all 5153
all 5154
spec 1088 589 1890
spec 5155 132 5156
spec 5140 331 5157
spec 5113 17 5158
imp 588 2048
all 5160
all 5161
* 376 5
s 5163
= 5086 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 5084
= 17 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
imp 5177 89
imp 5162 5178
imp 5179 89
imp 5180 89
imp 252 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
+ 1501 596
= 174 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 2048
all 5195
all 5196
* 596 117
s 5198
+ 5199 1
+ 800 272
s 5201
* 5202 5
s 5203
= 5200 5204
imp 5205 89
all 5206
imp 5207 89
* 1 5204
+ 5209 5198
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5208 5215
imp 5216 89
imp 5217 89
imp 5197 5218
imp 5219 89
imp 5220 89
imp 252 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 2062 5229
+ 2032 589
= 174 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 2120
all 5236
all 5237
* 767 117
s 5239
+ 5240 1
+ 1239 132
s 5242
* 5243 5
s 5244
= 5241 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 5239
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
imp 5258 89
imp 5238 5259
imp 5260 89
imp 5261 89
imp 252 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 4640 5270
all 5271
= 4434 2809
imp 5273 89
all 5274
imp 5275 89
+ 2814 589
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 89
imp 4222 5285
imp 5286 89
imp 5287 89
imp 252 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 760 2209
all 5297
all 5298
imp 5299 854
imp 5300 89
imp 5301 89
imp 252 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
+ 2104 589
= 174 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 2209
all 5316
all 5317
+ 1501 132
s 5319
* 5320 5
s 5321
= 1130 5322
imp 5323 89
all 5324
imp 5325 89
* 1 5322
+ 5327 1128
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5326 5333
imp 5334 89
imp 5335 89
imp 5318 5336
imp 5337 89
imp 5338 89
imp 252 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5310 5347
all 5348
all 5349
imp 4430 5350
imp 760 3006
all 5352
all 5353
imp 5354 854
imp 5355 89
imp 5356 89
imp 252 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 1124 3006
all 5366
all 5367
imp 5368 1148
imp 5369 89
imp 5370 89
imp 252 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5365 5379
all 5380
all 5381
imp 4640 5382
all 5383
spec 1165 589 1890
spec 5384 272 5385
spec 5351 117 5386
mp 5296 5387 1890
spec 5272 5 5388
spec 5230 1 5389
mp 4214 5390 1890
subst 5189 552 132 1890 5391
mp 5083 5159 5392
mp 5056 5393 1890
= 331 331
= 1418 2564
imp 5396 89
spec 5397 1 1890
refl 331
law 5399
mp 5395 5398 5400
intro 5401
subst 1277 331 17 5394 5402
mp 5032 1890 5403
intro 5404
gen 5405
mp 4216 5028 5406
intro 5407
dne 5408
mp 335 1890 5409
intro 5410
gen 5411
mp 136 1890 5412
intro 5413
dne 5414
intro 5415
intro 5416
intro 5417
gen 5418
gen 5419
gen 5420
gen 5421
gen 5422
mp 1222 5027 5423
intro 5424
+ 767 866
= 174 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 1105
all 5431
all 5432
+ 589 638
s 5434
* 5435 5
s 5436
= 1130 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 1128
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
imp 5450 89
imp 5433 5451
imp 5452 89
imp 5453 89
imp 252 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 2707 5462
all 5463
imp 1161 5464
all 5465
imp 256 1017
all 5467
all 5468
imp 5469 958
imp 5470 89
imp 5471 89
imp 252 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
+ 596 0
= 174 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 1017
all 5486
all 5487
s 4925
+ 5489 1
+ 272 0
s 5491
* 5492 5
s 5493
= 5490 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 4925
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
imp 5507 89
imp 5488 5508
imp 5509 89
imp 5510 89
imp 252 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5480 5519
all 5520
ind 1161
+ 767 0
= 174 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 1105
all 5528
all 5529
+ 589 0
s 5531
* 5532 5
s 5533
= 742 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 117
= 17 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5547 89
imp 5530 5548
imp 5549 89
imp 5550 89
imp 252 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
= 1 69
= 70 17
imp 256 1105
all 5562
all 5563
imp 5564 958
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
imp 5575 970
spec 972 117 1890
spec 5576 1 5577
mp 5480 5578 1890
subst 2394 1 51 5579 2396
spec 53 5 1890
subst 5561 51 1 5580 5581
refl 59
law 5583
subst 5560 59 5 5582 5584
imp 588 1105
all 5586
all 5587
= 1789 5164
imp 5589 89
all 5590
imp 5591 89
+ 5169 272
= 17 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5592 5598
imp 5599 89
imp 5600 89
imp 5588 5601
imp 5602 89
imp 5603 89
imp 252 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
+ 17 0
+ 117 0
= 1 5614
add0 17
law 5616
refl 5613
law 5618
subst 5615 5613 17 5617 5619
subst 5612 17 5613 5620 1890
subst 5559 5 59 5585 5621
intro 5622
gen 5623
mp 5521 5522 5624
imp 2653 1255
all 5626
all 5627
imp 5628 2673
imp 5629 89
imp 5630 89
imp 252 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
* 1 589
= 5 5640
imp 5641 89
imp 4716 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5639 5647
imp 870 1517
all 5649
all 5650
imp 5651 986
imp 5652 89
imp 5653 89
imp 252 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
* 1 596
= 5 5663
imp 5664 89
imp 2062 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5662 5670
all 5671
spec 1058 132 1890
spec 5672 5 5673
spec 5648 1 5674
mp 2707 5675 1890
+ 800 1286
= 174 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 1255
all 5682
all 5683
* 589 132
s 5685
+ 5686 1
+ 596 640
s 5688
* 5689 5
s 5690
= 5687 5691
imp 5692 89
all 5693
imp 5694 89
* 1 5691
+ 5696 5685
= 17 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5695 5702
imp 5703 89
imp 5704 89
imp 5684 5705
imp 5706 89
imp 5707 89
imp 252 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
+ 1239 2807
= 174 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 1517
all 5722
all 5723
s 5426
* 5725 5
s 5726
= 742 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 117
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
imp 5740 89
imp 5724 5741
imp 5742 89
imp 5743 89
imp 252 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
* 331 272
* 2564 589
= 5754 1
* 117 2708
* 132 927
= 5757 1418
subst 1612 5 2708 1890 2477
refl 5756
law 5760
subst 5758 2708 5 5759 5761
* 1 874
= 1 5757
= 5757 1
* 1048 272
* 4941 1
* 5 1418
= 5767 5768
spec 86 1 1890
spec 85 117 5770
spec 5769 272 5771
= 5754 5640
spec 4960 1 4961
refl 5753
law 5775
subst 5773 331 1048 5774 5776
= 1 5754
* 2564 1
* 132 59
= 5779 5780
spec 4973 1 4974
spec 5781 272 5782
subst 5778 5753 5756 5783 5776
subst 5765 5753 5766 5777 5784
subst 5765 5766 5763 5772 5785
subst 5764 5756 5763 5786 5761
subst 5755 5766 5763 5772 5777
subst 5755 5763 5756 5787 5788
subst 5755 5756 153 5762 5789
imp 588 1517
all 5791
all 5792
* 5084 800
s 5794
+ 5795 1
= 5796 5164
imp 5797 89
all 5798
imp 5799 89
+ 5169 5794
= 17 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5800 5806
imp 5807 89
imp 5808 89
imp 5793 5809
imp 5810 89
imp 5811 89
imp 252 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
s 138
+ 132 173
+ 272 117
s 5823
= 5824 1
+ 17 132
+ 51 5826
+ 272 376
= 1 5828
= 5828 1
+ 51 17
+ 132 5831
+ 51 117
+ 272 5833
= 5834 1
+ 51 138
+ 51 5823
= 5837 309
+ 1 272
= 1334 5839
spec 15 132 1890
spec 5840 17 5841
refl 5836
law 5843
subst 5838 138 5826 5842 5844
+ 272 309
+ 51 1334
= 5846 5847
+ 589 8
+ 5 1493
= 5849 5850
all 5851
spec 34 132 1890
spec 5852 51 5853
spec 5848 17 5854
subst 5835 5836 5827 5845 5855
= 5828 1334
= 376 1
+ 17 51
+ 1 117
= 118 5860
spec 15 17 1890
spec 5861 51 5862
+ 117 51
= 1 5864
= 5864 1
s 5613
s 5614
= 5868 198
refl 5867
law 5870
subst 5869 5613 17 5617 5871
addS 17 0
law 5873
subst 5866 5867 173 5872 5874
refl 5859
law 5876
subst 5865 5859 173 5875 5877
subst 5858 5859 5831 5863 5878
refl 5822
law 5880
subst 5857 173 5831 5879 5881
subst 5830 5832 5827 5856 5882
subst 5829 5822 5827 5883 5881
+ 5826 51
+ 117 272
+ 5886 51
= 5887 1
+ 51 132
+ 17 5889
+ 117 309
+ 51 118
= 5891 5892
+ 132 8
+ 5 133
= 5894 5895
all 5896
spec 34 17 1890
spec 5897 51 5898
spec 5893 132 5899
+ 132 51
+ 17 5901
+ 272 51
+ 117 5903
= 5904 118
spec 5840 51 5841
refl 5902
law 5907
subst 5905 5901 5889 5906 5908
+ 5886 1
+ 117 1334
= 5910 5911
+ 132 5
+ 5913 1
= 5914 5894
all 5915
spec 23 17 1890
spec 5916 132 5917
spec 5912 51 5918
subst 5888 5902 5890 5909 5919
subst 5888 5890 5827 5900 5920
s 5826
= 1 5887
+ 5826 0
s 5924
+ 5886 0
s 5926
= 5927 198
add0 5826
law 5929
refl 5925
law 5931
subst 5928 5924 5826 5930 5932
addS 5826 0
law 5934
subst 5888 5925 5922 5933 5935
refl 5885
law 5937
subst 5923 5885 5922 5936 5938
= 5824 198
refl 5821
law 5941
subst 5940 138 5826 5842 5942
subst 5825 5922 5885 5939 5943
subst 5825 5885 5827 5921 5944
subst 5825 5827 5822 5884 5945
+ 800 596
= 174 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 1255
all 5952
all 5953
+ 596 272
s 5955
* 5956 5
s 5957
= 5059 5958
imp 5959 89
all 5960
imp 5961 89
* 1 5958
+ 5963 5057
= 17 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5962 5969
imp 5970 89
imp 5971 89
imp 5954 5972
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
+ 1239 767
= 174 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 1517
all 5989
all 5990
s 1120
* 5992 5
s 5993
= 742 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 117
= 17 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
imp 6007 89
imp 5991 6008
imp 6009 89
imp 6010 89
imp 252 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
s 5984
= 174 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 1517
all 6025
all 6026
* 117 800
s 6028
+ 6029 1
s 5992
* 6031 5
s 6032
= 6030 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 6028
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
imp 6046 89
imp 6027 6047
imp 6048 89
imp 6049 89
imp 252 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6019 6058
imp 870 2048
all 6060
all 6061
= 4601 879
imp 6063 89
all 6064
imp 6065 89
+ 884 4599
= 17 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6074 89
imp 6062 6075
imp 6076 89
imp 6077 89
imp 252 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 4249 6086
all 6087
spec 907 272 1890
spec 6088 138 6089
spec 6059 331 6090
= 5200 5994
imp 6092 89
all 6093
imp 6094 89
+ 5999 5198
= 17 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 6103 89
imp 5991 6104
imp 6105 89
imp 6106 89
imp 252 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 4716 6115
spec 6116 1 1890
mp 1269 6117 1890
mp 5983 6091 6118
subst 5820 5821 5822 5946 6119
subst 5752 5753 153 5790 6120
intro 6121
mp 2709 1890 1890
intro 6123
intro 6124
mp 2711 1890 6125
intro 6126
dne 6127
mp 2709 6122 6128
intro 6129
mp 1269 1890 1890
intro 6131
intro 6132
mp 2711 1890 6133
intro 6134
dne 6135
mp 1269 6130 6136
intro 6137
mp 2712 6138 1890
mp 5716 1890 6139
intro 6140
gen 6141
mp 2714 5676 6142
intro 6143
dne 6144
intro 6145
gen 6146
intro 6147
gen 6148
mp 5466 5625 6149
intro 6150
gen 6151
gen 6152
gen 6153
mp 1166 5425 6154
intro 6155
= 639 2659
imp 6157 89
all 6158
imp 6159 89
+ 2664 132
= 17 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6160 6166
imp 6167 89
imp 6168 89
imp 2656 6169
imp 6170 89
imp 6171 89
imp 252 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 2684 109
imp 6180 6181
all 6182
all 6183
imp 1087 6184
all 6185
= 639 239
imp 6187 89
all 6188
imp 6189 89
+ 244 132
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6198 89
imp 2628 6199
imp 6200 89
imp 6201 89
imp 252 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 2639 109
imp 6210 6211
all 6212
all 6213
ind 1087
imp 5480 970
spec 972 17 1890
spec 6216 1 6217
mp 2639 6218 1890
subst 2394 1 51 6219 2396
spec 6216 5 6217
mp 6210 6221 1890
subst 2457 51 1 6220 6222
intro 6223
intro 6224
gen 6225
gen 6226
mp 6214 6215 6227
= 17 2685
imp 6229 89
imp 1986 6230
imp 6231 89
imp 6232 89
all 6233
imp 4337 1105
all 6235
all 6236
= 742 4345
imp 6238 89
all 6239
imp 6240 89
+ 4350 117
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6241 6247
imp 6248 89
imp 6249 89
imp 6237 6250
imp 6251 89
imp 6252 89
imp 252 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 1313 2710
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6261 6266
imp 870 1255
all 6268
all 6269
imp 6270 986
imp 6271 89
imp 6272 89
imp 252 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 1576 5642
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6281 6286
all 6287
spec 1058 117 1890
spec 6288 17 6289
spec 6267 5 6290
mp 6180 6291 1890
= 17 2708
imp 6293 89
imp 1313 6294
imp 6295 89
imp 6296 89
all 6297
= 639 4345
imp 6299 89
all 6300
imp 6301 89
+ 4350 132
= 17 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
imp 6310 89
imp 6237 6311
imp 6312 89
imp 6313 89
imp 252 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 4382 1255
all 6323
all 6324
= 742 4391
imp 6326 89
all 6327
imp 6328 89
+ 4396 117
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 89
imp 6325 6338
imp 6339 89
imp 6340 89
imp 252 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 4233 5642
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6349 6354
spec 5672 117 5673
spec 6355 5 6356
mp 6322 6357 1890
= 117 17
* 17 589
= 6360 1
mp 6293 1890 1890
intro 6362
intro 6363
mp 6295 1890 6364
intro 6365
dne 6366
subst 1972 17 2708 6367 2425
= 6360 5640
imp 1285 4053
imp 6370 89
imp 6371 89
imp 252 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
= 1789 2809
imp 6381 89
all 6382
imp 6383 89
+ 2814 272
= 17 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 6392 89
imp 4222 6393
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
imp 4233 2457
imp 6404 6405
imp 4419 5126
imp 6407 89
imp 6408 89
imp 252 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 4430 109
imp 6417 6418
all 6419
spec 6420 5 1890
spec 6406 1 6421
= 117 273
imp 6423 89
imp 6380 6424
mp 6380 1890 1890
intro 6426
intro 6427
mp 6425 1890 6428
intro 6429
dne 6430
mp 6380 6422 6431
mp 1313 1890 1890
intro 6433
intro 6434
mp 6295 1890 6435
intro 6436
dne 6437
mp 1313 6432 6438
refl 273
law 6440
subst 6369 5 1 6439 6441
subst 6361 2708 17 6368 6442
mp 6423 1890 1890
intro 6444
intro 6445
mp 6425 1890 6446
intro 6447
dne 6448
subst 3231 273 17 6443 6449
mp 6359 1890 6450
intro 6451
gen 6452
mp 6298 6358 6453
intro 6454
dne 6455
mp 37 1890 6456
intro 6457
gen 6458
mp 6234 6292 6459
intro 6460
dne 6461
intro 6462
intro 6463
gen 6464
gen 6465
intro 6466
gen 6467
mp 6186 6228 6468
gen 6469
mp 1089 6156 6470
intro 6471
imp 6234 89
= 117 2708
imp 6474 89
imp 1313 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
* 640 17
s 6481
= 7 6482
imp 6483 89
all 6484
imp 6485 89
* 1 6482
+ 6487 5
= 117 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6486 6493
imp 6494 89
imp 6495 89
all 6496
= 272 264
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 262 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
all 6507
spec 413 5 1890
spec 6508 1 6509
spec 411 117 6510
= 132 5640
imp 6512 89
imp 4233 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
spec 6516 1 1890
= 132 245
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 243 6524
imp 6525 89
= 589 264
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 262 6531
imp 6532 89
= 589 1097
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 1096 6538
imp 6539 89
imp 6533 6540
imp 1170 6541
all 6542
all 6543
= 174 1175
imp 6545 89
all 6546
imp 6547 89
+ 1180 17
= 132 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6548 6554
imp 6555 89
imp 6556 89
imp 6544 6557
imp 6558 89
imp 6559 89
imp 6526 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
spec 1311 17 1890
* 51 17
s 6567
= 237 6568
imp 6569 89
all 6570
imp 6571 89
* 1 6568
+ 6573 51
= 117 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 6572 6579
imp 6580 89
* 276 132
s 6582
= 1004 6583
imp 6584 89
all 6585
imp 6586 89
* 1 6583
+ 6588 1002
= 272 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
imp 824 6596
imp 1001 6597
all 6598
all 6599
imp 6600 6496
imp 6601 89
imp 6602 89
imp 6581 6603
imp 6604 89
spec 6563 5 1890
mp 6581 1890 1890
= 742 2807
imp 6608 89
all 6609
imp 6610 89
= 7 461
imp 6612 89
all 6613
imp 6614 89
* 1 461
+ 6616 5
= 589 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
s 376
* 6625 272
s 6626
= 1092 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 1090
= 589 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
imp 6624 6640
imp 6611 6641
* 276 589
s 6643
= 1242 6644
imp 6645 89
all 6646
imp 6647 89
* 1 6644
+ 6649 1240
= 596 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6648 6655
imp 6656 89
imp 605 6657
imp 4382 6658
all 6659
spec 6660 5 1890
spec 6642 1 6661
= 2026 1286
imp 6663 89
all 6664
imp 6665 89
= 742 767
imp 6667 89
all 6668
imp 6669 89
= 2096 5
imp 6671 89
all 6672
imp 6673 89
= 742 5
imp 6675 89
all 6676
imp 6677 89
imp 6674 6678
imp 6670 6679
= 639 17
imp 6681 89
all 6682
imp 6683 89
= 639 5
imp 6685 89
all 6686
imp 6687 89
imp 113 6688
imp 6684 6689
all 6690
spec 130 6 1890
spec 6691 589 6692
spec 6680 866 6693
mp 1001 6694 1890
spec 107 589 1890
mp 6666 6695 6696
mp 2653 6662 6697
mp 824 6698 1890
intro 6699
intro 6700
gen 6701
gen 6702
mp 6600 1890 6703
mp 6495 6704 1890
intro 6705
mp 6602 6607 6706
intro 6707
mp 6605 6606 6708
intro 6709
mp 6565 6566 6710
intro 6711
mp 1313 1890 6712
* 2657 17
s 6714
= 929 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 927
= 117 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
= 639 6715
imp 6729 89
all 6730
imp 6731 89
+ 6720 132
= 117 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6732 6738
imp 6739 89
* 4343 117
s 6741
= 1789 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 272
= 132 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
= 7 6742
imp 6756 89
all 6757
imp 6758 89
+ 6747 5
= 132 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6759 6765
imp 6766 89
imp 6767 3231
imp 6755 6768
* 4389 132
s 6770
= 174 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 17
= 272 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
= 7 6771
imp 6785 89
all 6786
imp 6787 89
+ 6776 5
= 272 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6788 6794
imp 6795 89
imp 6796 109
imp 6784 6797
all 6798
= 174 461
imp 6800 89
all 6801
imp 6802 89
+ 6616 17
= 589 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6803 6809
imp 6810 89
imp 6624 109
imp 6811 6812
all 6813
all 6814
= 596 539
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 537 6820
imp 6821 89
= 596 694
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 693 6827
imp 6828 89
imp 6829 109
imp 6822 6830
all 6831
all 6832
all 6833
spec 707 17 1890
spec 6834 5 6835
spec 6815 638 6836
spec 6799 117 6837
spec 6769 2708 6838
mp 6740 6839 1890
= 1789 640
imp 6841 89
all 6842
imp 6843 89
= 4434 866
imp 6845 89
all 6846
imp 6847 89
* 866 117
s 6849
= 7 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 5
= 132 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
= 837 6742
imp 6864 89
all 6865
imp 6866 89
+ 6747 835
= 132 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6867 6873
imp 6874 89
imp 6863 6875
imp 6848 6876
imp 2653 6597
all 6878
spec 6879 132 1890
spec 6877 1 6880
spec 97 638 1890
mp 6844 6881 6882
mp 6495 6883 1890
mp 6728 6840 6884
mp 6474 6713 6885
intro 6886
mp 6477 6519 6887
intro 6888
mp 6518 1890 6889
intro 6890
gen 6891
mp 6497 6511 6892
intro 6893
dne 6894
intro 6895
mp 985 1890 1890
intro 6897
intro 6898
mp 987 1890 6899
intro 6900
dne 6901
mp 985 6896 6902
intro 6903
mp 873 1890 1890
intro 6905
intro 6906
mp 987 1890 6907
intro 6908
dne 6909
mp 873 6904 6910
intro 6911
mp 988 1890 1890
intro 6913
intro 6914
mp 990 1890 6915
intro 6916
dne 6917
mp 988 6912 6918
intro 6919
mp 252 1890 1890
intro 6921
intro 6922
mp 990 1890 6923
intro 6924
dne 6925
mp 252 6920 6926
intro 6927
mp 991 6928 1890
mp 6480 1890 6929
intro 6930
gen 6931
mp 993 1890 6932
intro 6933
dne 6934
mp 6473 1890 6935
intro 6936
gen 6937
mp 996 1890 6938
intro 6939
dne 6940
intro 6941
gen 6942
gen 6943
gen 6944
mp 1059 6472 6945
intro 6946
= 5 51
= 639 6568
imp 6949 89
all 6950
imp 6951 89
+ 6573 132
= 117 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6952 6958
imp 6959 89
= 7 6568
imp 6961 89
all 6962
imp 6963 89
+ 6573 5
= 117 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
= 117 1
imp 6972 6973
imp 6960 6974
* 51 117
s 6976
= 174 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 17
= 132 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
= 7 6977
imp 6991 89
all 6992
imp 6993 89
+ 6982 5
= 132 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 109
imp 6990 7003
all 7004
= 589 539
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 537 7010
imp 7011 89
= 589 694
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 693 7017
imp 7018 89
imp 7019 109
imp 7012 7020
all 7021
all 7022
all 7023
spec 707 5 1890
spec 7024 1 7025
spec 705 0 7026
spec 7005 17 7027
spec 6975 51 7028
mp 957 7029 1890
mp 252 7030 1890
intro 7031
mp 957 1890 1890
intro 7033
intro 7034
mp 959 1890 7035
intro 7036
dne 7037
mp 957 7032 7038
intro 7039
mp 945 1890 1890
intro 7041
intro 7042
mp 959 1890 7043
intro 7044
dne 7045
mp 945 7040 7046
intro 7047
mp 960 1890 1890
intro 7049
intro 7050
mp 962 1890 7051
intro 7052
dne 7053
mp 960 7048 7054
intro 7055
mp 962 1890 6923
intro 7057
dne 7058
mp 252 7056 7059
intro 7060
mp 963 7061 1890
mp 2416 1890 7062
intro 7063
gen 7064
mp 965 1890 7065
intro 7066
dne 7067
mp 6948 1890 7068
intro 7069
gen 7070
mp 968 1890 7071
intro 7072
dne 7073
intro 7074
gen 7075
gen 7076
mp 973 6947 7077
intro 7078
= 1273 117
imp 7080 89
all 7081
imp 7082 89
= 5780 17
spec 7081 59 1890
* 272 69
= 7086 1
* 4981 5
= 7088 1
= 7088 64
refl 5779
law 7091
subst 7090 2564 117 1890 7092
subst 7089 331 17 1890 7093
= 1 7088
* 4981 1
* 272 70
= 7096 7097
* 589 5
* 7099 1
* 589 59
= 7100 7101
all 7102
spec 86 132 1890
spec 7103 5 7104
spec 7098 1 7105
subst 7095 5779 5780 7106 7092
subst 7087 5779 17 7094 7107
mp 7084 7085 7108
intro 7109
mp 7083 1890 7110
intro 7111
gen 7112
mp 334 1890 7113
intro 7114
dne 7115
mp 4727 1890 7116
intro 7117
gen 7118
mp 334 1890 7119
intro 7120
dne 7121
intro 7122
intro 7123
gen 7124
gen 7125
gen 7126
mp 926 7079 7127
intro 7128
imp 997 89
all 7130
imp 7131 89
imp 911 7132
all 7133
imp 969 89
all 7135
imp 7136 89
ind 911
spec 7135 51 1890
mp 307 7139 1947
intro 7140
mp 7137 7138 7141
imp 2684 89
all 7143
imp 7144 89
spec 7143 1369 1890
* 117 589
s 7147
+ 7148 1
= 7149 2659
imp 7150 89
all 7151
imp 7152 89
+ 2664 7147
= 17 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7153 7159
imp 7160 89
imp 7161 89
imp 2656 7162
imp 7163 89
imp 7164 89
imp 252 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 1047 7173
* 117 596
s 7175
+ 7176 1
= 7177 879
imp 7178 89
all 7179
imp 7180 89
+ 884 7175
= 17 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7181 7187
imp 7188 89
imp 7189 89
imp 2696 7190
imp 7191 89
imp 7192 89
imp 252 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 1119 7201
all 7202
spec 907 17 1890
spec 7203 5 7204
spec 7174 1 7205
mp 865 7206 1890
mp 904 7146 7207
intro 7208
mp 7145 1890 7209
intro 7210
gen 7211
mp 910 1890 7212
intro 7213
dne 7214
intro 7215
gen 7216
mp 7134 7142 7217
gen 7218
mp 913 7129 7219
intro 7220
* 132 589
s 7222
+ 7223 1
= 7224 2659
imp 7225 89
all 7226
imp 7227 89
+ 2664 7222
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
imp 2656 7237
imp 7238 89
imp 7239 89
imp 252 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
* 272 596
s 7249
+ 7250 1
= 7251 4345
imp 7252 89
all 7253
imp 7254 89
+ 4350 7249
= 17 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7255 7261
imp 7262 89
imp 7263 89
imp 6237 7264
imp 7265 89
imp 7266 89
imp 252 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
= 7 458
imp 7276 89
all 7277
imp 7278 89
* 1 458
+ 7280 5
= 589 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7279 7286
imp 7287 89
imp 7288 271
imp 4337 7289
all 7290
all 7291
imp 7292 89
imp 7263 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 605 271
imp 4382 7301
all 7302
all 7303
imp 7304 89
imp 6337 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
= 800 769
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 766 7318
imp 7319 89
imp 7320 271
imp 760 7321
all 7322
all 7323
imp 7324 89
imp 756 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
all 7333
all 7334
spec 792 5 1890
spec 7335 1 7336
spec 790 376 7337
spec 7313 4927 7338
* 589 767
s 7340
+ 7341 1
= 7342 4391
imp 7343 89
all 7344
imp 7345 89
+ 4396 7340
= 17 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7346 7352
imp 7353 89
imp 7354 89
imp 6325 7355
imp 7356 89
imp 7357 89
imp 252 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 4442 1517
all 7367
all 7368
* 596 800
s 7370
+ 7371 1
= 7372 4448
imp 7373 89
all 7374
imp 7375 89
+ 4453 7370
= 17 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 7384 89
imp 7369 7385
imp 7386 89
imp 7387 89
imp 252 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
= 117 245
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 243 7401
imp 7402 89
= 272 1247
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 1246 7408
imp 7409 89
imp 6504 7410
imp 4382 7411
all 7412
all 7413
= 117 7347
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7346 7419
imp 7420 89
imp 7421 89
imp 7414 7422
imp 7423 89
imp 7424 89
imp 7403 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
spec 7394 5 1890
spec 7428 1 1890
= 237 6977
imp 7433 89
all 7434
imp 7435 89
+ 6982 51
= 132 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
= 309 866
imp 7445 89
all 7446
imp 7447 89
= 309 1286
imp 7449 89
all 7450
imp 7451 89
* 51 132
s 7453
= 7 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 5
= 272 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
imp 7467 6972
imp 7452 7468
spec 7291 0 1890
spec 7469 51 7470
spec 313 272 1890
mp 7448 7471 7472
mp 7444 7473 1890
mp 252 1890 7474
= 5 596
imp 7476 89
* 276 272
s 7478
= 1092 7479
imp 7480 89
all 7481
imp 7482 89
* 1 7479
+ 7484 1090
= 589 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7483 7490
imp 7491 89
+ 276 1
= 7493 2807
imp 7494 89
all 7495
imp 7496 89
+ 6625 1
= 7498 3278
imp 7499 89
all 7500
imp 7501 89
* 6625 589
s 7503
= 7 7504
imp 7505 89
all 7506
imp 7507 89
* 1 7504
+ 7509 5
= 596 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7508 7515
imp 7516 89
* 6625 132
s 7518
= 7 7519
imp 7520 89
all 7521
imp 7522 89
* 1 7519
+ 7524 5
= 272 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7523 7530
imp 7531 89
imp 7517 7532
imp 7502 7533
* 1 767
imp 776 7288
imp 4442 7536
all 7537
spec 7538 6 1890
spec 7534 7535 7539
= 7498 6
imp 7541 89
all 7542
imp 7543 89
imp 6678 7544
spec 180 6 1890
spec 7545 596 7546
mp 1170 7547 1890
mp 7497 7540 7548
= 742 800
imp 7550 89
all 7551
imp 7552 89
* 376 589
s 7554
= 7 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 5
= 596 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
= 1242 7504
imp 7569 89
all 7570
imp 7571 89
+ 7509 1240
= 596 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
imp 7568 7580
imp 7553 7581
* 276 596
s 7583
= 1504 7584
imp 7585 89
all 7586
imp 7587 89
* 1 7584
+ 7589 1502
= 767 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 7588 7595
imp 7596 89
imp 776 7597
imp 2803 7598
all 7599
spec 7600 5 1890
spec 7582 1 7601
mp 1170 7602 1890
all 7538
imp 4501 810
all 7605
all 7606
= 742 3278
imp 7608 89
all 7609
imp 7610 89
imp 701 7568
imp 7611 7612
imp 7607 7613
s 2032
= 174 7615
imp 7616 89
all 7617
imp 7618 89
* 173 800
s 7620
= 7 7621
imp 7622 89
all 7623
imp 7624 89
* 1 7621
+ 7626 5
= 1239 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
imp 7634 776
imp 7619 7635
all 7636
all 7637
imp 7288 776
imp 4442 7639
imp 7638 7640
all 7641
* 173 1239
s 7643
= 7 7644
imp 7645 89
all 7646
imp 7647 89
* 1 7644
+ 7649 5
= 1501 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7648 7655
imp 7656 89
imp 7657 809
imp 588 7658
all 7659
all 7660
imp 605 809
imp 817 7662
imp 7661 7663
all 7664
all 7665
* 173 1501
s 7667
= 7 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 5
= 2032 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
= 1239 598
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 595 7686
imp 7687 89
imp 7681 7688
imp 588 7689
all 7690
all 7691
= 767 720
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 718 7697
imp 7698 89
imp 7699 7634
imp 817 7700
imp 7692 7701
all 7702
all 7703
all 7704
* 173 2032
s 7706
= 7 7707
imp 7708 89
all 7709
imp 7710 89
* 1 7707
+ 7712 5
= 2104 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7711 7718
imp 7719 89
imp 7720 605
imp 588 7721
all 7722
all 7723
imp 824 7657
imp 817 7725
imp 7724 7726
all 7727
all 7728
all 7729
all 7730
= 2193 802
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 799 7736
imp 7737 89
imp 7738 605
imp 588 7739
all 7740
all 7741
= 2032 598
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 595 7747
imp 7748 89
imp 824 7749
imp 817 7750
imp 7742 7751
all 7752
all 7753
all 7754
all 7755
all 7756
spec 833 272 1890
spec 7757 132 7758
spec 7731 117 7759
spec 7705 17 7760
spec 7666 1286 7761
spec 7642 5 7762
spec 7614 1 7763
mp 7604 7764 1890
mp 4337 7765 1890
mp 271 7766 1890
mp 7288 7603 7767
mp 7492 7549 7768
intro 7769
= 25 767
imp 7771 89
all 7772
imp 7773 89
imp 2457 89
imp 7775 6678
imp 126 7776
spec 215 5 1890
spec 7777 596 7778
= 742 6
imp 7780 89
all 7781
imp 7782 89
imp 7783 126
spec 345 5 1890
spec 7784 596 7785
mp 4337 7786 1890
mp 7774 7779 7787
mp 7477 7788 1890
mp 1170 7770 7789
mp 1104 1890 7790
intro 7791
* 17 1239
s 7793
+ 7794 1
s 6
* 7796 132
s 7797
= 7795 7798
imp 7799 89
all 7800
imp 7801 89
* 1 7798
+ 7803 7793
= 272 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
subst 1612 5 596 1890 2477
* 4505 132
s 7813
= 1242 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 1240
= 272 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
* 2807 117
s 7828
= 7 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 5
= 132 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
= 4492 7829
imp 7843 89
all 7844
imp 7845 89
+ 7834 596
= 132 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7846 7852
imp 7853 89
+ 2807 1
* 3278 132
s 7856
= 7855 7857
imp 7858 89
all 7859
imp 7860 89
* 1 7857
+ 7862 767
= 272 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7861 7868
imp 7869 89
= 7 7857
imp 7871 89
all 7872
imp 7873 89
+ 7862 5
= 272 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7874 7880
imp 7881 89
= 596 1
imp 7882 7883
imp 7870 7884
* 3335 272
s 7886
= 174 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 17
= 589 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
= 7 7887
imp 7901 89
all 7902
imp 7903 89
+ 7892 5
= 589 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
imp 7912 109
imp 7900 7913
all 7914
= 174 7555
imp 7916 89
all 7917
imp 7918 89
+ 7560 17
= 596 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
imp 7568 109
imp 7927 7928
all 7929
all 7930
= 767 539
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 537 7936
imp 7937 89
= 767 694
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 693 7943
imp 7944 89
imp 7945 109
imp 7938 7946
all 7947
all 7948
all 7949
spec 707 117 1890
spec 7950 17 7951
spec 7931 596 7952
spec 7915 589 7953
spec 7885 1 7954
* 2807 272
s 7956
= 4492 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 596
= 589 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
= 7855 2807
imp 7971 89
all 7972
imp 7973 89
+ 3278 1
= 7975 3278
imp 7976 89
all 7977
imp 7978 89
* 3278 589
s 7980
= 7 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 5
= 596 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
imp 7994 7882
imp 7979 7995
spec 7538 596 1890
spec 7996 589 7997
spec 97 1286 1890
mp 7974 7998 7999
mp 7970 8000 1890
mp 7854 7955 8001
= 174 502
imp 8003 89
all 8004
imp 8005 89
* 1 502
+ 8007 17
= 272 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8006 8013
imp 8014 89
subst 8015 5 596 1890 1890
mp 7842 8002 8016
subst 7827 589 1 8017 1890
subst 7811 596 5 7812 8018
mp 1104 1890 8019
intro 8020
mp 7477 7792 8021
intro 8022
dne 8023
intro 8024
intro 8025
gen 8026
gen 8027
mp 6237 1890 8028
mp 7263 8029 1890
intro 8030
mp 7266 7475 8031
intro 8032
mp 7269 7432 8033
intro 8034
mp 7430 7431 8035
intro 8036
intro 8037
mp 7292 1890 1890
intro 8039
intro 8040
mp 7294 1890 8041
intro 8042
dne 8043
mp 7292 8038 8044
intro 8045
mp 7263 1890 1890
intro 8047
intro 8048
mp 7294 1890 8049
intro 8050
dne 8051
mp 7263 8046 8052
intro 8053
mp 7295 8054 1890
mp 7396 1890 8055
intro 8056
gen 8057
mp 7297 1890 8058
intro 8059
dne 8060
mp 7366 1890 8061
intro 8062
gen 8063
mp 7300 7339 8064
intro 8065
dne 8066
intro 8067
mp 756 1890 1890
intro 8069
intro 8070
mp 855 1890 8071
intro 8072
dne 8073
mp 756 8068 8074
intro 8075
mp 853 1890 1890
intro 8077
intro 8078
mp 855 1890 8079
intro 8080
dne 8081
mp 853 8076 8082
intro 8083
mp 856 1890 1890
intro 8085
intro 8086
mp 858 1890 8087
intro 8088
dne 8089
mp 856 8084 8090
intro 8091
mp 858 1890 6923
intro 8093
dne 8094
mp 252 8092 8095
intro 8096
mp 859 8097 1890
mp 7275 1890 8098
intro 8099
gen 8100
mp 861 1890 8101
intro 8102
dne 8103
mp 7248 1890 8104
intro 8105
gen 8106
mp 864 1890 8107
intro 8108
dne 8109
intro 8110
gen 8111
gen 8112
gen 8113
mp 908 7221 8114
intro 8115
* 376 596
s 8117
= 7 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 5
= 767 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
imp 8131 89
all 8132
imp 809 89
all 8134
imp 8135 89
= 1239 264
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 262 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
all 8146
spec 413 589 1890
spec 8147 272 8148
spec 8136 5 8149
= 174 8118
imp 8151 89
all 8152
imp 8153 89
+ 8123 17
= 767 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8154 8160
imp 8161 89
* 638 767
s 8163
= 7 8164
imp 8165 89
all 8166
imp 8167 89
* 1 8164
+ 8169 5
= 800 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8168 8175
imp 8176 89
* 638 589
s 8178
= 174 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 17
= 596 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
= 7 8179
imp 8193 89
all 8194
imp 8195 89
+ 8184 5
= 596 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8196 8202
imp 8203 89
imp 8204 109
imp 8192 8205
* 640 596
s 8207
= 174 8208
imp 8209 89
all 8210
imp 8211 89
* 1 8208
+ 8213 17
= 767 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8212 8219
imp 8220 89
= 7 8208
imp 8222 89
all 8223
imp 8224 89
+ 8213 5
= 767 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
imp 8233 109
imp 8221 8234
all 8235
* 376 767
s 8237
= 174 8238
imp 8239 89
all 8240
imp 8241 89
* 1 8238
+ 8243 17
= 800 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
= 7 8238
imp 8252 89
all 8253
imp 8254 89
+ 8243 5
= 800 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8255 8261
imp 8262 89
imp 8263 109
imp 8251 8264
all 8265
all 8266
= 1239 539
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 537 8272
imp 8273 89
= 1239 694
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 693 8279
imp 8280 89
imp 8281 109
imp 8274 8282
all 8283
all 8284
all 8285
spec 707 272 1890
spec 8286 132 8287
spec 8267 17 8288
spec 8236 1 8289
spec 8206 5 8290
= 742 132
imp 8292 89
all 8293
imp 8294 89
= 639 272
imp 8296 89
all 8297
imp 8298 89
imp 8177 8204
imp 8299 8300
imp 760 7635
all 8302
spec 8303 17 1890
spec 8301 1 8304
mp 8295 8305 1890
mp 8131 8306 1890
mp 6624 8291 8307
mp 6811 8308 1890
subst 8177 1 5 8309 1890
mp 8162 1890 8310
intro 8311
gen 8312
mp 8133 8150 8313
intro 8314
dne 8315
intro 8316
intro 8317
intro 8318
gen 8319
gen 8320
gen 8321
gen 8322
gen 8323
gen 8324
gen 8325
mp 834 8116 8326
intro 8327
imp 441 361
imp 322 8329
all 8330
+ 272 17
+ 8332 1
= 8333 5
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
imp 8340 89
imp 322 8341
imp 8342 89
imp 8343 89
all 8344
+ 589 117
+ 8346 1
= 8347 5
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 364 8352
imp 8353 89
imp 8354 89
imp 322 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
spec 374 118 1890
spec 8360 5 8361
imp 809 271
imp 1001 8363
all 8364
all 8365
imp 8366 89
imp 1071 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 776 727
imp 760 8376
all 8377
all 8378
imp 8379 89
all 8380
imp 3230 361
imp 322 8382
all 8383
= 1493 5
imp 8385 89
all 8386
imp 8387 89
imp 809 727
imp 1001 8389
all 8390
all 8391
imp 8392 89
all 8393
imp 8394 89
imp 8388 8395
imp 8384 8396
imp 322 8397
imp 7634 727
imp 588 8399
all 8400
all 8401
imp 8402 89
all 8403
imp 8404 89
imp 3404 8405
imp 364 8406
imp 322 8407
all 8408
= 1501 598
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 595 8414
imp 8415 89
imp 8416 727
imp 588 8417
all 8418
all 8419
imp 8420 89
all 8421
imp 8422 89
imp 6674 8423
imp 364 8424
imp 322 8425
all 8426
all 8427
spec 740 132 1890
spec 8428 117 8429
spec 8409 17 8430
spec 8398 1 8431
mp 322 8432 1890
mp 8331 8433 1890
= 1334 8332
imp 8435 89
all 8436
imp 8437 89
= 1493 8346
imp 8439 89
all 8440
imp 8441 89
imp 8351 8388
imp 8442 8443
imp 113 3404
imp 3368 8445
all 8446
spec 130 132 1890
spec 8447 5913 8448
spec 8444 1 8449
= 5913 5913
spec 8436 5 1890
refl 5913
law 8453
mp 8451 8452 8454
intro 8455
mp 8438 8450 8456
mp 8337 8457 1890
mp 2557 8434 8458
= 1789 1175
imp 8460 89
all 8461
imp 8462 89
+ 1180 272
= 17 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8463 8469
imp 8470 89
imp 7634 271
imp 1170 8472
all 8473
all 8474
imp 8475 89
imp 8471 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
* 640 117
s 8485
= 639 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 132
= 5 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
= 132 7281
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 7279 8504
imp 8505 89
= 117 7281
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 7279 8511
imp 8512 89
imp 8506 8513
imp 1001 8514
all 8515
all 8516
imp 8517 89
imp 8499 8518
imp 8519 89
imp 8520 89
all 8521
imp 3230 493
imp 322 8523
all 8524
= 8 589
imp 8526 89
all 8527
imp 8528 89
imp 8529 574
imp 322 8530
all 8531
* 866 132
s 8533
= 174 8534
imp 8535 89
all 8536
imp 8537 89
* 1 8534
+ 8539 17
= 5 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8538 8545
imp 8546 89
= 272 598
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 595 8552
imp 8553 89
imp 8554 612
imp 1170 8555
all 8556
all 8557
imp 8558 89
imp 8547 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 357 8564
imp 8532 8565
imp 570 8566
imp 357 445
imp 322 8568
all 8569
= 5 6804
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 6803 8575
imp 8576 89
= 589 769
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 766 8582
imp 8583 89
= 117 769
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 766 8589
imp 8590 89
imp 8584 8591
imp 588 8592
all 8593
all 8594
imp 8595 89
imp 8577 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 441 8601
imp 8570 8602
imp 437 8603
all 8604
spec 628 1 1890
spec 627 5 8606
spec 8605 117 8607
spec 8567 17 8608
mp 318 8609 1890
mp 8525 8610 1890
= 8347 17
imp 8612 89
all 8613
imp 8614 89
= 118 8346
imp 8616 89
all 8617
imp 8618 89
+ 596 132
= 133 8620
imp 8621 89
all 8622
imp 8623 89
+ 8620 1
= 8625 5
imp 8626 89
all 8627
imp 8628 89
imp 8629 712
imp 8624 8630
spec 2560 8332 2561
spec 8631 5 8632
+ 17 272
= 8634 8332
spec 8617 272 1890
spec 5861 272 5862
mp 8635 8636 8637
intro 8638
mp 8619 8633 8639
mp 8615 8640 1890
mp 122 8611 8641
= 4434 1288
imp 8643 89
all 8644
imp 8645 89
+ 1293 589
= 17 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
imp 7657 271
imp 1282 8655
all 8656
all 8657
imp 8658 89
imp 8654 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
spec 8665 1 1890
imp 809 8513
imp 1001 8669
all 8670
all 8671
imp 8672 89
imp 8499 8673
imp 8674 89
spec 8479 17 1890
mp 8499 1890 1890
= 272 7561
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 7559 8682
imp 8683 89
= 132 7561
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 7559 8689
imp 8690 89
imp 8684 8691
imp 6670 8692
= 272 769
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 766 8698
imp 8699 89
imp 8584 8700
imp 1282 8701
all 8702
spec 8703 5 1890
spec 8693 1 8704
mp 1001 8705 1890
* 376 800
s 8707
= 7 8708
imp 8709 89
all 8710
imp 8711 89
* 1 8708
+ 8713 5
= 1239 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8712 8719
imp 8720 89
imp 8721 8684
imp 6670 8722
imp 7657 8584
imp 1282 8724
all 8725
spec 8726 5 1890
spec 8723 1 8727
mp 1001 8728 1890
mp 809 8729 1890
mp 8506 8706 8730
intro 8731
intro 8732
gen 8733
gen 8734
mp 8672 8677 8735
intro 8736
mp 8675 8676 8737
intro 8738
mp 8481 8668 8739
intro 8740
intro 8741
mp 8517 1890 1890
intro 8743
intro 8744
mp 8519 1890 8745
intro 8746
dne 8747
mp 8517 8742 8748
intro 8749
intro 8677
intro 8751
mp 8519 1890 8752
intro 8753
dne 8754
mp 8499 8750 8755
intro 8756
mp 8520 8757 1890
mp 8667 1890 8758
intro 8759
gen 8760
mp 8522 8642 8761
intro 8762
dne 8763
mp 8484 1890 8764
intro 8765
gen 8766
mp 8381 8459 8767
intro 8768
dne 8769
intro 8770
mp 8337 1890 1890
intro 8772
intro 8773
mp 8339 1890 8774
intro 8775
dne 8776
mp 8337 8771 8777
intro 8778
mp 8331 1890 1890
intro 8780
intro 8781
mp 8339 1890 8782
intro 8783
dne 8784
mp 8331 8779 8785
intro 8786
mp 8340 1890 1890
intro 8788
intro 8789
mp 8342 1890 8790
intro 8791
dne 8792
mp 8340 8787 8793
intro 8794
mp 322 1890 1890
intro 8796
intro 8797
mp 8342 1890 8798
intro 8799
dne 8800
mp 322 8795 8801
intro 8802
mp 8343 8803 1890
mp 8375 1890 8804
intro 8805
gen 8806
mp 8345 8362 8807
intro 8808
dne 8809
gen 8810
gen 8811
gen 8812
gen 8813
mp 793 8328 8814
intro 8815
= 174 132
imp 8817 89
all 8818
imp 8819 89
imp 776 8513
imp 8820 8821
all 8822
all 8823
imp 8824 89
all 8825
imp 8826 89
imp 357 8827
all 8828
= 25 17
imp 8830 89
all 8831
imp 8832 89
spec 8828 5 1890
spec 97 5 1890
mp 8833 8834 8835
intro 8836
= 174 638
imp 8838 89
all 8839
imp 8840 89
imp 8841 8821
all 8842
all 8843
imp 8844 89
all 8845
imp 8846 89
imp 500 8847
imp 8828 8848
all 8849
= 2 17
imp 8851 89
all 8852
imp 8853 89
imp 256 728
all 8855
all 8856
imp 8857 89
all 8858
imp 8859 89
imp 8854 8860
ind 8828
= 0 264
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 262 8867
imp 8868 89
imp 7288 8869
imp 256 8870
all 8871
all 8872
spec 8858 0 1890
= 174 17
imp 8875 89
all 8876
imp 8877 89
spec 186 5 1890
= 742 0
imp 8880 89
all 8881
imp 8882 89
imp 102 6678
imp 8883 8884
spec 6691 0 6692
spec 8885 5 8886
mp 256 8887 1890
spec 102 5 1890
mp 8854 8888 8889
mp 8878 8879 8890
intro 8891
dne 8892
intro 8893
intro 8894
gen 8895
gen 8896
mp 8873 8874 8897
intro 8898
intro 8899
mp 8861 8862 8900
mp 357 1890 1890
= 174 640
imp 8903 89
all 8904
imp 8905 89
imp 809 612
imp 8906 8907
all 8908
all 8909
imp 8910 89
all 8911
imp 8912 89
imp 7568 89
all 8914
imp 776 89
all 8916
imp 8917 89
= 800 264
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 262 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
all 8928
spec 413 272 1890
spec 8929 132 8930
spec 8918 5 8931
imp 7634 8591
imp 870 8933
all 8934
all 8935
imp 8936 89
all 8937
imp 8938 89
* 638 272
s 8940
= 174 8941
imp 8942 89
all 8943
imp 8944 89
* 1 8941
+ 8946 17
= 5 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8945 8952
imp 8953 89
imp 8700 8591
imp 760 8955
all 8956
all 8957
imp 8958 89
imp 8954 8959
imp 8960 89
imp 8961 89
all 8962
= 309 272
imp 8964 89
all 8965
imp 8966 89
imp 3230 3239
imp 322 8968
all 8969
* 640 589
s 8971
= 174 8972
imp 8973 89
all 8974
imp 8975 89
* 1 8972
+ 8977 17
= 5 8978
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 8976 8983
imp 8984 89
= 589 802
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 799 8990
imp 8991 89
= 117 802
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 799 8997
imp 8998 89
imp 8992 8999
imp 1001 9000
all 9001
all 9002
imp 9003 89
imp 8985 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 3230 9009
imp 8970 9010
imp 8967 9011
= 309 589
imp 9013 89
all 9014
imp 9015 89
imp 357 3253
imp 322 9017
all 9018
= 5 8155
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 8154 9024
imp 9025 89
= 596 7627
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 7625 9031
imp 9032 89
= 117 7627
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 7625 9038
imp 9039 89
imp 9033 9040
imp 588 9041
all 9042
all 9043
imp 9044 89
imp 9026 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 8529 9050
imp 9019 9051
imp 9016 9052
all 9053
= 767 598
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 595 9059
imp 9060 89
imp 9061 612
imp 588 9062
all 9063
all 9064
imp 9065 89
imp 584 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 357 9071
imp 577 9072
imp 570 9073
all 9074
all 9075
spec 628 5 1890
spec 9076 117 9077
spec 9054 17 9078
spec 9012 1 9079
mp 437 9080 1890
= 8 596
imp 9082 89
all 9083
imp 9084 89
imp 9085 3239
imp 322 9086
spec 9087 1 1890
mp 322 9088 1890
= 133 589
imp 9090 89
all 9091
imp 9092 89
= 25 272
imp 9094 89
all 9095
imp 9096 89
imp 2557 113
imp 9097 9098
spec 130 1 1890
spec 129 117 9100
spec 9099 272 9101
mp 441 9102 1890
mp 9093 9103 1890
mp 8529 9089 9104
intro 9105
intro 9106
gen 9107
mp 448 9081 9108
= 2026 132
imp 9110 89
all 9111
imp 9112 89
imp 6674 113
imp 7774 9114
spec 129 589 9100
spec 9115 117 9116
* 638 596
s 9118
= 7 9119
imp 9120 89
all 9121
imp 9122 89
* 1 9119
+ 9124 5
= 767 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 9123 9130
imp 9131 89
= 8 767
imp 9133 89
all 9134
imp 9135 89
imp 9132 9136
= 8 800
imp 9138 89
all 9139
imp 9140 89
imp 809 9141
all 9142
= 8 1239
imp 9144 89
all 9145
imp 9146 89
imp 8143 9147
all 9148
all 9149
spec 633 589 1890
spec 9150 272 9151
spec 9143 17 9152
spec 9137 1 9153
mp 7568 9154 1890
mp 9085 9117 9155
mp 9113 9156 1890
mp 441 9109 9157
imp 7657 8999
imp 2653 9159
all 9160
all 9161
imp 9162 89
all 9163
imp 9164 89
spec 9163 1 1890
= 5 272
imp 9167 89
= 742 596
imp 9169 89
all 9170
imp 9171 89
= 589 8256
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 8255 9177
imp 9178 89
= 132 8256
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 8255 9184
imp 9185 89
imp 9179 9186
imp 9172 9187
= 272 7627
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 7625 9193
imp 9194 89
imp 9033 9195
imp 1170 9196
all 9197
spec 9198 5 1890
spec 9188 1 9199
mp 760 9200 1890
* 376 1239
s 9202
= 7 9203
imp 9204 89
all 9205
imp 9206 89
* 1 9203
+ 9208 5
= 1501 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9207 9214
imp 9215 89
imp 9216 9179
imp 9172 9217
imp 7681 9033
imp 1170 9219
all 9220
spec 9221 5 1890
spec 9218 1 9222
mp 760 9223 1890
mp 7634 9224 1890
mp 8700 9201 9225
intro 9226
= 25 589
imp 9228 89
all 9229
imp 9230 89
spec 7777 272 7778
spec 7784 272 7785
mp 870 9233 1890
mp 9231 9232 9234
mp 9168 9235 1890
mp 760 9227 9236
mp 8591 1890 9237
intro 9238
* 6 767
s 9240
= 174 9241
imp 9242 89
all 9243
imp 9244 89
* 1 9241
+ 9246 17
= 132 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9245 9252
imp 9253 89
subst 1612 5 272 1890 2477
* 866 800
s 9256
= 7 9257
imp 9258 89
all 9259
imp 9260 89
* 1 9257
+ 9262 5
= 1239 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9261 9268
imp 9269 89
* 1286 767
s 9271
= 7 9272
imp 9273 89
all 9274
imp 9275 89
* 1 9272
+ 9277 5
= 132 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9276 9283
imp 9284 89
= 639 9257
imp 9286 89
all 9287
imp 9288 89
+ 9262 132
= 1239 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9289 9295
imp 9296 89
* 1286 1239
s 9298
= 1789 9299
imp 9300 89
all 9301
imp 9302 89
* 1 9299
+ 9304 272
= 1501 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 9303 9310
imp 9311 89
= 7 9299
imp 9313 89
all 9314
imp 9315 89
+ 9304 5
= 1501 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9316 9322
imp 9323 89
imp 9324 3231
imp 9312 9325
* 2807 1501
s 9327
= 174 9328
imp 9329 89
all 9330
imp 9331 89
* 1 9328
+ 9333 17
= 2032 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9332 9339
imp 9340 89
= 7 9328
imp 9342 89
all 9343
imp 9344 89
+ 9333 5
= 2032 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
imp 9353 109
imp 9341 9354
all 9355
* 376 2032
s 9357
= 174 9358
imp 9359 89
all 9360
imp 9361 89
* 1 9358
+ 9363 17
= 2104 9364
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 9362 9369
imp 9370 89
= 7 9358
imp 9372 89
all 9373
imp 9374 89
+ 9363 5
= 2104 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9375 9381
imp 9382 89
imp 9383 109
imp 9371 9384
all 9385
all 9386
= 2193 539
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 537 9392
imp 9393 89
= 2193 694
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 693 9399
imp 9400 89
imp 9401 109
imp 9394 9402
all 9403
all 9404
all 9405
spec 707 800 1890
spec 9406 767 9407
spec 9387 272 9408
spec 9356 117 9409
spec 9326 1 9410
mp 9297 9411 1890
mp 9270 9412 1890
subst 9285 117 1 9413 1890
intro 9414
* 6 1239
s 9416
= 174 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 17
= 1501 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
= 1 589
refl 272
law 9432
subst 9431 272 5 9255 9433
subst 9430 5 272 9434 1890
mp 9270 9415 9435
subst 9254 272 5 9255 9436
mp 8591 1890 9437
intro 9438
mp 9168 9239 9439
intro 9440
dne 9441
intro 9442
intro 9443
gen 9444
gen 9445
mp 8936 9166 9446
intro 9447
intro 9448
mp 8958 1890 1890
intro 9450
intro 9451
mp 8960 1890 9452
intro 9453
dne 9454
mp 8958 9449 9455
intro 9456
mp 8954 1890 1890
intro 9458
intro 9459
mp 8960 1890 9460
intro 9461
dne 9462
mp 8954 9457 9463
intro 9464
mp 8961 9465 1890
mp 9165 1890 9466
intro 9467
gen 9468
mp 8963 9158 9469
intro 9470
dne 9471
mp 8939 1890 9472
intro 9473
gen 9474
mp 8915 8932 9475
intro 9476
dne 9477
mp 8913 1890 9478
intro 9479
gen 9480
mp 8826 8902 9481
intro 9482
dne 9483
intro 9484
= 25 173
imp 9486 89
all 9487
imp 9488 89
imp 191 113
imp 9489 9490
spec 129 198 9100
spec 9491 17 9492
spec 107 1 1890
mp 107 9493 9494
mp 500 9495 1890
mp 357 9485 9496
intro 9497
intro 9498
gen 9499
mp 8850 8901 9500
mp 8829 8837 9501
intro 9502
intro 9503
intro 9504
gen 9505
gen 9506
gen 9507
gen 9508
mp 741 8816 9509
intro 9510
+ 547 5
= 9512 272
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 693 9517
imp 9518 89
+ 547 17
= 9520 272
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 537 9525
imp 9526 89
= 742 8941
imp 9528 89
all 9529
imp 9530 89
* 8941 1
+ 9532 117
= 9533 589
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
= 7 8941
imp 9541 89
all 9542
imp 9543 89
+ 9532 5
= 9545 589
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9544 9550
imp 9551 89
imp 9552 2457
imp 9540 9553
* 8972 1
+ 9555 17
= 9556 596
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 8976 9561
imp 9562 89
= 7 8972
imp 9564 89
all 9565
imp 9566 89
+ 9555 5
= 9568 596
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9567 9573
imp 9574 89
imp 9575 109
imp 9563 9576
all 9577
= 664 767
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 663 9583
imp 9584 89
= 382 767
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 380 9590
imp 9591 89
imp 9592 109
imp 9585 9593
all 9594
all 9595
spec 683 132 1890
spec 9596 257 9597
spec 9578 5 9598
spec 9554 1 9599
+ 8946 5
= 589 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9544 9606
imp 9607 89
imp 9608 9552
* 591 1
+ 9610 5
= 9611 596
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 595 9616
imp 9617 89
imp 605 9618
all 9619
= 767 264
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 262 9625
imp 9626 89
= 396 767
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 262 9632
imp 9633 89
imp 9627 9634
all 9635
all 9636
spec 688 132 1890
spec 9637 117 9638
spec 9620 17 9639
spec 9609 5 9640
mp 546 9641 1890
mp 9527 9600 9642
spec 9609 1 9640
mp 701 9644 1890
mp 9519 9643 9645
intro 9646
intro 9647
gen 9648
gen 9649
gen 9650
gen 9651
gen 9652
mp 708 9511 9653
intro 9654
mp 262 1890 1890
intro 9656
intro 9657
mp 270 1890 9658
intro 9659
dne 9660
mp 262 1890 9661
mp 268 1890 1890
intro 9663
intro 9664
mp 270 1890 9665
intro 9666
dne 9667
spec 9522 1 1890
* 505 5
+ 9670 17
= 9671 1
= 1 272
refl 132
law 9674
subst 9673 132 264 1890 9675
= 9671 42
= 547 538
spec 66 258 1890
spec 9678 1 9679
refl 396
law 9681
subst 9677 395 263 9680 9682
subst 9672 264 132 9676 9683
mp 397 9669 9684
intro 9685
mp 9524 1890 9686
intro 9687
gen 9688
mp 267 9668 9689
intro 9690
dne 9691
mp 400 9662 9692
intro 9693
intro 9694
gen 9695
gen 9696
gen 9697
gen 9698
mp 689 9655 9699
intro 9700
imp 650 89
all 9702
+ 645 17
= 646 9704
+ 1 132
= 9706 5860
= 132 117
imp 9707 9708
= 5839 13
= 272 5
imp 9710 9711
all 9712
spec 46 117 1890
spec 9713 17 9714
spec 9709 645 9715
+ 6481 132
= 9717 1
= 589 1
* 640 1
+ 9720 117
+ 6481 117
= 9721 9722
= 742 640
imp 9724 89
all 9725
imp 9726 89
= 639 866
imp 9728 89
all 9729
imp 9730 89
+ 1021 117
= 9732 589
+ 9720 132
= 9734 589
imp 9735 209
imp 9733 9736
imp 9731 9737
= 1789 1286
imp 9739 89
all 9740
imp 9741 89
+ 1174 132
= 9743 596
* 866 1
+ 9745 272
= 9746 596
imp 9747 209
imp 9744 9748
imp 9742 9749
all 9750
= 4434 2807
imp 9752 89
all 9753
imp 9754 89
+ 1287 272
= 9756 767
* 1286 1
+ 9758 17
= 9759 767
imp 9760 209
imp 9757 9761
imp 9755 9762
all 9763
all 9764
= 639 3278
imp 9766 89
all 9767
imp 9768 89
+ 2808 117
= 9770 800
* 2807 1
+ 9772 17
= 9773 800
imp 9774 209
imp 9771 9775
imp 9769 9776
all 9777
all 9778
all 9779
= 646 1239
= 649 1239
imp 9782 209
imp 9781 9783
imp 644 9784
all 9785
all 9786
all 9787
all 9788
spec 658 272 1890
spec 9789 132 9790
spec 9780 17 9791
spec 9765 117 9792
spec 9751 1 9793
spec 9738 5 9794
mp 9727 9795 1890
mp 650 9796 1890
mp 647 9797 1890
mp 113 2461 9798
= 1789 866
imp 9800 89
all 9801
imp 9802 89
= 9717 589
= 9721 589
imp 9805 357
imp 9804 9806
imp 9803 9807
= 4434 1286
imp 9809 89
all 9810
imp 9811 89
+ 1174 272
= 9813 596
+ 9745 132
= 9815 596
imp 9816 209
imp 9814 9817
imp 9812 9818
all 9819
= 4492 2807
imp 9821 89
all 9822
imp 9823 89
+ 1287 589
= 9825 767
imp 9826 9761
imp 9824 9827
all 9828
all 9829
spec 9780 117 9791
spec 9830 17 9831
spec 9820 5 9832
spec 9808 1 9833
mp 644 9834 1890
mp 647 9835 1890
mp 650 9836 1890
mp 209 9799 9837
subst 1612 5 1 9838 2477
subst 2394 1 5 9839 2396
refl 9704
law 9841
subst 9723 5 1 9840 9842
= 1 9732
refl 649
law 9845
subst 9844 649 272 1890 9846
subst 9719 649 9704 9843 9847
subst 9718 272 9704 9848 1890
mp 9705 9716 9849
mp 6359 1890 9850
intro 9851
gen 9852
mp 9703 1890 9853
intro 9854
dne 9855
mp 37 1890 9856
intro 9857
gen 9858
mp 667 1890 9859
intro 9860
dne 9861
intro 9862
mp 675 1890 1890
intro 9864
intro 9865
mp 677 1890 9866
intro 9867
dne 9868
mp 675 9863 9869
intro 9870
mp 380 1890 1890
intro 9872
intro 9873
mp 677 1890 9874
intro 9875
dne 9876
mp 380 9871 9877
intro 9878
mp 678 9879 1890
intro 9880
mp 668 1890 1890
intro 9882
intro 9883
mp 670 1890 9884
intro 9885
dne 9886
mp 668 9881 9887
intro 9888
mp 663 1890 1890
intro 9890
intro 9891
mp 670 1890 9892
intro 9893
dne 9894
mp 663 9889 9895
intro 9896
mp 671 9897 1890
intro 9898
intro 9899
gen 9900
gen 9901
gen 9902
gen 9903
mp 684 9701 9904
intro 9905
s 9717
+ 9907 1
= 9908 9717
imp 9909 89
all 9910
imp 9911 89
spec 186 646 1890
+ 9732 1
= 9914 9717
imp 9915 89
all 9916
imp 9917 89
= 9908 9732
imp 9919 89
all 9920
imp 9921 89
+ 6849 272
s 9923
+ 9924 1
* 866 17
+ 9926 132
= 9925 9927
imp 9928 89
all 9929
imp 9930 89
+ 9927 1
= 9932 5
imp 9933 89
all 9934
imp 9935 89
= 9925 5
imp 9937 89
all 9938
imp 9939 89
imp 9936 9940
imp 9931 9941
* 1286 132
+ 9943 589
s 9944
+ 9945 1
= 9946 17
imp 9947 89
all 9948
imp 9949 89
= 9946 5
imp 9951 89
all 9952
imp 9953 89
imp 113 9954
imp 9950 9955
all 9956
s 646
spec 130 9958 1890
spec 9957 649 9959
spec 9942 646 9960
+ 6481 640
+ 9962 1
= 9963 9732
imp 9964 89
all 9965
imp 9966 89
= 9908 9962
imp 9968 89
all 9969
imp 9970 89
+ 6849 866
= 9925 9972
imp 9973 89
all 9974
imp 9975 89
+ 9972 1
= 9977 5
imp 9978 89
all 9979
imp 9980 89
imp 9981 9940
imp 9976 9982
+ 645 638
spec 9957 9984 9959
spec 9983 649 9985
+ 6481 638
+ 9987 1
= 9988 9962
imp 9989 89
all 9990
imp 9991 89
= 9908 9987
imp 9993 89
all 9994
imp 9995 89
+ 6849 640
= 9925 9997
imp 9998 89
all 9999
imp 10000 89
+ 9997 1
= 10002 5
imp 10003 89
all 10004
imp 10005 89
imp 10006 9940
imp 10001 10007
+ 645 376
spec 9957 10009 9959
spec 10008 9984 10010
= 9958 10009
= 9907 1
imp 10013 9940
spec 115 9958 1890
spec 10014 10009 10015
= 1 9987
addS 645 117
law 10018
refl 10009
law 10020
subst 10017 10009 9958 10019 10021
mp 10012 10016 10022
mp 9996 10011 10023
+ 6481 1
= 10025 6481
imp 10026 89
all 10027
imp 10028 89
+ 6849 1
= 10030 6849
imp 10031 89
all 10032
imp 10033 89
= 1789 5
imp 10035 89
all 10036
imp 10037 89
+ 6849 5
= 10002 10039
imp 10040 89
all 10041
imp 10042 89
imp 10038 10043
imp 10034 10044
+ 9943 1
= 10046 9943
imp 10047 89
all 10048
imp 10049 89
+ 9943 17
+ 10051 1
+ 9943 5
= 10052 10053
imp 10054 89
all 10055
imp 10056 89
imp 113 10057
imp 10050 10058
all 10059
+ 7956 1
= 10061 117
imp 10062 89
all 10063
imp 10064 89
+ 7956 17
+ 10066 1
= 10067 140
imp 10068 89
all 10069
imp 10070 89
imp 113 10071
imp 10065 10072
all 10073
all 10074
spec 149 645 1890
spec 10075 645 10076
spec 10060 376 10077
spec 10045 638 10078
spec 97 645 1890
mp 10029 10079 10080
mp 644 10081 1890
mp 9992 10024 10082
mp 9971 9986 10083
+ 1021 1
= 10085 9732
imp 10086 89
all 10087
imp 10088 89
= 9963 1021
imp 10090 89
all 10091
imp 10092 89
= 9977 9926
imp 10094 89
all 10095
imp 10096 89
+ 9926 1
= 10098 5
imp 10099 89
all 10100
imp 10101 89
imp 10102 9981
imp 10097 10103
+ 9943 1286
+ 10105 1
= 10106 17
imp 10107 89
all 10108
imp 10109 89
= 10106 5
imp 10111 89
all 10112
imp 10113 89
imp 113 10114
imp 10110 10115
all 10116
spec 130 9984 1890
spec 10117 648 10118
spec 10104 649 10119
* 640 173
+ 10121 1
= 10122 1021
imp 10123 89
all 10124
imp 10125 89
= 9963 10121
imp 10127 89
all 10128
imp 10129 89
* 866 376
= 9977 10131
imp 10132 89
all 10133
imp 10134 89
+ 10131 1
= 10136 5
imp 10137 89
all 10138
imp 10139 89
imp 10140 9981
imp 10135 10141
* 638 6
spec 10117 10143 10118
spec 10142 648 10144
= 9984 10143
= 9962 1
imp 10147 9981
spec 115 9984 1890
spec 10148 10143 10149
= 1 10121
mulS 638 5
law 10152
refl 10143
law 10154
subst 10151 10143 9984 10153 10155
mp 10146 10150 10156
mp 10130 10145 10157
= 10136 1174
imp 10159 89
all 10160
imp 10161 89
imp 6678 10162
imp 6848 10163
= 4492 1286
imp 10165 89
all 10166
imp 10167 89
* 1286 17
+ 10169 1
= 10170 1287
imp 10171 89
all 10172
imp 10173 89
imp 113 10174
imp 10168 10175
all 10176
= 7855 117
imp 10178 89
all 10179
imp 10180 89
* 2807 17
+ 10182 1
= 10183 153
imp 10184 89
all 10185
imp 10186 89
imp 113 10187
imp 10181 10188
all 10189
all 10190
spec 162 638 1890
spec 10191 638 10192
spec 10177 6 10193
spec 10164 1 10194
mp 6844 10195 6882
mp 191 10196 1890
mp 10126 10158 10197
mp 10093 10120 10198
= 649 649
spec 10087 17 1890
mp 10200 10201 9846
intro 10202
mp 10089 10199 10203
mp 9967 10084 10204
mp 9922 9961 10205
= 649 646
= 9732 1
imp 10208 9936
spec 115 649 1890
spec 10209 646 10210
= 1 9717
refl 646
law 10213
subst 10212 646 272 1890 10214
subst 10208 272 646 10215 1890
mp 10207 10211 10216
mp 9918 10206 10217
mp 9912 9913 10218
intro 10219
imp 209 89
spec 636 1 1890
spec 635 5 10222
mp 10221 10223 1890
mp 191 10220 10224
intro 10225
dne 10226
intro 10227
intro 10228
intro 10229
gen 10230
gen 10231
gen 10232
gen 10233
gen 10234
gen 10235
mp 659 9906 10236
intro 10237
imp 2394 89
spec 215 1 1890
spec 214 5 10240
imp 365 357
spec 211 5 1890
spec 10242 1 10243
mp 205 10244 1890
mp 209 10241 10245
imp 2457 126
spec 115 5 1890
spec 10247 1 10248
subst 2394 1 5 1890 2396
mp 109 10249 10250
mp 113 1890 10251
intro 10252
mp 10239 10246 10253
intro 10254
gen 10255
gen 10256
mp 637 10238 10257
intro 10258
+ 5 263
= 10260 132
spec 9095 263 1890
* 5 505
+ 17 10263
= 10264 1
= 25 42
spec 15 5 1890
spec 10266 263 10267
subst 10265 264 132 9676 10268
mp 10261 10262 10269
intro 10270
mp 9097 1890 10271
intro 10272
gen 10273
mp 267 9668 10274
intro 10275
dne 10276
intro 10277
gen 10278
gen 10279
gen 10280
gen 10281
mp 634 10259 10282
intro 10283
= 7 132
imp 10285 89
all 10286
imp 10287 89
* 6 272
s 10289
* 10290 1
* 8941 17
s 10292
= 10291 10293
imp 10294 89
all 10295
imp 10296 89
imp 10288 10297
all 10298
imp 10299 89
all 10300
imp 209 445
imp 322 10302
all 10303
* 6 589
s 10305
* 10306 1
* 7555 17
s 10308
= 10307 10309
imp 10310 89
all 10311
imp 10312 89
imp 500 10313
all 10314
imp 10315 89
all 10316
imp 10317 89
imp 10304 10318
imp 437 10319
spec 519 17 1890
spec 10320 5 10321
mp 570 10322 1890
mp 577 10323 1890
+ 8946 117
= 5 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 9531 10330
imp 10331 89
imp 776 8591
imp 760 10333
all 10334
all 10335
imp 10336 89
imp 10332 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
s 9670
* 504 272
+ 10344 17
* 10343 10345
+ 272 10346
= 10347 539
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 537 10352
imp 10353 89
* 8972 117
s 10355
* 8971 596
+ 10357 132
* 10356 10358
+ 596 10359
= 10360 598
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 595 10365
imp 10366 89
imp 605 10367
imp 588 10368
all 10369
all 10370
imp 10371 89
imp 10354 10372
imp 10373 89
s 395
* 257 132
+ 10376 5
* 10375 10377
+ 132 10378
spec 10340 10379 1890
= 25 504
imp 10381 89
all 10382
imp 10383 89
imp 126 7783
spec 180 5 1890
spec 10385 257 10386
= 133 504
imp 10388 89
all 10389
imp 10390 89
imp 2557 126
imp 3509 10392
imp 113 712
imp 1319 10394
all 10395
spec 130 5 1890
spec 10396 117 10397
spec 10393 257 10398
mp 3226 10399 1890
+ 7453 1
= 10401 504
imp 10402 89
all 10403
imp 10404 89
= 133 7453
imp 10406 89
all 10407
imp 10408 89
* 51 272
= 1334 10410
imp 10411 89
all 10412
imp 10413 89
+ 10410 1
= 10415 5
imp 10416 89
all 10417
imp 10418 89
imp 10419 2557
imp 10414 10420
imp 113 8388
imp 3315 10422
all 10423
spec 130 117 1890
spec 10424 6976 10425
spec 10421 257 10426
= 117 6976
imp 3231 2557
spec 115 117 1890
spec 10429 6976 10430
= 1 7453
spec 56 117 1890
refl 6976
law 10434
subst 10432 6976 117 10433 10435
mp 10428 10431 10436
mp 10409 10427 10437
= 133 132
imp 10439 89
all 10440
imp 10441 89
= 309 376
imp 10443 89
all 10444
imp 10445 89
= 309 638
imp 10447 89
all 10448
imp 10449 89
= 10415 645
imp 10451 89
all 10452
imp 10453 89
imp 2557 10454
imp 10450 10455
= 309 640
imp 10457 89
all 10458
imp 10459 89
+ 6567 1
= 10461 1021
imp 10462 89
all 10463
imp 10464 89
imp 113 10465
imp 10460 10466
all 10467
= 10461 153
imp 10469 89
all 10470
imp 10471 89
imp 113 10472
imp 570 10473
all 10474
all 10475
spec 162 51 1890
spec 10476 173 10477
spec 10468 117 10478
spec 10456 117 10479
spec 313 17 1890
mp 10446 10480 10481
spec 97 117 1890
mp 10442 10482 10483
mp 10405 10438 10484
mp 10391 10400 10485
mp 10384 10387 10486
mp 537 1890 10487
* 1 10377
+ 10489 132
* 10490 258
+ 10491 5
= 10379 10492
spec 10349 10490 1890
s 547
* 10495 10345
+ 272 10496
* 1 10345
+ 10498 272
* 10499 505
+ 10500 17
= 10497 10501
s 9532
* 8940 589
+ 10504 5
* 10503 10505
+ 589 10506
* 1 10505
+ 10508 589
* 10509 8941
+ 10510 5
= 10507 10511
all 10512
s 9555
* 8971 17
+ 10515 5
* 10514 10516
+ 17 10517
* 1 10516
+ 10519 17
* 10520 8972
+ 10521 5
= 10518 10522
all 10523
all 10524
spec 532 257 1890
spec 10525 132 10526
spec 10513 5 10527
spec 10502 1 10528
mp 10493 10494 10529
intro 10530
mp 10351 10488 10531
intro 10532
mp 10354 1890 10533
= 9610 10359
imp 10535 89
all 10536
imp 10537 89
* 8118 1
= 10539 5
imp 10540 89
all 10541
imp 10542 89
+ 767 5
= 10544 8155
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 8154 10549
imp 10550 89
imp 10543 10551
imp 8162 10552
+ 10504 117
* 10293 10554
= 174 8164
imp 10556 89
all 10557
imp 10558 89
+ 8169 17
= 800 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10559 10565
imp 10566 89
* 8164 1
= 10568 5
imp 10569 89
all 10570
imp 10571 89
+ 800 5
= 10573 10560
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10559 10578
imp 10579 89
imp 10572 10580
imp 10567 10581
all 10582
= 174 8708
imp 10584 89
all 10585
imp 10586 89
+ 8713 17
= 1239 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10587 10593
imp 10594 89
* 8708 1
= 10596 5
imp 10597 89
all 10598
imp 10599 89
+ 1239 5
= 10601 10588
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10587 10606
imp 10607 89
imp 10600 10608
imp 10595 10609
all 10610
all 10611
= 1501 539
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 537 10617
imp 10618 89
+ 1501 5
= 10620 539
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 537 10625
imp 10626 89
imp 551 10627
imp 10619 10628
all 10629
all 10630
all 10631
spec 565 589 1890
spec 10632 272 10633
spec 10612 5 10634
spec 10583 1 10635
spec 10553 10555 10636
mp 605 10637 1890
= 9610 10356
imp 10639 89
all 10640
imp 10641 89
* 866 596
s 10643
* 10644 132
s 10645
= 10539 10646
imp 10647 89
all 10648
imp 10649 89
* 10646 5
= 10539 10651
imp 10652 89
all 10653
imp 10654 89
imp 10650 10655
= 10568 17
imp 10657 89
all 10658
imp 10659 89
= 10568 69
imp 10661 89
all 10662
imp 10663 89
imp 10660 10664
all 10665
spec 342 10290 1890
spec 10666 10293 10667
spec 10656 10554 10668
= 7 589
imp 10670 89
all 10671
imp 10672 89
* 6 596
s 10674
* 10675 1
= 10676 10646
imp 10677 89
all 10678
imp 10679 89
imp 10673 10680
spec 10681 5 1890
mp 588 10682 1890
mp 10642 10669 10683
mp 10538 10638 10684
intro 10685
intro 10686
gen 10687
gen 10688
mp 10371 10534 10689
intro 10690
mp 10374 10380 10691
intro 10692
mp 10342 1890 10693
intro 10694
gen 10695
mp 10301 10324 10696
intro 10697
dne 10698
intro 10699
intro 10700
intro 10701
gen 10702
gen 10703
gen 10704
gen 10705
mp 629 10284 10706
intro 10707
mp 537 1890 1890
intro 10709
intro 10710
mp 545 1890 10711
intro 10712
dne 10713
mp 537 1890 10714
mp 543 1890 1890
intro 10716
intro 10717
mp 545 1890 10718
intro 10719
dne 10720
+ 589 17
= 10722 10325
imp 10723 89
all 10724
imp 10725 89
= 9532 17
imp 10727 89
all 10728
+ 596 117
+ 8977 132
= 10730 10731
imp 10732 89
all 10733
imp 10734 89
* 8 8941
+ 10736 117
= 10722 10737
spec 10733 8 1890
* 18 8972
+ 10740 132
= 5860 10741
* 5 8941
+ 10743 117
= 1 596
refl 589
law 10746
subst 10745 589 10744 1890 10747
* 17 8972
+ 10749 132
+ 10750 1
= 10751 10741
* 8972 5
= 1 10753
refl 9532
law 10755
subst 10754 9532 17 1890 10756
subst 1972 17 9532 10757 2425
+ 10750 10753
= 10759 1
* 1 4938
* 5 4938
+ 273 117
+ 10762 10763
+ 5 10764
+ 2708 10765
+ 10761 10766
+ 1 10767
= 1 10741
= 10741 1
+ 10762 273
+ 5 10771
+ 2708 10772
+ 10761 10773
+ 1 10774
+ 10775 117
* 272 589
* 5 10777
* 17 10777
+ 10779 6360
+ 17 10780
+ 927 10781
+ 10778 10782
+ 5 10783
+ 10784 132
= 10785 1
+ 10774 117
+ 1 10787
+ 10783 132
+ 5 10789
= 10790 8
= 10789 1
+ 10773 117
+ 10761 10793
+ 10782 132
+ 10778 10795
+ 10778 1
= 10796 10797
= 10795 1
+ 10772 117
+ 2708 10800
+ 10781 132
+ 927 10802
+ 927 1
= 10803 10804
= 10802 1
+ 10771 117
+ 5 10807
+ 10780 132
+ 17 10809
= 10810 25
+ 10780 1
+ 6360 1
+ 10779 10813
= 10812 10814
* 589 596
* 117 10816
+ 10817 5
+ 10818 1
+ 10817 8
= 10819 10820
all 10821
spec 23 10762 1890
spec 10822 273 10823
spec 10815 117 10824
refl 10808
law 10826
subst 10811 10807 10764 10825 10827
+ 10781 1
+ 17 10812
= 10829 10830
+ 117 8
= 164 10832
all 10833
spec 23 5 1890
spec 10834 10771 10835
spec 10831 117 10836
subst 10806 10808 10765 10828 10837
refl 10801
law 10839
subst 10805 10800 10765 10838 10840
+ 10782 1
+ 927 10829
= 10842 10843
+ 4255 5
+ 10845 1
+ 4255 8
= 10846 10847
all 10848
spec 23 2708 1890
spec 10849 10772 10850
spec 10844 117 10851
subst 10799 10801 10766 10841 10852
refl 10794
law 10854
subst 10798 10793 10766 10853 10855
+ 10783 1
+ 10778 10842
= 10857 10858
* 17 10816
+ 10860 5
+ 10861 1
+ 10860 8
= 10862 10863
all 10864
spec 23 10761 1890
spec 10865 10773 10866
spec 10859 117 10867
subst 10792 10794 10767 10856 10868
refl 10788
law 10870
subst 10791 10787 10767 10869 10871
+ 10784 1
+ 5 10857
= 10873 10874
spec 23 1 1890
spec 22 10774 10876
spec 10875 117 10877
subst 10786 10788 10768 10872 10878
= 10741 9706
= 10740 1
+ 4938 272
+ 51 10882
* 13 10883
+ 5 17
+ 10777 589
+ 51 10886
* 10885 10887
= 10888 1
+ 10761 2708
+ 1 10890
+ 10891 10772
+ 10778 927
+ 5 10893
+ 10894 10781
= 10895 1
+ 10890 10772
+ 1 10897
+ 10893 10781
+ 5 10899
= 10900 8
+ 10893 1
+ 10778 10804
= 10902 10903
spec 10865 2708 10866
spec 10904 10772 10905
refl 10898
law 10907
subst 10901 10897 10774 10906 10908
+ 10894 1
+ 5 10902
= 10910 10911
spec 22 10890 10876
spec 10912 10772 10913
subst 10896 10898 10775 10909 10914
* 1 10883
* 5 10883
+ 10916 10917
* 5 10887
* 17 10887
+ 10919 10920
= 10921 1
+ 10891 10917
+ 10894 10920
= 10924 10910
= 10920 1
* 5 51
* 5 10882
+ 10927 10928
* 17 51
* 17 10886
+ 10930 10931
= 10932 1
+ 5 10928
+ 17 10931
= 10935 25
+ 10777 1
* 17 10937
+ 10779 70
= 10938 10939
* 117 8
+ 153 331
= 10941 10942
all 10943
spec 74 5 1890
spec 10944 4938 10945
spec 10940 272 10946
refl 10934
law 10948
subst 10936 10928 10771 10947 10949
+ 1 10931
= 10932 10951
refl 10929
law 10953
subst 10952 10927 5 5581 10954
subst 10933 10934 10772 10950 10955
* 17 309
+ 10930 70
= 10957 10958
spec 10944 51 10945
spec 10959 10882 10960
subst 10926 10929 10772 10956 10961
refl 10923
law 10963
subst 10925 10917 10772 10962 10964
+ 1 10920
= 10921 10966
= 10919 1
* 1 10882
+ 52 10969
* 5 10886
+ 10927 10971
= 10972 1
+ 1 10969
+ 5 10971
= 10975 8
* 5 10937
+ 10778 59
= 10977 10978
spec 74 1 1890
spec 73 4938 10980
spec 10979 272 10981
refl 10974
law 10983
subst 10976 10969 10890 10982 10984
+ 1 10971
= 10972 10986
refl 10970
law 10988
subst 10987 52 1 2410 10989
subst 10973 10974 10891 10985 10990
* 5 309
+ 10927 59
= 10992 10993
spec 73 51 10980
spec 10994 10882 10995
subst 10968 10970 10891 10991 10996
refl 10918
law 10998
subst 10967 10916 10891 10997 10999
subst 10922 10923 10892 10965 11000
* 10885 1
+ 59 70
= 11002 11003
spec 80 1 1890
spec 79 5 11005
spec 11004 10883 11006
subst 10889 10918 10892 11001 11007
subst 10889 10892 10775 10915 11008
* 13 8941
* 10885 8972
= 11011 11002
= 8972 1
+ 10882 51
+ 10886 51
= 11015 1
+ 51 272
+ 4938 11017
+ 10777 309
+ 51 10937
= 11019 11020
+ 10816 8
+ 10816 1
+ 5 11023
= 11022 11024
all 11025
spec 34 4938 1890
spec 11026 51 11027
spec 11021 272 11028
+ 4938 5903
+ 589 51
+ 10777 11031
= 11032 10937
+ 1 589
= 1493 11034
spec 15 272 1890
spec 11035 51 11036
refl 11030
law 11038
subst 11033 5903 11017 11037 11039
+ 10886 1
+ 10777 1493
= 11041 11042
+ 10816 5
+ 11044 1
= 11045 11022
all 11046
spec 23 4938 1890
spec 11047 272 11048
spec 11043 51 11049
subst 11016 11030 11018 11040 11050
subst 11016 11018 10883 11029 11051
s 10882
= 1 11015
+ 10882 0
s 11055
+ 10886 0
s 11057
= 11058 198
add0 10882
law 11060
refl 11056
law 11062
subst 11059 11055 10882 11061 11063
addS 10882 0
law 11065
subst 11016 11056 11053 11064 11066
refl 11014
law 11068
subst 11054 11014 11053 11067 11069
= 8972 198
= 8971 1
* 5889 272
* 11017 589
= 11074 1
+ 272 4938
spec 11035 4938 11036
+ 10410 4938
* 51 589
+ 11079 10777
+ 1 10777
= 11080 11081
spec 56 272 1890
refl 11078
law 11084
subst 11082 10410 272 11083 11085
* 11017 1
+ 55 1273
= 11087 11088
+ 51 5
* 11090 1
+ 55 59
= 11091 11092
all 11093
spec 80 51 1890
spec 11094 132 11095
spec 11089 272 11096
subst 11075 11078 11076 11086 11097
subst 11075 11076 10882 11077 11098
= 8971 5640
= 640 1
= 1 5903
= 5903 1
+ 132 0
s 11104
= 5492 198
add0 132
law 11107
refl 11105
law 11109
subst 11106 11104 132 11108 11110
addS 132 0
law 11112
subst 11103 11105 638 11111 11113
refl 5901
law 11115
subst 11102 5901 638 11114 11116
subst 11101 5901 5889 5906 11117
refl 8940
law 11119
subst 11100 638 5889 11118 11120
subst 11072 11073 10882 11099 11121
refl 8941
law 11123
subst 11071 8940 10882 11122 11124
subst 11013 11053 11014 11070 11125
subst 11013 11014 10883 11052 11126
refl 11010
law 11128
subst 11012 8941 10883 11127 11129
= 10740 8977
spec 10266 1 10267
refl 10736
law 11133
subst 11131 8 13 11132 11134
subst 10881 11010 10884 11130 11135
subst 10881 10884 10775 11009 11136
refl 10737
law 11138
subst 10880 10736 10775 11137 11139
subst 10770 10776 10768 10879 11140
subst 10769 10737 10768 11141 11139
+ 10765 10891
+ 6360 132
+ 10779 11144
+ 17 11145
+ 11146 10894
= 11147 1
+ 2708 10764
+ 10761 11149
+ 1 11150
+ 5 11151
+ 927 11145
+ 10778 11153
+ 5 11154
+ 17 11155
= 11156 1
+ 5 11150
+ 1 11158
+ 17 11154
+ 5 11160
= 11161 8
= 11160 1
+ 5 11149
+ 10761 11164
+ 17 11153
+ 10778 11166
= 11167 10797
+ 17 10804
+ 927 25
= 11169 11170
+ 5 118
= 10832 11172
all 11173
spec 34 5 1890
spec 11174 2708 11175
spec 11171 10764 11176
refl 11165
law 11178
subst 11168 11164 10766 11177 11179
+ 17 10797
+ 10778 25
= 11181 11182
spec 11174 10761 11175
spec 11183 11149 11184
subst 11163 11165 10767 11180 11185
refl 11159
law 11187
subst 11162 11158 10767 11186 11188
spec 11174 1 11175
spec 32 11150 11190
subst 11157 11159 10768 11189 11191
+ 10764 10891
+ 5 11193
+ 11145 10894
+ 17 11195
= 11196 25
= 11195 1
+ 2708 10763
+ 10761 11199
+ 1 11200
+ 10762 11201
+ 927 11144
+ 10778 11203
+ 5 11204
+ 10779 11205
= 11206 1
+ 10762 11200
+ 1 11208
+ 10779 11204
+ 5 11210
= 11211 8
= 11210 1
+ 10762 11199
+ 10761 11214
+ 10779 11203
+ 10778 11216
= 11217 10797
+ 10779 10804
+ 10779 1
+ 927 11220
= 11219 11221
+ 10817 1
+ 5 11223
= 10820 11224
all 11225
spec 34 10762 1890
spec 11226 2708 11227
spec 11222 10763 11228
refl 11215
law 11230
subst 11218 11214 11149 11229 11231
+ 10779 10797
+ 10778 11220
= 11233 11234
spec 11226 10761 11227
spec 11235 11199 11236
subst 11213 11215 11150 11232 11237
refl 11209
law 11239
subst 11212 11208 11150 11238 11240
+ 10779 8
+ 5 11220
= 11242 11243
spec 11226 1 11227
spec 11244 11200 11245
subst 11207 11209 11151 11241 11246
+ 10763 10891
+ 10762 11248
+ 11144 10894
+ 10779 11250
= 11251 11220
= 11250 1
+ 2708 117
+ 10761 11254
+ 1 11255
+ 273 11256
+ 927 132
+ 10778 11258
+ 5 11259
+ 6360 11260
= 11261 1
+ 273 11255
+ 1 11263
+ 6360 11259
+ 5 11265
= 11266 8
= 11265 1
+ 273 11254
+ 10761 11269
+ 6360 11258
+ 10778 11271
= 11272 10797
+ 6360 10804
+ 927 10813
= 11274 11275
+ 7175 8
+ 7175 1
+ 5 11278
= 11277 11279
all 11280
spec 34 273 1890
spec 11281 2708 11282
spec 11276 117 11283
refl 11270
law 11285
subst 11273 11269 11199 11284 11286
+ 6360 10797
+ 10778 10813
= 11288 11289
spec 11281 10761 11282
spec 11290 11254 11291
subst 11268 11270 11200 11287 11292
refl 11264
law 11294
subst 11267 11263 11200 11293 11295
+ 6360 8
+ 5 10813
= 11297 11298
spec 11281 1 11282
spec 11299 11255 11300
subst 11262 11264 11201 11296 11301
+ 117 10891
+ 273 11303
+ 132 10894
+ 6360 11305
= 11306 10813
= 11305 1
+ 117 10890
+ 1 11309
+ 132 10893
+ 5 11311
= 11312 8
= 11311 1
+ 117 2708
+ 10761 11315
+ 132 927
+ 10778 11317
= 11318 10797
= 133 9706
spec 15 117 1890
spec 11320 2708 11321
refl 11316
law 11323
subst 11319 11315 11254 11322 11324
+ 132 10797
+ 10778 133
= 11326 11327
+ 272 8
+ 5 1334
= 11329 11330
all 11331
spec 34 117 1890
spec 11332 10761 11333
spec 11328 2708 11334
subst 11314 11316 11255 11325 11335
refl 11310
law 11337
subst 11313 11309 11255 11336 11338
spec 11332 1 11333
spec 5896 10890 11340
subst 11308 11310 11256 11339 11341
refl 11304
law 11343
subst 11307 11303 11256 11342 11344
+ 11144 1
+ 6360 133
= 11346 11347
+ 7175 5
+ 11349 1
= 11350 11277
all 11351
spec 23 273 1890
spec 11352 117 11353
spec 11348 10891 11354
subst 11253 11304 11257 11345 11355
subst 11253 11257 11201 11302 11356
refl 11249
law 11358
subst 11252 11248 11201 11357 11359
+ 11145 1
+ 10779 11346
= 11361 11362
spec 10822 10763 10823
spec 11363 10891 11364
subst 11198 11249 11202 11360 11365
subst 11198 11202 11151 11247 11366
refl 11194
law 11368
subst 11197 11193 11151 11367 11369
+ 11146 1
+ 17 11361
= 11371 11372
spec 10834 10764 10835
spec 11373 10891 11374
subst 11148 11194 11152 11370 11375
subst 11148 11152 10768 11192 11376
+ 10765 9532
+ 11146 10753
= 11379 11371
= 10753 1
* 10883 1
* 10887 5
= 11383 1
* 10882 1
+ 55 11385
* 10886 5
+ 238 11387
= 11388 1
+ 1 11385
+ 5 11387
= 11391 8
= 11387 1
+ 4988 1273
* 10777 5
+ 11395 7099
= 11396 1
+ 10761 1273
+ 10778 7099
= 11399 10797
= 1544 5640
spec 66 272 1890
spec 11401 1 11402
refl 11398
law 11404
subst 11400 1273 2708 11403 11405
+ 1 7099
= 11396 11407
= 11395 1
* 132 2708
* 272 927
= 11411 1
* 2685 272
* 273 1
* 5 1273
= 11414 11415
spec 85 132 5770
spec 11416 272 11417
* 1418 272
* 4969 589
= 11420 5640
spec 4931 1 4932
refl 11419
law 11423
subst 11421 1418 2685 11422 11424
= 1 11420
spec 7103 1 7104
spec 4972 272 11427
subst 11426 11419 11410 11428 11424
subst 11412 11419 11413 11425 11429
subst 11412 11413 10761 11418 11430
* 272 7099
= 11432 1273
refl 4989
law 11434
subst 11433 1273 2708 11403 11435
* 10777 1
* 272 1544
= 11437 11438
spec 7103 272 7104
spec 11439 1 11440
subst 11409 4989 11410 11436 11441
subst 11409 11410 10761 11431 11442
refl 11394
law 11444
subst 11408 4988 10761 11443 11445
subst 11397 11398 10890 11406 11446
* 10886 1
+ 11437 1544
= 11448 11449
* 11044 1
* 10816 1
+ 11452 59
= 11451 11453
all 11454
spec 80 4938 1890
spec 11455 272 11456
spec 11450 1 11457
subst 11393 11394 10890 11447 11458
refl 11390
law 11460
subst 11392 11385 10890 11459 11461
+ 1 11387
= 11388 11463
refl 11386
law 11465
subst 11464 55 1 1915 11466
subst 11389 11390 10891 11462 11467
* 10887 1
+ 55 11448
= 11469 11470
spec 11094 10882 11095
spec 11471 1 11472
subst 11384 11386 10891 11468 11473
= 10753 64
subst 11475 8941 10883 11127 10756
subst 11381 11382 10891 11474 11476
refl 11378
law 11478
subst 11380 9532 10891 11477 11479
+ 1 10753
= 10759 11481
= 10750 1
= 10750 9706
= 10749 1
= 10749 70
refl 10743
law 11487
subst 11486 8941 10883 11127 11488
subst 11485 10917 10772 10962 11489
refl 10744
law 11491
subst 11484 10743 10772 11490 11492
subst 11483 10800 10765 10838 11493
+ 10744 9532
refl 11495
law 11496
subst 11482 10744 10765 11494 11497
subst 10760 11378 11143 11480 11498
subst 10760 11143 10768 11377 11499
subst 10760 10768 10737 11142 11500
subst 10752 9532 17 10758 11501
subst 10742 10744 589 10748 11502
mp 10738 10739 11503
intro 11504
mp 10735 1890 11505
intro 11506
gen 11507
mp 10729 1890 11508
intro 11509
dne 11510
mp 10726 1890 11511
intro 11512
gen 11513
mp 542 10721 11514
intro 11515
dne 11516
mp 556 10715 11517
intro 11518
intro 11519
intro 11520
gen 11521
gen 11522
gen 11523
gen 11524
gen 11525
mp 566 10708 11526
intro 11527
+ 4925 17
* 743 11529
+ 117 11530
= 11531 1
* 1 4946
* 1 4265
* 117 117
* 17 11535
* 1 11536
+ 17 4265
+ 5 11538
+ 11537 11539
+ 11534 11540
+ 11533 11541
+ 64 11542
* 5 11529
+ 11544 117
* 11545 638
+ 11546 17
= 1 11547
= 11547 1
+ 11537 11538
+ 11534 11550
+ 11533 11551
+ 64 11552
+ 11553 5
* 5 4927
* 132 132
* 117 11556
* 5 11557
+ 117 1916
+ 11558 11559
+ 4935 11560
+ 11555 11561
+ 4028 11562
+ 11563 17
= 11564 1
+ 11552 5
+ 64 11566
+ 11562 17
+ 4028 11568
+ 4028 1
= 11569 11570
= 11568 1
+ 11551 5
+ 11533 11573
+ 11561 17
+ 11555 11575
+ 11555 1
= 11576 11577
= 11575 1
+ 11550 5
+ 11534 11580
+ 11560 17
+ 4935 11582
+ 4935 1
= 11583 11584
= 11582 1
+ 11538 5
+ 11537 11587
+ 11559 17
+ 11558 11589
+ 11558 1
= 11590 11591
= 11589 1
+ 5 4265
+ 17 11594
+ 117 25
+ 17 118
= 11596 11597
spec 5897 5 5898
spec 11598 4265 11599
+ 4265 5
+ 17 11601
+ 1916 17
+ 117 11603
= 11604 118
+ 1916 1
+ 1 1916
= 11606 11607
spec 15 4265 1890
spec 11608 5 11609
refl 11602
law 11611
subst 11605 11601 11594 11610 11612
+ 11559 1
+ 117 11606
= 11614 11615
spec 5916 4265 5917
spec 11616 5 11617
subst 11593 11602 11595 11613 11618
subst 11593 11595 11539 11600 11619
refl 11588
law 11621
subst 11592 11587 11539 11620 11622
+ 11560 1
+ 11558 11614
= 11624 11625
* 272 272
* 132 11627
* 17 11628
+ 11629 5
+ 11630 1
+ 11629 8
= 11631 11632
all 11633
spec 23 11537 1890
spec 11634 11538 11635
spec 11626 5 11636
subst 11586 11588 11540 11623 11637
refl 11581
law 11639
subst 11585 11580 11540 11638 11640
+ 11561 1
+ 4935 11624
= 11642 11643
* 17 4938
+ 11645 5
+ 11646 1
+ 11645 8
= 11647 11648
all 11649
spec 23 11534 1890
spec 11650 11550 11651
spec 11644 5 11652
subst 11579 11581 11541 11641 11653
refl 11574
law 11655
subst 11578 11573 11541 11654 11656
+ 11562 1
+ 11555 11642
= 11658 11659
* 17 874
+ 11661 5
+ 11662 1
+ 11661 8
= 11663 11664
all 11665
spec 23 11533 1890
spec 11666 11551 11667
spec 11660 5 11668
subst 11572 11574 11542 11657 11669
refl 11567
law 11671
subst 11571 11566 11542 11670 11672
+ 11563 1
+ 4028 11658
= 11674 11675
+ 11601 1
+ 4265 8
= 11677 11678
all 11679
spec 23 64 1890
spec 11680 11552 11681
spec 11676 5 11682
subst 11565 11567 11543 11673 11683
= 11547 42
= 11546 1
+ 11534 17
+ 64 11687
* 11688 5833
+ 4935 117
+ 4028 11690
* 11691 5889
= 11692 1
+ 64 11533
+ 11694 11551
+ 4028 11555
+ 11696 1
+ 4028 11577
= 11697 11698
spec 11680 11533 11681
spec 11699 11551 11700
* 64 5833
* 11687 5833
+ 11702 11703
* 4028 5889
* 11690 5889
+ 11705 11706
= 11707 1
+ 11694 11703
+ 11696 11706
= 11710 11697
= 11706 1
+ 11534 11537
+ 11713 11538
+ 4935 11558
+ 11715 1
+ 4935 11591
= 11716 11717
spec 11650 11537 11651
spec 11718 11538 11719
* 11534 5833
* 17 5833
+ 11721 11722
* 4935 5889
* 117 5889
+ 11724 11725
= 11726 1
+ 11713 11722
+ 11715 11725
= 11729 11716
= 11725 1
+ 10930 4265
* 117 51
+ 11733 1916
= 11734 11607
spec 53 17 1890
refl 11732
law 11737
subst 11735 10930 17 11736 11738
* 117 309
+ 11733 331
= 11740 11741
* 132 8
+ 2564 1418
= 11743 11744
all 11745
spec 74 17 1890
spec 11746 51 11747
spec 11742 117 11748
subst 11731 11732 11538 11739 11749
refl 11728
law 11751
subst 11730 11722 11538 11750 11752
+ 1 11725
= 11726 11754
= 11724 1
* 11534 51
* 11534 117
+ 11757 11758
* 4935 51
* 4935 132
+ 11760 11761
= 11762 1
+ 11534 11758
+ 4935 11761
= 11765 11584
= 11761 1
* 4265 117
* 1 11768
* 1916 132
* 5 11770
= 11771 59
* 1916 1
* 117 1418
= 11773 11774
all 5781
spec 86 17 1890
spec 11776 117 11777
spec 11775 117 11778
refl 11769
law 11780
subst 11772 11768 11536 11779 11781
* 4935 1
* 5 11773
= 11783 11784
spec 85 4265 5770
spec 11785 117 11786
subst 11767 11769 11537 11782 11787
refl 11764
law 11789
subst 11766 11758 11537 11788 11790
+ 1 11761
= 11762 11792
spec 53 11534 1890
refl 11759
law 11795
subst 11793 11757 11534 11794 11796
subst 11763 11764 11713 11791 11797
* 4935 309
+ 11760 11783
= 11799 11800
* 11645 8
* 11645 5
* 11645 1
+ 11803 11804
= 11802 11805
all 11806
spec 74 11534 1890
spec 11807 51 11808
spec 11801 117 11809
subst 11756 11759 11713 11798 11810
refl 11723
law 11812
subst 11755 11721 11713 11811 11813
subst 11727 11728 11714 11753 11814
* 11690 1
+ 11783 331
= 11816 11817
* 11646 1
+ 11804 59
= 11819 11820
all 11821
spec 80 11534 1890
spec 11822 17 11823
spec 11818 5833 11824
subst 11712 11723 11714 11815 11825
subst 11712 11714 11551 11720 11826
refl 11709
law 11828
subst 11711 11703 11551 11827 11829
+ 1 11706
= 11707 11831
= 11705 1
* 64 51
* 64 117
+ 11834 11835
* 4028 51
* 4028 132
+ 11837 11838
= 11839 1
+ 64 11835
+ 4028 11838
= 11842 11570
* 4028 1
* 5 70
= 11844 11845
spec 85 5 5770
spec 11846 117 11847
refl 11841
law 11849
subst 11843 11835 11533 11848 11850
+ 1 11838
= 11839 11852
spec 53 64 1890
refl 11836
law 11855
subst 11853 11834 64 11854 11856
subst 11840 11841 11694 11851 11857
* 4028 309
+ 11837 11844
= 11859 11860
* 4265 8
* 4265 5
* 4265 1
+ 11863 11864
= 11862 11865
all 11866
spec 74 64 1890
spec 11867 51 11868
spec 11861 117 11869
subst 11833 11836 11694 11858 11870
refl 11704
law 11872
subst 11832 11702 11694 11871 11873
subst 11708 11709 11695 11830 11874
* 11691 1
+ 11844 11816
= 11876 11877
* 11601 1
+ 11864 59
= 11879 11880
all 11881
spec 80 64 1890
spec 11882 11687 11883
spec 11878 5833 11884
subst 11693 11704 11695 11875 11885
subst 11693 11695 11553 11701 11886
* 11688 376
* 11691 638
= 11889 11876
= 638 1
spec 11320 51 11321
= 1 5901
= 5901 1
= 11105 198
add0 117
law 11896
refl 5868
law 11898
subst 11895 5614 117 11897 11899
addS 117 0
law 11901
subst 11894 5868 376 11900 11902
refl 5864
law 11904
subst 11893 5864 376 11903 11905
subst 11891 5864 5833 11892 11906
refl 11888
law 11908
subst 11890 376 5833 11907 11909
* 1 638
= 11546 11911
= 11545 1
+ 64 11534
+ 11914 17
+ 4028 4935
+ 11916 1
+ 4028 11584
= 11917 11918
spec 11680 11534 11681
spec 11919 17 11920
= 11545 5860
= 11544 1
* 1 11594
* 5 25
+ 4028 59
= 11925 11926
spec 73 5 10980
spec 11927 4265 11928
= 11544 59
= 11529 1
= 11529 42
spec 4960 17 4961
refl 522
law 11934
subst 11932 426 4265 11933 11935
subst 11931 11601 11594 11610 11936
refl 525
law 11938
subst 11930 522 11594 11937 11939
subst 11923 11924 11914 11929 11940
refl 526
law 11942
subst 11922 525 11914 11941 11943
subst 11913 11915 11688 11921 11944
refl 527
law 11946
subst 11912 526 11688 11945 11947
subst 11686 11888 11689 11910 11948
subst 11686 11689 11553 11887 11949
refl 528
law 11951
subst 11685 527 11553 11950 11952
subst 11549 11554 11543 11684 11953
subst 11548 528 11543 11954 11952
+ 11537 11594
+ 11534 11956
+ 11533 11957
+ 64 11958
+ 17 11959
+ 17 1916
+ 11558 11961
+ 4935 11962
+ 11555 11963
+ 4028 11964
+ 117 11965
= 11966 1
+ 17 11958
+ 64 11968
+ 117 11964
+ 4028 11970
= 11971 11570
= 11970 1
+ 17 11957
+ 11533 11974
+ 117 11963
+ 11555 11976
= 11977 11577
= 11976 1
+ 17 11956
+ 11534 11980
+ 117 11962
+ 4935 11982
= 11983 11584
= 11982 1
+ 11537 11595
+ 117 11961
+ 11558 11987
= 11988 11591
refl 11986
law 11990
subst 11989 11595 11539 11600 11991
+ 117 11591
+ 11558 118
= 11993 11994
spec 5897 11537 5898
spec 11995 11594 11996
subst 11985 11986 11540 11992 11997
refl 11981
law 11999
subst 11984 11980 11540 11998 12000
+ 117 11584
+ 4935 118
= 12002 12003
spec 5897 11534 5898
spec 12004 11956 12005
subst 11979 11981 11541 12001 12006
refl 11975
law 12008
subst 11978 11974 11541 12007 12009
+ 117 11577
+ 11555 118
= 12011 12012
spec 5897 11533 5898
spec 12013 11957 12014
subst 11973 11975 11542 12010 12015
refl 11969
law 12017
subst 11972 11968 11542 12016 12018
+ 117 11570
+ 4028 118
= 12020 12021
spec 5897 64 5898
spec 12022 11958 12023
subst 11967 11969 11543 12019 12024
= 11531 118
= 11530 1
+ 1 1048
+ 51 12028
* 12029 11594
+ 5 4941
+ 51 12031
* 12032 11961
= 12033 1
+ 11533 11713
+ 64 12035
+ 11594 12036
+ 11555 11715
+ 4028 12038
+ 11961 12039
= 12040 1
+ 11537 4265
+ 11534 12042
+ 11533 12043
+ 64 12044
+ 5 12045
+ 11558 1916
+ 4935 12047
+ 11555 12048
+ 4028 12049
+ 17 12050
= 12051 1
+ 5 12044
+ 64 12053
+ 17 12049
+ 4028 12055
= 12056 11570
= 12055 1
+ 5 12043
+ 11533 12059
+ 17 12048
+ 11555 12061
= 12062 11577
= 12061 1
+ 5 12042
+ 11534 12065
+ 17 12047
+ 4935 12067
= 12068 11584
+ 17 11591
+ 11558 25
= 12070 12071
spec 11174 11537 11175
spec 12072 4265 12073
refl 12066
law 12075
subst 12069 12065 11956 12074 12076
+ 17 11584
+ 4935 25
= 12078 12079
spec 11174 11534 11175
spec 12080 12042 12081
subst 12064 12066 11957 12077 12082
refl 12060
law 12084
subst 12063 12059 11957 12083 12085
+ 17 11577
+ 11555 25
= 12087 12088
spec 11174 11533 11175
spec 12089 12043 12090
subst 12058 12060 11958 12086 12091
refl 12054
law 12093
subst 12057 12053 11958 12092 12094
+ 17 11570
+ 4028 25
= 12096 12097
spec 11174 64 11175
spec 12098 12044 12099
subst 12052 12054 11959 12095 12100
+ 4265 12036
+ 5 12102
+ 1916 12039
+ 17 12104
= 12105 25
= 12104 1
+ 4265 12035
+ 64 12108
+ 1916 12038
+ 4028 12110
= 12111 11570
= 12110 1
+ 4265 11713
+ 11533 12114
+ 1916 11715
+ 11555 12116
= 12117 11577
= 12116 1
+ 4265 11537
+ 11534 12120
+ 1916 11558
+ 4935 12122
= 12123 11584
spec 11608 11537 11609
refl 12121
law 12126
subst 12124 12120 12042 12125 12127
+ 1916 11584
+ 4935 11606
= 12129 12130
+ 4938 8
+ 4938 1
+ 5 12133
= 12132 12134
all 12135
spec 34 4265 1890
spec 12136 11534 12137
spec 12131 11537 12138
subst 12119 12121 12043 12128 12139
refl 12115
law 12141
subst 12118 12114 12043 12140 12142
+ 1916 11577
+ 11555 11606
= 12144 12145
spec 12136 11533 12137
spec 12146 11713 12147
subst 12113 12115 12044 12143 12148
refl 12109
law 12150
subst 12112 12108 12044 12149 12151
+ 1916 11570
+ 4028 11606
= 12153 12154
spec 12136 64 12137
spec 12155 12035 12156
subst 12107 12109 12045 12152 12157
refl 12103
law 12159
subst 12106 12102 12045 12158 12160
+ 11961 1
+ 17 11606
= 12162 12163
spec 10834 4265 10835
spec 12164 12036 12165
subst 12041 12103 12046 12161 12166
subst 12041 12046 11959 12101 12167
* 51 11594
* 12028 11594
+ 12169 12170
* 51 11961
* 12031 11961
+ 12172 12173
= 12174 1
+ 11594 12170
+ 11961 12173
= 12177 12162
= 12173 1
+ 11533 11537
+ 11914 12180
+ 11555 11558
+ 11916 12182
= 12183 1
+ 11534 12180
+ 64 12185
+ 4935 12182
+ 4028 12187
= 12188 11570
+ 4935 11577
+ 11555 11584
= 12190 12191
+ 11645 1
+ 5 12193
= 11648 12194
all 12195
spec 34 11534 1890
spec 12196 11533 12197
spec 12192 11537 12198
refl 12186
law 12200
subst 12189 12185 12035 12199 12201
spec 11919 12180 11920
subst 12184 12186 12036 12202 12203
* 1048 11594
+ 11924 12205
* 5 11961
* 4941 11961
+ 12207 12208
= 12209 1
+ 11914 12205
+ 11916 12208
= 12212 11917
= 12208 1
* 1048 5
* 1048 4265
+ 12215 12216
* 4941 17
* 4941 1916
+ 12218 12219
= 12220 1
+ 11533 12216
+ 11555 12219
= 12223 11577
= 12219 1
* 117 4265
* 1 12226
* 132 1916
* 5 12228
= 12229 59
= 12228 1
* 426 117
* 4925 132
= 12233 2685
refl 12232
law 12235
subst 12234 426 4265 11933 12236
= 1 12233
* 4925 1
* 132 331
= 12239 12240
spec 4973 17 4974
spec 12241 117 12242
subst 12238 12232 12226 12243 12236
subst 12231 12232 11768 12237 12244
subst 12231 11768 11536 11779 12245
refl 12227
law 12247
subst 12230 12226 11536 12246 12248
spec 5769 4265 5771
subst 12225 12227 11537 12249 12250
refl 12222
law 12252
subst 12224 12216 11537 12251 12253
+ 1 12219
= 12220 12255
= 12218 1
* 1 153
* 5 151
= 12259 59
refl 12258
law 12261
subst 12260 153 4946 4962 12262
spec 5769 5 5771
subst 12257 12258 11533 12263 12264
refl 12217
law 12266
subst 12256 12215 11533 12265 12267
subst 12221 12222 12180 12254 12268
* 4941 25
+ 12218 5767
= 12270 12271
* 4943 8
* 4943 5
* 4943 1
+ 12274 12275
= 12273 12276
all 12277
spec 74 1048 1890
spec 12278 5 12279
spec 12272 4265 12280
subst 12214 12217 12180 12269 12281
refl 12211
law 12283
subst 12213 12205 12180 12282 12284
+ 1 12208
= 12209 12286
refl 12206
law 12288
subst 12287 11924 11914 11929 12289
subst 12210 12211 12181 12285 12290
* 12031 1
+ 59 5767
= 12292 12293
spec 79 1048 11005
spec 12294 11594 12295
subst 12179 12206 12181 12291 12296
subst 12179 12181 12036 12204 12297
refl 12176
law 12299
subst 12178 12170 12036 12298 12300
+ 1 12173
= 12174 12302
= 12172 1
* 51 4265
+ 238 12305
* 51 1916
+ 6567 12307
= 12308 1
+ 5 12305
+ 17 12307
= 12311 25
spec 56 4265 1890
refl 12310
law 12314
subst 12312 12305 4265 12313 12315
+ 1 12307
= 12308 12317
spec 56 5 1890
refl 12306
law 12320
subst 12318 238 5 12319 12321
subst 12309 12310 11594 12316 12322
* 51 25
+ 6567 55
= 12324 12325
* 51 8
+ 238 55
= 12327 12328
all 12329
spec 74 51 1890
spec 12330 5 12331
spec 12326 4265 12332
subst 12304 12306 11594 12323 12333
refl 12171
law 12335
subst 12303 12169 11594 12334 12336
subst 12175 12176 12037 12301 12337
* 12032 1
+ 55 12292
= 12339 12340
spec 11094 12028 11095
spec 12341 11594 12342
subst 12034 12171 12037 12338 12343
subst 12034 12037 11959 12168 12344
* 12029 522
* 12032 11529
= 12347 12339
refl 12346
law 12349
subst 12348 522 11594 11937 12350
* 1 11529
= 11530 12352
= 743 1
+ 12028 51
+ 12031 51
= 12356 1
+ 51 1048
+ 1 12358
+ 5 309
+ 51 8
= 12360 12361
spec 34 1 1890
spec 33 51 12363
spec 12362 1048 12364
+ 1048 51
+ 1 12366
+ 4941 51
+ 5 12368
= 12369 8
+ 4941 1
+ 1 4941
= 12371 12372
spec 15 1048 1890
spec 12373 51 12374
refl 12367
law 12376
subst 12370 12366 12358 12375 12377
+ 12031 1
+ 5 12371
= 12379 12380
spec 22 1048 10876
spec 12381 51 12382
subst 12357 12367 12359 12378 12383
subst 12357 12359 12029 12365 12384
s 12028
= 1 12356
+ 12028 0
s 12388
+ 12031 0
s 12390
= 12391 198
add0 12028
law 12393
refl 12389
law 12395
subst 12392 12388 12028 12394 12396
addS 12028 0
law 12398
subst 12357 12389 12386 12397 12399
refl 12355
law 12401
subst 12387 12355 12386 12400 12402
= 743 198
= 645 1
* 5833 1
* 5889 5
= 12407 1
+ 55 331
+ 238 2564
= 12410 1
+ 1 331
+ 5 2564
= 12413 8
refl 12412
law 12415
subst 12414 331 1048 5774 12416
+ 1 2564
= 12410 12418
refl 12409
law 12420
subst 12419 55 1 1915 12421
subst 12411 12412 12028 12417 12422
* 5889 1
+ 55 1418
= 12424 12425
spec 11094 117 11095
spec 12426 1 12427
subst 12408 12409 12028 12423 12428
= 645 64
refl 381
law 12431
subst 12430 376 5833 11907 12432
subst 12405 12406 12028 12429 12433
refl 521
law 12435
subst 12404 381 12028 12434 12436
subst 12354 12386 12355 12403 12437
subst 12354 12355 12029 12385 12438
refl 523
law 12440
subst 12353 521 12029 12439 12441
subst 12027 12346 12030 12351 12442
subst 12027 12030 11959 12345 12443
refl 524
law 12445
subst 12026 523 11959 12444 12446
subst 11532 11960 11543 12025 12447
subst 11532 11543 528 11955 12448
gen 12449
gen 12450
gen 12451
gen 12452
mp 533 11528 12453
intro 12454
imp 500 10297
all 12456
imp 12457 89
all 12458
imp 12459 89
imp 209 12460
all 12461
spec 12461 1 1890
spec 97 1 1890
mp 97 12463 12464
intro 12465
imp 380 10297
all 12467
imp 12468 89
all 12469
imp 12470 89
imp 456 12471
imp 12461 12472
all 12473
= 7 0
imp 12475 89
all 12476
imp 12477 89
imp 12478 511
all 12479
imp 12480 89
all 12481
imp 12482 89
imp 102 12483
ind 12461
* 6 117
s 12486
* 12487 1
* 258 0
s 12489
= 12488 12490
imp 12491 89
all 12492
imp 12493 89
imp 12478 12494
all 12495
spec 12481 0 1890
spec 186 1 1890
imp 102 191
imp 256 12499
= 742 17
imp 12501 89
all 12502
imp 12503 89
imp 113 6678
imp 12504 12505
all 12506
spec 130 198 1890
spec 12507 0 12508
spec 12500 1 12509
mp 12478 12510 1890
mp 102 12511 2576
mp 185 12498 12512
intro 12513
dne 12514
intro 12515
gen 12516
mp 12496 12497 12517
intro 12518
intro 12519
mp 12484 12485 12520
spec 9491 5 9492
mp 107 12522 9494
mp 456 12523 1890
mp 209 1890 12524
= 7 638
imp 12526 89
all 12527
imp 12528 89
* 8972 17
s 12530
= 10307 12531
imp 12532 89
all 12533
imp 12534 89
imp 12529 12535
all 12536
imp 12537 89
all 12538
imp 12539 89
* 461 5
= 12541 10503
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
= 118 117
imp 12548 89
all 12549
imp 12550 89
* 591 5
= 12552 10514
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 10288 12559
imp 10442 12560
imp 8970 12561
imp 8967 12562
imp 8529 3253
imp 322 12564
all 12565
* 762 5
s 10539
= 12567 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 456 12575
imp 9097 12576
imp 12566 12577
imp 9016 12578
all 12579
= 309 596
imp 12581 89
all 12582
imp 12583 89
imp 441 3309
imp 322 12585
all 12586
* 795 5
* 8238 1
s 12589
= 12588 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 456 12597
imp 452 12598
imp 12587 12599
imp 12584 12600
all 12601
all 12602
spec 477 117 1890
spec 12603 17 12604
spec 12580 17 12605
spec 12563 5 12606
mp 437 12607 1890
mp 448 12608 1890
spec 97 17 1890
mp 12551 12609 12610
mp 817 12611 1890
= 7 640
imp 12613 89
all 12614
imp 12615 89
* 10644 17
s 12617
= 10676 12618
imp 12619 89
all 12620
imp 12621 89
imp 12616 12622
all 12623
imp 12624 89
all 12625
imp 12626 89
= 7 866
imp 12628 89
all 12629
imp 12630 89
* 9241 1
* 9272 17
s 12633
= 12632 12634
imp 12635 89
all 12636
imp 12637 89
imp 12631 12638
all 12639
imp 12640 89
all 12641
imp 12642 89
* 132 12618
+ 12644 17
* 10644 12645
s 12646
= 10676 12647
imp 12648 89
all 12649
imp 12650 89
imp 12616 12651
all 12652
* 17 10503
+ 12654 1
spec 12641 12655 1890
* 795 1
= 12657 5
imp 12658 89
all 12659
imp 12660 89
s 10753
* 10356 12662
* 117 12662
+ 12664 5
* 8972 12665
s 12666
= 1 12647
* 10644 1
s 12669
* 132 12670
+ 12671 1
* 10644 12672
s 12673
* 10646 12670
= 12674 12675
* 9272 1
s 12677
* 5 12678
+ 12679 1
* 9272 12680
s 12681
* 9272 5
s 12683
* 12684 12678
= 12682 12685
all 12686
spec 488 8972 1890
spec 12687 117 12688
spec 12676 5 12689
refl 12667
law 12691
subst 12668 12667 12663 12690 12692
imp 2092 89
* 10646 12618
= 10676 12695
imp 12696 89
all 12697
imp 12698 89
* 9272 272
s 12700
= 12657 12701
imp 12702 89
all 12703
imp 12704 89
* 12701 5
= 12657 12706
imp 12707 89
all 12708
imp 12709 89
imp 12705 12710
= 10596 17
imp 12712 89
all 12713
imp 12714 89
= 10596 69
imp 12716 89
all 12717
imp 12718 89
imp 12715 12719
all 12720
* 198 589
s 12722
spec 342 12723 1890
spec 12721 10356 12724
spec 12711 12662 12725
= 7 272
imp 12727 89
all 12728
imp 12729 89
= 12632 12701
imp 12731 89
all 12732
imp 12733 89
imp 10673 12734
spec 12735 1 1890
spec 214 132 10240
spec 345 1 1890
spec 344 132 12738
mp 12616 12739 1890
mp 3230 12737 12740
mp 12694 12741 1890
mp 12730 12736 12742
mp 10680 12726 12743
mp 12699 1890 12744
intro 12745
* 9272 117
s 12747
* 12701 12748
= 12632 12749
imp 12750 89
all 12751
imp 12752 89
subst 2394 1 132 1890 2396
* 866 767
s 12755
* 12756 1
= 12757 5
imp 12758 89
all 12759
imp 12760 89
* 12662 10356
= 1 12695
* 10646 1
* 1 10646
= 12764 12765
spec 66 10356 1890
spec 12766 12662 12767
refl 12663
law 12769
subst 12763 12663 12762 12768 12770
* 8208 1
= 12772 12618
imp 12773 89
all 12774
imp 12775 89
= 12757 12748
imp 12777 89
all 12778
imp 12779 89
* 12748 5
= 12757 12781
imp 12782 89
all 12783
imp 12784 89
imp 12780 12785
* 1286 800
s 12787
* 12788 1
= 12789 17
imp 12790 89
all 12791
imp 12792 89
= 12789 69
imp 12794 89
all 12795
imp 12796 89
imp 12793 12797
all 12798
spec 342 8179 1890
spec 12799 12662 12800
spec 12786 10356 12801
* 8179 17
= 12803 12662
spec 12774 17 1890
mp 12804 12805 1890
intro 12806
mp 12776 12802 12807
subst 12761 12762 12663 12771 12808
subst 12753 132 1 12754 12809
mp 12699 1890 12810
intro 12811
mp 12694 12746 12812
intro 12813
dne 12814
subst 12661 12663 12667 12693 12815
intro 12816
gen 12817
mp 12653 12656 12818
intro 12819
mp 12643 1890 12820
intro 12821
gen 12822
mp 12544 1890 12823
intro 12824
dne 12825
mp 12627 1890 12826
intro 12827
gen 12828
mp 12547 12612 12829
intro 12830
dne 12831
mp 12540 1890 12832
intro 12833
gen 12834
mp 12459 12525 12835
intro 12836
dne 12837
intro 12838
intro 12839
gen 12840
mp 12474 12521 12841
mp 12462 12466 12842
intro 12843
intro 12844
gen 12845
gen 12846
mp 520 12455 12847
intro 12848
s 153
* 17 12850
+ 12851 5
* 117 12852
s 12853
= 12854 1
* 17 17
* 5 12856
* 1 12857
+ 1369 4028
+ 12858 12859
+ 51 12860
s 426
* 12862 12850
= 1 12863
= 12863 1
+ 51 4028
+ 51 1369
* 12866 12867
+ 51 4265
+ 51 4946
* 12869 12870
= 12871 1
+ 12858 4028
+ 12867 12873
* 5 11536
+ 12875 4265
+ 12870 12876
= 12877 1
+ 1369 12873
+ 51 12879
+ 4946 12876
+ 51 12881
= 12882 309
+ 12875 1
+ 4946 12884
+ 4946 1
+ 12875 12886
= 12885 12887
+ 4927 8
+ 4927 1
+ 5 12890
= 12889 12891
all 12892
spec 34 1369 1890
spec 12893 12858 12894
spec 12888 4028 12895
refl 12880
law 12897
subst 12883 12879 12860 12896 12898
+ 12870 1
+ 51 12886
= 12900 12901
+ 11090 1
= 12903 12361
all 12904
spec 23 51 1890
spec 12905 1369 12906
spec 12902 12873 12907
subst 12878 12880 12861 12899 12908
* 51 12867
* 4028 12867
+ 12910 12911
* 51 12870
* 4265 12870
+ 12913 12914
= 12915 1
+ 12867 12911
+ 12870 12914
= 12918 12900
= 12914 1
+ 4028 12858
+ 4265 1
+ 1 4265
= 12922 12923
spec 15 4028 1890
spec 12924 12858 12925
* 4028 1369
+ 11837 12927
* 4265 51
* 4265 4946
+ 12929 12930
= 12931 1
+ 4028 12927
+ 4265 12930
= 12934 12922
= 12930 1
* 1 12856
* 5 12937
* 5 11535
* 17 12939
= 12940 1
* 64 12856
spec 11846 12856 11847
* 59 12856
* 69 11535
* 1 11535
= 12945 12946
= 70 1369
spec 66 5 1890
spec 12948 1 12949
refl 12944
law 12951
subst 12947 59 64 12950 12952
= 1 12945
spec 4954 1 4955
spec 84 12856 12955
subst 12954 12944 12938 12956 12952
subst 12941 12944 12942 12953 12957
subst 12941 12942 12858 12943 12958
* 17 1369
* 5 12960
* 117 4946
* 17 12962
= 12963 70
= 12962 1
* 1369 17
* 4946 1
* 5 331
= 12967 12968
spec 85 17 5770
spec 12969 17 12970
* 70 17
* 153 117
= 12973 1048
= 331 1048
spec 66 17 1890
spec 12975 1 12976
refl 12972
law 12978
subst 12974 70 1369 12977 12979
= 1 12973
spec 11776 1 11777
spec 4953 17 12982
subst 12981 12972 12960 12983 12979
subst 12965 12972 12966 12980 12984
subst 12965 12966 12937 12971 12985
refl 12961
law 12987
subst 12964 12960 12937 12986 12988
* 17 331
= 11864 12990
spec 4954 17 4955
spec 12991 1369 12992
subst 12936 12961 12938 12989 12993
subst 12936 12938 12858 12959 12994
refl 12933
law 12996
subst 12935 12927 12858 12995 12997
+ 1 12930
= 12931 12999
spec 53 4028 1890
refl 12928
law 13002
subst 13000 11837 4028 13001 13003
subst 12932 12933 12921 12998 13004
* 4265 309
+ 12929 11864
= 13006 13007
* 1916 8
+ 4937 11773
= 13009 13010
all 13011
spec 74 4028 1890
spec 13012 51 13013
spec 13008 1369 13014
subst 12920 12928 12921 13005 13015
subst 12920 12921 12873 12926 13016
refl 12917
law 13018
subst 12919 12911 12873 13017 13019
+ 1 12914
= 12915 13021
= 12913 1
* 51 51
* 51 1369
+ 13024 13025
* 51 4946
+ 13024 13027
= 13028 1
+ 51 13025
+ 51 13027
= 13031 309
spec 56 1369 1890
refl 13030
law 13034
subst 13032 13025 1369 13033 13035
+ 1 13027
= 13028 13037
spec 56 51 1890
refl 13026
law 13040
subst 13038 13024 51 13039 13041
subst 13029 13030 12867 13036 13042
* 51 309
+ 13024 55
= 13044 13045
spec 12330 51 12331
spec 13046 1369 13047
subst 13023 13026 12867 13043 13048
refl 12912
law 13050
subst 13022 12910 12867 13049 13051
subst 12916 12917 12874 13020 13052
* 12869 1
+ 55 11864
= 13054 13055
spec 11094 4028 11095
spec 13056 12867 13057
subst 12872 12912 12874 13053 13058
subst 12872 12874 12861 12909 13059
* 12866 479
* 12869 12850
= 13062 13054
= 12850 1
+ 1369 51
+ 1 4946
= 12886 13066
spec 15 1369 1890
spec 13067 51 13068
s 1369
+ 4946 51
= 1 13071
= 13071 1
+ 1369 0
s 13074
+ 4946 0
s 13076
= 13077 198
add0 1369
law 13079
refl 13075
law 13081
subst 13078 13074 1369 13080 13082
addS 1369 0
law 13084
subst 13073 13075 13070 13083 13085
refl 13065
law 13087
subst 13072 13065 13070 13086 13088
= 12850 198
refl 479
law 13091
subst 13090 70 1369 12977 13092
subst 13064 13070 13065 13089 13093
subst 13064 13065 12867 13069 13094
refl 13061
law 13096
subst 13063 479 12867 13095 13097
* 1 12850
= 12863 13099
= 12862 1
+ 4028 51
spec 12924 51 12925
s 4028
+ 4265 51
= 1 13105
= 13105 1
+ 4028 0
s 13108
+ 4265 0
s 13110
= 13111 198
add0 4028
law 13113
refl 13109
law 13115
subst 13112 13108 4028 13114 13116
addS 4028 0
law 13118
subst 13107 13109 13104 13117 13119
refl 13102
law 13121
subst 13106 13102 13104 13120 13122
= 12862 198
spec 12975 5 12976
refl 484
law 13126
subst 13124 69 4028 13125 13127
subst 13101 13104 13102 13123 13128
subst 13101 13102 12866 13103 13129
refl 485
law 13131
subst 13100 484 12866 13130 13132
subst 12865 13061 12868 13098 13133
subst 12865 12868 12861 13060 13134
subst 12864 485 12861 13135 13132
+ 12860 51
+ 4946 4265
+ 12875 13138
+ 13139 51
= 13140 1
+ 51 12859
+ 12858 13142
+ 12875 309
+ 51 12884
= 13144 13145
* 17 11557
+ 13147 8
+ 13147 1
+ 5 13149
= 13148 13150
all 13151
spec 34 12858 1890
spec 13152 51 13153
spec 13146 12859 13154
+ 12859 51
+ 12858 13156
+ 13138 51
+ 12875 13158
= 13159 12884
= 13158 1
+ 1369 12866
+ 4946 309
= 13163 12901
spec 12893 51 12894
spec 13164 4028 13165
+ 1369 13102
+ 4946 13105
= 13168 12886
refl 13167
law 13170
subst 13169 13102 12866 13103 13171
+ 13138 1
+ 4946 12922
= 13173 13174
+ 4927 5
+ 13176 1
= 13177 12889
all 13178
spec 23 1369 1890
spec 13179 4028 13180
spec 13175 51 13181
subst 13161 13167 13162 13172 13182
subst 13161 13162 13142 13166 13183
refl 13157
law 13185
subst 13160 13156 13142 13184 13186
+ 13139 1
+ 12875 13173
= 13188 13189
+ 13147 5
+ 13191 1
= 13192 13148
all 13193
spec 23 12858 1890
spec 13194 12859 13195
spec 13190 51 13196
subst 13141 13157 13143 13187 13197
subst 13141 13143 12861 13155 13198
s 12860
= 1 13140
+ 12860 0
s 13202
+ 13139 0
s 13204
= 13205 198
add0 12860
law 13207
refl 13203
law 13209
subst 13206 13202 12860 13208 13210
addS 12860 0
law 13212
subst 13141 13203 13200 13211 13213
refl 13137
law 13215
subst 13201 13137 13200 13214 13216
= 12854 198
= 12853 1
* 1 4028
+ 13220 5
+ 1 13221
* 17 13222
* 5 4265
+ 13224 17
+ 5 13225
* 117 13226
= 13227 1
* 17 13221
+ 70 13229
* 117 13225
+ 153 13231
= 13232 1
+ 1369 13229
+ 4946 13231
= 13235 12886
= 13231 1
* 17 13220
+ 13238 69
* 117 13224
+ 13240 426
= 13241 1
+ 12858 69
+ 12875 426
= 13244 12884
refl 13243
law 13246
subst 13245 69 4028 13125 13247
+ 1 426
= 13241 13249
= 13240 1
* 17 4028
* 1 13252
* 5 12226
= 13254 59
= 12226 1
* 4028 17
spec 12991 17 12992
* 69 17
= 12232 1048
refl 13259
law 13261
subst 13260 69 4028 13125 13262
= 1 12232
* 117 70
= 1225 13265
spec 11776 5 11777
spec 13266 17 13267
subst 13264 13259 13252 13268 13262
subst 13256 13259 13257 13263 13269
subst 13256 13257 12857 13258 13270
refl 13253
law 13272
subst 13255 13252 12857 13271 13273
* 1369 4028
spec 12969 4028 12970
* 70 4028
* 153 4265
= 13278 11534
refl 13277
law 13280
subst 13279 70 1369 12977 13281
= 1 13278
spec 4953 4028 12982
subst 13283 13277 13238 13284 13281
subst 13251 13277 13275 13282 13285
subst 13251 13275 13253 13276 13286
subst 13251 13253 12858 13274 13287
refl 13239
law 13289
subst 13250 13238 12858 13288 13290
subst 13242 13243 12873 13248 13291
+ 13224 1
* 117 13293
+ 13240 331
= 13294 13295
spec 11746 13220 11747
spec 13296 5 13297
subst 13237 13239 12873 13292 13298
refl 13234
law 13300
subst 13236 13229 12873 13299 13301
+ 1 13231
= 13232 13303
refl 13230
law 13305
subst 13304 70 1369 12977 13306
subst 13233 13234 12879 13302 13307
spec 11746 1 11747
spec 10943 13221 13309
subst 13228 13230 12879 13308 13310
subst 13228 12879 12860 12896 13311
= 12853 331
= 12852 1
+ 13221 1
+ 13225 5
= 13316 1
+ 13220 13
+ 13224 8
+ 5 13293
= 13319 13320
* 17 1916
+ 13322 8
+ 13322 1
+ 5 13324
= 13323 13325
all 13326
spec 34 13220 1890
spec 13327 1 13328
spec 13321 5 13329
+ 13220 8
+ 13224 18
= 13332 13293
refl 13331
law 13334
subst 13333 8 13 11132 13335
+ 13225 1
+ 13224 25
= 13337 13338
+ 13322 5
+ 13340 1
= 13341 13323
all 13342
spec 23 13220 1890
spec 13343 5 13344
spec 13339 1 13345
subst 13317 13331 13318 13336 13346
subst 13317 13318 13222 13330 13347
= 12852 13
= 12851 1
* 5 12867
* 17 12870
= 13352 1
+ 5 13220
spec 10266 13220 10267
* 5 1369
+ 10927 13356
* 17 4946
+ 10930 13358
= 13359 1
+ 5 13356
+ 17 13358
= 13362 25
= 13358 1
* 64 17
spec 11846 17 11847
* 59 17
* 69 117
= 13368 1048
refl 13367
law 13370
subst 13369 59 64 12950 13371
= 1 13368
spec 84 17 12955
subst 13373 13367 13356 13374 13371
subst 13364 13367 13365 13372 13375
subst 13364 13365 13220 13366 13376
refl 13361
law 13378
subst 13363 13356 13220 13377 13379
+ 1 13358
= 13359 13381
refl 13357
law 13383
subst 13382 10927 5 5581 13384
subst 13360 13361 13354 13380 13385
spec 10959 1369 10960
subst 13353 13357 13354 13386 13387
subst 13353 13354 13221 13355 13388
= 12851 70
refl 480
law 13391
subst 13390 479 12867 13095 13392
subst 13350 13351 13221 13389 13393
refl 481
law 13395
subst 13349 480 13221 13394 13396
subst 13314 13315 13222 13348 13397
refl 482
law 13399
subst 13313 481 13222 13398 13400
subst 13219 13223 12860 13312 13401
refl 483
law 13403
subst 13218 482 12860 13402 13404
subst 12855 13200 13137 13217 13405
subst 12855 13137 12861 13199 13406
subst 12855 12861 485 13136 13407
gen 13408
gen 13409
gen 13410
mp 489 12849 13411
intro 13412
* 7555 5
* 8179 1
s 13415
= 13414 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
= 58 272
imp 13424 89
all 13425
spec 8969 198 1890
spec 313 1 1890
mp 313 13427 13428
= 118 132
imp 13430 89
all 13431
imp 13432 89
imp 712 191
imp 8820 13434
spec 12507 17 12508
spec 13435 117 13436
+ 198 5
= 13438 17
spec 498 5 1890
+ 6 17
= 13441 1
+ 51 13
+ 173 5
= 1 13444
= 13444 1
+ 5831 5
= 13447 1
+ 51 18
= 13449 309
refl 12361
law 13451
subst 13450 8 13 11132 13452
+ 5831 1
+ 51 25
= 13454 13455
spec 12905 5 12906
spec 13456 1 13457
subst 13448 12361 13443 13453 13458
= 13444 13
= 173 1
+ 5 51
spec 10266 51 10267
= 1 5859
= 5859 1
+ 5 0
s 13466
= 5867 198
add0 5
law 13469
refl 13467
law 13471
subst 13468 13466 5 13470 13472
addS 5 0
law 13474
subst 13465 13467 6 13473 13475
refl 13462
law 13477
subst 13464 13462 6 13476 13478
subst 13461 13462 11090 13463 13479
refl 7
law 13481
subst 13460 6 11090 13480 13482
subst 13446 12903 13443 13459 13483
subst 13445 7 13443 13484 13482
+ 309 5
spec 12905 1 12906
spec 12904 5 13487
= 13441 42
= 6 1
+ 1 51
spec 15 1 1890
spec 14 51 13492
= 1 13462
= 13462 1
+ 1 0
s 13496
= 13467 198
add0 1
law 13499
refl 13497
law 13501
subst 13498 13496 1 13500 13502
addS 1 0
law 13504
subst 13495 13497 198 13503 13505
refl 13491
law 13507
subst 13494 13491 198 13506 13508
subst 13490 13491 309 13493 13509
refl 13438
law 13511
subst 13489 198 309 13510 13512
subst 13442 13486 13443 13488 13513
subst 13442 13443 7 13485 13514
subst 13442 7 17 1890 13515
mp 13439 13440 13516
intro 13517
mp 500 13437 13518
mp 13433 13519 1890
mp 10288 13429 13520
* 9119 5
s 12772
= 13522 13523
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
* 7555 1
* 7554 7554
* 7554 13532
s 13533
= 13531 13534
imp 13535 89
all 13536
= 309 7554
imp 13538 89
all 13539
imp 13540 89
spec 424 457 1890
= 309 645
imp 13543 89
all 13544
imp 13545 89
imp 322 13546
imp 10450 13547
spec 329 173 1890
spec 13548 272 13549
mp 10446 13550 10481
mp 9016 13551 1890
mp 13541 13542 13552
* 640 767
s 13554
* 13555 5
s 12757
= 13556 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
* 638 17
* 638 9118
* 13565 13566
+ 13567 5
* 9119 13568
= 13569 13523
imp 13570 89
all 13571
imp 13572 89
* 376 7554
* 5163 13574
+ 13575 1
spec 13562 13576 1890
* 7555 13576
* 8179 13575
s 13579
= 13578 13580
spec 13571 13575 1890
= 13569 1
* 7555 13575
+ 13584 13531
* 9119 13567
+ 13586 13522
= 13587 1
+ 13584 13534
* 9118 9118
* 9118 13590
s 13591
+ 13586 13592
= 13593 1
* 590 13575
s 13595
+ 13584 13596
* 8117 13567
s 13598
+ 13586 13599
= 13600 1
+ 7555 590
* 13602 13575
s 13603
+ 9119 8117
* 13605 13567
s 13606
* 1 13567
s 13608
= 13607 13609
= 1 8208
= 8208 1
+ 376 173
* 13613 589
s 13614
+ 638 376
* 13616 596
s 13617
= 13618 1
+ 7554 590
s 13620
= 1 13605
+ 9119 1
+ 9118 1
s 13624
= 13623 13625
spec 11 7554 1890
spec 13626 590 13627
refl 13602
law 13629
subst 13622 13602 13621 13628 13630
= 13618 198
* 13616 1
+ 648 381
= 13633 13634
+ 640 5
* 13636 1
+ 9720 59
= 13637 13638
all 13639
spec 80 376 1890
spec 13640 173 13641
spec 13635 589 13642
refl 13615
law 13644
subst 13632 13614 13620 13643 13645
subst 13619 13621 13602 13631 13646
s 5663
= 8208 13648
+ 376 17
s 13650
= 1 13616
addS 376 17
law 13653
refl 13613
law 13655
subst 13652 13613 13651 13654 13656
= 640 198
+ 638 117
= 1 13659
refl 13650
law 13661
subst 13660 13650 132 1890 13662
refl 638
law 13664
subst 13658 132 13650 13663 13665
subst 11101 13651 13613 13657 13666
refl 8179
law 13668
subst 13649 638 13613 13667 13669
subst 13612 13615 13602 13647 13670
subst 13611 8179 13602 13671 13669
refl 13604
law 13673
subst 13610 13602 8179 13672 13674
+ 13584 13595
s 13676
+ 13586 13598
s 13678
= 13679 198
= 1 13606
* 13605 1
* 9119 1
* 8117 1
+ 13683 13684
= 13682 13685
+ 13555 5
* 13687 1
* 13555 1
+ 13689 59
= 13688 13690
all 13691
spec 80 7555 1890
spec 13692 590 13693
spec 13686 13575 13694
refl 13603
law 13696
subst 13681 13603 13676 13695 13697
refl 13677
law 13699
subst 13680 13676 13603 13698 13700
addS 13584 13595
law 13702
subst 13601 13677 13604 13701 13703
subst 13601 13604 13580 13675 13704
+ 13586 198
= 13593 13706
= 1 13598
= 13598 1
* 173 5163
* 589 13574
* 13710 13711
* 596 13566
* 1 13713
= 13714 13591
* 376 13565
= 1 13716
= 13716 1
* 173 5
* 376 13719
* 376 17
* 638 13721
= 13722 648
refl 13720
law 13724
subst 13723 13719 589 1890 13725
+ 13224 4946
+ 4028 13727
+ 5 13728
= 1 13722
= 13722 1
+ 5 4028
* 5833 13732
* 5889 11538
= 13734 1
+ 13732 13727
+ 11538 1
+ 17 12922
= 13737 13738
spec 10834 4028 10835
spec 13739 13727 13740
* 51 13732
* 117 13732
+ 13742 13743
* 51 11538
* 132 11538
+ 13745 13746
= 13747 1
+ 13732 13743
+ 11538 13746
= 13750 13737
= 13746 1
+ 4946 13224
+ 1 4927
= 12890 13754
spec 15 4946 1890
spec 13755 13224 13756
* 117 4028
+ 153 13758
* 132 4265
+ 151 13760
= 13761 1
+ 4946 13758
+ 4927 13760
= 13764 12890
= 13760 1
* 5 426
* 17 4925
= 13768 70
refl 13767
law 13770
subst 13769 426 4265 11933 13771
* 4946 17
spec 4950 17 4956
* 153 17
* 151 117
= 13776 1048
refl 13775
law 13778
subst 13777 153 4946 4962 13779
= 1 13776
spec 4968 17 4975
subst 13781 13775 13758 13782 13779
subst 13766 13775 13773 13780 13783
subst 13766 13773 13767 13774 13784
subst 13766 13767 13224 13772 13785
refl 13763
law 13787
subst 13765 13758 13224 13786 13788
+ 1 13760
= 13761 13790
refl 13759
law 13792
subst 13791 153 4946 4962 13793
subst 13762 13763 13753 13789 13794
* 132 25
+ 151 1418
= 13796 13797
* 272 8
+ 4969 1273
= 13799 13800
all 13801
spec 74 117 1890
spec 13802 5 13803
spec 13798 4028 13804
subst 13752 13759 13753 13795 13805
subst 13752 13753 13727 13757 13806
refl 13749
law 13808
subst 13751 13743 13727 13807 13809
+ 1 13746
= 13747 13811
= 13745 1
* 51 4028
+ 238 13814
+ 6567 12305
= 13816 1
+ 5 13814
+ 17 12305
= 13819 25
spec 56 4028 1890
refl 13818
law 13822
subst 13820 13814 4028 13821 13823
+ 1 12305
= 13816 13825
refl 13815
law 13827
subst 13826 238 5 12319 13828
subst 13817 13818 13732 13824 13829
spec 12326 4028 12332
subst 13813 13815 13732 13830 13831
refl 13744
law 13833
subst 13812 13742 13732 13832 13834
subst 13748 13749 13736 13810 13835
spec 12426 13732 12427
subst 13735 13744 13736 13836 13837
subst 13735 13736 13729 13741 13838
* 5833 13719
* 5889 13721
= 13841 12424
= 13721 1
* 5831 5
* 5833 17
= 13845 1
+ 238 69
+ 6567 426
= 13848 1
+ 5 69
+ 17 426
= 13851 25
refl 13850
law 13853
subst 13852 69 4028 13125 13854
= 13848 13249
refl 13847
law 13857
subst 13856 238 5 12319 13858
subst 13849 13850 13732 13855 13859
= 12406 12409
spec 11094 17 11095
spec 13861 5 13862
subst 13846 13847 13732 13860 13863
= 13721 1369
refl 13719
law 13866
subst 13865 173 5831 5879 13867
subst 13843 13844 13732 13864 13868
refl 13840
law 13870
subst 13842 13719 13732 13869 13871
* 1 13721
= 13722 13873
subst 13874 376 5833 11907 13725
subst 13731 13840 13733 13872 13875
subst 13731 13733 13729 13839 13876
subst 13730 13720 13729 13877 13725
+ 5 4946
* 5831 13879
+ 17 4927
* 5833 13881
= 13882 1
+ 4028 13224
+ 13879 13884
+ 4265 13322
+ 13881 13886
= 13887 1
+ 4946 13884
+ 5 13889
+ 4927 13886
+ 17 13891
= 13892 25
= 13891 1
+ 4028 13753
+ 4927 13322
+ 4265 13896
= 13897 12922
refl 13895
law 13899
subst 13898 13753 13727 13757 13900
+ 4927 12922
+ 4265 12890
= 13902 13903
+ 874 8
+ 874 1
+ 5 13906
= 13905 13907
all 13908
spec 34 4946 1890
spec 13909 4028 13910
spec 13904 13224 13911
subst 13894 13895 13728 13901 13912
refl 13890
law 13914
subst 13893 13889 13728 13913 13915
+ 13881 1
+ 17 12890
= 13917 13918
spec 10834 4946 10835
spec 13919 13884 13920
subst 13888 13890 13729 13916 13921
* 51 13879
* 17 13879
+ 13923 13924
* 51 13881
* 117 13881
+ 13926 13927
= 13928 1
+ 13879 13924
+ 13881 13927
= 13931 13917
= 13927 1
+ 69 13358
* 117 4927
+ 426 13935
= 13936 1
+ 4028 13358
+ 4265 13935
= 13939 12922
= 13935 1
* 4028 117
spec 12991 117 12992
* 426 132
= 13944 2685
refl 13368
law 13946
subst 13945 69 4028 13125 13947
= 1 13944
spec 13266 117 13267
subst 13949 13368 13358 13950 13947
subst 13941 13368 13942 13948 13951
subst 13941 13942 13224 13943 13952
refl 13938
law 13954
subst 13940 13358 13224 13953 13955
+ 1 13935
= 13936 13957
refl 13934
law 13959
subst 13958 69 4028 13125 13960
subst 13937 13938 13884 13956 13961
* 117 25
+ 426 331
= 13963 13964
spec 11746 5 11747
spec 13965 4946 13966
subst 13933 13934 13884 13962 13967
refl 13930
law 13969
subst 13932 13924 13884 13968 13970
+ 1 13927
= 13928 13972
= 13926 1
+ 238 13027
* 51 4927
+ 6567 13976
= 13977 1
+ 5 13027
+ 17 13976
= 13980 25
spec 56 4946 1890
refl 13979
law 13983
subst 13981 13027 4946 13982 13984
+ 1 13976
= 13977 13986
refl 13975
law 13988
subst 13987 238 5 12319 13989
subst 13978 13979 13879 13985 13990
spec 12326 4946 12332
subst 13974 13975 13879 13991 13992
refl 13925
law 13994
subst 13973 13923 13879 13993 13995
subst 13929 13930 13885 13971 13996
spec 13861 13879 13862
subst 13883 13925 13885 13997 13998
subst 13883 13885 13729 13922 13999
* 5831 5163
* 5833 13565
= 14002 12406
= 13565 1
* 5833 5
* 5889 17
= 14006 1
+ 238 153
+ 6567 151
= 14009 1
+ 5 153
+ 17 151
= 14012 25
refl 14011
law 14014
subst 14013 153 4946 4962 14015
+ 1 151
= 14009 14017
refl 14008
law 14019
subst 14018 238 5 12319 14020
subst 14010 14011 13879 14016 14021
spec 12426 5 12427
subst 14007 14008 13879 14022 14023
= 13565 1369
refl 5163
law 14026
subst 14025 376 5833 11907 14027
subst 14004 14005 13879 14024 14028
refl 14001
law 14030
subst 14003 5163 13879 14029 14031
* 1 13565
= 13716 14033
refl 13710
law 14035
subst 14034 173 5831 5879 14036
subst 13718 14001 13880 14032 14037
subst 13718 13880 13729 14000 14038
subst 13718 13729 13720 13878 14039
subst 13718 13720 7554 13726 14040
subst 13717 13710 7554 14041 14036
* 9118 1
= 14043 13591
= 1 13713
= 13713 1
* 589 376
* 14047 7554
* 596 638
* 14049 9118
* 1 9118
= 14050 14051
= 2072 5663
spec 66 589 1890
spec 14053 376 14054
refl 14048
law 14056
subst 14052 14047 7554 14055 14057
= 1 14050
* 14049 1
* 596 648
= 14060 14061
* 767 5
* 14063 1
* 767 59
= 14064 14065
all 14066
spec 86 589 1890
spec 14067 376 14068
spec 14062 7554 14069
subst 14059 14048 13711 14070 14057
subst 14046 14048 13532 14058 14071
refl 13711
law 14073
subst 14045 13711 13532 14072 14074
refl 13533
law 14076
subst 14044 13532 13711 14075 14077
subst 13715 7554 13710 14042 14078
* 13565 1
* 8117 14080
* 13716 2072
= 14081 14082
* 8163 59
* 645 2147
= 14084 14085
all 14086
* 6481 59
* 1021 70
= 14088 14089
all 14090
all 14091
spec 432 173 1890
spec 14092 589 14093
spec 14087 5163 14094
spec 14083 13574 14095
subst 13709 13712 13533 14079 14096
refl 13595
law 14098
subst 13708 13595 13533 14097 14099
refl 13589
law 14101
subst 13707 13533 13595 14100 14102
subst 13594 13597 13580 13705 14103
+ 13586 1
= 13587 14105
refl 13585
law 14107
subst 14106 13531 13534 1890 14108
subst 13588 13589 13580 14104 14109
+ 13567 1
* 9119 14111
+ 13586 13683
= 14112 14113
* 13555 8
+ 13556 13689
= 14115 14116
all 14117
spec 74 7555 1890
spec 14118 13575 14119
spec 14114 1 14120
subst 13583 13585 13580 14110 14121
mp 13581 13582 14122
intro 14123
mp 13573 13577 14124
intro 14125
mp 13564 1890 14126
intro 14127
gen 14128
mp 13537 13553 14129
intro 14130
dne 14131
mp 13530 1890 14132
intro 14133
gen 14134
mp 13426 13521 14135
intro 14136
dne 14137
mp 13423 1890 14138
intro 14139
gen 14140
mp 455 1890 14141
intro 14142
dne 14143
intro 14144
intro 14145
intro 14146
intro 14147
gen 14148
gen 14149
gen 14150
gen 14151
mp 478 13413 14152
intro 14153
* 4925 69
= 14155 1
* 117 83
* 117 69
* 132 14158
= 14159 1
* 117 11845
* 151 153
= 1 14162
spec 4968 70 4975
refl 428
law 14165
subst 14163 428 14161 14164 14166
= 14159 1418
= 14158 1
* 17 153
= 1 14170
= 14170 1
= 14170 70
refl 11845
law 14174
subst 14173 70 1369 12977 14175
subst 14172 13356 13220 13377 14176
subst 14171 11845 13220 14177 14175
* 17 64
= 13758 1
* 1 69
= 13767 59
refl 14181
law 14183
subst 14182 69 4028 13125 14184
* 1369 5
spec 12969 5 12970
* 70 5
= 13775 1369
refl 14188
law 14190
subst 14189 70 1369 12977 14191
= 1 13775
spec 4953 5 12982
subst 14193 14188 14179 14194 14191
subst 14180 14188 14186 14192 14195
subst 14180 14186 14181 14187 14196
subst 14180 14181 13220 14185 14197
= 14158 331
refl 83
law 14200
subst 14199 59 64 12950 14201
subst 14169 14179 13220 14198 14202
subst 14169 13220 11845 14178 14203
refl 14157
law 14205
subst 14168 83 11845 14204 14206
subst 14160 14161 428 14167 14207
spec 12241 59 12242
subst 14156 14157 428 14208 14209
gen 14210
gen 14211
gen 14212
gen 14213
mp 433 14154 14214
intro 14215
spec 415 1 1890
mp 322 14217 1890
* 173 1
* 17 12856
s 14220
= 14219 14221
imp 14222 89
all 14223
imp 14224 89
s 59
* 6 14226
= 14227 419
spec 14223 14226 1890
s 64
* 198 14230
* 1 1
* 1 14232
s 14233
= 14231 14234
subst 1612 5 198 1890 2477
* 6 5
s 14237
* 7796 14238
= 14239 1
+ 14232 14233
+ 14232 14241
+ 14232 14242
+ 1 14243
+ 1 14244
+ 1 14245
+ 51 14246
+ 51 14247
* 198 198
* 198 14249
s 14250
* 6 6
* 6 14252
s 14253
= 1 14254
= 14254 1
+ 14247 51
+ 417 418
+ 417 14258
+ 417 14259
+ 5 14260
+ 5 14261
+ 5 14262
+ 51 14263
+ 14264 51
= 14265 1
+ 14246 51
+ 51 14267
+ 14263 51
+ 51 14269
= 14270 309
= 14269 1
+ 51 14245
+ 1 14273
spec 12362 14245 12364
+ 14245 51
+ 1 14276
+ 14262 51
+ 5 14278
= 14279 8
= 14278 1
+ 51 14244
+ 1 14282
spec 12362 14244 12364
+ 14244 51
+ 1 14285
+ 14261 51
+ 5 14287
= 14288 8
= 14287 1
+ 51 14243
+ 1 14291
spec 12362 14243 12364
+ 14243 51
+ 1 14294
+ 14260 51
+ 5 14296
= 14297 8
= 14296 1
+ 51 14242
+ 14232 14300
+ 417 309
+ 417 1
+ 51 14303
= 14302 14304
+ 12856 8
+ 12856 1
+ 5 14307
= 14306 14308
all 14309
spec 34 14232 1890
spec 14310 51 14311
spec 14305 14242 14312
+ 14242 51
+ 14232 14314
+ 14259 51
+ 417 14316
= 14317 14303
= 14316 1
+ 51 14241
+ 14232 14320
spec 14305 14241 14312
+ 14241 51
+ 14232 14323
+ 14258 51
+ 417 14325
= 14326 14303
= 14325 1
+ 51 14233
+ 14232 14329
spec 14305 14233 14312
+ 14233 51
+ 14232 14332
+ 418 51
+ 417 14334
= 14335 14303
+ 418 1
+ 1 418
= 14337 14338
spec 15 14233 1890
spec 14339 51 14340
refl 14333
law 14342
subst 14336 14332 14329 14341 14343
+ 14258 1
+ 417 14337
= 14345 14346
+ 12856 5
+ 14348 1
= 14349 14306
all 14350
spec 23 14232 1890
spec 14351 14233 14352
spec 14347 51 14353
subst 14328 14333 14330 14344 14354
subst 14328 14330 14320 14331 14355
refl 14324
law 14357
subst 14327 14323 14320 14356 14358
+ 14259 1
+ 417 14345
= 14360 14361
spec 14351 14241 14352
spec 14362 51 14363
subst 14319 14324 14321 14359 14364
subst 14319 14321 14300 14322 14365
refl 14315
law 14367
subst 14318 14314 14300 14366 14368
+ 14260 1
+ 417 14360
= 14370 14371
spec 14351 14242 14352
spec 14372 51 14373
subst 14299 14315 14301 14369 14374
subst 14299 14301 14291 14313 14375
refl 14295
law 14377
subst 14298 14294 14291 14376 14378
+ 14261 1
+ 5 14370
= 14380 14381
spec 22 14243 10876
spec 14382 51 14383
subst 14290 14295 14292 14379 14384
subst 14290 14292 14282 14293 14385
refl 14286
law 14387
subst 14289 14285 14282 14386 14388
+ 14262 1
+ 5 14380
= 14390 14391
spec 22 14244 10876
spec 14392 51 14393
subst 14281 14286 14283 14389 14394
subst 14281 14283 14273 14284 14395
refl 14277
law 14397
subst 14280 14276 14273 14396 14398
+ 14263 1
+ 5 14390
= 14400 14401
spec 22 14245 10876
spec 14402 51 14403
subst 14272 14277 14274 14399 14404
subst 14272 14274 14247 14275 14405
refl 14268
law 14407
subst 14271 14267 14247 14406 14408
+ 14264 1
+ 51 14400
= 14410 14411
spec 12905 14246 12906
spec 14412 51 14413
subst 14266 14268 14248 14409 14414
s 14247
= 1 14265
+ 14247 0
s 14418
+ 14264 0
s 14420
= 14421 198
add0 14247
law 14423
refl 14419
law 14425
subst 14422 14418 14247 14424 14426
addS 14247 0
law 14428
subst 14266 14419 14416 14427 14429
refl 14257
law 14431
subst 14417 14257 14416 14430 14432
= 14254 198
= 14253 1
+ 1 14232
+ 1 14436
+ 51 14437
* 309 14438
+ 5 417
+ 5 14440
+ 51 14441
* 11090 14442
= 14443 1
+ 1 14242
+ 14438 14445
+ 5 14259
+ 14442 14447
= 14448 1
+ 14437 14445
+ 51 14450
+ 14441 14447
+ 51 14452
= 14453 309
= 14452 1
+ 14436 14445
+ 1 14456
+ 14440 14447
+ 5 14458
= 14459 8
= 14458 1
+ 14232 14445
+ 1 14462
+ 417 14447
+ 5 14464
= 14465 8
+ 417 8
+ 5 14303
= 14467 14468
spec 14310 1 14311
spec 14469 14242 14470
refl 14463
law 14472
subst 14466 14462 14244 14471 14473
+ 14440 1
= 14475 14468
spec 22 14232 10876
spec 14476 14445 14477
subst 14461 14463 14245 14474 14478
refl 14457
law 14480
subst 14460 14456 14245 14479 14481
+ 14441 1
+ 5 14475
= 14483 14484
spec 22 14436 10876
spec 14485 14445 14486
subst 14455 14457 14246 14482 14487
refl 14451
law 14489
subst 14454 14450 14246 14488 14490
+ 14442 1
+ 51 14483
= 14492 14493
spec 12905 14437 12906
spec 14494 14445 14495
subst 14449 14451 14247 14491 14496
* 51 14438
* 1 14438
+ 14498 14499
* 51 14442
* 5 14442
+ 14501 14502
= 14503 1
+ 14438 14499
+ 14442 14502
= 14506 14492
= 14502 1
* 1 14437
+ 52 14509
* 5 14441
+ 10927 14511
= 14512 1
+ 1 14509
+ 5 14511
= 14515 8
= 14511 1
* 1 14436
+ 14232 14518
* 5 14440
+ 417 14520
= 14521 14303
* 5 8
+ 417 59
= 14523 14524
spec 73 1 10980
spec 14525 14232 14526
refl 14519
law 14528
subst 14522 14518 14241 14527 14529
spec 14525 14436 14526
subst 14517 14519 14242 14530 14531
refl 14514
law 14533
subst 14516 14509 14242 14532 14534
+ 1 14511
= 14512 14536
refl 14510
law 14538
subst 14537 52 1 2410 14539
subst 14513 14514 14445 14535 14540
spec 10994 14437 10995
subst 14508 14510 14445 14541 14542
refl 14505
law 14544
subst 14507 14499 14445 14543 14545
+ 1 14502
= 14503 14547
= 14501 1
* 51 14437
+ 13024 14550
* 51 14441
+ 13024 14552
= 14553 1
+ 51 14550
+ 51 14552
= 14556 309
= 14552 1
* 51 14436
+ 55 14559
* 51 14440
+ 238 14561
= 14562 1
+ 1 14559
+ 5 14561
= 14565 8
= 14561 1
* 51 14232
+ 55 14568
* 51 417
+ 238 14570
= 14571 1
+ 1 14568
+ 5 14570
= 14574 8
spec 56 14232 1890
refl 14573
law 14577
subst 14575 14568 14232 14576 14578
+ 1 14570
= 14571 14580
refl 14569
law 14582
subst 14581 55 1 1915 14583
subst 14572 14573 14436 14579 14584
spec 12330 1 12331
spec 12329 14232 14586
subst 14567 14569 14436 14585 14587
refl 14564
law 14589
subst 14566 14559 14436 14588 14590
+ 1 14561
= 14562 14592
refl 14560
law 14594
subst 14593 55 1 1915 14595
subst 14563 14564 14437 14591 14596
spec 12329 14436 14586
subst 14558 14560 14437 14597 14598
refl 14555
law 14600
subst 14557 14550 14437 14599 14601
+ 1 14552
= 14553 14603
refl 14551
law 14605
subst 14604 13024 51 13039 14606
subst 14554 14555 14438 14602 14607
spec 13046 14437 13047
subst 14549 14551 14438 14608 14609
refl 14500
law 14611
subst 14548 14498 14438 14610 14612
subst 14504 14505 14446 14546 14613
spec 11094 1 11095
spec 11093 14438 14615
subst 14444 14500 14446 14614 14616
subst 14444 14446 14247 14497 14617
* 309 14249
* 11090 14252
= 14620 11091
= 14252 1
* 309 309
* 11090 11090
= 14624 1
+ 309 14436
spec 12904 14436 13487
* 1 309
+ 13044 14628
* 51 11090
* 5 11090
+ 14630 14631
= 14632 1
+ 309 14628
+ 11090 14631
= 14635 12903
= 14631 1
+ 52 14232
+ 10927 417
+ 1 417
= 14639 14640
refl 14638
law 14642
subst 14641 52 1 2410 14643
spec 10994 1 10995
subst 14637 14638 14436 14644 14645
refl 14634
law 14647
subst 14636 14628 14436 14646 14648
+ 1 14631
= 14632 14650
= 14630 1
+ 13024 238
= 14653 1
+ 51 55
+ 51 238
= 14656 309
refl 14655
law 14658
subst 14657 55 1 1915 14659
+ 1 238
= 14653 14661
refl 13045
law 14663
subst 14662 13024 51 13039 14664
subst 14654 14655 309 14660 14665
spec 13046 1 13047
subst 14652 13045 309 14666 14667
refl 14629
law 14669
subst 14651 13044 309 14668 14670
subst 14633 14634 14626 14649 14671
spec 11093 309 14615
subst 14625 14629 14626 14672 14673
subst 14625 14626 14438 14627 14674
* 309 198
* 11090 6
= 14677 11091
refl 14676
law 14679
subst 14678 198 309 13510 14680
* 1 6
= 14252 14682
refl 14249
law 14684
subst 14683 198 309 13510 14685
subst 14622 14676 14623 14681 14686
subst 14622 14623 14438 14675 14687
refl 14619
law 14689
subst 14621 14249 14438 14688 14690
* 1 14252
= 14253 14692
refl 14250
law 14694
subst 14693 198 309 13510 14695
subst 14435 14619 14439 14691 14696
subst 14435 14439 14247 14618 14697
refl 14251
law 14699
subst 14434 14250 14247 14698 14700
subst 14256 14416 14257 14433 14701
subst 14256 14257 14248 14415 14702
subst 14255 14251 14248 14703 14700
+ 51 309
+ 51 14436
* 14705 14706
+ 51 11090
+ 51 14440
* 14708 14709
= 14710 1
+ 1 14445
+ 51 14712
+ 14706 14713
+ 5 14447
+ 51 14715
+ 14709 14716
= 14717 1
+ 14436 14713
+ 51 14719
+ 14440 14716
+ 51 14721
= 14722 309
= 14721 1
+ 14232 14713
+ 1 14725
+ 417 14716
+ 5 14727
= 14728 8
= 14727 1
+ 14232 14712
+ 51 14731
+ 417 14715
+ 51 14733
= 14734 309
= 14733 1
spec 14469 14445 14470
subst 14736 14463 14245 14474 14737
refl 14732
law 14739
subst 14735 14731 14245 14738 14740
spec 14305 14712 14312
subst 14730 14732 14273 14741 14742
refl 14726
law 14744
subst 14729 14725 14273 14743 14745
spec 14476 14713 14477
subst 14724 14726 14274 14746 14747
subst 14724 14274 14247 14275 14748
refl 14720
law 14750
subst 14723 14719 14247 14749 14751
+ 14709 1
+ 51 14475
= 14753 14754
spec 12905 14436 12906
spec 14755 14713 14756
subst 14718 14720 14248 14752 14757
* 51 14706
* 309 14706
+ 14759 14760
* 51 14709
* 11090 14709
+ 14762 14763
= 14764 1
+ 14706 14760
+ 14709 14763
= 14767 14753
= 14763 1
+ 1 14241
+ 14706 14770
+ 5 14258
+ 14709 14772
= 14773 1
+ 14436 14770
+ 51 14775
+ 14440 14772
+ 51 14777
= 14778 309
= 14777 1
+ 14232 14770
+ 1 14781
+ 417 14772
+ 5 14783
= 14784 8
spec 14469 14241 14470
refl 14782
law 14787
subst 14785 14781 14445 14786 14788
spec 14476 14770 14477
subst 14780 14782 14712 14789 14790
refl 14776
law 14792
subst 14779 14775 14712 14791 14793
spec 14755 14770 14756
subst 14774 14776 14713 14794 14795
* 1 14706
+ 14759 14797
* 5 14709
+ 14762 14799
= 14800 1
+ 14706 14797
+ 14709 14799
= 14803 14753
= 14799 1
+ 52 14518
+ 10927 14520
= 14807 1
+ 1 14518
+ 5 14520
= 14810 8
refl 14809
law 14812
subst 14811 14518 14241 14527 14813
+ 1 14520
= 14807 14815
refl 14806
law 14817
subst 14816 52 1 2410 14818
subst 14808 14809 14770 14814 14819
spec 10994 14436 10995
subst 14805 14806 14770 14820 14821
refl 14802
law 14823
subst 14804 14797 14770 14822 14824
+ 1 14799
= 14800 14826
= 14762 1
+ 13024 14559
+ 13024 14561
= 14830 1
+ 51 14559
+ 51 14561
= 14833 309
refl 14832
law 14835
subst 14834 14559 14436 14588 14836
= 14830 14592
refl 14829
law 14839
subst 14838 13024 51 13039 14840
subst 14831 14832 14706 14837 14841
spec 13046 14436 13047
subst 14828 14829 14706 14842 14843
refl 14798
law 14845
subst 14827 14759 14706 14844 14846
subst 14801 14802 14771 14825 14847
spec 11093 14706 14615
subst 14769 14798 14771 14848 14849
subst 14769 14771 14713 14796 14850
refl 14766
law 14852
subst 14768 14760 14713 14851 14853
+ 1 14763
= 14764 14855
refl 14761
law 14857
subst 14856 14759 14706 14844 14858
subst 14765 14766 14714 14854 14859
* 14708 1
+ 55 11091
= 14861 14862
spec 11094 309 11095
spec 14863 14706 14864
subst 14711 14761 14714 14860 14865
subst 14711 14714 14248 14758 14866
* 198 1
s 14868
* 14705 14869
* 14708 14238
= 14871 14861
= 14238 1
+ 14436 51
+ 14440 51
= 14875 1
+ 51 14232
+ 1 14877
spec 12362 14232 12364
+ 14232 51
+ 1 14880
+ 417 51
+ 5 14882
= 14883 8
= 14303 14640
spec 15 14232 1890
spec 14885 51 14886
refl 14881
law 14888
subst 14884 14880 14877 14887 14889
spec 14476 51 14477
subst 14876 14881 14878 14890 14891
subst 14876 14878 14706 14879 14892
s 14436
= 1 14875
+ 14436 0
s 14896
+ 14440 0
s 14898
= 14899 198
add0 14436
law 14901
refl 14897
law 14903
subst 14900 14896 14436 14902 14904
addS 14436 0
law 14906
subst 14876 14897 14894 14905 14907
refl 14874
law 14909
subst 14895 14874 14894 14908 14910
= 14238 198
= 14237 1
* 309 1
* 11090 5
= 14915 1
+ 55 14232
+ 238 417
= 14918 14640
refl 14917
law 14920
subst 14919 55 1 1915 14921
spec 11093 1 14615
subst 14916 14917 14436 14922 14923
= 14237 64
refl 14868
law 14926
subst 14925 198 309 13510 14927
subst 14913 14914 14436 14924 14928
refl 14869
law 14930
subst 14912 14868 14436 14929 14931
subst 14873 14894 14874 14911 14932
subst 14873 14874 14706 14893 14933
refl 14870
law 14935
subst 14872 14869 14706 14934 14936
* 1 14238
= 14239 14938
s 198
= 7796 1
+ 309 51
+ 11090 51
= 14943 1
+ 51 13491
+ 51 13462
= 14946 309
refl 14945
law 14948
subst 14947 13491 309 13493 14949
spec 12904 51 13487
subst 14944 14945 14705 14950 14951
s 309
= 1 14943
+ 309 0
s 14955
+ 11090 0
s 14957
= 14958 198
add0 309
law 14960
refl 14956
law 14962
subst 14959 14955 309 14961 14963
addS 309 0
law 14965
subst 14944 14956 14953 14964 14966
refl 14942
law 14968
subst 14954 14942 14953 14967 14969
= 7796 198
refl 14940
law 14972
subst 14971 198 309 13510 14973
subst 14941 14953 14942 14970 14974
subst 14941 14942 14705 14952 14975
* 14940 14869
refl 14977
law 14978
subst 14939 14940 14705 14976 14979
subst 14240 14870 14707 14937 14980
subst 14240 14707 14248 14867 14981
subst 14240 14248 14251 14704 14982
subst 14235 198 5 14236 14983
mp 14228 14229 14984
intro 14985
mp 14225 1890 14986
intro 14987
gen 14988
mp 201 14218 14989
intro 14990
dne 14991
intro 14992
gen 14993
mp 425 14216 14994
intro 14995
spec 203 1 1890
mp 322 2369 1890
mp 2365 14998 2397
intro 14999
mp 197 14997 15000
intro 15001
gen 15002
mp 416 14996 15003
intro 15004
imp 403 89
all 15006
= 9512 17
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 693 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
* 198 5
spec 393 15018 1890
spec 15017 17 15019
imp 701 89
all 15021
imp 15022 89
spec 15021 1 1890
imp 9519 701
* 458 1
+ 15026 5
= 15027 589
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 7279 15032
imp 15033 89
imp 15034 7288
all 15035
= 396 596
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 262 15041
imp 15042 89
= 596 264
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 262 15048
imp 15049 89
imp 15043 15050
all 15051
all 15052
spec 407 117 1890
spec 15053 17 15054
spec 15036 5 15055
spec 15025 1 15056
mp 403 15057 1890
mp 271 15024 15058
intro 15059
mp 15023 1890 15060
intro 15061
gen 15062
mp 15007 15020 15063
intro 15064
dne 15065
gen 15066
gen 15067
gen 15068
mp 414 15005 15069
intro 15070
mp 402 1890 9658
intro 15072
dne 15073
mp 262 1890 15074
mp 400 1890 1890
intro 15076
intro 15077
mp 402 1890 15078
intro 15079
dne 15080
spec 541 1 1890
= 1 9671
subst 15083 396 132 1890 9682
subst 4289 396 264 9683 15084
mp 265 15082 15085
intro 15086
mp 543 1890 15087
intro 15088
gen 15089
mp 399 15081 15090
intro 15091
dne 15092
mp 268 15075 15093
intro 15094
intro 15095
gen 15096
gen 15097
gen 15098
gen 15099
mp 408 15071 15100
intro 15101
= 382 173
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 380 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 392 15112
all 15113
= 7 173
imp 15115 89
all 15116
imp 15117 89
+ 14219 5
= 15119 0
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 15118 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
ind 392
+ 58 0
= 15131 0
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 313 15136
imp 15137 89
spec 15127 0 1890
mp 313 1890 13428
* 198 0
+ 15141 0
= 15142 0
spec 15133 0 1890
* 6 0
+ 15145 0
= 15146 1
mul0 198
law 15148
add0 15141
law 15150
subst 15147 15141 0 15149 15151
mp 15143 15144 15152
intro 15153
mp 15135 15140 15154
intro 15155
mp 15138 15139 15156
intro 15157
mp 15129 15130 15158
+ 648 5
= 15160 376
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
imp 12529 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
mp 386 1890 1890
intro 15171
intro 15172
mp 388 1890 15173
intro 15174
dne 15175
+ 9720 5
= 15177 638
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 12616 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
= 6 376
imp 15188 89
= 7493 638
imp 15190 89
all 15191
imp 15192 89
+ 648 173
= 15194 376
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
spec 15185 6 1890
imp 13461 89
= 7498 5
imp 15204 89
all 15205
imp 15206 89
imp 15203 15207
imp 6678 15208
spec 215 6 1890
spec 15209 376 15210
mp 8841 15211 1890
mp 15189 15212 1890
mp 15193 1890 15213
+ 381 6
= 15215 173
spec 15196 1 1890
+ 645 173
= 15218 1
s 382
s 9704
= 15221 198
refl 15220
law 15223
subst 15222 382 17 1890 15224
addS 381 5
law 15226
subst 15219 15220 173 15225 15227
mp 15216 15217 15228
intro 15229
mp 15198 15214 15230
intro 15231
mp 15201 15202 15232
intro 15233
mp 15187 1890 15234
intro 15235
+ 648 0
= 15237 376
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 10450 15242
imp 15243 89
spec 15185 0 1890
spec 313 117 1890
mp 10450 1890 15246
* 376 198
+ 15248 0
= 15249 173
spec 15239 198 1890
+ 10143 0
= 15252 1
+ 381 376
= 9984 1
+ 64 1
+ 64 173
= 15256 15257
= 1 638
= 1 173
refl 6
law 15261
subst 15260 6 376 1890 15262
refl 376
law 15264
subst 15259 376 6 15263 15265
+ 58 6
refl 15267
law 15268
subst 15258 6 376 15266 15269
subst 15255 15215 173 15228 15270
mulS 376 1
law 15272
add0 15248
law 15274
subst 15253 15248 15254 15273 15275
subst 15253 15254 173 15271 15276
mp 15250 15251 15277
intro 15278
mp 15241 15247 15279
intro 15280
mp 15244 15245 15281
intro 15282
mp 15187 1890 15283
intro 15284
mp 15189 15236 15285
intro 15286
dne 15287
mp 15187 1890 15288
intro 15289
gen 15290
mp 385 15176 15291
intro 15292
dne 15293
intro 15294
mp 388 1890 9874
intro 15296
dne 15297
mp 380 15295 15298
mp 15170 1890 15299
intro 15300
gen 15301
mp 391 1890 15302
intro 15303
dne 15304
intro 15305
gen 15306
mp 15114 15159 15307
gen 15308
mp 394 15102 15309
intro 15310
= 8 376
imp 15312 89
all 15313
imp 15314 89
imp 15315 361
imp 322 15316
all 15317
imp 15318 365
imp 15319 89
imp 15320 89
imp 322 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 373 15326
all 15327
imp 221 89
all 15329
imp 15330 89
imp 15331 361
imp 322 15332
all 15333
imp 15334 205
imp 15335 89
imp 15336 89
imp 322 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
ind 373
= 59 173
imp 15344 89
all 15345
imp 15346 89
imp 15331 15347
imp 322 15348
all 15349
imp 107 89
imp 15350 15351
imp 15352 89
imp 15353 89
imp 313 15354
imp 15355 89
spec 15340 198 1890
= 309 0
imp 15358 89
all 15359
imp 15360 89
spec 186 0 1890
spec 2382 1 2383
spec 2381 0 15363
mp 322 15364 1890
mp 15331 15365 1890
mp 15361 15362 15366
intro 15367
dne 15368
intro 15369
intro 15370
gen 15371
mp 15350 1890 15372
mp 107 15373 9494
intro 15374
mp 15353 15140 15375
intro 15376
mp 15356 15357 15377
intro 15378
mp 15342 15343 15379
= 8 638
imp 15381 89
all 15382
imp 15383 89
imp 15384 361
imp 322 15385
all 15386
imp 712 89
imp 15387 15388
imp 15389 89
imp 15390 89
imp 322 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
* 5 173
= 309 15397
imp 15398 89
all 15399
imp 15400 89
* 17 376
= 59 15402
imp 15403 89
all 15404
imp 15405 89
imp 15315 15406
imp 322 15407
all 15408
= 118 15397
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15409 15414
imp 15415 89
imp 15416 89
imp 15401 15417
imp 15418 89
spec 15394 14682 1890
= 309 173
imp 15421 89
all 15422
imp 15423 89
spec 328 6 2729
mp 322 15425 1890
spec 313 5 1890
mp 15424 15426 15427
mp 15401 1890 15428
imp 15260 89
= 70 117
imp 15431 89
all 15432
imp 15433 89
= 70 153
imp 15435 89
all 15436
imp 15437 89
imp 15434 15438
spec 342 1 1890
spec 341 5 15440
spec 15439 173 15441
imp 441 493
imp 322 15443
spec 15444 1 1890
mp 322 15445 1890
spec 344 17 12738
spec 214 173 10240
mp 15315 15448 1890
mp 15430 15449 1890
mp 380 15447 15450
mp 357 15446 15451
mp 361 15442 15452
mp 15406 1890 15453
intro 15454
= 64 15397
spec 15404 5 1890
= 1369 15402
subst 2394 1 173 1890 2396
* 1 376
= 381 15460
spec 66 173 1890
spec 15461 5 15462
subst 15458 173 1 15459 15463
mp 15456 15457 15464
intro 15465
mp 15406 1890 15466
intro 15467
mp 15430 15455 15468
intro 15469
dne 15470
intro 15471
intro 15472
gen 15473
mp 15409 1890 15474
= 8 15397
imp 15476 89
all 15477
imp 15478 89
spec 2560 1 2561
spec 10395 14682 15480
mp 126 15481 1890
spec 352 1 1890
spec 351 6 15483
mp 15424 15484 15427
mp 15479 15482 15485
mp 15413 15475 15486
intro 15487
mp 15416 15429 15488
intro 15489
mp 15419 15420 15490
intro 15491
intro 15492
mp 126 1890 1890
intro 15494
intro 15495
mp 366 1890 15496
intro 15497
dne 15498
mp 126 15493 15499
intro 15500
mp 364 1890 1890
intro 15502
intro 15503
mp 366 1890 15504
intro 15505
dne 15506
mp 364 15501 15507
intro 15508
mp 367 1890 1890
intro 15510
intro 15511
mp 369 1890 15512
intro 15513
dne 15514
mp 367 15509 15515
intro 15516
mp 369 1890 8798
intro 15518
dne 15519
mp 322 15517 15520
intro 15521
mp 370 15522 1890
mp 15396 1890 15523
intro 15524
gen 15525
mp 372 1890 15526
intro 15527
dne 15528
intro 15529
gen 15530
mp 15328 15380 15531
gen 15532
mp 375 15311 15533
intro 15534
+ 10930 1
= 15536 69
imp 15537 89
all 15538
imp 15539 89
= 25 10930
imp 15541 89
all 15542
imp 15543 89
= 118 11733
imp 15545 89
all 15546
imp 15547 89
+ 11733 1
= 15549 5
imp 15550 89
all 15551
imp 15552 89
imp 15553 126
imp 15548 15554
spec 10396 10927 10397
spec 15555 59 15556
= 5 10927
spec 10247 10927 10248
= 1 10930
refl 10927
law 15561
subst 15560 10927 5 5581 15562
mp 15558 15559 15563
mp 15544 15557 15564
= 15549 153
imp 15566 89
all 15567
imp 15568 89
imp 322 15569
imp 12551 15570
= 152 2564
imp 15572 89
all 15573
imp 15574 89
imp 113 15575
imp 10442 15576
all 15577
+ 4981 1
= 15579 153
imp 15580 89
all 15581
imp 15582 89
imp 113 15583
imp 3259 15584
all 15585
all 15586
spec 162 5 1890
spec 15587 5 15588
spec 15578 51 15589
spec 15571 1 15590
mp 8833 15591 8835
mp 322 15592 1890
mp 15540 15565 15593
intro 15594
gen 15595
gen 15596
mp 353 15535 15597
intro 15598
+ 5859 1
= 15600 13462
imp 15601 89
all 15602
imp 15603 89
= 5914 18
imp 15605 89
all 15606
imp 15607 89
imp 15608 1319
all 15609
spec 171 5 1890
spec 15610 1 15611
spec 169 51 15612
= 174 13462
imp 15614 89
all 15615
imp 15616 89
= 15600 173
imp 15618 89
all 15619
imp 15620 89
+ 5864 1
= 15622 376
imp 15623 89
all 15624
imp 15625 89
= 15622 5
imp 15627 89
all 15628
imp 15629 89
imp 6678 15630
imp 15626 15631
+ 5901 1
= 15633 17
imp 15634 89
all 15635
imp 15636 89
= 15633 5
imp 15638 89
all 15639
imp 15640 89
imp 113 15641
imp 15637 15642
all 15643
spec 130 13462 1890
spec 15644 6 15645
spec 15632 13491 15646
= 13462 6
imp 13465 15630
spec 115 13462 1890
spec 15649 6 15650
subst 15260 6 11090 13480 15262
subst 13465 11090 6 15652 13463
mp 15648 15651 15653
mp 15621 15647 15654
= 7 13462
imp 15656 89
all 15657
imp 15658 89
= 742 173
imp 15660 89
all 15661
imp 15662 89
imp 191 6678
imp 15663 15664
spec 6691 198 6692
spec 15665 13491 15666
mp 178 15667 1890
= 198 13491
imp 13490 191
spec 115 198 1890
spec 15670 13491 15671
subst 13494 13491 309 13493 13508
subst 13490 309 13491 15673 13510
mp 15669 15672 15674
mp 15659 15668 15675
mp 15617 15655 15676
mp 15604 15613 15677
intro 15678
gen 15679
gen 15680
mp 346 15599 15681
intro 15682
= 1418 426
imp 15684 89
all 15685
imp 15686 89
* 117 64
= 15688 69
spec 15685 64 1890
* 132 4028
= 15691 1
* 331 5
* 2564 17
= 15694 1369
refl 15693
law 15696
subst 15695 331 17 1890 15697
= 1 15694
spec 5781 5 5782
subst 15699 15693 15688 15700 15697
subst 15692 15693 69 15698 15701
mp 15689 15690 15702
intro 15703
mp 15687 1890 15704
intro 15705
gen 15706
mp 334 1890 15707
intro 15708
dne 15709
intro 15710
gen 15711
gen 15712
gen 15713
mp 343 15683 15714
intro 15715
+ 13024 1
= 15717 69
imp 15718 89
all 15719
imp 15720 89
= 309 13024
imp 15722 89
all 15723
imp 15724 89
= 15717 5
imp 15726 89
all 15727
imp 15728 89
imp 15729 322
imp 15725 15730
spec 2382 13024 2383
spec 15731 59 15732
= 51 13024
imp 2418 322
spec 115 51 1890
spec 15735 13024 15736
= 1 13024
refl 13024
law 15739
subst 15738 13024 51 13039 15740
mp 15734 15737 15741
mp 15725 15733 15742
= 15717 153
imp 15744 89
all 15745
imp 15746 89
imp 322 15747
imp 570 15748
= 10461 2564
imp 15750 89
all 15751
imp 15752 89
imp 113 15753
imp 437 15754
all 15755
spec 10476 5 10477
spec 15756 51 15757
spec 15749 1 15758
mp 318 15759 1890
mp 322 15760 1890
mp 15721 15743 15761
intro 15762
intro 15763
gen 15764
gen 15765
mp 330 15716 15766
intro 15767
imp 102 313
spec 180 0 1890
spec 15769 1 15770
mp 102 15771 2576
gen 15772
mp 314 15768 15773
intro 15774
= 51 245
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 243 15780
imp 15781 89
= 51 264
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 262 15787
imp 15788 89
s 4941
+ 15790 1
= 15791 278
imp 15792 89
all 15793
imp 15794 89
+ 283 4941
= 51 15796
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
imp 15795 15801
imp 15802 89
imp 15789 15803
imp 256 15804
all 15805
all 15806
imp 15782 89
imp 15807 15808
imp 15809 89
imp 15810 89
imp 15782 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
spec 305 51 1890
s 13024
= 237 15818
imp 15819 89
all 15820
imp 15821 89
* 1 15818
+ 15823 51
= 51 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 15822 15829
imp 15830 89
* 173 51
s 15832
= 7 15833
imp 15834 89
all 15835
imp 15836 89
* 1 15833
+ 15838 5
= 51 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15837 15844
imp 15845 89
s 4946
+ 15847 1
* 276 51
s 15849
= 15848 15850
imp 15851 89
all 15852
imp 15853 89
* 1 15850
+ 15855 4946
= 51 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15854 15861
imp 15862 89
imp 15846 15863
imp 256 15864
all 15865
all 15866
imp 15831 89
imp 15867 15868
imp 15869 89
imp 15870 89
imp 15831 15871
imp 15872 89
spec 15814 51 1890
+ 236 0
= 15875 15818
spec 15820 0 1890
= 15875 1
+ 51 51
= 1 15818
= 15818 1
= 1 15879
= 15879 1
+ 51 0
s 15884
= 15885 198
add0 51
law 15887
refl 15885
law 15889
subst 15886 15884 51 15888 15890
addS 51 0
law 15892
subst 15883 15885 236 15891 15893
refl 15879
law 15895
subst 15882 15879 236 15894 15896
= 15818 198
refl 15818
law 15899
subst 15898 13024 51 13039 15900
subst 15881 236 15879 15897 15901
subst 15880 15818 15879 15902 15900
+ 15879 0
add0 15879
law 15905
= 15875 13496
refl 15875
law 15908
subst 15907 236 15879 15897 15909
subst 15878 15904 15879 15906 15910
subst 15878 15879 15818 15903 15911
mp 15876 15877 15912
intro 15913
mp 15822 1890 15914
* 0 15818
+ 15916 51
= 51 15917
spec 15826 0 1890
= 1 15917
= 15917 1
+ 0 51
spec 3 51 1890
= 15917 13491
= 15916 1
* 0 15879
spec 49 15879 1890
= 15916 48
refl 15916
law 15929
subst 15928 15818 15879 15902 15930
subst 15925 15926 0 15927 15931
refl 15917
law 15933
subst 15924 15916 0 15932 15934
subst 15921 15922 51 15923 15935
subst 15920 15917 51 15936 15934
mp 15918 15919 15937
intro 15938
mp 15828 15915 15939
intro 15940
mp 15831 1890 15941
mp 15867 1890 8897
mp 15831 15943 15941
intro 15944
mp 15870 15942 15945
intro 15946
mp 15873 15874 15947
intro 15948
mp 15816 15817 15949
intro 15950
gen 15951
mp 308 15775 15952
intro 15953
imp 122 89
= 226 225
= 225 4910
= 17 117
imp 15957 15958
imp 13433 15959
= 4910 226
imp 15961 1600
imp 1319 15962
all 15963
spec 231 5 1890
spec 15964 17 15965
spec 15960 1 15966
imp 15388 441
spec 211 17 1890
spec 15968 5 15969
mp 15955 15970 1890
mp 452 15967 15971
* 117 6
= 1 15973
refl 225
law 15975
subst 15974 225 226 1890 15976
mp 15956 15972 15977
subst 1612 5 17 15978 2477
mp 37 1890 15979
intro 15980
= 4910 225
imp 15982 6359
imp 137 15983
* 132 198
= 15985 226
imp 15986 2977
imp 2553 15987
all 15988
spec 231 17 1890
spec 15989 5 15990
spec 15984 1 15991
mp 122 15992 1890
mp 227 15993 1890
mp 37 1890 15994
intro 15995
mp 15955 15981 15996
intro 15997
dne 15998
intro 15999
gen 16000
gen 16001
gen 16002
mp 235 15954 16003
intro 16004
= 14682 0
= 132 133
= 1 11104
refl 5614
law 16009
subst 16008 5614 117 11897 16010
subst 16007 0 1 2397 16011
subst 3231 118 17 1890 16012
intro 16013
= 15256 0
= 11570 0
imp 16016 196
spec 223 64 1890
spec 16017 1 16018
+ 4028 5
= 16020 1
= 1 15397
mulS 1 5
law 16023
refl 14682
law 16025
subst 16022 14682 15256 16024 16026
subst 16021 14682 0 1890 16027
mp 16015 16019 16028
mp 196 16014 16029
intro 16030
+ 15973 14682
+ 15973 0
= 16032 16033
+ 1 15397
= 16035 13496
= 15397 0
imp 16036 16037
+ 1 15402
= 16039 13
= 15402 5
imp 16040 16041
all 16042
spec 46 14682 1890
spec 16043 0 16044
spec 16038 15973 16045
* 132 173
+ 16047 15397
= 16048 1
* 118 6
* 5913 173
= 16051 1
* 17 6
* 117 173
= 16054 1
+ 16047 0
= 1 16056
add0 15973
law 16058
refl 16033
law 16060
subst 16057 16033 15973 16059 16061
= 1 16047
refl 15973
law 16064
subst 16063 15973 16053 1890 16065
subst 16055 15973 16033 16062 16066
* 1 173
= 16051 16068
refl 16050
law 16070
subst 16069 118 17 1890 16071
subst 16052 16053 16033 16067 16072
+ 4946 117
+ 64 16074
+ 1 16075
= 1 16051
* 5860 11090
+ 5 132
* 16079 5831
= 16080 1
+ 1 64
+ 16082 16074
+ 13732 1
+ 5 11570
= 16084 16085
spec 22 64 10876
spec 16086 16074 16087
* 1 11090
* 117 11090
+ 16089 16090
* 5 5831
* 132 5831
+ 16092 16093
= 16094 1
+ 16082 16090
+ 13732 16093
= 16097 16084
= 16093 1
+ 117 4946
spec 11320 4946 11321
+ 11733 153
* 132 51
+ 16103 151
= 16104 1
+ 117 153
+ 132 151
= 16107 133
refl 16106
law 16109
subst 16108 153 4946 4962 16110
= 16104 14017
spec 53 117 1890
refl 16102
law 16114
subst 16112 11733 117 16113 16115
subst 16105 16106 16100 16111 16116
* 132 309
+ 16103 1418
= 16118 16119
spec 13802 51 13803
spec 16120 5 16121
subst 16099 16102 16100 16117 16122
subst 16099 16100 16074 16101 16123
refl 16096
law 16125
subst 16098 16090 16074 16124 16126
+ 1 16093
= 16094 16128
= 16092 1
+ 52 64
+ 10927 4028
+ 1 4028
= 16132 16133
refl 16131
law 16135
subst 16134 52 1 2410 16136
spec 10994 5 10995
subst 16130 16131 16082 16137 16138
refl 16091
law 16140
subst 16129 16089 16082 16139 16141
subst 16095 16096 16083 16127 16142
* 16079 1
+ 59 1418
= 16144 16145
spec 79 117 11005
spec 16146 11090 16147
subst 16081 16091 16083 16143 16148
subst 16081 16083 16076 16088 16149
* 5860 6
* 16079 173
= 16152 16144
refl 16151
law 16154
subst 16153 6 11090 13480 16155
spec 11320 1 11321
subst 16069 118 5860 16157 16071
subst 16052 16151 16078 16156 16158
subst 16052 16078 16076 16150 16159
subst 16077 16050 16076 16160 16071
+ 16074 16082
+ 4927 132
+ 16163 13732
= 16164 1
+ 64 117
+ 1 16166
+ 4946 16167
+ 4028 132
+ 5 16169
+ 4927 16170
= 16171 1
+ 4946 16166
+ 1 16173
+ 4927 16169
+ 5 16175
= 16176 8
+ 4927 11570
+ 4028 12890
= 16178 16179
spec 13909 64 13910
spec 16180 117 16181
refl 16174
law 16183
subst 16177 16173 16075 16182 16184
spec 13909 1 13910
spec 12892 16166 16186
subst 16172 16174 16076 16185 16187
+ 117 16082
+ 4946 16189
+ 132 13732
+ 4927 16191
= 16192 12890
= 16191 1
+ 117 64
+ 1 16195
+ 132 4028
+ 5 16197
= 16198 8
spec 11320 64 11321
refl 16196
law 16201
subst 16199 16195 16166 16200 16202
spec 5896 64 11340
subst 16194 16196 16167 16203 16204
refl 16190
law 16206
subst 16193 16189 16167 16205 16207
+ 16163 1
+ 4927 133
= 16209 16210
+ 874 5
+ 16212 1
= 16213 13905
all 16214
spec 23 4946 1890
spec 16215 117 16216
spec 16211 16082 16217
subst 16165 16190 16168 16208 16218
subst 16165 16168 16076 16188 16219
+ 16074 14682
+ 16163 15397
= 16222 16209
= 15397 1
= 15397 59
subst 16225 6 11090 13480 16026
subst 16224 16089 16082 16139 16226
refl 16221
law 16228
subst 16223 14682 16082 16227 16229
= 16048 16035
= 16047 1
= 16047 1418
subst 16233 6 11090 13480 16065
subst 16232 16090 16074 16124 16234
refl 16032
law 16236
subst 16231 15973 16074 16235 16237
subst 16049 16221 16162 16230 16238
subst 16049 16162 16076 16220 16239
subst 16049 16076 16050 16161 16240
subst 16049 16050 16033 16073 16241
mp 16034 16046 16242
mp 16006 16031 16243
mp 6359 1890 16244
intro 16245
gen 16246
mp 121 1890 16247
intro 16248
dne 16249
intro 16250
intro 16251
gen 16252
gen 16253
gen 16254
mp 232 16005 16255
intro 16256
+ 5 198
= 16258 0
= 198 0
imp 16259 16260
imp 222 16261
all 16262
= 13496 0
imp 16264 1458
ind 222
intro 2579
mp 16265 16266 16267
= 9 0
nz 8
law 16270
s 18
= 16272 1
+ 17 6
= 1 16274
addS 5 1
law 16276
refl 16258
law 16278
subst 16275 16258 9 16277 16279
subst 16273 16258 0 1890 16280
mp 16269 16271 16281
intro 16282
dne 16283
intro 16284
intro 16285
gen 16286
mp 16263 16268 16287
gen 16288
mp 224 16257 16289
intro 16290
spec 6691 1 6692
spec 12506 5 16292
spec 7777 1 7778
mp 113 16294 1890
mp 192 16295 1890
mp 191 16293 16296
mp 209 16297 1890
mp 8878 8879 16298
intro 16299
dne 16300
intro 16301
intro 16302
gen 16303
gen 16304
mp 220 16291 16305
intro 16306
mp 197 14997 1890
= 639 117
imp 16309 89
all 16310
imp 16311 89
spec 16310 1 1890
+ 638 5
= 16314 1
= 1 138
refl 140
law 16317
subst 16316 140 17 1890 16318
subst 1972 17 140 16319 2425
= 16314 133
+ 51 5860
+ 117 198
+ 132 6
= 1 16324
= 16324 1
+ 132 11090
= 16327 1
+ 51 5913
= 16329 309
refl 5892
law 16331
subst 16330 118 5860 16157 16332
+ 132 309
+ 51 133
= 16334 16335
spec 11332 51 11333
spec 16336 1 16337
subst 16328 5892 16322 16333 16338
= 16324 133
refl 16323
law 16341
subst 16340 198 309 13510 16342
subst 16326 5891 16322 16339 16343
subst 16325 16323 16322 16344 16342
+ 5833 1
+ 5889 5
= 16347 1
+ 5889 1
= 16349 16335
spec 12905 117 12906
spec 16350 1 16351
subst 16348 5892 16322 16333 16352
= 16314 13
refl 742
law 16355
subst 16354 376 5833 11907 16356
subst 16315 16346 16322 16353 16357
subst 16315 16322 16323 16345 16358
subst 16321 198 5 14236 16359
subst 16315 140 17 16320 16360
mp 12501 16313 16361
intro 16362
mp 16312 1890 16363
intro 16364
gen 16365
mp 201 16308 16366
intro 16367
dne 16368
mp 12504 1890 16369
intro 16370
= 117 118
subst 16372 0 1 2397 5620
subst 6973 25 5 1890 16373
mp 37 1890 16374
intro 16375
dne 16376
mp 12504 1890 16377
intro 16378
mp 197 16371 16379
intro 16380
dne 16381
mp 12504 1890 16382
intro 16383
gen 16384
mp 112 1890 16385
intro 16386
dne 16387
intro 16388
intro 16389
gen 16390
gen 16391
mp 216 16307 16392
intro 16393
imp 191 89
= 8 173
imp 16396 89
all 16397
imp 16398 89
imp 16395 16399
all 16400
imp 211 16401
all 16402
imp 102 89
imp 16404 15331
all 16405
ind 211
mp 102 1890 2576
intro 16408
dne 16409
intro 16410
gen 16411
mp 16406 16407 16412
= 25 376
imp 16414 89
all 16415
imp 16416 89
spec 180 1 1890
spec 179 17 16418
spec 15968 1 1890
= 639 6
imp 16421 89
all 16422
imp 16423 89
imp 712 16424
spec 180 17 1890
spec 16425 1 16426
mp 126 16427 1890
subst 6688 198 5 14236 16428
mp 12504 1890 16429
intro 16430
mp 365 16420 16431
mp 357 16419 16432
subst 15384 198 5 14236 16433
mp 16417 1890 16434
intro 16435
gen 16436
mp 201 16308 16437
intro 16438
dne 16439
mp 16399 1890 16440
intro 16441
spec 102 6 1890
subst 15315 0 1 2397 16443
mp 16399 1890 16444
intro 16445
mp 197 16442 16446
intro 16447
dne 16448
intro 16449
gen 16450
intro 16451
gen 16452
mp 16403 16413 16453
mp 212 16394 16454
intro 16455
imp 16260 89
= 6 198
imp 16458 89
all 16459
imp 16460 89
imp 16457 16461
imp 203 16462
all 16463
= 0 198
imp 16465 89
all 16466
imp 16467 89
imp 1471 16468
ind 203
dne 3817
intro 16471
mp 16469 16470 16472
= 198 198
spec 16459 1 1890
refl 198
law 16476
mp 16474 16475 16477
intro 16478
intro 16479
intro 16480
gen 16481
mp 16464 16473 16482
mp 204 16456 16483
intro 16484
mp 191 16293 1890
spec 115 1 1890
spec 114 5 16487
subst 1612 5 1 1890 2477
mp 2394 16488 16489
mp 209 16486 16490
mp 8878 8879 16491
intro 16492
intro 16493
gen 16494
gen 16495
mp 195 16485 16496
intro 16497
nz 1
law 16499
= 16258 13466
+ 1 6
= 16502 13496
= 6 0
imp 16503 16504
+ 1 173
= 16506 13
= 173 5
imp 16507 16508
all 16509
spec 46 198 1890
spec 16510 0 16511
spec 16505 5 16512
= 16274 1
= 1 5613
refl 13466
law 16516
subst 16515 13466 5 13470 16517
subst 13446 5 13466 16518 1890
+ 17 11090
= 16520 1
+ 17 309
= 16522 13455
spec 11174 51 11175
spec 16523 1 16524
subst 16521 12361 13443 13453 16525
= 16274 25
subst 16527 198 309 13510 16279
subst 16514 12360 13443 16526 16528
subst 16514 13443 7 13485 16529
subst 16514 7 13466 16519 16530
mp 16501 16513 16531
mp 16260 16500 16532
mp 89 1890 16533
intro 16534
gen 16535
mp 184 1890 16536
intro 16537
dne 16538
intro 16539
gen 16540
mp 187 16498 16541
intro 16542
spec 15661 1 1890
+ 376 5
= 16545 198
= 1 140
refl 25
law 16548
subst 16547 25 5 1890 16549
subst 1612 5 25 16550 2477
= 16545 1
+ 51 42
s 25
s 140
= 1 16555
= 16555 1
+ 42 51
+ 5 117
+ 16559 51
= 16560 1
+ 1 5831
spec 12362 17 12364
+ 1 5859
+ 5 5864
= 16565 8
refl 16564
law 16567
subst 16566 5859 5831 5863 16568
+ 16559 1
= 16570 11172
spec 22 17 10876
spec 16571 51 16572
subst 16561 16564 16562 16569 16573
subst 16561 16562 16553 16563 16574
s 42
= 1 16560
+ 42 0
s 16578
+ 16559 0
s 16580
= 16581 198
add0 42
law 16583
refl 16579
law 16585
subst 16582 16578 42 16584 16586
addS 42 0
law 16588
subst 16561 16579 16576 16587 16589
refl 16558
law 16591
subst 16577 16558 16576 16590 16592
= 16555 198
spec 5861 1 5862
refl 16554
law 16596
subst 16594 25 42 16595 16597
subst 16557 16576 16558 16593 16598
subst 16557 16558 16553 16575 16599
subst 16556 16554 16553 16600 16597
+ 5833 5
= 16602 1
+ 51 140
= 16604 309
refl 13455
law 16606
subst 16605 25 42 16595 16607
= 16346 5892
spec 12905 17 12906
spec 16609 1 16610
subst 16603 13455 16553 16608 16611
= 16545 13
refl 174
law 16614
subst 16613 173 5831 5879 16615
subst 16552 13454 16553 16612 16616
subst 16552 16553 16554 16601 16617
subst 16546 25 5 16551 16618
mp 175 16544 16619
intro 16620
mp 15663 1890 16621
intro 16622
gen 16623
mp 112 1890 16624
intro 16625
dne 16626
intro 16627
gen 16628
gen 16629
mp 181 16543 16630
intro 16631
spec 135 1 1890
+ 118 5
= 16634 18
= 5914 118
= 5913 117
imp 16636 16637
= 8333 8
= 8332 5
imp 16639 16640
all 16641
spec 40 118 1890
spec 16642 17 16643
spec 16638 5 16644
+ 5913 17
= 16646 1
+ 1 16559
+ 138 5
= 1 16649
= 16649 1
+ 5826 5
= 16652 1
+ 5 5860
spec 32 117 11190
+ 17 5913
= 16656 25
refl 11172
law 16658
subst 16657 118 5860 16157 16659
+ 5826 1
+ 17 133
= 16661 16662
spec 10834 117 10835
spec 16663 1 16664
subst 16653 11172 16654 16660 16665
subst 16653 16654 16648 16655 16666
= 16649 13
spec 11320 5 11321
refl 164
law 16670
subst 16668 140 16559 16669 16671
subst 16651 16570 16648 16667 16672
subst 16650 164 16648 16673 16671
+ 5860 5
+ 16079 17
= 16676 1
+ 1 140
+ 5 138
= 16679 8
refl 16678
law 16681
subst 16680 140 16559 16669 16682
+ 16079 1
= 16684 5895
spec 22 117 10876
spec 16685 5 16686
subst 16677 16678 16648 16683 16687
= 16646 42
refl 16634
law 16690
subst 16689 118 5860 16157 16691
subst 16647 16675 16648 16688 16692
subst 16647 16648 164 16674 16693
subst 16647 164 18 1890 16694
mp 16635 16645 16695
mp 119 16633 16696
intro 16697
mp 137 1890 16698
intro 16699
gen 16700
mp 167 1890 16701
intro 16702
dne 16703
intro 16704
gen 16705
gen 16706
gen 16707
mp 172 16632 16708
intro 16709
+ 1128 1
= 16711 151
imp 16712 89
all 16713
imp 16714 89
+ 5685 1
= 16716 1128
imp 16717 89
all 16718
imp 16719 89
+ 4946 1418
+ 1128 16721
= 16722 151
spec 16718 16721 1890
+ 4927 64
+ 5685 16725
= 16726 1048
= 1 10722
refl 552
law 16729
subst 16728 552 132 1890 16730
subst 9673 132 552 16731 9675
* 10722 5
+ 4927 16733
+ 5685 16734
* 10722 1
= 16735 16736
= 1 5913
refl 118
law 16739
subst 16738 118 17 1890 16740
subst 1972 17 118 16741 2425
= 16735 1
+ 4946 874
+ 2708 16744
+ 64 16745
* 552 118
* 10722 5913
= 1 16748
= 16748 1
+ 5 272
* 16751 5860
+ 17 589
* 16753 16079
= 16754 1
+ 64 4946
+ 2708 874
+ 16756 16757
+ 4028 4927
+ 927 7222
+ 16759 16760
= 16761 1
+ 4946 16757
+ 64 16763
+ 4927 16760
+ 4028 16765
= 16766 11570
+ 4927 10804
+ 927 12890
= 16768 16769
spec 13909 2708 13910
spec 16770 874 16771
refl 16764
law 16773
subst 16767 16763 16745 16772 16774
+ 16759 1
= 16776 16179
spec 11680 4946 11681
spec 16777 16757 16778
subst 16762 16764 16746 16775 16779
* 5 5860
* 272 5860
+ 16781 16782
* 17 16079
* 589 16079
+ 16784 16785
= 16786 1
+ 16756 16782
+ 16759 16785
= 16789 16776
= 16785 1
+ 1273 1128
+ 7099 5685
= 16793 1
+ 2708 1128
+ 927 5685
= 16796 10804
spec 11401 117 11402
refl 16795
law 16799
subst 16797 1128 874 16798 16800
+ 1 5685
= 16793 16802
refl 16792
law 16804
subst 16803 1273 2708 11403 16805
subst 16794 16795 16757 16801 16806
* 589 8
+ 7099 1544
= 16808 16809
* 596 8
* 596 5
+ 16812 2072
= 16811 16813
all 16814
spec 74 272 1890
spec 16815 1 16816
spec 16810 117 16817
subst 16791 16792 16757 16807 16818
refl 16788
law 16820
subst 16790 16782 16757 16819 16821
+ 1 16785
= 16786 16823
= 16784 1
+ 59 4946
+ 69 4927
= 16827 13754
refl 16826
law 16829
subst 16828 59 64 12950 16830
spec 10944 1 10945
spec 72 117 16832
subst 16825 16826 16756 16831 16833
refl 16783
law 16835
subst 16824 16781 16756 16834 16836
subst 16787 16788 16758 16822 16837
* 16753 1
+ 70 1544
= 16839 16840
* 140 1
+ 331 59
= 16842 16843
all 16844
spec 80 5 1890
spec 16845 272 16846
spec 16841 5860 16847
subst 16755 16783 16758 16838 16848
subst 16755 16758 16746 16780 16849
* 16751 118
* 16753 5913
= 16852 16839
refl 16851
law 16854
subst 16853 118 5860 16157 16855
* 1 5913
= 16748 16857
spec 11035 5 11036
refl 16747
law 16860
subst 16858 552 16751 16859 16861
subst 16750 16851 16752 16856 16862
subst 16750 16752 16746 16850 16863
subst 16749 16747 16746 16864 16861
+ 2708 4946
+ 64 16866
+ 874 16867
+ 927 4927
+ 4028 16869
+ 7222 16870
= 16871 1
+ 874 16866
+ 64 16873
+ 7222 16869
+ 4028 16875
= 16876 11570
= 16875 1
+ 874 4946
+ 2708 16879
+ 7222 4927
+ 927 16881
= 16882 10804
+ 7222 1
+ 1 7222
= 16884 16885
spec 15 874 1890
spec 16886 4946 16887
refl 16880
law 16889
subst 16883 16879 16744 16888 16890
+ 7222 10804
+ 927 16884
= 16892 16893
+ 7249 8
+ 7249 1
+ 5 16896
= 16895 16897
all 16898
spec 34 874 1890
spec 16899 2708 16900
spec 16894 4946 16901
subst 16878 16880 16745 16891 16902
refl 16874
law 16904
subst 16877 16873 16745 16903 16905
+ 7222 11570
+ 4028 16884
= 16907 16908
spec 16899 64 16900
spec 16909 16866 16910
subst 16872 16874 16746 16906 16911
* 552 1
+ 4946 16913
+ 874 16914
+ 7222 16734
= 16916 16884
= 16734 1
+ 64 2708
+ 4946 16919
+ 4028 927
+ 4927 16921
= 16922 1
+ 4946 2708
+ 64 16924
+ 4927 927
+ 4028 16926
= 16927 11570
spec 13755 2708 13756
refl 16925
law 16930
subst 16928 16924 16866 16929 16931
spec 16180 2708 16181
subst 16923 16925 16867 16932 16933
= 16734 12890
= 16733 1
* 16751 1
* 16753 5
= 16938 1
+ 59 1273
+ 69 7099
= 16941 1
+ 64 1273
+ 4028 7099
= 16944 11570
refl 16943
law 16946
subst 16945 1273 2708 11403 16947
= 16941 11407
refl 16940
law 16950
subst 16949 59 64 12950 16951
subst 16942 16943 16919 16948 16952
spec 16841 1 16847
subst 16939 16940 16919 16953 16954
= 16733 64
refl 16913
law 16957
subst 16956 552 16751 16859 16958
subst 16936 16937 16919 16955 16959
refl 16914
law 16961
subst 16935 16913 16919 16960 16962
subst 16918 16920 16867 16934 16963
refl 16915
law 16965
subst 16917 16914 16867 16964 16966
+ 1 16734
= 16735 16968
+ 1128 16914
refl 16970
law 16971
subst 16969 1128 874 16798 16972
subst 16743 16915 16868 16967 16973
subst 16743 16868 16746 16912 16974
subst 16743 16746 16747 16865 16975
subst 16737 118 17 16742 16976
subst 16727 552 132 16732 16977
mp 16723 16724 16978
intro 16979
mp 16720 1890 16980
intro 16981
gen 16982
mp 121 1890 16983
intro 16984
dne 16985
mp 16715 1890 16986
intro 16987
gen 16988
mp 136 1890 16989
intro 16990
dne 16991
intro 16992
intro 16993
gen 16994
gen 16995
gen 16996
gen 16997
mp 163 16710 16998
intro 16999
+ 5823 1
= 17001 138
imp 17002 89
all 17003
imp 17004 89
+ 1131 1
= 17006 5823
imp 17007 89
all 17008
imp 17009 89
+ 5823 8
= 17011 138
spec 17008 8 1890
+ 1131 18
= 17014 5860
+ 10722 1
= 17014 17016
= 17014 1
+ 5 5886
+ 1 17019
+ 552 118
+ 10722 5913
= 1 17022
= 17022 1
+ 16751 5860
+ 16753 16079
= 17026 1
+ 1 5886
+ 5 17028
spec 32 5886 11190
+ 272 5860
+ 5 17031
+ 589 16079
+ 17 17033
= 17034 25
= 17033 1
+ 1 5823
+ 5 1131
= 17038 8
spec 11035 117 11036
refl 17037
law 17041
subst 17039 5823 5886 17040 17042
+ 596 8
+ 5 2026
= 17044 17045
all 17046
spec 34 272 1890
spec 17047 1 17048
spec 5851 117 17049
subst 17036 17037 17028 17043 17050
refl 17032
law 17052
subst 17035 17031 17028 17051 17053
+ 16753 1
+ 17 1493
= 17055 17056
spec 10834 272 10835
spec 17057 5860 17058
subst 17027 17032 17029 17054 17059
subst 17027 17029 17020 17030 17060
+ 16751 118
+ 16753 5913
= 17063 17055
refl 17062
law 17065
subst 17064 118 5860 16157 17066
+ 1 5913
= 17022 17068
refl 17021
law 17070
subst 17069 552 16751 16859 17071
subst 17024 17062 17025 17067 17072
subst 17024 17025 17020 17061 17073
subst 17023 17021 17020 17074 17071
+ 5886 13
+ 132 589
+ 17077 10885
= 17078 1
+ 1 16751
+ 117 17080
+ 5 16753
+ 132 17082
= 17083 1
+ 117 16751
+ 1 17085
+ 132 16753
+ 5 17087
= 17088 8
+ 132 25
= 17090 16662
spec 11332 5 11333
spec 17091 272 17092
refl 17086
law 17094
subst 17089 17085 17019 17093 17095
spec 5896 16751 11340
subst 17084 17086 17020 17096 17097
+ 272 13
+ 117 17099
+ 589 10885
+ 132 17101
= 17102 133
= 17101 1
+ 1 552
+ 5 10722
= 17106 8
refl 17105
law 17108
subst 17107 552 16751 16859 17109
spec 5851 5 17049
subst 17104 17105 17080 17110 17111
refl 17100
law 17113
subst 17103 17099 17080 17112 17114
+ 17077 1
+ 132 1493
= 17116 17117
+ 552 1
= 17119 11329
all 17120
spec 23 117 1890
spec 17121 272 17122
spec 17118 13 17123
subst 17079 17100 17081 17115 17124
subst 17079 17081 17020 17098 17125
+ 5886 8
+ 17077 18
= 17128 17116
refl 17127
law 17130
subst 17129 8 13 11132 17131
+ 1 18
= 17014 17133
refl 17011
law 17135
subst 17134 5823 5886 17040 17136
subst 17018 17127 17076 17132 17137
subst 17018 17076 17020 17126 17138
subst 17018 17020 17021 17075 17139
subst 17017 118 17 16742 17140
subst 17015 552 132 16732 17141
mp 17012 17013 17142
intro 17143
mp 17010 1890 17144
intro 17145
gen 17146
mp 121 1890 17147
intro 17148
dne 17149
mp 17005 1890 17150
intro 17151
gen 17152
mp 136 1890 17153
intro 17154
dne 17155
intro 17156
intro 17157
gen 17158
gen 17159
gen 17160
gen 17161
mp 150 17000 17162
intro 17163
= 5894 17
spec 3257 8 1890
+ 272 18
= 17167 1
= 17167 13
= 1 8332
subst 17170 5913 117 1890 8454
refl 117
law 17172
subst 2092 117 5913 17171 17173
+ 1 16079
+ 8332 5
= 1 17176
= 17176 1
+ 8634 5
= 17179 1
+ 5 9706
spec 32 132 11190
+ 17 552
= 17183 25
spec 5840 1 5841
refl 5895
law 17186
subst 17184 133 9706 17185 17187
+ 8634 1
+ 17 1334
= 17189 17190
spec 10834 132 10835
spec 17191 1 17192
subst 17180 5895 17181 17188 17193
subst 17180 17181 17175 17182 17194
= 17176 13
spec 5840 5 5841
refl 5914
law 17198
subst 17196 5913 16079 17197 17199
subst 17178 16684 17175 17195 17200
subst 17177 5914 17175 17201 17199
+ 132 13
+ 272 10885
= 17204 1
+ 5 8332
= 17206 8
refl 17068
law 17208
subst 17207 5913 16079 17197 17209
spec 5852 1 5853
spec 11331 5 17211
subst 17205 17068 17175 17210 17212
= 17167 1334
refl 5894
law 17215
subst 17214 8 13 11132 17216
subst 17168 17203 17175 17213 17217
subst 17168 17175 5914 17202 17218
subst 17169 5913 117 17174 17219
subst 17168 118 17 16742 17220
mp 17165 17166 17221
intro 17222
mp 3259 1890 17223
intro 17224
gen 17225
mp 121 1890 17226
intro 17227
dne 17228
mp 1319 1890 17229
intro 17230
gen 17231
mp 121 1890 17232
intro 17233
dne 17234
intro 17235
intro 17236
gen 17237
gen 17238
gen 17239
mp 131 17164 17240
intro 17241
= 13466 1
spec 111 0 1890
= 5613 1
subst 17245 5 1 1890 13470
mp 17243 17244 17246
intro 17247
intro 17248
gen 17249
gen 17250
mp 116 17242 17251
intro 17252
= 13491 198
spec 105 51 1890
= 1 6
subst 17256 198 309 13510 16477
subst 13495 309 198 17257 13493
mp 17254 17255 17258
intro 17259
gen 17260
mp 108 17253 17261
intro 17262
spec 100 1 1890
spec 3 1 1890
mp 3 17264 17265
intro 17266
gen 17267
mp 103 17263 17268
intro 17269
= 13496 1
spec 95 0 1890
mp 17271 17272 13500
intro 17273
gen 17274
mp 98 17270 17275
intro 17276
spec 90 1 1890
mp 56 17278 1915
intro 17279
gen 17280
mp 93 17277 17281
intro 17282
* 69 198
* 17 226
= 17284 17285
imp 84 17286
all 17287
* 59 0
* 1 0
* 5 17290
= 17289 17291
ind 84
* 69 0
= 17294 1
* 5 0
= 2593 70
= 1 17296
mul0 1
law 17299
refl 17290
law 17301
subst 17298 17290 0 17300 17302
refl 17296
law 17304
subst 17297 0 17290 17303 17305
= 1 2593
mul0 5
law 17308
subst 17307 17296 0 17309 17305
subst 2365 17296 17291 17306 17310
mul0 59
law 17312
subst 17295 0 17291 17311 17313
mp 17292 17293 17314
* 426 6
= 17316 1
+ 82 69
* 426 5
+ 17319 426
= 17320 1
+ 83 69
+ 14158 426
= 17323 1
+ 59 5
* 17 17325
+ 69 17
* 117 17327
= 17328 331
= 1 16053
mulS 5 1
law 17331
refl 226
law 17333
subst 17330 226 17325 17332 17334
refl 17326
law 17336
subst 17329 17325 226 17335 17337
= 1 17328
+ 69 1
* 117 17340
+ 14158 331
= 17341 17342
spec 11746 59 11747
spec 17343 5 17344
subst 17339 17326 17322 17345 17337
subst 17324 17326 17285 17338 17346
= 17320 13249
refl 17318
law 17349
subst 17348 82 83 1890 17350
subst 17321 17322 17285 17347 17351
mulS 69 1
law 17353
subst 17317 17318 17285 17352 17354
intro 17355
gen 17356
mp 17288 17315 17357
gen 17358
gen 17359
mp 87 17283 17360
intro 17361
+ 117 17
* 17363 5
= 17364 1
* 1 18
* 5 17363
= 17367 1
+ 1369 64
+ 4946 4028
= 17370 1
+ 70 64
+ 153 4028
= 17373 2531
spec 66 1 1890
spec 65 5 17375
refl 17372
law 17377
subst 17374 64 59 17376 17378
= 17370 16133
spec 65 17 17375
refl 17369
law 17382
subst 17380 1369 70 17381 17383
subst 17371 17372 77 17379 17384
* 5 118
+ 4946 59
= 17386 17387
spec 73 17 10980
spec 17388 5 17389
subst 17368 17369 77 17385 17390
* 17363 1
* 1 17363
= 17392 17393
spec 66 18 1890
spec 17394 1 17395
subst 17365 17366 77 17391 17396
gen 17397
gen 17398
gen 17399
mp 81 17362 17400
intro 17401
* 17 16258
+ 69 225
= 17403 17404
imp 72 17405
all 17406
* 5 13496
+ 59 17296
= 17408 17409
ind 72
* 17 13466
= 17412 1
= 69 1
+ 59 0
+ 69 0
= 17416 17340
refl 17415
law 17418
subst 17417 0 17296 17310 17419
= 1 17416
add0 59
law 17422
subst 17421 17415 59 17423 17419
subst 17414 17415 17409 17420 17424
= 17412 70
refl 17408
law 17427
subst 17426 13496 1 13500 17428
subst 17413 59 17409 17425 17429
mp 17410 17411 17430
* 117 16274
= 17432 1
* 17 9
* 117 16272
= 17435 1
+ 68 17
* 117 18
+ 17438 117
= 17439 1
+ 71 17
+ 426 153
+ 17442 117
= 17443 1
+ 70 17
+ 69 17445
+ 153 117
+ 426 17447
+ 426 1
= 17448 17449
mulS 17 1
law 17451
subst 15974 225 17445 17452 15976
refl 17446
law 17454
subst 17450 17445 225 17453 17455
+ 17442 1
+ 426 2531
= 17457 17458
+ 4925 5
+ 17460 1
+ 4925 8
= 17461 17462
all 17463
spec 23 69 1890
spec 17464 70 17465
spec 17459 17 17466
subst 17444 17446 17404 17456 17467
= 17439 5860
refl 17437
law 17470
subst 17469 68 71 1890 17471
subst 17440 17441 17404 17468 17472
mulS 17 8
law 17474
subst 17436 17437 17404 17473 17475
= 17432 331
refl 17403
law 17478
subst 17477 16258 9 16277 17479
subst 17433 17434 17404 17476 17480
intro 17481
gen 17482
mp 17407 17431 17483
gen 17484
gen 17485
mp 75 17402 17486
intro 17487
= 226 15018
imp 65 17489
all 17490
= 17290 48
ind 65
= 17296 1
subst 2516 48 0 2514 2518
subst 17494 0 48 17495 17300
mp 17492 17493 17496
= 16053 1
= 17327 1
+ 64 5
* 6 17
= 1 17501
spec 62 1 1890
spec 61 5 17503
refl 15018
law 17505
subst 17502 15018 17500 17504 17506
= 17327 42
refl 17325
law 17509
subst 17508 59 64 1890 17510
subst 17499 17500 15018 17507 17511
subst 17498 17325 15018 17512 17332
intro 17513
gen 17514
mp 17491 17497 17515
gen 17516
mp 67 17488 17517
intro 17518
* 6 198
+ 226 198
= 17520 17521
imp 61 17522
all 17523
+ 17290 0
= 15141 17525
ind 61
= 15145 1
+ 17296 0
= 1 17529
add0 17290
law 17531
refl 17525
law 17533
subst 17530 17525 17290 17532 17534
subst 2365 17290 17525 17535 17303
subst 17528 0 17525 17536 15149
mp 17526 17527 17537
* 173 6
= 17539 1
+ 13719 173
= 17541 1
+ 60 6
+ 69 5
+ 17544 173
= 17545 1
+ 60 5
s 17547
+ 17544 17
s 17549
= 17550 1
+ 17325 1
s 17552
+ 17327 5
s 17554
= 17555 1
+ 17325 198
+ 17327 6
= 17558 16502
refl 17557
law 17560
subst 17559 17325 226 17335 17561
= 1 17558
addS 17325 1
law 17564
subst 17563 17557 17553 17565 17561
subst 17556 17557 17521 17562 17566
= 17550 198
+ 17544 1
+ 17340 5
= 17569 17570
+ 522 1
+ 17449 5
= 17572 17573
all 17574
spec 29 59 1890
spec 17575 1 17576
spec 17571 5 17577
refl 17548
law 17579
subst 17568 17547 17552 17578 17580
subst 17551 17553 17521 17567 17581
addS 60 5
law 17583
subst 17546 17548 17521 17582 17584
= 17541 16506
subst 17586 58 60 1890 15269
subst 17542 17543 17521 17585 17587
mulS 6 1
law 17589
subst 17540 15267 17521 17588 17590
intro 17591
gen 17592
mp 17524 17538 17593
gen 17594
mp 63 17519 17595
intro 17596
* 51 198
= 17598 198
imp 56 17599
all 17600
* 51 0
= 17602 0
ind 56
mul0 51
law 17605
mp 17603 17604 17606
* 51 6
= 17608 1
+ 55 51
+ 238 51
= 17611 1
+ 55 0
s 17613
+ 238 0
s 17615
= 17616 1
s 55
= 239 198
refl 17618
law 17620
subst 17619 55 1 1890 17621
= 17616 198
add0 55
law 17624
refl 17614
law 17626
subst 17623 17613 55 17625 17627
subst 17617 17618 198 17622 17628
addS 55 0
law 17630
subst 17612 17614 198 17629 17631
mulS 51 1
law 17633
subst 17609 17610 198 17632 17634
intro 17635
gen 17636
mp 17601 17607 17637
mp 57 17597 17638
intro 17639
= 10927 1
+ 17290 1
+ 17296 5
= 17643 1
= 17643 13
refl 17642
law 17646
subst 17645 17290 0 17300 17647
subst 17644 2 1 17265 17648
mulS 1 0
law 17650
subst 17641 17642 1 17649 17651
gen 17652
mp 54 17640 17653
intro 17654
* 0 198
= 17656 0
imp 49 17657
all 17658
* 0 0
= 17660 0
ind 49
mul0 0
law 17663
mp 17661 17662 17664
* 0 6
= 17666 1
+ 48 0
+ 2515 0
= 17669 1
add0 48
law 17671
subst 17670 48 0 1890 17672
mulS 0 1
law 17674
subst 17667 17668 0 17673 17675
intro 17676
gen 17677
mp 17659 17665 17678
mp 50 17655 17679
intro 17680
= 118 25
imp 17682 6359
= 133 8
imp 17684 2977
all 17685
spec 40 17 1890
spec 17686 5 17687
spec 17683 1 17688
= 140 1
= 16559 1
spec 14 5 13492
subst 17691 13 8 17692 1890
subst 17690 42 8 17693 16595
mp 36 17689 17694
intro 17695
gen 17696
gen 17697
gen 17698
mp 47 17681 17699
intro 17700
+ 17 198
= 17702 16258
imp 17703 37
imp 38 17704
all 17705
= 13466 13496
imp 17707 109
ind 38
subst 17245 13496 1 13500 1890
subst 2457 13466 1 17710 16518
intro 17711
mp 17708 17709 17712
= 16554 9
inj 25 8
law 17715
+ 117 6
= 17717 1
subst 17718 16258 9 16277 1890
= 1 17717
addS 17 1
law 17721
refl 17702
law 17723
subst 17720 17702 16554 17722 17724
subst 16557 17702 9 17719 17725
mp 17714 17716 17726
mp 36 1890 17727
intro 17728
intro 17729
gen 17730
mp 17706 17713 17731
gen 17732
gen 17733
mp 41 17701 17734
intro 17735
+ 117 18
= 17737 1
+ 17363 5
= 17739 1
+ 10885 1
+ 17 117
+ 17742 1
= 17743 11597
spec 10834 17 10835
spec 17744 1 17745
= 17739 13
spec 5861 5 5862
refl 19
law 17749
subst 17747 18 10885 17748 17750
subst 17740 17741 31 17746 17751
= 1 17739
+ 17363 1
= 17754 11596
spec 5916 5 5917
spec 17755 1 17756
subst 17753 19 20 17757 17750
subst 17738 19 31 17752 17758
gen 17759
gen 17760
gen 17761
mp 35 17736 17762
intro 17763
+ 17 13
+ 140 17
= 1 17766
spec 5916 1 5917
spec 10833 5 17768
refl 26
law 17770
subst 17767 26 17765 17769 17771
= 17737 118
refl 20
law 17774
subst 17773 8 13 11132 17775
subst 17738 17765 26 17772 17776
subst 17740 20 26 17777 17757
gen 17778
gen 17779
gen 17780
mp 30 17764 17781
intro 17782
+ 18 198
+ 17 16258
= 17784 17785
imp 21 17786
all 17787
+ 8 0
+ 5 13496
= 17789 17790
ind 21
+ 18 0
= 17793 1
= 18 25
= 1 13466
refl 13496
law 17797
subst 17796 13496 1 13500 17798
refl 8
law 17800
subst 17795 1 13496 17799 17801
add0 8
law 17803
subst 17794 8 17790 17802 17804
mp 17791 17792 17805
+ 17363 6
= 17807 1
s 19
s 17739
= 17810 1
s 20
s 17737
= 17813 1
+ 17 9
+ 117 16272
= 17816 118
refl 17815
law 17818
subst 17817 9 16258 16280 17819
= 1 17816
addS 17 8
law 17822
subst 17821 17815 17812 17823 17819
subst 17814 17815 17785 17820 17824
= 17810 198
refl 17809
law 17827
subst 17826 19 20 1890 17828
subst 17811 17812 17785 17825 17829
addS 18 1
law 17831
subst 17808 17809 17785 17830 17832
intro 17833
gen 17834
mp 17788 17806 17835
gen 17836
gen 17837
mp 24 17783 17838
intro 17839
= 16258 13438
imp 14 17841
all 17842
= 13496 2
ind 14
+ 0 5
= 1 17846
refl 2
law 17848
subst 17847 2 1 17265 17849
subst 17243 1 2 17850 13500
mp 17844 17845 17851
s 13
= 1 13441
spec 11 1 1890
spec 10 5 17855
subst 17854 13438 17853 17856 13512
= 16272 198
refl 9
law 17859
subst 17858 8 13 1890 17860
subst 16273 17853 13438 17857 17861
subst 16514 9 13438 17862 16277
intro 17863
gen 17864
mp 17843 17852 17865
gen 17866
mp 16 17840 17867
intro 17868
+ 6 198
s 16258
= 17870 17871
imp 10 17872
all 17873
+ 198 0
= 17875 13497
ind 10
+ 6 0
= 17878 1
subst 16458 1 13496 17799 16477
add0 198
law 17881
subst 17879 198 13497 17880 17882
mp 17876 17877 17883
+ 173 6
= 17885 1
s 7
s 13444
= 17888 1
s 9
s 16272
= 17891 198
refl 17890
law 17893
subst 17892 9 16258 16280 17894
= 17888 198
refl 17887
law 17897
subst 17896 7 9 1890 17898
subst 17889 17890 17871 17895 17899
addS 6 1
law 17901
subst 17886 17887 17871 17900 17902
intro 17903
gen 17904
mp 17874 17884 17905
gen 17906
mp 12 17869 17907
intro 17908
+ 0 198
= 17910 198
imp 3 17911
all 17912
+ 0 0
= 17914 0
ind 3
add0 0
law 17917
mp 17915 17916 17918
+ 0 6
= 17920 1
s 2
s 17846
= 17923 198
refl 17922
law 17925
subst 17924 2 1 1890 17926
addS 0 1
law 17928
subst 17921 17922 198 17927 17929
intro 17930
gen 17931
mp 17913 17919 17932
mp 4 17909 17933"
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 10 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = (Nat.succ 0)))))) :=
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
