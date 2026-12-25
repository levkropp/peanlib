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
  peanis_table% "v n1
v n0
* 0 1
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n10
= 2 20
imp 21 5
all 22
imp 23 5
v n8
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
v n6
* 33 1
= 34 20
imp 35 5
all 36
imp 37 5
v n7
= 34 39
imp 40 5
all 41
imp 42 5
= 2 39
imp 44 5
all 45
imp 46 5
imp 29 47
imp 8 48
all 49
imp 50 5
imp 43 51
imp 52 5
imp 53 5
imp 38 54
imp 55 5
v n5
* 57 1
= 58 9
imp 59 5
all 60
imp 61 5
= 58 25
imp 63 5
all 64
imp 65 5
= 2 33
imp 67 5
all 68
imp 69 5
imp 13 70
imp 24 71
all 72
imp 73 5
imp 66 74
imp 75 5
imp 76 5
imp 62 77
imp 78 5
+ 15 1
= 80 33
imp 81 5
all 82
imp 83 5
= 80 57
imp 85 5
all 86
imp 87 5
v n3
* 57 89
= 90 9
v n4
v n2
* 92 93
= 94 25
* 92 0
= 96 39
= 58 33
* 57 92
= 2 99
imp 100 5
all 101
imp 102 5
* 89 93
= 2 104
imp 105 5
all 106
imp 107 5
imp 108 16
imp 103 109
all 110
* 33 57
* 112 1
* 20 9
= 113 114
imp 115 5
all 116
imp 117 5
* 25 39
= 113 119
imp 120 5
all 121
imp 122 5
* 3 20
= 2 124
imp 125 5
all 126
imp 127 5
* 9 25
= 2 129
imp 130 5
all 131
imp 132 5
* 39 33
= 2 134
imp 135 5
all 136
imp 137 5
imp 133 138
imp 128 139
all 140
imp 141 5
imp 123 142
imp 143 5
imp 144 5
imp 118 145
imp 146 5
imp 147 5
imp 111 148
imp 149 5
imp 98 150
imp 97 151
imp 95 152
imp 91 153
imp 88 154
imp 84 155
imp 79 156
imp 56 157
imp 32 158
imp 19 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169
= 80 0
imp 171 5
all 172
imp 173 5
* 93 0
+ 175 175
+ 176 1
= 177 14
imp 178 5
all 179
imp 180 5
= 0 14
imp 181 182
imp 174 183
all 184
all 185
* 0 0
+ 187 1
= 188 187
imp 189 5
all 190
imp 191 5
s 187
+ 193 1
s 0
* 195 195
= 194 196
imp 197 5
all 198
imp 199 5
imp 200 5
imp 192 201
imp 202 5
all 203
* 14 0
* 14 15
+ 205 206
+ 207 1
* 93 15
+ 205 209
= 208 210
imp 211 5
all 212
imp 213 5
all 214
all 215
imp 216 5
imp 204 217
imp 218 5
imp 219 5
imp 186 220
imp 221 5
imp 222 5
imp 170 223
imp 224 5"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 65 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 61 8
imp 100 95
all 101
imp 102 95
all 103
= 65 1
imp 105 95
all 106
imp 107 95
all 108
= 11 8
imp 110 95
all 111
imp 112 95
all 113
= 5 8
imp 115 95
all 116
imp 117 95
all 118
= 8 0
= 28 8
imp 121 95
all 122
imp 123 95
imp 120 124
all 125
all 126
v n3
+ 128 0
= 129 20
imp 130 95
all 131
imp 132 95
= 129 8
imp 134 95
all 135
imp 136 95
imp 124 137
imp 133 138
all 139
all 140
all 141
v n4
+ 143 0
= 144 128
imp 145 95
all 146
imp 147 95
+ 143 20
+ 149 0
+ 128 8
= 150 151
imp 152 95
all 153
imp 154 95
imp 124 155
imp 148 156
all 157
all 158
all 159
all 160
* 143 20
+ 162 0
* 128 8
= 163 164
imp 165 95
all 166
imp 167 95
imp 124 168
imp 148 169
all 170
all 171
all 172
all 173
+ 151 0
= 175 21
imp 176 95
all 177
imp 178 95
imp 179 133
all 180
all 181
all 182
s 20
+ 184 0
= 185 9
imp 186 95
all 187
imp 188 95
imp 124 189
all 190
all 191
= 10 8
imp 193 95
all 194
imp 195 95
imp 196 95
all 197
= 185 8
imp 199 95
all 200
imp 201 95
imp 120 95
imp 202 203
all 204
all 205
= 0 1
imp 207 95
s 0
= 8 209
imp 210 95
all 211
imp 212 95
imp 208 213
all 214
imp 124 95
= 11 20
imp 217 95
all 218
imp 219 95
imp 216 220
all 221
all 222
imp 203 202
imp 124 224
all 225
all 226
imp 220 120
imp 124 228
all 229
all 230
= 11 1
imp 232 207
all 233
all 234
* 20 209
* 8 209
= 236 237
imp 238 40
imp 133 239
all 240
all 241
all 242
all 239
all 244
all 245
imp 232 95
all 247
imp 248 95
imp 249 207
all 250
= 65 20
imp 252 95
all 253
imp 254 95
imp 255 255
imp 108 256
all 257
imp 258 95
imp 98 259
imp 260 95
imp 261 95
imp 108 262
imp 263 95
all 264
+ 57 0
= 266 8
imp 267 95
all 268
imp 269 95
imp 270 213
all 271
= 266 9
imp 273 95
all 274
imp 275 95
all 276
s 128
= 10 278
imp 279 95
all 280
imp 281 95
* 278 0
+ 283 8
= 284 20
imp 285 95
all 286
imp 287 95
imp 288 95
imp 282 289
imp 290 95
imp 291 95
all 292
imp 293 95
all 294
all 295
= 10 128
imp 297 95
all 298
imp 299 95
+ 75 0
= 301 128
imp 302 95
imp 300 303
imp 304 95
imp 305 95
all 306
imp 307 95
imp 308 95
all 309
imp 310 95
imp 270 311
all 312
all 313
= 20 1
= 0 128
imp 315 316
= 266 128
imp 318 95
all 319
imp 320 95
* 128 0
+ 322 8
= 323 143
imp 324 95
all 325
imp 326 95
imp 327 95
imp 300 328
imp 329 95
imp 321 330
imp 331 95
imp 317 332
imp 333 95
imp 305 334
all 335
all 336
all 337
all 338
= 8 1
= 0 20
imp 340 341
= 266 20
imp 343 95
all 344
imp 345 95
= 10 20
imp 347 95
all 348
imp 349 95
+ 76 8
= 351 128
imp 352 95
all 353
imp 354 95
imp 355 95
imp 350 356
imp 357 95
imp 346 358
imp 359 95
imp 342 360
imp 361 95
imp 362 95
all 363
imp 364 95
all 365
all 366
imp 189 124
all 368
all 369
= 65 128
imp 371 95
all 372
imp 373 95
= 65 143
imp 375 95
all 376
imp 377 95
imp 374 255
imp 378 379
all 380
imp 381 95
imp 255 382
imp 383 95
imp 384 95
imp 374 385
imp 386 95
imp 378 255
imp 374 388
all 389
imp 390 95
imp 374 391
imp 392 95
imp 393 95
imp 255 394
imp 395 95
imp 387 396
all 397
all 398
all 399
= 322 20
imp 401 95
all 402
imp 403 95
= 322 21
imp 405 95
all 406
imp 407 95
= 322 8
imp 409 95
all 410
imp 411 95
imp 408 412
imp 404 413
all 414
all 415
all 416
imp 408 404
imp 412 418
all 419
all 420
all 421
+ 20 164
+ 1 322
= 423 424
imp 425 95
all 426
imp 427 95
imp 428 95
all 429
imp 430 95
= 76 8
imp 432 95
all 433
imp 434 95
imp 431 435
all 436
all 437
v n5
* 439 8
+ 143 440
* 439 0
+ 128 442
= 441 443
imp 444 95
all 445
imp 446 95
imp 447 95
all 448
imp 449 95
+ 128 440
+ 20 442
= 451 452
imp 453 95
all 454
imp 455 95
imp 456 95
all 457
imp 458 95
= 441 452
imp 460 95
all 461
imp 462 95
imp 463 95
all 464
imp 465 95
imp 459 466
imp 450 467
all 468
all 469
all 470
all 471
* 143 8
+ 128 473
* 143 0
+ 20 475
= 474 476
imp 477 95
all 478
imp 479 95
imp 480 95
all 481
imp 482 95
+ 20 473
+ 128 475
= 484 485
imp 486 95
all 487
imp 488 95
imp 489 95
all 490
imp 491 95
imp 483 492
all 493
all 494
all 495
= 475 128
imp 497 95
all 498
imp 499 95
imp 483 459
imp 500 501
all 502
all 503
all 504
all 505
imp 435 431
all 507
all 508
= 65 439
imp 510 95
all 511
imp 512 95
imp 513 255
imp 378 514
all 515
imp 516 95
imp 378 517
imp 518 95
imp 519 95
imp 374 520
imp 521 95
imp 374 514
all 523
imp 524 95
imp 378 525
imp 526 95
imp 527 95
imp 255 528
imp 529 95
imp 522 530
imp 450 531
all 532
all 533
all 534
all 535
imp 315 340
= 10 143
imp 538 95
all 539
imp 540 95
* 128 20
+ 542 0
= 543 143
imp 544 95
imp 541 545
imp 546 95
imp 547 95
all 548
imp 549 95
imp 321 550
imp 551 95
imp 537 552
imp 553 95
imp 305 554
all 555
all 556
all 557
all 558
imp 340 207
imp 346 308
imp 561 95
imp 560 562
imp 563 95
imp 564 95
all 565
imp 566 95
all 567
all 568
imp 216 350
all 570
all 571
s 143
+ 573 0
s 439
= 574 575
imp 576 95
all 577
imp 578 95
* 573 8
+ 580 128
= 581 439
* 573 0
+ 583 20
= 584 439
imp 585 220
imp 582 586
imp 579 587
all 588
all 589
all 590
all 591
all 592
all 593
+ 278 0
= 595 439
imp 596 95
all 597
imp 598 95
* 143 128
+ 600 20
= 601 439
imp 602 95
imp 599 603
imp 604 95
= 10 439
imp 606 95
all 607
imp 608 95
+ 473 0
= 610 439
imp 611 95
imp 609 612
imp 613 95
= 128 8
= 20 0
imp 616 95
imp 615 617
imp 618 95
imp 614 619
imp 605 620
all 621
all 622
all 623
all 624
all 625
all 626
imp 334 305
imp 554 628
imp 321 629
all 630
all 631
all 632
all 633
imp 334 302
imp 554 635
all 636
all 637
all 638
all 639
+ 143 322
= 423 641
imp 642 95
all 643
imp 644 95
imp 645 95
all 646
imp 647 95
imp 362 648
all 649
all 650
all 651
= 128 1
= 8 20
imp 653 654
= 266 143
imp 656 95
all 657
imp 658 95
= 185 143
imp 660 95
all 661
imp 662 95
+ 475 20
= 664 128
imp 665 95
all 666
imp 667 95
imp 668 95
imp 663 669
imp 670 95
imp 659 671
imp 672 95
imp 655 673
imp 674 95
imp 513 388
all 676
imp 677 95
imp 374 678
imp 679 95
imp 680 95
imp 378 681
imp 682 95
imp 530 683
imp 675 684
all 685
all 686
all 687
all 688
= 28 128
imp 690 95
all 691
imp 692 95
imp 387 95
all 694
imp 695 95
imp 693 696
all 697
all 698
all 699
all 696
all 701
imp 435 412
imp 404 703
all 704
all 705
all 706
* 542 0
= 708 164
imp 709 95
all 710
imp 711 95
imp 435 712
all 713
all 714
all 715
imp 315 95
imp 712 435
imp 717 718
all 719
all 720
all 721
= 322 439
imp 723 95
all 724
imp 725 95
= 322 143
imp 727 95
all 728
imp 729 95
v n6
= 65 731
imp 732 95
all 733
imp 734 95
imp 513 378
imp 735 736
all 737
imp 738 95
imp 730 739
imp 740 95
imp 741 95
imp 726 742
imp 743 95
* 20 439
= 65 745
imp 746 95
all 747
imp 748 95
* 20 143
= 65 750
imp 751 95
all 752
imp 753 95
* 20 128
= 65 755
imp 756 95
all 757
imp 758 95
imp 754 759
imp 749 760
imp 744 761
all 762
all 763
all 764
all 765
all 766
imp 120 435
all 768
all 769
= 0 57
imp 255 771
imp 374 772
all 773
= 61 20
imp 775 95
all 776
imp 777 95
= 65 57
imp 779 95
all 780
imp 781 95
imp 255 782
imp 374 783
all 784
imp 785 95
imp 103 786
imp 787 95
imp 788 95
imp 778 789
imp 790 95
imp 774 791
all 792
all 793
= 322 75
imp 795 95
all 796
imp 797 95
imp 404 798
all 799
all 800
all 801
imp 374 771
imp 255 803
all 804
= 65 542
imp 806 95
all 807
imp 808 95
imp 809 374
imp 374 809
imp 811 95
imp 810 812
imp 813 95
imp 805 814
all 815
all 816
all 817
imp 378 771
imp 255 819
all 820
imp 809 255
imp 255 809
imp 823 95
imp 822 824
imp 825 95
imp 821 826
all 827
all 828
all 829
imp 378 772
all 831
imp 774 832
imp 404 833
all 834
all 835
all 836
imp 774 805
all 838
all 839
= 28 75
imp 841 95
all 842
imp 843 95
imp 270 844
all 845
all 846
imp 208 124
imp 435 848
all 849
all 850
= 54 8
imp 852 95
all 853
imp 854 95
imp 855 207
all 856
imp 255 120
imp 435 858
all 859
all 860
imp 782 771
all 862
imp 513 803
all 864
imp 832 865
imp 435 866
imp 500 867
all 868
all 869
all 870
all 871
= 76 143
imp 873 95
all 874
imp 875 95
= 76 128
imp 877 95
all 878
imp 879 95
imp 378 374
imp 513 881
all 882
imp 883 95
imp 880 884
imp 885 95
imp 886 95
imp 876 887
imp 888 95
* 8 20
* 890 0
* 8 143
= 891 892
imp 893 95
all 894
imp 895 95
* 8 128
= 891 897
imp 898 95
all 899
imp 900 95
all 761
imp 902 95
imp 901 903
imp 904 95
imp 905 95
imp 896 906
imp 907 95
imp 889 908
all 909
all 910
all 911
all 912
imp 202 95
imp 914 220
all 915
all 916
+ 128 20
= 918 11
imp 616 919
imp 615 920
all 921
all 922
all 923
all 924
= 209 266
all 926
* 1 20
+ 928 0
= 8 929
imp 120 930
all 931
all 932
all 933
+ 731 439
= 935 20
+ 143 128
= 937 8
* 731 0
+ 939 143
+ 442 128
+ 940 941
= 942 351
imp 938 943
imp 936 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
= 266 75
imp 953 95
all 954
imp 955 95
imp 270 956
imp 346 957
all 958
all 959
= 542 65
imp 616 961
imp 615 962
all 963
all 964
all 965
all 966
* 439 143
= 968 20
* 439 128
= 970 8
+ 475 128
* 439 972
= 973 351
imp 971 974
imp 969 975
all 976
all 977
all 978
all 979
all 980
all 981
* 8 8
s 983
+ 984 0
* 9 9
= 985 986
imp 987 95
all 988
imp 989 95
all 990
+ 983 0
= 992 983
imp 993 95
all 994
imp 995 95
imp 990 95
imp 996 997
imp 998 95
all 999
= 65 600
imp 1001 95
all 1002
imp 1003 95
imp 1004 772
all 1005
imp 774 1006
imp 832 1007
all 1008
all 1009
all 1010
imp 378 803
all 1012
imp 513 772
all 1014
= 65 968
imp 1016 95
all 1017
imp 1018 95
imp 809 771
imp 1019 1020
all 1021
imp 832 1022
imp 1015 1023
imp 1013 1024
imp 865 1025
all 1026
all 1027
all 1028
all 1029
= 75 143
imp 877 774
imp 1031 1032
imp 321 1033
imp 744 1034
all 1035
all 1036
all 1037
all 1038
all 1039
+ 75 75
+ 1041 0
= 1042 1
imp 1043 95
all 1044
imp 1045 95
imp 1046 340
imp 270 1047
all 1048
all 1049
* 1 8
* 1 57
+ 1051 1052
+ 1053 0
* 20 57
+ 1051 1055
= 1054 1056
imp 1057 95
all 1058
imp 1059 95
all 1060
all 1061
imp 1062 95
imp 1000 1063
imp 1064 95
imp 1065 95
imp 1050 1066
imp 1067 95
v n11
= 65 1069
imp 1070 95
all 1071
imp 1072 95
v n9
= 65 1074
imp 1075 95
all 1076
imp 1077 95
imp 1078 771
imp 1073 1079
all 1080
v n10
= 65 1082
imp 1083 95
all 1084
imp 1085 95
v n8
= 65 1087
imp 1088 95
all 1089
imp 1090 95
imp 1091 771
imp 1086 1092
all 1093
= 939 1082
imp 1095 95
all 1096
imp 1097 95
v n7
= 939 1099
imp 1100 95
all 1101
imp 1102 95
= 65 1099
imp 1104 95
all 1105
imp 1106 95
imp 1091 1107
imp 1073 1108
all 1109
imp 1110 95
imp 1103 1111
imp 1112 95
imp 1113 95
imp 1098 1114
imp 1115 95
= 442 1074
imp 1117 95
all 1118
imp 1119 95
= 442 1087
imp 1121 95
all 1122
imp 1123 95
imp 1078 735
imp 1086 1125
all 1126
imp 1127 95
imp 1124 1128
imp 1129 95
imp 1130 95
imp 1120 1131
imp 1132 95
= 266 731
imp 1134 95
all 1135
imp 1136 95
= 266 439
imp 1138 95
all 1139
imp 1140 95
= 970 1074
= 162 1087
= 473 1099
= 442 731
* 731 439
* 1146 0
* 1082 1074
= 1147 1148
imp 1149 95
all 1150
imp 1151 95
* 1087 1099
= 1147 1153
imp 1154 95
all 1155
imp 1156 95
* 1069 1082
= 65 1158
imp 1159 95
all 1160
imp 1161 95
* 1074 1087
= 65 1163
imp 1164 95
all 1165
imp 1166 95
* 1099 731
= 65 1168
imp 1169 95
all 1170
imp 1171 95
imp 1167 1172
imp 1162 1173
all 1174
imp 1175 95
imp 1157 1176
imp 1177 95
imp 1178 95
imp 1152 1179
imp 1180 95
imp 1181 95
imp 1022 1182
imp 1183 95
imp 1145 1184
imp 1144 1185
imp 1143 1186
imp 1142 1187
imp 1141 1188
imp 1137 1189
imp 1133 1190
imp 1116 1191
imp 1094 1192
imp 1081 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
hyp
imp 735 819
all 1206
imp 513 819
all 1208
imp 735 772
all 1210
= 65 1146
imp 1212 95
all 1213
imp 1214 95
= 65 162
imp 1216 95
all 1217
imp 1218 95
imp 1219 771
imp 1215 1220
all 1221
imp 1015 1222
imp 1211 1223
imp 1209 1224
imp 1207 1225
imp 1107 803
all 1227
imp 735 803
all 1229
imp 1107 772
all 1231
imp 1172 1020
all 1233
imp 1211 1234
imp 1232 1235
imp 1230 1236
imp 1228 1237
all 1238
imp 1091 803
all 1240
imp 1091 772
all 1242
* 1087 143
= 65 1244
imp 1245 95
all 1246
imp 1247 95
imp 1248 1020
all 1249
imp 832 1250
imp 1243 1251
imp 1013 1252
imp 1241 1253
all 1254
all 1255
spec 1029 128 1205
spec 1256 20 1257
spec 1239 8 1258
spec 1226 0 1259
= 76 1087
imp 1261 95
all 1262
imp 1263 95
= 475 1082
imp 1265 95
all 1266
imp 1267 95
= 442 1069
imp 1269 95
all 1270
imp 1271 95
v n12
= 65 1273
imp 1274 95
all 1275
imp 1276 95
imp 1277 772
all 1278
imp 1279 1207
imp 412 1280
imp 1272 1281
= 939 1273
imp 1283 95
all 1284
imp 1285 95
v n13
= 65 1287
imp 1288 95
all 1289
imp 1290 95
imp 1291 772
all 1292
imp 1293 1228
imp 435 1294
imp 1286 1295
all 1296
* 1099 0
= 1298 128
imp 1299 95
all 1300
imp 1301 95
imp 832 1241
imp 435 1303
imp 1302 1304
all 1305
all 1306
spec 871 128 1205
spec 1307 1074 1308
spec 1297 8 1309
spec 1282 1099 1310
* 128 439
= 1312 1074
spec 1266 439 1205
* 143 731
= 1315 0
* 731 143
= 0 1317
* 0 731
= 939 1319
spec 72 439 1205
spec 1320 128 1321
refl 970
law 1323
subst 1318 970 1312 1322 1324
subst 1316 970 1074 1205 1325
mp 1313 1314 1326
intro 1327
mp 1268 1311 1328
= 892 1099
spec 1262 143 1205
= 745 0
* 439 20
= 0 1333
* 0 439
= 442 1335
spec 72 143 1205
spec 1336 8 1337
refl 473
law 1339
subst 1334 473 892 1338 1340
subst 1332 473 1099 1205 1341
mp 1330 1331 1342
intro 1343
mp 1264 1329 1344
mp 1081 1345 1205
mp 865 1260 1346
= 939 1074
imp 1348 95
all 1349
imp 1350 95
imp 1086 1107
imp 1073 1352
all 1353
imp 1354 95
imp 1351 1355
imp 1356 95
imp 1357 95
imp 1098 1358
imp 1359 95
imp 1121 1015
imp 1142 1361
imp 1137 1362
imp 1360 1363
= 1298 1069
imp 1365 95
all 1366
imp 1367 95
= 1298 1082
imp 1369 95
all 1370
imp 1371 95
imp 1073 1091
imp 1277 1373
all 1374
imp 1375 95
imp 1372 1376
imp 1377 95
imp 1378 95
imp 1368 1379
imp 1380 95
= 266 1099
imp 1382 95
all 1383
imp 1384 95
* 731 8
= 1386 1082
imp 1348 774
imp 1387 1388
imp 1385 1389
imp 1381 1390
all 1391
= 322 1273
imp 1393 95
all 1394
imp 1395 95
= 322 1069
imp 1397 95
all 1398
imp 1399 95
imp 1277 378
imp 1291 1401
all 1402
imp 1403 95
imp 1400 1404
imp 1405 95
imp 1406 95
imp 1396 1407
imp 1408 95
= 75 1069
= 76 1082
imp 1411 774
imp 1410 1412
imp 321 1413
imp 1409 1414
all 1415
all 1416
= 322 1287
imp 1418 95
all 1419
imp 1420 95
v n14
= 65 1422
imp 1423 95
all 1424
imp 1425 95
imp 1426 736
all 1427
imp 1428 95
imp 730 1429
imp 1430 95
imp 1431 95
imp 1421 1432
imp 1433 95
= 75 1273
imp 1435 1032
imp 321 1436
imp 1434 1437
all 1438
all 1439
all 1440
spec 1039 1087 1205
spec 1441 1099 1442
spec 1417 143 1443
spec 1392 20 1444
spec 1364 8 1445
mp 1133 1446 1205
mp 1141 1447 1205
mp 1143 1448 1205
mp 1144 1449 1205
mp 1013 1347 1450
= 1298 1087
imp 1452 95
all 1453
imp 1454 95
imp 1078 1091
imp 1277 1456
all 1457
imp 1458 95
imp 1455 1459
imp 1460 95
imp 1461 95
imp 1368 1462
imp 1463 95
= 1317 1082
imp 1100 1211
imp 1465 1466
imp 1385 1467
imp 1464 1468
* 1087 0
= 1470 1273
imp 1471 95
all 1472
imp 1473 95
= 1470 1074
imp 1475 95
all 1476
imp 1477 95
imp 1086 1078
imp 1291 1479
all 1480
imp 1481 95
imp 1478 1482
imp 1483 95
imp 1484 95
imp 1474 1485
imp 1486 95
= 266 1087
imp 1488 95
all 1489
imp 1490 95
* 1099 8
= 1492 1069
imp 1452 774
imp 1493 1494
imp 1491 1495
imp 1487 1496
all 1497
= 322 1082
imp 1499 95
all 1500
imp 1501 95
imp 1073 378
imp 1426 1503
all 1504
imp 1505 95
imp 1502 1506
imp 1507 95
imp 1508 95
imp 1421 1509
imp 1510 95
= 76 1074
imp 1512 774
imp 1435 1513
imp 321 1514
imp 1511 1515
all 1516
all 1517
= 322 1422
imp 1519 95
all 1520
imp 1521 95
v n15
= 65 1523
imp 1524 95
all 1525
imp 1526 95
imp 1527 736
all 1528
imp 1529 95
imp 730 1530
imp 1531 95
imp 1532 95
imp 1522 1533
imp 1534 95
= 75 1287
imp 1536 1032
imp 321 1537
imp 1535 1538
all 1539
all 1540
all 1541
spec 1039 1074 1205
spec 1542 731 1543
spec 1518 439 1544
spec 1498 128 1545
spec 1469 0 1546
mp 1116 1547 1205
mp 1137 1548 1205
mp 1142 1549 1205
mp 1145 1550 1205
mp 1015 1451 1551
= 322 1074
imp 1553 95
all 1554
imp 1555 95
imp 1073 772
all 1557
imp 1558 865
imp 435 1559
imp 1268 1560
imp 1279 1230
imp 435 1562
imp 1272 1563
all 1564
= 939 128
imp 1566 95
all 1567
imp 1568 95
imp 832 1228
imp 435 1570
imp 1569 1571
all 1572
all 1573
spec 871 20 1205
spec 1574 1087 1575
spec 1565 0 1576
spec 1561 731 1577
= 750 1087
spec 1554 143 1205
= 1312 0
= 0 970
spec 1336 20 1337
refl 162
law 1584
subst 1582 162 750 1583 1585
subst 1581 162 1087 1205 1586
mp 1579 1580 1587
intro 1588
mp 1556 1578 1589
= 1335 731
spec 1105 439 1205
* 8 731
= 1593 0
= 0 1386
spec 1320 0 1321
refl 442
law 1597
subst 1595 442 1335 1596 1598
subst 1594 442 731 1205 1599
mp 1591 1592 1600
intro 1601
mp 1107 1590 1602
mp 1094 1603 1205
mp 832 1552 1604
mp 1022 1205 1605
* 1273 1069
= 65 1607
imp 1608 95
all 1609
imp 1610 95
= 65 1148
imp 1612 95
all 1613
imp 1614 95
imp 1615 255
imp 1611 1616
all 1617
imp 1618 95
imp 1167 1619
imp 1620 95
imp 1621 95
imp 1162 1622
imp 1623 95
* 968 57
* 1146 57
= 1626 0
* 143 439
= 0 1146
spec 1320 143 1321
refl 968
law 1631
subst 1629 968 1628 1630 1632
* 1628 57
spec 59 1628 1205
= 1626 58
refl 1625
law 1637
subst 1636 968 1628 1630 1638
subst 1627 1634 1628 1635 1639
subst 1627 1628 968 1633 1640
* 1168 57
* 1642 0
= 1643 1158
imp 1644 95
all 1645
imp 1646 95
= 1643 8
imp 1648 95
all 1649
imp 1650 95
* 1153 57
= 65 1652
imp 1653 95
all 1654
imp 1655 95
imp 255 1656
imp 1611 1657
all 1658
imp 1659 95
imp 1651 1660
imp 1661 95
imp 1662 95
imp 1647 1663
imp 1664 95
* 968 65
* 1146 75
= 1667 0
* 473 442
* 1333 1386
= 1670 0
* 1099 442
* 1087 1386
= 1673 1470
refl 1672
law 1675
subst 1674 442 731 1205 1676
* 0 1386
= 1670 1678
refl 1669
law 1680
subst 1679 473 1099 1205 1681
subst 1671 1672 1168 1677 1682
* 8 1628
* 0 1684
= 0 1670
* 892 1335
* 745 1593
= 1688 0
* 0 1628
* 8 1690
* 439 731
* 8 1692
* 20 1693
= 1694 0
* 70 1628
* 8 76
= 891 1697
spec 92 0 1205
spec 91 8 1699
spec 1698 1628 1700
* 65 1628
* 75 1692
* 0 1692
= 1703 1704
* 0 20
= 76 1706
spec 72 8 1205
spec 1707 0 1708
refl 1702
law 1710
subst 1705 65 70 1709 1711
= 0 1703
* 164 0
* 128 65
= 1714 1715
all 1716
spec 92 8 1205
spec 1717 0 1718
spec 90 1628 1719
subst 1713 1702 1691 1720 1711
subst 1695 1702 1696 1712 1721
subst 1695 1696 1685 1701 1722
* 143 1335
* 8 1724
* 439 1593
* 20 1726
= 1727 76
= 1726 0
* 0 143
* 1730 439
* 8 439
* 1732 0
* 8 442
= 1733 1734
spec 91 143 1699
spec 1735 439 1736
* 475 439
* 440 731
= 1739 1319
spec 1336 0 1337
refl 1738
law 1742
subst 1740 475 1730 1741 1743
= 0 1739
* 440 0
* 439 65
= 1746 1747
* 1386 0
* 731 65
= 1749 1750
all 1751
spec 92 143 1205
spec 1752 0 1753
spec 1748 439 1754
subst 1745 1738 1724 1755 1743
subst 1729 1738 1731 1744 1756
subst 1729 1731 1690 1737 1757
refl 1725
law 1759
subst 1728 1724 1690 1758 1760
* 745 0
* 20 442
= 1762 1763
spec 1717 143 1718
spec 1764 1335 1765
subst 1689 1725 1691 1761 1766
subst 1689 1691 1685 1723 1767
* 892 442
* 745 1386
= 1770 1762
refl 1769
law 1772
subst 1771 442 1335 1596 1773
subst 1679 473 892 1338 1681
subst 1671 1769 1687 1774 1775
subst 1671 1687 1685 1768 1776
subst 1686 1669 1685 1777 1681
* 1628 70
* 1692 890
= 1780 0
* 0 1732
* 143 1782
* 20 731
* 8 1784
* 439 1785
= 1786 0
* 143 1732
* 0 1788
* 439 1784
* 8 1790
= 1791 65
= 1790 0
* 892 439
spec 1764 439 1765
* 473 439
* 1333 731
= 1797 1319
refl 1796
law 1799
subst 1798 473 892 1338 1800
= 0 1797
* 1333 0
* 439 76
= 1803 1804
spec 1752 8 1753
spec 1805 439 1806
subst 1802 1796 1788 1807 1800
subst 1793 1796 1794 1801 1808
subst 1793 1794 1684 1795 1809
refl 1789
law 1811
subst 1792 1788 1684 1810 1812
* 1730 1732
spec 1735 1732 1736
* 475 1732
* 440 1784
* 0 1784
= 1817 1818
refl 1816
law 1820
subst 1819 475 1730 1741 1821
= 0 1817
spec 1748 1732 1754
subst 1823 1816 1783 1824 1821
subst 1787 1816 1814 1822 1825
subst 1787 1814 1789 1815 1826
subst 1787 1789 1685 1813 1827
* 439 70
* 143 1829
* 731 890
* 439 1831
= 1832 442
= 1831 0
* 0 440
* 731 20
* 8 1836
= 1837 65
spec 1320 8 1321
refl 1835
law 1840
subst 1838 440 1732 1839 1841
* 1335 8
* 1593 0
* 8 939
= 1844 1845
spec 91 439 1699
spec 1846 8 1847
* 442 8
* 1386 20
= 1850 1706
refl 1849
law 1852
subst 1851 442 1335 1596 1853
= 0 1850
* 1492 0
* 1099 65
= 1856 1857
all 1858
spec 92 439 1205
spec 1859 0 1860
spec 1751 8 1861
subst 1855 1849 1829 1862 1853
subst 1834 1849 1843 1854 1863
subst 1834 1843 1835 1848 1864
subst 1834 1835 1782 1842 1865
refl 1830
law 1867
subst 1833 1829 1782 1866 1868
* 1692 0
* 439 939
= 1870 1871
spec 1752 439 1753
spec 1872 70 1873
subst 1781 1830 1783 1869 1874
subst 1781 1783 1685 1828 1875
* 1628 65
* 1692 75
= 1878 1870
refl 1877
law 1880
subst 1879 65 70 1709 1881
* 0 75
= 1667 1883
refl 1666
law 1885
subst 1884 968 1628 1630 1886
subst 1668 1877 1779 1882 1887
subst 1668 1779 1685 1876 1888
subst 1668 1685 1669 1778 1889
subst 1668 1669 1168 1683 1890
* 1168 542
= 1643 1892
imp 1893 95
all 1894
imp 1895 95
* 1153 600
= 65 1897
imp 1898 95
all 1899
imp 1900 95
imp 1901 1656
imp 255 1902
all 1903
imp 1904 95
imp 1896 1905
imp 1906 95
imp 1907 95
imp 1651 1908
imp 1909 95
* 968 542
* 1146 600
= 1912 0
* 970 162
* 1317 970
= 1915 0
* 1074 162
* 1082 970
* 1082 0
= 1918 1919
refl 1917
law 1921
subst 1920 162 1087 1205 1922
* 0 970
= 1915 1924
refl 1914
law 1926
subst 1925 970 1074 1205 1927
subst 1916 1917 1163 1923 1928
* 128 1628
* 20 1930
= 0 1915
* 1312 750
* 1315 1312
= 1934 0
* 20 1628
* 128 1936
* 128 1692
* 143 1938
= 1939 0
* 755 1628
* 128 143
* 1942 0
* 128 475
= 1943 1944
* 473 0
* 143 65
= 1946 1947
all 1948
spec 92 20 1205
spec 1949 128 1950
spec 1945 1628 1951
* 542 1628
* 600 1692
= 1954 1704
= 475 1730
spec 72 128 1205
spec 1956 20 1957
refl 1953
law 1959
subst 1955 542 755 1958 1960
= 0 1954
* 600 0
* 143 322
= 1963 1964
all 1748
spec 92 128 1205
spec 1966 20 1967
spec 1965 1628 1968
subst 1962 1953 1937 1969 1960
subst 1940 1953 1941 1961 1970
subst 1940 1941 1931 1952 1971
* 439 750
* 128 1973
* 731 1312
* 143 1975
= 1976 475
= 1975 0
* 20 968
* 128 1146
= 1980 322
refl 1979
law 1982
subst 1981 968 1628 1630 1983
* 745 143
* 128 731
* 1986 0
* 128 939
= 1987 1988
spec 1949 439 1950
spec 1989 143 1990
* 1333 143
* 731 128
* 1993 439
= 1994 1335
spec 1320 20 1321
refl 1992
law 1997
subst 1995 1333 745 1996 1998
= 0 1994
* 1993 0
* 731 322
= 2001 2002
spec 1859 20 1860
spec 2003 143 2004
subst 2000 1992 1973 2005 1998
subst 1978 1992 1985 1999 2006
subst 1978 1985 1979 1991 2007
subst 1978 1979 1936 1984 2008
refl 1974
law 2010
subst 1977 1973 1936 2009 2011
* 1315 0
* 143 939
= 2013 2014
spec 1966 439 1967
spec 2015 750 2016
subst 1935 1974 1937 2012 2017
subst 1935 1937 1931 1972 2018
* 1312 162
* 1315 970
= 2021 2013
refl 2020
law 2023
subst 2022 162 750 1583 2024
subst 1925 970 1312 1322 1927
subst 1916 2020 1933 2025 2026
subst 1916 1933 1931 2019 2027
subst 1932 1914 1931 2028 1927
* 1628 755
* 1692 1942
= 2031 0
* 20 1312
* 143 2033
* 128 1315
* 439 2035
= 2036 0
* 143 1312
* 20 2038
* 439 1315
* 128 2040
= 2041 322
= 2040 0
* 1942 439
* 1628 0
* 143 442
= 2045 2046
spec 1966 143 1967
spec 2047 439 2048
* 600 439
* 968 731
= 2051 1319
spec 1336 128 1337
refl 2050
law 2054
subst 2052 600 1942 2053 2055
= 0 2051
* 968 0
* 439 475
= 2058 2059
spec 1752 128 1753
spec 2060 439 2061
subst 2057 2050 2038 2062 2055
subst 2043 2050 2044 2056 2063
subst 2043 2044 1930 2049 2064
refl 2039
law 2066
subst 2042 2038 1930 2065 2067
* 750 1312
* 1312 0
* 128 442
= 2070 2071
spec 1949 143 1950
spec 2072 1312 2073
* 162 1312
* 970 1315
* 0 1315
= 2076 2077
refl 2075
law 2079
subst 2078 162 750 1583 2080
= 0 2076
* 970 0
* 439 322
= 2083 2084
spec 1752 20 1753
spec 2085 1312 2086
subst 2082 2075 2034 2087 2080
subst 2037 2075 2069 2081 2088
subst 2037 2069 2039 2074 2089
subst 2037 2039 1931 2068 2090
* 439 755
* 143 2092
* 731 1942
* 439 2094
= 2095 442
= 2094 0
* 20 970
* 128 1317
= 2099 322
refl 2098
law 2101
subst 2100 970 1312 1322 2102
* 745 128
spec 1989 128 1990
* 1333 128
* 1993 143
= 2107 1730
refl 2106
law 2109
subst 2108 1333 745 1996 2110
= 0 2107
spec 2003 128 2004
subst 2112 2106 2092 2113 2110
subst 2097 2106 2104 2111 2114
subst 2097 2104 2098 2105 2115
subst 2097 2098 2033 2103 2116
refl 2093
law 2118
subst 2096 2092 2033 2117 2119
spec 1872 755 1873
subst 2032 2093 2034 2120 2121
subst 2032 2034 1931 2091 2122
* 1628 542
* 1692 600
= 2125 1870
refl 2124
law 2127
subst 2126 542 755 1958 2128
* 0 600
= 1912 2130
refl 1911
law 2132
subst 2131 968 1628 1630 2133
subst 1913 2124 2030 2129 2134
subst 1913 2030 1931 2123 2135
subst 1913 1931 1914 2029 2136
subst 1913 1914 1163 1929 2137
= 61 600
imp 2139 95
all 2140
imp 2141 95
= 61 75
imp 2143 95
all 2144
imp 2145 95
imp 809 782
imp 1019 2147
all 2148
imp 2149 95
imp 2146 2150
imp 2151 95
imp 2152 95
imp 2142 2153
imp 2154 95
= 61 968
imp 2156 95
all 2157
imp 2158 95
= 61 542
imp 2160 95
all 2161
imp 2162 95
imp 1004 782
imp 1215 2164
all 2165
imp 2166 95
imp 2163 2167
imp 2168 95
imp 2169 95
imp 2159 2170
imp 2171 95
* 8 57
* 2173 0
* 8 968
= 2174 2175
imp 2176 95
all 2177
imp 2178 95
* 8 542
= 2174 2180
imp 2181 95
all 2182
imp 2183 95
* 20 1146
= 65 2185
imp 2186 95
all 2187
imp 2188 95
* 20 600
= 65 2190
imp 2191 95
all 2192
imp 2193 95
= 65 1055
imp 2195 95
all 2196
imp 2197 95
imp 2194 2198
imp 2189 2199
all 2200
imp 2201 95
imp 2184 2202
imp 2203 95
imp 2204 95
imp 2179 2205
imp 2206 95
imp 2172 2207
= 76 1146
imp 2209 95
all 2210
imp 2211 95
= 76 600
imp 2213 95
all 2214
imp 2215 95
imp 1019 374
imp 1172 2217
all 2218
imp 2219 95
imp 2216 2220
imp 2221 95
imp 2222 95
imp 2212 2223
imp 2224 95
* 8 1146
= 891 2226
imp 2227 95
all 2228
imp 2229 95
* 8 600
= 891 2231
imp 2232 95
all 2233
imp 2234 95
* 20 1168
= 65 2236
imp 2237 95
all 2238
imp 2239 95
= 65 1979
imp 2241 95
all 2242
imp 2243 95
imp 2244 759
imp 2240 2245
all 2246
imp 2247 95
imp 2235 2248
imp 2249 95
imp 2250 95
imp 2230 2251
imp 2252 95
imp 2225 2253
all 2254
= 76 1168
imp 2256 95
all 2257
imp 2258 95
= 65 1153
imp 2260 95
all 2261
imp 2262 95
imp 2263 881
all 2264
imp 2265 95
imp 880 2266
imp 2267 95
imp 2268 95
imp 2259 2269
imp 2270 95
* 8 1168
= 891 2272
imp 2273 95
all 2274
imp 2275 95
* 20 1153
= 65 2277
imp 2278 95
all 2279
imp 2280 95
imp 2281 760
all 2282
imp 2283 95
imp 901 2284
imp 2285 95
imp 2286 95
imp 2276 2287
imp 2288 95
imp 2271 2289
all 2290
all 2291
spec 912 542 1205
spec 2292 65 2293
spec 2255 57 2294
spec 2208 968 2295
imp 1215 772
all 2297
imp 1215 783
all 2299
imp 2300 95
imp 103 2301
imp 2302 95
imp 2303 95
imp 2159 2304
imp 2305 95
imp 2298 2306
spec 793 542 1205
spec 2307 65 2308
mp 1022 2309 1605
mp 2155 2296 2310
subst 1910 1911 1163 2138 2311
subst 1665 1666 1168 1891 2312
subst 1624 1625 968 1641 2313
mp 1181 1606 2314
intro 2315
intro 2316
intro 2317
intro 2318
intro 2319
intro 2320
intro 2321
intro 2322
intro 2323
intro 2324
intro 2325
gen 2326
gen 2327
gen 2328
gen 2329
gen 2330
gen 2331
gen 2332
gen 2333
gen 2334
gen 2335
mp 1204 1205 2336
+ 8 8
+ 2338 0
= 2339 1
imp 2340 95
all 2341
imp 2342 95
imp 270 95
imp 2343 2344
s 57
* 8 2346
+ 1 2347
s 2348
+ 2349 0
= 2350 2348
imp 2351 95
all 2352
imp 2353 95
* 0 2346
+ 1 2355
spec 197 2356 1205
* 57 2346
+ 2338 2358
+ 2359 0
= 2360 2348
imp 2361 95
all 2362
imp 2363 95
= 2350 2359
imp 2365 95
all 2366
imp 2367 95
* 20 2346
+ 1 2369
s 2370
+ 2371 0
+ 20 20
+ 2373 2358
= 2372 2374
imp 2375 95
all 2376
imp 2377 95
+ 2374 0
= 2379 8
imp 2380 95
all 2381
imp 2382 95
= 2372 8
imp 2384 95
all 2385
imp 2386 95
imp 2383 2387
imp 2378 2388
* 128 2346
+ 1 2390
s 2391
+ 2392 0
= 2393 20
imp 2394 95
all 2395
imp 2396 95
= 2393 8
imp 2398 95
all 2399
imp 2400 95
imp 124 2401
imp 2397 2402
all 2403
+ 0 0
+ 2405 2358
s 2356
spec 141 2407 1205
spec 2404 2406 2408
spec 2389 2356 2409
+ 2407 57
= 2411 2406
spec 2366 57 1205
+ 2349 57
= 2414 0
* 2346 0
+ 2416 2346
= 0 2359
= 2359 0
+ 2416 1
+ 54 2346
+ 2420 2421
+ 1 2346
= 2423 2346
+ 2346 1
= 2425 2346
= 2422 2417
imp 2424 2427
imp 2426 2428
= 2423 8
+ 2416 8
= 2422 2431
imp 2430 2432
imp 2426 2433
all 2434
= 2425 20
= 2422 351
imp 2430 2437
imp 2436 2438
all 2439
all 2440
+ 1 128
= 2442 8
+ 54 128
+ 2420 2444
= 2445 351
imp 2443 2446
imp 2436 2447
all 2448
all 2449
all 2450
+ 2416 143
+ 2452 2444
= 2453 351
imp 938 2454
imp 2436 2455
all 2456
all 2457
all 2458
all 2459
+ 2346 439
= 2461 20
+ 2452 941
= 2463 351
imp 938 2464
imp 2462 2465
all 2466
all 2467
all 2468
all 2469
all 2470
spec 951 2346 1205
spec 2471 1 2472
spec 2460 1 2473
spec 2451 2346 2474
spec 2441 2346 2475
spec 2435 2346 2476
spec 2429 0 2477
spec 3 2346 1205
mp 2426 2478 2479
spec 6 2346 1205
mp 2424 2480 2481
= 2358 2421
= 2405 2420
* 2346 8
+ 2485 1
= 2338 2486
= 2358 0
+ 2486 0
= 2359 2489
imp 2488 2490
imp 2487 2491
= 2373 8
= 2374 11
imp 2488 2494
imp 2493 2495
all 2496
+ 128 128
= 2498 8
+ 2498 20
= 2500 11
imp 616 2501
imp 2499 2502
all 2503
all 2504
spec 924 2405 1205
spec 2505 2358 2506
spec 2497 2420 2507
spec 2492 2421 2508
= 2338 0
+ 61 1
+ 2511 2511
+ 1 1
= 2513 1
+ 57 57
= 2515 2346
= 2512 2420
imp 2514 2517
imp 2516 2518
= 2513 8
= 2512 2431
imp 2520 2521
imp 2516 2522
all 2523
= 2515 20
= 2512 351
imp 2520 2526
imp 2525 2527
all 2528
all 2529
+ 61 128
+ 2511 2531
= 2532 351
imp 2443 2533
imp 2525 2534
all 2535
all 2536
all 2537
+ 61 143
+ 2539 2531
= 2540 351
imp 938 2541
imp 2525 2542
all 2543
all 2544
all 2545
all 2546
+ 57 439
= 2548 20
+ 2539 941
= 2550 351
imp 938 2551
imp 2549 2552
all 2553
all 2554
all 2555
all 2556
all 2557
spec 951 57 1205
spec 2558 57 2559
spec 2547 1 2560
spec 2538 1 2561
spec 2530 2346 2562
spec 2524 1 2563
spec 2519 0 2564
= 2515 0
+ 57 1
s 2567
= 2568 209
spec 3 57 1205
refl 2568
law 2571
subst 2569 2567 57 2570 2572
addS 57 1
law 2574
subst 2566 2568 2346 2573 2575
mp 2516 2565 2576
spec 3 1 1205
mp 2514 2577 2578
= 0 2511
* 57 8
+ 2581 1
= 8 2582
+ 2582 0
= 2338 2584
imp 120 2585
imp 2583 2586
= 2373 11
imp 616 2588
imp 40 2589
all 2590
spec 924 0 1205
spec 923 0 2592
spec 2591 2511 2593
spec 2587 2511 2594
= 0 2582
= 2582 0
add0 0
law 2598
= 2582 2
spec 62 0 1205
refl 2511
law 2602
subst 2600 61 0 2601 2603
subst 2597 2 0 2599 2604
subst 2596 2511 0 2605 2603
mp 2580 2595 2606
mp 2580 2607 2606
subst 2510 2512 2420 2579 2608
mp 2484 2509 2609
* 57 2421
= 2358 2346
* 57 1
= 2613 1
= 2611 2421
imp 2612 2615
imp 2614 2616
= 2358 8
+ 54 8
= 2611 2619
imp 2618 2620
imp 2614 2621
all 2622
= 2613 20
= 2611 351
imp 2618 2625
imp 2624 2626
all 2627
all 2628
* 57 128
= 2630 8
* 57 2444
= 2632 351
imp 2631 2633
imp 2624 2634
all 2635
all 2636
all 2637
* 57 143
= 2639 20
* 57 972
= 2641 351
imp 2631 2642
imp 2640 2643
all 2644
all 2645
all 2646
all 2647
spec 981 57 1205
spec 2648 1 2649
spec 2638 2346 2650
spec 2629 1 2651
spec 2623 2346 2652
spec 2617 0 2653
spec 52 57 1205
mp 2614 2654 2655
spec 62 2346 1205
mp 2612 2656 2657
= 2346 2421
= 57 57
= 2346 0
= 2358 61
imp 2661 2662
imp 2660 2663
= 57 8
= 2358 65
imp 2661 2666
imp 2665 2667
all 2668
* 57 20
= 2670 65
imp 616 2671
imp 2665 2672
all 2673
all 2674
spec 966 57 1205
spec 2675 2346 2676
spec 2669 57 2677
spec 2664 2421 2678
= 57 0
+ 54 57
+ 1051 0
= 57 2682
imp 2680 2683
spec 933 0 1205
spec 932 57 2685
spec 2684 57 2686
refl 57
law 2688
mp 2660 2687 2689
subst 771 57 2681 2690 2689
= 2567 0
+ 54 1
+ 2681 2693
= 2567 57
= 2694 2681
imp 2695 2696
imp 2514 2697
= 2567 8
= 2694 2619
imp 2699 2700
imp 2514 2701
all 2702
= 2513 20
= 2694 351
imp 2699 2705
imp 2704 2706
all 2707
all 2708
+ 57 128
= 2710 8
+ 2681 2444
= 2712 351
imp 2711 2713
imp 2704 2714
all 2715
all 2716
all 2717
+ 54 143
+ 2719 2444
= 2720 351
imp 938 2721
imp 2704 2722
all 2723
all 2724
all 2725
all 2726
+ 1 439
= 2728 20
+ 2719 941
= 2730 351
imp 938 2731
imp 2729 2732
all 2733
all 2734
all 2735
all 2736
all 2737
spec 951 1 1205
spec 2738 1 2739
spec 2727 57 2740
spec 2718 1 2741
spec 2709 1 2742
spec 2703 57 2743
spec 2698 0 2744
mp 2514 2745 2578
mp 2695 2746 2570
= 1 2693
= 57 2681
+ 1051 57
= 57 2750
= 1 0
+ 2750 0
= 2567 2753
imp 2752 2754
imp 2751 2755
= 2567 11
imp 2752 2757
imp 2665 2758
all 2759
+ 57 20
= 2761 11
imp 616 2762
imp 2665 2763
all 2764
all 2765
spec 924 57 1205
spec 2766 1 2767
spec 2760 2681 2768
spec 2756 2693 2769
mp 2749 2770 2690
= 1 1
= 1 2682
imp 2752 2773
spec 932 1 2685
spec 2774 1 2775
refl 1
law 2777
mp 2772 2776 2778
mp 2748 2771 2779
subst 2692 2694 2681 2747 2780
spec 926 1 1205
subst 2680 2567 2681 2781 2782
subst 2680 2681 57 2691 2783
mp 2660 2679 2784
= 2346 2346
= 2346 2682
imp 2661 2787
spec 932 2346 2685
spec 2788 2346 2789
refl 2346
law 2791
mp 2786 2790 2792
mp 2659 2785 2793
subst 2488 2611 2421 2658 2794
mp 2483 2610 2795
subst 2419 2422 2417 2482 2796
refl 2406
law 2798
subst 2418 2406 2417 2797 2799
+ 2416 57
+ 2801 2681
= 2802 2417
imp 2516 2803
imp 2426 2804
= 2515 8
= 2802 2431
imp 2806 2807
imp 2426 2808
all 2809
= 2802 351
imp 2806 2811
imp 2436 2812
all 2813
all 2814
+ 2801 2444
= 2816 351
imp 2711 2817
imp 2436 2818
all 2819
all 2820
all 2821
spec 2460 57 2473
spec 2822 57 2823
spec 2815 2346 2824
spec 2810 2346 2825
spec 2805 0 2826
mp 2426 2827 2479
mp 2516 2828 2576
= 2407 2801
+ 2485 57
= 2349 2831
+ 2831 0
= 2414 2833
imp 2680 2834
imp 2832 2835
= 2371 8
+ 2371 57
= 2838 11
imp 2680 2839
imp 2837 2840
all 2841
= 2392 8
+ 2392 20
= 2844 11
imp 616 2845
imp 2843 2846
all 2847
all 2848
spec 924 2407 1205
spec 2849 57 2850
spec 2842 2801 2851
spec 2836 2681 2852
= 2349 0
+ 57 2356
+ 57 2348
= 2856 0
+ 2681 2420
= 2858 2801
imp 2695 2859
imp 2424 2860
= 2858 2431
imp 2699 2862
imp 2424 2863
all 2864
= 2423 20
= 2858 351
imp 2699 2867
imp 2866 2868
all 2869
all 2870
+ 2416 128
+ 2681 2872
= 2873 351
imp 2711 2874
imp 2866 2875
all 2876
all 2877
all 2878
+ 2719 2872
= 2880 351
imp 938 2881
imp 2866 2882
all 2883
all 2884
all 2885
all 2886
spec 2738 2346 2739
spec 2887 57 2888
spec 2879 1 2889
spec 2871 2346 2890
spec 2865 57 2891
spec 2861 0 2892
mp 2424 2893 2481
mp 2695 2894 2570
= 2356 2420
= 2348 0
= 2856 2753
imp 2897 2898
imp 2751 2899
= 2370 0
+ 57 2370
= 2902 11
imp 2901 2903
imp 2665 2904
all 2905
spec 2766 2356 2767
spec 2906 2681 2907
spec 2900 2420 2908
mp 2749 2909 2690
+ 2693 2420
= 2911 2420
imp 2514 2912
imp 2424 2913
= 2911 2431
imp 2520 2915
imp 2424 2916
all 2917
= 2911 351
imp 2520 2919
imp 2866 2920
all 2921
all 2922
+ 2693 2872
= 2924 351
imp 2443 2925
imp 2866 2926
all 2927
all 2928
all 2929
spec 2887 1 2888
spec 2930 1 2931
spec 2923 2346 2932
spec 2918 1 2933
spec 2914 0 2934
mp 2424 2935 2481
mp 2514 2936 2578
= 2355 2420
+ 1051 1
= 1 2939
= 2347 0
+ 2939 0
= 2348 2942
imp 2941 2943
imp 2940 2944
= 1 8
= 2369 0
= 2370 11
imp 2947 2948
imp 2946 2949
all 2950
+ 1 20
= 2952 11
imp 616 2953
imp 2946 2954
all 2955
all 2956
spec 924 1 1205
spec 2957 2355 2958
spec 2951 2693 2959
spec 2945 2420 2960
mp 2748 2961 2779
= 2485 0
* 2346 2511
* 2346 1
= 2965 1
* 2346 57
= 2967 2346
= 2964 2420
imp 2966 2969
imp 2968 2970
= 2965 8
= 2964 2431
imp 2972 2973
imp 2968 2974
all 2975
= 2967 20
= 2964 351
imp 2972 2978
imp 2977 2979
all 2980
all 2981
* 2346 128
= 2983 8
* 2346 2531
= 2985 351
imp 2984 2986
imp 2977 2987
all 2988
all 2989
all 2990
* 2346 143
= 2992 20
* 2346 972
= 2994 351
imp 2984 2995
imp 2993 2996
all 2997
all 2998
all 2999
all 3000
spec 981 2346 1205
spec 3001 57 3002
spec 2991 1 3003
spec 2982 2346 3004
spec 2976 1 3005
spec 2971 0 3006
spec 59 2346 1205
mp 2968 3007 3008
spec 52 2346 1205
mp 2966 3009 3010
= 2485 2416
imp 120 3012
imp 2786 3013
= 2346 8
* 2346 20
= 3016 65
imp 616 3017
imp 3015 3018
all 3019
all 3020
spec 966 2346 1205
spec 3021 0 3022
spec 3020 2346 3023
spec 3014 2511 3024
mp 2786 3025 2792
mp 2580 3026 2606
subst 2963 2964 2420 3011 3027
spec 72 0 1205
spec 71 2346 3029
subst 2941 2416 2420 3028 3030
mp 2938 2962 3031
subst 2897 2911 2420 2937 3032
mp 2896 2910 3033
subst 2857 2858 2801 2895 3034
spec 926 2356 1205
subst 2854 2855 2801 3035 3036
mp 2830 2853 3037
mp 2749 3038 2690
subst 2415 2802 2417 2829 3039
subst 2415 2417 2406 2800 3040
mp 2412 2413 3041
intro 3042
mp 2368 2410 3043
+ 2358 0
= 3045 2347
imp 3046 95
all 3047
imp 3048 95
+ 2373 0
= 3050 1
imp 3051 95
all 3052
imp 3053 95
= 3045 8
imp 3055 95
all 3056
imp 3057 95
+ 1 8
= 2379 3059
imp 3060 95
all 3061
imp 3062 95
imp 3058 3063
imp 3054 3064
+ 2498 0
= 3066 1
imp 3067 95
all 3068
imp 3069 95
+ 2500 0
= 3071 3059
imp 3072 95
all 3073
imp 3074 95
imp 124 3075
imp 3070 3076
all 3077
+ 143 143
+ 3079 0
= 3080 128
imp 3081 95
all 3082
imp 3083 95
+ 3079 20
+ 3085 0
= 3086 151
imp 3087 95
all 3088
imp 3089 95
imp 124 3090
imp 3084 3091
all 3092
all 3093
spec 160 2405 1205
spec 3094 1 3095
spec 3078 2358 3096
spec 3065 2355 3097
mp 2343 3098 1205
+ 2346 0
= 3100 2346
imp 3101 95
all 3102
imp 3103 95
= 3100 8
imp 3105 95
all 3106
imp 3107 95
= 3045 75
imp 3109 95
all 3110
imp 3111 95
imp 3108 3112
imp 346 3113
+ 2670 0
= 3115 164
imp 3116 95
all 3117
imp 3118 95
imp 124 3119
imp 321 3120
all 3121
all 3122
spec 173 57 1205
spec 3123 0 3124
spec 3122 2346 3125
spec 3114 2346 3126
mp 270 3127 1205
spec 113 2346 1205
mp 3104 3128 3129
mp 3049 3099 3130
mp 2364 3044 3131
mp 2354 2357 3132
intro 3133
intro 3134
gen 3135
spec 2345 65 3136
mp 1046 3137 1205
mp 956 3138 1205
intro 3139
= 266 164
imp 3141 95
all 3142
imp 3143 95
imp 270 3144
imp 321 3145
spec 959 8 1205
spec 3146 0 3147
mp 346 3148 1205
mp 270 3149 1205
mp 956 3140 3150
intro 3151
= 28 1
imp 3153 95
all 3154
imp 3155 95
imp 3156 95
imp 137 95
imp 3158 300
spec 571 8 1205
spec 3159 1 3160
spec 230 0 1205
spec 229 1 3162
imp 2344 249
spec 916 1 1205
spec 3164 0 3165
s 3059
+ 3167 0
= 3168 3059
imp 3169 95
all 3170
imp 3171 95
spec 197 5 1205
+ 8 57
+ 3174 0
= 3175 3059
imp 3176 95
all 3177
imp 3178 95
= 3168 3174
imp 3180 95
all 3181
imp 3182 95
s 2952
+ 3184 0
+ 20 57
= 3185 3186
imp 3187 95
all 3188
imp 3189 95
+ 3186 0
= 3191 8
imp 3192 95
all 3193
imp 3194 95
= 3185 8
imp 3196 95
all 3197
imp 3198 95
imp 3195 3199
imp 3190 3200
s 2442
+ 3202 0
= 3203 20
imp 3204 95
all 3205
imp 3206 95
= 3203 8
imp 3208 95
all 3209
imp 3210 95
imp 124 3211
imp 3207 3212
all 3213
+ 0 57
s 5
spec 141 3216 1205
spec 3214 3215 3217
spec 3201 5 3218
+ 3216 1
= 3220 3215
spec 3181 1 1205
+ 3167 1
= 3223 0
+ 61 57
= 0 3174
= 3174 0
+ 2511 2681
+ 1 57
= 3229 57
= 3228 3225
imp 3230 3231
imp 2695 3232
= 3229 8
+ 61 8
= 3228 3235
imp 3234 3236
imp 2695 3237
all 3238
= 2567 20
= 3228 351
imp 3234 3241
imp 3240 3242
all 3243
all 3244
+ 2511 2444
= 3246 351
imp 2443 3247
imp 3240 3248
all 3249
all 3250
all 3251
+ 2539 2444
= 3253 351
imp 938 3254
imp 3240 3255
all 3256
all 3257
all 3258
all 3259
spec 2558 1 2559
spec 3260 1 3261
spec 3252 57 3262
spec 3245 57 3263
spec 3239 57 3264
spec 3233 0 3265
mp 2695 3266 2570
spec 6 57 1205
mp 3230 3267 3268
= 3174 2584
imp 2680 3270
imp 2583 3271
= 3186 11
imp 2680 3273
imp 40 3274
all 3275
spec 923 57 2592
spec 3276 2511 3277
spec 3272 2681 3278
mp 2580 3279 2606
mp 2749 3280 2783
subst 3227 3228 3225 3269 3281
refl 3215
law 3283
subst 3226 3215 3225 3282 3284
+ 3225 2693
= 3286 3225
imp 2695 3287
imp 2695 3288
= 3286 3235
imp 2699 3290
imp 2695 3291
all 3292
= 3286 351
imp 2699 3294
imp 3240 3295
all 3296
all 3297
+ 3225 2444
= 3299 351
imp 2711 3300
imp 3240 3301
all 3302
all 3303
all 3304
spec 3260 57 3261
spec 3305 1 3306
spec 3298 57 3307
spec 3293 57 3308
spec 3289 0 3309
mp 2695 3310 2570
mp 2695 3311 2570
= 3216 3225
+ 2581 57
= 3167 3314
+ 3314 0
= 3223 3316
imp 2752 3317
imp 3315 3318
= 3184 8
+ 3184 1
= 3321 11
imp 2752 3322
imp 3320 3323
all 3324
= 3202 8
+ 3202 20
= 3327 11
imp 616 3328
imp 3326 3329
all 3330
all 3331
spec 924 3216 1205
spec 3332 1 3333
spec 3325 3225 3334
spec 3319 2693 3335
= 3167 0
+ 57 5
+ 57 3059
= 3339 0
+ 2681 2511
= 3341 3225
imp 2695 3342
imp 3230 3343
= 3341 3235
imp 2699 3345
imp 3230 3346
all 3347
= 3229 20
= 3341 351
imp 2699 3350
imp 3349 3351
all 3352
all 3353
+ 2681 2531
= 3355 351
imp 2711 3356
imp 3349 3357
all 3358
all 3359
all 3360
+ 2719 2531
= 3362 351
imp 938 3363
imp 3349 3364
all 3365
all 3366
all 3367
all 3368
spec 2738 57 2739
spec 3369 57 3370
spec 3361 1 3371
spec 3354 57 3372
spec 3348 57 3373
spec 3344 0 3374
mp 3230 3375 3268
mp 2695 3376 2570
= 5 2511
= 3059 0
= 3339 2753
imp 3379 3380
imp 2751 3381
= 2952 0
+ 57 2952
= 3384 11
imp 3383 3385
imp 2665 3386
all 3387
spec 2766 5 2767
spec 3388 2681 3389
spec 3382 2511 3390
mp 2749 3391 2690
+ 2693 2511
= 3393 2511
imp 2514 3394
imp 3230 3395
= 3393 3235
imp 2520 3397
imp 3230 3398
all 3399
= 3393 351
imp 2520 3401
imp 3349 3402
all 3403
all 3404
+ 2693 2531
= 3406 351
imp 2443 3407
imp 3349 3408
all 3409
all 3410
all 3411
spec 3369 1 3370
spec 3412 1 3413
spec 3405 57 3414
spec 3400 1 3415
spec 3396 0 3416
mp 3230 3417 3268
mp 2514 3418 2578
= 3059 2942
imp 120 3420
imp 2940 3421
spec 2957 0 2958
spec 2956 2693 3423
spec 3422 2511 3424
mp 2748 3425 2779
mp 2580 3426 2606
subst 3379 3393 2511 3419 3427
mp 3378 3392 3428
subst 3340 3341 3225 3377 3429
spec 926 5 1205
subst 3337 3338 3225 3430 3431
mp 3313 3336 3432
mp 2748 3433 2779
subst 3224 3286 3225 3312 3434
subst 3224 3225 3215 3285 3435
mp 3221 3222 3436
intro 3437
mp 3183 3219 3438
= 3191 3059
imp 3440 95
all 3441
imp 3442 95
imp 270 3443
imp 3156 3444
= 129 1
imp 3446 95
all 3447
imp 3448 95
+ 918 0
= 3450 3059
imp 3451 95
all 3452
imp 3453 95
imp 124 3454
imp 3449 3455
all 3456
spec 160 0 1205
spec 159 1 3458
spec 3457 57 3459
spec 3445 0 3460
mp 249 3461 1205
mp 270 3462 1205
mp 3179 3439 3463
mp 3172 3173 3464
intro 3465
mp 2344 3166 3466
mp 249 3163 3467
= 10 1
imp 3469 95
all 3470
imp 3471 95
imp 3472 95
spec 916 0 1205
spec 915 1 3474
= 266 1
imp 3476 95
all 3477
imp 3478 95
spec 197 1 1205
= 266 184
imp 3481 95
all 3482
imp 3483 95
imp 202 270
imp 3484 3485
imp 124 270
imp 346 3487
all 3488
spec 141 57 1205
spec 3489 209 3490
spec 3486 1 3491
= 266 209
spec 274 0 1205
+ 57 8
= 3495 0
= 0 9
= 9 0
= 3495 2753
imp 120 3499
imp 2751 3500
spec 2766 0 2767
spec 2765 2681 3502
spec 3501 2511 3503
mp 2749 3504 2690
mp 2580 3505 2606
subst 3496 3341 3225 3377 3506
spec 926 0 1205
subst 3498 266 3225 3507 3508
refl 209
law 3510
subst 3497 209 3225 3509 3511
mp 2749 3504 2783
mp 2580 3513 2606
subst 3496 3341 3225 3377 3514
subst 3496 3225 209 3512 3515
mp 3493 3494 3516
intro 3517
mp 276 3492 3518
mp 3472 3519 1205
mp 3479 3480 3520
intro 3521
mp 3473 3475 3522
mp 118 3468 3523
intro 3524
gen 3525
spec 250 8 3526
mp 3156 3527 1205
mp 340 1205 3528
intro 3529
mp 3157 3161 3530
mp 346 3152 3531
intro 3532
dne 3533
intro 3534
intro 3535
gen 3536
gen 3537
mp 1050 1205 3538
mp 1000 1205 1205
s 1056
+ 3541 0
= 3542 1053
imp 3543 95
all 3544
imp 3545 95
imp 3546 95
* 128 57
+ 928 3548
s 3549
+ 3550 0
= 3551 8
imp 3552 95
all 3553
imp 3554 95
imp 3555 95
= 11 3549
imp 3557 95
all 3558
imp 3559 95
imp 3556 3560
+ 54 1052
+ 54 2173
spec 916 3563 1205
spec 3561 3562 3564
s 1053
+ 3566 0
= 3567 1053
imp 3568 95
all 3569
imp 3570 95
spec 197 3562 1205
= 3567 3541
imp 3573 95
all 3574
imp 3575 95
+ 928 1052
s 3577
+ 3578 0
= 3579 3550
imp 3580 95
all 3581
imp 3582 95
= 3579 8
imp 3584 95
all 3585
imp 3586 95
imp 3555 3587
imp 3583 3588
* 1 128
+ 3590 1052
s 3591
+ 3592 0
= 3593 20
imp 3594 95
all 3595
imp 3596 95
= 3593 8
imp 3598 95
all 3599
imp 3600 95
imp 124 3601
imp 3597 3602
all 3603
s 3563
s 3562
spec 141 3606 1205
spec 3604 3605 3607
spec 3589 3562 3608
+ 3606 8
= 3610 3605
spec 3574 8 1205
+ 3566 20
= 3613 0
+ 54 3314
= 0 3541
= 3541 0
+ 57 3563
+ 57 1056
= 3619 0
+ 54 2750
+ 54 2582
+ 3621 3622
+ 2750 2582
= 3624 3314
+ 928 57
+ 2670 1
+ 3626 3627
+ 2670 57
= 3628 3629
+ 54 3626
+ 54 3627
+ 3631 3632
+ 54 3629
= 3633 3634
imp 3630 3635
imp 2514 3636
+ 3590 57
+ 2630 1
+ 3638 3639
= 3640 8
+ 54 3638
+ 54 3639
+ 3642 3643
= 3644 2619
imp 3641 3645
imp 2514 3646
all 3647
* 1 143
+ 3649 57
+ 2639 1
+ 3650 3651
= 3652 8
+ 54 3650
+ 54 3651
+ 3654 3655
= 3656 351
imp 3653 3657
imp 2704 3658
all 3659
all 3660
* 1 439
+ 3662 57
+ 3663 128
= 3664 8
+ 54 3663
+ 3666 2444
= 3667 351
imp 3665 3668
imp 2704 3669
all 3670
all 3671
all 3672
spec 2727 2750 2740
spec 3673 2582 3674
spec 3661 1 3675
spec 3648 3314 3676
spec 3637 0 3677
mp 2514 3678 2578
spec 3344 8 3374
mp 3230 3680 3268
mp 2695 3681 2570
mp 3625 3679 3682
= 3563 3622
= 57 3621
+ 1051 3626
= 57 3686
= 1056 0
+ 3686 0
= 3619 3689
imp 3688 3690
imp 3687 3691
= 3549 0
+ 57 3549
= 3694 11
imp 3693 3695
imp 2665 3696
all 3697
spec 2766 3563 2767
spec 3698 3621 3699
spec 3692 3622 3700
spec 2684 2750 2686
= 57 929
imp 2680 3703
+ 3590 0
= 8 3705
imp 120 3706
all 3707
spec 933 8 1205
spec 3708 57 3709
spec 3704 57 3710
mp 2660 3711 2689
mp 2751 3702 3712
mp 3685 3701 3713
+ 54 2939
+ 3715 3622
+ 2939 2582
= 3717 2582
+ 928 1
+ 3719 3627
= 3720 3627
+ 54 3719
+ 3722 3632
= 3723 3632
imp 3721 3724
imp 2514 3725
+ 3590 1
+ 3727 3639
= 3728 8
+ 54 3727
+ 3730 3643
= 3731 2619
imp 3729 3732
imp 2514 3733
all 3734
+ 3649 1
+ 3736 3651
= 3737 8
+ 54 3736
+ 3739 3655
= 3740 351
imp 3738 3741
imp 2704 3742
all 3743
all 3744
+ 3662 1
+ 3746 128
= 3747 8
+ 54 3746
+ 3749 2444
= 3750 351
imp 3748 3751
imp 2704 3752
all 3753
all 3754
all 3755
spec 2727 2939 2740
spec 3756 2582 3757
spec 3745 1 3758
spec 3735 2582 3759
spec 3726 0 3760
mp 2514 3761 2578
spec 3396 8 3416
mp 3230 3763 3268
mp 2514 3764 2578
mp 3718 3762 3765
= 2173 3622
= 54 3715
+ 1051 3719
= 1051 3769
= 1055 0
+ 3769 0
= 1056 3772
imp 3771 3773
imp 3770 3774
= 928 8
= 3548 0
= 3549 11
imp 3777 3778
imp 3776 3779
all 3780
= 3590 8
+ 3590 20
= 3783 11
imp 616 3784
imp 3782 3785
all 3786
all 3787
spec 924 54 1205
spec 3788 2173 3789
spec 3781 3715 3790
spec 3775 3622 3791
= 1051 0
+ 61 2939
* 1 3794
* 1 2939
= 3796 2939
= 1052 1
* 1 3719
= 3799 3719
+ 61 3719
* 1 3801
= 3802 3722
imp 3800 3803
imp 3798 3804
* 1 3727
= 3806 8
+ 61 3727
* 1 3808
= 3809 2619
imp 3807 3810
imp 3798 3811
all 3812
= 1052 20
* 1 3736
= 3815 8
+ 61 3736
* 1 3817
= 3818 351
imp 3816 3819
imp 3814 3820
all 3821
all 3822
* 1 2531
= 3824 351
imp 3782 3825
imp 3814 3826
all 3827
all 3828
all 3829
= 3649 20
* 1 972
= 3832 351
imp 3782 3833
imp 3831 3834
all 3835
all 3836
all 3837
all 3838
spec 981 1 1205
spec 3839 57 3840
spec 3830 2939 3841
spec 3823 1 3842
spec 3813 2939 3843
spec 3805 0 3844
spec 55 57 1205
mp 3798 3845 3846
* 1 1
= 3848 1
* 1 2693
= 3850 2693
imp 3849 3851
imp 3849 3852
= 3848 8
= 3850 2619
imp 3854 3855
imp 3849 3856
all 3857
= 3848 20
= 3850 351
imp 3854 3860
imp 3859 3861
all 3862
all 3863
* 1 2444
= 3865 351
imp 3782 3866
imp 3859 3867
all 3868
all 3869
all 3870
spec 3839 1 3840
spec 3871 1 3872
spec 3864 1 3873
spec 3858 1 3874
spec 3853 8 3875
spec 52 1 1205
mp 3849 3876 3877
mp 3849 3878 3877
mp 3797 3847 3879
= 0 3794
= 1051 54
imp 120 3882
imp 2772 3883
= 928 65
imp 616 3885
imp 2946 3886
all 3887
all 3888
spec 966 1 1205
spec 3889 0 3890
spec 3888 1 3891
spec 3884 3794 3892
mp 2772 3893 2778
+ 2581 3719
= 0 3895
= 3895 0
+ 0 2939
+ 8 3719
= 3899 11
= 3719 0
add0 1
law 3902
= 3719 2
spec 55 8 1205
refl 2939
law 3906
subst 3904 1051 1 3905 3907
subst 3901 2513 1 3903 3908
refl 3898
law 3910
subst 3900 2939 1 3909 3911
+ 0 3719
= 3895 3913
refl 3794
law 3915
subst 3914 61 0 2601 3916
subst 3897 3898 2 3912 3917
subst 3897 2 0 2599 3918
subst 3896 3794 0 3919 3916
mp 3881 3894 3920
subst 3793 3795 3715 3880 3921
mp 3768 3792 3922
= 2670 0
* 57 3622
* 57 2582
= 3926 2582
* 57 3627
= 3928 3627
* 57 3632
= 3930 3632
imp 3929 3931
imp 2614 3932
* 57 3639
= 3934 8
* 57 3643
= 3936 2619
imp 3935 3937
imp 2614 3938
all 3939
* 57 3651
= 3941 8
* 57 3655
= 3943 351
imp 3942 3944
imp 2624 3945
all 3946
all 3947
spec 2638 2582 2650
spec 3948 1 3949
spec 3940 2582 3950
spec 3933 0 3951
mp 2614 3952 2655
* 57 57
= 3954 57
* 57 2511
= 3956 2511
imp 2614 3957
imp 3955 3958
= 2613 8
= 3956 3235
imp 3960 3961
imp 3955 3962
all 3963
= 3954 20
= 3956 351
imp 3960 3966
imp 3965 3967
all 3968
all 3969
* 57 2531
= 3971 351
imp 2631 3972
imp 3965 3973
all 3974
all 3975
all 3976
spec 2648 57 2649
spec 3977 1 3978
spec 3970 57 3979
spec 3964 1 3980
spec 3959 8 3981
spec 59 57 1205
mp 3955 3982 3983
mp 2614 3984 2655
mp 3927 3953 3985
= 8 3622
= 2670 61
imp 616 3988
imp 2660 3989
= 128 0
= 2630 65
imp 3991 3992
imp 2665 3993
all 3994
spec 2675 8 2676
spec 3995 57 3996
spec 3990 3622 3997
mp 2660 3998 2689
+ 1051 3627
= 0 4000
= 4000 0
spec 6 8 1205
+ 1 2582
+ 1 3627
= 4005 5
= 3627 0
+ 8 1
add0 8
law 4009
= 3627 2
spec 62 8 1205
refl 2582
law 4013
subst 4011 2581 8 4012 4014
subst 4007 4008 8 4010 4015
refl 4004
law 4017
subst 4006 2582 8 4016 4018
+ 0 3627
= 4000 4020
spec 55 0 1205
refl 3622
law 4023
subst 4021 54 1 4022 4024
subst 4002 4004 3059 4019 4025
subst 4002 3059 8 4003 4026
subst 4001 3622 8 4027 4024
mp 3987 3999 4028
subst 3924 3925 3622 3986 4029
spec 1707 57 1708
subst 3771 2581 3622 4030 4031
mp 3767 3923 4032
subst 3688 3716 3622 3766 4033
mp 3684 3714 4034
subst 3620 3623 3615 3683 4035
spec 926 3563 1205
subst 3617 3618 3615 4036 4037
refl 3605
law 4039
subst 3616 3605 3615 4038 4040
= 3606 3621
= 3566 3686
= 3613 3689
imp 616 4044
imp 4043 4045
= 3578 8
+ 3578 128
= 4048 11
imp 3991 4049
imp 4047 4050
all 4051
= 3592 8
+ 3592 20
= 4054 11
imp 616 4055
imp 4053 4056
all 4057
all 4058
spec 924 3606 1205
spec 4059 8 4060
spec 4052 3621 4061
spec 4046 3622 4062
= 3566 0
+ 57 3562
+ 57 1053
= 4066 0
+ 3621 3715
+ 2750 2939
= 4069 2750
+ 3626 3719
= 4071 3626
+ 3631 3722
= 4073 3631
imp 4072 4074
imp 2514 4075
+ 3638 3727
= 4077 8
+ 3642 3730
= 4079 2619
imp 4078 4080
imp 2514 4081
all 4082
+ 3650 3736
= 4084 8
+ 3654 3739
= 4086 351
imp 4085 4087
imp 2704 4088
all 4089
all 4090
spec 3673 2939 3674
spec 4091 1 4092
spec 4083 2750 4093
spec 4076 0 4094
mp 2514 4095 2578
spec 2698 8 2744
mp 2514 4097 2578
mp 2695 4098 2570
mp 4070 4096 4099
= 3562 3715
= 1053 0
= 4066 3689
imp 4102 4103
imp 3687 4104
= 3577 0
+ 57 3577
= 4107 11
imp 4106 4108
imp 2665 4109
all 4110
spec 2766 3562 2767
spec 4111 3621 4112
spec 4105 3715 4113
mp 3685 4114 3713
+ 3715 3715
+ 2939 2939
= 4117 2939
+ 3719 3719
= 4119 3719
+ 3722 3722
= 4121 3722
imp 4120 4122
imp 2514 4123
+ 3727 3727
= 4125 8
+ 3730 3730
= 4127 2619
imp 4126 4128
imp 2514 4129
all 4130
+ 3736 3736
= 4132 8
+ 3739 3739
= 4134 351
imp 4133 4135
imp 2704 4136
all 4137
all 4138
spec 3756 2939 3757
spec 4139 1 4140
spec 4131 2939 4141
spec 4124 0 4142
mp 2514 4143 2578
+ 2693 2693
= 4145 2693
imp 2514 4146
imp 2514 4147
= 4145 2619
imp 2520 4149
imp 2514 4150
all 4151
= 4145 351
imp 2520 4153
imp 2704 4154
all 4155
all 4156
+ 2693 2444
= 4158 351
imp 2443 4159
imp 2704 4160
all 4161
all 4162
all 4163
spec 2727 1 2740
spec 4164 1 4165
spec 4157 1 4166
spec 4152 1 4167
spec 4148 8 4168
mp 2514 4169 2578
mp 2514 4170 2578
mp 4118 4144 4171
= 1052 3715
= 1052 0
= 1053 3772
imp 4174 4175
imp 3770 4176
= 3577 11
imp 4174 4178
imp 3776 4179
all 4180
spec 3788 1052 3789
spec 4181 3715 4182
spec 4177 3715 4183
mp 3768 4184 3922
* 1 3621
* 1 2750
= 4187 2939
* 1 3626
= 4189 3719
* 1 3631
= 4191 3722
imp 4190 4192
imp 3849 4193
* 1 3638
= 4195 8
* 1 3642
= 4197 2619
imp 4196 4198
imp 3849 4199
all 4200
* 1 3650
= 4202 8
* 1 3654
= 4204 351
imp 4203 4205
imp 3859 4206
all 4207
all 4208
spec 3871 2750 3872
spec 4209 1 4210
spec 4201 2939 4211
spec 4194 0 4212
mp 3849 4213 3877
* 1 2681
= 4215 2693
imp 3798 4216
imp 3849 4217
= 1052 8
= 4215 2619
imp 4219 4220
imp 3849 4221
all 4222
= 4215 351
imp 4219 4224
imp 3859 4225
all 4226
all 4227
spec 3871 57 3872
spec 4228 1 4229
spec 4223 1 4230
spec 4218 8 4231
mp 3849 4232 3877
mp 3798 4233 3846
mp 4188 4214 4234
= 1052 54
imp 2680 4236
imp 2772 4237
= 1052 65
imp 2680 4239
imp 2946 4240
all 4241
spec 3889 57 3890
spec 4242 1 4243
spec 4238 3621 4244
mp 2772 4245 2778
mp 3685 4246 3713
subst 4174 4186 3715 4235 4247
mp 4173 4185 4248
subst 4102 4116 3715 4172 4249
mp 4101 4115 4250
subst 4067 4068 3621 4100 4251
spec 926 3562 1205
subst 4064 4065 3621 4252 4253
mp 4042 4063 4254
mp 3987 4255 4028
subst 3614 3623 3615 3683 4256
subst 3614 3615 3605 4041 4257
mp 3611 3612 4258
intro 4259
mp 3576 3609 4260
mp 3546 4261 1205
mp 3571 3572 4262
intro 4263
mp 3547 3565 4264
gen 4265
gen 4266
mp 1062 3540 4267
intro 4268
mp 1065 3539 4269
intro 4270
mp 1068 2337 4271
intro 4272
intro 4273
spec 862 0 1205
* 143 57
= 1946 4276
imp 4277 95
all 4278
imp 4279 95
imp 653 95
= 143 1
imp 4282 95
= 1803 440
imp 4284 95
all 4285
imp 4286 95
imp 4287 435
imp 4283 4288
= 439 1
imp 4290 95
* 1836 0
= 4292 1386
imp 4293 95
all 4294
imp 4295 95
imp 4296 435
imp 4291 4297
all 4298
spec 721 128 1205
spec 4299 0 4300
spec 4289 57 4301
= 1 128
imp 2752 95
imp 270 4304
spec 205 1 1205
spec 4305 128 4306
mp 659 4307 1205
= 0 143
refl 128
law 4310
subst 4309 128 1 1205 4311
mp 4303 4308 4312
intro 4313
mp 4281 4302 4314
= 1803 8
imp 4316 95
all 4317
imp 4318 95
= 0 4276
spec 59 128 1205
refl 3548
law 4322
subst 4320 3548 128 4321 4323
= 1946 439
imp 4325 95
all 4326
imp 4327 95
= 1946 731
imp 4329 95
all 4330
imp 4331 95
imp 735 513
imp 1107 4333
= 475 439
imp 4335 95
all 4336
imp 4337 95
all 4334
imp 4339 95
imp 4338 4340
= 475 731
imp 4342 95
all 4343
imp 4344 95
imp 4341 95
imp 4346 95
imp 4345 4347
mp 4346 1205 1205
intro 4349
intro 4350
mp 4348 1205 4351
intro 4352
dne 4353
mp 4339 1205 1205
intro 4355
intro 4356
mp 4341 4354 4357
intro 4358
dne 4359
spec 4334 322 4360
imp 435 4287
imp 435 4296
all 4363
spec 715 128 1205
spec 4364 0 4365
spec 4362 20 4366
mp 374 4367 1205
subst 4319 542 439 1205 4368
mp 4332 4361 4369
spec 4362 8 4366
mp 255 4371 1205
subst 4319 164 143 1205 4372
mp 4328 4370 4373
subst 4319 128 3548 4324 4374
mp 4280 4315 4375
mp 782 4275 4376
intro 4377
intro 4378
gen 4379
intro 4380
intro 4381
intro 4382
intro 4383
gen 4384
gen 4385
gen 4386
gen 4387
gen 4388
mp 1040 4274 4389
intro 4390
imp 1019 771
imp 809 4392
all 4393
imp 1004 771
imp 255 4395
all 4396
imp 1006 4397
spec 839 65 1205
spec 4398 542 4399
imp 255 4392
all 4401
imp 374 4392
all 4403
= 65 970
imp 4405 95
all 4406
imp 4407 95
imp 4408 772
all 4409
imp 774 4410
imp 1015 4411
all 4412
spec 1010 8 1205
spec 4413 0 4414
spec 1008 542 4415
imp 1019 803
all 4417
imp 1215 771
imp 255 4419
all 4420
imp 2298 4421
spec 839 542 1205
spec 4422 8 4423
imp 1015 2298
imp 1211 4425
* 1099 128
= 65 4427
imp 4428 95
all 4429
imp 4430 95
imp 4431 772
all 4432
imp 774 4433
imp 1232 4434
all 4435
spec 1010 128 1205
spec 4436 20 4437
spec 4426 8 4438
mp 865 4439 1205
mp 1013 4440 1205
mp 4418 4424 4441
mp 4404 4416 4442
imp 1019 772
all 4444
spec 4422 0 4423
spec 4426 0 4438
mp 1015 4447 1205
mp 832 4448 1205
mp 4445 4446 4449
mp 4402 4443 4450
mp 4394 4400 4451
intro 4452
intro 4453
intro 4454
intro 4455
gen 4456
gen 4457
gen 4458
gen 4459
mp 1030 4391 4460
intro 4461
spec 1012 0 1205
imp 1004 374
imp 374 1004
imp 4465 95
imp 4464 4466
imp 513 771
imp 255 4468
all 4469
imp 735 771
imp 255 4471
all 4472
imp 1019 378
imp 378 1019
imp 4475 95
imp 4474 4476
imp 4477 95
imp 4473 4478
imp 1107 771
imp 255 4480
all 4481
= 65 1836
imp 4483 95
all 4484
imp 4485 95
imp 4486 255
imp 255 4486
imp 4488 95
imp 4487 4489
imp 4490 95
imp 4482 4491
all 4492
spec 829 128 1205
spec 4493 20 4494
spec 4479 0 4495
imp 374 4468
all 4497
imp 832 774
imp 880 4499
spec 836 0 1205
spec 835 8 4501
spec 4500 128 4502
mp 255 4503 1205
imp 1211 4473
spec 839 128 1205
spec 4505 8 4506
mp 865 4507 1205
mp 4498 4504 4508
mp 4470 4496 4509
mp 4464 1205 1205
intro 4511
intro 4512
mp 4467 4510 4513
intro 4514
dne 4515
mp 1004 4516 1205
mp 374 4463 4517
mp 255 4518 1205
intro 4519
intro 4520
gen 4521
intro 4522
intro 4523
gen 4524
gen 4525
gen 4526
mp 1011 4462 4527
intro 4528
* 0 0
spec 113 4530 1205
mp 996 1205 4531
spec 990 0 1205
mp 990 4532 4533
intro 4534
gen 4535
mp 1000 4529 4536
intro 4537
s 4530
+ 4539 2405
* 209 209
= 4540 4541
spec 988 2405 1205
+ 984 2338
= 4544 0
+ 0 4530
+ 0 4546
+ 57 4547
= 0 986
= 986 0
* 266 266
* 3495 3495
= 4552 0
+ 266 4546
+ 3495 0
+ 57 11
= 4555 4556
all 4557
spec 26 57 1205
spec 4558 0 4559
spec 4557 4546 4560
* 57 266
* 0 266
+ 4562 4563
* 57 3495
* 8 3495
+ 4565 4566
= 4567 0
+ 266 4563
+ 3495 4566
= 4570 4555
= 4566 0
+ 58 4530
+ 2173 983
+ 0 983
= 4574 4575
spec 59 0 1205
refl 4573
law 4578
subst 4576 58 0 4577 4579
* 8 266
+ 2173 65
= 4581 4582
spec 80 0 1205
spec 79 57 4584
spec 4583 0 4585
subst 4572 4573 4546 4580 4586
refl 4569
law 4588
subst 4571 4563 4546 4587 4589
+ 0 4566
= 4567 4591
= 4565 0
+ 3954 61
+ 3954 2581
= 4595 0
+ 57 61
+ 57 2581
= 4598 266
refl 4597
law 4600
subst 4599 61 0 2601 4601
+ 0 2581
= 4595 4603
spec 62 57 1205
refl 4594
law 4606
subst 4604 3954 57 4605 4607
subst 4596 4597 266 4602 4608
= 4562 4594
* 57 11
+ 2581 61
= 4611 4612
all 4613
spec 80 57 1205
spec 4614 57 4615
spec 4610 0 4616
subst 4593 4594 266 4609 4617
refl 4564
law 4619
subst 4592 4562 266 4618 4620
subst 4568 4569 4554 4590 4621
* 3495 0
+ 61 65
= 4623 4624
all 4625
spec 86 57 1205
spec 4626 0 4627
spec 4625 266 4628
subst 4553 4564 4554 4622 4629
subst 4553 4554 4548 4561 4630
* 266 209
* 3495 9
= 4633 4623
spec 18 0 1205
spec 17 57 4635
s 2
s 4008
= 4638 209
refl 4637
law 4640
subst 4639 2 0 2599 4641
addS 0 1
law 4643
subst 3227 4637 209 4642 4644
subst 3226 3215 209 4645 3284
subst 3498 3215 266 4636 4646
refl 4632
law 4648
subst 4634 209 266 4647 4649
* 0 9
= 986 4651
refl 4541
law 4653
subst 4652 209 266 4647 4654
subst 4550 4632 4551 4650 4655
subst 4550 4551 4548 4631 4656
subst 4549 4541 4548 4657 4654
+ 57 4530
+ 4659 2405
+ 57 983
+ 4661 2338
= 4662 0
+ 4530 2405
+ 57 4664
+ 983 2338
+ 57 4666
= 4667 266
= 4666 0
+ 4530 0
+ 0 4670
+ 983 8
+ 8 4672
= 4673 11
= 992 4575
spec 18 4530 1205
spec 4675 0 4676
refl 4671
law 4678
subst 4674 4670 4546 4677 4679
+ 983 11
+ 8 992
= 4681 4682
* 20 20
+ 4684 11
+ 4684 0
+ 8 4686
= 4685 4687
all 4688
spec 37 4530 1205
spec 4689 0 4690
spec 4683 0 4691
subst 4669 4671 4547 4680 4692
refl 4665
law 4694
subst 4668 4664 4547 4693 4695
+ 4661 0
+ 57 992
= 4697 4698
spec 4558 4530 4559
spec 4699 2405 4700
subst 4663 4665 4548 4696 4701
+ 0 2338
= 4544 4703
= 984 0
+ 4530 57
spec 4675 57 4676
+ 983 57
= 0 4708
= 4708 0
+ 4530 1
s 4711
+ 983 1
s 4713
= 4714 209
add0 4530
law 4716
refl 4712
law 4718
subst 4715 4711 4530 4717 4719
addS 4530 1
law 4721
subst 4710 4712 4539 4720 4722
refl 4706
law 4724
subst 4709 4706 4539 4723 4725
subst 4705 4706 4659 4707 4726
refl 4540
law 4728
subst 4704 4539 4659 4727 4729
subst 4545 4660 4548 4702 4730
subst 4545 4548 4541 4658 4731
mp 4542 4543 4732
intro 4733
gen 4734
mp 991 4538 4735
intro 4736
+ 440 143
* 731 4738
= 4739 0
+ 2058 970
* 1146 8
+ 4742 1317
= 4743 0
+ 76 970
+ 164 1317
+ 164 0
= 4746 4747
refl 4745
law 4749
subst 4748 970 8 1205 4750
+ 70 1317
= 4743 4752
refl 4741
law 4754
subst 4753 968 20 1205 4755
subst 4744 4745 351 4751 4756
+ 1690 1312
= 0 4743
+ 1690 970
+ 1693 1317
+ 1693 0
= 4761 4762
refl 4760
law 4764
subst 4763 970 1312 1322 4765
+ 0 1317
= 4743 4767
= 4742 0
* 1692 8
= 4770 0
* 439 1386
= 4772 442
refl 2046
law 4774
subst 4773 442 1335 1596 4775
spec 1872 0 1873
subst 4771 2046 1724 4776 4777
subst 4771 1724 1690 1758 4778
= 4742 70
refl 2058
law 4781
subst 4780 968 1628 1630 4782
subst 4769 2045 1690 4779 4783
subst 4768 2058 1690 4784 4755
subst 4744 4760 4758 4766 4785
subst 4759 4741 4758 4786 4755
+ 1730 128
* 439 4788
+ 1732 143
* 731 4790
= 4791 0
* 439 1730
+ 4793 970
* 731 1732
+ 4795 1317
= 4796 0
= 4796 4767
= 4795 0
* 0 968
= 2226 65
refl 4800
law 4802
subst 4801 968 1628 1630 4803
* 1335 143
spec 1846 143 1847
* 442 143
* 1386 439
= 4808 1335
refl 4807
law 4810
subst 4809 442 1335 1596 4811
= 0 4808
spec 1751 143 1861
subst 4813 4807 4793 4814 4811
subst 4799 4807 4805 4812 4815
subst 4799 4805 4800 4806 4816
subst 4799 4800 1690 4804 4817
refl 4794
law 4819
subst 4798 4793 1690 4818 4820
subst 4797 4760 4758 4766 4821
+ 1732 0
* 731 4823
+ 4795 939
= 4824 4825
* 1099 11
+ 1492 1298
= 4827 4828
all 4829
spec 80 439 1205
spec 4830 1730 4831
spec 4826 128 4832
subst 4792 4794 4758 4822 4833
= 4739 939
+ 0 143
= 4738 4836
refl 972
law 4838
subst 4837 475 1730 1741 4839
refl 973
law 4841
subst 4835 972 4788 4840 4842
subst 4740 4789 4758 4834 4843
subst 4740 4758 4741 4787 4844
subst 4740 4741 351 4757 4845
intro 4846
intro 4847
gen 4848
gen 4849
gen 4850
gen 4851
gen 4852
gen 4853
mp 982 4737 4854
intro 4855
= 600 0
= 755 76
refl 890
law 4859
subst 4858 20 0 1205 4860
* 0 128
= 600 4862
refl 542
law 4864
subst 4863 128 8 1205 4865
subst 4857 890 65 4861 4866
intro 4867
intro 4868
gen 4869
gen 4870
gen 4871
gen 4872
mp 967 4856 4873
intro 4874
+ 3954 0
= 4876 75
imp 4877 95
all 4878
imp 4879 95
= 266 3954
imp 4881 95
all 4882
imp 4883 95
= 4876 8
imp 4885 95
all 4886
imp 4887 95
imp 4888 270
imp 4884 4889
spec 3489 3954 3490
spec 4890 65 4891
= 57 3954
imp 2680 270
spec 126 57 1205
spec 4894 3954 4895
= 0 3954
refl 3954
law 4898
subst 4897 3954 57 4605 4899
mp 4893 4896 4900
mp 4884 4892 4901
= 4876 164
imp 4903 95
all 4904
imp 4905 95
imp 270 4906
imp 321 4907
= 3115 473
imp 4909 95
all 4910
imp 4911 95
imp 124 4912
imp 659 4913
all 4914
spec 3123 8 3124
spec 4915 57 4916
spec 4908 0 4917
mp 346 4918 1205
mp 270 4919 1205
mp 4880 4902 4920
intro 4921
intro 4922
gen 4923
gen 4924
mp 960 4875 4925
intro 4926
+ 1492 439
+ 1386 143
+ 4928 4929
= 4930 0
* 935 0
+ 4932 937
+ 1099 731
* 4934 8
+ 439 143
+ 4935 4936
= 4937 0
+ 76 937
+ 164 4936
= 4940 4747
refl 4939
law 4942
subst 4941 937 8 1205 4943
+ 70 4936
= 4937 4945
refl 4933
law 4947
subst 4946 935 20 1205 4948
subst 4938 4939 351 4944 4949
+ 128 143
+ 1319 4951
+ 1335 4952
= 0 4937
+ 1335 1319
+ 4955 4951
* 8 1099
+ 1593 4957
+ 4958 0
+ 4957 0
+ 1593 4960
= 4959 4961
* 20 1099
+ 4963 8
+ 4964 0
+ 4963 11
= 4965 4966
all 4967
spec 26 1335 1205
spec 4968 1319 4969
spec 4962 4951 4970
+ 4955 937
+ 4958 4936
= 4973 4959
+ 439 0
+ 0 439
= 4975 4976
spec 18 143 1205
spec 4977 128 4978
refl 4972
law 4980
subst 4974 937 4951 4979 4981
+ 0 4936
= 4937 4983
= 4935 0
+ 439 731
* 4986 0
+ 731 1099
* 4988 8
= 4989 0
+ 442 939
+ 1386 1492
= 4992 0
+ 1335 939
+ 1593 1492
+ 1593 0
= 4995 4996
* 0 1099
= 1298 4998
spec 72 731 1205
spec 4999 0 5000
refl 4994
law 5002
subst 4997 939 1319 5001 5003
+ 0 1492
= 4992 5005
refl 4991
law 5007
subst 5006 442 1335 1596 5008
subst 4993 4994 4955 5004 5009
* 4988 0
+ 939 1298
= 5011 5012
+ 1099 8
* 5014 0
+ 1298 65
= 5015 5016
all 5017
spec 86 439 1205
spec 5018 731 5019
spec 5013 0 5020
subst 4990 4991 4955 5010 5021
= 4935 70
+ 1099 0
+ 0 1099
= 5024 5025
spec 18 731 1205
spec 5026 439 5027
refl 4932
law 5029
subst 5023 935 4986 5028 5030
subst 4985 4987 4955 5022 5031
subst 4984 4932 4955 5032 4948
subst 4938 4972 4956 4982 5033
subst 4938 4956 4953 4971 5034
subst 4954 4933 4953 5035 4948
+ 1319 143
+ 1335 128
+ 5037 5038
+ 4957 439
+ 1593 143
+ 5040 5041
= 5042 0
+ 1335 4951
+ 1319 5044
+ 4957 4996
= 5046 4961
* 20 1087
+ 5048 11
+ 5048 0
+ 8 5050
= 5049 5051
all 5052
spec 37 1319 1205
spec 5053 1335 5054
spec 5047 4951 5055
+ 143 5038
+ 1319 5057
+ 439 5041
+ 4957 5059
= 5060 4960
= 5059 0
+ 1335 937
+ 1593 4936
= 5064 4996
refl 5063
law 5066
subst 5065 937 4951 4979 5067
+ 439 4996
+ 1593 4975
= 5069 5070
+ 731 11
+ 731 0
+ 8 5073
= 5072 5074
all 5075
spec 37 143 1205
spec 5076 1335 5077
spec 5071 128 5078
subst 5062 5063 5044 5068 5079
refl 5058
law 5081
subst 5061 5057 5044 5080 5082
+ 5040 0
+ 4957 4975
= 5084 5085
+ 5048 8
+ 5087 0
= 5088 5049
all 5089
spec 26 1319 1205
spec 5090 143 5091
spec 5086 5038 5092
subst 5043 5058 5045 5083 5093
subst 5043 5045 4953 5056 5094
+ 5037 941
+ 5040 4929
= 5097 5084
= 4929 4836
refl 941
law 5100
subst 5099 442 1335 1596 5101
refl 5096
law 5103
subst 5098 941 5038 5102 5104
+ 0 4929
= 4930 5106
= 4928 4976
refl 940
law 5109
subst 5108 939 1319 5001 5110
refl 942
law 5112
subst 5107 940 5037 5111 5113
subst 4931 5096 5039 5105 5114
subst 4931 5039 4953 5095 5115
subst 4931 4953 4933 5036 5116
subst 4931 4933 351 4950 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
gen 5124
gen 5125
gen 5126
mp 952 4927 5127
intro 5128
+ 3590 8
= 0 5130
= 5130 0
spec 6 0 1205
= 5130 16
spec 55 20 1205
refl 929
law 5136
subst 5134 928 1 5135 5137
subst 5132 5 0 5133 5138
subst 5131 929 0 5139 5137
subst 616 0 929 5140 1205
intro 5141
gen 5142
gen 5143
gen 5144
mp 934 5129 5145
intro 5146
gen 4647
mp 927 5147 5148
intro 5149
= 937 0
+ 8 20
+ 20 128
= 5153 28
refl 5152
law 5155
subst 5154 20 0 1205 5156
+ 0 128
= 937 5158
refl 918
law 5160
subst 5159 128 8 1205 5161
subst 5151 5152 11 5157 5162
intro 5163
intro 5164
gen 5165
gen 5166
gen 5167
gen 5168
mp 925 5150 5169
intro 5170
imp 220 95
spec 571 0 1205
spec 570 8 5173
mp 5172 5174 1205
mp 202 1205 5175
intro 5176
dne 5177
intro 5178
gen 5179
gen 5180
mp 917 5171 5181
intro 5182
* 755 0
= 5184 75
imp 5185 95
all 5186
imp 5187 95
imp 412 5188
spec 715 0 1205
spec 714 8 5190
spec 5189 128 5191
mp 876 1205 1205
intro 5193
intro 5194
mp 888 1205 5195
intro 5196
dne 5197
mp 876 5192 5198
mp 896 1205 5199
spec 5189 20 5191
mp 886 1205 1205
intro 5202
intro 5203
mp 888 1205 5204
intro 5205
dne 5206
mp 880 1205 1205
intro 5208
intro 5209
mp 885 5207 5210
intro 5211
dne 5212
mp 880 5201 5213
mp 901 1205 5214
imp 4348 95
= 65 1986
imp 5217 95
all 5218
imp 5219 95
= 65 1312
imp 5221 95
all 5222
imp 5223 95
= 65 1942
imp 5225 95
all 5226
imp 5227 95
imp 5224 5228
imp 5220 5229
imp 5216 5230
= 442 1099
imp 5232 95
all 5233
imp 5234 95
imp 1145 95
all 5236
imp 5237 95
imp 1107 735
imp 1091 5239
all 5240
imp 5241 95
imp 5238 5242
imp 5243 95
imp 5244 95
imp 5235 5245
imp 5246 95
= 65 4963
imp 5248 95
all 5249
imp 5250 95
= 65 1784
imp 5252 95
all 5253
imp 5254 95
imp 5255 749
imp 5251 5256
imp 5247 5257
all 5258
= 322 1087
imp 5260 95
all 5261
imp 5262 95
= 322 1099
imp 5264 95
all 5265
imp 5266 95
imp 1091 378
imp 1078 5268
all 5269
imp 5270 95
imp 5267 5271
imp 5272 95
imp 5273 95
imp 5263 5274
imp 5275 95
= 65 5048
imp 5277 95
all 5278
imp 5279 95
imp 5251 759
imp 5280 5281
imp 5276 5282
all 5283
all 5284
imp 1086 736
all 5286
imp 5287 95
imp 730 5288
imp 5289 95
imp 5290 95
imp 1556 5291
imp 5292 95
* 20 1074
= 65 5294
imp 5295 95
all 5296
imp 5297 95
imp 5298 760
imp 5293 5299
all 5300
all 5301
all 5302
spec 766 143 1205
spec 5303 128 5304
spec 5285 20 5305
spec 5259 8 5306
spec 5231 0 5307
mp 744 5308 1205
mp 749 5309 1205
mp 754 5310 1205
intro 5311
intro 5312
gen 5313
mp 902 5215 5314
intro 5315
mp 905 5200 5316
intro 5317
intro 5318
gen 5319
gen 5320
gen 5321
gen 5322
mp 913 5183 5323
intro 5324
spec 864 0 1205
= 442 143
imp 5327 95
all 5328
imp 5329 95
= 76 731
imp 5331 95
all 5332
imp 5333 95
= 939 8
imp 5335 95
all 5336
imp 5337 95
imp 5338 435
imp 5334 5339
spec 706 0 1205
spec 705 143 5341
spec 5340 128 5342
mp 513 5343 1205
mp 5330 5344 1205
mp 378 5326 5345
= 475 8
imp 5347 95
all 5348
imp 5349 95
imp 5350 435
imp 876 5351
spec 705 20 5341
spec 5352 8 5353
mp 374 5354 1205
mp 404 5355 1205
mp 255 5346 5356
intro 5357
intro 5358
gen 5359
intro 5360
intro 5361
intro 5362
gen 5363
gen 5364
gen 5365
gen 5366
mp 872 5325 5367
intro 5368
spec 860 0 1205
spec 859 57 5370
mp 782 5371 1205
spec 103 0 1205
mp 103 5372 5373
intro 5374
gen 5375
mp 863 5369 5376
intro 5377
imp 340 95
= 11 128
imp 5380 95
all 5381
imp 5382 95
imp 5383 616
imp 137 5384
spec 230 8 1205
spec 5385 0 5386
imp 208 137
imp 412 5388
spec 850 8 1205
spec 5389 0 5390
mp 435 5391 1205
mp 208 5392 1205
mp 124 5387 5393
spec 850 0 1205
spec 849 8 5395
mp 255 5396 1205
mp 5379 5397 1205
mp 220 5394 5398
mp 120 1205 5399
intro 5400
= 0 8
refl 8
law 5403
subst 341 8 1 1205 5404
subst 120 1 8 5405 1205
intro 5406
= 54 20
imp 5408 95
all 5409
imp 5410 95
spec 856 8 1205
subst 374 0 1 1205 1205
mp 5411 5412 5413
mp 340 5407 5414
refl 0
law 5416
subst 5402 0 8 5415 5417
mp 120 1205 5418
intro 5419
mp 208 5401 5420
intro 5421
dne 5422
mp 120 1205 5423
intro 5424
subst 5402 0 1 1205 5417
subst 616 1 0 5426 1205
intro 5427
spec 856 0 1205
subst 255 8 1 1205 1205
mp 855 5429 5430
mp 207 5428 5431
mp 120 1205 5432
intro 5433
mp 5379 5425 5434
intro 5435
dne 5436
intro 5437
intro 5438
gen 5439
gen 5440
mp 861 5378 5441
intro 5442
= 0 1051
refl 54
law 5445
subst 5444 54 8 1205 5446
subst 616 54 1 4022 5447
mp 340 1205 5448
intro 5449
gen 5450
mp 854 1205 5451
intro 5452
dne 5453
intro 5454
gen 5455
mp 857 5443 5456
intro 5457
= 4747 20
imp 5459 95
all 5460
imp 5461 95
= 129 164
imp 5463 95
all 5464
imp 5465 95
= 144 162
imp 5467 95
all 5468
imp 5469 95
= 163 8
imp 5471 95
all 5472
imp 5473 95
= 144 8
imp 5475 95
all 5476
imp 5477 95
imp 5474 5478
imp 5470 5479
= 4975 20
imp 5481 95
all 5482
imp 5483 95
= 4975 8
imp 5485 95
all 5486
imp 5487 95
imp 124 5488
imp 5484 5489
all 5490
spec 141 20 1205
spec 5491 76 5492
spec 5480 8 5493
= 144 473
imp 5495 95
all 5496
imp 5497 95
imp 270 5498
spec 846 20 1205
spec 5499 0 5500
imp 4304 270
imp 118 5502
spec 226 1 1205
spec 5503 0 5504
spec 118 0 1205
mp 118 5505 5506
subst 207 1 0 1205 2778
mp 207 1205 5508
intro 5509
mp 4304 5507 5510
mp 270 5501 5511
mp 5466 5494 5512
= 164 0
imp 5514 5474
spec 126 76 1205
spec 5515 8 5516
mp 432 5517 1205
mp 5462 5513 5518
intro 5519
* 20 1
mul0 20
law 5522
= 164 322
refl 76
law 5525
subst 5524 0 1 1205 5526
subst 5514 5521 1 5523 5527
= 0 164
subst 5529 76 8 1205 5526
subst 616 76 1 5528 5530
mp 340 1205 5531
intro 5532
mp 208 5520 5533
mp 133 1205 5534
intro 5535
gen 5536
mp 434 1205 5537
intro 5538
dne 5539
intro 5540
intro 5541
gen 5542
gen 5543
mp 851 5458 5544
intro 5545
+ 1055 0
= 5547 75
imp 5548 95
all 5549
imp 5550 95
= 28 1055
imp 5552 95
all 5553
imp 5554 95
= 129 3548
imp 5556 95
all 5557
imp 5558 95
+ 3548 0
= 5560 8
imp 5561 95
all 5562
imp 5563 95
imp 5564 137
imp 5559 5565
= 144 20
imp 5567 95
all 5568
imp 5569 95
imp 124 5478
imp 5570 5571
all 5572
spec 141 8 1205
spec 5573 2173 5574
spec 5566 65 5575
= 8 2173
imp 616 137
spec 126 8 1205
spec 5578 2173 5579
= 0 1055
spec 59 8 1205
refl 2173
law 5583
subst 5581 2173 8 5582 5584
mp 5577 5580 5585
mp 5555 5576 5586
= 28 20
imp 5588 95
all 5589
imp 5590 95
= 129 128
imp 5592 95
all 5593
imp 5594 95
= 5560 164
imp 5596 95
all 5597
imp 5598 95
imp 270 5599
imp 5595 5600
= 144 143
imp 5602 95
all 5603
imp 5604 95
= 163 473
imp 5606 95
all 5607
imp 5608 95
imp 124 5609
imp 5605 5610
all 5611
= 4975 128
imp 5613 95
all 5614
imp 5615 95
+ 1333 0
= 5617 164
imp 5618 95
all 5619
imp 5620 95
imp 124 5621
imp 5616 5622
all 5623
all 5624
spec 173 8 1205
spec 5625 8 5626
spec 5612 57 5627
spec 5601 0 5628
spec 113 8 1205
mp 5591 5629 5630
mp 270 5631 1205
mp 5551 5587 5632
intro 5633
gen 5634
gen 5635
mp 847 5546 5636
intro 5637
mp 374 4463 1205
mp 255 5639 1205
intro 5640
intro 5641
gen 5642
intro 5643
gen 5644
gen 5645
mp 840 5638 5646
intro 5647
= 76 439
imp 5649 95
all 5650
imp 5651 95
= 442 8
imp 5653 95
all 5654
imp 5655 95
imp 5656 435
imp 5652 5657
spec 705 128 5341
spec 5658 20 5659
mp 378 5660 1205
mp 500 5661 1205
mp 374 4463 5662
mp 255 5663 1205
intro 5664
intro 5665
gen 5666
intro 5667
intro 5668
gen 5669
gen 5670
gen 5671
mp 837 5648 5672
intro 5673
imp 759 255
imp 255 759
imp 5676 95
imp 5675 5677
imp 5228 374
imp 374 5228
imp 5680 95
imp 5679 5681
imp 5682 95
imp 4470 5683
imp 1219 378
imp 378 1219
imp 5686 95
imp 5685 5687
imp 5688 95
imp 805 5689
all 5690
spec 817 8 1205
spec 5691 20 5692
spec 5684 0 5693
mp 821 5694 1205
mp 5675 1205 1205
intro 5696
intro 5697
mp 5678 5695 5698
intro 5699
dne 5700
= 322 4862
spec 72 20 1205
spec 5702 8 5703
subst 435 75 890 5704 1205
mp 759 5701 5705
intro 5706
mp 822 1205 5707
= 0 542
refl 75
law 5710
subst 5709 75 890 5704 5711
= 76 164
imp 5713 95
all 5714
imp 5715 95
imp 880 5716
spec 801 0 1205
spec 800 8 5718
spec 5717 20 5719
mp 255 5720 1205
subst 435 890 75 5712 5721
intro 5722
mp 823 5708 5723
intro 5724
intro 5725
gen 5726
gen 5727
gen 5728
mp 830 5674 5729
intro 5730
spec 59 20 1205
= 65 164
imp 5733 95
all 5734
imp 5735 95
imp 374 782
imp 255 5737
all 5738
imp 5739 95
imp 778 5740
imp 5741 95
imp 5742 95
imp 103 5743
imp 5744 95
= 61 128
imp 5746 95
all 5747
imp 5748 95
imp 378 782
imp 374 5750
all 5751
imp 5752 95
imp 5749 5753
imp 5754 95
imp 5755 95
imp 778 5756
imp 5757 95
= 65 4276
imp 5759 95
all 5760
imp 5761 95
imp 1004 5762
imp 1219 5763
imp 5758 5764
= 61 143
imp 5766 95
all 5767
imp 5768 95
imp 513 782
imp 378 5770
all 5771
imp 5772 95
imp 5769 5773
imp 5774 95
imp 5775 95
imp 5749 5776
imp 5777 95
imp 754 2198
imp 759 5779
imp 5778 5780
all 5781
imp 735 378
imp 513 5783
all 5784
imp 5785 95
imp 726 5786
imp 5787 95
imp 5788 95
imp 730 5789
imp 5790 95
imp 749 759
imp 754 5792
imp 5791 5793
all 5794
all 5795
spec 766 0 1205
spec 765 8 5797
spec 5796 57 5798
spec 5782 20 5799
spec 5765 0 5800
spec 793 0 1205
spec 792 8 5802
mp 805 5803 1205
mp 5745 5801 5804
= 1706 76
spec 5734 20 1205
spec 5702 0 5703
subst 5529 76 1706 5808 5526
mp 5806 5807 5809
intro 5810
mp 5736 5805 5811
mp 809 5812 1205
subst 435 1055 20 5732 5813
intro 5814
mp 810 1205 5815
= 76 473
imp 5817 95
all 5818
imp 5819 95
imp 876 5820
spec 800 20 5718
spec 5821 8 5822
mp 374 5823 1205
intro 5824
mp 811 5816 5825
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
mp 818 5731 5831
intro 5832
= 475 542
imp 5834 95
all 5835
imp 5836 95
* 128 70
= 5838 75
spec 5835 70 1205
* 143 890
= 5841 0
* 322 8
* 473 20
= 5844 1706
refl 5843
law 5846
subst 5845 322 20 1205 5847
= 0 5844
spec 1966 0 1967
spec 1948 8 5850
subst 5849 5843 5838 5851 5847
subst 5842 5843 75 5848 5852
mp 5839 5840 5853
intro 5854
mp 5837 1205 5855
intro 5856
gen 5857
mp 403 1205 5858
intro 5859
dne 5860
intro 5861
gen 5862
gen 5863
gen 5864
mp 802 5833 5865
intro 5866
spec 103 8 1205
mp 778 1205 5868
mp 103 1205 5373
spec 769 0 1205
spec 768 57 5871
mp 771 5872 5640
intro 5873
intro 5874
gen 5875
mp 785 5870 5876
intro 5877
mp 788 5869 5878
intro 5879
intro 5880
gen 5881
gen 5882
mp 794 5867 5883
intro 5884
spec 98 8 1205
subst 412 8 0 1205 5886
intro 5887
gen 5888
gen 5889
mp 770 5885 5890
intro 5891
* 143 1099
= 65 5893
imp 5894 95
all 5895
imp 5896 95
= 65 1315
imp 5898 95
all 5899
imp 5900 95
imp 5901 255
imp 5897 5902
all 5903
imp 5904 95
imp 5224 5905
imp 5906 95
imp 5907 95
imp 5220 5908
imp 5909 95
imp 5910 95
all 5911
* 439 1087
= 65 5913
imp 5914 95
all 5915
imp 5916 95
imp 5917 379
all 5918
imp 5919 95
imp 255 5920
imp 5921 95
imp 5922 95
imp 5897 5923
imp 5924 95
imp 5925 95
all 5926
imp 5927 95
spec 701 892 1205
spec 5928 897 5929
= 76 1942
imp 5931 95
all 5932
imp 5933 95
= 322 1312
imp 5935 95
all 5936
imp 5937 95
= 322 1986
imp 5939 95
all 5940
imp 5941 95
mp 5907 1205 1205
intro 5943
intro 5944
mp 5909 1205 5945
intro 5946
dne 5947
mp 5904 1205 1205
intro 5949
intro 5950
mp 5906 5948 5951
intro 5952
dne 5953
spec 5903 20 5954
= 745 745
spec 5940 439 1205
refl 745
law 5958
mp 5956 5957 5959
intro 5960
mp 5942 5955 5961
= 750 750
spec 5936 143 1205
refl 750
law 5965
mp 5963 5964 5966
intro 5967
mp 5938 5962 5968
= 322 1628
imp 5970 95
all 5971
imp 5972 95
= 76 1628
imp 5974 95
all 5975
imp 5976 95
imp 412 5350
imp 500 5978
= 442 20
imp 5980 95
all 5981
imp 5982 95
imp 435 5656
imp 5983 5984
all 5985
spec 706 20 1205
spec 5986 8 5987
spec 5979 1942 5988
= 322 1315
imp 5990 95
all 5991
imp 5992 95
= 322 5893
imp 5994 95
all 5995
imp 5996 95
* 439 1099
= 65 5998
imp 5999 95
all 6000
imp 6001 95
imp 6002 374
imp 5917 6003
= 76 1315
imp 6005 95
all 6006
imp 6007 95
all 6004
imp 6009 95
imp 6008 6010
= 76 5893
imp 6012 95
all 6013
imp 6014 95
imp 6011 95
imp 6016 95
imp 6015 6017
mp 6016 1205 1205
intro 6019
intro 6020
mp 6018 1205 6021
intro 6022
dne 6023
mp 6009 1205 1205
intro 6025
intro 6026
mp 6011 6024 6027
intro 6028
dne 6029
spec 6004 20 6030
mp 5997 6031 1205
mp 5993 6032 1205
mp 404 5989 6033
= 65 1692
imp 6035 95
all 6036
imp 6037 95
spec 4362 143 4366
mp 5244 1205 1205
intro 6040
intro 6041
mp 5246 1205 6042
intro 6043
dne 6044
mp 5241 1205 1205
intro 6046
intro 6047
mp 5243 6045 6048
intro 6049
dne 6050
spec 5240 0 6051
= 1946 5893
imp 6053 95
all 6054
imp 6055 95
spec 4289 731 4301
mp 4281 6057 1205
= 0 473
refl 322
law 6060
subst 6059 322 8 1205 6061
mp 6015 1205 1205
intro 6063
intro 6064
mp 6018 1205 6065
intro 6066
dne 6067
subst 5917 8 322 6062 6068
mp 6056 6058 6069
mp 1107 6052 6070
= 1946 1315
imp 6072 95
all 6073
imp 6074 95
spec 4289 439 4301
mp 4281 6076 1205
mp 6008 1205 1205
intro 6078
intro 6079
mp 6011 6024 6080
intro 6081
dne 6082
subst 6002 8 322 6062 6083
mp 6075 6077 6084
mp 735 6071 6085
mp 513 6039 6086
subst 6038 322 8 1205 6087
mp 5977 6034 6088
mp 5973 1205 6089
intro 6090
gen 6091
mp 411 5969 6092
intro 6093
dne 6094
mp 5934 1205 6095
intro 6096
gen 6097
mp 5912 5930 6098
intro 6099
dne 6100
mp 759 1205 6101
intro 6102
= 0 755
= 4862 1
subst 6105 1 8 5405 5135
subst 6104 890 1 6106 4860
spec 108 0 1205
subst 435 1 890 6107 6108
mp 759 1205 6109
intro 6110
mp 5379 6103 6111
intro 6112
dne 6113
intro 6114
intro 6115
intro 6116
gen 6117
gen 6118
gen 6119
gen 6120
gen 6121
mp 767 5892 6122
intro 6123
spec 402 0 1205
= 143 209
imp 6126 95
all 6127
spec 214 128 1205
mp 4281 6129 1205
= 164 20
* 164 209
= 6132 236
* 162 209
* 128 209
= 6134 6135
= 162 128
imp 6136 6137
* 970 209
= 6139 237
imp 6140 971
all 6141
spec 245 164 1205
spec 6142 20 6143
spec 6138 0 6144
* 162 0
= 6146 322
* 162 439
= 6148 0
* 600 8
* 968 20
= 6151 0
subst 6152 162 750 1583 1205
* 8 1942
= 0 6151
* 1942 8
* 1628 20
= 6157 0
* 128 892
* 143 745
= 6160 0
* 897 143
* 750 0
* 20 475
= 6163 6164
spec 1717 128 1718
spec 6165 143 6166
* 164 143
= 6148 1335
spec 1956 8 1957
refl 6168
law 6171
subst 6169 164 897 6170 6172
= 0 6148
* 143 76
= 6146 6175
spec 1966 8 1967
spec 6176 143 6177
subst 6174 6168 6159 6178 6172
subst 6161 6168 6162 6173 6179
subst 6161 6162 6154 6167 6180
* 128 473
* 143 1333
= 6183 475
refl 6182
law 6185
subst 6184 473 892 1338 6186
spec 2047 8 2048
subst 6158 6182 6159 6187 6188
subst 6158 6159 6154 6181 6189
= 6151 1706
refl 6150
law 6192
subst 6191 600 1942 2053 6193
subst 6152 6156 6154 6190 6194
subst 6155 6150 6154 6195 6193
subst 6149 6162 6154 6167 6173
subst 6149 6154 6150 6196 6197
subst 6149 6150 750 6153 6198
subst 6147 143 209 1205 6199
mp 6133 6145 6200
mp 6131 1205 6201
intro 6202
gen 6203
mp 6128 6130 6204
intro 6205
dne 6206
mp 432 6125 6207
intro 6208
mp 404 1205 6209
intro 6210
gen 6211
mp 711 1205 6212
intro 6213
dne 6214
intro 6215
intro 6216
gen 6217
gen 6218
gen 6219
mp 722 6124 6220
intro 6221
= 1963 162
imp 6223 95
all 6224
imp 6225 95
spec 6224 0 1205
= 6150 0
* 128 76
* 143 164
= 6230 475
refl 6229
law 6232
subst 6231 76 8 1205 6233
* 0 755
= 0 6230
= 6230 0
* 128 1706
* 143 897
= 6239 0
* 0 542
= 2231 65
refl 6241
law 6243
subst 6242 542 755 1958 6244
* 4862 20
* 892 0
* 8 475
= 6247 6248
spec 91 128 1699
spec 6249 20 6250
* 322 20
* 473 128
= 6253 4862
spec 1956 0 1957
refl 6252
law 6256
subst 6254 322 4862 6255 6257
= 0 6253
spec 1948 20 5850
subst 6259 6252 6238 6260 6257
subst 6240 6252 6246 6258 6261
subst 6240 6246 6241 6251 6262
subst 6240 6241 6235 6245 6263
subst 6231 76 1706 5808 6233
subst 6237 6238 6235 6264 6265
subst 6236 6229 6235 6266 6233
= 6156 0
* 20 4862
= 6159 0
* 1706 128
* 897 0
* 8 322
= 6272 6273
spec 91 20 1699
spec 6274 128 6275
* 76 128
= 6168 1730
refl 6277
law 6279
subst 6278 76 1706 5808 6280
= 0 6168
spec 1949 0 1950
spec 1716 128 6283
subst 6282 6277 6269 6284 6280
subst 6270 6277 6271 6281 6285
subst 6270 6271 6235 6276 6286
* 20 322
= 6182 322
refl 6288
law 6290
subst 6289 322 4862 6255 6291
spec 1945 0 1951
subst 6268 6288 6269 6292 6293
subst 6268 6269 6235 6287 6294
= 6150 70
refl 708
law 6297
subst 6296 542 755 1958 6298
subst 6228 5184 6235 6295 6299
subst 6228 6235 6229 6267 6300
subst 6228 6229 164 6234 6301
mp 709 6227 6302
intro 6303
mp 6226 1205 6304
intro 6305
gen 6306
mp 434 1205 6307
intro 6308
dne 6309
intro 6310
gen 6311
gen 6312
gen 6313
mp 716 6222 6314
intro 6315
= 475 20
imp 6317 95
all 6318
imp 6319 95
= 442 128
imp 6321 95
all 6322
imp 6323 95
= 1947 20
spec 6322 65 1205
* 439 75
= 6327 0
* 1333 8
= 6329 0
= 6329 70
refl 1946
law 6332
subst 6331 473 128 1205 6333
subst 6330 322 20 1205 6334
= 0 6329
spec 1805 0 1806
subst 6336 1946 1947 6337 6333
subst 6328 1946 20 6335 6338
mp 6325 6326 6339
intro 6340
mp 6324 1205 6341
intro 6342
gen 6343
mp 403 1205 6344
intro 6345
dne 6346
mp 6320 1205 6347
intro 6348
gen 6349
mp 403 1205 6350
intro 6351
dne 6352
intro 6353
intro 6354
gen 6355
gen 6356
gen 6357
mp 707 6316 6358
intro 6359
imp 513 379
all 6361
imp 6362 95
imp 255 6363
imp 6364 95
imp 6365 95
imp 378 6366
imp 6367 95
imp 6368 95
all 6369
imp 6370 95
imp 5595 6371
= 28 143
imp 6373 95
all 6374
imp 6375 95
imp 6376 696
all 6377
spec 699 8 1205
spec 6378 8 6379
spec 6372 0 6380
mp 5591 6381 5630
gen 6382
gen 6383
mp 702 6360 6384
intro 6385
= 28 278
imp 6387 95
all 6388
imp 6389 95
imp 6390 696
all 6391
all 6392
imp 699 6393
all 6394
imp 3156 696
all 6396
all 6397
ind 699
imp 374 256
all 6400
imp 6401 95
imp 98 6402
imp 6403 95
imp 6404 95
imp 255 6405
imp 6406 95
spec 694 0 1205
= 76 20
imp 6409 95
all 6410
imp 6411 95
imp 374 374
imp 255 6413
all 6414
imp 6415 95
imp 6412 6416
imp 6417 95
imp 6418 95
imp 435 6419
imp 6420 95
spec 250 8 1205
mp 3156 6422 1205
subst 341 8 1 6423 5404
spec 264 0 1205
subst 6421 1 8 6424 6425
mp 6407 6408 6426
intro 6427
intro 6428
gen 6429
gen 6430
mp 6398 6399 6431
imp 315 5402
= 323 20
imp 6434 95
all 6435
imp 6436 95
imp 6437 95
imp 300 6438
imp 6439 95
imp 321 6440
imp 6441 95
imp 6433 6442
imp 6443 95
imp 6444 95
all 6445
spec 366 0 1205
spec 365 8 6447
imp 683 95
all 6449
imp 6450 95
imp 530 95
all 6452
= 11 143
imp 6454 95
all 6455
imp 6456 95
= 28 439
imp 6458 95
all 6459
imp 6460 95
imp 6461 696
= 28 731
imp 6463 95
all 6464
imp 6465 95
imp 6466 696
all 6467
spec 6468 0 1205
spec 6462 20 6469
= 10 573
imp 6471 95
all 6472
imp 6473 95
spec 369 0 1205
spec 368 128 6475
= 129 573
imp 6477 95
all 6478
imp 6479 95
imp 5478 202
imp 663 6481
= 595 20
imp 6483 95
all 6484
imp 6485 95
= 595 8
imp 6487 95
all 6488
imp 6489 95
imp 124 6490
imp 6486 6491
all 6492
spec 141 209 1205
spec 6493 20 6494
spec 6482 278 6495
mp 6441 1205 1205
intro 6497
intro 6498
mp 6443 1205 6499
intro 6500
dne 6501
= 1 20
imp 6503 95
= 5 128
imp 6505 95
all 6506
imp 6507 95
spec 5503 20 5504
spec 118 20 1205
mp 6508 6509 6510
subst 207 1 20 1205 2778
mp 315 1205 6512
intro 6513
mp 6504 6511 6514
mp 321 6502 6515
mp 300 1205 1205
intro 6517
intro 6518
mp 6439 6516 6519
intro 6520
dne 6521
mp 300 6496 6522
mp 6480 6523 1205
mp 6474 6476 6524
mp 6457 6470 6525
imp 735 514
all 6527
imp 6528 95
imp 378 6529
imp 6530 95
imp 6531 95
imp 513 6532
imp 6533 95
imp 6534 95
all 6535
imp 6536 95
spec 6535 0 1205
= 20 128
imp 4282 6539
= 941 143
imp 6541 95
all 6542
imp 6543 95
imp 6544 95
imp 599 6545
imp 6546 95
imp 1141 6547
imp 6548 95
imp 6540 6549
imp 6550 95
imp 735 255
imp 378 6552
all 6553
imp 6554 95
imp 513 6555
imp 6556 95
imp 6557 95
imp 374 6558
imp 6559 95
imp 6560 6534
imp 6551 6561
= 8 143
imp 4290 6563
= 185 731
imp 6565 95
all 6566
imp 6567 95
+ 939 20
= 6569 439
imp 6570 95
all 6571
imp 6572 95
imp 6573 95
imp 6568 6574
imp 6575 95
imp 1137 6576
imp 6577 95
imp 6564 6578
imp 6579 95
imp 1107 255
imp 374 6581
all 6582
imp 6583 95
imp 735 6584
imp 6585 95
imp 6586 95
imp 255 6587
imp 6588 95
imp 1107 6552
all 6590
imp 6591 95
imp 513 6592
imp 6593 95
imp 6594 95
imp 735 6595
imp 6596 95
imp 6589 6597
imp 6580 6598
all 6599
= 731 1
imp 6601 654
= 185 1099
imp 6603 95
all 6604
imp 6605 95
+ 1298 20
= 6607 128
imp 6608 95
all 6609
imp 6610 95
imp 6611 95
imp 6606 6612
imp 6613 95
imp 1385 6614
imp 6615 95
imp 6602 6616
imp 6617 95
imp 1091 255
imp 374 6619
all 6620
imp 6621 95
imp 1107 6622
imp 6623 95
imp 6624 95
imp 255 6625
imp 6626 95
imp 1091 388
all 6628
imp 6629 95
imp 374 6630
imp 6631 95
imp 6632 95
imp 1107 6633
imp 6634 95
imp 6627 6635
imp 6618 6636
all 6637
all 6638
spec 688 128 1205
spec 6639 20 6640
spec 6600 8 6641
spec 6562 0 6642
mp 675 6643 1205
mp 530 6644 1205
mp 683 6538 6645
intro 6646
mp 6537 1205 6647
intro 6648
gen 6649
mp 6453 6526 6650
intro 6651
dne 6652
mp 6451 1205 6653
intro 6654
gen 6655
mp 6446 6448 6656
intro 6657
dne 6658
mp 696 1205 6659
intro 6660
subst 6421 1 8 5405 6425
mp 6407 6408 6662
intro 6663
mp 696 1205 6664
intro 6665
mp 5379 6661 6666
intro 6667
dne 6668
intro 6669
gen 6670
gen 6671
intro 6672
gen 6673
mp 6395 6432 6674
mp 700 6386 6675
intro 6676
imp 513 6552
all 6678
imp 6679 95
imp 513 6680
imp 6681 95
imp 6682 95
imp 378 6683
imp 6684 95
imp 6685 6534
imp 735 379
all 6687
imp 6688 95
imp 255 6689
imp 6690 95
imp 6691 95
imp 513 6692
imp 6693 95
imp 374 6552
all 6695
imp 6696 95
imp 513 6697
imp 6698 95
imp 6699 95
imp 255 6700
imp 6701 95
imp 6694 6702
all 6703
spec 399 20 1205
spec 6704 128 6705
spec 6686 0 6706
+ 143 442
= 451 6708
imp 6709 95
all 6710
imp 6711 95
imp 6712 95
all 6713
imp 6714 95
+ 143 1386
+ 439 939
= 6716 6717
imp 6718 95
all 6719
imp 6720 95
imp 6721 95
all 6722
imp 6723 95
imp 6560 6685
imp 6724 6725
+ 439 1492
+ 128 1298
= 6727 6728
imp 6729 95
all 6730
imp 6731 95
imp 6732 95
all 6733
imp 6734 95
imp 513 6581
all 6736
imp 6737 95
imp 735 6738
imp 6739 95
imp 6740 95
imp 378 6741
imp 6742 95
imp 6743 6589
imp 6735 6744
all 6745
* 1087 8
+ 143 6747
+ 128 1470
= 6748 6749
imp 6750 95
all 6751
imp 6752 95
imp 6753 95
all 6754
imp 6755 95
imp 378 6619
all 6757
imp 6758 95
imp 1107 6759
imp 6760 95
imp 6761 95
imp 374 6762
imp 6763 95
imp 6764 6627
imp 6756 6765
all 6766
all 6767
spec 535 128 1205
spec 6768 8 6769
spec 6746 20 6770
spec 6726 0 6771
imp 4282 316
+ 442 8
= 6774 143
imp 6775 95
all 6776
imp 6777 95
imp 6778 95
imp 609 6779
imp 6780 95
imp 1141 6781
imp 6782 95
imp 6773 6783
imp 6784 95
+ 20 1386
= 6786 6717
imp 6787 95
all 6788
imp 6789 95
imp 6790 95
all 6791
imp 6792 95
imp 6785 6793
imp 340 4309
= 351 439
imp 6796 95
all 6797
imp 6798 95
imp 6799 95
imp 350 6800
imp 6801 95
imp 346 6802
imp 6803 95
imp 6795 6804
imp 6805 95
+ 731 322
= 423 6807
imp 6808 95
all 6809
imp 6810 95
imp 6811 95
all 6812
imp 6813 95
imp 6806 6814
all 6815
spec 651 20 1205
spec 6816 128 6817
spec 6794 8 6818
mp 675 6819 1205
mp 6715 6772 6820
mp 530 6821 1205
mp 522 6707 6822
intro 6823
intro 6824
gen 6825
gen 6826
gen 6827
gen 6828
mp 689 6677 6829
intro 6830
imp 315 207
= 4747 143
imp 6833 95
imp 541 6834
imp 6835 95
imp 6836 95
all 6837
imp 6838 95
imp 321 6839
imp 6840 95
imp 6832 6841
imp 6842 95
imp 6843 95
all 6844
= 301 439
imp 6846 95
imp 300 6847
imp 6848 95
imp 6849 95
all 6850
imp 6851 95
imp 346 6852
imp 6853 95
imp 560 6854
imp 6855 95
imp 6856 95
all 6857
imp 6858 95
spec 568 20 1205
spec 6859 8 6860
+ 439 475
= 474 6862
imp 6863 95
all 6864
imp 6865 95
imp 6866 95
all 6867
imp 6868 95
spec 6867 0 1205
+ 8 76
+ 128 5521
= 6871 6872
spec 643 1 1205
= 423 0
+ 164 20
= 6876 0
* 128 1
+ 143 6878
= 0 6879
= 6879 0
+ 128 1
add0 128
law 6883
= 6879 144
refl 6872
law 6886
subst 6885 5521 1 5523 6887
subst 6881 6882 128 6884 6888
subst 6880 6872 128 6889 6887
= 8 128
imp 315 6891
= 185 128
imp 6893 95
all 6894
imp 6895 95
+ 322 20
= 6897 143
imp 6898 95
all 6899
imp 6900 95
imp 6901 95
imp 6896 6902
imp 6903 95
imp 321 6904
imp 6905 95
imp 6892 6906
imp 6907 95
imp 653 340
= 163 439
imp 6910 95
imp 609 6911
imp 6912 95
imp 6913 95
all 6914
imp 6915 95
imp 659 6916
imp 6917 95
imp 6909 6918
imp 6919 95
imp 653 4309
+ 475 8
= 6922 439
imp 6923 95
all 6924
imp 6925 95
imp 6926 95
imp 541 6927
imp 6928 95
imp 659 6929
imp 6930 95
imp 6921 6931
imp 6932 95
imp 6933 6833
imp 6920 6934
imp 4282 340
= 10 731
imp 6937 95
all 6938
imp 6939 95
= 5617 731
imp 6941 95
imp 6940 6942
imp 6943 95
imp 6944 95
all 6945
imp 6946 95
imp 1141 6947
imp 6948 95
imp 6936 6949
imp 6950 95
= 0 439
imp 4282 6952
= 6774 731
imp 6954 95
all 6955
imp 6956 95
imp 6957 95
imp 609 6958
imp 6959 95
imp 1141 6960
imp 6961 95
imp 6953 6962
imp 6963 95
imp 6964 611
imp 6951 6965
all 6966
= 543 1099
imp 6968 95
imp 541 6969
imp 6970 95
imp 6971 95
all 6972
imp 6973 95
imp 321 6974
imp 6975 95
imp 537 6976
imp 6977 95
= 0 731
imp 315 6979
= 323 1099
imp 6981 95
all 6982
imp 6983 95
imp 6984 95
imp 300 6985
imp 6986 95
imp 321 6987
imp 6988 95
imp 6980 6989
imp 6990 95
= 301 731
imp 6991 6992
imp 6978 6993
all 6994
all 6995
spec 639 128 1205
spec 6996 20 6997
spec 6967 0 6998
spec 6935 8 6999
mp 6843 7000 1205
mp 6908 7001 1205
subst 6877 128 6872 6890 7002
+ 1706 8
= 0 6876
= 6876 45
refl 351
law 7007
subst 7006 76 1706 5808 7008
subst 7005 351 7004 7009 7008
+ 8 1706
= 28 45
spec 18 8 1205
spec 7012 1706 7013
= 423 28
refl 6871
law 7016
subst 7015 76 1706 5808 7017
subst 6875 7011 7004 7014 7018
subst 6875 7004 351 7010 7019
subst 6875 351 6872 7003 7020
mp 6873 6874 7021
intro 7022
mp 645 6870 7023
intro 7024
mp 6869 1205 7025
intro 7026
gen 7027
mp 6845 6861 7028
intro 7029
dne 7030
intro 7031
gen 7032
gen 7033
gen 7034
mp 652 6831 7035
intro 7036
imp 653 315
+ 600 0
= 7039 439
imp 7040 95
imp 609 7041
imp 7042 95
imp 7043 95
all 7044
imp 7045 95
imp 659 7046
imp 7047 95
imp 7038 7048
imp 7049 95
imp 6933 547
imp 7050 7051
imp 659 7052
imp 6964 614
imp 6951 7054
imp 1141 7055
all 7056
imp 6992 95
imp 300 7058
imp 7059 95
imp 6991 7060
imp 6978 7061
imp 321 7062
all 7063
all 7064
spec 633 128 1205
spec 7065 20 7066
spec 7057 8 7067
spec 7053 0 7068
mp 321 7069 6515
mp 554 7070 1205
mp 334 7071 1205
mp 302 1205 1205
intro 7073
intro 7074
mp 304 7072 7075
intro 7076
dne 7077
mp 302 1205 7078
intro 7079
+ 542 8
= 7081 0
mp 317 1205 1205
intro 7083
intro 7084
mp 333 1205 7085
intro 7086
dne 7087
mp 315 7088 1205
= 7081 16
= 542 0
= 542 1706
subst 7092 20 1 1205 5711
subst 7091 1051 1 3905 7093
refl 301
law 7095
subst 7090 75 1 7094 7096
subst 7082 5 0 5133 7097
subst 7082 0 128 7089 7098
mp 302 1205 7099
intro 7100
mp 717 7080 7101
intro 7102
dne 7103
intro 7104
intro 7105
gen 7106
gen 7107
gen 7108
gen 7109
mp 640 7037 7110
intro 7111
mp 551 1205 1205
intro 7113
intro 7114
mp 553 1205 7115
intro 7116
dne 7117
mp 321 7118 1205
= 7081 143
imp 7120 95
imp 663 7121
imp 7122 95
= 664 439
imp 7124 95
all 7125
imp 7126 95
imp 7127 95
imp 663 7128
imp 7129 95
imp 599 7125
imp 7131 95
+ 968 0
= 7133 731
imp 7134 95
imp 6940 7135
imp 7136 95
imp 654 95
imp 3991 7138
= 185 439
imp 7140 95
all 7141
imp 7142 95
+ 600 8
= 7144 439
imp 7145 95
imp 7143 7146
imp 7147 95
= 595 731
imp 7149 95
all 7150
imp 7151 95
+ 968 20
= 7153 731
imp 7154 95
imp 7152 7155
imp 7156 95
+ 440 0
= 7158 731
imp 7159 95
imp 6940 7160
imp 7161 95
= 143 8
imp 7163 617
imp 7164 95
imp 7162 7165
imp 7157 7166
= 574 1099
imp 7168 95
all 7169
imp 7170 95
+ 1146 128
= 7172 1099
imp 7173 95
imp 7171 7174
imp 7175 95
= 10 1099
imp 7177 95
all 7178
imp 7179 95
+ 1386 0
= 7181 1099
imp 7182 95
imp 7180 7183
imp 7184 95
= 439 8
imp 3991 95
imp 7186 7187
imp 7188 95
imp 7185 7189
imp 7176 7190
all 7191
= 595 1087
imp 7193 95
all 7194
imp 7195 95
+ 1168 20
= 7197 1087
imp 7198 95
imp 7196 7199
imp 7200 95
= 10 1087
imp 7202 95
all 7203
imp 7204 95
+ 1492 0
= 7206 1087
imp 7207 95
imp 7205 7208
imp 7209 95
= 731 8
imp 7211 617
imp 7212 95
imp 7210 7213
imp 7201 7214
all 7215
all 7216
= 595 1074
imp 7218 95
all 7219
imp 7220 95
* 1087 128
+ 7222 20
= 7223 1074
imp 7224 95
imp 7221 7225
imp 7226 95
= 10 1074
imp 7228 95
all 7229
imp 7230 95
+ 6747 0
= 7232 1074
imp 7233 95
imp 7231 7234
imp 7235 95
imp 7236 619
imp 7227 7237
all 7238
all 7239
all 7240
= 601 1082
imp 7242 95
imp 599 7243
imp 7244 95
= 610 1082
imp 7246 95
imp 609 7247
imp 7248 95
imp 7249 619
imp 7245 7250
all 7251
all 7252
all 7253
all 7254
spec 626 439 1205
spec 7255 143 7256
spec 7241 128 7257
spec 7217 8 7258
spec 7192 0 7259
spec 7167 20 7260
mp 7148 7261 1205
mp 7132 7262 1205
mp 654 1205 1205
intro 7264
intro 7265
mp 7139 7263 7266
intro 7267
dne 7268
subst 7137 8 20 7269 1205
intro 7270
mp 599 1205 1205
mp 7124 7272 1205
intro 7273
mp 7132 7271 7274
mp 605 1205 7275
intro 7276
gen 7277
mp 7126 1205 7278
intro 7279
dne 7280
intro 7281
mp 7127 1205 1205
intro 7283
intro 7284
mp 7129 1205 7285
intro 7286
dne 7287
mp 7127 7282 7288
intro 7289
mp 663 1205 1205
intro 7291
intro 7292
mp 7129 1205 7293
intro 7294
dne 7295
mp 663 7290 7296
intro 7297
imp 653 6563
imp 659 7130
imp 7300 95
imp 7299 7301
mp 7300 1205 1205
intro 7303
intro 7304
mp 7302 1205 7305
intro 7306
dne 7307
mp 659 7308 1205
mp 7130 7298 7309
intro 7310
mp 544 1205 1205
intro 7312
intro 7313
mp 546 1205 7314
intro 7315
dne 7316
mp 544 7311 7317
intro 7318
mp 541 1205 1205
intro 7320
intro 7321
mp 546 1205 7322
intro 7323
dne 7324
mp 541 7319 7325
intro 7326
mp 547 7327 1205
mp 7123 1205 7328
intro 7329
gen 7330
mp 549 7119 7331
intro 7332
dne 7333
intro 7334
intro 7335
intro 7336
gen 7337
gen 7338
gen 7339
gen 7340
mp 634 7112 7341
intro 7342
= 439 209
imp 7344 95
all 7345
spec 271 143 1205
= 266 278
imp 7348 95
all 7349
imp 7350 95
= 266 573
imp 7352 95
all 7353
imp 7354 95
= 574 8
imp 7356 95
all 7357
imp 7358 95
imp 7359 270
imp 7355 7360
spec 3489 184 3490
spec 7361 143 7362
imp 118 276
spec 191 1 1205
spec 7364 20 7365
mp 6508 7366 6510
mp 7351 7363 7367
intro 7272
intro 7369
mp 604 1205 7370
intro 7371
dne 7372
mp 599 7368 7373
mp 1141 7347 7374
= 143 20
imp 615 95
imp 7376 7377
imp 7378 95
= 574 9
imp 7380 95
all 7381
imp 7382 95
* 209 143
+ 7384 128
= 7385 731
imp 7386 95
imp 7383 7387
imp 7388 95
* 209 20
+ 7390 8
= 7391 731
imp 7392 95
imp 189 7393
imp 7394 95
= 129 439
imp 7396 95
all 7397
imp 7398 95
= 5073 8
imp 7400 95
all 7401
imp 7402 95
= 11 731
imp 7404 95
all 7405
imp 7406 95
= 439 0
imp 7407 7408
imp 7403 7409
spec 230 143 1205
spec 7410 20 7411
= 595 184
imp 7413 95
all 7414
imp 7415 95
* 9 128
+ 7417 20
= 7418 1099
+ 64 143
= 7420 1099
imp 7421 6457
imp 7419 7422
imp 7416 7423
= 574 278
imp 7425 95
all 7426
imp 7427 95
* 184 8
+ 7429 128
= 7430 1087
* 184 0
+ 7432 439
= 7433 1087
imp 7434 220
imp 7431 7435
imp 7428 7436
all 7437
+ 575 0
= 7439 573
imp 7440 95
all 7441
imp 7442 95
* 278 8
+ 7444 143
= 7445 1074
+ 283 20
= 7447 1074
imp 7448 220
imp 7446 7449
imp 7443 7450
all 7451
all 7452
= 581 1082
= 584 1082
imp 7455 220
imp 7454 7456
imp 579 7457
all 7458
all 7459
all 7460
= 581 1069
= 584 1069
imp 7463 220
imp 7462 7464
imp 579 7465
all 7466
all 7467
all 7468
all 7469
spec 593 731 1205
spec 7470 0 7471
spec 7461 8 7472
spec 7453 128 7473
spec 7438 20 7474
spec 7424 143 7475
mp 189 7476 1205
mp 7392 7477 1205
mp 7386 7478 1205
mp 5616 7412 7479
= 7439 184
imp 7481 95
all 7482
imp 7483 95
* 9 439
+ 7485 143
= 7486 1099
+ 64 20
= 7488 1099
imp 7489 7407
imp 7487 7490
imp 7484 7491
s 731
+ 7493 0
= 7494 278
imp 7495 95
all 7496
imp 7497 95
+ 7429 439
= 7499 1087
+ 7432 128
= 7501 1087
imp 7502 220
imp 7500 7503
imp 7498 7504
all 7505
s 1099
+ 7507 0
= 7508 573
imp 7509 95
all 7510
imp 7511 95
+ 7444 731
= 7513 1074
imp 7514 7449
imp 7512 7515
all 7516
all 7517
spec 7461 128 7472
spec 7518 8 7519
spec 7506 143 7520
spec 7492 20 7521
mp 7383 7522 1205
mp 7386 7523 1205
mp 7392 7524 1205
mp 7399 7480 7525
mp 7376 1205 7526
+ 7384 8
= 7385 7528
= 4836 45
imp 7530 7376
= 4976 16
imp 7532 7186
all 7533
spec 49 128 1205
spec 7534 8 7535
spec 7531 7384 7536
= 7486 0
= 1099 0
= 7418 7488
refl 143
law 7541
subst 6952 143 20 7526 7542
refl 7391
law 7544
subst 7540 20 143 7543 7545
= 0 7418
subst 7547 7391 731 1205 7545
subst 7539 7391 7528 7546 7548
subst 7538 731 7528 7549 1205
mp 7529 7537 7550
mp 615 7527 7551
intro 7552
intro 7553
mp 7392 1205 1205
intro 7555
intro 7556
mp 7394 1205 7557
intro 7558
dne 7559
mp 7392 7554 7560
intro 7561
mp 189 1205 1205
intro 7563
intro 7564
mp 7394 1205 7565
intro 7566
dne 7567
mp 189 7562 7568
intro 7569
+ 4862 20
= 7571 1099
imp 7572 95
imp 6490 7573
imp 7574 95
subst 7575 439 209 1205 1205
mp 7395 7570 7576
intro 7577
mp 7386 1205 1205
intro 7579
intro 7580
mp 7388 1205 7581
intro 7582
dne 7583
mp 7386 7578 7584
intro 7585
mp 7383 1205 1205
intro 7587
intro 7588
mp 7388 1205 7589
intro 7590
dne 7591
mp 7383 7586 7592
intro 7593
= 7439 8
imp 7595 95
all 7596
imp 7597 95
+ 1335 143
= 7599 1099
imp 7600 95
imp 7598 7601
imp 7602 95
subst 7603 439 209 1205 1205
mp 7389 7594 7604
mp 7379 1205 7605
intro 7606
gen 7607
mp 7346 7375 7608
intro 7609
dne 7610
intro 7611
intro 7612
gen 7613
gen 7614
gen 7615
gen 7616
gen 7617
gen 7618
mp 627 7343 7619
intro 7620
* 575 20
+ 7622 143
s 7623
+ 7624 0
= 7625 7623
imp 7626 95
all 7627
imp 7628 95
spec 197 581 1205
* 575 8
+ 7631 128
+ 7632 0
= 7633 7623
imp 7634 95
all 7635
imp 7636 95
= 7625 7632
imp 7638 95
all 7639
imp 7640 95
* 7493 128
+ 7642 439
s 7643
+ 7644 0
* 7493 20
+ 7646 143
= 7645 7647
imp 7648 95
all 7649
imp 7650 95
+ 7647 0
= 7652 8
imp 7653 95
all 7654
imp 7655 95
= 7645 8
imp 7657 95
all 7658
imp 7659 95
imp 7656 7660
imp 7651 7661
* 7507 143
+ 7663 731
s 7664
+ 7665 0
= 7666 20
imp 7667 95
all 7668
imp 7669 95
= 7666 8
imp 7671 95
all 7672
imp 7673 95
imp 124 7674
imp 7670 7675
all 7676
s 581
spec 141 7678 1205
spec 7677 584 7679
spec 7662 581 7680
+ 7622 575
+ 7682 0
= 7683 7632
imp 7684 95
all 7685
imp 7686 95
= 7625 7682
imp 7688 95
all 7689
imp 7690 95
+ 7642 7493
= 7645 7692
imp 7693 95
all 7694
imp 7695 95
+ 7692 0
= 7697 8
imp 7698 95
all 7699
imp 7700 95
imp 7701 7660
imp 7696 7702
+ 580 573
spec 7677 7704 7679
spec 7703 584 7705
+ 7622 573
+ 7707 0
= 7708 7682
imp 7709 95
all 7710
imp 7711 95
= 7625 7707
imp 7713 95
all 7714
imp 7715 95
+ 7642 575
= 7645 7717
imp 7718 95
all 7719
imp 7720 95
+ 7717 0
= 7722 8
imp 7723 95
all 7724
imp 7725 95
imp 7726 7660
imp 7721 7727
+ 580 278
spec 7677 7729 7679
spec 7728 7704 7730
= 7678 7729
= 7624 0
imp 7733 7660
spec 126 7678 1205
spec 7734 7729 7735
= 0 7707
addS 580 128
law 7738
refl 7729
law 7740
subst 7737 7729 7678 7739 7741
mp 7732 7736 7742
mp 7716 7731 7743
+ 7622 0
= 7745 7622
imp 7746 95
all 7747
imp 7748 95
+ 7642 0
= 7750 7642
imp 7751 95
all 7752
imp 7753 95
+ 7642 8
= 7722 7755
imp 7756 95
all 7757
imp 7758 95
imp 7598 7759
imp 7754 7760
+ 7663 0
= 7762 7663
imp 7763 95
all 7764
imp 7765 95
+ 7663 20
+ 7767 0
+ 7663 8
= 7768 7769
imp 7770 95
all 7771
imp 7772 95
imp 124 7773
imp 7766 7774
all 7775
s 1087
* 7777 439
+ 7778 0
= 7779 128
imp 7780 95
all 7781
imp 7782 95
+ 7778 20
+ 7784 0
= 7785 151
imp 7786 95
all 7787
imp 7788 95
imp 124 7789
imp 7783 7790
all 7791
all 7792
spec 160 580 1205
spec 7793 580 7794
spec 7776 278 7795
spec 7761 573 7796
spec 113 580 1205
mp 7749 7797 7798
mp 579 7799 1205
mp 7712 7744 7800
mp 7691 7706 7801
+ 7631 0
= 7803 7632
imp 7804 95
all 7805
imp 7806 95
= 7683 7631
imp 7808 95
all 7809
imp 7810 95
= 7697 7646
imp 7812 95
all 7813
imp 7814 95
+ 7646 0
= 7816 8
imp 7817 95
all 7818
imp 7819 95
imp 7820 7701
imp 7815 7821
+ 7663 7507
+ 7823 0
= 7824 20
imp 7825 95
all 7826
imp 7827 95
= 7824 8
imp 7829 95
all 7830
imp 7831 95
imp 124 7832
imp 7828 7833
all 7834
spec 141 7704 1205
spec 7835 583 7836
spec 7822 584 7837
* 575 184
+ 7839 0
= 7840 7631
imp 7841 95
all 7842
imp 7843 95
= 7683 7839
imp 7845 95
all 7846
imp 7847 95
* 7493 278
= 7697 7849
imp 7850 95
all 7851
imp 7852 95
+ 7849 0
= 7854 8
imp 7855 95
all 7856
imp 7857 95
imp 7858 7701
imp 7853 7859
* 573 9
spec 7835 7861 7836
spec 7860 583 7862
= 7704 7861
= 7682 0
imp 7865 7701
spec 126 7704 1205
spec 7866 7861 7867
= 0 7839
mulS 573 8
law 7870
refl 7861
law 7872
subst 7869 7861 7704 7871 7873
mp 7864 7868 7874
mp 7848 7863 7875
= 7439 575
imp 7877 95
all 7878
imp 7879 95
= 7494 7493
imp 7881 95
all 7882
imp 7883 95
* 7493 8
= 7854 7885
imp 7886 95
all 7887
imp 7888 95
imp 6490 7889
imp 7884 7890
= 7508 7507
imp 7892 95
all 7893
imp 7894 95
* 7507 20
+ 7896 0
* 7507 8
= 7897 7898
imp 7899 95
all 7900
imp 7901 95
imp 124 7902
imp 7895 7903
all 7904
+ 7777 0
= 7906 128
imp 7907 95
all 7908
imp 7909 95
* 7777 20
+ 7911 0
= 7912 164
imp 7913 95
all 7914
imp 7915 95
imp 124 7916
imp 7910 7917
all 7918
all 7919
spec 173 573 1205
spec 7920 573 7921
spec 7905 9 7922
spec 7891 0 7923
spec 113 573 1205
mp 7880 7924 7925
mp 202 7926 1205
mp 7844 7876 7927
mp 7811 7838 7928
= 584 584
spec 7805 20 1205
refl 584
law 7932
mp 7930 7931 7933
intro 7934
mp 7807 7929 7935
mp 7687 7802 7936
mp 7641 7681 7937
= 584 581
= 7632 0
imp 7940 7656
spec 126 584 1205
spec 7941 581 7942
= 0 7623
refl 581
law 7945
subst 7944 581 439 1205 7946
subst 7940 439 581 7947 1205
mp 7939 7943 7948
mp 7637 7938 7949
mp 7629 7630 7950
intro 7951
mp 202 7952 5175
intro 7953
dne 7954
intro 7955
intro 7956
intro 7957
gen 7958
gen 7959
gen 7960
gen 7961
gen 7962
gen 7963
mp 594 7621 7964
intro 7965
imp 5402 95
spec 226 0 1205
spec 225 8 7968
imp 3158 5383
spec 222 8 1205
spec 7970 0 7971
mp 216 7972 1205
mp 220 7969 7973
spec 5578 0 5579
subst 5402 0 8 1205 5417
mp 120 7975 7976
mp 124 1205 7977
intro 7978
mp 7967 7974 7979
intro 7980
gen 7981
gen 7982
mp 572 7966 7983
intro 7984
= 301 143
imp 7986 95
imp 300 7987
imp 7988 95
imp 7989 95
all 7990
imp 7991 95
imp 7992 95
all 7993
imp 7994 95
imp 270 7995
spec 313 8 1205
spec 7996 0 7997
mp 270 7998 5511
imp 6845 95
imp 653 207
imp 614 95
all 8002
imp 8003 95
imp 659 8004
imp 8005 95
imp 8001 8006
imp 8007 95
imp 8008 95
all 8009
imp 8010 95
spec 8009 8 1205
imp 547 7050
imp 614 6951
all 8014
imp 7060 6978
all 8016
all 8017
spec 558 128 1205
spec 8018 20 8019
spec 8015 8 8020
spec 8013 0 8021
mp 305 8022 1205
mp 554 8012 8023
intro 8024
mp 8011 1205 8025
intro 8026
gen 8027
mp 307 1205 8028
intro 8029
dne 8030
mp 8000 1205 8031
intro 8032
gen 8033
mp 310 7999 8034
intro 8035
dne 8036
mp 567 1205 8037
intro 8038
imp 207 2772
* 8 1
+ 8041 0
= 8042 20
imp 8043 95
imp 350 8044
imp 8045 95
imp 8046 95
all 8047
imp 8048 95
imp 270 8049
imp 8050 95
imp 8040 8051
imp 8052 95
spec 565 1 1205
intro 2778
mp 8040 1205 8055
spec 4305 0 4306
mp 270 8057 1205
mp 2752 8058 5426
intro 8059
dne 8060
intro 8061
mp 8050 8056 8062
intro 8063
mp 8053 8054 8064
intro 8065
mp 567 1205 8066
intro 8067
mp 208 8039 8068
intro 8069
dne 8070
gen 8071
gen 8072
mp 569 7985 8073
intro 8074
spec 4305 20 4306
spec 3486 20 3491
spec 7364 0 7365
mp 118 8078 5506
mp 276 8077 8079
mp 304 1205 6519
intro 8081
dne 8082
mp 300 8080 8083
mp 321 8076 8084
refl 20
law 8086
subst 316 20 1 1205 8087
mp 6503 8085 8088
intro 8089
dne 8090
intro 8091
mp 537 1205 8092
spec 548 0 1205
mp 305 8094 1205
intro 8095
intro 8096
mp 551 8093 8097
intro 8098
intro 8099
gen 8100
gen 8101
gen 8102
gen 8103
mp 559 8075 8104
intro 8105
+ 128 75
+ 1 76
= 8107 8108
imp 8109 95
all 8110
imp 8111 95
imp 8112 95
all 8113
imp 8114 95
spec 437 0 1205
spec 436 8 8116
+ 143 75
= 8118 8108
imp 8119 95
all 8120
imp 8121 95
imp 8122 95
all 8123
imp 8124 95
+ 143 76
= 8107 8126
imp 8127 95
all 8128
imp 8129 95
imp 8130 95
all 8131
imp 8132 95
+ 143 164
+ 439 322
= 8134 8135
imp 8136 95
all 8137
imp 8138 95
imp 8139 95
all 8140
imp 8141 95
+ 439 164
+ 20 322
= 8143 8144
imp 8145 95
all 8146
imp 8147 95
imp 8148 95
all 8149
imp 8150 95
= 8134 8144
imp 8152 95
all 8153
imp 8154 95
imp 8155 95
all 8156
imp 8157 95
imp 8151 8158
imp 8142 8159
+ 439 473
= 8161 485
imp 8162 95
all 8163
imp 8164 95
imp 8165 95
all 8166
imp 8167 95
= 8161 476
imp 8169 95
all 8170
imp 8171 95
imp 8172 95
all 8173
imp 8174 95
imp 483 8175
imp 8168 8176
all 8177
spec 471 0 1205
spec 470 8 8179
spec 8178 20 8180
spec 8160 1 8181
+ 128 76
= 8118 8183
imp 8184 95
all 8185
imp 8186 95
imp 8187 95
all 8188
imp 8189 95
= 423 8135
imp 8191 95
all 8192
imp 8193 95
imp 8194 95
all 8195
imp 8196 95
imp 8151 8197
spec 495 0 1205
spec 494 20 8199
spec 8198 8 8200
+ 439 1386
+ 20 939
= 8202 8203
imp 8204 95
all 8205
imp 8206 95
imp 8207 95
all 8208
imp 8209 95
imp 8210 8151
imp 5652 8211
= 322 731
imp 8213 95
all 8214
imp 8215 95
+ 128 1492
+ 20 1298
= 8217 8218
imp 8219 95
all 8220
imp 8221 95
imp 8222 95
all 8223
imp 8224 95
imp 8225 483
imp 8216 8226
all 8227
spec 505 0 1205
spec 504 128 8229
spec 8228 20 8230
spec 8212 8 8231
mp 519 1205 1205
intro 8233
intro 8234
mp 521 1205 8235
intro 8236
dne 8237
mp 378 1205 1205
intro 8239
intro 8240
mp 518 8238 8241
intro 8242
dne 8243
mp 378 8232 8244
mp 450 8245 1205
mp 8190 8201 8246
mp 8133 8182 8247
spec 508 0 1205
spec 507 20 8249
mp 374 1205 1205
intro 8251
intro 8252
mp 521 1205 8253
intro 8254
dne 8255
mp 374 8250 8256
mp 8125 8248 8257
mp 8115 8117 8258
mp 255 1205 8259
mp 378 1205 8244
imp 735 374
imp 513 8262
all 8263
imp 8264 95
imp 5652 8265
imp 8266 95
imp 8267 95
imp 876 8268
mp 8267 1205 1205
intro 8270
intro 8271
mp 8269 1205 8272
intro 8273
dne 8274
mp 8264 1205 1205
intro 8276
intro 8277
mp 8266 8275 8278
intro 8279
dne 8280
spec 8263 0 8281
+ 439 75
= 8283 8108
imp 8284 95
all 8285
imp 8286 95
imp 8287 95
all 8288
imp 8289 95
spec 436 128 8116
= 8283 8126
imp 8292 95
all 8293
imp 8294 95
imp 8295 95
all 8296
imp 8297 95
+ 731 164
= 8299 8135
imp 8300 95
all 8301
imp 8302 95
imp 8303 95
all 8304
imp 8305 95
= 8299 8144
imp 8307 95
all 8308
imp 8309 95
imp 8310 95
all 8311
imp 8312 95
imp 8151 8313
imp 8306 8314
+ 1099 473
= 8316 485
imp 8317 95
all 8318
imp 8319 95
imp 8320 95
all 8321
imp 8322 95
= 8316 476
imp 8324 95
all 8325
imp 8326 95
imp 8327 95
all 8328
imp 8329 95
imp 483 8330
imp 8323 8331
all 8332
spec 470 128 8179
spec 8333 20 8334
spec 8315 1 8335
+ 439 76
= 8118 8337
imp 8338 95
all 8339
imp 8340 95
imp 8341 95
all 8342
imp 8343 95
spec 8198 128 8200
= 6727 8218
imp 8346 95
all 8347
imp 8348 95
imp 8349 95
all 8350
imp 8351 95
imp 8352 8151
imp 5334 8353
+ 128 6747
+ 20 1470
= 8355 8356
imp 8357 95
all 8358
imp 8359 95
imp 8360 95
all 8361
imp 8362 95
imp 8363 483
imp 5267 8364
all 8365
spec 504 143 8229
spec 8366 20 8367
spec 8354 128 8368
mp 513 8369 1205
+ 143 939
= 8202 8371
imp 8372 95
all 8373
imp 8374 95
imp 8375 95
all 8376
imp 8377 95
+ 731 1492
= 8379 8218
imp 8380 95
all 8381
imp 8382 95
imp 8383 95
all 8384
imp 8385 95
+ 20 1492
+ 731 1298
= 8387 8388
imp 8389 95
all 8390
imp 8391 95
imp 8392 95
all 8393
imp 8394 95
imp 8386 8395
+ 20 6747
= 8397 6749
imp 8398 95
all 8399
imp 8400 95
imp 8401 95
all 8402
imp 8403 95
imp 8363 8404
all 8405
spec 495 143 1205
spec 8406 128 8407
spec 8396 20 8408
mp 8378 8409 1205
mp 6724 8370 8410
mp 8344 8345 8411
mp 8298 8336 8412
mp 374 8250 1205
mp 8125 8413 8414
mp 8290 8291 8415
mp 378 8282 8416
mp 513 8417 1205
intro 8418
intro 8419
gen 8420
mp 524 8261 8421
intro 8422
mp 527 8260 8423
intro 8424
intro 8425
intro 8426
gen 8427
gen 8428
gen 8429
gen 8430
mp 536 8106 8431
intro 8432
+ 1 475
= 474 8434
imp 8435 95
all 8436
imp 8437 95
imp 8438 95
all 8439
imp 8440 95
+ 20 6878
= 8442 424
imp 8443 95
all 8444
imp 8445 95
spec 8439 1 1205
+ 8 5521
= 8448 8108
spec 8444 0 1205
= 8442 0
+ 1 164
= 0 8452
= 8452 0
+ 1 1706
spec 6 1706 1205
= 8452 5
refl 8108
law 8458
subst 8457 76 1706 5808 8459
subst 8454 8455 1706 8456 8460
subst 8453 8108 1706 8461 8459
subst 5514 1706 8108 8462 5808
subst 616 76 8108 8463 5530
= 8442 28
refl 8448
law 8466
subst 8465 5521 1 5523 8467
subst 8451 4008 8 4010 8468
subst 8451 8 8108 8464 8469
mp 8449 8450 8470
intro 8471
mp 8446 8447 8472
intro 8473
mp 8441 1205 8474
intro 8475
gen 8476
mp 434 1205 8477
intro 8478
dne 8479
intro 8480
gen 8481
gen 8482
mp 509 8433 8483
intro 8484
+ 128 939
= 6716 8486
imp 8487 95
all 8488
imp 8489 95
imp 8490 95
all 8491
imp 8492 95
+ 143 1298
= 6727 8494
imp 8495 95
all 8496
imp 8497 95
imp 8498 95
all 8499
imp 8500 95
+ 731 6747
+ 439 1470
= 8502 8503
imp 8504 95
all 8505
imp 8506 95
imp 8507 95
all 8508
imp 8509 95
* 1099 542
+ 439 8511
= 8512 8494
imp 8513 95
all 8514
imp 8515 95
spec 8508 75 1205
* 731 75
+ 143 8518
* 731 76
+ 128 8520
= 8519 8521
spec 8514 76 1205
= 8512 0
* 1836 8
+ 143 8525
* 4427 20
+ 439 8527
= 8528 0
+ 439 1836
= 8530 0
= 6716 0
+ 128 4292
* 4427 8
+ 143 8534
= 8535 0
+ 1818 128
* 1099 164
+ 143 8538
= 0 8539
= 8539 0
+ 128 1818
= 144 4836
spec 18 128 1205
spec 8543 1818 8544
= 8539 144
= 8538 0
* 731 1706
* 1099 897
= 8549 0
* 0 1836
* 8 4427
= 8552 65
spec 4999 20 5000
refl 8551
law 8555
subst 8553 1836 1784 8554 8556
* 1319 20
* 4957 0
* 8 1298
= 8559 8560
spec 91 731 1699
spec 8561 20 8562
* 939 20
* 1492 128
= 8565 4862
refl 8564
law 8567
subst 8566 939 1319 5001 8568
= 0 8565
* 6747 0
* 1087 65
= 8571 8572
all 8573
spec 92 731 1205
spec 8574 0 8575
spec 1858 20 8576
subst 8570 8564 8548 8577 8568
subst 8550 8564 8558 8569 8578
subst 8550 8558 8551 8563 8579
subst 8550 8551 1818 8557 8580
= 8538 1298
refl 8520
law 8583
subst 8582 76 1706 5808 8584
subst 8547 8548 1818 8581 8585
refl 8521
law 8587
subst 8546 8520 1818 8586 8588
subst 8541 8542 8537 8545 8589
subst 8540 8521 8537 8590 8588
= 8535 144
= 8534 0
* 1784 0
* 128 1099
* 8595 8
= 8596 0
* 20 1319
* 128 4957
= 8599 0
* 1706 731
spec 6274 731 6275
* 76 731
* 164 1099
= 8604 4998
refl 8603
law 8606
subst 8605 76 1706 5808 8607
= 0 8604
spec 1716 731 6283
subst 8609 8603 8598 8610 8607
subst 8600 8603 8601 8608 8611
subst 8600 8601 1818 8602 8612
* 20 939
* 128 1492
= 8615 322
refl 8614
law 8617
subst 8616 939 1319 5001 8618
* 8595 0
* 128 1298
= 8620 8621
spec 1949 731 1950
spec 8622 0 8623
subst 8597 8614 8598 8619 8624
subst 8597 8598 1818 8613 8625
= 8534 70
refl 4292
law 8628
subst 8627 1836 1784 8554 8629
subst 8593 8594 1818 8626 8630
refl 8533
law 8632
subst 8592 4292 1818 8631 8633
subst 8536 8542 8537 8545 8634
subst 8536 8537 8521 8591 8635
+ 143 70
= 6716 8637
= 0 4427
refl 1836
law 8640
subst 8639 1836 439 1205 8641
refl 443
law 8643
subst 8638 439 1836 8642 8644
subst 8532 8533 8521 8636 8645
subst 8531 443 8521 8646 1205
+ 439 1706
= 8528 8648
refl 8526
law 8650
subst 8649 1836 439 1205 8651
subst 8529 441 8521 8647 8652
+ 1785 143
= 0 8528
+ 143 1785
spec 4977 1785 4978
= 8528 4975
= 8527 0
* 1784 8
* 8595 20
= 8661 0
* 20 1593
* 128 4963
= 8664 0
* 890 731
= 5184 6288
spec 1717 20 1718
spec 8667 731 8668
* 75 731
* 542 1099
= 8671 4998
refl 8670
law 8673
subst 8672 75 890 5704 8674
= 0 8671
= 708 6229
spec 1949 8 1950
spec 8677 731 8678
subst 8676 8670 8663 8679 8674
subst 8665 8670 8666 8675 8680
subst 8665 8666 1785 8669 8681
* 20 1386
* 1099 20
* 128 8684
= 8685 322
spec 4999 8 5000
refl 8683
law 8688
subst 8686 1386 1593 8687 8689
spec 8622 8 8623
subst 8662 8683 8663 8690 8691
subst 8662 8663 1785 8682 8692
= 8527 1706
refl 8525
law 8695
subst 8694 1836 1784 8554 8696
subst 8659 8660 1785 8693 8697
subst 8658 8525 1785 8698 8651
subst 8529 8656 8654 8657 8699
subst 8655 8526 8654 8700 8651
= 8512 4975
= 8511 0
* 1099 755
= 8704 0
* 20 4427
= 8706 76
refl 1837
law 8708
subst 8707 1836 1784 8554 8709
* 1593 20
* 4963 0
* 20 1298
= 8712 8713
spec 1717 731 1718
spec 8714 20 8715
* 8684 128
= 8717 4862
refl 1850
law 8719
subst 8718 1386 1593 8687 8720
= 0 8717
* 8684 0
* 1099 76
= 8723 8724
spec 8574 8 8575
spec 8725 20 8726
subst 8722 1850 1831 8727 8720
subst 8705 1850 8711 8721 8728
subst 8705 8711 1837 8716 8729
subst 8705 1837 1785 8710 8730
= 8511 1298
refl 8518
law 8733
subst 8732 75 890 5704 8734
subst 8703 1831 1785 8731 8735
refl 8519
law 8737
subst 8702 8518 1785 8736 8738
subst 8524 8656 8654 8657 8739
subst 8524 8654 8526 8701 8740
subst 8524 8526 8521 8653 8741
mp 8522 8523 8742
intro 8743
mp 8516 8517 8744
intro 8745
mp 8510 1205 8746
intro 8747
gen 8748
mp 446 1205 8749
intro 8750
dne 8751
mp 8501 1205 8752
intro 8753
gen 8754
mp 449 1205 8755
intro 8756
dne 8757
mp 8493 1205 8758
intro 8759
gen 8760
mp 499 1205 8761
intro 8762
dne 8763
intro 8764
intro 8765
gen 8766
gen 8767
gen 8768
gen 8769
mp 506 8485 8770
intro 8771
spec 6722 0 1205
= 476 474
spec 6710 8 1205
+ 143 1333
= 0 8776
refl 474
law 8778
subst 8777 474 476 1205 8779
mp 8774 8775 8780
intro 8781
mp 6712 8773 8782
intro 8783
mp 6724 1205 8784
intro 8785
gen 8786
mp 479 1205 8787
intro 8788
dne 8789
mp 6715 1205 8790
intro 8791
gen 8792
mp 482 1205 8793
intro 8794
dne 8795
intro 8796
gen 8797
gen 8798
gen 8799
mp 496 8772 8800
intro 8801
= 8202 8486
imp 8803 95
all 8804
imp 8805 95
imp 8806 95
all 8807
imp 8808 95
= 8379 8494
imp 8810 95
all 8811
imp 8812 95
imp 8813 95
all 8814
imp 8815 95
+ 1099 6747
= 8817 8503
imp 8818 95
all 8819
imp 8820 95
imp 8821 95
all 8822
imp 8823 95
* 1074 8
+ 1087 8825
* 1074 0
+ 731 8827
= 8826 8828
imp 8829 95
all 8830
imp 8831 95
imp 8832 95
all 8833
imp 8834 95
* 1087 149
+ 1099 8836
= 8837 8503
imp 8838 95
all 8839
imp 8840 95
spec 8833 151 1205
* 1099 151
+ 731 8843
* 1099 28
+ 143 8845
= 8844 8846
spec 8839 28 1205
= 8837 0
+ 731 4427
+ 8850 1492
+ 1099 1244
* 1087 20
+ 8852 8853
= 8854 0
+ 439 8684
+ 8856 1492
+ 731 7222
+ 8858 8853
= 8859 0
+ 6727 8684
+ 731 8853
+ 8862 7222
= 8863 0
+ 8494 8684
+ 439 6747
+ 8866 7222
= 8867 0
+ 4963 143
+ 4998 8869
* 1087 151
+ 439 8871
= 0 8872
= 8872 0
+ 4998 4963
+ 143 8875
* 8 1087
* 128 1087
+ 8877 8878
+ 439 8879
= 8880 0
+ 143 4963
+ 4998 8882
+ 439 8878
+ 8877 8884
+ 8877 0
= 8885 8886
spec 4977 4963 4978
refl 8883
law 8889
subst 8887 8882 8869 8888 8890
+ 439 8886
+ 8877 4975
= 8892 8893
spec 5076 4998 5077
spec 8894 4963 8895
subst 8881 8883 8870 8891 8896
= 8872 4975
= 8871 0
* 1099 45
+ 8 128
* 1087 8901
= 8902 0
+ 1298 8684
+ 6747 7222
= 8905 0
+ 4998 8684
+ 8877 7222
= 8908 8886
* 0 1087
= 1470 8910
spec 72 1099 1205
spec 8911 20 8912
refl 8907
law 8914
subst 8909 8684 4963 8913 8915
+ 0 7222
= 8905 8917
spec 8911 0 8912
refl 8904
law 8920
subst 8918 1298 4998 8919 8921
subst 8906 8907 8875 8916 8922
* 1087 11
+ 6747 1470
= 8924 8925
* 1074 11
+ 8825 8827
= 8927 8928
all 8929
spec 80 1099 1205
spec 8930 0 8931
spec 8926 20 8932
subst 8903 8904 8875 8923 8933
= 8871 1470
= 129 5158
spec 18 20 1205
spec 8936 0 8937
refl 8845
law 8939
subst 8935 28 45 8938 8940
subst 8899 8900 8875 8934 8941
refl 8846
law 8943
subst 8898 8845 8875 8942 8944
subst 8874 8876 8870 8897 8945
subst 8873 8846 8870 8946 8944
+ 4998 143
+ 8948 4963
+ 8877 439
+ 8950 8878
= 8951 0
+ 8950 0
= 8953 8893
+ 5294 8
+ 8955 0
+ 5294 11
= 8956 8957
all 8958
spec 26 4998 1205
spec 8959 143 8960
spec 8954 4963 8961
subst 8952 8883 8870 8891 8962
+ 8948 8684
+ 8950 7222
= 8965 8953
refl 8964
law 8967
subst 8966 8684 4963 8913 8968
= 8867 8917
= 8866 0
+ 143 4998
spec 4977 4998 4978
= 8866 4975
refl 8494
law 8975
subst 8974 1298 4998 8919 8976
subst 8971 8972 8948 8973 8977
refl 8865
law 8979
subst 8970 8494 8948 8978 8980
subst 8868 8964 8949 8969 8981
subst 8868 8949 8870 8963 8982
subst 8868 8870 8846 8947 8983
= 8863 8917
refl 8861
law 8986
subst 8985 6727 8494 1205 8987
subst 8864 8865 8846 8984 8988
+ 4963 439
+ 4957 8990
= 0 8863
+ 5040 4963
+ 5048 731
+ 8994 8878
= 8995 0
+ 439 4963
+ 4957 8997
+ 731 8878
+ 5048 8999
= 9000 5050
+ 0 731
= 5073 9002
spec 18 439 1205
spec 9003 4963 9004
refl 8998
law 9006
subst 9001 8997 8990 9005 9007
+ 8994 0
+ 5048 5073
= 9009 9010
* 128 1074
+ 9012 8
+ 9013 0
+ 9012 11
= 9014 9015
all 9016
spec 26 4957 1205
spec 9017 439 9018
spec 9011 4963 9019
subst 8996 8998 8991 9008 9020
+ 5040 8684
+ 8994 7222
= 9023 9009
refl 9022
law 9025
subst 9024 8684 4963 8913 9026
= 8862 0
+ 439 4957
spec 9003 4957 9004
= 8862 5073
spec 8911 8 8912
refl 6727
law 9033
subst 9031 1492 4957 9032 9034
subst 9028 9029 5040 9030 9035
subst 8985 6727 5040 9036 8987
subst 8864 9022 8993 9027 9037
subst 8864 8993 8991 9021 9038
subst 8992 8861 8991 9039 8987
+ 8990 4957
+ 8878 731
+ 9042 5048
= 9043 0
+ 4963 5040
+ 8878 5050
+ 8878 0
+ 5048 9047
= 9046 9048
* 143 1074
+ 9050 11
+ 9050 0
+ 8 9052
= 9051 9053
all 9054
spec 37 4963 1205
spec 9055 4957 9056
spec 9049 439 9057
+ 4963 9029
+ 731 5048
+ 8878 9060
= 9061 9047
refl 9059
law 9063
subst 9062 9029 5040 9030 9064
+ 9042 0
+ 8878 5073
= 9066 9067
+ 9050 8
+ 9069 0
= 9070 9051
all 9071
spec 26 4963 1205
spec 9072 439 9073
spec 9068 4957 9074
subst 9044 9059 9045 9065 9075
subst 9044 9045 8991 9058 9076
+ 8990 1492
+ 9042 8853
= 9079 9066
refl 9078
law 9081
subst 9080 1492 4957 9032 9082
+ 0 8853
= 8859 9084
= 8858 0
= 8858 5073
refl 8856
law 9088
subst 9087 8684 4963 8913 9089
subst 9086 8997 8990 9005 9090
refl 8857
law 9092
subst 9085 8856 8990 9091 9093
subst 8860 9078 9041 9083 9094
subst 8860 9041 8991 9077 9095
subst 8860 8991 8861 9040 9096
subst 8860 8861 8846 8989 9097
= 8854 9084
refl 8851
law 9100
subst 9099 8850 8856 1205 9101
subst 8855 8857 8846 9098 9102
+ 8595 731
+ 4957 9104
= 0 8854
+ 9104 4957
* 143 1087
+ 9108 1099
+ 9109 5048
= 9110 0
+ 4957 731
+ 8595 9112
+ 9108 5050
+ 9108 0
+ 5048 9115
= 9114 9116
* 439 1074
+ 9118 11
+ 9118 0
+ 8 9120
= 9119 9121
all 9122
spec 37 8595 1205
spec 9123 4957 9124
spec 9117 731 9125
+ 731 4957
+ 8595 9127
+ 1099 5048
+ 9108 9129
= 9130 9115
spec 5026 4957 5027
refl 9128
law 9133
subst 9131 9127 9112 9132 9134
+ 9109 0
+ 9108 5024
= 9136 9137
+ 9118 8
+ 9139 0
= 9140 9119
all 9141
spec 26 8595 1205
spec 9142 731 9143
spec 9138 4957 9144
subst 9111 9128 9113 9135 9145
subst 9111 9113 9105 9126 9146
+ 9104 1492
+ 9109 8853
= 9149 9136
refl 9148
law 9151
subst 9150 1492 4957 9032 9152
= 8852 0
+ 731 8595
spec 5026 8595 5027
= 8852 5024
spec 8911 128 8912
refl 8850
law 9159
subst 9157 4427 8595 9158 9160
subst 9154 9155 9104 9156 9161
subst 9099 8850 9104 9162 9101
subst 8855 9148 9107 9153 9163
subst 8855 9107 9105 9147 9164
subst 9106 8851 9105 9165 9101
+ 4957 8595
+ 731 9167
+ 5048 9108
+ 1099 9169
= 9170 0
+ 4957 9155
+ 1099 9108
+ 5048 9173
= 9174 5050
refl 9172
law 9176
subst 9175 9155 9104 9156 9177
+ 1099 5050
+ 5048 5024
= 9179 9180
+ 1087 11
+ 1087 0
+ 8 9183
= 9182 9184
all 9185
spec 37 731 1205
spec 9186 4957 9187
spec 9181 8595 9188
subst 9171 9172 9105 9178 9189
= 8837 5024
= 8836 0
* 1099 8901
+ 20 143
* 1087 9194
= 9195 0
+ 1492 4427
+ 8853 1244
= 9198 0
+ 4957 4427
+ 5048 1244
= 9201 5050
refl 9200
law 9203
subst 9202 4427 8595 9158 9204
+ 0 1244
= 9198 9206
refl 9197
law 9208
subst 9207 1492 4957 9032 9209
subst 9199 9200 9167 9205 9210
* 1087 28
+ 8853 1470
= 9212 9213
spec 8930 8 8931
spec 9214 128 9215
subst 9196 9197 9167 9211 9216
= 8836 1470
spec 8543 8 8544
refl 8843
law 9220
subst 9218 151 8901 9219 9221
subst 9192 9193 9167 9217 9222
refl 8844
law 9224
subst 9191 8843 9167 9223 9225
subst 8849 9168 9105 9190 9226
subst 8849 9105 8851 9166 9227
subst 8849 8851 8846 9103 9228
mp 8847 8848 9229
intro 9230
mp 8841 8842 9231
intro 9232
mp 8835 1205 9233
intro 9234
gen 9235
mp 8497 1205 9236
intro 9237
dne 9238
mp 8824 1205 9239
intro 9240
gen 9241
mp 8500 1205 9242
intro 9243
dne 9244
mp 8816 1205 9245
intro 9246
gen 9247
mp 446 1205 9248
intro 9249
dne 9250
mp 8809 1205 9251
intro 9252
gen 9253
mp 449 1205 9254
intro 9255
dne 9256
intro 9257
intro 9258
gen 9259
gen 9260
gen 9261
gen 9262
mp 472 8802 9263
intro 9264
+ 128 162
= 475 9266
imp 9267 95
all 9268
imp 9269 95
= 475 162
imp 9271 95
all 9272
imp 9273 95
+ 143 8
= 442 9275
imp 9276 95
all 9277
imp 9278 95
imp 9279 5330
imp 5656 9280
= 939 21
imp 9282 95
all 9283
imp 9284 95
= 939 20
imp 9286 95
all 9287
imp 9288 95
imp 9285 9289
imp 5338 9290
all 9291
spec 421 128 1205
spec 9292 20 9293
spec 9281 164 9294
= 164 164
spec 9272 8 1205
refl 164
law 9298
mp 9296 9297 9299
intro 9300
mp 9274 9295 9301
= 322 423
spec 9268 0 1205
= 473 0
= 0 9266
refl 423
law 9307
subst 9306 423 424 1205 9308
+ 1 473
= 0 9310
= 9310 0
+ 1 4862
spec 6 4862 1205
= 9310 5
refl 424
law 9316
subst 9315 322 4862 6255 9317
subst 9312 9313 4862 9314 9318
subst 9311 424 4862 9319 9317
subst 9305 4862 424 9320 6255
subst 9305 424 423 9309 9321
mp 9303 9304 9322
intro 9323
mp 9270 9302 9324
mp 500 1205 9325
intro 9326
gen 9327
mp 427 1205 9328
intro 9329
dne 9330
mp 404 1205 9331
intro 9332
gen 9333
mp 430 1205 9334
intro 9335
dne 9336
intro 9337
gen 9338
gen 9339
mp 438 9265 9340
intro 9341
= 322 5152
imp 9343 95
all 9344
imp 9345 95
= 475 21
imp 9347 95
all 9348
imp 9349 95
imp 9350 5350
imp 6320 9351
= 442 21
imp 9353 95
all 9354
imp 9355 95
imp 9356 5656
imp 5983 9357
all 9358
spec 416 20 1205
spec 9359 0 9360
spec 9352 8 9361
mp 412 9362 1205
spec 7012 0 7013
subst 5350 11 16 9364 1205
mp 9346 9363 9365
intro 9366
intro 9367
gen 9368
gen 9369
gen 9370
mp 422 9342 9371
intro 9372
= 475 918
imp 9374 95
all 9375
+ 937 0
= 9377 143
imp 9378 95
all 9379
imp 9380 95
spec 108 143 1205
subst 5338 1 20 8088 9382
intro 9383
spec 250 20 1205
+ 4951 0
+ 1 143
= 9386 9387
imp 9388 95
all 9389
imp 9390 95
+ 9275 0
= 9392 3059
imp 9393 95
all 9394
imp 9395 95
= 144 1
imp 9397 95
all 9398
imp 9399 95
imp 9396 9400
+ 439 8
+ 9402 0
= 9403 21
imp 9404 95
all 9405
imp 9406 95
imp 9407 5484
all 9408
spec 182 20 1205
spec 9409 1 9410
spec 9401 128 9411
= 9377 9387
imp 9413 95
all 9414
imp 9415 95
= 9386 937
imp 9417 95
all 9418
imp 9419 95
+ 143 439
+ 9421 0
= 9422 4936
imp 9423 95
all 9424
imp 9425 95
+ 4936 0
= 9427 8
imp 9428 95
all 9429
imp 9430 95
= 9422 8
imp 9432 95
all 9433
imp 9434 95
imp 9431 9435
imp 9426 9436
+ 4986 0
= 9438 20
imp 9439 95
all 9440
imp 9441 95
= 9438 8
imp 9443 95
all 9444
imp 9445 95
imp 124 9446
imp 9442 9447
all 9448
spec 141 5153 1205
spec 9449 918 9450
spec 9437 2442 9451
= 5153 918
= 4951 0
imp 9454 9435
spec 126 5153 1205
spec 9455 918 9456
= 0 937
spec 8543 20 8544
subst 9458 918 5153 9459 5161
mp 9453 9457 9460
mp 9420 9452 9461
= 144 9387
imp 9463 95
all 9464
imp 9465 95
= 9427 439
imp 9467 95
all 9468
imp 9469 95
imp 5488 9431
imp 9470 9471
+ 935 0
= 9473 20
imp 9474 95
all 9475
imp 9476 95
= 9473 8
imp 9478 95
all 9479
imp 9480 95
imp 124 9481
imp 9477 9482
all 9483
spec 141 918 1205
spec 9484 128 9485
spec 9472 2442 9486
mp 9381 9487 1205
= 128 2442
= 143 0
imp 9490 5488
spec 126 128 1205
spec 9491 2442 9492
= 0 9387
spec 6 128 1205
refl 2442
law 9496
subst 9494 2442 128 9495 9497
mp 9489 9493 9498
mp 9466 9488 9499
mp 9416 9462 9500
mp 9391 9412 9501
mp 3449 9385 9502
mp 315 9384 9503
intro 9504
= 7158 143
imp 9506 95
all 9507
imp 9508 95
= 9377 440
imp 9510 95
all 9511
imp 9512 95
= 9427 1836
imp 9514 95
all 9515
imp 9516 95
+ 1836 0
= 9518 8
imp 9519 95
all 9520
imp 9521 95
imp 9522 9431
imp 9517 9523
spec 9484 475 9485
spec 9524 128 9525
= 918 475
imp 5151 9431
spec 126 918 1205
spec 9528 475 9529
= 0 440
refl 475
law 9532
subst 9531 475 918 1205 9533
mp 9527 9530 9534
mp 9513 9526 9535
= 5617 143
imp 9537 95
all 9538
imp 9539 95
= 7158 1333
imp 9541 95
all 9542
imp 9543 95
= 9518 1993
imp 9545 95
all 9546
imp 9547 95
+ 1993 0
= 9549 8
imp 9550 95
all 9551
imp 9552 95
imp 9553 9522
imp 9548 9554
+ 4427 0
= 9556 20
imp 9557 95
all 9558
imp 9559 95
= 9556 8
imp 9561 95
all 9562
imp 9563 95
imp 124 9564
imp 9560 9565
all 9566
spec 141 475 1205
spec 9567 473 9568
spec 9555 128 9569
= 4975 439
imp 9571 95
all 9572
imp 9573 95
= 5073 731
imp 9575 95
all 9576
imp 9577 95
= 9518 1386
imp 9579 95
all 9580
imp 9581 95
imp 124 9582
imp 9578 9583
= 5024 1099
imp 9585 95
all 9586
imp 9587 95
+ 8684 0
= 9589 1492
imp 9590 95
all 9591
imp 9592 95
imp 124 9593
imp 9588 9594
all 9595
= 9183 128
imp 9597 95
all 9598
imp 9599 95
+ 8853 0
= 9601 164
imp 9602 95
all 9603
imp 9604 95
imp 124 9605
imp 9600 9606
all 9607
all 9608
spec 173 143 1205
spec 9609 143 9610
spec 9596 0 9611
spec 9584 8 9612
spec 113 143 1205
mp 9574 9613 9614
mp 220 9615 7973
mp 9544 9570 9616
= 473 128
= 1333 0
imp 9619 9553
spec 126 473 1205
spec 9620 128 9621
mp 9618 9622 1205
mp 9540 9617 9623
mp 9509 9536 9624
mp 9381 9505 9625
mp 6324 1205 9626
intro 9627
= 939 143
imp 9629 95
all 9630
imp 9631 95
spec 9630 0 1205
= 6708 937
+ 0 1386
= 9635 4836
= 1386 143
imp 9636 9637
+ 0 8684
= 9639 16
= 8684 8
imp 9640 9641
all 9642
spec 49 442 1205
spec 9643 128 9644
spec 9638 143 9645
= 8202 0
+ 1333 442
+ 1993 1386
= 9649 0
* 439 28
* 731 151
= 9652 0
= 9652 939
refl 9651
law 9655
subst 9654 28 8 1205 9656
subst 9653 440 937 1205 9657
= 0 9652
* 731 129
+ 1993 939
= 9660 9661
spec 4830 20 4831
spec 9662 0 9663
subst 9659 9651 9648 9664 9656
subst 9650 9651 937 9658 9665
= 8202 9635
= 0 1993
refl 1333
law 9669
subst 9668 1333 143 1205 9670
refl 6708
law 9672
subst 9667 143 1333 9671 9673
subst 9647 9648 937 9666 9674
mp 9634 9646 9675
mp 6321 9633 9676
intro 9677
mp 9632 1205 9678
intro 9679
gen 9680
mp 123 1205 9681
intro 9682
dne 9683
mp 6324 1205 9684
intro 9685
mp 216 9628 9686
intro 9687
dne 9688
mp 6324 1205 9689
intro 9690
gen 9691
mp 9376 1205 9692
intro 9693
dne 9694
mp 6320 1205 9695
intro 9696
gen 9697
mp 403 1205 9698
intro 9699
dne 9700
intro 9701
intro 9702
gen 9703
gen 9704
gen 9705
mp 417 9373 9706
intro 9707
mp 384 1205 1205
intro 9709
intro 9710
mp 386 1205 9711
intro 9712
dne 9713
mp 255 1205 1205
intro 9715
intro 9716
mp 383 9714 9717
intro 9718
dne 9719
mp 255 1205 9720
mp 386 1205 8253
intro 9722
dne 9723
mp 374 1205 9724
mp 883 1205 1205
intro 9726
intro 9727
mp 885 5207 9728
intro 9729
dne 9730
spec 882 0 9731
mp 378 9732 1205
mp 374 9733 1205
intro 9734
intro 9735
gen 9736
mp 390 9725 9737
intro 9738
mp 393 9721 9739
intro 9740
intro 9741
gen 9742
gen 9743
gen 9744
mp 400 9708 9745
intro 9746
= 3191 3174
imp 9748 95
all 9749
imp 9750 95
= 9392 21
imp 9752 95
all 9753
imp 9754 95
imp 9755 5570
all 9756
spec 182 8 1205
spec 9757 0 9758
spec 180 57 9759
= 185 3174
imp 9761 95
all 9762
imp 9763 95
= 3191 184
imp 9765 95
all 9766
imp 9767 95
+ 128 57
+ 9769 0
= 9770 278
imp 9771 95
all 9772
imp 9773 95
= 9770 8
imp 9775 95
all 9776
imp 9777 95
imp 6490 9778
imp 9774 9779
+ 143 57
+ 9781 0
= 9782 20
imp 9783 95
all 9784
imp 9785 95
= 9782 8
imp 9787 95
all 9788
imp 9789 95
imp 124 9790
imp 9786 9791
all 9792
spec 141 3174 1205
spec 9793 9 9794
spec 9780 3215 9795
= 3174 9
= 3186 0
imp 9798 9778
spec 126 3174 1205
spec 9799 9 9800
= 0 184
= 184 0
spec 7012 57 7013
= 0 3186
+ 20 1
s 9806
= 9807 209
refl 4638
law 9809
subst 9808 4008 8 4010 9810
addS 8 1
law 9812
subst 9798 4638 9 9811 9813
refl 3174
law 9815
subst 9805 3174 9 9814 9816
subst 9803 3174 3495 9804 9817
refl 9
law 9819
subst 9802 9 3495 9818 9820
subst 9798 3495 9 9821 9804
mp 9797 9801 9822
mp 9768 9796 9823
= 10 3174
imp 9825 95
all 9826
imp 9827 95
imp 202 6490
imp 7416 9829
= 574 20
imp 9831 95
all 9832
imp 9833 95
imp 124 7359
imp 9834 9835
all 9836
spec 141 9 1205
spec 9837 209 9838
spec 9830 3215 9839
mp 189 9840 1205
= 209 3215
imp 3498 202
spec 126 209 1205
spec 9843 3215 9844
subst 3226 3215 266 4636 3284
subst 3498 266 3215 9846 4647
mp 9842 9845 9847
mp 9828 9841 9848
mp 9764 9824 9849
mp 9751 9760 9850
intro 9851
gen 9852
gen 9853
mp 370 9747 9854
intro 9855
imp 334 95
all 9857
imp 9858 95
imp 6933 95
all 9860
imp 9861 95
spec 9860 0 1205
imp 547 6933
imp 614 6964
all 9865
imp 7060 6991
all 9867
all 9868
spec 338 128 1205
spec 9869 20 9870
spec 9866 8 9871
spec 9864 0 9872
mp 305 9873 1205
mp 334 9863 9874
intro 9875
mp 9862 1205 9876
intro 9877
gen 9878
mp 307 1205 9879
intro 9880
dne 9881
mp 9859 1205 9882
intro 9883
gen 9884
mp 310 7999 9885
intro 9886
dne 9887
mp 365 1205 9888
intro 9889
= 8 8
imp 207 9891
+ 65 20
= 9893 20
imp 9894 95
all 9895
imp 9896 95
imp 9897 95
imp 202 9898
imp 9899 95
imp 270 9900
imp 9901 95
imp 9892 9902
imp 9903 95
spec 363 8 1205
intro 5404
mp 9892 1205 9906
mp 9901 9907 8062
intro 9908
mp 9904 9905 9909
intro 9910
mp 365 1205 9911
intro 9912
mp 208 9890 9913
intro 9914
dne 9915
gen 9916
gen 9917
mp 367 9856 9918
intro 9919
mp 317 1205 8092
mp 300 1205 8083
spec 325 8 1205
mp 304 1205 7075
intro 9924
dne 9925
mp 302 9923 9926
intro 9927
mp 327 9922 9928
intro 9929
intro 9930
mp 331 9921 9931
intro 9932
intro 9933
gen 9934
gen 9935
gen 9936
gen 9937
mp 339 9920 9938
intro 9939
spec 271 0 1205
mp 270 9941 1205
imp 6839 95
all 9943
imp 9944 95
imp 6852 95
all 9946
imp 9947 95
subst 341 8 209 1205 5404
= 10 184
imp 9950 95
all 9951
imp 9952 95
+ 7432 8
= 9954 143
imp 9955 95
all 9956
imp 9957 95
imp 9958 95
imp 9953 9959
imp 9960 95
imp 9961 95
all 9962
spec 295 0 1205
spec 294 20 9964
+ 7444 0
= 9966 439
imp 9967 95
imp 6474 9968
imp 9969 95
imp 9970 95
all 9971
imp 9972 95
imp 9973 95
all 9974
imp 9975 95
= 10 575
imp 9977 95
all 9978
imp 9979 95
+ 580 0
= 9981 731
imp 9982 95
imp 9980 9983
imp 9984 95
imp 9985 95
all 9986
imp 9987 95
imp 9988 95
all 9989
imp 9990 95
spec 9989 0 1205
= 185 278
imp 9993 95
all 9994
imp 9995 95
imp 9996 9956
imp 9997 95
spec 9971 8 1205
mp 9996 1205 1205
mp 9955 10000 1205
intro 10001
mp 9998 9999 10002
intro 10003
mp 9973 9992 10004
intro 10005
mp 9991 1205 10006
intro 10007
gen 10008
mp 9957 1205 10009
intro 10010
dne 10011
intro 10012
mp 9958 1205 1205
intro 10014
intro 10015
mp 9960 1205 10016
intro 10017
dne 10018
mp 9958 10013 10019
intro 10020
mp 9953 1205 1205
intro 10022
intro 10023
mp 9960 1205 10024
intro 10025
dne 10026
mp 9953 10021 10027
intro 10028
mp 9961 10029 1205
mp 9976 1205 10030
intro 10031
gen 10032
mp 9963 9965 10033
intro 10034
dne 10035
subst 9948 209 8 9949 10036
mp 9945 1205 10037
intro 10038
gen 10039
mp 212 9942 10040
intro 10041
dne 10042
intro 10043
gen 10044
gen 10045
mp 314 9940 10046
intro 10047
= 284 184
imp 10049 95
all 10050
imp 10051 95
imp 10052 95
imp 282 10053
imp 10054 95
imp 10055 95
all 10056
imp 10057 95
imp 294 10058
all 10059
= 9954 1
imp 10061 95
all 10062
imp 10063 95
imp 10064 95
imp 9953 10065
imp 10066 95
imp 10067 95
all 10068
imp 10069 95
ind 294
+ 64 1
= 10072 1
imp 10073 95
all 10074
imp 10075 95
imp 10076 95
imp 276 10077
imp 10078 95
spec 10068 1 1205
spec 276 0 1205
mp 276 1205 10081
* 209 1
+ 10083 1
= 10084 1
spec 10074 1 1205
* 9 1
+ 10087 1
= 10088 0
mul0 209
law 10090
add0 10083
law 10092
subst 10089 10083 1 10091 10093
mp 10085 10086 10094
intro 10095
mp 10076 10082 10096
intro 10097
mp 10079 10080 10098
intro 10099
mp 10070 10071 10100
+ 583 8
= 10102 278
imp 10103 95
all 10104
imp 10105 95
imp 10106 95
imp 6474 10107
imp 10108 95
imp 10109 95
all 10110
imp 10111 95
mp 288 1205 1205
intro 10113
intro 10114
mp 290 1205 10115
intro 10116
dne 10117
* 575 0
+ 10119 8
= 10120 573
imp 10121 95
all 10122
imp 10123 95
imp 10124 95
imp 9980 10125
imp 10126 95
imp 10127 95
all 10128
imp 10129 95
= 9 278
imp 10131 95
s 184
+ 10133 0
= 10134 573
imp 10135 95
all 10136
imp 10137 95
+ 583 184
= 10139 278
imp 10140 95
all 10141
imp 10142 95
imp 10143 95
imp 10138 10144
imp 10145 95
spec 10128 9 1205
= 185 573
imp 10148 95
all 10149
imp 10150 95
imp 9803 95
s 278
+ 10153 0
= 10154 8
imp 10155 95
all 10156
imp 10157 95
imp 10152 10158
imp 6490 10159
spec 226 9 1205
spec 10160 278 10161
mp 10151 10162 1205
mp 10132 10163 1205
mp 10138 1205 10164
+ 283 9
= 10166 184
spec 10141 0 1205
+ 580 184
= 10169 0
s 284
+ 580 20
s 10172
= 10173 209
refl 10171
law 10175
subst 10174 284 20 1205 10176
addS 283 8
law 10178
subst 10170 10171 184 10177 10179
mp 10167 10168 10180
intro 10181
mp 10143 10165 10182
intro 10183
mp 10146 10147 10184
intro 10185
mp 10130 1205 10186
intro 10187
+ 583 1
= 10189 278
imp 10190 95
all 10191
imp 10192 95
imp 10193 95
imp 7355 10194
imp 10195 95
spec 10128 1 1205
spec 276 128 1205
mp 7355 1205 10198
* 278 209
+ 10200 1
= 10201 184
spec 10191 209 1205
+ 7861 1
= 10204 0
+ 283 278
= 7704 0
+ 70 0
+ 70 184
= 10208 10209
= 0 573
subst 9802 9 278 1205 9820
refl 278
law 10213
subst 10211 278 9 10212 10214
+ 64 9
refl 10216
law 10217
subst 10210 9 278 10215 10218
subst 10207 10166 184 10180 10219
mulS 278 0
law 10221
add0 10200
law 10223
subst 10205 10200 10206 10222 10224
subst 10205 10206 184 10220 10225
mp 10202 10203 10226
intro 10227
mp 10193 10199 10228
intro 10229
mp 10196 10197 10230
intro 10231
mp 10130 1205 10232
intro 10233
mp 10132 10188 10234
intro 10235
dne 10236
mp 10130 1205 10237
intro 10238
gen 10239
mp 287 10118 10240
intro 10241
dne 10242
intro 10243
mp 282 1205 1205
intro 10245
intro 10246
mp 290 1205 10247
intro 10248
dne 10249
mp 282 10244 10250
mp 10112 1205 10251
intro 10252
gen 10253
mp 293 1205 10254
intro 10255
dne 10256
intro 10257
gen 10258
mp 10060 10101 10259
gen 10260
mp 296 10048 10261
intro 10262
gen 8079
mp 277 10263 10264
intro 10265
spec 214 0 1205
mp 208 10267 8060
intro 10268
gen 10269
mp 272 10266 10270
intro 10271
mp 108 1205 6108
spec 98 0 1205
mp 98 1205 10274
intro 1205
intro 10276
gen 10277
mp 258 10275 10278
intro 10279
mp 261 10273 10280
intro 10281
gen 10282
mp 265 10272 10283
intro 10284
mp 249 3163 1205
mp 118 10286 5506
intro 10287
gen 10288
mp 251 10285 10289
intro 10290
imp 133 95
= 237 236
= 129 143
imp 10294 95
all 10295
imp 10296 95
= 236 6135
imp 10298 6539
imp 10297 10299
= 6135 237
imp 10301 615
imp 5570 10302
all 10303
spec 242 8 1205
spec 10304 20 10305
spec 10300 0 10306
imp 5478 95
imp 10308 6457
spec 222 20 1205
spec 10309 8 10310
mp 10292 10311 1205
mp 693 10307 10312
* 128 9
= 0 10314
refl 236
law 10316
subst 10315 236 237 1205 10317
mp 10293 10313 10318
subst 341 8 20 10319 5404
mp 40 1205 10320
intro 10321
= 6135 236
= 128 20
imp 10323 10324
imp 148 10325
* 143 209
= 10327 237
imp 10328 7163
imp 5484 10329
all 10330
spec 242 20 1205
spec 10331 8 10332
spec 10326 0 10333
mp 133 10334 1205
mp 238 10335 1205
mp 40 1205 10336
intro 10337
mp 10292 10322 10338
intro 10339
dne 10340
intro 10341
gen 10342
gen 10343
gen 10344
mp 246 10291 10345
intro 10346
= 4651 1
= 143 144
+ 143 1
= 0 10350
refl 6882
law 10352
subst 10351 6882 128 6884 10353
subst 10349 1 0 5426 10354
subst 9490 129 20 1205 10355
intro 10356
= 10208 1
+ 890 0
= 10359 1
imp 10360 207
spec 234 70 1205
spec 10361 0 10362
+ 890 8
= 10364 0
* 8 184
= 0 10366
mulS 0 8
law 10368
refl 4651
law 10370
subst 10367 4651 10208 10369 10371
subst 10365 4651 1 1205 10372
mp 10358 10363 10373
mp 207 10357 10374
intro 10375
+ 10314 4651
+ 10314 1
= 10377 10378
+ 0 10366
= 10380 2
= 10366 1
imp 10381 10382
* 20 278
+ 0 10384
= 10385 16
= 10384 8
imp 10386 10387
all 10388
spec 49 4651 1205
spec 10389 1 10390
spec 10383 10314 10391
* 143 184
+ 10393 10366
= 10394 0
* 129 9
* 9275 184
= 10397 0
* 20 9
* 128 184
= 10400 0
+ 10393 1
= 0 10402
add0 10314
law 10404
refl 10378
law 10406
subst 10403 10378 10314 10405 10407
= 0 10393
refl 10314
law 10410
subst 10409 10314 10399 1205 10411
subst 10401 10314 10378 10408 10412
* 0 184
= 10397 10414
refl 10396
law 10416
subst 10415 129 20 1205 10417
subst 10398 10399 10378 10413 10418
+ 897 128
+ 70 10420
+ 0 10421
= 0 10397
* 5158 3495
+ 8 143
* 10425 2761
= 10426 0
+ 0 70
+ 10428 10420
+ 8 890
+ 10430 0
+ 8 10359
= 10431 10432
spec 26 0 1205
spec 25 70 10434
spec 10433 10420 10435
* 0 3495
* 128 3495
+ 10437 10438
* 8 2761
* 143 2761
+ 10440 10441
= 10442 0
+ 10428 10438
+ 10430 10441
= 10445 10431
= 10441 0
+ 128 897
spec 8543 897 8544
+ 3548 164
+ 4276 162
= 10451 0
+ 128 164
+ 143 162
= 10454 144
refl 10453
law 10456
subst 10455 164 897 6170 10457
+ 0 162
= 10451 10459
refl 10450
law 10461
subst 10460 3548 128 4321 10462
subst 10452 10453 10448 10458 10463
* 143 266
+ 4276 475
= 10465 10466
* 439 11
+ 440 442
= 10468 10469
all 10470
spec 80 128 1205
spec 10471 57 10472
spec 10467 8 10473
subst 10447 10450 10448 10464 10474
subst 10447 10448 10420 10449 10475
refl 10444
law 10477
subst 10446 10438 10420 10476 10478
+ 0 10441
= 10442 10480
= 10440 0
+ 58 70
+ 2173 890
+ 0 890
= 10484 10485
refl 10483
law 10487
subst 10486 58 0 4577 10488
spec 4583 8 4585
subst 10482 10483 10428 10489 10490
refl 10439
law 10492
subst 10481 10437 10428 10491 10493
subst 10443 10444 10429 10479 10494
* 10425 0
+ 65 475
= 10496 10497
spec 86 0 1205
spec 85 128 10499
spec 10498 3495 10500
subst 10427 10439 10429 10495 10501
subst 10427 10429 10422 10436 10502
* 5158 9
* 10425 184
= 10505 10496
refl 10504
law 10507
subst 10506 9 3495 9818 10508
spec 8543 0 8544
subst 10415 129 5158 10510 10417
subst 10398 10504 10424 10509 10511
subst 10398 10424 10422 10503 10512
subst 10423 10396 10422 10513 10417
+ 10420 10428
+ 750 143
+ 10516 10430
= 10517 0
+ 70 128
+ 0 10519
+ 897 10520
+ 890 143
+ 8 10522
+ 750 10523
= 10524 0
+ 897 10519
+ 0 10526
+ 750 10522
+ 8 10528
= 10529 11
+ 750 10359
+ 750 0
+ 890 10532
= 10531 10533
+ 1312 11
+ 1312 0
+ 8 10536
= 10535 10537
all 10538
spec 37 897 1205
spec 10539 70 10540
spec 10534 128 10541
refl 10527
law 10543
subst 10530 10526 10421 10542 10544
+ 750 11
+ 8 10532
= 10546 10547
spec 10539 0 10540
spec 10548 10519 10549
subst 10525 10527 10422 10545 10550
+ 128 10428
+ 897 10552
+ 143 10430
+ 750 10554
= 10555 10532
= 10554 0
+ 128 70
+ 0 10558
+ 143 890
+ 8 10560
= 10561 11
spec 8543 70 8544
refl 10559
law 10564
subst 10562 10558 10519 10563 10565
+ 143 11
+ 8 144
= 10567 10568
+ 439 11
+ 8 4975
= 10570 10571
all 10572
spec 37 128 1205
spec 10573 0 10574
spec 10569 70 10575
subst 10557 10559 10520 10566 10576
refl 10553
law 10578
subst 10556 10552 10520 10577 10579
+ 10516 0
+ 750 144
= 10581 10582
+ 1312 8
+ 10584 0
= 10585 10535
all 10586
spec 26 897 1205
spec 10587 128 10588
spec 10583 10428 10589
subst 10518 10553 10521 10580 10590
subst 10518 10521 10422 10551 10591
+ 10420 4651
+ 10516 10366
= 10594 10581
= 10366 0
= 10366 65
subst 10597 9 3495 9818 10371
subst 10596 10437 10428 10491 10598
refl 10593
law 10600
subst 10595 4651 10428 10599 10601
= 10394 10380
= 10393 0
= 10393 475
subst 10605 9 3495 9818 10411
subst 10604 10438 10420 10476 10606
refl 10377
law 10608
subst 10603 10314 10420 10607 10609
subst 10395 10593 10515 10602 10610
subst 10395 10515 10422 10592 10611
subst 10395 10422 10396 10514 10612
subst 10395 10396 10378 10419 10613
mp 10379 10392 10614
mp 10348 10376 10615
mp 10324 1205 10616
intro 10617
gen 10618
mp 132 1205 10619
intro 10620
dne 10621
intro 10622
intro 10623
gen 10624
gen 10625
gen 10626
mp 243 10347 10627
intro 10628
+ 8 209
= 10630 1
= 209 1
imp 10631 10632
imp 233 10633
all 10634
= 2 1
imp 10636 2772
ind 233
mp 10637 10638 8055
= 12 1
nz 11
law 10641
s 21
= 10643 0
+ 20 9
= 0 10645
addS 8 0
law 10647
refl 10630
law 10649
subst 10646 10630 12 10648 10650
subst 10644 10630 1 1205 10651
mp 10640 10642 10652
intro 10653
dne 10654
intro 10655
intro 10656
gen 10657
mp 10635 10639 10658
gen 10659
mp 235 10629 10660
intro 10661
= 185 20
imp 10663 95
all 10664
imp 10665 95
spec 197 8 1205
spec 9837 0 9838
spec 6492 8 10668
imp 617 6490
imp 137 10670
spec 226 8 1205
spec 10671 0 10672
mp 124 10673 1205
mp 203 10674 1205
mp 202 10669 10675
mp 220 10676 1205
mp 10666 10667 10677
intro 10678
dne 10679
intro 10680
intro 10681
gen 10682
gen 10683
mp 231 10662 10684
intro 10685
mp 208 10267 1205
= 574 128
imp 10688 95
all 10689
imp 10690 95
spec 10689 0 1205
+ 573 8
= 10693 0
= 0 149
refl 151
law 10696
subst 10695 151 20 1205 10697
subst 316 20 151 10698 8087
= 10693 144
+ 57 5158
+ 128 209
+ 143 9
= 0 10703
= 10703 0
+ 128 266
+ 143 3495
= 10707 0
+ 57 129
+ 57 9275
= 10710 266
refl 10709
law 10712
subst 10711 129 5158 10510 10713
+ 143 266
+ 57 144
= 10715 10716
spec 10573 57 10574
spec 10717 0 10718
subst 10708 10709 10701 10714 10719
= 10703 144
refl 10702
law 10722
subst 10721 209 266 4647 10723
subst 10705 10706 10701 10720 10724
subst 10704 10702 10701 10725 10723
+ 2710 0
+ 57 143
+ 10728 8
= 10729 0
+ 10728 0
= 10731 10716
spec 4558 128 4559
spec 10732 0 10733
subst 10730 10709 10701 10714 10734
= 10693 16
= 573 0
spec 8543 57 8544
= 0 9781
= 9781 0
s 6882
s 10350
= 10742 209
refl 10741
law 10744
subst 10743 6882 128 6884 10745
addS 128 1
law 10747
subst 10740 10741 278 10746 10748
refl 9769
law 10750
subst 10739 9769 278 10749 10751
subst 10737 9769 2710 10738 10752
refl 595
law 10754
subst 10736 278 2710 10753 10755
subst 10694 10727 10701 10735 10756
subst 10694 10701 10702 10726 10757
subst 10700 209 8 9949 10758
subst 10694 151 20 10699 10759
mp 6483 10692 10760
intro 10761
mp 10691 1205 10762
intro 10763
gen 10764
mp 212 10687 10765
intro 10766
dne 10767
mp 6486 1205 10768
intro 10769
= 128 129
= 0 6882
add0 20
law 10773
refl 9806
law 10775
subst 10772 9806 20 10774 10776
subst 10771 1 0 5426 10777
subst 3991 28 8 1205 10778
mp 40 1205 10779
intro 10780
dne 10781
mp 6486 1205 10782
intro 10783
mp 208 10770 10784
intro 10785
dne 10786
mp 6486 1205 10787
intro 10788
gen 10789
mp 123 1205 10790
intro 10791
dne 10792
intro 10793
intro 10794
gen 10795
gen 10796
mp 227 10686 10797
intro 10798
= 11 184
imp 10800 95
all 10801
imp 10802 95
imp 914 10803
all 10804
imp 222 10805
all 10806
imp 118 95
imp 10808 249
all 10809
ind 222
mp 118 1205 5506
intro 10812
dne 10813
intro 10814
gen 10815
mp 10810 10811 10816
= 11 573
imp 10818 95
all 10819
imp 10820 95
spec 191 0 1205
spec 190 20 10822
spec 10309 0 1205
imp 5478 7383
spec 191 20 1205
spec 10825 0 10826
mp 137 10827 1205
subst 7359 209 8 9949 10828
mp 6486 1205 10829
intro 10830
mp 3158 10824 10831
mp 5383 10823 10832
subst 10821 209 8 9949 10833
mp 6390 1205 10834
intro 10835
gen 10836
mp 212 10687 10837
intro 10838
dne 10839
mp 10803 1205 10840
intro 10841
= 11 278
imp 10843 95
all 10844
imp 10845 95
spec 118 9 1205
subst 10846 1 0 5426 10847
mp 10803 1205 10848
intro 10849
mp 208 10842 10850
intro 10851
dne 10852
intro 10853
gen 10854
intro 10855
gen 10856
mp 10807 10817 10857
mp 223 10799 10858
intro 10859
imp 10632 95
= 9 209
imp 10862 95
all 10863
imp 10864 95
imp 10861 10865
imp 214 10866
all 10867
imp 2772 95
= 1 209
imp 10870 95
all 10871
imp 10872 95
imp 10869 10873
ind 214
mp 2772 1205 2778
intro 10876
dne 10877
intro 10878
mp 10874 10875 10879
= 209 209
spec 10863 0 1205
mp 10881 10882 3511
intro 10883
intro 10884
intro 10885
gen 10886
mp 10868 10880 10887
mp 215 10860 10888
intro 10889
mp 202 10669 1205
spec 126 0 1205
spec 125 8 10892
subst 341 8 0 1205 5404
mp 5402 10893 10894
mp 220 10891 10895
mp 10666 10667 10896
intro 10897
intro 10898
gen 10899
gen 10900
mp 206 10890 10901
intro 10902
nz 0
law 10904
= 10630 4008
+ 0 9
= 10907 2
= 9 1
imp 10908 10909
+ 0 184
= 10911 16
= 184 8
imp 10912 10913
all 10914
spec 49 209 1205
spec 10915 1 10916
spec 10910 8 10917
= 10645 0
+ 184 8
= 10920 0
= 0 9806
refl 4008
law 10923
subst 10922 4008 8 4010 10924
subst 10921 8 4008 10925 1205
+ 57 16
= 0 10920
+ 2761 8
= 10929 0
+ 57 21
= 10931 266
refl 4556
law 10933
subst 10932 11 16 9364 10934
+ 2761 0
+ 57 28
= 10936 10937
spec 4558 8 4559
spec 10938 0 10939
subst 10930 4556 10927 10935 10940
= 10920 16
refl 10
law 10943
subst 10942 9 3495 9818 10944
subst 10921 4555 10927 10941 10945
subst 10928 10 10927 10946 10944
+ 8 266
+ 20 3495
= 10949 0
+ 20 266
= 10951 10937
+ 128 11
+ 8 129
= 10953 10954
all 10955
spec 37 8 1205
spec 10956 57 10957
spec 10952 0 10958
subst 10950 4556 10927 10935 10959
= 10645 28
subst 10961 209 266 4647 10650
subst 10919 10948 10927 10960 10962
subst 10919 10927 10 10947 10963
subst 10919 10 4008 10926 10964
mp 10906 10918 10965
mp 10632 10905 10966
mp 95 1205 10967
intro 10968
gen 10969
mp 195 1205 10970
intro 10971
dne 10972
intro 10973
gen 10974
mp 198 10903 10975
intro 10976
spec 7414 0 1205
+ 278 8
= 10979 209
= 0 151
refl 28
law 10982
subst 10981 28 8 1205 10983
subst 341 8 28 10984 5404
= 10979 0
+ 57 45
s 28
s 151
= 0 10989
= 10989 0
+ 45 57
+ 8901 57
= 10993 0
+ 0 2761
= 10948 4556
spec 37 0 1205
spec 36 57 10997
spec 10996 20 10998
+ 0 3186
+ 8 9769
= 11001 11
spec 8936 57 8937
refl 11000
law 11004
subst 11002 3186 2761 11003 11005
+ 8901 0
= 11007 10954
spec 25 20 10434
spec 11008 57 11009
subst 10994 11000 10995 11006 11010
subst 10994 10995 10987 10999 11011
s 45
= 0 10993
+ 45 1
s 11015
+ 8901 1
s 11017
= 11018 209
add0 45
law 11020
refl 11016
law 11022
subst 11019 11015 45 11021 11023
addS 45 1
law 11025
subst 10994 11016 11013 11024 11026
refl 10992
law 11028
subst 11014 10992 11013 11027 11029
= 10989 209
refl 10988
law 11032
subst 11031 28 45 8938 11033
subst 10991 11013 10992 11030 11034
subst 10991 10992 10987 11012 11035
subst 10990 10988 10987 11036 11033
+ 2710 8
= 11038 0
+ 57 151
= 11040 266
refl 10937
law 11042
subst 11041 28 45 8938 11043
= 10727 10709
spec 4558 20 4559
spec 11045 0 11046
subst 11039 10937 10987 11044 11047
= 10979 16
= 278 0
= 0 9769
= 9769 0
= 10741 209
refl 9807
law 11054
subst 11053 9806 20 10774 11055
addS 20 1
law 11057
subst 11052 9807 184 11056 11058
refl 3186
law 11060
subst 11051 3186 184 11059 11061
subst 11050 3186 2761 11003 11062
refl 185
law 11064
subst 11049 184 2761 11063 11065
subst 10986 10936 10987 11048 11066
subst 10986 10987 10988 11037 11067
subst 10980 28 8 10985 11068
mp 186 10978 11069
intro 11070
mp 7416 1205 11071
intro 11072
gen 11073
mp 123 1205 11074
intro 11075
dne 11076
intro 11077
gen 11078
gen 11079
mp 192 10977 11080
intro 11081
spec 146 0 1205
+ 129 8
= 11084 21
= 9392 129
= 9275 128
imp 11086 11087
+ 439 20
+ 11089 0
= 11090 11
= 11089 8
imp 11091 11092
all 11093
spec 43 129 1205
spec 11094 20 11095
spec 11088 8 11096
+ 9275 20
= 11098 0
+ 0 8901
+ 149 8
= 0 11101
= 11101 0
+ 9194 8
= 11104 0
+ 8 5158
spec 10956 0 10957
spec 35 128 11107
+ 20 9275
= 11109 28
refl 10954
law 11111
subst 11110 129 5158 10510 11112
+ 9194 0
+ 20 144
= 11114 11115
= 175 10953
all 11117
spec 26 8 1205
spec 11118 128 11119
spec 11116 0 11120
subst 11105 10954 11106 11113 11121
subst 11105 11106 11100 11108 11122
= 11101 16
refl 175
law 11125
subst 11124 151 8901 9219 11126
subst 11103 11007 11100 11123 11127
subst 11102 175 11100 11128 11126
+ 5158 8
+ 10425 20
= 11131 0
+ 0 151
+ 8 149
= 11134 11
refl 11133
law 11136
subst 11135 151 8901 9219 11137
+ 10425 0
= 11139 10568
spec 25 128 10434
spec 11140 8 11141
subst 11132 11133 11100 11138 11142
= 11098 45
refl 11084
law 11145
subst 11144 129 5158 10510 11146
subst 11099 11130 11100 11143 11147
subst 11099 11100 175 11129 11148
subst 11099 175 21 1205 11149
mp 11085 11097 11150
mp 130 11083 11151
intro 11152
mp 148 1205 11153
intro 11154
gen 11155
mp 178 1205 11156
intro 11157
dne 11158
intro 11159
gen 11160
gen 11161
gen 11162
mp 183 11082 11163
intro 11164
+ 970 0
= 11166 162
imp 11167 95
all 11168
imp 11169 95
+ 1317 0
= 11171 970
imp 11172 95
all 11173
imp 11174 95
+ 897 475
+ 970 11176
= 11177 162
spec 11173 11176 1205
+ 750 70
+ 1317 11180
= 11181 4862
+ 731 20
= 0 11183
refl 9402
law 11185
subst 11184 9402 143 1205 11186
subst 6952 143 9402 11187 7542
* 11183 8
+ 750 11189
+ 1317 11190
* 11183 0
= 11191 11192
= 0 9275
refl 129
law 11195
subst 11194 129 20 1205 11196
subst 316 20 129 11197 8087
= 11191 0
+ 897 1312
+ 1335 11200
+ 70 11201
* 9402 129
* 11183 9275
= 0 11204
= 11204 0
+ 8 439
* 11207 5158
+ 20 731
* 11209 10425
= 11210 0
+ 70 897
+ 1335 1312
+ 11212 11213
+ 890 750
+ 1593 1315
+ 11215 11216
= 11217 0
+ 897 11213
+ 70 11219
+ 750 11216
+ 890 11221
= 11222 10359
+ 750 4996
+ 1593 10532
= 11224 11225
spec 10539 1335 10540
spec 11226 1312 11227
refl 11220
law 11229
subst 11223 11219 11201 11228 11230
+ 11215 0
= 11232 10533
+ 755 8
+ 11234 0
+ 755 11
= 11235 11236
all 11237
spec 26 70 1205
spec 11238 897 11239
spec 11233 11213 11240
subst 11218 11220 11202 11231 11241
* 8 5158
* 439 5158
+ 11243 11244
* 20 10425
* 731 10425
+ 11246 11247
= 11248 0
+ 11212 11244
+ 11215 11247
= 11251 11232
= 11247 0
+ 442 970
+ 1386 1317
= 11255 0
+ 1335 970
+ 1593 1317
= 11258 4996
refl 11257
law 11260
subst 11259 970 1312 1322 11261
= 11255 4767
refl 11254
law 11264
subst 11263 442 1335 1596 11265
subst 11256 11257 11213 11262 11266
* 731 11
+ 1386 939
= 11268 11269
spec 4830 0 4831
spec 11270 128 11271
subst 11253 11254 11213 11267 11272
refl 11250
law 11274
subst 11252 11244 11213 11273 11275
+ 0 11247
= 11248 11277
= 11246 0
+ 65 897
+ 75 750
+ 0 750
= 11281 11282
refl 11280
law 11284
subst 11283 65 70 1709 11285
* 128 11
+ 164 322
= 11287 11288
all 11289
spec 80 8 1205
spec 11290 0 11291
spec 78 128 11292
subst 11279 11280 11212 11286 11293
refl 11245
law 11295
subst 11278 11243 11212 11294 11296
subst 11249 11250 11214 11276 11297
* 11209 0
+ 76 939
= 11299 11300
* 151 0
+ 322 65
= 11302 11303
all 11304
spec 86 8 1205
spec 11305 439 11306
spec 11301 5158 11307
subst 11211 11245 11214 11298 11308
subst 11211 11214 11202 11242 11309
* 11207 129
* 11209 9275
= 11312 11299
refl 11311
law 11314
subst 11313 129 5158 10510 11315
* 0 9275
= 11204 11317
spec 9003 8 9004
refl 11203
law 11320
subst 11318 9402 11207 11319 11321
subst 11206 11311 11208 11316 11322
subst 11206 11208 11202 11310 11323
subst 11205 11203 11202 11324 11321
+ 1335 897
+ 70 11326
+ 1312 11327
+ 1593 750
+ 890 11329
+ 1315 11330
= 11331 0
+ 1312 11326
+ 70 11333
+ 1315 11329
+ 890 11335
= 11336 10359
= 11335 0
+ 1312 897
+ 1335 11339
+ 1315 750
+ 1593 11341
= 11342 4996
+ 1315 0
+ 0 1315
= 11344 11345
spec 18 1312 1205
spec 11346 897 11347
refl 11340
law 11349
subst 11343 11339 11200 11348 11350
+ 1315 4996
+ 1593 11344
= 11352 11353
+ 5998 11
+ 5998 0
+ 8 11356
= 11355 11357
all 11358
spec 37 1312 1205
spec 11359 1335 11360
spec 11354 897 11361
subst 11338 11340 11201 11351 11362
refl 11334
law 11364
subst 11337 11333 11201 11363 11365
+ 1315 10359
+ 890 11344
= 11367 11368
spec 11359 70 11360
spec 11369 11326 11370
subst 11332 11334 11202 11366 11371
* 9402 0
+ 897 11373
+ 1312 11374
+ 1315 11190
= 11376 11344
= 11190 0
+ 70 1335
+ 897 11379
+ 890 1593
+ 750 11381
= 11382 0
+ 897 1335
+ 70 11384
+ 750 1593
+ 890 11386
= 11387 10359
= 10532 11282
spec 18 897 1205
spec 11389 1335 11390
refl 11385
law 11392
subst 11388 11384 11326 11391 11393
spec 10534 1335 10541
subst 11383 11385 11327 11394 11395
= 11190 10532
= 11189 0
* 11207 0
* 11209 8
= 11400 0
+ 65 442
+ 75 1386
= 11403 0
+ 70 442
+ 890 1386
= 11406 10359
refl 11405
law 11408
subst 11407 442 1335 1596 11409
= 11403 9635
refl 11402
law 11412
subst 11411 65 70 1709 11413
subst 11404 11405 11379 11410 11414
spec 11301 0 11307
subst 11401 11402 11379 11415 11416
= 11189 70
refl 11373
law 11419
subst 11418 9402 11207 11319 11420
subst 11398 11399 11379 11417 11421
refl 11374
law 11423
subst 11397 11373 11379 11422 11424
subst 11378 11380 11327 11396 11425
refl 11375
law 11427
subst 11377 11374 11327 11426 11428
+ 0 11190
= 11191 11430
+ 970 11374
refl 11432
law 11433
subst 11431 970 1312 1322 11434
subst 11199 11375 11328 11429 11435
subst 11199 11328 11202 11372 11436
subst 11199 11202 11203 11325 11437
subst 11193 129 20 11198 11438
subst 11182 9402 143 11188 11439
mp 11178 11179 11440
intro 11441
mp 11175 1205 11442
intro 11443
gen 11444
mp 132 1205 11445
intro 11446
dne 11447
mp 11170 1205 11448
intro 11449
gen 11450
mp 147 1205 11451
intro 11452
dne 11453
intro 11454
intro 11455
gen 11456
gen 11457
gen 11458
gen 11459
mp 174 11165 11460
intro 11461
+ 439 128
+ 11463 0
= 11464 149
imp 11465 95
all 11466
imp 11467 95
+ 731 143
+ 11469 0
= 11470 11463
imp 11471 95
all 11472
imp 11473 95
+ 11463 11
= 11475 149
spec 11472 11 1205
+ 11469 21
= 11478 5158
+ 11183 0
= 11478 11480
= 11478 0
+ 128 439
+ 8 11483
+ 0 11484
+ 9402 129
+ 11183 9275
= 0 11487
= 11487 0
+ 11207 5158
+ 11209 10425
= 11491 0
+ 0 11483
+ 8 11493
spec 35 11483 11107
+ 439 5158
+ 8 11496
+ 731 10425
+ 20 11498
= 11499 28
= 11498 0
+ 0 11463
+ 8 11469
= 11503 11
spec 9003 128 9004
refl 11502
law 11506
subst 11504 11463 11483 11505 11507
+ 1099 11
+ 8 5024
= 11509 11510
all 11511
spec 37 439 1205
spec 11512 0 11513
spec 5075 128 11514
subst 11501 11502 11493 11508 11515
refl 11497
law 11517
subst 11500 11496 11493 11516 11518
+ 11209 0
+ 20 5073
= 11520 11521
spec 11118 439 11119
spec 11522 5158 11523
subst 11492 11497 11494 11519 11524
subst 11492 11494 11485 11495 11525
+ 11207 129
+ 11209 9275
= 11528 11520
refl 11527
law 11530
subst 11529 129 5158 10510 11531
+ 0 9275
= 11487 11533
refl 11486
law 11535
subst 11534 9402 11207 11319 11536
subst 11489 11527 11490 11532 11537
subst 11489 11490 11485 11526 11538
subst 11488 11486 11485 11539 11536
+ 11483 16
+ 143 731
+ 11542 5152
= 11543 0
+ 0 11207
+ 128 11545
+ 8 11209
+ 143 11547
= 11548 0
+ 128 11207
+ 0 11550
+ 143 11209
+ 8 11552
= 11553 11
+ 143 28
= 11555 11115
spec 10573 8 10574
spec 11556 439 11557
refl 11551
law 11559
subst 11554 11550 11484 11558 11560
spec 10569 11207 10575
subst 11549 11551 11485 11561 11562
+ 439 16
+ 128 11564
+ 731 5152
+ 143 11566
= 11567 144
= 11566 0
+ 0 9402
+ 8 11183
= 11571 11
refl 11570
law 11573
subst 11572 9402 11207 11319 11574
spec 5075 8 11514
subst 11569 11570 11545 11575 11576
refl 11565
law 11578
subst 11568 11564 11545 11577 11579
+ 11542 0
+ 143 5073
= 11581 11582
= 9403 10570
all 11584
spec 26 128 1205
spec 11585 439 11586
spec 11583 16 11587
subst 11544 11565 11546 11580 11588
subst 11544 11546 11485 11563 11589
+ 11483 11
+ 11542 21
= 11592 11581
refl 11591
law 11594
subst 11593 11 16 9364 11595
+ 0 21
= 11478 11597
refl 11475
law 11599
subst 11598 11463 11483 11505 11600
subst 11482 11591 11541 11596 11601
subst 11482 11541 11485 11590 11602
subst 11482 11485 11486 11540 11603
subst 11481 129 20 11198 11604
subst 11479 9402 143 11188 11605
mp 11476 11477 11606
intro 11607
mp 11474 1205 11608
intro 11609
gen 11610
mp 132 1205 11611
intro 11612
dne 11613
mp 11468 1205 11614
intro 11615
gen 11616
mp 147 1205 11617
intro 11618
dne 11619
intro 11620
intro 11621
gen 11622
gen 11623
gen 11624
gen 11625
mp 161 11462 11626
intro 11627
= 10567 20
spec 5614 11 1205
+ 439 21
= 11631 0
= 11631 16
= 0 11089
refl 9275
law 11635
subst 11634 9275 128 1205 11636
subst 4309 128 9275 11637 4311
+ 0 10425
+ 11089 8
= 0 11640
= 11640 0
+ 20 439
+ 11643 8
= 11644 0
+ 8 4836
spec 35 143 11107
+ 20 9402
= 11648 28
spec 4977 0 4978
refl 10568
law 11651
subst 11649 144 4836 11650 11652
+ 11643 0
+ 20 4975
= 11654 11655
spec 11118 143 11119
spec 11656 0 11657
subst 11645 10568 11646 11653 11658
subst 11645 11646 11639 11647 11659
= 11640 16
spec 4977 8 4978
refl 9392
law 11663
subst 11661 9275 10425 11662 11664
subst 11642 11139 11639 11660 11665
subst 11641 9392 11639 11666 11664
+ 143 16
+ 439 5152
= 11669 0
+ 8 11089
= 11671 11
refl 11533
law 11673
subst 11672 9275 10425 11662 11674
spec 5076 0 5077
spec 10572 8 11676
subst 11670 11533 11639 11675 11677
= 11631 4975
refl 10567
law 11680
subst 11679 11 16 9364 11681
subst 11632 11668 11639 11678 11682
subst 11632 11639 9392 11667 11683
subst 11633 9275 128 11638 11684
subst 11632 129 20 11198 11685
mp 11629 11630 11686
intro 11687
mp 5616 1205 11688
intro 11689
gen 11690
mp 132 1205 11691
intro 11692
dne 11693
mp 5570 1205 11694
intro 11695
gen 11696
mp 132 1205 11697
intro 11698
dne 11699
intro 11700
intro 11701
gen 11702
gen 11703
gen 11704
mp 142 11628 11705
intro 11706
= 4008 0
spec 122 1 1205
= 9806 0
subst 11710 8 0 1205 4010
mp 11708 11709 11711
intro 11712
intro 11713
gen 11714
gen 11715
mp 127 11707 11716
intro 11717
spec 116 0 1205
mp 6 11719 5133
intro 11720
gen 11721
mp 119 11718 11722
intro 11723
spec 111 1 1205
mp 3 11725 2599
intro 11726
gen 11727
mp 114 11724 11728
intro 11729
spec 106 1 1205
mul0 0
law 11732
mp 52 11731 11733
intro 11734
gen 11735
mp 109 11730 11736
intro 11737
spec 101 0 1205
mp 62 11739 2601
intro 11740
gen 11741
mp 104 11738 11742
intro 11743
spec 96 57 1205
mp 59 11745 4577
intro 11746
gen 11747
mp 99 11744 11748
intro 11749
* 75 209
* 20 237
= 11751 11752
imp 90 11753
all 11754
* 65 1
* 8 51
= 11756 11757
ind 90
* 75 1
= 11760 0
= 5521 76
= 0 8041
refl 51
law 11764
subst 11763 51 1 11733 11765
refl 8041
law 11767
subst 11762 1 51 11766 11768
= 0 5521
mul0 8
law 11771
subst 11770 8041 1 11772 11768
subst 2752 8041 11757 11769 11773
mul0 65
law 11775
subst 11761 1 11757 11774 11776
mp 11758 11759 11777
* 542 9
= 11779 0
+ 88 75
* 542 8
+ 11782 542
= 11783 0
+ 89 75
* 128 75
+ 11786 542
= 11787 0
+ 65 8
* 20 11789
+ 75 20
* 128 11791
= 11792 322
= 0 10399
mulS 8 0
law 11795
refl 237
law 11797
subst 11794 237 11789 11796 11798
refl 11790
law 11800
subst 11793 11789 237 11799 11801
= 0 11792
* 128 301
+ 11786 322
= 11804 11805
* 143 11
+ 473 475
= 11807 11808
all 11809
spec 80 20 1205
spec 11810 65 11811
spec 11806 8 11812
subst 11803 11790 11785 11813 11801
subst 11788 11790 11752 11802 11814
+ 0 542
= 11783 11816
refl 11781
law 11818
subst 11817 88 89 1205 11819
subst 11784 11785 11752 11815 11820
mulS 75 0
law 11822
subst 11780 11781 11752 11821 11823
intro 11824
gen 11825
mp 11755 11778 11826
gen 11827
gen 11828
mp 93 11750 11829
intro 11830
* 918 8
= 11832 0
* 0 21
* 8 918
= 11835 0
+ 1706 70
+ 897 890
= 11838 0
+ 76 70
+ 164 890
= 11841 4747
spec 71 8 3029
refl 11840
law 11844
subst 11842 70 65 11843 11845
= 11838 10485
spec 71 20 3029
refl 11837
law 11849
subst 11847 1706 76 11848 11850
subst 11839 11840 83 11846 11851
* 8 129
+ 897 65
= 11853 11854
spec 79 20 4584
spec 11855 8 11856
subst 11836 11837 83 11852 11857
* 918 0
* 0 918
= 11859 11860
spec 72 21 1205
spec 11861 0 11862
subst 11833 11834 83 11858 11863
gen 11864
gen 11865
gen 11866
mp 87 11831 11867
intro 11868
* 20 10630
+ 75 236
= 11870 11871
imp 78 11872
all 11873
* 8 2
+ 65 8041
= 11875 11876
ind 78
* 20 4008
= 11879 0
= 75 0
+ 65 1
+ 75 1
= 11883 301
refl 11882
law 11885
subst 11884 1 8041 11773 11886
= 0 11883
add0 65
law 11889
subst 11888 11882 65 11890 11886
subst 11881 11882 11876 11887 11891
= 11879 76
refl 11875
law 11894
subst 11893 2 0 2599 11895
subst 11880 65 11876 11892 11896
mp 11877 11878 11897
* 128 10645
= 11899 0
* 20 12
* 128 10643
= 11902 0
+ 74 20
* 128 21
+ 11905 128
= 11906 0
+ 77 20
+ 542 164
+ 11909 128
= 11910 0
+ 76 20
+ 75 11912
+ 164 128
+ 542 11914
= 11915 543
mulS 20 0
law 11917
subst 10315 236 11912 11918 10317
refl 11913
law 11920
subst 11916 11912 236 11919 11921
+ 11909 0
+ 542 4747
= 11923 11924
+ 7144 0
+ 600 11
= 11926 11927
all 11928
spec 26 75 1205
spec 11929 76 11930
spec 11925 20 11931
subst 11911 11913 11871 11922 11932
= 11906 5158
refl 11904
law 11935
subst 11934 74 77 1205 11936
subst 11907 11908 11871 11933 11937
mulS 20 11
law 11939
subst 11903 11904 11871 11938 11940
= 11899 322
refl 11870
law 11943
subst 11942 10630 12 10648 11944
subst 11900 11901 11871 11941 11945
intro 11946
gen 11947
mp 11874 11898 11948
gen 11949
gen 11950
mp 81 11869 11951
intro 11952
* 209 8
= 237 11954
imp 71 11955
all 11956
= 51 54
ind 71
= 8041 0
subst 5444 54 1 4022 5446
subst 11960 1 54 11961 11733
mp 11958 11959 11962
= 10399 0
= 11791 0
+ 70 8
* 9 20
= 0 11967
spec 68 0 1205
spec 67 8 11969
refl 11954
law 11971
subst 11968 11954 11966 11970 11972
= 11791 45
refl 11789
law 11975
subst 11974 65 70 1205 11976
subst 11965 11966 11954 11973 11977
subst 11964 11789 11954 11978 11796
intro 11979
gen 11980
mp 11957 11963 11981
gen 11982
mp 73 11953 11983
intro 11984
* 9 209
+ 237 209
= 11986 11987
imp 67 11988
all 11989
+ 51 1
= 10083 11991
ind 67
= 10087 0
+ 8041 1
= 0 11995
add0 51
law 11997
refl 11991
law 11999
subst 11996 11991 51 11998 12000
subst 2752 51 11991 12001 11766
subst 11994 1 11991 12002 10091
mp 11992 11993 12003
* 184 9
= 12005 0
+ 7429 184
= 12007 0
+ 66 9
+ 75 8
+ 12010 184
= 12011 0
+ 66 8
s 12013
+ 12010 20
s 12015
= 12016 0
+ 11789 0
s 12018
+ 11791 8
s 12020
= 12021 0
+ 11789 209
+ 11791 9
= 12024 10907
refl 12023
law 12026
subst 12025 11789 237 11799 12027
= 0 12024
addS 11789 0
law 12030
subst 12029 12023 12019 12031 12027
subst 12022 12023 11987 12028 12032
= 12016 209
+ 12010 0
+ 301 8
= 12035 12036
+ 7081 0
+ 543 8
= 12038 12039
all 12040
spec 32 65 1205
spec 12041 0 12042
spec 12037 8 12043
refl 12014
law 12045
subst 12034 12013 12018 12044 12046
subst 12017 12019 11987 12033 12047
addS 66 8
law 12049
subst 12012 12014 11987 12048 12050
= 12007 10911
subst 12052 64 66 1205 10218
subst 12008 12009 11987 12051 12053
mulS 9 0
law 12055
subst 12006 10216 11987 12054 12056
intro 12057
gen 12058
mp 11990 12004 12059
gen 12060
mp 69 11985 12061
intro 12062
* 57 209
= 12064 209
imp 62 12065
all 12066
ind 62
mul0 57
law 12069
mp 2614 12068 12070
* 57 9
= 12072 0
= 3314 0
s 2511
s 2582
= 12076 0
s 61
s 2581
= 12079 209
refl 12078
law 12081
subst 12080 61 0 1205 12082
= 12076 209
add0 61
law 12085
refl 12075
law 12087
subst 12084 2511 61 12086 12088
subst 12077 12078 209 12083 12089
addS 61 1
law 12091
subst 12074 12075 209 12090 12092
mulS 57 0
law 12094
subst 12073 3225 209 12093 12095
intro 12096
gen 12097
mp 12067 12071 12098
mp 63 12063 12099
intro 12100
= 2173 0
+ 51 0
+ 8041 8
= 12104 0
= 12104 16
refl 12103
law 12107
subst 12106 51 1 11733 12108
subst 12105 5 0 5133 12109
mulS 0 1
law 12111
subst 12102 12103 0 12110 12112
gen 12113
mp 60 12101 12114
intro 12115
* 1 209
= 12117 1
imp 55 12118
all 12119
ind 55
mul0 1
law 12122
mp 3849 12121 12123
* 1 9
= 12125 0
= 2939 0
add0 54
law 12128
subst 12127 54 1 1205 12129
mulS 1 0
law 12131
subst 12126 2693 1 12130 12132
intro 12133
gen 12134
mp 12120 12124 12135
mp 56 12116 12136
intro 12137
gen 11733
mp 53 12138 12139
intro 12140
= 129 28
imp 12142 10324
= 144 11
imp 12144 7163
all 12145
spec 43 20 1205
spec 12146 8 12147
spec 12143 0 12148
= 151 0
= 8901 0
spec 17 8 4635
subst 12151 16 11 12152 1205
subst 12150 45 11 12153 8938
mp 39 12149 12154
intro 12155
gen 12156
gen 12157
gen 12158
mp 50 12141 12159
intro 12160
+ 20 209
= 12162 10630
imp 12163 40
imp 41 12164
all 12165
= 4008 2
imp 12167 120
ind 41
subst 11710 2 0 2599 1205
subst 616 4008 0 12170 10925
intro 12171
mp 12168 12169 12172
= 10988 12
inj 28 11
law 12175
+ 128 9
= 12177 0
subst 12178 10630 12 10648 1205
= 0 12177
addS 20 0
law 12181
refl 12162
law 12183
subst 12180 12162 10988 12182 12184
subst 10991 12162 12 12179 12185
mp 12174 12176 12186
mp 39 1205 12187
intro 12188
intro 12189
gen 12190
mp 12166 12173 12191
gen 12192
gen 12193
mp 44 12161 12194
intro 12195
+ 128 21
= 12197 0
+ 918 8
= 12199 0
+ 5152 0
+ 5153 0
+ 20 129
= 12202 12203
spec 11118 20 11119
spec 12204 0 12205
= 12199 16
spec 8936 8 8937
refl 22
law 12209
subst 12207 21 5152 12208 12210
subst 12200 12201 34 12206 12211
= 0 12199
+ 128 28
= 3450 12214
= 9392 10567
all 12216
spec 26 20 1205
spec 12217 8 12218
spec 12215 0 12219
subst 12213 22 23 12220 12210
subst 12198 22 34 12212 12221
gen 12222
gen 12223
gen 12224
mp 38 12196 12225
intro 12226
+ 20 16
+ 151 20
= 0 12229
spec 12217 0 12218
spec 11117 8 12231
refl 29
law 12233
subst 12230 29 12228 12232 12234
= 12197 129
refl 23
law 12237
subst 12236 11 16 9364 12238
subst 12198 12228 29 12235 12239
subst 12200 23 29 12240 12220
gen 12241
gen 12242
gen 12243
mp 33 12227 12244
intro 12245
+ 21 209
+ 20 10630
= 12247 12248
imp 24 12249
all 12250
+ 11 1
+ 8 2
= 12252 12253
ind 24
+ 21 1
= 12256 0
= 21 28
= 0 4008
refl 2
law 12260
subst 12259 2 0 2599 12261
refl 11
law 12263
subst 12258 0 2 12262 12264
add0 11
law 12266
subst 12257 11 12253 12265 12267
mp 12254 12255 12268
+ 918 9
= 12270 0
s 22
s 12199
= 12273 0
s 23
s 12197
= 12276 0
+ 20 12
+ 128 10643
= 12279 129
refl 12278
law 12281
subst 12280 12 10630 10651 12282
= 0 12279
addS 20 11
law 12285
subst 12284 12278 12275 12286 12282
subst 12277 12278 12248 12283 12287
= 12273 209
refl 12272
law 12290
subst 12289 22 23 1205 12291
subst 12274 12275 12248 12288 12292
addS 21 0
law 12294
subst 12271 12272 12248 12293 12295
intro 12296
gen 12297
mp 12251 12269 12298
gen 12299
gen 12300
mp 27 12246 12301
intro 12302
+ 209 8
= 10630 12304
imp 17 12305
all 12306
= 2 5
ind 17
= 0 3059
refl 5
law 12311
subst 12310 5 0 5133 12312
subst 11708 0 5 12313 2599
mp 12308 12309 12314
s 16
+ 9 20
= 0 12317
spec 14 0 1205
spec 13 8 12319
refl 12304
law 12321
subst 12318 12304 12316 12320 12322
= 10643 209
refl 12
law 12325
subst 12324 11 16 1205 12326
subst 10644 12316 12304 12323 12327
subst 10919 12 12304 12328 10648
intro 12329
gen 12330
mp 12307 12315 12331
gen 12332
mp 19 12303 12333
intro 12334
+ 9 209
s 10630
= 12336 12337
imp 13 12338
all 12339
+ 209 1
= 12341 4637
ind 13
+ 9 1
= 12344 0
subst 10862 0 2 12262 3511
add0 209
law 12347
subst 12345 209 4637 12346 12348
mp 12342 12343 12349
+ 184 9
= 12351 0
s 10
s 10920
= 12354 0
s 12
s 10643
= 12357 209
refl 12356
law 12359
subst 12358 12 10630 10651 12360
= 12354 209
refl 12353
law 12363
subst 12362 10 12 1205 12364
subst 12355 12356 12337 12361 12365
addS 9 0
law 12367
subst 12352 12353 12337 12366 12368
intro 12369
gen 12370
mp 12340 12350 12371
gen 12372
mp 15 12335 12373
intro 12374
+ 1 209
= 12376 209
imp 6 12377
all 12378
ind 6
mp 2514 12380 3903
+ 1 9
= 12382 0
= 3167 209
refl 3216
law 12385
subst 12384 5 0 1205 12386
addS 1 0
law 12388
subst 12383 3216 209 12387 12389
intro 12390
gen 12391
mp 12379 12381 12392
mp 7 12375 12393
intro 12394
gen 2599
mp 4 12395 12396"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 19
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 19 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((((n0 * n1) + (n0 * n1)) + n2) = 0) → False)) → False) → (n0 = 0))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((n0 * n0) + n1) = (n0 * n0)) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ (n0 * n0)) + n1) = ((Nat.succ n0) * (Nat.succ n0))) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((0 * n1) + (0 * (Nat.succ 0))) + n2) = ((0 * n1) + (n0 * (Nat.succ 0)))) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((((n0 * n1) + (n0 * n1)) + n2) = 0)) → (n0 = 0))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((n0 * n0) + n1) = (n0 * n0))) ∧ (∃ n1 : Nat, (((Nat.succ (n0 * n0)) + n1) = ((Nat.succ n0) * (Nat.succ n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((((0 * n1) + (0 * (Nat.succ 0))) + n2) = ((0 * n1) + (n0 * (Nat.succ 0)))))))))) :=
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
