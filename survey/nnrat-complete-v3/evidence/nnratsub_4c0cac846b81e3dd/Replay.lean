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
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
v n1
* 0 13
v n2
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
v n0
* 13 24
v n13
v n12
+ 26 27
= 25 28
bot
imp 29 30
all 31
imp 32 30
= 25 9
imp 34 30
all 35
imp 36 30
s 3
= 24 38
imp 37 39
imp 33 40
all 41
+ 0 1
= 25 43
imp 44 30
all 45
imp 46 30
= 25 10
imp 48 30
all 49
imp 50 30
imp 51 39
imp 47 52
all 53
v n4
* 55 24
= 56 10
imp 57 30
all 58
imp 59 30
v n5
= 56 61
imp 62 30
all 63
imp 64 30
= 25 61
imp 66 30
all 67
imp 68 30
imp 51 69
imp 37 70
all 71
imp 72 30
imp 65 73
imp 74 30
imp 75 30
imp 60 76
imp 77 30
+ 38 24
= 79 55
imp 80 30
all 81
imp 82 30
v n3
* 84 15
= 85 61
* 84 13
= 87 55
+ 6 9
= 25 89
imp 90 30
all 91
imp 92 30
= 25 55
imp 94 30
all 95
imp 96 30
+ 5 6
= 25 98
imp 99 30
all 100
imp 101 30
= 25 15
imp 103 30
all 104
imp 105 30
imp 69 106
imp 102 107
all 108
imp 109 30
imp 97 110
imp 111 30
imp 112 30
imp 93 113
imp 114 30
* 84 61
= 25 116
imp 117 30
all 118
imp 119 30
* 55 10
= 25 121
imp 122 30
all 123
imp 124 30
imp 125 106
imp 102 126
all 127
imp 128 30
imp 120 129
imp 130 30
imp 131 30
imp 93 132
imp 133 30
* 55 13
* 135 24
* 55 89
= 136 137
imp 138 30
all 139
imp 140 30
* 55 116
= 136 142
imp 143 30
all 144
imp 145 30
* 61 98
= 25 147
imp 148 30
all 149
imp 150 30
* 61 121
= 25 152
imp 153 30
all 154
imp 155 30
* 61 15
= 25 157
imp 158 30
all 159
imp 160 30
imp 156 161
imp 151 162
all 163
imp 164 30
imp 146 165
imp 166 30
imp 167 30
imp 141 168
imp 169 30
imp 170 30
imp 134 171
imp 172 30
imp 115 173
imp 88 174
imp 86 175
imp 83 176
imp 78 177
imp 54 178
imp 42 179
imp 23 180
imp 12 181
imp 8 182
imp 4 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195
= 79 10
imp 197 30
all 198
imp 199 30
* 61 10
+ 201 24
* 9 55
= 202 203
imp 204 30
all 205
imp 206 30
* 15 61
* 208 84
* 55 61
* 210 24
+ 209 211
* 13 61
* 213 84
* 10 84
* 215 24
+ 214 216
= 212 217
+ 15 24
= 219 84
imp 220 30
all 221
imp 222 30
imp 218 223
imp 207 224
imp 83 225
imp 200 226
all 227
all 228
all 229
all 230
all 231
all 232
all 233
= 25 84
imp 235 30
all 236
imp 237 30
imp 106 39
imp 238 239
all 240
* 15 38
* 3 13
+ 242 243
+ 244 24
* 3 38
+ 246 243
= 245 247
imp 248 30
all 249
imp 250 30
= 13 3
imp 39 30
imp 252 253
imp 254 30
imp 251 255
imp 241 256
all 257
all 258
imp 259 30
imp 234 260
imp 261 30
imp 262 30
imp 196 263
imp 264 30"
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
= 266 75
imp 864 95
all 865
imp 866 95
imp 270 867
imp 346 868
all 869
all 870
imp 412 408
imp 404 872
all 873
all 874
all 875
= 76 143
imp 877 95
all 878
imp 879 95
= 76 128
imp 881 95
all 882
imp 883 95
imp 378 374
imp 513 885
all 886
imp 887 95
imp 884 888
imp 889 95
imp 890 95
imp 880 891
imp 892 95
* 8 20
* 894 0
* 8 143
= 895 896
imp 897 95
all 898
imp 899 95
* 8 128
= 895 901
imp 902 95
all 903
imp 904 95
all 761
imp 906 95
imp 905 907
imp 908 95
imp 909 95
imp 900 910
imp 911 95
imp 893 912
all 913
all 914
all 915
all 916
= 574 128
imp 918 95
all 919
imp 920 95
s 162
+ 922 0
= 923 164
imp 924 95
all 925
imp 926 95
imp 124 927
imp 346 928
imp 921 929
all 930
all 931
all 932
all 933
+ 128 20
= 935 11
imp 616 936
imp 615 937
all 938
all 939
all 940
all 941
= 209 266
all 943
* 1 20
+ 945 0
= 8 946
imp 120 947
all 948
all 949
all 950
+ 731 439
= 952 20
+ 143 128
= 954 8
* 731 0
+ 956 143
+ 442 128
+ 957 958
= 959 351
imp 955 960
imp 953 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 202 95
imp 970 220
all 971
all 972
= 542 65
imp 616 974
imp 615 975
all 976
all 977
all 978
all 979
* 439 143
= 981 20
* 439 128
= 983 8
+ 475 128
* 439 985
= 986 351
imp 984 987
imp 982 988
all 989
all 990
all 991
all 992
all 993
all 994
= 65 600
imp 996 95
all 997
imp 998 95
imp 999 772
all 1000
imp 774 1001
imp 832 1002
all 1003
all 1004
all 1005
= 75 143
imp 881 774
imp 1007 1008
imp 321 1009
imp 744 1010
all 1011
all 1012
all 1013
all 1014
all 1015
imp 340 95
imp 1017 207
imp 105 1018
all 1019
all 1020
= 75 1
= 65 935
imp 1023 95
all 1024
imp 1025 95
imp 255 95
imp 374 1027
imp 1028 95
imp 1026 1029
imp 1022 1030
all 1031
all 1032
all 1033
* 731 439
= 1035 1
= 600 1
+ 731 143
+ 1038 8
+ 439 128
+ 1040 20
= 1039 1041
+ 439 143
= 65 1043
imp 1044 95
all 1045
imp 1046 95
v n7
+ 1048 731
= 65 1049
imp 1050 95
all 1051
imp 1052 95
imp 1026 1053
imp 1047 1054
imp 1042 1055
imp 1022 1056
imp 1037 1057
imp 1036 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
v n8
* 1067 1048
= 1068 1
* 1067 8
* 731 20
+ 1070 1071
+ 1072 128
* 1048 8
* 439 20
+ 1074 1075
+ 1076 143
= 1073 1077
* 1049 128
= 65 1079
imp 1080 95
all 1081
imp 1082 95
v n9
+ 1084 1067
* 1085 20
= 65 1086
imp 1087 95
all 1088
imp 1089 95
imp 1047 1090
imp 1083 1091
imp 1078 1092
imp 1037 1093
imp 1036 1094
imp 1069 1095
all 1096
all 1097
all 1098
all 1099
all 1100
all 1101
all 1102
all 1103
all 1104
v n10
* 1106 1084
= 1107 1
* 1106 0
+ 1109 1070
+ 1110 439
* 1084 0
+ 1112 1074
+ 1113 731
= 1111 1114
v n12
v n11
+ 1116 1117
= 65 1118
imp 1119 95
all 1120
imp 1121 95
imp 735 771
imp 1122 1123
all 1124
+ 1106 1084
= 65 1126
imp 1127 95
all 1128
imp 1129 95
imp 513 771
imp 1130 1131
all 1132
+ 1067 1048
= 65 1134
imp 1135 95
all 1136
imp 1137 95
imp 1138 803
all 1139
imp 881 1140
imp 1007 1141
imp 321 1142
imp 744 1143
imp 1133 1144
imp 1125 1145
imp 1115 1146
imp 1036 1147
imp 1069 1148
imp 1108 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
all 1158
all 1159
all 1160
imp 1047 1083
imp 1090 1162
imp 1078 1163
imp 1037 1164
imp 1036 1165
imp 1069 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
imp 1138 772
all 1177
imp 881 1178
imp 1007 1179
imp 321 1180
imp 744 1181
imp 1133 1182
imp 1125 1183
imp 1115 1184
imp 1036 1185
imp 1069 1186
imp 1108 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
= 266 731
imp 1200 95
all 1201
imp 1202 95
* 439 731
+ 1204 0
* 1048 143
= 1205 1206
imp 1207 95
all 1208
imp 1209 95
* 745 128
* 143 439
* 1212 0
+ 1211 1213
* 8 439
* 1215 128
* 731 128
* 1217 0
+ 1216 1218
= 1214 1219
imp 1220 693
imp 1210 1221
imp 659 1222
imp 1203 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
* 20 57
* 1 8
+ 1232 1233
+ 1234 0
* 1 57
+ 1236 1233
= 1235 1237
imp 1238 95
all 1239
imp 1240 95
imp 771 95
imp 340 1242
imp 1243 95
imp 1241 1244
imp 774 1245
all 1246
all 1247
imp 1248 95
imp 1231 1249
imp 1250 95
* 1117 1106
= 1252 1
* 1084 1067
= 1254 1
* 1048 731
= 1256 1
* 1117 8
* 1084 20
+ 1258 1259
+ 1260 731
* 1106 8
* 1067 20
+ 1262 1263
+ 1264 1048
= 1261 1265
v n13
+ 1267 1116
= 65 1268
imp 1269 95
all 1270
imp 1271 95
= 65 1048
imp 1273 95
all 1274
imp 1275 95
imp 1276 771
imp 1272 1277
all 1278
+ 1117 1106
= 65 1280
imp 1281 95
all 1282
imp 1283 95
imp 1284 1123
all 1285
= 475 731
imp 1287 95
all 1288
imp 1289 95
= 475 439
imp 1291 95
all 1292
imp 1293 95
imp 735 513
imp 1276 1295
all 1296
imp 1297 95
imp 1294 1298
imp 1299 95
imp 1300 95
imp 1290 1301
imp 1302 95
= 542 439
= 164 143
= 65 1085
imp 1306 95
all 1307
imp 1308 95
imp 1309 514
all 1310
imp 1311 95
imp 378 1312
imp 1313 95
imp 1314 95
imp 1138 1315
imp 1316 95
* 128 439
= 65 1318
imp 1319 95
all 1320
imp 1321 95
* 143 731
= 65 1323
imp 1324 95
all 1325
imp 1326 95
imp 1327 255
imp 1309 1328
all 1329
imp 1330 95
imp 1322 1331
imp 1332 95
imp 1333 95
imp 1138 1334
imp 1335 95
* 473 0
* 143 1134
= 1337 1338
imp 1339 95
all 1340
imp 1341 95
* 143 1318
= 1337 1343
imp 1344 95
all 1345
imp 1346 95
* 439 1085
= 65 1348
imp 1349 95
all 1350
imp 1351 95
* 439 1323
= 65 1353
imp 1354 95
all 1355
imp 1356 95
= 65 1075
imp 1358 95
all 1359
imp 1360 95
imp 1357 1361
imp 1352 1362
all 1363
imp 1364 95
imp 1347 1365
imp 1366 95
imp 1367 95
imp 1342 1368
imp 1369 95
imp 1370 95
imp 1336 1371
imp 1372 95
imp 1317 1373
imp 1305 1374
imp 1304 1375
imp 659 1376
imp 1303 1377
imp 1286 1378
imp 1279 1379
imp 1266 1380
imp 1257 1381
imp 1255 1382
imp 1253 1383
all 1384
all 1385
all 1386
all 1387
all 1388
all 1389
all 1390
all 1391
all 1392
all 1393
all 1394
all 1395
hyp
mp 1138 1397 1397
intro 1398
intro 1399
mp 1316 1397 1400
intro 1401
dne 1402
mp 1138 1397 1403
* 128 75
* 143 542
= 1406 0
* 20 164
* 128 162
= 1409 322
refl 1408
law 1411
subst 1410 164 143 1397 1412
* 8 755
= 0 1409
= 1409 0
* 20 901
* 128 750
= 1418 0
* 894 128
* 755 0
* 20 322
= 1421 1422
* 164 0
* 128 65
= 1424 1425
all 1426
spec 92 8 1397
spec 1427 20 1428
spec 1423 128 1429
* 75 128
* 542 143
* 0 143
= 1432 1433
* 0 128
= 322 1435
spec 72 20 1397
spec 1436 8 1437
refl 1431
law 1439
subst 1434 75 894 1438 1440
= 0 1432
* 128 76
= 708 1443
* 143 65
= 1337 1445
all 1446
spec 92 20 1397
spec 1447 8 1448
spec 1444 128 1449
subst 1442 1431 1417 1450 1440
subst 1419 1431 1420 1441 1451
subst 1419 1420 1414 1430 1452
= 475 1433
spec 72 128 1397
spec 1454 8 1455
subst 1410 164 901 1456 1412
subst 1416 1417 1414 1453 1457
subst 1415 1408 1414 1458 1412
* 128 894
* 143 755
= 1461 0
* 8 542
* 20 600
= 1464 76
spec 1454 20 1455
refl 1463
law 1467
subst 1465 542 755 1466 1468
* 901 20
* 750 0
* 20 475
= 1471 1472
spec 1427 128 1428
spec 1473 20 1474
* 164 20
* 162 128
= 1477 1435
refl 1476
law 1479
subst 1478 164 901 1456 1480
= 0 1477
* 162 0
* 143 76
= 1483 1484
* 440 0
* 439 65
= 1486 1487
all 1488
spec 92 128 1397
spec 1489 8 1490
spec 1485 20 1491
subst 1482 1476 1460 1492 1480
subst 1462 1476 1470 1481 1493
subst 1462 1470 1463 1475 1494
subst 1462 1463 1414 1469 1495
= 1406 475
refl 1405
law 1498
subst 1497 75 894 1438 1499
subst 1407 1460 1414 1496 1500
subst 1407 1414 1408 1459 1501
subst 1407 1408 750 1413 1502
= 76 439
imp 1504 95
all 1505
imp 1506 95
= 76 440
imp 1508 95
all 1509
imp 1510 95
imp 1507 1511
spec 801 0 1397
spec 800 128 1513
spec 1512 75 1514
mp 1314 1397 1397
intro 1516
intro 1517
mp 1316 1397 1518
intro 1519
dne 1520
mp 378 1397 1397
intro 1522
intro 1523
mp 1313 1521 1524
intro 1525
dne 1526
mp 378 1515 1527
subst 435 1405 750 1503 1528
mp 1322 1397 1529
imp 735 374
imp 1130 1531
all 1532
imp 1533 95
imp 1507 1534
= 76 1085
imp 1536 95
all 1537
imp 1538 95
imp 1535 95
imp 1540 95
imp 1539 1541
mp 1540 1397 1397
intro 1543
intro 1544
mp 1542 1397 1545
intro 1546
dne 1547
mp 1533 1397 1397
intro 1549
intro 1550
mp 1535 1548 1551
intro 1552
dne 1553
spec 1532 0 1554
mp 1309 1555 1397
* 439 600
= 65 1557
imp 1558 95
all 1559
imp 1560 95
imp 1561 513
imp 513 1561
imp 1563 95
imp 1562 1564
= 65 981
imp 1566 95
all 1567
imp 1568 95
imp 1569 771
imp 255 1570
all 1571
= 65 1035
imp 1573 95
all 1574
imp 1575 95
imp 1576 771
imp 255 1577
all 1578
* 731 981
= 65 1580
imp 1581 95
all 1582
imp 1583 95
imp 1584 735
imp 735 1584
imp 1586 95
imp 1585 1587
imp 1588 95
imp 1579 1589
* 1048 20
= 65 1591
imp 1592 95
all 1593
imp 1594 95
imp 1595 1276
imp 1276 1595
imp 1597 95
imp 1596 1598
imp 1599 95
imp 805 1600
all 1601
spec 817 143 1397
spec 1602 542 1603
spec 1590 0 1604
imp 1130 1570
all 1606
= 76 1126
imp 1608 95
all 1609
imp 1610 95
imp 1284 772
all 1612
imp 1613 774
imp 1611 1614
spec 836 0 1397
spec 835 1134 1616
spec 1615 542 1617
mp 1309 1618 1397
imp 1130 771
imp 1569 1620
all 1621
imp 1576 772
all 1623
imp 1624 1579
spec 839 542 1397
spec 1625 1134 1626
imp 378 1620
all 1628
imp 513 1620
all 1630
imp 735 772
all 1632
imp 513 772
all 1634
imp 1635 1624
imp 1633 1636
imp 1276 772
all 1638
* 1048 128
= 65 1640
imp 1641 95
all 1642
imp 1643 95
imp 1644 772
all 1645
imp 774 1646
imp 1639 1647
all 1648
spec 1005 128 1397
spec 1649 20 1650
spec 1637 1134 1651
imp 1284 771
imp 255 1653
all 1654
imp 1613 1655
spec 839 1134 1397
spec 1656 128 1657
= 162 439
= 600 731
= 266 439
imp 1661 95
all 1662
imp 1663 95
= 442 1048
imp 1665 95
all 1666
imp 1667 95
= 442 731
imp 1669 95
all 1670
imp 1671 95
= 65 1067
imp 1673 95
all 1674
imp 1675 95
imp 1276 735
imp 1676 1677
all 1678
imp 1679 95
imp 1672 1680
imp 1681 95
imp 1682 95
imp 1668 1683
imp 1684 95
imp 1122 1277
all 1686
v n14
+ 1688 1267
= 65 1689
imp 1690 95
all 1691
imp 1692 95
imp 1676 771
imp 1693 1694
all 1695
* 1116 20
* 1106 128
+ 1697 1698
+ 1699 1048
* 1117 20
* 1084 128
+ 1701 1702
+ 1703 1067
= 1700 1704
* 1116 1117
= 1706 1
* 1267 1116
= 1708 1
* 1267 0
* 1117 143
+ 1710 1711
+ 1712 1067
* 1116 0
* 1106 143
+ 1714 1715
+ 1716 1084
= 1713 1717
v n15
+ 1719 1688
= 65 1720
imp 1721 95
all 1722
imp 1723 95
= 65 1084
imp 1725 95
all 1726
imp 1727 95
imp 1728 771
imp 1724 1729
all 1730
imp 1272 1694
all 1732
= 956 1067
imp 1734 95
all 1735
imp 1736 95
= 956 1048
imp 1738 95
all 1739
imp 1740 95
imp 1676 1276
imp 1728 1742
all 1743
imp 1744 95
imp 1741 1745
imp 1746 95
imp 1747 95
imp 1737 1748
imp 1749 95
= 981 1048
imp 1669 1286
imp 1751 1752
imp 1203 1753
imp 1750 1754
imp 1733 1755
imp 1731 1756
imp 1718 1757
imp 1255 1758
imp 1253 1759
imp 1709 1760
* 1688 1267
= 1762 1
* 1688 0
* 1116 8
+ 1764 1765
+ 1766 1084
+ 1710 1258
+ 1768 1106
= 1767 1769
v n16
+ 1771 1719
= 65 1772
imp 1773 95
all 1774
imp 1775 95
= 65 1106
imp 1777 95
all 1778
imp 1779 95
imp 1780 771
imp 1776 1781
all 1782
imp 1693 1729
all 1784
* 1048 0
= 1786 1084
imp 1787 95
all 1788
imp 1789 95
= 1786 1067
imp 1791 95
all 1792
imp 1793 95
imp 1728 1676
imp 1780 1795
all 1796
imp 1797 95
imp 1794 1798
imp 1799 95
imp 1800 95
imp 1790 1801
imp 1802 95
= 266 1048
imp 1804 95
all 1805
imp 1806 95
* 731 8
= 1808 1067
imp 1122 803
all 1810
imp 1738 1811
imp 1809 1812
imp 1807 1813
imp 1803 1814
imp 1785 1815
imp 1783 1816
imp 1770 1817
imp 1108 1818
imp 1707 1819
imp 1763 1820
all 1821
* 1719 1688
= 1823 1
* 1719 0
* 1267 8
+ 1825 1826
+ 1827 1106
+ 1766 1117
= 1828 1829
v n17
+ 1831 1771
= 65 1832
imp 1833 95
all 1834
imp 1835 95
= 65 1117
imp 1837 95
all 1838
imp 1839 95
imp 1840 771
imp 1836 1841
all 1842
imp 1724 1781
all 1844
= 322 1106
imp 1846 95
all 1847
imp 1848 95
= 322 1084
imp 1850 95
all 1851
imp 1852 95
imp 1780 378
imp 1840 1854
all 1855
imp 1856 95
imp 1853 1857
imp 1858 95
imp 1859 95
imp 1849 1860
imp 1861 95
= 75 1084
= 76 1067
imp 1272 803
all 1865
imp 1864 1866
imp 1863 1867
imp 321 1868
imp 1862 1869
imp 1845 1870
imp 1843 1871
imp 1830 1872
imp 1253 1873
imp 1709 1874
imp 1824 1875
all 1876
all 1877
* 1771 1719
= 1879 1
* 1771 0
* 1688 8
+ 1881 1882
+ 1883 1117
+ 1827 1116
= 1884 1885
v n18
+ 1887 1831
= 65 1888
imp 1889 95
all 1890
imp 1891 95
= 65 1116
imp 1893 95
all 1894
imp 1895 95
imp 1896 771
imp 1892 1897
all 1898
imp 1776 1131
all 1900
= 322 1117
imp 1902 95
all 1903
imp 1904 95
imp 1896 736
all 1906
imp 1907 95
imp 730 1908
imp 1909 95
imp 1910 95
imp 1905 1911
imp 1912 95
= 75 1106
imp 1693 803
all 1915
imp 881 1916
imp 1914 1917
imp 321 1918
imp 1913 1919
imp 1901 1920
imp 1899 1921
imp 1886 1922
imp 1707 1923
imp 1763 1924
imp 1880 1925
all 1926
all 1927
all 1928
* 1831 1771
= 1930 1
* 1831 0
* 1719 8
+ 1932 1933
+ 1934 1116
+ 1883 1267
= 1935 1936
v n19
+ 1938 1887
= 65 1939
imp 1940 95
all 1941
imp 1942 95
imp 1943 1123
all 1944
imp 1836 1131
all 1946
imp 1724 803
all 1948
imp 881 1949
imp 1007 1950
imp 321 1951
imp 744 1952
imp 1947 1953
imp 1945 1954
imp 1937 1955
imp 1709 1956
imp 1824 1957
imp 1931 1958
all 1959
all 1960
all 1961
all 1962
* 1887 1831
= 1964 1
* 1688 439
= 1966 1
* 1887 0
* 1771 8
+ 1968 1969
+ 1970 439
+ 1934 1688
= 1971 1972
v n20
+ 1974 1938
= 65 1975
imp 1976 95
all 1977
imp 1978 95
imp 1979 1123
all 1980
imp 1892 1131
all 1982
+ 1771 1048
= 65 1984
imp 1985 95
all 1986
imp 1987 95
imp 1988 803
all 1989
imp 881 1990
imp 1007 1991
imp 321 1992
imp 744 1993
imp 1983 1994
imp 1981 1995
imp 1973 1996
imp 1967 1997
imp 1880 1998
imp 1965 1999
all 2000
all 2001
all 2002
all 2003
all 2004
* 1938 1887
= 2006 1
* 1938 0
* 1831 8
+ 2008 2009
+ 2010 439
+ 1970 731
= 2011 2012
v n21
+ 2014 1974
= 65 2015
imp 2016 95
all 2017
imp 2018 95
imp 2019 1123
all 2020
imp 1943 1131
all 2022
imp 2023 1144
imp 2021 2024
imp 2013 2025
imp 1036 2026
imp 1931 2027
imp 2007 2028
all 2029
all 2030
all 2031
all 2032
all 2033
all 2034
* 1974 1938
= 2036 1
* 1887 1048
= 2038 1
* 1974 0
* 1887 8
+ 2040 2041
+ 2042 439
+ 2008 1074
+ 2044 731
= 2043 2045
v n22
+ 2047 2014
= 65 2048
imp 2049 95
all 2050
imp 2051 95
imp 2052 1123
all 2053
+ 1974 1084
= 65 2055
imp 2056 95
all 2057
imp 2058 95
imp 2059 1131
all 2060
imp 2061 1144
imp 2054 2062
imp 2046 2063
imp 1036 2064
imp 2039 2065
imp 2037 2066
all 2067
all 2068
all 2069
all 2070
all 2071
all 2072
all 2073
* 2014 1974
= 2075 1
* 2014 0
+ 2077 1070
+ 2078 439
+ 2040 1074
+ 2080 731
= 2079 2081
v n23
+ 2083 2047
= 65 2084
imp 2085 95
all 2086
imp 2087 95
imp 2088 1123
all 2089
imp 2090 1145
imp 2082 2091
imp 1036 2092
imp 1069 2093
imp 2076 2094
all 2095
all 2096
all 2097
all 2098
all 2099
all 2100
all 2101
all 2102
* 2047 1084
= 2104 1
* 2047 0
+ 2106 1070
+ 2107 439
= 2108 1114
v n24
+ 2110 1117
= 65 2111
imp 2112 95
all 2113
imp 2114 95
imp 2115 1123
all 2116
imp 2117 1145
imp 2109 2118
imp 1036 2119
imp 1069 2120
imp 2105 2121
all 2122
all 2123
all 2124
all 2125
all 2126
all 2127
all 2128
all 2129
all 2130
spec 1160 1116 1397
spec 2131 1117 2132
spec 2103 1106 2133
spec 2074 1084 2134
spec 2035 1067 2135
spec 2005 1048 2136
spec 1963 731 2137
spec 1929 439 2138
spec 1878 143 2139
spec 1822 128 2140
spec 1761 20 2141
mp 1707 2142 1397
mp 1108 2143 1397
mp 1069 2144 1397
mp 1705 2145 1397
mp 1696 2146 1397
mp 1687 2147 1397
mp 1685 2148 1397
mp 1664 2149 1397
mp 1660 2150 1397
mp 1659 2151 1397
mp 1133 1658 2152
mp 1631 1652 2153
imp 1130 819
all 2155
spec 1656 20 1657
imp 1669 1613
imp 1751 2158
imp 1203 2159
imp 1750 2160
imp 1733 2161
imp 1731 2162
imp 1718 2163
imp 1255 2164
imp 1253 2165
imp 1709 2166
imp 1122 772
all 2168
imp 1738 2169
imp 1809 2170
imp 1807 2171
imp 1803 2172
imp 1785 2173
imp 1783 2174
imp 1770 2175
imp 1108 2176
imp 1707 2177
imp 1763 2178
all 2179
imp 1272 772
all 2181
imp 1864 2182
imp 1863 2183
imp 321 2184
imp 1862 2185
imp 1845 2186
imp 1843 2187
imp 1830 2188
imp 1253 2189
imp 1709 2190
imp 1824 2191
all 2192
all 2193
imp 1693 772
all 2195
imp 881 2196
imp 1914 2197
imp 321 2198
imp 1913 2199
imp 1901 2200
imp 1899 2201
imp 1886 2202
imp 1707 2203
imp 1763 2204
imp 1880 2205
all 2206
all 2207
all 2208
imp 1724 772
all 2210
imp 881 2211
imp 1007 2212
imp 321 2213
imp 744 2214
imp 1947 2215
imp 1945 2216
imp 1937 2217
imp 1709 2218
imp 1824 2219
imp 1931 2220
all 2221
all 2222
all 2223
all 2224
imp 1988 772
all 2226
imp 881 2227
imp 1007 2228
imp 321 2229
imp 744 2230
imp 1983 2231
imp 1981 2232
imp 1973 2233
imp 1967 2234
imp 1880 2235
imp 1965 2236
all 2237
all 2238
all 2239
all 2240
all 2241
imp 2023 1182
imp 2021 2243
imp 2013 2244
imp 1036 2245
imp 1931 2246
imp 2007 2247
all 2248
all 2249
all 2250
all 2251
all 2252
all 2253
imp 2061 1182
imp 2054 2255
imp 2046 2256
imp 1036 2257
imp 2039 2258
imp 2037 2259
all 2260
all 2261
all 2262
all 2263
all 2264
all 2265
all 2266
imp 2090 1183
imp 2082 2268
imp 1036 2269
imp 1069 2270
imp 2076 2271
all 2272
all 2273
all 2274
all 2275
all 2276
all 2277
all 2278
all 2279
imp 2117 1183
imp 2109 2281
imp 1036 2282
imp 1069 2283
imp 2105 2284
all 2285
all 2286
all 2287
all 2288
all 2289
all 2290
all 2291
all 2292
all 2293
spec 1198 1116 1397
spec 2294 1117 2295
spec 2280 1106 2296
spec 2267 1084 2297
spec 2254 1067 2298
spec 2242 1048 2299
spec 2225 731 2300
spec 2209 439 2301
spec 2194 143 2302
spec 2180 128 2303
spec 2167 20 2304
mp 1707 2305 1397
mp 1108 2306 1397
mp 1069 2307 1397
mp 1705 2308 1397
mp 1696 2309 1397
mp 1687 2310 1397
mp 1685 2311 1397
mp 1664 2312 1397
mp 1660 2313 1397
mp 1659 2314 1397
mp 2156 2157 2315
mp 1629 2154 2316
mp 1622 1627 2317
mp 1607 1619 2318
mp 1572 1605 2319
mp 1562 1397 1397
intro 2321
intro 2322
mp 1565 2320 2323
intro 2324
dne 2325
= 0 1557
= 1557 0
* 143 983
= 2329 475
refl 1409
law 2331
subst 2330 162 439 1397 2332
* 128 143
* 20 2334
= 0 2329
= 2329 0
= 1343 0
* 755 143
* 2334 0
* 128 475
= 2340 2341
spec 1447 128 1448
spec 2342 143 2343
* 600 439
* 0 439
= 2345 2346
refl 1432
law 2348
subst 2347 542 755 1466 2349
= 0 2345
* 600 0
* 143 322
= 2352 2353
spec 1489 20 1490
spec 2354 143 2355
subst 2351 1432 1418 2356 2349
subst 2338 1432 2339 2350 2357
subst 2338 2339 2335 2344 2358
= 442 2346
spec 72 143 1397
spec 2360 20 2361
subst 2330 162 750 2362 2332
subst 2337 1418 2335 2359 2363
subst 2336 1409 2335 2364 2332
* 439 2334
= 2366 0
* 128 981
= 2368 322
spec 2360 128 2361
refl 1464
law 2371
subst 2369 600 2334 2370 2372
* 750 128
* 1318 0
* 128 442
= 2375 2376
spec 1447 143 1448
spec 2377 128 2378
* 983 143
= 2380 1433
refl 1477
law 2382
subst 2381 162 750 2362 2383
= 0 2380
* 983 0
* 439 322
= 2386 2387
* 1808 0
* 731 65
= 2389 2390
all 2391
spec 92 143 1397
spec 2392 20 2393
spec 2388 128 2394
subst 2385 1477 1461 2395 2383
subst 2367 1477 2374 2384 2396
subst 2367 2374 1464 2379 2397
subst 2367 1464 2335 2373 2398
= 1557 442
refl 1406
law 2401
subst 2400 542 755 1466 2402
subst 2328 1461 2335 2399 2403
subst 2328 2335 1409 2365 2404
subst 2328 1409 1318 2333 2405
subst 2327 1406 1318 2406 2402
subst 435 1318 1406 2407 1397
mp 1561 2326 2408
mp 513 1556 2409
intro 2410
intro 2411
gen 2412
mp 1330 1530 2413
intro 2414
mp 1333 1404 2415
intro 2416
mp 1336 1397 2417
= 76 1323
imp 2419 95
all 2420
imp 2421 95
* 439 1048
= 65 2423
imp 2424 95
all 2425
imp 2426 95
imp 2427 374
imp 1130 2428
all 2429
imp 2430 95
imp 2422 2431
imp 2432 95
imp 2433 95
imp 1539 2434
imp 2435 95
* 8 1085
= 895 2437
imp 2438 95
all 2439
imp 2440 95
* 8 1323
= 895 2442
imp 2443 95
all 2444
imp 2445 95
* 20 1126
= 65 2447
imp 2448 95
all 2449
imp 2450 95
* 20 2423
= 65 2452
imp 2453 95
all 2454
imp 2455 95
imp 2456 759
imp 2451 2457
all 2458
imp 2459 95
imp 2446 2460
imp 2461 95
imp 2462 95
imp 2441 2463
imp 2464 95
imp 2436 2465
= 76 2423
imp 2467 95
all 2468
imp 2469 95
* 731 1067
= 65 2471
imp 2472 95
all 2473
imp 2474 95
imp 2475 374
imp 1284 2476
all 2477
imp 2478 95
imp 2470 2479
imp 2480 95
imp 2481 95
imp 1611 2482
imp 2483 95
* 8 1126
= 895 2485
imp 2486 95
all 2487
imp 2488 95
* 8 2423
= 895 2490
imp 2491 95
all 2492
imp 2493 95
* 20 1280
= 65 2495
imp 2496 95
all 2497
imp 2498 95
* 20 2471
= 65 2500
imp 2501 95
all 2502
imp 2503 95
imp 2504 759
imp 2499 2505
all 2506
imp 2507 95
imp 2494 2508
imp 2509 95
imp 2510 95
imp 2489 2511
imp 2512 95
imp 2484 2513
all 2514
= 76 1280
imp 2516 95
all 2517
imp 2518 95
imp 1122 885
all 2520
imp 2521 95
imp 884 2522
imp 2523 95
imp 2524 95
imp 2519 2525
imp 2526 95
* 8 1280
= 895 2528
imp 2529 95
all 2530
imp 2531 95
* 20 1118
= 65 2533
imp 2534 95
all 2535
imp 2536 95
imp 2537 760
all 2538
imp 2539 95
imp 905 2540
imp 2541 95
imp 2542 95
imp 2532 2543
imp 2544 95
imp 2527 2545
all 2546
all 2547
spec 916 1049 1397
spec 2548 750 2549
spec 2515 0 2550
spec 2466 128 2551
mp 1336 2552 2417
mp 1370 2418 2553
intro 2554
intro 2555
intro 2556
intro 2557
intro 2558
intro 2559
intro 2560
intro 2561
intro 2562
intro 2563
intro 2564
intro 2565
gen 2566
gen 2567
gen 2568
gen 2569
gen 2570
gen 2571
gen 2572
gen 2573
gen 2574
gen 2575
gen 2576
gen 2577
mp 1396 1397 2578
= 595 20
imp 2580 95
all 2581
imp 2582 95
* 128 731
s 2584
+ 2585 0
* 20 731
= 2586 2587
imp 2588 95
all 2589
imp 2590 95
* 2584 143
s 2592
+ 2593 0
* 2587 143
= 2594 2595
imp 2596 95
all 2597
imp 2598 95
* 1204 8
+ 2600 0
* 1206 8
= 2601 2602
imp 2603 95
all 2604
imp 2605 95
* 128 1048
* 2607 439
= 10 2608
imp 2609 95
all 2610
imp 2611 95
* 731 1048
* 2613 20
+ 2614 0
* 1067 439
* 2616 20
= 2615 2617
imp 2618 95
all 2619
imp 2620 95
+ 0 2600
+ 2595 2602
= 2622 2623
imp 2624 95
imp 2621 2625
imp 2612 2626
* 1048 1067
* 2628 128
+ 2629 0
* 1084 731
* 2631 128
= 2630 2632
imp 2633 95
all 2634
imp 2635 95
+ 0 2614
+ 8 2617
= 2637 2638
imp 2639 95
imp 2636 2640
imp 350 2641
all 2642
* 1106 1048
* 2644 143
= 129 2645
imp 2646 95
all 2647
imp 2648 95
+ 8 2632
= 45 2650
imp 2651 95
imp 2649 2652
imp 350 2653
all 2654
all 2655
= 129 143
imp 2657 95
all 2658
imp 2659 95
+ 8 128
= 45 2661
imp 2662 95
imp 2660 2663
imp 350 2664
all 2665
all 2666
all 2667
+ 20 143
+ 2669 2661
s 2670
+ 2671 0
= 2672 2670
imp 2673 95
all 2674
imp 2675 95
+ 2661 45
spec 197 2677 1397
+ 9 128
+ 2679 2669
+ 2680 0
= 2681 2670
imp 2682 95
all 2683
imp 2684 95
= 2672 2680
imp 2686 95
all 2687
imp 2688 95
+ 128 439
+ 2690 2669
s 2691
+ 2692 0
+ 184 143
+ 2694 2690
= 2693 2695
imp 2696 95
all 2697
imp 2698 95
+ 2695 0
= 2700 8
imp 2701 95
all 2702
imp 2703 95
= 2693 8
imp 2705 95
all 2706
imp 2707 95
imp 2704 2708
imp 2699 2709
+ 143 731
+ 2711 2690
s 2712
+ 2713 0
= 2714 20
imp 2715 95
all 2716
imp 2717 95
= 2714 8
imp 2719 95
all 2720
imp 2721 95
imp 124 2722
imp 2718 2723
all 2724
+ 209 20
+ 2726 2661
s 2677
spec 141 2728 1397
spec 2725 2727 2729
spec 2710 2677 2730
+ 2728 1
= 2732 2727
spec 2687 1 1397
+ 2671 1
= 2735 0
* 57 8
* 57 20
* 57 128
+ 2739 57
+ 2738 2740
+ 2737 2741
+ 61 2742
= 0 2680
= 2680 0
* 1 128
+ 2746 57
+ 2738 2747
+ 1233 2748
+ 61 2749
+ 2739 1
+ 945 2751
+ 2737 2752
+ 54 2753
+ 2750 2754
+ 2749 2753
= 2756 2742
+ 57 1
= 2758 57
* 1 143
+ 2760 57
+ 2739 2761
+ 945 2762
* 57 143
+ 2764 1
+ 2746 2765
+ 2738 2766
+ 2763 2767
+ 2764 57
+ 2739 2769
+ 2738 2770
= 2768 2771
+ 61 2763
+ 54 2767
+ 2773 2774
+ 61 2771
= 2775 2776
imp 2772 2777
imp 2759 2778
* 1 439
+ 2780 57
+ 2764 2781
+ 2746 2782
* 57 439
+ 2784 1
+ 2760 2785
+ 2739 2786
+ 2783 2787
= 2788 8
+ 61 2783
+ 54 2787
+ 2790 2791
+ 61 8
= 2792 2793
imp 2789 2794
imp 2759 2795
all 2796
= 2758 20
* 1 731
+ 2799 57
+ 2784 2800
+ 2760 2801
* 57 731
+ 2803 1
+ 2780 2804
+ 2764 2805
+ 2802 2806
= 2807 8
+ 61 2802
+ 54 2806
+ 2809 2810
= 2811 351
imp 2808 2812
imp 2798 2813
all 2814
all 2815
* 1 1048
+ 2817 57
+ 2803 2818
+ 2780 2819
+ 2820 128
= 2821 8
+ 61 2820
+ 54 128
+ 2823 2824
= 2825 351
imp 2822 2826
imp 2798 2827
all 2828
all 2829
all 2830
+ 61 143
+ 2832 2824
= 2833 351
imp 955 2834
imp 2798 2835
all 2836
all 2837
all 2838
all 2839
+ 57 439
= 2841 20
+ 2832 958
= 2843 351
imp 955 2844
imp 2842 2845
all 2846
all 2847
all 2848
all 2849
all 2850
spec 968 57 1397
spec 2851 1 2852
spec 2840 2749 2853
spec 2831 2753 2854
spec 2816 57 2855
spec 2797 2742 2856
spec 2779 0 2857
spec 3 57 1397
mp 2759 2858 2859
+ 2748 2752
= 2861 2741
+ 1 57
= 2863 57
+ 2762 2766
= 2865 2770
+ 54 2762
+ 61 2766
+ 2867 2868
+ 61 2770
= 2869 2870
imp 2866 2871
imp 2864 2872
+ 2782 2786
= 2874 8
+ 54 2782
+ 61 2786
+ 2876 2877
= 2878 2793
imp 2875 2879
imp 2864 2880
all 2881
= 2863 20
+ 2801 2805
= 2884 8
+ 54 2801
+ 61 2805
+ 2886 2887
= 2888 351
imp 2885 2889
imp 2883 2890
all 2891
all 2892
+ 2819 128
= 2894 8
+ 54 2819
+ 61 128
+ 2896 2897
= 2898 351
imp 2895 2899
imp 2883 2900
all 2901
all 2902
all 2903
+ 54 143
+ 2905 2897
= 2906 351
imp 955 2907
imp 2883 2908
all 2909
all 2910
all 2911
all 2912
+ 1 439
= 2914 20
+ 2905 958
= 2916 351
imp 955 2917
imp 2915 2918
all 2919
all 2920
all 2921
all 2922
all 2923
spec 968 1 1397
spec 2924 57 2925
spec 2913 2748 2926
spec 2904 2752 2927
spec 2893 57 2928
spec 2882 2741 2929
spec 2873 8 2930
spec 6 57 1397
mp 2864 2931 2932
+ 2747 2751
= 2934 2740
+ 2761 2765
= 2936 2769
+ 61 2761
+ 54 2765
+ 2938 2939
+ 61 2769
= 2940 2941
imp 2937 2942
imp 2759 2943
+ 2781 2785
= 2945 8
+ 61 2781
+ 54 2785
+ 2947 2948
= 2949 2793
imp 2946 2950
imp 2759 2951
all 2952
+ 2800 2804
= 2954 8
+ 61 2800
+ 54 2804
+ 2956 2957
= 2958 351
imp 2955 2959
imp 2798 2960
all 2961
all 2962
+ 2818 128
= 2964 8
+ 61 2818
+ 2966 2824
= 2967 351
imp 2965 2968
imp 2798 2969
all 2970
all 2971
all 2972
spec 2840 2747 2853
spec 2973 2751 2974
spec 2963 57 2975
spec 2953 2740 2976
spec 2944 20 2977
mp 2759 2978 2859
+ 54 57
+ 61 1
+ 2980 2981
+ 61 57
= 2982 2983
imp 2759 2984
imp 2864 2985
= 2758 8
= 2982 2793
imp 2987 2988
imp 2864 2989
all 2990
= 2982 351
imp 2987 2992
imp 2883 2993
all 2994
all 2995
+ 57 128
= 2997 8
+ 2980 2897
= 2999 351
imp 2998 3000
imp 2883 3001
all 3002
all 3003
all 3004
spec 2913 57 2926
spec 3005 1 3006
spec 2996 57 3007
spec 2991 57 3008
spec 2986 128 3009
mp 2864 3010 2932
mp 2759 3011 2859
mp 2935 2979 3012
mp 2862 2933 3013
mp 2757 2860 3014
= 2661 2754
= 2726 2750
+ 2737 2763
= 2679 3018
= 2669 0
+ 3018 0
= 2680 3021
imp 3020 3022
imp 3019 3023
= 2694 8
= 2690 0
= 2695 11
imp 3026 3027
imp 3025 3028
all 3029
+ 278 439
= 3031 8
+ 3031 20
= 3033 11
imp 616 3034
imp 3032 3035
all 3036
all 3037
spec 941 2726 1397
spec 3038 2661 3039
spec 3030 2750 3040
spec 3024 2754 3041
= 2679 0
+ 945 2747
+ 1233 3044
+ 61 3045
+ 2746 1
+ 2738 3047
+ 1233 3048
+ 54 3049
+ 3046 3050
+ 3045 3049
= 3052 2749
+ 2746 2761
+ 945 3054
+ 2760 1
+ 2739 3056
+ 945 3057
+ 3055 3058
= 3059 2763
+ 61 3055
+ 54 3058
+ 3061 3062
= 3063 2773
imp 3060 3064
imp 2759 3065
+ 2760 2781
+ 2746 3067
+ 2780 1
+ 2764 3069
+ 2746 3070
+ 3068 3071
= 3072 8
+ 61 3068
+ 54 3071
+ 3074 3075
= 3076 2793
imp 3073 3077
imp 2759 3078
all 3079
+ 2780 2800
+ 2760 3081
+ 2799 1
+ 2784 3083
+ 2760 3084
+ 3082 3085
= 3086 8
+ 61 3082
+ 54 3085
+ 3088 3089
= 3090 351
imp 3087 3091
imp 2798 3092
all 3093
all 3094
+ 2799 2818
+ 2780 3096
+ 3097 128
= 3098 8
+ 61 3097
+ 3100 2824
= 3101 351
imp 3099 3102
imp 2798 3103
all 3104
all 3105
all 3106
spec 2840 3045 2853
spec 3107 3049 3108
spec 3095 57 3109
spec 3080 2749 3110
spec 3066 0 3111
mp 2759 3112 2859
+ 3044 3048
= 3114 2748
+ 1 1
= 3116 1
+ 3054 3057
= 3118 2762
+ 54 3054
+ 54 3057
+ 3120 3121
= 3122 2867
imp 3119 3123
imp 3117 3124
+ 3067 3070
= 3126 8
+ 54 3067
+ 54 3070
+ 3128 3129
+ 54 8
= 3130 3131
imp 3127 3132
imp 3117 3133
all 3134
= 3116 20
+ 3081 3084
= 3137 8
+ 54 3081
+ 54 3084
+ 3139 3140
= 3141 351
imp 3138 3142
imp 3136 3143
all 3144
all 3145
+ 3096 128
= 3147 8
+ 54 3096
+ 3149 2824
= 3150 351
imp 3148 3151
imp 3136 3152
all 3153
all 3154
all 3155
+ 2905 2824
= 3157 351
imp 955 3158
imp 3136 3159
all 3160
all 3161
all 3162
all 3163
spec 2924 1 2925
spec 3164 3044 3165
spec 3156 3048 3166
spec 3146 1 3167
spec 3135 2748 3168
spec 3125 8 3169
spec 3 1 1397
mp 3117 3170 3171
+ 2747 3047
= 3173 2747
+ 2761 3056
= 3175 2761
+ 54 2761
+ 61 3056
+ 3177 3178
= 3179 2938
imp 3176 3180
imp 2864 3181
+ 2781 3069
= 3183 8
+ 54 2781
+ 61 3069
+ 3185 3186
= 3187 2793
imp 3184 3188
imp 2864 3189
all 3190
+ 2800 3083
= 3192 8
+ 54 2800
+ 61 3083
+ 3194 3195
= 3196 351
imp 3193 3197
imp 2883 3198
all 3199
all 3200
+ 54 2818
+ 3202 2897
= 3203 351
imp 2965 3204
imp 2883 3205
all 3206
all 3207
all 3208
spec 2913 2747 2926
spec 3209 3047 3210
spec 3201 57 3211
spec 3191 2747 3212
spec 3182 20 3213
mp 2864 3214 2932
+ 54 1
+ 2980 3216
= 3217 2980
imp 2759 3218
imp 3117 3219
= 3217 3131
imp 2987 3221
imp 3117 3222
all 3223
= 3217 351
imp 2987 3225
imp 3136 3226
all 3227
all 3228
+ 2980 2824
= 3230 351
imp 2998 3231
imp 3136 3232
all 3233
all 3234
all 3235
spec 3164 57 3165
spec 3236 1 3237
spec 3229 1 3238
spec 3224 57 3239
spec 3220 128 3240
mp 3117 3241 3171
mp 2759 3242 2859
mp 3174 3215 3243
mp 3115 3172 3244
mp 3053 3113 3245
= 20 3050
= 209 3046
+ 2737 3055
= 9 3249
= 128 0
+ 3249 0
= 2679 3252
imp 3251 3253
imp 3250 3254
= 184 8
= 143 0
= 2694 11
imp 3257 3258
imp 3256 3259
all 3260
= 278 8
+ 278 20
= 3263 11
imp 616 3264
imp 3262 3265
all 3266
all 3267
spec 941 209 1397
spec 3268 20 3269
spec 3261 3046 3270
spec 3255 3050 3271
= 9 0
+ 57 8
= 3274 0
+ 54 3045
+ 945 3047
+ 1233 3277
+ 61 3278
+ 3276 3279
+ 3045 3278
= 3281 3045
+ 2746 3056
+ 945 3283
+ 3055 3284
= 3285 3055
+ 54 3055
+ 61 3284
+ 3287 3288
= 3289 3061
imp 3286 3290
imp 2864 3291
+ 2760 3069
+ 2746 3293
+ 3068 3294
= 3295 8
+ 54 3068
+ 61 3294
+ 3297 3298
= 3299 2793
imp 3296 3300
imp 2864 3301
all 3302
+ 2780 3083
+ 2760 3304
+ 3082 3305
= 3306 8
+ 54 3082
+ 61 3305
+ 3308 3309
= 3310 351
imp 3307 3311
imp 2883 3312
all 3313
all 3314
+ 54 3097
+ 3316 2897
= 3317 351
imp 3099 3318
imp 2883 3319
all 3320
all 3321
all 3322
spec 2913 3045 2926
spec 3323 3278 3324
spec 3315 57 3325
spec 3303 3045 3326
spec 3292 0 3327
mp 2864 3328 2932
+ 3044 3277
= 3330 3044
+ 3054 3283
= 3332 3054
+ 54 3283
+ 3120 3334
= 3335 3120
imp 3333 3336
imp 3117 3337
+ 3067 3293
= 3339 8
+ 54 3293
+ 3128 3341
= 3342 3131
imp 3340 3343
imp 3117 3344
all 3345
+ 3081 3304
= 3347 8
+ 54 3304
+ 3139 3349
= 3350 351
imp 3348 3351
imp 3136 3352
all 3353
all 3354
spec 3156 3277 3166
spec 3355 1 3356
spec 3346 3044 3357
spec 3338 8 3358
mp 3117 3359 3171
+ 54 3056
+ 3177 3361
= 3362 3177
imp 3176 3363
imp 3117 3364
+ 54 3069
+ 3185 3366
= 3367 3131
imp 3184 3368
imp 3117 3369
all 3370
+ 54 3083
+ 3194 3372
= 3373 351
imp 3193 3374
imp 3136 3375
all 3376
all 3377
+ 3202 2824
= 3379 351
imp 2965 3380
imp 3136 3381
all 3382
all 3383
all 3384
spec 3164 2747 3165
spec 3385 3047 3386
spec 3378 1 3387
spec 3371 2747 3388
spec 3365 20 3389
mp 3117 3390 3171
mp 3174 3391 3243
mp 3331 3360 3392
mp 3282 3329 3393
= 0 3279
= 57 3276
+ 1233 3055
= 57 3397
+ 3397 0
= 3274 3399
imp 120 3400
imp 3398 3401
= 57 8
+ 57 20
= 3404 11
imp 616 3405
imp 3403 3406
all 3407
all 3408
spec 941 57 1397
spec 3409 0 3410
spec 3408 3276 3411
spec 3402 3279 3412
= 57 3045
= 57 0
+ 1233 0
= 57 3416
imp 3415 3417
spec 950 0 1397
spec 949 57 3419
spec 3418 3045 3420
= 57 3044
= 57 946
imp 3415 3423
+ 2746 0
= 8 3425
imp 120 3426
all 3427
spec 950 8 1397
spec 3428 57 3429
spec 3424 3044 3430
= 57 2747
= 57 3425
imp 3415 3433
+ 2760 0
= 8 3435
imp 120 3436
all 3437
spec 950 20 1397
spec 3438 57 3439
spec 3434 2747 3440
= 57 57
= 57 3435
imp 3415 3443
+ 2780 0
= 8 3445
imp 120 3446
all 3447
spec 950 128 1397
spec 3448 57 3449
spec 3444 57 3450
refl 57
law 3452
mp 3442 3451 3453
mp 3432 3441 3454
mp 3422 3431 3455
mp 3414 3421 3456
mp 3396 3413 3457
+ 2737 3284
= 0 3459
= 3459 0
add0 0
law 3462
+ 0 3278
+ 8 3284
= 3465 11
= 3284 0
add0 1
law 3468
+ 1 3277
+ 1 3283
= 3471 5
= 3283 0
+ 1 3047
+ 1 3056
= 3475 5
= 3056 0
= 3056 2
spec 55 128 1397
refl 3047
law 3480
subst 3478 2746 1 3479 3481
subst 3477 3116 1 3469 3482
refl 3474
law 3484
subst 3476 3047 1 3483 3485
+ 0 3056
= 3283 3487
spec 55 20 1397
refl 3277
law 3490
subst 3488 945 1 3489 3491
subst 3473 3474 3116 3486 3492
subst 3473 3116 1 3469 3493
refl 3470
law 3495
subst 3472 3277 1 3494 3496
+ 0 3283
= 3284 3498
spec 55 8 1397
refl 3278
law 3501
subst 3499 1233 1 3500 3502
subst 3467 3470 3116 3497 3503
subst 3467 3116 1 3469 3504
refl 3464
law 3506
subst 3466 3278 1 3505 3507
+ 0 3284
= 3459 3509
spec 62 0 1397
refl 3279
law 3512
subst 3510 61 0 3511 3513
subst 3461 3464 2 3508 3514
subst 3461 2 0 3463 3515
subst 3460 3279 0 3516 3513
mp 3395 3458 3517
subst 3275 3280 3046 3394 3518
spec 943 0 1397
subst 3273 266 3046 3519 3520
mp 3248 3272 3521
+ 1233 3058
= 0 3523
= 3523 0
+ 1 20
spec 6 20 1397
+ 1 3049
+ 1 3058
= 3529 5
= 3058 0
+ 1 3048
+ 1 3057
= 3533 5
= 3057 0
+ 20 1
add0 20
law 3537
+ 20 3047
+ 128 3056
= 3540 129
refl 3539
law 3542
subst 3541 3047 1 3483 3543
= 3057 3487
spec 62 20 1397
refl 3048
law 3547
subst 3545 2738 20 3546 3548
subst 3535 3539 3536 3544 3549
subst 3535 3536 20 3538 3550
refl 3532
law 3552
subst 3534 3048 20 3551 3553
+ 0 3057
= 3058 3555
refl 3049
law 3557
subst 3556 1233 1 3500 3558
subst 3531 3532 3526 3554 3559
subst 3531 3526 20 3527 3560
refl 3528
law 3562
subst 3530 3049 20 3561 3563
+ 0 3058
= 3523 3565
spec 55 0 1397
refl 3050
law 3568
subst 3566 54 1 3567 3569
subst 3525 3528 3526 3564 3570
subst 3525 3526 20 3527 3571
subst 3524 3050 20 3572 3569
mp 3247 3522 3573
subst 3043 3051 2750 3246 3574
mp 3017 3042 3575
+ 2737 3277
+ 54 3577
+ 1233 2752
+ 54 3579
+ 3578 3580
+ 3577 3579
= 3582 2753
+ 2738 3283
+ 945 2766
+ 3584 3585
= 3586 2767
+ 54 3584
+ 54 3585
+ 3588 3589
= 3590 2774
imp 3587 3591
imp 3117 3592
+ 2739 3293
+ 2746 2786
+ 3594 3595
= 3596 8
+ 54 3594
+ 54 3595
+ 3598 3599
= 3600 3131
imp 3597 3601
imp 3117 3602
all 3603
+ 2764 3304
+ 2760 2805
+ 3605 3606
= 3607 8
+ 54 3605
+ 54 3606
+ 3609 3610
= 3611 351
imp 3608 3612
imp 3136 3613
all 3614
all 3615
+ 2817 1
+ 2799 3617
+ 2784 3618
+ 3619 128
= 3620 8
+ 54 3619
+ 3622 2824
= 3623 351
imp 3621 3624
imp 3136 3625
all 3626
all 3627
all 3628
spec 3164 3577 3165
spec 3629 3579 3630
spec 3616 1 3631
spec 3604 2753 3632
spec 3593 0 3633
mp 3117 3634 3171
+ 3277 2752
= 3636 2752
+ 3283 2766
= 3638 2766
+ 61 3283
+ 54 2766
+ 3640 3641
= 3642 2868
imp 3639 3643
imp 2759 3644
+ 3293 2786
= 3646 8
+ 61 3293
+ 54 2786
+ 3648 3649
= 3650 2793
imp 3647 3651
imp 2759 3652
all 3653
+ 3304 2805
= 3655 8
+ 61 3304
+ 54 2805
+ 3657 3658
= 3659 351
imp 3656 3660
imp 2798 3661
all 3662
all 3663
+ 3618 128
= 3665 8
+ 61 3618
+ 3667 2824
= 3668 351
imp 3666 3669
imp 2798 3670
all 3671
all 3672
all 3673
spec 2840 3277 2853
spec 3674 2752 3675
spec 3664 57 3676
spec 3654 2752 3677
spec 3645 8 3678
mp 2759 3679 2859
+ 3047 2751
= 3681 2751
+ 3056 2765
= 3683 2765
+ 3361 2939
= 3685 2939
imp 3684 3686
imp 3117 3687
+ 3069 2785
= 3689 8
+ 3366 2948
= 3691 3131
imp 3690 3692
imp 3117 3693
all 3694
+ 3083 2804
= 3696 8
+ 3372 2957
= 3698 351
imp 3697 3699
imp 3136 3700
all 3701
all 3702
+ 3617 128
= 3704 8
+ 54 3617
+ 3706 2824
= 3707 351
imp 3705 3708
imp 3136 3709
all 3710
all 3711
all 3712
spec 3164 3047 3165
spec 3713 2751 3714
spec 3703 1 3715
spec 3695 2751 3716
spec 3688 20 3717
mp 3117 3718 3171
+ 3216 2981
= 3720 2981
imp 3117 3721
imp 2864 3722
= 3116 8
= 3720 2793
imp 3724 3725
imp 2864 3726
all 3727
= 3720 351
imp 3724 3729
imp 2883 3730
all 3731
all 3732
+ 1 128
= 3734 8
+ 3216 2897
= 3736 351
imp 3735 3737
imp 2883 3738
all 3739
all 3740
all 3741
spec 2913 1 2926
spec 3742 1 3743
spec 3733 57 3744
spec 3728 1 3745
spec 3723 128 3746
mp 2864 3747 2932
mp 3117 3748 3171
mp 3682 3719 3749
mp 3637 3680 3750
mp 3583 3635 3751
= 128 3580
= 8 3578
+ 1233 3584
= 20 3755
+ 3755 0
= 2669 3757
imp 3257 3758
imp 3756 3759
= 439 0
= 2690 11
imp 3761 3762
imp 615 3763
all 3764
= 143 8
= 149 11
imp 616 3767
imp 3766 3768
all 3769
all 3770
spec 941 8 1397
spec 3771 128 3772
spec 3765 3578 3773
spec 3760 3580 3774
= 0 3755
= 3755 0
+ 1 8
spec 6 8 1397
+ 1 3577
+ 1 3584
= 3781 5
= 3584 0
+ 8 1
add0 8
law 3785
+ 8 3277
+ 20 3283
= 3788 28
refl 3787
law 3790
subst 3789 3277 1 3494 3791
= 3584 3498
spec 62 8 1397
refl 3577
law 3795
subst 3793 2737 8 3794 3796
subst 3783 3787 3784 3792 3797
subst 3783 3784 8 3786 3798
refl 3780
law 3800
subst 3782 3577 8 3799 3801
+ 0 3584
= 3755 3803
refl 3578
law 3805
subst 3804 54 1 3567 3806
subst 3777 3780 3778 3802 3807
subst 3777 3778 8 3779 3808
subst 3776 3578 8 3809 3806
mp 3754 3775 3810
+ 1233 3585
= 0 3812
= 3812 0
spec 6 128 1397
+ 1 3579
+ 1 3585
= 3817 5
= 3585 0
+ 1 2752
+ 1 2766
= 3821 5
= 2766 0
+ 1 2751
+ 1 2765
= 3825 5
= 2765 0
+ 128 1
add0 128
law 3829
= 2765 2
spec 62 128 1397
refl 2751
law 3833
subst 3831 2739 128 3832 3834
subst 3827 3828 128 3830 3835
refl 3824
law 3837
subst 3826 2751 128 3836 3838
+ 0 2765
= 2766 3840
refl 2752
law 3842
subst 3841 945 1 3489 3843
subst 3823 3824 3734 3839 3844
subst 3823 3734 128 3815 3845
refl 3820
law 3847
subst 3822 2752 128 3846 3848
+ 0 2766
= 3585 3850
refl 3579
law 3852
subst 3851 1233 1 3500 3853
subst 3819 3820 3734 3849 3854
subst 3819 3734 128 3815 3855
refl 3816
law 3857
subst 3818 3579 128 3856 3858
+ 0 3585
= 3812 3860
refl 3580
law 3862
subst 3861 54 1 3567 3863
subst 3814 3816 3734 3859 3864
subst 3814 3734 128 3815 3865
subst 3813 3580 128 3866 3863
mp 3753 3811 3867
subst 3020 3581 2754 3752 3868
mp 3016 3576 3869
subst 2745 2755 2743 3015 3870
refl 2727
law 3872
subst 2744 2727 2743 3871 3873
+ 54 3278
+ 2743 3875
+ 2742 3278
= 3877 2742
+ 2771 3284
= 3879 2771
+ 54 3284
+ 2776 3881
= 3882 2776
imp 3880 3883
imp 2759 3884
+ 2784 57
+ 2764 3886
+ 2739 3887
+ 3888 3294
= 3889 8
+ 61 3888
+ 54 3294
+ 3891 3892
= 3893 2793
imp 3890 3894
imp 2759 3895
all 3896
+ 2803 57
+ 2784 3898
+ 2764 3899
+ 3900 3305
= 3901 8
+ 61 3900
+ 54 3305
+ 3903 3904
= 3905 351
imp 3902 3906
imp 2798 3907
all 3908
all 3909
* 57 1048
+ 3911 57
+ 2803 3912
+ 2784 3913
+ 3914 128
= 3915 8
+ 61 3914
+ 3917 2824
= 3918 351
imp 3916 3919
imp 2798 3920
all 3921
all 3922
all 3923
spec 2840 2742 2853
spec 3924 3278 3925
spec 3910 57 3926
spec 3897 2742 3927
spec 3885 0 3928
mp 2759 3929 2859
+ 2741 3277
= 3931 2741
+ 2770 3283
= 3933 2770
+ 2870 3334
= 3935 2870
imp 3934 3936
imp 2759 3937
+ 3887 3293
= 3939 8
+ 61 3887
+ 3941 3341
= 3942 2793
imp 3940 3943
imp 2759 3944
all 3945
+ 3899 3304
= 3947 8
+ 61 3899
+ 3949 3349
= 3950 351
imp 3948 3951
imp 2798 3952
all 3953
all 3954
+ 3913 128
= 3956 8
+ 61 3913
+ 3958 2824
= 3959 351
imp 3957 3960
imp 2798 3961
all 3962
all 3963
all 3964
spec 2840 2741 2853
spec 3965 3277 3966
spec 3955 57 3967
spec 3946 2741 3968
spec 3938 8 3969
mp 2759 3970 2859
+ 2740 3047
= 3972 2740
+ 2769 3056
= 3974 2769
+ 2941 3361
= 3976 2941
imp 3975 3977
imp 2759 3978
+ 3886 3069
= 3980 8
+ 61 3886
+ 3982 3366
= 3983 2793
imp 3981 3984
imp 2759 3985
all 3986
+ 3898 3083
= 3988 8
+ 61 3898
+ 3990 3372
= 3991 351
imp 3989 3992
imp 2798 3993
all 3994
all 3995
+ 3912 128
= 3997 8
+ 61 3912
+ 3999 2824
= 4000 351
imp 3998 4001
imp 2798 4002
all 4003
all 4004
all 4005
spec 2840 2740 2853
spec 4006 3047 4007
spec 3996 57 4008
spec 3987 2740 4009
spec 3979 20 4010
mp 2759 4011 2859
+ 2983 3216
= 4013 2983
imp 2759 4014
imp 2759 4015
= 4013 2793
imp 2987 4017
imp 2759 4018
all 4019
= 4013 351
imp 2987 4021
imp 2798 4022
all 4023
all 4024
+ 2983 2824
= 4026 351
imp 2998 4027
imp 2798 4028
all 4029
all 4030
all 4031
spec 2840 57 2853
spec 4032 1 4033
spec 4025 57 4034
spec 4020 57 4035
spec 4016 128 4036
mp 2759 4037 2859
mp 2759 4038 2859
mp 3973 4012 4039
mp 3932 3971 4040
mp 3878 3930 4041
= 1 3875
= 2728 2743
+ 2737 2771
= 2671 4045
= 1 0
+ 4045 0
= 2735 4048
imp 4047 4049
imp 4046 4050
= 2692 8
+ 2692 1
= 4053 11
imp 4047 4054
imp 4052 4055
all 4056
= 2713 8
+ 2713 20
= 4059 11
imp 616 4060
imp 4058 4061
all 4062
all 4063
spec 941 2728 1397
spec 4064 1 4065
spec 4057 2743 4066
spec 4051 3875 4067
= 2671 0
+ 57 2677
+ 57 2670
= 4071 0
+ 2738 2751
+ 2737 4073
+ 61 4074
+ 3276 4075
+ 3045 4074
= 4077 2742
+ 2739 2765
+ 2738 4079
+ 3055 4080
= 4081 2771
+ 61 4080
+ 3287 4083
= 4084 2776
imp 4082 4085
imp 2864 4086
+ 2764 2785
+ 2739 4088
+ 3068 4089
= 4090 8
+ 61 4089
+ 3297 4092
= 4093 2793
imp 4091 4094
imp 2864 4095
all 4096
+ 2784 2804
+ 2764 4098
+ 3082 4099
= 4100 8
+ 61 4099
+ 3308 4102
= 4103 351
imp 4101 4104
imp 2883 4105
all 4106
all 4107
spec 3323 4074 3324
spec 4108 57 4109
spec 4097 2742 4110
spec 4087 0 4111
mp 2864 4112 2932
+ 3044 4073
= 4114 2741
+ 3054 4079
= 4116 2770
+ 61 4079
+ 3120 4118
= 4119 2870
imp 4117 4120
imp 2864 4121
+ 3067 4088
= 4123 8
+ 61 4088
+ 3128 4125
= 4126 2793
imp 4124 4127
imp 2864 4128
all 4129
+ 3081 4098
= 4131 8
+ 61 4098
+ 3139 4133
= 4134 351
imp 4132 4135
imp 2883 4136
all 4137
all 4138
+ 3149 2897
= 4140 351
imp 3148 4141
imp 2883 4142
all 4143
all 4144
all 4145
spec 2913 3044 2926
spec 4146 4073 4147
spec 4139 57 4148
spec 4130 2741 4149
spec 4122 8 4150
mp 2864 4151 2932
+ 61 2765
+ 3177 4153
= 4154 2941
imp 2937 4155
imp 2864 4156
+ 61 2785
+ 3185 4158
= 4159 2793
imp 2946 4160
imp 2864 4161
all 4162
+ 61 2804
+ 3194 4164
= 4165 351
imp 2955 4166
imp 2883 4167
all 4168
all 4169
spec 3209 2751 3210
spec 4170 57 4171
spec 4163 2740 4172
spec 4157 20 4173
mp 2864 4174 2932
mp 2935 4175 3012
mp 4115 4152 4176
mp 4078 4113 4177
= 2677 4075
= 2670 0
= 4071 3399
imp 4180 4181
imp 3398 4182
= 2691 0
+ 57 2691
= 4185 11
imp 4184 4186
imp 3403 4187
all 4188
spec 3409 2677 3410
spec 4189 3276 4190
spec 4183 4075 4191
mp 3396 4192 3457
+ 61 3049
+ 2754 4194
+ 2753 3049
= 4196 4074
+ 2767 3058
= 4198 4080
+ 61 3058
+ 2774 4200
= 4201 4083
imp 4199 4202
imp 2864 4203
+ 2787 3071
= 4205 8
+ 61 3071
+ 2791 4207
= 4208 2793
imp 4206 4209
imp 2864 4210
all 4211
+ 2806 3085
= 4213 8
+ 61 3085
+ 2810 4215
= 4216 351
imp 4214 4217
imp 2883 4218
all 4219
all 4220
+ 3911 1
+ 2799 4222
+ 2784 4223
+ 4224 128
= 4225 8
+ 54 4224
+ 4227 2897
= 4228 351
imp 4226 4229
imp 2883 4230
all 4231
all 4232
all 4233
spec 2913 2753 2926
spec 4234 3049 4235
spec 4221 57 4236
spec 4212 4074 4237
spec 4204 0 4238
mp 2864 4239 2932
+ 2752 3048
= 4241 4073
+ 2766 3057
= 4243 4079
+ 2868 3121
= 4245 4118
imp 4244 4246
imp 2759 4247
+ 2786 3070
= 4249 8
+ 2877 3129
= 4251 2793
imp 4250 4252
imp 2759 4253
all 4254
+ 2805 3084
= 4256 8
+ 2887 3140
= 4258 351
imp 4257 4259
imp 2798 4260
all 4261
all 4262
+ 4223 128
= 4264 8
+ 61 4223
+ 4266 2824
= 4267 351
imp 4265 4268
imp 2798 4269
all 4270
all 4271
all 4272
spec 2840 2752 2853
spec 4273 3048 4274
spec 4263 57 4275
spec 4255 4073 4276
spec 4248 8 4277
mp 2759 4278 2859
+ 2751 3047
= 4280 2751
+ 2765 3056
= 4282 2765
+ 2939 3178
= 4284 4153
imp 4283 4285
imp 2864 4286
+ 2785 3069
= 4288 8
+ 2948 3186
= 4290 2793
imp 4289 4291
imp 2864 4292
all 4293
+ 2804 3083
= 4295 8
+ 2957 3195
= 4297 351
imp 4296 4298
imp 2883 4299
all 4300
all 4301
+ 4222 128
= 4303 8
+ 54 4222
+ 4305 2897
= 4306 351
imp 4304 4307
imp 2883 4308
all 4309
all 4310
all 4311
spec 2913 2751 2926
spec 4312 3047 4313
spec 4302 57 4314
spec 4294 2751 4315
spec 4287 20 4316
mp 2864 4317 2932
+ 2981 3216
= 4319 2981
imp 3117 4320
imp 2759 4321
= 4319 2793
imp 3724 4323
imp 2759 4324
all 4325
= 4319 351
imp 3724 4327
imp 2798 4328
all 4329
all 4330
+ 2981 2824
= 4332 351
imp 3735 4333
imp 2798 4334
all 4335
all 4336
all 4337
spec 2840 1 2853
spec 4338 1 4339
spec 4331 57 4340
spec 4326 1 4341
spec 4322 128 4342
mp 2759 4343 2859
mp 3117 4344 3171
mp 4281 4318 4345
mp 4242 4279 4346
mp 4197 4240 4347
= 45 4194
+ 1233 2767
= 2669 4350
= 2661 0
+ 4350 0
= 2670 4353
imp 4352 4354
imp 4351 4355
= 2690 8
= 2691 11
imp 3020 4358
imp 4357 4359
all 4360
= 2711 8
+ 2711 20
= 4363 11
imp 616 4364
imp 4362 4365
all 4366
all 4367
spec 941 2661 1397
spec 4368 45 4369
spec 4361 2754 4370
spec 4356 4194 4371
mp 3016 4372 3869
+ 3279 3050
+ 3278 3049
= 4375 3049
+ 3284 3058
= 4377 3058
+ 3288 3062
= 4379 4200
imp 4378 4380
imp 2759 4381
+ 3294 3071
= 4383 8
+ 3298 3075
= 4385 2793
imp 4384 4386
imp 2759 4387
all 4388
+ 3305 3085
= 4390 8
+ 3309 3089
= 4392 351
imp 4391 4393
imp 2798 4394
all 4395
all 4396
+ 2780 3618
+ 4398 128
= 4399 8
+ 61 4398
+ 4401 2824
= 4402 351
imp 4400 4403
imp 2798 4404
all 4405
all 4406
all 4407
spec 2840 3278 2853
spec 4408 3049 4409
spec 4397 57 4410
spec 4389 3049 4411
spec 4382 0 4412
mp 2759 4413 2859
+ 3277 3048
= 4415 3048
+ 3283 3057
= 4417 3057
+ 3334 3121
= 4419 3121
imp 4418 4420
imp 3117 4421
+ 3293 3070
= 4423 8
+ 3341 3129
= 4425 3131
imp 4424 4426
imp 3117 4427
all 4428
+ 3304 3084
= 4430 8
+ 3349 3140
= 4432 351
imp 4431 4433
imp 3136 4434
all 4435
all 4436
+ 54 3618
+ 4438 2824
= 4439 351
imp 3666 4440
imp 3136 4441
all 4442
all 4443
all 4444
spec 3164 3277 3165
spec 4445 3048 4446
spec 4437 1 4447
spec 4429 3048 4448
spec 4422 8 4449
mp 3117 4450 3171
+ 3047 3047
= 4452 3047
+ 3056 3056
= 4454 3056
+ 3361 3178
= 4456 3178
imp 4455 4457
imp 2864 4458
+ 3069 3069
= 4460 8
+ 3366 3186
= 4462 2793
imp 4461 4463
imp 2864 4464
all 4465
+ 3083 3083
= 4467 8
+ 3372 3195
= 4469 351
imp 4468 4470
imp 2883 4471
all 4472
all 4473
+ 3706 2897
= 4475 351
imp 3705 4476
imp 2883 4477
all 4478
all 4479
all 4480
spec 2913 3047 2926
spec 4481 3047 4482
spec 4474 57 4483
spec 4466 3047 4484
spec 4459 20 4485
mp 2864 4486 2932
+ 3216 3216
= 4488 3216
imp 3117 4489
imp 3117 4490
= 4488 3131
imp 3724 4492
imp 3117 4493
all 4494
= 4488 351
imp 3724 4496
imp 3136 4497
all 4498
all 4499
+ 3216 2824
= 4501 351
imp 3735 4502
imp 3136 4503
all 4504
all 4505
all 4506
spec 3164 1 3165
spec 4507 1 4508
spec 4500 1 4509
spec 4495 1 4510
spec 4491 128 4511
mp 3117 4512 3171
mp 3117 4513 3171
mp 4453 4487 4514
mp 4416 4451 4515
mp 4376 4414 4516
= 8 3459
+ 3459 0
= 2661 4519
imp 3251 4520
imp 4518 4521
= 2669 11
imp 3257 4523
imp 40 4524
all 4525
spec 941 0 1397
spec 940 20 4527
spec 4526 3279 4528
spec 4522 3050 4529
mp 3395 4530 3517
mp 3247 4531 3573
subst 4352 4374 4194 4517 4532
mp 4349 4373 4533
subst 4180 4195 4075 4348 4534
mp 4179 4193 4535
subst 4072 4076 2743 4178 4536
spec 943 2677 1397
subst 4069 4070 2743 4537 4538
mp 4044 4068 4539
= 1 3278
= 1 3416
imp 4047 4542
spec 949 1 3419
spec 4543 3278 4544
= 1 3277
= 1 946
imp 4047 4547
spec 3428 1 3429
spec 4548 3277 4549
= 1 3047
= 1 3425
imp 4047 4552
spec 3438 1 3439
spec 4553 3047 4554
= 1 1
= 1 3435
imp 4047 4557
spec 3448 1 3449
spec 4558 1 4559
refl 1
law 4561
mp 4556 4560 4562
mp 4551 4555 4563
mp 4546 4550 4564
mp 4541 4545 4565
mp 4043 4540 4566
subst 2736 3876 2743 4042 4567
subst 2736 2743 2727 3874 4568
mp 2733 2734 4569
intro 4570
mp 2689 2731 4571
+ 2669 0
= 4573 2661
imp 4574 95
all 4575
imp 4576 95
+ 2679 0
= 4578 2669
imp 4579 95
all 4580
imp 4581 95
+ 2694 0
= 4583 2690
imp 4584 95
all 4585
imp 4586 95
+ 2690 0
= 4588 8
imp 4589 95
all 4590
imp 4591 95
+ 2690 8
= 2700 4593
imp 4594 95
all 4595
imp 4596 95
imp 4592 4597
imp 4587 4598
+ 3031 0
= 4600 2711
imp 4601 95
all 4602
imp 4603 95
+ 3033 0
+ 2711 8
= 4605 4606
imp 4607 95
all 4608
imp 4609 95
imp 124 4610
imp 4604 4611
all 4612
+ 573 731
+ 4614 0
= 4615 128
imp 4616 95
all 4617
imp 4618 95
+ 4614 20
+ 4620 0
= 4621 151
imp 4622 95
all 4623
imp 4624 95
imp 124 4625
imp 4619 4626
all 4627
all 4628
spec 160 2726 1397
spec 4629 2661 4630
spec 4613 2661 4631
spec 4599 45 4632
= 185 128
imp 4634 95
all 4635
imp 4636 95
= 144 8
imp 4638 95
all 4639
imp 4640 95
= 4583 151
imp 4642 95
all 4643
imp 4644 95
imp 4641 4645
imp 4637 4646
= 595 143
imp 4648 95
all 4649
imp 4650 95
+ 3263 0
+ 143 8
= 4652 4653
imp 4654 95
all 4655
imp 4656 95
imp 124 4657
imp 4651 4658
all 4659
+ 573 20
+ 4661 0
= 4662 151
imp 4663 95
all 4664
imp 4665 95
imp 124 4666
imp 921 4667
all 4668
all 4669
spec 160 209 1397
spec 4670 8 4671
spec 4660 20 4672
spec 4647 128 4673
mp 350 4674 1397
mp 2660 4675 1397
mp 4582 4633 4676
= 2661 45
imp 3020 4592
spec 126 2661 1397
spec 4679 45 4680
= 0 2661
refl 45
law 4683
subst 4682 45 2661 1397 4684
mp 4678 4681 4685
mp 4577 4677 4686
mp 2685 4572 4687
mp 2676 2678 4688
intro 4689
intro 4690
intro 4691
gen 4692
gen 4693
gen 4694
gen 4695
spec 2668 1218 4696
spec 2656 1213 4697
spec 2643 1216 4698
spec 2627 1211 4699
mp 2599 4700 1397
mp 2606 4701 1397
mp 1220 4702 1397
intro 4703
+ 2613 0
= 4705 2616
imp 4706 95
all 4707
imp 4708 95
* 2616 8
= 2615 4710
imp 4711 95
all 4712
imp 4713 95
imp 124 4714
imp 4709 4715
+ 2628 0
= 4717 2631
imp 4718 95
all 4719
imp 4720 95
* 2628 20
+ 4722 0
* 2631 8
= 4723 4724
imp 4725 95
all 4726
imp 4727 95
imp 124 4728
imp 4721 4729
all 4730
* 1067 1084
+ 4732 0
= 4733 128
imp 4734 95
all 4735
imp 4736 95
* 4732 20
+ 4738 0
= 4739 164
imp 4740 95
all 4741
imp 4742 95
imp 124 4743
imp 4737 4744
all 4745
all 4746
spec 173 1212 1397
spec 4747 1217 4748
spec 4731 0 4749
spec 4716 0 4750
mp 1210 4751 1397
spec 113 0 1397
mp 113 4752 4753
mp 2606 4704 4754
intro 4755
= 144 143
imp 4757 95
all 4758
imp 4759 95
* 143 1048
s 4761
+ 4762 0
= 4763 2607
imp 4764 95
all 4765
imp 4766 95
+ 439 0
= 4768 8
imp 4769 95
all 4770
imp 4771 95
* 4761 439
s 4773
+ 4774 0
* 2607 8
= 4775 4776
imp 4777 95
all 4778
imp 4779 95
imp 4772 4780
imp 1664 4781
imp 4767 4782
* 439 1067
s 4784
+ 4785 0
* 143 1067
= 4786 4787
imp 4788 95
all 4789
imp 4790 95
* 4784 20
s 4792
+ 4793 0
* 4787 8
= 4794 4795
imp 4796 95
all 4797
imp 4798 95
imp 124 4799
imp 346 4800
imp 4791 4801
all 4802
* 731 1084
s 4804
+ 4805 0
= 4806 128
imp 4807 95
all 4808
imp 4809 95
* 4804 20
s 4811
+ 4812 0
= 4813 164
imp 4814 95
all 4815
imp 4816 95
imp 124 4817
imp 346 4818
imp 4810 4819
all 4820
all 4821
spec 933 745 1397
spec 4822 1215 4823
spec 4803 128 4824
spec 4783 128 4825
mp 2591 4826 1397
mp 659 4827 1397
spec 113 128 1397
mp 4760 4828 4829
mp 2599 4756 4830
intro 4831
+ 731 0
= 4833 731
imp 4834 95
all 4835
imp 4836 95
+ 1048 0
= 4838 8
imp 4839 95
all 4840
imp 4841 95
= 4763 164
imp 4843 95
all 4844
imp 4845 95
imp 4842 4846
imp 1807 4847
imp 921 4848
+ 575 0
= 4850 143
imp 4851 95
all 4852
imp 4853 95
s 1075
+ 4855 0
= 4856 473
imp 4857 95
all 4858
imp 4859 95
imp 124 4860
imp 346 4861
imp 4854 4862
all 4863
s 731
+ 4865 0
= 4866 128
imp 4867 95
all 4868
imp 4869 95
s 1071
+ 4871 0
= 4872 164
imp 4873 95
all 4874
imp 4875 95
imp 124 4876
imp 346 4877
imp 4870 4878
all 4879
all 4880
spec 933 20 1397
spec 4881 8 4882
spec 4864 439 4883
spec 4849 439 4884
mp 2583 4885 1397
mp 1203 4886 1397
spec 113 439 1397
mp 4837 4887 4888
mp 2591 4832 4889
intro 4890
imp 693 95
imp 137 95
imp 4893 300
spec 571 8 1397
spec 4894 20 4895
mp 4892 4896 1397
mp 2583 4891 4897
intro 4898
dne 4899
intro 4900
intro 4901
intro 4902
intro 4903
gen 4904
gen 4905
gen 4906
gen 4907
gen 4908
gen 4909
gen 4910
mp 1231 1397 4911
mp 340 1397 1397
spec 773 0 1397
= 51 8
spec 253 1 1397
* 8 1
= 4917 0
refl 8
law 4919
subst 341 8 1 1397 4920
mul0 0
law 4922
subst 4918 1 8 4921 4923
mp 4915 4916 4924
intro 4925
mp 255 4914 4926
spec 96 57 1397
spec 59 0 1397
mp 59 4928 4929
intro 4930
mp 98 4927 4931
mp 771 4913 4932
intro 4933
intro 4934
= 5 20
imp 4936 95
all 4937
imp 4938 95
= 28 1
imp 4940 95
all 4941
imp 4942 95
= 11 128
imp 4944 95
all 4945
imp 4946 95
imp 4947 616
imp 137 4948
spec 230 8 1397
spec 4949 1 4950
imp 346 95
imp 270 95
imp 4953 249
spec 972 1 1397
spec 4954 8 4955
+ 1237 20
s 4957
+ 4958 0
= 4959 4957
imp 4960 95
all 4961
imp 4962 95
+ 1236 54
+ 4964 8
spec 197 4965 1397
+ 1234 57
+ 4967 0
= 4968 4957
imp 4969 95
all 4970
imp 4971 95
= 4959 4967
imp 4973 95
all 4974
imp 4975 95
+ 1236 945
+ 4977 128
s 4978
+ 4979 0
* 128 57
+ 4981 945
+ 4982 57
= 4980 4983
imp 4984 95
all 4985
imp 4986 95
+ 4983 0
= 4988 8
imp 4989 95
all 4990
imp 4991 95
= 4980 8
imp 4993 95
all 4994
imp 4995 95
imp 4992 4996
imp 4987 4997
+ 1236 2746
+ 4999 143
s 5000
+ 5001 0
= 5002 20
imp 5003 95
all 5004
imp 5005 95
= 5002 8
imp 5007 95
all 5008
imp 5009 95
imp 124 5010
imp 5006 5011
all 5012
* 8 57
+ 5014 54
+ 5015 57
s 4965
spec 141 5017 1397
spec 5013 5016 5018
spec 4998 4965 5019
+ 5017 1
= 5021 5016
spec 4974 1 1397
+ 4958 1
= 5024 0
+ 2737 57
+ 54 5026
= 0 4967
= 4967 0
+ 2737 1
+ 54 5030
+ 1233 57
+ 54 5032
+ 5031 5033
+ 5030 5032
= 5035 5026
+ 2738 1
+ 945 57
+ 5037 5038
+ 2738 57
= 5039 5040
+ 54 5037
+ 54 5038
+ 5042 5043
+ 54 5040
= 5044 5045
imp 5041 5046
imp 3117 5047
+ 2751 2747
= 5049 8
+ 54 2751
+ 54 2747
+ 5051 5052
= 5053 3131
imp 5050 5054
imp 3117 5055
all 5056
+ 2765 2761
= 5058 8
+ 2939 3177
= 5060 351
imp 5059 5061
imp 3136 5062
all 5063
all 5064
+ 2785 128
= 5066 8
+ 2948 2824
= 5068 351
imp 5067 5069
imp 3136 5070
all 5071
all 5072
all 5073
spec 3164 5030 3165
spec 5074 5032 5075
spec 5065 1 5076
spec 5057 5026 5077
spec 5048 0 5078
mp 3117 5079 3171
+ 2981 2980
= 5081 2983
imp 2864 5082
imp 2759 5083
= 2863 8
= 5081 2793
imp 5085 5086
imp 2759 5087
all 5088
= 5081 351
imp 5085 5090
imp 2798 5091
all 5092
all 5093
spec 4338 57 4339
spec 5094 57 5095
spec 5089 57 5096
spec 5084 8 5097
mp 2759 5098 2859
mp 2864 5099 2932
mp 5036 5080 5100
= 57 5033
= 5015 5031
+ 1233 5037
= 1234 5104
+ 5104 0
= 4967 5106
imp 3415 5107
imp 5105 5108
= 4982 8
= 4983 11
imp 3415 5111
imp 5110 5112
all 5113
* 143 57
+ 5115 2746
= 5116 8
+ 5116 20
= 5118 11
imp 616 5119
imp 5117 5120
all 5121
all 5122
spec 941 5015 1397
spec 5123 57 5124
spec 5114 5031 5125
spec 5109 5033 5126
= 1234 0
+ 1233 1
+ 54 5129
+ 5031 5130
+ 5030 5129
= 5132 5030
+ 945 1
+ 5037 5134
= 5135 5037
+ 54 5134
+ 5042 5137
= 5138 5042
imp 5136 5139
imp 3117 5140
= 4280 8
+ 54 3047
+ 5051 5143
= 5144 3131
imp 5142 5145
imp 3117 5146
all 5147
= 4282 8
+ 2939 3361
= 5150 351
imp 5149 5151
imp 3136 5152
all 5153
all 5154
spec 5074 5129 5075
spec 5155 1 5156
spec 5148 5030 5157
spec 5141 0 5158
mp 3117 5159 3171
spec 4322 8 4342
mp 2759 5161 2859
mp 3117 5162 3171
mp 5133 5160 5163
= 54 5130
= 5014 5031
= 1232 5104
= 1233 0
= 1234 5106
imp 5168 5169
imp 5167 5170
= 4981 8
= 945 0
= 4982 11
imp 5173 5174
imp 5172 5175
all 5176
= 5115 8
+ 5115 20
= 5179 11
imp 616 5180
imp 5178 5181
all 5182
all 5183
spec 941 5014 1397
spec 5184 54 5185
spec 5177 5031 5186
spec 5171 5130 5187
= 1232 0
= 2738 0
* 57 5031
* 57 5030
= 5192 5030
* 57 1
= 5194 1
* 57 5037
= 5196 5037
* 57 5042
= 5198 5042
imp 5197 5199
imp 5195 5200
* 57 2751
= 5202 8
* 57 5051
= 5204 3131
imp 5203 5205
imp 5195 5206
all 5207
= 5194 20
* 57 2765
= 5210 8
* 57 2939
= 5212 351
imp 5211 5213
imp 5209 5214
all 5215
all 5216
= 2739 8
* 57 2824
= 5219 351
imp 5218 5220
imp 5209 5221
all 5222
all 5223
all 5224
= 2764 20
* 57 985
= 5227 351
imp 5218 5228
imp 5226 5229
all 5230
all 5231
all 5232
all 5233
spec 994 57 1397
spec 5234 1 5235
spec 5225 5030 5236
spec 5217 1 5237
spec 5208 5030 5238
spec 5201 0 5239
spec 52 57 1397
mp 5195 5240 5241
* 57 57
= 5243 57
* 57 2981
= 5245 2981
imp 5195 5246
imp 5244 5247
= 5194 8
= 5245 2793
imp 5249 5250
imp 5244 5251
all 5252
= 5243 20
= 5245 351
imp 5249 5255
imp 5254 5256
all 5257
all 5258
* 57 2897
= 5260 351
imp 5218 5261
imp 5254 5262
all 5263
all 5264
all 5265
spec 5234 57 5235
spec 5266 1 5267
spec 5259 57 5268
spec 5253 1 5269
spec 5248 8 5270
spec 59 57 1397
mp 5244 5271 5272
mp 5195 5273 5241
mp 5193 5242 5274
= 8 5031
= 2738 61
imp 616 5277
imp 3442 5278
= 2739 65
imp 3251 5280
imp 3403 5281
all 5282
= 2738 65
imp 616 5284
imp 3403 5285
all 5286
all 5287
spec 979 57 1397
spec 5288 8 5289
spec 5283 57 5290
spec 5279 5031 5291
mp 3442 5292 3453
= 0 5104
= 5104 0
+ 1 5030
+ 1 5037
= 5297 5
= 5037 0
= 5037 2
refl 5030
law 5301
subst 5300 2737 8 3794 5302
subst 5299 3784 8 3786 5303
refl 5296
law 5305
subst 5298 5030 8 5304 5306
+ 0 5037
= 5104 5308
refl 5031
law 5310
subst 5309 54 1 3567 5311
subst 5295 5296 3778 5307 5312
subst 5295 3778 8 3779 5313
subst 5294 5031 8 5314 5311
mp 5276 5293 5315
subst 5190 5191 5031 5275 5316
* 0 20
= 76 5318
spec 72 8 1397
spec 5319 57 5320
subst 5189 2737 5031 5317 5321
mp 5166 5188 5322
+ 61 5129
* 1 5324
* 1 5129
= 5326 5129
= 1236 1
* 1 5134
= 5329 5134
+ 61 5134
* 1 5331
= 5332 5137
imp 5330 5333
imp 5328 5334
* 1 3047
= 5336 8
+ 61 3047
* 1 5338
= 5339 3131
imp 5337 5340
imp 5328 5341
all 5342
= 1236 20
* 1 3056
= 5345 8
* 1 3178
= 5347 351
imp 5346 5348
imp 5344 5349
all 5350
all 5351
= 2746 8
* 1 2897
= 5354 351
imp 5353 5355
imp 5344 5356
all 5357
all 5358
all 5359
= 2760 20
* 1 985
= 5362 351
imp 5353 5363
imp 5361 5364
all 5365
all 5366
all 5367
all 5368
spec 994 1 1397
spec 5369 57 5370
spec 5360 5129 5371
spec 5352 1 5372
spec 5343 5129 5373
spec 5335 0 5374
spec 55 57 1397
mp 5328 5375 5376
* 1 1
= 5378 1
* 1 3216
= 5380 3216
imp 5379 5381
imp 5379 5382
= 5378 8
= 5380 3131
imp 5384 5385
imp 5379 5386
all 5387
= 5378 20
= 5380 351
imp 5384 5390
imp 5389 5391
all 5392
all 5393
* 1 2824
= 5395 351
imp 5353 5396
imp 5389 5397
all 5398
all 5399
all 5400
spec 5369 1 5370
spec 5401 1 5402
spec 5394 1 5403
spec 5388 1 5404
spec 5383 8 5405
spec 52 1 1397
mp 5379 5406 5407
mp 5379 5408 5407
mp 5327 5377 5409
= 0 5324
= 1233 54
imp 120 5412
imp 4556 5413
= 1 8
= 945 65
imp 616 5416
imp 5415 5417
all 5418
all 5419
spec 979 1 1397
spec 5420 0 5421
spec 5419 1 5422
spec 5414 5324 5423
mp 4556 5424 4562
+ 2737 5134
= 0 5426
= 5426 0
+ 0 5129
+ 8 5134
= 5430 11
= 5134 0
= 5134 2
refl 5129
law 5434
subst 5433 1233 1 3500 5435
subst 5432 3116 1 3469 5436
refl 5429
law 5438
subst 5431 5129 1 5437 5439
+ 0 5134
= 5426 5441
refl 5324
law 5443
subst 5442 61 0 3511 5444
subst 5428 5429 2 5440 5445
subst 5428 2 0 3463 5446
subst 5427 5324 0 5447 5444
mp 5411 5425 5448
subst 5168 5325 5130 5410 5449
mp 5165 5323 5450
subst 5128 5131 5031 5164 5451
mp 5103 5127 5452
= 2758 0
+ 5033 5130
+ 5032 5129
= 5456 5032
+ 5038 5134
= 5458 5038
+ 5043 5137
= 5460 5043
imp 5459 5461
imp 3117 5462
= 3173 8
+ 5052 5143
= 5465 3131
imp 5464 5466
imp 3117 5467
all 5468
= 3175 8
= 3362 351
imp 5470 5471
imp 3136 5472
all 5473
all 5474
+ 2781 128
= 5476 8
+ 3185 2824
= 5478 351
imp 5477 5479
imp 3136 5480
all 5481
all 5482
all 5483
spec 3164 5032 3165
spec 5484 5129 5485
spec 5475 1 5486
spec 5469 5032 5487
spec 5463 0 5488
mp 3117 5489 3171
spec 3220 8 3240
mp 3117 5491 3171
mp 2759 5492 2859
mp 5457 5490 5493
= 1 5130
+ 1233 5038
= 57 5496
+ 5496 0
= 2758 5498
imp 4047 5499
imp 5497 5500
= 2758 11
imp 4047 5502
imp 3403 5503
all 5504
spec 3409 1 3410
spec 5505 5033 5506
spec 5501 5130 5507
= 57 5032
spec 3418 5032 3420
spec 3424 57 3430
mp 3442 5511 3453
mp 5509 5510 5512
mp 5102 5508 5513
= 1 5129
spec 4543 5129 4544
spec 4548 1 4549
mp 4556 5517 4562
mp 5515 5516 5518
mp 5495 5514 5519
subst 5454 5455 5033 5494 5520
spec 943 1 1397
subst 3415 2758 5033 5521 5522
mp 5102 5453 5523
subst 5029 5034 5027 5101 5524
refl 5016
law 5526
subst 5028 5016 5027 5525 5527
+ 5027 5130
+ 5026 5129
= 5530 5026
+ 5040 5134
= 5532 5040
+ 5045 5137
= 5534 5045
imp 5533 5535
imp 3117 5536
= 3972 8
+ 54 2740
+ 5539 5143
= 5540 3131
imp 5538 5541
imp 3117 5542
all 5543
= 3974 8
+ 54 2769
+ 5546 3361
= 5547 351
imp 5545 5548
imp 3136 5549
all 5550
all 5551
+ 3886 128
= 5553 8
+ 54 3886
+ 5555 2824
= 5556 351
imp 5554 5557
imp 3136 5558
all 5559
all 5560
all 5561
spec 3164 5026 3165
spec 5562 5129 5563
spec 5552 1 5564
spec 5544 5026 5565
spec 5537 0 5566
mp 3117 5567 3171
spec 4016 8 4036
mp 2759 5569 2859
mp 2759 5570 2859
mp 5531 5568 5571
= 5017 5027
+ 1233 5040
= 4958 5574
+ 5574 0
= 5024 5576
imp 4047 5577
imp 5575 5578
= 4979 8
+ 4979 1
= 5581 11
imp 4047 5582
imp 5580 5583
all 5584
= 5001 8
+ 5001 20
= 5587 11
imp 616 5588
imp 5586 5589
all 5590
all 5591
spec 941 5017 1397
spec 5592 1 5593
spec 5585 5027 5594
spec 5579 5130 5595
= 4958 0
+ 57 4965
+ 57 4957
= 5599 0
+ 5033 5031
+ 5032 5030
= 5602 5026
+ 5038 5037
= 5604 5040
+ 5043 5042
= 5606 5045
imp 5605 5607
imp 3117 5608
= 2934 8
+ 5052 5051
= 5611 3131
imp 5610 5612
imp 3117 5613
all 5614
= 2936 8
+ 3177 2939
= 5617 351
imp 5616 5618
imp 3136 5619
all 5620
all 5621
spec 5484 5030 5485
spec 5622 1 5623
spec 5615 5026 5624
spec 5609 0 5625
mp 3117 5626 3171
spec 2986 8 3009
mp 2864 5628 2932
mp 2759 5629 2859
mp 5603 5627 5630
= 4965 5031
= 4957 0
= 5599 5498
imp 5633 5634
imp 5497 5635
= 4978 0
+ 57 4978
= 5638 11
imp 5637 5639
imp 3403 5640
all 5641
spec 3409 4965 3410
spec 5642 5033 5643
spec 5636 5031 5644
mp 5102 5645 5513
+ 5130 5031
+ 5129 5030
= 5648 5030
+ 5134 5037
= 5650 5037
+ 5137 5042
= 5652 5042
imp 5651 5653
imp 3117 5654
= 3681 8
+ 5143 5051
= 5657 3131
imp 5656 5658
imp 3117 5659
all 5660
= 3683 8
= 3685 351
imp 5662 5663
imp 3136 5664
all 5665
all 5666
+ 3069 128
= 5668 8
+ 3366 2824
= 5670 351
imp 5669 5671
imp 3136 5672
all 5673
all 5674
all 5675
spec 3164 5129 3165
spec 5676 5030 5677
spec 5667 1 5678
spec 5661 5030 5679
spec 5655 0 5680
mp 3117 5681 3171
spec 3723 8 3746
mp 2864 5683 2932
mp 3117 5684 3171
mp 5649 5682 5685
= 4964 5130
+ 1233 5134
= 1237 5688
+ 5688 0
= 4957 5690
imp 616 5691
imp 5689 5692
= 4977 8
= 4978 11
imp 3251 5695
imp 5694 5696
all 5697
= 4999 8
+ 4999 20
= 5700 11
imp 616 5701
imp 5699 5702
all 5703
all 5704
spec 941 4964 1397
spec 5705 8 5706
spec 5698 5130 5707
spec 5693 5031 5708
= 1237 0
+ 5130 5130
+ 5129 5129
= 5712 5129
+ 5134 5134
= 5714 5134
+ 5137 5137
= 5716 5137
imp 5715 5717
imp 3117 5718
= 4452 8
+ 5143 5143
= 5721 3131
imp 5720 5722
imp 3117 5723
all 5724
= 4454 8
+ 3361 3361
= 5727 351
imp 5726 5728
imp 3136 5729
all 5730
all 5731
spec 5676 5129 5677
spec 5732 1 5733
spec 5725 5129 5734
spec 5719 0 5735
mp 3117 5736 3171
spec 4491 8 4511
mp 3117 5738 3171
mp 3117 5739 3171
mp 5713 5737 5740
= 1236 5130
= 1236 5688
= 1237 5690
imp 5168 5744
imp 5743 5745
= 1236 8
= 4977 11
imp 5173 5748
imp 5747 5749
all 5750
+ 1236 20
= 5752 11
imp 616 5753
imp 5747 5754
all 5755
all 5756
spec 941 1236 1397
spec 5757 54 5758
spec 5751 5130 5759
spec 5746 5130 5760
= 1236 0
* 1 5033
* 1 5032
= 5764 5129
* 1 5038
= 5766 5134
* 1 5043
= 5768 5137
imp 5767 5769
imp 5379 5770
* 1 2747
= 5772 8
* 1 5052
= 5774 3131
imp 5773 5775
imp 5379 5776
all 5777
* 1 2761
= 5779 8
* 1 3177
= 5781 351
imp 5780 5782
imp 5389 5783
all 5784
all 5785
spec 5401 5032 5402
spec 5786 1 5787
spec 5778 5129 5788
spec 5771 0 5789
mp 5379 5790 5407
* 1 2980
= 5792 3216
imp 5328 5793
imp 5379 5794
= 5792 3131
imp 5747 5796
imp 5379 5797
all 5798
= 5792 351
imp 5747 5800
imp 5389 5801
all 5802
all 5803
spec 5401 57 5402
spec 5804 1 5805
spec 5799 1 5806
spec 5795 8 5807
mp 5379 5808 5407
mp 5328 5809 5376
mp 5765 5791 5810
= 1236 54
imp 3415 5812
imp 4556 5813
= 1236 65
imp 3415 5815
imp 5415 5816
all 5817
spec 5420 57 5421
spec 5818 1 5819
spec 5814 5033 5820
mp 4556 5821 4562
mp 5102 5822 5513
subst 5762 5763 5130 5811 5823
mp 5742 5761 5824
mp 5165 5825 5450
subst 5710 5711 5130 5741 5826
mp 5687 5709 5827
mp 5276 5828 5315
subst 5633 5647 5031 5686 5829
mp 5632 5646 5830
subst 5600 5601 5027 5631 5831
spec 943 4965 1397
subst 5597 5598 5027 5832 5833
mp 5573 5596 5834
mp 5495 5835 5519
subst 5025 5529 5027 5572 5836
subst 5025 5027 5016 5528 5837
mp 5022 5023 5838
intro 5839
mp 4976 5020 5840
+ 4982 0
= 5842 4977
imp 5843 95
all 5844
imp 5845 95
+ 4977 8
= 4988 5847
imp 5848 95
all 5849
imp 5850 95
imp 270 5851
imp 5846 5852
+ 5116 0
= 5854 4999
imp 5855 95
all 5856
imp 5857 95
+ 5118 0
+ 4999 8
= 5859 5860
imp 5861 95
all 5862
imp 5863 95
imp 124 5864
imp 5858 5865
all 5866
* 439 57
+ 5868 2760
+ 5869 0
= 5870 128
imp 5871 95
all 5872
imp 5873 95
+ 5869 20
+ 5875 0
= 5876 151
imp 5877 95
all 5878
imp 5879 95
imp 124 5880
imp 5874 5881
all 5882
all 5883
spec 160 5015 1397
spec 5884 4964 5885
spec 5867 57 5886
spec 5853 8 5887
mp 1241 5888 1397
mp 346 5889 1397
mp 4972 5841 5890
mp 4963 4966 5891
intro 5892
mp 4952 4956 5893
mp 4943 4951 5894
= 185 1
imp 5896 95
all 5897
imp 5898 95
imp 5899 95
= 595 8
imp 5901 95
all 5902
imp 5903 95
imp 5904 95
imp 5905 4947
spec 972 8 1397
spec 5906 1 5907
= 266 1
imp 5909 95
all 5910
imp 5911 95
spec 197 1 1397
= 266 184
imp 5914 95
all 5915
imp 5916 95
= 266 278
imp 5918 95
all 5919
imp 5920 95
imp 5904 270
imp 5921 5922
imp 124 270
imp 346 5924
all 5925
spec 141 57 1397
spec 5926 9 5927
spec 5923 1 5928
= 3274 9
spec 5915 8 1397
= 3404 0
= 0 184
= 184 0
= 3404 5498
imp 616 5935
imp 5497 5936
= 2997 11
imp 3251 5938
imp 3403 5939
all 5940
spec 3409 8 3410
spec 5941 5033 5942
spec 5937 5031 5943
mp 5102 5944 5513
mp 5276 5945 5315
subst 5932 5601 5027 5631 5946
spec 943 8 1397
subst 5934 3274 5027 5947 5948
refl 9
law 5950
subst 5933 9 5027 5949 5951
mp 5102 5944 5523
mp 5276 5953 5315
subst 5932 5601 5027 5631 5954
subst 5932 5027 9 5952 5955
mp 5930 5931 5956
intro 5957
mp 5917 5929 5958
mp 5899 5959 1397
mp 5912 5913 5960
intro 5961
mp 5900 5908 5962
mp 4939 5895 5963
mp 340 4935 5964
intro 5965
intro 5966
gen 5967
gen 5968
mp 1248 4912 5969
intro 5970
mp 1251 2579 5971
intro 5972
intro 5973
spec 1285 0 1397
* 1126 128
= 65 5976
imp 5977 95
all 5978
imp 5979 95
imp 5980 1130
imp 1130 5980
imp 5982 95
imp 5981 5983
imp 255 1131
all 5985
* 1280 143
= 65 5987
imp 5988 95
all 5989
imp 5990 95
imp 5991 1284
imp 1284 5991
imp 5993 95
imp 5992 5994
imp 5995 95
imp 5986 5996
* 1118 20
= 65 5998
imp 5999 95
all 6000
imp 6001 95
imp 6002 1122
imp 1122 6002
imp 6004 95
imp 6003 6005
imp 6006 95
imp 805 6007
all 6008
spec 817 1085 1397
spec 6009 20 6010
spec 5997 0 6011
imp 374 819
all 6013
imp 832 774
imp 884 6015
spec 835 8 1616
spec 6016 20 6017
mp 255 6018 1397
imp 378 803
all 6020
imp 1635 5986
spec 839 20 1397
spec 6022 8 6023
imp 1291 1635
imp 1660 6025
imp 1664 6026
imp 1685 6027
= 440 1048
imp 1669 774
imp 6029 6030
imp 1203 6031
imp 1750 6032
all 6033
= 322 1067
imp 6035 95
all 6036
imp 6037 95
imp 1728 378
imp 1780 6039
all 6040
imp 6041 95
imp 6038 6042
imp 6043 95
imp 6044 95
imp 1853 6045
imp 6046 95
= 75 1067
= 76 1048
imp 6049 774
imp 6048 6050
imp 321 6051
imp 6047 6052
all 6053
all 6054
imp 1840 736
all 6056
imp 6057 95
imp 730 6058
imp 6059 95
imp 6060 95
imp 1849 6061
imp 6062 95
imp 1863 1008
imp 321 6064
imp 6063 6065
all 6066
all 6067
all 6068
spec 1015 439 1397
spec 6069 143 6070
spec 6055 128 6071
spec 6034 20 6072
spec 6028 8 6073
mp 1303 6074 1397
mp 659 6075 1397
mp 1304 6076 1397
mp 1305 6077 1397
mp 6021 6024 6078
mp 6014 6019 6079
mp 821 6012 6080
mp 5981 1397 1397
intro 6082
intro 6083
mp 5984 6081 6084
intro 6085
dne 6086
* 1268 128
= 65 6088
imp 6089 95
all 6090
imp 6091 95
imp 1309 5991
imp 6092 6093
imp 1705 6094
imp 1069 6095
imp 1108 6096
imp 1707 6097
+ 1826 1711
+ 6099 1067
+ 1765 1715
+ 6101 1084
= 6100 6102
* 1689 20
= 65 6104
imp 6105 95
all 6106
imp 6107 95
* 1118 439
= 65 6109
imp 6110 95
all 6111
imp 6112 95
imp 1130 6113
imp 6108 6114
imp 6103 6115
imp 1255 6116
imp 1253 6117
imp 1709 6118
all 6119
+ 1882 1697
+ 6121 1084
+ 1826 1701
+ 6123 1106
= 6122 6124
* 1720 20
= 65 6126
imp 6127 95
all 6128
imp 6129 95
imp 1284 6092
imp 6130 6131
imp 6125 6132
imp 1108 6133
imp 1707 6134
imp 1763 6135
all 6136
all 6137
* 1117 128
= 6139 1
* 1267 20
+ 1933 6141
+ 6142 128
+ 6121 1117
= 6143 6144
* 1772 20
= 65 6146
imp 6147 95
all 6148
imp 6149 95
+ 1116 143
= 65 6151
imp 6152 95
all 6153
imp 6154 95
* 1689 128
= 65 6156
imp 6157 95
all 6158
imp 6159 95
imp 6155 6160
imp 6150 6161
imp 6145 6162
imp 6140 6163
imp 1709 6164
imp 1824 6165
all 6166
all 6167
all 6168
* 1688 20
+ 1969 6170
+ 6171 128
+ 6142 143
= 6172 6173
* 1832 20
= 65 6175
imp 6176 95
all 6177
imp 6178 95
* 1720 128
= 65 6180
imp 6181 95
all 6182
imp 6183 95
imp 1047 6184
imp 6179 6185
imp 6174 6186
imp 1037 6187
imp 1763 6188
imp 1880 6189
all 6190
all 6191
all 6192
all 6193
* 1719 439
= 6195 1
* 1719 20
+ 2009 6197
+ 6198 128
+ 1969 1075
+ 6200 143
= 6199 6201
* 1888 20
= 65 6203
imp 6204 95
all 6205
imp 6206 95
+ 1771 731
* 6208 128
= 65 6209
imp 6210 95
all 6211
imp 6212 95
imp 1047 6213
imp 6207 6214
imp 6202 6215
imp 1037 6216
imp 6196 6217
imp 1931 6218
all 6219
all 6220
all 6221
all 6222
all 6223
+ 2041 1071
+ 6225 128
+ 2009 1075
+ 6227 143
= 6226 6228
* 1939 20
= 65 6230
imp 6231 95
all 6232
imp 6233 95
imp 6234 1162
imp 6229 6235
imp 1037 6236
imp 1036 6237
imp 1965 6238
all 6239
all 6240
all 6241
all 6242
all 6243
all 6244
* 1938 1048
= 6246 1
* 1938 8
+ 6248 1071
+ 6249 128
= 6250 1077
+ 1974 1067
* 6252 20
= 65 6253
imp 6254 95
all 6255
imp 6256 95
imp 6257 1162
imp 6251 6258
imp 1037 6259
imp 1036 6260
imp 6247 6261
all 6262
all 6263
all 6264
all 6265
all 6266
all 6267
all 6268
spec 1175 1117 1397
spec 6269 1106 6270
spec 6245 1084 6271
spec 6224 1067 6272
spec 6194 1048 6273
spec 6169 731 6274
spec 6138 20 6275
spec 6120 8 6276
spec 6098 0 6277
mp 1253 6278 1397
mp 1255 6279 1397
mp 1257 6280 1397
mp 1266 6281 1397
* 1280 8
= 2533 0
* 8 1106
* 8 1117
+ 6285 6286
= 0 5998
= 5998 0
+ 1106 1117
* 6290 8
+ 1117 1116
* 6292 20
= 6293 0
+ 1262 1258
+ 1701 1697
= 6296 0
+ 6285 1258
* 20 1117
+ 6299 1697
+ 6299 0
= 6300 6301
* 0 1116
= 1714 6303
spec 72 1117 1397
spec 6304 8 6305
refl 6298
law 6307
subst 6302 1258 6286 6306 6308
+ 0 1697
= 6296 6310
* 1117 0
* 0 1117
= 6312 6313
spec 72 1106 1397
spec 6314 8 6315
refl 6295
law 6317
subst 6311 1262 6285 6316 6318
subst 6297 6298 6287 6309 6319
* 6292 0
+ 6312 1714
= 6321 6322
+ 1116 8
* 6324 0
+ 1714 65
= 6325 6326
all 6327
spec 86 1106 1397
spec 6328 1117 6329
spec 6323 8 6330
subst 6294 6295 6287 6320 6331
= 5998 5318
+ 1116 0
+ 0 1116
= 6334 6335
spec 18 1117 1397
spec 6336 1106 6337
refl 6283
law 6339
subst 6333 1280 6290 6338 6340
subst 6289 6291 6287 6332 6341
subst 6288 6283 6287 6342 6340
* 8 6290
+ 1117 0
* 20 6345
+ 6299 76
= 6346 6347
* 128 11
+ 164 322
= 6349 6350
all 6351
spec 80 8 1397
spec 6352 1106 6353
spec 6348 1117 6354
= 2533 76
refl 2528
law 6357
subst 6356 1280 6290 6338 6358
subst 6284 6344 6287 6355 6359
subst 6284 6287 6283 6343 6360
= 76 164
imp 6362 95
all 6363
imp 6364 95
imp 884 6365
spec 800 8 1513
spec 6366 1280 6367
mp 255 6368 1397
subst 435 2528 6283 6361 6369
mp 6002 6282 6370
mp 1138 6371 1397
mp 5980 6087 6372
mp 1130 5975 6373
= 0 162
refl 164
law 6376
subst 6375 164 901 1456 6377
spec 6366 128 6367
mp 255 6379 1397
subst 435 901 164 6378 6380
subst 435 164 143 1397 6381
mp 513 6374 6382
intro 6383
intro 6384
gen 6385
intro 6386
intro 6387
intro 6388
intro 6389
intro 6390
intro 6391
intro 6392
intro 6393
intro 6394
intro 6395
gen 6396
gen 6397
gen 6398
gen 6399
gen 6400
gen 6401
gen 6402
gen 6403
gen 6404
gen 6405
gen 6406
mp 1199 5974 6407
intro 6408
+ 1071 1075
* 952 20
+ 1640 1217
= 6412 0
+ 745 2587
= 0 1079
= 1079 0
+ 439 731
* 6417 20
+ 731 1048
* 6419 128
= 6420 0
+ 1075 1071
+ 1217 1640
= 6423 0
+ 745 1071
+ 2584 1640
+ 2584 0
= 6426 6427
* 0 1048
= 1786 6429
spec 72 731 1397
spec 6430 20 6431
refl 6425
law 6433
subst 6428 1071 2587 6432 6434
+ 0 1640
= 6423 6436
* 0 731
= 956 6438
spec 72 439 1397
spec 6439 20 6440
refl 6422
law 6442
subst 6437 1075 745 6441 6443
subst 6424 6425 6414 6435 6444
* 6419 0
+ 956 1786
= 6446 6447
+ 1048 8
* 6449 0
+ 1786 65
= 6450 6451
all 6452
spec 86 439 1397
spec 6453 731 6454
spec 6448 20 6455
subst 6421 6422 6414 6445 6456
= 1079 1435
+ 0 1048
= 4838 6459
spec 18 731 1397
spec 6460 439 6461
refl 6411
law 6463
subst 6458 952 6417 6462 6464
subst 6416 6418 6414 6457 6465
subst 6415 6411 6414 6466 6464
+ 2587 745
+ 2607 0
+ 0 2607
= 6469 6470
spec 18 2587 1397
spec 6471 745 6472
+ 2587 1075
+ 2607 1217
= 6475 6469
refl 6474
law 6477
subst 6476 1075 745 6441 6478
+ 0 1217
= 6412 6480
refl 6410
law 6482
subst 6481 1071 2587 6432 6483
subst 6413 6474 6468 6479 6484
subst 6413 6468 6414 6473 6485
subst 6413 6414 6411 6467 6486
+ 1259 1263
= 65 6488
imp 6489 95
all 6490
imp 6491 95
+ 1071 1070
+ 6493 128
+ 1075 1074
+ 6495 143
= 6494 6496
* 1070 1074
= 6498 1
* 1071 1075
= 6500 1
* 1640 1217
= 6502 1
* 1259 1263
= 6504 1
= 981 1
+ 1640 1259
+ 6507 143
+ 1217 1263
+ 6509 439
= 6508 6510
+ 1698 1702
= 65 6512
imp 6513 95
all 6514
imp 6515 95
= 65 952
imp 6517 95
all 6518
imp 6519 95
* 1067 143
+ 6521 1206
= 65 6522
imp 6523 95
all 6524
imp 6525 95
imp 6520 6526
imp 6516 6527
imp 6511 6528
imp 6506 6529
imp 6505 6530
imp 6503 6531
* 6521 1206
= 6533 1
* 1698 1702
= 6535 1
= 1808 1
+ 6521 1698
+ 6538 8
+ 1206 1702
+ 6540 731
= 6539 6541
+ 1711 1715
= 65 6543
imp 6544 95
all 6545
imp 6546 95
+ 1048 20
= 65 6548
imp 6549 95
all 6550
imp 6551 95
* 1084 439
+ 6553 2616
= 65 6554
imp 6555 95
all 6556
imp 6557 95
imp 6552 6558
imp 6547 6559
imp 6542 6560
imp 6537 6561
imp 6536 6562
imp 6534 6563
all 6564
* 6553 2616
= 6566 1
* 1711 1715
= 6568 1
+ 6553 1711
+ 6570 8
+ 2616 1715
+ 6572 20
= 6571 6573
* 1116 439
* 1117 439
+ 6575 6576
= 65 6577
imp 6578 95
all 6579
imp 6580 95
* 1106 731
+ 6582 2631
= 65 6583
imp 6584 95
all 6585
imp 6586 95
imp 1026 6587
imp 6581 6588
imp 6574 6589
imp 1022 6590
imp 6569 6591
imp 6567 6592
all 6593
all 6594
* 6582 2631
= 6596 1
* 6575 128
= 6598 1
+ 6582 6575
+ 6600 8
+ 2631 128
+ 6602 20
= 6601 6603
* 1267 731
+ 6605 143
= 65 6606
imp 6607 95
all 6608
imp 6609 95
* 1117 1048
+ 6611 2644
= 65 6612
imp 6613 95
all 6614
imp 6615 95
imp 1026 6616
imp 6610 6617
imp 6604 6618
imp 1022 6619
imp 6599 6620
imp 6597 6621
all 6622
all 6623
all 6624
* 6611 2644
= 6626 1
+ 6611 143
+ 6628 8
+ 2644 128
+ 6630 20
= 6629 6631
* 1116 1067
* 1117 1067
+ 6633 6634
= 65 6635
imp 6636 95
all 6637
imp 6638 95
imp 1026 6639
imp 1047 6640
imp 6632 6641
imp 1022 6642
imp 1037 6643
imp 6627 6644
all 6645
all 6646
all 6647
all 6648
* 6633 439
= 6650 1
+ 6633 143
+ 6652 8
= 6653 1041
* 1267 1084
+ 6655 731
= 65 6656
imp 6657 95
all 6658
imp 6659 95
imp 1026 6660
imp 1047 6661
imp 6654 6662
imp 1022 6663
imp 1037 6664
imp 6651 6665
all 6666
all 6667
all 6668
all 6669
all 6670
spec 1065 1071 1397
spec 6671 1075 6672
spec 6649 1070 6673
spec 6625 1074 6674
spec 6595 143 6675
spec 6565 128 6676
spec 6532 0 6677
= 6502 0
* 20 20
* 1035 6680
* 128 128
* 1256 6682
= 6683 0
* 1 6680
spec 55 6680 1397
* 0 6682
= 6683 6687
refl 6681
law 6689
subst 6688 1035 1 1397 6690
subst 6684 6685 1 6686 6691
* 20 1204
* 20 6693
= 0 6683
* 1204 6680
* 2613 6682
= 6697 0
* 20 2587
* 439 6699
* 128 2607
* 731 6701
= 6702 0
* 439 2587
* 20 6704
* 731 2607
* 128 6706
= 6707 322
= 6706 0
* 745 731
* 2584 0
* 128 956
= 6711 6712
spec 1447 439 1448
spec 6713 731 6714
* 1075 731
* 1217 1048
= 6717 6429
refl 6716
law 6719
subst 6718 1075 745 6441 6720
= 0 6717
* 731 322
= 1218 6723
* 1074 0
* 1048 65
= 6725 6726
all 6727
spec 92 439 1397
spec 6728 20 6729
spec 6724 731 6730
subst 6722 6716 6704 6731 6720
subst 6709 6716 6710 6721 6732
subst 6709 6710 6693 6715 6733
refl 6705
law 6735
subst 6708 6704 6693 6734 6736
* 745 2587
spec 6713 2587 6714
* 1075 2587
* 1217 2607
* 0 2607
= 6741 6742
refl 6740
law 6744
subst 6743 1075 745 6441 6745
= 0 6741
spec 6724 2587 6730
subst 6747 6740 6700 6748 6745
subst 6703 6740 6738 6746 6749
subst 6703 6738 6705 6739 6750
subst 6703 6705 6694 6737 6751
* 731 6680
* 439 6753
* 1048 6682
* 731 6755
= 6756 956
= 6755 0
* 20 1071
* 128 1640
= 6760 322
refl 6759
law 6762
subst 6761 1071 2587 6432 6763
* 2587 20
* 2607 0
* 128 1786
= 6766 6767
spec 1447 731 1448
spec 6768 20 6769
* 1071 20
* 1640 128
= 6772 1435
refl 6771
law 6774
subst 6773 1071 2587 6432 6775
= 0 6772
* 1640 0
* 1048 322
= 6778 6779
* 1070 0
* 1067 65
= 6781 6782
all 6783
spec 92 731 1397
spec 6784 20 6785
spec 6780 20 6786
subst 6777 6771 6753 6787 6775
subst 6758 6771 6765 6776 6788
subst 6758 6765 6759 6770 6789
subst 6758 6759 6699 6764 6790
refl 6754
law 6792
subst 6757 6753 6699 6791 6793
* 2613 0
* 731 1786
= 6795 6796
spec 6728 731 6729
spec 6797 6680 6798
subst 6698 6754 6700 6794 6799
subst 6698 6700 6694 6752 6800
spec 6430 439 6431
subst 6688 1035 1204 6802 6690
subst 6684 6696 6694 6801 6803
subst 6695 6681 6694 6804 6690
* 2587 745
* 2607 2584
= 6807 0
* 731 745
* 20 6809
* 1048 2584
* 128 6811
= 6812 322
= 6811 0
* 20 1035
* 128 1256
= 6816 322
refl 6815
law 6818
subst 6817 1035 1204 6802 6819
* 2587 439
spec 6768 439 6769
* 1071 439
* 1640 731
= 6824 6438
refl 6823
law 6826
subst 6825 1071 2587 6432 6827
= 0 6824
spec 6780 439 6786
subst 6829 6823 6809 6830 6827
subst 6814 6823 6821 6828 6831
subst 6814 6821 6815 6822 6832
subst 6814 6815 6693 6820 6833
refl 6810
law 6835
subst 6813 6809 6693 6834 6836
spec 6768 745 6769
subst 6808 6810 6694 6837 6838
* 2587 1075
* 2607 1217
= 6841 6766
refl 6840
law 6843
subst 6842 1075 745 6441 6844
* 0 1217
= 6502 6846
refl 6500
law 6848
subst 6847 1071 2587 6432 6849
subst 6679 6840 6806 6845 6850
subst 6679 6806 6694 6839 6851
subst 6679 6694 6681 6805 6852
subst 6679 6681 1 6692 6853
mp 6501 6678 6854
= 6504 0
* 8 8
* 1068 6857
* 1254 6680
= 6859 0
* 1 6857
spec 55 6857 1397
* 0 6680
= 6859 6863
refl 6858
law 6865
subst 6864 1068 1 1397 6866
subst 6860 6861 1 6862 6867
* 8 2628
* 8 6869
= 0 6859
* 2628 6857
* 4732 6680
= 6873 0
* 8 1067
* 8 6875
* 1048 6876
* 20 1084
* 20 6878
* 1067 6879
= 6880 0
* 1048 6875
* 8 6882
* 1067 6878
* 20 6884
= 6885 76
= 6884 0
* 8 1048
* 6888 1067
* 20 1067
* 6890 0
* 1067 0
* 20 6892
= 6891 6893
spec 1427 1048 1428
spec 6894 1067 6895
* 1074 1067
* 1263 1084
* 0 1084
= 6898 6899
* 0 1067
= 6892 6901
spec 72 1048 1397
spec 6902 8 6903
refl 6897
law 6905
subst 6900 1074 6888 6904 6906
= 0 6898
* 1263 0
* 1067 76
= 6909 6910
* 1084 8
* 6912 0
* 1084 65
= 6913 6914
all 6915
spec 92 1048 1397
spec 6916 8 6917
spec 6911 1067 6918
subst 6908 6897 6882 6919 6906
subst 6887 6897 6889 6907 6920
subst 6887 6889 6869 6896 6921
refl 6883
law 6923
subst 6886 6882 6869 6922 6924
* 6888 6875
spec 6894 6875 6895
* 1074 6875
* 1263 6878
* 0 6878
= 6929 6930
refl 6928
law 6932
subst 6931 1074 6888 6904 6933
= 0 6929
spec 6911 6875 6918
subst 6935 6928 6877 6936 6933
subst 6881 6928 6926 6934 6937
subst 6881 6926 6883 6927 6938
subst 6881 6883 6870 6925 6939
* 1067 6857
* 1048 6941
* 1084 6680
* 1067 6943
= 6944 6892
= 6943 0
* 8 1070
* 20 1259
= 6948 76
= 1112 6899
spec 72 1067 1397
spec 6950 8 6951
refl 6947
law 6953
subst 6949 1070 6875 6952 6954
* 6875 8
* 6878 0
* 20 1112
= 6957 6958
spec 1427 1067 1428
spec 6959 8 6960
* 1070 8
* 1259 20
= 6963 5318
refl 6962
law 6965
subst 6964 1070 6875 6952 6966
= 0 6963
* 1259 0
* 1084 76
= 6969 6970
* 1262 0
* 1106 65
= 6972 6973
all 6974
spec 92 1067 1397
spec 6975 8 6976
spec 6971 8 6977
subst 6968 6962 6941 6978 6966
subst 6946 6962 6956 6967 6979
subst 6946 6956 6947 6961 6980
subst 6946 6947 6876 6955 6981
refl 6942
law 6983
subst 6945 6941 6876 6982 6984
* 4732 0
* 1067 1112
= 6986 6987
spec 6916 1067 6917
spec 6988 6857 6989
subst 6874 6942 6877 6985 6990
subst 6874 6877 6870 6940 6991
spec 6950 1048 6951
subst 6864 1068 2628 6993 6866
subst 6860 6872 6870 6992 6994
subst 6871 6858 6870 6995 6866
* 6875 6888
* 6878 6890
= 6998 0
* 1067 6888
* 8 7000
* 1084 6890
* 20 7002
= 7003 76
= 7002 0
* 8 1068
* 20 1254
= 7007 76
refl 7006
law 7009
subst 7008 1068 2628 6993 7010
* 6875 1048
spec 6959 1048 6960
* 1070 1048
* 1259 1067
= 7015 6901
refl 7014
law 7017
subst 7016 1070 6875 6952 7018
= 0 7015
spec 6971 1048 6977
subst 7020 7014 7000 7021 7018
subst 7005 7014 7012 7019 7022
subst 7005 7012 7006 7013 7023
subst 7005 7006 6869 7011 7024
refl 7001
law 7026
subst 7004 7000 6869 7025 7027
spec 6959 6888 6960
subst 6999 7001 6870 7028 7029
* 6875 1074
* 6878 1263
= 7032 6957
refl 7031
law 7034
subst 7033 1074 6888 6904 7035
* 0 1263
= 6504 7037
refl 6498
law 7039
subst 7038 1070 6875 6952 7040
subst 6856 7031 6997 7036 7041
subst 6856 6997 6870 7030 7042
subst 6856 6870 6858 6996 7043
subst 6856 6858 1 6868 7044
mp 6499 6855 7045
mp 1037 7046 1397
= 6508 0
+ 1259 1640
+ 7049 143
= 7050 0
+ 1263 1217
+ 7052 439
= 7053 0
+ 745 143
+ 6888 7055
= 0 6510
= 6510 0
+ 6888 745
+ 7059 143
+ 6890 2584
+ 7061 0
+ 6890 6427
= 7062 7063
* 128 1084
+ 7065 8
+ 7066 0
+ 7065 11
= 7067 7068
all 7069
spec 26 6888 1397
spec 7070 745 7071
spec 7064 143 7072
+ 0 439
= 6510 7074
= 6509 0
+ 745 6888
+ 0 2584
= 6427 7078
spec 18 745 1397
spec 7079 6888 7080
+ 745 1074
+ 2584 1263
= 7083 6427
refl 7082
law 7085
subst 7084 1074 6888 6904 7086
+ 0 1263
= 6509 7088
refl 6495
law 7090
subst 7089 1075 745 6441 7091
subst 7076 7082 7077 7087 7092
subst 7076 7077 7059 7081 7093
refl 6496
law 7095
subst 7075 6495 7059 7094 7096
subst 7058 7060 7056 7073 7097
subst 7057 6496 7056 7098 7096
= 7053 7074
= 7052 0
+ 6888 1075
+ 6890 1217
+ 6890 0
= 7103 7104
refl 7102
law 7106
subst 7105 1075 745 6441 7107
= 7052 6480
refl 1076
law 7110
subst 7109 1074 6888 6904 7111
subst 7101 7102 7059 7108 7112
refl 1077
law 7114
subst 7100 1076 7059 7113 7115
subst 7054 7060 7056 7073 7116
subst 7054 7056 6496 7099 7117
subst 7051 1077 6496 7118 1397
+ 2587 128
+ 6875 7120
= 0 7050
+ 6875 2587
+ 7123 128
+ 6878 2607
+ 7125 0
+ 6878 6469
= 7126 7127
* 128 1106
+ 7129 8
+ 7130 0
+ 7129 11
= 7131 7132
all 7133
spec 26 6875 1397
spec 7134 2587 7135
spec 7128 128 7136
+ 0 143
= 7050 7138
= 7049 0
+ 6875 1071
+ 6878 1640
+ 6878 0
= 7142 7143
refl 7141
law 7145
subst 7144 1071 2587 6432 7146
= 7049 6436
refl 1072
law 7149
subst 7148 1070 6875 6952 7150
subst 7140 7141 7123 7147 7151
refl 1073
law 7153
subst 7139 1072 7123 7152 7154
subst 7051 7124 7121 7137 7155
subst 7122 1073 7121 7156 7154
= 6508 7138
= 6507 0
+ 2587 6875
spec 6471 6875 6472
+ 2587 1070
+ 2607 1259
= 7163 6469
refl 7162
law 7165
subst 7164 1070 6875 6952 7166
+ 0 1259
= 6507 7168
refl 6493
law 7170
subst 7169 1071 2587 6432 7171
subst 7159 7162 7160 7167 7172
subst 7159 7160 7123 7161 7173
refl 6494
law 7175
subst 7158 6493 7123 7174 7176
subst 7048 7124 7121 7137 7177
subst 7048 7121 1073 7157 7178
subst 7048 1073 6496 7119 7179
mp 6497 7047 7180
* 1134 8
+ 1070 1074
= 1086 0
+ 6888 6875
= 0 6488
= 6488 0
+ 6875 6888
+ 0 6878
= 7143 7189
spec 18 6875 1397
spec 7190 6888 7191
+ 6875 1074
+ 6878 1263
= 7194 7143
refl 7193
law 7196
subst 7195 1074 6888 6904 7197
= 6488 7088
refl 7183
law 7200
subst 7199 1070 6875 6952 7201
subst 7187 7193 7188 7198 7202
subst 7187 7188 7185 7192 7203
subst 7186 7183 7185 7204 7201
+ 1048 1067
* 7206 8
+ 1067 1084
* 7208 20
= 7209 0
+ 1074 1070
+ 1263 1259
= 7212 0
+ 6888 1070
+ 6890 1259
= 7215 7104
refl 7214
law 7217
subst 7216 1070 6875 6952 7218
= 7212 7168
refl 7211
law 7221
subst 7220 1074 6888 6904 7222
subst 7213 7214 7185 7219 7223
* 7208 0
+ 6892 1112
= 7225 7226
+ 1084 8
* 7228 0
+ 1112 65
= 7229 7230
all 7231
spec 86 1048 1397
spec 7232 1067 7233
spec 7227 8 7234
subst 7210 7211 7185 7224 7235
= 1086 5318
+ 1084 0
+ 0 1084
= 7238 7239
spec 18 1067 1397
spec 7240 1048 7241
refl 7182
law 7243
subst 7237 1134 7206 7242 7244
subst 7184 7207 7185 7236 7245
subst 7184 7185 7183 7205 7246
subst 435 7182 7183 7247 1397
mp 6492 7181 7248
mp 1047 7249 1397
subst 435 6410 6411 6487 7250
intro 7251
intro 7252
intro 7253
intro 7254
intro 7255
intro 7256
gen 7257
gen 7258
gen 7259
gen 7260
gen 7261
gen 7262
gen 7263
gen 7264
gen 7265
mp 1176 6409 7266
intro 7267
spec 1278 0 1397
imp 6092 1272
imp 1272 6092
imp 7271 95
imp 7270 7272
imp 7273 95
imp 821 7274
imp 6108 1693
imp 1693 6108
imp 7277 95
imp 7276 7278
imp 7279 95
imp 805 7280
all 7281
spec 817 1280 1397
spec 7282 8 7283
spec 7275 0 7284
imp 1635 774
imp 880 7286
spec 835 20 1616
spec 7287 8 7288
mp 374 7289 1397
mp 6021 7290 6078
mp 805 7285 7291
mp 6003 1397 1397
intro 7293
intro 7294
mp 6006 7292 7295
intro 7296
dne 7297
imp 1309 6092
imp 5991 7299
imp 1705 7300
imp 1069 7301
imp 1108 7302
imp 1707 7303
imp 1130 6108
imp 6113 7305
imp 6103 7306
imp 1255 7307
imp 1253 7308
imp 1709 7309
all 7310
imp 1284 6130
imp 6092 7312
imp 6125 7313
imp 1108 7314
imp 1707 7315
imp 1763 7316
all 7317
all 7318
imp 6155 6150
imp 6160 7320
imp 6145 7321
imp 6140 7322
imp 1709 7323
imp 1824 7324
all 7325
all 7326
all 7327
imp 1047 6179
imp 6184 7329
imp 6174 7330
imp 1037 7331
imp 1763 7332
imp 1880 7333
all 7334
all 7335
all 7336
all 7337
imp 1047 6207
imp 6213 7339
imp 6202 7340
imp 1037 7341
imp 6196 7342
imp 1931 7343
all 7344
all 7345
all 7346
all 7347
all 7348
imp 1047 6234
imp 1083 7350
imp 6229 7351
imp 1037 7352
imp 1036 7353
imp 1965 7354
all 7355
all 7356
all 7357
all 7358
all 7359
all 7360
imp 1047 6257
imp 1083 7362
imp 6251 7363
imp 1037 7364
imp 1036 7365
imp 6247 7366
all 7367
all 7368
all 7369
all 7370
all 7371
all 7372
all 7373
spec 1104 1117 1397
spec 7374 1106 7375
spec 7361 1084 7376
spec 7349 1067 7377
spec 7338 1048 7378
spec 7328 731 7379
spec 7319 20 7380
spec 7311 8 7381
spec 7304 0 7382
mp 1253 7383 1397
mp 1255 7384 1397
mp 1257 7385 1397
mp 1266 7386 1397
* 20 1085
* 128 1126
= 7389 0
+ 6890 6878
= 0 5976
= 5976 0
+ 1084 1106
* 7394 128
= 7395 0
+ 1702 1698
= 7397 0
+ 7065 1698
+ 7065 0
= 7399 7400
* 0 1106
= 1109 7402
spec 72 1084 1397
spec 7403 20 7404
refl 7215
law 7406
subst 7401 1259 6878 7405 7407
+ 0 1698
= 7397 7409
spec 6950 20 6951
refl 7212
law 7412
subst 7410 1263 6890 7411 7413
subst 7398 7215 7391 7408 7414
* 7394 0
+ 1112 1109
= 7416 7417
+ 1106 8
* 7419 0
+ 1109 65
= 7420 7421
all 7422
spec 86 1067 1397
spec 7423 1084 7424
spec 7418 20 7425
subst 7396 7212 7391 7415 7426
= 5976 1435
+ 1106 0
+ 0 1106
= 7429 7430
spec 18 1084 1397
spec 7431 1067 7432
refl 1086
law 7434
subst 7428 1085 7208 7433 7435
subst 7393 7209 7391 7427 7436
subst 7392 1086 7391 7437 7435
* 20 7208
* 128 7238
+ 7065 322
= 7440 7441
* 143 11
+ 473 475
= 7443 7444
all 7445
spec 80 20 1397
spec 7446 1067 7447
spec 7442 1084 7448
= 7389 322
refl 7388
law 7451
subst 7450 1085 7208 7433 7452
subst 7390 7439 7391 7449 7453
subst 7390 7391 1086 7438 7454
= 76 473
imp 7456 95
all 7457
imp 7458 95
imp 880 7459
spec 800 20 1513
spec 7460 1085 7461
mp 374 7462 1397
subst 435 7388 1086 7455 7463
mp 5980 7387 7464
mp 1138 7465 1397
mp 6002 7298 7466
mp 1122 7269 7467
= 0 600
refl 542
law 7470
subst 7469 542 755 1466 7471
spec 7460 128 7461
mp 374 7473 1397
subst 435 755 542 7472 7474
subst 435 542 439 1397 7475
mp 735 7468 7476
intro 7477
intro 7478
gen 7479
intro 7480
intro 7481
intro 7482
intro 7483
intro 7484
intro 7485
intro 7486
intro 7487
intro 7488
intro 7489
gen 7490
gen 7491
gen 7492
gen 7493
gen 7494
gen 7495
gen 7496
gen 7497
gen 7498
gen 7499
gen 7500
mp 1161 7268 7501
intro 7502
= 0 1086
subst 7504 7182 7185 7246 7244
subst 7187 7185 7182 7505 7204
= 65 6412
imp 7507 95
all 7508
imp 7509 95
= 7050 7053
imp 6520 6516
imp 6526 7512
imp 7511 7513
imp 6506 7514
imp 6503 7515
imp 6505 7516
+ 1698 6521
+ 7518 8
+ 1702 1206
+ 7520 731
= 7519 7521
imp 6552 6547
imp 6558 7523
imp 7522 7524
imp 6537 7525
imp 6534 7526
imp 6536 7527
all 7528
+ 1711 6553
+ 7530 8
+ 1715 2616
+ 7532 20
= 7531 7533
imp 1026 6581
imp 6587 7535
imp 7534 7536
imp 1022 7537
imp 6567 7538
imp 6569 7539
all 7540
all 7541
* 6575 6576
= 7543 1
* 6582 128
= 7545 1
+ 6575 6582
+ 7547 8
+ 6576 128
+ 7549 20
= 7548 7550
= 65 6628
imp 7552 95
all 7553
imp 7554 95
* 1116 731
+ 6605 7556
= 65 7557
imp 7558 95
all 7559
imp 7560 95
imp 1026 7561
imp 7555 7562
imp 7551 7563
imp 1022 7564
imp 7546 7565
imp 7544 7566
all 7567
all 7568
all 7569
* 6605 7556
= 7571 1
+ 6606 8
+ 7556 128
+ 7574 20
= 7573 7575
* 1688 1048
* 1267 1048
+ 7577 7578
= 65 7579
imp 7580 95
all 7581
imp 7582 95
imp 1026 7583
imp 1047 7584
imp 7576 7585
imp 1022 7586
imp 1037 7587
imp 7572 7588
all 7589
all 7590
all 7591
all 7592
* 7577 439
= 7594 1
+ 7577 143
+ 7596 8
= 7597 1041
* 1719 1067
+ 7599 731
= 65 7600
imp 7601 95
all 7602
imp 7603 95
imp 1026 7604
imp 1047 7605
imp 7598 7606
imp 1022 7607
imp 1037 7608
imp 7595 7609
all 7610
all 7611
all 7612
all 7613
all 7614
spec 1065 1070 1397
spec 7615 1074 7616
spec 7593 1071 7617
spec 7570 1075 7618
spec 7542 143 7619
spec 7529 128 7620
spec 7517 0 7621
mp 6499 7622 7045
mp 6501 7623 6854
mp 1037 7624 1397
mp 1078 7625 1397
= 0 6412
subst 7627 6410 6414 6486 6483
subst 6416 6414 6410 7628 6466
subst 435 6411 6410 7629 1397
mp 7510 7626 7630
mp 1047 7631 1397
subst 435 7183 7182 7506 7632
intro 7633
intro 7634
intro 7635
intro 7636
intro 7637
intro 7638
gen 7639
gen 7640
gen 7641
gen 7642
gen 7643
gen 7644
gen 7645
gen 7646
gen 7647
mp 1105 7503 7648
intro 7649
= 731 1
imp 7651 95
= 439 1
+ 1038 128
= 65 7654
imp 7655 95
all 7656
imp 7657 95
+ 1048 439
+ 7659 20
= 65 7660
imp 7661 95
all 7662
imp 7663 95
imp 1864 95
all 7665
imp 7666 95
+ 1067 8
= 76 7668
imp 7669 95
all 7670
imp 7671 95
imp 435 7672
imp 7667 7673
spec 875 0 1397
spec 874 731 7675
spec 7674 439 7676
= 65 7659
imp 7678 95
all 7679
imp 7680 95
imp 7672 7667
imp 435 7682
spec 421 0 1397
spec 420 731 7684
spec 7683 143 7685
imp 378 95
imp 513 7687
imp 513 95
imp 735 7689
imp 7690 95
imp 6520 7691
imp 6506 7692
imp 1276 1027
imp 7694 95
imp 6552 7695
imp 6537 7696
all 7697
spec 1033 143 1397
spec 7698 128 7699
spec 7693 0 7700
mp 1037 7701 1397
mp 1047 7702 1397
mp 513 1397 1397
intro 7704
intro 7705
mp 7688 7703 7706
intro 7707
dne 7708
mp 513 7686 7709
+ 1067 731
+ 7711 8
= 76 7712
imp 7713 95
all 7714
imp 7715 95
= 76 7711
imp 7717 95
all 7718
imp 7719 95
imp 7716 7720
imp 435 7721
spec 420 1038 7684
spec 7722 8 7723
= 542 1
= 65 954
imp 7726 95
all 7727
imp 7728 95
imp 374 95
imp 378 7730
imp 7731 95
imp 7729 7732
imp 7725 7733
= 473 1
+ 439 20
= 65 7736
imp 7737 95
all 7738
imp 7739 95
imp 513 1027
imp 7741 95
imp 7740 7742
imp 7735 7743
all 7744
spec 1033 20 1397
spec 7745 8 7746
spec 7734 0 7747
mp 1022 7748 1397
mp 1026 7749 1397
mp 255 1397 1397
intro 7751
intro 7752
mp 1028 7750 7753
intro 7754
dne 7755
mp 255 7724 7756
mp 7664 7757 1397
mp 7681 7710 7758
mp 1276 7677 7759
mp 735 7760 1397
intro 7761
= 0 7660
refl 1039
law 7764
subst 7763 1039 1041 1397 7765
subst 435 1041 1039 7766 1397
mp 7664 7762 7767
intro 7768
= 65 1038
imp 7770 95
all 7771
imp 7772 95
= 76 7659
imp 7774 95
all 7775
imp 7776 95
+ 7659 8
= 76 7778
imp 7779 95
all 7780
imp 7781 95
imp 435 7782
imp 7777 7783
spec 874 1040 7675
spec 7784 20 7785
imp 6049 95
all 7787
imp 7788 95
= 76 6449
imp 7790 95
all 7791
imp 7792 95
imp 435 7793
imp 7789 7794
spec 874 439 7675
spec 7795 128 7796
mp 735 7797 1397
mp 7688 7703 1524
intro 7799
dne 7800
mp 378 7798 7801
mp 7773 7786 7802
mp 374 1397 1397
intro 7804
intro 7805
mp 1028 7750 7806
intro 7807
dne 7808
mp 374 7803 7809
mp 7658 7769 7810
intro 7811
= 0 731
refl 439
law 7814
subst 7813 439 1 1397 7815
spec 108 0 1397
subst 435 1 439 7816 7817
mp 735 7812 7818
intro 7819
= 1786 1
= 1048 1
imp 7822 95
imp 7823 207
imp 7821 7824
spec 1020 731 1397
spec 7825 439 7826
mp 1036 7827 1397
mp 7652 7828 1397
mp 7653 7820 7829
mp 1053 1397 7830
intro 7831
mp 1276 7677 1397
imp 7793 7789
imp 435 7834
spec 420 439 7684
spec 7835 128 7836
mp 378 7837 7801
imp 7782 7777
imp 435 7839
spec 420 1040 7684
spec 7840 20 7841
mp 374 7842 7809
mp 7658 7843 1397
mp 7773 7838 7844
mp 735 7833 7845
intro 7846
subst 435 1039 1041 1397 1397
mp 7658 7847 7848
intro 7849
imp 435 7716
imp 7720 7851
spec 874 1038 7675
spec 7852 8 7853
spec 7674 143 7676
mp 1276 7855 1397
mp 513 7856 7709
mp 7681 7854 7857
mp 255 7858 7756
mp 7664 7850 7859
intro 7860
= 0 1048
refl 731
law 7863
subst 7862 731 1 1397 7864
subst 435 1 731 7865 7817
mp 1276 7861 7866
mp 1053 1397 7867
intro 7868
mp 7652 7832 7869
intro 7870
dne 7871
intro 7872
intro 7873
intro 7874
intro 7875
intro 7876
intro 7877
gen 7878
gen 7879
gen 7880
gen 7881
gen 7882
gen 7883
gen 7884
mp 1066 7650 7885
intro 7886
= 935 0
= 935 129
refl 21
law 7890
subst 7889 8 1 1397 7891
subst 7888 3536 20 3538 7892
subst 435 21 20 7893 1397
mp 374 1397 7894
subst 435 1 8 4921 7817
mp 255 7895 7896
intro 7897
intro 7898
= 322 1
imp 653 95
imp 7901 207
imp 7900 7902
spec 1020 20 1397
spec 7903 8 7904
mp 1022 7905 1397
mp 717 7906 1397
mp 340 7899 7907
mp 1029 1397 7908
intro 7909
refl 20
law 7911
subst 316 20 1 1397 7912
subst 435 1 20 7913 7817
mp 374 1397 7914
= 935 45
subst 7916 20 1 1397 7891
subst 7888 3778 8 3779 7917
subst 435 21 8 7918 1397
mp 255 7915 7919
intro 7920
mp 1029 1397 7921
intro 7922
mp 717 7910 7923
intro 7924
dne 7925
intro 7926
intro 7927
gen 7928
gen 7929
gen 7930
mp 1034 7887 7931
intro 7932
= 1 65
imp 4047 95
imp 270 7935
spec 205 1 1397
spec 7936 65 7937
= 266 164
imp 7939 95
all 7940
imp 7941 95
imp 270 7942
imp 321 7943
spec 870 8 1397
spec 7944 0 7945
imp 5415 95
imp 7935 270
imp 118 7948
spec 226 1 1397
spec 7949 8 7950
spec 118 8 1397
mp 4939 7951 7952
subst 207 1 8 1397 4562
mp 340 1397 7954
intro 7955
mp 7947 7953 7956
mp 346 7946 7957
spec 7949 0 7950
spec 118 0 1397
mp 118 7959 7960
subst 207 1 0 1397 4562
mp 207 1397 7962
intro 7963
mp 7935 7961 7964
mp 270 7958 7965
mp 867 7938 7966
= 0 75
refl 65
law 7969
subst 7968 65 1 1397 7970
mp 7934 7967 7971
intro 7972
dne 7973
mp 207 1397 7974
intro 7975
mp 207 1397 1397
intro 7977
mp 208 7976 7978
intro 7979
dne 7980
intro 7981
intro 7982
gen 7983
gen 7984
mp 1021 7933 7985
intro 7986
spec 862 0 1397
= 1337 5115
imp 7989 95
all 7990
imp 7991 95
= 143 1
imp 7993 95
* 1075 0
= 7995 440
imp 7996 95
all 7997
imp 7998 95
imp 7999 435
imp 7994 8000
imp 7653 95
* 1071 0
= 8003 1808
imp 8004 95
all 8005
imp 8006 95
imp 8007 435
imp 8002 8008
all 8009
spec 721 128 1397
spec 8010 0 8011
spec 8001 57 8012
= 1 128
spec 7936 128 7937
mp 659 8015 1397
= 0 143
refl 128
law 8018
subst 8017 128 1 1397 8019
mp 8014 8016 8020
intro 8021
mp 7901 8013 8022
= 7995 8
imp 8024 95
all 8025
imp 8026 95
= 0 5115
spec 59 128 1397
refl 4981
law 8030
subst 8028 4981 128 8029 8031
= 1337 439
imp 8033 95
all 8034
imp 8035 95
= 1337 731
imp 8037 95
all 8038
imp 8039 95
mp 1300 1397 1397
intro 8041
intro 8042
mp 1302 1397 8043
intro 8044
dne 8045
mp 1297 1397 1397
intro 8047
intro 8048
mp 1299 8046 8049
intro 8050
dne 8051
spec 1296 322 8052
imp 435 7999
imp 435 8007
all 8055
spec 715 128 1397
spec 8056 0 8057
spec 8054 20 8058
mp 374 8059 1397
subst 8027 542 439 1397 8060
mp 8040 8053 8061
spec 8054 8 8058
mp 255 8063 1397
subst 8027 164 143 1397 8064
mp 8036 8062 8065
subst 8027 128 4981 8032 8066
mp 7992 8023 8067
mp 782 7988 8068
intro 8069
intro 8070
gen 8071
intro 8072
intro 8073
intro 8074
intro 8075
gen 8076
gen 8077
gen 8078
gen 8079
gen 8080
mp 1016 7987 8081
intro 8082
spec 6020 0 1397
imp 999 374
imp 374 999
imp 8086 95
imp 8085 8087
imp 255 1123
all 8089
imp 1569 378
imp 378 1569
imp 8092 95
imp 8091 8093
imp 8094 95
imp 8090 8095
imp 255 1277
all 8097
= 65 1071
imp 8099 95
all 8100
imp 8101 95
imp 8102 255
imp 255 8102
imp 8104 95
imp 8103 8105
imp 8106 95
imp 8098 8107
all 8108
spec 829 128 1397
spec 8109 20 8110
spec 8096 0 8111
imp 374 1131
all 8113
spec 6016 128 6017
mp 255 8115 1397
imp 513 803
all 8117
imp 1633 8090
spec 839 128 1397
spec 8119 8 8120
mp 8118 8121 1397
mp 8114 8116 8122
mp 5986 8112 8123
mp 8085 1397 1397
intro 8125
intro 8126
mp 8088 8124 8127
intro 8128
dne 8129
mp 999 8130 1397
mp 374 8084 8131
mp 255 8132 1397
intro 8133
intro 8134
gen 8135
intro 8136
intro 8137
gen 8138
gen 8139
gen 8140
mp 1006 8083 8141
intro 8142
+ 440 143
* 731 8144
= 8145 0
* 981 0
+ 8147 983
* 1035 8
* 731 143
+ 8149 8150
= 8151 0
+ 76 983
+ 164 8150
+ 164 0
= 8154 8155
refl 8153
law 8157
subst 8156 983 8 1397 8158
+ 70 8150
= 8151 8160
refl 8148
law 8162
subst 8161 981 20 1397 8163
subst 8152 8153 351 8159 8164
* 0 1212
+ 8166 1318
= 0 8151
+ 8166 983
* 8 1204
+ 8170 8150
+ 8170 0
= 8171 8172
spec 6439 128 6440
refl 8169
law 8175
subst 8173 983 1318 8174 8176
+ 0 8150
= 8151 8178
= 8149 0
= 2600 0
* 143 2346
* 8 731
* 439 8183
= 8184 0
* 1433 439
* 1215 0
* 8 442
= 8187 8188
spec 92 0 1397
spec 91 143 8190
spec 8189 439 8191
* 475 439
* 440 731
= 8194 6438
spec 2360 0 2361
refl 8193
law 8197
subst 8195 475 1433 8196 8198
= 0 8194
spec 2392 0 2393
spec 1488 439 8201
subst 8200 8193 8182 8202 8198
subst 8185 8193 8186 8199 8203
subst 8185 8186 8166 8192 8204
* 143 442
* 439 1808
= 8207 442
spec 6439 0 6440
refl 8206
law 8210
subst 8208 442 2346 8209 8211
* 1204 0
* 439 956
= 8213 8214
spec 2392 439 2393
spec 8215 0 8216
subst 8181 8206 8182 8212 8217
subst 8181 8182 8166 8205 8218
= 8149 70
spec 6439 143 6440
refl 8147
law 8222
subst 8220 981 1212 8221 8223
subst 8180 1213 8166 8219 8224
subst 8179 8147 8166 8225 8163
subst 8152 8169 8167 8177 8226
subst 8168 8148 8167 8227 8163
+ 1433 128
* 439 8229
+ 1215 143
* 731 8231
= 8232 0
* 439 1433
+ 8234 983
* 731 1215
+ 8236 8150
= 8237 0
= 8237 8178
= 8236 0
* 0 981
* 8 1035
= 8242 65
refl 8241
law 8244
subst 8243 981 1212 8221 8245
* 2346 143
* 8183 0
* 8 956
= 8248 8249
spec 91 439 8190
spec 8250 143 8251
* 442 143
* 1808 439
= 8254 2346
refl 8253
law 8256
subst 8255 442 2346 8209 8257
= 0 8254
spec 6728 0 6729
spec 2391 143 8260
subst 8259 8253 8234 8261 8257
subst 8240 8253 8247 8258 8262
subst 8240 8247 8241 8252 8263
subst 8240 8241 8166 8246 8264
refl 8235
law 8266
subst 8239 8234 8166 8265 8267
subst 8238 8169 8167 8177 8268
+ 1215 0
* 731 8270
+ 8236 956
= 8271 8272
* 1048 11
+ 1074 1786
= 8274 8275
all 8276
spec 80 439 1397
spec 8277 1433 8278
spec 8273 128 8279
subst 8233 8235 8167 8269 8280
= 8145 956
= 8144 7138
refl 985
law 8284
subst 8283 475 1433 8196 8285
refl 986
law 8287
subst 8282 985 8229 8286 8288
subst 8146 8230 8167 8281 8289
subst 8146 8167 8148 8228 8290
subst 8146 8148 351 8165 8291
intro 8292
intro 8293
gen 8294
gen 8295
gen 8296
gen 8297
gen 8298
gen 8299
mp 995 8143 8300
intro 8301
= 600 0
= 755 76
refl 894
law 8305
subst 8304 20 0 1397 8306
= 600 1435
subst 8308 128 8 1397 7471
subst 8303 894 65 8307 8309
intro 8310
intro 8311
gen 8312
gen 8313
gen 8314
gen 8315
mp 980 8302 8316
intro 8317
imp 220 95
spec 571 0 1397
spec 570 8 8320
mp 8319 8321 1397
mp 202 1397 8322
intro 8323
dne 8324
intro 8325
gen 8326
gen 8327
mp 973 8318 8328
intro 8329
+ 1074 439
+ 1808 143
+ 8331 8332
= 8333 0
* 952 0
+ 8335 954
* 1049 8
+ 8337 1043
= 8338 0
+ 76 954
+ 164 1043
= 8341 8155
refl 8340
law 8343
subst 8342 954 8 1397 8344
+ 70 1043
= 8338 8346
refl 8336
law 8348
subst 8347 952 20 1397 8349
subst 8339 8340 351 8345 8350
+ 128 143
+ 6438 8352
+ 2346 8353
= 0 8338
+ 2346 6438
+ 8356 8352
+ 8183 6888
+ 8358 0
+ 6888 0
+ 8183 8360
= 8359 8361
* 20 1048
+ 8363 8
+ 8364 0
+ 8363 11
= 8365 8366
all 8367
spec 26 2346 1397
spec 8368 6438 8369
spec 8362 8352 8370
+ 8356 954
+ 8358 1043
= 8373 8359
= 4768 7074
spec 18 143 1397
spec 8375 128 8376
refl 8372
law 8378
subst 8374 954 8352 8377 8379
+ 0 1043
= 8338 8381
= 8337 0
* 6417 0
* 6419 8
= 8385 0
+ 442 956
+ 1808 1074
= 8388 0
+ 2346 956
+ 8183 1074
+ 8183 0
= 8391 8392
spec 6430 0 6431
refl 8390
law 8395
subst 8393 956 6438 8394 8396
+ 0 1074
= 8388 8398
refl 8387
law 8400
subst 8399 442 2346 8209 8401
subst 8389 8390 8356 8397 8402
spec 6448 0 6455
subst 8386 8387 8356 8403 8404
= 8337 70
refl 8335
law 8407
subst 8406 952 6417 6462 8408
subst 8383 8384 8356 8405 8409
subst 8382 8335 8356 8410 8349
subst 8339 8372 8357 8380 8411
subst 8339 8357 8354 8371 8412
subst 8355 8336 8354 8413 8349
+ 6438 143
+ 2346 128
+ 8415 8416
+ 6888 439
+ 8183 143
+ 8418 8419
= 8420 0
+ 2346 8352
+ 6438 8422
+ 6888 8392
= 8424 8361
+ 6890 11
+ 8 7104
= 8426 8427
all 8428
spec 37 6438 1397
spec 8429 2346 8430
spec 8425 8352 8431
+ 143 8416
+ 6438 8433
+ 439 8419
+ 6888 8435
= 8436 8360
= 8435 0
+ 2346 954
+ 8183 1043
= 8440 8392
refl 8439
law 8442
subst 8441 954 8352 8377 8443
+ 439 8392
+ 8183 4768
= 8445 8446
+ 731 11
+ 8 4833
= 8448 8449
all 8450
spec 37 143 1397
spec 8451 2346 8452
spec 8447 128 8453
subst 8438 8439 8422 8444 8454
refl 8434
law 8456
subst 8437 8433 8422 8455 8457
+ 8418 0
+ 6888 4768
= 8459 8460
+ 6890 8
+ 8462 0
= 8463 8426
all 8464
spec 26 6438 1397
spec 8465 143 8466
spec 8461 8416 8467
subst 8421 8434 8423 8458 8468
subst 8421 8423 8354 8432 8469
+ 8415 958
+ 8418 8332
= 8472 8459
= 8332 7138
refl 958
law 8475
subst 8474 442 2346 8209 8476
refl 8471
law 8478
subst 8473 958 8416 8477 8479
+ 0 8332
= 8333 8481
= 8331 7074
refl 957
law 8484
subst 8483 956 6438 8394 8485
refl 959
law 8487
subst 8482 957 8415 8486 8488
subst 8334 8471 8417 8480 8489
subst 8334 8417 8354 8470 8490
subst 8334 8354 8336 8414 8491
subst 8334 8336 351 8351 8492
intro 8493
intro 8494
gen 8495
gen 8496
gen 8497
gen 8498
gen 8499
gen 8500
gen 8501
mp 969 8330 8502
intro 8503
+ 2746 8
= 0 8505
= 8505 0
spec 6 0 1397
= 8505 16
refl 946
law 8510
subst 8509 945 1 3489 8511
subst 8507 5 0 8508 8512
subst 8506 946 0 8513 8511
subst 616 0 946 8514 1397
intro 8515
gen 8516
gen 8517
gen 8518
mp 951 8504 8519
intro 8520
+ 0 57
spec 18 0 1397
spec 17 57 8523
+ 8 57
= 0 8525
= 8525 0
s 2
s 3784
= 8529 209
refl 8528
law 8531
subst 8530 2 0 3463 8532
addS 0 1
law 8534
subst 8527 8528 209 8533 8535
refl 8522
law 8537
subst 8526 8522 209 8536 8538
subst 3273 8522 266 8524 8539
gen 8540
mp 944 8521 8541
intro 8542
= 954 0
+ 8 20
+ 20 128
= 8546 28
refl 8545
law 8548
subst 8547 20 0 1397 8549
+ 0 128
= 954 8551
refl 935
law 8553
subst 8552 128 8 1397 8554
subst 8544 8545 11 8550 8555
intro 8556
intro 8557
gen 8558
gen 8559
gen 8560
gen 8561
mp 942 8543 8562
intro 8563
* 573 20
+ 8565 0
= 8566 164
imp 8567 95
all 8568
imp 8569 95
= 923 8565
imp 8571 95
all 8572
imp 8573 95
s 983
+ 8575 0
* 575 128
= 8576 8577
imp 8578 95
all 8579
imp 8580 95
+ 8577 0
= 8582 8
imp 8583 95
all 8584
imp 8585 95
= 8576 8
imp 8587 95
all 8588
imp 8589 95
imp 8586 8590
imp 8581 8591
s 8150
+ 8593 0
= 8594 20
imp 8595 95
all 8596
imp 8597 95
= 8594 8
imp 8599 95
all 8600
imp 8601 95
imp 124 8602
imp 8598 8603
all 8604
* 278 8
s 164
spec 141 8607 1397
spec 8605 8606 8608
spec 8592 76 8609
+ 162 57
+ 8611 0
= 8612 8565
imp 8613 95
all 8614
imp 8615 95
= 923 8611
imp 8617 95
all 8618
imp 8619 95
+ 983 57
= 8576 8621
imp 8622 95
all 8623
imp 8624 95
+ 8621 0
= 8626 8
imp 8627 95
all 8628
imp 8629 95
imp 8630 8590
imp 8625 8631
+ 164 57
spec 8605 8633 8608
spec 8632 8606 8634
= 8607 8633
= 922 0
imp 8637 8590
spec 126 8607 1397
spec 8638 8633 8639
+ 57 901
= 0 8611
= 8611 0
+ 901 57
+ 750 0
+ 0 750
= 8645 8646
spec 18 901 1397
spec 8647 57 8648
= 8611 8522
refl 8633
law 8651
subst 8650 164 901 1456 8652
subst 8643 8644 8641 8649 8653
subst 8642 8633 8641 8654 8652
s 901
+ 750 57
= 0 8657
= 8657 0
+ 901 1
s 8660
+ 750 1
s 8662
= 8663 209
add0 901
law 8665
refl 8661
law 8667
subst 8664 8660 901 8666 8668
addS 901 1
law 8670
subst 8659 8661 8656 8669 8671
refl 8644
law 8673
subst 8658 8644 8656 8672 8674
= 922 209
refl 8607
law 8677
subst 8676 164 901 1456 8678
subst 8637 8656 8644 8675 8679
subst 8637 8644 8641 8649 8680
subst 8637 8641 8633 8655 8681
mp 8636 8640 8682
mp 8620 8635 8683
+ 162 20
+ 8685 0
= 8686 8565
imp 8687 95
all 8688
imp 8689 95
= 8612 8685
imp 8691 95
all 8692
imp 8693 95
+ 983 128
= 8626 8695
imp 8696 95
all 8697
imp 8698 95
+ 8695 0
= 8700 8
imp 8701 95
all 8702
imp 8703 95
imp 8704 8630
imp 8699 8705
+ 8150 57
+ 8707 0
= 8708 20
imp 8709 95
all 8710
imp 8711 95
= 8708 8
imp 8713 95
all 8714
imp 8715 95
imp 124 8716
imp 8712 8717
all 8718
+ 164 8
spec 141 8633 1397
spec 8719 8720 8721
spec 8706 8606 8722
= 163 162
imp 8724 95
all 8725
imp 8726 95
+ 983 0
= 8728 983
imp 8729 95
all 8730
imp 8731 95
+ 983 8
= 8626 8733
imp 8734 95
all 8735
imp 8736 95
imp 270 8737
imp 8732 8738
+ 8150 0
= 8740 8150
imp 8741 95
all 8742
imp 8743 95
+ 8150 20
+ 8745 0
+ 8150 8
= 8746 8747
imp 8748 95
all 8749
imp 8750 95
imp 124 8751
imp 8744 8752
all 8753
* 1048 439
+ 8755 0
= 8756 128
imp 8757 95
all 8758
imp 8759 95
+ 8755 20
+ 8761 0
= 8762 151
imp 8763 95
all 8764
imp 8765 95
imp 124 8766
imp 8760 8767
all 8768
all 8769
spec 160 164 1397
spec 8770 164 8771
spec 8754 57 8772
spec 8739 8 8773
spec 113 164 1397
mp 8727 8774 8775
mp 346 8776 1397
mp 8694 8723 8777
= 8720 8606
= 8685 0
imp 8780 8704
spec 126 8720 1397
spec 8781 8606 8782
+ 8 901
= 0 8565
= 8565 0
* 2997 8
+ 57 143
* 8788 20
= 8789 0
+ 2737 164
+ 2738 162
= 8792 0
+ 8 164
+ 20 162
= 8795 28
refl 8794
law 8797
subst 8796 164 901 1456 8798
+ 0 162
= 8792 8800
refl 8791
law 8802
subst 8801 2737 8 3794 8803
subst 8793 8794 8784 8799 8804
* 8788 0
+ 61 475
= 8806 8807
* 3274 0
+ 61 65
= 8809 8810
all 8811
spec 86 57 1397
spec 8812 128 8813
spec 8808 8 8814
subst 8790 8791 8784 8805 8815
= 8565 5318
= 573 0
+ 128 57
= 144 7138
spec 18 128 1397
spec 8820 57 8821
+ 143 57
= 0 8823
= 8823 0
s 3828
+ 143 1
s 8827
= 8828 209
refl 8826
law 8830
subst 8829 3828 128 3830 8831
addS 128 1
law 8833
subst 8825 8826 278 8832 8834
refl 8819
law 8836
subst 8824 8819 278 8835 8837
subst 8818 8819 2997 8822 8838
refl 8606
law 8840
subst 8817 278 2997 8839 8841
subst 8786 8787 8784 8816 8842
subst 8785 8606 8784 8843 8841
+ 901 8
spec 8647 8 8648
= 8685 45
refl 8720
law 8848
subst 8847 164 901 1456 8849
subst 8780 8845 8784 8846 8850
subst 8780 8784 8606 8844 8851
mp 8779 8783 8852
mp 8690 8778 8853
mp 8616 8684 8854
mp 8574 8610 8855
= 8582 473
imp 8857 95
all 8858
imp 8859 95
imp 137 8860
imp 4854 8861
= 4866 439
imp 8863 95
all 8864
imp 8865 95
* 4865 20
+ 8867 0
= 8868 440
imp 8869 95
all 8870
imp 8871 95
imp 124 8872
imp 8866 8873
all 8874
s 1048
+ 8876 0
= 8877 128
imp 8878 95
all 8879
imp 8880 95
* 8876 20
+ 8882 0
= 8883 164
imp 8884 95
all 8885
imp 8886 95
imp 124 8887
imp 8881 8888
all 8889
all 8890
spec 173 278 1397
spec 8891 20 8892
spec 8875 8 8893
spec 8862 0 8894
mp 921 8895 1397
mp 124 8896 1397
mp 8570 8856 8897
intro 8898
intro 8899
intro 8900
gen 8901
gen 8902
gen 8903
gen 8904
mp 934 8564 8905
intro 8906
= 1421 75
imp 8908 95
all 8909
imp 8910 95
imp 412 8911
spec 715 0 1397
spec 714 8 8913
spec 8912 128 8914
mp 880 1397 1397
intro 8916
intro 8917
mp 892 1397 8918
intro 8919
dne 8920
mp 880 8915 8921
mp 900 1397 8922
spec 8912 20 8914
mp 890 1397 1397
intro 8925
intro 8926
mp 892 1397 8927
intro 8928
dne 8929
mp 884 1397 1397
intro 8931
intro 8932
mp 889 8930 8933
intro 8934
dne 8935
mp 884 8924 8936
mp 905 1397 8937
= 65 2584
imp 8939 95
all 8940
imp 8941 95
= 65 2334
imp 8943 95
all 8944
imp 8945 95
imp 1322 8946
imp 8942 8947
imp 1303 8948
= 65 8363
imp 8950 95
all 8951
imp 8952 95
= 65 2587
imp 8954 95
all 8955
imp 8956 95
imp 8957 749
imp 8953 8958
imp 1685 8959
all 8960
= 322 1048
imp 8962 95
all 8963
imp 8964 95
imp 1676 378
imp 1728 8966
all 8967
imp 8968 95
imp 8965 8969
imp 8970 95
imp 8971 95
imp 6038 8972
imp 8973 95
= 65 6890
imp 8975 95
all 8976
imp 8977 95
imp 8953 759
imp 8978 8979
imp 8974 8980
all 8981
all 8982
imp 1780 736
all 8984
imp 8985 95
imp 730 8986
imp 8987 95
imp 8988 95
imp 1853 8989
imp 8990 95
= 65 6878
imp 8992 95
all 8993
imp 8994 95
imp 8995 760
imp 8991 8996
all 8997
all 8998
all 8999
spec 766 143 1397
spec 9000 128 9001
spec 8983 20 9002
spec 8961 8 9003
spec 8949 0 9004
mp 744 9005 1397
mp 749 9006 1397
mp 754 9007 1397
intro 9008
intro 9009
gen 9010
mp 906 8938 9011
intro 9012
mp 909 8923 9013
intro 9014
intro 9015
gen 9016
gen 9017
gen 9018
gen 9019
mp 917 8907 9020
intro 9021
= 475 935
imp 9023 95
all 9024
imp 9025 95
= 475 20
imp 9027 95
all 9028
= 442 954
imp 9030 95
all 9031
imp 9032 95
= 7443 935
spec 9031 11 1397
* 439 21
= 9036 0
+ 1075 440
= 9038 0
= 441 144
refl 485
law 9041
subst 9040 475 20 1397 9042
+ 0 440
= 9038 9044
refl 7444
law 9046
subst 9045 473 128 1397 9047
subst 9039 485 935 9043 9048
* 439 28
+ 1075 442
= 9050 9051
* 731 11
+ 1808 956
= 9053 9054
all 9055
spec 80 143 1397
spec 9056 8 9057
spec 9052 0 9058
subst 9037 7444 935 9049 9059
mp 9034 9035 9060
intro 9061
mp 9033 1397 9062
intro 9063
gen 9064
mp 9029 1397 9065
intro 9066
dne 9067
mp 9026 1397 9068
intro 9069
gen 9070
mp 403 1397 9071
intro 9072
dne 9073
intro 9074
intro 9075
gen 9076
gen 9077
gen 9078
mp 876 9022 9079
intro 9080
+ 5243 0
= 9082 75
imp 9083 95
all 9084
imp 9085 95
= 266 5243
imp 9087 95
all 9088
imp 9089 95
= 9082 8
imp 9091 95
all 9092
imp 9093 95
imp 9094 270
imp 9090 9095
spec 5926 5243 5927
spec 9096 65 9097
= 57 5243
imp 3415 270
spec 126 57 1397
spec 9100 5243 9101
= 0 5243
spec 62 57 1397
refl 5243
law 9105
subst 9103 5243 57 9104 9106
mp 9099 9102 9107
mp 9090 9098 9108
= 9082 164
imp 9110 95
all 9111
imp 9112 95
imp 270 9113
imp 321 9114
+ 2738 0
= 9116 473
imp 9117 95
all 9118
imp 9119 95
imp 124 9120
imp 659 9121
all 9122
= 9116 164
imp 9124 95
all 9125
imp 9126 95
imp 124 9127
imp 321 9128
all 9129
all 9130
spec 173 57 1397
spec 9131 8 9132
spec 9123 57 9133
spec 9115 0 9134
mp 346 9135 1397
mp 270 9136 1397
mp 9086 9109 9137
intro 9138
intro 9139
gen 9140
gen 9141
mp 871 9081 9142
intro 9143
spec 860 0 1397
spec 859 57 9145
mp 782 9146 1397
spec 103 0 1397
mp 103 9147 9148
intro 9149
gen 9150
mp 863 9144 9151
intro 9152
spec 4949 0 4950
imp 208 137
imp 412 9155
spec 850 8 1397
spec 9156 0 9157
mp 435 9158 1397
mp 208 9159 1397
mp 124 9154 9160
spec 850 0 1397
spec 849 8 9162
mp 255 9163 1397
mp 1017 9164 1397
mp 220 9161 9165
mp 120 1397 9166
intro 9167
= 0 8
subst 120 1 8 4921 1397
intro 9170
= 54 20
imp 9172 95
all 9173
imp 9174 95
spec 856 8 1397
subst 374 0 1 1397 1397
mp 9175 9176 9177
mp 340 9171 9178
refl 0
law 9180
subst 9169 0 8 9179 9181
mp 120 1397 9182
intro 9183
mp 208 9168 9184
intro 9185
dne 9186
mp 120 1397 9187
intro 9188
subst 9169 0 1 1397 9181
subst 616 1 0 9190 1397
intro 9191
spec 856 0 1397
subst 255 8 1 1397 1397
mp 855 9193 9194
mp 207 9192 9195
mp 120 1397 9196
intro 9197
mp 1017 9189 9198
intro 9199
dne 9200
intro 9201
intro 9202
gen 9203
gen 9204
mp 861 9153 9205
intro 9206
= 0 1233
refl 54
law 9209
subst 9208 54 8 1397 9210
subst 616 54 1 3567 9211
mp 340 1397 9212
intro 9213
gen 9214
mp 854 1397 9215
intro 9216
dne 9217
intro 9218
gen 9219
mp 857 9207 9220
intro 9221
= 8155 20
imp 9223 95
all 9224
imp 9225 95
= 129 164
imp 9227 95
all 9228
imp 9229 95
= 144 162
imp 9231 95
all 9232
imp 9233 95
= 163 8
imp 9235 95
all 9236
imp 9237 95
imp 9238 4641
imp 9234 9239
= 4768 20
imp 9241 95
all 9242
imp 9243 95
imp 124 4772
imp 9244 9245
all 9246
spec 141 20 1397
spec 9247 76 9248
spec 9240 8 9249
= 144 473
imp 9251 95
all 9252
imp 9253 95
imp 270 9254
spec 846 20 1397
spec 9255 0 9256
mp 270 9257 7965
mp 9230 9250 9258
= 164 0
imp 9260 9238
spec 126 76 1397
spec 9261 8 9262
mp 432 9263 1397
mp 9226 9259 9264
intro 9265
* 20 1
mul0 20
law 9268
= 164 322
refl 76
law 9271
subst 9270 0 1 1397 9272
subst 9260 9267 1 9269 9273
= 0 164
subst 9275 76 8 1397 9272
subst 616 76 1 9274 9276
mp 340 1397 9277
intro 9278
mp 208 9266 9279
mp 133 1397 9280
intro 9281
gen 9282
mp 434 1397 9283
intro 9284
dne 9285
intro 9286
intro 9287
gen 9288
gen 9289
mp 851 9222 9290
intro 9291
+ 1232 0
= 9293 75
imp 9294 95
all 9295
imp 9296 95
= 28 1232
imp 9298 95
all 9299
imp 9300 95
= 129 4981
imp 9302 95
all 9303
imp 9304 95
+ 4981 0
= 9306 8
imp 9307 95
all 9308
imp 9309 95
imp 9310 137
imp 9305 9311
= 144 20
imp 9313 95
all 9314
imp 9315 95
imp 124 4641
imp 9316 9317
all 9318
spec 141 8 1397
spec 9319 5014 9320
spec 9312 65 9321
= 8 5014
imp 616 137
spec 126 8 1397
spec 9324 5014 9325
= 0 1232
spec 59 8 1397
refl 5014
law 9329
subst 9327 5014 8 9328 9330
mp 9323 9326 9331
mp 9301 9322 9332
= 28 20
imp 9334 95
all 9335
imp 9336 95
= 129 128
imp 9338 95
all 9339
imp 9340 95
= 9306 164
imp 9342 95
all 9343
imp 9344 95
imp 270 9345
imp 9341 9346
= 163 473
imp 9348 95
all 9349
imp 9350 95
imp 124 9351
imp 4760 9352
all 9353
= 4768 128
imp 9355 95
all 9356
imp 9357 95
+ 1075 0
= 9359 164
imp 9360 95
all 9361
imp 9362 95
imp 124 9363
imp 9358 9364
all 9365
all 9366
spec 173 8 1397
spec 9367 8 9368
spec 9354 57 9369
spec 9347 0 9370
spec 113 8 1397
mp 9337 9371 9372
mp 270 9373 1397
mp 9297 9333 9374
intro 9375
gen 9376
gen 9377
mp 847 9292 9378
intro 9379
mp 374 8084 1397
mp 255 9381 1397
intro 9382
intro 9383
gen 9384
intro 9385
gen 9386
gen 9387
mp 840 9380 9388
intro 9389
= 442 8
imp 9391 95
all 9392
imp 9393 95
imp 9394 435
imp 1507 9395
spec 706 0 1397
spec 705 128 9397
spec 9396 20 9398
mp 378 9399 1397
mp 500 9400 1397
mp 374 8084 9401
mp 255 9402 1397
intro 9403
intro 9404
gen 9405
intro 9406
intro 9407
gen 9408
gen 9409
gen 9410
mp 837 9390 9411
intro 9412
imp 759 255
imp 255 759
imp 9415 95
imp 9414 9416
imp 8946 374
imp 374 8946
imp 9419 95
imp 9418 9420
imp 9421 95
imp 5986 9422
= 65 162
imp 9424 95
all 9425
imp 9426 95
imp 9427 378
imp 378 9427
imp 9429 95
imp 9428 9430
imp 9431 95
imp 805 9432
all 9433
spec 817 8 1397
spec 9434 20 9435
spec 9423 0 9436
mp 821 9437 1397
mp 9414 1397 1397
intro 9439
intro 9440
mp 9417 9438 9441
intro 9442
dne 9443
subst 435 75 894 1438 1397
mp 759 9444 9445
intro 9446
mp 822 1397 9447
= 0 542
refl 75
law 9450
subst 9449 75 894 1438 9451
spec 6366 20 6367
mp 255 9453 1397
subst 435 894 75 9452 9454
intro 9455
mp 823 9448 9456
intro 9457
intro 9458
gen 9459
gen 9460
gen 9461
mp 830 9413 9462
intro 9463
spec 59 20 1397
= 65 164
imp 9466 95
all 9467
imp 9468 95
imp 374 782
imp 255 9470
all 9471
imp 9472 95
imp 778 9473
imp 9474 95
imp 9475 95
imp 103 9476
imp 9477 95
= 61 128
imp 9479 95
all 9480
imp 9481 95
imp 378 782
imp 374 9483
all 9484
imp 9485 95
imp 9482 9486
imp 9487 95
imp 9488 95
imp 778 9489
imp 9490 95
= 65 5115
imp 9492 95
all 9493
imp 9494 95
imp 999 9495
imp 9427 9496
imp 9491 9497
= 61 143
imp 9499 95
all 9500
imp 9501 95
imp 513 782
imp 378 9503
all 9504
imp 9505 95
imp 9502 9506
imp 9507 95
imp 9508 95
imp 9482 9509
imp 9510 95
= 65 1232
imp 9512 95
all 9513
imp 9514 95
imp 754 9515
imp 759 9516
imp 9511 9517
all 9518
imp 735 378
imp 513 9520
all 9521
imp 9522 95
imp 726 9523
imp 9524 95
imp 9525 95
imp 730 9526
imp 9527 95
imp 749 759
imp 754 9529
imp 9528 9530
all 9531
all 9532
spec 766 0 1397
spec 765 8 9534
spec 9533 57 9535
spec 9519 20 9536
spec 9498 0 9537
spec 793 0 1397
spec 792 8 9539
mp 805 9540 1397
mp 9478 9538 9541
= 5318 76
spec 9467 20 1397
spec 1436 0 1437
subst 9275 76 5318 9545 9272
mp 9543 9544 9546
intro 9547
mp 9469 9542 9548
mp 809 9549 1397
subst 435 1232 20 9465 9550
intro 9551
mp 810 1397 9552
spec 7460 8 7461
mp 374 9554 1397
intro 9555
mp 811 9553 9556
intro 9557
intro 9558
gen 9559
gen 9560
gen 9561
mp 818 9464 9562
intro 9563
= 475 542
imp 9565 95
all 9566
imp 9567 95
* 128 70
= 9569 75
spec 9566 70 1397
* 143 894
= 9572 0
* 322 8
* 473 20
= 9575 5318
refl 9574
law 9577
subst 9576 322 20 1397 9578
= 0 9575
spec 1489 0 1490
spec 1446 8 9581
subst 9580 9574 9569 9582 9578
subst 9573 9574 75 9579 9583
mp 9570 9571 9584
intro 9585
mp 9568 1397 9586
intro 9587
gen 9588
mp 403 1397 9589
intro 9590
dne 9591
intro 9592
gen 9593
gen 9594
gen 9595
mp 802 9564 9596
intro 9597
spec 103 8 1397
mp 778 1397 9599
mp 103 1397 9148
spec 769 0 1397
spec 768 57 9602
mp 771 9603 9382
intro 9604
intro 9605
gen 9606
mp 785 9601 9607
intro 9608
mp 788 9600 9609
intro 9610
intro 9611
gen 9612
gen 9613
mp 794 9598 9614
intro 9615
spec 98 8 1397
subst 412 8 0 1397 9617
intro 9618
gen 9619
gen 9620
mp 770 9616 9621
intro 9622
= 65 4761
imp 9624 95
all 9625
imp 9626 95
imp 9627 1328
all 9628
imp 9629 95
imp 1322 9630
imp 9631 95
imp 9632 95
imp 8942 9633
imp 9634 95
imp 9635 95
all 9636
= 65 4784
imp 9638 95
all 9639
imp 9640 95
imp 9641 379
all 9642
imp 9643 95
imp 255 9644
imp 9645 95
imp 9646 95
imp 9627 9647
imp 9648 95
imp 9649 95
all 9650
imp 9651 95
spec 701 896 1397
spec 9652 901 9653
= 76 2334
imp 9655 95
all 9656
imp 9657 95
= 322 1318
imp 9659 95
all 9660
imp 9661 95
= 322 2584
imp 9663 95
all 9664
imp 9665 95
mp 9632 1397 1397
intro 9667
intro 9668
mp 9634 1397 9669
intro 9670
dne 9671
mp 9629 1397 1397
intro 9673
intro 9674
mp 9631 9672 9675
intro 9676
dne 9677
spec 9628 20 9678
= 745 745
spec 9664 439 1397
refl 745
law 9682
mp 9680 9681 9683
intro 9684
mp 9666 9679 9685
= 750 750
spec 9660 143 1397
refl 750
law 9689
mp 9687 9688 9690
intro 9691
mp 9662 9686 9692
= 322 1212
imp 9694 95
all 9695
imp 9696 95
= 76 1212
imp 9698 95
all 9699
imp 9700 95
= 475 8
imp 9702 95
all 9703
imp 9704 95
imp 412 9705
imp 500 9706
= 442 20
imp 9708 95
all 9709
imp 9710 95
imp 435 9394
imp 9711 9712
all 9713
spec 706 20 1397
spec 9714 8 9715
spec 9707 2334 9716
= 322 1323
imp 9718 95
all 9719
imp 9720 95
= 322 4761
imp 9722 95
all 9723
imp 9724 95
imp 9641 2428
all 9726
imp 9727 95
imp 2422 9728
= 76 4761
imp 9730 95
all 9731
imp 9732 95
imp 9729 95
imp 9734 95
imp 9733 9735
mp 9734 1397 1397
intro 9737
intro 9738
mp 9736 1397 9739
intro 9740
dne 9741
mp 9727 1397 1397
intro 9743
intro 9744
mp 9729 9742 9745
intro 9746
dne 9747
spec 9726 20 9748
mp 9725 9749 1397
mp 9721 9750 1397
mp 404 9717 9751
= 65 1204
imp 9753 95
all 9754
imp 9755 95
spec 8054 143 8058
mp 1682 1397 1397
intro 9758
intro 9759
mp 1684 1397 9760
intro 9761
dne 9762
mp 1679 1397 1397
intro 9764
intro 9765
mp 1681 9763 9766
intro 9767
dne 9768
spec 1678 0 9769
= 1337 4761
imp 9771 95
all 9772
imp 9773 95
spec 8001 731 8012
mp 7901 9775 1397
= 0 473
refl 322
law 9778
subst 9777 322 8 1397 9779
mp 9733 1397 1397
intro 9781
intro 9782
mp 9736 1397 9783
intro 9784
dne 9785
subst 9641 8 322 9780 9786
mp 9774 9776 9787
mp 1276 9770 9788
= 1337 1323
imp 9790 95
all 9791
imp 9792 95
spec 8001 439 8012
mp 7901 9794 1397
mp 2422 1397 1397
intro 9796
intro 9797
mp 9729 9742 9798
intro 9799
dne 9800
subst 2427 8 322 9780 9801
mp 9793 9795 9802
mp 735 9789 9803
mp 513 9757 9804
subst 9756 322 8 1397 9805
mp 9701 9752 9806
mp 9697 1397 9807
intro 9808
gen 9809
mp 411 9693 9810
intro 9811
dne 9812
mp 9658 1397 9813
intro 9814
gen 9815
mp 9637 9654 9816
intro 9817
dne 9818
mp 759 1397 9819
intro 9820
= 0 755
= 1435 1
subst 9823 1 8 4921 3489
subst 9822 894 1 9824 8306
subst 435 1 894 9825 7817
mp 759 1397 9826
intro 9827
mp 1017 9821 9828
intro 9829
dne 9830
intro 9831
intro 9832
intro 9833
gen 9834
gen 9835
gen 9836
gen 9837
gen 9838
mp 767 9623 9839
intro 9840
spec 402 0 1397
= 143 209
imp 9843 95
all 9844
spec 214 128 1397
mp 7901 9846 1397
= 164 20
* 164 209
= 9849 236
* 162 209
* 128 209
= 9851 9852
= 162 128
imp 9853 9854
* 983 209
= 9856 237
imp 9857 984
all 9858
spec 245 164 1397
spec 9859 20 9860
spec 9855 0 9861
= 1483 322
* 162 439
= 9864 0
* 600 8
* 981 20
= 9867 0
subst 9868 162 750 2362 1397
* 8 2334
= 0 9867
* 2334 8
* 1212 20
= 9873 0
* 128 896
* 143 745
= 9876 0
* 901 143
spec 1473 143 1474
* 164 143
= 9864 2346
refl 9880
law 9882
subst 9881 164 901 1456 9883
= 0 9864
spec 1485 143 1491
subst 9885 9880 9875 9886 9883
subst 9877 9880 9878 9884 9887
subst 9877 9878 9870 9879 9888
* 128 473
* 143 1075
= 9891 475
spec 2360 8 2361
refl 9890
law 9894
subst 9892 473 896 9893 9895
= 1213 8206
spec 1489 143 1490
spec 9897 8 9898
subst 9874 9890 9875 9896 9899
subst 9874 9875 9870 9889 9900
= 9867 5318
refl 9866
law 9903
subst 9902 600 2334 2370 9904
subst 9868 9872 9870 9901 9905
subst 9871 9866 9870 9906 9904
subst 9865 9878 9870 9879 9884
subst 9865 9870 9866 9907 9908
subst 9865 9866 750 9869 9909
subst 9863 143 209 1397 9910
mp 9850 9862 9911
mp 9848 1397 9912
intro 9913
gen 9914
mp 9845 9847 9915
intro 9916
dne 9917
mp 432 9842 9918
intro 9919
mp 404 1397 9920
intro 9921
gen 9922
mp 711 1397 9923
intro 9924
dne 9925
intro 9926
intro 9927
gen 9928
gen 9929
gen 9930
mp 722 9841 9931
intro 9932
= 2352 162
imp 9934 95
all 9935
imp 9936 95
spec 9935 0 1397
= 9866 0
* 143 164
= 9940 475
refl 1443
law 9942
subst 9941 76 8 1397 9943
* 0 755
= 0 9940
= 9940 0
* 128 5318
* 143 901
= 9949 0
* 0 542
* 8 600
= 9952 65
refl 9951
law 9954
subst 9953 542 755 1466 9955
* 1435 20
* 896 0
* 8 475
= 9958 9959
spec 91 128 8190
spec 9960 20 9961
* 322 20
* 473 128
= 9964 1435
spec 1454 0 1455
refl 9963
law 9967
subst 9965 322 1435 9966 9968
= 0 9964
spec 1446 20 9581
subst 9970 9963 9948 9971 9968
subst 9950 9963 9957 9969 9972
subst 9950 9957 9951 9962 9973
subst 9950 9951 9945 9956 9974
subst 9941 76 5318 9545 9943
subst 9947 9948 9945 9975 9976
subst 9946 1443 9945 9977 9943
= 9872 0
* 20 1435
= 9875 0
* 5318 128
* 901 0
* 8 322
= 9983 9984
spec 91 20 8190
spec 9985 128 9986
* 76 128
= 9880 1433
refl 9988
law 9990
subst 9989 76 5318 9545 9991
= 0 9880
spec 1447 0 1448
spec 1426 128 9994
subst 9993 9988 9980 9995 9991
subst 9981 9988 9982 9992 9996
subst 9981 9982 9945 9987 9997
= 9890 322
refl 1422
law 10000
subst 9999 322 1435 9966 10001
spec 2342 0 2343
subst 9979 1422 9980 10002 10003
subst 9979 9980 9945 9998 10004
= 9866 70
refl 708
law 10007
subst 10006 542 755 1466 10008
subst 9939 1421 9945 10005 10009
subst 9939 9945 1443 9978 10010
subst 9939 1443 164 9944 10011
mp 709 9938 10012
intro 10013
mp 9937 1397 10014
intro 10015
gen 10016
mp 434 1397 10017
intro 10018
dne 10019
intro 10020
gen 10021
gen 10022
gen 10023
mp 716 9933 10024
intro 10025
imp 9029 95
= 442 128
imp 10028 95
all 10029
imp 10030 95
= 1445 20
spec 10029 65 1397
* 439 75
= 10034 0
* 1075 8
= 10036 0
= 10036 70
refl 1337
law 10039
subst 10038 473 128 1397 10040
subst 10037 322 20 1397 10041
= 0 10036
* 439 76
= 7995 10044
spec 2392 8 2393
spec 10045 0 10046
subst 10043 1337 1445 10047 10040
subst 10035 1337 20 10042 10048
mp 10032 10033 10049
intro 10050
mp 10031 1397 10051
intro 10052
gen 10053
mp 403 1397 10054
intro 10055
dne 10056
mp 10027 1397 10057
intro 10058
gen 10059
mp 403 1397 10060
intro 10061
dne 10062
intro 10063
intro 10064
gen 10065
gen 10066
gen 10067
mp 707 10026 10068
intro 10069
imp 513 379
all 10071
imp 10072 95
imp 255 10073
imp 10074 95
imp 10075 95
imp 378 10076
imp 10077 95
imp 10078 95
all 10079
imp 10080 95
imp 9341 10081
= 28 143
imp 10083 95
all 10084
imp 10085 95
imp 10086 696
all 10087
spec 699 8 1397
spec 10088 8 10089
spec 10082 0 10090
mp 9337 10091 9372
gen 10092
gen 10093
mp 702 10070 10094
intro 10095
= 28 278
imp 10097 95
all 10098
imp 10099 95
imp 10100 696
all 10101
all 10102
imp 699 10103
all 10104
imp 4943 696
all 10106
all 10107
ind 699
imp 374 256
all 10110
imp 10111 95
imp 98 10112
imp 10113 95
imp 10114 95
imp 255 10115
imp 10116 95
spec 694 0 1397
= 76 20
imp 10119 95
all 10120
imp 10121 95
imp 374 374
imp 255 10123
all 10124
imp 10125 95
imp 10122 10126
imp 10127 95
imp 10128 95
imp 435 10129
imp 10130 95
spec 250 8 1397
mp 4943 10132 1397
subst 341 8 1 10133 4920
spec 264 0 1397
subst 10131 1 8 10134 10135
mp 10117 10118 10136
intro 10137
intro 10138
gen 10139
gen 10140
mp 10108 10109 10141
imp 315 9169
= 323 20
imp 10144 95
all 10145
imp 10146 95
imp 10147 95
imp 300 10148
imp 10149 95
imp 321 10150
imp 10151 95
imp 10143 10152
imp 10153 95
imp 10154 95
all 10155
spec 366 0 1397
spec 365 8 10157
imp 683 95
all 10159
imp 10160 95
imp 530 95
all 10162
= 11 143
imp 10164 95
all 10165
imp 10166 95
= 28 439
imp 10168 95
all 10169
imp 10170 95
imp 10171 696
= 28 731
imp 10173 95
all 10174
imp 10175 95
imp 10176 696
all 10177
spec 10178 0 1397
spec 10172 20 10179
= 10 573
imp 10181 95
all 10182
imp 10183 95
spec 369 0 1397
spec 368 128 10185
= 129 573
imp 10187 95
all 10188
imp 10189 95
imp 4641 202
imp 663 10191
imp 124 5904
imp 2583 10193
all 10194
spec 141 209 1397
spec 10195 20 10196
spec 10192 278 10197
mp 10151 1397 1397
intro 10199
intro 10200
mp 10153 1397 10201
intro 10202
dne 10203
= 1 20
imp 10205 95
= 5 128
imp 10207 95
all 10208
imp 10209 95
spec 7949 20 7950
spec 118 20 1397
mp 10210 10211 10212
subst 207 1 20 1397 4562
mp 315 1397 10214
intro 10215
mp 10206 10213 10216
mp 321 10204 10217
mp 300 1397 1397
intro 10219
intro 10220
mp 10149 10218 10221
intro 10222
dne 10223
mp 300 10198 10224
mp 10190 10225 1397
mp 10184 10186 10226
mp 10167 10180 10227
imp 735 514
all 10229
imp 10230 95
imp 378 10231
imp 10232 95
imp 10233 95
imp 513 10234
imp 10235 95
imp 10236 95
all 10237
imp 10238 95
spec 10237 0 1397
= 20 128
imp 7993 10241
= 958 143
imp 10243 95
all 10244
imp 10245 95
imp 10246 95
imp 599 10247
imp 10248 95
imp 1664 10249
imp 10250 95
imp 10242 10251
imp 10252 95
imp 735 255
imp 378 10254
all 10255
imp 10256 95
imp 513 10257
imp 10258 95
imp 10259 95
imp 374 10260
imp 10261 95
imp 10262 10236
imp 10253 10263
= 8 143
imp 7653 10265
= 185 731
imp 10267 95
all 10268
imp 10269 95
+ 956 20
= 10271 439
imp 10272 95
all 10273
imp 10274 95
imp 10275 95
imp 10270 10276
imp 10277 95
imp 1203 10278
imp 10279 95
imp 10266 10280
imp 10281 95
imp 1276 255
imp 374 10283
all 10284
imp 10285 95
imp 735 10286
imp 10287 95
imp 10288 95
imp 255 10289
imp 10290 95
imp 1276 10254
all 10292
imp 10293 95
imp 513 10294
imp 10295 95
imp 10296 95
imp 735 10297
imp 10298 95
imp 10291 10299
imp 10282 10300
all 10301
imp 7651 654
= 185 1048
imp 10304 95
all 10305
imp 10306 95
+ 1786 20
= 10308 128
imp 10309 95
all 10310
imp 10311 95
imp 10312 95
imp 10307 10313
imp 10314 95
imp 1807 10315
imp 10316 95
imp 10303 10317
imp 10318 95
imp 1676 255
imp 374 10320
all 10321
imp 10322 95
imp 1276 10323
imp 10324 95
imp 10325 95
imp 255 10326
imp 10327 95
imp 1676 388
all 10329
imp 10330 95
imp 374 10331
imp 10332 95
imp 10333 95
imp 1276 10334
imp 10335 95
imp 10328 10336
imp 10319 10337
all 10338
all 10339
spec 688 128 1397
spec 10340 20 10341
spec 10302 8 10342
spec 10264 0 10343
mp 675 10344 1397
mp 530 10345 1397
mp 683 10240 10346
intro 10347
mp 10239 1397 10348
intro 10349
gen 10350
mp 10163 10228 10351
intro 10352
dne 10353
mp 10161 1397 10354
intro 10355
gen 10356
mp 10156 10158 10357
intro 10358
dne 10359
mp 696 1397 10360
intro 10361
subst 10131 1 8 4921 10135
mp 10117 10118 10363
intro 10364
mp 696 1397 10365
intro 10366
mp 1017 10362 10367
intro 10368
dne 10369
intro 10370
gen 10371
gen 10372
intro 10373
gen 10374
mp 10105 10142 10375
mp 700 10096 10376
intro 10377
imp 513 10254
all 10379
imp 10380 95
imp 513 10381
imp 10382 95
imp 10383 95
imp 378 10384
imp 10385 95
imp 10386 10236
imp 735 379
all 10388
imp 10389 95
imp 255 10390
imp 10391 95
imp 10392 95
imp 513 10393
imp 10394 95
imp 374 10254
all 10396
imp 10397 95
imp 513 10398
imp 10399 95
imp 10400 95
imp 255 10401
imp 10402 95
imp 10395 10403
all 10404
spec 399 20 1397
spec 10405 128 10406
spec 10387 0 10407
+ 143 442
= 451 10409
imp 10410 95
all 10411
imp 10412 95
imp 10413 95
all 10414
imp 10415 95
+ 143 1808
+ 439 956
= 10417 10418
imp 10419 95
all 10420
imp 10421 95
imp 10422 95
all 10423
imp 10424 95
imp 10262 10386
imp 10425 10426
+ 439 1074
+ 128 1786
= 10428 10429
imp 10430 95
all 10431
imp 10432 95
imp 10433 95
all 10434
imp 10435 95
imp 513 10283
all 10437
imp 10438 95
imp 735 10439
imp 10440 95
imp 10441 95
imp 378 10442
imp 10443 95
imp 10444 10291
imp 10436 10445
all 10446
+ 143 1070
+ 128 6892
= 10448 10449
imp 10450 95
all 10451
imp 10452 95
imp 10453 95
all 10454
imp 10455 95
imp 378 10320
all 10457
imp 10458 95
imp 1276 10459
imp 10460 95
imp 10461 95
imp 374 10462
imp 10463 95
imp 10464 10328
imp 10456 10465
all 10466
all 10467
spec 535 128 1397
spec 10468 8 10469
spec 10447 20 10470
spec 10427 0 10471
imp 7993 316
+ 442 8
= 10474 143
imp 10475 95
all 10476
imp 10477 95
imp 10478 95
imp 609 10479
imp 10480 95
imp 1664 10481
imp 10482 95
imp 10473 10483
imp 10484 95
+ 20 1808
= 10486 10418
imp 10487 95
all 10488
imp 10489 95
imp 10490 95
all 10491
imp 10492 95
imp 10485 10493
imp 340 8017
= 351 439
imp 10496 95
all 10497
imp 10498 95
imp 10499 95
imp 350 10500
imp 10501 95
imp 346 10502
imp 10503 95
imp 10495 10504
imp 10505 95
+ 731 322
= 423 10507
imp 10508 95
all 10509
imp 10510 95
imp 10511 95
all 10512
imp 10513 95
imp 10506 10514
all 10515
spec 651 20 1397
spec 10516 128 10517
spec 10494 8 10518
mp 675 10519 1397
mp 10416 10472 10520
mp 530 10521 1397
mp 522 10408 10522
intro 10523
intro 10524
gen 10525
gen 10526
gen 10527
gen 10528
mp 689 10378 10529
intro 10530
imp 315 207
= 8155 143
imp 10533 95
imp 541 10534
imp 10535 95
imp 10536 95
all 10537
imp 10538 95
imp 321 10539
imp 10540 95
imp 10532 10541
imp 10542 95
imp 10543 95
all 10544
= 301 439
imp 10546 95
imp 300 10547
imp 10548 95
imp 10549 95
all 10550
imp 10551 95
imp 346 10552
imp 10553 95
imp 560 10554
imp 10555 95
imp 10556 95
all 10557
imp 10558 95
spec 568 20 1397
spec 10559 8 10560
+ 439 475
= 474 10562
imp 10563 95
all 10564
imp 10565 95
imp 10566 95
all 10567
imp 10568 95
spec 10567 0 1397
+ 8 76
+ 128 9267
= 10571 10572
spec 643 1 1397
= 423 0
+ 164 20
= 10576 0
* 128 1
+ 143 10578
= 0 10579
= 10579 0
= 10579 144
refl 10572
law 10583
subst 10582 9267 1 9269 10584
subst 10581 3828 128 3830 10585
subst 10580 10572 128 10586 10584
= 8 128
imp 315 10588
+ 322 20
= 10590 143
imp 10591 95
all 10592
imp 10593 95
imp 10594 95
imp 4637 10595
imp 10596 95
imp 321 10597
imp 10598 95
imp 10589 10599
imp 10600 95
imp 653 340
= 163 439
imp 10603 95
imp 609 10604
imp 10605 95
imp 10606 95
all 10607
imp 10608 95
imp 659 10609
imp 10610 95
imp 10602 10611
imp 10612 95
imp 653 8017
+ 475 8
= 10615 439
imp 10616 95
all 10617
imp 10618 95
imp 10619 95
imp 541 10620
imp 10621 95
imp 659 10622
imp 10623 95
imp 10614 10624
imp 10625 95
imp 10626 10533
imp 10613 10627
imp 7993 340
= 10 731
imp 10630 95
all 10631
imp 10632 95
= 9359 731
imp 10634 95
imp 10633 10635
imp 10636 95
imp 10637 95
all 10638
imp 10639 95
imp 1664 10640
imp 10641 95
imp 10629 10642
imp 10643 95
= 0 439
imp 7993 10645
= 10474 731
imp 10647 95
all 10648
imp 10649 95
imp 10650 95
imp 609 10651
imp 10652 95
imp 1664 10653
imp 10654 95
imp 10646 10655
imp 10656 95
imp 10657 611
imp 10644 10658
all 10659
= 543 1048
imp 10661 95
imp 541 10662
imp 10663 95
imp 10664 95
all 10665
imp 10666 95
imp 321 10667
imp 10668 95
imp 537 10669
imp 10670 95
imp 315 7813
= 323 1048
imp 10673 95
all 10674
imp 10675 95
imp 10676 95
imp 300 10677
imp 10678 95
imp 321 10679
imp 10680 95
imp 10672 10681
imp 10682 95
= 301 731
imp 10683 10684
imp 10671 10685
all 10686
all 10687
spec 639 128 1397
spec 10688 20 10689
spec 10660 0 10690
spec 10628 8 10691
mp 10543 10692 1397
mp 10601 10693 1397
subst 10577 128 10572 10587 10694
+ 5318 8
= 0 10576
= 10576 45
refl 351
law 10699
subst 10698 76 5318 9545 10700
subst 10697 351 10696 10701 10700
+ 8 5318
= 28 45
spec 18 8 1397
spec 10704 5318 10705
= 423 28
refl 10571
law 10708
subst 10707 76 5318 9545 10709
subst 10575 10703 10696 10706 10710
subst 10575 10696 351 10702 10711
subst 10575 351 10572 10695 10712
mp 10573 10574 10713
intro 10714
mp 645 10570 10715
intro 10716
mp 10569 1397 10717
intro 10718
gen 10719
mp 10545 10561 10720
intro 10721
dne 10722
intro 10723
gen 10724
gen 10725
gen 10726
mp 652 10531 10727
intro 10728
imp 653 315
+ 600 0
= 10731 439
imp 10732 95
imp 609 10733
imp 10734 95
imp 10735 95
all 10736
imp 10737 95
imp 659 10738
imp 10739 95
imp 10730 10740
imp 10741 95
imp 10626 547
imp 10742 10743
imp 659 10744
imp 10657 614
imp 10644 10746
imp 1664 10747
all 10748
imp 10684 95
imp 300 10750
imp 10751 95
imp 10683 10752
imp 10671 10753
imp 321 10754
all 10755
all 10756
spec 633 128 1397
spec 10757 20 10758
spec 10749 8 10759
spec 10745 0 10760
mp 321 10761 10217
mp 554 10762 1397
mp 334 10763 1397
mp 302 1397 1397
intro 10765
intro 10766
mp 304 10764 10767
intro 10768
dne 10769
mp 302 1397 10770
intro 10771
+ 542 8
= 10773 0
mp 317 1397 1397
intro 10775
intro 10776
mp 333 1397 10777
intro 10778
dne 10779
mp 315 10780 1397
= 10773 16
= 542 0
= 542 5318
subst 10784 20 1 1397 9451
subst 10783 1233 1 3500 10785
refl 301
law 10787
subst 10782 75 1 10786 10788
subst 10774 5 0 8508 10789
subst 10774 0 128 10781 10790
mp 302 1397 10791
intro 10792
mp 717 10772 10793
intro 10794
dne 10795
intro 10796
intro 10797
gen 10798
gen 10799
gen 10800
gen 10801
mp 640 10729 10802
intro 10803
mp 551 1397 1397
intro 10805
intro 10806
mp 553 1397 10807
intro 10808
dne 10809
mp 321 10810 1397
= 10773 143
imp 10812 95
imp 663 10813
imp 10814 95
= 664 439
imp 10816 95
all 10817
imp 10818 95
imp 10819 95
imp 663 10820
imp 10821 95
imp 599 10817
imp 10823 95
+ 981 0
= 10825 731
imp 10826 95
imp 10633 10827
imp 10828 95
imp 654 95
imp 3251 10830
= 185 439
imp 10832 95
all 10833
imp 10834 95
+ 600 8
= 10836 439
imp 10837 95
imp 10835 10838
imp 10839 95
= 595 731
imp 10841 95
all 10842
imp 10843 95
+ 981 20
= 10845 731
imp 10846 95
imp 10844 10847
imp 10848 95
+ 440 0
= 10850 731
imp 10851 95
imp 10633 10852
imp 10853 95
imp 3766 617
imp 10855 95
imp 10854 10856
imp 10849 10857
= 574 1048
imp 10859 95
all 10860
imp 10861 95
+ 1035 128
= 10863 1048
imp 10864 95
imp 10862 10865
imp 10866 95
= 10 1048
imp 10868 95
all 10869
imp 10870 95
+ 1808 0
= 10872 1048
imp 10873 95
imp 10871 10874
imp 10875 95
= 439 8
imp 3251 95
imp 10877 10878
imp 10879 95
imp 10876 10880
imp 10867 10881
all 10882
= 595 1067
imp 10884 95
all 10885
imp 10886 95
+ 1256 20
= 10888 1067
imp 10889 95
imp 10887 10890
imp 10891 95
= 10 1067
imp 10893 95
all 10894
imp 10895 95
+ 1074 0
= 10897 1067
imp 10898 95
imp 10896 10899
imp 10900 95
= 731 8
imp 10902 617
imp 10903 95
imp 10901 10904
imp 10892 10905
all 10906
all 10907
= 595 1084
imp 10909 95
all 10910
imp 10911 95
* 1067 128
+ 10913 20
= 10914 1084
imp 10915 95
imp 10912 10916
imp 10917 95
= 10 1084
imp 10919 95
all 10920
imp 10921 95
+ 1070 0
= 10923 1084
imp 10924 95
imp 10922 10925
imp 10926 95
imp 10927 619
imp 10918 10928
all 10929
all 10930
all 10931
= 601 1106
imp 10933 95
imp 599 10934
imp 10935 95
= 610 1106
imp 10937 95
imp 609 10938
imp 10939 95
imp 10940 619
imp 10936 10941
all 10942
all 10943
all 10944
all 10945
spec 626 439 1397
spec 10946 143 10947
spec 10932 128 10948
spec 10908 8 10949
spec 10883 0 10950
spec 10858 20 10951
mp 10840 10952 1397
mp 10824 10953 1397
mp 654 1397 1397
intro 10955
intro 10956
mp 10831 10954 10957
intro 10958
dne 10959
subst 10829 8 20 10960 1397
intro 10961
mp 599 1397 1397
mp 10816 10963 1397
intro 10964
mp 10824 10962 10965
mp 605 1397 10966
intro 10967
gen 10968
mp 10818 1397 10969
intro 10970
dne 10971
intro 10972
mp 10819 1397 1397
intro 10974
intro 10975
mp 10821 1397 10976
intro 10977
dne 10978
mp 10819 10973 10979
intro 10980
mp 663 1397 1397
intro 10982
intro 10983
mp 10821 1397 10984
intro 10985
dne 10986
mp 663 10981 10987
intro 10988
imp 653 10265
imp 659 10822
imp 10991 95
imp 10990 10992
mp 10991 1397 1397
intro 10994
intro 10995
mp 10993 1397 10996
intro 10997
dne 10998
mp 659 10999 1397
mp 10822 10989 11000
intro 11001
mp 544 1397 1397
intro 11003
intro 11004
mp 546 1397 11005
intro 11006
dne 11007
mp 544 11002 11008
intro 11009
mp 541 1397 1397
intro 11011
intro 11012
mp 546 1397 11013
intro 11014
dne 11015
mp 541 11010 11016
intro 11017
mp 547 11018 1397
mp 10815 1397 11019
intro 11020
gen 11021
mp 549 10811 11022
intro 11023
dne 11024
intro 11025
intro 11026
intro 11027
gen 11028
gen 11029
gen 11030
gen 11031
mp 634 10804 11032
intro 11033
= 439 209
imp 11035 95
all 11036
spec 271 143 1397
= 266 573
imp 11039 95
all 11040
imp 11041 95
= 574 8
imp 11043 95
all 11044
imp 11045 95
imp 11046 270
imp 11042 11047
spec 5926 184 5927
spec 11048 143 11049
imp 118 276
spec 191 1 1397
spec 11051 20 11052
mp 10210 11053 10212
mp 5921 11050 11054
intro 10963
intro 11056
mp 604 1397 11057
intro 11058
dne 11059
mp 599 11055 11060
mp 1664 11038 11061
= 143 20
imp 615 95
imp 11063 11064
imp 11065 95
= 574 9
imp 11067 95
all 11068
imp 11069 95
* 209 143
+ 11071 128
= 11072 731
imp 11073 95
imp 11070 11074
imp 11075 95
* 209 20
+ 11077 8
= 11078 731
imp 11079 95
imp 189 11080
imp 11081 95
= 129 439
imp 11083 95
all 11084
imp 11085 95
= 4833 8
imp 11087 95
all 11088
imp 11089 95
= 11 731
imp 11091 95
all 11092
imp 11093 95
imp 11094 3761
imp 11090 11095
spec 230 143 1397
spec 11096 20 11097
= 595 184
imp 11099 95
all 11100
imp 11101 95
* 9 128
+ 11103 20
= 11104 1048
+ 64 143
= 11106 1048
imp 11107 10167
imp 11105 11108
imp 11102 11109
= 574 278
imp 11111 95
all 11112
imp 11113 95
* 184 8
+ 11115 128
= 11116 1067
* 184 0
+ 11118 439
= 11119 1067
imp 11120 220
imp 11117 11121
imp 11114 11122
all 11123
= 4850 573
imp 11125 95
all 11126
imp 11127 95
+ 8606 143
= 11129 1084
+ 283 20
= 11131 1084
imp 11132 220
imp 11130 11133
imp 11128 11134
all 11135
all 11136
= 581 1106
= 584 1106
imp 11139 220
imp 11138 11140
imp 579 11141
all 11142
all 11143
all 11144
= 581 1117
= 584 1117
imp 11147 220
imp 11146 11148
imp 579 11149
all 11150
all 11151
all 11152
all 11153
spec 593 731 1397
spec 11154 0 11155
spec 11145 8 11156
spec 11137 128 11157
spec 11124 20 11158
spec 11110 143 11159
mp 189 11160 1397
mp 11079 11161 1397
mp 11073 11162 1397
mp 9358 11098 11163
= 4850 184
imp 11165 95
all 11166
imp 11167 95
* 9 439
+ 11169 143
= 11170 1048
+ 64 20
= 11172 1048
imp 11173 11094
imp 11171 11174
imp 11168 11175
= 4866 278
imp 11177 95
all 11178
imp 11179 95
+ 11115 439
= 11181 1067
+ 11118 128
= 11183 1067
imp 11184 220
imp 11182 11185
imp 11180 11186
all 11187
= 8877 573
imp 11189 95
all 11190
imp 11191 95
+ 8606 731
= 11193 1084
imp 11194 11133
imp 11192 11195
all 11196
all 11197
spec 11145 128 11156
spec 11198 8 11199
spec 11188 143 11200
spec 11176 20 11201
mp 11070 11202 1397
mp 11073 11203 1397
mp 11079 11204 1397
mp 11086 11164 11205
mp 11063 1397 11206
+ 11071 8
= 11072 11208
= 7138 45
imp 11210 11063
= 7074 16
imp 11212 10877
all 11213
spec 49 128 1397
spec 11214 8 11215
spec 11211 11071 11216
= 11170 0
= 1048 0
= 11104 11172
refl 143
law 11221
subst 10645 143 20 11206 11222
refl 11078
law 11224
subst 11220 20 143 11223 11225
= 0 11104
subst 11227 11078 731 1397 11225
subst 11219 11078 11208 11226 11228
subst 11218 731 11208 11229 1397
mp 11209 11217 11230
mp 615 11207 11231
intro 11232
intro 11233
mp 11079 1397 1397
intro 11235
intro 11236
mp 11081 1397 11237
intro 11238
dne 11239
mp 11079 11234 11240
intro 11241
mp 189 1397 1397
intro 11243
intro 11244
mp 11081 1397 11245
intro 11246
dne 11247
mp 189 11242 11248
intro 11249
+ 1435 20
= 11251 1048
imp 11252 95
imp 5904 11253
imp 11254 95
subst 11255 439 209 1397 1397
mp 11082 11250 11256
intro 11257
mp 11073 1397 1397
intro 11259
intro 11260
mp 11075 1397 11261
intro 11262
dne 11263
mp 11073 11258 11264
intro 11265
mp 11070 1397 1397
intro 11267
intro 11268
mp 11075 1397 11269
intro 11270
dne 11271
mp 11070 11266 11272
intro 11273
= 4850 8
imp 11275 95
all 11276
imp 11277 95
+ 2346 143
= 11279 1048
imp 11280 95
imp 11278 11281
imp 11282 95
subst 11283 439 209 1397 1397
mp 11076 11274 11284
mp 11066 1397 11285
intro 11286
gen 11287
mp 11037 11062 11288
intro 11289
dne 11290
intro 11291
intro 11292
gen 11293
gen 11294
gen 11295
gen 11296
gen 11297
gen 11298
mp 627 11034 11299
intro 11300
* 575 20
+ 11302 143
s 11303
+ 11304 0
= 11305 11303
imp 11306 95
all 11307
imp 11308 95
spec 197 581 1397
* 575 8
+ 11311 128
+ 11312 0
= 11313 11303
imp 11314 95
all 11315
imp 11316 95
= 11305 11312
imp 11318 95
all 11319
imp 11320 95
* 4865 128
+ 11322 439
s 11323
+ 11324 0
+ 8867 143
= 11325 11326
imp 11327 95
all 11328
imp 11329 95
+ 11326 0
= 11331 8
imp 11332 95
all 11333
imp 11334 95
= 11325 8
imp 11336 95
all 11337
imp 11338 95
imp 11335 11339
imp 11330 11340
* 8876 143
+ 11342 731
s 11343
+ 11344 0
= 11345 20
imp 11346 95
all 11347
imp 11348 95
= 11345 8
imp 11350 95
all 11351
imp 11352 95
imp 124 11353
imp 11349 11354
all 11355
s 581
spec 141 11357 1397
spec 11356 584 11358
spec 11341 581 11359
+ 11302 575
+ 11361 0
= 11362 11312
imp 11363 95
all 11364
imp 11365 95
= 11305 11361
imp 11367 95
all 11368
imp 11369 95
+ 11322 4865
= 11325 11371
imp 11372 95
all 11373
imp 11374 95
+ 11371 0
= 11376 8
imp 11377 95
all 11378
imp 11379 95
imp 11380 11339
imp 11375 11381
+ 580 573
spec 11356 11383 11358
spec 11382 584 11384
+ 11302 573
+ 11386 0
= 11387 11361
imp 11388 95
all 11389
imp 11390 95
= 11305 11386
imp 11392 95
all 11393
imp 11394 95
+ 11322 575
= 11325 11396
imp 11397 95
all 11398
imp 11399 95
+ 11396 0
= 11401 8
imp 11402 95
all 11403
imp 11404 95
imp 11405 11339
imp 11400 11406
+ 580 278
spec 11356 11408 11358
spec 11407 11383 11409
= 11357 11408
= 11304 0
imp 11412 11339
spec 126 11357 1397
spec 11413 11408 11414
= 0 11386
addS 580 128
law 11417
refl 11408
law 11419
subst 11416 11408 11357 11418 11420
mp 11411 11415 11421
mp 11395 11410 11422
+ 11302 0
= 11424 11302
imp 11425 95
all 11426
imp 11427 95
+ 11322 0
= 11429 11322
imp 11430 95
all 11431
imp 11432 95
+ 11322 8
= 11401 11434
imp 11435 95
all 11436
imp 11437 95
imp 11278 11438
imp 11433 11439
+ 11342 0
= 11441 11342
imp 11442 95
all 11443
imp 11444 95
+ 11342 20
+ 11446 0
+ 11342 8
= 11447 11448
imp 11449 95
all 11450
imp 11451 95
imp 124 11452
imp 11445 11453
all 11454
s 1067
* 11456 439
+ 11457 0
= 11458 128
imp 11459 95
all 11460
imp 11461 95
+ 11457 20
+ 11463 0
= 11464 151
imp 11465 95
all 11466
imp 11467 95
imp 124 11468
imp 11462 11469
all 11470
all 11471
spec 160 580 1397
spec 11472 580 11473
spec 11455 278 11474
spec 11440 573 11475
spec 113 580 1397
mp 11428 11476 11477
mp 579 11478 1397
mp 11391 11423 11479
mp 11370 11385 11480
+ 11311 0
= 11482 11312
imp 11483 95
all 11484
imp 11485 95
= 11362 11311
imp 11487 95
all 11488
imp 11489 95
= 11376 8867
imp 11491 95
all 11492
imp 11493 95
= 8868 8
imp 11495 95
all 11496
imp 11497 95
imp 11498 11380
imp 11494 11499
+ 11342 8876
+ 11501 0
= 11502 20
imp 11503 95
all 11504
imp 11505 95
= 11502 8
imp 11507 95
all 11508
imp 11509 95
imp 124 11510
imp 11506 11511
all 11512
spec 141 11383 1397
spec 11513 583 11514
spec 11500 584 11515
* 575 184
+ 11517 0
= 11518 11311
imp 11519 95
all 11520
imp 11521 95
= 11362 11517
imp 11523 95
all 11524
imp 11525 95
* 4865 278
= 11376 11527
imp 11528 95
all 11529
imp 11530 95
+ 11527 0
= 11532 8
imp 11533 95
all 11534
imp 11535 95
imp 11536 11380
imp 11531 11537
* 573 9
spec 11513 11539 11514
spec 11538 583 11540
= 11383 11539
= 11361 0
imp 11543 11380
spec 126 11383 1397
spec 11544 11539 11545
= 0 11517
mulS 573 8
law 11548
refl 11539
law 11550
subst 11547 11539 11383 11549 11551
mp 11542 11546 11552
mp 11526 11541 11553
= 4850 575
imp 11555 95
all 11556
imp 11557 95
= 4866 4865
imp 11559 95
all 11560
imp 11561 95
* 4865 8
= 11532 11563
imp 11564 95
all 11565
imp 11566 95
imp 5904 11567
imp 11562 11568
= 8877 8876
imp 11570 95
all 11571
imp 11572 95
* 8876 8
= 8883 11574
imp 11575 95
all 11576
imp 11577 95
imp 124 11578
imp 11573 11579
all 11580
+ 11456 0
= 11582 128
imp 11583 95
all 11584
imp 11585 95
* 11456 20
+ 11587 0
= 11588 164
imp 11589 95
all 11590
imp 11591 95
imp 124 11592
imp 11586 11593
all 11594
all 11595
spec 173 573 1397
spec 11596 573 11597
spec 11581 9 11598
spec 11569 0 11599
spec 113 573 1397
mp 11558 11600 11601
mp 202 11602 1397
mp 11522 11554 11603
mp 11490 11516 11604
= 584 584
spec 11484 20 1397
refl 584
law 11608
mp 11606 11607 11609
intro 11610
mp 11486 11605 11611
mp 11366 11481 11612
mp 11321 11360 11613
= 584 581
= 11312 0
imp 11616 11335
spec 126 584 1397
spec 11617 581 11618
= 0 11303
refl 581
law 11621
subst 11620 581 439 1397 11622
subst 11616 439 581 11623 1397
mp 11615 11619 11624
mp 11317 11614 11625
mp 11309 11310 11626
intro 11627
mp 202 11628 8322
intro 11629
dne 11630
intro 11631
intro 11632
intro 11633
gen 11634
gen 11635
gen 11636
gen 11637
gen 11638
gen 11639
mp 594 11301 11640
intro 11641
imp 9169 95
spec 226 0 1397
spec 225 8 11644
imp 4893 4947
spec 222 8 1397
spec 11646 0 11647
mp 216 11648 1397
mp 220 11645 11649
spec 9324 0 9325
subst 9169 0 8 1397 9181
mp 120 11651 11652
mp 124 1397 11653
intro 11654
mp 11643 11650 11655
intro 11656
gen 11657
gen 11658
mp 572 11642 11659
intro 11660
= 301 143
imp 11662 95
imp 300 11663
imp 11664 95
imp 11665 95
all 11666
imp 11667 95
imp 11668 95
all 11669
imp 11670 95
imp 270 11671
spec 313 8 1397
spec 11672 0 11673
mp 270 11674 7965
imp 10545 95
imp 653 207
imp 614 95
all 11678
imp 11679 95
imp 659 11680
imp 11681 95
imp 11677 11682
imp 11683 95
imp 11684 95
all 11685
imp 11686 95
spec 11685 8 1397
imp 547 10742
imp 614 10644
all 11690
imp 10752 10671
all 11692
all 11693
spec 558 128 1397
spec 11694 20 11695
spec 11691 8 11696
spec 11689 0 11697
mp 305 11698 1397
mp 554 11688 11699
intro 11700
mp 11687 1397 11701
intro 11702
gen 11703
mp 307 1397 11704
intro 11705
dne 11706
mp 11676 1397 11707
intro 11708
gen 11709
mp 310 11675 11710
intro 11711
dne 11712
mp 567 1397 11713
intro 11714
imp 207 4556
+ 4917 0
= 11717 20
imp 11718 95
imp 350 11719
imp 11720 95
imp 11721 95
all 11722
imp 11723 95
imp 270 11724
imp 11725 95
imp 11716 11726
imp 11727 95
spec 565 1 1397
intro 4562
mp 11716 1397 11730
spec 7936 0 7937
mp 270 11732 1397
mp 4047 11733 9190
intro 11734
dne 11735
intro 11736
mp 11725 11731 11737
intro 11738
mp 11728 11729 11739
intro 11740
mp 567 1397 11741
intro 11742
mp 208 11715 11743
intro 11744
dne 11745
gen 11746
gen 11747
mp 569 11661 11748
intro 11749
spec 7936 20 7937
imp 202 270
imp 5917 11752
spec 5926 209 5927
spec 11753 20 11754
spec 11051 0 11052
mp 118 11756 7960
mp 276 11755 11757
mp 304 1397 10221
intro 11759
dne 11760
mp 300 11758 11761
mp 321 11751 11762
mp 10205 11763 7913
intro 11764
dne 11765
intro 11766
mp 537 1397 11767
spec 548 0 1397
mp 305 11769 1397
intro 11770
intro 11771
mp 551 11768 11772
intro 11773
intro 11774
gen 11775
gen 11776
gen 11777
gen 11778
mp 559 11750 11779
intro 11780
+ 128 75
+ 1 76
= 11782 11783
imp 11784 95
all 11785
imp 11786 95
imp 11787 95
all 11788
imp 11789 95
spec 437 0 1397
spec 436 8 11791
+ 143 75
= 11793 11783
imp 11794 95
all 11795
imp 11796 95
imp 11797 95
all 11798
imp 11799 95
+ 143 76
= 11782 11801
imp 11802 95
all 11803
imp 11804 95
imp 11805 95
all 11806
imp 11807 95
+ 143 164
+ 439 322
= 11809 11810
imp 11811 95
all 11812
imp 11813 95
imp 11814 95
all 11815
imp 11816 95
+ 439 164
+ 20 322
= 11818 11819
imp 11820 95
all 11821
imp 11822 95
imp 11823 95
all 11824
imp 11825 95
= 11809 11819
imp 11827 95
all 11828
imp 11829 95
imp 11830 95
all 11831
imp 11832 95
imp 11826 11833
imp 11817 11834
+ 439 473
= 11836 485
imp 11837 95
all 11838
imp 11839 95
imp 11840 95
all 11841
imp 11842 95
= 11836 476
imp 11844 95
all 11845
imp 11846 95
imp 11847 95
all 11848
imp 11849 95
imp 483 11850
imp 11843 11851
all 11852
spec 471 0 1397
spec 470 8 11854
spec 11853 20 11855
spec 11835 1 11856
+ 128 76
= 11793 11858
imp 11859 95
all 11860
imp 11861 95
imp 11862 95
all 11863
imp 11864 95
= 423 11810
imp 11866 95
all 11867
imp 11868 95
imp 11869 95
all 11870
imp 11871 95
imp 11826 11872
spec 495 0 1397
spec 494 20 11874
spec 11873 8 11875
+ 439 1808
+ 20 956
= 11877 11878
imp 11879 95
all 11880
imp 11881 95
imp 11882 95
all 11883
imp 11884 95
imp 11885 11826
imp 1507 11886
= 322 731
imp 11888 95
all 11889
imp 11890 95
+ 128 1074
+ 20 1786
= 11892 11893
imp 11894 95
all 11895
imp 11896 95
imp 11897 95
all 11898
imp 11899 95
imp 11900 483
imp 11891 11901
all 11902
spec 505 0 1397
spec 504 128 11904
spec 11903 20 11905
spec 11887 8 11906
mp 519 1397 1397
intro 11908
intro 11909
mp 521 1397 11910
intro 11911
dne 11912
mp 518 11913 1524
intro 11914
dne 11915
mp 378 11907 11916
mp 450 11917 1397
mp 11865 11876 11918
mp 11808 11857 11919
spec 508 0 1397
spec 507 20 11921
mp 521 1397 7806
intro 11923
dne 11924
mp 374 11922 11925
mp 11800 11920 11926
mp 11790 11792 11927
mp 255 1397 11928
mp 378 1397 11916
imp 513 1531
all 11931
imp 11932 95
imp 1507 11933
imp 11934 95
imp 11935 95
imp 880 11936
mp 11935 1397 1397
intro 11938
intro 11939
mp 11937 1397 11940
intro 11941
dne 11942
mp 11932 1397 1397
intro 11944
intro 11945
mp 11934 11943 11946
intro 11947
dne 11948
spec 11931 0 11949
+ 439 75
= 11951 11783
imp 11952 95
all 11953
imp 11954 95
imp 11955 95
all 11956
imp 11957 95
spec 436 128 11791
= 11951 11801
imp 11960 95
all 11961
imp 11962 95
imp 11963 95
all 11964
imp 11965 95
+ 731 164
= 11967 11810
imp 11968 95
all 11969
imp 11970 95
imp 11971 95
all 11972
imp 11973 95
= 11967 11819
imp 11975 95
all 11976
imp 11977 95
imp 11978 95
all 11979
imp 11980 95
imp 11826 11981
imp 11974 11982
+ 1048 473
= 11984 485
imp 11985 95
all 11986
imp 11987 95
imp 11988 95
all 11989
imp 11990 95
= 11984 476
imp 11992 95
all 11993
imp 11994 95
imp 11995 95
all 11996
imp 11997 95
imp 483 11998
imp 11991 11999
all 12000
spec 470 128 11854
spec 12001 20 12002
spec 11983 1 12003
+ 439 76
= 11793 12005
imp 12006 95
all 12007
imp 12008 95
imp 12009 95
all 12010
imp 12011 95
spec 11873 128 11875
= 76 731
imp 12014 95
all 12015
imp 12016 95
= 10428 11893
imp 12018 95
all 12019
imp 12020 95
imp 12021 95
all 12022
imp 12023 95
imp 12024 11826
imp 12017 12025
+ 128 1070
+ 20 6892
= 12027 12028
imp 12029 95
all 12030
imp 12031 95
imp 12032 95
all 12033
imp 12034 95
imp 12035 483
imp 8965 12036
all 12037
spec 504 143 11904
spec 12038 20 12039
spec 12026 128 12040
mp 513 12041 1397
+ 143 956
= 11877 12043
imp 12044 95
all 12045
imp 12046 95
imp 12047 95
all 12048
imp 12049 95
+ 731 1074
= 12051 11893
imp 12052 95
all 12053
imp 12054 95
imp 12055 95
all 12056
imp 12057 95
+ 20 1074
+ 731 1786
= 12059 12060
imp 12061 95
all 12062
imp 12063 95
imp 12064 95
all 12065
imp 12066 95
imp 12058 12067
+ 20 1070
= 12069 10449
imp 12070 95
all 12071
imp 12072 95
imp 12073 95
all 12074
imp 12075 95
imp 12035 12076
all 12077
spec 495 143 1397
spec 12078 128 12079
spec 12068 20 12080
mp 12050 12081 1397
mp 10425 12042 12082
mp 12012 12013 12083
mp 11966 12004 12084
mp 374 11922 1397
mp 11800 12085 12086
mp 11958 11959 12087
mp 378 11950 12088
mp 513 12089 1397
intro 12090
intro 12091
gen 12092
mp 524 11930 12093
intro 12094
mp 527 11929 12095
intro 12096
intro 12097
intro 12098
gen 12099
gen 12100
gen 12101
gen 12102
mp 536 11781 12103
intro 12104
+ 1 475
= 474 12106
imp 12107 95
all 12108
imp 12109 95
imp 12110 95
all 12111
imp 12112 95
+ 20 10578
= 12114 424
imp 12115 95
all 12116
imp 12117 95
spec 12111 1 1397
+ 8 9267
= 12120 11783
spec 12116 0 1397
= 12114 0
+ 1 164
= 0 12124
= 12124 0
+ 1 5318
spec 6 5318 1397
= 12124 5
refl 11783
law 12130
subst 12129 76 5318 9545 12131
subst 12126 12127 5318 12128 12132
subst 12125 11783 5318 12133 12131
subst 9260 5318 11783 12134 9545
subst 616 76 11783 12135 9276
= 12114 28
refl 12120
law 12138
subst 12137 9267 1 9269 12139
subst 12123 3784 8 3786 12140
subst 12123 8 11783 12136 12141
mp 12121 12122 12142
intro 12143
mp 12118 12119 12144
intro 12145
mp 12113 1397 12146
intro 12147
gen 12148
mp 434 1397 12149
intro 12150
dne 12151
intro 12152
gen 12153
gen 12154
mp 509 12105 12155
intro 12156
+ 128 956
= 10417 12158
imp 12159 95
all 12160
imp 12161 95
imp 12162 95
all 12163
imp 12164 95
+ 143 1786
= 10428 12166
imp 12167 95
all 12168
imp 12169 95
imp 12170 95
all 12171
imp 12172 95
+ 731 1070
+ 439 6892
= 12174 12175
imp 12176 95
all 12177
imp 12178 95
imp 12179 95
all 12180
imp 12181 95
* 1048 542
+ 439 12183
= 12184 12166
imp 12185 95
all 12186
imp 12187 95
spec 12180 75 1397
* 731 75
+ 143 12190
* 731 76
+ 128 12192
= 12191 12193
spec 12186 76 1397
= 12184 0
* 1071 8
+ 143 12197
* 1640 20
+ 439 12199
= 12200 0
+ 439 1071
= 12202 0
= 10417 0
+ 128 8003
* 1640 8
+ 143 12206
= 12207 0
* 0 2587
+ 12209 128
* 1048 164
+ 143 12211
= 0 12212
= 12212 0
+ 128 12209
spec 8820 12209 8821
= 12212 144
= 12211 0
* 731 5318
* 1048 901
= 12220 0
* 0 1071
* 8 1640
= 12223 65
refl 12222
law 12225
subst 12224 1071 2587 6432 12226
* 6438 20
* 6888 0
* 8 1786
= 12229 12230
spec 91 731 8190
spec 12231 20 12232
* 956 20
* 1074 128
= 12235 1435
refl 12234
law 12237
subst 12236 956 6438 8394 12238
= 0 12235
spec 6784 0 6785
spec 6727 20 12241
subst 12240 12234 12219 12242 12238
subst 12221 12234 12228 12239 12243
subst 12221 12228 12222 12233 12244
subst 12221 12222 12209 12227 12245
= 12211 1786
refl 12192
law 12248
subst 12247 76 5318 9545 12249
subst 12218 12219 12209 12246 12250
refl 12193
law 12252
subst 12217 12192 12209 12251 12253
subst 12214 12215 12210 12216 12254
subst 12213 12193 12210 12255 12253
= 12207 144
= 12206 0
* 2587 0
= 4776 0
* 20 6438
* 128 6888
= 12262 0
* 5318 731
spec 9985 731 9986
* 76 731
* 164 1048
= 12267 6429
refl 12266
law 12269
subst 12268 76 5318 9545 12270
= 0 12267
spec 1426 731 9994
subst 12272 12266 12261 12273 12270
subst 12263 12266 12264 12271 12274
subst 12263 12264 12209 12265 12275
* 20 956
* 128 1074
= 12278 322
refl 12277
law 12280
subst 12279 956 6438 8394 12281
spec 6768 0 6769
subst 12260 12277 12261 12282 12283
subst 12260 12261 12209 12276 12284
= 12206 70
refl 8003
law 12287
subst 12286 1071 2587 6432 12288
subst 12258 12259 12209 12285 12289
refl 12205
law 12291
subst 12257 8003 12209 12290 12292
subst 12208 12215 12210 12216 12293
subst 12208 12210 12193 12256 12294
+ 143 70
= 10417 12296
= 0 1640
refl 1071
law 12299
subst 12298 1071 439 1397 12300
refl 443
law 12302
subst 12297 439 1071 12301 12303
subst 12204 12205 12193 12295 12304
subst 12203 443 12193 12305 1397
+ 439 5318
= 12200 12307
refl 12198
law 12309
subst 12308 1071 439 1397 12310
subst 12201 441 12193 12306 12311
* 8 2587
+ 12313 143
= 0 12200
+ 143 12313
spec 8375 12313 8376
= 12200 4768
= 12199 0
* 2587 8
* 2607 20
= 12321 0
* 20 8183
* 128 8363
= 12324 0
* 894 731
spec 1423 731 1429
* 75 731
* 542 1048
= 12329 6429
refl 12328
law 12331
subst 12330 75 894 1438 12332
= 0 12329
spec 1444 731 1449
subst 12334 12328 12323 12335 12332
subst 12325 12328 12326 12333 12336
subst 12325 12326 12313 12327 12337
* 20 1808
* 128 1591
= 12340 322
spec 6430 8 6431
refl 12339
law 12343
subst 12341 1808 8183 12342 12344
spec 6768 8 6769
subst 12322 12339 12323 12345 12346
subst 12322 12323 12313 12338 12347
= 12199 5318
refl 12197
law 12350
subst 12349 1071 2587 6432 12351
subst 12319 12320 12313 12348 12352
subst 12318 12197 12313 12353 12310
subst 12201 12316 12314 12317 12354
subst 12315 12198 12314 12355 12310
= 12184 4768
= 12183 0
* 731 894
* 1048 755
= 12360 0
* 8 1071
* 20 1640
= 12363 76
refl 12362
law 12365
subst 12364 1071 2587 6432 12366
* 8183 20
* 8363 0
* 20 1786
= 12369 12370
spec 1427 731 1428
spec 12371 20 12372
* 1808 20
* 1591 128
= 12375 1435
refl 12374
law 12377
subst 12376 1808 8183 12342 12378
= 0 12375
* 1591 0
* 1048 76
= 12381 12382
spec 6784 8 6785
spec 12383 20 12384
subst 12380 12374 12359 12385 12378
subst 12361 12374 12368 12379 12386
subst 12361 12368 12362 12373 12387
subst 12361 12362 12313 12367 12388
= 12183 1786
refl 12190
law 12391
subst 12390 75 894 1438 12392
subst 12358 12359 12313 12389 12393
refl 12191
law 12395
subst 12357 12190 12313 12394 12396
subst 12196 12316 12314 12317 12397
subst 12196 12314 12198 12356 12398
subst 12196 12198 12193 12312 12399
mp 12194 12195 12400
intro 12401
mp 12188 12189 12402
intro 12403
mp 12182 1397 12404
intro 12405
gen 12406
mp 446 1397 12407
intro 12408
dne 12409
mp 12173 1397 12410
intro 12411
gen 12412
mp 449 1397 12413
intro 12414
dne 12415
mp 12165 1397 12416
intro 12417
gen 12418
mp 499 1397 12419
intro 12420
dne 12421
intro 12422
intro 12423
gen 12424
gen 12425
gen 12426
gen 12427
mp 506 12157 12428
intro 12429
spec 10423 0 1397
= 476 474
spec 10411 8 1397
+ 143 1075
= 0 12434
refl 474
law 12436
subst 12435 474 476 1397 12437
mp 12432 12433 12438
intro 12439
mp 10413 12431 12440
intro 12441
mp 10425 1397 12442
intro 12443
gen 12444
mp 479 1397 12445
intro 12446
dne 12447
mp 10416 1397 12448
intro 12449
gen 12450
mp 482 1397 12451
intro 12452
dne 12453
intro 12454
gen 12455
gen 12456
gen 12457
mp 496 12430 12458
intro 12459
= 11877 12158
imp 12461 95
all 12462
imp 12463 95
imp 12464 95
all 12465
imp 12466 95
= 12051 12166
imp 12468 95
all 12469
imp 12470 95
imp 12471 95
all 12472
imp 12473 95
+ 1048 1070
= 12475 12175
imp 12476 95
all 12477
imp 12478 95
imp 12479 95
all 12480
imp 12481 95
+ 1067 6912
+ 731 1112
= 12483 12484
imp 12485 95
all 12486
imp 12487 95
imp 12488 95
all 12489
imp 12490 95
* 1067 149
+ 1048 12492
= 12493 12175
imp 12494 95
all 12495
imp 12496 95
spec 12489 151 1397
* 1048 151
+ 731 12499
* 1048 28
+ 143 12501
= 12500 12502
spec 12495 28 1397
= 12493 0
+ 731 1640
+ 12506 1074
+ 1048 6521
+ 12508 1263
= 12509 0
+ 439 1591
+ 12511 1074
+ 731 10913
+ 12513 1263
= 12514 0
+ 10428 1591
+ 731 1263
+ 12517 10913
= 12518 0
+ 12166 1591
+ 439 1070
+ 12521 10913
= 12522 0
+ 8363 143
+ 6429 12524
* 1067 151
+ 439 12526
= 0 12527
= 12527 0
+ 6429 8363
+ 143 12530
* 128 1067
+ 6875 12532
+ 439 12533
= 12534 0
+ 143 8363
+ 6429 12536
+ 439 12532
+ 6875 12538
+ 6875 0
= 12539 12540
spec 8375 8363 8376
refl 12537
law 12543
subst 12541 12536 12524 12542 12544
+ 439 12540
+ 6875 4768
= 12546 12547
spec 8451 6429 8452
spec 12548 8363 12549
subst 12535 12537 12525 12545 12550
= 12527 4768
= 12526 0
* 1048 45
* 1067 2661
= 12555 0
+ 1786 1591
+ 1070 10913
= 12558 0
+ 6429 1591
+ 6875 10913
= 12561 12540
spec 6902 20 6903
refl 12560
law 12564
subst 12562 1591 8363 12563 12565
+ 0 10913
= 12558 12567
spec 6902 0 6903
refl 12557
law 12570
subst 12568 1786 6429 12569 12571
subst 12559 12560 12530 12566 12572
* 1067 11
+ 1070 6892
= 12574 12575
* 1084 11
+ 6912 1112
= 12577 12578
all 12579
spec 80 1048 1397
spec 12580 0 12581
spec 12576 20 12582
subst 12556 12557 12530 12573 12583
= 12526 6892
= 129 8551
spec 18 20 1397
spec 12586 0 12587
refl 12501
law 12589
subst 12585 28 45 12588 12590
subst 12553 12554 12530 12584 12591
refl 12502
law 12593
subst 12552 12501 12530 12592 12594
subst 12529 12531 12525 12551 12595
subst 12528 12502 12525 12596 12594
+ 6429 143
+ 12598 8363
+ 6875 439
+ 12600 12532
= 12601 0
+ 12600 0
= 12603 12547
+ 6878 8
+ 12605 0
+ 6878 11
= 12606 12607
all 12608
spec 26 6429 1397
spec 12609 143 12610
spec 12604 8363 12611
subst 12602 12537 12525 12545 12612
+ 12598 1591
+ 12600 10913
= 12615 12603
refl 12614
law 12617
subst 12616 1591 8363 12563 12618
= 12522 12567
= 12521 0
+ 143 6429
spec 8375 6429 8376
= 12521 4768
refl 12166
law 12625
subst 12624 1786 6429 12569 12626
subst 12621 12622 12598 12623 12627
refl 12520
law 12629
subst 12620 12166 12598 12628 12630
subst 12523 12614 12599 12619 12631
subst 12523 12599 12525 12613 12632
subst 12523 12525 12502 12597 12633
= 12518 12567
refl 12516
law 12636
subst 12635 10428 12166 1397 12637
subst 12519 12520 12502 12634 12638
+ 8363 439
+ 6888 12640
= 0 12518
+ 8418 8363
+ 6890 731
+ 12644 12532
= 12645 0
+ 439 8363
+ 6888 12647
+ 731 12532
+ 6890 12649
= 12650 7104
+ 0 731
= 4833 12652
spec 18 439 1397
spec 12653 8363 12654
refl 12648
law 12656
subst 12651 12647 12640 12655 12657
+ 12644 0
+ 6890 4833
= 12659 12660
spec 7070 439 7071
spec 12661 8363 12662
subst 12646 12648 12641 12658 12663
+ 8418 1591
+ 12644 10913
= 12666 12659
refl 12665
law 12668
subst 12667 1591 8363 12563 12669
= 12517 0
+ 439 6888
spec 12653 6888 12654
= 12517 4833
refl 10428
law 12675
subst 12674 1074 6888 6904 12676
subst 12671 12672 8418 12673 12677
subst 12635 10428 8418 12678 12637
subst 12519 12665 12643 12670 12679
subst 12519 12643 12641 12664 12680
subst 12642 12516 12641 12681 12637
+ 12640 6888
+ 12532 731
+ 12684 6890
= 12685 0
+ 8363 8418
+ 12532 7104
+ 12532 0
+ 6890 12689
= 12688 12690
* 143 1084
+ 12692 11
+ 12692 0
+ 8 12694
= 12693 12695
all 12696
spec 37 8363 1397
spec 12697 6888 12698
spec 12691 439 12699
+ 8363 12672
+ 731 6890
+ 12532 12702
= 12703 12689
refl 12701
law 12705
subst 12704 12672 8418 12673 12706
+ 12684 0
+ 12532 4833
= 12708 12709
+ 12692 8
+ 12711 0
= 12712 12693
all 12713
spec 26 8363 1397
spec 12714 439 12715
spec 12710 6888 12716
subst 12686 12701 12687 12707 12717
subst 12686 12687 12641 12700 12718
+ 12640 1074
+ 12684 1263
= 12721 12708
refl 12720
law 12723
subst 12722 1074 6888 6904 12724
= 12514 7088
= 12513 0
= 12513 4833
refl 12511
law 12729
subst 12728 1591 8363 12563 12730
subst 12727 12647 12640 12655 12731
refl 12512
law 12733
subst 12726 12511 12640 12732 12734
subst 12515 12720 12683 12725 12735
subst 12515 12683 12641 12719 12736
subst 12515 12641 12516 12682 12737
subst 12515 12516 12502 12639 12738
= 12509 7088
refl 12507
law 12741
subst 12740 12506 12511 1397 12742
subst 12510 12512 12502 12739 12743
+ 2607 731
+ 6888 12745
= 0 12509
+ 12745 6888
+ 4787 1048
+ 12749 6890
= 12750 0
+ 6888 731
+ 2607 12752
+ 4787 7104
+ 4787 0
+ 6890 12755
= 12754 12756
* 439 1084
+ 12758 11
+ 12758 0
+ 8 12760
= 12759 12761
all 12762
spec 37 2607 1397
spec 12763 6888 12764
spec 12757 731 12765
+ 731 6888
+ 2607 12767
+ 1048 6890
+ 4787 12769
= 12770 12755
spec 6460 6888 6461
refl 12768
law 12773
subst 12771 12767 12752 12772 12774
+ 12749 0
+ 4787 4838
= 12776 12777
+ 12758 8
+ 12779 0
= 12780 12759
all 12781
spec 26 2607 1397
spec 12782 731 12783
spec 12778 6888 12784
subst 12751 12768 12753 12775 12785
subst 12751 12753 12746 12766 12786
+ 12745 1074
+ 12749 1263
= 12789 12776
refl 12788
law 12791
subst 12790 1074 6888 6904 12792
= 12508 0
+ 731 2607
spec 6460 2607 6461
= 12508 4838
spec 6902 128 6903
refl 12506
law 12799
subst 12797 1640 2607 12798 12800
subst 12794 12795 12745 12796 12801
subst 12740 12506 12745 12802 12742
subst 12510 12788 12748 12793 12803
subst 12510 12748 12746 12787 12804
subst 12747 12507 12746 12805 12742
+ 6888 2607
+ 731 12807
+ 6890 4787
+ 1048 12809
= 12810 0
+ 6888 12795
+ 1048 4787
+ 6890 12813
= 12814 7104
refl 12812
law 12816
subst 12815 12795 12745 12796 12817
+ 1048 7104
+ 6890 4838
= 12819 12820
+ 1067 11
+ 1067 0
+ 8 12823
= 12822 12824
all 12825
spec 37 731 1397
spec 12826 6888 12827
spec 12821 2607 12828
subst 12811 12812 12746 12818 12829
= 12493 4838
= 12492 0
* 1048 2661
* 1067 2669
= 12834 0
+ 1074 1640
+ 1263 6521
= 12837 0
+ 6888 1640
+ 6890 6521
= 12840 7104
refl 12839
law 12842
subst 12841 1640 2607 12798 12843
+ 0 6521
= 12837 12845
refl 12836
law 12847
subst 12846 1074 6888 6904 12848
subst 12838 12839 12807 12844 12849
* 1067 28
+ 1263 6892
= 12851 12852
spec 12580 8 12581
spec 12853 128 12854
subst 12835 12836 12807 12850 12855
= 12492 6892
spec 8820 8 8821
refl 12499
law 12859
subst 12857 151 2661 12858 12860
subst 12832 12833 12807 12856 12861
refl 12500
law 12863
subst 12831 12499 12807 12862 12864
subst 12505 12808 12746 12830 12865
subst 12505 12746 12507 12806 12866
subst 12505 12507 12502 12744 12867
mp 12503 12504 12868
intro 12869
mp 12497 12498 12870
intro 12871
mp 12491 1397 12872
intro 12873
gen 12874
mp 12169 1397 12875
intro 12876
dne 12877
mp 12482 1397 12878
intro 12879
gen 12880
mp 12172 1397 12881
intro 12882
dne 12883
mp 12474 1397 12884
intro 12885
gen 12886
mp 446 1397 12887
intro 12888
dne 12889
mp 12467 1397 12890
intro 12891
gen 12892
mp 449 1397 12893
intro 12894
dne 12895
intro 12896
intro 12897
gen 12898
gen 12899
gen 12900
gen 12901
mp 472 12460 12902
intro 12903
+ 128 162
= 475 12905
imp 12906 95
all 12907
imp 12908 95
= 475 162
imp 12910 95
all 12911
imp 12912 95
= 442 4653
imp 12914 95
all 12915
imp 12916 95
= 442 143
imp 12918 95
all 12919
imp 12920 95
imp 12917 12921
imp 9394 12922
= 956 8
imp 12924 95
all 12925
imp 12926 95
= 956 21
imp 12928 95
all 12929
imp 12930 95
= 956 20
imp 12932 95
all 12933
imp 12934 95
imp 12931 12935
imp 12927 12936
all 12937
spec 421 128 1397
spec 12938 20 12939
spec 12923 164 12940
= 164 164
spec 12911 8 1397
mp 12942 12943 6377
intro 12944
mp 12913 12941 12945
= 322 423
spec 12907 0 1397
= 473 0
= 0 12905
refl 423
law 12951
subst 12950 423 424 1397 12952
+ 1 473
= 0 12954
= 12954 0
+ 1 1435
spec 6 1435 1397
= 12954 5
refl 424
law 12960
subst 12959 322 1435 9966 12961
subst 12956 12957 1435 12958 12962
subst 12955 424 1435 12963 12961
subst 12949 1435 424 12964 9966
subst 12949 424 423 12953 12965
mp 12947 12948 12966
intro 12967
mp 12909 12946 12968
mp 500 1397 12969
intro 12970
gen 12971
mp 427 1397 12972
intro 12973
dne 12974
mp 404 1397 12975
intro 12976
gen 12977
mp 430 1397 12978
intro 12979
dne 12980
intro 12981
gen 12982
gen 12983
mp 438 12904 12984
intro 12985
= 322 8545
imp 12987 95
all 12988
imp 12989 95
= 475 21
imp 12991 95
all 12992
imp 12993 95
imp 12994 9705
imp 10027 12995
= 442 21
imp 12997 95
all 12998
imp 12999 95
imp 13000 9394
imp 9711 13001
all 13002
spec 416 20 1397
spec 13003 0 13004
spec 12996 8 13005
mp 412 13006 1397
spec 10704 0 10705
subst 9705 11 16 13008 1397
mp 12990 13007 13009
intro 13010
intro 13011
gen 13012
gen 13013
gen 13014
mp 422 12986 13015
intro 13016
+ 954 0
= 13018 143
imp 13019 95
all 13020
imp 13021 95
spec 108 143 1397
subst 12927 1 20 7913 13023
intro 13024
= 129 1
imp 13026 95
all 13027
imp 13028 95
spec 250 20 1397
+ 8352 0
+ 1 143
= 13031 13032
imp 13033 95
all 13034
imp 13035 95
+ 4653 0
= 13037 3778
imp 13038 95
all 13039
imp 13040 95
= 144 1
imp 13042 95
all 13043
imp 13044 95
imp 13041 13045
+ 439 8
+ 13047 0
= 13048 21
imp 13049 95
all 13050
imp 13051 95
imp 13052 9244
all 13053
spec 182 20 1397
spec 13054 1 13055
spec 13046 128 13056
= 13018 13032
imp 13058 95
all 13059
imp 13060 95
= 13031 954
imp 13062 95
all 13063
imp 13064 95
+ 143 439
+ 13066 0
= 13067 1043
imp 13068 95
all 13069
imp 13070 95
+ 1043 0
= 13072 8
imp 13073 95
all 13074
imp 13075 95
= 13067 8
imp 13077 95
all 13078
imp 13079 95
imp 13076 13080
imp 13071 13081
+ 6417 0
= 13083 20
imp 13084 95
all 13085
imp 13086 95
= 13083 8
imp 13088 95
all 13089
imp 13090 95
imp 124 13091
imp 13087 13092
all 13093
spec 141 8546 1397
spec 13094 935 13095
spec 13082 3734 13096
= 8546 935
= 8352 0
imp 13099 13080
spec 126 8546 1397
spec 13100 935 13101
= 0 954
spec 8820 20 8821
subst 13103 935 8546 13104 8554
mp 13098 13102 13105
mp 13065 13097 13106
= 144 13032
imp 13108 95
all 13109
imp 13110 95
= 13072 439
imp 13112 95
all 13113
imp 13114 95
imp 4772 13076
imp 13115 13116
+ 952 0
= 13118 20
imp 13119 95
all 13120
imp 13121 95
= 13118 8
imp 13123 95
all 13124
imp 13125 95
imp 124 13126
imp 13122 13127
all 13128
spec 141 935 1397
spec 13129 128 13130
spec 13117 3734 13131
mp 13022 13132 1397
= 128 3734
imp 3257 4772
spec 126 128 1397
spec 13135 3734 13136
= 0 13032
refl 3734
law 13139
subst 13138 3734 128 3815 13140
mp 13134 13137 13141
mp 13111 13133 13142
mp 13061 13107 13143
mp 13036 13057 13144
mp 13029 13030 13145
mp 315 13025 13146
intro 13147
= 10850 143
imp 13149 95
all 13150
imp 13151 95
= 13018 440
imp 13153 95
all 13154
imp 13155 95
= 13072 1071
imp 13157 95
all 13158
imp 13159 95
+ 1071 0
= 13161 8
imp 13162 95
all 13163
imp 13164 95
imp 13165 13076
imp 13160 13166
spec 13129 475 13130
spec 13167 128 13168
= 935 475
imp 8544 13076
spec 126 935 1397
spec 13171 475 13172
= 0 440
refl 475
law 13175
subst 13174 475 935 1397 13176
mp 13170 13173 13177
mp 13156 13169 13178
= 9359 143
imp 13180 95
all 13181
imp 13182 95
= 10850 1075
imp 13184 95
all 13185
imp 13186 95
= 13161 1217
imp 13188 95
all 13189
imp 13190 95
+ 1217 0
= 13192 8
imp 13193 95
all 13194
imp 13195 95
imp 13196 13165
imp 13191 13197
+ 1640 0
= 13199 20
imp 13200 95
all 13201
imp 13202 95
= 13199 8
imp 13204 95
all 13205
imp 13206 95
imp 124 13207
imp 13203 13208
all 13209
spec 141 475 1397
spec 13210 473 13211
spec 13198 128 13212
= 4768 439
imp 13214 95
all 13215
imp 13216 95
= 13161 1808
imp 13218 95
all 13219
imp 13220 95
imp 124 13221
imp 4837 13222
= 4838 1048
imp 13224 95
all 13225
imp 13226 95
+ 1591 0
= 13228 1074
imp 13229 95
all 13230
imp 13231 95
imp 124 13232
imp 13227 13233
all 13234
= 12823 128
imp 13236 95
all 13237
imp 13238 95
+ 1263 0
= 13240 164
imp 13241 95
all 13242
imp 13243 95
imp 124 13244
imp 13239 13245
all 13246
all 13247
spec 173 143 1397
spec 13248 143 13249
spec 13235 0 13250
spec 13223 8 13251
spec 113 143 1397
mp 13217 13252 13253
mp 220 13254 11649
mp 13187 13213 13255
= 473 128
= 1075 0
imp 13258 13196
spec 126 473 1397
spec 13259 128 13260
mp 13257 13261 1397
mp 13183 13256 13262
mp 13152 13179 13263
mp 13022 13148 13264
mp 10031 1397 13265
intro 13266
= 956 143
imp 13268 95
all 13269
imp 13270 95
spec 13269 0 1397
= 10409 954
+ 0 1808
= 13274 7138
= 1808 143
imp 13275 13276
+ 0 1591
= 13278 16
= 1591 8
imp 13279 13280
all 13281
spec 49 442 1397
spec 13282 128 13283
spec 13277 143 13284
= 11877 0
+ 1217 1808
= 13287 0
* 731 151
= 13289 0
= 13289 956
refl 9050
law 13292
subst 13291 28 8 1397 13293
subst 13290 440 954 1397 13294
= 0 13289
* 731 129
+ 1217 956
= 13297 13298
spec 8277 20 8278
spec 13299 0 13300
subst 13296 9050 9051 13301 13293
subst 13288 9050 954 13295 13302
= 11877 13274
= 0 1217
refl 1075
law 13306
subst 13305 1075 143 1397 13307
refl 10409
law 13309
subst 13304 143 1075 13308 13310
subst 13286 9051 954 13303 13311
mp 13273 13285 13312
mp 10028 13272 13313
intro 13314
mp 13271 1397 13315
intro 13316
gen 13317
mp 123 1397 13318
intro 13319
dne 13320
mp 10031 1397 13321
intro 13322
mp 216 13267 13323
intro 13324
dne 13325
mp 10031 1397 13326
intro 13327
gen 13328
mp 9025 1397 13329
intro 13330
dne 13331
mp 10027 1397 13332
intro 13333
gen 13334
mp 403 1397 13335
intro 13336
dne 13337
intro 13338
intro 13339
gen 13340
gen 13341
gen 13342
mp 417 13017 13343
intro 13344
mp 384 1397 1397
intro 13346
intro 13347
mp 386 1397 13348
intro 13349
dne 13350
mp 383 13351 7753
intro 13352
dne 13353
mp 255 1397 13354
mp 386 1397 7806
intro 13356
dne 13357
mp 374 1397 13358
mp 887 1397 1397
intro 13360
intro 13361
mp 889 8930 13362
intro 13363
dne 13364
spec 886 0 13365
mp 378 13366 1397
mp 374 13367 1397
intro 13368
intro 13369
gen 13370
mp 390 13359 13371
intro 13372
mp 393 13355 13373
intro 13374
intro 13375
gen 13376
gen 13377
gen 13378
mp 400 13345 13379
intro 13380
+ 20 57
+ 13382 0
= 13383 8525
imp 13384 95
all 13385
imp 13386 95
= 13037 21
imp 13388 95
all 13389
imp 13390 95
imp 13391 9316
all 13392
spec 182 8 1397
spec 13393 0 13394
spec 180 57 13395
= 185 8525
imp 13397 95
all 13398
imp 13399 95
= 13383 184
imp 13401 95
all 13402
imp 13403 95
+ 8819 0
= 13405 278
imp 13406 95
all 13407
imp 13408 95
= 13405 8
imp 13410 95
all 13411
imp 13412 95
imp 5904 13413
imp 13409 13414
+ 8823 0
= 13416 20
imp 13417 95
all 13418
imp 13419 95
= 13416 8
imp 13421 95
all 13422
imp 13423 95
imp 124 13424
imp 13420 13425
all 13426
spec 141 8525 1397
spec 13427 9 13428
spec 13415 8522 13429
= 8525 9
= 13382 0
imp 13432 13413
spec 126 8525 1397
spec 13433 9 13434
spec 10704 57 10705
= 0 13382
s 3536
= 13438 209
refl 8529
law 13440
subst 13439 3784 8 3786 13441
addS 8 1
law 13443
subst 13432 8529 9 13442 13444
refl 8525
law 13446
subst 13437 8525 9 13445 13447
subst 5934 8525 3274 13436 13448
subst 5933 9 3274 13449 5951
subst 13432 3274 9 13450 13436
mp 13431 13435 13451
mp 13404 13430 13452
= 10 8525
imp 13454 95
all 13455
imp 13456 95
imp 202 5904
imp 11102 13458
= 574 20
imp 13460 95
all 13461
imp 13462 95
imp 124 11046
imp 13463 13464
all 13465
spec 141 9 1397
spec 13466 209 13467
spec 13459 8522 13468
mp 189 13469 1397
= 209 8522
imp 3273 202
spec 126 209 1397
spec 13472 8522 13473
subst 8526 8522 266 8524 8538
subst 3273 266 8522 13475 8540
mp 13471 13474 13476
mp 13457 13470 13477
mp 13400 13453 13478
mp 13387 13396 13479
intro 13480
gen 13481
gen 13482
mp 370 13381 13483
intro 13484
imp 334 95
all 13486
imp 13487 95
imp 10626 95
all 13489
imp 13490 95
spec 13489 0 1397
imp 547 10626
imp 614 10657
all 13494
imp 10752 10683
all 13496
all 13497
spec 338 128 1397
spec 13498 20 13499
spec 13495 8 13500
spec 13493 0 13501
mp 305 13502 1397
mp 334 13492 13503
intro 13504
mp 13491 1397 13505
intro 13506
gen 13507
mp 307 1397 13508
intro 13509
dne 13510
mp 13488 1397 13511
intro 13512
gen 13513
mp 310 11675 13514
intro 13515
dne 13516
mp 365 1397 13517
intro 13518
= 8 8
imp 207 13520
+ 65 20
= 13522 20
imp 13523 95
all 13524
imp 13525 95
imp 13526 95
imp 202 13527
imp 13528 95
imp 270 13529
imp 13530 95
imp 13521 13531
imp 13532 95
spec 363 8 1397
intro 4920
mp 13521 1397 13535
mp 13530 13536 11737
intro 13537
mp 13533 13534 13538
intro 13539
mp 365 1397 13540
intro 13541
mp 208 13519 13542
intro 13543
dne 13544
gen 13545
gen 13546
mp 367 13485 13547
intro 13548
mp 317 1397 11767
mp 300 1397 11761
spec 325 8 1397
mp 304 1397 10767
intro 13553
dne 13554
mp 302 13552 13555
intro 13556
mp 327 13551 13557
intro 13558
intro 13559
mp 331 13550 13560
intro 13561
intro 13562
gen 13563
gen 13564
gen 13565
gen 13566
mp 339 13549 13567
intro 13568
spec 271 0 1397
mp 270 13570 1397
imp 10539 95
all 13572
imp 13573 95
imp 10552 95
all 13575
imp 13576 95
subst 341 8 209 1397 4920
= 10 184
imp 13579 95
all 13580
imp 13581 95
+ 11118 8
= 13583 143
imp 13584 95
all 13585
imp 13586 95
imp 13587 95
imp 13582 13588
imp 13589 95
imp 13590 95
all 13591
spec 295 0 1397
spec 294 20 13593
+ 8606 0
= 13595 439
imp 13596 95
imp 10184 13597
imp 13598 95
imp 13599 95
all 13600
imp 13601 95
imp 13602 95
all 13603
imp 13604 95
= 10 575
imp 13606 95
all 13607
imp 13608 95
+ 580 0
= 13610 731
imp 13611 95
imp 13609 13612
imp 13613 95
imp 13614 95
all 13615
imp 13616 95
imp 13617 95
all 13618
imp 13619 95
spec 13618 0 1397
= 185 278
imp 13622 95
all 13623
imp 13624 95
imp 13625 13585
imp 13626 95
spec 13600 8 1397
mp 13625 1397 1397
mp 13584 13629 1397
intro 13630
mp 13627 13628 13631
intro 13632
mp 13602 13621 13633
intro 13634
mp 13620 1397 13635
intro 13636
gen 13637
mp 13586 1397 13638
intro 13639
dne 13640
intro 13641
mp 13587 1397 1397
intro 13643
intro 13644
mp 13589 1397 13645
intro 13646
dne 13647
mp 13587 13642 13648
intro 13649
mp 13582 1397 1397
intro 13651
intro 13652
mp 13589 1397 13653
intro 13654
dne 13655
mp 13582 13650 13656
intro 13657
mp 13590 13658 1397
mp 13605 1397 13659
intro 13660
gen 13661
mp 13592 13594 13662
intro 13663
dne 13664
subst 13577 209 8 13578 13665
mp 13574 1397 13666
intro 13667
gen 13668
mp 212 13571 13669
intro 13670
dne 13671
intro 13672
gen 13673
gen 13674
mp 314 13569 13675
intro 13676
= 284 184
imp 13678 95
all 13679
imp 13680 95
imp 13681 95
imp 282 13682
imp 13683 95
imp 13684 95
all 13685
imp 13686 95
imp 294 13687
all 13688
= 13583 1
imp 13690 95
all 13691
imp 13692 95
imp 13693 95
imp 13582 13694
imp 13695 95
imp 13696 95
all 13697
imp 13698 95
ind 294
+ 64 1
= 13701 1
imp 13702 95
all 13703
imp 13704 95
imp 13705 95
imp 276 13706
imp 13707 95
spec 13697 1 1397
spec 276 0 1397
mp 276 1397 13710
* 209 1
+ 13712 1
= 13713 1
spec 13703 1 1397
* 9 1
+ 13716 1
= 13717 0
mul0 209
law 13719
add0 13712
law 13721
subst 13718 13712 1 13720 13722
mp 13714 13715 13723
intro 13724
mp 13705 13711 13725
intro 13726
mp 13708 13709 13727
intro 13728
mp 13699 13700 13729
+ 583 8
= 13731 278
imp 13732 95
all 13733
imp 13734 95
imp 13735 95
imp 10184 13736
imp 13737 95
imp 13738 95
all 13739
imp 13740 95
mp 288 1397 1397
intro 13742
intro 13743
mp 290 1397 13744
intro 13745
dne 13746
* 575 0
+ 13748 8
= 13749 573
imp 13750 95
all 13751
imp 13752 95
imp 13753 95
imp 13609 13754
imp 13755 95
imp 13756 95
all 13757
imp 13758 95
= 9 278
imp 13760 95
s 184
+ 13762 0
= 13763 573
imp 13764 95
all 13765
imp 13766 95
+ 583 184
= 13768 278
imp 13769 95
all 13770
imp 13771 95
imp 13772 95
imp 13767 13773
imp 13774 95
spec 13757 9 1397
= 185 573
imp 13777 95
all 13778
imp 13779 95
imp 5934 95
s 278
+ 13782 0
= 13783 8
imp 13784 95
all 13785
imp 13786 95
imp 13781 13787
imp 5904 13788
spec 226 9 1397
spec 13789 278 13790
mp 13780 13791 1397
mp 13761 13792 1397
mp 13767 1397 13793
+ 283 9
= 13795 184
spec 13770 0 1397
+ 580 184
= 13798 0
s 284
+ 580 20
s 13801
= 13802 209
refl 13800
law 13804
subst 13803 284 20 1397 13805
addS 283 8
law 13807
subst 13799 13800 184 13806 13808
mp 13796 13797 13809
intro 13810
mp 13772 13794 13811
intro 13812
mp 13775 13776 13813
intro 13814
mp 13759 1397 13815
intro 13816
+ 583 1
= 13818 278
imp 13819 95
all 13820
imp 13821 95
imp 13822 95
imp 11042 13823
imp 13824 95
spec 13757 1 1397
spec 276 128 1397
mp 11042 1397 13827
* 278 209
+ 13829 1
= 13830 184
spec 13820 209 1397
+ 11539 1
= 13833 0
+ 283 278
= 11383 0
+ 70 0
+ 70 184
= 13837 13838
= 0 573
subst 5933 9 278 1397 5951
refl 278
law 13842
subst 13840 278 9 13841 13843
+ 64 9
refl 13845
law 13846
subst 13839 9 278 13844 13847
subst 13836 13795 184 13809 13848
mulS 278 0
law 13850
add0 13829
law 13852
subst 13834 13829 13835 13851 13853
subst 13834 13835 184 13849 13854
mp 13831 13832 13855
intro 13856
mp 13822 13828 13857
intro 13858
mp 13825 13826 13859
intro 13860
mp 13759 1397 13861
intro 13862
mp 13761 13817 13863
intro 13864
dne 13865
mp 13759 1397 13866
intro 13867
gen 13868
mp 287 13747 13869
intro 13870
dne 13871
intro 13872
mp 282 1397 1397
intro 13874
intro 13875
mp 290 1397 13876
intro 13877
dne 13878
mp 282 13873 13879
mp 13741 1397 13880
intro 13881
gen 13882
mp 293 1397 13883
intro 13884
dne 13885
intro 13886
gen 13887
mp 13689 13730 13888
gen 13889
mp 296 13677 13890
intro 13891
gen 11757
mp 277 13892 13893
intro 13894
spec 214 0 1397
mp 208 13896 11735
intro 13897
gen 13898
mp 272 13895 13899
intro 13900
mp 108 1397 7817
spec 98 0 1397
mp 98 1397 13903
intro 1397
intro 13905
gen 13906
mp 258 13904 13907
intro 13908
mp 261 13902 13909
intro 13910
gen 13911
mp 265 13901 13912
intro 13913
spec 230 0 1397
spec 229 1 13915
mp 249 13916 1397
mp 118 13917 7960
intro 13918
gen 13919
mp 251 13914 13920
intro 13921
imp 133 95
= 237 236
= 236 9852
imp 13925 10241
imp 2660 13926
= 9852 237
imp 13928 615
imp 9316 13929
all 13930
spec 242 8 1397
spec 13931 20 13932
spec 13927 0 13933
imp 4641 95
imp 13935 10167
spec 222 20 1397
spec 13936 8 13937
mp 13923 13938 1397
mp 693 13934 13939
* 128 9
= 0 13941
refl 236
law 13943
subst 13942 236 237 1397 13944
mp 13924 13940 13945
subst 341 8 20 13946 4920
mp 40 1397 13947
intro 13948
= 9852 236
= 128 20
imp 13950 13951
imp 148 13952
* 143 209
= 13954 237
imp 13955 3766
imp 9244 13956
all 13957
spec 242 20 1397
spec 13958 8 13959
spec 13953 0 13960
mp 133 13961 1397
mp 238 13962 1397
mp 40 1397 13963
intro 13964
mp 13923 13949 13965
intro 13966
dne 13967
intro 13968
gen 13969
gen 13970
gen 13971
mp 246 13922 13972
intro 13973
* 0 9
= 13975 1
= 143 144
= 0 8827
refl 3828
law 13979
subst 13978 3828 128 3830 13980
subst 13977 1 0 9190 13981
subst 3257 129 20 1397 13982
intro 13983
= 13837 1
+ 894 0
= 13986 1
imp 13987 207
spec 234 70 1397
spec 13988 0 13989
+ 894 8
= 13991 0
* 8 184
= 0 13993
mulS 0 8
law 13995
refl 13975
law 13997
subst 13994 13975 13837 13996 13998
subst 13992 13975 1 1397 13999
mp 13985 13990 14000
mp 207 13984 14001
intro 14002
+ 13941 13975
+ 13941 1
= 14004 14005
+ 0 13993
= 14007 2
= 13993 1
imp 14008 14009
* 20 278
+ 0 14011
= 14012 16
= 14011 8
imp 14013 14014
all 14015
spec 49 13975 1397
spec 14016 1 14017
spec 14010 13941 14018
* 143 184
+ 14020 13993
= 14021 0
* 129 9
* 4653 184
= 14024 0
* 20 9
* 128 184
= 14027 0
+ 14020 1
= 0 14029
add0 13941
law 14031
refl 14005
law 14033
subst 14030 14005 13941 14032 14034
= 0 14020
refl 13941
law 14037
subst 14036 13941 14026 1397 14038
subst 14028 13941 14005 14035 14039
* 0 184
= 14024 14041
refl 14023
law 14043
subst 14042 129 20 1397 14044
subst 14025 14026 14005 14040 14045
+ 901 128
+ 70 14047
+ 0 14048
= 0 14024
* 8551 3274
+ 8 143
* 14052 3404
= 14053 0
+ 0 70
+ 14055 14047
+ 8 894
+ 14057 0
+ 8 13986
= 14058 14059
spec 26 0 1397
spec 25 70 14061
spec 14060 14047 14062
* 0 3274
* 128 3274
+ 14064 14065
* 8 3404
* 143 3404
+ 14067 14068
= 14069 0
+ 14055 14065
+ 14057 14068
= 14072 14058
= 14068 0
+ 128 901
spec 8820 901 8821
+ 4981 164
+ 5115 162
= 14078 0
+ 128 164
+ 143 162
= 14081 144
refl 14080
law 14083
subst 14082 164 901 1456 14084
= 14078 8800
refl 14077
law 14087
subst 14086 4981 128 8029 14088
subst 14079 14080 14075 14085 14089
* 143 266
+ 5115 475
= 14091 14092
* 439 11
+ 440 442
= 14094 14095
all 14096
spec 80 128 1397
spec 14097 57 14098
spec 14093 8 14099
subst 14074 14077 14075 14090 14100
subst 14074 14075 14047 14076 14101
refl 14071
law 14103
subst 14073 14065 14047 14102 14104
+ 0 14068
= 14069 14106
= 14067 0
+ 58 70
+ 5014 894
+ 0 894
= 14110 14111
refl 14109
law 14113
subst 14112 58 0 4929 14114
* 8 266
+ 5014 65
= 14116 14117
spec 80 0 1397
spec 79 57 14119
spec 14118 8 14120
subst 14108 14109 14055 14115 14121
refl 14066
law 14123
subst 14107 14064 14055 14122 14124
subst 14070 14071 14056 14105 14125
* 14052 0
+ 65 475
= 14127 14128
spec 86 0 1397
spec 85 128 14130
spec 14129 3274 14131
subst 14054 14066 14056 14126 14132
subst 14054 14056 14049 14063 14133
* 8551 9
* 14052 184
= 14136 14127
refl 14135
law 14138
subst 14137 9 3274 13449 14139
spec 8820 0 8821
subst 14042 129 8551 14141 14044
subst 14025 14135 14051 14140 14142
subst 14025 14051 14049 14134 14143
subst 14050 14023 14049 14144 14044
+ 14047 14055
+ 750 143
+ 14147 14057
= 14148 0
+ 70 128
+ 0 14150
+ 901 14151
+ 894 143
+ 8 14153
+ 750 14154
= 14155 0
+ 901 14150
+ 0 14157
+ 750 14153
+ 8 14159
= 14160 11
+ 750 13986
+ 894 8645
= 14162 14163
+ 1318 11
+ 1318 0
+ 8 14166
= 14165 14167
all 14168
spec 37 901 1397
spec 14169 70 14170
spec 14164 128 14171
refl 14158
law 14173
subst 14161 14157 14048 14172 14174
+ 750 11
+ 8 8645
= 14176 14177
spec 14169 0 14170
spec 14178 14150 14179
subst 14156 14158 14049 14175 14180
+ 128 14055
+ 901 14182
+ 143 14057
+ 750 14184
= 14185 8645
= 14184 0
+ 128 70
+ 0 14188
+ 143 894
+ 8 14190
= 14191 11
spec 8820 70 8821
refl 14189
law 14194
subst 14192 14188 14150 14193 14195
+ 143 11
+ 8 144
= 14197 14198
+ 439 11
+ 8 4768
= 14200 14201
all 14202
spec 37 128 1397
spec 14203 0 14204
spec 14199 70 14205
subst 14187 14189 14151 14196 14206
refl 14183
law 14208
subst 14186 14182 14151 14207 14209
+ 14147 0
+ 750 144
= 14211 14212
+ 1318 8
+ 14214 0
= 14215 14165
all 14216
spec 26 901 1397
spec 14217 128 14218
spec 14213 14055 14219
subst 14149 14183 14152 14210 14220
subst 14149 14152 14049 14181 14221
+ 14047 13975
+ 14147 13993
= 14224 14211
= 13993 0
= 13993 65
subst 14227 9 3274 13449 13998
subst 14226 14064 14055 14122 14228
refl 14223
law 14230
subst 14225 13975 14055 14229 14231
= 14021 14007
= 14020 0
= 14020 475
subst 14235 9 3274 13449 14038
subst 14234 14065 14047 14102 14236
refl 14004
law 14238
subst 14233 13941 14047 14237 14239
subst 14022 14223 14146 14232 14240
subst 14022 14146 14049 14222 14241
subst 14022 14049 14023 14145 14242
subst 14022 14023 14005 14046 14243
mp 14006 14019 14244
mp 13976 14003 14245
mp 13951 1397 14246
intro 14247
gen 14248
mp 132 1397 14249
intro 14250
dne 14251
intro 14252
intro 14253
gen 14254
gen 14255
gen 14256
mp 243 13974 14257
intro 14258
+ 8 209
= 14260 1
= 209 1
imp 14261 14262
imp 233 14263
all 14264
= 2 1
imp 14266 4556
ind 233
mp 14267 14268 11730
= 12 1
nz 11
law 14271
s 21
= 14273 0
+ 20 9
= 0 14275
addS 8 0
law 14277
refl 14260
law 14279
subst 14276 14260 12 14278 14280
subst 14274 14260 1 1397 14281
mp 14270 14272 14282
intro 14283
dne 14284
intro 14285
intro 14286
gen 14287
mp 14265 14269 14288
gen 14289
mp 235 14259 14290
intro 14291
= 185 20
imp 14293 95
all 14294
imp 14295 95
spec 197 8 1397
spec 13466 0 13467
spec 10194 8 14298
imp 617 5904
imp 137 14300
spec 226 8 1397
spec 14301 0 14302
mp 124 14303 1397
mp 203 14304 1397
mp 202 14299 14305
mp 220 14306 1397
mp 14296 14297 14307
intro 14308
dne 14309
intro 14310
intro 14311
gen 14312
gen 14313
mp 231 14292 14314
intro 14315
mp 208 13896 1397
spec 919 0 1397
+ 573 8
= 14319 0
= 0 149
refl 151
law 14322
subst 14321 151 20 1397 14323
subst 316 20 151 14324 7912
= 14319 144
+ 57 8551
+ 128 209
+ 143 9
= 0 14329
= 14329 0
+ 128 266
+ 143 3274
= 14333 0
+ 57 129
+ 57 4653
= 14336 266
refl 14335
law 14338
subst 14337 129 8551 14141 14339
+ 143 266
+ 57 144
= 14341 14342
spec 14203 57 14204
spec 14343 0 14344
subst 14334 14335 14327 14340 14345
= 14329 144
refl 14328
law 14348
subst 14347 209 266 8540 14349
subst 14331 14332 14327 14346 14350
subst 14330 14328 14327 14351 14349
+ 2997 0
+ 8788 8
= 14354 0
+ 8788 0
= 14356 14342
+ 3274 0
+ 57 11
= 14358 14359
all 14360
spec 26 57 1397
spec 14361 128 14362
spec 14357 0 14363
subst 14355 14335 14327 14340 14364
= 14319 16
refl 595
law 14367
subst 14366 278 2997 8839 14368
subst 14320 14353 14327 14365 14369
subst 14320 14327 14328 14352 14370
subst 14326 209 8 13578 14371
subst 14320 151 20 14325 14372
mp 2580 14318 14373
intro 14374
mp 921 1397 14375
intro 14376
gen 14377
mp 212 14317 14378
intro 14379
dne 14380
mp 2583 1397 14381
intro 14382
= 128 129
= 0 3828
refl 3536
law 14386
subst 14385 3536 20 3538 14387
subst 14384 1 0 9190 14388
subst 3251 28 8 1397 14389
mp 40 1397 14390
intro 14391
dne 14392
mp 2583 1397 14393
intro 14394
mp 208 14383 14395
intro 14396
dne 14397
mp 2583 1397 14398
intro 14399
gen 14400
mp 123 1397 14401
intro 14402
dne 14403
intro 14404
intro 14405
gen 14406
gen 14407
mp 227 14316 14408
intro 14409
= 11 184
imp 14411 95
all 14412
imp 14413 95
imp 970 14414
all 14415
imp 222 14416
all 14417
imp 118 95
imp 14419 249
all 14420
ind 222
mp 118 1397 7960
intro 14423
dne 14424
intro 14425
gen 14426
mp 14421 14422 14427
= 11 573
imp 14429 95
all 14430
imp 14431 95
spec 191 0 1397
spec 190 20 14433
spec 13936 0 1397
imp 4641 11070
spec 191 20 1397
spec 14436 0 14437
mp 137 14438 1397
subst 11046 209 8 13578 14439
mp 2583 1397 14440
intro 14441
mp 4893 14435 14442
mp 4947 14434 14443
subst 14432 209 8 13578 14444
mp 10100 1397 14445
intro 14446
gen 14447
mp 212 14317 14448
intro 14449
dne 14450
mp 14414 1397 14451
intro 14452
= 11 278
imp 14454 95
all 14455
imp 14456 95
spec 118 9 1397
subst 14457 1 0 9190 14458
mp 14414 1397 14459
intro 14460
mp 208 14453 14461
intro 14462
dne 14463
intro 14464
gen 14465
intro 14466
gen 14467
mp 14418 14428 14468
mp 223 14410 14469
intro 14470
imp 14262 95
= 9 209
imp 14473 95
all 14474
imp 14475 95
imp 14472 14476
imp 214 14477
all 14478
imp 4556 95
= 1 209
imp 14481 95
all 14482
imp 14483 95
imp 14480 14484
ind 214
mp 4556 1397 4562
intro 14487
dne 14488
intro 14489
mp 14485 14486 14490
= 209 209
spec 14474 0 1397
refl 209
law 14494
mp 14492 14493 14495
intro 14496
intro 14497
intro 14498
gen 14499
mp 14479 14491 14500
mp 215 14471 14501
intro 14502
mp 202 14299 1397
spec 126 0 1397
spec 125 8 14505
subst 341 8 0 1397 4920
mp 9169 14506 14507
mp 220 14504 14508
mp 14296 14297 14509
intro 14510
intro 14511
gen 14512
gen 14513
mp 206 14503 14514
intro 14515
nz 0
law 14517
= 14260 3784
+ 0 9
= 14520 2
= 9 1
imp 14521 14522
+ 0 184
= 14524 16
imp 14525 3256
all 14526
spec 49 209 1397
spec 14527 1 14528
spec 14523 8 14529
= 14275 0
+ 184 8
= 14532 0
= 0 3536
refl 3784
law 14535
subst 14534 3784 8 3786 14536
subst 14533 8 3784 14537 1397
+ 57 16
= 0 14532
+ 3404 8
= 14541 0
+ 57 21
= 14543 266
refl 14359
law 14545
subst 14544 11 16 13008 14546
+ 3404 0
+ 57 28
= 14548 14549
spec 14361 8 14362
spec 14550 0 14551
subst 14542 14359 14539 14547 14552
= 14532 16
refl 10
law 14555
subst 14554 9 3274 13449 14556
subst 14533 14358 14539 14553 14557
subst 14540 10 14539 14558 14556
+ 8 266
+ 20 3274
= 14561 0
+ 20 266
= 14563 14549
+ 128 11
+ 8 129
= 14565 14566
all 14567
spec 37 8 1397
spec 14568 57 14569
spec 14564 0 14570
subst 14562 14359 14539 14547 14571
= 14275 28
subst 14573 209 266 8540 14280
subst 14531 14560 14539 14572 14574
subst 14531 14539 10 14559 14575
subst 14531 10 3784 14538 14576
mp 14519 14530 14577
mp 14262 14518 14578
mp 95 1397 14579
intro 14580
gen 14581
mp 195 1397 14582
intro 14583
dne 14584
intro 14585
gen 14586
mp 198 14516 14587
intro 14588
spec 11100 0 1397
+ 278 8
= 14591 209
= 0 151
refl 28
law 14594
subst 14593 28 8 1397 14595
subst 341 8 28 14596 4920
= 14591 0
+ 57 45
s 28
s 151
= 0 14601
= 14601 0
+ 45 57
+ 2661 57
= 14605 0
+ 0 3404
= 14560 14359
spec 37 0 1397
spec 36 57 14609
spec 14608 20 14610
+ 0 13382
+ 8 8819
= 14613 11
spec 12586 57 12587
refl 14612
law 14616
subst 14614 13382 3404 14615 14617
+ 2661 0
= 14619 14566
spec 25 20 14061
spec 14620 57 14621
subst 14606 14612 14607 14618 14622
subst 14606 14607 14599 14611 14623
s 45
= 0 14605
+ 45 1
s 14627
+ 2661 1
s 14629
= 14630 209
add0 45
law 14632
refl 14628
law 14634
subst 14631 14627 45 14633 14635
addS 45 1
law 14637
subst 14606 14628 14625 14636 14638
refl 14604
law 14640
subst 14626 14604 14625 14639 14641
= 14601 209
refl 14600
law 14644
subst 14643 28 45 12588 14645
subst 14603 14625 14604 14642 14646
subst 14603 14604 14599 14624 14647
subst 14602 14600 14599 14648 14645
+ 2997 8
= 14650 0
+ 57 151
= 14652 266
refl 14549
law 14654
subst 14653 28 45 12588 14655
= 14353 14335
spec 14361 20 14362
spec 14657 0 14658
subst 14651 14549 14599 14656 14659
= 14591 16
= 278 0
= 0 8819
= 8819 0
= 8826 209
refl 13438
law 14666
subst 14665 3536 20 3538 14667
addS 20 1
law 14669
subst 14664 13438 184 14668 14670
refl 13382
law 14672
subst 14663 13382 184 14671 14673
subst 14662 13382 3404 14615 14674
refl 185
law 14676
subst 14661 184 3404 14675 14677
subst 14598 14548 14599 14660 14678
subst 14598 14599 14600 14649 14679
subst 14592 28 8 14597 14680
mp 186 14590 14681
intro 14682
mp 11102 1397 14683
intro 14684
gen 14685
mp 123 1397 14686
intro 14687
dne 14688
intro 14689
gen 14690
gen 14691
mp 192 14589 14692
intro 14693
spec 146 0 1397
+ 129 8
= 14696 21
= 13037 129
= 4653 128
imp 14698 14699
+ 7736 0
= 14701 11
= 7736 8
imp 14702 14703
all 14704
spec 43 129 1397
spec 14705 20 14706
spec 14700 8 14707
+ 4653 20
= 14709 0
+ 0 2661
+ 149 8
= 0 14712
= 14712 0
+ 2669 8
= 14715 0
+ 8 8551
spec 14568 0 14569
spec 35 128 14718
+ 20 4653
= 14720 28
refl 14566
law 14722
subst 14721 129 8551 14141 14723
+ 20 144
= 4573 14725
= 175 14565
all 14727
spec 26 8 1397
spec 14728 128 14729
spec 14726 0 14730
subst 14716 14566 14717 14724 14731
subst 14716 14717 14711 14719 14732
= 14712 16
refl 175
law 14735
subst 14734 151 2661 12858 14736
subst 14714 14619 14711 14733 14737
subst 14713 175 14711 14738 14736
+ 8551 8
+ 14052 20
= 14741 0
+ 0 151
+ 8 149
= 14744 11
refl 14743
law 14746
subst 14745 151 2661 12858 14747
+ 14052 0
= 14749 14198
spec 25 128 14061
spec 14750 8 14751
subst 14742 14743 14711 14748 14752
= 14709 45
refl 14696
law 14755
subst 14754 129 8551 14141 14756
subst 14710 14740 14711 14753 14757
subst 14710 14711 175 14739 14758
subst 14710 175 21 1397 14759
mp 14697 14708 14760
mp 130 14695 14761
intro 14762
mp 148 1397 14763
intro 14764
gen 14765
mp 178 1397 14766
intro 14767
dne 14768
intro 14769
gen 14770
gen 14771
gen 14772
mp 183 14694 14773
intro 14774
= 8728 162
imp 14776 95
all 14777
imp 14778 95
= 8740 983
imp 14780 95
all 14781
imp 14782 95
+ 901 475
+ 983 14784
= 14785 162
spec 14781 14784 1397
+ 750 70
+ 8150 14788
= 14789 1435
+ 731 20
= 0 14791
refl 13047
law 14793
subst 14792 13047 143 1397 14794
subst 10645 143 13047 14795 11222
* 14791 8
+ 750 14797
+ 8150 14798
* 14791 0
= 14799 14800
= 0 4653
refl 129
law 14803
subst 14802 129 20 1397 14804
subst 316 20 129 14805 7912
= 14799 0
+ 901 1318
+ 2346 14808
+ 70 14809
* 13047 129
* 14791 4653
= 0 14812
= 14812 0
+ 8 439
* 14815 8551
+ 20 731
* 14817 14052
= 14818 0
+ 70 901
+ 2346 1318
+ 14820 14821
+ 894 750
+ 8183 1323
+ 14823 14824
= 14825 0
+ 901 14821
+ 70 14827
+ 750 14824
+ 894 14829
= 14830 13986
+ 750 8392
+ 8183 8645
= 14832 14833
spec 14169 2346 14170
spec 14834 1318 14835
refl 14828
law 14837
subst 14831 14827 14809 14836 14838
+ 14823 0
= 14840 14163
+ 755 8
+ 14842 0
+ 755 11
= 14843 14844
all 14845
spec 26 70 1397
spec 14846 901 14847
spec 14841 14821 14848
subst 14826 14828 14810 14839 14849
* 8 8551
* 439 8551
+ 14851 14852
* 20 14052
* 731 14052
+ 14854 14855
= 14856 0
+ 14820 14852
+ 14823 14855
= 14859 14840
= 14855 0
+ 442 983
+ 1808 8150
= 14863 0
+ 2346 983
+ 8183 8150
= 14866 8392
refl 14865
law 14868
subst 14867 983 1318 8174 14869
= 14863 8178
refl 14862
law 14872
subst 14871 442 2346 8209 14873
subst 14864 14865 14821 14870 14874
spec 8277 0 8278
spec 9055 128 14876
subst 14861 14862 14821 14875 14877
refl 14858
law 14879
subst 14860 14852 14821 14878 14880
+ 0 14855
= 14856 14882
= 14854 0
+ 65 901
+ 75 750
= 14886 8646
spec 5319 0 5320
refl 14885
law 14889
subst 14887 65 70 14888 14890
spec 6352 0 6353
spec 78 128 14892
subst 14884 14885 14820 14891 14893
refl 14853
law 14895
subst 14883 14851 14820 14894 14896
subst 14857 14858 14822 14881 14897
* 14817 0
+ 76 956
= 14899 14900
* 151 0
+ 322 65
= 14902 14903
all 14904
spec 86 8 1397
spec 14905 439 14906
spec 14901 8551 14907
subst 14819 14853 14822 14898 14908
subst 14819 14822 14810 14850 14909
* 14815 129
* 14817 4653
= 14912 14899
refl 14911
law 14914
subst 14913 129 8551 14141 14915
* 0 4653
= 14812 14917
spec 12653 8 12654
refl 14811
law 14920
subst 14918 13047 14815 14919 14921
subst 14814 14911 14816 14916 14922
subst 14814 14816 14810 14910 14923
subst 14813 14811 14810 14924 14921
+ 2346 901
+ 70 14926
+ 1318 14927
+ 8183 750
+ 894 14929
+ 1323 14930
= 14931 0
+ 1318 14926
+ 70 14933
+ 1323 14929
+ 894 14935
= 14936 13986
= 14935 0
+ 1318 901
+ 2346 14939
+ 1323 750
+ 8183 14941
= 14942 8392
+ 1323 0
+ 0 1323
= 14944 14945
spec 18 1318 1397
spec 14946 901 14947
refl 14940
law 14949
subst 14943 14939 14808 14948 14950
+ 1323 8392
+ 8183 14944
= 14952 14953
+ 2423 11
+ 2423 0
+ 8 14956
= 14955 14957
all 14958
spec 37 1318 1397
spec 14959 2346 14960
spec 14954 901 14961
subst 14938 14940 14809 14951 14962
refl 14934
law 14964
subst 14937 14933 14809 14963 14965
+ 1323 13986
+ 894 14944
= 14967 14968
spec 14959 70 14960
spec 14969 14926 14970
subst 14932 14934 14810 14966 14971
* 13047 0
+ 901 14973
+ 1318 14974
+ 1323 14798
= 14976 14944
= 14798 0
+ 70 2346
+ 901 14979
+ 894 8183
+ 750 14981
= 14982 0
+ 901 2346
+ 70 14984
+ 750 8183
+ 894 14986
= 14987 13986
spec 8647 2346 8648
refl 14985
law 14990
subst 14988 14984 14926 14989 14991
spec 14164 2346 14171
subst 14983 14985 14927 14992 14993
= 14798 8645
= 14797 0
* 14815 0
* 14817 8
= 14998 0
+ 65 442
+ 75 1808
= 15001 0
+ 70 442
+ 894 1808
= 15004 13986
refl 15003
law 15006
subst 15005 442 2346 8209 15007
= 15001 13274
refl 15000
law 15010
subst 15009 65 70 14888 15011
subst 15002 15003 14979 15008 15012
spec 14901 0 14907
subst 14999 15000 14979 15013 15014
= 14797 70
refl 14973
law 15017
subst 15016 13047 14815 14919 15018
subst 14996 14997 14979 15015 15019
refl 14974
law 15021
subst 14995 14973 14979 15020 15022
subst 14978 14980 14927 14994 15023
refl 14975
law 15025
subst 14977 14974 14927 15024 15026
+ 0 14798
= 14799 15028
+ 983 14974
refl 15030
law 15031
subst 15029 983 1318 8174 15032
subst 14807 14975 14928 15027 15033
subst 14807 14928 14810 14972 15034
subst 14807 14810 14811 14925 15035
subst 14801 129 20 14806 15036
subst 14790 13047 143 14796 15037
mp 14786 14787 15038
intro 15039
mp 14783 1397 15040
intro 15041
gen 15042
mp 132 1397 15043
intro 15044
dne 15045
mp 14779 1397 15046
intro 15047
gen 15048
mp 147 1397 15049
intro 15050
dne 15051
intro 15052
intro 15053
gen 15054
gen 15055
gen 15056
gen 15057
mp 174 14775 15058
intro 15059
+ 1040 0
= 15061 149
imp 15062 95
all 15063
imp 15064 95
+ 1038 0
= 15066 1040
imp 15067 95
all 15068
imp 15069 95
+ 1040 11
= 15071 149
spec 15068 11 1397
+ 1038 21
= 15074 8551
+ 14791 0
= 15074 15076
= 15074 0
+ 8 2690
+ 0 15079
+ 13047 129
+ 14791 4653
= 0 15082
= 15082 0
+ 14815 8551
+ 14817 14052
= 15086 0
+ 0 2690
+ 8 15088
spec 35 2690 14718
+ 439 8551
+ 8 15091
+ 731 14052
+ 20 15093
= 15094 28
= 15093 0
+ 0 1040
+ 8 1038
= 15098 11
spec 12653 128 12654
refl 15097
law 15101
subst 15099 1040 2690 15100 15102
+ 1048 11
+ 8 4838
= 15104 15105
all 15106
spec 37 439 1397
spec 15107 0 15108
spec 8450 128 15109
subst 15096 15097 15088 15103 15110
refl 15092
law 15112
subst 15095 15091 15088 15111 15113
+ 14817 0
+ 20 4833
= 15115 15116
spec 14728 439 14729
spec 15117 8551 15118
subst 15087 15092 15089 15114 15119
subst 15087 15089 15080 15090 15120
+ 14815 129
+ 14817 4653
= 15123 15115
refl 15122
law 15125
subst 15124 129 8551 14141 15126
+ 0 4653
= 15082 15128
refl 15081
law 15130
subst 15129 13047 14815 14919 15131
subst 15084 15122 15085 15127 15132
subst 15084 15085 15080 15121 15133
subst 15083 15081 15080 15134 15131
+ 2690 16
+ 2711 8545
= 15137 0
+ 0 14815
+ 128 15139
+ 8 14817
+ 143 15141
= 15142 0
+ 128 14815
+ 0 15144
+ 143 14817
+ 8 15146
= 15147 11
+ 143 28
= 15149 14725
spec 14203 8 14204
spec 15150 439 15151
refl 15145
law 15153
subst 15148 15144 15079 15152 15154
spec 14199 14815 14205
subst 15143 15145 15080 15155 15156
+ 439 16
+ 128 15158
+ 731 8545
+ 143 15160
= 15161 144
= 15160 0
+ 0 13047
+ 8 14791
= 15165 11
refl 15164
law 15167
subst 15166 13047 14815 14919 15168
spec 8450 8 15109
subst 15163 15164 15139 15169 15170
refl 15159
law 15172
subst 15162 15158 15139 15171 15173
+ 2711 0
+ 143 4833
= 15175 15176
= 13048 14200
all 15178
spec 26 128 1397
spec 15179 439 15180
spec 15177 16 15181
subst 15138 15159 15140 15174 15182
subst 15138 15140 15080 15157 15183
+ 2690 11
+ 2711 21
= 15186 15175
refl 15185
law 15188
subst 15187 11 16 13008 15189
+ 0 21
= 15074 15191
refl 15071
law 15193
subst 15192 1040 2690 15100 15194
subst 15078 15185 15136 15190 15195
subst 15078 15136 15080 15184 15196
subst 15078 15080 15081 15135 15197
subst 15077 129 20 14806 15198
subst 15075 13047 143 14796 15199
mp 15072 15073 15200
intro 15201
mp 15070 1397 15202
intro 15203
gen 15204
mp 132 1397 15205
intro 15206
dne 15207
mp 15065 1397 15208
intro 15209
gen 15210
mp 147 1397 15211
intro 15212
dne 15213
intro 15214
intro 15215
gen 15216
gen 15217
gen 15218
gen 15219
mp 161 15060 15220
intro 15221
= 14197 20
spec 9356 11 1397
+ 439 21
= 15225 0
= 15225 16
= 0 7736
refl 4653
law 15229
subst 15228 4653 128 1397 15230
subst 8017 128 4653 15231 8019
+ 0 14052
+ 7736 8
= 0 15234
= 15234 0
+ 20 439
+ 15237 8
= 15238 0
+ 8 7138
spec 35 143 14718
+ 20 13047
= 15242 28
spec 8375 0 8376
refl 14198
law 15245
subst 15243 144 7138 15244 15246
+ 15237 0
+ 20 4768
= 15248 15249
spec 14728 143 14729
spec 15250 0 15251
subst 15239 14198 15240 15247 15252
subst 15239 15240 15233 15241 15253
= 15234 16
spec 8375 8 8376
refl 13037
law 15257
subst 15255 4653 14052 15256 15258
subst 15236 14749 15233 15254 15259
subst 15235 13037 15233 15260 15258
+ 143 16
+ 439 8545
= 15263 0
+ 8 7736
= 15265 11
refl 15128
law 15267
subst 15266 4653 14052 15256 15268
spec 8451 0 8452
spec 14202 8 15270
subst 15264 15128 15233 15269 15271
= 15225 4768
refl 14197
law 15274
subst 15273 11 16 13008 15275
subst 15226 15262 15233 15272 15276
subst 15226 15233 13037 15261 15277
subst 15227 4653 128 15232 15278
subst 15226 129 20 14806 15279
mp 15223 15224 15280
intro 15281
mp 9358 1397 15282
intro 15283
gen 15284
mp 132 1397 15285
intro 15286
dne 15287
mp 9316 1397 15288
intro 15289
gen 15290
mp 132 1397 15291
intro 15292
dne 15293
intro 15294
intro 15295
gen 15296
gen 15297
gen 15298
mp 142 15222 15299
intro 15300
= 3784 0
spec 122 1 1397
= 3536 0
subst 15304 8 0 1397 3786
mp 15302 15303 15305
intro 15306
intro 15307
gen 15308
gen 15309
mp 127 15301 15310
intro 15311
spec 116 0 1397
mp 6 15313 8508
intro 15314
gen 15315
mp 119 15312 15316
intro 15317
spec 111 1 1397
mp 3 15319 3463
intro 15320
gen 15321
mp 114 15318 15322
intro 15323
spec 106 1 1397
mp 52 15325 4923
intro 15326
gen 15327
mp 109 15324 15328
intro 15329
spec 101 0 1397
mp 62 15331 3511
intro 15332
gen 15333
mp 104 15330 15334
intro 15335
gen 4931
mp 99 15336 15337
intro 15338
* 75 209
* 20 237
= 15340 15341
imp 90 15342
all 15343
* 65 1
* 8 51
= 15345 15346
ind 90
* 75 1
= 15349 0
= 9267 76
= 0 4917
refl 51
law 15353
subst 15352 51 1 4923 15354
refl 4917
law 15356
subst 15351 1 51 15355 15357
= 0 9267
mul0 8
law 15360
subst 15359 4917 1 15361 15357
subst 4047 4917 15346 15358 15362
mul0 65
law 15364
subst 15350 1 15346 15363 15365
mp 15347 15348 15366
* 542 9
= 15368 0
+ 88 75
* 542 8
+ 15371 542
= 15372 0
+ 89 75
+ 1405 542
= 15375 0
+ 65 8
* 20 15377
+ 75 20
* 128 15379
= 15380 322
= 0 14026
mulS 8 0
law 15383
refl 237
law 15385
subst 15382 237 15377 15384 15386
refl 15378
law 15388
subst 15381 15377 237 15387 15389
= 0 15380
* 128 301
+ 1405 322
= 15392 15393
spec 7446 65 7447
spec 15394 8 15395
subst 15391 15378 15374 15396 15389
subst 15376 15378 15341 15390 15397
+ 0 542
= 15372 15399
refl 15370
law 15401
subst 15400 88 89 1397 15402
subst 15373 15374 15341 15398 15403
mulS 75 0
law 15405
subst 15369 15370 15341 15404 15406
intro 15407
gen 15408
mp 15344 15367 15409
gen 15410
gen 15411
mp 93 15339 15412
intro 15413
* 935 8
= 15415 0
* 0 21
* 8 935
= 15418 0
+ 5318 70
+ 901 894
= 15421 0
+ 76 70
+ 164 894
= 15424 8155
spec 72 0 1397
spec 71 8 15426
refl 15423
law 15428
subst 15425 70 65 15427 15429
= 15421 14111
spec 71 20 15426
refl 15420
law 15433
subst 15431 5318 76 15432 15434
subst 15422 15423 83 15430 15435
* 8 129
+ 901 65
= 15437 15438
spec 79 20 14119
spec 15439 8 15440
subst 15419 15420 83 15436 15441
* 935 0
* 0 935
= 15443 15444
spec 72 21 1397
spec 15445 0 15446
subst 15416 15417 83 15442 15447
gen 15448
gen 15449
gen 15450
mp 87 15414 15451
intro 15452
* 20 14260
+ 75 236
= 15454 15455
imp 78 15456
all 15457
* 8 2
+ 65 4917
= 15459 15460
ind 78
* 20 3784
= 15463 0
= 75 0
+ 65 1
+ 75 1
= 15467 301
refl 15466
law 15469
subst 15468 1 4917 15362 15470
= 0 15467
add0 65
law 15473
subst 15472 15466 65 15474 15470
subst 15465 15466 15460 15471 15475
= 15463 76
refl 15459
law 15478
subst 15477 2 0 3463 15479
subst 15464 65 15460 15476 15480
mp 15461 15462 15481
* 128 14275
= 15483 0
* 20 12
* 128 14273
= 15486 0
+ 74 20
* 128 21
+ 15489 128
= 15490 0
+ 77 20
+ 542 164
+ 15493 128
= 15494 0
+ 76 20
+ 75 15496
+ 164 128
+ 542 15498
= 15499 543
mulS 20 0
law 15501
subst 13942 236 15496 15502 13944
refl 15497
law 15504
subst 15500 15496 236 15503 15505
+ 15493 0
+ 542 8155
= 15507 15508
+ 10836 0
+ 600 11
= 15510 15511
all 15512
spec 26 75 1397
spec 15513 76 15514
spec 15509 20 15515
subst 15495 15497 15455 15506 15516
= 15490 8551
refl 15488
law 15519
subst 15518 74 77 1397 15520
subst 15491 15492 15455 15517 15521
mulS 20 11
law 15523
subst 15487 15488 15455 15522 15524
= 15483 322
refl 15454
law 15527
subst 15526 14260 12 14278 15528
subst 15484 15485 15455 15525 15529
intro 15530
gen 15531
mp 15458 15482 15532
gen 15533
gen 15534
mp 81 15453 15535
intro 15536
* 209 8
= 237 15538
imp 71 15539
all 15540
= 51 54
ind 71
subst 9208 54 1 3567 9210
subst 4918 1 54 15544 4923
mp 15542 15543 15545
= 14026 0
= 15379 0
+ 70 8
* 9 20
= 0 15550
spec 68 0 1397
spec 67 8 15552
refl 15538
law 15554
subst 15551 15538 15549 15553 15555
= 15379 45
refl 15377
law 15558
subst 15557 65 70 1397 15559
subst 15548 15549 15538 15556 15560
subst 15547 15377 15538 15561 15384
intro 15562
gen 15563
mp 15541 15546 15564
gen 15565
mp 73 15537 15566
intro 15567
* 9 209
+ 237 209
= 15569 15570
imp 67 15571
all 15572
+ 51 1
= 13712 15574
ind 67
= 13716 0
+ 4917 1
= 0 15578
add0 51
law 15580
refl 15574
law 15582
subst 15579 15574 51 15581 15583
subst 4047 51 15574 15584 15355
subst 15577 1 15574 15585 13720
mp 15575 15576 15586
* 184 9
= 15588 0
+ 11115 184
= 15590 0
+ 66 9
+ 75 8
+ 15593 184
= 15594 0
+ 66 8
s 15596
+ 15593 20
s 15598
= 15599 0
+ 15377 0
s 15601
+ 15379 8
s 15603
= 15604 0
+ 15377 209
+ 15379 9
= 15607 14520
refl 15606
law 15609
subst 15608 15377 237 15387 15610
= 0 15607
addS 15377 0
law 15613
subst 15612 15606 15602 15614 15610
subst 15605 15606 15570 15611 15615
= 15599 209
+ 15593 0
+ 301 8
= 15618 15619
+ 10773 0
+ 543 8
= 15621 15622
all 15623
spec 32 65 1397
spec 15624 0 15625
spec 15620 8 15626
refl 15597
law 15628
subst 15617 15596 15601 15627 15629
subst 15600 15602 15570 15616 15630
addS 66 8
law 15632
subst 15595 15597 15570 15631 15633
= 15590 14524
subst 15635 64 66 1397 13847
subst 15591 15592 15570 15634 15636
mulS 9 0
law 15638
subst 15589 13845 15570 15637 15639
intro 15640
gen 15641
mp 15573 15587 15642
gen 15643
mp 69 15568 15644
intro 15645
* 57 209
= 15647 209
imp 62 15648
all 15649
ind 62
mul0 57
law 15652
mp 5195 15651 15653
* 57 9
= 15655 0
= 5026 0
s 2981
s 5030
= 15659 0
s 61
s 2737
= 15662 209
refl 15661
law 15664
subst 15663 61 0 1397 15665
= 15659 209
add0 61
law 15668
refl 15658
law 15670
subst 15667 2981 61 15669 15671
subst 15660 15661 209 15666 15672
addS 61 1
law 15674
subst 15657 15658 209 15673 15675
mulS 57 0
law 15677
subst 15656 2983 209 15676 15678
intro 15679
gen 15680
mp 15650 15654 15681
mp 63 15646 15682
intro 15683
= 5014 0
+ 51 0
+ 4917 8
= 15687 0
= 15687 16
refl 15686
law 15690
subst 15689 51 1 4923 15691
subst 15688 5 0 8508 15692
mulS 0 1
law 15694
subst 15685 15686 0 15693 15695
gen 15696
mp 60 15684 15697
intro 15698
* 1 209
= 15700 1
imp 55 15701
all 15702
ind 55
mul0 1
law 15705
mp 5379 15704 15706
* 1 9
= 15708 0
= 5129 0
add0 54
law 15711
subst 15710 54 1 1397 15712
mulS 1 0
law 15714
subst 15709 3216 1 15713 15715
intro 15716
gen 15717
mp 15703 15707 15718
mp 56 15699 15719
intro 15720
gen 4923
mp 53 15721 15722
intro 15723
= 129 28
imp 15725 13951
= 144 11
imp 15727 3766
all 15728
spec 43 20 1397
spec 15729 8 15730
spec 15726 0 15731
= 151 0
spec 17 8 8523
subst 4352 16 11 15734 1397
subst 15733 45 11 15735 12588
mp 39 15732 15736
intro 15737
gen 15738
gen 15739
gen 15740
mp 50 15724 15741
intro 15742
+ 20 209
= 15744 14260
imp 15745 40
imp 41 15746
all 15747
= 3784 2
imp 15749 120
ind 41
subst 15304 2 0 3463 1397
subst 616 3784 0 15752 14537
intro 15753
mp 15750 15751 15754
= 14600 12
inj 28 11
law 15757
+ 128 9
= 15759 0
subst 15760 14260 12 14278 1397
= 0 15759
addS 20 0
law 15763
refl 15744
law 15765
subst 15762 15744 14600 15764 15766
subst 14603 15744 12 15761 15767
mp 15756 15758 15768
mp 39 1397 15769
intro 15770
intro 15771
gen 15772
mp 15748 15755 15773
gen 15774
gen 15775
mp 44 15743 15776
intro 15777
+ 128 21
= 15779 0
+ 935 8
= 15781 0
+ 8545 0
+ 8546 0
+ 20 129
= 15784 15785
spec 14728 20 14729
spec 15786 0 15787
= 15781 16
spec 12586 8 12587
refl 22
law 15791
subst 15789 21 8545 15790 15792
subst 15782 15783 34 15788 15793
= 0 15781
+ 935 0
+ 128 28
= 15796 15797
= 13037 14197
all 15799
spec 26 20 1397
spec 15800 8 15801
spec 15798 0 15802
subst 15795 22 23 15803 15792
subst 15780 22 34 15794 15804
gen 15805
gen 15806
gen 15807
mp 38 15778 15808
intro 15809
+ 20 16
+ 151 20
= 0 15812
spec 15800 0 15801
spec 14727 8 15814
refl 29
law 15816
subst 15813 29 15811 15815 15817
= 15779 129
refl 23
law 15820
subst 15819 11 16 13008 15821
subst 15780 15811 29 15818 15822
subst 15782 23 29 15823 15803
gen 15824
gen 15825
gen 15826
mp 33 15810 15827
intro 15828
+ 21 209
+ 20 14260
= 15830 15831
imp 24 15832
all 15833
+ 11 1
+ 8 2
= 15835 15836
ind 24
+ 21 1
= 15839 0
= 21 28
= 0 3784
refl 2
law 15843
subst 15842 2 0 3463 15844
refl 11
law 15846
subst 15841 0 2 15845 15847
add0 11
law 15849
subst 15840 11 15836 15848 15850
mp 15837 15838 15851
+ 935 9
= 15853 0
s 22
s 15781
= 15856 0
s 23
s 15779
= 15859 0
+ 20 12
+ 128 14273
= 15862 129
refl 15861
law 15864
subst 15863 12 14260 14281 15865
= 0 15862
addS 20 11
law 15868
subst 15867 15861 15858 15869 15865
subst 15860 15861 15831 15866 15870
= 15856 209
refl 15855
law 15873
subst 15872 22 23 1397 15874
subst 15857 15858 15831 15871 15875
addS 21 0
law 15877
subst 15854 15855 15831 15876 15878
intro 15879
gen 15880
mp 15834 15852 15881
gen 15882
gen 15883
mp 27 15829 15884
intro 15885
+ 209 8
= 14260 15887
imp 17 15888
all 15889
= 2 5
ind 17
= 0 3778
refl 5
law 15894
subst 15893 5 0 8508 15895
subst 15302 0 5 15896 3463
mp 15891 15892 15897
s 16
+ 9 20
= 0 15900
spec 14 0 1397
spec 13 8 15902
refl 15887
law 15904
subst 15901 15887 15899 15903 15905
= 14273 209
refl 12
law 15908
subst 15907 11 16 1397 15909
subst 14274 15899 15887 15906 15910
subst 14531 12 15887 15911 14278
intro 15912
gen 15913
mp 15890 15898 15914
gen 15915
mp 19 15886 15916
intro 15917
+ 9 209
s 14260
= 15919 15920
imp 13 15921
all 15922
+ 209 1
= 15924 8528
ind 13
+ 9 1
= 15927 0
subst 14473 0 2 15845 14495
add0 209
law 15930
subst 15928 209 8528 15929 15931
mp 15925 15926 15932
+ 184 9
= 15934 0
s 10
s 14532
= 15937 0
s 12
s 14273
= 15940 209
refl 15939
law 15942
subst 15941 12 14260 14281 15943
= 15937 209
refl 15936
law 15946
subst 15945 10 12 1397 15947
subst 15938 15939 15920 15944 15948
addS 9 0
law 15950
subst 15935 15936 15920 15949 15951
intro 15952
gen 15953
mp 15923 15933 15954
gen 15955
mp 15 15918 15956
intro 15957
+ 1 209
= 15959 209
imp 6 15960
all 15961
ind 6
mp 3117 15963 3469
+ 1 9
= 15965 0
s 5
s 3778
= 15968 209
refl 15967
law 15970
subst 15969 5 0 1397 15971
addS 1 0
law 15973
subst 15966 15967 209 15972 15974
intro 15975
gen 15976
mp 15962 15964 15977
mp 7 15958 15978
intro 15979
gen 3463
mp 4 15980 15981"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 17
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 17 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 + n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n2 + n3)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → (n12 = (Nat.succ 0))))) → (((((∀ n12 : Nat, (((n8 * n12) = n6) → False)) → False) → (((((∀ n12 : Nat, (((n8 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = (n9 * n7)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n9 * n7)) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n4 + n5))) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n4 + n5))) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = (n8 * n11)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → (((∀ n7 : Nat, ((((n2 * n1) + n7) = (n0 * n3)) → False)) → False) → (((((n4 * n1) * n3) + ((n2 * n1) * n6)) = (((n5 * n1) * n3) + ((n0 * n3) * n6))) → ((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1))) → False)) → False) → (((n0 = 0) → ((n1 = (Nat.succ 0)) → False)) → False))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 + n1))) → ((∃ n13 : Nat, ((n12 * n13) = n6)) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n2 + n3))) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (n12 = (Nat.succ 0))))) → (((∃ n12 : Nat, ((n8 * n12) = n6)) ∧ ((∃ n12 : Nat, ((n8 * n12) = n7)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n6)) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (∃ n13 : Nat, ((n12 * n13) = n8))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = n8)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = n8)) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = (n9 * n7))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = (n9 * n7))) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n4 + n5)))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n9 * n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n4 + n5)))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n9 * n7)))) → (∃ n13 : Nat, ((n12 * n13) = (n8 * n11)))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → ((∃ n7 : Nat, (((n2 * n1) + n7) = (n0 * n3))) → (((((n4 * n1) * n3) + ((n2 * n1) * n6)) = (((n5 * n1) * n3) + ((n0 * n3) * n6))) → (∃ n7 : Nat, ((n5 + n7) = n4))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1)))) → ((n0 = 0) ∧ (n1 = (Nat.succ 0))))))))) :=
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
