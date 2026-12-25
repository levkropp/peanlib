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
= 80 89
imp 171 5
all 172
imp 173 5
* 92 89
= 175 33
= 94 57
= 57 14
= 0 14
imp 178 179
s 0
+ 181 1
= 182 39
imp 183 5
all 184
imp 185 5
* 33 93
+ 187 1
= 188 39
imp 189 5
imp 186 190
imp 191 5
imp 192 5
all 193
imp 194 5
imp 84 195
imp 196 5
imp 180 197
imp 198 5
= 93 14
= 1 14
imp 200 201
= 182 92
imp 203 5
all 204
imp 205 5
* 89 0
+ 207 1
= 208 92
imp 209 5
imp 206 210
imp 211 5
imp 212 5
all 213
imp 214 5
imp 174 215
imp 216 5
imp 202 217
imp 218 5
= 0 1
imp 219 220
imp 199 221
imp 177 222
imp 176 223
imp 174 224
imp 88 225
all 226
all 227
all 228
all 229
all 230
all 231
all 232
imp 179 201
= 80 93
imp 235 5
all 236
imp 237 5
= 182 89
imp 239 5
all 240
imp 241 5
* 93 0
+ 243 1
= 244 89
imp 245 5
imp 242 246
imp 247 5
imp 248 5
all 249
imp 250 5
imp 238 251
imp 252 5
imp 234 253
imp 254 5
= 0 15
= 1 93
imp 256 257
imp 255 258
all 259
all 260
all 261
imp 262 5
imp 233 263
imp 264 5
imp 265 5
imp 170 266
imp 267 5"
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
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 62 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 8
imp 97 92
all 98
imp 99 92
all 100
= 62 1
imp 102 92
all 103
imp 104 92
all 105
= 11 8
imp 107 92
all 108
imp 109 92
all 110
= 5 8
imp 112 92
all 113
imp 114 92
all 115
= 8 0
= 28 8
imp 118 92
all 119
imp 120 92
imp 117 121
all 122
all 123
v n3
+ 125 0
= 126 20
imp 127 92
all 128
imp 129 92
= 126 8
imp 131 92
all 132
imp 133 92
imp 121 134
imp 130 135
all 136
all 137
all 138
v n4
+ 140 0
= 141 125
imp 142 92
all 143
imp 144 92
+ 140 20
+ 146 0
+ 125 8
= 147 148
imp 149 92
all 150
imp 151 92
imp 121 152
imp 145 153
all 154
all 155
all 156
all 157
* 140 20
+ 159 0
* 125 8
= 160 161
imp 162 92
all 163
imp 164 92
imp 121 165
imp 145 166
all 167
all 168
all 169
all 170
+ 148 0
= 172 21
imp 173 92
all 174
imp 175 92
imp 176 130
all 177
all 178
all 179
s 20
+ 181 0
= 182 9
imp 183 92
all 184
imp 185 92
imp 121 186
all 187
all 188
= 10 8
imp 190 92
all 191
imp 192 92
imp 193 92
all 194
= 182 8
imp 196 92
all 197
imp 198 92
imp 117 92
imp 199 200
all 201
all 202
= 0 1
imp 204 92
s 0
= 8 206
imp 207 92
all 208
imp 209 92
imp 205 210
all 211
imp 121 92
= 11 20
imp 214 92
all 215
imp 216 92
imp 213 217
all 218
all 219
imp 200 199
imp 121 221
all 222
all 223
imp 217 117
imp 121 225
all 226
all 227
= 11 1
imp 229 204
all 230
all 231
* 20 206
* 8 206
= 233 234
imp 235 40
imp 130 236
all 237
all 238
all 239
all 236
all 241
all 242
imp 229 92
all 244
imp 245 92
imp 246 204
all 247
= 62 20
imp 249 92
all 250
imp 251 92
imp 252 252
imp 105 253
all 254
imp 255 92
imp 95 256
imp 257 92
imp 258 92
imp 105 259
imp 260 92
all 261
+ 54 0
= 263 8
imp 264 92
all 265
imp 266 92
imp 267 210
all 268
= 263 9
imp 270 92
all 271
imp 272 92
all 273
s 125
= 10 275
imp 276 92
all 277
imp 278 92
* 275 0
+ 280 8
= 281 20
imp 282 92
all 283
imp 284 92
imp 285 92
imp 279 286
imp 287 92
imp 288 92
all 289
imp 290 92
all 291
all 292
= 10 125
imp 294 92
all 295
imp 296 92
+ 72 0
= 298 125
imp 299 92
imp 297 300
imp 301 92
imp 302 92
all 303
imp 304 92
imp 305 92
all 306
imp 307 92
imp 267 308
all 309
all 310
= 20 1
= 0 125
imp 312 313
= 263 125
imp 315 92
all 316
imp 317 92
* 125 0
+ 319 8
= 320 140
imp 321 92
all 322
imp 323 92
imp 324 92
imp 297 325
imp 326 92
imp 318 327
imp 328 92
imp 314 329
imp 330 92
imp 302 331
all 332
all 333
all 334
all 335
= 8 1
= 0 20
imp 337 338
= 263 20
imp 340 92
all 341
imp 342 92
= 10 20
imp 344 92
all 345
imp 346 92
+ 73 8
= 348 125
imp 349 92
all 350
imp 351 92
imp 352 92
imp 347 353
imp 354 92
imp 343 355
imp 356 92
imp 339 357
imp 358 92
imp 359 92
all 360
imp 361 92
all 362
all 363
imp 186 121
all 365
all 366
= 62 125
imp 368 92
all 369
imp 370 92
= 62 140
imp 372 92
all 373
imp 374 92
imp 371 252
imp 375 376
all 377
imp 378 92
imp 252 379
imp 380 92
imp 381 92
imp 371 382
imp 383 92
imp 375 252
imp 371 385
all 386
imp 387 92
imp 371 388
imp 389 92
imp 390 92
imp 252 391
imp 392 92
imp 384 393
all 394
all 395
all 396
= 319 20
imp 398 92
all 399
imp 400 92
= 319 21
imp 402 92
all 403
imp 404 92
= 319 8
imp 406 92
all 407
imp 408 92
imp 405 409
imp 401 410
all 411
all 412
all 413
imp 405 401
imp 409 415
all 416
all 417
all 418
+ 20 161
+ 1 319
= 420 421
imp 422 92
all 423
imp 424 92
imp 425 92
all 426
imp 427 92
= 73 8
imp 429 92
all 430
imp 431 92
imp 428 432
all 433
all 434
v n5
* 436 8
+ 140 437
* 436 0
+ 125 439
= 438 440
imp 441 92
all 442
imp 443 92
imp 444 92
all 445
imp 446 92
+ 125 437
+ 20 439
= 448 449
imp 450 92
all 451
imp 452 92
imp 453 92
all 454
imp 455 92
= 438 449
imp 457 92
all 458
imp 459 92
imp 460 92
all 461
imp 462 92
imp 456 463
imp 447 464
all 465
all 466
all 467
all 468
* 140 8
+ 125 470
* 140 0
+ 20 472
= 471 473
imp 474 92
all 475
imp 476 92
imp 477 92
all 478
imp 479 92
+ 20 470
+ 125 472
= 481 482
imp 483 92
all 484
imp 485 92
imp 486 92
all 487
imp 488 92
imp 480 489
all 490
all 491
all 492
= 472 125
imp 494 92
all 495
imp 496 92
imp 480 456
imp 497 498
all 499
all 500
all 501
all 502
imp 432 428
all 504
all 505
= 62 436
imp 507 92
all 508
imp 509 92
imp 510 252
imp 375 511
all 512
imp 513 92
imp 375 514
imp 515 92
imp 516 92
imp 371 517
imp 518 92
imp 371 511
all 520
imp 521 92
imp 375 522
imp 523 92
imp 524 92
imp 252 525
imp 526 92
imp 519 527
imp 447 528
all 529
all 530
all 531
all 532
imp 312 337
= 10 140
imp 535 92
all 536
imp 537 92
* 125 20
+ 539 0
= 540 140
imp 541 92
imp 538 542
imp 543 92
imp 544 92
all 545
imp 546 92
imp 318 547
imp 548 92
imp 534 549
imp 550 92
imp 302 551
all 552
all 553
all 554
all 555
imp 337 204
imp 343 305
imp 558 92
imp 557 559
imp 560 92
imp 561 92
all 562
imp 563 92
all 564
all 565
imp 213 347
all 567
all 568
s 140
+ 570 0
s 436
= 571 572
imp 573 92
all 574
imp 575 92
* 570 8
+ 577 125
= 578 436
* 570 0
+ 580 20
= 581 436
imp 582 217
imp 579 583
imp 576 584
all 585
all 586
all 587
all 588
all 589
all 590
+ 275 0
= 592 436
imp 593 92
all 594
imp 595 92
* 140 125
+ 597 20
= 598 436
imp 599 92
imp 596 600
imp 601 92
= 10 436
imp 603 92
all 604
imp 605 92
+ 470 0
= 607 436
imp 608 92
imp 606 609
imp 610 92
= 125 8
= 20 0
imp 613 92
imp 612 614
imp 615 92
imp 611 616
imp 602 617
all 618
all 619
all 620
all 621
all 622
all 623
imp 331 302
imp 551 625
imp 318 626
all 627
all 628
all 629
all 630
imp 331 299
imp 551 632
all 633
all 634
all 635
all 636
+ 140 319
= 420 638
imp 639 92
all 640
imp 641 92
imp 642 92
all 643
imp 644 92
imp 359 645
all 646
all 647
all 648
= 125 1
= 8 20
imp 650 651
= 263 140
imp 653 92
all 654
imp 655 92
= 182 140
imp 657 92
all 658
imp 659 92
+ 472 20
= 661 125
imp 662 92
all 663
imp 664 92
imp 665 92
imp 660 666
imp 667 92
imp 656 668
imp 669 92
imp 652 670
imp 671 92
imp 510 385
all 673
imp 674 92
imp 371 675
imp 676 92
imp 677 92
imp 375 678
imp 679 92
imp 527 680
imp 672 681
all 682
all 683
all 684
all 685
= 28 125
imp 687 92
all 688
imp 689 92
imp 384 92
all 691
imp 692 92
imp 690 693
all 694
all 695
all 696
all 693
all 698
imp 432 409
imp 401 700
all 701
all 702
all 703
* 539 0
= 705 161
imp 706 92
all 707
imp 708 92
imp 432 709
all 710
all 711
all 712
imp 312 92
imp 709 432
imp 714 715
all 716
all 717
all 718
= 319 436
imp 720 92
all 721
imp 722 92
= 319 140
imp 724 92
all 725
imp 726 92
v n6
= 62 728
imp 729 92
all 730
imp 731 92
imp 510 375
imp 732 733
all 734
imp 735 92
imp 727 736
imp 737 92
imp 738 92
imp 723 739
imp 740 92
* 20 436
= 62 742
imp 743 92
all 744
imp 745 92
* 20 140
= 62 747
imp 748 92
all 749
imp 750 92
* 20 125
= 62 752
imp 753 92
all 754
imp 755 92
imp 751 756
imp 746 757
imp 741 758
all 759
all 760
all 761
all 762
all 763
imp 117 432
all 765
all 766
= 0 54
imp 252 768
imp 371 769
all 770
= 58 20
imp 772 92
all 773
imp 774 92
= 62 54
imp 776 92
all 777
imp 778 92
imp 252 779
imp 371 780
all 781
imp 782 92
imp 100 783
imp 784 92
imp 785 92
imp 775 786
imp 787 92
imp 771 788
all 789
all 790
= 319 72
imp 792 92
all 793
imp 794 92
imp 401 795
all 796
all 797
all 798
imp 371 768
imp 252 800
all 801
= 62 539
imp 803 92
all 804
imp 805 92
imp 806 371
imp 371 806
imp 808 92
imp 807 809
imp 810 92
imp 802 811
all 812
all 813
all 814
imp 375 768
imp 252 816
all 817
imp 806 252
imp 252 806
imp 820 92
imp 819 821
imp 822 92
imp 818 823
all 824
all 825
all 826
imp 375 769
all 828
imp 771 829
imp 401 830
all 831
all 832
all 833
imp 771 802
all 835
all 836
= 28 72
imp 838 92
all 839
imp 840 92
imp 267 841
all 842
all 843
imp 205 121
imp 432 845
all 846
all 847
= 51 8
imp 849 92
all 850
imp 851 92
imp 852 204
all 853
imp 252 117
imp 432 855
all 856
all 857
imp 779 768
all 859
imp 510 800
all 861
imp 829 862
imp 432 863
imp 497 864
all 865
all 866
all 867
all 868
= 73 140
imp 870 92
all 871
imp 872 92
= 73 125
imp 874 92
all 875
imp 876 92
imp 375 371
imp 510 878
all 879
imp 880 92
imp 877 881
imp 882 92
imp 883 92
imp 873 884
imp 885 92
* 8 20
* 887 0
* 8 140
= 888 889
imp 890 92
all 891
imp 892 92
* 8 125
= 888 894
imp 895 92
all 896
imp 897 92
all 758
imp 899 92
imp 898 900
imp 901 92
imp 902 92
imp 893 903
imp 904 92
imp 886 905
all 906
all 907
all 908
all 909
= 263 72
imp 911 92
all 912
imp 913 92
imp 267 914
imp 343 915
all 916
all 917
+ 125 20
= 919 11
imp 613 920
imp 612 921
all 922
all 923
all 924
all 925
= 206 263
all 927
* 1 20
+ 929 0
= 8 930
imp 117 931
all 932
all 933
all 934
+ 728 436
= 936 20
+ 140 125
= 938 8
* 728 0
+ 940 140
+ 439 125
+ 941 942
= 943 348
imp 939 944
imp 937 945
all 946
all 947
all 948
all 949
all 950
all 951
all 952
= 571 125
imp 954 92
all 955
imp 956 92
s 159
+ 958 0
= 959 161
imp 960 92
all 961
imp 962 92
imp 121 963
imp 343 964
imp 957 965
all 966
all 967
all 968
all 969
imp 312 204
+ 161 0
= 972 140
imp 973 92
imp 538 974
imp 975 92
imp 976 92
all 977
imp 978 92
imp 318 979
imp 980 92
imp 971 981
imp 982 92
imp 983 117
imp 551 984
all 985
all 986
all 987
all 988
all 300
imp 990 92
imp 561 991
all 992
all 993
all 994
s 146
+ 996 0
= 997 148
imp 998 92
all 999
imp 1000 92
imp 121 1001
imp 957 1002
all 1003
all 1004
all 1005
all 1006
* 20 9
= 592 1008
imp 1009 92
all 1010
imp 1011 92
imp 561 1012
imp 343 1013
all 1014
all 1015
all 1016
imp 199 92
imp 1018 217
all 1019
all 1020
= 62 597
imp 1022 92
all 1023
imp 1024 92
imp 1025 769
all 1026
imp 771 1027
imp 829 1028
all 1029
all 1030
all 1031
imp 375 800
all 1033
imp 510 769
all 1035
* 436 140
= 62 1037
imp 1038 92
all 1039
imp 1040 92
imp 806 768
imp 1041 1042
all 1043
imp 829 1044
imp 1036 1045
imp 1034 1046
imp 862 1047
all 1048
all 1049
all 1050
all 1051
= 72 140
imp 874 771
imp 1053 1054
imp 318 1055
imp 741 1056
all 1057
all 1058
all 1059
all 1060
all 1061
= 263 436
imp 1063 92
all 1064
imp 1065 92
= 597 728
= 159 436
= 436 1
imp 1069 337
= 263 728
imp 1071 92
all 1072
imp 1073 92
v n7
= 10 1075
imp 1076 92
all 1077
imp 1078 92
* 728 20
+ 1080 0
= 1081 1075
imp 1082 92
imp 1079 1083
imp 1084 92
imp 1085 92
all 1086
imp 1087 92
imp 1074 1088
imp 1089 92
imp 1070 1090
imp 1091 92
imp 1092 984
imp 1068 1093
imp 1067 1094
imp 318 1095
imp 1066 1096
all 1097
all 1098
all 1099
all 1100
all 1101
all 1102
all 1103
= 8 54
imp 1105 338
imp 561 1106
all 1107
all 1108
all 1109
imp 1110 92
imp 1104 1111
imp 1112 92
v n11
= 62 1114
imp 1115 92
all 1116
imp 1117 92
v n9
= 62 1119
imp 1120 92
all 1121
imp 1122 92
imp 1123 768
imp 1118 1124
all 1125
v n10
= 62 1127
imp 1128 92
all 1129
imp 1130 92
v n8
= 62 1132
imp 1133 92
all 1134
imp 1135 92
imp 1136 768
imp 1131 1137
all 1138
= 940 1127
imp 1140 92
all 1141
imp 1142 92
= 940 1075
imp 1144 92
all 1145
imp 1146 92
= 62 1075
imp 1148 92
all 1149
imp 1150 92
imp 1136 1151
imp 1118 1152
all 1153
imp 1154 92
imp 1147 1155
imp 1156 92
imp 1157 92
imp 1143 1158
imp 1159 92
= 439 1119
imp 1161 92
all 1162
imp 1163 92
= 439 1132
imp 1165 92
all 1166
imp 1167 92
imp 1123 732
imp 1131 1169
all 1170
imp 1171 92
imp 1168 1172
imp 1173 92
imp 1174 92
imp 1164 1175
imp 1176 92
* 436 125
= 1178 1119
= 159 1132
= 470 1075
= 439 728
* 728 436
* 1183 0
* 1127 1119
= 1184 1185
imp 1186 92
all 1187
imp 1188 92
* 1132 1075
= 1184 1190
imp 1191 92
all 1192
imp 1193 92
* 1114 1127
= 62 1195
imp 1196 92
all 1197
imp 1198 92
* 1119 1132
= 62 1200
imp 1201 92
all 1202
imp 1203 92
* 1075 728
= 62 1205
imp 1206 92
all 1207
imp 1208 92
imp 1204 1209
imp 1199 1210
all 1211
imp 1212 92
imp 1194 1213
imp 1214 92
imp 1215 92
imp 1189 1216
imp 1217 92
imp 1218 92
imp 1044 1219
imp 1220 92
imp 1182 1221
imp 1181 1222
imp 1180 1223
imp 1179 1224
imp 1066 1225
imp 1074 1226
imp 1177 1227
imp 1160 1228
imp 1139 1229
imp 1126 1230
all 1231
all 1232
all 1233
all 1234
all 1235
all 1236
all 1237
all 1238
all 1239
all 1240
hyp
imp 732 816
all 1243
imp 510 816
all 1245
imp 732 769
all 1247
= 62 1183
imp 1249 92
all 1250
imp 1251 92
= 62 159
imp 1253 92
all 1254
imp 1255 92
imp 1256 768
imp 1252 1257
all 1258
imp 1036 1259
imp 1248 1260
imp 1246 1261
imp 1244 1262
imp 1151 800
all 1264
imp 732 800
all 1266
imp 1151 769
all 1268
imp 1209 1042
all 1270
imp 1248 1271
imp 1269 1272
imp 1267 1273
imp 1265 1274
all 1275
imp 1136 800
all 1277
imp 1136 769
all 1279
* 1132 140
= 62 1281
imp 1282 92
all 1283
imp 1284 92
imp 1285 1042
all 1286
imp 829 1287
imp 1280 1288
imp 1034 1289
imp 1278 1290
all 1291
all 1292
spec 1051 125 1242
spec 1293 20 1294
spec 1276 8 1295
spec 1263 0 1296
= 73 1132
imp 1298 92
all 1299
imp 1300 92
= 472 1127
imp 1302 92
all 1303
imp 1304 92
= 439 1114
imp 1306 92
all 1307
imp 1308 92
v n12
= 62 1310
imp 1311 92
all 1312
imp 1313 92
imp 1314 769
all 1315
imp 1316 1244
imp 409 1317
imp 1309 1318
= 940 1310
imp 1320 92
all 1321
imp 1322 92
v n13
= 62 1324
imp 1325 92
all 1326
imp 1327 92
imp 1328 769
all 1329
imp 1330 1265
imp 432 1331
imp 1323 1332
all 1333
* 1075 0
= 1335 125
imp 1336 92
all 1337
imp 1338 92
imp 829 1278
imp 432 1340
imp 1339 1341
all 1342
all 1343
spec 868 125 1242
spec 1344 1119 1345
spec 1334 8 1346
spec 1319 1075 1347
* 125 436
= 1349 1119
spec 1303 436 1242
* 140 728
= 1352 0
* 728 140
= 0 1354
* 0 728
= 940 1356
spec 69 436 1242
spec 1357 125 1358
refl 1178
law 1360
subst 1355 1178 1349 1359 1361
subst 1353 1178 1119 1242 1362
mp 1350 1351 1363
intro 1364
mp 1305 1348 1365
= 889 1075
spec 1299 140 1242
= 742 0
* 436 20
= 0 1370
* 0 436
= 439 1372
spec 69 140 1242
spec 1373 8 1374
refl 470
law 1376
subst 1371 470 889 1375 1377
subst 1369 470 1075 1242 1378
mp 1367 1368 1379
intro 1380
mp 1301 1366 1381
mp 1126 1382 1242
mp 862 1297 1383
= 940 1119
imp 1385 92
all 1386
imp 1387 92
imp 1131 1151
imp 1118 1389
all 1390
imp 1391 92
imp 1388 1392
imp 1393 92
imp 1394 92
imp 1143 1395
imp 1396 92
imp 1165 1036
imp 1179 1398
imp 1074 1399
imp 1397 1400
= 1335 1114
imp 1402 92
all 1403
imp 1404 92
= 1335 1127
imp 1406 92
all 1407
imp 1408 92
imp 1118 1136
imp 1314 1410
all 1411
imp 1412 92
imp 1409 1413
imp 1414 92
imp 1415 92
imp 1405 1416
imp 1417 92
= 263 1075
imp 1419 92
all 1420
imp 1421 92
* 728 8
= 1423 1127
imp 1385 771
imp 1424 1425
imp 1422 1426
imp 1418 1427
all 1428
= 319 1310
imp 1430 92
all 1431
imp 1432 92
= 319 1114
imp 1434 92
all 1435
imp 1436 92
imp 1314 375
imp 1328 1438
all 1439
imp 1440 92
imp 1437 1441
imp 1442 92
imp 1443 92
imp 1433 1444
imp 1445 92
= 72 1114
= 73 1127
imp 1448 771
imp 1447 1449
imp 318 1450
imp 1446 1451
all 1452
all 1453
= 319 1324
imp 1455 92
all 1456
imp 1457 92
v n14
= 62 1459
imp 1460 92
all 1461
imp 1462 92
imp 1463 733
all 1464
imp 1465 92
imp 727 1466
imp 1467 92
imp 1468 92
imp 1458 1469
imp 1470 92
= 72 1310
imp 1472 1054
imp 318 1473
imp 1471 1474
all 1475
all 1476
all 1477
spec 1061 1132 1242
spec 1478 1075 1479
spec 1454 140 1480
spec 1429 20 1481
spec 1401 8 1482
mp 1177 1483 1242
mp 1066 1484 1242
mp 1180 1485 1242
mp 1181 1486 1242
mp 1034 1384 1487
= 1335 1132
imp 1489 92
all 1490
imp 1491 92
imp 1123 1136
imp 1314 1493
all 1494
imp 1495 92
imp 1492 1496
imp 1497 92
imp 1498 92
imp 1405 1499
imp 1500 92
= 1354 1127
imp 1144 1248
imp 1502 1503
imp 1422 1504
imp 1501 1505
* 1132 0
= 1507 1310
imp 1508 92
all 1509
imp 1510 92
= 1507 1119
imp 1512 92
all 1513
imp 1514 92
imp 1131 1123
imp 1328 1516
all 1517
imp 1518 92
imp 1515 1519
imp 1520 92
imp 1521 92
imp 1511 1522
imp 1523 92
= 263 1132
imp 1525 92
all 1526
imp 1527 92
* 1075 8
= 1529 1114
imp 1489 771
imp 1530 1531
imp 1528 1532
imp 1524 1533
all 1534
= 319 1127
imp 1536 92
all 1537
imp 1538 92
imp 1118 375
imp 1463 1540
all 1541
imp 1542 92
imp 1539 1543
imp 1544 92
imp 1545 92
imp 1458 1546
imp 1547 92
= 73 1119
imp 1549 771
imp 1472 1550
imp 318 1551
imp 1548 1552
all 1553
all 1554
= 319 1459
imp 1556 92
all 1557
imp 1558 92
v n15
= 62 1560
imp 1561 92
all 1562
imp 1563 92
imp 1564 733
all 1565
imp 1566 92
imp 727 1567
imp 1568 92
imp 1569 92
imp 1559 1570
imp 1571 92
= 72 1324
imp 1573 1054
imp 318 1574
imp 1572 1575
all 1576
all 1577
all 1578
spec 1061 1119 1242
spec 1579 728 1580
spec 1555 436 1581
spec 1535 125 1582
spec 1506 0 1583
mp 1160 1584 1242
mp 1074 1585 1242
mp 1179 1586 1242
mp 1182 1587 1242
mp 1036 1488 1588
= 319 1119
imp 1590 92
all 1591
imp 1592 92
imp 1118 769
all 1594
imp 1595 862
imp 432 1596
imp 1305 1597
imp 1316 1267
imp 432 1599
imp 1309 1600
all 1601
= 940 125
imp 1603 92
all 1604
imp 1605 92
imp 829 1265
imp 432 1607
imp 1606 1608
all 1609
all 1610
spec 868 20 1242
spec 1611 1132 1612
spec 1602 0 1613
spec 1598 728 1614
= 747 1132
spec 1591 140 1242
= 1349 0
= 0 1178
spec 1373 20 1374
refl 159
law 1621
subst 1619 159 747 1620 1622
subst 1618 159 1132 1242 1623
mp 1616 1617 1624
intro 1625
mp 1593 1615 1626
= 1372 728
spec 1149 436 1242
* 8 728
= 1630 0
= 0 1423
spec 1357 0 1358
refl 439
law 1634
subst 1632 439 1372 1633 1635
subst 1631 439 728 1242 1636
mp 1628 1629 1637
intro 1638
mp 1151 1627 1639
mp 1139 1640 1242
mp 829 1589 1641
mp 1044 1242 1642
* 1310 1114
= 62 1644
imp 1645 92
all 1646
imp 1647 92
= 62 1185
imp 1649 92
all 1650
imp 1651 92
imp 1652 252
imp 1648 1653
all 1654
imp 1655 92
imp 1204 1656
imp 1657 92
imp 1658 92
imp 1199 1659
imp 1660 92
* 1037 54
* 1183 54
= 1663 0
* 140 436
= 0 1183
spec 1357 140 1358
refl 1037
law 1668
subst 1666 1037 1665 1667 1669
* 1665 54
spec 56 1665 1242
= 1663 55
refl 1662
law 1674
subst 1673 1037 1665 1667 1675
subst 1664 1671 1665 1672 1676
subst 1664 1665 1037 1670 1677
* 1205 54
* 1679 0
= 1680 1195
imp 1681 92
all 1682
imp 1683 92
= 1680 8
imp 1685 92
all 1686
imp 1687 92
* 1190 54
= 62 1689
imp 1690 92
all 1691
imp 1692 92
imp 252 1693
imp 1648 1694
all 1695
imp 1696 92
imp 1688 1697
imp 1698 92
imp 1699 92
imp 1684 1700
imp 1701 92
* 1037 62
* 1183 72
= 1704 0
* 470 439
* 1370 1423
= 1707 0
* 1075 439
* 1132 1423
= 1710 1507
refl 1709
law 1712
subst 1711 439 728 1242 1713
* 0 1423
= 1707 1715
refl 1706
law 1717
subst 1716 470 1075 1242 1718
subst 1708 1709 1205 1714 1719
* 8 1665
* 0 1721
= 0 1707
* 889 1372
* 742 1630
= 1725 0
* 0 1665
* 8 1727
* 436 728
* 8 1729
* 20 1730
= 1731 0
* 67 1665
* 8 73
= 888 1734
spec 89 0 1242
spec 88 8 1736
spec 1735 1665 1737
* 62 1665
* 72 1729
* 0 1729
= 1740 1741
* 0 20
= 73 1743
spec 69 8 1242
spec 1744 0 1745
refl 1739
law 1747
subst 1742 62 67 1746 1748
= 0 1740
* 161 0
* 125 62
= 1751 1752
all 1753
spec 89 8 1242
spec 1754 0 1755
spec 87 1665 1756
subst 1750 1739 1728 1757 1748
subst 1732 1739 1733 1749 1758
subst 1732 1733 1722 1738 1759
* 140 1372
* 8 1761
* 436 1630
* 20 1763
= 1764 73
= 1763 0
* 0 140
* 1767 436
* 8 436
* 1769 0
* 8 439
= 1770 1771
spec 88 140 1736
spec 1772 436 1773
* 472 436
* 437 728
= 1776 1356
spec 1373 0 1374
refl 1775
law 1779
subst 1777 472 1767 1778 1780
= 0 1776
* 437 0
* 436 62
= 1783 1784
* 1423 0
* 728 62
= 1786 1787
all 1788
spec 89 140 1242
spec 1789 0 1790
spec 1785 436 1791
subst 1782 1775 1761 1792 1780
subst 1766 1775 1768 1781 1793
subst 1766 1768 1727 1774 1794
refl 1762
law 1796
subst 1765 1761 1727 1795 1797
* 742 0
* 20 439
= 1799 1800
spec 1754 140 1755
spec 1801 1372 1802
subst 1726 1762 1728 1798 1803
subst 1726 1728 1722 1760 1804
* 889 439
* 742 1423
= 1807 1799
refl 1806
law 1809
subst 1808 439 1372 1633 1810
subst 1716 470 889 1375 1718
subst 1708 1806 1724 1811 1812
subst 1708 1724 1722 1805 1813
subst 1723 1706 1722 1814 1718
* 1665 67
* 1729 887
= 1817 0
* 0 1769
* 140 1819
* 20 728
* 8 1821
* 436 1822
= 1823 0
* 140 1769
* 0 1825
* 436 1821
* 8 1827
= 1828 62
= 1827 0
* 889 436
spec 1801 436 1802
* 470 436
* 1370 728
= 1834 1356
refl 1833
law 1836
subst 1835 470 889 1375 1837
= 0 1834
* 1370 0
* 436 73
= 1840 1841
spec 1789 8 1790
spec 1842 436 1843
subst 1839 1833 1825 1844 1837
subst 1830 1833 1831 1838 1845
subst 1830 1831 1721 1832 1846
refl 1826
law 1848
subst 1829 1825 1721 1847 1849
* 1767 1769
spec 1772 1769 1773
* 472 1769
* 437 1821
* 0 1821
= 1854 1855
refl 1853
law 1857
subst 1856 472 1767 1778 1858
= 0 1854
spec 1785 1769 1791
subst 1860 1853 1820 1861 1858
subst 1824 1853 1851 1859 1862
subst 1824 1851 1826 1852 1863
subst 1824 1826 1722 1850 1864
* 436 67
* 140 1866
* 728 887
* 436 1868
= 1869 439
= 1868 0
* 0 437
* 8 1080
= 1873 62
spec 1357 8 1358
refl 1872
law 1876
subst 1874 437 1769 1875 1877
* 1372 8
* 1630 0
* 8 940
= 1880 1881
spec 88 436 1736
spec 1882 8 1883
* 439 8
* 1423 20
= 1886 1743
refl 1885
law 1888
subst 1887 439 1372 1633 1889
= 0 1886
* 1529 0
* 1075 62
= 1892 1893
all 1894
spec 89 436 1242
spec 1895 0 1896
spec 1788 8 1897
subst 1891 1885 1866 1898 1889
subst 1871 1885 1879 1890 1899
subst 1871 1879 1872 1884 1900
subst 1871 1872 1819 1878 1901
refl 1867
law 1903
subst 1870 1866 1819 1902 1904
* 1729 0
* 436 940
= 1906 1907
spec 1789 436 1790
spec 1908 67 1909
subst 1818 1867 1820 1905 1910
subst 1818 1820 1722 1865 1911
* 1665 62
* 1729 72
= 1914 1906
refl 1913
law 1916
subst 1915 62 67 1746 1917
* 0 72
= 1704 1919
refl 1703
law 1921
subst 1920 1037 1665 1667 1922
subst 1705 1913 1816 1918 1923
subst 1705 1816 1722 1912 1924
subst 1705 1722 1706 1815 1925
subst 1705 1706 1205 1720 1926
* 1205 539
= 1680 1928
imp 1929 92
all 1930
imp 1931 92
* 1190 597
= 62 1933
imp 1934 92
all 1935
imp 1936 92
imp 1937 1693
imp 252 1938
all 1939
imp 1940 92
imp 1932 1941
imp 1942 92
imp 1943 92
imp 1688 1944
imp 1945 92
* 1037 539
* 1183 597
= 1948 0
* 1178 159
* 1354 1178
= 1951 0
* 1119 159
* 1127 1178
* 1127 0
= 1954 1955
refl 1953
law 1957
subst 1956 159 1132 1242 1958
* 0 1178
= 1951 1960
refl 1950
law 1962
subst 1961 1178 1119 1242 1963
subst 1952 1953 1200 1959 1964
* 125 1665
* 20 1966
= 0 1951
* 1349 747
* 1352 1349
= 1970 0
* 20 1665
* 125 1972
* 125 1729
* 140 1974
= 1975 0
* 752 1665
* 125 140
* 1978 0
* 125 472
= 1979 1980
* 470 0
* 140 62
= 1982 1983
all 1984
spec 89 20 1242
spec 1985 125 1986
spec 1981 1665 1987
* 539 1665
* 597 1729
= 1990 1741
= 472 1767
spec 69 125 1242
spec 1992 20 1993
refl 1989
law 1995
subst 1991 539 752 1994 1996
= 0 1990
* 597 0
* 140 319
= 1999 2000
all 1785
spec 89 125 1242
spec 2002 20 2003
spec 2001 1665 2004
subst 1998 1989 1973 2005 1996
subst 1976 1989 1977 1997 2006
subst 1976 1977 1967 1988 2007
* 436 747
* 125 2009
* 728 1349
* 140 2011
= 2012 472
= 2011 0
* 20 1037
* 125 1183
= 2016 319
refl 2015
law 2018
subst 2017 1037 1665 1667 2019
* 742 140
* 125 728
* 2022 0
* 125 940
= 2023 2024
spec 1985 436 1986
spec 2025 140 2026
* 1370 140
* 728 125
* 2029 436
= 2030 1372
spec 1357 20 1358
refl 2028
law 2033
subst 2031 1370 742 2032 2034
= 0 2030
* 2029 0
* 728 319
= 2037 2038
spec 1895 20 1896
spec 2039 140 2040
subst 2036 2028 2009 2041 2034
subst 2014 2028 2021 2035 2042
subst 2014 2021 2015 2027 2043
subst 2014 2015 1972 2020 2044
refl 2010
law 2046
subst 2013 2009 1972 2045 2047
* 1352 0
* 140 940
= 2049 2050
spec 2002 436 2003
spec 2051 747 2052
subst 1971 2010 1973 2048 2053
subst 1971 1973 1967 2008 2054
* 1349 159
* 1352 1178
= 2057 2049
refl 2056
law 2059
subst 2058 159 747 1620 2060
subst 1961 1178 1349 1359 1963
subst 1952 2056 1969 2061 2062
subst 1952 1969 1967 2055 2063
subst 1968 1950 1967 2064 1963
* 1665 752
* 1729 1978
= 2067 0
* 20 1349
* 140 2069
* 125 1352
* 436 2071
= 2072 0
* 140 1349
* 20 2074
* 436 1352
* 125 2076
= 2077 319
= 2076 0
* 1978 436
* 1665 0
* 140 439
= 2081 2082
spec 2002 140 2003
spec 2083 436 2084
* 597 436
* 1037 728
= 2087 1356
spec 1373 125 1374
refl 2086
law 2090
subst 2088 597 1978 2089 2091
= 0 2087
* 1037 0
* 436 472
= 2094 2095
spec 1789 125 1790
spec 2096 436 2097
subst 2093 2086 2074 2098 2091
subst 2079 2086 2080 2092 2099
subst 2079 2080 1966 2085 2100
refl 2075
law 2102
subst 2078 2074 1966 2101 2103
* 747 1349
* 1349 0
* 125 439
= 2106 2107
spec 1985 140 1986
spec 2108 1349 2109
* 159 1349
* 1178 1352
* 0 1352
= 2112 2113
refl 2111
law 2115
subst 2114 159 747 1620 2116
= 0 2112
* 1178 0
* 436 319
= 2119 2120
spec 1789 20 1790
spec 2121 1349 2122
subst 2118 2111 2070 2123 2116
subst 2073 2111 2105 2117 2124
subst 2073 2105 2075 2110 2125
subst 2073 2075 1967 2104 2126
* 436 752
* 140 2128
* 728 1978
* 436 2130
= 2131 439
= 2130 0
* 20 1178
* 125 1354
= 2135 319
refl 2134
law 2137
subst 2136 1178 1349 1359 2138
* 742 125
spec 2025 125 2026
* 1370 125
* 2029 140
= 2143 1767
refl 2142
law 2145
subst 2144 1370 742 2032 2146
= 0 2143
spec 2039 125 2040
subst 2148 2142 2128 2149 2146
subst 2133 2142 2140 2147 2150
subst 2133 2140 2134 2141 2151
subst 2133 2134 2069 2139 2152
refl 2129
law 2154
subst 2132 2128 2069 2153 2155
spec 1908 752 1909
subst 2068 2129 2070 2156 2157
subst 2068 2070 1967 2127 2158
* 1665 539
* 1729 597
= 2161 1906
refl 2160
law 2163
subst 2162 539 752 1994 2164
* 0 597
= 1948 2166
refl 1947
law 2168
subst 2167 1037 1665 1667 2169
subst 1949 2160 2066 2165 2170
subst 1949 2066 1967 2159 2171
subst 1949 1967 1950 2065 2172
subst 1949 1950 1200 1965 2173
= 58 597
imp 2175 92
all 2176
imp 2177 92
= 58 72
imp 2179 92
all 2180
imp 2181 92
imp 806 779
imp 1041 2183
all 2184
imp 2185 92
imp 2182 2186
imp 2187 92
imp 2188 92
imp 2178 2189
imp 2190 92
= 58 1037
imp 2192 92
all 2193
imp 2194 92
= 58 539
imp 2196 92
all 2197
imp 2198 92
imp 1025 779
imp 1252 2200
all 2201
imp 2202 92
imp 2199 2203
imp 2204 92
imp 2205 92
imp 2195 2206
imp 2207 92
* 8 54
* 2209 0
* 8 1037
= 2210 2211
imp 2212 92
all 2213
imp 2214 92
* 8 539
= 2210 2216
imp 2217 92
all 2218
imp 2219 92
* 20 1183
= 62 2221
imp 2222 92
all 2223
imp 2224 92
* 20 597
= 62 2226
imp 2227 92
all 2228
imp 2229 92
* 20 54
= 62 2231
imp 2232 92
all 2233
imp 2234 92
imp 2230 2235
imp 2225 2236
all 2237
imp 2238 92
imp 2220 2239
imp 2240 92
imp 2241 92
imp 2215 2242
imp 2243 92
imp 2208 2244
= 73 1183
imp 2246 92
all 2247
imp 2248 92
= 73 597
imp 2250 92
all 2251
imp 2252 92
imp 1041 371
imp 1209 2254
all 2255
imp 2256 92
imp 2253 2257
imp 2258 92
imp 2259 92
imp 2249 2260
imp 2261 92
* 8 1183
= 888 2263
imp 2264 92
all 2265
imp 2266 92
* 8 597
= 888 2268
imp 2269 92
all 2270
imp 2271 92
* 20 1205
= 62 2273
imp 2274 92
all 2275
imp 2276 92
= 62 2015
imp 2278 92
all 2279
imp 2280 92
imp 2281 756
imp 2277 2282
all 2283
imp 2284 92
imp 2272 2285
imp 2286 92
imp 2287 92
imp 2267 2288
imp 2289 92
imp 2262 2290
all 2291
= 73 1205
imp 2293 92
all 2294
imp 2295 92
= 62 1190
imp 2297 92
all 2298
imp 2299 92
imp 2300 878
all 2301
imp 2302 92
imp 877 2303
imp 2304 92
imp 2305 92
imp 2296 2306
imp 2307 92
* 8 1205
= 888 2309
imp 2310 92
all 2311
imp 2312 92
* 20 1190
= 62 2314
imp 2315 92
all 2316
imp 2317 92
imp 2318 757
all 2319
imp 2320 92
imp 898 2321
imp 2322 92
imp 2323 92
imp 2313 2324
imp 2325 92
imp 2308 2326
all 2327
all 2328
spec 909 539 1242
spec 2329 62 2330
spec 2292 54 2331
spec 2245 1037 2332
imp 1252 769
all 2334
imp 1252 780
all 2336
imp 2337 92
imp 100 2338
imp 2339 92
imp 2340 92
imp 2195 2341
imp 2342 92
imp 2335 2343
spec 790 539 1242
spec 2344 62 2345
mp 1044 2346 1642
mp 2191 2333 2347
subst 1946 1947 1200 2174 2348
subst 1702 1703 1205 1927 2349
subst 1661 1662 1037 1678 2350
mp 1218 1643 2351
intro 2352
intro 2353
intro 2354
intro 2355
intro 2356
intro 2357
intro 2358
intro 2359
intro 2360
intro 2361
intro 2362
gen 2363
gen 2364
gen 2365
gen 2366
gen 2367
gen 2368
gen 2369
gen 2370
gen 2371
gen 2372
mp 1241 1242 2373
imp 1069 204
+ 1423 0
= 2376 1075
imp 2377 92
imp 1079 2378
imp 2379 92
imp 2380 92
all 2381
imp 2382 92
imp 1074 2383
imp 2384 92
imp 2375 2385
imp 2386 92
= 728 1
imp 2388 312
= 10 1132
imp 2390 92
all 2391
imp 2392 92
* 1075 125
+ 2394 0
= 2395 1132
imp 2396 92
imp 2393 2397
imp 2398 92
imp 2399 92
all 2400
imp 2401 92
imp 1422 2402
imp 2403 92
imp 2389 2404
imp 2405 92
imp 2388 204
+ 1529 0
= 2408 1132
imp 2409 92
imp 2393 2410
imp 2411 92
imp 2412 92
all 2413
imp 2414 92
imp 1422 2415
imp 2416 92
imp 2407 2417
imp 2418 92
imp 2419 613
imp 2406 2420
= 1075 1
imp 2422 337
= 10 1119
imp 2424 92
all 2425
imp 2426 92
* 1132 20
+ 2428 0
= 2429 1119
imp 2430 92
imp 2427 2431
imp 2432 92
imp 2433 92
all 2434
imp 2435 92
imp 1528 2436
imp 2437 92
imp 2423 2438
imp 2439 92
imp 2422 204
* 1132 8
+ 2442 0
= 2443 1119
imp 2444 92
imp 2427 2445
imp 2446 92
imp 2447 92
all 2448
imp 2449 92
imp 1528 2450
imp 2451 92
imp 2441 2452
imp 2453 92
imp 2454 117
imp 2440 2455
all 2456
= 540 1127
imp 2458 92
imp 538 2459
imp 2460 92
imp 2461 92
all 2462
imp 2463 92
imp 318 2464
imp 2465 92
imp 534 2466
imp 2467 92
= 972 1127
imp 2469 92
imp 538 2470
imp 2471 92
imp 2472 92
all 2473
imp 2474 92
imp 318 2475
imp 2476 92
imp 971 2477
imp 2478 92
imp 2479 117
imp 2468 2480
all 2481
all 2482
spec 988 728 1242
spec 2483 436 2484
spec 2457 8 2485
spec 2421 0 2486
mp 1092 2487 1242
mp 2387 2488 1242
intro 2489
imp 267 205
+ 8 1
s 2492
+ 2493 0
= 2494 2492
imp 2495 92
all 2496
imp 2497 92
spec 194 2 1242
+ 54 8
+ 2500 0
= 2501 2492
imp 2502 92
all 2503
imp 2504 92
= 2494 2500
imp 2506 92
all 2507
imp 2508 92
+ 20 1
s 2510
+ 2511 0
+ 54 20
= 2512 2513
imp 2514 92
all 2515
imp 2516 92
+ 2513 0
= 2518 8
imp 2519 92
all 2520
imp 2521 92
= 2512 8
imp 2523 92
all 2524
imp 2525 92
imp 2522 2526
imp 2517 2527
+ 125 1
s 2529
+ 2530 0
= 2531 20
imp 2532 92
all 2533
imp 2534 92
= 2531 8
imp 2536 92
all 2537
imp 2538 92
imp 121 2539
imp 2535 2540
all 2541
s 2
spec 138 2543 1242
spec 2542 263 2544
spec 2528 2 2545
+ 2543 1
= 2547 263
spec 2507 1 1242
+ 2493 1
= 2550 0
+ 58 54
= 0 2500
= 2500 0
+ 51 54
+ 58 1
+ 2555 2556
+ 54 1
= 2558 54
+ 1 54
= 2560 54
= 2557 2552
imp 2559 2562
imp 2561 2563
= 2558 8
+ 58 8
= 2557 2566
imp 2565 2567
imp 2561 2568
all 2569
= 2560 20
= 2557 348
imp 2565 2572
imp 2571 2573
all 2574
all 2575
+ 54 125
= 2577 8
+ 58 125
+ 2555 2579
= 2580 348
imp 2578 2581
imp 2571 2582
all 2583
all 2584
all 2585
+ 51 140
+ 2587 2579
= 2588 348
imp 939 2589
imp 2571 2590
all 2591
all 2592
all 2593
all 2594
+ 1 436
= 2596 20
+ 2587 942
= 2598 348
imp 939 2599
imp 2597 2600
all 2601
all 2602
all 2603
all 2604
all 2605
spec 952 1 1242
spec 2606 54 2607
spec 2595 54 2608
spec 2586 1 2609
spec 2576 54 2610
spec 2570 54 2611
spec 2564 0 2612
spec 6 54 1242
mp 2561 2613 2614
spec 3 54 1242
mp 2559 2615 2616
= 0 2556
= 54 2555
* 1 8
+ 2620 54
= 54 2621
+ 2621 0
= 2500 2623
imp 117 2624
imp 2622 2625
= 54 8
= 2513 11
imp 613 2628
imp 2627 2629
all 2630
all 2631
spec 925 54 1242
spec 2632 0 2633
spec 2631 2555 2634
spec 2626 2556 2635
= 54 0
= 2558 0
+ 51 1
+ 2555 2639
+ 1 1
= 2641 1
= 2640 2555
imp 2559 2643
imp 2642 2644
+ 51 8
= 2640 2646
imp 2565 2647
imp 2642 2648
all 2649
= 2641 20
= 2640 348
imp 2565 2652
imp 2651 2653
all 2654
all 2655
+ 51 125
+ 2555 2657
= 2658 348
imp 2578 2659
imp 2651 2660
all 2661
all 2662
all 2663
+ 2587 2657
= 2665 348
imp 939 2666
imp 2651 2667
all 2668
all 2669
all 2670
all 2671
spec 2606 1 2607
spec 2672 54 2673
spec 2664 1 2674
spec 2656 1 2675
spec 2650 54 2676
spec 2645 0 2677
spec 3 1 1242
mp 2642 2678 2679
mp 2559 2680 2616
= 1 2639
= 1 0
= 2558 2623
imp 2683 2684
imp 2622 2685
= 2558 11
imp 2683 2687
imp 2627 2688
all 2689
spec 2632 1 2633
spec 2690 2555 2691
spec 2686 2639 2692
= 54 54
+ 2620 0
= 54 2695
imp 2637 2696
spec 934 0 1242
spec 933 54 2698
spec 2697 54 2699
refl 54
law 2701
mp 2694 2700 2702
mp 2619 2693 2703
= 1 1
= 1 2695
imp 2683 2706
spec 933 1 2698
spec 2707 1 2708
refl 1
law 2710
mp 2705 2709 2711
mp 2682 2704 2712
subst 2638 2640 2555 2681 2713
spec 927 1 1242
subst 2637 2558 2555 2714 2715
mp 2619 2636 2716
* 54 8
+ 2718 1
= 0 2719
= 2719 0
add0 0
law 2722
= 2719 2
spec 59 0 1242
refl 2556
law 2726
subst 2724 58 0 2725 2727
subst 2721 2 0 2723 2728
subst 2720 2556 0 2729 2727
mp 2618 2717 2730
subst 2554 2557 2552 2617 2731
refl 263
law 2733
subst 2553 263 2552 2732 2734
+ 2552 2639
= 2736 2552
imp 2559 2737
imp 2559 2738
= 2736 2566
imp 2565 2740
imp 2559 2741
all 2742
= 2558 20
= 2736 348
imp 2565 2745
imp 2744 2746
all 2747
all 2748
+ 2552 2657
= 2750 348
imp 2578 2751
imp 2744 2752
all 2753
all 2754
all 2755
+ 58 140
+ 2757 2657
= 2758 348
imp 939 2759
imp 2744 2760
all 2761
all 2762
all 2763
all 2764
+ 54 436
= 2766 20
+ 2757 942
= 2768 348
imp 939 2769
imp 2767 2770
all 2771
all 2772
all 2773
all 2774
all 2775
spec 952 54 1242
spec 2776 1 2777
spec 2765 54 2778
spec 2756 1 2779
spec 2749 54 2780
spec 2743 54 2781
spec 2739 0 2782
mp 2559 2783 2616
mp 2559 2784 2616
= 2543 2552
+ 2718 54
= 2493 2787
+ 2787 0
= 2550 2789
imp 2683 2790
imp 2788 2791
= 2511 8
+ 2511 1
= 2794 11
imp 2683 2795
imp 2793 2796
all 2797
= 2530 8
+ 2530 20
= 2800 11
imp 613 2801
imp 2799 2802
all 2803
all 2804
spec 925 2543 1242
spec 2805 1 2806
spec 2798 2552 2807
spec 2792 2639 2808
= 2493 0
+ 54 2
+ 54 2492
= 2812 0
= 2 2556
= 2492 0
= 2812 2623
imp 2815 2816
imp 2622 2817
= 2510 0
+ 54 2510
= 2820 11
imp 2819 2821
imp 2627 2822
all 2823
spec 2632 2 2633
spec 2824 2555 2825
spec 2818 2556 2826
mp 2619 2827 2703
+ 2556 2639
= 2829 2556
imp 2642 2830
imp 2559 2831
= 2641 8
= 2829 2566
imp 2833 2834
imp 2559 2835
all 2836
= 2829 348
imp 2833 2838
imp 2744 2839
all 2840
all 2841
+ 1 125
= 2843 8
+ 2556 2657
= 2845 348
imp 2844 2846
imp 2744 2847
all 2848
all 2849
all 2850
spec 2765 1 2778
spec 2851 1 2852
spec 2842 54 2853
spec 2837 1 2854
spec 2832 0 2855
mp 2559 2856 2616
mp 2642 2857 2679
= 8 2719
+ 2719 0
= 2492 2860
imp 2683 2861
imp 2859 2862
= 2510 11
imp 2683 2864
imp 40 2865
all 2866
spec 925 0 1242
spec 924 1 2868
spec 2867 2556 2869
spec 2863 2639 2870
mp 2618 2871 2730
mp 2682 2872 2712
subst 2815 2829 2556 2858 2873
mp 2814 2828 2874
subst 2813 2557 2552 2617 2875
spec 927 2 1242
subst 2810 2811 2552 2876 2877
mp 2786 2809 2878
mp 2682 2879 2712
subst 2551 2736 2552 2785 2880
subst 2551 2552 263 2735 2881
mp 2548 2549 2882
intro 2883
mp 2509 2546 2884
= 2518 21
imp 2886 92
all 2887
imp 2888 92
imp 121 2889
imp 343 2890
= 2518 148
imp 2892 92
all 2893
imp 2894 92
imp 121 2895
imp 318 2896
all 2897
all 2898
spec 157 54 1242
spec 2899 0 2900
spec 2898 0 2901
spec 2891 1 2902
mp 267 2903 1242
spec 123 0 1242
spec 122 1 2905
mp 204 2906 1242
mp 246 2904 2907
mp 2505 2885 2908
mp 2498 2499 2909
intro 2910
intro 2911
gen 2912
spec 2491 436 2913
mp 1074 2914 1242
mp 1069 2915 1242
intro 2916
dne 2917
intro 2918
mp 2375 1242 2919
mp 980 1242 1242
intro 2921
intro 2922
mp 982 1242 2923
intro 2924
dne 2925
mp 318 2926 1242
* 1075 20
+ 2928 0
= 2929 1132
imp 2930 92
imp 2393 2931
imp 2932 92
imp 2933 92
all 2934
imp 2935 92
s 1423
+ 2937 0
= 2938 1075
imp 2939 92
all 2940
imp 2941 92
+ 1423 439
= 2943 1075
imp 2944 92
imp 2942 2945
imp 2946 92
spec 2934 439 1242
s 1630
+ 2949 0
= 2950 1352
imp 2951 92
all 2952
imp 2953 92
= 1349 1178
= 1178 728
* 436 1075
= 10 2957
imp 2958 92
all 2959
imp 2960 92
= 1423 0
= 1352 1354
= 1354 1075
s 2928
+ 2965 0
= 2966 1132
imp 2967 92
all 2968
imp 2969 92
imp 2964 2970
imp 2963 2971
imp 2962 2972
imp 2961 2973
= 2928 0
* 1075 436
= 8 2976
= 2976 1132
* 1132 125
s 2979
+ 2980 0
= 2981 1119
imp 2982 92
all 2983
imp 2984 92
imp 2978 2985
imp 2977 2986
imp 2975 2987
imp 347 2988
all 2989
* 1132 728
= 8 2991
= 2991 1119
= 592 1127
imp 2994 92
all 2995
imp 2996 92
imp 2993 2997
imp 2992 2998
imp 613 2999
imp 347 3000
all 3001
all 3002
= 8 125
= 125 1127
= 592 1114
imp 3006 92
all 3007
imp 3008 92
imp 3005 3009
imp 3004 3010
imp 613 3011
imp 347 3012
all 3013
all 3014
all 3015
= 125 140
imp 3017 596
imp 3004 3018
imp 613 3019
imp 347 3020
all 3021
all 3022
all 3023
all 3024
+ 436 0
= 3026 125
imp 3027 92
all 3028
imp 3029 92
imp 3030 92
+ 728 0
= 3032 8
imp 3033 92
all 3034
imp 3035 92
imp 3036 92
= 10 728
imp 3038 92
all 3039
imp 3040 92
imp 3037 3041
spec 568 140 1242
spec 3042 20 3043
+ 21 140
+ 3045 436
+ 3046 125
s 3047
+ 3048 0
= 3049 3047
imp 3050 92
all 3051
imp 3052 92
+ 11 125
+ 3054 140
+ 3055 20
spec 194 3056 1242
+ 9 125
+ 3058 20
+ 3059 140
+ 3060 436
+ 3061 0
= 3062 3047
imp 3063 92
all 3064
imp 3065 92
= 3049 3061
imp 3067 92
all 3068
imp 3069 92
+ 919 436
+ 3071 728
+ 3072 140
s 3073
+ 3074 0
+ 181 140
+ 3076 125
+ 3077 436
+ 3078 728
= 3075 3079
imp 3080 92
all 3081
imp 3082 92
+ 3079 0
= 3084 8
imp 3085 92
all 3086
imp 3087 92
= 3075 8
imp 3089 92
all 3090
imp 3091 92
imp 3088 3092
imp 3083 3093
+ 938 728
+ 3095 1075
+ 3096 436
s 3097
+ 3098 0
= 3099 20
imp 3100 92
all 3101
imp 3102 92
= 3099 8
imp 3104 92
all 3105
imp 3106 92
imp 121 3107
imp 3103 3108
all 3109
+ 206 20
+ 3111 8
+ 3112 125
+ 3113 140
s 3056
spec 138 3115 1242
spec 3110 3114 3116
spec 3094 3056 3117
+ 3115 1
= 3119 3114
spec 3068 1 1242
+ 3048 1
= 3122 0
* 54 20
* 54 125
* 54 140
+ 3126 54
+ 3125 3127
+ 3124 3128
+ 2718 3129
+ 58 3130
= 0 3061
= 3061 0
* 1 140
+ 3134 54
+ 3125 3135
+ 3124 3136
+ 2718 3137
+ 58 3138
* 1 125
+ 3126 1
+ 3140 3141
+ 929 3142
+ 2620 3143
+ 51 3144
+ 3139 3145
+ 3138 3144
= 3147 3130
* 1 436
+ 3149 54
+ 3126 3150
+ 3125 3151
+ 3124 3152
* 54 436
+ 3154 1
+ 3134 3155
+ 3140 3156
+ 929 3157
+ 3153 3158
+ 3154 54
+ 3126 3160
+ 3125 3161
+ 3124 3162
= 3159 3163
+ 58 3153
+ 51 3158
+ 3165 3166
+ 58 3163
= 3167 3168
imp 3164 3169
imp 2559 3170
* 1 728
+ 3172 54
+ 3154 3173
+ 3126 3174
+ 3125 3175
* 54 728
+ 3177 1
+ 3149 3178
+ 3134 3179
+ 3140 3180
+ 3176 3181
= 3182 8
+ 58 3176
+ 51 3181
+ 3184 3185
= 3186 2566
imp 3183 3187
imp 2559 3188
all 3189
* 1 1075
+ 3191 54
+ 3177 3192
+ 3154 3193
+ 3126 3194
* 54 1075
+ 3196 1
+ 3172 3197
+ 3149 3198
+ 3134 3199
+ 3195 3200
= 3201 8
+ 58 3195
+ 51 3200
+ 3203 3204
= 3205 348
imp 3202 3206
imp 2744 3207
all 3208
all 3209
* 1 1132
+ 3211 54
+ 3196 3212
+ 3177 3213
+ 3154 3214
+ 3215 125
= 3216 8
+ 58 3215
+ 3218 2657
= 3219 348
imp 3217 3220
imp 2744 3221
all 3222
all 3223
all 3224
spec 2765 3138 2778
spec 3225 3144 3226
spec 3210 54 3227
spec 3190 3130 3228
spec 3171 0 3229
mp 2559 3230 2616
+ 3137 3143
= 3232 3129
+ 3152 3157
= 3234 3162
+ 58 3152
+ 51 3157
+ 3236 3237
+ 58 3162
= 3238 3239
imp 3235 3240
imp 2559 3241
+ 3175 3180
= 3243 8
+ 58 3175
+ 51 3180
+ 3245 3246
= 3247 2566
imp 3244 3248
imp 2559 3249
all 3250
+ 3194 3199
= 3252 8
+ 58 3194
+ 51 3199
+ 3254 3255
= 3256 348
imp 3253 3257
imp 2744 3258
all 3259
all 3260
+ 3214 125
= 3262 8
+ 58 3214
+ 3264 2657
= 3265 348
imp 3263 3266
imp 2744 3267
all 3268
all 3269
all 3270
spec 2765 3137 2778
spec 3271 3143 3272
spec 3261 54 3273
spec 3251 3129 3274
spec 3242 8 3275
mp 2559 3276 2616
+ 3136 3142
= 3278 3128
+ 3151 3156
= 3280 3161
+ 58 3151
+ 51 3156
+ 3282 3283
+ 58 3161
= 3284 3285
imp 3281 3286
imp 2559 3287
+ 3174 3179
= 3289 8
+ 58 3174
+ 51 3179
+ 3291 3292
= 3293 2566
imp 3290 3294
imp 2559 3295
all 3296
+ 3193 3198
= 3298 8
+ 58 3193
+ 51 3198
+ 3300 3301
= 3302 348
imp 3299 3303
imp 2744 3304
all 3305
all 3306
+ 3213 125
= 3308 8
+ 58 3213
+ 3310 2657
= 3311 348
imp 3309 3312
imp 2744 3313
all 3314
all 3315
all 3316
spec 2765 3136 2778
spec 3317 3142 3318
spec 3307 54 3319
spec 3297 3128 3320
spec 3288 20 3321
mp 2559 3322 2616
+ 3135 3141
= 3324 3127
+ 3150 3155
= 3326 3160
+ 58 3150
+ 51 3155
+ 3328 3329
+ 58 3160
= 3330 3331
imp 3327 3332
imp 2559 3333
+ 3173 3178
= 3335 8
+ 58 3173
+ 51 3178
+ 3337 3338
= 3339 2566
imp 3336 3340
imp 2559 3341
all 3342
+ 3192 3197
= 3344 8
+ 58 3192
+ 51 3197
+ 3346 3347
= 3348 348
imp 3345 3349
imp 2744 3350
all 3351
all 3352
+ 3212 125
= 3354 8
+ 58 3212
+ 3356 2657
= 3357 348
imp 3355 3358
imp 2744 3359
all 3360
all 3361
all 3362
spec 2765 3135 2778
spec 3363 3141 3364
spec 3353 54 3365
spec 3343 3127 3366
spec 3334 125 3367
mp 2559 3368 2616
spec 2564 140 2612
mp 2561 3370 2614
mp 2559 3371 2616
mp 3325 3369 3372
mp 3279 3323 3373
mp 3233 3277 3374
mp 3148 3231 3375
= 140 3145
= 3113 3139
+ 2718 3153
= 3060 3379
= 436 0
+ 3379 0
= 3061 3382
imp 3381 3383
imp 3380 3384
= 3078 8
= 728 0
= 3079 11
imp 3387 3388
imp 3386 3389
all 3390
+ 275 436
+ 3392 140
+ 3393 728
= 3394 8
+ 3394 20
= 3396 11
imp 613 3397
imp 3395 3398
all 3399
all 3400
spec 925 3113 1242
spec 3401 140 3402
spec 3391 3139 3403
spec 3385 3145 3404
= 3060 0
+ 3140 3135
+ 3124 3407
+ 2718 3408
+ 58 3409
+ 3134 1
+ 3125 3411
+ 929 3412
+ 2620 3413
+ 51 3414
+ 3410 3415
+ 3409 3414
= 3417 3138
+ 3134 3150
+ 3125 3419
+ 3124 3420
+ 3149 1
+ 3126 3422
+ 3140 3423
+ 929 3424
+ 3421 3425
= 3426 3153
+ 58 3421
+ 51 3425
+ 3428 3429
= 3430 3165
imp 3427 3431
imp 2559 3432
+ 3149 3173
+ 3126 3434
+ 3125 3435
+ 3172 1
+ 3154 3437
+ 3134 3438
+ 3140 3439
+ 3436 3440
= 3441 8
+ 58 3436
+ 51 3440
+ 3443 3444
= 3445 2566
imp 3442 3446
imp 2559 3447
all 3448
+ 3172 3192
+ 3154 3450
+ 3126 3451
+ 3191 1
+ 3177 3453
+ 3149 3454
+ 3134 3455
+ 3452 3456
= 3457 8
+ 58 3452
+ 51 3456
+ 3459 3460
= 3461 348
imp 3458 3462
imp 2744 3463
all 3464
all 3465
+ 3191 3212
+ 3177 3467
+ 3154 3468
+ 3469 125
= 3470 8
+ 58 3469
+ 3472 2657
= 3473 348
imp 3471 3474
imp 2744 3475
all 3476
all 3477
all 3478
spec 2765 3409 2778
spec 3479 3414 3480
spec 3466 54 3481
spec 3449 3138 3482
spec 3433 0 3483
mp 2559 3484 2616
+ 3408 3413
= 3486 3137
+ 3420 3424
= 3488 3152
+ 58 3420
+ 51 3424
+ 3490 3491
= 3492 3236
imp 3489 3493
imp 2559 3494
+ 3435 3439
= 3496 8
+ 58 3435
+ 51 3439
+ 3498 3499
= 3500 2566
imp 3497 3501
imp 2559 3502
all 3503
+ 3451 3455
= 3505 8
+ 58 3451
+ 51 3455
+ 3507 3508
= 3509 348
imp 3506 3510
imp 2744 3511
all 3512
all 3513
+ 3468 125
= 3515 8
+ 58 3468
+ 3517 2657
= 3518 348
imp 3516 3519
imp 2744 3520
all 3521
all 3522
all 3523
spec 2765 3408 2778
spec 3524 3413 3525
spec 3514 54 3526
spec 3504 3137 3527
spec 3495 8 3528
mp 2559 3529 2616
+ 3407 3412
= 3531 3136
+ 3419 3423
= 3533 3151
+ 58 3419
+ 51 3423
+ 3535 3536
= 3537 3282
imp 3534 3538
imp 2559 3539
+ 3434 3438
= 3541 8
+ 58 3434
+ 51 3438
+ 3543 3544
= 3545 2566
imp 3542 3546
imp 2559 3547
all 3548
+ 3450 3454
= 3550 8
+ 58 3450
+ 51 3454
+ 3552 3553
= 3554 348
imp 3551 3555
imp 2744 3556
all 3557
all 3558
+ 3467 125
= 3560 8
+ 58 3467
+ 3562 2657
= 3563 348
imp 3561 3564
imp 2744 3565
all 3566
all 3567
all 3568
spec 2765 3407 2778
spec 3569 3412 3570
spec 3559 54 3571
spec 3549 3136 3572
spec 3540 20 3573
mp 2559 3574 2616
+ 3135 3411
= 3576 3135
+ 3150 3422
= 3578 3150
+ 51 3150
+ 58 3422
+ 3580 3581
= 3582 3328
imp 3579 3583
imp 2561 3584
+ 3173 3437
= 3586 8
+ 51 3173
+ 58 3437
+ 3588 3589
= 3590 2566
imp 3587 3591
imp 2561 3592
all 3593
+ 3192 3453
= 3595 8
+ 51 3192
+ 58 3453
+ 3597 3598
= 3599 348
imp 3596 3600
imp 2571 3601
all 3602
all 3603
+ 51 3212
+ 3605 2579
= 3606 348
imp 3355 3607
imp 2571 3608
all 3609
all 3610
all 3611
spec 2595 3135 2608
spec 3612 3411 3613
spec 3604 54 3614
spec 3594 3135 3615
spec 3585 125 3616
mp 2561 3617 2614
spec 2645 140 2677
mp 2642 3619 2679
mp 2559 3620 2616
mp 3577 3618 3621
mp 3532 3575 3622
mp 3487 3530 3623
mp 3418 3485 3624
= 125 3415
= 3112 3410
+ 2718 3421
= 3059 3628
= 140 0
+ 3628 0
= 3060 3631
imp 3630 3632
imp 3629 3633
= 3077 8
= 3078 11
imp 3381 3636
imp 3635 3637
all 3638
= 3393 8
+ 3393 20
= 3641 11
imp 613 3642
imp 3640 3643
all 3644
all 3645
spec 925 3112 1242
spec 3646 125 3647
spec 3639 3410 3648
spec 3634 3415 3649
= 3059 0
+ 2620 3408
+ 58 3652
+ 3140 3411
+ 929 3654
+ 2718 3655
+ 51 3656
+ 3653 3657
+ 3652 3656
= 3659 3409
+ 929 3420
+ 3134 3422
+ 3140 3662
+ 3124 3663
+ 3661 3664
= 3665 3421
+ 58 3661
+ 51 3664
+ 3667 3668
= 3669 3428
imp 3666 3670
imp 2559 3671
+ 3140 3435
+ 3149 3437
+ 3134 3674
+ 3125 3675
+ 3673 3676
= 3677 8
+ 58 3673
+ 51 3676
+ 3679 3680
= 3681 2566
imp 3678 3682
imp 2559 3683
all 3684
+ 3134 3451
+ 3172 3453
+ 3149 3687
+ 3126 3688
+ 3686 3689
= 3690 8
+ 58 3686
+ 51 3689
+ 3692 3693
= 3694 348
imp 3691 3695
imp 2744 3696
all 3697
all 3698
+ 3149 3468
+ 3700 125
= 3701 8
+ 58 3700
+ 3703 2657
= 3704 348
imp 3702 3705
imp 2744 3706
all 3707
all 3708
all 3709
spec 2765 3652 2778
spec 3710 3656 3711
spec 3699 54 3712
spec 3685 3409 3713
spec 3672 0 3714
mp 2559 3715 2616
+ 3408 3655
= 3717 3408
+ 3420 3663
= 3719 3420
+ 51 3420
+ 58 3663
+ 3721 3722
= 3723 3490
imp 3720 3724
imp 2561 3725
+ 3435 3675
= 3727 8
+ 51 3435
+ 58 3675
+ 3729 3730
= 3731 2566
imp 3728 3732
imp 2561 3733
all 3734
+ 3451 3688
= 3736 8
+ 51 3451
+ 58 3688
+ 3738 3739
= 3740 348
imp 3737 3741
imp 2571 3742
all 3743
all 3744
+ 51 3468
+ 3746 2579
= 3747 348
imp 3516 3748
imp 2571 3749
all 3750
all 3751
all 3752
spec 2595 3408 2608
spec 3753 3655 3754
spec 3745 54 3755
spec 3735 3408 3756
spec 3726 8 3757
mp 2561 3758 2614
+ 3407 3654
= 3760 3407
+ 3419 3662
= 3762 3419
+ 51 3662
+ 3535 3764
= 3765 3535
imp 3763 3766
imp 2559 3767
+ 3434 3674
= 3769 8
+ 51 3674
+ 3543 3771
= 3772 2566
imp 3770 3773
imp 2559 3774
all 3775
+ 3450 3687
= 3777 8
+ 51 3687
+ 3552 3779
= 3780 348
imp 3778 3781
imp 2744 3782
all 3783
all 3784
spec 3569 3654 3570
spec 3785 54 3786
spec 3776 3407 3787
spec 3768 20 3788
mp 2559 3789 2616
+ 51 3422
+ 3580 3791
= 3792 3580
imp 3579 3793
imp 2642 3794
+ 51 3437
+ 3588 3796
= 3797 2646
imp 3587 3798
imp 2642 3799
all 3800
+ 51 3453
+ 3597 3802
= 3803 348
imp 3596 3804
imp 2651 3805
all 3806
all 3807
+ 3605 2657
= 3809 348
imp 3355 3810
imp 2651 3811
all 3812
all 3813
all 3814
spec 2672 3135 2673
spec 3815 3411 3816
spec 3808 1 3817
spec 3801 3135 3818
spec 3795 125 3819
mp 2642 3820 2679
mp 3577 3821 3621
mp 3761 3790 3822
mp 3718 3759 3823
mp 3660 3716 3824
= 8 3657
= 3111 3653
+ 2718 3661
= 3058 3828
+ 3828 0
= 3059 3830
imp 613 3831
imp 3829 3832
= 3076 8
= 125 0
= 3077 11
imp 3835 3836
imp 3834 3837
all 3838
= 3392 8
+ 3392 20
= 3841 11
imp 613 3842
imp 3840 3843
all 3844
all 3845
spec 925 3111 1242
spec 3846 8 3847
spec 3839 3653 3848
spec 3833 3657 3849
= 3058 0
+ 929 3407
+ 2620 3852
+ 58 3853
+ 3124 3654
+ 2620 3855
+ 51 3856
+ 3854 3857
+ 3853 3856
= 3859 3652
+ 3140 3419
+ 929 3861
+ 3125 3662
+ 929 3863
+ 3862 3864
= 3865 3661
+ 58 3862
+ 51 3864
+ 3867 3868
= 3869 3667
imp 3866 3870
imp 2559 3871
+ 3134 3434
+ 3140 3873
+ 3126 3674
+ 3140 3875
+ 3874 3876
= 3877 8
+ 58 3874
+ 51 3876
+ 3879 3880
= 3881 2566
imp 3878 3882
imp 2559 3883
all 3884
+ 3149 3450
+ 3134 3886
+ 3154 3687
+ 3134 3888
+ 3887 3889
= 3890 8
+ 58 3887
+ 51 3889
+ 3892 3893
= 3894 348
imp 3891 3895
imp 2744 3896
all 3897
all 3898
+ 3172 3467
+ 3149 3900
+ 3901 125
= 3902 8
+ 58 3901
+ 3904 2657
= 3905 348
imp 3903 3906
imp 2744 3907
all 3908
all 3909
all 3910
spec 2765 3853 2778
spec 3911 3856 3912
spec 3899 54 3913
spec 3885 3652 3914
spec 3872 0 3915
mp 2559 3916 2616
+ 3852 3855
= 3918 3408
+ 3861 3863
= 3920 3420
+ 51 3861
+ 51 3863
+ 3922 3923
= 3924 3721
imp 3921 3925
imp 2642 3926
+ 3873 3875
= 3928 8
+ 51 3873
+ 51 3875
+ 3930 3931
= 3932 2646
imp 3929 3933
imp 2642 3934
all 3935
+ 3886 3888
= 3937 8
+ 51 3886
+ 51 3888
+ 3939 3940
= 3941 348
imp 3938 3942
imp 2651 3943
all 3944
all 3945
+ 3900 125
= 3947 8
+ 51 3900
+ 3949 2657
= 3950 348
imp 3948 3951
imp 2651 3952
all 3953
all 3954
all 3955
spec 2672 3852 2673
spec 3956 3855 3957
spec 3946 1 3958
spec 3936 3408 3959
spec 3927 8 3960
mp 2642 3961 2679
+ 51 3419
+ 58 3662
+ 3963 3964
= 3965 3535
imp 3763 3966
imp 2561 3967
+ 51 3434
+ 58 3674
+ 3969 3970
= 3971 2566
imp 3770 3972
imp 2561 3973
all 3974
+ 51 3450
+ 58 3687
+ 3976 3977
= 3978 348
imp 3778 3979
imp 2571 3980
all 3981
all 3982
+ 51 3467
+ 3984 2579
= 3985 348
imp 3561 3986
imp 2571 3987
all 3988
all 3989
all 3990
spec 2595 3407 2608
spec 3991 3654 3992
spec 3983 54 3993
spec 3975 3407 3994
spec 3968 20 3995
mp 2561 3996 2614
mp 3761 3997 3822
mp 3919 3962 3998
mp 3860 3917 3999
= 20 3857
= 206 3854
+ 2718 3862
= 9 4003
+ 4003 0
= 3058 4005
imp 3835 4006
imp 4004 4007
= 181 8
= 3076 11
imp 3630 4010
imp 4009 4011
all 4012
= 275 8
+ 275 20
= 4015 11
imp 613 4016
imp 4014 4017
all 4018
all 4019
spec 925 206 1242
spec 4020 20 4021
spec 4013 3854 4022
spec 4008 3857 4023
= 9 0
+ 51 3853
+ 2620 3655
+ 58 4027
+ 4026 4028
+ 3853 4027
= 4030 3853
+ 929 3663
+ 3862 4032
= 4033 3862
+ 51 3862
+ 58 4032
+ 4035 4036
= 4037 3867
imp 4034 4038
imp 2561 4039
+ 3140 3675
+ 3874 4041
= 4042 8
+ 51 3874
+ 58 4041
+ 4044 4045
= 4046 2566
imp 4043 4047
imp 2561 4048
all 4049
+ 3134 3688
+ 3887 4051
= 4052 8
+ 51 3887
+ 58 4051
+ 4054 4055
= 4056 348
imp 4053 4057
imp 2571 4058
all 4059
all 4060
+ 51 3901
+ 4062 2579
= 4063 348
imp 3903 4064
imp 2571 4065
all 4066
all 4067
all 4068
spec 2595 3853 2608
spec 4069 4027 4070
spec 4061 54 4071
spec 4050 3853 4072
spec 4040 0 4073
mp 2561 4074 2614
+ 3852 3655
= 4076 3852
+ 3861 3663
= 4078 3861
+ 51 3663
+ 3922 4080
= 4081 3922
imp 4079 4082
imp 2642 4083
+ 3873 3675
= 4085 8
+ 51 3675
+ 3930 4087
= 4088 2646
imp 4086 4089
imp 2642 4090
all 4091
+ 3886 3688
= 4093 8
+ 51 3688
+ 3939 4095
= 4096 348
imp 4094 4097
imp 2651 4098
all 4099
all 4100
spec 3956 3655 3957
spec 4101 1 4102
spec 4092 3852 4103
spec 4084 8 4104
mp 2642 4105 2679
+ 3963 3764
= 4107 3963
imp 3763 4108
imp 2642 4109
+ 3969 3771
= 4111 2646
imp 3770 4112
imp 2642 4113
all 4114
+ 3976 3779
= 4116 348
imp 3778 4117
imp 2651 4118
all 4119
all 4120
+ 3984 2657
= 4122 348
imp 3561 4123
imp 2651 4124
all 4125
all 4126
all 4127
spec 2672 3407 2673
spec 4128 3654 4129
spec 4121 1 4130
spec 4115 3407 4131
spec 4110 20 4132
mp 2642 4133 2679
mp 3761 4134 3822
mp 4077 4106 4135
mp 4031 4075 4136
= 0 4028
= 54 4026
+ 2620 3862
= 54 4140
+ 4140 0
= 2500 4142
imp 117 4143
imp 4141 4144
spec 2631 4026 2634
spec 4145 4028 4146
= 54 3853
spec 2697 3853 2699
= 54 3852
= 54 930
imp 2637 4151
+ 3140 0
= 8 4153
imp 117 4154
all 4155
spec 934 8 1242
spec 4156 54 4157
spec 4152 3852 4158
= 54 3407
= 54 4153
imp 2637 4161
+ 3134 0
= 8 4163
imp 117 4164
all 4165
spec 934 20 1242
spec 4166 54 4167
spec 4162 3407 4168
= 54 3135
= 54 4163
imp 2637 4171
+ 3149 0
= 8 4173
imp 117 4174
all 4175
spec 934 125 1242
spec 4176 54 4177
spec 4172 3135 4178
= 54 4173
imp 2637 4180
+ 3172 0
= 8 4182
imp 117 4183
all 4184
spec 934 140 1242
spec 4185 54 4186
spec 4181 54 4187
mp 2694 4188 2702
mp 4170 4179 4189
mp 4160 4169 4190
mp 4150 4159 4191
mp 4148 4149 4192
mp 4139 4147 4193
+ 2718 4032
= 0 4195
= 4195 0
+ 0 4027
+ 8 4032
= 4199 11
= 4032 0
add0 1
law 4202
+ 1 3655
+ 1 3663
= 4205 5
= 3663 0
+ 1 3654
+ 1 3662
= 4209 5
= 3662 0
+ 1 3411
+ 1 3422
= 4213 5
= 3422 0
= 3422 2
spec 52 140 1242
refl 3411
law 4218
subst 4216 3134 1 4217 4219
subst 4215 2641 1 4203 4220
refl 4212
law 4222
subst 4214 3411 1 4221 4223
+ 0 3422
= 3662 4225
spec 52 125 1242
refl 3654
law 4228
subst 4226 3140 1 4227 4229
subst 4211 4212 2641 4224 4230
subst 4211 2641 1 4203 4231
refl 4208
law 4233
subst 4210 3654 1 4232 4234
+ 0 3662
= 3663 4236
spec 52 20 1242
refl 3655
law 4239
subst 4237 929 1 4238 4240
subst 4207 4208 2641 4235 4241
subst 4207 2641 1 4203 4242
refl 4204
law 4244
subst 4206 3655 1 4243 4245
+ 0 3663
= 4032 4247
spec 52 8 1242
refl 4027
law 4250
subst 4248 2620 1 4249 4251
subst 4201 4204 2641 4246 4252
subst 4201 2641 1 4203 4253
refl 4198
law 4255
subst 4200 4027 1 4254 4256
+ 0 4032
= 4195 4258
refl 4028
law 4260
subst 4259 58 0 2725 4261
subst 4197 4198 2 4257 4262
subst 4197 2 0 2723 4263
subst 4196 4028 0 4264 4261
mp 4138 4194 4265
subst 2554 4029 3854 4137 4266
spec 927 0 1242
subst 4025 263 3854 4267 4268
mp 4002 4024 4269
+ 2620 3864
= 0 4271
= 4271 0
+ 1 20
spec 6 20 1242
+ 1 3856
+ 1 3864
= 4277 5
= 3864 0
+ 1 3855
+ 1 3863
= 4281 5
= 3863 0
add0 20
law 4284
+ 20 3654
+ 125 3662
= 4287 126
refl 4286
law 4289
subst 4288 3654 1 4232 4290
= 3863 4236
spec 59 20 1242
refl 3855
law 4294
subst 4292 3124 20 4293 4295
subst 4283 4286 2510 4291 4296
subst 4283 2510 20 4285 4297
refl 4280
law 4299
subst 4282 3855 20 4298 4300
+ 0 3863
= 3864 4302
refl 3856
law 4304
subst 4303 2620 1 4249 4305
subst 4279 4280 4274 4301 4306
subst 4279 4274 20 4275 4307
refl 4276
law 4309
subst 4278 3856 20 4308 4310
+ 0 3864
= 4271 4312
spec 52 0 1242
refl 3857
law 4315
subst 4313 51 1 4314 4316
subst 4273 4276 4274 4311 4317
subst 4273 4274 20 4275 4318
subst 4272 3857 20 4319 4316
mp 4001 4270 4320
subst 3851 3858 3653 4000 4321
mp 3827 3850 4322
+ 2620 3664
= 0 4324
= 4324 0
+ 1 8
spec 6 8 1242
+ 1 3656
+ 1 3664
= 4330 5
= 3664 0
add0 8
law 4333
+ 8 3655
+ 20 3663
= 4336 28
refl 4335
law 4338
subst 4337 3655 1 4243 4339
= 3664 4247
spec 59 8 1242
refl 3656
law 4343
subst 4341 2718 8 4342 4344
subst 4332 4335 2492 4340 4345
subst 4332 2492 8 4334 4346
refl 4329
law 4348
subst 4331 3656 8 4347 4349
+ 0 3664
= 4324 4351
refl 3657
law 4353
subst 4352 51 1 4314 4354
subst 4326 4329 4327 4350 4355
subst 4326 4327 8 4328 4356
subst 4325 3657 8 4357 4354
mp 3826 4323 4358
subst 3651 3658 3410 3825 4359
mp 3627 3650 4360
+ 2620 3425
= 0 4362
= 4362 0
spec 6 125 1242
+ 1 3414
+ 1 3425
= 4367 5
= 3425 0
+ 1 3413
+ 1 3424
= 4371 5
= 3424 0
+ 1 3412
+ 1 3423
= 4375 5
= 3423 0
add0 125
law 4378
+ 125 3411
+ 140 3422
= 4381 141
refl 4380
law 4383
subst 4382 3411 1 4221 4384
= 3423 4225
spec 59 125 1242
refl 3412
law 4388
subst 4386 3125 125 4387 4389
subst 4377 4380 2529 4385 4390
subst 4377 2529 125 4379 4391
refl 4374
law 4393
subst 4376 3412 125 4392 4394
+ 0 3423
= 3424 4396
refl 3413
law 4398
subst 4397 929 1 4238 4399
subst 4373 4374 2843 4395 4400
subst 4373 2843 125 4365 4401
refl 4370
law 4403
subst 4372 3413 125 4402 4404
+ 0 3424
= 3425 4406
refl 3414
law 4408
subst 4407 2620 1 4249 4409
subst 4369 4370 2843 4405 4410
subst 4369 2843 125 4365 4411
refl 4366
law 4413
subst 4368 3414 125 4412 4414
+ 0 3425
= 4362 4416
refl 3415
law 4418
subst 4417 51 1 4314 4419
subst 4364 4366 2843 4415 4420
subst 4364 2843 125 4365 4421
subst 4363 3415 125 4422 4419
mp 3626 4361 4423
subst 3406 3416 3139 3625 4424
mp 3378 3405 4425
+ 2620 3158
= 0 4427
= 4427 0
+ 1 140
spec 6 140 1242
+ 1 3144
+ 1 3158
= 4433 5
= 3158 0
+ 1 3143
+ 1 3157
= 4437 5
= 3157 0
+ 1 3142
+ 1 3156
= 4441 5
= 3156 0
+ 1 3141
+ 1 3155
= 4445 5
= 3155 0
+ 140 1
add0 140
law 4449
= 3155 2
spec 59 140 1242
refl 3141
law 4453
subst 4451 3126 140 4452 4454
subst 4447 4448 140 4450 4455
refl 4444
law 4457
subst 4446 3141 140 4456 4458
+ 0 3155
= 3156 4460
refl 3142
law 4462
subst 4461 3140 1 4227 4463
subst 4443 4444 4430 4459 4464
subst 4443 4430 140 4431 4465
refl 4440
law 4467
subst 4442 3142 140 4466 4468
+ 0 3156
= 3157 4470
refl 3143
law 4472
subst 4471 929 1 4238 4473
subst 4439 4440 4430 4469 4474
subst 4439 4430 140 4431 4475
refl 4436
law 4477
subst 4438 3143 140 4476 4478
+ 0 3157
= 3158 4480
refl 3144
law 4482
subst 4481 2620 1 4249 4483
subst 4435 4436 4430 4479 4484
subst 4435 4430 140 4431 4485
refl 4432
law 4487
subst 4434 3144 140 4486 4488
+ 0 3158
= 4427 4490
refl 3145
law 4492
subst 4491 51 1 4314 4493
subst 4429 4432 4430 4489 4494
subst 4429 4430 140 4431 4495
subst 4428 3145 140 4496 4493
mp 3377 4426 4497
subst 3133 3146 3131 3376 4498
refl 3114
law 4500
subst 3132 3114 3131 4499 4501
+ 51 4027
+ 3131 4503
+ 3130 4027
= 4505 3130
+ 3163 4032
= 4507 3163
+ 51 4032
+ 3168 4509
= 4510 3168
imp 4508 4511
imp 2559 4512
+ 3177 54
+ 3154 4514
+ 3126 4515
+ 3125 4516
+ 4517 4041
= 4518 8
+ 58 4517
+ 51 4041
+ 4520 4521
= 4522 2566
imp 4519 4523
imp 2559 4524
all 4525
+ 3196 54
+ 3177 4527
+ 3154 4528
+ 3126 4529
+ 4530 4051
= 4531 8
+ 58 4530
+ 51 4051
+ 4533 4534
= 4535 348
imp 4532 4536
imp 2744 4537
all 4538
all 4539
* 54 1132
+ 4541 54
+ 3196 4542
+ 3177 4543
+ 3154 4544
+ 4545 125
= 4546 8
+ 58 4545
+ 4548 2657
= 4549 348
imp 4547 4550
imp 2744 4551
all 4552
all 4553
all 4554
spec 2765 3130 2778
spec 4555 4027 4556
spec 4540 54 4557
spec 4526 3130 4558
spec 4513 0 4559
mp 2559 4560 2616
+ 3129 3655
= 4562 3129
+ 3162 3663
= 4564 3162
+ 3239 4080
= 4566 3239
imp 4565 4567
imp 2559 4568
+ 4516 3675
= 4570 8
+ 58 4516
+ 4572 4087
= 4573 2566
imp 4571 4574
imp 2559 4575
all 4576
+ 4529 3688
= 4578 8
+ 58 4529
+ 4580 4095
= 4581 348
imp 4579 4582
imp 2744 4583
all 4584
all 4585
+ 4544 125
= 4587 8
+ 58 4544
+ 4589 2657
= 4590 348
imp 4588 4591
imp 2744 4592
all 4593
all 4594
all 4595
spec 2765 3129 2778
spec 4596 3655 4597
spec 4586 54 4598
spec 4577 3129 4599
spec 4569 8 4600
mp 2559 4601 2616
+ 3128 3654
= 4603 3128
+ 3161 3662
= 4605 3161
+ 3285 3764
= 4607 3285
imp 4606 4608
imp 2559 4609
+ 4515 3674
= 4611 8
+ 58 4515
+ 4613 3771
= 4614 2566
imp 4612 4615
imp 2559 4616
all 4617
+ 4528 3687
= 4619 8
+ 58 4528
+ 4621 3779
= 4622 348
imp 4620 4623
imp 2744 4624
all 4625
all 4626
+ 4543 125
= 4628 8
+ 58 4543
+ 4630 2657
= 4631 348
imp 4629 4632
imp 2744 4633
all 4634
all 4635
all 4636
spec 2765 3128 2778
spec 4637 3654 4638
spec 4627 54 4639
spec 4618 3128 4640
spec 4610 20 4641
mp 2559 4642 2616
+ 3127 3411
= 4644 3127
+ 3160 3422
= 4646 3160
+ 3331 3791
= 4648 3331
imp 4647 4649
imp 2559 4650
+ 4514 3437
= 4652 8
+ 58 4514
+ 4654 3796
= 4655 2566
imp 4653 4656
imp 2559 4657
all 4658
+ 4527 3453
= 4660 8
+ 58 4527
+ 4662 3802
= 4663 348
imp 4661 4664
imp 2744 4665
all 4666
all 4667
+ 4542 125
= 4669 8
+ 58 4542
+ 4671 2657
= 4672 348
imp 4670 4673
imp 2744 4674
all 4675
all 4676
all 4677
spec 2765 3127 2778
spec 4678 3411 4679
spec 4668 54 4680
spec 4659 3127 4681
spec 4651 125 4682
mp 2559 4683 2616
spec 2739 140 2782
mp 2559 4685 2616
mp 2559 4686 2616
mp 4645 4684 4687
mp 4604 4643 4688
mp 4563 4602 4689
mp 4506 4561 4690
= 1 4503
= 3115 3131
+ 2718 3163
= 3048 4694
+ 4694 0
= 3122 4696
imp 2683 4697
imp 4695 4698
= 3074 8
+ 3074 1
= 4701 11
imp 2683 4702
imp 4700 4703
all 4704
= 3098 8
+ 3098 20
= 4707 11
imp 613 4708
imp 4706 4709
all 4710
all 4711
spec 925 3115 1242
spec 4712 1 4713
spec 4705 3131 4714
spec 4699 4503 4715
= 3048 0
+ 54 3056
+ 54 3047
= 4719 0
+ 3125 3141
+ 3124 4721
+ 2718 4722
+ 58 4723
+ 4026 4724
+ 3853 4723
= 4726 3130
+ 3126 3155
+ 3125 4728
+ 3124 4729
+ 3862 4730
= 4731 3163
+ 58 4730
+ 4035 4733
= 4734 3168
imp 4732 4735
imp 2561 4736
+ 3154 3178
+ 3126 4738
+ 3125 4739
+ 3874 4740
= 4741 8
+ 58 4740
+ 4044 4743
= 4744 2566
imp 4742 4745
imp 2561 4746
all 4747
+ 3177 3197
+ 3154 4749
+ 3126 4750
+ 3887 4751
= 4752 8
+ 58 4751
+ 4054 4754
= 4755 348
imp 4753 4756
imp 2571 4757
all 4758
all 4759
spec 4069 4723 4070
spec 4760 54 4761
spec 4748 3130 4762
spec 4737 0 4763
mp 2561 4764 2614
+ 3852 4722
= 4766 3129
+ 3861 4729
= 4768 3162
+ 58 4729
+ 3922 4770
= 4771 3239
imp 4769 4772
imp 2561 4773
+ 3873 4739
= 4775 8
+ 58 4739
+ 3930 4777
= 4778 2566
imp 4776 4779
imp 2561 4780
all 4781
+ 3886 4750
= 4783 8
+ 58 4750
+ 3939 4785
= 4786 348
imp 4784 4787
imp 2571 4788
all 4789
all 4790
+ 3949 2579
= 4792 348
imp 3948 4793
imp 2571 4794
all 4795
all 4796
all 4797
spec 2595 3852 2608
spec 4798 4722 4799
spec 4791 54 4800
spec 4782 3129 4801
spec 4774 8 4802
mp 2561 4803 2614
+ 3407 4721
= 4805 3128
+ 3419 4728
= 4807 3161
+ 58 4728
+ 3963 4809
= 4810 3285
imp 4808 4811
imp 2561 4812
+ 3434 4738
= 4814 8
+ 58 4738
+ 3969 4816
= 4817 2566
imp 4815 4818
imp 2561 4819
all 4820
+ 3450 4749
= 4822 8
+ 58 4749
+ 3976 4824
= 4825 348
imp 4823 4826
imp 2571 4827
all 4828
all 4829
spec 3991 4721 3992
spec 4830 54 4831
spec 4821 3128 4832
spec 4813 20 4833
mp 2561 4834 2614
+ 58 3155
+ 3580 4836
= 4837 3331
imp 3327 4838
imp 2561 4839
+ 58 3178
+ 3588 4841
= 4842 2566
imp 3336 4843
imp 2561 4844
all 4845
+ 58 3197
+ 3597 4847
= 4848 348
imp 3345 4849
imp 2571 4850
all 4851
all 4852
spec 3612 3141 3613
spec 4853 54 4854
spec 4846 3127 4855
spec 4840 125 4856
mp 2561 4857 2614
mp 3325 4858 3372
mp 4806 4835 4859
mp 4767 4804 4860
mp 4727 4765 4861
= 3056 4724
= 3047 0
= 4719 4142
imp 4864 4865
imp 4141 4866
= 3073 0
+ 54 3073
= 4869 11
imp 4868 4870
imp 2627 4871
all 4872
spec 2632 3056 2633
spec 4873 4026 4874
spec 4867 4724 4875
mp 4139 4876 4193
+ 929 4721
+ 2718 4878
+ 58 4879
+ 4880 3857
+ 4879 3856
= 4882 4723
+ 3140 4728
+ 3124 4884
+ 4885 3864
= 4886 4730
+ 58 4885
+ 4888 3868
= 4889 4733
imp 4887 4890
imp 2559 4891
+ 3134 4738
+ 3125 4893
+ 4894 3876
= 4895 8
+ 58 4894
+ 4897 3880
= 4898 2566
imp 4896 4899
imp 2559 4900
all 4901
+ 3149 4749
+ 3126 4903
+ 4904 3889
= 4905 8
+ 58 4904
+ 4907 3893
= 4908 348
imp 4906 4909
imp 2744 4910
all 4911
all 4912
+ 4541 1
+ 3196 4914
+ 3172 4915
+ 3154 4916
+ 4917 125
= 4918 8
+ 58 4917
+ 4920 2657
= 4921 348
imp 4919 4922
imp 2744 4923
all 4924
all 4925
all 4926
spec 2765 4879 2778
spec 4927 3856 4928
spec 4913 54 4929
spec 4902 4723 4930
spec 4892 0 4931
mp 2559 4932 2616
+ 4878 3855
= 4934 4722
+ 4884 3863
= 4936 4729
+ 58 4884
+ 4938 3923
= 4939 4770
imp 4937 4940
imp 2559 4941
+ 4893 3875
= 4943 8
+ 58 4893
+ 4945 3931
= 4946 2566
imp 4944 4947
imp 2559 4948
all 4949
+ 4903 3888
= 4951 8
+ 58 4903
+ 4953 3940
= 4954 348
imp 4952 4955
imp 2744 4956
all 4957
all 4958
+ 4916 125
= 4960 8
+ 58 4916
+ 4962 2657
= 4963 348
imp 4961 4964
imp 2744 4965
all 4966
all 4967
all 4968
spec 2765 4878 2778
spec 4969 3855 4970
spec 4959 54 4971
spec 4950 4722 4972
spec 4942 8 4973
mp 2559 4974 2616
+ 4721 3654
= 4976 4721
+ 4728 3662
= 4978 4728
+ 51 4728
+ 4980 3964
= 4981 4809
imp 4979 4982
imp 2561 4983
+ 4738 3674
= 4985 8
+ 51 4738
+ 4987 3970
= 4988 2566
imp 4986 4989
imp 2561 4990
all 4991
+ 4749 3687
= 4993 8
+ 51 4749
+ 4995 3977
= 4996 348
imp 4994 4997
imp 2571 4998
all 4999
all 5000
+ 4915 125
= 5002 8
+ 51 4915
+ 5004 2579
= 5005 348
imp 5003 5006
imp 2571 5007
all 5008
all 5009
all 5010
spec 2595 4721 2608
spec 5011 3654 5012
spec 5001 54 5013
spec 4992 4721 5014
spec 4984 20 5015
mp 2561 5016 2614
+ 3141 3411
= 5018 3141
+ 3155 3422
= 5020 3155
+ 4836 3791
= 5022 4836
imp 5021 5023
imp 2559 5024
+ 3178 3437
= 5026 8
+ 4841 3796
= 5028 2566
imp 5027 5029
imp 2559 5030
all 5031
+ 3197 3453
= 5033 8
+ 4847 3802
= 5035 348
imp 5034 5036
imp 2744 5037
all 5038
all 5039
+ 4914 125
= 5041 8
+ 58 4914
+ 5043 2657
= 5044 348
imp 5042 5045
imp 2744 5046
all 5047
all 5048
all 5049
spec 2765 3141 2778
spec 5050 3411 5051
spec 5040 54 5052
spec 5032 3141 5053
spec 5025 125 5054
mp 2559 5055 2616
spec 2832 140 2855
mp 2559 5057 2616
mp 2642 5058 2679
mp 5019 5056 5059
mp 4977 5017 5060
mp 4935 4975 5061
mp 4883 4933 5062
= 3055 4880
+ 2718 4885
= 3046 5065
+ 5065 0
= 3047 5067
imp 3835 5068
imp 5066 5069
= 3072 8
= 3073 11
imp 3630 5072
imp 5071 5073
all 5074
= 3096 8
+ 3096 20
= 5077 11
imp 613 5078
imp 5076 5079
all 5080
all 5081
spec 925 3055 1242
spec 5082 20 5083
spec 5075 4880 5084
spec 5070 3857 5085
= 3046 0
+ 2718 3413
+ 58 5088
+ 5089 3145
+ 5088 3144
= 5091 4879
+ 3124 3424
+ 5093 3158
= 5094 4885
+ 58 5093
+ 5096 3166
= 5097 4888
imp 5095 5098
imp 2559 5099
+ 3125 3439
+ 5101 3181
= 5102 8
+ 58 5101
+ 5104 3185
= 5105 2566
imp 5103 5106
imp 2559 5107
all 5108
+ 3126 3455
+ 5110 3200
= 5111 8
+ 58 5110
+ 5113 3204
= 5114 348
imp 5112 5115
imp 2744 5116
all 5117
all 5118
+ 3211 1
+ 3196 5120
+ 3172 5121
+ 3154 5122
+ 5123 125
= 5124 8
+ 58 5123
+ 5126 2657
= 5127 348
imp 5125 5128
imp 2744 5129
all 5130
all 5131
all 5132
spec 2765 5088 2778
spec 5133 3144 5134
spec 5119 54 5135
spec 5109 4879 5136
spec 5100 0 5137
mp 2559 5138 2616
+ 3413 3143
= 5140 4878
+ 3424 3157
= 5142 4884
+ 58 3424
+ 5144 3237
= 5145 4938
imp 5143 5146
imp 2559 5147
+ 3439 3180
= 5149 8
+ 58 3439
+ 5151 3246
= 5152 2566
imp 5150 5153
imp 2559 5154
all 5155
+ 3455 3199
= 5157 8
+ 58 3455
+ 5159 3255
= 5160 348
imp 5158 5161
imp 2744 5162
all 5163
all 5164
+ 5122 125
= 5166 8
+ 58 5122
+ 5168 2657
= 5169 348
imp 5167 5170
imp 2744 5171
all 5172
all 5173
all 5174
spec 2765 3413 2778
spec 5175 3143 5176
spec 5165 54 5177
spec 5156 4878 5178
spec 5148 8 5179
mp 2559 5180 2616
+ 3412 3142
= 5182 4721
+ 3423 3156
= 5184 4728
+ 3536 3283
= 5186 4980
imp 5185 5187
imp 2642 5188
+ 3438 3179
= 5190 8
+ 3544 3292
= 5192 2646
imp 5191 5193
imp 2642 5194
all 5195
+ 3454 3198
= 5197 8
+ 3553 3301
= 5199 348
imp 5198 5200
imp 2651 5201
all 5202
all 5203
+ 5121 125
= 5205 8
+ 51 5121
+ 5207 2657
= 5208 348
imp 5206 5209
imp 2651 5210
all 5211
all 5212
all 5213
spec 2672 3412 2673
spec 5214 3142 5215
spec 5204 1 5216
spec 5196 4721 5217
spec 5189 20 5218
mp 2642 5219 2679
+ 3411 3141
= 5221 3141
+ 3422 3155
= 5223 3155
+ 3581 3329
= 5225 4836
imp 5224 5226
imp 2559 5227
+ 3437 3178
= 5229 8
+ 3589 3338
= 5231 2566
imp 5230 5232
imp 2559 5233
all 5234
+ 3453 3197
= 5236 8
+ 3598 3347
= 5238 348
imp 5237 5239
imp 2744 5240
all 5241
all 5242
+ 5120 125
= 5244 8
+ 58 5120
+ 5246 2657
= 5247 348
imp 5245 5248
imp 2744 5249
all 5250
all 5251
all 5252
spec 2765 3411 2778
spec 5253 3141 5254
spec 5243 54 5255
spec 5235 3141 5256
spec 5228 125 5257
mp 2559 5258 2616
+ 2639 2556
= 5260 2556
imp 2642 5261
imp 2561 5262
= 5260 2566
imp 2833 5264
imp 2561 5265
all 5266
= 5260 348
imp 2833 5268
imp 2571 5269
all 5270
all 5271
+ 2639 2579
= 5273 348
imp 2844 5274
imp 2571 5275
all 5276
all 5277
all 5278
spec 2595 1 2608
spec 5279 1 5280
spec 5272 54 5281
spec 5267 1 5282
spec 5263 140 5283
mp 2561 5284 2614
mp 2642 5285 2679
mp 5222 5259 5286
mp 5183 5220 5287
mp 5141 5181 5288
mp 5092 5139 5289
= 3054 5089
+ 2718 5093
= 3045 5292
+ 5292 0
= 3046 5294
imp 3381 5295
imp 5293 5296
= 3071 8
= 3072 11
imp 3387 5299
imp 5298 5300
all 5301
= 3095 8
+ 3095 20
= 5304 11
imp 613 5305
imp 5303 5306
all 5307
all 5308
spec 925 3054 1242
spec 5309 140 5310
spec 5302 5089 5311
spec 5297 3145 5312
= 3045 0
+ 58 3656
+ 5315 3415
+ 3656 3414
= 5317 5088
+ 3664 3425
= 5319 5093
+ 58 3664
+ 5321 3429
= 5322 5096
imp 5320 5323
imp 2559 5324
+ 3676 3440
= 5326 8
+ 58 3676
+ 5328 3444
= 5329 2566
imp 5327 5330
imp 2559 5331
all 5332
+ 3689 3456
= 5334 8
+ 58 3689
+ 5336 3460
= 5337 348
imp 5335 5338
imp 2744 5339
all 5340
all 5341
+ 3191 5120
+ 3172 5343
+ 3154 5344
+ 5345 125
= 5346 8
+ 58 5345
+ 5348 2657
= 5349 348
imp 5347 5350
imp 2744 5351
all 5352
all 5353
all 5354
spec 2765 3656 2778
spec 5355 3414 5356
spec 5342 54 5357
spec 5333 5088 5358
spec 5325 0 5359
mp 2559 5360 2616
+ 3655 3413
= 5362 3413
+ 3663 3424
= 5364 3424
+ 3722 3491
= 5366 5144
imp 5365 5367
imp 2559 5368
+ 3675 3439
= 5370 8
+ 3730 3499
= 5372 2566
imp 5371 5373
imp 2559 5374
all 5375
+ 3688 3455
= 5377 8
+ 3739 3508
= 5379 348
imp 5378 5380
imp 2744 5381
all 5382
all 5383
+ 5344 125
= 5385 8
+ 58 5344
+ 5387 2657
= 5388 348
imp 5386 5389
imp 2744 5390
all 5391
all 5392
all 5393
spec 2765 3655 2778
spec 5394 3413 5395
spec 5384 54 5396
spec 5376 3413 5397
spec 5369 8 5398
mp 2559 5399 2616
+ 3654 3412
= 5401 3412
+ 3662 3423
= 5403 3423
+ 3764 3536
= 5405 3536
imp 5404 5406
imp 2642 5407
+ 3674 3438
= 5409 8
+ 3771 3544
= 5411 2646
imp 5410 5412
imp 2642 5413
all 5414
+ 3687 3454
= 5416 8
+ 3779 3553
= 5418 348
imp 5417 5419
imp 2651 5420
all 5421
all 5422
+ 5343 125
= 5424 8
+ 51 5343
+ 5426 2657
= 5427 348
imp 5425 5428
imp 2651 5429
all 5430
all 5431
all 5432
spec 2672 3654 2673
spec 5433 3412 5434
spec 5423 1 5435
spec 5415 3412 5436
spec 5408 20 5437
mp 2642 5438 2679
+ 3411 3411
= 5440 3411
+ 3422 3422
= 5442 3422
+ 3791 3581
= 5444 3581
imp 5443 5445
imp 2561 5446
+ 3437 3437
= 5448 8
+ 3796 3589
= 5450 2566
imp 5449 5451
imp 2561 5452
all 5453
+ 3453 3453
= 5455 8
+ 3802 3598
= 5457 348
imp 5456 5458
imp 2571 5459
all 5460
all 5461
+ 51 5120
+ 5463 2579
= 5464 348
imp 5245 5465
imp 2571 5466
all 5467
all 5468
all 5469
spec 2595 3411 2608
spec 5470 3411 5471
spec 5462 54 5472
spec 5454 3411 5473
spec 5447 125 5474
mp 2561 5475 2614
+ 2639 2639
= 5477 2639
imp 2642 5478
imp 2642 5479
= 5477 2646
imp 2833 5481
imp 2642 5482
all 5483
= 5477 348
imp 2833 5485
imp 2651 5486
all 5487
all 5488
+ 2639 2657
= 5490 348
imp 2844 5491
imp 2651 5492
all 5493
all 5494
all 5495
spec 2672 1 2673
spec 5496 1 5497
spec 5489 1 5498
spec 5484 1 5499
spec 5480 140 5500
mp 2642 5501 2679
mp 2642 5502 2679
mp 5441 5476 5503
mp 5402 5439 5504
mp 5363 5400 5505
mp 5318 5361 5506
= 11 5315
+ 2718 3664
= 21 5509
+ 5509 0
= 3045 5511
imp 3630 5512
imp 5510 5513
= 919 8
= 3071 11
imp 3381 5516
imp 5515 5517
all 5518
+ 938 20
= 5520 11
imp 613 5521
imp 939 5522
all 5523
all 5524
spec 925 11 1242
spec 5525 125 5526
spec 5519 5315 5527
spec 5514 3415 5528
= 21 0
+ 3657 4028
+ 3656 4027
= 5532 3656
+ 3664 4032
= 5534 3664
+ 3668 4036
= 5536 5321
imp 5535 5537
imp 2561 5538
+ 3676 4041
= 5540 8
+ 3680 4045
= 5542 2566
imp 5541 5543
imp 2561 5544
all 5545
+ 3689 4051
= 5547 8
+ 3693 4055
= 5549 348
imp 5548 5550
imp 2571 5551
all 5552
all 5553
+ 51 5345
+ 5555 2579
= 5556 348
imp 5347 5557
imp 2571 5558
all 5559
all 5560
all 5561
spec 2595 3656 2608
spec 5562 4027 5563
spec 5554 54 5564
spec 5546 3656 5565
spec 5539 0 5566
mp 2561 5567 2614
+ 3655 3655
= 5569 3655
+ 3663 3663
= 5571 3663
+ 3722 4080
= 5573 3722
imp 5572 5574
imp 2559 5575
+ 3675 3675
= 5577 8
+ 3730 4087
= 5579 2566
imp 5578 5580
imp 2559 5581
all 5582
+ 3688 3688
= 5584 8
+ 3739 4095
= 5586 348
imp 5585 5587
imp 2744 5588
all 5589
all 5590
spec 5394 3655 5395
spec 5591 54 5592
spec 5583 3655 5593
spec 5576 8 5594
mp 2559 5595 2616
+ 3654 3654
= 5597 3654
+ 3662 3662
= 5599 3662
+ 3764 3764
= 5601 3764
imp 5600 5602
imp 2642 5603
+ 3674 3674
= 5605 8
+ 3771 3771
= 5607 2646
imp 5606 5608
imp 2642 5609
all 5610
+ 3687 3687
= 5612 8
+ 3779 3779
= 5614 348
imp 5613 5615
imp 2651 5616
all 5617
all 5618
spec 5433 3654 5434
spec 5619 1 5620
spec 5611 3654 5621
spec 5604 20 5622
mp 2642 5623 2679
+ 3791 3791
= 5625 3791
imp 5443 5626
imp 2642 5627
+ 3796 3796
= 5629 2646
imp 5449 5630
imp 2642 5631
all 5632
+ 3802 3802
= 5634 348
imp 5456 5635
imp 2651 5636
all 5637
all 5638
+ 5463 2657
= 5640 348
imp 5245 5641
imp 2651 5642
all 5643
all 5644
all 5645
spec 2672 3411 2673
spec 5646 3411 5647
spec 5639 1 5648
spec 5633 3411 5649
spec 5628 125 5650
mp 2642 5651 2679
mp 5441 5652 5503
mp 5598 5624 5653
mp 5570 5596 5654
mp 5533 5568 5655
= 20 4324
+ 4324 0
= 21 5658
imp 117 5659
imp 5657 5660
= 140 8
= 146 11
imp 613 5663
imp 5662 5664
all 5665
all 5666
spec 925 8 1242
spec 5667 0 5668
spec 923 3657 5669
spec 5661 4028 5670
mp 3826 5671 4358
mp 4138 5672 4265
subst 5530 5531 5315 5656 5673
mp 5508 5529 5674
mp 3626 5675 4423
subst 5314 5316 5089 5507 5676
mp 5291 5313 5677
mp 3377 5678 4497
subst 5087 5090 4880 5290 5679
mp 5064 5086 5680
mp 4001 5681 4320
subst 4864 4881 4724 5063 5682
mp 4863 4877 5683
subst 4720 4725 3131 4862 5684
spec 927 3056 1242
subst 4717 4718 3131 5685 5686
mp 4693 4716 5687
= 1 4027
spec 2707 4027 2708
= 1 3655
= 1 930
imp 2683 5692
spec 4156 1 4157
spec 5693 3655 5694
= 1 3654
= 1 4153
imp 2683 5697
spec 4166 1 4167
spec 5698 3654 5699
= 1 3411
= 1 4163
imp 2683 5702
spec 4176 1 4177
spec 5703 3411 5704
= 1 4173
imp 2683 5706
spec 4185 1 4186
spec 5707 1 5708
mp 2705 5709 2711
mp 5701 5705 5710
mp 5696 5700 5711
mp 5691 5695 5712
mp 5689 5690 5713
mp 4692 5688 5714
subst 3123 4504 3131 4691 5715
subst 3123 3131 3114 4502 5716
mp 3120 3121 5717
intro 5718
mp 3070 3118 5719
+ 3060 0
= 5721 3046
imp 5722 92
all 5723
imp 5724 92
+ 3078 0
= 5726 3072
imp 5727 92
all 5728
imp 5729 92
+ 3072 8
= 3084 5731
imp 5732 92
all 5733
imp 5734 92
imp 3036 5735
imp 5730 5736
+ 3394 0
= 5738 3096
imp 5739 92
all 5740
imp 5741 92
+ 3396 0
+ 3096 8
= 5743 5744
imp 5745 92
all 5746
imp 5747 92
imp 121 5748
imp 5742 5749
all 5750
+ 570 728
+ 5752 436
+ 5753 1075
+ 5754 0
= 5755 125
imp 5756 92
all 5757
imp 5758 92
+ 5754 20
+ 5760 0
= 5761 148
imp 5762 92
all 5763
imp 5764 92
imp 121 5765
imp 5759 5766
all 5767
all 5768
spec 157 3113 1242
spec 5769 3055 5770
spec 5751 140 5771
spec 5737 20 5772
= 141 436
imp 5774 92
all 5775
imp 5776 92
+ 3059 0
= 5778 3045
imp 5779 92
all 5780
imp 5781 92
+ 3077 0
= 5783 3071
imp 5784 92
all 5785
imp 5786 92
= 3026 8
imp 5788 92
all 5789
imp 5790 92
+ 3071 8
= 5726 5792
imp 5793 92
all 5794
imp 5795 92
imp 5791 5796
imp 5787 5797
+ 3393 0
= 5799 3095
imp 5800 92
all 5801
imp 5802 92
+ 3641 0
+ 3095 8
= 5804 5805
imp 5806 92
all 5807
imp 5808 92
imp 121 5809
imp 5803 5810
all 5811
+ 5753 0
= 5813 125
imp 5814 92
all 5815
imp 5816 92
+ 5753 20
+ 5818 0
= 5819 148
imp 5820 92
all 5821
imp 5822 92
imp 121 5823
imp 5817 5824
all 5825
all 5826
spec 157 3112 1242
spec 5827 3054 5828
spec 5812 125 5829
spec 5798 140 5830
= 28 140
imp 5832 92
all 5833
imp 5834 92
+ 3058 0
= 5836 21
imp 5837 92
all 5838
imp 5839 92
+ 3076 0
= 5841 919
imp 5842 92
all 5843
imp 5844 92
+ 919 8
= 5783 5846
imp 5847 92
all 5848
imp 5849 92
imp 134 5850
imp 5845 5851
+ 3392 0
= 5853 938
imp 5854 92
all 5855
imp 5856 92
+ 3841 0
+ 938 8
= 5858 5859
imp 5860 92
all 5861
imp 5862 92
imp 121 5863
imp 5857 5864
all 5865
+ 5752 0
= 5867 125
imp 5868 92
all 5869
imp 5870 92
+ 5752 20
+ 5872 0
= 5873 148
imp 5874 92
all 5875
imp 5876 92
imp 121 5877
imp 5871 5878
all 5879
all 5880
spec 157 3111 1242
spec 5881 11 5882
spec 5866 8 5883
spec 5852 125 5884
= 182 125
imp 5886 92
all 5887
imp 5888 92
= 141 8
imp 5890 92
all 5891
imp 5892 92
= 5841 148
imp 5894 92
all 5895
imp 5896 92
imp 5893 5897
imp 5889 5898
= 592 140
imp 5900 92
all 5901
imp 5902 92
+ 4015 0
+ 140 8
= 5904 5905
imp 5906 92
all 5907
imp 5908 92
imp 121 5909
imp 5903 5910
all 5911
+ 570 20
+ 5913 0
= 5914 148
imp 5915 92
all 5916
imp 5917 92
imp 121 5918
imp 957 5919
all 5920
all 5921
spec 157 206 1242
spec 5922 8 5923
spec 5912 20 5924
spec 5899 0 5925
mp 347 5926 1242
imp 3835 5893
spec 123 20 1242
spec 5928 0 5929
mp 613 5930 1242
mp 134 5927 5931
mp 5840 5885 5932
imp 613 134
spec 123 8 1242
spec 5934 125 5935
mp 3004 5936 1242
mp 5835 5933 5937
mp 5782 5831 5938
imp 3630 5791
spec 123 125 1242
spec 5940 140 5941
mp 3017 5942 1242
mp 5777 5939 5943
mp 5725 5773 5944
mp 3030 5945 1242
mp 3066 5720 5946
mp 3053 3057 5947
intro 5948
mp 3031 3044 5949
intro 5950
intro 5951
intro 5952
intro 5953
gen 5954
gen 5955
gen 5956
gen 5957
gen 5958
spec 3025 728 5959
spec 3016 1178 5960
spec 3003 439 5961
spec 2990 1349 5962
spec 2974 1372 5963
mp 2954 5964 1242
mp 1373 5965 1242
mp 2955 5966 1242
mp 2956 5967 1242
intro 5968
mp 2955 5969 1362
intro 5970
mp 1373 5971 1633
intro 5972
= 3032 728
imp 5974 92
all 5975
imp 5976 92
= 182 436
imp 5978 92
all 5979
imp 5980 92
+ 1075 0
= 5982 8
imp 5983 92
all 5984
imp 5985 92
* 20 1075
s 5987
+ 5988 0
= 5989 437
imp 5990 92
all 5991
imp 5992 92
imp 5986 5993
imp 1422 5994
imp 5981 5995
= 592 728
imp 5997 92
all 5998
imp 5999 92
s 539
+ 6001 0
= 6002 1423
imp 6003 92
all 6004
imp 6005 92
imp 121 6006
imp 343 6007
imp 6000 6008
all 6009
spec 969 0 1242
spec 968 125 6011
spec 6010 436 6012
spec 5996 436 6013
mp 538 6014 1242
mp 1074 6015 1242
spec 110 436 1242
mp 5977 6016 6017
mp 2954 5973 6018
mp 2942 1242 6019
+ 2928 1423
= 6021 0
* 1178 8
+ 6023 439
* 1354 20
+ 6025 1423
= 6026 0
* 436 972
+ 159 8
* 728 6029
= 6030 0
= 6030 940
refl 6028
law 6033
subst 6032 972 140 1242 6034
subst 6031 1037 1075 1242 6035
* 8 1349
+ 1372 6037
= 0 6030
+ 0 894
* 436 6040
+ 8 747
* 728 6042
= 6043 0
* 436 894
+ 439 6045
* 728 747
+ 1423 6047
= 6048 0
+ 1372 6045
+ 1630 6047
+ 1630 0
= 6051 6052
= 6047 0
* 8 1178
* 20 1354
= 6056 73
refl 6055
law 6058
subst 6057 1178 1349 1359 6059
* 1769 125
* 1821 0
* 20 940
= 6062 6063
spec 1754 436 1755
spec 6064 125 6065
* 437 125
* 1080 140
= 6068 1767
refl 6067
law 6070
subst 6069 437 1769 1875 6071
= 0 6068
* 1080 0
* 728 73
= 6074 6075
spec 1895 8 1896
spec 6076 125 6077
subst 6073 6067 6045 6078 6071
subst 6054 6067 6061 6072 6079
subst 6054 6061 6055 6066 6080
subst 6054 6055 6037 6060 6081
refl 6050
law 6083
subst 6053 6045 6037 6082 6084
+ 0 6047
= 6048 6086
refl 6046
law 6088
subst 6087 439 1372 1633 6089
subst 6049 6050 6038 6085 6090
* 728 11
+ 1423 940
= 6092 6093
* 1075 11
+ 1529 1335
= 6095 6096
all 6097
spec 77 436 1242
spec 6098 0 6099
spec 6094 894 6100
subst 6044 6046 6038 6091 6101
= 6029 0
+ 894 0
+ 747 0
+ 0 747
= 6105 6106
spec 18 894 1242
spec 6107 0 6108
= 6029 16
spec 1992 8 1993
refl 972
law 6112
subst 6110 161 894 6111 6113
subst 6103 6104 6040 6109 6114
subst 6032 972 6040 6115 6034
subst 6031 6041 6038 6102 6116
subst 6039 6028 6038 6117 6034
+ 6037 1372
* 20 1352
+ 6120 0
+ 0 6120
= 6121 6122
spec 18 6037 1242
spec 6123 1372 6124
+ 6037 439
+ 6120 1423
= 6127 6121
refl 6126
law 6129
subst 6128 439 1372 1633 6130
+ 0 1423
= 6026 6132
= 6025 0
* 1349 8
* 1352 20
= 6136 0
* 125 1769
* 140 1821
= 6139 0
* 894 436
* 747 0
* 20 472
= 6142 6143
spec 1754 125 1755
spec 6144 436 6145
* 161 436
* 159 728
= 6148 1356
refl 6147
law 6150
subst 6149 161 894 6111 6151
= 0 6148
* 159 0
* 140 73
= 6154 6155
spec 2002 8 2003
spec 6156 436 6157
subst 6153 6147 6138 6158 6151
subst 6140 6147 6141 6152 6159
subst 6140 6141 6037 6146 6160
* 125 437
* 140 1080
= 6163 472
refl 6162
law 6165
subst 6164 437 1769 1875 6166
spec 2051 8 2052
subst 6137 6162 6138 6167 6168
subst 6137 6138 6037 6161 6169
= 6025 1743
refl 6023
law 6172
subst 6171 1178 1349 1359 6173
subst 6134 6135 6037 6170 6174
refl 6024
law 6176
subst 6133 6023 6037 6175 6177
subst 6027 6126 6119 6131 6178
subst 6027 6119 6038 6125 6179
subst 6027 6038 6028 6118 6180
subst 6027 6028 1075 6036 6181
+ 1743 1423
= 6021 6183
subst 1355 1178 728 1242 1361
refl 2943
law 6186
subst 6184 728 1178 6185 6187
subst 6022 6024 1075 6182 6188
mp 2944 6020 6189
intro 6190
mp 2947 2948 6191
intro 6192
intro 6193
mp 973 1242 1242
intro 6195
intro 6196
mp 975 1242 6197
intro 6198
dne 6199
mp 973 6194 6200
intro 6201
mp 538 1242 1242
intro 6203
intro 6204
mp 975 1242 6205
intro 6206
dne 6207
mp 538 6202 6208
mp 2936 1242 6209
intro 6210
gen 6211
mp 978 2927 6212
intro 6213
dne 6214
intro 6215
mp 2384 2920 6216
intro 6217
mp 2387 2490 6218
intro 6219
= 263 1178
imp 6221 92
all 6222
imp 6223 92
= 0 728
imp 6225 1422
imp 267 6226
= 0 8
imp 6228 343
imp 267 6229
all 6230
= 28 1
imp 6232 92
all 6233
imp 6234 92
imp 6235 92
imp 134 92
imp 6237 297
spec 568 8 1242
spec 6238 1 6239
+ 8 20
+ 6241 1
s 6242
+ 6243 0
= 6244 6242
imp 6245 92
all 6246
imp 6247 92
+ 16 1
spec 194 6249 1242
+ 2500 20
+ 6251 0
= 6252 6242
imp 6253 92
all 6254
imp 6255 92
= 6244 6251
imp 6257 92
all 6258
imp 6259 92
+ 20 125
+ 6261 1
s 6262
+ 6263 0
+ 2513 125
= 6264 6265
imp 6266 92
all 6267
imp 6268 92
+ 6265 0
= 6270 8
imp 6271 92
all 6272
imp 6273 92
= 6264 8
imp 6275 92
all 6276
imp 6277 92
imp 6274 6278
imp 6269 6279
+ 125 140
+ 6281 1
s 6282
+ 6283 0
= 6284 20
imp 6285 92
all 6286
imp 6287 92
= 6284 8
imp 6289 92
all 6290
imp 6291 92
imp 121 6292
imp 6288 6293
all 6294
+ 263 8
s 6249
spec 138 6297 1242
spec 6295 6296 6298
spec 6280 6249 6299
+ 6297 1
= 6301 6296
spec 6258 1 1242
+ 6243 1
= 6304 0
+ 58 2787
= 0 6251
= 6251 0
+ 58 2621
+ 51 2719
+ 6309 6310
+ 2621 2719
= 6312 2787
+ 929 54
+ 3124 1
+ 6314 6315
+ 3124 54
= 6316 6317
+ 58 6314
+ 51 6315
+ 6319 6320
+ 58 6317
= 6321 6322
imp 6318 6323
imp 2559 6324
+ 3140 54
+ 3125 1
+ 6326 6327
= 6328 8
+ 58 6326
+ 51 6327
+ 6330 6331
= 6332 2566
imp 6329 6333
imp 2559 6334
all 6335
= 3324 8
+ 58 3135
+ 51 3141
+ 6338 6339
= 6340 348
imp 6337 6341
imp 2744 6342
all 6343
all 6344
+ 3150 125
= 6346 8
+ 3328 2657
= 6348 348
imp 6347 6349
imp 2744 6350
all 6351
all 6352
all 6353
spec 2765 2621 2778
spec 6354 2719 6355
spec 6345 54 6356
spec 6336 2787 6357
spec 6325 0 6358
mp 2559 6359 2616
spec 2564 8 2612
mp 2561 6361 2614
mp 2559 6362 2616
mp 6313 6360 6363
= 8 6310
= 263 6309
+ 2718 6314
= 2500 6367
+ 6367 0
= 6251 6369
imp 613 6370
imp 6368 6371
= 2513 8
= 6265 11
imp 3835 6374
imp 6373 6375
all 6376
+ 2577 20
= 6378 11
imp 613 6379
imp 2578 6380
all 6381
all 6382
spec 925 263 1242
spec 6383 8 6384
spec 6377 6309 6385
spec 6372 6310 6386
+ 51 2621
+ 2620 1
+ 58 6389
+ 6388 6390
+ 2621 6389
= 6392 2621
+ 929 1
+ 6314 6394
= 6395 6314
+ 51 6314
+ 58 6394
+ 6397 6398
= 6399 6319
imp 6396 6400
imp 2561 6401
+ 3140 1
+ 6326 6403
= 6404 8
+ 51 6326
+ 58 6403
+ 6406 6407
= 6408 2566
imp 6405 6409
imp 2561 6410
all 6411
= 3576 8
+ 51 3135
+ 58 3411
+ 6414 6415
= 6416 348
imp 6413 6417
imp 2571 6418
all 6419
all 6420
+ 3580 2579
= 6422 348
imp 6347 6423
imp 2571 6424
all 6425
all 6426
all 6427
spec 2595 2621 2608
spec 6428 6389 6429
spec 6421 54 6430
spec 6412 2621 6431
spec 6402 0 6432
mp 2561 6433 2614
spec 2645 8 2677
mp 2642 6435 2679
mp 2559 6436 2616
mp 6393 6434 6437
= 0 6390
= 54 6388
+ 2620 6314
= 54 6441
+ 6441 0
= 2500 6443
imp 117 6444
imp 6442 6445
spec 2631 6388 2634
spec 6446 6390 6447
+ 51 6389
+ 6388 6449
+ 51 6394
+ 6397 6451
= 6452 6397
imp 6396 6453
imp 2642 6454
+ 51 6403
+ 6406 6456
= 6457 2646
imp 6405 6458
imp 2642 6459
all 6460
+ 51 3411
+ 6414 6462
= 6463 348
imp 6413 6464
imp 2651 6465
all 6466
all 6467
+ 3580 2657
= 6469 348
imp 6347 6470
imp 2651 6471
all 6472
all 6473
all 6474
spec 2672 2621 2673
spec 6475 6389 6476
spec 6468 1 6477
spec 6461 2621 6478
spec 6455 0 6479
mp 2642 6480 2679
mp 6393 6481 6437
= 1 6449
= 2558 6443
imp 2683 6484
imp 6442 6485
spec 2690 6388 2691
spec 6486 6449 6487
spec 2697 2621 2699
spec 4152 54 4158
mp 2694 6490 2702
mp 2622 6489 6491
mp 6440 6488 6492
= 1 6389
spec 2707 6389 2708
spec 5693 1 5694
mp 2705 6496 2711
mp 6494 6495 6497
mp 6483 6493 6498
subst 2638 6450 6388 6482 6499
subst 2637 2558 6388 6500 2715
mp 6440 6448 6501
+ 2718 6394
= 0 6503
= 6503 0
+ 0 6389
+ 8 6394
= 6507 11
= 6394 0
= 6394 2
refl 6389
law 6511
subst 6510 2620 1 4249 6512
subst 6509 2641 1 4203 6513
refl 6506
law 6515
subst 6508 6389 1 6514 6516
+ 0 6394
= 6503 6518
refl 6390
law 6520
subst 6519 58 0 2725 6521
subst 6505 6506 2 6517 6522
subst 6505 2 0 2723 6523
subst 6504 6390 0 6524 6521
mp 6439 6502 6525
subst 2554 6391 6309 6438 6526
mp 6366 6387 6527
+ 2620 6315
= 0 6529
= 6529 0
+ 1 2719
+ 1 6315
= 6533 5
= 6315 0
= 6315 2
refl 2719
law 6537
subst 6536 2718 8 4342 6538
subst 6535 2492 8 4334 6539
refl 6532
law 6541
subst 6534 2719 8 6540 6542
+ 0 6315
= 6529 6544
refl 6310
law 6546
subst 6545 51 1 4314 6547
subst 6531 6532 4327 6543 6548
subst 6531 4327 8 4328 6549
subst 6530 6310 8 6550 6547
mp 6365 6528 6551
subst 6308 6311 6306 6364 6552
refl 6296
law 6554
subst 6307 6296 6306 6553 6555
+ 6306 6449
+ 2787 6389
= 6558 2787
+ 6317 6394
= 6560 6317
+ 6322 6451
= 6562 6322
imp 6561 6563
imp 2559 6564
+ 3125 54
+ 6566 6403
= 6567 8
+ 58 6566
+ 6569 6456
= 6570 2566
imp 6568 6571
imp 2559 6572
all 6573
= 4644 8
+ 58 3127
+ 6576 6462
= 6577 348
imp 6575 6578
imp 2744 6579
all 6580
all 6581
+ 3160 125
= 6583 8
+ 3331 2657
= 6585 348
imp 6584 6586
imp 2744 6587
all 6588
all 6589
all 6590
spec 2765 2787 2778
spec 6591 6389 6592
spec 6582 54 6593
spec 6574 2787 6594
spec 6565 0 6595
mp 2559 6596 2616
spec 2739 8 2782
mp 2559 6598 2616
mp 2559 6599 2616
mp 6559 6597 6600
= 6297 6306
+ 2718 6317
= 6243 6603
+ 6603 0
= 6304 6605
imp 2683 6606
imp 6604 6607
= 6263 8
+ 6263 1
= 6610 11
imp 2683 6611
imp 6609 6612
all 6613
= 6283 8
+ 6283 20
= 6616 11
imp 613 6617
imp 6615 6618
all 6619
all 6620
spec 925 6297 1242
spec 6621 1 6622
spec 6614 6306 6623
spec 6608 6449 6624
= 6243 0
+ 54 6249
+ 54 6242
= 6628 0
+ 58 2719
+ 6388 6630
+ 58 6315
+ 6397 6632
= 6633 6322
imp 6318 6634
imp 2561 6635
+ 58 6327
+ 6406 6637
= 6638 2566
imp 6329 6639
imp 2561 6640
all 6641
+ 58 3141
+ 6414 6643
= 6644 348
imp 6337 6645
imp 2571 6646
all 6647
all 6648
spec 6428 2719 6429
spec 6649 54 6650
spec 6642 2787 6651
spec 6636 0 6652
mp 2561 6653 2614
mp 6313 6654 6363
= 6249 6630
= 6242 0
= 6628 6443
imp 6657 6658
imp 6442 6659
= 6262 0
+ 54 6262
= 6662 11
imp 6661 6663
imp 2627 6664
all 6665
spec 2632 6249 2633
spec 6666 6388 6667
spec 6660 6630 6668
mp 6440 6669 6492
+ 6630 6449
+ 2719 6389
= 6672 2719
+ 6315 6394
= 6674 6315
+ 6632 6451
= 6676 6632
imp 6675 6677
imp 2559 6678
+ 6327 6403
= 6680 8
+ 6637 6456
= 6682 2566
imp 6681 6683
imp 2559 6684
all 6685
= 5018 8
+ 6643 6462
= 6688 348
imp 6687 6689
imp 2744 6690
all 6691
all 6692
+ 3155 125
= 6694 8
+ 4836 2657
= 6696 348
imp 6695 6697
imp 2744 6698
all 6699
all 6700
all 6701
spec 2765 2719 2778
spec 6702 6389 6703
spec 6693 54 6704
spec 6686 2719 6705
spec 6679 0 6706
mp 2559 6707 2616
spec 2832 8 2855
mp 2559 6709 2616
mp 2642 6710 2679
mp 6673 6708 6711
= 16 6630
+ 2718 6315
= 6241 6714
+ 6714 0
= 6242 6716
imp 2683 6717
imp 6715 6718
= 6261 8
= 6262 11
imp 2683 6721
imp 6720 6722
all 6723
= 6281 8
+ 6281 20
= 6726 11
imp 613 6727
imp 6725 6728
all 6729
all 6730
spec 925 16 1242
spec 6731 1 6732
spec 6724 6630 6733
spec 6719 6449 6734
= 6241 0
+ 6390 6310
+ 6389 2719
= 6738 2719
+ 6394 6315
= 6740 6315
+ 6398 6320
= 6742 6632
imp 6741 6743
imp 2559 6744
+ 6403 6327
= 6746 8
+ 6407 6331
= 6748 2566
imp 6747 6749
imp 2559 6750
all 6751
= 5221 8
+ 6415 6339
= 6754 348
imp 6753 6755
imp 2744 6756
all 6757
all 6758
+ 3422 125
= 6760 8
+ 3581 2657
= 6762 348
imp 6761 6763
imp 2744 6764
all 6765
all 6766
all 6767
spec 2765 6389 2778
spec 6768 2719 6769
spec 6759 54 6770
spec 6752 2719 6771
spec 6745 0 6772
mp 2559 6773 2616
spec 5263 8 5283
mp 2561 6775 2614
mp 2642 6776 2679
mp 6739 6774 6777
= 8 6503
+ 6503 0
= 6241 6780
imp 613 6781
imp 6779 6782
= 6261 11
imp 3835 6784
imp 40 6785
all 6786
spec 924 8 2868
spec 6787 6390 6788
spec 6783 6310 6789
mp 6439 6790 6525
mp 6365 6791 6551
subst 6736 6737 6630 6778 6792
mp 6713 6735 6793
mp 6483 6794 6498
subst 6657 6671 6630 6712 6795
mp 6656 6670 6796
subst 6629 6631 6306 6655 6797
spec 927 6249 1242
subst 6626 6627 6306 6798 6799
mp 6602 6625 6800
mp 6483 6801 6498
subst 6305 6557 6306 6601 6802
subst 6305 6306 6296 6556 6803
mp 6302 6303 6804
intro 6805
mp 6260 6300 6806
= 2501 6241
imp 6808 92
all 6809
imp 6810 92
= 2518 6261
imp 6812 92
all 6813
imp 6814 92
+ 6261 8
= 6270 6816
imp 6817 92
all 6818
imp 6819 92
imp 134 6820
imp 6815 6821
+ 2577 0
= 6823 6281
imp 6824 92
all 6825
imp 6826 92
+ 6378 0
+ 6281 8
= 6828 6829
imp 6830 92
all 6831
imp 6832 92
imp 121 6833
imp 6827 6834
all 6835
+ 54 140
+ 6837 0
= 6838 125
imp 6839 92
all 6840
imp 6841 92
+ 6837 20
+ 6843 0
= 6844 148
imp 6845 92
all 6846
imp 6847 92
imp 121 6848
imp 6842 6849
all 6850
all 6851
spec 157 263 1242
spec 6852 16 6853
spec 6836 8 6854
spec 6822 1 6855
spec 2891 8 2902
mp 267 6857 1242
spec 122 8 2905
mp 6228 6859 1242
mp 217 6858 6860
mp 6811 6856 6861
mp 6235 6862 1242
mp 6256 6807 6863
mp 6248 6250 6864
intro 6865
mp 6236 6240 6866
intro 6867
intro 6868
gen 6869
gen 6870
spec 6231 436 6871
spec 6227 159 6872
mp 6224 6873 1242
mp 1068 6874 1242
intro 6875
= 263 1423
imp 6877 92
all 6878
imp 6879 92
imp 267 6880
imp 1074 6881
spec 917 140 1242
spec 6882 20 6883
mp 1066 6884 1242
mp 318 6885 1242
mp 6224 6876 6886
mp 1074 6220 6887
intro 6888
intro 6889
intro 6890
intro 6891
intro 6892
intro 6893
gen 6894
gen 6895
gen 6896
gen 6897
gen 6898
gen 6899
gen 6900
mp 1104 1242 6901
= 62 58
* 54 206
= 234 6904
= 6904 206
= 11 140
imp 6907 92
all 6908
imp 6909 92
* 125 181
= 571 6911
imp 6912 92
all 6913
imp 6914 92
= 0 2718
* 54 9
= 1008 6917
= 2718 8
= 6917 9
imp 6920 3004
imp 6919 6921
imp 6918 6922
imp 6916 6923
imp 6915 6924
imp 6910 6925
* 140 275
= 182 6927
imp 6928 92
all 6929
imp 6930 92
= 0 3124
* 54 181
= 6911 6933
= 3124 20
= 6933 181
imp 6936 40
imp 6935 6937
imp 6934 6938
imp 6932 6939
imp 6931 6940
imp 217 6941
all 6942
= 0 3125
* 54 275
= 20 6945
= 3125 125
= 6945 275
imp 6948 612
imp 6947 6949
imp 6946 6950
imp 6944 6951
imp 5889 6952
imp 217 6953
all 6954
all 6955
* 54 570
= 20 6957
= 6957 570
imp 6959 5662
imp 3017 6960
imp 6958 6961
imp 313 6962
imp 5889 6963
imp 217 6964
all 6965
all 6966
all 6967
= 20 140
= 125 436
= 140 572
= 436 8
imp 6971 6972
imp 6970 6973
imp 6969 6974
imp 313 6975
imp 5889 6976
imp 217 6977
all 6978
all 6979
all 6980
all 6981
all 6982
= 28 728
imp 6984 92
all 6985
imp 6986 92
= 3032 20
imp 6988 92
all 6989
imp 6990 92
= 11 1075
imp 6992 92
all 6993
imp 6994 92
imp 6995 3387
imp 5986 6996
spec 227 436 1242
spec 6997 8 6998
= 182 728
imp 7000 92
all 7001
imp 7002 92
imp 7003 92
= 592 8
imp 7005 92
all 7006
imp 7007 92
imp 7008 92
= 11 125
imp 7010 92
all 7011
imp 7012 92
imp 7009 7013
spec 1020 8 1242
spec 7014 436 7015
+ 3045 728
s 7017
+ 7018 0
= 7019 7017
imp 7020 92
all 7021
imp 7022 92
+ 3054 436
spec 194 7024 1242
+ 8 140
+ 7026 728
+ 7027 181
+ 7028 0
= 7029 7017
imp 7030 92
all 7031
imp 7032 92
= 7019 7028
imp 7034 92
all 7035
imp 7036 92
+ 3071 1075
s 7038
+ 7039 0
+ 20 436
+ 7041 1075
+ 7042 275
= 7040 7043
imp 7044 92
all 7045
imp 7046 92
+ 7043 0
= 7048 8
imp 7049 92
all 7050
imp 7051 92
= 7040 8
imp 7053 92
all 7054
imp 7055 92
imp 7052 7056
imp 7047 7057
+ 3095 1132
s 7059
+ 7060 0
= 7061 20
imp 7062 92
all 7063
imp 7064 92
= 7061 8
imp 7066 92
all 7067
imp 7068 92
imp 121 7069
imp 7065 7070
all 7071
+ 0 125
+ 7073 436
+ 7074 9
s 7024
spec 138 7076 1242
spec 7072 7075 7077
spec 7058 7024 7078
+ 7076 1
= 7080 7075
spec 7035 1 1242
+ 7018 1
= 7083 0
+ 3134 3160
+ 3125 7085
+ 929 7086
+ 2718 7087
+ 58 7088
= 0 7028
= 7028 0
+ 3125 3156
+ 929 7092
+ 2620 7093
+ 58 7094
+ 51 4003
+ 7095 7096
+ 7094 4003
= 7098 7088
+ 3126 3179
+ 3140 7100
+ 929 7101
+ 3124 3874
+ 7102 7103
+ 3149 4514
+ 3126 7105
+ 3140 7106
+ 3124 7107
= 7104 7108
+ 58 7102
+ 51 7103
+ 7110 7111
+ 58 7108
= 7112 7113
imp 7109 7114
imp 2559 7115
+ 3154 3198
+ 3134 7117
+ 3140 7118
+ 3125 3887
+ 7119 7120
= 7121 8
+ 58 7119
+ 51 7120
+ 7123 7124
= 7125 2566
imp 7122 7126
imp 2559 7127
all 7128
+ 3191 4914
+ 3177 7130
+ 3149 7131
+ 3134 7132
+ 3126 3901
+ 7133 7134
= 7135 8
+ 58 7133
+ 51 7134
+ 7137 7138
= 7139 348
imp 7136 7140
imp 2744 7141
all 7142
all 7143
* 54 1119
+ 7145 1
+ 3211 7146
+ 3196 7147
+ 3172 7148
+ 3149 7149
+ 7150 125
= 7151 8
+ 58 7150
+ 7153 2657
= 7154 348
imp 7152 7155
imp 2744 7156
all 7157
all 7158
all 7159
spec 2765 7094 2778
spec 7160 4003 7161
spec 7144 54 7162
spec 7129 7088 7163
spec 7116 0 7164
mp 2559 7165 2616
+ 7093 3862
= 7167 7087
+ 7101 3874
= 7169 7107
+ 51 7101
+ 7171 3879
+ 58 7107
= 7172 7173
imp 7170 7174
imp 2561 7175
+ 7118 3887
= 7177 8
+ 51 7118
+ 7179 3892
= 7180 2566
imp 7178 7181
imp 2561 7182
all 7183
+ 7132 3901
= 7185 8
+ 51 7132
+ 7187 3904
= 7188 348
imp 7186 7189
imp 2571 7190
all 7191
all 7192
+ 7149 125
= 7194 8
+ 51 7149
+ 7196 2579
= 7197 348
imp 7195 7198
imp 2571 7199
all 7200
all 7201
all 7202
spec 2595 7093 2608
spec 7203 3862 7204
spec 7193 54 7205
spec 7184 7087 7206
spec 7176 8 7207
mp 2561 7208 2614
+ 7092 3861
= 7210 7086
+ 7100 3873
= 7212 7106
+ 51 7100
+ 7214 3930
+ 51 7106
= 7215 7216
imp 7213 7217
imp 2642 7218
+ 7117 3886
= 7220 8
+ 51 7117
+ 7222 3939
= 7223 2646
imp 7221 7224
imp 2642 7225
all 7226
+ 7131 3900
= 7228 8
+ 51 7131
+ 7230 3949
= 7231 348
imp 7229 7232
imp 2651 7233
all 7234
all 7235
+ 7148 125
= 7237 8
+ 51 7148
+ 7239 2657
= 7240 348
imp 7238 7241
imp 2651 7242
all 7243
all 7244
all 7245
spec 2672 7092 2673
spec 7246 3861 7247
spec 7236 1 7248
spec 7227 7086 7249
spec 7219 20 7250
mp 2642 7251 2679
+ 3156 3419
= 7253 7085
+ 3179 3434
= 7255 7105
+ 58 3179
+ 7257 3969
+ 58 7105
= 7258 7259
imp 7256 7260
imp 2559 7261
+ 3198 3450
= 7263 8
+ 58 3198
+ 7265 3976
= 7266 2566
imp 7264 7267
imp 2559 7268
all 7269
+ 7130 3467
= 7271 8
+ 58 7130
+ 7273 3984
= 7274 348
imp 7272 7275
imp 2744 7276
all 7277
all 7278
+ 7147 125
= 7280 8
+ 58 7147
+ 7282 2657
= 7283 348
imp 7281 7284
imp 2744 7285
all 7286
all 7287
all 7288
spec 2765 3156 2778
spec 7289 3419 7290
spec 7279 54 7291
spec 7270 7085 7292
spec 7262 125 7293
mp 2559 7294 2616
+ 3155 3150
= 7296 3160
+ 3178 3173
= 7298 4514
+ 3338 3588
+ 51 4514
= 7300 7301
imp 7299 7302
imp 2642 7303
+ 3197 3192
= 7305 8
+ 3347 3597
= 7307 2646
imp 7306 7308
imp 2642 7309
all 7310
+ 4914 3212
= 7312 8
+ 51 4914
+ 7314 3605
= 7315 348
imp 7313 7316
imp 2651 7317
all 7318
all 7319
+ 7146 125
= 7321 8
+ 51 7146
+ 7323 2657
= 7324 348
imp 7322 7325
imp 2651 7326
all 7327
all 7328
all 7329
spec 2672 3155 2673
spec 7330 3150 7331
spec 7320 1 7332
spec 7311 3160 7333
spec 7304 140 7334
mp 2642 7335 2679
+ 2556 2555
= 7337 2552
imp 2561 7338
imp 2559 7339
= 2560 8
= 7337 2566
imp 7341 7342
imp 2559 7343
all 7344
= 7337 348
imp 7341 7346
imp 2744 7347
all 7348
all 7349
spec 2851 54 2852
spec 7350 54 7351
spec 7345 54 7352
spec 7340 436 7353
mp 2559 7354 2616
mp 2561 7355 2614
mp 7297 7336 7356
mp 7254 7295 7357
mp 7211 7252 7358
mp 7168 7209 7359
mp 7099 7166 7360
= 9 7096
= 7074 7095
+ 2718 7102
= 7027 7364
= 181 0
+ 7364 0
= 7028 7367
imp 7366 7368
imp 7365 7369
= 7042 8
= 275 0
= 7043 11
imp 7372 7373
imp 7371 7374
all 7375
+ 125 728
+ 7377 1132
= 7378 8
+ 7378 20
= 7380 11
imp 613 7381
imp 7379 7382
all 7383
all 7384
spec 925 7074 1242
spec 7385 9 7386
spec 7376 7095 7387
spec 7370 7096 7388
= 7027 0
+ 58 4271
+ 51 4427
+ 7391 7392
+ 4271 4427
= 7394 7094
+ 929 3876
+ 929 3181
+ 7396 7397
= 7398 7102
+ 58 7396
+ 51 7397
+ 7400 7401
= 7402 7110
imp 7399 7403
imp 2559 7404
+ 3140 3889
+ 3140 3200
+ 7406 7407
= 7408 8
+ 58 7406
+ 51 7407
+ 7410 7411
= 7412 2566
imp 7409 7413
imp 2559 7414
all 7415
+ 3177 5343
+ 3149 7417
+ 3134 7418
+ 3172 7130
+ 3149 7420
+ 3134 7421
+ 7419 7422
= 7423 8
+ 58 7419
+ 51 7422
+ 7425 7426
= 7427 348
imp 7424 7428
imp 2744 7429
all 7430
all 7431
* 1 1119
+ 7433 1
+ 3211 7434
+ 3196 7435
+ 3172 7436
+ 3149 7437
+ 7438 125
= 7439 8
+ 58 7438
+ 7441 2657
= 7442 348
imp 7440 7443
imp 2744 7444
all 7445
all 7446
all 7447
spec 2765 4271 2778
spec 7448 4427 7449
spec 7432 54 7450
spec 7416 7094 7451
spec 7405 0 7452
mp 2559 7453 2616
+ 3864 3158
= 7455 7093
+ 3876 3181
= 7457 7101
+ 3880 3185
= 7459 7171
imp 7458 7460
imp 2642 7461
+ 3889 3200
= 7463 8
+ 3893 3204
= 7465 2646
imp 7464 7466
imp 2642 7467
all 7468
+ 7418 7421
= 7470 8
+ 51 7418
+ 51 7421
+ 7472 7473
= 7474 348
imp 7471 7475
imp 2651 7476
all 7477
all 7478
+ 7437 125
= 7480 8
+ 51 7437
+ 7482 2657
= 7483 348
imp 7481 7484
imp 2651 7485
all 7486
all 7487
all 7488
spec 2672 3864 2673
spec 7489 3158 7490
spec 7479 1 7491
spec 7469 7093 7492
spec 7462 8 7493
mp 2642 7494 2679
+ 3863 3157
= 7496 7092
+ 3875 3180
= 7498 7100
+ 3931 3246
= 7500 7214
imp 7499 7501
imp 2642 7502
+ 3888 3199
= 7504 8
+ 3940 3255
= 7506 2646
imp 7505 7507
imp 2642 7508
all 7509
+ 7417 7420
= 7511 8
+ 51 7417
+ 51 7420
+ 7513 7514
= 7515 348
imp 7512 7516
imp 2651 7517
all 7518
all 7519
+ 7436 125
= 7521 8
+ 51 7436
+ 7523 2657
= 7524 348
imp 7522 7525
imp 2651 7526
all 7527
all 7528
all 7529
spec 2672 3863 2673
spec 7530 3157 7531
spec 7520 1 7532
spec 7510 7092 7533
spec 7503 20 7534
mp 2642 7535 2679
+ 3662 3156
= 7537 3156
+ 3674 3179
= 7539 3179
+ 3970 3292
= 7541 7257
imp 7540 7542
imp 2559 7543
+ 3687 3198
= 7545 8
+ 3977 3301
= 7547 2566
imp 7546 7548
imp 2559 7549
all 7550
+ 5343 7130
= 7552 8
+ 58 5343
+ 51 7130
+ 7554 7555
= 7556 348
imp 7553 7557
imp 2744 7558
all 7559
all 7560
+ 7435 125
= 7562 8
+ 58 7435
+ 7564 2657
= 7565 348
imp 7563 7566
imp 2744 7567
all 7568
all 7569
all 7570
spec 2765 3662 2778
spec 7571 3156 7572
spec 7561 54 7573
spec 7551 3156 7574
spec 7544 125 7575
mp 2559 7576 2616
= 5229 3178
+ 3796 3338
= 7579 3338
imp 7578 7580
imp 2642 7581
+ 3802 3347
= 7583 2646
imp 5237 7584
imp 2642 7585
all 7586
+ 5120 4914
= 7588 8
+ 5463 7314
= 7590 348
imp 7589 7591
imp 2651 7592
all 7593
all 7594
+ 7434 125
= 7596 8
+ 51 7434
+ 7598 2657
= 7599 348
imp 7597 7600
imp 2651 7601
all 7602
all 7603
all 7604
spec 2672 3422 2673
spec 7605 3155 7606
spec 7595 1 7607
spec 7587 3155 7608
spec 7582 140 7609
mp 2642 7610 2679
spec 5263 436 5283
mp 2561 7612 2614
mp 2642 7613 2679
mp 5224 7611 7614
mp 7538 7577 7615
mp 7497 7536 7616
mp 7456 7495 7617
mp 7395 7454 7618
= 436 7392
= 7073 7391
+ 2718 7396
= 7026 7622
+ 7622 0
= 7027 7624
imp 3387 7625
imp 7623 7626
= 7041 8
= 1075 0
= 7042 11
imp 7629 7630
imp 7628 7631
all 7632
= 7377 8
+ 7377 20
= 7635 11
imp 613 7636
imp 7634 7637
all 7638
all 7639
spec 925 7073 1242
spec 7640 436 7641
spec 7633 7391 7642
spec 7627 7392 7643
= 7026 0
+ 2620 4032
+ 58 7646
+ 51 4271
+ 7647 7648
+ 7646 4271
= 7650 4271
+ 929 4041
+ 7652 7396
= 7653 7396
+ 58 7652
+ 51 7396
+ 7655 7656
= 7657 7400
imp 7654 7658
imp 2559 7659
+ 3140 4051
+ 7661 7406
= 7662 8
+ 58 7661
+ 51 7406
+ 7664 7665
= 7666 2566
imp 7663 7667
imp 2559 7668
all 7669
+ 3149 5344
+ 3134 7671
+ 7672 7419
= 7673 8
+ 58 7672
+ 51 7419
+ 7675 7676
= 7677 348
imp 7674 7678
imp 2744 7679
all 7680
all 7681
+ 3191 7435
+ 3172 7683
+ 3149 7684
+ 7685 125
= 7686 8
+ 58 7685
+ 7688 2657
= 7689 348
imp 7687 7690
imp 2744 7691
all 7692
all 7693
all 7694
spec 2765 7646 2778
spec 7695 4271 7696
spec 7682 54 7697
spec 7670 4271 7698
spec 7660 0 7699
mp 2559 7700 2616
+ 4032 3864
= 7702 3864
+ 4041 3876
= 7704 3876
+ 4521 3880
= 7706 3880
imp 7705 7707
imp 2642 7708
+ 4051 3889
= 7710 8
+ 4534 3893
= 7712 2646
imp 7711 7713
imp 2642 7714
all 7715
+ 7671 7418
= 7717 8
+ 51 7671
+ 7719 7472
= 7720 348
imp 7718 7721
imp 2651 7722
all 7723
all 7724
+ 7684 125
= 7726 8
+ 51 7684
+ 7728 2657
= 7729 348
imp 7727 7730
imp 2651 7731
all 7732
all 7733
all 7734
spec 2672 4032 2673
spec 7735 3864 7736
spec 7725 1 7737
spec 7716 3864 7738
spec 7709 8 7739
mp 2642 7740 2679
+ 3663 3863
= 7742 3863
+ 3675 3875
= 7744 3875
+ 4087 3931
= 7746 3931
imp 7745 7747
imp 2642 7748
+ 3688 3888
= 7750 8
+ 4095 3940
= 7752 2646
imp 7751 7753
imp 2642 7754
all 7755
+ 5344 7417
= 7757 8
+ 51 5344
+ 7759 7513
= 7760 348
imp 7758 7761
imp 2651 7762
all 7763
all 7764
+ 7683 125
= 7766 8
+ 51 7683
+ 7768 2657
= 7769 348
imp 7767 7770
imp 2651 7771
all 7772
all 7773
all 7774
spec 2672 3663 2673
spec 7775 3863 7776
spec 7765 1 7777
spec 7756 3863 7778
spec 7749 20 7779
mp 2642 7780 2679
= 5605 3674
+ 3771 3970
= 7783 3970
imp 7782 7784
imp 2561 7785
+ 3779 3977
= 7787 2566
imp 5613 7788
imp 2561 7789
all 7790
+ 5343 5343
= 7792 8
+ 5426 7554
= 7794 348
imp 7793 7795
imp 2571 7796
all 7797
all 7798
+ 51 7435
+ 7800 2579
= 7801 348
imp 7563 7802
imp 2571 7803
all 7804
all 7805
all 7806
spec 2595 3662 2608
spec 7807 3662 7808
spec 7799 54 7809
spec 7791 3662 7810
spec 7786 125 7811
mp 2561 7812 2614
= 5448 3437
= 5629 3796
imp 7814 7815
imp 2642 7816
= 5634 2646
imp 5456 7818
imp 2642 7819
all 7820
+ 5120 5120
= 7822 8
+ 5463 5463
= 7824 348
imp 7823 7825
imp 2651 7826
all 7827
all 7828
spec 7605 3422 7606
spec 7829 1 7830
spec 7821 3422 7831
spec 7817 140 7832
mp 2642 7833 2679
spec 5480 436 5500
mp 2642 7835 2679
mp 2642 7836 2679
mp 5443 7834 7837
mp 5600 7813 7838
mp 7743 7781 7839
mp 7703 7741 7840
mp 7651 7701 7841
= 125 7648
= 0 7647
+ 2718 7652
= 8 7845
+ 7845 0
= 7026 7847
imp 3630 7848
imp 7846 7849
= 7041 11
imp 3381 7851
imp 40 7852
all 7853
spec 924 125 2868
spec 7854 7647 7855
spec 7850 7648 7856
= 0 7845
= 7845 0
+ 0 7646
+ 8 7652
= 7861 11
= 7652 0
+ 1 4032
+ 1 4041
= 7865 5
= 4041 0
+ 1 3675
= 7868 5
= 3675 0
+ 1 3674
= 7871 5
= 3674 0
+ 1 3437
= 7874 5
= 3437 0
= 3437 2
spec 52 436 1242
refl 3422
law 7879
subst 7877 3149 1 7878 7880
subst 7876 2641 1 4203 7881
refl 4213
law 7883
subst 7875 3422 1 7882 7884
+ 0 3437
= 3674 7886
refl 3662
law 7888
subst 7887 3134 1 4217 7889
subst 7873 4213 2641 7885 7890
subst 7873 2641 1 4203 7891
refl 4209
law 7893
subst 7872 3662 1 7892 7894
+ 0 3674
= 3675 7896
refl 3663
law 7898
subst 7897 3140 1 4227 7899
subst 7870 4209 2641 7895 7900
subst 7870 2641 1 4203 7901
refl 4205
law 7903
subst 7869 3663 1 7902 7904
+ 0 3675
= 4041 7906
refl 4032
law 7908
subst 7907 929 1 4238 7909
subst 7867 4205 2641 7905 7910
subst 7867 2641 1 4203 7911
refl 7864
law 7913
subst 7866 4032 1 7912 7914
+ 0 4041
= 7652 7916
refl 7646
law 7918
subst 7917 2620 1 4249 7919
subst 7863 7864 2641 7915 7920
subst 7863 2641 1 4203 7921
refl 7860
law 7923
subst 7862 7646 1 7922 7924
+ 0 7652
= 7845 7926
refl 7647
law 7928
subst 7927 58 0 2725 7929
subst 7859 7860 2 7925 7930
subst 7859 2 0 2723 7931
subst 7858 7647 0 7932 7929
mp 7844 7857 7933
+ 2620 7396
= 0 7935
= 7935 0
+ 1 4271
+ 1 7396
= 7939 5
= 7396 0
+ 1 3876
= 7942 5
= 3876 0
+ 1 3875
= 7945 5
= 3875 0
+ 140 3674
= 7948 141
refl 4287
law 7950
subst 7949 3662 1 7892 7951
= 3875 7896
refl 3863
law 7954
subst 7953 3125 125 4387 7955
subst 7947 4287 2529 7952 7956
subst 7947 2529 125 4379 7957
refl 4281
law 7959
subst 7946 3863 125 7958 7960
+ 0 3875
= 3876 7962
refl 3864
law 7964
subst 7963 929 1 4238 7965
subst 7944 4281 2843 7961 7966
subst 7944 2843 125 4365 7967
refl 4277
law 7969
subst 7943 3864 125 7968 7970
+ 0 3876
= 7396 7972
refl 4271
law 7974
subst 7973 2620 1 4249 7975
subst 7941 4277 2843 7971 7976
subst 7941 2843 125 4365 7977
refl 7938
law 7979
subst 7940 4271 125 7978 7980
+ 0 7396
= 7935 7982
refl 7648
law 7984
subst 7983 51 1 4314 7985
subst 7937 7938 2843 7981 7986
subst 7937 2843 125 4365 7987
subst 7936 7648 125 7988 7985
mp 7843 7934 7989
subst 7645 7649 7391 7842 7990
mp 7621 7644 7991
+ 2620 7397
= 0 7993
= 7993 0
spec 6 436 1242
+ 1 4427
+ 1 7397
= 7998 5
= 7397 0
+ 1 3181
= 8001 5
= 3181 0
+ 1 3180
= 8004 5
= 3180 0
+ 1 3179
= 8007 5
= 3179 0
+ 1 3178
= 8010 5
= 3178 0
+ 436 1
add0 436
law 8014
= 3178 2
spec 59 436 1242
refl 3155
law 8018
subst 8016 3154 436 8017 8019
subst 8012 8013 436 8015 8020
refl 4445
law 8022
subst 8011 3155 436 8021 8023
+ 0 3178
= 3179 8025
refl 3156
law 8027
subst 8026 3134 1 4217 8028
subst 8009 4445 2596 8024 8029
subst 8009 2596 436 7996 8030
refl 4441
law 8032
subst 8008 3156 436 8031 8033
+ 0 3179
= 3180 8035
refl 3157
law 8037
subst 8036 3140 1 4227 8038
subst 8006 4441 2596 8034 8039
subst 8006 2596 436 7996 8040
refl 4437
law 8042
subst 8005 3157 436 8041 8043
+ 0 3180
= 3181 8045
refl 3158
law 8047
subst 8046 929 1 4238 8048
subst 8003 4437 2596 8044 8049
subst 8003 2596 436 7996 8050
refl 4433
law 8052
subst 8002 3158 436 8051 8053
+ 0 3181
= 7397 8055
refl 4427
law 8057
subst 8056 2620 1 4249 8058
subst 8000 4433 2596 8054 8059
subst 8000 2596 436 7996 8060
refl 7997
law 8062
subst 7999 4427 436 8061 8063
+ 0 7397
= 7993 8065
refl 7392
law 8067
subst 8066 51 1 4314 8068
subst 7995 7997 2596 8064 8069
subst 7995 2596 436 7996 8070
subst 7994 7392 436 8071 8068
mp 7620 7992 8072
subst 7390 7393 7095 7619 8073
mp 7363 7389 8074
= 2513 0
+ 51 4140
+ 51 4195
+ 8077 8078
+ 4140 4195
= 8080 4003
+ 929 3874
+ 3124 4041
+ 8082 8083
= 8084 7103
+ 51 8082
+ 51 8083
+ 8086 8087
= 8088 7111
imp 8085 8089
imp 2642 8090
+ 3140 3887
+ 3125 4051
+ 8092 8093
= 8094 8
+ 51 8092
+ 51 8093
+ 8096 8097
= 8098 2646
imp 8095 8099
imp 2642 8100
all 8101
+ 3134 3901
+ 3126 7671
+ 8103 8104
= 8105 8
+ 51 8103
+ 51 8104
+ 8107 8108
= 8109 348
imp 8106 8110
imp 2651 8111
all 8112
all 8113
+ 7433 54
+ 3211 8115
+ 3191 8116
+ 3172 8117
+ 3149 8118
+ 8119 125
= 8120 8
+ 51 8119
+ 8122 2657
= 8123 348
imp 8121 8124
imp 2651 8125
all 8126
all 8127
all 8128
spec 2672 4140 2673
spec 8129 4195 8130
spec 8114 1 8131
spec 8102 4003 8132
spec 8091 0 8133
mp 2642 8134 2679
= 4042 3874
= 4046 3879
imp 8136 8137
imp 2561 8138
= 4056 2566
imp 4053 8140
imp 2561 8141
all 8142
+ 3901 7671
= 8144 8
+ 58 7671
+ 4062 8146
= 8147 348
imp 8145 8148
imp 2571 8149
all 8150
all 8151
+ 8118 125
= 8153 8
+ 51 8118
+ 8155 2579
= 8156 348
imp 8154 8157
imp 2571 8158
all 8159
all 8160
all 8161
spec 2595 3862 2608
spec 8162 4032 8163
spec 8152 54 8164
spec 8143 3862 8165
spec 8139 8 8166
mp 2561 8167 2614
= 4085 3873
= 4088 3930
imp 8169 8170
imp 2642 8171
= 4096 2646
imp 4094 8173
imp 2642 8174
all 8175
+ 3900 5344
= 8177 8
+ 3949 7759
= 8179 348
imp 8178 8180
imp 2651 8181
all 8182
all 8183
+ 8117 125
= 8185 8
+ 51 8117
+ 8187 2657
= 8188 348
imp 8186 8189
imp 2651 8190
all 8191
all 8192
all 8193
spec 2672 3861 2673
spec 8194 3663 8195
spec 8184 1 8196
spec 8176 3861 8197
spec 8172 20 8198
mp 2642 8199 2679
= 3769 3434
= 4111 3969
imp 8201 8202
imp 2642 8203
= 4116 2646
imp 3778 8205
imp 2642 8206
all 8207
+ 3467 5343
= 8209 8
+ 3984 5426
= 8211 348
imp 8210 8212
imp 2651 8213
all 8214
all 8215
+ 8116 125
= 8217 8
+ 51 8116
+ 8219 2657
= 8220 348
imp 8218 8221
imp 2651 8222
all 8223
all 8224
all 8225
spec 2672 3419 2673
spec 8226 3662 8227
spec 8216 1 8228
spec 8208 3419 8229
spec 8204 125 8230
mp 2642 8231 2679
= 3586 3173
= 3797 3588
imp 8233 8234
imp 2642 8235
= 3803 2646
imp 3596 8237
imp 2642 8238
all 8239
+ 3212 5120
= 8241 8
+ 3605 5463
= 8243 348
imp 8242 8244
imp 2651 8245
all 8246
all 8247
+ 8115 125
= 8249 8
+ 51 8115
+ 8251 2657
= 8252 348
imp 8250 8253
imp 2651 8254
all 8255
all 8256
all 8257
spec 2672 3150 2673
spec 8258 3422 8259
spec 8248 1 8260
spec 8240 3150 8261
spec 8236 140 8262
mp 2642 8263 2679
spec 2645 436 2677
mp 2642 8265 2679
mp 2559 8266 2616
mp 3579 8264 8267
mp 3763 8232 8268
mp 4079 8200 8269
mp 4034 8168 8270
mp 8081 8135 8271
= 8 8078
= 54 8077
+ 2620 8082
= 54 8275
+ 8275 0
= 2513 8277
imp 613 8278
imp 8276 8279
= 2577 11
imp 3835 8281
imp 2627 8282
all 8283
spec 2632 8 2633
spec 8284 8077 8285
spec 8280 8078 8286
spec 2697 4140 2699
= 54 3862
spec 4152 3862 4158
= 54 3861
spec 4162 3861 4168
= 54 3419
spec 4172 3419 4178
= 54 3150
spec 4181 3150 4187
= 54 4182
imp 2637 8297
+ 3191 0
= 8 8299
imp 117 8300
all 8301
spec 934 436 1242
spec 8302 54 8303
spec 8298 54 8304
mp 2694 8305 2702
mp 8295 8296 8306
mp 8293 8294 8307
mp 8291 8292 8308
mp 8289 8290 8309
mp 4141 8288 8310
mp 8274 8287 8311
+ 2620 8083
= 0 8313
= 8313 0
+ 1 4195
+ 1 8083
= 8317 5
= 8083 0
+ 20 4041
= 8320 28
refl 4199
law 8322
subst 8321 4032 1 7912 8323
= 8083 7916
refl 4195
law 8326
subst 8325 2718 8 4342 8327
subst 8319 4199 2492 8324 8328
subst 8319 2492 8 4334 8329
refl 8316
law 8331
subst 8318 4195 8 8330 8332
+ 0 8083
= 8313 8334
refl 8078
law 8336
subst 8335 51 1 4314 8337
subst 8315 8316 4327 8333 8338
subst 8315 4327 8 4328 8339
subst 8314 8078 8 8340 8337
mp 8273 8312 8341
subst 8076 8079 7096 8272 8342
spec 927 8 1242
subst 7366 2500 7096 8343 8344
mp 7362 8075 8345
subst 7091 7097 7089 7361 8346
refl 7075
law 8348
subst 7090 7075 7089 8347 8349
+ 51 7646
+ 7089 8351
+ 7088 7646
= 8353 7088
+ 7108 7652
= 8355 7108
+ 51 7652
+ 7113 8357
= 8358 7113
imp 8356 8359
imp 2559 8360
+ 3172 4527
+ 3154 8362
+ 3134 8363
+ 3125 8364
+ 8365 7661
= 8366 8
+ 58 8365
+ 51 7661
+ 8368 8369
= 8370 2566
imp 8367 8371
imp 2559 8372
all 8373
+ 3191 4542
+ 3177 8375
+ 3149 8376
+ 3126 8377
+ 8378 7672
= 8379 8
+ 58 8378
+ 51 7672
+ 8381 8382
= 8383 348
imp 8380 8384
imp 2744 8385
all 8386
all 8387
+ 7145 54
+ 3211 8389
+ 3196 8390
+ 3172 8391
+ 3154 8392
+ 8393 125
= 8394 8
+ 58 8393
+ 8396 2657
= 8397 348
imp 8395 8398
imp 2744 8399
all 8400
all 8401
all 8402
spec 2765 7088 2778
spec 8403 7646 8404
spec 8388 54 8405
spec 8374 7088 8406
spec 8361 0 8407
mp 2559 8408 2616
+ 7087 4032
= 8410 7087
+ 7107 4041
= 8412 7107
+ 7173 4521
= 8414 7173
imp 8413 8415
imp 2559 8416
+ 8364 4051
= 8418 8
+ 58 8364
+ 8420 4534
= 8421 2566
imp 8419 8422
imp 2559 8423
all 8424
+ 8377 7671
= 8426 8
+ 58 8377
+ 8428 7719
= 8429 348
imp 8427 8430
imp 2744 8431
all 8432
all 8433
+ 8392 125
= 8435 8
+ 58 8392
+ 8437 2657
= 8438 348
imp 8436 8439
imp 2744 8440
all 8441
all 8442
all 8443
spec 2765 7087 2778
spec 8444 4032 8445
spec 8434 54 8446
spec 8425 7087 8447
spec 8417 8 8448
mp 2559 8449 2616
+ 7086 3663
= 8451 7086
+ 7106 3675
= 8453 7106
+ 7216 4087
= 8455 7216
imp 8454 8456
imp 2642 8457
+ 8363 3688
= 8459 8
+ 51 8363
+ 8461 4095
= 8462 2646
imp 8460 8463
imp 2642 8464
all 8465
+ 8376 5344
= 8467 8
+ 51 8376
+ 8469 7759
= 8470 348
imp 8468 8471
imp 2651 8472
all 8473
all 8474
+ 8391 125
= 8476 8
+ 51 8391
+ 8478 2657
= 8479 348
imp 8477 8480
imp 2651 8481
all 8482
all 8483
all 8484
spec 2672 7086 2673
spec 8485 3663 8486
spec 8475 1 8487
spec 8466 7086 8488
spec 8458 20 8489
mp 2642 8490 2679
+ 7085 3662
= 8492 7085
+ 7105 3674
= 8494 7105
+ 7259 3771
= 8496 7259
imp 8495 8497
imp 2559 8498
+ 8362 3687
= 8500 8
+ 58 8362
+ 8502 3779
= 8503 2566
imp 8501 8504
imp 2559 8505
all 8506
+ 8375 5343
= 8508 8
+ 58 8375
+ 8510 5426
= 8511 348
imp 8509 8512
imp 2744 8513
all 8514
all 8515
+ 8390 125
= 8517 8
+ 58 8390
+ 8519 2657
= 8520 348
imp 8518 8521
imp 2744 8522
all 8523
all 8524
all 8525
spec 2765 7085 2778
spec 8526 3662 8527
spec 8516 54 8528
spec 8507 7085 8529
spec 8499 125 8530
mp 2559 8531 2616
= 4652 4514
+ 7301 3796
= 8534 7301
imp 8533 8535
imp 2642 8536
+ 51 4527
+ 8538 3802
= 8539 2646
imp 4661 8540
imp 2642 8541
all 8542
+ 4542 5120
= 8544 8
+ 51 4542
+ 8546 5463
= 8547 348
imp 8545 8548
imp 2651 8549
all 8550
all 8551
+ 8389 125
= 8553 8
+ 51 8389
+ 8555 2657
= 8556 348
imp 8554 8557
imp 2651 8558
all 8559
all 8560
all 8561
spec 2672 3160 2673
spec 8562 3422 8563
spec 8552 1 8564
spec 8543 3160 8565
spec 8537 140 8566
mp 2642 8567 2679
spec 2739 436 2782
mp 2559 8569 2616
mp 2559 8570 2616
mp 4647 8568 8571
mp 8493 8532 8572
mp 8452 8491 8573
mp 8411 8450 8574
mp 8354 8409 8575
= 1 8351
= 7076 7089
+ 2718 7108
= 7018 8579
+ 8579 0
= 7083 8581
imp 2683 8582
imp 8580 8583
= 7039 8
+ 7039 1
= 8586 11
imp 2683 8587
imp 8585 8588
all 8589
= 7060 8
+ 7060 20
= 8592 11
imp 613 8593
imp 8591 8594
all 8595
all 8596
spec 925 7076 1242
spec 8597 1 8598
spec 8590 7089 8599
spec 8584 8351 8600
= 7018 0
+ 54 7024
+ 54 7017
= 8604 0
+ 2718 7093
+ 58 8606
+ 8077 8607
+ 4140 8606
= 8609 7088
+ 3124 7101
+ 8082 8611
= 8612 7108
+ 58 8611
+ 8086 8614
= 8615 7113
imp 8613 8616
imp 2561 8617
+ 3125 7118
+ 8092 8619
= 8620 8
+ 58 8619
+ 8096 8622
= 8623 2566
imp 8621 8624
imp 2561 8625
all 8626
+ 3126 7132
+ 8103 8628
= 8629 8
+ 58 8628
+ 8107 8631
= 8632 348
imp 8630 8633
imp 2571 8634
all 8635
all 8636
+ 8122 2579
= 8638 348
imp 8121 8639
imp 2571 8640
all 8641
all 8642
all 8643
spec 2595 4140 2608
spec 8644 8606 8645
spec 8637 54 8646
spec 8627 7088 8647
spec 8618 0 8648
mp 2561 8649 2614
+ 3862 7093
= 8651 7087
+ 3874 7101
= 8653 7107
+ 58 7101
+ 4044 8655
= 8656 7173
imp 8654 8657
imp 2561 8658
+ 3887 7118
= 8660 8
+ 58 7118
+ 4054 8662
= 8663 2566
imp 8661 8664
imp 2561 8665
all 8666
+ 3901 7132
= 8668 8
+ 58 7132
+ 4062 8670
= 8671 348
imp 8669 8672
imp 2571 8673
all 8674
all 8675
spec 8162 7093 8163
spec 8676 54 8677
spec 8667 7087 8678
spec 8659 8 8679
mp 2561 8680 2614
+ 3861 7092
= 8682 7086
+ 3873 7100
= 8684 7106
+ 3930 7214
= 8686 7216
imp 8685 8687
imp 2642 8688
+ 3886 7117
= 8690 8
+ 3939 7222
= 8692 2646
imp 8691 8693
imp 2642 8694
all 8695
+ 3900 7131
= 8697 8
+ 3949 7230
= 8699 348
imp 8698 8700
imp 2651 8701
all 8702
all 8703
spec 8194 7092 8195
spec 8704 1 8705
spec 8696 7086 8706
spec 8689 20 8707
mp 2642 8708 2679
+ 3419 3156
= 8710 7085
+ 3434 3179
= 8712 7105
+ 3969 7257
= 8714 7259
imp 8713 8715
imp 2561 8716
+ 3450 3198
= 8718 8
+ 3976 7265
= 8720 2566
imp 8719 8721
imp 2561 8722
all 8723
+ 3467 7130
= 8725 8
+ 3984 7273
= 8727 348
imp 8726 8728
imp 2571 8729
all 8730
all 8731
+ 8219 2579
= 8733 348
imp 8218 8734
imp 2571 8735
all 8736
all 8737
all 8738
spec 2595 3419 2608
spec 8739 3156 8740
spec 8732 54 8741
spec 8724 7085 8742
spec 8717 125 8743
mp 2561 8744 2614
= 3335 4514
+ 3588 3338
= 8747 7301
imp 8746 8748
imp 2642 8749
+ 3597 3347
= 8751 2646
imp 3345 8752
imp 2642 8753
all 8754
+ 3212 4914
= 8756 8
+ 3605 7314
= 8758 348
imp 8757 8759
imp 2651 8760
all 8761
all 8762
spec 8258 3155 8259
spec 8763 1 8764
spec 8755 3160 8765
spec 8750 140 8766
mp 2642 8767 2679
spec 2564 436 2612
mp 2561 8769 2614
mp 2559 8770 2616
mp 3327 8768 8771
mp 8711 8745 8772
mp 8683 8709 8773
mp 8652 8681 8774
mp 8610 8650 8775
= 7024 8607
= 7017 0
= 8604 8277
imp 8778 8779
imp 8276 8780
= 7038 0
+ 54 7038
= 8783 11
imp 8782 8784
imp 2627 8785
all 8786
spec 2632 7024 2633
spec 8787 8077 8788
spec 8781 8607 8789
mp 8274 8790 8311
+ 2718 3864
+ 58 8792
+ 8793 7392
+ 8792 4427
= 8795 8606
+ 3124 3876
+ 8797 7397
= 8798 8611
+ 58 8797
+ 8800 7401
= 8801 8614
imp 8799 8802
imp 2559 8803
+ 3125 3889
+ 8805 7407
= 8806 8
+ 58 8805
+ 8808 7411
= 8809 2566
imp 8807 8810
imp 2559 8811
all 8812
+ 3126 7418
+ 8814 7422
= 8815 8
+ 58 8814
+ 8817 7426
= 8818 348
imp 8816 8819
imp 2744 8820
all 8821
all 8822
+ 3154 7437
+ 8824 125
= 8825 8
+ 58 8824
+ 8827 2657
= 8828 348
imp 8826 8829
imp 2744 8830
all 8831
all 8832
all 8833
spec 2765 8792 2778
spec 8834 4427 8835
spec 8823 54 8836
spec 8813 8606 8837
spec 8804 0 8838
mp 2559 8839 2616
+ 58 3876
+ 8841 3185
= 8842 8655
imp 7458 8843
imp 2559 8844
+ 58 3889
+ 8846 3204
= 8847 2566
imp 7464 8848
imp 2559 8849
all 8850
+ 58 7418
+ 8852 7473
= 8853 348
imp 7471 8854
imp 2744 8855
all 8856
all 8857
+ 58 7437
+ 8859 2657
= 8860 348
imp 7481 8861
imp 2744 8862
all 8863
all 8864
all 8865
spec 2765 3864 2778
spec 8866 3158 8867
spec 8858 54 8868
spec 8851 7093 8869
spec 8845 8 8870
mp 2559 8871 2616
mp 7456 8872 7617
mp 8796 8840 8873
= 3054 8793
+ 2718 8797
= 3045 8876
+ 8876 0
= 7017 8878
imp 3387 8879
imp 8877 8880
= 7038 11
imp 7629 8882
imp 5298 8883
all 8884
spec 5309 436 5310
spec 8885 8793 8886
spec 8881 7392 8887
+ 58 4195
+ 8889 7648
+ 4195 4271
= 8891 8792
+ 8083 7396
= 8893 8797
+ 58 8083
+ 8895 7656
= 8896 8800
imp 8894 8897
imp 2559 8898
+ 8093 7406
= 8900 8
+ 58 8093
+ 8902 7665
= 8903 2566
imp 8901 8904
imp 2559 8905
all 8906
+ 8104 7419
= 8908 8
+ 58 8104
+ 8910 7676
= 8911 348
imp 8909 8912
imp 2744 8913
all 8914
all 8915
+ 3154 7684
+ 8917 125
= 8918 8
+ 58 8917
+ 8920 2657
= 8921 348
imp 8919 8922
imp 2744 8923
all 8924
all 8925
all 8926
spec 2765 4195 2778
spec 8927 4271 8928
spec 8916 54 8929
spec 8907 8792 8930
spec 8899 0 8931
mp 2559 8932 2616
+ 4045 3880
= 8934 8841
imp 7705 8935
imp 2559 8936
+ 4055 3893
= 8938 2566
imp 7711 8939
imp 2559 8940
all 8941
+ 8146 7472
= 8943 348
imp 7718 8944
imp 2744 8945
all 8946
all 8947
+ 58 7684
+ 8949 2657
= 8950 348
imp 7727 8951
imp 2744 8952
all 8953
all 8954
all 8955
spec 2765 4032 2778
spec 8956 3864 8957
spec 8948 54 8958
spec 8942 3864 8959
spec 8937 8 8960
mp 2559 8961 2616
mp 7703 8962 7840
mp 8892 8933 8963
= 11 8889
+ 2718 8083
= 21 8966
+ 8966 0
= 3045 8968
imp 3630 8969
imp 8967 8970
spec 5519 8889 5527
spec 8971 7648 8972
+ 8078 7647
+ 4195 7646
= 8975 4195
+ 8083 7652
= 8977 8083
+ 8087 7655
= 8979 8895
imp 8978 8980
imp 2561 8981
+ 8093 7661
= 8983 8
+ 8097 7664
= 8985 2566
imp 8984 8986
imp 2561 8987
all 8988
+ 8104 7672
= 8990 8
+ 8108 7675
= 8992 348
imp 8991 8993
imp 2571 8994
all 8995
all 8996
+ 51 8917
+ 8998 2579
= 8999 348
imp 8919 9000
imp 2571 9001
all 9002
all 9003
all 9004
spec 2595 4195 2608
spec 9005 7646 9006
spec 8997 54 9007
spec 8989 4195 9008
spec 8982 0 9009
mp 2561 9010 2614
+ 4032 4032
= 9012 4032
+ 4041 4041
= 9014 4041
+ 4045 4521
= 9016 4045
imp 9015 9017
imp 2559 9018
+ 4051 4051
= 9020 8
+ 4055 4534
= 9022 2566
imp 9021 9023
imp 2559 9024
all 9025
+ 7671 7671
= 9027 8
+ 8146 7719
= 9029 348
imp 9028 9030
imp 2744 9031
all 9032
all 9033
spec 8956 4032 8957
spec 9034 54 9035
spec 9026 4032 9036
spec 9019 8 9037
mp 2559 9038 2616
= 5577 3675
+ 4087 4087
= 9041 4087
imp 9040 9042
imp 2642 9043
+ 4095 4095
= 9045 2646
imp 5585 9046
imp 2642 9047
all 9048
+ 5344 5344
= 9050 8
+ 7759 7759
= 9052 348
imp 9051 9053
imp 2651 9054
all 9055
all 9056
spec 7775 3663 7776
spec 9057 1 9058
spec 9049 3663 9059
spec 9044 20 9060
mp 2642 9061 2679
= 5607 3771
imp 7782 9063
imp 2642 9064
= 5614 2646
imp 5613 9066
imp 2642 9067
all 9068
+ 5426 5426
= 9070 348
imp 7793 9071
imp 2651 9072
all 9073
all 9074
+ 7800 2657
= 9076 348
imp 7563 9077
imp 2651 9078
all 9079
all 9080
all 9081
spec 2672 3662 2673
spec 9082 3662 9083
spec 9075 1 9084
spec 9069 3662 9085
spec 9065 125 9086
mp 2642 9087 2679
mp 5600 9088 7838
mp 5572 9062 9089
mp 9013 9039 9090
mp 8976 9011 9091
= 20 8313
+ 8313 0
= 21 9094
imp 117 9095
imp 9093 9096
spec 923 8078 5669
spec 9097 7647 9098
mp 8273 9099 8341
mp 7844 9100 7933
subst 5530 8974 8889 9092 9101
mp 8965 8973 9102
mp 7843 9103 7989
subst 5314 8890 8793 8964 9104
mp 8875 8888 9105
mp 7620 9106 8072
subst 8778 8794 8607 8874 9107
mp 8777 8791 9108
subst 8605 8608 7089 8776 9109
spec 927 7024 1242
subst 8602 8603 7089 9110 9111
mp 8578 8601 9112
= 1 7646
spec 2707 7646 2708
= 1 4032
spec 5693 4032 5694
= 1 3663
spec 5698 3663 5699
= 1 3662
spec 5703 3662 5704
= 1 3422
spec 5707 3422 5708
= 1 4182
imp 2683 9124
spec 8302 1 8303
spec 9125 1 9126
mp 2705 9127 2711
mp 9122 9123 9128
mp 9120 9121 9129
mp 9118 9119 9130
mp 9116 9117 9131
mp 9114 9115 9132
mp 8577 9113 9133
subst 7084 8352 7089 8576 9134
subst 7084 7089 7075 8350 9135
mp 7081 7082 9136
intro 9137
mp 7037 7079 9138
+ 7027 0
= 9140 3045
imp 9141 92
all 9142
imp 9143 92
+ 7042 0
= 9145 3071
imp 9146 92
all 9147
imp 9148 92
= 7048 5792
imp 9150 92
all 9151
imp 9152 92
imp 7008 9153
imp 9149 9154
+ 7378 0
= 9156 3095
imp 9157 92
all 9158
imp 9159 92
+ 7380 0
= 9161 5805
imp 9162 92
all 9163
imp 9164 92
imp 121 9165
imp 9160 9166
all 9167
+ 140 1075
+ 9169 1119
+ 9170 0
= 9171 125
imp 9172 92
all 9173
imp 9174 92
+ 9170 20
+ 9176 0
= 9177 148
imp 9178 92
all 9179
imp 9180 92
imp 121 9181
imp 9175 9182
all 9183
all 9184
spec 157 7074 1242
spec 9185 3054 9186
spec 9168 9 9187
spec 9155 436 9188
= 3032 140
imp 9190 92
all 9191
imp 9192 92
+ 7026 0
= 9194 21
imp 9195 92
all 9196
imp 9197 92
+ 7041 0
= 9199 919
imp 9200 92
all 9201
imp 9202 92
= 9145 5846
imp 9204 92
all 9205
imp 9206 92
imp 5986 9207
imp 9203 9208
+ 7377 0
= 9210 938
imp 9211 92
all 9212
imp 9213 92
+ 7635 0
= 9215 5859
imp 9216 92
all 9217
imp 9218 92
imp 121 9219
imp 9214 9220
all 9221
+ 9169 0
= 9223 125
imp 9224 92
all 9225
imp 9226 92
+ 9169 20
+ 9228 0
= 9229 148
imp 9230 92
all 9231
imp 9232 92
imp 121 9233
imp 9227 9234
all 9235
all 9236
spec 157 7073 1242
spec 9237 11 9238
spec 9222 436 9239
spec 9209 125 9240
= 9199 148
imp 9242 92
all 9243
imp 9244 92
imp 5791 9245
imp 690 9246
= 126 140
imp 9248 92
all 9249
imp 9250 92
+ 919 0
= 9252 5905
imp 9253 92
all 9254
imp 9255 92
imp 121 9256
imp 9251 9257
all 9258
spec 157 0 1242
spec 156 8 9260
spec 9259 125 9261
spec 9247 0 9262
mp 217 9263 1242
spec 5940 0 5941
refl 0
law 9266
subst 6228 0 125 1242 9267
mp 3835 9265 9268
mp 5893 9264 9269
mp 9198 9241 9270
= 436 125
imp 3387 5986
spec 123 436 1242
spec 9273 125 9274
= 0 140
refl 125
law 9277
subst 9276 125 436 1242 9278
mp 9272 9275 9279
mp 9193 9271 9280
mp 9144 9189 9281
mp 7003 9282 1242
mp 7033 9139 9283
mp 7023 7025 9284
intro 9285
mp 7004 7016 9286
mp 6991 6999 9287
s 728
+ 9289 0
= 9290 20
imp 9291 92
all 9292
imp 9293 92
imp 9294 92
s 1075
+ 9296 0
= 9297 8
imp 9298 92
all 9299
imp 9300 92
imp 9301 92
imp 9302 6995
spec 1020 436 1242
spec 9303 8 9304
+ 125 436
+ 9306 9289
+ 9307 20
s 9308
+ 9309 0
= 9310 9308
imp 9311 92
all 9312
imp 9313 92
+ 20 140
+ 9315 572
+ 9316 8
spec 194 9317 1242
+ 181 125
+ 9319 436
+ 9320 9289
+ 9321 0
= 9322 9308
imp 9323 92
all 9324
imp 9325 92
= 9310 9321
imp 9327 92
all 9328
imp 9329 92
+ 140 728
+ 9331 9296
+ 9332 125
s 9333
+ 9334 0
+ 275 140
+ 9336 728
+ 9337 9296
= 9335 9338
imp 9339 92
all 9340
imp 9341 92
+ 9338 0
= 9343 8
imp 9344 92
all 9345
imp 9346 92
= 9335 8
imp 9348 92
all 9349
imp 9350 92
imp 9347 9351
imp 9342 9352
+ 436 1075
s 1132
+ 9354 9355
+ 9356 140
s 9357
+ 9358 0
= 9359 20
imp 9360 92
all 9361
imp 9362 92
= 9359 8
imp 9364 92
all 9365
imp 9366 92
imp 121 9367
imp 9363 9368
all 9369
+ 9 20
+ 9371 140
+ 9372 572
s 9317
spec 138 9374 1242
spec 9370 9373 9375
spec 9353 9317 9376
+ 9374 1
= 9378 9373
spec 9328 1 1242
+ 9309 1
= 9381 0
s 54
+ 3154 9383
+ 3126 9384
+ 3140 9385
+ 3124 9386
+ 2718 9387
+ 51 9388
= 0 9321
= 9321 0
+ 3140 3151
+ 3124 9392
+ 2718 9393
+ 51 9394
+ 3140 7085
+ 929 9396
+ 2620 9397
+ 51 9398
+ 9395 9399
+ 9394 9398
= 9401 9388
+ 3134 3174
+ 3125 9403
+ 3124 9404
+ 3134 7105
+ 3140 9406
+ 929 9407
+ 9405 9408
+ 3177 9383
+ 3154 9410
+ 3134 9411
+ 3125 9412
+ 3124 9413
= 9409 9414
+ 51 9405
+ 51 9408
+ 9416 9417
+ 51 9414
= 9418 9419
imp 9415 9420
imp 2642 9421
+ 3149 3193
+ 3126 9423
+ 3125 9424
+ 3149 8362
+ 3134 9426
+ 3140 9427
+ 9425 9428
= 9429 8
+ 51 9425
+ 51 9428
+ 9431 9432
= 9433 2646
imp 9430 9434
imp 2642 9435
all 9436
+ 3172 3213
+ 3154 9438
+ 3126 9439
+ 3172 8375
+ 3149 9441
+ 3134 9442
+ 9440 9443
= 9444 8
+ 51 9440
+ 51 9443
+ 9446 9447
= 9448 348
imp 9445 9449
imp 2651 9450
all 9451
all 9452
+ 4541 8115
+ 3191 9454
+ 3177 9455
+ 3154 9456
+ 9457 125
= 9458 8
+ 51 9457
+ 9460 2657
= 9461 348
imp 9459 9462
imp 2651 9463
all 9464
all 9465
all 9466
spec 2672 9394 2673
spec 9467 9398 9468
spec 9453 1 9469
spec 9437 9388 9470
spec 9422 0 9471
mp 2642 9472 2679
+ 9393 9397
= 9474 9387
+ 9404 9407
= 9476 9413
+ 58 9404
+ 51 9407
+ 9478 9479
+ 58 9413
= 9480 9481
imp 9477 9482
imp 2559 9483
+ 9424 9427
= 9485 8
+ 58 9424
+ 51 9427
+ 9487 9488
= 9489 2566
imp 9486 9490
imp 2559 9491
all 9492
+ 9439 9442
= 9494 8
+ 58 9439
+ 51 9442
+ 9496 9497
= 9498 348
imp 9495 9499
imp 2744 9500
all 9501
all 9502
+ 9456 125
= 9504 8
+ 58 9456
+ 9506 2657
= 9507 348
imp 9505 9508
imp 2744 9509
all 9510
all 9511
all 9512
spec 2765 9393 2778
spec 9513 9397 9514
spec 9503 54 9515
spec 9493 9387 9516
spec 9484 8 9517
mp 2559 9518 2616
+ 9392 9396
= 9520 9386
+ 9403 9406
= 9522 9412
+ 58 9403
+ 51 9406
+ 9524 9525
+ 58 9412
= 9526 9527
imp 9523 9528
imp 2559 9529
+ 9423 9426
= 9531 8
+ 58 9423
+ 51 9426
+ 9533 9534
= 9535 2566
imp 9532 9536
imp 2559 9537
all 9538
+ 9438 9441
= 9540 8
+ 58 9438
+ 51 9441
+ 9542 9543
= 9544 348
imp 9541 9545
imp 2744 9546
all 9547
all 9548
+ 9455 125
= 9550 8
+ 58 9455
+ 9552 2657
= 9553 348
imp 9551 9554
imp 2744 9555
all 9556
all 9557
all 9558
spec 2765 9392 2778
spec 9559 9396 9560
spec 9549 54 9561
spec 9539 9386 9562
spec 9530 20 9563
mp 2559 9564 2616
+ 3151 7085
= 9566 9385
+ 3174 7105
= 9568 9411
+ 51 3174
+ 51 7105
+ 9570 9571
+ 51 9411
= 9572 9573
imp 9569 9574
imp 2642 9575
+ 3193 8362
= 9577 8
+ 51 3193
+ 51 8362
+ 9579 9580
= 9581 2646
imp 9578 9582
imp 2642 9583
all 9584
+ 3213 8375
= 9586 8
+ 51 3213
+ 51 8375
+ 9588 9589
= 9590 348
imp 9587 9591
imp 2651 9592
all 9593
all 9594
+ 9454 125
= 9596 8
+ 51 9454
+ 9598 2657
= 9599 348
imp 9597 9600
imp 2651 9601
all 9602
all 9603
all 9604
spec 2672 3151 2673
spec 9605 7085 9606
spec 9595 1 9607
spec 9585 9385 9608
spec 9576 125 9609
mp 2642 9610 2679
+ 3150 3160
= 9612 9384
+ 3173 4514
= 9614 9410
+ 3337 7301
+ 58 9410
= 9616 9617
imp 9615 9618
imp 2559 9619
+ 3192 4527
= 9621 8
+ 3346 8538
= 9623 2566
imp 9622 9624
imp 2559 9625
all 9626
+ 3212 4542
= 9628 8
+ 3356 8546
= 9630 348
imp 9629 9631
imp 2744 9632
all 9633
all 9634
+ 58 8115
+ 9636 2657
= 9637 348
imp 8250 9638
imp 2744 9639
all 9640
all 9641
all 9642
spec 2765 3150 2778
spec 9643 3160 9644
spec 9635 54 9645
spec 9627 9384 9646
spec 9620 140 9647
mp 2559 9648 2616
+ 54 54
= 9650 9383
+ 2555 2552
+ 58 9383
= 9652 9653
imp 9651 9654
imp 2561 9655
= 9650 8
= 9652 2566
imp 9657 9658
imp 2561 9659
all 9660
= 9652 348
imp 9657 9662
imp 2571 9663
all 9664
all 9665
spec 2586 54 2609
spec 9666 54 9667
spec 9661 9383 9668
spec 9656 436 9669
mp 2561 9670 2614
= 9650 0
s 2558
= 9673 206
refl 9673
law 9675
subst 9674 2558 54 2616 9676
addS 54 1
law 9678
subst 9672 9673 9383 9677 9679
mp 9651 9671 9680
mp 9613 9649 9681
mp 9567 9611 9682
mp 9521 9565 9683
mp 9475 9519 9684
mp 9402 9473 9685
= 572 9399
= 9372 9395
+ 2620 9405
= 9320 9689
= 9289 0
+ 9689 0
= 9321 9692
imp 9691 9693
imp 9690 9694
= 9337 8
= 9296 0
= 9338 11
imp 9697 9698
imp 9696 9699
all 9700
+ 570 436
+ 9702 1075
= 9703 8
+ 9703 20
= 9705 11
imp 613 9706
imp 9704 9707
all 9708
all 9709
spec 925 9372 1242
spec 9710 572 9711
spec 9701 9395 9712
spec 9695 9399 9713
= 9320 0
+ 3124 3861
+ 2718 9716
+ 51 9717
+ 51 4362
+ 9718 9719
+ 9717 4362
= 9721 9394
+ 3125 3873
+ 3124 9723
+ 929 3440
+ 9724 9725
= 9726 9405
+ 51 9724
+ 51 9725
+ 9728 9729
= 9730 9416
imp 9727 9731
imp 2642 9732
+ 3126 3886
+ 3125 9734
+ 3140 3456
+ 9735 9736
= 9737 8
+ 51 9735
+ 51 9736
+ 9739 9740
= 9741 2646
imp 9738 9742
imp 2642 9743
all 9744
+ 3154 3900
+ 3126 9746
+ 3149 5122
+ 3134 9748
+ 9747 9749
= 9750 8
+ 51 9747
+ 51 9749
+ 9752 9753
= 9754 348
imp 9751 9755
imp 2651 9756
all 9757
all 9758
+ 3177 8117
+ 3154 9760
+ 9761 125
= 9762 8
+ 51 9761
+ 9764 2657
= 9765 348
imp 9763 9766
imp 2651 9767
all 9768
all 9769
all 9770
spec 2672 9717 2673
spec 9771 4362 9772
spec 9759 1 9773
spec 9745 9394 9774
spec 9733 0 9775
mp 2642 9776 2679
+ 9716 3425
= 9778 9393
+ 9723 3440
= 9780 9404
+ 58 9723
+ 9782 3444
= 9783 9478
imp 9781 9784
imp 2559 9785
+ 9734 3456
= 9787 8
+ 58 9734
+ 9789 3460
= 9790 2566
imp 9788 9791
imp 2559 9792
all 9793
+ 9746 9748
= 9795 8
+ 58 9746
+ 51 9748
+ 9797 9798
= 9799 348
imp 9796 9800
imp 2744 9801
all 9802
all 9803
+ 9760 125
= 9805 8
+ 58 9760
+ 9807 2657
= 9808 348
imp 9806 9809
imp 2744 9810
all 9811
all 9812
all 9813
spec 2765 9716 2778
spec 9814 3425 9815
spec 9804 54 9816
spec 9794 9393 9817
spec 9786 8 9818
mp 2559 9819 2616
+ 3861 3424
= 9821 9392
+ 3873 3439
= 9823 9403
+ 58 3873
+ 9825 3499
= 9826 9524
imp 9824 9827
imp 2559 9828
+ 3886 3455
= 9830 8
+ 58 3886
+ 9832 3508
= 9833 2566
imp 9831 9834
imp 2559 9835
all 9836
+ 3900 5122
= 9838 8
+ 58 3900
+ 51 5122
+ 9840 9841
= 9842 348
imp 9839 9843
imp 2744 9844
all 9845
all 9846
+ 58 8117
+ 9848 2657
= 9849 348
imp 8186 9850
imp 2744 9851
all 9852
all 9853
all 9854
spec 2765 3861 2778
spec 9855 3424 9856
spec 9847 54 9857
spec 9837 9392 9858
spec 9829 20 9859
mp 2559 9860 2616
= 3541 3174
+ 3969 3544
= 9863 9570
imp 9862 9864
imp 2642 9865
+ 3976 3553
= 9867 2646
imp 3551 9868
imp 2642 9869
all 9870
+ 3467 5121
= 9872 8
+ 3984 5207
= 9874 348
imp 9873 9875
imp 2651 9876
all 9877
all 9878
spec 8226 3423 8227
spec 9879 1 9880
spec 9871 3151 9881
spec 9866 125 9882
mp 2642 9883 2679
= 3590 3337
imp 8233 9885
imp 2561 9886
= 3599 2566
imp 3596 9888
imp 2561 9889
all 9890
+ 3605 5246
= 9892 348
imp 8242 9893
imp 2571 9894
all 9895
all 9896
+ 8251 2579
= 9898 348
imp 8250 9899
imp 2571 9900
all 9901
all 9902
all 9903
spec 2595 3150 2608
spec 9904 3422 9905
spec 9897 54 9906
spec 9891 3150 9907
spec 9887 140 9908
mp 2561 9909 2614
mp 3579 9910 8267
mp 3534 9884 9911
mp 9822 9861 9912
mp 9779 9820 9913
mp 9722 9777 9914
= 140 9719
= 9371 9718
+ 2620 9724
= 9319 9918
+ 9918 0
= 9320 9920
imp 3381 9921
imp 9919 9922
= 9336 8
= 9337 11
imp 3387 9925
imp 9924 9926
all 9927
= 9702 8
+ 9702 20
= 9930 11
imp 613 9931
imp 9929 9932
all 9933
all 9934
spec 925 9371 1242
spec 9935 140 9936
spec 9928 9718 9937
spec 9923 9719 9938
= 9319 0
+ 51 4324
+ 7096 9941
+ 4003 4324
= 9943 9717
+ 929 3676
+ 7103 9945
= 9946 9724
+ 51 9945
+ 7111 9948
= 9949 9728
imp 9947 9950
imp 2642 9951
+ 3140 3689
+ 7120 9953
= 9954 8
+ 51 9953
+ 7124 9956
= 9957 2646
imp 9955 9958
imp 2642 9959
all 9960
+ 3134 5345
+ 7134 9962
= 9963 8
+ 51 9962
+ 7138 9965
= 9966 348
imp 9964 9967
imp 2651 9968
all 9969
all 9970
+ 3154 8118
+ 9972 125
= 9973 8
+ 51 9972
+ 9975 2657
= 9976 348
imp 9974 9977
imp 2651 9978
all 9979
all 9980
all 9981
spec 2672 4003 2673
spec 9982 4324 9983
spec 9971 1 9984
spec 9961 9717 9985
spec 9952 0 9986
mp 2642 9987 2679
+ 3862 3664
= 9989 9716
+ 3874 3676
= 9991 9723
+ 3879 3680
= 9993 9782
imp 9992 9994
imp 2559 9995
+ 3887 3689
= 9997 8
+ 3892 3693
= 9999 2566
imp 9998 10000
imp 2559 10001
all 10002
+ 3901 5345
= 10004 8
+ 3904 5555
= 10006 348
imp 10005 10007
imp 2744 10008
all 10009
all 10010
+ 58 8118
+ 10012 2657
= 10013 348
imp 8154 10014
imp 2744 10015
all 10016
all 10017
all 10018
spec 2765 3862 2778
spec 10019 3664 10020
spec 10011 54 10021
spec 10003 9716 10022
spec 9996 8 10023
mp 2559 10024 2616
+ 3930 3730
= 10026 9825
imp 8169 10027
imp 2561 10028
+ 3939 3739
= 10030 2566
imp 4094 10031
imp 2561 10032
all 10033
+ 3949 5387
= 10035 348
imp 8178 10036
imp 2571 10037
all 10038
all 10039
+ 8187 2579
= 10041 348
imp 8186 10042
imp 2571 10043
all 10044
all 10045
all 10046
spec 2595 3861 2608
spec 10047 3663 10048
spec 10040 54 10049
spec 10034 3861 10050
spec 10029 20 10051
mp 2561 10052 2614
mp 4079 10053 8269
mp 9990 10025 10054
mp 9944 9988 10055
= 20 9941
+ 2620 7103
= 181 10058
+ 10058 0
= 9319 10060
imp 3835 10061
imp 10059 10062
= 9336 11
imp 3630 10064
imp 4014 10065
all 10066
= 570 8
= 5913 11
imp 613 10069
imp 10068 10070
all 10071
all 10072
spec 925 9 1242
spec 10073 20 10074
spec 10067 7096 10075
spec 10063 9941 10076
mp 7362 10077 8345
+ 2620 9945
= 0 10079
= 10079 0
+ 1 4324
+ 1 9945
= 10083 5
= 9945 0
+ 1 3676
= 10086 5
= 3676 0
+ 125 3675
= 10089 126
refl 4336
law 10091
subst 10090 3663 1 7902 10092
= 3676 7906
refl 3664
law 10095
subst 10094 3124 20 4293 10096
subst 10088 4336 2510 10093 10097
subst 10088 2510 20 4285 10098
refl 4330
law 10100
subst 10087 3664 20 10099 10101
+ 0 3676
= 9945 10103
refl 4324
law 10105
subst 10104 2620 1 4249 10106
subst 10085 4330 4274 10102 10107
subst 10085 4274 20 4275 10108
refl 10082
law 10110
subst 10084 4324 20 10109 10111
+ 0 9945
= 10079 10113
refl 9941
law 10115
subst 10114 51 1 4314 10116
subst 10081 10082 4274 10112 10117
subst 10081 4274 20 4275 10118
subst 10080 9941 20 10119 10116
mp 10057 10078 10120
subst 9940 9942 9718 10056 10121
mp 9917 9939 10122
+ 2620 9725
= 0 10124
= 10124 0
+ 1 4362
+ 1 9725
= 10128 5
= 9725 0
+ 1 3440
= 10131 5
= 3440 0
+ 1 3439
= 10134 5
= 3439 0
+ 1 3438
= 10137 5
= 3438 0
+ 436 3437
= 10140 3026
refl 4381
law 10142
subst 10141 3422 1 7882 10143
= 3438 7886
refl 3423
law 10146
subst 10145 3126 140 4452 10147
subst 10139 4381 4448 10144 10148
subst 10139 4448 140 4450 10149
refl 4375
law 10151
subst 10138 3423 140 10150 10152
+ 0 3438
= 3439 10154
refl 3424
law 10156
subst 10155 3140 1 4227 10157
subst 10136 4375 4430 10153 10158
subst 10136 4430 140 4431 10159
refl 4371
law 10161
subst 10135 3424 140 10160 10162
+ 0 3439
= 3440 10164
refl 3425
law 10166
subst 10165 929 1 4238 10167
subst 10133 4371 4430 10163 10168
subst 10133 4430 140 4431 10169
refl 4367
law 10171
subst 10132 3425 140 10170 10172
+ 0 3440
= 9725 10174
refl 4362
law 10176
subst 10175 2620 1 4249 10177
subst 10130 4367 4430 10173 10178
subst 10130 4430 140 4431 10179
refl 10127
law 10181
subst 10129 4362 140 10180 10182
+ 0 9725
= 10124 10184
refl 9719
law 10186
subst 10185 51 1 4314 10187
subst 10126 10127 4430 10183 10188
subst 10126 4430 140 4431 10189
subst 10125 9719 140 10190 10187
mp 9916 10123 10191
subst 9715 9720 9395 9915 10192
mp 9688 9714 10193
+ 54 728
= 10195 0
+ 8077 7392
+ 4140 4427
= 10198 9398
+ 8082 7397
= 10200 9408
+ 8086 7401
= 10202 9417
imp 10201 10203
imp 2642 10204
+ 8092 7407
= 10206 8
+ 8096 7411
= 10208 2646
imp 10207 10209
imp 2642 10210
all 10211
+ 8103 7422
= 10213 8
+ 8107 7426
= 10215 348
imp 10214 10216
imp 2651 10217
all 10218
all 10219
spec 8129 4427 8130
spec 10220 1 10221
spec 10212 9398 10222
spec 10205 0 10223
mp 2642 10224 2679
+ 3862 3158
= 10226 9397
+ 3874 3181
= 10228 9407
+ 4044 3185
= 10230 9479
imp 10229 10231
imp 2642 10232
+ 3887 3200
= 10234 8
+ 4054 3204
= 10236 2646
imp 10235 10237
imp 2642 10238
all 10239
+ 3901 7421
= 10241 8
+ 4062 7473
= 10243 348
imp 10242 10244
imp 2651 10245
all 10246
all 10247
+ 8155 2657
= 10249 348
imp 8154 10250
imp 2651 10251
all 10252
all 10253
all 10254
spec 2672 3862 2673
spec 10255 3158 10256
spec 10248 1 10257
spec 10240 9397 10258
spec 10233 8 10259
mp 2642 10260 2679
+ 3861 3157
= 10262 9396
+ 3873 3180
= 10264 9406
+ 3930 3246
= 10266 9525
imp 10265 10267
imp 2642 10268
+ 3886 3199
= 10270 8
+ 3939 3255
= 10272 2646
imp 10271 10273
imp 2642 10274
all 10275
+ 3900 7420
= 10277 8
+ 3949 7514
= 10279 348
imp 10278 10280
imp 2651 10281
all 10282
all 10283
spec 8194 3157 8195
spec 10284 1 10285
spec 10276 9396 10286
spec 10269 20 10287
mp 2642 10288 2679
+ 3969 3292
= 10290 9571
imp 8713 10291
imp 2642 10292
+ 3976 3301
= 10294 2646
imp 8719 10295
imp 2642 10296
all 10297
+ 3984 7555
= 10299 348
imp 8726 10300
imp 2651 10301
all 10302
all 10303
spec 8226 3156 8227
spec 10304 1 10305
spec 10298 7085 10306
spec 10293 125 10307
mp 2642 10308 2679
mp 8711 10309 8772
mp 10263 10289 10310
mp 10227 10261 10311
mp 10199 10225 10312
= 10195 8277
imp 3387 10314
imp 8276 10315
+ 54 1075
= 10317 11
imp 7629 10318
imp 2627 10319
all 10320
spec 2632 436 2633
spec 10321 8077 10322
spec 10316 7392 10323
mp 8274 10324 8311
mp 7620 10325 8072
subst 10196 10197 9399 10313 10326
spec 927 436 1242
subst 9691 2766 9399 10327 10328
mp 9687 10194 10329
subst 9391 9400 9389 9686 10330
refl 9373
law 10332
subst 9390 9373 9389 10331 10333
+ 9389 8351
+ 9388 7646
= 10336 9388
+ 9414 7652
= 10338 9414
+ 9419 8357
= 10340 9419
imp 10339 10341
imp 2642 10342
+ 3196 9383
+ 3177 10344
+ 3149 10345
+ 3126 10346
+ 3125 10347
+ 10348 7661
= 10349 8
+ 51 10348
+ 10351 8369
= 10352 2646
imp 10350 10353
imp 2642 10354
all 10355
+ 4541 9383
+ 3196 10357
+ 3172 10358
+ 3154 10359
+ 3126 10360
+ 10361 7672
= 10362 8
+ 51 10361
+ 10364 8382
= 10365 348
imp 10363 10366
imp 2651 10367
all 10368
all 10369
+ 7145 9383
+ 4541 10371
+ 3191 10372
+ 3177 10373
+ 3154 10374
+ 10375 125
= 10376 8
+ 51 10375
+ 10378 2657
= 10379 348
imp 10377 10380
imp 2651 10381
all 10382
all 10383
all 10384
spec 2672 9388 2673
spec 10385 7646 10386
spec 10370 1 10387
spec 10356 9388 10388
spec 10343 0 10389
mp 2642 10390 2679
+ 9387 4032
= 10392 9387
+ 9413 4041
= 10394 9413
+ 9481 4521
= 10396 9481
imp 10395 10397
imp 2559 10398
+ 10347 4051
= 10400 8
+ 58 10347
+ 10402 4534
= 10403 2566
imp 10401 10404
imp 2559 10405
all 10406
+ 10360 7671
= 10408 8
+ 58 10360
+ 10410 7719
= 10411 348
imp 10409 10412
imp 2744 10413
all 10414
all 10415
+ 10374 125
= 10417 8
+ 58 10374
+ 10419 2657
= 10420 348
imp 10418 10421
imp 2744 10422
all 10423
all 10424
all 10425
spec 2765 9387 2778
spec 10426 4032 10427
spec 10416 54 10428
spec 10407 9387 10429
spec 10399 8 10430
mp 2559 10431 2616
+ 9386 3663
= 10433 9386
+ 9412 3675
= 10435 9412
+ 9527 4087
= 10437 9527
imp 10436 10438
imp 2559 10439
+ 10346 3688
= 10441 8
+ 58 10346
+ 10443 4095
= 10444 2566
imp 10442 10445
imp 2559 10446
all 10447
+ 10359 5344
= 10449 8
+ 58 10359
+ 10451 7759
= 10452 348
imp 10450 10453
imp 2744 10454
all 10455
all 10456
+ 10373 125
= 10458 8
+ 58 10373
+ 10460 2657
= 10461 348
imp 10459 10462
imp 2744 10463
all 10464
all 10465
all 10466
spec 2765 9386 2778
spec 10467 3663 10468
spec 10457 54 10469
spec 10448 9386 10470
spec 10440 20 10471
mp 2559 10472 2616
+ 9385 3662
= 10474 9385
+ 9411 3674
= 10476 9411
+ 9573 3771
= 10478 9573
imp 10477 10479
imp 2642 10480
+ 10345 3687
= 10482 8
+ 51 10345
+ 10484 3779
= 10485 2646
imp 10483 10486
imp 2642 10487
all 10488
+ 10358 5343
= 10490 8
+ 51 10358
+ 10492 5426
= 10493 348
imp 10491 10494
imp 2651 10495
all 10496
all 10497
+ 10372 125
= 10499 8
+ 51 10372
+ 10501 2657
= 10502 348
imp 10500 10503
imp 2651 10504
all 10505
all 10506
all 10507
spec 2672 9385 2673
spec 10508 3662 10509
spec 10498 1 10510
spec 10489 9385 10511
spec 10481 125 10512
mp 2642 10513 2679
+ 9384 3422
= 10515 9384
+ 9410 3437
= 10517 9410
+ 9617 3796
= 10519 9617
imp 10518 10520
imp 2559 10521
+ 10344 3453
= 10523 8
+ 58 10344
+ 10525 3802
= 10526 2566
imp 10524 10527
imp 2559 10528
all 10529
+ 10357 5120
= 10531 8
+ 58 10357
+ 10533 5463
= 10534 348
imp 10532 10535
imp 2744 10536
all 10537
all 10538
+ 10371 125
= 10540 8
+ 58 10371
+ 10542 2657
= 10543 348
imp 10541 10544
imp 2744 10545
all 10546
all 10547
all 10548
spec 2765 9384 2778
spec 10549 3422 10550
spec 10539 54 10551
spec 10530 9384 10552
spec 10522 140 10553
mp 2559 10554 2616
+ 9383 1
= 10556 9383
+ 9653 2639
= 10558 9653
imp 10557 10559
imp 2559 10560
= 10556 8
= 10558 2566
imp 10562 10563
imp 2559 10564
all 10565
= 10558 348
imp 10562 10567
imp 2744 10568
all 10569
all 10570
+ 9383 125
= 10572 8
+ 9653 2657
= 10574 348
imp 10573 10575
imp 2744 10576
all 10577
all 10578
all 10579
spec 2765 9383 2778
spec 10580 1 10581
spec 10571 54 10582
spec 10566 9383 10583
spec 10561 436 10584
mp 2559 10585 2616
spec 3 9383 1242
mp 10557 10586 10587
mp 10516 10555 10588
mp 10475 10514 10589
mp 10434 10473 10590
mp 10393 10432 10591
mp 10337 10391 10592
= 9374 9389
+ 2620 9414
= 9309 10595
+ 10595 0
= 9381 10597
imp 2683 10598
imp 10596 10599
= 9334 8
+ 9334 1
= 10602 11
imp 2683 10603
imp 10601 10604
all 10605
= 9358 8
+ 9358 20
= 10608 11
imp 613 10609
imp 10607 10610
all 10611
all 10612
spec 925 9374 1242
spec 10613 1 10614
spec 10606 9389 10615
spec 10600 8351 10616
= 9309 0
+ 54 9317
+ 54 9308
= 10620 0
+ 3140 3161
+ 3124 10622
+ 2718 10623
+ 51 10624
+ 8077 10625
+ 4140 10624
= 10627 9388
+ 3134 4515
+ 3125 10629
+ 3124 10630
+ 8082 10631
= 10632 9414
+ 51 10631
+ 8086 10634
= 10635 9419
imp 10633 10636
imp 2642 10637
+ 3149 4528
+ 3126 10639
+ 3125 10640
+ 8092 10641
= 10642 8
+ 51 10641
+ 8096 10644
= 10645 2646
imp 10643 10646
imp 2642 10647
all 10648
+ 3172 4543
+ 3154 10650
+ 3126 10651
+ 8103 10652
= 10653 8
+ 51 10652
+ 8107 10655
= 10656 348
imp 10654 10657
imp 2651 10658
all 10659
all 10660
spec 8129 10624 8130
spec 10661 1 10662
spec 10649 9388 10663
spec 10638 0 10664
mp 2642 10665 2679
+ 3862 10623
= 10667 9387
+ 3874 10630
= 10669 9413
+ 58 10630
+ 4044 10671
= 10672 9481
imp 10670 10673
imp 2561 10674
+ 3887 10640
= 10676 8
+ 58 10640
+ 4054 10678
= 10679 2566
imp 10677 10680
imp 2561 10681
all 10682
+ 3901 10651
= 10684 8
+ 58 10651
+ 4062 10686
= 10687 348
imp 10685 10688
imp 2571 10689
all 10690
all 10691
spec 8162 10623 8163
spec 10692 54 10693
spec 10683 9387 10694
spec 10675 8 10695
mp 2561 10696 2614
+ 3861 10622
= 10698 9386
+ 3873 10629
= 10700 9412
+ 58 10629
+ 3930 10702
= 10703 9527
imp 10701 10704
imp 2561 10705
+ 3886 10639
= 10707 8
+ 58 10639
+ 3939 10709
= 10710 2566
imp 10708 10711
imp 2561 10712
all 10713
+ 3900 10650
= 10715 8
+ 58 10650
+ 3949 10717
= 10718 348
imp 10716 10719
imp 2571 10720
all 10721
all 10722
spec 10047 10622 10048
spec 10723 54 10724
spec 10714 9386 10725
spec 10706 20 10726
mp 2561 10727 2614
+ 3419 3161
= 10729 9385
+ 3434 4515
= 10731 9411
+ 51 4515
+ 3969 10733
= 10734 9573
imp 10732 10735
imp 2642 10736
+ 3450 4528
= 10738 8
+ 51 4528
+ 3976 10740
= 10741 2646
imp 10739 10742
imp 2642 10743
all 10744
+ 3467 4543
= 10746 8
+ 51 4543
+ 3984 10748
= 10749 348
imp 10747 10750
imp 2651 10751
all 10752
all 10753
spec 8226 3161 8227
spec 10754 1 10755
spec 10745 9385 10756
spec 10737 125 10757
mp 2642 10758 2679
+ 3588 4654
= 10760 9617
imp 9615 10761
imp 2561 10762
+ 3597 4662
= 10764 2566
imp 9622 10765
imp 2561 10766
all 10767
+ 3605 4671
= 10769 348
imp 9629 10770
imp 2571 10771
all 10772
all 10773
spec 9904 3160 9905
spec 10774 54 10775
spec 10768 9384 10776
spec 10763 140 10777
mp 2561 10778 2614
mp 9613 10779 9681
mp 10730 10759 10780
mp 10699 10728 10781
mp 10668 10697 10782
mp 10628 10666 10783
= 9317 10625
= 9308 0
= 10620 8277
imp 10786 10787
imp 8276 10788
= 9333 0
+ 54 9333
= 10791 11
imp 10790 10792
imp 2627 10793
all 10794
spec 2632 9317 2633
spec 10795 8077 10796
spec 10789 10625 10797
mp 8274 10798 8311
+ 2620 10623
+ 51 10800
+ 10801 8078
+ 10800 4195
= 10803 10624
+ 929 10630
+ 10805 8083
= 10806 10631
+ 51 10805
+ 10808 8087
= 10809 10634
imp 10807 10810
imp 2642 10811
+ 3140 10640
+ 10813 8093
= 10814 8
+ 51 10813
+ 10816 8097
= 10817 2646
imp 10815 10818
imp 2642 10819
all 10820
+ 3134 10651
+ 10822 8104
= 10823 8
+ 51 10822
+ 10825 8108
= 10826 348
imp 10824 10827
imp 2651 10828
all 10829
all 10830
+ 4541 8389
+ 3191 10832
+ 3177 10833
+ 3149 10834
+ 10835 125
= 10836 8
+ 51 10835
+ 10838 2657
= 10839 348
imp 10837 10840
imp 2651 10841
all 10842
all 10843
all 10844
spec 2672 10800 2673
spec 10845 4195 10846
spec 10831 1 10847
spec 10821 10624 10848
spec 10812 0 10849
mp 2642 10850 2679
+ 10623 4032
= 10852 10623
+ 10630 4041
= 10854 10630
+ 51 10630
+ 10856 4045
= 10857 10671
imp 10855 10858
imp 2561 10859
+ 10640 4051
= 10861 8
+ 51 10640
+ 10863 4055
= 10864 2566
imp 10862 10865
imp 2561 10866
all 10867
+ 10651 7671
= 10869 8
+ 51 10651
+ 10871 8146
= 10872 348
imp 10870 10873
imp 2571 10874
all 10875
all 10876
+ 10834 125
= 10878 8
+ 51 10834
+ 10880 2579
= 10881 348
imp 10879 10882
imp 2571 10883
all 10884
all 10885
all 10886
spec 2595 10623 2608
spec 10887 4032 10888
spec 10877 54 10889
spec 10868 10623 10890
spec 10860 8 10891
mp 2561 10892 2614
+ 10622 3663
= 10894 10622
+ 10629 3675
= 10896 10629
+ 10702 4087
= 10898 10702
imp 10897 10899
imp 2559 10900
+ 10639 3688
= 10902 8
+ 10709 4095
= 10904 2566
imp 10903 10905
imp 2559 10906
all 10907
+ 10650 5344
= 10909 8
+ 10717 7759
= 10911 348
imp 10910 10912
imp 2744 10913
all 10914
all 10915
+ 10833 125
= 10917 8
+ 58 10833
+ 10919 2657
= 10920 348
imp 10918 10921
imp 2744 10922
all 10923
all 10924
all 10925
spec 2765 10622 2778
spec 10926 3663 10927
spec 10916 54 10928
spec 10908 10622 10929
spec 10901 20 10930
mp 2559 10931 2616
= 4611 4515
+ 10733 3771
= 10934 10733
imp 10933 10935
imp 2642 10936
+ 10740 3779
= 10938 2646
imp 4620 10939
imp 2642 10940
all 10941
+ 4543 5343
= 10943 8
+ 10748 5426
= 10945 348
imp 10944 10946
imp 2651 10947
all 10948
all 10949
+ 10832 125
= 10951 8
+ 51 10832
+ 10953 2657
= 10954 348
imp 10952 10955
imp 2651 10956
all 10957
all 10958
all 10959
spec 2672 3161 2673
spec 10960 3662 10961
spec 10950 1 10962
spec 10942 3161 10963
spec 10937 125 10964
mp 2642 10965 2679
= 4655 4654
imp 8533 10967
imp 2559 10968
= 4663 2566
imp 4661 10970
imp 2559 10971
all 10972
+ 4671 5463
= 10974 348
imp 8545 10975
imp 2744 10976
all 10977
all 10978
+ 58 8389
+ 10980 2657
= 10981 348
imp 8554 10982
imp 2744 10983
all 10984
all 10985
all 10986
spec 2765 3160 2778
spec 10987 3422 10988
spec 10979 54 10989
spec 10973 3160 10990
spec 10969 140 10991
mp 2559 10992 2616
mp 4647 10993 8571
mp 4606 10966 10994
mp 10895 10932 10995
mp 10853 10893 10996
mp 10804 10851 10997
= 9316 10801
+ 2620 10805
= 9307 11000
+ 11000 0
= 9308 11002
imp 613 11003
imp 11001 11004
= 9332 8
= 9333 11
imp 3835 11007
imp 11006 11008
all 11009
= 9356 8
+ 9356 20
= 11012 11
imp 613 11013
imp 11011 11014
all 11015
all 11016
spec 925 9316 1242
spec 11017 8 11018
spec 11010 10801 11019
spec 11005 8078 11020
= 9307 0
+ 2620 5093
+ 51 11023
+ 11024 9399
+ 11023 9398
= 11026 10800
+ 929 5101
+ 11028 9408
= 11029 10805
+ 51 11028
+ 11031 9417
= 11032 10808
imp 11030 11033
imp 2642 11034
+ 3140 5110
+ 11036 9428
= 11037 8
+ 51 11036
+ 11039 9432
= 11040 2646
imp 11038 11041
imp 2642 11042
all 11043
+ 3134 5123
+ 11045 9443
= 11046 8
+ 51 11045
+ 11048 9447
= 11049 348
imp 11047 11050
imp 2651 11051
all 11052
all 11053
+ 4541 7434
+ 3191 11055
+ 3177 11056
+ 3149 11057
+ 11058 125
= 11059 8
+ 51 11058
+ 11061 2657
= 11062 348
imp 11060 11063
imp 2651 11064
all 11065
all 11066
all 11067
spec 2672 11023 2673
spec 11068 9398 11069
spec 11054 1 11070
spec 11044 10800 11071
spec 11035 0 11072
mp 2642 11073 2679
+ 5093 9397
= 11075 10623
+ 5101 9407
= 11077 10630
+ 51 5101
+ 11079 9479
= 11080 10856
imp 11078 11081
imp 2642 11082
+ 5110 9427
= 11084 8
+ 51 5110
+ 11086 9488
= 11087 2646
imp 11085 11088
imp 2642 11089
all 11090
+ 5123 9442
= 11092 8
+ 51 5123
+ 11094 9497
= 11095 348
imp 11093 11096
imp 2651 11097
all 11098
all 11099
+ 11057 125
= 11101 8
+ 51 11057
+ 11103 2657
= 11104 348
imp 11102 11105
imp 2651 11106
all 11107
all 11108
all 11109
spec 2672 5093 2673
spec 11110 9397 11111
spec 11100 1 11112
spec 11091 10623 11113
spec 11083 8 11114
mp 2642 11115 2679
+ 3424 9396
= 11117 10622
+ 3439 9406
= 11119 10629
+ 5151 9525
= 11121 10702
imp 11120 11122
imp 2559 11123
+ 3455 9426
= 11125 8
+ 5159 9534
= 11127 2566
imp 11126 11128
imp 2559 11129
all 11130
+ 5122 9441
= 11132 8
+ 5168 9543
= 11134 348
imp 11133 11135
imp 2744 11136
all 11137
all 11138
+ 11056 125
= 11140 8
+ 58 11056
+ 11142 2657
= 11143 348
imp 11141 11144
imp 2744 11145
all 11146
all 11147
all 11148
spec 2765 3424 2778
spec 11149 9396 11150
spec 11139 54 11151
spec 11131 10622 11152
spec 11124 20 11153
mp 2559 11154 2616
+ 3423 7085
= 11156 3161
+ 3438 7105
= 11158 4515
+ 3544 9571
= 11160 10733
imp 11159 11161
imp 2642 11162
+ 3454 8362
= 11164 8
+ 3553 9580
= 11166 2646
imp 11165 11167
imp 2642 11168
all 11169
+ 5121 8375
= 11171 8
+ 5207 9589
= 11173 348
imp 11172 11174
imp 2651 11175
all 11176
all 11177
+ 11055 125
= 11179 8
+ 51 11055
+ 11181 2657
= 11182 348
imp 11180 11183
imp 2651 11184
all 11185
all 11186
all 11187
spec 2672 3423 2673
spec 11188 7085 11189
spec 11178 1 11190
spec 11170 3161 11191
spec 11163 125 11192
mp 2642 11193 2679
+ 3422 3160
= 11195 3160
+ 3437 4514
= 11197 4514
+ 3589 7301
= 11199 4654
imp 11198 11200
imp 2559 11201
+ 3453 4527
= 11203 8
+ 3598 8538
= 11205 2566
imp 11204 11206
imp 2559 11207
all 11208
+ 5120 4542
= 11210 8
+ 5246 8546
= 11212 348
imp 11211 11213
imp 2744 11214
all 11215
all 11216
+ 58 7434
+ 11218 2657
= 11219 348
imp 7597 11220
imp 2744 11221
all 11222
all 11223
all 11224
spec 2765 3422 2778
spec 11225 3160 11226
spec 11217 54 11227
spec 11209 3160 11228
spec 11202 140 11229
mp 2559 11230 2616
+ 2639 2552
= 11232 2552
imp 2561 11233
imp 2561 11234
= 11232 2566
imp 7341 11236
imp 2561 11237
all 11238
= 11232 348
imp 7341 11240
imp 2571 11241
all 11242
all 11243
spec 5279 54 5280
spec 11244 54 11245
spec 11239 54 11246
spec 11235 436 11247
mp 2561 11248 2614
mp 2561 11249 2614
mp 11196 11231 11250
mp 11157 11194 11251
mp 11118 11155 11252
mp 11076 11116 11253
mp 11027 11074 11254
= 9315 11024
+ 2620 11028
= 9306 11257
+ 11257 0
= 9307 11259
imp 9691 11260
imp 11258 11261
= 9331 8
= 9332 11
imp 9697 11264
imp 11263 11265
all 11266
= 9354 8
+ 9354 20
= 11269 11
imp 613 11270
imp 11268 11271
all 11272
all 11273
spec 925 9315 1242
spec 11274 572 11275
spec 11267 11024 11276
spec 11262 9399 11277
= 9306 0
+ 9941 9719
+ 4324 4362
= 11281 11023
+ 9945 9725
= 11283 11028
+ 9948 9729
= 11285 11031
imp 11284 11286
imp 2642 11287
+ 9953 9736
= 11289 8
+ 9956 9740
= 11291 2646
imp 11290 11292
imp 2642 11293
all 11294
+ 9962 9749
= 11296 8
+ 9965 9753
= 11298 348
imp 11297 11299
imp 2651 11300
all 11301
all 11302
+ 3177 7683
+ 3149 11304
+ 11305 125
= 11306 8
+ 51 11305
+ 11308 2657
= 11309 348
imp 11307 11310
imp 2651 11311
all 11312
all 11313
all 11314
spec 2672 4324 2673
spec 11315 4362 11316
spec 11303 1 11317
spec 11295 11023 11318
spec 11288 0 11319
mp 2642 11320 2679
= 5326 5101
+ 3680 3444
= 11323 11079
imp 11322 11324
imp 2642 11325
+ 3693 3460
= 11327 2646
imp 5335 11328
imp 2642 11329
all 11330
+ 5345 9748
= 11332 8
+ 5555 9798
= 11334 348
imp 11333 11335
imp 2651 11336
all 11337
all 11338
+ 11304 125
= 11340 8
+ 51 11304
+ 11342 2657
= 11343 348
imp 11341 11344
imp 2651 11345
all 11346
all 11347
all 11348
spec 2672 3664 2673
spec 11349 3425 11350
spec 11339 1 11351
spec 11331 5093 11352
spec 11326 8 11353
mp 2642 11354 2679
= 5370 3439
= 5372 5151
imp 11356 11357
imp 2559 11358
= 5379 2566
imp 5378 11360
imp 2559 11361
all 11362
+ 5344 5122
= 11364 8
+ 5387 9841
= 11366 348
imp 11365 11367
imp 2744 11368
all 11369
all 11370
+ 58 7683
+ 11372 2657
= 11373 348
imp 7767 11374
imp 2744 11375
all 11376
all 11377
all 11378
spec 2765 3663 2778
spec 11379 3424 11380
spec 11371 54 11381
spec 11363 3424 11382
spec 11359 20 11383
mp 2559 11384 2616
= 5409 3438
= 5411 3544
imp 11386 11387
imp 2642 11388
= 5418 2646
imp 5417 11390
imp 2642 11391
all 11392
+ 5343 5121
= 11394 8
+ 5426 5207
= 11396 348
imp 11395 11397
imp 2651 11398
all 11399
all 11400
spec 9082 3423 9083
spec 11401 1 11402
spec 11393 3423 11403
spec 11389 125 11404
mp 2642 11405 2679
= 5450 3589
imp 7814 11407
imp 2561 11408
= 5457 2566
imp 5456 11410
imp 2561 11411
all 11412
+ 5463 5246
= 11414 348
imp 7823 11415
imp 2571 11416
all 11417
all 11418
+ 7598 2579
= 11420 348
imp 7597 11421
imp 2571 11422
all 11423
all 11424
all 11425
spec 2595 3422 2608
spec 11426 3422 11427
spec 11419 54 11428
spec 11413 3422 11429
spec 11409 140 11430
mp 2561 11431 2614
mp 5443 11432 7837
mp 5404 11406 11433
mp 5365 11385 11434
mp 5320 11355 11435
mp 11282 11321 11436
= 125 10079
+ 10079 0
= 9306 11439
imp 3381 11440
imp 11438 11441
= 9331 11
imp 3387 11443
imp 5662 11444
all 11445
+ 436 20
= 11447 11
imp 613 11448
imp 6972 11449
all 11450
all 11451
spec 925 20 1242
spec 11452 140 11453
spec 11446 9941 11454
spec 11442 9719 11455
mp 10057 11456 10120
mp 9916 11457 10191
subst 11279 11280 11024 11437 11458
mp 11256 11278 11459
mp 9687 11460 10329
subst 11022 11025 10801 11255 11461
mp 10999 11021 11462
mp 8273 11463 8341
subst 10786 10802 10625 10998 11464
mp 10785 10799 11465
subst 10621 10626 9389 10784 11466
spec 927 9317 1242
subst 10618 10619 9389 11467 11468
mp 10594 10617 11469
mp 8577 11470 9133
subst 9382 10335 9389 10593 11471
subst 9382 9389 9373 10334 11472
mp 9379 9380 11473
intro 11474
mp 9330 9377 11475
+ 9320 0
= 11477 9307
imp 11478 92
all 11479
imp 11480 92
+ 9337 0
= 11482 9332
imp 11483 92
all 11484
imp 11485 92
+ 9332 8
= 9343 11487
imp 11488 92
all 11489
imp 11490 92
imp 9301 11491
imp 11486 11492
+ 9703 0
= 11494 9356
imp 11495 92
all 11496
imp 11497 92
+ 9705 0
+ 9356 8
= 11499 11500
imp 11501 92
all 11502
imp 11503 92
imp 121 11504
imp 11498 11505
all 11506
+ 572 728
+ 11508 1132
+ 11509 0
= 11510 125
imp 11511 92
all 11512
imp 11513 92
+ 11509 20
+ 11515 0
= 11516 148
imp 11517 92
all 11518
imp 11519 92
imp 121 11520
imp 11514 11521
all 11522
all 11523
spec 157 9372 1242
spec 11524 9316 11525
spec 11507 572 11526
spec 11493 8 11527
= 3026 9289
imp 11529 92
all 11530
imp 11531 92
+ 9319 0
= 11533 9306
imp 11534 92
all 11535
imp 11536 92
+ 9336 0
= 11538 9331
imp 11539 92
all 11540
imp 11541 92
+ 9331 8
= 11482 11543
imp 11544 92
all 11545
imp 11546 92
imp 3036 11547
imp 11542 11548
+ 9702 0
= 11550 9354
imp 11551 92
all 11552
imp 11553 92
+ 9930 0
+ 9354 8
= 11555 11556
imp 11557 92
all 11558
imp 11559 92
imp 121 11560
imp 11554 11561
all 11562
+ 11508 0
= 11564 125
imp 11565 92
all 11566
imp 11567 92
+ 11508 20
+ 11569 0
= 11570 148
imp 11571 92
all 11572
imp 11573 92
imp 121 11574
imp 11568 11575
all 11576
all 11577
spec 157 9371 1242
spec 11578 9315 11579
spec 11563 140 11580
spec 11549 572 11581
= 126 436
imp 11583 92
all 11584
imp 11585 92
= 11538 5905
imp 11587 92
all 11588
imp 11589 92
imp 5893 11590
imp 5903 11591
= 571 436
imp 11593 92
all 11594
imp 11595 92
+ 436 8
= 5914 11597
imp 11598 92
all 11599
imp 11600 92
imp 121 11601
imp 11596 11602
all 11603
+ 572 0
= 11605 125
imp 11606 92
all 11607
imp 11608 92
+ 572 20
+ 11610 0
= 11611 148
imp 11612 92
all 11613
imp 11614 92
imp 121 11615
imp 11609 11616
all 11617
all 11618
spec 157 9 1242
spec 11619 20 11620
spec 11604 20 11621
spec 11592 140 11622
mp 5889 11623 1242
spec 5928 140 5929
mp 6969 11625 1242
mp 11586 11624 11626
mp 11537 11582 11627
imp 3381 3036
spec 123 140 1242
spec 11629 572 11630
mp 6971 11631 1242
mp 11532 11628 11632
mp 11481 11528 11633
mp 9294 11634 1242
mp 9326 11476 11635
mp 9314 9318 11636
intro 11637
mp 9295 9305 11638
mp 6987 9288 11639
intro 11640
intro 11641
intro 11642
intro 11643
intro 11644
intro 11645
gen 11646
gen 11647
gen 11648
gen 11649
gen 11650
gen 11651
spec 6983 0 11652
spec 6982 6904 11653
spec 6968 58 11654
spec 6956 234 11655
spec 6943 20 11656
spec 6926 62 11657
mp 991 11658 1242
mp 1012 11659 1242
mp 6903 11660 1242
mp 6905 11661 1242
mp 59 11662 1242
mp 6906 11663 1242
intro 11664
= 6917 0
= 0 9
+ 0 54
spec 18 0 1242
spec 17 54 11669
+ 8 54
= 0 11671
= 11671 0
= 2493 206
refl 2543
law 11675
subst 11674 2 0 2723 11676
addS 0 1
law 11678
subst 11673 2543 206 11677 11679
refl 11668
law 11681
subst 11672 11668 206 11680 11682
subst 4025 11668 263 11670 11683
refl 206
law 11685
subst 11667 206 263 11684 11686
* 54 263
* 54 2500
= 11689 0
* 54 54
+ 11691 58
+ 11691 2718
= 11693 0
+ 54 58
+ 54 2718
= 11696 263
refl 11695
law 11698
subst 11697 58 0 2725 11699
+ 0 2718
= 11693 11701
spec 59 54 1242
refl 11692
law 11704
subst 11702 11691 54 11703 11705
subst 11694 11695 263 11700 11706
= 11688 11692
* 54 11
+ 2718 58
= 11709 11710
all 11711
spec 77 54 1242
spec 11712 54 11713
spec 11708 0 11714
subst 11690 11692 263 11707 11715
= 6917 58
refl 6904
law 11718
subst 11717 206 263 11684 11719
subst 11666 11688 263 11716 11720
subst 11666 263 206 11687 11721
mp 6906 11665 11722
intro 11723
mp 59 11724 2725
intro 11725
* 0 9
= 1008 11727
refl 234
law 11729
subst 11728 8 54 1242 11730
mp 6905 11726 11731
intro 11732
= 72 67
refl 62
law 11735
subst 11734 8 54 1242 11736
mp 6903 11733 11737
intro 11738
* 125 9
= 571 11740
imp 11741 92
all 11742
imp 11743 92
imp 983 11744
imp 318 11745
= 298 436
imp 11747 92
imp 297 11748
imp 11749 92
imp 11750 92
all 11751
imp 11752 92
imp 343 11753
imp 11754 92
imp 557 11755
imp 11756 92
= 11605 1008
imp 11758 92
all 11759
imp 11760 92
imp 11757 11761
imp 343 11762
all 11763
spec 1016 20 1242
spec 11764 8 11765
spec 11746 0 11766
mp 343 11767 1242
mp 561 11768 1242
mp 1012 11739 11769
intro 11770
all 974
imp 11772 92
imp 983 11773
all 11748
imp 11775 92
imp 11757 11776
all 11777
spec 994 20 1242
spec 11778 8 11779
spec 11774 0 11780
mp 561 11781 1242
mp 991 11771 11782
intro 11783
imp 768 267
imp 246 92
spec 568 0 1242
spec 567 1 11787
mp 2619 2636 2703
mp 2618 11789 2730
subst 2554 2557 2552 2617 11790
subst 2553 263 2552 11791 2734
subst 2551 2552 263 11792 2881
mp 2548 2549 11793
intro 11794
mp 2509 2546 11795
imp 2637 267
spec 123 54 1242
spec 11797 0 11798
subst 6228 0 54 1242 9267
mp 2637 11799 11800
mp 267 2903 11801
mp 246 11802 1242
mp 2505 11796 11803
mp 2498 2499 11804
intro 11805
mp 11786 11788 11806
intro 11807
gen 11808
spec 11785 8 11809
mp 1105 11810 1242
mp 343 11784 11811
intro 11812
intro 11813
gen 11814
gen 11815
gen 11816
mp 1110 6902 11817
intro 11818
mp 1113 2374 11819
intro 11820
intro 11821
spec 859 0 1242
* 140 54
= 1982 11824
imp 11825 92
all 11826
imp 11827 92
imp 650 92
= 140 1
imp 11830 92
= 1840 437
imp 11832 92
all 11833
imp 11834 92
imp 11835 432
imp 11831 11836
imp 1069 92
= 6074 1423
imp 11839 92
all 11840
imp 11841 92
imp 11842 432
imp 11838 11843
all 11844
spec 718 125 1242
spec 11845 0 11846
spec 11837 54 11847
= 1 125
imp 2683 92
imp 267 11850
spec 202 1 1242
spec 11851 125 11852
mp 656 11853 1242
subst 9276 125 1 1242 9278
mp 11849 11854 11855
intro 11856
mp 11829 11848 11857
= 1840 8
imp 11859 92
all 11860
imp 11861 92
* 125 54
= 0 11824
spec 56 125 1242
refl 11863
law 11866
subst 11864 11863 125 11865 11867
= 1982 436
imp 11869 92
all 11870
imp 11871 92
= 1982 728
imp 11873 92
all 11874
imp 11875 92
imp 732 510
imp 1151 11877
= 472 436
imp 11879 92
all 11880
imp 11881 92
all 11878
imp 11883 92
imp 11882 11884
= 472 728
imp 11886 92
all 11887
imp 11888 92
imp 11885 92
imp 11890 92
imp 11889 11891
mp 11890 1242 1242
intro 11893
intro 11894
mp 11892 1242 11895
intro 11896
dne 11897
mp 11883 1242 1242
intro 11899
intro 11900
mp 11885 11898 11901
intro 11902
dne 11903
spec 11878 319 11904
imp 432 11835
imp 432 11842
all 11907
spec 712 125 1242
spec 11908 0 11909
spec 11906 20 11910
mp 371 11911 1242
subst 11862 539 436 1242 11912
mp 11876 11905 11913
spec 11906 8 11910
mp 252 11915 1242
subst 11862 161 140 1242 11916
mp 11872 11914 11917
subst 11862 125 11863 11868 11918
mp 11828 11858 11919
mp 779 11823 11920
intro 11921
intro 11922
gen 11923
intro 11924
intro 11925
intro 11926
intro 11927
gen 11928
gen 11929
gen 11930
gen 11931
gen 11932
mp 1062 11822 11933
intro 11934
imp 1041 768
imp 806 11936
all 11937
imp 1025 768
imp 252 11939
all 11940
imp 1027 11941
spec 836 62 1242
spec 11942 539 11943
imp 252 11936
all 11945
imp 371 11936
all 11947
= 62 1178
imp 11949 92
all 11950
imp 11951 92
imp 11952 769
all 11953
imp 771 11954
imp 1036 11955
all 11956
spec 1031 8 1242
spec 11957 0 11958
spec 1029 539 11959
imp 1041 800
all 11961
imp 1252 768
imp 252 11963
all 11964
imp 2335 11965
spec 836 539 1242
spec 11966 8 11967
imp 1036 2335
imp 1248 11969
= 62 2394
imp 11971 92
all 11972
imp 11973 92
imp 11974 769
all 11975
imp 771 11976
imp 1269 11977
all 11978
spec 1031 125 1242
spec 11979 20 11980
spec 11970 8 11981
mp 862 11982 1242
mp 1034 11983 1242
mp 11962 11968 11984
mp 11948 11960 11985
imp 1041 769
all 11987
spec 11966 0 11967
spec 11970 0 11981
mp 1036 11990 1242
mp 829 11991 1242
mp 11988 11989 11992
mp 11946 11986 11993
mp 11938 11944 11994
intro 11995
intro 11996
intro 11997
intro 11998
gen 11999
gen 12000
gen 12001
gen 12002
mp 1052 11935 12003
intro 12004
spec 1033 0 1242
imp 1025 371
imp 371 1025
imp 12008 92
imp 12007 12009
imp 510 768
imp 252 12011
all 12012
imp 732 768
imp 252 12014
all 12015
imp 1041 375
imp 375 1041
imp 12018 92
imp 12017 12019
imp 12020 92
imp 12016 12021
imp 1151 768
imp 252 12023
all 12024
= 62 1080
imp 12026 92
all 12027
imp 12028 92
imp 12029 252
imp 252 12029
imp 12031 92
imp 12030 12032
imp 12033 92
imp 12025 12034
all 12035
spec 826 125 1242
spec 12036 20 12037
spec 12022 0 12038
imp 371 12011
all 12040
imp 829 771
imp 877 12042
spec 833 0 1242
spec 832 8 12044
spec 12043 125 12045
mp 252 12046 1242
imp 1248 12016
spec 836 125 1242
spec 12048 8 12049
mp 862 12050 1242
mp 12041 12047 12051
mp 12013 12039 12052
mp 12007 1242 1242
intro 12054
intro 12055
mp 12010 12053 12056
intro 12057
dne 12058
mp 1025 12059 1242
mp 371 12006 12060
mp 252 12061 1242
intro 12062
intro 12063
gen 12064
intro 12065
intro 12066
gen 12067
gen 12068
gen 12069
mp 1032 12005 12070
intro 12071
imp 217 92
spec 567 8 11787
mp 12073 12074 1242
mp 199 1242 12075
intro 12076
dne 12077
intro 12078
gen 12079
gen 12080
mp 1021 12072 12081
intro 12082
mp 558 1242 1242
intro 12084
intro 12085
mp 560 1242 12086
intro 12087
dne 12088
mp 343 12089 1242
+ 8 539
s 12091
+ 12092 0
= 12093 6911
imp 12094 92
all 12095
imp 12096 92
= 571 12092
imp 12098 92
all 12099
imp 12100 92
+ 20 597
s 12102
= 11605 12103
imp 12104 92
all 12105
imp 12106 92
+ 12103 0
= 12108 8
imp 12109 92
all 12110
imp 12111 92
= 11605 8
imp 12113 92
all 12114
imp 12115 92
imp 12112 12116
imp 12107 12117
= 9290 8
imp 12119 92
all 12120
imp 12121 92
imp 121 12122
imp 9294 12123
all 12124
+ 0 72
s 12126
spec 138 275 1242
spec 12125 12127 12128
spec 12118 1008 12129
= 275 12127
= 570 0
imp 12132 12116
spec 123 275 1242
spec 12133 12127 12134
= 570 206
+ 539 8
= 12137 0
+ 0 887
= 0 12091
= 12091 11
* 0 125
= 319 12142
spec 69 20 1242
spec 12143 8 12144
refl 12126
law 12146
subst 12141 72 887 12145 12147
subst 12140 12126 12139 12148 12147
+ 887 0
+ 752 0
+ 0 752
= 12151 12152
spec 18 887 1242
spec 12153 0 12154
= 12137 16
refl 298
law 12157
subst 12156 72 887 12145 12158
subst 12138 12150 12139 12155 12159
subst 12138 12139 12126 12149 12160
= 0 12137
subst 12162 298 125 1242 12158
subst 3630 298 12126 12161 12163
refl 275
law 12165
subst 12136 125 12126 12164 12166
mp 12131 12135 12167
mp 12101 12130 12168
+ 125 539
+ 12170 0
= 12171 6911
imp 12172 92
all 12173
imp 12174 92
= 12093 12170
imp 12176 92
all 12177
imp 12178 92
+ 140 597
= 12108 12180
imp 12181 92
all 12182
imp 12183 92
+ 12180 0
= 12185 8
imp 12186 92
all 12187
imp 12188 92
imp 12189 12112
imp 12184 12190
+ 125 1037
s 12192
+ 12193 0
= 12194 20
imp 12195 92
all 12196
imp 12197 92
= 12194 8
imp 12199 92
all 12200
imp 12201 92
imp 121 12202
imp 12198 12203
all 12204
+ 20 72
spec 138 12127 1242
spec 12205 12206 12207
spec 12191 1008 12208
= 540 539
imp 12210 92
all 12211
imp 12212 92
+ 597 0
= 12214 8
imp 12215 92
all 12216
imp 12217 92
= 12108 5905
imp 12219 92
all 12220
imp 12221 92
imp 12218 12222
imp 660 12223
s 919
+ 12225 0
= 12226 11597
imp 12227 92
all 12228
imp 12229 92
imp 121 12230
imp 596 12231
all 12232
spec 1006 0 1242
spec 1005 20 12234
spec 12233 72 12235
spec 12224 72 12236
mp 297 12237 1242
spec 110 72 1242
mp 12213 12238 12239
mp 12179 12209 12240
= 12206 1008
= 12170 0
imp 12243 12189
spec 123 12206 1242
spec 12244 1008 12245
+ 887 20
= 0 6911
= 6911 0
* 20 2500
* 125 2513
= 12251 0
+ 20 887
= 126 7073
spec 18 20 1242
spec 12254 887 12255
+ 2231 72
+ 11863 539
= 12258 0
= 12170 126
refl 12206
law 12261
subst 12260 72 887 12145 12262
+ 0 539
= 12258 12264
spec 56 20 1242
refl 12257
law 12267
subst 12265 2231 20 12266 12268
subst 12259 12206 12253 12263 12269
* 125 263
+ 11863 319
= 12271 12272
* 140 11
+ 470 472
= 12274 12275
all 12276
spec 77 20 1242
spec 12277 54 12278
spec 12273 8 12279
subst 12252 12257 12253 12270 12280
subst 12252 12253 12247 12256 12281
= 6911 319
= 28 45
spec 18 8 1242
spec 12284 54 12285
+ 20 54
= 0 12287
= 12287 0
= 2511 206
refl 2493
law 12291
subst 12290 2492 8 4334 12292
addS 8 1
law 12294
subst 12289 2493 9 12293 12295
refl 11671
law 12297
subst 12288 11671 9 12296 12298
subst 7366 11671 2500 12286 12299
refl 1008
law 12301
subst 12283 9 2500 12300 12302
subst 12249 12250 12247 12282 12303
subst 12248 1008 12247 12304 12302
subst 12243 12253 12247 12256 12263
subst 12243 12247 1008 12305 12306
mp 12242 12246 12307
mp 12175 12241 12308
mp 12097 12169 12309
intro 12310
mp 299 1242 1242
intro 12312
intro 12313
mp 301 1242 12314
intro 12315
dne 12316
mp 299 12311 12317
intro 12318
mp 297 1242 1242
intro 12320
intro 12321
mp 301 1242 12322
intro 12323
dne 12324
mp 297 12319 12325
intro 12326
mp 302 12327 1242
mp 6915 1242 12328
intro 12329
gen 12330
mp 304 12090 12331
intro 12332
dne 12333
intro 12334
intro 12335
gen 12336
gen 12337
gen 12338
mp 1017 12083 12339
intro 12340
= 997 5913
imp 12342 92
all 12343
imp 12344 92
+ 436 125
s 12346
+ 12347 0
+ 572 125
= 12348 12349
imp 12350 92
all 12351
imp 12352 92
+ 12349 0
= 12354 8
imp 12355 92
all 12356
imp 12357 92
= 12348 8
imp 12359 92
all 12360
imp 12361 92
imp 12358 12362
imp 12353 12363
+ 728 140
s 12365
+ 12366 0
= 12367 20
imp 12368 92
all 12369
imp 12370 92
= 12367 8
imp 12372 92
all 12373
imp 12374 92
imp 121 12375
imp 12371 12376
all 12377
+ 275 8
s 148
spec 138 12380 1242
spec 12378 12379 12381
spec 12364 28 12382
= 12380 12379
= 996 0
imp 12385 12362
spec 123 12380 1242
spec 12386 12379 12387
= 0 5913
s 141
= 571 12390
spec 14 125 1242
spec 12391 8 12392
refl 12379
law 12394
subst 12389 12379 12380 12393 12395
mp 12384 12388 12396
mp 12345 12383 12397
= 11605 140
imp 12399 92
all 12400
imp 12401 92
= 12354 5905
imp 12403 92
all 12404
imp 12405 92
imp 134 12406
imp 12402 12407
= 9290 436
imp 12409 92
all 12410
imp 12411 92
+ 9289 20
+ 12413 0
= 12414 11597
imp 12415 92
all 12416
imp 12417 92
imp 121 12418
imp 12412 12419
all 12420
= 9297 125
imp 12422 92
all 12423
imp 12424 92
+ 9296 20
+ 12426 0
= 12427 148
imp 12428 92
all 12429
imp 12430 92
imp 121 12431
imp 12425 12432
all 12433
all 12434
spec 157 275 1242
spec 12435 20 12436
spec 12421 8 12437
spec 12408 0 12438
mp 957 12439 1242
mp 121 12440 1242
mp 5918 12398 12441
intro 12442
intro 12443
gen 12444
gen 12445
gen 12446
gen 12447
mp 1007 12341 12448
intro 12449
imp 331 92
all 12451
imp 337 9276
= 348 436
imp 12454 92
all 12455
imp 12456 92
imp 12457 92
imp 347 12458
imp 12459 92
imp 343 12460
imp 12461 92
imp 12453 12462
imp 12463 92
imp 12464 92
all 12465
imp 12466 92
spec 363 20 1242
spec 12467 8 12468
all 542
imp 12470 92
spec 542 0 1242
imp 650 312
= 12214 436
imp 12474 92
imp 606 12475
imp 12476 92
imp 12477 92
all 12478
imp 12479 92
imp 656 12480
imp 12481 92
imp 12473 12482
imp 12483 92
imp 650 9276
+ 472 8
= 12486 436
imp 12487 92
all 12488
imp 12489 92
imp 12490 92
imp 538 12491
imp 12492 92
imp 656 12493
imp 12494 92
imp 12485 12495
imp 12496 92
imp 12497 541
imp 12484 12498
imp 11830 337
+ 1370 0
= 12501 728
imp 12502 92
imp 3041 12503
imp 12504 92
imp 12505 92
all 12506
imp 12507 92
imp 1066 12508
imp 12509 92
imp 12500 12510
imp 12511 92
= 0 436
imp 11830 12513
+ 439 8
= 12515 728
imp 12516 92
all 12517
imp 12518 92
imp 12519 92
imp 606 12520
imp 12521 92
imp 1066 12522
imp 12523 92
imp 12514 12524
imp 12525 92
imp 12526 608
imp 12512 12527
all 12528
= 540 1075
imp 12530 92
imp 538 12531
imp 12532 92
imp 12533 92
all 12534
imp 12535 92
imp 318 12536
imp 12537 92
imp 534 12538
imp 12539 92
imp 312 6225
= 320 1075
imp 12542 92
all 12543
imp 12544 92
imp 12545 92
imp 297 12546
imp 12547 92
imp 318 12548
imp 12549 92
imp 12541 12550
imp 12551 92
= 298 728
imp 12552 12553
imp 12540 12554
all 12555
all 12556
spec 636 125 1242
spec 12557 20 12558
spec 12529 8 12559
spec 12499 0 12560
mp 551 12561 1242
mp 331 12562 1242
mp 299 12472 12563
intro 12564
mp 12471 1242 12565
intro 12566
gen 12567
mp 12452 12469 12568
intro 12569
dne 12570
intro 12571
gen 12572
gen 12573
gen 12574
mp 995 12450 12575
intro 12576
mp 548 1242 1242
intro 12578
intro 12579
mp 550 1242 12580
intro 12581
dne 12582
= 1 20
imp 12584 92
= 5 125
imp 12586 92
all 12587
imp 12588 92
imp 11850 267
imp 115 12590
spec 223 1 1242
spec 12591 20 12592
spec 115 20 1242
mp 12589 12593 12594
subst 204 1 20 1242 2711
mp 312 1242 12596
intro 12597
mp 12585 12595 12598
mp 318 12583 12599
= 160 436
imp 12601 92
imp 606 12602
imp 12603 92
imp 12604 92
all 12605
imp 650 337
imp 12606 92
imp 656 12608
imp 12609 92
imp 12607 12610
mp 12609 1242 1242
intro 12612
intro 12613
mp 12611 1242 12614
intro 12615
dne 12616
imp 11849 92
= 5 140
imp 12619 92
all 12620
imp 12621 92
spec 12591 125 12592
spec 115 125 1242
mp 12622 12623 12624
subst 204 1 125 1242 2711
mp 650 1242 12626
intro 12627
mp 12618 12625 12628
mp 656 12617 12629
= 125 20
imp 12631 200
+ 597 8
= 12633 436
imp 12634 92
imp 5981 12635
imp 12636 92
+ 1037 20
= 12638 728
imp 12639 92
imp 6000 12640
imp 12641 92
+ 1178 0
= 12643 728
imp 12644 92
imp 3041 12645
imp 12646 92
= 140 125
imp 12648 614
imp 12649 92
imp 12647 12650
imp 12642 12651
= 571 1075
imp 12653 92
all 12654
imp 12655 92
+ 1183 125
= 12657 1075
imp 12658 92
imp 12656 12659
imp 12660 92
imp 3835 92
imp 6972 12662
imp 12663 92
imp 2380 12664
imp 12661 12665
all 12666
= 592 1132
imp 12668 92
all 12669
imp 12670 92
+ 1205 20
= 12672 1132
imp 12673 92
imp 12671 12674
imp 12675 92
= 728 8
imp 12677 614
imp 12678 92
imp 2412 12679
imp 12676 12680
all 12681
all 12682
= 592 1119
imp 12684 92
all 12685
imp 12686 92
+ 2979 20
= 12688 1119
imp 12689 92
imp 12687 12690
imp 12691 92
imp 2447 616
imp 12692 12693
all 12694
all 12695
all 12696
= 598 1127
imp 12698 92
imp 596 12699
imp 12700 92
= 607 1127
imp 12702 92
imp 606 12703
imp 12704 92
imp 12705 616
imp 12701 12706
all 12707
all 12708
all 12709
all 12710
spec 623 436 1242
spec 12711 140 12712
spec 12697 125 12713
spec 12683 8 12714
spec 12667 20 12715
spec 12652 0 12716
mp 12637 12717 1242
mp 12604 12718 1242
mp 12631 1242 1242
intro 12720
intro 12721
mp 12632 12719 12722
intro 12723
dne 12724
intro 12725
mp 12601 1242 1242
intro 12727
intro 12728
mp 12603 1242 12729
intro 12730
dne 12731
mp 12601 12726 12732
intro 12733
mp 606 1242 1242
intro 12735
intro 12736
mp 12603 1242 12737
intro 12738
dne 12739
mp 606 12734 12740
intro 12741
mp 12604 12742 1242
mp 12631 1242 12743
intro 12744
gen 12745
mp 12606 12630 12746
intro 12747
dne 12748
intro 12749
mp 541 1242 1242
intro 12751
intro 12752
mp 543 1242 12753
intro 12754
dne 12755
mp 541 12750 12756
intro 12757
mp 543 1242 6205
intro 12759
dne 12760
mp 538 12758 12761
intro 12762
mp 544 12763 1242
mp 40 1242 12764
intro 12765
gen 12766
mp 546 12600 12767
intro 12768
dne 12769
mp 117 1242 12770
intro 12771
mp 971 1242 1242
intro 12773
intro 12774
mp 982 1242 12775
intro 12776
dne 12777
mp 312 12778 1242
subst 6228 0 1 12779 9267
mp 534 1242 1242
intro 12781
intro 12782
mp 550 1242 12783
intro 12784
dne 12785
mp 312 12786 1242
subst 613 1 0 12780 12787
mp 117 1242 12788
intro 12789
mp 714 12772 12790
intro 12791
dne 12792
intro 12793
intro 12794
gen 12795
gen 12796
gen 12797
gen 12798
mp 989 12577 12799
intro 12800
* 570 20
+ 12802 0
= 12803 161
imp 12804 92
all 12805
imp 12806 92
= 959 12802
imp 12808 92
all 12809
imp 12810 92
s 1178
+ 12812 0
* 572 125
= 12813 12814
imp 12815 92
all 12816
imp 12817 92
+ 12814 0
= 12819 8
imp 12820 92
all 12821
imp 12822 92
= 12813 8
imp 12824 92
all 12825
imp 12826 92
imp 12823 12827
imp 12818 12828
s 1354
+ 12830 0
= 12831 20
imp 12832 92
all 12833
imp 12834 92
= 12831 8
imp 12836 92
all 12837
imp 12838 92
imp 121 12839
imp 12835 12840
all 12841
* 275 8
s 161
spec 138 12844 1242
spec 12842 12843 12845
spec 12829 73 12846
+ 159 54
+ 12848 0
= 12849 12802
imp 12850 92
all 12851
imp 12852 92
= 959 12848
imp 12854 92
all 12855
imp 12856 92
+ 1178 54
= 12813 12858
imp 12859 92
all 12860
imp 12861 92
+ 12858 0
= 12863 8
imp 12864 92
all 12865
imp 12866 92
imp 12867 12827
imp 12862 12868
+ 161 54
spec 12842 12870 12845
spec 12869 12843 12871
= 12844 12870
= 958 0
imp 12874 12827
spec 123 12844 1242
spec 12875 12870 12876
+ 54 894
= 0 12848
= 12848 0
+ 894 54
spec 6107 54 6108
= 12848 11668
refl 12870
law 12884
subst 12883 161 894 6111 12885
subst 12880 12881 12878 12882 12886
subst 12879 12870 12878 12887 12885
s 894
+ 747 54
= 0 12890
= 12890 0
+ 894 1
s 12893
+ 747 1
s 12895
= 12896 206
add0 894
law 12898
refl 12894
law 12900
subst 12897 12893 894 12899 12901
addS 894 1
law 12903
subst 12892 12894 12889 12902 12904
refl 12881
law 12906
subst 12891 12881 12889 12905 12907
= 958 206
refl 12844
law 12910
subst 12909 161 894 6111 12911
subst 12874 12889 12881 12908 12912
subst 12874 12881 12878 12882 12913
subst 12874 12878 12870 12888 12914
mp 12873 12877 12915
mp 12857 12872 12916
+ 159 20
+ 12918 0
= 12919 12802
imp 12920 92
all 12921
imp 12922 92
= 12849 12918
imp 12924 92
all 12925
imp 12926 92
+ 1178 125
= 12863 12928
imp 12929 92
all 12930
imp 12931 92
+ 12928 0
= 12933 8
imp 12934 92
all 12935
imp 12936 92
imp 12937 12867
imp 12932 12938
+ 1354 54
+ 12940 0
= 12941 20
imp 12942 92
all 12943
imp 12944 92
= 12941 8
imp 12946 92
all 12947
imp 12948 92
imp 121 12949
imp 12945 12950
all 12951
+ 161 8
spec 138 12870 1242
spec 12952 12953 12954
spec 12939 12843 12955
= 160 159
imp 12957 92
all 12958
imp 12959 92
= 12643 1178
imp 12961 92
all 12962
imp 12963 92
+ 1178 8
= 12863 12965
imp 12966 92
all 12967
imp 12968 92
imp 267 12969
imp 12964 12970
+ 1354 0
= 12972 1354
imp 12973 92
all 12974
imp 12975 92
+ 1354 20
+ 12977 0
+ 1354 8
= 12978 12979
imp 12980 92
all 12981
imp 12982 92
imp 121 12983
imp 12976 12984
all 12985
+ 2976 0
= 12987 125
imp 12988 92
all 12989
imp 12990 92
+ 2976 20
+ 12992 0
= 12993 148
imp 12994 92
all 12995
imp 12996 92
imp 121 12997
imp 12991 12998
all 12999
all 13000
spec 157 161 1242
spec 13001 161 13002
spec 12986 54 13003
spec 12971 8 13004
spec 110 161 1242
mp 12960 13005 13006
mp 343 13007 1242
mp 12927 12956 13008
= 12953 12843
= 12918 0
imp 13011 12937
spec 123 12953 1242
spec 13012 12843 13013
+ 8 894
= 0 12802
= 12802 0
* 2577 8
* 6837 20
= 13019 0
+ 2718 161
+ 3124 159
= 13022 0
+ 8 161
+ 20 159
= 13025 28
refl 13024
law 13027
subst 13026 161 894 6111 13028
+ 0 159
= 13022 13030
refl 13021
law 13032
subst 13031 2718 8 4342 13033
subst 13023 13024 13015 13029 13034
* 6837 0
+ 58 472
= 13036 13037
* 2500 0
+ 58 62
= 13039 13040
all 13041
spec 83 54 1242
spec 13042 125 13043
spec 13038 8 13044
subst 13020 13021 13015 13035 13045
= 12802 1743
+ 125 54
+ 0 140
= 141 13049
spec 18 125 1242
spec 13050 54 13051
+ 140 54
= 0 13053
= 13053 0
s 4448
= 13056 206
refl 2530
law 13058
subst 13057 2529 125 4379 13059
addS 125 1
law 13061
subst 13055 2530 275 13060 13062
refl 13048
law 13064
subst 13054 13048 275 13063 13065
subst 12132 13048 2577 13052 13066
refl 12843
law 13068
subst 13047 275 2577 13067 13069
subst 13017 13018 13015 13046 13070
subst 13016 12843 13015 13071 13069
+ 894 8
spec 6107 8 6108
= 12918 45
refl 12953
law 13076
subst 13075 161 894 6111 13077
subst 13011 13073 13015 13074 13078
subst 13011 13015 12843 13072 13079
mp 13010 13014 13080
mp 12923 13009 13081
mp 12853 12917 13082
mp 12811 12847 13083
= 12819 470
imp 13085 92
all 13086
imp 13087 92
imp 134 13088
imp 12402 13089
* 9289 20
+ 13091 0
= 13092 437
imp 13093 92
all 13094
imp 13095 92
imp 121 13096
imp 12412 13097
all 13098
* 9296 20
+ 13100 0
= 13101 161
imp 13102 92
all 13103
imp 13104 92
imp 121 13105
imp 12425 13106
all 13107
all 13108
spec 170 275 1242
spec 13109 20 13110
spec 13099 8 13111
spec 13090 0 13112
mp 957 13113 1242
mp 121 13114 1242
mp 12807 13084 13115
intro 13116
intro 13117
intro 13118
gen 13119
gen 13120
gen 13121
gen 13122
mp 970 12801 13123
intro 13124
+ 1529 436
+ 1423 140
+ 13126 13127
= 13128 0
* 936 0
+ 13130 938
+ 1075 728
* 13132 8
+ 436 140
+ 13133 13134
= 13135 0
+ 73 938
+ 161 13134
= 13138 972
refl 13137
law 13140
subst 13139 938 8 1242 13141
+ 67 13134
= 13135 13143
refl 13131
law 13145
subst 13144 936 20 1242 13146
subst 13136 13137 348 13142 13147
+ 1356 6281
+ 1372 13149
= 0 13135
+ 1372 1356
+ 13152 6281
* 8 1075
+ 1630 13154
+ 13155 0
+ 13154 0
+ 1630 13157
= 13156 13158
+ 5987 8
+ 13160 0
+ 5987 11
= 13161 13162
all 13163
spec 26 1372 1242
spec 13164 1356 13165
spec 13159 6281 13166
+ 13152 938
+ 13155 13134
= 13169 13156
+ 0 436
= 3026 13171
spec 18 140 1242
spec 13172 125 13173
refl 13168
law 13175
subst 13170 938 6281 13174 13176
+ 0 13134
= 13135 13178
= 13133 0
+ 436 728
* 13181 0
+ 728 1075
* 13183 8
= 13184 0
+ 439 940
+ 1423 1529
= 13187 0
+ 1372 940
+ 1630 1529
= 13190 6052
* 0 1075
= 1335 13192
spec 69 728 1242
spec 13193 0 13194
refl 13189
law 13196
subst 13191 940 1356 13195 13197
+ 0 1529
= 13187 13199
refl 13186
law 13201
subst 13200 439 1372 1633 13202
subst 13188 13189 13152 13198 13203
* 13183 0
+ 940 1335
= 13205 13206
+ 1075 8
* 13208 0
+ 1335 62
= 13209 13210
all 13211
spec 83 436 1242
spec 13212 728 13213
spec 13207 0 13214
subst 13185 13186 13152 13204 13215
= 13133 67
+ 0 1075
= 5982 13218
spec 18 728 1242
spec 13219 436 13220
refl 13130
law 13222
subst 13217 936 13181 13221 13223
subst 13180 13182 13152 13216 13224
subst 13179 13130 13152 13225 13146
subst 13136 13168 13153 13177 13226
subst 13136 13153 13150 13167 13227
subst 13151 13131 13150 13228 13146
+ 1356 140
+ 1372 125
+ 13230 13231
+ 13154 436
+ 1630 140
+ 13233 13234
= 13235 0
+ 1372 6281
+ 1356 13237
+ 13154 6052
= 13239 13158
* 20 1132
+ 13241 11
+ 13241 0
+ 8 13243
= 13242 13244
all 13245
spec 37 1356 1242
spec 13246 1372 13247
spec 13240 6281 13248
+ 140 13231
+ 1356 13250
+ 436 13234
+ 13154 13252
= 13253 13157
= 13252 0
+ 1372 938
+ 1630 13134
= 13257 6052
refl 13256
law 13259
subst 13258 938 6281 13174 13260
+ 436 6052
+ 1630 3026
= 13262 13263
+ 728 11
+ 8 3032
= 13265 13266
all 13267
spec 37 140 1242
spec 13268 1372 13269
spec 13264 125 13270
subst 13255 13256 13237 13261 13271
refl 13251
law 13273
subst 13254 13250 13237 13272 13274
+ 13233 0
+ 13154 3026
= 13276 13277
+ 13241 8
+ 13279 0
= 13280 13242
all 13281
spec 26 1356 1242
spec 13282 140 13283
spec 13278 13231 13284
subst 13236 13251 13238 13275 13285
subst 13236 13238 13150 13249 13286
+ 13230 942
+ 13233 13127
= 13289 13276
= 13127 13049
refl 942
law 13292
subst 13291 439 1372 1633 13293
refl 13288
law 13295
subst 13290 942 13231 13294 13296
+ 0 13127
= 13128 13298
= 13126 13171
refl 941
law 13301
subst 13300 940 1356 13195 13302
refl 943
law 13304
subst 13299 941 13230 13303 13305
subst 13129 13288 13232 13297 13306
subst 13129 13232 13150 13287 13307
subst 13129 13150 13131 13229 13308
subst 13129 13131 348 13148 13309
intro 13310
intro 13311
gen 13312
gen 13313
gen 13314
gen 13315
gen 13316
gen 13317
gen 13318
mp 953 13125 13319
intro 13320
+ 3140 8
= 0 13322
= 13322 0
spec 6 0 1242
= 13322 16
refl 930
law 13327
subst 13326 929 1 4238 13328
subst 13324 5 0 13325 13329
subst 13323 930 0 13330 13328
subst 613 0 930 13331 1242
intro 13332
gen 13333
gen 13334
gen 13335
mp 935 13321 13336
intro 13337
gen 11684
mp 928 13338 13339
intro 13340
= 938 0
= 6261 28
refl 6241
law 13344
subst 13343 20 0 1242 13345
= 938 7073
refl 919
law 13348
subst 13347 125 8 1242 13349
subst 13342 6241 11 13346 13350
intro 13351
intro 13352
gen 13353
gen 13354
gen 13355
gen 13356
mp 926 13341 13357
intro 13358
+ 11691 0
= 13360 72
imp 13361 92
all 13362
imp 13363 92
= 263 11691
imp 13365 92
all 13366
imp 13367 92
= 13360 8
imp 13369 92
all 13370
imp 13371 92
imp 13372 267
imp 13368 13373
imp 121 267
imp 343 13375
all 13376
spec 138 54 1242
spec 13377 11691 13378
spec 13374 62 13379
= 54 11691
spec 11797 11691 11798
= 0 11691
refl 11691
law 13384
subst 13383 11691 54 11703 13385
mp 13381 13382 13386
mp 13368 13380 13387
= 13360 161
imp 13389 92
all 13390
imp 13391 92
imp 267 13392
imp 318 13393
+ 3124 0
= 13395 470
imp 13396 92
all 13397
imp 13398 92
imp 121 13399
imp 656 13400
all 13401
= 13395 161
imp 13403 92
all 13404
imp 13405 92
imp 121 13406
imp 318 13407
all 13408
all 13409
spec 170 54 1242
spec 13410 8 13411
spec 13402 54 13412
spec 13394 0 13413
mp 343 13414 1242
mp 267 13415 1242
mp 13364 13388 13416
intro 13417
intro 13418
gen 13419
gen 13420
mp 918 13359 13421
intro 13422
* 752 0
= 13424 72
imp 13425 92
all 13426
imp 13427 92
imp 409 13428
spec 712 0 1242
spec 711 8 13430
spec 13429 125 13431
mp 873 1242 1242
intro 13433
intro 13434
mp 885 1242 13435
intro 13436
dne 13437
mp 873 13432 13438
mp 893 1242 13439
spec 13429 20 13431
mp 883 1242 1242
intro 13442
intro 13443
mp 885 1242 13444
intro 13445
dne 13446
mp 877 1242 1242
intro 13448
intro 13449
mp 882 13447 13450
intro 13451
dne 13452
mp 877 13441 13453
mp 898 1242 13454
imp 11892 92
= 62 2022
imp 13457 92
all 13458
imp 13459 92
= 62 1349
imp 13461 92
all 13462
imp 13463 92
= 62 1978
imp 13465 92
all 13466
imp 13467 92
imp 13464 13468
imp 13460 13469
imp 13456 13470
= 439 1075
imp 13472 92
all 13473
imp 13474 92
imp 1182 92
all 13476
imp 13477 92
imp 1151 732
imp 1136 13479
all 13480
imp 13481 92
imp 13478 13482
imp 13483 92
imp 13484 92
imp 13475 13485
imp 13486 92
= 62 5987
imp 13488 92
all 13489
imp 13490 92
= 62 1821
imp 13492 92
all 13493
imp 13494 92
imp 13495 746
imp 13491 13496
imp 13487 13497
all 13498
= 319 1132
imp 13500 92
all 13501
imp 13502 92
= 319 1075
imp 13504 92
all 13505
imp 13506 92
imp 1136 375
imp 1123 13508
all 13509
imp 13510 92
imp 13507 13511
imp 13512 92
imp 13513 92
imp 13503 13514
imp 13515 92
= 62 13241
imp 13517 92
all 13518
imp 13519 92
imp 13491 756
imp 13520 13521
imp 13516 13522
all 13523
all 13524
imp 1131 733
all 13526
imp 13527 92
imp 727 13528
imp 13529 92
imp 13530 92
imp 1593 13531
imp 13532 92
* 20 1119
= 62 13534
imp 13535 92
all 13536
imp 13537 92
imp 13538 757
imp 13533 13539
all 13540
all 13541
all 13542
spec 763 140 1242
spec 13543 125 13544
spec 13525 20 13545
spec 13499 8 13546
spec 13471 0 13547
mp 741 13548 1242
mp 746 13549 1242
mp 751 13550 1242
intro 13551
intro 13552
gen 13553
mp 899 13455 13554
intro 13555
mp 902 13440 13556
intro 13557
intro 13558
gen 13559
gen 13560
gen 13561
gen 13562
mp 910 13423 13563
intro 13564
spec 861 0 1242
= 439 140
imp 13567 92
all 13568
imp 13569 92
= 73 728
imp 13571 92
all 13572
imp 13573 92
= 940 8
imp 13575 92
all 13576
imp 13577 92
imp 13578 432
imp 13574 13579
spec 703 0 1242
spec 702 140 13581
spec 13580 125 13582
mp 510 13583 1242
mp 13570 13584 1242
mp 375 13566 13585
= 472 8
imp 13587 92
all 13588
imp 13589 92
imp 13590 432
imp 873 13591
spec 702 20 13581
spec 13592 8 13593
mp 371 13594 1242
mp 401 13595 1242
mp 252 13586 13596
intro 13597
intro 13598
gen 13599
intro 13600
intro 13601
intro 13602
gen 13603
gen 13604
gen 13605
gen 13606
mp 869 13565 13607
intro 13608
spec 857 0 1242
spec 856 54 13610
mp 779 13611 1242
spec 100 0 1242
mp 100 13612 13613
intro 13614
gen 13615
mp 860 13609 13616
intro 13617
imp 337 92
imp 7013 613
imp 134 13620
spec 227 8 1242
spec 13621 0 13622
imp 205 134
imp 409 13624
spec 847 8 1242
spec 13625 0 13626
mp 432 13627 1242
mp 205 13628 1242
mp 121 13623 13629
spec 847 0 1242
spec 846 8 13631
mp 252 13632 1242
mp 13619 13633 1242
mp 217 13630 13634
mp 117 1242 13635
intro 13636
refl 8
law 13638
subst 338 8 1 1242 13639
subst 117 1 8 13640 1242
intro 13641
= 51 20
imp 13643 92
all 13644
imp 13645 92
spec 853 8 1242
subst 371 0 1 1242 1242
mp 13646 13647 13648
mp 337 13642 13649
subst 6228 0 8 13650 9267
mp 117 1242 13651
intro 13652
mp 205 13637 13653
intro 13654
dne 13655
mp 117 1242 13656
intro 13657
subst 6228 0 1 1242 9267
subst 613 1 0 13659 1242
intro 13660
spec 853 0 1242
subst 252 8 1 1242 1242
mp 852 13662 13663
mp 204 13661 13664
mp 117 1242 13665
intro 13666
mp 13619 13658 13667
intro 13668
dne 13669
intro 13670
intro 13671
gen 13672
gen 13673
mp 858 13618 13674
intro 13675
= 0 2620
refl 51
law 13678
subst 13677 51 8 1242 13679
subst 613 51 1 4314 13680
mp 337 1242 13681
intro 13682
gen 13683
mp 851 1242 13684
intro 13685
dne 13686
intro 13687
gen 13688
mp 854 13676 13689
intro 13690
= 972 20
imp 13692 92
all 13693
imp 13694 92
= 126 161
imp 13696 92
all 13697
imp 13698 92
= 141 159
imp 13700 92
all 13701
imp 13702 92
= 160 8
imp 13704 92
all 13705
imp 13706 92
imp 13707 5893
imp 13703 13708
= 3026 20
imp 13710 92
all 13711
imp 13712 92
imp 121 5791
imp 13713 13714
all 13715
spec 138 20 1242
spec 13716 73 13717
spec 13709 8 13718
= 141 470
imp 13720 92
all 13721
imp 13722 92
imp 267 13723
spec 843 20 1242
spec 13724 0 13725
spec 12591 0 12592
spec 115 0 1242
mp 115 13727 13728
subst 204 1 0 1242 2711
mp 204 1242 13730
intro 13731
mp 11850 13729 13732
mp 267 13726 13733
mp 13699 13719 13734
= 161 0
imp 13736 13707
spec 123 73 1242
spec 13737 8 13738
mp 429 13739 1242
mp 13695 13735 13740
intro 13741
* 20 1
mul0 20
law 13744
= 161 319
refl 73
law 13747
subst 13746 0 1 1242 13748
subst 13736 13743 1 13745 13749
= 0 161
subst 13751 73 8 1242 13748
subst 613 73 1 13750 13752
mp 337 1242 13753
intro 13754
mp 205 13742 13755
mp 130 1242 13756
intro 13757
gen 13758
mp 431 1242 13759
intro 13760
dne 13761
intro 13762
intro 13763
gen 13764
gen 13765
mp 848 13691 13766
intro 13767
+ 2231 0
= 13769 72
imp 13770 92
all 13771
imp 13772 92
= 28 2231
imp 13774 92
all 13775
imp 13776 92
= 126 11863
imp 13778 92
all 13779
imp 13780 92
+ 11863 0
= 13782 8
imp 13783 92
all 13784
imp 13785 92
imp 13786 134
imp 13781 13787
= 141 20
imp 13789 92
all 13790
imp 13791 92
imp 121 5893
imp 13792 13793
all 13794
spec 138 8 1242
spec 13795 2209 13796
spec 13788 62 13797
= 8 2209
spec 5934 2209 5935
= 0 2231
spec 56 8 1242
refl 2209
law 13803
subst 13801 2209 8 13802 13804
mp 13799 13800 13805
mp 13777 13798 13806
= 28 20
imp 13808 92
all 13809
imp 13810 92
= 126 125
imp 13812 92
all 13813
imp 13814 92
= 13782 161
imp 13816 92
all 13817
imp 13818 92
imp 267 13819
imp 13815 13820
= 141 140
imp 13822 92
all 13823
imp 13824 92
= 160 470
imp 13826 92
all 13827
imp 13828 92
imp 121 13829
imp 13825 13830
all 13831
= 12501 161
imp 13833 92
all 13834
imp 13835 92
imp 121 13836
imp 3030 13837
all 13838
all 13839
spec 170 8 1242
spec 13840 8 13841
spec 13832 54 13842
spec 13821 0 13843
spec 110 8 1242
mp 13811 13844 13845
mp 267 13846 1242
mp 13773 13807 13847
intro 13848
gen 13849
gen 13850
mp 844 13768 13851
intro 13852
mp 371 12006 1242
mp 252 13854 1242
intro 13855
intro 13856
gen 13857
intro 13858
gen 13859
gen 13860
mp 837 13853 13861
intro 13862
= 73 436
imp 13864 92
all 13865
imp 13866 92
= 439 8
imp 13868 92
all 13869
imp 13870 92
imp 13871 432
imp 13867 13872
spec 702 125 13581
spec 13873 20 13874
mp 375 13875 1242
mp 497 13876 1242
mp 371 12006 13877
mp 252 13878 1242
intro 13879
intro 13880
gen 13881
intro 13882
intro 13883
gen 13884
gen 13885
gen 13886
mp 834 13863 13887
intro 13888
imp 756 252
imp 252 756
imp 13891 92
imp 13890 13892
imp 13468 371
imp 371 13468
imp 13895 92
imp 13894 13896
imp 13897 92
imp 12013 13898
imp 1256 375
imp 375 1256
imp 13901 92
imp 13900 13902
imp 13903 92
imp 802 13904
all 13905
spec 814 8 1242
spec 13906 20 13907
spec 13899 0 13908
mp 818 13909 1242
mp 13890 1242 1242
intro 13911
intro 13912
mp 13893 13910 13913
intro 13914
dne 13915
subst 432 72 887 12145 1242
mp 756 13916 13917
intro 13918
mp 819 1242 13919
= 0 539
refl 72
law 13922
subst 13921 72 887 12145 13923
= 73 161
imp 13925 92
all 13926
imp 13927 92
imp 877 13928
spec 798 0 1242
spec 797 8 13930
spec 13929 20 13931
mp 252 13932 1242
subst 432 887 72 13924 13933
intro 13934
mp 820 13920 13935
intro 13936
intro 13937
gen 13938
gen 13939
gen 13940
mp 827 13889 13941
intro 13942
= 62 161
imp 13944 92
all 13945
imp 13946 92
imp 371 779
imp 252 13948
all 13949
imp 13950 92
imp 775 13951
imp 13952 92
imp 13953 92
imp 100 13954
imp 13955 92
= 58 125
imp 13957 92
all 13958
imp 13959 92
imp 375 779
imp 371 13961
all 13962
imp 13963 92
imp 13960 13964
imp 13965 92
imp 13966 92
imp 775 13967
imp 13968 92
= 62 11824
imp 13970 92
all 13971
imp 13972 92
imp 1025 13973
imp 1256 13974
imp 13969 13975
= 58 140
imp 13977 92
all 13978
imp 13979 92
imp 510 779
imp 375 13981
all 13982
imp 13983 92
imp 13980 13984
imp 13985 92
imp 13986 92
imp 13960 13987
imp 13988 92
imp 751 2235
imp 756 13990
imp 13989 13991
all 13992
imp 732 375
imp 510 13994
all 13995
imp 13996 92
imp 723 13997
imp 13998 92
imp 13999 92
imp 727 14000
imp 14001 92
imp 746 756
imp 751 14003
imp 14002 14004
all 14005
all 14006
spec 763 0 1242
spec 762 8 14008
spec 14007 54 14009
spec 13993 20 14010
spec 13976 0 14011
spec 790 0 1242
spec 789 8 14013
mp 802 14014 1242
mp 13956 14012 14015
= 1743 73
spec 13945 20 1242
spec 12143 0 12144
subst 13751 73 1743 14019 13748
mp 14017 14018 14020
intro 14021
mp 13947 14016 14022
mp 806 14023 1242
subst 432 2231 20 12266 14024
intro 14025
mp 807 1242 14026
= 73 470
imp 14028 92
all 14029
imp 14030 92
imp 873 14031
spec 797 20 13930
spec 14032 8 14033
mp 371 14034 1242
intro 14035
mp 808 14027 14036
intro 14037
intro 14038
gen 14039
gen 14040
gen 14041
mp 815 13943 14042
intro 14043
= 472 539
imp 14045 92
all 14046
imp 14047 92
* 125 67
= 14049 72
spec 14046 67 1242
* 140 887
= 14052 0
* 319 8
* 470 20
= 14055 1743
refl 14054
law 14057
subst 14056 319 20 1242 14058
= 0 14055
spec 2002 0 2003
spec 1984 8 14061
subst 14060 14054 14049 14062 14058
subst 14053 14054 72 14059 14063
mp 14050 14051 14064
intro 14065
mp 14048 1242 14066
intro 14067
gen 14068
mp 400 1242 14069
intro 14070
dne 14071
intro 14072
gen 14073
gen 14074
gen 14075
mp 799 14044 14076
intro 14077
spec 100 8 1242
mp 775 1242 14079
mp 100 1242 13613
spec 766 0 1242
spec 765 54 14082
mp 768 14083 13855
intro 14084
intro 14085
gen 14086
mp 782 14081 14087
intro 14088
mp 785 14080 14089
intro 14090
intro 14091
gen 14092
gen 14093
mp 791 14078 14094
intro 14095
spec 95 8 1242
subst 409 8 0 1242 14097
intro 14098
gen 14099
gen 14100
mp 767 14096 14101
intro 14102
* 140 1075
= 62 14104
imp 14105 92
all 14106
imp 14107 92
= 62 1352
imp 14109 92
all 14110
imp 14111 92
imp 14112 252
imp 14108 14113
all 14114
imp 14115 92
imp 13464 14116
imp 14117 92
imp 14118 92
imp 13460 14119
imp 14120 92
imp 14121 92
all 14122
* 436 1132
= 62 14124
imp 14125 92
all 14126
imp 14127 92
imp 14128 376
all 14129
imp 14130 92
imp 252 14131
imp 14132 92
imp 14133 92
imp 14108 14134
imp 14135 92
imp 14136 92
all 14137
imp 14138 92
spec 698 889 1242
spec 14139 894 14140
= 73 1978
imp 14142 92
all 14143
imp 14144 92
= 319 1349
imp 14146 92
all 14147
imp 14148 92
= 319 2022
imp 14150 92
all 14151
imp 14152 92
mp 14118 1242 1242
intro 14154
intro 14155
mp 14120 1242 14156
intro 14157
dne 14158
mp 14115 1242 1242
intro 14160
intro 14161
mp 14117 14159 14162
intro 14163
dne 14164
spec 14114 20 14165
= 742 742
spec 14151 436 1242
refl 742
law 14169
mp 14167 14168 14170
intro 14171
mp 14153 14166 14172
= 747 747
spec 14147 140 1242
refl 747
law 14176
mp 14174 14175 14177
intro 14178
mp 14149 14173 14179
= 319 1665
imp 14181 92
all 14182
imp 14183 92
= 73 1665
imp 14185 92
all 14186
imp 14187 92
imp 409 13590
imp 497 14189
= 439 20
imp 14191 92
all 14192
imp 14193 92
imp 432 13871
imp 14194 14195
all 14196
spec 703 20 1242
spec 14197 8 14198
spec 14190 1978 14199
= 319 1352
imp 14201 92
all 14202
imp 14203 92
= 319 14104
imp 14205 92
all 14206
imp 14207 92
= 62 2957
imp 14209 92
all 14210
imp 14211 92
imp 14212 371
imp 14128 14213
= 73 1352
imp 14215 92
all 14216
imp 14217 92
all 14214
imp 14219 92
imp 14218 14220
= 73 14104
imp 14222 92
all 14223
imp 14224 92
imp 14221 92
imp 14226 92
imp 14225 14227
mp 14226 1242 1242
intro 14229
intro 14230
mp 14228 1242 14231
intro 14232
dne 14233
mp 14219 1242 1242
intro 14235
intro 14236
mp 14221 14234 14237
intro 14238
dne 14239
spec 14214 20 14240
mp 14208 14241 1242
mp 14204 14242 1242
mp 401 14200 14243
= 62 1729
imp 14245 92
all 14246
imp 14247 92
spec 11906 140 11910
mp 13484 1242 1242
intro 14250
intro 14251
mp 13486 1242 14252
intro 14253
dne 14254
mp 13481 1242 1242
intro 14256
intro 14257
mp 13483 14255 14258
intro 14259
dne 14260
spec 13480 0 14261
= 1982 14104
imp 14263 92
all 14264
imp 14265 92
spec 11837 728 11847
mp 11829 14267 1242
= 0 470
refl 319
law 14270
subst 14269 319 8 1242 14271
mp 14225 1242 1242
intro 14273
intro 14274
mp 14228 1242 14275
intro 14276
dne 14277
subst 14128 8 319 14272 14278
mp 14266 14268 14279
mp 1151 14262 14280
= 1982 1352
imp 14282 92
all 14283
imp 14284 92
spec 11837 436 11847
mp 11829 14286 1242
mp 14218 1242 1242
intro 14288
intro 14289
mp 14221 14234 14290
intro 14291
dne 14292
subst 14212 8 319 14272 14293
mp 14285 14287 14294
mp 732 14281 14295
mp 510 14249 14296
subst 14248 319 8 1242 14297
mp 14188 14244 14298
mp 14184 1242 14299
intro 14300
gen 14301
mp 408 14180 14302
intro 14303
dne 14304
mp 14145 1242 14305
intro 14306
gen 14307
mp 14123 14141 14308
intro 14309
dne 14310
mp 756 1242 14311
intro 14312
= 0 752
= 12142 1
subst 14315 1 8 13640 4238
refl 887
law 14317
subst 14314 887 1 14316 14318
spec 105 0 1242
subst 432 1 887 14319 14320
mp 756 1242 14321
intro 14322
mp 13619 14313 14323
intro 14324
dne 14325
intro 14326
intro 14327
intro 14328
gen 14329
gen 14330
gen 14331
gen 14332
gen 14333
mp 764 14103 14334
intro 14335
spec 399 0 1242
= 140 206
imp 14338 92
all 14339
spec 211 125 1242
mp 11829 14341 1242
= 161 20
* 161 206
= 14344 233
* 159 206
* 125 206
= 14346 14347
= 159 125
imp 14348 14349
* 1178 206
= 14351 234
= 1178 8
imp 14352 14353
all 14354
spec 242 161 1242
spec 14355 20 14356
spec 14350 0 14357
= 6154 319
* 159 436
= 14360 0
* 597 8
* 1037 20
= 14363 0
subst 14364 159 747 1620 1242
* 8 1978
= 0 14363
* 1978 8
* 1665 20
= 14369 0
* 125 889
* 140 742
= 14372 0
* 894 140
spec 6144 140 6145
* 161 140
= 14360 1372
refl 14376
law 14378
subst 14377 161 894 6111 14379
= 0 14360
spec 6156 140 6157
subst 14381 14376 14371 14382 14379
subst 14373 14376 14374 14380 14383
subst 14373 14374 14366 14375 14384
* 125 470
* 140 1370
= 14387 472
refl 14386
law 14389
subst 14388 470 889 1375 14390
spec 2083 8 2084
subst 14370 14386 14371 14391 14392
subst 14370 14371 14366 14385 14393
= 14363 1743
refl 14362
law 14396
subst 14395 597 1978 2089 14397
subst 14364 14368 14366 14394 14398
subst 14367 14362 14366 14399 14397
subst 14361 14374 14366 14375 14380
subst 14361 14366 14362 14400 14401
subst 14361 14362 747 14365 14402
subst 14359 140 206 1242 14403
mp 14345 14358 14404
mp 14343 1242 14405
intro 14406
gen 14407
mp 14340 14342 14408
intro 14409
dne 14410
mp 429 14337 14411
intro 14412
mp 401 1242 14413
intro 14414
gen 14415
mp 708 1242 14416
intro 14417
dne 14418
intro 14419
intro 14420
gen 14421
gen 14422
gen 14423
mp 719 14336 14424
intro 14425
= 1999 159
imp 14427 92
all 14428
imp 14429 92
spec 14428 0 1242
= 14362 0
* 125 73
* 140 161
= 14434 472
refl 14433
law 14436
subst 14435 73 8 1242 14437
* 0 752
= 0 14434
= 14434 0
* 125 1743
* 140 894
= 14443 0
* 0 539
= 2268 62
refl 14445
law 14447
subst 14446 539 752 1994 14448
* 12142 20
* 889 0
* 8 472
= 14451 14452
spec 88 125 1736
spec 14453 20 14454
* 319 20
* 470 125
= 14457 12142
spec 1992 0 1993
refl 14456
law 14460
subst 14458 319 12142 14459 14461
= 0 14457
spec 1984 20 14061
subst 14463 14456 14442 14464 14461
subst 14444 14456 14450 14462 14465
subst 14444 14450 14445 14455 14466
subst 14444 14445 14439 14449 14467
subst 14435 73 1743 14019 14437
subst 14441 14442 14439 14468 14469
subst 14440 14433 14439 14470 14437
= 14368 0
* 20 12142
= 14371 0
* 1743 125
* 894 0
* 8 319
= 14476 14477
spec 88 20 1736
spec 14478 125 14479
* 73 125
= 14376 1767
refl 14481
law 14483
subst 14482 73 1743 14019 14484
= 0 14376
spec 1985 0 1986
spec 1753 125 14487
subst 14486 14481 14473 14488 14484
subst 14474 14481 14475 14485 14489
subst 14474 14475 14439 14480 14490
* 20 319
= 14386 319
refl 14492
law 14494
subst 14493 319 12142 14459 14495
spec 1981 0 1987
subst 14472 14492 14473 14496 14497
subst 14472 14473 14439 14491 14498
= 14362 67
refl 705
law 14501
subst 14500 539 752 1994 14502
subst 14432 13424 14439 14499 14503
subst 14432 14439 14433 14471 14504
subst 14432 14433 161 14438 14505
mp 706 14431 14506
intro 14507
mp 14430 1242 14508
intro 14509
gen 14510
mp 431 1242 14511
intro 14512
dne 14513
intro 14514
gen 14515
gen 14516
gen 14517
mp 713 14426 14518
intro 14519
= 472 20
imp 14521 92
all 14522
imp 14523 92
= 439 125
imp 14525 92
all 14526
imp 14527 92
= 1983 20
spec 14526 62 1242
* 436 72
= 14531 0
* 1370 8
= 14533 0
= 14533 67
refl 1982
law 14536
subst 14535 470 125 1242 14537
subst 14534 319 20 1242 14538
= 0 14533
spec 1842 0 1843
subst 14540 1982 1983 14541 14537
subst 14532 1982 20 14539 14542
mp 14529 14530 14543
intro 14544
mp 14528 1242 14545
intro 14546
gen 14547
mp 400 1242 14548
intro 14549
dne 14550
mp 14524 1242 14551
intro 14552
gen 14553
mp 400 1242 14554
intro 14555
dne 14556
intro 14557
intro 14558
gen 14559
gen 14560
gen 14561
mp 704 14520 14562
intro 14563
imp 510 376
all 14565
imp 14566 92
imp 252 14567
imp 14568 92
imp 14569 92
imp 375 14570
imp 14571 92
imp 14572 92
all 14573
imp 14574 92
imp 13815 14575
imp 5835 693
all 14577
spec 696 8 1242
spec 14578 8 14579
spec 14576 0 14580
mp 13811 14581 13845
gen 14582
gen 14583
mp 699 14564 14584
intro 14585
= 28 275
imp 14587 92
all 14588
imp 14589 92
imp 14590 693
all 14591
all 14592
imp 696 14593
all 14594
imp 6235 693
all 14596
all 14597
ind 696
imp 371 253
all 14600
imp 14601 92
imp 95 14602
imp 14603 92
imp 14604 92
imp 252 14605
imp 14606 92
spec 691 0 1242
= 73 20
imp 14609 92
all 14610
imp 14611 92
imp 371 371
imp 252 14613
all 14614
imp 14615 92
imp 14612 14616
imp 14617 92
imp 14618 92
imp 432 14619
imp 14620 92
spec 247 8 1242
mp 6235 14622 1242
subst 338 8 1 14623 13639
spec 261 0 1242
subst 14621 1 8 14624 14625
mp 14607 14608 14626
intro 14627
intro 14628
gen 14629
gen 14630
mp 14598 14599 14631
imp 312 6228
= 320 20
imp 14634 92
all 14635
imp 14636 92
imp 14637 92
imp 297 14638
imp 14639 92
imp 318 14640
imp 14641 92
imp 14633 14642
imp 14643 92
imp 14644 92
all 14645
spec 363 0 1242
spec 362 8 14647
imp 680 92
all 14649
imp 14650 92
imp 527 92
all 14652
= 28 436
imp 14654 92
all 14655
imp 14656 92
imp 14657 693
imp 6987 693
all 14659
spec 14660 0 1242
spec 14658 20 14661
= 10 570
imp 14663 92
all 14664
imp 14665 92
spec 366 0 1242
spec 365 125 14667
= 126 570
imp 14669 92
all 14670
imp 14671 92
imp 5893 199
imp 660 14673
= 592 20
imp 14675 92
all 14676
imp 14677 92
imp 121 7008
imp 14678 14679
all 14680
spec 138 206 1242
spec 14681 20 14682
spec 14674 275 14683
mp 14641 1242 1242
intro 14685
intro 14686
mp 14643 1242 14687
intro 14688
dne 14689
mp 318 14690 12599
mp 14639 14691 12322
intro 14692
dne 14693
mp 297 14684 14694
mp 14672 14695 1242
mp 14666 14668 14696
mp 6910 14662 14697
imp 732 511
all 14699
imp 14700 92
imp 375 14701
imp 14702 92
imp 14703 92
imp 510 14704
imp 14705 92
imp 14706 92
all 14707
imp 14708 92
spec 14707 0 1242
= 20 125
imp 11830 14711
= 942 140
imp 14713 92
all 14714
imp 14715 92
imp 14716 92
imp 596 14717
imp 14718 92
imp 1066 14719
imp 14720 92
imp 14712 14721
imp 14722 92
imp 732 252
imp 375 14724
all 14725
imp 14726 92
imp 510 14727
imp 14728 92
imp 14729 92
imp 371 14730
imp 14731 92
imp 14732 14706
imp 14723 14733
= 8 140
imp 1069 14735
+ 940 20
= 14737 436
imp 14738 92
all 14739
imp 14740 92
imp 14741 92
imp 7003 14742
imp 14743 92
imp 1074 14744
imp 14745 92
imp 14736 14746
imp 14747 92
imp 1151 252
imp 371 14749
all 14750
imp 14751 92
imp 732 14752
imp 14753 92
imp 14754 92
imp 252 14755
imp 14756 92
imp 1151 14724
all 14758
imp 14759 92
imp 510 14760
imp 14761 92
imp 14762 92
imp 732 14763
imp 14764 92
imp 14757 14765
imp 14748 14766
all 14767
imp 2388 651
= 182 1075
imp 14770 92
all 14771
imp 14772 92
+ 1335 20
= 14774 125
imp 14775 92
all 14776
imp 14777 92
imp 14778 92
imp 14773 14779
imp 14780 92
imp 1422 14781
imp 14782 92
imp 14769 14783
imp 14784 92
imp 1136 252
imp 371 14786
all 14787
imp 14788 92
imp 1151 14789
imp 14790 92
imp 14791 92
imp 252 14792
imp 14793 92
imp 1136 385
all 14795
imp 14796 92
imp 371 14797
imp 14798 92
imp 14799 92
imp 1151 14800
imp 14801 92
imp 14794 14802
imp 14785 14803
all 14804
all 14805
spec 685 125 1242
spec 14806 20 14807
spec 14768 8 14808
spec 14734 0 14809
mp 672 14810 1242
mp 527 14811 1242
mp 680 14710 14812
intro 14813
mp 14709 1242 14814
intro 14815
gen 14816
mp 14653 14698 14817
intro 14818
dne 14819
mp 14651 1242 14820
intro 14821
gen 14822
mp 14646 14648 14823
intro 14824
dne 14825
mp 693 1242 14826
intro 14827
subst 14621 1 8 13640 14625
mp 14607 14608 14829
intro 14830
mp 693 1242 14831
intro 14832
mp 13619 14828 14833
intro 14834
dne 14835
intro 14836
gen 14837
gen 14838
intro 14839
gen 14840
mp 14595 14632 14841
mp 697 14586 14842
intro 14843
imp 510 14724
all 14845
imp 14846 92
imp 510 14847
imp 14848 92
imp 14849 92
imp 375 14850
imp 14851 92
imp 14852 14706
imp 732 376
all 14854
imp 14855 92
imp 252 14856
imp 14857 92
imp 14858 92
imp 510 14859
imp 14860 92
imp 371 14724
all 14862
imp 14863 92
imp 510 14864
imp 14865 92
imp 14866 92
imp 252 14867
imp 14868 92
imp 14861 14869
all 14870
spec 396 20 1242
spec 14871 125 14872
spec 14853 0 14873
+ 140 439
= 448 14875
imp 14876 92
all 14877
imp 14878 92
imp 14879 92
all 14880
imp 14881 92
+ 140 1423
+ 436 940
= 14883 14884
imp 14885 92
all 14886
imp 14887 92
imp 14888 92
all 14889
imp 14890 92
imp 14732 14852
imp 14891 14892
+ 436 1529
+ 125 1335
= 14894 14895
imp 14896 92
all 14897
imp 14898 92
imp 14899 92
all 14900
imp 14901 92
imp 510 14749
all 14903
imp 14904 92
imp 732 14905
imp 14906 92
imp 14907 92
imp 375 14908
imp 14909 92
imp 14910 14757
imp 14902 14911
all 14912
+ 140 2442
+ 125 1507
= 14914 14915
imp 14916 92
all 14917
imp 14918 92
imp 14919 92
all 14920
imp 14921 92
imp 375 14786
all 14923
imp 14924 92
imp 1151 14925
imp 14926 92
imp 14927 92
imp 371 14928
imp 14929 92
imp 14930 14794
imp 14922 14931
all 14932
all 14933
spec 532 125 1242
spec 14934 8 14935
spec 14913 20 14936
spec 14893 0 14937
imp 11830 313
= 12515 140
imp 14940 92
all 14941
imp 14942 92
imp 14943 92
imp 606 14944
imp 14945 92
imp 1066 14946
imp 14947 92
imp 14939 14948
imp 14949 92
+ 20 1423
= 14951 14884
imp 14952 92
all 14953
imp 14954 92
imp 14955 92
all 14956
imp 14957 92
imp 14950 14958
+ 728 319
= 420 14960
imp 14961 92
all 14962
imp 14963 92
imp 14964 92
all 14965
imp 14966 92
imp 12464 14967
all 14968
spec 648 20 1242
spec 14969 125 14970
spec 14959 8 14971
mp 672 14972 1242
mp 14882 14938 14973
mp 527 14974 1242
mp 519 14874 14975
intro 14976
intro 14977
gen 14978
gen 14979
gen 14980
gen 14981
mp 686 14844 14982
intro 14983
imp 983 92
all 14985
imp 11757 92
all 14987
imp 14988 92
spec 565 20 1242
spec 14989 8 14990
+ 436 472
= 471 14992
imp 14993 92
all 14994
imp 14995 92
imp 14996 92
all 14997
imp 14998 92
spec 14997 0 1242
+ 8 73
+ 125 13743
= 15001 15002
spec 640 1 1242
= 420 0
+ 161 20
= 15006 0
* 125 1
+ 140 15008
= 0 15009
= 15009 0
= 15009 141
refl 15002
law 15013
subst 15012 13743 1 13745 15014
subst 15011 2529 125 4379 15015
subst 15010 15002 125 15016 15014
imp 312 3004
+ 319 20
= 15019 140
imp 15020 92
all 15021
imp 15022 92
imp 15023 92
imp 5889 15024
imp 15025 92
imp 318 15026
imp 15027 92
imp 15018 15028
imp 15029 92
imp 12611 92
imp 12497 973
imp 15031 15032
spec 12529 0 12559
spec 15033 8 15034
mp 983 15035 1242
mp 15030 15036 1242
subst 15007 125 15002 15017 15037
+ 1743 8
= 0 15006
= 15006 45
refl 348
law 15042
subst 15041 73 1743 14019 15043
subst 15040 348 15039 15044 15043
+ 8 1743
spec 12284 1743 12285
= 420 28
refl 15001
law 15049
subst 15048 73 1743 14019 15050
subst 15005 15046 15039 15047 15051
subst 15005 15039 348 15045 15052
subst 15005 348 15002 15038 15053
mp 15003 15004 15054
intro 15055
mp 642 15000 15056
intro 15057
mp 14999 1242 15058
intro 15059
gen 15060
mp 14986 14991 15061
intro 15062
dne 15063
intro 15064
gen 15065
gen 15066
gen 15067
mp 649 14984 15068
intro 15069
imp 12497 544
imp 12484 15071
imp 656 15072
imp 12526 611
imp 12512 15074
imp 1066 15075
all 15076
imp 12553 92
imp 297 15078
imp 15079 92
imp 12552 15080
imp 12540 15081
imp 318 15082
all 15083
all 15084
spec 630 125 1242
spec 15085 20 15086
spec 15077 8 15087
spec 15073 0 15088
mp 318 15089 12599
mp 551 15090 1242
mp 331 15091 1242
mp 301 15092 12314
intro 15093
dne 15094
mp 299 1242 15095
intro 15096
mp 314 1242 1242
intro 15098
intro 15099
mp 330 1242 15100
intro 15101
dne 15102
mp 312 15103 1242
= 539 0
= 539 1743
subst 15106 20 1 1242 13923
subst 15105 2620 1 4249 15107
subst 12156 72 1 15108 12158
subst 12138 5 0 13325 15109
subst 12138 0 125 15104 15110
mp 299 1242 15111
intro 15112
mp 714 15097 15113
intro 15114
dne 15115
intro 15116
intro 15117
gen 15118
gen 15119
gen 15120
gen 15121
mp 637 15070 15122
intro 15123
mp 318 12583 1242
= 12137 140
imp 15126 92
imp 660 15127
imp 15128 92
= 661 436
imp 15130 92
all 15131
imp 15132 92
imp 15133 92
imp 660 15134
imp 15135 92
imp 596 15131
imp 15137 92
+ 1037 0
= 15139 728
imp 15140 92
imp 3041 15141
imp 15142 92
imp 651 92
imp 3835 15144
+ 437 0
= 15146 728
imp 15147 92
imp 3041 15148
imp 15149 92
imp 5662 614
imp 15151 92
imp 15150 15152
imp 12642 15153
spec 12667 0 12715
spec 15154 20 15155
mp 12637 15156 1242
mp 15138 15157 1242
mp 651 1242 1242
intro 15159
intro 15160
mp 15145 15158 15161
intro 15162
dne 15163
subst 15143 8 20 15164 1242
intro 15165
mp 596 1242 1242
mp 15130 15167 1242
intro 15168
mp 15138 15166 15169
mp 602 1242 15170
intro 15171
gen 15172
mp 15132 1242 15173
intro 15174
dne 15175
intro 15176
mp 15133 1242 1242
intro 15178
intro 15179
mp 15135 1242 15180
intro 15181
dne 15182
mp 15133 15177 15183
intro 15184
mp 660 1242 1242
intro 15186
intro 15187
mp 15135 1242 15188
intro 15189
dne 15190
mp 660 15185 15191
intro 15192
imp 650 14735
imp 656 15136
imp 15195 92
imp 15194 15196
mp 15195 1242 1242
intro 15198
intro 15199
mp 15197 1242 15200
intro 15201
dne 15202
mp 656 15203 1242
mp 15136 15193 15204
intro 15205
mp 541 15206 12756
intro 15207
mp 538 15208 12761
intro 15209
mp 544 15210 1242
mp 15129 1242 15211
intro 15212
gen 15213
mp 546 15125 15214
intro 15215
dne 15216
intro 15217
intro 15218
intro 15219
gen 15220
gen 15221
gen 15222
gen 15223
mp 631 15124 15224
intro 15225
= 436 206
imp 15227 92
all 15228
spec 268 140 1242
= 263 275
imp 15231 92
all 15232
imp 15233 92
= 263 570
imp 15235 92
all 15236
imp 15237 92
= 571 8
imp 15239 92
all 15240
imp 15241 92
imp 15242 267
imp 15238 15243
spec 13377 181 13378
spec 15244 140 15245
imp 115 273
spec 188 1 1242
spec 15247 20 15248
mp 12589 15249 12594
mp 15234 15246 15250
intro 15167
intro 15252
mp 601 1242 15253
intro 15254
dne 15255
mp 596 15251 15256
mp 1066 15230 15257
= 140 20
imp 612 92
imp 15259 15260
imp 15261 92
= 571 9
imp 15263 92
all 15264
imp 15265 92
* 206 140
+ 15267 125
= 15268 728
imp 15269 92
imp 15266 15270
imp 15271 92
* 206 20
+ 15273 8
= 15274 728
imp 15275 92
imp 186 15276
imp 15277 92
= 11 728
imp 15279 92
all 15280
imp 15281 92
imp 15282 3381
imp 3036 15283
spec 227 140 1242
spec 15284 20 15285
= 592 181
imp 15287 92
all 15288
imp 15289 92
* 9 125
+ 15291 20
= 15292 1075
+ 61 140
= 15294 1075
imp 15295 6910
imp 15293 15296
imp 15290 15297
= 571 275
imp 15299 92
all 15300
imp 15301 92
* 181 8
+ 15303 125
= 15304 1132
* 181 0
+ 15306 436
= 15307 1132
imp 15308 217
imp 15305 15309
imp 15302 15310
all 15311
= 11605 570
imp 15313 92
all 15314
imp 15315 92
+ 12843 140
= 15317 1119
+ 280 20
= 15319 1119
imp 15320 217
imp 15318 15321
imp 15316 15322
all 15323
all 15324
= 578 1127
= 581 1127
imp 15327 217
imp 15326 15328
imp 576 15329
all 15330
all 15331
all 15332
= 578 1114
= 581 1114
imp 15335 217
imp 15334 15336
imp 576 15337
all 15338
all 15339
all 15340
all 15341
spec 590 728 1242
spec 15342 0 15343
spec 15333 8 15344
spec 15325 125 15345
spec 15312 20 15346
spec 15298 140 15347
mp 186 15348 1242
mp 15275 15349 1242
mp 15269 15350 1242
mp 3030 15286 15351
= 11605 181
imp 15353 92
all 15354
imp 15355 92
* 9 436
+ 15357 140
= 15358 1075
+ 61 20
= 15360 1075
imp 15361 15282
imp 15359 15362
imp 15356 15363
= 9290 275
imp 15365 92
all 15366
imp 15367 92
+ 15303 436
= 15369 1132
+ 15306 125
= 15371 1132
imp 15372 217
imp 15370 15373
imp 15368 15374
all 15375
= 9297 570
imp 15377 92
all 15378
imp 15379 92
+ 12843 728
= 15381 1119
imp 15382 15321
imp 15380 15383
all 15384
all 15385
spec 15333 125 15344
spec 15386 8 15387
spec 15376 140 15388
spec 15364 20 15389
mp 15266 15390 1242
mp 15269 15391 1242
mp 15275 15392 1242
mp 11586 15352 15393
mp 15259 1242 15394
+ 15267 8
= 15268 15396
= 13049 45
imp 15398 15259
= 13171 16
imp 15400 6972
all 15401
spec 49 125 1242
spec 15402 8 15403
spec 15399 15267 15404
= 15358 0
= 15292 15360
refl 140
law 15408
subst 12513 140 20 15394 15409
refl 15274
law 15411
subst 15407 20 140 15410 15412
= 0 15292
subst 15414 15274 728 1242 15412
subst 7629 15274 15396 15413 15415
subst 15406 728 15396 15416 1242
mp 15397 15405 15417
mp 612 15395 15418
intro 15419
intro 15420
mp 15275 1242 1242
intro 15422
intro 15423
mp 15277 1242 15424
intro 15425
dne 15426
mp 15275 15421 15427
intro 15428
mp 186 1242 1242
intro 15430
intro 15431
mp 15277 1242 15432
intro 15433
dne 15434
mp 186 15429 15435
intro 15436
+ 12142 20
= 15438 1075
imp 15439 92
imp 7008 15440
imp 15441 92
subst 15442 436 206 1242 1242
mp 15278 15437 15443
intro 15444
mp 15269 1242 1242
intro 15446
intro 15447
mp 15271 1242 15448
intro 15449
dne 15450
mp 15269 15445 15451
intro 15452
mp 15266 1242 1242
intro 15454
intro 15455
mp 15271 1242 15456
intro 15457
dne 15458
mp 15266 15453 15459
intro 15460
+ 1372 140
= 15462 1075
imp 15463 92
imp 12116 15464
imp 15465 92
subst 15466 436 206 1242 1242
mp 15272 15461 15467
mp 15262 1242 15468
intro 15469
gen 15470
mp 15229 15258 15471
intro 15472
dne 15473
intro 15474
intro 15475
gen 15476
gen 15477
gen 15478
gen 15479
gen 15480
gen 15481
mp 624 15226 15482
intro 15483
* 572 20
+ 15485 140
s 15486
+ 15487 0
= 15488 15486
imp 15489 92
all 15490
imp 15491 92
spec 194 578 1242
* 572 8
+ 15494 125
+ 15495 0
= 15496 15486
imp 15497 92
all 15498
imp 15499 92
= 15488 15495
imp 15501 92
all 15502
imp 15503 92
* 9289 125
+ 15505 436
s 15506
+ 15507 0
+ 13091 140
= 15508 15509
imp 15510 92
all 15511
imp 15512 92
+ 15509 0
= 15514 8
imp 15515 92
all 15516
imp 15517 92
= 15508 8
imp 15519 92
all 15520
imp 15521 92
imp 15518 15522
imp 15513 15523
* 9296 140
+ 15525 728
s 15526
+ 15527 0
= 15528 20
imp 15529 92
all 15530
imp 15531 92
= 15528 8
imp 15533 92
all 15534
imp 15535 92
imp 121 15536
imp 15532 15537
all 15538
s 578
spec 138 15540 1242
spec 15539 581 15541
spec 15524 578 15542
+ 15485 572
+ 15544 0
= 15545 15495
imp 15546 92
all 15547
imp 15548 92
= 15488 15544
imp 15550 92
all 15551
imp 15552 92
+ 15505 9289
= 15508 15554
imp 15555 92
all 15556
imp 15557 92
+ 15554 0
= 15559 8
imp 15560 92
all 15561
imp 15562 92
imp 15563 15522
imp 15558 15564
+ 577 570
spec 15539 15566 15541
spec 15565 581 15567
+ 15485 570
+ 15569 0
= 15570 15544
imp 15571 92
all 15572
imp 15573 92
= 15488 15569
imp 15575 92
all 15576
imp 15577 92
+ 15505 572
= 15508 15579
imp 15580 92
all 15581
imp 15582 92
+ 15579 0
= 15584 8
imp 15585 92
all 15586
imp 15587 92
imp 15588 15522
imp 15583 15589
+ 577 275
spec 15539 15591 15541
spec 15590 15566 15592
= 15540 15591
= 15487 0
imp 15595 15522
spec 123 15540 1242
spec 15596 15591 15597
= 0 15569
addS 577 125
law 15600
refl 15591
law 15602
subst 15599 15591 15540 15601 15603
mp 15594 15598 15604
mp 15578 15593 15605
+ 15485 0
= 15607 15485
imp 15608 92
all 15609
imp 15610 92
+ 15505 0
= 15612 15505
imp 15613 92
all 15614
imp 15615 92
+ 15505 8
= 15584 15617
imp 15618 92
all 15619
imp 15620 92
imp 12116 15621
imp 15616 15622
+ 15525 0
= 15624 15525
imp 15625 92
all 15626
imp 15627 92
+ 15525 20
+ 15629 0
+ 15525 8
= 15630 15631
imp 15632 92
all 15633
imp 15634 92
imp 121 15635
imp 15628 15636
all 15637
* 9355 436
+ 15639 0
= 15640 125
imp 15641 92
all 15642
imp 15643 92
+ 15639 20
+ 15645 0
= 15646 148
imp 15647 92
all 15648
imp 15649 92
imp 121 15650
imp 15644 15651
all 15652
all 15653
spec 157 577 1242
spec 15654 577 15655
spec 15638 275 15656
spec 15623 570 15657
spec 110 577 1242
mp 15611 15658 15659
mp 576 15660 1242
mp 15574 15606 15661
mp 15553 15568 15662
+ 15494 0
= 15664 15495
imp 15665 92
all 15666
imp 15667 92
= 15545 15494
imp 15669 92
all 15670
imp 15671 92
= 15559 13091
imp 15673 92
all 15674
imp 15675 92
= 13092 8
imp 15677 92
all 15678
imp 15679 92
imp 15680 15563
imp 15676 15681
+ 15525 9296
+ 15683 0
= 15684 20
imp 15685 92
all 15686
imp 15687 92
= 15684 8
imp 15689 92
all 15690
imp 15691 92
imp 121 15692
imp 15688 15693
all 15694
spec 138 15566 1242
spec 15695 580 15696
spec 15682 581 15697
* 572 181
+ 15699 0
= 15700 15494
imp 15701 92
all 15702
imp 15703 92
= 15545 15699
imp 15705 92
all 15706
imp 15707 92
* 9289 275
= 15559 15709
imp 15710 92
all 15711
imp 15712 92
+ 15709 0
= 15714 8
imp 15715 92
all 15716
imp 15717 92
imp 15718 15563
imp 15713 15719
* 570 9
spec 15695 15721 15696
spec 15720 580 15722
= 15566 15721
= 15544 0
imp 15725 15563
spec 123 15566 1242
spec 15726 15721 15727
= 0 15699
mulS 570 8
law 15730
refl 15721
law 15732
subst 15729 15721 15566 15731 15733
mp 15724 15728 15734
mp 15708 15723 15735
= 11605 572
imp 15737 92
all 15738
imp 15739 92
= 9290 9289
imp 15741 92
all 15742
imp 15743 92
* 9289 8
= 15714 15745
imp 15746 92
all 15747
imp 15748 92
imp 7008 15749
imp 15744 15750
= 9297 9296
imp 15752 92
all 15753
imp 15754 92
* 9296 8
= 13101 15756
imp 15757 92
all 15758
imp 15759 92
imp 121 15760
imp 15755 15761
all 15762
+ 9355 0
= 15764 125
imp 15765 92
all 15766
imp 15767 92
* 9355 20
+ 15769 0
= 15770 161
imp 15771 92
all 15772
imp 15773 92
imp 121 15774
imp 15768 15775
all 15776
all 15777
spec 170 570 1242
spec 15778 570 15779
spec 15763 9 15780
spec 15751 0 15781
spec 110 570 1242
mp 15740 15782 15783
mp 199 15784 1242
mp 15704 15736 15785
mp 15672 15698 15786
= 581 581
spec 15666 20 1242
refl 581
law 15790
mp 15788 15789 15791
intro 15792
mp 15668 15787 15793
mp 15549 15663 15794
mp 15504 15543 15795
= 581 578
= 15495 0
imp 15798 15518
spec 123 581 1242
spec 15799 578 15800
= 0 15486
refl 578
law 15803
subst 15802 578 436 1242 15804
subst 15798 436 578 15805 1242
mp 15797 15801 15806
mp 15500 15796 15807
mp 15492 15493 15808
intro 15809
mp 199 15810 12075
intro 15811
dne 15812
intro 15813
intro 15814
intro 15815
gen 15816
gen 15817
gen 15818
gen 15819
gen 15820
gen 15821
mp 591 15484 15822
intro 15823
imp 6228 92
spec 223 0 1242
spec 222 8 15826
imp 6237 7013
spec 219 8 1242
spec 15828 0 15829
mp 213 15830 1242
mp 217 15827 15831
spec 5934 0 5935
subst 6228 0 8 1242 9267
mp 117 15833 15834
mp 121 1242 15835
intro 15836
mp 15825 15832 15837
intro 15838
gen 15839
gen 15840
mp 569 15824 15841
intro 15842
= 298 140
imp 15844 92
imp 297 15845
imp 15846 92
imp 15847 92
all 15848
imp 15849 92
imp 15850 92
all 15851
imp 15852 92
imp 267 15853
spec 310 8 1242
spec 15854 0 15855
mp 267 15856 13733
imp 14986 92
imp 650 204
imp 611 92
all 15860
imp 15861 92
imp 656 15862
imp 15863 92
imp 15859 15864
imp 15865 92
imp 15866 92
all 15867
imp 15868 92
spec 15867 8 1242
imp 544 12484
imp 611 12512
all 15872
imp 15080 12540
all 15874
all 15875
spec 555 125 1242
spec 15876 20 15877
spec 15873 8 15878
spec 15871 0 15879
mp 302 15880 1242
mp 551 15870 15881
intro 15882
mp 15869 1242 15883
intro 15884
gen 15885
mp 304 1242 15886
intro 15887
dne 15888
mp 15858 1242 15889
intro 15890
gen 15891
mp 307 15857 15892
intro 15893
dne 15894
mp 564 1242 15895
intro 15896
imp 204 2705
* 8 1
+ 15899 0
= 15900 20
imp 15901 92
imp 347 15902
imp 15903 92
imp 15904 92
all 15905
imp 15906 92
imp 267 15907
imp 15908 92
imp 15898 15909
imp 15910 92
spec 562 1 1242
intro 2711
mp 15898 1242 15913
spec 11851 0 11852
mp 267 15915 1242
mp 2683 15916 13659
intro 15917
dne 15918
intro 15919
mp 15908 15914 15920
intro 15921
mp 15911 15912 15922
intro 15923
mp 564 1242 15924
intro 15925
mp 205 15897 15926
intro 15927
dne 15928
gen 15929
gen 15930
mp 566 15843 15931
intro 15932
spec 11851 20 11852
= 263 181
imp 15935 92
all 15936
imp 15937 92
imp 199 267
imp 15938 15939
spec 13377 206 13378
spec 15940 20 15941
spec 15247 0 15248
mp 115 15943 13728
mp 273 15942 15944
mp 297 15945 12325
mp 318 15934 15946
refl 20
law 15948
subst 313 20 1 1242 15949
mp 12584 15947 15950
intro 15951
dne 15952
intro 15953
mp 534 1242 15954
spec 545 0 1242
mp 302 15956 1242
intro 15957
intro 15958
mp 548 15955 15959
intro 15960
intro 15961
gen 15962
gen 15963
gen 15964
gen 15965
mp 556 15933 15966
intro 15967
+ 125 72
+ 1 73
= 15969 15970
imp 15971 92
all 15972
imp 15973 92
imp 15974 92
all 15975
imp 15976 92
spec 434 0 1242
spec 433 8 15978
+ 140 72
= 15980 15970
imp 15981 92
all 15982
imp 15983 92
imp 15984 92
all 15985
imp 15986 92
+ 140 73
= 15969 15988
imp 15989 92
all 15990
imp 15991 92
imp 15992 92
all 15993
imp 15994 92
+ 140 161
+ 436 319
= 15996 15997
imp 15998 92
all 15999
imp 16000 92
imp 16001 92
all 16002
imp 16003 92
+ 436 161
+ 20 319
= 16005 16006
imp 16007 92
all 16008
imp 16009 92
imp 16010 92
all 16011
imp 16012 92
= 15996 16006
imp 16014 92
all 16015
imp 16016 92
imp 16017 92
all 16018
imp 16019 92
imp 16013 16020
imp 16004 16021
+ 436 470
= 16023 482
imp 16024 92
all 16025
imp 16026 92
imp 16027 92
all 16028
imp 16029 92
= 16023 473
imp 16031 92
all 16032
imp 16033 92
imp 16034 92
all 16035
imp 16036 92
imp 480 16037
imp 16030 16038
all 16039
spec 468 0 1242
spec 467 8 16041
spec 16040 20 16042
spec 16022 1 16043
+ 125 73
= 15980 16045
imp 16046 92
all 16047
imp 16048 92
imp 16049 92
all 16050
imp 16051 92
= 420 15997
imp 16053 92
all 16054
imp 16055 92
imp 16056 92
all 16057
imp 16058 92
imp 16013 16059
spec 492 0 1242
spec 491 20 16061
spec 16060 8 16062
+ 436 1423
+ 20 940
= 16064 16065
imp 16066 92
all 16067
imp 16068 92
imp 16069 92
all 16070
imp 16071 92
imp 16072 16013
imp 13867 16073
= 319 728
imp 16075 92
all 16076
imp 16077 92
+ 125 1529
+ 20 1335
= 16079 16080
imp 16081 92
all 16082
imp 16083 92
imp 16084 92
all 16085
imp 16086 92
imp 16087 480
imp 16078 16088
all 16089
spec 502 0 1242
spec 501 125 16091
spec 16090 20 16092
spec 16074 8 16093
mp 516 1242 1242
intro 16095
intro 16096
mp 518 1242 16097
intro 16098
dne 16099
mp 375 1242 1242
intro 16101
intro 16102
mp 515 16100 16103
intro 16104
dne 16105
mp 375 16094 16106
mp 447 16107 1242
mp 16052 16063 16108
mp 15995 16044 16109
spec 505 0 1242
spec 504 20 16111
mp 371 1242 1242
intro 16113
intro 16114
mp 518 1242 16115
intro 16116
dne 16117
mp 371 16112 16118
mp 15987 16110 16119
mp 15977 15979 16120
mp 252 1242 16121
mp 375 1242 16106
imp 732 371
imp 510 16124
all 16125
imp 16126 92
imp 13867 16127
imp 16128 92
imp 16129 92
imp 873 16130
mp 16129 1242 1242
intro 16132
intro 16133
mp 16131 1242 16134
intro 16135
dne 16136
mp 16126 1242 1242
intro 16138
intro 16139
mp 16128 16137 16140
intro 16141
dne 16142
spec 16125 0 16143
+ 436 72
= 16145 15970
imp 16146 92
all 16147
imp 16148 92
imp 16149 92
all 16150
imp 16151 92
spec 433 125 15978
= 16145 15988
imp 16154 92
all 16155
imp 16156 92
imp 16157 92
all 16158
imp 16159 92
+ 728 161
= 16161 15997
imp 16162 92
all 16163
imp 16164 92
imp 16165 92
all 16166
imp 16167 92
= 16161 16006
imp 16169 92
all 16170
imp 16171 92
imp 16172 92
all 16173
imp 16174 92
imp 16013 16175
imp 16168 16176
+ 1075 470
= 16178 482
imp 16179 92
all 16180
imp 16181 92
imp 16182 92
all 16183
imp 16184 92
= 16178 473
imp 16186 92
all 16187
imp 16188 92
imp 16189 92
all 16190
imp 16191 92
imp 480 16192
imp 16185 16193
all 16194
spec 467 125 16041
spec 16195 20 16196
spec 16177 1 16197
+ 436 73
= 15980 16199
imp 16200 92
all 16201
imp 16202 92
imp 16203 92
all 16204
imp 16205 92
spec 16060 125 16062
= 14894 16080
imp 16208 92
all 16209
imp 16210 92
imp 16211 92
all 16212
imp 16213 92
imp 16214 16013
imp 13574 16215
+ 125 2442
+ 20 1507
= 16217 16218
imp 16219 92
all 16220
imp 16221 92
imp 16222 92
all 16223
imp 16224 92
imp 16225 480
imp 13507 16226
all 16227
spec 501 140 16091
spec 16228 20 16229
spec 16216 125 16230
mp 510 16231 1242
+ 140 940
= 16064 16233
imp 16234 92
all 16235
imp 16236 92
imp 16237 92
all 16238
imp 16239 92
+ 728 1529
= 16241 16080
imp 16242 92
all 16243
imp 16244 92
imp 16245 92
all 16246
imp 16247 92
+ 20 1529
+ 728 1335
= 16249 16250
imp 16251 92
all 16252
imp 16253 92
imp 16254 92
all 16255
imp 16256 92
imp 16248 16257
+ 20 2442
= 16259 14915
imp 16260 92
all 16261
imp 16262 92
imp 16263 92
all 16264
imp 16265 92
imp 16225 16266
all 16267
spec 492 140 1242
spec 16268 125 16269
spec 16258 20 16270
mp 16240 16271 1242
mp 14891 16232 16272
mp 16206 16207 16273
mp 16160 16198 16274
mp 371 16112 1242
mp 15987 16275 16276
mp 16152 16153 16277
mp 375 16144 16278
mp 510 16279 1242
intro 16280
intro 16281
gen 16282
mp 521 16123 16283
intro 16284
mp 524 16122 16285
intro 16286
intro 16287
intro 16288
gen 16289
gen 16290
gen 16291
gen 16292
mp 533 15968 16293
intro 16294
+ 1 472
= 471 16296
imp 16297 92
all 16298
imp 16299 92
imp 16300 92
all 16301
imp 16302 92
+ 20 15008
= 16304 421
imp 16305 92
all 16306
imp 16307 92
spec 16301 1 1242
+ 8 13743
= 16310 15970
spec 16306 0 1242
= 16304 0
+ 1 161
= 0 16314
= 16314 0
+ 1 1743
spec 6 1743 1242
= 16314 5
refl 15970
law 16320
subst 16319 73 1743 14019 16321
subst 16316 16317 1743 16318 16322
subst 16315 15970 1743 16323 16321
subst 13736 1743 15970 16324 14019
subst 613 73 15970 16325 13752
= 16304 28
refl 16310
law 16328
subst 16327 13743 1 13745 16329
subst 16313 2492 8 4334 16330
subst 16313 8 15970 16326 16331
mp 16311 16312 16332
intro 16333
mp 16308 16309 16334
intro 16335
mp 16303 1242 16336
intro 16337
gen 16338
mp 431 1242 16339
intro 16340
dne 16341
intro 16342
gen 16343
gen 16344
mp 506 16295 16345
intro 16346
+ 125 940
= 14883 16348
imp 16349 92
all 16350
imp 16351 92
imp 16352 92
all 16353
imp 16354 92
+ 140 1335
= 14894 16356
imp 16357 92
all 16358
imp 16359 92
imp 16360 92
all 16361
imp 16362 92
+ 728 2442
+ 436 1507
= 16364 16365
imp 16366 92
all 16367
imp 16368 92
imp 16369 92
all 16370
imp 16371 92
* 1075 539
+ 436 16373
= 16374 16356
imp 16375 92
all 16376
imp 16377 92
spec 16370 72 1242
* 728 72
+ 140 16380
+ 125 6075
= 16381 16382
spec 16376 73 1242
= 16374 0
* 1080 8
+ 140 16386
* 2394 20
+ 436 16388
= 16389 0
+ 436 1080
= 16391 0
= 14883 0
+ 125 6074
* 2394 8
+ 140 16395
= 16396 0
+ 1855 125
* 1075 161
+ 140 16399
= 0 16400
= 16400 0
+ 125 1855
spec 13050 1855 13051
= 16400 141
= 16399 0
* 728 1743
* 1075 894
= 16408 0
* 0 1080
* 8 2394
= 16411 62
spec 13193 20 13194
refl 16410
law 16414
subst 16412 1080 1821 16413 16415
* 1356 20
* 13154 0
* 8 1335
= 16418 16419
spec 88 728 1736
spec 16420 20 16421
* 940 20
* 1529 125
= 16424 12142
refl 16423
law 16426
subst 16425 940 1356 13195 16427
= 0 16424
* 2442 0
* 1132 62
= 16430 16431
all 16432
spec 89 728 1242
spec 16433 0 16434
spec 1894 20 16435
subst 16429 16423 16407 16436 16427
subst 16409 16423 16417 16428 16437
subst 16409 16417 16410 16422 16438
subst 16409 16410 1855 16416 16439
= 16399 1335
refl 6075
law 16442
subst 16441 73 1743 14019 16443
subst 16406 16407 1855 16440 16444
refl 16382
law 16446
subst 16405 6075 1855 16445 16447
subst 16402 16403 16398 16404 16448
subst 16401 16382 16398 16449 16447
= 16396 141
= 16395 0
* 125 1075
* 16453 8
= 16454 0
* 20 1356
* 125 13154
= 16457 0
* 1743 728
spec 14478 728 14479
* 73 728
* 161 1075
= 16462 13192
refl 16461
law 16464
subst 16463 73 1743 14019 16465
= 0 16462
spec 1753 728 14487
subst 16467 16461 16456 16468 16465
subst 16458 16461 16459 16466 16469
subst 16458 16459 1855 16460 16470
* 125 1529
= 16472 319
refl 6063
law 16474
subst 16473 940 1356 13195 16475
* 16453 0
* 125 1335
= 16477 16478
spec 1985 728 1986
spec 16479 0 16480
subst 16455 6063 16456 16476 16481
subst 16455 16456 1855 16471 16482
= 16395 67
refl 6074
law 16485
subst 16484 1080 1821 16413 16486
subst 16452 6062 1855 16483 16487
refl 16394
law 16489
subst 16451 6074 1855 16488 16490
subst 16397 16403 16398 16404 16491
subst 16397 16398 16382 16450 16492
+ 140 67
= 14883 16494
= 0 2394
refl 1080
law 16497
subst 16496 1080 436 1242 16498
refl 440
law 16500
subst 16495 436 1080 16499 16501
subst 16393 16394 16382 16493 16502
subst 16392 440 16382 16503 1242
+ 436 1743
= 16389 16505
refl 16387
law 16507
subst 16506 1080 436 1242 16508
subst 16390 438 16382 16504 16509
+ 1822 140
= 0 16389
+ 140 1822
spec 13172 1822 13173
= 16389 3026
= 16388 0
* 1821 8
* 16453 20
= 16518 0
* 20 1630
* 125 5987
= 16521 0
* 887 728
= 13424 14492
spec 1754 20 1755
spec 16524 728 16525
* 72 728
* 539 1075
= 16528 13192
refl 16527
law 16530
subst 16529 72 887 12145 16531
= 0 16528
= 705 14433
spec 1985 8 1986
spec 16534 728 16535
subst 16533 16527 16520 16536 16531
subst 16522 16527 16523 16532 16537
subst 16522 16523 1822 16526 16538
* 20 1423
* 125 2928
= 16541 319
spec 13193 8 13194
refl 16540
law 16544
subst 16542 1423 1630 16543 16545
spec 16479 8 16480
subst 16519 16540 16520 16546 16547
subst 16519 16520 1822 16539 16548
= 16388 1743
refl 16386
law 16551
subst 16550 1080 1821 16413 16552
subst 16516 16517 1822 16549 16553
subst 16515 16386 1822 16554 16508
subst 16390 16513 16511 16514 16555
subst 16512 16387 16511 16556 16508
= 16374 3026
= 16373 0
* 1075 752
= 16560 0
* 20 2394
= 16562 73
refl 1873
law 16564
subst 16563 1080 1821 16413 16565
* 1630 20
* 5987 0
* 20 1335
= 16568 16569
spec 1754 728 1755
spec 16570 20 16571
* 2928 125
= 16573 12142
refl 1886
law 16575
subst 16574 1423 1630 16543 16576
= 0 16573
* 2928 0
* 1075 73
= 16579 16580
spec 16433 8 16434
spec 16581 20 16582
subst 16578 1886 1868 16583 16576
subst 16561 1886 16567 16577 16584
subst 16561 16567 1873 16572 16585
subst 16561 1873 1822 16566 16586
= 16373 1335
refl 16380
law 16589
subst 16588 72 887 12145 16590
subst 16559 1868 1822 16587 16591
refl 16381
law 16593
subst 16558 16380 1822 16592 16594
subst 16385 16513 16511 16514 16595
subst 16385 16511 16387 16557 16596
subst 16385 16387 16382 16510 16597
mp 16383 16384 16598
intro 16599
mp 16378 16379 16600
intro 16601
mp 16372 1242 16602
intro 16603
gen 16604
mp 443 1242 16605
intro 16606
dne 16607
mp 16363 1242 16608
intro 16609
gen 16610
mp 446 1242 16611
intro 16612
dne 16613
mp 16355 1242 16614
intro 16615
gen 16616
mp 496 1242 16617
intro 16618
dne 16619
intro 16620
intro 16621
gen 16622
gen 16623
gen 16624
gen 16625
mp 503 16347 16626
intro 16627
spec 14889 0 1242
= 473 471
spec 14877 8 1242
+ 140 1370
= 0 16632
refl 471
law 16634
subst 16633 471 473 1242 16635
mp 16630 16631 16636
intro 16637
mp 14879 16629 16638
intro 16639
mp 14891 1242 16640
intro 16641
gen 16642
mp 476 1242 16643
intro 16644
dne 16645
mp 14882 1242 16646
intro 16647
gen 16648
mp 479 1242 16649
intro 16650
dne 16651
intro 16652
gen 16653
gen 16654
gen 16655
mp 493 16628 16656
intro 16657
= 16064 16348
imp 16659 92
all 16660
imp 16661 92
imp 16662 92
all 16663
imp 16664 92
= 16241 16356
imp 16666 92
all 16667
imp 16668 92
imp 16669 92
all 16670
imp 16671 92
+ 1075 2442
= 16673 16365
imp 16674 92
all 16675
imp 16676 92
imp 16677 92
all 16678
imp 16679 92
* 1119 8
+ 1132 16681
* 1119 0
+ 728 16683
= 16682 16684
imp 16685 92
all 16686
imp 16687 92
imp 16688 92
all 16689
imp 16690 92
* 1132 146
+ 1075 16692
= 16693 16365
imp 16694 92
all 16695
imp 16696 92
spec 16689 148 1242
* 1075 148
+ 728 16699
* 1075 28
+ 140 16701
= 16700 16702
spec 16695 28 1242
= 16693 0
+ 728 2394
+ 16706 1529
+ 1075 1281
+ 16708 2428
= 16709 0
+ 436 2928
+ 16711 1529
+ 728 2979
+ 16713 2428
= 16714 0
+ 14894 2928
+ 728 2428
+ 16717 2979
= 16718 0
+ 16356 2928
+ 436 2442
+ 16721 2979
= 16722 0
+ 5987 140
+ 13192 16724
* 1132 148
+ 436 16726
= 0 16727
= 16727 0
+ 13192 5987
+ 140 16730
* 8 1132
* 125 1132
+ 16732 16733
+ 436 16734
= 16735 0
+ 140 5987
+ 13192 16737
+ 436 16733
+ 16732 16739
+ 16732 0
= 16740 16741
spec 13172 5987 13173
refl 16738
law 16744
subst 16742 16737 16724 16743 16745
+ 436 16741
+ 16732 3026
= 16747 16748
spec 13268 13192 13269
spec 16749 5987 16750
subst 16736 16738 16725 16746 16751
= 16727 3026
= 16726 0
* 1075 45
+ 8 125
* 1132 16756
= 16757 0
+ 1335 2928
+ 2442 2979
= 16760 0
+ 13192 2928
+ 16732 2979
= 16763 16741
* 0 1132
= 1507 16765
spec 69 1075 1242
spec 16766 20 16767
refl 16762
law 16769
subst 16764 2928 5987 16768 16770
+ 0 2979
= 16760 16772
spec 16766 0 16767
refl 16759
law 16775
subst 16773 1335 13192 16774 16776
subst 16761 16762 16730 16771 16777
* 1132 11
+ 2442 1507
= 16779 16780
* 1119 11
+ 16681 16683
= 16782 16783
all 16784
spec 77 1075 1242
spec 16785 0 16786
spec 16781 20 16787
subst 16758 16759 16730 16778 16788
= 16726 1507
spec 12254 0 12255
refl 16701
law 16792
subst 16790 28 45 16791 16793
subst 16754 16755 16730 16789 16794
refl 16702
law 16796
subst 16753 16701 16730 16795 16797
subst 16729 16731 16725 16752 16798
subst 16728 16702 16725 16799 16797
+ 13192 140
+ 16801 5987
+ 16732 436
+ 16803 16733
= 16804 0
+ 16803 0
= 16806 16748
+ 13534 8
+ 16808 0
+ 13534 11
= 16809 16810
all 16811
spec 26 13192 1242
spec 16812 140 16813
spec 16807 5987 16814
subst 16805 16738 16725 16746 16815
+ 16801 2928
+ 16803 2979
= 16818 16806
refl 16817
law 16820
subst 16819 2928 5987 16768 16821
= 16722 16772
= 16721 0
+ 140 13192
spec 13172 13192 13173
= 16721 3026
refl 16356
law 16828
subst 16827 1335 13192 16774 16829
subst 16824 16825 16801 16826 16830
refl 16720
law 16832
subst 16823 16356 16801 16831 16833
subst 16723 16817 16802 16822 16834
subst 16723 16802 16725 16816 16835
subst 16723 16725 16702 16800 16836
= 16718 16772
refl 16716
law 16839
subst 16838 14894 16356 1242 16840
subst 16719 16720 16702 16837 16841
+ 5987 436
+ 13154 16843
= 0 16718
+ 13233 5987
+ 13241 728
+ 16847 16733
= 16848 0
+ 436 5987
+ 13154 16850
+ 728 16733
+ 13241 16852
= 16853 13243
+ 0 728
= 3032 16855
spec 18 436 1242
spec 16856 5987 16857
refl 16851
law 16859
subst 16854 16850 16843 16858 16860
+ 16847 0
+ 13241 3032
= 16862 16863
* 125 1119
+ 16865 8
+ 16866 0
+ 16865 11
= 16867 16868
all 16869
spec 26 13154 1242
spec 16870 436 16871
spec 16864 5987 16872
subst 16849 16851 16844 16861 16873
+ 13233 2928
+ 16847 2979
= 16876 16862
refl 16875
law 16878
subst 16877 2928 5987 16768 16879
= 16717 0
+ 436 13154
spec 16856 13154 16857
= 16717 3032
spec 16766 8 16767
refl 14894
law 16886
subst 16884 1529 13154 16885 16887
subst 16881 16882 13233 16883 16888
subst 16838 14894 13233 16889 16840
subst 16719 16875 16846 16880 16890
subst 16719 16846 16844 16874 16891
subst 16845 16716 16844 16892 16840
+ 16843 13154
+ 16733 728
+ 16895 13241
= 16896 0
+ 5987 13233
+ 16733 13243
+ 16733 0
+ 13241 16900
= 16899 16901
* 140 1119
+ 16903 11
+ 16903 0
+ 8 16905
= 16904 16906
all 16907
spec 37 5987 1242
spec 16908 13154 16909
spec 16902 436 16910
+ 5987 16882
+ 728 13241
+ 16733 16913
= 16914 16900
refl 16912
law 16916
subst 16915 16882 13233 16883 16917
+ 16895 0
+ 16733 3032
= 16919 16920
+ 16903 8
+ 16922 0
= 16923 16904
all 16924
spec 26 5987 1242
spec 16925 436 16926
spec 16921 13154 16927
subst 16897 16912 16898 16918 16928
subst 16897 16898 16844 16911 16929
+ 16843 1529
+ 16895 2428
= 16932 16919
refl 16931
law 16934
subst 16933 1529 13154 16885 16935
+ 0 2428
= 16714 16937
= 16713 0
= 16713 3032
refl 16711
law 16941
subst 16940 2928 5987 16768 16942
subst 16939 16850 16843 16858 16943
refl 16712
law 16945
subst 16938 16711 16843 16944 16946
subst 16715 16931 16894 16936 16947
subst 16715 16894 16844 16930 16948
subst 16715 16844 16716 16893 16949
subst 16715 16716 16702 16842 16950
= 16709 16937
refl 16707
law 16953
subst 16952 16706 16711 1242 16954
subst 16710 16712 16702 16951 16955
+ 16453 728
+ 13154 16957
= 0 16709
+ 16957 13154
* 140 1132
+ 16961 1075
+ 16962 13241
= 16963 0
+ 13154 728
+ 16453 16965
+ 16961 13243
+ 16961 0
+ 13241 16968
= 16967 16969
* 436 1119
+ 16971 11
+ 16971 0
+ 8 16973
= 16972 16974
all 16975
spec 37 16453 1242
spec 16976 13154 16977
spec 16970 728 16978
+ 728 13154
+ 16453 16980
+ 1075 13241
+ 16961 16982
= 16983 16968
spec 13219 13154 13220
refl 16981
law 16986
subst 16984 16980 16965 16985 16987
+ 16962 0
+ 16961 5982
= 16989 16990
+ 16971 8
+ 16992 0
= 16993 16972
all 16994
spec 26 16453 1242
spec 16995 728 16996
spec 16991 13154 16997
subst 16964 16981 16966 16988 16998
subst 16964 16966 16958 16979 16999
+ 16957 1529
+ 16962 2428
= 17002 16989
refl 17001
law 17004
subst 17003 1529 13154 16885 17005
= 16708 0
+ 728 16453
spec 13219 16453 13220
= 16708 5982
spec 16766 125 16767
refl 16706
law 17012
subst 17010 2394 16453 17011 17013
subst 17007 17008 16957 17009 17014
subst 16952 16706 16957 17015 16954
subst 16710 17001 16960 17006 17016
subst 16710 16960 16958 17000 17017
subst 16959 16707 16958 17018 16954
+ 13154 16453
+ 728 17020
+ 13241 16961
+ 1075 17022
= 17023 0
+ 13154 17008
+ 1075 16961
+ 13241 17026
= 17027 13243
refl 17025
law 17029
subst 17028 17008 16957 17009 17030
+ 1075 13243
+ 13241 5982
= 17032 17033
+ 1132 11
+ 1132 0
+ 8 17036
= 17035 17037
all 17038
spec 37 728 1242
spec 17039 13154 17040
spec 17034 16453 17041
subst 17024 17025 16958 17031 17042
= 16693 5982
= 16692 0
* 1075 16756
* 1132 9315
= 17047 0
+ 1529 2394
+ 2428 1281
= 17050 0
+ 13154 2394
+ 13241 1281
= 17053 13243
refl 17052
law 17055
subst 17054 2394 16453 17011 17056
+ 0 1281
= 17050 17058
refl 17049
law 17060
subst 17059 1529 13154 16885 17061
subst 17051 17052 17020 17057 17062
* 1132 28
+ 2428 1507
= 17064 17065
spec 16785 8 16786
spec 17066 125 17067
subst 17048 17049 17020 17063 17068
= 16692 1507
spec 13050 8 13051
refl 16699
law 17072
subst 17070 148 16756 17071 17073
subst 17045 17046 17020 17069 17074
refl 16700
law 17076
subst 17044 16699 17020 17075 17077
subst 16705 17021 16958 17043 17078
subst 16705 16958 16707 17019 17079
subst 16705 16707 16702 16956 17080
mp 16703 16704 17081
intro 17082
mp 16697 16698 17083
intro 17084
mp 16691 1242 17085
intro 17086
gen 17087
mp 16359 1242 17088
intro 17089
dne 17090
mp 16680 1242 17091
intro 17092
gen 17093
mp 16362 1242 17094
intro 17095
dne 17096
mp 16672 1242 17097
intro 17098
gen 17099
mp 443 1242 17100
intro 17101
dne 17102
mp 16665 1242 17103
intro 17104
gen 17105
mp 446 1242 17106
intro 17107
dne 17108
intro 17109
intro 17110
gen 17111
gen 17112
gen 17113
gen 17114
mp 469 16658 17115
intro 17116
+ 125 159
= 472 17118
imp 17119 92
all 17120
imp 17121 92
= 472 159
imp 17123 92
all 17124
imp 17125 92
= 439 5905
imp 17127 92
all 17128
imp 17129 92
imp 17130 13570
imp 13871 17131
= 940 21
imp 17133 92
all 17134
imp 17135 92
= 940 20
imp 17137 92
all 17138
imp 17139 92
imp 17136 17140
imp 13578 17141
all 17142
spec 418 125 1242
spec 17143 20 17144
spec 17132 161 17145
= 161 161
spec 17124 8 1242
refl 161
law 17149
mp 17147 17148 17150
intro 17151
mp 17126 17146 17152
= 319 420
spec 17120 0 1242
= 470 0
= 0 17118
refl 420
law 17158
subst 17157 420 421 1242 17159
+ 1 470
= 0 17161
= 17161 0
+ 1 12142
spec 6 12142 1242
= 17161 5
refl 421
law 17167
subst 17166 319 12142 14459 17168
subst 17163 17164 12142 17165 17169
subst 17162 421 12142 17170 17168
subst 17156 12142 421 17171 14459
subst 17156 421 420 17160 17172
mp 17154 17155 17173
intro 17174
mp 17122 17153 17175
mp 497 1242 17176
intro 17177
gen 17178
mp 424 1242 17179
intro 17180
dne 17181
mp 401 1242 17182
intro 17183
gen 17184
mp 427 1242 17185
intro 17186
dne 17187
intro 17188
gen 17189
gen 17190
mp 435 17117 17191
intro 17192
= 319 6241
imp 17194 92
all 17195
imp 17196 92
= 472 21
imp 17198 92
all 17199
imp 17200 92
imp 17201 13590
imp 14524 17202
= 439 21
imp 17204 92
all 17205
imp 17206 92
imp 17207 13871
imp 14194 17208
all 17209
spec 413 20 1242
spec 17210 0 17211
spec 17203 8 17212
mp 409 17213 1242
spec 12284 0 12285
subst 13590 11 16 17215 1242
mp 17197 17214 17216
intro 17217
intro 17218
gen 17219
gen 17220
gen 17221
mp 419 17193 17222
intro 17223
= 472 919
imp 17225 92
all 17226
+ 938 0
= 17228 140
imp 17229 92
all 17230
imp 17231 92
spec 105 140 1242
subst 13578 1 20 15950 17233
intro 17234
= 126 1
imp 17236 92
all 17237
imp 17238 92
spec 247 20 1242
+ 6281 0
= 17241 4430
imp 17242 92
all 17243
imp 17244 92
+ 5905 0
= 17246 4327
imp 17247 92
all 17248
imp 17249 92
= 141 1
imp 17251 92
all 17252
imp 17253 92
imp 17250 17254
+ 11597 0
= 17256 21
imp 17257 92
all 17258
imp 17259 92
imp 17260 13713
all 17261
spec 179 20 1242
spec 17262 1 17263
spec 17255 125 17264
= 17228 4430
imp 17266 92
all 17267
imp 17268 92
= 17241 938
imp 17270 92
all 17271
imp 17272 92
+ 140 436
+ 17274 0
= 17275 13134
imp 17276 92
all 17277
imp 17278 92
+ 13134 0
= 17280 8
imp 17281 92
all 17282
imp 17283 92
= 17275 8
imp 17285 92
all 17286
imp 17287 92
imp 17284 17288
imp 17279 17289
+ 13181 0
= 17291 20
imp 17292 92
all 17293
imp 17294 92
= 17291 8
imp 17296 92
all 17297
imp 17298 92
imp 121 17299
imp 17295 17300
all 17301
spec 138 6261 1242
spec 17302 919 17303
spec 17290 2843 17304
= 6261 919
= 6281 0
imp 17307 17288
spec 123 6261 1242
spec 17308 919 17309
= 0 938
spec 13050 20 13051
subst 17311 919 6261 17312 13349
mp 17306 17310 17313
mp 17273 17305 17314
= 141 4430
imp 17316 92
all 17317
imp 17318 92
= 17280 436
imp 17320 92
all 17321
imp 17322 92
imp 5791 17284
imp 17323 17324
+ 936 0
= 17326 20
imp 17327 92
all 17328
imp 17329 92
= 17326 8
imp 17331 92
all 17332
imp 17333 92
imp 121 17334
imp 17330 17335
all 17336
spec 138 919 1242
spec 17337 125 17338
spec 17325 2843 17339
mp 17232 17340 1242
= 125 2843
spec 5940 2843 5941
= 0 4430
refl 2843
law 17345
subst 17344 2843 125 4365 17346
mp 17342 17343 17347
mp 17319 17341 17348
mp 17269 17315 17349
mp 17245 17265 17350
mp 17239 17240 17351
mp 312 17235 17352
intro 17353
= 15146 140
imp 17355 92
all 17356
imp 17357 92
= 17228 437
imp 17359 92
all 17360
imp 17361 92
= 17280 1080
imp 17363 92
all 17364
imp 17365 92
= 1081 8
imp 17367 92
all 17368
imp 17369 92
imp 17370 17284
imp 17366 17371
spec 17337 472 17338
spec 17372 125 17373
= 919 472
imp 13342 17284
spec 123 919 1242
spec 17376 472 17377
= 0 437
refl 472
law 17380
subst 17379 472 919 1242 17381
mp 17375 17378 17382
mp 17362 17374 17383
= 12501 140
imp 17385 92
all 17386
imp 17387 92
= 15146 1370
imp 17389 92
all 17390
imp 17391 92
= 1081 2029
imp 17393 92
all 17394
imp 17395 92
+ 2029 0
= 17397 8
imp 17398 92
all 17399
imp 17400 92
imp 17401 17370
imp 17396 17402
= 2395 20
imp 17404 92
all 17405
imp 17406 92
= 2395 8
imp 17408 92
all 17409
imp 17410 92
imp 121 17411
imp 17407 17412
all 17413
spec 138 472 1242
spec 17414 470 17415
spec 17403 125 17416
= 3026 436
imp 17418 92
all 17419
imp 17420 92
= 1081 1423
imp 17422 92
all 17423
imp 17424 92
imp 121 17425
imp 5977 17426
= 5982 1075
imp 17428 92
all 17429
imp 17430 92
= 2929 1529
imp 17432 92
all 17433
imp 17434 92
imp 121 17435
imp 17431 17436
all 17437
= 17036 125
imp 17439 92
all 17440
imp 17441 92
= 2429 161
imp 17443 92
all 17444
imp 17445 92
imp 121 17446
imp 17442 17447
all 17448
all 17449
spec 170 140 1242
spec 17450 140 17451
spec 17438 0 17452
spec 17427 8 17453
spec 110 140 1242
mp 17421 17454 17455
mp 217 17456 15831
mp 17392 17417 17457
= 470 125
= 1370 0
imp 17460 17401
spec 123 470 1242
spec 17461 125 17462
mp 17459 17463 1242
mp 17388 17458 17464
mp 17358 17384 17465
mp 17232 17354 17466
mp 14528 1242 17467
intro 17468
= 940 140
imp 17470 92
all 17471
imp 17472 92
spec 17471 0 1242
= 14875 938
= 6132 13049
= 1423 140
imp 17476 17477
+ 0 2928
= 17479 16
= 2928 8
imp 17480 17481
all 17482
spec 49 439 1242
spec 17483 125 17484
spec 17478 140 17485
= 16064 0
+ 1370 439
+ 2029 1423
= 17489 0
* 436 28
* 728 148
= 17492 0
= 17492 940
refl 17491
law 17495
subst 17494 28 8 1242 17496
subst 17493 437 938 1242 17497
= 0 17492
* 728 126
+ 2029 940
= 17500 17501
spec 6098 20 6099
spec 17502 0 17503
subst 17499 17491 17488 17504 17496
subst 17490 17491 938 17498 17505
= 16064 6132
= 0 2029
refl 1370
law 17509
subst 17508 1370 140 1242 17510
refl 14875
law 17512
subst 17507 140 1370 17511 17513
subst 17487 17488 938 17506 17514
mp 17475 17486 17515
mp 14525 17474 17516
intro 17517
mp 17473 1242 17518
intro 17519
gen 17520
mp 120 1242 17521
intro 17522
dne 17523
mp 14528 1242 17524
intro 17525
mp 213 17469 17526
intro 17527
dne 17528
mp 14528 1242 17529
intro 17530
gen 17531
mp 17227 1242 17532
intro 17533
dne 17534
mp 14524 1242 17535
intro 17536
gen 17537
mp 400 1242 17538
intro 17539
dne 17540
intro 17541
intro 17542
gen 17543
gen 17544
gen 17545
mp 414 17224 17546
intro 17547
mp 381 1242 1242
intro 17549
intro 17550
mp 383 1242 17551
intro 17552
dne 17553
mp 252 1242 1242
intro 17555
intro 17556
mp 380 17554 17557
intro 17558
dne 17559
mp 252 1242 17560
mp 383 1242 16115
intro 17562
dne 17563
mp 371 1242 17564
mp 880 1242 1242
intro 17566
intro 17567
mp 882 13447 17568
intro 17569
dne 17570
spec 879 0 17571
mp 375 17572 1242
mp 371 17573 1242
intro 17574
intro 17575
gen 17576
mp 387 17565 17577
intro 17578
mp 390 17561 17579
intro 17580
intro 17581
gen 17582
gen 17583
gen 17584
mp 397 17548 17585
intro 17586
+ 12287 0
= 17588 11671
imp 17589 92
all 17590
imp 17591 92
= 17246 21
imp 17593 92
all 17594
imp 17595 92
imp 17596 13792
all 17597
spec 179 8 1242
spec 17598 0 17599
spec 177 54 17600
= 182 11671
imp 17602 92
all 17603
imp 17604 92
= 17588 181
imp 17606 92
all 17607
imp 17608 92
+ 13048 0
= 17610 275
imp 17611 92
all 17612
imp 17613 92
= 17610 8
imp 17615 92
all 17616
imp 17617 92
imp 7008 17618
imp 17614 17619
+ 13053 0
= 17621 20
imp 17622 92
all 17623
imp 17624 92
= 17621 8
imp 17626 92
all 17627
imp 17628 92
imp 121 17629
imp 17625 17630
all 17631
spec 138 11671 1242
spec 17632 9 17633
spec 17620 11668 17634
= 11671 9
imp 12289 17618
spec 123 11671 1242
spec 17637 9 17638
= 0 181
refl 9
law 17641
subst 17640 9 2500 12300 17642
subst 12289 2500 9 17643 12286
mp 17636 17639 17644
mp 17609 17635 17645
= 10 11671
imp 17647 92
all 17648
imp 17649 92
imp 199 7008
imp 15290 17651
= 571 20
imp 17653 92
all 17654
imp 17655 92
imp 121 15242
imp 17656 17657
all 17658
spec 138 9 1242
spec 17659 206 17660
spec 17652 11668 17661
mp 186 17662 1242
= 206 11668
imp 4025 199
spec 123 206 1242
spec 17665 11668 17666
subst 11672 11668 263 11670 11682
subst 4025 263 11668 17668 11684
mp 17664 17667 17669
mp 17650 17663 17670
mp 17605 17646 17671
mp 17592 17601 17672
intro 17673
gen 17674
gen 17675
mp 367 17587 17676
intro 17677
imp 12452 92
imp 12497 92
all 17680
imp 17681 92
spec 17680 0 1242
imp 544 12497
imp 611 12526
all 17685
imp 15080 12552
all 17687
all 17688
spec 335 125 1242
spec 17689 20 17690
spec 17686 8 17691
spec 17684 0 17692
mp 302 17693 1242
mp 331 17683 17694
intro 17695
mp 17682 1242 17696
intro 17697
gen 17698
mp 304 1242 17699
intro 17700
dne 17701
mp 17679 1242 17702
intro 17703
gen 17704
mp 307 15857 17705
intro 17706
dne 17707
mp 362 1242 17708
intro 17709
= 8 8
imp 204 17711
+ 62 20
= 17713 20
imp 17714 92
all 17715
imp 17716 92
imp 17717 92
imp 199 17718
imp 17719 92
imp 267 17720
imp 17721 92
imp 17712 17722
imp 17723 92
spec 360 8 1242
intro 13639
mp 17712 1242 17726
mp 17721 17727 15920
intro 17728
mp 17724 17725 17729
intro 17730
mp 362 1242 17731
intro 17732
mp 205 17710 17733
intro 17734
dne 17735
gen 17736
gen 17737
mp 364 17678 17738
intro 17739
mp 314 1242 15954
mp 297 1242 12325
spec 322 8 1242
mp 299 17743 12317
intro 17744
mp 324 17742 17745
intro 17746
intro 17747
mp 328 17741 17748
intro 17749
intro 17750
gen 17751
gen 17752
gen 17753
gen 17754
mp 336 17740 17755
intro 17756
spec 268 0 1242
mp 267 17758 1242
imp 979 92
all 17760
imp 17761 92
imp 11753 92
all 17763
imp 17764 92
subst 338 8 206 1242 13639
= 10 181
imp 17767 92
all 17768
imp 17769 92
+ 15306 8
= 17771 140
imp 17772 92
all 17773
imp 17774 92
imp 17775 92
imp 17770 17776
imp 17777 92
imp 17778 92
all 17779
spec 292 0 1242
spec 291 20 17781
+ 12843 0
= 17783 436
imp 17784 92
imp 14666 17785
imp 17786 92
imp 17787 92
all 17788
imp 17789 92
imp 17790 92
all 17791
imp 17792 92
= 10 572
imp 17794 92
all 17795
imp 17796 92
+ 577 0
= 17798 728
imp 17799 92
imp 17797 17800
imp 17801 92
imp 17802 92
all 17803
imp 17804 92
imp 17805 92
all 17806
imp 17807 92
spec 17806 0 1242
= 182 275
imp 17810 92
all 17811
imp 17812 92
imp 17813 17773
imp 17814 92
spec 17788 8 1242
mp 17813 1242 1242
mp 17772 17817 1242
intro 17818
mp 17815 17816 17819
intro 17820
mp 17790 17809 17821
intro 17822
mp 17808 1242 17823
intro 17824
gen 17825
mp 17774 1242 17826
intro 17827
dne 17828
intro 17829
mp 17775 1242 1242
intro 17831
intro 17832
mp 17777 1242 17833
intro 17834
dne 17835
mp 17775 17830 17836
intro 17837
mp 17770 1242 1242
intro 17839
intro 17840
mp 17777 1242 17841
intro 17842
dne 17843
mp 17770 17838 17844
intro 17845
mp 17778 17846 1242
mp 17793 1242 17847
intro 17848
gen 17849
mp 17780 17782 17850
intro 17851
dne 17852
subst 17765 206 8 17766 17853
mp 17762 1242 17854
intro 17855
gen 17856
mp 209 17759 17857
intro 17858
dne 17859
intro 17860
gen 17861
gen 17862
mp 311 17757 17863
intro 17864
= 281 181
imp 17866 92
all 17867
imp 17868 92
imp 17869 92
imp 279 17870
imp 17871 92
imp 17872 92
all 17873
imp 17874 92
imp 291 17875
all 17876
= 17771 1
imp 17878 92
all 17879
imp 17880 92
imp 17881 92
imp 17770 17882
imp 17883 92
imp 17884 92
all 17885
imp 17886 92
ind 291
+ 61 1
= 17889 1
imp 17890 92
all 17891
imp 17892 92
imp 17893 92
imp 273 17894
imp 17895 92
spec 17885 1 1242
spec 273 0 1242
mp 273 1242 17898
* 206 1
+ 17900 1
= 17901 1
spec 17891 1 1242
* 9 1
+ 17904 1
= 17905 0
mul0 206
law 17907
add0 17900
law 17909
subst 17906 17900 1 17908 17910
mp 17902 17903 17911
intro 17912
mp 17893 17899 17913
intro 17914
mp 17896 17897 17915
intro 17916
mp 17887 17888 17917
+ 580 8
= 17919 275
imp 17920 92
all 17921
imp 17922 92
imp 17923 92
imp 14666 17924
imp 17925 92
imp 17926 92
all 17927
imp 17928 92
mp 285 1242 1242
intro 17930
intro 17931
mp 287 1242 17932
intro 17933
dne 17934
* 572 0
+ 17936 8
= 17937 570
imp 17938 92
all 17939
imp 17940 92
imp 17941 92
imp 17797 17942
imp 17943 92
imp 17944 92
all 17945
imp 17946 92
= 9 275
imp 17948 92
s 181
+ 17950 0
= 17951 570
imp 17952 92
all 17953
imp 17954 92
+ 580 181
= 17956 275
imp 17957 92
all 17958
imp 17959 92
imp 17960 92
imp 17955 17961
imp 17962 92
spec 17945 9 1242
= 182 570
imp 17965 92
all 17966
imp 17967 92
imp 7366 92
s 275
+ 17970 0
= 17971 8
imp 17972 92
all 17973
imp 17974 92
imp 17969 17975
imp 7008 17976
spec 223 9 1242
spec 17977 275 17978
mp 17968 17979 1242
mp 17949 17980 1242
mp 17955 1242 17981
+ 280 9
= 17983 181
spec 17958 0 1242
+ 577 181
= 17986 0
s 281
+ 577 20
s 17989
= 17990 206
refl 17988
law 17992
subst 17991 281 20 1242 17993
addS 280 8
law 17995
subst 17987 17988 181 17994 17996
mp 17984 17985 17997
intro 17998
mp 17960 17982 17999
intro 18000
mp 17963 17964 18001
intro 18002
mp 17947 1242 18003
intro 18004
+ 580 1
= 18006 275
imp 18007 92
all 18008
imp 18009 92
imp 18010 92
imp 15238 18011
imp 18012 92
spec 17945 1 1242
spec 273 125 1242
mp 15238 1242 18015
* 275 206
+ 18017 1
= 18018 181
spec 18008 206 1242
+ 15721 1
= 18021 0
+ 280 275
= 15566 0
+ 67 0
+ 67 181
= 18025 18026
= 0 570
subst 17640 9 275 1242 17642
subst 18028 275 9 18029 12166
+ 61 9
refl 18031
law 18032
subst 18027 9 275 18030 18033
subst 18024 17983 181 17997 18034
mulS 275 0
law 18036
add0 18017
law 18038
subst 18022 18017 18023 18037 18039
subst 18022 18023 181 18035 18040
mp 18019 18020 18041
intro 18042
mp 18010 18016 18043
intro 18044
mp 18013 18014 18045
intro 18046
mp 17947 1242 18047
intro 18048
mp 17949 18005 18049
intro 18050
dne 18051
mp 17947 1242 18052
intro 18053
gen 18054
mp 284 17935 18055
intro 18056
dne 18057
intro 18058
mp 279 1242 1242
intro 18060
intro 18061
mp 287 1242 18062
intro 18063
dne 18064
mp 279 18059 18065
mp 17929 1242 18066
intro 18067
gen 18068
mp 290 1242 18069
intro 18070
dne 18071
intro 18072
gen 18073
mp 17877 17918 18074
gen 18075
mp 293 17865 18076
intro 18077
gen 15944
mp 274 18078 18079
intro 18080
spec 211 0 1242
mp 205 18082 15918
intro 18083
gen 18084
mp 269 18081 18085
intro 18086
mp 105 1242 14320
spec 95 0 1242
mp 95 1242 18089
intro 1242
intro 18091
gen 18092
mp 255 18090 18093
intro 18094
mp 258 18088 18095
intro 18096
gen 18097
mp 262 18087 18098
intro 18099
spec 227 0 1242
spec 226 1 18101
mp 246 18102 1242
mp 115 18103 13728
intro 18104
gen 18105
mp 248 18100 18106
intro 18107
imp 130 92
= 234 233
= 233 14347
imp 18111 14711
imp 9251 18112
= 14347 234
imp 18114 612
imp 13792 18115
all 18116
spec 239 8 1242
spec 18117 20 18118
spec 18113 0 18119
imp 5893 92
imp 18121 6910
spec 219 20 1242
spec 18122 8 18123
mp 18109 18124 1242
mp 690 18120 18125
= 0 11740
refl 233
law 18128
subst 18127 233 234 1242 18129
mp 18110 18126 18130
subst 338 8 20 18131 13639
mp 40 1242 18132
intro 18133
= 14347 233
imp 18135 12631
imp 145 18136
* 140 206
= 18138 234
imp 18139 5662
imp 13713 18140
all 18141
spec 239 20 1242
spec 18142 8 18143
spec 18137 0 18144
mp 130 18145 1242
mp 235 18146 1242
mp 40 1242 18147
intro 18148
mp 18109 18134 18149
intro 18150
dne 18151
intro 18152
gen 18153
gen 18154
gen 18155
mp 243 18108 18156
intro 18157
= 11727 1
= 140 141
= 0 4448
refl 2529
law 18162
subst 18161 2529 125 4379 18163
subst 18160 1 0 13659 18164
subst 3630 126 20 1242 18165
intro 18166
= 18025 1
= 12150 1
imp 18169 204
spec 231 67 1242
spec 18170 0 18171
+ 887 8
= 18173 0
* 8 181
= 0 18175
mulS 0 8
law 18177
refl 11727
law 18179
subst 18176 11727 18025 18178 18180
subst 18174 11727 1 1242 18181
mp 18168 18172 18182
mp 204 18167 18183
intro 18184
+ 11740 11727
+ 11740 1
= 18186 18187
+ 0 18175
= 18189 2
= 18175 1
imp 18190 18191
* 20 275
+ 0 18193
= 18194 16
= 18193 8
imp 18195 18196
all 18197
spec 49 11727 1242
spec 18198 1 18199
spec 18192 11740 18200
* 140 181
+ 18202 18175
= 18203 0
* 126 9
* 5905 181
= 18206 0
+ 18202 1
= 0 18208
add0 11740
law 18210
refl 18187
law 18212
subst 18209 18187 11740 18211 18213
= 0 18202
refl 11740
law 18216
subst 18215 11740 1008 1242 18217
subst 12249 11740 18187 18214 18218
* 0 181
= 18206 18220
refl 18205
law 18222
subst 18221 126 20 1242 18223
subst 18207 1008 18187 18219 18224
+ 894 125
+ 67 18226
+ 0 18227
= 0 18206
* 7073 2500
* 7026 2513
= 18231 0
+ 0 67
+ 18233 18226
+ 8 887
+ 18235 0
+ 8 12150
= 18236 18237
spec 26 0 1242
spec 25 67 18239
spec 18238 18226 18240
* 0 2500
* 125 2500
+ 18242 18243
* 8 2513
* 140 2513
+ 18245 18246
= 18247 0
+ 18233 18243
+ 18235 18246
= 18250 18236
= 18246 0
+ 125 894
spec 13050 894 13051
+ 11863 161
+ 11824 159
= 18256 0
+ 125 161
+ 140 159
= 18259 141
refl 18258
law 18261
subst 18260 161 894 6111 18262
= 18256 13030
refl 18255
law 18265
subst 18264 11863 125 11865 18266
subst 18257 18258 18253 18263 18267
* 140 263
+ 11824 472
= 18269 18270
* 436 11
+ 437 439
= 18272 18273
all 18274
spec 77 125 1242
spec 18275 54 18276
spec 18271 8 18277
subst 18252 18255 18253 18268 18278
subst 18252 18253 18226 18254 18279
refl 18249
law 18281
subst 18251 18243 18226 18280 18282
+ 0 18246
= 18247 18284
= 18245 0
+ 55 67
+ 2209 887
= 18288 12139
spec 56 0 1242
refl 18287
law 18291
subst 18289 55 0 18290 18292
* 8 263
+ 2209 62
= 18294 18295
spec 77 0 1242
spec 76 54 18297
spec 18296 8 18298
subst 18286 18287 18233 18293 18299
refl 18244
law 18301
subst 18285 18242 18233 18300 18302
subst 18248 18249 18234 18283 18303
* 7026 0
+ 62 472
= 18305 18306
spec 83 0 1242
spec 82 125 18308
spec 18307 2500 18309
subst 18232 18244 18234 18304 18310
subst 18232 18234 18228 18241 18311
* 7073 9
* 7026 181
= 18314 18305
refl 18313
law 18316
subst 18315 9 2500 12300 18317
spec 13050 0 13051
subst 18221 126 7073 18319 18223
subst 18207 18313 18230 18318 18320
subst 18207 18230 18228 18312 18321
subst 18229 18205 18228 18322 18223
+ 18226 18233
+ 747 140
+ 18325 18235
= 18326 0
+ 67 125
+ 0 18328
+ 894 18329
+ 887 140
+ 8 18331
+ 747 18332
= 18333 0
+ 894 18328
+ 0 18335
+ 747 18331
+ 8 18337
= 18338 11
+ 747 12150
+ 887 6105
= 18340 18341
+ 1349 11
+ 1349 0
+ 8 18344
= 18343 18345
all 18346
spec 37 894 1242
spec 18347 67 18348
spec 18342 125 18349
refl 18336
law 18351
subst 18339 18335 18227 18350 18352
+ 747 11
+ 8 6105
= 18354 18355
spec 18347 0 18348
spec 18356 18328 18357
subst 18334 18336 18228 18353 18358
+ 125 18233
+ 894 18360
+ 140 18235
+ 747 18362
= 18363 6105
= 18362 0
+ 125 67
+ 0 18366
+ 140 887
+ 8 18368
= 18369 11
spec 13050 67 13051
refl 18367
law 18372
subst 18370 18366 18328 18371 18373
+ 140 11
+ 8 141
= 18375 18376
+ 436 11
+ 8 3026
= 18378 18379
all 18380
spec 37 125 1242
spec 18381 0 18382
spec 18377 67 18383
subst 18365 18367 18329 18374 18384
refl 18361
law 18386
subst 18364 18360 18329 18385 18387
+ 18325 0
+ 747 141
= 18389 18390
+ 1349 8
+ 18392 0
= 18393 18343
all 18394
spec 26 894 1242
spec 18395 125 18396
spec 18391 18233 18397
subst 18327 18361 18330 18388 18398
subst 18327 18330 18228 18359 18399
+ 18226 11727
+ 18325 18175
= 18402 18389
= 18175 0
= 18175 62
subst 18405 9 2500 12300 18180
subst 18404 18242 18233 18300 18406
refl 18401
law 18408
subst 18403 11727 18233 18407 18409
= 18203 18189
= 18202 0
= 18202 472
subst 18413 9 2500 12300 18217
subst 18412 18243 18226 18280 18414
refl 18186
law 18416
subst 18411 11740 18226 18415 18417
subst 18204 18401 18324 18410 18418
subst 18204 18324 18228 18400 18419
subst 18204 18228 18205 18323 18420
subst 18204 18205 18187 18225 18421
mp 18188 18201 18422
mp 18159 18185 18423
mp 12631 1242 18424
intro 18425
gen 18426
mp 129 1242 18427
intro 18428
dne 18429
intro 18430
intro 18431
gen 18432
gen 18433
gen 18434
mp 240 18158 18435
intro 18436
+ 8 206
= 18438 1
= 206 1
imp 18439 18440
imp 230 18441
all 18442
= 2 1
imp 18444 2705
ind 230
mp 18445 18446 15913
= 12 1
nz 11
law 18449
s 21
= 18451 0
+ 20 9
= 0 18453
addS 8 0
law 18455
refl 18438
law 18457
subst 18454 18438 12 18456 18458
subst 18452 18438 1 1242 18459
mp 18448 18450 18460
intro 18461
dne 18462
intro 18463
intro 18464
gen 18465
mp 18443 18447 18466
gen 18467
mp 232 18437 18468
intro 18469
= 182 20
imp 18471 92
all 18472
imp 18473 92
spec 194 8 1242
spec 17659 0 17660
spec 14680 8 18476
imp 614 7008
imp 134 18478
spec 223 8 1242
spec 18479 0 18480
mp 121 18481 1242
mp 200 18482 1242
mp 199 18477 18483
mp 217 18484 1242
mp 18474 18475 18485
intro 18486
dne 18487
intro 18488
intro 18489
gen 18490
gen 18491
mp 228 18470 18492
intro 18493
mp 205 18082 1242
spec 955 0 1242
+ 570 8
= 18497 0
= 0 146
refl 148
law 18500
subst 18499 148 20 1242 18501
subst 313 20 148 18502 15949
= 18497 141
+ 54 7073
+ 125 206
+ 140 9
= 0 18507
= 18507 0
+ 125 263
+ 140 2500
= 18511 0
+ 54 126
+ 54 5905
= 18514 263
refl 18513
law 18516
subst 18515 126 7073 18319 18517
+ 140 263
+ 54 141
= 18519 18520
spec 18381 54 18382
spec 18521 0 18522
subst 18512 18513 18505 18518 18523
= 18507 141
refl 18506
law 18526
subst 18525 206 263 11684 18527
subst 18509 18510 18505 18524 18528
subst 18508 18506 18505 18529 18527
+ 6837 8
= 18531 0
= 6838 18520
+ 54 11
= 2501 18534
all 18535
spec 26 54 1242
spec 18536 125 18537
spec 18533 0 18538
subst 18532 18513 18505 18518 18539
= 18497 16
refl 592
law 18542
subst 18541 275 2577 13067 18543
subst 18498 6823 18505 18540 18544
subst 18498 18505 18506 18530 18545
subst 18504 206 8 17766 18546
subst 18498 148 20 18503 18547
mp 14675 18496 18548
intro 18549
mp 957 1242 18550
intro 18551
gen 18552
mp 209 18495 18553
intro 18554
dne 18555
mp 14678 1242 18556
intro 18557
= 125 126
= 0 2529
refl 2510
law 18561
subst 18560 2510 20 4285 18562
subst 18559 1 0 13659 18563
subst 3835 28 8 1242 18564
mp 40 1242 18565
intro 18566
dne 18567
mp 14678 1242 18568
intro 18569
mp 205 18558 18570
intro 18571
dne 18572
mp 14678 1242 18573
intro 18574
gen 18575
mp 120 1242 18576
intro 18577
dne 18578
intro 18579
intro 18580
gen 18581
gen 18582
mp 224 18494 18583
intro 18584
= 11 181
imp 18586 92
all 18587
imp 18588 92
imp 1018 18589
all 18590
imp 219 18591
all 18592
imp 115 92
imp 18594 246
all 18595
ind 219
mp 115 1242 13728
intro 18598
dne 18599
intro 18600
gen 18601
mp 18596 18597 18602
= 11 570
imp 18604 92
all 18605
imp 18606 92
spec 188 0 1242
spec 187 20 18608
spec 18122 0 1242
imp 5893 15266
spec 188 20 1242
spec 18611 0 18612
mp 134 18613 1242
subst 15242 206 8 17766 18614
mp 14678 1242 18615
intro 18616
mp 6237 18610 18617
mp 7013 18609 18618
subst 18607 206 8 17766 18619
mp 14590 1242 18620
intro 18621
gen 18622
mp 209 18495 18623
intro 18624
dne 18625
mp 18589 1242 18626
intro 18627
= 11 275
imp 18629 92
all 18630
imp 18631 92
spec 115 9 1242
subst 18632 1 0 13659 18633
mp 18589 1242 18634
intro 18635
mp 205 18628 18636
intro 18637
dne 18638
intro 18639
gen 18640
intro 18641
gen 18642
mp 18593 18603 18643
mp 220 18585 18644
intro 18645
imp 18440 92
= 9 206
imp 18648 92
all 18649
imp 18650 92
imp 18647 18651
imp 211 18652
all 18653
imp 2705 92
= 1 206
imp 18656 92
all 18657
imp 18658 92
imp 18655 18659
ind 211
mp 2705 1242 2711
intro 18662
dne 18663
intro 18664
mp 18660 18661 18665
= 206 206
spec 18649 0 1242
mp 18667 18668 11686
intro 18669
intro 18670
intro 18671
gen 18672
mp 18654 18666 18673
mp 212 18646 18674
intro 18675
mp 199 18477 1242
subst 338 8 0 1242 13639
mp 6228 6859 18678
mp 217 18677 18679
mp 18474 18475 18680
intro 18681
intro 18682
gen 18683
gen 18684
mp 203 18676 18685
intro 18686
nz 0
law 18688
= 18438 2492
+ 0 9
= 18691 2
= 9 1
imp 18692 18693
+ 0 181
= 18695 16
imp 18696 4009
all 18697
spec 49 206 1242
spec 18698 1 18699
spec 18694 8 18700
= 18453 0
+ 181 8
= 18703 0
= 0 2510
refl 2492
law 18706
subst 18705 2492 8 4334 18707
subst 18704 8 2492 18708 1242
+ 54 16
= 0 18703
+ 2513 8
= 18712 0
+ 54 21
= 18714 263
refl 18534
law 18716
subst 18715 11 16 17215 18717
+ 54 28
= 2518 18719
spec 18536 8 18537
spec 18720 0 18721
subst 18713 18534 18710 18718 18722
= 18703 16
refl 10
law 18725
subst 18724 9 2500 12300 18726
subst 18704 2501 18710 18723 18727
subst 18711 10 18710 18728 18726
+ 8 263
+ 20 2500
= 18731 0
+ 20 263
= 18733 18719
+ 125 11
+ 8 126
= 18735 18736
all 18737
spec 37 8 1242
spec 18738 54 18739
spec 18734 0 18740
subst 18732 18534 18710 18718 18741
= 18453 28
subst 18743 206 263 11684 18458
subst 18702 18730 18710 18742 18744
subst 18702 18710 10 18729 18745
subst 18702 10 2492 18709 18746
mp 18690 18701 18747
mp 18440 18689 18748
mp 92 1242 18749
intro 18750
gen 18751
mp 192 1242 18752
intro 18753
dne 18754
intro 18755
gen 18756
mp 195 18687 18757
intro 18758
spec 15288 0 1242
= 12379 206
= 0 148
refl 28
law 18763
subst 18762 28 8 1242 18764
subst 338 8 28 18765 13639
= 12379 0
+ 54 45
s 28
= 0 12380
= 12380 0
+ 45 54
+ 16756 54
= 18773 0
+ 0 2513
= 18730 18534
spec 37 0 1242
spec 36 54 18777
spec 18776 20 18778
+ 0 12287
+ 8 13048
= 18781 11
spec 12254 54 12255
refl 18780
law 18784
subst 18782 12287 2513 18783 18785
+ 16756 0
= 18787 18736
spec 25 20 18239
spec 18788 54 18789
subst 18774 18780 18775 18786 18790
subst 18774 18775 18768 18779 18791
s 45
= 0 18773
+ 45 1
s 18795
+ 16756 1
s 18797
= 18798 206
add0 45
law 18800
refl 18796
law 18802
subst 18799 18795 45 18801 18803
addS 45 1
law 18805
subst 18774 18796 18793 18804 18806
refl 18772
law 18808
subst 18794 18772 18793 18807 18809
= 12380 206
refl 18769
law 18812
subst 18811 28 45 16791 18813
subst 18771 18793 18772 18810 18814
subst 18771 18772 18768 18792 18815
subst 18770 18769 18768 18816 18813
+ 2577 8
= 18818 0
+ 54 148
= 18820 263
refl 18719
law 18822
subst 18821 28 45 16791 18823
= 6823 18513
spec 18536 20 18537
spec 18825 0 18826
subst 18819 18719 18768 18824 18827
= 12379 16
= 0 13048
= 13048 0
= 2530 206
refl 2511
law 18833
subst 18832 2510 20 4285 18834
addS 20 1
law 18836
subst 18831 2511 181 18835 18837
refl 12287
law 18839
subst 18830 12287 181 18838 18840
subst 7372 12287 2513 18783 18841
refl 182
law 18843
subst 18829 181 2513 18842 18844
subst 18767 2518 18768 18828 18845
subst 18767 18768 18769 18817 18846
subst 18761 28 8 18766 18847
mp 183 18760 18848
intro 18849
mp 15290 1242 18850
intro 18851
gen 18852
mp 120 1242 18853
intro 18854
dne 18855
intro 18856
gen 18857
gen 18858
mp 189 18759 18859
intro 18860
spec 143 0 1242
+ 126 8
= 18863 21
= 17246 126
= 5905 125
imp 18865 18866
+ 11447 0
= 18868 11
= 11447 8
imp 18869 18870
all 18871
spec 43 126 1242
spec 18872 20 18873
spec 18867 8 18874
+ 5905 20
= 18876 0
+ 0 16756
+ 146 8
= 0 18879
= 18879 0
+ 9315 8
= 18882 0
+ 8 7073
spec 18738 0 18739
spec 35 125 18885
+ 20 5905
= 18887 28
refl 18736
law 18889
subst 18888 126 7073 18319 18890
+ 9315 0
+ 20 141
= 18892 18893
= 172 18735
all 18895
spec 26 8 1242
spec 18896 125 18897
spec 18894 0 18898
subst 18883 18736 18884 18891 18899
subst 18883 18884 18878 18886 18900
= 18879 16
refl 172
law 18903
subst 18902 148 16756 17071 18904
subst 18881 18787 18878 18901 18905
subst 18880 172 18878 18906 18904
+ 7073 8
+ 7026 20
= 18909 0
+ 0 148
+ 8 146
= 18912 11
refl 18911
law 18914
subst 18913 148 16756 17071 18915
= 9194 18376
spec 25 125 18239
spec 18917 8 18918
subst 18910 18911 18878 18916 18919
= 18876 45
refl 18863
law 18922
subst 18921 126 7073 18319 18923
subst 18877 18908 18878 18920 18924
subst 18877 18878 172 18907 18925
subst 18877 172 21 1242 18926
mp 18864 18875 18927
mp 127 18862 18928
intro 18929
mp 145 1242 18930
intro 18931
gen 18932
mp 175 1242 18933
intro 18934
dne 18935
intro 18936
gen 18937
gen 18938
gen 18939
mp 180 18861 18940
intro 18941
= 12643 159
imp 18943 92
all 18944
imp 18945 92
= 12972 1178
imp 18947 92
all 18948
imp 18949 92
+ 894 472
+ 1178 18951
= 18952 159
spec 18948 18951 1242
+ 747 67
+ 1354 18955
= 18956 12142
+ 728 20
= 0 18958
refl 11597
law 18960
subst 18959 11597 140 1242 18961
subst 12513 140 11597 18962 15409
* 18958 8
+ 747 18964
+ 1354 18965
* 18958 0
= 18966 18967
= 0 5905
refl 126
law 18970
subst 18969 126 20 1242 18971
subst 313 20 126 18972 15949
= 18966 0
+ 894 1349
+ 1372 18975
+ 67 18976
* 11597 126
* 18958 5905
= 0 18979
= 18979 0
+ 8 436
* 18982 7073
+ 20 728
* 18984 7026
= 18985 0
+ 67 894
+ 1372 1349
+ 18987 18988
+ 887 747
+ 1630 1352
+ 18990 18991
= 18992 0
+ 894 18988
+ 67 18994
+ 747 18991
+ 887 18996
= 18997 12150
+ 747 6052
+ 1630 6105
= 18999 19000
spec 18347 1372 18348
spec 19001 1349 19002
refl 18995
law 19004
subst 18998 18994 18976 19003 19005
+ 18990 0
= 19007 18341
+ 752 8
+ 19009 0
+ 752 11
= 19010 19011
all 19012
spec 26 67 1242
spec 19013 894 19014
spec 19008 18988 19015
subst 18993 18995 18977 19006 19016
* 8 7073
* 436 7073
+ 19018 19019
* 20 7026
* 728 7026
+ 19021 19022
= 19023 0
+ 18987 19019
+ 18990 19022
= 19026 19007
= 19022 0
+ 439 1178
+ 1423 1354
= 19030 0
+ 1372 1178
+ 1630 1354
= 19033 6052
refl 19032
law 19035
subst 19034 1178 1349 1359 19036
+ 0 1354
= 19030 19038
refl 19029
law 19040
subst 19039 439 1372 1633 19041
subst 19031 19032 18988 19037 19042
spec 6094 125 6100
subst 19028 19029 18988 19043 19044
refl 19025
law 19046
subst 19027 19019 18988 19045 19047
+ 0 19022
= 19023 19049
= 19021 0
+ 62 894
+ 72 747
= 19053 6106
refl 19052
law 19055
subst 19054 62 67 1746 19056
* 125 11
+ 161 319
= 19058 19059
all 19060
spec 77 8 1242
spec 19061 0 19062
spec 75 125 19063
subst 19051 19052 18987 19057 19064
refl 19020
law 19066
subst 19050 19018 18987 19065 19067
subst 19024 19025 18989 19048 19068
* 18984 0
+ 73 940
= 19070 19071
* 148 0
+ 319 62
= 19073 19074
all 19075
spec 83 8 1242
spec 19076 436 19077
spec 19072 7073 19078
subst 18986 19020 18989 19069 19079
subst 18986 18989 18977 19017 19080
* 18982 126
* 18984 5905
= 19083 19070
refl 19082
law 19085
subst 19084 126 7073 18319 19086
* 0 5905
= 18979 19088
spec 16856 8 16857
refl 18978
law 19091
subst 19089 11597 18982 19090 19092
subst 18981 19082 18983 19087 19093
subst 18981 18983 18977 19081 19094
subst 18980 18978 18977 19095 19092
+ 1372 894
+ 67 19097
+ 1349 19098
+ 1630 747
+ 887 19100
+ 1352 19101
= 19102 0
+ 1349 19097
+ 67 19104
+ 1352 19100
+ 887 19106
= 19107 12150
= 19106 0
+ 1349 894
+ 1372 19110
+ 1352 747
+ 1630 19112
= 19113 6052
+ 1352 0
+ 0 1352
= 19115 19116
spec 18 1349 1242
spec 19117 894 19118
refl 19111
law 19120
subst 19114 19110 18975 19119 19121
+ 1352 6052
+ 1630 19115
= 19123 19124
+ 2957 11
+ 2957 0
+ 8 19127
= 19126 19128
all 19129
spec 37 1349 1242
spec 19130 1372 19131
spec 19125 894 19132
subst 19109 19111 18976 19122 19133
refl 19105
law 19135
subst 19108 19104 18976 19134 19136
+ 1352 12150
+ 887 19115
= 19138 19139
spec 19130 67 19131
spec 19140 19097 19141
subst 19103 19105 18977 19137 19142
* 11597 0
+ 894 19144
+ 1349 19145
+ 1352 18965
= 19147 19115
= 18965 0
+ 67 1372
+ 894 19150
+ 887 1630
+ 747 19152
= 19153 0
+ 894 1372
+ 67 19155
+ 747 1630
+ 887 19157
= 19158 12150
spec 6107 1372 6108
refl 19156
law 19161
subst 19159 19155 19097 19160 19162
spec 18342 1372 18349
subst 19154 19156 19098 19163 19164
= 18965 6105
= 18964 0
* 18982 0
* 18984 8
= 19169 0
+ 62 439
+ 72 1423
= 19172 0
+ 67 439
+ 887 1423
= 19175 12150
refl 19174
law 19177
subst 19176 439 1372 1633 19178
= 19172 6132
refl 19171
law 19181
subst 19180 62 67 1746 19182
subst 19173 19174 19150 19179 19183
spec 19072 0 19078
subst 19170 19171 19150 19184 19185
= 18964 67
refl 19144
law 19188
subst 19187 11597 18982 19090 19189
subst 19167 19168 19150 19186 19190
refl 19145
law 19192
subst 19166 19144 19150 19191 19193
subst 19149 19151 19098 19165 19194
refl 19146
law 19196
subst 19148 19145 19098 19195 19197
+ 0 18965
= 18966 19199
+ 1178 19145
refl 19201
law 19202
subst 19200 1178 1349 1359 19203
subst 18974 19146 19099 19198 19204
subst 18974 19099 18977 19143 19205
subst 18974 18977 18978 19096 19206
subst 18968 126 20 18973 19207
subst 18957 11597 140 18963 19208
mp 18953 18954 19209
intro 19210
mp 18950 1242 19211
intro 19212
gen 19213
mp 129 1242 19214
intro 19215
dne 19216
mp 18946 1242 19217
intro 19218
gen 19219
mp 144 1242 19220
intro 19221
dne 19222
intro 19223
intro 19224
gen 19225
gen 19226
gen 19227
gen 19228
mp 171 18942 19229
intro 19230
+ 12346 0
= 19232 146
imp 19233 92
all 19234
imp 19235 92
+ 12365 0
= 19237 12346
imp 19238 92
all 19239
imp 19240 92
+ 12346 11
= 19242 146
spec 19239 11 1242
+ 12365 21
= 19245 7073
+ 18958 0
= 19245 19247
= 19245 0
+ 8 9306
+ 0 19250
+ 11597 126
+ 18958 5905
= 0 19253
= 19253 0
+ 18982 7073
+ 18984 7026
= 19257 0
+ 0 9306
+ 8 19259
spec 35 9306 18885
+ 436 7073
+ 8 19262
+ 728 7026
+ 20 19264
= 19265 28
= 19264 0
+ 0 12346
+ 8 12365
= 19269 11
spec 16856 125 16857
refl 19268
law 19272
subst 19270 12346 9306 19271 19273
+ 1075 11
+ 8 5982
= 19275 19276
all 19277
spec 37 436 1242
spec 19278 0 19279
spec 13267 125 19280
subst 19267 19268 19259 19274 19281
refl 19263
law 19283
subst 19266 19262 19259 19282 19284
+ 18984 0
+ 20 3032
= 19286 19287
spec 18896 436 18897
spec 19288 7073 19289
subst 19258 19263 19260 19285 19290
subst 19258 19260 19251 19261 19291
+ 18982 126
+ 18984 5905
= 19294 19286
refl 19293
law 19296
subst 19295 126 7073 18319 19297
+ 0 5905
= 19253 19299
refl 19252
law 19301
subst 19300 11597 18982 19090 19302
subst 19255 19293 19256 19298 19303
subst 19255 19256 19251 19292 19304
subst 19254 19252 19251 19305 19302
+ 9306 16
+ 9331 6241
= 19308 0
+ 0 18982
+ 125 19310
+ 8 18984
+ 140 19312
= 19313 0
+ 125 18982
+ 0 19315
+ 140 18984
+ 8 19317
= 19318 11
+ 140 28
= 19320 18893
spec 18381 8 18382
spec 19321 436 19322
refl 19316
law 19324
subst 19319 19315 19250 19323 19325
spec 18377 18982 18383
subst 19314 19316 19251 19326 19327
+ 436 16
+ 125 19329
+ 728 6241
+ 140 19331
= 19332 141
= 19331 0
+ 0 11597
+ 8 18958
= 19336 11
refl 19335
law 19338
subst 19337 11597 18982 19090 19339
spec 13267 8 19280
subst 19334 19335 19310 19340 19341
refl 19330
law 19343
subst 19333 19329 19310 19342 19344
+ 9331 0
+ 140 3032
= 19346 19347
= 17256 18378
all 19349
spec 26 125 1242
spec 19350 436 19351
spec 19348 16 19352
subst 19309 19330 19311 19345 19353
subst 19309 19311 19251 19328 19354
+ 9306 11
+ 9331 21
= 19357 19346
refl 19356
law 19359
subst 19358 11 16 17215 19360
+ 0 21
= 19245 19362
refl 19242
law 19364
subst 19363 12346 9306 19271 19365
subst 19249 19356 19307 19361 19366
subst 19249 19307 19251 19355 19367
subst 19249 19251 19252 19306 19368
subst 19248 126 20 18973 19369
subst 19246 11597 140 18963 19370
mp 19243 19244 19371
intro 19372
mp 19241 1242 19373
intro 19374
gen 19375
mp 129 1242 19376
intro 19377
dne 19378
mp 19236 1242 19379
intro 19380
gen 19381
mp 144 1242 19382
intro 19383
dne 19384
intro 19385
intro 19386
gen 19387
gen 19388
gen 19389
gen 19390
mp 158 19231 19391
intro 19392
= 18375 20
spec 3028 11 1242
+ 436 21
= 19396 0
= 19396 16
= 0 11447
refl 5905
law 19400
subst 19399 5905 125 1242 19401
subst 9276 125 5905 19402 9278
+ 0 7026
+ 11447 8
= 0 19405
= 19405 0
+ 7041 8
= 19408 0
+ 8 13049
spec 35 140 18885
+ 20 11597
= 19412 28
spec 13172 0 13173
refl 18376
law 19415
subst 19413 141 13049 19414 19416
+ 20 3026
= 9199 19418
spec 18896 140 18897
spec 19419 0 19420
subst 19409 18376 19410 19417 19421
subst 19409 19410 19404 19411 19422
= 19405 16
spec 13172 8 13173
refl 17246
law 19426
subst 19424 5905 7026 19425 19427
subst 19407 9194 19404 19423 19428
subst 19406 17246 19404 19429 19427
+ 140 16
+ 436 6241
= 19432 0
+ 8 11447
= 19434 11
refl 19299
law 19436
subst 19435 5905 7026 19425 19437
spec 13268 0 13269
spec 18380 8 19439
subst 19433 19299 19404 19438 19440
= 19396 3026
refl 18375
law 19443
subst 19442 11 16 17215 19444
subst 19397 19431 19404 19441 19445
subst 19397 19404 17246 19430 19446
subst 19398 5905 125 19403 19447
subst 19397 126 20 18973 19448
mp 19394 19395 19449
intro 19450
mp 3030 1242 19451
intro 19452
gen 19453
mp 129 1242 19454
intro 19455
dne 19456
mp 13792 1242 19457
intro 19458
gen 19459
mp 129 1242 19460
intro 19461
dne 19462
intro 19463
intro 19464
gen 19465
gen 19466
gen 19467
mp 139 19393 19468
intro 19469
spec 119 1 1242
subst 2819 8 0 1242 4334
mp 2815 19471 19472
intro 19473
intro 19474
gen 19475
gen 19476
mp 124 19470 19477
intro 19478
spec 113 0 1242
mp 6 19480 13325
intro 19481
gen 19482
mp 116 19479 19483
intro 19484
spec 108 1 1242
mp 3 19486 2723
intro 19487
gen 19488
mp 111 19485 19489
intro 19490
* 0 1
= 19492 1
spec 103 1 1242
mul0 0
law 19495
mp 19493 19494 19496
intro 19497
gen 19498
mp 106 19491 19499
intro 19500
spec 98 0 1242
mp 59 19502 2725
intro 19503
gen 19504
mp 101 19501 19505
intro 19506
spec 93 54 1242
mp 56 19508 18290
intro 19509
gen 19510
mp 96 19507 19511
intro 19512
* 72 206
* 20 234
= 19514 19515
imp 87 19516
all 19517
* 62 1
* 8 19492
= 19519 19520
ind 87
* 72 1
= 19523 0
= 13743 73
= 0 15899
refl 19492
law 19527
subst 19526 19492 1 19496 19528
refl 15899
law 19530
subst 19525 1 19492 19529 19531
= 0 13743
mul0 8
law 19534
subst 19533 15899 1 19535 19531
subst 2683 15899 19520 19532 19536
mul0 62
law 19538
subst 19524 1 19520 19537 19539
mp 19521 19522 19540
* 539 9
= 19542 0
+ 85 72
* 539 8
+ 19545 539
= 19546 0
+ 86 72
* 125 72
+ 19549 539
= 19550 0
+ 62 8
* 20 19552
+ 72 20
* 125 19554
= 19555 319
= 0 1008
mulS 8 0
law 19558
subst 19557 234 19552 19559 11730
refl 19553
law 19561
subst 19556 19552 234 19560 19562
= 0 19555
* 125 298
+ 19549 319
= 19565 19566
spec 12277 62 12278
spec 19567 8 19568
subst 19564 19553 19548 19569 19562
subst 19551 19553 19515 19563 19570
= 19546 12264
refl 19544
law 19573
subst 19572 85 86 1242 19574
subst 19547 19548 19515 19571 19575
mulS 72 0
law 19577
subst 19543 19544 19515 19576 19578
intro 19579
gen 19580
mp 19518 19541 19581
gen 19582
gen 19583
mp 90 19513 19584
intro 19585
* 919 8
= 19587 0
* 0 21
* 8 919
= 19590 0
+ 1743 67
+ 894 887
= 19593 0
+ 73 67
+ 161 887
= 19596 972
spec 69 0 1242
spec 68 8 19598
refl 19595
law 19600
subst 19597 67 62 19599 19601
= 19593 12139
spec 68 20 19598
refl 19592
law 19605
subst 19603 1743 73 19604 19606
subst 19594 19595 80 19602 19607
* 8 126
+ 894 62
= 19609 19610
spec 76 20 18297
spec 19611 8 19612
subst 19591 19592 80 19608 19613
* 919 0
* 0 919
= 19615 19616
spec 69 21 1242
spec 19617 0 19618
subst 19588 19589 80 19614 19619
gen 19620
gen 19621
gen 19622
mp 84 19586 19623
intro 19624
* 20 18438
+ 72 233
= 19626 19627
imp 75 19628
all 19629
* 8 2
+ 62 15899
= 19631 19632
ind 75
* 20 2492
= 19635 0
= 72 0
+ 62 1
+ 72 1
= 19639 298
refl 19638
law 19641
subst 19640 1 15899 19536 19642
= 0 19639
add0 62
law 19645
subst 19644 19638 62 19646 19642
subst 19637 19638 19632 19643 19647
= 19635 73
refl 19631
law 19650
subst 19649 2 0 2723 19651
subst 19636 62 19632 19648 19652
mp 19633 19634 19653
* 125 18453
= 19655 0
* 20 12
* 125 18451
= 19658 0
+ 71 20
* 125 21
+ 19661 125
= 19662 0
+ 74 20
+ 539 161
+ 19665 125
= 19666 0
+ 73 20
+ 72 19668
+ 161 125
+ 539 19670
= 19671 540
mulS 20 0
law 19673
subst 18127 233 19668 19674 18129
refl 19669
law 19676
subst 19672 19668 233 19675 19677
+ 19665 0
+ 539 972
= 19679 19680
+ 12633 0
+ 597 11
= 19682 19683
all 19684
spec 26 72 1242
spec 19685 73 19686
spec 19681 20 19687
subst 19667 19669 19627 19678 19688
= 19662 7073
refl 19660
law 19691
subst 19690 71 74 1242 19692
subst 19663 19664 19627 19689 19693
mulS 20 11
law 19695
subst 19659 19660 19627 19694 19696
= 19655 319
refl 19626
law 19699
subst 19698 18438 12 18456 19700
subst 19656 19657 19627 19697 19701
intro 19702
gen 19703
mp 19630 19654 19704
gen 19705
gen 19706
mp 78 19625 19707
intro 19708
* 206 8
= 234 19710
imp 68 19711
all 19712
= 19492 51
ind 68
= 15899 0
subst 13677 51 1 4314 13679
subst 19716 1 51 19717 19496
mp 19714 19715 19718
= 1008 0
= 19554 0
+ 67 8
* 9 20
= 0 19723
spec 65 0 1242
spec 64 8 19725
refl 19710
law 19727
subst 19724 19710 19722 19726 19728
= 19554 45
refl 19552
law 19731
subst 19730 62 67 1242 19732
subst 19721 19722 19710 19729 19733
subst 19720 19552 19710 19734 19559
intro 19735
gen 19736
mp 19713 19719 19737
gen 19738
mp 70 19709 19739
intro 19740
* 9 206
+ 234 206
= 19742 19743
imp 64 19744
all 19745
+ 19492 1
= 17900 19747
ind 64
= 17904 0
+ 15899 1
= 0 19751
add0 19492
law 19753
refl 19747
law 19755
subst 19752 19747 19492 19754 19756
subst 2683 19492 19747 19757 19529
subst 19750 1 19747 19758 17908
mp 19748 19749 19759
* 181 9
= 19761 0
+ 15303 181
= 19763 0
+ 63 9
+ 72 8
+ 19766 181
= 19767 0
+ 63 8
s 19769
+ 19766 20
s 19771
= 19772 0
+ 19552 0
s 19774
+ 19554 8
s 19776
= 19777 0
+ 19552 206
+ 19554 9
= 19780 18691
refl 19779
law 19782
subst 19781 19552 234 19560 19783
= 0 19780
addS 19552 0
law 19786
subst 19785 19779 19775 19787 19783
subst 19778 19779 19743 19784 19788
= 19772 206
+ 19766 0
+ 298 8
= 19791 19792
+ 12137 0
+ 540 8
= 19794 19795
all 19796
spec 32 62 1242
spec 19797 0 19798
spec 19793 8 19799
refl 19770
law 19801
subst 19790 19769 19774 19800 19802
subst 19773 19775 19743 19789 19803
addS 63 8
law 19805
subst 19768 19770 19743 19804 19806
= 19763 18695
subst 19808 61 63 1242 18033
subst 19764 19765 19743 19807 19809
mulS 9 0
law 19811
subst 19762 18031 19743 19810 19812
intro 19813
gen 19814
mp 19746 19760 19815
gen 19816
mp 66 19741 19817
intro 19818
imp 59 6906
all 19820
* 54 1
= 19822 1
ind 59
mul0 54
law 19825
mp 19823 19824 19826
= 2787 0
s 2556
s 2719
= 19830 0
s 58
s 2718
= 19833 206
refl 19832
law 19835
subst 19834 58 0 1242 19836
= 19830 206
add0 58
law 19839
refl 19829
law 19841
subst 19838 2556 58 19840 19842
subst 19831 19832 206 19837 19843
addS 58 1
law 19845
subst 19828 19829 206 19844 19846
mulS 54 0
law 19848
subst 11666 2552 206 19847 19849
intro 19850
gen 19851
mp 19821 19827 19852
mp 60 19819 19853
intro 19854
= 2209 0
+ 19492 0
+ 15899 8
= 19858 0
= 19858 16
refl 19857
law 19861
subst 19860 19492 1 19496 19862
subst 19859 5 0 13325 19863
mulS 0 1
law 19865
subst 19856 19857 0 19864 19866
gen 19867
mp 57 19855 19868
intro 19869
* 1 206
= 19871 1
imp 52 19872
all 19873
* 1 1
= 19875 1
ind 52
mul0 1
law 19878
mp 19876 19877 19879
* 1 9
= 19881 0
= 6389 0
add0 51
law 19884
subst 19883 51 1 1242 19885
mulS 1 0
law 19887
subst 19882 2639 1 19886 19888
intro 19889
gen 19890
mp 19874 19880 19891
mp 53 19870 19892
intro 19893
= 126 28
imp 19895 12631
= 141 11
imp 19897 5662
all 19898
spec 43 20 1242
spec 19899 8 19900
spec 19896 0 19901
= 148 0
= 16756 0
spec 17 8 11669
subst 19904 16 11 19905 1242
subst 19903 45 11 19906 16791
mp 39 19902 19907
intro 19908
gen 19909
gen 19910
gen 19911
mp 50 19894 19912
intro 19913
+ 20 206
= 19915 18438
imp 19916 40
imp 41 19917
all 19918
= 2492 2
imp 19920 117
ind 41
subst 2819 2 0 2723 1242
subst 613 2492 0 19923 18708
intro 19924
mp 19921 19922 19925
= 18769 12
inj 28 11
law 19928
+ 125 9
= 19930 0
subst 19931 18438 12 18456 1242
= 0 19930
addS 20 0
law 19934
refl 19915
law 19936
subst 19933 19915 18769 19935 19937
subst 18771 19915 12 19932 19938
mp 19927 19929 19939
mp 39 1242 19940
intro 19941
intro 19942
gen 19943
mp 19919 19926 19944
gen 19945
gen 19946
mp 44 19914 19947
intro 19948
+ 125 21
= 19950 0
= 5846 0
+ 6241 0
+ 6261 0
+ 20 126
= 19954 19955
spec 18896 20 18897
spec 19956 0 19957
= 5846 16
spec 12254 8 12255
refl 22
law 19961
subst 19959 21 6241 19960 19962
subst 19952 19953 34 19958 19963
= 0 5846
+ 125 28
= 9252 19966
= 17246 18375
all 19968
spec 26 20 1242
spec 19969 8 19970
spec 19967 0 19971
subst 19965 22 23 19972 19962
subst 19951 22 34 19964 19973
gen 19974
gen 19975
gen 19976
mp 38 19949 19977
intro 19978
+ 20 16
+ 148 20
= 0 19981
spec 19969 0 19970
spec 18895 8 19983
refl 29
law 19985
subst 19982 29 19980 19984 19986
= 19950 126
refl 23
law 19989
subst 19988 11 16 17215 19990
subst 19951 19980 29 19987 19991
subst 19952 23 29 19992 19972
gen 19993
gen 19994
gen 19995
mp 33 19979 19996
intro 19997
+ 21 206
+ 20 18438
= 19999 20000
imp 24 20001
all 20002
+ 11 1
+ 8 2
= 20004 20005
ind 24
+ 21 1
= 20008 0
= 21 28
= 0 2492
refl 2
law 20012
subst 20011 2 0 2723 20013
refl 11
law 20015
subst 20010 0 2 20014 20016
add0 11
law 20018
subst 20009 11 20005 20017 20019
mp 20006 20007 20020
+ 919 9
= 20022 0
s 22
s 5846
= 20025 0
s 23
s 19950
= 20028 0
+ 20 12
+ 125 18451
= 20031 126
refl 20030
law 20033
subst 20032 12 18438 18459 20034
= 0 20031
addS 20 11
law 20037
subst 20036 20030 20027 20038 20034
subst 20029 20030 20000 20035 20039
= 20025 206
refl 20024
law 20042
subst 20041 22 23 1242 20043
subst 20026 20027 20000 20040 20044
addS 21 0
law 20046
subst 20023 20024 20000 20045 20047
intro 20048
gen 20049
mp 20003 20021 20050
gen 20051
gen 20052
mp 27 19998 20053
intro 20054
+ 206 8
= 18438 20056
imp 17 20057
all 20058
= 2 5
ind 17
= 0 4327
refl 5
law 20063
subst 20062 5 0 13325 20064
subst 2815 0 5 20065 2723
mp 20060 20061 20066
s 16
= 0 9371
spec 14 0 1242
spec 13 8 20070
refl 20056
law 20072
subst 20069 20056 20068 20071 20073
= 18451 206
refl 12
law 20076
subst 20075 11 16 1242 20077
subst 18452 20068 20056 20074 20078
subst 18702 12 20056 20079 18456
intro 20080
gen 20081
mp 20059 20067 20082
gen 20083
mp 19 20055 20084
intro 20085
+ 9 206
s 18438
= 20087 20088
imp 13 20089
all 20090
+ 206 1
= 20092 2543
ind 13
+ 9 1
= 20095 0
subst 18648 0 2 20014 11686
add0 206
law 20098
subst 20096 206 2543 20097 20099
mp 20093 20094 20100
+ 181 9
= 20102 0
s 10
s 18703
= 20105 0
s 12
s 18451
= 20108 206
refl 20107
law 20110
subst 20109 12 18438 18459 20111
= 20105 206
refl 20104
law 20114
subst 20113 10 12 1242 20115
subst 20106 20107 20088 20112 20116
addS 9 0
law 20118
subst 20103 20104 20088 20117 20119
intro 20120
gen 20121
mp 20091 20101 20122
gen 20123
mp 15 20086 20124
intro 20125
+ 1 206
= 20127 206
imp 6 20128
all 20129
ind 6
mp 2642 20131 4203
+ 1 9
= 20133 0
s 5
s 4327
= 20136 206
refl 20135
law 20138
subst 20137 5 0 1242 20139
addS 1 0
law 20141
subst 20134 20135 206 20140 20142
intro 20143
gen 20144
mp 20130 20132 20145
mp 7 20126 20146
intro 20147
gen 2723
mp 4 20148 20149"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 16
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 16 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (((((n1 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((((n1 * n5) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n4 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n6) + n7) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → ((((n1 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (((n1 * n5) + n7) = n0))))) → ((((n4 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n6) + n7) = n3))))) → (n5 = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))))) :=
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
