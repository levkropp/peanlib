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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
v n4
= 2 14
imp 15 5
all 16
imp 17 5
imp 8 13
imp 18 19
all 20
imp 21 5
imp 13 22
imp 23 5
imp 24 5
imp 8 25
imp 26 5
z
s 28
= 1 29
imp 8 30
imp 18 31
all 32
imp 33 30
imp 30 33
imp 35 5
imp 34 36
imp 37 5
imp 27 38
all 39
all 40
all 41"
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
= 59 51
imp 214 89
all 215
imp 216 89
= 1 51
imp 217 218
all 219
= 59 127
imp 221 89
all 222
imp 223 89
= 59 112
imp 225 89
all 226
imp 227 89
imp 228 218
imp 224 229
all 230
imp 218 231
imp 231 218
hyp
spec 230 1 234
imp 228 209
imp 224 236
all 237
imp 238 89
imp 209 239
imp 240 89
imp 241 89
imp 228 242
mp 228 234 234
intro 244
intro 245
mp 243 234 246
intro 247
dne 248
mp 228 235 249
mp 241 234 234
intro 251
intro 252
mp 243 234 253
intro 254
dne 255
mp 209 234 234
intro 257
intro 258
mp 240 256 259
intro 260
dne 261
mp 209 250 262
intro 263
mp 233 234 264
spec 219 1 234
v n5
= 59 267
imp 268 89
all 269
imp 270 89
imp 224 228
imp 271 272
= 70 112
imp 274 89
all 275
imp 276 89
all 273
imp 278 89
imp 277 279
= 70 127
imp 281 89
all 282
imp 283 89
imp 280 89
imp 285 89
imp 284 286
mp 285 234 234
intro 288
intro 289
mp 287 234 290
intro 291
dne 292
mp 278 234 234
intro 294
intro 295
mp 280 293 296
intro 297
dne 298
spec 273 1 299
mp 224 300 234
mp 228 301 234
subst 195 5 51 234 302
mp 217 266 303
intro 304
intro 305
gen 306
intro 307
mp 232 265 308
intro 309
intro 310
gen 311
gen 312
gen 313
intro 314
spec 212 1 234
spec 211 51 316
mp 217 317 234
spec 92 1 234
mp 92 318 319
intro 320
gen 321
mp 220 315 322
intro 323
= 5 0
imp 325 89
= 8 112
imp 327 89
all 328
imp 329 89
= 17 1
imp 330 331
imp 121 332
spec 178 5 234
spec 333 1 334
* 112 1
= 336 5
imp 337 89
all 338
imp 339 89
imp 153 121
imp 340 341
spec 198 5 234
spec 342 1 343
mp 195 344 234
mp 153 345 234
mp 108 335 346
spec 198 1 234
spec 197 5 348
mp 209 349 234
mp 326 350 234
mp 175 347 351
mp 104 234 352
intro 353
= 1 5
= 1 17
refl 5
law 357
subst 356 5 0 234 358
subst 104 0 5 359 234
intro 360
= 48 17
imp 362 89
all 363
imp 364 89
spec 204 5 234
subst 228 1 0 234 234
mp 365 366 367
mp 325 361 368
refl 1
law 370
subst 355 1 5 369 371
mp 104 234 372
intro 373
mp 153 354 374
intro 375
dne 376
mp 104 234 377
intro 378
subst 355 1 0 234 371
subst 331 0 1 380 234
intro 381
spec 204 1 234
subst 209 5 0 234 234
mp 203 383 384
mp 152 382 385
mp 104 234 386
intro 387
mp 326 379 388
intro 389
dne 390
intro 391
intro 392
gen 393
gen 394
mp 213 324 395
intro 396
spec 49 1 234
* 0 5
= 1 399
refl 48
law 401
subst 400 48 5 234 402
subst 331 48 0 398 403
mp 325 234 404
intro 405
gen 406
mp 202 234 407
intro 408
dne 409
intro 410
gen 411
mp 205 397 412
intro 413
+ 135 1
= 415 17
imp 416 89
all 417
imp 418 89
= 113 135
imp 420 89
all 421
imp 422 89
= 128 133
imp 424 89
all 425
imp 426 89
= 134 5
imp 428 89
all 429
imp 430 89
= 128 5
imp 432 89
all 433
imp 434 89
imp 431 435
imp 427 436
+ 267 1
= 438 17
imp 439 89
all 440
imp 441 89
= 438 5
imp 443 89
all 444
imp 445 89
imp 108 446
imp 442 447
all 448
spec 125 17 234
spec 449 70 450
spec 437 5 451
* 127 5
= 128 453
imp 454 89
all 455
imp 456 89
imp 184 457
spec 190 17 234
spec 458 1 459
= 0 1
imp 461 89
imp 462 184
imp 102 463
spec 170 0 234
spec 464 1 465
spec 102 1 234
mp 102 466 467
refl 0
law 469
subst 152 0 1 234 470
mp 152 234 471
intro 472
mp 462 468 473
mp 184 460 474
mp 423 452 475
= 135 1
imp 477 431
spec 110 70 234
spec 478 5 479
mp 192 480 234
mp 419 476 481
intro 482
* 17 0
mul0 17
law 485
= 135 336
refl 70
law 488
subst 487 1 0 234 489
subst 477 484 0 486 490
= 1 135
subst 492 70 5 234 489
subst 331 70 0 491 493
mp 325 234 494
intro 495
mp 153 483 496
mp 117 234 497
intro 498
gen 499
mp 194 234 500
intro 501
dne 502
intro 503
intro 504
gen 505
gen 506
mp 199 414 507
intro 508
* 17 51
+ 510 1
= 511 69
imp 512 89
all 513
imp 514 89
= 25 510
imp 516 89
all 517
imp 518 89
* 112 51
= 113 520
imp 521 89
all 522
imp 523 89
+ 520 1
= 525 5
imp 526 89
all 527
imp 528 89
imp 529 121
imp 524 530
= 128 17
imp 532 89
all 533
imp 534 89
imp 108 435
imp 535 536
all 537
* 5 51
spec 125 5 234
spec 538 539 540
spec 531 59 541
= 5 539
imp 331 121
spec 110 5 234
spec 544 539 545
= 1 510
spec 53 5 234
refl 539
law 549
subst 547 539 5 548 550
mp 543 546 551
mp 519 542 552
= 25 17
imp 554 89
all 555
imp 556 89
= 113 112
imp 558 89
all 559
imp 560 89
= 525 135
imp 562 89
all 563
imp 564 89
imp 184 565
imp 561 566
= 128 127
imp 568 89
all 569
imp 570 89
= 134 453
imp 572 89
all 573
imp 574 89
imp 108 575
imp 571 576
all 577
= 438 112
imp 579 89
all 580
imp 581 89
* 267 17
+ 583 1
= 584 135
imp 585 89
all 586
imp 587 89
imp 108 588
imp 582 589
all 590
all 591
spec 144 5 234
spec 592 5 593
spec 578 51 594
spec 567 1 595
spec 97 5 234
mp 557 596 597
mp 184 598 234
mp 515 553 599
intro 600
gen 601
gen 602
mp 191 509 603
intro 604
= 163 17
imp 606 89
all 607
imp 608 89
spec 150 5 234
s 112
+ 611 1
= 612 17
imp 613 89
all 614
imp 615 89
= 612 5
imp 617 89
all 618
imp 619 89
imp 108 620
imp 616 621
s 127
+ 623 1
= 624 17
imp 625 89
all 626
imp 627 89
= 624 5
imp 629 89
all 630
imp 631 89
imp 108 632
imp 628 633
all 634
spec 125 6 234
spec 635 1 636
spec 622 5 637
imp 331 89
imp 639 620
imp 121 640
spec 170 5 234
spec 641 1 642
mp 108 643 234
mp 161 644 234
mp 167 638 645
mp 175 646 234
mp 609 610 647
intro 648
dne 649
intro 650
intro 651
gen 652
gen 653
mp 179 605 654
intro 655
spec 159 1 234
mp 153 657 234
= 624 112
imp 659 89
all 660
imp 661 89
spec 660 1 234
+ 623 5
= 664 1
+ 112 5
= 1 112
+ 127 17
= 1 668
refl 666
law 670
subst 669 666 17 234 671
refl 17
law 673
subst 667 17 666 672 674
= 664 128
subst 356 5 154 234 358
+ 1 112
+ 51 678
+ 112 154
+ 127 6
= 1 681
= 681 1
+ 112 180
+ 51 5
+ 127 685
= 686 1
+ 51 113
+ 127 5
+ 51 689
= 690 180
+ 1 127
= 128 692
spec 15 112 234
spec 693 1 694
refl 688
law 696
subst 691 113 678 695 697
+ 127 180
+ 51 128
= 699 700
+ 267 8
+ 5 438
= 702 703
all 704
spec 34 112 234
spec 705 51 706
spec 701 1 707
subst 687 688 679 698 708
= 681 128
= 6 1
+ 1 51
spec 15 1 234
spec 14 51 713
+ 5 51
= 1 715
= 715 1
+ 1 0
s 718
+ 5 0
s 720
= 721 154
add0 1
law 723
refl 719
law 725
subst 722 718 1 724 726
addS 1 0
law 728
subst 717 719 154 727 729
refl 712
law 731
subst 716 712 154 730 732
subst 711 712 180 714 733
refl 680
law 735
subst 710 154 180 734 736
subst 683 684 679 709 737
subst 682 680 679 738 736
+ 51 112
+ 740 1
+ 51 127
+ 742 5
= 743 1
+ 742 1
= 745 700
+ 685 1
+ 51 8
= 747 748
all 749
spec 23 51 234
spec 750 112 751
spec 746 1 752
subst 744 688 679 698 753
= 664 13
= 623 1
+ 112 51
spec 693 51 694
+ 127 51
= 1 759
= 759 1
+ 112 0
s 762
+ 127 0
s 764
= 765 154
add0 112
law 767
refl 763
law 769
subst 766 762 112 768 770
addS 112 0
law 772
subst 761 763 611 771 773
refl 757
law 775
subst 760 757 611 774 776
subst 756 757 740 758 777
refl 612
law 779
subst 755 611 740 778 780
subst 665 741 679 754 781
subst 665 679 680 739 782
subst 676 154 5 677 783
subst 665 666 17 675 784
mp 613 663 785
intro 786
mp 662 234 787
intro 788
gen 789
mp 157 658 790
intro 791
dne 792
mp 616 234 793
intro 794
= 112 1
= 112 113
= 1 762
+ 17 0
add0 17
law 800
refl 799
law 802
subst 798 799 17 801 803
subst 797 0 1 380 804
subst 796 25 5 234 805
mp 37 234 806
intro 807
dne 808
mp 616 234 809
intro 810
mp 153 795 811
intro 812
dne 813
mp 616 234 814
intro 815
gen 816
mp 107 234 817
intro 818
dne 819
intro 820
intro 821
gen 822
gen 823
mp 171 656 824
intro 825
= 154 0
imp 827 89
= 6 154
imp 829 89
all 830
imp 831 89
imp 828 832
imp 159 833
all 834
= 0 0
imp 836 89
= 0 154
imp 838 89
all 839
imp 840 89
imp 837 841
ind 159
mp 836 234 470
intro 844
dne 845
intro 846
mp 842 843 847
= 154 154
spec 830 1 234
refl 154
law 851
mp 849 850 852
intro 853
intro 854
intro 855
gen 856
mp 835 848 857
mp 160 826 858
intro 859
nz 1
law 861
+ 5 154
= 863 720
+ 1 6
= 865 718
= 6 0
imp 866 867
+ 1 162
= 869 13
= 162 5
imp 870 871
all 872
spec 46 154 234
spec 873 0 874
spec 868 5 875
+ 17 6
= 877 1
+ 162 5
= 879 1
= 1 799
add0 5
law 882
refl 720
law 884
subst 881 720 5 883 885
subst 880 5 720 886 234
+ 51 13
= 1 879
+ 51 17
+ 890 5
= 891 1
+ 51 18
= 893 180
= 25 42
spec 15 5 234
spec 895 1 896
refl 748
law 898
subst 894 8 13 897 899
+ 890 1
+ 51 25
= 901 902
spec 750 5 751
spec 903 1 904
subst 892 748 888 900 905
= 879 13
= 162 1
spec 895 51 896
+ 17 51
= 1 910
= 910 1
s 799
= 913 154
refl 721
law 915
subst 914 720 5 883 916
addS 5 0
law 918
subst 912 721 6 917 919
refl 715
law 921
subst 911 715 6 920 922
subst 908 715 685 909 923
refl 7
law 925
subst 907 6 685 924 926
subst 880 747 888 906 927
subst 889 7 888 928 926
+ 5 180
+ 17 685
= 931 1
+ 17 180
= 933 902
+ 112 8
+ 5 113
= 935 936
all 937
spec 34 5 234
spec 938 51 939
spec 934 1 940
subst 932 748 888 900 941
= 877 25
refl 863
law 944
subst 943 154 180 734 945
subst 878 930 888 942 946
subst 878 888 7 929 947
subst 878 7 720 887 948
mp 864 876 949
mp 827 862 950
mp 89 234 951
intro 952
gen 953
mp 148 234 954
intro 955
dne 956
intro 957
gen 958
mp 151 860 959
intro 960
* 267 112
+ 962 1
= 963 133
imp 964 89
all 965
imp 966 89
v n6
* 968 127
+ 969 1
= 970 962
imp 971 89
all 972
imp 973 89
* 5 112
* 127 1
+ 975 976
+ 962 977
= 978 133
spec 972 977 234
* 17 127
+ 981 64
+ 969 982
* 1 112
= 983 984
+ 267 5
= 1 267
+ 968 17
= 1 988
refl 986
law 990
subst 989 986 127 234 991
refl 127
law 993
subst 987 127 986 992 994
* 988 5
+ 981 996
+ 969 997
* 988 1
= 998 999
= 1 689
refl 113
law 1002
subst 1001 113 17 234 1003
subst 667 17 113 1004 674
= 998 1
* 1 267
* 112 267
+ 975 1008
+ 1007 1009
+ 64 1010
* 986 113
* 988 689
= 1 1013
= 1013 1
+ 5 267
* 1016 678
+ 17 968
+ 5 127
* 1018 1019
= 1020 1
+ 64 975
+ 1007 1008
+ 1022 1023
* 5 17
+ 1025 981
* 5 968
* 127 968
+ 1027 1028
+ 1026 1029
= 1030 1
+ 975 1023
+ 64 1032
+ 981 1029
+ 1025 1034
+ 1025 1
= 1035 1036
+ 1027 1
+ 981 1038
+ 981 1
+ 1027 1040
= 1039 1041
+ 1008 8
+ 1008 1
+ 5 1044
= 1043 1045
all 1046
spec 34 975 234
spec 1047 1007 1048
spec 1042 1008 1049
refl 1033
law 1051
subst 1037 1032 1010 1050 1052
+ 1026 1
+ 1025 1040
= 1054 1055
* 17 112
+ 1057 5
+ 1058 1
+ 1057 8
= 1059 1060
all 1061
spec 23 64 234
spec 1062 975 1063
spec 1056 1023 1064
subst 1031 1033 1011 1053 1065
* 5 678
* 267 678
+ 1067 1068
* 17 1019
* 968 1019
+ 1070 1071
= 1072 1
+ 1022 1068
+ 1026 1071
= 1075 1054
= 1071 1
* 267 1
+ 1078 962
* 968 5
+ 1080 969
= 1081 1
+ 1007 962
+ 1027 969
= 1084 1038
* 968 1
* 1 968
= 1086 1087
spec 66 267 234
spec 1088 112 1089
refl 1083
law 1091
subst 1085 962 1008 1090 1092
+ 1 969
= 1081 1094
spec 1088 1 1089
refl 1079
law 1097
subst 1095 1078 1007 1096 1098
subst 1082 1083 1023 1093 1099
* 968 8
+ 1080 1086
= 1101 1102
v n7
* 1104 8
* 1104 5
* 1104 1
+ 1106 1107
= 1105 1108
all 1109
spec 74 267 234
spec 1110 1 1111
spec 1103 112 1112
subst 1077 1079 1023 1100 1113
refl 1074
law 1115
subst 1076 1068 1023 1114 1116
+ 1 1071
= 1072 1118
= 1070 1
+ 59 975
+ 69 981
+ 1 981
= 1122 1123
* 1 17
= 70 1125
spec 66 5 234
spec 1126 1 1127
refl 1121
law 1129
subst 1124 59 64 1128 1130
* 112 8
+ 135 336
= 1132 1133
all 1134
spec 74 5 234
spec 1135 1 1136
spec 72 112 1137
subst 1120 1121 1022 1131 1138
refl 1069
law 1140
subst 1119 1067 1022 1139 1141
subst 1073 1074 1024 1117 1142
* 1018 1
+ 70 1086
= 1144 1145
* 666 1
+ 336 59
= 1147 1148
all 1149
spec 80 5 234
spec 1150 267 1151
spec 1146 678 1152
subst 1021 1069 1024 1143 1153
subst 1021 1024 1011 1066 1154
* 1016 113
* 1018 689
= 1157 1144
refl 1156
law 1159
subst 1158 113 678 695 1160
* 1 689
= 1013 1162
+ 968 1
+ 1 968
= 1164 1165
spec 15 267 234
spec 1166 5 1167
refl 1012
law 1169
subst 1163 986 1016 1168 1170
subst 1015 1156 1017 1161 1171
subst 1015 1017 1011 1155 1172
subst 1014 1012 1011 1173 1170
+ 1007 975
+ 64 1175
+ 1008 1176
+ 1027 981
+ 1025 1178
+ 1028 1179
= 1180 1
+ 1008 1175
+ 64 1182
+ 1028 1178
+ 1025 1184
= 1185 1036
= 1184 1
+ 1008 975
+ 1007 1188
+ 1028 981
+ 1027 1190
= 1191 1038
+ 1028 1
+ 1 1028
= 1193 1194
spec 15 1008 234
spec 1195 975 1196
refl 1189
law 1198
subst 1192 1188 1009 1197 1199
+ 1028 1038
+ 1027 1193
= 1201 1202
* 267 1104
+ 1204 8
+ 1204 1
+ 5 1206
= 1205 1207
all 1208
spec 34 1008 234
spec 1209 1007 1210
spec 1203 975 1211
subst 1187 1189 1010 1200 1212
refl 1183
law 1214
subst 1186 1182 1010 1213 1215
+ 1028 1036
+ 1025 1193
= 1217 1218
spec 1209 64 1210
spec 1219 1175 1220
subst 1181 1183 1011 1216 1221
* 986 1
+ 975 1223
+ 1008 1224
+ 1028 997
= 1226 1193
= 997 1
+ 64 1007
+ 975 1229
+ 1025 1027
+ 981 1231
= 1232 1
+ 975 1007
+ 64 1234
+ 981 1027
+ 1025 1236
= 1237 1036
= 1040 1123
spec 15 975 234
spec 1239 1007 1240
refl 1235
law 1242
subst 1238 1234 1175 1241 1243
+ 981 1036
= 1245 1055
spec 1047 64 1048
spec 1246 1007 1247
subst 1233 1235 1176 1244 1248
= 997 1040
= 996 1
* 1016 1
* 1018 5
= 1253 1
+ 59 1078
+ 69 1080
= 1256 1
+ 64 1078
+ 1025 1080
= 1259 1036
refl 1258
law 1261
subst 1260 1078 1007 1096 1262
+ 1 1080
= 1256 1264
refl 1255
law 1266
subst 1265 59 64 1128 1267
subst 1257 1258 1229 1263 1268
spec 1146 1 1152
subst 1254 1255 1229 1269 1270
= 996 64
refl 1223
law 1273
subst 1272 986 1016 1168 1274
subst 1251 1252 1229 1271 1275
refl 1224
law 1277
subst 1250 1223 1229 1276 1278
subst 1228 1230 1176 1249 1279
refl 1225
law 1281
subst 1227 1224 1176 1280 1282
+ 1 997
= 998 1284
+ 962 1224
refl 1286
law 1287
subst 1285 962 1008 1090 1288
subst 1006 1225 1177 1283 1289
subst 1006 1177 1011 1222 1290
subst 1006 1011 1012 1174 1291
subst 1000 113 17 1005 1292
subst 985 986 127 995 1293
mp 979 980 1294
intro 1295
mp 974 234 1296
intro 1297
gen 1298
mp 116 234 1299
intro 1300
dne 1301
mp 967 234 1302
intro 1303
gen 1304
mp 131 234 1305
intro 1306
dne 1307
intro 1308
intro 1309
gen 1310
gen 1311
gen 1312
gen 1313
mp 145 961 1314
intro 1315
+ 127 8
= 1317 17
spec 580 8 234
+ 267 18
= 1320 1
= 1320 13
= 1 127
+ 267 17
= 1 1324
refl 689
law 1326
subst 1325 689 112 234 1327
refl 112
law 1329
subst 1323 112 689 1328 1330
+ 1 1019
+ 689 1
+ 1324 5
= 1 1334
= 1334 1
+ 1019 1
+ 17 267
+ 1338 5
= 1339 1
+ 5 692
spec 938 1 939
spec 32 127 1342
+ 5 128
+ 17 986
= 1345 25
+ 1 267
= 438 1347
spec 15 127 234
spec 1348 1 1349
refl 1344
law 1351
subst 1346 128 692 1350 1352
+ 1338 1
+ 17 438
= 1354 1355
+ 666 1
= 1357 935
all 1358
spec 23 5 234
spec 1359 127 1360
spec 1356 1 1361
subst 1340 1344 1341 1353 1362
subst 1340 1341 1332 1343 1363
= 1334 13
spec 1348 5 1349
refl 1333
law 1367
subst 1365 689 1019 1366 1368
subst 1336 1337 1332 1364 1369
subst 1335 1333 1332 1370 1368
+ 127 13
+ 5 17
+ 267 1373
= 1374 1
+ 1 689
+ 5 1324
= 1377 8
refl 1376
law 1379
subst 1378 689 1019 1366 1380
+ 968 8
+ 5 1164
= 1382 1383
all 1384
spec 34 127 234
spec 1385 1 1386
spec 704 5 1387
subst 1375 1376 1332 1381 1388
= 1320 438
refl 1317
law 1391
subst 1390 8 13 897 1392
subst 1321 1372 1332 1389 1393
subst 1321 1332 1333 1371 1394
subst 1322 689 112 1331 1395
subst 1321 113 17 1005 1396
mp 1318 1319 1397
intro 1398
mp 582 234 1399
intro 1400
gen 1401
mp 116 234 1402
intro 1403
dne 1404
mp 535 234 1405
intro 1406
gen 1407
mp 116 234 1408
intro 1409
dne 1410
intro 1411
intro 1412
gen 1413
gen 1414
gen 1415
mp 126 1316 1416
intro 1417
= 720 1
spec 106 0 234
= 799 1
subst 1421 5 1 234 883
mp 1419 1420 1422
intro 1423
intro 1424
gen 1425
gen 1426
mp 111 1418 1427
intro 1428
spec 100 1 234
spec 3 1 234
mp 3 1430 1431
intro 1432
gen 1433
mp 103 1429 1434
intro 1435
= 718 1
spec 95 0 234
mp 1437 1438 724
intro 1439
gen 1440
mp 98 1436 1441
intro 1442
spec 90 1 234
spec 56 1 234
mp 56 1444 1445
intro 1446
gen 1447
mp 93 1443 1448
intro 1449
* 69 154
* 5 154
* 17 1452
= 1451 1453
imp 84 1454
all 1455
* 59 0
* 1 0
* 5 1458
= 1457 1459
ind 84
* 69 0
= 1462 1
* 5 0
= 484 70
= 1 1464
mul0 1
law 1467
refl 1458
law 1469
subst 1466 1458 0 1468 1470
refl 1464
law 1472
subst 1465 0 1458 1471 1473
= 1 484
mul0 5
law 1476
subst 1475 1464 0 1477 1473
subst 461 1464 1459 1474 1478
mul0 59
law 1480
subst 1463 0 1459 1479 1481
mp 1460 1461 1482
* 112 17
* 1484 6
= 1485 1
+ 82 69
* 1484 5
+ 1488 1484
= 1489 1
+ 83 69
* 112 69
+ 1492 1484
= 1493 1
+ 59 5
* 17 1495
+ 69 17
* 112 1497
= 1498 336
* 17 6
= 1 1500
mulS 5 1
law 1502
refl 1452
law 1504
subst 1501 1452 1495 1503 1505
refl 1496
law 1507
subst 1499 1495 1452 1506 1508
= 1 1498
+ 69 1
* 112 1511
+ 1492 336
= 1512 1513
* 127 8
+ 453 976
= 1515 1516
all 1517
spec 74 17 234
spec 1518 59 1519
spec 1514 5 1520
subst 1510 1496 1491 1521 1508
subst 1494 1496 1453 1509 1522
+ 1 1484
= 1489 1524
refl 1487
law 1526
subst 1525 82 83 234 1527
subst 1490 1491 1453 1523 1528
mulS 69 1
law 1530
subst 1486 1487 1453 1529 1531
intro 1532
gen 1533
mp 1456 1483 1534
gen 1535
gen 1536
mp 87 1450 1537
intro 1538
+ 112 17
* 1540 5
= 1541 1
* 1 18
* 5 1540
= 1544 1
+ 1125 64
+ 975 1025
= 1547 1
+ 70 64
+ 135 1025
= 1550 415
spec 66 1 234
spec 65 5 1552
refl 1549
law 1554
subst 1551 64 59 1553 1555
+ 1 1025
= 1547 1557
spec 65 17 1552
refl 1546
law 1560
subst 1558 1125 70 1559 1561
subst 1548 1549 77 1556 1562
* 5 113
+ 975 59
= 1564 1565
spec 74 1 234
spec 73 17 1567
spec 1566 5 1568
subst 1545 1546 77 1563 1569
* 1540 1
* 1 1540
= 1571 1572
spec 66 18 234
spec 1573 1 1574
subst 1542 1543 77 1570 1575
gen 1576
gen 1577
gen 1578
mp 81 1539 1579
intro 1580
* 17 863
* 17 154
+ 69 1583
= 1582 1584
imp 72 1585
all 1586
* 5 718
+ 59 1464
= 1588 1589
ind 72
* 17 720
= 1592 1
= 69 1
+ 59 0
+ 69 0
= 1596 1511
refl 1595
law 1598
subst 1597 0 1464 1478 1599
= 1 1596
add0 59
law 1602
subst 1601 1595 59 1603 1599
subst 1594 1595 1589 1600 1604
= 1592 70
refl 1588
law 1607
subst 1606 718 1 724 1608
subst 1593 59 1589 1605 1609
mp 1590 1591 1610
* 112 877
= 1612 1
* 17 9
s 18
* 112 1615
= 1616 1
+ 68 17
* 112 18
+ 1619 112
= 1620 1
+ 71 17
+ 1484 135
+ 1623 112
= 1624 1
+ 70 17
+ 69 1626
+ 135 112
+ 1484 1628
+ 1484 1
= 1629 1630
* 112 6
= 1 1632
mulS 17 1
law 1634
refl 1583
law 1636
subst 1633 1583 1626 1635 1637
refl 1627
law 1639
subst 1631 1626 1583 1638 1640
+ 1623 1
+ 1484 415
= 1642 1643
* 127 112
+ 1645 5
+ 1646 1
+ 1645 8
= 1647 1648
all 1649
spec 23 69 234
spec 1650 70 1651
spec 1644 17 1652
subst 1625 1627 1584 1641 1653
= 1620 678
refl 1618
law 1656
subst 1655 68 71 234 1657
subst 1621 1622 1584 1654 1658
mulS 17 8
law 1660
subst 1617 1618 1584 1659 1661
= 1612 336
addS 5 1
law 1664
refl 1582
law 1666
subst 1663 863 9 1665 1667
subst 1613 1614 1584 1662 1668
intro 1669
gen 1670
mp 1587 1611 1671
gen 1672
gen 1673
mp 75 1581 1674
intro 1675
* 154 5
= 1452 1677
imp 65 1678
all 1679
= 1458 48
ind 65
= 1464 1
subst 400 48 0 398 402
subst 1683 0 48 1684 1468
mp 1681 1682 1685
= 1500 1
= 1497 1
+ 64 5
* 6 17
= 1 1690
spec 62 1 234
spec 61 5 1692
refl 1677
law 1694
subst 1691 1677 1689 1693 1695
= 1497 42
refl 1495
law 1698
subst 1697 59 64 234 1699
subst 1688 1689 1677 1696 1700
subst 1687 1495 1677 1701 1503
intro 1702
gen 1703
mp 1680 1686 1704
gen 1705
mp 67 1676 1706
intro 1707
* 6 154
+ 1452 154
= 1709 1710
imp 61 1711
all 1712
* 154 0
+ 1458 0
= 1714 1715
ind 61
* 6 0
= 1718 1
+ 1464 0
= 1 1720
add0 1458
law 1722
refl 1715
law 1724
subst 1721 1715 1458 1723 1725
subst 461 1458 1715 1726 1471
mul0 154
law 1728
subst 1719 0 1715 1727 1729
mp 1716 1717 1730
* 162 6
= 1732 1
+ 58 6
* 162 5
+ 1735 162
= 1736 1
+ 60 6
+ 69 5
+ 1739 162
= 1740 1
+ 60 5
s 1742
+ 1739 17
s 1744
= 1745 1
+ 1495 1
s 1747
+ 1497 5
s 1749
= 1750 1
+ 1495 154
+ 1497 6
= 1753 865
refl 1752
law 1755
subst 1754 1495 1452 1506 1756
= 1 1753
addS 1495 1
law 1759
subst 1758 1752 1748 1760 1756
subst 1751 1752 1710 1757 1761
= 1745 154
+ 1739 1
+ 1511 5
= 1764 1765
+ 1484 5
+ 1767 1
+ 1630 5
= 1768 1769
all 1770
spec 29 59 234
spec 1771 1 1772
spec 1766 5 1773
refl 1743
law 1775
subst 1763 1742 1747 1774 1776
subst 1746 1748 1710 1762 1777
addS 60 5
law 1779
subst 1741 1743 1710 1778 1780
= 1736 869
refl 1734
law 1783
subst 1782 58 60 234 1784
subst 1737 1738 1710 1781 1785
mulS 6 1
law 1787
subst 1733 1734 1710 1786 1788
intro 1789
gen 1790
mp 1713 1731 1791
gen 1792
mp 63 1708 1793
intro 1794
* 51 154
= 1796 154
imp 56 1797
all 1798
* 51 0
= 1800 0
ind 56
mul0 51
law 1803
mp 1801 1802 1804
* 51 6
= 1806 1
+ 55 51
* 51 5
+ 1809 51
= 1810 1
+ 55 0
s 1812
+ 1809 0
s 1814
= 1815 1
s 55
s 1809
= 1818 154
refl 1817
law 1820
subst 1819 55 1 234 1821
= 1815 154
add0 55
law 1824
refl 1813
law 1826
subst 1823 1812 55 1825 1827
subst 1816 1817 154 1822 1828
addS 55 0
law 1830
subst 1811 1813 154 1829 1831
mulS 51 1
law 1833
subst 1807 1808 154 1832 1834
intro 1835
gen 1836
mp 1799 1805 1837
mp 57 1795 1838
intro 1839
= 539 1
+ 1458 1
+ 1464 5
= 1843 1
= 1843 13
refl 1842
law 1846
subst 1845 1458 0 1468 1847
subst 1844 2 1 1431 1848
mulS 1 0
law 1850
subst 1841 1842 1 1849 1851
gen 1852
mp 54 1840 1853
intro 1854
* 0 154
= 1856 0
imp 49 1857
all 1858
* 0 0
= 1860 0
ind 49
mul0 0
law 1863
mp 1861 1862 1864
* 0 6
= 1866 1
+ 48 0
+ 399 0
= 1869 1
add0 48
law 1871
subst 1870 48 0 234 1872
mulS 0 1
law 1874
subst 1867 1868 0 1873 1875
intro 1876
gen 1877
mp 1859 1865 1878
mp 50 1855 1879
intro 1880
= 113 25
= 112 17
imp 1882 1883
= 128 8
= 127 5
imp 1885 1886
all 1887
spec 40 17 234
spec 1888 5 1889
spec 1884 1 1890
= 666 1
+ 5 112
= 1893 1
spec 14 5 713
subst 1894 13 8 1895 234
= 113 678
spec 15 17 234
spec 1897 1 1898
subst 1892 42 8 1896 1899
mp 36 1891 1900
intro 1901
gen 1902
gen 1903
gen 1904
mp 47 1881 1905
intro 1906
+ 17 154
= 1908 863
imp 1909 37
imp 38 1910
all 1911
= 720 718
imp 1913 104
ind 38
subst 1421 718 1 724 234
subst 331 720 1 1916 886
intro 1917
mp 1914 1915 1918
s 25
= 1920 9
inj 25 8
law 1922
s 666
= 1924 1
+ 112 6
= 1926 1
subst 1927 863 9 1665 234
= 1 1926
addS 17 1
law 1930
refl 1908
law 1932
subst 1929 1908 1920 1931 1933
subst 1925 1908 9 1928 1934
mp 1921 1923 1935
mp 36 234 1936
intro 1937
intro 1938
gen 1939
mp 1912 1919 1940
gen 1941
gen 1942
mp 41 1907 1943
intro 1944
+ 112 18
= 1946 1
+ 1540 5
= 1948 1
+ 1373 1
+ 17 112
+ 1951 1
+ 17 113
= 1952 1953
spec 1359 17 1360
spec 1954 1 1955
= 1948 13
spec 1897 5 1898
refl 19
law 1959
subst 1957 18 1373 1958 1960
subst 1949 1950 31 1956 1961
= 1 1948
+ 1540 1
+ 112 25
= 1964 1965
= 1333 1317
all 1967
spec 23 17 234
spec 1968 5 1969
spec 1966 1 1970
subst 1963 19 20 1971 1960
subst 1947 19 31 1962 1972
gen 1973
gen 1974
gen 1975
mp 35 1945 1976
intro 1977
+ 17 13
+ 666 17
= 1 1980
spec 1968 1 1969
spec 1358 5 1982
refl 26
law 1984
subst 1981 26 1979 1983 1985
= 1946 113
refl 20
law 1988
subst 1987 8 13 897 1989
subst 1947 1979 26 1986 1990
subst 1949 20 26 1991 1971
gen 1992
gen 1993
gen 1994
mp 30 1978 1995
intro 1996
+ 18 154
+ 17 863
= 1998 1999
imp 21 2000
all 2001
+ 8 0
+ 5 718
= 2003 2004
ind 21
+ 18 0
= 2007 1
= 18 25
= 1 720
refl 718
law 2011
subst 2010 718 1 724 2012
refl 8
law 2014
subst 2009 1 718 2013 2015
add0 8
law 2017
subst 2008 8 2004 2016 2018
mp 2005 2006 2019
+ 1540 6
= 2021 1
s 19
s 1948
= 2024 1
s 20
s 1946
= 2027 1
+ 17 9
+ 112 1615
= 2030 113
= 1 877
subst 2032 863 9 1665 945
refl 2029
law 2034
subst 2031 9 863 2033 2035
= 1 2030
addS 17 8
law 2038
subst 2037 2029 2026 2039 2035
subst 2028 2029 1999 2036 2040
= 2024 154
refl 2023
law 2043
subst 2042 19 20 234 2044
subst 2025 2026 1999 2041 2045
addS 18 1
law 2047
subst 2022 2023 1999 2046 2048
intro 2049
gen 2050
mp 2002 2020 2051
gen 2052
gen 2053
mp 24 1997 2054
intro 2055
+ 154 5
= 863 2057
imp 14 2058
all 2059
= 718 2
ind 14
+ 0 5
= 1 2063
refl 2
law 2065
subst 2064 2 1 1431 2066
subst 1419 1 2 2067 724
mp 2061 2062 2068
= 1615 1
s 13
+ 6 17
= 1 2072
spec 11 1 234
spec 10 5 2074
refl 2057
law 2076
subst 2073 2057 2071 2075 2077
= 1615 154
refl 9
law 2080
subst 2079 8 13 234 2081
subst 2070 2071 2057 2078 2082
subst 878 9 2057 2083 1665
intro 2084
gen 2085
mp 2060 2069 2086
gen 2087
mp 16 2056 2088
intro 2089
+ 6 154
s 863
= 2091 2092
imp 10 2093
all 2094
+ 154 0
= 2096 719
ind 10
+ 6 0
= 2099 1
subst 829 1 718 2013 852
add0 154
law 2102
subst 2100 154 719 2101 2103
mp 2097 2098 2104
+ 162 6
= 2106 1
s 7
s 879
= 2109 1
s 9
s 1615
= 2112 154
refl 2111
law 2114
subst 2113 9 863 2033 2115
= 2109 154
refl 2108
law 2118
subst 2117 7 9 234 2119
subst 2110 2111 2092 2116 2120
addS 6 1
law 2122
subst 2107 2108 2092 2121 2123
intro 2124
gen 2125
mp 2095 2105 2126
gen 2127
mp 12 2090 2128
intro 2129
+ 0 154
= 2131 154
imp 3 2132
all 2133
+ 0 0
= 2135 0
ind 3
add0 0
law 2138
mp 2136 2137 2139
+ 0 6
= 2141 1
s 2
s 2063
= 2144 154
refl 2143
law 2146
subst 2145 2 1 234 2147
addS 0 1
law 2149
subst 2142 2143 154 2148 2150
intro 2151
gen 2152
mp 2134 2140 2153
mp 4 2130 2154"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (n2 = (Nat.succ 0))) → (((n2 = (Nat.succ 0)) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (n2 = (Nat.succ 0))) ∧ ((n2 = (Nat.succ 0)) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))))))))) :=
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
