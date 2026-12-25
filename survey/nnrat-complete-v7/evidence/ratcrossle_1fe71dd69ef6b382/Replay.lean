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
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
* 10 2
v n2
= 11 12
v n3
* 14 2
= 15 4
v n5
+ 17 2
= 18 10
imp 19 6
all 20
imp 21 6
+ 14 2
= 23 12
imp 24 6
all 25
imp 26 6
imp 22 27
imp 27 22
imp 29 6
imp 28 30
imp 31 6
imp 16 32
imp 13 33
imp 9 34
all 35
all 36
all 37
all 38
all 39"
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
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 0 1
imp 163 83
s 0
= 8 165
imp 166 83
all 167
imp 168 83
imp 164 169
all 170
imp 97 83
= 11 20
imp 173 83
all 174
imp 175 83
imp 172 176
all 177
all 178
imp 93 83
= 149 8
imp 181 83
all 182
imp 183 83
imp 180 184
imp 97 185
all 186
all 187
= 10 20
imp 189 83
all 190
imp 191 83
imp 172 192
all 193
all 194
imp 184 83
imp 196 176
all 197
all 198
= 101 8
= 20 0
+ 101 20
= 202 11
imp 201 203
imp 200 204
all 205
all 206
all 207
all 208
+ 54 0
= 165 210
all 211
* 1 20
+ 213 0
= 8 214
imp 93 215
all 216
all 217
all 218
v n6
v n5
+ 220 221
= 222 20
+ 116 101
= 224 8
* 220 0
+ 226 116
* 221 0
+ 228 101
+ 227 229
+ 70 8
= 230 231
imp 225 232
imp 223 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
s 137
+ 242 0
= 243 69
imp 244 83
all 245
imp 246 83
s 101
+ 248 0
= 249 20
imp 250 83
all 251
imp 252 83
imp 247 253
all 254
all 255
all 256
s 116
+ 258 0
= 259 101
imp 260 83
all 261
imp 262 83
= 210 20
imp 264 83
all 265
imp 266 83
s 135
+ 268 0
= 269 137
imp 270 83
all 271
imp 272 83
imp 97 273
imp 267 274
imp 263 275
all 276
all 277
all 278
all 279
+ 221 0
= 281 116
imp 282 83
all 283
imp 284 83
imp 106 285
imp 285 106
hyp
= 149 101
imp 289 83
all 290
imp 291 83
imp 292 83
= 249 8
imp 294 83
all 295
imp 296 83
imp 297 83
= 11 101
imp 299 83
all 300
imp 301 83
imp 298 302
spec 198 8 288
spec 303 20 304
* 116 8
s 306
+ 307 0
* 221 8
= 308 309
imp 310 83
all 311
imp 312 83
= 259 221
imp 314 83
all 315
imp 316 83
= 11 221
imp 318 83
all 319
imp 320 83
s 221
+ 322 0
= 323 8
imp 324 83
all 325
imp 326 83
imp 327 83
imp 321 328
imp 176 196
all 330
s 21
+ 332 0
= 333 21
imp 334 83
all 335
imp 336 83
spec 161 11 288
+ 8 148
+ 339 0
= 340 21
imp 341 83
all 342
imp 343 83
= 333 339
imp 345 83
all 346
imp 347 83
s 202
+ 349 0
+ 20 248
= 350 351
imp 352 83
all 353
imp 354 83
+ 351 0
= 356 8
imp 357 83
all 358
imp 359 83
= 350 8
imp 361 83
all 362
imp 363 83
imp 360 364
imp 355 365
s 224
+ 367 0
= 368 20
imp 369 83
all 370
imp 371 83
= 368 8
imp 373 83
all 374
imp 375 83
imp 97 376
imp 372 377
all 378
+ 0 9
spec 114 12 288
spec 379 380 381
spec 366 11 382
+ 12 1
= 384 380
spec 346 1 288
+ 332 1
= 387 0
* 54 8
+ 389 54
+ 55 390
= 0 339
= 339 0
* 1 8
+ 394 1
+ 55 395
+ 51 390
+ 396 397
+ 395 390
= 399 390
+ 54 1
= 401 54
+ 213 1
* 54 20
+ 404 54
+ 403 405
= 406 405
+ 55 403
+ 51 405
+ 408 409
+ 55 405
= 410 411
imp 407 412
imp 402 413
* 1 101
+ 415 1
* 54 101
+ 417 54
+ 416 418
= 419 8
+ 55 416
+ 51 418
+ 421 422
+ 55 8
= 423 424
imp 420 425
imp 402 426
all 427
= 401 20
* 1 116
+ 430 1
* 54 116
+ 432 54
+ 431 433
= 434 8
+ 55 431
+ 51 433
+ 436 437
= 438 231
imp 435 439
imp 429 440
all 441
all 442
* 1 221
+ 444 1
+ 445 101
= 446 8
+ 55 445
+ 51 101
+ 448 449
= 450 231
imp 447 451
imp 429 452
all 453
all 454
all 455
+ 55 116
+ 457 449
= 458 231
imp 225 459
imp 429 460
all 461
all 462
all 463
all 464
+ 54 221
= 466 20
+ 457 229
= 468 231
imp 225 469
imp 467 470
all 471
all 472
all 473
all 474
all 475
spec 240 54 288
spec 476 1 477
spec 465 395 478
spec 456 390 479
spec 443 54 480
spec 428 390 481
spec 414 0 482
spec 3 54 288
mp 402 483 484
+ 1 54
= 486 54
+ 51 1
+ 55 54
+ 488 489
= 490 489
imp 487 491
imp 487 492
= 486 8
= 490 424
imp 494 495
imp 487 496
all 497
= 486 20
= 490 231
imp 494 500
imp 499 501
all 502
all 503
+ 1 101
= 505 8
+ 55 101
+ 488 507
= 508 231
imp 506 509
imp 499 510
all 511
all 512
all 513
+ 51 116
+ 515 507
= 516 231
imp 225 517
imp 499 518
all 519
all 520
all 521
all 522
+ 1 221
= 524 20
+ 515 229
= 526 231
imp 225 527
imp 525 528
all 529
all 530
all 531
all 532
all 533
spec 240 1 288
spec 534 54 535
spec 523 1 536
spec 514 54 537
spec 504 54 538
spec 498 54 539
spec 493 8 540
spec 6 54 288
mp 487 541 542
mp 487 543 542
mp 400 485 544
= 9 397
= 0 396
+ 389 403
= 8 548
= 148 0
+ 548 0
= 339 551
imp 550 552
imp 549 553
= 248 0
= 351 11
imp 555 556
imp 40 557
all 558
spec 208 0 288
spec 207 9 560
spec 559 396 561
spec 554 397 562
= 0 548
= 548 0
add0 0
law 566
+ 0 395
+ 8 403
= 569 11
= 403 0
+ 1 1
add0 1
law 573
= 403 2
spec 52 8 288
refl 395
law 577
subst 575 394 1 576 578
subst 571 572 1 574 579
refl 568
law 581
subst 570 395 1 580 582
+ 0 403
= 548 584
spec 56 0 288
refl 396
law 587
subst 585 55 0 586 588
subst 565 568 2 583 589
subst 565 2 0 567 590
subst 564 396 0 591 588
mp 547 563 592
+ 54 8
+ 54 20
= 595 0
+ 394 54
+ 51 597
+ 389 1
+ 51 599
+ 598 600
+ 597 599
= 602 390
= 572 1
+ 213 54
+ 404 1
+ 605 606
= 607 405
+ 51 605
+ 51 606
+ 609 610
= 611 409
imp 608 612
imp 604 613
+ 415 54
+ 417 1
+ 615 616
= 617 8
+ 51 615
+ 51 616
+ 619 620
+ 51 8
= 621 622
imp 618 623
imp 604 624
all 625
= 572 20
+ 430 54
+ 432 1
+ 628 629
= 630 8
+ 51 628
+ 51 629
+ 632 633
= 634 231
imp 631 635
imp 627 636
all 637
all 638
+ 444 54
+ 640 101
= 641 8
+ 51 640
+ 643 449
= 644 231
imp 642 645
imp 627 646
all 647
all 648
all 649
+ 515 449
= 651 231
imp 225 652
imp 627 653
all 654
all 655
all 656
all 657
spec 534 1 535
spec 658 597 659
spec 650 599 660
spec 639 1 661
spec 626 390 662
spec 614 0 663
spec 3 1 288
mp 604 664 665
+ 51 54
+ 55 1
+ 667 668
= 669 489
imp 402 670
imp 487 671
= 401 8
= 669 424
imp 673 674
imp 487 675
all 676
= 669 231
imp 673 678
imp 499 679
all 680
all 681
+ 54 101
= 683 8
+ 667 507
= 685 231
imp 684 686
imp 499 687
all 688
all 689
all 690
spec 523 54 536
spec 691 1 692
spec 682 54 693
spec 677 54 694
spec 672 8 695
mp 487 696 542
mp 402 697 484
mp 603 666 698
= 8 600
= 54 598
+ 394 605
= 54 702
+ 702 0
= 595 704
imp 201 705
imp 703 706
= 54 8
= 101 0
= 683 11
imp 709 710
imp 708 711
all 712
= 595 11
imp 201 714
imp 708 715
all 716
all 717
spec 208 54 288
spec 718 8 719
spec 713 598 720
spec 707 600 721
= 54 597
= 54 0
+ 394 0
= 54 725
imp 724 726
spec 218 0 288
spec 217 54 728
spec 727 597 729
= 54 54
= 54 214
imp 724 732
+ 415 0
= 8 734
imp 93 735
all 736
spec 218 8 288
spec 737 54 738
spec 733 54 739
refl 54
law 741
mp 731 740 742
mp 723 730 743
mp 701 722 744
+ 394 606
= 0 746
= 746 0
+ 1 8
spec 6 8 288
+ 1 599
+ 1 606
= 752 5
= 606 0
+ 8 1
add0 8
law 756
= 606 2
spec 56 8 288
refl 599
law 760
subst 758 389 8 759 761
subst 754 755 8 757 762
refl 751
law 764
subst 753 599 8 763 765
+ 0 606
= 746 767
spec 52 0 288
refl 600
law 770
subst 768 51 1 769 771
subst 748 751 749 766 772
subst 748 749 8 750 773
subst 747 600 8 774 771
mp 700 745 775
subst 596 601 397 699 776
spec 211 8 288
subst 550 594 397 777 778
mp 546 593 779
subst 393 398 391 545 780
refl 380
law 782
subst 392 380 391 781 783
+ 51 395
+ 391 785
+ 390 395
= 787 390
+ 405 403
= 789 405
+ 51 403
+ 411 791
= 792 411
imp 790 793
imp 402 794
+ 418 416
= 796 8
+ 55 418
+ 51 416
+ 798 799
= 800 424
imp 797 801
imp 402 802
all 803
+ 433 431
= 805 8
+ 55 433
+ 51 431
+ 807 808
= 809 231
imp 806 810
imp 429 811
all 812
all 813
* 54 221
+ 815 54
+ 816 101
= 817 8
+ 55 816
+ 819 449
= 820 231
imp 818 821
imp 429 822
all 823
all 824
all 825
spec 465 390 478
spec 826 395 827
spec 814 54 828
spec 804 390 829
spec 795 0 830
mp 402 831 484
+ 489 488
= 833 489
imp 402 834
imp 402 835
= 833 424
imp 673 837
imp 402 838
all 839
= 833 231
imp 673 841
imp 429 842
all 843
all 844
+ 489 449
= 846 231
imp 684 847
imp 429 848
all 849
all 850
all 851
spec 465 54 478
spec 852 1 853
spec 845 54 854
spec 840 54 855
spec 836 8 856
mp 402 857 484
mp 402 858 484
mp 788 832 859
= 1 785
= 12 391
+ 389 405
= 332 863
= 1 0
+ 863 0
= 387 866
imp 865 867
imp 864 868
= 349 8
+ 349 1
= 871 11
imp 865 872
imp 870 873
all 874
= 367 8
+ 367 20
= 877 11
imp 201 878
imp 876 879
all 880
all 881
spec 208 12 288
spec 882 1 883
spec 875 391 884
spec 869 785 885
= 332 0
+ 54 11
+ 54 21
= 889 0
+ 55 599
+ 598 891
+ 55 606
+ 609 893
= 894 411
imp 608 895
imp 487 896
+ 55 616
+ 619 898
= 899 424
imp 618 900
imp 487 901
all 902
+ 55 629
+ 632 904
= 905 231
imp 631 906
imp 499 907
all 908
all 909
+ 643 507
= 911 231
imp 642 912
imp 499 913
all 914
all 915
all 916
spec 523 597 536
spec 917 599 918
spec 910 54 919
spec 903 390 920
spec 897 0 921
mp 487 922 542
mp 603 923 698
= 11 891
= 21 0
= 889 704
imp 926 927
imp 703 928
= 202 0
+ 54 202
= 931 11
imp 930 932
imp 708 933
all 934
spec 718 11 719
spec 935 598 936
spec 929 891 937
mp 701 938 744
+ 600 396
+ 599 395
= 941 599
+ 606 403
= 943 606
+ 610 408
= 945 893
imp 944 946
imp 487 947
+ 616 416
= 949 8
+ 620 421
= 951 424
imp 950 952
imp 487 953
all 954
+ 629 431
= 956 8
+ 633 436
= 958 231
imp 957 959
imp 499 960
all 961
all 962
+ 815 1
+ 964 101
= 965 8
+ 51 964
+ 967 507
= 968 231
imp 966 969
imp 499 970
all 971
all 972
all 973
spec 523 599 536
spec 974 395 975
spec 963 54 976
spec 955 599 977
spec 948 0 978
mp 487 979 542
+ 668 488
= 981 668
imp 604 982
imp 402 983
= 572 8
= 981 424
imp 985 986
imp 402 987
all 988
= 981 231
imp 985 990
imp 429 991
all 992
all 993
+ 668 449
= 995 231
imp 506 996
imp 429 997
all 998
all 999
all 1000
spec 465 1 478
spec 1001 1 1002
spec 994 54 1003
spec 989 1 1004
spec 984 8 1005
mp 402 1006 484
mp 604 1007 665
mp 942 980 1008
= 20 746
+ 746 0
= 21 1011
imp 93 1012
imp 1010 1013
= 116 8
= 122 11
imp 201 1016
imp 1015 1017
all 1018
all 1019
spec 208 8 288
spec 1020 0 1021
spec 206 600 1022
spec 1014 396 1023
mp 700 1024 775
mp 547 1025 592
subst 926 940 891 1009 1026
mp 925 939 1027
subst 890 892 391 924 1028
spec 211 11 288
subst 887 888 391 1029 1030
mp 862 886 1031
= 1 395
= 1 725
imp 865 1034
spec 217 1 728
spec 1035 395 1036
= 1 1
= 1 214
imp 865 1039
spec 737 1 738
spec 1040 1 1041
refl 1
law 1043
mp 1038 1042 1044
mp 1033 1037 1045
mp 861 1032 1046
subst 388 786 391 860 1047
subst 388 391 380 784 1048
mp 385 386 1049
intro 1050
mp 348 383 1051
= 28 101
imp 1053 83
all 1054
imp 1055 83
= 356 124
imp 1057 83
all 1058
imp 1059 83
imp 297 1060
imp 1056 1061
= 102 116
imp 1063 83
all 1064
imp 1065 83
+ 202 0
+ 116 8
= 1067 1068
imp 1069 83
all 1070
imp 1071 83
imp 97 1072
imp 1066 1073
all 1074
spec 133 0 288
spec 132 8 1076
spec 1075 9 1077
spec 1062 0 1078
mp 176 1079 288
mp 184 1080 288
mp 344 1052 1081
mp 337 338 1082
intro 1083
intro 1084
gen 1085
gen 1086
spec 331 101 1087
spec 329 116 1088
mp 285 1089 288
mp 317 1090 288
intro 1091
s 309
+ 1093 0
* 220 8
= 1094 1095
imp 1096 83
all 1097
imp 1098 83
= 323 220
imp 1100 83
all 1101
imp 1102 83
imp 1099 1103
s 1095
+ 1105 0
= 1106 69
imp 1107 83
all 1108
imp 1109 83
s 220
+ 1111 0
= 1112 20
imp 1113 83
all 1114
imp 1115 83
imp 1110 1116
all 1117
spec 256 101 288
spec 1118 116 1119
spec 1104 0 1120
mp 313 1121 288
mp 317 1092 1122
intro 1123
* 101 0
= 1125 8
* 116 0
= 1127 20
= 0 101
= 306 20
= 249 116
imp 1131 83
all 1132
imp 1133 83
* 221 20
s 1135
+ 1136 0
= 1137 8
imp 1138 83
all 1139
imp 1140 83
imp 1134 1141
imp 1130 1142
imp 1129 1143
= 0 8
= 1135 101
= 259 20
imp 1147 83
all 1148
imp 1149 83
* 220 101
s 1151
+ 1152 0
= 1153 8
imp 1154 83
all 1155
imp 1156 83
imp 1150 1157
imp 1146 1158
imp 1145 1159
all 1160
= 20 116
= 323 20
imp 1163 83
all 1164
imp 1165 83
imp 1166 297
imp 1162 1167
imp 1145 1168
all 1169
all 1170
= 20 101
imp 1150 297
imp 1172 1173
imp 1145 1174
all 1175
all 1176
all 1177
imp 302 83
spec 194 0 288
spec 193 20 1180
+ 8 116
+ 1182 20
+ 1183 101
s 1184
+ 1185 0
= 1186 1184
imp 1187 83
all 1188
imp 1189 83
+ 0 101
+ 1191 8
+ 1192 20
spec 161 1193 288
+ 20 101
+ 1195 258
+ 1196 8
+ 1197 0
= 1198 1184
imp 1199 83
all 1200
imp 1201 83
= 1186 1197
imp 1203 83
all 1204
imp 1205 83
+ 20 221
+ 1207 101
+ 1208 116
s 1209
+ 1210 0
+ 101 116
+ 1212 322
+ 1213 20
= 1211 1214
imp 1215 83
all 1216
imp 1217 83
+ 1214 0
= 1219 8
imp 1220 83
all 1221
imp 1222 83
= 1211 8
imp 1224 83
all 1225
imp 1226 83
imp 1223 1227
imp 1218 1228
+ 101 220
+ 1230 116
+ 1231 221
s 1232
+ 1233 0
= 1234 20
imp 1235 83
all 1236
imp 1237 83
= 1234 8
imp 1239 83
all 1240
imp 1241 83
imp 97 1242
imp 1238 1243
all 1244
+ 8 20
+ 1246 248
+ 1247 0
s 1193
spec 114 1249 288
spec 1245 1248 1250
spec 1229 1193 1251
+ 1249 1
= 1253 1248
spec 1204 1 288
+ 1185 1
= 1256 0
+ 404 418
+ 389 1258
+ 55 1259
= 0 1197
= 1197 0
+ 51 1259
+ 213 416
+ 394 1264
+ 55 1265
+ 1263 1266
+ 1259 1265
= 1268 1259
+ 417 433
+ 404 1270
+ 415 431
+ 213 1272
+ 1271 1273
= 1274 1271
+ 51 1271
+ 55 1273
+ 1276 1277
+ 55 1271
= 1278 1279
imp 1275 1280
imp 487 1281
+ 432 816
+ 417 1283
+ 430 445
+ 415 1285
+ 1284 1286
= 1287 8
+ 51 1284
+ 55 1286
+ 1289 1290
= 1291 424
imp 1288 1292
imp 487 1293
all 1294
* 54 220
+ 1296 54
+ 815 1297
+ 432 1298
* 1 220
+ 1300 1
+ 444 1301
+ 430 1302
+ 1299 1303
= 1304 8
+ 51 1299
+ 55 1303
+ 1306 1307
= 1308 231
imp 1305 1309
imp 499 1310
all 1311
all 1312
v n7
* 54 1314
+ 1315 54
+ 1296 1316
+ 815 1317
+ 1318 101
= 1319 8
+ 51 1318
+ 1321 507
= 1322 231
imp 1320 1323
imp 499 1324
all 1325
all 1326
all 1327
spec 523 1259 536
spec 1328 1265 1329
spec 1313 54 1330
spec 1295 1259 1331
spec 1282 0 1332
mp 487 1333 542
+ 1258 1264
= 1335 1258
+ 1270 1272
= 1337 1270
+ 55 1270
+ 51 1272
+ 1339 1340
= 1341 1339
imp 1338 1342
imp 402 1343
+ 1283 1285
= 1345 8
+ 55 1283
+ 51 1285
+ 1347 1348
= 1349 424
imp 1346 1350
imp 402 1351
all 1352
+ 1298 1302
= 1354 8
+ 55 1298
+ 51 1302
+ 1356 1357
= 1358 231
imp 1355 1359
imp 429 1360
all 1361
all 1362
+ 1317 101
= 1364 8
+ 55 1317
+ 1366 449
= 1367 231
imp 1365 1368
imp 429 1369
all 1370
all 1371
all 1372
spec 465 1258 478
spec 1373 1264 1374
spec 1363 54 1375
spec 1353 1258 1376
spec 1344 8 1377
mp 402 1378 484
= 796 418
= 805 433
= 809 807
imp 1381 1382
imp 402 1383
+ 816 445
= 1385 8
+ 51 445
+ 819 1387
= 1388 424
imp 1386 1389
imp 402 1390
all 1391
+ 1297 1301
= 1393 8
+ 55 1297
+ 51 1301
+ 1395 1396
= 1397 231
imp 1394 1398
imp 429 1399
all 1400
all 1401
+ 1316 101
= 1403 8
+ 55 1316
+ 1405 449
= 1406 231
imp 1404 1407
imp 429 1408
all 1409
all 1410
all 1411
spec 465 418 478
spec 1412 416 1413
spec 1402 54 1414
spec 1392 418 1415
spec 1384 20 1416
mp 402 1417 484
spec 836 101 856
mp 402 1419 484
mp 402 1420 484
mp 1380 1418 1421
mp 1336 1379 1422
mp 1269 1334 1423
= 0 1266
= 1247 1263
+ 394 1271
= 1196 1427
+ 1427 0
= 1197 1429
imp 93 1430
imp 1428 1431
= 1213 8
= 1214 11
imp 201 1434
imp 1433 1435
all 1436
+ 116 221
+ 1438 1111
= 1439 8
+ 1439 20
= 1441 11
imp 201 1442
imp 1440 1443
all 1444
all 1445
spec 208 1247 288
spec 1446 0 1447
spec 1437 1263 1448
spec 1432 1266 1449
= 1196 0
+ 404 416
+ 389 1452
+ 51 1453
+ 213 418
+ 394 1455
+ 51 1456
+ 1454 1457
+ 1453 1456
= 1459 1259
+ 417 431
+ 404 1461
+ 415 433
+ 213 1463
+ 1462 1464
= 1465 1271
+ 51 1462
+ 51 1464
+ 1467 1468
= 1469 1276
imp 1466 1470
imp 604 1471
+ 432 445
+ 417 1473
+ 430 816
+ 415 1475
+ 1474 1476
= 1477 8
+ 51 1474
+ 51 1476
+ 1479 1480
= 1481 622
imp 1478 1482
imp 604 1483
all 1484
+ 815 1301
+ 432 1486
+ 444 1297
+ 430 1488
+ 1487 1489
= 1490 8
+ 51 1487
+ 51 1489
+ 1492 1493
= 1494 231
imp 1491 1495
imp 627 1496
all 1497
all 1498
* 1 1314
+ 1500 1
+ 1296 1501
+ 815 1502
+ 1503 101
= 1504 8
+ 51 1503
+ 1506 449
= 1507 231
imp 1505 1508
imp 627 1509
all 1510
all 1511
all 1512
spec 658 1453 659
spec 1513 1456 1514
spec 1499 1 1515
spec 1485 1259 1516
spec 1472 0 1517
mp 604 1518 665
+ 1452 1455
= 1520 1258
+ 1461 1463
= 1522 1270
+ 55 1461
+ 51 1463
+ 1524 1525
= 1526 1339
imp 1523 1527
imp 402 1528
+ 1473 1475
= 1530 8
+ 55 1473
+ 51 1475
+ 1532 1533
= 1534 424
imp 1531 1535
imp 402 1536
all 1537
+ 1486 1488
= 1539 8
+ 55 1486
+ 51 1488
+ 1541 1542
= 1543 231
imp 1540 1544
imp 429 1545
all 1546
all 1547
+ 1502 101
= 1549 8
+ 55 1502
+ 1551 449
= 1552 231
imp 1550 1553
imp 429 1554
all 1555
all 1556
all 1557
spec 465 1452 478
spec 1558 1455 1559
spec 1548 54 1560
spec 1538 1258 1561
spec 1529 8 1562
mp 402 1563 484
= 419 418
= 434 433
= 438 807
imp 1566 1567
imp 402 1568
+ 445 816
= 1570 8
+ 51 816
+ 448 1572
= 1573 424
imp 1571 1574
imp 402 1575
all 1576
+ 1301 1297
= 1578 8
+ 55 1301
+ 51 1297
+ 1580 1581
= 1582 231
imp 1579 1583
imp 429 1584
all 1585
all 1586
+ 1501 101
= 1588 8
+ 55 1501
+ 1590 449
= 1591 231
imp 1589 1592
imp 429 1593
all 1594
all 1595
all 1596
spec 465 416 478
spec 1597 418 1598
spec 1587 54 1599
spec 1577 418 1600
spec 1569 20 1601
mp 402 1602 484
spec 493 101 540
mp 487 1604 542
mp 487 1605 542
mp 1565 1603 1606
mp 1521 1564 1607
mp 1460 1519 1608
= 248 1457
= 1246 1454
+ 394 1462
= 1195 1612
= 258 0
+ 1612 0
= 1196 1615
imp 1614 1616
imp 1613 1617
= 1212 8
= 322 0
= 1213 11
imp 1620 1621
imp 1619 1622
all 1623
= 1438 8
+ 1438 20
= 1626 11
imp 201 1627
imp 1625 1628
all 1629
all 1630
spec 208 1246 288
spec 1631 248 1632
spec 1624 1454 1633
spec 1618 1457 1634
= 1195 0
+ 389 1264
+ 51 1637
+ 394 1452
+ 51 1639
+ 1638 1640
+ 1637 1639
= 1642 1453
+ 404 1272
+ 213 1461
+ 1644 1645
= 1646 1462
+ 51 1644
+ 51 1645
+ 1648 1649
= 1650 1467
imp 1647 1651
imp 604 1652
+ 417 1285
+ 415 1473
+ 1654 1655
= 1656 8
+ 51 1654
+ 51 1655
+ 1658 1659
= 1660 622
imp 1657 1661
imp 604 1662
all 1663
+ 432 1302
+ 430 1486
+ 1665 1666
= 1667 8
+ 51 1665
+ 51 1666
+ 1669 1670
= 1671 231
imp 1668 1672
imp 627 1673
all 1674
all 1675
+ 1300 1501
+ 815 1677
+ 1678 101
= 1679 8
+ 51 1678
+ 1681 449
= 1682 231
imp 1680 1683
imp 627 1684
all 1685
all 1686
all 1687
spec 658 1637 659
spec 1688 1639 1689
spec 1676 1 1690
spec 1664 1453 1691
spec 1653 0 1692
mp 604 1693 665
+ 1264 1452
= 1695 1452
+ 1272 1461
= 1697 1461
+ 55 1272
+ 51 1461
+ 1699 1700
= 1701 1524
imp 1698 1702
imp 402 1703
+ 1285 1473
= 1705 8
+ 55 1285
+ 51 1473
+ 1707 1708
= 1709 424
imp 1706 1710
imp 402 1711
all 1712
+ 1302 1486
= 1714 8
+ 55 1302
+ 51 1486
+ 1716 1717
= 1718 231
imp 1715 1719
imp 429 1720
all 1721
all 1722
+ 1677 101
= 1724 8
+ 55 1677
+ 1726 449
= 1727 231
imp 1725 1728
imp 429 1729
all 1730
all 1731
all 1732
spec 465 1264 478
spec 1733 1452 1734
spec 1723 54 1735
spec 1713 1452 1736
spec 1704 8 1737
mp 402 1738 484
+ 416 416
= 1740 416
+ 431 431
= 1742 431
+ 808 436
= 1744 436
imp 1743 1745
imp 487 1746
+ 445 445
= 1748 8
+ 1387 448
= 1750 424
imp 1749 1751
imp 487 1752
all 1753
+ 1301 1301
= 1755 8
+ 1396 1580
= 1757 231
imp 1756 1758
imp 499 1759
all 1760
all 1761
+ 51 1501
+ 1763 507
= 1764 231
imp 1589 1765
imp 499 1766
all 1767
all 1768
all 1769
spec 523 416 536
spec 1770 416 1771
spec 1762 54 1772
spec 1754 416 1773
spec 1747 20 1774
mp 487 1775 542
+ 488 488
= 1777 488
imp 604 1778
imp 604 1779
= 1777 622
imp 985 1781
imp 604 1782
all 1783
= 1777 231
imp 985 1785
imp 627 1786
all 1787
all 1788
+ 488 449
= 1790 231
imp 506 1791
imp 627 1792
all 1793
all 1794
all 1795
spec 658 1 659
spec 1796 1 1797
spec 1789 1 1798
spec 1784 1 1799
spec 1780 101 1800
mp 604 1801 665
mp 604 1802 665
mp 1741 1776 1803
mp 1696 1739 1804
mp 1643 1694 1805
= 20 1640
= 8 1638
+ 394 1644
= 20 1809
+ 1809 0
= 1195 1811
imp 709 1812
imp 1810 1813
= 116 0
= 1212 11
imp 1815 1816
imp 200 1817
all 1818
spec 1020 20 1021
spec 1819 1638 1820
spec 1814 1640 1821
= 0 1809
= 1809 0
+ 1 1637
+ 1 1644
= 1826 5
= 1644 0
+ 8 1264
+ 20 1272
= 1830 28
= 1272 0
+ 1 416
+ 1 431
= 1834 5
= 431 0
= 431 2
spec 52 101 288
refl 416
law 1839
subst 1837 415 1 1838 1840
subst 1836 572 1 574 1841
refl 1833
law 1843
subst 1835 416 1 1842 1844
+ 0 431
= 1272 1846
spec 52 20 288
refl 1264
law 1849
subst 1847 213 1 1848 1850
subst 1832 1833 572 1845 1851
subst 1832 572 1 574 1852
refl 1829
law 1854
subst 1831 1264 1 1853 1855
+ 0 1272
= 1644 1857
refl 1637
law 1859
subst 1858 389 8 759 1860
subst 1828 1829 755 1856 1861
subst 1828 755 8 757 1862
refl 1825
law 1864
subst 1827 1637 8 1863 1865
+ 0 1644
= 1809 1867
refl 1638
law 1869
subst 1868 51 1 769 1870
subst 1824 1825 749 1866 1871
subst 1824 749 8 750 1872
subst 1823 1638 8 1873 1870
mp 1808 1822 1874
+ 394 1645
= 0 1876
= 1876 0
+ 1 20
spec 6 20 288
+ 1 1639
+ 1 1645
= 1882 5
= 1645 0
+ 1 1452
+ 1 1461
= 1886 5
= 1461 0
+ 20 1
add0 20
law 1890
+ 20 416
+ 101 431
= 1893 102
refl 1892
law 1895
subst 1894 416 1 1842 1896
= 1461 1846
spec 56 20 288
refl 1452
law 1900
subst 1898 404 20 1899 1901
subst 1888 1892 1889 1897 1902
subst 1888 1889 20 1891 1903
refl 1885
law 1905
subst 1887 1452 20 1904 1906
+ 0 1461
= 1645 1908
refl 1639
law 1910
subst 1909 394 1 576 1911
subst 1884 1885 1879 1907 1912
subst 1884 1879 20 1880 1913
refl 1881
law 1915
subst 1883 1639 20 1914 1916
+ 0 1645
= 1876 1918
refl 1640
law 1920
subst 1919 51 1 769 1921
subst 1878 1881 1879 1917 1922
subst 1878 1879 20 1880 1923
subst 1877 1640 20 1924 1921
mp 1807 1875 1925
subst 1636 1641 1454 1806 1926
mp 1611 1635 1927
+ 54 116
= 1929 0
+ 213 615
+ 394 1931
+ 51 1932
+ 213 616
+ 394 1934
+ 51 1935
+ 1933 1936
+ 1932 1935
= 1938 1456
+ 415 628
+ 213 1940
+ 415 629
+ 213 1942
+ 1941 1943
= 1944 1464
+ 51 1941
+ 51 1943
+ 1946 1947
= 1948 1468
imp 1945 1949
imp 604 1950
+ 430 640
+ 415 1952
+ 430 964
+ 415 1954
+ 1953 1955
= 1956 8
+ 51 1953
+ 51 1955
+ 1958 1959
= 1960 622
imp 1957 1961
imp 604 1962
all 1963
+ 1300 54
+ 444 1965
+ 430 1966
+ 1296 1
+ 444 1968
+ 430 1969
+ 1967 1970
= 1971 8
+ 51 1967
+ 51 1970
+ 1973 1974
= 1975 231
imp 1972 1976
imp 627 1977
all 1978
all 1979
+ 1500 54
+ 1300 1981
+ 444 1982
+ 1983 101
= 1984 8
+ 51 1983
+ 1986 449
= 1987 231
imp 1985 1988
imp 627 1989
all 1990
all 1991
all 1992
spec 658 1932 659
spec 1993 1935 1994
spec 1980 1 1995
spec 1964 1456 1996
spec 1951 0 1997
mp 604 1998 665
+ 1931 1934
= 2000 1455
+ 1940 1942
= 2002 1463
+ 51 1940
+ 51 1942
+ 2004 2005
= 2006 1525
imp 2003 2007
imp 604 2008
+ 1952 1954
= 2010 8
+ 51 1952
+ 51 1954
+ 2012 2013
= 2014 622
imp 2011 2015
imp 604 2016
all 2017
+ 1966 1969
= 2019 8
+ 51 1966
+ 51 1969
+ 2021 2022
= 2023 231
imp 2020 2024
imp 627 2025
all 2026
all 2027
+ 1982 101
= 2029 8
+ 51 1982
+ 2031 449
= 2032 231
imp 2030 2033
imp 627 2034
all 2035
all 2036
all 2037
spec 658 1931 659
spec 2038 1934 2039
spec 2028 1 2040
spec 2018 1455 2041
spec 2009 8 2042
mp 604 2043 665
= 617 418
= 630 433
= 634 437
imp 2046 2047
imp 604 2048
+ 640 964
= 2050 8
+ 643 967
= 2052 622
imp 2051 2053
imp 604 2054
all 2055
+ 1965 1968
= 2057 8
+ 51 1965
+ 51 1968
+ 2059 2060
= 2061 231
imp 2058 2062
imp 627 2063
all 2064
all 2065
+ 1981 101
= 2067 8
+ 51 1981
+ 2069 449
= 2070 231
imp 2068 2071
imp 627 2072
all 2073
all 2074
all 2075
spec 658 615 659
spec 2076 616 2077
spec 2066 1 2078
spec 2056 418 2079
spec 2049 20 2080
mp 604 2081 665
spec 672 101 695
mp 487 2083 542
mp 402 2084 484
mp 2045 2082 2085
mp 2001 2044 2086
mp 1939 1999 2087
= 101 1936
= 54 1933
+ 394 1941
= 54 2091
+ 2091 0
= 1929 2093
imp 1815 2094
imp 2092 2095
= 221 0
= 466 11
imp 2097 2098
imp 708 2099
all 2100
spec 718 101 719
spec 2101 1933 2102
spec 2096 1936 2103
= 54 1932
spec 727 1932 729
= 54 1931
spec 733 1931 739
= 54 615
= 54 734
imp 724 2110
+ 430 0
= 8 2112
imp 93 2113
all 2114
spec 218 20 288
spec 2115 54 2116
spec 2111 615 2117
= 54 2112
imp 724 2119
+ 444 0
= 8 2121
imp 93 2122
all 2123
spec 218 101 288
spec 2124 54 2125
spec 2120 54 2126
mp 731 2127 742
mp 2109 2118 2128
mp 2107 2108 2129
mp 2105 2106 2130
mp 2090 2104 2131
+ 394 1943
= 0 2133
= 2133 0
spec 6 101 288
+ 1 1935
+ 1 1943
= 2138 5
= 1943 0
+ 1 1934
+ 1 1942
= 2142 5
= 1942 0
+ 1 616
+ 1 629
= 2146 5
= 629 0
+ 101 1
add0 101
law 2150
= 629 2
spec 56 101 288
refl 616
law 2154
subst 2152 417 101 2153 2155
subst 2148 2149 101 2151 2156
refl 2145
law 2158
subst 2147 616 101 2157 2159
+ 0 629
= 1942 2161
refl 1934
law 2163
subst 2162 213 1 1848 2164
subst 2144 2145 505 2160 2165
subst 2144 505 101 2136 2166
refl 2141
law 2168
subst 2143 1934 101 2167 2169
+ 0 1942
= 1943 2171
refl 1935
law 2173
subst 2172 394 1 576 2174
subst 2140 2141 505 2170 2175
subst 2140 505 101 2136 2176
refl 2137
law 2178
subst 2139 1935 101 2177 2179
+ 0 1943
= 2133 2181
refl 1936
law 2183
subst 2182 51 1 769 2184
subst 2135 2137 505 2180 2185
subst 2135 505 101 2136 2186
subst 2134 1936 101 2187 2184
mp 2089 2132 2188
subst 1930 1937 1457 2088 2189
spec 211 101 288
subst 1614 683 1457 2190 2191
mp 1610 1928 2192
subst 1451 1458 1263 1609 2193
mp 1426 1450 2194
+ 389 1273
= 0 2196
= 2196 0
+ 0 1265
+ 8 1273
= 2200 11
= 1273 0
+ 1 1264
+ 1 1272
= 2204 5
refl 2203
law 2206
subst 2205 1264 1 1853 2207
= 1273 1857
refl 1265
law 2210
subst 2209 394 1 576 2211
subst 2202 2203 572 2208 2212
subst 2202 572 1 574 2213
refl 2199
law 2215
subst 2201 1265 1 2214 2216
+ 0 1273
= 2196 2218
refl 1266
law 2220
subst 2219 55 0 586 2221
subst 2198 2199 2 2217 2222
subst 2198 2 0 567 2223
subst 2197 1266 0 2224 2221
mp 1425 2195 2225
subst 1262 1267 1260 1424 2226
refl 1248
law 2228
subst 1261 1248 1260 2227 2229
+ 51 1265
+ 1260 2231
+ 51 1273
+ 1279 2233
= 2234 1279
imp 1275 2235
imp 402 2236
+ 55 1284
+ 51 1286
+ 2238 2239
= 2240 424
imp 1288 2241
imp 402 2242
all 2243
+ 55 1299
+ 51 1303
+ 2245 2246
= 2247 231
imp 1305 2248
imp 429 2249
all 2250
all 2251
+ 55 1318
+ 2253 449
= 2254 231
imp 1320 2255
imp 429 2256
all 2257
all 2258
all 2259
spec 465 1259 478
spec 2260 1265 2261
spec 2252 54 2262
spec 2244 1259 2263
spec 2237 0 2264
mp 402 2265 484
mp 1269 2266 1423
= 1 2231
= 1249 1260
+ 389 1271
= 1185 2270
+ 2270 0
= 1256 2272
imp 865 2273
imp 2271 2274
= 1210 8
+ 1210 1
= 2277 11
imp 865 2278
imp 2276 2279
all 2280
= 1233 8
+ 1233 20
= 2283 11
imp 201 2284
imp 2282 2285
all 2286
all 2287
spec 208 1249 288
spec 2288 1 2289
spec 2281 1260 2290
spec 2275 2231 2291
= 1185 0
+ 54 1193
+ 54 1184
= 2295 0
+ 404 616
+ 389 2297
+ 55 2298
+ 1933 2299
+ 1932 2298
= 2301 1259
+ 417 629
+ 404 2303
+ 1941 2304
= 2305 1271
+ 55 2304
+ 1946 2307
= 2308 1279
imp 2306 2309
imp 487 2310
+ 432 964
+ 417 2312
+ 1953 2313
= 2314 8
+ 55 2313
+ 1958 2316
= 2317 424
imp 2315 2318
imp 487 2319
all 2320
+ 815 1968
+ 432 2322
+ 1967 2323
= 2324 8
+ 55 2323
+ 1973 2326
= 2327 231
imp 2325 2328
imp 499 2329
all 2330
all 2331
+ 1986 507
= 2333 231
imp 1985 2334
imp 499 2335
all 2336
all 2337
all 2338
spec 523 1932 536
spec 2339 2298 2340
spec 2332 54 2341
spec 2321 1259 2342
spec 2311 0 2343
mp 487 2344 542
+ 1931 2297
= 2346 1258
+ 1940 2303
= 2348 1270
+ 55 2303
+ 2004 2350
= 2351 1339
imp 2349 2352
imp 487 2353
+ 1952 2312
= 2355 8
+ 55 2312
+ 2012 2357
= 2358 424
imp 2356 2359
imp 487 2360
all 2361
+ 1966 2322
= 2363 8
+ 55 2322
+ 2021 2365
= 2366 231
imp 2364 2367
imp 499 2368
all 2369
all 2370
+ 2031 507
= 2372 231
imp 2030 2373
imp 499 2374
all 2375
all 2376
all 2377
spec 523 1931 536
spec 2378 2297 2379
spec 2371 54 2380
spec 2362 1258 2381
spec 2354 8 2382
mp 487 2383 542
= 905 807
imp 2046 2385
imp 487 2386
+ 55 964
+ 643 2388
= 2389 424
imp 2051 2390
imp 487 2391
all 2392
+ 55 1968
+ 2059 2394
= 2395 231
imp 2058 2396
imp 499 2397
all 2398
all 2399
+ 2069 507
= 2401 231
imp 2068 2402
imp 499 2403
all 2404
all 2405
all 2406
spec 523 615 536
spec 2407 616 2408
spec 2400 54 2409
spec 2393 418 2410
spec 2387 20 2411
mp 487 2412 542
mp 2045 2413 2085
mp 2347 2384 2414
mp 2302 2345 2415
= 1193 2299
= 1184 0
= 2295 2093
imp 2418 2419
imp 2092 2420
= 1209 0
+ 54 1209
= 2423 11
imp 2422 2424
imp 708 2425
all 2426
spec 718 1193 719
spec 2427 1933 2428
spec 2421 2299 2429
mp 2090 2430 2131
+ 389 1934
+ 55 2432
+ 2433 1640
+ 2432 1639
= 2435 2298
+ 404 1942
+ 2437 1645
= 2438 2304
+ 55 2437
+ 2440 1649
= 2441 2307
imp 2439 2442
imp 402 2443
+ 417 1954
+ 2445 1655
= 2446 8
+ 55 2445
+ 2448 1659
= 2449 424
imp 2447 2450
imp 402 2451
all 2452
+ 432 1969
+ 2454 1666
= 2455 8
+ 55 2454
+ 2457 1670
= 2458 231
imp 2456 2459
imp 429 2460
all 2461
all 2462
+ 1315 1
+ 1300 2464
+ 815 2465
+ 2466 101
= 2467 8
+ 55 2466
+ 2469 449
= 2470 231
imp 2468 2471
imp 429 2472
all 2473
all 2474
all 2475
spec 465 2432 478
spec 2476 1639 2477
spec 2463 54 2478
spec 2453 2298 2479
spec 2444 0 2480
mp 402 2481 484
+ 1934 1452
= 2483 2297
+ 1942 1461
= 2485 2303
+ 55 1942
+ 2487 1700
= 2488 2350
imp 2486 2489
imp 402 2490
+ 1954 1473
= 2492 8
+ 55 1954
+ 2494 1708
= 2495 424
imp 2493 2496
imp 402 2497
all 2498
+ 1969 1486
= 2500 8
+ 55 1969
+ 2502 1717
= 2503 231
imp 2501 2504
imp 429 2505
all 2506
all 2507
+ 2465 101
= 2509 8
+ 55 2465
+ 2511 449
= 2512 231
imp 2510 2513
imp 429 2514
all 2515
all 2516
all 2517
spec 465 1934 478
spec 2518 1452 2519
spec 2508 54 2520
spec 2499 2297 2521
spec 2491 8 2522
mp 402 2523 484
= 949 616
= 956 629
= 958 904
imp 2526 2527
imp 487 2528
+ 964 445
= 2530 8
+ 967 448
= 2532 424
imp 2531 2533
imp 487 2534
all 2535
+ 1968 1301
= 2537 8
+ 2060 1580
= 2539 231
imp 2538 2540
imp 499 2541
all 2542
all 2543
+ 2464 101
= 2545 8
+ 51 2464
+ 2547 507
= 2548 231
imp 2546 2549
imp 499 2550
all 2551
all 2552
all 2553
spec 523 616 536
spec 2554 416 2555
spec 2544 54 2556
spec 2536 616 2557
spec 2529 20 2558
mp 487 2559 542
spec 984 101 1005
mp 402 2561 484
mp 604 2562 665
mp 2525 2560 2563
mp 2484 2524 2564
mp 2436 2482 2565
= 1192 2433
+ 389 2437
= 1183 2568
+ 2568 0
= 1184 2570
imp 709 2571
imp 2569 2572
= 1208 8
= 1209 11
imp 1815 2575
imp 2574 2576
all 2577
= 1231 8
+ 1231 20
= 2580 11
imp 201 2581
imp 2579 2582
all 2583
all 2584
spec 208 1192 288
spec 2585 20 2586
spec 2578 2433 2587
spec 2573 1640 2588
= 1183 0
+ 55 1935
+ 2591 1638
+ 1935 1637
= 2593 2432
+ 1943 1644
= 2595 2437
+ 55 1943
+ 2597 1648
= 2598 2440
imp 2596 2599
imp 402 2600
+ 1955 1654
= 2602 8
+ 55 1955
+ 2604 1658
= 2605 424
imp 2603 2606
imp 402 2607
all 2608
+ 1970 1665
= 2610 8
+ 55 1970
+ 2612 1669
= 2613 231
imp 2611 2614
imp 429 2615
all 2616
all 2617
+ 444 2465
+ 2619 101
= 2620 8
+ 55 2619
+ 2622 449
= 2623 231
imp 2621 2624
imp 429 2625
all 2626
all 2627
all 2628
spec 465 1935 478
spec 2629 1637 2630
spec 2618 54 2631
spec 2609 2432 2632
spec 2601 0 2633
mp 402 2634 484
+ 1934 1264
= 2636 1934
+ 1942 1272
= 2638 1942
+ 2005 1699
= 2640 2487
imp 2639 2641
imp 487 2642
+ 1954 1285
= 2644 8
+ 2013 1707
= 2646 424
imp 2645 2647
imp 487 2648
all 2649
+ 1969 1302
= 2651 8
+ 2022 1716
= 2653 231
imp 2652 2654
imp 499 2655
all 2656
all 2657
+ 51 2465
+ 2659 507
= 2660 231
imp 2510 2661
imp 499 2662
all 2663
all 2664
all 2665
spec 523 1934 536
spec 2666 1264 2667
spec 2658 54 2668
spec 2650 1934 2669
spec 2643 8 2670
mp 487 2671 542
+ 633 808
= 2673 633
imp 2526 2674
imp 604 2675
+ 967 1387
= 2677 622
imp 2531 2678
imp 604 2679
all 2680
+ 2060 1396
= 2682 231
imp 2538 2683
imp 627 2684
all 2685
all 2686
+ 2547 449
= 2688 231
imp 2546 2689
imp 627 2690
all 2691
all 2692
all 2693
spec 658 616 659
spec 2694 416 2695
spec 2687 1 2696
spec 2681 616 2697
spec 2676 20 2698
mp 604 2699 665
mp 2525 2700 2563
mp 2637 2672 2701
mp 2594 2635 2702
= 1191 2591
+ 389 1943
= 1182 2705
+ 2705 0
= 1183 2707
imp 201 2708
imp 2706 2709
= 1207 8
= 1208 11
imp 709 2712
imp 2711 2713
all 2714
= 1230 8
+ 1230 20
= 2717 11
imp 201 2718
imp 2716 2719
all 2720
all 2721
spec 208 1191 288
spec 2722 8 2723
spec 2715 2591 2724
spec 2710 1638 2725
= 1182 0
+ 1266 1936
+ 1265 1935
= 2729 1935
+ 1273 1943
= 2731 1943
+ 1277 1947
= 2733 2597
imp 2732 2734
imp 402 2735
+ 1286 1955
= 2737 8
+ 1290 1959
= 2739 424
imp 2738 2740
imp 402 2741
all 2742
+ 1303 1970
= 2744 8
+ 1307 1974
= 2746 231
imp 2745 2747
imp 429 2748
all 2749
all 2750
+ 444 1677
+ 2752 101
= 2753 8
+ 55 2752
+ 2755 449
= 2756 231
imp 2754 2757
imp 429 2758
all 2759
all 2760
all 2761
spec 465 1265 478
spec 2762 1935 2763
spec 2751 54 2764
spec 2743 1935 2765
spec 2736 0 2766
mp 402 2767 484
+ 1264 1934
= 2769 1934
+ 1272 1942
= 2771 1942
+ 1340 2005
= 2773 2005
imp 2772 2774
imp 604 2775
+ 1285 1954
= 2777 8
+ 1348 2013
= 2779 622
imp 2778 2780
imp 604 2781
all 2782
+ 1302 1969
= 2784 8
+ 1357 2022
= 2786 231
imp 2785 2787
imp 627 2788
all 2789
all 2790
+ 51 1677
+ 2792 449
= 2793 231
imp 1725 2794
imp 627 2795
all 2796
all 2797
all 2798
spec 658 1264 659
spec 2799 1934 2800
spec 2791 1 2801
spec 2783 1934 2802
spec 2776 8 2803
mp 604 2804 665
+ 416 616
= 2806 616
+ 431 629
= 2808 629
+ 808 633
= 2810 633
imp 2809 2811
imp 604 2812
+ 445 964
= 2814 8
+ 1387 967
= 2816 622
imp 2815 2817
imp 604 2818
all 2819
+ 1301 1968
= 2821 8
+ 1396 2060
= 2823 231
imp 2822 2824
imp 627 2825
all 2826
all 2827
+ 1763 449
= 2829 231
imp 1589 2830
imp 627 2831
all 2832
all 2833
all 2834
spec 658 416 659
spec 2835 616 2836
spec 2828 1 2837
spec 2820 616 2838
spec 2813 20 2839
mp 604 2840 665
+ 488 668
= 2842 668
imp 604 2843
imp 487 2844
= 2842 424
imp 985 2846
imp 487 2847
all 2848
= 2842 231
imp 985 2850
imp 499 2851
all 2852
all 2853
spec 514 1 537
spec 2854 54 2855
spec 2849 1 2856
spec 2845 101 2857
mp 487 2858 542
mp 604 2859 665
mp 2807 2841 2860
mp 2770 2805 2861
mp 2730 2768 2862
= 8 2196
+ 2196 0
= 1182 2865
imp 1815 2866
imp 2864 2867
= 1207 11
imp 2097 2869
imp 40 2870
all 2871
spec 207 101 560
spec 2872 1266 2873
spec 2868 1936 2874
mp 1425 2875 2225
mp 2089 2876 2188
subst 2727 2728 2591 2863 2877
mp 2704 2726 2878
mp 1808 2879 1874
subst 2590 2592 2433 2703 2880
mp 2567 2589 2881
mp 1807 2882 1925
subst 2418 2434 2299 2566 2883
mp 2417 2431 2884
subst 2296 2300 1260 2416 2885
spec 211 1193 288
subst 2293 2294 1260 2886 2887
mp 2269 2292 2888
= 1 1265
spec 1035 1265 1036
= 1 1264
spec 1040 1264 1041
= 1 416
= 1 734
imp 865 2895
spec 2115 1 2116
spec 2896 416 2897
= 1 2112
imp 865 2899
spec 2124 1 2125
spec 2900 1 2901
mp 1038 2902 1044
mp 2894 2898 2903
mp 2892 2893 2904
mp 2890 2891 2905
mp 2268 2889 2906
subst 1257 2232 1260 2267 2907
subst 1257 1260 1248 2230 2908
mp 1254 1255 2909
intro 2910
mp 1206 1252 2911
+ 1196 0
= 2913 1183
imp 2914 83
all 2915
imp 2916 83
+ 1213 0
= 2918 1208
imp 2919 83
all 2920
imp 2921 83
+ 1208 8
= 1219 2923
imp 2924 83
all 2925
imp 2926 83
imp 97 2927
imp 2922 2928
+ 1439 0
= 2930 1231
imp 2931 83
all 2932
imp 2933 83
+ 1441 0
+ 1231 8
= 2935 2936
imp 2937 83
all 2938
imp 2939 83
imp 97 2940
imp 2934 2941
all 2942
+ 221 220
s 1314
+ 2944 2945
+ 2946 0
= 2947 101
imp 2948 83
all 2949
imp 2950 83
+ 2946 20
+ 2952 0
= 2953 124
imp 2954 83
all 2955
imp 2956 83
imp 97 2957
imp 2951 2958
all 2959
all 2960
spec 133 1247 288
spec 2961 1192 2962
spec 2943 0 2963
spec 2929 20 2964
+ 1195 0
= 2966 1182
imp 2967 83
all 2968
imp 2969 83
+ 1212 0
= 2971 1207
imp 2972 83
all 2973
imp 2974 83
+ 1207 8
= 2918 2976
imp 2977 83
all 2978
imp 2979 83
imp 327 2980
imp 2975 2981
+ 1438 0
= 2983 1230
imp 2984 83
all 2985
imp 2986 83
+ 1626 0
+ 1230 8
= 2988 2989
imp 2990 83
all 2991
imp 2992 83
imp 97 2993
imp 2987 2994
all 2995
+ 2944 0
= 2997 101
imp 2998 83
all 2999
imp 3000 83
+ 2944 20
+ 3002 0
= 3003 124
imp 3004 83
all 3005
imp 3006 83
imp 97 3007
imp 3001 3008
all 3009
all 3010
spec 133 1246 288
spec 3011 1191 3012
spec 2996 248 3013
spec 2982 8 3014
= 117 8
imp 3016 83
all 3017
imp 3018 83
= 2971 21
imp 3020 83
all 3021
imp 3022 83
imp 3019 3023
imp 106 3024
= 281 101
imp 3026 83
all 3027
imp 3028 83
+ 221 20
+ 3030 0
= 3031 124
imp 3032 83
all 3033
imp 3034 83
imp 97 3035
imp 3029 3036
all 3037
all 3038
spec 133 8 288
spec 3039 0 3040
spec 131 20 3041
spec 3025 101 3042
imp 201 110
spec 99 8 288
spec 3044 0 3045
refl 0
law 3047
subst 1145 0 8 288 3048
mp 93 3046 3049
mp 97 3043 3050
imp 709 3019
spec 99 20 288
spec 3052 101 3053
mp 1172 3054 288
mp 1066 3051 3055
mp 2970 3015 3056
mp 1150 3057 288
mp 2917 2965 3058
mp 302 3059 288
mp 1202 2912 3060
mp 1190 1194 3061
intro 3062
mp 1179 1181 3063
intro 3064
intro 3065
intro 3066
gen 3067
gen 3068
gen 3069
gen 3070
spec 1178 8 3071
spec 1171 1125 3072
spec 1161 20 3073
spec 1144 1127 3074
mp 1128 3075 288
mp 1126 3076 288
mp 292 3077 288
mp 313 1124 3078
intro 3079
mp 293 305 3080
intro 3081
mp 287 288 3082
imp 317 83
imp 328 321
spec 198 101 288
spec 3085 116 3086
imp 302 298
spec 331 8 1087
spec 3088 20 3089
mp 106 3090 288
mp 292 3091 288
intro 3092
imp 1141 1134
imp 1130 3094
imp 1129 3095
imp 1157 1150
imp 1146 3097
imp 1145 3098
all 3099
imp 297 1166
imp 1162 3101
imp 1145 3102
all 3103
all 3104
imp 297 1150
imp 1172 3106
imp 1145 3107
all 3108
all 3109
all 3110
= 28 116
imp 3112 83
all 3113
imp 3114 83
imp 3115 83
imp 110 83
= 10 101
imp 3118 83
all 3119
imp 3120 83
imp 3117 3121
spec 194 8 288
spec 3122 101 3123
+ 1195 8
+ 3125 116
s 3126
+ 3127 0
= 3128 3126
imp 3129 83
all 3130
imp 3131 83
+ 1246 0
+ 3133 101
spec 161 3134 288
+ 1182 248
+ 3136 20
+ 3137 0
= 3138 3126
imp 3139 83
all 3140
imp 3141 83
= 3128 3137
imp 3143 83
all 3144
imp 3145 83
+ 1212 20
+ 3147 221
s 3148
+ 3149 0
+ 1207 258
+ 3151 101
= 3150 3152
imp 3153 83
all 3154
imp 3155 83
+ 3152 0
= 3157 8
imp 3158 83
all 3159
imp 3160 83
= 3150 8
imp 3162 83
all 3163
imp 3164 83
imp 3161 3165
imp 3156 3166
+ 1438 101
+ 3168 220
s 3169
+ 3170 0
= 3171 20
imp 3172 83
all 3173
imp 3174 83
= 3171 8
imp 3176 83
all 3177
imp 3178 83
imp 97 3179
imp 3175 3180
all 3181
+ 1191 148
+ 3183 8
s 3134
spec 114 3185 288
spec 3182 3184 3186
spec 3167 3134 3187
+ 3185 1
= 3189 3184
spec 3144 1 288
+ 3127 1
= 3192 0
= 0 3137
= 3137 0
+ 394 1258
+ 55 3196
+ 3197 1638
+ 3196 1637
= 3199 1259
+ 213 1270
+ 3201 1644
= 3202 1271
+ 55 3201
+ 3204 1648
= 3205 1279
imp 3203 3206
imp 402 3207
+ 415 1283
+ 3209 1654
= 3210 8
+ 55 3209
+ 3212 1658
= 3213 424
imp 3211 3214
imp 402 3215
all 3216
+ 430 1298
+ 3218 1665
= 3219 8
+ 55 3218
+ 3221 1669
= 3222 231
imp 3220 3223
imp 429 3224
all 3225
all 3226
+ 444 1317
+ 3228 101
= 3229 8
+ 55 3228
+ 3231 449
= 3232 231
imp 3230 3233
imp 429 3234
all 3235
all 3236
all 3237
spec 465 3196 478
spec 3238 1637 3239
spec 3227 54 3240
spec 3217 1259 3241
spec 3208 0 3242
mp 402 3243 484
+ 51 1270
+ 3245 1699
= 3246 1339
imp 1338 3247
imp 487 3248
+ 51 1283
+ 3250 1707
= 3251 424
imp 1346 3252
imp 487 3253
all 3254
+ 51 1298
+ 3256 1716
= 3257 231
imp 1355 3258
imp 499 3259
all 3260
all 3261
+ 51 1317
+ 3263 507
= 3264 231
imp 1365 3265
imp 499 3266
all 3267
all 3268
all 3269
spec 523 1258 536
spec 3270 1264 3271
spec 3262 54 3272
spec 3255 1258 3273
spec 3249 8 3274
mp 487 3275 542
mp 1336 3276 1422
mp 3200 3244 3277
= 3183 3197
+ 389 3201
= 3136 3280
+ 3280 0
= 3137 3282
imp 201 3283
imp 3281 3284
= 3151 8
= 3152 11
imp 709 3287
imp 3286 3288
all 3289
+ 1230 322
= 3291 8
+ 3291 20
= 3293 11
imp 201 3294
imp 3292 3295
all 3296
all 3297
spec 208 3183 288
spec 3298 8 3299
spec 3290 3197 3300
spec 3285 1638 3301
= 3136 0
+ 404 615
+ 394 3304
+ 51 3305
+ 2591 3306
+ 1935 3305
= 3308 3196
+ 417 628
+ 213 3310
+ 1943 3311
= 3312 3201
+ 51 3311
+ 2597 3314
= 3315 3204
imp 3313 3316
imp 402 3317
+ 432 640
+ 415 3319
+ 1955 3320
= 3321 8
+ 51 3320
+ 2604 3323
= 3324 424
imp 3322 3325
imp 402 3326
all 3327
+ 815 1965
+ 430 3329
+ 1970 3330
= 3331 8
+ 51 3330
+ 2612 3333
= 3334 231
imp 3332 3335
imp 429 3336
all 3337
all 3338
spec 2629 3305 2630
spec 3339 54 3340
spec 3328 3196 3341
spec 3318 0 3342
mp 402 3343 484
+ 1934 3304
= 3345 1258
+ 1942 3310
= 3347 1270
+ 51 3310
+ 2005 3349
= 3350 3245
imp 3348 3351
imp 604 3352
+ 1954 3319
= 3354 8
+ 51 3319
+ 2013 3356
= 3357 622
imp 3355 3358
imp 604 3359
all 3360
+ 1969 3329
= 3362 8
+ 51 3329
+ 2022 3364
= 3365 231
imp 3363 3366
imp 627 3367
all 3368
all 3369
+ 2659 449
= 3371 231
imp 2510 3372
imp 627 3373
all 3374
all 3375
all 3376
spec 658 1934 659
spec 3377 3304 3378
spec 3370 1 3379
spec 3361 1258 3380
spec 3353 8 3381
mp 604 3382 665
+ 616 615
= 3384 418
+ 629 628
= 3386 433
+ 55 628
+ 633 3388
= 3389 807
imp 3387 3390
imp 487 3391
+ 964 640
= 3393 8
+ 55 640
+ 967 3395
= 3396 424
imp 3394 3397
imp 487 3398
all 3399
+ 1968 1965
= 3401 8
+ 55 1965
+ 2060 3403
= 3404 231
imp 3402 3405
imp 499 3406
all 3407
all 3408
spec 2554 615 2555
spec 3409 54 3410
spec 3400 418 3411
spec 3392 20 3412
mp 487 3413 542
+ 668 667
= 3415 489
imp 487 3416
imp 402 3417
= 3415 424
imp 494 3419
imp 402 3420
all 3421
= 3415 231
imp 494 3423
imp 429 3424
all 3425
all 3426
spec 1001 54 1002
spec 3427 54 3428
spec 3422 54 3429
spec 3418 101 3430
mp 402 3431 484
mp 487 3432 542
mp 3385 3414 3433
mp 3346 3383 3434
mp 3309 3344 3435
= 148 3306
= 3136 2707
imp 555 3438
imp 2706 3439
= 3151 11
imp 1614 3441
imp 2711 3442
all 3443
spec 2722 148 2723
spec 3444 2591 3445
spec 3440 3306 3446
mp 2704 3447 2878
= 683 0
+ 1933 1640
+ 1932 1639
= 3451 3305
+ 1941 1645
= 3453 3311
+ 1946 1649
= 3455 3314
imp 3454 3456
imp 604 3457
+ 1953 1655
= 3459 8
+ 1958 1659
= 3461 622
imp 3460 3462
imp 604 3463
all 3464
+ 1967 1666
= 3466 8
+ 1973 1670
= 3468 231
imp 3467 3469
imp 627 3470
all 3471
all 3472
spec 1993 1639 1994
spec 3473 1 3474
spec 3465 3305 3475
spec 3458 0 3476
mp 604 3477 665
+ 1931 1452
= 3479 3304
+ 1940 1461
= 3481 3310
+ 2004 1700
= 3483 3349
imp 3482 3484
imp 604 3485
+ 1952 1473
= 3487 8
+ 2012 1708
= 3489 622
imp 3488 3490
imp 604 3491
all 3492
+ 1966 1486
= 3494 8
+ 2021 1717
= 3496 231
imp 3495 3497
imp 627 3498
all 3499
all 3500
spec 2038 1452 2039
spec 3501 1 3502
spec 3493 3304 3503
spec 3486 8 3504
mp 604 3505 665
+ 615 416
= 3507 615
+ 628 431
= 3509 628
+ 632 436
= 3511 3388
imp 3510 3512
imp 487 3513
+ 640 445
= 3515 8
+ 643 448
= 3517 424
imp 3516 3518
imp 487 3519
all 3520
+ 1965 1301
= 3522 8
+ 2059 1580
= 3524 231
imp 3523 3525
imp 499 3526
all 3527
all 3528
spec 2407 416 2408
spec 3529 54 3530
spec 3521 615 3531
spec 3514 20 3532
mp 487 3533 542
+ 667 488
= 3535 667
imp 402 3536
imp 604 3537
= 3535 622
imp 673 3539
imp 604 3540
all 3541
= 3535 231
imp 673 3543
imp 627 3544
all 3545
all 3546
+ 667 449
= 3548 231
imp 684 3549
imp 627 3550
all 3551
all 3552
all 3553
spec 658 54 659
spec 3554 1 3555
spec 3547 1 3556
spec 3542 54 3557
spec 3538 101 3558
mp 604 3559 665
mp 402 3560 484
mp 3508 3534 3561
mp 3480 3506 3562
mp 3452 3478 3563
= 683 2093
imp 709 3565
imp 2092 3566
= 1929 11
imp 1815 3568
imp 708 3569
all 3570
spec 718 20 719
spec 3571 1933 3572
spec 3567 1640 3573
mp 2090 3574 2131
mp 1807 3575 1925
subst 3449 3450 3306 3564 3576
spec 211 20 288
subst 555 595 3306 3577 3578
mp 3437 3448 3579
subst 3303 3307 3197 3436 3580
mp 3279 3302 3581
mp 1808 3582 1874
subst 3195 3198 1260 3278 3583
refl 3184
law 3585
subst 3194 3184 1260 3584 3586
= 3185 1260
= 3127 2270
= 3192 2272
imp 865 3590
imp 3589 3591
= 3149 8
+ 3149 1
= 3594 11
imp 865 3595
imp 3593 3596
all 3597
= 3170 8
+ 3170 20
= 3600 11
imp 201 3601
imp 3599 3602
all 3603
all 3604
spec 208 3185 288
spec 3605 1 3606
spec 3598 1260 3607
spec 3592 2231 3608
= 3127 0
+ 54 3134
+ 54 3126
= 3612 0
= 3134 2299
= 3126 0
= 3612 2093
imp 3615 3616
imp 2092 3617
= 3148 0
+ 54 3148
= 3620 11
imp 3619 3621
imp 708 3622
all 3623
spec 718 3134 719
spec 3624 1933 3625
spec 3618 2299 3626
mp 2090 3627 2131
+ 55 1453
+ 3629 1936
+ 1453 1935
= 3631 2298
+ 1462 1943
= 3633 2304
+ 55 1462
+ 3635 1947
= 3636 2307
imp 3634 3637
imp 402 3638
+ 1474 1955
= 3640 8
+ 55 1474
+ 3642 1959
= 3643 424
imp 3641 3644
imp 402 3645
all 3646
+ 1487 1970
= 3648 8
+ 55 1487
+ 3650 1974
= 3651 231
imp 3649 3652
imp 429 3653
all 3654
all 3655
+ 55 1503
+ 3657 449
= 3658 231
imp 1505 3659
imp 429 3660
all 3661
all 3662
all 3663
spec 465 1453 478
spec 3664 1935 3665
spec 3656 54 3666
spec 3647 2298 3667
spec 3639 0 3668
mp 402 3669 484
+ 1452 1934
= 3671 2297
+ 1461 1942
= 3673 2303
+ 1524 2005
= 3675 2350
imp 3674 3676
imp 402 3677
+ 1473 1954
= 3679 8
+ 1532 2013
= 3681 424
imp 3680 3682
imp 402 3683
all 3684
+ 1486 1969
= 3686 8
+ 1541 2022
= 3688 231
imp 3687 3689
imp 429 3690
all 3691
all 3692
spec 1558 1934 1559
spec 3693 54 3694
spec 3685 2297 3695
spec 3678 8 3696
mp 402 3697 484
+ 436 633
= 3699 904
imp 2809 3700
imp 402 3701
+ 448 967
= 3703 424
imp 2815 3704
imp 402 3705
all 3706
+ 1580 2060
= 3708 231
imp 2822 3709
imp 429 3710
all 3711
all 3712
spec 1597 616 1598
spec 3713 54 3714
spec 3707 616 3715
spec 3702 20 3716
mp 402 3717 484
mp 2807 3718 2860
mp 3672 3698 3719
mp 3632 3670 3720
= 3133 3629
+ 389 1462
= 3125 3723
+ 3723 0
= 3126 3725
imp 1815 3726
imp 3724 3727
= 3147 8
= 3148 11
imp 2097 3730
imp 3729 3731
all 3732
= 3168 8
+ 3168 20
= 3735 11
imp 201 3736
imp 3734 3737
all 3738
all 3739
spec 208 3133 288
spec 3740 101 3741
spec 3733 3629 3742
spec 3728 1936 3743
= 3125 0
+ 1454 1266
+ 1453 1265
= 3747 1453
+ 1462 1273
= 3749 1462
+ 1467 1277
= 3751 3635
imp 3750 3752
imp 487 3753
+ 1474 1286
= 3755 8
+ 1479 1290
= 3757 424
imp 3756 3758
imp 487 3759
all 3760
+ 1487 1303
= 3762 8
+ 1492 1307
= 3764 231
imp 3763 3765
imp 499 3766
all 3767
all 3768
+ 1506 507
= 3770 231
imp 1505 3771
imp 499 3772
all 3773
all 3774
all 3775
spec 523 1453 536
spec 3776 1265 3777
spec 3769 54 3778
spec 3761 1453 3779
spec 3754 0 3780
mp 487 3781 542
+ 1452 1264
= 3783 1452
+ 1461 1272
= 3785 1461
+ 1524 1340
= 3787 1524
imp 3786 3788
imp 402 3789
+ 1473 1285
= 3791 8
+ 1532 1348
= 3793 424
imp 3792 3794
imp 402 3795
all 3796
+ 1486 1302
= 3798 8
+ 1541 1357
= 3800 231
imp 3799 3801
imp 429 3802
all 3803
all 3804
spec 1558 1264 1559
spec 3805 54 3806
spec 3797 1452 3807
spec 3790 8 3808
mp 402 3809 484
+ 436 808
= 3811 436
imp 1743 3812
imp 402 3813
+ 448 1387
= 3815 424
imp 1749 3816
imp 402 3817
all 3818
+ 1580 1396
= 3820 231
imp 1756 3821
imp 429 3822
all 3823
all 3824
spec 1597 416 1598
spec 3825 54 3826
spec 3819 416 3827
spec 3814 20 3828
mp 402 3829 484
mp 1741 3830 1803
mp 3784 3810 3831
mp 3748 3782 3832
= 3125 1615
imp 93 3834
imp 1613 3835
= 3147 11
imp 201 3837
imp 1619 3838
all 3839
spec 1631 0 1632
spec 3840 1454 3841
spec 3836 1266 3842
mp 1611 3843 1927
mp 1425 3844 2225
subst 3745 3746 3629 3833 3845
mp 3722 3744 3846
mp 2089 3847 2188
subst 3615 3630 2299 3721 3848
mp 3614 3628 3849
subst 3613 2300 1260 2416 3850
spec 211 3134 288
subst 3610 3611 1260 3851 3852
mp 3588 3609 3853
mp 2268 3854 2906
subst 3193 2232 1260 2267 3855
subst 3193 1260 3184 3587 3856
mp 3190 3191 3857
intro 3858
mp 3146 3188 3859
+ 3136 0
= 3861 3125
imp 3862 83
all 3863
imp 3864 83
+ 3151 0
= 3866 3147
imp 3867 83
all 3868
imp 3869 83
+ 3147 8
= 3157 3871
imp 3872 83
all 3873
imp 3874 83
imp 110 3875
imp 3870 3876
+ 3291 0
= 3878 3168
imp 3879 83
all 3880
imp 3881 83
+ 3293 0
+ 3168 8
= 3883 3884
imp 3885 83
all 3886
imp 3887 83
imp 97 3888
imp 3882 3889
all 3890
+ 116 1314
+ 3892 1111
+ 3893 0
= 3894 101
imp 3895 83
all 3896
imp 3897 83
+ 3893 20
+ 3899 0
= 3900 124
imp 3901 83
all 3902
imp 3903 83
imp 97 3904
imp 3898 3905
all 3906
all 3907
spec 133 3183 288
spec 3908 3133 3909
spec 3891 8 3910
spec 3877 101 3911
+ 1182 0
= 3913 1195
imp 3914 83
all 3915
imp 3916 83
+ 1207 0
= 3918 1212
imp 3919 83
all 3920
imp 3921 83
= 259 8
imp 3923 83
all 3924
imp 3925 83
+ 1212 8
= 3866 3927
imp 3928 83
all 3929
imp 3930 83
imp 3926 3931
imp 3922 3932
+ 1230 0
= 3934 1438
imp 3935 83
all 3936
imp 3937 83
+ 2717 0
+ 1438 8
= 3939 3940
imp 3941 83
all 3942
imp 3943 83
imp 97 3944
imp 3938 3945
all 3946
+ 3892 0
= 3948 101
imp 3949 83
all 3950
imp 3951 83
+ 3892 20
+ 3953 0
= 3954 124
imp 3955 83
all 3956
imp 3957 83
imp 97 3958
imp 3952 3959
all 3960
all 3961
spec 133 1191 288
spec 3962 1246 3963
spec 3947 148 3964
spec 3933 0 3965
= 281 8
imp 3967 83
all 3968
imp 3969 83
= 3918 124
imp 3971 83
all 3972
imp 3973 83
imp 3970 3974
imp 1056 3975
spec 1075 101 1077
spec 3976 20 3977
spec 99 0 288
spec 98 8 3979
mp 1145 3980 288
mp 176 3978 3981
= 101 20
imp 1815 3970
spec 99 101 288
spec 3984 20 3985
refl 20
law 3987
subst 1129 20 101 288 3988
mp 3983 3986 3989
mp 121 3982 3990
mp 3917 3966 3991
mp 297 3992 288
mp 3865 3912 3993
mp 3115 3994 288
mp 3142 3860 3995
mp 3132 3135 3996
intro 3997
mp 3116 3124 3998
intro 3999
intro 4000
intro 4001
gen 4002
gen 4003
gen 4004
gen 4005
spec 3111 8 4006
spec 3105 1125 4007
spec 3100 20 4008
spec 3096 1127 4009
mp 1128 4010 288
mp 1126 4011 288
mp 313 4012 288
mp 292 3093 4013
intro 4014
= 210 8
imp 4016 83
all 4017
imp 4018 83
= 1137 1095
imp 4020 83
all 4021
imp 4022 83
imp 97 4023
imp 267 4024
imp 1103 4025
= 1112 1314
imp 4027 83
all 4028
imp 4029 83
* 220 20
s 4031
+ 4032 0
* 1314 8
= 4033 4034
imp 4035 83
all 4036
imp 4037 83
imp 97 4038
imp 267 4039
imp 4030 4040
all 4041
+ 2945 0
= 4043 101
imp 4044 83
all 4045
imp 4046 83
* 1314 20
s 4048
+ 4049 0
= 4050 137
imp 4051 83
all 4052
imp 4053 83
imp 97 4054
imp 267 4055
imp 4047 4056
all 4057
all 4058
spec 279 101 288
spec 4059 116 4060
spec 4042 0 4061
spec 4026 0 4062
mp 317 4063 288
mp 4019 4064 288
spec 86 0 288
mp 86 4065 4066
mp 313 4015 4067
intro 4068
mp 3084 3087 4069
intro 4070
mp 286 3083 4071
intro 4072
intro 4073
intro 4074
intro 4075
gen 4076
gen 4077
gen 4078
gen 4079
gen 4080
intro 4081
* 258 20
+ 4083 0
= 4084 137
imp 4085 83
all 4086
imp 4087 83
= 269 4083
imp 4089 83
all 4090
imp 4091 83
* 221 101
s 4093
+ 4094 0
* 322 101
= 4095 4096
imp 4097 83
all 4098
imp 4099 83
+ 4096 0
= 4101 8
imp 4102 83
all 4103
imp 4104 83
= 4095 8
imp 4106 83
all 4107
imp 4108 83
imp 4105 4109
imp 4100 4110
* 220 116
s 4112
+ 4113 0
= 4114 20
imp 4115 83
all 4116
imp 4117 83
= 4114 8
imp 4119 83
all 4120
imp 4121 83
imp 97 4122
imp 4118 4123
all 4124
* 248 8
spec 114 242 288
spec 4125 4126 4127
spec 4111 70 4128
+ 135 54
+ 4130 0
= 4131 4083
imp 4132 83
all 4133
imp 4134 83
= 269 4130
imp 4136 83
all 4137
imp 4138 83
+ 4093 54
= 4095 4140
imp 4141 83
all 4142
imp 4143 83
+ 4140 0
= 4145 8
imp 4146 83
all 4147
imp 4148 83
imp 4149 4109
imp 4144 4150
+ 137 54
spec 4125 4152 4127
spec 4151 4126 4153
= 242 4152
= 268 0
imp 4156 4109
spec 99 242 288
spec 4157 4152 4158
* 8 101
+ 54 4160
= 0 4130
= 4130 0
+ 4160 54
* 20 116
+ 4165 0
+ 0 4165
= 4166 4167
spec 18 4160 288
spec 4168 54 4169
+ 0 54
= 4130 4171
* 0 116
= 1127 4173
spec 66 101 288
spec 4174 8 4175
refl 4152
law 4177
subst 4172 137 4160 4176 4178
subst 4163 4164 4161 4170 4179
subst 4162 4152 4161 4180 4178
s 4160
+ 4165 54
= 0 4183
= 4183 0
+ 4160 1
s 4186
+ 4165 1
s 4188
= 4189 165
add0 4160
law 4191
refl 4187
law 4193
subst 4190 4186 4160 4192 4194
addS 4160 1
law 4196
subst 4185 4187 4182 4195 4197
refl 4164
law 4199
subst 4184 4164 4182 4198 4200
= 268 165
refl 242
law 4203
subst 4202 137 4160 4176 4204
subst 4156 4182 4164 4201 4205
subst 4156 4164 4161 4170 4206
subst 4156 4161 4152 4181 4207
mp 4155 4159 4208
mp 4139 4154 4209
+ 135 20
+ 4211 0
= 4212 4083
imp 4213 83
all 4214
imp 4215 83
= 4131 4211
imp 4217 83
all 4218
imp 4219 83
+ 4093 101
= 4145 4221
imp 4222 83
all 4223
imp 4224 83
+ 4221 0
= 4226 8
imp 4227 83
all 4228
imp 4229 83
imp 4230 4149
imp 4225 4231
+ 4112 54
+ 4233 0
= 4234 20
imp 4235 83
all 4236
imp 4237 83
= 4234 8
imp 4239 83
all 4240
imp 4241 83
imp 97 4242
imp 4238 4243
all 4244
+ 137 8
spec 114 4152 288
spec 4245 4246 4247
spec 4232 4126 4248
= 136 135
imp 4250 83
all 4251
imp 4252 83
+ 4093 0
= 4254 4093
imp 4255 83
all 4256
imp 4257 83
+ 4093 8
= 4145 4259
imp 4260 83
all 4261
imp 4262 83
imp 4019 4263
imp 4258 4264
+ 4112 0
= 4266 4112
imp 4267 83
all 4268
imp 4269 83
+ 4112 20
+ 4271 0
+ 4112 8
= 4272 4273
imp 4274 83
all 4275
imp 4276 83
imp 97 4277
imp 4270 4278
all 4279
* 1314 221
+ 4281 0
= 4282 101
imp 4283 83
all 4284
imp 4285 83
+ 4281 20
+ 4287 0
= 4288 124
imp 4289 83
all 4290
imp 4291 83
imp 97 4292
imp 4286 4293
all 4294
all 4295
spec 133 137 288
spec 4296 137 4297
spec 4280 54 4298
spec 4265 8 4299
spec 86 137 288
mp 4253 4300 4301
mp 267 4302 288
mp 4220 4249 4303
= 4246 4126
= 4211 0
imp 4306 4230
spec 99 4246 288
spec 4307 4126 4308
+ 8 4160
= 0 4083
= 4083 0
* 683 8
* 1929 20
= 4314 0
+ 389 137
+ 404 135
= 4317 0
+ 8 137
+ 20 135
= 4320 28
refl 4319
law 4322
subst 4321 137 4160 4176 4323
+ 0 135
= 4317 4325
refl 4316
law 4327
subst 4326 389 8 759 4328
subst 4318 4319 4310 4324 4329
* 1929 0
+ 55 1127
= 4331 4332
* 594 0
+ 55 59
= 4334 4335
all 4336
spec 80 54 288
spec 4337 101 4338
spec 4333 8 4339
subst 4315 4316 4310 4330 4340
* 0 20
= 4083 4342
+ 101 54
+ 0 116
= 117 4345
spec 18 101 288
spec 4346 54 4347
+ 116 54
= 0 4349
= 4349 0
s 2149
+ 116 1
s 4353
= 4354 165
refl 4352
law 4356
subst 4355 2149 101 2151 4357
addS 101 1
law 4359
subst 4351 4352 248 4358 4360
refl 4344
law 4362
subst 4350 4344 248 4361 4363
subst 1614 4344 683 4348 4364
refl 4126
law 4366
subst 4343 248 683 4365 4367
subst 4312 4313 4310 4341 4368
subst 4311 4126 4310 4369 4367
+ 4160 8
spec 4168 8 4169
= 4211 45
refl 4246
law 4374
subst 4373 137 4160 4176 4375
subst 4306 4371 4310 4372 4376
subst 4306 4310 4126 4370 4377
mp 4305 4309 4378
mp 4216 4304 4379
mp 4135 4210 4380
mp 4092 4129 4381
= 323 116
imp 4383 83
all 4384
imp 4385 83
= 4101 306
imp 4387 83
all 4388
imp 4389 83
imp 110 4390
imp 4386 4391
= 1112 221
imp 4393 83
all 4394
imp 4395 83
* 1111 20
+ 4397 0
= 4398 309
imp 4399 83
all 4400
imp 4401 83
imp 97 4402
imp 4396 4403
all 4404
* 2945 20
+ 4406 0
= 4407 137
imp 4408 83
all 4409
imp 4410 83
imp 97 4411
imp 4047 4412
all 4413
all 4414
spec 146 248 288
spec 4415 20 4416
spec 4405 8 4417
spec 4392 0 4418
mp 263 4419 288
mp 97 4420 288
mp 4088 4382 4421
intro 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
gen 4428
mp 280 4082 4429
intro 4430
imp 1056 83
spec 3122 20 3123
= 243 137
imp 4434 83
all 4435
imp 4436 83
spec 161 70 288
+ 69 0
= 4439 137
imp 4440 83
all 4441
imp 4442 83
* 101 20
= 269 4444
imp 4445 83
all 4446
imp 4447 83
+ 4444 0
= 4449 8
imp 4450 83
all 4451
imp 4452 83
= 269 8
imp 4454 83
all 4455
imp 4456 83
imp 4453 4457
imp 4448 4458
= 4095 20
imp 4460 83
all 4461
imp 4462 83
imp 97 4109
imp 4463 4464
all 4465
s 70
spec 114 4467 288
spec 4466 59 4468
spec 4459 70 4469
mp 247 4470 288
= 4449 306
imp 4472 83
all 4473
imp 4474 83
imp 97 4475
imp 1066 4476
= 117 221
imp 4478 83
all 4479
imp 4480 83
= 136 309
imp 4482 83
all 4483
imp 4484 83
imp 97 4485
imp 4481 4486
all 4487
+ 1135 0
= 4489 137
imp 4490 83
all 4491
imp 4492 83
imp 97 4493
imp 3029 4494
all 4495
all 4496
spec 146 8 288
spec 4497 20 4498
spec 4488 0 4499
spec 4477 0 4500
mp 1056 4501 288
mp 86 4502 4066
mp 4443 4471 4503
mp 4437 4438 4504
intro 4505
mp 4432 4433 4506
intro 4507
gen 4508
gen 4509
gen 4510
mp 257 4431 4511
intro 4512
+ 4034 221
+ 1095 116
+ 4514 4515
= 4516 0
* 222 0
+ 4518 224
+ 1314 220
* 4520 8
+ 221 116
+ 4521 4522
= 4523 0
+ 70 224
+ 137 4522
+ 137 0
= 4526 4527
refl 4525
law 4529
subst 4528 224 8 288 4530
+ 64 4522
= 4523 4532
refl 4519
law 4534
subst 4533 222 20 288 4535
subst 4524 4525 231 4531 4536
* 0 221
* 0 220
+ 4539 1212
+ 4538 4540
= 0 4523
+ 4538 4539
+ 4543 1212
* 8 220
* 8 1314
+ 4545 4546
+ 4547 0
+ 4546 0
+ 4545 4549
= 4548 4550
* 20 1314
+ 4552 8
+ 4553 0
+ 4552 11
= 4554 4555
all 4556
spec 26 4538 288
spec 4557 4539 4558
spec 4551 1212 4559
+ 4543 224
+ 4547 4522
= 4562 4548
+ 0 221
= 281 4564
spec 18 116 288
spec 4565 101 4566
refl 4561
law 4568
subst 4563 224 1212 4567 4569
+ 0 4522
= 4523 4571
= 4521 0
* 2944 0
+ 220 1314
* 4575 8
= 4576 0
+ 228 226
+ 1095 4034
= 4579 0
+ 4538 226
+ 4545 4034
+ 4545 0
= 4582 4583
* 1314 0
* 0 1314
= 4585 4586
spec 66 220 288
spec 4587 0 4588
refl 4581
law 4590
subst 4584 226 4539 4589 4591
+ 0 4034
= 4579 4593
= 226 4539
spec 66 221 288
spec 4595 0 4596
refl 4578
law 4598
subst 4594 228 4538 4597 4599
subst 4580 4581 4543 4592 4600
* 4575 0
+ 226 4585
= 4602 4603
+ 1314 8
* 4605 0
+ 4585 59
= 4606 4607
all 4608
spec 80 221 288
spec 4609 220 4610
spec 4604 0 4611
subst 4577 4578 4543 4601 4612
= 4521 64
+ 1314 0
+ 0 1314
= 4615 4616
spec 18 220 288
spec 4617 221 4618
refl 4518
law 4620
subst 4614 222 2944 4619 4621
subst 4573 4574 4543 4613 4622
subst 4572 4518 4543 4623 4535
subst 4524 4561 4544 4570 4624
subst 4524 4544 4541 4560 4625
subst 4542 4519 4541 4626 4535
+ 4539 116
+ 4538 101
+ 4628 4629
+ 4546 221
+ 4545 116
+ 4631 4632
= 4633 0
+ 4538 1212
+ 4539 4635
+ 4546 4583
= 4637 4550
v n8
* 20 4639
+ 4640 11
+ 4640 0
+ 8 4642
= 4641 4643
all 4644
spec 37 4539 288
spec 4645 4538 4646
spec 4638 1212 4647
+ 116 4629
+ 4539 4649
+ 221 4632
+ 4546 4651
= 4652 4549
= 4651 0
+ 4538 224
+ 4545 4522
= 4656 4583
refl 4655
law 4658
subst 4657 224 1212 4567 4659
+ 221 4583
+ 4545 281
= 4661 4662
+ 220 11
+ 220 0
+ 8 4665
= 4664 4666
all 4667
spec 37 116 288
spec 4668 4538 4669
spec 4663 101 4670
subst 4654 4655 4635 4660 4671
refl 4650
law 4673
subst 4653 4649 4635 4672 4674
+ 4631 0
+ 4546 281
= 4676 4677
+ 4640 8
+ 4679 0
= 4680 4641
all 4681
spec 26 4539 288
spec 4682 116 4683
spec 4678 4629 4684
subst 4634 4650 4636 4675 4685
subst 4634 4636 4541 4648 4686
+ 4628 229
+ 4631 4515
= 4689 4676
= 4515 4345
refl 229
law 4692
subst 4691 228 4538 4597 4693
refl 4688
law 4695
subst 4690 229 4629 4694 4696
+ 0 4515
= 4516 4698
= 4514 4564
refl 227
law 4701
subst 4700 226 4539 4589 4702
refl 230
law 4704
subst 4699 227 4628 4703 4705
subst 4517 4688 4630 4697 4706
subst 4517 4630 4541 4687 4707
subst 4517 4541 4519 4627 4708
subst 4517 4519 231 4537 4709
intro 4710
intro 4711
gen 4712
gen 4713
gen 4714
gen 4715
gen 4716
gen 4717
gen 4718
mp 241 4513 4719
intro 4720
+ 415 8
= 0 4722
= 4722 0
spec 6 0 288
= 4722 16
refl 214
law 4727
subst 4726 213 1 1848 4728
subst 4724 5 0 4725 4729
subst 4723 214 0 4730 4728
subst 201 0 214 4731 288
intro 4732
gen 4733
gen 4734
gen 4735
mp 219 4721 4736
intro 4737
= 9 0
spec 18 0 288
spec 17 54 4740
+ 8 54
= 0 4742
= 4742 0
s 2
s 755
= 4746 165
refl 4745
law 4748
subst 4747 2 0 567 4749
addS 0 1
law 4751
subst 4744 4745 165 4750 4752
refl 4171
law 4754
subst 4743 4171 165 4753 4755
subst 4739 4171 210 4741 4756
gen 4757
mp 212 4738 4758
intro 4759
= 224 0
= 1195 28
refl 1246
law 4763
subst 4762 20 0 288 4764
= 224 1191
refl 202
law 4767
subst 4766 101 8 288 4768
subst 4761 1246 11 4765 4769
intro 4770
intro 4771
gen 4772
gen 4773
gen 4774
gen 4775
mp 209 4760 4776
intro 4777
imp 176 83
spec 193 8 1180
mp 4779 4780 288
mp 184 288 4781
intro 4782
dne 4783
intro 4784
gen 4785
gen 4786
mp 199 4778 4787
intro 4788
imp 1145 83
spec 187 0 288
spec 186 8 4791
imp 3117 302
spec 178 8 288
spec 4793 0 4794
mp 172 4795 288
mp 176 4792 4796
mp 97 288 3050
intro 4798
mp 4790 4797 4799
intro 4800
gen 4801
gen 4802
mp 195 4789 4803
intro 4804
spec 170 0 288
mp 164 4806 288
spec 261 0 288
+ 258 8
= 4809 0
= 0 122
refl 124
law 4812
subst 4811 124 20 288 4813
subst 1129 20 124 4814 3988
= 4809 117
= 0 20
refl 8
law 4818
subst 4817 8 165 288 4819
+ 54 1191
+ 101 165
+ 116 9
= 0 4823
= 4823 0
+ 101 210
+ 116 594
= 4827 0
+ 54 102
+ 54 1068
= 4830 210
spec 4346 0 4347
refl 4829
law 4833
subst 4831 102 1191 4832 4834
+ 116 210
+ 54 117
= 4836 4837
+ 221 11
+ 8 281
= 4839 4840
all 4841
spec 37 101 288
spec 4842 54 4843
spec 4838 0 4844
subst 4828 4829 4821 4835 4845
= 4823 117
refl 4822
law 4848
subst 4847 165 210 4757 4849
subst 4825 4826 4821 4846 4850
subst 4824 4822 4821 4851 4849
+ 683 0
+ 1929 8
= 4854 0
+ 1929 0
= 4856 4837
+ 594 0
= 4858 888
all 4859
spec 26 54 288
spec 4860 101 4861
spec 4857 0 4862
subst 4855 4829 4821 4835 4863
= 4809 16
refl 249
law 4866
subst 4865 248 683 4365 4867
subst 4810 4853 4821 4864 4868
subst 4810 4821 4822 4852 4869
subst 4816 165 8 4820 4870
subst 4810 124 20 4815 4871
mp 250 4808 4872
intro 4873
mp 263 288 4874
intro 4875
gen 4876
mp 168 4807 4877
intro 4878
dne 4879
mp 253 288 4880
intro 4881
= 101 102
subst 1145 0 1 288 3048
= 0 2149
refl 1889
law 4886
subst 4885 1889 20 1891 4887
subst 4883 1 0 4884 4888
subst 709 28 8 288 4889
mp 40 288 4890
intro 4891
dne 4892
mp 253 288 4893
intro 4894
mp 164 4882 4895
intro 4896
dne 4897
mp 253 288 4898
intro 4899
gen 4900
mp 96 288 4901
intro 4902
dne 4903
intro 4904
intro 4905
gen 4906
gen 4907
mp 188 4805 4908
intro 4909
= 11 148
imp 4911 83
all 4912
imp 4913 83
imp 196 4914
all 4915
imp 178 4916
all 4917
imp 91 83
= 11 1
imp 4920 83
all 4921
imp 4922 83
imp 4919 4923
all 4924
ind 178
spec 91 0 288
mp 91 288 4927
intro 4928
dne 4929
intro 4930
gen 4931
mp 4925 4926 4932
= 28 248
imp 4934 83
all 4935
imp 4936 83
= 11 258
imp 4938 83
all 4939
imp 4940 83
spec 155 0 288
spec 154 20 4942
imp 3019 83
= 11 116
imp 4945 83
all 4946
imp 4947 83
imp 4944 4948
spec 4949 0 288
= 259 9
imp 4951 83
all 4952
imp 4953 83
imp 3019 4954
spec 155 20 288
spec 4955 0 4956
mp 110 4957 288
subst 3926 165 8 4820 4958
mp 253 288 4959
intro 4960
mp 3117 4950 4961
mp 302 4943 4962
subst 4941 165 8 4820 4963
mp 4937 288 4964
intro 4965
gen 4966
mp 168 4807 4967
intro 4968
dne 4969
mp 4914 288 4970
intro 4971
= 11 248
imp 4973 83
all 4974
imp 4975 83
spec 91 9 288
subst 4976 1 0 4884 4977
mp 4914 288 4978
intro 4979
mp 164 4972 4980
intro 4981
dne 4982
intro 4983
gen 4984
intro 4985
gen 4986
mp 4918 4933 4987
mp 179 4910 4988
intro 4989
= 165 1
imp 4991 83
= 9 165
imp 4993 83
all 4994
imp 4995 83
imp 4992 4996
imp 170 4997
all 4998
imp 1038 83
= 1 165
imp 5001 83
all 5002
imp 5003 83
imp 5000 5004
ind 170
mp 1038 288 1044
intro 5007
dne 5008
intro 5009
mp 5005 5006 5010
= 165 165
spec 4994 0 288
refl 165
law 5014
mp 5012 5013 5015
intro 5016
intro 5017
intro 5018
gen 5019
mp 4999 5011 5020
mp 171 4990 5021
intro 5022
nz 0
law 5024
+ 8 165
= 5026 755
= 380 2
= 9 1
imp 5028 5029
+ 0 148
= 5031 16
= 148 8
imp 5032 5033
all 5034
spec 49 165 288
spec 5035 1 5036
spec 5030 8 5037
+ 20 9
= 5039 0
+ 148 8
= 5041 0
= 0 1889
refl 755
law 5044
subst 5043 755 8 757 5045
subst 5042 8 755 5046 288
+ 54 16
= 0 5041
+ 595 8
= 5050 0
= 889 210
= 28 45
spec 18 8 288
spec 5053 0 5054
refl 888
law 5056
subst 5052 11 16 5055 5057
+ 595 0
+ 54 28
= 5059 5060
spec 4860 8 4861
spec 5061 0 5062
subst 5051 888 5048 5058 5063
= 5041 16
spec 5053 54 5054
+ 20 54
= 0 5067
= 5067 0
s 1889
= 5070 165
refl 4746
law 5072
subst 5071 755 8 757 5073
addS 8 1
law 5075
subst 5069 4746 9 5074 5076
refl 4742
law 5078
subst 5068 4742 9 5077 5079
subst 550 4742 594 5066 5080
refl 10
law 5082
subst 5065 9 594 5081 5083
subst 5042 4858 5048 5064 5084
subst 5049 10 5048 5085 5083
+ 8 210
+ 20 594
= 5088 0
+ 20 210
= 5090 5060
+ 101 11
+ 8 102
= 5092 5093
all 5094
spec 37 8 288
spec 5095 54 5096
spec 5091 0 5097
subst 5089 888 5048 5058 5098
= 5039 28
refl 5026
law 5101
subst 5100 165 210 4757 5102
subst 5040 5087 5048 5099 5103
subst 5040 5048 10 5086 5104
subst 5040 10 755 5047 5105
mp 5027 5038 5106
mp 4991 5025 5107
mp 83 288 5108
intro 5109
gen 5110
mp 159 288 5111
intro 5112
dne 5113
intro 5114
gen 5115
mp 162 5023 5116
intro 5117
= 249 148
imp 5119 83
all 5120
imp 5121 83
spec 5120 0 288
+ 248 8
= 5124 165
= 0 124
refl 28
law 5127
subst 5126 28 8 288 5128
subst 4817 8 28 5129 4819
= 5124 0
+ 54 45
s 28
s 124
= 0 5134
= 5134 0
+ 45 54
+ 8 101
+ 5138 54
= 5139 0
+ 0 595
= 5087 888
spec 37 0 288
spec 36 54 5143
spec 5142 20 5144
+ 0 5067
+ 8 4344
= 5147 11
= 102 1191
spec 18 20 288
spec 5149 54 5150
refl 5146
law 5152
subst 5148 5067 595 5151 5153
+ 5138 0
= 5155 5093
spec 26 0 288
spec 25 20 5157
spec 5156 54 5158
subst 5140 5146 5141 5154 5159
subst 5140 5141 5132 5145 5160
s 45
= 0 5139
+ 45 1
s 5164
+ 5138 1
s 5166
= 5167 165
add0 45
law 5169
refl 5165
law 5171
subst 5168 5164 45 5170 5172
addS 45 1
law 5174
subst 5140 5165 5162 5173 5175
refl 5137
law 5177
subst 5163 5137 5162 5176 5178
= 5134 165
spec 5149 0 5150
refl 5133
law 5182
subst 5180 28 45 5181 5183
subst 5136 5162 5137 5179 5184
subst 5136 5137 5132 5161 5185
subst 5135 5133 5132 5186 5183
+ 683 8
= 5188 0
+ 54 124
= 5190 210
refl 5060
law 5192
subst 5191 28 45 5181 5193
= 4853 4829
spec 4860 20 4861
spec 5195 0 5196
subst 5189 5060 5132 5194 5197
= 5124 16
= 0 4344
= 4344 0
= 4352 165
refl 5070
law 5203
subst 5202 1889 20 1891 5204
addS 20 1
law 5206
subst 5201 5070 148 5205 5207
refl 5067
law 5209
subst 5200 5067 148 5208 5210
subst 555 5067 595 5151 5211
refl 149
law 5213
subst 5199 148 595 5212 5214
subst 5131 5059 5132 5198 5215
subst 5131 5132 5133 5187 5216
subst 5125 28 8 5130 5217
mp 150 5123 5218
intro 5219
mp 5122 288 5220
intro 5221
gen 5222
mp 96 288 5223
intro 5224
dne 5225
intro 5226
gen 5227
gen 5228
mp 156 5118 5229
intro 5230
= 4254 135
imp 5232 83
all 5233
imp 5234 83
= 4266 4093
imp 5236 83
all 5237
imp 5238 83
+ 4160 1127
+ 4093 5240
= 5241 135
spec 5237 5240 288
+ 4165 64
+ 4112 5244
* 0 101
= 5245 5246
+ 221 8
= 0 221
+ 220 20
= 0 5250
refl 5248
law 5252
subst 5251 5248 116 288 5253
refl 116
law 5255
subst 5249 116 5248 5254 5256
* 5250 8
+ 4165 5258
+ 4112 5259
* 5250 0
= 5260 5261
= 0 1068
refl 102
law 5264
subst 5263 102 20 288 5265
subst 1129 20 102 5266 3988
= 5260 0
* 101 221
+ 4160 5269
+ 4538 5270
+ 64 5271
* 5248 102
* 5250 1068
= 0 5274
= 5274 0
+ 8 221
* 5277 1191
+ 20 220
* 5279 1182
= 5280 0
+ 64 4160
+ 4538 5269
+ 5282 5283
* 8 20
+ 5285 4165
* 116 220
+ 4545 5287
+ 5286 5288
= 5289 0
+ 4160 5283
+ 64 5291
+ 4165 5288
+ 5285 5293
+ 5285 0
= 5294 5295
+ 4165 4583
+ 4545 4166
= 5297 5298
+ 5269 11
+ 5269 0
+ 8 5301
= 5300 5302
all 5303
spec 37 4160 288
spec 5304 4538 5305
spec 5299 5269 5306
refl 5292
law 5308
subst 5296 5291 5271 5307 5309
+ 5286 0
+ 5285 4166
= 5311 5312
* 20 101
+ 5314 8
+ 5315 0
+ 5314 11
= 5316 5317
all 5318
spec 26 64 288
spec 5319 4160 5320
spec 5313 5283 5321
subst 5290 5292 5272 5310 5322
* 8 1191
* 221 1191
+ 5324 5325
* 20 1182
* 220 1182
+ 5327 5328
= 5329 0
+ 5282 5325
+ 5286 5328
= 5332 5311
= 5328 0
+ 228 4093
+ 1095 4112
= 5336 0
+ 4538 4093
+ 4545 4112
= 5339 4583
spec 4595 101 4596
refl 5338
law 5342
subst 5340 4093 5269 5341 5343
+ 0 4112
= 5336 5345
refl 5335
law 5347
subst 5346 228 4538 4597 5348
subst 5337 5338 5283 5344 5349
* 220 11
+ 1095 226
= 5351 5352
* 1314 11
+ 4034 4585
= 5354 5355
all 5356
spec 74 221 288
spec 5357 0 5358
spec 5353 101 5359
subst 5334 5335 5283 5350 5360
refl 5331
law 5362
subst 5333 5325 5283 5361 5363
+ 0 5328
= 5329 5365
= 5327 0
+ 59 4160
+ 69 4165
= 5369 4167
= 70 4342
spec 66 8 288
spec 5371 0 5372
refl 5368
law 5374
subst 5370 59 64 5373 5375
* 101 11
+ 137 1125
= 5377 5378
all 5379
spec 74 8 288
spec 5380 0 5381
spec 72 101 5382
subst 5367 5368 5282 5376 5383
refl 5326
law 5385
subst 5366 5324 5282 5384 5386
subst 5330 5331 5284 5364 5387
* 5279 0
+ 70 226
= 5389 5390
* 124 0
+ 1125 59
= 5392 5393
all 5394
spec 80 8 288
spec 5395 221 5396
spec 5391 1191 5397
subst 5281 5326 5284 5388 5398
subst 5281 5284 5272 5323 5399
* 5277 102
* 5279 1068
= 5402 5389
refl 5401
law 5404
subst 5403 102 1191 4832 5405
* 0 1068
= 5274 5407
+ 0 220
= 4665 5409
spec 18 221 288
spec 5410 8 5411
refl 5273
law 5413
subst 5408 5248 5277 5412 5414
subst 5276 5401 5278 5406 5415
subst 5276 5278 5272 5400 5416
subst 5275 5273 5272 5417 5414
+ 4538 4160
+ 64 5419
+ 5269 5420
+ 4545 4165
+ 5285 5422
+ 5287 5423
= 5424 0
+ 5269 5419
+ 64 5426
+ 5287 5422
+ 5285 5428
= 5429 5295
= 5428 0
+ 5269 4160
+ 4538 5432
+ 5287 4165
+ 4545 5434
= 5435 4583
+ 5287 0
+ 0 5287
= 5437 5438
spec 18 5269 288
spec 5439 4160 5440
refl 5433
law 5442
subst 5436 5432 5270 5441 5443
+ 5287 4583
+ 4545 5437
= 5445 5446
* 221 1314
+ 5448 11
+ 5448 0
+ 8 5450
= 5449 5451
all 5452
spec 37 5269 288
spec 5453 4538 5454
spec 5447 4160 5455
subst 5431 5433 5271 5444 5456
refl 5427
law 5458
subst 5430 5426 5271 5457 5459
+ 5287 5295
+ 5285 5437
= 5461 5462
spec 5453 64 5454
spec 5463 5419 5464
subst 5425 5427 5272 5460 5465
* 5248 0
+ 4160 5467
+ 5269 5468
+ 5287 5259
= 5470 5437
= 5259 0
+ 64 4538
+ 4160 5473
+ 5285 4545
+ 4165 5475
= 5476 0
+ 4160 4538
+ 64 5478
+ 4165 4545
+ 5285 5480
= 5481 5295
spec 4168 4538 4169
refl 5479
law 5484
subst 5482 5478 5419 5483 5485
+ 4165 5295
= 5487 5312
spec 5304 64 5305
spec 5488 4538 5489
subst 5477 5479 5420 5486 5490
= 5259 4166
= 5258 0
* 5277 0
* 5279 8
= 5495 0
+ 59 228
+ 69 1095
= 5498 0
+ 64 228
+ 5285 1095
= 5501 5295
refl 5500
law 5503
subst 5502 228 4538 4597 5504
+ 0 1095
= 5498 5506
refl 5497
law 5508
subst 5507 59 64 5373 5509
subst 5499 5500 5473 5505 5510
spec 5391 0 5397
subst 5496 5497 5473 5511 5512
= 5258 64
refl 5467
law 5515
subst 5514 5248 5277 5412 5516
subst 5493 5494 5473 5513 5517
refl 5468
law 5519
subst 5492 5467 5473 5518 5520
subst 5472 5474 5420 5491 5521
refl 5469
law 5523
subst 5471 5468 5420 5522 5524
+ 0 5259
= 5260 5526
+ 4093 5468
refl 5528
law 5529
subst 5527 4093 5269 5341 5530
subst 5268 5469 5421 5525 5531
subst 5268 5421 5272 5466 5532
subst 5268 5272 5273 5418 5533
subst 5262 102 20 5267 5534
subst 5247 5248 116 5257 5535
mp 5242 5243 5536
intro 5537
mp 5239 288 5538
intro 5539
gen 5540
mp 105 288 5541
intro 5542
dne 5543
mp 5235 288 5544
intro 5545
gen 5546
mp 120 288 5547
intro 5548
dne 5549
intro 5550
intro 5551
gen 5552
gen 5553
gen 5554
gen 5555
mp 147 5231 5556
intro 5557
+ 221 101
+ 5559 0
= 5560 122
imp 5561 83
all 5562
imp 5563 83
+ 220 116
+ 5565 0
= 5566 5559
imp 5567 83
all 5568
imp 5569 83
+ 5559 11
= 5571 122
spec 5568 11 288
+ 5565 21
= 5574 1191
+ 5250 0
= 5574 5576
= 5574 0
+ 101 221
+ 8 5579
+ 0 5580
+ 5248 102
+ 5250 1068
= 0 5583
= 5583 0
+ 5277 1191
+ 5279 1182
= 5587 0
+ 0 5579
+ 8 5589
spec 5095 0 5096
spec 35 5579 5591
+ 221 1191
+ 8 5593
+ 220 1182
+ 20 5595
= 5596 28
= 5595 0
+ 0 5559
+ 8 5565
= 5600 11
spec 5410 101 5411
refl 5599
law 5603
subst 5601 5559 5579 5602 5604
+ 1314 11
+ 8 4615
= 5606 5607
all 5608
spec 37 221 288
spec 5609 0 5610
spec 4667 101 5611
subst 5598 5599 5589 5605 5612
refl 5594
law 5614
subst 5597 5593 5589 5613 5615
+ 5279 0
+ 20 4665
= 5617 5618
+ 124 0
= 5620 5092
all 5621
spec 26 8 288
spec 5622 221 5623
spec 5619 1191 5624
subst 5588 5594 5590 5616 5625
subst 5588 5590 5581 5592 5626
+ 5277 102
+ 5279 1068
= 5629 5617
refl 5628
law 5631
subst 5630 102 1191 4832 5632
+ 0 1068
= 5583 5634
refl 5582
law 5636
subst 5635 5248 5277 5412 5637
subst 5585 5628 5586 5633 5638
subst 5585 5586 5581 5627 5639
subst 5584 5582 5581 5640 5637
+ 5579 16
+ 116 220
+ 5643 1246
= 5644 0
+ 0 5277
+ 101 5646
+ 8 5279
+ 116 5648
= 5649 0
+ 101 5277
+ 0 5651
+ 116 5279
+ 8 5653
= 5654 11
+ 116 28
+ 20 117
= 5656 5657
spec 4842 8 4843
spec 5658 221 5659
refl 5652
law 5661
subst 5655 5651 5580 5660 5662
+ 116 11
+ 8 117
= 5664 5665
spec 4842 0 4843
spec 5666 5277 5667
subst 5650 5652 5581 5663 5668
+ 221 16
+ 101 5670
+ 220 1246
+ 116 5672
= 5673 117
= 5672 0
+ 0 5248
+ 8 5250
= 5677 11
refl 5676
law 5679
subst 5678 5248 5277 5412 5680
spec 4667 8 5611
subst 5675 5676 5646 5681 5682
refl 5671
law 5684
subst 5674 5670 5646 5683 5685
+ 5643 0
+ 116 4665
= 5687 5688
+ 5248 0
= 5690 4839
all 5691
spec 26 101 288
spec 5692 221 5693
spec 5689 16 5694
subst 5645 5671 5647 5686 5695
subst 5645 5647 5581 5669 5696
+ 5579 11
+ 5643 21
= 5699 5687
refl 5698
law 5701
subst 5700 11 16 5055 5702
+ 0 21
= 5574 5704
refl 5571
law 5706
subst 5705 5559 5579 5602 5707
subst 5578 5698 5642 5703 5708
subst 5578 5642 5581 5697 5709
subst 5578 5581 5582 5641 5710
subst 5577 102 20 5267 5711
subst 5575 5248 116 5257 5712
mp 5572 5573 5713
intro 5714
mp 5570 288 5715
intro 5716
gen 5717
mp 105 288 5718
intro 5719
dne 5720
mp 5564 288 5721
intro 5722
gen 5723
mp 120 288 5724
intro 5725
dne 5726
intro 5727
intro 5728
gen 5729
gen 5730
gen 5731
gen 5732
mp 134 5558 5733
intro 5734
= 117 20
imp 5736 83
all 5737
imp 5738 83
= 5664 20
spec 3027 11 288
+ 221 21
= 5742 0
= 5742 16
= 0 116
= 0 3030
refl 1068
law 5747
subst 5746 1068 101 288 5748
refl 101
law 5750
subst 5745 101 1068 5749 5751
+ 0 1182
+ 1068 0
+ 3030 8
= 0 5755
= 5755 0
= 2976 0
+ 8 4345
spec 35 116 5591
+ 20 5248
= 5761 28
spec 4565 0 4566
refl 5665
law 5764
subst 5762 117 4345 5763 5765
+ 20 281
= 3918 5767
spec 5622 116 5623
spec 5768 0 5769
subst 5758 5665 5759 5766 5770
subst 5758 5759 5753 5760 5771
= 5755 16
spec 4565 8 4566
refl 5754
law 5775
subst 5773 1068 1182 5774 5776
subst 5757 3913 5753 5772 5777
subst 5756 5754 5753 5778 5776
+ 116 16
+ 221 1246
= 5781 0
+ 8 3030
= 5783 11
refl 5634
law 5785
subst 5784 1068 1182 5774 5786
spec 4668 0 4669
spec 4841 8 5788
subst 5782 5634 5753 5787 5789
= 5742 281
refl 5664
law 5792
subst 5791 11 16 5055 5793
subst 5743 5780 5753 5790 5794
subst 5743 5753 5754 5779 5795
subst 5744 1068 101 5752 5796
subst 5743 102 20 5267 5797
mp 5740 5741 5798
intro 5799
mp 3029 288 5800
intro 5801
gen 5802
mp 105 288 5803
intro 5804
dne 5805
mp 5739 288 5806
intro 5807
gen 5808
mp 105 288 5809
intro 5810
dne 5811
intro 5812
intro 5813
gen 5814
gen 5815
gen 5816
mp 115 5735 5817
intro 5818
= 755 0
spec 95 1 288
= 1889 0
subst 5822 8 0 288 757
mp 5820 5821 5823
intro 5824
intro 5825
gen 5826
gen 5827
mp 100 5819 5828
intro 5829
spec 89 0 288
mp 6 5831 4725
intro 5832
gen 5833
mp 92 5830 5834
intro 5835
spec 84 1 288
mp 3 5837 567
intro 5838
gen 5839
mp 87 5836 5840
intro 5841
* 202 8
= 5843 0
* 0 21
* 8 202
= 5846 0
+ 4342 64
+ 4160 5285
= 5849 0
+ 70 64
+ 137 5285
= 5852 4527
spec 66 0 288
spec 65 8 5854
refl 5851
law 5856
subst 5853 64 59 5855 5857
+ 0 5285
= 5849 5859
spec 65 20 5854
refl 5848
law 5862
subst 5860 4342 70 5861 5863
subst 5850 5851 77 5858 5864
* 8 102
+ 4160 59
= 5866 5867
spec 74 0 288
spec 73 20 5869
spec 5868 8 5870
subst 5847 5848 77 5865 5871
* 202 0
* 0 202
= 5873 5874
spec 66 21 288
spec 5875 0 5876
subst 5844 5845 77 5872 5877
gen 5878
gen 5879
gen 5880
mp 81 5842 5881
intro 5882
* 20 5026
* 20 165
+ 69 5885
= 5884 5886
imp 72 5887
all 5888
* 8 2
* 8 1
+ 59 5891
= 5890 5892
ind 72
* 20 755
= 5895 0
= 69 0
+ 59 1
+ 69 1
= 5899 4439
* 20 1
= 0 5901
mul0 8
law 5903
refl 5891
law 5905
subst 5902 5891 1 5904 5906
refl 5898
law 5908
subst 5900 1 5891 5907 5909
= 0 5899
add0 59
law 5912
subst 5911 5898 59 5913 5909
subst 5897 5898 5892 5910 5914
= 5895 70
refl 5890
law 5917
subst 5916 2 0 567 5918
subst 5896 59 5892 5915 5919
mp 5893 5894 5920
* 101 5039
= 5922 0
* 20 12
* 101 332
= 5925 0
+ 68 20
* 101 21
+ 5928 101
= 5929 0
+ 71 20
+ 4444 137
+ 5932 101
= 5933 0
+ 70 20
+ 69 5935
+ 137 101
+ 4444 5937
= 5938 4449
* 101 9
= 0 5940
mulS 20 0
law 5942
refl 5885
law 5944
subst 5941 5885 5935 5943 5945
refl 5936
law 5947
subst 5939 5935 5885 5946 5948
+ 5932 0
+ 4444 4527
= 5950 5951
* 116 101
+ 5953 8
+ 5954 0
+ 5953 11
= 5955 5956
all 5957
spec 26 69 288
spec 5958 70 5959
spec 5952 20 5960
subst 5934 5936 5886 5949 5961
= 5929 1191
refl 5927
law 5964
subst 5963 68 71 288 5965
subst 5930 5931 5886 5962 5966
mulS 20 11
law 5968
subst 5926 5927 5886 5967 5969
= 5922 1125
addS 8 0
law 5972
refl 5884
law 5974
subst 5971 5026 12 5973 5975
subst 5923 5924 5886 5970 5976
intro 5977
gen 5978
mp 5889 5921 5979
gen 5980
gen 5981
mp 75 5883 5982
intro 5983
* 8 165
* 165 8
= 5985 5986
imp 65 5987
all 5988
* 0 1
= 5990 51
ind 65
= 5891 0
= 0 394
refl 51
law 5995
subst 5994 51 1 769 5996
mul0 0
law 5998
subst 5993 1 51 5997 5999
mp 5991 5992 6000
* 20 9
= 6002 0
+ 59 8
+ 69 20
= 6005 0
+ 64 8
* 9 20
= 0 6008
spec 62 0 288
spec 61 8 6010
refl 5986
law 6012
subst 6009 5986 6007 6011 6013
= 6005 45
refl 6004
law 6016
subst 6015 59 64 288 6017
subst 6006 6007 5986 6014 6018
mulS 8 0
law 6020
subst 6003 6004 5986 6019 6021
intro 6022
gen 6023
mp 5989 6001 6024
gen 6025
mp 67 5984 6026
intro 6027
* 9 165
+ 5985 165
= 6029 6030
imp 61 6031
all 6032
* 165 1
+ 5990 1
= 6034 6035
ind 61
* 9 1
= 6038 0
+ 5891 1
= 0 6040
add0 5990
law 6042
refl 6035
law 6044
subst 6041 6035 5990 6043 6045
= 0 5891
refl 5990
law 6048
subst 6047 5990 1 5999 6049
subst 865 5990 6035 6046 6050
mul0 165
law 6052
subst 6039 1 6035 6051 6053
mp 6036 6037 6054
* 148 9
= 6056 0
+ 58 9
* 148 8
+ 6059 148
= 6060 0
+ 60 9
+ 69 8
+ 6063 148
= 6064 0
+ 60 8
s 6066
+ 6063 20
s 6068
= 6069 0
+ 6004 0
s 6071
+ 6005 8
s 6073
= 6074 0
+ 6004 165
+ 6005 9
= 6077 380
= 0 6002
refl 5985
law 6080
subst 6079 5985 6004 6021 6081
refl 6076
law 6083
subst 6078 6004 5985 6082 6084
= 0 6077
addS 6004 0
law 6087
subst 6086 6076 6072 6088 6084
subst 6075 6076 6030 6085 6089
= 6069 165
+ 6063 0
+ 4439 8
= 6092 6093
+ 4444 8
+ 6095 0
+ 4449 8
= 6096 6097
all 6098
spec 32 59 288
spec 6099 0 6100
spec 6094 8 6101
refl 6067
law 6103
subst 6091 6066 6071 6102 6104
subst 6070 6072 6030 6090 6105
addS 60 8
law 6107
subst 6065 6067 6030 6106 6108
= 6060 5031
refl 6058
law 6111
subst 6110 58 60 288 6112
subst 6061 6062 6030 6109 6113
mulS 9 0
law 6115
subst 6057 6058 6030 6114 6116
intro 6117
gen 6118
mp 6033 6055 6119
gen 6120
mp 63 6028 6121
intro 6122
* 54 165
= 6124 165
imp 56 6125
all 6126
* 54 1
= 6128 1
ind 56
mul0 54
law 6131
mp 6129 6130 6132
* 54 9
= 6134 0
= 390 0
s 668
s 599
= 6138 0
s 55
s 389
= 6141 165
refl 6140
law 6143
subst 6142 55 0 288 6144
= 6138 165
add0 55
law 6147
refl 6137
law 6149
subst 6146 668 55 6148 6150
subst 6139 6140 165 6145 6151
addS 55 1
law 6153
subst 6136 6137 165 6152 6154
mulS 54 0
law 6156
subst 6135 489 165 6155 6157
intro 6158
gen 6159
mp 6127 6133 6160
mp 57 6123 6161
intro 6162
* 1 165
= 6164 1
imp 52 6165
all 6166
* 1 1
= 6168 1
ind 52
mul0 1
law 6171
mp 6169 6170 6172
* 1 9
= 6174 0
= 395 0
add0 51
law 6177
subst 6176 51 1 288 6178
mulS 1 0
law 6180
subst 6175 488 1 6179 6181
intro 6182
gen 6183
mp 6167 6173 6184
mp 53 6163 6185
intro 6186
= 102 28
imp 6188 3983
= 117 11
imp 6190 1015
all 6191
spec 43 20 288
spec 6192 8 6193
spec 6189 0 6194
= 124 0
= 5138 0
spec 17 8 4740
subst 6197 16 11 6198 288
subst 6196 45 11 6199 5181
mp 39 6195 6200
intro 6201
gen 6202
gen 6203
gen 6204
mp 50 6187 6205
intro 6206
+ 20 165
= 6208 5026
imp 6209 40
imp 41 6210
all 6211
= 755 2
imp 6213 93
ind 41
subst 5822 2 0 567 288
subst 201 755 0 6216 5046
intro 6217
mp 6214 6215 6218
= 5133 12
inj 28 11
law 6221
+ 101 9
= 6223 0
subst 6224 5026 12 5973 288
= 0 6223
addS 20 0
law 6227
refl 6208
law 6229
subst 6226 6208 5133 6228 6230
subst 5136 6208 12 6225 6231
mp 6220 6222 6232
mp 39 288 6233
intro 6234
intro 6235
gen 6236
mp 6212 6219 6237
gen 6238
gen 6239
mp 44 6207 6240
intro 6241
+ 101 21
= 6243 0
+ 202 8
= 6245 0
+ 20 102
= 2966 6247
spec 5622 20 5623
spec 6248 0 6249
= 6245 16
spec 5149 8 5150
refl 22
law 6253
subst 6251 21 1246 6252 6254
subst 6246 3133 34 6250 6255
= 0 6245
+ 101 28
= 1067 6258
= 5754 5664
all 6260
spec 26 20 288
spec 6261 8 6262
spec 6259 0 6263
subst 6257 22 23 6264 6254
subst 6244 22 34 6256 6265
gen 6266
gen 6267
gen 6268
mp 38 6242 6269
intro 6270
+ 20 16
+ 124 20
= 0 6273
spec 6261 0 6262
spec 5621 8 6275
refl 29
law 6277
subst 6274 29 6272 6276 6278
= 6243 102
refl 23
law 6281
subst 6280 11 16 5055 6282
subst 6244 6272 29 6279 6283
subst 6246 23 29 6284 6264
gen 6285
gen 6286
gen 6287
mp 33 6271 6288
intro 6289
+ 21 165
+ 20 5026
= 6291 6292
imp 24 6293
all 6294
+ 11 1
+ 8 2
= 6296 6297
ind 24
+ 21 1
= 6300 0
= 21 28
= 0 755
refl 2
law 6304
subst 6303 2 0 567 6305
refl 11
law 6307
subst 6302 0 2 6306 6308
add0 11
law 6310
subst 6301 11 6297 6309 6311
mp 6298 6299 6312
+ 202 9
= 6314 0
s 22
s 6245
= 6317 0
s 23
s 6243
= 6320 0
+ 20 12
+ 101 332
= 6323 102
= 0 5039
subst 6325 5026 12 5973 5102
refl 6322
law 6327
subst 6324 12 5026 6326 6328
= 0 6323
addS 20 11
law 6331
subst 6330 6322 6319 6332 6328
subst 6321 6322 6292 6329 6333
= 6317 165
refl 6316
law 6336
subst 6335 22 23 288 6337
subst 6318 6319 6292 6334 6338
addS 21 0
law 6340
subst 6315 6316 6292 6339 6341
intro 6342
gen 6343
mp 6295 6313 6344
gen 6345
gen 6346
mp 27 6290 6347
intro 6348
+ 165 8
= 5026 6350
imp 17 6351
all 6352
= 2 5
ind 17
= 0 749
refl 5
law 6357
subst 6356 5 0 4725 6358
subst 5820 0 5 6359 567
mp 6354 6355 6360
s 16
+ 9 20
= 0 6363
spec 14 0 288
spec 13 8 6365
refl 6350
law 6367
subst 6364 6350 6362 6366 6368
= 332 165
refl 12
law 6371
subst 6370 11 16 288 6372
subst 887 6362 6350 6369 6373
subst 5040 12 6350 6374 5973
intro 6375
gen 6376
mp 6353 6361 6377
gen 6378
mp 19 6349 6379
intro 6380
+ 9 165
s 5026
= 6382 6383
imp 13 6384
all 6385
+ 165 1
= 6387 4745
ind 13
+ 9 1
= 6390 0
subst 4993 0 2 6306 5015
add0 165
law 6393
subst 6391 165 4745 6392 6394
mp 6388 6389 6395
+ 148 9
= 6397 0
s 10
s 5041
= 6400 0
s 12
s 332
= 6403 165
refl 6402
law 6405
subst 6404 12 5026 6326 6406
= 6400 165
refl 6399
law 6409
subst 6408 10 12 288 6410
subst 6401 6402 6383 6407 6411
addS 9 0
law 6413
subst 6398 6399 6383 6412 6414
intro 6415
gen 6416
mp 6386 6396 6417
gen 6418
mp 15 6381 6419
intro 6420
+ 1 165
= 6422 165
imp 6 6423
all 6424
ind 6
mp 604 6426 574
+ 1 9
= 6428 0
s 5
s 749
= 6431 165
refl 6430
law 6433
subst 6432 5 0 288 6434
addS 1 0
law 6436
subst 6429 6430 165 6435 6437
intro 6438
gen 6439
mp 6425 6427 6440
mp 7 6421 6441
intro 6442
gen 567
mp 4 6443 6444"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((n0 * n4) = n2) → (((n1 * n4) = n3) → (((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (((n0 * n4) = n2) → (((n1 * n4) = n3) → (((∃ n5 : Nat, ((n0 + n5) = n1)) → (∃ n5 : Nat, ((n2 + n5) = n3))) ∧ ((∃ n5 : Nat, ((n2 + n5) = n3)) → (∃ n5 : Nat, ((n0 + n5) = n1)))))))))))) :=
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
