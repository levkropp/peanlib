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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
v n6
+ 15 2
v n5
= 16 17
imp 18 6
all 19
imp 20 6
v n2
+ 22 2
v n3
= 23 24
imp 25 6
all 26
imp 27 6
* 15 10
* 22 4
+ 29 30
+ 31 2
* 17 10
* 24 4
+ 33 34
= 32 35
imp 36 6
all 37
imp 38 6
imp 28 39
imp 21 40
s 22
+ 42 2
= 43 24
imp 44 6
all 45
imp 46 6
s 31
+ 48 2
= 49 35
imp 50 6
all 51
imp 52 6
imp 47 53
imp 21 54
imp 55 6
imp 41 56
imp 57 6
imp 14 58
imp 9 59
all 60
all 61
all 62
all 63
all 64
all 65
* 10 2
= 67 24
imp 68 6
all 69
imp 70 6
= 67 22
imp 72 6
all 73
imp 74 6
= 2 1
imp 75 76
imp 71 77
all 78
* 22 1
* 0 10
+ 80 81
+ 82 2
* 0 1
+ 84 81
= 83 85
imp 86 6
all 87
imp 88 6
= 10 0
imp 76 6
imp 90 91
imp 92 6
imp 89 93
imp 79 94
all 95
all 96
imp 97 6
imp 66 98
imp 99 6"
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
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
imp 188 105
imp 109 201
all 202
all 203
= 10 20
imp 205 95
all 206
imp 207 95
imp 184 208
all 209
all 210
imp 196 95
imp 212 188
all 213
all 214
= 113 8
= 20 0
+ 113 20
= 218 11
imp 217 219
imp 216 220
all 221
all 222
all 223
all 224
+ 57 0
= 177 226
all 227
* 1 20
+ 229 0
= 8 230
imp 105 231
all 232
all 233
all 234
v n6
v n5
+ 236 237
= 238 20
+ 128 113
= 240 8
* 236 0
+ 242 128
* 237 0
+ 244 113
+ 243 245
+ 76 8
= 246 247
imp 241 248
imp 239 249
all 250
all 251
all 252
all 253
all 254
all 255
all 256
s 128
+ 258 0
= 259 113
imp 260 95
all 261
imp 262 95
= 226 20
imp 264 95
all 265
imp 266 95
s 147
+ 268 0
= 269 149
imp 270 95
all 271
imp 272 95
imp 109 273
imp 267 274
imp 263 275
all 276
all 277
all 278
all 279
* 113 20
= 281 65
imp 217 282
imp 216 283
all 284
all 285
all 286
all 287
* 237 128
= 289 20
* 237 113
= 291 8
* 128 0
+ 293 113
* 237 294
= 295 247
imp 292 296
imp 290 297
all 298
all 299
all 300
all 301
all 302
all 303
= 65 113
imp 305 95
all 306
imp 307 95
= 65 20
imp 309 95
all 310
imp 311 95
= 0 57
imp 312 313
imp 308 314
all 315
* 20 57
* 1 8
+ 317 318
+ 319 0
* 1 57
+ 321 318
= 320 322
imp 323 95
all 324
imp 325 95
= 8 1
imp 313 95
imp 327 328
imp 329 95
imp 326 330
imp 316 331
all 332
all 333
= 226 128
imp 335 95
all 336
imp 337 95
= 226 8
imp 339 95
all 340
imp 341 95
+ 236 0
= 343 237
imp 344 95
all 345
imp 346 95
= 28 113
imp 348 95
all 349
imp 350 95
* 236 8
* 20 128
+ 352 353
+ 354 0
* 237 8
* 113 128
+ 356 357
= 355 358
imp 359 95
all 360
imp 361 95
imp 351 362
imp 347 363
= 161 113
imp 365 95
all 366
imp 367 95
s 354
+ 369 0
= 370 358
imp 371 95
all 372
imp 373 95
imp 368 374
imp 347 375
imp 376 95
imp 364 377
imp 378 95
imp 342 379
imp 338 380
all 381
all 382
all 383
all 384
all 385
all 386
hyp
+ 352 0
= 389 356
imp 390 95
all 391
imp 392 95
+ 353 0
= 394 357
imp 395 95
all 396
imp 397 95
* 236 20
= 11 399
imp 400 95
all 401
imp 402 95
* 113 237
+ 404 0
* 128 237
= 405 406
imp 407 95
all 408
imp 409 95
+ 8 404
+ 411 0
+ 399 406
= 412 413
imp 414 95
all 415
imp 416 95
imp 410 417
imp 403 418
* 128 236
+ 420 0
* 237 236
= 421 422
imp 423 95
all 424
imp 425 95
+ 8 420
+ 427 0
+ 20 422
= 428 429
imp 430 95
all 431
imp 432 95
imp 426 433
imp 188 434
all 435
v n7
* 236 437
= 114 438
imp 439 95
all 440
imp 441 95
+ 8 113
+ 443 0
+ 20 438
= 444 445
imp 446 95
all 447
imp 448 95
imp 442 449
imp 188 450
all 451
all 452
* 8 113
= 114 128
imp 455 95
all 456
imp 457 95
+ 20 128
= 444 459
imp 460 95
all 461
imp 462 95
imp 458 463
imp 188 464
all 465
all 466
all 467
* 20 113
s 459
+ 470 0
= 471 443
imp 472 95
all 473
imp 474 95
imp 475 95
+ 113 237
s 477
+ 478 0
= 479 8
imp 480 95
all 481
imp 482 95
imp 483 95
= 11 477
imp 485 95
all 486
imp 487 95
imp 484 488
spec 214 443 388
spec 489 45 490
+ 459 443
s 492
+ 493 0
= 494 492
imp 495 95
all 496
imp 497 95
+ 443 45
spec 173 499 388
+ 443 470
+ 501 0
= 502 492
imp 503 95
all 504
imp 505 95
= 494 501
imp 507 95
all 508
imp 509 95
+ 477 459
s 511
+ 512 0
+ 459 478
= 513 514
imp 515 95
all 516
imp 517 95
+ 514 0
= 519 8
imp 520 95
all 521
imp 522 95
= 513 8
imp 524 95
all 525
imp 526 95
imp 523 527
imp 518 528
+ 128 236
+ 530 477
s 531
+ 532 0
= 533 20
imp 534 95
all 535
imp 536 95
= 533 8
imp 538 95
all 539
imp 540 95
imp 109 541
imp 537 542
all 543
s 443
+ 45 545
s 499
spec 126 547 388
spec 544 546 548
spec 529 499 549
+ 547 1
= 551 546
spec 508 1 388
+ 493 1
= 554 0
* 57 8
* 57 20
* 57 113
+ 558 57
+ 557 559
+ 556 560
+ 61 561
= 0 501
= 501 0
* 1 113
+ 565 1
+ 557 566
+ 318 567
+ 61 568
+ 229 559
+ 556 570
+ 54 571
+ 569 572
+ 568 571
= 574 561
+ 57 1
= 576 57
* 1 128
+ 578 1
+ 558 579
+ 229 580
* 57 128
+ 582 57
+ 565 583
+ 557 584
+ 581 585
+ 558 583
+ 557 587
= 586 588
+ 61 581
+ 54 585
+ 590 591
+ 61 588
= 592 593
imp 589 594
imp 577 595
* 1 237
+ 597 1
+ 582 598
+ 565 599
* 57 237
+ 601 57
+ 578 602
+ 558 603
+ 600 604
= 605 8
+ 61 600
+ 54 604
+ 607 608
+ 61 8
= 609 610
imp 606 611
imp 577 612
all 613
= 576 20
* 1 236
+ 616 1
+ 601 617
+ 578 618
* 57 236
+ 620 57
+ 597 621
+ 582 622
+ 619 623
= 624 8
+ 61 619
+ 54 623
+ 626 627
= 628 247
imp 625 629
imp 615 630
all 631
all 632
* 1 437
+ 634 1
+ 620 635
+ 597 636
+ 637 113
= 638 8
+ 61 637
+ 54 113
+ 640 641
= 642 247
imp 639 643
imp 615 644
all 645
all 646
all 647
+ 61 128
+ 649 641
= 650 247
imp 241 651
imp 615 652
all 653
all 654
all 655
all 656
+ 57 237
= 658 20
+ 649 245
= 660 247
imp 241 661
imp 659 662
all 663
all 664
all 665
all 666
all 667
spec 256 57 388
spec 668 1 669
spec 657 568 670
spec 648 571 671
spec 633 57 672
spec 614 561 673
spec 596 0 674
spec 3 57 388
mp 577 675 676
+ 567 570
= 678 560
+ 1 57
= 680 57
+ 580 584
= 682 587
+ 54 580
+ 61 584
+ 684 685
+ 61 587
= 686 687
imp 683 688
imp 681 689
+ 599 603
= 691 8
+ 54 599
+ 61 603
+ 693 694
= 695 610
imp 692 696
imp 681 697
all 698
= 680 20
+ 618 622
= 701 8
+ 54 618
+ 61 622
+ 703 704
= 705 247
imp 702 706
imp 700 707
all 708
all 709
+ 636 113
= 711 8
+ 54 636
+ 61 113
+ 713 714
= 715 247
imp 712 716
imp 700 717
all 718
all 719
all 720
+ 54 128
+ 722 714
= 723 247
imp 241 724
imp 700 725
all 726
all 727
all 728
all 729
+ 1 237
= 731 20
+ 722 245
= 733 247
imp 241 734
imp 732 735
all 736
all 737
all 738
all 739
all 740
spec 256 1 388
spec 741 57 742
spec 730 567 743
spec 721 570 744
spec 710 57 745
spec 699 560 746
spec 690 8 747
spec 6 57 388
mp 681 748 749
+ 566 559
= 751 559
+ 579 583
= 753 583
+ 61 579
+ 54 583
+ 755 756
+ 61 583
= 757 758
imp 754 759
imp 577 760
+ 598 602
= 762 8
+ 61 598
+ 54 602
+ 764 765
= 766 610
imp 763 767
imp 577 768
all 769
+ 617 621
= 771 8
+ 61 617
+ 54 621
+ 773 774
= 775 247
imp 772 776
imp 615 777
all 778
all 779
+ 635 113
= 781 8
+ 61 635
+ 783 641
= 784 247
imp 782 785
imp 615 786
all 787
all 788
all 789
spec 657 566 670
spec 790 559 791
spec 780 57 792
spec 770 559 793
spec 761 20 794
mp 577 795 676
+ 54 1
+ 61 57
+ 797 798
= 799 798
imp 681 800
imp 681 801
= 680 8
= 799 610
imp 803 804
imp 681 805
all 806
= 799 247
imp 803 808
imp 700 809
all 810
all 811
+ 1 113
= 813 8
+ 797 714
= 815 247
imp 814 816
imp 700 817
all 818
all 819
all 820
spec 730 1 743
spec 821 57 822
spec 812 57 823
spec 807 57 824
spec 802 113 825
mp 681 826 749
mp 681 827 749
mp 752 796 828
mp 679 750 829
mp 575 677 830
= 545 572
= 45 569
+ 556 581
= 443 834
= 470 0
+ 834 0
= 501 837
imp 836 838
imp 835 839
= 459 8
= 478 0
= 514 11
imp 842 843
imp 841 844
all 845
= 477 8
+ 477 20
= 848 11
imp 217 849
imp 847 850
all 851
all 852
spec 224 45 388
spec 853 545 854
spec 846 569 855
spec 840 572 856
= 443 0
+ 229 566
+ 318 859
+ 61 860
+ 54 568
+ 861 862
+ 860 568
= 864 568
+ 565 579
+ 229 866
+ 867 581
= 868 581
+ 61 867
+ 54 581
+ 870 871
= 872 590
imp 869 873
imp 577 874
+ 578 598
+ 565 876
+ 877 600
= 878 8
+ 61 877
+ 54 600
+ 880 881
= 882 610
imp 879 883
imp 577 884
all 885
+ 597 617
+ 578 887
+ 888 619
= 889 8
+ 61 888
+ 54 619
+ 891 892
= 893 247
imp 890 894
imp 615 895
all 896
all 897
+ 616 635
+ 597 899
+ 900 113
= 901 8
+ 61 900
+ 903 641
= 904 247
imp 902 905
imp 615 906
all 907
all 908
all 909
spec 657 860 670
spec 910 568 911
spec 898 57 912
spec 886 568 913
spec 875 0 914
mp 577 915 676
+ 859 567
= 917 567
+ 1 1
= 919 1
+ 866 580
= 921 580
+ 54 866
+ 923 684
= 924 684
imp 922 925
imp 920 926
+ 876 599
= 928 8
+ 54 876
+ 930 693
+ 54 8
= 931 932
imp 929 933
imp 920 934
all 935
= 919 20
+ 887 618
= 938 8
+ 54 887
+ 940 703
= 941 247
imp 939 942
imp 937 943
all 944
all 945
+ 899 113
= 947 8
+ 54 899
+ 949 641
= 950 247
imp 948 951
imp 937 952
all 953
all 954
all 955
+ 722 641
= 957 247
imp 241 958
imp 937 959
all 960
all 961
all 962
all 963
spec 741 1 742
spec 964 859 965
spec 956 567 966
spec 946 1 967
spec 936 567 968
spec 927 8 969
spec 3 1 388
mp 920 970 971
+ 566 566
= 973 566
+ 579 579
= 975 579
+ 54 579
+ 977 755
= 978 755
imp 976 979
imp 681 980
+ 598 598
= 982 8
+ 54 598
+ 984 764
= 985 610
imp 983 986
imp 681 987
all 988
+ 617 617
= 990 8
+ 54 617
+ 992 773
= 993 247
imp 991 994
imp 700 995
all 996
all 997
+ 54 635
+ 999 714
= 1000 247
imp 782 1001
imp 700 1002
all 1003
all 1004
all 1005
spec 730 566 743
spec 1006 566 1007
spec 998 57 1008
spec 989 566 1009
spec 981 20 1010
mp 681 1011 749
+ 797 797
= 1013 797
imp 920 1014
imp 920 1015
= 919 8
= 1013 932
imp 1017 1018
imp 920 1019
all 1020
= 1013 247
imp 1017 1022
imp 937 1023
all 1024
all 1025
+ 797 641
= 1027 247
imp 814 1028
imp 937 1029
all 1030
all 1031
all 1032
spec 964 1 965
spec 1033 1 1034
spec 1026 1 1035
spec 1021 1 1036
spec 1016 113 1037
mp 920 1038 971
mp 920 1039 971
mp 974 1012 1040
mp 918 972 1041
mp 865 916 1042
= 20 862
= 0 861
+ 556 867
= 8 1046
= 113 0
+ 1046 0
= 443 1049
imp 1048 1050
imp 1047 1051
= 128 0
= 459 11
imp 1053 1054
imp 40 1055
all 1056
spec 224 0 388
spec 223 20 1058
spec 1057 861 1059
spec 1052 862 1060
= 0 1046
= 1046 0
add0 0
law 1064
+ 0 860
+ 8 867
= 1067 11
= 867 0
add0 1
law 1070
+ 1 859
+ 1 866
= 1073 5
= 866 0
+ 1 566
+ 1 579
= 1077 5
= 579 0
= 579 2
spec 55 113 388
refl 566
law 1082
subst 1080 565 1 1081 1083
subst 1079 919 1 1071 1084
refl 1076
law 1086
subst 1078 566 1 1085 1087
+ 0 579
= 866 1089
spec 55 20 388
refl 859
law 1092
subst 1090 229 1 1091 1093
subst 1075 1076 919 1088 1094
subst 1075 919 1 1071 1095
refl 1072
law 1097
subst 1074 859 1 1096 1098
+ 0 866
= 867 1100
spec 55 8 388
refl 860
law 1103
subst 1101 318 1 1102 1104
subst 1069 1072 919 1099 1105
subst 1069 919 1 1071 1106
refl 1066
law 1108
subst 1068 860 1 1107 1109
+ 0 867
= 1046 1111
spec 62 0 388
refl 861
law 1114
subst 1112 61 0 1113 1115
subst 1063 1066 2 1110 1116
subst 1063 2 0 1065 1117
subst 1062 861 0 1118 1115
mp 1045 1061 1119
+ 318 581
= 0 1121
= 1121 0
+ 1 20
spec 6 20 388
+ 1 568
+ 1 581
= 1127 5
= 581 0
+ 1 567
+ 1 580
= 1131 5
= 580 0
+ 20 1
add0 20
law 1135
+ 20 566
+ 113 579
= 1138 114
refl 1137
law 1140
subst 1139 566 1 1085 1141
= 580 1089
spec 62 20 388
refl 567
law 1145
subst 1143 557 20 1144 1146
subst 1133 1137 1134 1142 1147
subst 1133 1134 20 1136 1148
refl 1130
law 1150
subst 1132 567 20 1149 1151
+ 0 580
= 581 1153
refl 568
law 1155
subst 1154 318 1 1102 1156
subst 1129 1130 1124 1152 1157
subst 1129 1124 20 1125 1158
refl 1126
law 1160
subst 1128 568 20 1159 1161
+ 0 581
= 1121 1163
spec 55 0 388
refl 862
law 1166
subst 1164 54 1 1165 1167
subst 1123 1126 1124 1162 1168
subst 1123 1124 20 1125 1169
subst 1122 862 20 1170 1167
mp 1044 1120 1171
subst 858 863 569 1043 1172
mp 833 857 1173
+ 57 443
+ 57 459
= 1176 0
+ 565 57
+ 229 1178
+ 318 1179
+ 54 1180
+ 558 1
+ 229 1182
+ 556 1183
+ 54 1184
+ 1181 1185
+ 1180 1184
= 1187 571
+ 578 57
+ 565 1189
+ 229 1190
+ 582 1
+ 565 1192
+ 557 1193
+ 1191 1194
= 1195 585
+ 54 1191
+ 54 1194
+ 1197 1198
= 1199 591
imp 1196 1200
imp 920 1201
+ 597 57
+ 578 1203
+ 565 1204
+ 601 1
+ 578 1206
+ 558 1207
+ 1205 1208
= 1209 8
+ 54 1205
+ 54 1208
+ 1211 1212
= 1213 932
imp 1210 1214
imp 920 1215
all 1216
+ 616 57
+ 597 1218
+ 578 1219
+ 620 1
+ 597 1221
+ 582 1222
+ 1220 1223
= 1224 8
+ 54 1220
+ 54 1223
+ 1226 1227
= 1228 247
imp 1225 1229
imp 937 1230
all 1231
all 1232
+ 634 57
+ 616 1234
+ 597 1235
+ 1236 113
= 1237 8
+ 54 1236
+ 1239 641
= 1240 247
imp 1238 1241
imp 937 1242
all 1243
all 1244
all 1245
spec 964 1180 965
spec 1246 1184 1247
spec 1233 1 1248
spec 1217 571 1249
spec 1202 0 1250
mp 920 1251 971
+ 1179 1183
= 1253 570
+ 1190 1193
= 1255 584
+ 54 1190
+ 61 1193
+ 1257 1258
= 1259 685
imp 1256 1260
imp 681 1261
+ 1204 1207
= 1263 8
+ 54 1204
+ 61 1207
+ 1265 1266
= 1267 610
imp 1264 1268
imp 681 1269
all 1270
+ 1219 1222
= 1272 8
+ 54 1219
+ 61 1222
+ 1274 1275
= 1276 247
imp 1273 1277
imp 700 1278
all 1279
all 1280
+ 1235 113
= 1282 8
+ 54 1235
+ 1284 714
= 1285 247
imp 1283 1286
imp 700 1287
all 1288
all 1289
all 1290
spec 730 1179 743
spec 1291 1183 1292
spec 1281 57 1293
spec 1271 570 1294
spec 1262 8 1295
mp 681 1296 749
+ 1178 1182
= 1298 559
+ 1189 1192
= 1300 583
+ 54 1189
+ 54 1192
+ 1302 1303
= 1304 756
imp 1301 1305
imp 920 1306
+ 1203 1206
= 1308 8
+ 54 1203
+ 54 1206
+ 1310 1311
= 1312 932
imp 1309 1313
imp 920 1314
all 1315
+ 1218 1221
= 1317 8
+ 54 1218
+ 54 1221
+ 1319 1320
= 1321 247
imp 1318 1322
imp 937 1323
all 1324
all 1325
+ 1234 113
= 1327 8
+ 54 1234
+ 1329 641
= 1330 247
imp 1328 1331
imp 937 1332
all 1333
all 1334
all 1335
spec 964 1178 965
spec 1336 1182 1337
spec 1326 1 1338
spec 1316 559 1339
spec 1307 20 1340
mp 920 1341 971
+ 54 57
+ 61 1
+ 1343 1344
= 1345 798
imp 577 1346
imp 681 1347
= 576 8
= 1345 610
imp 1349 1350
imp 681 1351
all 1352
= 1345 247
imp 1349 1354
imp 700 1355
all 1356
all 1357
+ 57 113
= 1359 8
+ 1343 714
= 1361 247
imp 1360 1362
imp 700 1363
all 1364
all 1365
all 1366
spec 730 57 743
spec 1367 1 1368
spec 1358 57 1369
spec 1353 57 1370
spec 1348 113 1371
mp 681 1372 749
mp 577 1373 676
mp 1299 1342 1374
mp 1254 1297 1375
mp 1188 1252 1376
= 443 1185
= 57 1181
+ 318 1191
= 57 1380
= 459 0
+ 1380 0
= 1176 1383
imp 1382 1384
imp 1381 1385
= 57 8
= 477 0
+ 57 477
= 1389 11
imp 1388 1390
imp 1387 1391
all 1392
+ 57 20
= 1394 11
imp 217 1395
imp 1387 1396
all 1397
all 1398
spec 224 57 388
spec 1399 443 1400
spec 1393 1181 1401
spec 1386 1185 1402
= 57 1180
= 57 0
+ 318 0
= 57 1406
imp 1405 1407
spec 234 0 388
spec 233 57 1409
spec 1408 1180 1410
= 57 1179
= 57 230
imp 1405 1413
+ 565 0
= 8 1415
imp 105 1416
all 1417
spec 234 8 388
spec 1418 57 1419
spec 1414 1179 1420
= 57 1178
= 57 1415
imp 1405 1423
+ 578 0
= 8 1425
imp 105 1426
all 1427
spec 234 20 388
spec 1428 57 1429
spec 1424 1178 1430
= 57 57
= 57 1425
imp 1405 1433
+ 597 0
= 8 1435
imp 105 1436
all 1437
spec 234 113 388
spec 1438 57 1439
spec 1434 57 1440
refl 57
law 1442
mp 1432 1441 1443
mp 1422 1431 1444
mp 1412 1421 1445
mp 1404 1411 1446
mp 1379 1403 1447
+ 556 859
+ 54 1449
+ 318 1183
+ 54 1451
+ 1450 1452
+ 1449 1451
= 1454 1184
+ 557 866
+ 229 1193
+ 1456 1457
= 1458 1194
+ 54 1456
+ 54 1457
+ 1460 1461
= 1462 1198
imp 1459 1463
imp 920 1464
+ 558 876
+ 565 1207
+ 1466 1467
= 1468 8
+ 54 1466
+ 54 1467
+ 1470 1471
= 1472 932
imp 1469 1473
imp 920 1474
all 1475
+ 582 887
+ 578 1222
+ 1477 1478
= 1479 8
+ 54 1477
+ 54 1478
+ 1481 1482
= 1483 247
imp 1480 1484
imp 937 1485
all 1486
all 1487
+ 601 899
+ 1489 113
= 1490 8
+ 54 1489
+ 1492 641
= 1493 247
imp 1491 1494
imp 937 1495
all 1496
all 1497
all 1498
spec 964 1449 965
spec 1499 1451 1500
spec 1488 1 1501
spec 1476 1184 1502
spec 1465 0 1503
mp 920 1504 971
+ 859 1183
= 1506 1183
+ 866 1193
= 1508 1193
+ 61 866
+ 54 1193
+ 1510 1511
= 1512 1258
imp 1509 1513
imp 577 1514
+ 876 1207
= 1516 8
+ 61 876
+ 54 1207
+ 1518 1519
= 1520 610
imp 1517 1521
imp 577 1522
all 1523
+ 887 1222
= 1525 8
+ 61 887
+ 54 1222
+ 1527 1528
= 1529 247
imp 1526 1530
imp 615 1531
all 1532
all 1533
+ 61 899
+ 1535 641
= 1536 247
imp 948 1537
imp 615 1538
all 1539
all 1540
all 1541
spec 657 859 670
spec 1542 1183 1543
spec 1534 57 1544
spec 1524 1183 1545
spec 1515 8 1546
mp 577 1547 676
+ 566 1182
= 1549 1182
+ 579 1192
= 1551 1192
+ 977 1303
= 1553 1303
imp 1552 1554
imp 920 1555
+ 598 1206
= 1557 8
+ 984 1311
= 1559 932
imp 1558 1560
imp 920 1561
all 1562
+ 617 1221
= 1564 8
+ 992 1320
= 1566 247
imp 1565 1567
imp 937 1568
all 1569
all 1570
+ 999 641
= 1572 247
imp 782 1573
imp 937 1574
all 1575
all 1576
all 1577
spec 964 566 965
spec 1578 1182 1579
spec 1571 1 1580
spec 1563 1182 1581
spec 1556 20 1582
mp 920 1583 971
+ 797 1344
= 1585 1344
imp 920 1586
imp 681 1587
= 1585 610
imp 1017 1589
imp 681 1590
all 1591
= 1585 247
imp 1017 1593
imp 700 1594
all 1595
all 1596
spec 821 1 822
spec 1597 57 1598
spec 1592 1 1599
spec 1588 113 1600
mp 681 1601 749
mp 920 1602 971
mp 1550 1584 1603
mp 1507 1548 1604
mp 1455 1505 1605
= 113 1452
= 8 1450
+ 318 1456
= 20 1609
+ 1609 0
= 459 1611
imp 1053 1612
imp 1610 1613
= 237 0
= 477 11
imp 1615 1616
imp 216 1617
all 1618
= 128 8
= 134 11
imp 217 1621
imp 1620 1622
all 1623
all 1624
spec 224 8 388
spec 1625 113 1626
spec 1619 1450 1627
spec 1614 1452 1628
= 0 1609
= 1609 0
+ 1 8
spec 6 8 388
+ 1 1449
+ 1 1456
= 1635 5
= 1456 0
+ 8 1
add0 8
law 1639
+ 8 859
+ 20 866
= 1642 28
refl 1641
law 1644
subst 1643 859 1 1096 1645
= 1456 1100
spec 62 8 388
refl 1449
law 1649
subst 1647 556 8 1648 1650
subst 1637 1641 1638 1646 1651
subst 1637 1638 8 1640 1652
refl 1634
law 1654
subst 1636 1449 8 1653 1655
+ 0 1456
= 1609 1657
refl 1450
law 1659
subst 1658 54 1 1165 1660
subst 1631 1634 1632 1656 1661
subst 1631 1632 8 1633 1662
subst 1630 1450 8 1663 1660
mp 1608 1629 1664
+ 318 1457
= 0 1666
= 1666 0
spec 6 113 388
+ 1 1451
+ 1 1457
= 1671 5
= 1457 0
+ 1 1183
+ 1 1193
= 1675 5
= 1193 0
+ 1 1182
+ 1 1192
= 1679 5
= 1192 0
+ 113 1
add0 113
law 1683
= 1192 2
spec 62 113 388
refl 1182
law 1687
subst 1685 558 113 1686 1688
subst 1681 1682 113 1684 1689
refl 1678
law 1691
subst 1680 1182 113 1690 1692
+ 0 1192
= 1193 1694
refl 1183
law 1696
subst 1695 229 1 1091 1697
subst 1677 1678 813 1693 1698
subst 1677 813 113 1669 1699
refl 1674
law 1701
subst 1676 1183 113 1700 1702
+ 0 1193
= 1457 1704
refl 1451
law 1706
subst 1705 318 1 1102 1707
subst 1673 1674 813 1703 1708
subst 1673 813 113 1669 1709
refl 1670
law 1711
subst 1672 1451 113 1710 1712
+ 0 1457
= 1666 1714
refl 1452
law 1716
subst 1715 54 1 1165 1717
subst 1668 1670 813 1713 1718
subst 1668 813 113 1669 1719
subst 1667 1452 113 1720 1717
mp 1607 1665 1721
subst 1382 1453 1185 1606 1722
mp 1378 1448 1723
subst 1177 1186 572 1377 1724
spec 227 443 388
subst 836 1175 572 1725 1726
mp 832 1174 1727
subst 564 573 562 831 1728
refl 546
law 1730
subst 563 546 562 1729 1731
+ 54 860
+ 562 1733
+ 561 860
= 1735 561
+ 588 867
= 1737 588
+ 54 867
+ 593 1739
= 1740 593
imp 1738 1741
imp 577 1742
+ 582 602
+ 558 1744
+ 1745 877
= 1746 8
+ 61 1745
+ 54 877
+ 1748 1749
= 1750 610
imp 1747 1751
imp 577 1752
all 1753
+ 601 621
+ 582 1755
+ 1756 888
= 1757 8
+ 61 1756
+ 54 888
+ 1759 1760
= 1761 247
imp 1758 1762
imp 615 1763
all 1764
all 1765
* 57 437
+ 1767 57
+ 620 1768
+ 601 1769
+ 1770 113
= 1771 8
+ 61 1770
+ 1773 641
= 1774 247
imp 1772 1775
imp 615 1776
all 1777
all 1778
all 1779
spec 657 561 670
spec 1780 860 1781
spec 1766 57 1782
spec 1754 561 1783
spec 1743 0 1784
mp 577 1785 676
+ 560 859
= 1787 560
+ 587 866
= 1789 587
+ 687 923
= 1791 687
imp 1790 1792
imp 577 1793
+ 1744 876
= 1795 8
+ 61 1744
+ 1797 930
= 1798 610
imp 1796 1799
imp 577 1800
all 1801
+ 1755 887
= 1803 8
+ 61 1755
+ 1805 940
= 1806 247
imp 1804 1807
imp 615 1808
all 1809
all 1810
+ 1769 113
= 1812 8
+ 61 1769
+ 1814 641
= 1815 247
imp 1813 1816
imp 615 1817
all 1818
all 1819
all 1820
spec 657 560 670
spec 1821 859 1822
spec 1811 57 1823
spec 1802 560 1824
spec 1794 8 1825
mp 577 1826 676
+ 559 566
= 1828 559
+ 583 579
= 1830 583
+ 758 977
= 1832 758
imp 1831 1833
imp 577 1834
+ 602 598
= 1836 8
+ 61 602
+ 1838 984
= 1839 610
imp 1837 1840
imp 577 1841
all 1842
+ 621 617
= 1844 8
+ 61 621
+ 1846 992
= 1847 247
imp 1845 1848
imp 615 1849
all 1850
all 1851
+ 1768 113
= 1853 8
+ 61 1768
+ 1855 641
= 1856 247
imp 1854 1857
imp 615 1858
all 1859
all 1860
all 1861
spec 657 559 670
spec 1862 566 1863
spec 1852 57 1864
spec 1843 559 1865
spec 1835 20 1866
mp 577 1867 676
+ 798 797
= 1869 798
imp 577 1870
imp 577 1871
= 1869 610
imp 1349 1873
imp 577 1874
all 1875
= 1869 247
imp 1349 1877
imp 615 1878
all 1879
all 1880
+ 798 641
= 1882 247
imp 1360 1883
imp 615 1884
all 1885
all 1886
all 1887
spec 657 57 670
spec 1888 1 1889
spec 1881 57 1890
spec 1876 57 1891
spec 1872 113 1892
mp 577 1893 676
mp 577 1894 676
mp 1829 1868 1895
mp 1788 1827 1896
mp 1736 1786 1897
= 1 1733
= 547 562
+ 556 588
= 493 1901
= 1 0
+ 1901 0
= 554 1904
imp 1903 1905
imp 1902 1906
= 512 8
+ 512 1
= 1909 11
imp 1903 1910
imp 1908 1911
all 1912
= 532 8
+ 532 20
= 1915 11
imp 217 1916
imp 1914 1917
all 1918
all 1919
spec 224 547 388
spec 1920 1 1921
spec 1913 562 1922
spec 1907 1733 1923
= 493 0
+ 57 499
+ 57 492
= 1927 0
+ 557 1182
+ 556 1929
+ 61 1930
+ 1181 1931
+ 1180 1930
= 1933 561
+ 558 1192
+ 557 1935
+ 1191 1936
= 1937 588
+ 61 1936
+ 1197 1939
= 1940 593
imp 1938 1941
imp 681 1942
+ 582 1206
+ 558 1944
+ 1205 1945
= 1946 8
+ 61 1945
+ 1211 1948
= 1949 610
imp 1947 1950
imp 681 1951
all 1952
+ 601 1221
+ 582 1954
+ 1220 1955
= 1956 8
+ 61 1955
+ 1226 1958
= 1959 247
imp 1957 1960
imp 700 1961
all 1962
all 1963
+ 1239 714
= 1965 247
imp 1238 1966
imp 700 1967
all 1968
all 1969
all 1970
spec 730 1180 743
spec 1971 1930 1972
spec 1964 57 1973
spec 1953 561 1974
spec 1943 0 1975
mp 681 1976 749
+ 1179 1929
= 1978 560
+ 1190 1935
= 1980 587
+ 61 1935
+ 1257 1982
= 1983 687
imp 1981 1984
imp 681 1985
+ 1204 1944
= 1987 8
+ 61 1944
+ 1265 1989
= 1990 610
imp 1988 1991
imp 681 1992
all 1993
+ 1219 1954
= 1995 8
+ 61 1954
+ 1274 1997
= 1998 247
imp 1996 1999
imp 700 2000
all 2001
all 2002
spec 1291 1929 1292
spec 2003 57 2004
spec 1994 560 2005
spec 1986 8 2006
mp 681 2007 749
+ 61 1192
+ 1302 2009
= 2010 758
imp 1301 2011
imp 681 2012
+ 61 1206
+ 1310 2014
= 2015 610
imp 1309 2016
imp 681 2017
all 2018
+ 61 1221
+ 1319 2020
= 2021 247
imp 1318 2022
imp 700 2023
all 2024
all 2025
+ 1329 714
= 2027 247
imp 1328 2028
imp 700 2029
all 2030
all 2031
all 2032
spec 730 1178 743
spec 2033 1182 2034
spec 2026 57 2035
spec 2019 559 2036
spec 2013 20 2037
mp 681 2038 749
mp 1299 2039 1374
mp 1979 2008 2040
mp 1934 1977 2041
= 499 1931
= 492 0
= 1927 1383
imp 2044 2045
imp 1381 2046
= 511 0
+ 57 511
= 2049 11
imp 2048 2050
imp 1387 2051
all 2052
spec 1399 499 1400
spec 2053 1181 2054
spec 2047 1931 2055
mp 1379 2056 1447
+ 1185 569
+ 1184 568
= 2059 1930
+ 1194 581
= 2061 1936
+ 1198 590
= 2063 1939
imp 2062 2064
imp 681 2065
+ 1208 600
= 2067 8
+ 1212 607
= 2069 610
imp 2068 2070
imp 681 2071
all 2072
+ 1223 619
= 2074 8
+ 1227 626
= 2076 247
imp 2075 2077
imp 700 2078
all 2079
all 2080
+ 1767 1
+ 616 2082
+ 601 2083
+ 2084 113
= 2085 8
+ 54 2084
+ 2087 714
= 2088 247
imp 2086 2089
imp 700 2090
all 2091
all 2092
all 2093
spec 730 1184 743
spec 2094 568 2095
spec 2081 57 2096
spec 2073 1930 2097
spec 2066 0 2098
mp 681 2099 749
+ 1183 567
= 2101 1929
+ 1193 580
= 2103 1935
+ 1258 684
= 2105 1982
imp 2104 2106
imp 577 2107
+ 1207 599
= 2109 8
+ 1266 693
= 2111 610
imp 2110 2112
imp 577 2113
all 2114
+ 1222 618
= 2116 8
+ 1275 703
= 2118 247
imp 2117 2119
imp 615 2120
all 2121
all 2122
+ 2083 113
= 2124 8
+ 61 2083
+ 2126 641
= 2127 247
imp 2125 2128
imp 615 2129
all 2130
all 2131
all 2132
spec 657 1183 670
spec 2133 567 2134
spec 2123 57 2135
spec 2115 1929 2136
spec 2108 8 2137
mp 577 2138 676
+ 1182 566
= 2140 1182
+ 1192 579
= 2142 1192
+ 1303 755
= 2144 2009
imp 2143 2145
imp 681 2146
+ 1206 598
= 2148 8
+ 1311 764
= 2150 610
imp 2149 2151
imp 681 2152
all 2153
+ 1221 617
= 2155 8
+ 1320 773
= 2157 247
imp 2156 2158
imp 700 2159
all 2160
all 2161
+ 2082 113
= 2163 8
+ 54 2082
+ 2165 714
= 2166 247
imp 2164 2167
imp 700 2168
all 2169
all 2170
all 2171
spec 730 1182 743
spec 2172 566 2173
spec 2162 57 2174
spec 2154 1182 2175
spec 2147 20 2176
mp 681 2177 749
+ 1344 797
= 2179 1344
imp 920 2180
imp 577 2181
= 2179 610
imp 1017 2183
imp 577 2184
all 2185
= 2179 247
imp 1017 2187
imp 615 2188
all 2189
all 2190
+ 1344 641
= 2192 247
imp 814 2193
imp 615 2194
all 2195
all 2196
all 2197
spec 657 1 670
spec 2198 1 2199
spec 2191 57 2200
spec 2186 1 2201
spec 2182 113 2202
mp 577 2203 676
mp 920 2204 971
mp 2141 2178 2205
mp 2102 2139 2206
mp 2060 2100 2207
+ 318 1194
= 459 2209
+ 2209 0
= 492 2211
imp 858 2212
imp 2210 2213
= 511 11
imp 1382 2215
imp 847 2216
all 2217
= 530 8
+ 530 20
= 2220 11
imp 217 2221
imp 2219 2222
all 2223
all 2224
spec 224 443 388
spec 2225 45 2226
spec 2218 1185 2227
spec 2214 569 2228
mp 1378 2229 1723
mp 833 2230 1173
subst 2044 2058 1931 2208 2231
mp 2043 2057 2232
subst 1928 1932 562 2042 2233
spec 227 499 388
subst 1925 1926 562 2234 2235
mp 1900 1924 2236
= 1 860
= 1 1406
imp 1903 2239
spec 233 1 1409
spec 2240 860 2241
= 1 859
= 1 230
imp 1903 2244
spec 1418 1 1419
spec 2245 859 2246
= 1 566
= 1 1415
imp 1903 2249
spec 1428 1 1429
spec 2250 566 2251
= 1 1
= 1 1425
imp 1903 2254
spec 1438 1 1439
spec 2255 1 2256
refl 1
law 2258
mp 2253 2257 2259
mp 2248 2252 2260
mp 2243 2247 2261
mp 2238 2242 2262
mp 1899 2237 2263
subst 555 1734 562 1898 2264
subst 555 562 546 1732 2265
mp 552 553 2266
intro 2267
mp 510 550 2268
+ 459 0
= 2270 477
imp 2271 95
all 2272
imp 2273 95
+ 477 8
= 519 2275
imp 2276 95
all 2277
imp 2278 95
imp 483 2279
imp 2274 2280
+ 477 0
= 2282 530
imp 2283 95
all 2284
imp 2285 95
+ 848 0
+ 530 8
= 2287 2288
imp 2289 95
all 2290
imp 2291 95
imp 109 2292
imp 2286 2293
all 2294
+ 530 0
= 2296 113
imp 2297 95
all 2298
imp 2299 95
+ 2220 0
= 2301 136
imp 2302 95
all 2303
imp 2304 95
imp 109 2305
imp 2300 2306
all 2307
all 2308
spec 145 45 388
spec 2309 443 2310
spec 2295 545 2311
spec 2281 45 2312
= 129 8
imp 2314 95
all 2315
imp 2316 95
= 2270 136
imp 2318 95
all 2319
imp 2320 95
imp 2317 2321
imp 351 2322
+ 218 0
+ 128 8
= 2324 2325
imp 2326 95
all 2327
imp 2328 95
imp 109 2329
imp 458 2330
all 2331
spec 145 0 388
spec 144 8 2333
spec 2332 20 2334
spec 2323 113 2335
mp 188 2336 388
mp 458 2337 388
mp 463 2313 2338
mp 475 2339 388
mp 506 2269 2340
mp 498 500 2341
intro 2342
mp 476 491 2343
intro 2344
intro 2345
gen 2346
gen 2347
gen 2348
gen 2349
spec 468 469 2350
spec 453 454 2351
spec 436 293 2352
spec 419 244 2353
mp 393 2354 388
mp 398 2355 388
intro 2356
= 129 128
imp 2358 95
all 2359
imp 2360 95
+ 237 0
= 2362 8
imp 2363 95
all 2364
imp 2365 95
* 128 8
= 405 2367
imp 2368 95
all 2369
imp 2370 95
imp 2366 2371
imp 458 2372
= 129 237
imp 2374 95
all 2375
imp 2376 95
= 148 356
imp 2378 95
all 2379
imp 2380 95
imp 109 2381
imp 2377 2382
all 2383
= 2362 113
imp 2385 95
all 2386
imp 2387 95
* 237 20
+ 2389 0
= 2390 149
imp 2391 95
all 2392
imp 2393 95
imp 109 2394
imp 2388 2395
all 2396
all 2397
spec 158 8 388
spec 2398 20 2399
spec 2384 113 2400
spec 2373 113 2401
mp 351 2402 388
spec 98 113 388
mp 2361 2403 2404
mp 398 2357 2405
intro 2406
+ 437 0
= 2408 236
imp 2409 95
all 2410
imp 2411 95
* 437 20
+ 2413 0
= 2414 352
imp 2415 95
all 2416
imp 2417 95
imp 109 2418
imp 2412 2419
v n8
+ 2421 0
= 2422 437
imp 2423 95
all 2424
imp 2425 95
* 2421 20
+ 2427 0
* 437 8
= 2428 2429
imp 2430 95
all 2431
imp 2432 95
imp 109 2433
imp 2426 2434
all 2435
v n9
+ 2437 0
= 2438 113
imp 2439 95
all 2440
imp 2441 95
* 2437 20
+ 2443 0
= 2444 149
imp 2445 95
all 2446
imp 2447 95
imp 109 2448
imp 2442 2449
all 2450
all 2451
spec 158 237 388
spec 2452 128 2453
spec 2436 0 2454
spec 2420 0 2455
mp 347 2456 388
spec 98 0 388
mp 98 2457 2458
mp 393 2407 2459
intro 2460
intro 2461
mp 364 388 2462
s 353
+ 2464 0
= 2465 357
imp 2466 95
all 2467
imp 2468 95
s 404
+ 2470 0
= 2471 406
imp 2472 95
all 2473
imp 2474 95
s 411
+ 2476 0
= 2477 413
imp 2478 95
all 2479
imp 2480 95
imp 2475 2481
imp 403 2482
s 420
+ 2484 0
= 2485 422
imp 2486 95
all 2487
imp 2488 95
s 427
+ 2490 0
= 2491 429
imp 2492 95
all 2493
imp 2494 95
imp 2489 2495
imp 188 2496
all 2497
s 113
+ 2499 0
= 2500 438
imp 2501 95
all 2502
imp 2503 95
+ 545 0
= 2505 445
imp 2506 95
all 2507
imp 2508 95
imp 2504 2509
imp 188 2510
all 2511
all 2512
= 2500 128
imp 2514 95
all 2515
imp 2516 95
= 2505 459
imp 2518 95
all 2519
imp 2520 95
imp 2517 2521
imp 188 2522
all 2523
all 2524
all 2525
= 2270 443
imp 2527 95
all 2528
imp 2529 95
imp 2530 95
= 2282 8
imp 2532 95
all 2533
imp 2534 95
imp 2535 95
= 10 477
imp 2537 95
all 2538
imp 2539 95
imp 2536 2540
spec 210 443 388
spec 2541 45 2542
+ 8 2499
+ 2544 459
+ 2545 0
= 2546 492
imp 2547 95
all 2548
imp 2549 95
= 494 2545
imp 2551 95
all 2552
imp 2553 95
+ 20 258
+ 2555 477
= 513 2556
imp 2557 95
all 2558
imp 2559 95
+ 2556 0
= 2561 8
imp 2562 95
all 2563
imp 2564 95
imp 2565 527
imp 2560 2566
+ 0 160
+ 2568 443
spec 544 2569 548
spec 2567 499 2570
= 551 2569
spec 2552 1 388
= 0 2545
= 2545 0
+ 557 1178
+ 318 2576
+ 61 2577
+ 2578 1185
+ 2577 1184
= 2580 561
+ 558 1189
+ 229 2582
+ 2583 1194
= 2584 588
+ 61 2583
+ 2586 1198
= 2587 593
imp 2585 2588
imp 577 2589
+ 582 1203
+ 565 2591
+ 2592 1208
= 2593 8
+ 61 2592
+ 2595 1212
= 2596 610
imp 2594 2597
imp 577 2598
all 2599
+ 601 1218
+ 578 2601
+ 2602 1223
= 2603 8
+ 61 2602
+ 2605 1227
= 2606 247
imp 2604 2607
imp 615 2608
all 2609
all 2610
+ 620 1234
+ 597 2612
+ 2613 113
= 2614 8
+ 61 2613
+ 2616 641
= 2617 247
imp 2615 2618
imp 615 2619
all 2620
all 2621
all 2622
spec 657 2577 670
spec 2623 1184 2624
spec 2611 57 2625
spec 2600 561 2626
spec 2590 0 2627
mp 577 2628 676
+ 2576 1183
= 2630 560
+ 2582 1193
= 2632 587
+ 54 2582
+ 2634 1258
= 2635 687
imp 2633 2636
imp 681 2637
+ 2591 1207
= 2639 8
+ 54 2591
+ 2641 1266
= 2642 610
imp 2640 2643
imp 681 2644
all 2645
+ 2601 1222
= 2647 8
+ 54 2601
+ 2649 1275
= 2650 247
imp 2648 2651
imp 700 2652
all 2653
all 2654
+ 2612 113
= 2656 8
+ 54 2612
+ 2658 714
= 2659 247
imp 2657 2660
imp 700 2661
all 2662
all 2663
all 2664
spec 730 2576 743
spec 2665 1183 2666
spec 2655 57 2667
spec 2646 560 2668
spec 2638 8 2669
mp 681 2670 749
+ 61 1189
+ 2672 1303
= 2673 758
imp 1301 2674
imp 577 2675
+ 61 1203
+ 2677 1311
= 2678 610
imp 1309 2679
imp 577 2680
all 2681
+ 61 1218
+ 2683 1320
= 2684 247
imp 1318 2685
imp 615 2686
all 2687
all 2688
+ 61 1234
+ 2690 641
= 2691 247
imp 1328 2692
imp 615 2693
all 2694
all 2695
all 2696
spec 657 1178 670
spec 2697 1182 2698
spec 2689 57 2699
spec 2682 559 2700
spec 2676 20 2701
mp 577 2702 676
mp 1299 2703 1374
mp 2631 2671 2704
mp 2581 2629 2705
= 2568 2578
+ 556 2583
= 2544 2708
+ 2708 0
= 2545 2710
imp 1382 2711
imp 2709 2712
= 2555 8
= 2556 11
imp 1388 2715
imp 2714 2716
all 2717
s 237
+ 113 2719
= 2720 8
+ 2720 20
= 2722 11
imp 217 2723
imp 2721 2724
all 2725
all 2726
spec 224 2568 388
spec 2727 443 2728
spec 2718 2578 2729
spec 2713 1185 2730
= 2544 0
+ 54 2577
+ 861 2733
+ 860 2577
= 2735 2577
+ 867 2583
= 2737 2583
+ 54 2583
+ 870 2739
= 2740 2586
imp 2738 2741
imp 577 2742
+ 877 2592
= 2744 8
+ 54 2592
+ 880 2746
= 2747 610
imp 2745 2748
imp 577 2749
all 2750
+ 888 2602
= 2752 8
+ 54 2602
+ 891 2754
= 2755 247
imp 2753 2756
imp 615 2757
all 2758
all 2759
spec 910 2577 911
spec 2760 57 2761
spec 2751 2577 2762
spec 2743 0 2763
mp 577 2764 676
+ 859 2576
= 2766 2576
+ 866 2582
= 2768 2582
+ 923 2634
= 2770 2634
imp 2769 2771
imp 920 2772
+ 876 2591
= 2774 8
+ 930 2641
= 2776 932
imp 2775 2777
imp 920 2778
all 2779
+ 887 2601
= 2781 8
+ 940 2649
= 2783 247
imp 2782 2784
imp 937 2785
all 2786
all 2787
spec 956 2576 966
spec 2788 1 2789
spec 2780 2576 2790
spec 2773 8 2791
mp 920 2792 971
+ 566 1178
= 2794 1178
+ 579 1189
= 2796 1189
+ 977 2672
= 2798 2672
imp 2797 2799
imp 681 2800
+ 598 1203
= 2802 8
+ 984 2677
= 2804 610
imp 2803 2805
imp 681 2806
all 2807
+ 617 1218
= 2809 8
+ 992 2683
= 2811 247
imp 2810 2812
imp 700 2813
all 2814
all 2815
spec 1006 1178 1007
spec 2816 57 2817
spec 2808 1178 2818
spec 2801 20 2819
mp 681 2820 749
+ 797 1343
= 2822 1343
imp 681 2823
imp 920 2824
= 2822 932
imp 803 2826
imp 920 2827
all 2828
= 2822 247
imp 803 2830
imp 937 2831
all 2832
all 2833
spec 1033 57 1034
spec 2834 1 2835
spec 2829 57 2836
spec 2825 113 2837
mp 920 2838 971
mp 681 2839 749
mp 2795 2821 2840
mp 2767 2793 2841
mp 2736 2765 2842
= 160 2733
= 2499 0
= 2544 1049
imp 2845 2846
imp 1047 2847
= 258 0
= 2555 11
imp 2849 2850
imp 40 2851
all 2852
spec 223 160 1058
spec 2853 861 2854
spec 2848 2733 2855
mp 1045 2856 1119
= 1359 0
+ 1181 862
+ 1180 568
= 2860 2577
+ 1191 581
= 2862 2583
+ 1197 871
= 2864 2739
imp 2863 2865
imp 920 2866
+ 1205 600
= 2868 8
+ 1211 881
= 2870 932
imp 2869 2871
imp 920 2872
all 2873
+ 1220 619
= 2875 8
+ 1226 892
= 2877 247
imp 2876 2878
imp 937 2879
all 2880
all 2881
spec 1246 568 1247
spec 2882 1 2883
spec 2874 2577 2884
spec 2867 0 2885
mp 920 2886 971
+ 1179 567
= 2888 2576
+ 1190 580
= 2890 2582
+ 1257 684
= 2892 2634
imp 2891 2893
imp 920 2894
+ 1204 599
= 2896 8
+ 1265 693
= 2898 932
imp 2897 2899
imp 920 2900
all 2901
+ 1219 618
= 2903 8
+ 1274 703
= 2905 247
imp 2904 2906
imp 937 2907
all 2908
all 2909
+ 1284 641
= 2911 247
imp 1283 2912
imp 937 2913
all 2914
all 2915
all 2916
spec 964 1179 965
spec 2917 567 2918
spec 2910 1 2919
spec 2902 2576 2920
spec 2895 8 2921
mp 920 2922 971
+ 1178 566
= 2924 1178
+ 1189 579
= 2926 1189
+ 1302 755
= 2928 2672
imp 2927 2929
imp 681 2930
+ 1203 598
= 2932 8
+ 1310 764
= 2934 610
imp 2933 2935
imp 681 2936
all 2937
+ 1218 617
= 2939 8
+ 1319 773
= 2941 247
imp 2940 2942
imp 700 2943
all 2944
all 2945
spec 2033 566 2034
spec 2946 57 2947
spec 2938 1178 2948
spec 2931 20 2949
mp 681 2950 749
+ 1343 797
= 2952 1343
imp 577 2953
imp 920 2954
= 2952 932
imp 1349 2956
imp 920 2957
all 2958
= 2952 247
imp 1349 2960
imp 937 2961
all 2962
all 2963
+ 1343 641
= 2965 247
imp 1360 2966
imp 937 2967
all 2968
all 2969
all 2970
spec 964 57 965
spec 2971 1 2972
spec 2964 1 2973
spec 2959 57 2974
spec 2955 113 2975
mp 920 2976 971
mp 577 2977 676
mp 2925 2951 2978
mp 2889 2923 2979
mp 2861 2887 2980
= 1359 1383
imp 1048 2982
imp 1381 2983
+ 57 128
= 2985 11
imp 1053 2986
imp 1387 2987
all 2988
spec 1399 20 1400
spec 2989 1181 2990
spec 2984 862 2991
mp 1379 2992 1447
mp 1044 2993 1171
subst 2858 2859 2733 2981 2994
spec 227 20 388
subst 2845 1394 2733 2995 2996
mp 2844 2857 2997
subst 2732 2734 2578 2843 2998
mp 2707 2731 2999
mp 1378 3000 1723
subst 2575 2579 562 2706 3001
refl 2569
law 3003
subst 2574 2569 562 3002 3004
subst 555 562 2569 3005 2265
mp 2572 2573 3006
intro 3007
mp 2554 2571 3008
+ 2544 0
= 3010 459
imp 3011 95
all 3012
imp 3013 95
+ 2555 0
= 3015 477
imp 3016 95
all 3017
imp 3018 95
= 2561 2275
imp 3020 95
all 3021
imp 3022 95
imp 2535 3023
imp 3019 3024
+ 2720 0
= 3026 530
imp 3027 95
all 3028
imp 3029 95
+ 2722 0
= 3031 2288
imp 3032 95
all 3033
imp 3034 95
imp 109 3035
imp 3030 3036
all 3037
s 236
+ 128 3039
+ 3040 0
= 3041 113
imp 3042 95
all 3043
imp 3044 95
+ 3040 20
+ 3046 0
= 3047 136
imp 3048 95
all 3049
imp 3050 95
imp 109 3051
imp 3045 3052
all 3053
all 3054
spec 145 2568 388
spec 3055 443 3056
spec 3038 443 3057
spec 3025 45 3058
= 259 8
imp 3060 95
all 3061
imp 3062 95
= 3015 136
imp 3064 95
all 3065
imp 3066 95
imp 3063 3067
imp 351 3068
spec 2332 160 2334
spec 3069 113 3070
mp 188 3071 388
mp 2517 3072 388
mp 3014 3059 3073
mp 2530 3074 388
mp 2550 3009 3075
mp 498 500 3076
intro 3077
mp 2531 2543 3078
intro 3079
intro 3080
gen 3081
gen 3082
gen 3083
gen 3084
spec 2526 469 3085
spec 2513 454 3086
spec 2498 293 3087
spec 2483 244 3088
mp 393 3089 388
mp 2469 3090 388
intro 3091
= 226 237
imp 3093 95
all 3094
imp 3095 95
= 2471 2367
imp 3097 95
all 3098
imp 3099 95
imp 2366 3100
imp 3096 3101
imp 2517 3102
= 259 237
imp 3104 95
all 3105
imp 3106 95
= 269 356
imp 3108 95
all 3109
imp 3110 95
imp 109 3111
imp 267 3112
imp 3107 3113
all 3114
+ 2719 0
= 3116 113
imp 3117 95
all 3118
imp 3119 95
s 2389
+ 3121 0
= 3122 149
imp 3123 95
all 3124
imp 3125 95
imp 109 3126
imp 267 3127
imp 3120 3128
all 3129
all 3130
spec 279 8 388
spec 3131 20 3132
spec 3115 113 3133
spec 3103 113 3134
mp 368 3135 388
mp 338 3136 388
mp 2361 3137 2404
mp 2469 3092 3138
intro 3139
mp 393 3140 2459
intro 3141
intro 3142
mp 376 2463 3143
intro 3144
intro 3145
intro 3146
gen 3147
gen 3148
gen 3149
gen 3150
gen 3151
gen 3152
mp 387 388 3153
mp 327 388 388
= 65 8
imp 3156 95
all 3157
imp 3158 95
spec 315 0 388
= 51 8
spec 310 1 388
* 8 1
= 3163 0
= 0 20
refl 8
law 3166
subst 3165 8 1 388 3167
mul0 0
law 3169
subst 3164 1 8 3168 3170
mp 3161 3162 3171
intro 3172
mp 312 3160 3173
spec 3157 57 388
spec 59 0 388
mp 59 3175 3176
intro 3177
mp 3159 3174 3178
mp 313 3155 3179
intro 3180
intro 3181
= 5 20
imp 3183 95
all 3184
imp 3185 95
= 28 1
imp 3187 95
all 3188
imp 3189 95
= 11 113
imp 3191 95
all 3192
imp 3193 95
imp 3194 217
imp 122 3195
spec 203 8 388
spec 3196 1 3197
imp 267 95
imp 342 95
= 11 1
imp 3201 95
all 3202
imp 3203 95
imp 3200 3204
spec 214 1 388
spec 3205 8 3206
+ 322 20
s 3208
+ 3209 0
= 3210 3208
imp 3211 95
all 3212
imp 3213 95
+ 321 54
+ 3215 8
spec 173 3216 388
+ 319 57
+ 3218 0
= 3219 3208
imp 3220 95
all 3221
imp 3222 95
= 3210 3218
imp 3224 95
all 3225
imp 3226 95
+ 321 229
+ 3228 113
s 3229
+ 3230 0
* 113 57
+ 3232 229
+ 3233 57
= 3231 3234
imp 3235 95
all 3236
imp 3237 95
+ 3234 0
= 3239 8
imp 3240 95
all 3241
imp 3242 95
= 3231 8
imp 3244 95
all 3245
imp 3246 95
imp 3243 3247
imp 3238 3248
+ 321 565
+ 3250 128
s 3251
+ 3252 0
= 3253 20
imp 3254 95
all 3255
imp 3256 95
= 3253 8
imp 3258 95
all 3259
imp 3260 95
imp 109 3261
imp 3257 3262
all 3263
* 8 57
+ 3265 54
+ 3266 57
s 3216
spec 126 3268 388
spec 3264 3267 3269
spec 3249 3216 3270
+ 3268 1
= 3272 3267
spec 3225 1 388
+ 3209 1
= 3275 0
+ 556 57
+ 54 3277
= 0 3218
= 3218 0
+ 556 1
+ 54 3281
+ 318 57
+ 54 3283
+ 3282 3284
+ 3281 3283
= 3286 3277
+ 557 1
+ 229 57
+ 3288 3289
+ 557 57
= 3290 3291
+ 54 3288
+ 54 3289
+ 3293 3294
+ 54 3291
= 3295 3296
imp 3292 3297
imp 920 3298
+ 1182 1178
= 3300 8
+ 54 1182
+ 54 1178
+ 3302 3303
= 3304 932
imp 3301 3305
imp 920 3306
all 3307
+ 1192 1189
= 3309 8
+ 1303 1302
= 3311 247
imp 3310 3312
imp 937 3313
all 3314
all 3315
+ 1206 113
= 3317 8
+ 1311 641
= 3319 247
imp 3318 3320
imp 937 3321
all 3322
all 3323
all 3324
spec 964 3281 965
spec 3325 3283 3326
spec 3316 1 3327
spec 3308 3277 3328
spec 3299 0 3329
mp 920 3330 971
+ 1344 1343
= 3332 798
imp 681 3333
imp 577 3334
= 3332 610
imp 803 3336
imp 577 3337
all 3338
= 3332 247
imp 803 3340
imp 615 3341
all 3342
all 3343
spec 2198 57 2199
spec 3344 57 3345
spec 3339 57 3346
spec 3335 8 3347
mp 577 3348 676
mp 681 3349 749
mp 3287 3331 3350
= 57 3284
= 3266 3282
+ 318 3288
= 319 3354
+ 3354 0
= 3218 3356
imp 1405 3357
imp 3355 3358
= 3233 8
= 3234 11
imp 1405 3361
imp 3360 3362
all 3363
* 128 57
+ 3365 565
= 3366 8
+ 3366 20
= 3368 11
imp 217 3369
imp 3367 3370
all 3371
all 3372
spec 224 3266 388
spec 3373 57 3374
spec 3364 3282 3375
spec 3359 3284 3376
= 319 0
+ 318 1
+ 54 3379
+ 3282 3380
+ 3281 3379
= 3382 3281
+ 229 1
+ 3288 3384
= 3385 3288
+ 54 3384
+ 3293 3387
= 3388 3293
imp 3386 3389
imp 920 3390
= 2140 8
+ 54 566
+ 3302 3393
= 3394 932
imp 3392 3395
imp 920 3396
all 3397
= 2142 8
+ 1303 977
= 3400 247
imp 3399 3401
imp 937 3402
all 3403
all 3404
spec 3325 3379 3326
spec 3405 1 3406
spec 3398 3281 3407
spec 3391 0 3408
mp 920 3409 971
spec 2182 8 2202
mp 577 3411 676
mp 920 3412 971
mp 3383 3410 3413
= 54 3380
= 3265 3282
= 317 3354
= 318 0
= 319 3356
imp 3418 3419
imp 3417 3420
= 3232 8
= 229 0
= 3233 11
imp 3423 3424
imp 3422 3425
all 3426
= 3365 8
+ 3365 20
= 3429 11
imp 217 3430
imp 3428 3431
all 3432
all 3433
spec 224 3265 388
spec 3434 54 3435
spec 3427 3282 3436
spec 3421 3380 3437
= 317 0
= 557 0
* 57 3282
* 57 3281
= 3442 3281
* 57 1
= 3444 1
* 57 3288
= 3446 3288
* 57 3293
= 3448 3293
imp 3447 3449
imp 3445 3450
* 57 1182
= 3452 8
* 57 3302
= 3454 932
imp 3453 3455
imp 3445 3456
all 3457
= 3444 20
* 57 1192
= 3460 8
* 57 1303
= 3462 247
imp 3461 3463
imp 3459 3464
all 3465
all 3466
= 558 8
* 57 641
= 3469 247
imp 3468 3470
imp 3459 3471
all 3472
all 3473
all 3474
= 582 20
* 57 294
= 3477 247
imp 3468 3478
imp 3476 3479
all 3480
all 3481
all 3482
all 3483
spec 303 57 388
spec 3484 1 3485
spec 3475 3281 3486
spec 3467 1 3487
spec 3458 3281 3488
spec 3451 0 3489
spec 52 57 388
mp 3445 3490 3491
* 57 57
= 3493 57
* 57 1344
= 3495 1344
imp 3445 3496
imp 3494 3497
= 3444 8
= 3495 610
imp 3499 3500
imp 3494 3501
all 3502
= 3493 20
= 3495 247
imp 3499 3505
imp 3504 3506
all 3507
all 3508
* 57 714
= 3510 247
imp 3468 3511
imp 3504 3512
all 3513
all 3514
all 3515
spec 3484 57 3485
spec 3516 1 3517
spec 3509 57 3518
spec 3503 1 3519
spec 3498 8 3520
spec 59 57 388
mp 3494 3521 3522
mp 3445 3523 3491
mp 3443 3492 3524
= 8 3282
= 557 61
imp 217 3527
imp 1432 3528
= 558 65
imp 1048 3530
imp 1387 3531
all 3532
= 557 65
imp 217 3534
imp 1387 3535
all 3536
all 3537
spec 287 57 388
spec 3538 8 3539
spec 3533 57 3540
spec 3529 3282 3541
mp 1432 3542 1443
= 0 3354
= 3354 0
+ 1 3281
+ 1 3288
= 3547 5
= 3288 0
= 3288 2
refl 3281
law 3551
subst 3550 556 8 1648 3552
subst 3549 1638 8 1640 3553
refl 3546
law 3555
subst 3548 3281 8 3554 3556
+ 0 3288
= 3354 3558
refl 3282
law 3560
subst 3559 54 1 1165 3561
subst 3545 3546 1632 3557 3562
subst 3545 1632 8 1633 3563
subst 3544 3282 8 3564 3561
mp 3526 3543 3565
subst 3440 3441 3282 3525 3566
* 0 20
= 76 3568
spec 72 8 388
spec 3569 57 3570
subst 3439 556 3282 3567 3571
mp 3416 3438 3572
+ 61 3379
* 1 3574
* 1 3379
= 3576 3379
= 321 1
* 1 3384
= 3579 3384
+ 61 3384
* 1 3581
= 3582 3387
imp 3580 3583
imp 3578 3584
* 1 566
= 3586 8
+ 61 566
* 1 3588
= 3589 932
imp 3587 3590
imp 3578 3591
all 3592
= 321 20
* 1 579
= 3595 8
* 1 755
= 3597 247
imp 3596 3598
imp 3594 3599
all 3600
all 3601
= 565 8
* 1 714
= 3604 247
imp 3603 3605
imp 3594 3606
all 3607
all 3608
all 3609
= 578 20
* 1 294
= 3612 247
imp 3603 3613
imp 3611 3614
all 3615
all 3616
all 3617
all 3618
spec 303 1 388
spec 3619 57 3620
spec 3610 3379 3621
spec 3602 1 3622
spec 3593 3379 3623
spec 3585 0 3624
spec 55 57 388
mp 3578 3625 3626
* 1 1
= 3628 1
* 1 797
= 3630 797
imp 3629 3631
imp 3629 3632
= 3628 8
= 3630 932
imp 3634 3635
imp 3629 3636
all 3637
= 3628 20
= 3630 247
imp 3634 3640
imp 3639 3641
all 3642
all 3643
* 1 641
= 3645 247
imp 3603 3646
imp 3639 3647
all 3648
all 3649
all 3650
spec 3619 1 3620
spec 3651 1 3652
spec 3644 1 3653
spec 3638 1 3654
spec 3633 8 3655
spec 52 1 388
mp 3629 3656 3657
mp 3629 3658 3657
mp 3577 3627 3659
= 0 3574
= 318 54
imp 105 3662
imp 2253 3663
= 1 8
= 229 65
imp 217 3666
imp 3665 3667
all 3668
all 3669
spec 287 1 388
spec 3670 0 3671
spec 3669 1 3672
spec 3664 3574 3673
mp 2253 3674 2259
+ 556 3384
= 0 3676
= 3676 0
+ 0 3379
+ 8 3384
= 3680 11
= 3384 0
= 3384 2
refl 3379
law 3684
subst 3683 318 1 1102 3685
subst 3682 919 1 1071 3686
refl 3679
law 3688
subst 3681 3379 1 3687 3689
+ 0 3384
= 3676 3691
refl 3574
law 3693
subst 3692 61 0 1113 3694
subst 3678 3679 2 3690 3695
subst 3678 2 0 1065 3696
subst 3677 3574 0 3697 3694
mp 3661 3675 3698
subst 3418 3575 3380 3660 3699
mp 3415 3573 3700
subst 3378 3381 3282 3414 3701
mp 3353 3377 3702
= 576 0
+ 3284 3380
+ 3283 3379
= 3706 3283
+ 3289 3384
= 3708 3289
+ 3294 3387
= 3710 3294
imp 3709 3711
imp 920 3712
= 2924 8
+ 3303 3393
= 3715 932
imp 3714 3716
imp 920 3717
all 3718
= 2926 8
+ 1302 977
= 3721 247
imp 3720 3722
imp 937 3723
all 3724
all 3725
+ 1203 113
= 3727 8
+ 1310 641
= 3729 247
imp 3728 3730
imp 937 3731
all 3732
all 3733
all 3734
spec 964 3283 965
spec 3735 3379 3736
spec 3726 1 3737
spec 3719 3283 3738
spec 3713 0 3739
mp 920 3740 971
spec 2955 8 2975
mp 920 3742 971
mp 577 3743 676
mp 3707 3741 3744
= 1 3380
+ 318 3289
= 57 3747
+ 3747 0
= 576 3749
imp 1903 3750
imp 3748 3751
= 576 11
imp 1903 3753
imp 1387 3754
all 3755
spec 1399 1 1400
spec 3756 3284 3757
spec 3752 3380 3758
= 57 3283
spec 1408 3283 1410
spec 1414 57 1420
mp 1432 3762 1443
mp 3760 3761 3763
mp 3352 3759 3764
= 1 3379
spec 2240 3379 2241
spec 2245 1 2246
mp 2253 3768 2259
mp 3766 3767 3769
mp 3746 3765 3770
subst 3704 3705 3284 3745 3771
spec 227 1 388
subst 1405 576 3284 3772 3773
mp 3352 3703 3774
subst 3280 3285 3278 3351 3775
refl 3267
law 3777
subst 3279 3267 3278 3776 3778
+ 3278 3380
+ 3277 3379
= 3781 3277
+ 3291 3384
= 3783 3291
+ 3296 3387
= 3785 3296
imp 3784 3786
imp 920 3787
= 1828 8
+ 54 559
+ 3790 3393
= 3791 932
imp 3789 3792
imp 920 3793
all 3794
= 1830 8
+ 756 977
= 3797 247
imp 3796 3798
imp 937 3799
all 3800
all 3801
+ 602 113
= 3803 8
+ 765 641
= 3805 247
imp 3804 3806
imp 937 3807
all 3808
all 3809
all 3810
spec 964 3277 965
spec 3811 3379 3812
spec 3802 1 3813
spec 3795 3277 3814
spec 3788 0 3815
mp 920 3816 971
spec 1872 8 1892
mp 577 3818 676
mp 577 3819 676
mp 3782 3817 3820
= 3268 3278
+ 318 3291
= 3209 3823
+ 3823 0
= 3275 3825
imp 1903 3826
imp 3824 3827
= 3230 8
+ 3230 1
= 3830 11
imp 1903 3831
imp 3829 3832
all 3833
= 3252 8
+ 3252 20
= 3836 11
imp 217 3837
imp 3835 3838
all 3839
all 3840
spec 224 3268 388
spec 3841 1 3842
spec 3834 3278 3843
spec 3828 3380 3844
= 3209 0
+ 57 3216
+ 57 3208
= 3848 0
+ 3284 3282
+ 3283 3281
= 3851 3277
+ 3289 3288
= 3853 3291
+ 3294 3293
= 3855 3296
imp 3854 3856
imp 920 3857
= 1298 8
+ 3303 3302
= 3860 932
imp 3859 3861
imp 920 3862
all 3863
= 1300 8
= 1304 247
imp 3865 3866
imp 937 3867
all 3868
all 3869
spec 3735 3281 3736
spec 3870 1 3871
spec 3864 3277 3872
spec 3858 0 3873
mp 920 3874 971
spec 1348 8 1371
mp 681 3876 749
mp 577 3877 676
mp 3852 3875 3878
= 3216 3282
= 3208 0
= 3848 3749
imp 3881 3882
imp 3748 3883
= 3229 0
+ 57 3229
= 3886 11
imp 3885 3887
imp 1387 3888
all 3889
spec 1399 3216 1400
spec 3890 3284 3891
spec 3884 3282 3892
mp 3352 3893 3764
+ 3380 3282
+ 3379 3281
= 3896 3281
+ 3384 3288
= 3898 3288
+ 3387 3293
= 3900 3293
imp 3899 3901
imp 920 3902
= 1549 8
+ 3393 3302
= 3905 932
imp 3904 3906
imp 920 3907
all 3908
= 1551 8
= 1553 247
imp 3910 3911
imp 937 3912
all 3913
all 3914
+ 598 113
= 3916 8
+ 984 641
= 3918 247
imp 3917 3919
imp 937 3920
all 3921
all 3922
all 3923
spec 964 3379 965
spec 3924 3281 3925
spec 3915 1 3926
spec 3909 3281 3927
spec 3903 0 3928
mp 920 3929 971
spec 1588 8 1600
mp 681 3931 749
mp 920 3932 971
mp 3897 3930 3933
= 3215 3380
+ 318 3384
= 322 3936
+ 3936 0
= 3208 3938
imp 217 3939
imp 3937 3940
= 3228 8
= 3229 11
imp 1048 3943
imp 3942 3944
all 3945
= 3250 8
+ 3250 20
= 3948 11
imp 217 3949
imp 3947 3950
all 3951
all 3952
spec 224 3215 388
spec 3953 8 3954
spec 3946 3380 3955
spec 3941 3282 3956
= 322 0
+ 3380 3380
+ 3379 3379
= 3960 3379
+ 3384 3384
= 3962 3384
+ 3387 3387
= 3964 3387
imp 3963 3965
imp 920 3966
= 973 8
+ 3393 3393
= 3969 932
imp 3968 3970
imp 920 3971
all 3972
= 975 8
+ 977 977
= 3975 247
imp 3974 3976
imp 937 3977
all 3978
all 3979
spec 3924 3379 3925
spec 3980 1 3981
spec 3973 3379 3982
spec 3967 0 3983
mp 920 3984 971
spec 1016 8 1037
mp 920 3986 971
mp 920 3987 971
mp 3961 3985 3988
= 321 3380
= 321 3936
= 322 3938
imp 3418 3992
imp 3991 3993
= 321 8
= 3228 11
imp 3423 3996
imp 3995 3997
all 3998
+ 321 20
= 4000 11
imp 217 4001
imp 3995 4002
all 4003
all 4004
spec 224 321 388
spec 4005 54 4006
spec 3999 3380 4007
spec 3994 3380 4008
= 321 0
* 1 3284
* 1 3283
= 4012 3379
* 1 3289
= 4014 3384
* 1 3294
= 4016 3387
imp 4015 4017
imp 3629 4018
* 1 1178
= 4020 8
* 1 3303
= 4022 932
imp 4021 4023
imp 3629 4024
all 4025
* 1 1189
= 4027 8
* 1 1302
= 4029 247
imp 4028 4030
imp 3639 4031
all 4032
all 4033
spec 3651 3283 3652
spec 4034 1 4035
spec 4026 3379 4036
spec 4019 0 4037
mp 3629 4038 3657
* 1 1343
= 4040 797
imp 3578 4041
imp 3629 4042
= 4040 932
imp 3995 4044
imp 3629 4045
all 4046
= 4040 247
imp 3995 4048
imp 3639 4049
all 4050
all 4051
spec 3651 57 3652
spec 4052 1 4053
spec 4047 1 4054
spec 4043 8 4055
mp 3629 4056 3657
mp 3578 4057 3626
mp 4013 4039 4058
= 321 54
imp 1405 4060
imp 2253 4061
= 321 65
imp 1405 4063
imp 3665 4064
all 4065
spec 3670 57 3671
spec 4066 1 4067
spec 4062 3284 4068
mp 2253 4069 2259
mp 3352 4070 3764
subst 4010 4011 3380 4059 4071
mp 3990 4009 4072
mp 3415 4073 3700
subst 3958 3959 3380 3989 4074
mp 3935 3957 4075
mp 3526 4076 3565
subst 3881 3895 3282 3934 4077
mp 3880 3894 4078
subst 3849 3850 3278 3879 4079
spec 227 3216 388
subst 3846 3847 3278 4080 4081
mp 3822 3845 4082
mp 3746 4083 3770
subst 3276 3780 3278 3821 4084
subst 3276 3278 3267 3779 4085
mp 3273 3274 4086
intro 4087
mp 3227 3271 4088
+ 3233 0
= 4090 3228
imp 4091 95
all 4092
imp 4093 95
+ 3228 8
= 3239 4095
imp 4096 95
all 4097
imp 4098 95
imp 342 4099
imp 4094 4100
+ 3366 0
= 4102 3250
imp 4103 95
all 4104
imp 4105 95
+ 3368 0
+ 3250 8
= 4107 4108
imp 4109 95
all 4110
imp 4111 95
imp 109 4112
imp 4106 4113
all 4114
* 237 57
+ 4116 578
+ 4117 0
= 4118 113
imp 4119 95
all 4120
imp 4121 95
+ 4117 20
+ 4123 0
= 4124 136
imp 4125 95
all 4126
imp 4127 95
imp 109 4128
imp 4122 4129
all 4130
all 4131
spec 145 3266 388
spec 4132 3215 4133
spec 4115 57 4134
spec 4101 8 4135
mp 326 4136 388
mp 267 4137 388
mp 3223 4089 4138
mp 3214 3217 4139
intro 4140
mp 3199 3207 4141
mp 3190 3198 4142
= 161 1
imp 4144 95
all 4145
imp 4146 95
imp 4147 95
= 2500 8
imp 4149 95
all 4150
imp 4151 95
imp 4152 95
imp 4153 3194
spec 214 8 388
spec 4154 1 4155
= 226 1
imp 4157 95
all 4158
imp 4159 95
spec 173 1 388
= 226 160
imp 4162 95
all 4163
imp 4164 95
= 226 2499
imp 4166 95
all 4167
imp 4168 95
imp 4152 342
imp 4169 4170
imp 109 342
imp 267 4172
all 4173
spec 126 57 388
spec 4174 9 4175
spec 4171 1 4176
+ 57 8
= 4178 9
spec 4163 8 388
= 1394 0
= 0 160
= 160 0
= 1394 3749
imp 217 4184
imp 3748 4185
= 1359 11
imp 1048 4187
imp 1387 4188
all 4189
spec 1399 8 1400
spec 4190 3284 4191
spec 4186 3282 4192
mp 3352 4193 3764
mp 3526 4194 3565
subst 4181 3850 3278 3879 4195
spec 227 8 388
subst 4183 4178 3278 4196 4197
refl 9
law 4199
subst 4182 9 3278 4198 4200
mp 3352 4193 3774
mp 3526 4202 3565
subst 4181 3850 3278 3879 4203
subst 4181 3278 9 4201 4204
mp 4179 4180 4205
intro 4206
mp 4165 4177 4207
mp 4147 4208 388
mp 4160 4161 4209
intro 4210
mp 4148 4156 4211
mp 3186 4143 4212
mp 327 3182 4213
intro 4214
intro 4215
gen 4216
gen 4217
mp 334 3154 4218
intro 4219
intro 4220
+ 356 128
* 236 4222
= 4223 0
* 289 0
+ 4225 291
* 236 237
* 4227 8
* 236 128
+ 4228 4229
= 4230 0
+ 76 291
+ 149 4229
+ 149 0
= 4233 4234
refl 4232
law 4236
subst 4235 291 8 388 4237
+ 70 4229
= 4230 4239
refl 4226
law 4241
subst 4240 289 20 388 4242
subst 4231 4232 247 4238 4243
* 0 406
+ 4245 404
= 0 4230
+ 4245 291
* 8 422
+ 4249 4229
+ 4249 0
= 4250 4251
* 0 236
= 242 4253
spec 72 237 388
spec 4254 113 4255
refl 4248
law 4257
subst 4252 291 404 4256 4258
+ 0 4229
= 4230 4260
= 4228 0
* 406 0
* 422 8
= 4264 0
* 0 237
* 128 4266
* 8 236
* 237 4268
= 4269 0
* 0 128
* 4271 237
* 8 237
* 4273 0
* 8 244
= 4274 4275
spec 92 0 388
spec 91 128 4277
spec 4276 237 4278
* 293 237
* 356 236
= 4281 4253
= 244 4266
spec 72 128 388
spec 4283 0 4284
refl 4280
law 4286
subst 4282 293 4271 4285 4287
= 0 4281
* 356 0
* 237 65
= 4290 4291
* 352 0
* 236 65
= 4293 4294
all 4295
spec 92 128 388
spec 4296 0 4297
spec 4292 237 4298
subst 4289 4280 4267 4299 4287
subst 4270 4280 4272 4288 4300
subst 4270 4272 4245 4279 4301
* 128 244
* 237 352
= 4304 244
spec 4254 0 4255
refl 4303
law 4307
subst 4305 244 4266 4306 4308
* 422 0
* 237 242
= 4310 4311
spec 4296 237 4297
spec 4312 0 4313
subst 4265 4303 4267 4309 4314
subst 4265 4267 4245 4302 4315
= 4228 70
spec 4254 128 4255
refl 4225
law 4319
subst 4317 289 406 4318 4320
subst 4262 4263 4245 4316 4321
subst 4261 4225 4245 4322 4242
subst 4231 4248 4246 4259 4323
subst 4247 4226 4246 4324 4242
+ 4271 113
* 237 4326
+ 4273 128
* 236 4328
= 4329 0
* 237 4271
+ 4331 291
* 236 4273
+ 4333 4229
= 4334 0
= 4334 4260
= 4333 0
* 0 289
* 8 4227
= 4339 65
refl 4338
law 4341
subst 4340 289 406 4318 4342
* 4266 128
* 4268 0
* 8 242
= 4345 4346
spec 91 237 4277
spec 4347 128 4348
* 244 128
* 352 237
= 4351 4266
refl 4350
law 4353
subst 4352 244 4266 4306 4354
= 0 4351
* 2429 0
* 437 65
= 4357 4358
all 4359
spec 92 237 388
spec 4360 0 4361
spec 4295 128 4362
subst 4356 4350 4331 4363 4354
subst 4337 4350 4344 4355 4364
subst 4337 4344 4338 4349 4365
subst 4337 4338 4245 4343 4366
refl 4332
law 4368
subst 4336 4331 4245 4367 4369
subst 4335 4248 4246 4259 4370
+ 4273 0
* 236 4372
+ 4333 242
= 4373 4374
* 437 11
* 437 0
+ 2429 4377
= 4376 4378
all 4379
spec 80 237 388
spec 4380 4271 4381
spec 4375 113 4382
subst 4330 4332 4246 4371 4383
= 4223 242
+ 0 128
= 4222 4386
refl 294
law 4388
subst 4387 293 4271 4285 4389
refl 295
law 4391
subst 4385 294 4326 4390 4392
subst 4224 4327 4246 4384 4393
subst 4224 4246 4226 4325 4394
subst 4224 4226 247 4244 4395
intro 4396
intro 4397
gen 4398
gen 4399
gen 4400
gen 4401
gen 4402
gen 4403
mp 304 4221 4404
intro 4405
* 128 113
= 4407 0
* 8 20
= 469 76
refl 4409
law 4411
subst 4410 20 0 388 4412
* 0 113
= 4407 4414
refl 281
law 4416
subst 4415 113 8 388 4417
subst 4408 4409 65 4413 4418
intro 4419
intro 4420
gen 4421
gen 4422
gen 4423
gen 4424
mp 288 4406 4425
intro 4426
* 258 20
+ 4428 0
= 4429 149
imp 4430 95
all 4431
imp 4432 95
= 269 4428
imp 4434 95
all 4435
imp 4436 95
s 291
+ 4438 0
* 2719 113
= 4439 4440
imp 4441 95
all 4442
imp 4443 95
+ 4440 0
= 4445 8
imp 4446 95
all 4447
imp 4448 95
= 4439 8
imp 4450 95
all 4451
imp 4452 95
imp 4449 4453
imp 4444 4454
s 4229
+ 4456 0
= 4457 20
imp 4458 95
all 4459
imp 4460 95
= 4457 8
imp 4462 95
all 4463
imp 4464 95
imp 109 4465
imp 4461 4466
all 4467
* 2499 8
s 149
spec 126 4470 388
spec 4468 4469 4471
spec 4455 76 4472
+ 147 57
+ 4474 0
= 4475 4428
imp 4476 95
all 4477
imp 4478 95
= 269 4474
imp 4480 95
all 4481
imp 4482 95
+ 291 57
= 4439 4484
imp 4485 95
all 4486
imp 4487 95
+ 4484 0
= 4489 8
imp 4490 95
all 4491
imp 4492 95
imp 4493 4453
imp 4488 4494
+ 149 57
spec 4468 4496 4471
spec 4495 4469 4497
= 4470 4496
= 268 0
imp 4500 4453
spec 111 4470 388
spec 4501 4496 4502
+ 57 454
= 0 4474
= 4474 0
+ 454 57
+ 0 353
= 394 4508
spec 18 454 388
spec 4509 57 4510
+ 0 57
= 4474 4512
= 293 4271
spec 72 113 388
spec 4514 8 4515
refl 4496
law 4517
subst 4513 149 454 4516 4518
subst 4506 4507 4504 4511 4519
subst 4505 4496 4504 4520 4518
s 454
+ 353 57
= 0 4523
= 4523 0
+ 454 1
s 4526
+ 353 1
s 4528
= 4529 177
add0 454
law 4531
refl 4527
law 4533
subst 4530 4526 454 4532 4534
addS 454 1
law 4536
subst 4525 4527 4522 4535 4537
refl 4507
law 4539
subst 4524 4507 4522 4538 4540
= 268 177
refl 4470
law 4543
subst 4542 149 454 4516 4544
subst 4500 4522 4507 4541 4545
subst 4500 4507 4504 4511 4546
subst 4500 4504 4496 4521 4547
mp 4499 4503 4548
mp 4483 4498 4549
+ 147 20
+ 4551 0
= 4552 4428
imp 4553 95
all 4554
imp 4555 95
= 4475 4551
imp 4557 95
all 4558
imp 4559 95
+ 291 113
= 4489 4561
imp 4562 95
all 4563
imp 4564 95
+ 4561 0
= 4566 8
imp 4567 95
all 4568
imp 4569 95
imp 4570 4493
imp 4565 4571
+ 4229 57
+ 4573 0
= 4574 20
imp 4575 95
all 4576
imp 4577 95
= 4574 8
imp 4579 95
all 4580
imp 4581 95
imp 109 4582
imp 4578 4583
all 4584
+ 149 8
spec 126 4496 388
spec 4585 4586 4587
spec 4572 4469 4588
= 148 147
imp 4590 95
all 4591
imp 4592 95
+ 291 0
= 4594 291
imp 4595 95
all 4596
imp 4597 95
+ 291 8
= 4489 4599
imp 4600 95
all 4601
imp 4602 95
imp 342 4603
imp 4598 4604
+ 4229 0
= 4606 4229
imp 4607 95
all 4608
imp 4609 95
+ 4229 20
+ 4611 0
+ 4229 8
= 4612 4613
imp 4614 95
all 4615
imp 4616 95
imp 109 4617
imp 4610 4618
all 4619
* 437 237
+ 4621 0
= 4622 113
imp 4623 95
all 4624
imp 4625 95
+ 4621 20
+ 4627 0
= 4628 136
imp 4629 95
all 4630
imp 4631 95
imp 109 4632
imp 4626 4633
all 4634
all 4635
spec 145 149 388
spec 4636 149 4637
spec 4620 57 4638
spec 4605 8 4639
spec 98 149 388
mp 4593 4640 4641
mp 267 4642 388
mp 4560 4589 4643
= 4586 4469
= 4551 0
imp 4646 4570
spec 111 4586 388
spec 4647 4469 4648
+ 8 454
= 0 4428
= 4428 0
* 1359 8
* 2985 20
= 4654 0
+ 556 149
+ 557 147
= 4657 0
+ 8 149
+ 20 147
= 4660 28
refl 4659
law 4662
subst 4661 149 454 4516 4663
+ 0 147
= 4657 4665
refl 4656
law 4667
subst 4666 556 8 1648 4668
subst 4658 4659 4650 4664 4669
* 2985 0
+ 61 293
= 4671 4672
* 4178 0
+ 61 65
= 4674 4675
all 4676
spec 86 57 388
spec 4677 113 4678
spec 4673 8 4679
subst 4655 4656 4650 4670 4680
= 4428 3568
+ 113 57
= 129 4386
spec 18 113 388
spec 4684 57 4685
+ 128 57
= 0 4687
= 4687 0
s 1682
+ 128 1
s 4691
= 4692 177
refl 4690
law 4694
subst 4693 1682 113 1684 4695
addS 113 1
law 4697
subst 4689 4690 2499 4696 4698
refl 4683
law 4700
subst 4688 4683 2499 4699 4701
subst 2849 4683 1359 4686 4702
refl 4469
law 4704
subst 4682 2499 1359 4703 4705
subst 4652 4653 4650 4681 4706
subst 4651 4469 4650 4707 4705
+ 454 8
spec 4509 8 4510
= 4551 45
refl 4586
law 4712
subst 4711 149 454 4516 4713
subst 4646 4709 4650 4710 4714
subst 4646 4650 4469 4708 4715
mp 4645 4649 4716
mp 4556 4644 4717
mp 4479 4550 4718
mp 4437 4473 4719
= 3116 128
imp 4721 95
all 4722
imp 4723 95
= 4445 2367
imp 4725 95
all 4726
imp 4727 95
imp 122 4728
imp 4724 4729
+ 3039 0
= 4731 237
imp 4732 95
all 4733
imp 4734 95
* 3039 20
+ 4736 0
= 4737 356
imp 4738 95
all 4739
imp 4740 95
imp 109 4741
imp 4735 4742
all 4743
s 437
+ 4745 0
= 4746 113
imp 4747 95
all 4748
imp 4749 95
* 4745 20
+ 4751 0
= 4752 149
imp 4753 95
all 4754
imp 4755 95
imp 109 4756
imp 4750 4757
all 4758
all 4759
spec 158 2499 388
spec 4760 20 4761
spec 4744 8 4762
spec 4730 0 4763
mp 263 4764 388
mp 109 4765 388
mp 4433 4720 4766
intro 4767
intro 4768
intro 4769
gen 4770
gen 4771
gen 4772
gen 4773
mp 280 4427 4774
intro 4775
+ 2429 237
+ 352 128
+ 4777 4778
= 4779 0
* 238 0
+ 4781 240
+ 437 236
* 4783 8
+ 237 128
+ 4784 4785
= 4786 0
+ 76 240
+ 149 4785
= 4789 4234
refl 4788
law 4791
subst 4790 240 8 388 4792
+ 70 4785
= 4786 4794
refl 4782
law 4796
subst 4795 238 20 388 4797
subst 4787 4788 247 4793 4798
+ 113 128
+ 4253 4800
+ 4266 4801
= 0 4786
+ 4266 4253
+ 4804 4800
* 8 437
+ 4268 4806
+ 4807 0
+ 4806 0
+ 4268 4809
= 4808 4810
* 20 437
+ 4812 8
+ 4813 0
+ 4812 11
= 4814 4815
all 4816
spec 26 4266 388
spec 4817 4253 4818
spec 4811 4800 4819
+ 4804 240
+ 4807 4785
= 4822 4808
+ 0 237
= 2362 4824
spec 18 128 388
spec 4825 113 4826
refl 4821
law 4828
subst 4823 240 4800 4827 4829
+ 0 4785
= 4786 4831
= 4784 0
+ 237 236
* 4834 0
+ 236 437
* 4836 8
= 4837 0
+ 244 242
+ 352 2429
= 4840 0
+ 4266 242
+ 4268 2429
+ 4268 0
= 4843 4844
* 0 437
= 4377 4846
spec 72 236 388
spec 4847 0 4848
refl 4842
law 4850
subst 4845 242 4253 4849 4851
+ 0 2429
= 4840 4853
refl 4839
law 4855
subst 4854 244 4266 4306 4856
subst 4841 4842 4804 4852 4857
* 4836 0
+ 242 4377
= 4859 4860
+ 437 8
* 4862 0
+ 4377 65
= 4863 4864
all 4865
spec 86 237 388
spec 4866 236 4867
spec 4861 0 4868
subst 4838 4839 4804 4858 4869
= 4784 70
+ 0 437
= 2408 4872
spec 18 236 388
spec 4873 237 4874
refl 4781
law 4876
subst 4871 238 4834 4875 4877
subst 4833 4835 4804 4870 4878
subst 4832 4781 4804 4879 4797
subst 4787 4821 4805 4830 4880
subst 4787 4805 4802 4820 4881
subst 4803 4782 4802 4882 4797
+ 4253 128
+ 4266 113
+ 4884 4885
+ 4806 237
+ 4268 128
+ 4887 4888
= 4889 0
+ 4266 4800
+ 4253 4891
+ 4806 4844
= 4893 4810
* 20 2421
+ 4895 11
+ 4895 0
+ 8 4897
= 4896 4898
all 4899
spec 37 4253 388
spec 4900 4266 4901
spec 4894 4800 4902
+ 128 4885
+ 4253 4904
+ 237 4888
+ 4806 4906
= 4907 4809
= 4906 0
+ 4266 240
+ 4268 4785
= 4911 4844
refl 4910
law 4913
subst 4912 240 4800 4827 4914
+ 237 4844
+ 4268 2362
= 4916 4917
+ 236 11
+ 8 343
= 4919 4920
all 4921
spec 37 128 388
spec 4922 4266 4923
spec 4918 113 4924
subst 4909 4910 4891 4915 4925
refl 4905
law 4927
subst 4908 4904 4891 4926 4928
+ 4887 0
+ 4806 2362
= 4930 4931
+ 4895 8
+ 4933 0
= 4934 4896
all 4935
spec 26 4253 388
spec 4936 128 4937
spec 4932 4885 4938
subst 4890 4905 4892 4929 4939
subst 4890 4892 4802 4903 4940
+ 4884 245
+ 4887 4778
= 4943 4930
= 4778 4386
refl 245
law 4946
subst 4945 244 4266 4306 4947
refl 4942
law 4949
subst 4944 245 4885 4948 4950
+ 0 4778
= 4779 4952
= 4777 4824
refl 243
law 4955
subst 4954 242 4253 4849 4956
refl 246
law 4958
subst 4953 243 4884 4957 4959
subst 4780 4942 4886 4951 4960
subst 4780 4886 4802 4941 4961
subst 4780 4802 4782 4883 4962
subst 4780 4782 247 4799 4963
intro 4964
intro 4965
gen 4966
gen 4967
gen 4968
gen 4969
gen 4970
gen 4971
gen 4972
mp 257 4776 4973
intro 4974
+ 565 8
= 0 4976
= 4976 0
spec 6 0 388
= 4976 16
refl 230
law 4981
subst 4980 229 1 1091 4982
subst 4978 5 0 4979 4983
subst 4977 230 0 4984 4982
subst 217 0 230 4985 388
intro 4986
gen 4987
gen 4988
gen 4989
mp 235 4975 4990
intro 4991
= 9 0
spec 18 0 388
spec 17 57 4994
+ 8 57
= 0 4996
= 4996 0
s 2
s 1638
= 5000 177
refl 4999
law 5002
subst 5001 2 0 1065 5003
addS 0 1
law 5005
subst 4998 4999 177 5004 5006
refl 4512
law 5008
subst 4997 4512 177 5007 5009
subst 4993 4512 226 4995 5010
gen 5011
mp 228 4992 5012
intro 5013
= 240 0
+ 8 20
+ 20 113
= 5017 28
refl 5016
law 5019
subst 5018 20 0 388 5020
+ 0 113
= 240 5022
refl 218
law 5024
subst 5023 113 8 388 5025
subst 5015 5016 11 5021 5026
intro 5027
intro 5028
gen 5029
gen 5030
gen 5031
gen 5032
mp 225 5014 5033
intro 5034
imp 188 95
spec 210 0 388
spec 209 8 5037
mp 5036 5038 388
mp 196 388 5039
intro 5040
dne 5041
intro 5042
gen 5043
gen 5044
mp 215 5035 5045
intro 5046
= 0 8
imp 5048 95
spec 199 0 388
spec 198 8 5050
imp 122 95
imp 5052 3194
spec 190 8 388
spec 5053 0 5054
mp 184 5055 388
mp 188 5051 5056
imp 217 122
spec 111 8 388
spec 5058 0 5059
refl 0
law 5061
subst 5048 0 8 388 5062
mp 105 5060 5063
mp 109 388 5064
intro 5065
mp 5049 5057 5066
intro 5067
gen 5068
gen 5069
mp 211 5047 5070
intro 5071
= 161 20
imp 5073 95
all 5074
imp 5075 95
spec 173 8 388
= 2500 20
imp 5078 95
all 5079
imp 5080 95
imp 109 4152
imp 5081 5082
= 259 20
imp 5084 95
all 5085
imp 5086 95
imp 109 3063
imp 5087 5088
all 5089
spec 126 9 388
spec 5090 0 5091
spec 5083 8 5092
imp 217 95
imp 5094 4152
imp 122 5095
spec 199 8 388
spec 5096 0 5097
mp 109 5098 388
mp 192 5099 388
mp 196 5093 5100
mp 188 5101 388
mp 5076 5077 5102
intro 5103
dne 5104
intro 5105
intro 5106
gen 5107
gen 5108
mp 204 5072 5109
intro 5110
spec 182 0 388
mp 176 5112 388
spec 261 0 388
+ 258 8
= 5115 0
= 0 113
= 0 134
refl 136
law 5119
subst 5118 136 20 388 5120
refl 20
law 5122
subst 5117 20 136 5121 5123
= 5115 129
subst 3165 8 177 388 3167
+ 57 5022
+ 113 177
+ 128 9
= 0 5129
= 5129 0
+ 113 226
+ 128 4178
= 5133 0
+ 57 114
+ 57 2325
= 5136 226
spec 4684 0 4685
refl 5135
law 5139
subst 5137 114 5022 5138 5140
+ 128 226
+ 57 129
= 5142 5143
+ 237 11
+ 8 2362
= 5145 5146
all 5147
spec 37 113 388
spec 5148 57 5149
spec 5144 0 5150
subst 5134 5135 5127 5141 5151
= 5129 129
refl 5128
law 5154
subst 5153 177 226 5011 5155
subst 5131 5132 5127 5152 5156
subst 5130 5128 5127 5157 5155
+ 1359 0
+ 2985 8
= 5160 0
+ 2985 0
= 5162 5143
+ 4178 0
+ 57 11
= 5164 5165
all 5166
spec 26 57 388
spec 5167 113 5168
spec 5163 0 5169
subst 5161 5135 5127 5141 5170
= 5115 16
refl 2500
law 5173
subst 5172 2499 1359 4703 5174
subst 5116 5159 5127 5171 5175
subst 5116 5127 5128 5158 5176
subst 5125 177 8 5126 5177
subst 5116 136 20 5124 5178
mp 5078 5114 5179
intro 5180
mp 263 388 5181
intro 5182
gen 5183
mp 180 5113 5184
intro 5185
dne 5186
mp 5081 388 5187
intro 5188
= 113 114
subst 5048 0 1 388 5062
= 0 1682
refl 1134
law 5193
subst 5192 1134 20 1136 5194
subst 5190 1 0 5191 5195
subst 1048 28 8 388 5196
mp 40 388 5197
intro 5198
dne 5199
mp 5081 388 5200
intro 5201
mp 176 5189 5202
intro 5203
dne 5204
mp 5081 388 5205
intro 5206
gen 5207
mp 108 388 5208
intro 5209
dne 5210
intro 5211
intro 5212
gen 5213
gen 5214
mp 200 5111 5215
intro 5216
= 11 160
imp 5218 95
all 5219
imp 5220 95
imp 212 5221
all 5222
imp 190 5223
all 5224
imp 103 95
imp 5226 3204
all 5227
ind 190
spec 103 0 388
mp 103 388 5230
intro 5231
dne 5232
intro 5233
gen 5234
mp 5228 5229 5235
= 28 2499
imp 5237 95
all 5238
imp 5239 95
= 11 258
imp 5241 95
all 5242
imp 5243 95
spec 167 0 388
spec 166 20 5245
imp 2317 95
= 11 128
imp 5248 95
all 5249
imp 5250 95
imp 5247 5251
spec 5252 0 388
= 259 9
imp 5254 95
all 5255
imp 5256 95
imp 2317 5257
spec 167 20 388
spec 5258 0 5259
mp 122 5260 388
subst 3063 177 8 5126 5261
mp 5081 388 5262
intro 5263
mp 5052 5253 5264
mp 3194 5246 5265
subst 5244 177 8 5126 5266
mp 5240 388 5267
intro 5268
gen 5269
mp 180 5113 5270
intro 5271
dne 5272
mp 5221 388 5273
intro 5274
= 11 2499
imp 5276 95
all 5277
imp 5278 95
spec 103 9 388
subst 5279 1 0 5191 5280
mp 5221 388 5281
intro 5282
mp 176 5275 5283
intro 5284
dne 5285
intro 5286
gen 5287
intro 5288
gen 5289
mp 5225 5236 5290
mp 191 5217 5291
intro 5292
= 177 1
imp 5294 95
= 9 177
imp 5296 95
all 5297
imp 5298 95
imp 5295 5299
imp 182 5300
all 5301
imp 2253 95
= 1 177
imp 5304 95
all 5305
imp 5306 95
imp 5303 5307
ind 182
mp 2253 388 2259
intro 5310
dne 5311
intro 5312
mp 5308 5309 5313
= 177 177
spec 5297 0 388
refl 177
law 5317
mp 5315 5316 5318
intro 5319
intro 5320
intro 5321
gen 5322
mp 5302 5314 5323
mp 183 5293 5324
intro 5325
nz 0
law 5327
+ 8 177
= 5329 1638
+ 0 9
= 5331 2
= 9 1
imp 5332 5333
= 2568 16
= 160 8
imp 5335 5336
all 5337
spec 49 177 388
spec 5338 1 5339
spec 5334 8 5340
+ 20 9
= 5342 0
+ 160 8
= 5344 0
= 0 1134
refl 1638
law 5347
subst 5346 1638 8 1640 5348
subst 5345 8 1638 5349 388
+ 57 16
= 0 5344
+ 1394 8
= 5353 0
+ 57 21
= 5355 226
= 28 45
spec 18 8 388
spec 5357 0 5358
refl 5165
law 5360
subst 5356 11 16 5359 5361
+ 1394 0
+ 57 28
= 5363 5364
spec 5167 8 5168
spec 5365 0 5366
subst 5354 5165 5351 5362 5367
= 5344 16
spec 5357 57 5358
+ 20 57
= 0 5371
= 5371 0
s 1134
= 5374 177
refl 5000
law 5376
subst 5375 1638 8 1640 5377
addS 8 1
law 5379
subst 5373 5000 9 5378 5380
refl 4996
law 5382
subst 5372 4996 9 5381 5383
subst 4183 4996 4178 5370 5384
refl 10
law 5386
subst 5369 9 4178 5385 5387
subst 5345 5164 5351 5368 5388
subst 5352 10 5351 5389 5387
+ 8 226
+ 20 4178
= 5392 0
+ 20 226
= 5394 5364
+ 113 11
+ 8 114
= 5396 5397
all 5398
spec 37 8 388
spec 5399 57 5400
spec 5395 0 5401
subst 5393 5165 5351 5362 5402
= 5342 28
refl 5329
law 5405
subst 5404 177 226 5011 5406
subst 5343 5391 5351 5403 5407
subst 5343 5351 10 5390 5408
subst 5343 10 1638 5350 5409
mp 5330 5341 5410
mp 5294 5328 5411
mp 95 388 5412
intro 5413
gen 5414
mp 171 388 5415
intro 5416
dne 5417
intro 5418
gen 5419
mp 174 5326 5420
intro 5421
= 2500 160
imp 5423 95
all 5424
imp 5425 95
spec 5424 0 388
+ 2499 8
= 5428 177
= 0 136
refl 28
law 5431
subst 5430 28 8 388 5432
subst 3165 8 28 5433 3167
= 5428 0
+ 57 45
s 28
s 136
= 0 5438
= 5438 0
+ 45 57
+ 443 57
= 5442 0
+ 0 1394
= 5391 5165
spec 37 0 388
spec 36 57 5446
spec 5445 20 5447
+ 0 5371
+ 8 4683
= 5450 11
= 114 5022
spec 18 20 388
spec 5452 57 5453
refl 5449
law 5455
subst 5451 5371 1394 5454 5456
= 444 5397
spec 26 0 388
spec 25 20 5459
spec 5458 57 5460
subst 5443 5449 5444 5457 5461
subst 5443 5444 5436 5448 5462
s 45
= 0 5442
+ 45 1
s 5466
+ 443 1
s 5468
= 5469 177
add0 45
law 5471
refl 5467
law 5473
subst 5470 5466 45 5472 5474
addS 45 1
law 5476
subst 5443 5467 5464 5475 5477
refl 5441
law 5479
subst 5465 5441 5464 5478 5480
= 5438 177
spec 5452 0 5453
refl 5437
law 5484
subst 5482 28 45 5483 5485
subst 5440 5464 5441 5481 5486
subst 5440 5441 5436 5463 5487
subst 5439 5437 5436 5488 5485
+ 1359 8
= 5490 0
+ 57 136
= 5492 226
refl 5364
law 5494
subst 5493 28 45 5483 5495
= 5159 5135
spec 5167 20 5168
spec 5497 0 5498
subst 5491 5364 5436 5496 5499
= 5428 16
= 0 4683
= 4683 0
= 4690 177
refl 5374
law 5505
subst 5504 1134 20 1136 5506
addS 20 1
law 5508
subst 5503 5374 160 5507 5509
refl 5371
law 5511
subst 5502 5371 160 5510 5512
subst 2845 5371 1394 5454 5513
refl 161
law 5515
subst 5501 160 1394 5514 5516
subst 5435 5363 5436 5500 5517
subst 5435 5436 5437 5489 5518
subst 5429 28 8 5434 5519
mp 162 5427 5520
intro 5521
mp 5426 388 5522
intro 5523
gen 5524
mp 108 388 5525
intro 5526
dne 5527
intro 5528
gen 5529
gen 5530
mp 168 5422 5531
intro 5532
= 4594 147
imp 5534 95
all 5535
imp 5536 95
= 4606 291
imp 5538 95
all 5539
imp 5540 95
+ 454 293
+ 291 5542
= 5543 147
spec 5539 5542 388
+ 353 70
+ 4229 5546
= 5547 4414
+ 237 8
= 0 237
+ 236 20
= 0 5551
refl 5549
law 5553
subst 5552 5549 128 388 5554
refl 128
law 5556
subst 5550 128 5549 5555 5557
* 5551 8
+ 353 5559
+ 4229 5560
* 5551 0
= 5561 5562
= 0 2325
refl 114
law 5565
subst 5564 114 20 388 5566
subst 5117 20 114 5567 5123
= 5561 0
+ 454 404
+ 4266 5570
+ 70 5571
* 5549 114
* 5551 2325
= 0 5574
= 5574 0
+ 8 237
* 5577 5022
+ 20 236
+ 8 128
* 5579 5580
= 5581 0
+ 70 454
+ 4266 404
+ 5583 5584
+ 4409 353
+ 4268 420
+ 5586 5587
= 5588 0
+ 454 5584
+ 70 5590
+ 353 5587
+ 4409 5592
+ 4409 0
= 5593 5594
+ 353 4844
+ 4268 394
= 5596 5597
+ 404 11
+ 8 405
= 5599 5600
all 5601
spec 37 454 388
spec 5602 4266 5603
spec 5598 404 5604
refl 5591
law 5606
subst 5595 5590 5571 5605 5607
+ 5586 0
+ 4409 394
= 5609 5610
+ 469 8
+ 5612 0
+ 469 11
= 5613 5614
all 5615
spec 26 70 388
spec 5616 454 5617
spec 5611 5584 5618
subst 5589 5591 5572 5608 5619
* 8 5022
* 237 5022
+ 5621 5622
* 20 5580
* 236 5580
+ 5624 5625
= 5626 0
+ 5583 5622
+ 5586 5625
= 5629 5609
= 5625 0
+ 244 291
+ 352 4229
= 5633 0
+ 4266 291
+ 4268 4229
= 5636 4844
refl 5635
law 5638
subst 5637 291 404 4256 5639
= 5633 4260
refl 5632
law 5642
subst 5641 244 4266 4306 5643
subst 5634 5635 5584 5640 5644
* 236 11
+ 352 242
= 5646 5647
spec 4380 0 4381
spec 5648 113 5649
subst 5631 5632 5584 5645 5650
refl 5628
law 5652
subst 5630 5622 5584 5651 5653
+ 0 5625
= 5626 5655
= 5624 0
+ 65 454
+ 75 353
= 5659 4508
spec 3569 0 3570
refl 5658
law 5662
subst 5660 65 70 5661 5663
* 113 11
* 113 0
+ 149 5666
= 5665 5667
all 5668
spec 80 8 388
spec 5669 0 5670
spec 78 113 5671
subst 5657 5658 5583 5664 5672
refl 5623
law 5674
subst 5656 5621 5583 5673 5675
subst 5627 5628 5585 5654 5676
* 5579 0
+ 76 242
= 5678 5679
* 136 0
+ 5666 65
= 5681 5682
all 5683
spec 86 8 388
spec 5684 237 5685
spec 5680 5022 5686
subst 5582 5623 5585 5677 5687
subst 5582 5585 5572 5620 5688
* 5577 114
* 5579 2325
= 5691 5678
refl 5690
law 5693
subst 5692 114 5022 5138 5694
* 0 2325
= 5574 5696
+ 0 236
= 343 5698
spec 18 237 388
spec 5699 8 5700
refl 5573
law 5702
subst 5697 5549 5577 5701 5703
subst 5576 5690 5578 5695 5704
subst 5576 5578 5572 5689 5705
subst 5575 5573 5572 5706 5703
+ 4266 454
+ 70 5708
+ 404 5709
+ 4268 353
+ 4409 5711
+ 420 5712
= 5713 0
+ 404 5708
+ 70 5715
+ 420 5711
+ 4409 5717
= 5718 5594
= 5717 0
+ 404 454
+ 4266 5721
+ 420 353
+ 4268 5723
= 5724 4844
+ 0 420
= 421 5726
spec 18 404 388
spec 5727 454 5728
refl 5722
law 5730
subst 5725 5721 5570 5729 5731
+ 420 4844
+ 4268 421
= 5733 5734
* 237 437
+ 5736 11
+ 5736 0
+ 8 5738
= 5737 5739
all 5740
spec 37 404 388
spec 5741 4266 5742
spec 5735 454 5743
subst 5720 5722 5571 5732 5744
refl 5716
law 5746
subst 5719 5715 5571 5745 5747
+ 420 5594
+ 4409 421
= 5749 5750
spec 5741 70 5742
spec 5751 5708 5752
subst 5714 5716 5572 5748 5753
* 5549 0
+ 454 5755
+ 404 5756
+ 420 5560
= 5758 421
= 5560 0
+ 70 4266
+ 454 5761
+ 4409 4268
+ 353 5763
= 5764 0
+ 454 4266
+ 70 5766
+ 353 4268
+ 4409 5768
= 5769 5594
spec 4509 4266 4510
refl 5767
law 5772
subst 5770 5766 5708 5771 5773
+ 353 5594
= 5775 5610
spec 5602 70 5603
spec 5776 4266 5777
subst 5765 5767 5709 5774 5778
= 5560 394
= 5559 0
* 5577 0
* 5579 8
= 5783 0
+ 65 244
+ 75 352
= 5786 0
+ 70 244
+ 4409 352
= 5789 5594
refl 5788
law 5791
subst 5790 244 4266 4306 5792
+ 0 352
= 5786 5794
refl 5785
law 5796
subst 5795 65 70 5661 5797
subst 5787 5788 5761 5793 5798
spec 5680 0 5686
subst 5784 5785 5761 5799 5800
= 5559 70
refl 5755
law 5803
subst 5802 5549 5577 5701 5804
subst 5781 5782 5761 5801 5805
refl 5756
law 5807
subst 5780 5755 5761 5806 5808
subst 5760 5762 5709 5779 5809
refl 5757
law 5811
subst 5759 5756 5709 5810 5812
+ 0 5560
= 5561 5814
+ 291 5756
refl 5816
law 5817
subst 5815 291 404 4256 5818
subst 5569 5757 5710 5813 5819
subst 5569 5710 5572 5754 5820
subst 5569 5572 5573 5707 5821
subst 5563 114 20 5568 5822
subst 5548 5549 128 5558 5823
mp 5544 5545 5824
intro 5825
mp 5541 388 5826
intro 5827
gen 5828
mp 117 388 5829
intro 5830
dne 5831
mp 5537 388 5832
intro 5833
gen 5834
mp 132 388 5835
intro 5836
dne 5837
intro 5838
intro 5839
gen 5840
gen 5841
gen 5842
gen 5843
mp 159 5533 5844
intro 5845
+ 237 113
+ 5847 0
= 5848 134
imp 5849 95
all 5850
imp 5851 95
+ 236 128
+ 5853 0
= 5854 5847
imp 5855 95
all 5856
imp 5857 95
+ 5847 11
= 5859 134
spec 5856 11 388
+ 5853 21
= 5862 5022
+ 5551 0
= 5862 5864
= 5862 0
+ 8 477
+ 0 5867
+ 5549 114
+ 5551 2325
= 0 5870
= 5870 0
+ 5577 5022
+ 5579 5580
= 5874 0
+ 0 477
+ 8 5876
spec 5399 0 5400
spec 35 477 5878
+ 237 5022
+ 8 5880
+ 236 5580
+ 20 5882
= 5883 28
= 5882 0
+ 0 5847
+ 8 5853
= 5887 11
spec 5699 113 5700
refl 5886
law 5890
subst 5888 5847 477 5889 5891
+ 437 11
+ 8 2408
= 5893 5894
all 5895
spec 37 237 388
spec 5896 0 5897
spec 4921 113 5898
subst 5885 5886 5876 5892 5899
refl 5881
law 5901
subst 5884 5880 5876 5900 5902
+ 5579 0
+ 20 343
= 5904 5905
+ 136 0
= 5907 5396
all 5908
spec 26 8 388
spec 5909 237 5910
spec 5906 5022 5911
subst 5875 5881 5877 5903 5912
subst 5875 5877 5868 5879 5913
+ 5577 114
+ 5579 2325
= 5916 5904
refl 5915
law 5918
subst 5917 114 5022 5138 5919
+ 0 2325
= 5870 5921
refl 5869
law 5923
subst 5922 5549 5577 5701 5924
subst 5872 5915 5873 5920 5925
subst 5872 5873 5868 5914 5926
subst 5871 5869 5868 5927 5924
+ 477 16
+ 530 5016
= 5930 0
+ 0 5577
+ 113 5932
+ 8 5579
+ 128 5934
= 5935 0
+ 113 5577
+ 0 5937
+ 128 5579
+ 8 5939
= 5940 11
+ 128 28
+ 20 129
= 5942 5943
spec 5148 8 5149
spec 5944 237 5945
refl 5938
law 5947
subst 5941 5937 5867 5946 5948
+ 128 11
+ 8 129
= 5950 5951
spec 5148 0 5149
spec 5952 5577 5953
subst 5936 5938 5868 5949 5954
+ 237 16
+ 113 5956
+ 236 5016
+ 128 5958
= 5959 129
= 5958 0
+ 0 5549
+ 8 5551
= 5963 11
refl 5962
law 5965
subst 5964 5549 5577 5701 5966
spec 4921 8 5898
subst 5961 5962 5932 5967 5968
refl 5957
law 5970
subst 5960 5956 5932 5969 5971
+ 128 343
= 2296 5973
+ 5549 0
= 5975 5145
all 5976
spec 26 113 388
spec 5977 237 5978
spec 5974 16 5979
subst 5931 5957 5933 5972 5980
subst 5931 5933 5868 5955 5981
+ 477 11
+ 530 21
= 5984 2296
refl 5983
law 5986
subst 5985 11 16 5359 5987
+ 0 21
= 5862 5989
refl 5859
law 5991
subst 5990 5847 477 5889 5992
subst 5866 5983 5929 5988 5993
subst 5866 5929 5868 5982 5994
subst 5866 5868 5869 5928 5995
subst 5865 114 20 5568 5996
subst 5863 5549 128 5558 5997
mp 5860 5861 5998
intro 5999
mp 5858 388 6000
intro 6001
gen 6002
mp 117 388 6003
intro 6004
dne 6005
mp 5852 388 6006
intro 6007
gen 6008
mp 132 388 6009
intro 6010
dne 6011
intro 6012
intro 6013
gen 6014
gen 6015
gen 6016
gen 6017
mp 146 5846 6018
intro 6019
= 129 20
imp 6021 95
all 6022
imp 6023 95
= 5950 20
spec 2386 11 388
+ 237 21
= 6027 0
= 6027 16
= 0 128
+ 237 20
= 0 6031
refl 2325
law 6033
subst 6032 2325 113 388 6034
refl 113
law 6036
subst 6030 113 2325 6035 6037
+ 0 5580
+ 2325 0
+ 6031 8
= 0 6041
= 6041 0
+ 5580 0
+ 20 237
+ 6045 8
= 6046 0
+ 8 4386
spec 35 128 5878
+ 20 5549
= 6050 28
spec 4825 0 4826
refl 5951
law 6053
subst 6051 129 4386 6052 6054
+ 6045 0
+ 20 2362
= 6056 6057
spec 5909 128 5910
spec 6058 0 6059
subst 6047 5951 6048 6055 6060
subst 6047 6048 6039 6049 6061
= 6041 16
spec 4825 8 4826
refl 6040
law 6065
subst 6063 2325 5580 6064 6066
subst 6043 6044 6039 6062 6067
subst 6042 6040 6039 6068 6066
+ 128 16
+ 237 5016
= 6071 0
+ 8 6031
= 6073 11
refl 5921
law 6075
subst 6074 2325 5580 6064 6076
spec 4922 0 4923
spec 5147 8 6078
subst 6072 5921 6039 6077 6079
= 6027 2362
refl 5950
law 6082
subst 6081 11 16 5359 6083
subst 6028 6070 6039 6080 6084
subst 6028 6039 6040 6069 6085
subst 6029 2325 113 6038 6086
subst 6028 114 20 5568 6087
mp 6025 6026 6088
intro 6089
mp 2388 388 6090
intro 6091
gen 6092
mp 117 388 6093
intro 6094
dne 6095
mp 6024 388 6096
intro 6097
gen 6098
mp 117 388 6099
intro 6100
dne 6101
intro 6102
intro 6103
gen 6104
gen 6105
gen 6106
mp 127 6020 6107
intro 6108
= 1638 0
spec 107 1 388
= 1134 0
subst 6112 8 0 388 1640
mp 6110 6111 6113
intro 6114
intro 6115
gen 6116
gen 6117
mp 112 6109 6118
intro 6119
spec 101 0 388
mp 6 6121 4979
intro 6122
gen 6123
mp 104 6120 6124
intro 6125
spec 96 1 388
mp 3 6127 1065
intro 6128
gen 6129
mp 99 6126 6130
intro 6131
* 75 177
* 8 177
* 20 6134
= 6133 6135
imp 90 6136
all 6137
* 65 1
* 8 51
= 6139 6140
ind 90
* 75 1
= 6143 0
* 20 1
= 6145 76
= 0 3163
refl 51
law 6148
subst 6147 51 1 3170 6149
refl 3163
law 6151
subst 6146 1 51 6150 6152
= 0 6145
mul0 8
law 6155
subst 6154 3163 1 6156 6152
subst 1903 3163 6140 6153 6157
mul0 65
law 6159
subst 6144 1 6140 6158 6160
mp 6141 6142 6161
* 281 9
= 6163 0
+ 88 75
* 281 8
+ 6166 281
= 6167 0
+ 89 75
* 113 75
+ 6170 281
= 6171 0
+ 65 8
* 20 6173
+ 75 20
* 113 6175
= 6176 5666
* 20 9
= 0 6178
mulS 8 0
law 6180
refl 6134
law 6182
subst 6179 6134 6173 6181 6183
refl 6174
law 6185
subst 6177 6173 6134 6184 6186
= 0 6176
+ 75 0
* 113 6189
+ 6170 5666
= 6190 6191
* 128 11
+ 2367 293
= 6193 6194
all 6195
spec 80 20 388
spec 6196 65 6197
spec 6192 8 6198
subst 6188 6174 6169 6199 6186
subst 6172 6174 6135 6187 6200
+ 0 281
= 6167 6202
refl 6165
law 6204
subst 6203 88 89 388 6205
subst 6168 6169 6135 6201 6206
mulS 75 0
law 6208
subst 6164 6165 6135 6207 6209
intro 6210
gen 6211
mp 6138 6162 6212
gen 6213
gen 6214
mp 93 6132 6215
intro 6216
* 218 8
= 6218 0
* 0 21
* 8 218
= 6221 0
+ 3568 70
+ 454 4409
= 6224 0
+ 76 70
+ 149 4409
= 6227 4234
spec 72 0 388
spec 71 8 6229
refl 6226
law 6231
subst 6228 70 65 6230 6232
+ 0 4409
= 6224 6234
spec 71 20 6229
refl 6223
law 6237
subst 6235 3568 76 6236 6238
subst 6225 6226 83 6233 6239
* 8 114
+ 454 65
= 6241 6242
spec 80 0 388
spec 79 20 6244
spec 6243 8 6245
subst 6222 6223 83 6240 6246
* 218 0
* 0 218
= 6248 6249
spec 72 21 388
spec 6250 0 6251
subst 6219 6220 83 6247 6252
gen 6253
gen 6254
gen 6255
mp 87 6217 6256
intro 6257
* 20 5329
* 20 177
+ 75 6260
= 6259 6261
imp 78 6262
all 6263
* 8 2
+ 65 3163
= 6265 6266
ind 78
* 20 1638
= 6269 0
= 75 0
+ 65 1
+ 75 1
= 6273 6189
refl 6272
law 6275
subst 6274 1 3163 6157 6276
= 0 6273
add0 65
law 6279
subst 6278 6272 65 6280 6276
subst 6271 6272 6266 6277 6281
= 6269 76
refl 6265
law 6284
subst 6283 2 0 1065 6285
subst 6270 65 6266 6282 6286
mp 6267 6268 6287
* 113 5342
= 6289 0
* 20 12
s 21
* 113 6292
= 6293 0
+ 74 20
* 113 21
+ 6296 113
= 6297 0
+ 77 20
+ 281 149
+ 6300 113
= 6301 0
+ 76 20
+ 75 6303
+ 149 113
+ 281 6305
+ 281 0
= 6306 6307
* 113 9
= 0 6309
mulS 20 0
law 6311
refl 6260
law 6313
subst 6310 6260 6303 6312 6314
refl 6304
law 6316
subst 6308 6303 6260 6315 6317
+ 6300 0
+ 281 4234
= 6319 6320
+ 4407 8
+ 6322 0
+ 4407 11
= 6323 6324
all 6325
spec 26 75 388
spec 6326 76 6327
spec 6321 20 6328
subst 6302 6304 6261 6318 6329
= 6297 5022
refl 6295
law 6332
subst 6331 74 77 388 6333
subst 6298 6299 6261 6330 6334
mulS 20 11
law 6336
subst 6294 6295 6261 6335 6337
= 6289 5666
addS 8 0
law 6340
refl 6259
law 6342
subst 6339 5329 12 6341 6343
subst 6290 6291 6261 6338 6344
intro 6345
gen 6346
mp 6264 6288 6347
gen 6348
gen 6349
mp 81 6258 6350
intro 6351
* 177 8
= 6134 6353
imp 71 6354
all 6355
= 51 54
ind 71
= 0 318
refl 54
law 6360
subst 6359 54 1 1165 6361
subst 3164 1 54 6362 3170
mp 6357 6358 6363
= 6178 0
= 6175 0
+ 70 8
* 9 20
= 0 6368
spec 68 0 388
spec 67 8 6370
refl 6353
law 6372
subst 6369 6353 6367 6371 6373
= 6175 45
refl 6173
law 6376
subst 6375 65 70 388 6377
subst 6366 6367 6353 6374 6378
subst 6365 6173 6353 6379 6181
intro 6380
gen 6381
mp 6356 6364 6382
gen 6383
mp 73 6352 6384
intro 6385
* 9 177
+ 6134 177
= 6387 6388
imp 67 6389
all 6390
* 177 1
+ 51 1
= 6392 6393
ind 67
* 9 1
= 6396 0
+ 3163 1
= 0 6398
add0 51
law 6400
refl 6393
law 6402
subst 6399 6393 51 6401 6403
subst 1903 51 6393 6404 6150
mul0 177
law 6406
subst 6397 1 6393 6405 6407
mp 6394 6395 6408
* 160 9
= 6410 0
+ 64 9
* 160 8
+ 6413 160
= 6414 0
+ 66 9
+ 75 8
+ 6417 160
= 6418 0
+ 66 8
s 6420
+ 6417 20
s 6422
= 6423 0
+ 6173 0
s 6425
+ 6175 8
s 6427
= 6428 0
+ 6173 177
+ 6175 9
= 6431 5331
refl 6430
law 6433
subst 6432 6173 6134 6184 6434
= 0 6431
addS 6173 0
law 6437
subst 6436 6430 6426 6438 6434
subst 6429 6430 6388 6435 6439
= 6423 177
+ 6417 0
+ 6189 8
= 6442 6443
+ 281 8
+ 6445 0
+ 6307 8
= 6446 6447
all 6448
spec 32 65 388
spec 6449 0 6450
spec 6444 8 6451
refl 6421
law 6453
subst 6441 6420 6425 6452 6454
subst 6424 6426 6388 6440 6455
addS 66 8
law 6457
subst 6419 6421 6388 6456 6458
= 6414 2568
refl 6412
law 6461
subst 6460 64 66 388 6462
subst 6415 6416 6388 6459 6463
mulS 9 0
law 6465
subst 6411 6412 6388 6464 6466
intro 6467
gen 6468
mp 6391 6409 6469
gen 6470
mp 69 6386 6471
intro 6472
* 57 177
= 6474 177
imp 62 6475
all 6476
ind 62
mul0 57
law 6479
mp 3445 6478 6480
* 57 9
= 6482 0
= 3277 0
s 1344
s 3281
= 6486 0
s 61
s 556
= 6489 177
refl 6488
law 6491
subst 6490 61 0 388 6492
= 6486 177
add0 61
law 6495
refl 6485
law 6497
subst 6494 1344 61 6496 6498
subst 6487 6488 177 6493 6499
addS 61 1
law 6501
subst 6484 6485 177 6500 6502
mulS 57 0
law 6504
subst 6483 798 177 6503 6505
intro 6506
gen 6507
mp 6477 6481 6508
mp 63 6473 6509
intro 6510
= 3265 0
+ 51 0
+ 3163 8
= 6514 0
= 6514 16
refl 6513
law 6517
subst 6516 51 1 3170 6518
subst 6515 5 0 4979 6519
mulS 0 1
law 6521
subst 6512 6513 0 6520 6522
gen 6523
mp 60 6511 6524
intro 6525
* 1 177
= 6527 1
imp 55 6528
all 6529
ind 55
mul0 1
law 6532
mp 3629 6531 6533
* 1 9
= 6535 0
= 3379 0
add0 54
law 6538
subst 6537 54 1 388 6539
mulS 1 0
law 6541
subst 6536 797 1 6540 6542
intro 6543
gen 6544
mp 6530 6534 6545
mp 56 6526 6546
intro 6547
gen 3170
mp 53 6548 6549
intro 6550
= 114 28
= 113 20
imp 6552 6553
= 129 11
imp 6555 1620
all 6556
spec 43 20 388
spec 6557 8 6558
spec 6554 0 6559
= 136 0
spec 17 8 4994
subst 858 16 11 6562 388
subst 6561 45 11 6563 5483
mp 39 6560 6564
intro 6565
gen 6566
gen 6567
gen 6568
mp 50 6551 6569
intro 6570
+ 20 177
= 6572 5329
imp 6573 40
imp 41 6574
all 6575
= 1638 2
imp 6577 105
ind 41
subst 6112 2 0 1065 388
subst 217 1638 0 6580 5349
intro 6581
mp 6578 6579 6582
= 5437 12
inj 28 11
law 6585
+ 113 9
= 6587 0
subst 6588 5329 12 6341 388
= 0 6587
addS 20 0
law 6591
refl 6572
law 6593
subst 6590 6572 5437 6592 6594
subst 5440 6572 12 6589 6595
mp 6584 6586 6596
mp 39 388 6597
intro 6598
intro 6599
gen 6600
mp 6576 6583 6601
gen 6602
gen 6603
mp 44 6571 6604
intro 6605
+ 113 21
= 6607 0
+ 218 8
= 6609 0
+ 5016 0
+ 5017 0
+ 20 114
= 6612 6613
spec 5909 20 5910
spec 6614 0 6615
= 6609 16
spec 5452 8 5453
refl 22
law 6619
subst 6617 21 5016 6618 6620
subst 6610 6611 34 6616 6621
= 0 6609
+ 113 28
= 2324 6624
= 6040 5950
all 6626
spec 26 20 388
spec 6627 8 6628
spec 6625 0 6629
subst 6623 22 23 6630 6620
subst 6608 22 34 6622 6631
gen 6632
gen 6633
gen 6634
mp 38 6606 6635
intro 6636
+ 20 16
+ 136 20
= 0 6639
spec 6627 0 6628
spec 5908 8 6641
refl 29
law 6643
subst 6640 29 6638 6642 6644
= 6607 114
refl 23
law 6647
subst 6646 11 16 5359 6648
subst 6608 6638 29 6645 6649
subst 6610 23 29 6650 6630
gen 6651
gen 6652
gen 6653
mp 33 6637 6654
intro 6655
+ 21 177
+ 20 5329
= 6657 6658
imp 24 6659
all 6660
+ 11 1
+ 8 2
= 6662 6663
ind 24
+ 21 1
= 6666 0
= 21 28
= 0 1638
refl 2
law 6670
subst 6669 2 0 1065 6671
refl 11
law 6673
subst 6668 0 2 6672 6674
add0 11
law 6676
subst 6667 11 6663 6675 6677
mp 6664 6665 6678
+ 218 9
= 6680 0
s 22
s 6609
= 6683 0
s 23
s 6607
= 6686 0
+ 20 12
+ 113 6292
= 6689 114
= 0 5342
subst 6691 5329 12 6341 5406
refl 6688
law 6693
subst 6690 12 5329 6692 6694
= 0 6689
addS 20 11
law 6697
subst 6696 6688 6685 6698 6694
subst 6687 6688 6658 6695 6699
= 6683 177
refl 6682
law 6702
subst 6701 22 23 388 6703
subst 6684 6685 6658 6700 6704
addS 21 0
law 6706
subst 6681 6682 6658 6705 6707
intro 6708
gen 6709
mp 6661 6679 6710
gen 6711
gen 6712
mp 27 6656 6713
intro 6714
+ 177 8
= 5329 6716
imp 17 6717
all 6718
= 2 5
ind 17
= 0 1632
refl 5
law 6723
subst 6722 5 0 4979 6724
subst 6110 0 5 6725 1065
mp 6720 6721 6726
= 6292 0
s 16
+ 9 20
= 0 6730
spec 14 0 388
spec 13 8 6732
refl 6716
law 6734
subst 6731 6716 6729 6733 6735
= 6292 177
refl 12
law 6738
subst 6737 11 16 388 6739
subst 6728 6729 6716 6736 6740
subst 5343 12 6716 6741 6341
intro 6742
gen 6743
mp 6719 6727 6744
gen 6745
mp 19 6715 6746
intro 6747
+ 9 177
s 5329
= 6749 6750
imp 13 6751
all 6752
+ 177 1
= 6754 4999
ind 13
+ 9 1
= 6757 0
subst 5296 0 2 6672 5318
add0 177
law 6760
subst 6758 177 4999 6759 6761
mp 6755 6756 6762
+ 160 9
= 6764 0
s 10
s 5344
= 6767 0
s 12
s 6292
= 6770 177
refl 6769
law 6772
subst 6771 12 5329 6692 6773
= 6767 177
refl 6766
law 6776
subst 6775 10 12 388 6777
subst 6768 6769 6750 6774 6778
addS 9 0
law 6780
subst 6765 6766 6750 6779 6781
intro 6782
gen 6783
mp 6753 6763 6784
gen 6785
mp 15 6748 6786
intro 6787
+ 1 177
= 6789 177
imp 6 6790
all 6791
ind 6
mp 920 6793 1071
+ 1 9
= 6795 0
s 5
s 1632
= 6798 177
refl 6797
law 6800
subst 6799 5 0 388 6801
addS 1 0
law 6803
subst 6796 6797 177 6802 6804
intro 6805
gen 6806
mp 6792 6794 6807
mp 7 6788 6808
intro 6809
gen 1065
mp 4 6810 6811"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False))) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False))) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1))) → False)) → False) → (((n0 = 0) → ((n1 = (Nat.succ 0)) → False)) → False))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) → (((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, ((n4 + n6) = n3)) → (∃ n6 : Nat, ((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2)))))) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → (∃ n6 : Nat, (((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((((n0 * (Nat.succ 0)) + (0 * n1)) + n2) = ((0 * (Nat.succ 0)) + (0 * n1)))) → ((n0 = 0) ∧ (n1 = (Nat.succ 0)))))))) :=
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
