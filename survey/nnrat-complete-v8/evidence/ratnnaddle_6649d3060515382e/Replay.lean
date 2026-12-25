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
= 79 13
imp 197 30
all 198
imp 199 30
= 56 15
* 84 24
= 202 13
+ 61 24
= 204 55
imp 205 30
all 206
imp 207 30
+ 84 24
= 209 15
imp 210 30
all 211
imp 212 30
imp 208 213
imp 213 208
imp 215 30
imp 214 216
imp 217 30
imp 203 218
imp 201 219
imp 200 220
all 221
all 222
all 223
all 224
all 225
* 27 55
* 61 1
+ 227 228
+ 229 24
* 0 55
* 10 1
+ 231 232
= 230 233
imp 234 30
all 235
imp 236 30
* 5 13
* 15 9
+ 238 239
+ 240 24
* 6 13
* 84 9
+ 242 243
= 241 244
imp 245 30
all 246
imp 247 30
* 27 9
* 5 1
+ 249 250
* 251 135
* 61 13
* 15 55
+ 253 254
* 1 9
* 255 256
+ 252 257
+ 258 24
* 0 9
* 6 1
+ 260 261
* 262 135
* 10 13
* 84 55
+ 264 265
* 266 256
+ 263 267
= 259 268
imp 269 30
all 270
imp 271 30
imp 248 272
imp 237 273
all 274
all 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
all 283
all 284
all 285
+ 10 24
= 287 61
imp 288 30
all 289
imp 290 30
+ 15 24
= 292 84
imp 293 30
all 294
imp 295 30
+ 264 254
+ 297 24
+ 253 265
= 298 299
imp 300 30
all 301
imp 302 30
imp 296 303
imp 291 304
s 15
+ 306 24
= 307 84
imp 308 30
all 309
imp 310 30
s 297
+ 312 24
= 313 299
imp 314 30
all 315
imp 316 30
imp 311 317
imp 291 318
imp 319 30
imp 305 320
imp 321 30
imp 200 322
imp 83 323
all 324
all 325
all 326
all 327
all 328
all 329
imp 330 30
imp 286 331
imp 332 30
imp 333 30
imp 226 334
imp 335 30
imp 336 30
imp 196 337
imp 338 30"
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
= 263 72
imp 861 92
all 862
imp 863 92
imp 267 864
imp 343 865
all 866
all 867
imp 409 405
imp 401 869
all 870
all 871
all 872
= 73 140
imp 874 92
all 875
imp 876 92
= 73 125
imp 878 92
all 879
imp 880 92
imp 375 371
imp 510 882
all 883
imp 884 92
imp 881 885
imp 886 92
imp 887 92
imp 877 888
imp 889 92
* 8 20
* 891 0
* 8 140
= 892 893
imp 894 92
all 895
imp 896 92
* 8 125
= 892 898
imp 899 92
all 900
imp 901 92
all 758
imp 903 92
imp 902 904
imp 905 92
imp 906 92
imp 897 907
imp 908 92
imp 890 909
all 910
all 911
all 912
all 913
imp 199 92
imp 915 217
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
s 161
+ 954 0
= 955 72
imp 956 92
all 957
imp 958 92
= 592 20
imp 960 92
all 961
imp 962 92
imp 959 963
all 964
all 965
all 966
= 571 125
imp 968 92
all 969
imp 970 92
s 159
+ 972 0
= 973 161
imp 974 92
all 975
imp 976 92
imp 121 977
imp 343 978
imp 971 979
all 980
all 981
all 982
all 983
= 62 597
imp 985 92
all 986
imp 987 92
imp 988 769
all 989
imp 771 990
imp 829 991
all 992
all 993
all 994
= 72 140
imp 878 771
imp 996 997
imp 318 998
imp 741 999
all 1000
all 1001
all 1002
all 1003
all 1004
imp 337 92
imp 1006 204
imp 102 1007
all 1008
all 1009
= 72 1
= 62 919
imp 1012 92
all 1013
imp 1014 92
imp 252 92
imp 371 1016
imp 1017 92
imp 1015 1018
imp 1011 1019
all 1020
all 1021
all 1022
* 728 436
= 1024 1
= 597 1
+ 728 140
+ 1027 8
+ 436 125
+ 1029 20
= 1028 1030
+ 436 140
= 62 1032
imp 1033 92
all 1034
imp 1035 92
v n7
+ 1037 728
= 62 1038
imp 1039 92
all 1040
imp 1041 92
imp 1015 1042
imp 1036 1043
imp 1031 1044
imp 1011 1045
imp 1026 1046
imp 1025 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
v n8
* 1056 1037
= 1057 1
* 1056 8
* 728 20
+ 1059 1060
+ 1061 125
* 1037 8
* 436 20
+ 1063 1064
+ 1065 140
= 1062 1066
* 1038 125
= 62 1068
imp 1069 92
all 1070
imp 1071 92
v n9
+ 1073 1056
* 1074 20
= 62 1075
imp 1076 92
all 1077
imp 1078 92
imp 1036 1079
imp 1072 1080
imp 1067 1081
imp 1026 1082
imp 1025 1083
imp 1058 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
v n10
* 1095 1073
= 1096 1
* 1095 0
+ 1098 1059
+ 1099 436
* 1073 0
+ 1101 1063
+ 1102 728
= 1100 1103
v n12
v n11
+ 1105 1106
= 62 1107
imp 1108 92
all 1109
imp 1110 92
imp 732 768
imp 1111 1112
all 1113
+ 1095 1073
= 62 1115
imp 1116 92
all 1117
imp 1118 92
imp 510 768
imp 1119 1120
all 1121
+ 1056 1037
= 62 1123
imp 1124 92
all 1125
imp 1126 92
imp 1127 800
all 1128
imp 878 1129
imp 996 1130
imp 318 1131
imp 741 1132
imp 1122 1133
imp 1114 1134
imp 1104 1135
imp 1025 1136
imp 1058 1137
imp 1097 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
all 1145
all 1146
all 1147
all 1148
all 1149
imp 1036 1072
imp 1079 1151
imp 1067 1152
imp 1026 1153
imp 1025 1154
imp 1058 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
imp 1127 769
all 1166
imp 878 1167
imp 996 1168
imp 318 1169
imp 741 1170
imp 1122 1171
imp 1114 1172
imp 1104 1173
imp 1025 1174
imp 1058 1175
imp 1097 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
= 472 20
+ 436 0
= 1190 140
imp 1191 92
all 1192
imp 1193 92
imp 1194 130
imp 130 1194
imp 1196 92
imp 1195 1197
imp 1198 92
imp 406 1199
imp 1189 1200
imp 267 1201
all 1202
all 1203
all 1204
all 1205
all 1206
* 1105 140
* 436 1095
+ 1208 1209
+ 1210 0
* 1106 140
* 728 1095
+ 1212 1213
= 1211 1214
imp 1215 92
all 1216
imp 1217 92
* 1073 8
* 20 1037
+ 1219 1220
+ 1221 0
* 125 1037
+ 1059 1223
= 1222 1224
imp 1225 92
all 1226
imp 1227 92
* 1105 1037
* 1073 1095
+ 1229 1230
* 1231 470
+ 437 747
* 1095 1037
* 1233 1234
+ 1232 1235
+ 1236 0
* 1106 1037
* 1056 1095
+ 1238 1239
* 1240 470
* 728 8
* 125 140
+ 1242 1243
* 1244 1234
+ 1241 1245
= 1237 1246
imp 1247 92
all 1248
imp 1249 92
imp 1228 1250
imp 1218 1251
all 1252
all 1253
all 1254
all 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
+ 728 0
= 1265 436
imp 1266 92
all 1267
imp 1268 92
+ 1242 747
+ 1270 0
+ 437 1243
= 1271 1272
imp 1273 92
all 1274
imp 1275 92
imp 690 1276
imp 1269 1277
= 182 125
imp 1279 92
all 1280
imp 1281 92
s 1270
+ 1283 0
= 1284 1272
imp 1285 92
all 1286
imp 1287 92
imp 1282 1288
imp 1269 1289
imp 1290 92
imp 1278 1291
imp 1292 92
imp 267 1293
imp 656 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
imp 1301 92
imp 1264 1302
imp 1303 92
imp 1304 92
imp 1207 1305
imp 1306 92
* 1106 1095
= 1308 1
* 1073 1056
= 1310 1
* 1037 728
= 1312 1
* 1106 8
* 1073 20
+ 1314 1315
+ 1316 728
* 1095 8
* 1056 20
+ 1318 1319
+ 1320 1037
= 1317 1321
v n13
+ 1323 1105
= 62 1324
imp 1325 92
all 1326
imp 1327 92
= 62 1037
imp 1329 92
all 1330
imp 1331 92
imp 1332 768
imp 1328 1333
all 1334
+ 1106 1095
= 62 1336
imp 1337 92
all 1338
imp 1339 92
imp 1340 1112
all 1341
= 472 728
imp 1343 92
all 1344
imp 1345 92
= 472 436
imp 1347 92
all 1348
imp 1349 92
imp 732 510
imp 1332 1351
all 1352
imp 1353 92
imp 1350 1354
imp 1355 92
imp 1356 92
imp 1346 1357
imp 1358 92
= 539 436
= 161 140
= 62 1074
imp 1362 92
all 1363
imp 1364 92
imp 1365 511
all 1366
imp 1367 92
imp 375 1368
imp 1369 92
imp 1370 92
imp 1127 1371
imp 1372 92
* 125 436
= 62 1374
imp 1375 92
all 1376
imp 1377 92
* 140 728
= 62 1379
imp 1380 92
all 1381
imp 1382 92
imp 1383 252
imp 1365 1384
all 1385
imp 1386 92
imp 1378 1387
imp 1388 92
imp 1389 92
imp 1127 1390
imp 1391 92
* 470 0
* 140 1123
= 1393 1394
imp 1395 92
all 1396
imp 1397 92
* 140 1374
= 1393 1399
imp 1400 92
all 1401
imp 1402 92
* 436 1074
= 62 1404
imp 1405 92
all 1406
imp 1407 92
* 436 1379
= 62 1409
imp 1410 92
all 1411
imp 1412 92
= 62 1064
imp 1414 92
all 1415
imp 1416 92
imp 1413 1417
imp 1408 1418
all 1419
imp 1420 92
imp 1403 1421
imp 1422 92
imp 1423 92
imp 1398 1424
imp 1425 92
imp 1426 92
imp 1392 1427
imp 1428 92
imp 1373 1429
imp 1361 1430
imp 1360 1431
imp 656 1432
imp 1359 1433
imp 1342 1434
imp 1335 1435
imp 1322 1436
imp 1313 1437
imp 1311 1438
imp 1309 1439
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1451
hyp
mp 1127 1453 1453
intro 1454
intro 1455
mp 1372 1453 1456
intro 1457
dne 1458
mp 1127 1453 1459
* 125 72
* 140 539
= 1462 0
* 20 161
* 125 159
= 1465 319
refl 1464
law 1467
subst 1466 161 140 1453 1468
* 8 752
= 0 1465
= 1465 0
* 20 898
* 125 747
= 1474 0
* 891 125
* 752 0
* 20 319
= 1477 1478
* 161 0
* 125 62
= 1480 1481
all 1482
spec 89 8 1453
spec 1483 20 1484
spec 1479 125 1485
* 72 125
* 539 140
* 0 140
= 1488 1489
* 0 125
= 319 1491
spec 69 20 1453
spec 1492 8 1493
refl 1487
law 1495
subst 1490 72 891 1494 1496
= 0 1488
* 125 73
= 705 1499
* 140 62
= 1393 1501
all 1502
spec 89 20 1453
spec 1503 8 1504
spec 1500 125 1505
subst 1498 1487 1473 1506 1496
subst 1475 1487 1476 1497 1507
subst 1475 1476 1470 1486 1508
= 472 1489
spec 69 125 1453
spec 1510 8 1511
subst 1466 161 898 1512 1468
subst 1472 1473 1470 1509 1513
subst 1471 1464 1470 1514 1468
* 125 891
* 140 752
= 1517 0
* 8 539
* 20 597
= 1520 73
spec 1510 20 1511
refl 1519
law 1523
subst 1521 539 752 1522 1524
* 898 20
* 747 0
* 20 472
= 1527 1528
spec 1483 125 1484
spec 1529 20 1530
* 161 20
* 159 125
= 1533 1491
refl 1532
law 1535
subst 1534 161 898 1512 1536
= 0 1533
* 159 0
* 140 73
= 1539 1540
* 437 0
* 436 62
= 1542 1543
all 1544
spec 89 125 1453
spec 1545 8 1546
spec 1541 20 1547
subst 1538 1532 1516 1548 1536
subst 1518 1532 1526 1537 1549
subst 1518 1526 1519 1531 1550
subst 1518 1519 1470 1525 1551
= 1462 472
refl 1461
law 1554
subst 1553 72 891 1494 1555
subst 1463 1516 1470 1552 1556
subst 1463 1470 1464 1515 1557
subst 1463 1464 747 1469 1558
= 73 436
imp 1560 92
all 1561
imp 1562 92
= 73 437
imp 1564 92
all 1565
imp 1566 92
imp 1563 1567
spec 798 0 1453
spec 797 125 1569
spec 1568 72 1570
mp 1370 1453 1453
intro 1572
intro 1573
mp 1372 1453 1574
intro 1575
dne 1576
mp 375 1453 1453
intro 1578
intro 1579
mp 1369 1577 1580
intro 1581
dne 1582
mp 375 1571 1583
subst 432 1461 747 1559 1584
mp 1378 1453 1585
imp 732 371
imp 1119 1587
all 1588
imp 1589 92
imp 1563 1590
= 73 1074
imp 1592 92
all 1593
imp 1594 92
imp 1591 92
imp 1596 92
imp 1595 1597
mp 1596 1453 1453
intro 1599
intro 1600
mp 1598 1453 1601
intro 1602
dne 1603
mp 1589 1453 1453
intro 1605
intro 1606
mp 1591 1604 1607
intro 1608
dne 1609
spec 1588 0 1610
mp 1365 1611 1453
* 436 597
= 62 1613
imp 1614 92
all 1615
imp 1616 92
imp 1617 510
imp 510 1617
imp 1619 92
imp 1618 1620
* 436 140
= 62 1622
imp 1623 92
all 1624
imp 1625 92
imp 1626 768
imp 252 1627
all 1628
= 62 1024
imp 1630 92
all 1631
imp 1632 92
imp 1633 768
imp 252 1634
all 1635
* 728 1622
= 62 1637
imp 1638 92
all 1639
imp 1640 92
imp 1641 732
imp 732 1641
imp 1643 92
imp 1642 1644
imp 1645 92
imp 1636 1646
* 1037 20
= 62 1648
imp 1649 92
all 1650
imp 1651 92
imp 1652 1332
imp 1332 1652
imp 1654 92
imp 1653 1655
imp 1656 92
imp 802 1657
all 1658
spec 814 140 1453
spec 1659 539 1660
spec 1647 0 1661
imp 1119 1627
all 1663
= 73 1115
imp 1665 92
all 1666
imp 1667 92
imp 1340 769
all 1669
imp 1670 771
imp 1668 1671
spec 833 0 1453
spec 832 1123 1673
spec 1672 539 1674
mp 1365 1675 1453
imp 1119 768
imp 1626 1677
all 1678
imp 1633 769
all 1680
imp 1681 1636
spec 836 539 1453
spec 1682 1123 1683
imp 375 1677
all 1685
imp 510 1677
all 1687
imp 732 769
all 1689
imp 510 769
all 1691
imp 1692 1681
imp 1690 1693
imp 1332 769
all 1695
* 1037 125
= 62 1697
imp 1698 92
all 1699
imp 1700 92
imp 1701 769
all 1702
imp 771 1703
imp 1696 1704
all 1705
spec 994 125 1453
spec 1706 20 1707
spec 1694 1123 1708
imp 1340 768
imp 252 1710
all 1711
imp 1670 1712
spec 836 1123 1453
spec 1713 125 1714
= 159 436
= 597 728
= 263 436
imp 1718 92
all 1719
imp 1720 92
= 439 1037
imp 1722 92
all 1723
imp 1724 92
= 439 728
imp 1726 92
all 1727
imp 1728 92
= 62 1056
imp 1730 92
all 1731
imp 1732 92
imp 1332 732
imp 1733 1734
all 1735
imp 1736 92
imp 1729 1737
imp 1738 92
imp 1739 92
imp 1725 1740
imp 1741 92
imp 1111 1333
all 1743
v n14
+ 1745 1323
= 62 1746
imp 1747 92
all 1748
imp 1749 92
imp 1733 768
imp 1750 1751
all 1752
* 1105 20
* 1095 125
+ 1754 1755
+ 1756 1037
* 1106 20
* 1073 125
+ 1758 1759
+ 1760 1056
= 1757 1761
* 1105 1106
= 1763 1
* 1323 1105
= 1765 1
* 1323 0
+ 1767 1212
+ 1768 1056
* 1105 0
* 1095 140
+ 1770 1771
+ 1772 1073
= 1769 1773
v n15
+ 1775 1745
= 62 1776
imp 1777 92
all 1778
imp 1779 92
= 62 1073
imp 1781 92
all 1782
imp 1783 92
imp 1784 768
imp 1780 1785
all 1786
imp 1328 1751
all 1788
= 940 1056
imp 1790 92
all 1791
imp 1792 92
= 940 1037
imp 1794 92
all 1795
imp 1796 92
imp 1733 1332
imp 1784 1798
all 1799
imp 1800 92
imp 1797 1801
imp 1802 92
imp 1803 92
imp 1793 1804
imp 1805 92
= 263 728
imp 1807 92
all 1808
imp 1809 92
= 1622 1037
imp 1726 1342
imp 1811 1812
imp 1810 1813
imp 1806 1814
imp 1789 1815
imp 1787 1816
imp 1774 1817
imp 1311 1818
imp 1309 1819
imp 1766 1820
* 1745 1323
= 1822 1
* 1745 0
* 1105 8
+ 1824 1825
+ 1826 1073
+ 1767 1314
+ 1828 1095
= 1827 1829
v n16
+ 1831 1775
= 62 1832
imp 1833 92
all 1834
imp 1835 92
= 62 1095
imp 1837 92
all 1838
imp 1839 92
imp 1840 768
imp 1836 1841
all 1842
imp 1750 1785
all 1844
* 1037 0
= 1846 1073
imp 1847 92
all 1848
imp 1849 92
= 1846 1056
imp 1851 92
all 1852
imp 1853 92
imp 1784 1733
imp 1840 1855
all 1856
imp 1857 92
imp 1854 1858
imp 1859 92
imp 1860 92
imp 1850 1861
imp 1862 92
= 263 1037
imp 1864 92
all 1865
imp 1866 92
= 1242 1056
imp 1111 800
all 1869
imp 1794 1870
imp 1868 1871
imp 1867 1872
imp 1863 1873
imp 1845 1874
imp 1843 1875
imp 1830 1876
imp 1097 1877
imp 1764 1878
imp 1823 1879
all 1880
* 1775 1745
= 1882 1
* 1775 0
* 1323 8
+ 1884 1885
+ 1886 1095
+ 1826 1106
= 1887 1888
v n17
+ 1890 1831
= 62 1891
imp 1892 92
all 1893
imp 1894 92
= 62 1106
imp 1896 92
all 1897
imp 1898 92
imp 1899 768
imp 1895 1900
all 1901
imp 1780 1841
all 1903
= 319 1095
imp 1905 92
all 1906
imp 1907 92
= 319 1073
imp 1909 92
all 1910
imp 1911 92
imp 1840 375
imp 1899 1913
all 1914
imp 1915 92
imp 1912 1916
imp 1917 92
imp 1918 92
imp 1908 1919
imp 1920 92
= 72 1073
= 73 1056
imp 1328 800
all 1924
imp 1923 1925
imp 1922 1926
imp 318 1927
imp 1921 1928
imp 1904 1929
imp 1902 1930
imp 1889 1931
imp 1309 1932
imp 1766 1933
imp 1883 1934
all 1935
all 1936
* 1831 1775
= 1938 1
* 1831 0
* 1745 8
+ 1940 1941
+ 1942 1106
+ 1886 1105
= 1943 1944
v n18
+ 1946 1890
= 62 1947
imp 1948 92
all 1949
imp 1950 92
= 62 1105
imp 1952 92
all 1953
imp 1954 92
imp 1955 768
imp 1951 1956
all 1957
imp 1836 1120
all 1959
= 319 1106
imp 1961 92
all 1962
imp 1963 92
imp 1955 733
all 1965
imp 1966 92
imp 727 1967
imp 1968 92
imp 1969 92
imp 1964 1970
imp 1971 92
= 72 1095
imp 1750 800
all 1974
imp 878 1975
imp 1973 1976
imp 318 1977
imp 1972 1978
imp 1960 1979
imp 1958 1980
imp 1945 1981
imp 1764 1982
imp 1823 1983
imp 1939 1984
all 1985
all 1986
all 1987
* 1890 1831
= 1989 1
* 1890 0
* 1775 8
+ 1991 1992
+ 1993 1105
+ 1942 1323
= 1994 1995
v n19
+ 1997 1946
= 62 1998
imp 1999 92
all 2000
imp 2001 92
imp 2002 1112
all 2003
imp 1895 1120
all 2005
imp 1780 800
all 2007
imp 878 2008
imp 996 2009
imp 318 2010
imp 741 2011
imp 2006 2012
imp 2004 2013
imp 1996 2014
imp 1766 2015
imp 1883 2016
imp 1990 2017
all 2018
all 2019
all 2020
all 2021
* 1946 1890
= 2023 1
* 1745 436
= 2025 1
* 1946 0
* 1831 8
+ 2027 2028
+ 2029 436
+ 1993 1745
= 2030 2031
v n20
+ 2033 1997
= 62 2034
imp 2035 92
all 2036
imp 2037 92
imp 2038 1112
all 2039
imp 1951 1120
all 2041
+ 1831 1037
= 62 2043
imp 2044 92
all 2045
imp 2046 92
imp 2047 800
all 2048
imp 878 2049
imp 996 2050
imp 318 2051
imp 741 2052
imp 2042 2053
imp 2040 2054
imp 2032 2055
imp 2026 2056
imp 1939 2057
imp 2024 2058
all 2059
all 2060
all 2061
all 2062
all 2063
* 1997 1946
= 2065 1
* 1997 0
* 1890 8
+ 2067 2068
+ 2069 436
+ 2029 728
= 2070 2071
v n21
+ 2073 2033
= 62 2074
imp 2075 92
all 2076
imp 2077 92
imp 2078 1112
all 2079
imp 2002 1120
all 2081
imp 2082 1133
imp 2080 2083
imp 2072 2084
imp 1025 2085
imp 1990 2086
imp 2066 2087
all 2088
all 2089
all 2090
all 2091
all 2092
all 2093
* 2033 1997
= 2095 1
* 1946 1037
= 2097 1
* 2033 0
* 1946 8
+ 2099 2100
+ 2101 436
+ 2067 1063
+ 2103 728
= 2102 2104
v n22
+ 2106 2073
= 62 2107
imp 2108 92
all 2109
imp 2110 92
imp 2111 1112
all 2112
+ 2033 1073
= 62 2114
imp 2115 92
all 2116
imp 2117 92
imp 2118 1120
all 2119
imp 2120 1133
imp 2113 2121
imp 2105 2122
imp 1025 2123
imp 2098 2124
imp 2096 2125
all 2126
all 2127
all 2128
all 2129
all 2130
all 2131
all 2132
* 2073 2033
= 2134 1
* 2073 0
+ 2136 1059
+ 2137 436
+ 2099 1063
+ 2139 728
= 2138 2140
v n23
+ 2142 2106
= 62 2143
imp 2144 92
all 2145
imp 2146 92
imp 2147 1112
all 2148
imp 2149 1134
imp 2141 2150
imp 1025 2151
imp 1058 2152
imp 2135 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
all 2161
* 2106 1073
= 2163 1
* 2106 0
+ 2165 1059
+ 2166 436
= 2167 1103
v n24
+ 2169 1106
= 62 2170
imp 2171 92
all 2172
imp 2173 92
imp 2174 1112
all 2175
imp 2176 1134
imp 2168 2177
imp 1025 2178
imp 1058 2179
imp 2164 2180
all 2181
all 2182
all 2183
all 2184
all 2185
all 2186
all 2187
all 2188
all 2189
spec 1149 1105 1453
spec 2190 1106 2191
spec 2162 1095 2192
spec 2133 1073 2193
spec 2094 1056 2194
spec 2064 1037 2195
spec 2022 728 2196
spec 1988 436 2197
spec 1937 140 2198
spec 1881 125 2199
spec 1821 20 2200
mp 1764 2201 1453
mp 1097 2202 1453
mp 1058 2203 1453
mp 1762 2204 1453
mp 1753 2205 1453
mp 1744 2206 1453
mp 1742 2207 1453
mp 1721 2208 1453
mp 1717 2209 1453
mp 1716 2210 1453
mp 1122 1715 2211
mp 1688 1709 2212
imp 1119 816
all 2214
spec 1713 20 1714
imp 1726 1670
imp 1811 2217
imp 1810 2218
imp 1806 2219
imp 1789 2220
imp 1787 2221
imp 1774 2222
imp 1311 2223
imp 1309 2224
imp 1766 2225
imp 1111 769
all 2227
imp 1794 2228
imp 1868 2229
imp 1867 2230
imp 1863 2231
imp 1845 2232
imp 1843 2233
imp 1830 2234
imp 1097 2235
imp 1764 2236
imp 1823 2237
all 2238
imp 1328 769
all 2240
imp 1923 2241
imp 1922 2242
imp 318 2243
imp 1921 2244
imp 1904 2245
imp 1902 2246
imp 1889 2247
imp 1309 2248
imp 1766 2249
imp 1883 2250
all 2251
all 2252
imp 1750 769
all 2254
imp 878 2255
imp 1973 2256
imp 318 2257
imp 1972 2258
imp 1960 2259
imp 1958 2260
imp 1945 2261
imp 1764 2262
imp 1823 2263
imp 1939 2264
all 2265
all 2266
all 2267
imp 1780 769
all 2269
imp 878 2270
imp 996 2271
imp 318 2272
imp 741 2273
imp 2006 2274
imp 2004 2275
imp 1996 2276
imp 1766 2277
imp 1883 2278
imp 1990 2279
all 2280
all 2281
all 2282
all 2283
imp 2047 769
all 2285
imp 878 2286
imp 996 2287
imp 318 2288
imp 741 2289
imp 2042 2290
imp 2040 2291
imp 2032 2292
imp 2026 2293
imp 1939 2294
imp 2024 2295
all 2296
all 2297
all 2298
all 2299
all 2300
imp 2082 1171
imp 2080 2302
imp 2072 2303
imp 1025 2304
imp 1990 2305
imp 2066 2306
all 2307
all 2308
all 2309
all 2310
all 2311
all 2312
imp 2120 1171
imp 2113 2314
imp 2105 2315
imp 1025 2316
imp 2098 2317
imp 2096 2318
all 2319
all 2320
all 2321
all 2322
all 2323
all 2324
all 2325
imp 2149 1172
imp 2141 2327
imp 1025 2328
imp 1058 2329
imp 2135 2330
all 2331
all 2332
all 2333
all 2334
all 2335
all 2336
all 2337
all 2338
imp 2176 1172
imp 2168 2340
imp 1025 2341
imp 1058 2342
imp 2164 2343
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
all 2350
all 2351
all 2352
spec 1187 1105 1453
spec 2353 1106 2354
spec 2339 1095 2355
spec 2326 1073 2356
spec 2313 1056 2357
spec 2301 1037 2358
spec 2284 728 2359
spec 2268 436 2360
spec 2253 140 2361
spec 2239 125 2362
spec 2226 20 2363
mp 1764 2364 1453
mp 1097 2365 1453
mp 1058 2366 1453
mp 1762 2367 1453
mp 1753 2368 1453
mp 1744 2369 1453
mp 1742 2370 1453
mp 1721 2371 1453
mp 1717 2372 1453
mp 1716 2373 1453
mp 2215 2216 2374
mp 1686 2213 2375
mp 1679 1684 2376
mp 1664 1676 2377
mp 1629 1662 2378
mp 1618 1453 1453
intro 2380
intro 2381
mp 1621 2379 2382
intro 2383
dne 2384
= 0 1613
= 1613 0
* 436 125
* 140 2388
= 2389 472
refl 1465
law 2391
subst 2390 159 436 1453 2392
* 20 1243
= 0 2389
= 2389 0
= 1399 0
* 752 140
* 1243 0
* 125 472
= 2399 2400
spec 1503 125 1504
spec 2401 140 2402
* 597 436
* 0 436
= 2404 2405
refl 1488
law 2407
subst 2406 539 752 1522 2408
= 0 2404
* 597 0
* 140 319
= 2411 2412
spec 1545 20 1546
spec 2413 140 2414
subst 2410 1488 1474 2415 2408
subst 2397 1488 2398 2409 2416
subst 2397 2398 2394 2403 2417
= 439 2405
spec 69 140 1453
spec 2419 20 2420
subst 2390 159 747 2421 2392
subst 2396 1474 2394 2418 2422
subst 2395 1465 2394 2423 2392
* 436 1243
= 2425 0
* 125 1622
= 2427 319
spec 2419 125 2420
refl 1520
law 2430
subst 2428 597 1243 2429 2431
* 747 125
* 1374 0
* 125 439
= 2434 2435
spec 1503 140 1504
spec 2436 125 2437
* 2388 140
= 2439 1489
refl 1533
law 2441
subst 2440 159 747 2421 2442
= 0 2439
* 2388 0
* 436 319
= 2445 2446
* 1242 0
* 728 62
= 2448 2449
all 2450
spec 89 140 1453
spec 2451 20 2452
spec 2447 125 2453
subst 2444 1533 1517 2454 2442
subst 2426 1533 2433 2443 2455
subst 2426 2433 1520 2438 2456
subst 2426 1520 2394 2432 2457
= 1613 439
refl 1462
law 2460
subst 2459 539 752 1522 2461
subst 2387 1517 2394 2458 2462
subst 2387 2394 1465 2424 2463
subst 2387 1465 1374 2393 2464
subst 2386 1462 1374 2465 2461
subst 432 1374 1462 2466 1453
mp 1617 2385 2467
mp 510 1612 2468
intro 2469
intro 2470
gen 2471
mp 1386 1586 2472
intro 2473
mp 1389 1460 2474
intro 2475
mp 1392 1453 2476
= 73 1379
imp 2478 92
all 2479
imp 2480 92
* 436 1037
= 62 2482
imp 2483 92
all 2484
imp 2485 92
imp 2486 371
imp 1119 2487
all 2488
imp 2489 92
imp 2481 2490
imp 2491 92
imp 2492 92
imp 1595 2493
imp 2494 92
* 8 1074
= 892 2496
imp 2497 92
all 2498
imp 2499 92
* 8 1379
= 892 2501
imp 2502 92
all 2503
imp 2504 92
* 20 1115
= 62 2506
imp 2507 92
all 2508
imp 2509 92
* 20 2482
= 62 2511
imp 2512 92
all 2513
imp 2514 92
imp 2515 756
imp 2510 2516
all 2517
imp 2518 92
imp 2505 2519
imp 2520 92
imp 2521 92
imp 2500 2522
imp 2523 92
imp 2495 2524
= 73 2482
imp 2526 92
all 2527
imp 2528 92
* 728 1056
= 62 2530
imp 2531 92
all 2532
imp 2533 92
imp 2534 371
imp 1340 2535
all 2536
imp 2537 92
imp 2529 2538
imp 2539 92
imp 2540 92
imp 1668 2541
imp 2542 92
* 8 1115
= 892 2544
imp 2545 92
all 2546
imp 2547 92
* 8 2482
= 892 2549
imp 2550 92
all 2551
imp 2552 92
* 20 1336
= 62 2554
imp 2555 92
all 2556
imp 2557 92
* 20 2530
= 62 2559
imp 2560 92
all 2561
imp 2562 92
imp 2563 756
imp 2558 2564
all 2565
imp 2566 92
imp 2553 2567
imp 2568 92
imp 2569 92
imp 2548 2570
imp 2571 92
imp 2543 2572
all 2573
= 73 1336
imp 2575 92
all 2576
imp 2577 92
imp 1111 882
all 2579
imp 2580 92
imp 881 2581
imp 2582 92
imp 2583 92
imp 2578 2584
imp 2585 92
* 8 1336
= 892 2587
imp 2588 92
all 2589
imp 2590 92
* 20 1107
= 62 2592
imp 2593 92
all 2594
imp 2595 92
imp 2596 757
all 2597
imp 2598 92
imp 902 2599
imp 2600 92
imp 2601 92
imp 2591 2602
imp 2603 92
imp 2586 2604
all 2605
all 2606
spec 913 1038 1453
spec 2607 747 2608
spec 2574 0 2609
spec 2525 125 2610
mp 1392 2611 2476
mp 1426 2477 2612
intro 2613
intro 2614
intro 2615
intro 2616
intro 2617
intro 2618
intro 2619
intro 2620
intro 2621
intro 2622
intro 2623
intro 2624
gen 2625
gen 2626
gen 2627
gen 2628
gen 2629
gen 2630
gen 2631
gen 2632
gen 2633
gen 2634
gen 2635
gen 2636
mp 1452 1453 2637
imp 1282 92
= 592 8
imp 2640 92
all 2641
imp 2642 92
imp 2643 92
= 11 125
imp 2645 92
all 2646
imp 2647 92
imp 2644 2648
spec 917 8 1453
spec 2649 20 2650
s 470
+ 2652 0
= 2653 437
imp 2654 92
all 2655
imp 2656 92
= 571 436
imp 2658 92
all 2659
imp 2660 92
= 11 436
imp 2662 92
all 2663
imp 2664 92
+ 572 0
= 2666 8
imp 2667 92
all 2668
imp 2669 92
imp 2670 92
imp 2665 2671
imp 217 915
all 2673
s 21
+ 2675 0
= 2676 21
imp 2677 92
all 2678
imp 2679 92
spec 194 11 1453
+ 8 181
+ 2682 0
= 2683 21
imp 2684 92
all 2685
imp 2686 92
= 2676 2682
imp 2688 92
all 2689
imp 2690 92
s 919
+ 2692 0
+ 20 275
= 2693 2694
imp 2695 92
all 2696
imp 2697 92
+ 2694 0
= 2699 8
imp 2700 92
all 2701
imp 2702 92
= 2693 8
imp 2704 92
all 2705
imp 2706 92
imp 2703 2707
imp 2698 2708
s 938
+ 2710 0
= 2711 20
imp 2712 92
all 2713
imp 2714 92
= 2711 8
imp 2716 92
all 2717
imp 2718 92
imp 121 2719
imp 2715 2720
all 2721
+ 0 9
spec 138 12 1453
spec 2722 2723 2724
spec 2709 11 2725
+ 12 1
= 2727 2723
spec 2689 1 1453
+ 2675 1
= 2730 0
* 54 8
+ 2732 54
+ 58 2733
= 0 2682
= 2682 0
* 1 8
+ 2737 1
+ 58 2738
+ 51 2733
+ 2739 2740
+ 2738 2733
= 2742 2733
+ 54 1
= 2744 54
+ 929 1
* 54 20
+ 2747 54
+ 2746 2748
= 2749 2748
+ 58 2746
+ 51 2748
+ 2751 2752
+ 58 2748
= 2753 2754
imp 2750 2755
imp 2745 2756
* 1 125
+ 2758 1
* 54 125
+ 2760 54
+ 2759 2761
= 2762 8
+ 58 2759
+ 51 2761
+ 2764 2765
+ 58 8
= 2766 2767
imp 2763 2768
imp 2745 2769
all 2770
= 2744 20
* 1 140
+ 2773 1
* 54 140
+ 2775 54
+ 2774 2776
= 2777 8
+ 58 2774
+ 51 2776
+ 2779 2780
= 2781 348
imp 2778 2782
imp 2772 2783
all 2784
all 2785
* 1 436
+ 2787 1
+ 2788 125
= 2789 8
+ 58 2788
+ 51 125
+ 2791 2792
= 2793 348
imp 2790 2794
imp 2772 2795
all 2796
all 2797
all 2798
+ 58 140
+ 2800 2792
= 2801 348
imp 939 2802
imp 2772 2803
all 2804
all 2805
all 2806
all 2807
+ 54 436
= 2809 20
+ 2800 942
= 2811 348
imp 939 2812
imp 2810 2813
all 2814
all 2815
all 2816
all 2817
all 2818
spec 952 54 1453
spec 2819 1 2820
spec 2808 2738 2821
spec 2799 2733 2822
spec 2786 54 2823
spec 2771 2733 2824
spec 2757 0 2825
spec 3 54 1453
mp 2745 2826 2827
+ 1 54
= 2829 54
+ 51 1
+ 58 54
+ 2831 2832
= 2833 2832
imp 2830 2834
imp 2830 2835
= 2829 8
= 2833 2767
imp 2837 2838
imp 2830 2839
all 2840
= 2829 20
= 2833 348
imp 2837 2843
imp 2842 2844
all 2845
all 2846
+ 1 125
= 2848 8
+ 58 125
+ 2831 2850
= 2851 348
imp 2849 2852
imp 2842 2853
all 2854
all 2855
all 2856
+ 51 140
+ 2858 2850
= 2859 348
imp 939 2860
imp 2842 2861
all 2862
all 2863
all 2864
all 2865
+ 1 436
= 2867 20
+ 2858 942
= 2869 348
imp 939 2870
imp 2868 2871
all 2872
all 2873
all 2874
all 2875
all 2876
spec 952 1 1453
spec 2877 54 2878
spec 2866 1 2879
spec 2857 54 2880
spec 2847 54 2881
spec 2841 54 2882
spec 2836 8 2883
spec 6 54 1453
mp 2830 2884 2885
mp 2830 2886 2885
mp 2743 2828 2887
= 9 2740
= 0 2739
+ 2732 2746
= 8 2891
= 181 0
+ 2891 0
= 2682 2894
imp 2893 2895
imp 2892 2896
= 275 0
= 2694 11
imp 2898 2899
imp 40 2900
all 2901
spec 925 0 1453
spec 924 9 2903
spec 2902 2739 2904
spec 2897 2740 2905
= 0 2891
= 2891 0
add0 0
law 2909
+ 0 2738
+ 8 2746
= 2912 11
= 2746 0
+ 1 1
add0 1
law 2916
= 2746 2
spec 52 8 1453
refl 2738
law 2920
subst 2918 2737 1 2919 2921
subst 2914 2915 1 2917 2922
refl 2911
law 2924
subst 2913 2738 1 2923 2925
+ 0 2746
= 2891 2927
spec 59 0 1453
refl 2739
law 2930
subst 2928 58 0 2929 2931
subst 2908 2911 2 2926 2932
subst 2908 2 0 2910 2933
subst 2907 2739 0 2934 2931
mp 2890 2906 2935
+ 54 8
+ 54 20
= 2938 0
+ 2737 54
+ 51 2940
+ 2732 1
+ 51 2942
+ 2941 2943
+ 2940 2942
= 2945 2733
= 2915 1
+ 929 54
+ 2747 1
+ 2948 2949
= 2950 2748
+ 51 2948
+ 51 2949
+ 2952 2953
= 2954 2752
imp 2951 2955
imp 2947 2956
+ 2758 54
+ 2760 1
+ 2958 2959
= 2960 8
+ 51 2958
+ 51 2959
+ 2962 2963
+ 51 8
= 2964 2965
imp 2961 2966
imp 2947 2967
all 2968
= 2915 20
+ 2773 54
+ 2775 1
+ 2971 2972
= 2973 8
+ 51 2971
+ 51 2972
+ 2975 2976
= 2977 348
imp 2974 2978
imp 2970 2979
all 2980
all 2981
+ 2787 54
+ 2983 125
= 2984 8
+ 51 2983
+ 2986 2792
= 2987 348
imp 2985 2988
imp 2970 2989
all 2990
all 2991
all 2992
+ 2858 2792
= 2994 348
imp 939 2995
imp 2970 2996
all 2997
all 2998
all 2999
all 3000
spec 2877 1 2878
spec 3001 2940 3002
spec 2993 2942 3003
spec 2982 1 3004
spec 2969 2733 3005
spec 2957 0 3006
spec 3 1 1453
mp 2947 3007 3008
+ 51 54
+ 58 1
+ 3010 3011
= 3012 2832
imp 2745 3013
imp 2830 3014
= 2744 8
= 3012 2767
imp 3016 3017
imp 2830 3018
all 3019
= 3012 348
imp 3016 3021
imp 2842 3022
all 3023
all 3024
+ 54 125
= 3026 8
+ 3010 2850
= 3028 348
imp 3027 3029
imp 2842 3030
all 3031
all 3032
all 3033
spec 2866 54 2879
spec 3034 1 3035
spec 3025 54 3036
spec 3020 54 3037
spec 3015 8 3038
mp 2830 3039 2885
mp 2745 3040 2827
mp 2946 3009 3041
= 8 2943
= 54 2941
+ 2737 2948
= 54 3045
+ 3045 0
= 2938 3047
imp 613 3048
imp 3046 3049
= 54 8
= 125 0
= 3026 11
imp 3052 3053
imp 3051 3054
all 3055
= 2938 11
imp 613 3057
imp 3051 3058
all 3059
all 3060
spec 925 54 1453
spec 3061 8 3062
spec 3056 2941 3063
spec 3050 2943 3064
= 54 2940
= 54 0
+ 2737 0
= 54 3068
imp 3067 3069
spec 934 0 1453
spec 933 54 3071
spec 3070 2940 3072
= 54 54
= 54 930
imp 3067 3075
+ 2758 0
= 8 3077
imp 117 3078
all 3079
spec 934 8 1453
spec 3080 54 3081
spec 3076 54 3082
refl 54
law 3084
mp 3074 3083 3085
mp 3066 3073 3086
mp 3044 3065 3087
+ 2737 2949
= 0 3089
= 3089 0
+ 1 8
spec 6 8 1453
+ 1 2942
+ 1 2949
= 3095 5
= 2949 0
+ 8 1
add0 8
law 3099
= 2949 2
spec 59 8 1453
refl 2942
law 3103
subst 3101 2732 8 3102 3104
subst 3097 3098 8 3100 3105
refl 3094
law 3107
subst 3096 2942 8 3106 3108
+ 0 2949
= 3089 3110
spec 52 0 1453
refl 2943
law 3113
subst 3111 51 1 3112 3114
subst 3091 3094 3092 3109 3115
subst 3091 3092 8 3093 3116
subst 3090 2943 8 3117 3114
mp 3043 3088 3118
subst 2939 2944 2740 3042 3119
spec 927 8 1453
subst 2893 2937 2740 3120 3121
mp 2889 2936 3122
subst 2736 2741 2734 2888 3123
refl 2723
law 3125
subst 2735 2723 2734 3124 3126
+ 51 2738
+ 2734 3128
+ 2733 2738
= 3130 2733
+ 2748 2746
= 3132 2748
+ 51 2746
+ 2754 3134
= 3135 2754
imp 3133 3136
imp 2745 3137
+ 2761 2759
= 3139 8
+ 58 2761
+ 51 2759
+ 3141 3142
= 3143 2767
imp 3140 3144
imp 2745 3145
all 3146
+ 2776 2774
= 3148 8
+ 58 2776
+ 51 2774
+ 3150 3151
= 3152 348
imp 3149 3153
imp 2772 3154
all 3155
all 3156
* 54 436
+ 3158 54
+ 3159 125
= 3160 8
+ 58 3159
+ 3162 2792
= 3163 348
imp 3161 3164
imp 2772 3165
all 3166
all 3167
all 3168
spec 2808 2733 2821
spec 3169 2738 3170
spec 3157 54 3171
spec 3147 2733 3172
spec 3138 0 3173
mp 2745 3174 2827
+ 2832 2831
= 3176 2832
imp 2745 3177
imp 2745 3178
= 3176 2767
imp 3016 3180
imp 2745 3181
all 3182
= 3176 348
imp 3016 3184
imp 2772 3185
all 3186
all 3187
+ 2832 2792
= 3189 348
imp 3027 3190
imp 2772 3191
all 3192
all 3193
all 3194
spec 2808 54 2821
spec 3195 1 3196
spec 3188 54 3197
spec 3183 54 3198
spec 3179 8 3199
mp 2745 3200 2827
mp 2745 3201 2827
mp 3131 3175 3202
= 1 3128
= 12 2734
+ 2732 2748
= 2675 3206
= 1 0
+ 3206 0
= 2730 3209
imp 3208 3210
imp 3207 3211
= 2692 8
+ 2692 1
= 3214 11
imp 3208 3215
imp 3213 3216
all 3217
= 2710 8
+ 2710 20
= 3220 11
imp 613 3221
imp 3219 3222
all 3223
all 3224
spec 925 12 1453
spec 3225 1 3226
spec 3218 2734 3227
spec 3212 3128 3228
= 2675 0
+ 54 11
+ 54 21
= 3232 0
+ 58 2942
+ 2941 3234
+ 58 2949
+ 2952 3236
= 3237 2754
imp 2951 3238
imp 2830 3239
+ 58 2959
+ 2962 3241
= 3242 2767
imp 2961 3243
imp 2830 3244
all 3245
+ 58 2972
+ 2975 3247
= 3248 348
imp 2974 3249
imp 2842 3250
all 3251
all 3252
+ 2986 2850
= 3254 348
imp 2985 3255
imp 2842 3256
all 3257
all 3258
all 3259
spec 2866 2940 2879
spec 3260 2942 3261
spec 3253 54 3262
spec 3246 2733 3263
spec 3240 0 3264
mp 2830 3265 2885
mp 2946 3266 3041
= 11 3234
= 21 0
= 3232 3047
imp 3269 3270
imp 3046 3271
= 919 0
+ 54 919
= 3274 11
imp 3273 3275
imp 3051 3276
all 3277
spec 3061 11 3062
spec 3278 2941 3279
spec 3272 3234 3280
mp 3044 3281 3087
+ 2943 2739
+ 2942 2738
= 3284 2942
+ 2949 2746
= 3286 2949
+ 2953 2751
= 3288 3236
imp 3287 3289
imp 2830 3290
+ 2959 2759
= 3292 8
+ 2963 2764
= 3294 2767
imp 3293 3295
imp 2830 3296
all 3297
+ 2972 2774
= 3299 8
+ 2976 2779
= 3301 348
imp 3300 3302
imp 2842 3303
all 3304
all 3305
+ 3158 1
+ 3307 125
= 3308 8
+ 51 3307
+ 3310 2850
= 3311 348
imp 3309 3312
imp 2842 3313
all 3314
all 3315
all 3316
spec 2866 2942 2879
spec 3317 2738 3318
spec 3306 54 3319
spec 3298 2942 3320
spec 3291 0 3321
mp 2830 3322 2885
+ 3011 2831
= 3324 3011
imp 2947 3325
imp 2745 3326
= 2915 8
= 3324 2767
imp 3328 3329
imp 2745 3330
all 3331
= 3324 348
imp 3328 3333
imp 2772 3334
all 3335
all 3336
+ 3011 2792
= 3338 348
imp 2849 3339
imp 2772 3340
all 3341
all 3342
all 3343
spec 2808 1 2821
spec 3344 1 3345
spec 3337 54 3346
spec 3332 1 3347
spec 3327 8 3348
mp 2745 3349 2827
mp 2947 3350 3008
mp 3285 3323 3351
= 20 3089
+ 3089 0
= 21 3354
imp 117 3355
imp 3353 3356
= 140 8
= 146 11
imp 613 3359
imp 3358 3360
all 3361
all 3362
spec 925 8 1453
spec 3363 0 3364
spec 923 2943 3365
spec 3357 2739 3366
mp 3043 3367 3118
mp 2890 3368 2935
subst 3269 3283 3234 3352 3369
mp 3268 3282 3370
subst 3233 3235 2734 3267 3371
spec 927 11 1453
subst 3230 3231 2734 3372 3373
mp 3205 3229 3374
= 1 2738
= 1 3068
imp 3208 3377
spec 933 1 3071
spec 3378 2738 3379
= 1 1
= 1 930
imp 3208 3382
spec 3080 1 3081
spec 3383 1 3384
refl 1
law 3386
mp 3381 3385 3387
mp 3376 3380 3388
mp 3204 3375 3389
subst 2731 3129 2734 3203 3390
subst 2731 2734 2723 3127 3391
mp 2728 2729 3392
intro 3393
mp 2691 2726 3394
= 2699 148
imp 3396 92
all 3397
imp 3398 92
imp 2643 3399
imp 690 3400
= 126 140
imp 3402 92
all 3403
imp 3404 92
+ 919 0
+ 140 8
= 3406 3407
imp 3408 92
all 3409
imp 3410 92
imp 121 3411
imp 3405 3412
all 3413
spec 157 0 1453
spec 156 8 3415
spec 3414 9 3416
spec 3401 0 3417
mp 217 3418 1453
mp 199 3419 1453
mp 2687 3395 3420
mp 2680 2681 3421
intro 3422
intro 3423
gen 3424
gen 3425
spec 2674 125 3426
spec 2672 140 3427
mp 1194 3428 1453
mp 2661 3429 1453
intro 3430
s 437
+ 3432 0
= 3433 1242
imp 3434 92
all 3435
imp 3436 92
= 2666 728
imp 3438 92
all 3439
imp 3440 92
imp 3437 3441
s 1242
+ 3443 0
= 3444 72
imp 3445 92
all 3446
imp 3447 92
s 728
+ 3449 0
= 3450 20
imp 3451 92
all 3452
imp 3453 92
imp 3448 3454
all 3455
spec 966 125 1453
spec 3456 140 3457
spec 3442 0 3458
mp 2657 3459 1453
mp 2661 3431 3460
intro 3461
= 470 20
= 592 140
imp 3464 92
all 3465
imp 3466 92
s 1064
+ 3468 0
= 3469 8
imp 3470 92
all 3471
imp 3472 92
imp 3467 3473
imp 3463 3474
imp 313 3475
= 0 8
= 1064 125
= 571 20
imp 3479 92
all 3480
imp 3481 92
* 728 125
s 3483
+ 3484 0
= 3485 8
imp 3486 92
all 3487
imp 3488 92
imp 3482 3489
imp 3478 3490
imp 3477 3491
all 3492
= 20 140
= 2666 20
imp 3495 92
all 3496
imp 3497 92
imp 3498 2643
imp 3494 3499
imp 3477 3500
all 3501
all 3502
= 20 125
imp 3482 2643
imp 3504 3505
imp 3477 3506
all 3507
all 3508
all 3509
imp 2648 92
spec 568 0 1453
spec 567 20 3512
+ 8 140
+ 3514 20
+ 3515 125
s 3516
+ 3517 0
= 3518 3516
imp 3519 92
all 3520
imp 3521 92
+ 0 125
+ 3523 8
+ 3524 20
spec 194 3525 1453
+ 20 125
+ 3527 570
+ 3528 8
+ 3529 0
= 3530 3516
imp 3531 92
all 3532
imp 3533 92
= 3518 3529
imp 3535 92
all 3536
imp 3537 92
+ 20 436
+ 3539 125
+ 3540 140
s 3541
+ 3542 0
+ 125 140
+ 3544 572
+ 3545 20
= 3543 3546
imp 3547 92
all 3548
imp 3549 92
+ 3546 0
= 3551 8
imp 3552 92
all 3553
imp 3554 92
= 3543 8
imp 3556 92
all 3557
imp 3558 92
imp 3555 3559
imp 3550 3560
+ 125 728
+ 3562 140
+ 3563 436
s 3564
+ 3565 0
= 3566 20
imp 3567 92
all 3568
imp 3569 92
= 3566 8
imp 3571 92
all 3572
imp 3573 92
imp 121 3574
imp 3570 3575
all 3576
+ 8 20
+ 3578 275
+ 3579 0
s 3525
spec 138 3581 1453
spec 3577 3580 3582
spec 3561 3525 3583
+ 3581 1
= 3585 3580
spec 3536 1 1453
+ 3517 1
= 3588 0
+ 2747 2761
+ 2732 3590
+ 58 3591
= 0 3529
= 3529 0
+ 51 3591
+ 929 2759
+ 2737 3596
+ 58 3597
+ 3595 3598
+ 3591 3597
= 3600 3591
+ 2760 2776
+ 2747 3602
+ 2758 2774
+ 929 3604
+ 3603 3605
= 3606 3603
+ 51 3603
+ 58 3605
+ 3608 3609
+ 58 3603
= 3610 3611
imp 3607 3612
imp 2830 3613
+ 2775 3159
+ 2760 3615
+ 2773 2788
+ 2758 3617
+ 3616 3618
= 3619 8
+ 51 3616
+ 58 3618
+ 3621 3622
= 3623 2767
imp 3620 3624
imp 2830 3625
all 3626
* 54 728
+ 3628 54
+ 3158 3629
+ 2775 3630
* 1 728
+ 3632 1
+ 2787 3633
+ 2773 3634
+ 3631 3635
= 3636 8
+ 51 3631
+ 58 3635
+ 3638 3639
= 3640 348
imp 3637 3641
imp 2842 3642
all 3643
all 3644
* 54 1037
+ 3646 54
+ 3628 3647
+ 3158 3648
+ 3649 125
= 3650 8
+ 51 3649
+ 3652 2850
= 3653 348
imp 3651 3654
imp 2842 3655
all 3656
all 3657
all 3658
spec 2866 3591 2879
spec 3659 3597 3660
spec 3645 54 3661
spec 3627 3591 3662
spec 3614 0 3663
mp 2830 3664 2885
+ 3590 3596
= 3666 3590
+ 3602 3604
= 3668 3602
+ 58 3602
+ 51 3604
+ 3670 3671
= 3672 3670
imp 3669 3673
imp 2745 3674
+ 3615 3617
= 3676 8
+ 58 3615
+ 51 3617
+ 3678 3679
= 3680 2767
imp 3677 3681
imp 2745 3682
all 3683
+ 3630 3634
= 3685 8
+ 58 3630
+ 51 3634
+ 3687 3688
= 3689 348
imp 3686 3690
imp 2772 3691
all 3692
all 3693
+ 3648 125
= 3695 8
+ 58 3648
+ 3697 2792
= 3698 348
imp 3696 3699
imp 2772 3700
all 3701
all 3702
all 3703
spec 2808 3590 2821
spec 3704 3596 3705
spec 3694 54 3706
spec 3684 3590 3707
spec 3675 8 3708
mp 2745 3709 2827
= 3139 2761
= 3148 2776
= 3152 3150
imp 3712 3713
imp 2745 3714
+ 3159 2788
= 3716 8
+ 51 2788
+ 3162 3718
= 3719 2767
imp 3717 3720
imp 2745 3721
all 3722
+ 3629 3633
= 3724 8
+ 58 3629
+ 51 3633
+ 3726 3727
= 3728 348
imp 3725 3729
imp 2772 3730
all 3731
all 3732
+ 3647 125
= 3734 8
+ 58 3647
+ 3736 2792
= 3737 348
imp 3735 3738
imp 2772 3739
all 3740
all 3741
all 3742
spec 2808 2761 2821
spec 3743 2759 3744
spec 3733 54 3745
spec 3723 2761 3746
spec 3715 20 3747
mp 2745 3748 2827
spec 3179 125 3199
mp 2745 3750 2827
mp 2745 3751 2827
mp 3711 3749 3752
mp 3667 3710 3753
mp 3601 3665 3754
= 0 3598
= 3579 3595
+ 2737 3603
= 3528 3758
+ 3758 0
= 3529 3760
imp 117 3761
imp 3759 3762
= 3545 8
= 3546 11
imp 613 3765
imp 3764 3766
all 3767
+ 140 436
+ 3769 3449
= 3770 8
+ 3770 20
= 3772 11
imp 613 3773
imp 3771 3774
all 3775
all 3776
spec 925 3579 1453
spec 3777 0 3778
spec 3768 3595 3779
spec 3763 3598 3780
= 3528 0
+ 2747 2759
+ 2732 3783
+ 51 3784
+ 929 2761
+ 2737 3786
+ 51 3787
+ 3785 3788
+ 3784 3787
= 3790 3591
+ 2760 2774
+ 2747 3792
+ 2758 2776
+ 929 3794
+ 3793 3795
= 3796 3603
+ 51 3793
+ 51 3795
+ 3798 3799
= 3800 3608
imp 3797 3801
imp 2947 3802
+ 2775 2788
+ 2760 3804
+ 2773 3159
+ 2758 3806
+ 3805 3807
= 3808 8
+ 51 3805
+ 51 3807
+ 3810 3811
= 3812 2965
imp 3809 3813
imp 2947 3814
all 3815
+ 3158 3633
+ 2775 3817
+ 2787 3629
+ 2773 3819
+ 3818 3820
= 3821 8
+ 51 3818
+ 51 3820
+ 3823 3824
= 3825 348
imp 3822 3826
imp 2970 3827
all 3828
all 3829
* 1 1037
+ 3831 1
+ 3628 3832
+ 3158 3833
+ 3834 125
= 3835 8
+ 51 3834
+ 3837 2792
= 3838 348
imp 3836 3839
imp 2970 3840
all 3841
all 3842
all 3843
spec 3001 3784 3002
spec 3844 3787 3845
spec 3830 1 3846
spec 3816 3591 3847
spec 3803 0 3848
mp 2947 3849 3008
+ 3783 3786
= 3851 3590
+ 3792 3794
= 3853 3602
+ 58 3792
+ 51 3794
+ 3855 3856
= 3857 3670
imp 3854 3858
imp 2745 3859
+ 3804 3806
= 3861 8
+ 58 3804
+ 51 3806
+ 3863 3864
= 3865 2767
imp 3862 3866
imp 2745 3867
all 3868
+ 3817 3819
= 3870 8
+ 58 3817
+ 51 3819
+ 3872 3873
= 3874 348
imp 3871 3875
imp 2772 3876
all 3877
all 3878
+ 3833 125
= 3880 8
+ 58 3833
+ 3882 2792
= 3883 348
imp 3881 3884
imp 2772 3885
all 3886
all 3887
all 3888
spec 2808 3783 2821
spec 3889 3786 3890
spec 3879 54 3891
spec 3869 3590 3892
spec 3860 8 3893
mp 2745 3894 2827
= 2762 2761
= 2777 2776
= 2781 3150
imp 3897 3898
imp 2745 3899
+ 2788 3159
= 3901 8
+ 51 3159
+ 2791 3903
= 3904 2767
imp 3902 3905
imp 2745 3906
all 3907
+ 3633 3629
= 3909 8
+ 58 3633
+ 51 3629
+ 3911 3912
= 3913 348
imp 3910 3914
imp 2772 3915
all 3916
all 3917
+ 3832 125
= 3919 8
+ 58 3832
+ 3921 2792
= 3922 348
imp 3920 3923
imp 2772 3924
all 3925
all 3926
all 3927
spec 2808 2759 2821
spec 3928 2761 3929
spec 3918 54 3930
spec 3908 2761 3931
spec 3900 20 3932
mp 2745 3933 2827
spec 2836 125 2883
mp 2830 3935 2885
mp 2830 3936 2885
mp 3896 3934 3937
mp 3852 3895 3938
mp 3791 3850 3939
= 275 3788
= 3578 3785
+ 2737 3793
= 3527 3943
= 570 0
+ 3943 0
= 3528 3946
imp 3945 3947
imp 3944 3948
= 3544 8
= 572 0
= 3545 11
imp 3951 3952
imp 3950 3953
all 3954
= 3769 8
+ 3769 20
= 3957 11
imp 613 3958
imp 3956 3959
all 3960
all 3961
spec 925 3578 1453
spec 3962 275 3963
spec 3955 3785 3964
spec 3949 3788 3965
= 3527 0
+ 2732 3596
+ 51 3968
+ 2737 3783
+ 51 3970
+ 3969 3971
+ 3968 3970
= 3973 3784
+ 2747 3604
+ 929 3792
+ 3975 3976
= 3977 3793
+ 51 3975
+ 51 3976
+ 3979 3980
= 3981 3798
imp 3978 3982
imp 2947 3983
+ 2760 3617
+ 2758 3804
+ 3985 3986
= 3987 8
+ 51 3985
+ 51 3986
+ 3989 3990
= 3991 2965
imp 3988 3992
imp 2947 3993
all 3994
+ 2775 3634
+ 2773 3817
+ 3996 3997
= 3998 8
+ 51 3996
+ 51 3997
+ 4000 4001
= 4002 348
imp 3999 4003
imp 2970 4004
all 4005
all 4006
+ 3632 3832
+ 3158 4008
+ 4009 125
= 4010 8
+ 51 4009
+ 4012 2792
= 4013 348
imp 4011 4014
imp 2970 4015
all 4016
all 4017
all 4018
spec 3001 3968 3002
spec 4019 3970 4020
spec 4007 1 4021
spec 3995 3784 4022
spec 3984 0 4023
mp 2947 4024 3008
+ 3596 3783
= 4026 3783
+ 3604 3792
= 4028 3792
+ 58 3604
+ 51 3792
+ 4030 4031
= 4032 3855
imp 4029 4033
imp 2745 4034
+ 3617 3804
= 4036 8
+ 58 3617
+ 51 3804
+ 4038 4039
= 4040 2767
imp 4037 4041
imp 2745 4042
all 4043
+ 3634 3817
= 4045 8
+ 58 3634
+ 51 3817
+ 4047 4048
= 4049 348
imp 4046 4050
imp 2772 4051
all 4052
all 4053
+ 4008 125
= 4055 8
+ 58 4008
+ 4057 2792
= 4058 348
imp 4056 4059
imp 2772 4060
all 4061
all 4062
all 4063
spec 2808 3596 2821
spec 4064 3783 4065
spec 4054 54 4066
spec 4044 3783 4067
spec 4035 8 4068
mp 2745 4069 2827
+ 2759 2759
= 4071 2759
+ 2774 2774
= 4073 2774
+ 3151 2779
= 4075 2779
imp 4074 4076
imp 2830 4077
+ 2788 2788
= 4079 8
+ 3718 2791
= 4081 2767
imp 4080 4082
imp 2830 4083
all 4084
+ 3633 3633
= 4086 8
+ 3727 3911
= 4088 348
imp 4087 4089
imp 2842 4090
all 4091
all 4092
+ 51 3832
+ 4094 2850
= 4095 348
imp 3920 4096
imp 2842 4097
all 4098
all 4099
all 4100
spec 2866 2759 2879
spec 4101 2759 4102
spec 4093 54 4103
spec 4085 2759 4104
spec 4078 20 4105
mp 2830 4106 2885
+ 2831 2831
= 4108 2831
imp 2947 4109
imp 2947 4110
= 4108 2965
imp 3328 4112
imp 2947 4113
all 4114
= 4108 348
imp 3328 4116
imp 2970 4117
all 4118
all 4119
+ 2831 2792
= 4121 348
imp 2849 4122
imp 2970 4123
all 4124
all 4125
all 4126
spec 3001 1 3002
spec 4127 1 4128
spec 4120 1 4129
spec 4115 1 4130
spec 4111 125 4131
mp 2947 4132 3008
mp 2947 4133 3008
mp 4072 4107 4134
mp 4027 4070 4135
mp 3974 4025 4136
= 20 3971
= 8 3969
+ 2737 3975
= 20 4140
+ 4140 0
= 3527 4142
imp 3052 4143
imp 4141 4144
= 140 0
= 3544 11
imp 4146 4147
imp 612 4148
all 4149
spec 3363 20 3364
spec 4150 3969 4151
spec 4145 3971 4152
= 0 4140
= 4140 0
+ 1 3968
+ 1 3975
= 4157 5
= 3975 0
+ 8 3596
+ 20 3604
= 4161 28
= 3604 0
+ 1 2759
+ 1 2774
= 4165 5
= 2774 0
= 2774 2
spec 52 125 1453
refl 2759
law 4170
subst 4168 2758 1 4169 4171
subst 4167 2915 1 2917 4172
refl 4164
law 4174
subst 4166 2759 1 4173 4175
+ 0 2774
= 3604 4177
spec 52 20 1453
refl 3596
law 4180
subst 4178 929 1 4179 4181
subst 4163 4164 2915 4176 4182
subst 4163 2915 1 2917 4183
refl 4160
law 4185
subst 4162 3596 1 4184 4186
+ 0 3604
= 3975 4188
refl 3968
law 4190
subst 4189 2732 8 3102 4191
subst 4159 4160 3098 4187 4192
subst 4159 3098 8 3100 4193
refl 4156
law 4195
subst 4158 3968 8 4194 4196
+ 0 3975
= 4140 4198
refl 3969
law 4200
subst 4199 51 1 3112 4201
subst 4155 4156 3092 4197 4202
subst 4155 3092 8 3093 4203
subst 4154 3969 8 4204 4201
mp 4139 4153 4205
+ 2737 3976
= 0 4207
= 4207 0
+ 1 20
spec 6 20 1453
+ 1 3970
+ 1 3976
= 4213 5
= 3976 0
+ 1 3783
+ 1 3792
= 4217 5
= 3792 0
+ 20 1
add0 20
law 4221
+ 20 2759
+ 125 2774
= 4224 126
refl 4223
law 4226
subst 4225 2759 1 4173 4227
= 3792 4177
spec 59 20 1453
refl 3783
law 4231
subst 4229 2747 20 4230 4232
subst 4219 4223 4220 4228 4233
subst 4219 4220 20 4222 4234
refl 4216
law 4236
subst 4218 3783 20 4235 4237
+ 0 3792
= 3976 4239
refl 3970
law 4241
subst 4240 2737 1 2919 4242
subst 4215 4216 4210 4238 4243
subst 4215 4210 20 4211 4244
refl 4212
law 4246
subst 4214 3970 20 4245 4247
+ 0 3976
= 4207 4249
refl 3971
law 4251
subst 4250 51 1 3112 4252
subst 4209 4212 4210 4248 4253
subst 4209 4210 20 4211 4254
subst 4208 3971 20 4255 4252
mp 4138 4206 4256
subst 3967 3972 3785 4137 4257
mp 3942 3966 4258
+ 54 140
= 4260 0
+ 929 2958
+ 2737 4262
+ 51 4263
+ 929 2959
+ 2737 4265
+ 51 4266
+ 4264 4267
+ 4263 4266
= 4269 3787
+ 2758 2971
+ 929 4271
+ 2758 2972
+ 929 4273
+ 4272 4274
= 4275 3795
+ 51 4272
+ 51 4274
+ 4277 4278
= 4279 3799
imp 4276 4280
imp 2947 4281
+ 2773 2983
+ 2758 4283
+ 2773 3307
+ 2758 4285
+ 4284 4286
= 4287 8
+ 51 4284
+ 51 4286
+ 4289 4290
= 4291 2965
imp 4288 4292
imp 2947 4293
all 4294
+ 3632 54
+ 2787 4296
+ 2773 4297
+ 3628 1
+ 2787 4299
+ 2773 4300
+ 4298 4301
= 4302 8
+ 51 4298
+ 51 4301
+ 4304 4305
= 4306 348
imp 4303 4307
imp 2970 4308
all 4309
all 4310
+ 3831 54
+ 3632 4312
+ 2787 4313
+ 4314 125
= 4315 8
+ 51 4314
+ 4317 2792
= 4318 348
imp 4316 4319
imp 2970 4320
all 4321
all 4322
all 4323
spec 3001 4263 3002
spec 4324 4266 4325
spec 4311 1 4326
spec 4295 3787 4327
spec 4282 0 4328
mp 2947 4329 3008
+ 4262 4265
= 4331 3786
+ 4271 4273
= 4333 3794
+ 51 4271
+ 51 4273
+ 4335 4336
= 4337 3856
imp 4334 4338
imp 2947 4339
+ 4283 4285
= 4341 8
+ 51 4283
+ 51 4285
+ 4343 4344
= 4345 2965
imp 4342 4346
imp 2947 4347
all 4348
+ 4297 4300
= 4350 8
+ 51 4297
+ 51 4300
+ 4352 4353
= 4354 348
imp 4351 4355
imp 2970 4356
all 4357
all 4358
+ 4313 125
= 4360 8
+ 51 4313
+ 4362 2792
= 4363 348
imp 4361 4364
imp 2970 4365
all 4366
all 4367
all 4368
spec 3001 4262 3002
spec 4369 4265 4370
spec 4359 1 4371
spec 4349 3786 4372
spec 4340 8 4373
mp 2947 4374 3008
= 2960 2761
= 2973 2776
= 2977 2780
imp 4377 4378
imp 2947 4379
+ 2983 3307
= 4381 8
+ 2986 3310
= 4383 2965
imp 4382 4384
imp 2947 4385
all 4386
+ 4296 4299
= 4388 8
+ 51 4296
+ 51 4299
+ 4390 4391
= 4392 348
imp 4389 4393
imp 2970 4394
all 4395
all 4396
+ 4312 125
= 4398 8
+ 51 4312
+ 4400 2792
= 4401 348
imp 4399 4402
imp 2970 4403
all 4404
all 4405
all 4406
spec 3001 2958 3002
spec 4407 2959 4408
spec 4397 1 4409
spec 4387 2761 4410
spec 4380 20 4411
mp 2947 4412 3008
spec 3015 125 3038
mp 2830 4414 2885
mp 2745 4415 2827
mp 4376 4413 4416
mp 4332 4375 4417
mp 4270 4330 4418
= 125 4267
= 54 4264
+ 2737 4272
= 54 4422
+ 4422 0
= 4260 4424
imp 4146 4425
imp 4423 4426
= 436 0
= 2809 11
imp 4428 4429
imp 3051 4430
all 4431
spec 3061 125 3062
spec 4432 4264 4433
spec 4427 4267 4434
= 54 4263
spec 3070 4263 3072
= 54 4262
spec 3076 4262 3082
= 54 2958
= 54 3077
imp 3067 4441
+ 2773 0
= 8 4443
imp 117 4444
all 4445
spec 934 20 1453
spec 4446 54 4447
spec 4442 2958 4448
= 54 4443
imp 3067 4450
+ 2787 0
= 8 4452
imp 117 4453
all 4454
spec 934 125 1453
spec 4455 54 4456
spec 4451 54 4457
mp 3074 4458 3085
mp 4440 4449 4459
mp 4438 4439 4460
mp 4436 4437 4461
mp 4421 4435 4462
+ 2737 4274
= 0 4464
= 4464 0
spec 6 125 1453
+ 1 4266
+ 1 4274
= 4469 5
= 4274 0
+ 1 4265
+ 1 4273
= 4473 5
= 4273 0
+ 1 2959
+ 1 2972
= 4477 5
= 2972 0
+ 125 1
add0 125
law 4481
= 2972 2
spec 59 125 1453
refl 2959
law 4485
subst 4483 2760 125 4484 4486
subst 4479 4480 125 4482 4487
refl 4476
law 4489
subst 4478 2959 125 4488 4490
+ 0 2972
= 4273 4492
refl 4265
law 4494
subst 4493 929 1 4179 4495
subst 4475 4476 2848 4491 4496
subst 4475 2848 125 4467 4497
refl 4472
law 4499
subst 4474 4265 125 4498 4500
+ 0 4273
= 4274 4502
refl 4266
law 4504
subst 4503 2737 1 2919 4505
subst 4471 4472 2848 4501 4506
subst 4471 2848 125 4467 4507
refl 4468
law 4509
subst 4470 4266 125 4508 4510
+ 0 4274
= 4464 4512
refl 4267
law 4514
subst 4513 51 1 3112 4515
subst 4466 4468 2848 4511 4516
subst 4466 2848 125 4467 4517
subst 4465 4267 125 4518 4515
mp 4420 4463 4519
subst 4261 4268 3788 4419 4520
spec 927 125 1453
subst 3945 3026 3788 4521 4522
mp 3941 4259 4523
subst 3782 3789 3595 3940 4524
mp 3757 3781 4525
+ 2732 3605
= 0 4527
= 4527 0
+ 0 3597
+ 8 3605
= 4531 11
= 3605 0
+ 1 3596
+ 1 3604
= 4535 5
refl 4534
law 4537
subst 4536 3596 1 4184 4538
= 3605 4188
refl 3597
law 4541
subst 4540 2737 1 2919 4542
subst 4533 4534 2915 4539 4543
subst 4533 2915 1 2917 4544
refl 4530
law 4546
subst 4532 3597 1 4545 4547
+ 0 3605
= 4527 4549
refl 3598
law 4551
subst 4550 58 0 2929 4552
subst 4529 4530 2 4548 4553
subst 4529 2 0 2910 4554
subst 4528 3598 0 4555 4552
mp 3756 4526 4556
subst 3594 3599 3592 3755 4557
refl 3580
law 4559
subst 3593 3580 3592 4558 4560
+ 51 3597
+ 3592 4562
+ 51 3605
+ 3611 4564
= 4565 3611
imp 3607 4566
imp 2745 4567
+ 58 3616
+ 51 3618
+ 4569 4570
= 4571 2767
imp 3620 4572
imp 2745 4573
all 4574
+ 58 3631
+ 51 3635
+ 4576 4577
= 4578 348
imp 3637 4579
imp 2772 4580
all 4581
all 4582
+ 58 3649
+ 4584 2792
= 4585 348
imp 3651 4586
imp 2772 4587
all 4588
all 4589
all 4590
spec 2808 3591 2821
spec 4591 3597 4592
spec 4583 54 4593
spec 4575 3591 4594
spec 4568 0 4595
mp 2745 4596 2827
mp 3601 4597 3754
= 1 4562
= 3581 3592
+ 2732 3603
= 3517 4601
+ 4601 0
= 3588 4603
imp 3208 4604
imp 4602 4605
= 3542 8
+ 3542 1
= 4608 11
imp 3208 4609
imp 4607 4610
all 4611
= 3565 8
+ 3565 20
= 4614 11
imp 613 4615
imp 4613 4616
all 4617
all 4618
spec 925 3581 1453
spec 4619 1 4620
spec 4612 3592 4621
spec 4606 4562 4622
= 3517 0
+ 54 3525
+ 54 3516
= 4626 0
+ 2747 2959
+ 2732 4628
+ 58 4629
+ 4264 4630
+ 4263 4629
= 4632 3591
+ 2760 2972
+ 2747 4634
+ 4272 4635
= 4636 3603
+ 58 4635
+ 4277 4638
= 4639 3611
imp 4637 4640
imp 2830 4641
+ 2775 3307
+ 2760 4643
+ 4284 4644
= 4645 8
+ 58 4644
+ 4289 4647
= 4648 2767
imp 4646 4649
imp 2830 4650
all 4651
+ 3158 4299
+ 2775 4653
+ 4298 4654
= 4655 8
+ 58 4654
+ 4304 4657
= 4658 348
imp 4656 4659
imp 2842 4660
all 4661
all 4662
+ 4317 2850
= 4664 348
imp 4316 4665
imp 2842 4666
all 4667
all 4668
all 4669
spec 2866 4263 2879
spec 4670 4629 4671
spec 4663 54 4672
spec 4652 3591 4673
spec 4642 0 4674
mp 2830 4675 2885
+ 4262 4628
= 4677 3590
+ 4271 4634
= 4679 3602
+ 58 4634
+ 4335 4681
= 4682 3670
imp 4680 4683
imp 2830 4684
+ 4283 4643
= 4686 8
+ 58 4643
+ 4343 4688
= 4689 2767
imp 4687 4690
imp 2830 4691
all 4692
+ 4297 4653
= 4694 8
+ 58 4653
+ 4352 4696
= 4697 348
imp 4695 4698
imp 2842 4699
all 4700
all 4701
+ 4362 2850
= 4703 348
imp 4361 4704
imp 2842 4705
all 4706
all 4707
all 4708
spec 2866 4262 2879
spec 4709 4628 4710
spec 4702 54 4711
spec 4693 3590 4712
spec 4685 8 4713
mp 2830 4714 2885
= 3248 3150
imp 4377 4716
imp 2830 4717
+ 58 3307
+ 2986 4719
= 4720 2767
imp 4382 4721
imp 2830 4722
all 4723
+ 58 4299
+ 4390 4725
= 4726 348
imp 4389 4727
imp 2842 4728
all 4729
all 4730
+ 4400 2850
= 4732 348
imp 4399 4733
imp 2842 4734
all 4735
all 4736
all 4737
spec 2866 2958 2879
spec 4738 2959 4739
spec 4731 54 4740
spec 4724 2761 4741
spec 4718 20 4742
mp 2830 4743 2885
mp 4376 4744 4416
mp 4678 4715 4745
mp 4633 4676 4746
= 3525 4630
= 3516 0
= 4626 4424
imp 4749 4750
imp 4423 4751
= 3541 0
+ 54 3541
= 4754 11
imp 4753 4755
imp 3051 4756
all 4757
spec 3061 3525 3062
spec 4758 4264 4759
spec 4752 4630 4760
mp 4421 4761 4462
+ 2732 4265
+ 58 4763
+ 4764 3971
+ 4763 3970
= 4766 4629
+ 2747 4273
+ 4768 3976
= 4769 4635
+ 58 4768
+ 4771 3980
= 4772 4638
imp 4770 4773
imp 2745 4774
+ 2760 4285
+ 4776 3986
= 4777 8
+ 58 4776
+ 4779 3990
= 4780 2767
imp 4778 4781
imp 2745 4782
all 4783
+ 2775 4300
+ 4785 3997
= 4786 8
+ 58 4785
+ 4788 4001
= 4789 348
imp 4787 4790
imp 2772 4791
all 4792
all 4793
+ 3646 1
+ 3632 4795
+ 3158 4796
+ 4797 125
= 4798 8
+ 58 4797
+ 4800 2792
= 4801 348
imp 4799 4802
imp 2772 4803
all 4804
all 4805
all 4806
spec 2808 4763 2821
spec 4807 3970 4808
spec 4794 54 4809
spec 4784 4629 4810
spec 4775 0 4811
mp 2745 4812 2827
+ 4265 3783
= 4814 4628
+ 4273 3792
= 4816 4634
+ 58 4273
+ 4818 4031
= 4819 4681
imp 4817 4820
imp 2745 4821
+ 4285 3804
= 4823 8
+ 58 4285
+ 4825 4039
= 4826 2767
imp 4824 4827
imp 2745 4828
all 4829
+ 4300 3817
= 4831 8
+ 58 4300
+ 4833 4048
= 4834 348
imp 4832 4835
imp 2772 4836
all 4837
all 4838
+ 4796 125
= 4840 8
+ 58 4796
+ 4842 2792
= 4843 348
imp 4841 4844
imp 2772 4845
all 4846
all 4847
all 4848
spec 2808 4265 2821
spec 4849 3783 4850
spec 4839 54 4851
spec 4830 4628 4852
spec 4822 8 4853
mp 2745 4854 2827
= 3292 2959
= 3299 2972
= 3301 3247
imp 4857 4858
imp 2830 4859
+ 3307 2788
= 4861 8
+ 3310 2791
= 4863 2767
imp 4862 4864
imp 2830 4865
all 4866
+ 4299 3633
= 4868 8
+ 4391 3911
= 4870 348
imp 4869 4871
imp 2842 4872
all 4873
all 4874
+ 4795 125
= 4876 8
+ 51 4795
+ 4878 2850
= 4879 348
imp 4877 4880
imp 2842 4881
all 4882
all 4883
all 4884
spec 2866 2959 2879
spec 4885 2759 4886
spec 4875 54 4887
spec 4867 2959 4888
spec 4860 20 4889
mp 2830 4890 2885
spec 3327 125 3348
mp 2745 4892 2827
mp 2947 4893 3008
mp 4856 4891 4894
mp 4815 4855 4895
mp 4767 4813 4896
= 3524 4764
+ 2732 4768
= 3515 4899
+ 4899 0
= 3516 4901
imp 3052 4902
imp 4900 4903
= 3540 8
= 3541 11
imp 4146 4906
imp 4905 4907
all 4908
= 3563 8
+ 3563 20
= 4911 11
imp 613 4912
imp 4910 4913
all 4914
all 4915
spec 925 3524 1453
spec 4916 20 4917
spec 4909 4764 4918
spec 4904 3971 4919
= 3515 0
+ 58 4266
+ 4922 3969
+ 4266 3968
= 4924 4763
+ 4274 3975
= 4926 4768
+ 58 4274
+ 4928 3979
= 4929 4771
imp 4927 4930
imp 2745 4931
+ 4286 3985
= 4933 8
+ 58 4286
+ 4935 3989
= 4936 2767
imp 4934 4937
imp 2745 4938
all 4939
+ 4301 3996
= 4941 8
+ 58 4301
+ 4943 4000
= 4944 348
imp 4942 4945
imp 2772 4946
all 4947
all 4948
+ 2787 4796
+ 4950 125
= 4951 8
+ 58 4950
+ 4953 2792
= 4954 348
imp 4952 4955
imp 2772 4956
all 4957
all 4958
all 4959
spec 2808 4266 2821
spec 4960 3968 4961
spec 4949 54 4962
spec 4940 4763 4963
spec 4932 0 4964
mp 2745 4965 2827
+ 4265 3596
= 4967 4265
+ 4273 3604
= 4969 4273
+ 4336 4030
= 4971 4818
imp 4970 4972
imp 2830 4973
+ 4285 3617
= 4975 8
+ 4344 4038
= 4977 2767
imp 4976 4978
imp 2830 4979
all 4980
+ 4300 3634
= 4982 8
+ 4353 4047
= 4984 348
imp 4983 4985
imp 2842 4986
all 4987
all 4988
+ 51 4796
+ 4990 2850
= 4991 348
imp 4841 4992
imp 2842 4993
all 4994
all 4995
all 4996
spec 2866 4265 2879
spec 4997 3596 4998
spec 4989 54 4999
spec 4981 4265 5000
spec 4974 8 5001
mp 2830 5002 2885
+ 2976 3151
= 5004 2976
imp 4857 5005
imp 2947 5006
+ 3310 3718
= 5008 2965
imp 4862 5009
imp 2947 5010
all 5011
+ 4391 3727
= 5013 348
imp 4869 5014
imp 2970 5015
all 5016
all 5017
+ 4878 2792
= 5019 348
imp 4877 5020
imp 2970 5021
all 5022
all 5023
all 5024
spec 3001 2959 3002
spec 5025 2759 5026
spec 5018 1 5027
spec 5012 2959 5028
spec 5007 20 5029
mp 2947 5030 3008
mp 4856 5031 4894
mp 4968 5003 5032
mp 4925 4966 5033
= 3523 4922
+ 2732 4274
= 3514 5036
+ 5036 0
= 3515 5038
imp 613 5039
imp 5037 5040
= 3539 8
= 3540 11
imp 3052 5043
imp 5042 5044
all 5045
= 3562 8
+ 3562 20
= 5048 11
imp 613 5049
imp 5047 5050
all 5051
all 5052
spec 925 3523 1453
spec 5053 8 5054
spec 5046 4922 5055
spec 5041 3969 5056
= 3514 0
+ 3598 4267
+ 3597 4266
= 5060 4266
+ 3605 4274
= 5062 4274
+ 3609 4278
= 5064 4928
imp 5063 5065
imp 2745 5066
+ 3618 4286
= 5068 8
+ 3622 4290
= 5070 2767
imp 5069 5071
imp 2745 5072
all 5073
+ 3635 4301
= 5075 8
+ 3639 4305
= 5077 348
imp 5076 5078
imp 2772 5079
all 5080
all 5081
+ 2787 4008
+ 5083 125
= 5084 8
+ 58 5083
+ 5086 2792
= 5087 348
imp 5085 5088
imp 2772 5089
all 5090
all 5091
all 5092
spec 2808 3597 2821
spec 5093 4266 5094
spec 5082 54 5095
spec 5074 4266 5096
spec 5067 0 5097
mp 2745 5098 2827
+ 3596 4265
= 5100 4265
+ 3604 4273
= 5102 4273
+ 3671 4336
= 5104 4336
imp 5103 5105
imp 2947 5106
+ 3617 4285
= 5108 8
+ 3679 4344
= 5110 2965
imp 5109 5111
imp 2947 5112
all 5113
+ 3634 4300
= 5115 8
+ 3688 4353
= 5117 348
imp 5116 5118
imp 2970 5119
all 5120
all 5121
+ 51 4008
+ 5123 2792
= 5124 348
imp 4056 5125
imp 2970 5126
all 5127
all 5128
all 5129
spec 3001 3596 3002
spec 5130 4265 5131
spec 5122 1 5132
spec 5114 4265 5133
spec 5107 8 5134
mp 2947 5135 3008
+ 2759 2959
= 5137 2959
+ 2774 2972
= 5139 2972
+ 3151 2976
= 5141 2976
imp 5140 5142
imp 2947 5143
+ 2788 3307
= 5145 8
+ 3718 3310
= 5147 2965
imp 5146 5148
imp 2947 5149
all 5150
+ 3633 4299
= 5152 8
+ 3727 4391
= 5154 348
imp 5153 5155
imp 2970 5156
all 5157
all 5158
+ 4094 2792
= 5160 348
imp 3920 5161
imp 2970 5162
all 5163
all 5164
all 5165
spec 3001 2759 3002
spec 5166 2959 5167
spec 5159 1 5168
spec 5151 2959 5169
spec 5144 20 5170
mp 2947 5171 3008
+ 2831 3011
= 5173 3011
imp 2947 5174
imp 2830 5175
= 5173 2767
imp 3328 5177
imp 2830 5178
all 5179
= 5173 348
imp 3328 5181
imp 2842 5182
all 5183
all 5184
spec 2857 1 2880
spec 5185 54 5186
spec 5180 1 5187
spec 5176 125 5188
mp 2830 5189 2885
mp 2947 5190 3008
mp 5138 5172 5191
mp 5101 5136 5192
mp 5061 5099 5193
= 8 4527
+ 4527 0
= 3514 5196
imp 4146 5197
imp 5195 5198
= 3539 11
imp 4428 5200
imp 40 5201
all 5202
spec 924 125 2903
spec 5203 3598 5204
spec 5199 4267 5205
mp 3756 5206 4556
mp 4420 5207 4519
subst 5058 5059 4922 5194 5208
mp 5035 5057 5209
mp 4139 5210 4205
subst 4921 4923 4764 5034 5211
mp 4898 4920 5212
mp 4138 5213 4256
subst 4749 4765 4630 4897 5214
mp 4748 4762 5215
subst 4627 4631 3592 4747 5216
spec 927 3525 1453
subst 4624 4625 3592 5217 5218
mp 4600 4623 5219
= 1 3597
spec 3378 3597 3379
= 1 3596
spec 3383 3596 3384
= 1 2759
= 1 3077
imp 3208 5226
spec 4446 1 4447
spec 5227 2759 5228
= 1 4443
imp 3208 5230
spec 4455 1 4456
spec 5231 1 5232
mp 3381 5233 3387
mp 5225 5229 5234
mp 5223 5224 5235
mp 5221 5222 5236
mp 4599 5220 5237
subst 3589 4563 3592 4598 5238
subst 3589 3592 3580 4561 5239
mp 3586 3587 5240
intro 5241
mp 3538 3584 5242
+ 3528 0
= 5244 3515
imp 5245 92
all 5246
imp 5247 92
+ 3545 0
= 5249 3540
imp 5250 92
all 5251
imp 5252 92
+ 3540 8
= 3551 5254
imp 5255 92
all 5256
imp 5257 92
imp 121 5258
imp 5253 5259
+ 3770 0
= 5261 3563
imp 5262 92
all 5263
imp 5264 92
+ 3772 0
+ 3563 8
= 5266 5267
imp 5268 92
all 5269
imp 5270 92
imp 121 5271
imp 5265 5272
all 5273
+ 436 728
s 1037
+ 5275 5276
+ 5277 0
= 5278 125
imp 5279 92
all 5280
imp 5281 92
+ 5277 20
+ 5283 0
= 5284 148
imp 5285 92
all 5286
imp 5287 92
imp 121 5288
imp 5282 5289
all 5290
all 5291
spec 157 3579 1453
spec 5292 3524 5293
spec 5274 0 5294
spec 5260 20 5295
+ 3527 0
= 5297 3514
imp 5298 92
all 5299
imp 5300 92
+ 3544 0
= 5302 3539
imp 5303 92
all 5304
imp 5305 92
+ 3539 8
= 5249 5307
imp 5308 92
all 5309
imp 5310 92
imp 2670 5311
imp 5306 5312
+ 3769 0
= 5314 3562
imp 5315 92
all 5316
imp 5317 92
+ 3957 0
+ 3562 8
= 5319 5320
imp 5321 92
all 5322
imp 5323 92
imp 121 5324
imp 5318 5325
all 5326
+ 5275 0
= 5328 125
imp 5329 92
all 5330
imp 5331 92
+ 5275 20
+ 5333 0
= 5334 148
imp 5335 92
all 5336
imp 5337 92
imp 121 5338
imp 5332 5339
all 5340
all 5341
spec 157 3578 1453
spec 5342 3523 5343
spec 5327 275 5344
spec 5313 8 5345
= 141 8
imp 5347 92
all 5348
imp 5349 92
= 5302 21
imp 5351 92
all 5352
imp 5353 92
imp 5350 5354
imp 130 5355
= 1190 125
imp 5357 92
all 5358
imp 5359 92
+ 436 20
+ 5361 0
= 5362 148
imp 5363 92
all 5364
imp 5365 92
imp 121 5366
imp 5360 5367
all 5368
all 5369
spec 157 8 1453
spec 5370 0 5371
spec 155 20 5372
spec 5356 125 5373
imp 613 134
spec 123 8 1453
spec 5375 0 5376
refl 0
law 5378
subst 3477 0 8 1453 5379
mp 117 5377 5380
mp 121 5374 5381
imp 3052 5350
spec 123 20 1453
spec 5383 125 5384
mp 3504 5385 1453
mp 3405 5382 5386
mp 5301 5346 5387
mp 3482 5388 1453
mp 5248 5296 5389
mp 2648 5390 1453
mp 3534 5243 5391
mp 3522 3526 5392
intro 5393
mp 3511 3513 5394
intro 5395
intro 5396
intro 5397
gen 5398
gen 5399
gen 5400
gen 5401
spec 3510 8 5402
spec 3503 319 5403
spec 3493 20 5404
spec 3476 472 5405
mp 1189 5406 1453
mp 406 5407 1453
mp 1282 5408 1453
mp 2657 3462 5409
intro 5410
mp 2639 2651 5411
intro 5412
mp 1195 1453 5413
imp 2661 92
imp 2671 2665
spec 917 125 1453
spec 5416 140 5417
imp 2648 2644
spec 2674 8 3426
spec 5419 20 5420
mp 130 5421 1453
mp 1282 5422 1453
intro 5423
imp 3473 3467
imp 3463 5425
imp 313 5426
imp 3489 3482
imp 3478 5428
imp 3477 5429
all 5430
imp 2643 3498
imp 3494 5432
imp 3477 5433
all 5434
all 5435
imp 2643 3482
imp 3504 5437
imp 3477 5438
all 5439
all 5440
all 5441
= 28 140
imp 5443 92
all 5444
imp 5445 92
imp 5446 92
imp 134 92
imp 5448 297
spec 568 8 1453
spec 5449 125 5450
+ 3527 8
+ 5452 140
s 5453
+ 5454 0
= 5455 5453
imp 5456 92
all 5457
imp 5458 92
+ 3578 0
+ 5460 125
spec 194 5461 1453
+ 3514 275
+ 5463 20
+ 5464 0
= 5465 5453
imp 5466 92
all 5467
imp 5468 92
= 5455 5464
imp 5470 92
all 5471
imp 5472 92
+ 3544 20
+ 5474 436
s 5475
+ 5476 0
+ 3539 570
+ 5478 125
= 5477 5479
imp 5480 92
all 5481
imp 5482 92
+ 5479 0
= 5484 8
imp 5485 92
all 5486
imp 5487 92
= 5477 8
imp 5489 92
all 5490
imp 5491 92
imp 5488 5492
imp 5483 5493
+ 3769 125
+ 5495 728
s 5496
+ 5497 0
= 5498 20
imp 5499 92
all 5500
imp 5501 92
= 5498 8
imp 5503 92
all 5504
imp 5505 92
imp 121 5506
imp 5502 5507
all 5508
+ 3523 181
+ 5510 8
s 5461
spec 138 5512 1453
spec 5509 5511 5513
spec 5494 5461 5514
+ 5512 1
= 5516 5511
spec 5471 1 1453
+ 5454 1
= 5519 0
= 0 5464
= 5464 0
+ 2737 3590
+ 58 5523
+ 5524 3969
+ 5523 3968
= 5526 3591
+ 929 3602
+ 5528 3975
= 5529 3603
+ 58 5528
+ 5531 3979
= 5532 3611
imp 5530 5533
imp 2745 5534
+ 2758 3615
+ 5536 3985
= 5537 8
+ 58 5536
+ 5539 3989
= 5540 2767
imp 5538 5541
imp 2745 5542
all 5543
+ 2773 3630
+ 5545 3996
= 5546 8
+ 58 5545
+ 5548 4000
= 5549 348
imp 5547 5550
imp 2772 5551
all 5552
all 5553
+ 2787 3648
+ 5555 125
= 5556 8
+ 58 5555
+ 5558 2792
= 5559 348
imp 5557 5560
imp 2772 5561
all 5562
all 5563
all 5564
spec 2808 5523 2821
spec 5565 3968 5566
spec 5554 54 5567
spec 5544 3591 5568
spec 5535 0 5569
mp 2745 5570 2827
+ 51 3602
+ 5572 4030
= 5573 3670
imp 3669 5574
imp 2830 5575
+ 51 3615
+ 5577 4038
= 5578 2767
imp 3677 5579
imp 2830 5580
all 5581
+ 51 3630
+ 5583 4047
= 5584 348
imp 3686 5585
imp 2842 5586
all 5587
all 5588
+ 51 3648
+ 5590 2850
= 5591 348
imp 3696 5592
imp 2842 5593
all 5594
all 5595
all 5596
spec 2866 3590 2879
spec 5597 3596 5598
spec 5589 54 5599
spec 5582 3590 5600
spec 5576 8 5601
mp 2830 5602 2885
mp 3667 5603 3753
mp 5527 5571 5604
= 5510 5524
+ 2732 5528
= 5463 5607
+ 5607 0
= 5464 5609
imp 613 5610
imp 5608 5611
= 5478 8
= 5479 11
imp 3052 5614
imp 5613 5615
all 5616
+ 3562 572
= 5618 8
+ 5618 20
= 5620 11
imp 613 5621
imp 5619 5622
all 5623
all 5624
spec 925 5510 1453
spec 5625 8 5626
spec 5617 5524 5627
spec 5612 3969 5628
= 5463 0
+ 2747 2958
+ 2737 5631
+ 51 5632
+ 4922 5633
+ 4266 5632
= 5635 5523
+ 2760 2971
+ 929 5637
+ 4274 5638
= 5639 5528
+ 51 5638
+ 4928 5641
= 5642 5531
imp 5640 5643
imp 2745 5644
+ 2775 2983
+ 2758 5646
+ 4286 5647
= 5648 8
+ 51 5647
+ 4935 5650
= 5651 2767
imp 5649 5652
imp 2745 5653
all 5654
+ 3158 4296
+ 2773 5656
+ 4301 5657
= 5658 8
+ 51 5657
+ 4943 5660
= 5661 348
imp 5659 5662
imp 2772 5663
all 5664
all 5665
spec 4960 5632 4961
spec 5666 54 5667
spec 5655 5523 5668
spec 5645 0 5669
mp 2745 5670 2827
+ 4265 5631
= 5672 3590
+ 4273 5637
= 5674 3602
+ 51 5637
+ 4336 5676
= 5677 5572
imp 5675 5678
imp 2947 5679
+ 4285 5646
= 5681 8
+ 51 5646
+ 4344 5683
= 5684 2965
imp 5682 5685
imp 2947 5686
all 5687
+ 4300 5656
= 5689 8
+ 51 5656
+ 4353 5691
= 5692 348
imp 5690 5693
imp 2970 5694
all 5695
all 5696
+ 4990 2792
= 5698 348
imp 4841 5699
imp 2970 5700
all 5701
all 5702
all 5703
spec 3001 4265 3002
spec 5704 5631 5705
spec 5697 1 5706
spec 5688 3590 5707
spec 5680 8 5708
mp 2947 5709 3008
+ 2959 2958
= 5711 2761
+ 2972 2971
= 5713 2776
+ 58 2971
+ 2976 5715
= 5716 3150
imp 5714 5717
imp 2830 5718
+ 3307 2983
= 5720 8
+ 58 2983
+ 3310 5722
= 5723 2767
imp 5721 5724
imp 2830 5725
all 5726
+ 4299 4296
= 5728 8
+ 58 4296
+ 4391 5730
= 5731 348
imp 5729 5732
imp 2842 5733
all 5734
all 5735
spec 4885 2958 4886
spec 5736 54 5737
spec 5727 2761 5738
spec 5719 20 5739
mp 2830 5740 2885
+ 3011 3010
= 5742 2832
imp 2830 5743
imp 2745 5744
= 5742 2767
imp 2837 5746
imp 2745 5747
all 5748
= 5742 348
imp 2837 5750
imp 2772 5751
all 5752
all 5753
spec 3344 54 3345
spec 5754 54 5755
spec 5749 54 5756
spec 5745 125 5757
mp 2745 5758 2827
mp 2830 5759 2885
mp 5712 5741 5760
mp 5673 5710 5761
mp 5636 5671 5762
= 181 5633
= 5463 5038
imp 2898 5765
imp 5037 5766
= 5478 11
imp 3945 5768
imp 5042 5769
all 5770
spec 5053 181 5054
spec 5771 4922 5772
spec 5767 5633 5773
mp 5035 5774 5209
= 3026 0
+ 4264 3971
+ 4263 3970
= 5778 5632
+ 4272 3976
= 5780 5638
+ 4277 3980
= 5782 5641
imp 5781 5783
imp 2947 5784
+ 4284 3986
= 5786 8
+ 4289 3990
= 5788 2965
imp 5787 5789
imp 2947 5790
all 5791
+ 4298 3997
= 5793 8
+ 4304 4001
= 5795 348
imp 5794 5796
imp 2970 5797
all 5798
all 5799
spec 4324 3970 4325
spec 5800 1 5801
spec 5792 5632 5802
spec 5785 0 5803
mp 2947 5804 3008
+ 4262 3783
= 5806 5631
+ 4271 3792
= 5808 5637
+ 4335 4031
= 5810 5676
imp 5809 5811
imp 2947 5812
+ 4283 3804
= 5814 8
+ 4343 4039
= 5816 2965
imp 5815 5817
imp 2947 5818
all 5819
+ 4297 3817
= 5821 8
+ 4352 4048
= 5823 348
imp 5822 5824
imp 2970 5825
all 5826
all 5827
spec 4369 3783 4370
spec 5828 1 5829
spec 5820 5631 5830
spec 5813 8 5831
mp 2947 5832 3008
+ 2958 2759
= 5834 2958
+ 2971 2774
= 5836 2971
+ 2975 2779
= 5838 5715
imp 5837 5839
imp 2830 5840
+ 2983 2788
= 5842 8
+ 2986 2791
= 5844 2767
imp 5843 5845
imp 2830 5846
all 5847
+ 4296 3633
= 5849 8
+ 4390 3911
= 5851 348
imp 5850 5852
imp 2842 5853
all 5854
all 5855
spec 4738 2759 4739
spec 5856 54 5857
spec 5848 2958 5858
spec 5841 20 5859
mp 2830 5860 2885
+ 3010 2831
= 5862 3010
imp 2745 5863
imp 2947 5864
= 5862 2965
imp 3016 5866
imp 2947 5867
all 5868
= 5862 348
imp 3016 5870
imp 2970 5871
all 5872
all 5873
+ 3010 2792
= 5875 348
imp 3027 5876
imp 2970 5877
all 5878
all 5879
all 5880
spec 3001 54 3002
spec 5881 1 5882
spec 5874 1 5883
spec 5869 54 5884
spec 5865 125 5885
mp 2947 5886 3008
mp 2745 5887 2827
mp 5835 5861 5888
mp 5807 5833 5889
mp 5779 5805 5890
= 3026 4424
imp 3052 5892
imp 4423 5893
= 4260 11
imp 4146 5895
imp 3051 5896
all 5897
spec 3061 20 3062
spec 5898 4264 5899
spec 5894 3971 5900
mp 4421 5901 4462
mp 4138 5902 4256
subst 5776 5777 5633 5891 5903
spec 927 20 1453
subst 2898 2938 5633 5904 5905
mp 5764 5775 5906
subst 5630 5634 5524 5763 5907
mp 5606 5629 5908
mp 4139 5909 4205
subst 5522 5525 3592 5605 5910
refl 5511
law 5912
subst 5521 5511 3592 5911 5913
= 5512 3592
= 5454 4601
= 5519 4603
imp 3208 5917
imp 5916 5918
= 5476 8
+ 5476 1
= 5921 11
imp 3208 5922
imp 5920 5923
all 5924
= 5497 8
+ 5497 20
= 5927 11
imp 613 5928
imp 5926 5929
all 5930
all 5931
spec 925 5512 1453
spec 5932 1 5933
spec 5925 3592 5934
spec 5919 4562 5935
= 5454 0
+ 54 5461
+ 54 5453
= 5939 0
= 5461 4630
= 5453 0
= 5939 4424
imp 5942 5943
imp 4423 5944
= 5475 0
+ 54 5475
= 5947 11
imp 5946 5948
imp 3051 5949
all 5950
spec 3061 5461 3062
spec 5951 4264 5952
spec 5945 4630 5953
mp 4421 5954 4462
+ 58 3784
+ 5956 4267
+ 3784 4266
= 5958 4629
+ 3793 4274
= 5960 4635
+ 58 3793
+ 5962 4278
= 5963 4638
imp 5961 5964
imp 2745 5965
+ 3805 4286
= 5967 8
+ 58 3805
+ 5969 4290
= 5970 2767
imp 5968 5971
imp 2745 5972
all 5973
+ 3818 4301
= 5975 8
+ 58 3818
+ 5977 4305
= 5978 348
imp 5976 5979
imp 2772 5980
all 5981
all 5982
+ 58 3834
+ 5984 2792
= 5985 348
imp 3836 5986
imp 2772 5987
all 5988
all 5989
all 5990
spec 2808 3784 2821
spec 5991 4266 5992
spec 5983 54 5993
spec 5974 4629 5994
spec 5966 0 5995
mp 2745 5996 2827
+ 3783 4265
= 5998 4628
+ 3792 4273
= 6000 4634
+ 3855 4336
= 6002 4681
imp 6001 6003
imp 2745 6004
+ 3804 4285
= 6006 8
+ 3863 4344
= 6008 2767
imp 6007 6009
imp 2745 6010
all 6011
+ 3817 4300
= 6013 8
+ 3872 4353
= 6015 348
imp 6014 6016
imp 2772 6017
all 6018
all 6019
spec 3889 4265 3890
spec 6020 54 6021
spec 6012 4628 6022
spec 6005 8 6023
mp 2745 6024 2827
+ 2779 2976
= 6026 3247
imp 5140 6027
imp 2745 6028
+ 2791 3310
= 6030 2767
imp 5146 6031
imp 2745 6032
all 6033
+ 3911 4391
= 6035 348
imp 5153 6036
imp 2772 6037
all 6038
all 6039
spec 3928 2959 3929
spec 6040 54 6041
spec 6034 2959 6042
spec 6029 20 6043
mp 2745 6044 2827
mp 5138 6045 5191
mp 5999 6025 6046
mp 5959 5997 6047
= 5460 5956
+ 2732 3793
= 5452 6050
+ 6050 0
= 5453 6052
imp 4146 6053
imp 6051 6054
= 5474 8
= 5475 11
imp 4428 6057
imp 6056 6058
all 6059
= 5495 8
+ 5495 20
= 6062 11
imp 613 6063
imp 6061 6064
all 6065
all 6066
spec 925 5460 1453
spec 6067 125 6068
spec 6060 5956 6069
spec 6055 4267 6070
= 5452 0
+ 3785 3598
+ 3784 3597
= 6074 3784
+ 3793 3605
= 6076 3793
+ 3798 3609
= 6078 5962
imp 6077 6079
imp 2830 6080
+ 3805 3618
= 6082 8
+ 3810 3622
= 6084 2767
imp 6083 6085
imp 2830 6086
all 6087
+ 3818 3635
= 6089 8
+ 3823 3639
= 6091 348
imp 6090 6092
imp 2842 6093
all 6094
all 6095
+ 3837 2850
= 6097 348
imp 3836 6098
imp 2842 6099
all 6100
all 6101
all 6102
spec 2866 3784 2879
spec 6103 3597 6104
spec 6096 54 6105
spec 6088 3784 6106
spec 6081 0 6107
mp 2830 6108 2885
+ 3783 3596
= 6110 3783
+ 3792 3604
= 6112 3792
+ 3855 3671
= 6114 3855
imp 6113 6115
imp 2745 6116
+ 3804 3617
= 6118 8
+ 3863 3679
= 6120 2767
imp 6119 6121
imp 2745 6122
all 6123
+ 3817 3634
= 6125 8
+ 3872 3688
= 6127 348
imp 6126 6128
imp 2772 6129
all 6130
all 6131
spec 3889 3596 3890
spec 6132 54 6133
spec 6124 3783 6134
spec 6117 8 6135
mp 2745 6136 2827
+ 2779 3151
= 6138 2779
imp 4074 6139
imp 2745 6140
+ 2791 3718
= 6142 2767
imp 4080 6143
imp 2745 6144
all 6145
+ 3911 3727
= 6147 348
imp 4087 6148
imp 2772 6149
all 6150
all 6151
spec 3928 2759 3929
spec 6152 54 6153
spec 6146 2759 6154
spec 6141 20 6155
mp 2745 6156 2827
mp 4072 6157 4134
mp 6111 6137 6158
mp 6075 6109 6159
= 5452 3946
imp 117 6161
imp 3944 6162
= 5474 11
imp 613 6164
imp 3950 6165
all 6166
spec 3962 0 3963
spec 6167 3785 6168
spec 6163 3598 6169
mp 3942 6170 4258
mp 3756 6171 4556
subst 6072 6073 5956 6160 6172
mp 6049 6071 6173
mp 4420 6174 4519
subst 5942 5957 4630 6048 6175
mp 5941 5955 6176
subst 5940 4631 3592 4747 6177
spec 927 5461 1453
subst 5937 5938 3592 6178 6179
mp 5915 5936 6180
mp 4599 6181 5237
subst 5520 4563 3592 4598 6182
subst 5520 3592 5511 5914 6183
mp 5517 5518 6184
intro 6185
mp 5473 5515 6186
+ 5463 0
= 6188 5452
imp 6189 92
all 6190
imp 6191 92
+ 5478 0
= 6193 5474
imp 6194 92
all 6195
imp 6196 92
+ 5474 8
= 5484 6198
imp 6199 92
all 6200
imp 6201 92
imp 134 6202
imp 6197 6203
+ 5618 0
= 6205 5495
imp 6206 92
all 6207
imp 6208 92
+ 5620 0
+ 5495 8
= 6210 6211
imp 6212 92
all 6213
imp 6214 92
imp 121 6215
imp 6209 6216
all 6217
+ 140 1037
+ 6219 3449
+ 6220 0
= 6221 125
imp 6222 92
all 6223
imp 6224 92
+ 6220 20
+ 6226 0
= 6227 148
imp 6228 92
all 6229
imp 6230 92
imp 121 6231
imp 6225 6232
all 6233
all 6234
spec 157 5510 1453
spec 6235 5460 6236
spec 6218 8 6237
spec 6204 125 6238
+ 3514 0
= 6240 3527
imp 6241 92
all 6242
imp 6243 92
+ 3539 0
= 6245 3544
imp 6246 92
all 6247
imp 6248 92
= 571 8
imp 6250 92
all 6251
imp 6252 92
+ 3544 8
= 6193 6254
imp 6255 92
all 6256
imp 6257 92
imp 6253 6258
imp 6249 6259
+ 3562 0
= 6261 3769
imp 6262 92
all 6263
imp 6264 92
+ 5048 0
+ 3769 8
= 6266 6267
imp 6268 92
all 6269
imp 6270 92
imp 121 6271
imp 6265 6272
all 6273
+ 6219 0
= 6275 125
imp 6276 92
all 6277
imp 6278 92
+ 6219 20
+ 6280 0
= 6281 148
imp 6282 92
all 6283
imp 6284 92
imp 121 6285
imp 6279 6286
all 6287
all 6288
spec 157 3523 1453
spec 6289 3578 6290
spec 6274 181 6291
spec 6260 0 6292
= 1190 8
imp 6294 92
all 6295
imp 6296 92
= 6245 148
imp 6298 92
all 6299
imp 6300 92
imp 6297 6301
imp 690 6302
spec 3414 125 3416
spec 6303 20 6304
spec 123 0 1453
spec 122 8 6306
mp 3477 6307 1453
mp 217 6305 6308
= 125 20
imp 4146 6297
spec 123 125 1453
spec 6311 20 6312
refl 20
law 6314
subst 313 20 125 1453 6315
mp 6310 6313 6316
mp 145 6309 6317
mp 6244 6293 6318
mp 2643 6319 1453
mp 6192 6239 6320
mp 5446 6321 1453
mp 5469 6187 6322
mp 5459 5462 6323
intro 6324
mp 5447 5451 6325
intro 6326
intro 6327
intro 6328
gen 6329
gen 6330
gen 6331
gen 6332
spec 5442 8 6333
spec 5436 319 6334
spec 5431 20 6335
spec 5427 472 6336
mp 1189 6337 1453
mp 406 6338 1453
mp 2657 6339 1453
mp 1282 5424 6340
intro 6341
= 3469 1242
imp 6343 92
all 6344
imp 6345 92
imp 121 6346
imp 343 6347
imp 3441 6348
= 3450 1037
imp 6350 92
all 6351
imp 6352 92
s 1060
+ 6354 0
= 6355 1063
imp 6356 92
all 6357
imp 6358 92
imp 121 6359
imp 343 6360
imp 6353 6361
all 6362
+ 5276 0
= 6364 125
imp 6365 92
all 6366
imp 6367 92
s 1648
+ 6369 0
= 6370 161
imp 6371 92
all 6372
imp 6373 92
imp 121 6374
imp 343 6375
imp 6368 6376
all 6377
all 6378
spec 983 125 1453
spec 6379 140 6380
spec 6363 0 6381
spec 6349 0 6382
mp 2661 6383 1453
mp 267 6384 1453
spec 110 0 1453
mp 110 6385 6386
mp 2657 6342 6387
intro 6388
mp 5415 5418 6389
intro 6390
mp 1196 5414 6391
intro 6392
intro 6393
intro 6394
intro 6395
gen 6396
gen 6397
gen 6398
gen 6399
gen 6400
mp 1207 1453 6401
* 1210 1063
+ 6403 0
* 1214 1063
= 6404 6405
imp 6406 92
all 6407
imp 6408 92
* 1221 1771
+ 6410 0
* 1224 1771
= 6411 6412
imp 6413 92
all 6414
imp 6415 92
* 1106 125
* 140 1073
+ 6417 6418
* 6419 940
* 1056 0
* 8 728
+ 6421 6422
* 6423 1759
+ 6420 6424
* 1106 728
* 1056 1073
+ 6426 6427
* 6428 319
+ 472 898
* 1073 728
* 6430 6431
+ 6429 6432
= 6425 6433
* 436 1073
+ 1755 6435
* 6436 940
* 20 728
+ 1846 6438
* 6439 1759
+ 6437 6440
* 1095 728
* 1037 1073
+ 6442 6443
* 6444 319
+ 439 752
* 6446 6431
+ 6445 6447
= 6441 6448
* 1105 436
* 1037 1106
+ 6450 6451
* 6452 1319
= 11 6453
imp 6454 92
all 6455
imp 6456 92
* 1095 20
* 125 1056
+ 6458 6459
* 1106 436
* 6460 6461
+ 6462 0
* 140 1056
+ 1315 6464
* 6465 6461
= 6463 6466
imp 6467 92
all 6468
imp 6469 92
+ 0 6410
= 6471 1236
+ 6405 6412
= 6473 1246
* 1323 1056
* 1095 1106
+ 6475 6476
* 6477 1064
+ 1060 1374
* 1106 1056
* 6479 6480
+ 6478 6481
+ 6482 0
* 1105 1056
* 1073 1106
+ 6484 6485
* 6486 1064
* 140 436
+ 1648 6488
* 6489 6480
+ 6487 6490
= 6483 6491
imp 6492 92
all 6493
imp 6494 92
imp 6474 6495
imp 6472 6496
imp 6470 6497
imp 6457 6498
* 1105 728
* 6419 6500
+ 6501 0
* 6436 6500
= 6502 6503
imp 6504 92
all 6505
imp 6506 92
+ 0 6462
= 6508 6482
+ 8 6466
= 6510 6491
* 1745 1073
* 1106 1105
+ 6512 6513
* 6514 3483
+ 1697 1379
* 1105 1073
* 6516 6517
+ 6515 6518
+ 6519 0
* 1323 1073
* 1095 1105
+ 6521 6522
* 6523 3483
* 1056 125
* 436 728
+ 6525 6526
* 6527 6517
+ 6524 6528
= 6520 6529
imp 6530 92
all 6531
imp 6532 92
imp 6511 6533
imp 6509 6534
imp 6507 6535
imp 217 6536
all 6537
* 1323 1037
* 1214 6539
= 126 6540
imp 6541 92
all 6542
imp 6543 92
= 45 6519
+ 8 6503
= 6546 6529
* 1775 1095
* 1105 1323
+ 6548 6549
* 1037 140
* 6550 6551
* 1056 140
+ 6553 2482
* 1323 1095
* 6554 6555
+ 6552 6556
+ 6557 0
* 1745 1095
* 1106 1323
+ 6559 6560
* 6561 6551
* 1073 140
* 728 1037
+ 6563 6564
* 6565 6555
+ 6562 6566
= 6558 6567
imp 6568 92
all 6569
imp 6570 92
imp 6547 6571
imp 6545 6572
imp 6544 6573
imp 217 6574
all 6575
all 6576
= 45 6557
+ 8 125
= 6579 6567
* 1831 1106
* 1323 1745
+ 6581 6582
* 1056 436
* 6583 6584
* 1073 436
+ 6586 2530
* 1745 1106
* 6587 6588
+ 6585 6589
+ 6590 0
* 1775 1106
* 1105 1745
+ 6592 6593
* 6594 6584
* 1095 436
* 1037 1056
+ 6596 6597
* 6598 6588
+ 6595 6599
= 6591 6600
imp 6601 92
all 6602
imp 6603 92
imp 6580 6604
imp 6578 6605
imp 3405 6606
imp 217 6607
all 6608
all 6609
all 6610
+ 140 6589
= 45 6612
= 6579 6600
* 1775 1105
* 6444 6615
+ 436 6616
+ 6617 0
* 1831 1105
* 1323 1775
+ 6619 6620
* 6621 6431
* 6428 6615
+ 6622 6623
= 6618 6624
imp 6625 92
all 6626
imp 6627 92
imp 6614 6628
imp 6613 6629
imp 3405 6630
imp 217 6631
all 6632
all 6633
all 6634
all 6635
= 45 3769
= 6579 6624
* 1890 1323
* 1745 1831
+ 6639 6640
* 6641 1234
* 1831 1323
* 1231 6643
+ 6642 6644
= 5328 6645
imp 6646 92
all 6647
imp 6648 92
imp 6638 6649
imp 6637 6650
imp 3405 6651
imp 217 6652
all 6653
all 6654
all 6655
all 6656
all 6657
+ 728 6644
= 6579 6659
* 1890 1745
* 6477 6661
+ 1037 6662
= 5328 6663
imp 6664 92
all 6665
imp 6666 92
imp 6660 6667
imp 6637 6668
imp 3405 6669
imp 217 6670
all 6671
all 6672
all 6673
all 6674
all 6675
all 6676
+ 728 1037
= 6579 6678
+ 1037 1056
= 5328 6680
imp 6681 92
all 6682
imp 6683 92
imp 6679 6684
imp 6637 6685
imp 3405 6686
imp 217 6687
all 6688
all 6689
all 6690
all 6691
all 6692
all 6693
all 6694
s 6680
+ 6696 0
= 6697 5275
imp 6698 92
all 6699
imp 6700 92
imp 6701 92
+ 1056 1073
s 6703
+ 6704 0
= 6705 8
imp 6706 92
all 6707
imp 6708 92
imp 6709 92
= 11 6703
imp 6711 92
all 6712
imp 6713 92
imp 6710 6714
spec 917 6678 1453
spec 6715 3769 6716
+ 20 140
+ 6718 6579
+ 6719 6680
+ 6720 5275
s 6721
+ 6722 0
= 6723 6721
imp 6724 92
all 6725
imp 6726 92
+ 6579 45
+ 6728 6678
+ 6729 3769
spec 194 6730 1453
+ 6579 5275
+ 6732 6718
+ 6733 6696
+ 6734 0
= 6735 6721
imp 6736 92
all 6737
imp 6738 92
= 6723 6734
imp 6740 92
all 6741
imp 6742 92
+ 125 436
+ 6744 6718
+ 6745 6703
+ 6746 6678
s 6747
+ 6748 0
+ 6718 6678
+ 6750 6744
+ 6751 6704
= 6749 6752
imp 6753 92
all 6754
imp 6755 92
+ 6752 0
= 6757 8
imp 6758 92
all 6759
imp 6760 92
= 6749 8
imp 6762 92
all 6763
imp 6764 92
imp 6761 6765
imp 6756 6766
+ 140 728
+ 6768 6744
+ 1073 1095
+ 6769 6770
+ 6771 6680
s 6772
+ 6773 0
= 6774 20
imp 6775 92
all 6776
imp 6777 92
= 6774 8
imp 6779 92
all 6780
imp 6781 92
imp 121 6782
imp 6778 6783
all 6784
+ 45 3769
+ 6786 6579
s 6678
+ 6787 6788
s 6730
spec 138 6790 1453
spec 6785 6789 6791
spec 6767 6730 6792
+ 6790 1
= 6794 6789
spec 6741 1 1453
+ 6722 1
= 6797 0
+ 2775 3649
+ 2760 6799
+ 2747 6800
+ 2732 6801
+ 58 6802
= 0 6734
= 6734 0
+ 2775 4009
+ 2760 6806
+ 2747 6807
+ 2732 6808
+ 58 6809
+ 2773 5555
+ 2758 6811
+ 929 6812
+ 2737 6813
+ 51 6814
+ 6810 6815
+ 6809 6814
= 6817 6802
* 1 1056
+ 6819 1
+ 3831 6820
+ 3628 6821
+ 3158 6822
+ 2775 6823
+ 2760 6824
+ 2747 6825
* 54 1056
+ 6827 54
+ 3646 6828
+ 3632 6829
+ 2787 6830
+ 2773 6831
+ 2758 6832
+ 929 6833
+ 6826 6834
+ 3628 6829
+ 3158 6836
+ 2775 6837
+ 2760 6838
+ 2747 6839
= 6835 6840
+ 58 6826
+ 51 6834
+ 6842 6843
+ 58 6840
= 6844 6845
imp 6841 6846
imp 2745 6847
* 1 1073
+ 6849 1
+ 6819 6850
+ 3646 6851
+ 3628 6852
+ 3158 6853
+ 2775 6854
+ 2760 6855
* 54 1073
+ 6857 54
+ 6827 6858
+ 3831 6859
+ 3632 6860
+ 2787 6861
+ 2773 6862
+ 2758 6863
+ 6856 6864
= 6865 8
+ 58 6856
+ 51 6864
+ 6867 6868
= 6869 2767
imp 6866 6870
imp 2745 6871
all 6872
* 1 1095
+ 6874 1
+ 6849 6875
+ 6827 6876
+ 3646 6877
+ 3628 6878
+ 3158 6879
+ 2775 6880
* 54 1095
+ 6882 54
+ 6857 6883
+ 6819 6884
+ 3831 6885
+ 3632 6886
+ 2787 6887
+ 2773 6888
+ 6881 6889
= 6890 8
+ 58 6881
+ 51 6889
+ 6892 6893
= 6894 348
imp 6891 6895
imp 2772 6896
all 6897
all 6898
* 1 1106
+ 6900 1
+ 6874 6901
+ 6857 6902
+ 6827 6903
+ 3646 6904
+ 3628 6905
+ 3158 6906
+ 6907 125
= 6908 8
+ 58 6907
+ 6910 2792
= 6911 348
imp 6909 6912
imp 2772 6913
all 6914
all 6915
all 6916
spec 2808 6809 2821
spec 6917 6814 6918
spec 6899 54 6919
spec 6873 6802 6920
spec 6848 0 6921
mp 2745 6922 2827
+ 6808 6813
= 6924 6801
+ 6825 6833
= 6926 6839
+ 58 6825
+ 51 6833
+ 6928 6929
+ 58 6839
= 6930 6931
imp 6927 6932
imp 2745 6933
+ 6855 6863
= 6935 8
+ 58 6855
+ 51 6863
+ 6937 6938
= 6939 2767
imp 6936 6940
imp 2745 6941
all 6942
+ 6880 6888
= 6944 8
+ 58 6880
+ 51 6888
+ 6946 6947
= 6948 348
imp 6945 6949
imp 2772 6950
all 6951
all 6952
+ 6906 125
= 6954 8
+ 58 6906
+ 6956 2792
= 6957 348
imp 6955 6958
imp 2772 6959
all 6960
all 6961
all 6962
spec 2808 6808 2821
spec 6963 6813 6964
spec 6953 54 6965
spec 6943 6801 6966
spec 6934 8 6967
mp 2745 6968 2827
+ 6807 6812
= 6970 6800
+ 6824 6832
= 6972 6838
+ 58 6824
+ 51 6832
+ 6974 6975
+ 58 6838
= 6976 6977
imp 6973 6978
imp 2745 6979
+ 6854 6862
= 6981 8
+ 58 6854
+ 51 6862
+ 6983 6984
= 6985 2767
imp 6982 6986
imp 2745 6987
all 6988
+ 6879 6887
= 6990 8
+ 58 6879
+ 51 6887
+ 6992 6993
= 6994 348
imp 6991 6995
imp 2772 6996
all 6997
all 6998
+ 6905 125
= 7000 8
+ 58 6905
+ 7002 2792
= 7003 348
imp 7001 7004
imp 2772 7005
all 7006
all 7007
all 7008
spec 2808 6807 2821
spec 7009 6812 7010
spec 6999 54 7011
spec 6989 6800 7012
spec 6980 20 7013
mp 2745 7014 2827
+ 6806 6811
= 7016 6799
+ 6823 6831
= 7018 6837
+ 58 6823
+ 51 6831
+ 7020 7021
+ 58 6837
= 7022 7023
imp 7019 7024
imp 2745 7025
+ 6853 6861
= 7027 8
+ 58 6853
+ 51 6861
+ 7029 7030
= 7031 2767
imp 7028 7032
imp 2745 7033
all 7034
+ 6878 6886
= 7036 8
+ 58 6878
+ 51 6886
+ 7038 7039
= 7040 348
imp 7037 7041
imp 2772 7042
all 7043
all 7044
+ 6904 125
= 7046 8
+ 58 6904
+ 7048 2792
= 7049 348
imp 7047 7050
imp 2772 7051
all 7052
all 7053
all 7054
spec 2808 6806 2821
spec 7055 6811 7056
spec 7045 54 7057
spec 7035 6799 7058
spec 7026 125 7059
mp 2745 7060 2827
+ 4009 5555
= 7062 3649
+ 6822 6830
= 7064 6836
+ 58 6822
+ 51 6830
+ 7066 7067
+ 58 6836
= 7068 7069
imp 7065 7070
imp 2745 7071
+ 6852 6860
= 7073 8
+ 58 6852
+ 51 6860
+ 7075 7076
= 7077 2767
imp 7074 7078
imp 2745 7079
all 7080
+ 6877 6885
= 7082 8
+ 58 6877
+ 51 6885
+ 7084 7085
= 7086 348
imp 7083 7087
imp 2772 7088
all 7089
all 7090
+ 6903 125
= 7092 8
+ 58 6903
+ 7094 2792
= 7095 348
imp 7093 7096
imp 2772 7097
all 7098
all 7099
all 7100
spec 2808 4009 2821
spec 7101 5555 7102
spec 7091 54 7103
spec 7081 3649 7104
spec 7072 140 7105
mp 2745 7106 2827
+ 4008 3648
= 7108 3648
+ 6821 6829
= 7110 6829
+ 58 6821
+ 51 6829
+ 7112 7113
+ 58 6829
= 7114 7115
imp 7111 7116
imp 2745 7117
+ 6851 6859
= 7119 8
+ 58 6851
+ 51 6859
+ 7121 7122
= 7123 2767
imp 7120 7124
imp 2745 7125
all 7126
+ 6876 6884
= 7128 8
+ 58 6876
+ 51 6884
+ 7130 7131
= 7132 348
imp 7129 7133
imp 2772 7134
all 7135
all 7136
+ 6902 125
= 7138 8
+ 58 6902
+ 7140 2792
= 7141 348
imp 7139 7142
imp 2772 7143
all 7144
all 7145
all 7146
spec 2808 4008 2821
spec 7147 3648 7148
spec 7137 54 7149
spec 7127 3648 7150
spec 7118 436 7151
mp 2745 7152 2827
+ 3832 3647
= 7154 3647
+ 6820 6828
= 7156 6828
+ 51 6820
+ 58 6828
+ 7158 7159
= 7160 7159
imp 7157 7161
imp 2830 7162
+ 6850 6858
= 7164 8
+ 51 6850
+ 58 6858
+ 7166 7167
= 7168 2767
imp 7165 7169
imp 2830 7170
all 7171
+ 6875 6883
= 7173 8
+ 51 6875
+ 58 6883
+ 7175 7176
= 7177 348
imp 7174 7178
imp 2842 7179
all 7180
all 7181
+ 6901 125
= 7183 8
+ 51 6901
+ 7185 2850
= 7186 348
imp 7184 7187
imp 2842 7188
all 7189
all 7190
all 7191
spec 2866 3832 2879
spec 7192 3647 7193
spec 7182 54 7194
spec 7172 3647 7195
spec 7163 728 7196
mp 2830 7197 2885
spec 2836 1037 2883
mp 2830 7199 2885
mp 2830 7200 2885
mp 7155 7198 7201
mp 7109 7153 7202
mp 7063 7107 7203
mp 7017 7061 7204
mp 6971 7015 7205
mp 6925 6969 7206
mp 6818 6923 7207
= 6788 6815
= 6787 6810
+ 2732 6826
= 6733 7211
= 6696 0
+ 7211 0
= 6734 7214
imp 7213 7215
imp 7212 7216
= 6751 8
= 6704 0
= 6752 11
imp 7219 7220
imp 7218 7221
all 7222
+ 6744 6680
+ 7224 6768
= 7225 8
+ 7225 20
= 7227 11
imp 613 7228
imp 7226 7229
all 7230
all 7231
spec 925 6787 1453
spec 7232 6788 7233
spec 7223 6810 7234
spec 7217 6815 7235
= 6733 0
+ 2758 6806
+ 2747 7238
+ 2737 7239
+ 58 7240
+ 2773 5083
+ 2760 7242
+ 929 7243
+ 2732 7244
+ 51 7245
+ 7241 7246
+ 7240 7245
= 7248 6809
+ 2773 6823
+ 2760 7250
+ 929 7251
+ 3632 6821
+ 2787 7253
+ 2775 7254
+ 2758 7255
+ 2747 7256
+ 7252 7257
= 7258 6826
+ 58 7252
+ 51 7257
+ 7260 7261
= 7262 6842
imp 7259 7263
imp 2745 7264
+ 2787 6853
+ 2775 7266
+ 2758 7267
+ 3831 6851
+ 3632 7269
+ 3158 7270
+ 2773 7271
+ 2760 7272
+ 7268 7273
= 7274 8
+ 58 7268
+ 51 7273
+ 7276 7277
= 7278 2767
imp 7275 7279
imp 2745 7280
all 7281
+ 3632 6878
+ 3158 7283
+ 2773 7284
+ 6819 6876
+ 3831 7286
+ 3628 7287
+ 2787 7288
+ 2775 7289
+ 7285 7290
= 7291 8
+ 58 7285
+ 51 7290
+ 7293 7294
= 7295 348
imp 7292 7296
imp 2772 7297
all 7298
all 7299
+ 3831 6904
+ 3628 7301
+ 2787 7302
+ 7303 125
= 7304 8
+ 58 7303
+ 7306 2792
= 7307 348
imp 7305 7308
imp 2772 7309
all 7310
all 7311
all 7312
spec 2808 7240 2821
spec 7313 7245 7314
spec 7300 54 7315
spec 7282 6809 7316
spec 7265 0 7317
mp 2745 7318 2827
+ 7239 7244
= 7320 6808
+ 7251 7256
= 7322 6825
+ 51 7251
+ 58 7256
+ 7324 7325
= 7326 6928
imp 7323 7327
imp 2830 7328
+ 7267 7272
= 7330 8
+ 51 7267
+ 58 7272
+ 7332 7333
= 7334 2767
imp 7331 7335
imp 2830 7336
all 7337
+ 7284 7289
= 7339 8
+ 51 7284
+ 58 7289
+ 7341 7342
= 7343 348
imp 7340 7344
imp 2842 7345
all 7346
all 7347
+ 7302 125
= 7349 8
+ 51 7302
+ 7351 2850
= 7352 348
imp 7350 7353
imp 2842 7354
all 7355
all 7356
all 7357
spec 2866 7239 2879
spec 7358 7244 7359
spec 7348 54 7360
spec 7338 6808 7361
spec 7329 8 7362
mp 2830 7363 2885
+ 7238 7243
= 7365 6807
+ 7250 7255
= 7367 6824
+ 58 7250
+ 51 7255
+ 7369 7370
= 7371 6974
imp 7368 7372
imp 2745 7373
+ 7266 7271
= 7375 8
+ 58 7266
+ 51 7271
+ 7377 7378
= 7379 2767
imp 7376 7380
imp 2745 7381
all 7382
+ 7283 7288
= 7384 8
+ 58 7283
+ 51 7288
+ 7386 7387
= 7388 348
imp 7385 7389
imp 2772 7390
all 7391
all 7392
+ 7301 125
= 7394 8
+ 58 7301
+ 7396 2792
= 7397 348
imp 7395 7398
imp 2772 7399
all 7400
all 7401
all 7402
spec 2808 7238 2821
spec 7403 7243 7404
spec 7393 54 7405
spec 7383 6807 7406
spec 7374 20 7407
mp 2745 7408 2827
+ 6806 7242
= 7410 6806
+ 6823 7254
= 7412 6823
+ 51 6823
+ 58 7254
+ 7414 7415
= 7416 7020
imp 7413 7417
imp 2830 7418
+ 6853 7270
= 7420 8
+ 51 6853
+ 58 7270
+ 7422 7423
= 7424 2767
imp 7421 7425
imp 2830 7426
all 7427
+ 6878 7287
= 7429 8
+ 51 6878
+ 58 7287
+ 7431 7432
= 7433 348
imp 7430 7434
imp 2842 7435
all 7436
all 7437
+ 51 6904
+ 7439 2850
= 7440 348
imp 7047 7441
imp 2842 7442
all 7443
all 7444
all 7445
spec 2866 6806 2879
spec 7446 7242 7447
spec 7438 54 7448
spec 7428 6806 7449
spec 7419 125 7450
mp 2830 7451 2885
+ 4009 5083
= 7453 4009
+ 6822 7253
= 7455 6822
+ 51 7253
+ 7066 7457
= 7458 7066
imp 7456 7459
imp 2745 7460
+ 6852 7269
= 7462 8
+ 51 7269
+ 7075 7464
= 7465 2767
imp 7463 7466
imp 2745 7467
all 7468
+ 6877 7286
= 7470 8
+ 51 7286
+ 7084 7472
= 7473 348
imp 7471 7474
imp 2772 7475
all 7476
all 7477
spec 7101 5083 7102
spec 7478 54 7479
spec 7469 4009 7480
spec 7461 140 7481
mp 2745 7482 2827
+ 4008 4008
= 7484 4008
+ 6821 6821
= 7486 6821
+ 51 6821
+ 7112 7488
= 7489 7112
imp 7487 7490
imp 2745 7491
+ 6851 6851
= 7493 8
+ 51 6851
+ 7121 7495
= 7496 2767
imp 7494 7497
imp 2745 7498
all 7499
+ 6876 6876
= 7501 8
+ 51 6876
+ 7130 7503
= 7504 348
imp 7502 7505
imp 2772 7506
all 7507
all 7508
spec 7147 4008 7148
spec 7509 54 7510
spec 7500 4008 7511
spec 7492 436 7512
mp 2745 7513 2827
+ 3832 3832
= 7515 3832
+ 6820 6820
= 7517 6820
+ 7158 7158
= 7519 7158
imp 7518 7520
imp 2947 7521
+ 6850 6850
= 7523 8
+ 7166 7166
= 7525 2965
imp 7524 7526
imp 2947 7527
all 7528
+ 6875 6875
= 7530 8
+ 7175 7175
= 7532 348
imp 7531 7533
imp 2970 7534
all 7535
all 7536
+ 7185 2792
= 7538 348
imp 7184 7539
imp 2970 7540
all 7541
all 7542
all 7543
spec 3001 3832 3002
spec 7544 3832 7545
spec 7537 1 7546
spec 7529 3832 7547
spec 7522 728 7548
mp 2947 7549 3008
spec 4111 1037 4131
mp 2947 7551 3008
mp 2947 7552 3008
mp 7516 7550 7553
mp 7485 7514 7554
mp 7454 7483 7555
mp 7411 7452 7556
mp 7366 7409 7557
mp 7321 7364 7558
mp 7249 7319 7559
= 6579 7246
= 6786 7241
+ 2732 7252
= 6732 7563
= 6718 0
+ 7563 0
= 6733 7566
imp 7565 7567
imp 7564 7568
= 6750 8
= 6744 0
= 6751 11
imp 7571 7572
imp 7570 7573
all 7574
= 7224 8
+ 7224 20
= 7577 11
imp 613 7578
imp 7576 7579
all 7580
all 7581
spec 925 6786 1453
spec 7582 6579 7583
spec 7575 7241 7584
spec 7569 7246 7585
= 6732 0
+ 2758 7242
+ 2747 7588
+ 2737 7589
+ 58 7590
+ 929 7238
+ 2737 7592
+ 51 7593
+ 7591 7594
+ 7590 7593
= 7596 7240
+ 2773 7254
+ 2760 7598
+ 929 7599
+ 2758 7250
+ 929 7601
+ 7600 7602
= 7603 7252
+ 58 7600
+ 51 7602
+ 7605 7606
= 7607 7260
imp 7604 7608
imp 2745 7609
+ 2787 7270
+ 2775 7611
+ 2758 7612
+ 2773 7266
+ 2758 7614
+ 7613 7615
= 7616 8
+ 58 7613
+ 51 7615
+ 7618 7619
= 7620 2767
imp 7617 7621
imp 2745 7622
all 7623
+ 3632 7287
+ 3158 7625
+ 2773 7626
+ 2787 7283
+ 2773 7628
+ 7627 7629
= 7630 8
+ 58 7627
+ 51 7629
+ 7632 7633
= 7634 348
imp 7631 7635
imp 2772 7636
all 7637
all 7638
+ 6849 6902
+ 6819 7640
+ 3831 7641
+ 3628 7642
+ 2787 7643
+ 7644 125
= 7645 8
+ 58 7644
+ 7647 2792
= 7648 348
imp 7646 7649
imp 2772 7650
all 7651
all 7652
all 7653
spec 2808 7590 2821
spec 7654 7593 7655
spec 7639 54 7656
spec 7624 7240 7657
spec 7610 0 7658
mp 2745 7659 2827
+ 7589 7592
= 7661 7239
+ 7599 7601
= 7663 7251
+ 51 7599
+ 51 7601
+ 7665 7666
= 7667 7324
imp 7664 7668
imp 2947 7669
+ 7612 7614
= 7671 8
+ 51 7612
+ 51 7614
+ 7673 7674
= 7675 2965
imp 7672 7676
imp 2947 7677
all 7678
+ 7626 7628
= 7680 8
+ 51 7626
+ 51 7628
+ 7682 7683
= 7684 348
imp 7681 7685
imp 2970 7686
all 7687
all 7688
+ 7643 125
= 7690 8
+ 51 7643
+ 7692 2792
= 7693 348
imp 7691 7694
imp 2970 7695
all 7696
all 7697
all 7698
spec 3001 7589 3002
spec 7699 7592 7700
spec 7689 1 7701
spec 7679 7239 7702
spec 7670 8 7703
mp 2947 7704 3008
+ 7588 7238
= 7706 7238
+ 7598 7250
= 7708 7250
+ 58 7598
+ 51 7250
+ 7710 7711
= 7712 7369
imp 7709 7713
imp 2745 7714
+ 7611 7266
= 7716 8
+ 58 7611
+ 51 7266
+ 7718 7719
= 7720 2767
imp 7717 7721
imp 2745 7722
all 7723
+ 7625 7283
= 7725 8
+ 58 7625
+ 51 7283
+ 7727 7728
= 7729 348
imp 7726 7730
imp 2772 7731
all 7732
all 7733
+ 7642 125
= 7735 8
+ 58 7642
+ 7737 2792
= 7738 348
imp 7736 7739
imp 2772 7740
all 7741
all 7742
all 7743
spec 2808 7588 2821
spec 7744 7238 7745
spec 7734 54 7746
spec 7724 7238 7747
spec 7715 20 7748
mp 2745 7749 2827
+ 7242 6806
= 7751 6806
+ 7254 6823
= 7753 6823
+ 51 7254
+ 7755 7414
= 7756 7414
imp 7754 7757
imp 2947 7758
+ 7270 6853
= 7760 8
+ 51 7270
+ 7762 7422
= 7763 2965
imp 7761 7764
imp 2947 7765
all 7766
+ 7287 6878
= 7768 8
+ 51 7287
+ 7770 7431
= 7771 348
imp 7769 7772
imp 2970 7773
all 7774
all 7775
+ 7641 125
= 7777 8
+ 51 7641
+ 7779 2792
= 7780 348
imp 7778 7781
imp 2970 7782
all 7783
all 7784
all 7785
spec 3001 7242 3002
spec 7786 6806 7787
spec 7776 1 7788
spec 7767 6806 7789
spec 7759 125 7790
mp 2947 7791 3008
+ 5083 4009
= 7793 4009
+ 7253 6822
= 7795 6822
+ 7457 7066
= 7797 7066
imp 7796 7798
imp 2830 7799
+ 7269 6852
= 7801 8
+ 7464 7075
= 7803 2767
imp 7802 7804
imp 2830 7805
all 7806
+ 7286 6877
= 7808 8
+ 7472 7084
= 7810 348
imp 7809 7811
imp 2842 7812
all 7813
all 7814
+ 7640 125
= 7816 8
+ 51 7640
+ 7818 2850
= 7819 348
imp 7817 7820
imp 2842 7821
all 7822
all 7823
all 7824
spec 2866 5083 2879
spec 7825 4009 7826
spec 7815 54 7827
spec 7807 4009 7828
spec 7800 140 7829
mp 2830 7830 2885
+ 7488 7112
= 7832 7112
imp 7487 7833
imp 2830 7834
+ 7495 7121
= 7836 2767
imp 7494 7837
imp 2830 7838
all 7839
+ 7503 7130
= 7841 348
imp 7502 7842
imp 2842 7843
all 7844
all 7845
+ 51 6902
+ 7847 2850
= 7848 348
imp 7139 7849
imp 2842 7850
all 7851
all 7852
all 7853
spec 2866 4008 2879
spec 7854 4008 7855
spec 7846 54 7856
spec 7840 4008 7857
spec 7835 436 7858
mp 2830 7859 2885
mp 7485 7860 7554
mp 7794 7831 7861
mp 7752 7792 7862
mp 7707 7750 7863
mp 7662 7705 7864
mp 7597 7660 7865
= 3769 7594
= 45 7591
+ 2732 7600
= 6579 7869
= 5275 0
+ 7869 0
= 6732 7872
imp 7871 7873
imp 7870 7874
= 6718 8
= 6678 0
= 6750 11
imp 7877 7878
imp 7876 7879
all 7880
= 6744 8
+ 6744 20
= 7883 11
imp 613 7884
imp 7882 7885
all 7886
all 7887
spec 925 45 1453
spec 7888 3769 7889
spec 7881 7591 7890
spec 7875 7594 7891
= 6579 0
+ 929 7588
+ 2737 7894
+ 58 7895
+ 51 7590
+ 7896 7897
+ 7895 7590
= 7899 7590
+ 2758 7598
+ 929 7901
+ 7902 7600
= 7903 7600
+ 58 7902
+ 51 7600
+ 7905 7906
= 7907 7605
imp 7904 7908
imp 2745 7909
+ 2773 7611
+ 2758 7911
+ 7912 7613
= 7913 8
+ 58 7912
+ 51 7613
+ 7915 7916
= 7917 2767
imp 7914 7918
imp 2745 7919
all 7920
+ 2787 7625
+ 2773 7922
+ 7923 7627
= 7924 8
+ 58 7923
+ 51 7627
+ 7926 7927
= 7928 348
imp 7925 7929
imp 2772 7930
all 7931
all 7932
+ 3632 7642
+ 2787 7934
+ 7935 125
= 7936 8
+ 58 7935
+ 7938 2792
= 7939 348
imp 7937 7940
imp 2772 7941
all 7942
all 7943
all 7944
spec 2808 7895 2821
spec 7945 7590 7946
spec 7933 54 7947
spec 7921 7590 7948
spec 7910 0 7949
mp 2745 7950 2827
+ 7894 7589
= 7952 7589
+ 7901 7599
= 7954 7599
+ 51 7901
+ 7956 7665
= 7957 7665
imp 7955 7958
imp 2947 7959
+ 7911 7612
= 7961 8
+ 51 7911
+ 7963 7673
= 7964 2965
imp 7962 7965
imp 2947 7966
all 7967
+ 7922 7626
= 7969 8
+ 51 7922
+ 7971 7682
= 7972 348
imp 7970 7973
imp 2970 7974
all 7975
all 7976
+ 7934 125
= 7978 8
+ 51 7934
+ 7980 2792
= 7981 348
imp 7979 7982
imp 2970 7983
all 7984
all 7985
all 7986
spec 3001 7894 3002
spec 7987 7589 7988
spec 7977 1 7989
spec 7968 7589 7990
spec 7960 8 7991
mp 2947 7992 3008
+ 7588 7588
= 7994 7588
+ 7598 7598
= 7996 7598
+ 51 7598
+ 7998 7710
= 7999 7710
imp 7997 8000
imp 2830 8001
+ 7611 7611
= 8003 8
+ 51 7611
+ 8005 7718
= 8006 2767
imp 8004 8007
imp 2830 8008
all 8009
+ 7625 7625
= 8011 8
+ 51 7625
+ 8013 7727
= 8014 348
imp 8012 8015
imp 2842 8016
all 8017
all 8018
+ 51 7642
+ 8020 2850
= 8021 348
imp 7736 8022
imp 2842 8023
all 8024
all 8025
all 8026
spec 2866 7588 2879
spec 8027 7588 8028
spec 8019 54 8029
spec 8010 7588 8030
spec 8002 20 8031
mp 2830 8032 2885
+ 7242 7242
= 8034 7242
+ 7254 7254
= 8036 7254
+ 7755 7755
= 8038 7755
imp 8037 8039
imp 2947 8040
+ 7270 7270
= 8042 8
+ 7762 7762
= 8044 2965
imp 8043 8045
imp 2947 8046
all 8047
+ 7287 7287
= 8049 8
+ 7770 7770
= 8051 348
imp 8050 8052
imp 2970 8053
all 8054
all 8055
spec 7786 7242 7787
spec 8056 1 8057
spec 8048 7242 8058
spec 8041 125 8059
mp 2947 8060 3008
+ 5083 5083
= 8062 5083
+ 7253 7253
= 8064 7253
+ 7457 7457
= 8066 7457
imp 8065 8067
imp 2947 8068
+ 7269 7269
= 8070 8
+ 7464 7464
= 8072 2965
imp 8071 8073
imp 2947 8074
all 8075
+ 7286 7286
= 8077 8
+ 7472 7472
= 8079 348
imp 8078 8080
imp 2970 8081
all 8082
all 8083
+ 7818 2792
= 8085 348
imp 7817 8086
imp 2970 8087
all 8088
all 8089
all 8090
spec 3001 5083 3002
spec 8091 5083 8092
spec 8084 1 8093
spec 8076 5083 8094
spec 8069 140 8095
mp 2947 8096 3008
+ 7488 7488
= 8098 7488
imp 7487 8099
imp 2947 8100
+ 7495 7495
= 8102 2965
imp 7494 8103
imp 2947 8104
all 8105
+ 7503 7503
= 8107 348
imp 7502 8108
imp 2970 8109
all 8110
all 8111
+ 7847 2792
= 8113 348
imp 7139 8114
imp 2970 8115
all 8116
all 8117
all 8118
spec 3001 4008 3002
spec 8119 4008 8120
spec 8112 1 8121
spec 8106 4008 8122
spec 8101 436 8123
mp 2947 8124 3008
mp 7485 8125 7554
mp 8063 8097 8126
mp 8035 8061 8127
mp 7995 8033 8128
mp 7953 7993 8129
mp 7900 7951 8130
= 20 7897
= 0 7896
+ 2732 7902
= 8 8134
+ 8134 0
= 6579 8136
imp 3052 8137
imp 8135 8138
= 6718 11
imp 4146 8140
imp 40 8141
all 8142
spec 924 20 2903
spec 8143 7896 8144
spec 8139 7897 8145
= 0 8134
= 8134 0
+ 0 7895
+ 8 7902
= 8150 11
= 7902 0
+ 1 7894
+ 1 7901
= 8154 5
= 7901 0
+ 1 7588
+ 1 7598
= 8158 5
= 7598 0
+ 1 7242
+ 1 7254
= 8162 5
= 7254 0
+ 1 5083
+ 1 7253
= 8166 5
= 7253 0
+ 1 4008
+ 1 6821
= 8170 5
= 6821 0
+ 1 3832
+ 1 6820
= 8174 5
= 6820 0
= 6820 2
spec 52 1037 1453
refl 3832
law 8179
subst 8177 3831 1 8178 8180
subst 8176 2915 1 2917 8181
refl 8173
law 8183
subst 8175 3832 1 8182 8184
+ 0 6820
= 6821 8186
spec 52 728 1453
refl 4008
law 8189
subst 8187 3632 1 8188 8190
subst 8172 8173 2915 8185 8191
subst 8172 2915 1 2917 8192
refl 8169
law 8194
subst 8171 4008 1 8193 8195
+ 0 6821
= 7253 8197
spec 52 436 1453
refl 5083
law 8200
subst 8198 2787 1 8199 8201
subst 8168 8169 2915 8196 8202
subst 8168 2915 1 2917 8203
refl 8165
law 8205
subst 8167 5083 1 8204 8206
+ 0 7253
= 7254 8208
spec 52 140 1453
refl 7242
law 8211
subst 8209 2773 1 8210 8212
subst 8164 8165 2915 8207 8213
subst 8164 2915 1 2917 8214
refl 8161
law 8216
subst 8163 7242 1 8215 8217
+ 0 7254
= 7598 8219
refl 7588
law 8221
subst 8220 2758 1 4169 8222
subst 8160 8161 2915 8218 8223
subst 8160 2915 1 2917 8224
refl 8157
law 8226
subst 8159 7588 1 8225 8227
+ 0 7598
= 7901 8229
refl 7894
law 8231
subst 8230 929 1 4179 8232
subst 8156 8157 2915 8228 8233
subst 8156 2915 1 2917 8234
refl 8153
law 8236
subst 8155 7894 1 8235 8237
+ 0 7901
= 7902 8239
refl 7895
law 8241
subst 8240 2737 1 2919 8242
subst 8152 8153 2915 8238 8243
subst 8152 2915 1 2917 8244
refl 8149
law 8246
subst 8151 7895 1 8245 8247
+ 0 7902
= 8134 8249
refl 7896
law 8251
subst 8250 58 0 2929 8252
subst 8148 8149 2 8248 8253
subst 8148 2 0 2910 8254
subst 8147 7896 0 8255 8252
mp 8133 8146 8256
+ 2737 7600
= 0 8258
= 8258 0
+ 1 7590
+ 1 7600
= 8262 5
= 7600 0
+ 1 7589
+ 1 7599
= 8266 5
= 7599 0
+ 20 7588
+ 125 7598
= 8270 126
refl 8269
law 8272
subst 8271 7588 1 8225 8273
= 7599 8229
refl 7589
law 8276
subst 8275 2747 20 4230 8277
subst 8268 8269 4220 8274 8278
subst 8268 4220 20 4222 8279
refl 8265
law 8281
subst 8267 7589 20 8280 8282
+ 0 7599
= 7600 8284
refl 7590
law 8286
subst 8285 2737 1 2919 8287
subst 8264 8265 4210 8283 8288
subst 8264 4210 20 4211 8289
refl 8261
law 8291
subst 8263 7590 20 8290 8292
+ 0 7600
= 8258 8294
refl 7897
law 8296
subst 8295 51 1 3112 8297
subst 8260 8261 4210 8293 8298
subst 8260 4210 20 4211 8299
subst 8259 7897 20 8300 8297
mp 8132 8257 8301
subst 7893 7898 7591 8131 8302
mp 7868 7892 8303
+ 2775 5083
+ 2758 8305
+ 929 8306
+ 2737 8307
+ 51 8308
+ 2773 4009
+ 2758 8310
+ 929 8311
+ 2737 8312
+ 51 8313
+ 8309 8314
+ 8308 8313
= 8316 7593
+ 3158 7253
+ 2773 8318
+ 2758 8319
+ 929 8320
+ 2787 6822
+ 2773 8322
+ 2758 8323
+ 929 8324
+ 8321 8325
= 8326 7602
+ 51 8321
+ 51 8325
+ 8328 8329
= 8330 7606
imp 8327 8331
imp 2947 8332
+ 3628 7269
+ 2787 8334
+ 2773 8335
+ 2758 8336
+ 3632 6852
+ 2787 8338
+ 2773 8339
+ 2758 8340
+ 8337 8341
= 8342 8
+ 51 8337
+ 51 8341
+ 8344 8345
= 8346 2965
imp 8343 8347
imp 2947 8348
all 8349
+ 3646 7286
+ 3632 8351
+ 2787 8352
+ 2773 8353
+ 3831 6877
+ 3632 8355
+ 2787 8356
+ 2773 8357
+ 8354 8358
= 8359 8
+ 51 8354
+ 51 8358
+ 8361 8362
= 8363 348
imp 8360 8364
imp 2970 8365
all 8366
all 8367
+ 6827 7640
+ 3831 8369
+ 3632 8370
+ 2787 8371
+ 8372 125
= 8373 8
+ 51 8372
+ 8375 2792
= 8376 348
imp 8374 8377
imp 2970 8378
all 8379
all 8380
all 8381
spec 3001 8308 3002
spec 8382 8313 8383
spec 8368 1 8384
spec 8350 7593 8385
spec 8333 0 8386
mp 2947 8387 3008
+ 8307 8312
= 8389 7592
+ 8320 8324
= 8391 7601
+ 51 8320
+ 51 8324
+ 8393 8394
= 8395 7666
imp 8392 8396
imp 2947 8397
+ 8336 8340
= 8399 8
+ 51 8336
+ 51 8340
+ 8401 8402
= 8403 2965
imp 8400 8404
imp 2947 8405
all 8406
+ 8353 8357
= 8408 8
+ 51 8353
+ 51 8357
+ 8410 8411
= 8412 348
imp 8409 8413
imp 2970 8414
all 8415
all 8416
+ 8371 125
= 8418 8
+ 51 8371
+ 8420 2792
= 8421 348
imp 8419 8422
imp 2970 8423
all 8424
all 8425
all 8426
spec 3001 8307 3002
spec 8427 8312 8428
spec 8417 1 8429
spec 8407 7592 8430
spec 8398 8 8431
mp 2947 8432 3008
+ 8306 8311
= 8434 7238
+ 8319 8323
= 8436 7250
+ 51 8319
+ 51 8323
+ 8438 8439
= 8440 7711
imp 8437 8441
imp 2947 8442
+ 8335 8339
= 8444 8
+ 51 8335
+ 51 8339
+ 8446 8447
= 8448 2965
imp 8445 8449
imp 2947 8450
all 8451
+ 8352 8356
= 8453 8
+ 51 8352
+ 51 8356
+ 8455 8456
= 8457 348
imp 8454 8458
imp 2970 8459
all 8460
all 8461
+ 8370 125
= 8463 8
+ 51 8370
+ 8465 2792
= 8466 348
imp 8464 8467
imp 2970 8468
all 8469
all 8470
all 8471
spec 3001 8306 3002
spec 8472 8311 8473
spec 8462 1 8474
spec 8452 7238 8475
spec 8443 20 8476
mp 2947 8477 3008
+ 8305 8310
= 8479 6806
+ 8318 8322
= 8481 6823
+ 51 8318
+ 51 8322
+ 8483 8484
= 8485 7414
imp 8482 8486
imp 2947 8487
+ 8334 8338
= 8489 8
+ 51 8334
+ 51 8338
+ 8491 8492
= 8493 2965
imp 8490 8494
imp 2947 8495
all 8496
+ 8351 8355
= 8498 8
+ 51 8351
+ 51 8355
+ 8500 8501
= 8502 348
imp 8499 8503
imp 2970 8504
all 8505
all 8506
+ 8369 125
= 8508 8
+ 51 8369
+ 8510 2792
= 8511 348
imp 8509 8512
imp 2970 8513
all 8514
all 8515
all 8516
spec 3001 8305 3002
spec 8517 8310 8518
spec 8507 1 8519
spec 8497 6806 8520
spec 8488 125 8521
mp 2947 8522 3008
+ 58 7253
+ 51 6822
+ 8524 8525
= 8526 7066
imp 7796 8527
imp 2745 8528
+ 58 7269
+ 51 6852
+ 8530 8531
= 8532 2767
imp 7802 8533
imp 2745 8534
all 8535
+ 58 7286
+ 51 6877
+ 8537 8538
= 8539 348
imp 7809 8540
imp 2772 8541
all 8542
all 8543
+ 58 7640
+ 8545 2792
= 8546 348
imp 7817 8547
imp 2772 8548
all 8549
all 8550
all 8551
spec 2808 5083 2821
spec 8552 4009 8553
spec 8544 54 8554
spec 8536 4009 8555
spec 8529 140 8556
mp 2745 8557 2827
mp 7794 8558 7861
mp 8480 8523 8559
mp 8435 8478 8560
mp 8390 8433 8561
mp 8317 8388 8562
= 436 8314
= 140 8309
+ 2737 8321
= 436 8566
= 728 0
+ 8566 0
= 5275 8569
imp 8568 8570
imp 8567 8571
= 728 8
= 1037 0
= 6678 11
imp 8574 8575
imp 8573 8576
all 8577
= 1037 8
+ 1037 20
= 8580 11
imp 613 8581
imp 8579 8582
all 8583
all 8584
spec 925 140 1453
spec 8585 436 8586
spec 8578 8309 8587
spec 8572 8314 8588
= 0 8566
= 8566 0
+ 1 140
spec 6 140 1453
+ 1 8308
+ 1 8321
= 8595 5
= 8321 0
+ 1 8307
+ 1 8320
= 8599 5
= 8320 0
+ 1 8306
+ 1 8319
= 8603 5
= 8319 0
+ 1 8305
+ 1 8318
= 8607 5
= 8318 0
+ 140 1
add0 140
law 8611
+ 140 5083
+ 436 7253
= 8614 1190
refl 8613
law 8616
subst 8615 5083 1 8204 8617
= 8318 8208
spec 59 140 1453
refl 8305
law 8621
subst 8619 2775 140 8620 8622
subst 8609 8613 8610 8618 8623
subst 8609 8610 140 8612 8624
refl 8606
law 8626
subst 8608 8305 140 8625 8627
+ 0 8318
= 8319 8629
refl 8306
law 8631
subst 8630 2758 1 4169 8632
subst 8605 8606 8592 8628 8633
subst 8605 8592 140 8593 8634
refl 8602
law 8636
subst 8604 8306 140 8635 8637
+ 0 8319
= 8320 8639
refl 8307
law 8641
subst 8640 929 1 4179 8642
subst 8601 8602 8592 8638 8643
subst 8601 8592 140 8593 8644
refl 8598
law 8646
subst 8600 8307 140 8645 8647
+ 0 8320
= 8321 8649
refl 8308
law 8651
subst 8650 2737 1 2919 8652
subst 8597 8598 8592 8648 8653
subst 8597 8592 140 8593 8654
refl 8594
law 8656
subst 8596 8308 140 8655 8657
+ 0 8321
= 8566 8659
refl 8309
law 8661
subst 8660 51 1 3112 8662
subst 8591 8594 8592 8658 8663
subst 8591 8592 140 8593 8664
subst 8590 8309 140 8665 8662
mp 8565 8589 8666
+ 2737 8325
= 0 8668
= 8668 0
spec 6 436 1453
+ 1 8313
+ 1 8325
= 8673 5
= 8325 0
+ 1 8312
+ 1 8324
= 8677 5
= 8324 0
+ 1 8311
+ 1 8323
= 8681 5
= 8323 0
+ 1 8310
+ 1 8322
= 8685 5
= 8322 0
+ 1 4009
+ 1 6822
= 8689 5
= 6822 0
+ 436 1
add0 436
law 8693
+ 436 4008
+ 728 6821
= 8696 1265
refl 8695
law 8698
subst 8697 4008 1 8193 8699
= 6822 8197
spec 59 436 1453
refl 4009
law 8703
subst 8701 3158 436 8702 8704
subst 8691 8695 8692 8700 8705
subst 8691 8692 436 8694 8706
refl 8688
law 8708
subst 8690 4009 436 8707 8709
+ 0 6822
= 8322 8711
refl 8310
law 8713
subst 8712 2773 1 8210 8714
subst 8687 8688 2867 8710 8715
subst 8687 2867 436 8671 8716
refl 8684
law 8718
subst 8686 8310 436 8717 8719
+ 0 8322
= 8323 8721
refl 8311
law 8723
subst 8722 2758 1 4169 8724
subst 8683 8684 2867 8720 8725
subst 8683 2867 436 8671 8726
refl 8680
law 8728
subst 8682 8311 436 8727 8729
+ 0 8323
= 8324 8731
refl 8312
law 8733
subst 8732 929 1 4179 8734
subst 8679 8680 2867 8730 8735
subst 8679 2867 436 8671 8736
refl 8676
law 8738
subst 8678 8312 436 8737 8739
+ 0 8324
= 8325 8741
refl 8313
law 8743
subst 8742 2737 1 2919 8744
subst 8675 8676 2867 8740 8745
subst 8675 2867 436 8671 8746
refl 8672
law 8748
subst 8674 8313 436 8747 8749
+ 0 8325
= 8668 8751
refl 8314
law 8753
subst 8752 51 1 3112 8754
subst 8670 8672 2867 8750 8755
subst 8670 2867 436 8671 8756
subst 8669 8314 436 8757 8754
mp 8564 8667 8758
subst 7871 8315 7594 8563 8759
mp 7867 8304 8760
subst 7587 7595 7241 7866 8761
mp 7562 7586 8762
+ 2732 7894
+ 51 8764
+ 2737 7244
+ 51 8766
+ 8765 8767
+ 8764 8766
= 8769 7245
+ 2747 7901
+ 929 7256
+ 8771 8772
= 8773 7257
+ 51 8771
+ 51 8772
+ 8775 8776
= 8777 7261
imp 8774 8778
imp 2947 8779
+ 2760 7911
+ 2758 7272
+ 8781 8782
= 8783 8
+ 51 8781
+ 51 8782
+ 8785 8786
= 8787 2965
imp 8784 8788
imp 2947 8789
all 8790
+ 2775 7922
+ 2773 7289
+ 8792 8793
= 8794 8
+ 51 8792
+ 51 8793
+ 8796 8797
= 8798 348
imp 8795 8799
imp 2970 8800
all 8801
all 8802
+ 3158 7934
+ 8804 125
= 8805 8
+ 51 8804
+ 8807 2792
= 8808 348
imp 8806 8809
imp 2970 8810
all 8811
all 8812
all 8813
spec 3001 8764 3002
spec 8814 8766 8815
spec 8803 1 8816
spec 8791 7245 8817
spec 8780 0 8818
mp 2947 8819 3008
+ 7894 7244
= 8821 7244
+ 7901 7256
= 8823 7256
+ 58 7901
+ 51 7256
+ 8825 8826
= 8827 7325
imp 8824 8828
imp 2745 8829
+ 7911 7272
= 8831 8
+ 58 7911
+ 51 7272
+ 8833 8834
= 8835 2767
imp 8832 8836
imp 2745 8837
all 8838
+ 7922 7289
= 8840 8
+ 58 7922
+ 51 7289
+ 8842 8843
= 8844 348
imp 8841 8845
imp 2772 8846
all 8847
all 8848
+ 58 7934
+ 8850 2792
= 8851 348
imp 7979 8852
imp 2772 8853
all 8854
all 8855
all 8856
spec 2808 7894 2821
spec 8857 7244 8858
spec 8849 54 8859
spec 8839 7244 8860
spec 8830 8 8861
mp 2745 8862 2827
+ 7588 7243
= 8864 7243
+ 7598 7255
= 8866 7255
+ 7998 7370
= 8868 7370
imp 8867 8869
imp 2947 8870
+ 7611 7271
= 8872 8
+ 8005 7378
= 8874 2965
imp 8873 8875
imp 2947 8876
all 8877
+ 7625 7288
= 8879 8
+ 8013 7387
= 8881 348
imp 8880 8882
imp 2970 8883
all 8884
all 8885
+ 8020 2792
= 8887 348
imp 7736 8888
imp 2970 8889
all 8890
all 8891
all 8892
spec 3001 7588 3002
spec 8893 7243 8894
spec 8886 1 8895
spec 8878 7243 8896
spec 8871 20 8897
mp 2947 8898 3008
+ 7755 7415
= 8900 7415
imp 8037 8901
imp 2830 8902
+ 7762 7423
= 8904 2767
imp 8043 8905
imp 2830 8906
all 8907
+ 7770 7432
= 8909 348
imp 8050 8910
imp 2842 8911
all 8912
all 8913
+ 7779 2850
= 8915 348
imp 7778 8916
imp 2842 8917
all 8918
all 8919
all 8920
spec 2866 7242 2879
spec 8921 7242 8922
spec 8914 54 8923
spec 8908 7242 8924
spec 8903 125 8925
mp 2830 8926 2885
mp 8035 8927 8127
mp 8865 8899 8928
mp 8822 8863 8929
mp 8770 8820 8930
= 125 8767
= 8 8765
+ 2737 8771
= 20 8934
+ 8934 0
= 6718 8936
imp 4146 8937
imp 8935 8938
= 6744 11
imp 4428 8940
imp 612 8941
all 8942
spec 3363 125 3364
spec 8943 8765 8944
spec 8939 8767 8945
= 0 8934
= 8934 0
+ 1 8764
+ 1 8771
= 8950 5
= 8771 0
+ 8 7894
+ 20 7901
= 8954 28
refl 8953
law 8956
subst 8955 7894 1 8235 8957
= 8771 8239
refl 8764
law 8960
subst 8959 2732 8 3102 8961
subst 8952 8953 3098 8958 8962
subst 8952 3098 8 3100 8963
refl 8949
law 8965
subst 8951 8764 8 8964 8966
+ 0 8771
= 8934 8968
refl 8765
law 8970
subst 8969 51 1 3112 8971
subst 8948 8949 3092 8967 8972
subst 8948 3092 8 3093 8973
subst 8947 8765 8 8974 8971
mp 8933 8946 8975
+ 2737 8772
= 0 8977
= 8977 0
+ 1 8766
+ 1 8772
= 8981 5
= 8772 0
+ 1 7244
+ 1 7256
= 8985 5
= 7256 0
+ 1 7243
+ 1 7255
= 8989 5
= 7255 0
+ 125 7242
+ 140 7254
= 8993 141
refl 8992
law 8995
subst 8994 7242 1 8215 8996
= 7255 8219
refl 7243
law 8999
subst 8998 2760 125 4484 9000
subst 8991 8992 4480 8997 9001
subst 8991 4480 125 4482 9002
refl 8988
law 9004
subst 8990 7243 125 9003 9005
+ 0 7255
= 7256 9007
refl 7244
law 9009
subst 9008 929 1 4179 9010
subst 8987 8988 2848 9006 9011
subst 8987 2848 125 4467 9012
refl 8984
law 9014
subst 8986 7244 125 9013 9015
+ 0 7256
= 8772 9017
refl 8766
law 9019
subst 9018 2737 1 2919 9020
subst 8983 8984 2848 9016 9021
subst 8983 2848 125 4467 9022
refl 8980
law 9024
subst 8982 8766 125 9023 9025
+ 0 8772
= 8977 9027
refl 8767
law 9029
subst 9028 51 1 3112 9030
subst 8979 8980 2848 9026 9031
subst 8979 2848 125 4467 9032
subst 8978 8767 125 9033 9030
mp 8932 8976 9034
subst 7565 8768 7246 8931 9035
mp 7561 8763 9036
subst 7237 7247 6810 7560 9037
mp 7210 7236 9038
+ 54 6678
+ 54 6680
= 9041 0
+ 2773 4314
+ 2758 9043
+ 929 9044
+ 2737 9045
+ 51 9046
+ 3628 4795
+ 2787 9048
+ 2773 9049
+ 2758 9050
+ 929 9051
+ 2737 9052
+ 51 9053
+ 9047 9054
+ 9046 9053
= 9056 6814
+ 6819 54
+ 3831 9058
+ 3632 9059
+ 2787 9060
+ 2773 9061
+ 2758 9062
+ 929 9063
+ 6827 1
+ 3646 9065
+ 3632 9066
+ 2787 9067
+ 2773 9068
+ 2758 9069
+ 929 9070
+ 9064 9071
= 9072 6834
+ 51 9064
+ 51 9071
+ 9074 9075
= 9076 6843
imp 9073 9077
imp 2947 9078
+ 6849 54
+ 6819 9080
+ 3831 9081
+ 3632 9082
+ 2787 9083
+ 2773 9084
+ 2758 9085
+ 6857 1
+ 6827 9087
+ 3831 9088
+ 3632 9089
+ 2787 9090
+ 2773 9091
+ 2758 9092
+ 9086 9093
= 9094 8
+ 51 9086
+ 51 9093
+ 9096 9097
= 9098 2965
imp 9095 9099
imp 2947 9100
all 9101
+ 6874 54
+ 6849 9103
+ 6819 9104
+ 3831 9105
+ 3632 9106
+ 2787 9107
+ 2773 9108
+ 6882 1
+ 6857 9110
+ 6819 9111
+ 3831 9112
+ 3632 9113
+ 2787 9114
+ 2773 9115
+ 9109 9116
= 9117 8
+ 51 9109
+ 51 9116
+ 9119 9120
= 9121 348
imp 9118 9122
imp 2970 9123
all 9124
all 9125
+ 6900 54
+ 6874 9127
+ 6849 9128
+ 6819 9129
+ 3831 9130
+ 3632 9131
+ 2787 9132
+ 9133 125
= 9134 8
+ 51 9133
+ 9136 2792
= 9137 348
imp 9135 9138
imp 2970 9139
all 9140
all 9141
all 9142
spec 3001 9046 3002
spec 9143 9053 9144
spec 9126 1 9145
spec 9102 6814 9146
spec 9079 0 9147
mp 2947 9148 3008
+ 9045 9052
= 9150 6813
+ 9063 9070
= 9152 6833
+ 51 9063
+ 51 9070
+ 9154 9155
= 9156 6929
imp 9153 9157
imp 2947 9158
+ 9085 9092
= 9160 8
+ 51 9085
+ 51 9092
+ 9162 9163
= 9164 2965
imp 9161 9165
imp 2947 9166
all 9167
+ 9108 9115
= 9169 8
+ 51 9108
+ 51 9115
+ 9171 9172
= 9173 348
imp 9170 9174
imp 2970 9175
all 9176
all 9177
+ 9132 125
= 9179 8
+ 51 9132
+ 9181 2792
= 9182 348
imp 9180 9183
imp 2970 9184
all 9185
all 9186
all 9187
spec 3001 9045 3002
spec 9188 9052 9189
spec 9178 1 9190
spec 9168 6813 9191
spec 9159 8 9192
mp 2947 9193 3008
+ 9044 9051
= 9195 6812
+ 9062 9069
= 9197 6832
+ 51 9062
+ 51 9069
+ 9199 9200
= 9201 6975
imp 9198 9202
imp 2947 9203
+ 9084 9091
= 9205 8
+ 51 9084
+ 51 9091
+ 9207 9208
= 9209 2965
imp 9206 9210
imp 2947 9211
all 9212
+ 9107 9114
= 9214 8
+ 51 9107
+ 51 9114
+ 9216 9217
= 9218 348
imp 9215 9219
imp 2970 9220
all 9221
all 9222
+ 9131 125
= 9224 8
+ 51 9131
+ 9226 2792
= 9227 348
imp 9225 9228
imp 2970 9229
all 9230
all 9231
all 9232
spec 3001 9044 3002
spec 9233 9051 9234
spec 9223 1 9235
spec 9213 6812 9236
spec 9204 20 9237
mp 2947 9238 3008
+ 9043 9050
= 9240 6811
+ 9061 9068
= 9242 6831
+ 51 9061
+ 51 9068
+ 9244 9245
= 9246 7021
imp 9243 9247
imp 2947 9248
+ 9083 9090
= 9250 8
+ 51 9083
+ 51 9090
+ 9252 9253
= 9254 2965
imp 9251 9255
imp 2947 9256
all 9257
+ 9106 9113
= 9259 8
+ 51 9106
+ 51 9113
+ 9261 9262
= 9263 348
imp 9260 9264
imp 2970 9265
all 9266
all 9267
+ 9130 125
= 9269 8
+ 51 9130
+ 9271 2792
= 9272 348
imp 9270 9273
imp 2970 9274
all 9275
all 9276
all 9277
spec 3001 9043 3002
spec 9278 9050 9279
spec 9268 1 9280
spec 9258 6811 9281
spec 9249 125 9282
mp 2947 9283 3008
+ 4314 9049
= 9285 5555
+ 9060 9067
= 9287 6830
+ 51 9060
+ 51 9067
+ 9289 9290
= 9291 7067
imp 9288 9292
imp 2947 9293
+ 9082 9089
= 9295 8
+ 51 9082
+ 51 9089
+ 9297 9298
= 9299 2965
imp 9296 9300
imp 2947 9301
all 9302
+ 9105 9112
= 9304 8
+ 51 9105
+ 51 9112
+ 9306 9307
= 9308 348
imp 9305 9309
imp 2970 9310
all 9311
all 9312
+ 9129 125
= 9314 8
+ 51 9129
+ 9316 2792
= 9317 348
imp 9315 9318
imp 2970 9319
all 9320
all 9321
all 9322
spec 3001 4314 3002
spec 9323 9049 9324
spec 9313 1 9325
spec 9303 5555 9326
spec 9294 140 9327
mp 2947 9328 3008
+ 4313 9048
= 9330 3648
+ 9059 9066
= 9332 6829
+ 51 9059
+ 51 9066
+ 9334 9335
= 9336 7113
imp 9333 9337
imp 2947 9338
+ 9081 9088
= 9340 8
+ 51 9081
+ 51 9088
+ 9342 9343
= 9344 2965
imp 9341 9345
imp 2947 9346
all 9347
+ 9104 9111
= 9349 8
+ 51 9104
+ 51 9111
+ 9351 9352
= 9353 348
imp 9350 9354
imp 2970 9355
all 9356
all 9357
+ 9128 125
= 9359 8
+ 51 9128
+ 9361 2792
= 9362 348
imp 9360 9363
imp 2970 9364
all 9365
all 9366
all 9367
spec 3001 4313 3002
spec 9368 9048 9369
spec 9358 1 9370
spec 9348 3648 9371
spec 9339 436 9372
mp 2947 9373 3008
+ 4312 4795
= 9375 3647
+ 9058 9065
= 9377 6828
+ 51 9058
+ 58 9065
+ 9379 9380
= 9381 7159
imp 9378 9382
imp 2830 9383
+ 9080 9087
= 9385 8
+ 51 9080
+ 58 9087
+ 9387 9388
= 9389 2767
imp 9386 9390
imp 2830 9391
all 9392
+ 9103 9110
= 9394 8
+ 51 9103
+ 58 9110
+ 9396 9397
= 9398 348
imp 9395 9399
imp 2842 9400
all 9401
all 9402
+ 9127 125
= 9404 8
+ 51 9127
+ 9406 2850
= 9407 348
imp 9405 9408
imp 2842 9409
all 9410
all 9411
all 9412
spec 2866 4312 2879
spec 9413 4795 9414
spec 9403 54 9415
spec 9393 3647 9416
spec 9384 728 9417
mp 2830 9418 2885
spec 3015 1037 3038
mp 2830 9420 2885
mp 2745 9421 2827
mp 9376 9419 9422
mp 9331 9374 9423
mp 9286 9329 9424
mp 9241 9284 9425
mp 9196 9239 9426
mp 9151 9194 9427
mp 9057 9149 9428
= 6678 9054
= 54 9047
+ 2737 9064
= 54 9432
= 6680 0
+ 9432 0
= 9041 9435
imp 9434 9436
imp 9433 9437
= 6703 0
+ 54 6703
= 9440 11
imp 9439 9441
imp 3051 9442
all 9443
spec 3061 6678 3062
spec 9444 9047 9445
spec 9438 9054 9446
= 54 9046
spec 3070 9046 3072
= 54 9045
spec 3076 9045 3082
= 54 9044
spec 4442 9044 4448
= 54 9043
spec 4451 9043 4457
= 54 4314
= 54 4452
imp 3067 9457
+ 3632 0
= 8 9459
imp 117 9460
all 9461
spec 934 140 1453
spec 9462 54 9463
spec 9458 4314 9464
= 54 4313
= 54 9459
imp 3067 9467
+ 3831 0
= 8 9469
imp 117 9470
all 9471
spec 934 436 1453
spec 9472 54 9473
spec 9468 4313 9474
= 54 4312
= 54 9469
imp 3067 9477
+ 6819 0
= 8 9479
imp 117 9480
all 9481
spec 934 728 1453
spec 9482 54 9483
spec 9478 4312 9484
= 54 9479
imp 3067 9486
+ 6849 0
= 8 9488
imp 117 9489
all 9490
spec 934 1037 1453
spec 9491 54 9492
spec 9487 54 9493
mp 3074 9494 3085
mp 9476 9485 9495
mp 9466 9475 9496
mp 9456 9465 9497
mp 9454 9455 9498
mp 9452 9453 9499
mp 9450 9451 9500
mp 9448 9449 9501
mp 9431 9447 9502
+ 2787 3833
+ 2773 9504
+ 2758 9505
+ 929 9506
+ 2737 9507
+ 51 9508
+ 2773 4950
+ 2758 9510
+ 929 9511
+ 2737 9512
+ 51 9513
+ 9509 9514
+ 9508 9513
= 9516 9053
+ 3646 6820
+ 3632 9518
+ 2787 9519
+ 2773 9520
+ 2758 9521
+ 929 9522
+ 3831 9065
+ 3632 9524
+ 2787 9525
+ 2773 9526
+ 2758 9527
+ 929 9528
+ 9523 9529
= 9530 9071
+ 51 9523
+ 51 9529
+ 9532 9533
= 9534 9075
imp 9531 9535
imp 2947 9536
+ 6827 6850
+ 3831 9538
+ 3632 9539
+ 2787 9540
+ 2773 9541
+ 2758 9542
+ 6819 9087
+ 3831 9544
+ 3632 9545
+ 2787 9546
+ 2773 9547
+ 2758 9548
+ 9543 9549
= 9550 8
+ 51 9543
+ 51 9549
+ 9552 9553
= 9554 2965
imp 9551 9555
imp 2947 9556
all 9557
+ 6857 6875
+ 6819 9559
+ 3831 9560
+ 3632 9561
+ 2787 9562
+ 2773 9563
+ 6849 9110
+ 6819 9565
+ 3831 9566
+ 3632 9567
+ 2787 9568
+ 2773 9569
+ 9564 9570
= 9571 8
+ 51 9564
+ 51 9570
+ 9573 9574
= 9575 348
imp 9572 9576
imp 2970 9577
all 9578
all 9579
+ 6882 6901
+ 6849 9581
+ 6819 9582
+ 3831 9583
+ 3632 9584
+ 2787 9585
+ 9586 125
= 9587 8
+ 51 9586
+ 9589 2792
= 9590 348
imp 9588 9591
imp 2970 9592
all 9593
all 9594
all 9595
spec 3001 9508 3002
spec 9596 9513 9597
spec 9580 1 9598
spec 9558 9053 9599
spec 9537 0 9600
mp 2947 9601 3008
+ 9507 9512
= 9603 9052
+ 9522 9528
= 9605 9070
+ 51 9522
+ 51 9528
+ 9607 9608
= 9609 9155
imp 9606 9610
imp 2947 9611
+ 9542 9548
= 9613 8
+ 51 9542
+ 51 9548
+ 9615 9616
= 9617 2965
imp 9614 9618
imp 2947 9619
all 9620
+ 9563 9569
= 9622 8
+ 51 9563
+ 51 9569
+ 9624 9625
= 9626 348
imp 9623 9627
imp 2970 9628
all 9629
all 9630
+ 9585 125
= 9632 8
+ 51 9585
+ 9634 2792
= 9635 348
imp 9633 9636
imp 2970 9637
all 9638
all 9639
all 9640
spec 3001 9507 3002
spec 9641 9512 9642
spec 9631 1 9643
spec 9621 9052 9644
spec 9612 8 9645
mp 2947 9646 3008
+ 9506 9511
= 9648 9051
+ 9521 9527
= 9650 9069
+ 51 9521
+ 51 9527
+ 9652 9653
= 9654 9200
imp 9651 9655
imp 2947 9656
+ 9541 9547
= 9658 8
+ 51 9541
+ 51 9547
+ 9660 9661
= 9662 2965
imp 9659 9663
imp 2947 9664
all 9665
+ 9562 9568
= 9667 8
+ 51 9562
+ 51 9568
+ 9669 9670
= 9671 348
imp 9668 9672
imp 2970 9673
all 9674
all 9675
+ 9584 125
= 9677 8
+ 51 9584
+ 9679 2792
= 9680 348
imp 9678 9681
imp 2970 9682
all 9683
all 9684
all 9685
spec 3001 9506 3002
spec 9686 9511 9687
spec 9676 1 9688
spec 9666 9051 9689
spec 9657 20 9690
mp 2947 9691 3008
+ 9505 9510
= 9693 9050
+ 9520 9526
= 9695 9068
+ 51 9520
+ 51 9526
+ 9697 9698
= 9699 9245
imp 9696 9700
imp 2947 9701
+ 9540 9546
= 9703 8
+ 51 9540
+ 51 9546
+ 9705 9706
= 9707 2965
imp 9704 9708
imp 2947 9709
all 9710
+ 9561 9567
= 9712 8
+ 51 9561
+ 51 9567
+ 9714 9715
= 9716 348
imp 9713 9717
imp 2970 9718
all 9719
all 9720
+ 9583 125
= 9722 8
+ 51 9583
+ 9724 2792
= 9725 348
imp 9723 9726
imp 2970 9727
all 9728
all 9729
all 9730
spec 3001 9505 3002
spec 9731 9510 9732
spec 9721 1 9733
spec 9711 9050 9734
spec 9702 125 9735
mp 2947 9736 3008
+ 9504 4950
= 9738 9049
+ 9519 9525
= 9740 9067
+ 51 9519
+ 51 9525
+ 9742 9743
= 9744 9290
imp 9741 9745
imp 2947 9746
+ 9539 9545
= 9748 8
+ 51 9539
+ 51 9545
+ 9750 9751
= 9752 2965
imp 9749 9753
imp 2947 9754
all 9755
+ 9560 9566
= 9757 8
+ 51 9560
+ 51 9566
+ 9759 9760
= 9761 348
imp 9758 9762
imp 2970 9763
all 9764
all 9765
+ 9582 125
= 9767 8
+ 51 9582
+ 9769 2792
= 9770 348
imp 9768 9771
imp 2970 9772
all 9773
all 9774
all 9775
spec 3001 9504 3002
spec 9776 4950 9777
spec 9766 1 9778
spec 9756 9049 9779
spec 9747 140 9780
mp 2947 9781 3008
+ 3833 4796
= 9783 9048
+ 9518 9524
= 9785 9066
+ 51 9518
+ 51 9524
+ 9787 9788
= 9789 9335
imp 9786 9790
imp 2947 9791
+ 9538 9544
= 9793 8
+ 51 9538
+ 51 9544
+ 9795 9796
= 9797 2965
imp 9794 9798
imp 2947 9799
all 9800
+ 9559 9565
= 9802 8
+ 51 9559
+ 51 9565
+ 9804 9805
= 9806 348
imp 9803 9807
imp 2970 9808
all 9809
all 9810
+ 9581 125
= 9812 8
+ 51 9581
+ 9814 2792
= 9815 348
imp 9813 9816
imp 2970 9817
all 9818
all 9819
all 9820
spec 3001 3833 3002
spec 9821 4796 9822
spec 9811 1 9823
spec 9801 9048 9824
spec 9792 436 9825
mp 2947 9826 3008
+ 3832 4795
= 9828 4795
+ 6820 9065
= 9830 9065
+ 58 6820
+ 51 9065
+ 9832 9833
= 9834 9380
imp 9831 9835
imp 2745 9836
+ 6850 9087
= 9838 8
+ 58 6850
+ 51 9087
+ 9840 9841
= 9842 2767
imp 9839 9843
imp 2745 9844
all 9845
+ 6875 9110
= 9847 8
+ 58 6875
+ 51 9110
+ 9849 9850
= 9851 348
imp 9848 9852
imp 2772 9853
all 9854
all 9855
+ 58 6901
+ 9857 2792
= 9858 348
imp 7184 9859
imp 2772 9860
all 9861
all 9862
all 9863
spec 2808 3832 2821
spec 9864 4795 9865
spec 9856 54 9866
spec 9846 4795 9867
spec 9837 728 9868
mp 2745 9869 2827
spec 5176 1037 5188
mp 2830 9871 2885
mp 2947 9872 3008
mp 9829 9870 9873
mp 9784 9827 9874
mp 9739 9782 9875
mp 9694 9737 9876
mp 9649 9692 9877
mp 9604 9647 9878
mp 9517 9602 9879
= 1037 9514
= 728 9509
+ 2737 9523
= 1037 9883
= 1056 0
+ 9883 0
= 6680 9886
imp 9885 9887
imp 9884 9888
= 1056 8
= 1073 0
= 6703 11
imp 9891 9892
imp 9890 9893
all 9894
= 1073 8
+ 1073 20
= 9897 11
imp 613 9898
imp 9896 9899
all 9900
all 9901
spec 925 728 1453
spec 9902 1037 9903
spec 9895 9509 9904
spec 9889 9514 9905
= 0 9883
= 9883 0
+ 1 728
spec 6 728 1453
+ 1 9508
+ 1 9523
= 9912 5
= 9523 0
+ 1 9507
+ 1 9522
= 9916 5
= 9522 0
+ 1 9506
+ 1 9521
= 9920 5
= 9521 0
+ 1 9505
+ 1 9520
= 9924 5
= 9520 0
+ 1 9504
+ 1 9519
= 9928 5
= 9519 0
+ 1 3833
+ 1 9518
= 9932 5
= 9518 0
+ 728 1
add0 728
law 9936
+ 728 3832
+ 1037 6820
+ 1037 0
= 9939 9940
refl 9938
law 9942
subst 9941 3832 1 8182 9943
= 9518 8186
spec 59 728 1453
refl 3833
law 9947
subst 9945 3628 728 9946 9948
subst 9934 9938 9935 9944 9949
subst 9934 9935 728 9937 9950
refl 9931
law 9952
subst 9933 3833 728 9951 9953
+ 0 9518
= 9519 9955
refl 9504
law 9957
subst 9956 2787 1 8199 9958
subst 9930 9931 9909 9954 9959
subst 9930 9909 728 9910 9960
refl 9927
law 9962
subst 9929 9504 728 9961 9963
+ 0 9519
= 9520 9965
refl 9505
law 9967
subst 9966 2773 1 8210 9968
subst 9926 9927 9909 9964 9969
subst 9926 9909 728 9910 9970
refl 9923
law 9972
subst 9925 9505 728 9971 9973
+ 0 9520
= 9521 9975
refl 9506
law 9977
subst 9976 2758 1 4169 9978
subst 9922 9923 9909 9974 9979
subst 9922 9909 728 9910 9980
refl 9919
law 9982
subst 9921 9506 728 9981 9983
+ 0 9521
= 9522 9985
refl 9507
law 9987
subst 9986 929 1 4179 9988
subst 9918 9919 9909 9984 9989
subst 9918 9909 728 9910 9990
refl 9915
law 9992
subst 9917 9507 728 9991 9993
+ 0 9522
= 9523 9995
refl 9508
law 9997
subst 9996 2737 1 2919 9998
subst 9914 9915 9909 9994 9999
subst 9914 9909 728 9910 10000
refl 9911
law 10002
subst 9913 9508 728 10001 10003
+ 0 9523
= 9883 10005
refl 9509
law 10007
subst 10006 51 1 3112 10008
subst 9908 9911 9909 10004 10009
subst 9908 9909 728 9910 10010
subst 9907 9509 728 10011 10008
mp 9882 9906 10012
+ 2737 9529
= 0 10014
= 10014 0
+ 1 1037
spec 6 1037 1453
+ 1 9513
+ 1 9529
= 10020 5
= 9529 0
+ 1 9512
+ 1 9528
= 10024 5
= 9528 0
+ 1 9511
+ 1 9527
= 10028 5
= 9527 0
+ 1 9510
+ 1 9526
= 10032 5
= 9526 0
+ 1 4950
+ 1 9525
= 10036 5
= 9525 0
+ 1 4796
+ 1 9524
= 10040 5
= 9524 0
+ 1 4795
+ 1 9065
= 10044 5
= 9065 0
+ 1037 1
add0 1037
law 10048
= 9065 2
spec 59 1037 1453
refl 4795
law 10052
subst 10050 3646 1037 10051 10053
subst 10046 10047 1037 10049 10054
refl 10043
law 10056
subst 10045 4795 1037 10055 10057
+ 0 9065
= 9524 10059
refl 4796
law 10061
subst 10060 3632 1 8188 10062
subst 10042 10043 10017 10058 10063
subst 10042 10017 1037 10018 10064
refl 10039
law 10066
subst 10041 4796 1037 10065 10067
+ 0 9524
= 9525 10069
refl 4950
law 10071
subst 10070 2787 1 8199 10072
subst 10038 10039 10017 10068 10073
subst 10038 10017 1037 10018 10074
refl 10035
law 10076
subst 10037 4950 1037 10075 10077
+ 0 9525
= 9526 10079
refl 9510
law 10081
subst 10080 2773 1 8210 10082
subst 10034 10035 10017 10078 10083
subst 10034 10017 1037 10018 10084
refl 10031
law 10086
subst 10033 9510 1037 10085 10087
+ 0 9526
= 9527 10089
refl 9511
law 10091
subst 10090 2758 1 4169 10092
subst 10030 10031 10017 10088 10093
subst 10030 10017 1037 10018 10094
refl 10027
law 10096
subst 10029 9511 1037 10095 10097
+ 0 9527
= 9528 10099
refl 9512
law 10101
subst 10100 929 1 4179 10102
subst 10026 10027 10017 10098 10103
subst 10026 10017 1037 10018 10104
refl 10023
law 10106
subst 10025 9512 1037 10105 10107
+ 0 9528
= 9529 10109
refl 9513
law 10111
subst 10110 2737 1 2919 10112
subst 10022 10023 10017 10108 10113
subst 10022 10017 1037 10018 10114
refl 10019
law 10116
subst 10021 9513 1037 10115 10117
+ 0 9529
= 10014 10119
refl 9514
law 10121
subst 10120 51 1 3112 10122
subst 10016 10019 10017 10118 10123
subst 10016 10017 1037 10018 10124
subst 10015 9514 1037 10125 10122
mp 9881 10013 10126
subst 9434 9515 9054 9880 10127
mp 9430 9503 10128
subst 9042 9055 6815 9429 10129
spec 927 6678 1453
subst 7213 9040 6815 10130 10131
mp 7209 9039 10132
subst 6805 6816 6803 7208 10133
refl 6789
law 10135
subst 6804 6789 6803 10134 10136
+ 51 7895
+ 6803 10138
+ 6802 7895
= 10140 6802
+ 6840 7902
= 10142 6840
+ 51 7902
+ 6845 10144
= 10145 6845
imp 10143 10146
imp 2745 10147
+ 3646 6859
+ 3628 10149
+ 3158 10150
+ 2775 10151
+ 2760 10152
+ 10153 7912
= 10154 8
+ 58 10153
+ 51 7912
+ 10156 10157
= 10158 2767
imp 10155 10159
imp 2745 10160
all 10161
+ 6827 6884
+ 3646 10163
+ 3628 10164
+ 3158 10165
+ 2775 10166
+ 10167 7923
= 10168 8
+ 58 10167
+ 51 7923
+ 10170 10171
= 10172 348
imp 10169 10173
imp 2772 10174
all 10175
all 10176
* 54 1106
+ 10178 54
+ 6882 10179
+ 6857 10180
+ 6827 10181
+ 3646 10182
+ 3628 10183
+ 3158 10184
+ 10185 125
= 10186 8
+ 58 10185
+ 10188 2792
= 10189 348
imp 10187 10190
imp 2772 10191
all 10192
all 10193
all 10194
spec 2808 6802 2821
spec 10195 7895 10196
spec 10177 54 10197
spec 10162 6802 10198
spec 10148 0 10199
mp 2745 10200 2827
+ 6801 7894
= 10202 6801
+ 6839 7901
= 10204 6839
+ 6931 7956
= 10206 6931
imp 10205 10207
imp 2745 10208
+ 10152 7911
= 10210 8
+ 58 10152
+ 10212 7963
= 10213 2767
imp 10211 10214
imp 2745 10215
all 10216
+ 10166 7922
= 10218 8
+ 58 10166
+ 10220 7971
= 10221 348
imp 10219 10222
imp 2772 10223
all 10224
all 10225
+ 10184 125
= 10227 8
+ 58 10184
+ 10229 2792
= 10230 348
imp 10228 10231
imp 2772 10232
all 10233
all 10234
all 10235
spec 2808 6801 2821
spec 10236 7894 10237
spec 10226 54 10238
spec 10217 6801 10239
spec 10209 8 10240
mp 2745 10241 2827
+ 6800 7588
= 10243 6800
+ 6838 7598
= 10245 6838
+ 6977 7998
= 10247 6977
imp 10246 10248
imp 2745 10249
+ 10151 7611
= 10251 8
+ 58 10151
+ 10253 8005
= 10254 2767
imp 10252 10255
imp 2745 10256
all 10257
+ 10165 7625
= 10259 8
+ 58 10165
+ 10261 8013
= 10262 348
imp 10260 10263
imp 2772 10264
all 10265
all 10266
+ 10183 125
= 10268 8
+ 58 10183
+ 10270 2792
= 10271 348
imp 10269 10272
imp 2772 10273
all 10274
all 10275
all 10276
spec 2808 6800 2821
spec 10277 7588 10278
spec 10267 54 10279
spec 10258 6800 10280
spec 10250 20 10281
mp 2745 10282 2827
+ 6799 7242
= 10284 6799
+ 6837 7254
= 10286 6837
+ 7023 7755
= 10288 7023
imp 10287 10289
imp 2745 10290
+ 10150 7270
= 10292 8
+ 58 10150
+ 10294 7762
= 10295 2767
imp 10293 10296
imp 2745 10297
all 10298
+ 10164 7287
= 10300 8
+ 58 10164
+ 10302 7770
= 10303 348
imp 10301 10304
imp 2772 10305
all 10306
all 10307
+ 10182 125
= 10309 8
+ 58 10182
+ 10311 2792
= 10312 348
imp 10310 10313
imp 2772 10314
all 10315
all 10316
all 10317
spec 2808 6799 2821
spec 10318 7242 10319
spec 10308 54 10320
spec 10299 6799 10321
spec 10291 125 10322
mp 2745 10323 2827
+ 3649 5083
= 10325 3649
+ 6836 7253
= 10327 6836
+ 7069 7457
= 10329 7069
imp 10328 10330
imp 2745 10331
+ 10149 7269
= 10333 8
+ 58 10149
+ 10335 7464
= 10336 2767
imp 10334 10337
imp 2745 10338
all 10339
+ 10163 7286
= 10341 8
+ 58 10163
+ 10343 7472
= 10344 348
imp 10342 10345
imp 2772 10346
all 10347
all 10348
+ 10181 125
= 10350 8
+ 58 10181
+ 10352 2792
= 10353 348
imp 10351 10354
imp 2772 10355
all 10356
all 10357
all 10358
spec 2808 3649 2821
spec 10359 5083 10360
spec 10349 54 10361
spec 10340 3649 10362
spec 10332 140 10363
mp 2745 10364 2827
+ 3648 4008
= 10366 3648
+ 6829 6821
= 10368 6829
+ 7115 7488
= 10370 7115
imp 10369 10371
imp 2745 10372
+ 6859 6851
= 10374 8
+ 58 6859
+ 10376 7495
= 10377 2767
imp 10375 10378
imp 2745 10379
all 10380
+ 6884 6876
= 10382 8
+ 58 6884
+ 10384 7503
= 10385 348
imp 10383 10386
imp 2772 10387
all 10388
all 10389
+ 10180 125
= 10391 8
+ 58 10180
+ 10393 2792
= 10394 348
imp 10392 10395
imp 2772 10396
all 10397
all 10398
all 10399
spec 2808 3648 2821
spec 10400 4008 10401
spec 10390 54 10402
spec 10381 3648 10403
spec 10373 436 10404
mp 2745 10405 2827
+ 3647 3832
= 10407 3647
+ 6828 6820
= 10409 6828
+ 7159 7158
= 10411 7159
imp 10410 10412
imp 2745 10413
+ 6858 6850
= 10415 8
+ 7167 7166
= 10417 2767
imp 10416 10418
imp 2745 10419
all 10420
+ 6883 6875
= 10422 8
+ 7176 7175
= 10424 348
imp 10423 10425
imp 2772 10426
all 10427
all 10428
+ 10179 125
= 10430 8
+ 58 10179
+ 10432 2792
= 10433 348
imp 10431 10434
imp 2772 10435
all 10436
all 10437
all 10438
spec 2808 3647 2821
spec 10439 3832 10440
spec 10429 54 10441
spec 10421 3647 10442
spec 10414 728 10443
mp 2745 10444 2827
spec 3179 1037 3199
mp 2745 10446 2827
mp 2745 10447 2827
mp 10408 10445 10448
mp 10367 10406 10449
mp 10326 10365 10450
mp 10285 10324 10451
mp 10244 10283 10452
mp 10203 10242 10453
mp 10141 10201 10454
= 1 10138
= 6790 6803
+ 2732 6840
= 6722 10458
+ 10458 0
= 6797 10460
imp 3208 10461
imp 10459 10462
= 6748 8
+ 6748 1
= 10465 11
imp 3208 10466
imp 10464 10467
all 10468
= 6773 8
+ 6773 20
= 10471 11
imp 613 10472
imp 10470 10473
all 10474
all 10475
spec 925 6790 1453
spec 10476 1 10477
spec 10469 6803 10478
spec 10463 10138 10479
= 6722 0
+ 54 6730
+ 54 6721
= 10483 0
+ 3158 9048
+ 2775 10485
+ 2760 10486
+ 2747 10487
+ 2732 10488
+ 58 10489
+ 9047 10490
+ 9046 10489
= 10492 6802
+ 3628 9066
+ 3158 10494
+ 2775 10495
+ 2760 10496
+ 2747 10497
+ 9064 10498
= 10499 6840
+ 58 10498
+ 9074 10501
= 10502 6845
imp 10500 10503
imp 2830 10504
+ 3646 9088
+ 3628 10506
+ 3158 10507
+ 2775 10508
+ 2760 10509
+ 9086 10510
= 10511 8
+ 58 10510
+ 9096 10513
= 10514 2767
imp 10512 10515
imp 2830 10516
all 10517
+ 6827 9111
+ 3646 10519
+ 3628 10520
+ 3158 10521
+ 2775 10522
+ 9109 10523
= 10524 8
+ 58 10523
+ 9119 10526
= 10527 348
imp 10525 10528
imp 2842 10529
all 10530
all 10531
+ 9136 2850
= 10533 348
imp 9135 10534
imp 2842 10535
all 10536
all 10537
all 10538
spec 2866 9046 2879
spec 10539 10489 10540
spec 10532 54 10541
spec 10518 6802 10542
spec 10505 0 10543
mp 2830 10544 2885
+ 9045 10488
= 10546 6801
+ 9063 10497
= 10548 6839
+ 58 10497
+ 9154 10550
= 10551 6931
imp 10549 10552
imp 2830 10553
+ 9085 10509
= 10555 8
+ 58 10509
+ 9162 10557
= 10558 2767
imp 10556 10559
imp 2830 10560
all 10561
+ 9108 10522
= 10563 8
+ 58 10522
+ 9171 10565
= 10566 348
imp 10564 10567
imp 2842 10568
all 10569
all 10570
+ 9181 2850
= 10572 348
imp 9180 10573
imp 2842 10574
all 10575
all 10576
all 10577
spec 2866 9045 2879
spec 10578 10488 10579
spec 10571 54 10580
spec 10562 6801 10581
spec 10554 8 10582
mp 2830 10583 2885
+ 9044 10487
= 10585 6800
+ 9062 10496
= 10587 6838
+ 58 10496
+ 9199 10589
= 10590 6977
imp 10588 10591
imp 2830 10592
+ 9084 10508
= 10594 8
+ 58 10508
+ 9207 10596
= 10597 2767
imp 10595 10598
imp 2830 10599
all 10600
+ 9107 10521
= 10602 8
+ 58 10521
+ 9216 10604
= 10605 348
imp 10603 10606
imp 2842 10607
all 10608
all 10609
+ 9226 2850
= 10611 348
imp 9225 10612
imp 2842 10613
all 10614
all 10615
all 10616
spec 2866 9044 2879
spec 10617 10487 10618
spec 10610 54 10619
spec 10601 6800 10620
spec 10593 20 10621
mp 2830 10622 2885
+ 9043 10486
= 10624 6799
+ 9061 10495
= 10626 6837
+ 58 10495
+ 9244 10628
= 10629 7023
imp 10627 10630
imp 2830 10631
+ 9083 10507
= 10633 8
+ 58 10507
+ 9252 10635
= 10636 2767
imp 10634 10637
imp 2830 10638
all 10639
+ 9106 10520
= 10641 8
+ 58 10520
+ 9261 10643
= 10644 348
imp 10642 10645
imp 2842 10646
all 10647
all 10648
+ 9271 2850
= 10650 348
imp 9270 10651
imp 2842 10652
all 10653
all 10654
all 10655
spec 2866 9043 2879
spec 10656 10486 10657
spec 10649 54 10658
spec 10640 6799 10659
spec 10632 125 10660
mp 2830 10661 2885
+ 4314 10485
= 10663 3649
+ 9060 10494
= 10665 6836
+ 58 10494
+ 9289 10667
= 10668 7069
imp 10666 10669
imp 2830 10670
+ 9082 10506
= 10672 8
+ 58 10506
+ 9297 10674
= 10675 2767
imp 10673 10676
imp 2830 10677
all 10678
+ 9105 10519
= 10680 8
+ 58 10519
+ 9306 10682
= 10683 348
imp 10681 10684
imp 2842 10685
all 10686
all 10687
+ 9316 2850
= 10689 348
imp 9315 10690
imp 2842 10691
all 10692
all 10693
all 10694
spec 2866 4314 2879
spec 10695 10485 10696
spec 10688 54 10697
spec 10679 3649 10698
spec 10671 140 10699
mp 2830 10700 2885
+ 58 9066
+ 9334 10702
= 10703 7115
imp 9333 10704
imp 2830 10705
+ 58 9088
+ 9342 10707
= 10708 2767
imp 9341 10709
imp 2830 10710
all 10711
+ 58 9111
+ 9351 10713
= 10714 348
imp 9350 10715
imp 2842 10716
all 10717
all 10718
+ 9361 2850
= 10720 348
imp 9360 10721
imp 2842 10722
all 10723
all 10724
all 10725
spec 2866 4313 2879
spec 10726 9048 10727
spec 10719 54 10728
spec 10712 3648 10729
spec 10706 436 10730
mp 2830 10731 2885
mp 9331 10732 9423
mp 10664 10701 10733
mp 10625 10662 10734
mp 10586 10623 10735
mp 10547 10584 10736
mp 10493 10545 10737
= 6730 10490
= 6721 0
= 10483 9435
imp 10740 10741
imp 9433 10742
= 6747 0
+ 54 6747
= 10745 11
imp 10744 10746
imp 3051 10747
all 10748
spec 3061 6730 3062
spec 10749 9047 10750
spec 10743 10490 10751
mp 9431 10752 9502
+ 2760 9050
+ 2747 10754
+ 2732 10755
+ 58 10756
+ 10757 7594
+ 10756 7593
= 10759 10489
+ 2775 9068
+ 2760 10761
+ 2747 10762
+ 10763 7602
= 10764 10498
+ 58 10763
+ 10766 7606
= 10767 10501
imp 10765 10768
imp 2745 10769
+ 3158 9090
+ 2775 10771
+ 2760 10772
+ 10773 7615
= 10774 8
+ 58 10773
+ 10776 7619
= 10777 2767
imp 10775 10778
imp 2745 10779
all 10780
+ 3628 9113
+ 3158 10782
+ 2775 10783
+ 10784 7629
= 10785 8
+ 58 10784
+ 10787 7633
= 10788 348
imp 10786 10789
imp 2772 10790
all 10791
all 10792
+ 10178 1
+ 6882 10794
+ 6849 10795
+ 6819 10796
+ 3646 10797
+ 3628 10798
+ 3158 10799
+ 10800 125
= 10801 8
+ 58 10800
+ 10803 2792
= 10804 348
imp 10802 10805
imp 2772 10806
all 10807
all 10808
all 10809
spec 2808 10756 2821
spec 10810 7593 10811
spec 10793 54 10812
spec 10781 10489 10813
spec 10770 0 10814
mp 2745 10815 2827
+ 10755 7592
= 10817 10488
+ 10762 7601
= 10819 10497
+ 58 10762
+ 10821 7666
= 10822 10550
imp 10820 10823
imp 2745 10824
+ 10772 7614
= 10826 8
+ 58 10772
+ 10828 7674
= 10829 2767
imp 10827 10830
imp 2745 10831
all 10832
+ 10783 7628
= 10834 8
+ 58 10783
+ 10836 7683
= 10837 348
imp 10835 10838
imp 2772 10839
all 10840
all 10841
+ 10799 125
= 10843 8
+ 58 10799
+ 10845 2792
= 10846 348
imp 10844 10847
imp 2772 10848
all 10849
all 10850
all 10851
spec 2808 10755 2821
spec 10852 7592 10853
spec 10842 54 10854
spec 10833 10488 10855
spec 10825 8 10856
mp 2745 10857 2827
+ 10754 7238
= 10859 10487
+ 10761 7250
= 10861 10496
+ 58 10761
+ 10863 7711
= 10864 10589
imp 10862 10865
imp 2745 10866
+ 10771 7266
= 10868 8
+ 58 10771
+ 10870 7719
= 10871 2767
imp 10869 10872
imp 2745 10873
all 10874
+ 10782 7283
= 10876 8
+ 58 10782
+ 10878 7728
= 10879 348
imp 10877 10880
imp 2772 10881
all 10882
all 10883
+ 10798 125
= 10885 8
+ 58 10798
+ 10887 2792
= 10888 348
imp 10886 10889
imp 2772 10890
all 10891
all 10892
all 10893
spec 2808 10754 2821
spec 10894 7238 10895
spec 10884 54 10896
spec 10875 10487 10897
spec 10867 20 10898
mp 2745 10899 2827
+ 9050 6806
= 10901 10486
+ 9068 6823
= 10903 10495
+ 58 9068
+ 10905 7414
= 10906 10628
imp 10904 10907
imp 2745 10908
+ 9090 6853
= 10910 8
+ 58 9090
+ 10912 7422
= 10913 2767
imp 10911 10914
imp 2745 10915
all 10916
+ 9113 6878
= 10918 8
+ 58 9113
+ 10920 7431
= 10921 348
imp 10919 10922
imp 2772 10923
all 10924
all 10925
+ 10797 125
= 10927 8
+ 58 10797
+ 10929 2792
= 10930 348
imp 10928 10931
imp 2772 10932
all 10933
all 10934
all 10935
spec 2808 9050 2821
spec 10936 6806 10937
spec 10926 54 10938
spec 10917 10486 10939
spec 10909 125 10940
mp 2745 10941 2827
+ 9049 4009
= 10943 10485
+ 9067 6822
= 10945 10494
+ 9290 7066
= 10947 10667
imp 10946 10948
imp 2830 10949
+ 9089 6852
= 10951 8
+ 9298 7075
= 10953 2767
imp 10952 10954
imp 2830 10955
all 10956
+ 9112 6877
= 10958 8
+ 9307 7084
= 10960 348
imp 10959 10961
imp 2842 10962
all 10963
all 10964
+ 10796 125
= 10966 8
+ 51 10796
+ 10968 2850
= 10969 348
imp 10967 10970
imp 2842 10971
all 10972
all 10973
all 10974
spec 2866 9049 2879
spec 10975 4009 10976
spec 10965 54 10977
spec 10957 10485 10978
spec 10950 140 10979
mp 2830 10980 2885
+ 9048 4008
= 10982 9048
+ 9066 6821
= 10984 9066
+ 9335 7112
= 10986 10702
imp 10985 10987
imp 2830 10988
+ 9088 6851
= 10990 8
+ 9343 7121
= 10992 2767
imp 10991 10993
imp 2830 10994
all 10995
+ 9111 6876
= 10997 8
+ 9352 7130
= 10999 348
imp 10998 11000
imp 2842 11001
all 11002
all 11003
+ 10795 125
= 11005 8
+ 51 10795
+ 11007 2850
= 11008 348
imp 11006 11009
imp 2842 11010
all 11011
all 11012
all 11013
spec 2866 9048 2879
spec 11014 4008 11015
spec 11004 54 11016
spec 10996 9048 11017
spec 10989 436 11018
mp 2830 11019 2885
+ 4795 3832
= 11021 4795
+ 9065 6820
= 11023 9065
+ 9380 7158
= 11025 9380
imp 11024 11026
imp 2745 11027
+ 9087 6850
= 11029 8
+ 9388 7166
= 11031 2767
imp 11030 11032
imp 2745 11033
all 11034
+ 9110 6875
= 11036 8
+ 9397 7175
= 11038 348
imp 11037 11039
imp 2772 11040
all 11041
all 11042
+ 10794 125
= 11044 8
+ 58 10794
+ 11046 2792
= 11047 348
imp 11045 11048
imp 2772 11049
all 11050
all 11051
all 11052
spec 2808 4795 2821
spec 11053 3832 11054
spec 11043 54 11055
spec 11035 4795 11056
spec 11028 728 11057
mp 2745 11058 2827
spec 3327 1037 3348
mp 2745 11060 2827
mp 2947 11061 3008
mp 11022 11059 11062
mp 10983 11020 11063
mp 10944 10981 11064
mp 10902 10942 11065
mp 10860 10900 11066
mp 10818 10858 11067
mp 10760 10816 11068
= 6729 10757
+ 2732 10763
= 6720 11071
+ 11071 0
= 6721 11073
imp 7871 11074
imp 11072 11075
= 6746 8
= 6747 11
imp 7877 11078
imp 11077 11079
all 11080
= 6771 8
+ 6771 20
= 11083 11
imp 613 11084
imp 11082 11085
all 11086
all 11087
spec 925 6729 1453
spec 11088 3769 11089
spec 11081 10757 11090
spec 11076 7594 11091
= 6720 0
+ 2747 7243
+ 2732 11094
+ 58 11095
+ 11096 9054
+ 11095 9053
= 11098 10756
+ 2760 7255
+ 2747 11100
+ 11101 9071
= 11102 10763
+ 58 11101
+ 11104 9075
= 11105 10766
imp 11103 11106
imp 2745 11107
+ 2775 7271
+ 2760 11109
+ 11110 9093
= 11111 8
+ 58 11110
+ 11113 9097
= 11114 2767
imp 11112 11115
imp 2745 11116
all 11117
+ 3158 7288
+ 2775 11119
+ 11120 9116
= 11121 8
+ 58 11120
+ 11123 9120
= 11124 348
imp 11122 11125
imp 2772 11126
all 11127
all 11128
+ 3646 7641
+ 3628 11130
+ 3158 11131
+ 11132 125
= 11133 8
+ 58 11132
+ 11135 2792
= 11136 348
imp 11134 11137
imp 2772 11138
all 11139
all 11140
all 11141
spec 2808 11095 2821
spec 11142 9053 11143
spec 11129 54 11144
spec 11118 10756 11145
spec 11108 0 11146
mp 2745 11147 2827
+ 11094 9052
= 11149 10755
+ 11100 9070
= 11151 10762
+ 58 11100
+ 11153 9155
= 11154 10821
imp 11152 11155
imp 2745 11156
+ 11109 9092
= 11158 8
+ 58 11109
+ 11160 9163
= 11161 2767
imp 11159 11162
imp 2745 11163
all 11164
+ 11119 9115
= 11166 8
+ 58 11119
+ 11168 9172
= 11169 348
imp 11167 11170
imp 2772 11171
all 11172
all 11173
+ 11131 125
= 11175 8
+ 58 11131
+ 11177 2792
= 11178 348
imp 11176 11179
imp 2772 11180
all 11181
all 11182
all 11183
spec 2808 11094 2821
spec 11184 9052 11185
spec 11174 54 11186
spec 11165 10755 11187
spec 11157 8 11188
mp 2745 11189 2827
+ 7243 9051
= 11191 10754
+ 7255 9069
= 11193 10761
+ 58 7255
+ 11195 9200
= 11196 10863
imp 11194 11197
imp 2745 11198
+ 7271 9091
= 11200 8
+ 58 7271
+ 11202 9208
= 11203 2767
imp 11201 11204
imp 2745 11205
all 11206
+ 7288 9114
= 11208 8
+ 58 7288
+ 11210 9217
= 11211 348
imp 11209 11212
imp 2772 11213
all 11214
all 11215
+ 11130 125
= 11217 8
+ 58 11130
+ 11219 2792
= 11220 348
imp 11218 11221
imp 2772 11222
all 11223
all 11224
all 11225
spec 2808 7243 2821
spec 11226 9051 11227
spec 11216 54 11228
spec 11207 10754 11229
spec 11199 20 11230
mp 2745 11231 2827
+ 7242 9050
= 11233 9050
+ 7254 9068
= 11235 9068
+ 7415 9245
= 11237 10905
imp 11236 11238
imp 2745 11239
+ 7270 9090
= 11241 8
+ 7423 9253
= 11243 2767
imp 11242 11244
imp 2745 11245
all 11246
+ 7287 9113
= 11248 8
+ 7432 9262
= 11250 348
imp 11249 11251
imp 2772 11252
all 11253
all 11254
+ 58 7641
+ 11256 2792
= 11257 348
imp 7778 11258
imp 2772 11259
all 11260
all 11261
all 11262
spec 2808 7242 2821
spec 11263 9050 11264
spec 11255 54 11265
spec 11247 9050 11266
spec 11240 125 11267
mp 2745 11268 2827
+ 5083 9049
= 11270 9049
+ 7253 9067
= 11272 9067
+ 7457 9290
= 11274 9290
imp 11273 11275
imp 2947 11276
+ 7269 9089
= 11278 8
+ 7464 9298
= 11280 2965
imp 11279 11281
imp 2947 11282
all 11283
+ 7286 9112
= 11285 8
+ 7472 9307
= 11287 348
imp 11286 11288
imp 2970 11289
all 11290
all 11291
spec 8091 9049 8092
spec 11292 1 11293
spec 11284 9049 11294
spec 11277 140 11295
mp 2947 11296 3008
+ 4008 9048
= 11298 9048
+ 6821 9066
= 11300 9066
+ 7488 9335
= 11302 9335
imp 11301 11303
imp 2947 11304
+ 6851 9088
= 11306 8
+ 7495 9343
= 11308 2965
imp 11307 11309
imp 2947 11310
all 11311
+ 6876 9111
= 11313 8
+ 7503 9352
= 11315 348
imp 11314 11316
imp 2970 11317
all 11318
all 11319
spec 8119 9048 8120
spec 11320 1 11321
spec 11312 9048 11322
spec 11305 436 11323
mp 2947 11324 3008
+ 7158 9380
= 11326 9380
imp 9831 11327
imp 2830 11328
+ 7166 9388
= 11330 2767
imp 9839 11331
imp 2830 11332
all 11333
+ 7175 9397
= 11335 348
imp 9848 11336
imp 2842 11337
all 11338
all 11339
spec 7192 4795 7193
spec 11340 54 11341
spec 11334 4795 11342
spec 11329 728 11343
mp 2830 11344 2885
mp 9829 11345 9873
mp 11299 11325 11346
mp 11271 11297 11347
mp 11234 11269 11348
mp 11192 11232 11349
mp 11150 11190 11350
mp 11099 11148 11351
= 6728 11096
+ 2732 11101
= 6719 11354
+ 11354 0
= 6720 11356
imp 9434 11357
imp 11355 11358
= 6745 8
= 6746 11
imp 9439 11361
imp 11360 11362
all 11363
= 6769 8
+ 6769 20
= 11366 11
imp 613 11367
imp 11365 11368
all 11369
all 11370
spec 925 6728 1453
spec 11371 6678 11372
spec 11364 11096 11373
spec 11359 9054 11374
= 6719 0
+ 7246 7591
+ 7245 7590
= 11378 11095
+ 7257 7600
= 11380 11101
+ 7261 7605
= 11382 11104
imp 11381 11383
imp 2830 11384
+ 7273 7613
= 11386 8
+ 7277 7618
= 11388 2767
imp 11387 11389
imp 2830 11390
all 11391
+ 7290 7627
= 11393 8
+ 7294 7632
= 11395 348
imp 11394 11396
imp 2842 11397
all 11398
all 11399
+ 3632 11130
+ 3158 11401
+ 11402 125
= 11403 8
+ 51 11402
+ 11405 2850
= 11406 348
imp 11404 11407
imp 2842 11408
all 11409
all 11410
all 11411
spec 2866 7245 2879
spec 11412 7590 11413
spec 11400 54 11414
spec 11392 11095 11415
spec 11385 0 11416
mp 2830 11417 2885
+ 7244 7589
= 11419 11094
+ 7256 7599
= 11421 11100
+ 7325 7665
= 11423 11153
imp 11422 11424
imp 2745 11425
+ 7272 7612
= 11427 8
+ 7333 7673
= 11429 2767
imp 11428 11430
imp 2745 11431
all 11432
+ 7289 7626
= 11434 8
+ 7342 7682
= 11436 348
imp 11435 11437
imp 2772 11438
all 11439
all 11440
+ 11401 125
= 11442 8
+ 58 11401
+ 11444 2792
= 11445 348
imp 11443 11446
imp 2772 11447
all 11448
all 11449
all 11450
spec 2808 7244 2821
spec 11451 7589 11452
spec 11441 54 11453
spec 11433 11094 11454
spec 11426 8 11455
mp 2745 11456 2827
+ 7243 7588
= 11458 7243
+ 7255 7598
= 11460 7255
+ 7370 7710
= 11462 11195
imp 11461 11463
imp 2830 11464
+ 7271 7611
= 11466 8
+ 7378 7718
= 11468 2767
imp 11467 11469
imp 2830 11470
all 11471
+ 7288 7625
= 11473 8
+ 7387 7727
= 11475 348
imp 11474 11476
imp 2842 11477
all 11478
all 11479
+ 51 11130
+ 11481 2850
= 11482 348
imp 11218 11483
imp 2842 11484
all 11485
all 11486
all 11487
spec 2866 7243 2879
spec 11488 7588 11489
spec 11480 54 11490
spec 11472 7243 11491
spec 11465 20 11492
mp 2830 11493 2885
+ 7415 7755
= 11495 7415
imp 8037 11496
imp 2745 11497
+ 7423 7762
= 11499 2767
imp 8043 11500
imp 2745 11501
all 11502
+ 7432 7770
= 11504 348
imp 8050 11505
imp 2772 11506
all 11507
all 11508
spec 11263 7242 11264
spec 11509 54 11510
spec 11503 7242 11511
spec 11498 125 11512
mp 2745 11513 2827
mp 8035 11514 8127
mp 11459 11494 11515
mp 11420 11457 11516
mp 11379 11418 11517
+ 2737 7257
= 6718 11519
+ 11519 0
= 6719 11521
imp 7893 11522
imp 11520 11523
= 6745 11
imp 7565 11525
imp 7882 11526
all 11527
= 6768 8
+ 6768 20
= 11530 11
imp 613 11531
imp 11529 11532
all 11533
all 11534
spec 925 6579 1453
spec 11535 45 11536
spec 11528 7246 11537
spec 11524 7591 11538
mp 7561 11539 9036
mp 7868 11540 8303
subst 11376 11377 11096 11518 11541
mp 11353 11375 11542
mp 9430 11543 10128
subst 11093 11097 10757 11352 11544
mp 11070 11092 11545
mp 7867 11546 8760
subst 10740 10758 10490 11069 11547
mp 10739 10753 11548
subst 10484 10491 6803 10738 11549
spec 927 6730 1453
subst 10481 10482 6803 11550 11551
mp 10457 10480 11552
= 1 7895
spec 3378 7895 3379
= 1 7894
spec 3383 7894 3384
= 1 7588
spec 5227 7588 5228
= 1 7242
spec 5231 7242 5232
= 1 5083
= 1 4452
imp 3208 11563
spec 9462 1 9463
spec 11564 5083 11565
= 1 4008
= 1 9459
imp 3208 11568
spec 9472 1 9473
spec 11569 4008 11570
= 1 3832
= 1 9469
imp 3208 11573
spec 9482 1 9483
spec 11574 3832 11575
= 1 9479
imp 3208 11577
spec 9491 1 9492
spec 11578 1 11579
mp 3381 11580 3387
mp 11572 11576 11581
mp 11567 11571 11582
mp 11562 11566 11583
mp 11560 11561 11584
mp 11558 11559 11585
mp 11556 11557 11586
mp 11554 11555 11587
mp 10456 11553 11588
subst 6798 10139 6803 10455 11589
subst 6798 6803 6789 10137 11590
mp 6795 6796 11591
intro 11592
mp 6743 6793 11593
+ 6733 0
= 11595 6720
imp 11596 92
all 11597
imp 11598 92
+ 6751 0
= 11600 6746
imp 11601 92
all 11602
imp 11603 92
+ 6746 8
= 6757 11605
imp 11606 92
all 11607
imp 11608 92
imp 6709 11609
imp 11604 11610
+ 7225 0
= 11612 6771
imp 11613 92
all 11614
imp 11615 92
+ 7227 0
+ 6771 8
= 11617 11618
imp 11619 92
all 11620
imp 11621 92
imp 121 11622
imp 11616 11623
all 11624
+ 6768 6703
+ 436 1037
+ 11626 11627
+ 11628 0
= 11629 125
imp 11630 92
all 11631
imp 11632 92
+ 11628 20
+ 11634 0
= 11635 148
imp 11636 92
all 11637
imp 11638 92
imp 121 11639
imp 11633 11640
all 11641
all 11642
spec 157 6787 1453
spec 11643 6729 11644
spec 11625 6788 11645
spec 11611 3769 11646
+ 6718 0
= 11648 6680
imp 11649 92
all 11650
imp 11651 92
+ 6732 0
= 11653 6719
imp 11654 92
all 11655
imp 11656 92
+ 6750 0
= 11658 6745
imp 11659 92
all 11660
imp 11661 92
+ 6744 0
= 11663 8
imp 11664 92
all 11665
imp 11666 92
+ 6745 8
= 11600 11668
imp 11669 92
all 11670
imp 11671 92
imp 11667 11672
imp 11662 11673
+ 7224 0
= 11675 6769
imp 11676 92
all 11677
imp 11678 92
+ 7577 0
+ 6769 8
= 11680 11681
imp 11682 92
all 11683
imp 11684 92
imp 121 11685
imp 11679 11686
all 11687
+ 11626 0
= 11689 125
imp 11690 92
all 11691
imp 11692 92
+ 11626 20
+ 11694 0
= 11695 148
imp 11696 92
all 11697
imp 11698 92
imp 121 11699
imp 11693 11700
all 11701
all 11702
spec 157 6786 1453
spec 11703 6728 11704
spec 11688 6579 11705
spec 11674 6678 11706
= 5328 6579
imp 11708 92
all 11709
imp 11710 92
+ 6579 0
= 11712 6718
imp 11713 92
all 11714
imp 11715 92
= 11648 6744
imp 11717 92
all 11718
imp 11719 92
+ 6678 0
= 11721 8
imp 11722 92
all 11723
imp 11724 92
+ 6744 8
= 11658 11726
imp 11727 92
all 11728
imp 11729 92
imp 11725 11730
imp 11720 11731
= 11663 6768
imp 11733 92
all 11734
imp 11735 92
+ 7883 0
+ 6768 8
= 11737 11738
imp 11739 92
all 11740
imp 11741 92
imp 121 11742
imp 11736 11743
all 11744
+ 6768 0
= 11746 125
imp 11747 92
all 11748
imp 11749 92
+ 11530 0
= 11751 148
imp 11752 92
all 11753
imp 11754 92
imp 121 11755
imp 11750 11756
all 11757
all 11758
spec 157 45 1453
spec 11759 6579 11760
spec 11745 3769 11761
spec 11732 45 11762
= 11648 148
imp 11764 92
all 11765
imp 11766 92
imp 5350 11767
imp 690 11768
spec 3414 20 3416
spec 11769 125 11770
mp 217 11771 1453
mp 3405 11772 1453
mp 11716 11763 11773
= 3769 45
imp 7871 11725
spec 123 3769 1453
spec 11776 45 11777
= 0 6579
refl 45
law 11780
subst 11779 45 3769 1453 11781
mp 11775 11778 11782
mp 11711 11774 11783
mp 11657 11707 11784
imp 7565 11667
spec 123 6579 1453
spec 11786 6678 11787
mp 6679 11788 1453
mp 11652 11785 11789
mp 11599 11647 11790
mp 6701 11791 1453
mp 6739 11594 11792
mp 6727 6731 11793
intro 11794
mp 6702 6717 11795
intro 11796
intro 11797
intro 11798
intro 11799
gen 11800
gen 11801
gen 11802
gen 11803
gen 11804
gen 11805
gen 11806
gen 11807
spec 6695 6447 11808
spec 6677 6445 11809
spec 6658 6432 11810
spec 6636 6429 11811
spec 6611 6440 11812
spec 6577 6424 11813
spec 6538 6437 11814
spec 6499 6420 11815
mp 6409 11816 1453
mp 6416 11817 1453
mp 6434 11818 1453
mp 6449 11819 1453
intro 11820
= 6473 0
* 125 1213
* 0 11823
* 125 6443
* 0 11825
* 728 1073
* 436 11827
* 0 11828
* 125 11827
* 20 11830
+ 11829 11831
+ 11826 11832
+ 11824 11833
= 0 1246
= 1246 0
+ 11824 11826
+ 11837 11832
* 140 6451
* 8 11839
* 140 1239
* 8 11841
+ 11840 11842
+ 11843 0
+ 11842 0
+ 11840 11845
= 11844 11846
* 1056 1105
* 436 11848
* 20 11849
+ 11850 8
+ 11851 0
+ 11850 11
= 11852 11853
all 11854
spec 26 11824 1453
spec 11855 11826 11856
spec 11847 11832 11857
+ 11837 6447
+ 11843 1245
= 11860 11844
= 1245 0
+ 2405 752
* 11863 11827
+ 6422 1243
* 1037 1095
* 11865 11866
= 11867 0
* 2405 11827
* 752 11827
+ 11869 11870
* 6422 11866
* 1243 11866
+ 11872 11873
= 11874 0
+ 11829 11870
* 728 11866
* 8 11877
+ 11878 11873
+ 11878 0
= 11879 11880
spec 2401 11827 2402
refl 11876
law 11883
subst 11881 11870 11831 11882 11884
+ 0 11873
= 11874 11886
* 6422 0
* 8 940
= 11888 11889
spec 89 0 1453
spec 88 436 11891
spec 11890 11827 11892
refl 11871
law 11894
subst 11887 11869 11829 11893 11895
subst 11875 11876 11832 11885 11896
* 11865 0
+ 11888 2399
= 11898 11899
+ 1220 8
* 11901 0
* 1220 0
+ 11903 62
= 11902 11904
all 11905
spec 83 2405 1453
spec 11906 752 11907
spec 11900 11827 11908
subst 11868 11871 11832 11897 11909
* 11863 6431
* 11865 1234
= 11912 11898
* 0 1095
= 1098 11914
spec 69 1073 1453
spec 11915 728 11916
refl 11911
law 11918
subst 11913 6431 11827 11917 11919
* 0 1234
= 1245 11921
+ 0 1243
= 1244 11923
* 0 728
= 940 11925
spec 69 436 1453
spec 11926 0 11927
refl 6446
law 11929
subst 11924 439 2405 11928 11930
refl 6447
law 11932
subst 11922 6446 11863 11931 11933
subst 11862 11911 11864 11920 11934
subst 11862 11864 11832 11910 11935
refl 11859
law 11937
subst 11861 6447 11832 11936 11938
+ 0 1245
= 1246 11940
= 1241 0
+ 1213 6443
* 11943 1491
+ 6451 1239
* 11945 893
= 11946 0
* 1213 1491
* 6443 1491
+ 11948 11949
* 6451 893
* 1239 893
+ 11951 11952
= 11953 0
+ 11824 11949
+ 11840 11952
+ 11840 0
= 11956 11957
= 11952 0
* 125 1073
* 0 11960
* 1037 11961
* 140 1095
* 8 11963
* 1056 11964
= 11965 0
* 1037 11960
* 0 11967
* 1056 11963
* 8 11969
= 11970 62
= 11969 0
* 1223 1073
* 6464 0
* 140 6421
= 11974 11975
spec 1545 1037 1546
spec 11976 1073 11977
* 1697 1073
* 6553 1095
= 11980 11914
* 0 1056
= 6421 11982
spec 69 1037 1453
spec 11983 125 11984
refl 11979
law 11986
subst 11981 1697 1223 11985 11987
= 0 11980
* 6553 0
* 1056 472
= 11990 11991
* 1219 0
* 1073 62
= 11993 11994
all 11995
spec 89 1037 1453
spec 11996 125 11997
spec 11992 1073 11998
subst 11989 11979 11967 11999 11987
subst 11972 11979 11973 11988 12000
subst 11972 11973 11825 11978 12001
refl 11968
law 12003
subst 11971 11967 11825 12002 12004
* 0 1037
* 12006 11960
* 8 1056
* 12008 0
* 8 6421
= 12009 12010
spec 88 1037 11891
spec 12011 11960 12012
* 1846 11960
* 1059 11963
* 0 11963
= 12015 12016
spec 11983 0 11984
refl 12014
law 12019
subst 12017 1846 12006 12018 12020
= 0 12015
* 1059 0
* 1056 62
= 12023 12024
spec 11996 0 11997
spec 12025 11960 12026
subst 12022 12014 11962 12027 12020
subst 11966 12014 12007 12021 12028
subst 11966 12007 11968 12013 12029
subst 11966 11968 11826 12005 12030
* 1073 1491
* 1037 12032
* 1095 893
* 1056 12034
= 12035 6421
= 12034 0
* 0 1759
* 8 1771
= 12039 62
spec 11915 125 11916
refl 12038
law 12042
subst 12040 1759 11960 12041 12043
* 0 1073
* 12045 125
* 8 1095
* 12047 0
* 8 1098
= 12048 12049
spec 88 1073 11891
spec 12050 125 12051
* 1101 125
* 1318 140
= 12054 1489
spec 11915 0 11916
refl 12053
law 12057
subst 12055 1101 12045 12056 12058
= 0 12054
* 1318 0
* 1095 62
= 12061 12062
* 1314 0
* 1106 62
= 12064 12065
all 12066
spec 89 1073 1453
spec 12067 0 12068
spec 12063 125 12069
subst 12060 12053 12032 12070 12058
subst 12037 12053 12046 12059 12071
subst 12037 12046 12038 12052 12072
subst 12037 12038 11961 12044 12073
refl 12033
law 12075
subst 12036 12032 11961 12074 12076
* 1239 0
* 1056 1098
= 12078 12079
spec 11996 1073 11997
spec 12080 1491 12081
subst 11959 12033 11962 12077 12082
subst 11959 11962 11826 12031 12083
refl 11955
law 12085
subst 11958 11949 11826 12084 12086
+ 0 11952
= 11953 12088
= 11951 0
* 125 1095
* 0 12091
* 728 12092
* 140 1106
* 8 12094
* 1037 12095
= 12096 0
* 728 12091
* 0 12098
* 1037 12094
* 8 12100
= 12101 62
= 12100 0
* 125 728
* 12104 1095
* 140 1037
* 12106 0
* 140 1846
= 12107 12108
spec 1545 728 1546
spec 12109 1095 12110
* 3483 1095
* 6551 1106
* 0 1106
= 12113 12114
= 1846 12006
spec 69 728 1453
spec 12116 125 12117
refl 12112
law 12119
subst 12115 3483 12104 12118 12120
= 0 12113
* 6551 0
* 1037 472
= 12123 12124
all 12025
spec 89 728 1453
spec 12126 125 12127
spec 12125 1095 12128
subst 12122 12112 12098 12129 12120
subst 12103 12112 12105 12121 12130
subst 12103 12105 11823 12111 12131
refl 12099
law 12133
subst 12102 12098 11823 12132 12134
* 11925 12091
* 8 1037
* 12137 0
* 8 1846
= 12138 12139
spec 88 728 11891
spec 12140 12091 12141
* 940 12091
* 1063 12094
* 0 12094
= 12144 12145
spec 12116 0 12117
refl 12143
law 12148
subst 12146 940 11925 12147 12149
= 0 12144
* 1063 0
* 1037 62
= 12152 12153
spec 12126 0 12127
spec 12154 12091 12155
subst 12151 12143 12093 12156 12149
subst 12097 12143 12136 12150 12157
subst 12097 12136 12099 12142 12158
subst 12097 12099 11824 12135 12159
* 1095 1491
* 728 12161
* 1106 893
* 1037 12163
= 12164 1846
= 12163 0
* 0 1755
* 8 1212
= 12168 62
* 1106 0
= 12170 12114
spec 69 1095 1453
spec 12171 125 12172
refl 12167
law 12174
subst 12169 1755 12091 12173 12175
* 11914 125
* 8 1106
* 12178 0
* 8 12170
= 12179 12180
spec 88 1095 11891
spec 12181 125 12182
* 1098 125
* 1314 140
= 12185 1489
spec 12171 0 12172
refl 12184
law 12188
subst 12186 1098 11914 12187 12189
= 0 12185
* 1825 0
* 1105 62
= 12192 12193
all 12194
spec 89 1095 1453
spec 12195 0 12196
spec 12066 125 12197
subst 12191 12184 12161 12198 12189
subst 12166 12184 12177 12190 12199
subst 12166 12177 12167 12183 12200
subst 12166 12167 12092 12176 12201
refl 12162
law 12203
subst 12165 12161 12092 12202 12204
* 6451 0
* 1037 12170
= 12206 12207
spec 12126 1095 12127
spec 12208 1491 12209
subst 12090 12162 12093 12205 12210
subst 12090 12093 11824 12160 12211
refl 11950
law 12213
subst 12089 11948 11824 12212 12214
subst 11954 11955 11837 12087 12215
* 11945 0
+ 12206 12078
= 12217 12218
+ 11848 8
* 12220 0
* 11848 0
+ 12222 62
= 12221 12223
all 12224
spec 83 1213 1453
spec 12225 6443 12226
spec 12219 1491 12227
subst 11947 11950 11837 12216 12228
* 11943 319
* 11945 470
= 12231 12217
spec 1510 0 1511
refl 12230
law 12234
subst 12232 319 1491 12233 12235
* 0 470
= 1241 12237
+ 0 1239
= 1240 12239
spec 12171 728 12172
refl 6444
law 12242
subst 12240 6442 1213 12241 12243
refl 6445
law 12245
subst 12238 6444 11943 12244 12246
subst 11942 12230 11944 12236 12247
subst 11942 11944 11837 12229 12248
refl 6448
law 12250
subst 11941 6445 11837 12249 12251
subst 11836 11859 11838 11939 12252
subst 11836 11838 11834 11858 12253
subst 11835 6448 11834 12254 12251
+ 11824 11829
+ 11826 11831
+ 12256 12257
+ 11840 11878
* 140 11866
* 125 12260
+ 11842 12261
+ 12259 12262
= 12263 0
+ 11829 12257
+ 11824 12265
+ 11878 12262
+ 11840 12267
= 12268 11957
+ 11878 11845
+ 11842 11880
= 12270 12271
* 1056 1106
* 1037 12273
* 20 12274
+ 12275 11
+ 12275 0
+ 8 12277
= 12276 12278
all 12279
spec 37 11829 1453
spec 12280 11826 12281
spec 12272 11831 12282
refl 12266
law 12284
subst 12269 12265 11833 12283 12285
+ 12259 0
+ 11840 11880
= 12287 12288
spec 11855 11829 11856
spec 12289 12257 12290
subst 12264 12266 11834 12286 12291
+ 12256 6440
+ 12259 6412
= 12294 12287
= 6412 0
+ 12006 6438
* 12297 11960
+ 12008 1223
* 12299 11963
= 12300 0
* 6438 11960
+ 12007 12302
* 12008 11963
* 1223 11963
+ 12304 12305
= 12306 0
+ 11826 12302
+ 11842 12305
= 12309 11845
= 12305 0
* 728 11960
* 20 12312
* 1037 11963
* 125 12314
= 12315 319
= 12314 0
* 12104 1073
spec 12109 1073 12110
* 3483 1073
* 6551 1095
= 12321 11914
refl 12320
law 12323
subst 12322 3483 12104 12118 12324
= 0 12321
spec 12125 1073 12128
subst 12326 12320 12312 12327 12324
subst 12317 12320 12318 12325 12328
subst 12317 12318 11830 12319 12329
refl 12313
law 12331
subst 12316 12312 11830 12330 12332
* 1223 0
* 125 1846
= 12334 12335
spec 1503 728 1504
spec 12336 11960 12337
subst 12311 12313 11831 12333 12338
refl 12308
law 12340
subst 12310 12302 11831 12339 12341
+ 0 12305
= 12306 12343
= 12304 0
subst 12345 11968 11826 12005 12013
refl 12303
law 12347
subst 12344 12007 11826 12346 12348
subst 12307 12308 12257 12342 12349
* 12299 0
+ 12009 12334
= 12351 12352
* 20 1073
+ 12354 8
* 12355 0
* 12354 0
+ 12357 62
= 12356 12358
all 12359
spec 83 12006 1453
spec 12360 6438 12361
spec 12353 11960 12362
subst 12301 12303 12257 12350 12363
* 12297 1759
* 12299 1771
= 12366 12351
refl 12365
law 12368
subst 12367 1759 11960 12041 12369
* 0 1771
= 6412 12371
+ 0 1223
= 1224 12373
refl 6439
law 12375
subst 12374 1846 12006 12018 12376
refl 6440
law 12378
subst 12372 6439 12297 12377 12379
subst 12296 12365 12298 12370 12380
subst 12296 12298 12257 12364 12381
refl 12293
law 12383
subst 12295 6440 12257 12382 12384
+ 0 6412
= 6473 12386
= 6405 0
+ 12091 6435
* 12389 11925
+ 12094 1213
* 12391 12137
= 12392 0
* 12091 11925
* 6435 11925
+ 12394 12395
* 12094 12137
* 1213 12137
+ 12397 12398
= 12399 0
+ 11824 12395
+ 11840 12398
= 12402 11957
= 12398 0
* 0 11827
* 436 12405
* 8 11866
* 728 12407
= 12408 0
* 439 11827
* 1242 11866
* 0 11866
= 12411 12412
refl 12410
law 12414
subst 12413 439 2405 11928 12415
= 0 12411
all 12154
spec 89 436 1453
spec 12418 0 12419
spec 2450 11827 12420
subst 12417 12410 12406 12421 12415
subst 12409 12410 11869 12416 12422
subst 12409 11869 11829 11893 12423
* 1073 11925
* 436 12425
* 1095 12137
* 728 12427
= 12428 940
= 12427 0
* 0 6431
* 8 1234
= 12432 62
refl 12431
law 12434
subst 12433 6431 11827 11917 12435
* 12045 728
spec 12050 728 12051
* 1101 728
* 1318 1037
= 12440 12006
refl 12439
law 12442
subst 12441 1101 12045 12056 12443
= 0 12440
spec 12063 728 12069
subst 12445 12439 12425 12446 12443
subst 12430 12439 12437 12444 12447
subst 12430 12437 12431 12438 12448
subst 12430 12431 12405 12436 12449
refl 12426
law 12451
subst 12429 12425 12405 12450 12452
* 1213 0
* 728 1098
= 12454 12455
spec 12418 1073 12419
spec 12456 11925 12457
subst 12404 12426 12406 12453 12458
subst 12404 12406 11829 12424 12459
refl 12401
law 12461
subst 12403 12395 11829 12460 12462
+ 0 12398
= 12399 12464
= 12397 0
* 0 1213
* 125 12467
* 8 6451
* 140 12469
= 12470 0
* 1491 1213
* 893 0
* 8 472
= 12473 12474
spec 88 125 11891
spec 12475 1213 12476
* 319 1213
* 470 6451
* 0 6451
= 12479 12480
refl 12478
law 12482
subst 12481 319 1491 12233 12483
= 0 12479
spec 1545 0 1546
spec 1502 1213 12486
subst 12485 12478 12468 12487 12483
subst 12471 12478 12472 12484 12488
subst 12471 12472 11824 12477 12489
* 1095 11925
* 125 12491
* 1106 12137
* 140 12493
= 12494 472
= 12493 0
* 0 6442
* 8 1238
= 12498 62
refl 12497
law 12500
subst 12499 6442 1213 12241 12501
* 11914 728
spec 12181 728 12182
* 1098 728
* 1314 1037
= 12506 12006
refl 12505
law 12508
subst 12507 1098 11914 12187 12509
= 0 12506
spec 12066 728 12197
subst 12511 12505 12491 12512 12509
subst 12496 12505 12503 12510 12513
subst 12496 12503 12497 12504 12514
subst 12496 12497 12467 12502 12515
refl 12492
law 12517
subst 12495 12491 12467 12516 12518
* 12094 0
* 140 12170
= 12520 12521
spec 1545 1095 1546
spec 12522 11925 12523
subst 12466 12492 12468 12519 12524
subst 12466 12468 11824 12490 12525
refl 12396
law 12527
subst 12465 12394 11824 12526 12528
subst 12400 12401 12256 12463 12529
* 12391 0
+ 12520 12454
= 12531 12532
* 436 1105
+ 12534 8
* 12535 0
* 12534 0
+ 12537 62
= 12536 12538
all 12539
spec 83 12091 1453
spec 12540 6435 12541
spec 12533 11925 12542
subst 12393 12396 12256 12530 12543
* 12389 940
* 12391 1063
= 12546 12531
refl 12545
law 12548
subst 12547 940 11925 12147 12549
* 0 1063
= 6405 12551
+ 0 1213
= 1214 12553
refl 6436
law 12555
subst 12554 1755 12091 12173 12556
refl 6437
law 12558
subst 12552 6436 12389 12557 12559
subst 12388 12545 12390 12550 12560
subst 12388 12390 12256 12544 12561
refl 6441
law 12563
subst 12387 6437 12256 12562 12564
subst 11822 12293 12258 12385 12565
subst 11822 12258 11834 12292 12566
subst 11822 11834 6448 12255 12567
mp 6449 11821 12568
intro 12569
+ 6403 6410
= 12571 0
* 728 1106
* 125 12573
* 0 12574
* 125 6427
* 0 12576
* 140 11827
* 0 12578
* 8 11830
+ 12579 12580
+ 12577 12581
+ 12575 12582
= 0 1236
= 1236 0
+ 12575 12577
+ 12586 12581
* 1037 1105
* 140 12588
* 8 12589
* 140 1230
* 8 12591
+ 12590 12592
+ 12593 0
+ 12592 0
+ 12590 12595
= 12594 12596
* 1056 1323
* 436 12598
* 20 12599
+ 12600 8
+ 12601 0
+ 12600 11
= 12602 12603
all 12604
spec 26 12575 1453
spec 12605 12577 12606
spec 12597 12581 12607
+ 12586 6432
+ 12593 1235
= 12610 12594
= 1235 0
+ 1489 898
* 12613 11827
* 8 436
+ 12615 747
* 12616 11866
= 12617 0
* 1489 11827
* 898 11827
+ 12619 12620
* 12615 11866
* 747 11866
+ 12622 12623
= 12624 0
+ 12579 12620
* 436 11866
* 8 12627
+ 12628 12623
+ 12628 0
= 12629 12630
spec 1529 11827 1530
refl 12626
law 12633
subst 12631 12620 12580 12632 12634
+ 0 12623
= 12624 12636
* 12615 0
* 8 439
= 12638 12639
spec 88 140 11891
spec 12640 11827 12641
refl 12621
law 12643
subst 12637 12619 12579 12642 12644
subst 12625 12626 12581 12635 12645
* 12616 0
+ 12638 1527
= 12647 12648
+ 6438 8
* 12650 0
* 6438 0
+ 12652 62
= 12651 12653
all 12654
spec 83 1489 1453
spec 12655 898 12656
spec 12649 11827 12657
subst 12618 12621 12581 12646 12658
* 12613 6431
* 12616 1234
= 12661 12647
refl 12660
law 12663
subst 12662 6431 11827 11917 12664
= 1235 11921
+ 0 747
= 1233 12667
spec 2419 0 2420
refl 6430
law 12670
subst 12668 472 1489 12669 12671
refl 6432
law 12673
subst 12666 6430 12613 12672 12674
subst 12612 12660 12614 12665 12675
subst 12612 12614 12581 12659 12676
refl 12609
law 12678
subst 12611 6432 12581 12677 12679
+ 0 1235
= 1236 12681
= 1232 0
+ 12573 6427
* 12684 1491
+ 12588 1230
* 12686 893
= 12687 0
* 12573 1491
* 6427 1491
+ 12689 12690
* 12588 893
* 1230 893
+ 12692 12693
= 12694 0
+ 12575 12690
+ 12590 12693
+ 12590 0
= 12697 12698
= 12693 0
* 1056 11961
* 1073 11964
= 12702 0
* 1056 11960
* 0 12704
* 1073 11963
* 8 12706
= 12707 62
= 12706 0
* 6459 1073
* 6418 0
* 140 1101
= 12711 12712
spec 1545 1056 1546
spec 12713 1073 12714
* 6525 1073
* 6563 1095
= 12717 11914
= 1101 12045
spec 69 1056 1453
spec 12719 125 12720
refl 12716
law 12722
subst 12718 6525 6459 12721 12723
= 0 12717
* 6563 0
* 1073 472
= 12726 12727
all 12063
spec 89 1056 1453
spec 12729 125 12730
spec 12728 1073 12731
subst 12725 12716 12704 12732 12723
subst 12709 12716 12710 12724 12733
subst 12709 12710 12576 12715 12734
refl 12705
law 12736
subst 12708 12704 12576 12735 12737
* 11982 11960
* 8 1073
* 12740 0
* 8 1101
= 12741 12742
spec 88 1056 11891
spec 12743 11960 12744
* 6421 11960
* 1219 11963
= 12747 12016
spec 12719 0 12720
refl 12746
law 12750
subst 12748 6421 11982 12749 12751
= 0 12747
spec 12729 0 12730
spec 11995 11960 12754
subst 12753 12746 12701 12755 12751
subst 12703 12746 12739 12752 12756
subst 12703 12739 12705 12745 12757
subst 12703 12705 12577 12738 12758
* 1056 12032
* 1073 12034
= 12761 1101
refl 12760
law 12763
subst 12762 12032 11961 12074 12764
* 1230 0
* 1073 1098
= 12766 12767
spec 12729 1073 12730
spec 12768 1491 12769
subst 12700 12760 12701 12765 12770
subst 12700 12701 12577 12759 12771
refl 12696
law 12773
subst 12699 12690 12577 12772 12774
+ 0 12693
= 12694 12776
= 12692 0
* 125 1106
* 0 12779
* 728 12780
* 140 1105
* 8 12782
* 1037 12783
= 12784 0
* 728 12779
* 0 12786
* 1037 12782
* 8 12788
= 12789 62
= 12788 0
* 12104 1106
spec 12109 1106 12110
* 3483 1106
* 6551 1105
* 0 1105
= 12795 12796
refl 12794
law 12798
subst 12797 3483 12104 12118 12799
= 0 12795
spec 12125 1106 12128
subst 12801 12794 12786 12802 12799
subst 12791 12794 12792 12800 12803
subst 12791 12792 12574 12793 12804
refl 12787
law 12806
subst 12790 12786 12574 12805 12807
* 11925 12779
spec 12140 12779 12141
* 940 12779
* 1063 12782
* 0 12782
= 12812 12813
refl 12811
law 12815
subst 12814 940 11925 12147 12816
= 0 12812
spec 12154 12779 12155
subst 12818 12811 12781 12819 12816
subst 12785 12811 12809 12817 12820
subst 12785 12809 12787 12810 12821
subst 12785 12787 12575 12808 12822
* 1106 1491
* 728 12824
* 1105 893
* 1037 12826
= 12827 1846
= 12826 0
* 0 6417
* 8 1208
= 12831 62
= 1770 12796
spec 69 1106 1453
spec 12833 125 12834
refl 12830
law 12836
subst 12832 6417 12779 12835 12837
* 12114 125
* 8 1105
* 12840 0
* 8 1770
= 12841 12842
spec 88 1106 11891
spec 12843 125 12844
* 12170 125
* 1825 140
= 12847 1489
spec 12833 0 12834
refl 12846
law 12850
subst 12848 12170 12114 12849 12851
= 0 12847
* 1885 0
* 1323 62
= 12854 12855
all 12856
spec 89 1106 1453
spec 12857 0 12858
spec 12194 125 12859
subst 12853 12846 12824 12860 12851
subst 12829 12846 12839 12852 12861
subst 12829 12839 12830 12845 12862
subst 12829 12830 12780 12838 12863
refl 12825
law 12865
subst 12828 12824 12780 12864 12866
* 12588 0
* 1037 1770
= 12868 12869
spec 12126 1106 12127
spec 12870 1491 12871
subst 12778 12825 12781 12867 12872
subst 12778 12781 12575 12823 12873
refl 12691
law 12875
subst 12777 12689 12575 12874 12876
subst 12695 12696 12586 12775 12877
* 12686 0
+ 12868 12766
= 12879 12880
+ 12598 8
* 12882 0
* 12598 0
+ 12884 62
= 12883 12885
all 12886
spec 83 12573 1453
spec 12887 6427 12888
spec 12881 1491 12889
subst 12688 12691 12586 12878 12890
* 12684 319
* 12686 470
= 12893 12879
refl 12892
law 12895
subst 12894 319 1491 12233 12896
= 1232 12237
+ 0 1230
= 1231 12899
spec 12833 728 12834
refl 6428
law 12902
subst 12900 6426 12573 12901 12903
refl 6429
law 12905
subst 12898 6428 12684 12904 12906
subst 12683 12892 12685 12897 12907
subst 12683 12685 12586 12891 12908
refl 6433
law 12910
subst 12682 6429 12586 12909 12911
subst 12585 12609 12587 12680 12912
subst 12585 12587 12583 12608 12913
subst 12584 6433 12583 12914 12911
+ 12575 12579
+ 12577 12580
+ 12916 12917
+ 12590 12628
* 20 12260
+ 12592 12920
+ 12919 12921
= 12922 0
+ 12579 12917
+ 12575 12924
+ 12628 12921
+ 12590 12926
= 12927 12698
+ 12628 12595
+ 12592 12630
= 12929 12930
* 728 12273
* 20 12932
+ 12933 11
+ 12933 0
+ 8 12935
= 12934 12936
all 12937
spec 37 12579 1453
spec 12938 12577 12939
spec 12931 12580 12940
refl 12925
law 12942
subst 12928 12924 12582 12941 12943
+ 12919 0
+ 12590 12630
= 12945 12946
spec 12605 12579 12606
spec 12947 12917 12948
subst 12923 12925 12583 12944 12949
+ 12916 6424
+ 12919 6410
= 12952 12945
= 6410 0
+ 11982 6422
* 12955 11960
+ 12740 1220
* 12957 11963
= 12958 0
* 6422 11960
+ 12739 12960
* 12740 11963
* 1220 11963
+ 12962 12963
= 12964 0
+ 12577 12960
+ 12592 12963
= 12967 12595
= 12963 0
* 8 12312
* 20 12314
= 12971 73
refl 12970
law 12973
subst 12972 12312 11830 12330 12974
* 20 1846
= 11903 12976
spec 1483 728 1484
spec 12977 11960 12978
subst 12969 12970 12580 12975 12979
refl 12966
law 12981
subst 12968 12960 12580 12980 12982
+ 0 12963
= 12964 12984
= 12962 0
subst 12986 12705 12577 12738 12745
refl 12961
law 12988
subst 12985 12739 12577 12987 12989
subst 12965 12966 12917 12983 12990
* 12957 0
+ 12741 11903
= 12992 12993
* 20 1095
+ 12995 8
* 12996 0
* 12995 0
+ 12998 62
= 12997 12999
all 13000
spec 83 11982 1453
spec 13001 6422 13002
spec 12994 11960 13003
subst 12959 12961 12917 12991 13004
* 12955 1759
* 12957 1771
= 13007 12992
refl 13006
law 13009
subst 13008 1759 11960 12041 13010
= 6410 12371
+ 0 1220
= 1221 13013
refl 6423
law 13015
subst 13014 6421 11982 12749 13016
refl 6424
law 13018
subst 13012 6423 12955 13017 13019
subst 12954 13006 12956 13011 13020
subst 12954 12956 12917 13005 13021
refl 12951
law 13023
subst 12953 6424 12917 13022 13024
= 12571 6471
= 6403 0
+ 12779 6418
* 13028 11925
+ 12782 1209
* 13030 12137
= 13031 0
* 12779 11925
* 6418 11925
+ 13033 13034
* 12782 12137
* 1209 12137
+ 13036 13037
= 13038 0
+ 12575 13034
+ 12590 13037
= 13041 12698
= 13037 0
* 140 12405
* 436 12407
= 13045 0
* 472 11827
* 437 11866
= 13048 12412
refl 13047
law 13050
subst 13049 472 1489 12669 13051
= 0 13048
spec 2451 0 2452
spec 1544 11827 13054
subst 13053 13047 13044 13055 13051
subst 13046 13047 12619 13052 13056
subst 13046 12619 12579 12642 13057
* 140 12425
* 436 12427
= 13060 439
refl 13059
law 13062
subst 13061 12425 12405 12450 13063
* 1209 0
* 436 1098
= 13065 13066
spec 2451 1073 2452
spec 13067 11925 13068
subst 13043 13059 13044 13064 13069
subst 13043 13044 12579 13058 13070
refl 13040
law 13072
subst 13042 13034 12579 13071 13073
+ 0 13037
= 13038 13075
= 13036 0
* 0 12573
* 125 13078
* 8 12588
* 140 13080
= 13081 0
* 1491 12573
spec 12475 12573 12476
* 319 12573
* 470 12588
* 0 12588
= 13086 13087
refl 13085
law 13089
subst 13088 319 1491 12233 13090
= 0 13086
spec 1502 12573 12486
subst 13092 13085 13079 13093 13090
subst 13082 13085 13083 13091 13094
subst 13082 13083 12575 13084 13095
* 1106 11925
* 125 13097
* 1105 12137
* 140 13099
= 13100 472
= 13099 0
* 0 6426
* 8 1229
= 13104 62
refl 13103
law 13106
subst 13105 6426 12573 12901 13107
* 12114 728
spec 12843 728 12844
* 12170 728
* 1825 1037
= 13112 12006
refl 13111
law 13114
subst 13113 12170 12114 12849 13115
= 0 13112
spec 12194 728 12859
subst 13117 13111 13097 13118 13115
subst 13102 13111 13109 13116 13119
subst 13102 13109 13103 13110 13120
subst 13102 13103 13078 13108 13121
refl 13098
law 13123
subst 13101 13097 13078 13122 13124
* 12782 0
* 140 1770
= 13126 13127
spec 1545 1106 1546
spec 13128 11925 13129
subst 13077 13098 13079 13125 13130
subst 13077 13079 12575 13096 13131
refl 13035
law 13133
subst 13076 13033 12575 13132 13134
subst 13039 13040 12916 13074 13135
* 13030 0
+ 13126 13065
= 13137 13138
* 436 1323
+ 13140 8
* 13141 0
* 13140 0
+ 13143 62
= 13142 13144
all 13145
spec 83 12779 1453
spec 13146 6418 13147
spec 13139 11925 13148
subst 13032 13035 12916 13136 13149
* 13028 940
* 13030 1063
= 13152 13137
refl 13151
law 13154
subst 13153 940 11925 12147 13155
= 6403 12551
+ 0 1209
= 1210 13158
refl 6419
law 13160
subst 13159 6417 12779 12835 13161
refl 6420
law 13163
subst 13157 6419 13028 13162 13164
subst 13027 13151 13029 13156 13165
subst 13027 13029 12916 13150 13166
refl 6425
law 13168
subst 13026 6420 12916 13167 13169
subst 12572 12951 12918 13025 13170
subst 12572 12918 12583 12950 13171
subst 12572 12583 6433 12915 13172
mp 6434 12570 13173
intro 13174
+ 1771 0
= 13176 1771
imp 13177 92
all 13178
imp 13179 92
+ 6460 0
= 13181 6465
imp 13182 92
all 13183
imp 13184 92
+ 6461 0
= 13186 8
imp 13187 92
all 13188
imp 13189 92
* 6465 8
= 6463 13191
imp 13192 92
all 13193
imp 13194 92
imp 13190 13195
imp 13185 13196
+ 6419 0
= 13198 6436
imp 13199 92
all 13200
imp 13201 92
* 6419 20
+ 13203 0
* 6436 8
= 13204 13205
imp 13206 92
all 13207
imp 13208 92
imp 121 13209
imp 13202 13210
all 13211
= 1211 125
imp 13213 92
all 13214
imp 13215 92
* 1210 20
+ 13217 0
= 13218 161
imp 13219 92
all 13220
imp 13221 92
imp 121 13222
imp 13216 13223
all 13224
all 13225
spec 170 6423 1453
spec 13226 6439 13227
spec 13212 1759 13228
spec 13197 1759 13229
mp 1228 13230 1453
spec 110 1759 1453
mp 13180 13231 13232
mp 6416 13175 13233
intro 13234
+ 1063 0
= 13236 1063
imp 13237 92
all 13238
imp 13239 92
* 1323 436
+ 13241 12573
+ 13242 0
= 13243 6452
imp 13244 92
all 13245
imp 13246 92
+ 1319 0
= 13248 8
imp 13249 92
all 13250
imp 13251 92
* 13242 1319
+ 13253 0
* 6452 8
= 13254 13255
imp 13256 92
all 13257
imp 13258 92
imp 13252 13259
imp 13247 13260
* 1745 728
+ 13262 12588
+ 13263 0
* 1323 728
+ 13265 11848
= 13264 13266
imp 13267 92
all 13268
imp 13269 92
* 13263 20
+ 13271 0
* 13266 8
= 13272 13273
imp 13274 92
all 13275
imp 13276 92
imp 121 13277
imp 13270 13278
all 13279
* 1775 1037
+ 13281 12598
+ 13282 0
= 13283 125
imp 13284 92
all 13285
imp 13286 92
* 13282 20
+ 13288 0
= 13289 161
imp 13290 92
all 13291
imp 13292 92
imp 121 13293
imp 13287 13294
all 13295
all 13296
spec 170 6419 1453
spec 13297 6436 13298
spec 13280 940 13299
spec 13261 940 13300
mp 1218 13301 1453
spec 110 940 1453
mp 13240 13302 13303
mp 6409 13235 13304
intro 13305
intro 13306
gen 13307
gen 13308
gen 13309
gen 13310
gen 13311
gen 13312
gen 13313
gen 13314
gen 13315
gen 13316
gen 13317
gen 13318
mp 1264 1453 13319
+ 1242 0
= 13321 437
imp 13322 92
all 13323
imp 13324 92
+ 747 0
= 13326 1243
imp 13327 92
all 13328
imp 13329 92
= 11 1060
imp 13331 92
all 13332
imp 13333 92
+ 1374 0
= 13335 6488
imp 13336 92
all 13337
imp 13338 92
+ 8 1374
+ 13340 0
+ 1060 6488
= 13341 13342
imp 13343 92
all 13344
imp 13345 92
imp 13339 13346
imp 13334 13347
+ 1379 0
= 13349 6526
imp 13350 92
all 13351
imp 13352 92
+ 8 1379
+ 13354 0
+ 20 6526
= 13355 13356
imp 13357 92
all 13358
imp 13359 92
imp 13353 13360
imp 217 13361
all 13362
= 126 6564
imp 13364 92
all 13365
imp 13366 92
+ 20 6564
= 11712 13368
imp 13369 92
all 13370
imp 13371 92
imp 13367 13372
imp 217 13373
all 13374
all 13375
imp 3405 11716
imp 217 13377
all 13378
all 13379
all 13380
s 6718
+ 13382 0
= 13383 6579
imp 13384 92
all 13385
imp 13386 92
imp 13387 92
s 6744
+ 13389 0
= 13390 8
imp 13391 92
all 13392
imp 13393 92
imp 13394 92
= 11 6744
imp 13396 92
all 13397
imp 13398 92
imp 13395 13399
spec 917 6579 1453
spec 13400 45 13401
s 6719
+ 13403 0
= 13404 6719
imp 13405 92
all 13406
imp 13407 92
spec 194 6728 1453
+ 6579 13382
+ 13410 0
= 13411 6719
imp 13412 92
all 13413
imp 13414 92
= 13404 13410
imp 13416 92
all 13417
imp 13418 92
s 6745
+ 13420 0
+ 6718 13389
= 13421 13422
imp 13423 92
all 13424
imp 13425 92
+ 13422 0
= 13427 8
imp 13428 92
all 13429
imp 13430 92
= 13421 8
imp 13432 92
all 13433
imp 13434 92
imp 13431 13435
imp 13426 13436
s 6769
+ 13438 0
= 13439 20
imp 13440 92
all 13441
imp 13442 92
= 13439 8
imp 13444 92
all 13445
imp 13446 92
imp 121 13447
imp 13443 13448
all 13449
s 6579
+ 45 13451
s 6728
spec 138 13453 1453
spec 13450 13452 13454
spec 13437 6728 13455
+ 13453 1
= 13457 13452
spec 13417 1 1453
+ 13403 1
= 13460 0
= 0 13410
= 13410 0
+ 58 3970
+ 2732 3786
+ 51 13465
+ 13464 13466
+ 3970 13465
= 13468 3591
+ 2747 3794
+ 3976 13470
= 13471 3603
+ 58 3976
+ 51 13470
+ 13473 13474
= 13475 3611
imp 13472 13476
imp 2745 13477
+ 2760 3806
+ 3986 13479
= 13480 8
+ 58 3986
+ 51 13479
+ 13482 13483
= 13484 2767
imp 13481 13485
imp 2745 13486
all 13487
+ 2775 3819
+ 3997 13489
= 13490 8
+ 58 3997
+ 51 13489
+ 13492 13493
= 13494 348
imp 13491 13495
imp 2772 13496
all 13497
all 13498
+ 9504 125
= 13500 8
+ 58 9504
+ 13502 2792
= 13503 348
imp 13501 13504
imp 2772 13505
all 13506
all 13507
all 13508
spec 2808 3970 2821
spec 13509 13465 13510
spec 13499 54 13511
spec 13488 3591 13512
spec 13478 0 13513
mp 2745 13514 2827
+ 58 3794
+ 4031 13516
= 13517 3670
imp 3854 13518
imp 2830 13519
+ 58 3806
+ 4039 13521
= 13522 2767
imp 3862 13523
imp 2830 13524
all 13525
+ 58 3819
+ 4048 13527
= 13528 348
imp 3871 13529
imp 2842 13530
all 13531
all 13532
+ 51 3833
+ 13534 2850
= 13535 348
imp 3881 13536
imp 2842 13537
all 13538
all 13539
all 13540
spec 2866 3783 2879
spec 13541 3786 13542
spec 13533 54 13543
spec 13526 3590 13544
spec 13520 8 13545
mp 2830 13546 2885
mp 3852 13547 3938
mp 13469 13515 13548
= 13451 13466
= 45 13464
+ 2732 3976
= 6579 13552
= 13382 0
+ 13552 0
= 13410 13555
imp 13554 13556
imp 13553 13557
= 13389 0
= 13422 11
imp 13559 13560
imp 7876 13561
all 13562
spec 7888 13451 7889
spec 13563 13464 13564
spec 13558 13466 13565
+ 3598 3971
+ 3597 3970
= 13568 3970
+ 3605 3976
= 13570 3976
+ 3609 3980
= 13572 13473
imp 13571 13573
imp 2745 13574
+ 3618 3986
= 13576 8
+ 3622 3990
= 13578 2767
imp 13577 13579
imp 2745 13580
all 13581
+ 3635 3997
= 13583 8
+ 3639 4001
= 13585 348
imp 13584 13586
imp 2772 13587
all 13588
all 13589
spec 5093 3970 5094
spec 13590 54 13591
spec 13582 3970 13592
spec 13575 0 13593
mp 2745 13594 2827
+ 3671 4031
= 13596 4031
imp 4029 13597
imp 2947 13598
+ 3679 4039
= 13600 2965
imp 4037 13601
imp 2947 13602
all 13603
+ 3688 4048
= 13605 348
imp 4046 13606
imp 2970 13607
all 13608
all 13609
spec 5130 3783 5131
spec 13610 1 13611
spec 13604 3783 13612
spec 13599 8 13613
mp 2947 13614 3008
mp 4027 13615 4135
mp 13569 13595 13616
= 6579 5196
imp 3052 13618
imp 5195 13619
spec 8143 3598 8144
spec 13620 3971 13621
mp 3756 13622 4556
mp 4138 13623 4256
subst 7893 13567 13464 13617 13624
mp 13551 13566 13625
+ 54 6579
+ 54 6718
= 13628 0
+ 51 4763
+ 4264 13630
+ 4263 4763
= 13632 13465
+ 4272 4768
= 13634 13470
+ 51 4768
+ 4277 13636
= 13637 13474
imp 13635 13638
imp 2947 13639
+ 4284 4776
= 13641 8
+ 51 4776
+ 4289 13643
= 13644 2965
imp 13642 13645
imp 2947 13646
all 13647
+ 4298 4785
= 13649 8
+ 51 4785
+ 4304 13651
= 13652 348
imp 13650 13653
imp 2970 13654
all 13655
all 13656
spec 4324 4763 4325
spec 13657 1 13658
spec 13648 13465 13659
spec 13640 0 13660
mp 2947 13661 3008
+ 4335 4818
= 13663 13516
imp 4334 13664
imp 2830 13665
+ 4343 4825
= 13667 2767
imp 4342 13668
imp 2830 13669
all 13670
+ 4352 4833
= 13672 348
imp 4351 13673
imp 2842 13674
all 13675
all 13676
spec 4709 4265 4710
spec 13677 54 13678
spec 13671 3786 13679
spec 13666 8 13680
mp 2830 13681 2885
mp 4332 13682 4417
mp 13633 13662 13683
= 6579 13630
= 13628 4424
imp 7565 13686
imp 4423 13687
+ 54 6744
= 13689 11
imp 7571 13690
imp 3051 13691
all 13692
spec 3061 6579 3062
spec 13693 4264 13694
spec 13688 13630 13695
mp 4421 13696 4462
+ 3969 4267
+ 3968 4266
= 13699 4763
+ 3975 4274
= 13701 4768
+ 3979 4278
= 13703 13636
imp 13702 13704
imp 2947 13705
+ 3985 4286
= 13707 8
+ 3989 4290
= 13709 2965
imp 13708 13710
imp 2947 13711
all 13712
+ 3996 4301
= 13714 8
+ 4000 4305
= 13716 348
imp 13715 13717
imp 2970 13718
all 13719
all 13720
spec 4019 4266 4020
spec 13721 1 13722
spec 13713 4763 13723
spec 13706 0 13724
mp 2947 13725 3008
+ 4030 4336
= 13727 4818
imp 5103 13728
imp 2745 13729
+ 4038 4344
= 13731 2767
imp 5109 13732
imp 2745 13733
all 13734
+ 4047 4353
= 13736 348
imp 5116 13737
imp 2772 13738
all 13739
all 13740
spec 4064 4265 4065
spec 13741 54 13742
spec 13735 4265 13743
spec 13730 8 13744
mp 2745 13745 2827
mp 5101 13746 5192
mp 13700 13726 13747
= 6718 4142
imp 4146 13749
imp 4141 13750
spec 8943 3969 8944
spec 13751 4267 13752
mp 4139 13753 4205
mp 4420 13754 4519
subst 7565 13698 13630 13748 13755
mp 13685 13697 13756
subst 13629 13631 13466 13684 13757
spec 927 6579 1453
subst 13554 13627 13466 13758 13759
mp 13550 13626 13760
subst 13463 13467 3592 13549 13761
refl 13452
law 13763
subst 13462 13452 3592 13762 13764
= 13453 3592
= 13403 4601
= 13460 4603
imp 3208 13768
imp 13767 13769
= 13420 8
+ 13420 1
= 13772 11
imp 3208 13773
imp 13771 13774
all 13775
= 13438 8
+ 13438 20
= 13778 11
imp 613 13779
imp 13777 13780
all 13781
all 13782
spec 925 13453 1453
spec 13783 1 13784
spec 13776 3592 13785
spec 13770 4562 13786
= 13403 0
+ 54 6728
+ 54 6719
= 13790 0
= 6728 4630
= 13790 4424
imp 11376 13793
imp 4423 13794
= 6745 0
+ 54 6745
= 13797 11
imp 13796 13798
imp 3051 13799
all 13800
spec 3061 6728 3062
spec 13801 4264 13802
spec 13795 4630 13803
mp 4421 13804 4462
+ 13630 13464
+ 13636 13473
= 13807 4638
imp 4770 13808
imp 2830 13809
+ 13643 13482
= 13811 2767
imp 4778 13812
imp 2830 13813
all 13814
+ 13651 13492
= 13816 348
imp 4787 13817
imp 2842 13818
all 13819
all 13820
+ 51 4797
+ 13822 2850
= 13823 348
imp 4799 13824
imp 2842 13825
all 13826
all 13827
all 13828
spec 2866 4763 2879
spec 13829 3970 13830
spec 13821 54 13831
spec 13815 4629 13832
spec 13810 0 13833
mp 2830 13834 2885
mp 4767 13835 4896
+ 2737 4768
= 6718 13837
+ 13837 0
= 6719 13839
imp 7893 13840
imp 13838 13841
spec 11528 13630 11537
spec 13842 13464 13843
mp 13685 13844 13756
mp 13551 13845 13625
subst 11376 13806 4630 13836 13846
mp 13792 13805 13847
subst 13791 4631 3592 4747 13848
spec 927 6728 1453
subst 13788 13789 3592 13849 13850
mp 13766 13787 13851
mp 4599 13852 5237
subst 13461 4563 3592 4598 13853
subst 13461 3592 13452 13765 13854
mp 13458 13459 13855
intro 13856
mp 13419 13456 13857
= 13427 11726
imp 13859 92
all 13860
imp 13861 92
imp 13394 13862
imp 11720 13863
spec 11745 13451 11761
spec 13864 45 13865
mp 11716 13866 11773
mp 13387 13867 1453
mp 13415 13858 13868
mp 13408 13409 13869
intro 13870
mp 13388 13402 13871
intro 13872
intro 13873
gen 13874
gen 13875
gen 13876
gen 13877
spec 13381 752 13878
spec 13376 898 13879
spec 13363 472 13880
spec 13348 439 13881
mp 13325 13882 1453
mp 13330 13883 1453
intro 13884
= 141 140
imp 13886 92
all 13887
imp 13888 92
= 13335 470
imp 13890 92
all 13891
imp 13892 92
imp 6297 13893
imp 3405 13894
= 141 436
imp 13896 92
all 13897
imp 13898 92
= 160 437
imp 13900 92
all 13901
imp 13902 92
imp 121 13903
imp 13899 13904
all 13905
+ 1064 0
= 13907 161
imp 13908 92
all 13909
imp 13910 92
imp 121 13911
imp 5360 13912
all 13913
all 13914
spec 170 8 1453
spec 13915 20 13916
spec 13906 125 13917
spec 13895 125 13918
mp 690 13919 1453
spec 110 125 1453
mp 13889 13920 13921
mp 13330 13885 13922
intro 13923
= 9940 728
imp 13925 92
all 13926
imp 13927 92
+ 1648 0
= 13929 1242
imp 13930 92
all 13931
imp 13932 92
imp 121 13933
imp 13928 13934
+ 1056 0
= 13936 1037
imp 13937 92
all 13938
imp 13939 92
= 13248 1063
imp 13941 92
all 13942
imp 13943 92
imp 121 13944
imp 13940 13945
all 13946
+ 1073 0
= 13948 125
imp 13949 92
all 13950
imp 13951 92
+ 1315 0
= 13953 161
imp 13954 92
all 13955
imp 13956 92
imp 121 13957
imp 13952 13958
all 13959
all 13960
spec 170 436 1453
spec 13961 140 13962
spec 13947 0 13963
spec 13935 0 13964
mp 1269 13965 1453
mp 110 13966 6386
mp 13325 13924 13967
intro 13968
intro 13969
mp 1278 1453 13970
s 747
+ 13972 0
= 13973 1243
imp 13974 92
all 13975
imp 13976 92
s 1374
+ 13978 0
= 13979 6488
imp 13980 92
all 13981
imp 13982 92
s 13340
+ 13984 0
= 13985 13342
imp 13986 92
all 13987
imp 13988 92
imp 13983 13989
imp 13334 13990
s 1379
+ 13992 0
= 13993 6526
imp 13994 92
all 13995
imp 13996 92
s 13354
+ 13998 0
= 13999 13356
imp 14000 92
all 14001
imp 14002 92
imp 13997 14003
imp 217 14004
all 14005
= 592 6564
imp 14007 92
all 14008
imp 14009 92
+ 13451 0
= 14011 13368
imp 14012 92
all 14013
imp 14014 92
imp 14010 14015
imp 217 14016
all 14017
all 14018
= 14011 6718
imp 14020 92
all 14021
imp 14022 92
imp 3467 14023
imp 217 14024
all 14025
all 14026
all 14027
= 11648 6579
imp 14029 92
all 14030
imp 14031 92
imp 14032 92
imp 11667 92
= 10 6744
imp 14035 92
all 14036
imp 14037 92
imp 14034 14038
spec 568 6579 1453
spec 14039 45 14040
+ 8 275
+ 14042 6718
+ 14043 0
= 14044 6719
imp 14045 92
all 14046
imp 14047 92
= 13404 14043
imp 14049 92
all 14050
imp 14051 92
+ 20 570
+ 14053 6744
= 13421 14054
imp 14055 92
all 14056
imp 14057 92
+ 14054 0
= 14059 8
imp 14060 92
all 14061
imp 14062 92
imp 14063 13435
imp 14058 14064
+ 0 181
+ 14066 6579
spec 13450 14067 13454
spec 14065 6728 14068
= 13457 14067
spec 14050 1 1453
= 0 14043
= 14043 0
+ 58 5632
+ 14074 13630
+ 5632 4763
= 14076 3591
+ 5638 4768
= 14078 3603
+ 58 5638
+ 14080 13636
= 14081 3611
imp 14079 14082
imp 2745 14083
+ 5647 4776
= 14085 8
+ 58 5647
+ 14087 13643
= 14088 2767
imp 14086 14089
imp 2745 14090
all 14091
+ 5657 4785
= 14093 8
+ 58 5657
+ 14095 13651
= 14096 348
imp 14094 14097
imp 2772 14098
all 14099
all 14100
+ 3628 4312
+ 2787 14102
+ 14103 125
= 14104 8
+ 58 14103
+ 14106 2792
= 14107 348
imp 14105 14108
imp 2772 14109
all 14110
all 14111
all 14112
spec 2808 5632 2821
spec 14113 4763 14114
spec 14101 54 14115
spec 14092 3591 14116
spec 14084 0 14117
mp 2745 14118 2827
+ 5631 4265
= 14120 3590
+ 5637 4273
= 14122 3602
+ 5676 4818
= 14124 3670
imp 14123 14125
imp 2830 14126
+ 5646 4285
= 14128 8
+ 5683 4825
= 14130 2767
imp 14129 14131
imp 2830 14132
all 14133
+ 5656 4300
= 14135 8
+ 5691 4833
= 14137 348
imp 14136 14138
imp 2842 14139
all 14140
all 14141
+ 14102 125
= 14143 8
+ 51 14102
+ 14145 2850
= 14146 348
imp 14144 14147
imp 2842 14148
all 14149
all 14150
all 14151
spec 2866 5631 2879
spec 14152 4265 14153
spec 14142 54 14154
spec 14134 3590 14155
spec 14127 8 14156
mp 2830 14157 2885
+ 5715 2976
= 14159 3150
imp 4377 14160
imp 2745 14161
+ 5722 3310
= 14163 2767
imp 4382 14164
imp 2745 14165
all 14166
+ 5730 4391
= 14168 348
imp 4389 14169
imp 2772 14170
all 14171
all 14172
+ 58 4312
+ 14174 2792
= 14175 348
imp 4399 14176
imp 2772 14177
all 14178
all 14179
all 14180
spec 2808 2958 2821
spec 14181 2959 14182
spec 14173 54 14183
spec 14167 2761 14184
spec 14162 20 14185
mp 2745 14186 2827
mp 4376 14187 4416
mp 14121 14158 14188
mp 14077 14119 14189
= 14066 14074
+ 2732 5638
= 14042 14192
+ 14192 0
= 14043 14194
imp 7565 14195
imp 14193 14196
= 14053 8
= 14054 11
imp 7571 14199
imp 14198 14200
all 14201
+ 125 572
= 14203 8
+ 14203 20
= 14205 11
imp 613 14206
imp 14204 14207
all 14208
all 14209
spec 925 14066 1453
spec 14210 6579 14211
spec 14202 14074 14212
spec 14197 13630 14213
= 14042 0
+ 3598 5633
+ 3597 5632
= 14217 5632
+ 3605 5638
= 14219 5638
+ 3609 5641
= 14221 14080
imp 14220 14222
imp 2745 14223
+ 3618 5647
= 14225 8
+ 3622 5650
= 14227 2767
imp 14226 14228
imp 2745 14229
all 14230
+ 3635 5657
= 14232 8
+ 3639 5660
= 14234 348
imp 14233 14235
imp 2772 14236
all 14237
all 14238
spec 5093 5632 5094
spec 14239 54 14240
spec 14231 5632 14241
spec 14224 0 14242
mp 2745 14243 2827
+ 3596 5631
= 14245 5631
+ 3604 5637
= 14247 5637
+ 3671 5676
= 14249 5676
imp 14248 14250
imp 2947 14251
+ 3617 5646
= 14253 8
+ 3679 5683
= 14255 2965
imp 14254 14256
imp 2947 14257
all 14258
+ 3634 5656
= 14260 8
+ 3688 5691
= 14262 348
imp 14261 14263
imp 2970 14264
all 14265
all 14266
spec 5130 5631 5131
spec 14267 1 14268
spec 14259 5631 14269
spec 14252 8 14270
mp 2947 14271 3008
+ 2759 2958
= 14273 2958
+ 2774 2971
= 14275 2971
+ 3151 5715
= 14277 5715
imp 14276 14278
imp 2830 14279
+ 2788 2983
= 14281 8
+ 3718 5722
= 14283 2767
imp 14282 14284
imp 2830 14285
all 14286
+ 3633 4296
= 14288 8
+ 3727 5730
= 14290 348
imp 14289 14291
imp 2842 14292
all 14293
all 14294
spec 4101 2958 4102
spec 14295 54 14296
spec 14287 2958 14297
spec 14280 20 14298
mp 2830 14299 2885
+ 2831 3010
= 14301 3010
imp 2830 14302
imp 2947 14303
= 14301 2965
imp 2837 14305
imp 2947 14306
all 14307
= 14301 348
imp 2837 14309
imp 2970 14310
all 14311
all 14312
spec 4127 54 4128
spec 14313 1 14314
spec 14308 54 14315
spec 14304 125 14316
mp 2947 14317 3008
mp 2830 14318 2885
mp 14274 14300 14319
mp 14246 14272 14320
mp 14218 14244 14321
= 14042 5196
imp 2898 14323
imp 5195 14324
= 14053 11
imp 3945 14326
imp 40 14327
all 14328
spec 924 181 2903
spec 14329 3598 14330
spec 14325 5633 14331
mp 3756 14332 4556
mp 5764 14333 5906
subst 14215 14216 14074 14322 14334
mp 14191 14214 14335
mp 13685 14336 13756
subst 14073 14075 3592 14190 14337
refl 14067
law 14339
subst 14072 14067 3592 14338 14340
subst 13461 3592 14067 14341 13854
mp 14070 14071 14342
intro 14343
mp 14052 14069 14344
+ 14042 0
= 14346 6718
imp 14347 92
all 14348
imp 14349 92
+ 14053 0
= 14351 6744
imp 14352 92
all 14353
imp 14354 92
= 14059 11726
imp 14356 92
all 14357
imp 14358 92
imp 11667 14359
imp 14355 14360
+ 14203 0
= 14362 6768
imp 14363 92
all 14364
imp 14365 92
+ 14205 0
= 14367 11738
imp 14368 92
all 14369
imp 14370 92
imp 121 14371
imp 14366 14372
all 14373
+ 140 3449
+ 14375 0
= 14376 125
imp 14377 92
all 14378
imp 14379 92
+ 14375 20
+ 14381 0
= 14382 148
imp 14383 92
all 14384
imp 14385 92
imp 121 14386
imp 14380 14387
all 14388
all 14389
spec 157 14066 1453
spec 14390 6579 14391
spec 14374 6579 14392
spec 14361 45 14393
= 14351 148
imp 14395 92
all 14396
imp 14397 92
imp 6253 14398
imp 690 14399
spec 3414 181 3416
spec 14400 125 14401
mp 217 14402 1453
mp 3467 14403 1453
mp 14350 14394 14404
mp 14032 14405 1453
mp 14048 14345 14406
mp 13408 13409 14407
intro 14408
mp 14033 14041 14409
intro 14410
intro 14411
gen 14412
gen 14413
gen 14414
gen 14415
spec 14028 752 14416
spec 14019 898 14417
spec 14006 472 14418
spec 13991 439 14419
mp 13325 14420 1453
mp 13977 14421 1453
intro 14422
= 13979 470
imp 14424 92
all 14425
imp 14426 92
imp 6297 14427
imp 1721 14428
imp 3467 14429
= 973 437
imp 14431 92
all 14432
imp 14433 92
imp 121 14434
imp 343 14435
imp 2661 14436
all 14437
= 2666 125
imp 14439 92
all 14440
imp 14441 92
= 3469 161
imp 14443 92
all 14444
imp 14445 92
imp 121 14446
imp 343 14447
imp 14442 14448
all 14449
all 14450
spec 983 8 1453
spec 14451 20 14452
spec 14438 125 14453
spec 14430 125 14454
mp 1282 14455 1453
mp 656 14456 1453
mp 13889 14457 13921
mp 13977 14423 14458
intro 14459
mp 13325 14460 13967
intro 14461
intro 14462
mp 1290 13971 14463
intro 14464
intro 14465
intro 14466
gen 14467
gen 14468
gen 14469
gen 14470
gen 14471
gen 14472
mp 1301 13320 14473
intro 14474
mp 1304 6402 14475
intro 14476
mp 1307 2638 14477
intro 14478
intro 14479
spec 1341 0 1453
* 1115 125
= 62 14482
imp 14483 92
all 14484
imp 14485 92
imp 14486 1119
imp 1119 14486
imp 14488 92
imp 14487 14489
imp 252 1120
all 14491
* 1336 140
= 62 14493
imp 14494 92
all 14495
imp 14496 92
imp 14497 1340
imp 1340 14497
imp 14499 92
imp 14498 14500
imp 14501 92
imp 14492 14502
* 1107 20
= 62 14504
imp 14505 92
all 14506
imp 14507 92
imp 14508 1111
imp 1111 14508
imp 14510 92
imp 14509 14511
imp 14512 92
imp 802 14513
all 14514
spec 814 1074 1453
spec 14515 20 14516
spec 14503 0 14517
imp 371 816
all 14519
imp 829 771
imp 881 14521
spec 832 8 1673
spec 14522 20 14523
mp 252 14524 1453
imp 375 800
all 14526
imp 1692 14492
spec 836 20 1453
spec 14528 8 14529
imp 1347 1692
imp 1717 14531
imp 1721 14532
imp 1742 14533
= 437 1037
imp 1726 771
imp 14535 14536
imp 1810 14537
imp 1806 14538
all 14539
= 319 1056
imp 14541 92
all 14542
imp 14543 92
imp 1784 375
imp 1840 14545
all 14546
imp 14547 92
imp 14544 14548
imp 14549 92
imp 14550 92
imp 1912 14551
imp 14552 92
= 72 1056
= 73 1037
imp 14555 771
imp 14554 14556
imp 318 14557
imp 14553 14558
all 14559
all 14560
imp 1899 733
all 14562
imp 14563 92
imp 727 14564
imp 14565 92
imp 14566 92
imp 1908 14567
imp 14568 92
imp 1922 997
imp 318 14570
imp 14569 14571
all 14572
all 14573
all 14574
spec 1004 436 1453
spec 14575 140 14576
spec 14561 125 14577
spec 14540 20 14578
spec 14534 8 14579
mp 1359 14580 1453
mp 656 14581 1453
mp 1360 14582 1453
mp 1361 14583 1453
mp 14527 14530 14584
mp 14520 14525 14585
mp 818 14518 14586
mp 14487 1453 1453
intro 14588
intro 14589
mp 14490 14587 14590
intro 14591
dne 14592
* 1324 125
= 62 14594
imp 14595 92
all 14596
imp 14597 92
imp 1365 14497
imp 14598 14599
imp 1762 14600
imp 1058 14601
imp 1097 14602
imp 1764 14603
+ 1885 1212
+ 14605 1056
+ 1825 1771
+ 14607 1073
= 14606 14608
* 1746 20
= 62 14610
imp 14611 92
all 14612
imp 14613 92
* 1107 436
= 62 14615
imp 14616 92
all 14617
imp 14618 92
imp 1119 14619
imp 14614 14620
imp 14609 14621
imp 1311 14622
imp 1309 14623
imp 1766 14624
all 14625
+ 1941 1754
+ 14627 1073
+ 1885 1758
+ 14629 1095
= 14628 14630
* 1776 20
= 62 14632
imp 14633 92
all 14634
imp 14635 92
imp 1340 14598
imp 14636 14637
imp 14631 14638
imp 1097 14639
imp 1764 14640
imp 1823 14641
all 14642
all 14643
= 6417 1
* 1323 20
+ 1992 14646
+ 14647 125
+ 14627 1106
= 14648 14649
* 1832 20
= 62 14651
imp 14652 92
all 14653
imp 14654 92
+ 1105 140
= 62 14656
imp 14657 92
all 14658
imp 14659 92
* 1746 125
= 62 14661
imp 14662 92
all 14663
imp 14664 92
imp 14660 14665
imp 14655 14666
imp 14650 14667
imp 14645 14668
imp 1766 14669
imp 1883 14670
all 14671
all 14672
all 14673
* 1745 20
+ 2028 14675
+ 14676 125
+ 14647 140
= 14677 14678
* 1891 20
= 62 14680
imp 14681 92
all 14682
imp 14683 92
* 1776 125
= 62 14685
imp 14686 92
all 14687
imp 14688 92
imp 1036 14689
imp 14684 14690
imp 14679 14691
imp 1026 14692
imp 1823 14693
imp 1939 14694
all 14695
all 14696
all 14697
all 14698
* 1775 436
= 14700 1
* 1775 20
+ 2068 14702
+ 14703 125
+ 2028 1064
+ 14705 140
= 14704 14706
* 1947 20
= 62 14708
imp 14709 92
all 14710
imp 14711 92
+ 1831 728
* 14713 125
= 62 14714
imp 14715 92
all 14716
imp 14717 92
imp 1036 14718
imp 14712 14719
imp 14707 14720
imp 1026 14721
imp 14701 14722
imp 1990 14723
all 14724
all 14725
all 14726
all 14727
all 14728
+ 2100 1060
+ 14730 125
+ 2068 1064
+ 14732 140
= 14731 14733
* 1998 20
= 62 14735
imp 14736 92
all 14737
imp 14738 92
imp 14739 1151
imp 14734 14740
imp 1026 14741
imp 1025 14742
imp 2024 14743
all 14744
all 14745
all 14746
all 14747
all 14748
all 14749
* 1997 1037
= 14751 1
* 1997 8
+ 14753 1060
+ 14754 125
= 14755 1066
+ 2033 1056
* 14757 20
= 62 14758
imp 14759 92
all 14760
imp 14761 92
imp 14762 1151
imp 14756 14763
imp 1026 14764
imp 1025 14765
imp 14752 14766
all 14767
all 14768
all 14769
all 14770
all 14771
all 14772
all 14773
spec 1164 1106 1453
spec 14774 1095 14775
spec 14750 1073 14776
spec 14729 1056 14777
spec 14699 1037 14778
spec 14674 728 14779
spec 14644 20 14780
spec 14626 8 14781
spec 14604 0 14782
mp 1309 14783 1453
mp 1311 14784 1453
mp 1313 14785 1453
mp 1322 14786 1453
* 1336 8
= 2592 0
+ 12047 12178
= 0 14504
= 14504 0
+ 1095 1106
* 14793 8
+ 1106 1105
* 14795 20
= 14796 0
+ 1318 1314
+ 1758 1754
= 14799 0
+ 12047 1314
* 20 1106
+ 14802 1754
+ 14802 0
= 14803 14804
spec 12833 8 12834
refl 14801
law 14807
subst 14805 1314 12178 14806 14808
+ 0 1754
= 14799 14810
spec 12171 8 12172
refl 14798
law 14813
subst 14811 1318 12047 14812 14814
subst 14800 14801 14790 14809 14815
* 14795 0
+ 12170 1770
= 14817 14818
+ 1105 8
* 14820 0
+ 1770 62
= 14821 14822
all 14823
spec 83 1095 1453
spec 14824 1106 14825
spec 14819 8 14826
subst 14797 14798 14790 14816 14827
* 0 20
= 14504 14829
+ 1105 0
+ 0 1105
= 14831 14832
spec 18 1106 1453
spec 14833 1095 14834
refl 14788
law 14836
subst 14830 1336 14793 14835 14837
subst 14792 14794 14790 14828 14838
subst 14791 14788 14790 14839 14837
* 8 14793
+ 1106 0
* 20 14842
+ 14802 73
= 14843 14844
* 125 11
+ 161 319
= 14846 14847
all 14848
spec 77 8 1453
spec 14849 1095 14850
spec 14845 1106 14851
= 2592 73
refl 2587
law 14854
subst 14853 1336 14793 14835 14855
subst 14789 14841 14790 14852 14856
subst 14789 14790 14788 14840 14857
= 73 161
imp 14859 92
all 14860
imp 14861 92
imp 881 14862
spec 797 8 1569
spec 14863 1336 14864
mp 252 14865 1453
subst 432 2587 14788 14858 14866
mp 14508 14787 14867
mp 1127 14868 1453
mp 14486 14593 14869
mp 1119 14481 14870
= 0 159
refl 161
law 14873
subst 14872 161 898 1512 14874
spec 14863 125 14864
mp 252 14876 1453
subst 432 898 161 14875 14877
subst 432 161 140 1453 14878
mp 510 14871 14879
intro 14880
intro 14881
gen 14882
intro 14883
intro 14884
intro 14885
intro 14886
intro 14887
intro 14888
intro 14889
intro 14890
intro 14891
intro 14892
gen 14893
gen 14894
gen 14895
gen 14896
gen 14897
gen 14898
gen 14899
gen 14900
gen 14901
gen 14902
gen 14903
mp 1188 14480 14904
intro 14905
+ 1060 1064
* 936 20
+ 1697 3483
= 14909 0
+ 742 6438
= 0 1068
= 1068 0
* 5275 20
* 6678 125
= 14915 0
+ 1064 1060
+ 3483 1697
= 14918 0
+ 742 1060
+ 12104 1697
+ 12104 0
= 14921 14922
spec 12116 20 12117
refl 14920
law 14925
subst 14923 1060 6438 14924 14926
+ 0 1697
= 14918 14928
spec 11926 20 11927
refl 14917
law 14931
subst 14929 1064 742 14930 14932
subst 14919 14920 14911 14927 14933
* 6678 0
+ 940 1846
= 14935 14936
+ 1037 8
* 14938 0
+ 1846 62
= 14939 14940
all 14941
spec 83 436 1453
spec 14942 728 14943
spec 14937 20 14944
subst 14916 14917 14911 14934 14945
= 1068 1491
+ 0 1037
= 9940 14948
spec 18 728 1453
spec 14949 436 14950
refl 14908
law 14952
subst 14947 936 5275 14951 14953
subst 14913 14914 14911 14946 14954
subst 14912 14908 14911 14955 14953
+ 6438 742
+ 1223 0
= 14958 12373
spec 18 6438 1453
spec 14959 742 14960
+ 6438 1064
+ 1223 3483
= 14963 14958
refl 14962
law 14965
subst 14964 1064 742 14930 14966
+ 0 3483
= 14909 14968
refl 14907
law 14970
subst 14969 1060 6438 14924 14971
subst 14910 14962 14957 14967 14972
subst 14910 14957 14911 14961 14973
subst 14910 14911 14908 14956 14974
+ 1315 1319
= 62 14976
imp 14977 92
all 14978
imp 14979 92
+ 1060 1059
+ 14981 125
+ 1064 1063
+ 14983 140
= 14982 14984
* 1059 1063
= 14986 1
* 1060 1064
= 14988 1
* 1697 3483
= 14990 1
* 1315 1319
= 14992 1
= 1622 1
+ 1697 1315
+ 14995 140
+ 3483 1319
+ 14997 436
= 14996 14998
+ 1755 1759
= 62 15000
imp 15001 92
all 15002
imp 15003 92
= 62 936
imp 15005 92
all 15006
imp 15007 92
+ 6553 6551
= 62 15009
imp 15010 92
all 15011
imp 15012 92
imp 15008 15013
imp 15004 15014
imp 14999 15015
imp 14994 15016
imp 14993 15017
imp 14991 15018
* 6553 6551
= 15020 1
* 1755 1759
= 15022 1
= 1242 1
+ 6553 1755
+ 15025 8
+ 6551 1759
+ 15027 728
= 15026 15028
+ 1212 1771
= 62 15030
imp 15031 92
all 15032
imp 15033 92
= 62 8580
imp 15035 92
all 15036
imp 15037 92
+ 6586 6584
= 62 15039
imp 15040 92
all 15041
imp 15042 92
imp 15038 15043
imp 15034 15044
imp 15029 15045
imp 15024 15046
imp 15023 15047
imp 15021 15048
all 15049
* 6586 6584
= 15051 1
* 1212 1771
= 15053 1
+ 6586 1212
+ 15055 8
+ 6584 1771
+ 15057 20
= 15056 15058
+ 6450 6461
= 62 15060
imp 15061 92
all 15062
imp 15063 92
+ 6442 6431
= 62 15065
imp 15066 92
all 15067
imp 15068 92
imp 1015 15069
imp 15064 15070
imp 15059 15071
imp 1011 15072
imp 15054 15073
imp 15052 15074
all 15075
all 15076
* 6442 6431
= 15078 1
* 6450 125
= 15080 1
+ 6442 6450
+ 15082 8
+ 6431 125
+ 15084 20
= 15083 15085
+ 13265 140
= 62 15087
imp 15088 92
all 15089
imp 15090 92
+ 1238 1234
= 62 15092
imp 15093 92
all 15094
imp 15095 92
imp 1015 15096
imp 15091 15097
imp 15086 15098
imp 1011 15099
imp 15081 15100
imp 15079 15101
all 15102
all 15103
all 15104
* 1238 1234
= 15106 1
+ 1238 140
+ 15108 8
+ 1234 125
+ 15110 20
= 15109 15111
+ 6484 6480
= 62 15113
imp 15114 92
all 15115
imp 15116 92
imp 1015 15117
imp 1036 15118
imp 15112 15119
imp 1011 15120
imp 1026 15121
imp 15107 15122
all 15123
all 15124
all 15125
all 15126
* 6484 436
= 15128 1
+ 6484 140
+ 15130 8
= 15131 1030
+ 6521 728
= 62 15133
imp 15134 92
all 15135
imp 15136 92
imp 1015 15137
imp 1036 15138
imp 15132 15139
imp 1011 15140
imp 1026 15141
imp 15129 15142
all 15143
all 15144
all 15145
all 15146
all 15147
spec 1054 1060 1453
spec 15148 1064 15149
spec 15127 1059 15150
spec 15105 1063 15151
spec 15077 140 15152
spec 15050 125 15153
spec 15019 0 15154
= 14990 0
* 20 20
* 1024 15157
* 125 125
* 1312 15159
= 15160 0
* 1 15157
spec 52 15157 1453
* 0 15159
= 15160 15164
refl 15158
law 15166
subst 15165 1024 1 1453 15167
subst 15161 15162 1 15163 15168
* 20 6526
* 20 15170
= 0 15160
* 6526 15157
* 6564 15159
= 15174 0
* 20 6438
* 436 15176
* 125 1223
* 728 15178
= 15179 0
* 436 6438
* 20 15181
* 728 1223
* 125 15183
= 15184 319
= 15183 0
* 742 728
* 12104 0
* 125 940
= 15188 15189
spec 1503 436 1504
spec 15190 728 15191
* 1064 728
* 3483 1037
= 15194 12006
refl 15193
law 15196
subst 15195 1064 742 14930 15197
= 0 15194
* 3483 0
* 728 319
= 15200 15201
spec 12418 20 12419
spec 15202 728 15203
subst 15199 15193 15181 15204 15197
subst 15186 15193 15187 15198 15205
subst 15186 15187 15170 15192 15206
refl 15182
law 15208
subst 15185 15181 15170 15207 15209
* 742 6438
spec 15190 6438 15191
* 1064 6438
* 3483 1223
* 0 1223
= 15214 15215
refl 15213
law 15217
subst 15216 1064 742 14930 15218
= 0 15214
spec 15202 6438 15203
subst 15220 15213 15177 15221 15218
subst 15180 15213 15211 15219 15222
subst 15180 15211 15182 15212 15223
subst 15180 15182 15171 15210 15224
* 728 15157
* 436 15226
* 1037 15159
* 728 15228
= 15229 940
= 15228 0
* 20 1060
* 125 1697
= 15233 319
refl 15232
law 15235
subst 15234 1060 6438 14924 15236
* 6438 20
spec 12336 20 12337
* 1060 20
* 1697 125
= 15241 1491
refl 15240
law 15243
subst 15242 1060 6438 14924 15244
= 0 15241
* 1697 0
* 1037 319
= 15247 15248
spec 12126 20 12127
spec 15249 20 15250
subst 15246 15240 15226 15251 15244
subst 15231 15240 15238 15245 15252
subst 15231 15238 15232 15239 15253
subst 15231 15232 15176 15237 15254
refl 15227
law 15256
subst 15230 15226 15176 15255 15257
* 6564 0
* 728 1846
= 15259 15260
spec 12418 728 12419
spec 15261 15157 15262
subst 15175 15227 15177 15258 15263
subst 15175 15177 15171 15225 15264
spec 12116 436 12117
subst 15165 1024 6526 15266 15167
subst 15161 15173 15171 15265 15267
subst 15172 15158 15171 15268 15167
* 6438 742
* 1223 12104
= 15271 0
* 728 742
* 20 15273
* 1037 12104
* 125 15275
= 15276 319
= 15275 0
* 20 1024
* 125 1312
= 15280 319
refl 15279
law 15282
subst 15281 1024 6526 15266 15283
* 6438 436
spec 12336 436 12337
* 1060 436
* 1697 728
= 15288 11925
refl 15287
law 15290
subst 15289 1060 6438 14924 15291
= 0 15288
spec 15249 436 15250
subst 15293 15287 15273 15294 15291
subst 15278 15287 15285 15292 15295
subst 15278 15285 15279 15286 15296
subst 15278 15279 15170 15284 15297
refl 15274
law 15299
subst 15277 15273 15170 15298 15300
spec 12336 742 12337
subst 15272 15274 15171 15301 15302
* 6438 1064
* 1223 3483
= 15305 12334
refl 15304
law 15307
subst 15306 1064 742 14930 15308
* 0 3483
= 14990 15310
refl 14988
law 15312
subst 15311 1060 6438 14924 15313
subst 15156 15304 15270 15309 15314
subst 15156 15270 15171 15303 15315
subst 15156 15171 15158 15269 15316
subst 15156 15158 1 15169 15317
mp 14989 15155 15318
= 14992 0
* 8 8
* 1057 15321
* 1310 15157
= 15323 0
* 1 15321
spec 52 15321 1453
* 0 15157
= 15323 15327
refl 15322
law 15329
subst 15328 1057 1 1453 15330
subst 15324 15325 1 15326 15331
* 8 6597
* 8 15333
= 0 15323
* 6597 15321
* 6427 15157
= 15337 0
* 8 12008
* 1037 15339
* 20 12354
* 1056 15341
= 15342 0
* 1037 12008
* 8 15344
* 1056 12354
* 20 15346
= 15347 73
= 15346 0
* 12137 1056
* 20 1056
* 15351 0
* 20 6421
= 15352 15353
spec 1483 1037 1484
spec 15354 1056 15355
* 1063 1056
* 1319 1073
= 15358 12045
spec 11983 8 11984
refl 15357
law 15361
subst 15359 1063 12137 15360 15362
= 0 15358
* 1319 0
* 1056 73
= 15365 15366
spec 11996 8 11997
spec 15367 1056 15368
subst 15364 15357 15344 15369 15362
subst 15349 15357 15350 15363 15370
subst 15349 15350 15333 15356 15371
refl 15345
law 15373
subst 15348 15344 15333 15372 15374
* 12137 12008
spec 15354 12008 15355
* 1063 12008
* 1319 12354
* 0 12354
= 15379 15380
refl 15378
law 15382
subst 15381 1063 12137 15360 15383
= 0 15379
spec 15367 12008 15368
subst 15385 15378 15340 15386 15383
subst 15343 15378 15376 15384 15387
subst 15343 15376 15345 15377 15388
subst 15343 15345 15334 15375 15389
* 1056 15321
* 1037 15391
* 1073 15157
* 1056 15393
= 15394 6421
= 15393 0
* 8 1059
* 20 1315
= 15398 73
spec 12719 8 12720
refl 15397
law 15401
subst 15399 1059 12008 15400 15402
* 12008 8
* 20 1101
= 12357 15405
spec 1483 1056 1484
spec 15406 8 15407
* 1059 8
* 1315 20
= 15410 14829
refl 15409
law 15412
subst 15411 1059 12008 15400 15413
= 0 15410
* 1315 0
* 1073 73
= 15416 15417
spec 12729 8 12730
spec 15418 8 15419
subst 15415 15409 15391 15420 15413
subst 15396 15409 15404 15414 15421
subst 15396 15404 15397 15408 15422
subst 15396 15397 15339 15403 15423
refl 15392
law 15425
subst 15395 15391 15339 15424 15426
* 6427 0
* 1056 1101
= 15428 15429
spec 11996 1056 11997
spec 15430 15321 15431
subst 15338 15392 15340 15427 15432
subst 15338 15340 15334 15390 15433
spec 12719 1037 12720
subst 15328 1057 6597 15435 15330
subst 15324 15336 15334 15434 15436
subst 15335 15322 15334 15437 15330
* 12008 12137
* 12354 15351
= 15440 0
* 1056 12137
* 8 15442
* 1073 15351
* 20 15444
= 15445 73
= 15444 0
* 8 1057
* 20 1310
= 15449 73
refl 15448
law 15451
subst 15450 1057 6597 15435 15452
* 12008 1037
spec 15406 1037 15407
* 1059 1037
* 1315 1056
= 15457 11982
refl 15456
law 15459
subst 15458 1059 12008 15400 15460
= 0 15457
spec 15418 1037 15419
subst 15462 15456 15442 15463 15460
subst 15447 15456 15454 15461 15464
subst 15447 15454 15448 15455 15465
subst 15447 15448 15333 15453 15466
refl 15443
law 15468
subst 15446 15442 15333 15467 15469
spec 15406 12137 15407
subst 15441 15443 15334 15470 15471
* 12008 1063
* 12354 1319
= 15474 12357
refl 15473
law 15476
subst 15475 1063 12137 15360 15477
* 0 1319
= 14992 15479
refl 14986
law 15481
subst 15480 1059 12008 15400 15482
subst 15320 15473 15439 15478 15483
subst 15320 15439 15334 15472 15484
subst 15320 15334 15322 15438 15485
subst 15320 15322 1 15332 15486
mp 14987 15319 15487
mp 1026 15488 1453
= 14996 0
+ 1315 1697
+ 15491 140
= 15492 0
+ 1319 3483
+ 15494 436
= 15495 0
+ 742 140
+ 12137 15497
= 0 14998
= 14998 0
+ 12137 742
+ 15501 140
+ 15351 12104
+ 15503 0
+ 15351 14922
= 15504 15505
+ 11960 8
+ 15507 0
+ 11960 11
= 15508 15509
all 15510
spec 26 12137 1453
spec 15511 742 15512
spec 15506 140 15513
+ 0 436
= 14998 15515
= 14997 0
+ 742 12137
+ 0 12104
= 14922 15519
spec 18 742 1453
spec 15520 12137 15521
+ 742 1063
+ 12104 1319
= 15524 14922
refl 15523
law 15526
subst 15525 1063 12137 15360 15527
+ 0 1319
= 14997 15529
refl 14983
law 15531
subst 15530 1064 742 14930 15532
subst 15517 15523 15518 15528 15533
subst 15517 15518 15501 15522 15534
refl 14984
law 15536
subst 15516 14983 15501 15535 15537
subst 15500 15502 15498 15514 15538
subst 15499 14984 15498 15539 15537
= 15495 15515
= 15494 0
+ 12137 1064
+ 15351 3483
+ 15351 0
= 15544 15545
refl 15543
law 15547
subst 15546 1064 742 14930 15548
= 15494 14968
refl 1065
law 15551
subst 15550 1063 12137 15360 15552
subst 15542 15543 15501 15549 15553
refl 1066
law 15555
subst 15541 1065 15501 15554 15556
subst 15496 15502 15498 15514 15557
subst 15496 15498 14984 15540 15558
subst 15493 1066 14984 15559 1453
+ 6438 125
+ 12008 15561
= 0 15492
+ 12008 6438
+ 15564 125
+ 12354 1223
+ 15566 0
+ 12354 14958
= 15567 15568
+ 12091 8
+ 15570 0
+ 12091 11
= 15571 15572
all 15573
spec 26 12008 1453
spec 15574 6438 15575
spec 15569 125 15576
+ 0 140
= 15492 15578
= 15491 0
+ 12008 1060
+ 12354 1697
+ 12354 0
= 15582 15583
refl 15581
law 15585
subst 15584 1060 6438 14924 15586
= 15491 14928
refl 1061
law 15589
subst 15588 1059 12008 15400 15590
subst 15580 15581 15564 15587 15591
refl 1062
law 15593
subst 15579 1061 15564 15592 15594
subst 15493 15565 15562 15577 15595
subst 15563 1062 15562 15596 15594
= 14996 15578
= 14995 0
+ 6438 12008
spec 14959 12008 14960
+ 6438 1059
+ 1223 1315
= 15603 14958
refl 15602
law 15605
subst 15604 1059 12008 15400 15606
+ 0 1315
= 14995 15608
refl 14981
law 15610
subst 15609 1060 6438 14924 15611
subst 15599 15602 15600 15607 15612
subst 15599 15600 15564 15601 15613
refl 14982
law 15615
subst 15598 14981 15564 15614 15616
subst 15490 15565 15562 15577 15617
subst 15490 15562 1062 15597 15618
subst 15490 1062 14984 15560 15619
mp 14985 15489 15620
* 1123 8
+ 1059 1063
= 1075 0
+ 12137 12008
= 0 14976
= 14976 0
+ 12008 12137
+ 0 12354
= 15583 15629
spec 18 12008 1453
spec 15630 12137 15631
+ 12008 1063
+ 12354 1319
= 15634 15583
refl 15633
law 15636
subst 15635 1063 12137 15360 15637
= 14976 15529
refl 15623
law 15640
subst 15639 1059 12008 15400 15641
subst 15627 15633 15628 15638 15642
subst 15627 15628 15625 15632 15643
subst 15626 15623 15625 15644 15641
* 6680 8
* 6703 20
= 15647 0
+ 1063 1059
+ 1319 1315
= 15650 0
+ 12137 1059
+ 15351 1315
= 15653 15545
refl 15652
law 15655
subst 15654 1059 12008 15400 15656
= 15650 15608
refl 15649
law 15659
subst 15658 1063 12137 15360 15660
subst 15651 15652 15625 15657 15661
* 6703 0
+ 6421 1101
= 15663 15664
+ 1073 8
* 15666 0
+ 1101 62
= 15667 15668
all 15669
spec 83 1037 1453
spec 15670 1056 15671
spec 15665 8 15672
subst 15648 15649 15625 15662 15673
= 1075 14829
+ 0 1073
= 13948 15676
spec 18 1056 1453
spec 15677 1037 15678
refl 15622
law 15680
subst 15675 1123 6680 15679 15681
subst 15624 15646 15625 15674 15682
subst 15624 15625 15623 15645 15683
subst 432 15622 15623 15684 1453
mp 14980 15621 15685
mp 1036 15686 1453
subst 432 14907 14908 14975 15687
intro 15688
intro 15689
intro 15690
intro 15691
intro 15692
intro 15693
gen 15694
gen 15695
gen 15696
gen 15697
gen 15698
gen 15699
gen 15700
gen 15701
gen 15702
mp 1165 14906 15703
intro 15704
spec 1334 0 1453
imp 14598 1328
imp 1328 14598
imp 15708 92
imp 15707 15709
imp 15710 92
imp 818 15711
imp 14614 1750
imp 1750 14614
imp 15714 92
imp 15713 15715
imp 15716 92
imp 802 15717
all 15718
spec 814 1336 1453
spec 15719 8 15720
spec 15712 0 15721
imp 1692 771
imp 877 15723
spec 832 20 1673
spec 15724 8 15725
mp 371 15726 1453
mp 14527 15727 14584
mp 802 15722 15728
mp 14509 1453 1453
intro 15730
intro 15731
mp 14512 15729 15732
intro 15733
dne 15734
imp 1365 14598
imp 14497 15736
imp 1762 15737
imp 1058 15738
imp 1097 15739
imp 1764 15740
imp 1119 14614
imp 14619 15742
imp 14609 15743
imp 1311 15744
imp 1309 15745
imp 1766 15746
all 15747
imp 1340 14636
imp 14598 15749
imp 14631 15750
imp 1097 15751
imp 1764 15752
imp 1823 15753
all 15754
all 15755
imp 14660 14655
imp 14665 15757
imp 14650 15758
imp 14645 15759
imp 1766 15760
imp 1883 15761
all 15762
all 15763
all 15764
imp 1036 14684
imp 14689 15766
imp 14679 15767
imp 1026 15768
imp 1823 15769
imp 1939 15770
all 15771
all 15772
all 15773
all 15774
imp 1036 14712
imp 14718 15776
imp 14707 15777
imp 1026 15778
imp 14701 15779
imp 1990 15780
all 15781
all 15782
all 15783
all 15784
all 15785
imp 1036 14739
imp 1072 15787
imp 14734 15788
imp 1026 15789
imp 1025 15790
imp 2024 15791
all 15792
all 15793
all 15794
all 15795
all 15796
all 15797
imp 1036 14762
imp 1072 15799
imp 14756 15800
imp 1026 15801
imp 1025 15802
imp 14752 15803
all 15804
all 15805
all 15806
all 15807
all 15808
all 15809
all 15810
spec 1093 1106 1453
spec 15811 1095 15812
spec 15798 1073 15813
spec 15786 1056 15814
spec 15775 1037 15815
spec 15765 728 15816
spec 15756 20 15817
spec 15748 8 15818
spec 15741 0 15819
mp 1309 15820 1453
mp 1311 15821 1453
mp 1313 15822 1453
mp 1322 15823 1453
* 20 1074
* 125 1115
= 15826 0
+ 15351 12354
= 0 14482
= 14482 0
* 6770 125
= 15831 0
+ 1759 1755
= 15833 0
+ 11960 1755
+ 11960 0
= 15835 15836
spec 11915 20 11916
refl 15653
law 15839
subst 15837 1315 12354 15838 15840
+ 0 1755
= 15833 15842
spec 12719 20 12720
refl 15650
law 15845
subst 15843 1319 15351 15844 15846
subst 15834 15653 15828 15841 15847
* 6770 0
+ 1101 1098
= 15849 15850
+ 1095 8
* 15852 0
+ 1098 62
= 15853 15854
all 15855
spec 83 1056 1453
spec 15856 1073 15857
spec 15851 20 15858
subst 15832 15650 15828 15848 15859
= 14482 1491
+ 1095 0
+ 0 1095
= 15862 15863
spec 18 1073 1453
spec 15864 1056 15865
refl 1075
law 15867
subst 15861 1074 6703 15866 15868
subst 15830 15647 15828 15860 15869
subst 15829 1075 15828 15870 15868
* 20 6703
* 125 13948
+ 11960 319
= 15873 15874
* 140 11
+ 470 472
= 15876 15877
all 15878
spec 77 20 1453
spec 15879 1056 15880
spec 15875 1073 15881
= 15826 319
refl 15825
law 15884
subst 15883 1074 6703 15866 15885
subst 15827 15872 15828 15882 15886
subst 15827 15828 1075 15871 15887
= 73 470
imp 15889 92
all 15890
imp 15891 92
imp 877 15892
spec 797 20 1569
spec 15893 1074 15894
mp 371 15895 1453
subst 432 15825 1075 15888 15896
mp 14486 15824 15897
mp 1127 15898 1453
mp 14508 15735 15899
mp 1111 15706 15900
= 0 597
refl 539
law 15903
subst 15902 539 752 1522 15904
spec 15893 125 15894
mp 371 15906 1453
subst 432 752 539 15905 15907
subst 432 539 436 1453 15908
mp 732 15901 15909
intro 15910
intro 15911
gen 15912
intro 15913
intro 15914
intro 15915
intro 15916
intro 15917
intro 15918
intro 15919
intro 15920
intro 15921
intro 15922
gen 15923
gen 15924
gen 15925
gen 15926
gen 15927
gen 15928
gen 15929
gen 15930
gen 15931
gen 15932
gen 15933
mp 1150 15705 15934
intro 15935
= 0 1075
subst 15937 15622 15625 15683 15681
subst 15627 15625 15622 15938 15644
= 62 14909
imp 15940 92
all 15941
imp 15942 92
= 15492 15495
imp 15008 15004
imp 15013 15945
imp 15944 15946
imp 14994 15947
imp 14991 15948
imp 14993 15949
+ 1755 6553
+ 15951 8
+ 1759 6551
+ 15953 728
= 15952 15954
imp 15038 15034
imp 15043 15956
imp 15955 15957
imp 15024 15958
imp 15021 15959
imp 15023 15960
all 15961
+ 1212 6586
+ 15963 8
+ 1771 6584
+ 15965 20
= 15964 15966
imp 1015 15064
imp 15069 15968
imp 15967 15969
imp 1011 15970
imp 15052 15971
imp 15054 15972
all 15973
all 15974
* 6450 6461
= 15976 1
* 6442 125
= 15978 1
+ 6450 6442
+ 15980 8
+ 6461 125
+ 15982 20
= 15981 15983
= 62 15108
imp 15985 92
all 15986
imp 15987 92
+ 13265 6500
= 62 15989
imp 15990 92
all 15991
imp 15992 92
imp 1015 15993
imp 15988 15994
imp 15984 15995
imp 1011 15996
imp 15979 15997
imp 15977 15998
all 15999
all 16000
all 16001
* 13265 6500
= 16003 1
+ 15087 8
+ 6500 125
+ 16006 20
= 16005 16007
* 1745 1037
+ 16009 6539
= 62 16010
imp 16011 92
all 16012
imp 16013 92
imp 1015 16014
imp 1036 16015
imp 16008 16016
imp 1011 16017
imp 1026 16018
imp 16004 16019
all 16020
all 16021
all 16022
all 16023
* 16009 436
= 16025 1
+ 16009 140
+ 16027 8
= 16028 1030
* 1775 1056
+ 16030 728
= 62 16031
imp 16032 92
all 16033
imp 16034 92
imp 1015 16035
imp 1036 16036
imp 16029 16037
imp 1011 16038
imp 1026 16039
imp 16026 16040
all 16041
all 16042
all 16043
all 16044
all 16045
spec 1054 1059 1453
spec 16046 1063 16047
spec 16024 1060 16048
spec 16002 1064 16049
spec 15975 140 16050
spec 15962 125 16051
spec 15950 0 16052
mp 14987 16053 15487
mp 14989 16054 15318
mp 1026 16055 1453
mp 1067 16056 1453
= 0 14909
subst 16058 14907 14911 14974 14971
subst 14913 14911 14907 16059 14955
subst 432 14908 14907 16060 1453
mp 15943 16057 16061
mp 1036 16062 1453
subst 432 15623 15622 15939 16063
intro 16064
intro 16065
intro 16066
intro 16067
intro 16068
intro 16069
gen 16070
gen 16071
gen 16072
gen 16073
gen 16074
gen 16075
gen 16076
gen 16077
gen 16078
mp 1094 15936 16079
intro 16080
= 728 1
imp 16082 92
= 436 1
+ 1027 125
= 62 16085
imp 16086 92
all 16087
imp 16088 92
+ 1037 436
+ 16090 20
= 62 16091
imp 16092 92
all 16093
imp 16094 92
imp 1923 92
all 16096
imp 16097 92
+ 1056 8
= 73 16099
imp 16100 92
all 16101
imp 16102 92
imp 432 16103
imp 16098 16104
spec 872 0 1453
spec 871 728 16106
spec 16105 436 16107
= 62 16090
imp 16109 92
all 16110
imp 16111 92
imp 16103 16098
imp 432 16113
spec 418 0 1453
spec 417 728 16115
spec 16114 140 16116
imp 375 92
imp 510 16118
imp 510 92
imp 732 16120
imp 16121 92
imp 15008 16122
imp 14994 16123
imp 1332 1016
imp 16125 92
imp 15038 16126
imp 15024 16127
all 16128
spec 1022 140 1453
spec 16129 125 16130
spec 16124 0 16131
mp 1026 16132 1453
mp 1036 16133 1453
mp 510 1453 1453
intro 16135
intro 16136
mp 16119 16134 16137
intro 16138
dne 16139
mp 510 16117 16140
+ 1056 728
+ 16142 8
= 73 16143
imp 16144 92
all 16145
imp 16146 92
= 73 16142
imp 16148 92
all 16149
imp 16150 92
imp 16147 16151
imp 432 16152
spec 417 1027 16115
spec 16153 8 16154
= 539 1
= 62 938
imp 16157 92
all 16158
imp 16159 92
imp 371 92
imp 375 16161
imp 16162 92
imp 16160 16163
imp 16156 16164
= 470 1
= 62 5361
imp 16167 92
all 16168
imp 16169 92
imp 510 1016
imp 16171 92
imp 16170 16172
imp 16166 16173
all 16174
spec 1022 20 1453
spec 16175 8 16176
spec 16165 0 16177
mp 1011 16178 1453
mp 1015 16179 1453
mp 252 1453 1453
intro 16181
intro 16182
mp 1017 16180 16183
intro 16184
dne 16185
mp 252 16155 16186
mp 16095 16187 1453
mp 16112 16141 16188
mp 1332 16108 16189
mp 732 16190 1453
intro 16191
= 0 16091
refl 1028
law 16194
subst 16193 1028 1030 1453 16195
subst 432 1030 1028 16196 1453
mp 16095 16192 16197
intro 16198
= 62 1027
imp 16200 92
all 16201
imp 16202 92
= 73 16090
imp 16204 92
all 16205
imp 16206 92
+ 16090 8
= 73 16208
imp 16209 92
all 16210
imp 16211 92
imp 432 16212
imp 16207 16213
spec 871 1029 16106
spec 16214 20 16215
imp 14555 92
all 16217
imp 16218 92
= 73 14938
imp 16220 92
all 16221
imp 16222 92
imp 432 16223
imp 16219 16224
spec 871 436 16106
spec 16225 125 16226
mp 732 16227 1453
mp 16119 16134 1580
intro 16229
dne 16230
mp 375 16228 16231
mp 16203 16216 16232
mp 371 1453 1453
intro 16234
intro 16235
mp 1017 16180 16236
intro 16237
dne 16238
mp 371 16233 16239
mp 16089 16199 16240
intro 16241
= 0 728
refl 436
law 16244
subst 16243 436 1 1453 16245
spec 105 0 1453
subst 432 1 436 16246 16247
mp 732 16242 16248
intro 16249
= 1846 1
= 1037 1
imp 16252 92
imp 16253 204
imp 16251 16254
spec 1009 728 1453
spec 16255 436 16256
mp 1025 16257 1453
mp 16083 16258 1453
mp 16084 16250 16259
mp 1042 1453 16260
intro 16261
mp 1332 16108 1453
imp 16223 16219
imp 432 16264
spec 417 436 16115
spec 16265 125 16266
mp 375 16267 16231
imp 16212 16207
imp 432 16269
spec 417 1029 16115
spec 16270 20 16271
mp 371 16272 16239
mp 16089 16273 1453
mp 16203 16268 16274
mp 732 16263 16275
intro 16276
subst 432 1028 1030 1453 1453
mp 16089 16277 16278
intro 16279
imp 432 16147
imp 16151 16281
spec 871 1027 16106
spec 16282 8 16283
spec 16105 140 16107
mp 1332 16285 1453
mp 510 16286 16140
mp 16112 16284 16287
mp 252 16288 16186
mp 16095 16280 16289
intro 16290
= 0 1037
refl 728
law 16293
subst 16292 728 1 1453 16294
subst 432 1 728 16295 16247
mp 1332 16291 16296
mp 1042 1453 16297
intro 16298
mp 16083 16262 16299
intro 16300
dne 16301
intro 16302
intro 16303
intro 16304
intro 16305
intro 16306
intro 16307
gen 16308
gen 16309
gen 16310
gen 16311
gen 16312
gen 16313
gen 16314
mp 1055 16081 16315
intro 16316
= 919 126
refl 21
law 16319
subst 16318 8 1 1453 16320
subst 3273 4220 20 4222 16321
subst 432 21 20 16322 1453
mp 371 1453 16323
refl 8
law 16325
subst 338 8 1 1453 16326
subst 432 1 8 16327 16247
mp 252 16324 16328
intro 16329
intro 16330
= 319 1
imp 650 92
imp 16333 204
imp 16332 16334
spec 1009 20 1453
spec 16335 8 16336
mp 1011 16337 1453
mp 714 16338 1453
mp 337 16331 16339
mp 1018 1453 16340
intro 16341
subst 313 20 1 1453 6315
subst 432 1 20 16343 16247
mp 371 1453 16344
= 919 45
subst 16346 20 1 1453 16320
subst 3273 3092 8 3093 16347
subst 432 21 8 16348 1453
mp 252 16345 16349
intro 16350
mp 1018 1453 16351
intro 16352
mp 714 16342 16353
intro 16354
dne 16355
intro 16356
intro 16357
gen 16358
gen 16359
gen 16360
mp 1023 16317 16361
intro 16362
= 1 62
imp 3208 92
imp 267 16365
spec 202 1 1453
spec 16366 62 16367
= 263 161
imp 16369 92
all 16370
imp 16371 92
imp 267 16372
imp 318 16373
spec 867 8 1453
spec 16374 0 16375
= 1 8
imp 16377 92
= 5 20
imp 16379 92
all 16380
imp 16381 92
imp 16365 267
imp 115 16383
spec 223 1 1453
spec 16384 8 16385
spec 115 8 1453
mp 16382 16386 16387
subst 204 1 8 1453 3387
mp 337 1453 16389
intro 16390
mp 16378 16388 16391
mp 343 16376 16392
spec 16384 0 16385
spec 115 0 1453
mp 115 16394 16395
subst 204 1 0 1453 3387
mp 204 1453 16397
intro 16398
mp 16365 16396 16399
mp 267 16393 16400
mp 864 16368 16401
= 0 72
refl 62
law 16404
subst 16403 62 1 1453 16405
mp 16364 16402 16406
intro 16407
dne 16408
mp 204 1453 16409
intro 16410
mp 204 1453 1453
intro 16412
mp 205 16411 16413
intro 16414
dne 16415
intro 16416
intro 16417
gen 16418
gen 16419
mp 1010 16363 16420
intro 16421
spec 859 0 1453
* 140 54
= 1393 16424
imp 16425 92
all 16426
imp 16427 92
= 140 1
imp 16429 92
* 1064 0
= 16431 437
imp 16432 92
all 16433
imp 16434 92
imp 16435 432
imp 16430 16436
imp 16084 92
* 1060 0
= 16439 1242
imp 16440 92
all 16441
imp 16442 92
imp 16443 432
imp 16438 16444
all 16445
spec 718 125 1453
spec 16446 0 16447
spec 16437 54 16448
= 1 125
spec 16366 125 16367
mp 656 16451 1453
= 0 140
refl 125
law 16454
subst 16453 125 1 1453 16455
mp 16450 16452 16456
intro 16457
mp 16333 16449 16458
= 16431 8
imp 16460 92
all 16461
imp 16462 92
* 125 54
= 0 16424
spec 56 125 1453
refl 16464
law 16467
subst 16465 16464 125 16466 16468
= 1393 436
imp 16470 92
all 16471
imp 16472 92
= 1393 728
imp 16474 92
all 16475
imp 16476 92
mp 1356 1453 1453
intro 16478
intro 16479
mp 1358 1453 16480
intro 16481
dne 16482
mp 1353 1453 1453
intro 16484
intro 16485
mp 1355 16483 16486
intro 16487
dne 16488
spec 1352 319 16489
imp 432 16435
imp 432 16443
all 16492
spec 712 125 1453
spec 16493 0 16494
spec 16491 20 16495
mp 371 16496 1453
subst 16463 539 436 1453 16497
mp 16477 16490 16498
spec 16491 8 16495
mp 252 16500 1453
subst 16463 161 140 1453 16501
mp 16473 16499 16502
subst 16463 125 16464 16469 16503
mp 16428 16459 16504
mp 779 16423 16505
intro 16506
intro 16507
gen 16508
intro 16509
intro 16510
intro 16511
intro 16512
gen 16513
gen 16514
gen 16515
gen 16516
gen 16517
mp 1005 16422 16518
intro 16519
spec 14526 0 1453
imp 988 371
imp 371 988
imp 16523 92
imp 16522 16524
imp 252 1112
all 16526
imp 1626 375
imp 375 1626
imp 16529 92
imp 16528 16530
imp 16531 92
imp 16527 16532
imp 252 1333
all 16534
= 62 1060
imp 16536 92
all 16537
imp 16538 92
imp 16539 252
imp 252 16539
imp 16541 92
imp 16540 16542
imp 16543 92
imp 16535 16544
all 16545
spec 826 125 1453
spec 16546 20 16547
spec 16533 0 16548
imp 371 1120
all 16550
spec 14522 125 14523
mp 252 16552 1453
imp 510 800
all 16554
imp 1690 16527
spec 836 125 1453
spec 16556 8 16557
mp 16555 16558 1453
mp 16551 16553 16559
mp 14492 16549 16560
mp 16522 1453 1453
intro 16562
intro 16563
mp 16525 16561 16564
intro 16565
dne 16566
mp 988 16567 1453
mp 371 16521 16568
mp 252 16569 1453
intro 16570
intro 16571
gen 16572
intro 16573
intro 16574
gen 16575
gen 16576
gen 16577
mp 995 16520 16578
intro 16579
* 570 20
+ 16581 0
= 16582 161
imp 16583 92
all 16584
imp 16585 92
= 973 16581
imp 16587 92
all 16588
imp 16589 92
s 2388
+ 16591 0
* 572 125
= 16592 16593
imp 16594 92
all 16595
imp 16596 92
+ 16593 0
= 16598 8
imp 16599 92
all 16600
imp 16601 92
= 16592 8
imp 16603 92
all 16604
imp 16605 92
imp 16602 16606
imp 16597 16607
* 728 140
s 16609
+ 16610 0
= 16611 20
imp 16612 92
all 16613
imp 16614 92
= 16611 8
imp 16616 92
all 16617
imp 16618 92
imp 121 16619
imp 16615 16620
all 16621
* 275 8
spec 138 954 1453
spec 16622 16623 16624
spec 16608 73 16625
+ 159 54
+ 16627 0
= 16628 16581
imp 16629 92
all 16630
imp 16631 92
= 973 16627
imp 16633 92
all 16634
imp 16635 92
+ 2388 54
= 16592 16637
imp 16638 92
all 16639
imp 16640 92
+ 16637 0
= 16642 8
imp 16643 92
all 16644
imp 16645 92
imp 16646 16606
imp 16641 16647
+ 161 54
spec 16622 16649 16624
spec 16648 16623 16650
= 954 16649
= 972 0
imp 16653 16606
spec 123 954 1453
spec 16654 16649 16655
+ 54 898
= 0 16627
= 16627 0
+ 898 54
= 13326 12667
spec 18 898 1453
spec 16661 54 16662
+ 0 54
= 16627 16664
refl 16649
law 16666
subst 16665 161 898 1512 16667
subst 16659 16660 16657 16663 16668
subst 16658 16649 16657 16669 16667
s 898
+ 747 54
= 0 16672
= 16672 0
+ 898 1
s 16675
+ 747 1
s 16677
= 16678 206
add0 898
law 16680
refl 16676
law 16682
subst 16679 16675 898 16681 16683
addS 898 1
law 16685
subst 16674 16676 16671 16684 16686
refl 16660
law 16688
subst 16673 16660 16671 16687 16689
= 972 206
refl 954
law 16692
subst 16691 161 898 1512 16693
subst 16653 16671 16660 16690 16694
subst 16653 16660 16657 16663 16695
subst 16653 16657 16649 16670 16696
mp 16652 16656 16697
mp 16636 16651 16698
+ 159 20
+ 16700 0
= 16701 16581
imp 16702 92
all 16703
imp 16704 92
= 16628 16700
imp 16706 92
all 16707
imp 16708 92
+ 2388 125
= 16642 16710
imp 16711 92
all 16712
imp 16713 92
+ 16710 0
= 16715 8
imp 16716 92
all 16717
imp 16718 92
imp 16719 16646
imp 16714 16720
+ 16609 54
+ 16722 0
= 16723 20
imp 16724 92
all 16725
imp 16726 92
= 16723 8
imp 16728 92
all 16729
imp 16730 92
imp 121 16731
imp 16727 16732
all 16733
+ 161 8
spec 138 16649 1453
spec 16734 16735 16736
spec 16721 16623 16737
= 160 159
imp 16739 92
all 16740
imp 16741 92
+ 2388 0
= 16743 2388
imp 16744 92
all 16745
imp 16746 92
+ 2388 8
= 16642 16748
imp 16749 92
all 16750
imp 16751 92
imp 267 16752
imp 16747 16753
+ 16609 0
= 16755 16609
imp 16756 92
all 16757
imp 16758 92
+ 16609 20
+ 16760 0
+ 16609 8
= 16761 16762
imp 16763 92
all 16764
imp 16765 92
imp 121 16766
imp 16759 16767
all 16768
* 1037 436
+ 16770 0
= 16771 125
imp 16772 92
all 16773
imp 16774 92
+ 16770 20
+ 16776 0
= 16777 148
imp 16778 92
all 16779
imp 16780 92
imp 121 16781
imp 16775 16782
all 16783
all 16784
spec 157 161 1453
spec 16785 161 16786
spec 16769 54 16787
spec 16754 8 16788
spec 110 161 1453
mp 16742 16789 16790
mp 343 16791 1453
mp 16709 16738 16792
= 16735 16623
= 16700 0
imp 16795 16719
spec 123 16735 1453
spec 16796 16623 16797
+ 8 898
= 0 16581
= 16581 0
* 3026 8
* 4260 20
= 16803 0
+ 2732 161
+ 2747 159
= 16806 0
+ 8 161
+ 20 159
= 16809 28
refl 16808
law 16811
subst 16810 161 898 1512 16812
+ 0 159
= 16806 16814
refl 16805
law 16816
subst 16815 2732 8 3102 16817
subst 16807 16808 16799 16813 16818
* 4260 0
+ 58 472
= 16820 16821
* 2937 0
+ 58 62
= 16823 16824
all 16825
spec 83 54 1453
spec 16826 125 16827
spec 16822 8 16828
subst 16804 16805 16799 16819 16829
= 16581 14829
+ 125 54
= 141 15578
spec 18 125 1453
spec 16833 54 16834
+ 140 54
= 0 16836
= 16836 0
s 4480
s 8610
= 16840 206
refl 16839
law 16842
subst 16841 4480 125 4482 16843
addS 125 1
law 16845
subst 16838 16839 275 16844 16846
refl 16832
law 16848
subst 16837 16832 275 16847 16849
subst 3945 16832 3026 16835 16850
refl 16623
law 16852
subst 16831 275 3026 16851 16853
subst 16801 16802 16799 16830 16854
subst 16800 16623 16799 16855 16853
+ 898 8
spec 16661 8 16662
= 16700 45
refl 16735
law 16860
subst 16859 161 898 1512 16861
subst 16795 16857 16799 16858 16862
subst 16795 16799 16623 16856 16863
mp 16794 16798 16864
mp 16705 16793 16865
mp 16632 16699 16866
mp 16590 16626 16867
= 2666 140
imp 16869 92
all 16870
imp 16871 92
= 16598 470
imp 16873 92
all 16874
imp 16875 92
imp 134 16876
imp 16872 16877
= 3450 436
imp 16879 92
all 16880
imp 16881 92
* 3449 20
+ 16883 0
= 16884 437
imp 16885 92
all 16886
imp 16887 92
imp 121 16888
imp 16882 16889
all 16890
* 5276 20
+ 16892 0
= 16893 161
imp 16894 92
all 16895
imp 16896 92
imp 121 16897
imp 6368 16898
all 16899
all 16900
spec 170 275 1453
spec 16901 20 16902
spec 16891 8 16903
spec 16878 0 16904
mp 971 16905 1453
mp 121 16906 1453
mp 16586 16868 16907
intro 16908
intro 16909
intro 16910
gen 16911
gen 16912
gen 16913
gen 16914
mp 984 16580 16915
intro 16916
imp 690 92
spec 5449 20 5450
= 955 161
imp 16920 92
all 16921
imp 16922 92
spec 194 73 1453
= 298 161
imp 16925 92
all 16926
imp 16927 92
= 973 539
imp 16929 92
all 16930
imp 16931 92
= 540 8
imp 16933 92
all 16934
imp 16935 92
= 973 8
imp 16937 92
all 16938
imp 16939 92
imp 16936 16940
imp 16932 16941
= 16592 20
imp 16943 92
all 16944
imp 16945 92
imp 121 16606
imp 16946 16947
all 16948
s 73
spec 138 16950 1453
spec 16949 62 16951
spec 16942 73 16952
mp 959 16953 1453
= 540 470
imp 16955 92
all 16956
imp 16957 92
imp 121 16958
imp 3405 16959
spec 13906 0 13917
spec 16960 0 16961
mp 690 16962 1453
mp 110 16963 6386
mp 16928 16954 16964
mp 16923 16924 16965
intro 16966
mp 16918 16919 16967
intro 16968
gen 16969
gen 16970
gen 16971
mp 967 16917 16972
intro 16973
+ 1063 436
+ 1242 140
+ 16975 16976
= 16977 0
* 936 0
+ 16979 938
* 1038 8
+ 16981 1032
= 16982 0
+ 73 938
+ 161 1032
+ 161 0
= 16985 16986
refl 16984
law 16988
subst 16987 938 8 1453 16989
+ 67 1032
= 16982 16991
refl 16980
law 16993
subst 16992 936 20 1453 16994
subst 16983 16984 348 16990 16995
+ 11925 3544
+ 2405 16997
= 0 16982
+ 2405 11925
+ 17000 3544
+ 6422 12137
+ 17002 0
+ 12137 0
+ 6422 17004
= 17003 17005
+ 11901 0
+ 1220 11
= 17007 17008
all 17009
spec 26 2405 1453
spec 17010 11925 17011
spec 17006 3544 17012
+ 17000 938
+ 17002 1032
= 17015 17003
= 1190 15515
spec 18 140 1453
spec 17017 125 17018
refl 17014
law 17020
subst 17016 938 3544 17019 17021
+ 0 1032
= 16982 17023
= 16981 0
* 5275 0
* 6678 8
= 17027 0
+ 439 940
+ 1242 1063
= 17030 0
+ 2405 940
+ 6422 1063
+ 6422 0
= 17033 17034
refl 17032
law 17036
subst 17035 940 11925 12147 17037
+ 0 1063
= 17030 17039
refl 17029
law 17041
subst 17040 439 2405 11928 17042
subst 17031 17032 17000 17038 17043
spec 14937 0 14944
subst 17028 17029 17000 17044 17045
= 16981 67
refl 16979
law 17048
subst 17047 936 5275 14951 17049
subst 17025 17026 17000 17046 17050
subst 17024 16979 17000 17051 16994
subst 16983 17014 17001 17022 17052
subst 16983 17001 16998 17013 17053
subst 16999 16980 16998 17054 16994
+ 11925 140
+ 2405 125
+ 17056 17057
+ 12137 436
+ 6422 140
+ 17059 17060
= 17061 0
+ 2405 3544
+ 11925 17063
+ 12137 17034
= 17065 17005
+ 15351 11
+ 8 15545
= 17067 17068
all 17069
spec 37 11925 1453
spec 17070 2405 17071
spec 17066 3544 17072
+ 140 17057
+ 11925 17074
+ 436 17060
+ 12137 17076
= 17077 17004
= 17076 0
+ 2405 938
+ 6422 1032
= 17081 17034
refl 17080
law 17083
subst 17082 938 3544 17019 17084
+ 436 17034
+ 6422 1190
= 17086 17087
+ 728 11
+ 8 1265
= 17089 17090
all 17091
spec 37 140 1453
spec 17092 2405 17093
spec 17088 125 17094
subst 17079 17080 17063 17085 17095
refl 17075
law 17097
subst 17078 17074 17063 17096 17098
+ 17059 0
+ 12137 1190
= 17100 17101
+ 15351 8
+ 17103 0
= 17104 17067
all 17105
spec 26 11925 1453
spec 17106 140 17107
spec 17102 17057 17108
subst 17062 17075 17064 17099 17109
subst 17062 17064 16998 17073 17110
+ 17056 942
+ 17059 16976
= 17113 17100
= 16976 15578
refl 942
law 17116
subst 17115 439 2405 11928 17117
refl 17112
law 17119
subst 17114 942 17057 17118 17120
+ 0 16976
= 16977 17122
= 16975 15515
refl 941
law 17125
subst 17124 940 11925 12147 17126
refl 943
law 17128
subst 17123 941 17056 17127 17129
subst 16978 17112 17058 17121 17130
subst 16978 17058 16998 17111 17131
subst 16978 16998 16980 17055 17132
subst 16978 16980 348 16996 17133
intro 17134
intro 17135
gen 17136
gen 17137
gen 17138
gen 17139
gen 17140
gen 17141
gen 17142
mp 953 16974 17143
intro 17144
+ 2758 8
= 0 17146
= 17146 0
spec 6 0 1453
= 17146 16
refl 930
law 17151
subst 17150 929 1 4179 17152
subst 17148 5 0 17149 17153
subst 17147 930 0 17154 17152
subst 613 0 930 17155 1453
intro 17156
gen 17157
gen 17158
gen 17159
mp 935 17145 17160
intro 17161
= 9 0
spec 18 0 1453
spec 17 54 17164
+ 8 54
= 0 17166
= 17166 0
s 2
s 3098
= 17170 206
refl 17169
law 17172
subst 17171 2 0 2910 17173
addS 0 1
law 17175
subst 17168 17169 206 17174 17176
refl 16664
law 17178
subst 17167 16664 206 17177 17179
subst 17163 16664 263 17165 17180
gen 17181
mp 928 17162 17182
intro 17183
= 938 0
= 3527 28
refl 3578
law 17187
subst 17186 20 0 1453 17188
= 938 3523
refl 919
law 17191
subst 17190 125 8 1453 17192
subst 17185 3578 11 17189 17193
intro 17194
intro 17195
gen 17196
gen 17197
gen 17198
gen 17199
mp 926 17184 17200
intro 17201
imp 217 92
spec 567 8 3512
mp 17203 17204 1453
mp 199 1453 17205
intro 17206
dne 17207
intro 17208
gen 17209
gen 17210
mp 918 17202 17211
intro 17212
= 1477 72
imp 17214 92
all 17215
imp 17216 92
imp 409 17217
spec 712 0 1453
spec 711 8 17219
spec 17218 125 17220
mp 877 1453 1453
intro 17222
intro 17223
mp 889 1453 17224
intro 17225
dne 17226
mp 877 17221 17227
mp 897 1453 17228
spec 17218 20 17220
mp 887 1453 1453
intro 17231
intro 17232
mp 889 1453 17233
intro 17234
dne 17235
mp 881 1453 1453
intro 17237
intro 17238
mp 886 17236 17239
intro 17240
dne 17241
mp 881 17230 17242
mp 902 1453 17243
= 62 12104
imp 17245 92
all 17246
imp 17247 92
= 62 1243
imp 17249 92
all 17250
imp 17251 92
imp 1378 17252
imp 17248 17253
imp 1359 17254
= 62 1220
imp 17256 92
all 17257
imp 17258 92
= 62 6438
imp 17260 92
all 17261
imp 17262 92
imp 17263 746
imp 17259 17264
imp 1742 17265
all 17266
= 319 1037
imp 17268 92
all 17269
imp 17270 92
imp 1733 375
imp 1784 17272
all 17273
imp 17274 92
imp 17271 17275
imp 17276 92
imp 17277 92
imp 14544 17278
imp 17279 92
= 62 15351
imp 17281 92
all 17282
imp 17283 92
imp 17259 756
imp 17284 17285
imp 17280 17286
all 17287
all 17288
imp 1840 733
all 17290
imp 17291 92
imp 727 17292
imp 17293 92
imp 17294 92
imp 1912 17295
imp 17296 92
= 62 12354
imp 17298 92
all 17299
imp 17300 92
imp 17301 757
imp 17297 17302
all 17303
all 17304
all 17305
spec 763 140 1453
spec 17306 125 17307
spec 17289 20 17308
spec 17267 8 17309
spec 17255 0 17310
mp 741 17311 1453
mp 746 17312 1453
mp 751 17313 1453
intro 17314
intro 17315
gen 17316
mp 903 17244 17317
intro 17318
mp 906 17229 17319
intro 17320
intro 17321
gen 17322
gen 17323
gen 17324
gen 17325
mp 914 17213 17326
intro 17327
= 472 919
imp 17329 92
all 17330
imp 17331 92
imp 1189 92
all 17333
= 439 938
imp 17335 92
all 17336
imp 17337 92
= 15876 919
spec 17336 11 1453
* 436 21
= 17341 0
+ 1064 437
= 17343 0
= 438 141
refl 482
law 17346
subst 17345 472 20 1453 17347
+ 0 437
= 17343 17349
refl 15877
law 17351
subst 17350 470 125 1453 17352
subst 17344 482 919 17348 17353
* 436 28
+ 1064 439
= 17355 17356
* 728 11
+ 1242 940
= 17358 17359
all 17360
spec 77 140 1453
spec 17361 8 17362
spec 17357 0 17363
subst 17342 15877 919 17354 17364
mp 17339 17340 17365
intro 17366
mp 17338 1453 17367
intro 17368
gen 17369
mp 17334 1453 17370
intro 17371
dne 17372
mp 17332 1453 17373
intro 17374
gen 17375
mp 400 1453 17376
intro 17377
dne 17378
intro 17379
intro 17380
gen 17381
gen 17382
gen 17383
mp 873 17328 17384
intro 17385
* 54 54
+ 17387 0
= 17388 72
imp 17389 92
all 17390
imp 17391 92
= 263 17387
imp 17393 92
all 17394
imp 17395 92
= 17388 8
imp 17397 92
all 17398
imp 17399 92
imp 17400 267
imp 17396 17401
imp 121 267
imp 343 17403
all 17404
spec 138 54 1453
spec 17405 17387 17406
spec 17402 62 17407
= 54 17387
imp 3067 267
spec 123 54 1453
spec 17410 17387 17411
= 0 17387
spec 59 54 1453
refl 17387
law 17415
subst 17413 17387 54 17414 17416
mp 17409 17412 17417
mp 17396 17408 17418
= 17388 161
imp 17420 92
all 17421
imp 17422 92
imp 267 17423
imp 318 17424
+ 2747 0
= 17426 470
imp 17427 92
all 17428
imp 17429 92
imp 121 17430
imp 656 17431
all 17432
= 17426 161
imp 17434 92
all 17435
imp 17436 92
imp 121 17437
imp 318 17438
all 17439
all 17440
spec 170 54 1453
spec 17441 8 17442
spec 17433 54 17443
spec 17425 0 17444
mp 343 17445 1453
mp 267 17446 1453
mp 17392 17419 17447
intro 17448
intro 17449
gen 17450
gen 17451
mp 868 17386 17452
intro 17453
spec 857 0 1453
spec 856 54 17455
mp 779 17456 1453
spec 100 0 1453
mp 100 17457 17458
intro 17459
gen 17460
mp 860 17454 17461
intro 17462
imp 2648 613
imp 134 17464
spec 227 8 1453
spec 17465 0 17466
imp 205 134
imp 409 17468
spec 847 8 1453
spec 17469 0 17470
mp 432 17471 1453
mp 205 17472 1453
mp 121 17467 17473
spec 847 0 1453
spec 846 8 17475
mp 252 17476 1453
mp 1006 17477 1453
mp 217 17474 17478
mp 117 1453 17479
intro 17480
subst 117 1 8 16327 1453
intro 17482
= 51 20
imp 17484 92
all 17485
imp 17486 92
spec 853 8 1453
subst 371 0 1 1453 1453
mp 17487 17488 17489
mp 337 17483 17490
subst 3477 0 8 17491 5379
mp 117 1453 17492
intro 17493
mp 205 17481 17494
intro 17495
dne 17496
mp 117 1453 17497
intro 17498
subst 3477 0 1 1453 5379
subst 613 1 0 17500 1453
intro 17501
spec 853 0 1453
subst 252 8 1 1453 1453
mp 852 17503 17504
mp 204 17502 17505
mp 117 1453 17506
intro 17507
mp 1006 17499 17508
intro 17509
dne 17510
intro 17511
intro 17512
gen 17513
gen 17514
mp 858 17463 17515
intro 17516
= 0 2737
refl 51
law 17519
subst 17518 51 8 1453 17520
subst 613 51 1 3112 17521
mp 337 1453 17522
intro 17523
gen 17524
mp 851 1453 17525
intro 17526
dne 17527
intro 17528
gen 17529
mp 854 17517 17530
intro 17531
= 16986 20
imp 17533 92
all 17534
imp 17535 92
= 126 161
imp 17537 92
all 17538
imp 17539 92
= 141 159
imp 17541 92
all 17542
imp 17543 92
= 160 8
imp 17545 92
all 17546
imp 17547 92
imp 17548 5350
imp 17544 17549
= 1190 20
imp 17551 92
all 17552
imp 17553 92
imp 121 6297
imp 17554 17555
all 17556
spec 138 20 1453
spec 17557 73 17558
spec 17550 8 17559
= 141 470
imp 17561 92
all 17562
imp 17563 92
imp 267 17564
spec 843 20 1453
spec 17565 0 17566
mp 267 17567 16400
mp 17540 17560 17568
= 161 0
imp 17570 17548
spec 123 73 1453
spec 17571 8 17572
mp 429 17573 1453
mp 17536 17569 17574
intro 17575
* 20 1
mul0 20
law 17578
= 161 319
refl 73
law 17581
subst 17580 0 1 1453 17582
subst 17570 17577 1 17579 17583
= 0 161
subst 17585 73 8 1453 17582
subst 613 73 1 17584 17586
mp 337 1453 17587
intro 17588
mp 205 17576 17589
mp 130 1453 17590
intro 17591
gen 17592
mp 431 1453 17593
intro 17594
dne 17595
intro 17596
intro 17597
gen 17598
gen 17599
mp 848 17532 17600
intro 17601
* 20 54
+ 17603 0
= 17604 72
imp 17605 92
all 17606
imp 17607 92
= 28 17603
imp 17609 92
all 17610
imp 17611 92
= 126 16464
imp 17613 92
all 17614
imp 17615 92
+ 16464 0
= 17617 8
imp 17618 92
all 17619
imp 17620 92
imp 17621 134
imp 17616 17622
= 141 20
imp 17624 92
all 17625
imp 17626 92
imp 121 5350
imp 17627 17628
all 17629
* 8 54
spec 138 8 1453
spec 17630 17631 17632
spec 17623 62 17633
= 8 17631
spec 5375 17631 5376
= 0 17603
spec 56 8 1453
refl 17631
law 17639
subst 17637 17631 8 17638 17640
mp 17635 17636 17641
mp 17612 17634 17642
= 28 20
imp 17644 92
all 17645
imp 17646 92
= 126 125
imp 17648 92
all 17649
imp 17650 92
= 17617 161
imp 17652 92
all 17653
imp 17654 92
imp 267 17655
imp 17651 17656
= 160 470
imp 17658 92
all 17659
imp 17660 92
imp 121 17661
imp 13889 17662
all 17663
spec 13915 8 13916
spec 17664 54 17665
spec 17657 0 17666
spec 110 8 1453
mp 17647 17667 17668
mp 267 17669 1453
mp 17608 17643 17670
intro 17671
gen 17672
gen 17673
mp 844 17602 17674
intro 17675
mp 371 16521 1453
mp 252 17677 1453
intro 17678
intro 17679
gen 17680
intro 17681
gen 17682
gen 17683
mp 837 17676 17684
intro 17685
= 439 8
imp 17687 92
all 17688
imp 17689 92
imp 17690 432
imp 1563 17691
spec 703 0 1453
spec 702 125 17693
spec 17692 20 17694
mp 375 17695 1453
mp 497 17696 1453
mp 371 16521 17697
mp 252 17698 1453
intro 17699
intro 17700
gen 17701
intro 17702
intro 17703
gen 17704
gen 17705
gen 17706
mp 834 17686 17707
intro 17708
imp 756 252
imp 252 756
imp 17711 92
imp 17710 17712
imp 17252 371
imp 371 17252
imp 17715 92
imp 17714 17716
imp 17717 92
imp 14492 17718
= 62 159
imp 17720 92
all 17721
imp 17722 92
imp 17723 375
imp 375 17723
imp 17725 92
imp 17724 17726
imp 17727 92
imp 802 17728
all 17729
spec 814 8 1453
spec 17730 20 17731
spec 17719 0 17732
mp 818 17733 1453
mp 17710 1453 1453
intro 17735
intro 17736
mp 17713 17734 17737
intro 17738
dne 17739
subst 432 72 891 1494 1453
mp 756 17740 17741
intro 17742
mp 819 1453 17743
= 0 539
refl 72
law 17746
subst 17745 72 891 1494 17747
spec 14863 20 14864
mp 252 17749 1453
subst 432 891 72 17748 17750
intro 17751
mp 820 17744 17752
intro 17753
intro 17754
gen 17755
gen 17756
gen 17757
mp 827 17709 17758
intro 17759
spec 56 20 1453
= 62 161
imp 17762 92
all 17763
imp 17764 92
imp 371 779
imp 252 17766
all 17767
imp 17768 92
imp 775 17769
imp 17770 92
imp 17771 92
imp 100 17772
imp 17773 92
= 58 125
imp 17775 92
all 17776
imp 17777 92
imp 375 779
imp 371 17779
all 17780
imp 17781 92
imp 17778 17782
imp 17783 92
imp 17784 92
imp 775 17785
imp 17786 92
= 62 16424
imp 17788 92
all 17789
imp 17790 92
imp 988 17791
imp 17723 17792
imp 17787 17793
= 58 140
imp 17795 92
all 17796
imp 17797 92
imp 510 779
imp 375 17799
all 17800
imp 17801 92
imp 17798 17802
imp 17803 92
imp 17804 92
imp 17778 17805
imp 17806 92
= 62 17603
imp 17808 92
all 17809
imp 17810 92
imp 751 17811
imp 756 17812
imp 17807 17813
all 17814
imp 732 375
imp 510 17816
all 17817
imp 17818 92
imp 723 17819
imp 17820 92
imp 17821 92
imp 727 17822
imp 17823 92
imp 746 756
imp 751 17825
imp 17824 17826
all 17827
all 17828
spec 763 0 1453
spec 762 8 17830
spec 17829 54 17831
spec 17815 20 17832
spec 17794 0 17833
spec 790 0 1453
spec 789 8 17835
mp 802 17836 1453
mp 17774 17834 17837
= 14829 73
spec 17763 20 1453
spec 1492 0 1493
subst 17585 73 14829 17841 17582
mp 17839 17840 17842
intro 17843
mp 17765 17838 17844
mp 806 17845 1453
subst 432 17603 20 17761 17846
intro 17847
mp 807 1453 17848
spec 15893 8 15894
mp 371 17850 1453
intro 17851
mp 808 17849 17852
intro 17853
intro 17854
gen 17855
gen 17856
gen 17857
mp 815 17760 17858
intro 17859
= 472 539
imp 17861 92
all 17862
imp 17863 92
* 125 67
= 17865 72
spec 17862 67 1453
* 140 891
= 17868 0
* 319 8
* 470 20
= 17871 14829
refl 17870
law 17873
subst 17872 319 20 1453 17874
= 0 17871
spec 1502 8 12486
subst 17876 17870 17865 17877 17874
subst 17869 17870 72 17875 17878
mp 17866 17867 17879
intro 17880
mp 17864 1453 17881
intro 17882
gen 17883
mp 400 1453 17884
intro 17885
dne 17886
intro 17887
gen 17888
gen 17889
gen 17890
mp 799 17860 17891
intro 17892
spec 100 8 1453
mp 775 1453 17894
mp 100 1453 17458
spec 766 0 1453
spec 765 54 17897
mp 768 17898 17678
intro 17899
intro 17900
gen 17901
mp 782 17896 17902
intro 17903
mp 785 17895 17904
intro 17905
intro 17906
gen 17907
gen 17908
mp 791 17893 17909
intro 17910
spec 95 8 1453
subst 409 8 0 1453 17912
intro 17913
gen 17914
gen 17915
mp 767 17911 17916
intro 17917
= 62 12106
imp 17919 92
all 17920
imp 17921 92
imp 17922 1384
all 17923
imp 17924 92
imp 1378 17925
imp 17926 92
imp 17927 92
imp 17248 17928
imp 17929 92
imp 17930 92
all 17931
* 436 1056
= 62 17933
imp 17934 92
all 17935
imp 17936 92
imp 17937 376
all 17938
imp 17939 92
imp 252 17940
imp 17941 92
imp 17942 92
imp 17922 17943
imp 17944 92
imp 17945 92
all 17946
imp 17947 92
spec 698 893 1453
spec 17948 898 17949
= 73 1243
imp 17951 92
all 17952
imp 17953 92
= 319 1374
imp 17955 92
all 17956
imp 17957 92
= 319 12104
imp 17959 92
all 17960
imp 17961 92
mp 17927 1453 1453
intro 17963
intro 17964
mp 17929 1453 17965
intro 17966
dne 17967
mp 17924 1453 1453
intro 17969
intro 17970
mp 17926 17968 17971
intro 17972
dne 17973
spec 17923 20 17974
= 742 742
spec 17960 436 1453
refl 742
law 17978
mp 17976 17977 17979
intro 17980
mp 17962 17975 17981
= 747 747
spec 17956 140 1453
refl 747
law 17985
mp 17983 17984 17986
intro 17987
mp 17958 17982 17988
= 319 6488
imp 17990 92
all 17991
imp 17992 92
= 73 6488
imp 17994 92
all 17995
imp 17996 92
= 472 8
imp 17998 92
all 17999
imp 18000 92
imp 409 18001
imp 497 18002
= 439 20
imp 18004 92
all 18005
imp 18006 92
imp 432 17690
imp 18007 18008
all 18009
spec 703 20 1453
spec 18010 8 18011
spec 18003 1243 18012
= 319 1379
imp 18014 92
all 18015
imp 18016 92
= 319 12106
imp 18018 92
all 18019
imp 18020 92
imp 17937 2487
all 18022
imp 18023 92
imp 2481 18024
= 73 12106
imp 18026 92
all 18027
imp 18028 92
imp 18025 92
imp 18030 92
imp 18029 18031
mp 18030 1453 1453
intro 18033
intro 18034
mp 18032 1453 18035
intro 18036
dne 18037
mp 18023 1453 1453
intro 18039
intro 18040
mp 18025 18038 18041
intro 18042
dne 18043
spec 18022 20 18044
mp 18021 18045 1453
mp 18017 18046 1453
mp 401 18013 18047
= 62 6526
imp 18049 92
all 18050
imp 18051 92
spec 16491 140 16495
mp 1739 1453 1453
intro 18054
intro 18055
mp 1741 1453 18056
intro 18057
dne 18058
mp 1736 1453 1453
intro 18060
intro 18061
mp 1738 18059 18062
intro 18063
dne 18064
spec 1735 0 18065
= 1393 12106
imp 18067 92
all 18068
imp 18069 92
spec 16437 728 16448
mp 16333 18071 1453
= 0 470
refl 319
law 18074
subst 18073 319 8 1453 18075
mp 18029 1453 1453
intro 18077
intro 18078
mp 18032 1453 18079
intro 18080
dne 18081
subst 17937 8 319 18076 18082
mp 18070 18072 18083
mp 1332 18066 18084
= 1393 1379
imp 18086 92
all 18087
imp 18088 92
spec 16437 436 16448
mp 16333 18090 1453
mp 2481 1453 1453
intro 18092
intro 18093
mp 18025 18038 18094
intro 18095
dne 18096
subst 2486 8 319 18076 18097
mp 18089 18091 18098
mp 732 18085 18099
mp 510 18053 18100
subst 18052 319 8 1453 18101
mp 17997 18048 18102
mp 17993 1453 18103
intro 18104
gen 18105
mp 408 17989 18106
intro 18107
dne 18108
mp 17954 1453 18109
intro 18110
gen 18111
mp 17932 17950 18112
intro 18113
dne 18114
mp 756 1453 18115
intro 18116
= 0 752
= 1491 1
subst 18119 1 8 16327 4179
refl 891
law 18121
subst 18118 891 1 18120 18122
subst 432 1 891 18123 16247
mp 756 1453 18124
intro 18125
mp 1006 18117 18126
intro 18127
dne 18128
intro 18129
intro 18130
intro 18131
gen 18132
gen 18133
gen 18134
gen 18135
gen 18136
mp 764 17918 18137
intro 18138
spec 399 0 1453
= 140 206
imp 18141 92
all 18142
spec 211 125 1453
mp 16333 18144 1453
= 161 20
* 161 206
= 18147 233
* 159 206
* 125 206
= 18149 18150
= 159 125
imp 18151 18152
* 2388 206
= 18154 234
= 2388 8
imp 18155 18156
all 18157
spec 242 161 1453
spec 18158 20 18159
spec 18153 0 18160
= 1539 319
* 159 436
= 18163 0
* 597 8
* 1622 20
= 18166 0
subst 18167 159 747 2421 1453
* 8 1243
= 0 18166
* 1243 8
* 6488 20
= 18172 0
* 125 893
* 140 742
= 18175 0
* 898 140
spec 1529 140 1530
* 161 140
= 18163 2405
refl 18179
law 18181
subst 18180 161 898 1512 18182
= 0 18163
spec 1541 140 1547
subst 18184 18179 18174 18185 18182
subst 18176 18179 18177 18183 18186
subst 18176 18177 18169 18178 18187
* 125 470
* 140 1064
= 18190 472
spec 2419 8 2420
refl 18189
law 18193
subst 18191 470 893 18192 18194
* 6488 0
* 140 439
= 18196 18197
spec 1545 140 1546
spec 18198 8 18199
subst 18173 18189 18174 18195 18200
subst 18173 18174 18169 18188 18201
= 18166 14829
refl 18165
law 18204
subst 18203 597 1243 2429 18205
subst 18167 18171 18169 18202 18206
subst 18170 18165 18169 18207 18205
subst 18164 18177 18169 18178 18183
subst 18164 18169 18165 18208 18209
subst 18164 18165 747 18168 18210
subst 18162 140 206 1453 18211
mp 18148 18161 18212
mp 18146 1453 18213
intro 18214
gen 18215
mp 18143 18145 18216
intro 18217
dne 18218
mp 429 18140 18219
intro 18220
mp 401 1453 18221
intro 18222
gen 18223
mp 708 1453 18224
intro 18225
dne 18226
intro 18227
intro 18228
gen 18229
gen 18230
gen 18231
mp 719 18139 18232
intro 18233
= 2411 159
imp 18235 92
all 18236
imp 18237 92
spec 18236 0 1453
= 18165 0
* 140 161
= 18241 472
refl 1499
law 18243
subst 18242 73 8 1453 18244
* 0 752
= 0 18241
= 18241 0
* 125 14829
* 140 898
= 18250 0
* 0 539
* 8 597
= 18253 62
refl 18252
law 18255
subst 18254 539 752 1522 18256
* 1491 20
spec 12475 20 12476
* 319 20
* 470 125
= 18261 1491
refl 18260
law 18263
subst 18262 319 1491 12233 18264
= 0 18261
spec 1502 20 12486
subst 18266 18260 18249 18267 18264
subst 18251 18260 18258 18265 18268
subst 18251 18258 18252 18259 18269
subst 18251 18252 18246 18257 18270
subst 18242 73 14829 17841 18244
subst 18248 18249 18246 18271 18272
subst 18247 1499 18246 18273 18244
= 18171 0
* 20 1491
= 18174 0
* 14829 125
* 898 0
* 8 319
= 18279 18280
spec 88 20 11891
spec 18281 125 18282
* 73 125
= 18179 1489
refl 18284
law 18286
subst 18285 73 14829 17841 18287
= 0 18179
spec 1503 0 1504
spec 1482 125 18290
subst 18289 18284 18276 18291 18287
subst 18277 18284 18278 18288 18292
subst 18277 18278 18246 18283 18293
= 18189 319
refl 1478
law 18296
subst 18295 319 1491 12233 18297
spec 2401 0 2402
subst 18275 1478 18276 18298 18299
subst 18275 18276 18246 18294 18300
= 18165 67
refl 705
law 18303
subst 18302 539 752 1522 18304
subst 18240 1477 18246 18301 18305
subst 18240 18246 1499 18274 18306
subst 18240 1499 161 18245 18307
mp 706 18239 18308
intro 18309
mp 18238 1453 18310
intro 18311
gen 18312
mp 431 1453 18313
intro 18314
dne 18315
intro 18316
gen 18317
gen 18318
gen 18319
mp 713 18234 18320
intro 18321
imp 17334 92
= 439 125
imp 18324 92
all 18325
imp 18326 92
= 1501 20
spec 18325 62 1453
* 436 72
= 18330 0
* 1064 8
= 18332 0
= 18332 67
refl 1393
law 18335
subst 18334 470 125 1453 18336
subst 18333 319 20 1453 18337
= 0 18332
* 436 73
= 16431 18340
spec 2451 8 2452
spec 18341 0 18342
subst 18339 1393 1501 18343 18336
subst 18331 1393 20 18338 18344
mp 18328 18329 18345
intro 18346
mp 18327 1453 18347
intro 18348
gen 18349
mp 400 1453 18350
intro 18351
dne 18352
mp 18323 1453 18353
intro 18354
gen 18355
mp 400 1453 18356
intro 18357
dne 18358
intro 18359
intro 18360
gen 18361
gen 18362
gen 18363
mp 704 18322 18364
intro 18365
imp 510 376
all 18367
imp 18368 92
imp 252 18369
imp 18370 92
imp 18371 92
imp 375 18372
imp 18373 92
imp 18374 92
all 18375
imp 18376 92
imp 17651 18377
imp 5446 693
all 18379
spec 696 8 1453
spec 18380 8 18381
spec 18378 0 18382
mp 17647 18383 17668
gen 18384
gen 18385
mp 699 18366 18386
intro 18387
= 28 275
imp 18389 92
all 18390
imp 18391 92
imp 18392 693
all 18393
all 18394
imp 696 18395
all 18396
= 28 1
imp 18398 92
all 18399
imp 18400 92
imp 18401 693
all 18402
all 18403
ind 696
imp 371 253
all 18406
imp 18407 92
imp 95 18408
imp 18409 92
imp 18410 92
imp 252 18411
imp 18412 92
spec 691 0 1453
= 73 20
imp 18415 92
all 18416
imp 18417 92
imp 371 371
imp 252 18419
all 18420
imp 18421 92
imp 18418 18422
imp 18423 92
imp 18424 92
imp 432 18425
imp 18426 92
spec 247 8 1453
mp 18401 18428 1453
subst 338 8 1 18429 16326
spec 261 0 1453
subst 18427 1 8 18430 18431
mp 18413 18414 18432
intro 18433
intro 18434
gen 18435
gen 18436
mp 18404 18405 18437
imp 312 3477
= 320 20
imp 18440 92
all 18441
imp 18442 92
imp 18443 92
imp 297 18444
imp 18445 92
imp 318 18446
imp 18447 92
imp 18439 18448
imp 18449 92
imp 18450 92
all 18451
spec 363 0 1453
spec 362 8 18453
imp 680 92
all 18455
imp 18456 92
imp 527 92
all 18458
= 11 140
imp 18460 92
all 18461
imp 18462 92
= 28 436
imp 18464 92
all 18465
imp 18466 92
imp 18467 693
= 28 728
imp 18469 92
all 18470
imp 18471 92
imp 18472 693
all 18473
spec 18474 0 1453
spec 18468 20 18475
= 10 570
imp 18477 92
all 18478
imp 18479 92
spec 366 0 1453
spec 365 125 18481
= 126 570
imp 18483 92
all 18484
imp 18485 92
imp 5350 199
imp 660 18487
imp 121 2643
imp 963 18489
all 18490
spec 138 206 1453
spec 18491 20 18492
spec 18488 275 18493
mp 18447 1453 1453
intro 18495
intro 18496
mp 18449 1453 18497
intro 18498
dne 18499
= 1 20
imp 18501 92
= 5 125
imp 18503 92
all 18504
imp 18505 92
spec 16384 20 16385
spec 115 20 1453
mp 18506 18507 18508
subst 204 1 20 1453 3387
mp 312 1453 18510
intro 18511
mp 18502 18509 18512
mp 318 18500 18513
mp 297 1453 1453
intro 18515
intro 18516
mp 18445 18514 18517
intro 18518
dne 18519
mp 297 18494 18520
mp 18486 18521 1453
mp 18480 18482 18522
mp 18463 18476 18523
imp 732 511
all 18525
imp 18526 92
imp 375 18527
imp 18528 92
imp 18529 92
imp 510 18530
imp 18531 92
imp 18532 92
all 18533
imp 18534 92
spec 18533 0 1453
imp 16429 3504
= 942 140
imp 18538 92
all 18539
imp 18540 92
imp 18541 92
imp 596 18542
imp 18543 92
imp 1721 18544
imp 18545 92
imp 18537 18546
imp 18547 92
imp 732 252
imp 375 18549
all 18550
imp 18551 92
imp 510 18552
imp 18553 92
imp 18554 92
imp 371 18555
imp 18556 92
imp 18557 18532
imp 18548 18558
= 8 140
imp 16084 18560
= 182 728
imp 18562 92
all 18563
imp 18564 92
+ 940 20
= 18566 436
imp 18567 92
all 18568
imp 18569 92
imp 18570 92
imp 18565 18571
imp 18572 92
imp 1810 18573
imp 18574 92
imp 18561 18575
imp 18576 92
imp 1332 252
imp 371 18578
all 18579
imp 18580 92
imp 732 18581
imp 18582 92
imp 18583 92
imp 252 18584
imp 18585 92
imp 1332 18549
all 18587
imp 18588 92
imp 510 18589
imp 18590 92
imp 18591 92
imp 732 18592
imp 18593 92
imp 18586 18594
imp 18577 18595
all 18596
imp 16082 651
= 182 1037
imp 18599 92
all 18600
imp 18601 92
+ 1846 20
= 18603 125
imp 18604 92
all 18605
imp 18606 92
imp 18607 92
imp 18602 18608
imp 18609 92
imp 1867 18610
imp 18611 92
imp 18598 18612
imp 18613 92
imp 1733 252
imp 371 18615
all 18616
imp 18617 92
imp 1332 18618
imp 18619 92
imp 18620 92
imp 252 18621
imp 18622 92
imp 1733 385
all 18624
imp 18625 92
imp 371 18626
imp 18627 92
imp 18628 92
imp 1332 18629
imp 18630 92
imp 18623 18631
imp 18614 18632
all 18633
all 18634
spec 685 125 1453
spec 18635 20 18636
spec 18597 8 18637
spec 18559 0 18638
mp 672 18639 1453
mp 527 18640 1453
mp 680 18536 18641
intro 18642
mp 18535 1453 18643
intro 18644
gen 18645
mp 18459 18524 18646
intro 18647
dne 18648
mp 18457 1453 18649
intro 18650
gen 18651
mp 18452 18454 18652
intro 18653
dne 18654
mp 693 1453 18655
intro 18656
subst 18427 1 8 16327 18431
mp 18413 18414 18658
intro 18659
mp 693 1453 18660
intro 18661
mp 1006 18657 18662
intro 18663
dne 18664
intro 18665
gen 18666
gen 18667
intro 18668
gen 18669
mp 18397 18438 18670
mp 697 18388 18671
intro 18672
imp 510 18549
all 18674
imp 18675 92
imp 510 18676
imp 18677 92
imp 18678 92
imp 375 18679
imp 18680 92
imp 18681 18532
imp 732 376
all 18683
imp 18684 92
imp 252 18685
imp 18686 92
imp 18687 92
imp 510 18688
imp 18689 92
imp 371 18549
all 18691
imp 18692 92
imp 510 18693
imp 18694 92
imp 18695 92
imp 252 18696
imp 18697 92
imp 18690 18698
all 18699
spec 396 20 1453
spec 18700 125 18701
spec 18682 0 18702
+ 140 439
= 448 18704
imp 18705 92
all 18706
imp 18707 92
imp 18708 92
all 18709
imp 18710 92
+ 140 1242
+ 436 940
= 18712 18713
imp 18714 92
all 18715
imp 18716 92
imp 18717 92
all 18718
imp 18719 92
imp 18557 18681
imp 18720 18721
+ 436 1063
+ 125 1846
= 18723 18724
imp 18725 92
all 18726
imp 18727 92
imp 18728 92
all 18729
imp 18730 92
imp 510 18578
all 18732
imp 18733 92
imp 732 18734
imp 18735 92
imp 18736 92
imp 375 18737
imp 18738 92
imp 18739 18586
imp 18731 18740
all 18741
+ 140 1059
+ 125 6421
= 18743 18744
imp 18745 92
all 18746
imp 18747 92
imp 18748 92
all 18749
imp 18750 92
imp 375 18615
all 18752
imp 18753 92
imp 1332 18754
imp 18755 92
imp 18756 92
imp 371 18757
imp 18758 92
imp 18759 18623
imp 18751 18760
all 18761
all 18762
spec 532 125 1453
spec 18763 8 18764
spec 18742 20 18765
spec 18722 0 18766
imp 16429 313
+ 439 8
= 18769 140
imp 18770 92
all 18771
imp 18772 92
imp 18773 92
imp 606 18774
imp 18775 92
imp 1721 18776
imp 18777 92
imp 18768 18778
imp 18779 92
+ 20 1242
= 18781 18713
imp 18782 92
all 18783
imp 18784 92
imp 18785 92
all 18786
imp 18787 92
imp 18780 18788
imp 337 16453
= 348 436
imp 18791 92
all 18792
imp 18793 92
imp 18794 92
imp 347 18795
imp 18796 92
imp 343 18797
imp 18798 92
imp 18790 18799
imp 18800 92
+ 728 319
= 420 18802
imp 18803 92
all 18804
imp 18805 92
imp 18806 92
all 18807
imp 18808 92
imp 18801 18809
all 18810
spec 648 20 1453
spec 18811 125 18812
spec 18789 8 18813
mp 672 18814 1453
mp 18711 18767 18815
mp 527 18816 1453
mp 519 18703 18817
intro 18818
intro 18819
gen 18820
gen 18821
gen 18822
gen 18823
mp 686 18673 18824
intro 18825
imp 312 204
= 16986 140
imp 18828 92
imp 538 18829
imp 18830 92
imp 18831 92
all 18832
imp 18833 92
imp 318 18834
imp 18835 92
imp 18827 18836
imp 18837 92
imp 18838 92
all 18839
= 298 436
imp 18841 92
imp 297 18842
imp 18843 92
imp 18844 92
all 18845
imp 18846 92
imp 343 18847
imp 18848 92
imp 557 18849
imp 18850 92
imp 18851 92
all 18852
imp 18853 92
spec 565 20 1453
spec 18854 8 18855
+ 436 472
= 471 18857
imp 18858 92
all 18859
imp 18860 92
imp 18861 92
all 18862
imp 18863 92
spec 18862 0 1453
+ 8 73
+ 125 17577
= 18866 18867
spec 640 1 1453
= 420 0
+ 161 20
= 18871 0
* 125 1
+ 140 18873
= 0 18874
= 18874 0
= 18874 141
refl 18867
law 18878
subst 18877 17577 1 17579 18879
subst 18876 4480 125 4482 18880
subst 18875 18867 125 18881 18879
= 8 125
imp 312 18883
+ 319 20
= 18885 140
imp 18886 92
all 18887
imp 18888 92
imp 18889 92
imp 1282 18890
imp 18891 92
imp 318 18892
imp 18893 92
imp 18884 18894
imp 18895 92
imp 650 337
= 160 436
imp 18898 92
imp 606 18899
imp 18900 92
imp 18901 92
all 18902
imp 18903 92
imp 656 18904
imp 18905 92
imp 18897 18906
imp 18907 92
imp 650 16453
+ 472 8
= 18910 436
imp 18911 92
all 18912
imp 18913 92
imp 18914 92
imp 538 18915
imp 18916 92
imp 656 18917
imp 18918 92
imp 18909 18919
imp 18920 92
imp 18921 18828
imp 18908 18922
imp 16429 337
= 10 728
imp 18925 92
all 18926
imp 18927 92
= 13907 728
imp 18929 92
imp 18928 18930
imp 18931 92
imp 18932 92
all 18933
imp 18934 92
imp 1721 18935
imp 18936 92
imp 18924 18937
imp 18938 92
= 0 436
imp 16429 18940
= 18769 728
imp 18942 92
all 18943
imp 18944 92
imp 18945 92
imp 606 18946
imp 18947 92
imp 1721 18948
imp 18949 92
imp 18941 18950
imp 18951 92
imp 18952 608
imp 18939 18953
all 18954
= 540 1037
imp 18956 92
imp 538 18957
imp 18958 92
imp 18959 92
all 18960
imp 18961 92
imp 318 18962
imp 18963 92
imp 534 18964
imp 18965 92
imp 312 16243
= 320 1037
imp 18968 92
all 18969
imp 18970 92
imp 18971 92
imp 297 18972
imp 18973 92
imp 318 18974
imp 18975 92
imp 18967 18976
imp 18977 92
= 298 728
imp 18978 18979
imp 18966 18980
all 18981
all 18982
spec 636 125 1453
spec 18983 20 18984
spec 18955 0 18985
spec 18923 8 18986
mp 18838 18987 1453
mp 18896 18988 1453
subst 18872 125 18867 18882 18989
+ 14829 8
= 0 18871
= 18871 45
refl 348
law 18994
subst 18993 73 14829 17841 18995
subst 18992 348 18991 18996 18995
+ 8 14829
= 28 45
spec 18 8 1453
spec 18999 14829 19000
= 420 28
refl 18866
law 19003
subst 19002 73 14829 17841 19004
subst 18870 18998 18991 19001 19005
subst 18870 18991 348 18997 19006
subst 18870 348 18867 18990 19007
mp 18868 18869 19008
intro 19009
mp 642 18865 19010
intro 19011
mp 18864 1453 19012
intro 19013
gen 19014
mp 18840 18856 19015
intro 19016
dne 19017
intro 19018
gen 19019
gen 19020
gen 19021
mp 649 18826 19022
intro 19023
imp 650 312
+ 597 0
= 19026 436
imp 19027 92
imp 606 19028
imp 19029 92
imp 19030 92
all 19031
imp 19032 92
imp 656 19033
imp 19034 92
imp 19025 19035
imp 19036 92
imp 18921 544
imp 19037 19038
imp 656 19039
imp 18952 611
imp 18939 19041
imp 1721 19042
all 19043
imp 18979 92
imp 297 19045
imp 19046 92
imp 18978 19047
imp 18966 19048
imp 318 19049
all 19050
all 19051
spec 630 125 1453
spec 19052 20 19053
spec 19044 8 19054
spec 19040 0 19055
mp 318 19056 18513
mp 551 19057 1453
mp 331 19058 1453
mp 299 1453 1453
intro 19060
intro 19061
mp 301 19059 19062
intro 19063
dne 19064
mp 299 1453 19065
intro 19066
+ 539 8
= 19068 0
mp 314 1453 1453
intro 19070
intro 19071
mp 330 1453 19072
intro 19073
dne 19074
mp 312 19075 1453
= 19068 16
= 539 0
= 539 14829
subst 19079 20 1 1453 17747
subst 19078 2737 1 2919 19080
refl 298
law 19082
subst 19077 72 1 19081 19083
subst 19069 5 0 17149 19084
subst 19069 0 125 19076 19085
mp 299 1453 19086
intro 19087
mp 714 19067 19088
intro 19089
dne 19090
intro 19091
intro 19092
gen 19093
gen 19094
gen 19095
gen 19096
mp 637 19024 19097
intro 19098
mp 548 1453 1453
intro 19100
intro 19101
mp 550 1453 19102
intro 19103
dne 19104
mp 318 19105 1453
= 19068 140
imp 19107 92
imp 660 19108
imp 19109 92
= 661 436
imp 19111 92
all 19112
imp 19113 92
imp 19114 92
imp 660 19115
imp 19116 92
imp 596 19112
imp 19118 92
+ 1622 0
= 19120 728
imp 19121 92
imp 18928 19122
imp 19123 92
imp 651 92
imp 3052 19125
= 182 436
imp 19127 92
all 19128
imp 19129 92
+ 597 8
= 19131 436
imp 19132 92
imp 19130 19133
imp 19134 92
= 592 728
imp 19136 92
all 19137
imp 19138 92
+ 1622 20
= 19140 728
imp 19141 92
imp 19139 19142
imp 19143 92
+ 437 0
= 19145 728
imp 19146 92
imp 18928 19147
imp 19148 92
imp 3358 614
imp 19150 92
imp 19149 19151
imp 19144 19152
= 571 1037
imp 19154 92
all 19155
imp 19156 92
+ 1024 125
= 19158 1037
imp 19159 92
imp 19157 19160
imp 19161 92
= 10 1037
imp 19163 92
all 19164
imp 19165 92
= 13321 1037
imp 19167 92
imp 19166 19168
imp 19169 92
= 436 8
imp 3052 92
imp 19171 19172
imp 19173 92
imp 19170 19174
imp 19162 19175
all 19176
= 592 1056
imp 19178 92
all 19179
imp 19180 92
+ 1312 20
= 19182 1056
imp 19183 92
imp 19181 19184
imp 19185 92
= 10 1056
imp 19187 92
all 19188
imp 19189 92
= 13236 1056
imp 19191 92
imp 19190 19192
imp 19193 92
imp 8573 614
imp 19195 92
imp 19194 19196
imp 19186 19197
all 19198
all 19199
= 592 1073
imp 19201 92
all 19202
imp 19203 92
+ 6525 20
= 19205 1073
imp 19206 92
imp 19204 19207
imp 19208 92
= 10 1073
imp 19210 92
all 19211
imp 19212 92
+ 1059 0
= 19214 1073
imp 19215 92
imp 19213 19216
imp 19217 92
imp 19218 616
imp 19209 19219
all 19220
all 19221
all 19222
= 598 1095
imp 19224 92
imp 596 19225
imp 19226 92
= 607 1095
imp 19228 92
imp 606 19229
imp 19230 92
imp 19231 616
imp 19227 19232
all 19233
all 19234
all 19235
all 19236
spec 623 436 1453
spec 19237 140 19238
spec 19223 125 19239
spec 19200 8 19240
spec 19177 0 19241
spec 19153 20 19242
mp 19135 19243 1453
mp 19119 19244 1453
mp 651 1453 1453
intro 19246
intro 19247
mp 19126 19245 19248
intro 19249
dne 19250
subst 19124 8 20 19251 1453
intro 19252
mp 596 1453 1453
mp 19111 19254 1453
intro 19255
mp 19119 19253 19256
mp 602 1453 19257
intro 19258
gen 19259
mp 19113 1453 19260
intro 19261
dne 19262
intro 19263
mp 19114 1453 1453
intro 19265
intro 19266
mp 19116 1453 19267
intro 19268
dne 19269
mp 19114 19264 19270
intro 19271
mp 660 1453 1453
intro 19273
intro 19274
mp 19116 1453 19275
intro 19276
dne 19277
mp 660 19272 19278
intro 19279
imp 650 18560
imp 656 19117
imp 19282 92
imp 19281 19283
mp 19282 1453 1453
intro 19285
intro 19286
mp 19284 1453 19287
intro 19288
dne 19289
mp 656 19290 1453
mp 19117 19280 19291
intro 19292
mp 541 1453 1453
intro 19294
intro 19295
mp 543 1453 19296
intro 19297
dne 19298
mp 541 19293 19299
intro 19300
mp 538 1453 1453
intro 19302
intro 19303
mp 543 1453 19304
intro 19305
dne 19306
mp 538 19301 19307
intro 19308
mp 544 19309 1453
mp 19110 1453 19310
intro 19311
gen 19312
mp 546 19106 19313
intro 19314
dne 19315
intro 19316
intro 19317
intro 19318
gen 19319
gen 19320
gen 19321
gen 19322
mp 631 19099 19323
intro 19324
= 436 206
imp 19326 92
all 19327
spec 268 140 1453
= 263 275
imp 19330 92
all 19331
imp 19332 92
= 263 570
imp 19334 92
all 19335
imp 19336 92
imp 6253 267
imp 19337 19338
spec 17405 181 17406
spec 19339 140 19340
imp 115 273
spec 188 1 1453
spec 19342 20 19343
mp 18506 19344 18508
mp 19333 19341 19345
intro 19254
intro 19347
mp 601 1453 19348
intro 19349
dne 19350
mp 596 19346 19351
mp 1721 19329 19352
= 140 20
imp 612 92
imp 19354 19355
imp 19356 92
= 571 9
imp 19358 92
all 19359
imp 19360 92
* 206 140
+ 19362 125
= 19363 728
imp 19364 92
imp 19361 19365
imp 19366 92
* 206 20
+ 19368 8
= 19369 728
imp 19370 92
imp 186 19371
imp 19372 92
= 126 436
imp 19374 92
all 19375
imp 19376 92
= 1265 8
imp 19378 92
all 19379
imp 19380 92
= 11 728
imp 19382 92
all 19383
imp 19384 92
imp 19385 4428
imp 19381 19386
spec 227 140 1453
spec 19387 20 19388
= 592 181
imp 19390 92
all 19391
imp 19392 92
* 9 125
+ 19394 20
= 19395 1037
+ 61 140
= 19397 1037
imp 19398 18463
imp 19396 19399
imp 19393 19400
= 571 275
imp 19402 92
all 19403
imp 19404 92
* 181 8
+ 19406 125
= 19407 1056
* 181 0
+ 19409 436
= 19410 1056
imp 19411 217
imp 19408 19412
imp 19405 19413
all 19414
= 2666 570
imp 19416 92
all 19417
imp 19418 92
+ 16623 140
= 19420 1073
+ 280 20
= 19422 1073
imp 19423 217
imp 19421 19424
imp 19419 19425
all 19426
all 19427
= 578 1095
= 581 1095
imp 19430 217
imp 19429 19431
imp 576 19432
all 19433
all 19434
all 19435
= 578 1106
= 581 1106
imp 19438 217
imp 19437 19439
imp 576 19440
all 19441
all 19442
all 19443
all 19444
spec 590 728 1453
spec 19445 0 19446
spec 19436 8 19447
spec 19428 125 19448
spec 19415 20 19449
spec 19401 140 19450
mp 186 19451 1453
mp 19370 19452 1453
mp 19364 19453 1453
mp 5360 19389 19454
= 2666 181
imp 19456 92
all 19457
imp 19458 92
* 9 436
+ 19460 140
= 19461 1037
+ 61 20
= 19463 1037
imp 19464 19385
imp 19462 19465
imp 19459 19466
= 3450 275
imp 19468 92
all 19469
imp 19470 92
+ 19406 436
= 19472 1056
+ 19409 125
= 19474 1056
imp 19475 217
imp 19473 19476
imp 19471 19477
all 19478
= 6364 570
imp 19480 92
all 19481
imp 19482 92
+ 16623 728
= 19484 1073
imp 19485 19424
imp 19483 19486
all 19487
all 19488
spec 19436 125 19447
spec 19489 8 19490
spec 19479 140 19491
spec 19467 20 19492
mp 19361 19493 1453
mp 19364 19494 1453
mp 19370 19495 1453
mp 19377 19455 19496
mp 19354 1453 19497
+ 19362 8
= 19363 19499
= 15578 45
imp 19501 19354
= 15515 16
imp 19503 19171
all 19504
spec 49 125 1453
spec 19505 8 19506
spec 19502 19362 19507
= 19461 0
= 19395 19463
refl 140
law 19511
subst 18940 140 20 19497 19512
refl 19369
law 19514
subst 19510 20 140 19513 19515
= 0 19395
subst 19517 19369 728 1453 19515
subst 8574 19369 19499 19516 19518
subst 19509 728 19499 19519 1453
mp 19500 19508 19520
mp 612 19498 19521
intro 19522
intro 19523
mp 19370 1453 1453
intro 19525
intro 19526
mp 19372 1453 19527
intro 19528
dne 19529
mp 19370 19524 19530
intro 19531
mp 186 1453 1453
intro 19533
intro 19534
mp 19372 1453 19535
intro 19536
dne 19537
mp 186 19532 19538
intro 19539
+ 1491 20
= 19541 1037
imp 19542 92
imp 2643 19543
imp 19544 92
subst 19545 436 206 1453 1453
mp 19373 19540 19546
intro 19547
mp 19364 1453 1453
intro 19549
intro 19550
mp 19366 1453 19551
intro 19552
dne 19553
mp 19364 19548 19554
intro 19555
mp 19361 1453 1453
intro 19557
intro 19558
mp 19366 1453 19559
intro 19560
dne 19561
mp 19361 19556 19562
intro 19563
+ 2405 140
= 19565 1037
imp 19566 92
imp 2670 19567
imp 19568 92
subst 19569 436 206 1453 1453
mp 19367 19564 19570
mp 19357 1453 19571
intro 19572
gen 19573
mp 19328 19353 19574
intro 19575
dne 19576
intro 19577
intro 19578
gen 19579
gen 19580
gen 19581
gen 19582
gen 19583
gen 19584
mp 624 19325 19585
intro 19586
* 572 20
+ 19588 140
s 19589
+ 19590 0
= 19591 19589
imp 19592 92
all 19593
imp 19594 92
spec 194 578 1453
* 572 8
+ 19597 125
+ 19598 0
= 19599 19589
imp 19600 92
all 19601
imp 19602 92
= 19591 19598
imp 19604 92
all 19605
imp 19606 92
* 3449 125
+ 19608 436
s 19609
+ 19610 0
+ 16883 140
= 19611 19612
imp 19613 92
all 19614
imp 19615 92
+ 19612 0
= 19617 8
imp 19618 92
all 19619
imp 19620 92
= 19611 8
imp 19622 92
all 19623
imp 19624 92
imp 19621 19625
imp 19616 19626
* 5276 140
+ 19628 728
s 19629
+ 19630 0
= 19631 20
imp 19632 92
all 19633
imp 19634 92
= 19631 8
imp 19636 92
all 19637
imp 19638 92
imp 121 19639
imp 19635 19640
all 19641
s 578
spec 138 19643 1453
spec 19642 581 19644
spec 19627 578 19645
+ 19588 572
+ 19647 0
= 19648 19598
imp 19649 92
all 19650
imp 19651 92
= 19591 19647
imp 19653 92
all 19654
imp 19655 92
+ 19608 3449
= 19611 19657
imp 19658 92
all 19659
imp 19660 92
+ 19657 0
= 19662 8
imp 19663 92
all 19664
imp 19665 92
imp 19666 19625
imp 19661 19667
+ 577 570
spec 19642 19669 19644
spec 19668 581 19670
+ 19588 570
+ 19672 0
= 19673 19647
imp 19674 92
all 19675
imp 19676 92
= 19591 19672
imp 19678 92
all 19679
imp 19680 92
+ 19608 572
= 19611 19682
imp 19683 92
all 19684
imp 19685 92
+ 19682 0
= 19687 8
imp 19688 92
all 19689
imp 19690 92
imp 19691 19625
imp 19686 19692
+ 577 275
spec 19642 19694 19644
spec 19693 19669 19695
= 19643 19694
= 19590 0
imp 19698 19625
spec 123 19643 1453
spec 19699 19694 19700
= 0 19672
addS 577 125
law 19703
refl 19694
law 19705
subst 19702 19694 19643 19704 19706
mp 19697 19701 19707
mp 19681 19696 19708
+ 19588 0
= 19710 19588
imp 19711 92
all 19712
imp 19713 92
+ 19608 0
= 19715 19608
imp 19716 92
all 19717
imp 19718 92
+ 19608 8
= 19687 19720
imp 19721 92
all 19722
imp 19723 92
imp 2670 19724
imp 19719 19725
+ 19628 0
= 19727 19628
imp 19728 92
all 19729
imp 19730 92
+ 19628 20
+ 19732 0
+ 19628 8
= 19733 19734
imp 19735 92
all 19736
imp 19737 92
imp 121 19738
imp 19731 19739
all 19740
s 1056
* 19742 436
+ 19743 0
= 19744 125
imp 19745 92
all 19746
imp 19747 92
+ 19743 20
+ 19749 0
= 19750 148
imp 19751 92
all 19752
imp 19753 92
imp 121 19754
imp 19748 19755
all 19756
all 19757
spec 157 577 1453
spec 19758 577 19759
spec 19741 275 19760
spec 19726 570 19761
spec 110 577 1453
mp 19714 19762 19763
mp 576 19764 1453
mp 19677 19709 19765
mp 19656 19671 19766
+ 19597 0
= 19768 19598
imp 19769 92
all 19770
imp 19771 92
= 19648 19597
imp 19773 92
all 19774
imp 19775 92
= 19662 16883
imp 19777 92
all 19778
imp 19779 92
= 16884 8
imp 19781 92
all 19782
imp 19783 92
imp 19784 19666
imp 19780 19785
+ 19628 5276
+ 19787 0
= 19788 20
imp 19789 92
all 19790
imp 19791 92
= 19788 8
imp 19793 92
all 19794
imp 19795 92
imp 121 19796
imp 19792 19797
all 19798
spec 138 19669 1453
spec 19799 580 19800
spec 19786 581 19801
* 572 181
+ 19803 0
= 19804 19597
imp 19805 92
all 19806
imp 19807 92
= 19648 19803
imp 19809 92
all 19810
imp 19811 92
* 3449 275
= 19662 19813
imp 19814 92
all 19815
imp 19816 92
+ 19813 0
= 19818 8
imp 19819 92
all 19820
imp 19821 92
imp 19822 19666
imp 19817 19823
* 570 9
spec 19799 19825 19800
spec 19824 580 19826
= 19669 19825
= 19647 0
imp 19829 19666
spec 123 19669 1453
spec 19830 19825 19831
= 0 19803
mulS 570 8
law 19834
refl 19825
law 19836
subst 19833 19825 19669 19835 19837
mp 19828 19832 19838
mp 19812 19827 19839
= 2666 572
imp 19841 92
all 19842
imp 19843 92
= 3450 3449
imp 19845 92
all 19846
imp 19847 92
* 3449 8
= 19818 19849
imp 19850 92
all 19851
imp 19852 92
imp 2643 19853
imp 19848 19854
= 6364 5276
imp 19856 92
all 19857
imp 19858 92
* 5276 8
= 16893 19860
imp 19861 92
all 19862
imp 19863 92
imp 121 19864
imp 19859 19865
all 19866
+ 19742 0
= 19868 125
imp 19869 92
all 19870
imp 19871 92
* 19742 20
+ 19873 0
= 19874 161
imp 19875 92
all 19876
imp 19877 92
imp 121 19878
imp 19872 19879
all 19880
all 19881
spec 170 570 1453
spec 19882 570 19883
spec 19867 9 19884
spec 19855 0 19885
spec 110 570 1453
mp 19844 19886 19887
mp 199 19888 1453
mp 19808 19840 19889
mp 19776 19802 19890
= 581 581
spec 19770 20 1453
refl 581
law 19894
mp 19892 19893 19895
intro 19896
mp 19772 19891 19897
mp 19652 19767 19898
mp 19607 19646 19899
= 581 578
= 19598 0
imp 19902 19621
spec 123 581 1453
spec 19903 578 19904
= 0 19589
refl 578
law 19907
subst 19906 578 436 1453 19908
subst 19902 436 578 19909 1453
mp 19901 19905 19910
mp 19603 19900 19911
mp 19595 19596 19912
intro 19913
mp 199 19914 17205
intro 19915
dne 19916
intro 19917
intro 19918
intro 19919
gen 19920
gen 19921
gen 19922
gen 19923
gen 19924
gen 19925
mp 591 19587 19926
intro 19927
imp 3477 92
spec 223 0 1453
spec 222 8 19930
imp 5448 2648
spec 219 8 1453
spec 19932 0 19933
mp 213 19934 1453
mp 217 19931 19935
mp 121 1453 5381
intro 19937
mp 19929 19936 19938
intro 19939
gen 19940
gen 19941
mp 569 19928 19942
intro 19943
= 298 140
imp 19945 92
imp 297 19946
imp 19947 92
imp 19948 92
all 19949
imp 19950 92
imp 19951 92
all 19952
imp 19953 92
imp 267 19954
spec 310 8 1453
spec 19955 0 19956
mp 267 19957 16400
imp 18840 92
imp 650 204
imp 611 92
all 19961
imp 19962 92
imp 656 19963
imp 19964 92
imp 19960 19965
imp 19966 92
imp 19967 92
all 19968
imp 19969 92
spec 19968 8 1453
imp 544 19037
imp 611 18939
all 19973
imp 19047 18966
all 19975
all 19976
spec 555 125 1453
spec 19977 20 19978
spec 19974 8 19979
spec 19972 0 19980
mp 302 19981 1453
mp 551 19971 19982
intro 19983
mp 19970 1453 19984
intro 19985
gen 19986
mp 304 1453 19987
intro 19988
dne 19989
mp 19959 1453 19990
intro 19991
gen 19992
mp 307 19958 19993
intro 19994
dne 19995
mp 564 1453 19996
intro 19997
imp 204 3381
* 8 1
+ 20000 0
= 20001 20
imp 20002 92
imp 347 20003
imp 20004 92
imp 20005 92
all 20006
imp 20007 92
imp 267 20008
imp 20009 92
imp 19999 20010
imp 20011 92
spec 562 1 1453
intro 3387
mp 19999 1453 20014
spec 16366 0 16367
mp 267 20016 1453
mp 3208 20017 17500
intro 20018
dne 20019
intro 20020
mp 20009 20015 20021
intro 20022
mp 20012 20013 20023
intro 20024
mp 564 1453 20025
intro 20026
mp 205 19998 20027
intro 20028
dne 20029
gen 20030
gen 20031
mp 566 19944 20032
intro 20033
spec 16366 20 16367
= 263 181
imp 20036 92
all 20037
imp 20038 92
imp 199 267
imp 20039 20040
spec 17405 206 17406
spec 20041 20 20042
spec 19342 0 19343
mp 115 20044 16395
mp 273 20043 20045
mp 301 1453 18517
intro 20047
dne 20048
mp 297 20046 20049
mp 318 20035 20050
mp 18501 20051 16343
intro 20052
dne 20053
intro 20054
mp 534 1453 20055
spec 545 0 1453
mp 302 20057 1453
intro 20058
intro 20059
mp 548 20056 20060
intro 20061
intro 20062
gen 20063
gen 20064
gen 20065
gen 20066
mp 556 20034 20067
intro 20068
+ 125 72
+ 1 73
= 20070 20071
imp 20072 92
all 20073
imp 20074 92
imp 20075 92
all 20076
imp 20077 92
spec 434 0 1453
spec 433 8 20079
+ 140 72
= 20081 20071
imp 20082 92
all 20083
imp 20084 92
imp 20085 92
all 20086
imp 20087 92
+ 140 73
= 20070 20089
imp 20090 92
all 20091
imp 20092 92
imp 20093 92
all 20094
imp 20095 92
+ 140 161
+ 436 319
= 20097 20098
imp 20099 92
all 20100
imp 20101 92
imp 20102 92
all 20103
imp 20104 92
+ 436 161
+ 20 319
= 20106 20107
imp 20108 92
all 20109
imp 20110 92
imp 20111 92
all 20112
imp 20113 92
= 20097 20107
imp 20115 92
all 20116
imp 20117 92
imp 20118 92
all 20119
imp 20120 92
imp 20114 20121
imp 20105 20122
+ 436 470
= 20124 482
imp 20125 92
all 20126
imp 20127 92
imp 20128 92
all 20129
imp 20130 92
= 20124 473
imp 20132 92
all 20133
imp 20134 92
imp 20135 92
all 20136
imp 20137 92
imp 480 20138
imp 20131 20139
all 20140
spec 468 0 1453
spec 467 8 20142
spec 20141 20 20143
spec 20123 1 20144
+ 125 73
= 20081 20146
imp 20147 92
all 20148
imp 20149 92
imp 20150 92
all 20151
imp 20152 92
= 420 20098
imp 20154 92
all 20155
imp 20156 92
imp 20157 92
all 20158
imp 20159 92
imp 20114 20160
spec 492 0 1453
spec 491 20 20162
spec 20161 8 20163
+ 436 1242
+ 20 940
= 20165 20166
imp 20167 92
all 20168
imp 20169 92
imp 20170 92
all 20171
imp 20172 92
imp 20173 20114
imp 1563 20174
= 319 728
imp 20176 92
all 20177
imp 20178 92
+ 125 1063
+ 20 1846
= 20180 20181
imp 20182 92
all 20183
imp 20184 92
imp 20185 92
all 20186
imp 20187 92
imp 20188 480
imp 20179 20189
all 20190
spec 502 0 1453
spec 501 125 20192
spec 20191 20 20193
spec 20175 8 20194
mp 516 1453 1453
intro 20196
intro 20197
mp 518 1453 20198
intro 20199
dne 20200
mp 515 20201 1580
intro 20202
dne 20203
mp 375 20195 20204
mp 447 20205 1453
mp 20153 20164 20206
mp 20096 20145 20207
spec 505 0 1453
spec 504 20 20209
mp 518 1453 16236
intro 20211
dne 20212
mp 371 20210 20213
mp 20088 20208 20214
mp 20078 20080 20215
mp 252 1453 20216
mp 375 1453 20204
imp 510 1587
all 20219
imp 20220 92
imp 1563 20221
imp 20222 92
imp 20223 92
imp 877 20224
mp 20223 1453 1453
intro 20226
intro 20227
mp 20225 1453 20228
intro 20229
dne 20230
mp 20220 1453 1453
intro 20232
intro 20233
mp 20222 20231 20234
intro 20235
dne 20236
spec 20219 0 20237
+ 436 72
= 20239 20071
imp 20240 92
all 20241
imp 20242 92
imp 20243 92
all 20244
imp 20245 92
spec 433 125 20079
= 20239 20089
imp 20248 92
all 20249
imp 20250 92
imp 20251 92
all 20252
imp 20253 92
+ 728 161
= 20255 20098
imp 20256 92
all 20257
imp 20258 92
imp 20259 92
all 20260
imp 20261 92
= 20255 20107
imp 20263 92
all 20264
imp 20265 92
imp 20266 92
all 20267
imp 20268 92
imp 20114 20269
imp 20262 20270
+ 1037 470
= 20272 482
imp 20273 92
all 20274
imp 20275 92
imp 20276 92
all 20277
imp 20278 92
= 20272 473
imp 20280 92
all 20281
imp 20282 92
imp 20283 92
all 20284
imp 20285 92
imp 480 20286
imp 20279 20287
all 20288
spec 467 125 20142
spec 20289 20 20290
spec 20271 1 20291
+ 436 73
= 20081 20293
imp 20294 92
all 20295
imp 20296 92
imp 20297 92
all 20298
imp 20299 92
spec 20161 125 20163
= 73 728
imp 20302 92
all 20303
imp 20304 92
= 18723 20181
imp 20306 92
all 20307
imp 20308 92
imp 20309 92
all 20310
imp 20311 92
imp 20312 20114
imp 20305 20313
+ 125 1059
+ 20 6421
= 20315 20316
imp 20317 92
all 20318
imp 20319 92
imp 20320 92
all 20321
imp 20322 92
imp 20323 480
imp 17271 20324
all 20325
spec 501 140 20192
spec 20326 20 20327
spec 20314 125 20328
mp 510 20329 1453
+ 140 940
= 20165 20331
imp 20332 92
all 20333
imp 20334 92
imp 20335 92
all 20336
imp 20337 92
+ 728 1063
= 20339 20181
imp 20340 92
all 20341
imp 20342 92
imp 20343 92
all 20344
imp 20345 92
+ 20 1063
+ 728 1846
= 20347 20348
imp 20349 92
all 20350
imp 20351 92
imp 20352 92
all 20353
imp 20354 92
imp 20346 20355
+ 20 1059
= 20357 18744
imp 20358 92
all 20359
imp 20360 92
imp 20361 92
all 20362
imp 20363 92
imp 20323 20364
all 20365
spec 492 140 1453
spec 20366 125 20367
spec 20356 20 20368
mp 20338 20369 1453
mp 18720 20330 20370
mp 20300 20301 20371
mp 20254 20292 20372
mp 371 20210 1453
mp 20088 20373 20374
mp 20246 20247 20375
mp 375 20238 20376
mp 510 20377 1453
intro 20378
intro 20379
gen 20380
mp 521 20218 20381
intro 20382
mp 524 20217 20383
intro 20384
intro 20385
intro 20386
gen 20387
gen 20388
gen 20389
gen 20390
mp 533 20069 20391
intro 20392
+ 1 472
= 471 20394
imp 20395 92
all 20396
imp 20397 92
imp 20398 92
all 20399
imp 20400 92
+ 20 18873
= 20402 421
imp 20403 92
all 20404
imp 20405 92
spec 20399 1 1453
+ 8 17577
= 20408 20071
spec 20404 0 1453
= 20402 0
+ 1 161
= 0 20412
= 20412 0
+ 1 14829
spec 6 14829 1453
= 20412 5
refl 20071
law 20418
subst 20417 73 14829 17841 20419
subst 20414 20415 14829 20416 20420
subst 20413 20071 14829 20421 20419
subst 17570 14829 20071 20422 17841
subst 613 73 20071 20423 17586
= 20402 28
refl 20408
law 20426
subst 20425 17577 1 17579 20427
subst 20411 3098 8 3100 20428
subst 20411 8 20071 20424 20429
mp 20409 20410 20430
intro 20431
mp 20406 20407 20432
intro 20433
mp 20401 1453 20434
intro 20435
gen 20436
mp 431 1453 20437
intro 20438
dne 20439
intro 20440
gen 20441
gen 20442
mp 506 20393 20443
intro 20444
+ 125 940
= 18712 20446
imp 20447 92
all 20448
imp 20449 92
imp 20450 92
all 20451
imp 20452 92
+ 140 1846
= 18723 20454
imp 20455 92
all 20456
imp 20457 92
imp 20458 92
all 20459
imp 20460 92
+ 728 1059
+ 436 6421
= 20462 20463
imp 20464 92
all 20465
imp 20466 92
imp 20467 92
all 20468
imp 20469 92
* 1037 539
+ 436 20471
= 20472 20454
imp 20473 92
all 20474
imp 20475 92
spec 20468 72 1453
* 728 72
+ 140 20478
* 728 73
+ 125 20480
= 20479 20481
spec 20474 73 1453
= 20472 0
* 1060 8
+ 140 20485
* 1697 20
+ 436 20487
= 20488 0
+ 436 1060
= 20490 0
= 18712 0
+ 125 16439
* 1697 8
+ 140 20494
= 20495 0
* 0 6438
+ 20497 125
* 1037 161
+ 140 20499
= 0 20500
= 20500 0
+ 125 20497
spec 16833 20497 16834
= 20500 141
= 20499 0
* 728 14829
* 1037 898
= 20508 0
* 0 1060
* 8 1697
= 20511 62
refl 20510
law 20513
subst 20512 1060 6438 14924 20514
* 11925 20
spec 12140 20 12141
* 940 20
* 1063 125
= 20519 1491
refl 20518
law 20521
subst 20520 940 11925 12147 20522
= 0 20519
spec 12154 20 12155
subst 20524 20518 20507 20525 20522
subst 20509 20518 20516 20523 20526
subst 20509 20516 20510 20517 20527
subst 20509 20510 20497 20515 20528
= 20499 1846
refl 20480
law 20531
subst 20530 73 14829 17841 20532
subst 20506 20507 20497 20529 20533
refl 20481
law 20535
subst 20505 20480 20497 20534 20536
subst 20502 20503 20498 20504 20537
subst 20501 20481 20498 20538 20536
= 20495 141
= 20494 0
* 1223 8
= 20542 0
* 20 11925
* 125 12137
= 20545 0
* 14829 728
spec 18281 728 18282
* 73 728
* 161 1037
= 20550 12006
refl 20549
law 20552
subst 20551 73 14829 17841 20553
= 0 20550
spec 1482 728 18290
subst 20555 20549 20544 20556 20553
subst 20546 20549 20547 20554 20557
subst 20546 20547 20497 20548 20558
* 20 940
* 125 1063
= 20561 319
refl 20560
law 20563
subst 20562 940 11925 12147 20564
spec 12336 0 12337
subst 20543 20560 20544 20565 20566
subst 20543 20544 20497 20559 20567
= 20494 67
refl 16439
law 20570
subst 20569 1060 6438 14924 20571
subst 20541 12652 20497 20568 20572
refl 20493
law 20574
subst 20540 16439 20497 20573 20575
subst 20496 20503 20498 20504 20576
subst 20496 20498 20481 20539 20577
+ 140 67
= 18712 20579
= 0 1697
refl 1060
law 20582
subst 20581 1060 436 1453 20583
refl 440
law 20585
subst 20580 436 1060 20584 20586
subst 20492 20493 20481 20578 20587
subst 20491 440 20481 20588 1453
+ 436 14829
= 20488 20590
refl 20486
law 20592
subst 20591 1060 436 1453 20593
subst 20489 438 20481 20589 20594
* 8 6438
+ 20596 140
= 0 20488
+ 140 20596
spec 17017 20596 17018
= 20488 1190
= 20487 0
* 6438 8
* 1223 20
= 20604 0
* 20 6422
* 125 1220
= 20607 0
* 891 728
spec 1479 728 1485
* 72 728
* 539 1037
= 20612 12006
refl 20611
law 20614
subst 20613 72 891 1494 20615
= 0 20612
spec 1500 728 1505
subst 20617 20611 20606 20618 20615
subst 20608 20611 20609 20616 20619
subst 20608 20609 20596 20610 20620
* 20 1242
* 125 1648
= 20623 319
spec 12116 8 12117
refl 20622
law 20626
subst 20624 1242 6422 20625 20627
spec 12336 8 12337
subst 20605 20622 20606 20628 20629
subst 20605 20606 20596 20621 20630
= 20487 14829
refl 20485
law 20633
subst 20632 1060 6438 14924 20634
subst 20602 20603 20596 20631 20635
subst 20601 20485 20596 20636 20593
subst 20489 20599 20597 20600 20637
subst 20598 20486 20597 20638 20593
= 20472 1190
= 20471 0
* 728 891
* 1037 752
= 20643 0
* 8 1060
* 20 1697
= 20646 73
refl 20645
law 20648
subst 20647 1060 6438 14924 20649
* 6422 20
spec 12977 20 12978
* 1242 20
* 1648 125
= 20654 1491
refl 20653
law 20656
subst 20655 1242 6422 20625 20657
= 0 20654
* 1648 0
* 1037 73
= 20660 20661
spec 12126 8 12127
spec 20662 20 20663
subst 20659 20653 20642 20664 20657
subst 20644 20653 20651 20658 20665
subst 20644 20651 20645 20652 20666
subst 20644 20645 20596 20650 20667
= 20471 1846
refl 20478
law 20670
subst 20669 72 891 1494 20671
subst 20641 20642 20596 20668 20672
refl 20479
law 20674
subst 20640 20478 20596 20673 20675
subst 20484 20599 20597 20600 20676
subst 20484 20597 20486 20639 20677
subst 20484 20486 20481 20595 20678
mp 20482 20483 20679
intro 20680
mp 20476 20477 20681
intro 20682
mp 20470 1453 20683
intro 20684
gen 20685
mp 443 1453 20686
intro 20687
dne 20688
mp 20461 1453 20689
intro 20690
gen 20691
mp 446 1453 20692
intro 20693
dne 20694
mp 20453 1453 20695
intro 20696
gen 20697
mp 496 1453 20698
intro 20699
dne 20700
intro 20701
intro 20702
gen 20703
gen 20704
gen 20705
gen 20706
mp 503 20445 20707
intro 20708
spec 18718 0 1453
= 473 471
spec 18706 8 1453
+ 140 1064
= 0 20713
refl 471
law 20715
subst 20714 471 473 1453 20716
mp 20711 20712 20717
intro 20718
mp 18708 20710 20719
intro 20720
mp 18720 1453 20721
intro 20722
gen 20723
mp 476 1453 20724
intro 20725
dne 20726
mp 18711 1453 20727
intro 20728
gen 20729
mp 479 1453 20730
intro 20731
dne 20732
intro 20733
gen 20734
gen 20735
gen 20736
mp 493 20709 20737
intro 20738
= 20165 20446
imp 20740 92
all 20741
imp 20742 92
imp 20743 92
all 20744
imp 20745 92
= 20339 20454
imp 20747 92
all 20748
imp 20749 92
imp 20750 92
all 20751
imp 20752 92
+ 1037 1059
= 20754 20463
imp 20755 92
all 20756
imp 20757 92
imp 20758 92
all 20759
imp 20760 92
+ 1056 1219
+ 728 1101
= 20762 20763
imp 20764 92
all 20765
imp 20766 92
imp 20767 92
all 20768
imp 20769 92
* 1056 146
+ 1037 20771
= 20772 20463
imp 20773 92
all 20774
imp 20775 92
spec 20768 148 1453
* 1037 148
+ 728 20778
* 1037 28
+ 140 20780
= 20779 20781
spec 20774 28 1453
= 20772 0
+ 728 1697
+ 20785 1063
+ 1037 6553
+ 20787 1319
= 20788 0
+ 436 1648
+ 20790 1063
+ 728 6525
+ 20792 1319
= 20793 0
+ 18723 1648
+ 728 1319
+ 20796 6525
= 20797 0
+ 20454 1648
+ 436 1059
+ 20800 6525
= 20801 0
+ 1220 140
+ 12006 20803
* 1056 148
+ 436 20805
= 0 20806
= 20806 0
+ 12006 1220
+ 140 20809
+ 12008 6459
+ 436 20811
= 20812 0
+ 140 1220
+ 12006 20814
+ 436 6459
+ 12008 20816
+ 12008 0
= 20817 20818
spec 17017 1220 17018
refl 20815
law 20821
subst 20819 20814 20803 20820 20822
+ 436 20818
+ 12008 1190
= 20824 20825
spec 17092 12006 17093
spec 20826 1220 20827
subst 20813 20815 20804 20823 20828
= 20806 1190
= 20805 0
* 1037 45
* 1056 6579
= 20833 0
+ 1846 1648
+ 1059 6525
= 20836 0
+ 12006 1648
+ 12008 6525
= 20839 20818
spec 11983 20 11984
refl 20838
law 20842
subst 20840 1648 1220 20841 20843
+ 0 6525
= 20836 20845
refl 20835
law 20847
subst 20846 1846 12006 12018 20848
subst 20837 20838 20809 20844 20849
* 1056 11
+ 1059 6421
= 20851 20852
* 1073 11
+ 1219 1101
= 20854 20855
all 20856
spec 77 1037 1453
spec 20857 0 20858
spec 20853 20 20859
subst 20834 20835 20809 20850 20860
= 20805 6421
= 126 3523
spec 18 20 1453
spec 20863 0 20864
refl 20780
law 20866
subst 20862 28 45 20865 20867
subst 20831 20832 20809 20861 20868
refl 20781
law 20870
subst 20830 20780 20809 20869 20871
subst 20808 20810 20804 20829 20872
subst 20807 20781 20804 20873 20871
+ 12006 140
+ 20875 1220
+ 12008 436
+ 20877 6459
= 20878 0
+ 20877 0
= 20880 20825
+ 12355 0
+ 12354 11
= 20882 20883
all 20884
spec 26 12006 1453
spec 20885 140 20886
spec 20881 1220 20887
subst 20879 20815 20804 20823 20888
+ 20875 1648
+ 20877 6525
= 20891 20880
refl 20890
law 20893
subst 20892 1648 1220 20841 20894
= 20801 20845
= 20800 0
+ 140 12006
spec 17017 12006 17018
= 20800 1190
refl 20454
law 20901
subst 20900 1846 12006 12018 20902
subst 20897 20898 20875 20899 20903
refl 20799
law 20905
subst 20896 20454 20875 20904 20906
subst 20802 20890 20876 20895 20907
subst 20802 20876 20804 20889 20908
subst 20802 20804 20781 20874 20909
= 20797 20845
refl 20795
law 20912
subst 20911 18723 20454 1453 20913
subst 20798 20799 20781 20910 20914
+ 1220 436
+ 12137 20916
= 0 20797
+ 17059 1220
+ 15351 728
+ 20920 6459
= 20921 0
+ 436 1220
+ 12137 20923
+ 728 6459
+ 15351 20925
= 20926 15545
+ 0 728
= 1265 20928
spec 18 436 1453
spec 20929 1220 20930
refl 20924
law 20932
subst 20927 20923 20916 20931 20933
+ 20920 0
+ 15351 1265
= 20935 20936
spec 15511 436 15512
spec 20937 1220 20938
subst 20922 20924 20917 20934 20939
+ 17059 1648
+ 20920 6525
= 20942 20935
refl 20941
law 20944
subst 20943 1648 1220 20841 20945
= 20796 0
+ 436 12137
spec 20929 12137 20930
= 20796 1265
refl 18723
law 20951
subst 20950 1063 12137 15360 20952
subst 20947 20948 17059 20949 20953
subst 20911 18723 17059 20954 20913
subst 20798 20941 20919 20946 20955
subst 20798 20919 20917 20940 20956
subst 20918 20795 20917 20957 20913
+ 20916 12137
+ 6459 728
+ 20960 15351
= 20961 0
+ 1220 17059
+ 6459 15545
+ 6459 0
+ 15351 20965
= 20964 20966
+ 6418 11
+ 6418 0
+ 8 20969
= 20968 20970
all 20971
spec 37 1220 1453
spec 20972 12137 20973
spec 20967 436 20974
+ 1220 20948
+ 728 15351
+ 6459 20977
= 20978 20965
refl 20976
law 20980
subst 20979 20948 17059 20949 20981
+ 20960 0
+ 6459 1265
= 20983 20984
+ 6418 8
+ 20986 0
= 20987 20968
all 20988
spec 26 1220 1453
spec 20989 436 20990
spec 20985 12137 20991
subst 20962 20976 20963 20982 20992
subst 20962 20963 20917 20975 20993
+ 20916 1063
+ 20960 1319
= 20996 20983
refl 20995
law 20998
subst 20997 1063 12137 15360 20999
= 20793 15529
= 20792 0
= 20792 1265
refl 20790
law 21004
subst 21003 1648 1220 20841 21005
subst 21002 20923 20916 20931 21006
refl 20791
law 21008
subst 21001 20790 20916 21007 21009
subst 20794 20995 20959 21000 21010
subst 20794 20959 20917 20994 21011
subst 20794 20917 20795 20958 21012
subst 20794 20795 20781 20915 21013
= 20788 15529
refl 20786
law 21016
subst 21015 20785 20790 1453 21017
subst 20789 20791 20781 21014 21018
+ 1223 728
+ 12137 21020
= 0 20788
+ 21020 12137
+ 6464 1037
+ 21024 15351
= 21025 0
+ 12137 728
+ 1223 21027
+ 6464 15545
+ 6464 0
+ 15351 21030
= 21029 21031
+ 6435 11
+ 6435 0
+ 8 21034
= 21033 21035
all 21036
spec 37 1223 1453
spec 21037 12137 21038
spec 21032 728 21039
+ 728 12137
+ 1223 21041
+ 1037 15351
+ 6464 21043
= 21044 21030
spec 14949 12137 14950
refl 21042
law 21047
subst 21045 21041 21027 21046 21048
+ 21024 0
+ 6464 9940
= 21050 21051
+ 6435 8
+ 21053 0
= 21054 21033
all 21055
spec 26 1223 1453
spec 21056 728 21057
spec 21052 12137 21058
subst 21026 21042 21028 21049 21059
subst 21026 21028 21021 21040 21060
+ 21020 1063
+ 21024 1319
= 21063 21050
refl 21062
law 21065
subst 21064 1063 12137 15360 21066
= 20787 0
+ 728 1223
spec 14949 1223 14950
= 20787 9940
refl 20785
law 21072
subst 21071 1697 1223 11985 21073
subst 21068 21069 21020 21070 21074
subst 21015 20785 21020 21075 21017
subst 20789 21062 21023 21067 21076
subst 20789 21023 21021 21061 21077
subst 21022 20786 21021 21078 21017
+ 12137 1223
+ 728 21080
+ 15351 6464
+ 1037 21082
= 21083 0
+ 12137 21069
+ 1037 6464
+ 15351 21086
= 21087 15545
refl 21085
law 21089
subst 21088 21069 21020 21070 21090
+ 1037 15545
+ 15351 9940
= 21092 21093
+ 1056 11
+ 8 13936
= 21095 21096
all 21097
spec 37 728 1453
spec 21098 12137 21099
spec 21094 1223 21100
subst 21084 21085 21021 21091 21101
= 20772 9940
= 20771 0
* 1037 6579
* 1056 6718
= 21106 0
+ 1063 1697
+ 1319 6553
= 21109 0
+ 12137 1697
+ 15351 6553
= 21112 15545
refl 21111
law 21114
subst 21113 1697 1223 11985 21115
+ 0 6553
= 21109 21117
refl 21108
law 21119
subst 21118 1063 12137 15360 21120
subst 21110 21111 21080 21116 21121
* 1056 28
+ 1319 6421
= 21123 21124
spec 20857 8 20858
spec 21125 125 21126
subst 21107 21108 21080 21122 21127
= 20771 6421
spec 16833 8 16834
refl 20778
law 21131
subst 21129 148 6579 21130 21132
subst 21104 21105 21080 21128 21133
refl 20779
law 21135
subst 21103 20778 21080 21134 21136
subst 20784 21081 21021 21102 21137
subst 20784 21021 20786 21079 21138
subst 20784 20786 20781 21019 21139
mp 20782 20783 21140
intro 21141
mp 20776 20777 21142
intro 21143
mp 20770 1453 21144
intro 21145
gen 21146
mp 20457 1453 21147
intro 21148
dne 21149
mp 20761 1453 21150
intro 21151
gen 21152
mp 20460 1453 21153
intro 21154
dne 21155
mp 20753 1453 21156
intro 21157
gen 21158
mp 443 1453 21159
intro 21160
dne 21161
mp 20746 1453 21162
intro 21163
gen 21164
mp 446 1453 21165
intro 21166
dne 21167
intro 21168
intro 21169
gen 21170
gen 21171
gen 21172
gen 21173
mp 469 20739 21174
intro 21175
+ 125 159
= 472 21177
imp 21178 92
all 21179
imp 21180 92
= 472 159
imp 21182 92
all 21183
imp 21184 92
= 439 3407
imp 21186 92
all 21187
imp 21188 92
= 439 140
imp 21190 92
all 21191
imp 21192 92
imp 21189 21193
imp 17690 21194
= 940 8
imp 21196 92
all 21197
imp 21198 92
= 940 21
imp 21200 92
all 21201
imp 21202 92
= 940 20
imp 21204 92
all 21205
imp 21206 92
imp 21203 21207
imp 21199 21208
all 21209
spec 418 125 1453
spec 21210 20 21211
spec 21195 161 21212
= 161 161
spec 21183 8 1453
mp 21214 21215 14874
intro 21216
mp 21185 21213 21217
= 319 420
spec 21179 0 1453
= 470 0
= 0 21177
refl 420
law 21223
subst 21222 420 421 1453 21224
+ 1 470
= 0 21226
= 21226 0
+ 1 1491
spec 6 1491 1453
= 21226 5
refl 421
law 21232
subst 21231 319 1491 12233 21233
subst 21228 21229 1491 21230 21234
subst 21227 421 1491 21235 21233
subst 21221 1491 421 21236 12233
subst 21221 421 420 21225 21237
mp 21219 21220 21238
intro 21239
mp 21181 21218 21240
mp 497 1453 21241
intro 21242
gen 21243
mp 424 1453 21244
intro 21245
dne 21246
mp 401 1453 21247
intro 21248
gen 21249
mp 427 1453 21250
intro 21251
dne 21252
intro 21253
gen 21254
gen 21255
mp 435 21176 21256
intro 21257
= 319 3578
imp 21259 92
all 21260
imp 21261 92
= 472 21
imp 21263 92
all 21264
imp 21265 92
imp 21266 18001
imp 18323 21267
= 439 21
imp 21269 92
all 21270
imp 21271 92
imp 21272 17690
imp 18007 21273
all 21274
spec 413 20 1453
spec 21275 0 21276
spec 21268 8 21277
mp 409 21278 1453
spec 18999 0 19000
subst 18001 11 16 21280 1453
mp 21262 21279 21281
intro 21282
intro 21283
gen 21284
gen 21285
gen 21286
mp 419 21258 21287
intro 21288
+ 938 0
= 21290 140
imp 21291 92
all 21292
imp 21293 92
spec 105 140 1453
subst 21199 1 20 16343 21295
intro 21296
= 126 1
imp 21298 92
all 21299
imp 21300 92
spec 247 20 1453
= 5302 8592
imp 21303 92
all 21304
imp 21305 92
+ 3407 0
= 21307 3092
imp 21308 92
all 21309
imp 21310 92
= 141 1
imp 21312 92
all 21313
imp 21314 92
imp 21311 21315
+ 436 8
+ 21317 0
= 21318 21
imp 21319 92
all 21320
imp 21321 92
imp 21322 17554
all 21323
spec 179 20 1453
spec 21324 1 21325
spec 21316 125 21326
= 21290 8592
imp 21328 92
all 21329
imp 21330 92
= 5302 938
imp 21332 92
all 21333
imp 21334 92
= 5314 1032
imp 21336 92
all 21337
imp 21338 92
+ 1032 0
= 21340 8
imp 21341 92
all 21342
imp 21343 92
= 5314 8
imp 21345 92
all 21346
imp 21347 92
imp 21344 21348
imp 21339 21349
= 5328 20
imp 21351 92
all 21352
imp 21353 92
= 5328 8
imp 21355 92
all 21356
imp 21357 92
imp 121 21358
imp 21354 21359
all 21360
spec 138 3527 1453
spec 21361 919 21362
spec 21350 2848 21363
= 3527 919
= 3544 0
imp 21366 21348
spec 123 3527 1453
spec 21367 919 21368
= 0 938
spec 16833 20 16834
subst 21370 919 3527 21371 17192
mp 21365 21369 21372
mp 21335 21364 21373
= 141 8592
imp 21375 92
all 21376
imp 21377 92
= 21340 436
imp 21379 92
all 21380
imp 21381 92
imp 6297 21344
imp 21382 21383
+ 936 0
= 21385 20
imp 21386 92
all 21387
imp 21388 92
= 21385 8
imp 21390 92
all 21391
imp 21392 92
imp 121 21393
imp 21389 21394
all 21395
spec 138 919 1453
spec 21396 125 21397
spec 21384 2848 21398
mp 21294 21399 1453
= 125 2848
spec 6311 2848 6312
= 0 8592
refl 2848
law 21404
subst 21403 2848 125 4467 21405
mp 21401 21402 21406
mp 21378 21400 21407
mp 21331 21374 21408
mp 21306 21327 21409
mp 21301 21302 21410
mp 312 21297 21411
intro 21412
= 19145 140
imp 21414 92
all 21415
imp 21416 92
= 21290 437
imp 21418 92
all 21419
imp 21420 92
= 21340 1060
imp 21422 92
all 21423
imp 21424 92
+ 1060 0
= 21426 8
imp 21427 92
all 21428
imp 21429 92
imp 21430 21344
imp 21425 21431
spec 21396 472 21397
spec 21432 125 21433
= 919 472
imp 17185 21344
spec 123 919 1453
spec 21436 472 21437
= 0 437
refl 472
law 21440
subst 21439 472 919 1453 21441
mp 21435 21438 21442
mp 21421 21434 21443
= 13907 140
imp 21445 92
all 21446
imp 21447 92
= 19145 1064
imp 21449 92
all 21450
imp 21451 92
= 21426 3483
imp 21453 92
all 21454
imp 21455 92
+ 3483 0
= 21457 8
imp 21458 92
all 21459
imp 21460 92
imp 21461 21430
imp 21456 21462
+ 1697 0
= 21464 20
imp 21465 92
all 21466
imp 21467 92
= 21464 8
imp 21469 92
all 21470
imp 21471 92
imp 121 21472
imp 21468 21473
all 21474
spec 138 472 1453
spec 21475 470 21476
spec 21463 125 21477
= 1190 436
imp 21479 92
all 21480
imp 21481 92
= 1265 728
imp 21483 92
all 21484
imp 21485 92
= 21426 1242
imp 21487 92
all 21488
imp 21489 92
imp 121 21490
imp 21486 21491
= 9940 1037
imp 21493 92
all 21494
imp 21495 92
= 13929 1063
imp 21497 92
all 21498
imp 21499 92
imp 121 21500
imp 21496 21501
all 21502
= 13936 125
imp 21504 92
all 21505
imp 21506 92
= 13248 161
imp 21508 92
all 21509
imp 21510 92
imp 121 21511
imp 21507 21512
all 21513
all 21514
spec 170 140 1453
spec 21515 140 21516
spec 21503 0 21517
spec 21492 8 21518
spec 110 140 1453
mp 21482 21519 21520
mp 217 21521 19935
mp 21452 21478 21522
= 470 125
= 1064 0
imp 21525 21461
spec 123 470 1453
spec 21526 125 21527
mp 21524 21528 1453
mp 21448 21523 21529
mp 21417 21444 21530
mp 21294 21413 21531
mp 18327 1453 21532
intro 21533
= 940 140
imp 21535 92
all 21536
imp 21537 92
spec 21536 0 1453
= 18704 938
+ 0 1242
= 21541 15578
= 1242 140
imp 21542 21543
+ 0 1648
= 21545 16
= 1648 8
imp 21546 21547
all 21548
spec 49 439 1453
spec 21549 125 21550
spec 21544 140 21551
= 20165 0
+ 3483 1242
= 21554 0
* 728 148
= 21556 0
= 21556 940
refl 17355
law 21559
subst 21558 28 8 1453 21560
subst 21557 437 938 1453 21561
= 0 21556
* 728 126
+ 3483 940
= 21564 21565
* 1037 11
+ 1063 1846
= 21567 21568
all 21569
spec 77 436 1453
spec 21570 20 21571
spec 21566 0 21572
subst 21563 17355 17356 21573 21560
subst 21555 17355 938 21562 21574
= 20165 21541
= 0 3483
refl 1064
law 21578
subst 21577 1064 140 1453 21579
refl 18704
law 21581
subst 21576 140 1064 21580 21582
subst 21553 17356 938 21575 21583
mp 21540 21552 21584
mp 18324 21539 21585
intro 21586
mp 21538 1453 21587
intro 21588
gen 21589
mp 120 1453 21590
intro 21591
dne 21592
mp 18327 1453 21593
intro 21594
mp 213 21534 21595
intro 21596
dne 21597
mp 18327 1453 21598
intro 21599
gen 21600
mp 17331 1453 21601
intro 21602
dne 21603
mp 18323 1453 21604
intro 21605
gen 21606
mp 400 1453 21607
intro 21608
dne 21609
intro 21610
intro 21611
gen 21612
gen 21613
gen 21614
mp 414 21289 21615
intro 21616
mp 381 1453 1453
intro 21618
intro 21619
mp 383 1453 21620
intro 21621
dne 21622
mp 380 21623 16183
intro 21624
dne 21625
mp 252 1453 21626
mp 383 1453 16236
intro 21628
dne 21629
mp 371 1453 21630
mp 884 1453 1453
intro 21632
intro 21633
mp 886 17236 21634
intro 21635
dne 21636
spec 883 0 21637
mp 375 21638 1453
mp 371 21639 1453
intro 21640
intro 21641
gen 21642
mp 387 21631 21643
intro 21644
mp 390 21627 21645
intro 21646
intro 21647
gen 21648
gen 21649
gen 21650
mp 397 21617 21651
intro 21652
+ 20 54
+ 21654 0
= 21655 17166
imp 21656 92
all 21657
imp 21658 92
= 21307 21
imp 21660 92
all 21661
imp 21662 92
imp 21663 17627
all 21664
spec 179 8 1453
spec 21665 0 21666
spec 177 54 21667
= 182 17166
imp 21669 92
all 21670
imp 21671 92
= 21655 181
imp 21673 92
all 21674
imp 21675 92
+ 16832 0
= 21677 275
imp 21678 92
all 21679
imp 21680 92
= 21677 8
imp 21682 92
all 21683
imp 21684 92
imp 2643 21685
imp 21681 21686
+ 16836 0
= 21688 20
imp 21689 92
all 21690
imp 21691 92
= 21688 8
imp 21693 92
all 21694
imp 21695 92
imp 121 21696
imp 21692 21697
all 21698
spec 138 17166 1453
spec 21699 9 21700
spec 21687 16664 21701
= 17166 9
= 21654 0
imp 21704 21685
spec 123 17166 1453
spec 21705 9 21706
= 0 181
spec 18999 54 19000
= 0 21654
s 4220
= 21711 206
refl 17170
law 21713
subst 21712 3098 8 3100 21714
addS 8 1
law 21716
subst 21704 17170 9 21715 21717
refl 17166
law 21719
subst 21710 17166 9 21718 21720
subst 2893 17166 2937 21709 21721
refl 9
law 21723
subst 21708 9 2937 21722 21724
subst 21704 2937 9 21725 21709
mp 21703 21707 21726
mp 21676 21702 21727
= 10 17166
imp 21729 92
all 21730
imp 21731 92
imp 199 2643
imp 19393 21733
imp 121 6253
imp 3482 21735
all 21736
spec 138 9 1453
spec 21737 206 21738
spec 21734 16664 21739
mp 186 21740 1453
= 206 16664
imp 17163 199
spec 123 206 1453
spec 21743 16664 21744
subst 17167 16664 263 17165 17179
subst 17163 263 16664 21746 17181
mp 21742 21745 21747
mp 21732 21741 21748
mp 21672 21728 21749
mp 21659 21668 21750
intro 21751
gen 21752
gen 21753
mp 367 21653 21754
intro 21755
imp 331 92
all 21757
imp 21758 92
imp 18921 92
all 21760
imp 21761 92
spec 21760 0 1453
imp 544 18921
imp 611 18952
all 21765
imp 19047 18978
all 21767
all 21768
spec 335 125 1453
spec 21769 20 21770
spec 21766 8 21771
spec 21764 0 21772
mp 302 21773 1453
mp 331 21763 21774
intro 21775
mp 21762 1453 21776
intro 21777
gen 21778
mp 304 1453 21779
intro 21780
dne 21781
mp 21759 1453 21782
intro 21783
gen 21784
mp 307 19958 21785
intro 21786
dne 21787
mp 362 1453 21788
intro 21789
= 8 8
imp 204 21791
+ 62 20
= 21793 20
imp 21794 92
all 21795
imp 21796 92
imp 21797 92
imp 199 21798
imp 21799 92
imp 267 21800
imp 21801 92
imp 21792 21802
imp 21803 92
spec 360 8 1453
intro 16326
mp 21792 1453 21806
mp 21801 21807 20021
intro 21808
mp 21804 21805 21809
intro 21810
mp 362 1453 21811
intro 21812
mp 205 21790 21813
intro 21814
dne 21815
gen 21816
gen 21817
mp 364 21756 21818
intro 21819
mp 314 1453 20055
mp 297 1453 20049
spec 322 8 1453
mp 301 1453 19062
intro 21824
dne 21825
mp 299 21823 21826
intro 21827
mp 324 21822 21828
intro 21829
intro 21830
mp 328 21821 21831
intro 21832
intro 21833
gen 21834
gen 21835
gen 21836
gen 21837
mp 336 21820 21838
intro 21839
spec 268 0 1453
mp 267 21841 1453
imp 18834 92
all 21843
imp 21844 92
imp 18847 92
all 21846
imp 21847 92
subst 338 8 206 1453 16326
= 10 181
imp 21850 92
all 21851
imp 21852 92
+ 19409 8
= 21854 140
imp 21855 92
all 21856
imp 21857 92
imp 21858 92
imp 21853 21859
imp 21860 92
imp 21861 92
all 21862
spec 292 0 1453
spec 291 20 21864
+ 16623 0
= 21866 436
imp 21867 92
imp 18480 21868
imp 21869 92
imp 21870 92
all 21871
imp 21872 92
imp 21873 92
all 21874
imp 21875 92
= 10 572
imp 21877 92
all 21878
imp 21879 92
+ 577 0
= 21881 728
imp 21882 92
imp 21880 21883
imp 21884 92
imp 21885 92
all 21886
imp 21887 92
imp 21888 92
all 21889
imp 21890 92
spec 21889 0 1453
= 182 275
imp 21893 92
all 21894
imp 21895 92
imp 21896 21856
imp 21897 92
spec 21871 8 1453
mp 21896 1453 1453
mp 21855 21900 1453
intro 21901
mp 21898 21899 21902
intro 21903
mp 21873 21892 21904
intro 21905
mp 21891 1453 21906
intro 21907
gen 21908
mp 21857 1453 21909
intro 21910
dne 21911
intro 21912
mp 21858 1453 1453
intro 21914
intro 21915
mp 21860 1453 21916
intro 21917
dne 21918
mp 21858 21913 21919
intro 21920
mp 21853 1453 1453
intro 21922
intro 21923
mp 21860 1453 21924
intro 21925
dne 21926
mp 21853 21921 21927
intro 21928
mp 21861 21929 1453
mp 21876 1453 21930
intro 21931
gen 21932
mp 21863 21865 21933
intro 21934
dne 21935
subst 21848 206 8 21849 21936
mp 21845 1453 21937
intro 21938
gen 21939
mp 209 21842 21940
intro 21941
dne 21942
intro 21943
gen 21944
gen 21945
mp 311 21840 21946
intro 21947
= 281 181
imp 21949 92
all 21950
imp 21951 92
imp 21952 92
imp 279 21953
imp 21954 92
imp 21955 92
all 21956
imp 21957 92
imp 291 21958
all 21959
= 21854 1
imp 21961 92
all 21962
imp 21963 92
imp 21964 92
imp 21853 21965
imp 21966 92
imp 21967 92
all 21968
imp 21969 92
ind 291
+ 61 1
= 21972 1
imp 21973 92
all 21974
imp 21975 92
imp 21976 92
imp 273 21977
imp 21978 92
spec 21968 1 1453
spec 273 0 1453
mp 273 1453 21981
* 206 1
+ 21983 1
= 21984 1
spec 21974 1 1453
* 9 1
+ 21987 1
= 21988 0
mul0 206
law 21990
add0 21983
law 21992
subst 21989 21983 1 21991 21993
mp 21985 21986 21994
intro 21995
mp 21976 21982 21996
intro 21997
mp 21979 21980 21998
intro 21999
mp 21970 21971 22000
+ 580 8
= 22002 275
imp 22003 92
all 22004
imp 22005 92
imp 22006 92
imp 18480 22007
imp 22008 92
imp 22009 92
all 22010
imp 22011 92
mp 285 1453 1453
intro 22013
intro 22014
mp 287 1453 22015
intro 22016
dne 22017
* 572 0
+ 22019 8
= 22020 570
imp 22021 92
all 22022
imp 22023 92
imp 22024 92
imp 21880 22025
imp 22026 92
imp 22027 92
all 22028
imp 22029 92
= 9 275
imp 22031 92
s 181
+ 22033 0
= 22034 570
imp 22035 92
all 22036
imp 22037 92
+ 580 181
= 22039 275
imp 22040 92
all 22041
imp 22042 92
imp 22043 92
imp 22038 22044
imp 22045 92
spec 22028 9 1453
= 182 570
imp 22048 92
all 22049
imp 22050 92
imp 2893 92
s 275
+ 22053 0
= 22054 8
imp 22055 92
all 22056
imp 22057 92
imp 22052 22058
imp 2643 22059
spec 223 9 1453
spec 22060 275 22061
mp 22051 22062 1453
mp 22032 22063 1453
mp 22038 1453 22064
+ 280 9
= 22066 181
spec 22041 0 1453
+ 577 181
= 22069 0
s 281
+ 577 20
s 22072
= 22073 206
refl 22071
law 22075
subst 22074 281 20 1453 22076
addS 280 8
law 22078
subst 22070 22071 181 22077 22079
mp 22067 22068 22080
intro 22081
mp 22043 22065 22082
intro 22083
mp 22046 22047 22084
intro 22085
mp 22030 1453 22086
intro 22087
+ 580 1
= 22089 275
imp 22090 92
all 22091
imp 22092 92
imp 22093 92
imp 19337 22094
imp 22095 92
spec 22028 1 1453
spec 273 125 1453
mp 19337 1453 22098
* 275 206
+ 22100 1
= 22101 181
spec 22091 206 1453
+ 19825 1
= 22104 0
+ 280 275
= 19669 0
+ 67 0
+ 67 181
= 22108 22109
= 0 570
subst 21708 9 275 1453 21724
refl 275
law 22113
subst 22111 275 9 22112 22114
+ 61 9
refl 22116
law 22117
subst 22110 9 275 22115 22118
subst 22107 22066 181 22080 22119
mulS 275 0
law 22121
add0 22100
law 22123
subst 22105 22100 22106 22122 22124
subst 22105 22106 181 22120 22125
mp 22102 22103 22126
intro 22127
mp 22093 22099 22128
intro 22129
mp 22096 22097 22130
intro 22131
mp 22030 1453 22132
intro 22133
mp 22032 22088 22134
intro 22135
dne 22136
mp 22030 1453 22137
intro 22138
gen 22139
mp 284 22018 22140
intro 22141
dne 22142
intro 22143
mp 279 1453 1453
intro 22145
intro 22146
mp 287 1453 22147
intro 22148
dne 22149
mp 279 22144 22150
mp 22012 1453 22151
intro 22152
gen 22153
mp 290 1453 22154
intro 22155
dne 22156
intro 22157
gen 22158
mp 21960 22001 22159
gen 22160
mp 293 21948 22161
intro 22162
gen 20045
mp 274 22163 22164
intro 22165
spec 211 0 1453
mp 205 22167 20019
intro 22168
gen 22169
mp 269 22166 22170
intro 22171
mp 105 1453 16247
spec 95 0 1453
mp 95 1453 22174
intro 1453
intro 22176
gen 22177
mp 255 22175 22178
intro 22179
mp 258 22173 22180
intro 22181
gen 22182
mp 262 22172 22183
intro 22184
spec 227 0 1453
spec 226 1 22186
mp 246 22187 1453
mp 115 22188 16395
intro 22189
gen 22190
mp 248 22185 22191
intro 22192
imp 130 92
= 234 233
= 233 18150
imp 22196 3504
imp 3405 22197
= 18150 234
imp 22199 612
imp 17627 22200
all 22201
spec 239 8 1453
spec 22202 20 22203
spec 22198 0 22204
imp 5350 92
imp 22206 18463
spec 219 20 1453
spec 22207 8 22208
mp 22194 22209 1453
mp 690 22205 22210
* 125 9
= 0 22212
refl 233
law 22214
subst 22213 233 234 1453 22215
mp 22195 22211 22216
subst 338 8 20 22217 16326
mp 40 1453 22218
intro 22219
= 18150 233
imp 22221 6310
imp 145 22222
* 140 206
= 22224 234
imp 22225 3358
imp 17554 22226
all 22227
spec 239 20 1453
spec 22228 8 22229
spec 22223 0 22230
mp 130 22231 1453
mp 235 22232 1453
mp 40 1453 22233
intro 22234
mp 22194 22220 22235
intro 22236
dne 22237
intro 22238
gen 22239
gen 22240
gen 22241
mp 243 22193 22242
intro 22243
* 0 9
= 22245 1
= 140 141
= 0 8610
refl 4480
law 22249
subst 22248 4480 125 4482 22250
subst 22247 1 0 17500 22251
subst 4146 126 20 1453 22252
intro 22253
= 22108 1
+ 891 0
= 22256 1
imp 22257 204
spec 231 67 1453
spec 22258 0 22259
+ 891 8
= 22261 0
* 8 181
= 0 22263
mulS 0 8
law 22265
refl 22245
law 22267
subst 22264 22245 22108 22266 22268
subst 22262 22245 1 1453 22269
mp 22255 22260 22270
mp 204 22254 22271
intro 22272
+ 22212 22245
+ 22212 1
= 22274 22275
+ 0 22263
= 22277 2
= 22263 1
imp 22278 22279
* 20 275
+ 0 22281
= 22282 16
= 22281 8
imp 22283 22284
all 22285
spec 49 22245 1453
spec 22286 1 22287
spec 22280 22212 22288
* 140 181
+ 22290 22263
= 22291 0
* 126 9
* 3407 181
= 22294 0
* 20 9
* 125 181
= 22297 0
+ 22290 1
= 0 22299
add0 22212
law 22301
refl 22275
law 22303
subst 22300 22275 22212 22302 22304
= 0 22290
refl 22212
law 22307
subst 22306 22212 22296 1453 22308
subst 22298 22212 22275 22305 22309
* 0 181
= 22294 22311
refl 22293
law 22313
subst 22312 126 20 1453 22314
subst 22295 22296 22275 22310 22315
+ 898 125
+ 67 22317
+ 0 22318
= 0 22294
* 3523 2937
* 3514 2938
= 22322 0
+ 0 67
+ 22324 22317
+ 8 891
+ 22326 0
+ 8 22256
= 22327 22328
spec 26 0 1453
spec 25 67 22330
spec 22329 22317 22331
* 0 2937
* 125 2937
+ 22333 22334
* 8 2938
* 140 2938
+ 22336 22337
= 22338 0
+ 22324 22334
+ 22326 22337
= 22341 22327
= 22337 0
+ 125 898
spec 16833 898 16834
+ 16464 161
+ 16424 159
= 22347 0
+ 125 161
+ 140 159
= 22350 141
refl 22349
law 22352
subst 22351 161 898 1512 22353
= 22347 16814
refl 22346
law 22356
subst 22355 16464 125 16466 22357
subst 22348 22349 22344 22354 22358
* 140 263
+ 16424 472
= 22360 22361
* 436 11
+ 437 439
= 22363 22364
all 22365
spec 77 125 1453
spec 22366 54 22367
spec 22362 8 22368
subst 22343 22346 22344 22359 22369
subst 22343 22344 22317 22345 22370
refl 22340
law 22372
subst 22342 22334 22317 22371 22373
+ 0 22337
= 22338 22375
= 22336 0
+ 55 67
+ 17631 891
+ 0 891
= 22379 22380
spec 56 0 1453
refl 22378
law 22383
subst 22381 55 0 22382 22384
* 8 263
+ 17631 62
= 22386 22387
spec 77 0 1453
spec 76 54 22389
spec 22388 8 22390
subst 22377 22378 22324 22385 22391
refl 22335
law 22393
subst 22376 22333 22324 22392 22394
subst 22339 22340 22325 22374 22395
* 3514 0
+ 62 472
= 22397 22398
spec 83 0 1453
spec 82 125 22400
spec 22399 2937 22401
subst 22323 22335 22325 22396 22402
subst 22323 22325 22319 22332 22403
* 3523 9
* 3514 181
= 22406 22397
refl 22405
law 22408
subst 22407 9 2937 21722 22409
spec 16833 0 16834
subst 22312 126 3523 22411 22314
subst 22295 22405 22321 22410 22412
subst 22295 22321 22319 22404 22413
subst 22320 22293 22319 22414 22314
+ 22317 22324
+ 747 140
+ 22417 22326
= 22418 0
+ 67 125
+ 0 22420
+ 898 22421
+ 891 140
+ 8 22423
+ 747 22424
= 22425 0
+ 898 22420
+ 0 22427
+ 747 22423
+ 8 22429
= 22430 11
+ 747 22256
+ 891 13326
= 22432 22433
+ 1374 11
+ 8 13335
= 22435 22436
all 22437
spec 37 898 1453
spec 22438 67 22439
spec 22434 125 22440
refl 22428
law 22442
subst 22431 22427 22318 22441 22443
+ 747 11
+ 8 13326
= 22445 22446
spec 22438 0 22439
spec 22447 22420 22448
subst 22426 22428 22319 22444 22449
+ 125 22324
+ 898 22451
+ 140 22326
+ 747 22453
= 22454 13326
= 22453 0
+ 125 67
+ 0 22457
+ 140 891
+ 8 22459
= 22460 11
spec 16833 67 16834
refl 22458
law 22463
subst 22461 22457 22420 22462 22464
+ 140 11
+ 8 141
= 22466 22467
+ 436 11
+ 8 1190
= 22469 22470
all 22471
spec 37 125 1453
spec 22472 0 22473
spec 22468 67 22474
subst 22456 22458 22421 22465 22475
refl 22452
law 22477
subst 22455 22451 22421 22476 22478
+ 22417 0
+ 747 141
= 22480 22481
+ 1374 8
+ 22483 0
= 22484 22435
all 22485
spec 26 898 1453
spec 22486 125 22487
spec 22482 22324 22488
subst 22419 22452 22422 22479 22489
subst 22419 22422 22319 22450 22490
+ 22317 22245
+ 22417 22263
= 22493 22480
= 22263 0
= 22263 62
subst 22496 9 2937 21722 22268
subst 22495 22333 22324 22392 22497
refl 22492
law 22499
subst 22494 22245 22324 22498 22500
= 22291 22277
= 22290 0
= 22290 472
subst 22504 9 2937 21722 22308
subst 22503 22334 22317 22371 22505
refl 22274
law 22507
subst 22502 22212 22317 22506 22508
subst 22292 22492 22416 22501 22509
subst 22292 22416 22319 22491 22510
subst 22292 22319 22293 22415 22511
subst 22292 22293 22275 22316 22512
mp 22276 22289 22513
mp 22246 22273 22514
mp 6310 1453 22515
intro 22516
gen 22517
mp 129 1453 22518
intro 22519
dne 22520
intro 22521
intro 22522
gen 22523
gen 22524
gen 22525
mp 240 22244 22526
intro 22527
+ 8 206
= 22529 1
= 206 1
imp 22530 22531
imp 230 22532
all 22533
= 2 1
imp 22535 3381
ind 230
mp 22536 22537 20014
= 12 1
nz 11
law 22540
+ 20 9
= 0 22542
addS 8 0
law 22544
refl 22529
law 22546
subst 22543 22529 12 22545 22547
subst 3230 22529 1 1453 22548
mp 22539 22541 22549
intro 22550
dne 22551
intro 22552
intro 22553
gen 22554
mp 22534 22538 22555
gen 22556
mp 232 22528 22557
intro 22558
= 182 20
imp 22560 92
all 22561
imp 22562 92
spec 194 8 1453
spec 21737 0 21738
spec 18490 8 22565
imp 614 2643
imp 134 22567
spec 223 8 1453
spec 22568 0 22569
mp 121 22570 1453
mp 200 22571 1453
mp 199 22566 22572
mp 217 22573 1453
mp 22563 22564 22574
intro 22575
dne 22576
intro 22577
intro 22578
gen 22579
gen 22580
mp 228 22559 22581
intro 22582
mp 205 22167 1453
spec 969 0 1453
+ 570 8
= 22586 0
= 0 146
refl 148
law 22589
subst 22588 148 20 1453 22590
subst 313 20 148 22591 6315
= 22586 141
+ 54 3523
+ 125 206
+ 140 9
= 0 22596
= 22596 0
+ 125 263
+ 140 2937
= 22600 0
+ 54 126
+ 54 3407
= 22603 263
refl 22602
law 22605
subst 22604 126 3523 22411 22606
+ 140 263
+ 54 141
= 22608 22609
spec 22472 54 22473
spec 22610 0 22611
subst 22601 22602 22594 22607 22612
= 22596 141
refl 22595
law 22615
subst 22614 206 263 17181 22616
subst 22598 22599 22594 22613 22617
subst 22597 22595 22594 22618 22616
+ 3026 0
+ 4260 8
= 22621 0
+ 4260 0
= 22623 22609
+ 2937 0
= 22625 3231
all 22626
spec 26 54 1453
spec 22627 125 22628
spec 22624 0 22629
subst 22622 22602 22594 22607 22630
= 22586 16
refl 592
law 22633
subst 22632 275 3026 16851 22634
subst 22587 22620 22594 22631 22635
subst 22587 22594 22595 22619 22636
subst 22593 206 8 21849 22637
subst 22587 148 20 22592 22638
mp 960 22585 22639
intro 22640
mp 971 1453 22641
intro 22642
gen 22643
mp 209 22584 22644
intro 22645
dne 22646
mp 963 1453 22647
intro 22648
= 125 126
= 0 4480
refl 4220
law 22652
subst 22651 4220 20 4222 22653
subst 22650 1 0 17500 22654
subst 3052 28 8 1453 22655
mp 40 1453 22656
intro 22657
dne 22658
mp 963 1453 22659
intro 22660
mp 205 22649 22661
intro 22662
dne 22663
mp 963 1453 22664
intro 22665
gen 22666
mp 120 1453 22667
intro 22668
dne 22669
intro 22670
intro 22671
gen 22672
gen 22673
mp 224 22583 22674
intro 22675
= 11 181
imp 22677 92
all 22678
imp 22679 92
imp 915 22680
all 22681
imp 219 22682
all 22683
imp 115 92
imp 22685 246
all 22686
ind 219
mp 115 1453 16395
intro 22689
dne 22690
intro 22691
gen 22692
mp 22687 22688 22693
= 11 570
imp 22695 92
all 22696
imp 22697 92
spec 188 0 1453
spec 187 20 22699
spec 22207 0 1453
imp 5350 19361
spec 188 20 1453
spec 22702 0 22703
mp 134 22704 1453
subst 6253 206 8 21849 22705
mp 963 1453 22706
intro 22707
mp 5448 22701 22708
mp 2648 22700 22709
subst 22698 206 8 21849 22710
mp 18392 1453 22711
intro 22712
gen 22713
mp 209 22584 22714
intro 22715
dne 22716
mp 22680 1453 22717
intro 22718
= 11 275
imp 22720 92
all 22721
imp 22722 92
spec 115 9 1453
subst 22723 1 0 17500 22724
mp 22680 1453 22725
intro 22726
mp 205 22719 22727
intro 22728
dne 22729
intro 22730
gen 22731
intro 22732
gen 22733
mp 22684 22694 22734
mp 220 22676 22735
intro 22736
imp 22531 92
= 9 206
imp 22739 92
all 22740
imp 22741 92
imp 22738 22742
imp 211 22743
all 22744
imp 3381 92
= 1 206
imp 22747 92
all 22748
imp 22749 92
imp 22746 22750
ind 211
mp 3381 1453 3387
intro 22753
dne 22754
intro 22755
mp 22751 22752 22756
= 206 206
spec 22740 0 1453
refl 206
law 22760
mp 22758 22759 22761
intro 22762
intro 22763
intro 22764
gen 22765
mp 22745 22757 22766
mp 212 22737 22767
intro 22768
mp 199 22566 1453
subst 338 8 0 1453 16326
mp 3477 6307 22771
mp 217 22770 22772
mp 22563 22564 22773
intro 22774
intro 22775
gen 22776
gen 22777
mp 203 22769 22778
intro 22779
nz 0
law 22781
= 22529 3098
= 2723 2
= 9 1
imp 22784 22785
= 14066 16
= 181 8
imp 22787 22788
all 22789
spec 49 206 1453
spec 22790 1 22791
spec 22786 8 22792
= 22542 0
+ 181 8
= 22795 0
= 0 4220
refl 3098
law 22798
subst 22797 3098 8 3100 22799
subst 22796 8 3098 22800 1453
+ 54 16
= 0 22795
+ 2938 8
= 22804 0
= 3232 263
refl 3231
law 22807
subst 22806 11 16 21280 22808
+ 2938 0
+ 54 28
= 22810 22811
spec 22627 8 22628
spec 22812 0 22813
subst 22805 3231 22802 22809 22814
= 22795 16
refl 10
law 22817
subst 22816 9 2937 21722 22818
subst 22796 22625 22802 22815 22819
subst 22803 10 22802 22820 22818
+ 8 263
+ 20 2937
= 22823 0
+ 20 263
= 22825 22811
+ 125 11
+ 8 126
= 22827 22828
all 22829
spec 37 8 1453
spec 22830 54 22831
spec 22826 0 22832
subst 22824 3231 22802 22809 22833
= 22542 28
subst 22835 206 263 17181 22547
subst 22794 22822 22802 22834 22836
subst 22794 22802 10 22821 22837
subst 22794 10 3098 22801 22838
mp 22783 22793 22839
mp 22531 22782 22840
mp 92 1453 22841
intro 22842
gen 22843
mp 192 1453 22844
intro 22845
dne 22846
intro 22847
gen 22848
mp 195 22780 22849
intro 22850
spec 19391 0 1453
+ 275 8
= 22853 206
= 0 148
refl 28
law 22856
subst 22855 28 8 1453 22857
subst 338 8 28 22858 16326
= 22853 0
+ 54 45
s 28
s 148
= 0 22863
= 22863 0
+ 45 54
+ 6579 54
= 22867 0
+ 0 2938
= 22822 3231
spec 37 0 1453
spec 36 54 22871
spec 22870 20 22872
+ 0 21654
+ 8 16832
= 22875 11
spec 20863 54 20864
refl 22874
law 22878
subst 22876 21654 2938 22877 22879
= 11712 22828
spec 25 20 22330
spec 22881 54 22882
subst 22868 22874 22869 22880 22883
subst 22868 22869 22861 22873 22884
s 45
= 0 22867
+ 45 1
s 22888
+ 6579 1
s 22890
= 22891 206
add0 45
law 22893
refl 22889
law 22895
subst 22892 22888 45 22894 22896
addS 45 1
law 22898
subst 22868 22889 22886 22897 22899
refl 22866
law 22901
subst 22887 22866 22886 22900 22902
= 22863 206
refl 22862
law 22905
subst 22904 28 45 20865 22906
subst 22865 22886 22866 22903 22907
subst 22865 22866 22861 22885 22908
subst 22864 22862 22861 22909 22906
+ 3026 8
= 22911 0
+ 54 148
= 22913 263
refl 22811
law 22915
subst 22914 28 45 20865 22916
= 22620 22602
spec 22627 20 22628
spec 22918 0 22919
subst 22912 22811 22861 22917 22920
= 22853 16
= 0 16832
= 16832 0
= 16839 206
refl 21711
law 22926
subst 22925 4220 20 4222 22927
addS 20 1
law 22929
subst 22924 21711 181 22928 22930
refl 21654
law 22932
subst 22923 21654 181 22931 22933
subst 2898 21654 2938 22877 22934
refl 182
law 22936
subst 22922 181 2938 22935 22937
subst 22860 22810 22861 22921 22938
subst 22860 22861 22862 22910 22939
subst 22854 28 8 22859 22940
mp 183 22852 22941
intro 22942
mp 19393 1453 22943
intro 22944
gen 22945
mp 120 1453 22946
intro 22947
dne 22948
intro 22949
gen 22950
gen 22951
mp 189 22851 22952
intro 22953
spec 143 0 1453
+ 126 8
= 22956 21
= 21307 126
= 3407 125
imp 22958 22959
= 5362 11
= 5361 8
imp 22961 22962
all 22963
spec 43 126 1453
spec 22964 20 22965
spec 22960 8 22966
+ 3407 20
= 22968 0
+ 0 6579
+ 146 8
= 0 22971
= 22971 0
+ 6718 8
= 22974 0
+ 8 3523
spec 22830 0 22831
spec 35 125 22977
+ 20 3407
= 22979 28
refl 22828
law 22981
subst 22980 126 3523 22411 22982
+ 20 141
= 11648 22984
= 172 22827
all 22986
spec 26 8 1453
spec 22987 125 22988
spec 22985 0 22989
subst 22975 22828 22976 22983 22990
subst 22975 22976 22970 22978 22991
= 22971 16
refl 172
law 22994
subst 22993 148 6579 21130 22995
subst 22973 11712 22970 22992 22996
subst 22972 172 22970 22997 22995
+ 0 148
+ 8 146
= 23000 11
refl 22999
law 23002
subst 23001 148 6579 21130 23003
= 6240 22467
spec 25 125 22330
spec 23005 8 23006
subst 4921 22999 22970 23004 23007
= 22968 45
refl 22956
law 23010
subst 23009 126 3523 22411 23011
subst 22969 3524 22970 23008 23012
subst 22969 22970 172 22998 23013
subst 22969 172 21 1453 23014
mp 22957 22967 23015
mp 127 22955 23016
intro 23017
mp 145 1453 23018
intro 23019
gen 23020
mp 175 1453 23021
intro 23022
dne 23023
intro 23024
gen 23025
gen 23026
gen 23027
mp 180 22954 23028
intro 23029
= 16743 159
imp 23031 92
all 23032
imp 23033 92
= 16755 2388
imp 23035 92
all 23036
imp 23037 92
+ 898 472
+ 2388 23039
= 23040 159
spec 23036 23039 1453
+ 747 67
+ 16609 23043
= 23044 1491
+ 728 20
= 0 23046
refl 21317
law 23048
subst 23047 21317 140 1453 23049
subst 18940 140 21317 23050 19512
* 23046 8
+ 747 23052
+ 16609 23053
* 23046 0
= 23054 23055
= 0 3407
refl 126
law 23058
subst 23057 126 20 1453 23059
subst 313 20 126 23060 6315
= 23054 0
+ 898 1374
+ 2405 23063
+ 67 23064
* 21317 126
* 23046 3407
= 0 23067
= 23067 0
+ 8 436
* 23070 3523
+ 20 728
* 23072 3514
= 23073 0
+ 67 898
+ 2405 1374
+ 23075 23076
+ 891 747
+ 6422 1379
+ 23078 23079
= 23080 0
+ 898 23076
+ 67 23082
+ 747 23079
+ 891 23084
= 23085 22256
+ 747 17034
+ 6422 13326
= 23087 23088
spec 22438 2405 22439
spec 23089 1374 23090
refl 23083
law 23092
subst 23086 23082 23064 23091 23093
+ 23078 0
= 23095 22433
+ 752 8
+ 23097 0
+ 752 11
= 23098 23099
all 23100
spec 26 67 1453
spec 23101 898 23102
spec 23096 23076 23103
subst 23081 23083 23065 23094 23104
* 8 3523
* 436 3523
+ 23106 23107
* 20 3514
* 728 3514
+ 23109 23110
= 23111 0
+ 23075 23107
+ 23078 23110
= 23114 23095
= 23110 0
+ 439 2388
+ 1242 16609
= 23118 0
+ 2405 2388
+ 6422 16609
= 23121 17034
spec 11926 125 11927
refl 23120
law 23124
subst 23122 2388 1374 23123 23125
+ 0 16609
= 23118 23127
refl 23117
law 23129
subst 23128 439 2405 11928 23130
subst 23119 23120 23076 23126 23131
spec 21570 0 21571
spec 17360 125 23133
subst 23116 23117 23076 23132 23134
refl 23113
law 23136
subst 23115 23107 23076 23135 23137
+ 0 23110
= 23111 23139
= 23109 0
+ 62 898
+ 72 747
= 23143 12667
= 73 14829
spec 69 8 1453
spec 23145 0 23146
refl 23142
law 23148
subst 23144 62 67 23147 23149
spec 14849 0 14850
spec 75 125 23151
subst 23141 23142 23075 23150 23152
refl 23108
law 23154
subst 23140 23106 23075 23153 23155
subst 23112 23113 23077 23138 23156
* 23072 0
+ 73 940
= 23158 23159
* 148 0
+ 319 62
= 23161 23162
all 23163
spec 83 8 1453
spec 23164 436 23165
spec 23160 3523 23166
subst 23074 23108 23077 23157 23167
subst 23074 23077 23065 23105 23168
* 23070 126
* 23072 3407
= 23171 23158
refl 23170
law 23173
subst 23172 126 3523 22411 23174
* 0 3407
= 23067 23176
spec 20929 8 20930
refl 23066
law 23179
subst 23177 21317 23070 23178 23180
subst 23069 23170 23071 23175 23181
subst 23069 23071 23065 23169 23182
subst 23068 23066 23065 23183 23180
+ 2405 898
+ 67 23185
+ 1374 23186
+ 6422 747
+ 891 23188
+ 1379 23189
= 23190 0
+ 1374 23185
+ 67 23192
+ 1379 23188
+ 891 23194
= 23195 22256
= 23194 0
+ 1374 898
+ 2405 23198
+ 1379 747
+ 6422 23200
= 23201 17034
+ 0 1379
= 13349 23203
spec 18 1374 1453
spec 23204 898 23205
refl 23199
law 23207
subst 23202 23198 23063 23206 23208
+ 1379 17034
+ 6422 13349
= 23210 23211
+ 2482 11
+ 2482 0
+ 8 23214
= 23213 23215
all 23216
spec 37 1374 1453
spec 23217 2405 23218
spec 23212 898 23219
subst 23197 23199 23064 23209 23220
refl 23193
law 23222
subst 23196 23192 23064 23221 23223
+ 1379 22256
+ 891 13349
= 23225 23226
spec 23217 67 23218
spec 23227 23185 23228
subst 23191 23193 23065 23224 23229
* 21317 0
+ 898 23231
+ 1374 23232
+ 1379 23053
= 23234 13349
= 23053 0
+ 67 2405
+ 898 23237
+ 891 6422
+ 747 23239
= 23240 0
+ 898 2405
+ 67 23242
+ 747 6422
+ 891 23244
= 23245 22256
spec 16661 2405 16662
refl 23243
law 23248
subst 23246 23242 23185 23247 23249
spec 22434 2405 22440
subst 23241 23243 23186 23250 23251
= 23053 13326
= 23052 0
* 23070 0
* 23072 8
= 23256 0
+ 62 439
+ 72 1242
= 23259 0
+ 67 439
+ 891 1242
= 23262 22256
refl 23261
law 23264
subst 23263 439 2405 11928 23265
= 23259 21541
refl 23258
law 23268
subst 23267 62 67 23147 23269
subst 23260 23261 23237 23266 23270
spec 23160 0 23166
subst 23257 23258 23237 23271 23272
= 23052 67
refl 23231
law 23275
subst 23274 21317 23070 23178 23276
subst 23254 23255 23237 23273 23277
refl 23232
law 23279
subst 23253 23231 23237 23278 23280
subst 23236 23238 23186 23252 23281
refl 23233
law 23283
subst 23235 23232 23186 23282 23284
+ 0 23053
= 23054 23286
+ 2388 23232
refl 23288
law 23289
subst 23287 2388 1374 23123 23290
subst 23062 23233 23187 23285 23291
subst 23062 23187 23065 23230 23292
subst 23062 23065 23066 23184 23293
subst 23056 126 20 23061 23294
subst 23045 21317 140 23051 23295
mp 23041 23042 23296
intro 23297
mp 23038 1453 23298
intro 23299
gen 23300
mp 129 1453 23301
intro 23302
dne 23303
mp 23034 1453 23304
intro 23305
gen 23306
mp 144 1453 23307
intro 23308
dne 23309
intro 23310
intro 23311
gen 23312
gen 23313
gen 23314
gen 23315
mp 171 23030 23316
intro 23317
+ 1029 0
= 23319 146
imp 23320 92
all 23321
imp 23322 92
+ 1027 0
= 23324 1029
imp 23325 92
all 23326
imp 23327 92
+ 1029 11
= 23329 146
spec 23326 11 1453
+ 1027 21
= 23332 3523
+ 23046 0
= 23332 23334
= 23332 0
+ 8 6744
+ 0 23337
+ 21317 126
+ 23046 3407
= 0 23340
= 23340 0
+ 23070 3523
+ 23072 3514
= 23344 0
+ 0 6744
+ 8 23346
spec 35 6744 22977
+ 436 3523
+ 8 23349
+ 728 3514
+ 20 23351
= 23352 28
= 23351 0
+ 0 1029
+ 8 1027
= 23356 11
spec 20929 125 20930
refl 23355
law 23359
subst 23357 1029 6744 23358 23360
+ 1037 11
+ 8 9940
= 23362 23363
all 23364
spec 37 436 1453
spec 23365 0 23366
spec 17091 125 23367
subst 23354 23355 23346 23361 23368
refl 23350
law 23370
subst 23353 23349 23346 23369 23371
+ 23072 0
+ 20 1265
= 23373 23374
spec 22987 436 22988
spec 23375 3523 23376
subst 23345 23350 23347 23372 23377
subst 23345 23347 23338 23348 23378
+ 23070 126
+ 23072 3407
= 23381 23373
refl 23380
law 23383
subst 23382 126 3523 22411 23384
+ 0 3407
= 23340 23386
refl 23339
law 23388
subst 23387 21317 23070 23178 23389
subst 23342 23380 23343 23385 23390
subst 23342 23343 23338 23379 23391
subst 23341 23339 23338 23392 23389
+ 6744 16
+ 6768 3578
= 23395 0
+ 0 23070
+ 125 23397
+ 8 23072
+ 140 23399
= 23400 0
+ 125 23070
+ 0 23402
+ 140 23072
+ 8 23404
= 23405 11
+ 140 28
= 23407 22984
spec 22472 8 22473
spec 23408 436 23409
refl 23403
law 23411
subst 23406 23402 23337 23410 23412
spec 22468 23070 22474
subst 23401 23403 23338 23413 23414
+ 436 16
+ 125 23416
+ 728 3578
+ 140 23418
= 23419 141
= 23418 0
+ 0 21317
+ 8 23046
= 23423 11
refl 23422
law 23425
subst 23424 21317 23070 23178 23426
spec 17091 8 23367
subst 23421 23422 23397 23427 23428
refl 23417
law 23430
subst 23420 23416 23397 23429 23431
+ 140 1265
= 11746 23433
= 21318 22469
all 23435
spec 26 125 1453
spec 23436 436 23437
spec 23434 16 23438
subst 23396 23417 23398 23432 23439
subst 23396 23398 23338 23415 23440
+ 6744 11
+ 6768 21
= 23443 11746
refl 23442
law 23445
subst 23444 11 16 21280 23446
+ 0 21
= 23332 23448
refl 23329
law 23450
subst 23449 1029 6744 23358 23451
subst 23336 23442 23394 23447 23452
subst 23336 23394 23338 23441 23453
subst 23336 23338 23339 23393 23454
subst 23335 126 20 23061 23455
subst 23333 21317 140 23051 23456
mp 23330 23331 23457
intro 23458
mp 23328 1453 23459
intro 23460
gen 23461
mp 129 1453 23462
intro 23463
dne 23464
mp 23323 1453 23465
intro 23466
gen 23467
mp 144 1453 23468
intro 23469
dne 23470
intro 23471
intro 23472
gen 23473
gen 23474
gen 23475
gen 23476
mp 158 23318 23477
intro 23478
= 22466 20
spec 5358 11 1453
+ 436 21
= 23482 0
= 23482 16
= 0 5361
refl 3407
law 23486
subst 23485 3407 125 1453 23487
subst 16453 125 3407 23488 16455
+ 0 3514
+ 5361 8
= 0 23491
= 23491 0
= 5307 0
+ 8 15578
spec 35 140 22977
+ 20 21317
= 23497 28
spec 17017 0 17018
refl 22467
law 23500
subst 23498 141 15578 23499 23501
+ 20 1190
= 6245 23503
spec 22987 140 22988
spec 23504 0 23505
subst 23494 22467 23495 23502 23506
subst 23494 23495 23490 23496 23507
= 23491 16
spec 17017 8 17018
refl 21307
law 23511
subst 23509 3407 3514 23510 23512
subst 23493 6240 23490 23508 23513
subst 23492 21307 23490 23514 23512
+ 140 16
+ 436 3578
= 23517 0
+ 8 5361
= 23519 11
refl 23386
law 23521
subst 23520 3407 3514 23510 23522
spec 17092 0 17093
spec 22471 8 23524
subst 23518 23386 23490 23523 23525
= 23482 1190
refl 22466
law 23528
subst 23527 11 16 21280 23529
subst 23483 23516 23490 23526 23530
subst 23483 23490 21307 23515 23531
subst 23484 3407 125 23489 23532
subst 23483 126 20 23061 23533
mp 23480 23481 23534
intro 23535
mp 5360 1453 23536
intro 23537
gen 23538
mp 129 1453 23539
intro 23540
dne 23541
mp 17627 1453 23542
intro 23543
gen 23544
mp 129 1453 23545
intro 23546
dne 23547
intro 23548
intro 23549
gen 23550
gen 23551
gen 23552
mp 139 23479 23553
intro 23554
= 3098 0
spec 119 1 1453
= 4220 0
subst 23558 8 0 1453 3100
mp 23556 23557 23559
intro 23560
intro 23561
gen 23562
gen 23563
mp 124 23555 23564
intro 23565
spec 113 0 1453
mp 6 23567 17149
intro 23568
gen 23569
mp 116 23566 23570
intro 23571
spec 108 1 1453
mp 3 23573 2910
intro 23574
gen 23575
mp 111 23572 23576
intro 23577
* 0 1
= 23579 1
spec 103 1 1453
mul0 0
law 23582
mp 23580 23581 23583
intro 23584
gen 23585
mp 106 23578 23586
intro 23587
spec 98 0 1453
mp 59 23589 2929
intro 23590
gen 23591
mp 101 23588 23592
intro 23593
spec 93 54 1453
mp 56 23595 22382
intro 23596
gen 23597
mp 96 23594 23598
intro 23599
* 72 206
* 20 234
= 23601 23602
imp 87 23603
all 23604
* 62 1
* 8 23579
= 23606 23607
ind 87
* 72 1
= 23610 0
= 17577 73
= 0 20000
refl 23579
law 23614
subst 23613 23579 1 23583 23615
refl 20000
law 23617
subst 23612 1 23579 23616 23618
= 0 17577
mul0 8
law 23621
subst 23620 20000 1 23622 23618
subst 3208 20000 23607 23619 23623
mul0 62
law 23625
subst 23611 1 23607 23624 23626
mp 23608 23609 23627
* 539 9
= 23629 0
+ 85 72
* 539 8
+ 23632 539
= 23633 0
+ 86 72
+ 1461 539
= 23636 0
+ 62 8
* 20 23638
+ 72 20
* 125 23640
= 23641 319
= 0 22296
mulS 8 0
law 23644
refl 234
law 23646
subst 23643 234 23638 23645 23647
refl 23639
law 23649
subst 23642 23638 234 23648 23650
= 0 23641
* 125 298
+ 1461 319
= 23653 23654
spec 15879 62 15880
spec 23655 8 23656
subst 23652 23639 23635 23657 23650
subst 23637 23639 23602 23651 23658
+ 0 539
= 23633 23660
refl 23631
law 23662
subst 23661 85 86 1453 23663
subst 23634 23635 23602 23659 23664
mulS 72 0
law 23666
subst 23630 23631 23602 23665 23667
intro 23668
gen 23669
mp 23605 23628 23670
gen 23671
gen 23672
mp 90 23600 23673
intro 23674
* 919 8
= 23676 0
* 0 21
* 8 919
= 23679 0
+ 14829 67
+ 898 891
= 23682 0
+ 73 67
+ 161 891
= 23685 16986
spec 69 0 1453
spec 68 8 23687
refl 23684
law 23689
subst 23686 67 62 23688 23690
= 23682 22380
spec 68 20 23687
refl 23681
law 23694
subst 23692 14829 73 23693 23695
subst 23683 23684 80 23691 23696
* 8 126
+ 898 62
= 23698 23699
spec 76 20 22389
spec 23700 8 23701
subst 23680 23681 80 23697 23702
* 919 0
* 0 919
= 23704 23705
spec 69 21 1453
spec 23706 0 23707
subst 23677 23678 80 23703 23708
gen 23709
gen 23710
gen 23711
mp 84 23675 23712
intro 23713
* 20 22529
+ 72 233
= 23715 23716
imp 75 23717
all 23718
* 8 2
+ 62 20000
= 23720 23721
ind 75
* 20 3098
= 23724 0
= 72 0
+ 62 1
+ 72 1
= 23728 298
refl 23727
law 23730
subst 23729 1 20000 23623 23731
= 0 23728
add0 62
law 23734
subst 23733 23727 62 23735 23731
subst 23726 23727 23721 23732 23736
= 23724 73
refl 23720
law 23739
subst 23738 2 0 2910 23740
subst 23725 62 23721 23737 23741
mp 23722 23723 23742
* 125 22542
= 23744 0
* 20 12
* 125 2675
= 23747 0
+ 71 20
* 125 21
+ 23750 125
= 23751 0
+ 74 20
+ 539 161
+ 23754 125
= 23755 0
+ 73 20
+ 72 23757
+ 161 125
+ 539 23759
= 23760 540
mulS 20 0
law 23762
subst 22213 233 23757 23763 22215
refl 23758
law 23765
subst 23761 23757 233 23764 23766
+ 23754 0
+ 539 16986
= 23768 23769
+ 19131 0
+ 597 11
= 23771 23772
all 23773
spec 26 72 1453
spec 23774 73 23775
spec 23770 20 23776
subst 23756 23758 23716 23767 23777
= 23751 3523
refl 23749
law 23780
subst 23779 71 74 1453 23781
subst 23752 23753 23716 23778 23782
mulS 20 11
law 23784
subst 23748 23749 23716 23783 23785
= 23744 319
refl 23715
law 23788
subst 23787 22529 12 22545 23789
subst 23745 23746 23716 23786 23790
intro 23791
gen 23792
mp 23719 23743 23793
gen 23794
gen 23795
mp 78 23714 23796
intro 23797
* 206 8
= 234 23799
imp 68 23800
all 23801
= 23579 51
ind 68
= 20000 0
subst 17518 51 1 3112 17520
subst 23805 1 51 23806 23583
mp 23803 23804 23807
= 22296 0
= 23640 0
+ 67 8
* 9 20
= 0 23812
spec 65 0 1453
spec 64 8 23814
refl 23799
law 23816
subst 23813 23799 23811 23815 23817
= 23640 45
refl 23638
law 23820
subst 23819 62 67 1453 23821
subst 23810 23811 23799 23818 23822
subst 23809 23638 23799 23823 23645
intro 23824
gen 23825
mp 23802 23808 23826
gen 23827
mp 70 23798 23828
intro 23829
* 9 206
+ 234 206
= 23831 23832
imp 64 23833
all 23834
+ 23579 1
= 21983 23836
ind 64
= 21987 0
+ 20000 1
= 0 23840
add0 23579
law 23842
refl 23836
law 23844
subst 23841 23836 23579 23843 23845
subst 3208 23579 23836 23846 23616
subst 23839 1 23836 23847 21991
mp 23837 23838 23848
* 181 9
= 23850 0
+ 19406 181
= 23852 0
+ 63 9
+ 72 8
+ 23855 181
= 23856 0
+ 63 8
s 23858
+ 23855 20
s 23860
= 23861 0
+ 23638 0
s 23863
+ 23640 8
s 23865
= 23866 0
+ 23638 206
+ 23640 9
= 23869 2723
refl 23868
law 23871
subst 23870 23638 234 23648 23872
= 0 23869
addS 23638 0
law 23875
subst 23874 23868 23864 23876 23872
subst 23867 23868 23832 23873 23877
= 23861 206
+ 23855 0
+ 298 8
= 23880 23881
+ 19068 0
+ 540 8
= 23883 23884
all 23885
spec 32 62 1453
spec 23886 0 23887
spec 23882 8 23888
refl 23859
law 23890
subst 23879 23858 23863 23889 23891
subst 23862 23864 23832 23878 23892
addS 63 8
law 23894
subst 23857 23859 23832 23893 23895
= 23852 14066
subst 23897 61 63 1453 22118
subst 23853 23854 23832 23896 23898
mulS 9 0
law 23900
subst 23851 22116 23832 23899 23901
intro 23902
gen 23903
mp 23835 23849 23904
gen 23905
mp 66 23830 23906
intro 23907
* 54 206
= 23909 206
imp 59 23910
all 23911
* 54 1
= 23913 1
ind 59
mul0 54
law 23916
mp 23914 23915 23917
* 54 9
= 23919 0
= 2733 0
s 3011
s 2942
= 23923 0
s 58
s 2732
= 23926 206
refl 23925
law 23928
subst 23927 58 0 1453 23929
= 23923 206
add0 58
law 23932
refl 23922
law 23934
subst 23931 3011 58 23933 23935
subst 23924 23925 206 23930 23936
addS 58 1
law 23938
subst 23921 23922 206 23937 23939
mulS 54 0
law 23941
subst 23920 2832 206 23940 23942
intro 23943
gen 23944
mp 23912 23918 23945
mp 60 23908 23946
intro 23947
= 17631 0
+ 23579 0
+ 20000 8
= 23951 0
= 23951 16
refl 23950
law 23954
subst 23953 23579 1 23583 23955
subst 23952 5 0 17149 23956
mulS 0 1
law 23958
subst 23949 23950 0 23957 23959
gen 23960
mp 57 23948 23961
intro 23962
* 1 206
= 23964 1
imp 52 23965
all 23966
* 1 1
= 23968 1
ind 52
mul0 1
law 23971
mp 23969 23970 23972
* 1 9
= 23974 0
= 2738 0
add0 51
law 23977
subst 23976 51 1 1453 23978
mulS 1 0
law 23980
subst 23975 2831 1 23979 23981
intro 23982
gen 23983
mp 23967 23973 23984
mp 53 23963 23985
intro 23986
= 126 28
imp 23988 6310
= 141 11
imp 23990 3358
all 23991
spec 43 20 1453
spec 23992 8 23993
spec 23989 0 23994
= 148 0
spec 17 8 17164
subst 7893 16 11 23997 1453
subst 23996 45 11 23998 20865
mp 39 23995 23999
intro 24000
gen 24001
gen 24002
gen 24003
mp 50 23987 24004
intro 24005
+ 20 206
= 24007 22529
imp 24008 40
imp 41 24009
all 24010
= 3098 2
imp 24012 117
ind 41
subst 23558 2 0 2910 1453
subst 613 3098 0 24015 22800
intro 24016
mp 24013 24014 24017
= 22862 12
inj 28 11
law 24020
+ 125 9
= 24022 0
subst 24023 22529 12 22545 1453
= 0 24022
addS 20 0
law 24026
refl 24007
law 24028
subst 24025 24007 22862 24027 24029
subst 22865 24007 12 24024 24030
mp 24019 24021 24031
mp 39 1453 24032
intro 24033
intro 24034
gen 24035
mp 24011 24018 24036
gen 24037
gen 24038
mp 44 24006 24039
intro 24040
+ 125 21
= 24042 0
+ 919 8
= 24044 0
+ 20 126
= 5297 24046
spec 22987 20 22988
spec 24047 0 24048
= 24044 16
spec 20863 8 20864
refl 22
law 24052
subst 24050 21 3578 24051 24053
subst 24045 5460 34 24049 24054
= 0 24044
+ 125 28
= 3406 24057
= 21307 22466
all 24059
spec 26 20 1453
spec 24060 8 24061
spec 24058 0 24062
subst 24056 22 23 24063 24053
subst 24043 22 34 24055 24064
gen 24065
gen 24066
gen 24067
mp 38 24041 24068
intro 24069
+ 20 16
+ 148 20
= 0 24072
spec 24060 0 24061
spec 22986 8 24074
refl 29
law 24076
subst 24073 29 24071 24075 24077
= 24042 126
refl 23
law 24080
subst 24079 11 16 21280 24081
subst 24043 24071 29 24078 24082
subst 24045 23 29 24083 24063
gen 24084
gen 24085
gen 24086
mp 33 24070 24087
intro 24088
+ 21 206
+ 20 22529
= 24090 24091
imp 24 24092
all 24093
+ 11 1
+ 8 2
= 24095 24096
ind 24
+ 21 1
= 24099 0
= 21 28
= 0 3098
refl 2
law 24103
subst 24102 2 0 2910 24104
refl 11
law 24106
subst 24101 0 2 24105 24107
add0 11
law 24109
subst 24100 11 24096 24108 24110
mp 24097 24098 24111
+ 919 9
= 24113 0
s 22
s 24044
= 24116 0
s 23
s 24042
= 24119 0
+ 20 12
+ 125 2675
= 24122 126
refl 24121
law 24124
subst 24123 12 22529 22548 24125
= 0 24122
addS 20 11
law 24128
subst 24127 24121 24118 24129 24125
subst 24120 24121 24091 24126 24130
= 24116 206
refl 24115
law 24133
subst 24132 22 23 1453 24134
subst 24117 24118 24091 24131 24135
addS 21 0
law 24137
subst 24114 24115 24091 24136 24138
intro 24139
gen 24140
mp 24094 24112 24141
gen 24142
gen 24143
mp 27 24089 24144
intro 24145
+ 206 8
= 22529 24147
imp 17 24148
all 24149
= 2 5
ind 17
= 0 3092
refl 5
law 24154
subst 24153 5 0 17149 24155
subst 23556 0 5 24156 2910
mp 24151 24152 24157
s 16
+ 9 20
= 0 24160
spec 14 0 1453
spec 13 8 24162
refl 24147
law 24164
subst 24161 24147 24159 24163 24165
= 2675 206
refl 12
law 24168
subst 24167 11 16 1453 24169
subst 3230 24159 24147 24166 24170
subst 22794 12 24147 24171 22545
intro 24172
gen 24173
mp 24150 24158 24174
gen 24175
mp 19 24146 24176
intro 24177
+ 9 206
s 22529
= 24179 24180
imp 13 24181
all 24182
+ 206 1
= 24184 17169
ind 13
+ 9 1
= 24187 0
subst 22739 0 2 24105 22761
add0 206
law 24190
subst 24188 206 17169 24189 24191
mp 24185 24186 24192
+ 181 9
= 24194 0
s 10
s 22795
= 24197 0
s 12
s 2675
= 24200 206
refl 24199
law 24202
subst 24201 12 22529 22548 24203
= 24197 206
refl 24196
law 24206
subst 24205 10 12 1453 24207
subst 24198 24199 24180 24204 24208
addS 9 0
law 24210
subst 24195 24196 24180 24209 24211
intro 24212
gen 24213
mp 24183 24193 24214
gen 24215
mp 15 24178 24216
intro 24217
+ 1 206
= 24219 206
imp 6 24220
all 24221
ind 6
mp 2947 24223 2917
+ 1 9
= 24225 0
s 5
s 3092
= 24228 206
refl 24227
law 24230
subst 24229 5 0 1453 24231
addS 1 0
law 24233
subst 24226 24227 206 24232 24234
intro 24235
gen 24236
mp 24222 24224 24237
mp 7 24218 24238
intro 24239
gen 2910
mp 4 24240 24241"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 18
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 15 result5
    (link Peanis.Theory.pa target part5.rest 18 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 + n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n2 + n3)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → (n12 = (Nat.succ 0))))) → (((((∀ n12 : Nat, (((n8 * n12) = n6) → False)) → False) → (((((∀ n12 : Nat, (((n8 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = (n9 * n7)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n9 * n7)) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n4 + n5))) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n4 + n5))) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = (n8 * n11)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((n0 * n4) = n2) → (((n1 * n4) = n3) → (((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((((n0 * n8) + (n7 * n2)) + n12) = ((n1 * n8) + (n6 * n2))) → False)) → False) → (((∀ n12 : Nat, (((((n3 * n11) + (n10 * n5)) + n12) = ((n4 * n11) + (n9 * n5))) → False)) → False) → ((∀ n12 : Nat, (((((((n0 * n5) + (n3 * n2)) * (n8 * n11)) + (((n7 * n11) + (n10 * n8)) * (n2 * n5))) + n12) = ((((n1 * n5) + (n4 * n2)) * (n8 * n11)) + (((n6 * n11) + (n9 * n8)) * (n2 * n5)))) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → (((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False))) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2))) → False)) → False))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 + n1))) → ((∃ n13 : Nat, ((n12 * n13) = n6)) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n2 + n3))) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (n12 = (Nat.succ 0))))) → (((∃ n12 : Nat, ((n8 * n12) = n6)) ∧ ((∃ n12 : Nat, ((n8 * n12) = n7)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n6)) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (∃ n13 : Nat, ((n12 * n13) = n8))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = n8)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = n8)) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = (n9 * n7))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = (n9 * n7))) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n4 + n5)))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n9 * n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n4 + n5)))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n9 * n7)))) → (∃ n13 : Nat, ((n12 * n13) = (n8 * n11)))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (((n0 * n4) = n2) → (((n1 * n4) = n3) → (((∃ n5 : Nat, ((n0 + n5) = n1)) → (∃ n5 : Nat, ((n2 + n5) = n3))) ∧ ((∃ n5 : Nat, ((n2 + n5) = n3)) → (∃ n5 : Nat, ((n0 + n5) = n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((((n0 * n8) + (n7 * n2)) + n12) = ((n1 * n8) + (n6 * n2)))) → ((∃ n12 : Nat, ((((n3 * n11) + (n10 * n5)) + n12) = ((n4 * n11) + (n9 * n5)))) → (∃ n12 : Nat, ((((((n0 * n5) + (n3 * n2)) * (n8 * n11)) + (((n7 * n11) + (n10 * n8)) * (n2 * n5))) + n12) = ((((n1 * n5) + (n4 * n2)) * (n8 * n11)) + (((n6 * n11) + (n9 * n8)) * (n2 * n5))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) → (((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, ((n4 + n6) = n3)) → (∃ n6 : Nat, ((((n0 * n5) + (n4 * n2)) + n6) = ((n1 * n5) + (n3 * n2)))))) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → (∃ n6 : Nat, (((Nat.succ ((n0 * n5) + (n4 * n2))) + n6) = ((n1 * n5) + (n3 * n2)))))))))))))))))) :=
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
