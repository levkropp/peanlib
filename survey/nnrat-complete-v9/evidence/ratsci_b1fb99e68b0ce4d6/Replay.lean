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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
+ 1 3
= 108 5
imp 109 9
all 110
imp 111 9
imp 102 112
all 113
all 114
imp 112 115
all 116
imp 117 9
imp 107 118
imp 119 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
imp 845 302
all 1027
all 1028
imp 302 1029
all 1030
hyp
mp 893 1032 1032
mp 1031 1033 1032
intro 1034
intro 1035
imp 964 302
all 1037
imp 1028 1038
all 1039
imp 936 302
all 1041
ind 1028
= 1 5
imp 236 830
all 1045
all 1046
imp 1047 925
imp 1048 89
imp 1049 89
imp 232 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 937
spec 939 5 1032
spec 1059 1 1060
mp 936 1061 1032
refl 1
law 1063
subst 1044 1 51 1062 1064
spec 92 51 1032
subst 302 51 1 1065 1066
intro 1067
gen 1068
mp 1042 1043 1069
s 576
= 169 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 984
all 1076
all 1077
s 620
* 1079 5
s 1080
= 722 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 112
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1094 89
imp 1078 1095
imp 1096 89
imp 1097 89
imp 232 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
= 169 747
imp 1107 89
all 1108
imp 1109 89
* 5 780
s 1111
+ 1112 1
= 1113 258
imp 1114 89
all 1115
imp 1116 89
+ 263 1111
= 127 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
imp 251 1125
imp 1110 1126
all 1127
all 1128
* 846 5
s 1130
= 722 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 112
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1129 1145
imp 1146 89
imp 1147 89
imp 232 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
* 1 127
= 5 1157
imp 1158 89
imp 1156 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1106 1164
imp 850 1126
all 1166
all 1167
imp 1168 953
imp 1169 89
imp 1170 89
imp 232 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
v n10
* 5 1180
s 1181
+ 1182 1
= 1183 258
imp 1184 89
all 1185
imp 1186 89
+ 263 1181
= 127 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1187 1193
imp 1194 89
imp 251 1195
imp 968 1196
all 1197
all 1198
imp 1199 1003
imp 1200 89
imp 1201 89
imp 232 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
* 1 252
= 5 1211
imp 1212 89
imp 1210 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1179 1218
all 1219
spec 1025 17 1032
spec 1220 5 1221
spec 1165 1 1222
mp 964 1223 1032
= 1 17
mp 1016 1032 1032
intro 1226
intro 1227
mp 1018 1032 1228
intro 1229
dne 1230
refl 5
law 1232
subst 1225 5 1015 1231 1233
spec 309 1 1032
spec 308 112 1235
imp 1156 302
spec 1237 1 1032
mp 1014 1032 1032
intro 1239
intro 1240
mp 1018 1032 1241
intro 1242
dne 1243
mp 1014 1238 1244
mp 302 1236 1245
mp 417 1246 1032
subst 302 1015 5 1234 1247
mp 298 1032 1248
intro 1249
gen 1250
mp 1021 1224 1251
intro 1252
dne 1253
intro 1254
gen 1255
intro 1256
gen 1257
mp 1040 1070 1258
intro 1259
gen 1260
mp 1031 1036 1261
intro 1262
= 17 1157
imp 1264 89
imp 1156 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
= 169 780
imp 1271 89
all 1272
imp 1273 89
imp 1274 1196
all 1275
all 1276
* 1071 5
s 1278
= 722 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 112
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
imp 1292 89
imp 1277 1293
imp 1294 89
imp 1295 89
imp 232 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
= 112 1211
imp 1305 89
imp 1304 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
* 620 17
s 1312
= 7 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 5
= 112 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
imp 1326 89
all 1327
= 252 244
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 242 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
all 1338
spec 393 5 1032
spec 1339 1 1340
spec 391 112 1341
= 169 1180
imp 1343 89
all 1344
imp 1345 89
v n11
* 5 1347
s 1348
+ 1349 1
= 1350 258
imp 1351 89
all 1352
imp 1353 89
+ 263 1348
= 127 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 251 1362
imp 1346 1363
all 1364
all 1365
s 747
* 1367 5
s 1368
= 722 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 112
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1382 89
imp 1366 1383
imp 1384 89
imp 1385 89
imp 232 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
* 1 569
= 127 1395
imp 1396 89
imp 1394 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
spec 1400 1 1032
= 127 225
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 223 1408
imp 1409 89
= 569 244
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 242 1415
imp 1416 89
= 569 1118
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1117 1422
imp 1423 89
imp 1417 1424
imp 1110 1425
all 1426
all 1427
= 169 1131
imp 1429 89
all 1430
imp 1431 89
+ 1136 17
= 127 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1428 1441
imp 1442 89
imp 1443 89
imp 1410 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
spec 1302 17 1032
* 51 17
s 1451
= 217 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 51
= 112 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
* 256 127
s 1466
= 971 1467
imp 1468 89
all 1469
imp 1470 89
* 1 1467
+ 1472 969
= 252 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1471 1478
imp 1479 89
imp 804 1480
imp 968 1481
all 1482
all 1483
imp 1484 1327
imp 1485 89
imp 1486 89
imp 1465 1487
imp 1488 89
spec 1447 5 1032
mp 1465 1032 1032
= 722 1367
imp 1492 89
all 1493
imp 1494 89
= 7 441
imp 1496 89
all 1497
imp 1498 89
* 1 441
+ 1500 5
= 569 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
s 356
* 1509 252
s 1510
= 1113 1511
imp 1512 89
all 1513
imp 1514 89
* 1 1511
+ 1516 1111
= 569 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1515 1522
imp 1523 89
imp 1508 1524
imp 1495 1525
s 780
= 169 1527
imp 1528 89
all 1529
imp 1530 89
* 256 569
s 1532
= 1183 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 1181
= 576 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 585 1546
imp 1531 1547
all 1548
spec 1549 5 1032
spec 1526 1 1550
+ 576 1
= 1552 1071
imp 1553 89
all 1554
imp 1555 89
= 722 747
imp 1557 89
all 1558
imp 1559 89
+ 747 1
= 1561 5
imp 1562 89
all 1563
imp 1564 89
= 722 5
imp 1566 89
all 1567
imp 1568 89
imp 1565 1569
imp 1560 1570
= 619 17
imp 1572 89
all 1573
imp 1574 89
= 619 5
imp 1576 89
all 1577
imp 1578 89
imp 108 1579
imp 1575 1580
all 1581
spec 125 6 1032
spec 1582 569 1583
spec 1571 846 1584
mp 968 1585 1032
spec 102 569 1032
mp 1556 1586 1587
mp 1075 1551 1588
mp 804 1589 1032
intro 1590
intro 1591
gen 1592
gen 1593
mp 1484 1032 1594
mp 1326 1595 1032
intro 1596
mp 1486 1491 1597
intro 1598
mp 1489 1490 1599
intro 1600
mp 1449 1450 1601
intro 1602
mp 1304 1032 1603
* 1079 17
s 1605
= 896 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 894
= 112 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
= 619 1606
imp 1620 89
all 1621
imp 1622 89
+ 1611 127
= 112 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
+ 620 1
s 846
* 1633 112
s 1634
= 1632 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 252
= 127 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
= 7 1635
imp 1649 89
all 1650
imp 1651 89
+ 1640 5
= 127 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
= 127 1
imp 1660 1661
imp 1648 1662
s 1071
* 1664 127
s 1665
= 169 1666
imp 1667 89
all 1668
imp 1669 89
* 1 1666
+ 1671 17
= 252 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1670 1677
imp 1678 89
= 7 1666
imp 1680 89
all 1681
imp 1682 89
+ 1671 5
= 252 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 104
imp 1679 1692
all 1693
= 169 441
imp 1695 89
all 1696
imp 1697 89
+ 1500 17
= 569 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1698 1704
imp 1705 89
imp 1508 104
imp 1706 1707
all 1708
all 1709
= 576 519
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 517 1715
imp 1716 89
= 576 674
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 673 1722
imp 1723 89
imp 1724 104
imp 1717 1725
all 1726
all 1727
all 1728
spec 687 17 1032
spec 1729 5 1730
spec 1710 618 1731
spec 1694 112 1732
spec 1663 1211 1733
mp 1631 1734 1032
= 1632 620
imp 1736 89
all 1737
imp 1738 89
+ 846 1
= 1740 846
imp 1741 89
all 1742
imp 1743 89
* 846 112
s 1745
= 7 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 5
= 127 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
= 817 1635
imp 1760 89
all 1761
imp 1762 89
+ 1640 815
= 127 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1763 1769
imp 1770 89
imp 1759 1771
imp 1744 1772
imp 1075 1481
all 1774
spec 1775 127 1032
spec 1773 1 1776
spec 92 618 1032
mp 1739 1777 1778
mp 1326 1779 1032
mp 1619 1735 1780
mp 1305 1604 1781
intro 1782
mp 1308 1403 1783
intro 1784
mp 1402 1032 1785
intro 1786
gen 1787
mp 1328 1342 1788
intro 1789
dne 1790
intro 1791
mp 952 1032 1032
intro 1793
intro 1794
mp 954 1032 1795
intro 1796
dne 1797
mp 952 1792 1798
intro 1799
mp 853 1032 1032
intro 1801
intro 1802
mp 954 1032 1803
intro 1804
dne 1805
mp 853 1800 1806
intro 1807
mp 955 1032 1032
intro 1809
intro 1810
mp 957 1032 1811
intro 1812
dne 1813
mp 955 1808 1814
intro 1815
mp 232 1032 1032
intro 1817
intro 1818
mp 957 1032 1819
intro 1820
dne 1821
mp 232 1816 1822
intro 1823
mp 958 1824 1032
mp 1311 1032 1825
intro 1826
gen 1827
mp 960 1032 1828
intro 1829
dne 1830
mp 1270 1032 1831
intro 1832
gen 1833
mp 963 1032 1834
intro 1835
dne 1836
intro 1837
gen 1838
gen 1839
gen 1840
mp 1026 1263 1841
intro 1842
= 5 51
= 17 51
= 619 1452
imp 1846 89
all 1847
imp 1848 89
+ 1457 127
= 112 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1849 1855
imp 1856 89
= 7 1452
imp 1858 89
all 1859
imp 1860 89
+ 1457 5
= 112 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
= 112 1
imp 1869 1870
imp 1857 1871
* 51 112
s 1873
= 169 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 17
= 127 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
= 7 1874
imp 1888 89
all 1889
imp 1890 89
+ 1879 5
= 127 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 104
imp 1887 1900
all 1901
= 569 519
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 517 1907
imp 1908 89
= 569 674
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 673 1914
imp 1915 89
imp 1916 104
imp 1909 1917
all 1918
all 1919
all 1920
spec 687 5 1032
spec 1921 1 1922
spec 685 0 1923
spec 1902 17 1924
spec 1872 51 1925
mp 924 1926 1032
mp 232 1927 1032
intro 1928
mp 924 1032 1032
intro 1930
intro 1931
mp 926 1032 1932
intro 1933
dne 1934
mp 924 1929 1935
intro 1936
mp 912 1032 1032
intro 1938
intro 1939
mp 926 1032 1940
intro 1941
dne 1942
mp 912 1937 1943
intro 1944
mp 927 1032 1032
intro 1946
intro 1947
mp 929 1032 1948
intro 1949
dne 1950
mp 927 1945 1951
intro 1952
mp 929 1032 1819
intro 1954
dne 1955
mp 232 1953 1956
intro 1957
mp 930 1958 1032
mp 1845 1032 1959
intro 1960
gen 1961
mp 932 1032 1962
intro 1963
dne 1964
mp 1844 1032 1965
intro 1966
gen 1967
mp 935 1032 1968
intro 1969
dne 1970
intro 1971
gen 1972
gen 1973
mp 940 1843 1974
intro 1975
imp 964 89
all 1977
imp 1978 89
imp 891 1979
all 1980
imp 936 89
all 1982
imp 1983 89
ind 891
spec 1982 51 1032
spec 287 1 1032
mp 287 1986 1987
intro 1988
mp 1984 1985 1989
imp 1106 89
all 1991
imp 1992 89
* 1 17
spec 1991 1994 1032
* 112 569
s 1996
+ 1997 1
= 1998 1081
imp 1999 89
all 2000
imp 2001 89
+ 1086 1996
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1078 2011
imp 2012 89
imp 2013 89
imp 232 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 1014 2022
imp 740 1126
all 2024
all 2025
imp 2026 834
imp 2027 89
imp 2028 89
imp 232 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
* 112 576
s 2038
+ 2039 1
= 2040 859
imp 2041 89
all 2042
imp 2043 89
+ 864 2038
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 1168 2053
imp 2054 89
imp 2055 89
imp 232 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2037 2064
all 2065
spec 887 17 1032
spec 2066 5 2067
spec 2023 1 2068
mp 845 2069 1032
mp 884 1995 2070
intro 2071
mp 1993 1032 2072
intro 2073
gen 2074
mp 890 1032 2075
intro 2076
dne 2077
intro 2078
gen 2079
mp 1981 1990 2080
gen 2081
mp 893 1976 2082
intro 2083
* 127 569
s 2085
+ 2086 1
= 2087 1081
imp 2088 89
all 2089
imp 2090 89
+ 1086 2085
= 17 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
imp 1078 2100
imp 2101 89
imp 2102 89
imp 232 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
= 169 1367
imp 2112 89
all 2113
imp 2114 89
imp 2115 1126
all 2116
all 2117
* 252 576
s 2119
+ 2120 1
* 1633 5
s 2122
= 2121 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 2119
= 17 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
imp 2136 89
imp 2118 2137
imp 2138 89
imp 2139 89
imp 232 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
= 7 438
imp 2149 89
all 2150
imp 2151 89
* 1 438
+ 2153 5
= 569 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2152 2159
imp 2160 89
imp 2161 251
imp 2115 2162
all 2163
all 2164
imp 2165 89
imp 2136 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
* 1664 5
s 2174
= 722 2175
imp 2176 89
all 2177
imp 2178 89
* 1 2175
+ 2180 112
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2179 2186
imp 2187 89
imp 585 251
imp 1531 2189
all 2190
all 2191
imp 2192 89
imp 2188 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
* 17 127
= 780 749
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 746 2207
imp 2208 89
imp 2209 251
imp 740 2210
all 2211
all 2212
imp 2213 89
imp 736 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
all 2222
all 2223
spec 772 5 1032
spec 2224 1 2225
spec 770 356 2226
spec 2201 2202 2227
imp 1531 1196
all 2229
all 2230
* 569 747
s 2232
+ 2233 1
= 2234 2175
imp 2235 89
all 2236
imp 2237 89
+ 2180 2232
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 2246 89
imp 2231 2247
imp 2248 89
imp 2249 89
imp 232 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
s 1180
= 169 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 1363
all 2264
all 2265
* 576 780
s 2267
+ 2268 1
s 1367
* 2270 5
s 2271
= 2269 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 2267
= 17 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
imp 2285 89
imp 2266 2286
imp 2287 89
imp 2288 89
imp 232 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
= 112 225
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 223 2302
imp 2303 89
= 252 1188
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 1187 2309
imp 2310 89
imp 1335 2311
imp 1531 2312
all 2313
all 2314
= 112 2239
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2238 2320
imp 2321 89
imp 2322 89
imp 2315 2323
imp 2324 89
imp 2325 89
imp 2304 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
spec 2295 5 1032
spec 2329 1 1032
= 217 1874
imp 2334 89
all 2335
imp 2336 89
+ 1879 51
= 127 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
= 289 846
imp 2346 89
all 2347
imp 2348 89
= 289 1071
imp 2350 89
all 2351
imp 2352 89
* 51 127
s 2354
= 7 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 5
= 252 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 1869
imp 2353 2369
spec 2164 0 1032
spec 2370 51 2371
spec 293 252 1032
mp 2349 2372 2373
mp 2345 2374 1032
mp 232 1032 2375
= 5 576
imp 2377 89
* 256 252
s 2379
= 1113 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 1111
= 569 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
+ 256 1
= 2394 1367
imp 2395 89
all 2396
imp 2397 89
+ 1509 1
= 2399 1527
imp 2400 89
all 2401
imp 2402 89
* 1509 569
s 2404
= 7 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 5
= 576 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
* 1509 127
s 2419
= 7 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 5
= 252 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
imp 2418 2433
imp 2403 2434
* 1 747
imp 756 2161
imp 2263 2437
all 2438
spec 2439 6 1032
spec 2435 2436 2440
= 2399 6
imp 2442 89
all 2443
imp 2444 89
imp 1569 2445
spec 175 6 1032
spec 2446 576 2447
mp 1110 2448 1032
mp 2398 2441 2449
= 722 780
imp 2451 89
all 2452
imp 2453 89
* 356 569
s 2455
= 7 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 5
= 576 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
= 1183 2405
imp 2470 89
all 2471
imp 2472 89
+ 2410 1181
= 576 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 2469 2481
imp 2454 2482
* 256 576
s 2484
= 1350 2485
imp 2486 89
all 2487
imp 2488 89
* 1 2485
+ 2490 1348
= 747 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 756 2498
imp 1346 2499
all 2500
spec 2501 5 1032
spec 2483 1 2502
mp 1110 2503 1032
all 2439
s 1347
= 169 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 790
all 2511
all 2512
= 722 1527
imp 2514 89
all 2515
imp 2516 89
imp 681 2469
imp 2517 2518
imp 2513 2519
v n12
s 2521
= 169 2522
imp 2523 89
all 2524
imp 2525 89
* 168 780
s 2527
= 7 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 5
= 1180 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
imp 2541 756
imp 2526 2542
all 2543
all 2544
imp 2161 756
imp 2263 2546
imp 2545 2547
all 2548
* 168 1180
s 2550
= 7 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 5
= 1347 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
imp 2564 789
imp 568 2565
all 2566
all 2567
imp 585 789
imp 797 2569
imp 2568 2570
all 2571
all 2572
* 168 1347
s 2574
= 7 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 5
= 2521 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
= 1180 578
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 575 2593
imp 2594 89
imp 2588 2595
imp 568 2596
all 2597
all 2598
= 747 700
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 698 2604
imp 2605 89
imp 2606 2541
imp 797 2607
imp 2599 2608
all 2609
all 2610
all 2611
* 168 2521
s 2613
= 7 2614
imp 2615 89
all 2616
imp 2617 89
v n13
* 1 2614
+ 2620 5
= 2619 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2618 2626
imp 2627 89
imp 2628 585
imp 568 2629
all 2630
all 2631
imp 804 2564
imp 797 2633
imp 2632 2634
all 2635
all 2636
all 2637
all 2638
v n14
= 2640 782
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 779 2645
imp 2646 89
imp 2647 585
imp 568 2648
all 2649
all 2650
= 2521 578
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 575 2656
imp 2657 89
imp 804 2658
imp 797 2659
imp 2651 2660
all 2661
all 2662
all 2663
all 2664
all 2665
spec 813 252 1032
spec 2666 127 2667
spec 2639 112 2668
spec 2612 17 2669
spec 2573 1071 2670
spec 2549 5 2671
spec 2520 1 2672
mp 2505 2673 1032
mp 2115 2674 1032
mp 251 2675 1032
mp 2161 2504 2676
mp 2393 2450 2677
intro 2678
= 25 747
imp 2680 89
all 2681
imp 2682 89
= 17 1
imp 2684 89
imp 2685 1569
imp 121 2686
spec 210 5 1032
spec 2687 576 2688
= 722 6
imp 2690 89
all 2691
imp 2692 89
imp 2693 121
spec 325 5 1032
spec 2694 576 2695
mp 2115 2696 1032
mp 2683 2689 2697
mp 2378 2698 1032
mp 1110 2679 2699
mp 1125 1032 2700
intro 2701
* 17 1180
s 2703
+ 2704 1
s 6
* 2706 127
s 2707
= 2705 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 2703
= 252 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
subst 1225 5 576 1032 1233
s 1527
* 2723 127
s 2724
= 1183 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 1181
= 252 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
* 1367 112
s 2739
= 7 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 5
= 127 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
+ 1071 1
= 2754 2740
imp 2755 89
all 2756
imp 2757 89
+ 2745 576
= 127 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
+ 1367 1
* 1527 127
s 2768
= 2767 2769
imp 2770 89
all 2771
imp 2772 89
* 1 2769
+ 2774 747
= 252 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2773 2780
imp 2781 89
= 7 2769
imp 2783 89
all 2784
imp 2785 89
+ 2774 5
= 252 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
= 576 1
imp 2794 2795
imp 2782 2796
* 2259 252
s 2798
= 169 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 17
= 569 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
= 7 2799
imp 2813 89
all 2814
imp 2815 89
+ 2804 5
= 569 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2824 104
imp 2812 2825
all 2826
= 169 2456
imp 2828 89
all 2829
imp 2830 89
+ 2461 17
= 576 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
imp 2469 104
imp 2839 2840
all 2841
all 2842
= 747 519
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 517 2848
imp 2849 89
= 747 674
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 673 2855
imp 2856 89
imp 2857 104
imp 2850 2858
all 2859
all 2860
all 2861
spec 687 112 1032
spec 2862 17 2863
spec 2843 576 2864
spec 2827 569 2865
spec 2797 1 2866
* 1367 252
s 2868
= 2754 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 576
= 569 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
= 2767 1367
imp 2883 89
all 2884
imp 2885 89
+ 1527 1
= 2887 1527
imp 2888 89
all 2889
imp 2890 89
* 1527 569
s 2892
= 7 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 5
= 576 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
imp 2906 2794
imp 2891 2907
spec 2439 576 1032
spec 2908 569 2909
spec 92 1071 1032
mp 2886 2910 2911
mp 2882 2912 1032
mp 2766 2867 2913
= 169 482
imp 2915 89
all 2916
imp 2917 89
* 1 482
+ 2919 17
= 252 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
subst 2927 5 576 1032 1032
mp 2753 2914 2928
subst 2738 569 1 2929 1032
subst 2721 576 5 2722 2930
mp 1125 1032 2931
intro 2932
mp 2378 2702 2933
intro 2934
dne 2935
intro 2936
intro 2937
gen 2938
gen 2939
mp 2118 1032 2940
mp 2136 2941 1032
intro 2942
mp 2139 2376 2943
intro 2944
mp 2142 2333 2945
intro 2946
mp 2331 2332 2947
intro 2948
intro 2949
mp 2165 1032 1032
intro 2951
intro 2952
mp 2167 1032 2953
intro 2954
dne 2955
mp 2165 2950 2956
intro 2957
mp 2136 1032 1032
intro 2959
intro 2960
mp 2167 1032 2961
intro 2962
dne 2963
mp 2136 2958 2964
intro 2965
mp 2168 2966 1032
mp 2297 1032 2967
intro 2968
gen 2969
mp 2170 1032 2970
intro 2971
dne 2972
mp 2258 1032 2973
intro 2974
gen 2975
mp 2173 2228 2976
intro 2977
dne 2978
intro 2979
mp 736 1032 1032
intro 2981
intro 2982
mp 835 1032 2983
intro 2984
dne 2985
mp 736 2980 2986
intro 2987
mp 833 1032 1032
intro 2989
intro 2990
mp 835 1032 2991
intro 2992
dne 2993
mp 833 2988 2994
intro 2995
mp 836 1032 1032
intro 2997
intro 2998
mp 838 1032 2999
intro 3000
dne 3001
mp 836 2996 3002
intro 3003
mp 838 1032 1819
intro 3005
dne 3006
mp 232 3004 3007
intro 3008
mp 839 3009 1032
mp 2148 1032 3010
intro 3011
gen 3012
mp 841 1032 3013
intro 3014
dne 3015
mp 2111 1032 3016
intro 3017
gen 3018
mp 844 1032 3019
intro 3020
dne 3021
intro 3022
gen 3023
gen 3024
gen 3025
mp 888 2084 3026
intro 3027
* 356 576
s 3029
= 7 3030
imp 3031 89
all 3032
imp 3033 89
* 1 3030
+ 3035 5
= 747 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3034 3041
imp 3042 89
imp 3043 89
all 3044
imp 789 89
all 3046
imp 3047 89
= 1180 244
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 242 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
all 3058
spec 393 569 1032
spec 3059 252 3060
spec 3048 5 3061
= 169 3030
imp 3063 89
all 3064
imp 3065 89
+ 3035 17
= 747 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
* 618 747
s 3075
= 7 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 5
= 780 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
* 618 569
s 3090
= 169 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 17
= 576 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
= 7 3091
imp 3105 89
all 3106
imp 3107 89
+ 3096 5
= 576 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 3116 104
imp 3104 3117
* 620 576
s 3119
= 169 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 17
= 747 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
= 7 3120
imp 3134 89
all 3135
imp 3136 89
+ 3125 5
= 747 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 3145 104
imp 3133 3146
all 3147
* 356 747
s 3149
= 169 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 17
= 780 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
= 7 3150
imp 3164 89
all 3165
imp 3166 89
+ 3155 5
= 780 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 3175 104
imp 3163 3176
all 3177
all 3178
= 1180 519
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 517 3184
imp 3185 89
= 1180 674
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 673 3191
imp 3192 89
imp 3193 104
imp 3186 3194
all 3195
all 3196
all 3197
spec 687 252 1032
spec 3198 127 3199
spec 3179 17 3200
spec 3148 1 3201
spec 3118 5 3202
= 722 127
imp 3204 89
all 3205
imp 3206 89
= 619 252
imp 3208 89
all 3209
imp 3210 89
imp 3089 3116
imp 3211 3212
imp 740 2542
all 3214
spec 3215 17 1032
spec 3213 1 3216
mp 3207 3217 1032
mp 3043 3218 1032
mp 1508 3203 3219
mp 1706 3220 1032
subst 3089 1 5 3221 1032
mp 3074 1032 3222
intro 3223
gen 3224
mp 3045 3062 3225
intro 3226
dne 3227
intro 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
gen 3234
gen 3235
gen 3236
gen 3237
mp 814 3028 3238
intro 3239
imp 421 341
imp 302 3241
all 3242
+ 252 17
+ 3244 1
= 3245 5
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 302 3253
imp 3254 89
imp 3255 89
all 3256
+ 569 112
+ 3258 1
= 3259 5
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 344 3264
imp 3265 89
imp 3266 89
imp 302 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
spec 354 113 1032
spec 3272 5 3273
= 619 989
imp 3275 89
all 3276
imp 3277 89
+ 994 127
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 789 251
imp 968 3287
all 3288
all 3289
imp 3290 89
imp 3286 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 756 707
imp 740 3300
all 3301
all 3302
imp 3303 89
all 3304
+ 252 1
= 3306 5
imp 3307 89
all 3308
imp 3309 89
= 8 252
imp 3311 89
all 3312
imp 3313 89
imp 3314 341
imp 302 3315
all 3316
+ 569 1
= 3318 5
imp 3319 89
all 3320
imp 3321 89
imp 789 707
imp 968 3323
all 3324
all 3325
imp 3326 89
all 3327
imp 3328 89
imp 3322 3329
imp 3317 3330
imp 302 3331
= 1552 5
imp 3333 89
all 3334
imp 3335 89
imp 2541 707
imp 568 3337
all 3338
all 3339
imp 3340 89
all 3341
imp 3342 89
imp 3336 3343
imp 344 3344
imp 302 3345
all 3346
= 1347 578
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 575 3352
imp 3353 89
imp 3354 707
imp 568 3355
all 3356
all 3357
imp 3358 89
all 3359
imp 3360 89
imp 1565 3361
imp 344 3362
imp 302 3363
all 3364
all 3365
spec 720 127 1032
spec 3366 112 3367
spec 3347 17 3368
spec 3332 1 3369
mp 302 3370 1032
mp 3243 3371 1032
= 3306 3244
imp 3373 89
all 3374
imp 3375 89
= 3318 3258
imp 3377 89
all 3378
imp 3379 89
imp 3263 3322
imp 3380 3381
= 1552 17
imp 3383 89
all 3384
imp 3385 89
imp 108 3336
imp 3386 3387
all 3388
+ 127 5
spec 125 127 1032
spec 3389 3390 3391
spec 3382 1 3392
= 3390 3390
spec 3374 5 1032
refl 3390
law 3396
mp 3394 3395 3397
intro 3398
mp 3376 3393 3399
mp 3249 3400 1032
mp 3310 3372 3401
= 1632 1131
imp 3403 89
all 3404
imp 3405 89
+ 1136 252
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 2541 251
imp 1110 3415
all 3416
all 3417
imp 3418 89
imp 3414 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
* 620 112
s 3428
= 619 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 127
= 5 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
= 127 2154
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 2152 3447
imp 3448 89
= 112 2154
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 2152 3454
imp 3455 89
imp 3449 3456
imp 968 3457
all 3458
all 3459
imp 3460 89
imp 3442 3461
imp 3462 89
imp 3463 89
all 3464
imp 3314 473
imp 302 3466
all 3467
= 8 569
imp 3469 89
all 3470
imp 3471 89
imp 3472 554
imp 302 3473
all 3474
* 846 127
s 3476
= 169 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 17
= 5 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
= 252 578
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 575 3495
imp 3496 89
imp 3497 592
imp 1110 3498
all 3499
all 3500
imp 3501 89
imp 3490 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 337 3507
imp 3475 3508
imp 550 3509
imp 337 425
imp 302 3511
all 3512
= 5 1699
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 1698 3518
imp 3519 89
= 569 749
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 746 3525
imp 3526 89
= 112 749
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 746 3532
imp 3533 89
imp 3527 3534
imp 568 3535
all 3536
all 3537
imp 3538 89
imp 3520 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 421 3544
imp 3513 3545
imp 417 3546
all 3547
spec 608 1 1032
spec 607 5 3549
spec 3548 112 3550
spec 3510 17 3551
mp 298 3552 1032
mp 3468 3553 1032
= 3259 17
imp 3555 89
all 3556
imp 3557 89
= 113 3258
imp 3559 89
all 3560
imp 3561 89
+ 576 127
= 128 3563
imp 3564 89
all 3565
imp 3566 89
+ 3563 1
= 3568 5
imp 3569 89
all 3570
imp 3571 89
imp 3572 692
imp 3567 3573
= 3306 17
imp 3575 89
all 3576
imp 3577 89
imp 108 3310
imp 3578 3579
all 3580
spec 125 17 1032
spec 3581 3244 3582
spec 3574 5 3583
+ 17 252
= 3585 3244
spec 3560 252 1032
+ 1 112
= 113 3588
spec 15 17 1032
spec 3589 252 3590
mp 3586 3587 3591
intro 3592
mp 3562 3584 3593
mp 3558 3594 1032
mp 117 3554 3595
= 1740 1279
imp 3597 89
all 3598
imp 3599 89
+ 1284 569
= 17 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3600 3606
imp 3607 89
imp 2564 251
imp 1274 3609
all 3610
all 3611
imp 3612 89
imp 3608 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
spec 3619 1 1032
imp 789 3456
imp 968 3623
all 3624
all 3625
imp 3626 89
imp 3442 3627
imp 3628 89
spec 3422 17 1032
mp 3442 1032 1032
= 252 2462
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 2460 3636
imp 3637 89
= 127 2462
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 2460 3643
imp 3644 89
imp 3638 3645
imp 1560 3646
= 252 749
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 746 3652
imp 3653 89
imp 3527 3654
imp 1274 3655
all 3656
spec 3657 5 1032
spec 3647 1 3658
mp 968 3659 1032
* 356 780
s 3661
= 7 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 5
= 1180 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
imp 3675 3638
imp 1560 3676
imp 2564 3527
imp 1274 3678
all 3679
spec 3680 5 1032
spec 3677 1 3681
mp 968 3682 1032
mp 789 3683 1032
mp 3449 3660 3684
intro 3685
intro 3686
gen 3687
gen 3688
mp 3626 3631 3689
intro 3690
mp 3629 3630 3691
intro 3692
mp 3424 3622 3693
intro 3694
intro 3695
mp 3460 1032 1032
intro 3697
intro 3698
mp 3462 1032 3699
intro 3700
dne 3701
mp 3460 3696 3702
intro 3703
intro 3631
intro 3705
mp 3462 1032 3706
intro 3707
dne 3708
mp 3442 3704 3709
intro 3710
mp 3463 3711 1032
mp 3621 1032 3712
intro 3713
gen 3714
mp 3465 3596 3715
intro 3716
dne 3717
mp 3427 1032 3718
intro 3719
gen 3720
mp 3305 3402 3721
intro 3722
dne 3723
intro 3724
mp 3249 1032 1032
intro 3726
intro 3727
mp 3251 1032 3728
intro 3729
dne 3730
mp 3249 3725 3731
intro 3732
mp 3243 1032 1032
intro 3734
intro 3735
mp 3251 1032 3736
intro 3737
dne 3738
mp 3243 3733 3739
intro 3740
mp 3252 1032 1032
intro 3742
intro 3743
mp 3254 1032 3744
intro 3745
dne 3746
mp 3252 3741 3747
intro 3748
mp 302 1032 1032
intro 3750
intro 3751
mp 3254 1032 3752
intro 3753
dne 3754
mp 302 3749 3755
intro 3756
mp 3255 3757 1032
mp 3299 1032 3758
intro 3759
gen 3760
mp 3257 3274 3761
intro 3762
dne 3763
gen 3764
gen 3765
gen 3766
gen 3767
mp 773 3240 3768
intro 3769
= 169 127
imp 3771 89
all 3772
imp 3773 89
imp 756 3456
imp 3774 3775
all 3776
all 3777
imp 3778 89
all 3779
imp 3780 89
imp 337 3781
all 3782
= 25 17
imp 3784 89
all 3785
imp 3786 89
spec 3782 5 1032
spec 92 5 1032
mp 3787 3788 3789
intro 3790
= 169 618
imp 3792 89
all 3793
imp 3794 89
imp 3795 3775
all 3796
all 3797
imp 3798 89
all 3799
imp 3800 89
imp 480 3801
imp 3782 3802
all 3803
= 2 17
imp 3805 89
all 3806
imp 3807 89
imp 236 708
all 3809
all 3810
imp 3811 89
all 3812
imp 3813 89
imp 3808 3814
ind 3782
= 0 244
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 242 3821
imp 3822 89
imp 2161 3823
imp 236 3824
all 3825
all 3826
spec 3812 0 1032
= 169 17
imp 3829 89
all 3830
imp 3831 89
spec 181 5 1032
= 722 0
imp 3834 89
all 3835
imp 3836 89
imp 97 1569
imp 3837 3838
spec 1582 0 1583
spec 3839 5 3840
mp 236 3841 1032
spec 97 5 1032
mp 3808 3842 3843
mp 3832 3833 3844
intro 3845
dne 3846
intro 3847
intro 3848
gen 3849
gen 3850
mp 3827 3828 3851
intro 3852
intro 3853
mp 3815 3816 3854
mp 337 1032 1032
= 169 620
imp 3857 89
all 3858
imp 3859 89
imp 789 592
imp 3860 3861
all 3862
all 3863
imp 3864 89
all 3865
imp 3866 89
imp 2469 89
all 3868
imp 756 89
all 3870
imp 3871 89
= 780 244
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 242 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
all 3882
spec 393 252 1032
spec 3883 127 3884
spec 3872 5 3885
imp 2541 3534
imp 850 3887
all 3888
all 3889
imp 3890 89
all 3891
imp 3892 89
* 618 252
s 3894
= 169 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 17
= 5 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
imp 3654 3534
imp 740 3909
all 3910
all 3911
imp 3912 89
imp 3908 3913
imp 3914 89
imp 3915 89
all 3916
= 289 252
imp 3918 89
all 3919
imp 3920 89
= 59 569
imp 3922 89
all 3923
imp 3924 89
imp 3314 3925
imp 302 3926
all 3927
* 620 569
s 3929
= 169 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 17
= 5 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
= 569 782
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 779 3948
imp 3949 89
= 112 782
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 779 3955
imp 3956 89
imp 3950 3957
imp 968 3958
all 3959
all 3960
imp 3961 89
imp 3943 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3314 3967
imp 3928 3968
imp 3921 3969
= 289 569
imp 3971 89
all 3972
imp 3973 89
= 59 576
imp 3975 89
all 3976
imp 3977 89
imp 337 3978
imp 302 3979
all 3980
= 5 3067
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3066 3986
imp 3987 89
= 576 2534
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 2532 3993
imp 3994 89
= 112 2534
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 2532 4000
imp 4001 89
imp 3995 4002
imp 568 4003
all 4004
all 4005
imp 4006 89
imp 3988 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3472 4012
imp 3981 4013
imp 3974 4014
all 4015
= 747 578
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 575 4021
imp 4022 89
imp 4023 592
imp 568 4024
all 4025
all 4026
imp 4027 89
imp 564 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 337 4033
imp 557 4034
imp 550 4035
all 4036
all 4037
spec 608 5 1032
spec 4038 112 4039
spec 4016 17 4040
spec 3970 1 4041
mp 417 4042 1032
= 8 576
imp 4044 89
all 4045
imp 4046 89
imp 4047 3925
imp 302 4048
spec 4049 1 1032
mp 302 4050 1032
= 128 569
imp 4052 89
all 4053
imp 4054 89
= 25 252
imp 4056 89
all 4057
imp 4058 89
imp 3310 108
imp 4059 4060
spec 125 1 1032
spec 124 112 4062
spec 4061 252 4063
mp 421 4064 1032
mp 4055 4065 1032
mp 3472 4051 4066
intro 4067
intro 4068
gen 4069
mp 428 4043 4070
= 1552 127
imp 4072 89
all 4073
imp 4074 89
imp 1565 108
imp 2683 4076
spec 124 569 4062
spec 4077 112 4078
* 618 576
s 4080
= 7 4081
imp 4082 89
all 4083
imp 4084 89
* 1 4081
+ 4086 5
= 747 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4085 4092
imp 4093 89
= 8 747
imp 4095 89
all 4096
imp 4097 89
imp 4094 4098
= 8 780
imp 4100 89
all 4101
imp 4102 89
imp 789 4103
all 4104
= 8 1180
imp 4106 89
all 4107
imp 4108 89
imp 3055 4109
all 4110
all 4111
spec 613 569 1032
spec 4112 252 4113
spec 4105 17 4114
spec 4099 1 4115
mp 2469 4116 1032
mp 4047 4079 4117
mp 4075 4118 1032
mp 421 4071 4119
imp 2564 3957
imp 1075 4121
all 4122
all 4123
imp 4124 89
all 4125
imp 4126 89
spec 4125 1 1032
= 5 252
imp 4129 89
= 722 576
imp 4131 89
all 4132
imp 4133 89
= 569 3168
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 3167 4139
imp 4140 89
= 127 3168
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 3167 4146
imp 4147 89
imp 4141 4148
imp 4134 4149
= 252 2534
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 2532 4155
imp 4156 89
imp 3995 4157
imp 1110 4158
all 4159
spec 4160 5 1032
spec 4150 1 4161
mp 740 4162 1032
* 356 1180
s 4164
= 7 4165
imp 4166 89
all 4167
imp 4168 89
* 1 4165
+ 4170 5
= 1347 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
imp 4178 4141
imp 4134 4179
imp 2588 3995
imp 1110 4181
all 4182
spec 4183 5 1032
spec 4180 1 4184
mp 740 4185 1032
mp 2541 4186 1032
mp 3654 4163 4187
intro 4188
= 25 569
imp 4190 89
all 4191
imp 4192 89
spec 2687 252 2688
spec 2694 252 2695
mp 850 4195 1032
mp 4193 4194 4196
mp 4130 4197 1032
mp 740 4189 4198
mp 3534 1032 4199
intro 4200
* 6 747
s 4202
= 169 4203
imp 4204 89
all 4205
imp 4206 89
* 1 4203
+ 4208 17
= 127 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
subst 1225 5 252 1032 1233
* 846 780
s 4218
= 7 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 5
= 1180 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
* 1071 747
s 4233
= 7 4234
imp 4235 89
all 4236
imp 4237 89
* 1 4234
+ 4239 5
= 127 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4238 4245
imp 4246 89
= 619 4219
imp 4248 89
all 4249
imp 4250 89
+ 4224 127
= 1180 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4251 4257
imp 4258 89
* 1071 1180
s 4260
= 1632 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 252
= 1347 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
= 7 4261
imp 4275 89
all 4276
imp 4277 89
+ 4266 5
= 1347 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4278 4284
imp 4285 89
imp 4286 1661
imp 4274 4287
* 1367 1347
s 4289
= 169 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 17
= 2521 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
= 7 4290
imp 4304 89
all 4305
imp 4306 89
+ 4295 5
= 2521 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
imp 4315 104
imp 4303 4316
all 4317
* 356 2521
s 4319
= 169 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 17
= 2619 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
= 7 4320
imp 4334 89
all 4335
imp 4336 89
+ 4325 5
= 2619 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4337 4343
imp 4344 89
imp 4345 104
imp 4333 4346
all 4347
all 4348
= 2640 519
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 517 4354
imp 4355 89
= 2640 674
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 673 4361
imp 4362 89
imp 4363 104
imp 4356 4364
all 4365
all 4366
all 4367
spec 687 780 1032
spec 4368 747 4369
spec 4349 252 4370
spec 4318 112 4371
spec 4288 1 4372
mp 4259 4373 1032
mp 4232 4374 1032
subst 4247 112 1 4375 1032
intro 4376
* 6 1180
s 4378
= 169 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 17
= 1347 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
= 1 569
refl 252
law 4394
subst 4393 252 5 4217 4395
subst 4392 5 252 4396 1032
mp 4232 4377 4397
subst 4216 252 5 4217 4398
mp 3534 1032 4399
intro 4400
mp 4130 4201 4401
intro 4402
dne 4403
intro 4404
intro 4405
gen 4406
gen 4407
mp 3890 4128 4408
intro 4409
intro 4410
mp 3912 1032 1032
intro 4412
intro 4413
mp 3914 1032 4414
intro 4415
dne 4416
mp 3912 4411 4417
intro 4418
mp 3908 1032 1032
intro 4420
intro 4421
mp 3914 1032 4422
intro 4423
dne 4424
mp 3908 4419 4425
intro 4426
mp 3915 4427 1032
mp 4127 1032 4428
intro 4429
gen 4430
mp 3917 4120 4431
intro 4432
dne 4433
mp 3893 1032 4434
intro 4435
gen 4436
mp 3869 3886 4437
intro 4438
dne 4439
mp 3867 1032 4440
intro 4441
gen 4442
mp 3780 3856 4443
intro 4444
dne 4445
intro 4446
= 25 168
imp 4448 89
all 4449
imp 4450 89
imp 186 108
imp 4451 4452
spec 124 193 4062
spec 4453 17 4454
spec 102 1 1032
mp 102 4455 4456
mp 480 4457 1032
mp 337 4447 4458
intro 4459
intro 4460
gen 4461
mp 3804 3855 4462
mp 3783 3791 4463
intro 4464
intro 4465
intro 4466
gen 4467
gen 4468
gen 4469
gen 4470
mp 721 3770 4471
intro 4472
+ 527 5
= 4474 252
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 673 4479
imp 4480 89
+ 527 17
= 4482 252
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 517 4487
imp 4488 89
= 722 3895
imp 4490 89
all 4491
imp 4492 89
* 3895 1
+ 4494 112
= 4495 569
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4493 4500
imp 4501 89
= 7 3895
imp 4503 89
all 4504
imp 4505 89
+ 4494 5
= 4507 569
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 2684
imp 4502 4515
* 3930 1
+ 4517 17
= 4518 576
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 3934 4523
imp 4524 89
= 7 3930
imp 4526 89
all 4527
imp 4528 89
+ 4517 5
= 4530 576
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 104
imp 4525 4538
all 4539
= 644 747
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 643 4545
imp 4546 89
= 362 747
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 360 4552
imp 4553 89
imp 4554 104
imp 4547 4555
all 4556
all 4557
spec 663 127 1032
spec 4558 237 4559
spec 4540 5 4560
spec 4516 1 4561
+ 3900 5
= 569 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4506 4568
imp 4569 89
imp 4570 4514
* 571 1
+ 4572 5
= 4573 576
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 575 4578
imp 4579 89
imp 585 4580
all 4581
= 747 244
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 242 4587
imp 4588 89
= 376 747
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 242 4594
imp 4595 89
imp 4589 4596
all 4597
all 4598
spec 668 127 1032
spec 4599 112 4600
spec 4582 17 4601
spec 4571 5 4602
mp 526 4603 1032
mp 4489 4562 4604
spec 4571 1 4602
mp 681 4606 1032
mp 4481 4605 4607
intro 4608
intro 4609
gen 4610
gen 4611
gen 4612
gen 4613
gen 4614
mp 688 4473 4615
intro 4616
mp 242 1032 1032
intro 4618
intro 4619
mp 250 1032 4620
intro 4621
dne 4622
mp 242 1032 4623
mp 248 1032 1032
intro 4625
intro 4626
mp 250 1032 4627
intro 4628
dne 4629
spec 4484 1 1032
* 485 5
+ 4632 17
= 4633 1
= 1 252
refl 127
law 4636
subst 4635 127 244 1032 4637
= 4633 42
= 527 518
spec 66 238 1032
spec 4640 1 4641
refl 376
law 4643
subst 4639 375 243 4642 4644
subst 4634 244 127 4638 4645
mp 377 4631 4646
intro 4647
mp 4486 1032 4648
intro 4649
gen 4650
mp 247 4630 4651
intro 4652
dne 4653
mp 380 4624 4654
intro 4655
intro 4656
gen 4657
gen 4658
gen 4659
gen 4660
mp 669 4617 4661
intro 4662
imp 630 89
all 4664
= 112 17
+ 625 17
= 626 4667
+ 1 127
= 4669 3588
= 127 112
imp 4670 4671
+ 1 252
= 4673 13
= 252 5
imp 4674 4675
all 4676
spec 46 112 1032
spec 4677 17 4678
spec 4672 625 4679
+ 1312 127
= 4681 1
= 569 1
* 620 1
+ 4684 112
+ 1312 112
= 4685 4686
imp 337 2684
imp 121 4688
spec 214 5 1032
spec 4689 1 4690
= 722 620
imp 4692 89
all 4693
imp 4694 89
= 619 846
imp 4696 89
all 4697
imp 4698 89
+ 988 112
= 4700 569
+ 4684 127
= 4702 569
imp 4703 204
imp 4701 4704
imp 4699 4705
= 1632 1071
imp 4707 89
all 4708
imp 4709 89
+ 1130 127
= 4711 576
* 846 1
+ 4713 252
= 4714 576
imp 4715 204
imp 4712 4716
imp 4710 4717
all 4718
= 1740 1367
imp 4720 89
all 4721
imp 4722 89
+ 1278 252
= 4724 747
* 1071 1
+ 4726 17
= 4727 747
imp 4728 204
imp 4725 4729
imp 4723 4730
all 4731
all 4732
= 619 1527
imp 4734 89
all 4735
imp 4736 89
+ 1368 112
= 4738 780
* 1367 1
+ 4740 17
= 4741 780
imp 4742 204
imp 4739 4743
imp 4737 4744
all 4745
all 4746
all 4747
= 626 1180
= 629 1180
imp 4750 204
imp 4749 4751
imp 624 4752
all 4753
all 4754
all 4755
all 4756
spec 638 252 1032
spec 4757 127 4758
spec 4748 17 4759
spec 4733 112 4760
spec 4719 1 4761
spec 4706 5 4762
mp 4695 4763 1032
mp 630 4764 1032
mp 627 4765 1032
mp 108 4691 4766
= 1632 846
imp 4768 89
all 4769
imp 4770 89
= 4681 569
= 4685 569
imp 4773 337
imp 4772 4774
imp 4771 4775
= 1740 1071
imp 4777 89
all 4778
imp 4779 89
+ 1130 252
= 4781 576
+ 4713 127
= 4783 576
imp 4784 204
imp 4782 4785
imp 4780 4786
all 4787
= 2754 1367
imp 4789 89
all 4790
imp 4791 89
+ 1278 569
= 4793 747
imp 4794 4729
imp 4792 4795
all 4796
all 4797
spec 4748 112 4759
spec 4798 17 4799
spec 4788 5 4800
spec 4776 1 4801
mp 624 4802 1032
mp 627 4803 1032
mp 630 4804 1032
mp 204 4767 4805
subst 1225 5 1 4806 1233
subst 1044 1 5 4807 1064
refl 4667
law 4809
subst 4687 5 1 4808 4810
= 1 4700
refl 629
law 4813
subst 4812 629 252 1032 4814
subst 4683 629 4667 4811 4815
subst 4682 252 4667 4816 1032
mp 4668 4680 4817
mp 4666 1032 4818
intro 4819
gen 4820
mp 4665 1032 4821
intro 4822
dne 4823
mp 37 1032 4824
intro 4825
gen 4826
mp 647 1032 4827
intro 4828
dne 4829
intro 4830
mp 655 1032 1032
intro 4832
intro 4833
mp 657 1032 4834
intro 4835
dne 4836
mp 655 4831 4837
intro 4838
mp 360 1032 1032
intro 4840
intro 4841
mp 657 1032 4842
intro 4843
dne 4844
mp 360 4839 4845
intro 4846
mp 658 4847 1032
intro 4848
mp 648 1032 1032
intro 4850
intro 4851
mp 650 1032 4852
intro 4853
dne 4854
mp 648 4849 4855
intro 4856
mp 643 1032 1032
intro 4858
intro 4859
mp 650 1032 4860
intro 4861
dne 4862
mp 643 4857 4863
intro 4864
mp 651 4865 1032
intro 4866
intro 4867
gen 4868
gen 4869
gen 4870
gen 4871
mp 664 4663 4872
intro 4873
s 4681
+ 4875 1
= 4876 4681
imp 4877 89
all 4878
imp 4879 89
spec 181 626 1032
+ 4700 1
= 4882 4681
imp 4883 89
all 4884
imp 4885 89
= 4876 4700
imp 4887 89
all 4888
imp 4889 89
+ 1745 252
s 4891
+ 4892 1
* 846 17
+ 4894 127
= 4893 4895
imp 4896 89
all 4897
imp 4898 89
+ 4895 1
= 4900 5
imp 4901 89
all 4902
imp 4903 89
= 4893 5
imp 4905 89
all 4906
imp 4907 89
imp 4904 4908
imp 4899 4909
* 1071 127
+ 4911 569
s 4912
+ 4913 1
= 4914 17
imp 4915 89
all 4916
imp 4917 89
= 4914 5
imp 4919 89
all 4920
imp 4921 89
imp 108 4922
imp 4918 4923
all 4924
s 626
spec 125 4926 1032
spec 4925 629 4927
spec 4910 626 4928
+ 1312 620
+ 4930 1
= 4931 4700
imp 4932 89
all 4933
imp 4934 89
= 4876 4930
imp 4936 89
all 4937
imp 4938 89
+ 1745 846
= 4893 4940
imp 4941 89
all 4942
imp 4943 89
+ 4940 1
= 4945 5
imp 4946 89
all 4947
imp 4948 89
imp 4949 4908
imp 4944 4950
+ 625 618
spec 4925 4952 4927
spec 4951 629 4953
+ 1312 618
+ 4955 1
= 4956 4930
imp 4957 89
all 4958
imp 4959 89
= 4876 4955
imp 4961 89
all 4962
imp 4963 89
+ 1745 620
= 4893 4965
imp 4966 89
all 4967
imp 4968 89
+ 4965 1
= 4970 5
imp 4971 89
all 4972
imp 4973 89
imp 4974 4908
imp 4969 4975
+ 625 356
spec 4925 4977 4927
spec 4976 4952 4978
= 4926 4977
= 4875 1
imp 4981 4908
spec 110 4926 1032
spec 4982 4977 4983
= 1 4955
addS 625 112
law 4986
refl 4977
law 4988
subst 4985 4977 4926 4987 4989
mp 4980 4984 4990
mp 4964 4979 4991
+ 1312 1
= 4993 1312
imp 4994 89
all 4995
imp 4996 89
+ 1745 1
= 4998 1745
imp 4999 89
all 5000
imp 5001 89
= 1632 5
imp 5003 89
all 5004
imp 5005 89
+ 1745 5
= 4970 5007
imp 5008 89
all 5009
imp 5010 89
imp 5006 5011
imp 5002 5012
+ 4911 1
= 5014 4911
imp 5015 89
all 5016
imp 5017 89
+ 4911 17
+ 5019 1
+ 4911 5
= 5020 5021
imp 5022 89
all 5023
imp 5024 89
imp 108 5025
imp 5018 5026
all 5027
+ 2868 1
= 5029 112
imp 5030 89
all 5031
imp 5032 89
+ 2868 17
+ 5034 1
= 5035 135
imp 5036 89
all 5037
imp 5038 89
imp 108 5039
imp 5033 5040
all 5041
all 5042
spec 144 625 1032
spec 5043 625 5044
spec 5028 356 5045
spec 5013 618 5046
spec 92 625 1032
mp 4997 5047 5048
mp 624 5049 1032
mp 4960 4992 5050
mp 4939 4954 5051
+ 988 1
= 5053 4700
imp 5054 89
all 5055
imp 5056 89
= 4931 988
imp 5058 89
all 5059
imp 5060 89
= 4945 4894
imp 5062 89
all 5063
imp 5064 89
+ 4894 1
= 5066 5
imp 5067 89
all 5068
imp 5069 89
imp 5070 4949
imp 5065 5071
+ 4911 1071
+ 5073 1
= 5074 17
imp 5075 89
all 5076
imp 5077 89
= 5074 5
imp 5079 89
all 5080
imp 5081 89
imp 108 5082
imp 5078 5083
all 5084
spec 125 4952 1032
spec 5085 628 5086
spec 5072 629 5087
* 620 168
+ 5089 1
= 5090 988
imp 5091 89
all 5092
imp 5093 89
= 4931 5089
imp 5095 89
all 5096
imp 5097 89
* 846 356
= 4945 5099
imp 5100 89
all 5101
imp 5102 89
+ 5099 1
= 5104 5
imp 5105 89
all 5106
imp 5107 89
imp 5108 4949
imp 5103 5109
* 618 6
spec 5085 5111 5086
spec 5110 628 5112
= 4952 5111
= 4930 1
imp 5115 4949
spec 110 4952 1032
spec 5116 5111 5117
= 1 5089
mulS 618 5
law 5120
refl 5111
law 5122
subst 5119 5111 4952 5121 5123
mp 5114 5118 5124
mp 5098 5113 5125
= 5104 1130
imp 5127 89
all 5128
imp 5129 89
imp 1569 5130
imp 1744 5131
= 2754 1071
imp 5133 89
all 5134
imp 5135 89
* 1071 17
+ 5137 1
= 5138 1278
imp 5139 89
all 5140
imp 5141 89
imp 108 5142
imp 5136 5143
all 5144
= 2767 112
imp 5146 89
all 5147
imp 5148 89
* 1367 17
+ 5150 1
= 5151 148
imp 5152 89
all 5153
imp 5154 89
imp 108 5155
imp 5149 5156
all 5157
all 5158
spec 157 618 1032
spec 5159 618 5160
spec 5145 6 5161
spec 5132 1 5162
mp 1739 5163 1778
mp 186 5164 1032
mp 5094 5126 5165
mp 5061 5088 5166
= 629 629
spec 5055 17 1032
mp 5168 5169 4814
intro 5170
mp 5057 5167 5171
mp 4935 5052 5172
mp 4890 4929 5173
= 629 626
= 4700 1
imp 5176 4904
spec 110 629 1032
spec 5177 626 5178
= 1 4681
refl 626
law 5181
subst 5180 626 252 1032 5182
subst 5176 252 626 5183 1032
mp 5175 5179 5184
mp 4886 5174 5185
mp 4880 4881 5186
intro 5187
imp 204 89
spec 616 1 1032
spec 615 5 5190
mp 5189 5191 1032
mp 186 5188 5192
intro 5193
dne 5194
intro 5195
intro 5196
intro 5197
gen 5198
gen 5199
gen 5200
gen 5201
gen 5202
gen 5203
mp 639 4874 5204
intro 5205
imp 1044 89
spec 210 1 1032
spec 209 5 5208
imp 345 337
spec 206 5 1032
spec 5210 1 5211
mp 200 5212 1032
mp 204 5209 5213
imp 2684 121
spec 110 5 1032
spec 5215 1 5216
subst 1044 1 5 1032 1064
mp 104 5217 5218
mp 108 1032 5219
intro 5220
mp 5207 5214 5221
intro 5222
gen 5223
gen 5224
mp 617 5206 5225
intro 5226
+ 5 243
= 5228 127
spec 4057 243 1032
* 5 485
+ 17 5231
= 5232 1
= 25 42
spec 15 5 1032
spec 5234 243 5235
subst 5233 244 127 4638 5236
mp 5229 5230 5237
intro 5238
mp 4059 1032 5239
intro 5240
gen 5241
mp 247 4630 5242
intro 5243
dne 5244
intro 5245
gen 5246
gen 5247
gen 5248
gen 5249
mp 614 5227 5250
intro 5251
= 7 127
imp 5253 89
all 5254
imp 5255 89
* 6 252
s 5257
* 5258 1
* 3895 17
s 5260
= 5259 5261
imp 5262 89
all 5263
imp 5264 89
imp 5256 5265
all 5266
imp 5267 89
all 5268
imp 204 425
imp 302 5270
all 5271
* 6 569
s 5273
* 5274 1
* 2456 17
s 5276
= 5275 5277
imp 5278 89
all 5279
imp 5280 89
imp 480 5281
all 5282
imp 5283 89
all 5284
imp 5285 89
imp 5272 5286
imp 417 5287
spec 499 17 1032
spec 5288 5 5289
mp 550 5290 1032
mp 557 5291 1032
+ 3900 112
= 5 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 4493 5298
imp 5299 89
imp 756 3534
imp 740 5301
all 5302
all 5303
imp 5304 89
imp 5300 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
s 4632
* 484 252
+ 5312 17
* 5311 5313
+ 252 5314
= 5315 519
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 517 5320
imp 5321 89
* 3930 112
s 5323
* 3929 576
+ 5325 127
* 5324 5326
+ 576 5327
= 5328 578
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 575 5333
imp 5334 89
imp 585 5335
imp 568 5336
all 5337
all 5338
imp 5339 89
imp 5322 5340
imp 5341 89
s 375
* 237 127
+ 5344 5
* 5343 5345
+ 127 5346
spec 5308 5347 1032
= 25 484
imp 5349 89
all 5350
imp 5351 89
imp 121 2693
spec 175 5 1032
spec 5353 237 5354
= 128 484
imp 5356 89
all 5357
imp 5358 89
= 25 127
imp 5360 89
all 5361
imp 5362 89
= 113 252
imp 5364 89
all 5365
imp 5366 89
imp 3310 121
imp 5367 5368
= 128 17
imp 5370 89
all 5371
imp 5372 89
imp 108 692
imp 5373 5374
all 5375
spec 125 5 1032
spec 5376 112 5377
spec 5369 237 5378
mp 5363 5379 1032
+ 2354 1
= 5381 484
imp 5382 89
all 5383
imp 5384 89
= 128 2354
imp 5386 89
all 5387
imp 5388 89
* 51 252
= 3306 5390
imp 5391 89
all 5392
imp 5393 89
+ 5390 1
= 5395 5
imp 5396 89
all 5397
imp 5398 89
imp 5399 3310
imp 5394 5400
= 3318 17
imp 5402 89
all 5403
imp 5404 89
imp 108 3322
imp 5405 5406
all 5407
spec 125 112 1032
spec 5408 1873 5409
spec 5401 237 5410
= 112 1873
imp 1661 3310
spec 110 112 1032
spec 5413 1873 5414
= 1 2354
spec 56 112 1032
refl 1873
law 5418
subst 5416 1873 112 5417 5419
mp 5412 5415 5420
mp 5389 5411 5421
= 128 127
imp 5423 89
all 5424
imp 5425 89
= 289 356
imp 5427 89
all 5428
imp 5429 89
= 289 618
imp 5431 89
all 5432
imp 5433 89
= 5395 625
imp 5435 89
all 5436
imp 5437 89
imp 3310 5438
imp 5434 5439
= 289 620
imp 5441 89
all 5442
imp 5443 89
+ 1451 1
= 5445 988
imp 5446 89
all 5447
imp 5448 89
imp 108 5449
imp 5444 5450
all 5451
= 5445 148
imp 5453 89
all 5454
imp 5455 89
imp 108 5456
imp 550 5457
all 5458
all 5459
spec 157 51 1032
spec 5460 168 5461
spec 5452 112 5462
spec 5440 112 5463
spec 293 17 1032
mp 5430 5464 5465
spec 92 112 1032
mp 5426 5466 5467
mp 5385 5422 5468
mp 5359 5380 5469
mp 5352 5355 5470
mp 517 1032 5471
* 1 5345
+ 5473 127
* 5474 238
+ 5475 5
= 5347 5476
spec 5317 5474 1032
s 527
* 5479 5313
+ 252 5480
* 1 5313
+ 5482 252
* 5483 485
+ 5484 17
= 5481 5485
s 4494
* 3894 569
+ 5488 5
* 5487 5489
+ 569 5490
* 1 5489
+ 5492 569
* 5493 3895
+ 5494 5
= 5491 5495
all 5496
s 4517
* 3929 17
+ 5499 5
* 5498 5500
+ 17 5501
* 1 5500
+ 5503 17
* 5504 3930
+ 5505 5
= 5502 5506
all 5507
all 5508
spec 512 237 1032
spec 5509 127 5510
spec 5497 5 5511
spec 5486 1 5512
mp 5477 5478 5513
intro 5514
mp 5319 5472 5515
intro 5516
mp 5322 1032 5517
= 4572 5327
imp 5519 89
all 5520
imp 5521 89
* 3030 1
= 5523 5
imp 5524 89
all 5525
imp 5526 89
+ 747 5
= 5528 3067
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 3066 5533
imp 5534 89
imp 5527 5535
imp 3074 5536
+ 5488 112
* 5261 5538
= 169 3076
imp 5540 89
all 5541
imp 5542 89
+ 3081 17
= 780 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5543 5549
imp 5550 89
* 3076 1
= 5552 5
imp 5553 89
all 5554
imp 5555 89
+ 780 5
= 5557 5544
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5543 5562
imp 5563 89
imp 5556 5564
imp 5551 5565
all 5566
= 169 3662
imp 5568 89
all 5569
imp 5570 89
+ 3667 17
= 1180 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5571 5577
imp 5578 89
* 3662 1
= 5580 5
imp 5581 89
all 5582
imp 5583 89
+ 1180 5
= 5585 5572
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5571 5590
imp 5591 89
imp 5584 5592
imp 5579 5593
all 5594
all 5595
= 1347 519
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 517 5601
imp 5602 89
+ 1347 5
= 5604 519
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 517 5609
imp 5610 89
imp 531 5611
imp 5603 5612
all 5613
all 5614
all 5615
spec 545 569 1032
spec 5616 252 5617
spec 5596 5 5618
spec 5567 1 5619
spec 5537 5539 5620
mp 585 5621 1032
= 4572 5324
imp 5623 89
all 5624
imp 5625 89
* 846 576
s 5627
* 5628 127
s 5629
= 5523 5630
imp 5631 89
all 5632
imp 5633 89
* 5630 5
= 5523 5635
imp 5636 89
all 5637
imp 5638 89
imp 5634 5639
= 5552 17
imp 5641 89
all 5642
imp 5643 89
= 5552 69
imp 5645 89
all 5646
imp 5647 89
imp 5644 5648
all 5649
spec 322 5258 1032
spec 5650 5261 5651
spec 5640 5538 5652
= 7 569
imp 5654 89
all 5655
imp 5656 89
* 6 576
s 5658
* 5659 1
= 5660 5630
imp 5661 89
all 5662
imp 5663 89
imp 5657 5664
spec 5665 5 1032
mp 568 5666 1032
mp 5626 5653 5667
mp 5522 5622 5668
intro 5669
intro 5670
gen 5671
gen 5672
mp 5339 5518 5673
intro 5674
mp 5342 5348 5675
intro 5676
mp 5310 1032 5677
intro 5678
gen 5679
mp 5269 5292 5680
intro 5681
dne 5682
intro 5683
intro 5684
intro 5685
gen 5686
gen 5687
gen 5688
gen 5689
mp 609 5252 5690
intro 5691
mp 517 1032 1032
intro 5693
intro 5694
mp 525 1032 5695
intro 5696
dne 5697
mp 517 1032 5698
mp 523 1032 1032
intro 5700
intro 5701
mp 525 1032 5702
intro 5703
dne 5704
+ 569 17
= 5706 5293
imp 5707 89
all 5708
imp 5709 89
= 4494 17
imp 5711 89
all 5712
+ 576 112
+ 3935 127
= 5714 5715
imp 5716 89
all 5717
imp 5718 89
* 8 3895
+ 5720 112
= 5706 5721
spec 5717 8 1032
* 18 3930
+ 5724 127
= 3588 5725
* 5 3895
+ 5727 112
= 1 576
refl 569
law 5730
subst 5729 569 5728 1032 5731
* 17 3930
+ 5733 127
+ 5734 1
= 5735 5725
= 1 112
* 3930 5
= 1 5738
refl 4494
law 5740
subst 5739 4494 17 1032 5741
refl 17
law 5743
subst 5737 17 4494 5742 5744
+ 5734 5738
= 5746 1
* 127 252
* 1 5748
* 5 5748
+ 253 112
+ 5750 5751
+ 5 5752
+ 1211 5753
+ 5749 5754
+ 1 5755
= 1 5725
= 5725 1
+ 5750 253
+ 5 5759
+ 1211 5760
+ 5749 5761
+ 1 5762
+ 5763 112
* 252 569
* 5 5765
* 17 5765
* 17 569
+ 5767 5768
+ 17 5769
+ 894 5770
+ 5766 5771
+ 5 5772
+ 5773 127
= 5774 1
+ 5762 112
+ 1 5776
+ 5772 127
+ 5 5778
= 5779 8
= 5778 1
+ 5761 112
+ 5749 5782
+ 5771 127
+ 5766 5784
+ 5766 1
= 5785 5786
= 5784 1
+ 5760 112
+ 1211 5789
+ 5770 127
+ 894 5791
+ 894 1
= 5792 5793
= 5791 1
+ 5759 112
+ 5 5796
+ 5769 127
+ 17 5798
= 5799 25
+ 5769 1
+ 5768 1
+ 5767 5802
= 5801 5803
* 569 576
* 112 5805
+ 5806 5
+ 5807 1
+ 5806 8
= 5808 5809
all 5810
spec 23 5750 1032
spec 5811 253 5812
spec 5804 112 5813
refl 5797
law 5815
subst 5800 5796 5752 5814 5816
+ 5770 1
+ 17 5801
= 5818 5819
+ 112 8
= 159 5821
all 5822
spec 23 5 1032
spec 5823 5759 5824
spec 5820 112 5825
subst 5795 5797 5753 5817 5826
refl 5790
law 5828
subst 5794 5789 5753 5827 5829
+ 5771 1
+ 894 5818
= 5831 5832
* 17 576
+ 5834 5
+ 5835 1
+ 5834 8
= 5836 5837
all 5838
spec 23 1211 1032
spec 5839 5760 5840
spec 5833 112 5841
subst 5788 5790 5754 5830 5842
refl 5783
law 5844
subst 5787 5782 5754 5843 5845
+ 5772 1
+ 5766 5831
= 5847 5848
* 17 5805
+ 5850 5
+ 5851 1
+ 5850 8
= 5852 5853
all 5854
spec 23 5749 1032
spec 5855 5761 5856
spec 5849 112 5857
subst 5781 5783 5755 5846 5858
refl 5777
law 5860
subst 5780 5776 5755 5859 5861
+ 5773 1
+ 5 5847
= 5863 5864
spec 23 1 1032
spec 22 5762 5866
spec 5865 112 5867
subst 5775 5777 5756 5862 5868
= 5725 4669
= 5724 1
+ 5748 252
+ 51 5872
* 13 5873
+ 5 17
+ 5765 569
+ 51 5876
* 5875 5877
= 5878 1
+ 5749 1211
+ 1 5880
+ 5881 5760
+ 5766 894
+ 5 5883
+ 5884 5770
= 5885 1
+ 5880 5760
+ 1 5887
+ 5883 5770
+ 5 5889
= 5890 8
+ 5883 1
+ 5766 5793
= 5892 5893
spec 5855 1211 5856
spec 5894 5760 5895
refl 5888
law 5897
subst 5891 5887 5762 5896 5898
+ 5884 1
+ 5 5892
= 5900 5901
spec 22 5880 5866
spec 5902 5760 5903
subst 5886 5888 5763 5899 5904
* 1 5873
* 5 5873
+ 5906 5907
* 5 5877
* 17 5877
+ 5909 5910
= 5911 1
+ 5881 5907
+ 5884 5910
= 5914 5900
= 5910 1
* 5 51
* 5 5872
+ 5917 5918
* 17 51
* 17 5876
+ 5920 5921
= 5922 1
+ 5 5918
+ 17 5921
= 5925 25
+ 5765 1
* 17 5927
+ 5767 70
= 5928 5929
* 112 8
+ 148 311
= 5931 5932
all 5933
spec 74 5 1032
spec 5934 5748 5935
spec 5930 252 5936
refl 5924
law 5938
subst 5926 5918 5759 5937 5939
+ 1 5921
= 5922 5941
spec 53 5 1032
refl 5919
law 5944
subst 5942 5917 5 5943 5945
subst 5923 5924 5760 5940 5946
* 17 289
+ 5920 70
= 5948 5949
spec 5934 51 5935
spec 5950 5872 5951
subst 5916 5919 5760 5947 5952
refl 5913
law 5954
subst 5915 5907 5760 5953 5955
+ 1 5910
= 5911 5957
= 5909 1
* 1 5872
+ 52 5960
* 5 5876
+ 5917 5962
= 5963 1
+ 1 5960
+ 5 5962
= 5966 8
* 5 5927
+ 5766 59
= 5968 5969
spec 74 1 1032
spec 73 5748 5971
spec 5970 252 5972
refl 5965
law 5974
subst 5967 5960 5880 5973 5975
+ 1 5962
= 5963 5977
spec 53 1 1032
refl 5961
law 5980
subst 5978 52 1 5979 5981
subst 5964 5965 5881 5976 5982
* 5 289
+ 5917 59
= 5984 5985
spec 73 51 5971
spec 5986 5872 5987
subst 5959 5961 5881 5983 5988
refl 5908
law 5990
subst 5958 5906 5881 5989 5991
subst 5912 5913 5882 5956 5992
* 5875 1
+ 59 70
= 5994 5995
spec 80 1 1032
spec 79 5 5997
spec 5996 5873 5998
subst 5879 5908 5882 5993 5999
subst 5879 5882 5763 5905 6000
* 13 3895
* 5875 3930
= 6003 5994
= 3930 1
+ 5872 51
+ 5876 51
= 6007 1
+ 51 252
+ 5748 6009
+ 5765 289
+ 51 5927
= 6011 6012
+ 5805 8
+ 5805 1
+ 5 6015
= 6014 6016
all 6017
spec 34 5748 1032
spec 6018 51 6019
spec 6013 252 6020
+ 252 51
+ 5748 6022
+ 569 51
+ 5765 6024
= 6025 5927
+ 1 569
= 3318 6027
spec 15 252 1032
spec 6028 51 6029
refl 6023
law 6031
subst 6026 6022 6009 6030 6032
+ 5876 1
+ 5765 3318
= 6034 6035
+ 5805 5
+ 6037 1
= 6038 6014
all 6039
spec 23 5748 1032
spec 6040 252 6041
spec 6036 51 6042
subst 6008 6023 6010 6033 6043
subst 6008 6010 5873 6021 6044
s 5872
= 1 6007
+ 5872 0
s 6048
+ 5876 0
s 6050
= 6051 193
add0 5872
law 6053
refl 6049
law 6055
subst 6052 6048 5872 6054 6056
addS 5872 0
law 6058
subst 6008 6049 6046 6057 6059
refl 6006
law 6061
subst 6047 6006 6046 6060 6062
= 3930 193
= 3929 1
+ 51 127
* 6066 252
* 6009 569
= 6068 1
+ 252 5748
spec 6028 5748 6029
+ 5390 5748
* 51 569
+ 6073 5765
+ 1 5765
= 6074 6075
spec 56 252 1032
refl 6072
law 6078
subst 6076 5390 252 6077 6079
* 6009 1
* 252 1
+ 55 6082
= 6081 6083
+ 51 5
* 6085 1
+ 55 59
= 6086 6087
all 6088
spec 80 51 1032
spec 6089 127 6090
spec 6084 252 6091
subst 6069 6072 6070 6080 6092
subst 6069 6070 5872 6071 6093
= 3929 1395
= 620 1
+ 127 51
= 3306 4673
spec 15 127 1032
spec 6098 51 6099
= 1 6022
= 6022 1
+ 127 0
s 6103
+ 252 0
s 6105
= 6106 193
add0 127
law 6108
refl 6104
law 6110
subst 6107 6103 127 6109 6111
addS 127 0
law 6113
subst 6102 6104 618 6112 6114
refl 6097
law 6116
subst 6101 6097 618 6115 6117
subst 6096 6097 6066 6100 6118
refl 3894
law 6120
subst 6095 618 6066 6119 6121
subst 6065 6067 5872 6094 6122
refl 3895
law 6124
subst 6064 3894 5872 6123 6125
subst 6005 6046 6006 6063 6126
subst 6005 6006 5873 6045 6127
refl 6002
law 6129
subst 6004 3895 5873 6128 6130
= 5724 3935
spec 5234 1 5235
refl 5720
law 6134
subst 6132 8 13 6133 6135
subst 5871 6002 5874 6131 6136
subst 5871 5874 5763 6001 6137
refl 5721
law 6139
subst 5870 5720 5763 6138 6140
subst 5758 5764 5756 5869 6141
subst 5757 5721 5756 6142 6140
+ 5753 5881
+ 5768 127
+ 5767 6145
+ 17 6146
+ 6147 5884
= 6148 1
+ 1211 5752
+ 5749 6150
+ 1 6151
+ 5 6152
+ 894 6146
+ 5766 6154
+ 5 6155
+ 17 6156
= 6157 1
+ 5 6151
+ 1 6159
+ 17 6155
+ 5 6161
= 6162 8
= 6161 1
+ 5 6150
+ 5749 6165
+ 17 6154
+ 5766 6167
= 6168 5786
+ 17 5793
+ 894 25
= 6170 6171
+ 5 113
= 5821 6173
all 6174
spec 34 5 1032
spec 6175 1211 6176
spec 6172 5752 6177
refl 6166
law 6179
subst 6169 6165 5754 6178 6180
+ 17 5786
+ 5766 25
= 6182 6183
spec 6175 5749 6176
spec 6184 6150 6185
subst 6164 6166 5755 6181 6186
refl 6160
law 6188
subst 6163 6159 5755 6187 6189
spec 6175 1 6176
spec 32 6151 6191
subst 6158 6160 5756 6190 6192
+ 5752 5881
+ 5 6194
+ 6146 5884
+ 17 6196
= 6197 25
= 6196 1
+ 1211 5751
+ 5749 6200
+ 1 6201
+ 5750 6202
+ 894 6145
+ 5766 6204
+ 5 6205
+ 5767 6206
= 6207 1
+ 5750 6201
+ 1 6209
+ 5767 6205
+ 5 6211
= 6212 8
= 6211 1
+ 5750 6200
+ 5749 6215
+ 5767 6204
+ 5766 6217
= 6218 5786
+ 5767 5793
+ 5767 1
+ 894 6221
= 6220 6222
+ 5806 1
+ 5 6224
= 5809 6225
all 6226
spec 34 5750 1032
spec 6227 1211 6228
spec 6223 5751 6229
refl 6216
law 6231
subst 6219 6215 6150 6230 6232
+ 5767 5786
+ 5766 6221
= 6234 6235
spec 6227 5749 6228
spec 6236 6200 6237
subst 6214 6216 6151 6233 6238
refl 6210
law 6240
subst 6213 6209 6151 6239 6241
+ 5767 8
+ 5 6221
= 6243 6244
spec 6227 1 6228
spec 6245 6201 6246
subst 6208 6210 6152 6242 6247
+ 5751 5881
+ 5750 6249
+ 6145 5884
+ 5767 6251
= 6252 6221
= 6251 1
+ 1211 112
+ 5749 6255
+ 1 6256
+ 253 6257
+ 894 127
+ 5766 6259
+ 5 6260
+ 5768 6261
= 6262 1
+ 253 6256
+ 1 6264
+ 5768 6260
+ 5 6266
= 6267 8
= 6266 1
+ 253 6255
+ 5749 6270
+ 5768 6259
+ 5766 6272
= 6273 5786
+ 5768 5793
+ 894 5802
= 6275 6276
+ 2038 8
+ 2038 1
+ 5 6279
= 6278 6280
all 6281
spec 34 253 1032
spec 6282 1211 6283
spec 6277 112 6284
refl 6271
law 6286
subst 6274 6270 6200 6285 6287
+ 5768 5786
+ 5766 5802
= 6289 6290
spec 6282 5749 6283
spec 6291 6255 6292
subst 6269 6271 6201 6288 6293
refl 6265
law 6295
subst 6268 6264 6201 6294 6296
+ 5768 8
+ 5 5802
= 6298 6299
spec 6282 1 6283
spec 6300 6256 6301
subst 6263 6265 6202 6297 6302
+ 112 5881
+ 253 6304
+ 127 5884
+ 5768 6306
= 6307 5802
= 6306 1
+ 112 5880
+ 1 6310
+ 127 5883
+ 5 6312
= 6313 8
= 6312 1
+ 112 1211
+ 5749 6316
+ 127 894
+ 5766 6318
= 6319 5786
= 128 4669
spec 15 112 1032
spec 6321 1211 6322
refl 6317
law 6324
subst 6320 6316 6255 6323 6325
+ 127 5786
+ 5766 128
= 6327 6328
+ 252 8
+ 5 3306
= 6330 6331
all 6332
spec 34 112 1032
spec 6333 5749 6334
spec 6329 1211 6335
subst 6315 6317 6256 6326 6336
refl 6311
law 6338
subst 6314 6310 6256 6337 6339
+ 127 8
+ 5 128
= 6341 6342
spec 6333 1 6334
spec 6343 5880 6344
subst 6309 6311 6257 6340 6345
refl 6305
law 6347
subst 6308 6304 6257 6346 6348
+ 6145 1
+ 5768 128
= 6350 6351
+ 2038 5
+ 6353 1
= 6354 6278
all 6355
spec 23 253 1032
spec 6356 112 6357
spec 6352 5881 6358
subst 6254 6305 6258 6349 6359
subst 6254 6258 6202 6303 6360
refl 6250
law 6362
subst 6253 6249 6202 6361 6363
+ 6146 1
+ 5767 6350
= 6365 6366
spec 5811 5751 5812
spec 6367 5881 6368
subst 6199 6250 6203 6364 6369
subst 6199 6203 6152 6248 6370
refl 6195
law 6372
subst 6198 6194 6152 6371 6373
+ 6147 1
+ 17 6365
= 6375 6376
spec 5823 5752 5824
spec 6377 5881 6378
subst 6149 6195 6153 6374 6379
subst 6149 6153 5756 6193 6380
+ 5753 4494
+ 6147 5738
= 6383 6375
= 5738 1
* 5873 1
* 5877 5
= 6387 1
* 5872 1
+ 55 6389
* 5876 5
+ 218 6391
= 6392 1
+ 1 6389
+ 5 6391
= 6395 8
= 6391 1
* 5748 1
+ 6398 6082
* 5765 5
* 569 5
+ 6400 6401
= 6402 1
+ 5749 6082
+ 5766 6401
= 6405 5786
* 569 1
= 6407 1395
spec 66 252 1032
spec 6408 1 6409
refl 6404
law 6411
subst 6406 6082 1211 6410 6412
+ 1 6401
= 6402 6414
= 6400 1
* 127 1211
* 252 894
= 6418 1
* 1157 252
* 253 1
* 5 6082
= 6421 6422
spec 86 1 1032
spec 85 127 6424
spec 6423 252 6425
* 127 1
* 6427 252
* 252 5
* 6429 569
= 6430 1395
= 6082 1211
spec 66 127 1032
spec 6432 1 6433
refl 6428
law 6435
subst 6431 6427 1157 6434 6436
= 1 6430
* 6429 1
* 252 59
= 6439 6440
* 6401 1
* 569 59
= 6442 6443
all 6444
spec 86 127 1032
spec 6445 1 6446
spec 6441 252 6447
subst 6438 6428 6417 6448 6436
subst 6419 6428 6420 6437 6449
subst 6419 6420 5749 6426 6450
* 127 6082
* 252 6401
= 6453 6082
refl 6452
law 6455
subst 6454 6082 1211 6410 6456
* 5765 1
* 252 6407
= 6458 6459
spec 6445 252 6446
spec 6460 1 6461
subst 6416 6452 6417 6457 6462
subst 6416 6417 5749 6451 6463
refl 6399
law 6465
subst 6415 6398 5749 6464 6466
subst 6403 6404 5880 6413 6467
* 5876 1
+ 6458 6407
= 6469 6470
* 6037 1
* 5805 1
+ 6473 59
= 6472 6474
all 6475
spec 80 5748 1032
spec 6476 252 6477
spec 6471 1 6478
subst 6397 6399 5880 6468 6479
refl 6394
law 6481
subst 6396 6389 5880 6480 6482
+ 1 6391
= 6392 6484
spec 56 1 1032
refl 6390
law 6487
subst 6485 55 1 6486 6488
subst 6393 6394 5881 6483 6489
* 5877 1
+ 55 6469
= 6491 6492
spec 6089 5872 6090
spec 6493 1 6494
subst 6388 6390 5881 6490 6495
= 5738 64
subst 6497 3895 5873 6128 5741
subst 6385 6386 5881 6496 6498
refl 6382
law 6500
subst 6384 4494 5881 6499 6501
+ 1 5738
= 5746 6503
= 5734 1
= 5734 4669
= 5733 1
= 5733 70
refl 5727
law 6509
subst 6508 3895 5873 6128 6510
subst 6507 5907 5760 5953 6511
refl 5728
law 6513
subst 6506 5727 5760 6512 6514
subst 6505 5789 5753 5827 6515
+ 5728 4494
refl 6517
law 6518
subst 6504 5728 5753 6516 6519
subst 5747 6382 6144 6502 6520
subst 5747 6144 5756 6381 6521
subst 5747 5756 5721 6143 6522
subst 5736 4494 17 5745 6523
subst 5726 5728 569 5732 6524
mp 5722 5723 6525
intro 6526
mp 5719 1032 6527
intro 6528
gen 6529
mp 5713 1032 6530
intro 6531
dne 6532
mp 5710 1032 6533
intro 6534
gen 6535
mp 522 5705 6536
intro 6537
dne 6538
mp 536 5699 6539
intro 6540
intro 6541
intro 6542
gen 6543
gen 6544
gen 6545
gen 6546
gen 6547
mp 546 5692 6548
intro 6549
* 127 112
+ 6551 17
* 723 6552
+ 112 6553
= 6554 1
* 5 112
* 1 6556
* 17 112
* 1 6558
* 112 112
* 17 6560
* 1 6561
+ 17 6558
+ 5 6563
+ 6562 6564
+ 6559 6565
+ 6557 6566
+ 64 6567
* 5 6552
+ 6569 112
* 6570 618
+ 6571 17
= 1 6572
= 6572 1
+ 6562 6563
+ 6559 6575
+ 6557 6576
+ 64 6577
+ 6578 5
* 5 17
* 5 2202
* 112 127
* 5 6582
* 127 127
* 112 6584
* 5 6585
+ 112 6582
+ 6586 6587
+ 6583 6588
+ 6581 6589
+ 6580 6590
+ 6591 17
= 6592 1
+ 6577 5
+ 64 6594
+ 6590 17
+ 6580 6596
+ 6580 1
= 6597 6598
= 6596 1
+ 6576 5
+ 6557 6601
+ 6589 17
+ 6581 6603
+ 6581 1
= 6604 6605
= 6603 1
+ 6575 5
+ 6559 6608
+ 6588 17
+ 6583 6610
+ 6583 1
= 6611 6612
= 6610 1
+ 6563 5
+ 6562 6615
+ 6587 17
+ 6586 6617
+ 6586 1
= 6618 6619
= 6617 1
+ 5 6558
+ 17 6622
+ 112 25
+ 17 113
= 6624 6625
all 6343
spec 34 17 1032
spec 6627 5 6628
spec 6626 6558 6629
+ 6558 5
+ 17 6631
+ 6582 17
+ 112 6633
= 6634 113
+ 6582 1
+ 1 6582
= 6636 6637
spec 15 6558 1032
spec 6638 5 6639
refl 6632
law 6641
subst 6635 6631 6622 6640 6642
+ 6587 1
+ 112 6636
= 6644 6645
+ 3390 1
= 6647 6341
all 6648
spec 23 17 1032
spec 6649 6558 6650
spec 6646 5 6651
subst 6621 6632 6623 6643 6652
subst 6621 6623 6564 6630 6653
refl 6616
law 6655
subst 6620 6615 6564 6654 6656
+ 6588 1
+ 6586 6644
= 6658 6659
* 252 252
* 127 6661
* 17 6662
+ 6663 5
+ 6664 1
+ 6663 8
= 6665 6666
all 6667
spec 23 6562 1032
spec 6668 6563 6669
spec 6660 5 6670
subst 6614 6616 6565 6657 6671
refl 6609
law 6673
subst 6613 6608 6565 6672 6674
+ 6589 1
+ 6583 6658
= 6676 6677
* 17 5748
+ 6679 5
+ 6680 1
+ 6679 8
= 6681 6682
all 6683
spec 23 6559 1032
spec 6684 6575 6685
spec 6678 5 6686
subst 6607 6609 6566 6675 6687
refl 6602
law 6689
subst 6606 6601 6566 6688 6690
+ 6590 1
+ 6581 6676
= 6692 6693
* 17 854
+ 6695 5
+ 6696 1
+ 6695 8
= 6697 6698
all 6699
spec 23 6557 1032
spec 6700 6576 6701
spec 6694 5 6702
subst 6600 6602 6567 6691 6703
refl 6595
law 6705
subst 6599 6594 6567 6704 6706
+ 6591 1
+ 6580 6692
= 6708 6709
+ 6631 1
+ 6558 8
= 6711 6712
all 6713
spec 23 64 1032
spec 6714 6577 6715
spec 6710 5 6716
subst 6593 6595 6568 6707 6717
= 6572 42
= 6571 1
+ 6559 17
+ 64 6721
+ 51 112
* 6722 6723
+ 6583 112
+ 6580 6725
* 6726 6066
= 6727 1
+ 64 6557
+ 6729 6576
+ 6580 6581
+ 6731 1
+ 6580 6605
= 6732 6733
spec 6714 6557 6715
spec 6734 6576 6735
* 64 6723
* 6721 6723
+ 6737 6738
* 6580 6066
* 6725 6066
+ 6740 6741
= 6742 1
+ 6729 6738
+ 6731 6741
= 6745 6732
= 6741 1
+ 6559 6562
+ 6748 6563
+ 6583 6586
+ 6750 1
+ 6583 6619
= 6751 6752
spec 6684 6562 6685
spec 6753 6563 6754
* 6559 6723
* 17 6723
+ 6756 6757
* 6583 6066
* 112 6066
+ 6759 6760
= 6761 1
+ 6748 6757
+ 6750 6760
= 6764 6751
= 6760 1
+ 5920 6558
* 112 51
+ 6768 6582
= 6769 6637
spec 53 17 1032
refl 6767
law 6772
subst 6770 5920 17 6771 6773
* 112 289
+ 6768 311
= 6775 6776
* 127 8
* 127 5
+ 6779 6427
= 6778 6780
all 6781
spec 74 17 1032
spec 6782 51 6783
spec 6777 112 6784
subst 6766 6767 6563 6774 6785
refl 6763
law 6787
subst 6765 6757 6563 6786 6788
+ 1 6760
= 6761 6790
= 6759 1
* 6559 51
* 6559 112
+ 6793 6794
* 6583 51
* 6583 127
+ 6796 6797
= 6798 1
+ 6559 6794
+ 6583 6797
= 6801 6612
= 6797 1
* 6558 112
* 1 6804
* 6582 127
* 5 6806
= 6807 59
* 6582 1
* 112 6427
= 6809 6810
* 6779 1
* 127 59
= 6812 6813
all 6814
spec 86 17 1032
spec 6815 112 6816
spec 6811 112 6817
refl 6805
law 6819
subst 6808 6804 6561 6818 6820
* 6583 1
* 5 6809
= 6822 6823
spec 85 6558 6424
spec 6824 112 6825
subst 6803 6805 6562 6821 6826
refl 6800
law 6828
subst 6802 6794 6562 6827 6829
+ 1 6797
= 6798 6831
spec 53 6559 1032
refl 6795
law 6834
subst 6832 6793 6559 6833 6835
subst 6799 6800 6748 6830 6836
* 6583 289
+ 6796 6822
= 6838 6839
* 6679 8
* 6679 5
* 6679 1
+ 6842 6843
= 6841 6844
all 6845
spec 74 6559 1032
spec 6846 51 6847
spec 6840 112 6848
subst 6792 6795 6748 6837 6849
refl 6758
law 6851
subst 6791 6756 6748 6850 6852
subst 6762 6763 6749 6789 6853
* 6725 1
+ 6822 311
= 6855 6856
* 6680 1
+ 6843 59
= 6858 6859
all 6860
spec 80 6559 1032
spec 6861 17 6862
spec 6857 6723 6863
subst 6747 6758 6749 6854 6864
subst 6747 6749 6576 6755 6865
refl 6744
law 6867
subst 6746 6738 6576 6866 6868
+ 1 6741
= 6742 6870
= 6740 1
* 64 51
* 64 112
+ 6873 6874
* 6580 51
* 6580 127
+ 6876 6877
= 6878 1
+ 64 6874
+ 6580 6877
= 6881 6598
* 6580 1
* 5 70
= 6883 6884
spec 85 5 6424
spec 6885 112 6886
refl 6880
law 6888
subst 6882 6874 6557 6887 6889
+ 1 6877
= 6878 6891
spec 53 64 1032
refl 6875
law 6894
subst 6892 6873 64 6893 6895
subst 6879 6880 6729 6890 6896
* 6580 289
+ 6876 6883
= 6898 6899
* 6558 8
* 6558 5
* 6558 1
+ 6902 6903
= 6901 6904
all 6905
spec 74 64 1032
spec 6906 51 6907
spec 6900 112 6908
subst 6872 6875 6729 6897 6909
refl 6739
law 6911
subst 6871 6737 6729 6910 6912
subst 6743 6744 6730 6869 6913
* 6726 1
+ 6883 6855
= 6915 6916
* 6631 1
+ 6903 59
= 6918 6919
all 6920
spec 80 64 1032
spec 6921 6721 6922
spec 6917 6723 6923
subst 6728 6739 6730 6914 6924
subst 6728 6730 6578 6736 6925
* 6722 356
* 6726 618
= 6928 6915
= 618 1
+ 112 51
spec 6321 51 6322
= 1 6097
= 6097 1
+ 112 0
s 6935
= 6104 193
add0 112
law 6938
refl 6936
law 6940
subst 6937 6935 112 6939 6941
addS 112 0
law 6943
subst 6934 6936 356 6942 6944
refl 6931
law 6946
subst 6933 6931 356 6945 6947
subst 6930 6931 6723 6932 6948
refl 6927
law 6950
subst 6929 356 6723 6949 6951
* 1 618
= 6571 6953
= 6570 1
+ 64 6559
+ 6956 17
+ 6580 6583
+ 6958 1
+ 6580 6612
= 6959 6960
spec 6714 6559 6715
spec 6961 17 6962
= 6570 3588
= 6569 1
* 1 6622
* 5 25
+ 6580 59
= 6967 6968
spec 73 5 5971
spec 6969 6558 6970
= 6569 59
= 6552 1
= 6552 42
= 6427 1157
spec 66 112 1032
spec 6975 17 6976
refl 502
law 6978
subst 6974 406 6558 6977 6979
subst 6973 6631 6622 6640 6980
refl 505
law 6982
subst 6972 502 6622 6981 6983
subst 6965 6966 6956 6971 6984
refl 506
law 6986
subst 6964 505 6956 6985 6987
subst 6955 6957 6722 6963 6988
refl 507
law 6990
subst 6954 506 6722 6989 6991
subst 6720 6927 6724 6952 6992
subst 6720 6724 6578 6926 6993
refl 508
law 6995
subst 6719 507 6578 6994 6996
subst 6574 6579 6568 6718 6997
subst 6573 508 6568 6998 6996
+ 6562 6622
+ 6559 7000
+ 6557 7001
+ 64 7002
+ 17 7003
+ 17 6582
+ 6586 7005
+ 6583 7006
+ 6581 7007
+ 6580 7008
+ 112 7009
= 7010 1
+ 17 7002
+ 64 7012
+ 112 7008
+ 6580 7014
= 7015 6598
= 7014 1
+ 17 7001
+ 6557 7018
+ 112 7007
+ 6581 7020
= 7021 6605
= 7020 1
+ 17 7000
+ 6559 7024
+ 112 7006
+ 6583 7026
= 7027 6612
= 7026 1
+ 6562 6623
+ 112 7005
+ 6586 7031
= 7032 6619
refl 7030
law 7034
subst 7033 6623 6564 6630 7035
+ 112 6619
+ 6586 113
= 7037 7038
spec 6627 6562 6628
spec 7039 6622 7040
subst 7029 7030 6565 7036 7041
refl 7025
law 7043
subst 7028 7024 6565 7042 7044
+ 112 6612
+ 6583 113
= 7046 7047
spec 6627 6559 6628
spec 7048 7000 7049
subst 7023 7025 6566 7045 7050
refl 7019
law 7052
subst 7022 7018 6566 7051 7053
+ 112 6605
+ 6581 113
= 7055 7056
spec 6627 6557 6628
spec 7057 7001 7058
subst 7017 7019 6567 7054 7059
refl 7013
law 7061
subst 7016 7012 6567 7060 7062
+ 112 6598
+ 6580 113
= 7064 7065
spec 6627 64 6628
spec 7066 7002 7067
subst 7011 7013 6568 7063 7068
= 6554 113
= 6553 1
+ 1 1015
+ 51 7072
* 7073 6622
* 5 127
+ 5 7075
+ 51 7076
* 7077 7005
= 7078 1
+ 6557 6748
+ 64 7080
+ 6622 7081
+ 6581 6750
+ 6580 7083
+ 7005 7084
= 7085 1
+ 6562 6558
+ 6559 7087
+ 6557 7088
+ 64 7089
+ 5 7090
+ 6586 6582
+ 6583 7092
+ 6581 7093
+ 6580 7094
+ 17 7095
= 7096 1
+ 5 7089
+ 64 7098
+ 17 7094
+ 6580 7100
= 7101 6598
= 7100 1
+ 5 7088
+ 6557 7104
+ 17 7093
+ 6581 7106
= 7107 6605
= 7106 1
+ 5 7087
+ 6559 7110
+ 17 7092
+ 6583 7112
= 7113 6612
+ 17 6619
+ 6586 25
= 7115 7116
spec 6175 6562 6176
spec 7117 6558 7118
refl 7111
law 7120
subst 7114 7110 7000 7119 7121
+ 17 6612
+ 6583 25
= 7123 7124
spec 6175 6559 6176
spec 7125 7087 7126
subst 7109 7111 7001 7122 7127
refl 7105
law 7129
subst 7108 7104 7001 7128 7130
+ 17 6605
+ 6581 25
= 7132 7133
spec 6175 6557 6176
spec 7134 7088 7135
subst 7103 7105 7002 7131 7136
refl 7099
law 7138
subst 7102 7098 7002 7137 7139
+ 17 6598
+ 6580 25
= 7141 7142
spec 6175 64 6176
spec 7143 7089 7144
subst 7097 7099 7003 7140 7145
+ 6558 7081
+ 5 7147
+ 6582 7084
+ 17 7149
= 7150 25
= 7149 1
+ 6558 7080
+ 64 7153
+ 6582 7083
+ 6580 7155
= 7156 6598
= 7155 1
+ 6558 6748
+ 6557 7159
+ 6582 6750
+ 6581 7161
= 7162 6605
= 7161 1
+ 6558 6562
+ 6559 7165
+ 6582 6586
+ 6583 7167
= 7168 6612
spec 6638 6562 6639
refl 7166
law 7171
subst 7169 7165 7087 7170 7172
+ 6582 6612
+ 6583 6636
= 7174 7175
+ 5748 8
+ 5748 1
+ 5 7178
= 7177 7179
all 7180
spec 34 6558 1032
spec 7181 6559 7182
spec 7176 6562 7183
subst 7164 7166 7088 7173 7184
refl 7160
law 7186
subst 7163 7159 7088 7185 7187
+ 6582 6605
+ 6581 6636
= 7189 7190
spec 7181 6557 7182
spec 7191 6748 7192
subst 7158 7160 7089 7188 7193
refl 7154
law 7195
subst 7157 7153 7089 7194 7196
+ 6582 6598
+ 6580 6636
= 7198 7199
spec 7181 64 7182
spec 7200 7080 7201
subst 7152 7154 7090 7197 7202
refl 7148
law 7204
subst 7151 7147 7090 7203 7205
+ 7005 1
+ 17 6636
= 7207 7208
spec 5823 6558 5824
spec 7209 7081 7210
subst 7086 7148 7091 7206 7211
subst 7086 7091 7003 7146 7212
* 51 6622
* 7072 6622
+ 7214 7215
* 51 7005
* 7076 7005
+ 7217 7218
= 7219 1
+ 6622 7215
+ 7005 7218
= 7222 7207
= 7218 1
+ 6557 6562
+ 6956 7225
+ 6581 6586
+ 6958 7227
= 7228 1
+ 6559 7225
+ 64 7230
+ 6583 7227
+ 6580 7232
= 7233 6598
+ 6583 6605
+ 6581 6612
= 7235 7236
+ 6679 1
+ 5 7238
= 6682 7239
all 7240
spec 34 6559 1032
spec 7241 6557 7242
spec 7237 6562 7243
refl 7231
law 7245
subst 7234 7230 7080 7244 7246
spec 6961 7225 6962
subst 7229 7231 7081 7247 7248
* 1015 6622
+ 6966 7250
* 5 7005
* 7075 7005
+ 7252 7253
= 7254 1
+ 6956 7250
+ 6958 7253
= 7257 6959
= 7253 1
* 1015 5
* 1015 6558
+ 7260 7261
* 7075 17
* 7075 6582
+ 7263 7264
= 7265 1
+ 6557 7261
+ 6581 7264
= 7268 6605
= 7264 1
* 112 6558
* 1 7271
* 127 6582
* 5 7273
= 7274 59
= 7273 1
* 406 112
* 6551 127
= 7278 1157
refl 7277
law 7280
subst 7279 406 6558 6977 7281
= 1 7278
* 6551 1
* 127 311
= 7284 7285
all 6441
spec 86 112 1032
spec 7287 17 7288
spec 7286 112 7289
subst 7283 7277 7271 7290 7281
subst 7276 7277 6804 7282 7291
subst 7276 6804 6561 6818 7292
refl 7272
law 7294
subst 7275 7271 6561 7293 7295
* 7075 1
* 5 6427
= 7297 7298
spec 85 112 6424
spec 7299 6558 7300
subst 7270 7272 6562 7296 7301
refl 7267
law 7303
subst 7269 7261 6562 7302 7304
+ 1 7264
= 7265 7306
= 7263 1
* 1 148
* 5 146
= 7310 59
spec 6975 5 6976
refl 7309
law 7313
subst 7311 148 6556 7312 7314
spec 7299 5 7300
subst 7308 7309 6557 7315 7316
refl 7262
law 7318
subst 7307 7260 6557 7317 7319
subst 7266 7267 7225 7305 7320
* 7075 25
+ 7263 7297
= 7322 7323
* 17 252
* 7325 8
* 7325 5
* 7325 1
+ 7327 7328
= 7326 7329
all 7330
spec 74 1015 1032
spec 7331 5 7332
spec 7324 6558 7333
subst 7259 7262 7225 7321 7334
refl 7256
law 7336
subst 7258 7250 7225 7335 7337
+ 1 7253
= 7254 7339
refl 7251
law 7341
subst 7340 6966 6956 6971 7342
subst 7255 7256 7226 7338 7343
* 7076 1
+ 59 7297
= 7345 7346
spec 79 1015 5997
spec 7347 6622 7348
subst 7224 7251 7226 7344 7349
subst 7224 7226 7081 7249 7350
refl 7221
law 7352
subst 7223 7215 7081 7351 7353
+ 1 7218
= 7219 7355
= 7217 1
* 51 6558
+ 218 7358
* 51 6582
+ 1451 7360
= 7361 1
+ 5 7358
+ 17 7360
= 7364 25
spec 56 6558 1032
refl 7363
law 7367
subst 7365 7358 6558 7366 7368
+ 1 7360
= 7361 7370
spec 56 5 1032
refl 7359
law 7373
subst 7371 218 5 7372 7374
subst 7362 7363 6622 7369 7375
* 51 25
+ 1451 55
= 7377 7378
* 51 8
+ 218 55
= 7380 7381
all 7382
spec 74 51 1032
spec 7383 5 7384
spec 7379 6558 7385
subst 7357 7359 6622 7376 7386
refl 7216
law 7388
subst 7356 7214 6622 7387 7389
subst 7220 7221 7082 7354 7390
* 7077 1
+ 55 7345
= 7392 7393
spec 6089 7072 6090
spec 7394 6622 7395
subst 7079 7216 7082 7391 7396
subst 7079 7082 7003 7213 7397
* 7073 502
* 7077 6552
= 7400 7392
refl 7399
law 7402
subst 7401 502 6622 6981 7403
* 1 6552
= 6553 7405
= 723 1
+ 7072 51
+ 7076 51
= 7409 1
+ 51 1015
+ 1 7411
+ 5 289
+ 51 8
= 7413 7414
spec 34 1 1032
spec 33 51 7416
spec 7415 1015 7417
+ 1015 51
+ 1 7419
+ 7075 51
+ 5 7421
= 7422 8
+ 7075 1
+ 1 7075
= 7424 7425
spec 15 1015 1032
spec 7426 51 7427
refl 7420
law 7429
subst 7423 7419 7411 7428 7430
+ 7076 1
+ 5 7424
= 7432 7433
spec 22 1015 5866
spec 7434 51 7435
subst 7410 7420 7412 7431 7436
subst 7410 7412 7073 7418 7437
s 7072
= 1 7409
+ 7072 0
s 7441
+ 7076 0
s 7443
= 7444 193
add0 7072
law 7446
refl 7442
law 7448
subst 7445 7441 7072 7447 7449
addS 7072 0
law 7451
subst 7410 7442 7439 7450 7452
refl 7408
law 7454
subst 7440 7408 7439 7453 7455
= 723 193
= 625 1
* 6723 1
* 6066 5
= 7460 1
+ 55 311
+ 218 6779
= 7463 1
+ 1 311
+ 5 6779
= 7466 8
spec 6975 1 6976
refl 7465
law 7469
subst 7467 311 1015 7468 7470
+ 1 6779
= 7463 7472
refl 7462
law 7474
subst 7473 55 1 6486 7475
subst 7464 7465 7072 7471 7476
* 6066 1
+ 55 6427
= 7478 7479
spec 6089 112 6090
spec 7480 1 7481
subst 7461 7462 7072 7477 7482
= 625 64
refl 361
law 7485
subst 7484 356 6723 6949 7486
subst 7458 7459 7072 7483 7487
refl 501
law 7489
subst 7457 361 7072 7488 7490
subst 7407 7439 7408 7456 7491
subst 7407 7408 7073 7438 7492
refl 503
law 7494
subst 7406 501 7073 7493 7495
subst 7071 7399 7074 7404 7496
subst 7071 7074 7003 7398 7497
refl 504
law 7499
subst 7070 503 7003 7498 7500
subst 6555 7004 6568 7069 7501
subst 6555 6568 508 6999 7502
gen 7503
gen 7504
gen 7505
gen 7506
mp 513 6550 7507
intro 7508
imp 480 5265
all 7510
imp 7511 89
all 7512
imp 7513 89
imp 204 7514
all 7515
spec 7515 1 1032
spec 92 1 1032
mp 92 7517 7518
intro 7519
imp 360 5265
all 7521
imp 7522 89
all 7523
imp 7524 89
imp 436 7525
imp 7515 7526
all 7527
= 7 0
imp 7529 89
all 7530
imp 7531 89
imp 7532 491
all 7533
imp 7534 89
all 7535
imp 7536 89
imp 97 7537
ind 7515
* 6 112
s 7540
* 7541 1
* 238 0
s 7543
= 7542 7544
imp 7545 89
all 7546
imp 7547 89
imp 7532 7548
all 7549
spec 7535 0 1032
spec 181 1 1032
imp 97 186
imp 236 7553
= 722 17
imp 7555 89
all 7556
imp 7557 89
imp 108 1569
imp 7558 7559
all 7560
spec 125 193 1032
spec 7561 0 7562
spec 7554 1 7563
mp 7532 7564 1032
spec 97 1 1032
mp 97 7565 7566
mp 180 7552 7567
intro 7568
dne 7569
intro 7570
gen 7571
mp 7550 7551 7572
intro 7573
intro 7574
mp 7538 7539 7575
spec 4453 5 4454
mp 102 7577 4456
mp 436 7578 1032
mp 204 1032 7579
= 7 618
imp 7581 89
all 7582
imp 7583 89
* 3930 17
s 7585
= 5275 7586
imp 7587 89
all 7588
imp 7589 89
imp 7584 7590
all 7591
imp 7592 89
all 7593
imp 7594 89
* 441 5
= 7596 5487
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
= 113 112
imp 7603 89
all 7604
imp 7605 89
* 571 5
= 7607 5498
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 5256 7614
imp 5426 7615
imp 3928 7616
imp 3921 7617
imp 3472 3978
imp 302 7619
all 7620
* 742 5
s 5523
= 7622 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 436 7630
imp 4059 7631
imp 7621 7632
imp 3974 7633
all 7634
= 289 576
imp 7636 89
all 7637
imp 7638 89
= 59 747
imp 7640 89
all 7641
imp 7642 89
imp 421 7643
imp 302 7644
all 7645
* 775 5
* 3150 1
s 7648
= 7647 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 436 7656
imp 432 7657
imp 7646 7658
imp 7639 7659
all 7660
all 7661
spec 457 112 1032
spec 7662 17 7663
spec 7635 17 7664
spec 7618 5 7665
mp 417 7666 1032
mp 428 7667 1032
spec 92 17 1032
mp 7606 7668 7669
mp 797 7670 1032
= 7 620
imp 7672 89
all 7673
imp 7674 89
* 5628 17
s 7676
= 5660 7677
imp 7678 89
all 7679
imp 7680 89
imp 7675 7681
all 7682
imp 7683 89
all 7684
imp 7685 89
= 7 846
imp 7687 89
all 7688
imp 7689 89
* 4203 1
* 4234 17
s 7692
= 7691 7693
imp 7694 89
all 7695
imp 7696 89
imp 7690 7697
all 7698
imp 7699 89
all 7700
imp 7701 89
* 127 7677
+ 7703 17
* 5628 7704
s 7705
= 5660 7706
imp 7707 89
all 7708
imp 7709 89
imp 7675 7710
all 7711
* 17 5487
+ 7713 1
spec 7700 7714 1032
* 775 1
= 7716 5
imp 7717 89
all 7718
imp 7719 89
s 5738
* 5324 7721
* 112 7721
+ 7723 5
* 3930 7724
s 7725
= 1 7706
* 5628 1
s 7728
* 127 7729
+ 7730 1
* 5628 7731
s 7732
* 5630 7729
= 7733 7734
* 4234 1
s 7736
* 5 7737
+ 7738 1
* 4234 7739
s 7740
* 4234 5
s 7742
* 7743 7737
= 7741 7744
all 7745
spec 468 3930 1032
spec 7746 112 7747
spec 7735 5 7748
refl 7726
law 7750
subst 7727 7726 7722 7749 7751
= 1 127
imp 7753 89
* 5630 7677
= 5660 7755
imp 7756 89
all 7757
imp 7758 89
* 4234 252
s 7760
= 7716 7761
imp 7762 89
all 7763
imp 7764 89
* 7761 5
= 7716 7766
imp 7767 89
all 7768
imp 7769 89
imp 7765 7770
= 5580 17
imp 7772 89
all 7773
imp 7774 89
= 5580 69
imp 7776 89
all 7777
imp 7778 89
imp 7775 7779
all 7780
* 193 569
s 7782
spec 322 7783 1032
spec 7781 5324 7784
spec 7771 7721 7785
= 7 252
imp 7787 89
all 7788
imp 7789 89
= 7691 7761
imp 7791 89
all 7792
imp 7793 89
imp 5657 7794
spec 7795 1 1032
spec 209 127 5208
spec 325 1 1032
spec 324 127 7798
mp 7675 7799 1032
mp 3314 7797 7800
mp 7754 7801 1032
mp 7790 7796 7802
mp 5664 7786 7803
mp 7759 1032 7804
intro 7805
* 4234 112
s 7807
* 7761 7808
= 7691 7809
imp 7810 89
all 7811
imp 7812 89
subst 1044 1 127 1032 1064
* 846 747
s 7815
* 7816 1
= 7817 5
imp 7818 89
all 7819
imp 7820 89
* 7721 5324
= 1 7755
* 5630 1
* 1 5630
= 7824 7825
spec 66 5324 1032
spec 7826 7721 7827
refl 7722
law 7829
subst 7823 7722 7822 7828 7830
* 3120 1
= 7832 7677
imp 7833 89
all 7834
imp 7835 89
= 7817 7808
imp 7837 89
all 7838
imp 7839 89
* 7808 5
= 7817 7841
imp 7842 89
all 7843
imp 7844 89
imp 7840 7845
* 1071 780
s 7847
* 7848 1
= 7849 17
imp 7850 89
all 7851
imp 7852 89
= 7849 69
imp 7854 89
all 7855
imp 7856 89
imp 7853 7857
all 7858
spec 322 3091 1032
spec 7859 7721 7860
spec 7846 5324 7861
* 3091 17
= 7863 7721
spec 7834 17 1032
mp 7864 7865 1032
intro 7866
mp 7836 7862 7867
subst 7821 7822 7722 7831 7868
subst 7813 127 1 7814 7869
mp 7759 1032 7870
intro 7871
mp 7754 7806 7872
intro 7873
dne 7874
subst 7720 7722 7726 7752 7875
intro 7876
gen 7877
mp 7712 7715 7878
intro 7879
mp 7702 1032 7880
intro 7881
gen 7882
mp 7599 1032 7883
intro 7884
dne 7885
mp 7686 1032 7886
intro 7887
gen 7888
mp 7602 7671 7889
intro 7890
dne 7891
mp 7595 1032 7892
intro 7893
gen 7894
mp 7513 7580 7895
intro 7896
dne 7897
intro 7898
intro 7899
gen 7900
mp 7528 7576 7901
mp 7516 7520 7902
intro 7903
intro 7904
gen 7905
gen 7906
mp 500 7509 7907
intro 7908
s 148
* 17 7910
+ 7911 5
* 112 7912
s 7913
= 7914 1
* 17 17
* 5 7916
* 1 7917
+ 1994 6580
+ 7918 7919
+ 51 7920
s 406
* 7922 7910
= 1 7923
= 7923 1
+ 51 6580
+ 51 1994
* 7926 7927
+ 51 6558
+ 51 6556
* 7929 7930
= 7931 1
+ 7918 6580
+ 7927 7933
* 5 6561
+ 7935 6558
+ 7930 7936
= 7937 1
+ 1994 7933
+ 51 7939
+ 6556 7936
+ 51 7941
= 7942 289
+ 7935 1
+ 6556 7944
+ 6556 1
+ 7935 7946
= 7945 7947
+ 2202 8
+ 2202 1
+ 5 7950
= 7949 7951
all 7952
spec 34 1994 1032
spec 7953 7918 7954
spec 7948 6580 7955
refl 7940
law 7957
subst 7943 7939 7920 7956 7958
+ 7930 1
+ 51 7946
= 7960 7961
+ 6085 1
= 7963 7414
all 7964
spec 23 51 1032
spec 7965 1994 7966
spec 7962 7933 7967
subst 7938 7940 7921 7959 7968
* 51 7927
* 6580 7927
+ 7970 7971
* 51 7930
* 6558 7930
+ 7973 7974
= 7975 1
+ 7927 7971
+ 7930 7974
= 7978 7960
= 7974 1
+ 6580 7918
+ 6558 1
+ 1 6558
= 7982 7983
spec 15 6580 1032
spec 7984 7918 7985
* 6580 1994
+ 6876 7987
* 6558 51
* 6558 6556
+ 7989 7990
= 7991 1
+ 6580 7987
+ 6558 7990
= 7994 7982
= 7990 1
* 1 7916
* 5 7997
* 5 6560
* 17 7999
= 8000 1
* 64 7916
spec 6885 7916 6886
* 59 7916
* 69 6560
* 1 6560
= 8005 8006
= 70 1994
spec 66 5 1032
spec 8008 1 8009
refl 8004
law 8011
subst 8007 59 64 8010 8012
= 1 8005
* 148 1
* 112 59
= 8015 8016
all 8017
spec 86 5 1032
spec 8018 1 8019
spec 84 7916 8020
subst 8014 8004 7998 8021 8012
subst 8001 8004 8002 8013 8022
subst 8001 8002 7918 8003 8023
* 17 1994
* 5 8025
* 112 6556
* 17 8027
= 8028 70
= 8027 1
* 1994 17
* 6556 1
* 5 311
= 8032 8033
spec 85 17 6424
spec 8034 17 8035
* 70 17
* 148 112
= 8038 1015
= 311 1015
spec 66 17 1032
spec 8040 1 8041
refl 8037
law 8043
subst 8039 70 1994 8042 8044
= 1 8038
spec 6815 1 6816
spec 8017 17 8047
subst 8046 8037 8025 8048 8044
subst 8030 8037 8031 8045 8049
subst 8030 8031 7997 8036 8050
refl 8026
law 8052
subst 8029 8025 7997 8051 8053
* 17 311
= 6903 8055
spec 8018 17 8019
spec 8056 1994 8057
subst 7996 8026 7998 8054 8058
subst 7996 7998 7918 8024 8059
refl 7993
law 8061
subst 7995 7987 7918 8060 8062
+ 1 7990
= 7991 8064
spec 53 6580 1032
refl 7988
law 8067
subst 8065 6876 6580 8066 8068
subst 7992 7993 7981 8063 8069
* 6558 289
+ 7989 6903
= 8071 8072
* 6582 8
* 6582 5
+ 8075 6809
= 8074 8076
all 8077
spec 74 6580 1032
spec 8078 51 8079
spec 8073 1994 8080
subst 7980 7988 7981 8070 8081
subst 7980 7981 7933 7986 8082
refl 7977
law 8084
subst 7979 7971 7933 8083 8085
+ 1 7974
= 7975 8087
= 7973 1
* 51 51
* 51 1994
+ 8090 8091
* 51 6556
+ 8090 8093
= 8094 1
+ 51 8091
+ 51 8093
= 8097 289
spec 56 1994 1032
refl 8096
law 8100
subst 8098 8091 1994 8099 8101
+ 1 8093
= 8094 8103
spec 56 51 1032
refl 8092
law 8106
subst 8104 8090 51 8105 8107
subst 8095 8096 7927 8102 8108
* 51 289
+ 8090 55
= 8110 8111
spec 7383 51 7384
spec 8112 1994 8113
subst 8089 8092 7927 8109 8114
refl 7972
law 8116
subst 8088 7970 7927 8115 8117
subst 7976 7977 7934 8086 8118
* 7929 1
+ 55 6903
= 8120 8121
spec 6089 6580 6090
spec 8122 7927 8123
subst 7932 7972 7934 8119 8124
subst 7932 7934 7921 7969 8125
* 7926 459
* 7929 7910
= 8128 8120
= 7910 1
+ 1994 51
+ 1 6556
= 7946 8132
spec 15 1994 1032
spec 8133 51 8134
s 1994
+ 6556 51
= 1 8137
= 8137 1
+ 1994 0
s 8140
+ 6556 0
s 8142
= 8143 193
add0 1994
law 8145
refl 8141
law 8147
subst 8144 8140 1994 8146 8148
addS 1994 0
law 8150
subst 8139 8141 8136 8149 8151
refl 8131
law 8153
subst 8138 8131 8136 8152 8154
= 7910 193
refl 459
law 8157
subst 8156 70 1994 8042 8158
subst 8130 8136 8131 8155 8159
subst 8130 8131 7927 8135 8160
refl 8127
law 8162
subst 8129 459 7927 8161 8163
* 1 7910
= 7923 8165
= 7922 1
+ 6580 51
spec 7984 51 7985
s 6580
+ 6558 51
= 1 8171
= 8171 1
+ 6580 0
s 8174
+ 6558 0
s 8176
= 8177 193
add0 6580
law 8179
refl 8175
law 8181
subst 8178 8174 6580 8180 8182
addS 6580 0
law 8184
subst 8173 8175 8170 8183 8185
refl 8168
law 8187
subst 8172 8168 8170 8186 8188
= 7922 193
spec 8040 5 8041
refl 464
law 8192
subst 8190 69 6580 8191 8193
subst 8167 8170 8168 8189 8194
subst 8167 8168 7926 8169 8195
refl 465
law 8197
subst 8166 464 7926 8196 8198
subst 7925 8127 7928 8164 8199
subst 7925 7928 7921 8126 8200
subst 7924 465 7921 8201 8198
+ 7920 51
+ 6556 6558
+ 7935 8204
+ 8205 51
= 8206 1
+ 51 7919
+ 7918 8208
+ 7935 289
+ 51 7944
= 8210 8211
* 17 6585
+ 8213 8
+ 8213 1
+ 5 8215
= 8214 8216
all 8217
spec 34 7918 1032
spec 8218 51 8219
spec 8212 7919 8220
+ 7919 51
+ 7918 8222
+ 8204 51
+ 7935 8224
= 8225 7944
= 8224 1
+ 1994 7926
+ 6556 289
= 8229 7961
spec 7953 51 7954
spec 8230 6580 8231
+ 1994 8168
+ 6556 8171
= 8234 7946
refl 8233
law 8236
subst 8235 8168 7926 8169 8237
+ 8204 1
+ 6556 7982
= 8239 8240
+ 2202 5
+ 8242 1
= 8243 7949
all 8244
spec 23 1994 1032
spec 8245 6580 8246
spec 8241 51 8247
subst 8227 8233 8228 8238 8248
subst 8227 8228 8208 8232 8249
refl 8223
law 8251
subst 8226 8222 8208 8250 8252
+ 8205 1
+ 7935 8239
= 8254 8255
+ 8213 5
+ 8257 1
= 8258 8214
all 8259
spec 23 7918 1032
spec 8260 7919 8261
spec 8256 51 8262
subst 8207 8223 8209 8253 8263
subst 8207 8209 7921 8221 8264
s 7920
= 1 8206
+ 7920 0
s 8268
+ 8205 0
s 8270
= 8271 193
add0 7920
law 8273
refl 8269
law 8275
subst 8272 8268 7920 8274 8276
addS 7920 0
law 8278
subst 8207 8269 8266 8277 8279
refl 8203
law 8281
subst 8267 8203 8266 8280 8282
= 7914 193
= 7913 1
* 1 6580
+ 8286 5
+ 1 8287
* 17 8288
* 5 6558
+ 8290 17
+ 5 8291
* 112 8292
= 8293 1
* 17 8287
+ 70 8295
* 112 8291
+ 148 8297
= 8298 1
+ 1994 8295
+ 6556 8297
= 8301 7946
= 8297 1
* 17 8286
+ 8304 69
* 112 8290
+ 8306 406
= 8307 1
+ 7918 69
+ 7935 406
= 8310 7944
refl 8309
law 8312
subst 8311 69 6580 8191 8313
+ 1 406
= 8307 8315
= 8306 1
* 17 6580
* 1 8318
* 5 7271
= 8320 59
= 7271 1
* 6580 17
spec 8056 17 8057
* 69 17
= 7277 1015
refl 8325
law 8327
subst 8326 69 6580 8191 8328
= 1 7277
* 406 1
* 112 70
= 8331 8332
spec 6815 5 6816
spec 8333 17 8334
subst 8330 8325 8318 8335 8328
subst 8322 8325 8323 8329 8336
subst 8322 8323 7917 8324 8337
refl 8319
law 8339
subst 8321 8318 7917 8338 8340
* 1994 6580
spec 8034 6580 8035
* 70 6580
* 148 6558
= 8345 6559
refl 8344
law 8347
subst 8346 70 1994 8042 8348
= 1 8345
spec 8017 6580 8047
subst 8350 8344 8304 8351 8348
subst 8317 8344 8342 8349 8352
subst 8317 8342 8319 8343 8353
subst 8317 8319 7918 8341 8354
refl 8305
law 8356
subst 8316 8304 7918 8355 8357
subst 8308 8309 7933 8314 8358
+ 8290 1
* 112 8360
+ 8306 311
= 8361 8362
spec 6782 8286 6783
spec 8363 5 8364
subst 8303 8305 7933 8359 8365
refl 8300
law 8367
subst 8302 8295 7933 8366 8368
+ 1 8297
= 8298 8370
refl 8296
law 8372
subst 8371 70 1994 8042 8373
subst 8299 8300 7939 8369 8374
spec 6782 1 6783
spec 5933 8287 8376
subst 8294 8296 7939 8375 8377
subst 8294 7939 7920 7956 8378
= 7913 311
= 7912 1
+ 8287 1
+ 8291 5
= 8383 1
+ 8286 13
+ 8290 8
+ 5 8360
= 8386 8387
* 17 6582
+ 8389 8
+ 8389 1
+ 5 8391
= 8390 8392
all 8393
spec 34 8286 1032
spec 8394 1 8395
spec 8388 5 8396
+ 8286 8
+ 8290 18
= 8399 8360
refl 8398
law 8401
subst 8400 8 13 6133 8402
+ 8291 1
+ 8290 25
= 8404 8405
+ 8389 5
+ 8407 1
= 8408 8390
all 8409
spec 23 8286 1032
spec 8410 5 8411
spec 8406 1 8412
subst 8384 8398 8385 8403 8413
subst 8384 8385 8288 8397 8414
= 7912 13
= 7911 1
* 5 7927
* 17 7930
= 8419 1
+ 5 8286
spec 5234 8286 5235
* 5 1994
+ 5917 8423
* 17 6556
+ 5920 8425
= 8426 1
+ 5 8423
+ 17 8425
= 8429 25
= 8425 1
* 64 17
spec 6885 17 6886
* 59 17
* 69 112
= 8435 1015
refl 8434
law 8437
subst 8436 59 64 8010 8438
= 1 8435
spec 84 17 8020
subst 8440 8434 8423 8441 8438
subst 8431 8434 8432 8439 8442
subst 8431 8432 8286 8433 8443
refl 8428
law 8445
subst 8430 8423 8286 8444 8446
+ 1 8425
= 8426 8448
refl 8424
law 8450
subst 8449 5917 5 5943 8451
subst 8427 8428 8421 8447 8452
spec 5950 1994 5951
subst 8420 8424 8421 8453 8454
subst 8420 8421 8287 8422 8455
= 7911 70
refl 460
law 8458
subst 8457 459 7927 8161 8459
subst 8417 8418 8287 8456 8460
refl 461
law 8462
subst 8416 460 8287 8461 8463
subst 8381 8382 8288 8415 8464
refl 462
law 8466
subst 8380 461 8288 8465 8467
subst 8285 8289 7920 8379 8468
refl 463
law 8470
subst 8284 462 7920 8469 8471
subst 7915 8266 8203 8283 8472
subst 7915 8203 7921 8265 8473
subst 7915 7921 465 8202 8474
gen 8475
gen 8476
gen 8477
mp 469 7909 8478
intro 8479
* 2456 5
* 3091 1
s 8482
= 8481 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
= 58 252
imp 8491 89
all 8492
spec 3927 193 1032
spec 293 1 1032
mp 293 8494 8495
= 113 127
imp 8497 89
all 8498
imp 8499 89
imp 692 186
imp 3774 8501
spec 7561 17 7562
spec 8502 112 8503
+ 193 5
= 8505 17
spec 478 5 1032
+ 6 17
= 8508 1
+ 51 13
+ 168 5
= 1 8511
= 8511 1
+ 51 17
+ 8514 5
= 8515 1
+ 51 18
= 8517 289
refl 7414
law 8519
subst 8518 8 13 6133 8520
+ 8514 1
+ 51 25
= 8522 8523
spec 7965 5 7966
spec 8524 1 8525
subst 8516 7414 8510 8521 8526
= 8511 13
= 168 1
+ 5 51
spec 5234 51 5235
+ 17 51
= 1 8532
= 8532 1
+ 5 0
s 8535
+ 17 0
s 8537
= 8538 193
add0 5
law 8540
refl 8536
law 8542
subst 8539 8535 5 8541 8543
addS 5 0
law 8545
subst 8534 8536 6 8544 8546
refl 8530
law 8548
subst 8533 8530 6 8547 8549
subst 8529 8530 6085 8531 8550
refl 7
law 8552
subst 8528 6 6085 8551 8553
subst 8513 7963 8510 8527 8554
subst 8512 7 8510 8555 8553
+ 289 5
spec 7965 1 7966
spec 7964 5 8558
= 8508 42
= 6 1
+ 1 51
spec 15 1 1032
spec 14 51 8563
= 1 8530
= 8530 1
+ 1 0
s 8567
= 8536 193
add0 1
law 8570
refl 8568
law 8572
subst 8569 8567 1 8571 8573
addS 1 0
law 8575
subst 8566 8568 193 8574 8576
refl 8562
law 8578
subst 8565 8562 193 8577 8579
subst 8561 8562 289 8564 8580
refl 8505
law 8582
subst 8560 193 289 8581 8583
subst 8509 8557 8510 8559 8584
subst 8509 8510 7 8556 8585
subst 8509 7 17 1032 8586
mp 8506 8507 8587
intro 8588
mp 480 8504 8589
mp 8500 8590 1032
mp 5256 8496 8591
* 4081 5
s 7832
= 8593 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
* 2456 1
* 2455 2455
* 2455 8603
s 8604
= 8602 8605
imp 8606 89
all 8607
= 289 2455
imp 8609 89
all 8610
imp 8611 89
spec 404 437 1032
= 289 625
imp 8614 89
all 8615
imp 8616 89
imp 302 8617
imp 5434 8618
spec 309 168 1032
spec 8619 252 8620
mp 5430 8621 5465
mp 3974 8622 1032
mp 8612 8613 8623
* 620 747
s 8625
* 8626 5
s 7817
= 8627 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
* 618 17
* 618 4080
* 8636 8637
+ 8638 5
* 4081 8639
= 8640 8594
imp 8641 89
all 8642
imp 8643 89
* 356 5
* 356 2455
* 8645 8646
+ 8647 1
spec 8633 8648 1032
* 2456 8648
* 3091 8647
s 8651
= 8650 8652
spec 8642 8647 1032
= 8640 1
* 2456 8647
+ 8656 8602
* 4081 8638
+ 8658 8593
= 8659 1
+ 8656 8605
* 4080 4080
* 4080 8662
s 8663
+ 8658 8664
= 8665 1
* 570 8647
s 8667
+ 8656 8668
* 3029 8638
s 8670
+ 8658 8671
= 8672 1
+ 2456 570
* 8674 8647
s 8675
+ 4081 3029
* 8677 8638
s 8678
* 1 8638
s 8680
= 8679 8681
= 1 3120
= 3120 1
+ 356 168
* 8685 569
s 8686
+ 618 356
* 8688 576
s 8689
= 8690 1
+ 2455 570
s 8692
= 1 8677
+ 4081 1
+ 4080 1
s 8696
= 8695 8697
spec 11 2455 1032
spec 8698 570 8699
refl 8674
law 8701
subst 8694 8674 8693 8700 8702
= 8690 193
* 8688 1
+ 628 361
= 8705 8706
+ 620 5
* 8708 1
+ 4684 59
= 8709 8710
all 8711
spec 80 356 1032
spec 8712 168 8713
spec 8707 569 8714
refl 8687
law 8716
subst 8704 8686 8692 8715 8717
subst 8691 8693 8674 8703 8718
* 1 576
s 8720
= 3120 8721
+ 356 17
s 8723
= 1 8688
addS 356 17
law 8726
refl 8685
law 8728
subst 8725 8685 8724 8727 8729
= 620 193
+ 618 112
= 1 8732
refl 8723
law 8734
subst 8733 8723 127 1032 8735
refl 618
law 8737
subst 8731 127 8723 8736 8738
subst 6096 8724 8685 8730 8739
refl 3091
law 8741
subst 8722 618 8685 8740 8742
subst 8684 8687 8674 8719 8743
subst 8683 3091 8674 8744 8742
refl 8676
law 8746
subst 8682 8674 3091 8745 8747
+ 8656 8667
s 8749
+ 8658 8670
s 8751
= 8752 193
= 1 8678
* 8677 1
* 4081 1
* 3029 1
+ 8756 8757
= 8755 8758
+ 8626 5
* 8760 1
* 8626 1
+ 8762 59
= 8761 8763
all 8764
spec 80 2456 1032
spec 8765 570 8766
spec 8759 8647 8767
refl 8675
law 8769
subst 8754 8675 8749 8768 8770
refl 8750
law 8772
subst 8753 8749 8675 8771 8773
addS 8656 8667
law 8775
subst 8673 8750 8676 8774 8776
subst 8673 8676 8652 8748 8777
+ 8658 193
= 8665 8779
= 1 8670
= 8670 1
* 168 8645
* 569 8646
* 8783 8784
* 576 8637
* 1 8786
= 8787 8663
* 356 8636
= 1 8789
= 8789 1
* 168 5
* 356 8792
* 356 17
* 618 8794
= 8795 628
refl 8793
law 8797
subst 8796 8792 569 1032 8798
+ 8290 6556
+ 6580 8800
+ 5 8801
= 1 8795
= 8795 1
+ 5 6580
* 6723 8805
* 6066 6563
= 8807 1
+ 8805 8800
+ 6563 1
+ 17 7982
= 8810 8811
spec 5823 6580 5824
spec 8812 8800 8813
* 51 8805
* 112 8805
+ 8815 8816
* 51 6563
* 127 6563
+ 8818 8819
= 8820 1
+ 8805 8816
+ 6563 8819
= 8823 8810
= 8819 1
+ 6556 8290
+ 1 2202
= 7950 8827
spec 15 6556 1032
spec 8828 8290 8829
* 112 6580
+ 148 8831
* 127 6558
+ 146 8833
= 8834 1
+ 6556 8831
+ 2202 8833
= 8837 7950
= 8833 1
* 5 406
* 17 6551
= 8841 70
refl 8840
law 8843
subst 8842 406 6558 6977 8844
* 6556 17
* 2202 1
* 17 6427
= 8847 8848
spec 8018 112 8019
spec 8849 17 8850
* 148 17
* 146 112
= 8853 1015
refl 8852
law 8855
subst 8854 148 6556 7312 8856
= 1 8853
* 146 1
* 127 70
= 8859 8860
spec 7287 5 7288
spec 8861 17 8862
subst 8858 8852 8831 8863 8856
subst 8839 8852 8846 8857 8864
subst 8839 8846 8840 8851 8865
subst 8839 8840 8290 8845 8866
refl 8836
law 8868
subst 8838 8831 8290 8867 8869
+ 1 8833
= 8834 8871
refl 8832
law 8873
subst 8872 148 6556 7312 8874
subst 8835 8836 8826 8870 8875
* 127 25
+ 146 6427
= 8877 8878
* 252 8
+ 6429 6082
= 8880 8881
all 8882
spec 74 112 1032
spec 8883 5 8884
spec 8879 6580 8885
subst 8825 8832 8826 8876 8886
subst 8825 8826 8800 8830 8887
refl 8822
law 8889
subst 8824 8816 8800 8888 8890
+ 1 8819
= 8820 8892
= 8818 1
* 51 6580
+ 218 8895
+ 1451 7358
= 8897 1
+ 5 8895
+ 17 7358
= 8900 25
spec 56 6580 1032
refl 8899
law 8903
subst 8901 8895 6580 8902 8904
+ 1 7358
= 8897 8906
refl 8896
law 8908
subst 8907 218 5 7372 8909
subst 8898 8899 8805 8905 8910
spec 7379 6580 7385
subst 8894 8896 8805 8911 8912
refl 8817
law 8914
subst 8893 8815 8805 8913 8915
subst 8821 8822 8809 8891 8916
spec 7480 8805 7481
subst 8808 8817 8809 8917 8918
subst 8808 8809 8802 8814 8919
* 6723 8792
* 6066 8794
= 8922 7478
= 8794 1
* 8514 5
* 6723 17
= 8926 1
+ 218 69
+ 1451 406
= 8929 1
+ 5 69
+ 17 406
= 8932 25
refl 8931
law 8934
subst 8933 69 6580 8191 8935
= 8929 8315
refl 8928
law 8938
subst 8937 218 5 7372 8939
subst 8930 8931 8805 8936 8940
= 7459 7462
spec 6089 17 6090
spec 8942 5 8943
subst 8927 8928 8805 8941 8944
= 8794 1994
= 356 1
spec 3589 51 3590
= 1 6931
= 6931 1
= 6936 193
add0 17
law 8952
refl 8538
law 8954
subst 8951 8537 17 8953 8955
addS 17 0
law 8957
subst 8950 8538 168 8956 8958
refl 8532
law 8960
subst 8949 8532 168 8959 8961
subst 8947 8532 8514 8948 8962
refl 8792
law 8964
subst 8946 168 8514 8963 8965
subst 8924 8925 8805 8945 8966
refl 8921
law 8968
subst 8923 8792 8805 8967 8969
* 1 8794
= 8795 8971
subst 8972 356 6723 6949 8798
subst 8804 8921 8806 8970 8973
subst 8804 8806 8802 8920 8974
subst 8803 8793 8802 8975 8798
+ 5 6556
* 8514 8977
+ 17 2202
* 6723 8979
= 8980 1
+ 6580 8290
+ 8977 8982
+ 6558 8389
+ 8979 8984
= 8985 1
+ 6556 8982
+ 5 8987
+ 2202 8984
+ 17 8989
= 8990 25
= 8989 1
+ 6580 8826
+ 2202 8389
+ 6558 8994
= 8995 7982
refl 8993
law 8997
subst 8996 8826 8800 8830 8998
+ 2202 7982
+ 6558 7950
= 9000 9001
+ 854 8
+ 854 1
+ 5 9004
= 9003 9005
all 9006
spec 34 6556 1032
spec 9007 6580 9008
spec 9002 8290 9009
subst 8992 8993 8801 8999 9010
refl 8988
law 9012
subst 8991 8987 8801 9011 9013
+ 8979 1
+ 17 7950
= 9015 9016
spec 5823 6556 5824
spec 9017 8982 9018
subst 8986 8988 8802 9014 9019
* 51 8977
* 17 8977
+ 9021 9022
* 51 8979
* 112 8979
+ 9024 9025
= 9026 1
+ 8977 9022
+ 8979 9025
= 9029 9015
= 9025 1
+ 69 8425
* 112 2202
+ 406 9033
= 9034 1
+ 6580 8425
+ 6558 9033
= 9037 7982
= 9033 1
* 6580 112
spec 8056 112 8057
* 406 127
= 9042 1157
refl 8435
law 9044
subst 9043 69 6580 8191 9045
= 1 9042
spec 8333 112 8334
subst 9047 8435 8425 9048 9045
subst 9039 8435 9040 9046 9049
subst 9039 9040 8290 9041 9050
refl 9036
law 9052
subst 9038 8425 8290 9051 9053
+ 1 9033
= 9034 9055
refl 9032
law 9057
subst 9056 69 6580 8191 9058
subst 9035 9036 8982 9054 9059
* 112 25
+ 406 311
= 9061 9062
spec 6782 5 6783
spec 9063 6556 9064
subst 9031 9032 8982 9060 9065
refl 9028
law 9067
subst 9030 9022 8982 9066 9068
+ 1 9025
= 9026 9070
= 9024 1
+ 218 8093
* 51 2202
+ 1451 9074
= 9075 1
+ 5 8093
+ 17 9074
= 9078 25
spec 56 6556 1032
refl 9077
law 9081
subst 9079 8093 6556 9080 9082
+ 1 9074
= 9075 9084
refl 9073
law 9086
subst 9085 218 5 7372 9087
subst 9076 9077 8977 9083 9088
spec 7379 6556 7385
subst 9072 9073 8977 9089 9090
refl 9023
law 9092
subst 9071 9021 8977 9091 9093
subst 9027 9028 8983 9069 9094
spec 8942 8977 8943
subst 8981 9023 8983 9095 9096
subst 8981 8983 8802 9020 9097
* 8514 8645
* 6723 8636
= 9100 7459
= 8636 1
* 6723 5
* 6066 17
= 9104 1
+ 218 148
+ 1451 146
= 9107 1
+ 5 148
+ 17 146
= 9110 25
refl 9109
law 9112
subst 9111 148 6556 7312 9113
+ 1 146
= 9107 9115
refl 9106
law 9117
subst 9116 218 5 7372 9118
subst 9108 9109 8977 9114 9119
spec 7480 5 7481
subst 9105 9106 8977 9120 9121
= 8636 1994
refl 8645
law 9124
subst 9123 356 6723 6949 9125
subst 9102 9103 8977 9122 9126
refl 9099
law 9128
subst 9101 8645 8977 9127 9129
* 1 8636
= 8789 9131
refl 8783
law 9133
subst 9132 168 8514 8963 9134
subst 8791 9099 8978 9130 9135
subst 8791 8978 8802 9098 9136
subst 8791 8802 8793 8976 9137
subst 8791 8793 2455 8799 9138
subst 8790 8783 2455 9139 9134
* 4080 1
= 9141 8663
= 1 8786
= 8786 1
* 569 356
* 9145 2455
* 576 618
* 9147 4080
* 1 4080
= 9148 9149
* 576 1
= 9151 8720
spec 66 569 1032
spec 9152 356 9153
refl 9146
law 9155
subst 9150 9145 2455 9154 9156
= 1 9148
* 9147 1
* 576 628
= 9159 9160
* 747 5
* 9162 1
* 747 59
= 9163 9164
all 9165
spec 86 569 1032
spec 9166 356 9167
spec 9161 2455 9168
subst 9158 9146 8784 9169 9156
subst 9144 9146 8603 9157 9170
refl 8784
law 9172
subst 9143 8784 8603 9171 9173
refl 8604
law 9175
subst 9142 8603 8784 9174 9176
subst 8788 2455 8783 9140 9177
* 8636 1
* 3029 9179
* 8789 9151
= 9180 9181
* 3075 59
* 747 1
* 625 9184
= 9183 9185
all 9186
* 1312 59
* 988 70
= 9188 9189
all 9190
all 9191
spec 412 168 1032
spec 9192 569 9193
spec 9187 8645 9194
spec 9182 8646 9195
subst 8782 8785 8604 9178 9196
refl 8667
law 9198
subst 8781 8667 8604 9197 9199
refl 8661
law 9201
subst 8780 8604 8667 9200 9202
subst 8666 8669 8652 8778 9203
+ 8658 1
= 8659 9205
refl 8657
law 9207
subst 9206 8602 8605 1032 9208
subst 8660 8661 8652 9204 9209
+ 8638 1
* 4081 9211
+ 8658 8756
= 9212 9213
* 8626 8
+ 8627 8762
= 9215 9216
all 9217
spec 74 2456 1032
spec 9218 8647 9219
spec 9214 1 9220
subst 8655 8657 8652 9210 9221
mp 8653 8654 9222
intro 9223
mp 8644 8649 9224
intro 9225
mp 8635 1032 9226
intro 9227
gen 9228
mp 8608 8624 9229
intro 9230
dne 9231
mp 8601 1032 9232
intro 9233
gen 9234
mp 8493 8592 9235
intro 9236
dne 9237
mp 8490 1032 9238
intro 9239
gen 9240
mp 435 1032 9241
intro 9242
dne 9243
intro 9244
intro 9245
intro 9246
intro 9247
gen 9248
gen 9249
gen 9250
gen 9251
mp 458 8480 9252
intro 9253
* 6551 69
= 9255 1
* 112 83
* 112 69
* 127 9258
= 9259 1
* 112 6884
* 146 148
= 1 9262
spec 8861 70 8862
refl 408
law 9265
subst 9263 408 9261 9264 9266
= 9259 6427
= 9258 1
* 17 148
= 1 9270
= 9270 1
= 9270 70
refl 6884
law 9274
subst 9273 70 1994 8042 9275
subst 9272 8423 8286 8444 9276
subst 9271 6884 8286 9277 9275
* 17 64
= 8831 1
* 1 69
= 8840 59
refl 9281
law 9283
subst 9282 69 6580 8191 9284
* 1994 5
spec 8034 5 8035
* 70 5
= 8852 1994
refl 9288
law 9290
subst 9289 70 1994 8042 9291
= 1 8852
spec 8017 5 8047
subst 9293 9288 9279 9294 9291
subst 9280 9288 9286 9292 9295
subst 9280 9286 9281 9287 9296
subst 9280 9281 8286 9285 9297
= 9258 311
refl 83
law 9300
subst 9299 59 64 8010 9301
subst 9269 9279 8286 9298 9302
subst 9269 8286 6884 9278 9303
refl 9257
law 9305
subst 9268 83 6884 9304 9306
subst 9260 9261 408 9267 9307
spec 7286 59 7289
subst 9256 9257 408 9308 9309
gen 9310
gen 9311
gen 9312
gen 9313
mp 413 9254 9314
intro 9315
spec 395 1 1032
mp 302 9317 1032
* 168 1
* 17 7916
s 9320
= 9319 9321
imp 9322 89
all 9323
imp 9324 89
s 59
* 6 9326
= 9327 399
spec 9323 9326 1032
s 64
* 193 9330
* 1 1
* 1 9332
s 9333
= 9331 9334
subst 1225 5 193 1032 1233
* 6 5
s 9337
* 2706 9338
= 9339 1
+ 9332 9333
+ 9332 9341
+ 9332 9342
+ 1 9343
+ 1 9344
+ 1 9345
+ 51 9346
+ 51 9347
* 193 193
* 193 9349
s 9350
* 6 6
* 6 9352
s 9353
= 1 9354
= 9354 1
+ 9347 51
+ 397 398
+ 397 9358
+ 397 9359
+ 5 9360
+ 5 9361
+ 5 9362
+ 51 9363
+ 9364 51
= 9365 1
+ 9346 51
+ 51 9367
+ 9363 51
+ 51 9369
= 9370 289
= 9369 1
+ 51 9345
+ 1 9373
spec 7415 9345 7417
+ 9345 51
+ 1 9376
+ 9362 51
+ 5 9378
= 9379 8
= 9378 1
+ 51 9344
+ 1 9382
spec 7415 9344 7417
+ 9344 51
+ 1 9385
+ 9361 51
+ 5 9387
= 9388 8
= 9387 1
+ 51 9343
+ 1 9391
spec 7415 9343 7417
+ 9343 51
+ 1 9394
+ 9360 51
+ 5 9396
= 9397 8
= 9396 1
+ 51 9342
+ 9332 9400
+ 397 289
+ 397 1
+ 51 9403
= 9402 9404
+ 7916 8
+ 7916 1
+ 5 9407
= 9406 9408
all 9409
spec 34 9332 1032
spec 9410 51 9411
spec 9405 9342 9412
+ 9342 51
+ 9332 9414
+ 9359 51
+ 397 9416
= 9417 9403
= 9416 1
+ 51 9341
+ 9332 9420
spec 9405 9341 9412
+ 9341 51
+ 9332 9423
+ 9358 51
+ 397 9425
= 9426 9403
= 9425 1
+ 51 9333
+ 9332 9429
spec 9405 9333 9412
+ 9333 51
+ 9332 9432
+ 398 51
+ 397 9434
= 9435 9403
+ 398 1
+ 1 398
= 9437 9438
spec 15 9333 1032
spec 9439 51 9440
refl 9433
law 9442
subst 9436 9432 9429 9441 9443
+ 9358 1
+ 397 9437
= 9445 9446
+ 7916 5
+ 9448 1
= 9449 9406
all 9450
spec 23 9332 1032
spec 9451 9333 9452
spec 9447 51 9453
subst 9428 9433 9430 9444 9454
subst 9428 9430 9420 9431 9455
refl 9424
law 9457
subst 9427 9423 9420 9456 9458
+ 9359 1
+ 397 9445
= 9460 9461
spec 9451 9341 9452
spec 9462 51 9463
subst 9419 9424 9421 9459 9464
subst 9419 9421 9400 9422 9465
refl 9415
law 9467
subst 9418 9414 9400 9466 9468
+ 9360 1
+ 397 9460
= 9470 9471
spec 9451 9342 9452
spec 9472 51 9473
subst 9399 9415 9401 9469 9474
subst 9399 9401 9391 9413 9475
refl 9395
law 9477
subst 9398 9394 9391 9476 9478
+ 9361 1
+ 5 9470
= 9480 9481
spec 22 9343 5866
spec 9482 51 9483
subst 9390 9395 9392 9479 9484
subst 9390 9392 9382 9393 9485
refl 9386
law 9487
subst 9389 9385 9382 9486 9488
+ 9362 1
+ 5 9480
= 9490 9491
spec 22 9344 5866
spec 9492 51 9493
subst 9381 9386 9383 9489 9494
subst 9381 9383 9373 9384 9495
refl 9377
law 9497
subst 9380 9376 9373 9496 9498
+ 9363 1
+ 5 9490
= 9500 9501
spec 22 9345 5866
spec 9502 51 9503
subst 9372 9377 9374 9499 9504
subst 9372 9374 9347 9375 9505
refl 9368
law 9507
subst 9371 9367 9347 9506 9508
+ 9364 1
+ 51 9500
= 9510 9511
spec 7965 9346 7966
spec 9512 51 9513
subst 9366 9368 9348 9509 9514
s 9347
= 1 9365
+ 9347 0
s 9518
+ 9364 0
s 9520
= 9521 193
add0 9347
law 9523
refl 9519
law 9525
subst 9522 9518 9347 9524 9526
addS 9347 0
law 9528
subst 9366 9519 9516 9527 9529
refl 9357
law 9531
subst 9517 9357 9516 9530 9532
= 9354 193
= 9353 1
+ 1 9332
+ 1 9536
+ 51 9537
* 289 9538
+ 5 397
+ 5 9540
+ 51 9541
* 6085 9542
= 9543 1
+ 1 9342
+ 9538 9545
+ 5 9359
+ 9542 9547
= 9548 1
+ 9537 9545
+ 51 9550
+ 9541 9547
+ 51 9552
= 9553 289
= 9552 1
+ 9536 9545
+ 1 9556
+ 9540 9547
+ 5 9558
= 9559 8
= 9558 1
+ 9332 9545
+ 1 9562
+ 397 9547
+ 5 9564
= 9565 8
+ 397 8
+ 5 9403
= 9567 9568
spec 9410 1 9411
spec 9569 9342 9570
refl 9563
law 9572
subst 9566 9562 9344 9571 9573
+ 9540 1
= 9575 9568
spec 22 9332 5866
spec 9576 9545 9577
subst 9561 9563 9345 9574 9578
refl 9557
law 9580
subst 9560 9556 9345 9579 9581
+ 9541 1
+ 5 9575
= 9583 9584
spec 22 9536 5866
spec 9585 9545 9586
subst 9555 9557 9346 9582 9587
refl 9551
law 9589
subst 9554 9550 9346 9588 9590
+ 9542 1
+ 51 9583
= 9592 9593
spec 7965 9537 7966
spec 9594 9545 9595
subst 9549 9551 9347 9591 9596
* 51 9538
* 1 9538
+ 9598 9599
* 51 9542
* 5 9542
+ 9601 9602
= 9603 1
+ 9538 9599
+ 9542 9602
= 9606 9592
= 9602 1
* 1 9537
+ 52 9609
* 5 9541
+ 5917 9611
= 9612 1
+ 1 9609
+ 5 9611
= 9615 8
= 9611 1
* 1 9536
+ 9332 9618
* 5 9540
+ 397 9620
= 9621 9403
* 5 8
+ 397 59
= 9623 9624
spec 73 1 5971
spec 9625 9332 9626
refl 9619
law 9628
subst 9622 9618 9341 9627 9629
spec 9625 9536 9626
subst 9617 9619 9342 9630 9631
refl 9614
law 9633
subst 9616 9609 9342 9632 9634
+ 1 9611
= 9612 9636
refl 9610
law 9638
subst 9637 52 1 5979 9639
subst 9613 9614 9545 9635 9640
spec 5986 9537 5987
subst 9608 9610 9545 9641 9642
refl 9605
law 9644
subst 9607 9599 9545 9643 9645
+ 1 9602
= 9603 9647
= 9601 1
* 51 9537
+ 8090 9650
* 51 9541
+ 8090 9652
= 9653 1
+ 51 9650
+ 51 9652
= 9656 289
= 9652 1
* 51 9536
+ 55 9659
* 51 9540
+ 218 9661
= 9662 1
+ 1 9659
+ 5 9661
= 9665 8
= 9661 1
* 51 9332
+ 55 9668
* 51 397
+ 218 9670
= 9671 1
+ 1 9668
+ 5 9670
= 9674 8
spec 56 9332 1032
refl 9673
law 9677
subst 9675 9668 9332 9676 9678
+ 1 9670
= 9671 9680
refl 9669
law 9682
subst 9681 55 1 6486 9683
subst 9672 9673 9536 9679 9684
spec 7383 1 7384
spec 7382 9332 9686
subst 9667 9669 9536 9685 9687
refl 9664
law 9689
subst 9666 9659 9536 9688 9690
+ 1 9661
= 9662 9692
refl 9660
law 9694
subst 9693 55 1 6486 9695
subst 9663 9664 9537 9691 9696
spec 7382 9536 9686
subst 9658 9660 9537 9697 9698
refl 9655
law 9700
subst 9657 9650 9537 9699 9701
+ 1 9652
= 9653 9703
refl 9651
law 9705
subst 9704 8090 51 8105 9706
subst 9654 9655 9538 9702 9707
spec 8112 9537 8113
subst 9649 9651 9538 9708 9709
refl 9600
law 9711
subst 9648 9598 9538 9710 9712
subst 9604 9605 9546 9646 9713
spec 6089 1 6090
spec 6088 9538 9715
subst 9544 9600 9546 9714 9716
subst 9544 9546 9347 9597 9717
* 289 9349
* 6085 9352
= 9720 6086
= 9352 1
* 289 289
* 6085 6085
= 9724 1
+ 289 9536
spec 7964 9536 8558
* 1 289
+ 8110 9728
* 51 6085
* 5 6085
+ 9730 9731
= 9732 1
+ 289 9728
+ 6085 9731
= 9735 7963
= 9731 1
+ 52 9332
+ 5917 397
+ 1 397
= 9739 9740
refl 9738
law 9742
subst 9741 52 1 5979 9743
spec 5986 1 5987
subst 9737 9738 9536 9744 9745
refl 9734
law 9747
subst 9736 9728 9536 9746 9748
+ 1 9731
= 9732 9750
= 9730 1
+ 8090 218
= 9753 1
+ 51 55
+ 51 218
= 9756 289
refl 9755
law 9758
subst 9757 55 1 6486 9759
+ 1 218
= 9753 9761
refl 8111
law 9763
subst 9762 8090 51 8105 9764
subst 9754 9755 289 9760 9765
spec 8112 1 8113
subst 9752 8111 289 9766 9767
refl 9729
law 9769
subst 9751 8110 289 9768 9770
subst 9733 9734 9726 9749 9771
spec 6088 289 9715
subst 9725 9729 9726 9772 9773
subst 9725 9726 9538 9727 9774
* 289 193
* 6085 6
= 9777 6086
refl 9776
law 9779
subst 9778 193 289 8581 9780
* 1 6
= 9352 9782
refl 9349
law 9784
subst 9783 193 289 8581 9785
subst 9722 9776 9723 9781 9786
subst 9722 9723 9538 9775 9787
refl 9719
law 9789
subst 9721 9349 9538 9788 9790
* 1 9352
= 9353 9792
refl 9350
law 9794
subst 9793 193 289 8581 9795
subst 9535 9719 9539 9791 9796
subst 9535 9539 9347 9718 9797
refl 9351
law 9799
subst 9534 9350 9347 9798 9800
subst 9356 9516 9357 9533 9801
subst 9356 9357 9348 9515 9802
subst 9355 9351 9348 9803 9800
+ 51 289
+ 51 9536
* 9805 9806
+ 51 6085
+ 51 9540
* 9808 9809
= 9810 1
+ 1 9545
+ 51 9812
+ 9806 9813
+ 5 9547
+ 51 9815
+ 9809 9816
= 9817 1
+ 9536 9813
+ 51 9819
+ 9540 9816
+ 51 9821
= 9822 289
= 9821 1
+ 9332 9813
+ 1 9825
+ 397 9816
+ 5 9827
= 9828 8
= 9827 1
+ 9332 9812
+ 51 9831
+ 397 9815
+ 51 9833
= 9834 289
= 9833 1
spec 9569 9545 9570
subst 9836 9563 9345 9574 9837
refl 9832
law 9839
subst 9835 9831 9345 9838 9840
spec 9405 9812 9412
subst 9830 9832 9373 9841 9842
refl 9826
law 9844
subst 9829 9825 9373 9843 9845
spec 9576 9813 9577
subst 9824 9826 9374 9846 9847
subst 9824 9374 9347 9375 9848
refl 9820
law 9850
subst 9823 9819 9347 9849 9851
+ 9809 1
+ 51 9575
= 9853 9854
spec 7965 9536 7966
spec 9855 9813 9856
subst 9818 9820 9348 9852 9857
* 51 9806
* 289 9806
+ 9859 9860
* 51 9809
* 6085 9809
+ 9862 9863
= 9864 1
+ 9806 9860
+ 9809 9863
= 9867 9853
= 9863 1
+ 1 9341
+ 9806 9870
+ 5 9358
+ 9809 9872
= 9873 1
+ 9536 9870
+ 51 9875
+ 9540 9872
+ 51 9877
= 9878 289
= 9877 1
+ 9332 9870
+ 1 9881
+ 397 9872
+ 5 9883
= 9884 8
spec 9569 9341 9570
refl 9882
law 9887
subst 9885 9881 9545 9886 9888
spec 9576 9870 9577
subst 9880 9882 9812 9889 9890
refl 9876
law 9892
subst 9879 9875 9812 9891 9893
spec 9855 9870 9856
subst 9874 9876 9813 9894 9895
* 1 9806
+ 9859 9897
* 5 9809
+ 9862 9899
= 9900 1
+ 9806 9897
+ 9809 9899
= 9903 9853
= 9899 1
+ 52 9618
+ 5917 9620
= 9907 1
+ 1 9618
+ 5 9620
= 9910 8
refl 9909
law 9912
subst 9911 9618 9341 9627 9913
+ 1 9620
= 9907 9915
refl 9906
law 9917
subst 9916 52 1 5979 9918
subst 9908 9909 9870 9914 9919
spec 5986 9536 5987
subst 9905 9906 9870 9920 9921
refl 9902
law 9923
subst 9904 9897 9870 9922 9924
+ 1 9899
= 9900 9926
= 9862 1
+ 8090 9659
+ 8090 9661
= 9930 1
+ 51 9659
+ 51 9661
= 9933 289
refl 9932
law 9935
subst 9934 9659 9536 9688 9936
= 9930 9692
refl 9929
law 9939
subst 9938 8090 51 8105 9940
subst 9931 9932 9806 9937 9941
spec 8112 9536 8113
subst 9928 9929 9806 9942 9943
refl 9898
law 9945
subst 9927 9859 9806 9944 9946
subst 9901 9902 9871 9925 9947
spec 6088 9806 9715
subst 9869 9898 9871 9948 9949
subst 9869 9871 9813 9896 9950
refl 9866
law 9952
subst 9868 9860 9813 9951 9953
+ 1 9863
= 9864 9955
refl 9861
law 9957
subst 9956 9859 9806 9944 9958
subst 9865 9866 9814 9954 9959
* 9808 1
+ 55 6086
= 9961 9962
spec 6089 289 6090
spec 9963 9806 9964
subst 9811 9861 9814 9960 9965
subst 9811 9814 9348 9858 9966
* 193 1
s 9968
* 9805 9969
* 9808 9338
= 9971 9961
= 9338 1
+ 9536 51
+ 9540 51
= 9975 1
+ 51 9332
+ 1 9977
spec 7415 9332 7417
+ 9332 51
+ 1 9980
+ 397 51
+ 5 9982
= 9983 8
= 9403 9740
spec 15 9332 1032
spec 9985 51 9986
refl 9981
law 9988
subst 9984 9980 9977 9987 9989
spec 9576 51 9577
subst 9976 9981 9978 9990 9991
subst 9976 9978 9806 9979 9992
s 9536
= 1 9975
+ 9536 0
s 9996
+ 9540 0
s 9998
= 9999 193
add0 9536
law 10001
refl 9997
law 10003
subst 10000 9996 9536 10002 10004
addS 9536 0
law 10006
subst 9976 9997 9994 10005 10007
refl 9974
law 10009
subst 9995 9974 9994 10008 10010
= 9338 193
= 9337 1
* 289 1
* 6085 5
= 10015 1
+ 55 9332
+ 218 397
= 10018 9740
refl 10017
law 10020
subst 10019 55 1 6486 10021
spec 6088 1 9715
subst 10016 10017 9536 10022 10023
= 9337 64
refl 9968
law 10026
subst 10025 193 289 8581 10027
subst 10013 10014 9536 10024 10028
refl 9969
law 10030
subst 10012 9968 9536 10029 10031
subst 9973 9994 9974 10011 10032
subst 9973 9974 9806 9993 10033
refl 9970
law 10035
subst 9972 9969 9806 10034 10036
* 1 9338
= 9339 10038
s 193
= 2706 1
+ 289 51
+ 6085 51
= 10043 1
+ 51 8562
+ 51 8530
= 10046 289
refl 10045
law 10048
subst 10047 8562 289 8564 10049
spec 7964 51 8558
subst 10044 10045 9805 10050 10051
s 289
= 1 10043
+ 289 0
s 10055
+ 6085 0
s 10057
= 10058 193
add0 289
law 10060
refl 10056
law 10062
subst 10059 10055 289 10061 10063
addS 289 0
law 10065
subst 10044 10056 10053 10064 10066
refl 10042
law 10068
subst 10054 10042 10053 10067 10069
= 2706 193
refl 10040
law 10072
subst 10071 193 289 8581 10073
subst 10041 10053 10042 10070 10074
subst 10041 10042 9805 10052 10075
* 10040 9969
refl 10077
law 10078
subst 10039 10040 9805 10076 10079
subst 9340 9970 9807 10037 10080
subst 9340 9807 9348 9967 10081
subst 9340 9348 9351 9804 10082
subst 9335 193 5 9336 10083
mp 9328 9329 10084
intro 10085
mp 9325 1032 10086
intro 10087
gen 10088
mp 196 9318 10089
intro 10090
dne 10091
intro 10092
gen 10093
mp 405 9316 10094
intro 10095
spec 198 1 1032
= 0 1
imp 10098 89
imp 302 10099
spec 189 0 1032
spec 10100 1 10101
mp 302 10102 1032
subst 1044 1 0 1032 1064
mp 10098 10103 10104
intro 10105
mp 192 10097 10106
intro 10107
gen 10108
mp 396 10096 10109
intro 10110
imp 383 89
all 10112
= 4474 17
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 673 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
* 193 5
spec 373 10124 1032
spec 10123 17 10125
imp 681 89
all 10127
imp 10128 89
spec 10127 1 1032
imp 4481 681
* 438 1
+ 10132 5
= 10133 569
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 2152 10138
imp 10139 89
imp 10140 2161
all 10141
= 376 576
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 242 10147
imp 10148 89
= 576 244
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 242 10154
imp 10155 89
imp 10149 10156
all 10157
all 10158
spec 387 112 1032
spec 10159 17 10160
spec 10142 5 10161
spec 10131 1 10162
mp 383 10163 1032
mp 251 10130 10164
intro 10165
mp 10129 1032 10166
intro 10167
gen 10168
mp 10113 10126 10169
intro 10170
dne 10171
gen 10172
gen 10173
gen 10174
mp 394 10111 10175
intro 10176
mp 382 1032 4620
intro 10178
dne 10179
mp 242 1032 10180
mp 380 1032 1032
intro 10182
intro 10183
mp 382 1032 10184
intro 10185
dne 10186
spec 521 1 1032
= 252 1
= 1 4633
subst 10190 376 127 1032 4644
subst 10189 376 244 4645 10191
mp 245 10188 10192
intro 10193
mp 523 1032 10194
intro 10195
gen 10196
mp 379 10187 10197
intro 10198
dne 10199
mp 248 10181 10200
intro 10201
intro 10202
gen 10203
gen 10204
gen 10205
gen 10206
mp 388 10177 10207
intro 10208
= 362 168
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 360 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 372 10219
all 10220
= 7 168
imp 10222 89
all 10223
imp 10224 89
+ 9319 5
= 10226 0
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 10225 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
ind 372
+ 58 0
= 10238 0
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 293 10243
imp 10244 89
spec 10234 0 1032
mp 293 1032 8495
* 193 0
+ 10248 0
= 10249 0
spec 10240 0 1032
* 6 0
+ 10252 0
= 10253 1
mul0 193
law 10255
add0 10248
law 10257
subst 10254 10248 0 10256 10258
mp 10250 10251 10259
intro 10260
mp 10242 10247 10261
intro 10262
mp 10245 10246 10263
intro 10264
mp 10236 10237 10265
+ 628 5
= 10267 356
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 7584 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
mp 366 1032 1032
intro 10278
intro 10279
mp 368 1032 10280
intro 10281
dne 10282
+ 4684 5
= 10284 618
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 7675 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
= 6 356
imp 10295 89
= 2394 618
imp 10297 89
all 10298
imp 10299 89
+ 628 168
= 10301 356
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10300 10306
imp 10307 89
spec 10292 6 1032
imp 8529 89
= 2399 5
imp 10311 89
all 10312
imp 10313 89
imp 10310 10314
imp 1569 10315
spec 210 6 1032
spec 10316 356 10317
mp 3795 10318 1032
mp 10296 10319 1032
mp 10300 1032 10320
+ 361 6
= 10322 168
spec 10303 1 1032
+ 625 168
= 10325 1
s 362
s 4667
= 10328 193
refl 10327
law 10330
subst 10329 362 17 1032 10331
addS 361 5
law 10333
subst 10326 10327 168 10332 10334
mp 10323 10324 10335
intro 10336
mp 10305 10321 10337
intro 10338
mp 10308 10309 10339
intro 10340
mp 10294 1032 10341
intro 10342
+ 628 0
= 10344 356
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 5434 10349
imp 10350 89
spec 10292 0 1032
spec 293 112 1032
mp 5434 1032 10353
* 356 193
+ 10355 0
= 10356 168
spec 10346 193 1032
+ 5111 0
= 10359 1
+ 361 356
= 4952 1
+ 64 1
+ 64 168
= 10363 10364
= 1 618
= 1 168
refl 6
law 10368
subst 10367 6 356 1032 10369
refl 356
law 10371
subst 10366 356 6 10370 10372
+ 58 6
refl 10374
law 10375
subst 10365 6 356 10373 10376
subst 10362 10322 168 10335 10377
mulS 356 1
law 10379
add0 10355
law 10381
subst 10360 10355 10361 10380 10382
subst 10360 10361 168 10378 10383
mp 10357 10358 10384
intro 10385
mp 10348 10354 10386
intro 10387
mp 10351 10352 10388
intro 10389
mp 10294 1032 10390
intro 10391
mp 10296 10343 10392
intro 10393
dne 10394
mp 10294 1032 10395
intro 10396
gen 10397
mp 365 10283 10398
intro 10399
dne 10400
intro 10401
mp 368 1032 4842
intro 10403
dne 10404
mp 360 10402 10405
mp 10277 1032 10406
intro 10407
gen 10408
mp 371 1032 10409
intro 10410
dne 10411
intro 10412
gen 10413
mp 10221 10266 10414
gen 10415
mp 374 10209 10416
intro 10417
= 8 356
imp 10419 89
all 10420
imp 10421 89
imp 10422 341
imp 302 10423
all 10424
imp 10425 345
imp 10426 89
imp 10427 89
imp 302 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 353 10433
all 10434
= 8 0
imp 10436 89
all 10437
imp 10438 89
imp 10439 341
imp 302 10440
all 10441
imp 10442 200
imp 10443 89
imp 10444 89
imp 302 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
ind 353
= 59 168
imp 10452 89
all 10453
imp 10454 89
imp 10439 10455
imp 302 10456
all 10457
imp 102 89
imp 10458 10459
imp 10460 89
imp 10461 89
imp 293 10462
imp 10463 89
spec 10448 193 1032
= 289 0
imp 10466 89
all 10467
imp 10468 89
spec 181 0 1032
imp 108 302
imp 298 10471
all 10472
spec 125 51 1032
spec 10473 1 10474
spec 10472 0 10475
mp 302 10476 1032
mp 10439 10477 1032
mp 10469 10470 10478
intro 10479
dne 10480
intro 10481
intro 10482
gen 10483
mp 10458 1032 10484
mp 102 10485 4456
intro 10486
mp 10461 10247 10487
intro 10488
mp 10464 10465 10489
intro 10490
mp 10450 10451 10491
= 8 618
imp 10493 89
all 10494
imp 10495 89
imp 10496 341
imp 302 10497
all 10498
imp 692 89
imp 10499 10500
imp 10501 89
imp 10502 89
imp 302 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
* 5 168
= 289 10509
imp 10510 89
all 10511
imp 10512 89
* 17 356
= 59 10514
imp 10515 89
all 10516
imp 10517 89
imp 10422 10518
imp 302 10519
all 10520
= 113 10509
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10521 10526
imp 10527 89
imp 10528 89
imp 10513 10529
imp 10530 89
spec 10506 9782 1032
= 289 168
imp 10533 89
all 10534
imp 10535 89
spec 308 6 1235
mp 302 10537 1032
spec 293 5 1032
mp 10536 10538 10539
mp 10513 1032 10540
imp 10367 89
= 70 112
imp 10543 89
all 10544
imp 10545 89
= 70 148
imp 10547 89
all 10548
imp 10549 89
imp 10546 10550
spec 322 1 1032
spec 321 5 10552
spec 10551 168 10553
imp 421 473
imp 302 10555
spec 10556 1 1032
mp 302 10557 1032
spec 324 17 7798
spec 209 168 5208
mp 10422 10560 1032
mp 10542 10561 1032
mp 360 10559 10562
mp 337 10558 10563
mp 341 10554 10564
mp 10518 1032 10565
intro 10566
= 64 10509
spec 10516 5 1032
= 1994 10514
subst 1044 1 168 1032 1064
* 1 356
= 361 10572
spec 66 168 1032
spec 10573 5 10574
subst 10570 168 1 10571 10575
mp 10568 10569 10576
intro 10577
mp 10518 1032 10578
intro 10579
mp 10542 10567 10580
intro 10581
dne 10582
intro 10583
intro 10584
gen 10585
mp 10521 1032 10586
= 8 10509
imp 10588 89
all 10589
imp 10590 89
spec 3581 1 3582
spec 5375 9782 10592
mp 121 10593 1032
spec 332 1 1032
spec 331 6 10595
mp 10536 10596 10539
mp 10591 10594 10597
mp 10525 10587 10598
intro 10599
mp 10528 10541 10600
intro 10601
mp 10531 10532 10602
intro 10603
intro 10604
mp 121 1032 1032
intro 10606
intro 10607
mp 346 1032 10608
intro 10609
dne 10610
mp 121 10605 10611
intro 10612
mp 344 1032 1032
intro 10614
intro 10615
mp 346 1032 10616
intro 10617
dne 10618
mp 344 10613 10619
intro 10620
mp 347 1032 1032
intro 10622
intro 10623
mp 349 1032 10624
intro 10625
dne 10626
mp 347 10621 10627
intro 10628
mp 349 1032 3752
intro 10630
dne 10631
mp 302 10629 10632
intro 10633
mp 350 10634 1032
mp 10508 1032 10635
intro 10636
gen 10637
mp 352 1032 10638
intro 10639
dne 10640
intro 10641
gen 10642
mp 10435 10492 10643
gen 10644
mp 355 10418 10645
intro 10646
+ 5920 1
= 10648 69
imp 10649 89
all 10650
imp 10651 89
= 25 5920
imp 10653 89
all 10654
imp 10655 89
= 113 6768
imp 10657 89
all 10658
imp 10659 89
+ 6768 1
= 10661 5
imp 10662 89
all 10663
imp 10664 89
imp 10665 121
imp 10660 10666
spec 5376 5917 5377
spec 10667 59 10668
= 5 5917
spec 5215 5917 5216
= 1 5920
refl 5917
law 10673
subst 10672 5917 5 5943 10674
mp 10670 10671 10675
mp 10656 10669 10676
= 10661 148
imp 10678 89
all 10679
imp 10680 89
imp 302 10681
imp 7606 10682
= 147 6779
imp 10684 89
all 10685
imp 10686 89
imp 108 10687
imp 5426 10688
all 10689
= 3306 112
imp 10691 89
all 10692
imp 10693 89
* 252 17
+ 10695 1
= 10696 148
imp 10697 89
all 10698
imp 10699 89
imp 108 10700
imp 10694 10701
all 10702
all 10703
spec 157 5 1032
spec 10704 5 10705
spec 10690 51 10706
spec 10683 1 10707
mp 3787 10708 3789
mp 302 10709 1032
mp 10652 10677 10710
intro 10711
gen 10712
gen 10713
mp 333 10647 10714
intro 10715
+ 8532 1
= 10717 8530
imp 10718 89
all 10719
imp 10720 89
= 6647 18
imp 10722 89
all 10723
imp 10724 89
imp 10725 5373
all 10726
spec 166 5 1032
spec 10727 1 10728
spec 164 51 10729
= 169 8530
imp 10731 89
all 10732
imp 10733 89
= 10717 168
imp 10735 89
all 10736
imp 10737 89
+ 6931 1
= 10739 356
imp 10740 89
all 10741
imp 10742 89
= 10739 5
imp 10744 89
all 10745
imp 10746 89
imp 1569 10747
imp 10743 10748
+ 6097 1
= 10750 17
imp 10751 89
all 10752
imp 10753 89
= 10750 5
imp 10755 89
all 10756
imp 10757 89
imp 108 10758
imp 10754 10759
all 10760
spec 125 8530 1032
spec 10761 6 10762
spec 10749 8562 10763
= 8530 6
imp 8534 10747
spec 110 8530 1032
spec 10766 6 10767
subst 10367 6 6085 8551 10369
subst 8534 6085 6 10769 8531
mp 10765 10768 10770
mp 10738 10764 10771
= 7 8530
imp 10773 89
all 10774
imp 10775 89
= 722 168
imp 10777 89
all 10778
imp 10779 89
imp 186 1569
imp 10780 10781
spec 1582 193 1583
spec 10782 8562 10783
mp 173 10784 1032
= 193 8562
imp 8561 186
spec 110 193 1032
spec 10787 8562 10788
subst 8565 8562 289 8564 8579
subst 8561 289 8562 10790 8581
mp 10786 10789 10791
mp 10776 10785 10792
mp 10734 10772 10793
mp 10721 10730 10794
intro 10795
gen 10796
gen 10797
mp 326 10716 10798
intro 10799
= 6427 406
imp 10801 89
all 10802
imp 10803 89
* 112 64
= 10805 69
spec 10802 64 1032
* 127 6580
= 10808 1
* 311 5
* 6779 17
= 10811 1994
refl 10810
law 10813
subst 10812 311 17 1032 10814
= 1 10811
spec 7287 1 7288
spec 6814 5 10817
subst 10816 10810 10805 10818 10814
subst 10809 10810 69 10815 10819
mp 10806 10807 10820
intro 10821
mp 10804 1032 10822
intro 10823
gen 10824
mp 314 1032 10825
intro 10826
dne 10827
intro 10828
gen 10829
gen 10830
gen 10831
mp 323 10800 10832
intro 10833
+ 8090 1
= 10835 69
imp 10836 89
all 10837
imp 10838 89
= 289 8090
imp 10840 89
all 10841
imp 10842 89
= 10835 5
imp 10844 89
all 10845
imp 10846 89
imp 10847 302
imp 10843 10848
spec 10473 8090 10474
spec 10849 59 10850
= 51 8090
= 51 1
imp 10853 302
spec 110 51 1032
spec 10854 8090 10855
= 1 8090
refl 8090
law 10858
subst 10857 8090 51 8105 10859
mp 10852 10856 10860
mp 10843 10851 10861
= 10835 148
imp 10863 89
all 10864
imp 10865 89
imp 302 10866
imp 550 10867
= 5445 6779
imp 10869 89
all 10870
imp 10871 89
imp 108 10872
imp 417 10873
all 10874
spec 5460 5 5461
spec 10875 51 10876
spec 10868 1 10877
mp 298 10878 1032
mp 302 10879 1032
mp 10839 10862 10880
intro 10881
intro 10882
gen 10883
gen 10884
mp 310 10834 10885
intro 10886
imp 97 293
spec 175 0 1032
spec 10888 1 10889
mp 97 10890 7566
gen 10891
mp 294 10887 10892
intro 10893
= 51 225
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 223 10899
imp 10900 89
= 51 244
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 242 10906
imp 10907 89
s 7075
+ 10909 1
= 10910 258
imp 10911 89
all 10912
imp 10913 89
+ 263 7075
= 51 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10914 10920
imp 10921 89
imp 10908 10922
imp 236 10923
all 10924
all 10925
imp 10901 89
imp 10926 10927
imp 10928 89
imp 10929 89
imp 10901 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
spec 285 51 1032
s 8090
= 217 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 51
= 51 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
* 168 51
s 10951
= 7 10952
imp 10953 89
all 10954
imp 10955 89
* 1 10952
+ 10957 5
= 51 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10956 10963
imp 10964 89
s 6556
+ 10966 1
* 256 51
s 10968
= 10967 10969
imp 10970 89
all 10971
imp 10972 89
* 1 10969
+ 10974 6556
= 51 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 10973 10980
imp 10981 89
imp 10965 10982
imp 236 10983
all 10984
all 10985
imp 10950 89
imp 10986 10987
imp 10988 89
imp 10989 89
imp 10950 10990
imp 10991 89
spec 10933 51 1032
+ 216 0
= 10994 10937
spec 10939 0 1032
= 10994 1
+ 51 51
= 1 10937
= 10937 1
= 1 10998
= 10998 1
+ 51 0
s 11003
= 11004 193
add0 51
law 11006
refl 11004
law 11008
subst 11005 11003 51 11007 11009
addS 51 0
law 11011
subst 11002 11004 216 11010 11012
refl 10998
law 11014
subst 11001 10998 216 11013 11015
= 10937 193
refl 10937
law 11018
subst 11017 8090 51 8105 11019
subst 11000 216 10998 11016 11020
subst 10999 10937 10998 11021 11019
+ 10998 0
add0 10998
law 11024
= 10994 8567
refl 10994
law 11027
subst 11026 216 10998 11016 11028
subst 10997 11023 10998 11025 11029
subst 10997 10998 10937 11022 11030
mp 10995 10996 11031
intro 11032
mp 10941 1032 11033
* 0 10937
+ 11035 51
= 51 11036
spec 10945 0 1032
= 1 11036
= 11036 1
+ 0 51
spec 3 51 1032
= 11036 8562
= 11035 1
* 0 10998
spec 49 10998 1032
= 11035 48
refl 11035
law 11048
subst 11047 10937 10998 11021 11049
subst 11044 11045 0 11046 11050
refl 11036
law 11052
subst 11043 11035 0 11051 11053
subst 11040 11041 51 11042 11054
subst 11039 11036 51 11055 11053
mp 11037 11038 11056
intro 11057
mp 10947 11034 11058
intro 11059
mp 10950 1032 11060
mp 10986 1032 3851
mp 10950 11062 11060
intro 11063
mp 10989 11061 11064
intro 11065
mp 10992 10993 11066
intro 11067
mp 10935 10936 11068
intro 11069
gen 11070
mp 288 10894 11071
intro 11072
spec 1582 1 1583
spec 7560 5 11074
spec 2687 1 2688
mp 108 11076 1032
mp 187 11077 1032
mp 186 11075 11078
mp 204 11079 1032
mp 3832 3833 11080
intro 11081
dne 11082
intro 11083
intro 11084
gen 11085
gen 11086
mp 215 11073 11087
intro 11088
mp 192 10097 1032
= 619 112
imp 11091 89
all 11092
imp 11093 89
spec 11092 1 1032
+ 618 5
= 11096 1
= 1 133
refl 135
law 11099
subst 11098 135 17 1032 11100
subst 5737 17 135 11101 5744
= 11096 128
+ 51 3588
+ 112 193
+ 127 6
= 1 11106
= 11106 1
+ 112 289
+ 127 6085
= 11110 1
+ 51 113
+ 51 3390
= 11113 289
spec 6321 1 6322
refl 11112
law 11116
subst 11114 113 3588 11115 11117
+ 127 289
+ 51 128
= 11119 11120
spec 6333 51 6334
spec 11121 1 11122
subst 11111 11112 11104 11118 11123
= 11106 128
refl 11105
law 11126
subst 11125 193 289 8581 11127
subst 11108 11109 11104 11124 11128
subst 11107 11105 11104 11129 11127
+ 6723 1
+ 6066 5
= 11132 1
+ 6066 1
= 11134 11120
spec 7965 112 7966
spec 11135 1 11136
subst 11133 11112 11104 11118 11137
= 11096 13
refl 722
law 11140
subst 11139 356 6723 6949 11141
subst 11097 11131 11104 11138 11142
subst 11097 11104 11105 11130 11143
subst 11103 193 5 9336 11144
subst 11097 135 17 11102 11145
mp 7555 11095 11146
intro 11147
mp 11094 1032 11148
intro 11149
gen 11150
mp 196 11090 11151
intro 11152
dne 11153
mp 7558 1032 11154
intro 11155
= 112 113
= 1 6935
refl 8537
law 11159
subst 11158 8537 17 8953 11160
subst 11157 0 1 10104 11161
subst 1870 25 5 1032 11162
mp 37 1032 11163
intro 11164
dne 11165
mp 7558 1032 11166
intro 11167
mp 192 11156 11168
intro 11169
dne 11170
mp 7558 1032 11171
intro 11172
gen 11173
mp 107 1032 11174
intro 11175
dne 11176
intro 11177
intro 11178
gen 11179
gen 11180
mp 211 11089 11181
intro 11182
imp 186 89
= 8 168
imp 11185 89
all 11186
imp 11187 89
imp 11184 11188
all 11189
imp 206 11190
all 11191
imp 97 89
imp 11193 10439
all 11194
ind 206
mp 97 1032 7566
intro 11197
dne 11198
intro 11199
gen 11200
mp 11195 11196 11201
= 25 356
imp 11203 89
all 11204
imp 11205 89
spec 175 1 1032
spec 174 17 11207
imp 10500 421
spec 11209 1 1032
= 619 6
imp 11211 89
all 11212
imp 11213 89
imp 692 11214
spec 175 17 1032
spec 11215 1 11216
mp 121 11217 1032
subst 1579 193 5 9336 11218
mp 7558 1032 11219
intro 11220
mp 345 11210 11221
mp 337 11208 11222
subst 10496 193 5 9336 11223
mp 11206 1032 11224
intro 11225
gen 11226
mp 196 11090 11227
intro 11228
dne 11229
mp 11188 1032 11230
intro 11231
spec 97 6 1032
subst 10422 0 1 10104 11233
mp 11188 1032 11234
intro 11235
mp 192 11232 11236
intro 11237
dne 11238
intro 11239
gen 11240
intro 11241
gen 11242
mp 11192 11202 11243
mp 207 11183 11244
intro 11245
= 193 0
imp 11247 89
= 6 193
imp 11249 89
all 11250
imp 11251 89
imp 11248 11252
imp 198 11253
all 11254
= 0 0
imp 11256 89
= 0 193
imp 11258 89
all 11259
imp 11260 89
imp 11257 11261
ind 198
refl 0
law 11264
mp 11256 1032 11265
intro 11266
dne 11267
intro 11268
mp 11262 11263 11269
= 193 193
spec 11250 1 1032
refl 193
law 11273
mp 11271 11272 11274
intro 11275
intro 11276
intro 11277
gen 11278
mp 11255 11270 11279
mp 199 11246 11280
intro 11281
mp 186 11075 1032
spec 110 1 1032
spec 109 5 11284
subst 1225 5 1 1032 1233
mp 1044 11285 11286
mp 204 11283 11287
mp 3832 3833 11288
intro 11289
intro 11290
gen 11291
gen 11292
mp 190 11282 11293
intro 11294
nz 1
law 11296
+ 5 193
= 11298 8535
+ 1 6
= 11300 8567
= 6 0
imp 11301 11302
+ 1 168
= 11304 13
= 168 5
imp 11305 11306
all 11307
spec 46 193 1032
spec 11308 0 11309
spec 11303 5 11310
+ 17 6
= 11312 1
= 1 8537
refl 8535
law 11315
subst 11314 8535 5 8541 11316
subst 8513 5 8535 11317 1032
+ 17 6085
= 11319 1
+ 17 289
= 11321 8523
spec 6175 51 6176
spec 11322 1 11323
subst 11320 7414 8510 8521 11324
= 11312 25
refl 11298
law 11327
subst 11326 193 289 8581 11328
subst 11313 7413 8510 11325 11329
subst 11313 8510 7 8556 11330
subst 11313 7 8535 11318 11331
mp 11299 11311 11332
mp 11247 11297 11333
mp 89 1032 11334
intro 11335
gen 11336
mp 179 1032 11337
intro 11338
dne 11339
intro 11340
gen 11341
mp 182 11295 11342
intro 11343
spec 10778 1 1032
+ 356 5
= 11346 193
= 1 135
refl 25
law 11349
subst 11348 25 5 1032 11350
subst 1225 5 25 11351 1233
= 11346 1
+ 51 42
s 25
s 135
= 1 11356
= 11356 1
+ 42 51
+ 5 112
+ 11360 51
= 11361 1
+ 1 8514
spec 7415 17 7417
+ 1 8532
+ 5 6931
= 11366 8
refl 11365
law 11368
subst 11367 8532 8514 8948 11369
+ 11360 1
= 11371 6173
spec 22 17 5866
spec 11372 51 11373
subst 11362 11365 11363 11370 11374
subst 11362 11363 11354 11364 11375
s 42
= 1 11361
+ 42 0
s 11379
+ 11360 0
s 11381
= 11382 193
add0 42
law 11384
refl 11380
law 11386
subst 11383 11379 42 11385 11387
addS 42 0
law 11389
subst 11362 11380 11377 11388 11390
refl 11359
law 11392
subst 11378 11359 11377 11391 11393
= 11356 193
spec 3589 1 3590
refl 11355
law 11397
subst 11395 25 42 11396 11398
subst 11358 11377 11359 11394 11399
subst 11358 11359 11354 11376 11400
subst 11357 11355 11354 11401 11398
+ 6723 5
= 11403 1
+ 51 135
= 11405 289
refl 8523
law 11407
subst 11406 25 42 11396 11408
= 11131 11112
spec 7965 17 7966
spec 11410 1 11411
subst 11404 8523 11354 11409 11412
= 11346 13
refl 169
law 11415
subst 11414 168 8514 8963 11416
subst 11353 8522 11354 11413 11417
subst 11353 11354 11355 11402 11418
subst 11347 25 5 11352 11419
mp 170 11345 11420
intro 11421
mp 10780 1032 11422
intro 11423
gen 11424
mp 107 1032 11425
intro 11426
dne 11427
intro 11428
gen 11429
gen 11430
mp 176 11344 11431
intro 11432
spec 130 1 1032
+ 113 5
= 11435 18
= 6647 113
= 3390 112
imp 11437 11438
= 3245 8
= 3244 5
imp 11440 11441
all 11442
spec 40 113 1032
spec 11443 17 11444
spec 11439 5 11445
+ 3390 17
= 11447 1
+ 1 11360
+ 133 5
= 1 11450
= 11450 1
+ 17 127
+ 11453 5
= 11454 1
+ 5 3588
spec 32 112 6191
+ 17 3390
= 11458 25
refl 6173
law 11460
subst 11459 113 3588 11115 11461
+ 11453 1
+ 17 128
= 11463 11464
spec 5823 112 5824
spec 11465 1 11466
subst 11455 6173 11456 11462 11467
subst 11455 11456 11449 11457 11468
= 11450 13
spec 6321 5 6322
refl 159
law 11472
subst 11470 135 11360 11471 11473
subst 11452 11371 11449 11469 11474
subst 11451 159 11449 11475 11473
+ 3588 5
+ 5 127
+ 11478 17
= 11479 1
+ 1 135
+ 5 133
= 11482 8
refl 11481
law 11484
subst 11483 135 11360 11471 11485
+ 11478 1
= 11487 6342
spec 22 112 5866
spec 11488 5 11489
subst 11480 11481 11449 11486 11490
= 11447 42
refl 11435
law 11493
subst 11492 113 3588 11115 11494
subst 11448 11477 11449 11491 11495
subst 11448 11449 159 11476 11496
subst 11448 159 18 1032 11497
mp 11436 11446 11498
mp 114 11434 11499
intro 11500
mp 132 1032 11501
intro 11502
gen 11503
mp 162 1032 11504
intro 11505
dne 11506
intro 11507
gen 11508
gen 11509
gen 11510
mp 167 11433 11511
intro 11512
* 252 112
+ 11514 1
= 11515 146
imp 11516 89
all 11517
imp 11518 89
* 569 127
+ 11520 1
= 11521 11514
imp 11522 89
all 11523
imp 11524 89
+ 6556 6427
+ 11514 11526
= 11527 146
spec 11523 11526 1032
+ 2202 64
+ 11520 11530
= 11531 1015
= 1 5706
refl 532
law 11534
subst 11533 532 127 1032 11535
subst 4635 127 532 11536 4637
* 5706 5
+ 2202 11538
+ 11520 11539
* 5706 1
= 11540 11541
= 1 3390
refl 113
law 11544
subst 11543 113 17 1032 11545
subst 5737 17 113 11546 5744
= 11540 1
+ 6556 854
+ 1211 11549
+ 64 11550
* 532 113
* 5706 3390
= 1 11553
= 11553 1
+ 5 252
* 11556 3588
+ 17 569
* 11558 11478
= 11559 1
+ 64 6556
+ 1211 854
+ 11561 11562
+ 6580 2202
+ 894 2085
+ 11564 11565
= 11566 1
+ 6556 11562
+ 64 11568
+ 2202 11565
+ 6580 11570
= 11571 6598
+ 2202 5793
+ 894 7950
= 11573 11574
spec 9007 1211 9008
spec 11575 854 11576
refl 11569
law 11578
subst 11572 11568 11550 11577 11579
+ 11564 1
+ 6580 7950
= 11581 11582
spec 6714 6556 6715
spec 11583 11562 11584
subst 11567 11569 11551 11580 11585
* 5 3588
* 252 3588
+ 11587 11588
* 17 11478
* 569 11478
+ 11590 11591
= 11592 1
+ 11561 11588
+ 11564 11591
= 11595 11581
= 11591 1
+ 6082 11514
+ 6401 11520
= 11599 1
+ 1211 11514
+ 894 11520
= 11602 5793
spec 6408 112 6409
refl 11601
law 11605
subst 11603 11514 854 11604 11606
+ 1 11520
= 11599 11608
refl 11598
law 11610
subst 11609 6082 1211 6410 11611
subst 11600 11601 11562 11607 11612
* 569 8
+ 6401 6407
= 11614 11615
* 576 8
* 576 5
+ 11618 9151
= 11617 11619
all 11620
spec 74 252 1032
spec 11621 1 11622
spec 11616 112 11623
subst 11597 11598 11562 11613 11624
refl 11594
law 11626
subst 11596 11588 11562 11625 11627
+ 1 11591
= 11592 11629
= 11590 1
+ 59 6556
+ 69 2202
= 11633 8827
refl 11632
law 11635
subst 11634 59 64 8010 11636
spec 5934 1 5935
spec 72 112 11638
subst 11631 11632 11561 11637 11639
refl 11589
law 11641
subst 11630 11587 11561 11640 11642
subst 11593 11594 11563 11628 11643
* 11558 1
+ 70 6407
= 11645 11646
* 135 1
+ 311 59
= 11648 11649
all 11650
spec 80 5 1032
spec 11651 252 11652
spec 11647 3588 11653
subst 11560 11589 11563 11644 11654
subst 11560 11563 11551 11586 11655
* 11556 113
* 11558 3390
= 11658 11645
refl 11657
law 11660
subst 11659 113 3588 11115 11661
* 1 3390
= 11553 11663
spec 6028 5 6029
refl 11552
law 11666
subst 11664 532 11556 11665 11667
subst 11555 11657 11557 11662 11668
subst 11555 11557 11551 11656 11669
subst 11554 11552 11551 11670 11667
+ 1211 6556
+ 64 11672
+ 854 11673
+ 894 2202
+ 6580 11675
+ 2085 11676
= 11677 1
+ 854 11672
+ 64 11679
+ 2085 11675
+ 6580 11681
= 11682 6598
= 11681 1
+ 854 6556
+ 1211 11685
+ 2085 2202
+ 894 11687
= 11688 5793
+ 2085 1
+ 1 2085
= 11690 11691
spec 15 854 1032
spec 11692 6556 11693
refl 11686
law 11695
subst 11689 11685 11549 11694 11696
+ 2085 5793
+ 894 11690
= 11698 11699
+ 2119 8
+ 2119 1
+ 5 11702
= 11701 11703
all 11704
spec 34 854 1032
spec 11705 1211 11706
spec 11700 6556 11707
subst 11684 11686 11550 11697 11708
refl 11680
law 11710
subst 11683 11679 11550 11709 11711
+ 2085 6598
+ 6580 11690
= 11713 11714
spec 11705 64 11706
spec 11715 11672 11716
subst 11678 11680 11551 11712 11717
* 532 1
+ 6556 11719
+ 854 11720
+ 2085 11539
= 11722 11690
= 11539 1
+ 64 1211
+ 6556 11725
+ 6580 894
+ 2202 11727
= 11728 1
+ 6556 1211
+ 64 11730
+ 2202 894
+ 6580 11732
= 11733 6598
spec 8828 1211 8829
refl 11731
law 11736
subst 11734 11730 11672 11735 11737
+ 2202 6598
= 11739 11582
spec 9007 64 9008
spec 11740 1211 11741
subst 11729 11731 11673 11738 11742
= 11539 7950
= 11538 1
* 11556 1
* 11558 5
= 11747 1
+ 59 6082
+ 69 6401
= 11750 1
+ 64 6082
+ 6580 6401
= 11753 6598
refl 11752
law 11755
subst 11754 6082 1211 6410 11756
= 11750 6414
refl 11749
law 11759
subst 11758 59 64 8010 11760
subst 11751 11752 11725 11757 11761
spec 11647 1 11653
subst 11748 11749 11725 11762 11763
= 11538 64
refl 11719
law 11766
subst 11765 532 11556 11665 11767
subst 11745 11746 11725 11764 11768
refl 11720
law 11770
subst 11744 11719 11725 11769 11771
subst 11724 11726 11673 11743 11772
refl 11721
law 11774
subst 11723 11720 11673 11773 11775
+ 1 11539
= 11540 11777
+ 11514 11720
refl 11779
law 11780
subst 11778 11514 854 11604 11781
subst 11548 11721 11674 11776 11782
subst 11548 11674 11551 11718 11783
subst 11548 11551 11552 11671 11784
subst 11542 113 17 11547 11785
subst 11532 532 127 11537 11786
mp 11528 11529 11787
intro 11788
mp 11525 1032 11789
intro 11790
gen 11791
mp 116 1032 11792
intro 11793
dne 11794
mp 11519 1032 11795
intro 11796
gen 11797
mp 131 1032 11798
intro 11799
dne 11800
intro 11801
intro 11802
gen 11803
gen 11804
gen 11805
gen 11806
mp 158 11513 11807
intro 11808
+ 252 112
+ 11810 1
= 11811 133
imp 11812 89
all 11813
imp 11814 89
+ 569 127
+ 11816 1
= 11817 11810
imp 11818 89
all 11819
imp 11820 89
+ 11810 8
= 11822 133
spec 11819 8 1032
+ 11816 18
= 11825 3588
+ 5706 1
= 11825 11827
= 11825 1
+ 112 252
+ 5 11830
+ 1 11831
+ 532 113
+ 5706 3390
= 1 11834
= 11834 1
+ 11556 3588
+ 11558 11478
= 11838 1
+ 1 11830
+ 5 11840
spec 32 11830 6191
+ 252 3588
+ 5 11843
+ 569 11478
+ 17 11845
= 11846 25
= 11845 1
+ 1 11810
+ 5 11816
= 11850 8
spec 6028 112 6029
refl 11849
law 11853
subst 11851 11810 11830 11852 11854
+ 569 8
+ 5 3318
= 11856 11857
+ 576 8
+ 5 1552
= 11859 11860
all 11861
spec 34 252 1032
spec 11862 1 11863
spec 11858 112 11864
subst 11848 11849 11840 11855 11865
refl 11844
law 11867
subst 11847 11843 11840 11866 11868
+ 11558 1
+ 17 3318
= 11870 11871
spec 5823 252 5824
spec 11872 3588 11873
subst 11839 11844 11841 11869 11874
subst 11839 11841 11832 11842 11875
+ 11556 113
+ 11558 3390
= 11878 11870
refl 11877
law 11880
subst 11879 113 3588 11115 11881
+ 1 3390
= 11834 11883
refl 11833
law 11885
subst 11884 532 11556 11665 11886
subst 11836 11877 11837 11882 11887
subst 11836 11837 11832 11876 11888
subst 11835 11833 11832 11889 11886
+ 11830 13
+ 127 569
+ 11892 5875
= 11893 1
+ 1 11556
+ 112 11895
+ 5 11558
+ 127 11897
= 11898 1
+ 112 11556
+ 1 11900
+ 127 11558
+ 5 11902
= 11903 8
+ 127 25
= 11905 11464
spec 6333 5 6334
spec 11906 252 11907
refl 11901
law 11909
subst 11904 11900 11831 11908 11910
spec 6343 11556 6344
subst 11899 11901 11832 11911 11912
+ 252 13
+ 112 11914
+ 569 5875
+ 127 11916
= 11917 128
= 11916 1
+ 1 532
+ 5 5706
= 11921 8
refl 11920
law 11923
subst 11922 532 11556 11665 11924
spec 11858 5 11864
subst 11919 11920 11895 11925 11926
refl 11915
law 11928
subst 11918 11914 11895 11927 11929
+ 11892 1
+ 127 3318
= 11931 11932
+ 532 1
= 11934 6330
all 11935
spec 23 112 1032
spec 11936 252 11937
spec 11933 13 11938
subst 11894 11915 11896 11930 11939
subst 11894 11896 11832 11913 11940
+ 11830 8
+ 11892 18
= 11943 11931
refl 11942
law 11945
subst 11944 8 13 6133 11946
+ 1 18
= 11825 11948
refl 11822
law 11950
subst 11949 11810 11830 11852 11951
subst 11829 11942 11891 11947 11952
subst 11829 11891 11832 11941 11953
subst 11829 11832 11833 11890 11954
subst 11828 113 17 11547 11955
subst 11826 532 127 11537 11956
mp 11823 11824 11957
intro 11958
mp 11821 1032 11959
intro 11960
gen 11961
mp 116 1032 11962
intro 11963
dne 11964
mp 11815 1032 11965
intro 11966
gen 11967
mp 131 1032 11968
intro 11969
dne 11970
intro 11971
intro 11972
gen 11973
gen 11974
gen 11975
gen 11976
mp 145 11809 11977
intro 11978
= 6341 17
spec 10692 8 1032
+ 252 18
= 11982 1
= 11982 13
= 1 3244
subst 11985 3390 112 1032 3397
refl 112
law 11987
subst 7753 112 3390 11986 11988
+ 1 11478
+ 3244 5
= 1 11991
= 11991 1
+ 3585 5
= 11994 1
+ 5 4669
spec 32 127 6191
+ 17 532
= 11998 25
spec 6098 1 6099
refl 6342
law 12001
subst 11999 128 4669 12000 12002
+ 3585 1
+ 17 3306
= 12004 12005
spec 5823 127 5824
spec 12006 1 12007
subst 11995 6342 11996 12003 12008
subst 11995 11996 11990 11997 12009
= 11991 13
spec 6098 5 6099
refl 6647
law 12013
subst 12011 3390 11478 12012 12014
subst 11993 11487 11990 12010 12015
subst 11992 6647 11990 12016 12014
+ 127 13
+ 252 5875
= 12019 1
+ 5 3244
= 12021 8
refl 11883
law 12023
subst 12022 3390 11478 12012 12024
all 11858
spec 34 127 1032
spec 12026 1 12027
spec 6332 5 12028
subst 12020 11883 11990 12025 12029
= 11982 3306
refl 6341
law 12032
subst 12031 8 13 6133 12033
subst 11983 12018 11990 12030 12034
subst 11983 11990 6647 12017 12035
subst 11984 3390 112 11989 12036
subst 11983 113 17 11547 12037
mp 11980 11981 12038
intro 12039
mp 10694 1032 12040
intro 12041
gen 12042
mp 116 1032 12043
intro 12044
dne 12045
mp 5373 1032 12046
intro 12047
gen 12048
mp 116 1032 12049
intro 12050
dne 12051
intro 12052
intro 12053
gen 12054
gen 12055
gen 12056
mp 126 11979 12057
intro 12058
= 8535 1
spec 106 0 1032
= 8537 1
subst 12062 5 1 1032 8541
mp 12060 12061 12063
intro 12064
intro 12065
gen 12066
gen 12067
mp 111 12059 12068
intro 12069
= 8562 193
spec 100 51 1032
= 1 6
subst 12073 193 289 8581 11274
subst 8566 289 193 12074 8564
mp 12071 12072 12075
intro 12076
gen 12077
mp 103 12070 12078
intro 12079
spec 95 1 1032
spec 3 1 1032
mp 3 12081 12082
intro 12083
gen 12084
mp 98 12080 12085
intro 12086
= 8567 1
spec 90 0 1032
mp 12088 12089 8571
intro 12090
gen 12091
mp 93 12087 12092
intro 12093
* 69 193
* 5 193
* 17 12096
= 12095 12097
imp 84 12098
all 12099
* 59 0
* 1 0
* 5 12102
= 12101 12103
ind 84
* 69 0
= 12106 1
* 5 0
* 17 0
= 12109 70
= 1 12108
mul0 1
law 12112
refl 12102
law 12114
subst 12111 12102 0 12113 12115
refl 12108
law 12117
subst 12110 0 12102 12116 12118
= 1 12109
mul0 5
law 12121
subst 12120 12108 0 12122 12118
subst 10098 12108 12103 12119 12123
mul0 59
law 12125
subst 12107 0 12103 12124 12126
mp 12104 12105 12127
* 406 6
= 12129 1
+ 82 69
* 406 5
+ 12132 406
= 12133 1
+ 83 69
+ 9258 406
= 12136 1
+ 59 5
* 17 12138
+ 69 17
* 112 12140
= 12141 311
* 17 6
= 1 12143
mulS 5 1
law 12145
refl 12096
law 12147
subst 12144 12096 12138 12146 12148
refl 12139
law 12150
subst 12142 12138 12096 12149 12151
= 1 12141
+ 69 1
* 112 12154
+ 9258 311
= 12155 12156
spec 6782 59 6783
spec 12157 5 12158
subst 12153 12139 12135 12159 12151
subst 12137 12139 12097 12152 12160
= 12133 8315
refl 12131
law 12163
subst 12162 82 83 1032 12164
subst 12134 12135 12097 12161 12165
mulS 69 1
law 12167
subst 12130 12131 12097 12166 12168
intro 12169
gen 12170
mp 12100 12128 12171
gen 12172
gen 12173
mp 87 12094 12174
intro 12175
+ 112 17
* 12177 5
= 12178 1
* 1 18
* 5 12177
= 12181 1
+ 1994 64
+ 6556 6580
= 12184 1
+ 70 64
+ 148 6580
+ 148 1
= 12187 12188
spec 66 1 1032
spec 65 5 12190
refl 12186
law 12192
subst 12189 64 59 12191 12193
+ 1 6580
= 12184 12195
spec 65 17 12190
refl 12183
law 12198
subst 12196 1994 70 12197 12199
subst 12185 12186 77 12194 12200
* 5 113
+ 6556 59
= 12202 12203
spec 73 17 5971
spec 12204 5 12205
subst 12182 12183 77 12201 12206
* 12177 1
* 1 12177
= 12208 12209
spec 66 18 1032
spec 12210 1 12211
subst 12179 12180 77 12207 12212
gen 12213
gen 12214
gen 12215
mp 81 12176 12216
intro 12217
* 17 11298
* 17 193
+ 69 12220
= 12219 12221
imp 72 12222
all 12223
* 5 8567
+ 59 12108
= 12225 12226
ind 72
* 17 8535
= 12229 1
= 69 1
+ 59 0
+ 69 0
= 12233 12154
refl 12232
law 12235
subst 12234 0 12108 12123 12236
= 1 12233
add0 59
law 12239
subst 12238 12232 59 12240 12236
subst 12231 12232 12226 12237 12241
= 12229 70
refl 12225
law 12244
subst 12243 8567 1 8571 12245
subst 12230 59 12226 12242 12246
mp 12227 12228 12247
* 112 11312
= 12249 1
* 17 9
s 18
* 112 12252
= 12253 1
+ 68 17
* 112 18
+ 12256 112
= 12257 1
+ 71 17
+ 406 148
+ 12260 112
= 12261 1
+ 70 17
+ 69 12263
+ 148 112
+ 406 12265
+ 406 1
= 12266 12267
* 112 6
= 1 12269
mulS 17 1
law 12271
refl 12220
law 12273
subst 12270 12220 12263 12272 12274
refl 12264
law 12276
subst 12268 12263 12220 12275 12277
+ 12260 1
+ 406 12188
= 12279 12280
+ 6551 5
+ 12282 1
+ 6551 8
= 12283 12284
all 12285
spec 23 69 1032
spec 12286 70 12287
spec 12281 17 12288
subst 12262 12264 12221 12278 12289
= 12257 3588
refl 12255
law 12292
subst 12291 68 71 1032 12293
subst 12258 12259 12221 12290 12294
mulS 17 8
law 12296
subst 12254 12255 12221 12295 12297
= 12249 311
addS 5 1
law 12300
refl 12219
law 12302
subst 12299 11298 9 12301 12303
subst 12250 12251 12221 12298 12304
intro 12305
gen 12306
mp 12224 12248 12307
gen 12308
gen 12309
mp 75 12218 12310
intro 12311
= 12096 10124
imp 65 12313
all 12314
= 12102 48
ind 65
= 12108 1
* 0 5
= 1 12319
spec 49 1 1032
refl 48
law 12322
subst 12320 48 0 12321 12323
subst 12318 0 48 12324 12113
mp 12316 12317 12325
= 12143 1
= 12140 1
+ 64 5
* 6 17
= 1 12330
spec 62 1 1032
spec 61 5 12332
refl 10124
law 12334
subst 12331 10124 12329 12333 12335
= 12140 42
refl 12138
law 12338
subst 12337 59 64 1032 12339
subst 12328 12329 10124 12336 12340
subst 12327 12138 10124 12341 12146
intro 12342
gen 12343
mp 12315 12326 12344
gen 12345
mp 67 12312 12346
intro 12347
* 6 193
+ 12096 193
= 12349 12350
imp 61 12351
all 12352
+ 12102 0
= 10248 12354
ind 61
= 10252 1
+ 12108 0
= 1 12358
add0 12102
law 12360
refl 12354
law 12362
subst 12359 12354 12102 12361 12363
subst 10098 12102 12354 12364 12116
subst 12357 0 12354 12365 10256
mp 12355 12356 12366
* 168 6
= 12368 1
+ 8792 168
= 12370 1
+ 60 6
+ 69 5
+ 12373 168
= 12374 1
+ 60 5
s 12376
+ 12373 17
s 12378
= 12379 1
+ 12138 1
s 12381
+ 12140 5
s 12383
= 12384 1
+ 12138 193
+ 12140 6
= 12387 11300
refl 12386
law 12389
subst 12388 12138 12096 12149 12390
= 1 12387
addS 12138 1
law 12393
subst 12392 12386 12382 12394 12390
subst 12385 12386 12350 12391 12395
= 12379 193
+ 12373 1
+ 12154 5
= 12398 12399
+ 502 1
+ 12267 5
= 12401 12402
all 12403
spec 29 59 1032
spec 12404 1 12405
spec 12400 5 12406
refl 12377
law 12408
subst 12397 12376 12381 12407 12409
subst 12380 12382 12350 12396 12410
addS 60 5
law 12412
subst 12375 12377 12350 12411 12413
= 12370 11304
subst 12415 58 60 1032 10376
subst 12371 12372 12350 12414 12416
mulS 6 1
law 12418
subst 12369 10374 12350 12417 12419
intro 12420
gen 12421
mp 12353 12367 12422
gen 12423
mp 63 12348 12424
intro 12425
* 51 193
= 12427 193
imp 56 12428
all 12429
* 51 0
= 12431 0
ind 56
mul0 51
law 12434
mp 12432 12433 12435
* 51 6
= 12437 1
+ 55 51
+ 218 51
= 12440 1
+ 55 0
s 12442
+ 218 0
s 12444
= 12445 1
s 55
= 219 193
refl 12447
law 12449
subst 12448 55 1 1032 12450
= 12445 193
add0 55
law 12453
refl 12443
law 12455
subst 12452 12442 55 12454 12456
subst 12446 12447 193 12451 12457
addS 55 0
law 12459
subst 12441 12443 193 12458 12460
mulS 51 1
law 12462
subst 12438 12439 193 12461 12463
intro 12464
gen 12465
mp 12430 12436 12466
mp 57 12426 12467
intro 12468
= 5917 1
+ 12102 1
+ 12108 5
= 12472 1
= 12472 13
refl 12471
law 12475
subst 12474 12102 0 12113 12476
subst 12473 2 1 12082 12477
mulS 1 0
law 12479
subst 12470 12471 1 12478 12480
gen 12481
mp 54 12469 12482
intro 12483
* 0 193
= 12485 0
imp 49 12486
all 12487
* 0 0
= 12489 0
ind 49
mul0 0
law 12492
mp 12490 12491 12493
* 0 6
= 12495 1
+ 48 0
+ 12319 0
= 12498 1
add0 48
law 12500
subst 12499 48 0 1032 12501
mulS 0 1
law 12503
subst 12496 12497 0 12502 12504
intro 12505
gen 12506
mp 12488 12494 12507
mp 50 12484 12508
intro 12509
= 113 25
imp 12511 4666
= 128 8
= 127 5
imp 12513 12514
all 12515
spec 40 17 1032
spec 12516 5 12517
spec 12512 1 12518
= 135 1
= 11360 1
spec 14 5 8563
subst 12521 13 8 12522 1032
subst 12520 42 8 12523 11396
mp 36 12519 12524
intro 12525
gen 12526
gen 12527
gen 12528
mp 47 12510 12529
intro 12530
+ 17 193
= 12532 11298
imp 12533 37
imp 38 12534
all 12535
= 8535 8567
imp 12537 104
ind 38
subst 12062 8567 1 8571 1032
subst 2684 8535 1 12540 11317
intro 12541
mp 12538 12539 12542
= 11355 9
inj 25 8
law 12545
+ 112 6
= 12547 1
subst 12548 11298 9 12301 1032
= 1 12547
addS 17 1
law 12551
refl 12532
law 12553
subst 12550 12532 11355 12552 12554
subst 11358 12532 9 12549 12555
mp 12544 12546 12556
mp 36 1032 12557
intro 12558
intro 12559
gen 12560
mp 12536 12543 12561
gen 12562
gen 12563
mp 41 12531 12564
intro 12565
+ 112 18
= 12567 1
+ 12177 5
= 12569 1
+ 5875 1
+ 17 112
+ 12572 1
= 12573 6625
spec 5823 17 5824
spec 12574 1 12575
= 12569 13
spec 3589 5 3590
refl 19
law 12579
subst 12577 18 5875 12578 12580
subst 12570 12571 31 12576 12581
= 1 12569
+ 12177 1
= 12584 6624
spec 6649 5 6650
spec 12585 1 12586
subst 12583 19 20 12587 12580
subst 12568 19 31 12582 12588
gen 12589
gen 12590
gen 12591
mp 35 12566 12592
intro 12593
+ 17 13
+ 135 17
= 1 12596
spec 6649 1 6650
spec 5822 5 12598
refl 26
law 12600
subst 12597 26 12595 12599 12601
= 12567 113
refl 20
law 12604
subst 12603 8 13 6133 12605
subst 12568 12595 26 12602 12606
subst 12570 20 26 12607 12587
gen 12608
gen 12609
gen 12610
mp 30 12594 12611
intro 12612
+ 18 193
+ 17 11298
= 12614 12615
imp 21 12616
all 12617
+ 8 0
+ 5 8567
= 12619 12620
ind 21
+ 18 0
= 12623 1
= 18 25
= 1 8535
refl 8567
law 12627
subst 12626 8567 1 8571 12628
refl 8
law 12630
subst 12625 1 8567 12629 12631
add0 8
law 12633
subst 12624 8 12620 12632 12634
mp 12621 12622 12635
+ 12177 6
= 12637 1
s 19
s 12569
= 12640 1
s 20
s 12567
= 12643 1
+ 17 9
+ 112 12252
= 12646 113
= 1 11312
subst 12648 11298 9 12301 11328
refl 12645
law 12650
subst 12647 9 11298 12649 12651
= 1 12646
addS 17 8
law 12654
subst 12653 12645 12642 12655 12651
subst 12644 12645 12615 12652 12656
= 12640 193
refl 12639
law 12659
subst 12658 19 20 1032 12660
subst 12641 12642 12615 12657 12661
addS 18 1
law 12663
subst 12638 12639 12615 12662 12664
intro 12665
gen 12666
mp 12618 12636 12667
gen 12668
gen 12669
mp 24 12613 12670
intro 12671
= 11298 8505
imp 14 12673
all 12674
= 8567 2
ind 14
+ 0 5
= 1 12678
refl 2
law 12680
subst 12679 2 1 12082 12681
subst 12060 1 2 12682 8571
mp 12676 12677 12683
= 12252 1
s 13
= 1 8508
spec 11 1 1032
spec 10 5 12688
subst 12687 8505 12686 12689 8583
= 12252 193
refl 9
law 12692
subst 12691 8 13 1032 12693
subst 12685 12686 8505 12690 12694
subst 11313 9 8505 12695 12301
intro 12696
gen 12697
mp 12675 12684 12698
gen 12699
mp 16 12672 12700
intro 12701
+ 6 193
s 11298
= 12703 12704
imp 10 12705
all 12706
+ 193 0
= 12708 8568
ind 10
+ 6 0
= 12711 1
subst 11249 1 8567 12629 11274
add0 193
law 12714
subst 12712 193 8568 12713 12715
mp 12709 12710 12716
+ 168 6
= 12718 1
s 7
s 8511
= 12721 1
s 9
s 12252
= 12724 193
refl 12723
law 12726
subst 12725 9 11298 12649 12727
= 12721 193
refl 12720
law 12730
subst 12729 7 9 1032 12731
subst 12722 12723 12704 12728 12732
addS 6 1
law 12734
subst 12719 12720 12704 12733 12735
intro 12736
gen 12737
mp 12707 12717 12738
gen 12739
mp 12 12702 12740
intro 12741
+ 0 193
= 12743 193
imp 3 12744
all 12745
+ 0 0
= 12747 0
ind 3
add0 0
law 12750
mp 12748 12749 12751
+ 0 6
= 12753 1
s 2
s 12678
= 12756 193
refl 12755
law 12758
subst 12757 2 1 1032 12759
addS 0 1
law 12761
subst 12754 12755 193 12760 12762
intro 12763
gen 12764
mp 12746 12752 12765
mp 4 12742 12766"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
