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


namespace NotDvdPAReplay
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
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
= 5 0
imp 26 7
v n4
= 4 28
imp 29 7
all 30
imp 31 7
v n5
= 11 33
imp 34 7
all 35
imp 36 7
= 3 28
imp 18 38
imp 37 39
all 40
imp 41 7
imp 32 42
imp 43 7
+ 33 3
= 45 1
imp 46 7
all 47
imp 48 7
v n3
= 50 0
imp 49 51
= 33 0
imp 53 51
* 1 5
s 55
= 4 56
imp 57 7
all 58
imp 59 7
* 3 56
+ 61 1
= 12 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 60 67
imp 68 7
s 12
+ 70 3
v n9
= 71 72
imp 73 7
all 74
imp 75 7
s 5
+ 77 3
* 70 50
s 79
= 78 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 5
= 28 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
v n10
* 5 94
s 95
+ 96 3
s 70
* 98 50
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 95
= 28 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 93 113
imp 76 114
all 115
all 116
s 50
+ 118 3
v n7
s 120
* 121 5
s 122
= 119 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 50
= 12 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 117 137
imp 138 7
imp 139 7
imp 69 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
* 3 5
v n6
= 149 150
imp 151 7
imp 148 152
imp 153 7
imp 154 7
all 155
imp 156 7
= 4 33
imp 158 7
all 159
imp 160 7
imp 53 7
* 33 3
= 163 5
imp 164 7
all 165
imp 166 7
imp 167 7
imp 162 168
imp 161 169
imp 170 7
imp 157 171
imp 172 7
imp 173 7
imp 54 174
imp 175 7
imp 176 7
imp 52 177
imp 178 7
imp 179 7
all 180
imp 181 7
imp 44 182
imp 44 7
= 12 0
imp 184 185
imp 186 7
imp 183 187
imp 188 7
= 71 120
imp 190 7
all 191
imp 192 7
v n8
* 5 194
s 195
+ 196 3
= 197 100
imp 198 7
all 199
imp 200 7
+ 105 195
= 28 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 201 207
imp 208 7
imp 93 209
imp 193 210
all 211
all 212
s 28
+ 214 3
s 33
* 216 5
s 217
= 215 218
imp 219 7
all 220
imp 221 7
* 3 218
+ 223 28
= 12 224
imp 225 7
all 226
imp 227 7
imp 228 7
imp 222 229
imp 230 7
imp 231 7
imp 213 232
imp 233 7
imp 234 7
imp 69 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
= 3 0
imp 26 244
+ 1 3
= 246 12
imp 247 7
all 248
imp 249 7
= 78 50
imp 251 7
all 252
imp 253 7
* 12 5
+ 255 3
= 256 33
imp 257 7
imp 254 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 250 263
imp 264 7
imp 245 265
imp 266 7
* 28 3
= 268 5
imp 269 7
all 270
imp 271 7
imp 267 272
imp 243 273
imp 189 274
all 275
all 276
all 277
imp 278 7
imp 27 279
imp 25 280
all 281
all 282"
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
imp 178 113
all 236
all 237
s 51
+ 239 1
* 51 5
s 241
= 240 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 51
= 17 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
= 174 0
imp 256 89
all 257
imp 258 89
* 173 117
s 260
= 7 261
imp 262 89
all 263
imp 264 89
* 1 261
+ 266 5
= 132 267
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
v n5
* 5 275
s 276
+ 277 1
s 173
* 279 117
s 280
= 278 281
imp 282 89
all 283
imp 284 89
* 1 281
+ 286 276
= 132 287
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
imp 274 294
imp 259 295
all 296
all 297
imp 255 89
imp 298 299
imp 300 89
imp 301 89
imp 255 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
s 132
+ 312 1
= 313 117
imp 314 89
all 315
imp 316 89
+ 51 1
= 318 17
imp 319 89
all 320
imp 321 89
s 151
+ 323 1
= 324 153
imp 325 89
all 326
imp 327 89
imp 113 328
imp 322 329
imp 317 330
all 331
all 332
all 333
all 334
= 7 17
imp 336 89
all 337
imp 338 89
imp 205 339
all 340
all 341
= 318 6
imp 343 89
all 344
imp 345 89
all 346
= 318 5
imp 348 89
all 349
imp 350 89
= 318 69
imp 352 89
all 353
imp 354 89
imp 351 355
imp 322 356
all 357
all 358
* 117 1
= 360 17
imp 361 89
all 362
imp 363 89
= 360 69
imp 365 89
all 366
imp 367 89
imp 364 368
all 369
all 370
all 371
= 25 69
imp 373 89
all 374
imp 375 89
imp 351 376
all 377
all 378
= 8 117
imp 380 89
all 381
imp 382 89
= 59 17
imp 384 89
all 385
imp 386 89
imp 383 387
imp 351 388
all 389
imp 126 89
imp 390 391
imp 392 89
imp 393 89
imp 351 394
imp 395 89
imp 396 89
all 397
imp 398 89
all 399
all 400
s 117
= 7 402
imp 403 89
all 404
imp 405 89
* 402 1
+ 407 5
= 408 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
* 261 1
+ 421 5
= 422 132
imp 423 89
all 424
imp 425 89
imp 426 89
imp 265 427
imp 428 89
imp 429 274
all 430
all 431
all 432
all 433
imp 274 89
all 435
imp 436 89
all 437
all 438
all 439
imp 351 202
all 441
* 5 5
* 5 443
s 444
= 58 445
imp 446 89
all 447
imp 448 89
imp 351 449
all 450
* 117 17
* 452 59
* 153 70
= 453 454
all 455
all 456
all 457
all 458
= 318 132
imp 460 89
all 461
imp 462 89
= 8 132
imp 464 89
all 465
imp 466 89
= 59 275
imp 468 89
all 469
imp 470 89
imp 467 471
imp 351 472
all 473
= 25 117
imp 475 89
all 476
imp 477 89
* 173 275
s 479
* 480 5
* 402 275
s 482
* 483 1
s 484
= 481 485
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 339 492
imp 478 493
imp 474 494
imp 463 495
all 496
all 497
all 498
all 499
s 70
* 5 501
+ 502 1
* 17 503
s 504
s 69
* 506 501
= 505 507
all 508
all 509
all 510
= 59 117
imp 512 89
all 513
imp 514 89
imp 209 515
imp 351 516
all 517
= 7 117
imp 519 89
all 520
imp 521 89
* 6 132
s 523
* 524 1
* 402 132
s 526
* 527 17
s 528
= 525 529
imp 530 89
all 531
imp 532 89
imp 522 533
all 534
imp 535 89
all 536
imp 537 89
imp 518 538
imp 322 539
all 540
all 541
s 407
+ 452 5
* 543 544
+ 17 545
* 1 544
+ 547 17
* 548 402
+ 549 5
= 546 550
all 551
all 552
all 553
all 554
= 174 527
imp 556 89
all 557
imp 558 89
* 1 527
+ 560 17
= 275 561
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
* 527 1
= 569 5
imp 570 89
all 571
imp 572 89
+ 275 5
= 574 561
imp 575 89
all 576
imp 577 89
imp 578 89
imp 559 579
imp 580 89
imp 573 581
imp 568 582
all 583
all 584
all 585
all 586
all 587
= 318 117
imp 589 89
all 590
imp 591 89
= 59 132
imp 593 89
all 594
imp 595 89
imp 383 596
imp 351 597
all 598
= 5 561
imp 600 89
all 601
imp 602 89
imp 603 89
imp 559 604
imp 605 89
= 174 275
imp 607 89
all 608
imp 609 89
v n6
* 173 611
s 612
= 7 613
imp 614 89
all 615
imp 616 89
v n7
* 1 613
+ 619 5
= 618 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 617 625
imp 626 89
= 117 620
imp 628 89
all 629
imp 630 89
imp 631 89
imp 617 632
imp 633 89
imp 627 634
imp 610 635
all 636
all 637
imp 638 89
imp 606 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 383 644
imp 599 645
imp 592 646
all 647
all 648
all 649
all 650
imp 274 467
all 652
all 653
all 654
all 655
s 275
= 313 657
imp 658 89
all 659
imp 660 89
* 312 5
+ 662 117
= 663 275
* 312 1
+ 665 17
= 666 275
imp 667 209
imp 664 668
imp 661 669
all 670
all 671
all 672
all 673
all 674
all 675
= 174 402
imp 677 89
all 678
imp 679 89
+ 407 17
= 681 132
imp 682 89
all 683
imp 684 89
imp 685 89
imp 680 686
imp 687 89
= 408 132
imp 689 89
all 690
imp 691 89
imp 692 89
imp 406 693
imp 694 89
imp 695 109
imp 688 696
all 697
all 698
all 699
all 700
imp 274 429
all 702
all 703
all 704
all 705
= 7 527
imp 707 89
all 708
imp 709 89
+ 560 5
= 275 711
imp 712 89
all 713
imp 714 89
imp 715 89
imp 710 716
imp 717 89
imp 718 109
imp 568 719
all 720
all 721
all 722
all 723
all 724
= 133 5
imp 726 89
all 727
imp 728 89
* 173 132
s 730
= 7 731
imp 732 89
all 733
imp 734 89
* 1 731
+ 736 5
= 117 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
imp 627 744
imp 610 745
all 746
all 747
imp 748 89
all 749
imp 750 89
imp 729 751
imp 390 752
imp 351 753
all 754
all 755
all 756
all 757
+ 402 1
s 662
= 759 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 117
= 17 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
= 174 611
imp 774 89
all 775
imp 776 89
* 173 618
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n8
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
imp 793 274
imp 777 794
all 795
all 796
imp 797 89
imp 773 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
all 806
all 807
all 808
all 809
* 173 784
s 811
= 7 812
imp 813 89
all 814
imp 815 89
v n9
* 1 812
+ 818 5
= 817 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 816 824
imp 825 89
imp 826 627
imp 610 827
all 828
all 829
= 174 117
imp 831 89
all 832
imp 833 89
= 275 737
imp 835 89
all 836
imp 837 89
imp 838 89
imp 735 839
imp 840 89
imp 841 627
imp 834 842
imp 830 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
* 5 618
s 852
+ 853 1
= 854 281
imp 855 89
all 856
imp 857 89
+ 286 852
= 132 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 858 864
imp 865 89
imp 274 866
imp 777 867
all 868
all 869
imp 773 89
imp 870 871
imp 872 89
imp 873 89
imp 255 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
s 611
= 174 883
imp 884 89
all 885
imp 886 89
imp 887 867
all 888
all 889
* 117 275
s 891
+ 892 1
s 312
* 894 5
s 895
= 893 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 891
= 17 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
imp 909 89
imp 890 910
imp 911 89
imp 912 89
imp 255 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 882 921
all 922
all 923
all 924
= 133 51
imp 926 89
all 927
imp 928 89
= 5 0
imp 929 930
= 17 0
imp 932 930
= 174 618
imp 934 89
all 935
imp 936 89
* 5 817
s 938
+ 939 1
= 940 281
imp 941 89
all 942
imp 943 89
+ 286 938
= 132 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 274 952
imp 937 953
all 954
all 955
* 657 5
s 957
= 759 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 117
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 89
imp 956 972
imp 973 89
imp 974 89
imp 255 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
= 64 117
imp 984 89
imp 983 985
imp 986 89
imp 987 89
all 988
imp 989 89
= 240 132
imp 991 89
all 992
imp 993 89
imp 932 89
* 132 1
= 996 5
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 994 1002
imp 1003 89
imp 990 1004
imp 1005 89
imp 1006 89
imp 933 1007
imp 1008 89
imp 1009 89
imp 931 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
all 1018
all 1019
= 240 17
imp 1021 89
all 1022
imp 1023 89
= 1 51
imp 1025 89
= 1 17
imp 1026 1027
imp 515 1028
all 1029
imp 1030 89
imp 1024 1031
imp 1032 89
= 118 51
imp 1034 89
all 1035
imp 1036 89
imp 1037 930
= 117 0
imp 1039 930
* 5 784
s 1041
+ 1042 1
= 1043 281
imp 1044 89
all 1045
imp 1046 89
+ 286 1041
= 132 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1047 1053
imp 1054 89
imp 274 1055
imp 937 1056
all 1057
all 1058
imp 1059 972
imp 1060 89
imp 1061 89
imp 255 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 64 132
imp 1071 89
imp 1070 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
= 240 117
imp 1078 89
all 1079
imp 1080 89
imp 1039 89
= 360 5
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1082 1087
imp 1081 1088
imp 1089 89
imp 1077 1090
imp 1091 89
imp 1092 89
imp 1040 1093
imp 1094 89
imp 1095 89
imp 1038 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1033 1101
imp 1033 89
imp 1103 196
imp 1104 89
imp 1102 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
all 1110
all 1111
imp 882 89
all 1113
imp 1114 89
all 1115
all 1116
+ 69 1
= 1118 117
imp 1119 89
imp 522 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 351 1128
all 1129
all 1130
= 7 132
imp 1132 89
all 1133
imp 1134 89
+ 452 1
= 1136 132
imp 1137 89
imp 1135 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 592 1143
imp 1144 89
imp 933 1145
imp 1146 89
imp 1122 1147
all 1148
all 1149
all 1150
all 1151
imp 930 196
imp 322 1125
imp 1154 89
imp 1153 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
all 1160
all 1161
imp 1012 1003
all 1163
all 1164
all 1165
all 1166
* 5 611
s 1168
+ 1169 1
= 1170 281
imp 1171 89
all 1172
imp 1173 89
+ 286 1168
= 132 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 274 1182
imp 259 1183
all 1184
all 1185
= 759 242
imp 1187 89
all 1188
imp 1189 89
+ 247 117
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1190 1196
imp 1197 89
imp 1198 89
imp 1186 1199
imp 1200 89
imp 1201 89
imp 255 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 1025
all 1211
all 1212
= 759 896
imp 1214 89
all 1215
imp 1216 89
+ 901 117
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 1225 89
imp 890 1226
imp 1227 89
imp 1228 89
imp 255 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
* 1 117
= 5 1238
imp 1239 89
imp 1070 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1237 1245
all 1246
all 1247
all 1248
imp 882 351
all 1250
all 1251
imp 351 1252
all 1253
= 1 117
imp 1026 1255
imp 596 1256
all 1257
imp 1258 89
imp 1081 1259
imp 1260 89
imp 929 932
= 132 0
imp 1263 932
= 174 784
imp 1265 89
all 1266
imp 1267 89
imp 1268 953
all 1269
all 1270
* 883 5
s 1272
= 759 1273
imp 1274 89
all 1275
imp 1276 89
* 1 1273
+ 1278 117
= 17 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1277 1284
imp 1285 89
imp 1286 89
imp 1271 1287
imp 1288 89
imp 1289 89
imp 255 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 64 275
imp 1299 89
imp 1298 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1263 89
imp 1306 1001
imp 994 1307
imp 1308 89
imp 1305 1309
imp 1310 89
imp 1311 89
imp 1264 1312
imp 1313 89
imp 1314 89
imp 1262 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1261 1320
imp 1261 89
imp 1322 930
imp 1323 89
imp 1321 1324
imp 1325 89
imp 1326 1250
all 1327
all 1328
all 1329
all 1330
= 313 958
imp 1332 89
all 1333
imp 1334 89
+ 963 132
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1335 1341
imp 1342 89
imp 1343 89
imp 1059 1344
imp 1345 89
imp 1346 89
imp 255 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1070 109
imp 1355 1356
all 1357
all 1358
all 1359
all 1360
+ 275 1
= 1362 51
imp 1363 89
all 1364
imp 1365 89
imp 1366 932
imp 1039 932
v n10
* 5 1369
s 1370
+ 1371 1
= 1372 281
imp 1373 89
all 1374
imp 1375 89
+ 286 1370
= 132 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1376 1382
imp 1383 89
imp 274 1384
imp 1268 1385
all 1386
all 1387
imp 1388 1287
imp 1389 89
imp 1390 89
imp 255 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
* 1 17
= 1400 132
imp 1401 89
imp 1399 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
= 240 275
imp 1408 89
all 1409
imp 1410 89
* 275 1
= 1412 17
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1082 1417
imp 1411 1418
imp 1419 89
imp 1407 1420
imp 1421 89
imp 1422 89
imp 1368 1423
imp 1424 89
imp 1425 89
imp 1367 1426
imp 1427 89
imp 983 984
imp 1428 1429
all 1430
all 1431
all 1432
all 1433
all 1434
imp 882 596
imp 1326 1436
all 1437
all 1438
all 1439
all 1440
= 759 275
imp 1442 89
all 1443
imp 1444 89
* 132 117
+ 1446 17
= 1447 275
imp 1448 89
imp 1445 1449
imp 1450 89
= 7 275
imp 1452 89
all 1453
imp 1454 89
* 132 5
+ 1456 1
= 1457 275
imp 1458 89
imp 1455 1459
imp 1460 89
= 117 5
= 17 1
imp 1463 89
imp 1462 1464
imp 1465 89
imp 1461 1466
imp 1451 1467
all 1468
all 1469
all 1470
all 1471
all 1472
all 1473
imp 932 196
+ 153 1
= 1476 132
imp 1477 89
imp 1135 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 592 1483
imp 1484 89
imp 1475 1485
imp 1486 89
imp 1487 109
imp 1147 1488
all 1489
all 1490
all 1491
all 1492
= 1 132
imp 1026 1494
imp 471 1495
all 1496
imp 1497 89
imp 994 1498
imp 1499 89
imp 1366 1039
= 275 0
imp 1502 1039
= 174 817
imp 1504 89
all 1505
imp 1506 89
imp 1507 1385
all 1508
all 1509
s 618
* 1511 5
s 1512
= 759 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 117
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 255 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 64 611
imp 1539 89
imp 1538 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1502 89
= 1412 5
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1546 1551
imp 1411 1552
imp 1553 89
imp 1545 1554
imp 1555 89
imp 1556 89
imp 1503 1557
imp 1558 89
imp 1559 89
imp 1501 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1500 1565
imp 1500 89
imp 1567 932
imp 1568 89
imp 1566 1569
imp 1570 89
= 1118 275
imp 1572 89
imp 522 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 322 1578
imp 1579 89
imp 1153 1580
imp 1581 89
imp 1582 593
imp 1355 1583
imp 1571 1584
all 1585
all 1586
all 1587
all 1588
all 1589
= 240 5
imp 1591 89
all 1592
imp 1593 89
= 1 5
imp 1026 1595
imp 387 1596
all 1597
imp 1598 89
imp 1594 1599
imp 1600 89
imp 930 89
imp 1582 1001
imp 1355 1603
imp 1571 1604
all 1605
all 1606
all 1607
imp 1602 1608
imp 1601 1609
all 1610
all 1611
imp 1263 930
imp 1070 1300
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1306 1087
imp 1081 1619
imp 1620 89
imp 1618 1621
imp 1622 89
imp 1623 89
imp 1613 1624
imp 1625 89
imp 1626 89
imp 1038 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1033 1632
imp 1633 1105
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
hyp
spec 1111 5 1639
spec 1638 1 1640
imp 777 1056
all 1642
all 1643
imp 1644 871
imp 1645 89
imp 1646 89
imp 255 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
spec 1116 5 1639
spec 1658 1 1659
imp 1582 89
all 1661
= 1118 611
imp 1663 89
imp 522 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 322 1669
imp 1670 89
imp 1153 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
spec 1161 117 1639
spec 1676 1 1677
= 59 611
imp 1679 89
all 1680
imp 1681 89
= 1 275
imp 1026 1683
imp 1682 1684
all 1685
imp 1686 89
imp 1411 1687
imp 1688 89
+ 611 1
= 1690 51
imp 1691 89
all 1692
imp 1693 89
imp 1694 1263
= 611 0
imp 1696 1263
= 174 1369
imp 1698 89
all 1699
imp 1700 89
v n11
* 5 1702
s 1703
+ 1704 1
= 1705 281
imp 1706 89
all 1707
imp 1708 89
+ 286 1703
= 132 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 274 1717
imp 1701 1718
all 1719
all 1720
s 784
* 1722 5
s 1723
= 759 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 117
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1721 1738
imp 1739 89
imp 1740 89
imp 255 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
= 64 618
imp 1750 89
imp 1749 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
= 240 611
imp 1757 89
all 1758
imp 1759 89
imp 1696 89
* 611 1
= 1762 5
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1761 1767
imp 1760 1768
imp 1769 89
imp 1756 1770
imp 1771 89
imp 1772 89
imp 1697 1773
imp 1774 89
imp 1775 89
imp 1695 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1689 1781
imp 1689 89
imp 1783 1039
imp 1784 89
imp 1782 1785
imp 1786 89
+ 657 1
= 1788 1273
imp 1789 89
all 1790
imp 1791 89
+ 1278 275
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1792 1798
imp 1799 89
imp 1800 89
imp 1271 1801
imp 1802 89
imp 1803 89
imp 255 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
= 1476 611
imp 1813 89
imp 1135 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 592 1819
imp 1820 89
imp 1475 1821
imp 1822 89
imp 1823 1551
imp 1812 1824
imp 1787 1825
= 59 618
imp 1827 89
all 1828
imp 1829 89
= 1 611
imp 1026 1831
imp 1830 1832
all 1833
imp 1834 89
imp 1760 1835
imp 1836 89
+ 618 1
= 1838 51
imp 1839 89
all 1840
imp 1841 89
imp 1842 1502
= 618 0
imp 1844 1502
= 174 1702
imp 1846 89
all 1847
imp 1848 89
v n12
* 5 1850
s 1851
+ 1852 1
= 1853 281
imp 1854 89
all 1855
imp 1856 89
+ 286 1851
= 132 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1857 1863
imp 1864 89
imp 274 1865
imp 1849 1866
all 1867
all 1868
s 817
* 1870 5
s 1871
= 759 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 117
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1885 89
imp 1869 1886
imp 1887 89
imp 1888 89
imp 255 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 64 784
imp 1898 89
imp 1897 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
= 240 618
imp 1905 89
all 1906
imp 1907 89
imp 1844 89
* 618 1
= 1910 5
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1908 1916
imp 1917 89
imp 1904 1918
imp 1919 89
imp 1920 89
imp 1845 1921
imp 1922 89
imp 1923 89
imp 1843 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1837 1929
imp 1837 89
imp 1931 1263
imp 1932 89
imp 1930 1933
imp 1934 89
= 313 1513
imp 1936 89
all 1937
imp 1938 89
+ 1518 132
= 17 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
imp 1947 89
imp 1510 1948
imp 1949 89
imp 1950 89
imp 255 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
= 1118 618
imp 1960 89
imp 522 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 322 1966
imp 1967 89
imp 1153 1968
imp 1969 89
imp 1970 1767
imp 1959 1971
imp 1935 1972
all 1973
= 59 784
imp 1975 89
all 1976
imp 1977 89
= 1 618
imp 1026 1979
imp 1978 1980
all 1981
imp 1982 89
imp 1908 1983
imp 1984 89
+ 784 1
= 1986 51
imp 1987 89
all 1988
imp 1989 89
imp 1990 1039
= 784 0
imp 1992 1039
v n13
* 5 1994
s 1995
+ 1996 1
= 1997 281
imp 1998 89
all 1999
imp 2000 89
+ 286 1995
= 132 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 274 2009
imp 1507 2010
all 2011
all 2012
imp 2013 1527
imp 2014 89
imp 2015 89
imp 255 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
= 64 817
imp 2025 89
imp 2024 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
= 240 784
imp 2032 89
all 2033
imp 2034 89
imp 1992 89
* 784 1
= 2037 5
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2035 2043
imp 2044 89
imp 2031 2045
imp 2046 89
imp 2047 89
imp 1993 2048
imp 2049 89
imp 2050 89
imp 1991 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 1985 2056
imp 1985 89
imp 2058 932
imp 2059 89
imp 2057 2060
imp 2061 89
imp 937 1718
all 2063
all 2064
imp 2065 1344
imp 2066 89
imp 2067 89
imp 255 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
= 1118 784
imp 2077 89
imp 522 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 322 2083
imp 2084 89
imp 1153 2085
imp 2086 89
imp 2087 1915
imp 2076 2088
imp 2062 2089
all 2090
all 2091
= 817 0
imp 2093 1039
= 64 1369
imp 2095 89
imp 1538 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2093 89
imp 2102 1551
imp 1411 2103
imp 2104 89
imp 2101 2105
imp 2106 89
imp 2107 89
imp 2094 2108
imp 2109 89
imp 2110 89
imp 1501 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 1500 2116
imp 2117 1569
imp 2118 89
= 1118 817
imp 2120 89
imp 522 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 322 2126
imp 2127 89
imp 1153 2128
imp 2129 89
imp 2130 1001
imp 1355 2131
imp 2119 2132
all 2133
all 2134
all 2135
imp 1546 2136
imp 1601 2137
spec 1611 132 1639
spec 2138 117 2139
mp 1500 2140 1639
mp 1306 2141 1639
spec 2092 17 2142
spec 1974 5 2143
spec 1826 1 2144
mp 1571 2145 1639
mp 1355 2146 1639
mp 1582 2147 1639
imp 1823 1550
imp 1812 2149
imp 1787 2150
imp 1970 1766
imp 1959 2152
imp 1935 2153
all 2154
imp 2087 1914
imp 2076 2156
imp 2062 2157
all 2158
all 2159
spec 2160 17 1639
spec 2155 5 2161
spec 2151 1 2162
mp 1571 2163 1639
mp 1355 2164 1639
mp 1582 2165 1639
mp 1000 2148 2166
mp 89 1639 2167
intro 2168
gen 2169
mp 1662 1678 2170
intro 2171
dne 2172
mp 89 1639 2173
intro 2174
gen 2175
mp 1114 1660 2176
intro 2177
dne 2178
mp 89 1639 2179
intro 2180
gen 2181
mp 1109 1641 2182
intro 2183
dne 2184
intro 2185
intro 2186
intro 2187
gen 2188
gen 2189
intro 2190
mp 1566 1639 1639
intro 2192
intro 2193
mp 1570 1639 2194
intro 2195
dne 2196
mp 1500 2197 1639
imp 1778 1769
imp 1842 930
imp 1844 930
imp 937 1866
all 2202
all 2203
imp 2204 972
imp 2205 89
imp 2206 89
imp 255 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 1899
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 1918
imp 2221 89
imp 2222 89
imp 2201 2223
imp 2224 89
imp 2225 89
imp 2200 2226
imp 2227 89
imp 2228 1917
all 2229
imp 1990 930
imp 937 2010
all 2232
all 2233
imp 2234 972
imp 2235 89
imp 2236 89
imp 255 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 985
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 995 2042
imp 2035 2251
imp 2252 89
imp 2250 2253
imp 2254 89
imp 2255 89
imp 933 2256
imp 2257 89
imp 2258 89
imp 2231 2259
imp 2260 89
imp 2261 2252
all 2262
all 2263
spec 1166 132 1639
spec 2264 275 2265
spec 2230 117 2266
spec 2199 1 2267
mp 1562 2268 1639
mp 1411 1639 1639
intro 2270
intro 2271
mp 1688 1639 2272
intro 2273
dne 2274
mp 1411 2269 2275
mp 1546 2276 1639
= 117 198
imp 2278 89
all 2279
spec 203 17 1639
= 0 17
= 0 1
imp 2283 89
imp 351 2284
spec 194 0 1639
spec 2285 17 2286
imp 1538 351
imp 1935 2288
imp 1990 932
imp 1992 932
imp 1268 2010
all 2292
all 2293
imp 2294 1287
imp 2295 89
imp 2296 89
imp 255 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 2026
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 2045
imp 2311 89
imp 2312 89
imp 2291 2313
imp 2314 89
imp 2315 89
imp 2290 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 1985 2321
imp 2058 930
imp 2323 89
imp 2322 2324
imp 2325 89
imp 777 1718
all 2327
all 2328
imp 2329 871
imp 2330 89
imp 2331 89
imp 255 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 351
imp 2326 2341
all 2342
imp 2093 932
imp 1298 2096
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2102 1001
imp 994 2350
imp 2351 89
imp 2349 2352
imp 2353 89
imp 2354 89
imp 2344 2355
imp 2356 89
imp 2357 89
imp 1262 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 1261 2363
imp 2364 1324
imp 2365 89
imp 2366 1250
all 2367
all 2368
spec 1330 275 1639
spec 2369 132 2370
spec 2343 117 2371
spec 2289 17 2372
mp 1787 2373 1639
mp 1812 2374 1639
mp 592 2287 2375
refl 17
law 2377
subst 1255 17 0 1639 2378
mp 2282 2376 2379
intro 2380
mp 995 2281 2381
* 117 198
= 2383 225
= 117 17
imp 2384 2385
* 132 198
= 2387 226
= 132 5
imp 2388 2389
all 2390
spec 234 17 1639
spec 2391 5 2392
spec 2386 1 2393
= 360 70
* 117 132
= 2396 1
* 5 117
= 1446 1
= 618 1
* 1 132
= 996 2401
spec 66 117 1639
spec 2402 5 2403
= 1 151
+ 883 1
= 2406 1513
imp 2407 89
all 2408
imp 2409 89
+ 1518 611
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 1510 2419
imp 2420 89
imp 2421 89
imp 255 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
= 1400 618
imp 2431 89
imp 1749 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
= 1762 17
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 1761 2442
imp 1760 2443
imp 2444 89
imp 2437 2445
imp 2446 89
imp 2447 89
imp 1697 2448
imp 2449 89
imp 2450 89
imp 1695 2451
imp 2452 89
= 1238 784
imp 2454 89
imp 1897 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
= 1910 117
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 1909 2465
imp 1908 2466
imp 2467 89
imp 2460 2468
imp 2469 89
imp 2470 89
imp 1845 2471
imp 2472 89
imp 2473 89
imp 1843 2474
imp 2475 89
imp 1749 2431
imp 2476 2477
imp 1990 1696
imp 1992 1696
= 174 1850
imp 2481 89
all 2482
imp 2483 89
imp 2484 2010
all 2485
all 2486
s 1369
* 2488 5
s 2489
= 759 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 117
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
imp 2503 89
imp 2487 2504
imp 2505 89
imp 2506 89
imp 255 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
= 1400 817
imp 2516 89
imp 2515 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
= 2037 17
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2036 2527
imp 2035 2528
imp 2529 89
imp 2522 2530
imp 2531 89
imp 2532 89
imp 2480 2533
imp 2534 89
imp 2535 89
imp 2479 2536
imp 2537 89
imp 1897 1898
imp 2538 2539
all 2540
+ 817 1
= 2542 51
imp 2543 89
all 2544
imp 2545 89
imp 2546 932
v n14
* 5 2548
s 2549
+ 2550 1
= 2551 281
imp 2552 89
all 2553
imp 2554 89
+ 286 2549
= 132 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2562 89
imp 274 2563
imp 1268 2564
all 2565
all 2566
imp 2567 1287
imp 2568 89
imp 2569 89
imp 255 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
= 1400 1369
imp 2579 89
imp 2578 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
= 240 817
imp 2586 89
all 2587
imp 2588 89
* 817 1
= 2590 17
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2102 2595
imp 2589 2596
imp 2597 89
imp 2585 2598
imp 2599 89
imp 2600 89
imp 2344 2601
imp 2602 89
imp 2603 89
imp 2547 2604
imp 2605 89
imp 2245 2025
imp 2606 2607
all 2608
all 2609
+ 1369 1
= 2611 51
imp 2612 89
all 2613
imp 2614 89
imp 2615 932
v n15
* 5 2617
s 2618
+ 2619 1
= 2620 281
imp 2621 89
all 2622
imp 2623 89
+ 286 2618
= 132 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 274 2632
imp 1268 2633
all 2634
all 2635
imp 2636 1287
imp 2637 89
imp 2638 89
imp 255 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 1402
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
= 240 1369
imp 2653 89
all 2654
imp 2655 89
* 1369 1
= 2657 17
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 1082 2662
imp 2656 2663
imp 2664 89
imp 2652 2665
imp 2666 89
imp 2667 89
imp 1368 2668
imp 2669 89
imp 2670 89
imp 2616 2671
imp 2672 89
imp 937 2564
all 2674
all 2675
imp 2676 972
imp 2677 89
imp 2678 89
imp 255 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 984
imp 2673 2688
all 2689
all 2690
all 2691
spec 1434 275 1639
spec 2692 611 2693
spec 2610 132 2694
spec 2541 5 2695
spec 2478 117 2696
mp 2453 2697 1639
mp 2430 2698 1639
refl 153
law 2700
subst 2405 153 611 2699 2701
subst 2400 153 2398 2404 2702
+ 1446 1
= 2704 618
imp 2705 89
imp 1455 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 463 2711
imp 2712 89
imp 1368 2713
imp 2714 89
imp 2515 2026
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 2045
imp 2721 89
imp 2722 89
imp 2480 2723
imp 2724 89
imp 2725 89
imp 2479 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 1985 2731
imp 2058 1502
imp 2733 89
imp 2732 2734
imp 2735 89
+ 1511 1
= 2737 1724
imp 2738 89
all 2739
imp 2740 89
+ 1729 618
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 89
imp 1721 2750
imp 2751 89
imp 2752 89
imp 255 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 1263 196
= 318 275
imp 2763 89
all 2764
imp 2765 89
= 7 611
imp 2767 89
all 2768
imp 2769 89
* 275 5
+ 2771 1
= 2772 784
imp 2773 89
imp 2770 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2766 2779
imp 2780 89
imp 2762 2781
imp 2782 89
= 996 618
imp 2783 2784
imp 2761 2785
imp 2736 2786
= 59 817
imp 2788 89
all 2789
imp 2790 89
= 1 784
imp 1026 2792
imp 2791 2793
all 2794
imp 2795 89
imp 2035 2796
imp 2797 89
imp 2546 1844
imp 2093 1844
= 174 1994
imp 2801 89
all 2802
imp 2803 89
imp 2804 2564
all 2805
all 2806
s 1702
* 2808 5
s 2809
= 759 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 117
= 17 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
imp 2823 89
imp 2807 2824
imp 2825 89
imp 2826 89
imp 255 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 2096
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
= 2590 5
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2102 2845
imp 2589 2846
imp 2847 89
imp 2840 2848
imp 2849 89
imp 2850 89
imp 2800 2851
imp 2852 89
imp 2853 89
imp 2799 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2798 2859
imp 2798 89
imp 2861 1696
imp 2862 89
imp 2860 2863
imp 2864 89
= 313 1872
imp 2866 89
all 2867
imp 2868 89
+ 1877 132
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2869 2875
imp 2876 89
imp 2877 89
imp 1869 2878
imp 2879 89
imp 2880 89
imp 255 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2130 1975
imp 2889 2890
imp 2865 2891
all 2892
= 59 1369
imp 2894 89
all 2895
imp 2896 89
= 1 817
imp 1026 2898
imp 2897 2899
all 2900
imp 2901 89
imp 2589 2902
imp 2903 89
imp 2615 1039
= 1369 0
imp 2906 1039
imp 1507 2633
all 2908
all 2909
imp 2910 1527
imp 2911 89
imp 2912 89
imp 255 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
= 64 1702
imp 2922 89
imp 2921 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2906 89
= 2657 5
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2929 2934
imp 2656 2935
imp 2936 89
imp 2928 2937
imp 2938 89
imp 2939 89
imp 2907 2940
imp 2941 89
imp 2942 89
imp 2905 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2904 2948
imp 2904 89
imp 2950 932
imp 2951 89
imp 2949 2952
imp 2953 89
imp 2234 1344
imp 2955 89
imp 2956 89
imp 255 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
= 1118 1369
imp 2966 89
imp 522 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 322 2972
imp 2973 89
imp 1153 2974
imp 2975 89
imp 2976 2788
imp 2965 2977
imp 2954 2978
all 2979
all 2980
= 1702 0
imp 2982 1039
= 64 1850
imp 2984 89
imp 1538 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2982 89
imp 2991 1551
imp 1411 2992
imp 2993 89
imp 2990 2994
imp 2995 89
imp 2996 89
imp 2983 2997
imp 2998 89
imp 2999 89
imp 1501 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 1500 3005
imp 3006 1569
imp 3007 89
= 1118 1702
imp 3009 89
imp 522 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 322 3015
imp 3016 89
imp 1153 3017
imp 3018 89
imp 3019 2894
imp 1355 3020
imp 3008 3021
all 3022
all 3023
all 3024
spec 1589 611 1639
spec 3025 275 3026
spec 2981 132 3027
spec 2893 117 3028
spec 2787 17 3029
mp 1935 3030 1639
mp 2430 3031 1639
mp 2715 3032 1639
subst 2399 611 2398 2703 3033
= 1 1446
* 17 117
spec 2402 17 2403
refl 452
law 3038
subst 3035 452 3036 3037 3039
subst 2397 452 2398 3034 3040
subst 2395 117 198 1639 3041
mp 227 2394 3042
mp 37 1639 3043
intro 3044
gen 3045
mp 2280 2382 3046
intro 3047
dne 3048
subst 1766 5 1 3049 1639
mp 1550 2277 3050
intro 3051
mp 1417 1639 3052
intro 3053
gen 3054
mp 1564 2198 3055
intro 3056
dne 3057
intro 3058
intro 3059
intro 3060
gen 3061
gen 3062
gen 3063
intro 3064
intro 3065
gen 3066
gen 3067
mp 1612 2191 3068
intro 3069
= 70 275
imp 3071 89
all 3072
imp 1298 1682
imp 1787 3074
imp 1842 932
imp 1844 932
imp 1268 1866
all 3078
all 3079
imp 3080 1287
imp 3081 89
imp 3082 89
imp 255 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 1899
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 1918
imp 3097 89
imp 3098 89
imp 3077 3099
imp 3100 89
imp 3101 89
imp 3076 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 1837 3107
imp 1931 930
imp 3109 89
imp 3108 3110
imp 3111 89
imp 777 1385
all 3113
all 3114
imp 3115 871
imp 3116 89
imp 3117 89
imp 255 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 1830
imp 3112 3127
all 3128
imp 1298 2026
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 2036 1001
imp 994 3135
imp 3136 89
imp 3134 3137
imp 3138 89
imp 3139 89
imp 2291 3140
imp 3141 89
imp 3142 89
imp 1262 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1261 3148
imp 3149 1324
imp 3150 89
imp 882 1978
imp 3151 3152
all 3153
all 3154
spec 1440 132 1639
spec 3155 117 3156
spec 3129 17 3157
spec 3075 5 3158
mp 1571 3159 1639
mp 1355 3160 1639
= 69 275
= 360 611
= 1136 611
imp 3164 89
imp 1135 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 592 3170
imp 3171 89
imp 933 3172
imp 3173 89
imp 1039 196
= 1457 618
imp 3176 89
imp 1455 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 463 3182
imp 3183 89
imp 3175 3184
imp 3185 89
imp 3186 1463
imp 2715 3187
* 275 17
+ 3189 1
= 3190 784
imp 3191 89
imp 2770 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 2766 3197
imp 3198 89
imp 1613 3199
imp 3200 89
imp 2783 109
imp 3201 3202
all 3203
= 1136 817
imp 3205 89
imp 1135 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 592 3211
imp 3212 89
imp 933 3213
imp 3214 89
= 1476 817
imp 3216 89
imp 1135 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 592 3222
imp 3223 89
imp 1475 3224
imp 3225 89
imp 3226 109
imp 3215 3227
all 3228
all 3229
spec 1492 275 1639
spec 3230 17 3231
spec 3204 5 3232
spec 3188 1 3233
mp 3174 3234 1639
+ 70 0
= 3236 275
imp 3237 89
imp 592 3238
imp 3239 89
= 152 618
imp 3241 89
imp 1455 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 463 3247
imp 3248 89
imp 1040 3249
imp 3250 89
imp 1816 3251
imp 3179 3201
all 3253
imp 2080 3215
all 3255
all 3256
spec 1151 275 1639
spec 3257 17 3258
spec 3254 1 3259
spec 3252 0 3260
mp 592 1639 2375
+ 153 0
= 3263 1
= 1 153
= 360 1238
spec 66 17 1639
spec 3266 1 3267
refl 70
law 3269
subst 3265 70 1400 3268 3270
+ 1400 0
add0 1400
law 3273
+ 1 0
= 3263 3275
refl 3236
law 3277
subst 3276 70 1400 3268 3278
subst 3264 3272 1400 3274 3279
subst 3264 1400 70 3271 3280
subst 3264 70 275 1639 3281
mp 3237 3262 3282
intro 3283
mp 3240 3261 3284
mp 1823 3235 3285
refl 5
law 3287
subst 1027 5 1 3286 3288
subst 3163 1 5 3289 1639
mp 3162 1639 3290
intro 3291
gen 3292
mp 3073 3161 3293
intro 3294
dne 3295
intro 3296
intro 3297
intro 3298
gen 3299
gen 3300
gen 3301
gen 3302
gen 3303
mp 1590 3070 3304
intro 3305
mp 1144 1639 1639
intro 3307
intro 3308
mp 1146 1639 3309
intro 3310
dne 3311
imp 2282 89
= 2 117
imp 3314 89
all 3315
imp 3316 89
imp 2284 351
imp 102 3318
spec 215 0 1639
spec 3319 17 3320
spec 102 17 1639
mp 3317 3321 3322
refl 0
law 3324
subst 196 0 17 1639 3325
mp 932 1639 3326
intro 3327
mp 3313 3323 3328
mp 592 3312 3329
= 152 275
imp 3331 89
imp 1455 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 463 3337
imp 3338 89
imp 1040 3339
mp 3338 1639 1639
intro 3341
intro 3342
mp 3340 1639 3343
intro 3344
dne 3345
= 0 117
imp 3347 89
= 2 132
imp 3349 89
all 3350
imp 3351 89
spec 3319 117 3320
spec 102 117 1639
mp 3352 3353 3354
subst 196 0 117 1639 3325
mp 1039 1639 3356
intro 3357
mp 3348 3355 3358
mp 463 3346 3359
imp 2385 192
+ 1446 5
= 3362 275
imp 3363 89
imp 610 3364
imp 3365 89
= 759 611
imp 3367 89
all 3368
imp 3369 89
* 275 132
+ 3371 17
= 3372 611
imp 3373 89
imp 3370 3374
imp 3375 89
* 275 117
+ 3377 1
= 3378 611
imp 3379 89
imp 2770 3380
imp 3381 89
= 132 117
imp 3383 1464
imp 3384 89
imp 3382 3385
imp 3376 3386
= 313 618
imp 3388 89
all 3389
imp 3390 89
* 611 275
+ 3392 117
= 3393 618
imp 3394 89
imp 3391 3395
imp 3396 89
= 7 618
imp 3398 89
all 3399
imp 3400 89
* 611 5
+ 3402 1
= 3403 618
imp 3404 89
imp 3401 3405
imp 3406 89
= 275 5
= 117 1
imp 3409 89
imp 3408 3410
imp 3411 89
imp 3407 3412
imp 3397 3413
all 3414
= 759 784
imp 3416 89
all 3417
imp 3418 89
* 618 611
+ 3420 17
= 3421 784
imp 3422 89
imp 3419 3423
imp 3424 89
= 7 784
imp 3426 89
all 3427
imp 3428 89
* 618 5
+ 3430 1
= 3431 784
imp 3432 89
imp 3429 3433
imp 3434 89
= 611 5
imp 3436 1464
imp 3437 89
imp 3435 3438
imp 3425 3439
all 3440
all 3441
= 759 817
imp 3443 89
all 3444
imp 3445 89
* 784 117
+ 3447 17
= 3448 817
imp 3449 89
imp 3446 3450
imp 3451 89
= 7 817
imp 3453 89
all 3454
imp 3455 89
* 784 5
+ 3457 1
= 3458 817
imp 3459 89
imp 3456 3460
imp 3461 89
imp 3462 1466
imp 3452 3463
all 3464
all 3465
all 3466
= 1447 1369
imp 3468 89
imp 1445 3469
imp 3470 89
= 1457 1369
imp 3472 89
imp 1455 3473
imp 3474 89
imp 3475 1466
imp 3471 3476
all 3477
all 3478
all 3479
all 3480
spec 1473 275 1639
spec 3481 132 3482
spec 3467 117 3483
spec 3442 5 3484
spec 3415 17 3485
spec 3387 1 3486
mp 3366 3487 1639
mp 3334 3488 1639
mp 2385 1639 1639
intro 3490
intro 3491
mp 3361 3489 3492
intro 3493
dne 3494
intro 3495
mp 3331 1639 1639
intro 3497
intro 3498
mp 3333 1639 3499
intro 3500
dne 3501
mp 3331 3496 3502
intro 3503
mp 1455 1639 1639
intro 3505
intro 3506
mp 3333 1639 3507
intro 3508
dne 3509
mp 1455 3504 3510
intro 3511
mp 3334 3512 1639
mp 2385 1639 3513
intro 3514
gen 3515
mp 3336 3360 3516
intro 3517
dne 3518
intro 3519
mp 1137 1639 1639
intro 3521
intro 3522
mp 1139 1639 3523
intro 3524
dne 3525
mp 1137 3520 3526
intro 3527
mp 1135 1639 1639
intro 3529
intro 3530
mp 1139 1639 3531
intro 3532
dne 3533
mp 1135 3528 3534
intro 3535
mp 1140 3536 1639
mp 37 1639 3537
intro 3538
gen 3539
mp 1142 3330 3540
intro 3541
dne 3542
mp 109 1639 3543
intro 3544
mp 1475 1639 1639
intro 3546
intro 3547
mp 1486 1639 3548
intro 3549
dne 3550
mp 932 3551 1639
refl 1
law 3553
subst 1595 1 0 3552 3554
mp 933 1639 1639
intro 3556
intro 3557
mp 1146 1639 3558
intro 3559
dne 3560
mp 932 3561 1639
subst 1463 0 1 3555 3562
mp 109 1639 3563
intro 3564
mp 995 3545 3565
intro 3566
dne 3567
intro 3568
intro 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 1493 3306 3574
intro 3575
= 275 198
imp 3577 89
all 3578
spec 441 132 1639
= 318 402
imp 3581 89
all 3582
imp 3583 89
= 318 312
imp 3585 89
all 3586
imp 3587 89
= 313 5
imp 3589 89
all 3590
imp 3591 89
imp 3592 351
imp 3588 3593
imp 113 351
imp 322 3595
all 3596
spec 130 51 1639
spec 3597 173 3598
spec 3594 132 3599
imp 102 346
spec 180 0 1639
spec 3601 17 3602
mp 3317 3603 3322
mp 3584 3600 3604
mp 1445 1639 1639
intro 3606
intro 3607
mp 1450 1639 3608
intro 3609
dne 3610
mp 1445 3605 3611
mp 2766 3580 3612
= 132 17
imp 1462 89
imp 3614 3615
imp 3616 89
= 313 6
imp 3618 89
all 3619
imp 3620 89
* 198 132
+ 3622 117
= 3623 611
imp 3624 89
imp 3621 3625
imp 3626 89
* 198 17
+ 3628 5
= 3629 611
imp 3630 89
imp 178 3631
imp 3632 89
= 118 275
imp 3634 89
all 3635
imp 3636 89
= 1362 117
imp 3638 89
all 3639
imp 3640 89
= 1690 5
imp 3642 89
all 3643
imp 3644 89
= 8 611
imp 3646 89
all 3647
imp 3648 89
= 275 1
imp 3649 3650
imp 3645 3651
spec 219 132 1639
spec 3652 17 3653
= 759 173
imp 3655 89
all 3656
imp 3657 89
* 6 117
+ 3659 17
= 3660 618
+ 58 132
= 3662 618
imp 3663 467
imp 3661 3664
imp 3658 3665
= 313 402
imp 3667 89
all 3668
imp 3669 89
* 173 5
+ 3671 117
= 3672 784
* 173 1
+ 3674 275
= 3675 784
imp 3676 209
imp 3673 3677
imp 3670 3678
all 3679
= 1788 312
imp 3681 89
all 3682
imp 3683 89
* 402 5
+ 3685 132
= 3686 817
= 681 817
imp 3688 209
imp 3687 3689
imp 3684 3690
all 3691
all 3692
= 663 1369
= 666 1369
imp 3695 209
imp 3694 3696
imp 661 3697
all 3698
all 3699
all 3700
= 663 1702
= 666 1702
imp 3703 209
imp 3702 3704
imp 661 3705
all 3706
all 3707
all 3708
all 3709
spec 675 611 1639
spec 3710 1 3711
spec 3701 5 3712
spec 3693 117 3713
spec 3680 17 3714
spec 3666 132 3715
mp 178 3716 1639
mp 3630 3717 1639
mp 3624 3718 1639
mp 3641 3654 3719
= 1788 173
imp 3721 89
all 3722
imp 3723 89
* 6 275
+ 3725 132
= 3726 618
+ 58 17
= 3728 618
imp 3729 3649
imp 3727 3730
imp 3724 3731
= 2406 402
imp 3733 89
all 3734
imp 3735 89
+ 3671 275
= 3737 784
+ 3674 117
= 3739 784
imp 3740 209
imp 3738 3741
imp 3736 3742
all 3743
= 2737 312
imp 3745 89
all 3746
imp 3747 89
+ 3685 611
= 3749 817
imp 3750 3689
imp 3748 3751
all 3752
all 3753
spec 3701 117 3712
spec 3754 5 3755
spec 3744 132 3756
spec 3732 17 3757
mp 3621 3758 1639
mp 3624 3759 1639
mp 3630 3760 1639
mp 3637 3720 3761
mp 3614 1639 3762
+ 3622 5
= 3623 3764
+ 1 132
= 3766 42
imp 3767 3614
+ 1 275
= 3769 13
imp 3770 3408
all 3771
spec 46 117 1639
spec 3772 5 3773
spec 3768 3622 3774
= 3726 1
= 3660 3728
refl 132
law 3778
subst 1683 132 17 3762 3779
refl 3629
law 3781
subst 3777 17 132 3780 3782
= 1 3660
subst 3784 3629 611 1639 3782
subst 2400 3629 3764 3783 3785
subst 3776 611 3764 3786 1639
mp 3765 3775 3787
mp 1462 3763 3788
intro 3789
intro 3790
mp 3630 1639 1639
intro 3792
intro 3793
mp 3632 1639 3794
intro 3795
dne 3796
mp 3630 3791 3797
intro 3798
mp 178 1639 1639
intro 3800
intro 3801
mp 3632 1639 3802
intro 3803
dne 3804
mp 178 3799 3805
intro 3806
= 759 5
imp 3808 89
all 3809
imp 3810 89
+ 1238 17
= 3812 618
imp 3813 89
imp 3811 3814
imp 3815 89
subst 3816 275 198 1639 1639
mp 3633 3807 3817
intro 3818
mp 3624 1639 1639
intro 3820
intro 3821
mp 3626 1639 3822
intro 3823
dne 3824
mp 3624 3819 3825
intro 3826
mp 3621 1639 1639
intro 3828
intro 3829
mp 3626 1639 3830
intro 3831
dne 3832
mp 3621 3827 3833
intro 3834
= 1788 5
imp 3836 89
all 3837
imp 3838 89
* 1 275
+ 3840 132
= 3841 618
imp 3842 89
imp 3839 3843
imp 3844 89
subst 3845 275 198 1639 1639
mp 3627 3835 3846
mp 3617 1639 3847
intro 3848
gen 3849
mp 3579 3613 3850
intro 3851
dne 3852
intro 3853
intro 3854
gen 3855
gen 3856
gen 3857
gen 3858
gen 3859
gen 3860
mp 1474 3576 3861
intro 3862
imp 259 867
all 3864
all 3865
imp 3866 1199
imp 3867 89
imp 3868 89
imp 255 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 259 1056
all 3878
all 3879
imp 3880 1199
imp 3881 89
imp 3882 89
imp 255 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 1025
spec 1212 17 1639
spec 3892 1 3893
imp 610 1056
all 3895
all 3896
s 3685
= 313 3898
imp 3899 89
all 3900
imp 3901 89
* 1 3898
+ 3903 132
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
imp 3911 89
imp 3897 3912
imp 3913 89
imp 3914 89
imp 255 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
mp 1323 1639 1639
intro 3924
intro 3925
mp 1325 1639 3926
intro 3927
dne 3928
mp 1322 3929 1639
subst 3923 5 0 3930 1639
mp 3877 3894 3931
subst 1595 1 51 3932 3554
spec 92 117 1639
subst 471 51 1 3933 3934
mp 596 1639 3935
intro 3936
mp 1321 1639 1639
intro 3938
intro 3939
mp 1325 1639 3940
intro 3941
dne 3942
mp 1261 3943 1639
imp 3073 89
spec 3072 1 1639
= 1400 611
imp 3947 89
imp 1538 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 1546 1417
imp 1411 3954
imp 3955 89
imp 3953 3956
imp 3957 89
imp 3958 89
imp 1503 3959
imp 3960 89
imp 3961 89
imp 1501 3962
imp 3963 89
imp 1298 1299
imp 3964 3965
imp 1538 1539
imp 2453 3967
all 3968
= 1400 784
imp 3970 89
imp 3091 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
= 1910 17
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 1909 3981
imp 1908 3982
imp 3983 89
imp 3976 3984
imp 3985 89
imp 3986 89
imp 3077 3987
imp 3988 89
imp 3989 89
imp 3076 3990
imp 3991 89
imp 2065 972
imp 3993 89
imp 3994 89
imp 255 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 1750
imp 3992 4004
all 4005
all 4006
imp 2305 1402
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 1082 2527
imp 2035 4013
imp 4014 89
imp 4012 4015
imp 4016 89
imp 4017 89
imp 1368 4018
imp 4019 89
imp 4020 89
imp 2290 4021
imp 4022 89
imp 2215 984
imp 4023 4024
all 4025
all 4026
all 4027
spec 1434 117 1639
spec 4028 132 4029
spec 4007 17 4030
spec 3969 1 4031
spec 3966 5 4032
mp 1317 4033 1639
mp 1355 4034 1639
mp 593 3946 4035
intro 4036
mp 3945 1639 4037
intro 4038
gen 4039
mp 1319 3944 4040
intro 4041
dne 4042
mp 596 1639 4043
intro 4044
mp 1322 3937 4045
intro 4046
dne 4047
intro 4048
intro 4049
gen 4050
gen 4051
gen 4052
gen 4053
mp 1441 3863 4054
intro 4055
* 5 17
= 4057 132
= 1238 275
= 313 1273
imp 4060 89
all 4061
imp 4062 89
+ 1278 132
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 4071 89
imp 1388 4072
imp 4073 89
imp 4074 89
imp 255 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 1507 1718
all 4084
all 4085
imp 4086 1948
imp 4087 89
imp 4088 89
imp 255 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4086 1527
imp 4098 89
imp 4099 89
imp 255 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 109
imp 4097 4109
imp 1701 1866
all 4111
all 4112
= 313 1724
imp 4114 89
all 4115
imp 4116 89
+ 1729 132
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 4125 89
imp 4113 4126
imp 4127 89
imp 4128 89
imp 255 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4113 1738
imp 4138 89
imp 4139 89
imp 255 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 109
imp 4137 4149
all 4150
imp 2245 109
imp 2965 4152
all 4153
all 4154
spec 1360 275 1639
spec 4155 117 4156
spec 4151 1 4157
spec 4110 5 4158
mp 1399 4159 1639
mp 4083 4160 1639
subst 4059 1 5 4161 1639
intro 4162
mp 1401 1639 1639
intro 4164
intro 4165
mp 1403 1639 4166
intro 4167
dne 4168
mp 1401 4163 4169
intro 4170
mp 1399 1639 1639
intro 4172
intro 4173
mp 1403 1639 4174
intro 4175
dne 4176
mp 1399 4171 4177
intro 4178
mp 1404 4179 1639
mp 4058 1639 4180
intro 4181
gen 4182
mp 1406 1639 4183
intro 4184
dne 4185
intro 4186
mp 1419 1639 1639
intro 4188
intro 4189
mp 1421 1639 4190
intro 4191
dne 4192
mp 1419 4187 4193
intro 4194
mp 1407 1639 1639
intro 4196
intro 4197
mp 1421 1639 4198
intro 4199
dne 4200
mp 1407 4195 4201
intro 4202
mp 1422 1639 1639
intro 4204
intro 4205
mp 1424 1639 4206
intro 4207
dne 4208
mp 1422 4203 4209
intro 4210
mp 1368 1639 1639
intro 4212
intro 4213
mp 1424 1639 4214
intro 4215
dne 4216
mp 1368 4211 4217
intro 4218
mp 1425 1639 1639
intro 4220
intro 4221
mp 1427 1639 4222
intro 4223
dne 4224
mp 1425 4219 4225
intro 4226
mp 1367 1639 1639
intro 4228
intro 4229
mp 1427 1639 4230
intro 4231
dne 4232
mp 1367 4227 4233
intro 4234
mp 1428 4235 1639
intro 4236
intro 4237
gen 4238
gen 4239
gen 4240
gen 4241
gen 4242
mp 1435 4056 4243
intro 4244
= 174 1511
imp 4246 89
all 4247
imp 4248 89
imp 4249 1056
all 4250
all 4251
s 657
* 4253 5
s 4254
= 313 4255
imp 4256 89
all 4257
imp 4258 89
* 1 4255
+ 4260 132
= 17 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4259 4266
imp 4267 89
imp 4268 89
imp 4252 4269
imp 4270 89
imp 4271 89
imp 255 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 759 4255
imp 4281 89
all 4282
imp 4283 89
+ 4260 117
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 4252 4293
imp 4294 89
imp 4295 89
imp 255 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 109
imp 4280 4305
all 4306
all 4307
imp 1359 4308
all 4309
= 313 242
imp 4311 89
all 4312
imp 4313 89
+ 247 132
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 89
imp 3866 4323
imp 4324 89
imp 4325 89
imp 255 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 3877 109
imp 4334 4335
all 4336
all 4337
ind 1359
mp 3877 3894 1639
subst 1595 1 51 4340 3554
spec 3892 5 3893
mp 4334 4342 1639
subst 1463 51 1 4341 4343
intro 4344
intro 4345
gen 4346
gen 4347
mp 4338 4339 4348
= 17 2401
imp 4350 89
imp 1298 4351
imp 4352 89
imp 4353 89
all 4354
= 174 1722
imp 4356 89
all 4357
imp 4358 89
imp 4359 953
all 4360
all 4361
s 883
* 4363 5
s 4364
= 759 4365
imp 4366 89
all 4367
imp 4368 89
* 1 4365
+ 4370 117
= 17 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4369 4376
imp 4377 89
imp 4378 89
imp 4362 4379
imp 4380 89
imp 4381 89
imp 255 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
= 5 3840
imp 4391 89
imp 1538 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4390 4397
imp 887 1385
all 4399
all 4400
imp 4401 1226
imp 4402 89
imp 4403 89
imp 255 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
* 1 611
= 5 4413
imp 4414 89
imp 4003 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4412 4420
all 4421
spec 1248 117 1639
spec 4422 17 4423
spec 4398 5 4424
mp 4280 4425 1639
= 17 3840
imp 4427 89
imp 1538 4428
imp 4429 89
imp 4430 89
all 4431
= 313 4365
imp 4433 89
all 4434
imp 4435 89
+ 4370 132
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 89
imp 4362 4445
imp 4446 89
imp 4447 89
imp 255 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
= 174 1870
imp 4457 89
all 4458
imp 4459 89
imp 4460 1385
all 4461
all 4462
s 1511
* 4464 5
s 4465
= 759 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 117
= 17 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
imp 4479 89
imp 4463 4480
imp 4481 89
imp 4482 89
imp 255 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 1749 4415
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4491 4496
imp 887 1718
all 4498
all 4499
imp 4500 1226
imp 4501 89
imp 4502 89
imp 255 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
* 1 618
= 5 4512
imp 4513 89
imp 2215 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4511 4519
all 4520
spec 1248 132 1639
spec 4521 117 4522
spec 4497 5 4523
mp 4456 4524 1639
= 132 1
* 17 611
= 4527 1
mp 4427 1639 1639
intro 4529
intro 4530
mp 4429 1639 4531
intro 4532
dne 4533
subst 1255 17 3840 4534 2378
= 4527 4413
= 1788 1724
imp 4537 89
all 4538
imp 4539 89
+ 1729 275
= 17 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4548 89
imp 1721 4549
imp 4550 89
imp 4551 89
imp 255 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 1749 1463
imp 4560 4561
imp 1897 109
imp 2889 4563
all 4564
spec 4565 5 1639
spec 4562 1 4566
= 117 276
imp 4568 89
imp 1959 4569
mp 1959 1639 1639
intro 4571
intro 4572
mp 4570 1639 4573
intro 4574
dne 4575
mp 1959 4567 4576
mp 1538 1639 1639
intro 4578
intro 4579
mp 4429 1639 4580
intro 4581
dne 4582
mp 1538 4577 4583
refl 276
law 4585
subst 4536 5 1 4584 4586
subst 4528 3840 17 4535 4587
mp 4568 1639 1639
intro 4589
intro 4590
mp 4570 1639 4591
intro 4592
dne 4593
subst 4526 276 17 4588 4594
mp 2385 1639 4595
intro 4596
gen 4597
mp 4432 4525 4598
intro 4599
dne 4600
mp 37 1639 4601
intro 4602
gen 4603
mp 4355 4426 4604
intro 4605
dne 4606
intro 4607
intro 4608
gen 4609
gen 4610
intro 4611
gen 4612
mp 4310 4349 4613
gen 4614
mp 1361 4245 4615
intro 4616
spec 346 0 1639
subst 351 51 1 3933 4618
mp 351 1639 4619
intro 4620
imp 1070 351
imp 777 953
all 4623
all 4624
imp 4625 871
imp 4626 89
imp 4627 89
imp 255 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 351
all 4637
spec 1253 17 1639
= 318 239
imp 4640 89
all 4641
imp 4642 89
imp 1594 351
imp 4643 4644
spec 3597 239 3598
spec 4645 17 4646
spec 107 51 1639
mp 4643 4647 4648
mp 1081 1639 1639
intro 4650
intro 4651
mp 1260 1639 4652
intro 4653
dne 4654
mp 1081 4649 4655
mp 592 4639 4656
spec 4638 5 4657
spec 4622 1 4658
mp 882 4659 1639
mp 351 1639 4660
intro 4661
mp 1322 4621 4662
intro 4663
dne 4664
intro 4665
intro 4666
gen 4667
gen 4668
gen 4669
gen 4670
mp 1331 4617 4671
intro 4672
imp 1237 351
all 4674
imp 1251 4675
all 4676
imp 1210 351
all 4678
ind 1251
imp 3877 1025
spec 1212 5 1639
spec 4681 1 4682
mp 1210 4683 1639
subst 1595 1 51 4684 3554
spec 97 51 1639
subst 351 51 1 4685 4686
intro 4687
gen 4688
mp 4679 4680 4689
= 5 2401
imp 4691 89
imp 1298 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4304 4697
imp 887 953
all 4699
all 4700
imp 4701 1226
imp 4702 89
imp 4703 89
imp 255 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 937 1385
all 4713
all 4714
imp 4715 972
imp 4716 89
imp 4717 89
imp 255 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 4392
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4712 4731
all 4732
spec 1248 17 1639
spec 4733 5 4734
spec 4698 1 4735
mp 1237 4736 1639
mp 1239 1639 1639
intro 4738
intro 4739
mp 1241 1639 4740
intro 4741
dne 4742
subst 1027 5 1238 4743 3288
spec 358 1 1639
spec 357 117 4745
imp 1298 351
spec 4747 1 1639
mp 1070 1639 1639
intro 4749
intro 4750
mp 1241 1639 4751
intro 4752
dne 4753
mp 1070 4748 4754
mp 351 4746 4755
mp 463 4756 1639
subst 351 1238 5 4744 4757
mp 322 1639 4758
intro 4759
gen 4760
mp 1244 4737 4761
intro 4762
dne 4763
intro 4764
gen 4765
intro 4766
gen 4767
mp 4677 4690 4768
intro 4769
gen 4770
mp 1254 4673 4771
intro 4772
imp 4355 89
= 117 3840
imp 4775 89
imp 1538 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
* 657 17
s 4782
= 7 4783
imp 4784 89
all 4785
imp 4786 89
* 1 4783
+ 4788 5
= 117 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
imp 4796 89
all 4797
= 275 267
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 265 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
all 4808
spec 439 5 1639
spec 4809 1 4810
spec 437 117 4811
= 132 4413
imp 4813 89
imp 1749 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
spec 4817 1 1639
= 132 248
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 246 4825
imp 4826 89
= 611 267
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 265 4832
imp 4833 89
= 611 945
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 944 4839
imp 4840 89
imp 4834 4841
imp 1268 4842
all 4843
all 4844
= 174 1273
imp 4846 89
all 4847
imp 4848 89
+ 1278 17
= 132 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4849 4855
imp 4856 89
imp 4857 89
imp 4845 4858
imp 4859 89
imp 4860 89
imp 4827 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
spec 1536 17 1639
* 51 17
s 4868
= 240 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 51
= 117 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
* 279 132
s 4883
= 1043 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 1041
= 275 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
imp 841 4897
imp 937 4898
all 4899
all 4900
imp 4901 4797
imp 4902 89
imp 4903 89
imp 4882 4904
imp 4905 89
spec 4864 5 1639
mp 4882 1639 1639
= 759 1722
imp 4909 89
all 4910
imp 4911 89
= 7 483
imp 4913 89
all 4914
imp 4915 89
* 1 483
+ 4917 5
= 611 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
s 402
* 4926 275
s 4927
= 940 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 938
= 611 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
imp 4925 4941
imp 4912 4942
* 279 611
s 4944
= 1372 4945
imp 4946 89
all 4947
imp 4948 89
* 1 4945
+ 4950 1370
= 618 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4949 4956
imp 4957 89
imp 627 4958
imp 4460 4959
all 4960
spec 4961 5 1639
spec 4943 1 4962
= 1838 1511
imp 4964 89
all 4965
imp 4966 89
= 1986 5
imp 4968 89
all 4969
imp 4970 89
imp 4971 3811
imp 3419 4972
= 313 17
imp 4974 89
all 4975
imp 4976 89
imp 113 3592
imp 4977 4978
all 4979
spec 130 6 1639
spec 4980 611 4981
spec 4973 883 4982
mp 937 4983 1639
spec 107 611 1639
mp 4967 4984 4985
mp 4249 4963 4986
mp 841 4987 1639
intro 4988
intro 4989
gen 4990
gen 4991
mp 4901 1639 4992
mp 4796 4993 1639
intro 4994
mp 4903 4908 4995
intro 4996
mp 4906 4907 4997
intro 4998
mp 4866 4867 4999
intro 5000
mp 1538 1639 5001
* 4253 17
s 5003
= 1170 5004
imp 5005 89
all 5006
imp 5007 89
* 1 5004
+ 5009 1168
= 117 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5008 5015
imp 5016 89
= 313 5004
imp 5018 89
all 5019
imp 5020 89
+ 5009 132
= 117 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
* 4363 117
s 5030
= 1788 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 275
= 132 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
= 7 5031
imp 5045 89
all 5046
imp 5047 89
+ 5036 5
= 132 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5048 5054
imp 5055 89
imp 5056 4526
imp 5044 5057
* 4464 132
s 5059
= 174 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 17
= 275 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
= 7 5060
imp 5074 89
all 5075
imp 5076 89
+ 5065 5
= 275 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
imp 5085 109
imp 5073 5086
all 5087
= 174 483
imp 5089 89
all 5090
imp 5091 89
+ 4917 17
= 611 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
imp 4925 109
imp 5100 5101
all 5102
all 5103
= 618 561
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 559 5109
imp 5110 89
= 618 711
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 710 5116
imp 5117 89
imp 5118 109
imp 5111 5119
all 5120
all 5121
all 5122
spec 724 17 1639
spec 5123 5 5124
spec 5104 312 5125
spec 5088 117 5126
spec 5058 3840 5127
mp 5029 5128 1639
= 1788 657
imp 5130 89
all 5131
imp 5132 89
= 2406 883
imp 5134 89
all 5135
imp 5136 89
* 883 117
s 5138
= 7 5139
imp 5140 89
all 5141
imp 5142 89
* 1 5139
+ 5144 5
= 132 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5143 5150
imp 5151 89
= 854 5031
imp 5153 89
all 5154
imp 5155 89
+ 5036 852
= 132 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5156 5162
imp 5163 89
imp 5152 5164
imp 5137 5165
imp 4249 4898
all 5167
spec 5168 132 1639
spec 5166 1 5169
spec 97 312 1639
mp 5133 5170 5171
mp 4796 5172 1639
mp 5017 5129 5173
mp 4775 5002 5174
intro 5175
mp 4778 4820 5176
intro 5177
mp 4819 1639 5178
intro 5179
gen 5180
mp 4798 4812 5181
intro 5182
dne 5183
intro 5184
mp 1225 1639 1639
intro 5186
intro 5187
mp 1227 1639 5188
intro 5189
dne 5190
mp 1225 5185 5191
intro 5192
mp 890 1639 1639
intro 5194
intro 5195
mp 1227 1639 5196
intro 5197
dne 5198
mp 890 5193 5199
intro 5200
mp 1228 1639 1639
intro 5202
intro 5203
mp 1230 1639 5204
intro 5205
dne 5206
mp 1228 5201 5207
intro 5208
mp 255 1639 1639
intro 5210
intro 5211
mp 1230 1639 5212
intro 5213
dne 5214
mp 255 5209 5215
intro 5216
mp 1231 5217 1639
mp 4781 1639 5218
intro 5219
gen 5220
mp 1233 1639 5221
intro 5222
dne 5223
mp 4774 1639 5224
intro 5225
gen 5226
mp 1236 1639 5227
intro 5228
dne 5229
intro 5230
gen 5231
gen 5232
gen 5233
mp 1249 4773 5234
intro 5235
= 5 51
= 17 51
= 313 4869
imp 5239 89
all 5240
imp 5241 89
+ 4874 132
= 117 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5242 5248
imp 5249 89
= 7 4869
imp 5251 89
all 5252
imp 5253 89
+ 4874 5
= 117 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 3409
imp 5250 5263
* 51 117
s 5265
= 174 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 17
= 132 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
= 7 5266
imp 5280 89
all 5281
imp 5282 89
+ 5271 5
= 132 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 109
imp 5279 5292
all 5293
= 611 561
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 559 5299
imp 5300 89
= 611 711
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 710 5306
imp 5307 89
imp 5308 109
imp 5301 5309
all 5310
all 5311
all 5312
spec 724 5 1639
spec 5313 1 5314
spec 722 0 5315
spec 5294 17 5316
spec 5264 51 5317
mp 1198 5318 1639
mp 255 5319 1639
intro 5320
mp 1198 1639 1639
intro 5322
intro 5323
mp 1200 1639 5324
intro 5325
dne 5326
mp 1198 5321 5327
intro 5328
mp 1186 1639 1639
intro 5330
intro 5331
mp 1200 1639 5332
intro 5333
dne 5334
mp 1186 5329 5335
intro 5336
mp 1201 1639 1639
intro 5338
intro 5339
mp 1203 1639 5340
intro 5341
dne 5342
mp 1201 5337 5343
intro 5344
mp 1203 1639 5212
intro 5346
dne 5347
mp 255 5345 5348
intro 5349
mp 1204 5350 1639
mp 5238 1639 5351
intro 5352
gen 5353
mp 1206 1639 5354
intro 5355
dne 5356
mp 5237 1639 5357
intro 5358
gen 5359
mp 1209 1639 5360
intro 5361
dne 5362
intro 5363
gen 5364
gen 5365
mp 1213 5236 5366
intro 5367
mp 994 1639 1639
mp 995 5369 1639
intro 5370
mp 1003 1639 1639
intro 5372
intro 5373
mp 1005 1639 5374
intro 5375
dne 5376
mp 1003 5371 5377
intro 5378
mp 990 1639 1639
intro 5380
intro 5381
mp 1005 1639 5382
intro 5383
dne 5384
mp 990 5379 5385
intro 5386
mp 1006 1639 1639
intro 5388
intro 5389
mp 1008 1639 5390
intro 5391
dne 5392
mp 1006 5387 5393
intro 5394
mp 1008 1639 3558
intro 5396
dne 5397
mp 933 5395 5398
intro 5399
mp 1009 1639 1639
intro 5401
intro 5402
mp 1011 1639 5403
intro 5404
dne 5405
mp 1009 5400 5406
intro 5407
mp 931 1639 1639
intro 5409
intro 5410
mp 1011 1639 5411
intro 5412
dne 5413
mp 931 5408 5414
intro 5415
mp 1012 5416 1639
intro 5417
intro 5418
intro 5419
gen 5420
gen 5421
gen 5422
gen 5423
mp 1167 5368 5424
intro 5425
= 1118 132
imp 5427 89
imp 522 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 351 5436
spec 1130 5 1639
spec 5437 1 5438
spec 3319 1 3320
spec 102 1 1639
mp 102 5440 5441
subst 196 0 1 1639 3325
mp 196 1639 5443
intro 5444
mp 2284 5442 5445
mp 351 5439 5446
imp 1487 89
all 5448
imp 5449 89
imp 1461 89
all 5451
imp 5452 89
imp 463 5453
imp 5454 89
imp 3175 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
spec 5458 5 1639
= 2704 275
imp 5462 89
imp 1455 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 463 5468
imp 5469 89
imp 1368 5470
imp 5471 89
imp 1140 5472
= 3190 611
imp 5474 89
imp 2770 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 2766 5480
imp 5481 89
imp 1613 5482
imp 5483 89
imp 1461 5484
all 5485
= 1136 618
imp 5487 89
imp 1135 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 592 5493
imp 5494 89
imp 933 5495
imp 5496 89
imp 1666 5497
all 5498
all 5499
spec 1151 117 1639
spec 5500 17 5501
spec 5486 5 5502
spec 5473 1 5503
mp 1122 5504 1639
mp 1147 5461 5505
intro 5506
mp 5460 1639 5507
intro 5508
gen 5509
mp 1124 1639 5510
intro 5511
dne 5512
mp 5450 1639 5513
intro 5514
gen 5515
mp 1127 5447 5516
intro 5517
dne 5518
mp 1160 1639 5519
intro 5520
= 0 0
imp 196 5522
* 5 0
+ 5524 1
= 5525 17
imp 5526 89
imp 339 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 351 5532
imp 5533 89
imp 5523 5534
imp 5535 89
spec 1158 0 1639
intro 3325
mp 5523 1639 5538
spec 2285 1 2286
mp 351 5540 1639
subst 1595 1 0 1639 3554
mp 2283 5541 5542
intro 5543
dne 5544
intro 5545
mp 5533 5539 5546
intro 5547
mp 5536 5537 5548
intro 5549
mp 1160 1639 5550
intro 5551
mp 197 5521 5552
intro 5553
dne 5554
gen 5555
gen 5556
mp 1162 5426 5557
intro 5558
= 318 173
imp 5560 89
all 5561
imp 5562 89
imp 191 351
imp 5563 5564
spec 3597 198 3598
spec 5565 17 5566
spec 3601 1 3602
mp 102 5568 5441
mp 346 5567 5569
mp 522 1639 1639
intro 5571
intro 5572
mp 1121 1639 5573
intro 5574
dne 5575
mp 522 5570 5576
mp 592 2287 5577
mp 2282 5578 2379
intro 5579
dne 5580
intro 5581
mp 933 1639 5582
spec 1141 1 1639
mp 1122 5584 1639
intro 5585
intro 5586
mp 1144 5583 5587
intro 5588
intro 5589
gen 5590
gen 5591
gen 5592
gen 5593
mp 1152 5559 5594
intro 5595
spec 441 1 1639
mp 351 5597 1639
imp 1483 89
all 5599
imp 5600 89
imp 1578 89
all 5602
imp 5603 89
subst 1027 5 198 1639 3288
= 7 173
imp 5606 89
all 5607
imp 5608 89
+ 3674 5
= 5610 132
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
imp 5617 89
all 5618
spec 419 1 1639
spec 418 17 5620
= 7 312
imp 5622 89
all 5623
imp 5624 89
+ 3685 1
= 5626 275
imp 5627 89
imp 5625 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
= 7 657
imp 5637 89
all 5638
imp 5639 89
+ 662 1
= 5641 611
imp 5642 89
imp 5640 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
spec 5649 1 1639
imp 680 5612
imp 5653 89
spec 5631 5 1639
mp 680 1639 1639
mp 5611 5656 1639
intro 5657
mp 5654 5655 5658
intro 5659
mp 5633 5652 5660
intro 5661
mp 5651 1639 5662
intro 5663
gen 5664
mp 5613 1639 5665
intro 5666
dne 5667
intro 5668
mp 5614 1639 1639
intro 5670
intro 5671
mp 5616 1639 5672
intro 5673
dne 5674
mp 5614 5669 5675
intro 5676
mp 5609 1639 1639
intro 5678
intro 5679
mp 5616 1639 5680
intro 5681
dne 5682
mp 5609 5677 5683
intro 5684
mp 5617 5685 1639
mp 5636 1639 5686
intro 5687
gen 5688
mp 5619 5621 5689
intro 5690
dne 5691
subst 5604 198 5 5605 5692
mp 5601 1639 5693
intro 5694
gen 5695
mp 201 5598 5696
intro 5697
dne 5698
intro 5699
gen 5700
gen 5701
mp 1131 5596 5702
intro 5703
imp 1237 89
all 5705
imp 5706 89
imp 1115 5707
all 5708
imp 1210 89
all 5710
imp 5711 89
ind 1115
spec 5710 51 1639
spec 310 1 1639
mp 310 5714 5715
intro 5716
mp 5712 5713 5717
imp 4304 89
all 5719
imp 5720 89
spec 5719 1400 1639
* 117 611
s 5723
+ 5724 1
= 5725 4255
imp 5726 89
all 5727
imp 5728 89
+ 4260 5723
= 17 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5729 5735
imp 5736 89
imp 5737 89
imp 4252 5738
imp 5739 89
imp 5740 89
imp 255 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 1070 5749
* 117 618
s 5751
+ 5752 1
= 5753 896
imp 5754 89
all 5755
imp 5756 89
+ 901 5751
= 17 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5757 5763
imp 5764 89
imp 5765 89
imp 4701 5766
imp 5767 89
imp 5768 89
imp 255 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 4636 5777
all 5778
spec 924 17 1639
spec 5779 5 5780
spec 5750 1 5781
mp 882 5782 1639
mp 921 5722 5783
intro 5784
mp 5721 1639 5785
intro 5786
gen 5787
mp 1114 1639 5788
intro 5789
dne 5790
intro 5791
gen 5792
mp 5709 5718 5793
gen 5794
mp 1117 5704 5795
intro 5796
imp 1601 89
= 25 51
imp 5799 89
all 5800
imp 5801 89
imp 5802 5522
imp 932 5522
imp 3877 985
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
= 70 5
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 995 5814
imp 1024 5815
imp 5816 89
imp 5809 5817
imp 5818 89
imp 5819 89
imp 5804 5820
imp 5821 89
imp 5822 89
imp 5803 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 1601 5828
imp 5798 5522
imp 5830 89
imp 5829 5831
imp 5832 89
spec 1108 0 1639
mp 1601 1639 1639
intro 5835
dne 5836
intro 5837
mp 5829 1639 5838
mp 5830 5839 5538
intro 5840
mp 5833 5834 5841
intro 5842
mp 1110 1639 5843
intro 5844
imp 1101 89
all 5846
spec 1019 1 1639
spec 1018 5 5848
imp 983 1300
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 1309
imp 5855 89
imp 5856 89
imp 1613 5857
imp 5858 89
imp 5859 89
imp 931 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 1261 5865
imp 1322 196
imp 5867 89
imp 5866 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
spec 5871 1 1639
intro 1639
mp 1102 1639 5875
mp 1033 1639 1639
intro 5877
dne 5878
intro 5879
mp 1104 5876 5880
intro 5881
mp 1107 5874 5882
intro 5883
mp 5873 1639 5884
intro 5885
gen 5886
mp 5847 5849 5887
intro 5888
dne 5889
mp 1110 1639 5890
intro 5891
mp 5798 5845 5892
intro 5893
dne 5894
gen 5895
gen 5896
mp 1112 5797 5897
intro 5898
imp 1366 930
imp 4726 985
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 995 1551
imp 1411 5906
imp 5907 89
imp 5905 5908
imp 5909 89
imp 5910 89
imp 933 5911
imp 5912 89
imp 5913 89
imp 5900 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
spec 1019 5 1639
spec 5922 1 5923
imp 4726 1072
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 1082 1551
imp 1411 5930
imp 5931 89
imp 5929 5932
imp 5933 89
imp 5934 89
imp 1040 5935
imp 5936 89
imp 5937 89
imp 5900 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 1694 930
imp 4003 1300
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 1306 1767
imp 1760 5953
imp 5954 89
imp 5952 5955
imp 5956 89
imp 5957 89
imp 1613 5958
imp 5959 89
imp 5960 89
imp 5947 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 1399 1072
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 5932
imp 5975 89
imp 5976 89
imp 1368 5977
imp 5978 89
imp 5979 89
imp 1367 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
spec 5967 5 1639
spec 5983 1 1639
mp 1012 5987 1639
intro 5988
mp 5985 5986 5989
intro 5990
mp 5969 1639 5991
intro 5992
gen 5993
mp 1014 1639 5994
intro 5995
dne 5996
mp 5946 1639 5997
intro 5998
gen 5999
mp 1017 5924 6000
intro 6001
dne 6002
gen 6003
gen 6004
mp 1020 5899 6005
intro 6006
imp 339 5922
all 6008
all 6009
= 7 6
imp 6011 89
all 6012
imp 6013 89
imp 5609 5922
imp 4003 985
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 995 1767
imp 1760 6021
imp 6022 89
imp 6020 6023
imp 6024 89
imp 6025 89
imp 933 6026
imp 6027 89
imp 6028 89
imp 5947 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 339 6037
all 6038
spec 6039 198 1639
spec 6015 1 6040
spec 97 198 1639
mp 6014 6041 6042
gen 6043
intro 6044
all 6015
imp 6009 6046
all 6047
= 7 0
imp 6049 89
all 6050
imp 6051 89
imp 6052 1018
all 6053
ind 6009
spec 186 1 1639
imp 102 191
imp 259 6057
= 759 17
imp 6059 89
all 6060
imp 6061 89
imp 113 3811
imp 6062 6063
all 6064
spec 130 198 1639
spec 6065 0 6066
spec 6058 1 6067
mp 6052 6068 1639
mp 102 6069 5441
mp 185 6056 6070
intro 6071
dne 6072
intro 6073
gen 6074
mp 6054 6055 6075
imp 1037 89
imp 929 5522
imp 930 5522
imp 259 953
all 6080
all 6081
imp 6082 1199
imp 6083 89
imp 6084 89
imp 255 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
= 64 17
imp 6094 89
imp 6093 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 1602 1001
imp 994 6101
imp 6102 89
imp 6100 6103
imp 6104 89
imp 6105 89
imp 6079 6106
imp 6107 89
imp 6108 89
imp 6078 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
spec 5920 0 1639
imp 1037 5522
= 64 5
imp 6117 89
imp 3891 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 197 1087
imp 1081 6124
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6128 89
imp 5523 6129
imp 6130 89
imp 6131 89
imp 6116 6132
imp 6133 89
spec 6112 1 1639
mp 6116 1639 5538
imp 3866 299
imp 6137 89
imp 6138 89
imp 255 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 56 89
imp 6147 6148
imp 6149 89
spec 6121 51 1639
spec 310 17 1639
mp 6147 1639 6152
spec 56 1 1639
mp 56 6153 6154
intro 6155
mp 6150 6151 6156
intro 6157
mp 6123 1639 6158
intro 5875
mp 6125 6159 6160
intro 6161
mp 6128 5539 6162
intro 6163
mp 6131 6136 6164
intro 6165
mp 6134 6135 6166
intro 6167
mp 6114 6115 6168
intro 6169
mp 5922 1639 6170
intro 6171
imp 4003 1072
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 1082 1767
imp 1760 6178
imp 6179 89
imp 6177 6180
imp 6181 89
imp 6182 89
imp 1040 6183
imp 6184 89
imp 6185 89
imp 5947 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 2215 985
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 995 1915
imp 1908 6200
imp 6201 89
imp 6199 6202
imp 6203 89
imp 6204 89
imp 933 6205
imp 6206 89
imp 6207 89
imp 2200 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 522 6216
spec 6217 1 1639
+ 242 1
= 6219 17
imp 6220 89
all 6221
imp 6222 89
= 7 242
imp 6224 89
all 6225
imp 6226 89
= 174 4869
imp 6228 89
all 6229
imp 6230 89
+ 4869 1
= 6232 5
imp 6233 89
all 6234
imp 6235 89
imp 6236 191
imp 6231 6237
s 55
spec 6065 6239 6066
spec 6238 5 6240
= 198 6239
= 6 1
imp 6243 191
spec 115 198 1639
spec 6244 6239 6245
= 1 242
= 242 1
+ 1 51
spec 15 1 1639
spec 14 51 6250
+ 5 51
= 1 6252
= 6252 1
s 3275
+ 5 0
s 6256
= 6257 198
add0 1
law 6259
refl 6255
law 6261
subst 6258 3275 1 6260 6262
addS 1 0
law 6264
subst 6254 6255 198 6263 6265
refl 6249
law 6267
subst 6253 6249 198 6266 6268
= 242 198
refl 6239
law 6271
subst 6270 55 1 6154 6272
subst 6248 198 6249 6269 6273
subst 6248 6249 318 6251 6274
subst 6247 6239 318 6275 6272
subst 6243 6249 318 6251 6269
subst 6243 318 6239 6276 6277
mp 6242 6246 6278
mp 6227 6241 6279
= 1457 17
imp 6281 89
all 6282
imp 6283 89
= 6219 1456
imp 6285 89
all 6286
imp 6287 89
= 6232 3189
imp 6289 89
all 6290
imp 6291 89
= 3190 5
imp 6293 89
all 6294
imp 6295 89
imp 6296 6236
imp 6292 6297
+ 5266 1
= 6299 17
imp 6300 89
all 6301
imp 6302 89
= 6299 5
imp 6304 89
all 6305
imp 6306 89
imp 113 6307
imp 6303 6308
all 6309
spec 130 6239 1639
spec 6310 360 6311
spec 6298 5 6312
= 6232 2771
imp 6314 89
all 6315
imp 6316 89
imp 113 6317
imp 322 6318
imp 1411 6319
= 6232 3402
imp 6321 89
all 6322
imp 6323 89
imp 113 6324
imp 322 6325
imp 1760 6326
all 6327
= 6232 153
imp 6329 89
all 6330
imp 6331 89
imp 113 6332
imp 322 6333
imp 1081 6334
all 6335
all 6336
spec 334 51 1639
spec 6337 117 6338
spec 6328 1 6339
spec 6320 1 6340
imp 929 89
= 1362 5
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6347 1455
spec 341 117 1639
spec 6348 51 6349
mp 6342 6350 1639
mp 994 6341 6351
= 996 0
mul0 117
law 6354
subst 6353 0 1 5542 6355
= 1 1456
refl 360
law 6358
subst 6357 360 5 1639 6359
subst 1463 360 0 6356 6360
mp 930 1639 6361
intro 6362
mp 196 6363 5443
intro 6364
mp 2284 5442 6365
mp 351 6352 6366
spec 97 1 1639
mp 97 6367 6368
mp 6288 6313 6369
= 1456 1
imp 6371 6296
spec 115 360 1639
spec 6372 5 6373
mp 1083 6374 1639
mp 6284 6370 6375
mp 6223 6280 6376
mp 339 6218 6377
imp 2215 1300
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 1306 1915
imp 1908 6384
imp 6385 89
imp 6383 6386
imp 6387 89
imp 6388 89
imp 1613 6389
imp 6390 89
imp 6391 89
imp 2200 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 1502 930
imp 2245 1540
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 1546 2042
imp 2035 6407
imp 6408 89
imp 6406 6409
imp 6410 89
imp 6411 89
imp 6401 6412
imp 6413 89
imp 6414 89
imp 2231 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 2546 930
imp 1696 930
imp 2687 1751
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 1761 2845
imp 2589 6431
imp 6432 89
imp 6430 6433
imp 6434 89
imp 6435 89
imp 6425 6436
imp 6437 89
imp 6438 89
imp 6424 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
= 402 0
imp 1990 6448
imp 1502 6448
imp 4460 2010
all 6451
all 6452
imp 6453 4480
imp 6454 89
imp 6455 89
imp 255 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 1540
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 6409
imp 6470 89
imp 6471 89
imp 6450 6472
imp 6473 89
imp 6474 89
imp 6449 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
spec 6445 173 1639
= 173 0
imp 1842 6482
imp 1263 6482
imp 4359 1866
all 6485
all 6486
imp 6487 4379
imp 6488 89
imp 6489 89
imp 255 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
= 1400 275
imp 6499 89
imp 6498 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 1306 3981
imp 1908 6506
imp 6507 89
imp 6505 6508
imp 6509 89
imp 6510 89
imp 6484 6511
imp 6512 89
imp 6513 89
imp 6483 6514
imp 6515 89
spec 6478 5 1639
mp 1842 1639 1639
intro 6518
dne 6519
intro 6520
mp 6483 1639 6521
mp 1263 1639 1639
intro 6523
dne 6524
intro 6525
mp 6484 1639 6526
imp 4249 1718
all 6528
all 6529
* 117 817
s 6531
+ 6532 1
= 6533 4255
imp 6534 89
all 6535
imp 6536 89
+ 4260 6531
= 17 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6537 6543
imp 6544 89
imp 6545 89
imp 6530 6546
imp 6547 89
imp 6548 89
imp 255 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
* 4413 5
= 6558 132
imp 6559 89
imp 6557 6560
imp 6561 89
spec 6503 4413 1639
* 117 1369
s 6564
+ 6565 1
= 6566 4365
imp 6567 89
all 6568
imp 6569 89
+ 4370 6564
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 89
imp 6487 6579
imp 6580 89
imp 6581 89
imp 255 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 3091 6590
imp 777 2010
all 6592
all 6593
imp 6594 871
imp 6595 89
imp 6596 89
imp 255 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 887 2010
all 6606
all 6607
* 117 1702
s 6609
+ 6610 1
= 6611 896
imp 6612 89
all 6613
imp 6614 89
+ 901 6609
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 89
imp 6608 6624
imp 6625 89
imp 6626 89
imp 255 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6605 6635
all 6636
spec 924 611 1639
spec 6637 17 6638
spec 6591 1 6639
mp 4003 6640 1639
mp 6557 1639 6641
* 852 17
= 6643 1
* 611 64
* 618 4057
= 6646 1
* 611 117
= 6646 1910
refl 6645
law 6650
subst 6649 64 117 1639 6651
subst 6647 6648 132 1639 6652
* 1 1168
= 1 6646
* 1 3402
* 618 17
* 5 6657
= 6658 59
= 1910 4512
spec 66 611 1639
spec 6660 5 6661
refl 6656
law 6663
subst 6659 3402 1168 6662 6664
* 852 1
* 5 1910
= 6666 6667
spec 86 1 1639
spec 85 611 6669
spec 6668 5 6670
* 1762 5
* 3430 17
= 6673 1400
spec 6660 1 6661
refl 6672
law 6676
subst 6674 1762 4413 6675 6677
= 1 6673
* 3430 1
* 618 59
= 6680 6681
* 3457 1
* 784 59
= 6683 6684
all 6685
spec 86 611 1639
spec 6686 1 6687
spec 6682 5 6688
subst 6679 6672 6645 6689 6677
subst 6647 6672 6558 6678 6690
subst 6647 6558 6656 6671 6691
subst 6647 6656 6654 6665 6692
subst 6655 6645 6654 6693 6651
subst 6644 6656 6654 6665 6671
subst 6644 6654 6645 6694 6695
subst 6644 6645 132 6653 6696
mp 6559 6642 6697
intro 6698
mp 6562 6563 6699
intro 6700
mp 6505 1639 6701
mp 1908 1639 1639
= 1910 0
refl 117
law 6705
subst 1494 117 0 1639 6706
mul0 611
law 6708
subst 6704 0 117 6707 6709
* 618 132
= 1 6711
refl 6648
law 6713
subst 6712 6648 132 1639 6714
subst 3650 6648 0 6710 6715
mp 1263 1639 6716
intro 6717
mp 1082 6703 6718
intro 6719
intro 6720
mp 6507 6702 6721
intro 6722
mp 6510 6527 6723
intro 6724
mp 6513 6522 6725
intro 6726
mp 6516 6517 6727
intro 6728
mp 6480 6481 6729
intro 6730
intro 6731
mp 984 1639 1639
intro 6733
intro 6734
mp 6016 1639 6735
intro 6736
dne 6737
mp 984 6732 6738
intro 6739
mp 4003 1639 1639
intro 6741
intro 6742
mp 6016 1639 6743
intro 6744
dne 6745
mp 4003 6740 6746
intro 6747
mp 6017 6748 1639
mp 6447 1639 6749
intro 6750
gen 6751
mp 6019 1639 6752
intro 6753
dne 6754
intro 6755
mp 6022 1639 1639
intro 6757
intro 6758
mp 6024 1639 6759
intro 6760
dne 6761
mp 6022 6756 6762
intro 6763
mp 6020 1639 1639
intro 6765
intro 6766
mp 6024 1639 6767
intro 6768
dne 6769
mp 6020 6764 6770
intro 6771
mp 6025 1639 1639
intro 6773
intro 6774
mp 6027 1639 6775
intro 6776
dne 6777
mp 6025 6772 6778
intro 6779
mp 6027 1639 3558
intro 6781
dne 6782
mp 933 6780 6783
intro 6784
mp 6028 1639 1639
intro 6786
intro 6787
mp 6030 1639 6788
intro 6789
dne 6790
mp 6028 6785 6791
intro 6792
mp 5947 1639 1639
intro 6794
intro 6795
mp 6030 1639 6796
intro 6797
dne 6798
mp 5947 6793 6799
intro 6800
mp 6031 6801 1639
mp 6423 1639 6802
intro 6803
gen 6804
mp 6033 1639 6805
intro 6806
dne 6807
mp 6400 1639 6808
intro 6809
gen 6810
mp 6036 6378 6811
intro 6812
dne 6813
mp 6194 1639 6814
intro 6815
gen 6816
mp 1085 1639 6817
intro 6818
dne 6819
mp 5922 1639 6820
intro 6821
mp 1087 6172 6822
intro 6823
dne 6824
mp 5922 1639 6825
intro 6826
mp 196 1639 1639
intro 6828
dne 6829
intro 6830
intro 6831
mp 6125 6159 6832
intro 6833
mp 6128 5539 6834
intro 6835
mp 6131 6136 6836
intro 6837
mp 6134 6135 6838
intro 6839
mp 6114 6115 6840
intro 6841
mp 5922 1639 6842
intro 6843
mp 197 6827 6844
intro 6845
dne 6846
mp 5922 1639 6847
intro 6848
= 240 51
imp 6850 89
all 6851
imp 6852 89
spec 186 51 1639
imp 729 1594
imp 994 6855
imp 113 1594
imp 1024 6857
all 6858
spec 130 239 1639
spec 6859 17 6860
spec 6856 51 6861
mp 1081 6862 1639
mp 1037 6863 1639
mp 6853 6854 6864
intro 6865
dne 6866
intro 6867
intro 6868
mp 6125 6159 6869
intro 6870
mp 6128 5539 6871
intro 6872
mp 6131 6136 6873
intro 6874
mp 6134 6135 6875
intro 6876
mp 6114 6115 6877
intro 6878
mp 5922 1639 6879
intro 6880
mp 6077 6849 6881
intro 6882
dne 6883
intro 6884
imp 1135 6216
spec 6886 1 1639
imp 126 191
imp 834 6888
spec 6065 5 6066
spec 6889 17 6890
mp 339 6891 1639
= 759 6
imp 6893 89
all 6894
imp 6895 89
imp 6896 126
spec 237 5 1639
spec 6897 17 6898
mp 680 6899 1639
mp 478 6892 6900
mp 522 6887 6901
intro 6902
gen 6903
mp 6039 6885 6904
intro 6905
gen 6906
intro 6907
gen 6908
mp 6048 6076 6909
mp 6010 6045 6910
gen 6911
mp 1020 6007 6912
intro 6913
* 132 611
s 6915
+ 6916 1
= 6917 4255
imp 6918 89
all 6919
imp 6920 89
+ 4260 6915
= 17 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6921 6927
imp 6928 89
imp 6929 89
imp 4252 6930
imp 6931 89
imp 6932 89
imp 255 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
* 275 618
s 6942
+ 6943 1
= 6944 4365
imp 6945 89
all 6946
imp 6947 89
+ 4370 6942
= 17 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
imp 6956 89
imp 4362 6957
imp 6958 89
imp 6959 89
imp 255 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
= 7 480
imp 6969 89
all 6970
imp 6971 89
* 1 480
+ 6973 5
= 611 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
imp 6981 274
imp 4359 6982
all 6983
all 6984
imp 6985 89
imp 6956 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 627 274
imp 4460 6994
all 6995
all 6996
imp 6997 89
imp 4479 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
* 17 132
= 817 786
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 783 7012
imp 7013 89
imp 7014 274
imp 777 7015
all 7016
all 7017
imp 7018 89
imp 773 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
all 7027
all 7028
spec 809 5 1639
spec 7029 1 7030
spec 807 402 7031
spec 7006 7007 7032
* 611 784
s 7034
+ 7035 1
= 7036 4466
imp 7037 89
all 7038
imp 7039 89
+ 4471 7034
= 17 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7040 7046
imp 7047 89
imp 7048 89
imp 4463 7049
imp 7050 89
imp 7051 89
imp 255 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
= 174 2488
imp 7061 89
all 7062
imp 7063 89
imp 7064 1718
all 7065
all 7066
* 618 817
s 7068
+ 7069 1
s 1722
* 7071 5
s 7072
= 7070 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 7068
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
imp 7086 89
imp 7067 7087
imp 7088 89
imp 7089 89
imp 255 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
= 117 248
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 246 7103
imp 7104 89
= 275 1377
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 1376 7110
imp 7111 89
imp 4805 7112
imp 4460 7113
all 7114
all 7115
= 117 7041
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7040 7121
imp 7122 89
imp 7123 89
imp 7116 7124
imp 7125 89
imp 7126 89
imp 7105 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
spec 7096 5 1639
spec 7130 1 1639
= 240 5266
imp 7135 89
all 7136
imp 7137 89
+ 5271 51
= 132 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
= 318 883
imp 7147 89
all 7148
imp 7149 89
= 318 1511
imp 7151 89
all 7152
imp 7153 89
* 51 132
s 7155
= 7 7156
imp 7157 89
all 7158
imp 7159 89
* 1 7156
+ 7161 5
= 275 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7160 7167
imp 7168 89
imp 7169 5262
imp 7154 7170
spec 6984 0 1639
spec 7171 51 7172
spec 346 275 1639
mp 7150 7173 7174
mp 7146 7175 1639
mp 255 1639 7176
= 5 618
imp 7178 89
* 279 275
s 7180
= 940 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 938
= 611 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
+ 279 1
= 7195 1722
imp 7196 89
all 7197
imp 7198 89
+ 4926 1
= 7200 1870
imp 7201 89
all 7202
imp 7203 89
* 4926 611
s 7205
= 7 7206
imp 7207 89
all 7208
imp 7209 89
* 1 7206
+ 7211 5
= 618 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7210 7217
imp 7218 89
* 4926 132
s 7220
= 7 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 5
= 275 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
imp 7219 7234
imp 7204 7235
* 1 784
imp 793 6981
imp 7064 7238
all 7239
spec 7240 6 1639
spec 7236 7237 7241
= 7200 6
imp 7243 89
all 7244
imp 7245 89
imp 3811 7246
spec 180 6 1639
spec 7247 618 7248
mp 1268 7249 1639
mp 7199 7242 7250
* 402 611
s 7252
= 7 7253
imp 7254 89
all 7255
imp 7256 89
* 1 7253
+ 7258 5
= 618 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
= 1372 7206
imp 7267 89
all 7268
imp 7269 89
+ 7211 1370
= 618 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7270 7276
imp 7277 89
imp 7266 7278
imp 3446 7279
* 279 618
s 7281
= 1705 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 1703
= 784 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
imp 793 7295
imp 1701 7296
all 7297
spec 7298 5 1639
spec 7280 1 7299
mp 1268 7300 1639
all 7240
= 174 2808
imp 7303 89
all 7304
imp 7305 89
imp 7306 827
all 7307
all 7308
= 759 1870
imp 7310 89
all 7311
imp 7312 89
imp 718 7266
imp 7313 7314
imp 7309 7315
s 1850
= 174 7317
imp 7318 89
all 7319
imp 7320 89
* 173 817
s 7322
= 7 7323
imp 7324 89
all 7325
imp 7326 89
* 1 7323
+ 7328 5
= 1369 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7327 7334
imp 7335 89
imp 7336 793
imp 7321 7337
all 7338
all 7339
imp 6981 793
imp 7064 7341
imp 7340 7342
all 7343
* 173 1369
s 7345
= 7 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 5
= 1702 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
imp 7359 826
imp 610 7360
all 7361
all 7362
imp 627 826
imp 834 7364
imp 7363 7365
all 7366
all 7367
* 173 1702
s 7369
= 7 7370
imp 7371 89
all 7372
imp 7373 89
* 1 7370
+ 7375 5
= 1850 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7374 7381
imp 7382 89
= 1369 620
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 617 7388
imp 7389 89
imp 7383 7390
imp 610 7391
all 7392
all 7393
= 784 737
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 735 7399
imp 7400 89
imp 7401 7336
imp 834 7402
imp 7394 7403
all 7404
all 7405
all 7406
* 173 1850
s 7408
= 7 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 5
= 1994 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
imp 7422 627
imp 610 7423
all 7424
all 7425
imp 841 7359
imp 834 7427
imp 7426 7428
all 7429
all 7430
all 7431
all 7432
= 2548 819
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 816 7438
imp 7439 89
imp 7440 627
imp 610 7441
all 7442
all 7443
= 1850 620
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 617 7449
imp 7450 89
imp 841 7451
imp 834 7452
imp 7444 7453
all 7454
all 7455
all 7456
all 7457
all 7458
spec 850 275 1639
spec 7459 132 7460
spec 7433 117 7461
spec 7407 17 7462
spec 7368 1511 7463
spec 7344 5 7464
spec 7316 1 7465
mp 7302 7466 1639
mp 4359 7467 1639
mp 274 7468 1639
mp 6981 7301 7469
mp 7194 7251 7470
intro 7471
= 25 784
imp 7473 89
all 7474
imp 7475 89
imp 1464 3811
imp 126 7477
spec 215 5 1639
spec 7478 618 7479
spec 6897 618 6898
mp 4359 7481 1639
mp 7476 7480 7482
mp 7179 7483 1639
mp 1268 7472 7484
mp 952 1639 7485
intro 7486
* 17 1369
s 7488
+ 7489 1
s 6
* 7491 132
s 7492
= 7490 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 7488
= 275 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
subst 1027 5 618 1639 3288
s 1870
* 7508 132
s 7509
= 1372 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 1370
= 275 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
* 1722 117
s 7524
= 7 7525
imp 7526 89
all 7527
imp 7528 89
* 1 7525
+ 7530 5
= 132 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7529 7536
imp 7537 89
= 2737 7525
imp 7539 89
all 7540
imp 7541 89
+ 7530 618
= 132 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7542 7548
imp 7549 89
+ 1722 1
* 1870 132
s 7552
= 7551 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 784
= 275 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
= 7 7553
imp 7567 89
all 7568
imp 7569 89
+ 7558 5
= 275 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 2400
imp 7566 7579
* 2488 275
s 7581
= 174 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 17
= 611 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
= 7 7582
imp 7596 89
all 7597
imp 7598 89
+ 7587 5
= 611 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
imp 7607 109
imp 7595 7608
all 7609
= 174 7253
imp 7611 89
all 7612
imp 7613 89
+ 7258 17
= 618 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7614 7620
imp 7621 89
imp 7266 109
imp 7622 7623
all 7624
all 7625
= 784 561
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 559 7631
imp 7632 89
= 784 711
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 710 7638
imp 7639 89
imp 7640 109
imp 7633 7641
all 7642
all 7643
all 7644
spec 724 117 1639
spec 7645 17 7646
spec 7626 618 7647
spec 7610 611 7648
spec 7580 1 7649
* 1722 275
s 7651
= 2737 7652
imp 7653 89
all 7654
imp 7655 89
* 1 7652
+ 7657 618
= 611 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7656 7663
imp 7664 89
= 7551 1722
imp 7666 89
all 7667
imp 7668 89
+ 1870 1
= 7670 1870
imp 7671 89
all 7672
imp 7673 89
* 1870 611
s 7675
= 7 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 5
= 618 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
imp 7689 7578
imp 7674 7690
spec 7240 618 1639
spec 7691 611 7692
spec 97 1511 1639
mp 7669 7693 7694
mp 7665 7695 1639
mp 7550 7650 7696
= 174 524
imp 7698 89
all 7699
imp 7700 89
* 1 524
+ 7702 17
= 275 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7701 7708
imp 7709 89
subst 7710 5 618 1639 1639
mp 7538 7697 7711
subst 7523 611 1 7712 1639
subst 7506 618 5 7507 7713
mp 952 1639 7714
intro 7715
mp 7179 7487 7716
intro 7717
dne 7718
intro 7719
intro 7720
gen 7721
gen 7722
mp 4362 1639 7723
mp 6956 7724 1639
intro 7725
mp 6959 7177 7726
intro 7727
mp 6962 7134 7728
intro 7729
mp 7132 7133 7730
intro 7731
intro 7732
mp 6985 1639 1639
intro 7734
intro 7735
mp 6987 1639 7736
intro 7737
dne 7738
mp 6985 7733 7739
intro 7740
mp 6956 1639 1639
intro 7742
intro 7743
mp 6987 1639 7744
intro 7745
dne 7746
mp 6956 7741 7747
intro 7748
mp 6988 7749 1639
mp 7098 1639 7750
intro 7751
gen 7752
mp 6990 1639 7753
intro 7754
dne 7755
mp 7060 1639 7756
intro 7757
gen 7758
mp 6993 7033 7759
intro 7760
dne 7761
intro 7762
mp 773 1639 1639
intro 7764
intro 7765
mp 872 1639 7766
intro 7767
dne 7768
mp 773 7763 7769
intro 7770
mp 870 1639 1639
intro 7772
intro 7773
mp 872 1639 7774
intro 7775
dne 7776
mp 870 7771 7777
intro 7778
mp 873 1639 1639
intro 7780
intro 7781
mp 875 1639 7782
intro 7783
dne 7784
mp 873 7779 7785
intro 7786
mp 875 1639 5212
intro 7788
dne 7789
mp 255 7787 7790
intro 7791
mp 876 7792 1639
mp 6968 1639 7793
intro 7794
gen 7795
mp 878 1639 7796
intro 7797
dne 7798
mp 6941 1639 7799
intro 7800
gen 7801
mp 881 1639 7802
intro 7803
dne 7804
intro 7805
gen 7806
gen 7807
gen 7808
mp 925 6914 7809
intro 7810
* 402 618
s 7812
= 7 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 5
= 784 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
imp 7826 89
all 7827
imp 826 89
all 7829
imp 7830 89
= 1369 267
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 265 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
all 7841
spec 439 611 1639
spec 7842 275 7843
spec 7831 5 7844
= 174 7813
imp 7846 89
all 7847
imp 7848 89
+ 7818 17
= 784 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7849 7855
imp 7856 89
* 312 784
s 7858
= 7 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 5
= 817 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
* 312 611
s 7873
= 174 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 17
= 618 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
= 7 7874
imp 7888 89
all 7889
imp 7890 89
+ 7879 5
= 618 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
imp 7899 109
imp 7887 7900
* 657 618
s 7902
= 174 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 17
= 784 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
= 7 7903
imp 7917 89
all 7918
imp 7919 89
+ 7908 5
= 784 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7920 7926
imp 7927 89
imp 7928 109
imp 7916 7929
all 7930
* 402 784
s 7932
= 174 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 17
= 817 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
= 7 7933
imp 7947 89
all 7948
imp 7949 89
+ 7938 5
= 817 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7950 7956
imp 7957 89
imp 7958 109
imp 7946 7959
all 7960
all 7961
= 1369 561
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 559 7967
imp 7968 89
= 1369 711
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 710 7974
imp 7975 89
imp 7976 109
imp 7969 7977
all 7978
all 7979
all 7980
spec 724 275 1639
spec 7981 132 7982
spec 7962 17 7983
spec 7931 1 7984
spec 7901 5 7985
= 759 132
imp 7987 89
all 7988
imp 7989 89
= 313 275
imp 7991 89
all 7992
imp 7993 89
imp 7872 7899
imp 7994 7995
imp 777 7337
all 7997
spec 7998 17 1639
spec 7996 1 7999
mp 7990 8000 1639
mp 7826 8001 1639
mp 4925 7986 8002
mp 5100 8003 1639
subst 7872 1 5 8004 1639
mp 7857 1639 8005
intro 8006
gen 8007
mp 7828 7845 8008
intro 8009
dne 8010
intro 8011
intro 8012
intro 8013
gen 8014
gen 8015
gen 8016
gen 8017
gen 8018
gen 8019
gen 8020
mp 851 7811 8021
intro 8022
imp 467 387
imp 351 8024
all 8025
+ 275 17
+ 8027 1
= 8028 5
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
imp 8035 89
imp 351 8036
imp 8037 89
imp 8038 89
all 8039
+ 611 117
+ 8041 1
= 8042 5
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 390 8047
imp 8048 89
imp 8049 89
imp 351 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
spec 400 118 1639
spec 8055 5 8056
imp 826 274
imp 937 8058
all 8059
all 8060
imp 8061 89
imp 1343 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 793 744
imp 777 8071
all 8072
all 8073
imp 8074 89
all 8075
= 8 275
imp 8077 89
all 8078
imp 8079 89
imp 8080 387
imp 351 8081
all 8082
imp 826 744
imp 937 8084
all 8085
all 8086
imp 8087 89
all 8088
imp 8089 89
imp 3645 8090
imp 8083 8091
imp 351 8092
= 1838 5
imp 8094 89
all 8095
imp 8096 89
imp 7336 744
imp 610 8098
all 8099
all 8100
imp 8101 89
all 8102
imp 8103 89
imp 8097 8104
imp 390 8105
imp 351 8106
all 8107
= 1702 620
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 617 8113
imp 8114 89
imp 8115 744
imp 610 8116
all 8117
all 8118
imp 8119 89
all 8120
imp 8121 89
imp 4971 8122
imp 390 8123
imp 351 8124
all 8125
all 8126
spec 757 132 1639
spec 8127 117 8128
spec 8108 17 8129
spec 8093 1 8130
mp 351 8131 1639
mp 8026 8132 1639
= 1362 8027
imp 8134 89
all 8135
imp 8136 89
= 1690 8041
imp 8138 89
all 8139
imp 8140 89
imp 8046 3645
imp 8141 8142
= 1838 17
imp 8144 89
all 8145
imp 8146 89
imp 113 8097
imp 8147 8148
all 8149
+ 132 5
spec 130 132 1639
spec 8150 8151 8152
spec 8143 1 8153
= 8151 8151
spec 8135 5 1639
refl 8151
law 8157
mp 8155 8156 8158
intro 8159
mp 8137 8154 8160
mp 8032 8161 1639
mp 6346 8133 8162
imp 7336 274
imp 1268 8164
all 8165
all 8166
imp 8167 89
imp 1800 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
* 657 117
s 8177
= 313 8178
imp 8179 89
all 8180
imp 8181 89
* 1 8178
+ 8183 132
= 5 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8182 8189
imp 8190 89
= 132 6974
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 6972 8196
imp 8197 89
= 117 6974
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 6972 8203
imp 8204 89
imp 8198 8205
imp 937 8206
all 8207
all 8208
imp 8209 89
imp 8191 8210
imp 8211 89
imp 8212 89
all 8213
imp 8080 515
imp 351 8215
all 8216
imp 3649 596
imp 351 8218
all 8219
* 883 132
s 8221
= 174 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 17
= 5 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
= 275 620
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 617 8240
imp 8241 89
imp 8242 634
imp 1268 8243
all 8244
all 8245
imp 8246 89
imp 8235 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 383 8252
imp 8220 8253
imp 592 8254
imp 383 471
imp 351 8256
all 8257
= 5 5093
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 5092 8263
imp 8264 89
= 611 786
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 783 8270
imp 8271 89
= 117 786
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 783 8277
imp 8278 89
imp 8272 8279
imp 610 8280
all 8281
all 8282
imp 8283 89
imp 8265 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 467 8289
imp 8258 8290
imp 463 8291
all 8292
spec 650 1 1639
spec 649 5 8294
spec 8293 117 8295
spec 8255 17 8296
mp 322 8297 1639
mp 8217 8298 1639
= 8042 17
imp 8300 89
all 8301
imp 8302 89
= 118 8041
imp 8304 89
all 8305
imp 8306 89
+ 618 132
= 133 8308
imp 8309 89
all 8310
imp 8311 89
+ 8308 1
= 8313 5
imp 8314 89
all 8315
imp 8316 89
imp 8317 729
imp 8312 8318
= 1362 17
imp 8320 89
all 8321
imp 8322 89
imp 113 6346
imp 8323 8324
all 8325
spec 130 17 1639
spec 8326 8027 8327
spec 8319 5 8328
+ 17 275
= 8330 8027
spec 8305 275 1639
+ 1 117
= 118 8333
spec 15 17 1639
spec 8334 275 8335
mp 8331 8332 8336
intro 8337
mp 8307 8329 8338
mp 8303 8339 1639
mp 122 8299 8340
imp 7359 274
imp 1507 8342
all 8343
all 8344
imp 8345 89
imp 2418 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
spec 8352 1 1639
imp 826 8205
imp 937 8356
all 8357
all 8358
imp 8359 89
imp 8191 8360
imp 8361 89
spec 8171 17 1639
mp 8191 1639 1639
= 275 7259
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 7257 8369
imp 8370 89
= 132 7259
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 7257 8376
imp 8377 89
imp 8371 8378
imp 3419 8379
= 275 786
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 783 8385
imp 8386 89
imp 8272 8387
imp 1507 8388
all 8389
spec 8390 5 1639
spec 8380 1 8391
mp 937 8392 1639
* 402 817
s 8394
= 7 8395
imp 8396 89
all 8397
imp 8398 89
* 1 8395
+ 8400 5
= 1369 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8399 8406
imp 8407 89
imp 8408 8371
imp 3419 8409
imp 7359 8272
imp 1507 8411
all 8412
spec 8413 5 1639
spec 8410 1 8414
mp 937 8415 1639
mp 826 8416 1639
mp 8198 8393 8417
intro 8418
intro 8419
gen 8420
gen 8421
mp 8359 8364 8422
intro 8423
mp 8362 8363 8424
intro 8425
mp 8173 8355 8426
intro 8427
intro 8428
mp 8209 1639 1639
intro 8430
intro 8431
mp 8211 1639 8432
intro 8433
dne 8434
mp 8209 8429 8435
intro 8436
intro 8364
intro 8438
mp 8211 1639 8439
intro 8440
dne 8441
mp 8191 8437 8442
intro 8443
mp 8212 8444 1639
mp 8354 1639 8445
intro 8446
gen 8447
mp 8214 8341 8448
intro 8449
dne 8450
mp 8176 1639 8451
intro 8452
gen 8453
mp 8076 8163 8454
intro 8455
dne 8456
intro 8457
mp 8032 1639 1639
intro 8459
intro 8460
mp 8034 1639 8461
intro 8462
dne 8463
mp 8032 8458 8464
intro 8465
mp 8026 1639 1639
intro 8467
intro 8468
mp 8034 1639 8469
intro 8470
dne 8471
mp 8026 8466 8472
intro 8473
mp 8035 1639 1639
intro 8475
intro 8476
mp 8037 1639 8477
intro 8478
dne 8479
mp 8035 8474 8480
intro 8481
mp 351 1639 1639
intro 8483
intro 8484
mp 8037 1639 8485
intro 8486
dne 8487
mp 351 8482 8488
intro 8489
mp 8038 8490 1639
mp 8070 1639 8491
intro 8492
gen 8493
mp 8040 8057 8494
intro 8495
dne 8496
gen 8497
gen 8498
gen 8499
gen 8500
mp 810 8023 8501
intro 8502
= 174 132
imp 8504 89
all 8505
imp 8506 89
imp 793 8205
imp 8507 8508
all 8509
all 8510
imp 8511 89
all 8512
imp 8513 89
imp 383 8514
all 8515
= 25 17
imp 8517 89
all 8518
imp 8519 89
spec 8515 5 1639
spec 97 5 1639
mp 8520 8521 8522
intro 8523
= 174 312
imp 8525 89
all 8526
imp 8527 89
imp 8528 8508
all 8529
all 8530
imp 8531 89
all 8532
imp 8533 89
imp 522 8534
imp 8515 8535
all 8536
= 2 17
imp 8538 89
all 8539
imp 8540 89
imp 259 745
all 8542
all 8543
imp 8544 89
all 8545
imp 8546 89
imp 8541 8547
ind 8515
= 0 267
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 265 8554
imp 8555 89
imp 6981 8556
imp 259 8557
all 8558
all 8559
spec 8545 0 1639
= 174 17
imp 8562 89
all 8563
imp 8564 89
spec 186 5 1639
= 759 0
imp 8567 89
all 8568
imp 8569 89
imp 102 3811
imp 8570 8571
spec 4980 0 4981
spec 8572 5 8573
mp 259 8574 1639
spec 102 5 1639
mp 8541 8575 8576
mp 8565 8566 8577
intro 8578
dne 8579
intro 8580
intro 8581
gen 8582
gen 8583
mp 8560 8561 8584
intro 8585
intro 8586
mp 8548 8549 8587
mp 383 1639 1639
= 174 657
imp 8590 89
all 8591
imp 8592 89
imp 826 634
imp 8593 8594
all 8595
all 8596
imp 8597 89
all 8598
imp 8599 89
imp 7266 89
all 8601
imp 793 89
all 8603
imp 8604 89
= 817 267
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 265 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
all 8615
spec 439 275 1639
spec 8616 132 8617
spec 8605 5 8618
imp 7336 8279
imp 887 8620
all 8621
all 8622
imp 8623 89
all 8624
imp 8625 89
* 312 275
s 8627
= 174 8628
imp 8629 89
all 8630
imp 8631 89
* 1 8628
+ 8633 17
= 5 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8632 8639
imp 8640 89
imp 8387 8279
imp 777 8642
all 8643
all 8644
imp 8645 89
imp 8641 8646
imp 8647 89
imp 8648 89
all 8649
imp 8080 1682
imp 351 8651
all 8652
* 657 611
s 8654
= 174 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 17
= 5 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
= 611 819
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 816 8673
imp 8674 89
= 117 819
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 816 8680
imp 8681 89
imp 8675 8682
imp 937 8683
all 8684
all 8685
imp 8686 89
imp 8668 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8080 8692
imp 8653 8693
imp 2766 8694
= 318 611
imp 8696 89
all 8697
imp 8698 89
imp 383 1830
imp 351 8700
all 8701
= 5 7850
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
imp 7849 8707
imp 8708 89
= 618 7329
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 7327 8714
imp 8715 89
= 117 7329
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 7327 8721
imp 8722 89
imp 8716 8723
imp 610 8724
all 8725
all 8726
imp 8727 89
imp 8709 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 3649 8733
imp 8702 8734
imp 8699 8735
all 8736
= 784 620
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 617 8742
imp 8743 89
imp 8744 634
imp 610 8745
all 8746
all 8747
imp 8748 89
imp 606 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 383 8754
imp 599 8755
imp 592 8756
all 8757
all 8758
spec 650 5 1639
spec 8759 117 8760
spec 8737 17 8761
spec 8695 1 8762
mp 463 8763 1639
= 8 618
imp 8765 89
all 8766
imp 8767 89
imp 8768 1682
imp 351 8769
spec 8770 1 1639
mp 351 8771 1639
= 133 611
imp 8773 89
all 8774
imp 8775 89
= 25 275
imp 8777 89
all 8778
imp 8779 89
imp 6346 113
imp 8780 8781
spec 130 1 1639
spec 129 117 8783
spec 8782 275 8784
mp 467 8785 1639
mp 8776 8786 1639
mp 3649 8772 8787
intro 8788
intro 8789
gen 8790
mp 474 8764 8791
= 1838 132
imp 8793 89
all 8794
imp 8795 89
imp 4971 113
imp 7476 8797
spec 129 611 8783
spec 8798 117 8799
* 312 618
s 8801
= 7 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 5
= 784 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
= 8 784
imp 8816 89
all 8817
imp 8818 89
imp 8815 8819
= 8 817
imp 8821 89
all 8822
imp 8823 89
imp 826 8824
all 8825
= 8 1369
imp 8827 89
all 8828
imp 8829 89
imp 7838 8830
all 8831
all 8832
spec 655 611 1639
spec 8833 275 8834
spec 8826 17 8835
spec 8820 1 8836
mp 7266 8837 1639
mp 8768 8800 8838
mp 8796 8839 1639
mp 467 8792 8840
imp 7359 8682
imp 4249 8842
all 8843
all 8844
imp 8845 89
all 8846
imp 8847 89
spec 8846 1 1639
= 5 275
imp 8850 89
= 759 618
imp 8852 89
all 8853
imp 8854 89
= 611 7951
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 7950 8860
imp 8861 89
= 132 7951
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 7950 8867
imp 8868 89
imp 8862 8869
imp 8855 8870
= 275 7329
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 7327 8876
imp 8877 89
imp 8716 8878
imp 1268 8879
all 8880
spec 8881 5 1639
spec 8871 1 8882
mp 777 8883 1639
* 402 1369
s 8885
= 7 8886
imp 8887 89
all 8888
imp 8889 89
* 1 8886
+ 8891 5
= 1702 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8890 8897
imp 8898 89
imp 8899 8862
imp 8855 8900
imp 7383 8716
imp 1268 8902
all 8903
spec 8904 5 1639
spec 8901 1 8905
mp 777 8906 1639
mp 7336 8907 1639
mp 8387 8884 8908
intro 8909
= 25 611
imp 8911 89
all 8912
imp 8913 89
spec 7478 275 7479
spec 6897 275 6898
mp 887 8916 1639
mp 8914 8915 8917
mp 8851 8918 1639
mp 777 8910 8919
mp 8279 1639 8920
intro 8921
* 6 784
s 8923
= 174 8924
imp 8925 89
all 8926
imp 8927 89
* 1 8924
+ 8929 17
= 132 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8928 8935
imp 8936 89
subst 1027 5 275 1639 3288
* 883 817
s 8939
= 7 8940
imp 8941 89
all 8942
imp 8943 89
* 1 8940
+ 8945 5
= 1369 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8944 8951
imp 8952 89
* 1511 784
s 8954
= 7 8955
imp 8956 89
all 8957
imp 8958 89
* 1 8955
+ 8960 5
= 132 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8959 8966
imp 8967 89
= 313 8940
imp 8969 89
all 8970
imp 8971 89
+ 8945 132
= 1369 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8972 8978
imp 8979 89
* 1511 1369
s 8981
= 1788 8982
imp 8983 89
all 8984
imp 8985 89
* 1 8982
+ 8987 275
= 1702 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
= 7 8982
imp 8996 89
all 8997
imp 8998 89
+ 8987 5
= 1702 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8999 9005
imp 9006 89
imp 9007 4526
imp 8995 9008
* 1722 1702
s 9010
= 174 9011
imp 9012 89
all 9013
imp 9014 89
* 1 9011
+ 9016 17
= 1850 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
= 7 9011
imp 9025 89
all 9026
imp 9027 89
+ 9016 5
= 1850 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9028 9034
imp 9035 89
imp 9036 109
imp 9024 9037
all 9038
* 402 1850
s 9040
= 174 9041
imp 9042 89
all 9043
imp 9044 89
* 1 9041
+ 9046 17
= 1994 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9045 9052
imp 9053 89
= 7 9041
imp 9055 89
all 9056
imp 9057 89
+ 9046 5
= 1994 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9058 9064
imp 9065 89
imp 9066 109
imp 9054 9067
all 9068
all 9069
= 2548 561
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 559 9075
imp 9076 89
= 2548 711
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 710 9082
imp 9083 89
imp 9084 109
imp 9077 9085
all 9086
all 9087
all 9088
spec 724 817 1639
spec 9089 784 9090
spec 9070 275 9091
spec 9039 117 9092
spec 9009 1 9093
mp 8980 9094 1639
mp 8953 9095 1639
subst 8968 117 1 9096 1639
intro 9097
* 6 1369
s 9099
= 174 9100
imp 9101 89
all 9102
imp 9103 89
* 1 9100
+ 9105 17
= 1702 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9104 9111
imp 9112 89
refl 275
law 9114
subst 1831 275 5 8938 9115
subst 9113 5 275 9116 1639
mp 8953 9098 9117
subst 8937 275 5 8938 9118
mp 8279 1639 9119
intro 9120
mp 8851 8922 9121
intro 9122
dne 9123
intro 9124
intro 9125
gen 9126
gen 9127
mp 8623 8849 9128
intro 9129
intro 9130
mp 8645 1639 1639
intro 9132
intro 9133
mp 8647 1639 9134
intro 9135
dne 9136
mp 8645 9131 9137
intro 9138
mp 8641 1639 1639
intro 9140
intro 9141
mp 8647 1639 9142
intro 9143
dne 9144
mp 8641 9139 9145
intro 9146
mp 8648 9147 1639
mp 8848 1639 9148
intro 9149
gen 9150
mp 8650 8841 9151
intro 9152
dne 9153
mp 8626 1639 9154
intro 9155
gen 9156
mp 8602 8619 9157
intro 9158
dne 9159
mp 8600 1639 9160
intro 9161
gen 9162
mp 8513 8589 9163
intro 9164
dne 9165
intro 9166
= 25 173
imp 9168 89
all 9169
imp 9170 89
imp 191 113
imp 9171 9172
spec 129 198 8783
spec 9173 17 9174
spec 107 1 1639
mp 107 9175 9176
mp 522 9177 1639
mp 383 9167 9178
intro 9179
intro 9180
gen 9181
mp 8537 8588 9182
mp 8516 8524 9183
intro 9184
intro 9185
intro 9186
gen 9187
gen 9188
gen 9189
gen 9190
mp 758 8503 9191
intro 9192
+ 569 5
= 9194 275
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 710 9199
imp 9200 89
+ 569 17
= 9202 275
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 559 9207
imp 9208 89
= 759 8628
imp 9210 89
all 9211
imp 9212 89
* 8628 1
+ 9214 117
= 9215 611
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9213 9220
imp 9221 89
= 7 8628
imp 9223 89
all 9224
imp 9225 89
+ 9214 5
= 9227 611
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9226 9232
imp 9233 89
imp 9234 1463
imp 9222 9235
* 8655 1
+ 9237 17
= 9238 618
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 8659 9243
imp 9244 89
= 7 8655
imp 9246 89
all 9247
imp 9248 89
+ 9237 5
= 9250 618
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9249 9255
imp 9256 89
imp 9257 109
imp 9245 9258
all 9259
= 681 784
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 680 9265
imp 9266 89
= 408 784
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 406 9272
imp 9273 89
imp 9274 109
imp 9267 9275
all 9276
all 9277
spec 700 132 1639
spec 9278 260 9279
spec 9260 5 9280
spec 9236 1 9281
+ 8633 5
= 611 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9226 9288
imp 9289 89
imp 9290 9234
* 613 1
+ 9292 5
= 9293 618
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 617 9298
imp 9299 89
imp 627 9300
all 9301
= 784 267
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 265 9307
imp 9308 89
= 422 784
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 265 9314
imp 9315 89
imp 9309 9316
all 9317
all 9318
spec 705 132 1639
spec 9319 117 9320
spec 9302 17 9321
spec 9291 5 9322
mp 568 9323 1639
mp 9209 9282 9324
spec 9291 1 9322
mp 718 9326 1639
mp 9201 9325 9327
intro 9328
intro 9329
gen 9330
gen 9331
gen 9332
gen 9333
gen 9334
mp 725 9193 9335
intro 9336
mp 265 1639 1639
intro 9338
intro 9339
mp 273 1639 9340
intro 9341
dne 9342
mp 265 1639 9343
mp 271 1639 1639
intro 9345
intro 9346
mp 273 1639 9347
intro 9348
dne 9349
spec 9204 1 1639
* 527 5
+ 9352 17
= 9353 1
subst 1683 132 267 1639 3779
= 9353 42
= 569 560
spec 66 261 1639
spec 9357 1 9358
refl 422
law 9360
subst 9356 421 266 9359 9361
subst 9354 267 132 9355 9362
mp 423 9351 9363
intro 9364
mp 9206 1639 9365
intro 9366
gen 9367
mp 270 9350 9368
intro 9369
dne 9370
mp 426 9344 9371
intro 9372
intro 9373
gen 9374
gen 9375
gen 9376
gen 9377
mp 706 9337 9378
intro 9379
imp 667 89
all 9381
+ 662 17
= 663 9383
= 3766 8333
imp 9385 3383
spec 3772 17 3773
spec 9386 662 9387
+ 4782 132
= 9389 1
= 611 1
* 657 1
+ 9392 117
+ 4782 117
= 9393 9394
imp 383 1463
imp 126 9396
spec 219 5 1639
spec 9397 1 9398
= 759 657
imp 9400 89
all 9401
imp 9402 89
= 313 883
imp 9404 89
all 9405
imp 9406 89
+ 957 117
= 9408 611
+ 9392 132
= 9410 611
imp 9411 209
imp 9409 9412
imp 9407 9413
= 1788 1511
imp 9415 89
all 9416
imp 9417 89
+ 1272 132
= 9419 618
* 883 1
+ 9421 275
= 9422 618
imp 9423 209
imp 9420 9424
imp 9418 9425
all 9426
= 2406 1722
imp 9428 89
all 9429
imp 9430 89
+ 1512 275
= 9432 784
* 1511 1
+ 9434 17
= 9435 784
imp 9436 209
imp 9433 9437
imp 9431 9438
all 9439
all 9440
= 313 1870
imp 9442 89
all 9443
imp 9444 89
+ 1723 117
= 9446 817
* 1722 1
+ 9448 17
= 9449 817
imp 9450 209
imp 9447 9451
imp 9445 9452
all 9453
all 9454
all 9455
all 3701
spec 675 275 1639
spec 9457 132 9458
spec 9456 17 9459
spec 9441 117 9460
spec 9427 1 9461
spec 9414 5 9462
mp 9403 9463 1639
mp 667 9464 1639
mp 664 9465 1639
mp 113 9399 9466
= 1788 883
imp 9468 89
all 9469
imp 9470 89
= 9389 611
= 9393 611
imp 9473 383
imp 9472 9474
imp 9471 9475
= 2406 1511
imp 9477 89
all 9478
imp 9479 89
+ 1272 275
= 9481 618
+ 9421 132
= 9483 618
imp 9484 209
imp 9482 9485
imp 9480 9486
all 9487
= 2737 1722
imp 9489 89
all 9490
imp 9491 89
+ 1512 611
= 9493 784
imp 9494 9437
imp 9492 9495
all 9496
all 9497
spec 9456 117 9459
spec 9498 17 9499
spec 9488 5 9500
spec 9476 1 9501
mp 661 9502 1639
mp 664 9503 1639
mp 667 9504 1639
mp 209 9467 9505
subst 1027 5 1 9506 3288
subst 1595 1 5 9507 3554
refl 9383
law 9509
subst 9395 5 1 9508 9510
= 1 9408
refl 666
law 9513
subst 9512 666 275 1639 9514
subst 9391 666 9383 9511 9515
subst 9390 275 9383 9516 1639
mp 9384 9388 9517
mp 2385 1639 9518
intro 9519
gen 9520
mp 9382 1639 9521
intro 9522
dne 9523
mp 37 1639 9524
intro 9525
gen 9526
mp 684 1639 9527
intro 9528
dne 9529
intro 9530
mp 692 1639 1639
intro 9532
intro 9533
mp 694 1639 9534
intro 9535
dne 9536
mp 692 9531 9537
intro 9538
mp 406 1639 1639
intro 9540
intro 9541
mp 694 1639 9542
intro 9543
dne 9544
mp 406 9539 9545
intro 9546
mp 695 9547 1639
intro 9548
mp 685 1639 1639
intro 9550
intro 9551
mp 687 1639 9552
intro 9553
dne 9554
mp 685 9549 9555
intro 9556
intro 5656
intro 9558
mp 687 1639 9559
intro 9560
dne 9561
mp 680 9557 9562
intro 9563
mp 688 9564 1639
intro 9565
intro 9566
gen 9567
gen 9568
gen 9569
gen 9570
mp 701 9380 9571
intro 9572
s 9389
+ 9574 1
= 9575 9389
imp 9576 89
all 9577
imp 9578 89
spec 186 663 1639
+ 9408 1
= 9581 9389
imp 9582 89
all 9583
imp 9584 89
= 9575 9408
imp 9586 89
all 9587
imp 9588 89
+ 5138 275
s 9590
+ 9591 1
* 883 17
+ 9593 132
= 9592 9594
imp 9595 89
all 9596
imp 9597 89
+ 9594 1
= 9599 5
imp 9600 89
all 9601
imp 9602 89
= 9592 5
imp 9604 89
all 9605
imp 9606 89
imp 9603 9607
imp 9598 9608
* 1511 132
+ 9610 611
s 9611
+ 9612 1
= 9613 17
imp 9614 89
all 9615
imp 9616 89
= 9613 5
imp 9618 89
all 9619
imp 9620 89
imp 113 9621
imp 9617 9622
all 9623
s 663
spec 130 9625 1639
spec 9624 666 9626
spec 9609 663 9627
+ 4782 657
+ 9629 1
= 9630 9408
imp 9631 89
all 9632
imp 9633 89
= 9575 9629
imp 9635 89
all 9636
imp 9637 89
+ 5138 883
= 9592 9639
imp 9640 89
all 9641
imp 9642 89
+ 9639 1
= 9644 5
imp 9645 89
all 9646
imp 9647 89
imp 9648 9607
imp 9643 9649
+ 662 312
spec 9624 9651 9626
spec 9650 666 9652
+ 4782 312
+ 9654 1
= 9655 9629
imp 9656 89
all 9657
imp 9658 89
= 9575 9654
imp 9660 89
all 9661
imp 9662 89
+ 5138 657
= 9592 9664
imp 9665 89
all 9666
imp 9667 89
+ 9664 1
= 9669 5
imp 9670 89
all 9671
imp 9672 89
imp 9673 9607
imp 9668 9674
+ 662 402
spec 9624 9676 9626
spec 9675 9651 9677
= 9625 9676
= 9574 1
imp 9680 9607
spec 115 9625 1639
spec 9681 9676 9682
= 1 9654
addS 662 117
law 9685
refl 9676
law 9687
subst 9684 9676 9625 9686 9688
mp 9679 9683 9689
mp 9663 9678 9690
+ 4782 1
= 9692 4782
imp 9693 89
all 9694
imp 9695 89
+ 5138 1
= 9697 5138
imp 9698 89
all 9699
imp 9700 89
+ 5138 5
= 9669 9702
imp 9703 89
all 9704
imp 9705 89
imp 3839 9706
imp 9701 9707
+ 9610 1
= 9709 9610
imp 9710 89
all 9711
imp 9712 89
+ 9610 17
+ 9714 1
+ 9610 5
= 9715 9716
imp 9717 89
all 9718
imp 9719 89
imp 113 9720
imp 9713 9721
all 9722
+ 7651 1
= 9724 117
imp 9725 89
all 9726
imp 9727 89
+ 7651 17
+ 9729 1
= 9730 140
imp 9731 89
all 9732
imp 9733 89
imp 113 9734
imp 9728 9735
all 9736
all 9737
spec 149 662 1639
spec 9738 662 9739
spec 9723 402 9740
spec 9708 312 9741
spec 97 662 1639
mp 9696 9742 9743
mp 661 9744 1639
mp 9659 9691 9745
mp 9638 9653 9746
+ 957 1
= 9748 9408
imp 9749 89
all 9750
imp 9751 89
= 9630 957
imp 9753 89
all 9754
imp 9755 89
= 9644 9593
imp 9757 89
all 9758
imp 9759 89
+ 9593 1
= 9761 5
imp 9762 89
all 9763
imp 9764 89
imp 9765 9648
imp 9760 9766
+ 9610 1511
+ 9768 1
= 9769 17
imp 9770 89
all 9771
imp 9772 89
= 9769 5
imp 9774 89
all 9775
imp 9776 89
imp 113 9777
imp 9773 9778
all 9779
spec 130 9651 1639
spec 9780 665 9781
spec 9767 666 9782
* 657 173
+ 9784 1
= 9785 957
imp 9786 89
all 9787
imp 9788 89
= 9630 9784
imp 9790 89
all 9791
imp 9792 89
* 883 402
= 9644 9794
imp 9795 89
all 9796
imp 9797 89
+ 9794 1
= 9799 5
imp 9800 89
all 9801
imp 9802 89
imp 9803 9648
imp 9798 9804
* 312 6
spec 9780 9806 9781
spec 9805 665 9807
= 9651 9806
= 9629 1
imp 9810 9648
spec 115 9651 1639
spec 9811 9806 9812
= 1 9784
mulS 312 5
law 9815
refl 9806
law 9817
subst 9814 9806 9651 9816 9818
mp 9809 9813 9819
mp 9793 9808 9820
= 9799 1272
imp 9822 89
all 9823
imp 9824 89
imp 3811 9825
imp 5137 9826
= 2737 1511
imp 9828 89
all 9829
imp 9830 89
* 1511 17
+ 9832 1
= 9833 1512
imp 9834 89
all 9835
imp 9836 89
imp 113 9837
imp 9831 9838
all 9839
= 7551 117
imp 9841 89
all 9842
imp 9843 89
* 1722 17
+ 9845 1
= 9846 153
imp 9847 89
all 9848
imp 9849 89
imp 113 9850
imp 9844 9851
all 9852
all 9853
spec 162 312 1639
spec 9854 312 9855
spec 9840 6 9856
spec 9827 1 9857
mp 5133 9858 5171
mp 191 9859 1639
mp 9789 9821 9860
mp 9756 9783 9861
= 666 666
spec 9750 17 1639
mp 9863 9864 9514
intro 9865
mp 9752 9862 9866
mp 9634 9747 9867
mp 9589 9628 9868
= 666 663
= 9408 1
imp 9871 9603
spec 115 666 1639
spec 9872 663 9873
= 1 9389
refl 663
law 9876
subst 9875 663 275 1639 9877
subst 9871 275 663 9878 1639
mp 9870 9874 9879
mp 9585 9869 9880
mp 9579 9580 9881
intro 9882
imp 209 89
spec 341 1 1639
spec 340 5 9885
mp 9884 9886 1639
mp 191 9883 9887
intro 9888
dne 9889
intro 9890
intro 9891
intro 9892
gen 9893
gen 9894
gen 9895
gen 9896
gen 9897
gen 9898
mp 676 9573 9899
intro 9900
+ 5 266
= 9902 132
spec 8778 266 1639
* 5 527
+ 17 9905
= 9906 1
= 25 42
spec 15 5 1639
spec 9908 266 9909
subst 9907 267 132 9355 9910
mp 9903 9904 9911
intro 9912
mp 8780 1639 9913
intro 9914
gen 9915
mp 270 9350 9916
intro 9917
dne 9918
intro 9919
gen 9920
gen 9921
gen 9922
gen 9923
mp 656 9901 9924
intro 9925
s 3725
* 9927 1
* 8628 17
s 9929
= 9928 9930
imp 9931 89
all 9932
imp 9933 89
imp 1135 9934
all 9935
imp 9936 89
all 9937
imp 209 471
imp 351 9939
all 9940
* 6 611
s 9942
* 9943 1
* 7253 17
s 9945
= 9944 9946
imp 9947 89
all 9948
imp 9949 89
imp 522 9950
all 9951
imp 9952 89
all 9953
imp 9954 89
imp 9941 9955
imp 463 9956
spec 541 17 1639
spec 9957 5 9958
mp 592 9959 1639
mp 599 9960 1639
+ 8633 117
= 5 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9213 9967
imp 9968 89
imp 793 8279
imp 777 9970
all 9971
all 9972
imp 9973 89
imp 9969 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
s 9352
* 526 275
+ 9981 17
* 9980 9982
+ 275 9983
= 9984 561
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 559 9989
imp 9990 89
* 8655 117
s 9992
* 8654 618
+ 9994 132
* 9993 9995
+ 618 9996
= 9997 620
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 617 10002
imp 10003 89
imp 627 10004
imp 610 10005
all 10006
all 10007
imp 10008 89
imp 9991 10009
imp 10010 89
s 421
* 260 132
+ 10013 5
* 10012 10014
+ 132 10015
spec 9977 10016 1639
= 25 526
imp 10018 89
all 10019
imp 10020 89
imp 126 6896
spec 180 5 1639
spec 10022 260 10023
= 133 526
imp 10025 89
all 10026
imp 10027 89
= 25 132
imp 10029 89
all 10030
imp 10031 89
imp 6346 126
imp 3637 10033
= 133 17
imp 10035 89
all 10036
imp 10037 89
imp 113 729
imp 10038 10039
all 10040
spec 130 5 1639
spec 10041 117 10042
spec 10034 260 10043
mp 10032 10044 1639
+ 7155 1
= 10046 526
imp 10047 89
all 10048
imp 10049 89
= 133 7155
imp 10051 89
all 10052
imp 10053 89
* 51 275
= 1362 10055
imp 10056 89
all 10057
imp 10058 89
+ 10055 1
= 10060 5
imp 10061 89
all 10062
imp 10063 89
imp 10064 6346
imp 10059 10065
= 1690 17
imp 10067 89
all 10068
imp 10069 89
imp 113 3645
imp 10070 10071
all 10072
spec 130 117 1639
spec 10073 5265 10074
spec 10066 260 10075
= 117 5265
imp 4526 6346
spec 115 117 1639
spec 10078 5265 10079
= 1 7155
spec 56 117 1639
refl 5265
law 10083
subst 10081 5265 117 10082 10084
mp 10077 10080 10085
mp 10054 10076 10086
= 133 132
imp 10088 89
all 10089
imp 10090 89
= 10060 662
imp 10092 89
all 10093
imp 10094 89
imp 6346 10095
imp 3588 10096
= 318 657
imp 10098 89
all 10099
imp 10100 89
+ 4868 1
= 10102 957
imp 10103 89
all 10104
imp 10105 89
imp 113 10106
imp 10101 10107
all 10108
= 10102 153
imp 10110 89
all 10111
imp 10112 89
imp 113 10113
imp 592 10114
all 10115
all 10116
spec 162 51 1639
spec 10117 173 10118
spec 10109 117 10119
spec 10097 117 10120
spec 346 17 1639
mp 3584 10121 10122
spec 97 117 1639
mp 10091 10123 10124
mp 10050 10087 10125
mp 10028 10045 10126
mp 10021 10024 10127
mp 559 1639 10128
* 1 10014
+ 10130 132
* 10131 261
+ 10132 5
= 10016 10133
spec 9986 10131 1639
s 569
* 10136 9982
+ 275 10137
* 1 9982
+ 10139 275
* 10140 527
+ 10141 17
= 10138 10142
s 9214
* 8627 611
+ 10145 5
* 10144 10146
+ 611 10147
* 1 10146
+ 10149 611
* 10150 8628
+ 10151 5
= 10148 10152
all 10153
s 9237
* 8654 17
+ 10156 5
* 10155 10157
+ 17 10158
* 1 10157
+ 10160 17
* 10161 8655
+ 10162 5
= 10159 10163
all 10164
all 10165
spec 554 260 1639
spec 10166 132 10167
spec 10154 5 10168
spec 10143 1 10169
mp 10134 10135 10170
intro 10171
mp 9988 10129 10172
intro 10173
mp 9991 1639 10174
= 9292 9996
imp 10176 89
all 10177
imp 10178 89
* 7813 1
= 10180 5
imp 10181 89
all 10182
imp 10183 89
+ 784 5
= 10185 7850
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
imp 7849 10190
imp 10191 89
imp 10184 10192
imp 7857 10193
+ 10145 117
* 9930 10195
= 174 7859
imp 10197 89
all 10198
imp 10199 89
+ 7864 17
= 817 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 10200 10206
imp 10207 89
* 7859 1
= 10209 5
imp 10210 89
all 10211
imp 10212 89
+ 817 5
= 10214 10201
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 10200 10219
imp 10220 89
imp 10213 10221
imp 10208 10222
all 10223
= 174 8395
imp 10225 89
all 10226
imp 10227 89
+ 8400 17
= 1369 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
* 8395 1
= 10237 5
imp 10238 89
all 10239
imp 10240 89
+ 1369 5
= 10242 10229
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10228 10247
imp 10248 89
imp 10241 10249
imp 10236 10250
all 10251
all 10252
= 1702 561
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
imp 559 10258
imp 10259 89
+ 1702 5
= 10261 561
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 559 10266
imp 10267 89
imp 573 10268
imp 10260 10269
all 10270
all 10271
all 10272
spec 587 611 1639
spec 10273 275 10274
spec 10253 5 10275
spec 10224 1 10276
spec 10194 10196 10277
mp 627 10278 1639
= 9292 9993
imp 10280 89
all 10281
imp 10282 89
* 883 618
s 10284
* 10285 132
s 10286
= 10180 10287
imp 10288 89
all 10289
imp 10290 89
* 10287 5
= 10180 10292
imp 10293 89
all 10294
imp 10295 89
imp 10291 10296
= 10209 17
imp 10298 89
all 10299
imp 10300 89
= 10209 69
imp 10302 89
all 10303
imp 10304 89
imp 10301 10305
all 10306
spec 371 9927 1639
spec 10307 9930 10308
spec 10297 10195 10309
* 6 618
s 10311
* 10312 1
= 10313 10287
imp 10314 89
all 10315
imp 10316 89
imp 2770 10317
spec 10318 5 1639
mp 610 10319 1639
mp 10283 10310 10320
mp 10179 10279 10321
intro 10322
intro 10323
gen 10324
gen 10325
mp 10008 10175 10326
intro 10327
mp 10011 10017 10328
intro 10329
mp 9979 1639 10330
intro 10331
gen 10332
mp 9938 9961 10333
intro 10334
dne 10335
intro 10336
intro 10337
intro 10338
gen 10339
gen 10340
gen 10341
gen 10342
mp 651 9926 10343
intro 10344
mp 559 1639 1639
intro 10346
intro 10347
mp 567 1639 10348
intro 10349
dne 10350
mp 559 1639 10351
mp 565 1639 1639
intro 10353
intro 10354
mp 567 1639 10355
intro 10356
dne 10357
+ 611 17
= 10359 9962
imp 10360 89
all 10361
imp 10362 89
= 9214 17
imp 10364 89
all 10365
+ 618 117
+ 8660 132
= 10367 10368
imp 10369 89
all 10370
imp 10371 89
* 8 8628
+ 10373 117
= 10359 10374
spec 10370 8 1639
* 18 8655
+ 10377 132
= 8333 10378
* 5 8628
+ 10380 117
refl 611
law 10382
subst 1979 611 10381 1639 10383
* 17 8655
+ 10385 132
+ 10386 1
= 10387 10378
* 8655 5
= 1 10389
refl 9214
law 10391
subst 10390 9214 17 1639 10392
subst 1255 17 9214 10393 2378
+ 10386 10389
= 10395 1
* 132 275
* 1 10397
* 5 10397
+ 276 117
+ 10399 10400
+ 5 10401
+ 3840 10402
+ 10398 10403
+ 1 10404
= 1 10378
= 10378 1
+ 10399 276
+ 5 10408
+ 3840 10409
+ 10398 10410
+ 1 10411
+ 10412 117
* 275 611
* 5 10414
* 17 10414
+ 10416 4527
+ 17 10417
+ 1168 10418
+ 10415 10419
+ 5 10420
+ 10421 132
= 10422 1
+ 10411 117
+ 1 10424
+ 10420 132
+ 5 10426
= 10427 8
= 10426 1
+ 10410 117
+ 10398 10430
+ 10419 132
+ 10415 10432
+ 10415 1
= 10433 10434
= 10432 1
+ 10409 117
+ 3840 10437
+ 10418 132
+ 1168 10439
+ 1168 1
= 10440 10441
= 10439 1
+ 10408 117
+ 5 10444
+ 10417 132
+ 17 10446
= 10447 25
+ 10417 1
+ 4527 1
+ 10416 10450
= 10449 10451
* 611 618
* 117 10453
+ 10454 5
+ 10455 1
+ 10454 8
= 10456 10457
all 10458
spec 23 10399 1639
spec 10459 276 10460
spec 10452 117 10461
refl 10445
law 10463
subst 10448 10444 10401 10462 10464
+ 10418 1
+ 17 10449
= 10466 10467
+ 117 8
= 164 10469
all 10470
spec 23 5 1639
spec 10471 10408 10472
spec 10468 117 10473
subst 10443 10445 10402 10465 10474
refl 10438
law 10476
subst 10442 10437 10402 10475 10477
+ 10419 1
+ 1168 10466
= 10479 10480
* 17 618
+ 10482 5
+ 10483 1
+ 10482 8
= 10484 10485
all 10486
spec 23 3840 1639
spec 10487 10409 10488
spec 10481 117 10489
subst 10436 10438 10403 10478 10490
refl 10431
law 10492
subst 10435 10430 10403 10491 10493
+ 10420 1
+ 10415 10479
= 10495 10496
* 17 10453
+ 10498 5
+ 10499 1
+ 10498 8
= 10500 10501
all 10502
spec 23 10398 1639
spec 10503 10410 10504
spec 10497 117 10505
subst 10429 10431 10404 10494 10506
refl 10425
law 10508
subst 10428 10424 10404 10507 10509
+ 10421 1
+ 5 10495
= 10511 10512
spec 23 1 1639
spec 22 10411 10514
spec 10513 117 10515
subst 10423 10425 10405 10510 10516
= 10378 3766
= 10377 1
+ 10397 275
+ 51 10520
* 13 10521
+ 5 17
+ 10414 611
+ 51 10524
* 10523 10525
= 10526 1
+ 10398 3840
+ 1 10528
+ 10529 10409
+ 10415 1168
+ 5 10531
+ 10532 10418
= 10533 1
+ 10528 10409
+ 1 10535
+ 10531 10418
+ 5 10537
= 10538 8
+ 10531 1
+ 10415 10441
= 10540 10541
spec 10503 3840 10504
spec 10542 10409 10543
refl 10536
law 10545
subst 10539 10535 10411 10544 10546
+ 10532 1
+ 5 10540
= 10548 10549
spec 22 10528 10514
spec 10550 10409 10551
subst 10534 10536 10412 10547 10552
* 1 10521
* 5 10521
+ 10554 10555
* 5 10525
* 17 10525
+ 10557 10558
= 10559 1
+ 10529 10555
+ 10532 10558
= 10562 10548
= 10558 1
* 5 51
* 5 10520
+ 10565 10566
* 17 51
* 17 10524
+ 10568 10569
= 10570 1
+ 5 10566
+ 17 10569
= 10573 25
+ 10414 1
* 17 10575
+ 10416 70
= 10576 10577
* 117 8
+ 153 360
= 10579 10580
all 10581
spec 74 5 1639
spec 10582 10397 10583
spec 10578 275 10584
refl 10572
law 10586
subst 10574 10566 10408 10585 10587
+ 1 10569
= 10570 10589
spec 53 5 1639
refl 10567
law 10592
subst 10590 10565 5 10591 10593
subst 10571 10572 10409 10588 10594
* 17 318
+ 10568 70
= 10596 10597
spec 10582 51 10583
spec 10598 10520 10599
subst 10564 10567 10409 10595 10600
refl 10561
law 10602
subst 10563 10555 10409 10601 10603
+ 1 10558
= 10559 10605
= 10557 1
* 1 10520
+ 52 10608
* 5 10524
+ 10565 10610
= 10611 1
+ 1 10608
+ 5 10610
= 10614 8
* 5 10575
+ 10415 59
= 10616 10617
spec 74 1 1639
spec 73 10397 10619
spec 10618 275 10620
refl 10613
law 10622
subst 10615 10608 10528 10621 10623
+ 1 10610
= 10611 10625
spec 53 1 1639
refl 10609
law 10628
subst 10626 52 1 10627 10629
subst 10612 10613 10529 10624 10630
* 5 318
+ 10565 59
= 10632 10633
spec 73 51 10619
spec 10634 10520 10635
subst 10607 10609 10529 10631 10636
refl 10556
law 10638
subst 10606 10554 10529 10637 10639
subst 10560 10561 10530 10604 10640
* 10523 1
+ 59 70
= 10642 10643
spec 80 1 1639
spec 79 5 10645
spec 10644 10521 10646
subst 10527 10556 10530 10641 10647
subst 10527 10530 10412 10553 10648
* 13 8628
* 10523 8655
= 10651 10642
= 8655 1
+ 10520 51
+ 10524 51
= 10655 1
+ 51 275
+ 10397 10657
+ 10414 318
+ 51 10575
= 10659 10660
+ 10453 8
+ 10453 1
+ 5 10663
= 10662 10664
all 10665
spec 34 10397 1639
spec 10666 51 10667
spec 10661 275 10668
+ 275 51
+ 10397 10670
+ 611 51
+ 10414 10672
= 10673 10575
+ 1 611
= 1690 10675
spec 15 275 1639
spec 10676 51 10677
refl 10671
law 10679
subst 10674 10670 10657 10678 10680
+ 10524 1
+ 10414 1690
= 10682 10683
+ 10453 5
+ 10685 1
= 10686 10662
all 10687
spec 23 10397 1639
spec 10688 275 10689
spec 10684 51 10690
subst 10656 10671 10658 10681 10691
subst 10656 10658 10521 10669 10692
s 10520
= 1 10655
+ 10520 0
s 10696
+ 10524 0
s 10698
= 10699 198
add0 10520
law 10701
refl 10697
law 10703
subst 10700 10696 10520 10702 10704
addS 10520 0
law 10706
subst 10656 10697 10694 10705 10707
refl 10654
law 10709
subst 10695 10654 10694 10708 10710
= 8655 198
= 8654 1
+ 51 132
* 10714 275
* 10657 611
= 10716 1
+ 275 10397
spec 10676 10397 10677
+ 10055 10397
* 51 611
+ 10721 10414
+ 1 10414
= 10722 10723
spec 56 275 1639
refl 10720
law 10726
subst 10724 10055 275 10725 10727
* 10657 1
+ 55 1412
= 10729 10730
+ 51 5
* 10732 1
+ 55 59
= 10733 10734
all 10735
spec 80 51 1639
spec 10736 132 10737
spec 10731 275 10738
subst 10717 10720 10718 10728 10739
subst 10717 10718 10520 10719 10740
= 8654 4413
= 657 1
+ 132 51
= 1362 3769
spec 15 132 1639
spec 10745 51 10746
= 1 10670
= 10670 1
+ 132 0
s 10750
+ 275 0
s 10752
= 10753 198
add0 132
law 10755
refl 10751
law 10757
subst 10754 10750 132 10756 10758
addS 132 0
law 10760
subst 10749 10751 312 10759 10761
refl 10744
law 10763
subst 10748 10744 312 10762 10764
subst 10743 10744 10714 10747 10765
refl 8627
law 10767
subst 10742 312 10714 10766 10768
subst 10713 10715 10520 10741 10769
refl 8628
law 10771
subst 10712 8627 10520 10770 10772
subst 10653 10694 10654 10711 10773
subst 10653 10654 10521 10693 10774
refl 10650
law 10776
subst 10652 8628 10521 10775 10777
= 10377 8660
spec 9908 1 9909
refl 10373
law 10781
subst 10779 8 13 10780 10782
subst 10519 10650 10522 10778 10783
subst 10519 10522 10412 10649 10784
refl 10374
law 10786
subst 10518 10373 10412 10785 10787
subst 10407 10413 10405 10517 10788
subst 10406 10374 10405 10789 10787
+ 10402 10529
+ 4527 132
+ 10416 10792
+ 17 10793
+ 10794 10532
= 10795 1
+ 3840 10401
+ 10398 10797
+ 1 10798
+ 5 10799
+ 1168 10793
+ 10415 10801
+ 5 10802
+ 17 10803
= 10804 1
+ 5 10798
+ 1 10806
+ 17 10802
+ 5 10808
= 10809 8
= 10808 1
+ 5 10797
+ 10398 10812
+ 17 10801
+ 10415 10814
= 10815 10434
+ 17 10441
+ 1168 25
= 10817 10818
+ 5 118
= 10469 10820
all 10821
spec 34 5 1639
spec 10822 3840 10823
spec 10819 10401 10824
refl 10813
law 10826
subst 10816 10812 10403 10825 10827
+ 17 10434
+ 10415 25
= 10829 10830
spec 10822 10398 10823
spec 10831 10797 10832
subst 10811 10813 10404 10828 10833
refl 10807
law 10835
subst 10810 10806 10404 10834 10836
spec 10822 1 10823
spec 32 10798 10838
subst 10805 10807 10405 10837 10839
+ 10401 10529
+ 5 10841
+ 10793 10532
+ 17 10843
= 10844 25
= 10843 1
+ 3840 10400
+ 10398 10847
+ 1 10848
+ 10399 10849
+ 1168 10792
+ 10415 10851
+ 5 10852
+ 10416 10853
= 10854 1
+ 10399 10848
+ 1 10856
+ 10416 10852
+ 5 10858
= 10859 8
= 10858 1
+ 10399 10847
+ 10398 10862
+ 10416 10851
+ 10415 10864
= 10865 10434
+ 10416 10441
+ 10416 1
+ 1168 10868
= 10867 10869
+ 10454 1
+ 5 10871
= 10457 10872
all 10873
spec 34 10399 1639
spec 10874 3840 10875
spec 10870 10400 10876
refl 10863
law 10878
subst 10866 10862 10797 10877 10879
+ 10416 10434
+ 10415 10868
= 10881 10882
spec 10874 10398 10875
spec 10883 10847 10884
subst 10861 10863 10798 10880 10885
refl 10857
law 10887
subst 10860 10856 10798 10886 10888
+ 10416 8
+ 5 10868
= 10890 10891
spec 10874 1 10875
spec 10892 10848 10893
subst 10855 10857 10799 10889 10894
+ 10400 10529
+ 10399 10896
+ 10792 10532
+ 10416 10898
= 10899 10868
= 10898 1
+ 3840 117
+ 10398 10902
+ 1 10903
+ 276 10904
+ 1168 132
+ 10415 10906
+ 5 10907
+ 4527 10908
= 10909 1
+ 276 10903
+ 1 10911
+ 4527 10907
+ 5 10913
= 10914 8
= 10913 1
+ 276 10902
+ 10398 10917
+ 4527 10906
+ 10415 10919
= 10920 10434
+ 4527 10441
+ 1168 10450
= 10922 10923
+ 5751 8
+ 5751 1
+ 5 10926
= 10925 10927
all 10928
spec 34 276 1639
spec 10929 3840 10930
spec 10924 117 10931
refl 10918
law 10933
subst 10921 10917 10847 10932 10934
+ 4527 10434
+ 10415 10450
= 10936 10937
spec 10929 10398 10930
spec 10938 10902 10939
subst 10916 10918 10848 10935 10940
refl 10912
law 10942
subst 10915 10911 10848 10941 10943
+ 4527 8
+ 5 10450
= 10945 10946
spec 10929 1 10930
spec 10947 10903 10948
subst 10910 10912 10849 10944 10949
+ 117 10529
+ 276 10951
+ 132 10532
+ 4527 10953
= 10954 10450
= 10953 1
+ 117 10528
+ 1 10957
+ 132 10531
+ 5 10959
= 10960 8
= 10959 1
+ 117 3840
+ 10398 10963
+ 132 1168
+ 10415 10965
= 10966 10434
= 133 3766
spec 15 117 1639
spec 10968 3840 10969
refl 10964
law 10971
subst 10967 10963 10902 10970 10972
+ 132 10434
+ 10415 133
= 10974 10975
+ 275 8
+ 5 1362
= 10977 10978
all 10979
spec 34 117 1639
spec 10980 10398 10981
spec 10976 3840 10982
subst 10962 10964 10903 10973 10983
refl 10958
law 10985
subst 10961 10957 10903 10984 10986
+ 132 8
+ 5 133
= 10988 10989
spec 10980 1 10981
spec 10990 10528 10991
subst 10956 10958 10904 10987 10992
refl 10952
law 10994
subst 10955 10951 10904 10993 10995
+ 10792 1
+ 4527 133
= 10997 10998
+ 5751 5
+ 11000 1
= 11001 10925
all 11002
spec 23 276 1639
spec 11003 117 11004
spec 10999 10529 11005
subst 10901 10952 10905 10996 11006
subst 10901 10905 10849 10950 11007
refl 10897
law 11009
subst 10900 10896 10849 11008 11010
+ 10793 1
+ 10416 10997
= 11012 11013
spec 10459 10400 10460
spec 11014 10529 11015
subst 10846 10897 10850 11011 11016
subst 10846 10850 10799 10895 11017
refl 10842
law 11019
subst 10845 10841 10799 11018 11020
+ 10794 1
+ 17 11012
= 11022 11023
spec 10471 10401 10472
spec 11024 10529 11025
subst 10796 10842 10800 11021 11026
subst 10796 10800 10405 10840 11027
+ 10402 9214
+ 10794 10389
= 11030 11022
= 10389 1
* 10521 1
* 10525 5
= 11034 1
* 10520 1
+ 55 11036
* 10524 5
+ 241 11038
= 11039 1
+ 1 11036
+ 5 11038
= 11042 8
= 11038 1
* 10397 1
+ 11045 1412
* 10414 5
+ 11047 3402
= 11048 1
+ 10398 1412
+ 10415 3402
= 11051 10434
= 1762 4413
spec 66 275 1639
spec 11053 1 11054
refl 11050
law 11056
subst 11052 1412 3840 11055 11057
+ 1 3402
= 11048 11059
= 11047 1
* 132 3840
* 275 1168
= 11063 1
* 2401 275
* 276 1
* 5 1412
= 11066 11067
spec 85 132 6669
spec 11068 275 11069
* 996 275
* 2771 611
= 11072 4413
= 1412 3840
spec 66 132 1639
spec 11074 1 11075
refl 11071
law 11077
subst 11073 996 2401 11076 11078
= 1 11072
* 2771 1
* 275 59
= 11081 11082
* 3402 1
* 611 59
= 11084 11085
all 11086
spec 86 132 1639
spec 11087 1 11088
spec 11083 275 11089
subst 11080 11071 11062 11090 11078
subst 11064 11071 11065 11079 11091
subst 11064 11065 10398 11070 11092
* 132 1412
* 275 3402
= 11095 1412
refl 11094
law 11097
subst 11096 1412 3840 11055 11098
* 10414 1
* 275 1762
= 11100 11101
spec 11087 275 11088
spec 11102 1 11103
subst 11061 11094 11062 11099 11104
subst 11061 11062 10398 11093 11105
refl 11046
law 11107
subst 11060 11045 10398 11106 11108
subst 11049 11050 10528 11058 11109
* 10524 1
+ 11100 1762
= 11111 11112
* 10685 1
* 10453 1
+ 11115 59
= 11114 11116
all 11117
spec 80 10397 1639
spec 11118 275 11119
spec 11113 1 11120
subst 11044 11046 10528 11110 11121
refl 11041
law 11123
subst 11043 11036 10528 11122 11124
+ 1 11038
= 11039 11126
refl 11037
law 11128
subst 11127 55 1 6154 11129
subst 11040 11041 10529 11125 11130
* 10525 1
+ 55 11111
= 11132 11133
spec 10736 10520 10737
spec 11134 1 11135
subst 11035 11037 10529 11131 11136
= 10389 64
subst 11138 8628 10521 10775 10392
subst 11032 11033 10529 11137 11139
refl 11029
law 11141
subst 11031 9214 10529 11140 11142
+ 1 10389
= 10395 11144
= 10386 1
= 10386 3766
= 10385 1
= 10385 70
refl 10380
law 11150
subst 11149 8628 10521 10775 11151
subst 11148 10555 10409 10601 11152
refl 10381
law 11154
subst 11147 10380 10409 11153 11155
subst 11146 10437 10402 10475 11156
+ 10381 9214
refl 11158
law 11159
subst 11145 10381 10402 11157 11160
subst 10396 11029 10791 11143 11161
subst 10396 10791 10405 11028 11162
subst 10396 10405 10374 10790 11163
subst 10388 9214 17 10394 11164
subst 10379 10381 611 10384 11165
mp 10375 10376 11166
intro 11167
mp 10372 1639 11168
intro 11169
gen 11170
mp 10366 1639 11171
intro 11172
dne 11173
mp 10363 1639 11174
intro 11175
gen 11176
mp 564 10358 11177
intro 11178
dne 11179
mp 578 10352 11180
intro 11181
intro 11182
intro 11183
gen 11184
gen 11185
gen 11186
gen 11187
gen 11188
mp 588 10345 11189
intro 11190
* 760 1447
+ 117 11192
= 11193 1
* 1 2398
* 1 3036
* 117 117
* 17 11197
* 1 11198
+ 17 3036
+ 5 11200
+ 11199 11201
+ 11196 11202
+ 11195 11203
+ 64 11204
* 5 1447
+ 11206 117
* 11207 312
+ 11208 17
= 1 11209
= 11209 1
+ 11199 11200
+ 11196 11212
+ 11195 11213
+ 64 11214
+ 11215 5
* 5 7007
* 5 2396
* 132 132
* 117 11219
* 5 11220
+ 117 2396
+ 11221 11222
+ 11218 11223
+ 11217 11224
+ 4057 11225
+ 11226 17
= 11227 1
+ 11214 5
+ 64 11229
+ 11225 17
+ 4057 11231
+ 4057 1
= 11232 11233
= 11231 1
+ 11213 5
+ 11195 11236
+ 11224 17
+ 11217 11238
+ 11217 1
= 11239 11240
= 11238 1
+ 11212 5
+ 11196 11243
+ 11223 17
+ 11218 11245
+ 11218 1
= 11246 11247
= 11245 1
+ 11200 5
+ 11199 11250
+ 11222 17
+ 11221 11252
+ 11221 1
= 11253 11254
= 11252 1
+ 5 3036
+ 17 11257
+ 117 25
+ 17 118
= 11259 11260
all 10990
spec 34 17 1639
spec 11262 5 11263
spec 11261 3036 11264
+ 3036 5
+ 17 11266
+ 2396 17
+ 117 11268
= 11269 118
+ 2396 1
+ 1 2396
= 11271 11272
spec 15 3036 1639
spec 11273 5 11274
refl 11267
law 11276
subst 11270 11266 11257 11275 11277
+ 11222 1
+ 117 11271
= 11279 11280
+ 8151 1
= 11282 10988
all 11283
spec 23 17 1639
spec 11284 3036 11285
spec 11281 5 11286
subst 11256 11267 11258 11278 11287
subst 11256 11258 11201 11265 11288
refl 11251
law 11290
subst 11255 11250 11201 11289 11291
+ 11223 1
+ 11221 11279
= 11293 11294
* 275 275
* 132 11296
* 17 11297
+ 11298 5
+ 11299 1
+ 11298 8
= 11300 11301
all 11302
spec 23 11199 1639
spec 11303 11200 11304
spec 11295 5 11305
subst 11249 11251 11202 11292 11306
refl 11244
law 11308
subst 11248 11243 11202 11307 11309
+ 11224 1
+ 11218 11293
= 11311 11312
* 17 10397
+ 11314 5
+ 11315 1
+ 11314 8
= 11316 11317
all 11318
spec 23 11196 1639
spec 11319 11212 11320
spec 11313 5 11321
subst 11242 11244 11203 11310 11322
refl 11237
law 11324
subst 11241 11236 11203 11323 11325
+ 11225 1
+ 11217 11311
= 11327 11328
* 17 891
+ 11330 5
+ 11331 1
+ 11330 8
= 11332 11333
all 11334
spec 23 11195 1639
spec 11335 11213 11336
spec 11329 5 11337
subst 11235 11237 11204 11326 11338
refl 11230
law 11340
subst 11234 11229 11204 11339 11341
+ 11226 1
+ 4057 11327
= 11343 11344
+ 11266 1
+ 3036 8
= 11346 11347
all 11348
spec 23 64 1639
spec 11349 11214 11350
spec 11345 5 11351
subst 11228 11230 11205 11342 11352
= 11209 42
= 11208 1
+ 11196 17
+ 64 11356
+ 51 117
* 11357 11358
+ 11218 117
+ 4057 11360
* 11361 10714
= 11362 1
+ 64 11195
+ 11364 11213
+ 4057 11217
+ 11366 1
+ 4057 11240
= 11367 11368
spec 11349 11195 11350
spec 11369 11213 11370
* 64 11358
* 11356 11358
+ 11372 11373
* 4057 10714
* 11360 10714
+ 11375 11376
= 11377 1
+ 11364 11373
+ 11366 11376
= 11380 11367
= 11376 1
+ 11196 11199
+ 11383 11200
+ 11218 11221
+ 11385 1
+ 11218 11254
= 11386 11387
spec 11319 11199 11320
spec 11388 11200 11389
* 11196 11358
* 17 11358
+ 11391 11392
* 11218 10714
* 117 10714
+ 11394 11395
= 11396 1
+ 11383 11392
+ 11385 11395
= 11399 11386
= 11395 1
+ 10568 3036
* 117 51
+ 11403 2396
= 11404 11272
spec 53 17 1639
refl 11402
law 11407
subst 11405 10568 17 11406 11408
* 117 318
+ 11403 360
= 11410 11411
* 132 8
+ 1456 996
= 11413 11414
all 11415
spec 74 17 1639
spec 11416 51 11417
spec 11412 117 11418
subst 11401 11402 11200 11409 11419
refl 11398
law 11421
subst 11400 11392 11200 11420 11422
+ 1 11395
= 11396 11424
= 11394 1
* 11196 51
* 11196 117
+ 11427 11428
* 11218 51
* 11218 132
+ 11430 11431
= 11432 1
+ 11196 11428
+ 11218 11431
= 11435 11247
= 11431 1
* 3036 117
* 1 11438
* 2396 132
* 5 11440
= 11441 59
* 2396 1
* 117 996
= 11443 11444
* 1456 1
* 132 59
= 11446 11447
all 11448
spec 86 17 1639
spec 11449 117 11450
spec 11445 117 11451
refl 11439
law 11453
subst 11442 11438 11198 11452 11454
* 11218 1
* 5 11443
= 11456 11457
spec 85 3036 6669
spec 11458 117 11459
subst 11437 11439 11199 11455 11460
refl 11434
law 11462
subst 11436 11428 11199 11461 11463
+ 1 11431
= 11432 11465
spec 53 11196 1639
refl 11429
law 11468
subst 11466 11427 11196 11467 11469
subst 11433 11434 11383 11464 11470
* 11218 318
+ 11430 11456
= 11472 11473
* 11314 8
* 11314 5
* 11314 1
+ 11476 11477
= 11475 11478
all 11479
spec 74 11196 1639
spec 11480 51 11481
spec 11474 117 11482
subst 11426 11429 11383 11471 11483
refl 11393
law 11485
subst 11425 11391 11383 11484 11486
subst 11397 11398 11384 11423 11487
* 11360 1
+ 11456 360
= 11489 11490
* 11315 1
+ 11477 59
= 11492 11493
all 11494
spec 80 11196 1639
spec 11495 17 11496
spec 11491 11358 11497
subst 11382 11393 11384 11488 11498
subst 11382 11384 11213 11390 11499
refl 11379
law 11501
subst 11381 11373 11213 11500 11502
+ 1 11376
= 11377 11504
= 11375 1
* 64 51
* 64 117
+ 11507 11508
* 4057 51
* 4057 132
+ 11510 11511
= 11512 1
+ 64 11508
+ 4057 11511
= 11515 11233
* 4057 1
* 5 70
= 11517 11518
spec 85 5 6669
spec 11519 117 11520
refl 11514
law 11522
subst 11516 11508 11195 11521 11523
+ 1 11511
= 11512 11525
spec 53 64 1639
refl 11509
law 11528
subst 11526 11507 64 11527 11529
subst 11513 11514 11364 11524 11530
* 4057 318
+ 11510 11517
= 11532 11533
* 3036 8
* 3036 5
* 3036 1
+ 11536 11537
= 11535 11538
all 11539
spec 74 64 1639
spec 11540 51 11541
spec 11534 117 11542
subst 11506 11509 11364 11531 11543
refl 11374
law 11545
subst 11505 11372 11364 11544 11546
subst 11378 11379 11365 11503 11547
* 11361 1
+ 11517 11489
= 11549 11550
* 11266 1
+ 11537 59
= 11552 11553
all 11554
spec 80 64 1639
spec 11555 11356 11556
spec 11551 11358 11557
subst 11363 11374 11365 11548 11558
subst 11363 11365 11215 11371 11559
* 11357 402
* 11361 312
= 11562 11549
= 312 1
+ 117 51
spec 10968 51 10969
= 1 10744
= 10744 1
+ 117 0
s 11569
= 10751 198
add0 117
law 11572
refl 11570
law 11574
subst 11571 11569 117 11573 11575
addS 117 0
law 11577
subst 11568 11570 402 11576 11578
refl 11565
law 11580
subst 11567 11565 402 11579 11581
subst 11564 11565 11358 11566 11582
refl 11561
law 11584
subst 11563 402 11358 11583 11585
* 1 312
= 11208 11587
= 11207 1
+ 64 11196
+ 11590 17
+ 4057 11218
+ 11592 1
+ 4057 11247
= 11593 11594
spec 11349 11196 11350
spec 11595 17 11596
= 11207 8333
= 11206 1
* 1 11257
* 5 25
+ 4057 59
= 11601 11602
spec 73 5 10619
spec 11603 3036 11604
= 11206 59
= 1447 1
= 1447 42
refl 544
law 11609
subst 11608 452 3036 3037 11610
subst 11607 11266 11257 11275 11611
refl 547
law 11613
subst 11606 544 11257 11612 11614
subst 11599 11600 11590 11605 11615
refl 548
law 11617
subst 11598 547 11590 11616 11618
subst 11589 11591 11357 11597 11619
refl 549
law 11621
subst 11588 548 11357 11620 11622
subst 11355 11561 11359 11586 11623
subst 11355 11359 11215 11560 11624
refl 550
law 11626
subst 11354 549 11215 11625 11627
subst 11211 11216 11205 11353 11628
subst 11210 550 11205 11629 11627
+ 11199 11257
+ 11196 11631
+ 11195 11632
+ 64 11633
+ 17 11634
+ 17 2396
+ 11221 11636
+ 11218 11637
+ 11217 11638
+ 4057 11639
+ 117 11640
= 11641 1
+ 17 11633
+ 64 11643
+ 117 11639
+ 4057 11645
= 11646 11233
= 11645 1
+ 17 11632
+ 11195 11649
+ 117 11638
+ 11217 11651
= 11652 11240
= 11651 1
+ 17 11631
+ 11196 11655
+ 117 11637
+ 11218 11657
= 11658 11247
= 11657 1
+ 11199 11258
+ 117 11636
+ 11221 11662
= 11663 11254
refl 11661
law 11665
subst 11664 11258 11201 11265 11666
+ 117 11254
+ 11221 118
= 11668 11669
spec 11262 11199 11263
spec 11670 11257 11671
subst 11660 11661 11202 11667 11672
refl 11656
law 11674
subst 11659 11655 11202 11673 11675
+ 117 11247
+ 11218 118
= 11677 11678
spec 11262 11196 11263
spec 11679 11631 11680
subst 11654 11656 11203 11676 11681
refl 11650
law 11683
subst 11653 11649 11203 11682 11684
+ 117 11240
+ 11217 118
= 11686 11687
spec 11262 11195 11263
spec 11688 11632 11689
subst 11648 11650 11204 11685 11690
refl 11644
law 11692
subst 11647 11643 11204 11691 11693
+ 117 11233
+ 4057 118
= 11695 11696
spec 11262 64 11263
spec 11697 11633 11698
subst 11642 11644 11205 11694 11699
= 11193 118
= 11192 1
+ 1 1238
+ 51 11703
* 11704 11257
* 5 132
+ 5 11706
+ 51 11707
* 11708 11636
= 11709 1
+ 11195 11383
+ 64 11711
+ 11257 11712
+ 11217 11385
+ 4057 11714
+ 11636 11715
= 11716 1
+ 11199 3036
+ 11196 11718
+ 11195 11719
+ 64 11720
+ 5 11721
+ 11221 2396
+ 11218 11723
+ 11217 11724
+ 4057 11725
+ 17 11726
= 11727 1
+ 5 11720
+ 64 11729
+ 17 11725
+ 4057 11731
= 11732 11233
= 11731 1
+ 5 11719
+ 11195 11735
+ 17 11724
+ 11217 11737
= 11738 11240
= 11737 1
+ 5 11718
+ 11196 11741
+ 17 11723
+ 11218 11743
= 11744 11247
+ 17 11254
+ 11221 25
= 11746 11747
spec 10822 11199 10823
spec 11748 3036 11749
refl 11742
law 11751
subst 11745 11741 11631 11750 11752
+ 17 11247
+ 11218 25
= 11754 11755
spec 10822 11196 10823
spec 11756 11718 11757
subst 11740 11742 11632 11753 11758
refl 11736
law 11760
subst 11739 11735 11632 11759 11761
+ 17 11240
+ 11217 25
= 11763 11764
spec 10822 11195 10823
spec 11765 11719 11766
subst 11734 11736 11633 11762 11767
refl 11730
law 11769
subst 11733 11729 11633 11768 11770
+ 17 11233
+ 4057 25
= 11772 11773
spec 10822 64 10823
spec 11774 11720 11775
subst 11728 11730 11634 11771 11776
+ 3036 11712
+ 5 11778
+ 2396 11715
+ 17 11780
= 11781 25
= 11780 1
+ 3036 11711
+ 64 11784
+ 2396 11714
+ 4057 11786
= 11787 11233
= 11786 1
+ 3036 11383
+ 11195 11790
+ 2396 11385
+ 11217 11792
= 11793 11240
= 11792 1
+ 3036 11199
+ 11196 11796
+ 2396 11221
+ 11218 11798
= 11799 11247
spec 11273 11199 11274
refl 11797
law 11802
subst 11800 11796 11718 11801 11803
+ 2396 11247
+ 11218 11271
= 11805 11806
+ 10397 8
+ 10397 1
+ 5 11809
= 11808 11810
all 11811
spec 34 3036 1639
spec 11812 11196 11813
spec 11807 11199 11814
subst 11795 11797 11719 11804 11815
refl 11791
law 11817
subst 11794 11790 11719 11816 11818
+ 2396 11240
+ 11217 11271
= 11820 11821
spec 11812 11195 11813
spec 11822 11383 11823
subst 11789 11791 11720 11819 11824
refl 11785
law 11826
subst 11788 11784 11720 11825 11827
+ 2396 11233
+ 4057 11271
= 11829 11830
spec 11812 64 11813
spec 11831 11711 11832
subst 11783 11785 11721 11828 11833
refl 11779
law 11835
subst 11782 11778 11721 11834 11836
+ 11636 1
+ 17 11271
= 11838 11839
spec 10471 3036 10472
spec 11840 11712 11841
subst 11717 11779 11722 11837 11842
subst 11717 11722 11634 11777 11843
* 51 11257
* 11703 11257
+ 11845 11846
* 51 11636
* 11707 11636
+ 11848 11849
= 11850 1
+ 11257 11846
+ 11636 11849
= 11853 11838
= 11849 1
+ 11195 11199
+ 11590 11856
+ 11217 11221
+ 11592 11858
= 11859 1
+ 11196 11856
+ 64 11861
+ 11218 11858
+ 4057 11863
= 11864 11233
+ 11218 11240
+ 11217 11247
= 11866 11867
+ 11314 1
+ 5 11869
= 11317 11870
all 11871
spec 34 11196 1639
spec 11872 11195 11873
spec 11868 11199 11874
refl 11862
law 11876
subst 11865 11861 11711 11875 11877
spec 11595 11856 11596
subst 11860 11862 11712 11878 11879
* 1238 11257
+ 11600 11881
* 5 11636
* 11706 11636
+ 11883 11884
= 11885 1
+ 11590 11881
+ 11592 11884
= 11888 11593
= 11884 1
* 1238 5
* 1238 3036
+ 11891 11892
* 11706 17
* 11706 2396
+ 11894 11895
= 11896 1
+ 11195 11892
+ 11217 11895
= 11899 11240
= 11895 1
* 117 3036
* 1 11902
* 132 2396
* 5 11904
= 11905 59
= 11904 1
* 452 117
* 1446 132
= 11909 2401
refl 11908
law 11911
subst 11910 452 3036 3037 11912
= 1 11909
* 1446 1
* 132 360
= 11915 11916
all 11083
spec 86 117 1639
spec 11918 17 11919
spec 11917 117 11920
subst 11914 11908 11902 11921 11912
subst 11907 11908 11438 11913 11922
subst 11907 11438 11198 11452 11923
refl 11903
law 11925
subst 11906 11902 11198 11924 11926
* 11706 1
* 5 996
= 11928 11929
spec 85 117 6669
spec 11930 3036 11931
subst 11901 11903 11199 11927 11932
refl 11898
law 11934
subst 11900 11892 11199 11933 11935
+ 1 11895
= 11896 11937
= 11894 1
* 1 153
* 5 151
= 11941 59
refl 11940
law 11943
subst 11942 153 2398 2404 11944
spec 11930 5 11931
subst 11939 11940 11195 11945 11946
refl 11893
law 11948
subst 11938 11891 11195 11947 11949
subst 11897 11898 11856 11936 11950
* 11706 25
+ 11894 11928
= 11952 11953
* 17 275
* 11955 8
* 11955 5
* 11955 1
+ 11957 11958
= 11956 11959
all 11960
spec 74 1238 1639
spec 11961 5 11962
spec 11954 3036 11963
subst 11890 11893 11856 11951 11964
refl 11887
law 11966
subst 11889 11881 11856 11965 11967
+ 1 11884
= 11885 11969
refl 11882
law 11971
subst 11970 11600 11590 11605 11972
subst 11886 11887 11857 11968 11973
* 11707 1
+ 59 11928
= 11975 11976
spec 79 1238 10645
spec 11977 11257 11978
subst 11855 11882 11857 11974 11979
subst 11855 11857 11712 11880 11980
refl 11852
law 11982
subst 11854 11846 11712 11981 11983
+ 1 11849
= 11850 11985
= 11848 1
* 51 3036
+ 241 11988
* 51 2396
+ 4868 11990
= 11991 1
+ 5 11988
+ 17 11990
= 11994 25
spec 56 3036 1639
refl 11993
law 11997
subst 11995 11988 3036 11996 11998
+ 1 11990
= 11991 12000
spec 56 5 1639
refl 11989
law 12003
subst 12001 241 5 12002 12004
subst 11992 11993 11257 11999 12005
* 51 25
+ 4868 55
= 12007 12008
* 51 8
+ 241 55
= 12010 12011
all 12012
spec 74 51 1639
spec 12013 5 12014
spec 12009 3036 12015
subst 11987 11989 11257 12006 12016
refl 11847
law 12018
subst 11986 11845 11257 12017 12019
subst 11851 11852 11713 11984 12020
* 11708 1
+ 55 11975
= 12022 12023
spec 10736 11703 10737
spec 12024 11257 12025
subst 11710 11847 11713 12021 12026
subst 11710 11713 11634 11844 12027
* 11704 544
* 11708 1447
= 12030 12022
refl 12029
law 12032
subst 12031 544 11257 11612 12033
* 1 1447
= 11192 12035
= 760 1
+ 11703 51
+ 11707 51
= 12039 1
+ 51 1238
+ 1 12041
+ 5 318
+ 51 8
= 12043 12044
spec 34 1 1639
spec 33 51 12046
spec 12045 1238 12047
+ 1238 51
+ 1 12049
+ 11706 51
+ 5 12051
= 12052 8
+ 11706 1
+ 1 11706
= 12054 12055
spec 15 1238 1639
spec 12056 51 12057
refl 12050
law 12059
subst 12053 12049 12041 12058 12060
+ 11707 1
+ 5 12054
= 12062 12063
spec 22 1238 10514
spec 12064 51 12065
subst 12040 12050 12042 12061 12066
subst 12040 12042 11704 12048 12067
s 11703
= 1 12039
+ 11703 0
s 12071
+ 11707 0
s 12073
= 12074 198
add0 11703
law 12076
refl 12072
law 12078
subst 12075 12071 11703 12077 12079
addS 11703 0
law 12081
subst 12040 12072 12069 12080 12082
refl 12038
law 12084
subst 12070 12038 12069 12083 12085
= 760 198
= 662 1
* 11358 1
* 10714 5
= 12090 1
+ 55 360
+ 241 1456
= 12093 1
+ 1 360
+ 5 1456
= 12096 8
spec 2402 1 2403
refl 12095
law 12099
subst 12097 360 1238 12098 12100
+ 1 1456
= 12093 12102
refl 12092
law 12104
subst 12103 55 1 6154 12105
subst 12094 12095 11703 12101 12106
* 10714 1
+ 55 996
= 12108 12109
spec 10736 117 10737
spec 12110 1 12111
subst 12091 12092 11703 12107 12112
= 662 64
refl 407
law 12115
subst 12114 402 11358 11583 12116
subst 12088 12089 11703 12113 12117
refl 543
law 12119
subst 12087 407 11703 12118 12120
subst 12037 12069 12038 12086 12121
subst 12037 12038 11704 12068 12122
refl 545
law 12124
subst 12036 543 11704 12123 12125
subst 11702 12029 11705 12034 12126
subst 11702 11705 11634 12028 12127
refl 546
law 12129
subst 11701 545 11634 12128 12130
subst 11194 11635 11205 11700 12131
subst 11194 11205 550 11630 12132
gen 12133
gen 12134
gen 12135
gen 12136
mp 555 11191 12137
intro 12138
imp 522 9934
all 12140
imp 12141 89
all 12142
imp 12143 89
imp 209 12144
all 12145
spec 12145 1 1639
mp 97 12147 6368
intro 12148
imp 406 9934
all 12150
imp 12151 89
all 12152
imp 12153 89
imp 339 12154
imp 12145 12155
all 12156
imp 6052 533
all 12158
imp 12159 89
all 12160
imp 12161 89
imp 102 12162
ind 12145
s 3659
* 12165 1
* 261 0
s 12167
= 12166 12168
imp 12169 89
all 12170
imp 12171 89
imp 6052 12172
all 12173
spec 12160 0 1639
mp 12174 12175 6075
intro 12176
intro 12177
mp 12163 12164 12178
spec 9173 5 9174
mp 107 12180 9176
mp 339 12181 1639
mp 209 1639 12182
* 8655 17
s 12184
= 9944 12185
imp 12186 89
all 12187
imp 12188 89
imp 5625 12189
all 12190
imp 12191 89
all 12192
imp 12193 89
* 483 5
= 12195 10144
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
= 118 117
imp 12202 89
all 12203
imp 12204 89
* 613 5
= 12206 10155
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 1135 12213
imp 10091 12214
imp 8653 12215
imp 2766 12216
imp 3649 1830
imp 351 12218
all 12219
* 779 5
s 10180
= 12221 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 339 12229
imp 8780 12230
imp 12220 12231
imp 8699 12232
all 12233
= 318 618
imp 12235 89
all 12236
imp 12237 89
imp 467 1978
imp 351 12239
all 12240
* 812 5
* 7933 1
s 12243
= 12242 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 339 12251
imp 478 12252
imp 12241 12253
imp 12238 12254
all 12255
all 12256
spec 499 117 1639
spec 12257 17 12258
spec 12234 17 12259
spec 12217 5 12260
mp 463 12261 1639
mp 474 12262 1639
spec 97 17 1639
mp 12205 12263 12264
mp 834 12265 1639
* 10285 17
s 12267
= 10313 12268
imp 12269 89
all 12270
imp 12271 89
imp 5640 12272
all 12273
imp 12274 89
all 12275
imp 12276 89
= 7 883
imp 12278 89
all 12279
imp 12280 89
* 8924 1
* 8955 17
s 12283
= 12282 12284
imp 12285 89
all 12286
imp 12287 89
imp 12281 12288
all 12289
imp 12290 89
all 12291
imp 12292 89
* 132 12268
+ 12294 17
* 10285 12295
s 12296
= 10313 12297
imp 12298 89
all 12299
imp 12300 89
imp 5640 12301
all 12302
* 17 10144
+ 12304 1
spec 12291 12305 1639
* 812 1
= 12307 5
imp 12308 89
all 12309
imp 12310 89
s 10389
* 9993 12312
* 117 12312
+ 12314 5
* 8655 12315
s 12316
= 1 12297
* 10285 1
s 12319
* 132 12320
+ 12321 1
* 10285 12322
s 12323
* 10287 12320
= 12324 12325
* 8955 1
s 12327
* 5 12328
+ 12329 1
* 8955 12330
s 12331
* 8955 5
s 12333
* 12334 12328
= 12332 12335
all 12336
spec 510 8655 1639
spec 12337 117 12338
spec 12326 5 12339
refl 12317
law 12341
subst 12318 12317 12313 12340 12342
imp 1494 89
* 10287 12268
= 10313 12345
imp 12346 89
all 12347
imp 12348 89
* 8955 275
s 12350
= 12307 12351
imp 12352 89
all 12353
imp 12354 89
* 12351 5
= 12307 12356
imp 12357 89
all 12358
imp 12359 89
imp 12355 12360
= 10237 17
imp 12362 89
all 12363
imp 12364 89
= 10237 69
imp 12366 89
all 12367
imp 12368 89
imp 12365 12369
all 12370
* 198 611
s 12372
spec 371 12373 1639
spec 12371 9993 12374
spec 12361 12312 12375
= 12282 12351
imp 12377 89
all 12378
imp 12379 89
imp 2770 12380
spec 12381 1 1639
spec 215 1 1639
spec 214 132 12383
spec 237 1 1639
spec 236 132 12385
mp 5640 12386 1639
mp 8080 12384 12387
mp 12344 12388 1639
mp 1455 12382 12389
mp 10317 12376 12390
mp 12349 1639 12391
intro 12392
* 8955 117
s 12394
* 12351 12395
= 12282 12396
imp 12397 89
all 12398
imp 12399 89
subst 1595 1 132 1639 3554
* 883 784
s 12402
* 12403 1
= 12404 5
imp 12405 89
all 12406
imp 12407 89
* 12312 9993
= 1 12345
* 10287 1
* 1 10287
= 12411 12412
spec 66 9993 1639
spec 12413 12312 12414
refl 12313
law 12416
subst 12410 12313 12409 12415 12417
* 7903 1
= 12419 12268
imp 12420 89
all 12421
imp 12422 89
= 12404 12395
imp 12424 89
all 12425
imp 12426 89
* 12395 5
= 12404 12428
imp 12429 89
all 12430
imp 12431 89
imp 12427 12432
* 1511 817
s 12434
* 12435 1
= 12436 17
imp 12437 89
all 12438
imp 12439 89
= 12436 69
imp 12441 89
all 12442
imp 12443 89
imp 12440 12444
all 12445
spec 371 7874 1639
spec 12446 12312 12447
spec 12433 9993 12448
* 7874 17
= 12450 12312
spec 12421 17 1639
mp 12451 12452 1639
intro 12453
mp 12423 12449 12454
subst 12408 12409 12313 12418 12455
subst 12400 132 1 12401 12456
mp 12349 1639 12457
intro 12458
mp 12344 12393 12459
intro 12460
dne 12461
subst 12311 12313 12317 12343 12462
intro 12463
gen 12464
mp 12303 12306 12465
intro 12466
mp 12293 1639 12467
intro 12468
gen 12469
mp 12198 1639 12470
intro 12471
dne 12472
mp 12277 1639 12473
intro 12474
gen 12475
mp 12201 12266 12476
intro 12477
dne 12478
mp 12194 1639 12479
intro 12480
gen 12481
mp 12143 12183 12482
intro 12483
dne 12484
intro 12485
intro 12486
gen 12487
mp 12157 12179 12488
mp 12146 12149 12489
intro 12490
intro 12491
gen 12492
gen 12493
mp 542 12139 12494
intro 12495
s 153
* 17 12497
+ 12498 5
* 117 12499
s 12500
= 12501 1
* 17 17
* 5 12503
* 1 12504
+ 1400 4057
+ 12505 12506
+ 51 12507
s 452
* 12509 12497
= 1 12510
= 12510 1
+ 51 4057
+ 51 1400
* 12513 12514
+ 51 3036
+ 51 2398
* 12516 12517
= 12518 1
+ 12505 4057
+ 12514 12520
* 5 11198
+ 12522 3036
+ 12517 12523
= 12524 1
+ 1400 12520
+ 51 12526
+ 2398 12523
+ 51 12528
= 12529 318
+ 12522 1
+ 2398 12531
+ 2398 1
+ 12522 12533
= 12532 12534
+ 7007 8
+ 7007 1
+ 5 12537
= 12536 12538
all 12539
spec 34 1400 1639
spec 12540 12505 12541
spec 12535 4057 12542
refl 12527
law 12544
subst 12530 12526 12507 12543 12545
+ 12517 1
+ 51 12533
= 12547 12548
+ 10732 1
= 12550 12044
all 12551
spec 23 51 1639
spec 12552 1400 12553
spec 12549 12520 12554
subst 12525 12527 12508 12546 12555
* 51 12514
* 4057 12514
+ 12557 12558
* 51 12517
* 3036 12517
+ 12560 12561
= 12562 1
+ 12514 12558
+ 12517 12561
= 12565 12547
= 12561 1
+ 4057 12505
+ 3036 1
+ 1 3036
= 12569 12570
spec 15 4057 1639
spec 12571 12505 12572
* 4057 1400
+ 11510 12574
* 3036 51
* 3036 2398
+ 12576 12577
= 12578 1
+ 4057 12574
+ 3036 12577
= 12581 12569
= 12577 1
* 1 12503
* 5 12584
* 5 11197
* 17 12586
= 12587 1
* 64 12503
spec 11519 12503 11520
* 59 12503
* 69 11197
* 1 11197
= 12592 12593
= 70 1400
spec 66 5 1639
spec 12595 1 12596
refl 12591
law 12598
subst 12594 59 64 12597 12599
= 1 12592
* 153 1
* 117 59
= 12602 12603
all 12604
spec 86 5 1639
spec 12605 1 12606
spec 84 12503 12607
subst 12601 12591 12585 12608 12599
subst 12588 12591 12589 12600 12609
subst 12588 12589 12505 12590 12610
* 17 1400
* 5 12612
* 117 2398
* 17 12614
= 12615 70
= 12614 1
* 1400 17
* 2398 1
* 5 360
= 12619 12620
spec 85 17 6669
spec 12621 17 12622
* 70 17
* 153 117
= 12625 1238
refl 12624
law 12627
subst 12626 70 1400 3268 12628
= 1 12625
spec 11449 1 11450
spec 12604 17 12631
subst 12630 12624 12612 12632 12628
subst 12617 12624 12618 12629 12633
subst 12617 12618 12584 12623 12634
refl 12613
law 12636
subst 12616 12612 12584 12635 12637
* 17 360
= 11537 12639
spec 12605 17 12606
spec 12640 1400 12641
subst 12583 12613 12585 12638 12642
subst 12583 12585 12505 12611 12643
refl 12580
law 12645
subst 12582 12574 12505 12644 12646
+ 1 12577
= 12578 12648
spec 53 4057 1639
refl 12575
law 12651
subst 12649 11510 4057 12650 12652
subst 12579 12580 12568 12647 12653
* 3036 318
+ 12576 11537
= 12655 12656
* 2396 8
* 2396 5
+ 12659 11443
= 12658 12660
all 12661
spec 74 4057 1639
spec 12662 51 12663
spec 12657 1400 12664
subst 12567 12575 12568 12654 12665
subst 12567 12568 12520 12573 12666
refl 12564
law 12668
subst 12566 12558 12520 12667 12669
+ 1 12561
= 12562 12671
= 12560 1
* 51 51
* 51 1400
+ 12674 12675
* 51 2398
+ 12674 12677
= 12678 1
+ 51 12675
+ 51 12677
= 12681 318
spec 56 1400 1639
refl 12680
law 12684
subst 12682 12675 1400 12683 12685
+ 1 12677
= 12678 12687
spec 56 51 1639
refl 12676
law 12690
subst 12688 12674 51 12689 12691
subst 12679 12680 12514 12686 12692
* 51 318
+ 12674 55
= 12694 12695
spec 12013 51 12014
spec 12696 1400 12697
subst 12673 12676 12514 12693 12698
refl 12559
law 12700
subst 12672 12557 12514 12699 12701
subst 12563 12564 12521 12670 12702
* 12516 1
+ 55 11537
= 12704 12705
spec 10736 4057 10737
spec 12706 12514 12707
subst 12519 12559 12521 12703 12708
subst 12519 12521 12508 12556 12709
* 12513 501
* 12516 12497
= 12712 12704
= 12497 1
+ 1400 51
+ 1 2398
= 12533 12716
spec 15 1400 1639
spec 12717 51 12718
s 1400
+ 2398 51
= 1 12721
= 12721 1
s 3272
+ 2398 0
s 12725
= 12726 198
refl 12724
law 12728
subst 12727 3272 1400 3274 12729
addS 1400 0
law 12731
subst 12723 12724 12720 12730 12732
refl 12715
law 12734
subst 12722 12715 12720 12733 12735
= 12497 198
refl 501
law 12738
subst 12737 70 1400 3268 12739
subst 12714 12720 12715 12736 12740
subst 12714 12715 12514 12719 12741
refl 12711
law 12743
subst 12713 501 12514 12742 12744
* 1 12497
= 12510 12746
= 12509 1
+ 4057 51
spec 12571 51 12572
s 4057
+ 3036 51
= 1 12752
= 12752 1
+ 4057 0
s 12755
+ 3036 0
s 12757
= 12758 198
add0 4057
law 12760
refl 12756
law 12762
subst 12759 12755 4057 12761 12763
addS 4057 0
law 12765
subst 12754 12756 12751 12764 12766
refl 12749
law 12768
subst 12753 12749 12751 12767 12769
= 12509 198
spec 3266 5 3267
refl 506
law 12773
subst 12771 69 4057 12772 12774
subst 12748 12751 12749 12770 12775
subst 12748 12749 12513 12750 12776
refl 507
law 12778
subst 12747 506 12513 12777 12779
subst 12512 12711 12515 12745 12780
subst 12512 12515 12508 12710 12781
subst 12511 507 12508 12782 12779
+ 12507 51
+ 2398 3036
+ 12522 12785
+ 12786 51
= 12787 1
+ 51 12506
+ 12505 12789
+ 12522 318
+ 51 12531
= 12791 12792
* 17 11220
+ 12794 8
+ 12794 1
+ 5 12796
= 12795 12797
all 12798
spec 34 12505 1639
spec 12799 51 12800
spec 12793 12506 12801
+ 12506 51
+ 12505 12803
+ 12785 51
+ 12522 12805
= 12806 12531
= 12805 1
+ 1400 12513
+ 2398 318
= 12810 12548
spec 12540 51 12541
spec 12811 4057 12812
+ 1400 12749
+ 2398 12752
= 12815 12533
refl 12814
law 12817
subst 12816 12749 12513 12750 12818
+ 12785 1
+ 2398 12569
= 12820 12821
+ 7007 5
+ 12823 1
= 12824 12536
all 12825
spec 23 1400 1639
spec 12826 4057 12827
spec 12822 51 12828
subst 12808 12814 12809 12819 12829
subst 12808 12809 12789 12813 12830
refl 12804
law 12832
subst 12807 12803 12789 12831 12833
+ 12786 1
+ 12522 12820
= 12835 12836
+ 12794 5
+ 12838 1
= 12839 12795
all 12840
spec 23 12505 1639
spec 12841 12506 12842
spec 12837 51 12843
subst 12788 12804 12790 12834 12844
subst 12788 12790 12508 12802 12845
s 12507
= 1 12787
+ 12507 0
s 12849
+ 12786 0
s 12851
= 12852 198
add0 12507
law 12854
refl 12850
law 12856
subst 12853 12849 12507 12855 12857
addS 12507 0
law 12859
subst 12788 12850 12847 12858 12860
refl 12784
law 12862
subst 12848 12784 12847 12861 12863
= 12501 198
= 12500 1
* 1 4057
+ 12867 5
+ 1 12868
* 17 12869
* 5 3036
+ 12871 17
+ 5 12872
* 117 12873
= 12874 1
* 17 12868
+ 70 12876
* 117 12872
+ 153 12878
= 12879 1
+ 1400 12876
+ 2398 12878
= 12882 12533
= 12878 1
* 17 12867
+ 12885 69
* 117 12871
+ 12887 452
= 12888 1
+ 12505 69
+ 12522 452
= 12891 12531
refl 12890
law 12893
subst 12892 69 4057 12772 12894
+ 1 452
= 12888 12896
= 12887 1
* 17 4057
* 1 12899
* 5 11902
= 12901 59
= 11902 1
* 4057 17
spec 12640 17 12641
* 69 17
= 11908 1238
refl 12906
law 12908
subst 12907 69 4057 12772 12909
= 1 11908
* 452 1
* 117 70
= 12912 12913
spec 11449 5 11450
spec 12914 17 12915
subst 12911 12906 12899 12916 12909
subst 12903 12906 12904 12910 12917
subst 12903 12904 12504 12905 12918
refl 12900
law 12920
subst 12902 12899 12504 12919 12921
* 1400 4057
spec 12621 4057 12622
* 70 4057
* 153 3036
= 12926 11196
refl 12925
law 12928
subst 12927 70 1400 3268 12929
= 1 12926
spec 12604 4057 12631
subst 12931 12925 12885 12932 12929
subst 12898 12925 12923 12930 12933
subst 12898 12923 12900 12924 12934
subst 12898 12900 12505 12922 12935
refl 12886
law 12937
subst 12897 12885 12505 12936 12938
subst 12889 12890 12520 12895 12939
+ 12871 1
* 117 12941
+ 12887 360
= 12942 12943
spec 11416 12867 11417
spec 12944 5 12945
subst 12884 12886 12520 12940 12946
refl 12881
law 12948
subst 12883 12876 12520 12947 12949
+ 1 12878
= 12879 12951
refl 12877
law 12953
subst 12952 70 1400 3268 12954
subst 12880 12881 12526 12950 12955
spec 11416 1 11417
spec 10581 12868 12957
subst 12875 12877 12526 12956 12958
subst 12875 12526 12507 12543 12959
= 12500 360
= 12499 1
+ 12868 1
+ 12872 5
= 12964 1
+ 12867 13
+ 12871 8
+ 5 12941
= 12967 12968
* 17 2396
+ 12970 8
+ 12970 1
+ 5 12972
= 12971 12973
all 12974
spec 34 12867 1639
spec 12975 1 12976
spec 12969 5 12977
+ 12867 8
+ 12871 18
= 12980 12941
refl 12979
law 12982
subst 12981 8 13 10780 12983
+ 12872 1
+ 12871 25
= 12985 12986
+ 12970 5
+ 12988 1
= 12989 12971
all 12990
spec 23 12867 1639
spec 12991 5 12992
spec 12987 1 12993
subst 12965 12979 12966 12984 12994
subst 12965 12966 12869 12978 12995
= 12499 13
= 12498 1
* 5 12514
* 17 12517
= 13000 1
+ 5 12867
spec 9908 12867 9909
* 5 1400
+ 10565 13004
* 17 2398
+ 10568 13006
= 13007 1
+ 5 13004
+ 17 13006
= 13010 25
= 13006 1
* 64 17
spec 11519 17 11520
* 59 17
* 69 117
= 13016 1238
refl 13015
law 13018
subst 13017 59 64 12597 13019
= 1 13016
spec 84 17 12607
subst 13021 13015 13004 13022 13019
subst 13012 13015 13013 13020 13023
subst 13012 13013 12867 13014 13024
refl 13009
law 13026
subst 13011 13004 12867 13025 13027
+ 1 13006
= 13007 13029
refl 13005
law 13031
subst 13030 10565 5 10591 13032
subst 13008 13009 13002 13028 13033
spec 10598 1400 10599
subst 13001 13005 13002 13034 13035
subst 13001 13002 12868 13003 13036
= 12498 70
refl 502
law 13039
subst 13038 501 12514 12742 13040
subst 12998 12999 12868 13037 13041
refl 503
law 13043
subst 12997 502 12868 13042 13044
subst 12962 12963 12869 12996 13045
refl 504
law 13047
subst 12961 503 12869 13046 13048
subst 12866 12870 12507 12960 13049
refl 505
law 13051
subst 12865 504 12507 13050 13052
subst 12502 12847 12784 12864 13053
subst 12502 12784 12508 12846 13054
subst 12502 12508 507 12783 13055
gen 13056
gen 13057
gen 13058
mp 511 12496 13059
intro 13060
* 7253 5
* 7874 1
s 13063
= 13062 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
= 58 275
imp 13072 89
all 13073
spec 8652 198 1639
spec 346 1 1639
mp 346 13075 13076
= 118 132
imp 13078 89
all 13079
imp 13080 89
imp 729 191
imp 8507 13082
spec 6065 17 6066
spec 13083 117 13084
+ 198 5
= 13086 17
spec 520 5 1639
+ 6 17
= 13089 1
+ 51 13
+ 173 5
= 1 13092
= 13092 1
+ 51 17
+ 13095 5
= 13096 1
+ 51 18
= 13098 318
refl 12044
law 13100
subst 13099 8 13 10780 13101
+ 13095 1
+ 51 25
= 13103 13104
spec 12552 5 12553
spec 13105 1 13106
subst 13097 12044 13091 13102 13107
= 13092 13
= 173 1
spec 9908 51 9909
+ 17 51
= 1 13112
= 13112 1
+ 17 0
s 13115
= 13116 198
add0 5
law 13118
refl 6257
law 13120
subst 13117 6256 5 13119 13121
addS 5 0
law 13123
subst 13114 6257 6 13122 13124
refl 6252
law 13126
subst 13113 6252 6 13125 13127
subst 13110 6252 10732 13111 13128
refl 7
law 13130
subst 13109 6 10732 13129 13131
subst 13094 12550 13091 13108 13132
subst 13093 7 13091 13133 13131
+ 318 5
spec 12552 1 12553
spec 12551 5 13136
= 13089 42
refl 13086
law 13139
subst 13138 198 318 6277 13140
subst 13090 13135 13091 13137 13141
subst 13090 13091 7 13134 13142
subst 13090 7 17 1639 13143
mp 13087 13088 13144
intro 13145
mp 522 13085 13146
mp 13081 13147 1639
mp 1135 13077 13148
* 8802 5
s 12419
= 13150 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
* 7253 1
* 7252 7252
* 7252 13160
s 13161
= 13159 13162
imp 13163 89
all 13164
= 318 7252
imp 13166 89
all 13167
imp 13168 89
spec 450 479 1639
= 318 662
imp 13171 89
all 13172
imp 13173 89
imp 351 13174
imp 3588 13175
spec 358 173 1639
spec 13176 275 13177
mp 3584 13178 10122
mp 8699 13179 1639
mp 13169 13170 13180
* 657 784
s 13182
* 13183 5
s 12404
= 13184 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
* 312 17
* 312 8801
* 13193 13194
+ 13195 5
* 8802 13196
= 13197 13151
imp 13198 89
all 13199
imp 13200 89
* 402 7252
* 3685 13202
+ 13203 1
spec 13190 13204 1639
* 7253 13204
* 7874 13203
s 13207
= 13206 13208
spec 13199 13203 1639
= 13197 1
* 7253 13203
+ 13212 13159
* 8802 13195
+ 13214 13150
= 13215 1
+ 13212 13162
* 8801 8801
* 8801 13218
s 13219
+ 13214 13220
= 13221 1
* 612 13203
s 13223
+ 13212 13224
* 7812 13195
s 13226
+ 13214 13227
= 13228 1
+ 7253 612
* 13230 13203
s 13231
+ 8802 7812
* 13233 13195
s 13234
* 1 13195
s 13236
= 13235 13237
= 1 7903
= 7903 1
+ 402 173
* 13241 611
s 13242
+ 312 402
* 13244 618
s 13245
= 13246 1
+ 7252 612
s 13248
= 1 13233
+ 8802 1
+ 8801 1
s 13252
= 13251 13253
spec 11 7252 1639
spec 13254 612 13255
refl 13230
law 13257
subst 13250 13230 13249 13256 13258
= 13246 198
* 13244 1
+ 665 407
= 13261 13262
+ 657 5
* 13264 1
+ 9392 59
= 13265 13266
all 13267
spec 80 402 1639
spec 13268 173 13269
spec 13263 611 13270
refl 13243
law 13272
subst 13260 13242 13248 13271 13273
subst 13247 13249 13230 13259 13274
s 4512
= 7903 13276
+ 402 17
s 13278
= 1 13244
addS 402 17
law 13281
refl 13241
law 13283
subst 13280 13241 13279 13282 13284
= 657 198
+ 312 117
= 1 13287
refl 13278
law 13289
subst 13288 13278 132 1639 13290
refl 312
law 13292
subst 13286 132 13278 13291 13293
subst 10743 13279 13241 13285 13294
refl 7874
law 13296
subst 13277 312 13241 13295 13297
subst 13240 13243 13230 13275 13298
subst 13239 7874 13230 13299 13297
refl 13232
law 13301
subst 13238 13230 7874 13300 13302
+ 13212 13223
s 13304
+ 13214 13226
s 13306
= 13307 198
= 1 13234
* 13233 1
* 8802 1
* 7812 1
+ 13311 13312
= 13310 13313
+ 13183 5
* 13315 1
* 13183 1
+ 13317 59
= 13316 13318
all 13319
spec 80 7253 1639
spec 13320 612 13321
spec 13314 13203 13322
refl 13231
law 13324
subst 13309 13231 13304 13323 13325
refl 13305
law 13327
subst 13308 13304 13231 13326 13328
addS 13212 13223
law 13330
subst 13229 13305 13232 13329 13331
subst 13229 13232 13208 13303 13332
+ 13214 198
= 13221 13334
= 1 13226
= 13226 1
* 173 3685
* 611 13202
* 13338 13339
* 618 13194
* 1 13341
= 13342 13219
* 402 13193
= 1 13344
= 13344 1
* 402 3671
* 402 17
* 312 13348
= 13349 665
refl 13347
law 13351
subst 13350 3671 611 1639 13352
+ 12871 2398
+ 4057 13354
+ 5 13355
= 1 13349
= 13349 1
+ 5 4057
* 11358 13359
* 10714 11200
= 13361 1
+ 13359 13354
+ 11200 1
+ 17 12569
= 13364 13365
spec 10471 4057 10472
spec 13366 13354 13367
* 51 13359
* 117 13359
+ 13369 13370
* 51 11200
* 132 11200
+ 13372 13373
= 13374 1
+ 13359 13370
+ 11200 13373
= 13377 13364
= 13373 1
+ 2398 12871
+ 1 7007
= 12537 13381
spec 15 2398 1639
spec 13382 12871 13383
* 117 4057
+ 153 13385
* 132 3036
+ 151 13387
= 13388 1
+ 2398 13385
+ 7007 13387
= 13391 12537
= 13387 1
* 5 452
* 17 1446
= 13395 70
refl 13394
law 13397
subst 13396 452 3036 3037 13398
* 2398 17
* 7007 1
* 17 996
= 13401 13402
spec 12605 117 12606
spec 13403 17 13404
* 153 17
* 151 117
= 13407 1238
refl 13406
law 13409
subst 13408 153 2398 2404 13410
= 1 13407
* 151 1
* 132 70
= 13413 13414
spec 11918 5 11919
spec 13415 17 13416
subst 13412 13406 13385 13417 13410
subst 13393 13406 13400 13411 13418
subst 13393 13400 13394 13405 13419
subst 13393 13394 12871 13399 13420
refl 13390
law 13422
subst 13392 13385 12871 13421 13423
+ 1 13387
= 13388 13425
refl 13386
law 13427
subst 13426 153 2398 2404 13428
subst 13389 13390 13380 13424 13429
* 132 25
+ 151 996
= 13431 13432
* 275 8
+ 2771 1412
= 13434 13435
all 13436
spec 74 117 1639
spec 13437 5 13438
spec 13433 4057 13439
subst 13379 13386 13380 13430 13440
subst 13379 13380 13354 13384 13441
refl 13376
law 13443
subst 13378 13370 13354 13442 13444
+ 1 13373
= 13374 13446
= 13372 1
* 51 4057
+ 241 13449
+ 4868 11988
= 13451 1
+ 5 13449
+ 17 11988
= 13454 25
spec 56 4057 1639
refl 13453
law 13457
subst 13455 13449 4057 13456 13458
+ 1 11988
= 13451 13460
refl 13450
law 13462
subst 13461 241 5 12002 13463
subst 13452 13453 13359 13459 13464
spec 12009 4057 12015
subst 13448 13450 13359 13465 13466
refl 13371
law 13468
subst 13447 13369 13359 13467 13469
subst 13375 13376 13363 13445 13470
spec 12110 13359 12111
subst 13362 13371 13363 13471 13472
subst 13362 13363 13356 13368 13473
* 11358 3671
* 10714 13348
= 13476 12108
= 13348 1
* 13095 5
* 11358 17
= 13480 1
+ 241 69
+ 4868 452
= 13483 1
+ 5 69
+ 17 452
= 13486 25
refl 13485
law 13488
subst 13487 69 4057 12772 13489
= 13483 12896
refl 13482
law 13492
subst 13491 241 5 12002 13493
subst 13484 13485 13359 13490 13494
= 12089 12092
spec 10736 17 10737
spec 13496 5 13497
subst 13481 13482 13359 13495 13498
= 13348 1400
= 402 1
spec 8334 51 8335
= 1 11565
= 11565 1
= 11570 198
add0 17
law 13506
refl 13116
law 13508
subst 13505 13115 17 13507 13509
addS 17 0
law 13511
subst 13504 13116 173 13510 13512
refl 13112
law 13514
subst 13503 13112 173 13513 13515
subst 13501 13112 13095 13502 13516
refl 3671
law 13518
subst 13500 173 13095 13517 13519
subst 13478 13479 13359 13499 13520
refl 13475
law 13522
subst 13477 3671 13359 13521 13523
* 1 13348
= 13349 13525
subst 13526 402 11358 11583 13352
subst 13358 13475 13360 13524 13527
subst 13358 13360 13356 13474 13528
subst 13357 13347 13356 13529 13352
+ 5 2398
* 13095 13531
+ 17 7007
* 11358 13533
= 13534 1
+ 4057 12871
+ 13531 13536
+ 3036 12970
+ 13533 13538
= 13539 1
+ 2398 13536
+ 5 13541
+ 7007 13538
+ 17 13543
= 13544 25
= 13543 1
+ 4057 13380
+ 7007 12970
+ 3036 13548
= 13549 12569
refl 13547
law 13551
subst 13550 13380 13354 13384 13552
+ 7007 12569
+ 3036 12537
= 13554 13555
+ 891 8
+ 891 1
+ 5 13558
= 13557 13559
all 13560
spec 34 2398 1639
spec 13561 4057 13562
spec 13556 12871 13563
subst 13546 13547 13355 13553 13564
refl 13542
law 13566
subst 13545 13541 13355 13565 13567
+ 13533 1
+ 17 12537
= 13569 13570
spec 10471 2398 10472
spec 13571 13536 13572
subst 13540 13542 13356 13568 13573
* 51 13531
* 17 13531
+ 13575 13576
* 51 13533
* 117 13533
+ 13578 13579
= 13580 1
+ 13531 13576
+ 13533 13579
= 13583 13569
= 13579 1
+ 69 13006
* 117 7007
+ 452 13587
= 13588 1
+ 4057 13006
+ 3036 13587
= 13591 12569
= 13587 1
* 4057 117
spec 12640 117 12641
* 452 132
= 13596 2401
refl 13016
law 13598
subst 13597 69 4057 12772 13599
= 1 13596
spec 12914 117 12915
subst 13601 13016 13006 13602 13599
subst 13593 13016 13594 13600 13603
subst 13593 13594 12871 13595 13604
refl 13590
law 13606
subst 13592 13006 12871 13605 13607
+ 1 13587
= 13588 13609
refl 13586
law 13611
subst 13610 69 4057 12772 13612
subst 13589 13590 13536 13608 13613
* 117 25
+ 452 360
= 13615 13616
spec 11416 5 11417
spec 13617 2398 13618
subst 13585 13586 13536 13614 13619
refl 13582
law 13621
subst 13584 13576 13536 13620 13622
+ 1 13579
= 13580 13624
= 13578 1
+ 241 12677
* 51 7007
+ 4868 13628
= 13629 1
+ 5 12677
+ 17 13628
= 13632 25
spec 56 2398 1639
refl 13631
law 13635
subst 13633 12677 2398 13634 13636
+ 1 13628
= 13629 13638
refl 13627
law 13640
subst 13639 241 5 12002 13641
subst 13630 13631 13531 13637 13642
spec 12009 2398 12015
subst 13626 13627 13531 13643 13644
refl 13577
law 13646
subst 13625 13575 13531 13645 13647
subst 13581 13582 13537 13623 13648
spec 13496 13531 13497
subst 13535 13577 13537 13649 13650
subst 13535 13537 13356 13574 13651
* 13095 3685
* 11358 13193
= 13654 12089
= 13193 1
* 11358 5
* 10714 17
= 13658 1
+ 241 153
+ 4868 151
= 13661 1
+ 5 153
+ 17 151
= 13664 25
refl 13663
law 13666
subst 13665 153 2398 2404 13667
+ 1 151
= 13661 13669
refl 13660
law 13671
subst 13670 241 5 12002 13672
subst 13662 13663 13531 13668 13673
spec 12110 5 12111
subst 13659 13660 13531 13674 13675
= 13193 1400
refl 3685
law 13678
subst 13677 402 11358 11583 13679
subst 13656 13657 13531 13676 13680
refl 13653
law 13682
subst 13655 3685 13531 13681 13683
* 1 13193
= 13344 13685
refl 13338
law 13687
subst 13686 173 13095 13517 13688
subst 13346 13653 13532 13684 13689
subst 13346 13532 13356 13652 13690
subst 13346 13356 13347 13530 13691
subst 13346 13347 7252 13353 13692
subst 13345 13338 7252 13693 13688
* 8801 1
= 13695 13219
= 1 13341
= 13341 1
* 611 402
* 13699 7252
* 618 312
* 13701 8801
* 1 8801
= 13702 13703
spec 6660 402 6661
refl 13700
law 13706
subst 13704 13699 7252 13705 13707
= 1 13702
* 13701 1
* 618 665
= 13710 13711
spec 6686 402 6687
spec 13712 7252 13713
subst 13709 13700 13339 13714 13707
subst 13698 13700 13160 13708 13715
refl 13339
law 13717
subst 13697 13339 13160 13716 13718
refl 13161
law 13720
subst 13696 13160 13339 13719 13721
subst 13343 7252 13338 13694 13722
* 13193 1
* 7812 13724
* 13344 1910
= 13725 13726
* 7858 59
* 662 2037
= 13728 13729
all 13730
* 4782 59
* 957 70
= 13732 13733
all 13734
all 13735
spec 458 173 1639
spec 13736 611 13737
spec 13731 3685 13738
spec 13727 13202 13739
subst 13337 13340 13161 13723 13740
refl 13223
law 13742
subst 13336 13223 13161 13741 13743
refl 13217
law 13745
subst 13335 13161 13223 13744 13746
subst 13222 13225 13208 13333 13747
+ 13214 1
= 13215 13749
refl 13213
law 13751
subst 13750 13159 13162 1639 13752
subst 13216 13217 13208 13748 13753
+ 13195 1
* 8802 13755
+ 13214 13311
= 13756 13757
* 13183 8
+ 13184 13317
= 13759 13760
all 13761
spec 74 7253 1639
spec 13762 13203 13763
spec 13758 1 13764
subst 13211 13213 13208 13754 13765
mp 13209 13210 13766
intro 13767
mp 13201 13205 13768
intro 13769
mp 13192 1639 13770
intro 13771
gen 13772
mp 13165 13181 13773
intro 13774
dne 13775
mp 13158 1639 13776
intro 13777
gen 13778
mp 13074 13149 13779
intro 13780
dne 13781
mp 13071 1639 13782
intro 13783
gen 13784
mp 338 1639 13785
intro 13786
dne 13787
intro 13788
intro 13789
intro 13790
intro 13791
gen 13792
gen 13793
gen 13794
gen 13795
mp 500 13061 13796
intro 13797
* 1446 69
= 13799 1
* 117 83
* 117 69
* 132 13802
= 13803 1
* 117 11518
* 151 153
= 1 13806
spec 13415 70 13416
refl 454
law 13809
subst 13807 454 13805 13808 13810
= 13803 996
= 13802 1
* 17 153
= 1 13814
= 13814 1
= 13814 70
refl 11518
law 13818
subst 13817 70 1400 3268 13819
subst 13816 13004 12867 13025 13820
subst 13815 11518 12867 13821 13819
* 17 64
= 13385 1
* 1 69
= 13394 59
refl 13825
law 13827
subst 13826 69 4057 12772 13828
* 1400 5
spec 12621 5 12622
* 70 5
= 13406 1400
refl 13832
law 13834
subst 13833 70 1400 3268 13835
= 1 13406
spec 12604 5 12631
subst 13837 13832 13823 13838 13835
subst 13824 13832 13830 13836 13839
subst 13824 13830 13825 13831 13840
subst 13824 13825 12867 13829 13841
= 13802 360
refl 83
law 13844
subst 13843 59 64 12597 13845
subst 13813 13823 12867 13842 13846
subst 13813 12867 11518 13822 13847
refl 13801
law 13849
subst 13812 83 11518 13848 13850
subst 13804 13805 454 13811 13851
spec 11917 59 11920
subst 13800 13801 454 13852 13853
gen 13854
gen 13855
gen 13856
gen 13857
mp 459 13798 13858
intro 13859
* 17 12503
s 13861
= 3674 13862
imp 13863 89
all 13864
imp 13865 89
s 59
* 6 13867
= 13868 445
spec 13864 13867 1639
s 64
* 198 13871
* 1 1
* 1 13873
s 13874
= 13872 13875
* 6 5
s 13877
* 7491 13878
= 13879 1
+ 13873 13874
+ 13873 13881
+ 13873 13882
+ 1 13883
+ 1 13884
+ 1 13885
+ 51 13886
+ 51 13887
* 198 198
* 198 13889
s 13890
* 6 6
* 6 13892
s 13893
= 1 13894
= 13894 1
+ 13887 51
+ 443 444
+ 443 13898
+ 443 13899
+ 5 13900
+ 5 13901
+ 5 13902
+ 51 13903
+ 13904 51
= 13905 1
+ 13886 51
+ 51 13907
+ 13903 51
+ 51 13909
= 13910 318
= 13909 1
+ 51 13885
+ 1 13913
spec 12045 13885 12047
+ 13885 51
+ 1 13916
+ 13902 51
+ 5 13918
= 13919 8
= 13918 1
+ 51 13884
+ 1 13922
spec 12045 13884 12047
+ 13884 51
+ 1 13925
+ 13901 51
+ 5 13927
= 13928 8
= 13927 1
+ 51 13883
+ 1 13931
spec 12045 13883 12047
+ 13883 51
+ 1 13934
+ 13900 51
+ 5 13936
= 13937 8
= 13936 1
+ 51 13882
+ 13873 13940
+ 443 318
+ 443 1
+ 51 13943
= 13942 13944
+ 12503 8
+ 12503 1
+ 5 13947
= 13946 13948
all 13949
spec 34 13873 1639
spec 13950 51 13951
spec 13945 13882 13952
+ 13882 51
+ 13873 13954
+ 13899 51
+ 443 13956
= 13957 13943
= 13956 1
+ 51 13881
+ 13873 13960
spec 13945 13881 13952
+ 13881 51
+ 13873 13963
+ 13898 51
+ 443 13965
= 13966 13943
= 13965 1
+ 51 13874
+ 13873 13969
spec 13945 13874 13952
+ 13874 51
+ 13873 13972
+ 444 51
+ 443 13974
= 13975 13943
+ 444 1
+ 1 444
= 13977 13978
spec 15 13874 1639
spec 13979 51 13980
refl 13973
law 13982
subst 13976 13972 13969 13981 13983
+ 13898 1
+ 443 13977
= 13985 13986
+ 12503 5
+ 13988 1
= 13989 13946
all 13990
spec 23 13873 1639
spec 13991 13874 13992
spec 13987 51 13993
subst 13968 13973 13970 13984 13994
subst 13968 13970 13960 13971 13995
refl 13964
law 13997
subst 13967 13963 13960 13996 13998
+ 13899 1
+ 443 13985
= 14000 14001
spec 13991 13881 13992
spec 14002 51 14003
subst 13959 13964 13961 13999 14004
subst 13959 13961 13940 13962 14005
refl 13955
law 14007
subst 13958 13954 13940 14006 14008
+ 13900 1
+ 443 14000
= 14010 14011
spec 13991 13882 13992
spec 14012 51 14013
subst 13939 13955 13941 14009 14014
subst 13939 13941 13931 13953 14015
refl 13935
law 14017
subst 13938 13934 13931 14016 14018
+ 13901 1
+ 5 14010
= 14020 14021
spec 22 13883 10514
spec 14022 51 14023
subst 13930 13935 13932 14019 14024
subst 13930 13932 13922 13933 14025
refl 13926
law 14027
subst 13929 13925 13922 14026 14028
+ 13902 1
+ 5 14020
= 14030 14031
spec 22 13884 10514
spec 14032 51 14033
subst 13921 13926 13923 14029 14034
subst 13921 13923 13913 13924 14035
refl 13917
law 14037
subst 13920 13916 13913 14036 14038
+ 13903 1
+ 5 14030
= 14040 14041
spec 22 13885 10514
spec 14042 51 14043
subst 13912 13917 13914 14039 14044
subst 13912 13914 13887 13915 14045
refl 13908
law 14047
subst 13911 13907 13887 14046 14048
+ 13904 1
+ 51 14040
= 14050 14051
spec 12552 13886 12553
spec 14052 51 14053
subst 13906 13908 13888 14049 14054
s 13887
= 1 13905
+ 13887 0
s 14058
+ 13904 0
s 14060
= 14061 198
add0 13887
law 14063
refl 14059
law 14065
subst 14062 14058 13887 14064 14066
addS 13887 0
law 14068
subst 13906 14059 14056 14067 14069
refl 13897
law 14071
subst 14057 13897 14056 14070 14072
= 13894 198
= 13893 1
+ 1 13873
+ 1 14076
+ 51 14077
* 318 14078
+ 5 443
+ 5 14080
+ 51 14081
* 10732 14082
= 14083 1
+ 1 13882
+ 14078 14085
+ 5 13899
+ 14082 14087
= 14088 1
+ 14077 14085
+ 51 14090
+ 14081 14087
+ 51 14092
= 14093 318
= 14092 1
+ 14076 14085
+ 1 14096
+ 14080 14087
+ 5 14098
= 14099 8
= 14098 1
+ 13873 14085
+ 1 14102
+ 443 14087
+ 5 14104
= 14105 8
+ 443 8
+ 5 13943
= 14107 14108
spec 13950 1 13951
spec 14109 13882 14110
refl 14103
law 14112
subst 14106 14102 13884 14111 14113
+ 14080 1
= 14115 14108
spec 22 13873 10514
spec 14116 14085 14117
subst 14101 14103 13885 14114 14118
refl 14097
law 14120
subst 14100 14096 13885 14119 14121
+ 14081 1
+ 5 14115
= 14123 14124
spec 22 14076 10514
spec 14125 14085 14126
subst 14095 14097 13886 14122 14127
refl 14091
law 14129
subst 14094 14090 13886 14128 14130
+ 14082 1
+ 51 14123
= 14132 14133
spec 12552 14077 12553
spec 14134 14085 14135
subst 14089 14091 13887 14131 14136
* 51 14078
* 1 14078
+ 14138 14139
* 51 14082
* 5 14082
+ 14141 14142
= 14143 1
+ 14078 14139
+ 14082 14142
= 14146 14132
= 14142 1
* 1 14077
+ 52 14149
* 5 14081
+ 10565 14151
= 14152 1
+ 1 14149
+ 5 14151
= 14155 8
= 14151 1
* 1 14076
+ 13873 14158
* 5 14080
+ 443 14160
= 14161 13943
* 5 8
+ 443 59
= 14163 14164
spec 73 1 10619
spec 14165 13873 14166
refl 14159
law 14168
subst 14162 14158 13881 14167 14169
spec 14165 14076 14166
subst 14157 14159 13882 14170 14171
refl 14154
law 14173
subst 14156 14149 13882 14172 14174
+ 1 14151
= 14152 14176
refl 14150
law 14178
subst 14177 52 1 10627 14179
subst 14153 14154 14085 14175 14180
spec 10634 14077 10635
subst 14148 14150 14085 14181 14182
refl 14145
law 14184
subst 14147 14139 14085 14183 14185
+ 1 14142
= 14143 14187
= 14141 1
* 51 14077
+ 12674 14190
* 51 14081
+ 12674 14192
= 14193 1
+ 51 14190
+ 51 14192
= 14196 318
= 14192 1
* 51 14076
+ 55 14199
* 51 14080
+ 241 14201
= 14202 1
+ 1 14199
+ 5 14201
= 14205 8
= 14201 1
* 51 13873
+ 55 14208
* 51 443
+ 241 14210
= 14211 1
+ 1 14208
+ 5 14210
= 14214 8
spec 56 13873 1639
refl 14213
law 14217
subst 14215 14208 13873 14216 14218
+ 1 14210
= 14211 14220
refl 14209
law 14222
subst 14221 55 1 6154 14223
subst 14212 14213 14076 14219 14224
spec 12013 1 12014
spec 12012 13873 14226
subst 14207 14209 14076 14225 14227
refl 14204
law 14229
subst 14206 14199 14076 14228 14230
+ 1 14201
= 14202 14232
refl 14200
law 14234
subst 14233 55 1 6154 14235
subst 14203 14204 14077 14231 14236
spec 12012 14076 14226
subst 14198 14200 14077 14237 14238
refl 14195
law 14240
subst 14197 14190 14077 14239 14241
+ 1 14192
= 14193 14243
refl 14191
law 14245
subst 14244 12674 51 12689 14246
subst 14194 14195 14078 14242 14247
spec 12696 14077 12697
subst 14189 14191 14078 14248 14249
refl 14140
law 14251
subst 14188 14138 14078 14250 14252
subst 14144 14145 14086 14186 14253
spec 10736 1 10737
spec 10735 14078 14255
subst 14084 14140 14086 14254 14256
subst 14084 14086 13887 14137 14257
* 318 13889
* 10732 13892
= 14260 10733
= 13892 1
* 318 318
* 10732 10732
= 14264 1
+ 318 14076
spec 12551 14076 13136
* 1 318
+ 12694 14268
* 51 10732
* 5 10732
+ 14270 14271
= 14272 1
+ 318 14268
+ 10732 14271
= 14275 12550
= 14271 1
+ 52 13873
+ 10565 443
+ 1 443
= 14279 14280
refl 14278
law 14282
subst 14281 52 1 10627 14283
spec 10634 1 10635
subst 14277 14278 14076 14284 14285
refl 14274
law 14287
subst 14276 14268 14076 14286 14288
+ 1 14271
= 14272 14290
= 14270 1
+ 12674 241
= 14293 1
+ 51 55
+ 51 241
= 14296 318
refl 14295
law 14298
subst 14297 55 1 6154 14299
+ 1 241
= 14293 14301
refl 12695
law 14303
subst 14302 12674 51 12689 14304
subst 14294 14295 318 14300 14305
spec 12696 1 12697
subst 14292 12695 318 14306 14307
refl 14269
law 14309
subst 14291 12694 318 14308 14310
subst 14273 14274 14266 14289 14311
spec 10735 318 14255
subst 14265 14269 14266 14312 14313
subst 14265 14266 14078 14267 14314
* 318 198
* 10732 6
= 14317 10733
refl 14316
law 14319
subst 14318 198 318 6277 14320
* 1 6
= 13892 14322
refl 13889
law 14324
subst 14323 198 318 6277 14325
subst 14262 14316 14263 14321 14326
subst 14262 14263 14078 14315 14327
refl 14259
law 14329
subst 14261 13889 14078 14328 14330
* 1 13892
= 13893 14332
refl 13890
law 14334
subst 14333 198 318 6277 14335
subst 14075 14259 14079 14331 14336
subst 14075 14079 13887 14258 14337
refl 13891
law 14339
subst 14074 13890 13887 14338 14340
subst 13896 14056 13897 14073 14341
subst 13896 13897 13888 14055 14342
subst 13895 13891 13888 14343 14340
+ 51 318
+ 51 14076
* 14345 14346
+ 51 10732
+ 51 14080
* 14348 14349
= 14350 1
+ 1 14085
+ 51 14352
+ 14346 14353
+ 5 14087
+ 51 14355
+ 14349 14356
= 14357 1
+ 14076 14353
+ 51 14359
+ 14080 14356
+ 51 14361
= 14362 318
= 14361 1
+ 13873 14353
+ 1 14365
+ 443 14356
+ 5 14367
= 14368 8
= 14367 1
+ 13873 14352
+ 51 14371
+ 443 14355
+ 51 14373
= 14374 318
= 14373 1
spec 14109 14085 14110
subst 14376 14103 13885 14114 14377
refl 14372
law 14379
subst 14375 14371 13885 14378 14380
spec 13945 14352 13952
subst 14370 14372 13913 14381 14382
refl 14366
law 14384
subst 14369 14365 13913 14383 14385
spec 14116 14353 14117
subst 14364 14366 13914 14386 14387
subst 14364 13914 13887 13915 14388
refl 14360
law 14390
subst 14363 14359 13887 14389 14391
+ 14349 1
+ 51 14115
= 14393 14394
spec 12552 14076 12553
spec 14395 14353 14396
subst 14358 14360 13888 14392 14397
* 51 14346
* 318 14346
+ 14399 14400
* 51 14349
* 10732 14349
+ 14402 14403
= 14404 1
+ 14346 14400
+ 14349 14403
= 14407 14393
= 14403 1
+ 1 13881
+ 14346 14410
+ 5 13898
+ 14349 14412
= 14413 1
+ 14076 14410
+ 51 14415
+ 14080 14412
+ 51 14417
= 14418 318
= 14417 1
+ 13873 14410
+ 1 14421
+ 443 14412
+ 5 14423
= 14424 8
spec 14109 13881 14110
refl 14422
law 14427
subst 14425 14421 14085 14426 14428
spec 14116 14410 14117
subst 14420 14422 14352 14429 14430
refl 14416
law 14432
subst 14419 14415 14352 14431 14433
spec 14395 14410 14396
subst 14414 14416 14353 14434 14435
* 1 14346
+ 14399 14437
* 5 14349
+ 14402 14439
= 14440 1
+ 14346 14437
+ 14349 14439
= 14443 14393
= 14439 1
+ 52 14158
+ 10565 14160
= 14447 1
+ 1 14158
+ 5 14160
= 14450 8
refl 14449
law 14452
subst 14451 14158 13881 14167 14453
+ 1 14160
= 14447 14455
refl 14446
law 14457
subst 14456 52 1 10627 14458
subst 14448 14449 14410 14454 14459
spec 10634 14076 10635
subst 14445 14446 14410 14460 14461
refl 14442
law 14463
subst 14444 14437 14410 14462 14464
+ 1 14439
= 14440 14466
= 14402 1
+ 12674 14199
+ 12674 14201
= 14470 1
+ 51 14199
+ 51 14201
= 14473 318
refl 14472
law 14475
subst 14474 14199 14076 14228 14476
= 14470 14232
refl 14469
law 14479
subst 14478 12674 51 12689 14480
subst 14471 14472 14346 14477 14481
spec 12696 14076 12697
subst 14468 14469 14346 14482 14483
refl 14438
law 14485
subst 14467 14399 14346 14484 14486
subst 14441 14442 14411 14465 14487
spec 10735 14346 14255
subst 14409 14438 14411 14488 14489
subst 14409 14411 14353 14436 14490
refl 14406
law 14492
subst 14408 14400 14353 14491 14493
+ 1 14403
= 14404 14495
refl 14401
law 14497
subst 14496 14399 14346 14484 14498
subst 14405 14406 14354 14494 14499
* 14348 1
+ 55 10733
= 14501 14502
spec 10736 318 10737
spec 14503 14346 14504
subst 14351 14401 14354 14500 14505
subst 14351 14354 13888 14398 14506
* 198 1
s 14508
* 14345 14509
* 14348 13878
= 14511 14501
= 13878 1
+ 14076 51
+ 14080 51
= 14515 1
+ 51 13873
+ 1 14517
spec 12045 13873 12047
+ 13873 51
+ 1 14520
+ 443 51
+ 5 14522
= 14523 8
= 13943 14280
spec 15 13873 1639
spec 14525 51 14526
refl 14521
law 14528
subst 14524 14520 14517 14527 14529
spec 14116 51 14117
subst 14516 14521 14518 14530 14531
subst 14516 14518 14346 14519 14532
s 14076
= 1 14515
+ 14076 0
s 14536
+ 14080 0
s 14538
= 14539 198
add0 14076
law 14541
refl 14537
law 14543
subst 14540 14536 14076 14542 14544
addS 14076 0
law 14546
subst 14516 14537 14534 14545 14547
refl 14514
law 14549
subst 14535 14514 14534 14548 14550
= 13878 198
= 13877 1
* 318 1
* 10732 5
= 14555 1
+ 55 13873
+ 241 443
= 14558 14280
refl 14557
law 14560
subst 14559 55 1 6154 14561
spec 10735 1 14255
subst 14556 14557 14076 14562 14563
= 13877 64
refl 14508
law 14566
subst 14565 198 318 6277 14567
subst 14553 14554 14076 14564 14568
refl 14509
law 14570
subst 14552 14508 14076 14569 14571
subst 14513 14534 14514 14551 14572
subst 14513 14514 14346 14533 14573
refl 14510
law 14575
subst 14512 14509 14346 14574 14576
* 1 13878
= 13879 14578
s 198
= 7491 1
+ 318 51
+ 10732 51
= 14583 1
+ 51 6249
+ 51 6252
= 14586 318
refl 14585
law 14588
subst 14587 6249 318 6251 14589
spec 12551 51 13136
subst 14584 14585 14345 14590 14591
s 318
= 1 14583
+ 318 0
s 14595
+ 10732 0
s 14597
= 14598 198
add0 318
law 14600
refl 14596
law 14602
subst 14599 14595 318 14601 14603
addS 318 0
law 14605
subst 14584 14596 14593 14604 14606
refl 14582
law 14608
subst 14594 14582 14593 14607 14609
= 7491 198
refl 14580
law 14612
subst 14611 198 318 6277 14613
subst 14581 14593 14582 14610 14614
subst 14581 14582 14345 14592 14615
* 14580 14509
refl 14617
law 14618
subst 14579 14580 14345 14616 14619
subst 13880 14510 14347 14577 14620
subst 13880 14347 13888 14507 14621
subst 13880 13888 13891 14344 14622
subst 13876 198 5 5605 14623
mp 13869 13870 14624
intro 14625
mp 13866 1639 14626
intro 14627
gen 14628
mp 201 5598 14629
intro 14630
dne 14631
intro 14632
gen 14633
mp 451 13860 14634
intro 14635
spec 203 1 1639
mp 197 14637 5544
intro 14638
gen 14639
mp 442 14636 14640
intro 14641
imp 429 89
all 14643
= 9194 17
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 710 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
* 198 5
spec 419 14655 1639
spec 14654 17 14656
imp 718 89
all 14658
imp 14659 89
spec 14658 1 1639
imp 9201 718
* 480 1
+ 14663 5
= 14664 611
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 6972 14669
imp 14670 89
imp 14671 6981
all 14672
= 422 618
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 265 14678
imp 14679 89
= 618 267
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 265 14685
imp 14686 89
imp 14680 14687
all 14688
all 14689
spec 433 117 1639
spec 14690 17 14691
spec 14673 5 14692
spec 14662 1 14693
mp 429 14694 1639
mp 274 14661 14695
intro 14696
mp 14660 1639 14697
intro 14698
gen 14699
mp 14644 14657 14700
intro 14701
dne 14702
gen 14703
gen 14704
gen 14705
mp 440 14642 14706
intro 14707
mp 428 1639 9340
intro 14709
dne 14710
mp 265 1639 14711
mp 426 1639 1639
intro 14713
intro 14714
mp 428 1639 14715
intro 14716
dne 14717
spec 563 1 1639
= 1 9353
subst 14720 422 132 1639 9361
subst 3650 422 267 9362 14721
mp 268 14719 14722
intro 14723
mp 565 1639 14724
intro 14725
gen 14726
mp 425 14718 14727
intro 14728
dne 14729
mp 271 14712 14730
intro 14731
intro 14732
gen 14733
gen 14734
gen 14735
gen 14736
mp 434 14708 14737
intro 14738
= 408 173
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 406 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 418 14749
all 14750
= 5610 0
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 5609 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
ind 418
+ 58 0
= 14763 0
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 346 14768
imp 14769 89
spec 14759 0 1639
mp 346 1639 13076
* 198 0
+ 14773 0
= 14774 0
spec 14765 0 1639
* 6 0
+ 14777 0
= 14778 1
mul0 198
law 14780
add0 14773
law 14782
subst 14779 14773 0 14781 14783
mp 14775 14776 14784
intro 14785
mp 14767 14772 14786
intro 14787
mp 14770 14771 14788
intro 14789
mp 14761 14762 14790
+ 665 5
= 14792 402
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 5625 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
mp 412 1639 1639
intro 14803
intro 14804
mp 414 1639 14805
intro 14806
dne 14807
+ 9392 5
= 14809 312
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 5640 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
= 6 402
imp 14820 89
= 7195 312
imp 14822 89
all 14823
imp 14824 89
+ 665 173
= 14826 402
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
spec 14817 6 1639
imp 13110 89
= 7200 5
imp 14836 89
all 14837
imp 14838 89
imp 14835 14839
imp 3811 14840
spec 215 6 1639
spec 14841 402 14842
mp 8528 14843 1639
mp 14821 14844 1639
mp 14825 1639 14845
+ 407 6
= 14847 173
spec 14828 1 1639
+ 662 173
= 14850 1
s 408
s 9383
= 14853 198
refl 14852
law 14855
subst 14854 408 17 1639 14856
addS 407 5
law 14858
subst 14851 14852 173 14857 14859
mp 14848 14849 14860
intro 14861
mp 14830 14846 14862
intro 14863
mp 14833 14834 14864
intro 14865
mp 14819 1639 14866
intro 14867
+ 665 0
= 14869 402
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
imp 3588 14874
imp 14875 89
spec 14817 0 1639
spec 346 117 1639
mp 3588 1639 14878
* 402 198
+ 14880 0
= 14881 173
spec 14871 198 1639
+ 9806 0
= 14884 1
+ 407 402
= 9651 1
+ 64 1
+ 64 173
= 14888 14889
= 1 312
= 1 173
refl 6
law 14893
subst 14892 6 402 1639 14894
refl 402
law 14896
subst 14891 402 6 14895 14897
+ 58 6
refl 14899
law 14900
subst 14890 6 402 14898 14901
subst 14887 14847 173 14860 14902
mulS 402 1
law 14904
add0 14880
law 14906
subst 14885 14880 14886 14905 14907
subst 14885 14886 173 14903 14908
mp 14882 14883 14909
intro 14910
mp 14873 14879 14911
intro 14912
mp 14876 14877 14913
intro 14914
mp 14819 1639 14915
intro 14916
mp 14821 14868 14917
intro 14918
dne 14919
mp 14819 1639 14920
intro 14921
gen 14922
mp 411 14808 14923
intro 14924
dne 14925
intro 14926
mp 414 1639 9542
intro 14928
dne 14929
mp 406 14927 14930
mp 14802 1639 14931
intro 14932
gen 14933
mp 417 1639 14934
intro 14935
dne 14936
intro 14937
gen 14938
mp 14751 14791 14939
gen 14940
mp 420 14739 14941
intro 14942
= 8 402
imp 14944 89
all 14945
imp 14946 89
imp 14947 387
imp 351 14948
all 14949
imp 14950 391
imp 14951 89
imp 14952 89
imp 351 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 399 14958
all 14959
imp 221 89
all 14961
imp 14962 89
imp 14963 387
imp 351 14964
all 14965
imp 14966 205
imp 14967 89
imp 14968 89
imp 351 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
ind 399
= 59 173
imp 14976 89
all 14977
imp 14978 89
imp 14963 14979
imp 351 14980
all 14981
imp 107 89
imp 14982 14983
imp 14984 89
imp 14985 89
imp 346 14986
imp 14987 89
spec 14972 198 1639
= 318 0
imp 14990 89
all 14991
imp 14992 89
spec 186 0 1639
spec 3597 1 3598
spec 3596 0 14995
mp 351 14996 1639
mp 14963 14997 1639
mp 14993 14994 14998
intro 14999
dne 15000
intro 15001
intro 15002
gen 15003
mp 14982 1639 15004
mp 107 15005 9176
intro 15006
mp 14985 14772 15007
intro 15008
mp 14988 14989 15009
intro 15010
mp 14974 14975 15011
= 8 312
imp 15013 89
all 15014
imp 15015 89
imp 15016 387
imp 351 15017
all 15018
imp 729 89
imp 15019 15020
imp 15021 89
imp 15022 89
imp 351 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
* 5 173
= 318 15029
imp 15030 89
all 15031
imp 15032 89
* 17 402
= 59 15034
imp 15035 89
all 15036
imp 15037 89
imp 14947 15038
imp 351 15039
all 15040
= 118 15029
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 15041 15046
imp 15047 89
imp 15048 89
imp 15033 15049
imp 15050 89
spec 15026 14322 1639
spec 357 6 4745
mp 351 15053 1639
spec 346 5 1639
mp 5563 15054 15055
mp 15033 1639 15056
imp 14892 89
= 70 117
imp 15059 89
all 15060
imp 15061 89
= 70 153
imp 15063 89
all 15064
imp 15065 89
imp 15062 15066
spec 371 1 1639
spec 370 5 15068
spec 15067 173 15069
imp 467 515
imp 351 15071
spec 15072 1 1639
mp 351 15073 1639
spec 236 17 12385
spec 214 173 12383
mp 14947 15076 1639
mp 15058 15077 1639
mp 406 15075 15078
mp 383 15074 15079
mp 387 15070 15080
mp 15038 1639 15081
intro 15082
= 64 15029
spec 15036 5 1639
= 1400 15034
subst 1595 1 173 1639 3554
* 1 402
= 407 15088
spec 66 173 1639
spec 15089 5 15090
subst 15086 173 1 15087 15091
mp 15084 15085 15092
intro 15093
mp 15038 1639 15094
intro 15095
mp 15058 15083 15096
intro 15097
dne 15098
intro 15099
intro 15100
gen 15101
mp 15041 1639 15102
= 8 15029
imp 15104 89
all 15105
imp 15106 89
spec 8326 1 8327
spec 10040 14322 15108
mp 126 15109 1639
spec 378 1 1639
spec 377 6 15111
mp 5563 15112 15055
mp 15107 15110 15113
mp 15045 15103 15114
intro 15115
mp 15048 15057 15116
intro 15117
mp 15051 15052 15118
intro 15119
intro 15120
mp 126 1639 1639
intro 15122
intro 15123
mp 392 1639 15124
intro 15125
dne 15126
mp 126 15121 15127
intro 15128
mp 390 1639 1639
intro 15130
intro 15131
mp 392 1639 15132
intro 15133
dne 15134
mp 390 15129 15135
intro 15136
mp 393 1639 1639
intro 15138
intro 15139
mp 395 1639 15140
intro 15141
dne 15142
mp 393 15137 15143
intro 15144
mp 395 1639 8485
intro 15146
dne 15147
mp 351 15145 15148
intro 15149
mp 396 15150 1639
mp 15028 1639 15151
intro 15152
gen 15153
mp 398 1639 15154
intro 15155
dne 15156
intro 15157
gen 15158
mp 14960 15012 15159
gen 15160
mp 401 14943 15161
intro 15162
+ 10568 1
= 15164 69
imp 15165 89
all 15166
imp 15167 89
= 25 10568
imp 15169 89
all 15170
imp 15171 89
= 118 11403
imp 15173 89
all 15174
imp 15175 89
+ 11403 1
= 15177 5
imp 15178 89
all 15179
imp 15180 89
imp 15181 126
imp 15176 15182
spec 10041 10565 10042
spec 15183 59 15184
= 5 10565
imp 1463 126
spec 115 5 1639
spec 15187 10565 15188
= 1 10568
refl 10565
law 15191
subst 15190 10565 5 10591 15192
mp 15186 15189 15193
mp 15172 15185 15194
= 15177 153
imp 15196 89
all 15197
imp 15198 89
imp 351 15199
imp 12205 15200
= 152 1456
imp 15202 89
all 15203
imp 15204 89
imp 113 15205
imp 10091 15206
all 15207
= 3190 153
imp 15209 89
all 15210
imp 15211 89
imp 113 15212
imp 3641 15213
all 15214
all 15215
spec 162 5 1639
spec 15216 5 15217
spec 15208 51 15218
spec 15201 1 15219
mp 8520 15220 8522
mp 351 15221 1639
mp 15168 15195 15222
intro 15223
gen 15224
gen 15225
mp 379 15163 15226
intro 15227
= 996 452
imp 15229 89
all 15230
imp 15231 89
* 117 64
= 15233 69
spec 15230 64 1639
* 132 4057
= 15236 1
* 360 5
* 1456 17
= 15239 1400
refl 15238
law 15241
subst 15240 360 17 1639 15242
= 1 15239
spec 11918 1 11919
spec 11448 5 15245
subst 15244 15238 15233 15246 15242
subst 15237 15238 69 15243 15247
mp 15234 15235 15248
intro 15249
mp 15232 1639 15250
intro 15251
gen 15252
mp 363 1639 15253
intro 15254
dne 15255
intro 15256
gen 15257
gen 15258
gen 15259
mp 372 15228 15260
intro 15261
+ 12674 1
= 15263 69
imp 15264 89
all 15265
imp 15266 89
= 318 12674
imp 15268 89
all 15269
imp 15270 89
= 15263 5
imp 15272 89
all 15273
imp 15274 89
imp 15275 351
imp 15271 15276
spec 3597 12674 3598
spec 15277 59 15278
= 51 12674
= 51 1
imp 15281 351
spec 115 51 1639
spec 15282 12674 15283
= 1 12674
refl 12674
law 15286
subst 15285 12674 51 12689 15287
mp 15280 15284 15288
mp 15271 15279 15289
= 15263 153
imp 15291 89
all 15292
imp 15293 89
imp 351 15294
imp 592 15295
= 10102 1456
imp 15297 89
all 15298
imp 15299 89
imp 113 15300
imp 463 15301
all 15302
spec 10117 5 10118
spec 15303 51 15304
spec 15296 1 15305
mp 322 15306 1639
mp 351 15307 1639
mp 15267 15290 15308
intro 15309
intro 15310
gen 15311
gen 15312
mp 359 15262 15313
intro 15314
gen 5569
mp 347 15315 15316
intro 15317
imp 1595 89
spec 214 5 12383
imp 391 383
spec 211 5 1639
spec 15321 1 15322
mp 205 15323 1639
mp 209 15320 15324
spec 15187 1 15188
subst 1595 1 5 1639 3554
mp 109 15326 15327
mp 113 1639 15328
intro 15329
mp 15319 15325 15330
intro 15331
gen 15332
gen 15333
mp 342 15318 15334
intro 15335
+ 13193 1
= 15337 153
imp 15338 89
all 15339
imp 15340 89
= 324 13193
imp 15342 89
all 15343
imp 15344 89
s 3377
+ 15346 1
= 15347 8177
imp 15348 89
all 15349
imp 15350 89
+ 8177 1
= 15352 5
imp 15353 89
all 15354
imp 15355 89
= 15347 5
imp 15357 89
all 15358
imp 15359 89
imp 15356 15360
imp 15351 15361
* 611 132
s 15363
+ 15364 1
= 15365 17
imp 15366 89
all 15367
imp 15368 89
= 15365 5
imp 15370 89
all 15371
imp 15372 89
imp 113 15373
imp 15369 15374
all 15375
spec 130 12497 1639
spec 15376 3685 15377
spec 15362 70 15378
+ 151 51
+ 15380 1
= 15381 13193
imp 15382 89
all 15383
imp 15384 89
= 324 15380
imp 15386 89
all 15387
imp 15388 89
+ 3377 51
= 15347 15390
imp 15391 89
all 15392
imp 15393 89
+ 15390 1
= 15395 5
imp 15396 89
all 15397
imp 15398 89
imp 15399 15360
imp 15394 15400
+ 153 51
spec 15376 15402 15377
spec 15401 3685 15403
= 12497 15402
= 323 1
imp 15406 15360
spec 115 12497 1639
spec 15407 15402 15408
= 1 15380
= 15380 1
spec 13382 51 13383
= 15380 6249
refl 15402
law 15414
subst 15413 153 2398 2404 15415
subst 15411 12721 12517 15412 15416
subst 15410 15402 12517 15417 15415
s 2398
+ 7007 51
= 1 15420
= 15420 1
+ 7007 0
s 15423
= 15424 198
add0 2398
law 15426
refl 12726
law 15428
subst 15425 12725 2398 15427 15429
addS 2398 0
law 15431
subst 15422 12726 15419 15430 15432
refl 12721
law 15434
subst 15421 12721 15419 15433 15435
= 323 198
refl 12497
law 15438
subst 15437 153 2398 2404 15439
subst 15406 15419 12721 15436 15440
subst 15406 12721 12517 15412 15441
subst 15406 12517 15402 15418 15442
mp 15405 15409 15443
mp 15389 15404 15444
+ 151 17
+ 15446 1
= 15447 13193
imp 15448 89
all 15449
imp 15450 89
= 15381 15446
imp 15452 89
all 15453
imp 15454 89
+ 3377 117
= 15395 15456
imp 15457 89
all 15458
imp 15459 89
+ 15456 1
= 15461 5
imp 15462 89
all 15463
imp 15464 89
imp 15465 15399
imp 15460 15466
+ 15363 51
+ 15468 1
= 15469 17
imp 15470 89
all 15471
imp 15472 89
= 15469 5
imp 15474 89
all 15475
imp 15476 89
imp 113 15477
imp 15473 15478
all 15479
+ 153 5
spec 130 15402 1639
spec 15480 15481 15482
spec 15467 3685 15483
= 152 151
imp 15485 89
all 15486
imp 15487 89
= 3378 3377
imp 15489 89
all 15490
imp 15491 89
+ 3377 5
= 15395 15493
imp 15494 89
all 15495
imp 15496 89
imp 351 15497
imp 15492 15498
+ 15363 1
= 15500 15363
imp 15501 89
all 15502
imp 15503 89
+ 15363 17
+ 15505 1
+ 15363 5
= 15506 15507
imp 15508 89
all 15509
imp 15510 89
imp 113 15511
imp 15504 15512
all 15513
* 618 275
+ 15515 1
= 15516 117
imp 15517 89
all 15518
imp 15519 89
+ 15515 17
+ 15521 1
= 15522 140
imp 15523 89
all 15524
imp 15525 89
imp 113 15526
imp 15520 15527
all 15528
all 15529
spec 149 153 1639
spec 15530 153 15531
spec 15514 51 15532
spec 15499 5 15533
spec 97 153 1639
mp 15488 15534 15535
mp 322 15536 1639
mp 15455 15484 15537
= 15481 3685
= 15446 1
imp 15540 15465
spec 115 15481 1639
spec 15541 3685 15542
= 1 13193
subst 15544 3685 13531 13681 13679
+ 2398 5
spec 13382 5 13383
= 15446 42
refl 15481
law 15549
subst 15548 153 2398 2404 15550
subst 15540 15546 13531 15547 15551
subst 15540 13531 3685 15545 15552
mp 15539 15543 15553
mp 15451 15538 15554
mp 15385 15445 15555
mp 15345 15379 15556
= 1788 132
imp 15558 89
all 15559
imp 15560 89
= 15352 1456
imp 15562 89
all 15563
imp 15564 89
imp 126 15565
imp 15561 15566
= 2406 275
imp 15568 89
all 15569
imp 15570 89
= 9761 2771
imp 15572 89
all 15573
imp 15574 89
imp 113 15575
imp 15571 15576
all 15577
= 2737 117
imp 15579 89
all 15580
imp 15581 89
= 9833 153
imp 15583 89
all 15584
imp 15585 89
imp 113 15586
imp 15582 15587
all 15588
all 15589
spec 162 402 1639
spec 15590 17 15591
spec 15578 5 15592
spec 15567 1 15593
mp 317 15594 1639
mp 113 15595 1639
mp 15341 15557 15596
intro 15597
intro 15598
intro 15599
gen 15600
gen 15601
gen 15602
gen 15603
mp 335 15336 15604
intro 15605
= 51 248
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 246 15611
imp 15612 89
= 51 267
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 265 15618
imp 15619 89
s 11706
+ 15621 1
= 15622 281
imp 15623 89
all 15624
imp 15625 89
+ 286 11706
= 51 15627
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15626 15632
imp 15633 89
imp 15620 15634
imp 259 15635
all 15636
all 15637
imp 15613 89
imp 15638 15639
imp 15640 89
imp 15641 89
imp 15613 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
spec 308 51 1639
s 12674
= 240 15649
imp 15650 89
all 15651
imp 15652 89
* 1 15649
+ 15654 51
= 51 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15653 15660
imp 15661 89
* 173 51
s 15663
= 7 15664
imp 15665 89
all 15666
imp 15667 89
* 1 15664
+ 15669 5
= 51 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15668 15675
imp 15676 89
+ 15419 1
* 279 51
s 15679
= 15678 15680
imp 15681 89
all 15682
imp 15683 89
* 1 15680
+ 15685 2398
= 51 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15684 15691
imp 15692 89
imp 15677 15693
imp 259 15694
all 15695
all 15696
imp 15662 89
imp 15697 15698
imp 15699 89
imp 15700 89
imp 15662 15701
imp 15702 89
spec 15645 51 1639
+ 239 0
= 15705 15649
spec 15651 0 1639
= 15705 1
+ 51 51
= 1 15649
= 15649 1
= 1 15709
= 15709 1
+ 51 0
s 15714
= 15715 198
add0 51
law 15717
refl 15715
law 15719
subst 15716 15714 51 15718 15720
addS 51 0
law 15722
subst 15713 15715 239 15721 15723
refl 15709
law 15725
subst 15712 15709 239 15724 15726
= 15649 198
refl 15649
law 15729
subst 15728 12674 51 12689 15730
subst 15711 239 15709 15727 15731
subst 15710 15649 15709 15732 15730
+ 15709 0
add0 15709
law 15735
= 15705 3275
refl 15705
law 15738
subst 15737 239 15709 15727 15739
subst 15708 15734 15709 15736 15740
subst 15708 15709 15649 15733 15741
mp 15706 15707 15742
intro 15743
mp 15653 1639 15744
* 0 15649
+ 15746 51
= 51 15747
spec 15657 0 1639
= 1 15747
= 15747 1
+ 0 51
spec 3 51 1639
= 15747 6249
= 15746 1
* 0 15709
spec 49 15709 1639
= 15746 48
refl 15746
law 15759
subst 15758 15649 15709 15732 15760
subst 15755 15756 0 15757 15761
refl 15747
law 15763
subst 15754 15746 0 15762 15764
subst 15751 15752 51 15753 15765
subst 15750 15747 51 15766 15764
mp 15748 15749 15767
intro 15768
mp 15659 15745 15769
intro 15770
mp 15662 1639 15771
mp 15697 1639 8584
mp 15662 15773 15771
intro 15774
mp 15700 15772 15775
intro 15776
mp 15703 15704 15777
intro 15778
mp 15647 15648 15779
intro 15780
gen 15781
mp 311 15606 15782
intro 15783
+ 13112 1
= 15785 6252
imp 15786 89
all 15787
imp 15788 89
= 11282 18
imp 15790 89
all 15791
imp 15792 89
imp 15793 10038
all 15794
spec 171 5 1639
spec 15795 1 15796
spec 169 51 15797
= 174 6252
imp 15799 89
all 15800
imp 15801 89
= 15785 173
imp 15803 89
all 15804
imp 15805 89
+ 11565 1
= 15807 402
imp 15808 89
all 15809
imp 15810 89
= 15807 5
imp 15812 89
all 15813
imp 15814 89
imp 3811 15815
imp 15811 15816
+ 10744 1
= 15818 17
imp 15819 89
all 15820
imp 15821 89
= 15818 5
imp 15823 89
all 15824
imp 15825 89
imp 113 15826
imp 15822 15827
all 15828
spec 130 6252 1639
spec 15829 6 15830
spec 15817 6249 15831
= 6252 6
imp 13114 15815
spec 115 6252 1639
spec 15834 6 15835
subst 14892 6 10732 13129 14894
subst 13114 10732 6 15837 13111
mp 15833 15836 15838
mp 15806 15832 15839
= 7 6252
imp 15841 89
all 15842
imp 15843 89
imp 191 3811
imp 3658 15845
spec 4980 198 4981
spec 15846 6249 15847
mp 178 15848 1639
= 198 6249
spec 6244 6249 6245
subst 6253 6249 318 6251 6268
subst 6243 318 6249 15852 6277
mp 15850 15851 15853
mp 15844 15849 15854
mp 15802 15840 15855
mp 15789 15798 15856
intro 15857
gen 15858
gen 15859
mp 238 15784 15860
intro 15861
imp 122 89
= 226 225
= 225 2383
= 17 117
imp 15865 15866
imp 13081 15867
= 2383 226
imp 15869 1462
imp 10038 15870
all 15871
spec 231 5 1639
spec 15872 17 15873
spec 15868 1 15874
imp 15020 467
spec 211 17 1639
spec 15876 5 15877
mp 15863 15878 1639
mp 478 15875 15879
* 117 6
= 1 15881
refl 225
law 15883
subst 15882 225 226 1639 15884
mp 15864 15880 15885
subst 1027 5 17 15886 3288
mp 37 1639 15887
intro 15888
imp 137 2386
imp 8323 2390
all 15891
spec 231 17 1639
spec 15892 5 15893
spec 15890 1 15894
mp 122 15895 1639
mp 227 15896 1639
mp 37 1639 15897
intro 15898
mp 15863 15889 15899
intro 15900
dne 15901
intro 15902
gen 15903
gen 15904
gen 15905
mp 235 15862 15906
intro 15907
= 14322 0
= 132 133
= 1 10750
refl 11569
law 15912
subst 15911 11569 117 11573 15913
subst 15910 0 1 5542 15914
subst 4526 118 17 1639 15915
intro 15916
= 14888 0
= 11233 0
imp 15919 196
spec 223 64 1639
spec 15920 1 15921
+ 4057 5
= 15923 1
= 1 15029
mulS 1 5
law 15926
refl 14322
law 15928
subst 15925 14322 14888 15927 15929
subst 15924 14322 0 1639 15930
mp 15918 15922 15931
mp 196 15917 15932
intro 15933
+ 15881 14322
+ 15881 0
= 15935 15936
+ 1 15029
= 15938 3275
= 15029 0
imp 15939 15940
+ 1 15034
= 15942 13
= 15034 5
imp 15943 15944
all 15945
spec 46 14322 1639
spec 15946 0 15947
spec 15941 15881 15948
* 132 173
+ 15950 15029
= 15951 1
* 118 6
* 8151 173
= 15954 1
* 17 6
* 117 173
= 15957 1
+ 15950 0
= 1 15959
add0 15881
law 15961
refl 15936
law 15963
subst 15960 15936 15881 15962 15964
= 1 15950
refl 15881
law 15967
subst 15966 15881 15956 1639 15968
subst 15958 15881 15936 15965 15969
* 1 173
= 15954 15971
refl 15953
law 15973
subst 15972 118 17 1639 15974
subst 15955 15956 15936 15970 15975
+ 2398 117
+ 64 15977
+ 1 15978
= 1 15954
* 8333 10732
+ 5 132
* 15982 13095
= 15983 1
+ 1 64
+ 15985 15977
+ 13359 1
+ 5 11233
= 15987 15988
spec 22 64 10514
spec 15989 15977 15990
* 1 10732
* 117 10732
+ 15992 15993
* 5 13095
* 132 13095
+ 15995 15996
= 15997 1
+ 15985 15993
+ 13359 15996
= 16000 15987
= 15996 1
+ 117 2398
spec 10968 2398 10969
+ 11403 153
* 132 51
+ 16006 151
= 16007 1
+ 117 153
+ 132 151
= 16010 133
refl 16009
law 16012
subst 16011 153 2398 2404 16013
= 16007 13669
spec 53 117 1639
refl 16005
law 16017
subst 16015 11403 117 16016 16018
subst 16008 16009 16003 16014 16019
* 132 318
+ 16006 996
= 16021 16022
spec 13437 51 13438
spec 16023 5 16024
subst 16002 16005 16003 16020 16025
subst 16002 16003 15977 16004 16026
refl 15999
law 16028
subst 16001 15993 15977 16027 16029
+ 1 15996
= 15997 16031
= 15995 1
+ 52 64
+ 10565 4057
+ 1 4057
= 16035 16036
refl 16034
law 16038
subst 16037 52 1 10627 16039
spec 10634 5 10635
subst 16033 16034 15985 16040 16041
refl 15994
law 16043
subst 16032 15992 15985 16042 16044
subst 15998 15999 15986 16030 16045
* 15982 1
+ 59 996
= 16047 16048
spec 79 117 10645
spec 16049 10732 16050
subst 15984 15994 15986 16046 16051
subst 15984 15986 15979 15991 16052
* 8333 6
* 15982 173
= 16055 16047
refl 16054
law 16057
subst 16056 6 10732 13129 16058
spec 10968 1 10969
subst 15972 118 8333 16060 15974
subst 15955 16054 15981 16059 16061
subst 15955 15981 15979 16053 16062
subst 15980 15953 15979 16063 15974
+ 15977 15985
+ 7007 132
+ 16066 13359
= 16067 1
+ 64 117
+ 1 16069
+ 2398 16070
+ 4057 132
+ 5 16072
+ 7007 16073
= 16074 1
+ 2398 16069
+ 1 16076
+ 7007 16072
+ 5 16078
= 16079 8
+ 7007 11233
+ 4057 12537
= 16081 16082
spec 13561 64 13562
spec 16083 117 16084
refl 16077
law 16086
subst 16080 16076 15978 16085 16087
spec 13561 1 13562
spec 12539 16069 16089
subst 16075 16077 15979 16088 16090
+ 117 15985
+ 2398 16092
+ 132 13359
+ 7007 16094
= 16095 12537
= 16094 1
+ 117 64
+ 1 16098
+ 132 4057
+ 5 16100
= 16101 8
spec 10968 64 10969
refl 16099
law 16104
subst 16102 16098 16069 16103 16105
spec 10990 64 10991
subst 16097 16099 16070 16106 16107
refl 16093
law 16109
subst 16096 16092 16070 16108 16110
+ 16066 1
+ 7007 133
= 16112 16113
+ 891 5
+ 16115 1
= 16116 13557
all 16117
spec 23 2398 1639
spec 16118 117 16119
spec 16114 15985 16120
subst 16068 16093 16071 16111 16121
subst 16068 16071 15979 16091 16122
+ 15977 14322
+ 16066 15029
= 16125 16112
= 15029 1
= 15029 59
subst 16128 6 10732 13129 15929
subst 16127 15992 15985 16042 16129
refl 16124
law 16131
subst 16126 14322 15985 16130 16132
= 15951 15938
= 15950 1
= 15950 996
subst 16136 6 10732 13129 15968
subst 16135 15993 15977 16027 16137
refl 15935
law 16139
subst 16134 15881 15977 16138 16140
subst 15952 16124 16065 16133 16141
subst 15952 16065 15979 16123 16142
subst 15952 15979 15953 16064 16143
subst 15952 15953 15936 15976 16144
mp 15937 15949 16145
mp 15909 15934 16146
mp 2385 1639 16147
intro 16148
gen 16149
mp 121 1639 16150
intro 16151
dne 16152
intro 16153
intro 16154
gen 16155
gen 16156
gen 16157
mp 232 15908 16158
intro 16159
+ 5 198
= 16161 0
= 198 0
imp 16162 16163
imp 222 16164
all 16165
= 3275 0
imp 16167 5522
ind 222
mp 16168 16169 5538
= 9 0
nz 8
law 16172
s 18
= 16174 1
+ 17 6
= 1 16176
addS 5 1
law 16178
refl 16161
law 16180
subst 16177 16161 9 16179 16181
subst 16175 16161 0 1639 16182
mp 16171 16173 16183
intro 16184
dne 16185
intro 16186
intro 16187
gen 16188
mp 16166 16170 16189
gen 16190
mp 224 16160 16191
intro 16192
spec 4980 1 4981
spec 6064 5 16194
spec 7478 1 7479
mp 113 16196 1639
mp 192 16197 1639
mp 191 16195 16198
mp 209 16199 1639
mp 8565 8566 16200
intro 16201
dne 16202
intro 16203
intro 16204
gen 16205
gen 16206
mp 220 16193 16207
intro 16208
mp 197 14637 1639
spec 315 1 1639
+ 312 5
= 16212 1
= 1 138
refl 140
law 16215
subst 16214 140 17 1639 16216
subst 1255 17 140 16217 2378
= 16212 133
+ 51 8333
+ 117 198
+ 132 6
= 1 16222
= 16222 1
+ 117 318
+ 132 10732
= 16226 1
+ 51 118
+ 51 8151
= 16229 318
refl 16228
law 16231
subst 16230 118 8333 16060 16232
+ 132 318
+ 51 133
= 16234 16235
spec 10980 51 10981
spec 16236 1 16237
subst 16227 16228 16220 16233 16238
= 16222 133
refl 16221
law 16241
subst 16240 198 318 6277 16242
subst 16224 16225 16220 16239 16243
subst 16223 16221 16220 16244 16242
+ 11358 1
+ 10714 5
= 16247 1
+ 10714 1
= 16249 16235
spec 12552 117 12553
spec 16250 1 16251
subst 16248 16228 16220 16233 16252
= 16212 13
refl 759
law 16255
subst 16254 402 11358 11583 16256
subst 16213 16246 16220 16253 16257
subst 16213 16220 16221 16245 16258
subst 16219 198 5 5605 16259
subst 16213 140 17 16218 16260
mp 6059 16211 16261
intro 16262
mp 317 1639 16263
intro 16264
gen 16265
mp 201 16210 16266
intro 16267
dne 16268
mp 6062 1639 16269
intro 16270
= 117 118
= 1 11569
refl 13115
law 16274
subst 16273 13115 17 13507 16275
subst 16272 0 1 5542 16276
subst 3409 25 5 1639 16277
mp 37 1639 16278
intro 16279
dne 16280
mp 6062 1639 16281
intro 16282
mp 197 16271 16283
intro 16284
dne 16285
mp 6062 1639 16286
intro 16287
gen 16288
mp 112 1639 16289
intro 16290
dne 16291
intro 16292
intro 16293
gen 16294
gen 16295
mp 216 16209 16296
intro 16297
imp 191 89
= 8 173
imp 16300 89
all 16301
imp 16302 89
imp 16299 16303
all 16304
imp 211 16305
all 16306
imp 102 89
imp 16308 14963
all 16309
ind 211
mp 102 1639 5441
intro 16312
dne 16313
intro 16314
gen 16315
mp 16310 16311 16316
= 25 402
imp 16318 89
all 16319
imp 16320 89
spec 180 1 1639
spec 179 17 16322
spec 15876 1 1639
imp 729 3621
spec 180 17 1639
spec 16325 1 16326
mp 126 16327 1639
subst 3592 198 5 5605 16328
mp 6062 1639 16329
intro 16330
mp 391 16324 16331
mp 383 16323 16332
subst 15016 198 5 5605 16333
mp 16321 1639 16334
intro 16335
gen 16336
mp 201 16210 16337
intro 16338
dne 16339
mp 16303 1639 16340
intro 16341
spec 102 6 1639
subst 14947 0 1 5542 16343
mp 16303 1639 16344
intro 16345
mp 197 16342 16346
intro 16347
dne 16348
intro 16349
gen 16350
intro 16351
gen 16352
mp 16307 16317 16353
mp 212 16298 16354
intro 16355
imp 16163 89
= 6 198
imp 16358 89
all 16359
imp 16360 89
imp 16357 16361
imp 203 16362
all 16363
imp 5522 89
= 0 198
imp 16366 89
all 16367
imp 16368 89
imp 16365 16369
ind 203
mp 5522 1639 3325
intro 16372
dne 16373
intro 16374
mp 16370 16371 16375
= 198 198
spec 16359 1 1639
refl 198
law 16379
mp 16377 16378 16380
intro 16381
intro 16382
intro 16383
gen 16384
mp 16364 16376 16385
mp 204 16356 16386
intro 16387
mp 191 16195 1639
spec 115 1 1639
spec 114 5 16390
subst 1027 5 1 1639 3288
mp 1595 16391 16392
mp 209 16389 16393
mp 8565 8566 16394
intro 16395
intro 16396
gen 16397
gen 16398
mp 195 16388 16399
intro 16400
nz 1
law 16402
= 16161 6256
+ 1 6
= 16405 3275
= 6 0
imp 16406 16407
+ 1 173
= 16409 13
= 173 5
imp 16410 16411
all 16412
spec 46 198 1639
spec 16413 0 16414
spec 16408 5 16415
= 16176 1
= 1 13115
refl 6256
law 16419
subst 16418 6256 5 13119 16420
subst 13094 5 6256 16421 1639
+ 17 10732
= 16423 1
+ 17 318
= 16425 13104
spec 10822 51 10823
spec 16426 1 16427
subst 16424 12044 13091 13102 16428
= 16176 25
subst 16430 198 318 6277 16181
subst 16417 12043 13091 16429 16431
subst 16417 13091 7 13134 16432
subst 16417 7 6256 16422 16433
mp 16404 16416 16434
mp 16163 16403 16435
mp 89 1639 16436
intro 16437
gen 16438
mp 184 1639 16439
intro 16440
dne 16441
intro 16442
gen 16443
mp 187 16401 16444
intro 16445
spec 3656 1 1639
+ 402 5
= 16448 198
= 1 140
refl 25
law 16451
subst 16450 25 5 1639 16452
subst 1027 5 25 16453 3288
= 16448 1
+ 51 42
s 25
s 140
= 1 16458
= 16458 1
+ 42 51
+ 5 117
+ 16462 51
= 16463 1
+ 1 13095
spec 12045 17 12047
+ 1 13112
+ 5 11565
= 16468 8
refl 16467
law 16470
subst 16469 13112 13095 13502 16471
+ 16462 1
= 16473 10820
spec 22 17 10514
spec 16474 51 16475
subst 16464 16467 16465 16472 16476
subst 16464 16465 16456 16466 16477
s 42
= 1 16463
+ 42 0
s 16481
+ 16462 0
s 16483
= 16484 198
add0 42
law 16486
refl 16482
law 16488
subst 16485 16481 42 16487 16489
addS 42 0
law 16491
subst 16464 16482 16479 16490 16492
refl 16461
law 16494
subst 16480 16461 16479 16493 16495
= 16458 198
spec 8334 1 8335
refl 16457
law 16499
subst 16497 25 42 16498 16500
subst 16460 16479 16461 16496 16501
subst 16460 16461 16456 16478 16502
subst 16459 16457 16456 16503 16500
+ 11358 5
= 16505 1
+ 51 140
= 16507 318
refl 13104
law 16509
subst 16508 25 42 16498 16510
= 16246 16228
spec 12552 17 12553
spec 16512 1 16513
subst 16506 13104 16456 16511 16514
= 16448 13
refl 174
law 16517
subst 16516 173 13095 13517 16518
subst 16455 13103 16456 16515 16519
subst 16455 16456 16457 16504 16520
subst 16449 25 5 16454 16521
mp 175 16447 16522
intro 16523
mp 3658 1639 16524
intro 16525
gen 16526
mp 112 1639 16527
intro 16528
dne 16529
intro 16530
gen 16531
gen 16532
mp 181 16446 16533
intro 16534
spec 135 1 1639
+ 118 5
= 16537 18
= 11282 118
= 8151 117
imp 16539 16540
= 8028 8
= 8027 5
imp 16542 16543
all 16544
spec 40 118 1639
spec 16545 17 16546
spec 16541 5 16547
+ 8151 17
= 16549 1
+ 1 16462
+ 138 5
= 1 16552
= 16552 1
+ 17 132
+ 16555 5
= 16556 1
+ 5 8333
spec 32 117 10838
+ 17 8151
= 16560 25
refl 10820
law 16562
subst 16561 118 8333 16060 16563
+ 16555 1
+ 17 133
= 16565 16566
spec 10471 117 10472
spec 16567 1 16568
subst 16557 10820 16558 16564 16569
subst 16557 16558 16551 16559 16570
= 16552 13
spec 10968 5 10969
refl 164
law 16574
subst 16572 140 16462 16573 16575
subst 16554 16473 16551 16571 16576
subst 16553 164 16551 16577 16575
+ 8333 5
+ 15982 17
= 16580 1
+ 1 140
+ 5 138
= 16583 8
refl 16582
law 16585
subst 16584 140 16462 16573 16586
+ 15982 1
= 16588 10989
spec 22 117 10514
spec 16589 5 16590
subst 16581 16582 16551 16587 16591
= 16549 42
refl 16537
law 16594
subst 16593 118 8333 16060 16595
subst 16550 16579 16551 16592 16596
subst 16550 16551 164 16578 16597
subst 16550 164 18 1639 16598
mp 16538 16548 16599
mp 119 16536 16600
intro 16601
mp 137 1639 16602
intro 16603
gen 16604
mp 167 1639 16605
intro 16606
dne 16607
intro 16608
gen 16609
gen 16610
gen 16611
mp 172 16535 16612
intro 16613
= 3378 151
imp 16615 89
all 16616
imp 16617 89
= 15500 3377
imp 16619 89
all 16620
imp 16621 89
+ 2398 996
+ 3377 16623
= 16624 151
spec 16620 16623 1639
+ 7007 64
+ 15363 16627
= 16628 1238
= 1 10359
refl 574
law 16631
subst 16630 574 132 1639 16632
subst 1683 132 574 16633 3779
* 10359 5
+ 7007 16635
+ 15363 16636
* 10359 1
= 16637 16638
= 1 8151
refl 118
law 16641
subst 16640 118 17 1639 16642
subst 1255 17 118 16643 2378
= 16637 1
+ 2398 891
+ 3840 16646
+ 64 16647
* 574 118
* 10359 8151
= 1 16650
= 16650 1
+ 5 275
* 16653 8333
+ 17 611
* 16655 15982
= 16656 1
+ 64 2398
+ 3840 891
+ 16658 16659
+ 4057 7007
+ 1168 6915
+ 16661 16662
= 16663 1
+ 2398 16659
+ 64 16665
+ 7007 16662
+ 4057 16667
= 16668 11233
+ 7007 10441
+ 1168 12537
= 16670 16671
spec 13561 3840 13562
spec 16672 891 16673
refl 16666
law 16675
subst 16669 16665 16647 16674 16676
+ 16661 1
= 16678 16082
spec 11349 2398 11350
spec 16679 16659 16680
subst 16664 16666 16648 16677 16681
* 5 8333
* 275 8333
+ 16683 16684
* 17 15982
* 611 15982
+ 16686 16687
= 16688 1
+ 16658 16684
+ 16661 16687
= 16691 16678
= 16687 1
+ 1412 3377
+ 3402 15363
= 16695 1
+ 3840 3377
+ 1168 15363
= 16698 10441
spec 11053 117 11054
refl 16697
law 16701
subst 16699 3377 891 16700 16702
+ 1 15363
= 16695 16704
refl 16694
law 16706
subst 16705 1412 3840 11055 16707
subst 16696 16697 16659 16703 16708
* 611 8
+ 3402 1762
= 16710 16711
* 618 8
+ 3430 1910
= 16713 16714
all 16715
spec 74 275 1639
spec 16716 1 16717
spec 16712 117 16718
subst 16693 16694 16659 16709 16719
refl 16690
law 16721
subst 16692 16684 16659 16720 16722
+ 1 16687
= 16688 16724
= 16686 1
+ 59 2398
+ 69 7007
= 16728 13381
refl 16727
law 16730
subst 16729 59 64 12597 16731
spec 10582 1 10583
spec 72 117 16733
subst 16726 16727 16658 16732 16734
refl 16685
law 16736
subst 16725 16683 16658 16735 16737
subst 16689 16690 16660 16723 16738
* 16655 1
+ 70 1762
= 16740 16741
* 140 1
+ 360 59
= 16743 16744
all 16745
spec 80 5 1639
spec 16746 275 16747
spec 16742 8333 16748
subst 16657 16685 16660 16739 16749
subst 16657 16660 16648 16682 16750
* 16653 118
* 16655 8151
= 16753 16740
refl 16752
law 16755
subst 16754 118 8333 16060 16756
* 1 8151
= 16650 16758
spec 10676 5 10677
refl 16649
law 16761
subst 16759 574 16653 16760 16762
subst 16652 16752 16654 16757 16763
subst 16652 16654 16648 16751 16764
subst 16651 16649 16648 16765 16762
+ 3840 2398
+ 64 16767
+ 891 16768
+ 1168 7007
+ 4057 16770
+ 6915 16771
= 16772 1
+ 891 16767
+ 64 16774
+ 6915 16770
+ 4057 16776
= 16777 11233
= 16776 1
+ 891 2398
+ 3840 16780
+ 6915 7007
+ 1168 16782
= 16783 10441
+ 6915 1
+ 1 6915
= 16785 16786
spec 15 891 1639
spec 16787 2398 16788
refl 16781
law 16790
subst 16784 16780 16646 16789 16791
+ 6915 10441
+ 1168 16785
= 16793 16794
+ 6942 8
+ 6942 1
+ 5 16797
= 16796 16798
all 16799
spec 34 891 1639
spec 16800 3840 16801
spec 16795 2398 16802
subst 16779 16781 16647 16792 16803
refl 16775
law 16805
subst 16778 16774 16647 16804 16806
+ 6915 11233
+ 4057 16785
= 16808 16809
spec 16800 64 16801
spec 16810 16767 16811
subst 16773 16775 16648 16807 16812
* 574 1
+ 2398 16814
+ 891 16815
+ 6915 16636
= 16817 16785
= 16636 1
+ 64 3840
+ 2398 16820
+ 4057 1168
+ 7007 16822
= 16823 1
+ 2398 3840
+ 64 16825
+ 7007 1168
+ 4057 16827
= 16828 11233
spec 13382 3840 13383
refl 16826
law 16831
subst 16829 16825 16767 16830 16832
spec 16083 3840 16084
subst 16824 16826 16768 16833 16834
= 16636 12537
= 16635 1
* 16653 1
* 16655 5
= 16839 1
+ 59 1412
+ 69 3402
= 16842 1
+ 64 1412
+ 4057 3402
= 16845 11233
refl 16844
law 16847
subst 16846 1412 3840 11055 16848
= 16842 11059
refl 16841
law 16851
subst 16850 59 64 12597 16852
subst 16843 16844 16820 16849 16853
spec 16742 1 16748
subst 16840 16841 16820 16854 16855
= 16635 64
refl 16814
law 16858
subst 16857 574 16653 16760 16859
subst 16837 16838 16820 16856 16860
refl 16815
law 16862
subst 16836 16814 16820 16861 16863
subst 16819 16821 16768 16835 16864
refl 16816
law 16866
subst 16818 16815 16768 16865 16867
+ 1 16636
= 16637 16869
+ 3377 16815
refl 16871
law 16872
subst 16870 3377 891 16700 16873
subst 16645 16816 16769 16868 16874
subst 16645 16769 16648 16813 16875
subst 16645 16648 16649 16766 16876
subst 16639 118 17 16644 16877
subst 16629 574 132 16634 16878
mp 16625 16626 16879
intro 16880
mp 16622 1639 16881
intro 16882
gen 16883
mp 121 1639 16884
intro 16885
dne 16886
mp 16618 1639 16887
intro 16888
gen 16889
mp 136 1639 16890
intro 16891
dne 16892
intro 16893
intro 16894
gen 16895
gen 16896
gen 16897
gen 16898
mp 163 16614 16899
intro 16900
+ 275 117
+ 16902 1
= 16903 138
imp 16904 89
all 16905
imp 16906 89
+ 611 132
+ 16908 1
= 16909 16902
imp 16910 89
all 16911
imp 16912 89
+ 16902 8
= 16914 138
spec 16911 8 1639
+ 16908 18
= 16917 8333
+ 10359 1
= 16917 16919
= 16917 1
+ 117 275
+ 5 16922
+ 1 16923
+ 574 118
+ 10359 8151
= 1 16926
= 16926 1
+ 16653 8333
+ 16655 15982
= 16930 1
+ 1 16922
+ 5 16932
spec 32 16922 10838
+ 275 8333
+ 5 16935
+ 611 15982
+ 17 16937
= 16938 25
= 16937 1
+ 1 16902
+ 5 16908
= 16942 8
spec 10676 117 10677
refl 16941
law 16945
subst 16943 16902 16922 16944 16946
+ 611 8
+ 5 1690
= 16948 16949
+ 618 8
+ 5 1838
= 16951 16952
all 16953
spec 34 275 1639
spec 16954 1 16955
spec 16950 117 16956
subst 16940 16941 16932 16947 16957
refl 16936
law 16959
subst 16939 16935 16932 16958 16960
+ 16655 1
+ 17 1690
= 16962 16963
spec 10471 275 10472
spec 16964 8333 16965
subst 16931 16936 16933 16961 16966
subst 16931 16933 16924 16934 16967
+ 16653 118
+ 16655 8151
= 16970 16962
refl 16969
law 16972
subst 16971 118 8333 16060 16973
+ 1 8151
= 16926 16975
refl 16925
law 16977
subst 16976 574 16653 16760 16978
subst 16928 16969 16929 16974 16979
subst 16928 16929 16924 16968 16980
subst 16927 16925 16924 16981 16978
+ 16922 13
+ 132 611
+ 16984 10523
= 16985 1
+ 1 16653
+ 117 16987
+ 5 16655
+ 132 16989
= 16990 1
+ 117 16653
+ 1 16992
+ 132 16655
+ 5 16994
= 16995 8
+ 132 25
= 16997 16566
spec 10980 5 10981
spec 16998 275 16999
refl 16993
law 17001
subst 16996 16992 16923 17000 17002
spec 10990 16653 10991
subst 16991 16993 16924 17003 17004
+ 275 13
+ 117 17006
+ 611 10523
+ 132 17008
= 17009 133
= 17008 1
+ 1 574
+ 5 10359
= 17013 8
refl 17012
law 17015
subst 17014 574 16653 16760 17016
spec 16950 5 16956
subst 17011 17012 16987 17017 17018
refl 17007
law 17020
subst 17010 17006 16987 17019 17021
+ 16984 1
+ 132 1690
= 17023 17024
+ 574 1
= 17026 10977
all 17027
spec 23 117 1639
spec 17028 275 17029
spec 17025 13 17030
subst 16986 17007 16988 17022 17031
subst 16986 16988 16924 17005 17032
+ 16922 8
+ 16984 18
= 17035 17023
refl 17034
law 17037
subst 17036 8 13 10780 17038
+ 1 18
= 16917 17040
refl 16914
law 17042
subst 17041 16902 16922 16944 17043
subst 16921 17034 16983 17039 17044
subst 16921 16983 16924 17033 17045
subst 16921 16924 16925 16982 17046
subst 16920 118 17 16644 17047
subst 16918 574 132 16634 17048
mp 16915 16916 17049
intro 17050
mp 16913 1639 17051
intro 17052
gen 17053
mp 121 1639 17054
intro 17055
dne 17056
mp 16907 1639 17057
intro 17058
gen 17059
mp 136 1639 17060
intro 17061
dne 17062
intro 17063
intro 17064
gen 17065
gen 17066
gen 17067
gen 17068
mp 150 16901 17069
intro 17070
= 10988 17
spec 3639 8 1639
+ 275 18
= 17074 1
= 17074 13
= 1 8027
subst 17077 8151 117 1639 8158
subst 1494 117 8151 17078 6706
+ 1 15982
+ 8027 5
= 1 17081
= 17081 1
+ 8330 5
= 17084 1
+ 5 3766
spec 32 132 10838
+ 17 574
= 17088 25
spec 10745 1 10746
refl 10989
law 17091
subst 17089 133 3766 17090 17092
+ 8330 1
+ 17 1362
= 17094 17095
spec 10471 132 10472
spec 17096 1 17097
subst 17085 10989 17086 17093 17098
subst 17085 17086 17080 17087 17099
= 17081 13
spec 10745 5 10746
refl 11282
law 17103
subst 17101 8151 15982 17102 17104
subst 17083 16588 17080 17100 17105
subst 17082 11282 17080 17106 17104
+ 132 13
+ 275 10523
= 17109 1
+ 5 8027
= 17111 8
refl 16975
law 17113
subst 17112 8151 15982 17102 17114
all 16950
spec 34 132 1639
spec 17116 1 17117
spec 10979 5 17118
subst 17110 16975 17080 17115 17119
= 17074 1362
refl 10988
law 17122
subst 17121 8 13 10780 17123
subst 17075 17108 17080 17120 17124
subst 17075 17080 11282 17107 17125
subst 17076 8151 117 17079 17126
subst 17075 118 17 16644 17127
mp 17072 17073 17128
intro 17129
mp 3641 1639 17130
intro 17131
gen 17132
mp 121 1639 17133
intro 17134
dne 17135
mp 10038 1639 17136
intro 17137
gen 17138
mp 121 1639 17139
intro 17140
dne 17141
intro 17142
intro 17143
gen 17144
gen 17145
gen 17146
mp 131 17071 17147
intro 17148
= 6256 1
spec 111 0 1639
= 13115 1
subst 17152 5 1 1639 13119
mp 17150 17151 17153
intro 17154
intro 17155
gen 17156
gen 17157
mp 116 17149 17158
intro 17159
= 6249 198
spec 105 51 1639
= 1 6
subst 17163 198 318 6277 16380
subst 6254 318 198 17164 6251
mp 17161 17162 17165
intro 17166
gen 17167
mp 108 17160 17168
intro 17169
spec 100 1 1639
spec 3 1 1639
mp 3 17171 17172
intro 17173
gen 17174
mp 103 17170 17175
intro 17176
= 3275 1
spec 95 0 1639
mp 17178 17179 6260
intro 17180
gen 17181
mp 98 17177 17182
intro 17183
spec 90 1 1639
mp 56 17185 6154
intro 17186
gen 17187
mp 93 17184 17188
intro 17189
* 69 198
* 17 226
= 17191 17192
imp 84 17193
all 17194
* 59 0
* 1 0
* 5 17197
= 17196 17198
ind 84
* 69 0
= 17201 1
* 17 0
= 17203 70
= 1 5524
mul0 1
law 17206
refl 17197
law 17208
subst 17205 17197 0 17207 17209
refl 5524
law 17211
subst 17204 0 17197 17210 17212
= 1 17203
mul0 5
law 17215
subst 17214 5524 0 17216 17212
subst 2283 5524 17198 17213 17217
mul0 59
law 17219
subst 17202 0 17198 17218 17220
mp 17199 17200 17221
* 452 6
= 17223 1
+ 82 69
* 452 5
+ 17226 452
= 17227 1
+ 83 69
+ 13802 452
= 17230 1
+ 59 5
* 17 17232
+ 69 17
* 117 17234
= 17235 360
= 1 15956
mulS 5 1
law 17238
refl 226
law 17240
subst 17237 226 17232 17239 17241
refl 17233
law 17243
subst 17236 17232 226 17242 17244
= 1 17235
* 117 1118
+ 13802 360
= 17247 17248
spec 11416 59 11417
spec 17249 5 17250
subst 17246 17233 17229 17251 17244
subst 17231 17233 17192 17245 17252
= 17227 12896
refl 17225
law 17255
subst 17254 82 83 1639 17256
subst 17228 17229 17192 17253 17257
mulS 69 1
law 17259
subst 17224 17225 17192 17258 17260
intro 17261
gen 17262
mp 17195 17222 17263
gen 17264
gen 17265
mp 87 17190 17266
intro 17267
+ 117 17
* 17269 5
= 17270 1
* 1 18
* 5 17269
= 17273 1
+ 1400 64
+ 2398 4057
= 17276 1
+ 70 64
+ 153 4057
= 17279 1476
spec 66 1 1639
spec 65 5 17281
refl 17278
law 17283
subst 17280 64 59 17282 17284
= 17276 16036
spec 65 17 17281
refl 17275
law 17288
subst 17286 1400 70 17287 17289
subst 17277 17278 77 17285 17290
* 5 118
+ 2398 59
= 17292 17293
spec 73 17 10619
spec 17294 5 17295
subst 17274 17275 77 17291 17296
* 17269 1
* 1 17269
= 17298 17299
spec 66 18 1639
spec 17300 1 17301
subst 17271 17272 77 17297 17302
gen 17303
gen 17304
gen 17305
mp 81 17268 17306
intro 17307
* 17 16161
+ 69 225
= 17309 17310
imp 72 17311
all 17312
* 5 3275
+ 59 5524
= 17314 17315
ind 72
* 17 6256
= 17318 1
= 69 1
+ 59 0
+ 69 0
= 17322 1118
refl 17321
law 17324
subst 17323 0 5524 17217 17325
= 1 17322
add0 59
law 17328
subst 17327 17321 59 17329 17325
subst 17320 17321 17315 17326 17330
= 17318 70
refl 17314
law 17333
subst 17332 3275 1 6260 17334
subst 17319 59 17315 17331 17335
mp 17316 17317 17336
* 117 16176
= 17338 1
* 17 9
* 117 16174
= 17341 1
+ 68 17
* 117 18
+ 17344 117
= 17345 1
+ 71 17
+ 452 153
+ 17348 117
= 17349 1
+ 70 17
+ 69 17351
+ 153 117
+ 452 17353
= 17354 1136
mulS 17 1
law 17356
subst 15882 225 17351 17357 15884
refl 17352
law 17359
subst 17355 17351 225 17358 17360
+ 17348 1
+ 452 1476
= 17362 17363
+ 3362 1
+ 1446 8
= 17365 17366
all 17367
spec 23 69 1639
spec 17368 70 17369
spec 17364 17 17370
subst 17350 17352 17310 17361 17371
= 17345 8333
refl 17343
law 17374
subst 17373 68 71 1639 17375
subst 17346 17347 17310 17372 17376
mulS 17 8
law 17378
subst 17342 17343 17310 17377 17379
= 17338 360
refl 17309
law 17382
subst 17381 16161 9 16179 17383
subst 17339 17340 17310 17380 17384
intro 17385
gen 17386
mp 17313 17337 17387
gen 17388
gen 17389
mp 75 17308 17390
intro 17391
= 226 14655
imp 65 17393
all 17394
= 17197 48
ind 65
= 5524 1
* 0 5
= 1 17399
spec 49 1 1639
refl 48
law 17402
subst 17400 48 0 17401 17403
subst 17398 0 48 17404 17207
mp 17396 17397 17405
= 15956 1
= 17234 1
+ 64 5
* 6 17
= 1 17410
spec 62 1 1639
spec 61 5 17412
refl 14655
law 17414
subst 17411 14655 17409 17413 17415
= 17234 42
refl 17232
law 17418
subst 17417 59 64 1639 17419
subst 17408 17409 14655 17416 17420
subst 17407 17232 14655 17421 17239
intro 17422
gen 17423
mp 17395 17406 17424
gen 17425
mp 67 17392 17426
intro 17427
* 6 198
+ 226 198
= 17429 17430
imp 61 17431
all 17432
+ 17197 0
= 14773 17434
ind 61
= 14777 1
+ 5524 0
= 1 17438
add0 17197
law 17440
refl 17434
law 17442
subst 17439 17434 17197 17441 17443
subst 2283 17197 17434 17444 17210
subst 17437 0 17434 17445 14781
mp 17435 17436 17446
* 173 6
= 17448 1
+ 3671 173
= 17450 1
+ 60 6
+ 69 5
+ 17453 173
= 17454 1
+ 60 5
s 17456
+ 17453 17
s 17458
= 17459 1
+ 17232 1
s 17461
+ 17234 5
s 17463
= 17464 1
+ 17232 198
+ 17234 6
= 17467 16405
refl 17466
law 17469
subst 17468 17232 226 17242 17470
= 1 17467
addS 17232 1
law 17473
subst 17472 17466 17462 17474 17470
subst 17465 17466 17430 17471 17475
= 17459 198
+ 17453 1
+ 1118 5
= 17478 17479
+ 544 1
+ 1136 5
= 17481 17482
all 17483
spec 29 59 1639
spec 17484 1 17485
spec 17480 5 17486
refl 17457
law 17488
subst 17477 17456 17461 17487 17489
subst 17460 17462 17430 17476 17490
addS 60 5
law 17492
subst 17455 17457 17430 17491 17493
= 17450 16409
subst 17495 58 60 1639 14901
subst 17451 17452 17430 17494 17496
mulS 6 1
law 17498
subst 17449 14899 17430 17497 17499
intro 17500
gen 17501
mp 17433 17447 17502
gen 17503
mp 63 17428 17504
intro 17505
* 51 198
= 17507 198
imp 56 17508
all 17509
* 51 0
= 17511 0
ind 56
mul0 51
law 17514
mp 17512 17513 17515
* 51 6
= 17517 1
+ 55 51
+ 241 51
= 17520 1
+ 55 0
s 17522
+ 241 0
s 17524
= 17525 1
subst 6270 55 1 1639 6272
= 17525 198
add0 55
law 17529
refl 17523
law 17531
subst 17528 17522 55 17530 17532
subst 17526 6239 198 17527 17533
addS 55 0
law 17535
subst 17521 17523 198 17534 17536
mulS 51 1
law 17538
subst 17518 17519 198 17537 17539
intro 17540
gen 17541
mp 17510 17516 17542
mp 57 17506 17543
intro 17544
= 10565 1
+ 17197 1
+ 5524 5
= 17548 1
= 17548 13
refl 17547
law 17551
subst 17550 17197 0 17207 17552
subst 17549 2 1 17172 17553
mulS 1 0
law 17555
subst 17546 17547 1 17554 17556
gen 17557
mp 54 17545 17558
intro 17559
* 0 198
= 17561 0
imp 49 17562
all 17563
* 0 0
= 17565 0
ind 49
mul0 0
law 17568
mp 17566 17567 17569
* 0 6
= 17571 1
+ 48 0
+ 17399 0
= 17574 1
add0 48
law 17576
subst 17575 48 0 1639 17577
mulS 0 1
law 17579
subst 17572 17573 0 17578 17580
intro 17581
gen 17582
mp 17564 17570 17583
mp 50 17560 17584
intro 17585
= 118 25
imp 17587 2385
= 133 8
imp 17589 2389
all 17590
spec 40 17 1639
spec 17591 5 17592
spec 17588 1 17593
= 140 1
= 16462 1
spec 14 5 6250
subst 17596 13 8 17597 1639
subst 17595 42 8 17598 16498
mp 36 17594 17599
intro 17600
gen 17601
gen 17602
gen 17603
mp 47 17586 17604
intro 17605
+ 17 198
= 17607 16161
imp 17608 37
imp 38 17609
all 17610
= 6256 3275
imp 17612 109
ind 38
subst 17152 3275 1 6260 1639
subst 1463 6256 1 17615 16421
intro 17616
mp 17613 17614 17617
= 16457 9
inj 25 8
law 17620
+ 117 6
= 17622 1
subst 17623 16161 9 16179 1639
= 1 17622
addS 17 1
law 17626
refl 17607
law 17628
subst 17625 17607 16457 17627 17629
subst 16460 17607 9 17624 17630
mp 17619 17621 17631
mp 36 1639 17632
intro 17633
intro 17634
gen 17635
mp 17611 17618 17636
gen 17637
gen 17638
mp 41 17606 17639
intro 17640
+ 117 18
= 17642 1
+ 17269 5
= 17644 1
+ 10523 1
+ 17 117
+ 17647 1
= 17648 11260
spec 10471 17 10472
spec 17649 1 17650
= 17644 13
spec 8334 5 8335
refl 19
law 17654
subst 17652 18 10523 17653 17655
subst 17645 17646 31 17651 17656
= 1 17644
+ 17269 1
= 17659 11259
spec 11284 5 11285
spec 17660 1 17661
subst 17658 19 20 17662 17655
subst 17643 19 31 17657 17663
gen 17664
gen 17665
gen 17666
mp 35 17641 17667
intro 17668
+ 17 13
+ 140 17
= 1 17671
spec 11284 1 11285
spec 10470 5 17673
refl 26
law 17675
subst 17672 26 17670 17674 17676
= 17642 118
refl 20
law 17679
subst 17678 8 13 10780 17680
subst 17643 17670 26 17677 17681
subst 17645 20 26 17682 17662
gen 17683
gen 17684
gen 17685
mp 30 17669 17686
intro 17687
+ 18 198
+ 17 16161
= 17689 17690
imp 21 17691
all 17692
+ 8 0
+ 5 3275
= 17694 17695
ind 21
+ 18 0
= 17698 1
= 18 25
= 1 6256
refl 3275
law 17702
subst 17701 3275 1 6260 17703
refl 8
law 17705
subst 17700 1 3275 17704 17706
add0 8
law 17708
subst 17699 8 17695 17707 17709
mp 17696 17697 17710
+ 17269 6
= 17712 1
s 19
s 17644
= 17715 1
s 20
s 17642
= 17718 1
+ 17 9
+ 117 16174
= 17721 118
refl 17720
law 17723
subst 17722 9 16161 16182 17724
= 1 17721
addS 17 8
law 17727
subst 17726 17720 17717 17728 17724
subst 17719 17720 17690 17725 17729
= 17715 198
refl 17714
law 17732
subst 17731 19 20 1639 17733
subst 17716 17717 17690 17730 17734
addS 18 1
law 17736
subst 17713 17714 17690 17735 17737
intro 17738
gen 17739
mp 17693 17711 17740
gen 17741
gen 17742
mp 24 17688 17743
intro 17744
= 16161 13086
imp 14 17746
all 17747
= 3275 2
ind 14
+ 0 5
= 1 17751
refl 2
law 17753
subst 17752 2 1 17172 17754
subst 17150 1 2 17755 6260
mp 17749 17750 17756
s 13
= 1 13089
spec 11 1 1639
spec 10 5 17760
subst 17759 13086 17758 17761 13140
= 16174 198
refl 9
law 17764
subst 17763 8 13 1639 17765
subst 16175 17758 13086 17762 17766
subst 16417 9 13086 17767 16179
intro 17768
gen 17769
mp 17748 17757 17770
gen 17771
mp 16 17745 17772
intro 17773
+ 6 198
s 16161
= 17775 17776
imp 10 17777
all 17778
+ 198 0
= 17780 6255
ind 10
+ 6 0
= 17783 1
subst 16358 1 3275 17704 16380
add0 198
law 17786
subst 17784 198 6255 17785 17787
mp 17781 17782 17788
+ 173 6
= 17790 1
s 7
s 13092
= 17793 1
s 9
s 16174
= 17796 198
refl 17795
law 17798
subst 17797 9 16161 16182 17799
= 17793 198
refl 17792
law 17802
subst 17801 7 9 1639 17803
subst 17794 17795 17776 17800 17804
addS 6 1
law 17806
subst 17791 17792 17776 17805 17807
intro 17808
gen 17809
mp 17779 17789 17810
gen 17811
mp 12 17774 17812
intro 17813
+ 0 198
= 17815 198
imp 3 17816
all 17817
+ 0 0
= 17819 0
ind 3
add0 0
law 17822
mp 17820 17821 17823
+ 0 6
= 17825 1
s 2
s 17751
= 17828 198
refl 17827
law 17830
subst 17829 2 1 1639 17831
addS 0 1
law 17833
subst 17826 17827 198 17832 17834
intro 17835
gen 17836
mp 17818 17824 17837
mp 4 17814 17838"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False))))))) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (∃ n5 : Nat, ((n1 * n5) = n4)))))))) → False))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end NotDvdPAReplay

-- NotDvdPA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace NotDvdPAReplay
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

end NotDvdPAReplay
