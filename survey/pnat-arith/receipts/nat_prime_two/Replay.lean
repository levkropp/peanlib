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
= 4 2
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 3
= 11 2
imp 12 6
all 13
imp 14 6
= 3 1
imp 16 6
= 3 2
imp 17 18
imp 15 19
all 20
imp 21 6
imp 9 22
imp 23 6"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
* 0 0
+ 201 1
= 202 0
imp 203 83
all 204
imp 205 83
+ 51 1
* 51 51
= 207 208
imp 209 83
all 210
imp 211 83
imp 212 83
imp 206 213
imp 214 83
= 7 17
imp 216 83
all 217
imp 218 83
imp 185 219
all 220
all 221
imp 171 83
imp 223 189
all 224
all 225
* 5 5
s 227
+ 228 1
* 6 6
= 229 230
imp 231 83
all 232
imp 233 83
all 234
+ 227 1
= 236 227
imp 237 83
all 238
imp 239 83
imp 234 83
imp 240 241
imp 242 83
all 243
= 236 17
imp 245 83
all 246
imp 247 83
= 154 230
imp 249 83
all 250
imp 251 83
imp 252 83
imp 248 253
imp 254 83
s 106
= 236 256
imp 257 83
all 258
imp 259 83
s 256
+ 261 1
= 262 230
imp 263 83
all 264
imp 265 83
imp 266 83
imp 260 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 255 272
all 273
all 274
imp 255 83
all 276
imp 277 83
all 278
= 70 5
imp 280 83
all 281
imp 282 83
= 5 51
imp 284 83
s 51
+ 286 1
= 287 5
imp 288 83
all 289
imp 290 83
= 59 17
imp 292 83
all 293
imp 294 83
= 1 51
imp 296 83
= 1 5
imp 297 298
imp 295 299
all 300
imp 301 83
imp 291 302
imp 303 83
imp 304 83
imp 172 305
imp 285 306
imp 283 307
all 308
all 309
= 287 17
imp 311 83
all 312
imp 313 83
imp 171 305
imp 314 315
imp 283 316
all 317
all 318
s 121
+ 320 1
= 321 106
imp 322 83
all 323
imp 324 83
= 207 17
imp 326 83
all 327
imp 328 83
s 140
+ 330 1
= 331 142
imp 332 83
all 333
imp 334 83
imp 102 335
imp 329 336
imp 325 337
all 338
all 339
all 340
all 341
= 7 227
imp 343 83
all 344
imp 345 83
imp 291 346
all 347
imp 255 219
imp 314 349
all 350
all 351
all 349
imp 291 353
all 354
imp 298 83
imp 356 83
imp 297 357
imp 358 83
imp 359 83
imp 295 360
imp 361 83
imp 362 83
all 363
imp 364 83
imp 305 365
imp 291 366
all 367
= 48 5
imp 369 83
all 370
imp 371 83
imp 372 176
all 373
= 5 0
imp 375 83
imp 177 376
imp 283 377
all 378
all 379
= 207 5
imp 381 83
all 382
imp 383 83
= 25 69
imp 385 83
all 386
imp 387 83
imp 384 388
all 389
all 390
imp 177 102
imp 283 392
all 393
all 394
imp 219 83
imp 291 396
imp 397 83
imp 398 83
imp 295 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 305 404
imp 291 405
all 406
* 17 17
+ 408 1
= 409 106
imp 410 83
all 411
imp 412 83
= 236 106
imp 414 83
all 415
imp 416 83
+ 256 1
= 418 230
imp 419 83
all 420
imp 421 83
imp 422 83
imp 417 423
imp 424 83
imp 425 102
imp 413 426
all 427
all 428
all 429
all 426
imp 295 83
imp 431 432
imp 291 433
all 434
imp 435 83
imp 291 436
imp 437 83
imp 304 438
imp 438 304
imp 440 83
imp 439 441
imp 442 83
all 443
= 59 106
imp 445 83
all 446
imp 447 83
imp 448 83
imp 189 449
imp 291 450
all 451
= 1 17
imp 297 453
imp 448 454
all 455
imp 456 83
imp 314 457
imp 458 83
imp 452 459
imp 252 460
imp 314 461
all 462
all 463
= 8 51
imp 465 83
all 466
imp 467 83
= 59 286
imp 469 83
all 470
imp 471 83
imp 472 83
imp 468 473
imp 291 474
all 475
s 286
+ 477 1
* 286 286
= 478 479
imp 480 83
all 481
imp 482 83
= 287 286
imp 484 83
all 485
imp 486 83
= 478 230
imp 488 83
all 489
imp 490 83
imp 189 473
imp 291 492
all 493
= 1 286
imp 297 495
imp 472 496
all 497
imp 498 83
imp 487 499
imp 500 83
imp 494 501
imp 491 502
imp 487 503
hyp
spec 463 286 505
spec 504 51 506
+ 286 0
= 508 286
spec 485 0 505
= 508 1
+ 51 51
= 1 512
= 512 1
+ 51 0
s 515
= 516 178
add0 51
law 518
refl 516
law 520
subst 517 515 51 519 521
addS 51 0
law 523
subst 514 516 286 522 524
refl 512
law 526
subst 513 512 286 525 527
refl 286
law 529
subst 495 286 512 528 530
+ 512 0
add0 512
law 533
+ 1 0
= 508 535
refl 508
law 537
subst 536 286 512 528 538
subst 511 532 512 534 539
subst 511 512 286 531 540
mp 509 510 541
intro 542
mp 487 507 543
+ 477 51
= 545 479
spec 481 51 505
= 545 1
+ 51 512
+ 51 549
= 1 479
= 479 1
* 512 512
= 553 1
+ 512 512
+ 512 1
+ 51 207
= 556 557
+ 51 5
+ 559 1
+ 51 8
= 560 561
all 562
spec 23 51 505
spec 563 51 564
spec 558 512 565
* 51 512
+ 567 567
= 568 1
+ 512 567
= 570 556
= 567 1
+ 208 208
= 573 1
+ 51 208
= 575 207
spec 56 51 505
refl 575
law 578
subst 576 208 51 577 579
+ 1 208
= 573 581
refl 573
law 583
subst 582 208 51 577 584
subst 574 575 512 580 585
* 51 207
+ 208 55
= 587 588
* 51 8
* 51 5
+ 591 55
= 590 592
all 593
spec 74 51 505
spec 594 51 595
spec 589 51 596
subst 572 573 512 586 597
refl 570
law 599
subst 571 567 512 598 600
+ 1 567
= 568 602
refl 568
law 604
subst 603 567 512 598 605
subst 569 570 555 601 606
* 512 1
+ 55 55
= 608 609
* 559 1
+ 55 59
= 611 612
all 613
spec 80 51 505
spec 614 51 615
spec 610 512 616
subst 554 568 555 607 617
subst 554 555 550 566 618
* 512 286
= 620 608
refl 620
law 622
subst 621 286 512 528 623
* 1 286
= 479 625
refl 479
law 627
subst 626 286 512 528 628
subst 552 620 553 624 629
subst 552 553 550 619 630
subst 551 479 550 631 628
+ 549 51
= 633 1
+ 512 51
+ 51 635
= 636 207
spec 558 51 565
refl 636
law 639
subst 637 635 549 638 640
+ 549 1
+ 51 556
= 642 643
spec 563 512 564
spec 644 51 645
subst 634 636 550 641 646
+ 1 51
= 545 648
= 477 1
s 512
= 1 635
= 635 1
s 532
= 654 178
refl 654
law 656
subst 655 532 512 534 657
addS 512 0
law 659
subst 653 654 651 658 660
refl 635
law 662
subst 652 635 651 661 663
= 477 178
refl 477
law 666
subst 665 286 512 528 667
subst 650 651 635 664 668
subst 650 635 549 638 669
refl 545
law 671
subst 649 477 549 670 672
subst 548 633 550 647 673
subst 548 550 479 632 674
mp 546 547 675
intro 676
mp 483 544 677
= 287 51
imp 679 83
all 680
imp 681 83
spec 166 51 505
imp 102 291
imp 314 684
all 685
spec 119 286 505
spec 686 1 687
spec 685 51 688
mp 291 689 505
mp 468 690 505
mp 682 683 691
intro 692
intro 693
intro 694
gen 695
mp 476 678 696
intro 697
= 236 121
imp 699 83
all 700
imp 701 83
= 321 230
imp 703 83
all 704
imp 705 83
imp 706 83
imp 702 707
imp 708 83
imp 709 102
all 710
imp 711 449
imp 291 712
all 713
imp 714 83
imp 314 715
imp 716 83
imp 459 717
imp 717 459
imp 719 83
imp 718 720
spec 443 5 505
mp 719 505 505
intro 723
intro 724
mp 721 722 725
intro 726
dne 727
mp 314 505 505
= 8 106
imp 730 83
all 731
imp 732 83
= 59 121
imp 734 83
all 735
imp 736 83
imp 737 83
imp 733 738
imp 291 739
spec 740 1 505
mp 291 741 505
= 418 5
imp 743 83
all 744
imp 745 83
imp 746 83
imp 747 733
spec 225 5 505
spec 748 1 749
imp 709 83
all 751
spec 278 17 505
= 321 121
imp 754 83
all 755
imp 756 83
spec 166 106 505
* 256 256
+ 759 1
= 760 121
imp 761 83
all 762
imp 763 83
= 321 759
imp 765 83
all 766
imp 767 83
v n5
s 769
+ 770 1
* 320 320
= 771 772
imp 773 83
all 774
imp 775 83
+ 772 1
= 777 5
imp 778 83
all 779
imp 780 83
= 771 5
imp 782 83
all 783
imp 784 83
imp 781 785
imp 776 786
v n6
s 788
+ 789 1
= 790 17
imp 791 83
all 792
imp 793 83
= 790 5
imp 795 83
all 796
imp 797 83
imp 102 798
imp 794 799
all 800
* 153 153
spec 119 256 505
spec 801 802 803
spec 787 106 804
mp 768 805 505
= 760 227
imp 807 83
all 808
imp 809 83
= 777 408
imp 811 83
all 812
imp 813 83
= 409 5
imp 815 83
all 816
imp 817 83
imp 818 781
imp 814 819
* 770 770
+ 821 1
= 822 17
imp 823 83
all 824
imp 825 83
= 822 5
imp 827 83
all 828
imp 829 83
imp 102 830
imp 826 831
all 832
* 1 1
spec 119 802 505
spec 833 834 835
spec 820 106 836
= 321 17
imp 838 83
all 839
imp 840 83
= 321 5
imp 842 83
all 843
imp 844 83
= 777 69
imp 846 83
all 847
imp 848 83
imp 845 849
imp 841 850
= 771 106
imp 852 83
all 853
imp 854 83
* 770 17
+ 856 1
= 857 142
imp 858 83
all 859
imp 860 83
imp 102 861
imp 855 862
all 863
= 790 106
imp 865 83
all 866
imp 867 83
* 789 17
+ 869 1
= 870 142
imp 871 83
all 872
imp 873 83
imp 102 874
imp 868 875
all 876
all 877
spec 151 153 505
spec 878 1 879
spec 864 153 880
spec 851 1 881
= 418 17
imp 883 83
all 884
imp 885 83
imp 115 845
imp 325 887
= 771 17
imp 889 83
all 890
imp 891 83
imp 102 785
imp 892 893
all 894
spec 119 153 505
spec 895 5 896
spec 888 1 897
mp 886 898 505
= 236 769
imp 900 83
all 901
imp 902 83
= 771 230
imp 904 83
all 905
imp 906 83
imp 907 83
imp 903 908
imp 909 83
imp 910 115
spec 911 1 505
mp 709 912 505
mp 102 899 913
mp 746 882 914
mp 746 915 914
mp 810 837 916
mp 702 505 505
intro 918
intro 919
mp 708 505 920
intro 921
dne 922
mp 702 917 923
mp 764 806 924
mp 757 758 925
mp 83 505 926
intro 927
gen 928
mp 752 753 929
intro 930
dne 931
intro 932
mp 223 750 933
mp 189 742 934
mp 448 935 505
intro 936
intro 937
intro 938
gen 939
mp 714 729 940
intro 941
mp 717 728 942
intro 943
intro 944
intro 945
gen 946
gen 947
mp 464 698 948
intro 949
mp 291 505 505
intro 951
intro 952
mp 303 505 953
intro 954
dne 955
mp 291 505 956
imp 425 83
all 958
spec 278 5 505
= 287 106
imp 961 83
all 962
imp 963 83
= 1 106
imp 297 965
imp 737 966
all 967
imp 968 83
imp 964 969
imp 970 83
= 154 106
imp 972 83
all 973
imp 974 83
= 70 106
imp 976 83
all 977
imp 978 83
* 106 1
= 980 5
imp 981 83
all 982
imp 983 83
imp 746 305
imp 964 985
imp 984 986
spec 318 5 505
spec 987 17 988
mp 979 989 505
mp 314 990 505
= 7 106
imp 992 83
all 993
imp 994 83
= 418 153
imp 996 83
all 997
imp 998 83
imp 171 746
imp 999 1000
imp 102 845
imp 841 1002
all 1003
spec 119 6 505
spec 1004 178 1005
spec 1001 17 1006
= 418 6
imp 1008 83
all 1009
imp 1010 83
imp 115 1011
spec 160 5 505
spec 1012 1 1013
imp 709 115
spec 1015 1 505
mp 425 1016 505
mp 102 1014 1017
mp 158 1007 1018
= 7 121
imp 1020 83
all 1021
imp 1022 83
imp 709 1023
spec 354 17 505
mp 964 505 505
intro 1026
intro 1027
mp 970 505 1028
intro 1029
dne 1030
mp 964 1025 1031
spec 1024 1 1032
mp 425 1033 505
mp 995 1019 1034
mp 975 991 1035
mp 971 1036 505
mp 83 505 1037
intro 1038
gen 1039
mp 959 960 1040
intro 1041
dne 1042
intro 1043
intro 1044
intro 1045
gen 1046
mp 435 957 1047
intro 1048
intro 1049
mp 439 505 1050
spec 406 1 505
mp 291 1052 505
mp 305 1053 505
imp 910 102
all 1055
imp 1056 738
imp 291 1057
spec 1058 1 505
= 51 1
imp 1060 83
imp 1061 291
imp 384 1062
spec 195 51 505
spec 1063 1 1064
= 0 1
imp 1066 83
imp 1067 384
imp 91 1068
spec 195 0 505
spec 1069 1 1070
spec 91 1 505
mp 91 1071 1072
= 17 0
imp 1074 83
spec 379 1 505
spec 378 17 1076
= 64 17
spec 446 5 505
* 5 17
= 1080 1
= 1 69
* 1 17
= 70 1083
spec 66 5 505
spec 1084 1 1085
refl 59
law 1087
subst 1082 59 64 1086 1088
subst 1081 59 17 505 1089
mp 1078 1079 1090
intro 1091
mp 448 1077 1092
= 0 17
= 207 106
imp 1095 83
all 1096
imp 1097 83
imp 384 1067
spec 174 0 505
spec 1099 17 1100
= 207 286
imp 1102 83
all 1103
imp 1104 83
imp 291 384
imp 1105 1106
imp 102 384
imp 329 1108
all 1109
spec 119 51 505
spec 1110 286 1111
spec 1107 17 1112
spec 96 51 505
mp 1105 1113 1114
mp 964 1115 505
mp 1098 1101 1116
refl 17
law 1118
subst 965 17 0 505 1119
mp 1094 1117 1120
intro 1121
mp 1075 1093 1122
refl 0
law 1124
subst 176 0 1 505 1125
mp 176 1123 1126
intro 1127
mp 1067 1073 1128
mp 384 1065 1129
= 5 17
= 17 1
imp 1132 83
imp 746 1133
spec 174 5 505
spec 1134 17 1135
mp 975 1136 505
= 70 17
refl 1
law 1139
subst 298 1 51 505 1140
spec 53 5 505
subst 1138 51 1 1141 1142
subst 1082 59 5 1143 1088
subst 1132 59 17 505 1144
mp 1131 1137 1145
intro 1146
refl 51
law 1148
subst 296 51 1 505 1149
mp 296 1147 1150
intro 1151
mp 1061 1130 1152
mp 291 1059 1153
= 409 121
imp 1155 83
all 1156
imp 1157 83
* 106 106
+ 1159 1
= 1160 769
imp 1161 83
all 1162
imp 1163 83
imp 1164 911
= 409 788
imp 1166 83
all 1167
imp 1168 83
= 236 788
imp 1170 83
all 1171
imp 1172 83
= 790 230
imp 1174 83
all 1175
imp 1176 83
imp 1177 83
imp 1173 1178
imp 1179 83
imp 1180 102
imp 1169 1181
all 1182
spec 429 106 505
spec 1183 5 1184
spec 1165 1 1185
* 106 17
+ 1187 1
= 1188 121
imp 1189 83
all 1190
imp 1191 83
= 409 1187
imp 1193 83
all 1194
imp 1195 83
* 121 106
= 1160 1197
imp 1198 83
all 1199
imp 1200 83
+ 1197 1
= 1202 5
imp 1203 83
all 1204
imp 1205 83
= 1160 5
imp 1207 83
all 1208
imp 1209 83
imp 1206 1210
imp 1201 1211
* 121 121
+ 1213 1
= 1214 17
imp 1215 83
all 1216
imp 1217 83
= 1214 5
imp 1219 83
all 1220
imp 1221 83
imp 102 1222
imp 1218 1223
all 1224
spec 119 227 505
spec 1225 69 1226
spec 1212 106 1227
= 25 17
imp 1229 83
all 1230
imp 1231 83
= 25 106
imp 1233 83
all 1234
imp 1235 83
= 107 121
imp 1237 83
all 1238
imp 1239 83
* 121 5
= 1160 1241
imp 1242 83
all 1243
imp 1244 83
imp 115 1245
imp 1240 1246
= 122 769
imp 1248 83
all 1249
imp 1250 83
* 769 5
= 141 1252
imp 1253 83
all 1254
imp 1255 83
imp 102 1256
imp 1251 1257
all 1258
+ 769 1
= 1260 106
imp 1261 83
all 1262
imp 1263 83
* 769 17
+ 1265 1
= 1266 142
imp 1267 83
all 1268
imp 1269 83
imp 102 1270
imp 1264 1271
all 1272
all 1273
spec 151 5 505
spec 1274 17 1275
spec 1259 5 1276
spec 1247 5 1277
imp 111 83
= 122 5
imp 1280 83
all 1281
imp 1282 83
imp 1283 83
= 8 121
imp 1285 83
all 1286
imp 1287 83
imp 1284 1288
spec 191 17 505
spec 1289 5 1290
mp 1279 1291 505
mp 1236 1278 1292
spec 86 5 505
mp 1232 1293 1294
mp 1196 1228 1295
= 69 106
= 1187 1
imp 1298 1206
spec 104 69 505
spec 1299 106 1300
mp 1297 1301 505
mp 1192 1296 1302
mp 1158 1186 1303
mp 709 1304 505
intro 1305
gen 1306
mp 711 1154 1307
mp 448 1308 1092
mp 83 505 1309
intro 1310
all 1015
spec 1058 5 505
mp 314 1313 505
= 1160 121
imp 1315 83
all 1316
imp 1317 83
= 1214 769
imp 1319 83
all 1320
imp 1321 83
imp 910 1283
imp 1322 1323
spec 1183 17 1184
spec 1324 1 1325
= 1160 1187
imp 1327 83
all 1328
imp 1329 83
= 1214 1197
imp 1331 83
all 1332
imp 1333 83
imp 1206 1222
imp 1334 1335
* 769 769
+ 1337 1
= 1338 17
imp 1339 83
all 1340
imp 1341 83
= 1338 5
imp 1343 83
all 1344
imp 1345 83
imp 102 1346
imp 1342 1347
all 1348
spec 119 408 505
spec 1349 69 1350
spec 1336 106 1351
= 107 106
imp 1353 83
all 1354
imp 1355 83
= 122 121
imp 1357 83
all 1358
imp 1359 83
= 1214 1241
imp 1361 83
all 1362
imp 1363 83
imp 1283 1364
imp 1360 1365
= 1260 769
imp 1367 83
all 1368
imp 1369 83
= 1266 1252
imp 1371 83
all 1372
imp 1373 83
imp 102 1374
imp 1370 1375
all 1376
+ 788 1
= 1378 106
imp 1379 83
all 1380
imp 1381 83
* 788 17
+ 1383 1
= 1384 142
imp 1385 83
all 1386
imp 1387 83
imp 102 1388
imp 1382 1389
all 1390
all 1391
spec 151 17 505
spec 1392 17 1393
spec 1377 17 1394
spec 1366 5 1395
spec 86 17 505
mp 1356 1396 1397
mp 111 1398 505
mp 1330 1352 1399
mp 1192 1400 1302
mp 1318 1326 1401
mp 709 1402 505
intro 1403
gen 1404
mp 1312 1314 1405
mp 979 1406 505
mp 83 505 1407
intro 1408
mp 185 1311 1409
intro 1410
dne 1411
mp 83 505 1412
intro 1413
gen 1414
mp 294 505 1415
intro 1416
dne 1417
intro 1418
mp 219 505 505
intro 1420
intro 1421
mp 397 505 1422
intro 1423
dne 1424
mp 219 1419 1425
intro 1426
mp 397 505 953
intro 1428
dne 1429
mp 291 1427 1430
intro 1431
mp 398 505 505
intro 1433
intro 1434
mp 400 505 1435
intro 1436
dne 1437
mp 398 1432 1438
intro 1439
mp 295 505 505
intro 1441
intro 1442
mp 400 505 1443
intro 1444
dne 1445
mp 295 1440 1446
intro 1447
mp 401 1448 505
mp 83 505 1449
intro 1450
gen 1451
mp 403 1054 1452
intro 1453
dne 1454
intro 1455
dne 1456
intro 1457
mp 435 505 505
intro 1459
intro 1460
mp 437 505 1461
intro 1462
dne 1463
mp 435 1458 1464
intro 1465
mp 437 505 953
intro 1467
dne 1468
mp 291 1466 1469
intro 1470
mp 438 1471 505
intro 1472
mp 440 1051 1473
intro 1474
gen 1475
mp 444 950 1476
intro 1477
spec 225 1 505
spec 224 5 1479
= 418 106
imp 1481 83
all 1482
imp 1483 83
spec 166 17 505
+ 230 1
= 1486 106
imp 1487 83
all 1488
imp 1489 83
= 321 802
imp 1491 83
all 1492
imp 1493 83
+ 802 1
= 1495 5
imp 1496 83
all 1497
imp 1498 83
imp 1499 845
imp 1494 1500
* 178 178
spec 895 1502 896
spec 1501 17 1503
mp 422 505 505
intro 1505
intro 1506
mp 424 505 1507
intro 1508
dne 1509
mp 422 1504 1510
= 1486 408
imp 1512 83
all 1513
imp 1514 83
= 1495 1159
imp 1516 83
all 1517
imp 1518 83
imp 1210 1499
imp 1519 1520
= 760 17
imp 1522 83
all 1523
imp 1524 83
= 760 5
imp 1526 83
all 1527
imp 1528 83
imp 102 1529
imp 1525 1530
all 1531
spec 119 1502 505
spec 1532 227 1533
spec 1521 17 1534
= 1495 142
imp 1536 83
all 1537
imp 1538 83
imp 171 1539
imp 975 1540
= 418 121
imp 1542 83
all 1543
imp 1544 83
* 256 17
+ 1546 1
= 1547 1241
imp 1548 83
all 1549
imp 1550 83
imp 102 1551
imp 1545 1552
all 1553
* 320 17
+ 1555 1
= 1556 142
imp 1557 83
all 1558
imp 1559 83
imp 102 1560
imp 325 1561
all 1562
all 1563
spec 151 178 505
spec 1564 5 1565
spec 1554 178 1566
spec 1541 5 1567
mp 219 1568 505
mp 219 1569 505
mp 1515 1535 1570
mp 413 1571 505
mp 1490 1511 1572
mp 1484 1485 1573
intro 1574
mp 396 1480 1575
intro 1576
intro 1577
gen 1578
gen 1579
gen 1580
mp 430 1478 1581
intro 1582
spec 367 1 505
mp 291 1584 505
mp 305 1585 505
imp 995 83
imp 291 1587
imp 1588 83
imp 1589 83
imp 448 1590
imp 1591 83
imp 1592 83
all 1593
imp 1594 83
spec 1593 1 505
spec 378 5 1076
mp 295 1597 505
= 0 5
spec 1099 5 1100
spec 1107 5 1112
mp 1105 1601 1114
mp 314 1602 505
mp 329 1600 1603
refl 5
law 1605
subst 453 5 0 505 1606
mp 1599 1604 1607
intro 1608
mp 376 1598 1609
mp 176 1610 1126
intro 1611
mp 1067 1073 1612
mp 384 1065 1613
mp 296 505 1150
intro 1615
mp 1061 1614 1616
mp 291 505 1617
spec 195 1 505
spec 194 5 1619
spec 394 1 505
spec 393 5 1621
mp 295 1622 505
mp 376 1623 1609
mp 189 1620 1624
mp 356 1625 505
mp 219 1618 1626
intro 1627
mp 398 1441 1628
intro 1629
mp 401 1596 1630
intro 1631
intro 1632
mp 356 505 505
intro 1634
intro 1635
mp 358 505 1636
intro 1637
dne 1638
mp 356 1633 1639
intro 1640
mp 297 505 505
intro 1642
intro 1643
mp 358 505 1644
intro 1645
dne 1646
mp 297 1641 1647
intro 1648
mp 359 505 505
intro 1650
intro 1651
mp 361 505 1652
intro 1653
dne 1654
mp 359 1649 1655
intro 1656
mp 361 505 1443
intro 1658
dne 1659
mp 295 1657 1660
intro 1661
mp 362 1662 505
mp 1595 505 1663
intro 1664
gen 1665
mp 364 1586 1666
intro 1667
dne 1668
intro 1669
intro 1670
gen 1671
mp 407 1583 1672
intro 1673
+ 142 1
= 1675 17
imp 1676 83
all 1677
imp 1678 83
= 107 142
imp 1680 83
all 1681
imp 1682 83
= 122 140
imp 1684 83
all 1685
imp 1686 83
= 141 5
imp 1688 83
all 1689
imp 1690 83
imp 1691 1283
imp 1687 1692
= 1260 17
imp 1694 83
all 1695
imp 1696 83
= 1260 5
imp 1698 83
all 1699
imp 1700 83
imp 102 1701
imp 1697 1702
all 1703
spec 119 17 505
spec 1704 70 1705
spec 1693 5 1706
= 122 1241
imp 1708 83
all 1709
imp 1710 83
imp 384 1711
spec 390 17 505
spec 1712 1 1713
mp 176 505 1126
intro 1715
mp 1067 1073 1716
mp 384 1714 1717
mp 1683 1707 1718
= 142 1
imp 1720 1691
spec 104 70 505
spec 1721 5 1722
mp 280 1723 505
mp 1679 1719 1724
intro 1725
* 17 0
mul0 17
law 1728
= 142 980
refl 70
law 1731
subst 1730 1 0 505 1732
subst 1720 1727 0 1729 1733
= 1 142
subst 1735 70 5 505 1732
subst 1132 70 0 1734 1736
mp 375 505 1737
intro 1738
mp 177 1726 1739
mp 111 505 1740
intro 1741
gen 1742
mp 282 505 1743
intro 1744
dne 1745
intro 1746
intro 1747
gen 1748
gen 1749
mp 395 1674 1750
intro 1751
* 17 51
+ 1753 1
= 1754 69
imp 1755 83
all 1756
imp 1757 83
= 25 1753
imp 1759 83
all 1760
imp 1761 83
* 106 51
= 107 1763
imp 1764 83
all 1765
imp 1766 83
+ 1763 1
= 1768 5
imp 1769 83
all 1770
imp 1771 83
imp 1772 115
imp 1767 1773
= 122 17
imp 1775 83
all 1776
imp 1777 83
imp 102 1283
imp 1778 1779
all 1780
* 5 51
spec 119 5 505
spec 1781 1782 1783
spec 1774 59 1784
= 5 1782
imp 1132 115
spec 104 5 505
spec 1787 1782 1788
= 1 1753
refl 1782
law 1791
subst 1790 1782 5 1142 1792
mp 1786 1789 1793
mp 1762 1785 1794
= 1768 142
imp 1796 83
all 1797
imp 1798 83
imp 384 1799
imp 1356 1800
= 141 1241
imp 1802 83
all 1803
imp 1804 83
imp 102 1805
imp 1360 1806
all 1807
spec 1274 5 1275
spec 1808 51 1809
spec 1801 1 1810
mp 1232 1811 1294
mp 384 1812 505
mp 1758 1795 1813
intro 1814
gen 1815
gen 1816
mp 391 1752 1817
intro 1818
spec 373 1 505
subst 295 5 0 505 505
mp 372 1820 1821
mp 176 505 1822
intro 1823
intro 1824
intro 1825
gen 1826
gen 1827
mp 380 1819 1828
intro 1829
spec 49 1 505
* 0 5
= 1 1832
refl 48
law 1834
subst 1833 48 5 505 1835
subst 1132 48 0 1831 1836
mp 375 505 1837
intro 1838
gen 1839
mp 371 505 1840
intro 1841
dne 1842
intro 1843
gen 1844
mp 374 1830 1845
intro 1846
imp 453 83
imp 1848 83
imp 297 1849
imp 1850 83
imp 1851 83
imp 448 1852
imp 1853 83
imp 1854 83
all 1855
imp 1856 83
spec 1855 1 505
mp 356 1642 505
intro 1859
mp 359 1441 1860
intro 1861
mp 362 1858 1862
intro 1863
mp 1857 505 1864
intro 1865
dne 1866
intro 1867
intro 1868
gen 1869
mp 301 951 1870
intro 1871
mp 304 505 1872
intro 1873
dne 1874
intro 1875
intro 1876
gen 1877
mp 368 1847 1878
intro 1879
imp 425 995
imp 964 1881
spec 351 5 505
spec 1882 1 1883
mp 314 1884 505
mp 255 1885 505
intro 1886
gen 1887
intro 1888
gen 1889
mp 355 1880 1890
intro 1891
imp 115 83
imp 1893 995
spec 221 5 505
spec 1894 1 1895
= 154 17
imp 1897 83
all 1898
imp 1899 83
spec 166 5 505
= 409 17
imp 1902 83
all 1903
imp 1904 83
= 154 408
imp 1906 83
all 1907
imp 1908 83
= 418 1159
imp 1910 83
all 1911
imp 1912 83
imp 1210 746
imp 1913 1914
spec 1004 227 1005
spec 1915 5 1916
spec 347 5 505
mp 314 1918 505
mp 1909 1917 1919
= 409 227
imp 1921 83
all 1922
imp 1923 83
= 1160 408
imp 1925 83
all 1926
imp 1927 83
imp 818 1210
imp 1928 1929
spec 1225 834 1226
spec 1930 5 1931
= 1160 69
imp 1933 83
all 1934
imp 1935 83
imp 115 1936
imp 111 1937
spec 1274 1 1275
spec 149 5 1939
spec 1938 1 1940
mp 102 1941 505
mp 102 1942 505
mp 1924 1932 1943
mp 248 505 505
intro 1945
intro 1946
mp 254 505 1947
intro 1948
dne 1949
mp 248 1944 1950
mp 1905 1920 1951
mp 1900 1901 1952
intro 1953
mp 185 1896 1954
intro 1955
intro 1956
gen 1957
gen 1958
mp 352 1892 1959
intro 1960
s 591
+ 1962 1
= 1963 227
imp 1964 83
all 1965
imp 1966 83
= 7 1962
imp 1968 83
all 1969
imp 1970 83
* 51 17
s 1972
= 154 1973
imp 1974 83
all 1975
imp 1976 83
+ 1973 1
= 1978 5
imp 1979 83
all 1980
imp 1981 83
imp 1982 171
imp 1977 1983
imp 102 746
imp 886 1985
all 1986
s 55
spec 119 178 505
spec 1987 1988 1989
spec 1984 834 1990
= 178 1988
= 6 1
imp 1993 171
spec 104 178 505
spec 1994 1988 1995
= 1 1962
= 1962 1
spec 15 1 505
spec 14 51 1999
+ 5 51
= 1 2001
= 2001 1
s 535
+ 5 0
s 2005
= 2006 178
add0 1
law 2008
refl 2004
law 2010
subst 2007 535 1 2009 2011
addS 1 0
law 2013
subst 2003 2004 178 2012 2014
refl 648
law 2016
subst 2002 648 178 2015 2017
= 1962 178
spec 56 1 505
refl 1988
law 2021
subst 2019 55 1 2020 2022
subst 1998 178 648 2018 2023
subst 1998 648 207 2000 2024
subst 1997 1988 207 2025 2022
subst 1993 648 207 2000 2018
subst 1993 207 1988 2026 2027
mp 1992 1996 2028
mp 1971 1991 2029
= 1978 408
imp 2031 83
all 2032
imp 2033 83
imp 818 1982
imp 2034 2035
* 51 106
s 2037
+ 2038 1
= 2039 17
imp 2040 83
all 2041
imp 2042 83
= 2039 5
imp 2044 83
all 2045
imp 2046 83
imp 102 2047
imp 2043 2048
all 2049
spec 119 1988 505
spec 2050 834 2051
spec 2036 834 2052
= 1978 69
imp 2054 83
all 2055
imp 2056 83
imp 102 2057
imp 329 2058
imp 314 2059
= 1978 142
imp 2061 83
all 2062
imp 2063 83
imp 102 2064
imp 329 2065
imp 964 2066
all 2067
all 2068
spec 341 51 505
spec 2069 1 2070
spec 2068 1 2071
spec 2060 1 2072
mp 291 2073 505
spec 1107 1 1112
mp 1105 2075 1114
mp 291 2076 505
mp 384 2074 2077
spec 86 1 505
mp 86 2078 2079
mp 1967 2053 2080
= 834 834
= 227 1
imp 2083 818
spec 104 834 505
spec 2084 834 2085
refl 834
law 2087
mp 2082 2086 2088
mp 240 2081 2089
mp 1967 2030 2090
intro 2091
gen 2092
mp 348 1961 2093
intro 2094
= 331 1555
imp 2096 83
all 2097
imp 2098 83
* 769 106
s 2100
+ 2101 1
* 770 106
= 2102 2103
imp 2104 83
all 2105
imp 2106 83
+ 2103 1
= 2108 5
imp 2109 83
all 2110
imp 2111 83
= 2102 5
imp 2113 83
all 2114
imp 2115 83
imp 2112 2116
imp 2107 2117
* 788 121
s 2119
+ 2120 1
= 2121 17
imp 2122 83
all 2123
imp 2124 83
= 2121 5
imp 2126 83
all 2127
imp 2128 83
imp 102 2129
imp 2125 2130
all 2131
* 256 5
s 142
spec 119 2134 505
spec 2132 2133 2135
spec 2118 70 2136
+ 140 51
+ 2138 1
= 2139 1555
imp 2140 83
all 2141
imp 2142 83
= 331 2138
imp 2144 83
all 2145
imp 2146 83
+ 2100 51
= 2102 2148
imp 2149 83
all 2150
imp 2151 83
+ 2148 1
= 2153 5
imp 2154 83
all 2155
imp 2156 83
imp 2157 2116
imp 2152 2158
+ 142 51
spec 2132 2160 2135
spec 2159 2133 2161
= 2134 2160
= 330 1
imp 2164 2116
spec 104 2134 505
spec 2165 2160 2166
* 5 106
+ 51 2168
= 1 2138
= 2138 1
+ 2168 51
* 17 121
+ 2173 1
+ 1 2173
= 2174 2175
spec 15 2168 505
spec 2176 51 2177
= 2138 648
* 121 1
* 1 121
= 2180 2181
spec 66 106 505
spec 2182 5 2183
refl 2160
law 2185
subst 2179 142 2168 2184 2186
subst 2171 2172 2169 2178 2187
subst 2170 2160 2169 2188 2186
s 2168
+ 2173 51
= 1 2191
= 2191 1
+ 2168 0
s 2194
+ 2173 0
s 2196
= 2197 178
add0 2168
law 2199
refl 2195
law 2201
subst 2198 2194 2168 2200 2202
addS 2168 0
law 2204
subst 2193 2195 2190 2203 2205
refl 2172
law 2207
subst 2192 2172 2190 2206 2208
= 330 178
refl 2134
law 2211
subst 2210 142 2168 2184 2212
subst 2164 2190 2172 2209 2213
subst 2164 2172 2169 2178 2214
subst 2164 2169 2160 2189 2215
mp 2163 2167 2216
mp 2147 2162 2217
+ 140 17
+ 2219 1
= 2220 1555
imp 2221 83
all 2222
imp 2223 83
= 2139 2219
imp 2225 83
all 2226
imp 2227 83
+ 2100 106
= 2153 2229
imp 2230 83
all 2231
imp 2232 83
+ 2229 1
= 2234 5
imp 2235 83
all 2236
imp 2237 83
imp 2238 2157
imp 2233 2239
+ 2119 51
+ 2241 1
= 2242 17
imp 2243 83
all 2244
imp 2245 83
= 2242 5
imp 2247 83
all 2248
imp 2249 83
imp 102 2250
imp 2246 2251
all 2252
+ 142 5
spec 119 2160 505
spec 2253 2254 2255
spec 2240 2133 2256
= 141 140
imp 2258 83
all 2259
imp 2260 83
+ 2100 1
= 2262 2100
imp 2263 83
all 2264
imp 2265 83
+ 2100 5
= 2153 2267
imp 2268 83
all 2269
imp 2270 83
imp 384 2271
imp 2266 2272
+ 2119 1
= 2274 2119
imp 2275 83
all 2276
imp 2277 83
+ 2119 17
+ 2279 1
+ 2119 5
= 2280 2281
imp 2282 83
all 2283
imp 2284 83
imp 102 2285
imp 2278 2286
all 2287
v n7
* 2289 769
+ 2290 1
= 2291 106
imp 2292 83
all 2293
imp 2294 83
+ 2290 17
+ 2296 1
= 2297 129
imp 2298 83
all 2299
imp 2300 83
imp 102 2301
imp 2295 2302
all 2303
all 2304
spec 138 142 505
spec 2305 142 2306
spec 2288 51 2307
spec 2273 5 2308
spec 86 142 505
mp 2261 2309 2310
mp 329 2311 505
mp 2228 2257 2312
= 2254 2133
= 2219 1
imp 2315 2238
spec 104 2254 505
spec 2316 2133 2317
+ 5 2168
= 1 1555
= 1555 1
+ 51 106
* 2322 5
+ 51 121
* 2324 17
= 2325 1
+ 591 142
+ 1972 140
= 2328 1
+ 5 142
+ 17 140
= 2331 25
refl 2330
law 2333
subst 2332 142 2168 2184 2334
+ 1 140
= 2328 2336
spec 56 5 505
refl 2327
law 2339
subst 2337 591 5 2338 2340
subst 2329 2330 2319 2335 2341
* 2324 1
+ 55 2180
= 2343 2344
spec 614 106 615
spec 2345 5 2346
subst 2326 2327 2319 2342 2347
= 1555 1083
= 320 1
+ 106 51
+ 1 121
= 122 2352
spec 15 106 505
spec 2353 51 2354
+ 121 51
= 1 2356
= 2356 1
+ 106 0
s 2359
+ 121 0
s 2361
= 2362 178
add0 106
law 2364
refl 2360
law 2366
subst 2363 2359 106 2365 2367
addS 106 0
law 2369
subst 2358 2360 256 2368 2370
refl 2351
law 2372
subst 2357 2351 256 2371 2373
subst 2350 2351 2322 2355 2374
refl 2133
law 2376
subst 2349 256 2322 2375 2377
subst 2321 2323 2319 2348 2378
subst 2320 2133 2319 2379 2377
+ 2168 5
spec 2176 5 2177
= 2219 42
refl 2254
law 2384
subst 2383 142 2168 2184 2385
subst 2315 2381 2319 2382 2386
subst 2315 2319 2133 2380 2387
mp 2314 2318 2388
mp 2224 2313 2389
mp 2143 2218 2390
mp 2099 2137 2391
= 771 121
imp 2393 83
all 2394
imp 2395 83
= 2108 1241
imp 2397 83
all 2398
imp 2399 83
imp 115 2400
imp 2396 2401
= 790 769
imp 2403 83
all 2404
imp 2405 83
= 870 1252
imp 2407 83
all 2408
imp 2409 83
imp 102 2410
imp 2406 2411
all 2412
s 2289
+ 2414 1
= 2415 106
imp 2416 83
all 2417
imp 2418 83
* 2414 17
+ 2420 1
= 2421 142
imp 2422 83
all 2423
imp 2424 83
imp 102 2425
imp 2419 2426
all 2427
all 2428
spec 151 256 505
spec 2429 17 2430
spec 2413 5 2431
spec 2402 1 2432
mp 325 2433 505
mp 102 2434 505
mp 1560 2392 2435
intro 2436
intro 2437
intro 2438
gen 2439
gen 2440
gen 2441
gen 2442
mp 342 2095 2443
intro 2444
= 17 51
imp 2446 83
imp 1133 305
imp 2447 2448
imp 984 2449
spec 309 5 505
spec 2450 1 2451
mp 283 2452 505
= 51 5
imp 291 1061
spec 174 51 505
spec 2455 5 2456
mp 314 2457 505
subst 453 5 51 505 1606
mp 2454 2458 2459
intro 2460
mp 285 2453 2461
spec 1134 1 1135
mp 171 2463 505
mp 172 2462 2464
intro 2465
intro 2466
intro 2467
gen 2468
gen 2469
mp 319 2445 2470
intro 2471
mp 301 505 505
intro 2473
intro 2474
mp 303 505 2475
intro 2476
dne 2477
spec 300 5 2478
mp 283 2479 505
mp 285 2480 505
mp 98 505 2481
intro 2482
intro 2483
intro 2484
intro 2485
gen 2486
gen 2487
mp 310 2472 2488
intro 2489
= 236 153
imp 2491 83
all 2492
imp 2493 83
s 153
+ 2495 1
= 2496 230
imp 2497 83
all 2498
imp 2499 83
imp 2500 83
imp 2494 2501
imp 2502 83
imp 2503 83
all 2504
imp 2505 83
imp 278 2506
all 2507
= 236 0
imp 2509 83
all 2510
imp 2511 83
= 207 230
imp 2513 83
all 2514
imp 2515 83
imp 2516 83
imp 2512 2517
imp 2518 83
imp 2519 83
all 2520
imp 2521 83
ind 278
spec 2520 0 505
mp 215 2524 505
intro 2525
mp 2522 2523 2526
= 236 320
imp 2528 83
all 2529
imp 2530 83
s 320
+ 2532 1
= 2533 230
imp 2534 83
all 2535
imp 2536 83
imp 2537 83
imp 2531 2538
imp 2539 83
imp 2540 83
all 2541
imp 2542 83
imp 425 2543
spec 274 5 505
spec 2544 1 2545
mp 255 2546 505
mp 272 505 2547
intro 2548
gen 2549
mp 277 505 2550
intro 2551
dne 2552
intro 2553
gen 2554
mp 2508 2527 2555
mp 279 2490 2556
intro 2557
= 1486 153
imp 2559 83
all 2560
imp 2561 83
s 6
* 2563 2563
= 2496 2564
imp 2565 83
all 2566
imp 2567 83
imp 2568 83
imp 2562 2569
imp 2570 83
spec 270 178 505
* 2495 2495
= 7 2573
imp 2574 83
all 2575
imp 2576 83
imp 2577 83
imp 1499 2578
imp 2579 83
= 8 802
imp 2581 83
all 2582
imp 2583 83
= 230 1
imp 2584 2585
imp 1499 2586
spec 199 1502 505
spec 2587 6 2588
= 262 5
imp 2590 83
all 2591
imp 2592 83
imp 2593 83
= 8 256
imp 2595 83
all 2596
imp 2597 83
imp 2594 2598
spec 225 6 505
spec 2599 1502 2600
mp 2501 2601 505
mp 2562 2589 2602
mp 252 505 505
intro 2604
intro 2605
mp 254 505 2606
intro 2607
dne 2608
mp 252 2603 2609
spec 243 178 505
subst 2580 1502 6 2610 2611
mp 2571 2572 2612
intro 2613
mp 272 505 2614
intro 2615
spec 270 1 505
= 25 153
imp 2618 83
all 2619
imp 2620 83
imp 115 818
imp 413 2622
= 1160 17
imp 2624 83
all 2625
imp 2626 83
imp 102 1210
imp 2627 2628
all 2629
spec 119 834 505
spec 2630 5 2631
spec 2623 6 2632
mp 248 2633 1950
spec 96 5 505
mp 2621 2634 2635
mp 2494 505 2636
mp 2500 2637 505
intro 2638
mp 2503 2617 2639
intro 2640
mp 272 505 2641
intro 2642
mp 2501 2616 2643
intro 2644
dne 2645
intro 2646
gen 2647
gen 2648
mp 275 2558 2649
intro 2650
spec 86 834 505
mp 240 505 2652
spec 234 1 505
mp 234 2653 2654
intro 2655
gen 2656
mp 244 2651 2657
intro 2658
s 834
+ 1 1
+ 2660 2661
= 2662 1502
spec 232 2661 505
+ 5 5
+ 228 2665
= 2666 1
+ 1 834
+ 1 2668
+ 51 2669
= 1 230
* 207 207
* 559 559
= 2673 1
+ 207 2668
spec 563 1 564
spec 562 2668 2676
* 1 207
+ 587 2678
* 51 559
* 5 559
+ 2680 2681
= 2682 1
+ 207 2678
+ 559 2681
= 2685 560
= 2681 1
+ 52 834
+ 1782 227
+ 1 227
= 2689 2690
spec 53 1 505
refl 2688
law 2693
subst 2691 52 1 2692 2694
* 5 207
+ 1782 59
= 2696 2697
spec 74 1 505
spec 73 51 2699
spec 2698 1 2700
subst 2687 2688 2668 2695 2701
refl 2684
law 2703
subst 2686 2678 2668 2702 2704
+ 1 2681
= 2682 2706
= 2680 1
+ 208 591
= 2709 1
+ 51 55
+ 51 591
= 2712 207
refl 2711
law 2714
subst 2713 55 1 2020 2715
+ 1 591
= 2709 2717
refl 588
law 2719
subst 2718 208 51 577 2720
subst 2710 2711 207 2716 2721
spec 589 1 596
subst 2708 588 207 2722 2723
refl 2679
law 2725
subst 2707 587 207 2724 2726
subst 2683 2684 2675 2705 2727
spec 614 1 615
spec 613 207 2729
subst 2674 2679 2675 2728 2730
subst 2674 2675 2670 2677 2731
* 207 178
* 559 6
= 2734 611
refl 2733
law 2736
subst 2735 178 207 2027 2737
* 1 6
= 230 2739
refl 1502
law 2741
subst 2740 178 207 2027 2742
subst 2585 2733 2672 2738 2743
subst 2585 2672 2670 2732 2744
subst 2671 1502 2670 2745 2742
+ 51 834
+ 2747 2661
+ 51 227
+ 2749 2665
= 2750 1
+ 834 2661
+ 51 2752
+ 227 2665
+ 51 2754
= 2755 207
= 2754 1
+ 834 1
+ 1 2758
+ 227 5
+ 5 2760
= 2761 8
= 236 2690
spec 15 834 505
spec 2763 1 2764
refl 2759
law 2766
subst 2762 2758 2668 2765 2767
+ 227 8
+ 5 236
= 2769 2770
+ 408 8
+ 5 409
= 2772 2773
all 2774
spec 34 834 505
spec 2775 1 2776
spec 2771 1 2777
subst 2757 2759 2669 2768 2778
refl 2753
law 2780
subst 2756 2752 2669 2779 2781
+ 2749 1
+ 51 236
= 2783 2784
spec 563 834 564
spec 2785 2661 2786
subst 2751 2753 2670 2782 2787
+ 1 2665
= 2666 2789
= 228 1
+ 834 51
spec 2763 51 2764
+ 227 51
= 1 2794
= 2794 1
+ 834 0
s 2797
+ 227 0
s 2799
= 2800 178
add0 834
law 2802
refl 2798
law 2804
subst 2801 2797 834 2803 2805
addS 834 0
law 2807
subst 2796 2798 2660 2806 2808
refl 2792
law 2810
subst 2795 2792 2660 2809 2811
subst 2791 2792 2747 2793 2812
refl 2662
law 2814
subst 2790 2660 2747 2813 2815
subst 2667 2748 2670 2788 2816
subst 2667 2670 1502 2746 2817
mp 2663 2664 2818
intro 2819
gen 2820
mp 235 2659 2821
intro 2822
imp 189 83
spec 221 1 505
spec 220 5 2825
mp 2824 2826 505
mp 171 505 2827
intro 2828
dne 2829
intro 2830
gen 2831
gen 2832
mp 226 2823 2833
intro 2834
imp 1893 733
spec 191 5 505
spec 2836 1 2837
mp 185 2838 505
mp 189 1620 2839
spec 1787 1 1788
subst 298 1 5 505 1140
mp 98 2841 2842
mp 102 505 2843
intro 2844
mp 356 2840 2845
intro 2846
gen 2847
gen 2848
mp 222 2835 2849
intro 2850
+ 201 0
= 2852 0
spec 204 0 505
= 2852 1
+ 0 0
add0 0
law 2857
= 2852 535
mul0 0
law 2860
refl 2852
law 2862
subst 2859 201 0 2861 2863
subst 2855 2856 0 2858 2864
mp 2853 2854 2865
intro 2866
mp 206 505 2867
= 515 208
spec 210 0 505
= 515 1
= 1 208
refl 208
law 2873
subst 2872 208 51 577 2874
subst 2871 51 208 2875 519
mp 2869 2870 2876
intro 2877
mp 212 2868 2878
intro 2879
mp 215 2851 2880
intro 2881
spec 1004 1 1005
spec 1986 5 2883
imp 1133 746
imp 115 2885
spec 195 5 505
spec 2886 1 2887
mp 102 2888 505
mp 172 2889 505
mp 171 2884 2890
mp 189 2891 505
mp 1900 1901 2892
intro 2893
dne 2894
intro 2895
intro 2896
gen 2897
gen 2898
mp 200 2882 2899
intro 2900
spec 183 1 505
mp 177 2902 505
spec 323 1 505
+ 320 5
= 2905 1
= 1 127
refl 129
law 2908
subst 2907 129 17 505 2909
subst 965 17 129 2910 1119
= 2905 122
subst 453 5 178 505 1606
+ 1 106
+ 51 2914
+ 106 178
+ 121 6
= 1 2917
= 2917 1
+ 106 207
+ 121 559
= 2921 1
+ 51 107
+ 121 5
+ 51 2924
= 2925 207
spec 2353 1 2354
refl 2923
law 2928
subst 2926 107 2914 2927 2929
+ 121 207
+ 51 122
= 2931 2932
+ 769 8
+ 5 1260
= 2934 2935
all 2936
spec 34 106 505
spec 2937 51 2938
spec 2933 1 2939
subst 2922 2923 2915 2930 2940
= 2917 122
refl 2916
law 2943
subst 2942 178 207 2027 2944
subst 2919 2920 2915 2941 2945
subst 2918 2916 2915 2946 2944
+ 2322 1
+ 2324 5
= 2949 1
+ 2324 1
= 2951 2932
spec 563 106 564
spec 2952 1 2953
subst 2950 2923 2915 2930 2954
= 2905 13
refl 418
law 2957
subst 2956 256 2322 2375 2958
subst 2906 2948 2915 2955 2959
subst 2906 2915 2916 2947 2960
subst 2912 178 5 2913 2961
subst 2906 129 17 2911 2962
mp 883 2904 2963
intro 2964
mp 325 505 2965
intro 2966
gen 2967
mp 181 2903 2968
intro 2969
dne 2970
mp 886 505 2971
intro 2972
= 106 1
= 106 107
subst 298 1 0 505 1140
= 1 2359
+ 17 0
add0 17
law 2979
refl 2978
law 2981
subst 2977 2978 17 2980 2982
subst 2975 0 1 2976 2983
subst 2974 25 5 505 2984
mp 37 505 2985
intro 2986
dne 2987
mp 886 505 2988
intro 2989
mp 177 2973 2990
intro 2991
dne 2992
mp 886 505 2993
intro 2994
gen 2995
mp 101 505 2996
intro 2997
dne 2998
intro 2999
intro 3000
gen 3001
gen 3002
mp 196 2901 3003
intro 3004
= 8 153
imp 3006 83
all 3007
imp 3008 83
imp 223 3009
all 3010
imp 191 3011
all 3012
imp 91 83
= 8 0
imp 3015 83
all 3016
imp 3017 83
imp 3014 3018
all 3019
ind 191
mp 91 505 1072
intro 3022
dne 3023
intro 3024
gen 3025
mp 3020 3021 3026
= 25 256
imp 3028 83
all 3029
imp 3030 83
= 8 320
imp 3032 83
all 3033
imp 3034 83
spec 160 1 505
spec 159 17 3036
spec 1289 1 505
= 321 6
imp 3039 83
all 3040
imp 3041 83
imp 1283 3042
spec 160 17 505
spec 3043 1 3044
mp 115 3045 505
subst 845 178 5 2913 3046
mp 886 505 3047
intro 3048
mp 1893 3038 3049
mp 733 3037 3050
subst 3035 178 5 2913 3051
mp 3031 505 3052
intro 3053
gen 3054
mp 181 2903 3055
intro 3056
dne 3057
mp 3009 505 3058
intro 3059
spec 91 6 505
subst 2598 0 1 2976 3061
mp 3009 505 3062
intro 3063
mp 177 3060 3064
intro 3065
dne 3066
intro 3067
gen 3068
intro 3069
gen 3070
mp 3013 3027 3071
mp 192 3005 3072
intro 3073
= 178 0
imp 3075 83
= 6 178
imp 3077 83
all 3078
imp 3079 83
imp 3076 3080
imp 183 3081
all 3082
= 0 0
imp 3084 83
= 0 178
imp 3086 83
all 3087
imp 3088 83
imp 3085 3089
ind 183
mp 3084 505 1125
intro 3092
dne 3093
intro 3094
mp 3090 3091 3095
= 178 178
spec 3078 1 505
refl 178
law 3099
mp 3097 3098 3100
intro 3101
intro 3102
intro 3103
gen 3104
mp 3083 3096 3105
mp 184 3074 3106
intro 3107
mp 171 2884 505
spec 104 1 505
spec 103 5 3110
subst 453 5 1 505 1606
mp 298 3111 3112
mp 189 3109 3113
mp 1900 1901 3114
intro 3115
intro 3116
gen 3117
gen 3118
mp 175 3108 3119
intro 3120
nz 1
law 3122
+ 5 178
= 3124 2005
+ 1 6
= 3126 535
= 6 0
imp 3127 3128
+ 1 153
= 3130 13
= 153 5
imp 3131 3132
all 3133
spec 46 178 505
spec 3134 0 3135
spec 3129 5 3136
+ 17 6
= 3138 1
+ 153 5
= 3140 1
= 1 2978
add0 5
law 3143
refl 2005
law 3145
subst 3142 2005 5 3144 3146
subst 3141 5 2005 3147 505
+ 51 13
= 1 3140
+ 51 17
+ 3151 5
= 3152 1
+ 51 18
= 3154 207
= 25 42
spec 15 5 505
spec 3156 1 3157
refl 561
law 3159
subst 3155 8 13 3158 3160
+ 3151 1
+ 51 25
= 3162 3163
spec 563 5 564
spec 3164 1 3165
subst 3153 561 3149 3161 3166
= 3140 13
= 153 1
spec 3156 51 3157
+ 17 51
= 1 3171
= 3171 1
s 2978
= 3174 178
refl 2006
law 3176
subst 3175 2005 5 3144 3177
addS 5 0
law 3179
subst 3173 2006 6 3178 3180
refl 2001
law 3182
subst 3172 2001 6 3181 3183
subst 3169 2001 559 3170 3184
refl 7
law 3186
subst 3168 6 559 3185 3187
subst 3141 560 3149 3167 3188
subst 3150 7 3149 3189 3187
+ 5 207
+ 17 559
= 3192 1
+ 17 207
= 3194 3163
+ 106 8
+ 5 107
= 3196 3197
all 3198
spec 34 5 505
spec 3199 51 3200
spec 3195 1 3201
subst 3193 561 3149 3161 3202
= 3138 25
refl 3124
law 3205
subst 3204 178 207 2027 3206
subst 3139 3191 3149 3203 3207
subst 3139 3149 7 3190 3208
subst 3139 7 2005 3148 3209
mp 3125 3137 3210
mp 3075 3123 3211
mp 83 505 3212
intro 3213
gen 3214
mp 164 505 3215
intro 3216
dne 3217
intro 3218
gen 3219
mp 167 3121 3220
intro 3221
spec 997 1 505
+ 256 5
= 3224 178
= 1 129
refl 25
law 3227
subst 3226 25 5 505 3228
subst 453 5 25 3229 1606
= 3224 1
+ 51 42
s 25
s 129
= 1 3234
= 3234 1
+ 42 51
+ 5 106
+ 3238 51
= 3239 1
+ 1 3151
= 3191 561
spec 34 1 505
spec 33 51 3243
spec 3242 17 3244
+ 1 3171
+ 5 2351
= 3247 8
= 107 2914
spec 15 17 505
spec 3249 51 3250
refl 3246
law 3252
subst 3248 3171 3151 3251 3253
+ 3238 1
= 3255 3197
spec 23 1 505
spec 22 17 3257
spec 3256 51 3258
subst 3240 3246 3241 3254 3259
subst 3240 3241 3232 3245 3260
s 42
= 1 3239
+ 42 0
s 3264
+ 3238 0
s 3266
= 3267 178
add0 42
law 3269
refl 3265
law 3271
subst 3268 3264 42 3270 3272
addS 42 0
law 3274
subst 3240 3265 3262 3273 3275
refl 3237
law 3277
subst 3263 3237 3262 3276 3278
= 3234 178
spec 3249 1 3250
refl 3233
law 3282
subst 3280 25 42 3281 3283
subst 3236 3262 3237 3279 3284
subst 3236 3237 3232 3261 3285
subst 3235 3233 3232 3286 3283
+ 2322 5
= 3288 1
+ 51 129
= 3290 207
refl 3163
law 3292
subst 3291 25 42 3281 3293
= 2948 2923
spec 563 17 564
spec 3295 1 3296
subst 3289 3163 3232 3294 3297
= 3224 13
= 256 1
= 1 2351
= 2351 1
= 2360 178
refl 3174
law 3304
subst 3303 2978 17 2980 3305
addS 17 0
law 3307
subst 3302 3174 153 3306 3308
refl 3171
law 3310
subst 3301 3171 153 3309 3311
subst 3300 3171 3151 3251 3312
refl 154
law 3314
subst 3299 153 3151 3313 3315
subst 3231 3162 3232 3298 3316
subst 3231 3232 3233 3287 3317
subst 3225 25 5 3230 3318
mp 155 3223 3319
intro 3320
mp 999 505 3321
intro 3322
gen 3323
mp 101 505 3324
intro 3325
dne 3326
intro 3327
gen 3328
gen 3329
mp 161 3222 3330
intro 3331
= 2262 140
imp 3333 83
all 3334
imp 3335 83
= 2274 2100
imp 3337 83
all 3338
imp 3339 83
+ 2168 2180
+ 2100 3341
= 3342 140
spec 3338 3341 505
+ 2173 64
+ 2119 3345
* 1 106
= 3346 3347
+ 769 5
= 1 769
+ 788 17
= 1 3351
refl 3349
law 3353
subst 3352 3349 121 505 3354
refl 121
law 3356
subst 3350 121 3349 3355 3357
* 3351 5
+ 2173 3359
+ 2119 3360
* 3351 1
= 3361 3362
= 1 2924
refl 107
law 3365
subst 3364 107 17 505 3366
subst 965 17 107 3367 1119
= 3361 1
* 1 769
* 106 769
+ 2168 3371
+ 3370 3372
+ 64 3373
* 3349 107
* 3351 2924
= 1 3376
= 3376 1
+ 5 769
* 3379 2914
+ 17 788
+ 5 121
* 3381 3382
= 3383 1
+ 64 2168
+ 3370 3371
+ 3385 3386
+ 1080 2173
* 5 788
* 121 788
+ 3389 3390
+ 3388 3391
= 3392 1
+ 2168 3386
+ 64 3394
+ 2173 3391
+ 1080 3396
+ 1080 1
= 3397 3398
+ 3389 1
+ 2173 3400
+ 3389 2174
= 3401 3402
+ 3371 8
+ 3371 1
+ 5 3405
= 3404 3406
all 3407
spec 34 2168 505
spec 3408 3370 3409
spec 3403 3371 3410
refl 3395
law 3412
subst 3399 3394 3373 3411 3413
+ 3388 1
+ 1080 2174
= 3415 3416
* 17 106
+ 3418 5
+ 3419 1
+ 3418 8
= 3420 3421
all 3422
spec 23 64 505
spec 3423 2168 3424
spec 3417 3386 3425
subst 3393 3395 3374 3414 3426
* 5 2914
* 769 2914
+ 3428 3429
* 17 3382
* 788 3382
+ 3431 3432
= 3433 1
+ 3385 3429
+ 3388 3432
= 3436 3415
= 3432 1
* 769 1
+ 3439 2100
* 788 5
+ 3441 2119
= 3442 1
+ 3370 2100
+ 3389 2119
= 3445 3400
* 788 1
* 1 788
= 3447 3448
spec 66 769 505
spec 3449 106 3450
refl 3444
law 3452
subst 3446 2100 3371 3451 3453
+ 1 2119
= 3442 3455
spec 3449 1 3450
refl 3440
law 3458
subst 3456 3439 3370 3457 3459
subst 3443 3444 3386 3454 3460
* 788 8
+ 3441 3447
= 3462 3463
* 2289 8
* 2289 5
* 2289 1
+ 3466 3467
= 3465 3468
all 3469
spec 74 769 505
spec 3470 1 3471
spec 3464 106 3472
subst 3438 3440 3386 3461 3473
refl 3435
law 3475
subst 3437 3429 3386 3474 3476
+ 1 3432
= 3433 3478
= 3431 1
+ 59 2168
+ 69 2173
= 3482 2175
refl 3481
law 3484
subst 3483 59 64 1086 3485
* 106 8
+ 142 980
= 3487 3488
all 3489
spec 74 5 505
spec 3490 1 3491
spec 72 106 3492
subst 3480 3481 3385 3486 3493
refl 3430
law 3495
subst 3479 3428 3385 3494 3496
subst 3434 3435 3387 3477 3497
* 3381 1
+ 70 3447
= 3499 3500
* 129 1
+ 980 59
= 3502 3503
all 3504
spec 80 5 505
spec 3505 769 3506
spec 3501 2914 3507
subst 3384 3430 3387 3498 3508
subst 3384 3387 3374 3427 3509
* 3379 107
* 3381 2924
= 3512 3499
refl 3511
law 3514
subst 3513 107 2914 2927 3515
* 1 2924
= 3376 3517
+ 1 788
= 1378 3519
spec 15 769 505
spec 3520 5 3521
refl 3375
law 3523
subst 3518 3349 3379 3522 3524
subst 3378 3511 3380 3516 3525
subst 3378 3380 3374 3510 3526
subst 3377 3375 3374 3527 3524
+ 3370 2168
+ 64 3529
+ 3371 3530
+ 3389 2173
+ 1080 3532
+ 3390 3533
= 3534 1
+ 3371 3529
+ 64 3536
+ 3390 3532
+ 1080 3538
= 3539 3398
= 3538 1
+ 3371 2168
+ 3370 3542
+ 3390 2173
+ 3389 3544
= 3545 3400
+ 3390 1
+ 1 3390
= 3547 3548
spec 15 3371 505
spec 3549 2168 3550
refl 3543
law 3552
subst 3546 3542 3372 3551 3553
+ 3390 3400
+ 3389 3547
= 3555 3556
* 769 2289
+ 3558 8
+ 3558 1
+ 5 3560
= 3559 3561
all 3562
spec 34 3371 505
spec 3563 3370 3564
spec 3557 2168 3565
subst 3541 3543 3373 3554 3566
refl 3537
law 3568
subst 3540 3536 3373 3567 3569
+ 3390 3398
+ 1080 3547
= 3571 3572
spec 3563 64 3564
spec 3573 3529 3574
subst 3535 3537 3374 3570 3575
* 3349 1
+ 2168 3577
+ 3371 3578
+ 3390 3360
= 3580 3547
= 3360 1
+ 64 3370
+ 2168 3583
+ 1080 3389
+ 2173 3585
= 3586 1
+ 2168 3370
+ 64 3588
+ 2173 3389
+ 1080 3590
= 3591 3398
spec 2176 3370 2177
refl 3589
law 3594
subst 3592 3588 3529 3593 3595
+ 2173 3398
= 3597 3416
spec 3408 64 3409
spec 3598 3370 3599
subst 3587 3589 3530 3596 3600
= 3360 2174
= 3359 1
* 3379 1
* 3381 5
= 3605 1
+ 59 3439
+ 69 3441
= 3608 1
+ 64 3439
+ 1080 3441
= 3611 3398
refl 3610
law 3613
subst 3612 3439 3370 3457 3614
+ 1 3441
= 3608 3616
refl 3607
law 3618
subst 3617 59 64 1086 3619
subst 3609 3610 3583 3615 3620
spec 3501 1 3507
subst 3606 3607 3583 3621 3622
= 3359 64
refl 3577
law 3625
subst 3624 3349 3379 3522 3626
subst 3603 3604 3583 3623 3627
refl 3578
law 3629
subst 3602 3577 3583 3628 3630
subst 3582 3584 3530 3601 3631
refl 3579
law 3633
subst 3581 3578 3530 3632 3634
+ 1 3360
= 3361 3636
+ 2100 3578
refl 3638
law 3639
subst 3637 2100 3371 3451 3640
subst 3369 3579 3531 3635 3641
subst 3369 3531 3374 3576 3642
subst 3369 3374 3375 3528 3643
subst 3363 107 17 3368 3644
subst 3348 3349 121 3358 3645
mp 3343 3344 3646
intro 3647
mp 3340 505 3648
intro 3649
gen 3650
mp 110 505 3651
intro 3652
dne 3653
mp 3336 505 3654
intro 3655
gen 3656
mp 125 505 3657
intro 3658
dne 3659
intro 3660
intro 3661
gen 3662
gen 3663
gen 3664
gen 3665
mp 152 3332 3666
intro 3667
+ 769 106
+ 3669 1
= 3670 127
imp 3671 83
all 3672
imp 3673 83
+ 788 121
+ 3675 1
= 3676 3669
imp 3677 83
all 3678
imp 3679 83
+ 3669 8
= 3681 127
spec 3678 8 505
+ 3675 18
= 3684 2914
+ 3351 1
= 3684 3686
= 3684 1
+ 106 769
+ 5 3689
+ 1 3690
+ 3349 107
+ 3351 2924
= 1 3693
= 3693 1
+ 3379 2914
+ 3381 3382
= 3697 1
+ 1 3689
+ 5 3699
spec 3199 1 3200
spec 32 3689 3701
+ 769 2914
+ 5 3703
+ 788 3382
+ 17 3705
= 3706 25
= 3705 1
+ 1 3669
+ 5 3675
= 3710 8
spec 3520 106 3521
refl 3709
law 3713
subst 3711 3669 3689 3712 3714
+ 788 8
+ 5 1378
= 3716 3717
+ 2289 8
+ 2289 1
+ 5 3720
= 3719 3721
all 3722
spec 34 769 505
spec 3723 1 3724
spec 3718 106 3725
subst 3708 3709 3699 3715 3726
refl 3704
law 3728
subst 3707 3703 3699 3727 3729
+ 3381 1
+ 17 1378
= 3731 3732
+ 129 1
= 3734 3196
all 3735
spec 23 5 505
spec 3736 769 3737
spec 3733 2914 3738
subst 3698 3704 3700 3730 3739
subst 3698 3700 3691 3702 3740
+ 3379 107
+ 3381 2924
= 3743 3731
refl 3742
law 3745
subst 3744 107 2914 2927 3746
+ 1 2924
= 3693 3748
refl 3692
law 3750
subst 3749 3349 3379 3522 3751
subst 3695 3742 3696 3747 3752
subst 3695 3696 3691 3741 3753
subst 3694 3692 3691 3754 3751
+ 3689 13
+ 121 788
+ 5 17
+ 3757 3758
= 3759 1
+ 1 3379
+ 106 3761
+ 5 3381
+ 121 3763
= 3764 1
+ 106 3379
+ 1 3766
+ 121 3381
+ 5 3768
= 3769 8
+ 121 25
+ 17 122
= 3771 3772
spec 2937 5 2938
spec 3773 769 3774
refl 3767
law 3776
subst 3770 3766 3690 3775 3777
+ 121 8
+ 5 122
= 3779 3780
spec 2937 1 2938
spec 3781 3379 3782
subst 3765 3767 3691 3778 3783
+ 769 13
+ 106 3785
+ 788 3758
+ 121 3787
= 3788 122
= 3787 1
+ 1 3349
+ 5 3351
= 3792 8
refl 3791
law 3794
subst 3793 3349 3379 3522 3795
spec 3718 5 3725
subst 3790 3791 3761 3796 3797
refl 3786
law 3799
subst 3789 3785 3761 3798 3800
+ 3757 1
+ 121 1378
= 3802 3803
+ 3349 1
= 3805 2934
all 3806
spec 23 106 505
spec 3807 769 3808
spec 3804 13 3809
subst 3760 3786 3762 3801 3810
subst 3760 3762 3691 3784 3811
+ 3689 8
+ 3757 18
= 3814 3802
refl 3813
law 3816
subst 3815 8 13 3158 3817
+ 1 18
= 3684 3819
refl 3681
law 3821
subst 3820 3669 3689 3712 3822
subst 3688 3813 3756 3818 3823
subst 3688 3756 3691 3812 3824
subst 3688 3691 3692 3755 3825
subst 3687 107 17 3368 3826
subst 3685 3349 121 3358 3827
mp 3682 3683 3828
intro 3829
mp 3680 505 3830
intro 3831
gen 3832
mp 110 505 3833
intro 3834
dne 3835
mp 3674 505 3836
intro 3837
gen 3838
mp 125 505 3839
intro 3840
dne 3841
intro 3842
intro 3843
gen 3844
gen 3845
gen 3846
gen 3847
mp 139 3668 3848
intro 3849
= 3779 17
spec 1262 8 505
+ 769 18
= 3853 1
= 3853 13
= 1 121
+ 769 17
= 1 3857
refl 2924
law 3859
subst 3858 2924 106 505 3860
refl 106
law 3862
subst 3856 106 2924 3861 3863
+ 1 3382
+ 2924 1
+ 3857 5
= 1 3867
= 3867 1
+ 3382 1
+ 17 769
+ 3871 5
= 3872 1
+ 5 2352
spec 32 121 3701
+ 17 3349
= 3876 25
+ 1 769
= 1260 3878
spec 15 121 505
spec 3879 1 3880
refl 3780
law 3882
subst 3877 122 2352 3881 3883
+ 3871 1
+ 17 1260
= 3885 3886
spec 3736 121 3737
spec 3887 1 3888
subst 3873 3780 3874 3884 3889
subst 3873 3874 3865 3875 3890
= 3867 13
spec 3879 5 3880
refl 3866
law 3894
subst 3892 2924 3382 3893 3895
subst 3869 3870 3865 3891 3896
subst 3868 3866 3865 3897 3895
+ 121 13
+ 769 3758
= 3900 1
+ 5 3857
= 3902 8
refl 3748
law 3904
subst 3903 2924 3382 3893 3905
all 3718
spec 34 121 505
spec 3907 1 3908
spec 2936 5 3909
subst 3901 3748 3865 3906 3910
= 3853 1260
refl 3779
law 3913
subst 3912 8 13 3158 3914
subst 3854 3899 3865 3911 3915
subst 3854 3865 3866 3898 3916
subst 3855 2924 106 3864 3917
subst 3854 107 17 3368 3918
mp 3851 3852 3919
intro 3920
mp 1264 505 3921
intro 3922
gen 3923
mp 110 505 3924
intro 3925
dne 3926
mp 1778 505 3927
intro 3928
gen 3929
mp 110 505 3930
intro 3931
dne 3932
intro 3933
intro 3934
gen 3935
gen 3936
gen 3937
mp 120 3850 3938
intro 3939
= 2005 1
spec 100 0 505
= 2978 1
subst 3943 5 1 505 3144
mp 3941 3942 3944
intro 3945
intro 3946
gen 3947
gen 3948
mp 105 3940 3949
intro 3950
= 648 178
spec 94 51 505
= 1 6
subst 3954 178 207 2027 3100
subst 2003 207 178 3955 2000
mp 3952 3953 3956
intro 3957
gen 3958
mp 97 3951 3959
intro 3960
spec 89 1 505
spec 3 1 505
mp 3 3962 3963
intro 3964
gen 3965
mp 92 3961 3966
intro 3967
= 535 1
spec 84 0 505
mp 3969 3970 2009
intro 3971
gen 3972
mp 87 3968 3973
intro 3974
+ 106 17
* 3976 5
= 3977 1
* 1 18
* 5 3976
= 3980 1
+ 1083 64
+ 2168 1080
= 3983 1
+ 70 64
+ 142 1080
= 3986 1675
spec 66 1 505
spec 65 5 3988
refl 3985
law 3990
subst 3987 64 59 3989 3991
+ 1 1080
= 3983 3993
spec 65 17 3988
refl 3982
law 3996
subst 3994 1083 70 3995 3997
subst 3984 3985 77 3992 3998
* 5 107
+ 2168 59
= 4000 4001
spec 73 17 2699
spec 4002 5 4003
subst 3981 3982 77 3999 4004
* 3976 1
* 1 3976
= 4006 4007
spec 66 18 505
spec 4008 1 4009
subst 3978 3979 77 4005 4010
gen 4011
gen 4012
gen 4013
mp 81 3975 4014
intro 4015
* 17 3124
* 17 178
+ 69 4018
= 4017 4019
imp 72 4020
all 4021
* 5 535
* 5 0
+ 59 4024
= 4023 4025
ind 72
* 17 2005
= 4028 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4032 4033
= 1 1727
mul0 5
law 4036
refl 4024
law 4038
subst 4035 4024 0 4037 4039
refl 4031
law 4041
subst 4034 0 4024 4040 4042
= 1 4032
add0 59
law 4045
subst 4044 4031 59 4046 4042
subst 4030 4031 4025 4043 4047
= 4028 70
refl 4023
law 4050
subst 4049 535 1 2009 4051
subst 4029 59 4025 4048 4052
mp 4026 4027 4053
* 106 3138
= 4055 1
* 17 9
s 18
* 106 4058
= 4059 1
+ 68 17
* 106 18
+ 4062 106
= 4063 1
+ 71 17
+ 1187 142
+ 4066 106
= 4067 1
+ 70 17
+ 69 4069
+ 142 106
+ 1187 4071
= 4072 1188
* 106 6
= 1 4074
mulS 17 1
law 4076
refl 4018
law 4078
subst 4075 4018 4069 4077 4079
refl 4070
law 4081
subst 4073 4069 4018 4080 4082
+ 4066 1
+ 1187 1675
= 4084 4085
+ 1197 5
+ 4087 1
+ 1197 8
= 4088 4089
all 4090
spec 23 69 505
spec 4091 70 4092
spec 4086 17 4093
subst 4068 4070 4019 4083 4094
= 4063 2914
refl 4061
law 4097
subst 4096 68 71 505 4098
subst 4064 4065 4019 4095 4099
mulS 17 8
law 4101
subst 4060 4061 4019 4100 4102
= 4055 980
addS 5 1
law 4105
refl 4017
law 4107
subst 4104 3124 9 4106 4108
subst 4056 4057 4019 4103 4109
intro 4110
gen 4111
mp 4022 4054 4112
gen 4113
gen 4114
mp 75 4016 4115
intro 4116
* 5 178
* 178 5
= 4118 4119
imp 65 4120
all 4121
* 1 0
= 4123 48
ind 65
= 4024 1
subst 1833 48 0 1831 1835
mul0 1
law 4128
subst 4126 0 48 4127 4129
mp 4124 4125 4130
* 17 6
= 4132 1
+ 59 5
+ 69 17
= 4135 1
+ 64 5
* 6 17
= 1 4138
spec 62 1 505
spec 61 5 4140
refl 4119
law 4142
subst 4139 4119 4137 4141 4143
= 4135 42
refl 4134
law 4146
subst 4145 59 64 505 4147
subst 4136 4137 4119 4144 4148
mulS 5 1
law 4150
subst 4133 4134 4119 4149 4151
intro 4152
gen 4153
mp 4122 4131 4154
gen 4155
mp 67 4117 4156
intro 4157
* 6 178
+ 4118 178
= 4159 4160
imp 61 4161
all 4162
* 178 0
+ 4123 0
= 4164 4165
ind 61
* 6 0
= 4168 1
+ 4024 0
= 1 4170
add0 4123
law 4172
refl 4165
law 4174
subst 4171 4165 4123 4173 4175
= 1 4024
refl 4123
law 4178
subst 4177 4123 0 4129 4179
subst 1066 4123 4165 4176 4180
mul0 178
law 4182
subst 4169 0 4165 4181 4183
mp 4166 4167 4184
* 153 6
= 4186 1
+ 58 6
* 153 5
+ 4189 153
= 4190 1
+ 60 6
+ 69 5
+ 4193 153
= 4194 1
+ 60 5
s 4196
+ 4193 17
s 4198
= 4199 1
+ 4134 1
s 4201
+ 4135 5
s 4203
= 4204 1
+ 4134 178
+ 4135 6
= 4207 3126
= 1 4132
refl 4118
law 4210
subst 4209 4118 4134 4151 4211
refl 4206
law 4213
subst 4208 4134 4118 4212 4214
= 1 4207
addS 4134 1
law 4217
subst 4216 4206 4202 4218 4214
subst 4205 4206 4160 4215 4219
= 4199 178
+ 4193 1
+ 4033 5
= 4222 4223
+ 1187 5
+ 4225 1
+ 1188 5
= 4226 4227
all 4228
spec 29 59 505
spec 4229 1 4230
spec 4224 5 4231
refl 4197
law 4233
subst 4221 4196 4201 4232 4234
subst 4200 4202 4160 4220 4235
addS 60 5
law 4237
subst 4195 4197 4160 4236 4238
= 4190 3130
refl 4188
law 4241
subst 4240 58 60 505 4242
subst 4191 4192 4160 4239 4243
mulS 6 1
law 4245
subst 4187 4188 4160 4244 4246
intro 4247
gen 4248
mp 4163 4185 4249
gen 4250
mp 63 4158 4251
intro 4252
* 51 178
= 4254 178
imp 56 4255
all 4256
* 51 0
= 4258 0
ind 56
mul0 51
law 4261
mp 4259 4260 4262
* 51 6
= 4264 1
+ 55 51
+ 591 51
= 4267 1
+ 55 0
s 4269
+ 591 0
s 4271
= 4272 1
subst 2019 55 1 505 2022
= 4272 178
add0 55
law 4276
refl 4270
law 4278
subst 4275 4269 55 4277 4279
subst 4273 1988 178 4274 4280
addS 55 0
law 4282
subst 4268 4270 178 4281 4283
mulS 51 1
law 4285
subst 4265 4266 178 4284 4286
intro 4287
gen 4288
mp 4257 4263 4289
mp 57 4253 4290
intro 4291
= 1782 1
+ 4123 1
+ 4024 5
= 4295 1
= 4295 13
refl 4294
law 4298
subst 4297 4123 0 4129 4299
subst 4296 2 1 3963 4300
mulS 1 0
law 4302
subst 4293 4294 1 4301 4303
gen 4304
mp 54 4292 4305
intro 4306
* 0 178
= 4308 0
imp 49 4309
all 4310
= 201 0
ind 49
mp 4312 4313 2861
* 0 6
= 4315 1
+ 48 0
+ 1832 0
= 4318 1
add0 48
law 4320
subst 4319 48 0 505 4321
mulS 0 1
law 4323
subst 4316 4317 0 4322 4324
intro 4325
gen 4326
mp 4311 4314 4327
mp 50 4307 4328
intro 4329
= 107 25
= 106 17
imp 4331 4332
= 122 8
= 121 5
imp 4334 4335
all 4336
spec 40 17 505
spec 4337 5 4338
spec 4333 1 4339
= 129 1
= 3238 1
spec 14 5 1999
subst 4342 13 8 4343 505
subst 4341 42 8 4344 3281
mp 36 4340 4345
intro 4346
gen 4347
gen 4348
gen 4349
mp 47 4330 4350
intro 4351
+ 17 178
= 4353 3124
imp 4354 37
imp 38 4355
all 4356
= 2005 535
imp 4358 98
ind 38
subst 3943 535 1 2009 505
subst 1132 2005 1 4361 3147
intro 4362
mp 4359 4360 4363
= 3233 9
inj 25 8
law 4366
+ 106 6
= 4368 1
subst 4369 3124 9 4106 505
= 1 4368
addS 17 1
law 4372
refl 4353
law 4374
subst 4371 4353 3233 4373 4375
subst 3236 4353 9 4370 4376
mp 4365 4367 4377
mp 36 505 4378
intro 4379
intro 4380
gen 4381
mp 4357 4364 4382
gen 4383
gen 4384
mp 41 4352 4385
intro 4386
+ 106 18
= 4388 1
+ 3976 5
= 4390 1
+ 3758 1
+ 17 106
+ 4393 1
+ 17 107
= 4394 4395
spec 3736 17 3737
spec 4396 1 4397
= 4390 13
spec 3249 5 3250
refl 19
law 4401
subst 4399 18 3758 4400 4402
subst 4391 4392 31 4398 4403
= 1 4390
+ 3976 1
+ 106 25
= 4406 4407
= 3866 3779
all 4409
spec 23 17 505
spec 4410 5 4411
spec 4408 1 4412
subst 4405 19 20 4413 4402
subst 4389 19 31 4404 4414
gen 4415
gen 4416
gen 4417
mp 35 4387 4418
intro 4419
+ 17 13
+ 129 17
= 1 4422
spec 4410 1 4411
spec 3735 5 4424
refl 26
law 4426
subst 4423 26 4421 4425 4427
= 4388 107
refl 20
law 4430
subst 4429 8 13 3158 4431
subst 4389 4421 26 4428 4432
subst 4391 20 26 4433 4413
gen 4434
gen 4435
gen 4436
mp 30 4420 4437
intro 4438
+ 18 178
+ 17 3124
= 4440 4441
imp 21 4442
all 4443
+ 8 0
+ 5 535
= 4445 4446
ind 21
+ 18 0
= 4449 1
= 18 25
= 1 2005
refl 535
law 4453
subst 4452 535 1 2009 4454
refl 8
law 4456
subst 4451 1 535 4455 4457
add0 8
law 4459
subst 4450 8 4446 4458 4460
mp 4447 4448 4461
+ 3976 6
= 4463 1
s 19
s 4390
= 4466 1
s 20
s 4388
= 4469 1
+ 17 9
+ 106 4058
= 4472 107
= 1 3138
subst 4474 3124 9 4106 3206
refl 4471
law 4476
subst 4473 9 3124 4475 4477
= 1 4472
addS 17 8
law 4480
subst 4479 4471 4468 4481 4477
subst 4470 4471 4441 4478 4482
= 4466 178
refl 4465
law 4485
subst 4484 19 20 505 4486
subst 4467 4468 4441 4483 4487
addS 18 1
law 4489
subst 4464 4465 4441 4488 4490
intro 4491
gen 4492
mp 4444 4462 4493
gen 4494
gen 4495
mp 24 4439 4496
intro 4497
+ 178 5
= 3124 4499
imp 14 4500
all 4501
= 535 2
ind 14
+ 0 5
= 1 4505
refl 2
law 4507
subst 4506 2 1 3963 4508
subst 3941 1 2 4509 2009
mp 4503 4504 4510
= 4058 1
s 13
+ 6 17
= 1 4514
spec 11 1 505
spec 10 5 4516
refl 4499
law 4518
subst 4515 4499 4513 4517 4519
= 4058 178
refl 9
law 4522
subst 4521 8 13 505 4523
subst 4512 4513 4499 4520 4524
subst 3139 9 4499 4525 4106
intro 4526
gen 4527
mp 4502 4511 4528
gen 4529
mp 16 4498 4530
intro 4531
+ 6 178
s 3124
= 4533 4534
imp 10 4535
all 4536
+ 178 0
= 4538 2004
ind 10
+ 6 0
= 4541 1
subst 3077 1 535 4455 3100
add0 178
law 4544
subst 4542 178 2004 4543 4545
mp 4539 4540 4546
+ 153 6
= 4548 1
s 7
s 3140
= 4551 1
s 9
s 4058
= 4554 178
refl 4553
law 4556
subst 4555 9 3124 4475 4557
= 4551 178
refl 4550
law 4560
subst 4559 7 9 505 4561
subst 4552 4553 4534 4558 4562
addS 6 1
law 4564
subst 4549 4550 4534 4563 4565
intro 4566
gen 4567
mp 4537 4547 4568
gen 4569
mp 12 4532 4570
intro 4571
+ 0 178
= 4573 178
imp 3 4574
all 4575
= 2856 0
ind 3
mp 4577 4578 2858
+ 0 6
= 4580 1
s 2
s 4505
= 4583 178
refl 4582
law 4585
subst 4584 2 1 505 4586
addS 0 1
law 4588
subst 4581 4582 178 4587 4589
intro 4590
gen 4591
mp 4576 4579 4592
mp 4 4572 4593"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) :=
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
