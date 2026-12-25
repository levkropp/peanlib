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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
s 0
s 1
v n0
+ 2 3
z
s 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
s 3
= 13 6
imp 12 14
all 15"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
s 17
+ 82 1
= 83 6
imp 84 44
all 85
imp 86 44
imp 53 87
all 88
all 89
= 7 5
imp 91 44
all 92
imp 93 44
imp 94 44
all 95
= 1 0
imp 97 44
s 1
= 5 99
imp 100 44
all 101
imp 102 44
imp 98 103
all 104
imp 49 44
= 83 5
imp 107 44
all 108
imp 109 44
imp 106 110
imp 53 111
all 112
all 113
= 8 17
imp 115 44
all 116
imp 117 44
imp 118 49
imp 53 119
all 120
all 121
imp 87 53
all 123
all 124
s 0
+ 126 1
= 127 6
imp 128 44
all 129
imp 130 44
all 131
= 7 126
imp 133 44
all 134
imp 135 44
= 8 82
imp 137 44
all 138
imp 139 44
= 6 1
imp 140 141
imp 110 142
hyp
spec 121 99 144
spec 143 126 145
s 6
+ 147 1
s 126
= 148 149
imp 150 44
all 151
imp 152 44
s 82
+ 154 1
= 155 6
imp 156 44
all 157
imp 158 44
imp 159 110
spec 124 99 144
spec 160 126 161
mp 153 162 144
mp 136 146 163
spec 131 1 144
mp 131 164 165
intro 166
gen 167
intro 168
imp 47 131
spec 89 0 144
spec 170 1 171
spec 47 1 144
mp 47 172 173
gen 174
mp 132 169 175
intro 176
+ 17 126
+ 178 1
+ 5 126
= 179 180
imp 181 44
all 182
imp 183 44
v n4
+ 185 5
+ 186 1
= 187 18
imp 188 44
all 189
imp 190 44
+ 185 1
= 192 17
imp 193 44
all 194
imp 195 44
imp 191 196
all 197
spec 80 5 144
spec 198 1 199
spec 78 126 200
= 83 180
imp 202 44
all 203
imp 204 44
= 179 82
imp 206 44
all 207
imp 208 44
+ 57 126
+ 210 1
s 57
= 211 212
imp 213 44
all 214
imp 215 44
+ 212 1
= 217 5
imp 218 44
all 219
imp 220 44
= 211 5
imp 222 44
all 223
imp 224 44
imp 221 225
imp 216 226
+ 1 126
+ 185 126
+ 229 1
= 230 17
imp 231 44
all 232
imp 233 44
= 230 5
imp 235 44
all 236
imp 237 44
imp 53 238
imp 234 239
all 240
spec 70 180 144
spec 241 6 242
spec 227 228 243
= 180 6
= 178 1
imp 246 225
spec 55 180 144
spec 247 6 248
+ 126 5
= 1 82
= 82 1
= 25 37
spec 15 5 144
spec 253 126 254
= 1 178
+ 5 0
s 257
+ 17 0
s 259
= 260 99
add0 5
law 262
refl 258
law 264
subst 261 257 5 263 265
addS 5 0
law 267
subst 246 258 6 266 268
refl 180
law 270
subst 256 180 6 269 271
subst 252 180 250 255 272
refl 6
law 274
subst 251 6 250 273 275
subst 246 250 6 276 255
mp 245 249 277
mp 209 244 278
= 7 180
imp 280 44
all 281
imp 282 44
= 217 82
imp 284 44
all 285
imp 286 44
imp 110 221
imp 287 288
s 185
+ 290 1
= 291 17
imp 292 44
all 293
imp 294 44
= 291 5
imp 296 44
all 297
imp 298 44
imp 53 299
imp 295 300
all 301
spec 70 6 144
spec 302 99 303
spec 289 228 304
mp 87 305 144
= 99 228
imp 141 110
spec 55 99 144
spec 308 228 309
= 1 180
spec 15 1 144
spec 14 126 312
refl 228
law 314
subst 311 228 127 313 315
= 180 1
+ 1 0
s 318
= 258 99
add0 1
law 321
refl 319
law 323
subst 320 318 1 322 324
addS 1 0
law 326
subst 317 319 99 325 327
subst 311 228 99 328 315
subst 141 228 127 313 329
subst 141 127 228 316 330
mp 307 310 331
mp 283 306 332
mp 205 279 333
mp 184 201 334
intro 335
gen 336
gen 337
mp 125 177 338
intro 339
= 83 17
imp 341 44
all 342
imp 343 44
spec 95 5 144
= 217 17
imp 346 44
all 347
imp 348 44
imp 53 221
imp 349 350
spec 302 1 303
spec 351 5 352
= 17 1
imp 354 44
imp 355 221
imp 66 356
spec 113 5 144
spec 357 1 358
mp 53 359 144
mp 106 360 144
mp 110 353 361
mp 118 362 144
mp 344 345 363
intro 364
dne 365
intro 366
intro 367
gen 368
gen 369
mp 122 340 370
intro 371
spec 104 1 144
mp 98 373 144
= 291 57
imp 375 44
all 376
imp 377 44
spec 376 1 144
+ 290 5
= 380 1
= 1 57
+ 185 17
= 1 383
refl 72
law 385
subst 384 72 17 144 386
refl 17
law 388
subst 382 17 72 387 389
= 380 192
= 1 17
refl 5
law 393
subst 392 5 99 144 394
+ 1 57
+ 126 396
+ 57 99
+ 185 6
= 1 399
= 399 1
+ 57 127
+ 185 250
= 403 1
+ 126 58
+ 126 186
= 406 127
+ 1 185
= 192 408
spec 15 57 144
spec 409 1 410
refl 405
law 412
subst 407 58 396 411 413
+ 185 127
+ 126 192
= 415 416
v n5
+ 418 8
+ 418 1
+ 5 420
= 419 421
all 422
spec 29 57 144
spec 423 126 424
spec 417 1 425
subst 404 405 397 414 426
= 399 192
refl 398
law 429
subst 428 99 127 330 430
subst 401 402 397 427 431
subst 400 398 397 432 430
+ 126 57
+ 434 1
+ 126 185
+ 436 5
= 437 1
+ 436 1
= 439 416
+ 250 1
+ 126 8
= 441 442
all 443
spec 23 126 144
spec 444 57 445
spec 440 1 446
subst 438 405 397 414 447
= 380 13
= 290 1
spec 409 126 410
= 1 229
= 229 1
+ 57 0
s 454
+ 185 0
s 456
= 457 99
add0 57
law 459
refl 455
law 461
subst 458 454 57 460 462
addS 57 0
law 464
subst 453 455 212 463 465
refl 210
law 467
subst 452 210 212 466 468
subst 450 210 434 451 469
refl 217
law 471
subst 449 212 434 470 472
subst 381 435 397 448 473
subst 381 397 398 433 474
subst 391 99 5 395 475
subst 381 72 17 390 476
mp 346 379 477
intro 478
mp 378 144 479
intro 480
gen 481
mp 102 374 482
intro 483
dne 484
mp 349 144 485
intro 486
= 57 1
= 57 58
= 1 5
refl 1
law 491
subst 490 1 0 144 492
= 1 454
add0 17
law 495
refl 259
law 497
subst 494 259 17 496 498
subst 489 0 1 493 499
subst 488 25 5 144 500
mp 32 144 501
intro 502
dne 503
mp 349 144 504
intro 505
mp 98 487 506
intro 507
dne 508
mp 349 144 509
intro 510
gen 511
mp 52 144 512
intro 513
dne 514
intro 515
intro 516
gen 517
gen 518
mp 114 372 519
intro 520
= 99 0
imp 522 44
= 6 99
imp 524 44
all 525
imp 526 44
imp 523 527
imp 104 528
all 529
= 0 0
imp 531 44
= 0 99
imp 533 44
all 534
imp 535 44
imp 532 536
ind 104
refl 0
law 539
mp 531 144 540
intro 541
dne 542
intro 543
mp 537 538 544
= 99 99
spec 525 1 144
refl 99
law 548
mp 546 547 549
intro 550
intro 551
intro 552
gen 553
mp 530 545 554
mp 105 521 555
intro 556
nz 1
law 558
+ 5 99
= 560 257
+ 1 6
= 562 318
= 6 0
imp 563 564
+ 1 82
= 566 13
= 82 5
imp 567 568
all 569
spec 41 99 144
spec 570 0 571
spec 565 5 572
+ 17 6
= 574 1
+ 82 5
= 576 1
= 1 259
refl 257
law 579
subst 578 257 5 263 580
subst 577 5 257 581 144
+ 126 13
= 1 576
+ 126 17
+ 585 5
= 586 1
+ 126 18
= 588 127
spec 253 1 254
refl 442
law 591
subst 589 8 13 590 592
+ 585 1
+ 126 25
= 594 595
spec 444 5 445
spec 596 1 597
subst 587 442 583 593 598
= 576 13
refl 7
law 601
subst 600 6 250 273 602
subst 577 441 583 599 603
subst 584 7 583 604 602
+ 5 127
+ 17 250
= 607 1
+ 17 127
= 609 595
+ 57 8
+ 5 58
= 611 612
all 613
spec 29 5 144
spec 614 126 615
spec 610 1 616
subst 608 442 583 593 617
= 574 25
refl 560
law 620
subst 619 99 127 330 621
subst 575 606 583 618 622
subst 575 583 7 605 623
subst 575 7 257 582 624
mp 561 573 625
mp 522 559 626
mp 44 144 627
intro 628
gen 629
mp 93 144 630
intro 631
dne 632
intro 633
gen 634
mp 96 557 635
intro 636
spec 285 1 144
+ 212 5
= 639 99
= 1 72
refl 25
law 642
subst 641 25 5 144 643
subst 392 5 25 644 394
= 639 1
+ 126 37
s 25
s 72
= 1 649
= 649 1
+ 37 126
+ 5 57
+ 653 126
= 654 1
+ 1 585
= 606 442
spec 29 1 144
spec 28 126 658
spec 657 17 659
+ 1 178
+ 5 210
= 662 8
= 58 396
spec 15 17 144
spec 664 126 665
refl 661
law 667
subst 663 178 585 666 668
+ 653 1
= 670 612
spec 23 1 144
spec 22 17 672
spec 671 126 673
subst 655 661 656 669 674
subst 655 656 647 660 675
s 37
= 1 654
+ 37 0
s 679
+ 653 0
s 681
= 682 99
add0 37
law 684
refl 680
law 686
subst 683 679 37 685 687
addS 37 0
law 689
subst 655 680 677 688 690
refl 652
law 692
subst 678 652 677 691 693
= 649 99
spec 664 1 665
refl 648
law 697
subst 695 25 37 696 698
subst 651 677 652 694 699
subst 651 652 647 676 700
subst 650 648 647 701 698
+ 434 5
= 703 1
+ 126 72
= 705 127
refl 595
law 707
subst 706 25 37 696 708
= 435 405
spec 444 17 445
spec 710 1 711
subst 704 595 647 709 712
= 639 13
= 212 1
= 1 210
= 210 1
= 455 99
refl 260
law 719
subst 718 259 17 496 720
addS 17 0
law 722
subst 717 260 82 721 723
refl 178
law 725
subst 716 178 82 724 726
subst 715 178 585 666 727
refl 83
law 729
subst 714 82 585 728 730
subst 646 594 647 713 731
subst 646 647 648 702 732
subst 640 25 5 645 733
mp 84 638 734
intro 735
mp 287 144 736
intro 737
gen 738
mp 52 144 739
intro 740
dne 741
intro 742
gen 743
gen 744
mp 90 637 745
intro 746
= 192 57
imp 748 44
all 749
imp 750 44
spec 749 1 144
+ 58 5
= 753 18
= 187 58
= 186 57
imp 755 756
+ 418 17
+ 758 1
= 759 8
= 758 5
imp 760 761
all 762
spec 35 58 144
spec 763 17 764
spec 757 5 765
+ 186 17
= 767 1
+ 1 653
+ 383 5
= 1 770
= 770 1
+ 17 185
+ 773 5
= 774 1
+ 5 396
spec 614 1 615
spec 27 57 777
+ 17 186
= 779 25
refl 612
law 781
subst 780 58 396 411 782
+ 773 1
+ 17 192
= 784 785
= 73 611
all 787
spec 23 5 144
spec 788 57 789
spec 786 1 790
subst 775 612 776 783 791
subst 775 776 769 778 792
= 770 13
spec 409 5 410
refl 73
law 796
subst 794 72 653 795 797
subst 772 670 769 793 798
subst 771 73 769 799 797
+ 396 5
+ 5 185
+ 802 17
= 803 1
+ 1 72
+ 5 383
= 806 8
refl 805
law 808
subst 807 72 653 795 809
+ 802 1
+ 5 192
= 811 812
spec 22 57 672
spec 813 5 814
subst 804 805 769 810 815
= 767 37
refl 753
law 818
subst 817 58 396 411 819
subst 768 801 769 816 820
subst 768 769 73 800 821
subst 768 73 18 144 822
mp 754 766 823
mp 59 752 824
intro 825
mp 751 144 826
intro 827
gen 828
mp 76 144 829
intro 830
dne 831
intro 832
gen 833
gen 834
gen 835
mp 81 747 836
intro 837
= 420 57
imp 839 44
all 840
imp 841 44
+ 185 8
= 843 17
spec 840 8 144
+ 418 18
= 846 1
= 1 186
refl 58
law 849
subst 848 58 17 144 850
subst 382 17 58 851 389
= 846 13
= 1 185
= 1 758
refl 186
law 856
subst 855 186 57 144 857
refl 57
law 859
subst 854 57 186 858 860
+ 1 802
+ 758 5
= 1 863
= 863 1
+ 17 418
+ 866 5
= 867 1
+ 5 408
spec 27 185 777
+ 418 5
+ 17 871
= 872 25
+ 1 418
= 420 874
spec 15 185 144
spec 875 1 876
refl 812
law 878
subst 873 192 408 877 879
+ 866 1
+ 17 420
= 881 882
spec 788 185 789
spec 883 1 884
subst 868 812 869 880 885
subst 868 869 862 870 886
= 863 13
spec 875 5 876
refl 187
law 890
subst 888 186 802 889 891
subst 865 811 862 887 892
subst 864 187 862 893 891
+ 185 13
+ 5 17
+ 418 896
= 897 1
+ 1 186
+ 5 758
= 900 8
refl 899
law 902
subst 901 186 802 889 903
v n6
+ 905 8
+ 905 1
+ 5 907
= 906 908
all 909
spec 29 185 144
spec 910 1 911
spec 422 5 912
subst 898 899 862 904 913
= 846 420
refl 843
law 916
subst 915 8 13 590 917
subst 847 895 862 914 918
subst 847 862 187 894 919
subst 853 186 57 861 920
subst 847 58 17 852 921
mp 844 845 922
intro 923
mp 842 144 924
intro 925
gen 926
mp 61 144 927
intro 928
dne 929
mp 196 144 930
intro 931
gen 932
mp 61 144 933
intro 934
dne 935
intro 936
intro 937
gen 938
gen 939
gen 940
mp 71 838 941
intro 942
= 257 1
spec 51 0 144
= 259 1
subst 946 5 1 144 263
mp 944 945 947
intro 948
intro 949
gen 950
gen 951
mp 56 943 952
intro 953
spec 45 1 144
spec 3 1 144
mp 3 955 956
intro 957
gen 958
mp 48 954 959
intro 960
= 58 25
= 57 17
imp 962 963
= 192 8
= 185 5
imp 965 966
all 967
spec 35 17 144
spec 968 5 969
spec 964 1 970
= 72 1
= 653 1
spec 14 5 312
subst 973 13 8 974 144
subst 972 37 8 975 696
mp 31 971 976
intro 977
gen 978
gen 979
gen 980
mp 42 961 981
intro 982
+ 17 99
= 984 560
imp 985 32
imp 33 986
all 987
= 257 318
imp 989 49
ind 33
subst 946 318 1 322 144
subst 354 257 1 992 581
intro 993
mp 990 991 994
= 648 9
inj 25 8
law 997
+ 57 6
= 999 1
addS 5 1
law 1001
subst 1000 560 9 1002 144
= 1 999
addS 17 1
law 1005
refl 984
law 1007
subst 1004 984 648 1006 1008
subst 651 984 9 1003 1009
mp 996 998 1010
mp 31 144 1011
intro 1012
intro 1013
gen 1014
mp 988 995 1015
gen 1016
gen 1017
mp 36 983 1018
intro 1019
+ 57 18
= 1021 1
+ 57 17
+ 1023 5
= 1024 1
+ 896 1
+ 17 57
+ 1027 1
+ 17 58
= 1028 1029
spec 788 17 789
spec 1030 1 1031
= 1024 13
spec 664 5 665
refl 19
law 1035
subst 1033 18 896 1034 1036
subst 1025 1026 26 1032 1037
= 1 1024
+ 1023 1
+ 57 25
= 1040 1041
= 187 843
all 1043
spec 23 17 144
spec 1044 5 1045
spec 1042 1 1046
subst 1039 19 20 1047 1036
subst 1022 19 26 1038 1048
gen 1049
gen 1050
gen 1051
mp 30 1020 1052
intro 1053
+ 18 99
+ 17 560
= 1055 1056
imp 21 1057
all 1058
+ 8 0
+ 5 318
= 1060 1061
ind 21
+ 18 0
= 1064 1
= 18 25
= 1 257
refl 318
law 1068
subst 1067 318 1 322 1069
refl 8
law 1071
subst 1066 1 318 1070 1072
add0 8
law 1074
subst 1065 8 1061 1073 1075
mp 1062 1063 1076
+ 1023 6
= 1078 1
s 19
s 1024
= 1081 1
s 20
s 1021
= 1084 1
+ 17 9
s 18
+ 57 1087
= 1088 58
= 1 574
subst 1090 560 9 1002 621
refl 1086
law 1092
subst 1089 9 560 1091 1093
= 1 1088
addS 17 8
law 1096
subst 1095 1086 1083 1097 1093
subst 1085 1086 1056 1094 1098
= 1081 99
refl 1080
law 1101
subst 1100 19 20 144 1102
subst 1082 1083 1056 1099 1103
addS 18 1
law 1105
subst 1079 1080 1056 1104 1106
intro 1107
gen 1108
mp 1059 1077 1109
gen 1110
gen 1111
mp 24 1054 1112
intro 1113
+ 99 5
= 560 1115
imp 14 1116
all 1117
= 318 2
ind 14
+ 0 5
= 1 1121
refl 2
law 1123
subst 1122 2 1 956 1124
subst 944 1 2 1125 322
mp 1119 1120 1126
= 1087 1
s 13
+ 6 17
= 1 1130
spec 11 1 144
spec 10 5 1132
refl 1115
law 1134
subst 1131 1115 1129 1133 1135
= 1087 99
refl 9
law 1138
subst 1137 8 13 144 1139
subst 1128 1129 1115 1136 1140
subst 575 9 1115 1141 1002
intro 1142
gen 1143
mp 1118 1127 1144
gen 1145
mp 16 1114 1146
intro 1147
+ 6 99
s 560
= 1149 1150
imp 10 1151
all 1152
+ 99 0
= 1154 319
ind 10
+ 6 0
= 1157 1
subst 524 1 318 1070 549
add0 99
law 1160
subst 1158 99 319 1159 1161
mp 1155 1156 1162
+ 82 6
= 1164 1
s 7
s 576
= 1167 1
s 9
s 1087
= 1170 99
refl 1169
law 1172
subst 1171 9 560 1091 1173
= 1167 99
refl 1166
law 1176
subst 1175 7 9 144 1177
subst 1168 1169 1150 1174 1178
addS 6 1
law 1180
subst 1165 1166 1150 1179 1181
intro 1182
gen 1183
mp 1153 1163 1184
gen 1185
mp 12 1148 1186
intro 1187
+ 0 99
= 1189 99
imp 3 1190
all 1191
+ 0 0
= 1193 0
ind 3
add0 0
law 1196
mp 1194 1195 1197
+ 0 6
= 1199 1
s 2
s 1121
= 1202 99
refl 1201
law 1204
subst 1203 2 1 144 1205
addS 0 1
law 1207
subst 1200 1201 99 1206 1208
intro 1209
gen 1210
mp 1192 1198 1211
mp 4 1188 1212"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ n0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((Nat.succ n0) = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ n0)) + n1) = (Nat.succ (Nat.succ 0)))) → ((Nat.succ n0) = (Nat.succ 0)))) :=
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
