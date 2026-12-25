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
  peanis_table% "v n3
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
v n1
+ 9 10
= 11 0
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 10 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
s 0
+ 25 1
= 26 3
imp 27 5
all 28
imp 29 5
+ 9 1
= 31 0
imp 30 32
s 19
= 1 34
imp 18 35
imp 36 5
imp 33 37
imp 38 5
= 1 10
imp 30 40
imp 41 37
imp 42 5
imp 39 43
imp 24 44
all 45
all 46
all 47
all 48"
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
= 8 6
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 94
imp 115 89
all 116
imp 117 89
= 1 51
imp 118 119
s 94
+ 121 1
= 122 113
imp 123 89
all 124
imp 125 89
= 1 5
imp 126 127
hyp
= 25 18
= 13 42
= 5 17
imp 131 132
spec 46 1 129
spec 45 5 134
spec 133 17 135
+ 94 5
= 137 1
+ 94 17
= 1 139
= 95 113
imp 141 89
all 142
imp 143 89
= 18 94
imp 144 145
= 5 0
imp 118 147
imp 148 89
imp 146 149
mp 146 129 129
intro 151
intro 152
mp 150 129 153
intro 154
dne 155
= 95 121
imp 157 89
all 158
imp 159 89
s 113
= 114 161
imp 162 89
all 163
imp 164 89
+ 161 1
= 166 5
imp 167 89
all 168
imp 169 89
= 114 5
imp 171 89
all 172
imp 173 89
imp 170 174
imp 165 175
v n5
+ 177 1
= 178 17
imp 179 89
all 180
imp 181 89
= 178 5
imp 183 89
all 184
imp 185 89
imp 103 186
imp 182 187
all 188
s 17
spec 111 17 129
spec 189 190 191
spec 176 94 192
spec 92 17 129
mp 160 193 194
mp 126 195 129
mp 144 156 196
refl 18
law 198
subst 140 18 94 197 199
= 25 94
imp 126 201
imp 120 89
imp 202 203
mp 202 129 129
intro 205
intro 206
mp 204 129 207
intro 208
dne 209
mp 126 210 129
subst 138 94 18 200 211
mp 130 136 212
intro 213
mp 128 129 214
mp 120 129 129
intro 216
intro 217
mp 204 129 218
intro 219
dne 220
mp 120 215 221
intro 222
intro 223
intro 224
gen 225
gen 226
gen 227
gen 228
intro 229
= 114 17
imp 231 89
all 232
imp 233 89
= 178 94
imp 235 89
all 236
imp 237 89
+ 113 8
= 239 17
spec 236 8 129
+ 177 18
= 242 1
= 1 94
+ 113 5
= 1 245
refl 95
law 247
subst 246 95 17 129 248
refl 17
law 250
subst 244 17 95 249 251
= 242 13
= 1 113
+ 177 17
= 1 255
refl 245
law 257
subst 256 245 94 129 258
refl 94
law 260
subst 254 94 245 259 261
+ 5 113
+ 1 263
+ 245 1
+ 255 5
= 1 266
= 266 1
+ 263 1
+ 17 177
+ 270 5
= 271 1
+ 1 113
+ 5 273
+ 94 8
+ 5 95
= 275 276
all 277
spec 34 5 129
spec 278 1 279
spec 32 113 280
+ 5 114
+ 177 5
+ 17 283
= 284 25
+ 1 177
= 178 286
spec 15 113 129
spec 287 1 288
refl 282
law 290
subst 285 114 273 289 291
+ 270 1
+ 17 178
= 293 294
+ 137 1
= 296 275
all 297
spec 23 5 129
spec 298 113 299
spec 295 1 300
subst 272 282 274 292 301
subst 272 274 264 281 302
= 266 13
spec 287 5 288
refl 265
law 306
subst 304 245 263 305 307
subst 268 269 264 303 308
subst 267 265 264 309 307
+ 113 13
+ 5 17
+ 177 312
= 313 1
+ 1 245
+ 5 255
= 316 8
refl 315
law 318
subst 317 245 263 305 319
+ 177 8
+ 5 178
= 321 322
v n6
+ 324 8
+ 324 1
+ 5 326
= 325 327
all 328
spec 34 113 129
spec 329 1 330
spec 323 5 331
subst 314 315 264 320 332
= 242 178
= 25 42
spec 15 5 129
spec 335 1 336
refl 239
law 338
subst 334 8 13 337 339
subst 243 311 264 333 340
subst 243 264 265 310 341
subst 253 245 94 262 342
subst 243 95 17 252 343
mp 240 241 344
intro 345
mp 238 129 346
intro 347
gen 348
mp 98 129 349
intro 350
dne 351
mp 234 129 352
intro 353
gen 354
mp 98 129 355
intro 356
dne 357
intro 358
intro 359
gen 360
gen 361
gen 362
mp 112 230 363
intro 364
+ 1 51
s 1
= 366 367
spec 90 51 129
+ 5 51
= 370 1
+ 51 1
= 1 6
= 6 1
spec 15 1 129
spec 14 51 375
= 1 370
+ 1 0
s 378
+ 5 0
s 380
= 381 367
add0 1
law 383
refl 379
law 385
subst 382 378 1 384 386
addS 1 0
law 388
subst 371 379 367 387 389
refl 366
law 391
subst 377 366 367 390 392
subst 374 366 372 376 393
refl 367
law 395
subst 373 367 372 394 396
subst 371 372 367 397 376
mp 368 369 398
intro 399
gen 400
mp 93 365 401
intro 402
* 69 367
* 5 367
* 17 405
= 404 406
imp 84 407
all 408
* 59 0
* 1 0
* 5 411
= 410 412
ind 84
* 69 0
= 415 1
= 0 1
* 5 0
* 17 0
= 419 70
= 1 418
mul0 1
law 422
refl 411
law 424
subst 421 411 0 423 425
refl 418
law 427
subst 420 0 411 426 428
= 1 419
mul0 5
law 431
subst 430 418 0 432 428
subst 417 418 412 429 433
mul0 59
law 435
subst 416 0 412 434 436
mp 413 414 437
* 94 17
* 439 6
= 440 1
+ 82 69
* 439 5
+ 443 439
= 444 1
+ 83 69
* 94 69
+ 447 439
= 448 1
+ 59 5
* 17 450
+ 69 17
* 94 452
* 94 1
= 453 454
* 17 6
= 1 456
mulS 5 1
law 458
refl 405
law 460
subst 457 405 450 459 461
refl 451
law 463
subst 455 450 405 462 464
= 1 453
+ 69 1
* 94 467
+ 447 454
= 468 469
* 113 8
* 113 5
* 113 1
+ 472 473
= 471 474
all 475
spec 74 17 129
spec 476 59 477
spec 470 5 478
subst 466 451 446 479 464
subst 449 451 406 465 480
+ 1 439
= 444 482
refl 442
law 484
subst 483 82 83 129 485
subst 445 446 406 481 486
mulS 69 1
law 488
subst 441 442 406 487 489
intro 490
gen 491
mp 409 438 492
gen 493
gen 494
mp 87 403 495
intro 496
* 139 5
= 498 1
* 1 18
* 5 139
= 501 1
* 1 17
+ 503 64
* 5 94
* 5 17
+ 505 506
= 507 1
+ 70 64
* 94 5
+ 510 506
+ 510 1
= 511 512
spec 66 1 129
spec 65 5 514
refl 509
law 516
subst 513 64 59 515 517
+ 1 506
= 507 519
spec 65 17 514
refl 504
law 522
subst 520 503 70 521 523
subst 508 509 77 518 524
* 5 95
+ 505 59
= 526 527
spec 74 1 129
spec 73 17 529
spec 528 5 530
subst 502 504 77 525 531
* 139 1
* 1 139
= 533 534
spec 66 18 129
spec 535 1 536
subst 499 500 77 532 537
gen 538
gen 539
gen 540
mp 81 497 541
intro 542
+ 5 367
* 17 544
* 17 367
+ 69 546
= 545 547
imp 72 548
all 549
* 5 378
+ 59 418
= 551 552
ind 72
* 17 380
= 555 1
= 69 1
+ 59 0
+ 69 0
= 559 467
refl 558
law 561
subst 560 0 418 433 562
= 1 559
add0 59
law 565
subst 564 558 59 566 562
subst 557 558 552 563 567
= 555 70
refl 551
law 570
subst 569 378 1 384 571
subst 556 59 552 568 572
mp 553 554 573
+ 17 6
* 94 575
= 576 1
* 17 9
s 18
* 94 579
= 580 1
+ 68 17
* 94 18
+ 583 94
= 584 1
+ 71 17
+ 439 510
+ 587 94
= 588 1
+ 70 17
+ 69 590
+ 510 94
+ 439 592
+ 439 1
= 593 594
* 94 6
= 1 596
mulS 17 1
law 598
refl 546
law 600
subst 597 546 590 599 601
refl 591
law 603
subst 595 590 546 602 604
+ 587 1
+ 439 512
= 606 607
* 113 94
+ 609 5
+ 610 1
+ 609 8
= 611 612
all 613
spec 23 69 129
spec 614 70 615
spec 608 17 616
subst 589 591 547 605 617
+ 1 94
= 584 619
refl 582
law 621
subst 620 68 71 129 622
subst 585 586 547 618 623
mulS 17 8
law 625
subst 581 582 547 624 626
= 576 454
addS 5 1
law 629
refl 545
law 631
subst 628 544 9 630 632
subst 577 578 547 627 633
intro 634
gen 635
mp 550 574 636
gen 637
gen 638
mp 75 543 639
intro 640
* 367 5
= 405 642
imp 65 643
all 644
= 411 48
ind 65
= 418 1
* 0 5
= 1 649
spec 49 1 129
refl 48
law 652
subst 650 48 0 651 653
subst 648 0 48 654 423
mp 646 647 655
= 456 1
= 452 1
+ 64 5
* 6 17
= 1 660
spec 62 1 129
spec 61 5 662
refl 642
law 664
subst 661 642 659 663 665
= 452 42
refl 450
law 668
subst 667 59 64 129 669
subst 658 659 642 666 670
subst 657 450 642 671 459
intro 672
gen 673
mp 645 656 674
gen 675
mp 67 641 676
intro 677
* 6 367
+ 405 367
= 679 680
imp 61 681
all 682
* 367 0
+ 411 0
= 684 685
ind 61
* 6 0
= 688 1
+ 418 0
= 1 690
add0 411
law 692
refl 685
law 694
subst 691 685 411 693 695
subst 417 411 685 696 426
mul0 367
law 698
subst 689 0 685 697 699
mp 686 687 700
* 190 6
= 702 1
+ 58 6
* 190 5
+ 705 190
= 706 1
+ 60 6
+ 69 5
+ 709 190
= 710 1
+ 60 5
s 712
+ 709 17
s 714
= 715 1
+ 450 1
s 717
+ 452 5
s 719
= 720 1
+ 450 367
+ 452 6
+ 1 6
= 723 724
refl 722
law 726
subst 725 450 405 462 727
= 1 723
addS 450 1
law 730
subst 729 722 718 731 727
subst 721 722 680 728 732
= 715 367
+ 709 1
+ 467 5
= 735 736
+ 439 5
+ 738 1
+ 594 5
= 739 740
all 741
spec 29 59 129
spec 742 1 743
spec 737 5 744
refl 713
law 746
subst 734 712 717 745 747
subst 716 718 680 733 748
addS 60 5
law 750
subst 711 713 680 749 751
+ 1 190
= 706 753
refl 704
law 755
subst 754 58 60 129 756
subst 707 708 680 752 757
mulS 6 1
law 759
subst 703 704 680 758 760
intro 761
gen 762
mp 683 701 763
gen 764
mp 63 678 765
intro 766
* 51 367
= 768 367
imp 56 769
all 770
* 51 0
= 772 0
ind 56
mul0 51
law 775
mp 773 774 776
* 51 6
= 778 1
+ 55 51
* 51 5
+ 781 51
= 782 1
+ 55 0
s 784
+ 781 0
s 786
= 787 1
s 55
s 781
= 790 367
refl 789
law 792
subst 791 55 1 129 793
= 787 367
add0 55
law 796
refl 785
law 798
subst 795 784 55 797 799
subst 788 789 367 794 800
addS 55 0
law 802
subst 783 785 367 801 803
mulS 51 1
law 805
subst 779 780 367 804 806
intro 807
gen 808
mp 771 777 809
mp 57 767 810
intro 811
* 5 51
= 813 1
+ 411 1
+ 418 5
= 816 1
spec 3 1 129
= 816 13
refl 815
law 820
subst 819 411 0 423 821
subst 817 2 1 818 822
mulS 1 0
law 824
subst 814 815 1 823 825
gen 826
mp 54 812 827
intro 828
* 0 367
= 830 0
imp 49 831
all 832
* 0 0
= 834 0
ind 49
mul0 0
law 837
mp 835 836 838
* 0 6
= 840 1
+ 48 0
+ 649 0
= 843 1
add0 48
law 845
subst 844 48 0 129 846
mulS 0 1
law 848
subst 841 842 0 847 849
intro 850
gen 851
mp 833 839 852
mp 50 829 853
intro 854
= 95 25
= 94 17
imp 856 857
= 114 8
= 113 5
imp 859 860
all 861
spec 40 17 129
spec 862 5 863
spec 858 1 864
+ 5 94
= 866 1
spec 14 5 375
subst 867 13 8 868 129
= 95 619
spec 15 17 129
spec 870 1 871
subst 138 42 8 869 872
mp 36 865 873
intro 874
gen 875
gen 876
gen 877
mp 47 855 878
intro 879
+ 17 367
= 881 544
imp 882 37
imp 38 883
all 884
= 380 378
= 5 1
imp 886 887
ind 38
= 17 1
+ 17 0
= 891 1
subst 892 378 1 384 129
= 1 891
add0 5
law 895
refl 380
law 897
subst 894 380 5 896 898
subst 890 380 1 893 899
intro 900
mp 888 889 901
s 25
= 903 9
inj 25 8
law 905
s 137
= 907 1
+ 94 6
= 909 1
subst 910 544 9 630 129
= 1 909
addS 17 1
law 913
refl 881
law 915
subst 912 881 903 914 916
subst 908 881 9 911 917
mp 904 906 918
mp 36 129 919
intro 920
intro 921
gen 922
mp 885 902 923
gen 924
gen 925
mp 41 880 926
intro 927
+ 94 18
= 929 1
+ 139 5
= 931 1
+ 312 1
+ 17 94
+ 934 1
+ 17 95
= 935 936
spec 298 17 299
spec 937 1 938
= 931 13
spec 870 5 871
refl 19
law 942
subst 940 18 312 941 943
subst 932 933 31 939 944
= 1 931
+ 139 1
+ 94 25
= 947 948
= 265 239
all 950
spec 23 17 129
spec 951 5 952
spec 949 1 953
subst 946 19 20 954 943
subst 930 19 31 945 955
gen 956
gen 957
gen 958
mp 35 928 959
intro 960
+ 17 13
+ 137 17
= 1 963
spec 951 1 952
spec 297 5 965
refl 26
law 967
subst 964 26 962 966 968
= 929 95
refl 20
law 971
subst 970 8 13 337 972
subst 930 962 26 969 973
subst 932 20 26 974 954
gen 975
gen 976
gen 977
mp 30 961 978
intro 979
+ 18 367
+ 17 544
= 981 982
imp 21 983
all 984
+ 8 0
+ 5 378
= 986 987
ind 21
+ 18 0
= 990 1
= 18 25
= 1 380
refl 378
law 994
subst 993 378 1 384 995
refl 8
law 997
subst 992 1 378 996 998
add0 8
law 1000
subst 991 8 987 999 1001
mp 988 989 1002
+ 139 6
= 1004 1
s 19
s 931
= 1007 1
s 20
s 929
= 1010 1
+ 17 9
+ 94 579
= 1013 95
= 1 575
refl 544
law 1016
subst 1015 544 9 630 1017
refl 1012
law 1019
subst 1014 9 544 1018 1020
= 1 1013
addS 17 8
law 1023
subst 1022 1012 1009 1024 1020
subst 1011 1012 982 1021 1025
= 1007 367
refl 1006
law 1028
subst 1027 19 20 129 1029
subst 1008 1009 982 1026 1030
addS 18 1
law 1032
subst 1005 1006 982 1031 1033
intro 1034
gen 1035
mp 985 1003 1036
gen 1037
gen 1038
mp 24 980 1039
intro 1040
+ 367 5
= 544 1042
imp 14 1043
all 1044
= 378 2
ind 14
= 380 1
+ 0 5
= 1 1049
refl 2
law 1051
subst 1050 2 1 818 1052
subst 1048 1 2 1053 384
mp 1046 1047 1054
= 575 1
= 579 1
s 13
+ 6 17
= 1 1059
spec 11 1 129
spec 10 5 1061
refl 1042
law 1063
subst 1060 1042 1058 1062 1064
= 579 367
refl 9
law 1067
subst 1066 8 13 129 1068
subst 1057 1058 1042 1065 1069
subst 1056 9 1042 1070 630
intro 1071
gen 1072
mp 1045 1055 1073
gen 1074
mp 16 1041 1075
intro 1076
+ 6 367
s 544
= 1078 1079
imp 10 1080
all 1081
+ 367 0
= 1083 379
ind 10
+ 6 0
= 1086 1
= 6 367
subst 1088 1 378 996 396
add0 367
law 1090
subst 1087 367 379 1089 1091
mp 1084 1085 1092
+ 190 6
= 1094 1
s 7
+ 190 5
s 1097
= 1098 1
s 9
s 579
= 1101 367
refl 1100
law 1103
subst 1102 9 544 1018 1104
= 1098 367
refl 1096
law 1107
subst 1106 7 9 129 1108
subst 1099 1100 1079 1105 1109
addS 6 1
law 1111
subst 1095 1096 1079 1110 1112
intro 1113
gen 1114
mp 1082 1093 1115
gen 1116
mp 12 1077 1117
intro 1118
+ 0 367
= 1120 367
imp 3 1121
all 1122
+ 0 0
= 1124 0
ind 3
add0 0
law 1127
mp 1125 1126 1128
+ 0 6
= 1130 1
s 2
s 1049
= 1133 367
refl 1132
law 1135
subst 1134 2 1 129 1136
addS 0 1
law 1138
subst 1131 1132 367 1137 1139
intro 1140
gen 1141
mp 1123 1129 1142
mp 4 1119 1143"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = (Nat.succ 0)))) → (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n2)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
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
