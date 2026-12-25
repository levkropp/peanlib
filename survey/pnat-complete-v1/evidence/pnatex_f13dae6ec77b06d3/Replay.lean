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
s 0
v n0
+ 1 2
v n2
s 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
+ 5 2
= 12 0
imp 13 8
all 14
imp 15 8
imp 16 8
imp 11 17
imp 18 8
imp 19 8
all 20
imp 21 8
all 22"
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
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
s 20
+ 111 0
= 112 9
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 10 8
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 0 1
imp 126 83
s 0
= 8 128
imp 129 83
all 130
imp 131 83
imp 127 132
all 133
imp 92 83
= 11 20
imp 136 83
all 137
imp 138 83
imp 135 139
all 140
all 141
imp 88 83
= 112 8
imp 144 83
all 145
imp 146 83
imp 143 147
imp 92 148
all 149
all 150
= 10 20
imp 152 83
all 153
imp 154 83
imp 135 155
all 156
all 157
= 96 8
= 20 0
+ 96 20
= 161 11
imp 160 162
imp 159 163
all 164
all 165
all 166
all 167
+ 54 0
= 128 169
all 170
* 1 20
+ 172 0
= 8 173
imp 88 174
all 175
all 176
all 177
v n6
v n5
+ 179 180
= 181 20
v n4
+ 183 96
= 184 8
* 179 0
+ 186 183
* 180 0
+ 188 96
+ 187 189
+ 70 8
= 190 191
imp 185 192
imp 182 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200
s 9
+ 202 0
= 203 202
imp 204 83
all 205
imp 206 83
= 10 9
imp 208 83
all 209
imp 210 83
imp 211 83
imp 207 212
imp 213 83
s 111
= 10 215
imp 216 83
all 217
imp 218 83
imp 147 83
imp 219 220
imp 221 83
imp 222 83
hyp
spec 223 128 224
= 203 9
imp 226 83
all 227
imp 228 83
imp 229 83
+ 215 0
= 231 8
imp 232 83
all 233
imp 234 83
imp 235 83
imp 236 219
s 128
spec 157 238 224
spec 237 128 239
spec 124 128 224
= 231 215
imp 242 83
all 243
imp 244 83
imp 235 235
imp 245 246
s 96
s 248
+ 249 0
= 250 20
imp 251 83
all 252
imp 253 83
= 250 8
imp 255 83
all 256
imp 257 83
imp 92 258
imp 254 259
all 260
spec 109 238 224
spec 261 238 262
spec 247 128 263
+ 238 1
= 265 238
spec 205 1 224
+ 202 1
= 268 0
s 54
+ 55 270
= 0 202
= 202 0
+ 54 128
+ 54 9
= 275 0
+ 51 54
+ 55 54
+ 277 278
+ 54 54
= 280 270
+ 1 54
= 282 54
= 279 271
imp 281 284
imp 283 285
= 280 8
+ 55 8
= 279 288
imp 287 289
imp 283 290
all 291
= 282 20
= 279 191
imp 287 294
imp 293 295
all 296
all 297
+ 54 96
= 299 8
+ 55 96
+ 277 301
= 302 191
imp 300 303
imp 293 304
all 305
all 306
all 307
+ 51 183
+ 309 301
= 310 191
imp 185 311
imp 293 312
all 313
all 314
all 315
all 316
+ 1 180
= 318 20
+ 309 189
= 320 191
imp 185 321
imp 319 322
all 323
all 324
all 325
all 326
all 327
spec 200 1 224
spec 328 54 329
spec 317 54 330
spec 308 54 331
spec 298 54 332
spec 292 270 333
spec 286 0 334
spec 6 54 224
mp 283 335 336
= 280 0
+ 54 1
s 339
= 340 128
spec 3 54 224
refl 340
law 343
subst 341 339 54 342 344
addS 54 1
law 346
subst 338 340 270 345 347
mp 281 337 348
= 128 278
= 54 277
* 1 8
+ 352 54
= 54 353
= 9 0
+ 353 0
= 275 356
imp 355 357
imp 354 358
= 54 8
= 111 0
+ 54 111
= 362 11
imp 361 363
imp 360 364
all 365
+ 54 20
= 367 11
imp 160 368
imp 360 369
all 370
all 371
spec 167 54 224
spec 372 128 373
spec 366 277 374
spec 359 278 375
= 54 54
= 54 0
+ 352 0
= 54 379
imp 378 380
spec 177 0 224
spec 176 54 382
spec 381 54 383
refl 54
law 385
mp 377 384 386
mp 351 376 387
+ 54 8
= 389 0
+ 55 1
+ 277 391
= 339 54
= 392 278
imp 393 394
imp 283 395
= 339 8
= 392 288
imp 397 398
imp 283 399
all 400
= 392 191
imp 397 402
imp 293 403
all 404
all 405
spec 308 1 331
spec 406 54 407
spec 401 54 408
spec 396 0 409
mp 283 410 336
mp 393 411 342
= 0 391
= 389 356
imp 88 414
imp 354 415
spec 372 0 373
spec 371 277 417
spec 416 391 418
mp 351 419 387
* 54 8
+ 421 1
= 0 422
= 422 0
add0 0
law 425
= 422 2
spec 56 0 224
refl 391
law 429
subst 427 55 0 428 430
subst 424 2 0 426 431
subst 423 391 0 432 430
mp 413 420 433
subst 390 392 278 412 434
spec 170 0 224
subst 355 169 278 435 436
mp 350 388 437
subst 276 279 271 349 438
spec 170 128 224
subst 273 274 271 439 440
refl 238
law 442
subst 272 238 271 441 443
+ 51 1
+ 271 445
+ 270 1
= 447 270
= 446 271
imp 448 449
imp 393 450
= 447 8
= 446 288
imp 452 453
imp 393 454
all 455
= 339 20
= 446 191
imp 452 458
imp 457 459
all 460
all 461
+ 270 96
= 463 8
+ 51 96
+ 271 465
= 466 191
imp 464 467
imp 457 468
all 469
all 470
all 471
+ 55 183
+ 473 465
= 474 191
imp 185 475
imp 457 476
all 477
all 478
all 479
all 480
+ 54 180
= 482 20
+ 473 189
= 484 191
imp 185 485
imp 483 486
all 487
all 488
all 489
all 490
all 491
spec 200 54 224
spec 492 1 493
spec 481 270 494
spec 472 1 495
spec 462 54 496
spec 456 270 497
spec 451 0 498
mp 393 499 342
spec 3 270 224
mp 448 500 501
= 1 445
= 238 271
+ 421 270
= 202 505
= 1 0
+ 505 0
= 268 508
imp 507 509
imp 506 510
= 215 8
+ 215 1
= 513 11
imp 507 514
imp 512 515
all 516
= 249 8
+ 249 20
= 519 11
imp 160 520
imp 518 521
all 522
all 523
spec 167 238 224
spec 524 1 525
spec 517 271 526
spec 511 445 527
mp 504 528 441
= 1 1
= 1 379
imp 507 531
spec 176 1 382
spec 532 1 533
refl 1
law 535
mp 530 534 536
mp 503 529 537
subst 269 446 271 502 538
subst 269 271 238 444 539
mp 266 267 540
intro 541
mp 207 264 542
mp 229 543 224
mp 229 241 544
intro 545
mp 230 240 546
mp 207 224 547
= 10 111
imp 549 83
all 550
imp 551 83
imp 220 552
spec 157 128 224
spec 553 0 554
spec 124 0 224
= 112 111
imp 557 83
all 558
imp 559 83
imp 147 147
imp 560 561
+ 248 0
= 563 20
imp 564 83
all 565
imp 566 83
= 563 8
imp 568 83
all 569
imp 570 83
imp 92 571
imp 567 572
all 573
spec 109 128 224
spec 574 128 575
spec 562 0 576
+ 128 1
= 578 128
spec 209 1 224
+ 9 1
= 581 0
= 0 9
refl 128
law 584
subst 583 128 278 437 585
+ 278 445
= 587 278
imp 393 588
imp 393 589
= 587 288
imp 397 591
imp 393 592
all 593
= 587 191
imp 397 595
imp 457 596
all 597
all 598
+ 278 465
= 600 191
imp 300 601
imp 457 602
all 603
all 604
all 605
spec 481 54 494
spec 606 1 607
spec 599 54 608
spec 594 54 609
spec 590 0 610
mp 393 611 342
mp 393 612 342
+ 421 54
= 9 614
+ 614 0
= 581 616
imp 507 617
imp 615 618
= 111 8
+ 111 1
= 621 11
imp 507 622
imp 620 623
all 624
= 248 8
+ 248 20
= 627 11
imp 160 628
imp 626 629
all 630
all 631
spec 167 128 224
spec 632 1 633
spec 625 278 634
spec 619 445 635
mp 350 636 437
mp 503 637 537
subst 582 587 278 613 638
subst 582 278 128 586 639
mp 579 580 640
intro 641
mp 211 577 642
mp 123 643 224
mp 123 556 644
intro 645
mp 124 555 646
mp 211 548 647
intro 648
mp 214 225 649
intro 650
gen 651
intro 652
v n7
* 654 8
+ 655 180
* 179 8
+ 657 183
+ 656 658
= 659 0
* 181 0
+ 661 184
+ 654 179
* 663 8
+ 180 183
+ 664 665
= 666 0
+ 70 184
* 96 8
+ 669 665
+ 669 0
= 670 671
refl 668
law 673
subst 672 184 8 224 674
+ 64 665
= 666 676
refl 662
law 678
subst 677 181 20 224 679
subst 667 668 191 675 680
* 0 180
* 0 179
+ 96 183
+ 683 684
+ 682 685
= 0 666
+ 682 683
+ 688 684
* 8 179
* 8 654
+ 690 691
+ 692 0
+ 691 0
+ 690 694
= 693 695
* 20 654
+ 697 8
+ 698 0
+ 697 11
= 699 700
all 701
spec 26 682 224
spec 702 683 703
spec 696 684 704
+ 688 184
+ 692 665
= 707 693
+ 180 0
+ 0 180
= 709 710
spec 18 183 224
spec 711 96 712
refl 706
law 714
subst 708 184 684 713 715
+ 0 665
= 666 717
= 664 0
+ 180 179
* 720 0
+ 179 654
* 722 8
= 723 0
+ 188 186
+ 657 655
= 726 0
+ 682 186
+ 690 655
+ 690 0
= 729 730
* 654 0
* 0 654
= 732 733
spec 66 179 224
spec 734 0 735
refl 728
law 737
subst 731 186 683 736 738
+ 0 655
= 726 740
= 186 683
spec 66 180 224
spec 742 0 743
refl 725
law 745
subst 741 188 682 744 746
subst 727 728 688 739 747
* 722 0
+ 186 732
= 749 750
+ 654 8
* 752 0
+ 732 59
= 753 754
all 755
spec 80 180 224
spec 756 179 757
spec 751 0 758
subst 724 725 688 748 759
= 664 64
+ 654 0
+ 0 654
= 762 763
spec 18 179 224
spec 764 180 765
refl 661
law 767
subst 761 181 720 766 768
subst 719 721 688 760 769
subst 718 661 688 770 679
subst 667 706 689 716 771
subst 667 689 686 705 772
subst 687 662 686 773 679
+ 683 183
+ 682 96
+ 775 776
+ 691 180
+ 690 183
+ 778 779
= 780 0
+ 682 684
+ 683 782
+ 691 730
= 784 695
v n8
* 20 786
+ 787 11
+ 787 0
+ 8 789
= 788 790
all 791
spec 37 683 224
spec 792 682 793
spec 785 684 794
+ 183 776
+ 683 796
+ 180 779
+ 691 798
= 799 694
= 798 0
+ 682 184
+ 690 665
= 803 730
refl 802
law 805
subst 804 184 684 713 806
+ 180 730
+ 690 709
= 808 809
+ 179 11
+ 179 0
+ 8 812
= 811 813
all 814
spec 37 183 224
spec 815 682 816
spec 810 96 817
subst 801 802 782 807 818
refl 797
law 820
subst 800 796 782 819 821
+ 778 0
+ 691 709
= 823 824
+ 787 8
+ 826 0
= 827 788
all 828
spec 26 683 224
spec 829 183 830
spec 825 776 831
subst 781 797 783 822 832
subst 781 783 686 795 833
+ 775 189
+ 778 658
= 836 823
+ 0 183
= 658 838
refl 189
law 840
subst 839 188 682 744 841
refl 835
law 843
subst 837 189 776 842 844
+ 0 658
= 659 846
= 656 710
refl 187
law 849
subst 848 186 683 736 850
refl 190
law 852
subst 847 187 775 851 853
subst 660 835 777 845 854
subst 660 777 686 834 855
subst 660 686 662 774 856
subst 660 662 191 681 857
intro 858
intro 859
gen 860
gen 861
gen 862
gen 863
gen 864
gen 865
gen 866
mp 201 653 867
intro 868
* 1 96
+ 870 8
= 0 871
= 871 0
spec 6 0 224
= 871 16
spec 52 20 224
refl 173
law 877
subst 875 172 1 876 878
subst 873 5 0 874 879
subst 872 173 0 880 878
subst 160 0 173 881 224
intro 882
gen 883
gen 884
gen 885
mp 178 869 886
intro 887
+ 0 54
spec 18 0 224
spec 17 54 890
+ 8 54
= 0 892
= 892 0
s 2
+ 8 1
s 896
= 897 128
refl 895
law 899
subst 898 2 0 426 900
addS 0 1
law 902
subst 894 895 128 901 903
refl 889
law 905
subst 893 889 128 904 906
subst 355 889 169 891 907
gen 908
mp 171 888 909
intro 910
= 184 0
+ 8 20
+ 20 96
= 914 28
refl 913
law 916
subst 915 20 0 224 917
+ 0 96
= 184 919
refl 161
law 921
subst 920 96 8 224 922
subst 912 913 11 918 923
intro 924
intro 925
gen 926
gen 927
gen 928
gen 929
mp 168 911 930
intro 931
= 0 8
imp 933 83
spec 150 0 224
spec 149 8 935
imp 105 83
= 11 96
imp 938 83
all 939
imp 940 83
imp 937 941
spec 141 8 224
spec 942 0 943
mp 135 944 224
mp 139 936 945
imp 160 105
spec 94 8 224
spec 947 0 948
refl 0
law 950
subst 933 0 8 224 951
mp 88 949 952
mp 92 224 953
intro 954
mp 934 946 955
intro 956
gen 957
gen 958
mp 158 932 959
intro 960
spec 133 0 224
mp 127 962 224
s 183
+ 964 0
= 965 96
imp 966 83
all 967
imp 968 83
spec 967 0 224
+ 964 8
= 971 0
+ 96 8
= 0 96
+ 183 20
= 0 975
refl 973
law 977
subst 976 973 20 224 978
refl 20
law 980
subst 974 20 973 979 981
+ 183 0
= 971 983
= 0 20
refl 8
law 986
subst 985 8 128 224 987
+ 54 919
+ 96 128
+ 183 9
= 0 991
= 991 0
+ 96 169
+ 183 389
= 995 0
+ 54 97
+ 183 8
+ 54 998
= 999 169
= 983 838
spec 18 96 224
spec 1001 0 1002
refl 997
law 1004
subst 1000 97 919 1003 1005
+ 183 169
+ 54 983
= 1007 1008
+ 180 11
+ 8 709
= 1010 1011
all 1012
spec 37 96 224
spec 1013 54 1014
spec 1009 0 1015
subst 996 997 989 1006 1016
= 991 983
refl 990
law 1019
subst 1018 128 169 908 1020
subst 993 994 989 1017 1021
subst 992 990 989 1022 1020
+ 299 0
+ 54 183
+ 1025 8
= 1026 0
+ 1025 0
= 1028 1008
+ 389 0
+ 54 11
= 1030 1031
all 1032
spec 26 54 224
spec 1033 96 1034
spec 1029 0 1035
subst 1027 997 989 1006 1036
= 971 16
= 964 0
+ 96 54
spec 1001 54 1002
+ 183 54
= 0 1042
= 1042 0
+ 96 1
s 1045
+ 183 1
s 1047
= 1048 128
add0 96
law 1050
refl 1046
law 1052
subst 1049 1045 96 1051 1053
addS 96 1
law 1055
subst 1044 1046 248 1054 1056
refl 1040
law 1058
subst 1043 1040 248 1057 1059
subst 1039 1040 299 1041 1060
refl 563
law 1062
subst 1038 248 299 1061 1063
subst 972 1024 989 1037 1064
subst 972 989 990 1023 1065
subst 984 128 8 988 1066
subst 972 973 20 982 1067
mp 564 970 1068
intro 1069
mp 969 224 1070
intro 1071
gen 1072
mp 131 963 1073
intro 1074
dne 1075
mp 567 224 1076
intro 1077
= 96 0
= 96 97
subst 933 0 1 224 951
= 0 1045
+ 20 1
add0 20
law 1084
refl 1083
law 1086
subst 1082 1083 20 1085 1087
subst 1080 1 0 1081 1088
subst 1079 28 8 224 1089
mp 40 224 1090
intro 1091
dne 1092
mp 567 224 1093
intro 1094
mp 127 1078 1095
intro 1096
dne 1097
mp 567 224 1098
intro 1099
gen 1100
mp 91 224 1101
intro 1102
dne 1103
intro 1104
intro 1105
gen 1106
gen 1107
mp 151 961 1108
intro 1109
= 11 111
imp 1111 83
all 1112
imp 1113 83
imp 220 1114
all 1115
imp 141 1116
all 1117
imp 86 83
= 11 1
imp 1120 83
all 1121
imp 1122 83
imp 1119 1123
all 1124
ind 141
spec 86 0 224
mp 86 224 1127
intro 1128
dne 1129
intro 1130
gen 1131
mp 1125 1126 1132
= 28 248
imp 1134 83
all 1135
imp 1136 83
= 11 964
imp 1138 83
all 1139
imp 1140 83
spec 118 0 224
spec 117 20 1142
= 983 8
imp 1144 83
all 1145
imp 1146 83
imp 1147 83
= 11 183
imp 1149 83
all 1150
imp 1151 83
imp 1148 1152
spec 1153 0 224
= 965 8
imp 1155 83
all 1156
imp 1157 83
= 965 9
imp 1159 83
all 1160
imp 1161 83
imp 1147 1162
spec 118 20 224
spec 1163 0 1164
mp 105 1165 224
subst 1158 128 8 988 1166
mp 567 224 1167
intro 1168
mp 937 1154 1169
mp 941 1143 1170
subst 1141 128 8 988 1171
mp 1137 224 1172
intro 1173
gen 1174
mp 131 963 1175
intro 1176
dne 1177
mp 1114 224 1178
intro 1179
= 11 248
imp 1181 83
all 1182
imp 1183 83
spec 86 9 224
subst 1184 1 0 1081 1185
mp 1114 224 1186
intro 1187
mp 127 1180 1188
intro 1189
dne 1190
intro 1191
gen 1192
intro 1193
gen 1194
mp 1118 1133 1195
mp 142 1110 1196
intro 1197
= 128 1
imp 1199 83
= 9 128
imp 1201 83
all 1202
imp 1203 83
imp 1200 1204
imp 133 1205
all 1206
imp 530 83
= 1 128
imp 1209 83
all 1210
imp 1211 83
imp 1208 1212
ind 133
mp 530 224 536
intro 1215
dne 1216
intro 1217
mp 1213 1214 1218
= 128 128
spec 1202 0 224
mp 1220 1221 585
intro 1222
intro 1223
intro 1224
gen 1225
mp 1207 1219 1226
mp 134 1198 1227
intro 1228
nz 0
law 1230
+ 8 128
= 1232 896
+ 0 9
= 1234 2
= 9 1
imp 1235 1236
+ 0 111
= 1238 16
imp 1239 620
all 1240
spec 49 128 224
spec 1241 1 1242
spec 1237 8 1243
+ 20 9
= 1245 0
+ 111 8
= 1247 0
= 0 1083
add0 8
law 1250
refl 896
law 1252
subst 1249 896 8 1251 1253
subst 1248 8 896 1254 224
+ 54 16
= 0 1247
+ 367 8
= 1258 0
+ 54 21
= 1260 169
= 28 45
spec 18 8 224
spec 1262 0 1263
refl 1031
law 1265
subst 1261 11 16 1264 1266
+ 367 0
+ 54 28
= 1268 1269
spec 1033 8 1034
spec 1270 0 1271
subst 1259 1031 1256 1267 1272
= 1247 16
spec 1262 54 1263
+ 20 54
= 0 1276
= 1276 0
s 1083
= 1279 128
refl 897
law 1281
subst 1280 896 8 1251 1282
addS 8 1
law 1284
subst 1278 897 9 1283 1285
refl 892
law 1287
subst 1277 892 9 1286 1288
subst 361 892 389 1275 1289
refl 10
law 1291
subst 1274 9 389 1290 1292
subst 1248 1030 1256 1273 1293
subst 1257 10 1256 1294 1292
+ 8 169
+ 20 389
= 1297 0
+ 20 169
= 1299 1269
+ 96 11
+ 8 97
= 1301 1302
all 1303
spec 37 8 224
spec 1304 54 1305
spec 1300 0 1306
subst 1298 1031 1256 1267 1307
= 1245 28
refl 1232
law 1310
subst 1309 128 169 908 1311
subst 1246 1296 1256 1308 1312
subst 1246 1256 10 1295 1313
subst 1246 10 896 1255 1314
mp 1233 1244 1315
mp 1199 1231 1316
mp 83 224 1317
intro 1318
gen 1319
mp 122 224 1320
intro 1321
dne 1322
intro 1323
gen 1324
mp 125 1229 1325
intro 1326
= 563 111
imp 1328 83
all 1329
imp 1330 83
spec 1329 0 224
+ 248 8
= 1333 128
= 0 973
refl 28
law 1336
subst 1335 28 8 224 1337
subst 985 8 28 1338 987
= 1333 0
+ 54 45
s 28
s 973
= 0 1343
= 1343 0
+ 45 54
+ 8 96
+ 1347 54
= 1348 0
+ 0 367
= 1296 1031
spec 37 0 224
spec 36 54 1352
spec 1351 20 1353
+ 0 1276
+ 8 1040
= 1356 11
= 97 919
spec 18 20 224
spec 1358 54 1359
refl 1355
law 1361
subst 1357 1276 367 1360 1362
+ 1347 0
= 1364 1302
spec 26 0 224
spec 25 20 1366
spec 1365 54 1367
subst 1349 1355 1350 1363 1368
subst 1349 1350 1341 1354 1369
s 45
= 0 1348
+ 45 1
s 1373
+ 1347 1
s 1375
= 1376 128
add0 45
law 1378
refl 1374
law 1380
subst 1377 1373 45 1379 1381
addS 45 1
law 1383
subst 1349 1374 1371 1382 1384
refl 1346
law 1386
subst 1372 1346 1371 1385 1387
= 1343 128
spec 1358 0 1359
refl 1342
law 1391
subst 1389 28 45 1390 1392
subst 1345 1371 1346 1388 1393
subst 1345 1346 1341 1370 1394
subst 1344 1342 1341 1395 1392
+ 299 8
= 1397 0
+ 54 973
= 1399 169
refl 1269
law 1401
subst 1400 28 45 1390 1402
= 1024 997
spec 1033 20 1034
spec 1404 0 1405
subst 1398 1269 1341 1403 1406
= 1333 16
= 248 0
= 0 1040
= 1040 0
= 1046 128
refl 1279
law 1413
subst 1412 1083 20 1085 1414
addS 20 1
law 1416
subst 1411 1279 111 1415 1417
refl 1276
law 1419
subst 1410 1276 111 1418 1420
subst 1409 1276 367 1360 1421
refl 112
law 1423
subst 1408 111 367 1422 1424
subst 1340 1268 1341 1407 1425
subst 1340 1341 1342 1396 1426
subst 1334 28 8 1339 1427
mp 113 1332 1428
intro 1429
mp 1331 224 1430
intro 1431
gen 1432
mp 91 224 1433
intro 1434
dne 1435
intro 1436
gen 1437
gen 1438
mp 119 1327 1439
intro 1440
= 983 20
imp 1442 83
all 1443
imp 1444 83
= 709 96
imp 1446 83
all 1447
imp 1448 83
+ 183 11
= 1450 20
spec 1447 11 224
+ 180 21
= 1453 0
= 0 998
refl 97
law 1456
subst 1455 97 20 224 1457
subst 974 20 97 1458 981
= 1453 16
= 0 183
+ 180 20
= 0 1462
refl 998
law 1464
subst 1463 998 96 224 1465
refl 96
law 1467
subst 1461 96 998 1466 1468
+ 8 183
+ 0 1470
+ 998 0
+ 1462 8
= 0 1473
= 1473 0
+ 1470 0
+ 20 180
+ 1477 8
= 1478 0
+ 8 838
spec 1304 0 1305
spec 35 183 1481
+ 8 983
+ 180 8
+ 20 1484
= 1485 28
spec 711 0 712
refl 1483
law 1488
subst 1486 983 838 1487 1489
+ 1477 0
+ 20 709
= 1491 1492
+ 973 0
= 1494 1301
all 1495
spec 26 8 224
spec 1496 183 1497
spec 1493 0 1498
subst 1479 1483 1480 1490 1499
subst 1479 1480 1471 1482 1500
= 1473 16
spec 711 8 712
refl 1472
law 1504
subst 1502 998 1470 1503 1505
subst 1475 1476 1471 1501 1506
subst 1474 1472 1471 1507 1505
+ 183 16
+ 180 913
= 1510 0
+ 0 998
+ 8 1462
= 1513 11
refl 1512
law 1515
subst 1514 998 1470 1503 1516
spec 815 0 816
spec 1012 8 1518
subst 1511 1512 1471 1517 1519
= 1453 709
refl 1450
law 1522
subst 1521 11 16 1264 1523
subst 1454 1509 1471 1520 1524
subst 1454 1471 1472 1508 1525
subst 1460 998 96 1469 1526
subst 1454 97 20 1459 1527
mp 1451 1452 1528
intro 1529
mp 1449 224 1530
intro 1531
gen 1532
mp 100 224 1533
intro 1534
dne 1535
mp 1445 224 1536
intro 1537
gen 1538
mp 100 224 1539
intro 1540
dne 1541
intro 1542
intro 1543
gen 1544
gen 1545
gen 1546
mp 110 1441 1547
intro 1548
= 896 0
spec 90 1 224
= 1083 0
subst 1552 8 0 224 1251
mp 1550 1551 1553
intro 1554
intro 1555
gen 1556
gen 1557
mp 95 1549 1558
intro 1559
spec 84 0 224
mp 6 1561 874
intro 1562
gen 1563
mp 87 1560 1564
intro 1565
* 161 8
= 1567 0
* 0 21
* 8 161
= 1570 0
* 0 20
+ 1572 64
* 8 96
* 8 20
+ 1574 1575
= 1576 0
+ 70 64
+ 669 1575
= 1579 671
spec 66 0 224
spec 65 8 1581
refl 1578
law 1583
subst 1580 64 59 1582 1584
+ 0 1575
= 1576 1586
spec 65 20 1581
refl 1573
law 1589
subst 1587 1572 70 1588 1590
subst 1577 1578 77 1585 1591
* 8 97
+ 1574 59
= 1593 1594
spec 74 0 224
spec 73 20 1596
spec 1595 8 1597
subst 1571 1573 77 1592 1598
* 161 0
* 0 161
= 1600 1601
spec 66 21 224
spec 1602 0 1603
subst 1568 1569 77 1599 1604
gen 1605
gen 1606
gen 1607
mp 81 1566 1608
intro 1609
* 20 1232
* 20 128
+ 69 1612
= 1611 1613
imp 72 1614
all 1615
* 8 2
* 8 1
+ 59 1618
= 1617 1619
ind 72
* 20 896
= 1622 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1626 1627
* 20 1
= 0 1629
mul0 8
law 1631
refl 1618
law 1633
subst 1630 1618 1 1632 1634
refl 1625
law 1636
subst 1628 1 1618 1635 1637
= 0 1626
add0 59
law 1640
subst 1639 1625 59 1641 1637
subst 1624 1625 1619 1638 1642
= 1622 70
refl 1617
law 1645
subst 1644 2 0 426 1646
subst 1623 59 1619 1643 1647
mp 1620 1621 1648
* 96 1245
= 1650 0
* 20 12
s 21
* 96 1653
= 1654 0
+ 68 20
* 96 21
+ 1657 96
= 1658 0
+ 71 20
* 96 20
+ 1661 669
+ 1662 96
= 1663 0
+ 70 20
+ 69 1665
+ 669 96
+ 1661 1667
+ 1661 0
= 1668 1669
* 96 9
= 0 1671
mulS 20 0
law 1673
refl 1612
law 1675
subst 1672 1612 1665 1674 1676
refl 1666
law 1678
subst 1670 1665 1612 1677 1679
+ 1662 0
+ 1661 671
= 1681 1682
* 183 96
+ 1684 8
+ 1685 0
+ 1684 11
= 1686 1687
all 1688
spec 26 69 224
spec 1689 70 1690
spec 1683 20 1691
subst 1664 1666 1613 1680 1692
= 1658 919
refl 1656
law 1695
subst 1694 68 71 224 1696
subst 1659 1660 1613 1693 1697
mulS 20 11
law 1699
subst 1655 1656 1613 1698 1700
* 96 0
= 1650 1702
addS 8 0
law 1704
refl 1611
law 1706
subst 1703 1232 12 1705 1707
subst 1651 1652 1613 1701 1708
intro 1709
gen 1710
mp 1616 1649 1711
gen 1712
gen 1713
mp 75 1610 1714
intro 1715
* 8 128
* 128 8
= 1717 1718
imp 65 1719
all 1720
* 0 1
= 1722 51
ind 65
= 1618 0
= 0 352
spec 52 0 224
refl 51
law 1728
subst 1726 51 1 1727 1729
mul0 0
law 1731
subst 1725 1 51 1730 1732
mp 1723 1724 1733
* 20 9
= 1735 0
+ 59 8
+ 69 20
= 1738 0
+ 64 8
* 9 20
= 0 1741
spec 62 0 224
spec 61 8 1743
refl 1718
law 1745
subst 1742 1718 1740 1744 1746
= 1738 45
refl 1737
law 1749
subst 1748 59 64 224 1750
subst 1739 1740 1718 1747 1751
mulS 8 0
law 1753
subst 1736 1737 1718 1752 1754
intro 1755
gen 1756
mp 1721 1734 1757
gen 1758
mp 67 1716 1759
intro 1760
* 9 128
+ 1717 128
= 1762 1763
imp 61 1764
all 1765
* 128 1
+ 1722 1
= 1767 1768
ind 61
* 9 1
= 1771 0
+ 1618 1
= 0 1773
add0 1722
law 1775
refl 1768
law 1777
subst 1774 1768 1722 1776 1778
= 0 1618
refl 1722
law 1781
subst 1780 1722 1 1732 1782
subst 507 1722 1768 1779 1783
mul0 128
law 1785
subst 1772 1 1768 1784 1786
mp 1769 1770 1787
* 111 9
= 1789 0
+ 58 9
* 111 8
+ 1792 111
= 1793 0
+ 60 9
+ 69 8
+ 1796 111
= 1797 0
+ 60 8
s 1799
+ 1796 20
s 1801
= 1802 0
+ 1737 0
s 1804
+ 1738 8
s 1806
= 1807 0
+ 1737 128
+ 1738 9
= 1810 1234
= 0 1735
refl 1717
law 1813
subst 1812 1717 1737 1754 1814
refl 1809
law 1816
subst 1811 1737 1717 1815 1817
= 0 1810
addS 1737 0
law 1820
subst 1819 1809 1805 1821 1817
subst 1808 1809 1763 1818 1822
= 1802 128
+ 1796 0
+ 1627 8
= 1825 1826
+ 1661 8
+ 1828 0
+ 1669 8
= 1829 1830
all 1831
spec 32 59 224
spec 1832 0 1833
spec 1827 8 1834
refl 1800
law 1836
subst 1824 1799 1804 1835 1837
subst 1803 1805 1763 1823 1838
addS 60 8
law 1840
subst 1798 1800 1763 1839 1841
= 1793 1238
refl 1791
law 1844
subst 1843 58 60 224 1845
subst 1794 1795 1763 1842 1846
mulS 9 0
law 1848
subst 1790 1791 1763 1847 1849
intro 1850
gen 1851
mp 1766 1788 1852
gen 1853
mp 63 1761 1854
intro 1855
* 54 128
= 1857 128
imp 56 1858
all 1859
* 54 1
= 1861 1
ind 56
mul0 54
law 1864
mp 1862 1863 1865
* 54 9
= 1867 0
= 614 0
s 391
s 422
= 1871 0
s 55
s 421
= 1874 128
refl 1873
law 1876
subst 1875 55 0 224 1877
= 1871 128
add0 55
law 1880
refl 1870
law 1882
subst 1879 391 55 1881 1883
subst 1872 1873 128 1878 1884
addS 55 1
law 1886
subst 1869 1870 128 1885 1887
mulS 54 0
law 1889
subst 1868 278 128 1888 1890
intro 1891
gen 1892
mp 1860 1866 1893
mp 57 1856 1894
intro 1895
* 1 128
= 1897 1
imp 52 1898
all 1899
* 1 1
= 1901 1
ind 52
mul0 1
law 1904
mp 1902 1903 1905
* 1 9
= 1907 0
+ 352 1
= 1909 0
add0 51
law 1911
subst 1910 51 1 224 1912
mulS 1 0
law 1914
subst 1908 445 1 1913 1915
intro 1916
gen 1917
mp 1900 1906 1918
mp 53 1896 1919
intro 1920
= 97 28
= 96 20
imp 1922 1923
= 983 11
= 183 8
imp 1925 1926
all 1927
spec 43 20 224
spec 1928 8 1929
spec 1924 0 1930
= 973 0
= 1347 0
spec 17 8 890
subst 1933 16 11 1934 224
subst 1932 45 11 1935 1390
mp 39 1931 1936
intro 1937
gen 1938
gen 1939
gen 1940
mp 50 1921 1941
intro 1942
+ 20 128
= 1944 1232
imp 1945 40
imp 41 1946
all 1947
= 896 2
imp 1949 88
ind 41
subst 1552 2 0 426 224
subst 160 896 0 1952 1254
intro 1953
mp 1950 1951 1954
= 1342 12
inj 28 11
law 1957
+ 96 9
= 1959 0
subst 1960 1232 12 1705 224
= 0 1959
addS 20 0
law 1963
refl 1944
law 1965
subst 1962 1944 1342 1964 1966
subst 1345 1944 12 1961 1967
mp 1956 1958 1968
mp 39 224 1969
intro 1970
intro 1971
gen 1972
mp 1948 1955 1973
gen 1974
gen 1975
mp 44 1943 1976
intro 1977
+ 96 21
= 1979 0
+ 161 8
= 1981 0
+ 913 0
+ 914 0
+ 20 97
= 1984 1985
spec 1496 20 1497
spec 1986 0 1987
= 1981 16
spec 1358 8 1359
refl 22
law 1991
subst 1989 21 913 1990 1992
subst 1982 1983 34 1988 1993
= 0 1981
+ 161 0
+ 96 28
= 1996 1997
= 1472 1450
all 1999
spec 26 20 224
spec 2000 8 2001
spec 1998 0 2002
subst 1995 22 23 2003 1992
subst 1980 22 34 1994 2004
gen 2005
gen 2006
gen 2007
mp 38 1978 2008
intro 2009
+ 20 16
+ 973 20
= 0 2012
spec 2000 0 2001
spec 1495 8 2014
refl 29
law 2016
subst 2013 29 2011 2015 2017
= 1979 97
refl 23
law 2020
subst 2019 11 16 1264 2021
subst 1980 2011 29 2018 2022
subst 1982 23 29 2023 2003
gen 2024
gen 2025
gen 2026
mp 33 2010 2027
intro 2028
+ 21 128
+ 20 1232
= 2030 2031
imp 24 2032
all 2033
+ 11 1
+ 8 2
= 2035 2036
ind 24
+ 21 1
= 2039 0
= 21 28
= 0 896
refl 2
law 2043
subst 2042 2 0 426 2044
refl 11
law 2046
subst 2041 0 2 2045 2047
add0 11
law 2049
subst 2040 11 2036 2048 2050
mp 2037 2038 2051
+ 161 9
= 2053 0
s 22
s 1981
= 2056 0
s 23
s 1979
= 2059 0
+ 20 12
+ 96 1653
= 2062 97
= 0 1245
subst 2064 1232 12 1705 1311
refl 2061
law 2066
subst 2063 12 1232 2065 2067
= 0 2062
addS 20 11
law 2070
subst 2069 2061 2058 2071 2067
subst 2060 2061 2031 2068 2072
= 2056 128
refl 2055
law 2075
subst 2074 22 23 224 2076
subst 2057 2058 2031 2073 2077
addS 21 0
law 2079
subst 2054 2055 2031 2078 2080
intro 2081
gen 2082
mp 2034 2052 2083
gen 2084
gen 2085
mp 27 2029 2086
intro 2087
+ 128 8
= 1232 2089
imp 17 2090
all 2091
= 2 5
ind 17
+ 1 8
= 0 2095
refl 5
law 2097
subst 2096 5 0 874 2098
subst 1550 0 5 2099 426
mp 2093 2094 2100
= 1653 0
s 16
+ 9 20
= 0 2104
spec 14 0 224
spec 13 8 2106
refl 2089
law 2108
subst 2105 2089 2103 2107 2109
= 1653 128
refl 12
law 2112
subst 2111 11 16 224 2113
subst 2102 2103 2089 2110 2114
subst 1246 12 2089 2115 1705
intro 2116
gen 2117
mp 2092 2101 2118
gen 2119
mp 19 2088 2120
intro 2121
+ 9 128
s 1232
= 2123 2124
imp 13 2125
all 2126
= 578 895
ind 13
subst 1201 0 2 2045 585
add0 128
law 2131
subst 582 128 895 2130 2132
mp 2128 2129 2133
+ 111 9
= 2135 0
s 10
s 1247
= 2138 0
s 12
s 1653
= 2141 128
refl 2140
law 2143
subst 2142 12 1232 2065 2144
= 2138 128
refl 2137
law 2147
subst 2146 10 12 224 2148
subst 2139 2140 2124 2145 2149
addS 9 0
law 2151
subst 2136 2137 2124 2150 2152
intro 2153
gen 2154
mp 2127 2134 2155
gen 2156
mp 15 2122 2157
intro 2158
+ 1 128
= 2160 128
imp 6 2161
all 2162
+ 1 1
= 2164 1
ind 6
add0 1
law 2167
mp 2165 2166 2168
+ 1 9
= 2170 0
s 5
s 2095
= 2173 128
refl 2172
law 2175
subst 2174 5 0 224 2176
addS 1 0
law 2178
subst 2171 2172 128 2177 2179
intro 2180
gen 2181
mp 2163 2169 2182
mp 7 2159 2183
intro 2184
gen 426
mp 4 2185 2186"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ n0)))) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) :=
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
